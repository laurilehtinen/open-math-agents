import OMAReductions.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorProgress ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Separator
open Finset
variable {V I : Type}
public structure Led (G : Map V) (n p : V → I) : Prop where
  part : G.Part p
  leader : ∀ v, ∃ w, p w = p v ∧ n w = p v
theorem Led.base (G : Map V) (n : V → I) (hn : Function.Injective n) : Led G n n := by
  refine ⟨fun i x y => ?_, fun _ => ⟨_, rfl, rfl⟩⟩
  have : x = y := Subtype.ext (hn (x.property.trans y.property.symm))
  subst y
  exact .refl _
theorem flood {G : Map V} {s t : V → Prop}
    (hs : (G.induce s).Preconn) (h : ∀ v, s v → t v)
    {x y : Subtype t} (hx : s x) (hy : s y) : (G.induce t).Reach x y := by
  let f : Subtype s → Subtype t := fun v => ⟨v, h _ v.property⟩
  refine (hs ⟨x, hx⟩ ⟨y, hy⟩).map f ?_
  intro d
  by_cases ha : s (G.flip (d.1.val, d.2)).1
  · rw [G.induce_flip_of_pos s d ha]
    have hr := (G.induce t).reach_flip (f d.1, d.2)
    rw [G.induce_flip_of_pos t (f d.1, d.2) (h _ ha)] at hr
    exact hr
  · rw [G.induce_flip_of_neg s d ha]
    exact .refl _
variable [DecidableEq I] [Fintype V]
public def vol (p : V → I) (i : I) : ℕ := ∑ v, if p v = i then 1 else 0
public def wt (G : Map V) (p : V → I) (i j : I) : ℕ :=
  ∑ d : Dart V, if p d.1 = i ∧ i ≠ j ∧ p (G.flip d).1 = j then 1 else 0
variable {G : Map V} {n p : V → I}
theorem vol_card (p : V → I) (i) : vol p i = Nat.card {v // p v = i} := by
  simp [vol, Nat.card_eq_fintype_card, Fintype.card_subtype]
theorem wt_symm (G : Map V) (p : V → I) (i j) : wt G p i j = wt G p j i :=
  Fintype.sum_equiv G.involutive.toPerm _ _ fun d => by
    change _ = if p (G.flip d).1 = j ∧ j ≠ i ∧ p (G.flip (G.flip d)).1 = i then _ else _
    rw [G.flip_flip]
    congr 1
    exact propext ⟨fun h => ⟨h.2.2, h.2.1.symm, h.1⟩, fun h => ⟨h.2.2, h.2.1.symm, h.1⟩⟩
theorem dart_of_pos {i j} (h : 0 < wt G p i j) :
    ∃ d, p d.1 = i ∧ i ≠ j ∧ p (G.flip d).1 = j := by
  by_contra hn
  have : wt G p i j = 0 := sum_eq_zero fun d _ => if_neg (not_exists.mp hn d)
  omega
variable [Fintype I]
public def degree (G : Map V) (p : V → I) (i) := ∑ j, wt G p i j
public def load (G : Map V) (p : V → I) (Q : ℕ) (i) := Q * degree G p i + vol p i
public structure Step (G : Map V) (p : V → I) (Q : ℕ) (f : I → I) : Prop where
  idem : ∀ i, f (f i) = f i
  heavy : ∀ i, f i ≠ i → load G p Q i < (1024 * Q) * wt G p i (f i)
  light : ∀ i j, f i = i → f j = j → (1024 * Q) * wt G p i j ≤ load G p Q i
variable {f : I → I} {Q : ℕ}
theorem Step.dart (h : Step G p Q f) {i} (hi : f i ≠ i) :
    ∃ d, p d.1 = i ∧ i ≠ f i ∧ p (G.flip d).1 = f i := by
  refine dart_of_pos (Nat.pos_of_ne_zero fun e => ?_)
  simpa [e] using h.heavy i hi
theorem Step.led (h : Step G p Q f) (hp : Led G n p) :
    Led G n (fun v => f (p v)) := by
  constructor
  · intro i
    let t (v) := f (p v) = i
    have toCenter (x : Subtype t) : ∃ y : Subtype t,
        (G.induce t).Reach x y ∧ p y = i := by
      by_cases hx : f (p x) = p x
      · exact ⟨x, .refl _, hx.symm.trans x.property⟩
      obtain ⟨d, hd, _, hd'⟩ := h.dart hx
      let z : Subtype t := ⟨d.1, (congrArg f hd).trans x.property⟩
      have rz : (G.induce t).Reach x z :=
        flood (hp.part (p x)) (fun _ e => (congrArg f e).trans x.property) rfl hd
      have rz' := (G.induce t).reach_flip (z, d.2)
      rw [G.induce_flip_of_pos t (z, d.2)
        (((congrArg f hd').trans (h.idem _)).trans x.property)] at rz'
      exact ⟨_, rz.trans rz', hd'.trans x.property⟩
    intro x y
    obtain ⟨x', r, he⟩ := toCenter x
    obtain ⟨y', r', he'⟩ := toCenter y
    have hsub : ∀ v, p v = i → t v := fun _ e =>
      (congrArg f (e.trans he.symm)).trans x'.property
    exact r.trans ((flood (hp.part i) hsub he he').trans r'.symm)
  · intro v
    obtain ⟨x, hx⟩ : ∃ x, p x = f (p v) := by
      by_cases he : f (p v) = p v
      · exact ⟨_, he.symm⟩
      · obtain ⟨d, _, _, e⟩ := h.dart he
        exact ⟨_, e⟩
    obtain ⟨w, hw, hw'⟩ := hp.leader x
    exact ⟨w, (congrArg f (hw.trans hx)).trans (h.idem _), hw'.trans hx⟩
theorem hist (G : Map V) (p : V → I) (i) (P : I → Prop) [DecidablePred P] :
    ∑ j, (if P j then wt G p i j else 0) =
      ∑ v, if p v = i then
        ∑ t : Port, if i ≠ p (G.flip (v, t)).1 ∧ P (p (G.flip (v, t)).1) then 1 else 0
      else 0 := by
  simp only [wt, Fintype.sum_prod_type]
  rw [← sum_filter, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  by_cases hv : p v = i
  · rw [if_pos hv]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_filter, sum_eq_single_of_mem (p (G.flip (v, t)).1) (mem_univ _)]
    · by_cases h : P (p (G.flip (v, t)).1)
      · simp only [↓reduceIte, hv, true_and, and_true, h]
      · simp [h]
    · intro j _ hj
      simp [Ne.symm hj]
  · simp [hv]
theorem degree_eq (G : Map V) (p : V → I) (i) :
    degree G p i = ∑ v, if p v = i then
        ∑ t : Port, if p v ≠ p (G.flip (v, t)).1 then 1 else 0
      else 0 := by
  simpa +contextual [degree] using hist G p i (fun _ => True)
theorem degree_le (G : Map V) (p : V → I) (i) :
    degree G p i ≤ 4 * vol p i := by
  rw [degree_eq, vol, mul_sum]
  refine sum_le_sum fun v _ => ?_
  split
  · conv_rhs => rw [mul_one, show (4:ℕ) = ∑ _ : Port, (1 : ℕ) by simp [Port]]
    exact sum_le_sum (fun t _ => by split <;> omega)
  · simp
theorem sum_degree (G : Map V) (p : V → I) :
    ∑ i, degree G p i = G.cross p := by
  simp_rw [degree_eq]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte]
  rw [Map.cross, Nat.card_eq_fintype_card, Fintype.card_subtype,
      card_filter, Fintype.sum_prod_type]
theorem sum_load (G : Map V) (p : V → I) (Q : ℕ) :
    ∑ i, load G p Q i = Q * G.cross p + Nat.card V := by
  simp only [load]
  rw [sum_add_distrib, ←mul_sum, sum_degree]
  congr 1
  simp only [vol]
  rw [sum_comm]
  simp [Nat.card_eq_fintype_card]
theorem load_singleton (G : Map V) (n : V → I) (hn : Function.Injective n) (Q : ℕ) (i) :
    load G n Q i ≤ Q * 4 + 1 := by
  have vol1 : vol n i ≤ 1 := by
    rw [vol_card]
    have : Subsingleton {v // n v = i} :=
      ⟨fun x y => Subtype.ext (hn (x.2.trans y.2.symm))⟩
    exact (Nat.card_eq_fintype_card (α := {v // n v = i})).le.trans (Fintype.card_le_one_iff_subsingleton.mpr inferInstance)
  have deg := degree_le G n i
  exact Nat.add_le_add (Nat.mul_le_mul_left Q (by omega)) vol1
theorem degree_coarsen (G : Map V) (p : V → I) (f : I → I) (i) :
    degree G (fun v => f (p v)) i =
      ∑ j, if f j = i then ∑ l, if f l ≠ i then wt G p j l else 0 else 0 := by
  simp_rw [hist]
  rw [degree_eq]
  symm
  rw [← sum_filter, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_ite_eq]
  simp only [mem_filter, mem_univ, true_and]
  split
  · next e =>
      refine sum_congr rfl fun t _ => ?_
      by_cases h : p v = p (G.flip (v, t)).1
      · simp [h]
      · simp [h, e, ne_comm]
  · rfl
theorem load_coarsen_le (G : Map V) (p : V → I) (f : I → I) (Q : ℕ) (i) :
    load G (fun v => f (p v)) Q i ≤ ∑ j, if f j = i then load G p Q j else 0 := by
  simp only [load]
  rw [← sum_filter, sum_add_distrib, ← mul_sum]
  apply Nat.add_le_add
  · rw [degree_coarsen, ← sum_filter]
    exact Nat.mul_le_mul_left Q (sum_le_sum fun _ _ =>
      sum_le_sum fun _ _ => by split <;> omega)
  · simp only [vol]
    conv_rhs => rw [sum_comm]
    simp
theorem Step.load_le (h : Step G p Q f) (i) :
    load G (fun v => f (p v)) Q i ≤ 1025 * load G p Q i := calc
  _ ≤ _ := load_coarsen_le ..
  _ ≤ ∑ j, ((if j = i then load G p Q j else 0) + 1024 * Q * wt G p i j) := by
    refine sum_le_sum fun j _ => ?_
    by_cases ej : f j = i
    · rw [if_pos ej]
      split
      · exact Nat.le_add_right ..
      · rw [wt_symm, zero_add, ←ej]
        exact (h.heavy j (by rwa [ej, ne_comm])).le
    · rw [if_neg ej]
      exact Nat.zero_le _
  _ ≤ _ := by
    rw [sum_add_distrib, ←mul_sum, sum_ite_eq' univ]
    simp only [mem_univ, ↓reduceIte]
    rw [mul_assoc, ←degree]
    unfold load
    omega
omit [DecidableEq I] in
private theorem layer (m : ℕ) (a : I → ℕ) (ha : ∀ i, a i ≤ m) :
    ∑ i, a i = ∑ t ∈ range m, (univ.filter fun i => t < a i).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [←card_filter]
  have : (range m).filter (· < a i) = range (a i) := by
    ext
    simp only [mem_filter, mem_range]
    exact and_iff_right_of_imp (fun e => lt_of_lt_of_le e (ha i))
  rw [this, card_range]
theorem Step.centers (h : Step G p Q f) (hp : G.Part p) {m}
    (hm : ∀ i, load G p Q i ≤ m) {k} (hs : G.Sparse k) :
    (∑ i, ∑ j, if f i = i ∧ f j = j then 1024 * Q * wt G p i j else 0) ≤
      200 * ((Q * G.cross p + Nat.card V) + m * k) := by
  let a (ij : I × I) := if f ij.1 = ij.1 ∧ f ij.2 = ij.2 then
    1024 * Q * wt G p ij.1 ij.2 else 0
  let b := load G p Q
  have ha (ij) : a ij ≤ m := by
    dsimp [a]
    split
    · next e => exact (h.light ij.1 ij.2 e.1 e.2).trans (hm ij.1)
    · omega
  rw [show (∑ i, ∑ j, if f i = i ∧ f j = j then 1024 * Q * wt G p i j else 0) =
      ∑ ij, a ij from (Fintype.sum_prod_type a).symm, layer m _ ha]
  have hb (t) : (univ.filter fun ij => t < a ij).card ≤
      200 * ((univ.filter fun i => t < b i).card + k) := by
    refine (card_le_card ?_).trans (hs p hp _)
    rintro ⟨i, j⟩ hij
    have hij := (mem_filter.mp hij).2
    dsimp [a] at hij
    split at hij
    · next e =>
        obtain ⟨d, hi, ne, hj⟩ := dart_of_pos (Nat.pos_of_ne_zero (fun hx => by
          simp [hx] at hij) : 0 < wt G p i j)
        have hi' := lt_of_lt_of_le hij (h.light i j e.1 e.2)
        rw [wt_symm] at hij
        have hj' := lt_of_lt_of_le hij (h.light j i e.2 e.1)
        exact (G.mem_arcs ..).mpr
          ⟨mem_filter.mpr ⟨mem_univ _, hi'⟩,
            mem_filter.mpr ⟨mem_univ _, hj'⟩, ne, d, hi, hj⟩
    · omega
  rw [←sum_load, layer m b hm]
  simpa only [←mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_id] using
    sum_le_sum (s := range m) (fun t _ => hb t)
theorem cross_coarsen (G : Map V) (p : V → I) (f : I → I) :
    G.cross (fun v => f (p v)) =
      ∑ i, ∑ j, if f j ≠ f i then wt G p i j else 0 := by
  rw [←sum_degree]
  simp_rw [degree_coarsen]
  rw [sum_comm]
  simp
theorem Step.cross_le (h : Step G p Q f) :
    G.cross (fun v => f (p v)) + (∑ i, wt G p i (f i)) ≤ G.cross p := by
  rw [cross_coarsen, ←sum_add_distrib, ←sum_degree G p]
  refine sum_le_sum fun i _ => ?_
  rw [show wt G p i (f i) = ∑ j, if j = f i then wt G p i j else 0 by simp,
    ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases e : j = f i
  · simp [e, h.idem]
  · rw [if_neg e, add_zero]
    split <;> omega
theorem Step.progress (h : Step G p Q f) (hp : G.Part p) {m}
    (hm : ∀ i, load G p Q i ≤ m) {k} (hs : G.Sparse k) :
    let N := Nat.card V
    let x := Q * G.cross p
    let y := Q * G.cross (fun v => f (p v))
    x + 4096 * y ≤ 4096 * x + N + m * k := by
  let c (i j) := if f i = i ∧ f j = j then Q * wt G p i j else 0
  let s (i j) := if f i = i then 0 else Q * wt G p i j
  have pt (i j) : Q * wt G p i j ≤ c i j + s i j + s j i := by
    dsimp [c, s]
    rw [wt_symm G p j]
    by_cases hi : f i = i
    · by_cases hj : f j = j <;> simp [hi, hj]
    · rw [if_neg hi]
      omega
  have full : Q * G.cross p ≤
      (∑ i, ∑ j, c i j) + (∑ i, ∑ j, s i j) + ∑ i, ∑ j, s i j := by
    conv_rhs => rhs; rw [sum_comm]
    rw [←sum_degree]
    simp only [degree, mul_sum, ←sum_add_distrib]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => pt i j
  have leaf : ∑ i, ∑ j, s i j ≤ 1024 * (Q * ∑ i, wt G p i (f i)) := by
    rw [←mul_assoc, mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : f i = i
    · simp [s, hi]
    · simp only [s, if_neg hi, ←mul_sum]
      exact le_trans (Nat.le_add_right _ _) (h.heavy i hi).le
  have center : 1024 * (∑ i, ∑ j, c i j) ≤
      200 * ((Q * G.cross p + Nat.card V) + m * k) := by
    simpa only [mul_sum, c, mul_ite, mul_zero, mul_assoc] using h.centers hp hm hs
  have rem := Nat.mul_le_mul_left Q h.cross_le
  rw [mul_add] at rem
  dsimp only
  omega
private theorem decay (x : ℕ → ℕ) (F b : ℕ)
    (h : ∀ i < 4096 * b, x i + 4096 * x (i+1) ≤ 4096 * x i + F) :
    2^b * (x (4096 * b) - F) ≤ x 0 := by
  let y := fun i => x i - F
  have hy (i) (hi : i < 4096 * b) :
      y i + 4096 * y (i+1) ≤ 4096 * y i := by
    have := h i hi
    dsimp [y]
    omega
  have iter (j i) (hij : j + i ≤ 4096 * b) :
      i * y (j+i) + 4096 * y (j+i) ≤ 4096 * y j := by
    induction i with
    | zero => simp
    | succ i ih =>
      have step := hy (j+i) (by omega)
      have mono := Nat.mul_le_mul_left i
        (show y (j+i+1) ≤ y (j+i) by omega)
      specialize ih (by omega)
      rw [Nat.succ_mul, ← Nat.add_assoc]
      omega
  suffices ∀ b' ≤ b, 2^b' * y (4096*b') ≤ x 0 from this b le_rfl
  intro b' hb'
  induction b' with
  | zero => simp [y]
  | succ b' ih =>
    rw [pow_succ, mul_assoc, Nat.mul_succ]
    refine le_trans (Nat.mul_le_mul_left _ ?_) (ih (by omega))
    have := iter (4096*b') 4096 (by omega)
    omega
theorem iterates (G : Map V) (n : V → I) (hn : Function.Injective n)
    (p : ℕ → V → I) (p0 : p 0 = n) {b Q}
    (hs : ∀ t < 4096*b, ∃ f, Step G (p t) Q f ∧ p (t+1) = fun v => f (p t v))
    {a K : ℕ} (ha : 2*a ≤ Q) (hb : 4 * Q ≤ 2^b)
    (hK : 1025^(4096*b) * (Q*4+1) ≤ K) :
    Cut G n (p (4096*b)) a K := by
  have good (t) (ht : t ≤ 4096*b) :
      Led G n (p t) ∧ ∀ i, load G (p t) Q i ≤ 1025^t * (Q*4+1) := by
    induction t with
    | zero =>
      rw [p0, pow_zero, one_mul]
      exact ⟨.base _ _ hn, load_singleton _ _ hn _⟩
    | succ t ih =>
      obtain ⟨ihg, ih⟩ := ih (by omega)
      obtain ⟨f, hf, e⟩ := hs t (by omega)
      rw [e, pow_succ', mul_assoc]
      exact ⟨hf.led ihg, fun i => le_trans (hf.load_le i) (Nat.mul_le_mul_left _ (ih i))⟩
  have reach (t) (ht : t ≤ 4096*b) (i) : load G (p t) Q i ≤ K :=
    ((good t ht).2 i).trans ((Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) ht)).trans hK)
  have led := (good _ le_rfl).1
  refine ⟨led.part, led.leader, fun i => ?_, ?_⟩
  · rw [←vol_card]
    exact le_trans (Nat.le_add_left ..) (reach _ le_rfl i)
  · intro k hk
    have raw (t) (ht : t < 4096*b) :
        Q * G.cross (p t) + 4096 * (Q * G.cross (p (t+1))) ≤
          4096 * (Q * G.cross (p t)) + (Nat.card V + K * k) := by
      obtain ⟨f, hf, e⟩ := hs t ht
      rw [e, ←add_assoc (4096 * (Q * G.cross (p t)))]
      exact hf.progress (good t ht.le).1.part (reach t ht.le) hk
    have bound : Q * G.cross (p (4096*b)) - (Nat.card V + K * k) ≤ Nat.card V := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos b)
      exact (decay (fun t => Q * G.cross (p t)) _ b raw).trans (calc
        Q * G.cross (p 0) ≤ Q * Nat.card (Dart V) :=
          Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective _ Subtype.val_injective)
        _ = 4*Q * Nat.card V := by
          rw [Nat.card_prod, Nat.card_fin, mul_comm _ 4, ← mul_assoc, mul_comm Q 4]
        _ ≤ 2^b * Nat.card V := Nat.mul_le_mul_right _ hb)
    have := Nat.mul_le_mul_right (G.cross (p (4096*b))) ha
    rw [mul_assoc] at this
    omega
end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorTree ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Separator
open Function
variable {I V : Type}
theorem triangular {I A : Type} [Nonempty A] {r : I → I → Prop} (h : WellFounded r)
    (Φ : (I → A) → I → A)
    (tri : ∀ i f g, (∀ j, r j i → f j = g j) → Φ f i = Φ g i) :
    ∃! f, ∀ i, f i = Φ f i := by
  classical
  let Ψ : ∀ i, (∀ j, r j i → A) → A :=
    fun i g => Φ (fun j => if hj : r j i then g j hj else Classical.ofNonempty) i
  let f := h.fix (C := fun _ => A) Ψ
  have hf : ∀ i, f i = Φ f i := by
    intro i
    refine (h.fix_eq Ψ i).trans ?_
    exact tri _ _ _ fun j hj => dif_pos hj
  refine ⟨f, hf, fun g hg => funext fun i => ?_⟩
  induction i using h.induction with
  | h i ih => exact (hg i).trans ((tri i g f ih).trans (hf i).symm)
namespace Parent
variable {M : ℕ}
public abbrev Label (M : ℕ) := Fin M × Port
public def depth (c : Label M) : ℕ := c.1.val
public def Test (e : Env (Label M)) (root : Bool) : Prop :=
  (∀ i, depth e.self ≤ depth (e.nbr i).1 + 1) ∧
  (root = true → depth e.self = 0 ∧ e.self.2 = 0) ∧
  (root = false → depth e.self = depth (e.nbr e.self.2).1 + 1 ∧
    ∀ i, depth e.self = depth (e.nbr i).1 + 1 → e.self.2 ≤ i)
public def Valid (G : Map V) (root : V → Bool) (p : V → Label M) :=
  ∀ v, Test (G.env p v) (root v)
variable {G : Map V} {root : V → Bool} {p : V → Label M}
public inductive Path (G : Map V) (root : V → Bool) : V → ℕ → Prop
  | nil (x : V) : root x = true → Path G root x 0
  | step {x y : V} {n : ℕ} : G.Adj x y → Path G root y n → Path G root x (n+1)
theorem Valid.root_iff (h : Valid G root p) (v : V) : root v = true ↔ depth (p v) = 0 := by
  refine ⟨fun e => ((h v).2.1 e).1, fun e => ?_⟩
  cases hr : root v
  · have he := ((h v).2.2 hr).1
    simp [e] at he
  · rfl
theorem Valid.path (h : Valid G root p) (v : V) : Path G root v (depth (p v)) := by
  induction v using (measure (fun v => depth (p v))).wf.induction with
  | h v ih =>
    cases e : root v
    · have step : depth (p v) = depth (p (G.flip (v, (p v).2)).1) + 1 := ((h v).2.2 e).1
      rw [step]
      exact .step (G.adj_flip (v, (p v).2)) (ih _ (Nat.lt_of_succ_le step.symm.le))
    · rw [(h.root_iff v).mp e]
      exact .nil _ e
theorem Path.reached {v : V} {n : ℕ} (hp : Path G root v n) :
    ∃ x, root x = true ∧ G.Reach v x := by
  induction hp with
  | nil x e => exact ⟨x, e, .refl _⟩
  | step a _ ih =>
    obtain ⟨x, e, hx⟩ := ih
    exact ⟨x, e, a.reach.trans hx⟩
theorem Valid.preconn (h : Valid G root p) (hr : ∃! x, root x = true) : G.Preconn := by
  intro x y
  obtain ⟨_, e, hx⟩ := (h.path x).reached
  obtain ⟨_, e', hy⟩ := (h.path y).reached
  obtain rfl := hr.unique e e'
  exact hx.trans hy.symm
theorem Valid.depth_le (h : Valid G root p) {v : V} {n : ℕ} (hp : Path G root v n) :
    depth (p v) ≤ n := by
  induction hp with
  | nil x e => exact ((h.root_iff x).mp e).le
  | step a _ ih =>
    obtain ⟨i, rfl⟩ := a
    exact le_trans ((h _).1 i) (Nat.succ_le_succ ih)
theorem Valid.le (h : Valid G root p) {q : V → Label M} (hq : Valid G root q) :
    p ≤ q := by
  have d (x) := h.depth_le (hq.path x)
  intro v
  refine ⟨d v, ?_⟩
  cases e : root v
  · apply ((h v).2.2 e).2
    simp only [Map.env_self, Map.env_nbr]
    rw [le_antisymm (d _) (hq.depth_le (h.path _)), le_antisymm (d _) (hq.depth_le (h.path _))]
    exact ((hq v).2.2 e).1
  · exact le_of_eq (((h v).2.1 e).2.trans ((hq v).2.1 e).2.symm)
theorem Valid.unique (h : Valid G root p) {q : V → Label M} (hq : Valid G root q) :
    p = q := le_antisymm (h.le hq) (hq.le h)
theorem exists_valid [Finite V] (hm : Nat.card V ≤ M) (hg : G.Preconn)
    (hr : ∃! x, root x = true) : ∃ p : V → Label M, Valid G root p := by
  classical
  obtain ⟨r, er, _⟩ := hr
  have hex (v) : ∃ n, Path G root v n := by
    refine (hg r v).induct (P := fun v => ∃ n, Path G root v n) ⟨_, .nil _ er⟩ ?_
    rintro x i ⟨n, h⟩
    exact ⟨_, .step (G.adj_flip (x, i)).symm h⟩
  let d (v) := Nat.find (hex v)
  have path (v) : Path G root v (d v) := Nat.find_spec (hex v)
  have zero (v) (e : root v = true) : d v = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' _ (.nil _ e))
  have lip (v) (i) : d v ≤ d (G.flip (v, i)).1 + 1 :=
    Nat.find_min' _ (.step (G.adj_flip (v, i)) (path _))
  have down (v) (e : root v = false) : ∃ i, d v = d (G.flip (v, i)).1 + 1 := by
    have h := path v
    generalize hv : d v = n at h ⊢
    cases h with
    | nil _ ee => simp [e] at ee
    | step a h =>
      obtain ⟨i, rfl⟩ := a
      exact ⟨i, le_antisymm (hv ▸ lip v i) (Nat.succ_le_succ (Nat.find_min' _ h))⟩
  have bound (v) : d v < M := by
    have surj (k) (z) (hk : k ≤ d z) : ∃ x, d x = k := by
      induction z using (measure d).wf.induction with
      | h z ih =>
        rcases hk.eq_or_lt with he | h
        · exact ⟨z, he.symm⟩
        have e : root z = false := Bool.eq_false_iff.mpr fun t => by have := zero z t; omega
        obtain ⟨i, hi⟩ := down z e
        exact ih _ (Nat.lt_of_succ_le hi.symm.le) (by omega)
    choose f hf using fun k : Fin (d v + 1) => surj k v (Nat.le_of_lt_succ k.isLt)
    have h := Nat.card_le_card_of_injective f
      (fun i j e => Fin.ext ((hf i).symm.trans ((congrArg d e).trans (hf j))))
    rw [Nat.card_fin] at h
    exact lt_of_lt_of_le h hm
  have slot (v) : ∃ i : Port,
      (root v = true → i = 0) ∧
      (root v = false → d v = d (G.flip (v, i)).1 + 1 ∧
        ∀ j, d v = d (G.flip (v, j)).1 + 1 → i ≤ j) := by
    cases e : root v
    · let s := Finset.univ.filter fun i => d v = d (G.flip (v, i)).1 + 1
      have h : s.Nonempty := by simpa [s, Finset.Nonempty] using down v e
      refine ⟨s.min' h, by simp, fun _ => ⟨?_, fun j hj => ?_⟩⟩
      · exact (Finset.mem_filter.mp (s.min'_mem h)).2
      · exact s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    · exact ⟨0, by simp⟩
  choose slot hs using slot
  exact ⟨fun v => (⟨d v, bound v⟩, slot v), fun v =>
    ⟨lip v, fun e => ⟨zero v e, (hs v).1 e⟩, (hs v).2⟩⟩
public abbrev sends (p : Label M) (i : Port) := depth p ≠ 0 ∧ i = p.2
public def child (G : Map V) (p : V → Label M) (v : V) (i : Port) :=
  sends (p (G.flip (v, i)).1) (G.flip (v, i)).2
public instance {v : V} {i : Port} : Decidable (child G p v i) := by unfold child; infer_instance
theorem child_flip (G : Map V) (p : V → Label M) (d : Dart V) :
    child G p (G.flip d).1 (G.flip d).2 ↔ sends (p d.1) d.2 := by simp [child]
theorem Valid.send_lt (h : Valid G root p) (d : Dart V) (hs : sends (p d.1) d.2) :
    depth (p (G.flip d).1) < depth (p d.1) := by
  rcases d with ⟨v, i⟩
  change sends (p v) i at hs
  obtain ⟨hn, rfl : i = _⟩ := hs
  exact Nat.lt_of_succ_le (((h v).2.2 (Bool.eq_false_iff.mpr (mt (h.root_iff v).mp hn))).1.symm.le)
theorem Valid.child_lt (h : Valid G root p) (v : V) (i : Port) (hc : child G p v i) :
    depth (p v) < depth (p (G.flip (v, i)).1) := by
  simpa using h.send_lt (G.flip (v, i)) hc
theorem Valid.topDown (h : Valid G root p) {P : V → Prop}
    (base : ∀ v, root v = true → P v)
    (step : ∀ v i, child G p v i → P v → P (G.flip (v, i)).1) (v : V) :
    P v := by
  induction v using (measure (fun v => depth (p v))).wf.induction with
  | h v ih =>
    by_cases hr : root v = true
    · exact base v hr
    let d := (v, (p v).2)
    have hs : sends (p d.1) d.2 := ⟨mt (h.root_iff v).mpr hr, rfl⟩
    simpa using step (G.flip d).1 (G.flip d).2 ((child_flip ..).mpr hs) (ih _ (h.send_lt d hs))
public def subpay (G : Map V) (p : V → Label M) (s : V → ℕ) (v : V) (i : Port) : ℕ :=
  if child G p v i then s (G.flip (v, i)).1 else 0
public def Totals (G : Map V) (p : V → Label M) (wt s : V → ℕ) : Prop :=
  ∀ v, s v = wt v + ∑ i, subpay G p s v i
variable {s wt : V → ℕ}
theorem totals (h : Valid G root p) (wt : V → ℕ) :
    ∃! s, Totals G p wt s := by
  apply triangular (measure (fun v => M - depth (p v))).wf
    (fun f v => wt v + ∑ i, subpay G p f v i)
  intro v a b hab
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold subpay
  split
  · next hc =>
      have lt := h.child_lt v i hc
      have bound : depth (p (G.flip (v, i)).1) < M := (p _).1.isLt
      apply hab
      change M - depth _ < M - depth _
      omega
  · rfl
theorem Totals.root_val [Fintype V] (ht : Totals G p wt s) (hp : Valid G root p)
    (hr : ∃! x, root x = true) (r : V) (er : root r = true) :
    s r = ∑ v, wt v := by
  classical
  have eq : ∑ v, ∑ i, subpay G p s v i = ∑ v, if v = r then 0 else s v := calc
    _ = ∑ d : Dart V, subpay G p s d.1 d.2 := (Fintype.sum_prod_type ..).symm
    _ = ∑ d : Dart V, if sends (p d.1) d.2 then s d.1 else 0 :=
      Fintype.sum_equiv G.involutive.toPerm _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : v = r
      · subst v
        simp [sends, (hp.root_iff r).mp er]
      · have hd : depth (p v) ≠ 0 := fun h => hv (hr.unique ((hp.root_iff v).mpr h) er)
        simp [sends, hd, hv]
  have full : ∑ v, s v = _ := Finset.sum_congr rfl (fun v _ => ht v)
  rw [Finset.sum_add_distrib, eq] at full
  refine Nat.add_right_cancel (m := ∑ v, if v = r then 0 else s v) ?_
  rw [←full]
  conv_lhs => lhs; rw [show s r = ∑ v, if v = r then s v else 0 by simp]
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun v _ => by split <;> simp)
theorem Totals.child_le (ht : Totals G p wt s) (v : V) (i : Port) (hc : child G p v i) :
    s (G.flip (v, i)).1 ≤ s v := by
  have single : subpay G p s v i ≤ ∑ j, subpay G p s v j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [ht v]
  rw [subpay, if_pos hc] at single
  exact single.trans (Nat.le_add_left ..)
theorem Totals.bound [Fintype V] (ht : Totals G p wt s) (hp : Valid G root p)
    (hr : ∃! x, root x = true) (v : V) : s v ≤ ∑ u, wt u :=
  hp.topDown (P := fun v => s v ≤ ∑ u, wt u)
    (fun v e => (ht.root_val hp hr v e).le)
    (fun v i hc ih => (ht.child_le v i hc).trans ih) v
public def start (G : Map V) (p : V → Label M) (s : V → ℕ) (v : V) (i : Port) : ℕ :=
  1 + ∑ j, if j < i then subpay G p s v j else 0
public def Prefix (G : Map V) (root : V → Bool) (p : V → Label M) (s n : V → ℕ) : Prop :=
  ∀ v, (root v = true → n v = 0) ∧
    ∀ i, child G p v i → n (G.flip (v, i)).1 = n v + start G p s v i
theorem prefix_exists (hp : Valid G root p) (s : V → ℕ) :
    ∃ n, Prefix G root p s n := by
  let up (v) := G.flip (v, (p v).2)
  let Φ (n : V → ℕ) (v) := if root v then 0 else n (up v).1 + start G p s (up v).1 (up v).2
  obtain ⟨n, hn, _⟩ := triangular (measure (fun v => depth (p v))).wf Φ (by
    intro v a b hab
    dsimp only [Φ]
    split
    · rfl
    · next hr => rw [hab _ (hp.send_lt (v, (p v).2) ⟨mt (hp.root_iff v).mpr hr, rfl⟩)]
  )
  refine ⟨n, fun v => ⟨fun e => (hn v).trans (if_pos e), fun i hc => ?_⟩⟩
  have hr : ¬root (G.flip (v, i)).1 = true := mt (hp.root_iff _).mp hc.1
  have he : up (G.flip (v, i)).1 = (v, i) := by
    simp [up, ← hc.2]
  exact hn _ |>.trans (by simp [Φ, hr, he])
variable {n : V → ℕ}
theorem Prefix.unique (hn : Prefix G root p s n) (hp : Valid G root p)
    {n' : V → ℕ} (hn' : Prefix G root p s n') : n = n' := by
  funext v
  refine hp.topDown (P := fun v => n v = n' v)
    (fun v e => by rw [(hn v).1 e, (hn' v).1 e])
    (fun v i hc ih => by rw [(hn v).2 i hc, (hn' v).2 i hc, ih]) v
theorem four (a : ℕ) (f : Port → ℕ) (x : ℕ)
    (lo : a < x) (hi : x < a + (1 + ∑ j, f j)) :
    ∃ i : Port, (let b := a + (1 + ∑ j, if j < i then f j else 0)
      b ≤ x ∧ x < b + f i) := by
  by_contra hn
  have h (i) := not_exists.mp hn i
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [Fin.sum_univ_four] at hi h0 h1 h2 h3
  simp +decide only [↓reduceIte] at h0 h1 h2 h3
  omega
theorem Prefix.window (hn : Prefix G root p s n) (ht : Totals G p (fun _ => 1) s)
    (x) (v : V) (lo : n v ≤ x) (hi : x < n v + s v) :
    ∃ y, n y = x := by
  induction v using (measure (fun v => x - n v)).wf.induction with
  | h v ih =>
    rcases lo.eq_or_lt with e | h
    · exact ⟨v, e⟩
    rw [ht v] at hi
    obtain ⟨i, lo', hi'⟩ := four (n v) (subpay G p s v) x h hi
    change n v + start G p s v i ≤ x at lo'
    change x < n v + start G p s v i + subpay G p s v i at hi'
    have hc : child G p v i := by
      by_contra hc
      rw [subpay, if_neg hc] at hi'
      omega
    rw [←(hn v).2 i hc] at lo' hi'
    rw [subpay, if_pos hc] at hi'
    refine ih _ ?_ lo' hi'
    change x - n _ < x - n v
    rw [(hn v).2 i hc, start]
    omega
theorem Prefix.numbering [Fintype V] (hn : Prefix G root p s n)
    (hp : Valid G root p) (ht : Totals G p (fun _ => 1) s)
    (hr : ∃! x, root x = true) :
    Injective n ∧ ∀ v, n v < Nat.card V := by
  obtain ⟨r, er, _⟩ := id hr
  have lower := (hn r).1 er
  have upper : s r = Nat.card V := by simpa [Nat.card_eq_fintype_card] using ht.root_val hp hr r er
  choose f hf using fun i : Fin (Nat.card V) =>
    hn.window ht i.val r (by simp [lower]) (by simpa [lower, upper] using i.isLt)
  have inj : Injective f :=
    fun i j e => Fin.ext ((hf i).symm.trans ((congrArg n e).trans (hf j)))
  have sur : Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨inj, by simp [Nat.card_eq_fintype_card]⟩).2
  constructor
  · intro v w e
    obtain ⟨i, rfl⟩ := sur v
    obtain ⟨j, rfl⟩ := sur w
    rw [hf, hf] at e
    rw [Fin.ext e]
  · intro v
    obtain ⟨i, rfl⟩ := sur v
    rw [hf]
    exact i.isLt
public abbrev Row (M t u : ℕ) := Label M × Fin (t+1) × Fin u
theorem row_card (M t u X : ℕ) (hX : 2 ≤ X) (h : M ≤ X)
    (ht : t + 1 ≤ X^2) (hu : u ≤ X^2) :
    Nat.card (Row M t u) ≤ X^10 := by
  simp only [Row, Label, Port, Nat.card_prod, Nat.card_fin]
  have b : 4 ≤ X^2 := Nat.pow_le_pow_left hX 2
  calc
    _ ≤ X * X^2 * (X^2 * X^2) :=
      Nat.mul_le_mul (Nat.mul_le_mul h b) (Nat.mul_le_mul ht hu)
    _ = X^7 := by simp only [← pow_add]; rw [show X * X^2 = X^(2+1) by rw [pow_succ X 2, mul_comm], ←pow_add]
    _ ≤ X^10 := Nat.pow_le_pow_right (by omega) (by decide)
variable {t u : ℕ}
public def read (e : Env (Row M t u)) (i : Port) : ℕ :=
  if sends (e.nbr i).1.1 (e.nbr i).2 then (e.nbr i).1.2.1.val else 0
public def Check (e : Env (Row M t u)) (r : Bool) (w : ℕ) : Prop :=
  Test (e.map Prod.fst) r ∧ e.self.2.1.val = w + ∑ i, read e i
public def CountCheck (e : Env (Row M t u)) (r : Bool) (w : ℕ) : Prop :=
  Check e r w ∧
  (r = true → e.self.2.2.val = e.self.2.1.val) ∧
  ∀ i, e.self.2.2 = (e.nbr i).1.2.2
public def NameCheck (e : Env (Row M t u)) (r : Bool) : Prop :=
  Check e r 1 ∧
  (r = true → e.self.2.2.val = 0) ∧
  ∀ i, sends (e.nbr i).1.1 (e.nbr i).2 →
    (e.nbr i).1.2.2.val = e.self.2.2.val + (1 + ∑ j, if j < i then read e j else 0)
theorem checked (c : V → Row M t u)
    (h : ∀ v, Check (G.env c v) (root v) (wt v)) :
    Valid G root (fun v => (c v).1) ∧
    Totals G (fun v => (c v).1) wt (fun v => (c v).2.1.val) :=
  ⟨fun v => (h v).1, fun v => (h v).2⟩
theorem checkedPrefix (c : V → Row M t u)
    (h : ∀ v, NameCheck (G.env c v) (root v)) :
    Prefix G root (fun v => (c v).1) (fun v => (c v).2.1.val) (fun v => (c v).2.2.val) :=
  fun v => (h v).2
theorem count [Fintype V] (c : V → Row M t u)
    (hr : ∃! x, root x = true)
    (h : ∀ v, CountCheck (G.env c v) (root v) (wt v)) (v : V) :
    (c v).2.2.val = ∑ u, wt u := by
  obtain ⟨hp, ht⟩ := checked (wt := wt) c fun v => (h v).1
  obtain ⟨r, er, _⟩ := id hr
  have const := (hp.preconn hr v r).const (fun x => (c x).2.2)
    (fun d => (h d.1).2.2 d.2)
  exact (congrArg Fin.val const).trans (((h r).2.1 er).trans (ht.root_val hp hr r er))
public def sumScheme (M B : ℕ) : SumScheme M B where
  alphabet := Row M (M*B) (M*B+1)
  finite := inferInstance
  card := by
    have ht : M*B + 1 ≤ (M+B+2)^2 := by rw [pow_two, mul_add, mul_add, add_mul, add_mul, add_mul, add_mul]; omega
    exact row_card _ _ _ _ (by omega) (by omega) ht ht
  test := CountCheck
  total r := r.2.2.val
  valid {V} _ G root hm hr hg wt hw := by
    let := Fintype.ofFinite V
    have hb : ∑ u, wt u ≤ M*B := calc
      _ ≤ ∑ _u : V, B := Finset.sum_le_sum fun u _ => hw u
      _ ≤ _ := by simpa [Nat.card_eq_fintype_card] using Nat.mul_le_mul_right B hm
    obtain ⟨p, hp⟩ := exists_valid hm hg hr
    obtain ⟨s, ht, uniq⟩ := totals hp wt
    let c (v : V) : Row M (M*B) (M*B+1) :=
      (p v, ⟨s v, Nat.lt_succ_of_le ((ht.bound hp hr v).trans hb)⟩, ⟨_, Nat.lt_succ_of_le hb⟩)
    refine ⟨c, fun v => ⟨⟨hp v, ht v⟩, fun e => (ht.root_val hp hr v e).symm, fun _ => rfl⟩, ?_⟩
    intro b hb'
    obtain ⟨hp', ht'⟩ := checked (wt := wt) b fun v => (hb' v).1
    have p_eq := hp'.unique hp
    rw [p_eq] at ht'
    exact funext fun v => Prod.ext (congrFun p_eq v)
      (Prod.ext (Fin.ext (congrFun (uniq _ ht') v)) (Fin.ext (count b hr hb' v)))
  sound _ _ hr _ b hb' v := count b hr hb' v
public def nameScheme (M : ℕ) : NameScheme M where
  alphabet := Row M M M
  finite := inferInstance
  card := by
    have ht : M+1 ≤ (M+2)^2 := by rw [pow_two, mul_add]; omega
    exact row_card _ _ _ _ (by omega) (by omega) ht (by omega)
  test := NameCheck
  name r := r.2.2
  valid {V} _ G root hm hr hg := by
    let := Fintype.ofFinite V
    obtain ⟨p, hp⟩ := exists_valid hm hg hr
    obtain ⟨s, ht, uniq⟩ := totals hp (fun _ => 1)
    obtain ⟨n, hn⟩ := prefix_exists hp s
    have rangeS (v) : s v < M+1 := by
      have hs := ht.bound hp hr v
      simpa [Nat.card_eq_fintype_card] using Nat.lt_succ_of_le
        ((show s v ≤ Nat.card V by simpa [Nat.card_eq_fintype_card] using hs).trans hm)
    let c (v) : Row M M M := (p v, ⟨s v, rangeS v⟩,
      ⟨n v, lt_of_lt_of_le ((hn.numbering hp ht hr).2 v) hm⟩)
    refine ⟨c, fun v => ⟨⟨hp v, ht v⟩, hn v⟩, ?_⟩
    intro b hb
    obtain ⟨hp', ht'⟩ := checked (wt := fun _ => 1) b fun v => (hb v).1
    have p_eq := hp'.unique hp
    rw [p_eq] at ht'
    have s_eq := uniq _ ht'
    have hn' := checkedPrefix b hb
    rw [p_eq, s_eq] at hn'
    exact funext fun v => Prod.ext (congrFun p_eq v)
      (Prod.ext (Fin.ext (congrFun s_eq v)) (Fin.ext (congrFun (hn'.unique hp hn) v)))
  sound {V} _ G root hr c hc := by
    let := Fintype.ofFinite V
    obtain ⟨hp, ht⟩ := checked (wt := fun _ => 1) c fun v => (hc v).1
    have hn := checkedPrefix c hc
    have inj : Injective (fun v => (c v).2.2) :=
      fun _ _ e => (hn.numbering hp ht hr).1 (congrArg Fin.val e)
    exact ⟨hp.preconn hr, inj, by simpa using Nat.card_le_card_of_injective _ inj⟩
  rooted G root c hc v := by
    obtain ⟨hp, ht⟩ := checked (wt := fun _ => 1) c fun v => (hc v).1
    obtain ⟨r, er, _⟩ := (hp.path v).reached
    exact ⟨r, er⟩
end Parent
end Separator
theorem HasNames.assemblyStep : HasNames :=
  ⟨fun M => ⟨Separator.Parent.nameScheme M⟩, fun M B => ⟨Separator.Parent.sumScheme M B⟩⟩
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorBlock ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Separator
open Function Finset
namespace Block
variable {M : ℕ} {V A : Type}
public def mask (e : Env (Fin M × A)) : Env A :=
  ⟨e.self.2, fun t => if (e.nbr t).1.1 = e.self.1 then
    ((e.nbr t).1.2, (e.nbr t).2) else (e.self.2, t)⟩
theorem masked (G : Map V) (p : V → Fin M) (L : V → A)
    (i : Fin M) (x : {v // p v = i}) :
    mask (G.env (fun v => (p v, L v)) x) =
      (G.induce (p · = i)).env (fun v => L v.val) x := by
  refine Env.ext rfl ?_
  funext t
  simp only [mask, Map.env_self, Map.env_nbr, x.property]
  split
  · next h => rw [G.induce_flip_of_pos (p · = i) (x, t) h]
  · next h => rw [G.induce_flip_of_neg (p · = i) (x, t) h]
variable {G : Map V} {n p : V → Fin M}
theorem fiberRoot (hn : Injective n) (hp : Led G n p)
    (i) (x : {v // p v = i}) :
    ∃! y : {v // p v = i}, decide (n y = p y) = true := by
  simp only [decide_eq_true_eq, show ∀ y : {v // p v = i}, p y = i from Subtype.property]
  obtain ⟨y, hy, hy'⟩ := hp.leader x
  exact ⟨⟨y, hy.trans x.property⟩, hy'.trans x.property,
    fun _ h => Subtype.ext (hn (h.trans (hy'.trans x.property).symm))⟩
section aggregate
variable {B : ℕ} (S : SumScheme M B)
public def Checks (G : Map V) (n p : V → Fin M) (w : V → ℕ)
    (a : V → S.alphabet) : Prop :=
  ∀ v, S.test (mask (G.env (fun v => (p v, a v)) v)) (decide (n v = p v)) (w v)
public def onFiber (G : Map V) (n p : V → Fin M) (w : V → ℕ)
    (i) (b : {v // p v = i} → S.alphabet) : Prop :=
  ∀ x, S.test ((G.induce (p · = i)).env b x) (decide (n x = p x)) (w x)
theorem checks_iff (G : Map V) (n p : V → Fin M) (w : V → ℕ) (a) :
    Checks S G n p w a ↔ ∀ i, onFiber S G n p w i (fun v => a v.val) := by
  simp_rw [onFiber, ← masked]
  exact ⟨fun h _ v => h v, fun h v => h (p v) ⟨v, rfl⟩⟩
variable [Fintype V]
theorem chk (hn : Injective n) (hp : Led G n p)
    (w : V → ℕ) (hw : ∀ v, w v ≤ B) :
    ∃! a, Checks S G n p w a := by
  have each (i) : ∃! b, onFiber S G n p w i b := by
    cases isEmpty_or_nonempty {v // p v = i} with
    | inl h => exact ⟨isEmptyElim, fun x => isEmptyElim x, fun _ _ => Subsingleton.elim ..⟩
    | inr h =>
      obtain ⟨x⟩ := h
      exact S.valid _ _
        (by simpa using Nat.card_le_card_of_injective (fun y : {v // p v = i} => n y) (hn.comp Subtype.val_injective))
        (fiberRoot hn hp i x) (hp.part i) _ (fun y => hw y)
  choose b hb uniq using each
  let a v := b (p v) ⟨v, rfl⟩
  simp_rw [checks_iff]
  refine ⟨a, fun i => ?_, fun a' h => funext fun v => congrFun (uniq _ _ (h (p v))) ⟨v, rfl⟩⟩
  have : (fun x => a x.val) = b i := by
    funext x
    rcases x with ⟨v, rfl⟩
    rfl
  rw [this]
  exact hb i
theorem total (hn : Injective n) (hp : Led G n p)
    (w : V → ℕ) {a} (ha : Checks S G n p w a) (v) :
    S.total (a v) = ∑ u, if p u = p v then w u else 0 := by
  let x : {u // p u = p v} := ⟨v, rfl⟩
  refine (S.sound _ _ (fiberRoot hn hp _ x) (fun y => w y)
    (fun y => a y) ((checks_iff ..).mp ha (p v)) x).trans ?_
  rw [← sum_filter]
  exact (sum_subtype _ (by simp) w).symm
end aggregate
public structure System (M B : ℕ) (A St : Type) where
  weight : Env (Fin M × A) → St → ℕ
  bound : ∀ e s, weight e s ≤ B
  check : Fin M → A → (St → ℕ) → Prop
variable {B : ℕ} {St : Type} (S : SumScheme M B) (R : System M B A St)
public def pay (G : Map V) (p : V → Fin M) (a : V → A) (s : St) (v : V) : ℕ :=
  R.weight (G.env (fun u => (p u, a u)) v) s
public def tot [Fintype V] (G : Map V) (p : V → Fin M) (a : V → A)
    (i : Fin M) (s : St) : ℕ :=
  ∑ v, if p v = i then pay R G p a s v else 0
public def Solution [Fintype V] (G : Map V) (p : V → Fin M) (h : Fin M → A) : Prop :=
  ∀ i, R.check i (h i) (tot R G p (h ∘ p) i)
public abbrev Label (A St : Type) := A × (St → S.alphabet)
public def Test (e : Env (Fin M × Fin M × Label S A St)) : Prop :=
  let head := e.map fun r => (r.2.1, r.2.2.1)
  (∀ t, (head.nbr t).1.1 = head.self.1 → head.self.2 = (head.nbr t).1.2) ∧
  (∀ s, S.test (mask (e.map fun r => (r.2.1, r.2.2.2 s)))
    (decide (e.self.1 = head.self.1)) (R.weight head s)) ∧
  R.check head.self.1 head.self.2 (fun s => S.total (e.self.2.2.2 s))
public def Valid (G : Map V) (n p : V → Fin M) (c : V → Label S A St) : Prop :=
  ∀ v, Test S R (G.env (fun u => (n u, p u, c u)) v)
variable {S R} {c : V → Label S A St}
theorem Valid.agree (hc : Valid S R G n p c) (hp : Led G n p)
    (x y : V) (eq : p x = p y) :
    (c x).1 = (c y).1 := by
  apply (hp.part (p y) ⟨x, eq⟩ ⟨y, rfl⟩).const (fun v => (c v).1)
  intro d
  by_cases e : p (G.flip (d.1.val, d.2)).1 = p y
  · rw [G.induce_flip_of_pos _ d e]
    exact (hc d.1).1 d.2 (e.trans d.1.property.symm)
  · rw [G.induce_flip_of_neg _ d e]
theorem Valid.chk (hc : Valid S R G n p c) (s) :
    Checks S G n p (pay R G p (fun v => (c v).1) s) (fun v => (c v).2 s) :=
  fun v => (hc v).2.1 s
variable [Fintype V]
theorem Valid.solution (hc : Valid S R G n p c)
    (hn : Injective n) (hp : Led G n p) (exists_sol : ∃ h, Solution R G p h) :
    ∃ h, Solution R G p h ∧ (fun v => (c v).1) = h ∘ p := by
  classical
  obtain ⟨h₀, h₀ok⟩ := exists_sol
  let h (i) := if e : ∃ v, p v = i then (c e.choose).1 else h₀ i
  have eq (v) : (c v).1 = h (p v) := by
    have e : ∃ u, p u = p v := ⟨v, rfl⟩
    rw [show h _ = _ from dif_pos e]
    exact hc.agree hp v _ e.choose_spec.symm
  have eq' : (fun v => (c v).1) = h ∘ p := funext eq
  refine ⟨h, fun i => ?_, eq'⟩
  by_cases e : ∃ v, p v = i
  · obtain ⟨v, rfl⟩ := e
    rw [← eq v, ← eq']
    have totals : (fun s => S.total ((c v).2 s)) = tot R G p (fun v => (c v).1) (p v) :=
      funext fun s => total S hn hp _ (hc.chk s) v
    rw [← totals]
    exact (hc v).2.2
  · have totals : tot R G p (h ∘ p) i = tot R G p (h₀ ∘ p) i := by
      funext s
      simp [tot, not_exists.mp e]
    rw [totals, show h i = _ from dif_neg e]
    exact h₀ok i
variable (S)
theorem compile (hn : Injective n) (hp : Led G n p)
    (ok : ∃! h, Solution R G p h) :
    ∃! c, Valid S R G n p c := by
  obtain ⟨h, hh⟩ := ok.exists
  choose payCert pass uniq using fun s =>
    chk S hn hp (pay R G p (h ∘ p) s) (fun _ => R.bound ..)
  let c v := (h (p v), fun s => payCert s v)
  refine ⟨c, fun v => ⟨fun _ e => congrArg h e.symm, fun s => pass s v, ?_⟩, ?_⟩
  · have totals : (fun s => S.total (payCert s v)) = tot R G p (h ∘ p) (p v) :=
      funext fun s => total S hn hp _ (pass s) v
    exact totals.symm ▸ hh (p v)
  · intro d hd
    obtain ⟨h', hh', eq⟩ := hd.solution hn hp ok.exists
    obtain rfl := ok.unique hh hh'
    funext v
    refine Prod.ext (congrFun eq v) (funext fun s => ?_)
    exact congrFun (uniq s _ (eq ▸ hd.chk s)) v
end Block
end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorDecision ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Separator
open Finset
public abbrev Trial := Fin 1024
variable {M : ℕ}
public def Hit (fallback : Fin M) (k : Trial) (d : ℕ) (x : Fin M) (below mass : ℕ) : Prop :=
  (d = 0 → x = fallback) ∧
  (d ≠ 0 → 1024 * below ≤ k.val * d ∧ k.val * d < 1024 * (below + mass))
section histogram
variable (w : Fin M → ℕ)
public def below (x : Fin M) : ℕ := ∑ j, if j < x then w j else 0
theorem below_plus (x : Fin M) :
    below w x + w x = ∑ j, if j ≤ x then w j else 0 := by
  rw [below, show w x = ∑ j, if j = x then w j else 0 by simp, ←sum_add_distrib]
  exact sum_congr rfl fun j _ => by split_ifs <;> omega
theorem below_lt {x y : Fin M} (h : x < y) : below w x + w x ≤ below w y := by
  rw [below_plus]
  exact sum_le_sum fun j _ => by split_ifs <;> omega
theorem window (i : ℕ) (t : Fin M)
    (h : i < 1024 * (below w t + w t)) :
    ∃ x, 1024 * below w x ≤ i ∧ i < 1024 * (below w x + w x) := by
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    rcases le_or_gt (1024 * below w t) i with hi | hi
    · exact ⟨t, hi, h⟩
    have pos : 0 < t.val := by
      by_contra he
      have : below w t = 0 := sum_eq_zero fun j _ => if_neg (by omega)
      omega
    let x : Fin M := ⟨t.val-1, by omega⟩
    have : x.val = t.val - 1 := rfl
    apply ih x (by omega)
    rw [below_plus, show (∑ j, if j ≤ x then w j else 0) = below w t from
      sum_congr rfl fun j _ => if_congr (by omega) rfl rfl]
    exact hi
theorem hit (i : Fin M) (k : Trial) :
    ∃! x, Hit i k (∑ j, w j) x (below w x) (w x) := by
  by_cases hd : (∑ j, w j) = 0
  · simp [Hit, hd]
  let last : Fin M := ⟨M-1, by have := i.isLt; omega⟩
  have : last.val = M-1 := rfl
  obtain ⟨x, hx, hx'⟩ := window w (k.val * ∑ j, w j) last (by
    rw [below_plus]
    rw [show (∑ j, if j ≤ last then w j else 0) = ∑ j, w j from
      sum_congr rfl fun j _ => if_pos (by omega)]
    exact Nat.mul_lt_mul_of_pos_right k.isLt (Nat.pos_of_ne_zero hd))
  refine ⟨x, ⟨fun e => (hd e).elim, fun _ => ⟨hx, hx'⟩⟩, ?_⟩
  intro y hy
  obtain ⟨hy, hy'⟩ := hy.2 hd
  rcases lt_trichotomy y x with lt|eq|gt
  · have := below_lt w lt; omega
  · exact eq
  · have := below_lt w gt; omega
public def quantile (i : Fin M) (k : Trial) : Fin M := (hit w i k).exists.choose
theorem hit_iff (i : Fin M) (k : Trial) (x) :
    Hit i k (∑ j, w j) x (below w x) (w x) ↔ x = quantile w i k :=
  ⟨fun h => (hit w i k).unique h (hit w i k).exists.choose_spec,
   fun e => e.symm ▸ (hit w i k).exists.choose_spec⟩
theorem heavy_quantile (i x : Fin M) (h : ∑ j, w j < 1024 * w x) :
    ∃ k, x = quantile w i k := by
  let d := ∑ j, w j
  change d < _ at h
  let t := below w x + w x
  have ht : t ≤ d := by
    rw [show t = _ from below_plus w x]
    exact sum_le_sum fun _ _ => by split <;> omega
  have hd : 0 < d := by dsimp only [t] at ht; omega
  have ht' : 0 < t := by dsimp only [t]; omega
  let k := (1024*t-1)/d
  have hk : k < 1024 := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
  refine ⟨⟨k, hk⟩, (hit_iff ..).mp ⟨fun e => (hd.ne' e).elim, fun _ => ?_⟩⟩
  change 1024 * below w x ≤ k*d ∧ k*d < 1024*t
  have k1 : k*d ≤ 1024*t-1 := Nat.div_mul_le_self ..
  have k2 : 1024*t-1 < (k+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self k)
  rw [add_mul, one_mul] at k2
  have : t = below w x + w x := rfl
  omega
end histogram
public def Pick (i : Fin M) (q : Trial → Fin M) (P : Trial → Prop) (x : Fin M) : Prop :=
  ((∀ k, ¬P k) ∧ x = i) ∨
  ∃ k, P k ∧ x = q k ∧ ∀ l, P l → k ≤ l
theorem pick (i : Fin M) (q : Trial → Fin M) (P : Trial → Prop) :
    ∃! x, Pick i q P x := by
  by_cases h : ∃ k, P k
  · obtain ⟨k, hk, min⟩ := wellFounded_lt.has_min {k | P k} h
    refine ⟨q k, .inr ⟨k, hk, rfl, fun l hl => not_lt.mp (min l hl)⟩, ?_⟩
    rintro y (⟨no, _⟩ | ⟨l, hl, rfl, min'⟩)
    · exact (no k hk).elim
    · rw [le_antisymm (min' k hk) (not_lt.mp (min l hl))]
  · have := not_exists.mp h
    simp [Pick, this]
public abbrev Before (i j : Fin M) (h h' : ℕ) := h' < h ∨ (h = h' ∧ i < j)
theorem before_wf (h : Fin M → ℕ) :
    WellFounded (fun i j => Before i j (h i) (h j)) := by
  let r i j := Before i j (h i) (h j)
  have : IsTrans _ r := ⟨by intros; unfold r Before at *; omega⟩
  have : Std.Irrefl r := ⟨by intros; unfold r Before at *; omega⟩
  exact Finite.wellFounded_of_trans_of_irrefl r
variable {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ)
public def targets (i : Fin M) : Trial → Fin M := quantile (wt G p i) i
public def Ok (f : Fin M → Fin M) (i j : Fin M) : Prop :=
  Before j i (load G p Q j) (load G p Q i) ∧ f j = j ∧
  load G p Q i < 1024 * Q * wt G p i j
public def Rule (f : Fin M → Fin M) : Prop :=
  ∀ i, Pick i (targets G p i) (fun k => Ok G p Q f i (targets G p i k)) (f i)
theorem rule : ∃! f, Rule G p Q f := by
  cases isEmpty_or_nonempty (Fin M)
  · exact ⟨id, fun i => isEmptyElim i, fun _ _ => funext fun i => isEmptyElim i⟩
  let q := targets G p
  let P f i k := Ok G p Q f i (q i k)
  let F f i := (pick i (q i) (P f i)).exists.choose
  have hF f i : Pick i (q i) (P f i) (F f i) := (pick ..).exists.choose_spec
  have fix : ∃! f, ∀ i, f i = F f i := by
    refine triangular (before_wf (load G p Q)) F ?_
    intro i f g h
    refine (pick i (q i) (P f i)).unique (hF f i) ?_
    have : P f i = P g i := funext fun k => by
      dsimp [P, Ok]
      refine propext (and_congr_right fun e => ?_)
      rw [h _ e]
    rw [this]
    exact hF g i
  obtain ⟨f, hf, uniq⟩ := fix
  refine ⟨f, fun i => ?_, fun g hg => uniq g fun i => ?_⟩
  · rw [hf i]
    exact hF f i
  · exact (pick ..).unique (hg i) (hF g i)
theorem targeted (i j)
    (h : load G p Q i < 1024 * Q * wt G p i j) :
    ∃ k, j = targets G p i k := by
  apply heavy_quantile
  change degree G p i < _
  apply lt_of_not_ge
  intro le
  apply h.not_ge
  rw [mul_comm 1024 Q, mul_assoc]
  exact (Nat.mul_le_mul_left Q le).trans (Nat.le_add_right ..)
variable {G p Q} {f : Fin M → Fin M}
theorem Rule.ok (h : Rule G p Q f) (i) (hi : f i ≠ i) :
    Ok G p Q f i (f i) := by
  rcases h i with ⟨_, e⟩ | ⟨_, ok, e, _⟩
  · exact (hi e).elim
  · rwa [e]
theorem Rule.no (h : Rule G p Q f) (i j) (hi : f i = i) :
    ¬Ok G p Q f i j := by
  intro ok
  obtain ⟨k, rfl⟩ := targeted G p Q i j ok.2.2
  rcases h i with ⟨no, _⟩ | ⟨l, ok', e, _⟩
  · exact no k ok
  · rw [e.symm.trans hi] at ok'
    have := ok'.1
    unfold Before at this
    omega
theorem Rule.light (h : Rule G p Q f) (i j) (hi : f i = i) (hj : f j = j)
    (first : Before j i (load G p Q j) (load G p Q i)) :
    1024 * Q * wt G p i j ≤ load G p Q i :=
  le_of_not_gt (fun gt => h.no i j hi ⟨first, hj, gt⟩)
theorem Rule.step (h : Rule G p Q f) : Step G p Q f where
  idem i := by
    by_cases e : f i = i
    · rw [e, e]
    · exact (h.ok i e).2.1
  heavy i e := (h.ok i e).2.2
  light i j hi hj := by
    by_cases he : i = j
    · simp [wt, he]
    by_cases first : Before j i (load G p Q j) (load G p Q i)
    · exact h.light i j hi hj first
    · rw [wt_symm]
      unfold Before at first
      exact (h.light j i hj hi (by unfold Before; omega)).trans (by omega)
end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorRound ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Separator.Round
open Function Finset
variable {M : ℕ}
public abbrev Header (M : ℕ) := Fin M × Fin (M+1) × Fin (4*M+1) × (Trial → Fin M)
public def volOf (a : Header M) : ℕ := a.2.1.val
public def degOf (a : Header M) : ℕ := a.2.2.1.val
public def targetsOf (a : Header M) := a.2.2.2
public def loadOf (Q : ℕ) (a : Header M) := Q * degOf a + volOf a
public abbrev DartStat := Option (Trial ⊕ Trial ⊕ Trial)
public abbrev Stat := Option DartStat
public abbrev less (k : Trial) : DartStat := some (.inl k)
public abbrev mass (k : Trial) : DartStat := some (.inr (.inl k))
public abbrev eligible (k : Trial) : DartStat := some (.inr (.inr k))
public def counts (Q : ℕ) (i : Fin M) (a : Header M) (j : Fin M) (b : Header M) :
    DartStat → Prop
  | none => True
  | some (.inl k) => j < targetsOf a k
  | some (.inr (.inl k)) => j = targetsOf a k
  | some (.inr (.inr k)) => j = targetsOf a k ∧
      Before j i (loadOf Q b) (loadOf Q a) ∧ b.1 = j
open Classical in
public def weight (Q : ℕ) (e : Env (Fin M × Header M)) : Stat → ℕ
  | none => 1
  | some s => ∑ t : Port, if e.self.1 ≠ (e.nbr t).1.1 ∧
      counts Q e.self.1 e.self.2 (e.nbr t).1.1 (e.nbr t).1.2 s then 1 else 0
public def Check (Q : ℕ) (i : Fin M) (a : Header M) (z : Stat → ℕ) : Prop :=
  volOf a = z none ∧ degOf a = z (some none) ∧
  (∀ k, Hit i k (degOf a) (targetsOf a k)
    (z (some (less k))) (z (some (mass k)))) ∧
  Pick i (targetsOf a) (fun k => loadOf Q a < 1024 * Q * z (some (eligible k))) a.1
public def system (M Q : ℕ) : Block.System M 4 (Header M) Stat where
  weight := weight Q
  bound e s := by
    cases s with
    | none => exact (by decide : 1 ≤ 4)
    | some s =>
      conv_rhs => rw [show 4 = ∑ _t : Port, (1:ℕ) by simp [Port]]
      exact sum_le_sum fun t _ => by split <;> omega
  check := Check Q
variable {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ)
  (h : Fin M → Header M)
public abbrev total := Block.tot (system M Q) G p (h ∘ p)
theorem totalVol (i) : total G p Q h i none = vol p i := rfl
open Classical in
theorem census (i) (s : DartStat) :
    total G p Q h i (some s) =
      ∑ j, if counts Q i (h i) j (h j) s then wt G p i j else 0 := by
  rw [hist G p i (fun j => counts Q i (h i) j (h j) s)]
  refine sum_congr rfl fun v _ => ?_
  split
  · next e =>
      rw [←e]
      rfl
  · rfl
theorem totalDeg (i) : total G p Q h i (some none) = degree G p i := by
  simp [census, counts, degree]
theorem totalLess (i k) :
    total G p Q h i (some (less k)) = below (wt G p i) (targetsOf (h i) k) := by
  classical
  rw [census, below]
  exact sum_congr rfl fun _ _ => by apply if_congr <;> rfl
theorem totalMass (i k) :
    total G p Q h i (some (mass k)) = wt G p i (targetsOf (h i) k) := by
  rw [census, sum_eq_single_of_mem (targetsOf (h i) k) (mem_univ _)]
  · rw [if_pos]; rfl
  · exact fun _ _ e => by rw [if_neg]; exact e
theorem totalElig (i k) :
    let j := targetsOf (h i) k
    total G p Q h i (some (eligible k)) =
      if Before j i (loadOf Q (h j)) (loadOf Q (h i)) ∧ (h j).1 = j then wt G p i j else 0 := by
  classical
  intro j
  rw [census, sum_eq_single_of_mem j (mem_univ _)]
  · apply if_congr
    · exact and_iff_right rfl
    · rfl
    · rfl
  · intro _ _ hj
    rw [if_neg]; exact fun e => hj e.1
theorem solution_iff :
    Block.Solution (system M Q) G p h ↔
    (∀ i, volOf (h i) = vol p i) ∧
    (∀ i, degOf (h i) = degree G p i) ∧
    (∀ i, targetsOf (h i) = targets G p i) ∧
    Rule G p Q (fun i => (h i).1) := by
  change (∀ i, Check Q i (h i) (total G p Q h i)) ↔ _
  simp only [Check, totalVol, totalDeg, totalLess, totalMass, forall_and]
  refine and_congr_right fun hv => and_congr_right fun hd => ?_
  simp only [hd, degree, hit_iff, ←funext_iff]
  refine and_congr_right fun ht => ?_
  have ht (i) : targetsOf (h i) = targets G p i := congrFun ht i
  have hl (i) : loadOf Q (h i) = load G p Q i := by rw [loadOf, hv, hd]; rfl
  have ok (i k) : loadOf Q (h i) < 1024 * Q * total G p Q h i (some (eligible k)) ↔
      Ok G p Q (fun j => (h j).1) i (targets G p i k) := by
    rw [totalElig, ht, hl, hl, Ok, ← and_assoc]
    split
    · next h => exact (and_iff_right h).symm
    · next h => simp [h]
  simp only [ok, ht]
  rfl
theorem solved {n : V → Fin M} (hn : Injective n) :
    ∃! a, Block.Solution (system M Q) G p a := by
  have small (i) : vol p i ≤ M := by
    rw [vol_card]
    simpa using Nat.card_le_card_of_injective (fun v : {v // p v = i} => n v)
      (hn.comp Subtype.val_injective)
  obtain ⟨f, hf, uniq⟩ := rule G p Q
  let a (i) : Header M := (f i, ⟨vol p i, Nat.lt_succ_of_le (small i)⟩,
    ⟨degree G p i, Nat.lt_succ_of_le ((degree_le ..).trans (Nat.mul_le_mul_left _ (small i)))⟩,
    targets G p i)
  simp_rw [solution_iff]
  refine ⟨a, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, hf⟩, ?_⟩
  rintro b ⟨v, d, t, r⟩
  exact funext fun i => Prod.ext (congrFun (uniq _ r) i)
    (Prod.ext (Fin.ext (v i)) (Prod.ext (Fin.ext (d i)) (t i)))
public abbrev sums (M : ℕ) := Parent.sumScheme M 4
public abbrev Label (M : ℕ) := Block.Label (sums M) (Header M) Stat
public def merge (r : Label M) : Fin M := r.1.1
public def Test : Env (Fin M × Fin M × Label M) → Prop := Block.Test (sums M) (system M Q)
variable {G p}
public def Valid (G : Map V) (n p : V → Fin M) (Q : ℕ) (c : V → Label M) :=
  ∀ v, Test Q (G.env (fun u => (n u, p u, c u)) v)
variable {n : V → Fin M}
theorem valid (hn : Injective n) (hp : Led G n p) :
    ∃! c, Valid G n p Q c :=
  Block.compile (sums M) hn hp (solved G p Q hn)
theorem step (hn : Injective n) (hp : Led G n p) {c} (hc : Valid G n p Q c) :
    ∃ f, Step G p Q f ∧ ∀ v, merge (c v) = f (p v) := by
  obtain ⟨h, ok, eq⟩ := Block.Valid.solution (S := sums M) hc hn hp (solved G p Q hn).exists
  exact ⟨_, ((solution_iff ..).mp ok).2.2.2.step, fun v => congrArg Prod.fst (congrFun eq v)⟩
theorem stat_card : Nat.card Stat = 3074 := by
  simp [Nat.card_eq_fintype_card, Stat, DartStat, Trial]
public def expn := 1028 + 30 * 3074
theorem card (M : ℕ) : Nat.card (Label M) ≤ (M+2)^expn := by
  rw [Nat.card_prod, Nat.card_fun, stat_card, expn, pow_add, pow_mul]
  apply Nat.mul_le_mul
  · simp only [Header, Nat.card_prod, Nat.card_fin, Nat.card_fun, Trial]
    rw [show 1028 = 1 + (1 + (2 + 1024)) from rfl, pow_add, pow_add, pow_add, pow_one]
    generalize 1024 = z
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega)
      (Nat.mul_le_mul (by rw [pow_two, mul_add, add_mul]; omega)
        (Nat.pow_le_pow_left (by omega : M ≤ M+2) z)))
  · generalize 3074 = z
    refine Nat.pow_le_pow_left ((sums M).card.trans ?_) _
    rw [show 30 = 3 * 10 from rfl, pow_mul]
    apply Nat.pow_le_pow_left
    rw [show 3=2+1 from rfl, pow_succ]
    have : 4 ≤ (M+2)^2 := Nat.pow_le_pow_left (by omega : 2 ≤ M+2) 2
    exact le_trans (by omega) (Nat.mul_le_mul_right (M+2) this)
end Separator.Round
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorConstruction ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Separator
open Function
public abbrev Label (M t : ℕ) := (Fin (t+1) → Fin M) × (Fin t → Round.Label M)
variable {M t : ℕ}
public def Test (Q : ℕ) (e : Env (Fin M × Label M t)) : Prop :=
  e.self.2.1 0 = e.self.1 ∧
  ∀ i : Fin t,
    Round.Test Q (e.map fun r => (r.1, r.2.1 i.castSucc, r.2.2 i)) ∧
    e.self.2.1 i.succ = Round.merge (e.self.2.2 i)
public def key (r : Label M t) := r.1 (Fin.last t)
variable {V : Type} [Fintype V]
public def Valid (G : Map V) (n : V → Fin M) (Q : ℕ) (s : V → Label M t) :=
  ∀ v, Test Q (G.env (fun v => (n v, s v)) v)
variable (G : Map V) (n : V → Fin M)
theorem certificate (hn : Injective n) (Q b : ℕ)
    {a K : ℕ} (ha : 2*a ≤ Q) (hb : 4 * Q ≤ 2^b)
    (hK : 1025^(4096*b) * (Q*4+1) ≤ K) :
    (∃! s : V → Label M (4096*b), Valid G n Q s) ∧
    ∀ s : V → Label M (4096*b), Valid G n Q s → Cut G n (key ∘ s) a K := by
  let P := {p // Led G n p}
  choose c ok uniq using fun p : P => Round.valid Q hn p.property
  choose f step eq using fun p : P => Round.step Q hn p.property (ok p)
  let init : P := ⟨n, .base _ _ hn⟩
  let go (p : P) : P := ⟨fun v => f p (p.val v), (step p).led p.property⟩
  let p : ℕ → P := Nat.rec init (fun _ => go)
  have peq (i) (v) : (p (i+1)).val v = Round.merge (c (p i) v) :=
    (eq (p i) v).symm
  let t := 4096*b
  let s (v) : Label M t := (fun i => (p i.val).val v, fun i => c (p i.val) v)
  have hs : Valid G n Q s := fun v => ⟨rfl, fun i => ⟨ok (p i.val) v, peq i.val v⟩⟩
  have only (w : V → Label M t) (hw : Valid G n Q w) : w = s := by
    let correct (i : Fin (t+1)) := (fun v => (w v).1 i) = (p i.val).val
    have rd (i : Fin t) (hi : correct i.castSucc) :
        (fun v => (w v).2 i) = c (p i.val) := by
      apply uniq (p i.val)
      have hi : (fun v => (w v).1 i.castSucc) = (p i.val).val := hi
      rw [←hi]
      exact fun v => ((hw v).2 i).1
    have all (i : Fin (t+1)) : correct i := by
      induction i using Fin.induction with
      | zero => exact funext fun v => (hw v).1
      | succ i ih =>
          refine funext fun v => (((hw v).2 i).2.trans ?_).trans (peq i.val v).symm
          exact congrArg Round.merge (congrFun (rd i ih) v)
    funext v
    exact Prod.ext (funext fun i => congrFun (all i) v)
      (funext fun i => congrFun (rd i (all _)) v)
  refine ⟨⟨s, hs, only⟩, fun w hw => ?_⟩
  rw [only w hw]
  exact iterates G n hn (fun i => (p i).val) rfl
    (fun i _ => ⟨_, step (p i), rfl⟩) ha hb hK
public def scheme (M Q b : ℕ)
    {a K : ℕ} (ha : 2*a ≤ Q) (hb : 4 * Q ≤ 2^b)
    (hK : 1025^(4096*b) * (Q*4+1) ≤ K) : SepScheme M a K where
  alphabet := Label M (4096*b)
  finite := inferInstance
  test := Test Q
  key := key
  valid {V} _ G n hn := by
    let := Fintype.ofFinite V
    exact (certificate G n hn Q b ha hb hK).1
  cut {V} _ G n hn := by
    let := Fintype.ofFinite V
    exact (certificate G n hn Q b ha hb hK).2
theorem card (M t : ℕ) :
    Nat.card (Label M t) ≤ (M+2)^(t+1 + Round.expn * t) := by
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fun,
    Nat.card_fin, Nat.card_fin, Nat.card_fin, pow_add (M+2), pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
    (Nat.pow_le_pow_left (Round.card M) _)
end Separator
open Separator in
theorem HasSeparator.assemblyStep : HasSeparator where
  scheme a := by
    let Q := 2*a
    let b := 4*Q
    have hb : 4 * Q ≤ 2^b := (Nat.lt_two_pow_self).le
    refine ⟨1025^(4096*b) * (Q*4+1), _, ?_, fun M =>
      ⟨Separator.scheme M Q b le_rfl hb le_rfl, Separator.card M (4096*b)⟩⟩
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorFast ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Separator.Fast
open Graded
variable {M Q t : ℕ} {σ : Type} {S : Source σ}
public abbrev port := Codec.fin 4
public structure Info (S : Source σ) (n : ℕ) {α : Type} (c : Codec α) (e : σ → Env α) : Prop where
  self : Access S n c (fun s => (e s).self)
  nbr i : Access S n c (fun s => ((e s).nbr i).1)
  side i : Access S n port (fun s => ((e s).nbr i).2)
theorem ports {b : Budget} : Nat.card Port ≤ b.fuel 0 := by
  rw [Nat.card_fin]; exact le_trans (by decide) (b.big _)
theorem trials {b : Budget} : Nat.card Trial ≤ b.fuel 0 := by
  rw [Nat.card_fin]; exact le_trans (by decide) (b.big _)
theorem stats {b : Budget} : Nat.card Round.Stat ≤ b.fuel 0 := by
  rw [Round.stat_card]; exact le_trans (by decide) (b.big _)
theorem four {b : Budget} : 4 ≤ 2 ^ b.fuel 0 :=
  le_trans (le_trans (by decide) (b.big _)) Nat.lt_two_pow_self.le
public abbrev label (M : ℕ) := (Codec.fin M).prod port
public abbrev sumRow (M : ℕ) : Codec (Round.sums M).alphabet :=
  let total := Codec.fin (M*4+1)
  (label M).prod (total.prod total)
public abbrev header (M : ℕ) : Codec (Round.Header M) :=
  (Codec.fin M).prod ((Codec.fin (M+1)).prod ((Codec.fin (4*M+1)).prod
    (Codec.pi fun _ : Trial => Codec.fin M)))
public abbrev round (M : ℕ) : Codec (Round.Label M) :=
  (header M).prod (Codec.pi fun _ : Round.Stat => sumRow M)
public abbrev roundInput (M : ℕ) :=
  (Codec.fin M).prod ((Codec.fin M).prod (round M))
public abbrev alphabet (M t : ℕ) : Codec (Label M t) :=
  (Codec.pi fun _ : Fin (t+1) => Codec.fin M).prod
    (Codec.pi fun _ : Fin t => round M)
public abbrev input (M t : ℕ) := (Codec.fin M).prod (alphabet M t)
variable [Numeric]
theorem recognize {b : Budget} (room : 4*M+1 ≤ 2 ^ b.fuel 0)
    (time : t+1 ≤ b.fuel 0) :
    Recognize b 8 (alphabet M t) := by
  have name := Numeric.fin b M (by omega)
  have v := Numeric.fin b (M+1) (by omega)
  have d := Numeric.fin b (4*M+1) room
  have tot := Numeric.fin b (M*4+1) (by omega)
  have rows := (name.prod (Numeric.fin b 4 four)).prod (tot.prod tot)
  have head := name.prod (v.prod (d.prod (name.array trials)))
  have one := head.prod (rows.array stats)
  have small : Nat.card (Fin (t+1)) ≤ b.fuel 0 := by simpa
  have small' : Nat.card (Fin t) ≤ b.fuel 0 := by rw [Nat.card_fin]; omega
  exact (name.array small).prod (one.array small')
theorem add4 {n} {x : Port → σ → ℕ} (h : ∀ i, Amount S n (x i)) :
    Amount S (n+3) (fun s => ∑ i, x i s) := by
  simp only [Fin.sum_univ_four]
  exact ((((h 0).add (h 1)).add (h 2)).add (h 3)).mono (by omega)
theorem port_const (i : Port) : Access S 1 port (fun _ => i) :=
  ⟨(Numeric.fin S.b 4 four).fast.len_le, .const _⟩
theorem parentTest {e : σ → Env (Parent.Label M)} (h : Info S 14 (label M) e)
    {r : σ → Bool} (hr : Query S 14 (fun s => r s = true)) :
    Query S 23 (fun s => Parent.Test (e s) (r s)) := by
  have depth := h.self.fst.val
  have up (i) := (h.nbr i).fst.val.add (.tiny 1)
  have p := h.self.snd
  have all := Query.all ports (fun i => depth.le (up i))
  have atRoot := hr.imp ((depth.eq (.tiny 0)).and (p.eq_const 0))
  have chosen := Query.all ports (fun i => (p.eq_const i).imp (depth.eq (up i)))
  have chosen' : Query S 18 (fun s =>
      Parent.depth (e s).self = Parent.depth ((e s).nbr (e s).self.2).1 + 1) := by
    refine chosen.congr ?_
    intro s
    exact ⟨fun hc => hc _ rfl, fun hc i hi => hi ▸ hc⟩
  have tie := Query.all ports (fun i =>
    (depth.eq (up i)).imp (p.val.le (port_const i).val))
  have notRoot : Query S 15 (fun s => r s = false) := hr.not.congr (by simp)
  exact (all.and (atRoot.and (notRoot.imp (chosen'.and tie)))).mono (by decide)
theorem sumTest {e : σ → Env (Round.sums M).alphabet} (h : Info S 14 (sumRow M) e)
    {r : σ → Bool} (hr : Query S 14 (fun s => r s = true))
    {w} (hw : Amount S 24 w) :
    Query S 28 (fun s => (Round.sums M).test (e s) (r s) (w s)) := by
  have labelInfo : Info S 14 (label M) (fun s => (e s).map Prod.fst) :=
    ⟨h.self.fst, fun i => (h.nbr i).fst, h.side⟩
  have read (i) : Amount S 18 (fun s => Parent.read (e s) i) := by
    have p := (h.nbr i).fst
    have sends := (p.fst.val.eq (.tiny 0)).not.and ((h.side i).eq p.snd)
    exact Amount.ite sends (h.nbr i).snd.fst.val (.tiny 0)
  have subtree := h.self.snd.fst
  have total := h.self.snd.snd
  have eq := subtree.val.eq (hw.add (add4 read))
  have base := hr.imp (total.val.eq subtree.val)
  have agree := Query.all ports (fun i => total.eq (h.nbr i).snd.snd)
  exact ((parentTest labelInfo hr).and eq).and (base.and agree)
theorem mask {α : Type} {c : Codec α} {e : σ → Env (Fin M × α)}
    (h : Info S 12 ((Codec.fin M).prod c) e) :
    Info S 14 c (fun s => Block.mask (e s)) := by
  have next (i : Port) : Access S 14 (c.prod port)
      (fun s => (Block.mask (e s)).nbr i) :=
    Access.ite ((h.nbr i).fst.eq h.self.fst)
      ((h.nbr i).snd.prod (h.side i))
      (h.self.snd.prod (port_const i))
  exact ⟨h.self.snd.mono (by decide), fun i => (next i).fst, fun i => (next i).snd⟩
theorem load {a} (h : Access S 12 (header M) a) (room : 1024*Q ≤ 2 ^ S.b.fuel 0) :
    Amount S 14 (fun s => Round.loadOf Q (a s)) :=
  ((h.snd.snd.fst.val.scale (by omega : Q ≤ 2 ^ S.b.fuel 0))).add h.snd.fst.val
theorem counts {i j a b} (hi : Access S 12 (Codec.fin M) i)
    (ha : Access S 12 (header M) a) (hj : Access S 12 (Codec.fin M) j)
    (hb : Access S 12 (header M) b)
    (room : 1024*Q ≤ 2 ^ S.b.fuel 0) (s : Round.DartStat) :
    Query S 19 (fun u => Round.counts Q (i u) (a u) (j u) (b u) s) := by
  have target := ha.snd.snd.snd
  rcases s with _| (k|(k|k))
  · exact (Query.const True).mono (by decide)
  · exact (hj.val.lt (target.get k).val).mono (by decide)
  · exact (hj.eq (target.get k)).mono (by decide)
  · have la := load ha room
    have lb := load hb room
    have earlier := (la.lt lb).or ((lb.eq la).and (hj.val.lt hi.val))
    exact (hj.eq (target.get k)).and (earlier.and (hb.fst.eq hj))
theorem weight {e} (h : Info S 12 ((Codec.fin M).prod (header M)) e)
    (room : 1024*Q ≤ 2 ^ S.b.fuel 0) (s : Round.Stat) :
    Amount S 24 (fun u => Round.weight Q (e u) s) := by
  classical
  cases s with
  | none => exact (Amount.tiny 1).mono (by decide)
  | some s =>
    have i := h.self.fst
    have j (t) := (h.nbr t).fst
    have chosen (t) := (i.eq (j t)).not.and
      (counts i h.self.snd (j t) (h.nbr t).snd room s)
    exact add4 (fun t => Amount.ite (chosen t) (.tiny 1) (.tiny 0))
theorem hit {i x d below mass} (hi : Access S 12 (Codec.fin M) i)
    (k : Trial) (hd : Amount S 12 d) (hx : Access S 12 (Codec.fin M) x)
    (hb : Amount S 12 below) (hm : Amount S 12 mass) :
    Query S 18 (fun u => Hit (i u) k (d u) (x u) (below u) (mass u)) := by
  have room : 1024 ≤ 2 ^ S.b.fuel 0 :=
    le_trans (le_trans (by decide) (S.b.big 0)) Nat.lt_two_pow_self.le
  have idx := hd.scale (k.isLt.le.trans room)
  have interval := ((hb.scale room).le idx).and (idx.lt ((hb.add hm).scale room))
  have dz := hd.eq (.tiny 0)
  exact (dz.imp (hx.eq hi)).and (dz.not.imp interval)
theorem check {i a} (hi : Access S 12 (Codec.fin M) i)
    (ha : Access S 12 (header M) a)
    {z : σ → Round.Stat → ℕ} (hz : ∀ s, Amount S 12 (fun u => z u s))
    (room : 1024*Q ≤ 2 ^ S.b.fuel 0) :
    Query S 24 (fun u => Round.Check Q (i u) (a u) (z u)) := by
  have vol := ha.snd.fst.val
  have deg := ha.snd.snd.fst.val
  have target := ha.snd.snd.snd
  have x := ha.fst
  have quant := Query.all trials fun k =>
    hit hi k deg (target.get k) (hz (some (Round.less k))) (hz (some (Round.mass k)))
  have ok (k) := (load ha room).lt ((hz (some (Round.eligible k))).scale room)
  have center := (Query.all trials (fun k => (ok k).not)).and (x.eq hi)
  have first := Query.ex trials (fun k => (ok k).and ((x.eq (target.get k)).and
    (Query.all trials (fun l => (ok l).imp (Query.const (k ≤ l))))))
  exact (vol.eq (hz none)).and ((deg.eq (hz (some none))).and (quant.and (center.or first)))
theorem roundTest {e} (h : Info S 11 (roundInput M) e)
    (room : 1024*Q ≤ 2 ^ S.b.fuel 0) :
    Query S 31 (fun u => Round.Test Q (e u)) := by
  have heads : Info S 12 ((Codec.fin M).prod (header M))
      (fun u => (e u).map fun r => (r.2.1, r.2.2.1)) :=
    ⟨h.self.snd.fst.prod h.self.snd.snd.fst,
      fun t => (h.nbr t).snd.fst.prod (h.nbr t).snd.snd.fst,
      fun t => (h.side t).mono (by decide)⟩
  have i := heads.self.fst
  have a := heads.self.snd
  have rows (s : Round.Stat) : Info S 12 ((Codec.fin M).prod (sumRow M))
      (fun u => (e u).map fun r => (r.2.1, r.2.2.2 s)) :=
    ⟨h.self.snd.fst.prod (h.self.snd.snd.snd.get s),
      fun t => (h.nbr t).snd.fst.prod ((h.nbr t).snd.snd.snd.get s),
      fun t => (h.side t).mono (by decide)⟩
  have agree := Query.all ports (fun t =>
    ((heads.nbr t).fst.eq i).imp (a.eq (heads.nbr t).snd))
  have root : Query S 14 (fun u => decide ((e u).self.1 = (e u).self.2.1) = true) :=
    ((h.self.fst.eq h.self.snd.fst).mono (by decide)).congr (by simp)
  have sums := Query.all stats (fun s => sumTest (mask (rows s)) root (weight heads room s))
  have eqs := check i a
    (z := fun u s => (Round.sums M).total ((e u).self.2.2.2 s))
    (fun s => (rows s).self.snd.snd.snd.val) room
  exact agree.and (sums.and eqs)
theorem test {e} (h : Info S 9 (input M t) e)
    (room : 1024*Q ≤ 2 ^ S.b.fuel 0) (time : t ≤ S.b.fuel 0) :
    Query S 34 (fun u => Separator.Test Q (e u)) := by
  have rd (i : Fin t) : Info S 11 (roundInput M)
      (fun u => (e u).map fun r => (r.1, r.2.1 i.castSucc, r.2.2 i)) :=
    ⟨h.self.fst.prod ((h.self.snd.fst.get i.castSucc).prod (h.self.snd.snd.get i)),
      fun j => (h.nbr j).fst.prod
        (((h.nbr j).snd.fst.get i.castSucc).prod ((h.nbr j).snd.snd.get i)),
      fun j => (h.side j).mono (by decide)⟩
  have p := h.self.snd.fst
  have steps := Query.all (by simpa using time : Nat.card (Fin t) ≤ S.b.fuel 0)
    (fun i => (roundTest (rd i) room).and
      ((p.get i.succ).eq (h.self.snd.snd.get i).fst.fst))
  exact ((p.get 0).eq h.self.fst).and steps
end Separator.Fast
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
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

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup ===
section
section
noncomputable section
namespace Multiset
variable {α : Type*}
public def encoderOfCardBound (n : ℕ) {P : Multiset α → Prop} (h : ∀ m, P m → m.card ≤ n) :
    {m // P m} ↪ (Fin n → Option α) where
  toFun m i := m.val.toList[i.val]?
  inj' := by
    rintro ⟨m,hm⟩ ⟨m',hm'⟩ he
    apply Subtype.ext
    change m = m'
    suffices hl : m.toList = m'.toList by
      rw [← m.coe_toList, ← m'.coe_toList, hl]
    apply List.ext_getElem?
    intro i
    by_cases hi : i < n
    · exact congrFun he ⟨i, hi⟩
    · have := h m hm
      have := h m' hm'
      rw [List.getElem?_eq_none (by rw [length_toList]; omega),
          List.getElem?_eq_none (by rw [length_toList]; omega)]
variable [Finite α]
theorem finite_of_cardBound (n : ℕ) {P : Multiset α → Prop} (h : ∀ m, P m → m.card ≤ n) :
    Finite {m // P m} := Finite.of_injective _ (encoderOfCardBound n h).injective
theorem card_of_cardBound (n : ℕ) {P : Multiset α → Prop} (h : ∀ m, P m → m.card ≤ n) :
    Nat.card {m // P m} ≤ (Nat.card α + 1)^n := by
  refine (Nat.card_le_card_of_injective _ (encoderOfCardBound n h).injective).trans_eq ?_
  let := Fintype.ofFinite α
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_option]
end Multiset
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {flavor : Flavor} [Working flavor]
public structure Soup (s : Scale) where
  Row : Type
  Coord : Type
  Key : Type
  [row_fin : Finite Row]
  [coord_fin : Finite Coord]
  [coord_ne : Nonempty Coord]
  [key_fin : Finite Key]
  charge : Row → Coord → ℤ
  extCharge : s.pid → Bool → Coord → ℤ
  threshold : Coord → Bool
  exp : Row → ℤ
  weight : Row → ℤ
  weight_bound : ∀ r, |weight r| ≤ 1
  cap : ℕ
  key : Row → Key
namespace Soup
public noncomputable instance _inst_edfd_row_fin_1 : ∀ {s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup s), Finite.{1} self.Row := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.row_fin
public noncomputable instance _inst_edfd_coord_fin_2 : ∀ {s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup s), Finite.{1} self.Coord := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.coord_fin
public noncomputable instance _inst_edfd_coord_ne_3 : ∀ {s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup s), Nonempty.{1} self.Coord := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.coord_ne
public noncomputable instance _inst_edfd_key_fin_4 : ∀ {s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup s), Finite.{1} self.Key := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.key_fin
variable {s : Scale} (S : Soup s)
public def charges (m : Multiset S.Row) : S.Coord → ℤ :=
  (m.map S.charge).sum
public def exponent (m : Multiset S.Row) : ℤ := (m.map S.exp).sum
public def weights (m : Multiset S.Row) : ℤ := (m.map S.weight).prod
public structure Valid (x : s.Input) (m : Multiset S.Row) : Prop where
  size : m.card ≤ S.cap
  lo : -(s.D : ℤ) ≤ S.exponent m
  hi : S.exponent m ≤ 0
  charges : ∀ c, S.charges m c + ∑ p, S.extCharge p (x p) c ≤ (S.threshold c).toNat
public abbrev Config (x : s.Input) := {m // S.Valid x m}
public instance (x : s.Input) : Finite (S.Config x) :=
  Multiset.finite_of_cardBound S.cap (fun _ h => h.size)
public def term (m : Multiset S.Row) : ℝ :=
  cash (S.exponent m) * S.weights m
public def val (x : s.Input) : ℝ := ∑ᶠ m : S.Config x, S.term m.val
public def pinCounts (x : s.Input) (i : ℕ) : ℤ :=
  ∑ᶠ m : S.Config x, if S.exponent m.val = -(i : ℤ) then S.weights m.val else 0
open Classical in
public def group (m : Multiset S.Row) (k : S.Key) : Multiset S.Row :=
  m.filter (fun r => S.key r = k)
open Classical in
public def sparsity (m : Multiset S.Row) : ℕ :=
  ∑ᶠ k, ((if S.group m k = 0 then 0 else 1) +
    Nat.card {c // S.charges (S.group m k) c ≠ 0})
public structure SmallA : Prop where
  cap : S.cap ≤ s.N * s.B (peak + 10^20)
  sparse : ∀ x m, S.Valid x m → S.sparsity m ≤ s.N * s.B (peak-gap)
  group : ∀ x m, S.Valid x m → ∀ k, (S.group m k).card ≤ s.B (10^950)
public def SmallB : Prop := S.cap ≤ s.N * s.B (peak - gap/10)
theorem val_by_pin (x : s.Input) :
    S.val x = ∑ i : Fin (s.D+1), cash (-(i.val : ℤ)) * S.pinCounts x i.val := by
  let := Fintype.ofFinite (S.Config x)
  simp only [val, pinCounts, finsum_eq_sum_of_fintype, Int.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  have : ∃ i : Fin (s.D + 1), S.exponent m.val = -(i.val : ℤ) := by
    have h := m.property.hi
    have h' := m.property.lo
    exact ⟨⟨(- S.exponent m.val).toNat, by omega⟩, by simp only; omega⟩
  obtain ⟨i, hi⟩ := this
  symm
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [if_pos hi, term, hi]
  · intro j _ hj
    rw [if_neg (by omega), Int.cast_zero, mul_zero]
end Soup
namespace Scale
variable (s : Scale)
public abbrev Pin := Fin (s.D+1)
public abbrev Cables := Fin s.L → Fin s.n → Bool
public def neighbor (p : s.pid) (i : Fin s.L) : s.pid :=
  fun j => if j = i then !(p j) else p j
theorem neighbor_neighbor (p : s.pid) (i : Fin s.L) :
    s.neighbor (s.neighbor p i) i = p := by
  funext j
  by_cases h : j = i <;> simp [neighbor, h]
public def Paired (c : s.pid → s.Cables) : Prop :=
  ∀ p i j, c p i j = c (s.neighbor p i) i j.rev
public abbrev Wiring := {c : s.pid → s.Cables // s.Paired c}
end Scale
public abbrev Host (s : Scale) := s.pid → Bool → s.Pin → s.Cables → ℤ
namespace Host
variable {s : Scale} (F : Host s)
public def pinCounts (x : s.Input) (i : s.Pin) : ℤ :=
  ∑ᶠ c : s.Wiring, ∏ p, F p (x p) i (c.val p)
public def val (x : s.Input) : ℝ :=
  ∑ i : s.Pin, cash (-(i.val : ℤ)) * F.pinCounts x i
theorem val_eq_one_add (S : Soup s) (x : s.Input)
    (h : ∀ i, F.pinCounts x i = (if i.val = 0 then 1 else 0) + S.pinCounts x i.val) :
    F.val x = 1 + S.val x := by
  rw [val, S.val_by_pin]
  simp only [h, Int.cast_add, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single_of_mem (0 : s.Pin) (Finset.mem_univ _)]
  · simp
  · intro i _ hi
    rw [if_neg (by exact fun e => hi (Fin.ext e)), Int.cast_zero, mul_zero]
end Host
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskCable ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
open Map
variable (s : Scale)
theorem neighbor_induct {P : s.pid → Prop} (p : s.pid) (base : P p)
    (step : ∀ q i, P q → P (s.neighbor q i)) (q : s.pid) : P q := by
  suffices h : ∀ (t : Finset (Fin s.L)) (q : s.pid), (∀ i ∉ t, q i = p i) → P q from
    h Finset.univ q (by simp)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro q h
    rwa [show q = p by funext i; exact h i (by simp)]
  | @insert i t _ ih =>
    intro q h
    by_cases hq : q i = p i
    · refine ih q (fun j hj => ?_)
      by_cases e : j = i
      · exact e.symm ▸ hq
      · exact h j (by simp [hj,e])
    · rw [← s.neighbor_neighbor q i]
      apply step
      apply ih
      intro j hj
      by_cases e : j = i
      · subst j
        unfold neighbor
        rw [if_pos rfl]
        revert hq
        cases q i <;> cases p i <;> simp
      · simpa [neighbor,e] using h j (by simp [hj,e])
theorem neighbor_const {α : Type*} (f : s.pid → α)
    (h : ∀ p i, f (s.neighbor p i) = f p) (p q : s.pid) : f p = f q :=
  s.neighbor_induct (P := (f p = f ·)) p rfl (fun x i ih => ih.trans (h x i).symm) q
public def cableTerm (a : ℕ) (i : Fin s.L) (j : Fin s.n) : Fin (a + s.L*s.n) :=
  Fin.natAdd a (finProdFinEquiv (i,j))
theorem cableTerm_injective (a : ℕ) :
    Function.Injective (Function.uncurry (s.cableTerm a)) :=
  (Fin.natAdd_injective ..).comp finProdFinEquiv.injective
public def cableFlip (x : Σ _p : s.pid, Fin s.L × Fin s.n) : Σ _p : s.pid, Fin s.L × Fin s.n :=
  ⟨s.neighbor x.1 x.2.1, x.2.1, x.2.2.rev⟩
theorem cableFlip_involutive : Function.Involutive s.cableFlip := by
  intro x
  simp [cableFlip,neighbor_neighbor]
variable {a : ℕ} {V : s.pid → Type}
    {G : (p : s.pid) → Map (V p)}
    {terminal : (p : s.pid) → V p → Option (Fin (a + s.L*s.n))}
    (hp : ∀ p, (G p).Panel (terminal p))
public def cableStub (p : s.pid) (ij : Fin s.L × Fin s.n) : Dart (V p) :=
  ((hp p).root (s.cableTerm a ij.1 ij.2),0)
theorem cableStub_injective (p : s.pid) : Function.Injective (s.cableStub hp p) :=
  fun _ _ e => s.cableTerm_injective a ((hp p).root_injective (congrArg Prod.fst e))
public def joinCables : Map (Sigma V) :=
  Map.join G (s.cableStub hp) (s.cableStub_injective hp) (fun p _ => (hp p).flip_root _)
    s.cableFlip s.cableFlip_involutive
theorem joinCables_flip_stub (p : s.pid) (i : Fin s.L) (j : Fin s.n) :
    (s.joinCables hp).flip (embedDart p (s.cableStub hp p (i,j))) =
      embedDart (s.neighbor p i) (s.cableStub hp (s.neighbor p i) (i,j.rev)) :=
  join_flip_stub G (s.cableStub hp) _ _ _ _ ⟨p,i,j⟩
theorem joinCables_flip_other (p : s.pid) (d : Dart (V p))
    (hd : d ∉ Set.range (s.cableStub hp p)) :
    (s.joinCables hp).flip (embedDart p d) = embedDart p ((G p).flip d) :=
  join_flip_other G (s.cableStub hp) _ _ _ _ p d hd
theorem joinCables_preconn : (s.joinCables hp).Preconn := by
  let : ∀ p, Nonempty (V p) := fun p =>
    ⟨(s.cableStub hp p (⟨0,s.L_pos⟩,⟨0,s.n_pos⟩)).1⟩
  apply (join_preconn_iff _ _ _ _ _ _ (fun p => (hp p).preconn)).mpr
  intro p
  exact s.neighbor_induct p .refl fun _ i ih => .tail ih ⟨(i,⟨0,s.n_pos⟩),rfl⟩
theorem not_mem_cableStub_iff (p : s.pid) (d : Dart (V p)) :
    d ∉ Set.range (s.cableStub hp p) ↔
    (d.2 = 0 → ∀ t, terminal p d.1 = some t → t.val < a) := by
  constructor
  · intro hd e t ht
    by_contra! ge
    let u : Fin (s.L*s.n) := ⟨t.val - a, by omega⟩
    have : t = Fin.natAdd a u := Fin.ext (Nat.add_sub_of_le ge).symm
    obtain ⟨ij,hij⟩ := finProdFinEquiv.surjective u
    refine hd ⟨ij, Prod.ext ?_ e.symm⟩
    have hroot := (hp p).eq_root ht
    rw [this, ← hij] at hroot
    exact hroot.symm
  · rintro h ⟨ij,rfl⟩
    have := h rfl _ ((hp p).terminal_root _)
    simp [cableTerm] at this
private theorem blocks_aux (l : List (List Map.Plane)) (h : ∀ m ∈ l, m.sum.1 = 0) :
    l.flatten.sum.1 = 0 ∧ area l.flatten = (l.map area).sum := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons m l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    obtain ⟨h₁,h₂⟩ := ih h.2
    simp [-List.sum_flatten, area_append, wedge, h.1, h₁, h₂]
private theorem blocks {a m n : ℕ} (f : Fin (a + m*n) → Map.Plane)
    (hz : ∀ t, t.val < a → f t = 0)
    (hs : ∀ i : Fin m, ∑ j : Fin n, (f (Fin.natAdd a (finProdFinEquiv (i,j)))).1 = 0) :
    area (List.ofFn f) =
      ∑ i : Fin m, area (List.ofFn fun j : Fin n => f (Fin.natAdd a (finProdFinEquiv (i,j)))) := by
  rw [List.ofFn_add, List.ofFn_mul]
  have pre (h : a ≤ a + m*n) :
      (fun i => f (Fin.castLE h i)) = fun _ => 0 :=
    funext fun i => hz _ i.isLt
  have pair (i : Fin m) (j : Fin n) (h : i.val*n+j.val < m*n) :
      (⟨_,h⟩ : Fin (m*n)) = finProdFinEquiv (i,j) :=
    Fin.ext (by simp [Nat.add_comm, Nat.mul_comm])
  simp only [pre, List.ofFn_const, pair]
  rw [area_append, area_replicate_zero, List.sum_replicate, smul_zero, zero_wedge, zero_add, add_zero]
  rw [(blocks_aux _ ?_).2, List.map_ofFn, List.sum_ofFn]
  · rfl
  · intro m hm
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
    rw [List.sum_ofFn, Prod.fst_sum]
    exact hs i
private theorem area_rev_neg {n : ℕ} (f g : Fin n → Map.Plane)
    (h : ∀ j, g j.rev = -f j) :
    area (List.ofFn g) = -area (List.ofFn f) := by
  have he : (List.ofFn g).reverse = (List.ofFn f).map (-·) := by
    apply List.ext_getElem
    · simp
    intro i h₁ h₂
    rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_map, List.getElem_ofFn, ← h]
    congr 1
    ext
    simp [Fin.rev]
    omega
  rw [← neg_neg (area (List.ofFn g)), ← area_reverse, he, area_map_neg]
theorem joinCables_limited [∀ p, Finite (V p)] : (s.joinCables hp).Limited (s.N*s.L) := by
  let d (pi : s.pid × Fin s.L) (j : Fin s.n) :=
    embedDart (V := V) pi.1 (s.cableStub hp pi.1 (pi.2,j))
  let e : (s.pid × Fin s.L) ≃ Fin (s.N*s.L) :=
    Fintype.equivFinOfCardEq (by simp [pid,N])
  let test : (Dart (Sigma V) → ℚ) →ₗ[ℚ] Fin (s.N*s.L) → ℚ := {
    toFun := fun x k => ∑ j, x (d (e.symm k) j)
    map_add' := by intros; funext; simp [Finset.sum_add_distrib]
    map_smul' := by intros; funext; simp [Finset.mul_sum]
  }
  refine ⟨test, ?_⟩
  intro u hu hk
  let row p := u ∘ embedDart p
  let atTerm (p) (t) := row p ((hp p).root t, 0)
  let cableArea p i := area (List.ofFn fun j => u (d (p,i) j))
  have tested pi : ∑ j, (u (d pi j)).1 = 0 := by
    have : ∑ j, (u (d (e.symm (e pi)) j)).1 = 0 := congrFun hk (e pi)
    rwa [e.symm_apply_apply] at this
  have cancel p i : cableArea (s.neighbor p i) i = -cableArea p i := by
    apply area_rev_neg
    intro j
    convert hu.neg (d (p,i) j) (by simp) using 1
    simp [d,s.joinCables_flip_stub]
  have pre p t (ht : t.val < a) : atTerm p t = 0 := by
    let port := ((hp p).root t, (0 : Port))
    apply hu.zero (embedDart p port) (by simp)
    have other : port ∉ Set.range (s.cableStub hp p) := by
      refine (s.not_mem_cableStub_iff ..).mpr (fun _ t' h => ?_)
      have : t = t' := Option.some.inj (((hp p).terminal_root t).symm.trans h)
      exact this ▸ ht
    rw [s.joinCables_flip_other hp p port other]
    simp [port]
  have panelArea p : totalArea (row p) = ∑ i, cableArea p i := by
    rw [(hp p).disk, List.map_ofFn]
    · exact blocks (atTerm p) (pre p) (fun i => tested (p,i))
    · constructor
      · exact fun v => hu.sum ⟨p,v⟩
      · intro port hm
        have other : port ∉ Set.range (s.cableStub hp p) := by
          rintro ⟨ij,rfl⟩
          exact hm (List.mem_ofFn.mpr ⟨s.cableTerm a ij.1 ij.2,rfl⟩)
        dsimp only [row,Function.comp_apply]
        rw [← s.joinCables_flip_other hp p port other]
        exact hu.neg _ (by simp)
  rw [totalArea_sigma]
  change ∑ p, totalArea (row p) = 0
  simp only [panelArea]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  let perm : Equiv.Perm s.pid := ⟨(s.neighbor · i),(s.neighbor · i),
    fun p => s.neighbor_neighbor p i, fun p => s.neighbor_neighbor p i⟩
  apply neg_eq_self.mp
  rw [← Finset.sum_neg_distrib]
  exact Fintype.sum_equiv perm _ _ (fun p => (cancel p i).symm)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.Jobs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Classical
open scoped BigOperators
namespace Jobs
variable {Key Row Job : Type*}
section grouping
public def fiber (tag : Row → Key) : Multiset Row →+ Key → Multiset Row where
  toFun s k := s.filter (tag · = k)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp
public def total {A : Type*} [AddCommMonoid A] (f : Row → A) : Multiset Row →+ A where
  toFun s := (s.map f).sum
  map_zero' := by simp
  map_add' := by simp
variable (tag : Row → Key)
theorem mem_fiber {r : Row} {s : Multiset Row} {k : Key} :
    r ∈ fiber tag s k ↔ r ∈ s ∧ tag r = k := Multiset.mem_filter
theorem fiber_injective : Function.Injective (fiber tag) := by
  intro x y h
  ext r
  have := congrArg (Multiset.count r) (congrFun h (tag r))
  simpa [fiber, Multiset.count_filter] using this
theorem fiber_pure {s : Multiset Row} {k : Key} (hs : ∀ r ∈ s, tag r = k) (k' : Key) :
    fiber tag s k' = if k = k' then s else 0 := by
  split
  · subst k'; exact Multiset.filter_eq_self.mpr hs
  · apply Multiset.eq_zero_of_forall_notMem
    intro r hr
    obtain ⟨hr, hr'⟩ := (mem_fiber tag).mp hr
    exact absurd ((hs r hr).symm.trans hr') ‹_›
theorem fiber_sum {I : Type*} [Fintype I] (f : I → Multiset Row) (key : I → Key)
    (hk : ∀ i r, r ∈ f i → tag r = key i) (k : Key) :
    fiber tag (∑ i, f i) k = ∑ i, if key i = k then f i else 0 := by
  simp only [map_sum, Finset.sum_apply, fiber_pure tag (hk _)]
theorem fiber_sum_hit {I : Type*} [Fintype I] (f : I → Multiset Row) (key : I → Key)
    (hk : ∀ i r, r ∈ f i → tag r = key i) (hinj : Function.Injective key) (i : I) :
    fiber tag (∑ i, f i) (key i) = f i := by
  simp [fiber_sum tag f key hk, hinj.eq_iff]
theorem fiber_sum_miss {I : Type*} [Fintype I] (f : I → Multiset Row) (key : I → Key)
    (hk : ∀ i r, r ∈ f i → tag r = key i) (k : Key) (h : ∀ i, key i ≠ k) :
    fiber tag (∑ i, f i) k = 0 := by
  simp [fiber_sum tag f key hk, h]
end grouping
public def Distinct (key : Job → Key) (p : Finset Job) : Prop :=
  Function.Injective (fun i : p => key i.val)
public abbrev Choices (State : Job → Type*) (p : Finset Job) :=
  (j : p) → State j.val
public def aggregate {State : Job → Type*} (emit : (j : Job) → State j → Multiset Row)
    (p : Finset Job) (c : Choices State p) : Multiset Row :=
  ∑ j : p, emit j.val (c j)
variable {State : Job → Type*}
public structure Faithful (key : Job → Key) (tag : Row → Key)
    (emit : (j : Job) → State j → Multiset Row) : Prop where
  tagged : ∀ j s r, r ∈ emit j s → tag r = key j
  ne : ∀ j s, emit j s ≠ 0
  separates : ∀ j j' s s', emit j s = emit j' s' → j = j'
  inj : ∀ j, Function.Injective (emit j)
namespace Faithful
variable {key : Job → Key} {tag : Row → Key}
  {emit : (j : Job) → State j → Multiset Row}
variable (h : Faithful key tag emit)
include h
theorem read {p : Finset Job} (hp : Distinct key p) (c : Choices State p) (j : p) :
    fiber tag (aggregate emit p c) (key j.val) = emit j.val (c j) :=
  fiber_sum_hit tag (fun i : p => emit _ (c i)) _ (fun _ => h.tagged _ _) hp j
theorem read_miss (p : Finset Job) (c : Choices State p) (k : Key)
    (hk : ∀ j : p, key j.val ≠ k) :
    fiber tag (aggregate emit p c) k = 0 :=
  fiber_sum_miss tag (fun i : p => emit _ (c i)) _ (fun _ => h.tagged _ _) k hk
theorem detects {p : Finset Job} (hp : Distinct key p) (c : Choices State p) (j : Job) :
    j ∈ p ↔ ∃ s, fiber tag (aggregate emit p c) (key j) = emit j s := by
  refine ⟨fun hj => ⟨_, h.read hp c ⟨j,hj⟩⟩, ?_⟩
  rintro ⟨s,hs⟩
  by_cases hk : ∃ i : p, key i.val = key j
  · obtain ⟨i,hi⟩ := hk
    rw [← hi, h.read hp] at hs
    exact h.separates _ _ _ _ hs ▸ i.property
  · rw [h.read_miss p c (key j) (not_exists.mp hk)] at hs
    exact absurd hs.symm (h.ne j s)
theorem profile_eq {p q : Finset Job} {c : Choices State p} {d : Choices State q}
    (hp : Distinct key p) (hq : Distinct key q)
    (he : aggregate emit p c = aggregate emit q d) : p = q := by
  ext j
  rw [h.detects hp c, h.detects hq d, he]
theorem choices_inj {p : Finset Job} (hp : Distinct key p) :
    Function.Injective (aggregate emit p) := by
  intro c d he
  funext j
  apply h.inj
  rw [← h.read hp, ← h.read hp, he]
theorem realizes [Finite Job] (m : Multiset Row)
    (hm : ∀ k, fiber tag m k ≠ 0 → ∃ j, key j = k ∧ ∃ s, emit j s = fiber tag m k) :
    ∃ p : Finset Job, Distinct key p ∧ ∃ c : Choices State p, aggregate emit p c = m := by
  let := Fintype.ofFinite Job
  let p := Finset.univ.filter fun j => ∃ s, emit j s = fiber tag m (key j)
  have hj (j : p) := (Finset.mem_filter.mp j.property).2
  choose c hc using hj
  have hp : Distinct key p := by
    intro i j he
    apply Subtype.ext
    apply h.separates _ _ (c i) (c j)
    rw [hc, hc, show key i.val = _ from he]
  refine ⟨p,hp,c,fiber_injective tag ?_⟩
  funext k
  by_cases hk : ∃ i : p, key i.val = k
  · obtain ⟨i,rfl⟩ := hk
    exact (h.read hp c i).trans (hc i)
  · rw [h.read_miss p c k (not_exists.mp hk)]
    symm; by_contra hm'
    obtain ⟨j,rfl,hj'⟩ := hm k hm'
    exact hk ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj'⟩⟩, rfl⟩
theorem tally [Finite Job] [∀ j, Finite (State j)] {R : Type*} [AddCommMonoid R]
    (f : Multiset Row → R)
    (valid : Multiset Row → Prop)
    (outer : Finset Job → Prop)
    (inner : (p : Finset Job) → Choices State p → Prop)
    (localize : ∀ m, valid m → ∀ k, fiber tag m k ≠ 0 →
      ∃ j, key j = k ∧ ∃ s, emit j s = fiber tag m k)
    (distinct : ∀ p, outer p → Distinct key p)
    (test : ∀ p, Distinct key p → ∀ c,
      valid (aggregate emit p c) ↔ outer p ∧ inner p c) :
    ∑ᶠ m : {m // valid m}, f m.val =
      ∑ᶠ p : {p // outer p}, ∑ᶠ c : {c // inner p.val c}, f (aggregate emit p.val c.val) := by
  let P := {p // outer p}
  let C (p : P) := {c // inner p.val c}
  let pack (x : Σ p, C p) : {m // valid m} :=
    ⟨aggregate emit x.1.val x.2.val,
      (test _ (distinct _ x.1.property) _).mpr ⟨x.1.property, x.2.property⟩⟩
  have bij : Function.Bijective pack := by
    constructor
    · rintro ⟨p,c⟩ ⟨q,d⟩ e
      have e' : aggregate emit p.val c.val = aggregate emit q.val d.val :=
        congrArg Subtype.val e
      have hp := distinct _ p.property
      have : p = q := Subtype.ext (h.profile_eq hp (distinct _ q.property) e')
      subst q
      have : c = d := Subtype.ext (h.choices_inj hp e')
      subst d; rfl
    · rintro ⟨m,hm⟩
      obtain ⟨p,hp,c,rfl⟩ := h.realizes m (localize m hm)
      obtain ⟨o,i⟩ := (test p hp c).mp hm
      exact ⟨⟨⟨p,o⟩,⟨c,i⟩⟩,rfl⟩
  refine (finsum_comp_equiv (f := fun m => f m.val) (Equiv.ofBijective pack bij)).symm.trans ?_
  let := Fintype.ofFinite Job
  let (j : Job) := Fintype.ofFinite (State j)
  simp only [finsum_eq_sum_of_fintype]
  rw [Fintype.sum_sigma]
  rfl
theorem tally_prod [Finite Job] [∀ j, Finite (State j)] {R : Type*} [CommSemiring R]
    (wt : Multiset Row → R)
    (valid : Multiset Row → Prop)
    (outer : Finset Job → Prop)
    (factor : Finset Job → R)
    (weight : (j : Job) → State j → R)
    (localize : ∀ m, valid m → ∀ k, fiber tag m k ≠ 0 →
      ∃ j, key j = k ∧ ∃ s, emit j s = fiber tag m k)
    (distinct : ∀ p, outer p → Distinct key p)
    (test : ∀ p, Distinct key p → ∀ c, valid (aggregate emit p c) ↔ outer p)
    (wt_agg : ∀ p c, wt (aggregate emit p c) = factor p * ∏ j : p, weight j.val (c j)) :
    ∑ᶠ m : {m // valid m}, wt m.val =
      ∑ᶠ p : {p // outer p}, factor p.val * ∏ j : p.val, ∑ᶠ s, weight j.val s := by
  rw [h.tally wt valid outer (fun _ _ => True) localize distinct (by simpa)]
  apply finsum_congr
  intro p
  simp only [wt_agg]
  let (j : Job) := Fintype.ofFinite (State j)
  simp only [finsum_eq_sum_of_fintype]
  rw [Fintype.prod_sum, Finset.mul_sum]
  exact (Equiv.subtypeUnivEquiv (fun _ => trivial)).sum_comp
    (fun c : Choices State p.val => factor p.val * ∏ j : p.val, weight j.val (c j))
end Faithful
end Jobs
namespace Recut
public structure Capsule (Key Packet : Type*) (bound : ℕ) where
  key : Key
  index : Fin bound
  packets : Fin (index.val+1) → Packet
namespace Capsule
variable {Key Packet : Type*} {b : ℕ}
public abbrev Slots (C : Capsule Key Packet b) := Fin (C.index.val+1)
public abbrev length (C : Capsule Key Packet b) := C.index.val+1
public abbrev volume (p : Finset (Capsule Key Packet b)) := ∑ j : p, j.val.length
public instance [Finite Key] [Finite Packet] : Finite (Capsule Key Packet b) :=
  Finite.of_injective
    (β := Key × Σ i : Fin b, Fin (i.val+1) → Packet)
    (fun C => (C.key,⟨C.index,C.packets⟩))
    (by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h; cases h; rfl)
public def serialize (C : Capsule Key Packet b) : Multiset (Key × Fin b × Packet) :=
  ∑ i : C.Slots, {(C.key,i.castLE C.index.isLt,C.packets i)}
theorem mem_serialize (C : Capsule Key Packet b) (r : Key × Fin b × Packet) :
    r ∈ C.serialize ↔ ∃ i : C.Slots, r = (C.key,i.castLE C.index.isLt,C.packets i) := by
  simp [serialize, Multiset.mem_sum]
theorem serialize_card (C : Capsule Key Packet b) : C.serialize.card = C.length := by
  simp [serialize, Multiset.card_sum, Slots, length]
theorem serialize_inj : Function.Injective (serialize : Capsule Key Packet b → _) := by
  rintro ⟨k,i,v⟩ ⟨l,j,w⟩ he
  have : i = j := by
    have h := congrArg Multiset.card he
    rw [serialize_card, serialize_card] at h
    exact Fin.ext (Nat.succ.inj h)
  subst j
  have step (r : Fin (i.val+1)) : k = l ∧ v r = w r := by
    have h : (k,r.castLE i.isLt,v r) ∈ serialize ⟨k,i,v⟩ :=
      (mem_serialize _ _).mpr ⟨r,rfl⟩
    rw [he, mem_serialize] at h
    obtain ⟨s, hs⟩ := h
    have hr : r = s := Fin.ext (congrArg (fun a => a.2.1.val) hs)
    subst s
    exact ⟨congrArg Prod.fst hs, congrArg (fun a => a.2.2) hs⟩
  have := (step 0).1
  have : v = w := funext fun r => (step r).2
  subst l w; rfl
theorem profile_bound [Finite Key] [Finite Packet]
    (P : Finset (Capsule Key Packet b) → Prop) (t : ℕ)
    (hd : ∀ p, P p → Jobs.Distinct key p)
    (hv : ∀ p, P p → volume p ≤ t) :
    Nat.card {p // P p} ≤ (Nat.card Key * (b * Nat.card Packet) + 1)^t := by
  let emit := fun (C : Capsule Key Packet b) (_ : Unit) => C.serialize
  have hf : Jobs.Faithful key Prod.fst emit := by
    constructor
    · intro C _ r hr; obtain ⟨_,rfl⟩ := (mem_serialize C r).mp hr; rfl
    · intro C _ hc
      have := serialize_card C
      rw [show C.serialize = 0 from hc, Multiset.card_zero] at this
      exact Nat.succ_ne_zero _ this.symm
    · exact fun _ _ _ _ he => serialize_inj he
    · intro; exact fun _ _ _ => Subsingleton.elim ..
  let target := {m : Multiset (Key × Fin b × Packet) // m.card ≤ t}
  let : Finite target := Multiset.finite_of_cardBound t (fun _ h => h)
  let enc (p : {p // P p}) : target :=
    ⟨Jobs.aggregate emit p.val (fun _ => ()), by
      simpa only [Jobs.aggregate, emit, Multiset.card_sum, serialize_card] using hv p.val p.property⟩
  have hi : Function.Injective enc := by
    intro p q he
    exact Subtype.ext (hf.profile_eq (hd _ p.property) (hd _ q.property)
      (c := fun _ => ()) (d := fun _ => ())
      (congrArg (fun x : target => x.val) he))
  refine (Nat.card_le_card_of_injective enc hi).trans ?_
  have h : Nat.card target ≤ (Nat.card (Key × Fin b × Packet) + 1)^t :=
    Multiset.card_of_cardBound t (fun _ h => h)
  simpa only [Nat.card_prod, Nat.card_fin] using h
end Capsule
variable {I α : Type*} [Fintype I]
public def contents (v : I → Option α) : Multiset α := ∑ i, (v i).elim 0 (fun a => {a})
theorem mem_contents (v : I → Option α) (a : α) :
    a ∈ contents v ↔ ∃ i, v i = some a := by
  simp only [contents, Multiset.mem_sum, Finset.mem_univ, true_and]
  refine exists_congr fun i => ?_
  cases v i <;> simp [eq_comm]
theorem contents_equiv {I' : Type*} [Fintype I'] (e : I' ≃ I) (v : I → Option α) :
    contents (v ∘ e) = contents v := by
  unfold contents
  exact e.sum_comp (fun i => (v i).elim (0 : Multiset α) (fun a => {a}))
theorem card_contents_le (v : I → Option α) :
    (contents v).card ≤ Fintype.card I := by
  rw [contents, Multiset.card_sum]
  apply (Finset.sum_le_sum (g := fun _ => 1) ?_).trans
  · simp
  intro i _
  cases v i <;> simp
theorem total_contents {A : Type*} [AddCommMonoid A] (f : α → A) (v : I → Option α) :
    Jobs.total f (contents v) = ∑ i, (v i).elim 0 f := by
  rw [contents, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases v i with
  | none => simp [Jobs.total]
  | some a => change (Multiset.map f {a}).sum = f a; simp
theorem prod_contents {A : Type*} [CommMonoid A] (f : α → A) (v : I → Option α) :
    ((contents v).map f).prod = ∏ i, (v i).elim 1 f := by
  exact total_contents (A := Additive A) f v
theorem sum_eq_of_contents_eq {v w : I → Option α} (he : contents v = contents w)
    {A : Type*} [AddCommGroup A] (f : Option α → A) :
    ∑ i, f (v i) = ∑ i, f (w i) := by
  let g (x : α) := f (some x) - f none
  have h (u : I → Option α) :
      (∑ i, f (u i)) - ∑ _ : I, f none = Jobs.total g (contents u) := by
    rw [total_contents, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases u i <;> simp [g]
  exact sub_left_inj.mp ((h v).trans (by rw [he, h]))
variable [LinearOrder I] [LinearOrder (Option α)]
theorem contents_inj_aux {v w : I → Option α} (hv : Monotone v) (hw : Monotone w)
    (he : contents v = contents w) (i : I) : w i ≤ v i := by
  by_contra! hi
  let f (x : Option α) : ℤ := if v i < x then 1 else 0
  suffices ∑ j, f (v j) < ∑ j, f (w j) by
    rw [sum_eq_of_contents_eq he] at this
    exact lt_irrefl _ this
  apply Finset.sum_lt_sum
  · intro j _
    cases le_total j i with
    | inl h =>
      simp only [f, if_neg (not_lt_of_ge (hv h))]
      split <;> decide
    | inr h =>
      simp only [f, if_pos (hi.trans_le (hw h))]
      split <;> decide
  · exact ⟨i, Finset.mem_univ _, by simp [f, hi]⟩
theorem contents_inj {v w : I → Option α} (hv : Monotone v) (hw : Monotone w)
    (he : contents v = contents w) : v = w :=
  funext fun i => le_antisymm (contents_inj_aux hw hv he.symm i) (contents_inj_aux hv hw he i)
omit [LinearOrder (Option α)] in
private theorem exists_contents_eq_aux (m : Multiset α) (n : ℕ) (h : m.card ≤ n) :
    ∃ v : Fin n → Option α, contents v = m := by
  induction m using Multiset.induction_on generalizing n with
  | empty => exact ⟨fun _ => none, by simp [contents]⟩
  | cons a m ih =>
    rw [Multiset.card_cons] at h
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨v,hv⟩ := ih n (by omega)
      refine ⟨Fin.cons (some a) v, ?_⟩
      rw [← hv]
      simp [contents, Fin.sum_univ_succ]
theorem exists_contents_eq (m : Multiset α) (h : m.card ≤ Fintype.card I) :
    ∃ v : I → Option α, Monotone v ∧ contents v = m := by
  obtain ⟨v,hv⟩ := exists_contents_eq_aux m _ h
  let e := (Fintype.orderIsoFinOfCardEq I rfl).symm
  let t := Tuple.sort v
  refine ⟨(v ∘ t) ∘ e.toEquiv, (Tuple.monotone_sort v).comp e.monotone, ?_⟩
  rw [contents_equiv, contents_equiv, hv]
end Recut
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SoupFast ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {flavor : Flavor} [Working flavor]
open Classical
public def postAt {C : Type*} (c : C) (z : ℤ) : C → ℤ :=
  fun x => if x = c then z else 0
theorem postAt_apply {C : Type*} (a b : C) (z : ℤ) :
    postAt a z b = if b = a then z else 0 := rfl
@[simp] theorem postAt_zero {C : Type*} (a : C) : postAt a 0 = 0 := by
  ext; simp [postAt]
public def load {C : Type*} (q : C → ℤ) := Nat.card {a // q a ≠ 0}
namespace Codec
variable {C : Type} {σ : Type}
public structure Emissions (c : Codec C) (w : ℕ) (S : Signals σ) (k : ℕ)
    (charge : σ → C → ℤ) (I : Type) [Fintype I] where
  dst : I → σ → C
  amount : I → σ → ℤ
  dst_easy : ∀ i, c.Easy w S k (dst i)
  amount_easy : ∀ i, Digits w S k (amount i)
  small : ∀ i x, (amount i x).natAbs ≤ 2 ^ k
  spec : ∀ x, charge x = ∑ i, postAt (dst i x) (amount i x)
public def Emits (c : Codec C) (w : ℕ) (S : Signals σ) (k : ℕ)
    (charge : σ → C → ℤ) : Prop :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ k ∧
    Nonempty (c.Emissions w S k charge I)
end Codec
namespace Soup
variable {s : Scale}
public def inputCodec (s : Scale) : Codec (s.pid × Bool) :=
  (Codec.word (Fin s.L)).prod Codec.bool
public structure FastData (A : Soup s) (w k : ℕ) where
  row : Codec A.Row
  key : Codec A.Key
  coord : Codec A.Coord
  row_fast : row.Fast w k
  key_fast : key.Fast w k
  coord_fast : coord.Fast w k
  key_easy : key.Easy w row.src k A.key
  threshold_easy : Bit w coord.src k A.threshold
  weight_easy : Digits w row.src k A.weight
  exp_small : ∀ r, (A.exp r).natAbs ≤ 2 ^ k
  exp_easy : Digits w row.src k A.exp
  charge_emits : coord.Emits w row.src k A.charge
  ext_emits : coord.Emits w (inputCodec s).src k (fun p => A.extCharge p.1 p.2)
public def Fast (A : Soup s) (w k : ℕ) : Prop := Nonempty (A.FastData w k)
public def FastA (A : Soup s) : Prop := A.Fast (s.B 1000) (s.B (10^200))
public def FastB (A : Soup s) : Prop := A.Fast (s.B 30000) (s.B (10^600))
end Soup
public def PhaseB : Prop :=
  ∃ T : ℕ, ∀ s : Scale, T ≤ s.T →
    ∀ A : Soup s, A.SmallA → A.FastA →
      ∃ B : Soup s, B.SmallB ∧ B.FastB ∧ ∀ x, Near (1/4) (A.val x) (B.val x)
namespace Codec
variable {σ C : Type} {c : Codec C} {S : Signals σ}
  {w k : ℕ} {q : σ → C → ℤ}
namespace Emissions
variable {I : Type} [Fintype I]
theorem emits (r : c.Emissions w S k q I) (h : Fintype.card I ≤ k) :
    c.Emits w S k q :=
  ⟨I, _, h, ⟨r⟩⟩
theorem apply (r : c.Emissions w S k q I) (x : σ) (b : C) :
    q x b = ∑ i, if b = r.dst i x then r.amount i x else 0 := by
  conv => lhs; rw [r.spec x]
  rw [Finset.sum_apply]
  rfl
theorem hit (r : c.Emissions w S k q I) {x : σ} {a : C} (ha : q x a ≠ 0) :
    ∃ i, a = r.dst i x := by
  by_contra hn
  apply ha
  exact (r.apply x a).trans (Finset.sum_eq_zero (fun i _ => if_neg (not_exists.mp hn i)))
public def mono (r : c.Emissions w S k q I) {k'} (h : k ≤ k') :
    c.Emissions w S k' q I where
  dst := r.dst
  amount := r.amount
  dst_easy i := (r.dst_easy i).mono h
  amount_easy i := (r.amount_easy i).mono h
  small i x := (r.small i x).trans (Nat.pow_le_pow_right (by decide) h)
  spec := r.spec
public def idle (a : C) : c.Emissions w S k (fun _ => 0) I where
  dst _ _ := a
  amount _ _ := 0
  dst_easy _ := .const _
  amount_easy _ := .const _
  small _ _ := Nat.zero_le _
  spec _ := by simp
public def add (r : c.Emissions w S k q I)
    {J : Type} [Fintype J] {q'} (r' : c.Emissions w S k q' J) :
    c.Emissions w S k (fun x => q x + q' x) (I ⊕ J) where
  dst := Sum.elim r.dst r'.dst
  amount := Sum.elim r.amount r'.amount
  dst_easy
    | .inl i => r.dst_easy i
    | .inr j => r'.dst_easy j
  amount_easy
    | .inl i => r.amount_easy i
    | .inr j => r'.amount_easy j
  small
    | .inl i => r.small i
    | .inr j => r'.small j
  spec x := by
    rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) (r.spec x) (r'.spec x)
public def reindex (r : c.Emissions w S k q I) {J : Type} [Fintype J] (e : J ≃ I) :
    c.Emissions w S k q J where
  dst j := r.dst (e j)
  amount j := r.amount (e j)
  dst_easy j := r.dst_easy (e j)
  amount_easy j := r.amount_easy (e j)
  small j := r.small (e j)
  spec x := (r.spec x).trans
    (e.sum_comp (fun i => postAt (r.dst i x) (r.amount i x))).symm
end Emissions
namespace Emits
theorem congr (h : c.Emits w S k q) {q'} (he : ∀ x b, q x b = q' x b) :
    c.Emits w S k q' := by
  have : q = q' := funext fun x => funext (he x)
  exact this ▸ h
theorem mono (h : c.Emits w S k q) {k'} (hk : k ≤ k') :
    c.Emits w S k' q := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  exact (r.mono hk).emits (hI.trans hk)
theorem widen (h : c.Emits w S k q) {w'} (hw : w ≤ w') :
    c.Emits w' S k q := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  exact ⟨I,_,hI,⟨{ r with
    dst_easy i := (r.dst_easy i).widen hw
    amount_easy i := (r.amount_easy i).widen hw
  }⟩⟩
theorem more (h : c.Emits w S k q) {S'} (hs : S ⊆ S') :
    c.Emits w S' k q := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  exact ⟨I,_,hI,⟨{ r with
    dst_easy i := (r.dst_easy i).more hs
    amount_easy i := (r.amount_easy i).more hs
  }⟩⟩
theorem after (h : c.Emits w S k q) {S' t} (hs : Makes w S' t S) :
    c.Emits w S' (t+k) q := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  have hk := Nat.le_add_left k t
  exact ⟨I,_,hI.trans hk,⟨{
    dst := r.dst
    amount := r.amount
    dst_easy i := (r.dst_easy i).after hs
    amount_easy i := (r.amount_easy i).after hs
    small := (r.mono hk).small
    spec := r.spec
  }⟩⟩
theorem pad [Nonempty C] (h : c.Emits w S k q) :
    Nonempty (c.Emissions w S k q (Fin k)) := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  let e : Fin k ≃ I ⊕ Fin (k - Fintype.card I) :=
    Fintype.equivOfCardEq (by simp [Nat.add_sub_of_le hI])
  let r' := (r.add (Emissions.idle (Classical.ofNonempty (α := C)))).reindex e
  simpa using Nonempty.intro r'
theorem zero : c.Emits w S k (fun _ => 0) :=
  ⟨Empty,_,by simp,⟨{
    dst i := Empty.elim i
    amount i := Empty.elim i
    dst_easy i := Empty.elim i
    amount_easy i := Empty.elim i
    small i := Empty.elim i
    spec _ := by simp
  }⟩⟩
theorem add (h : c.Emits w S k q) {q' k'} (h' : c.Emits w S k' q') :
    c.Emits w S (k+k') (fun x => q x + q' x) := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  obtain ⟨J,_,hJ,⟨r'⟩⟩ := h'
  exact ((r.mono (Nat.le_add_right ..)).add (r'.mono (Nat.le_add_left ..))).emits
    (by simpa using Nat.add_le_add hI hJ)
theorem single {d : σ → C} {z : σ → ℤ} (hd : c.Easy w S k d)
    (hz : Digits w S k z) (hm : ∀ x, (z x).natAbs ≤ 2^k) (hk : 1 ≤ k) :
    c.Emits w S k (fun x => postAt (d x) (z x)) :=
  ⟨Unit,_,by simpa,⟨{
    dst _ := d
    amount _ := z
    dst_easy _ := hd
    amount_easy _ := hz
    small _ := hm
    spec _ := by simp
  }⟩⟩
theorem finset_sum {I : Type*} (s : Finset I) {t : I → ℕ} {f : I → σ → C → ℤ}
    (h : ∀ i ∈ s, c.Emits w S (t i) (f i)) :
    c.Emits w S (∑ i ∈ s, t i) (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero (c := c) (w := w) (S := S) (k := 0)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih fun _ hi => h _ (Finset.mem_insert_of_mem hi))
theorem sum {I : Type*} [Fintype I] {f : I → σ → C → ℤ}
    (h : ∀ i, c.Emits w S k (f i)) :
    c.Emits w S (Fintype.card I * k) (fun x => ∑ i, f i x) := by
  simpa using finset_sum Finset.univ (fun i _ => h i)
theorem dense [Fintype C]
    (hq : ∀ b, Digits w S k (fun x => q x b))
    (hm : ∀ x b, (q x b).natAbs ≤ 2^k) (hs : Fintype.card C ≤ k) :
    c.Emits w S k q :=
  ⟨C,_,hs,⟨{
    dst b _ := b
    amount b x := q x b
    dst_easy b := .const b
    amount_easy := hq
    small b x := hm x b
    spec x := by
      ext a
      simp [Finset.sum_apply, postAt_apply]
  }⟩⟩
variable {D : Type} {d : Codec D}
theorem embed (h : c.Emits w S k q)
    (send : σ → C → D) (h_inj : ∀ x, Function.Injective (send x))
    (h_easy : ∀ f : σ → C, c.Easy w S k f → d.Easy w S k (fun x => send x (f x)))
    (q' : σ → D → ℤ)
    (h_send : ∀ x a, q' x (send x a) = q x a)
    (h_zero : ∀ x b, b ∉ Set.range (send x) → q' x b = 0) :
    d.Emits w S k q' := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  refine ⟨I,_,hI,⟨{
    dst i x := send x (r.dst i x)
    amount := r.amount
    dst_easy i := h_easy _ (r.dst_easy i)
    amount_easy := r.amount_easy
    small := r.small
    spec x := ?_
  }⟩⟩
  ext b
  simp only [Finset.sum_apply, postAt_apply]
  by_cases hb : b ∈ Set.range (send x)
  · obtain ⟨a,rfl⟩ := hb
    simp only [(h_inj x).eq_iff, h_send]
    exact r.apply x a
  · rw [h_zero _ _ hb]
    symm
    exact Finset.sum_eq_zero fun _ _ => if_neg fun e => hb ⟨_,e.symm⟩
theorem inl (h : c.Emits w S k q) (d : Codec D) :
    (c.sum d).Emits w S k (fun x => Sum.elim (q x) 0) := by
  apply h.embed (fun _ => Sum.inl) (fun _ => Sum.inl_injective)
  · intro f hf
    rintro ((_|i)|j)
    · exact Bit.const true
    · exact hf i
    · exact Bit.const (d.option.val none j)
  · exact fun _ _ => rfl
  · rintro x (y|y) hy
    · exact (hy ⟨_,rfl⟩).elim
    · rfl
theorem inr (h : c.Emits w S k q) (d : Codec D) :
    (d.sum c).Emits w S k (fun x => Sum.elim 0 (q x)) := by
  apply h.embed (fun _ => Sum.inr) (fun _ => Sum.inr_injective)
  · intro f hf
    rintro (j|(_|i))
    · exact Bit.const (d.option.val none j)
    · exact Bit.const true
    · exact hf i
  · exact fun _ _ => rfl
  · rintro x (y|y) hy
    · rfl
    · exact (hy ⟨_,rfl⟩).elim
theorem sumElim {q' : σ → D → ℤ} {k' : ℕ}
    (h : c.Emits w S k q) (h' : d.Emits w S k' q') :
    (c.sum d).Emits w S (k+k') (fun x => Sum.elim (q x) (q' x)) := by
  apply ((h.inl d).add (h'.inr c)).congr
  rintro x (a|b) <;> simp
theorem tag (h : c.Emits w S k q) {u : σ → D} (hu : d.Easy w S k u) :
    (d.prod c).Emits w S k (fun x a => if a.1 = u x then q x a.2 else 0) := by
  apply h.embed (fun x a => (u x,a)) (fun _ _ _ he => congrArg Prod.snd he)
  · intro f hf
    rintro (i|j)
    · exact hu i
    · exact hf j
  · simp
  · rintro x ⟨a,b⟩ hne
    exact if_neg fun he => hne ⟨b,Prod.ext he.symm rfl⟩
theorem equiv (h : c.Emits w S k q) (e : D ≃ C) :
    (c.equiv e).Emits w S k (fun x a => q x (e a)) := by
  apply h.embed (fun _ => e.symm) (fun _ => e.symm.injective)
  · intro f hf i
    change Bit _ _ _ (fun x => c.val (e (e.symm (f x))) i)
    simpa using hf i
  · simp
  · exact fun _ b h => (h (e.symm.surjective b)).elim
theorem support_bound (h : c.Emits w S k q) (x : σ) :
    load (q x) ≤ k := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  choose f hf using (fun a : {a // q x a ≠ 0} => r.hit a.property)
  refine (Nat.card_le_card_of_injective f ?_).trans (by simpa)
  intro a b he
  exact Subtype.ext (by rw [hf a, hf b, he])
theorem bound (h : c.Emits w S k q) (x : σ) (a : C) :
    (q x a).natAbs ≤ k * 2^k := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  conv => lhs; rw [r.apply x a]
  exact (Int.natAbs_sum_le ..).trans ((Finset.sum_le_sum (g := fun _ => 2^k) (by
    intro i _
    split
    · exact r.small i x
    · exact Nat.zero_le _
    )).trans (by simpa using Nat.mul_le_mul_right (2^k) hI))
end Emits
end Codec
section support
variable {C D : Type*}
theorem load_eq_sum [Fintype C] (q : C → ℤ) :
    load q = ∑ a, if q a ≠ 0 then 1 else 0 := by
  rw [load, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.sum_filter]
  simp
variable [Finite C]
theorem load_le_card (q : C → ℤ) : load q ≤ Nat.card C :=
  Nat.card_le_card_of_injective _ Subtype.val_injective
theorem load_pos_iff (q : C → ℤ) : 0 < load q ↔ ∃ a, q a ≠ 0 := by
  rw [load, Nat.card_pos_iff]
  exact ⟨fun ⟨⟨⟨a,h⟩⟩,_⟩ => ⟨a,h⟩, fun ⟨a,h⟩ => ⟨⟨⟨a,h⟩⟩,inferInstance⟩⟩
theorem load_zero : load (0 : C → ℤ) = 0 := by
  let := Fintype.ofFinite C
  simp [load_eq_sum]
theorem load_mono {q q' : C → ℤ} (h : ∀ a, q' a = 0 → q a = 0) :
    load q ≤ load q' := by
  let := Fintype.ofFinite C
  rw [load_eq_sum, load_eq_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : q' a = 0
  · simp [ha, h a ha]
  · rw [if_pos ha]
    split <;> decide
theorem load_neg (q : C → ℤ) : load (-q) = load q :=
  le_antisymm (load_mono (by simp)) (load_mono (by simp))
theorem load_add_le (q q' : C → ℤ) : load (q+q') ≤ load q + load q' := by
  let := Fintype.ofFinite C
  rw [load_eq_sum, load_eq_sum, load_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Pi.add_apply]
  split_ifs <;> omega
theorem load_finset_sum_le (s : Finset D) (q : D → C → ℤ) :
    load (∑ i ∈ s, q i) ≤ ∑ i ∈ s, load (q i) := by
  induction s using Finset.induction_on with
  | empty => simp [load_zero]
  | @insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (load_add_le _ _).trans (Nat.add_le_add_left ih _)
theorem load_postAt_le (a : C) (z : ℤ) : load (postAt a z) ≤ 1 := by
  let := Fintype.ofFinite C
  rw [load_eq_sum, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · split <;> decide
  · intro b _ hb
    simp [postAt, hb]
theorem load_multiset_sum_le (m : Multiset D) (q : D → C → ℤ) :
    load (m.map q).sum ≤ (m.map (load <| q ·)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp [load_zero]
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
    exact (load_add_le _ _).trans (Nat.add_le_add_left ih _)
theorem load_sum_elim [Finite D] (q : C → ℤ) (q' : D → ℤ) :
    load (Sum.elim q q') = load q + load q' := by
  let := Fintype.ofFinite C
  let := Fintype.ofFinite D
  simp only [load_eq_sum, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl
theorem load_prod [Fintype D] (q : D × C → ℤ) :
    load q = ∑ i, load (fun a => q (i,a)) := by
  let := Fintype.ofFinite C
  simp [load_eq_sum, Fintype.sum_prod_type]
end support
namespace Soup.FastData
variable {s : Scale} {A : Soup s} {w k : ℕ}
public def mono (d : A.FastData w k) {w' k'} (hw : w ≤ w') (hk : k ≤ k') : A.FastData w' k' :=
  { row := d.row, coord := d.coord, key := d.key
    row_fast := (d.row_fast.widen hw).mono hk
    key_fast := (d.key_fast.widen hw).mono hk
    coord_fast := (d.coord_fast.widen hw).mono hk
    key_easy := (d.key_easy.widen hw).mono hk
    threshold_easy := (d.threshold_easy.widen hw).mono hk
    weight_easy := (d.weight_easy.widen hw).mono hk
    exp_small := fun r => (d.exp_small r).trans (Nat.pow_le_pow_right (by decide) hk)
    exp_easy := (d.exp_easy.widen hw).mono hk
    charge_emits := (d.charge_emits.widen hw).mono hk
    ext_emits := (d.ext_emits.widen hw).mono hk }
theorem load_charges (d : A.FastData w k) (m : Multiset A.Row) :
    load (A.charges m) ≤ m.card * k := by
  induction m using Multiset.induction_on with
  | empty => simp [Soup.charges, load_zero]
  | cons r m ih =>
    rw [Soup.charges, Multiset.map_cons, Multiset.sum_cons,
        Multiset.card_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm _ k]
    exact (load_add_le _ _).trans (Nat.add_le_add (d.charge_emits.support_bound r) ih)
theorem charges_bound (d : A.FastData w k) (m : Multiset A.Row) (a : A.Coord) :
    (A.charges m a).natAbs ≤ m.card * (k * 2^k) := by
  induction m using Multiset.induction_on with
  | empty => simp [Soup.charges]
  | cons r m ih =>
    rw [Soup.charges, Multiset.map_cons, Multiset.sum_cons, Pi.add_apply,
        Multiset.card_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm _ (k * 2^k)]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (d.charge_emits.bound r a) ih)
theorem exponent_bound (d : A.FastData w k) (m : Multiset A.Row) :
    (A.exponent m).natAbs ≤ m.card * 2^k := by
  induction m using Multiset.induction_on with
  | empty => simp [Soup.exponent]
  | cons r m ih =>
    rw [Soup.exponent, Multiset.map_cons, Multiset.sum_cons,
        Multiset.card_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm _ (2^k)]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (d.exp_small r) ih)
end Soup.FastData
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {flavor : Flavor} [Working flavor]
namespace Scale
open Codec
variable (s : Scale)
public abbrev Header := s.pid × Bool × s.Pin
public abbrev Invoc := s.Header × s.Cables
public abbrev pidCodec : Codec s.pid := word _
public abbrev pinCodec : Codec s.Pin := fin _
public abbrev headerCodec : Codec s.Header := s.pidCodec.prod (bool.prod s.pinCodec)
public abbrev cablesCodec : Codec s.Cables := pi (fun _ => word _)
public abbrev invocCodec : Codec s.Invoc := s.headerCodec.prod s.cablesCodec
end Scale
namespace Host
variable {s : Scale}
public def run (F : Host s) : s.Invoc → ℤ
  | ((p, b, i), c) => F p b i c
public structure Fast (F : Host s) : Prop where
  bound (p b i c) : |F p b i c| ≤ 1
  digits : Digits (s.B 50) s.invocCodec.src (s.B (10^1200)) F.run
end Host
public def HostDiagonal : Prop :=
  ∀ s : Scale, ∃ F : Host s, F.Fast ∧
    ∀ S : Soup s, S.SmallB → S.FastB → ∃ x, F.val x = 1 + S.val x
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.Final ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
section
variable {flavor : Flavor} [Working flavor]
public def PhaseA : Prop :=
  ∃ T : ℕ, ∀ s : Scale, T ≤ s.T →
    ∀ F : Host s, F.Fast →
      ∃ A : Soup s, A.SmallA ∧ A.FastA ∧ ∀ x, Near (1/4) (F.val x) (A.val x)
public def CompressionImpliesPhaseA : Prop := HasCompression → PhaseA
public def CompressionImpliesPhaseB : Prop := HasCompression → PhaseB
theorem diagonal_impossible (diag : HostDiagonal) (a : PhaseA) (b : PhaseB) : False := by
  obtain ⟨ta,a⟩ := a
  obtain ⟨tb,b⟩ := b
  obtain ⟨s,hs⟩ := Scale.exists_large (max ta tb)
  obtain ⟨ha,hb⟩ := max_le_iff.mp hs
  obtain ⟨F,hF,hdiag⟩ := diag s
  obtain ⟨A,As,Af,f⟩ := a s ha F hF
  obtain ⟨B,Bs,Bf,g⟩ := b s hb A As Af
  obtain ⟨x,hx⟩ := hdiag B Bs Bf
  have := ((f x).trans (g x)).diag hx
  norm_num at this
end
theorem NoCrossing.assemblyStep
    (diag : HostDiagonal) (patch : CrossingImpliesPatch)
    (compress : PatchImpliesCompression)
    (a : CompressionImpliesPhaseA)
    (b : CompressionImpliesPhaseB) :
    NoCrossing := by
  constructor
  intro crossing
  have h := compress (patch crossing)
  exact diagonal_impossible diag (a h) (b h)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostCodec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Scale
open Codec
variable (s : Scale) {w : ℕ}
theorem pid_len : s.pidCodec.len = s.L := by simp [pidCodec]
theorem pin_len : s.pinCodec.len ≤ 2*s.L+1 := by
  rw [pinCodec, len_fin, Nat.clog_le_iff_le_pow (by decide)]
  rw [D, N, ← pow_mul, Nat.mul_comm s.L]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
theorem header_len : s.headerCodec.len ≤ 3*s.L+2 := by
  rw [headerCodec, len_prod, len_prod, len_bool, s.pid_len]
  have := s.pin_len
  omega
theorem cables_len : s.cablesCodec.len = s.L*s.n := by simp [cablesCodec, len_pi]
theorem fast_pidCodec : s.pidCodec.Fast w s.L :=
  (fast_word _).mono (by rw [Nat.card_fin])
theorem fast_pinCodec : s.pinCodec.Fast w (s.B (10^8)) := by
  have h := s.pin_len
  rw [pinCodec, len_fin] at h
  refine (fast_fin _).mono ?_
  calc
    (Nat.clog 2 (s.D + 1) + 3) * 3 ≤ (2 * s.L + 1 + 3) * 3 := by omega
    _ = 6 * s.L + 12 := by ring
    _ ≤ 18 * s.L := by have := s.L_pos; omega
    _ ≤ s.B 1 * s.B 1000000 := Nat.mul_le_mul (s.lit_le_B (ten_pow_le_horizon (a := 2) (by decide) |>.trans' (by decide)) le_rfl) le_rfl
    _ ≤ s.B (1 + 1000000) := by rw [← s.B_add]
    _ ≤ s.B (10^8) := s.B_mono (by
      calc
        1 + 1000000 ≤ 2 * 1000000 := by omega
        _ ≤ 2 * 10^6 := Nat.mul_le_mul_left 2 (by decide)
        _ ≤ 10^7 := mul_ten_pow_le (by decide) (by decide)
        _ ≤ 10^8 := ten_pow_le (by decide))
theorem fast_headerCodec : s.headerCodec.Fast w (s.B (10^9)) :=
  (s.fast_pidCodec.prod (fast_bool.prod s.fast_pinCodec)).mono (by
    have hL : s.L ≤ s.B (10^8) := s.L_le_B_ten (by decide)
    have h1 : 1 ≤ s.B (10^8) := s.B_pos _
    calc
      s.L + (1 + s.B (10^8) + 1) + 1 ≤ 5 * s.B (10^8) := by omega
      _ ≤ s.B 1 * s.B (10^8) := Nat.mul_le_mul_right _ (s.lit_le_B ((by decide : 5 ≤ 10 ^ 1).trans (ten_pow_le_horizon (by decide))) le_rfl)
      _ = s.B (1 + 10^8) := (s.B_add 1 (10^8)).symm
      _ ≤ s.B (10^9) := s.B_mono (le_trans (Nat.add_le_add (ten_pow_pos 8) (le_refl (10^8))) (add_ten_pow_le (a := 8) (b := 8) (c := 9) (by decide) (by decide))))
theorem fast_cablesCodec : s.cablesCodec.Fast w (s.B (peak+10^8)) :=
  (Fast.pi fun _ => fast_word _).mono (by
    simp only [Nat.card_fin]
    have hn : s.n + 1 ≤ s.B 1 * s.n := by
      have h2 := s.two_le_B (i := 1) le_rfl
      have hp := s.n_pos
      nlinarith
    calc
      s.L * (s.n + 1) ≤ s.B 1000000 * (s.B 1 * s.B peak) := Nat.mul_le_mul le_rfl hn
      _ = s.B (1000000 + (1 + peak)) := by rw [← s.B_add, ← s.B_add]
      _ ≤ s.B (peak + 10^8) := s.B_mono (by
        have h7 : 1000000 + 1 ≤ 10^8 := by
          calc
            1000000 + 1 ≤ 2 * 1000000 := by omega
            _ ≤ 2 * 10^6 := Nat.mul_le_mul_left 2 (by decide)
            _ ≤ 10^7 := mul_ten_pow_le (by decide) (by decide)
            _ ≤ 10^8 := ten_pow_le (by decide)
        calc
          1000000 + (1 + peak) = peak + (1000000 + 1) := by omega
          _ ≤ peak + 10^8 := Nat.add_le_add le_rfl h7))
theorem fast_invocCodec : s.invocCodec.Fast w (s.B (peak+10^9)) :=
  (s.fast_headerCodec.prod s.fast_cablesCodec).mono (by
    have h1 : s.B (10^9) ≤ s.B (peak + 10^8) :=
      s.B_mono ((ten_pow_le_peak (a := 9) (by decide)).trans (Nat.le_add_right _ _))
    have h2 : 1 ≤ s.B (peak + 10^8) := s.B_pos _
    calc
      s.B (10^9) + s.B (peak + 10^8) + 1 ≤ 3 * s.B (peak + 10^8) := by omega
      _ ≤ s.B 1 * s.B (peak + 10^8) := Nat.mul_le_mul_right _ (s.lit_le_B ((by decide : 3 ≤ 10 ^ 1).trans (ten_pow_le_horizon (by decide))) le_rfl)
      _ = s.B (1 + (peak + 10^8)) := (s.B_add 1 _).symm
      _ ≤ s.B (peak + 10^9) := s.B_mono (by
        have h9 : 1 + 10^8 ≤ 10^9 :=
          (Nat.add_le_add (ten_pow_pos 8) (le_refl (10^8))).trans (add_ten_pow_le (a := 8) (b := 8) (c := 9) (by decide) (by decide))
        rw [← Nat.add_assoc, Nat.add_comm 1 peak, Nat.add_assoc]
        exact Nat.add_le_add le_rfl h9))
theorem easy_neighbor {σ : Type} {S : Signals σ} {k : ℕ} {p : σ → s.pid}
    (h : s.pidCodec.Easy w S k p) (i : Fin s.L) :
    s.pidCodec.Easy w S (k+1) (fun x => s.neighbor (p x) i) := by
  intro j
  change Fin s.L at j
  exact (h j).map (fun b => if j = i then !b else b)
end Scale
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostNetwork ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
open Codec Batcher
variable {s : Scale} {α : Type} {b h : ℕ}
public abbrev Pos (b : ℕ) := Fin (2 ^ b)
public abbrev Block (h : ℕ) (α : Type) := Pos h → α
public abbrev blockCodec (h : ℕ) (c : Codec α) : Codec (Block h α) :=
  pi fun _ => c
theorem testBit_hi (i : Pos b) {j : ℕ} (hj : b ≤ j) : i.val.testBit j = false :=
  Nat.testBit_lt_two_pow (i.isLt.trans_le <| Nat.pow_le_pow_right (by decide) hj)
theorem pos_ext {i i' : Pos b} (e : ∀ j, j < b → i.val.testBit j = i'.val.testBit j) : i = i' :=
  Fin.ext (Nat.eq_of_testBit_eq (fun j => (lt_or_ge j b).elim (e j)
    fun hj => by rw [testBit_hi i hj, testBit_hi i' hj]))
public def bitEquiv (b : ℕ) : Pos b ≃ (Fin b → Bool) :=
  Equiv.ofBijective (fun i j => i.val.testBit j.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ e => pos_ext (fun j hj => congrFun e ⟨j, hj⟩), by simp [Pos]⟩)
public def site (s : Scale) : s.pid ≃ Pos s.L := (bitEquiv _).symm
theorem site_testBit (p : s.pid) (j : ℕ) (hj : j < s.L) :
    (site s p).val.testBit j = p ⟨j, hj⟩ :=
  congrFun ((site s).symm_apply_apply p) ⟨j, hj⟩
theorem xorBit_bit (j : Fin b) (i : Pos b) (t : ℕ) :
    (xorBit j i).val.testBit t = (i.val.testBit t ^^ decide (j.val = t)) := by
  simp [xorBit, partner, Nat.testBit_two_pow]
theorem site_neighbor (p : s.pid) (j : Fin s.L) :
    site s (s.neighbor p j) = xorBit j (site s p) := by
  apply pos_ext
  intro t ht
  rw [xorBit_bit, site_testBit _ _ ht, site_testBit _ _ ht]
  rcases j with ⟨j, hj⟩
  by_cases h : j = t
  · subst j; simp [Scale.neighbor]
  · simp [Scale.neighbor, Ne.symm h, h]
public def slot (s : Scale) (h : ℕ) : (s.pid × Pos h) ≃ Pos (s.L+h) :=
  (((site s).prodCongr (.refl _)).trans finProdFinEquiv).trans (finCongr (pow_add ..).symm)
theorem slot_val (p : s.pid) (i : Pos h) :
    (slot s h (p, i)).val = (site s p).val * 2^h + i.val := by
  rw [mul_comm, add_comm _ i.val]
  rfl
public def flatten (s : Scale) (h : ℕ) : (s.pid → Block h α) ≃ Block (s.L+h) α :=
  (Equiv.curry ..).symm.trans ((slot s h).arrowCongr (.refl _))
theorem flatten_slot (x : s.pid → Block h α) (p : s.pid) (i : Pos h) :
    flatten s h x (slot s h (p, i)) = x p i :=
  congrFun (congrFun ((flatten s h).symm_apply_apply x) p) i
variable {σ : Type} {w k : ℕ} {S : Signals σ}
theorem bit_slot {p : σ → s.pid} (hp : s.pidCodec.Easy w S k p) (i : Pos h) (j : ℕ) :
    Bit w S k (fun x => (slot s h (p x, i)).val.testBit j) := by
  simp only [slot_val, mul_comm _ (2^h), Nat.testBit_two_pow_mul_add _ i.isLt]
  by_cases hj : j < h
  · simp only [if_pos hj]; exact Bit.const _
  · simp only [if_neg hj]
    by_cases hj' : j-h < s.L
    · simp only [site_testBit _ _ hj']
      exact hp _
    · simp only [testBit_hi _ (le_of_not_gt hj')]
      exact Bit.const _
public abbrev Dir (s : Scale) := Option (Fin s.L)
public def look (p : s.pid) : Dir s → s.pid := fun d => Option.elim d p (s.neighbor p)
theorem look_none (p : s.pid) : look p none = p := rfl
public abbrev star (x : s.pid → α) (p : s.pid) : Dir s → α := x ∘ look p
public def partnerIndex (s : Scale) (h : ℕ) (j : Fin (s.L+h)) (i : Pos h) : Dir s × Pos h :=
  if hj : j.val < h then (none, xorBit ⟨_, hj⟩ i)
  else (some ⟨j.val-h, by omega⟩, i)
theorem xorBit_slot (p : s.pid) (i : Pos h) (j : Fin (s.L+h)) :
    xorBit j (slot s h (p, i)) =
      slot s h (look p (partnerIndex s h j i).1, (partnerIndex s h j i).2) := by
  apply Fin.ext
  change partner _ _ = _
  rw [slot_val, slot_val]
  unfold partnerIndex
  split
  · rename_i hj
    exact partner_local _ i.isLt hj
  · rename_i hj
    simp only [look, Option.elim_some, site_neighbor]
    exact partner_cross _ i.isLt (le_of_not_gt hj)
theorem test_all_fin {n : ℕ} {R : Fin n → σ → Prop} (h : ∀ i, Test w S k (R i)) :
    Test w S (n*(k+1)) (fun x => ∀ i, R i x) := by
  simpa only [Nat.card_fin] using Test.all h
theorem fast_pi_fin {c : Codec α} (n : ℕ) (h : c.Fast w k) :
    (pi (fun _ : Fin n => c)).Fast w (n * (k+1)) := by
  simpa only [Nat.card_fin] using Fast.pi (fun _ : Fin n => h)
public structure Net (b : ℕ) (α : Type) where
  depth : ℕ
  dir : Fin depth → Fin b
  upd : Fin depth → Pos b → α → α → α
  run : Block b α → Fin (depth+1) → Block b α
  zero (x) : run x 0 = x
  succ (x) (t : Fin depth) (i : Pos b) :
    run x t.succ i = upd t i (run x t.castSucc i) (run x t.castSucc (xorBit (dir t) i))
namespace Net
public def output (N : Net b α) (x : Block b α) : Block b α :=
  N.run x (Fin.last _)
variable (N : Net (s.L+h) α)
public abbrev Trace := Fin (N.depth+1) → Block h α
public abbrev traceCodec (c : Codec α) : Codec N.Trace :=
  pi (fun _ => blockCodec h c)
public def trace (x : s.pid → Block h α) (p : s.pid) : N.Trace :=
  fun t i => N.run (flatten s h x) t (slot s h (p, i))
public def Check (p : s.pid) (x : Block h α) (v : Dir s → N.Trace) : Prop :=
  (∀ i, v none 0 i = x i) ∧
    ∀ (t : Fin N.depth) (i : Pos h),
      let a := partnerIndex s h (N.dir t) i
      v none t.succ i =
        N.upd t (slot s h (p, i)) (v none t.castSucc i) (v a.1 t.castSucc a.2)
theorem trace_check (x : s.pid → Block h α) (p : s.pid) :
    N.Check p (x p) (star (N.trace x) p) := by
  constructor
  · intro i
    change N.run _ 0 (slot s h (p, i)) = _
    rw [N.zero, flatten_slot]
  · intro t i
    dsimp only [star, Function.comp_apply, look_none, trace]
    rw [N.succ, xorBit_slot]
theorem check_iff (x : s.pid → Block h α) (v : s.pid → N.Trace) :
    (∀ p, N.Check p (x p) (star v p)) ↔ v = N.trace x := by
  refine ⟨fun hv => ?_, by rintro rfl; exact N.trace_check _⟩
  funext p t i
  induction t using Fin.induction generalizing p i with
  | zero =>
      exact ((hv p).1 i).trans ((N.trace_check x p).1 i).symm
  | succ t ih =>
      refine ((hv p).2 t i).trans (Eq.trans ?_ ((N.trace_check x p).2 t i).symm)
      exact congrArg₂ _ (ih _ _) (ih _ _)
public def last (v : N.Trace) : Block h α := v (Fin.last _)
theorem last_trace (x : s.pid → Block h α) (p : s.pid) (i : Pos h) :
    N.last (N.trace x p) i = N.output (flatten s h x) (slot s h (p, i)) := rfl
public def testCost (c : Codec α) (k j : ℕ) :=
  2^h * (c.len * (k+k+2) + 1) + N.depth * (2^h * (c.len * (k+j+2)+1) + 1) + 1
variable {c : Codec α}
theorem fast_trace (hc : c.Fast w k) :
    (N.traceCodec c).Fast w ((N.depth+1) * (2^h * (k+1) + 1)) :=
  fast_pi_fin _ (fast_pi_fin _ hc)
public def Quick (c : Codec α) (w : ℕ) (S : Signals σ) (p : σ → s.pid) (k j : ℕ) : Prop :=
  ∀ t i (f g : σ → α), c.Easy w S k f → c.Easy w S k g →
    c.Easy w S j (fun x => N.upd t (slot s h (p x, i)) (f x) (g x))
theorem test {p : σ → s.pid} {x : σ → Block h α} {v : σ → Dir s → N.Trace} {j : ℕ}
    (hu : N.Quick c w S p k j)
    (hx : (blockCodec h c).Easy w S k x)
    (hv : ∀ d, (N.traceCodec c).Easy w S k (fun a => v a d)) :
    Test w S (N.testCost c k j) (fun a => N.Check (p a) (x a) (v a)) := by
  have he (d t i) : c.Easy w S k (fun a => v a d t i) := ((hv d).apply t).apply i
  exact (test_all_fin fun i => (he none 0 i).eq (hx.apply i)).and (test_all_fin fun t =>
    test_all_fin fun i => (he _ _ _).eq (hu t i _ _ (he _ _ _) (he _ _ _)))
end Net
public def sorter (b : ℕ) (α : Type) [LinearOrder α] : Net b α where
  depth := (layers b).length
  dir t := ((layers b).get t).j
  upd t i x y := if ((layers b).get t).minSel i then min x y else max x y
  run := logbook
  zero := logbook_first
  succ x t i := congrFun (logbook_succ x t) i
section
variable [LinearOrder α]
private theorem sorter_output (x : Block b α) :
    (sorter b α).output x = sort b true x :=
  logbook_last x
theorem sorter_depth (b : ℕ) (α : Type) [LinearOrder α] :
    (sorter b α).depth ≤ b ^ 2 :=
  length_layers _
theorem sorter_monotone (x : Block b α) : Monotone ((sorter b α).output x) := by
  rw [sorter_output]
  exact sort_monotone ..
theorem sorter_sum {A : Type*} [AddCommMonoid A] (x : Block b α) (f : α → A) :
    ∑ i, f ((sorter b α).output x i) = ∑ i, f (x i) := by
  rw [sorter_output]
  simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_apply] using ((sort_perm b true x).map f).sum_eq
theorem sorter_eq_iff (x : Block b α) : (sorter b α).output x = x ↔ Monotone x := by
  refine ⟨fun h => h ▸ sorter_monotone x, fun hx => ?_⟩
  rw [sorter_output]
  exact List.ofFn_injective ((sort_perm b true x).eq_of_pairwise' (r := (· ≤ ·))
    (List.pairwise_ofFn.mpr (fun _ _ h => sort_monotone _ _ h.le))
    (List.pairwise_ofFn.mpr (fun _ _ h => hx h.le)))
theorem sorter_quick {p : σ → s.pid} {c : Codec α} {j : ℕ}
    (hp : s.pidCodec.Easy w S k p)
    (hle : ∀ (x y : σ → α), c.Easy w S k x → c.Easy w S k y →
      Test w S j (fun a => x a ≤ y a)) :
    (sorter (s.L+h) α).Quick c w S p k (4*k+j+3) := by
  intro t i f g hf hg
  let l := (layers (s.L+h)).get t
  have hm : Test w S (k+k+1) (fun a => l.minSel (slot s h (p a, i)) = true) :=
    ((bit_slot hp i l.j).eq (bit_slot hp i l.a)).congr (by simp [Layer.minSel])
  have ht := hm.iff (hle _ _ hf hg)
  classical
  refine ((Easy.ite ht hf hg).mono (by omega)).congr ?_
  intro a
  change _ = (if l.minSel _ then min _ _ else max _ _)
  by_cases hl : f a ≤ g a
  · simp [hl]
  · simp [hl, min_eq_right (not_le.mp hl).le, max_eq_left (not_le.mp hl).le]
    cases l.minSel _ <;> simp
public def CheckSorted (p : s.pid) (x : Block h α) (v : Dir s → (sorter (s.L+h) α).Trace) : Prop :=
  (sorter (s.L+h) α).Check p x v ∧ ∀ i, (sorter (s.L+h) α).last (v none) i = x i
theorem checkSorted_iff (x : s.pid → Block h α) (v : s.pid → (sorter (s.L+h) α).Trace) :
    (∀ p, CheckSorted p (x p) (star v p)) ↔
      v = (sorter (s.L+h) α).trace x ∧ Monotone (flatten s h x) := by
  unfold CheckSorted
  rw [forall_and, Net.check_iff, ← sorter_eq_iff]
  apply and_congr_right
  rintro rfl
  simp only [star, Function.comp_apply, look_none, Net.last_trace]
  constructor
  · intro h'
    funext j
    obtain ⟨⟨p, i⟩, rfl⟩ := (slot s h).surjective j
    rw [h', flatten_slot]
  · intro e p i
    rw [e, flatten_slot]
theorem test_sorted {p : σ → s.pid} {x : σ → Block h α}
    {v : σ → Dir s → (sorter (s.L+h) α).Trace} {c : Codec α} {j : ℕ}
    (hu : (sorter (s.L+h) α).Quick c w S p k j)
    (hx : (blockCodec h c).Easy w S k x)
    (hv : ∀ d, ((sorter (s.L+h) α).traceCodec c).Easy w S k (fun a => v a d)) :
    Test w S ((sorter (s.L+h) α).testCost c k j + 2^h * (c.len * (k+k+2)+1)+1)
      (fun a => CheckSorted (p a) (x a) (v a)) :=
  (Net.test _ hu hx hv).and (test_all_fin fun i =>
    (((hv none).apply (Fin.last _)).apply i).eq (hx.apply i))
end
public def prev {n : ℕ} (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then n - 1 else i.val - 1, by split <;> omega⟩
namespace Shift
open Classical
private def Owe (x j : ℕ) : Prop := ∀ t < j, x.testBit t = false
private theorem owe_succ (x j : ℕ) :
    Owe x (j+1) ↔ x % 2 = 0 ∧ Owe (x/2) j := by
  constructor
  · intro h
    have := h 0 (by omega)
    rw [Nat.testBit_zero, decide_eq_false_iff_not] at this
    exact ⟨by omega, fun t ht => by rw [← Nat.testBit_add_one]; exact h _ (by omega)⟩
  · rintro ⟨hx, h⟩ (_|t) ht
    · simp [Nat.testBit_zero, hx]
    · rw [Nat.testBit_add_one]
      exact h _ (by omega)
private theorem borrow {x : ℕ} (hx : 0 < x) (j : ℕ) :
    (x-1).testBit j = (x.testBit j ^^ decide (Owe x j)) := by
  induction j generalizing x with
  | zero =>
      by_cases e : x % 2 = 1
      · simp [Owe, Nat.testBit_zero, e, show (x-1) % 2 = 0 by omega]
      · simp [Owe, Nat.testBit_zero, e, show (x-1) % 2 = 1 by omega]
  | succ j ih =>
      simp only [owe_succ, Nat.testBit_add_one]
      by_cases e : x % 2 = 0
      · rw [show (x-1)/2 = x/2 - 1 by omega]
        simpa [e] using (ih (x := x/2) (by omega))
      · rw [show (x-1)/2 = x/2 by omega]
        simp [e]
private theorem owe_xor_iff (i : Pos b) (t : Fin b) {j : ℕ} (hj : j ≤ t.val) :
    Owe (xorBit t i) j ↔ Owe i j := by
  unfold Owe
  refine forall_congr' fun a => imp_congr_right fun ha => ?_
  simp [xorBit_bit, (ha.trans_le hj).ne']
private def source (t : ℕ) (i : Pos b) : Pos b :=
  (bitEquiv b).symm fun j => i.val.testBit j.val ^^ decide (j.val < t ∧ Owe i j.val)
private theorem source_test (t : ℕ) (i : Pos b) {j : ℕ} (hj : j < b) :
    (source t i).val.testBit j = (i.val.testBit j ^^ decide (j < t ∧ Owe i j)) :=
  congrFun ((bitEquiv b).apply_symm_apply _) ⟨j, hj⟩
private theorem source_zero (i : Pos b) : source 0 i = i := by
  apply pos_ext; intro j hj
  simp [source_test _ _ hj]
private theorem source_last (i : Pos b) : source b i = prev i := by
  apply pos_ext
  intro j hj
  by_cases hi : i.val = 0
  · simp [source_test _ _ hj, hj, prev, hi, Owe, Nat.testBit_two_pow_sub_one]
  · simpa [source_test _ _ hj, hj, prev, hi] using (borrow (Nat.pos_of_ne_zero hi) j).symm
private theorem source_succ (t : Fin b) (i : Pos b) :
    source (t.val+1) i = if Owe i t then source t (xorBit t i) else source t i := by
  split
  · rename_i hi
    apply pos_ext; intro j hj
    rw [source_test _ _ hj, source_test _ _ hj, xorBit_bit]
    rcases lt_trichotomy j t.val with h|h|h
    · simp [h, h.ne', show j < t.val+1 by omega, owe_xor_iff i t h.le]
    · subst j; simp [hi]
    · simp [h.ne, not_lt_of_ge h.le, show ¬ j < t.val+1 by omega]
  · rename_i hi
    apply pos_ext; intro j hj
    rw [source_test _ _ hj, source_test _ _ hj]
    by_cases h : j = t.val
    · subst j; simp [hi]
    · simp only [show (j < t.val+1) = (j < t.val) by exact propext (by omega)]
end Shift
open Shift
open Classical in
public def shift (b : ℕ) (α : Type) : Net b α where
  depth := b
  dir t := t
  upd t i a y := if Owe i t then y else a
  run x t i := x (source t i)
  zero x := by funext i; simp [source_zero]
  succ x t i := by
    change x (source (t.val+1) i) = _
    rw [source_succ, apply_ite x]
    rfl
theorem shift_depth (b : ℕ) (α : Type) : (shift b α).depth = b := by unfold shift; rfl
theorem shift_output (x : Block b α) (i : Pos b) :
    (shift b α).output x i = x (prev i) :=
  congrArg x (source_last i)
private theorem test_owe {p : σ → s.pid} (hp : s.pidCodec.Easy w S k p)
    (i : Pos h) (t : ℕ) :
    Test w S (t*(k+2)) (fun a => Owe (slot s h (p a, i)) t) := by
  have hm (j : Fin t) := (bit_slot hp i j.val).eq (Bit.const (k := 0) false)
  apply (test_all_fin hm).congr
  intro a
  exact ⟨fun e j hj => e ⟨j, hj⟩, fun e j => e _ j.isLt⟩
theorem shift_quick {p : σ → s.pid} (hp : s.pidCodec.Easy w S k p) (c : Codec α) :
    (shift (s.L+h) α).Quick c w S p k ((s.L+h)*(k+2)+k+k+1) := by
  classical
  intro t i f g hf hg
  exact Easy.ite ((test_owe hp i t.val).mono (Nat.mul_le_mul_right _ t.isLt.le)) hg hf
theorem test_slot_zero {p : σ → s.pid} (hp : s.pidCodec.Easy w S k p) (i : Pos h) :
    Test w S ((s.L+h)*(k+2)) (fun a => (slot s h (p a, i)).val = 0) := by
  refine (test_owe hp i _).congr (fun a => ⟨fun h' => congrArg Fin.val (pos_ext (i' := 0) ?_), ?_⟩)
  · intro j hj
    rw [h' j hj]
    exact (Nat.zero_testBit _).symm
  · intro e _ _
    rw [e, Nat.zero_testBit]
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostCargo ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
open Codec
variable (s : Scale)
public def span := s.B (10^610)
public def ch := (peak-gap/20) * s.T
theorem pow_ch : 2 ^ ch s = s.B (peak-gap/20) := (s.B_eq _).symm
public abbrev Label := Fin (span s) → Bool
public abbrev labelCodec : Codec (Label s) := word _
public abbrev Box := Bool × Label s
public abbrev boxCodec : Codec (Box s) := bool.prod (labelCodec s)
public abbrev Addr := Box s ⊕ (Fin 3 ⊕ s.pid)
public abbrev addrCodec : Codec (Addr s) := (boxCodec s).sum ((fin 3).sum s.pidCodec)
public abbrev Amt := Signed (span s)
public abbrev amtCodec : Codec (Amt s) := signed _
public structure Letter where
  addr : Addr s
  amt : Amt s
public def letterEquiv : Letter s ≃ Addr s × Amt s where
  toFun l := (l.addr, l.amt)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
public abbrev letterCodec := ((addrCodec s).prod (amtCodec s)).equiv (letterEquiv s)
variable {s}
public def threshold : Addr s → Bool
  | .inl p => p.1
  | .inr _ => false
public def limit (d : Addr s) : ℤ := (threshold d).toNat
theorem limit_nonneg (d : Addr s) : 0 ≤ limit d := Int.natCast_nonneg _
theorem limit_small (d : Addr s) : (limit d).natAbs ≤ 1 := by
  unfold limit
  cases threshold d <;> decide
public def charge (l : Letter s) (d : Addr s) : ℤ :=
  postAt l.addr l.amt.val d
theorem charge_self (l : Letter s) : charge l l.addr = l.amt.val := by simp [charge, postAt_apply]
theorem charge_eq_zero (l : Letter s) {d} (h : d ≠ l.addr) : charge l d = 0 := if_neg h
public def Fits (x : s.pid → Block (ch s) (Letter s)) : Prop :=
  ∀ d, ∑ p, ∑ i, charge (x p i) d ≤ limit d
namespace Letter
public def rank (l : Letter s) :=
  toLex ((addrCodec s).encNat l.addr, (amtCodec s).encNat l.amt)
public instance : LinearOrder (Letter s) :=
  LinearOrder.lift' rank (fun _ _ h =>
    let h1 := Prod.mk.inj (toLex.injective h)
    (letterEquiv s).injective <| Prod.ext
      ((addrCodec s).encNat.injective h1.1)
      ((amtCodec s).encNat.injective h1.2))
private theorem key_mono {l m : Letter s} (h : l ≤ m) :
    (addrCodec s).encNat l.addr ≤ (addrCodec s).encNat m.addr :=
  Prod.Lex.monotone_fst l.rank m.rank h
theorem addr_middle {l m n : Letter s} (hl : l ≤ m) (hn : m ≤ n) (e : l.addr = n.addr) :
    l.addr = m.addr :=
  (addrCodec s).encNat.injective (le_antisymm (key_mono hl) (by rw [e]; exact key_mono hn))
end Letter
public instance (s : Scale) : Finite (Letter s) := (letterCodec s).finite_dom
theorem prod_flatten {α M : Type} [CommMonoid M] {h : ℕ} (x : s.pid → Block h α) (f : α → M) :
    ∏ i, f (flatten s h x i) = ∏ p, ∏ i, f (x p i) := by
  rw [← (slot s h).prod_comp, Fintype.prod_prod_type]
  simp only [flatten_slot]
theorem sum_flatten {α M : Type} [AddCommMonoid M] {h : ℕ} (x : s.pid → Block h α) (f : α → M) :
    ∑ i, f (flatten s h x i) = ∑ p, ∑ i, f (x p i) := by
  rw [← (slot s h).sum_comp, Fintype.sum_prod_type]
  simp only [flatten_slot]
namespace Cargo
public abbrev b (s : Scale) := s.L + ch s
public def accBits (s : Scale) := b s + span s
public abbrev Acc (s : Scale) := Signed (accBits s)
public abbrev accCodec (s : Scale) : Codec (Acc s) := signed _
public abbrev Bundle (s : Scale) := Letter s × Acc s
public abbrev bundleCodec (s : Scale) : Codec (Bundle s) := (letterCodec s).prod (accCodec s)
public def Cut (i : Pos (b s)) (l m : Letter s) : Prop :=
  i.val = 0 ∨ l.addr ≠ m.addr
open Classical
public def Step (i : Pos (b s)) (curr before : Bundle s) : Prop :=
  curr.2.val = curr.1.amt.val + (if Cut i curr.1 before.1 then 0 else before.2.val) ∧
    (Cut i curr.1 before.1 → before.2.val ≤ limit before.1.addr)
section Running
variable (a : Block (b s) (Letter s))
public def running (i : Pos (b s)) : Acc s :=
  ⟨∑ j, if j ≤ i then charge (a j) (a i).addr else 0, by
    apply (Int.natAbs_sum_le ..).trans
    apply (Finset.sum_le_sum (g := fun _ => 2 ^ span s) _).trans
    · simp [Pos, accBits, pow_add]
    · intro j _
      rw [charge, postAt_apply]
      split_ifs
      · exact (a j).amt.property
      all_goals exact Nat.zero_le _⟩
private theorem reset_left (ha : Monotone a) {i}
    (hc : Cut i (a i) (a (prev i))) {j} (hj : j < i) :
    (a i).addr ≠ (a j).addr := by
  change j.val < i.val at hj
  have hi : i.val ≠ 0 := by omega
  have hp : (prev i).val = i.val - 1 := if_neg hi
  intro e
  exact hc.resolve_left hi <| e.trans <| Letter.addr_middle (ha (show j.val ≤ (prev i).val by omega))
    (ha (show (prev i).val ≤ i.val by omega)) e.symm
private theorem recurrence (ha : Monotone a) (i) :
    (running a i).val = (a i).amt.val +
      (if Cut i (a i) (a (prev i)) then 0 else (running a (prev i)).val) := by
  calc
    _ = (a i).amt.val + ∑ j, if j < i then charge (a j) (a i).addr else 0 := by
      dsimp only [running]
      have h := Fintype.sum_ite_eq' i (fun _ => (a i).amt.val)
      rw [← h, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy j i with e|rfl|e
      · simp [e, e.le, e.ne]
      · simp [charge_self]
      · simp [not_lt_of_ge e.le, not_le_of_gt e, e.ne']
    _ = _ := by
      congr 1
      split
      next hc =>
        refine Finset.sum_eq_zero fun j _ => ?_
        split
        next hj => exact charge_eq_zero _ (reset_left a ha hc hj)
        next => rfl
      next hn =>
        unfold Cut at hn
        push Not at hn
        have hp : (prev i).val = i.val - 1 := if_neg hn.1
        dsimp only [running]
        refine Finset.sum_congr rfl fun j _ => ?_
        have he : j < i ↔ j ≤ prev i := show j.val < i.val ↔ j.val ≤ (prev i).val by omega
        simp only [he, hn.2]
private theorem reset_right (ha : Monotone a) {i}
    (hc : Cut i (a i) (a (prev i))) {j} (hj : prev i < j) :
    (a (prev i)).addr ≠ (a j).addr := by
  change (prev i).val < j.val at hj
  by_cases hi : i.val = 0
  · have hp : (prev i).val = 2^(b s) - 1 := if_pos hi
    omega
  have hp : (prev i).val = i.val - 1 := if_neg hi
  intro e
  exact hc.resolve_left hi <| (Letter.addr_middle (ha (show (prev i).val ≤ i.val by omega))
    (ha (show i.val ≤ j.val by omega)) e).symm
private theorem total_at_cut (ha : Monotone a) {i}
    (hc : Cut i (a i) (a (prev i))) :
    (running a (prev i)).val = ∑ j, charge (a j) (a (prev i)).addr := by
  dsimp only [running]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · rfl
  · exact (charge_eq_zero _ (reset_right a ha hc (not_le.mp ‹_›))).symm
private theorem exists_cut {d} (hd : ∃ j, d = (a j).addr) :
    ∃ i, Cut i (a i) (a (prev i)) ∧ d = (a (prev i)).addr := by
  obtain ⟨j, hj, hmax⟩ := (Finset.univ.filter fun j => d = (a j).addr).exists_max_image Fin.val
    (by simpa [Finset.Nonempty])
  have e := (Finset.mem_filter.mp hj).2
  by_cases hl : j.val + 1 < 2^(b s)
  · let i := (⟨_, hl⟩ : Pos (b s))
    have hp : prev i = j := Fin.ext (by simp [prev, i])
    refine ⟨i, ?_⟩
    rw [hp]
    exact ⟨Or.inr fun h => (Nat.not_succ_le_self j.val)
      (hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.trans h.symm⟩)), e⟩
  · have hp : prev (0 : Pos (b s)) = j := Fin.ext (by simp [prev]; omega)
    exact ⟨0, Or.inl rfl, by rwa [hp]⟩
theorem steps_iff (ha : Monotone a) (z : Block (b s) (Acc s)) :
    (∀ i, Step i (a i, z i) (a (prev i), z (prev i))) ↔
      z = running a ∧ ∀ d, ∑ i, charge (a i) d ≤ limit d := by
  constructor
  · intro h
    have e : z = running a := by
      funext i
      induction i using (wellFounded_lt (α := Pos (b s))).induction with
      | _ i ih =>
        apply Subtype.ext
        refine (h i).1.trans ?_
        rw [recurrence _ ha]
        dsimp only
        split
        · rfl
        next hn =>
          have hi : i.val ≠ 0 := fun he => hn (Or.inl he)
          have hp : (prev i).val = i.val - 1 := if_neg hi
          rw [ih (prev i) (show (prev i).val < i.val by omega)]
    refine ⟨e, ?_⟩
    subst z
    intro d
    by_cases hd : ∃ j, d = (a j).addr
    · obtain ⟨i, hc, rfl⟩ := exists_cut a hd
      rw [← total_at_cut a ha hc]
      exact (h i).2 hc
    · rw [Finset.sum_eq_zero (fun j _ => charge_eq_zero _ (fun he => hd ⟨j, he⟩))]
      exact limit_nonneg _
  · rintro ⟨rfl, h⟩ i
    exact ⟨recurrence a ha i, fun hc => (total_at_cut a ha hc).le.trans (h _)⟩
end Running
public abbrev sortNet (s : Scale) := sorter (s.L + ch s) (Letter s)
public abbrev shiftNet (s : Scale) := shift (s.L + ch s) (Bundle s)
public abbrev CargoBlock (s : Scale) := Block (ch s) (Letter s)
public abbrev AccBlock (s : Scale) := Block (ch s) (Acc s)
public abbrev Cert (s : Scale) := (sortNet s).Trace × AccBlock s × (shiftNet s).Trace
public abbrev certCodec (s : Scale) : Codec (Cert s) :=
  ((sortNet s).traceCodec (letterCodec s)).prod <|
    (blockCodec _ (accCodec s)).prod ((shiftNet s).traceCodec (bundleCodec s))
public def bundle (t : (sortNet s).Trace) (z : AccBlock s) : Block (ch s) (Bundle s) :=
  fun i => ((sortNet s).last t i, z i)
public def Check (p : s.pid) (x : CargoBlock s) (v : Dir s → Cert s) : Prop :=
  let y := bundle (v none).1 (v none).2.1
  (sortNet s).Check p x (fun d => (v d).1) ∧
  (shiftNet s).Check p y (fun d => (v d).2.2) ∧
  ∀ i, Step (slot s _ (p, i)) (y i) ((shiftNet s).last (v none).2.2 i)
section
variable (x : s.pid → CargoBlock s)
public def sorted := (sortNet s).output (flatten s _ x)
public def totals := (flatten s _).symm (running (sorted x))
public def message (z : s.pid → AccBlock s) (p : s.pid) :=
  bundle ((sortNet s).trace x p) (z p)
public def cert (p : s.pid) : Cert s :=
  ((sortNet s).trace x p, totals x p, (shiftNet s).trace (message x (totals x)) p)
theorem fits_sorted :
    (∀ d, ∑ i, charge (sorted x i) d ≤ limit d) ↔ Fits x := by
  have e d : ∑ i, charge (sorted x i) d = ∑ p, ∑ i, charge (x p i) d :=
    (sorter_sum _ (charge · d)).trans (sum_flatten x (charge · d))
  simp only [e, Fits]
theorem flatten_message (z) (i) :
    flatten s _ (message x z) i = (sorted x i, flatten s _ z i) := by
  obtain ⟨⟨p, j⟩, rfl⟩ := (slot s _).surjective i
  rw [flatten_slot, flatten_slot]
  rfl
theorem pass_iff (z : s.pid → AccBlock s) :
    (∀ p i, Step (slot s _ (p, i)) (message x z p i)
      ((shiftNet s).last ((shiftNet s).trace (message x z) p) i)) ↔
      z = totals x ∧ Fits x := by
  rw [totals, ← (flatten s _).injective.eq_iff, Equiv.apply_symm_apply, ← fits_sorted,
    ← steps_iff (sorted x) (sorter_monotone _)]
  conv => rhs; rw [← (slot s (ch s)).forall_congr_right, Prod.forall]
  refine forall_congr' fun p => forall_congr' fun i => ?_
  rw [Net.last_trace, shift_output, flatten_message, flatten_slot]
  rfl
theorem check_iff (v : s.pid → Cert s) :
    (∀ p, Check p (x p) (star v p)) ↔ v = cert x ∧ Fits x := by
  constructor
  · intro h
    have ht := ((sortNet s).check_iff x (fun p => (v p).1)).mp (fun p => (h p).1)
    let z p := (v p).2.1
    have ey p : bundle (star v p none).1 (star v p none).2.1 = message x z p :=
      congrArg (bundle · (z p)) (congrFun ht p)
    have hu := ((shiftNet s).check_iff (message x z) (fun p => (v p).2.2)).mp
      (fun p => ey p ▸ (h p).2.1)
    obtain ⟨ez, hf⟩ := (pass_iff x z).mp fun p i => by
      rw [← hu, ← ey]
      exact (h p).2.2 i
    rw [ez] at hu
    exact ⟨funext fun p => Prod.ext (congrFun ht p)
      (Prod.ext (congrFun ez p) (congrFun hu p)), hf⟩
  · rintro ⟨rfl, hf⟩ p
    exact ⟨(sortNet s).trace_check x p, (shiftNet s).trace_check (message x (totals x)) p,
      (pass_iff x _).mpr ⟨rfl, hf⟩ p⟩
end
end Cargo
theorem fast_word_fin (w n : ℕ) : (word (Fin n)).Fast w n := by
  simpa only [Nat.card_fin] using fast_word (Fin n) (w := w)
section
variable (s) (w : ℕ)
theorem fast_label : (labelCodec s).Fast w (span s) :=
  fast_word_fin ..
theorem fast_box : (boxCodec s).Fast w (s.B (10^611)) :=
  (fast_bool.prod (fast_label s w)).mono (by
    have h1 : 1 ≤ s.B (10^610) := s.B_pos _
    change 1 + s.B (10^610) + 1 ≤ s.B (10^611)
    calc
      1 + s.B (10^610) + 1 ≤ 3 * s.B (10^610) := by omega
      _ ≤ s.B (10^611) := s.mul_B_le_ten ((by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
theorem fast_addr : (addrCodec s).Fast w (s.B (10^612)) :=
  ((fast_box s w).sum ((fast_fin 3).sum (fast_word_fin w s.L))).mono (by
    rw [show Nat.clog 2 3 = 2 by decide]
    have hL : s.L ≤ s.B (10^611) := s.L_le_B_ten (by decide)
    have h1 : 1 ≤ s.B (10^611) := s.B_pos _
    calc
      3 * (s.B (10^611) + (3 * ((2 + 3) * 3 + s.L) + 5)) + 5 ≤ 200 * s.B (10^611) := by omega
      _ ≤ s.B (10^612) := s.mul_B_le_ten ((by omega : 200 ≤ 10^3).trans (ten_pow_le_horizon (by decide))) (by decide))
theorem fast_amt : (amtCodec s).Fast w (s.B (10^612)) :=
  (fast_signed (span s)).mono (by
    have h1 : 1 ≤ s.B (10^610) := s.B_pos _
    change 7 * s.B (10^610) + 37 ≤ s.B (10^612)
    calc
      7 * s.B (10^610) + 37 ≤ 44 * s.B (10^610) := by omega
      _ ≤ s.B (10^612) := s.mul_B_le_ten ((by decide : 44 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide))
theorem fast_letter : (letterCodec s).Fast w (s.B (10^613)) :=
  (((fast_addr s w).prod (fast_amt s w)).equiv _).mono (by
    have h1 : 1 ≤ s.B (10^612) := s.B_pos _
    calc
      s.B (10^612) + s.B (10^612) + 1 ≤ 3 * s.B (10^612) := by omega
      _ ≤ s.B (10^613) := s.mul_B_le_ten ((by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
namespace Cargo
theorem fast_acc : (accCodec s).Fast w (s.B (10^613)) :=
  (fast_signed (accBits s)).mono (by
    have hch : ch s ≤ s.B 2 := by
      rw [ch]
      exact (Nat.mul_le_mul (s.lit_le_B ((Nat.sub_le _ _).trans peak_le_horizon) le_rfl)
        s.T_lt_B1.le).trans (s.B_add 1 1).symm.le
    have hL : s.L ≤ s.B (10^610) := s.L_le_B_ten (by decide)
    have hch' : ch s ≤ s.B (10^610) := hch.trans (s.B_mono (le_trans (by decide : 2 ≤ 10^1) (ten_pow_le (by decide))))
    have h1 : 1 ≤ s.B (10^610) := s.B_pos _
    change 7 * (s.L + ch s + s.B (10^610)) + 37 ≤ s.B (10^613)
    calc
      7 * (s.L + ch s + s.B (10^610)) + 37 ≤ 60 * s.B (10^610) := by omega
      _ ≤ s.B (10^613) := s.mul_B_le_ten ((by decide : 60 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide))
theorem fast_bundle : (bundleCodec s).Fast w (s.B (10^614)) :=
  ((fast_letter s w).prod (fast_acc s w)).mono (by
    have h1 : 1 ≤ s.B (10^613) := s.B_pos _
    calc
      s.B (10^613) + s.B (10^613) + 1 ≤ 3 * s.B (10^613) := by omega
      _ ≤ s.B (10^614) := s.mul_B_le_ten ((by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
theorem sort_depth : (sortNet s).depth ≤ (b s)^2 := sorter_depth ..
theorem sh_depth : (shiftNet s).depth ≤ b s := (shift_depth ..).le
theorem fast_cert : (certCodec s).Fast w (s.B (peak-gap/30)) :=
  (((sortNet s).fast_trace (fast_letter s w)).prod
    ((fast_pi_fin _ (fast_acc s w)).prod ((shiftNet s).fast_trace (fast_bundle s w)))).mono (by
      rw [pow_ch]
      have hch : ch s ≤ s.B 2 := by
        rw [ch]
        exact (Nat.mul_le_mul (s.lit_le_B ((Nat.sub_le _ _).trans peak_le_horizon) le_rfl)
          s.T_lt_B1.le).trans (s.B_add 1 1).symm.le
      have hb1 : b s ≤ s.B 1000001 := (Nat.add_le_add le_rfl hch).trans (s.B_add_le (by omega) (by omega))
      have hsd : (sortNet s).depth + 1 ≤ s.B 3000000 :=
        (Nat.add_le_add ((sort_depth s).trans ((Nat.pow_le_pow_left hb1 2).trans (s.B_pow_le (k := 2000002) (by omega)))) le_rfl).trans
          (s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000) (by omega))
      have hshd : (shiftNet s).depth + 1 ≤ s.B 3000000 :=
        (Nat.add_le_add ((sh_depth s).trans (hb1.trans (s.B_mono (by omega : 1000001 ≤ 2000002)))) le_rfl).trans
          (s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000) (by omega))
      have hmid : s.B (peak - gap / 20) * (s.B (10^614) + 1) + 1 ≤ s.B (peak - gap / 20 + 10^615) := by
        have h1 : s.B (10^614) + 1 ≤ s.B (10^614 + 1) :=
          s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000) le_rfl
        have h2 : s.B (peak - gap / 20) * (s.B (10^614) + 1) ≤ s.B (peak - gap / 20 + 10^614 + 1) :=
          (Nat.mul_le_mul_left _ h1).trans (by rw [← s.B_add, Nat.add_assoc])
        exact (Nat.add_le_add h2 le_rfl).trans (s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000) (by
          have h10 : 10^614 + 10^614 ≤ 10^615 := add_ten_pow_le (a := 614) (b := 614) (c := 615) (by decide) (by decide)
          have h2p : 2 ≤ 10^614 := (by decide : 2 ≤ 10^1).trans (ten_pow_le (by decide))
          exact (by rw [Nat.add_assoc, Nat.add_assoc] : peak - gap / 20 + 10^614 + 1 + 1 = peak - gap / 20 + (10^614 + 2)).le.trans
            (Nat.add_le_add le_rfl ((Nat.add_le_add (le_refl (10^614)) h2p).trans h10))))
      have htr1 : ((sortNet s).depth + 1) * (s.B (peak - gap / 20) * (s.B (10^613) + 1) + 1) ≤
          s.B (peak - gap / 20 + 10^616) := by
        have hle := s.B_mono (ten_pow_le (a := 613) (b := 614) (by decide))
        refine (Nat.mul_le_mul hsd ((Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add hle le_rfl)) le_rfl).trans hmid)).trans
          (s.B_mul_le ?_)
        have : 3000000 ≤ 10^615 := (by omega : 3000000 ≤ 10^7).trans (ten_pow_le (by decide))
        have := add_ten_pow_le (a := 615) (b := 615) (c := 616) (by decide) (by decide)
        omega
      have htr2 : ((shiftNet s).depth + 1) * (s.B (peak - gap / 20) * (s.B (10^614) + 1) + 1) ≤
          s.B (peak - gap / 20 + 10^616) := by
        refine (Nat.mul_le_mul hshd hmid).trans (s.B_mul_le ?_)
        have : 3000000 ≤ 10^615 := (by omega : 3000000 ≤ 10^7).trans (ten_pow_le (by decide))
        have := add_ten_pow_le (a := 615) (b := 615) (c := 616) (by decide) (by decide)
        omega
      have hacc : s.B (peak - gap / 20) * (s.B (10^613) + 1) ≤ s.B (peak - gap / 20 + 10^616) :=
        le_trans (Nat.le_succ _) ((Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add
          (s.B_mono (ten_pow_le (a := 613) (b := 614) (by decide))) le_rfl)) le_rfl).trans
          (hmid.trans (s.B_mono (by have := ten_pow_le (a := 615) (b := 616) (by decide); omega))))
      have hsub := Scale.peak_sub_gap_add_le (a := 30) (b := 20) (k := 10^617)
        (by decide) (by decide) (by decide) (by decide) (ten_pow_le (by decide))
      have h1 : 1 ≤ s.B (peak - gap / 20 + 10^616) := s.B_pos _
      calc
        _ ≤ 5 * s.B (peak - gap / 20 + 10^616) := by omega
        _ ≤ s.B 1 * s.B (peak - gap / 20 + 10^616) := Nat.mul_le_mul_right _
          (s.lit_le_B ((by decide : 5 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) le_rfl)
        _ = s.B (peak - gap / 20 + 10^616 + 1) := by rw [← s.B_add, Nat.add_comm 1]
        _ ≤ s.B (peak - gap / 30) := s.B_mono (by
          have h17 := add_ten_pow_le (a := 616) (b := 616) (c := 617) (by decide) (by decide)
          have h1p : 1 ≤ 10^616 := ten_pow_pos _
          have : peak - gap / 20 + 10^616 + 1 ≤ peak - gap / 20 + 10^617 := by
            rw [Nat.add_assoc]; exact Nat.add_le_add le_rfl ((Nat.add_le_add (le_refl (10^616)) h1p).trans h17)
          exact this.trans hsub))
end Cargo
end
variable {σ : Type} {w k : ℕ} {S : Signals σ}
theorem bit_threshold {d : σ → Addr s} (hd : (addrCodec s).Easy w S k d) :
    Bit w S k (fun a => threshold (d a)) := by
  refine (hd (Sum.inl (Sum.inr (Sum.inl ())))).congr (fun a => ?_)
  cases d a <;> rfl
theorem digits_limit {d : σ → Addr s} (hd : (addrCodec s).Easy w S k d) :
    Digits w S (k+1) (fun a => limit (d a)) :=
  fun i => (bit_threshold hd).map (fun b => (b.toNat : ℤ).testBit i)
theorem easy_letter_iff {f : σ → Letter s} :
    (letterCodec s).Easy w S k f ↔
      (addrCodec s).Easy w S k (fun a => (f a).addr) ∧
      (amtCodec s).Easy w S k (fun a => (f a).amt) :=
  easy_equiv_iff.trans easy_prod_iff
namespace Cargo
theorem test_letter_le {f g : σ → Letter s}
    (hf : (letterCodec s).Easy w S 1 f) (hg : (letterCodec s).Easy w S 1 g) :
    Test w S (s.B (10^615)) (fun a => f a ≤ g a) := by
  obtain ⟨fx, fy⟩ := easy_letter_iff.mp hf
  obtain ⟨gx, gy⟩ := easy_letter_iff.mp hg
  refine (((fx.order_lt gx).or ((fx.eq gx).and (fy.order_le gy))).congr ?_).mono (by
    have ha : (addrCodec s).len ≤ s.B (10^612) := (fast_addr s w).len_le
    have hm : (amtCodec s).len ≤ s.B (10^612) := (fast_amt s w).len_le
    have h1 : 1 ≤ s.B (10^612) := s.B_pos (10^612)
    have h15 : s.B (10^613) ≤ s.B (10^615) := s.B_mono (ten_pow_le (by decide))
    calc
      ((addrCodec s).len + 3) * (1 + 1 + 3) +
          ((addrCodec s).len * (1 + 1 + 2) + (((amtCodec s).len + 3) * (1 + 1 + 3) + 1) + 1) + 1
          ≤ 112 * s.B (10^612) := by omega
      _ ≤ s.B (10^613) := s.mul_B_le_ten ((by decide : 112 ≤ 10^3).trans (ten_pow_le_horizon (by decide))) (by decide)
      _ ≤ s.B (10^615) := h15)
  intro a
  change _ ↔ (f a).rank ≤ (g a).rank
  rw [Prod.Lex.le_iff]
  simp only [Letter.rank, ofLex_toLex, EmbeddingLike.apply_eq_iff_eq]
  rfl
variable {p : σ → s.pid}
open Classical
theorem test_step {x y : σ → Bundle s}
    (hp : s.pidCodec.Easy w S 1 p)
    (hx : (bundleCodec s).Easy w S 1 x)
    (hy : (bundleCodec s).Easy w S 1 y) (i : Pos (ch s)) :
    Test w S (s.B (10^620)) (fun a => Step (slot s _ (p a, i)) (x a) (y a)) := by
  obtain ⟨xd, xm⟩ := easy_letter_iff.mp hx.fst
  obtain ⟨yd, _⟩ := easy_letter_iff.mp hy.fst
  let C a := Cut (slot s _ (p a, i)) (x a).1 (y a).1
  have hc : Test w S (s.B (10^615)) C :=
    ((test_slot_zero hp i).or (xd.eq yd).not).mono (by
      have ha : (addrCodec s).len ≤ s.B (10^612) := (fast_addr s w).len_le
      have hL : s.L ≤ s.B (10^612) := s.L_le_B_ten (by decide)
      have hch : ch s ≤ s.B (10^612) := by
        rw [ch]
        exact ((Nat.mul_le_mul (s.lit_le_B ((Nat.sub_le _ _).trans peak_le_horizon) le_rfl)
          s.T_lt_B1.le).trans (s.B_add 1 1).symm.le).trans
          (s.B_mono (le_trans (by decide : 2 ≤ 10^1) (ten_pow_le (by decide))))
      have h1 : 1 ≤ s.B (10^612) := s.B_pos (10^612)
      calc
        (s.L + ch s) * (1 + 2) + ((addrCodec s).len * (1 + 1 + 2) + 1) + 1
            ≤ 20 * s.B (10^612) := by omega
        _ ≤ s.B (10^615) := s.mul_B_le_ten ((by decide : 20 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide))
  have hd := Digits.ite hc (.const (k := 0) 0) hy.snd.signed_val
  have hbd a : ((x a).1.amt.val + (if C a then 0 else (y a).2.val)).natAbs ≤ 2^(accBits s + 1) := by
    apply (Int.natAbs_add_le ..).trans
    rw [pow_succ, mul_two]
    apply Nat.add_le_add
    · exact (x a).1.amt.property.trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))
    · split
      · exact Nat.zero_le _
      · exact (y a).2.property
  have he := hx.snd.signed_val.eq (xm.signed_val.add hd _ hbd) _
    (fun a => (x a).2.property.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))) hbd
  have hl := hy.snd.signed_val.le (digits_limit yd) _ (fun a => (y a).2.property)
    (fun _ => (limit_small _).trans (Nat.one_le_two_pow))
  exact (he.and (hc.imp hl)).mono (by
    have hch : ch s ≤ s.B (10^610) := by
      rw [ch]
      exact ((Nat.mul_le_mul (s.lit_le_B ((Nat.sub_le _ _).trans peak_le_horizon) le_rfl)
        s.T_lt_B1.le).trans (s.B_add 1 1).symm.le).trans (s.B_mono (le_trans (by decide : 2 ≤ 10^1) (ten_pow_le (by decide))))
    have hL : s.L ≤ s.B (10^610) := s.L_le_B_ten (by decide)
    have h1 : 1 ≤ s.B (10^610) := s.B_pos _
    have hacc : accBits s ≤ s.B (10^611) := by
      change s.L + ch s + s.B (10^610) ≤ _
      calc
        _ ≤ 3 * s.B (10^610) := by omega
        _ ≤ s.B (10^611) := s.mul_B_le_ten ((by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide)
    have h15 : s.B (10^615) ≤ s.B (10^615) := le_rfl
    have hacc' : accBits s ≤ s.B (10^615) := hacc.trans (s.B_mono (ten_pow_le (by decide)))
    have h2 : s.B (10^615) * s.B (10^615) ≤ s.B (10^616) :=
      s.B_mul_B_le_ten (a := 615) (b := 615) (c := 616) (by decide) (by decide)
    have h3 : s.B (10^616) ≤ s.B (10^620) := s.B_mono (ten_pow_le (by decide))
    have hacc1 : accBits s + 1 ≤ 2 * s.B (10^615) := by have := s.B_pos (10^615); omega
    have h15p : 1 ≤ s.B (10^615) := s.B_pos (10^615)
    have h16p : 1 ≤ s.B (10^616) := s.B_pos (10^616)
    have h17p : 1 ≤ s.B (10^617) := s.B_pos (10^617)
    have h15_17 : s.B (10^615) ≤ s.B (10^617) := s.B_mono (ten_pow_le (by decide))
    have h16_17 : s.B (10^616) ≤ s.B (10^617) := s.B_mono (ten_pow_le (by decide))
    have h23 : s.B (10^616) * s.B (10^615) ≤ s.B (10^617) :=
      s.B_mul_B_le_ten (a := 616) (b := 615) (c := 617) (by decide) (by decide)
    have hA : (accBits s).succ + 2 ≤ 4 * s.B (10^615) := by omega
    have hB : accBits s + 1 + 2 ≤ 4 * s.B (10^615) := by omega
    have hC : 1 + (s.B (10^615) + 0 + 1 + 1) + 2 ≤ 6 * s.B (10^615) := by omega
    have hBC : (accBits s + 1 + 2) * (1 + (s.B (10^615) + 0 + 1 + 1) + 2) ≤ 24 * s.B (10^616) := by
      calc
        _ ≤ (4 * s.B (10^615)) * (6 * s.B (10^615)) := Nat.mul_le_mul hB hC
        _ = 24 * (s.B (10^615) * s.B (10^615)) := by ring
        _ ≤ 24 * s.B (10^616) := Nat.mul_le_mul_left 24 h2
    have hBC3 : 1 + (accBits s + 1 + 2) * (1 + (s.B (10^615) + 0 + 1 + 1) + 2) + 2 ≤ 27 * s.B (10^616) := by omega
    have hABC : ((accBits s).succ + 2) * (1 + (accBits s + 1 + 2) * (1 + (s.B (10^615) + 0 + 1 + 1) + 2) + 2) ≤ 108 * s.B (10^617) := by
      calc
        _ ≤ (4 * s.B (10^615)) * (27 * s.B (10^616)) := Nat.mul_le_mul hA hBC3
        _ = 108 * (s.B (10^616) * s.B (10^615)) := by ring
        _ ≤ 108 * s.B (10^617) := Nat.mul_le_mul_left 108 h23
    have htail : s.B (10^615) + ((accBits s + 3) * (1 + (1 + 1) + 3) + 1) + 1 ≤ 30 * s.B (10^615) := by omega
    calc
      ((accBits s).succ + 2) * (1 + (accBits s + 1 + 2) * (1 + (s.B (10^615) + 0 + 1 + 1) + 2) + 2) +
          (s.B (10^615) + ((accBits s + 3) * (1 + (1 + 1) + 3) + 1) + 1) + 1
          ≤ 140 * s.B (10^617) := by omega
      _ ≤ s.B (10^620) := s.mul_B_le_ten (m := 140) (a := 617) (c := 620)
          ((by omega : 140 ≤ 10^3).trans (ten_pow_le_horizon (by decide))) (by decide))
theorem test {x : σ → CargoBlock s} {v : σ → Dir s → Cert s}
    (hp : s.pidCodec.Easy w S 1 p)
    (hx : (blockCodec _ (letterCodec s)).Easy w S 1 x)
    (hv : ∀ d, (certCodec s).Easy w S 1 (fun a => v a d)) :
    Test w S (s.B (10^1020)) (fun a => Check (p a) (x a) (v a)) := by
  have hy : (blockCodec _ (bundleCodec s)).Easy w S 1
      (fun a => bundle (v a none).1 (v a none).2.1) :=
    easy_pi_iff.mpr fun i =>
      (((hv none).fst.apply (Fin.last _)).apply i).prod ((hv none).snd.fst.apply i)
  have hstep (i) := test_step hp (hy.apply i) (((hv none).snd.snd.apply (Fin.last _)).apply i) i
  have hsort := (sortNet s).test (v := fun a d => (v a d).1)
    (sorter_quick hp (fun _ _ => test_letter_le)) hx (fun d => (hv d).fst)
  have hshift := (shiftNet s).test (v := fun a d => (v a d).2.2)
    (shift_quick hp (bundleCodec s)) hy (fun d => (hv d).snd.snd)
  exact (hsort.and (hshift.and (test_all_fin hstep))).mono (by
    unfold Net.testCost
    rw [pow_ch]
    have hch : ch s ≤ s.B 2 := by
      rw [ch]
      exact (Nat.mul_le_mul (s.lit_le_B ((Nat.sub_le _ _).trans peak_le_horizon) le_rfl)
        s.T_lt_B1.le).trans (s.B_add 1 1).symm.le
    have hb1 : b s ≤ s.B 1000001 := (Nat.add_le_add le_rfl hch).trans (s.B_add_le (by omega) (by omega))
    have hsd : (sortNet s).depth ≤ s.B (10^7) :=
      ((sort_depth s).trans ((Nat.pow_le_pow_left hb1 2).trans (s.B_pow_le (k := 2000002) (by omega)))).trans
        (s.B_mono (by omega : 2000002 ≤ 10^7))
    have hshd : (shiftNet s).depth ≤ s.B (10^7) :=
      ((sh_depth s).trans hb1).trans (s.B_mono (by omega : 1000001 ≤ 10^7))
    have hl : (letterCodec s).len ≤ s.B (10^613) := (fast_letter s w).len_le
    have hbu : (bundleCodec s).len ≤ s.B (10^614) := (fast_bundle s w).len_le
    have hbp : s.B (peak - gap / 20) ≤ s.B (10^1000) := s.B_mono ((Nat.sub_le _ _).trans peak_eq.le)
    have h614 : s.B (10^614) ≤ s.B (10^615) := s.B_mono (ten_pow_le (by decide))
    have h613 : s.B (10^613) ≤ s.B (10^615) := s.B_mono (ten_pow_le (by decide))
    have hpos := s.B_pos (10^615)
    have hmul : s.B (10^615) * (4 * s.B (10^615)) + 1 ≤ s.B (10^620) := by
      have : 4 * s.B (10^615) ≤ s.B (10^616) :=
        s.mul_B_le_ten ((by decide : 4 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide)
      exact (Nat.add_le_add (Nat.mul_le_mul_left _ this) le_rfl).trans
        (s.B_mul_B_add_one_le_ten (a := 615) (b := 616) (c := 620) (by decide) (by decide))
    have hsort1 : s.B (peak - gap / 20) * ((letterCodec s).len * (1 + 1 + 2) + 1) + 1 ≤ s.B (10^1010) := by
      have ha : (letterCodec s).len * (1 + 1 + 2) + 1 ≤ s.B (10^620) := by
        calc
          _ ≤ 5 * s.B (10^615) := by omega
          _ ≤ s.B (10^620) := s.mul_B_le_ten ((by decide : 5 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide)
      exact (Nat.add_le_add (Nat.mul_le_mul hbp ha) le_rfl).trans
        (s.B_mul_B_add_one_le_ten (a := 1000) (b := 620) (c := 1010) (by decide) (by decide))
    have hsort2 : s.B (peak - gap / 20) * ((letterCodec s).len * (1 + (4 * 1 + s.B (10^615) + 3) + 2) + 1) + 1 ≤ s.B (10^1010) := by
      have ha : (letterCodec s).len * (1 + (4 * 1 + s.B (10^615) + 3) + 2) + 1 ≤ s.B (10^620) := by
        have h10 : 1 + (4 * 1 + s.B (10^615) + 3) + 2 ≤ 11 * s.B (10^615) := by omega
        have h11 : 11 * s.B (10^615) ≤ s.B (10^616) :=
          s.mul_B_le_ten ((by decide : 11 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide)
        exact (Nat.add_le_add (Nat.mul_le_mul (hl.trans h613) (h10.trans h11)) le_rfl).trans
          (s.B_mul_B_add_one_le_ten (a := 615) (b := 616) (c := 620) (by decide) (by decide))
      exact (Nat.add_le_add (Nat.mul_le_mul hbp ha) le_rfl).trans
        (s.B_mul_B_add_one_le_ten (a := 1000) (b := 620) (c := 1010) (by decide) (by decide))
    have hshift2 : s.B (peak - gap / 20) * ((bundleCodec s).len * (1 + 1 + 2) + 1) + 1 ≤ s.B (10^1010) := by
      have ha : (bundleCodec s).len * (1 + 1 + 2) + 1 ≤ s.B (10^620) := by
        calc
          _ ≤ 5 * s.B (10^615) := by omega
          _ ≤ s.B (10^620) := s.mul_B_le_ten ((by decide : 5 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide)
      exact (Nat.add_le_add (Nat.mul_le_mul hbp ha) le_rfl).trans
        (s.B_mul_B_add_one_le_ten (a := 1000) (b := 620) (c := 1010) (by decide) (by decide))
    have hshift2' : s.B (peak - gap / 20) * ((bundleCodec s).len * (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2) + 1) + 1 ≤ s.B (10^1010) := by
      have hch15 : ch s ≤ s.B (10^615) := hch.trans (s.B_mono (le_trans (by decide : 2 ≤ 10^1) (ten_pow_le (by decide))))
      have hL15 : s.L ≤ s.B (10^615) := s.L_le_B_ten (by decide)
      have ha : (bundleCodec s).len * (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2) + 1 ≤ s.B (10^620) := by
        have h12 : 1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2 ≤ 15 * s.B (10^615) := by omega
        have h15 : 15 * s.B (10^615) ≤ s.B (10^616) :=
          s.mul_B_le_ten ((by decide : 15 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide)
        exact (Nat.add_le_add (Nat.mul_le_mul (hbu.trans h614) (h12.trans h15)) le_rfl).trans
          (s.B_mul_B_add_one_le_ten (a := 615) (b := 616) (c := 620) (by decide) (by decide))
      exact (Nat.add_le_add (Nat.mul_le_mul hbp ha) le_rfl).trans
        (s.B_mul_B_add_one_le_ten (a := 1000) (b := 620) (c := 1010) (by decide) (by decide))
    have hstep_c : s.B (peak - gap / 20) * (s.B (10^620) + 1) + 1 ≤ s.B (10^1010) := by
      have ha : s.B (10^620) + 1 ≤ s.B (10^621) :=
        s.B_add_lit_le ((by decide : 1 ≤ 10^1).trans (ten_pow_le_horizon (by decide)))
          ((Nat.add_le_add (le_refl (10^620)) (ten_pow_pos 620)).trans
            (add_ten_pow_le (a := 620) (b := 620) (c := 621) (by decide) (by decide)))
      exact (Nat.add_le_add (Nat.mul_le_mul hbp ha) le_rfl).trans
        (s.B_mul_B_add_one_le_ten (a := 1000) (b := 621) (c := 1010) (by decide) (by decide))
    have ht1 : (sortNet s).depth * (s.B (peak - gap / 20) * ((letterCodec s).len * (1 + (4 * 1 + s.B (10^615) + 3) + 2) + 1) + 1) ≤ s.B (10^1011) :=
      (Nat.mul_le_mul hsd hsort2).trans (s.B_mul_B_le_ten (a := 7) (b := 1010) (c := 1011) (by decide) (by decide))
    have ht2 : (shiftNet s).depth * (s.B (peak - gap / 20) * ((bundleCodec s).len * (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2) + 1) + 1) ≤ s.B (10^1011) :=
      (Nat.mul_le_mul hshd hshift2').trans (s.B_mul_B_le_ten (a := 7) (b := 1010) (c := 1011) (by decide) (by decide))
    have h1010 : s.B (10^1010) ≤ s.B (10^1011) := s.B_mono (ten_pow_le (by decide))
    have hp11 : 1 ≤ s.B (10^1011) := s.B_pos (10^1011)
    have hsort1' : s.B (peak - gap / 20) * ((letterCodec s).len * (1 + 1 + 2) + 1) ≤ s.B (10^1011) :=
      (Nat.le_succ _).trans (hsort1.trans h1010)
    have hshift1' : s.B (peak - gap / 20) * ((bundleCodec s).len * (1 + 1 + 2) + 1) ≤ s.B (10^1011) :=
      (Nat.le_succ _).trans (hshift2.trans h1010)
    have hstep' : s.B (peak - gap / 20) * (s.B (10^620) + 1) ≤ s.B (10^1011) :=
      (Nat.le_succ _).trans (hstep_c.trans h1010)
    calc
      (s.B (peak - gap / 20) * ((letterCodec s).len * (1 + 1 + 2) + 1) +
        (sortNet s).depth * (s.B (peak - gap / 20) * ((letterCodec s).len * (1 + (4 * 1 + s.B (10^615) + 3) + 2) + 1) + 1) + 1) +
        ((s.B (peak - gap / 20) * ((bundleCodec s).len * (1 + 1 + 2) + 1) +
          (shiftNet s).depth * (s.B (peak - gap / 20) * ((bundleCodec s).len * (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2) + 1) + 1) + 1) +
          s.B (peak - gap / 20) * (s.B (10^620) + 1) + 1) + 1
          ≤ 10 * s.B (10^1011) := by omega
      _ ≤ s.B (10^1020) := s.mul_B_le_ten ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
end Cargo
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostPacket ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
open Codec
variable (s : Scale)
public abbrev Weight := Signed 0
theorem wt_abs (u : Weight) : |u.val| ≤ 1 := by
  have := u.property
  rw [abs_le]; omega
public abbrev arity := s.B (10^600)
public abbrev Notes := Fin (arity s) → Box s × Amt s
public abbrev notesCodec : Codec (Notes s) :=
  pi fun _ => (boxCodec s).prod (amtCodec s)
public structure Payload where
  label : Label s
  wt : Weight
  special : Fin 3 → Amt s
  notes : Notes s
public def payloadEquiv : Payload s ≃ Label s × Weight × (Fin 3 → Amt s) × Notes s where
  toFun a := (a.label, a.wt, a.special, a.notes)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
public abbrev payloadCodec : Codec (Payload s) :=
  ((labelCodec s).prod ((signed 0).prod
    ((pi fun _ => amtCodec s).prod (notesCodec s)))).equiv (payloadEquiv s)
public abbrev Data := Option s.Header × Payload s
public abbrev dataCodec : Codec (Data s) :=
  s.headerCodec.option.prod (payloadCodec s)
public abbrev testBudget := s.B (10^700)
public abbrev arityGate := s.B 30000
public abbrev Script := JointPairs.Script (testBudget s) (arityGate s)
public abbrev scriptCodec : Codec (Script s) := JointPairs.scriptCodec _ _
public structure Packet where
  body : Payload s
  script : Script s
public def packetEquiv : Packet s ≃ Payload s × Script s where
  toFun u := (u.body, u.script)
  invFun t := ⟨t.1, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
public abbrev packetCodec : Codec (Packet s) :=
  ((payloadCodec s).prod (scriptCodec s)).equiv (packetEquiv s)
public instance : Finite (Packet s) := (packetCodec s).finite_dom
public instance : LinearOrder (Packet s) := (packetCodec s).order
theorem fast_payload (w : ℕ) : (payloadCodec s).Fast w (s.B (10^615)) :=
  let hn := fast_pi_fin (arity s) ((fast_box s w).prod (fast_amt s w))
  let hh := (fast_label s w).prod ((fast_signed 0).prod ((fast_pi_fin 3 (fast_amt s w)).prod hn))
  (hh.equiv (payloadEquiv s)).mono (by
    have h1 := s.B_pos (10^612)
    have h10 : s.B (10^610) ≤ s.B (10^612) := s.B_mono (ten_pow_le (by decide))
    have h11 : s.B (10^611) ≤ s.B (10^612) := s.B_mono (ten_pow_le (by decide))
    have h600 : s.B (10^600) ≤ s.B (10^612) := s.B_mono (ten_pow_le (by decide))
    have hmul : s.B (10^612) * s.B (10^612) ≤ s.B (10^613) := s.B_mul_B_le_ten (by decide) (by decide)
    have h13 : s.B (10^612) ≤ s.B (10^613) := s.B_mono (ten_pow_le (by decide))
    have hpos := s.B_pos (10^613)
    have hmul2 : s.B (10^600) * (s.B (10^611) + s.B (10^612) + 1 + 1) ≤ 4 * s.B (10^613) := by
      have : s.B (10^611) + s.B (10^612) + 1 + 1 ≤ 4 * s.B (10^612) := by omega
      calc
        _ ≤ s.B (10^612) * (4 * s.B (10^612)) := Nat.mul_le_mul h600 this
        _ = 4 * (s.B (10^612) * s.B (10^612)) := by ring
        _ ≤ 4 * s.B (10^613) := Nat.mul_le_mul_left 4 hmul
    have hsp : span s = s.B (10^610) := rfl
    have har : arity s = s.B (10^600) := rfl
    have hmul2' : arity s * (s.B (10^611) + s.B (10^612) + 1 + 1) ≤ 4 * s.B (10^613) := by rw [har]; exact hmul2
    have h12_13 : s.B (10^612) ≤ s.B (10^613) := h13
    have h10_13 : s.B (10^610) ≤ s.B (10^613) := h10.trans h13
    calc
      span s + (7 * 0 + 37 + (3 * (s.B (10^612) + 1) + arity s * (s.B (10^611) + s.B (10^612) + 1 + 1) + 1) + 1) + 1
          ≤ 100 * s.B (10^613) := by omega
      _ ≤ s.B (10^615) := s.mul_B_le_ten ((by omega : 100 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide))
theorem fast_packet (w : ℕ) : (packetCodec s).Fast w (s.B (10^710)) :=
  let hs := fast_pi_fin (testBudget s) (fast_word_fin w (arityGate s))
  (((fast_payload s w).prod hs).equiv (packetEquiv s)).mono (by
    have h1 : 1 ≤ s.B (10^700) := s.B_pos (10^700)
    have h15 : s.B (10^615) ≤ s.B (10^700) := s.B_mono (ten_pow_le (by decide))
    have h30 : s.B 30000 ≤ s.B (10^700) := s.B_mono (le_trans (by omega : 30000 ≤ 10^5) (ten_pow_le (by decide)))
    have hmul : testBudget s * (arityGate s + 1) ≤ 2 * s.B (10^701) := by
      change s.B (10^700) * (s.B 30000 + 1) ≤ _
      calc
        _ ≤ s.B (10^700) * (2 * s.B (10^700)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (s.B (10^700) * s.B (10^700)) := by ring
        _ ≤ 2 * s.B (10^701) := Nat.mul_le_mul_left 2 (s.B_mul_B_le_ten (a := 700) (b := 700) (c := 701) (by decide) (by decide))
    have h00 : s.B (10^700) ≤ s.B (10^701) := s.B_mono (ten_pow_le (by decide))
    have hp : 1 ≤ s.B (10^701) := s.B_pos (10^701)
    calc
      s.B (10^615) + testBudget s * (arityGate s + 1) + 1 ≤ 10 * s.B (10^701) := by omega
      _ ≤ s.B (10^710) := s.mul_B_le_ten ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
theorem fast_data (w : ℕ) : (dataCodec s).Fast w (s.B (10^620)) :=
  (s.fast_headerCodec.option.prod (fast_payload s w)).mono (by
    have h9 : s.B (10^9) ≤ s.B (10^615) := s.B_mono (ten_pow_le (by decide))
    have h1 : 1 ≤ s.B (10^615) := s.B_pos (10^615)
    calc
      3 * s.B (10^9) + 1 + s.B (10^615) + 1 ≤ 10 * s.B (10^615) := by omega
      _ ≤ s.B (10^620) := s.mul_B_le_ten ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
public def requests := JointPairs.count (dataCodec s) (testBudget s)
theorem requests_le : requests s ≤ s.B (10^710) := by
  rw [requests, JointPairs.count_eq]
  have hd : (dataCodec s).len ≤ s.B (10^620) := (fast_data s 0).len_le
  have h1 : s.B (10^620) ≤ s.B (10^700) := s.B_mono (ten_pow_le (by decide))
  have hp := s.B_pos (10^700)
  have h01 : s.B (10^700) ≤ s.B (10^701) := s.B_mono (ten_pow_le (by decide))
  calc
    _ ≤ 10 * s.B (10^701) := by
      have hmul : s.B (10^700) * s.B (10^700) ≤ s.B (10^701) := s.B_mul_B_le_ten (by decide) (by decide)
      nlinarith [s.B_pos (10^701)]
    _ ≤ s.B (10^710) := s.mul_B_le_ten ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide)
theorem width_le : JointPairs.width (dataCodec s) (testBudget s) (arityGate s) ≤ s.L := by
  change Nat.clog 2 (requests s) + _ ≤ _
  have h : Nat.clog 2 (requests s) ≤ s.B 1 := by
    rw [Nat.clog_le_iff_le_pow (by decide)]
    refine (requests_le s).trans ?_
    rw [s.B_eq]
    exact Nat.pow_le_pow_right (by decide) (by
      have h1 : 10^710 ≤ s.T := s.lit_le_T (ten_pow_le_horizon (by decide))
      calc
        10^710 * s.T ≤ s.T * s.T := Nat.mul_le_mul_right _ h1
        _ = s.T ^ 2 := (pow_two s.T).symm
        _ ≤ s.B 1 := (s.T_pow_lt_B1 ((by decide : 2 ≤ 10^1).trans (ten_pow_le_horizon (by decide)))).le)
  have h30 : arityGate s + arityGate s ≤ s.B 30001 := s.B_add_le (by omega) (by omega)
  exact (Nat.add_le_add h h30).trans (s.B_add_le (i := 1) (j := 30001) (k := 1000000) (by omega) (by omega))
public def qh := (peak-gap/10) * s.T
theorem pow_qh : 2 ^ qh s = s.B (peak-gap/10) := (s.B_eq _).symm
public abbrev Seat := Option (Pos (qh s))
theorem seat_card : Fintype.card (Seat s) = s.B (peak-gap/10) + 1 := by
  simp [Seat, Pos, pow_qh]
public abbrev Plan := Seat s → Packet s
public abbrev Plans := s.pid → Plan s
public abbrev planCodec : Codec (Plan s) :=
  pi fun _ => packetCodec s
theorem fast_plan (w : ℕ) : (planCodec s).Fast w (s.B (peak-gap/15)) :=
  (Fast.pi fun _ => fast_packet s w).mono (by
    rw [Nat.card_eq_fintype_card, seat_card]
    have h1 : s.B (peak - gap / 10) + 1 ≤ s.B (peak - gap / 10 + 1) :=
      s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000) le_rfl
    have h2 : s.B (10^710) + 1 ≤ s.B (10^711) :=
      s.B_add_lit_le ((by decide : 1 ≤ 10^1).trans (ten_pow_le_horizon (by decide)))
        (by have := add_ten_pow_le (a := 710) (b := 710) (c := 711) (by decide) (by decide); have := ten_pow_pos 710; omega)
    refine (Nat.mul_le_mul h1 h2).trans (s.B_mul_le ?_)
    have hsub := Scale.peak_sub_gap_add_le (a := 15) (b := 10) (k := 10^712)
      (by decide) (by decide) (by decide) (by decide) (ten_pow_le (by decide))
    have := add_ten_pow_le (a := 711) (b := 711) (c := 712) (by decide) (by decide)
    have : 1 ≤ 10^711 := ten_pow_pos _
    omega)
variable {s}
public def request (h : Option s.Header) (u : Packet s) (i : Fin (requests s)) : s.pid :=
  JointPairs.request (width_le s) (h, u.body) u.script i
public def Allowed (x : s.Input) (h : Option s.Header) (u : Packet s) : Prop :=
  ∀ i, x (request h u i) = true
public def notesAmt (t : Notes s) (b : Box s) : ℤ :=
  ∑ j, postAt (t j).1 (t j).2.val b
public def header (x : s.Input) (i : s.Pin) (p : s.pid) : s.Header :=
  (p, x p, i)
public def tag (h : s.Header) : Seat s → Option s.Header
  | none => some h
  | some _ => none
public def ordinary (u : Plan s) : Block (qh s) (Packet s) :=
  fun j => u (some j)
public def queue (v : Plans s) := flatten s _ (ordinary ∘ v)
public def weight (u : Plan s) : ℤ :=
  ∏ a, (u a).body.wt.val
public def weights (v : Plans s) : ℤ :=
  ∏ p, weight (v p)
public def Permitted (x : s.Input) (i : s.Pin) (v : Plans s) : Prop :=
  ∀ p a, Allowed x (tag (header x i p) a) (v p a)
public structure Admissible (x : s.Input) (i : s.Pin) (v : Plans s) : Prop where
  permitted : Permitted x i v
  sorted : Monotone (queue v)
  box (b) : ∑ p, ∑ a, notesAmt (v p a).body.notes b ≤ b.1.toNat
  special (j) : ∑ p, ∑ a, ((v p a).body.special j).val ≤ 0
public def score (x : s.Input) (i : s.Pin) : ℤ :=
  ∑ᶠ v : {v // Admissible x i v}, weights v.val
theorem weight_abs (u : Plan s) : |weight u| ≤ 1 := by
  unfold weight
  generalize (Finset.univ : Finset (Seat s)) = t
  induction t using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih =>
    rw [Finset.prod_insert hi, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (wt_abs _)).trans ih
public def zeroAmt : Amt s := ⟨0, Nat.zero_le _⟩
public def oneAmt : Amt s := ⟨1, Nat.one_le_two_pow⟩
public def credit : Amt s := ⟨-((2 ^ span s : ℕ) : ℤ), by rw [Int.natAbs_neg, Int.natAbs_natCast]⟩
public abbrev Posts (s : Scale) :=
  Fin (arity s) ⊕ Fin 3 ⊕ Fin (requests s)
public def post (t : Option s.Header) (u : Packet s) : Posts s → Letter s
  | .inl j => ⟨.inl (u.body.notes j).1, (u.body.notes j).2⟩
  | .inr (.inl j) => ⟨.inr (.inl j), u.body.special j⟩
  | .inr (.inr j) => ⟨.inr (.inr (request t u j)), oneAmt⟩
public def give (h : s.Header) : Letter s :=
  ⟨.inr (.inr h.1), if h.2.1 then credit else zeroAmt⟩
public abbrev AllPosts (s : Scale) := Option (Seat s × Posts s)
public def raw (h : s.Header) (u : Plan s) : AllPosts s → Letter s
  | none => give h
  | some (a, j) => post (tag h a) (u a) j
public def allot (s : Scale) : AllPosts s ↪ Pos (ch s) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_option, Fintype.card_prod, seat_card,
      Fintype.card_sum, Fintype.card_sum]
    simp only [Pos, Fintype.card_fin, pow_ch]
    have hreq := requests_le s
    have h1 : s.B (peak - gap / 10) + 1 ≤ s.B (peak - gap / 10 + 1) :=
      s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000) le_rfl
    have h2 : arity s + (3 + requests s) ≤ s.B (10^711) := by
      have ha : s.B (10^600) ≤ s.B (10^710) := s.B_mono (ten_pow_le (by decide))
      have hp : 1 ≤ s.B (10^710) := s.B_pos (10^710)
      calc
        s.B (10^600) + (3 + requests s) ≤ 5 * s.B (10^710) := by omega
        _ ≤ s.B (10^711) := s.mul_B_le_ten ((by decide : 5 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide)
    have hmul := (Nat.mul_le_mul h1 h2).trans (s.B_mul_le (k := peak - gap / 20 - 1) (by
      have hsub := Scale.peak_sub_gap_add_le (a := 20) (b := 10) (k := 10^712)
        (by decide) (by decide) (by decide) (by decide) (ten_pow_le (by decide))
      have hge : 1 ≤ peak - gap / 20 := by
        have := Nat.div_le_self gap 20
        have := add_ten_pow_le (a := 900) (b := 900) (c := 1000) (by decide) (by decide)
        rw [gap_eq, peak_eq]; omega
      have h10 := add_ten_pow_le (a := 711) (b := 711) (c := 712) (by decide) (by decide)
      have h2p : 2 ≤ 10^711 := (by decide : 2 ≤ 10^1).trans (ten_pow_le (by decide))
      have hstep : peak - gap / 10 + (1 + 10^711) + 1 ≤ peak - gap / 10 + 10^712 := by
        rw [Nat.add_assoc (peak - gap / 10) (1 + 10^711) 1]
        have : 1 + 10^711 + 1 = 10^711 + 2 := by omega
        rw [this]
        exact Nat.add_le_add le_rfl ((Nat.add_le_add (le_refl (10^711)) h2p).trans h10)
      omega))
    exact (Nat.add_le_add hmul le_rfl).trans (s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000) (by
      have := Nat.div_le_self gap 20
      have := add_ten_pow_le (a := 900) (b := 900) (c := 1000) (by decide) (by decide)
      rw [gap_eq, peak_eq]; omega))))
public def letters (h : s.Header) (u : Plan s) : Cargo.CargoBlock s :=
  Function.extend (allot s) (raw h u) (fun _ => ⟨.inr (.inl 0), zeroAmt⟩)
public def cargo (x : s.Input) (i : s.Pin) (v : Plans s) (p : s.pid) :=
  letters (header x i p) (v p)
public def balance (x : s.Input) (i : s.Pin) (v : Plans s) (d : Addr s) : ℤ :=
  ∑ p, ∑ k, charge (cargo x i v p k) d
theorem sum_letters (h : s.Header) (u : Plan s) (d : Addr s) :
    ∑ k, charge (letters h u k) d =
      charge (give h) d + ∑ a, ∑ j, charge (post (tag h a) (u a) j) d := by
  trans ∑ j, charge (raw h u j) d
  · symm
    apply Fintype.sum_of_injective (allot s) (allot s).injective
    · intro k hk
      rw [letters, Function.extend_apply' _ _ k hk]
      simp [charge, zeroAmt]
    · intro j
      rw [letters, (allot s).injective.extend_apply]
  · rw [Fintype.sum_option, Fintype.sum_prod_type]
    rfl
section
variable (x : s.Input) (i : s.Pin) (v : Plans s)
theorem balance_box (b) :
    balance x i v (.inl b) = ∑ p, ∑ a, notesAmt (v p a).body.notes b := by
  simp only [balance, cargo, sum_letters, Fintype.sum_sum_type]
  simp [give, post, charge, postAt_apply, notesAmt, -Fintype.sum_option]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  split_ifs <;> rfl
theorem balance_special (j) :
    balance x i v (.inr (.inl j)) = ∑ p, ∑ a, ((v p a).body.special j).val := by
  simp only [balance, cargo, sum_letters, Fintype.sum_sum_type]
  simp [give, post, charge, postAt_apply]
public abbrev Reqs (s : Scale) := s.pid × Seat s × Fin (requests s)
public def req (r : Reqs s) : s.pid :=
  request (tag (header x i r.1) r.2.1) (v r.1 r.2.1) r.2.2
public def hits (q : s.pid) : Finset (Reqs s) :=
  Finset.univ.filter (fun r => q = req x i v r)
theorem balance_pid (q : s.pid) :
    balance x i v (.inr (.inr q)) =
      (if x q then -((2 ^ span s : ℕ) : ℤ) else 0) + (hits x i v q).card := by
  simp only [balance, cargo, sum_letters, Fintype.sum_sum_type]
  rw [Finset.sum_add_distrib]
  congr 1
  · simp [give, header, charge, postAt_apply]
    split_ifs with h <;> simp [h, credit, zeroAmt]
  · rw [show ((hits x i v q).card : ℤ) = ∑ _ ∈ hits x i v q, (1 : ℤ) by simp]
    rw [hits, Finset.sum_filter]
    simp [post, charge, postAt_apply, oneAmt, -Fintype.sum_option]
    classical
    refine Eq.symm ?_
    trans (∑ p : Reqs s, if q = req x i v p then (1 : ℤ) else 0)
    · rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h : q = req x i v p <;> simp [h]
    · simp only [Fintype.sum_prod_type, req, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by by_cases h : q = request (tag (header x i a) b) (v a b) c <;> simp [h]
theorem reqs_card_le (s : Scale) : Fintype.card (Reqs s) ≤ 2 ^ span s := by
  have hp : Fintype.card s.pid = s.N := by simp [Scale.pid, Scale.N]
  rw [Fintype.card_prod, Fintype.card_prod, hp, seat_card, Fintype.card_fin]
  have h2 : (s.B (peak - gap / 10) + 1) * requests s ≤ 2 ^ s.B 1 := by
    have ha : s.B (peak - gap / 10) + 1 ≤ s.B (10^1001) :=
      s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000)
        ((Nat.add_le_add ((Nat.sub_le peak _).trans peak_eq.le) le_rfl).trans
          (le_trans (by have := ten_pow_pos 1000; omega)
            (add_ten_pow_le (a := 1000) (b := 1000) (c := 1001) (by decide) (by decide))))
    have hb : requests s ≤ s.B (10^710) := requests_le s
    refine ((Nat.mul_le_mul ha hb).trans (s.B_mul_B_le_ten (a := 1001) (b := 710) (c := 1002) (by decide) (by decide))).trans ?_
    rw [s.B_eq]
    exact Nat.pow_le_pow_right (by decide) (by
      have h1 : 10^1002 ≤ s.T := s.lit_le_T (ten_pow_le_horizon (by decide))
      calc
        10^1002 * s.T ≤ s.T * s.T := Nat.mul_le_mul_right _ h1
        _ = s.T ^ 2 := (pow_two s.T).symm
        _ ≤ s.B 1 := (s.T_pow_lt_B1 ((by decide : 2 ≤ 10^1).trans (ten_pow_le_horizon (by decide)))).le)
  calc
    s.N * ((s.B (peak - gap / 10) + 1) * requests s)
        ≤ 2 ^ s.L * 2 ^ s.B 1 := Nat.mul_le_mul_left _ h2
    _ = 2 ^ (s.B 1000000 + s.B 1) := (pow_add ..).symm
    _ ≤ 2 ^ span s := Nat.pow_le_pow_right (by decide)
        ((s.B_add_le (i := 1000000) (j := 1) (k := 1000001) (by omega) (by omega)).trans (s.B_mono (by
          exact (by omega : 1000001 ≤ 10^7).trans (ten_pow_le (a := 7) (b := 610) (by decide)))))
theorem permitted_iff :
    Permitted x i v ↔ ∀ q, balance x i v (.inr (.inr q)) ≤ 0 := by
  constructor
  · intro h q
    rw [balance_pid]
    split
    · have := (hits x i v q).card_le_univ.trans (reqs_card_le s)
      omega
    · rename_i hx
      have : hits x i v q = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        rintro ⟨p, a, j⟩ he
        apply hx
        rw [(Finset.mem_filter.mp he).2]
        exact h p a j
      simp [this]
  · intro h p a j
    change x (req x i v (p, a, j)) = true
    specialize h (req x i v (p, a, j))
    by_contra hx
    rw [balance_pid, if_neg hx] at h
    have : 0 < (hits x i v (req x i v (p, a, j))).card :=
      Finset.card_pos.mpr ⟨(p, a, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    omega
theorem admissible_iff :
    Admissible x i v ↔ Monotone (queue v) ∧ Fits (cargo x i v) := by
  change _ ↔ _ ∧ ∀ d, balance x i v d ≤ limit d
  constructor
  · intro h
    refine ⟨h.sorted, ?_⟩
    rintro (b|j|q)
    · rw [balance_box]; exact h.box _
    · rw [balance_special]; exact h.special _
    · exact (permitted_iff ..).mp h.permitted q
  · rintro ⟨hs, hf⟩
    refine ⟨(permitted_iff ..).mpr fun q => hf _, hs, fun b => ?_, fun j => ?_⟩
    · rw [← balance_box x i]; exact hf _
    · rw [← balance_special x i]; exact hf _
end
variable {σ : Type} {w k : ℕ} {S : Signals σ}
theorem easy_payload_iff {u : σ → Payload s} :
    (payloadCodec s).Easy w S k u ↔
      (labelCodec s).Easy w S k (fun a => (u a).label) ∧
      (signed 0).Easy w S k (fun a => (u a).wt) ∧
      (∀ j, (amtCodec s).Easy w S k (fun a => (u a).special j)) ∧
      (notesCodec s).Easy w S k (fun a => (u a).notes) := by
  rw [payloadCodec, easy_equiv_iff, easy_prod_iff, easy_prod_iff, easy_prod_iff,
    easy_pi_iff]
  rfl
theorem easy_packet_iff {u : σ → Packet s} :
    (packetCodec s).Easy w S k u ↔
      (payloadCodec s).Easy w S k (fun a => (u a).body) ∧
      (scriptCodec s).Easy w S k (fun a => (u a).script) :=
  easy_equiv_iff.trans easy_prod_iff
theorem easy_post {t : σ → Option s.Header} {u : σ → Packet s}
    (ht : s.headerCodec.option.Easy w S k t)
    (hu : (packetCodec s).Easy w S k u) (j) :
    (letterCodec s).Easy w S k (fun a => post (t a) (u a) j) := by
  obtain ⟨hb, hs⟩ := easy_packet_iff.mp hu
  obtain ⟨_, _, hm, hn⟩ := easy_payload_iff.mp hb
  rw [easy_letter_iff]
  rcases j with (j|j|j)
  · exact ⟨(hn.apply j).fst.inl, (hn.apply j).snd⟩
  · exact ⟨.const _, hm j⟩
  · exact ⟨(JointPairs.easy_request (width_le s) (ht.prod hb) hs j).inr.inr, .const _⟩
variable {h : σ → s.Header} {u : σ → Plan s}
theorem easy_raw (hh : s.headerCodec.Easy w S k h)
    (hu : (planCodec s).Easy w S k u) (j) :
    (letterCodec s).Easy w S (k+1) (fun a => raw (h a) (u a) j) := by
  rcases j with (_ | ⟨a, j⟩)
  · exact easy_letter_iff.mpr
      ⟨(hh.fst.mono (Nat.le_succ _)).inr.inr, Easy.ite (hh.snd.fst ()).test
        (.const (k := 0) credit) (.const (k := 0) zeroAmt)⟩
  · have ht : s.headerCodec.option.Easy w S k (fun x => tag (h x) a) := by
      cases a
      · exact hh.some
      · exact .const _
    exact (easy_post ht (hu.apply a) j).mono (Nat.le_succ _)
theorem easy_letters (hh : s.headerCodec.Easy w S k h)
    (hu : (planCodec s).Easy w S k u) :
    (blockCodec _ (letterCodec s)).Easy w S (k+1) (fun a => letters (h a) (u a)) := by
  refine easy_pi_iff.mpr fun i => ?_
  by_cases hi : i ∈ Set.range (allot s)
  · obtain ⟨j, rfl⟩ := hi
    simp only [letters, (allot s).injective.extend_apply]
    exact easy_raw hh hu j
  · simp only [letters, Function.extend_apply' _ _ i hi]
    exact .const _
theorem easy_ordinary (hu : (planCodec s).Easy w S k u) :
    (blockCodec _ (packetCodec s)).Easy w S k (fun a => ordinary (u a)) :=
  easy_pi_iff.mpr (fun j => hu.apply (some j))
theorem digits_weight (hu : (planCodec s).Easy w S 0 u) :
    Digits w S (s.B (10^1020)) (fun a => weight (u a)) := by
  have hw (j) := (easy_payload_iff.mp (easy_packet_iff.mp (hu.apply j)).1).2.1.signed_val
  exact (Digits.prod_sign Finset.univ (fun j _ => hw j)
    (fun j _ a => ((u a) j).body.wt.property)).mono (by
      rw [Finset.card_univ, seat_card]
      have h1 : s.B (peak - gap / 10) + 1 ≤ s.B (10^1001) :=
        s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000)
          ((Nat.add_le_add ((Nat.sub_le _ _).trans peak_eq.le) le_rfl).trans
            (le_trans (by have := ten_pow_pos 1000; omega) (add_ten_pow_le (a := 1000) (b := 1000) (c := 1001) (by decide) (by decide))))
      have hpos := s.B_pos (10^1001)
      calc
        (s.B (peak - gap / 10) + 1) * (2 * (0 + 6)) ≤ 12 * s.B (10^1001) := by
          rw [mul_comm]; exact Nat.mul_le_mul_left 12 h1
        _ ≤ s.B (10^1020) := s.mul_B_le_ten ((by decide : 12 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide))
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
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

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostSimulate ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
variable {flavor : Flavor} [Working flavor]
open Codec
variable {s : Scale}
public structure Sim (A : Soup s) where
  small : A.SmallB
  data : A.FastData (arityGate s) (arity s)
namespace Sim
variable {A : Soup s} (S : Sim A)
public def box (c : A.Coord) : Box s :=
  (A.threshold c,
   S.data.coord.patch (S.data.coord.intoFin
    (S.data.coord_fast.len_le.trans (s.B_mono (ten_pow_le (by decide))))) c)
theorem box_injective : Function.Injective S.box :=
  fun _ _ h => patch_injective _ (congrArg Prod.snd h)
section
variable {σ : Type} {D : Signals σ} {q : σ → A.Coord → ℤ}
  (r : S.data.coord.Emissions (arityGate s) D (arity s) q (Fin (arity s)))
public def notes (a : σ) : Notes s :=
  fun j => (S.box (r.dst j a), ⟨r.amount j a, (r.small j a).trans
    (Nat.pow_le_pow_right (by decide) (s.B_mono (ten_pow_le (by omega : 600 ≤ 610))))⟩)
theorem notes_box (a : σ) (c : A.Coord) :
    notesAmt (S.notes r a) (S.box c) = q a c := by
  rw [r.apply]
  refine Finset.sum_congr rfl fun _ _ => ?_
  exact @if_congr _ _ _ (Classical.propDecidable _) (Classical.propDecidable _) _ _ _ _
    S.box_injective.eq_iff rfl rfl
theorem notes_outside (a : σ) {b} (hb : b ∉ Set.range S.box) :
    notesAmt (S.notes r a) b = 0 :=
  Finset.sum_eq_zero fun _ _ => if_neg (fun h => hb ⟨_, h.symm⟩)
theorem easy_notes :
    (notesCodec s).Easy (arityGate s) D (s.B (10^610)) (S.notes r) := by
  refine easy_pi_iff.mpr fun j => easy_prod_iff.mpr ⟨?_, easy_signed_iff.mpr ?_⟩
  · refine easy_prod_iff.mpr ⟨easy_bool_iff.mpr ?_, ?_⟩
    · exact (S.data.threshold_easy.comp (r.dst_easy j)).mono (by
        have hc := S.data.coord_fast.len_le
        refine (Nat.add_le_add (Nat.mul_le_mul hc le_rfl) le_rfl).trans ?_
        exact (Nat.add_le_add (s.B_mul_B_le_ten (a := 600) (b := 600) (c := 601) (by decide) (by decide)) le_rfl).trans
          ((Nat.add_le_add_right (s.B_mono (ten_pow_le (a := 601) (b := 602) (by decide))) _).trans
            (s.B_add_B_le_ten (a := 602) (b := 600) (c := 610) (by decide) (by decide))))
    · exact ((r.dst_easy j).patch _).mono (s.B_mono (ten_pow_le (by decide)))
  · exact (r.amount_easy j).mono (s.B_mono (ten_pow_le (by decide)))
end
public def rowEm := Classical.choice S.data.charge_emits.pad
public def extEm := Classical.choice S.data.ext_emits.pad
public def unit : Weight := ⟨1, le_rfl⟩
public def blank (s : Scale) : Payload s where
  label _ := false
  wt := unit
  special _ := zeroAmt
  notes _ := ((false, fun _ => false), zeroAmt)
theorem blank_notes (b : Box s) : notesAmt (blank s).notes b = 0 := by
  simp [notesAmt, blank, zeroAmt]
public def opposite (u : Amt s) : Amt s :=
  ⟨-u.val, by rw [Int.natAbs_neg]; exact u.property⟩
public def three (u v : Amt s) (j : Fin 3) : Amt s :=
  if j = 0 then u else if j = 1 then v else opposite v
public def exponent (r : A.Row) : Amt s :=
  ⟨A.exp r, (S.data.exp_small r).trans (Nat.pow_le_pow_right (by decide) (s.B_mono (ten_pow_le (by decide))))⟩
public def row (r : A.Row) : Payload s where
  label := S.data.row.patch (S.data.row.intoFin
    (S.data.row_fast.len_le.trans (s.B_mono (ten_pow_le (by decide))))) r
  wt := ⟨A.weight r, by have := abs_le.mp (A.weight_bound r); omega⟩
  special := three oneAmt (S.exponent r)
  notes := S.notes S.rowEm r
public def padded (a : Option A.Row) : Payload s :=
  a.elim (blank s) S.row
theorem row_ne (r) : S.row r ≠ blank s := by
  intro h
  have e : (1 : ℤ) = 0 := congrArg (fun a => (a.special 0).val) h
  exact one_ne_zero e
theorem padded_injective : Function.Injective S.padded := by
  rintro (_|r) (_|r') h
  · rfl
  · exact (S.row_ne _ h.symm).elim
  · exact (S.row_ne _ h).elim
  · have e : (S.row r).label = (S.row r').label := congrArg Payload.label h
    exact congrArg some (patch_injective _ e)
public def base (s : Scale) : s.pid := fun _ => false
public def cap : Amt s := ⟨-(A.cap : ℤ), by
  rw [Int.natAbs_neg, Int.natAbs_natCast]
  refine S.small.trans ?_
  rw [Scale.N, span]
  have h1 : s.B (peak - gap / 10) ≤ 2 ^ s.B 1 := by
    rw [s.B_eq]
    exact Nat.pow_le_pow_right (by decide) (by
      have hsub : peak - gap / 10 ≤ s.T := s.lit_le_T ((Nat.sub_le _ _).trans peak_le_horizon)
      exact (Nat.mul_le_mul_right s.T hsub).trans
        ((pow_two s.T).symm.le.trans (s.T_pow_lt_B1 ((by decide : 2 ≤ 10^1).trans (ten_pow_le_horizon (a := 1) (by decide)))).le))
  have hsum : s.B 1000000 + s.B 1 ≤ s.B 1000001 :=
    s.B_add_le (i := 1000000) (j := 1) (k := 1000001) (by omega) (by omega)
  have h610 : s.B 1000001 ≤ s.B (10^610) :=
    s.B_mono ((by omega : 1000001 ≤ 10^7).trans (ten_pow_le (a := 7) (b := 610) (by decide)))
  have hL_eq : s.L = s.B 1000000 := rfl
  rw [hL_eq]
  exact (Nat.mul_le_mul_left (2 ^ s.B 1000000) h1).trans
    ((Nat.pow_add 2 (s.B 1000000) (s.B 1)).symm.le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_trans hsum h610)))⟩
public def pin (i : s.Pin) : Amt s := ⟨i.val, by
  rw [Int.natAbs_natCast]
  refine i.isLt.le.trans ?_
  rw [Scale.D_eq_two_pow]
  have h1 : 2 * s.L + 1 ≤ s.B 1000001 := by
    calc
      2 * s.B 1000000 + 1 ≤ 3 * s.B 1000000 := by have := s.B_pos 1000000; omega
      _ ≤ s.B 1 * s.B 1000000 := Nat.mul_le_mul_right _
        (s.lit_le_B ((by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) le_rfl)
      _ = s.B 1000001 := (s.B_add 1 1000000).symm
  have hp : 1 ≤ 2 ^ (2 * s.L) := Nat.pow_pos (by decide)
  calc
    2 ^ (2 * s.L) + 1 ≤ 2 ^ (2 * s.L + 1) := by rw [pow_succ']; omega
    _ ≤ 2 ^ s.B 1000001 := Nat.pow_le_pow_right (by decide) h1
    _ ≤ 2 ^ span s := Nat.pow_le_pow_right (by decide)
      (s.B_mono ((by omega : 1000001 ≤ 10^7).trans (ten_pow_le (by decide))))⟩
public def exterior (h : s.Header) : Payload s where
  label _ := false
  wt := unit
  special j := if h.1 = base s then three S.cap (pin h.2.2) j else zeroAmt
  notes := S.notes S.extEm (h.1, h.2.1)
public def Legal : Data s → Prop
  | (none, b) => b ∈ Set.range S.padded
  | (some h, b) => S.exterior h = b
private theorem easy_three {σ : Type} {D : Signals σ} (u : Amt s) {v : σ → Amt s}
    (hv : Digits (arityGate s) D (arity s) (fun a => (v a).val)) (j) :
    (amtCodec s).Easy (arityGate s) D (s.B (10^620)) (fun a => three u (v a) j) := by
  unfold three
  split
  · exact .const _
  split
  · exact easy_signed_iff.mpr (hv.mono (s.B_mono (ten_pow_le (by decide))))
  · exact easy_signed_iff.mpr ((hv.neg (span s) (fun a => (v a).property)).mono (by
      have hspan : span s = s.B (10^610) := rfl
      have harity : arity s = s.B (10^600) := rfl
      rw [hspan, harity]
      have h1 : s.B (10^610) + 2 ≤ s.B (10^611) := by
        have hp : 1 ≤ s.B (10^610) := s.B_pos (10^610)
        calc
          _ ≤ 3 * s.B (10^610) := by omega
          _ ≤ s.B (10^611) := s.mul_B_le_ten (m := 3) (a := 610) (c := 611)
            ((by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (a := 1) (by decide))) (by decide)
      have h2 : s.B (10^600) + 3 ≤ s.B (10^611) := by
        have hm := s.B_mono (ten_pow_le (a := 600) (b := 610) (by decide))
        have hp : 1 ≤ s.B (10^610) := s.B_pos (10^610)
        calc
          _ ≤ 4 * s.B (10^610) := by omega
          _ ≤ s.B (10^611) := s.mul_B_le_ten (m := 4) (a := 610) (c := 611)
            ((by decide : 4 ≤ 10^1).trans (ten_pow_le_horizon (a := 1) (by decide))) (by decide)
      exact (Nat.mul_le_mul h1 h2).trans
        (s.B_mul_B_le_ten (a := 611) (b := 611) (c := 620) (by decide) (by decide))))
theorem easy_row : (payloadCodec s).Easy (arityGate s) S.data.row.src (s.B (10^620)) S.row :=
  easy_payload_iff.mpr ⟨(Easy.id S.data.row).patch _,
    easy_signed_iff.mpr (S.data.weight_easy.mono (s.B_mono (ten_pow_le (by decide)))),
    easy_three oneAmt (v := S.exponent) S.data.exp_easy,
    (S.easy_notes S.rowEm).mono (s.B_mono (ten_pow_le (by decide)))⟩
theorem easy_exterior :
    (payloadCodec s).Easy (arityGate s) s.headerCodec.src (s.B (10^630)) S.exterior := by
  have hh := Easy.id s.headerCodec (w := arityGate s) (k := 0)
  refine easy_payload_iff.mpr ⟨.const _, .const _, fun j => ?_, ?_⟩
  · have hv := easy_three S.cap (v := fun h : s.Header => pin h.2.2)
      (hh.snd.snd.fin_val.cast.mono (Nat.zero_le _)) j
    exact (Easy.ite (hh.fst.eq_const (base s)) hv (.const (k := 0) zeroAmt)).mono (by
      have hpid : s.pidCodec.len ≤ s.B (10^7) := s.pid_len.le.trans (s.L_le_B_ten (by decide))
      have h1 : s.B (10^7) ≤ s.B (10^620) := s.B_mono (ten_pow_le (by decide))
      have hp := s.B_pos (10^620)
      calc
        _ ≤ 10 * s.B (10^620) := by omega
        _ ≤ s.B (10^630) := s.mul_B_le_ten ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
  · exact ((S.easy_notes S.extEm).comp (c := Soup.inputCodec s)
      (hh.fst.prod hh.snd.fst)).mono (by
        rw [Nat.mul_zero, Nat.zero_add]
        exact s.B_mono (ten_pow_le (a := 610) (b := 630) (by decide)))
theorem test_legal : Test (arityGate s) (dataCodec s).src (testBudget s) S.Legal := by
  let f (r : A.Row) : Data s := (none, S.row r)
  let g (h : s.Header) : Data s := (some h, S.exterior h)
  have he (a : Data s) :
      (a = (none, blank s) ∨ a ∈ Set.range f ∨ a ∈ Set.range g) ↔ S.Legal a := by
    constructor
    · rintro (rfl|⟨r, rfl⟩|⟨h, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some r, rfl⟩
      · rfl
    · rcases a with ⟨_|h, b⟩
      · rintro ⟨_|r, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨r, rfl⟩)
      · intro e
        exact Or.inr (Or.inr ⟨h, Prod.ext rfl e⟩)
  have hb := (Easy.id (dataCodec s) (w := arityGate s) (k := 0)).eq_const (none, blank s)
  have hf : S.data.row.Easy (arityGate s) ((dataCodec s).ofFn f) 0 id :=
    Easy.of_patch (easy_payload_iff.mp (Easy.from_input (dataCodec s) f).snd).1
  have hg : s.headerCodec.Easy (arityGate s) ((dataCodec s).ofFn g) 0 id :=
    Easy.of_some (Easy.from_input (dataCodec s) g).fst
  have hu := S.data.row_fast.test_image (f := f) (d := dataCodec s)
    (easy_prod_iff.mpr ⟨.const _, S.easy_row⟩) hf
  have hv := s.fast_headerCodec.test_image (f := g) (d := dataCodec s)
    (easy_prod_iff.mpr ⟨(Easy.id _).some, S.easy_exterior⟩) hg
  exact ((hb.or (hu.or hv)).congr he).mono (by
    simp only [Nat.mul_zero]
    have hd : (dataCodec s).len ≤ s.B (10^620) := (fast_data s 0).len_le
    have h600 : s.B (10^600) ≤ s.B (10^630) := s.B_mono (ten_pow_le (a := 600) (b := 630) (by decide))
    have h620 : s.B (10^620) ≤ s.B (10^630) := s.B_mono (ten_pow_le (a := 620) (b := 630) (by decide))
    have h9 : s.B (10^9) ≤ s.B (10^630) := s.B_mono (ten_pow_le (a := 9) (b := 630) (by decide))
    have hp := s.B_pos (10^630)
    have hmul : s.B (10^630) * s.B (10^630) ≤ s.B (10^631) :=
      s.B_mul_B_le_ten (a := 630) (b := 630) (c := 631) (by decide) (by decide)
    have hsq : s.B (10^630) ≤ s.B (10^631) := s.B_mono (ten_pow_le (a := 630) (b := 631) (by decide))
    have hp1 := s.B_pos (10^631)
    nlinarith [s.mul_B_le_ten (m := 100) (a := 631) (c := 700)
      ((by omega : 100 ≤ 10^2).trans (ten_pow_le_horizon (a := 2) (by decide))) (by decide)])
public structure Session where
  input : s.Input
  scripts : Data s → Script s
  ok (t : Option s.Header) (u : Packet s) :
    Allowed input t u ↔ S.Legal (t, u.body) ∧ scripts (t, u.body) = u.script
theorem exists_session : Nonempty S.Session := by
  have h : 4 ≤ arityGate s :=
    ((by decide : 4 ≤ 10^1).trans (ten_pow_le_horizon (a := 1) (by decide))) |> fun h =>
      s.lit_le_B h (by omega : 1 ≤ 30000)
  obtain ⟨x, y, hy⟩ := JointPairs.realize (width_le s) (max_le h le_rfl)
    (s.B_pos _) S.test_legal
  exact ⟨⟨x, y, fun t u => hy (t, u.body) u.script⟩⟩
namespace Session
variable {S} (J : S.Session)
public def ord (a : Option A.Row) : Packet s :=
  ⟨S.padded a, J.scripts (none, S.padded a)⟩
public def ext (h : s.Header) : Packet s :=
  ⟨S.exterior h, J.scripts (some h, S.exterior h)⟩
theorem allowed_none (u) :
    Allowed J.input none u ↔ ∃ a, J.ord a = u := by
  rw [J.ok]
  constructor
  · rcases u with ⟨b, y⟩
    dsimp only
    rintro ⟨⟨a, e⟩, rfl⟩
    change S.padded a = b at e
    subst b
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨⟨a, rfl⟩, rfl⟩
theorem allowed_some (h u) :
    Allowed J.input (some h) u ↔ J.ext h = u := by
  rw [J.ok]
  constructor
  · rcases u with ⟨b, y⟩
    dsimp only [Legal]
    rintro ⟨rfl, rfl⟩
    rfl
  · rintro rfl; exact ⟨rfl, rfl⟩
theorem ord_injective : Function.Injective J.ord :=
  fun _ _ e => S.padded_injective (congrArg Packet.body e)
public abbrev Tape (A : Soup s) := Block (s.L + qh s) (Option A.Row)
public def plans (i : s.Pin) (a : Tape A) : Plans s :=
  fun p => fun
    | none => J.ext (header J.input i p)
    | some j => J.ord (a (slot s _ (p, j)))
variable (i : s.Pin)
theorem permitted_plans (a) : Permitted J.input i (J.plans i a) := by
  rintro p (_|j)
  · exact (J.allowed_some ..).mpr rfl
  · exact (J.allowed_none ..).mpr ⟨_, rfl⟩
theorem plans_surj {v} (h : Permitted J.input i v) :
    ∃ a, J.plans i a = v := by
  choose u hu using fun p j => (J.allowed_none ..).mp (h p (some j))
  refine ⟨flatten s _ u, funext fun p => funext ?_⟩
  rintro (_|j)
  · exact (J.allowed_some ..).mp (h p none)
  · rw [plans, flatten_slot]
    exact hu p j
open Recut
theorem queue_plans (a) : queue (J.plans i a) = J.ord ∘ a := by
  funext k
  obtain ⟨⟨p, j⟩, rfl⟩ := (slot s _).surjective k
  rw [queue, flatten_slot]
  rfl
theorem plans_injective : Function.Injective (J.plans i) := by
  intro a b e
  have he := congrArg queue e
  rw [queue_plans, queue_plans] at he
  exact funext fun k => J.ord_injective (congrFun he k)
variable (a : Tape A)
theorem prod_plans {M : Type} [CommMonoid M] (f : Payload s → M) (h : f (blank s) = 1) :
    (∏ p, ∏ k, f (J.plans i a p k).body) =
      ((contents a).map (f ∘ S.row)).prod *
        ∏ p, f (S.exterior (header J.input i p)) := by
  simp only [Fintype.prod_option, Finset.prod_mul_distrib]
  rw [mul_comm, prod_contents, ← (slot s (qh s)).prod_comp (fun k => Option.elim (a k) 1 (f ∘ S.row)),
    Fintype.prod_prod_type]
  refine congrArg₂ _ ?_ rfl
  refine Finset.prod_congr rfl fun p _ => Finset.prod_congr rfl fun j _ => ?_
  change f (S.padded (a (slot s _ (p, j)))) = _
  cases a _
  · exact h
  · rfl
theorem sum_plans (f : Payload s → ℤ) (h : f (blank s) = 0) :
    (∑ p, ∑ k, f (J.plans i a p k).body) =
      ((contents a).map (f ∘ S.row)).sum +
        ∑ p, f (S.exterior (header J.input i p)) :=
  J.prod_plans (M := Multiplicative ℤ) i a f h
theorem weights_plans :
    weights (J.plans i a) = A.weights (contents a) := by
  have he := J.prod_plans i a (fun y => y.wt.val) rfl
  change weights _ = A.weights _ * ∏ _ : s.pid, (1 : ℤ) at he
  rwa [Finset.prod_const_one, mul_one] at he
theorem box_plans (c : A.Coord) :
    (∑ p, ∑ k, notesAmt (J.plans i a p k).body.notes (S.box c)) =
      A.charges (contents a) c + ∑ p, A.extCharge p (J.input p) c := by
  refine (J.sum_plans i a (fun y => notesAmt y.notes (S.box c)) (blank_notes _)).trans ?_
  congr 1
  · rw [Soup.charges]
    generalize contents a = m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons r m ih =>
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
        ih, Pi.add_apply]
      exact congrArg (· + _) (S.notes_box S.rowEm r c)
  · exact Finset.sum_congr rfl fun p _ => S.notes_box S.extEm _ c
theorem box_outside {b} (hb : b ∉ Set.range S.box) :
    (∑ p, ∑ k, notesAmt (J.plans i a p k).body.notes b) = 0 := by
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun k _ => ?_
  cases k with
  | none => exact S.notes_outside S.extEm _ hb
  | some j =>
    change notesAmt (S.padded (a (slot s _ (p, j)))).notes b = 0
    cases a _
    · exact blank_notes b
    · exact S.notes_outside S.rowEm _ hb
public def tally (j : Fin 3) : ℤ := ∑ p, ∑ k, ((J.plans i a p k).body.special j).val
theorem tally_eq (j : Fin 3) :
    J.tally i a j =
      ((contents a).map (fun r => (three oneAmt (S.exponent r) j).val)).sum +
        (three S.cap (pin i) j).val := by
  refine (J.sum_plans i a (fun y => (y.special j).val) rfl).trans (congrArg₂ (· + ·) rfl ?_)
  rw [Finset.sum_eq_single_of_mem (base s) (Finset.mem_univ _)]
  · simp [exterior, header]
  · intro p _ h
    simp [exterior, header, h, zeroAmt]
theorem tally_spec :
    (∀ j, J.tally i a j ≤ 0) ↔
      (contents a).card ≤ A.cap ∧ A.exponent (contents a) = -(i.val : ℤ) := by
  have h0 : J.tally i a 0 = (contents a).card + -(A.cap : ℤ) := by
    rw [tally_eq]
    change ((contents a).map (fun _ => (1 : ℤ))).sum + -(A.cap : ℤ) = _
    simp
  have h1 : J.tally i a 1 = A.exponent (contents a) + i.val := J.tally_eq i a 1
  have h2 : J.tally i a 2 = -A.exponent (contents a) + -(i.val : ℤ) :=
    (J.tally_eq i a 2).trans (congrArg₂ (· + ·) (Multiset.sum_map_neg (f := A.exp)) rfl)
  constructor
  · intro h
    have := h 0
    have := h 1
    have := h 2
    omega
  · intro h j
    rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl|rfl|rfl <;> omega
public def Pinned (m : Multiset A.Row) : Prop :=
  A.Valid J.input m ∧ A.exponent m = -(i.val : ℤ)
theorem admissible_plans :
    Admissible J.input i (J.plans i a) ↔
      Monotone (J.ord ∘ a) ∧ J.Pinned i (contents a) := by
  rw [← J.queue_plans i]
  constructor
  · intro h
    obtain ⟨hc, he⟩ := (J.tally_spec i a).mp h.special
    refine ⟨h.sorted, ⟨hc, by omega, by omega, fun c => ?_⟩, he⟩
    rw [← J.box_plans i]
    exact h.box _
  · rintro ⟨hs, h, he⟩
    refine ⟨J.permitted_plans i a, hs, fun b => ?_, (J.tally_spec i a).mpr ⟨h.size, he⟩⟩
    by_cases hb : b ∈ Set.range S.box
    · obtain ⟨c, rfl⟩ := hb
      rw [box_plans]
      exact h.charges _
    · rw [box_outside _ _ _ hb]
      exact Int.natCast_nonneg _
public abbrev Good := {a : Tape A // Monotone (J.ord ∘ a) ∧ J.Pinned i (contents a)}
theorem score_eq :
    score J.input i = ∑ᶠ a : J.Good i, A.weights (contents a.val) := by
  unfold score
  refine transport (fun a => ⟨J.plans i a.val, (J.admissible_plans ..).mpr a.property⟩)
    (fun _ _ e => Subtype.ext (J.plans_injective i (congrArg Subtype.val e)))
    (fun a => J.weights_plans i a.val) ?_
  rintro ⟨v, hv⟩ -
  obtain ⟨a, rfl⟩ := J.plans_surj i hv.permitted
  exact ⟨⟨a, (J.admissible_plans ..).mp hv⟩, rfl⟩
theorem score_pinCounts : score J.input i = A.pinCounts J.input i.val := by
  let : LinearOrder (Option A.Row) := LinearOrder.lift' J.ord J.ord_injective
  rw [score_eq, Soup.pinCounts]
  symm
  refine transport (fun a => ⟨contents a.val, a.property.2.1⟩) ?_ ?_ ?_
  · intro a b e
    apply Subtype.ext
    exact contents_inj (v := a.val) (w := b.val) a.property.1 b.property.1
      (congrArg Subtype.val e)
  · intro a
    exact if_pos a.property.2.2
  · rintro ⟨m, hm⟩ hn
    have he : A.exponent m = -(i.val : ℤ) := of_not_not (fun h => hn (if_neg h))
    have h : m.card ≤ Fintype.card (Pos (s.L + qh s)) := by
      rw [Fintype.card_fin, pow_add, pow_qh]
      exact hm.size.trans S.small
    obtain ⟨a, ha, rfl⟩ := exists_contents_eq m h
    exact ⟨⟨a, ha, hm, he⟩, rfl⟩
theorem diagonal :
    (verifier s).val J.input = 1 + A.val J.input := by
  apply val_eq_one_add
  intro j
  rw [verifier_count, J.score_pinCounts]
end Session
end Sim
theorem stepFlavor : HostDiagonal := by
  intro s
  refine ⟨verifier s, verifier_fast s, ?_⟩
  rintro A h ⟨d⟩
  obtain ⟨J⟩ := Sim.exists_session (A := A) ⟨h, d⟩
  exact ⟨J.input, J.diagonal⟩
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
theorem assemblyStep :
    HostDiagonal := stepFlavor
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBProfile ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
variable {flavor : Flavor} [Working flavor]
open Classical
namespace Sparse
variable {C : Type} {n b : ℕ}
public def summary (f : Fin n → C × Signed b) : C → ℤ :=
  ∑ i, postAt (f i).1 (f i).2.val
variable [LinearOrder C]
public def Sorted (f : Fin n → C × Signed b) : Prop :=
  (∀ i, (f i).2.val ≠ 0) ∧ StrictMono (fun i => (f i).1)
namespace Sorted
variable {f : Fin n → C × Signed b}
theorem read (hf : Sorted f) (i : Fin n) :
    summary f (f i).1 = (f i).2.val := by
  have h := hf.2.injective
  simp only [summary, Finset.sum_apply, postAt_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [if_pos rfl]
  · exact fun j _ hji => if_neg fun e => hji (h e.symm)
private def index (hf : Sorted f) (q : C → ℤ) (hq : summary f = q) :
    Fin n ≃o {a // q a ≠ 0} := by
  let g (i : Fin n) : {a // q a ≠ 0} :=
    ⟨(f i).1, by rw [← hq, hf.read]; exact hf.1 i⟩
  have hg : StrictMono g := fun _ _ h => hf.2 h
  exact hg.orderIsoOfSurjective _ (by
    intro a; by_contra hn
    apply a.property
    rw [← congrFun hq a.val]
    simp only [summary, Finset.sum_apply, postAt_apply]
    exact Finset.sum_eq_zero fun i _ => if_neg fun e => hn ⟨i, Subtype.ext e.symm⟩)
theorem load_eq (hf : Sorted f) : load (summary f) = n :=
  (Nat.card_congr (hf.index _ rfl).symm.toEquiv).trans (Nat.card_fin _)
theorem unique {g : Fin n → C × Signed b} (hf : Sorted f) (hg : Sorted g)
    (he : summary f = summary g) : f = g := by
  have : hf.index _ he = hg.index _ rfl := Subsingleton.elim _ _
  funext i
  have e : (f i).1 = (g i).1 := congrArg (fun e => (e i).val) this
  refine Prod.ext e (Subtype.ext ?_)
  rw [← hf.read, ← hg.read, he, e]
end Sorted
theorem exists_sorted [Finite C] (q : C → ℤ) (hn : load q = n)
    (hq : ∀ a, (q a).natAbs ≤ 2^b) :
    ∃ f : Fin n → C × Signed b, Sorted f ∧ summary f = q := by
  let := Fintype.ofFinite C
  let e : Fin n ≃o {a // q a ≠ 0} :=
    Fintype.orderIsoFinOfCardEq _ (Nat.card_eq_fintype_card.symm.trans hn)
  let f (i : Fin n) := ((e i).val, (⟨q (e i), hq _⟩ : Signed b))
  have hf : Sorted f := ⟨fun i => (e i).property, fun _ _ h => e.strictMono h⟩
  refine ⟨f, hf, ?_⟩
  funext a
  by_cases ha : q a ≠ 0
  · obtain ⟨i, hi⟩ := e.surjective ⟨a, ha⟩
    have : (e i).val = a := congrArg Subtype.val hi
    rw [← this]
    exact hf.read i
  · rw [not_ne_iff.mp ha]
    simp only [summary, Finset.sum_apply, postAt_apply]
    exact Finset.sum_eq_zero fun i _ => if_neg fun (he : a = (e i).val) =>
      ha (he.symm ▸ (e i).property)
end Sparse
variable (s : Scale)
public abbrev width := s.B 1000
public abbrev fuel := s.B (10^200)
public structure Starter extends Soup s where
  small : toSoup.SmallA
  data : toSoup.FastData (width s) (fuel s)
public abbrev block := s.B (10^950)
public abbrev packetLimit := s.B (10^960)
public abbrev amountFuel := s.B (10^220)
public def quota := 3 * (s.N * s.B (peak-gap))
public abbrev Index := Fin (packetLimit s)
public abbrev Slots {s : Scale} (n : Index s) := Fin (n.val+1)
public abbrev Extra := Option Bool
public def extra (c e ne : ℤ) : Extra → ℤ
  | none => c
  | some true => e
  | some false => ne
public def once {C : Type} (v : C → ℤ) (p : s.pid) : C → ℤ :=
  if p = (fun _ => false) then v else 0
theorem sum_once {C : Type} (v : C → ℤ) (c : C) :
    ∑ p, once s v p c = v c := by
  rw [Finset.sum_eq_single_of_mem (fun _ => false) (Finset.mem_univ _)]
  · simp [once]
  · intro p _ hp
    simp [once, hp]
namespace Starter
variable {s} (A : Starter s)
public abbrev Public := A.Coord ⊕ Extra
public def publicRow (r : A.Row) : A.Public → ℤ :=
  Sum.elim (A.charge r) (extra 1 (A.exp r) (- A.exp r))
public def offsets : Extra → ℤ :=
  extra (- A.cap) 0 (- s.D)
public def publicExt (p : s.pid) (b : Bool) : A.Public → ℤ :=
  Sum.elim (A.extCharge p b) (once s A.offsets p)
public def publicThreshold : A.Public → Bool :=
  Sum.elim A.threshold (fun _ => false)
public def hot : A.Public := .inr (some true)
public def Admits (x : s.Input) (q : A.Public → ℤ) : Prop :=
  ∀ a, q a + ∑ p, A.publicExt p (x p) a ≤ (A.publicThreshold a).toNat
public abbrev publicSum := Jobs.total A.publicRow
theorem publicSum_eq (m : Multiset A.Row) :
    A.publicSum m =
    Sum.elim (A.charges m) (extra m.card (A.exponent m) (- A.exponent m)) := by
  induction m using Multiset.induction_on with
  | empty =>
    rw [map_zero]
    funext a
    rcases a with (_ | (_ | (_ | _))) <;> simp [Soup.charges, extra, Soup.exponent]
  | cons r m ih =>
    have : A.publicSum (r ::ₘ m) = A.publicRow r + A.publicSum m := by
      change (Multiset.map A.publicRow (r ::ₘ m)).sum = A.publicRow r + (Multiset.map A.publicRow m).sum
      simp
    rw [this, ih]
    funext a
    rcases a with (_ | (_ | (_ | _))) <;>
      simp [publicRow, Soup.charges, extra, Soup.exponent, add_comm]
theorem admits_iff (x : s.Input) (q : A.Public → ℤ) :
    A.Admits x q ↔
      (∀ c, q (.inl c) + ∑ p, A.extCharge p (x p) c ≤ (A.threshold c).toNat) ∧
      q (.inr none) ≤ A.cap ∧
      q (.inr (some false)) ≤ s.D ∧
      q A.hot ≤ 0 := by
  simp [Admits, Sum.forall, Option.forall, Bool.forall_bool, publicExt,
    sum_once, offsets, extra, publicThreshold, hot]
theorem valid_iff (x : s.Input) (m : Multiset A.Row) :
    A.Valid x m ↔ A.Admits x (A.publicSum m) := by
  rw [admits_iff, publicSum_eq]
  simp only [Sum.elim_inl, Sum.elim_inr, extra, hot, Int.ofNat_le,
    show -(A.exponent m) ≤ s.D ↔ -(s.D : ℤ) ≤ A.exponent m from by omega]
  exact ⟨fun h => ⟨h.charges, h.size, h.lo, h.hi⟩, fun ⟨c, s, l, h⟩ => ⟨s, l, h, c⟩⟩
theorem load_publicSum (m : Multiset A.Row) :
    load (A.publicSum m) ≤ load (A.charges m) + 3 := by
  rw [publicSum_eq, load_sum_elim]
  exact Nat.add_le_add_left ((load_le_card _).trans (by simp [Extra])) _
theorem public_bounds (m : Multiset A.Row) (hne : m ≠ 0) (hm : m.card ≤ block s) :
    0 < load (A.publicSum m) ∧
    load (A.publicSum m) ≤ packetLimit s ∧
    ∀ a, (A.publicSum m a).natAbs ≤ 2 ^ amountFuel s := by
  refine ⟨(load_pos_iff _).mpr ⟨.inr none, ?_⟩, (A.load_publicSum m).trans ?_, ?_⟩
  · simp [publicSum_eq, extra, hne]
  · have h1 := A.data.load_charges m
    have h2 : m.card * fuel s ≤ s.B (10^950) * s.B (10^200) := Nat.mul_le_mul hm le_rfl
    have h3 : s.B (10^950) * s.B (10^200) ≤ s.B (10^951) := s.B_mul_B_le_ten (by decide) (by decide)
    have h4 := s.B_pos (10^951)
    calc
      load (A.charges m) + 3 ≤ s.B (10^951) + 3 := by omega
      _ ≤ 4 * s.B (10^951) := by omega
      _ ≤ s.B (10^960) := s.mul_B_le_ten ((by decide : 4 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide)
  · rw [publicSum_eq]
    have h950 : s.B (10^950) ≤ 2 ^ s.B 1 := by
      rw [s.B_eq]
      exact Nat.pow_le_pow_right (by decide) (by
        have h1 : 10^950 ≤ s.T := s.lit_le_T (ten_pow_le_horizon (by decide))
        calc
          10^950 * s.T ≤ s.T ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ h1
          _ ≤ s.B 1 := (s.T_pow_lt_B1 ((by decide : 2 ≤ 10^1).trans (ten_pow_le_horizon (by decide)))).le)
    have hmul : m.card * (fuel s * 2 ^ fuel s) ≤ 2 ^ amountFuel s := by
      have hf : fuel s ≤ 2 ^ fuel s := Nat.lt_two_pow_self.le
      calc
        m.card * (fuel s * 2 ^ fuel s) ≤ s.B (10^950) * (2 ^ fuel s * 2 ^ fuel s) :=
          Nat.mul_le_mul hm (Nat.mul_le_mul_right _ hf)
        _ ≤ 2 ^ s.B 1 * (2 ^ s.B (10^200) * 2 ^ s.B (10^200)) :=
          Nat.mul_le_mul_right _ h950
        _ = 2 ^ (s.B 1 + s.B (10^200) + s.B (10^200)) := by rw [← pow_add, ← pow_add, add_assoc]
        _ ≤ 2 ^ amountFuel s := Nat.pow_le_pow_right (by decide) (by
          have h1 : s.B 1 ≤ s.B (10^200) := s.B_mono (ten_pow_pos 200)
          have h2 : 1 ≤ s.B (10^200) := s.B_pos (10^200)
          calc
            s.B 1 + s.B (10^200) + s.B (10^200) ≤ 3 * s.B (10^200) := by omega
            _ ≤ s.B (10^220) := s.mul_B_le_ten ((by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
    have hmul1 : m.card * 2 ^ fuel s ≤ 2 ^ amountFuel s :=
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (s.B_pos _))).trans hmul
    have h : (A.exponent m).natAbs ≤ 2 ^ amountFuel s := (A.data.exponent_bound m).trans hmul1
    rintro (a | (_ | (_ | _))) <;> simp only [Sum.elim_inl, Sum.elim_inr, extra]
    · exact (A.data.charges_bound m a).trans hmul
    · rw [Int.natAbs_natCast]
      exact (hm.trans h950).trans (Nat.pow_le_pow_right (by decide) (s.B_mono (ten_pow_pos 220)))
    · simpa
    · exact h
theorem grouped_bound (x : s.Input) (m : Multiset A.Row) (h : A.Valid x m) :
    ∑ᶠ k, load (A.publicSum (A.group m k)) ≤ quota s := by
  suffices (∑ᶠ k, load (A.publicSum (A.group m k))) ≤ 3 * A.sparsity m from
    this.trans (Nat.mul_le_mul_left _ (A.small.sparse x m h))
  let := Fintype.ofFinite A.Key
  rw [Soup.sparsity, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  split
  · rename_i e; rw [e, map_zero, load_zero]; exact Nat.zero_le _
  · refine (A.load_publicSum _).trans ?_
    unfold load
    omega
public abbrev Packet := A.Public × Signed (amountFuel s)
public abbrev Job := Capsule A.Key A.Packet (packetLimit s)
public abbrev Profile := Finset A.Job
public def summary (j : A.Job) : A.Public → ℤ := Sparse.summary j.packets
public def net (p : A.Profile) : A.Public → ℤ := ∑ j : p, A.summary j.val
public def temperature (p : A.Profile) := A.net p A.hot
public structure Allowed (x : s.Input) (p : A.Profile) : Prop where
  distinct : Jobs.Distinct Capsule.key p
  volume : Capsule.volume p ≤ quota s
  admits : A.Admits x (A.net p)
theorem temperature_le {x : s.Input} {p : A.Profile} (h : A.Allowed x p) :
    A.temperature p ≤ 0 :=
  ((A.admits_iff ..).mp h.admits).2.2.2
public abbrev publicCodec : Codec A.Public :=
  A.data.coord.sum Codec.bool.option
public abbrev packetCodec : Codec A.Packet :=
  A.publicCodec.prod (Codec.signed _)
public abbrev Vec := Fin (block s) → Option A.Row
public def Sorted (j : A.Job) : Prop :=
  letI := A.publicCodec.order
  Sparse.Sorted j.packets
public def Ordered (v : A.Vec) : Prop :=
  letI := A.data.row.option.order
  Monotone v
public def Pure (k : A.Key) (v : A.Vec) : Prop :=
  ∀ r ∈ contents v, A.key r = k
public def Pass (j : A.Job) (v : A.Vec) : Prop :=
  A.Sorted j ∧ A.Ordered v ∧ A.Pure j.key v ∧
    A.publicSum (contents v) = A.summary j
public abbrev State (j : A.Job) := {v // A.Pass j v}
public def emit (j : A.Job) (v : A.State j) := contents v.val
theorem sorted_load {j : A.Job} (h : A.Sorted j) :
    load (A.summary j) = j.length :=
  letI := A.publicCodec.order
  Sparse.Sorted.load_eq h
theorem load_emit (j : A.Job) (v : A.State j) :
    load (A.publicSum (A.emit j v)) = j.length := by
  rw [emit, v.property.2.2.2]
  exact A.sorted_load v.property.1
theorem sorted_unique {i j : A.Job} (hi : A.Sorted i) (hj : A.Sorted j)
    (hk : i.key = j.key) (he : A.summary i = A.summary j) : i = j := by
  have hl : i.length = j.length := by rw [← A.sorted_load hi, he, A.sorted_load hj]
  have hn : i.index = j.index := Fin.ext (Nat.succ.inj hl)
  rcases i with ⟨_, _, _⟩
  rcases j with ⟨_, _, _⟩
  cases hk; cases hn
  let := A.publicCodec.order
  exact congrArg _ (Sparse.Sorted.unique hi hj he)
theorem emit_ne (j : A.Job) (v : A.State j) :
    A.emit j v ≠ 0 := by
  intro e
  have := A.load_emit j v
  rw [e, map_zero, load_zero] at this
  exact Nat.succ_ne_zero _ this.symm
theorem faithful : Jobs.Faithful Capsule.key A.key A.emit where
  tagged _ v := v.property.2.2.1
  ne := A.emit_ne
  separates i j v w e := by
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero (A.emit_ne i v)
    refine A.sorted_unique v.property.1 w.property.1
      ((v.property.2.2.1 _ hr).symm.trans (w.property.2.2.1 _ ?_)) ?_
    · rw [e] at hr; exact hr
    · rw [← v.property.2.2.2, ← w.property.2.2.2]
      exact congrArg _ e
  inj j v w e :=
    letI := A.data.row.option.order
    Subtype.ext (contents_inj v.property.2.1 w.property.2.1 e)
theorem localize (x : s.Input) (m : Multiset A.Row) (h : A.Valid x m)
    (k : A.Key) (hk : Jobs.fiber A.key m k ≠ 0) :
    ∃ j : A.Job, j.key = k ∧ ∃ v, A.emit j v = Jobs.fiber A.key m k := by
  let g := Jobs.fiber A.key m k
  have hg : g.card ≤ block s := A.small.group x m h k
  obtain ⟨h1, h2, h3⟩ := A.public_bounds g hk hg
  let n : Index s := ⟨load (A.publicSum g) - 1, by omega⟩
  let := A.publicCodec.order
  obtain ⟨f, hf, e⟩ := Sparse.exists_sorted _ (n := n.val+1)
    (Nat.sub_add_cancel h1).symm h3
  let := A.data.row.option.order
  obtain ⟨v, hv, ev⟩ := exists_contents_eq (I := Fin (block s)) g (by simpa)
  have hp : A.Pure k v := fun r hr => ((Jobs.mem_fiber A.key).mp (ev ▸ hr)).2
  let j : A.Job := ⟨k, n, f⟩
  exact ⟨j, rfl, ⟨v, hf, hv, hp, by rw [ev]; exact e.symm⟩, ev⟩
theorem public_aggregate (p : A.Profile) (v : Jobs.Choices A.State p) :
    A.publicSum (Jobs.aggregate A.emit p v) = A.net p := by
  rw [Jobs.aggregate, map_sum]
  exact Finset.sum_congr rfl fun j _ => (v j).property.2.2.2
theorem aggregate_valid (x : s.Input) (p : A.Profile)
    (hd : Jobs.Distinct Capsule.key p) (v : Jobs.Choices A.State p) :
    A.Valid x (Jobs.aggregate A.emit p v) ↔ A.Allowed x p := by
  let m := Jobs.aggregate A.emit p v
  have hm : A.Valid x m ↔ A.Admits x (A.net p) := by rw [valid_iff, A.public_aggregate]
  refine ⟨fun h => ⟨hd, ?_, hm.mp h⟩, fun h => hm.mpr h.admits⟩
  refine le_trans ?_ (A.grouped_bound x m h)
  let := Fintype.ofFinite A.Key
  rw [finsum_eq_sum_of_fintype]
  let e : p ↪ A.Key := ⟨fun j => j.val.key, hd⟩
  refine le_of_eq_of_le ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ (Finset.univ.map e)))
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : A.group m (e j) = A.emit _ (v j) := A.faithful.read hd v j
  rw [this, A.load_emit]
public def factor (j : A.Job) : ℤ :=
  ∑ᶠ v : A.State j, A.weights (A.emit j v)
theorem exponent_aggregate (p : A.Profile) (v : Jobs.Choices A.State p) :
    A.exponent (Jobs.aggregate A.emit p v) = A.temperature p := by
  rw [temperature, ← A.public_aggregate p v, publicSum_eq]
  rfl
theorem weights_sum (S : Soup s) {I : Type} [Fintype I] (f : I → Multiset S.Row) :
    S.weights (∑ i, f i) = ∏ i, S.weights (f i) := by
  let g : Multiset S.Row →+ Multiset ℤ :=
    { toFun := Multiset.map S.weight
      map_add' := by simp
      map_zero' := by simp }
  change (g _).prod = _
  rw [map_sum, Multiset.prod_sum]
  rfl
theorem val_eq (x : s.Input) :
    A.val x =
      ∑ᶠ p : {p // A.Allowed x p},
        cash (A.temperature p.val) * ((∏ j : p.val, A.factor j.val : ℤ) : ℝ) := by
  refine (A.faithful.tally_prod A.term (A.Valid x) (A.Allowed x)
    (fun p => cash (A.temperature p))
    (fun j v => (A.weights (A.emit j v) : ℝ))
    (A.localize x) (fun _ h => h.distinct) (A.aggregate_valid x) ?_).trans ?_
  · intro p v
    rw [Soup.term, exponent_aggregate, Jobs.aggregate, weights_sum, Int.cast_prod]
  · refine finsum_congr fun p => ?_
    rw [Int.cast_prod]
    refine congrArg (_ * ·) (Finset.prod_congr rfl fun j _ => ?_)
    let := Fintype.ofFinite (A.State j.val)
    simp [factor, finsum_eq_sum_of_fintype]
end Starter
public abbrev tape := s.B (10^230)
public def recutIndex := peak - gap / 2
public def volume := s.N * s.B recutIndex
variable {s}
public def terminals (n : Index s) := (n.val+1) * tape s
theorem terminals_pos (n : Index s) : 0 < terminals n :=
  Nat.mul_pos (Nat.succ_pos _) (s.B_pos _)
public abbrev Terminals (n : Index s) := Fin (terminals n)
public def terminal (n : Index s) : (Slots n × Fin (tape s)) ≃ Terminals n :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; rfl)
namespace Starter
variable (A : Starter s)
theorem sum_terminals {x : s.Input} {p : A.Profile} (h : A.Allowed x p) :
    ∑ j : p, terminals j.val.index ≤ volume s := by
  simp only [terminals, ← Finset.sum_mul]
  change Capsule.volume p * tape s ≤ _
  have h1 : Capsule.volume p ≤ 3 * (s.N * s.B (peak - gap)) := h.volume
  calc
    Capsule.volume p * tape s ≤ 3 * (s.N * s.B (peak - gap)) * s.B (10^230) := Nat.mul_le_mul_right _ h1
    _ = s.N * (3 * (s.B (peak - gap) * s.B (10^230))) := by ring
    _ ≤ s.N * (s.B 1 * s.B (peak - gap + 10^230)) := by
      rw [← s.B_add]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (s.lit_le_B ((by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) le_rfl))
    _ = s.N * s.B (1 + (peak - gap + 10^230)) := by rw [← s.B_add]
    _ ≤ s.N * s.B recutIndex := Nat.mul_le_mul_left _ (s.B_mono (by
      have hk : 1 + 10^230 ≤ 10^800 :=
        (Nat.add_le_add (ten_pow_pos 230) (le_refl (10^230))).trans
          (add_ten_pow_le (a := 230) (b := 230) (c := 800) (by decide) (by decide))
      have hsub := Scale.peak_sub_gap_add_le (a := 2) (b := 1) (k := 1 + 10^230)
        (by decide) (by decide) (by decide) (by decide) hk
      rw [Nat.div_one] at hsub
      exact (by rw [← Nat.add_assoc, Nat.add_comm 1 (peak - gap), Nat.add_assoc] :
        1 + (peak - gap + 10^230) = peak - gap + (1 + 10^230)).le.trans hsub))
theorem public_fast : A.publicCodec.Fast (width s) (s.B (10^210)) :=
  (A.data.coord_fast.sum Codec.fast_bool.option).mono (by
    have h1 : 1 ≤ s.B (10^200) := s.B_pos (10^200)
    change 3 * (s.B (10^200) + (3 * 1 + 1)) + 5 ≤ s.B (10^210)
    calc
      3 * (s.B (10^200) + (3 * 1 + 1)) + 5 ≤ 20 * s.B (10^200) := by omega
      _ ≤ s.B (10^210) := s.mul_B_le_ten ((by decide : 20 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide))
theorem packet_fast : A.packetCodec.Fast (width s) (s.B (10^225)) :=
  (A.public_fast.prod (Codec.fast_signed _)).mono (by
    have h1 : s.B (10^210) ≤ s.B (10^220) := s.B_mono (ten_pow_le (by decide))
    have hp : 1 ≤ s.B (10^220) := s.B_pos (10^220)
    change s.B (10^210) + (7 * s.B (10^220) + 37) + 1 ≤ s.B (10^225)
    calc
      s.B (10^210) + (7 * s.B (10^220) + 37) + 1 ≤ 50 * s.B (10^220) := by omega
      _ ≤ s.B (10^225) := s.mul_B_le_ten ((by decide : 50 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide))
theorem pair_fast : (A.data.key.prod A.packetCodec).Fast (width s) (tape s) :=
  (A.data.key_fast.prod A.packet_fast).mono (by
    have h1 : s.B (10^200) ≤ s.B (10^225) := s.B_mono (ten_pow_le (by decide))
    have hp : 1 ≤ s.B (10^225) := s.B_pos (10^225)
    calc
      s.B (10^200) + s.B (10^225) + 1 ≤ 3 * s.B (10^225) := by omega
      _ ≤ s.B (10^230) := s.mul_B_le_ten ((by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
public def word (k : A.Key) (p : A.Packet) : Fin (tape s) → Bool :=
  let c := A.data.key.prod A.packetCodec
  c.patch (c.intoFin A.pair_fast.len_le) (k, p)
theorem word_easy {σ : Type} {w r : ℕ} {S : Signals σ} {k : σ → A.Key} {p : σ → A.Packet}
    (hk : A.data.key.Easy w S r k) (hp : A.packetCodec.Easy w S r p) (i : Fin (tape s)) :
    Bit w S r (fun x => A.word (k x) (p x) i) :=
  (hk.prod hp).patch _ i
public def bits (j : A.Job) (t : Terminals j.index) : Bool :=
  let sb := (terminal _).symm t
  A.word j.key (j.packets sb.1) sb.2
theorem bits_terminal (j : A.Job) (i : Slots j.index) (b : Fin (tape s)) :
    A.bits j (terminal j.index (i, b)) = A.word j.key (j.packets i) b := by
  simp [bits]
theorem bits_inj (n : Index s) {k k' : A.Key} {f f' : Slots n → A.Packet}
    (e : A.bits ⟨k, n, f⟩ = A.bits ⟨k', n, f'⟩) : k = k' ∧ f = f' := by
  have read (i : Slots n) : (k, f i) = (k', f' i) :=
    Codec.patch_injective ((A.data.key.prod A.packetCodec).intoFin A.pair_fast.len_le)
      (funext fun b => by simpa [bits, word] using congrFun e (terminal n (i, b)))
  exact ⟨congrArg Prod.fst (read 0), funext fun i => congrArg Prod.snd (read i)⟩
private theorem card_le {C : Type} {c : Codec C} {w k : ℕ} (h : c.Fast w k) :
    Nat.card C ≤ 2 ^ k := by
  have := Nat.card_le_card_of_injective _ c.encNat.injective
  rw [Nat.card_fin] at this
  exact this.trans (Nat.pow_le_pow_right (by decide) h.len_le)
theorem profile_card (x : s.Input) :
    Nat.card {p // A.Allowed x p} ≤ 2 ^ volume s := by
  refine (Capsule.profile_bound _ (quota s)
    (fun _ h => h.distinct) (fun _ h => h.volume)).trans ?_
  have hk := card_le A.data.key_fast
  have hp := card_le A.packet_fast
  have hpl : packetLimit s ≤ 2 ^ s.B 1 := by
    change s.B (10^960) ≤ _
    rw [s.B_eq]
    exact Nat.pow_le_pow_right (by decide) (by
      have h1 : 10^960 ≤ s.T := s.lit_le_T (ten_pow_le_horizon (by decide))
      calc
        10^960 * s.T ≤ s.T ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ h1
        _ ≤ s.B 1 := (s.T_pow_lt_B1 ((by decide : 2 ≤ 10^1).trans (ten_pow_le_horizon (by decide)))).le)
  have hinner : Nat.card A.Key * (packetLimit s * Nat.card A.Packet) + 1 ≤ 2 ^ s.B (10^226) := by
    calc
      Nat.card A.Key * (packetLimit s * Nat.card A.Packet) + 1
          ≤ 2 ^ s.B (10^200) * (2 ^ s.B 1 * 2 ^ s.B (10^225)) + 1 :=
            Nat.add_le_add (Nat.mul_le_mul hk (Nat.mul_le_mul hpl hp)) le_rfl
      _ = 2 ^ (s.B (10^200) + s.B 1 + s.B (10^225)) + 1 := by rw [← pow_add, ← pow_add, ← Nat.add_assoc]
      _ ≤ 2 * 2 ^ (s.B (10^200) + s.B 1 + s.B (10^225)) := by
            have := Nat.pow_pos (a := 2) (n := s.B (10^200) + s.B 1 + s.B (10^225)) (by decide); omega
      _ = 2 ^ (s.B (10^200) + s.B 1 + s.B (10^225) + 1) := (pow_succ' ..).symm
      _ ≤ 2 ^ s.B (10^226) := Nat.pow_le_pow_right (by decide) (by
            have h1 : s.B (10^200) ≤ s.B (10^225) := s.B_mono (ten_pow_le (a := 200) (b := 225) (by decide))
            have h2 : s.B 1 ≤ s.B (10^225) := s.B_mono (ten_pow_pos 225)
            have h3 : 1 ≤ s.B (10^225) := s.B_pos (10^225)
            calc
              s.B (10^200) + s.B 1 + s.B (10^225) + 1 ≤ 4 * s.B (10^225) := by omega
              _ ≤ s.B (10^226) := s.mul_B_le_ten ((by decide : 4 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
  refine (Nat.pow_le_pow_left hinner (quota s)).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by
    calc
      s.B (10^226) * (3 * (s.N * s.B (peak - gap)))
          = s.N * (3 * (s.B (peak - gap) * s.B (10^226))) := by ring
      _ ≤ s.N * (s.B 1 * s.B (peak - gap + 10^226)) := by
        rw [← s.B_add]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
          (s.lit_le_B ((by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) le_rfl))
      _ = s.N * s.B (1 + (peak - gap + 10^226)) := by rw [← s.B_add]
      _ ≤ s.N * s.B recutIndex := Nat.mul_le_mul_left _ (s.B_mono (by
        have hk : 1 + 10^226 ≤ 10^800 :=
          (Nat.add_le_add (ten_pow_pos 226) (le_refl (10^226))).trans
            (add_ten_pow_le (a := 226) (b := 226) (c := 800) (by decide) (by decide))
        have hsub := Scale.peak_sub_gap_add_le (a := 2) (b := 1) (k := 1 + 10^226)
          (by decide) (by decide) (by decide) (by decide) hk
        rw [Nat.div_one] at hsub
        exact (by rw [← Nat.add_assoc, Nat.add_comm 1 (peak - gap), Nat.add_assoc] :
          1 + (peak - gap + 10^226) = peak - gap + (1 + 10^226)).le.trans hsub)))
end Starter
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SocketCharge ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Classical
variable {K X : Type}
public def pulse (k : Socket K) : Socket K → ℤ :=
  postAt k 1 + postAt k.swap (-1)
public def socketCharge (sock : X → Port → Socket K) (x : X) : Socket K → ℤ :=
  ∑ p, pulse (sock x p)
theorem pulse_swap (k : Socket K) : pulse k.swap = - pulse k := by
  ext a; simp only [pulse, Prod.swap_swap, Pi.add_apply, Pi.neg_apply, postAt_apply]
  split_ifs <;> decide
theorem sum_pulse [DecidableEq K] (s : Multiset (Socket K)) (k : Socket K) :
    (s.map pulse).sum k = (s.count k : ℤ) - s.count k.swap := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons j s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ih,
      Multiset.count_cons, Multiset.count_cons]
    have h : k = j.swap ↔ k.swap = j := by
      rw [← Prod.swap_injective.eq_iff, Prod.swap_swap]
    simp only [pulse, Pi.add_apply, postAt_apply, h]
    split_ifs <;> omega
theorem sum_socketCharge (sock : X → Port → Socket K) (m : Multiset X) :
    (m.map (socketCharge sock)).sum = ((sockets sock m).map pulse).sum := by
  simp only [socketCharge, sockets, Multiset.map_bind, Multiset.map_tab, Multiset.sum_bind,
    Multiset.sum_tab]
  rfl
theorem socketCharge_le_iff (sock : X → Port → Socket K) (m : Multiset X) :
    (∀ k, (m.map (socketCharge sock)).sum k ≤ 0) ↔ Bal sock m := by
  simp_rw [sum_socketCharge, sum_pulse, sub_nonpos, Int.ofNat_le]
  rw [Bal, inBal_count]
  exact ⟨fun h k => le_antisymm (by simpa using h k.swap) (h k), fun h k => (h k).ge⟩
variable {c : Codec K} {w : ℕ} {S : Signals X} {k : ℕ}
theorem emits_pulse {f : X → Socket K}
    (hf : (c.prod c).Easy w S k f) (hk : 1 ≤ k) :
    (c.prod c).Emits w S (k+k) (fun x => pulse (f x)) :=
  Codec.Emits.add
    (.single hf (.const 1) (fun _ => Nat.one_le_pow _ _ (by decide)) hk)
    (.single (hf.snd.prod hf.fst) (.const (-1)) (fun _ => Nat.one_le_pow _ _ (by decide)) hk)
theorem emits_socketCharge {sock : X → Port → Socket K}
    (hs : ∀ p, (c.prod c).Easy w S k (fun x => sock x p)) (hk : 1 ≤ k) :
    (c.prod c).Emits w S (4*(k+k)) (socketCharge sock) := by
  simpa only [Fintype.card_fin] using! Codec.Emits.sum (fun p => emits_pulse (hs p) hk)
theorem sum_filter_post {Y M : Type*} [AddCommMonoid M] (m : Multiset Y)
    (p : Y → Prop) [DecidablePred p] (f : Y → M) :
    ((m.filter p).map f).sum = (m.map (fun y => if p y then f y else 0)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons y m ih =>
    by_cases h : p y <;> simp [h, ih]
private theorem sum_zero_of_flip {D A : Type} [Fintype D]
    (f : D → A → ℤ) {g : D → D} (hg : Function.Involutive g)
    (h : ∀ d, f (g d) = - f d) :
    ∑ d, f d = 0 := by
  have he : -(∑ d, f d) = ∑ d, f d := by
    simp_rw [← Finset.sum_neg_distrib, ← h]
    exact Equiv.sum_comp (Function.Involutive.toPerm g hg) f
  ext a
  have := congrFun he a
  rw [Pi.neg_apply] at this
  rw [Pi.zero_apply]
  omega
variable {V Y : Type} [Finite K] [Finite V] {G : Map V}
theorem load_pulse (a : Socket K) : load (pulse a) ≤ 2 :=
  (load_add_le ..).trans (Nat.add_le_add (load_postAt_le ..) (load_postAt_le ..))
theorem socketCharge_sparse [Fintype Y] {sock : X → Port → Socket K}
    {f : V → X} (key : X → Y) (h : G.Match (onPorts sock f)) :
    (∑ y, load ((((Multiset.tab f).filter (fun x => key x = y)).map
      (socketCharge sock)).sum)) ≤
      Nat.card {d : Dart V // key (f d.1) ≠ key (f (G.flip d).1)} * 2 := by
  let := Fintype.ofFinite V
  let q (d : Dart V) := key (f d.1)
  let m (d : Dart V) := pulse (onPorts sock f d)
  have hm (d : Dart V) : m (G.flip d) = -m d := by
    unfold m; rw [h d, pulse_swap]
  let tail (d : Dart V) := if q d ≠ q (G.flip d) then m d else 0
  have cyc (y : Y) :
      ((((Multiset.tab f).filter (fun x => key x = y)).map
        (socketCharge sock)).sum) = ∑ d, if q d = y then tail d else 0 := by
    calc
      _ = ∑ d, if q d = y then m d else 0 := by
        rw [sum_filter_post, Multiset.map_tab, Multiset.sum_tab, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro v _
        by_cases hv : key (f v) = y <;> simp [q, hv]
        rfl
      _ = _ := by
        rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
        apply sum_zero_of_flip _ G.involutive
        intro d
        by_cases e : q d = q (G.flip d)
        · by_cases a : q (G.flip d) = y <;> simp [tail, e, a, hm]
        · simp [tail, e, Ne.symm e]
  simp_rw [cyc]
  refine (Finset.sum_le_sum (fun _ _ => load_finset_sum_le ..)).trans ?_
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ d, if q d ≠ q (G.flip d) then 2 else 0 := by
      apply Finset.sum_le_sum
      intro d _
      rw [Finset.sum_eq_single_of_mem (q d) (Finset.mem_univ _)]
      · rw [if_pos rfl]
        unfold tail
        split
        · exact load_pulse _
        · exact load_zero.le
      · intro y _ hy
        rw [if_neg (Ne.symm hy), load_zero]
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
        Nat.card_eq_fintype_card, Fintype.card_subtype]
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseALoom ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {flavor : Flavor} [Working flavor]
open Classical
public abbrev Scale.loomCap (s : Scale) := s.N * s.B (peak + 10^20)
public structure Loom (s : Scale) where
  R : Type
  [finite : Finite R]
  test : Env R → Prop
  mark : R → Bool
  label : R → s.pid × Bool
  D : Type
  [finiteD : Finite D]
  charge : R → D → ℤ
  exp : R → ℤ
  weight : R → ℤ
  weight_bound : ∀ r, |weight r| ≤ 1
namespace Loom
public noncomputable instance _inst_45cc_finite_1 : ∀ {s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom s), Finite.{1} self.R := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.finite
public noncomputable instance _inst_45cc_finiteD_2 : ∀ {s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom s), Finite.{1} self.D := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.finiteD
variable {s : Scale} (L : Loom s) {V : Type}
public def Woven (G : Map V) (f : V → L.R) : Prop :=
  ∀ v, L.test (G.env f v)
public def Weavable (m : Multiset L.R) : Prop :=
  ∃ (V : Type) (_ : Finite V) (f : V → L.R) (G : Map V),
    Multiset.tab f = m ∧ L.Woven G f
public def Inputs (x : s.Input) (m : Multiset L.R) : Prop :=
  ((m.filter fun r => L.mark r).map L.label) = Multiset.tab fun p => (p, x p)
public structure Checks (x : s.Input) (m : Multiset L.R) : Prop where
  inputs : L.Inputs x m
  charges : ∀ d, (m.map L.charge).sum d ≤ 0
  size : m.card ≤ s.loomCap
  lo : -(s.D : ℤ) ≤ (m.map L.exp).sum
  hi : (m.map L.exp).sum ≤ 0
public structure Valid (x : s.Input) (m : Multiset L.R) : Prop extends L.Checks x m where
  weavable : L.Weavable m
public abbrev Config (x : s.Input) := {m // L.Valid x m}
public instance (x : s.Input) : Finite (L.Config x) :=
  Multiset.finite_of_cardBound s.loomCap (fun _ h => h.size)
public def term (m : Multiset L.R) : ℝ :=
  cash (m.map L.exp).sum * (m.map L.weight).prod
public def val (x : s.Input) : ℝ := ∑ᶠ m : L.Config x, L.term m.val
public structure Neat (G : Map V) (f : V → L.R) : Prop where
  woven : L.Woven G f
  inj : Function.Injective f
  unique : ∀ H, L.Woven H f → H = G
  preconn : G.Preconn
  sparse : G.Sparse (s.N * s.L)
public def Regular : Prop :=
  ∀ x m, L.Valid x m →
    ∃ (V : Type) (_ : Finite V) (f : V → L.R) (G : Map V),
      Multiset.tab f = m ∧ L.Neat G f
public structure CutParams where
  sep : MesoScheme s
  name : L.R ↪ Fin s.mesoNames
namespace CutParams
variable {L} (P : CutParams L)
public abbrev Alphabet := P.sep.alphabet
public abbrev Color := L.R × P.Alphabet
public def good (e : Env P.Color) : Prop :=
  L.test (e.map Prod.fst) ∧
    P.sep.test (e.map fun a => (P.name a.1, a.2))
public abbrev Row := {e : Env P.Color // P.good e}
public def base (r : P.Row) : L.R := r.val.self.1
public def key (r : P.Row) : Fin s.mesoNames :=
  P.sep.key r.val.self.2
public def sock (r : P.Row) := r.val.sock
end CutParams
public abbrev Receipt (s : Scale) := Bool × (s.pid × Bool)
public def ticket (j : ℤ) (a : s.pid × Bool) : Receipt s → ℤ :=
  postAt (true,a) j + postAt (false,a) (-j)
public def money (r : L.R) : Receipt s → ℤ :=
  ticket (if L.mark r then 1 else 0) (L.label r)
namespace CutParams
variable {L} (P : CutParams L)
public abbrev soup : Soup s where
  Row := P.Row
  Coord := Receipt s ⊕ (L.D ⊕ Socket (Dart P.Color))
  Key := Fin s.mesoNames
  charge r := Sum.elim (L.money (P.base r)) (Sum.elim (L.charge (P.base r)) (socketCharge P.sock r))
  extCharge p b := Sum.elim (ticket (-1) (p,b)) 0
  threshold _ := false
  exp := L.exp ∘ P.base
  weight := L.weight ∘ P.base
  weight_bound _ := L.weight_bound _
  cap := s.loomCap
  key := P.key
end CutParams
theorem sum_money (m : Multiset L.R) :
    (m.map L.money).sum = ((((m.filter fun r => L.mark r).map L.label).map (ticket 1)).sum) := by
  rw [Multiset.map_map, sum_filter_post]
  congr 2
  funext r
  simp only [money, Function.comp_apply]
  split
  · rfl
  · simp [ticket]
theorem sum_ticket (m : Multiset (s.pid × Bool)) (j : ℤ) (b : Bool) (a : s.pid × Bool) :
    (m.map (ticket j)).sum (b,a) = (m.count a : ℤ) * (if b then j else -j) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons t m ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ih, Multiset.count_cons,
      Nat.cast_add, add_mul]
    cases b <;> by_cases e : a = t <;> simp [ticket, postAt, e, add_comm]
theorem money_le_iff (x : s.Input) (m : Multiset L.R) :
    (∀ r, (m.map L.money).sum r + ∑ p, ticket (-1) (p,x p) r ≤ 0) ↔ L.Inputs x m := by
  have ext (r : Receipt s) :
      ∑ p, ticket (-1) (p,x p) r =
        ((Multiset.tab fun p => (p,x p)).map (ticket (-1))).sum r := by
    rw [Multiset.map_tab, Multiset.sum_tab, Finset.sum_apply]
  simp only [sum_money, ext, Receipt, Prod.forall, sum_ticket, Inputs]
  constructor
  · intro h
    exact Multiset.ext.mpr fun a => by
      have h₁ := h true a.1 a.2
      have h₂ := h false a.1 a.2
      simp at h₁ h₂
      omega
  · rintro h (_|_) a <;> rw [h] <;> simp
namespace CutParams
variable {L} (P : CutParams L)
theorem soup_charges (m : Multiset P.Row) :
    P.soup.charges m =
      Sum.elim ((m.map P.base).map L.money).sum
        (Sum.elim ((m.map P.base).map L.charge).sum (m.map (socketCharge P.sock)).sum) := by
  rw [Soup.charges, Multiset.map_map, Multiset.map_map]
  induction m using Multiset.induction_on with
  | empty => funext c; rcases c with _ | _ | _ <;> rfl
  | cons r m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih]
    funext c; rcases c with _ | _ | _ <;> rfl
theorem soup_exponent (m : Multiset P.Row) :
    P.soup.exponent m = ((m.map P.base).map L.exp).sum := by
  rw [Multiset.map_map]
  rfl
theorem soup_term (m : Multiset P.Row) :
    P.soup.term m = L.term (m.map P.base) := by
  rw [term, Multiset.map_map, Multiset.map_map]
  rfl
theorem soup_valid_iff (x : s.Input) (m : Multiset P.Row) :
    P.soup.Valid x m ↔ L.Checks x (m.map P.base) ∧ Bal P.sock m := by
  have c :
      (∀ a, P.soup.charges m a + ∑ p, P.soup.extCharge p (x p) a ≤
        (P.soup.threshold a).toNat) ↔
      L.Inputs x (m.map P.base) ∧
        (∀ d, ((m.map P.base).map L.charge).sum d ≤ 0) ∧ Bal P.sock m := by
    rw [P.soup_charges]
    simp only [soup, Sum.forall, Sum.elim_inl, Sum.elim_inr, Bool.toNat_false,
      Nat.cast_zero, Pi.zero_apply, Finset.sum_const_zero, add_zero, money_le_iff,
      socketCharge_le_iff]
  constructor
  · rintro ⟨size, lo, hi, charge⟩
    rw [P.soup_exponent] at lo hi
    obtain ⟨i,u,b⟩ := c.mp charge
    exact ⟨⟨i, u, by rw [Multiset.card_map]; exact size, lo, hi⟩, b⟩
  · rintro ⟨⟨i,u,size,lo,hi⟩,b⟩
    rw [Multiset.card_map] at size
    rw [← P.soup_exponent] at lo hi
    exact ⟨size, lo, hi, c.mpr ⟨i,u,b⟩⟩
public def label (r : P.Row) : P.Alphabet := r.val.self.2
public def Certified (G : Map V) (f : V → L.R) (c : V → P.Alphabet) : Prop :=
  ∀ v, P.sep.test (G.env (fun u => (P.name (f u), c u)) v)
variable {P} {r : V → P.Row} {G : Map V} {f : V → L.R}
theorem of_match (hg : G.Match (onPorts P.sock r))
    (hf : ∀ v, P.base (r v) = f v) :
    (∀ v, (r v).val = G.env (fun u => (f u, P.label (r u))) v) ∧
      L.Woven G f ∧ P.Certified G f (P.label ∘ r) := by
  have he (v : V) : (r v).val = G.env (fun u => (f u, P.label (r u))) v := by
    simpa only [← hf] using! (Map.match_env (e := fun u => (r u).val)).mp hg v
  have hb (v : V) : P.good (G.env (fun u => (f u, P.label (r u))) v) := by
    rw [← he]
    exact (r v).property
  exact ⟨he, fun v => (hb v).1, fun v => (hb v).2⟩
variable {x : s.Input}
theorem flatten_valid {m : Multiset P.Row} (h : P.soup.Valid x m) :
    L.Valid x (m.map P.base) := by
  obtain ⟨W,_,g,rfl⟩ := Multiset.exists_tab m
  obtain ⟨checks,bal⟩ := (P.soup_valid_iff ..).mp h
  obtain ⟨H,hH⟩ := bal_tab.mp bal
  exact ⟨checks, W, _, _, H, (Multiset.map_tab ..).symm, (of_match hH (fun _ => rfl)).2.1⟩
public def flatten (P : CutParams L) (m : P.soup.Config x) : L.Config x :=
  ⟨m.val.map P.base, flatten_valid m.property⟩
theorem lift_neat (P : CutParams L) [Finite V]
    (h : L.Neat G f) (hchecks : L.Checks x (Multiset.tab f)) :
    ∃ r : V → P.Row,
      ((Multiset.tab r).map P.base = Multiset.tab f) ∧
      P.soup.Valid x (Multiset.tab r) ∧ G.Match (onPorts P.sock r) ∧
      Cut G (P.name ∘ f) (P.key ∘ r) s.mesoShrink s.mesoSize ∧
      ∀ m, P.soup.Valid x m → m.map P.base = Multiset.tab f → m = Multiset.tab r := by
  have hn : Function.Injective (P.name ∘ f) := P.name.injective.comp h.inj
  obtain ⟨c,hc,huniq⟩ := P.sep.valid G _ hn
  let r (v : V) : P.Row :=
    ⟨G.env (fun u => (f u, c u)) v, h.woven v, hc v⟩
  have hr : G.Match (onPorts P.sock r) := Map.match_env_of G (fun u => (f u, c u))
  have hb : (Multiset.tab r).map P.base = Multiset.tab f := Multiset.map_tab ..
  refine ⟨r, hb, ?_, hr, P.sep.cut G _ hn c hc, ?_⟩
  · rw [P.soup_valid_iff, hb]
    exact ⟨hchecks, bal_tab.mpr ⟨G, hr⟩⟩
  intro m hm hm'
  obtain ⟨g,rfl,hg⟩ := Multiset.exists_tab_of_map_eq hm'
  obtain ⟨H,hH⟩ := bal_tab.mp ((P.soup_valid_iff ..).mp hm).2
  obtain ⟨he, hw, hc'⟩ := of_match hH hg
  have := h.unique H hw
  subst H
  have hgc (v : V) : P.label (g v) = c v := congrFun (huniq _ hc') v
  congr 1
  funext v
  exact Subtype.ext (by simp only [he, hgc]; rfl)
variable (P)
theorem bijective_flatten (hL : L.Regular) (x : s.Input) :
    Function.Bijective (P.flatten (x := x)) := by
  rw [Function.bijective_iff_existsUnique]
  rintro ⟨m,hm⟩
  obtain ⟨W,_,g,H,rfl,h⟩ := hL _ _ hm
  obtain ⟨r,hb,hv,_,_,hu⟩ := P.lift_neat h hm.toChecks
  exact ⟨⟨_,hv⟩, Subtype.ext hb, fun m' hm' =>
    Subtype.ext (hu _ m'.property (congrArg Subtype.val hm'))⟩
theorem soup_val (hL : L.Regular) (x : s.Input) :
    P.soup.val x = L.val x := by
  simp only [Soup.val, val, P.soup_term]
  exact finsum_comp_equiv (Equiv.ofBijective _ (P.bijective_flatten hL x))
    (f := fun m => L.term m.val)
end CutParams
theorem sum_key_load_le {Y K C : Type} [Finite C] [Fintype K] (m : Multiset Y)
    (key : Y → K) (q : Y → C → ℤ) :
    (∑ k, load (((m.filter fun y => key y = k).map q).sum)) ≤ (m.map (load ∘ q)).sum := by
  refine (Finset.sum_le_sum (fun k _ => load_multiset_sum_le ..)).trans ?_
  simp_rw [sum_filter_post]
  rw [← Multiset.sum_map_sum]
  simp
theorem money_sparse {x : s.Input} {m : Multiset L.R} (hm : L.Inputs x m) :
    (m.map (load ∘ L.money)).sum ≤ s.N * 2 := by
  calc
    _ ≤ (m.map (fun r => if L.mark r then 2 else 0)).sum := by
      apply Multiset.sum_map_le_sum_map
      intro r _
      rw [Function.comp_apply, money]
      split
      · exact (load_add_le ..).trans (Nat.add_le_add (load_postAt_le ..) (load_postAt_le ..))
      · simp [ticket, load_zero]
    _ = (m.filter fun r => L.mark r).card * 2 := by
      rw [← sum_filter_post]
      simp
    _ = _ := by
      rw [← Multiset.card_map L.label, hm, Multiset.card_tab]
      simp [Scale.pid, Scale.N]
namespace CutParams
variable {L} (P : CutParams L) [Finite V] {x : s.Input}
theorem sparsity_le {G : Map V} {r : V → P.Row}
    (hg : G.Match (onPorts P.sock r)) (hconn : G.Preconn)
    (hv : P.soup.Valid x (Multiset.tab r)) :
    P.soup.sparsity (Multiset.tab r) ≤
      (G.cross (P.key ∘ r) + 1) * (1 + Nat.card L.D) +
        (s.N * 2 + G.cross (P.key ∘ r) * 2) := by
  let m := Multiset.tab r
  let g := P.soup.group m
  let q := P.key ∘ r
  let money k := load (((g k).map (L.money ∘ P.base)).sum)
  let socket k := load (((g k).map (socketCharge P.sock)).sum)
  let active (k : P.soup.Key) := if k ∈ Set.range q then 1 + Nat.card L.D else 0
  have hmoney : ∑ k, money k ≤ s.N * 2 := by
    have h := L.money_sparse (flatten_valid hv).inputs
    rw [Multiset.map_map] at h
    exact (sum_key_load_le m P.key (L.money ∘ P.base)).trans h
  have hsocket : ∑ k, socket k ≤ _ := socketCharge_sparse P.key hg
  have hactive : ∑ k, active k ≤ (G.cross q + 1) * (1 + Nat.card L.D) := by
    calc
      _ = Nat.card (Set.range q) * (1 + Nat.card L.D) := by
        unfold active
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        congr 1
        change _ = Nat.card {k // k ∈ Set.range q}
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      _ ≤ _ := Nat.mul_le_mul_right _ (G.card_range_le_cross_add_one hconn _)
  refine le_trans ?_ (Nat.add_le_add hactive (Nat.add_le_add hmoney hsocket))
  rw [Soup.sparsity, finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun k _ => ?_)
  change @ite _ (g k = 0) ?_ 0 1 + load (P.soup.charges (g k)) ≤ _
  split
  next h =>
    rw [h]
    simp [Soup.charges, load_zero]
  next h =>
    obtain ⟨z,hz⟩ := Multiset.exists_mem_of_ne_zero h
    unfold g Soup.group at hz
    simp only [Multiset.mem_filter] at hz
    obtain ⟨hz,hk⟩ := hz
    obtain ⟨v,rfl⟩ := Multiset.mem_tab.mp hz
    have he : active k = 1 + Nat.card L.D := if_pos ⟨v,hk⟩
    rw [he, P.soup_charges, load_sum_elim, load_sum_elim, Multiset.map_map]
    change 1 + (money k + (?_ + socket k)) ≤ _
    calc
      _ ≤ 1 + (money k + (Nat.card L.D + socket k)) :=
        Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.add_le_add (load_le_card _) le_rfl))
      _ = _ := by ac_rfl
theorem sparse_result (hL : L.Regular) (hd : Nat.card L.D ≤ s.B 1)
    {m : Multiset P.Row} (hv : P.soup.Valid x m) :
    P.soup.sparsity m ≤ s.N * s.B (peak-gap) ∧
    ∀ k, (P.soup.group m k).card ≤ s.mesoSize := by
  have raw := flatten_valid hv
  obtain ⟨W, _, f, G, he, h⟩ := hL _ _ raw
  rw [← he] at raw
  obtain ⟨r, _, _, hg, cut, hu⟩ := P.lift_neat h raw.toChecks
  have := hu m hv he.symm
  subst m
  constructor
  · have hsize : Nat.card W ≤ s.loomCap := (Multiset.card_tab f ▸ raw.size)
    have hgap10 : 10 ^ 20 + 10 ≤ gap / 2 := by
      have h1 : 10 ^ 899 ≤ gap / 2 := by
        rw [gap_eq]
        exact le_trans (ten_pow_le_div (a := 900) (b := 1) (c := 899) (by decide))
          (Nat.div_le_div_left (by decide) (by decide))
      have h2 : 10 ^ 20 + 10 ^ 20 ≤ 10 ^ 899 := add_ten_pow_le (by decide) (by decide)
      have h3 : 10 ≤ 10 ^ 20 := (by decide : 10 ≤ 10 ^ 1).trans (ten_pow_le (by decide))
      exact (Nat.add_le_add_left h3 _).trans (h2.trans h1)
    have h950 : 10 ^ 950 + 1000000 ≤ peak := by
      rw [peak_eq]
      have h1 : 1000000 ≤ 10 ^ 950 := (by omega : 1000000 ≤ 10^6).trans (ten_pow_le (by decide))
      exact (Nat.add_le_add le_rfl h1).trans (add_ten_pow_le (a := 950) (b := 950) (c := 1000) (by decide) (by decide))
    have hgap_pk : 3 * gap / 2 ≤ peak := by
      have h1 : 3 * gap ≤ 10 ^ 901 := by rw [gap_eq]; exact mul_ten_pow_le (by decide) (by decide)
      exact (Nat.div_le_self _ _).trans (h1.trans (ten_pow_le_peak (by decide)))
    have h2g : 3 * gap / 2 + gap / 2 ≤ 2 * gap := by clear hsize hgap10 h950 hgap_pk; omega
    have hsub1 : 10 ^ 950 + 1000000 + 1 ≤ peak + 10 ^ 20 + 1 :=
      Nat.add_le_add (h950.trans (Nat.le_add_right _ _)) le_rfl
    have hsub2 : peak + 10 ^ 20 + 1 ≤ 2 * gap + (peak - 3 * gap / 2) := by
      have hg2 : 10 ^ 20 + 1 ≤ gap / 2 := (Nat.add_le_add le_rfl (by decide : 1 ≤ 10)).trans hgap10
      have h1 : peak + (10 ^ 20 + 1) ≤ peak + gap / 2 := Nat.add_le_add le_rfl hg2
      have h2 : peak + gap / 2 = (peak - 3 * gap / 2) + (3 * gap / 2 + gap / 2) := by
        have := Nat.sub_add_cancel hgap_pk
        rw [← Nat.add_assoc, this]
      have h3 : (peak - 3 * gap / 2) + (3 * gap / 2 + gap / 2) ≤ (peak - 3 * gap / 2) + 2 * gap :=
        Nat.add_le_add le_rfl h2g
      rw [Nat.add_assoc]
      exact (h1.trans (h2.le.trans h3)).trans_eq (Nat.add_comm _ _)
    have hc : G.cross (P.key ∘ r) ≤ s.N * s.B (peak - 3*gap/2) := by
      apply (Nat.mul_le_mul_left_iff (show 0 < s.mesoShrink from s.B_pos _)).mp
      refine (cut.bound _ h.sparse).trans ?_
      have ht1 : Nat.card W ≤ s.N * s.B (peak + 10^20) := hsize
      have ht2 : s.mesoSize * (s.N * s.L) ≤ s.N * s.B (10^950 + 1000000) := by
        change s.B (10^950) * (s.N * s.B 1000000) ≤ _
        rw [mul_left_comm, ← s.B_add]
      calc
        Nat.card W + s.mesoSize * (s.N * s.L)
            ≤ s.N * (s.B (peak + 10^20) + s.B (10^950 + 1000000)) := by
              rw [mul_add]; exact Nat.add_le_add ht1 ht2
        _ ≤ s.N * s.B (peak + 10^20 + 1) := Nat.mul_le_mul_left _
              (s.B_add_le le_rfl hsub1)
        _ ≤ s.N * s.B (2 * gap + (peak - 3 * gap / 2)) := Nat.mul_le_mul_left _
              (s.B_mono hsub2)
        _ = s.mesoShrink * (s.N * s.B (peak - 3 * gap / 2)) := by
              rw [s.B_add, mul_left_comm]
    refine (P.sparsity_le hg h.preconn hv).trans ?_
    have hN : 1 ≤ s.N := s.N_pos
    have hB1 : 1 ≤ s.B (peak - 3 * gap / 2) := s.B_pos _
    have h1D : 1 + Nat.card L.D ≤ s.B 2 := by
      have h1 : 1 + Nat.card L.D ≤ 2 * s.B 1 := by
        have hb := s.two_le_B (i := 1) le_rfl; clear hsize hgap10 h950 hgap_pk h2g hsub1 hsub2 hc; omega
      exact h1.trans (by rw [show (2:ℕ) = 1+1 by decide, s.B_add]; exact Nat.mul_le_mul_right _ (s.two_le_B le_rfl))
    have hc1 : G.cross (P.key ∘ r) + 1 ≤ s.N * s.B (peak - 3 * gap / 2 + 1) := by
      calc
        G.cross (P.key ∘ r) + 1 ≤ 2 * (s.N * s.B (peak - 3 * gap / 2)) := by
          have : 1 ≤ s.N * s.B (peak - 3 * gap / 2) := Nat.mul_pos hN hB1; omega
        _ ≤ s.N * (s.B 1 * s.B (peak - 3 * gap / 2)) := by
          rw [mul_left_comm]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (s.two_le_B le_rfl))
        _ = s.N * s.B (peak - 3 * gap / 2 + 1) := by rw [← s.B_add, add_comm 1]
    have hterm1 : (G.cross (P.key ∘ r) + 1) * (1 + Nat.card L.D) ≤
        s.N * s.B (peak - 3 * gap / 2 + 3) := by
      calc
        _ ≤ (s.N * s.B (peak - 3 * gap / 2 + 1)) * s.B 2 := Nat.mul_le_mul hc1 h1D
        _ = s.N * s.B (peak - 3 * gap / 2 + 3) := by rw [mul_assoc, ← s.B_add]
    have hterm2 : s.N * 2 + G.cross (P.key ∘ r) * 2 ≤
        s.N * s.B (peak - 3 * gap / 2 + 2) := by
      have : s.N * 2 + G.cross (P.key ∘ r) * 2 ≤ 4 * (s.N * s.B (peak - 3 * gap / 2)) := by nlinarith
      calc
        _ ≤ 4 * (s.N * s.B (peak - 3 * gap / 2)) := this
        _ ≤ s.N * (s.B 2 * s.B (peak - 3 * gap / 2)) := by
          rw [mul_left_comm]
          have h4 : 4 ≤ s.B 2 := (by decide : 4 ≤ 10 ^ 1).trans (s.lit_le_B (ten_pow_le_horizon (by decide)) (by decide))
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h4)
        _ = s.N * s.B (peak - 3 * gap / 2 + 2) := by rw [← s.B_add, add_comm 2]
    have h4g : 4 ≤ gap / 2 := (by decide : 4 ≤ 10).trans ((Nat.le_add_left 10 _).trans hgap10)
    calc
      (G.cross (P.key ∘ r) + 1) * (1 + Nat.card L.D) + (s.N * 2 + G.cross (P.key ∘ r) * 2)
          ≤ s.N * (s.B (peak - 3 * gap / 2 + 3) + s.B (peak - 3 * gap / 2 + 2)) :=
            (Nat.mul_add s.N _ _).symm ▸ Nat.add_le_add hterm1 hterm2
      _ ≤ s.N * s.B (peak - 3 * gap / 2 + 4) := Nat.mul_le_mul_left _
            (s.B_add_le le_rfl (by exact Nat.add_le_add_left (by decide : 2 ≤ 3) _))
      _ ≤ s.N * s.B (peak - gap) := Nat.mul_le_mul_left _ (s.B_mono (by
            clear hsize hgap10 h950 hsub1 hsub2 hc h1D hc1 hterm1 hterm2; omega))
  · intro k
    simp only [Soup.group, Multiset.filter_tab, Multiset.card_tab]
    exact cut.small k
theorem smallA (hL : L.Regular) (hd : Nat.card L.D ≤ s.B 1) : P.soup.SmallA where
  cap := le_rfl
  sparse _ _ h := (P.sparse_result hL hd h).1
  group _ _ h := (P.sparse_result hL hd h).2
end CutParams
end Loom
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseABus ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {flavor : Flavor} [Working flavor]
open Classical
namespace Scale
variable (s : Scale)
public abbrev headerLen := s.headerCodec.len
public abbrev arity := s.headerLen + s.L*s.n
public def headerBit (h : s.Header) (i : Fin s.headerLen) : Bool :=
  s.headerCodec.val h ((Finite.equivFin _).symm i)
public def early (i : Fin s.headerLen) : Fin s.arity :=
  Fin.castAdd _ i
public abbrev cable (i : Fin s.L) (j : Fin s.n) : Fin s.arity :=
  s.cableTerm s.headerLen i j
public def ask (u : s.Invoc) : Fin s.arity → Bool :=
  Fin.addCases (s.headerBit u.1)
    (fun t => u.2 (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)
@[simp] theorem ask_early (u : s.Invoc) (i : Fin s.headerLen) :
    s.ask u (s.early i) = s.headerBit u.1 i := by
  simp [ask, early]
@[simp] theorem ask_cable (u : s.Invoc) (i : Fin s.L) (j : Fin s.n) :
    s.ask u (s.cable i j) = u.2 i j := by
  rw [ask, cable, cableTerm, Fin.addCases_right, Equiv.symm_apply_apply]
theorem terminal_cases (t : Fin s.arity) :
    (∃ a, t = s.early a) ∨ ∃ i j, t = s.cable i j := by
  refine Fin.addCases (fun a => .inl ⟨a,rfl⟩) (fun b => .inr ?_) t
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective b
  exact ⟨i,j,rfl⟩
theorem ask_inj : Function.Injective s.ask := by
  intro x y h
  apply Prod.ext
  · apply s.headerCodec.inj
    funext i
    obtain ⟨a,rfl⟩ := (Finite.equivFin _).symm.surjective i
    exact (s.ask_early x a).symm.trans ((congrFun h (s.early a)).trans (s.ask_early y a))
  · funext i j
    simpa using congrFun h (s.cable i j)
public abbrev Call := s.Pin × s.Wiring
public def header (x : s.Input) (c : s.Call) (p : s.pid) : s.Header :=
  (p, x p, c.1)
public def invoke (x : s.Input) (c : s.Call) (p : s.pid) : s.Invoc :=
  (s.header x c p, c.2.val p)
public def query (x : s.Input) (c : s.Call) (p : s.pid) : Fin s.arity → Bool :=
  s.ask (s.invoke x c p)
public def origin : s.pid := fun _ => false
theorem query_inj (x : s.Input) : Function.Injective (s.query x) := by
  intro c d h
  have h' (p : s.pid) : s.invoke x c p = s.invoke x d p := s.ask_inj (congrFun h p)
  apply Prod.ext
  · exact congrArg (fun u => u.1.2.2) (h' s.origin)
  · exact Subtype.ext (funext fun p => congrArg Prod.snd (h' p))
public def shift (i : s.Pin) : ℤ := -(i.val : ℤ)
theorem shift_nonpos (i : s.Pin) : s.shift i ≤ 0 := by simp [shift]
end Scale
public structure Bus (s : Scale) where
  D : Type
  [finite : Finite D]
  kit : Kit s.arity D
  gate : CostGate D
namespace Bus
public noncomputable instance _inst_5dc1_finite_1 : ∀ {s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus s), Finite.{1} self.D := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.finite
variable {s : Scale} (B : Bus s)
public abbrev Record := s.Header × B.kit.R
public def root : Fin s.arity := ⟨0,B.kit.pos⟩
public def marked (t : B.kit.R) : Bool :=
  decide (B.kit.terminal t = some B.root)
theorem marked_iff (t : B.kit.R) : B.marked t = true ↔ B.kit.terminal t = some B.root :=
  decide_eq_true_iff
public def bonus {α : Type} [Zero α] (f : s.Pin → α) (r : B.Record) : α :=
  if B.marked r.2 ∧ r.1.1 = s.origin then f r.1.2.2 else 0
public def offset (i : s.Pin) (d : B.D) :=
  B.gate.slope d * s.shift i - B.gate.limit d
public def Preamble (r : B.Record) : Prop :=
  ∀ a, B.kit.terminal r.2 = some (s.early a) → B.kit.bit r.2 = s.headerBit r.1 a
public def Slot (d : Dart B.kit.R) (i : Fin s.L) (j : Fin s.n) : Prop :=
  B.kit.terminal d.1 = some (s.cable i j) ∧ d.2 = 0
public def Fits (d d' : Dart B.kit.R) : Prop :=
  B.kit.sock d'.1 d'.2 = (B.kit.sock d.1 d.2).swap
public def Internal (d d' : Dart B.kit.R) : Prop :=
  (¬∃ i j, B.Slot d i j) ∧ B.Fits d d'
public def Bridge (d d' : Dart B.kit.R) (i : Fin s.L) : Prop :=
  (∃ j, B.Slot d i j ∧ B.Slot d' i j.rev) ∧
    B.kit.bit d.1 = B.kit.bit d'.1 ∧ B.Fits d d
public abbrev forget (d : Dart B.Record) : Dart B.kit.R := (d.1.2, d.2)
public def Linked (d d' : Dart B.Record) : Prop :=
  (B.Internal (B.forget d) (B.forget d') ∧ d'.1.1 = d.1.1) ∨
    ∃ i, B.Bridge (B.forget d) (B.forget d') i ∧
      d'.1.1.1 = s.neighbor d.1.1.1 i ∧
      d'.1.1.2.2 = d.1.1.2.2
public abbrev loom : Loom s where
  R := B.Record
  test e := B.Preamble e.self ∧ ∀ u, B.Linked (e.self,u) (e.nbr u)
  mark r := B.marked r.2
  label r := (r.1.1, r.1.2.1)
  D := B.D
  charge r := B.kit.charge r.2 + B.bonus B.offset r
  exp r := B.bonus s.shift r + B.kit.charge r.2 B.gate.τ
  weight r := B.kit.wt r.2
  weight_bound _ := B.kit.cheap _
public abbrev Deal (x : s.Input) :=
  Σ c : s.Call, ∀ p, B.kit.Cfg (s.query x c p)
variable {x : s.Input}
public def records (t : B.Deal x) : Multiset B.Record :=
  ∑ p, (t.2 p).rows.map (Prod.mk (s.header x t.1 p))
public def cost (t : B.Deal x) :=
  ∑ p, B.kit.cost (t.2 p).rows
public def Accepted (t : B.Deal x) : Prop :=
  B.gate.Accept (s.shift t.1.1) (B.cost t)
public def exponent (t : B.Deal x) :=
  B.gate.exponent (s.shift t.1.1) (B.cost t)
public def Bounded : Prop :=
  ∀ x (t : B.Deal x), B.Accepted t →
    (∑ p, (t.2 p).rows.card) ≤ s.loomCap ∧
    -(s.D : ℤ) ≤ B.exponent t ∧ B.exponent t ≤ 0
private theorem mmap_sum {I A C : Type} (S : Finset I) (m : I → Multiset A) (f : A → C) :
    (∑ i ∈ S, m i).map f = ∑ i ∈ S, (m i).map f :=
  map_sum (Multiset.mapAddMonoidHom f) _ _
private theorem filter_sum {I A : Type} (S : Finset I) (m : I → Multiset A)
    (p : A → Prop) [DecidablePred p] :
    (∑ i ∈ S, m i).filter p = ∑ i ∈ S, (m i).filter p := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => rw [Finset.sum_insert h, Finset.sum_insert h, Multiset.filter_add, ih]
theorem records_rows (t : B.Deal x) (p : s.pid) :
    ((B.records t).filter fun r => r.1.1 = p).map Prod.snd = (t.2 p).rows := by
  rw [records, filter_sum, Finset.sum_eq_single_of_mem p (Finset.mem_univ _)]
  · rw [Multiset.filter_map, Multiset.map_map]
    simp [Function.comp_def, Scale.header]
  · intro q _ h
    rw [Multiset.filter_map]
    simp [Function.comp_def, Scale.header, h]
theorem records_inj (x : s.Input) : Function.Injective (B.records (x := x)) := by
  intro t t' h
  have he (p) : (t.2 p).rows = (t'.2 p).rows := by
    rw [← B.records_rows, ← B.records_rows, h]
  have hcall : t.1 = t'.1 := by
    apply s.query_inj x
    funext p
    have h₁ := (t.2 p).valid
    have h₂ := (t'.2 p).valid
    rw [← he] at h₂
    have hne : (t.2 p).rows ≠ 0 := by
      intro h0
      simpa [h0, Knit.roots] using h₁.roots
    exact (Knit.existsUnique_valid h₁.bal h₁.roots.le hne).unique h₁ h₂
  rcases t with ⟨c,u⟩
  rcases t' with ⟨c',u'⟩
  change c = c' at hcall
  subst c'
  exact congrArg (Sigma.mk c) (funext fun p => Knit.Cfg.ext _ (he p))
theorem card_marked (m : Multiset B.kit.R) :
    (m.filter fun t => B.marked t).card = B.kit.roots m := by
  rw [Knit.roots, Multiset.count_map]
  exact congrArg _ (Multiset.filter_congr (fun t _ => (B.marked_iff t).trans eq_comm))
theorem marks (t : B.Deal x) {A : Type} (f : s.Header → A) :
    ((B.records t).filter fun r => B.marked r.2).map (fun r => f r.1) =
      Multiset.tab fun p => f (s.header x t.1 p) := by
  rw [records, filter_sum, mmap_sum, Multiset.tab_eq_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Multiset.filter_map, Multiset.map_map]
  change (((t.2 p).rows.filter fun r => B.marked r).map (fun _ => f (s.header x t.1 p))) = _
  simp [B.card_marked, (t.2 p).valid.roots]
theorem sum_bonus (t : B.Deal x) {A : Type} [AddCommMonoid A] (f : s.Pin → A) :
    ((B.records t).map (B.bonus f)).sum = f t.1.1 := by
  let g (h : s.Header) := if h.1 = s.origin then f h.2.2 else 0
  have : B.bonus f = (fun r => if B.marked r.2 then g r.1 else 0) := by
    funext r
    simp [bonus, g, ite_and]
  rw [this, ← sum_filter_post, B.marks, Multiset.sum_tab]
  simp [g, Scale.header]
theorem inputs (t : B.Deal x) : B.loom.Inputs x (B.records t) :=
  B.marks t (fun h => (h.1,h.2.1))
theorem sum_cost (t : B.Deal x) :
    ((B.records t).map (fun r => B.kit.charge r.2)).sum = B.cost t := by
  simp only [records, mmap_sum, Multiset.sum_sum, Multiset.map_map]
  rfl
theorem sum_exp (t : B.Deal x) :
    ((B.records t).map B.loom.exp).sum = B.exponent t := by
  simp only [loom]
  rw [Multiset.sum_map_add, B.sum_bonus, exponent, CostGate.exponent, ← B.sum_cost,
    Pi.multiset_sum_apply, Multiset.map_map]
  rfl
theorem accepted_iff (t : B.Deal x) :
    B.Accepted t ↔ ∀ d, ((B.records t).map B.loom.charge).sum d ≤ 0 := by
  simp only [Accepted, CostGate.Accept, loom]
  rw [Multiset.sum_map_add, B.sum_bonus, B.sum_cost]
  simp only [Pi.add_apply, offset, ← add_sub_assoc, sub_nonpos]
theorem checks_iff (hb : B.Bounded) (t : B.Deal x) :
    B.loom.Checks x (B.records t) ↔ B.Accepted t := by
  refine ⟨fun h => (B.accepted_iff _).mpr h.charges, fun h => ?_⟩
  obtain ⟨size,lo,hi⟩ := hb _ _ h
  rw [← B.sum_exp] at lo hi
  exact ⟨B.inputs t, (B.accepted_iff _).mp h, by simpa [records, Multiset.card_sum], lo, hi⟩
public structure Correct : Prop where
  neat (x : s.Input) (t : B.Deal x) :
    ∃ (V : Type) (_ : Finite V) (f : V → B.Record) (G : Map V),
      Multiset.tab f = B.records t ∧ B.loom.Neat G f
  extract (x : s.Input) (m : Multiset B.Record) :
    B.loom.Valid x m → ∃ t : B.Deal x, B.records t = m
theorem regular (h : B.Correct) : B.loom.Regular := by
  intro x m hm
  obtain ⟨t,rfl⟩ := h.extract _ _ hm
  exact h.neat x t
theorem valid_iff (hb : B.Bounded) (h : B.Correct) (t : B.Deal x) :
    B.loom.Valid x (B.records t) ↔ B.Accepted t := by
  rw [← B.checks_iff hb]
  obtain ⟨V,_,f,G,hf,hg⟩ := h.neat x t
  exact ⟨Loom.Valid.toChecks, fun hc => ⟨hc, V, _, f, G, hf, hg.woven⟩⟩
theorem records_term (t : B.Deal x) :
    B.loom.term (B.records t) = cash (B.exponent t) *
      ((∏ p, B.kit.weight (t.2 p).rows : ℤ) : ℝ) := by
  rw [Loom.term, B.sum_exp, records, mmap_sum]
  simp only [Multiset.prod_sum, Multiset.map_map]
  rfl
theorem loom_val (hb : B.Bounded) (h : B.Correct) (x : s.Input) :
    B.loom.val x = ∑ c : s.Call,
      bundleValue (fun _ => B.kit) B.gate (s.query x c) (s.shift c.1) := by
  let g (t : {t : B.Deal x // B.Accepted t}) : B.loom.Config x :=
    ⟨B.records t.1, (B.valid_iff hb h _).mpr t.2⟩
  have hg : Function.Bijective g := by
    constructor
    · exact fun _ _ e => Subtype.ext (B.records_inj x (congrArg Subtype.val e))
    · rintro ⟨m,hm⟩
      obtain ⟨t,rfl⟩ := h.extract _ _ hm
      exact ⟨⟨t,(B.valid_iff hb h _).mp hm⟩, rfl⟩
  rw [Loom.val, ← finsum_comp_equiv (Equiv.ofBijective _ hg), finsum_eq_sum_of_fintype]
  calc
    _ = ∑ t : B.Deal x, if B.Accepted t then B.loom.term (B.records t) else 0 := by
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype _ (by simp) (fun t => B.loom.term (B.records t))).symm
    _ = _ := by
      simp_rw [B.records_term]
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro c _
      unfold bundleValue
      apply Finset.sum_congr
      · ext; simp
      · intros; rfl
end Bus
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseASpeed ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {flavor : Flavor} [Working flavor]
open Codec
public abbrev Scale.loomBudget (s : Scale) := s.B (10^20)
namespace Loom
variable {s : Scale}
public structure Fast (L : Loom s) (row : Codec L.R) : Prop where
  dim : Nat.card L.D ≤ s.B 1
  row_fast : row.Fast (s.mesoWidth) (s.loomBudget)
  test : Test (s.mesoWidth) row.env.src (s.loomBudget) L.test
  mark : Bit (s.mesoWidth) row.src (s.loomBudget) L.mark
  label : (Soup.inputCodec s).Easy (s.mesoWidth) row.src (s.loomBudget) L.label
  weight : Digits (s.mesoWidth) row.src (s.loomBudget) L.weight
  exp : Digits (s.mesoWidth) row.src (s.loomBudget) L.exp
  exp_small (r) : (L.exp r).natAbs ≤ 2^(s.loomBudget)
  charge (d) : Digits (s.mesoWidth) row.src (s.loomBudget) (fun r => L.charge r d)
  charge_small (r d) : (L.charge r d).natAbs ≤ 2^(s.loomBudget)
variable {L : Loom s} {row : Codec L.R}
private theorem row_fast (h : L.Fast row) (P : L.CutParams)
    (hn : ∀ {σ : Type} {S : Signals σ} {f : σ → L.R}, row.Easy (s.mesoWidth) S 0 f →
      ((Codec.fin s.mesoNames)).Easy (s.mesoWidth) S 0 (fun i => P.name (f i))) :
    (((row.prod P.sep.codec).env).subtype P.good).Fast (s.mesoWidth) (s.B (10^200)) := by
  let σ := Env P.Color
  let src := (row.prod P.sep.codec).env.src
  have self : (row.prod P.sep.codec).env.Easy (s.mesoWidth) src 0 id := .id _
  have first : row.env.Easy (s.mesoWidth) src 0 (fun e : σ => e.map Prod.fst) :=
    easy_env_iff.mpr ⟨self.self.fst, fun i => (self.nbr i).fst.fst.prod (self.nbr i).snd⟩
  have second : (((Codec.fin s.mesoNames)).prod P.sep.codec).env.Easy (s.mesoWidth) src 0
      (fun e : σ => e.map fun p => (P.name p.1,p.2)) :=
    easy_env_iff.mpr ⟨(hn self.self.fst).prod self.self.snd, fun i =>
      ((hn (self.nbr i).fst.fst).prod (self.nbr i).fst.snd).prod (self.nbr i).snd⟩
  have t := (h.test.comp first).and (P.sep.test_easy.comp second)
  exact (((h.row_fast.prod P.sep.fast).env).subtype t).mono (by
    simp only [Nat.mul_zero, Nat.zero_add]
    have hr := h.row_fast.len_le
    have hsp := P.sep.fast.len_le
    have h2 : (s.loomBudget) ≤ s.B (10^100) := s.B_mono (ten_pow_le (by decide))
    have hmb : s.mesoBudget = s.B (10^100) := rfl
    have hp : 1 ≤ s.B (10^100) := s.B_pos (10^100)
    calc
      5 * ((s.loomBudget) + s.mesoBudget + 1) + 24 + ((s.loomBudget) + s.mesoBudget + 1) + 1 ≤ 45 * s.B (10^100) := by omega
      _ ≤ s.B (10^200) := s.mul_B_le_ten ((by decide : 45 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide))
private theorem ticket_easy {σ : Type} {S : Signals σ} {b : σ → Bool} {a : σ → s.pid × Bool}
    (hb : Bit (s.mesoWidth) S (s.loomBudget) b) (ha : (Soup.inputCodec s).Easy (s.mesoWidth) S (s.loomBudget) a)
    (v : Bool → ℤ) (hv : ∀ i, (v i).natAbs ≤ 1) :
    ((bool.prod (Soup.inputCodec s))).Emits (s.mesoWidth) S ((s.loomBudget)+1+((s.loomBudget)+1)) (fun x => ticket (v (b x)) (a x)) := by
  have key (p : Bool) : ((bool.prod (Soup.inputCodec s))).Easy (s.mesoWidth) S ((s.loomBudget)+1) (fun x => (p,a x)) :=
    Easy.prod (.const _) (ha.mono (Nat.le_succ _))
  have bound (i) : (v i).natAbs ≤ 2^((s.loomBudget)+1) := (hv i).trans (Nat.one_le_pow _ _ (by decide))
  exact Emits.add
    (.single (key true) (fun i => hb.map (fun j => (v j).testBit i))
      (fun x => bound _) (Nat.zero_lt_succ _))
    (.single (key false) (fun i => hb.map (fun j => (-v j).testBit i))
      (fun x => by simpa using bound (b x)) (Nat.zero_lt_succ _))
private theorem tiny_fast (h : L.Fast row) : (tiny L.D).Fast (s.mesoWidth) (s.loomBudget) := by
  have len : (tiny L.D).len ≤ s.B 1 := by
    rw [len_tiny, Nat.clog_le_iff_le_pow (by decide)]
    exact h.dim.trans Nat.lt_two_pow_self.le
  exact (fast_short (len.trans ((s.B_mono (by decide : 1 ≤ 1000)).trans
    (le_max_right ..)))).mono (by
      have h1 : (tiny L.D).len + 1 ≤ s.B 2 :=
        (Nat.add_le_add len le_rfl).trans (s.B_add_lit_le ((by decide : 1 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) le_rfl)
      have h2 : s.B 2 ≤ s.B (10^20) := s.B_mono (le_trans (by decide : 2 ≤ 10^1) (ten_pow_le (by decide)))
      exact h1.trans h2)
private theorem fastA (h : L.Fast row) (P : L.CutParams)
    (hn : ∀ {σ : Type} {S : Signals σ} {f : σ → L.R}, row.Easy (s.mesoWidth) S 0 f →
      ((Codec.fin s.mesoNames)).Easy (s.mesoWidth) S 0 (fun i => P.name (f i))) :
    P.soup.FastA := by
  let color := row.prod P.sep.codec
  let dart := color.prod port
  let rowC := color.env.subtype P.good
  let coord := ((bool.prod (Soup.inputCodec s))).sum ((tiny L.D).sum (dart.prod dart))
  have rk : row.len * 0 + (s.loomBudget) ≤ (s.loomBudget) := by rw [Nat.mul_zero, Nat.zero_add]
  have kc : (s.loomBudget) ≤ (s.B (10^200)) := s.B_mono (ten_pow_le (by decide))
  have input : rowC.Easy (s.mesoWidth) rowC.src 0 id := .id _
  have self : color.env.Easy (s.mesoWidth) rowC.src 0 (fun r : P.Row => r.val) := input.val
  have base : row.Easy (s.mesoWidth) rowC.src 0 P.base := self.self.fst
  refine ⟨{
    row := rowC
    key := (Codec.fin s.mesoNames)
    coord := coord
    row_fast := row_fast h P hn
    key_fast := ?_
    coord_fast := ?_
    key_easy := (P.sep.key_easy.comp self.self.snd).mono (by
      rw [Nat.mul_zero, Nat.zero_add]; exact s.B_mono (ten_pow_le (by decide)))
    threshold_easy := .const false
    weight_easy := (h.weight.comp base).mono (rk.trans kc)
    exp_small := fun r => (h.exp_small _).trans (Nat.pow_le_pow_right (by decide) kc)
    exp_easy := (h.exp.comp base).mono (rk.trans kc)
    charge_emits := ?_
    ext_emits := ?_
  }⟩
  · have clog : Nat.clog 2 s.mesoNames ≤ s.loomBudget :=
      (Nat.clog_le_iff_le_pow (by decide)).mpr le_rfl
    refine (fast_fin _).mono ?_
    have hk1 : 1 ≤ (s.loomBudget) := s.B_pos (10^20)
    calc
      (Nat.clog 2 s.mesoNames + 3) * 3 ≤ ((s.loomBudget) + 3) * 3 := by omega
      _ ≤ 12 * (s.loomBudget) := by omega
      _ ≤ (s.B (10^200)) := s.mul_B_le_ten ((by decide : 12 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide)
  · have r : ((bool.prod (Soup.inputCodec s))).Fast (s.mesoWidth) (s.loomBudget) :=
      (fast_bool.prod ((fast_word _).prod fast_bool)).mono (by
        rw [Nat.card_fin]
        have hL : s.L ≤ s.B (10^10) := s.L_le_B_ten (by decide)
        calc
          1 + (s.L + 1 + 1) + 1 ≤ 5 * s.B (10^10) := by have := s.B_pos (10^10); omega
          _ ≤ s.B (10^20) := s.mul_B_le_ten ((by decide : 5 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
    have d := (h.row_fast.prod P.sep.fast).prod fast_port
    refine (r.sum ((tiny_fast h).sum (d.prod d))).mono ?_
    have hmb : s.mesoBudget = s.B (10^100) := rfl
    have hk100 : (s.loomBudget) ≤ s.B (10^100) := s.B_mono (ten_pow_le (by decide))
    have hp100 : 1 ≤ s.B (10^100) := s.B_pos _
    calc
      3 * ((s.loomBudget) + (3 * ((s.loomBudget) + ((s.loomBudget) + s.B (10^100) + 1 + 3 + 1 + ((s.loomBudget) + s.B (10^100) + 1 + 3 + 1) + 1)) + 5)) + 5
          ≤ 200 * s.B (10^100) := by omega
      _ ≤ (s.B (10^200)) := s.mul_B_le_ten ((by decide : 200 ≤ 10^3).trans (ten_pow_le_horizon (by decide))) (by decide)
  · let := Fintype.ofFinite L.D
    have m := ticket_easy ((h.mark.comp base).mono rk) ((h.label.comp base).mono rk)
      (fun b => if b then 1 else 0) (by decide)
    have c : (tiny L.D).Emits (s.mesoWidth) rowC.src (s.loomBudget) (fun r => L.charge (P.base r)) :=
      Emits.dense (fun d => ((h.charge d).comp base).mono rk)
        (fun r d => h.charge_small _ _) (by
          rw [← Nat.card_eq_fintype_card]
          exact h.dim.trans (s.B_mono (ten_pow_pos 20)))
    have p (i) : (dart.prod dart).Easy (s.mesoWidth) rowC.src 1 (fun r => P.sock r i) :=
      ((self.self.prod (.const i)).prod (self.nbr i)).mono (by decide)
    refine (m.sumElim (c.sumElim (emits_socketCharge p le_rfl))).mono ?_
    have h1 : 1 ≤ (s.loomBudget) := s.B_pos _
    calc
      ((s.loomBudget) + 1 + ((s.loomBudget) + 1)) + ((s.loomBudget) + 4 * (1 + 1)) ≤ 15 * (s.loomBudget) := by omega
      _ ≤ (s.B (10^200)) := s.mul_B_le_ten ((by decide : 15 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide)
  · exact ((ticket_easy (.const true) (.id _) (fun _ => -1) (by decide)).inl _).mono (by
      have h1 : 1 ≤ (s.loomBudget) := s.B_pos _
      calc
        (s.loomBudget) + 1 + ((s.loomBudget) + 1) ≤ 4 * (s.loomBudget) := by omega
        _ ≤ (s.B (10^200)) := s.mul_B_le_ten ((by decide : 4 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
theorem exists_soup [HasMeso] (h : L.Fast row) (hr : L.Regular) :
    ∃ A : Soup s, A.SmallA ∧ A.FastA ∧ ∀ x, A.val x = L.val x := by
  have hm : 2^row.len ≤ s.mesoNames :=
    Nat.pow_le_pow_right (by decide) h.row_fast.len_le
  obtain ⟨sep⟩ := HasMeso.scheme s
  let P : L.CutParams := ⟨sep, row.embedFin hm⟩
  exact ⟨P.soup, P.smallA hr h.dim, fastA h P ((easy_embedFin_iff hm).mpr), P.soup_val hr⟩
end Loom
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseALoomHost ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Bus
variable {s : Scale}
public structure Small (B : Bus s) : Prop where
  dim : Nat.card B.D ≤ s.B 1
  rows : Nat.card B.kit.R ≤ 2^(s.B 200)
  charge (r : B.kit.R) (d : B.D) : |B.kit.charge r d| ≤ 2^(s.B 1)
  slope (d : B.D) : |B.gate.slope d| ≤ 1
  limit (d : B.D) : |B.gate.limit d| ≤ s.D
variable {B : Bus s}
open Codec
public abbrev recordCodec (B : Bus s) : Codec B.Record :=
  s.headerCodec.prod (tiny _)
namespace Small
theorem tile_len (h : B.Small) : (tiny B.kit.R).len ≤ s.B 200 := by
  rw [len_tiny, Nat.clog_le_iff_le_pow (by decide)]
  exact h.rows
theorem narrow (h : B.Small) : (tiny B.kit.R).len ≤ max 4 (s.mesoWidth) :=
  le_trans (h.tile_len.trans (s.B_mono (by omega : 200 ≤ 1000))) (le_max_right _ (s.mesoWidth))
variable {σ : Type} {S : Signals σ}
theorem preamble (h : B.Small) {r : σ → B.Record} (hr : B.recordCodec.Easy (s.mesoWidth) S 0 r) :
    Test (s.mesoWidth) S (s.B (10^9)) (fun x => B.Preamble (r x)) := by
  have first (a) : Bit (s.mesoWidth) S 0 (fun x => s.headerBit (r x).1 a) := hr.fst _
  let check (a) := (hr.snd.gate_test h.narrow (fun t => B.kit.terminal t = some (s.early a))).imp
    ((hr.snd.gate h.narrow B.kit.bit).eq (first a))
  have hl : s.headerLen ≤ 3*s.L+2 := s.header_len
  exact (Test.all check).mono (by
    rw [Nat.card_fin, Nat.mul_zero]
    have hL : s.L ≤ s.B (10^8) := s.L_le_B_ten (by decide)
    have h1 : 1 ≤ s.B (10^8) := s.B_pos (10^8)
    calc
      s.headerLen * (0 + 1 + (0 + 1 + 0 + 1) + 1 + 1) ≤ 30 * s.B (10^8) := by omega
      _ ≤ s.B (10^9) := s.mul_B_le_ten ((by decide : 30 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide))
theorem link (h : B.Small) {d d' : σ → Dart B.Record}
    (hd : (B.recordCodec.prod port).Easy (s.mesoWidth) S 0 d)
    (hd' : (B.recordCodec.prod port).Easy (s.mesoWidth) S 0 d') :
    Test (s.mesoWidth) S (s.B (10^10)) (fun x => B.Linked (d x) (d' x)) := by
  have tiles := (hd.fst.snd.prod hd.snd).prod (hd'.fst.snd.prod hd'.snd)
  have hr := hd.fst.fst
  have hr' := hd'.fst.fst
  have gate (p : Dart B.kit.R × Dart B.kit.R → Prop) :
      Test (s.mesoWidth) S 1 (fun x => p (B.forget (d x), B.forget (d' x))) :=
    (tiles.gate_test (by
      apply le_trans _ (le_max_right _ _)
      simp only [len_prod, len_port]
      change (tiny B.kit.R).len + 2 + ((tiny B.kit.R).len + 2) ≤ (s.mesoWidth)
      have ht := h.tile_len
      have h1 := s.B_pos 200
      calc
        _ ≤ 6 * s.B 200 := by omega
        _ ≤ s.B 1 * s.B 200 := Nat.mul_le_mul_right _
          (s.lit_le_B ((by decide : 6 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) le_rfl)
        _ = s.B 201 := (s.B_add 1 200).symm
        _ ≤ s.B 1000 := s.B_mono (by omega)) p).mono (by simp)
  have outer (i) :=
    (gate (fun a => B.Bridge a.1 a.2 i)).and
      ((hr'.fst.eq (s.easy_neighbor hr.fst i)).and (hr'.snd.snd.eq hr.snd.snd))
  have inner := (gate (fun a => B.Internal a.1 a.2)).and (hr'.eq hr)
  exact (inner.or (Test.ex outer)).mono (by
    rw [Nat.card_fin]
    have hL : s.L ≤ s.B (10^7) := s.L_le_B_ten (by decide)
    have hp := s.pid_len.le.trans hL
    have hn := s.pin_len.trans (by omega : 2 * s.L + 1 ≤ 2 * s.B (10^7) + 1)
    have hh := s.header_len.trans (by omega : 3 * s.L + 2 ≤ 3 * s.B (10^7) + 2)
    have h1 := s.B_pos (10^7)
    have hmul : s.B (10^7) * s.B (10^7) ≤ s.B (10^8) := s.B_mul_B_le_ten (by decide) (by decide)
    have h78 : s.B (10^7) ≤ s.B (10^8) := s.B_mono (ten_pow_le (by decide))
    have h8 := s.B_pos (10^8)
    nlinarith [s.mul_B_le_ten (m := 100) (a := 8) (c := 10)
      ((by omega : 100 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide)])
theorem test (h : B.Small) :
    Test (s.mesoWidth) B.recordCodec.env.src (s.loomBudget) B.loom.test := by
  have hr : B.recordCodec.env.Easy (s.mesoWidth) B.recordCodec.env.src 0 id := .id _
  exact ((h.preamble hr.self).and
    (Test.all fun i => h.link (hr.self.prod (.const i)) (hr.nbr i))).mono (by
      rw [Nat.card_fin]
      have h1 : (s.B (10^9)) ≤ (s.B (10^10)) := s.B_mono (ten_pow_le (by decide))
      have hpos := s.B_pos (10^10)
      calc
        _ ≤ 10 * (s.B (10^10)) := by omega
        _ ≤ s.B (10^20) := s.mul_B_le_ten ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
theorem pin_bound (i : s.Pin) : (i.val : ℤ).natAbs ≤ s.D := by
  simpa using Nat.le_of_lt_succ i.isLt
theorem step_bound (h : B.Small) (i : s.Pin) (d : B.D) :
    (B.gate.slope d * s.shift i).natAbs ≤ s.D := by
  rw [Int.natAbs_mul, Scale.shift, Int.natAbs_neg]
  have h₁ : (B.gate.slope d).natAbs ≤ 1 := by
    apply Int.ofNat_le.mp; simpa using h.slope d
  exact (Nat.mul_le_mul h₁ (pin_bound i)).trans_eq (Nat.one_mul _)
theorem offset_bound (h : B.Small) (i : s.Pin) (d : B.D) :
    (B.offset i d).natAbs ≤ s.D + s.D := by
  have h₂ : (B.gate.limit d).natAbs ≤ s.D := by
    apply Int.ofNat_le.mp; simpa using h.limit d
  exact (Int.natAbs_sub_le ..).trans (Nat.add_le_add (h.step_bound i d) h₂)
theorem charge_tile (h : B.Small) (t : B.kit.R) (d : B.D) :
    (B.kit.charge t d).natAbs ≤ 2^(s.B 1) := by
  have : ((B.kit.charge t d).natAbs : ℤ) ≤ ((2^(s.B 1) : ℕ) : ℤ) := by
    simpa using h.charge t d
  exact Int.ofNat_le.mp this
theorem exp_bound (h : B.Small) (r : B.Record) :
    (B.loom.exp r).natAbs ≤ 2^(s.B (10^9)) := by
  have hs : (B.bonus s.shift r).natAbs ≤ s.D := by
    rw [bonus]
    split
    · rw [Scale.shift, Int.natAbs_neg]
      exact pin_bound _
    · exact Nat.zero_le _
  have hD_le : s.D ≤ 2 ^ (s.B (10^8)) := by
    rw [Scale.D_eq_two_pow]
    exact Nat.pow_le_pow_right (by decide) (by
      calc
        2 * s.B 1000000 ≤ s.B 1 * s.B 1000000 := Nat.mul_le_mul_right _ (s.two_le_B le_rfl)
        _ = s.B 1000001 := (s.B_add 1 1000000).symm
        _ ≤ s.B (10^8) := s.B_mono (le_trans (by omega : 1000001 ≤ 10^7) (ten_pow_le (by decide))))
  have hB1_le : s.B 1 ≤ s.B (10^8) := s.B_mono (ten_pow_pos 8)
  have h2D : s.D + s.D + 2 ^ s.B 1 ≤ 2 ^ (s.B (10^9)) := by
    calc
      s.D + s.D + 2 ^ s.B 1 ≤ 3 * 2 ^ s.B (10^8) := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hB1_le; omega
      _ ≤ 2 ^ (s.B (10^8) + 2) := by rw [pow_add]; nlinarith
      _ ≤ 2 ^ (s.B (10^9)) := Nat.pow_le_pow_right (by decide) (s.B_add_lit_le ((by decide : 2 ≤ 10^1).trans (ten_pow_le_horizon (by decide)))
        (by have := add_ten_pow_le (a := 8) (b := 8) (c := 9) (by decide) (by decide); have := ten_pow_pos 8; omega))
  exact (Int.natAbs_add_le ..).trans
    ((Nat.add_le_add hs (h.charge_tile ..)).trans (by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hB1_le
      omega))
theorem charge_bound (h : B.Small) (r : B.Record) (d : B.D) :
    (B.loom.charge r d).natAbs ≤ 2^(s.B (10^9)) := by
  have hs : (B.bonus B.offset r d).natAbs ≤ s.D+s.D := by
    rw [bonus]
    split
    · exact h.offset_bound ..
    · exact Nat.zero_le _
  have hD_le : s.D ≤ 2 ^ (s.B (10^8)) := by
    rw [Scale.D_eq_two_pow]
    exact Nat.pow_le_pow_right (by decide) (by
      calc
        2 * s.B 1000000 ≤ s.B 1 * s.B 1000000 := Nat.mul_le_mul_right _ (s.two_le_B le_rfl)
        _ = s.B 1000001 := (s.B_add 1 1000000).symm
        _ ≤ s.B (10^8) := s.B_mono (le_trans (by omega : 1000001 ≤ 10^7) (ten_pow_le (by decide))))
  have hB1_le : s.B 1 ≤ s.B (10^8) := s.B_mono (ten_pow_pos 8)
  exact (Int.natAbs_add_le ..).trans
    ((Nat.add_le_add (h.charge_tile ..) hs).trans (by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hB1_le
      calc
        2 ^ s.B 1 + (s.D + s.D) ≤ 3 * 2 ^ s.B (10^8) := by omega
        _ ≤ 2 ^ (s.B (10^8) + 2) := by rw [pow_add]; nlinarith
        _ ≤ 2 ^ (s.B (10^9)) := Nat.pow_le_pow_right (by decide) (s.B_add_lit_le ((by decide : 2 ≤ 10^1).trans (ten_pow_le_horizon (by decide)))
          (by have := add_ten_pow_le (a := 8) (b := 8) (c := 9) (by decide) (by decide); have := ten_pow_pos 8; omega))))
theorem fast (h : B.Small) : B.loom.Fast B.recordCodec := by
  let src := B.recordCodec.src
  have r : B.recordCodec.Easy (s.mesoWidth) src 0 id := .id _
  have hD_le : s.D ≤ 2 ^ (s.B (10^9)) := by
    rw [Scale.D_eq_two_pow]
    exact Nat.pow_le_pow_right (by decide) (by
      calc
        2 * s.B 1000000 ≤ s.B 1 * s.B 1000000 := Nat.mul_le_mul_right _ (s.two_le_B le_rfl)
        _ = s.B 1000001 := (s.B_add 1 1000000).symm
        _ ≤ (s.B (10^9)) := s.B_mono (le_trans (by omega : 1000001 ≤ 10^7) (ten_pow_le (by decide))))
  have h2D_le : s.D + s.D ≤ 2 ^ (s.B (10^9)) := by
    have hD8 : s.D ≤ 2 ^ s.B (10^8) := by
      rw [Scale.D_eq_two_pow]
      exact Nat.pow_le_pow_right (by decide) (by
        calc
          2 * s.B 1000000 ≤ s.B 1 * s.B 1000000 := Nat.mul_le_mul_right _ (s.two_le_B le_rfl)
          _ = s.B 1000001 := (s.B_add 1 1000000).symm
          _ ≤ s.B (10^8) := s.B_mono (le_trans (by omega : 1000001 ≤ 10^7) (ten_pow_le (by decide))))
    calc
      s.D + s.D ≤ 2 * 2 ^ s.B (10^8) := by omega
      _ = 2 ^ (s.B (10^8) + 1) := (pow_succ' ..).symm
      _ ≤ 2 ^ (s.B (10^9)) := Nat.pow_le_pow_right (by decide) (s.B_add_lit_le ((by decide : 1 ≤ 10^1).trans (ten_pow_le_horizon (by decide)))
        (by have := add_ten_pow_le (a := 8) (b := 8) (c := 9) (by decide) (by decide); have := ten_pow_pos 8; omega))
  have hQ_le_R : (s.B (10^9)) ≤ (s.B (10^10)) := s.B_mono (ten_pow_le (by decide))
  have hQ_le_Z : (s.B (10^9)) ≤ (s.B (10^12)) := s.B_mono (ten_pow_le (by decide))
  have hQR_K : ((s.B (10^9)) + 2) * ((s.B (10^9)) + (s.B (10^10)) + 4) ≤ (s.loomBudget) := by
    have h1 : 1 ≤ (s.B (10^10)) := s.B_pos (10^10)
    have ha : (s.B (10^9)) + 2 ≤ 3 * (s.B (10^10)) := by omega
    have hb : (s.B (10^9)) + (s.B (10^10)) + 4 ≤ 6 * (s.B (10^10)) := by omega
    calc
      ((s.B (10^9)) + 2) * ((s.B (10^9)) + (s.B (10^10)) + 4) ≤ (3 * (s.B (10^10))) * (6 * (s.B (10^10))) := Nat.mul_le_mul ha hb
      _ = 18 * ((s.B (10^10)) * (s.B (10^10))) := by ring
      _ ≤ 18 * s.B (10^11) := Nat.mul_le_mul_left 18
        (s.B_mul_B_le_ten (a := 10) (b := 10) (c := 11) (by decide) (by decide))
      _ ≤ (s.loomBudget) := s.mul_B_le_ten ((by decide : 18 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide)
  have hQZ_K : ((s.B (10^9)) + 2) * (1 + ((s.B (10^9)) + (s.B (10^12)) + 1) + 2) ≤ (s.loomBudget) := by
    have h1 : 1 ≤ (s.B (10^12)) := s.B_pos (10^12)
    have ha : (s.B (10^9)) + 2 ≤ 3 * (s.B (10^12)) := by omega
    have hb : 1 + ((s.B (10^9)) + (s.B (10^12)) + 1) + 2 ≤ 6 * (s.B (10^12)) := by omega
    calc
      ((s.B (10^9)) + 2) * (1 + ((s.B (10^9)) + (s.B (10^12)) + 1) + 2) ≤ (3 * (s.B (10^12))) * (6 * (s.B (10^12))) := Nat.mul_le_mul ha hb
      _ = 18 * ((s.B (10^12)) * (s.B (10^12))) := by ring
      _ ≤ 18 * s.B (10^13) := Nat.mul_le_mul_left 18
        (s.B_mul_B_le_ten (a := 12) (b := 12) (c := 13) (by decide) (by decide))
      _ ≤ (s.loomBudget) := s.mul_B_le_ten ((by decide : 18 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide)
  have mark : Bit (s.mesoWidth) src 1 (fun t => B.marked t.2) :=
    (r.snd.gate h.narrow B.marked).mono (by rw [Nat.mul_zero])
  have anchor : Test (s.mesoWidth) src (s.B (10^9)) (fun t => B.marked t.2 ∧ t.1.1 = s.origin) :=
    (mark.test.and (r.fst.fst.eq_const s.origin)).mono (by
      rw [s.pid_len]
      have hL := s.L_le_B_ten (c := 8) (by decide)
      have h1 := s.B_pos (10^8)
      calc
        _ ≤ 10 * s.B (10^8) := by omega
        _ ≤ (s.B (10^9)) := s.mul_B_le_ten ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
  have shift : Digits (s.mesoWidth) src (s.B (10^10)) (fun t => s.shift t.1.2.2) :=
    (r.fst.snd.snd.fin_val.cast.neg (s.B (10^9))
      (fun _ => (pin_bound _).trans hD_le)).mono (by
        have h1 := s.B_pos (10^9)
        calc
          _ ≤ 10 * (s.B (10^9)) := by omega
          _ ≤ (s.B (10^10)) := s.mul_B_le_ten ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
  have offset (d : B.D) : Digits (s.mesoWidth) src (s.B (10^12)) (fun t => B.offset t.1.2.2 d) := by
    have a : Digits (s.mesoWidth) src 0 (fun _ => B.gate.slope d) := .const _
    have b : Digits (s.mesoWidth) src 0 (fun _ => B.gate.limit d) := .const _
    have c := a.mul shift (s.B (10^9)) (fun _ => (h.step_bound _ d).trans hD_le)
    exact (c.sub b (s.B (10^9)) (fun _ => (h.offset_bound _ d).trans h2D_le)).mono (by
      have h1 : (s.B (10^9)) ≤ (s.B (10^10)) := s.B_mono (ten_pow_le (by decide))
      have hp : 1 ≤ (s.B (10^10)) := s.B_pos (10^10)
      have h30 : (s.B (10^10)) * (s.B (10^10)) * (s.B (10^10)) ≤ s.B (10^11) := by
        calc
          (s.B (10^10)) * (s.B (10^10)) * (s.B (10^10)) = s.B (10^10 + 10^10 + 10^10) := by rw [← s.B_add, ← s.B_add]
          _ ≤ s.B (10^11) := s.B_mono (by
            have h1 : 10^10 + 10^10 ≤ 10^10 * 2 := by rw [mul_two]
            calc
              10^10 + 10^10 + 10^10 = 3 * 10^10 := by ring
              _ ≤ 10^11 := mul_ten_pow_le (by decide) (by decide))
      have ha : (s.B (10^9)) + 2 ≤ 3 * (s.B (10^10)) := by omega
      have hb : 0 + (s.B (10^10)) + 3 * ((s.B (10^9)) + 2) ≤ 10 * (s.B (10^10)) := by omega
      have hRR : (s.B (10^10)) * (s.B (10^10)) ≤ s.B (10^11) := s.B_mul_B_le_ten (a := 10) (b := 10) (c := 11) (by decide) (by decide)
      have hmid : ((s.B (10^9)) + 2) * (0 + (s.B (10^10)) + 3 * ((s.B (10^9)) + 2)) + 0 + 3 ≤ 33 * ((s.B (10^10)) * (s.B (10^10))) := by
        have hR2 : 1 ≤ (s.B (10^10)) * (s.B (10^10)) := Nat.mul_pos (s.B_pos _) (s.B_pos _)
        have := Nat.mul_le_mul ha hb
        calc
          _ ≤ (3 * (s.B (10^10))) * (10 * (s.B (10^10))) + 3 := Nat.add_le_add this le_rfl
          _ = 30 * ((s.B (10^10)) * (s.B (10^10))) + 3 := by ring
          _ ≤ 33 * ((s.B (10^10)) * (s.B (10^10))) := by omega
      calc
        ((s.B (10^9)) + 2) * (((s.B (10^9)) + 2) * (0 + (s.B (10^10)) + 3 * ((s.B (10^9)) + 2)) + 0 + 3)
            ≤ (3 * (s.B (10^10))) * (33 * ((s.B (10^10)) * (s.B (10^10)))) := Nat.mul_le_mul ha hmid
        _ = 99 * ((s.B (10^10)) * (s.B (10^10)) * (s.B (10^10))) := by ring
        _ ≤ 99 * s.B (10^11) := Nat.mul_le_mul_left 99 h30
        _ ≤ (s.B (10^12)) := s.mul_B_le_ten (m := 99) (a := 11) (c := 12)
          ((by decide : 99 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide))
  have zero : Digits (s.mesoWidth) src 0 (fun _ => 0) := .const _
  have tile (d : B.D) : Digits (s.mesoWidth) src 1 (fun t => B.kit.charge t.2 d) :=
    (r.snd.gate_digits h.narrow (fun v => B.kit.charge v d)).mono (by rw [Nat.mul_zero])
  have le : 2^(s.B (10^9)) ≤ 2^(s.loomBudget) := Nat.pow_le_pow_right (by decide) (s.B_mono (ten_pow_le (by decide)))
  refine {
    dim := h.dim
    row_fast := (s.fast_headerCodec.prod (fast_short h.narrow)).mono (by
      have ht : (tiny B.kit.R).len ≤ (s.B (10^9)) := h.tile_len.trans (s.B_mono (le_trans (by omega : 200 ≤ 10^3) (ten_pow_le (by decide))))
      have hp : 1 ≤ (s.B (10^9)) := s.B_pos (10^9)
      calc
        (s.B (10^9)) + ((tiny B.kit.R).len + 1) + 1 ≤ 10 * (s.B (10^9)) := by omega
        _ ≤ (s.loomBudget) := s.mul_B_le_ten ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
    test := h.test
    mark := mark.mono (s.B_pos _)
    label := (r.fst.fst.prod r.fst.snd.fst).mono (Nat.zero_le _)
    weight := (r.snd.gate_digits h.narrow B.kit.wt).mono (by rw [Nat.mul_zero]; exact s.B_pos _)
    exp := ((Digits.ite anchor shift zero).add (tile B.gate.τ) (s.B (10^9)) h.exp_bound).mono (by
      have h1 : 1 ≤ (s.B (10^10)) := s.B_pos (10^10)
      calc
        ((s.B (10^9)) + 2) * ((s.B (10^9)) + (s.B (10^10)) + 0 + 1 + 1 + 2) ≤ ((s.B (10^9)) + 2) * ((s.B (10^9)) + (s.B (10^10)) + 4) := Nat.mul_le_mul le_rfl (by omega)
        _ ≤ (s.loomBudget) := hQR_K)
    exp_small := fun t => (h.exp_bound t).trans le
    charge := fun d => ?_
    charge_small := fun t d => (h.charge_bound t d).trans le
  }
  have bonus : Digits (s.mesoWidth) src ((s.B (10^9))+(s.B (10^12))+0+1) (fun t => B.bonus B.offset t d) :=
    (Digits.ite anchor (offset d) zero).congr (by intro t; rw [Bus.bonus]; split <;> rfl)
  exact ((tile d).add bonus (s.B (10^9)) (fun t => h.charge_bound t d)).mono hQZ_K
end Small
end Bus
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseAWeave ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Bus
variable {s : Scale} {B : Bus s}
theorem linked {V : Type} {G : Map V} {f : V → B.Record}
    (h : B.loom.Woven G f) (d : Dart V) :
    B.Linked (onDart f d) (onDart f (G.flip d)) :=
  (h d.1).2 d.2
theorem Linked.slot {d d' : Dart B.Record}
    (h : B.Linked d d') {i j} (hd : B.Slot (B.forget d) i j) :
    d'.1.1.1 = s.neighbor d.1.1.1 i ∧
    B.Slot (B.forget d') i j.rev ∧
    d'.1.1.2.2 = d.1.1.2.2 ∧ B.kit.bit d.1.2 = B.kit.bit d'.1.2 := by
  rcases h with h | ⟨i', ⟨⟨j', h₁,h₂⟩,hbit,_⟩,hpid,hpin⟩
  · exact (h.1.1 ⟨i,j,hd⟩).elim
  · have : (i,j) = (i',j') :=
      s.cableTerm_injective s.headerLen (Option.some.inj (hd.1.symm.trans h₁.1))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj this
    exact ⟨hpid,h₂,hpin,hbit⟩
public structure Snapshot (B : Bus s) (x : s.Input) where
  V : Type
  [finite : Finite V]
  G : Map V
  f : V → B.Record
  woven : B.loom.Woven G f
  inputs : B.loom.Inputs x (Multiset.tab f)
namespace Snapshot
public noncomputable instance _inst_ef41_finite_1 : ∀ {s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale} {B : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus s} {x : s.Input} (self : B.Snapshot x), Finite.{1} self.V := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Snapshot.finite
variable {x : s.Input} (S : Snapshot B x) (p : s.pid)
public abbrev Local := {v : S.V // (S.f v).1.1 = p}
public abbrev head (v : S.Local p) := (S.f v).1
public abbrev tile (v : S.Local p) := (S.f v).2
public def inner : Map (S.Local p) := S.G.induce _
public abbrev terminal (v : S.Local p) := B.kit.terminal (S.tile p v)
theorem inner_flip (d : Dart (S.Local p)) :
    let d' := (S.inner p).flip d
    S.head p d'.1 = S.head p d.1 ∧ B.Fits (onDart (S.tile p) d) (onDart (S.tile p) d') := by
  dsimp only
  let a : Dart S.V := (d.1, d.2)
  have h : B.Linked (S.f d.1, d.2) (S.f (S.G.flip a).1, (S.G.flip a).2) := linked S.woven a
  unfold inner
  rcases h with ⟨hfit,hh⟩ | ⟨i,hbridge,hpid,_⟩
  · have hp : (S.f (S.G.flip a).1).1.1 = p := (congrArg Prod.fst hh).trans d.1.property
    rw [S.G.induce_flip_of_pos _ d hp]
    exact ⟨hh,hfit.2⟩
  · have hp : (S.f (S.G.flip a).1).1.1 ≠ p := by
      rw [show _ = s.neighbor ((S.f d.1).1.1) i from hpid, d.1.property]
      intro h
      simpa [Scale.neighbor] using congrFun h i
    rw [S.G.induce_flip_of_neg _ d hp]
    exact ⟨rfl,hbridge.2.2⟩
theorem inner_match :
    (S.inner p).Match (onPorts B.kit.sock (S.tile p)) :=
  fun d => (S.inner_flip p d).2
public abbrev Rooted (v : S.Local p) := S.terminal p v = some B.root
theorem rooted :
    ∃ v : S.Local p, S.Rooted p v ∧ (S.head p v).2.1 = x p ∧
      ∀ w, S.Rooted p w → w = v := by
  let R := {v : S.V // B.marked (S.f v).2}
  have he :
      Multiset.tab (fun v : R => ((S.f v).1.1, (S.f v).1.2.1)) =
        Multiset.tab (fun q => (q, x q)) := by
    have := S.inputs
    rw [Loom.Inputs, Multiset.filter_tab, Multiset.map_tab] at this
    exact this
  obtain ⟨e,he⟩ := Multiset.tab_eq_iff.mp he
  let u := e.symm p
  have hu : e u = p := e.apply_symm_apply p
  have hu' := he u
  rw [hu] at hu'
  refine ⟨⟨u, congrArg Prod.fst hu'⟩, (B.marked_iff _).mp u.property, congrArg Prod.snd hu', ?_⟩
  intro w hw
  let v : R := ⟨w,(B.marked_iff _).mpr hw⟩
  have hv : e v = p := (congrArg Prod.fst (he v)).symm.trans w.property
  exact Subtype.ext (congrArg (fun w : R => w.val) (e.injective (hv.trans hu.symm)))
theorem roots : B.kit.roots (Multiset.tab (S.tile p)) = 1 := by
  rw [Knit.roots, Multiset.map_tab, Multiset.count_tab, Nat.card_eq_one_iff_unique]
  obtain ⟨v,hv,_,h⟩ := S.rooted p
  exact ⟨⟨fun a b => Subtype.ext ((h _ a.2).trans (h _ b.2).symm)⟩, ⟨⟨v,hv⟩⟩⟩
theorem panel : (S.inner p).Panel (S.terminal p) := by
  obtain ⟨v,_⟩ := S.rooted p
  exact (B.kit.toKnit.sound ⟨v⟩ _ _ (S.inner_match p) (S.roots p).le).2
public def pin := (S.head p ((S.panel p).root B.root)).2.2
theorem head_eq (v : S.Local p) : S.head p v = (p, x p, S.pin p) := by
  have hc (w : S.Local p) : S.head p v = S.head p w :=
    ((S.panel p).preconn v w).const _ (fun d => (S.inner_flip p d).1.symm)
  obtain ⟨w,_,hb,_⟩ := S.rooted p
  exact Prod.ext v.property (Prod.ext
    (show (S.head p v).2.1 = x p from hc w ▸ hb)
    (congrArg (fun h => h.2.2) (hc _)))
public def line : s.Cables :=
  fun i j => B.kit.bit (S.tile p ((S.panel p).root (s.cable i j)))
theorem pair (i : Fin s.L) (j : Fin s.n) :
    S.line p i j = S.line (s.neighbor p i) i j.rev ∧ S.pin (s.neighbor p i) = S.pin p := by
  let v := (S.panel p).root (s.cable i j)
  let a : Dart S.V := (v, 0)
  obtain ⟨hq,hs,hpin,hbit⟩ :=
    (linked S.woven a).slot ⟨(S.panel p).terminal_root (s.cable i j), rfl⟩
  change (S.f (S.G.flip a).1).1.1 = s.neighbor (S.f v).1.1 i at hq
  rw [v.property] at hq
  let w : S.Local (s.neighbor p i) := ⟨_,hq⟩
  have hw : w = (S.panel _).root (s.cable i j.rev) := (S.panel _).eq_root hs.1
  constructor
  · unfold line
    rw [← hw]
    exact hbit
  · change (S.head _ w).2.2 = (S.head _ v).2.2 at hpin
    rw [S.head_eq, S.head_eq] at hpin
    exact hpin
public def call : s.Call :=
  ⟨S.pin s.origin, S.line, fun p i j => (S.pair p i j).1⟩
theorem head_call (v : S.Local p) : S.head p v = s.header x S.call p := by
  have e := s.neighbor_const S.pin (fun p i => (S.pair p i ⟨0,s.n_pos⟩).2) p s.origin
  rw [S.head_eq, e]
  rfl
theorem valid : B.kit.Valid (s.query x S.call p) (Multiset.tab (S.tile p)) := by
  refine ⟨bal_tab.mpr ⟨_,S.inner_match p⟩, S.roots p, Knit.exposes_tab.mpr ?_⟩
  intro v t hv
  unfold Scale.query
  rcases s.terminal_cases t with ⟨a,rfl⟩ | ⟨i,j,rfl⟩
  · rw [s.ask_early, Scale.invoke, ← S.head_call p v]
    exact (S.woven v).1 a hv
  · rw [s.ask_cable, (S.panel p).eq_root hv]
    rfl
public def deal : B.Deal x := ⟨S.call, fun p => ⟨_, S.valid p⟩⟩
theorem deal_records : B.records S.deal = Multiset.tab S.f := by
  let e : Sigma S.Local ≃ S.V := Equiv.sigmaFiberEquiv _
  rw [← Multiset.tab_reindex e S.f, Multiset.tab_sigma, Multiset.sum_tab, records]
  apply Finset.sum_congr rfl
  intro p _
  change (Multiset.tab (S.tile p)).map (Prod.mk (s.header x S.call p)) =
    Multiset.tab (fun v : S.Local p => S.f v)
  rw [Multiset.map_tab]
  apply congrArg
  funext v
  rw [← S.head_call p v]
end Snapshot
theorem extract (x : s.Input) (m : Multiset B.Record)
    (hm : B.loom.Valid x m) : ∃ t : B.Deal x, B.records t = m := by
  obtain ⟨V,_,f,G,rfl,h⟩ := hm.weavable
  let S : Snapshot B x := ⟨V,G,f,h,hm.inputs⟩
  exact ⟨S.deal, S.deal_records⟩
variable {x : s.Input}
public structure Run (t : B.Deal x) where
  V : s.pid → Type
  [finite (p : s.pid) : Finite (V p)]
  tile (p : s.pid) : V p → B.kit.R
  G (p : s.pid) : Map (V p)
  fits (p : s.pid) : (G p).Match (onPorts B.kit.sock (tile p))
  tab (p : s.pid) : Multiset.tab (tile p) = (t.2 p).rows
namespace Run
public noncomputable instance _inst_ef41_finite_2 : ∀ {s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale} {B : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus s} {x : s.Input} {t : B.Deal x} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Run t) (p : s.pid), Finite.{1} (self.V p) := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Run.finite
theorem exists_run (t : B.Deal x) : Nonempty (Run t) := by
  choose V _ f hf using (fun p => Multiset.exists_tab (t.2 p).rows)
  choose G hG using (fun p => (t.2 p).valid.exists_match (hf p))
  exact ⟨⟨V,f,G,hG,hf⟩⟩
open Map
variable {t : B.Deal x} (r : Run t) (p : s.pid)
public def f (v : Sigma r.V) : B.Record :=
  (s.header x t.1 v.1, r.tile v.1 v.2)
theorem tab_f : Multiset.tab r.f = B.records t := by
  rw [Multiset.tab_sigma, Multiset.sum_tab, records]
  simp_rw [← r.tab, Multiset.map_tab]
  rfl
theorem inj : Function.Injective r.f := by
  rintro ⟨p,v⟩ ⟨q,w⟩ h
  have : p = q := congrArg (fun x => x.1.1) h
  subst q
  exact congrArg _ ((t.2 p).valid.inj (r.tab p) (congrArg Prod.snd h))
theorem panel : (r.G p).Panel (B.kit.terminal ∘ r.tile p) :=
  ((t.2 p).valid.sound (r.tab p) (r.fits p)).2
public abbrev map : Map (Sigma r.V) := s.joinCables r.panel
theorem bit {v : r.V p} {a} (hv : B.kit.terminal (r.tile p v) = some a) :
    B.kit.bit (r.tile p v) = s.ask (s.invoke x t.1 p) a := by
  apply (t.2 p).valid.exposes _ _ a hv
  rw [← r.tab]
  exact Multiset.mem_tab.mpr ⟨v,rfl⟩
theorem preamble (v : Sigma r.V) : B.Preamble (r.f v) := by
  intro a hv
  exact (r.bit _ hv).trans (s.ask_early ..)
public abbrev plug (d : Dart (r.V p)) := onDart r.f (embedDart p d)
public abbrev stub := s.cableStub r.panel p
theorem slot (i j) :
    B.Slot (B.forget (r.plug p (r.stub p (i,j)))) i j :=
  ⟨(r.panel p).terminal_root _, rfl⟩
theorem eq_stub {d : Dart (r.V p)} {i j}
    (hs : B.Slot (B.forget (r.plug p d)) i j) :
    d = r.stub p (i,j) :=
  Prod.ext ((r.panel p).eq_root hs.1) hs.2
theorem bit_stub (i j) :
    B.kit.bit (r.plug p (r.stub p (i,j))).1.2 = t.1.2.val p i j :=
  (r.bit _ (r.slot p i j).1).trans (s.ask_cable ..)
theorem link_forward (d : Dart (r.V p)) :
    B.Linked (r.plug p d) (onDart r.f (r.map.flip (embedDart p d))) := by
  by_cases hd : d ∈ Set.range (r.stub p)
  · obtain ⟨⟨i,j⟩,rfl⟩ := hd
    rw [s.joinCables_flip_stub]
    let q := s.neighbor p i
    refine .inr ⟨i, ⟨⟨j,r.slot p i j,r.slot q i _⟩, ?_, ?_⟩, rfl,rfl⟩
    · exact (r.bit_stub p i j).trans ((t.1.2.property p i j).trans (r.bit_stub q i _).symm)
    · have h := r.fits p (r.stub p (i,j))
      rw [show (r.G p).flip (r.stub p (i,j)) = _ from (r.panel p).flip_root _] at h
      exact h
  · rw [s.joinCables_flip_other r.panel p d hd]
    refine .inl ⟨⟨?_, r.fits p d⟩,rfl⟩
    rintro ⟨i,j,h⟩
    exact hd ⟨_, (r.eq_stub p h).symm⟩
theorem link_back {d : Dart (r.V p)} (q : s.pid) {d' : Dart (r.V q)}
    (h : B.Linked (r.plug p d) (r.plug q d')) :
    embedDart q d' = r.map.flip (embedDart p d) := by
  rcases h with ⟨⟨hn,hf⟩,hh⟩ | ⟨i,⟨⟨j,hs,hs'⟩,_⟩,hq,_⟩
  · have : q = p := congrArg Prod.fst hh
    subst q
    have hn' : d ∉ Set.range (r.stub p) := by
      rintro ⟨⟨i,j⟩,rfl⟩
      exact hn ⟨i,j,r.slot p i j⟩
    rw [s.joinCables_flip_other r.panel p d hn']
    apply congrArg
    exact (t.2 p).valid.sock_inj (r.tab p) (Eq.trans hf (r.fits p d).symm)
  · change q = s.neighbor p i at hq
    subst q
    rw [r.eq_stub _ hs, r.eq_stub _ hs', s.joinCables_flip_stub]
theorem woven : B.loom.Woven r.map r.f := by
  rintro ⟨p,v⟩
  exact ⟨r.preamble _, fun u => r.link_forward p (v,u)⟩
theorem unique (H : Map (Sigma r.V)) (h : B.loom.Woven H r.f) : H = r.map := by
  apply Map.ext
  funext d
  have h := linked h d
  generalize H.flip d = e at *
  rcases d with ⟨⟨p,v⟩,i⟩
  rcases e with ⟨⟨q,w⟩,j⟩
  exact r.link_back p (d := (v,i)) q (d' := (w,j)) h
theorem neat [SparseGenus] : B.loom.Neat r.map r.f where
  woven := r.woven
  inj := r.inj
  unique := r.unique
  preconn := s.joinCables_preconn _
  sparse := SparseGenus.sparse (s.joinCables_limited _)
end Run
theorem correct [SparseGenus] (B : Bus s) : B.Correct where
  neat x t := by
    obtain ⟨r⟩ := Run.exists_run t
    exact ⟨_, _, _, _, r.tab_f, r.neat⟩
  extract := extract
end Bus
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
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

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SoupCalculus ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Classical
variable {σ τ C : Type} {S : Signals σ}
variable {w k l m : ℕ}
namespace Codec.Emits
variable {c : Codec C} {q : σ → C → ℤ}
theorem pull (h : c.Emits w S k q) (f : τ → σ) :
    c.Emits w (S.pull f) k (fun t => q (f t)) := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  exact ⟨I,_,hI,⟨{
    dst i := r.dst i ∘ f
    amount i := r.amount i ∘ f
    dst_easy i := (r.dst_easy i).pull _
    amount_easy i := (r.amount_easy i).pull _
    small i t := r.small i _
    spec t := r.spec _
  }⟩⟩
theorem comp {d : Codec τ} {q : τ → C → ℤ} {f : σ → τ}
    (h : c.Emits w d.src k q) (hf : d.Easy w S l f) :
    c.Emits w S (d.len*l + k) (fun s => q (f s)) := by
  apply (h.pull f).after
  rw [pull_src]
  exact hf.make
private theorem padLE [Nonempty C] (h : c.Emits w S k q) {n : ℕ} (hn : k ≤ n) :
    Nonempty (c.Emissions w S k q (Fin n)) := by
  obtain ⟨r⟩ := h.pad
  let e : Fin n ≃ Fin k ⊕ Fin (n-k) := Fintype.equivOfCardEq (by simp [Nat.add_sub_of_le hn])
  simpa using Nonempty.intro ((r.add (Emissions.idle Classical.ofNonempty)).reindex e)
theorem by_cases {P : σ → Prop} (h : Test w S k P)
    (yes : c.Emits w (S.pull Subtype.val) l (fun s : {s // P s} => q s.val))
    (no : c.Emits w (S.pull Subtype.val) m (fun s : {s // ¬ P s} => q s.val)) :
    c.Emits w S (k+l+m+1) q := by
  cases isEmpty_or_nonempty C
  · exact zero.congr (fun _ c => isEmptyElim c)
  obtain ⟨y⟩ := yes.padLE (n := l+m) (by omega)
  obtain ⟨n⟩ := no.padLE (n := l+m) (by omega)
  refine ⟨Fin (l+m),_,by rw [Fintype.card_fin]; omega,⟨{
    dst i s := if a : P s then y.dst i ⟨s,a⟩ else n.dst i ⟨s,a⟩
    amount i s := if a : P s then y.amount i ⟨s,a⟩ else n.amount i ⟨s,a⟩
    dst_easy i := .by_cases h
      ((y.dst_easy i).congr fun s => by rw [dif_pos s.property])
      ((n.dst_easy i).congr fun s => by rw [dif_neg s.property])
    amount_easy i := .by_cases h
      ((y.amount_easy i).congr fun s => by rw [dif_pos s.property])
      ((n.amount_easy i).congr fun s => by rw [dif_neg s.property])
    small i s := ?_
    spec s := ?_
  }⟩⟩
  · split
    · exact (y.mono (k' := k+l+m+1) (by omega)).small i _
    · exact (n.mono (k' := k+l+m+1) (by omega)).small i _
  · by_cases a : P s
    · simp only [a, ↓reduceDIte]
      exact y.spec ⟨s,a⟩
    · simp only [a, ↓reduceDIte]
      exact n.spec ⟨s,a⟩
theorem ite {P : σ → Prop} [DecidablePred P] (h : Test w S k P)
    {q' : σ → C → ℤ} (g : c.Emits w S l q) (i : c.Emits w S m q') :
    c.Emits w S (k+l+m+1) (fun s => if P s then q s else q' s) :=
  by_cases h
    ((g.pull Subtype.val).congr fun s _ => by rw [if_pos s.property])
    ((i.pull Subtype.val).congr fun s _ => by rw [if_neg s.property])
theorem neg (h : c.Emits w S k q) :
    c.Emits w S ((k+2)*(k+3)) (fun s => -q s) := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  have hk : k ≤ (k+2)*(k+3) := (Nat.le_add_right k 2).trans (Nat.le_mul_of_pos_right _ (by omega))
  exact ⟨I,_,hI.trans hk,⟨{
    dst := r.dst
    amount i s := -r.amount i s
    dst_easy i := (r.mono hk).dst_easy i
    amount_easy i := (r.amount_easy i).neg k (r.small i)
    small i s := by rw [Int.natAbs_neg]; exact (r.mono hk).small i s
    spec s := by
      rw [r.spec s, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ext a; by_cases e : a = r.dst i s <;> simp [postAt_apply, e]
  }⟩⟩
theorem bound_two (h : c.Emits w S k q) (s : σ) (a : C) :
    (q s a).natAbs ≤ 2^(k+k) := by
  rw [pow_add]
  exact (h.bound s a).trans (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le))
public def evalCost (n k l : ℕ) := k * ((k+k+2) * (n*(l+k+2) + k + 3))
theorem eval (h : c.Emits w S k q) {d : σ → C} (hd : c.Easy w S l d) :
    Digits w S (evalCost c.len k l) (fun s => q s (d s)) := by
  have hb := h.bound_two
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  simp_rw [r.apply]
  refine (Digits.sum _ (fun i _ =>
    Digits.ite (hd.eq (r.dst_easy i)) (r.amount_easy i) (Digits.const (k:=0) 0))
    (k+k) ?_).mono ?_
  · intro s; exact (r.apply s (d s)) ▸ hb s (d s)
  · exact Nat.mul_le_mul_right _ (by simpa)
public def zeroCost (n k : ℕ) := k * ((k+k+2) * (evalCost n k k + 2) + 1)
theorem test_zero (h : c.Emits w S k q) :
    Test w S (zeroCost c.len k) (fun s => q s = 0) := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  have h := r.emits hI
  refine ((Test.all fun i => (h.eval (r.dst_easy i)).eq
    (.const (k:=0) 0) (k+k) (fun _ => h.bound_two ..) (fun _ => Nat.zero_le _)).mono
    (Nat.mul_le_mul_right _ (by simpa))).congr ?_
  simp [funext_iff]
  intro s
  refine ⟨fun g c => ?_, fun g _ => g _⟩
  by_contra hn
  obtain ⟨i,rfl⟩ := r.hit hn
  exact hn (g i)
end Codec.Emits
variable {α β : Type} {c : Codec C} {a : Codec α} {b : Codec β}
private theorem get_present :
    a.Easy w (a.option.src.pull Subtype.val) 0
      (fun s : {x : Option α // x.isSome} => s.val.get s.property) :=
  ((Codec.Easy.id _).pull Subtype.val).get _
private theorem isSome_test (a : Codec α) :
    Test w a.option.src 0 (fun x => x.isSome) := (Codec.Easy.id _).isSome.test
theorem Digits.optionElim {f : α → ℤ} (h : Digits w a.src k f) (d : ℤ) :
    Digits w a.option.src (k+1) (fun x => x.elim d f) := by
  refine (Digits.by_cases (l:=k) (m:=0) (isSome_test a) ?_ ?_).mono (by simp)
  · refine ((h.comp get_present).mono (by simp)).congr ?_
    rintro ⟨(_|x),h⟩
    · cases h
    · rfl
  · refine (Digits.const d).congr ?_
    rintro ⟨(_|x),h⟩
    · rfl
    · exact (h rfl).elim
theorem Codec.Emits.optionElim {f : α → C → ℤ} (h : c.Emits w a.src k f) :
    c.Emits w a.option.src (k+1) (fun x => x.elim 0 f) := by
  refine (by_cases (l:=k) (m:=0) (isSome_test a) ?_ ?_).mono (by simp)
  · refine ((h.comp get_present).mono (by simp)).congr ?_
    rintro ⟨(_|x),h⟩ _
    · cases h
    · rfl
  · refine zero.congr ?_
    rintro ⟨(_|x),h⟩ _
    · rfl
    · exact (h rfl).elim
theorem Codec.Easy.optionMap {f : α → β} (h : b.Easy w a.src k f) :
    b.option.Easy w a.option.src (k+1) (Option.map f) := by
  refine (by_cases (l:=k) (m:=0) (isSome_test a) ?_ ?_).mono (by simp)
  · refine ((h.some.comp get_present).mono (by simp)).congr ?_
    rintro ⟨(_|x),h⟩
    · cases h
    · rfl
  · refine (const none).congr ?_
    rintro ⟨(_|x),h⟩
    · rfl
    · exact (h rfl).elim
theorem Bit.sumElim {f : α → Bool} {g : β → Bool}
    (h : Bit w a.src k f) (i : Bit w b.src l g) :
    Bit w (a.sum b).src (k+l+1) (Sum.elim f g) := by
  have t := Codec.Easy.id (w:=w) (k:=0) (a.sum b)
  refine (by_cases (l:=k) (m:=l) t.isLeft.test ?_ ?_).mono (by simp)
  · refine ((h.comp ((t.pull Subtype.val).getLeft fun s => s.property)).mono (by simp)).congr ?_
    rintro ⟨(x|y),h⟩
    · rfl
    · cases h
  · have hr (s : {s : α ⊕ β // ¬ s.isLeft}) : s.val.isRight := by
      rcases s with ⟨(x|y),h⟩
      · exact (h rfl).elim
      · rfl
    refine ((i.comp ((t.pull Subtype.val).getRight hr)).mono (by simp)).congr ?_
    rintro ⟨(x|y),h⟩
    · exact (h rfl).elim
    · rfl
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBSlabs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
variable {flavor : Flavor} [Working flavor]
open Classical
variable {s : Scale}
namespace Starter
variable (A : Starter s)
public abbrev Field (n : Index s) := A.Key × (Slots n → A.Packet)
public abbrev Guess (n : Index s) := A.Field n × A.Vec
variable (n : Index s)
public abbrev codec : Codec (A.Guess n) :=
  (A.data.key.prod (.pi fun _ => A.packetCodec)).prod (.pi fun _ => A.data.row.option)
public def job (g : A.Guess n) : A.Job := ⟨g.1.1, n, g.1.2⟩
public def lab (g : A.Guess n) : Terminals n → Bool :=
  A.bits (A.job n g)
public def wt (g : A.Guess n) : ℤ :=
  if A.Pass (A.job n g) g.2 then A.weights (contents g.2) else 0
private theorem slots_card : Nat.card (Slots n) ≤ packetLimit s := by
  rw [Nat.card_fin]; exact n.isLt
private theorem codec_fast : (A.codec n).Fast (width s) (s.B (10^1100)) := by
  refine ((A.data.key_fast.prod (.pi fun _ => A.packet_fast)).prod
    (.pi fun _ => A.data.row_fast.option)).mono ?_
  rw [Nat.card_fin (block s)]
  have hsn := slots_card n
  have hp : s.B (10^225) ≤ s.B (10^960) := s.B_mono (ten_pow_le (by decide))
  have hf : s.B (10^200) ≤ s.B (10^960) := s.B_mono (ten_pow_le (by decide))
  have hb : s.B (10^950) ≤ s.B (10^960) := s.B_mono (ten_pow_le (by decide))
  have h1 := s.B_pos (10^960)
  have hmul : s.B (10^960) * s.B (10^960) ≤ s.B (10^961) := s.B_mul_B_le_ten (by decide) (by decide)
  have hpos := s.B_pos (10^961)
  nlinarith [s.mul_B_le_ten (m := 100) (a := 961) (c := 1100)
    ((by omega : 100 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide)]
private theorem guess_key :
    A.data.key.Easy (width s) (A.codec n).src 0 (fun g => g.1.1) :=
  (Codec.Easy.id (A.codec n)).fst.fst
private theorem guess_packet (i : Slots n) :
    A.packetCodec.Easy (width s) (A.codec n).src 0 (fun g => g.1.2 i) :=
  (Codec.Easy.id (A.codec n)).fst.snd.apply i
private theorem guess_row (i : Fin (block s)) :
    A.data.row.option.Easy (width s) (A.codec n).src 0 (fun g => g.2 i) :=
  (Codec.Easy.id (A.codec n)).snd.apply i
private theorem lab_easy :
    (Codec.word (Terminals n)).Easy (width s) (A.codec n).src 0 (A.lab n) :=
  fun t => A.word_easy (A.guess_key n) (A.guess_packet n ((terminal n).symm t).1)
    ((terminal n).symm t).2
private theorem test_sorted :
    Test (width s) (A.codec n).src (s.B (10^980))
      (fun g => A.Sorted (A.job n g)) := by
  let z : Signed (amountFuel s) := ⟨0, Nat.zero_le _⟩
  have nonzero := Test.all fun i => ((A.guess_packet n i).snd.eq_const z).not
  have inc := Test.all fun i => Test.all fun j =>
    (Test.const (k := 0) (i < j)).imp
      ((A.guess_packet n i).fst.order_lt (A.guess_packet n j).fst)
  refine ((nonzero.and inc).mono ?_).congr fun g => ?_
  · rw [Codec.len_signed]
    have hsn : Nat.card (Slots n) ≤ s.B (10^960) := slots_card n
    have hp : A.publicCodec.len ≤ s.B (10^210) := A.public_fast.len_le
    have h1 : s.B (10^210) ≤ s.B (10^960) := s.B_mono (ten_pow_le (by decide))
    have h2 : s.B (10^220) ≤ s.B (10^960) := s.B_mono (ten_pow_le (by decide))
    have hpos : 1 ≤ s.B (10^960) := s.B_pos (10^960)
    have hmul : s.B (10^960) * s.B (10^960) ≤ s.B (10^961) := s.B_mul_B_le_ten (by decide) (by decide)
    have hmul2 : s.B (10^961) * s.B (10^960) ≤ s.B (10^962) := s.B_mul_B_le_ten (by decide) (by decide)
    have h60_61 : s.B (10^960) ≤ s.B (10^961) := s.B_mono (ten_pow_le (by decide))
    have h61_62 : s.B (10^961) ≤ s.B (10^962) := s.B_mono (ten_pow_le (by decide))
    have h62 : 1 ≤ s.B (10^962) := s.B_pos (10^962)
    have hnz : Nat.card (Slots n) * ((s.B (10^220) + 2) * (0 + 2) + 1 + 1) ≤ 10 * s.B (10^962) := by
      have ha : (s.B (10^220) + 2) * (0 + 2) + 1 + 1 ≤ 8 * s.B (10^960) := by omega
      calc
        _ ≤ s.B (10^960) * (8 * s.B (10^960)) := Nat.mul_le_mul hsn ha
        _ = 8 * (s.B (10^960) * s.B (10^960)) := by ring
        _ ≤ 8 * s.B (10^961) := Nat.mul_le_mul_left 8 hmul
        _ ≤ 10 * s.B (10^962) := by omega
    have hinc : Nat.card (Slots n) * (Nat.card (Slots n) * (0 + (A.publicCodec.len + 3) * (0 + 0 + 3) + 1 + 1) + 1) ≤ 20 * s.B (10^962) := by
      have ha : 0 + (A.publicCodec.len + 3) * (0 + 0 + 3) + 1 + 1 ≤ 14 * s.B (10^960) := by omega
      have hb : Nat.card (Slots n) * (0 + (A.publicCodec.len + 3) * (0 + 0 + 3) + 1 + 1) + 1 ≤ 15 * s.B (10^961) := by
        calc
          _ ≤ s.B (10^960) * (14 * s.B (10^960)) + 1 := Nat.add_le_add (Nat.mul_le_mul hsn ha) le_rfl
          _ = 14 * (s.B (10^960) * s.B (10^960)) + 1 := by ring
          _ ≤ 14 * s.B (10^961) + 1 := Nat.add_le_add (Nat.mul_le_mul_left 14 hmul) le_rfl
          _ ≤ 15 * s.B (10^961) := by have := s.B_pos (10^961); omega
      calc
        _ ≤ s.B (10^960) * (15 * s.B (10^961)) := Nat.mul_le_mul hsn hb
        _ = 15 * (s.B (10^961) * s.B (10^960)) := by ring
        _ ≤ 15 * s.B (10^962) := Nat.mul_le_mul_left 15 hmul2
        _ ≤ 20 * s.B (10^962) := Nat.mul_le_mul_right _ (by decide)
    calc
      _ ≤ 10 * s.B (10^962) + 20 * s.B (10^962) + 1 := Nat.add_le_add (Nat.add_le_add hnz hinc) le_rfl
      _ ≤ 40 * s.B (10^962) := by omega
      _ ≤ s.B (10^980) := s.mul_B_le_ten ((by decide : 40 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide)
  · simp only [z, Subtype.ext_iff]; rfl
private theorem test_ordered :
    Test (width s) (A.codec n).src (s.B (10^980)) (fun g => A.Ordered g.2) := by
  have hblk : block s = s.B (10^950) := rfl
  refine (Test.all fun i => Test.all fun j =>
    (Test.const (k := 0) (i ≤ j)).imp
      ((A.guess_row n i).order_le (A.guess_row n j))).mono ?_
  simp only [Nat.card_fin, Codec.len_option, hblk]
  have hr : A.data.row.len ≤ s.B (10^200) := A.data.row_fast.len_le
  have h1 : s.B (10^200) ≤ s.B (10^950) := s.B_mono (ten_pow_le (by decide))
  have hpos : 1 ≤ s.B (10^950) := s.B_pos (10^950)
  have hmul : s.B (10^950) * s.B (10^950) ≤ s.B (10^951) := s.B_mul_B_le_ten (a := 950) (b := 950) (c := 951) (by decide) (by decide)
  have hmul2 : s.B (10^951) * s.B (10^950) ≤ s.B (10^952) := s.B_mul_B_le_ten (a := 951) (b := 950) (c := 952) (by decide) (by decide)
  have h51 : 1 ≤ s.B (10^951) := s.B_pos (10^951)
  have ha : 0 + ((1 + A.data.row.len + 3) * (0 + 0 + 3) + 1) + 1 + 1 ≤ 20 * s.B (10^950) := by omega
  have hstep1 : s.B (10^950) * (0 + ((1 + A.data.row.len + 3) * (0 + 0 + 3) + 1) + 1 + 1) + 1 ≤
      s.B (10^950) * (20 * s.B (10^950)) + 1 :=
    Nat.add_le_add (Nat.mul_le_mul (le_refl (s.B (10^950))) ha) (le_refl 1)
  have hmul_c : s.B (10^950) * (20 * s.B (10^950)) = 20 * (s.B (10^950) * s.B (10^950)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (s.B (10^950)) 20, Nat.mul_assoc]
  have hb : s.B (10^950) * (0 + ((1 + A.data.row.len + 3) * (0 + 0 + 3) + 1) + 1 + 1) + 1 ≤ 21 * s.B (10^951) :=
    hstep1.trans ((Nat.add_le_add (hmul_c.le.trans (Nat.mul_le_mul_left 20 hmul)) (le_refl 1)).trans (by omega))
  have htop : s.B (10^950) * (21 * s.B (10^951)) = 21 * (s.B (10^951) * s.B (10^950)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (s.B (10^950)) 21, Nat.mul_assoc, Nat.mul_comm (s.B (10^950)) (s.B (10^951))]
  exact (Nat.mul_le_mul (le_refl (s.B (10^950))) hb).trans
    (htop.le.trans ((Nat.mul_le_mul_left 21 hmul2).trans
      (s.mul_B_le_ten (m := 21) (a := 952) (c := 980) ((by decide : 21 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide))))
private theorem test_pure :
    Test (width s) (A.codec n).src (s.B (10^980)) (fun g => A.Pure g.1.1 g.2) := by
  refine ((Test.all fun i =>
    (A.guess_row n i).isSome.test.imp
      ((A.data.key_easy.optionMap.comp (A.guess_row n i)).eq
        (A.guess_key n).some)).mono ?_).congr fun g => ?_
  · simp only [Nat.card_fin, Codec.len_option]
    have hr : A.data.row.len ≤ s.B (10^200) := A.data.row_fast.len_le
    have hk : A.data.key.len ≤ s.B (10^200) := A.data.key_fast.len_le
    have h1 : s.B (10^200) ≤ s.B (10^950) := s.B_mono (ten_pow_le (by decide))
    have hf : fuel s = s.B (10^200) := rfl
    have hpos : 1 ≤ s.B (10^950) := s.B_pos (10^950)
    have hmul : s.B (10^950) * s.B (10^950) ≤ s.B (10^951) := s.B_mul_B_le_ten (a := 950) (b := 950) (c := 951) (by decide) (by decide)
    have hmul2 : s.B (10^951) * s.B (10^950) ≤ s.B (10^952) := s.B_mul_B_le_ten (a := 951) (b := 950) (c := 952) (by decide) (by decide)
    have h60 : s.B (10^950) ≤ s.B (10^951) := s.B_mono (ten_pow_le (by decide))
    have h51 : 1 ≤ s.B (10^951) := s.B_pos (10^951)
    have h52 : s.B (10^951) ≤ s.B (10^952) := s.B_mono (ten_pow_le (by decide))
    have hinner : 0 + (1 + A.data.key.len) * ((1 + A.data.row.len) * 0 + (fuel s + 1) + 0 + 2) + 1 + 1 ≤
        10 * s.B (10^951) := by
      simp only [Nat.mul_zero, Nat.zero_add]
      have ha : 1 + A.data.key.len ≤ 2 * s.B (10^950) := by omega
      have hb : fuel s + 1 + 2 ≤ 4 * s.B (10^950) := by omega
      have hp : (1 + A.data.key.len) * (fuel s + 1 + 2) ≤ 8 * s.B (10^951) := by
        calc
          _ ≤ (2 * s.B (10^950)) * (4 * s.B (10^950)) := Nat.mul_le_mul ha hb
          _ = 8 * (s.B (10^950) * s.B (10^950)) := by ring
          _ ≤ 8 * s.B (10^951) := Nat.mul_le_mul_left 8 hmul
      calc
        (1 + A.data.key.len) * (fuel s + 1 + 2) + 1 + 1 ≤ 8 * s.B (10^951) + 2 := by omega
        _ ≤ 10 * s.B (10^951) := by omega
    have htop : s.B (10^950) * (10 * s.B (10^951)) = 10 * (s.B (10^951) * s.B (10^950)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (s.B (10^950)) 10, Nat.mul_assoc, Nat.mul_comm (s.B (10^950)) (s.B (10^951))]
    exact (Nat.mul_le_mul (le_refl (s.B (10^950))) hinner).trans
      (htop.le.trans ((Nat.mul_le_mul_left 10 hmul2).trans
        (s.mul_B_le_ten ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))))
  · constructor
    · intro h r hr
      obtain ⟨i, hi⟩ := (mem_contents ..).mp hr
      simpa [hi] using h i
    · intro h i
      cases hi : g.2 i with
      | none => simp
      | some r => simpa using h r ((mem_contents ..).mpr ⟨i, hi⟩)
private theorem emissions_row :
    A.publicCodec.Emits (width s) A.data.row.src (s.B (10^260)) A.publicRow := by
  have hextra : Codec.bool.option.Emits (width s) A.data.row.src (s.B (10^250))
      (fun r => extra 1 (A.exp r) (-A.exp r)) := by
    refine .dense ?_ ?_ ?_
    · rintro (_ | (_ | _))
      · exact .const _
      · exact (A.data.exp_easy.neg _ A.data.exp_small).mono (by
          have h1 : 1 ≤ s.B (10^200) := s.B_pos (10^200)
          have ha : fuel s + 2 ≤ 3 * s.B (10^200) := by change s.B (10^200) + 2 ≤ _; omega
          have hb : fuel s + 3 ≤ 4 * s.B (10^200) := by change s.B (10^200) + 3 ≤ _; omega
          calc
            (fuel s + 2) * (fuel s + 3) ≤ (3 * s.B (10^200)) * (4 * s.B (10^200)) := Nat.mul_le_mul ha hb
            _ = 12 * (s.B (10^200) * s.B (10^200)) := by ring
            _ ≤ 12 * s.B (10^201) := Nat.mul_le_mul_left 12
              (s.B_mul_B_le_ten (a := 200) (b := 200) (c := 201) (by decide) (by decide))
            _ ≤ s.B (10^250) := s.mul_B_le_ten ((by decide : 12 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide))
      · exact A.data.exp_easy.mono (s.B_mono (ten_pow_le (by decide)))
    · rintro r (_ | (_ | _))
      · exact Nat.one_le_pow _ _ (by decide)
      · rw [extra, Int.natAbs_neg]
        exact (A.data.exp_small r).trans (Nat.pow_le_pow_right (by decide) (s.B_mono (ten_pow_le (by decide))))
      · rw [extra]
        exact (A.data.exp_small r).trans (Nat.pow_le_pow_right (by decide) (s.B_mono (ten_pow_le (by decide))))
    · rw [Fintype.card_option, Fintype.card_bool]
      exact (by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (by decide)) |> fun h =>
        s.lit_le_B h (ten_pow_pos 250)
  exact (A.data.charge_emits.sumElim hextra).mono (by
    have h1 : fuel s ≤ s.B (10^250) := s.B_mono (ten_pow_le (by decide))
    have hp : 1 ≤ s.B (10^250) := s.B_pos (10^250)
    calc
      fuel s + s.B (10^250) ≤ 2 * s.B (10^250) := by omega
      _ ≤ s.B (10^260) := s.mul_B_le_ten ((by decide : 2 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
private theorem emissions_guessed :
    A.publicCodec.Emits (width s) (A.codec n).src (s.B (10^980))
      (fun g => A.publicSum (contents g.2)) := by
  simp_rw [publicSum, total_contents]
  refine (Codec.Emits.sum fun i => A.emissions_row.optionElim.comp (A.guess_row n i)).mono ?_
  rw [Fintype.card_fin, Nat.mul_zero]
  have h1 := s.B_mono (ten_pow_le (a := 260) (b := 950) (by decide))
  have hp := s.B_pos (10^950)
  have hmul : s.B (10^950) * s.B (10^950) ≤ s.B (10^951) := s.B_mul_B_le_ten (by decide) (by decide)
  have hp1 := s.B_pos (10^951)
  nlinarith [s.mul_B_le_ten (m := 10) (a := 951) (c := 980)
    ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide)]
theorem posting {σ : Type} {w : ℕ} {S : Signals σ} {p : σ → A.Packet}
    (hp : A.packetCodec.Easy w S (amountFuel s) p) :
    A.publicCodec.Emits w S (amountFuel s)
      (fun x => postAt (p x).1 (p x).2.val) :=
  .single hp.fst hp.snd.signed_val (fun _ => (p _).2.property) (s.B_pos _)
private theorem emissions_summary :
    A.publicCodec.Emits (width s) (A.codec n).src (s.B (10^980))
      (fun g => A.summary (A.job n g)) := by
  refine (Codec.Emits.sum fun i => A.posting
    ((A.guess_packet n i).mono (Nat.zero_le _))).mono ?_
  rw [← Nat.card_eq_fintype_card]
  have hsn := slots_card n
  have h1 := s.B_mono (ten_pow_le (a := 220) (b := 960) (by decide))
  have hp := s.B_pos (10^960)
  have hmul : s.B (10^960) * s.B (10^960) ≤ s.B (10^961) := s.B_mul_B_le_ten (by decide) (by decide)
  have hp1 := s.B_pos (10^961)
  nlinarith [s.mul_B_le_ten (m := 10) (a := 961) (c := 980)
    ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide)]
private theorem test_pass :
    Test (width s) (A.codec n).src (s.B (10^1000))
      (fun g => A.Pass (A.job n g) g.2) := by
  have emissions := ((A.emissions_guessed n).add (A.emissions_summary n).neg).mono
    (k' := s.B (10^990)) (by
      have hp : 1 ≤ s.B (10^980) := s.B_pos (10^980)
      have ha : s.B (10^980) + 2 ≤ 3 * s.B (10^980) := by omega
      have hb : s.B (10^980) + 3 ≤ 4 * s.B (10^980) := by omega
      have hmul : s.B (10^980) * s.B (10^980) ≤ s.B (10^981) :=
        s.B_mul_B_le_ten (a := 980) (b := 980) (c := 981) (by decide) (by decide)
      have h81 : s.B (10^980) ≤ s.B (10^981) := s.B_mono (ten_pow_le (by decide))
      calc
        s.B (10^980) + (s.B (10^980) + 2) * (s.B (10^980) + 3)
            ≤ s.B (10^980) + (3 * s.B (10^980)) * (4 * s.B (10^980)) :=
              Nat.add_le_add le_rfl (Nat.mul_le_mul ha hb)
        _ = s.B (10^980) + 12 * (s.B (10^980) * s.B (10^980)) := by ring
        _ ≤ s.B (10^981) + 12 * s.B (10^981) := Nat.add_le_add h81 (Nat.mul_le_mul_left 12 hmul)
        _ = 13 * s.B (10^981) := by ring
        _ ≤ s.B (10^990) := s.mul_B_le_ten (m := 13) (a := 981) (c := 990)
            ((by decide : 13 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide))
  refine ((A.test_sorted n).and ((A.test_ordered n).and ((A.test_pure n).and
    (emissions.test_zero.congr fun _ => sub_eq_zero)))).mono ?_
  have hp : A.publicCodec.len ≤ s.B (10^990) :=
    A.public_fast.len_le.trans (s.B_mono (ten_pow_le (a := 210) (b := 990) (by decide)))
  have h80 : s.B (10^980) ≤ s.B (10^990) := s.B_mono (ten_pow_le (a := 980) (b := 990) (by decide))
  have h90 : 1 ≤ s.B (10^990) := s.B_pos (10^990)
  have hmul1 : s.B (10^990) * s.B (10^990) ≤ s.B (10^991) := s.B_mul_B_le_ten (a := 990) (b := 990) (c := 991) (by decide) (by decide)
  have hmul2 : s.B (10^991) * s.B (10^990) ≤ s.B (10^992) := s.B_mul_B_le_ten (a := 991) (b := 990) (c := 992) (by decide) (by decide)
  have hmul3 : s.B (10^992) * s.B (10^990) ≤ s.B (10^993) := s.B_mul_B_le_ten (a := 992) (b := 990) (c := 993) (by decide) (by decide)
  have hmul4 : s.B (10^993) * s.B (10^990) ≤ s.B (10^994) := s.B_mul_B_le_ten (a := 993) (b := 990) (c := 994) (by decide) (by decide)
  have hmul5 : s.B (10^994) * s.B (10^990) ≤ s.B (10^995) := s.B_mul_B_le_ten (a := 994) (b := 990) (c := 995) (by decide) (by decide)
  have h90_91 : s.B (10^990) ≤ s.B (10^991) := s.B_mono (ten_pow_le (by decide))
  have h91_92 : s.B (10^991) ≤ s.B (10^992) := s.B_mono (ten_pow_le (by decide))
  have h92_93 : s.B (10^992) ≤ s.B (10^993) := s.B_mono (ten_pow_le (by decide))
  have h93_94 : s.B (10^993) ≤ s.B (10^994) := s.B_mono (ten_pow_le (by decide))
  have h94_95 : s.B (10^994) ≤ s.B (10^995) := s.B_mono (ten_pow_le (by decide))
  have h91 : 1 ≤ s.B (10^991) := s.B_pos (10^991)
  have h92 : 1 ≤ s.B (10^992) := s.B_pos (10^992)
  have h93 : 1 ≤ s.B (10^993) := s.B_pos (10^993)
  have h94 : 1 ≤ s.B (10^994) := s.B_pos (10^994)
  have h95 : 1 ≤ s.B (10^995) := s.B_pos (10^995)
  have hzc : Codec.Emits.zeroCost A.publicCodec.len (s.B (10^990)) ≤ 1000 * s.B (10^995) := by
    unfold Codec.Emits.zeroCost Codec.Emits.evalCost
    have he1 : A.publicCodec.len * (s.B (10^990) + s.B (10^990) + 2) + s.B (10^990) + 3 ≤ 8 * s.B (10^991) := by
      have ha : s.B (10^990) + s.B (10^990) + 2 ≤ 4 * s.B (10^990) := by omega
      have hb : A.publicCodec.len * (s.B (10^990) + s.B (10^990) + 2) ≤ 4 * s.B (10^991) := by
        calc
          _ ≤ s.B (10^990) * (4 * s.B (10^990)) := Nat.mul_le_mul hp ha
          _ = 4 * (s.B (10^990) * s.B (10^990)) := by ring
          _ ≤ 4 * s.B (10^991) := Nat.mul_le_mul_left 4 hmul1
      omega
    have he2 : (s.B (10^990) + s.B (10^990) + 2) *
        (A.publicCodec.len * (s.B (10^990) + s.B (10^990) + 2) + s.B (10^990) + 3) ≤ 32 * s.B (10^992) := by
      calc
        _ ≤ (4 * s.B (10^990)) * (8 * s.B (10^991)) := Nat.mul_le_mul (by omega) he1
        _ = 32 * (s.B (10^991) * s.B (10^990)) := by ring
        _ ≤ 32 * s.B (10^992) := Nat.mul_le_mul_left 32 hmul2
    have he3 : s.B (10^990) * ((s.B (10^990) + s.B (10^990) + 2) *
        (A.publicCodec.len * (s.B (10^990) + s.B (10^990) + 2) + s.B (10^990) + 3)) + 2 ≤ 34 * s.B (10^993) := by
      have := (Nat.mul_le_mul (le_refl (s.B (10^990))) he2).trans (by
        calc
          s.B (10^990) * (32 * s.B (10^992)) = 32 * (s.B (10^992) * s.B (10^990)) := by ring
          _ ≤ 32 * s.B (10^993) := Nat.mul_le_mul_left 32 hmul3)
      omega
    have he4 : (s.B (10^990) + s.B (10^990) + 2) *
        (s.B (10^990) * ((s.B (10^990) + s.B (10^990) + 2) *
          (A.publicCodec.len * (s.B (10^990) + s.B (10^990) + 2) + s.B (10^990) + 3)) + 2) + 1 ≤ 137 * s.B (10^994) := by
      have := (Nat.mul_le_mul (show s.B (10^990) + s.B (10^990) + 2 ≤ 4 * s.B (10^990) by omega) he3).trans (by
        calc
          _ = 136 * (s.B (10^993) * s.B (10^990)) := by ring
          _ ≤ 136 * s.B (10^994) := Nat.mul_le_mul_left 136 hmul4)
      omega
    have := (Nat.mul_le_mul (le_refl (s.B (10^990))) he4).trans (by
      calc
        s.B (10^990) * (137 * s.B (10^994)) = 137 * (s.B (10^994) * s.B (10^990)) := by ring
        _ ≤ 137 * s.B (10^995) := Nat.mul_le_mul_left 137 hmul5)
    omega
  have h90_95 : s.B (10^990) ≤ s.B (10^995) := s.B_mono (ten_pow_le (by decide))
  calc
    s.B (10^980) + (s.B (10^980) + (s.B (10^980) + Codec.Emits.zeroCost A.publicCodec.len (s.B (10^990)) + 1) + 1) + 1
        ≤ 1006 * s.B (10^995) := by omega
    _ ≤ s.B (10^1000) := s.mul_B_le_ten (m := 1006) (a := 995) (c := 1000)
        ((by omega : 1006 ≤ 10^4).trans (ten_pow_le_horizon (by decide))) (by decide)
private theorem wt_easy :
    Digits (width s) (A.codec n).src (s.B (10^1100)) (A.wt n) := by
  unfold wt
  simp only [Soup.weights, prod_contents]
  refine (Digits.ite (A.test_pass n)
    (Digits.prod_sign _ (fun i _ => (A.data.weight_easy.optionElim 1).comp (A.guess_row n i)) ?_)
    (Digits.const (k := 0) 0)).mono ?_
  · intro i _ g
    cases g.2 i with
    | none => exact Nat.le_refl _
    | some r =>
      have := A.weight_bound r
      simpa [← Int.ofNat_le, Int.natCast_natAbs] using this
  · rw [Finset.card_univ, Fintype.card_fin, Nat.mul_zero]
    have h1 := s.B_mono (ten_pow_le (a := 200) (b := 1000) (by decide))
    have h2 := s.B_mono (ten_pow_le (a := 950) (b := 1000) (by decide))
    have hp := s.B_pos (10^1000)
    have hmul : s.B (10^1000) * s.B (10^1000) ≤ s.B (10^1001) := s.B_mul_B_le_ten (by decide) (by decide)
    have hp1 := s.B_pos (10^1001)
    nlinarith [s.mul_B_le_ten (m := 20) (a := 1001) (c := 1100)
      ((by decide : 20 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide)]
private theorem wt_bound (g : A.Guess n) : |A.wt n g| ≤ 1 := by
  have small (m : Multiset A.Row) : |A.weights m| ≤ 1 := by
    induction m using Multiset.induction_on with
    | empty => simp [Soup.weights]
    | cons r m ih =>
      rw [Soup.weights, Multiset.map_cons, Multiset.prod_cons, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (A.weight_bound r)).trans ih
  unfold wt
  split
  · exact small _
  · simp
theorem sum_mask {I M : Type} [Fintype I] [AddCommMonoid M]
    (p : I → Prop) [DecidablePred p] (f : I → M) :
    ∑ i, (if p i then f i else 0) = ∑ᶠ i : {i // p i}, f i.val := by
  rw [finsum_eq_sum_of_fintype, ← Fintype.sum_subtype_add_sum_subtype p]
  rw [Finset.sum_eq_zero (fun i (_ : i ∈ (Finset.univ : Finset {i // ¬p i})) => if_neg i.property),
    add_zero]
  exact Finset.sum_congr rfl fun i _ => if_pos i.property
private theorem compiled_sum (j : A.Job) :
    (∑ᶠ g, if A.lab j.index g = A.bits j then A.wt j.index g else 0) =
      A.factor j := by
  let := Fintype.ofFinite (A.Field j.index)
  let := Fintype.ofFinite A.Vec
  rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type,
    Finset.sum_eq_single_of_mem (j.key, j.packets) (Finset.mem_univ _)]
  · simp only [lab, job, wt, ite_true]
    exact sum_mask (A.Pass j) _
  · rintro ⟨k, f⟩ _ h
    refine Finset.sum_eq_zero fun v _ => if_neg ?_
    intro e
    obtain ⟨h₁, h₂⟩ := A.bits_inj _ (k := k) (f := f)
      (k' := j.key) (f' := j.packets) e
    exact h (Prod.ext h₁ h₂)
theorem slabs :
    ∃ S : (n : Index s) → Slab (terminals n),
      (∀ n, (S n).Small (s.B (10^1400)) (s.B 10000)) ∧
      (∀ j : A.Job, (S j.index).value (A.bits j) = A.factor j) := by
  choose S small value using fun n => (A.codec_fast n).slab
    ((A.lab_easy n).mono (Nat.zero_le _)) (A.wt_easy n) (A.wt_bound n)
  refine ⟨S, fun n => (small n).mono ?_
    (s.B_add_lit_le ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by omega : 1000 + 1 ≤ 10000)),
    fun j => (value _ _).trans (A.compiled_sum j)⟩
  have hn : terminals n ≤ s.B (10^961) := by
    change (n.val + 1) * s.B (10^230) ≤ _
    have h1 : n.val + 1 ≤ s.B (10^960) := n.isLt
    have h2 : s.B (10^230) ≤ s.B (10^960) := s.B_mono (ten_pow_le (by decide))
    exact (Nat.mul_le_mul h1 h2).trans (s.B_mul_B_le_ten (a := 960) (b := 960) (c := 961) (by decide) (by decide))
  have h1 : terminals n ≤ s.B (10^1100) := hn.trans (s.B_mono (ten_pow_le (a := 961) (b := 1100) (by decide)))
  have hp : 1 ≤ s.B (10^1100) := s.B_pos (10^1100)
  have ha : terminals n + s.B (10^1100) + 6 ≤ 8 * s.B (10^1100) := by omega
  have h2 : s.B (10^1100) * s.B (10^1100) ≤ s.B (10^1101) := s.B_mul_B_le_ten (a := 1100) (b := 1100) (c := 1101) (by decide) (by decide)
  have h3 : s.B (10^1101) * s.B (10^1100) ≤ s.B (10^1102) := s.B_mul_B_le_ten (a := 1101) (b := 1100) (c := 1102) (by decide) (by decide)
  have h4 : s.B (10^1102) * s.B (10^1100) ≤ s.B (10^1103) := s.B_mul_B_le_ten (a := 1102) (b := 1100) (c := 1103) (by decide) (by decide)
  calc
    (terminals n + s.B (10^1100) + 6) ^ 4 ≤ (8 * s.B (10^1100)) ^ 4 := Nat.pow_le_pow_left ha 4
    _ = 4096 * ((s.B (10^1100) * s.B (10^1100)) * s.B (10^1100) * s.B (10^1100)) := by ring
    _ ≤ 4096 * s.B (10^1103) := Nat.mul_le_mul_left 4096
      ((Nat.mul_le_mul (Nat.mul_le_mul h2 le_rfl) le_rfl).trans ((Nat.mul_le_mul h3 le_rfl).trans h4))
    _ ≤ s.B (10^1400) := s.mul_B_le_ten (m := 4096) (a := 1103) (c := 1400)
        ((by omega : 4096 ≤ 10^4).trans (ten_pow_le_horizon (by decide))) (by decide)
end Starter
public structure Stage (A : Starter s) where
  S : (n : Index s) → Slab (terminals n)
  spec (j : A.Job) : (S j.index).value (A.bits j) = A.factor j
  C : Grammar.Compression s recutIndex 10000 S
namespace Stage
theorem obtain_stage (h : HasCompression) :
    ∃ T, ∀ (s : Scale), T ≤ s.T → ∀ A : Starter s, Nonempty (Stage A) := by
  obtain ⟨T, hT⟩ := h (10^1400) recutIndex 10000 (by decide)
  refine ⟨T, fun s hs A => ?_⟩
  obtain ⟨S, small, spec⟩ := A.slabs
  obtain ⟨C⟩ := hT s hs S terminals_pos small
  exact ⟨⟨S, spec, C⟩⟩
variable {A : Starter s} (E : Stage A)
public abbrev kit (n : Index s) := E.C.kit n
public abbrev gate := E.C.costGate
public def bundle (p : A.Profile) : ℝ :=
  bundleValue (fun j : p => E.kit j.val.index) E.gate
    (fun j => A.bits j.val) (A.temperature p)
public def value (x : s.Input) : ℝ :=
  ∑ᶠ p : {p // A.Allowed x p}, E.bundle p.val
theorem bundle_near (x : s.Input) (p : A.Profile) (h : A.Allowed x p) :
    Near (err (volume s * s.B 1))
      (cash (A.temperature p) * ((∏ j : p, A.factor j.val : ℤ) : ℝ))
      (E.bundle p) := by
  simp_rw [← E.spec]
  exact E.C.near _ (A.sum_terminals h) _ _ (A.temperature_le h)
theorem value_near (x : s.Input) :
    Near (1/4) (A.val x) (E.value x) := by
  let := Fintype.ofFinite A.Job
  rw [show (1:ℝ)/4 = err 2 by norm_num [err], A.val_eq, value,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact Near.sum_budget (fun p _ => E.bundle_near x _ p.property)
    (by rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; exact A.profile_card x)
    (by
      have h2 : 2 ≤ volume s := by
        unfold volume
        have h1 : 2 ≤ s.B 1 := s.two_le_B le_rfl
        have hrec : 1 ≤ recutIndex := by
          rw [recutIndex]
          have h1 : gap / 2 ≤ gap := Nat.div_le_self _ _
          have h2 : gap + 1 ≤ peak :=
            (Nat.add_le_add (le_refl gap) gap_pos).trans (by
              rw [gap_eq, peak_eq]; exact add_ten_pow_le (a := 900) (b := 900) (c := 1000) (by decide) (by decide))
          omega
        exact (h1.trans (s.B_mono hrec)).trans (Nat.le_mul_of_pos_left _ s.N_pos)
      calc
        volume s + 2 ≤ 2 * volume s := by omega
        _ = s.N * (2 * s.B recutIndex) := by unfold volume; ring
        _ ≤ s.N * (s.B 1 * s.B recutIndex) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (s.two_le_B le_rfl))
        _ = volume s * s.B 1 := by unfold volume; ring)
public abbrev State (j : A.Job) := (E.kit j.index).Cfg (A.bits j)
public def cost (p : A.Profile) (v : Jobs.Choices E.State p) :=
  ∑ j : p, (E.kit j.val.index).cost (v j).rows
public def Accept (p : A.Profile) (v : Jobs.Choices E.State p) :=
  E.gate.Accept (A.temperature p) (E.cost p v)
public def exponent (p : A.Profile) (v : Jobs.Choices E.State p) :=
  E.gate.exponent (A.temperature p) (E.cost p v)
public def term (p : A.Profile) (v : Jobs.Choices E.State p) : ℝ :=
  cash (E.exponent p v) *
    ((∏ j : p, (E.kit j.val.index).weight (v j).rows : ℤ) : ℝ)
theorem bounds {x : s.Input} {p : A.Profile} (h : A.Allowed x p)
    {v : Jobs.Choices E.State p} (hv : E.Accept p v) :
    (∑ j : p, (v j).rows.card ≤ volume s * s.B 1) ∧
    -(s.D : ℤ) ≤ E.exponent p v ∧ E.exponent p v ≤ 0 :=
  E.C.bounds _ (A.sum_terminals h) _ _ (A.temperature_le h) v hv
theorem bundle_eq (p : A.Profile) :
    E.bundle p = ∑ᶠ v : {v // E.Accept p v}, E.term p v.val := by
  let : DecidableEq p := fun _ _ => propDecidable _
  simp only [bundle, bundleValue]
  rw [Starter.sum_mask]
  rfl
end Stage
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBRows ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
variable {flavor : Flavor} [Working flavor]
open Classical
variable {s : Scale}
public def first (s : Scale) : Fin (tape s) := ⟨0, s.B_pos _⟩
namespace Starter
variable (A : Starter s)
public abbrev Worker := A.Key × Index s
public def worker (j : A.Job) : A.Worker := (j.key, j.index)
public def blank : A.Packet := (A.hot, ⟨0, Nat.zero_le _⟩)
end Starter
namespace Stage
variable {A : Starter s} (E : Stage A)
public abbrev Tile := Σ n, (E.kit n).R
public abbrev Color := Σ n, (E.kit n).K
public def tileBit (t : E.Tile) := (E.kit t.1).bit t.2
public def label (t : E.Tile) :=
  ((E.kit t.1).terminal t.2).map (terminal _).symm
public def slot (t : E.Tile) : Slots t.1 := (E.label t).elim 0 Prod.fst
public def position (t : E.Tile) := (E.label t).map Prod.snd
theorem slot_position (t : E.Tile) (i : Slots t.1) (b : Fin (tape s)) :
    E.slot t = i ∧ E.position t = some b ↔
      (E.kit t.1).terminal t.2 = some (terminal _ (i, b)) := by
  obtain ht | ⟨a, ht⟩ := Option.eq_none_or_eq_some ((E.kit t.1).terminal t.2)
  · simp [slot, position, label, ht]
  · obtain ⟨⟨_, _⟩, rfl⟩ := (terminal _).surjective a
    simp [slot, position, label, ht]
public def Anchor (t : E.Tile) := E.position t = some (first s)
public abbrev Raw := (A.Key × E.Tile) × A.Packet
public def Allowed (r : E.Raw) := ¬ E.Anchor r.1.2 → r.2 = A.blank
public abbrev Row := {r // E.Allowed r}
public def key (r : E.Row) := r.val.1.1
public def tile (r : E.Row) := r.val.1.2
public def packet (r : E.Row) := r.val.2
public def tag (r : E.Row) : A.Worker := (E.key r, (E.tile r).1)
public def decorate (j : A.Job) (r : (E.kit j.index).R) : E.Row :=
  let t : E.Tile := ⟨j.index, r⟩
  ⟨((j.key, t), if E.Anchor t then j.packets (E.slot t) else A.blank), fun h => if_neg h⟩
public def emit (j : A.Job) (v : E.State j) : Multiset E.Row :=
  v.rows.map (E.decorate j)
theorem emit_tagged (j : A.Job) (v : E.State j) :
    ∀ r ∈ E.emit j v, E.tag r = A.worker j := by
  intro r hr
  obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hr
  rfl
theorem emit_ne (j : A.Job) (v : E.State j) : E.emit j v ≠ 0 := by
  intro e
  have := v.valid.roots
  simp [emit] at e
  simp [Knit.roots, e] at this
private theorem tile_inj (n : Index s) :
    Function.Injective (fun r => (⟨n, r⟩:E.Tile)) := by
  intro x y h; cases h; rfl
theorem faithful : Jobs.Faithful A.worker E.tag E.emit where
  tagged := E.emit_tagged
  ne := E.emit_ne
  separates i j v w e := by
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero (E.emit_ne i v)
    have hj : r ∈ E.emit j w := e ▸ hr
    have he := (E.emit_tagged i v r hr).symm.trans (E.emit_tagged j w r hj)
    rcases i with ⟨k, n, f⟩
    rcases j with ⟨k', m, g⟩
    cases he
    have hm := congrArg (Multiset.map E.tile) e
    rw [emit, emit, Multiset.map_map, Multiset.map_map] at hm
    have hrows : v.rows = w.rows := Multiset.map_injective (E.tile_inj n) hm
    have hn : v.rows ≠ 0 := by
      intro h
      have := E.emit_ne _ v
      simp [emit, h] at this
    have hb : A.bits ⟨k, n, f⟩ = A.bits ⟨k, n, g⟩ :=
      (Knit.existsUnique_valid v.valid.bal v.valid.roots.le hn).unique v.valid (by
        rw [hrows]; exact w.valid)
    exact congrArg _ (A.bits_inj n hb).2
  inj j v w e := by
    exact Knit.Cfg.ext _ (Multiset.map_injective (f := E.decorate j)
      (fun _ _ he => E.tile_inj j.index (congrArg E.tile he)) e)
variable {n : Index s}
private theorem each {x : Terminals n → Bool} {V : Type} [Finite V]
    (f : V → (E.kit n).R)
    (h : (E.kit n).Valid x (Multiset.tab f)) (i : Slots n) (b : Fin (tape s)) :
    ∃! a : V, E.slot ⟨n, f a⟩ = i ∧ E.position ⟨n, f a⟩ = some b := by
  obtain ⟨G, hm⟩ := h.exists_match rfl
  simp_rw [E.slot_position]
  exact (h.sound rfl hm).2.each _
theorem position_sum {x : Terminals n → Bool} {m : Multiset (E.kit n).R}
    (h : (E.kit n).Valid x m) {M : Type} [AddCommMonoid M]
    (b : Fin (tape s)) (q : Slots n → Bool → M) :
    (m.map fun r =>
      if E.position ⟨n, r⟩ = some b then
        q (E.slot ⟨n, r⟩) ((E.kit n).bit r) else 0).sum =
      ∑ i, q i (x (terminal n (i, b))) := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  rw [Multiset.map_tab, Multiset.sum_tab]
  calc
    _ = ∑ a, ∑ i : Slots n, if E.slot ⟨n, f a⟩ = i ∧ E.position ⟨n, f a⟩ = some b then
          q i ((E.kit n).bit (f a)) else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single_of_mem (E.slot ⟨n, f a⟩) (Finset.mem_univ _)]
        · simp
        · exact fun i _ hi => if_neg fun e => hi e.1.symm
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        obtain ⟨a, ha, hu⟩ := E.each f h i b
        rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _), if_pos ha]
        · rw [Knit.exposes_tab.mp h.exposes a _ ((E.slot_position ..).mp ha)]
        · exact fun c _ hc => if_neg fun e => hc (hu c e)
theorem anchor_sum (j : A.Job) (v : E.State j)
    {M : Type} [AddCommMonoid M] (g : A.Packet → M) :
    Jobs.total (fun r => if E.Anchor (E.tile r) then g (E.packet r) else 0) (E.emit j v) =
      ∑ i, g (j.packets i) := by
  refine Eq.trans ?_ (E.position_sum v.valid (first s) (fun i _ => g (j.packets i)))
  change ((v.rows.map (E.decorate j)).map _).sum = _
  rw [Multiset.map_map]
  congr 2
  funext r
  simp only [Function.comp_apply, packet, tile, decorate, Anchor]
  split <;> simp_all
public abbrev Query (s : Scale) := Fin (tape s) × Bool
public abbrev Token (s : Scale) := Index s × Query s
public def addressEmb (n : Index s) : Slots n ↪ Index s := Fin.castLEEmb n.isLt
public def address (t : E.Tile) := addressEmb _ (E.slot t)
public def vote (z a : Bool) : ℤ := if z = a then 1 else 0
public def ballot (r : E.Row) (q : Query s) : ℤ :=
  (if E.position (E.tile r) = some q.1 then vote q.2 (E.tileBit (E.tile r)) else 0) -
  (if E.Anchor (E.tile r) then vote q.2 (A.word (E.key r) (E.packet r) q.1) else 0)
public def token (r : E.Row) (q : Token s) : ℤ :=
  if q.1 = E.address (E.tile r) then E.ballot r q.2 else 0
private theorem token_jobs (j : A.Job)
    {x : Terminals j.index → Bool} {m : Multiset (E.kit j.index).R}
    (h : (E.kit j.index).Valid x m)
    (k : Index s) (b : Fin (tape s)) (z : Bool) :
    Jobs.total (fun r => E.token r (k, b, z)) (m.map (E.decorate j)) =
    ∑ i : Slots j.index, if k = addressEmb _ i then
      vote z (x (terminal _ (i, b))) -
      vote z (A.bits j (terminal _ (i, b))) else 0 := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  have ho := E.position_sum h b fun i z' => if k = addressEmb _ i then vote z z' else 0
  have he := E.position_sum h (first s) fun i _ =>
    if k = addressEmb _ i then vote z (A.bits j (terminal _ (i, b))) else 0
  simp only [Multiset.map_tab, Multiset.sum_tab] at ho he
  refine Eq.trans ?_ ((congrArg₂ (· - ·) ho he).trans ?_)
  · rw [← Finset.sum_sub_distrib]
    change (Multiset.map (fun r => E.token r (k, b, z)) (Multiset.map (E.decorate j) (Multiset.tab f))).sum = _
    simp only [Multiset.map_tab, Multiset.sum_tab]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [token, ballot, decorate, packet, tile, key, tileBit, Anchor, A.bits_terminal]
    simp only [address]
    by_cases ha : k = addressEmb j.index (E.slot ⟨j.index, f a⟩)
    · by_cases hh : E.position ⟨j.index, f a⟩ = some (first s) <;> simp [ha, hh]; rfl
    · simp [ha]
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split <;> simp
public def TokensPass (m : Multiset E.Row) :=
  ∀ q, Jobs.total (fun r => E.token r q) m ≤ 0
theorem tokens_iff (j : A.Job)
    {x : Terminals j.index → Bool} {m : Multiset (E.kit j.index).R}
    (h : (E.kit j.index).Valid x m) :
    E.TokensPass (m.map (E.decorate j)) ↔ x = A.bits j := by
  constructor
  · intro hpass
    funext t
    obtain ⟨⟨i, b⟩, rfl⟩ := (terminal _).surjective t
    have := hpass (addressEmb _ i, b, x (terminal _ (i, b)))
    rw [E.token_jobs j h] at this
    simp only [EmbeddingLike.apply_eq_iff_eq] at this
    by_contra hn
    simp [vote, hn] at this
  · intro e
    rintro ⟨k, b, z⟩
    rw [E.token_jobs j h, e]
    simp
public def tint (n : Index s) (o : Socket (E.kit n).K) : Socket E.Color :=
  (⟨n, o.1⟩, ⟨n, o.2⟩)
public def socket (t : E.Tile) (p : Port) :=
  E.tint _ ((E.kit t.1).sock t.2 p)
public def root (t : E.Tile) : ℤ :=
  if (E.kit t.1).terminal t.2 = some ⟨0, (E.kit t.1).pos⟩ then 1 else 0
theorem root_nonneg (t : E.Tile) : 0 ≤ E.root t := by
  unfold root; split <;> decide
public abbrev roots := Jobs.total (fun r => E.root (E.tile r))
public abbrev Balanced := Bal (E.socket ∘ E.tile)
variable {V : Type} [Fintype V]
theorem bal_iff (g : V → E.Row) (f : V → (E.kit n).R)
    (he : ∀ a, E.tile (g a) = ⟨n, f a⟩) :
    E.Balanced (Multiset.tab g) ↔ Bal (E.kit n).sock (Multiset.tab f) := by
  rw [Balanced, Bal, Bal, sockets_tab, sockets_tab,
      ← inBal_map (s := Multiset.tab (onPorts (E.kit n).sock f)) (E.tint n) (fun _ => rfl) ?_,
      Multiset.map_tab]
  · unfold onPorts
    simp only [Function.comp_apply, he]
    rfl
  · rintro ⟨_, _⟩ ⟨_, _⟩ e; cases e; rfl
theorem roots_eq (g : V → E.Row) (f : V → (E.kit n).R)
    (he : ∀ a, E.tile (g a) = ⟨n, f a⟩) :
    E.roots (Multiset.tab g) = (E.kit n).roots (Multiset.tab f) := by
  rw [Knit.roots, Multiset.map_tab, Multiset.count_tab,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  change ((Multiset.tab g).map _).sum = _
  rw [Multiset.map_tab, Multiset.sum_tab]
  simp only [he]
  simp only [root, ← Finset.sum_filter]
  simp
theorem balanced_emit (j : A.Job) (v : E.State j) : E.Balanced (E.emit j v) := by
  rcases v with ⟨m, h⟩
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [emit, Multiset.map_tab]
  exact (E.bal_iff _ f (fun _ => rfl)).mpr h.bal
theorem roots_emit (j : A.Job) (v : E.State j) : E.roots (E.emit j v) = 1 := by
  rcases v with ⟨m, h⟩
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [emit, Multiset.map_tab]
  rw [E.roots_eq _ f (fun _ => rfl), h.roots, Int.ofNat_one]
public abbrev Local := Socket E.Color ⊕ Token s
public def check (r : E.Row) : E.Local → ℤ :=
  Sum.elim (socketCharge (E.socket ∘ E.tile) r) (E.token r)
public def Good (m : Multiset E.Row) :=
  ∀ c : E.Local, Jobs.total (fun r => E.check r c) m ≤ 0
theorem good_iff (m : Multiset E.Row) : E.Good m ↔ E.Balanced m ∧ E.TokensPass m := by
  rw [Balanced, ← socketCharge_le_iff]
  obtain ⟨V, _, g, rfl⟩ := Multiset.exists_tab m
  simp only [Good, Sum.forall, check, Sum.elim_inl, Sum.elim_inr, TokensPass, Jobs.total,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, Multiset.map_tab, Multiset.sum_tab,
    Finset.sum_apply]
  refine and_congr_right fun _ => forall_congr' fun q => ?_
  change (∑ i, E.token (g i) q) ≤ 0 ↔ (Multiset.map (fun r => E.token r q) (Multiset.tab g)).sum ≤ 0
  simp only [Multiset.map_tab, Multiset.sum_tab]
theorem good_emit (j : A.Job) (v : E.State j) : E.Good (E.emit j v) :=
  (E.good_iff _).mpr ⟨E.balanced_emit _ _, (E.tokens_iff j v.valid).mpr rfl⟩
theorem decode (w : A.Worker) (m : Multiset E.Row) (hne : m ≠ 0)
    (hp : ∀ r ∈ m, E.tag r = w) (hr : E.roots m ≤ 1) (hg : E.Good m) :
    ∃ j, A.worker j = w ∧ ∃ v, E.emit j v = m := by
  rcases w with ⟨k, n⟩
  obtain ⟨V, _, g, rfl⟩ := Multiset.exists_tab m
  obtain ⟨hb, ht⟩ := (E.good_iff _).mp hg
  have htag (a) := hp (g a) (Multiset.mem_tab.mpr ⟨a, rfl⟩)
  choose f hf using show ∀ a, ∃ r, E.tile (g a) = ⟨n, r⟩ from by
    intro a
    have he : (E.tile (g a)).1 = n := congrArg Prod.snd (htag a)
    subst n; exact ⟨_, rfl⟩
  rw [E.roots_eq g f hf] at hr
  obtain ⟨x, hx⟩ := (Knit.existsUnique_valid ((E.bal_iff g f hf).mp hb)
    (by omega) (by simpa [← Multiset.card_eq_zero] using hne)).exists
  choose pick _ hpick using fun i => E.each f hx i (first s)
  let j : A.Job := ⟨k, n, fun i => E.packet (g (pick i))⟩
  have decorated : (Multiset.tab f).map (E.decorate j) = Multiset.tab g := by
    rw [Multiset.map_tab]
    refine congrArg Multiset.tab (funext fun a => Subtype.ext
      (Prod.ext (Prod.ext (congrArg Prod.fst (htag a)).symm (hf a).symm) ?_))
    let t : E.Tile := ⟨n, f a⟩
    change (if E.Anchor t then E.packet (g (pick (E.slot t))) else A.blank) = E.packet (g a)
    split
    · rename_i ha; rw [← hpick (E.slot t) a ⟨rfl, ha⟩]
    · rename_i ha
      refine ((g a).property ?_).symm
      change ¬ E.Anchor (E.tile (g a))
      rw [hf]; exact ha
  have bits := (E.tokens_iff j hx).mp (by rw [decorated]; exact ht)
  subst x
  exact ⟨j, rfl, ⟨_, hx⟩, decorated⟩
end Stage
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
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

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Dual.Separation ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual
variable {I : Type} [Fintype I]
section Arithmetic
open NumberField
variable {K : Type} [Field K] [NumberField K]
omit [Fintype I] in
lemma coeff_mem (S : Submodule ℂ (I → ℂ)) (x : I → 𝓞 K)
    (hx : ∀ σ : K →+* ℂ, (fun i => σ (x i)) ∈ S)
    (j : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) :
    (fun i => ((RingOfIntegers.basis K).repr (x i) j : ℂ)) ∈ S := by
  classical
  let a := (integralBasis K).traceDual j
  have eq : (fun i => ((RingOfIntegers.basis K).repr (x i) j : ℂ)) =
      ∑ σ : K →ₐ[ℚ] ℂ, σ a • (fun i => σ (x i)) := by
    funext i
    have h := (integralBasis K).traceDual.traceDual_repr_apply (algebraMap _ _ (x i)) j
    rw [Module.Basis.traceDual_traceDual, integralBasis_repr_apply,
      Algebra.traceForm_apply, mul_comm] at h
    have h' := congrArg (algebraMap ℚ ℂ) h
    rw [trace_eq_sum_embeddings] at h'
    simpa [a] using h'
  rw [eq]
  exact S.sum_mem fun σ _ => S.smul_mem _ (hx σ.toRingHom)
lemma annihilate_integral (S : Submodule ℂ (I → ℂ))
    (f : I → ℤ) (m : ℤ) (hm : 0 < m)
    (div : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ S → m ∣ f ⬝ᵥ z)
    (g : I → ℝ)
    (dot : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ S →
      ((f ⬝ᵥ z : ℤ) : ℝ) = g ⬝ᵥ fun i => (z i : ℝ))
    (x : I → K) (int : ∀ i, IsIntegral ℤ (x i))
    (hx : ∀ σ : K →+* ℂ, (fun i => σ (x i)) ∈ S)
    (small : ∀ σ : K →+* ℂ, ‖∑ i, (g i : ℂ) * σ (x i)‖ < m) :
    ∑ i, (f i : K) * x i = 0 := by
  let y (i) : 𝓞 K := ⟨x i, int i⟩
  have : ∃ b : 𝓞 K, ∑ i, f i • y i = m • b := by
    let e := (RingOfIntegers.basis K).equivFun
    have hd (j) : m ∣ e (∑ i, f i • y i) j := by
      rw [map_sum, Finset.sum_apply]
      simp only [map_smul, Pi.smul_apply, smul_eq_mul]
      exact div (fun i => e (y i) j)
        (by simpa only [e, Module.Basis.equivFun_apply] using coeff_mem S y hx j)
    choose c hc using hd
    refine ⟨e.symm c, e.injective ?_⟩
    rw [map_smul, e.apply_symm_apply]
    exact funext hc
  obtain ⟨b, hb⟩ := this
  have eq : ∑ i, (f i : K) * x i = (m : K) * b := by
    have h := congrArg (algebraMap (𝓞 K) K) hb
    simp only [zsmul_eq_mul, map_sum, map_mul, map_intCast] at h
    exact h
  suffices b = 0 by rw [eq, this]; simp
  by_contra hn
  obtain ⟨σ, hσ⟩ := exists_conjugate_one_le_norm hn
  apply (small σ).not_ge
  have agree : (∑ i, (f i : ℂ) * σ (x i)) = ∑ i, (g i : ℂ) * σ (x i) := by
    let B := RingOfIntegers.basis K
    have expn (i) : σ (x i) = ∑ j, (B.repr (y i) j : ℂ) * σ (B j) := by
      have h := congrArg (σ.comp (algebraMap (𝓞 K) K)) (B.sum_repr (y i)).symm
      simp only [map_sum, zsmul_eq_mul, map_mul, map_intCast] at h
      exact h
    simp only [expn, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    congr 1
    have h := congrArg Complex.ofReal (dot (fun i => B.repr (y i) j) (coeff_mem S y hx j))
    simpa [dotProduct] using h
  rw [← agree]
  have e : (∑ i, (f i : ℂ) * σ (x i)) = (m : ℂ) * σ b := by
    simpa only [map_sum, map_mul, map_intCast] using congrArg σ eq
  rw [e, norm_mul, Complex.norm_intCast, abs_of_pos (by positivity)]
  exact le_mul_of_one_le_right (by positivity) hσ
set_option synthInstance.maxHeartbeats 80000 in
lemma annihilate_atom (S : Submodule ℂ (I → ℂ))
    (f : I → ℤ) (m : ℤ) (hm : 0 < m)
    (div : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ S → m ∣ f ⬝ᵥ z)
    (g : I → ℝ)
    (dot : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ S →
      ((f ⬝ᵥ z : ℤ) : ℝ) = g ⬝ᵥ fun i => (z i : ℝ))
    (x : I → qbar) (int : ∀ i, IsIntegral ℤ (x i))
    (hx : ∀ σ : qbar →+* ℂ, (σ ∘ x) ∈ S)
    (small : ∀ σ : qbar →+* ℂ, ‖∑ i, (g i : ℂ) * σ (x i)‖ < m) :
    (fun i => (f i : qbar)) ⬝ᵥ x = 0 := by
  let E := IntermediateField.adjoin ℚ (Set.range x)
  have fd : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin
    (fun _ _ => Algebra.IsIntegral.isIntegral _)
  have : NumberField E := @NumberField.mk _ _ _ fd
  let y : I → E := fun i => ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  have ext (σ : E →+* ℂ) : ∃ τ : qbar →+* ℂ, ∀ i, σ (y i) = τ (x i) := by
    let := σ.toAlgebra
    have : Algebra.IsAlgebraic E qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) E
    let g : qbar →ₐ[E] ℂ := IsAlgClosed.lift
    exact ⟨g.toRingHom, fun i => (g.commutes (y i)).symm⟩
  have h : ∑ i, (f i : E) * y i = 0 := by
    apply annihilate_integral S f m hm div g dot
    · intro i
      exact (isIntegral_algHom_iff (E.val.restrictScalars ℤ) E.val.injective).mp (int i)
    · intro σ
      obtain ⟨τ, ht⟩ := ext σ
      simp only [ht]
      exact hx τ
    · intro σ
      obtain ⟨τ, ht⟩ := ext σ
      simp only [ht]
      exact small τ
  have h' := congrArg E.val h
  simp only [map_sum, map_mul, map_intCast, map_zero] at h'
  exact h'
end Arithmetic
omit [Fintype I] in
lemma points_zero (T : Submodule ℂ (I → ℂ)) :
    (fun i => ((0 : I → ℤ) i : ℂ)) ∈ T := by
  simp only [Pi.zero_apply, Int.cast_zero]
  exact T.zero_mem
lemma points_retract (T : Submodule ℂ (I → ℂ)) :
    ∃ p : (I → ℤ) →ₗ[ℤ] (I → ℤ), (∀ z, (fun i => (p z i : ℂ)) ∈ T) ∧
      ∀ z, (fun i => (z i : ℂ)) ∈ T → p z = z := by
  let c : (I → ℤ) →ₗ[ℤ] (I → ℂ) :=
    ⟨⟨fun z i => z i, by intros; ext; simp⟩, by intros; ext; simp⟩
  let q := T.mkQ.restrictScalars ℤ ∘ₗ c
  have : Module.IsTorsionFree ℤ ((I → ℂ) ⧸ T) := Module.IsTorsionFree.trans ℂ
  obtain ⟨g, hg⟩ := q.rangeRestrict.exists_rightInverse_of_surjective q.range_rangeRestrict
  have ker (z) : q.rangeRestrict z = 0 ↔ (fun i => (z i : ℂ)) ∈ T := by
    rw [Subtype.ext_iff]; exact Submodule.Quotient.mk_eq_zero _
  refine ⟨LinearMap.id - g ∘ₗ q.rangeRestrict, fun z => (ker _).mp ?_, fun z hz => ?_⟩
  · rw [LinearMap.sub_apply, map_sub, sub_eq_zero]
    exact (DFunLike.congr_fun hg (q.rangeRestrict z)).symm
  · simp [(ker z).mpr hz]
lemma extend_integer (T : Submodule ℂ (I → ℂ)) (g : I → ℝ)
    (int : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ T →
      ∃ a : ℤ, (g ⬝ᵥ fun i => (z i : ℝ)) = a) :
    ∃ f : I → ℤ, ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ T →
      ((f ⬝ᵥ z : ℤ) : ℝ) = g ⬝ᵥ fun i => (z i : ℝ) := by
  classical
  obtain ⟨p, hp, hp'⟩ := points_retract T
  choose f hf using fun i => int _ (hp (Pi.single i 1))
  refine ⟨f, fun z hz => ?_⟩
  have e : ∑ i, z i • p (Pi.single i 1) = z := by
    simp only [← map_smul, ← map_sum]
    rw [show ∑ i, z i • Pi.single i (1:ℤ) = z from by ext; simp [Pi.single_apply]]
    exact hp' z hz
  simp only [dotProduct, Int.cast_sum, Int.cast_mul, ← hf, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  nth_rw 2 [← e]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
public def mesh (S T : Submodule ℂ (I → ℂ)) (D Q : ℤ) : AddSubgroup (I → ℝ) where
  carrier := {x | ∃ z d : I → ℤ, (fun i => (z i : ℂ)) ∈ S ∧ (fun i => (d i : ℂ)) ∈ T ∧
    ∀ i, x i = (z i : ℝ) / D + Q * d i}
  zero_mem' := ⟨0, 0, points_zero _, points_zero _, by simp⟩
  add_mem' := by
    rintro x y ⟨z, d, hz, hd, hx⟩ ⟨w, c, hw, hc, hy⟩
    refine ⟨z+w, d+c, ?_, ?_, ?_⟩
    · simp only [Pi.add_apply, Int.cast_add]
      exact S.add_mem hz hw
    · simp only [Pi.add_apply, Int.cast_add]
      exact T.add_mem hd hc
    · intro i
      simp only [Pi.add_apply, Int.cast_add, hx, hy, add_div]
      ring
  neg_mem' := by
    rintro x ⟨z, d, hz, hd, hx⟩
    refine ⟨-z, -d, ?_, ?_, ?_⟩
    · simp only [Pi.neg_apply, Int.cast_neg]
      exact S.neg_mem hz
    · simp only [Pi.neg_apply, Int.cast_neg]
      exact T.neg_mem hd
    · intro i
      simp only [Pi.neg_apply, Int.cast_neg, hx]
      ring
theorem mesh_separate_restricted [Arith.TransferLaws]
    (S T : Submodule ℂ (I → ℂ)) (sub : S ≤ T) (Y : I → ℝ)
    (D Q : ℤ) (hD : 0 < D) (hQ : 0 < Q)
    (H B : ℝ) (hH : 0 < H)
    (hgap : (Fintype.card I : ℝ) * H * B < D)
    (hfar : ¬ ∃ z d : I → ℤ, (fun i => (z i : ℂ)) ∈ S ∧ (fun i => (d i : ℂ)) ∈ T ∧
      ∀ i, |Y i - z i / D - Q * d i| ≤ (Fintype.card I : ℝ)^2/H) :
    ∃ (f : I → ℤ) (g : I → ℝ), (∀ i, |g i| ≤ Q * H) ∧ g ⬝ᵥ Y ≠ 0 ∧
      (∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ T →
        ((f ⬝ᵥ z : ℤ) : ℝ) = g ⬝ᵥ fun i => (z i : ℝ)) ∧
      ∀ x : I → qbar, (∀ i, IsIntegral ℤ (x i)) →
        (∀ (σ : qbar →+* ℂ) i, ‖σ (x i)‖ ≤ B) →
        (∀ σ : qbar →+* ℂ, σ ∘ x ∈ S) →
        (fun i => (f i : qbar)) ⬝ᵥ x = 0 := by
  classical
  have Dpos : 0 < (D:ℝ) := by exact_mod_cast hD
  have Qpos : 0 < (Q:ℝ) := by exact_mod_cast hQ
  obtain ⟨y, hy, hdual, hnon⟩ : ∃ y : I → ℝ, (∀ i, |y i| ≤ H) ∧
      (∀ x ∈ mesh S T D Q, ∃ a : ℤ, y ⬝ᵥ x = a) ∧
      y ⬝ᵥ Y ≠ 0 := by
    by_contra! bad
    obtain ⟨x, ⟨z, d, hz, hd, heq⟩, hx⟩ :=
      Arith.TransferLaws.real (mesh S T D Q).toIntSubmodule
        Y H hH (fun y hy hd => ⟨0, by rw [bad y hy hd]; norm_num⟩)
    refine hfar ⟨z, d, hz, hd, fun i => ?_⟩
    rw [sub_sub, ← heq, abs_sub_comm]
    exact (norm_le_pi_norm (x - Y) i).trans hx
  let g := (Q : ℝ) • y
  have hsmall (i) : |g i| ≤ Q * H := by
    simp only [g, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos Qpos]
    exact mul_le_mul_of_nonneg_left (hy i) Qpos.le
  obtain ⟨f, dot⟩ := extend_integer T g fun z hz => by
    simp only [g, smul_dotProduct, ← dotProduct_smul]
    exact hdual _ ⟨0, z, points_zero _, hz, by simp⟩
  refine ⟨f, g, hsmall, ?_, dot, ?_⟩
  · unfold g
    rw [smul_dotProduct, smul_eq_mul]
    exact mul_ne_zero Qpos.ne' hnon
  intro x xint xhouse hx
  refine annihilate_atom S f (Q * D) (mul_pos hQ hD) ?_ g (fun z hz => dot z (sub hz)) x xint hx ?_
  · intro z hz
    have hm : (D : ℝ)⁻¹ • (fun i => (z i : ℝ)) ∈ mesh S T D Q :=
      ⟨z, 0, hz, points_zero _, by simp [div_eq_inv_mul]⟩
    obtain ⟨a, ha⟩ := hdual _ hm
    rw [dotProduct_smul, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ Dpos.ne'] at ha
    refine ⟨a, ?_⟩
    apply_fun (fun z : ℤ => (z : ℝ))
    · simp only [dot z (sub hz), g, smul_dotProduct, ha, smul_eq_mul, Int.cast_mul, mul_assoc]
    · exact Int.cast_injective
  · intro σ
    rw [Int.cast_mul]
    calc
      _ ≤ ∑ _i : I, Q * H * B := by
        refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hsmall i) (xhouse σ i) (norm_nonneg _) (by positivity)
      _ = Q * ((Fintype.card I : ℝ) * H * B) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ < _ := mul_lt_mul_of_pos_left hgap Qpos
theorem mesh_separate [Arith.TransferLaws]
    (S : Submodule ℂ (I → ℂ)) (Y : I → ℤ)
    (D Q : ℤ) (hD : 0 < D) (hQ : 0 < Q)
    (H B : ℝ) (hH : 0 < H)
    (hgap : (Fintype.card I : ℝ) * H * B < D)
    (hfar : ¬ ∃ z d : I → ℤ, (fun i => (z i : ℂ)) ∈ S ∧
      ∀ i, |(Y i : ℝ) - z i / D - Q * d i| ≤ (Fintype.card I : ℝ)^2/H) :
    ∃ f : I → ℤ, (∀ i, |(f i : ℝ)| ≤ Q * H) ∧ f ⬝ᵥ Y ≠ 0 ∧
      ∀ x : I → qbar, (∀ i, IsIntegral ℤ (x i)) →
        (∀ (σ : qbar →+* ℂ) i, ‖σ (x i)‖ ≤ B) →
        (∀ σ : qbar →+* ℂ, σ ∘ x ∈ S) →
        (fun i => (f i : qbar)) ⬝ᵥ x = 0 := by
  classical
  obtain ⟨f, g, hsmall, hnon, dot, ann⟩ := mesh_separate_restricted S ⊤ le_top
    (fun i => (Y i : ℝ)) D Q hD hQ H B hH hgap (by
      rintro ⟨z, d, hz, -, he⟩; exact hfar ⟨z, d, hz, he⟩)
  refine ⟨f, ?_, ?_, ann⟩
  · intro i
    have : (f i : ℝ) = g i := by
      simpa [dotProduct, Pi.single_apply] using dot (Pi.single i 1) trivial
    rw [this]; exact hsmall i
  · rw [← dot Y trivial] at hnon
    exact_mod_cast hnon
end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Layout ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
public structure Layout (S X : Type) where
  rel : S → X → X → Prop
  equivalence (s : S) : Equivalence (rel s)
  separate : ∀ {x y}, (∀ s, rel s x y) → x = y
  glue : ∀ (_ : X) (f : S → X), ∃ x, ∀ s, rel s x (f s)
variable {S S' X Y Z I K : Type}
namespace Layout
theorem ext {L M : Layout S X} (h : ∀ s x y, L.rel s x y ↔ M.rel s x y) : L = M := by
  have : L.rel = M.rel := by funext s x y; exact propext (h s x y)
  cases L; cases M; cases this; rfl
@[simp]
theorem refl (L : Layout S X) (s : S) (x : X) : L.rel s x x :=
  (L.equivalence s).refl x
theorem symm (L : Layout S X) {s : S} {x y : X} (h : L.rel s x y) : L.rel s y x :=
  (L.equivalence s).symm h
theorem trans (L : Layout S X) {s : S} {x y z : X}
    (h : L.rel s x y) (k : L.rel s y z) : L.rel s x z :=
  (L.equivalence s).trans h k
public def atom (s : S) (X : Type) : Layout S X where
  rel t x y := t = s → x = y
  equivalence _ :=
    ⟨fun _ _ => rfl, fun h e => (h e).symm, fun h k e => (h e).trans (k e)⟩
  separate h := h s rfl
  glue _ f := ⟨_, fun _ e => congrArg f e.symm⟩
@[simp]
theorem rel_atom (s t : S) (x y : X) :
    (atom s X).rel t x y ↔ (t = s → x = y) := Iff.rfl
public def subsingle (S X : Type) [Subsingleton X] : Layout S X where
  rel _ _ _ := True
  equivalence _ := ⟨fun _ => ⟨⟩, id, fun _ => id⟩
  separate _ := Subsingleton.elim ..
  glue x _ := ⟨x, fun _ => ⟨⟩⟩
public def prod (L : Layout S X) (M : Layout S Y) : Layout S (X × Y) where
  rel s a b := L.rel s a.1 b.1 ∧ M.rel s a.2 b.2
  equivalence s :=
    ⟨fun a => ⟨L.refl s a.1, M.refl s a.2⟩,
      fun h => ⟨L.symm h.1, M.symm h.2⟩,
      fun h k => ⟨L.trans h.1 k.1, M.trans h.2 k.2⟩⟩
  separate h := Prod.ext (L.separate fun s => (h s).1) (M.separate fun s => (h s).2)
  glue a f := by
    obtain ⟨x,hx⟩ := L.glue a.1 fun s => (f s).1
    obtain ⟨y,hy⟩ := M.glue a.2 fun s => (f s).2
    exact ⟨(x,y), fun s => ⟨hx s, hy s⟩⟩
public def pi {A : I → Type} (L : ∀ i, Layout S (A i)) : Layout S (∀ i, A i) where
  rel s a b := ∀ i, (L i).rel s (a i) (b i)
  equivalence s :=
    ⟨fun a i => (L i).refl s (a i),
      fun h i => (L i).symm (h i),
      fun h k i => (L i).trans (h i) (k i)⟩
  separate h := funext fun i => (L i).separate fun s => h s i
  glue a f := by
    obtain ⟨x,hx⟩ := Classical.axiomOfChoice fun i => (L i).glue (a i) fun s => f s i
    exact ⟨x, fun s i => hx i s⟩
public def comap (L : Layout S X) (e : Y ≃ X) : Layout S Y where
  rel s a b := L.rel s (e a) (e b)
  equivalence s := ⟨fun a => L.refl s (e a), fun h => L.symm h, fun h k => L.trans h k⟩
  separate h := e.injective (L.separate h)
  glue a f := by
    obtain ⟨x,hx⟩ := L.glue (e a) fun s => e (f s)
    exact ⟨e.symm x, by simpa only [Equiv.apply_symm_apply]⟩
public def map (L : Layout S X) (f : S → S') : Layout S' X where
  rel t x y := ∀ s, f s = t → L.rel s x y
  equivalence t :=
    ⟨fun x s _ => L.refl s x,
      fun h s e => L.symm (h s e),
      fun h k s e => L.trans (h s e) (k s e)⟩
  separate h := L.separate fun s => h (f s) s rfl
  glue x g := by
    obtain ⟨y,hy⟩ := L.glue x fun s => g (f s)
    exact ⟨y, fun t s e => e ▸ hy s⟩
public abbrev pow (L : Layout S X) (n : ℕ) : Layout S (Fin n → X) := pi (fun _ => L)
public abbrev wire (s t : S) (X : Type) := (atom s X).prod (atom t X)
public abbrev triple (s t u : S) (X : Type) := (atom s X).prod (wire t u X)
public abbrev shared (f : I → S) (X : Type) := pi (fun i => atom (f i) X)
variable (L : Layout S X) (M : Layout S Y)
@[simp]
theorem rel_subsingle [Subsingleton X] (s : S) (x y : X) :
    (subsingle S X).rel s x y := trivial
@[simp]
theorem rel_prod (s : S) (a b : X × Y) :
    (L.prod M).rel s a b ↔ L.rel s a.1 b.1 ∧ M.rel s a.2 b.2 := Iff.rfl
@[simp]
theorem rel_pi {A : I → Type} (Ls : ∀ i, Layout S (A i)) (s : S) (a b : ∀ i, A i) :
    (pi Ls).rel s a b ↔ ∀ i, (Ls i).rel s (a i) (b i) := Iff.rfl
@[simp]
theorem rel_comap (e : Y ≃ X) (s : S) (a b : Y) :
    (L.comap e).rel s a b ↔ L.rel s (e a) (e b) := Iff.rfl
@[simp]
theorem rel_map (f : S → S') (t : S') (x y : X) :
    (L.map f).rel t x y ↔ ∀ s, f s = t → L.rel s x y := Iff.rfl
public def supp : Set S := {s | ∃ x y, ¬ L.rel s x y}
theorem rel_of_notMem {s : S} (h : s ∉ L.supp) (x y : X) : L.rel s x y :=
  Classical.byContradiction fun hn => h ⟨x,y,hn⟩
public def At (s : S) (f : X → K) : Prop :=
  ∀ x y, L.rel s x y → f x = f y
public def Local (f : X → Y) : Prop :=
  ∀ s, ∀ ⦃x y⦄, L.rel s x y → M.rel s (f x) (f y)
public def Pure [CommMonoid K] (T : X → K) : Prop :=
  ∃ (s : Finset S) (c : K) (f : S → X → K),
    (∀ i, L.At i (f i)) ∧ ∀ x, T x = c * ∏ i ∈ s, f i x
public def Res (L : Layout S X) [CommSemiring K] (T : X → K)
    (M : Layout S Y) (U : Y → K) : Prop :=
  ∃ f : X × Y → K, (L.prod M).Pure f ∧ ∀ y, U y = ∑ᶠ x, T x * f (x,y)
theorem res_iff [Fintype X] [CommSemiring K] (T : X → K) (U : Y → K) :
    L.Res T M U ↔ ∃ f : X × Y → K, (L.prod M).Pure f ∧ ∀ y, U y = ∑ x, T x * f (x,y) := by
  simp only [Res, finsum_eq_sum_of_fintype]
end Layout
public def tmul [Mul K] (T : X → K) (U : Y → K) : X × Y → K :=
  fun p => T p.1 * U p.2
public def tpi [Fintype I] {A : I → Type} [CommMonoid K]
    (T : ∀ i, A i → K) : (∀ i, A i) → K :=
  fun x => ∏ i, T i (x i)
public abbrev tpow [CommMonoid K] (T : X → K) (n : ℕ) : (Fin n → X) → K :=
  tpi (fun _ => T)
@[simp] theorem tmul_apply [Mul K] (T : X → K) (U : Y → K) (p : X × Y) :
    tmul T U p = T p.1 * U p.2 := rfl
@[simp] theorem tpi_apply [Fintype I] {A : I → Type} [CommMonoid K]
    (T : ∀ i, A i → K) (x : ∀ i, A i) :
    tpi T x = ∏ i, T i (x i) := rfl
theorem tpow_apply [CommMonoid K] (T : X → K) (n : ℕ) (x : Fin n → X) :
    tpow T n x = ∏ i, T (x i) := rfl
open Classical
public def wire (X K : Type) [Zero K] [One K] : X × X → K :=
  fun p => if p.1 = p.2 then 1 else 0
public def triple (X K : Type) [Zero K] [One K] : X × X × X → K :=
  fun p => if p.1 = p.2.1 ∧ p.1 = p.2.2 then 1 else 0
public def shared (I X K : Type) [Zero K] [One K] : (I → X) → K :=
  fun p => if ∀ i j, p i = p j then 1 else 0
end OAI.NumberTheory.Transcendence.Tensor
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.IRes ===
section
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
public def IRes {K S X Y : Type} [CommRing K] (R : Subring K)
    (L : Layout S X) (T : X → K) (M : Layout S Y) (U : Y → K) : Prop :=
  ∃ f : X × Y → R, (L.prod M).Pure f ∧ ∀ y, U y = ∑ᶠ x, T x * f (x, y)
end OAI.NumberTheory.Transcendence.Tensor.Layout
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Cut ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
open OAI.NumberTheory.Transcendence.Tensor Real
variable {A Y R K : Type} [Field K] [Fintype A]
section
public def HasCut (v : AbsoluteValue K ℝ) (T : A × Y → K)
    (U : (A × Y) × (R × R) → K) (d c : ℝ) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B) (f g : A → R → B → K),
    (∀ i s k, v (f i s k) ≤ 1) ∧ (∀ j t k, v (g j t k) ≤ 1) ∧
    d * (log (Nat.card B) - log (Nat.card R)) ≤ c ∧
    ∀ i y s t, U ((i,y),s,t) = ∑ j, T (j,y) * (∑ k, f i s k * g j t k)
public def flipWire {X : Type} (U : X × (R × R) → K) : X × (R × R) → K :=
  fun z => U (z.1,z.2.swap)
end
variable (v : AbsoluteValue K ℝ)
lemma v_create {Q b : ℕ} (i : Fin Q) (u : Level Q (b+1)) (s : Level Q b) :
    v (create K i u s) ≤ 1 := by
  unfold create
  split <;> simp [sign]
lemma v_contract {Q b : ℕ} (j : Fin Q) (u : Level Q b) (s : Level Q (b+1)) :
    v (contract K j u s) ≤ 1 := by
  unfold contract
  split <;> simp [sign]
theorem cut [Nonempty A] (T : A × Y → K) {d c : ℝ}
    (h : |c| < d * log (Nat.card A)) :
    ∃ (R : Type) (_ : Fintype R) (_ : Nonempty R)
      (U V : (A × Y) × (R × R) → K),
      U + flipWire V = tmul T (wire R K) ∧
      HasCut v T U d c ∧ HasCut v T V d (-c) := by
  classical
  rw [Nat.card_eq_fintype_card] at h
  let Q := Fintype.card A
  let e := Fintype.equivFin A
  obtain ⟨b, hb, h₁, h₂⟩ := exists_level Q Fintype.card_pos h
  let R := Level Q (b+1)
  let U : (A × Y) × (R × R) → K := fun ((i,y),s,t) =>
    ∑ j, T (j,y) * (contract (b:=b+1) K (e j) * create (b:=b+1) K (e i)) t s
  let V : (A × Y) × (R × R) → K := fun ((i,y),s,t) =>
    ∑ j, T (j,y) * (create (b:=b) K (e i) * contract (b:=b) K (e j)) s t
  refine ⟨R, inferInstance, nonempty_Level (by omega), U, V, ?_, ?_, ?_⟩
  · funext ⟨⟨i,y⟩,s,t⟩
    dsimp [flipWire, U, V]
    simp only [← Finset.sum_add_distrib, ← mul_add]
    rw [Finset.sum_eq_single i]
    · rw [← Matrix.add_apply]; erw [anticommutator]
      simp [Matrix.one_apply, wire, eq_comm]
    · intro j _ hj
      rw [← Matrix.add_apply]; erw [anticommutator]
      simp [Ne.symm hj]
    · simp
  · refine ⟨Level Q (b+2), inferInstance, nonempty_Level hb,
      (fun i s k => create K (e i) k s), (fun j t k => contract K (e j) t k),
      (fun _ _ _ => v_create ..), (fun _ _ _ => v_contract ..), h₁, ?_⟩
    intro i y s t
    refine Finset.sum_congr rfl fun j _ => congrArg (T (j,y) * ·) ?_
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · exact ⟨Level Q b, inferInstance, nonempty_Level (by omega),
      (fun i s k => create K (e i) s k), (fun j t k => contract K (e j) k t),
      (fun _ _ _ => v_create ..), (fun _ _ _ => v_contract ..), h₂, fun _ _ _ _ => rfl⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.PowerSpan ===
section
section
namespace OAI.NumberTheory.Transcendence
section
variable {K : Type*} [Field K]
theorem zcl_submodule {κ : Type*} [Fintype κ] (U : Submodule K (κ → K)) :
    zcl (U : Set (κ → K)) = U := by
  classical
  apply Set.Subset.antisymm _ (subset_zcl _)
  intro x hx
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U x).mp
  intro f hf
  let e (i : κ) : κ → K := fun j ↦ if i = j then 1 else 0
  let p : MvPolynomial κ K := ∑ i, MvPolynomial.C (f (e i)) * MvPolynomial.X i
  have hp (y : κ → K) : MvPolynomial.eval y p = f y := by
    have hy : ∑ i, y i • e i = y := by
      ext j
      simp [e, Finset.sum_apply, Pi.smul_apply, mul_ite]
    simpa [p, mul_comm] using congrArg f hy
  rw [← hp x]
  apply hx p
  intro y hy
  rw [hp]
  exact (Submodule.mem_dualAnnihilator f).mp hf y hy
end
namespace Tensor
variable {ι K : Type} [Field K]
theorem tpow_mem_span_of_zcl [Fintype ι] {S : Set (ι → K)}
    {x : ι → K} (hx : x ∈ zcl S) (n : ℕ) :
    tpow x n ∈ Submodule.span K ((fun y => tpow y n) '' S) := by
  classical
  let f (w : Fin n → ι) : MvPolynomial ι K := ∏ j, MvPolynomial.X (w j)
  let U := Submodule.span K ((fun y => tpow y n) '' S)
  have heval (y : ι → K) (w : Fin n → ι) : MvPolynomial.eval y (f w) = tpow y n w := by
    simp [f, tpow]
  have hm : Set.MapsTo (fun y w ↦ MvPolynomial.eval y (f w)) S (U : Set _) := by
    intro y hy
    simp only [heval]
    exact Submodule.subset_span ⟨y, hy, rfl⟩
  have hh := mapsTo_zcl_of_polynomial f hm hx
  simp only [zcl_submodule, heval] at hh
  exact hh
end Tensor
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Layout.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
variable {S S' S'' X Y Z I K : Type}
variable {A : I → Type}
variable (L : Layout S X) (M : Layout S Y) (N : Layout S Z) (D : ∀ i, Layout S (A i))
theorem supp_atom (s : S) (X : Type) : (atom s X).supp ⊆ {s} := by
  rintro t ⟨x,y,h⟩
  change t = s
  exact Classical.byContradiction fun h' => h fun e => (h' e).elim
theorem supp_prod : (L.prod M).supp ⊆ L.supp ∪ M.supp := by
  rintro s ⟨x,y,h⟩
  by_cases h1 : L.rel s x.1 y.1
  · exact Or.inr ⟨x.2, y.2, fun h2 => h ⟨h1,h2⟩⟩
  · exact Or.inl ⟨x.1, y.1, h1⟩
theorem supp_pi : (pi D).supp ⊆ ⋃ i, (D i).supp := by
  rintro s ⟨x,y,h⟩
  rw [rel_pi] at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact Set.mem_iUnion.mpr ⟨i, x i, y i, hi⟩
theorem supp_pow (n : ℕ) : (L.pow n).supp ⊆ L.supp :=
  (supp_pi _).trans (Set.iUnion_subset fun _ => Set.Subset.rfl)
@[simp]
theorem supp_comap (e : Y ≃ X) : (L.comap e).supp = L.supp := by
  ext s
  constructor
  · rintro ⟨x,y,h⟩
    exact ⟨_, _, h⟩
  · rintro ⟨x,y,h⟩
    exact ⟨e.symm x, e.symm y, by simpa⟩
@[simp]
theorem supp_map (f : S → S') : (L.map f).supp = f '' L.supp := by
  ext t
  constructor
  · rintro ⟨x,y,h⟩
    rw [rel_map] at h
    obtain ⟨s,hs⟩ := not_forall.mp h
    obtain ⟨he, hn⟩ := Classical.not_imp.mp hs
    exact ⟨s, ⟨x,y,hn⟩, he⟩
  · rintro ⟨s,⟨x,y,h⟩,rfl⟩
    exact ⟨x,y, fun h' => h (h' s rfl)⟩
theorem subsingleton_of_supp {L : Layout S X} (h : L.supp = ∅) : Subsingleton X :=
  ⟨fun x y => L.separate fun _ => L.rel_of_notMem (by simp [h]) x y⟩
theorem injOn_rel : Set.InjOn L.rel L.supp := by
  classical
  rintro s ⟨x,y,h⟩ t - e
  by_contra hne
  obtain ⟨z,hz⟩ := L.glue x fun i => if i = s then x else y
  have hs : L.rel s z x := by simpa using hz s
  have ht : L.rel s z y := by rw [e]; simpa [Ne.symm hne] using hz t
  exact h (L.trans (L.symm hs) ht)
theorem finite_supp [Finite X] : L.supp.Finite :=
  Set.finite_univ.of_injOn (fun _ _ => Set.mem_univ _) L.injOn_rel
@[simp] theorem map_id : L.map id = L := by
  apply Layout.ext; intro s x y
  simp
theorem map_comp (f : S → S') (g : S' → S'') : L.map (g ∘ f) = (L.map f).map g := by
  apply Layout.ext; intro s x y
  constructor
  · intro h t ht u hu
    exact h u ((congrArg g hu).trans ht)
  · intro h u hu
    exact h (f u) hu u rfl
@[simp]
theorem map_atom (s : S) (X : Type) (f : S → S') :
    (atom s X).map f = atom (f s) X := by
  apply Layout.ext; intro t x y
  constructor
  · exact fun h e => h s e.symm rfl
  · intro h u e e'
    exact h (e.symm.trans (congrArg f e'))
@[simp]
theorem map_prod (f : S → S') :
    (L.prod M).map f = (L.map f).prod (M.map f) := by
  apply Layout.ext; intro s x y
  exact ⟨fun h => ⟨fun t e => (h t e).1, fun t e => (h t e).2⟩,
    fun h t e => ⟨h.1 t e, h.2 t e⟩⟩
@[simp]
theorem map_pi (f : S → S') :
    (pi D).map f = pi (fun i => (D i).map f) := by
  apply Layout.ext; intro s x y
  exact ⟨fun h i t e => h t e i, fun h t e i => h i t e⟩
@[simp]
theorem map_comap (f : S → S') (e : Y ≃ X) :
    (L.comap e).map f = (L.map f).comap e := by
  apply Layout.ext; intro _ _ _; exact Iff.rfl
theorem map_congr {f g : S → S'} (h : Set.EqOn f g L.supp) : L.map f = L.map g := by
  apply Layout.ext; intro s x y
  constructor
  · intro a t e
    by_cases ht : t ∈ L.supp
    · exact a t ((h ht).trans e)
    · exact L.rel_of_notMem ht x y
  · intro a t e
    by_cases ht : t ∈ L.supp
    · exact a t ((h ht).symm.trans e)
    · exact L.rel_of_notMem ht x y
theorem rel_map_of_injective (f : S → S') (hf : Function.Injective f) (s : S) (x y : X) :
    (L.map f).rel (f s) x y ↔ L.rel s x y :=
  ⟨fun h => h s rfl, fun h _ e => (hf e).symm ▸ h⟩
theorem local_id : L.Local L id := fun _ _ _ => id
theorem local_const (y : Y) : L.Local M (fun _ => y) := fun s _ _ _ => M.refl s y
theorem local_fst : (L.prod M).Local L Prod.fst := fun _ _ _ h => h.1
theorem local_snd : (L.prod M).Local M Prod.snd := fun _ _ _ h => h.2
theorem local_eval (i : I) : (pi D).Local (D i) (fun x => x i) := fun _ _ _ h => h i
theorem local_comap (e : Y ≃ X) : (L.comap e).Local L e := fun _ _ _ => id
theorem local_comap_symm (e : Y ≃ X) : L.Local (L.comap e) e.symm := by
  intro s x y h
  simpa
theorem local_atom_iff (s : S) (f : X → Y) : L.Local (atom s Y) f ↔ L.At s f := by
  constructor
  · exact fun h x y e => h s e rfl
  · rintro h _ _ _ e rfl
    exact h _ _ e
theorem at_atom (s : S) (f : X → Y) : (atom s X).At s f :=
  fun _ _ e => congrArg f (e rfl)
section
variable {L M N D}
theorem At.local_atom {s : S} {f : X → Y} (h : L.At s f) : L.Local (atom s Y) f :=
  (L.local_atom_iff s f).mpr h
theorem Local.comp {g : Y → Z} {f : X → Y} (hg : M.Local N g) (hf : L.Local M f) :
    L.Local N (fun x => g (f x)) :=
  fun s _ _ e => hg s (hf s e)
theorem At.pull {s : S} {g : Y → K} {f : X → Y} (hg : M.At s g) (hf : L.Local M f) :
    L.At s (fun x => g (f x)) :=
  fun _ _ e => hg _ _ (hf s e)
theorem At.then_apply {s : S} {f : X → Y} (hf : L.At s f) (g : Y → Z) :
    L.At s (fun x => g (f x)) := fun _ _ e => congrArg g (hf _ _ e)
theorem Local.prod {f : X → Y} {g : X → Z} (hf : L.Local M f) (hg : L.Local N g) :
    L.Local (M.prod N) (fun x => (f x, g x)) :=
  fun s _ _ e => ⟨hf s e, hg s e⟩
theorem local_pi {f : X → ∀ i, A i} (h : ∀ i, L.Local (D i) (fun x => f x i)) :
    L.Local (pi D) f :=
  fun s _ _ e i => h i s e
theorem Local.map {f : X → Y} (h : L.Local M f) (g : S → S') :
    (L.map g).Local (M.map g) f := fun _ _ _ e s es => h s (e s es)
theorem At.map {s : S} {f : X → K} (h : L.At s f) (g : S → S') :
    (L.map g).At (g s) f := fun _ _ e => h _ _ (e s rfl)
theorem Local.rel_iff {f : X → Y} (h : L.Local M f) (hf : Function.Injective f)
    (s : S) (x y : X) :
    M.rel s (f x) (f y) ↔ L.rel s x y := by
  refine ⟨?_, fun e => h s e⟩
  intro e
  classical
  obtain ⟨z,hz⟩ := L.glue x fun t => if t = s then x else y
  have hs : L.rel s z x := by simpa using hz s
  have he : f z = f y := by
    apply M.separate
    intro t
    by_cases et : t = s
    · subst t
      exact M.trans (h s hs) e
    · apply h t
      simpa [et] using hz t
  rw [← hf he]
  exact L.symm hs
theorem Local.symm {e : X ≃ Y} (h : L.Local M e) : M.Local L e.symm := by
  intro s x y he
  simpa [← h.rel_iff e.injective]
theorem local_equiv_iff (e : X ≃ Y) : L.Local M e ↔ L = M.comap e := by
  constructor
  · intro h
    apply Layout.ext; intro s x y
    exact (h.rel_iff e.injective s x y).symm
  · rintro rfl
    exact M.local_comap e
end
public def setoid (s : S) : Setoid X := ⟨_, L.equivalence s⟩
public abbrev Leg (s : S) := Quotient (L.setoid s)
public def coord (s : S) (x : X) : L.Leg s := Quotient.mk _ x
@[simp]
theorem coord_eq_iff (s : S) (x y : X) : L.coord s x = L.coord s y ↔ L.rel s x y :=
  ⟨Quotient.exact, @Quotient.sound _ (L.setoid s) x y⟩
theorem coord_surjective (s : S) : Function.Surjective (L.coord s) :=
  Quotient.mk_surjective
theorem at_coord (s : S) : L.At s (L.coord s) := fun x y => (L.coord_eq_iff s x y).mpr
variable {L} in
public def At.lift {s : S} {f : X → K} (h : L.At s f) : L.Leg s → K :=
  Quotient.lift f h
variable {L} in
@[simp]
theorem At.lift_coord {s : S} {f : X → K} (h : L.At s f) (x : X) :
    h.lift (L.coord s x) = f x := rfl
theorem coord_out (s : S) (x : L.Leg s) : L.coord s x.out = x :=
  Quotient.out_eq _
public instance [Nonempty X] (s : S) : Nonempty (L.Leg s) :=
  ⟨L.coord s (Classical.arbitrary X)⟩
public def legEquiv [Nonempty X] : X ≃ ∀ s, L.Leg s :=
  Equiv.ofBijective (fun x s => L.coord s x) (by
    constructor
    · intro x y e
      exact L.separate fun s => (L.coord_eq_iff s x y).mp (congrFun e s)
    · intro f
      obtain ⟨x,hx⟩ := L.glue (Classical.arbitrary X) fun s => (f s).out
      exact ⟨x, funext fun s =>
        ((L.coord_eq_iff s ..).mpr (hx s)).trans (L.coord_out s _)⟩)
@[simp] theorem legEquiv_apply [Nonempty X] (x : X) (s : S) :
    L.legEquiv x s = L.coord s x := rfl
public def legEquivOn [Nonempty X] (B : Set S) (hB : L.supp ⊆ B) :
    X ≃ ∀ s : B, L.Leg s :=
  Equiv.ofBijective (fun x s => L.coord s x) (by
    classical
    constructor
    · intro x y e
      apply L.separate
      intro s
      by_cases hs : s ∈ L.supp
      · exact (L.coord_eq_iff s x y).mp (congrFun e ⟨s,hB hs⟩)
      · exact L.rel_of_notMem hs x y
    · intro f
      let g (s : S) : L.Leg s := if hs : s ∈ B then f ⟨s,hs⟩ else Classical.arbitrary _
      obtain ⟨x,e⟩ := L.legEquiv.surjective g
      exact ⟨x, funext fun s => by simpa [g, s.property] using congrFun e s.val⟩)
@[simp] theorem legEquivOn_apply [Nonempty X] (B : Set S) (hB : L.supp ⊆ B)
    (x : X) (s : B) :
    L.legEquivOn B hB x s = L.coord s x := rfl
theorem local_legEquiv [Nonempty X] :
    L.Local (pi fun s => atom s (L.Leg s)) L.legEquiv :=
  local_pi (fun s => (L.at_coord s).local_atom)
theorem local_legEquivOn [Nonempty X] (B : Set S) (hB : L.supp ⊆ B) :
    L.Local (pi fun s : B => atom (s:S) (L.Leg s)) (L.legEquivOn B hB) :=
  local_pi (fun s => (L.at_coord s).local_atom)
end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Defs ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
public structure View (S X : Type) where
  rel : S → X → X → Prop
  equivalence (s : S) : Equivalence (rel s)
  fin : Set.Finite {s | ∃ x y, ¬ rel s x y}
namespace View
variable {S S' X Y : Type} {A : Type*}
theorem ext {V W : View S X} (h : ∀ s x y, V.rel s x y ↔ W.rel s x y) : V = W := by
  have e : V.rel = W.rel := by funext s x y; exact propext (h ..)
  cases V; cases W; cases e; rfl
public def supp (V : View S X) : Set S := {s | ∃ x y, ¬ V.rel s x y}
theorem finite_supp (V : View S X) : V.supp.Finite := V.fin
theorem rel_of_notMem (V : View S X) {s : S} (h : s ∉ V.supp) (x y : X) :
    V.rel s x y :=
  Classical.byContradiction fun hn => h ⟨x, y, hn⟩
@[simp]
theorem refl (V : View S X) (s : S) (x : X) : V.rel s x x :=
  (V.equivalence s).refl x
theorem symm (V : View S X) {s : S} {x y : X} (h : V.rel s x y) : V.rel s y x :=
  (V.equivalence s).symm h
theorem trans (V : View S X) {s : S} {x y z : X}
    (h : V.rel s x y) (k : V.rel s y z) : V.rel s x z :=
  (V.equivalence s).trans h k
public def Has (V : View S X) (s : S) (f : X → A) : Prop :=
  ∀ ⦃x y⦄, V.rel s x y → f x = f y
public def Separates (V : View S X) : Prop :=
  ∀ ⦃x y⦄, (∀ s, V.rel s x y) → x = y
public instance : PartialOrder (View S X) where
  le V W := ∀ ⦃s x y⦄, W.rel s x y → V.rel s x y
  le_refl _ _ _ _ := id
  le_trans _ _ _ h k _ _ _ l := h (k l)
  le_antisymm _ _ h k := ext fun _ _ _ => ⟨fun l => k l, fun l => h l⟩
theorem le_def {V W : View S X} :
    V ≤ W ↔ ∀ ⦃s x y⦄, W.rel s x y → V.rel s x y := Iff.rfl
public instance : OrderBot (View S X) where
  bot :=
    { rel := fun _ _ _ => True
      equivalence := fun _ => ⟨fun _ => ⟨⟩, fun _ => ⟨⟩, fun _ _ => ⟨⟩⟩
      fin := by simp }
  bot_le _ _ _ _ _ := trivial
@[simp]
theorem rel_bot (s : S) (x y : X) : (⊥ : View S X).rel s x y := trivial
public instance : Inhabited (View S X) := ⟨⊥⟩
public instance : SemilatticeSup (View S X) where
  sup V W :=
    { rel := fun s x y => V.rel s x y ∧ W.rel s x y
      equivalence := fun _ =>
        ⟨fun x => ⟨V.refl _ x, W.refl _ x⟩,
         fun h => ⟨V.symm h.1, W.symm h.2⟩,
         fun h k => ⟨V.trans h.1 k.1, W.trans h.2 k.2⟩⟩
      fin := (V.fin.union W.fin).subset (by
        rintro s ⟨x, y, h⟩
        rcases not_and_or.mp h with h | h
        · exact Or.inl ⟨x, y, h⟩
        · exact Or.inr ⟨x, y, h⟩) }
  le_sup_left _ _ _ _ _ := And.left
  le_sup_right _ _ _ _ _ := And.right
  sup_le _ _ _ h k _ _ _ l := ⟨h l, k l⟩
@[simp]
theorem rel_sup (V W : View S X) (s : S) (x y : X) :
    (V ⊔ W).rel s x y ↔ V.rel s x y ∧ W.rel s x y := Iff.rfl
public def join {I : Sort*} [Finite I] (V : I → View S X) : View S X where
  rel s x y := ∀ i, (V i).rel s x y
  equivalence _ :=
    ⟨fun _ i => (V i).refl ..,
     fun h i => (V i).symm (h i),
     fun h k i => (V i).trans (h i) (k i)⟩
  fin := (Set.finite_iUnion fun i => (V i).fin).subset (by
    rintro s ⟨x, y, h⟩
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Set.mem_iUnion.mpr ⟨i, x, y, hi⟩)
@[simp]
theorem rel_join {I : Sort*} [Finite I] (V : I → View S X) (s : S) (x y : X) :
    (join V).rel s x y ↔ ∀ i, (V i).rel s x y := Iff.rfl
public def copy (s : S) (f : X → A) : View S X where
  rel t x y := t = s → f x = f y
  equivalence _ :=
    ⟨fun _ _ => rfl, fun h e => (h e).symm, fun h k e => (h e).trans (k e)⟩
  fin := (Set.finite_singleton s).subset (by
    rintro t ⟨x, y, h⟩
    exact (Classical.not_imp.mp h).1)
@[simp]
theorem rel_copy (s : S) (f : X → A) (t : S) (x y : X) :
    (copy s f).rel t x y ↔ (t = s → f x = f y) := Iff.rfl
public def copies (s : Finset S) (f : X → A) : View S X where
  rel t x y := t ∈ s → f x = f y
  equivalence _ :=
    ⟨fun _ _ => rfl, fun h e => (h e).symm, fun h k e => (h e).trans (k e)⟩
  fin := s.finite_toSet.subset (by
    rintro t ⟨x, y, h⟩
    exact (Classical.not_imp.mp h).1)
@[simp]
theorem rel_copies (s : Finset S) (f : X → A) (t : S) (x y : X) :
    (copies s f).rel t x y ↔ (t ∈ s → f x = f y) := Iff.rfl
public def atom (s : S) (X : Type) : View S X := copy s id
@[simp]
theorem rel_atom (s t : S) (x y : X) :
    (atom s X).rel t x y ↔ (t = s → x = y) := Iff.rfl
public def center [Zero S] (V : View S X) : View S X := V ⊔ atom 0 X
@[simp]
theorem rel_center [Zero S] (V : View S X) (s : S) (x y : X) :
    V.center.rel s x y ↔ V.rel s x y ∧ (s = 0 → x = y) := Iff.rfl
public def comap (V : View S X) (f : Y → X) : View S Y where
  rel s x y := V.rel s (f x) (f y)
  equivalence _ :=
    ⟨fun _ => V.refl .., fun h => V.symm h, fun h k => V.trans h k⟩
  fin := V.fin.subset (by
    rintro s ⟨x, y, h⟩
    exact ⟨_, _, h⟩)
@[simp]
theorem rel_comap (V : View S X) (f : Y → X) (s : S) (x y : Y) :
    (V.comap f).rel s x y ↔ V.rel s (f x) (f y) := Iff.rfl
public def map (V : View S X) (f : S → S') : View S' X where
  rel t x y := ∀ s, f s = t → V.rel s x y
  equivalence _ :=
    ⟨fun _ _ _ => V.refl .., fun h s e => V.symm (h s e),
     fun h k s e => V.trans (h s e) (k s e)⟩
  fin := (V.fin.image f).subset (by
    rintro t ⟨x, y, h⟩
    obtain ⟨s, hs⟩ := not_forall.mp h
    obtain ⟨e, n⟩ := Classical.not_imp.mp hs
    exact ⟨s, ⟨x, y, n⟩, e⟩)
@[simp]
theorem rel_map (V : View S X) (f : S → S') (t : S') (x y : X) :
    (V.map f).rel t x y ↔ ∀ s, f s = t → V.rel s x y := Iff.rfl
public def prod (V : View S X) (W : View S Y) : View S (X × Y) :=
  V.comap Prod.fst ⊔ W.comap Prod.snd
@[simp]
theorem rel_prod (V : View S X) (W : View S Y) (s : S) (x y : X × Y) :
    (V.prod W).rel s x y ↔ V.rel s x.1 y.1 ∧ W.rel s x.2 y.2 := Iff.rfl
public def pi {I : Type} [Finite I] {B : I → Type} (V : ∀ i, View S (B i)) :
    View S (∀ i, B i) :=
  join fun i => (V i).comap (· i)
@[simp]
theorem rel_pi {I : Type} [Finite I] {B : I → Type} (V : ∀ i, View S (B i)) (s : S)
    (x y : ∀ i, B i) :
    (pi V).rel s x y ↔ ∀ i, (V i).rel s (x i) (y i) := Iff.rfl
public def pow (V : View S X) (n : ℕ) : View S (Fin n → X) :=
  pi fun _ => V
@[simp]
theorem rel_pow (V : View S X) (n : ℕ) (s : S) (x y : Fin n → X) :
    (V.pow n).rel s x y ↔ ∀ i, V.rel s (x i) (y i) := Iff.rfl
public def Pure (V : View S X) {K : Type} [CommMonoid K] (T : X → K) : Prop :=
  ∃ (s : Finset S) (c : K) (f : S → X → K),
    (∀ i, V.Has i (f i)) ∧ ∀ x, T x = c * ∏ i ∈ s, f i x
end View
end OAI.NumberTheory.ExtendedRiemannHypothesis
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
variable {S X : Type}
public def view [Finite X] (L : Layout S X) : OAI.NumberTheory.ExtendedRiemannHypothesis.View S X where
  rel := L.rel
  equivalence := L.equivalence
  fin := L.finite_supp
@[simp]
theorem rel_view [Finite X] (L : Layout S X) (s : S) (x y : X) :
    L.view.rel s x y ↔ L.rel s x y := Iff.rfl
end OAI.NumberTheory.Transcendence.Tensor.Layout
end

namespace OAI.ERH
public def _m7 : Prop := ∀ u : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Weight, |u.val| ≤ 1
end OAI.ERH

namespace OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.ERH._m7
def H2 : Prop := OAI.ERH._m1 → OAI.ERH._m2 → OAI.ERH._m3 → OAI.ERH._m4 → OAI.ERH._m5 → OAI.ERH._m6 → OAI.ERH._m7 → ∀ (K : Type) [Field K] [NumberField K], ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧ (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧ (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)

theorem main : H1 → H2 → OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hm1 hm2 hm3 hm4 hm5 hm6 => h2 hm1 hm2 hm3 hm4 hm5 hm6 h1

end OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
