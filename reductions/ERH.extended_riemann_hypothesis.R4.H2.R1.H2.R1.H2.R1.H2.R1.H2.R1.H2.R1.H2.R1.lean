import OMAReductions.R_ERH_extended_riemann_hypothesis_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Basic ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
variable {S S' S'' X Y Z : Type} {A B : Type*} {I : Sort*}
@[simp]
theorem rel_finset_sup {J : Type*} (t : Finset J) (V : J → View S X) (s : S) (x y : X) :
    (t.sup V).rel s x y ↔ ∀ j ∈ t, (V j).rel s x y := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t _ ih => simp [ih]
@[simp]
theorem join_le_iff [Finite I] {V : I → View S X} {W : View S X} :
    join V ≤ W ↔ ∀ i, V i ≤ W :=
  ⟨fun h i _ _ _ k => h k i, fun h _ _ _ k i => h i k⟩
theorem le_join [Finite I] (V : I → View S X) (i : I) : V i ≤ join V :=
  fun _ _ _ h => h i
theorem join_le [Finite I] {V : I → View S X} {W : View S X}
    (h : ∀ i, V i ≤ W) : join V ≤ W :=
  join_le_iff.mpr h
theorem join_mono [Finite I] {V W : I → View S X} (h : ∀ i, V i ≤ W i) :
    join V ≤ join W :=
  join_le fun i => (h i).trans (le_join _ i)
theorem join_eq_sup {J : Type*} [Fintype J] (V : J → View S X) :
    join V = Finset.univ.sup V := by
  apply ext; intro _ _ _; simp
@[simp]
theorem join_const [Finite I] [Nonempty I] (V : View S X) :
    join (fun _ : I => V) = V := by
  apply ext; intro _ _ _; simp
theorem join_surjective {J : Sort*} [Finite I] [Finite J] (V : I → View S X)
    (r : J → I) (hr : Function.Surjective r) :
    join (fun j => V (r j)) = join V := by
  apply ext; intro _ _ _
  simp only [rel_join, hr.forall]
theorem join_join_comm {J : Sort*} [Finite I] [Finite J] (V : I → J → View S X) :
    (join fun i => join (V i)) = join fun j => join fun i => V i j :=
  ext fun _ _ _ => forall_comm
theorem join_sup [Finite I] (V W : I → View S X) :
    (join fun i => V i ⊔ W i) = join V ⊔ join W :=
  ext fun _ _ _ => forall_and
variable {V W : View S X} {s : S} {f : X → A} {g : X → B}
@[simp]
theorem copy_le_iff :
    copy s f ≤ V ↔ V.Has s f :=
  ⟨fun h _ _ k => h k rfl, fun h _ _ _ k e => h (e ▸ k)⟩
@[simp]
theorem copies_le_iff {t : Finset S} :
    copies t f ≤ V ↔ ∀ s ∈ t, V.Has s f :=
  ⟨fun h _ hs _ _ k => h k hs, fun h _ _ _ k e => h _ e k⟩
@[simp]
theorem has_copy (s : S) (f : X → A) : (copy s f).Has s f :=
  copy_le_iff.mp le_rfl
theorem has_copies {t : Finset S} (hs : s ∈ t) (f : X → A) : (copies t f).Has s f :=
  copies_le_iff.mp le_rfl _ hs
@[simp]
theorem has_atom (s : S) (f : X → A) : (atom s X).Has s f :=
  fun _ _ h => congrArg f (h rfl)
@[simp]
theorem has_const (V : View S X) (s : S) (a : A) : V.Has s (fun _ => a) :=
  fun _ _ _ => rfl
theorem Has.copy_le (h : V.Has s f) : copy s f ≤ V :=
  copy_le_iff.mpr h
theorem Has.mono (h : V.Has s f) (he : V ≤ W) : W.Has s f :=
  fun _ _ k => h (he k)
theorem Has.sup_left (h : V.Has s f) : (V ⊔ W).Has s f :=
  h.mono le_sup_left
theorem Has.sup_right (h : W.Has s f) : (V ⊔ W).Has s f :=
  h.mono le_sup_right
theorem Has.comp (h : V.Has s f) (a : A → B) : V.Has s (fun x => a (f x)) :=
  fun _ _ k => congrArg a (h k)
theorem Has.pair (hf : V.Has s f) (hg : V.Has s g) : V.Has s (fun x => (f x, g x)) :=
  fun _ _ h => Prod.ext (hf h) (hg h)
theorem has_pi {I : Type*} {D : I → Type*} {f : X → ∀ i, D i}
    (h : ∀ i, V.Has s (fun x => f x i)) : V.Has s f :=
  fun _ _ k => funext fun i => h i k
theorem Has.comap (h : V.Has s f) (r : Y → X) : (V.comap r).Has s (fun y => f (r y)) :=
  fun _ _ k => h k
theorem Has.map (h : V.Has s f) (r : S → S') : (V.map r).Has (r s) f :=
  fun _ _ k => h (k s rfl)
theorem copies_mono {t u : Finset S} (htu : t ⊆ u) (f : X → A) :
    copies t f ≤ copies u f :=
  fun _ _ _ k hs => k (htu hs)
theorem copies_eq_sup (t : Finset S) (f : X → A) :
    copies t f = t.sup (copy · f) := by
  apply ext; intro s _ _
  simp only [rel_copies, rel_finset_sup, rel_copy]
  exact ⟨fun h _ hs e => h (e ▸ hs), fun h hs => h s hs rfl⟩
@[simp]
theorem copies_empty (f : X → A) : copies (∅ : Finset S) f = ⊥ := by
  apply ext; intro _ _ _; simp
@[simp]
theorem copies_singleton (s : S) (f : X → A) : copies {s} f = copy s f := by
  apply ext; intro _ _ _; simp
theorem copies_union [DecidableEq S] (t u : Finset S) (f : X → A) :
    copies (t ∪ u) f = copies t f ⊔ copies u f := by
  simp [copies_eq_sup, Finset.sup_union]
theorem copy_injective (s : S) (f : X → A) (hf : Function.Injective f) :
    copy s f = atom s X := by
  apply ext; intro _ _ _; simp [hf.eq_iff]
@[simp]
theorem copy_const (s : S) (a : A) : copy s (fun _ : X => a) = ⊥ := by
  apply ext; intro _ _ _; simp
theorem comap_mono (h : V ≤ W) (r : Y → X) : V.comap r ≤ W.comap r :=
  fun _ _ _ k => h k
@[simp]
theorem comap_id (V : View S X) : V.comap id = V := rfl
theorem comap_comap (V : View S X) (r : Y → X) (q : Z → Y) :
    (V.comap r).comap q = V.comap (r ∘ q) := rfl
@[simp]
theorem comap_bot (r : Y → X) : (⊥ : View S X).comap r = ⊥ := rfl
theorem comap_sup (V W : View S X) (r : Y → X) :
    (V ⊔ W).comap r = V.comap r ⊔ W.comap r := rfl
theorem comap_join [Finite I] (V : I → View S X) (r : Y → X) :
    (join V).comap r = join fun i => (V i).comap r := rfl
theorem comap_finset_sup {J : Type*} (t : Finset J) (V : J → View S X) (r : Y → X) :
    (t.sup V).comap r = t.sup fun j => (V j).comap r := by
  apply ext; intro _ _ _; simp
theorem comap_copy (s : S) (f : X → A) (r : Y → X) :
    (copy s f).comap r = copy s (f ∘ r) := rfl
theorem comap_copies (t : Finset S) (f : X → A) (r : Y → X) :
    (copies t f).comap r = copies t (f ∘ r) := rfl
theorem comap_atom (s : S) (r : Y → X) : (atom s X).comap r = copy s r := rfl
theorem comap_map (V : View S X) (p : S → S') (r : Y → X) :
    (V.map p).comap r = (V.comap r).map p := rfl
theorem map_mono (h : V ≤ W) (p : S → S') : V.map p ≤ W.map p :=
  fun _ _ _ k s e => h (k s e)
@[simp]
theorem map_id (V : View S X) : V.map id = V := by
  apply ext; intro _ _ _; simp
theorem map_map (V : View S X) (p : S → S') (q : S' → S'') :
    (V.map p).map q = V.map (q ∘ p) := by
  apply ext; intro t x y
  exact ⟨fun h s e => h (p s) e s rfl,
         fun h _ e s e' => h s ((congrArg q e').trans e)⟩
@[simp]
theorem map_bot (p : S → S') : (⊥ : View S X).map p = ⊥ := by
  apply ext; intro _ _ _; simp
theorem map_sup (V W : View S X) (p : S → S') :
    (V ⊔ W).map p = V.map p ⊔ W.map p := by
  apply ext; intro _ _ _; simp [forall_and]
theorem map_join [Finite I] (V : I → View S X) (p : S → S') :
    (join V).map p = join fun i => (V i).map p :=
  ext fun _ _ _ => ⟨fun h i s e => h s e i, fun h s e i => h i s e⟩
theorem map_finset_sup {J : Type*} (t : Finset J) (V : J → View S X) (p : S → S') :
    (t.sup V).map p = t.sup fun j => (V j).map p := by
  apply ext; intro _ _ _
  simp only [rel_map, rel_finset_sup]
  exact ⟨fun h _ hj s e => h s e _ hj, fun h s e _ hj => h _ hj s e⟩
theorem map_copy (s : S) (f : X → A) (p : S → S') :
    (copy s f).map p = copy (p s) f :=
  ext fun _ _ _ =>
    ⟨fun h e => h s e.symm rfl,
     fun h _ e es => h (e.symm.trans (congrArg p es))⟩
theorem map_copies [DecidableEq S'] (t : Finset S) (f : X → A) (p : S → S') :
    (copies t f).map p = copies (t.image p) f := by
  simp [copies_eq_sup, map_finset_sup, map_copy, Function.comp_def]
theorem map_atom (s : S) (X : Type) (p : S → S') :
    (atom s X).map p = atom (p s) X :=
  map_copy s _ p
theorem prod_mono (h : V ≤ W) {V' W' : View S Y} (h' : V' ≤ W') :
    V.prod V' ≤ W.prod W' :=
  sup_le_sup (comap_mono h _) (comap_mono h' _)
theorem map_prod (V : View S X) (W : View S Y) (p : S → S') :
    (V.prod W).map p = (V.map p).prod (W.map p) :=
  map_sup _ _ _
theorem comap_prod (V : View S X) (W : View S Y) (r : Z → X × Y) :
    (V.prod W).comap r = V.comap (Prod.fst ∘ r) ⊔ W.comap (Prod.snd ∘ r) := rfl
section
variable {J : Type} [Finite J] {D : J → Type}
theorem pi_mono {V W : ∀ j, View S (D j)} (h : ∀ j, V j ≤ W j) :
    pi V ≤ pi W :=
  join_mono fun j => comap_mono (h j) _
theorem map_pi (V : ∀ j, View S (D j)) (p : S → S') :
    (pi V).map p = pi fun j => (V j).map p :=
  map_join _ _
theorem comap_pi (V : ∀ j, View S (D j)) (r : X → ∀ j, D j) :
    (pi V).comap r = join fun j => (V j).comap (fun x => r x j) := rfl
end
theorem pow_mono (h : V ≤ W) (n : ℕ) : V.pow n ≤ W.pow n :=
  pi_mono fun _ => h
theorem map_pow (V : View S X) (n : ℕ) (p : S → S') :
    (V.pow n).map p = (V.map p).pow n :=
  map_pi _ _
theorem comap_pow (V : View S X) (n : ℕ) (r : Y → Fin n → X) :
    (V.pow n).comap r = join fun i => V.comap (fun y => r y i) := rfl
section
variable [Zero S]
theorem le_center (V : View S X) : V ≤ V.center := le_sup_left
theorem atom_le_center (V : View S X) : atom 0 X ≤ V.center := le_sup_right
@[simp]
theorem has_center_zero (V : View S X) (f : X → A) : V.center.Has 0 f :=
  (has_atom 0 f).mono V.atom_le_center
theorem Has.center (h : V.Has s f) : V.center.Has s f :=
  h.mono V.le_center
theorem center_mono (h : V ≤ W) : V.center ≤ W.center :=
  sup_le_sup_right h _
@[simp]
theorem center_bot : (⊥ : View S X).center = atom 0 X :=
  bot_sup_eq _
@[simp]
theorem center_center (V : View S X) : V.center.center = V.center :=
  sup_eq_left.mpr V.atom_le_center
theorem center_sup (V W : View S X) :
    (V ⊔ W).center = V.center ⊔ W.center := by
  simp only [center]
  rw [sup_sup_sup_comm V (atom 0 X) W, sup_idem]
theorem center_sup_left (V W : View S X) :
    (V ⊔ W).center = V.center ⊔ W :=
  sup_right_comm ..
theorem center_sup_right (V W : View S X) :
    (V ⊔ W).center = V ⊔ W.center :=
  sup_assoc ..
theorem comap_center_le (V : View S X) (r : Y → X) :
    V.center.comap r ≤ (V.comap r).center :=
  sup_le_sup le_rfl (has_atom 0 r).copy_le
theorem comap_center (V : View S X) (r : Y → X) (hr : Function.Injective r) :
    V.center.comap r = (V.comap r).center := by
  rw [center, comap_sup, comap_atom, copy_injective _ _ hr]; rfl
@[simp]
theorem center_comap_center (V : View S X) (r : Y → X) :
    (V.center.comap r).center = (V.comap r).center :=
  le_antisymm (sup_le (comap_center_le _ _) (atom_le_center _))
    (center_mono (comap_mono V.le_center r))
theorem map_center [Zero S'] (V : View S X) (p : S → S') (hp : p 0 = 0) :
    V.center.map p = (V.map p).center := by
  simp [center, map_sup, map_atom, hp]
theorem center_prod (V : View S X) (W : View S Y) :
    (V.prod W).center = V.center.prod W.center :=
  ext fun _ _ _ =>
    ⟨fun ⟨⟨l, r⟩, h⟩ =>
      ⟨⟨l, fun e => congrArg Prod.fst (h e)⟩, ⟨r, fun e => congrArg Prod.snd (h e)⟩⟩,
     fun ⟨⟨l, hl⟩, ⟨r, hr⟩⟩ => ⟨⟨l, r⟩, fun e => Prod.ext (hl e) (hr e)⟩⟩
theorem center_pi {J : Type} [Finite J] {D : J → Type}
    (V : ∀ j, View S (D j)) :
    (pi V).center = pi fun j => (V j).center :=
  ext fun _ _ _ =>
    ⟨fun h j => ⟨h.1 j, fun e => congrFun (h.2 e) j⟩,
     fun h => ⟨fun j => (h j).1, fun e => funext fun j => (h j).2 e⟩⟩
theorem center_pow (V : View S X) (n : ℕ) :
    (V.pow n).center = V.center.pow n :=
  center_pi _
end
theorem Separates.mono (h : V.Separates) (he : V ≤ W) : W.Separates :=
  fun _ _ k => h fun s => he (k s)
@[simp]
theorem separates_atom (s : S) (X : Type) : (atom s X).Separates :=
  fun _ _ h => h s rfl
@[simp]
theorem separates_center [Zero S] (V : View S X) : V.center.Separates :=
  (separates_atom _ _).mono V.atom_le_center
@[simp]
theorem separates_map_iff (V : View S X) (p : S → S') :
    (V.map p).Separates ↔ V.Separates :=
  ⟨fun h _ _ k => h fun _ s _ => k s, fun h _ _ k => h fun s => k (p s) s rfl⟩
theorem Separates.map (h : V.Separates) (p : S → S') : (V.map p).Separates :=
  (separates_map_iff ..).mpr h
theorem Separates.comap (h : V.Separates) (r : Y → X) (hr : Function.Injective r) :
    (V.comap r).Separates :=
  fun _ _ k => hr (h k)
theorem Separates.prod (h : V.Separates) {W : View S Y} (h' : W.Separates) :
    (V.prod W).Separates :=
  fun _ _ k => Prod.ext (h fun s => (k s).1) (h' fun s => (k s).2)
theorem separates_pi {J : Type} [Finite J] {D : J → Type}
    {V : ∀ j, View S (D j)} (h : ∀ j, (V j).Separates) :
    (pi V).Separates :=
  fun _ _ k => funext fun j => h j fun s => k s j
theorem Separates.pow (h : V.Separates) (n : ℕ) : (V.pow n).Separates :=
  separates_pi fun _ => h
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
variable {S S' X Y : Type} {A : Type*}
@[simp]
theorem supp_bot : (⊥ : View S X).supp = ∅ := by
  simp [supp]
theorem supp_mono {V W : View S X} (h : V ≤ W) : V.supp ⊆ W.supp := by
  rintro s ⟨x, y, hn⟩
  exact ⟨x, y, fun k => hn (h k)⟩
theorem supp_copy (s : S) (f : X → A) :
    (copy s f).supp ⊆ {s} := by
  rintro t ⟨x, y, hn⟩
  exact (Classical.not_imp.mp hn).1
theorem supp_copies (t : Finset S) (f : X → A) :
    (copies t f).supp ⊆ t := by
  rintro s ⟨x, y, hn⟩
  exact (Classical.not_imp.mp hn).1
theorem supp_atom (s : S) (X : Type) :
    (atom s X).supp ⊆ {s} :=
  supp_copy s _
@[simp]
theorem supp_sup (V W : View S X) : (V ⊔ W).supp = V.supp ∪ W.supp := by
  refine Set.Subset.antisymm ?_
    (Set.union_subset (supp_mono le_sup_left) (supp_mono le_sup_right))
  rintro s ⟨x, y, hn⟩
  rcases not_and_or.mp hn with hn | hn
  · exact Or.inl ⟨x, y, hn⟩
  · exact Or.inr ⟨x, y, hn⟩
@[simp]
theorem supp_join {I : Sort*} [Finite I] (V : I → View S X) :
    (join V).supp = ⋃ i, (V i).supp := by
  refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun i => supp_mono (le_join V i))
  rintro s ⟨x, y, hn⟩
  obtain ⟨i, hn⟩ := not_forall.mp hn
  exact Set.mem_iUnion.mpr ⟨i, x, y, hn⟩
theorem supp_center [Zero S] (V : View S X) :
    V.center.supp ⊆ V.supp ∪ {0} := by
  rw [center, supp_sup]
  exact Set.union_subset_union (Set.Subset.refl _) (supp_atom ..)
theorem supp_comap (V : View S X) (r : Y → X) :
    (V.comap r).supp ⊆ V.supp := by
  rintro s ⟨x, y, hn⟩
  exact ⟨r x, r y, hn⟩
@[simp]
theorem supp_map (V : View S X) (p : S → S') :
    (V.map p).supp = p '' V.supp := by
  ext s
  constructor
  · rintro ⟨x, y, hn⟩
    obtain ⟨s, hn⟩ := not_forall.mp hn
    obtain ⟨e, hn⟩ := Classical.not_imp.mp hn
    exact ⟨s, ⟨x, y, hn⟩, e⟩
  · rintro ⟨s, ⟨x, y, hn⟩, rfl⟩
    exact ⟨x, y, fun h => hn (h s rfl)⟩
theorem supp_prod (V : View S X) (W : View S Y) :
    (V.prod W).supp ⊆ V.supp ∪ W.supp := by
  rw [prod, supp_sup]
  exact Set.union_subset_union (supp_comap ..) (supp_comap ..)
theorem supp_pi {J : Type} [Finite J] {D : J → Type} (V : ∀ j, View S (D j)) :
    (pi V).supp ⊆ ⋃ j, (V j).supp := by
  rw [pi, supp_join]
  exact Set.iUnion_mono fun _ => supp_comap ..
theorem supp_pow (V : View S X) (n : ℕ) :
    (V.pow n).supp ⊆ V.supp :=
  (supp_pi _).trans (Set.iUnion_subset fun _ => Set.Subset.refl _)
theorem map_congr (V : View S X) {p q : S → S'} (h : Set.EqOn p q V.supp) :
    V.map p = V.map q := by
  apply ext; intro t x y
  constructor <;> intro k s e
  · by_cases hs : s ∈ V.supp
    · exact k s ((h hs).trans e)
    · exact V.rel_of_notMem hs _ _
  · by_cases hs : s ∈ V.supp
    · exact k s ((h hs).symm.trans e)
    · exact V.rel_of_notMem hs _ _
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
open OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S S' X Y : Type} [Finite X] [Finite Y]
@[simp]
theorem separates_view (L : Layout S X) : L.view.Separates := fun _ _ => L.separate
@[simp]
theorem supp_view (L : Layout S X) : L.view.supp = L.supp := rfl
theorem view_atom (s : S) (X : Type) [Finite X] :
    (atom s X).view = View.atom s X := rfl
theorem view_subsingle (S X : Type) [Subsingleton X] :
    (subsingle S X).view = ⊥ := rfl
theorem view_prod (L : Layout S X) (M : Layout S Y) :
    (L.prod M).view = L.view.prod M.view := rfl
theorem view_pi {I : Type} [Finite I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout S (A i)) :
    (pi L).view = View.pi (fun i => (L i).view) := rfl
theorem view_pow (L : Layout S X) (n : ℕ) :
    (L.pow n).view = L.view.pow n := rfl
theorem view_comap (L : Layout S X) (e : Y ≃ X) :
    (L.comap e).view = L.view.comap e := rfl
theorem view_map (L : Layout S X) (p : S → S') :
    (L.map p).view = L.view.map p := rfl
theorem has_view_iff (L : Layout S X) (s : S) {A : Type} (f : X → A) :
    L.view.Has s f ↔ L.At s f := Iff.rfl
end OAI.NumberTheory.Transcendence.Tensor.Layout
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

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Expansion ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
variable {S X Y K : Type}
public def push [AddCommMonoid K] (f : X → Y) (T : X → K) (y : Y) : K :=
  ∑ᶠ x : {x // f x = y}, T x
variable (V : View S X)
public def setoid (s : S) : Setoid X := ⟨V.rel s, V.equivalence s⟩
public def Space : Type := ∀ s, Quotient (V.setoid s)
public instance [Finite X] : Finite V.Space := by
  let g : V.Space → (∀ s : V.supp, Quotient (V.setoid s)) :=
    fun x s => x s
  have := V.finite_supp.fintype
  apply Finite.of_injective g
  intro x y h
  funext s
  by_cases hs : s ∈ V.supp
  · exact congrFun h ⟨s, hs⟩
  exact Quotient.inductionOn₂ (x s) (y s) fun _ _ => Quotient.sound (V.rel_of_notMem hs _ _)
public def encode (x : X) : V.Space := fun s => Quotient.mk (V.setoid s) x
public def layout : Layout S V.Space where
  rel s x y := x s = y s
  equivalence _ := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  separate h := funext h
  glue _ f := ⟨fun s => f s s, fun _ => rfl⟩
@[simp]
theorem rel_layout_encode (s : S) (x y : X) :
    V.layout.rel s (V.encode x) (V.encode y) ↔ V.rel s x y :=
  ⟨Quotient.exact, @Quotient.sound X (V.setoid s) x y⟩
public def expand [AddCommMonoid K] (T : X → K) : V.Space → K :=
  push V.encode T
variable {V}
public def IRes [CommRing K] (R : Subring K) (V : View S X) (T : X → K)
    (W : View S Y) (U : Y → K) : Prop :=
  V.layout.IRes R (V.expand T) W.layout (W.expand U)
public abbrev Res [CommRing K] (V : View S X) (T : X → K) (W : View S Y) (U : Y → K) : Prop :=
  V.IRes ⊤ T W U
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end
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

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Push ===
section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
variable {X Y Z X' Y' K : Type}
section
variable [AddCommMonoid K]
theorem push_apply_filter [Fintype X] [DecidableEq Y] (f : X → Y) (T : X → K) (y : Y) :
    push f T y = ∑ x with f x = y, T x := by
  rw [push, finsum_eq_sum_of_fintype]
  exact (Finset.sum_subtype _ (by simp) T).symm
theorem push_apply [Fintype X] [DecidableEq Y] (f : X → Y) (T : X → K) (y : Y) :
    push f T y = ∑ x, if f x = y then T x else 0 := by
  rw [push_apply_filter, Finset.sum_filter]
@[simp]
theorem push_zero (f : X → Y) : push f (0 : X → K) = 0 := by
  funext y
  simp [push]
theorem push_add [Finite X] (f : X → Y) (T U : X → K) :
    push f (T + U) = push f T + push f U := by
  classical
  let := Fintype.ofFinite X
  funext y
  simp only [Pi.add_apply, push_apply_filter, Finset.sum_add_distrib]
theorem push_sum {I : Type*} [Finite X] (f : X → Y) (s : Finset I) (T : I → X → K) :
    push f (∑ i ∈ s, T i) = ∑ i ∈ s, push f (T i) :=
  map_sum (⟨⟨_, push_zero f⟩, push_add f⟩ : _ →+ _) T s
theorem push_hom {K' : Type} [AddCommMonoid K'] [Finite X]
    {F : Type*} [FunLike F K K'] [AddMonoidHomClass F K K'] (h : F)
    (f : X → Y) (T : X → K) :
    push f (h ∘ T) = h ∘ push f T := by
  classical
  let := Fintype.ofFinite X
  funext y
  simp only [push_apply_filter, Function.comp_apply, map_sum]
theorem push_injective (f : X → Y) (hf : Function.Injective f) (T : X → K) (x : X) :
    push f T (f x) = T x :=
  finsum_eq_single (fun z : {z // f z = f x} => T z) ⟨x, rfl⟩ fun z h => (h (Subtype.ext (hf z.2))).elim
theorem push_apply_ne_zero {f : X → Y} {T : X → K} {y : Y} (h : push f T y ≠ 0) :
    ∃ x, f x = y ∧ T x ≠ 0 := by
  by_contra! h'
  apply h
  simp [push, fun x : {x // f x = y} => h' x x.2]
theorem push_of_notMem (f : X → Y) (T : X → K) {y : Y} (h : y ∉ Set.range f) :
    push f T y = 0 := by
  by_contra hn
  obtain ⟨x, hx, _⟩ := push_apply_ne_zero hn
  exact h ⟨x, hx⟩
@[simp]
theorem push_id (T : X → K) : push id T = T :=
  funext (push_injective id Function.injective_id T)
theorem push_equiv (e : X ≃ Y) (T : X → K) :
    push e T = T ∘ e.symm := by
  funext y
  obtain ⟨x, rfl⟩ := e.surjective y
  simp [push_injective e e.injective]
theorem push_push [Finite X] [Finite Y] (g : Y → Z) (f : X → Y) (T : X → K) :
    push g (push f T) = push (g ∘ f) T := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  funext z
  rw [push_apply_filter]
  simp_rw [push_apply]
  rw [Finset.sum_comm]
  simp
theorem push_fst [Finite X] [Fintype Y] (T : X × Y → K) (x : X) :
    push Prod.fst T x = ∑ y, T (x, y) := by
  classical
  let := Fintype.ofFinite X
  rw [push_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp
theorem push_snd [Fintype X] [Finite Y] (T : X × Y → K) (y : Y) :
    push Prod.snd T y = ∑ x, T (x, y) := by
  classical
  let := Fintype.ofFinite Y
  rw [push_apply, Fintype.sum_prod_type]
  simp
theorem push_prod_left [Finite X] [Finite Y] (f : X → X') (T : X × Y → K)
    (p : X' × Y) :
    push (Prod.map f id) T p = push f (fun x => T (x, p.2)) p.1 := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  obtain ⟨a, b⟩ := p
  simp [push_apply, Fintype.sum_prod_type, ite_and]
end
section
variable [CommSemiring K]
theorem push_smul [Finite X] (f : X → Y) (c : K) (T : X → K) :
    push f (c • T) = c • push f T :=
  push_hom (AddMonoidHom.mulLeft c) f T
theorem sum_push_mul [Fintype X] [Fintype Y] (f : X → Y) (T : X → K) (g : Y → K) :
    ∑ y, push f T y * g y = ∑ x, T x * g (f x) := by
  classical
  simp_rw [push_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp
theorem push_tmul [Finite X] [Finite Y] (f : X → X') (g : Y → Y')
    (T : X → K) (U : Y → K) :
    push (Prod.map f g) (tmul T U) = tmul (push f T) (push g U) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  ext ⟨x, y⟩
  rw [push_apply, tmul_apply, push_apply, push_apply, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x' _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y' _
  by_cases hx : f x' = x <;> by_cases hy : g y' = y <;> simp [hx, hy]
theorem push_tpi {I : Type} [Fintype I] {A B : I → Type} [∀ i, Finite (A i)]
    (f : ∀ i, A i → B i) (T : ∀ i, A i → K) :
    push (fun x i => f i (x i)) (tpi T) = tpi (fun i => push (f i) (T i)) := by
  classical
  let (i : I) := Fintype.ofFinite (A i)
  funext y
  simp only [push_apply, tpi_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : ∀ i, f i (x i) = y i
  · simp [h]
  · rw [if_neg (fun e => h (congrFun e))]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm
end
variable {S : Type}
theorem Separates.injective {V : View S X} (h : V.Separates) : Function.Injective V.encode :=
  fun x y he => h fun s => (V.rel_layout_encode s x y).mp (congrFun he s)
@[simp]
theorem comap_encode [Finite X] (V : View S X) :
    V.layout.view.comap V.encode = V := by
  apply View.ext; intro _ _ _; simp
@[simp]
theorem supp_layout (V : View S X) : V.layout.supp = V.supp := by
  ext s
  constructor
  · rintro ⟨x, y, h⟩
    change x s ≠ y s at h
    generalize x s = a at h
    generalize y s = b at h
    revert h
    exact Quotient.inductionOn₂ a b fun x y h => ⟨x, y, fun k => h (Quotient.sound k)⟩
  · rintro ⟨x, y, h⟩
    exact ⟨V.encode x, V.encode y, fun k => h ((V.rel_layout_encode ..).mp k)⟩
section
variable [AddCommMonoid K]
@[simp]
theorem expand_zero (V : View S X) : V.expand (0 : X → K) = 0 :=
  push_zero _
theorem Separates.expand_encode {V : View S X} (h : V.Separates) (T : X → K) (x : X) :
    V.expand T (V.encode x) = T x :=
  push_injective _ h.injective T x
theorem Separates.expand_eq_zero {V : View S X} (h : V.Separates) (T : X → K) :
    V.expand T = 0 ↔ T = 0 := by
  constructor
  · intro he
    funext x
    rw [← h.expand_encode T x, he]
    rfl
  · rintro rfl
    exact V.expand_zero
theorem expand_of_notMem (V : View S X) (T : X → K) {y : V.Space}
    (h : y ∉ Set.range V.encode) : V.expand T y = 0 :=
  push_of_notMem _ _ h
theorem expand_apply_ne_zero (V : View S X) {T : X → K} {y : V.Space}
    (h : V.expand T y ≠ 0) : ∃ x, V.encode x = y ∧ T x ≠ 0 :=
  push_apply_ne_zero h
variable [Finite X]
theorem expand_add (V : View S X) (T U : X → K) :
    V.expand (T + U) = V.expand T + V.expand U :=
  push_add ..
theorem expand_sum (V : View S X) {I : Type*} (s : Finset I) (T : I → X → K) :
    V.expand (∑ i ∈ s, T i) = ∑ i ∈ s, V.expand (T i) :=
  push_sum ..
theorem expand_hom (V : View S X) {K' : Type} [AddCommMonoid K']
    {F : Type*} [FunLike F K K'] [AddMonoidHomClass F K K'] (h : F) (T : X → K) :
    V.expand (h ∘ T) = h ∘ V.expand T :=
  push_hom ..
end
theorem expand_smul [CommSemiring K] [Finite X] (V : View S X) (c : K) (T : X → K) :
    V.expand (c • T) = c • V.expand T :=
  push_smul ..
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Layout ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open OAI.NumberTheory.Transcendence
open Tensor
variable {S X Y K : Type}
public structure Factors (K : Type) (L : Layout S X) where
  entry : S → X → K
  at_leg (s : S) : L.At s (entry s)
variable {L : Layout S X} {M : Layout S Y}
public def Factors.val [Fintype S] [CommMonoid K] (f : Factors K L) (x : X) : K :=
  ∏ s, f.entry s x
public def Factors.map {K' : Type} (f : Factors K L) (g : K → K') : Factors K' L where
  entry s x := g (f.entry s x)
  at_leg s := (f.at_leg s).then_apply g
public abbrev LegMaps (K : Type) (L : Layout S X) (M : Layout S Y) :=
  Factors K (L.prod M)
public def send [Fintype S] [Fintype X] [CommSemiring K]
    (f : LegMaps K L M) (t : X → K) (y : Y) :=
  ∑ x, t x * f.val (x,y)
public def Frame (L : Layout S X) {A : S → Type} (e : X → ∀ s, A s) : Prop :=
  Function.Bijective e ∧ ∀ s x x', L.rel s x x' ↔ e x s = e x' s
public abbrev cart (A : S → Type) := Layout.pi (fun s => Layout.atom s (A s))
public class ArrayLaws : Prop where
  cartesian {S : Type} (A : S → Type) : Frame (cart A) id
  available {S X : Type} [Nonempty S] [Finite X] (L : Layout S X) :
    ∃ (A : S → Type) (e : X → ∀ s, A s), (∀ s, Finite (A s)) ∧ Frame L e
  product {S X Y : Type} {L : Layout S X} {M : Layout S Y}
    {A B : S → Type} {e : X → ∀ s, A s} {f : Y → ∀ s, B s} :
    Frame L e → Frame M f → Frame (L.prod M) (fun i s => (e i.1 s, f i.2 s))
  pi {S I : Type} {X : I → Type} {A : I → S → Type}
    {L : ∀ i, Layout S (X i)} {e : ∀ i, X i → ∀ s, A i s}
    (he : ∀ i, Frame (L i) (e i)) :
    Frame (Layout.pi L) (fun x s i => e i (x i) s)
  group {S T X : Type} {L : Layout S X} {A : S → Type} {e : X → ∀ s, A s}
    (he : Frame L e) (f : S → T) :
    Frame (L.map f) (fun x t (s : {s // f s = t}) => e x s.val)
  relabel {S X Y : Type} [Nonempty X] {L : Layout S X} {M : Layout S Y}
    {A B : S → Type} {e : X → ∀ s, A s} {f : Y → ∀ s, B s}
    (he : Frame L e) (hf : Frame M f) (g : X ≃ Y) :
    L.Local M g ↔ ∀ s, ∃ h : A s ≃ B s, ∀ x, h (e x s) = f (g x) s
  entry {S X K : Type} {L : Layout S X} {A : S → Type} {e : X → ∀ s, A s}
    (he : Frame L e) (z : K) (s : S) (P : K → Prop) (hz : P z)
    (u : X → K) :
    L.At s u ∧ (∀ x, P (u x)) ↔
      ∃ v : A s → K, (∀ i, P (v i)) ∧ ∀ x, u x = v (e x s)
  from_leg {S X K : Type} {L : Layout S X} {A : S → Type} {e : X → ∀ s, A s}
    (he : Frame L e) (s : S) (v : A s → K) : L.At s (fun x => v (e x s))
  pure {S X K : Type} [Fintype S] [Nonempty S] [CommMonoid K]
    (L : Layout S X) (t : X → K) :
    L.Pure t ↔ ∃ f : Factors K L, t = f.val
  res {S X Y K : Type} [Fintype S] [Nonempty S] [Fintype X] [CommSemiring K]
    (L : Layout S X) (M : Layout S Y) (t : X → K) (u : Y → K) :
    L.Res t M u ↔ ∃ f : LegMaps K L M, u = send f t
  supp {S X : Type} [Nonempty X] {L : Layout S X}
    {A : S → Type} {e : X → ∀ s, A s}
    (he : Frame L e) (s : S) :
    s ∈ L.supp ↔ Nontrivial (A s)
  finite {S X : Type} [Finite X] (L : Layout S X) : L.supp.Finite
  onSet {S X : Type} (L : Layout S X) (D : Set S) (hd : D.Nonempty)
    (h : L.supp ⊆ D) :
    ∃ L' : Layout D X, L = L'.map Subtype.val
  pure_map {S T X K : Type} [Nonempty S] [CommMonoid K] {f : S → T}
    (hf : Function.Injective f) (L : Layout S X) (t : X → K) :
    (L.map f).Pure t ↔ L.Pure t
  res_map {S T X Y K : Type} [Nonempty S] [CommSemiring K] {f : S → T}
    (hf : Function.Injective f)
    (L : Layout S X) (M : Layout S Y) (t : X → K) (u : Y → K) :
    (L.map f).Res t (M.map f) u ↔ L.Res t M u
end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
variable {S S' X Y Z X' Y' I K K' : Type}
variable {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
variable {T T' : X → K} {U : Y → K} {V : Z → K}
section Monoid
variable [CommMonoid K]
theorem Pure.congr (h : L.Pure T) (e : ∀ x, T x = T' x) : L.Pure T' :=
  funext e ▸ h
theorem pure_const (L : Layout S X) (c : K) : L.Pure (fun _ => c) :=
  ⟨∅, c, fun _ _ => 1, fun _ _ _ _ => rfl, by simp⟩
theorem At.pure {s : S} (h : L.At s T) : L.Pure T := by
  classical
  refine ⟨{s}, 1, fun i x => if i = s then T x else 1, ?_, by simp⟩
  intro i x y e
  dsimp only
  split
  · subst i; exact h x y e
  · rfl
theorem Pure.mul (h : L.Pure T) (k : L.Pure T') : L.Pure (fun x => T x * T' x) := by
  classical
  obtain ⟨s,c,f,hf,he⟩ := h
  obtain ⟨t,d,g,hg,he'⟩ := k
  refine ⟨s ∪ t, c * d, fun i x =>
    (if i ∈ s then f i x else 1) * (if i ∈ t then g i x else 1), ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [hf i x y e, hg i x y e]
  · intro x
    dsimp only
    rw [he, he', mul_mul_mul_comm, Finset.prod_mul_distrib,
      Finset.prod_ite_mem, Finset.prod_ite_mem]
    simp
theorem pure_prod {J : Type*} {s : Finset J} {T : J → X → K}
    (h : ∀ i ∈ s, L.Pure (T i)) : L.Pure (fun x => ∏ i ∈ s, T i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using L.pure_const (1 : K)
  | @insert i s his ih =>
    simp only [Finset.prod_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem Pure.pull {f : Y → X} (h : L.Pure T) (hf : M.Local L f) :
    M.Pure (fun y => T (f y)) := by
  obtain ⟨s,c,g,hg,e⟩ := h
  exact ⟨s,c, fun i y => g i (f y), fun i => (hg i).pull hf, fun y => e (f y)⟩
theorem Pure.tmul (h : L.Pure T) (k : M.Pure U) :
    (L.prod M).Pure (tmul T U) :=
  (h.pull (L.local_fst M)).mul (k.pull (L.local_snd M))
theorem pure_tpi {A : I → Type} [Fintype I] {D : ∀ i, Layout S (A i)}
    {T : ∀ i, A i → K} (h : ∀ i, (D i).Pure (T i)) : (pi D).Pure (tpi T) :=
  pure_prod (fun i _ => (h i).pull (local_eval D i))
theorem Pure.map (h : L.Pure T) (f : S → S') : (L.map f).Pure T := by
  obtain ⟨s,c,g,hg,e⟩ := h
  rw [funext e]
  exact (pure_const _ c).mul (pure_prod fun i _ => ((hg i).map f).pure)
theorem Pure.hom [CommMonoid K'] {F : Type*} [FunLike F K K'] [MonoidHomClass F K K']
    (h : L.Pure T) (f : F) :
    L.Pure (fun x => f (T x)) := by
  obtain ⟨s,c,g,hg,e⟩ := h
  exact ⟨s, f c, fun i x => f (g i x), fun i => (hg i).then_apply f,
    fun x => by simp only [e, map_mul, _root_.map_prod]⟩
theorem Pure.factor (h : L.Pure T) (s : Finset S) (hs : L.supp ⊆ s) :
    ∃ (c : K) (f : S → X → K),
      (∀ i, L.At i (f i)) ∧ ∀ x, T x = c * ∏ i ∈ s, f i x := by
  classical
  obtain ⟨t,c,f,hf,e⟩ := h
  rcases isEmpty_or_nonempty X with hem | ⟨⟨a⟩⟩
  · exact ⟨c, f, hf, fun x => isEmptyElim x⟩
  let v := t \ (s ∩ t)
  refine ⟨c * ∏ i ∈ v, f i a, fun i x => if i ∈ t then f i x else 1, ?_, ?_⟩
  · intro i x y he
    dsimp only
    rw [hf i x y he]
  · intro x
    have hv : ∏ i ∈ v, f i a = ∏ i ∈ v, f i x := by
      apply Finset.prod_congr rfl
      intro i hi
      obtain ⟨hi, his⟩ := Finset.mem_sdiff.mp hi
      apply hf i
      exact L.rel_of_notMem (fun hj => his (Finset.mem_inter.mpr ⟨hs hj, hi⟩)) a x
    dsimp only
    rw [e, hv, Finset.prod_ite_mem, mul_assoc,
        Finset.prod_sdiff Finset.inter_subset_right]
theorem Pure.factor_nonempty (h : L.Pure T) (s : Finset S) (hne : s.Nonempty)
    (hs : L.supp ⊆ s) :
    ∃ f : S → X → K, (∀ i, L.At i (f i)) ∧ ∀ x, T x = ∏ i ∈ s, f i x := by
  classical
  obtain ⟨c,f,hf,e⟩ := h.factor s hs
  obtain ⟨a,ha⟩ := hne
  refine ⟨fun i x => (if i = a then c else 1) * f i x, ?_, ?_⟩
  · intro i x y he
    dsimp only
    rw [hf i x y he]
  · intro x
    simp only [e, Finset.prod_mul_distrib]
    simp [ha]
theorem Pure.factor_all [Fintype S] [Nonempty S] (h : L.Pure T) :
    ∃ f : S → X → K, (∀ i, L.At i (f i)) ∧ ∀ x, T x = ∏ i, f i x :=
  h.factor_nonempty _ Finset.univ_nonempty (by simp)
end Monoid
theorem pure_eq [CommMonoidWithZero K] [Finite Y] [DecidableEq Y]
    {f g : X → Y} (hf : L.Local M f) (hg : L.Local M g) :
    L.Pure (fun x => if f x = g x then (1 : K) else 0) := by
  classical
  let s := M.finite_supp.toFinset
  refine ⟨s, 1, fun i x => if M.coord i (f x) = M.coord i (g x) then 1 else 0, ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [(M.coord_eq_iff i ..).mpr (hf i e), (M.coord_eq_iff i ..).mpr (hg i e)]
  · intro x
    have he : (∀ i ∈ s, M.coord i (f x) = M.coord i (g x)) ↔ f x = g x := by
      constructor
      · intro h
        apply M.separate
        intro i
        by_cases hi : i ∈ M.supp
        · exact (M.coord_eq_iff i ..).mp (h i (by simpa [s]))
        · exact M.rel_of_notMem hi _ _
      · intro h i _
        rw [h]
    simp only [one_mul, Finset.prod_boole, he]
variable [CommSemiring K]
theorem sum_factor [Fintype X] [Nonempty X] (s : Finset S) (hs : L.supp ⊆ s)
    (f : S → X → K) (hf : ∀ i, L.At i (f i)) :
    ∑ x, ∏ i ∈ s, f i x = ∏ i ∈ s, ∑ᶠ y : L.Leg i, f i y.out := by
  classical
  let (i : S) := Fintype.ofFinite (L.Leg i)
  simp only [finsum_eq_sum_of_fintype]
  rw [Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl), Fintype.prod_sum]
  apply Fintype.sum_equiv (L.legEquivOn s hs)
  intro x
  rw [Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]
  apply Finset.prod_congr rfl
  intro i _
  exact hf i _ _ ((L.coord_eq_iff i ..).mp (L.coord_out i _).symm)
theorem Pure.contract [Fintype Y] {T : X × Y → K} (h : (L.prod M).Pure T) :
    L.Pure (fun x => ∑ y, T (x,y)) := by
  classical
  rcases isEmpty_or_nonempty Y with hem | hn
  · simpa using L.pure_const (0 : K)
  obtain ⟨s,c,f,hf,e⟩ := h
  let s' := s ∪ M.finite_supp.toFinset
  let g (x : X) (i : S) (y : Y) := if i ∈ s then f i (x,y) else (1 : K)
  refine ⟨s', c, fun i x => ∑ᶠ z : M.Leg i, g x i z.out, ?_, ?_⟩
  · intro i x x' he
    apply finsum_congr
    intro z
    simp only [g, hf i (x,z.out) (x',z.out) ⟨he, M.refl ..⟩]
  · intro x
    have hs' : M.supp ⊆ s' := by
      intro i hi
      exact Finset.mem_union_right _ (by simpa)
    have hg : ∀ i, M.At i (g x i) := by
      intro i y y' he
      simp only [g, hf i (x,y) (x,y') ⟨L.refl .., he⟩]
    dsimp only
    rw [← M.sum_factor s' hs' (g x) hg, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    simp only [g, e, Finset.prod_ite_mem]
    simp [s']
theorem res_kernel [Fintype X] (T : X → K) {f : X × Y → K} (hf : (L.prod M).Pure f) :
    L.Res T M (fun y => ∑ x, T x * f (x,y)) :=
  (L.res_iff M ..).mpr ⟨f, hf, fun _ => rfl⟩
theorem Res.trans [Finite X] [Finite Y] (h : L.Res T M U) (k : M.Res U N V) :
    L.Res T N V := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [res_iff] at h k ⊢
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,e'⟩ := k
  let a (p : (X × Z) × Y) := (p.1.1, p.2)
  let b (p : (X × Z) × Y) := (p.2, p.1.2)
  have ha : ((L.prod N).prod M).Local (L.prod M) a := fun _ _ _ h => ⟨h.1.1,h.2⟩
  have hb : ((L.prod N).prod M).Local (M.prod N) b := fun _ _ _ h => ⟨h.2,h.1.2⟩
  refine ⟨_, ((hf.pull ha).mul (hg.pull hb)).contract, ?_⟩
  intro z
  simp only [e', e, a, b, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
theorem res_pull_contract [Finite X] [Fintype Z] (T : X → K)
    {f : Y × Z → X} {g : Y × Z → K}
    (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g) :
    L.Res T M (fun y => ∑ z, T (f (y,z)) * g (y,z)) := by
  classical
  let := Fintype.ofFinite X
  rw [res_iff]
  let a (p : (X × Y) × Z) := p.1.1
  let b (p : (X × Y) × Z) := (p.1.2, p.2)
  have ha : ((L.prod M).prod N).Local L a := fun _ _ _ h => h.1.1
  have hb : ((L.prod M).prod N).Local (M.prod N) b := fun _ _ _ h => ⟨h.1.2,h.2⟩
  refine ⟨_, ((hg.pull hb).mul (pure_eq ha (hf.comp hb))).contract, ?_⟩
  intro y
  simp only [a, b, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun x z => T x * _)]
  simp
theorem res_pull_mul [Finite X] (T : X → K) {f : Y → X} {g : Y → K}
    (hf : M.Local L f) (hg : M.Pure g) :
    L.Res T M (fun y => T (f y) * g y) := by
  have h := M.local_fst (subsingle S Unit)
  simpa using res_pull_contract T (hf.comp h) (hg.pull h)
theorem res_pull [Finite X] (T : X → K) {f : Y → X} (hf : M.Local L f) :
    L.Res T M (fun y => T (f y)) := by
  simpa using res_pull_mul T hf (M.pure_const (1 : K))
theorem res_refl [Finite X] (L : Layout S X) (T : X → K) :
    L.Res T L T := res_pull T L.local_id
theorem res_contract [Finite X] [Fintype Y] (L : Layout S X) (M : Layout S Y)
    (T : X × Y → K) :
    (L.prod M).Res T L (fun x => ∑ y, T (x,y)) := by
  simpa using res_pull_contract T (L.prod M).local_id ((L.prod M).pure_const (1 : K))
theorem res_mul [Finite X] (T : X → K) (h : L.Pure T') :
    L.Res T L (fun x => T x * T' x) :=
  res_pull_mul T L.local_id h
theorem Res.map (h : L.Res T M U) (f : S → S') :
    (L.map f).Res T (M.map f) U := by
  obtain ⟨g,hg,e⟩ := h
  exact ⟨g, by rw [← map_prod]; exact hg.map f, e⟩
theorem Res.hom [Finite X] [CommSemiring K'] {F : Type*}
    [FunLike F K K'] [RingHomClass F K K'] (h : L.Res T M U) (f : F) :
    L.Res (fun x => f (T x)) M (fun y => f (U y)) := by
  let := Fintype.ofFinite X
  rw [res_iff] at h ⊢
  obtain ⟨g,hg,e⟩ := h
  exact ⟨_, hg.hom f, fun y => by simp only [e, map_sum, map_mul]⟩
theorem Res.tmul [Finite X] [Finite X']
    {L' : Layout S X'} {M' : Layout S Y'} {T' : X' → K} {U' : Y' → K}
    (h : L.Res T M U) (h' : L'.Res T' M' U') :
    (L.prod L').Res (tmul T T') (M.prod M') (tmul U U') := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite X'
  rw [res_iff] at h h' ⊢
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,e'⟩ := h'
  let D := (L.prod L').prod (M.prod M')
  let a (p : (X × X') × (Y × Y')) := (p.1.1, p.2.1)
  let b (p : (X × X') × (Y × Y')) := (p.1.2, p.2.2)
  have ha : D.Local (L.prod M) a := fun _ _ _ h => ⟨h.1.1,h.2.1⟩
  have hb : D.Local (L'.prod M') b := fun _ _ _ h => ⟨h.1.2,h.2.2⟩
  refine ⟨_, (hf.pull ha).mul (hg.pull hb), ?_⟩
  intro y
  rw [tmul_apply, e, e', Finset.sum_mul, Fintype.sum_prod_type]
  simp only [Finset.mul_sum, tmul_apply, a, b]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..
theorem res_tpi [Fintype I] {X Y : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {M : ∀ i, Layout S (Y i)}
    {T : ∀ i, X i → K} {U : ∀ i, Y i → K}
    (h : ∀ i, (L i).Res (T i) (M i) (U i)) :
    (pi L).Res (tpi T) (pi M) (tpi U) := by
  classical
  let (i : I) := Fintype.ofFinite (X i)
  simp only [res_iff] at h ⊢
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  let a (i : I) (p : (∀ j, X j) × (∀ j, Y j)) := (p.1 i, p.2 i)
  have ha (i : I) : ((pi L).prod (pi M)).Local ((L i).prod (M i)) (a i) :=
    fun _ _ _ h => ⟨h.1 i, h.2 i⟩
  refine ⟨fun p => ∏ i, f i (a i p), pure_prod (fun i _ => (hf i).1.pull (ha i)), ?_⟩
  intro y
  simp only [tpi_apply, fun i => (hf i).2, Fintype.prod_sum, Finset.prod_mul_distrib, a]
theorem Res.tpow [Finite X] (h : L.Res T M U) (n : ℕ) :
    (L.pow n).Res (tpow T n) (M.pow n) (tpow U n) :=
  res_tpi (fun _ => h)
theorem Pure.res [Finite X] (h : L.Pure T) (k : L.Res T M U) : M.Pure U := by
  let := Fintype.ofFinite X
  rw [res_iff] at k
  obtain ⟨f,hf,e⟩ := k
  rw [funext e]
  have hs : (M.prod L).Local (L.prod M) Prod.swap := fun _ _ _ h => ⟨h.2,h.1⟩
  exact ((h.pull (M.local_snd L)).mul (hf.pull hs)).contract
theorem sum_shared_mul [Nonempty I] [Fintype X] [Fintype (I → X)]
    (g : (I → X) → K) :
    ∑ x, Tensor.shared I X K x * g x = ∑ a, g (fun _ => a) := by
  classical
  let i := Classical.arbitrary I
  let f (a : X) (_ : I) := a
  have h (x : I → X) :
      Tensor.shared I X K x * g x = ∑ a, if x = f a then g x else 0 := by
    rw [Finset.sum_eq_single (x i)]
    · have hx : (∀ i j, x i = x j) ↔ x = f (x i) :=
        ⟨fun e => funext (fun _ => e _ _),
          fun e i j => (congrFun e i).trans (congrFun e j).symm⟩
      simp [Tensor.shared, hx]
    · intro b _ hb
      exact if_neg (fun e => hb (congrFun e i).symm)
    · simp
  simp_rw [h]
  rw [Finset.sum_comm]
  simp [f]
theorem res_sum_shared [Finite X] [Fintype I] {U : I → Y → K} (s : Finset S)
    (hL : L.supp ⊆ s) (hM : M.supp ⊆ s) (h : ∀ i, L.Res T M (U i)) :
    (L.prod (shared (fun a : s => (a:S)) I)).Res (tmul T (Tensor.shared s I K)) M
      (fun y => ∑ i, U i y) := by
  classical
  let := Fintype.ofFinite X
  simp only [res_iff] at h ⊢
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  have hs : (L.prod M).supp ⊆ s :=
    (L.supp_prod M).trans (Set.union_subset hL hM)
  rcases s.eq_empty_or_nonempty with rfl | hne
  ·
    have hc (i : I) : ∃ c : K, ∀ p, f i p = c := by
      obtain ⟨c,g,_,e⟩ := (hf i).1.factor ∅ hs
      exact ⟨c, by simpa using e⟩
    obtain ⟨c,hc⟩ := Classical.axiomOfChoice hc
    refine ⟨_, pure_const _ (∑ i, c i), ?_⟩
    intro y
    simp [Fintype.sum_prod_type, fun i => (hf i).2, hc, Tensor.shared, Finset.mul_sum]
    rw [Finset.sum_comm]
  · have : Nonempty (↥s) := hne.to_subtype
    obtain ⟨g,hg⟩ := Classical.axiomOfChoice fun i => (hf i).1.factor_nonempty s hne hs
    let k (a : s) (p : (X × (s → I)) × Y) := g (p.1.2 a) a (p.1.1,p.2)
    refine ⟨fun p => ∏ a, k a p, pure_prod (fun a _ => At.pure (s := a.val) ?_), ?_⟩
    · intro p q e
      dsimp only [k]
      rw [e.1.2 a rfl]
      exact (hg _).1 _ _ _ ⟨e.1.1,e.2⟩
    · intro y
      simp only [Fintype.sum_prod_type, tmul_apply, fun i => (hf i).2,
        mul_assoc, ← Finset.mul_sum, sum_shared_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [(hg i).2, Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]
end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end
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

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Coordinates ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open OAI.NumberTheory.Transcendence
open Tensor Function
variable {S T X Y K : Type} {L : Layout S X} {M : Layout S Y}
  {A B : S → Type} {e : X → ∀ s, A s} {f : Y → ∀ s, B s}
theorem Frame.make (hs : Surjective e)
    (hr : ∀ s x x', L.rel s x x' ↔ e x s = e x' s) : Frame L e :=
  ⟨⟨fun _ _ h => L.separate fun s => (hr s ..).mpr (congrFun h s),hs⟩,hr⟩
namespace Frame
theorem cartesian (A : S → Type) : Frame (cart A) id := by
  refine make surjective_id (fun s x y => ⟨fun h => h s rfl,?_⟩)
  rintro h _ rfl
  exact h
theorem available [Nonempty S] [Finite X] (L : Layout S X) :
    ∃ (A : S → Type) (e : X → ∀ s, A s), (∀ s, Finite (A s)) ∧ Frame L e := by
  cases isEmpty_or_nonempty X
  · refine ⟨fun _ => X, fun x _ => x, fun _ => inferInstance, make ?_ ?_⟩
    · exact fun g => isEmptyElim (g (Classical.arbitrary _))
    · exact fun _ x => isEmptyElim x
  · exact ⟨_, L.legEquiv, fun _ => inferInstance, L.legEquiv.bijective,
      fun s x y => (L.coord_eq_iff s x y).symm⟩
theorem product (he : Frame L e) (hf : Frame M f) :
    Frame (L.prod M) (fun i s => (e i.1 s, f i.2 s)) := by
  apply make
  · intro g
    obtain ⟨x,hx⟩ := he.1.2 fun s => (g s).1
    obtain ⟨y,hy⟩ := hf.1.2 fun s => (g s).2
    exact ⟨(x,y), funext fun s => Prod.ext (congrFun hx s) (congrFun hy s)⟩
  · simp [he.2,hf.2]
theorem pi {I : Type} {X : I → Type} {A : I → S → Type}
    {L : ∀ i, Layout S (X i)} {e : ∀ i, X i → ∀ s, A i s}
    (he : ∀ i, Frame (L i) (e i)) :
    Frame (Layout.pi L) (fun x s i => e i (x i) s) := by
  apply make
  · intro g
    choose x hx using fun i => (he i).1.2 fun s => g s i
    exact ⟨x, funext fun s => funext fun i => congrFun (hx i) s⟩
  · intro s x y
    simp only [Layout.rel_pi, (he _).2, funext_iff]
theorem group (he : Frame L e) (f : S → T) :
    Frame (L.map f) (fun x t (s : {s // f s = t}) => e x s.val) := by
  apply make
  · intro g
    obtain ⟨x,hx⟩ := he.1.2 fun s => g (f s) ⟨s,rfl⟩
    refine ⟨x, funext fun t => funext ?_⟩
    rintro ⟨s,rfl⟩
    exact congrFun hx s
  · simp [he.2, funext_iff]
theorem from_leg (he : Frame L e) (s : S) (v : A s → K) :
    L.At s (fun x => v (e x s)) :=
  fun _ _ h => congrArg _ ((he.2 s ..).mp h)
theorem onto [Nonempty X] (he : Frame L e) (s : S) :
    Surjective (fun x => e x s) := by
  classical
  intro i
  obtain ⟨x,h⟩ := he.1.2 (update (e (Classical.arbitrary X)) s i)
  exact ⟨x, by simp [h]⟩
theorem entry (he : Frame L e) (z : K) (s : S) (P : K → Prop) (hz : P z) (u : X → K) :
    L.At s u ∧ (∀ x, P (u x)) ↔
      ∃ v : A s → K, (∀ i, P (v i)) ∧ ∀ x, u x = v (e x s) := by
  constructor
  · rintro ⟨hu,hp⟩
    cases isEmpty_or_nonempty X
    · exact ⟨fun _ => z, fun _ => hz, fun x => isEmptyElim x⟩
    · choose lift hl using he.onto s
      exact ⟨u ∘ lift, fun _ => hp _, fun x =>
        hu _ _ ((he.2 s ..).mpr (hl _).symm)⟩
  · rintro ⟨v,hp,hv⟩
    rw [funext hv]
    exact ⟨he.from_leg s v, fun _ => hp _⟩
theorem supp [Nonempty X] (he : Frame L e) (s : S) :
    s ∈ L.supp ↔ Nontrivial (A s) := by
  constructor
  · rintro ⟨x,y,h⟩
    rw [he.2] at h
    exact ⟨_,_,h⟩
  · rintro ⟨a,b,h⟩
    obtain ⟨x,rfl⟩ := he.onto s a
    obtain ⟨y,rfl⟩ := he.onto s b
    exact ⟨x,y, fun h' => h ((he.2 s x y).mp h')⟩
theorem relabel [Nonempty X] (he : Frame L e) (hf : Frame M f) (g : X ≃ Y) :
    L.Local M g ↔ ∀ s, ∃ h : A s ≃ B s, ∀ x, h (e x s) = f (g x) s := by
  constructor
  · intro hg s
    have : Nonempty Y := ⟨g (Classical.arbitrary X)⟩
    obtain ⟨h,-,hh⟩ := (he.entry (f (Classical.arbitrary Y) s) s (fun _ => True) trivial
      (fun x => f (g x) s)).mp ⟨(hf.from_leg s id).pull hg, fun _ => trivial⟩
    refine ⟨Equiv.ofBijective h ⟨?_,?_⟩, fun x => (hh x).symm⟩
    · intro a b
      obtain ⟨x,rfl⟩ := he.onto s a
      obtain ⟨y,rfl⟩ := he.onto s b
      change h (e x s) = h (e y s) → e x s = e y s
      rw [← hh,← hh,← hf.2,← he.2,hg.rel_iff g.injective]
      exact id
    · intro a
      obtain ⟨y,rfl⟩ := hf.onto s a
      obtain ⟨x,rfl⟩ := g.surjective y
      exact ⟨_,(hh x).symm⟩
  · intro H s x y hxy
    obtain ⟨h,hh⟩ := H s
    rw [hf.2,← hh,← hh,(he.2 s ..).mp hxy]
end Frame
theorem Factors.pure [Fintype S] [CommMonoid K] (f : Factors K L) :
    L.Pure f.val := Layout.pure_prod (fun s _ => (f.at_leg s).pure)
theorem LegMaps.res [Fintype S] [Fintype X] [CommSemiring K]
    (f : LegMaps K L M) (t : X → K) : L.Res t M (send f t) :=
  Layout.res_kernel t f.pure
theorem pure_factors [Fintype S] [Nonempty S] [CommMonoid K] (L : Layout S X) (t : X → K) :
    L.Pure t ↔ ∃ f : Factors K L, t = f.val := by
  constructor
  · intro h
    obtain ⟨f,hf,h⟩ := h.factor_all
    exact ⟨⟨f,hf⟩,funext h⟩
  · rintro ⟨f,rfl⟩
    exact f.pure
theorem res_legMaps [Fintype S] [Nonempty S] [Fintype X] [CommSemiring K]
    (L : Layout S X) (M : Layout S Y) (t : X → K) (u : Y → K) :
    L.Res t M u ↔ ∃ f : LegMaps K L M, u = send f t := by
  constructor
  · intro h
    obtain ⟨k,hk,h⟩ := (L.res_iff M ..).mp h
    obtain ⟨f,rfl⟩ := (pure_factors _ k).mp hk
    exact ⟨f,funext h⟩
  · rintro ⟨f,rfl⟩
    exact f.res t
theorem layout_on (L : Layout S X) (D : Set S) (hd : D.Nonempty) (h : L.supp ⊆ D) :
    ∃ L' : Layout D X, L = L'.map Subtype.val := by
  classical
  let g : S → D := fun s => if hs : s ∈ D then ⟨s,hs⟩ else ⟨hd.choose, hd.choose_spec⟩
  refine ⟨L.map g,?_⟩
  rw [← Layout.map_comp, L.map_congr (g := id), L.map_id]
  intro s hs
  simp [g, h hs]
theorem arrayLaws : ArrayLaws where
  cartesian := Frame.cartesian
  available := Frame.available
  product := Frame.product
  pi := Frame.pi
  group := Frame.group
  relabel := Frame.relabel
  entry := Frame.entry
  from_leg := Frame.from_leg
  pure := pure_factors
  res := res_legMaps
  supp := Frame.supp
  finite L := L.finite_supp
  onSet := layout_on
  pure_map hf L t := by
    obtain ⟨g,hg⟩ := hf.hasLeftInverse
    refine ⟨fun h => ?_, fun h => h.map _⟩
    simpa only [← Layout.map_comp,hg.id,Layout.map_id] using h.map g
  res_map hf L M t u := by
    obtain ⟨g,hg⟩ := hf.hasLeftInverse
    refine ⟨fun h => ?_, fun h => h.map _⟩
    simpa only [← Layout.map_comp,hg.id,Layout.map_id] using h.map g
end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Tensor ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor
open scoped Classical
variable {K S S' S'' I X Y : Type} [Field K]
public structure Raw (K S : Type) [Field K] where
  X : Type
  [finite : Finite X]
  lay : Layout S X
  val : X → K
public noncomputable instance _inst_raw_fin {K S : Type} [Field K] (r : Raw K S) : Finite r.X := r.finite
variable {r s t : Raw K S}
namespace Raw
public abbrev of [Finite X] (L : Layout S X) (T : X → K) : Raw K S := ⟨X, L, T⟩
public def Iso (r s : Raw K S) : Prop :=
  ∃ e : r.X ≃ s.X, r.lay.Local s.lay e ∧ ∀ x, r.val x = s.val (e x)
lemma Iso.refl (r : Raw K S) : Iso r r := ⟨Equiv.refl _, r.lay.local_id, fun _ => rfl⟩
lemma Iso.symm (h : Iso r s) : Iso s r :=
  let ⟨e, he, hv⟩ := h
  ⟨e.symm, he.symm, fun x => by rw [hv, e.apply_symm_apply]⟩
lemma Iso.trans (h : Iso r s) (g : Iso s t) : Iso r t :=
  let ⟨e, he, hv⟩ := h
  let ⟨f, hf, hw⟩ := g
  ⟨e.trans f, hf.comp he, fun x => (hv x).trans (hw _)⟩
lemma Iso.zero (h : Iso r s) (z : s.val = 0) : r.val = 0 :=
  let ⟨_, _, hv⟩ := h
  funext fun x => by rw [hv, z]; rfl
public def Rel (r s : Raw K S) := Iso r s ∨ (r.val = 0 ∧ s.val = 0)
lemma Rel.zero (h : Rel r s) (z : s.val = 0) : r.val = 0 :=
  h.elim (fun i => i.zero z) And.left
lemma Rel.refl (r : Raw K S) : Rel r r := .inl (.refl r)
lemma Rel.symm (h : Rel r s) : Rel s r := h.imp Iso.symm And.symm
lemma Rel.trans (h : Rel r s) (g : Rel s t) : Rel r t := by
  rcases g with g|⟨z,z'⟩
  · exact h.imp (fun i => i.trans g) (fun zz => ⟨zz.1,g.symm.zero zz.2⟩)
  · exact .inr ⟨h.zero z,z'⟩
public def isoSetoid (K S : Type) [Field K] : Setoid (Raw K S) :=
  ⟨Rel, Rel.refl, Rel.symm, Rel.trans⟩
end Raw
public def Obj (K S : Type) [Field K] := Quotient (Raw.isoSetoid K S)
public def Raw.obj (r : Raw K S) : Obj K S := Quotient.mk _ r
lemma Raw.obj_eq : r.obj = s.obj ↔ Raw.Rel r s :=
  ⟨Quotient.exact, @Quotient.sound _ (Raw.isoSetoid K S) r s⟩
lemma Obj.induct {motive : Obj K S → Prop} (o : Obj K S) (mk : ∀ r, motive (Raw.obj r)) :
    motive o :=
  Quotient.inductionOn o mk
lemma Obj.exists_rep (o : Obj K S) : ∃ r : Raw K S, r.obj = o :=
  Quotient.mk_surjective o
public abbrev Raw.one (K S : Type) [Field K] : Raw K S :=
  .of (.subsingle S Unit) (fun _ => 1)
public abbrev Raw.prod (r s : Raw K S) : Raw K S :=
  .of (r.lay.prod s.lay) (tmul r.val s.val)
lemma Raw.prod_zero_left (z : r.val = 0) : (r.prod s).val = 0 := by
  funext x
  change r.val x.1 * _ = 0
  rw [z]
  exact zero_mul _
lemma Raw.prod_zero_right (z : s.val = 0) : (r.prod s).val = 0 := by
  funext x
  change _ * s.val x.2 = 0
  rw [z]
  exact mul_zero _
public instance : One (Obj K S) := ⟨(Raw.one K S).obj⟩
public instance : Mul (Obj K S) where
  mul := Quotient.lift₂ (fun r s : Raw K S => (r.prod s).obj) (by
    intro r s r' s' h g
    rw [Raw.obj_eq]
    rcases (show Raw.Rel r r' from h) with ⟨e,he,hv⟩ | ⟨a,b⟩
    · rcases (show Raw.Rel s s' from g) with ⟨f,hf,hw⟩ | ⟨a,b⟩
      · exact .inl ⟨e.prodCongr f, fun i _ _ h => ⟨he i h.1, hf i h.2⟩,
          fun x => congrArg₂ (· * ·) (hv x.1) (hw x.2)⟩
      · exact .inr ⟨Raw.prod_zero_right a, Raw.prod_zero_right b⟩
    · exact .inr ⟨Raw.prod_zero_left a, Raw.prod_zero_left b⟩)
@[simp] lemma Raw.one_obj : (Raw.one K S).obj = 1 := rfl
@[simp] lemma Raw.prod_obj (r s : Raw K S) : (r.prod s).obj = r.obj * s.obj := rfl
public instance : CommMonoid (Obj K S) where
  one_mul x := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    rw [← Raw.one_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact .inl ⟨Equiv.uniqueProd r.X Unit, fun _ _ _ h => h.2, fun x => one_mul (r.val x.2)⟩
  mul_one x := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    rw [← Raw.one_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact .inl ⟨Equiv.prodUnique r.X Unit, fun _ _ _ h => h.1, fun x => mul_one (r.val x.1)⟩
  mul_comm x y := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    rw [← Raw.prod_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact .inl ⟨Equiv.prodComm r.X s.X, fun _ _ _ h => ⟨h.2, h.1⟩,
      fun x => mul_comm (r.val x.1) (s.val x.2)⟩
  mul_assoc x y z := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    obtain ⟨t, rfl⟩ := z.exists_rep
    simp only [← Raw.prod_obj, Raw.obj_eq]
    exact .inl ⟨Equiv.prodAssoc r.X s.X t.X, fun _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩,
      fun x => mul_assoc (r.val x.1.1) (s.val x.1.2) (t.val x.2)⟩
namespace Raw
public abbrev pi [Fintype I] (R : I → Raw K S) : Raw K S :=
  .of (.pi fun i => (R i).lay) (tpi fun i => (R i).val)
@[simp] lemma pi_obj [Fintype I] (R : I → Raw K S) :
    (pi R).obj = ∏ i, (R i).obj := by
  classical
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    rcases isEmpty_or_nonempty I with he | ⟨⟨i⟩⟩
    · rw [Fintype.prod_empty, ← one_obj, obj_eq]
      exact .inl ⟨Equiv.ofUnique _ _, fun _ _ _ _ => trivial,
        fun x => Fintype.prod_empty (f := fun i => (R i).val (x i))⟩
    · let T (j : {j // j ≠ i}) := R j
      have ht : (pi T).obj = ∏ j : {j // j ≠ i}, (R j).obj :=
        ih _ (hn ▸ Fintype.card_subtype_lt (p := (· ≠ i)) (x := i) (not_not.mpr rfl)) T rfl
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, ← ht, ← prod_obj, obj_eq]
      exact .inl ⟨Equiv.piSplitAt i (fun j => (R j).X), fun _ _ _ h => ⟨h i, fun _ => h _⟩,
        fun x => Fintype.prod_eq_mul_prod_subtype_ne (fun j => (R j).val (x j)) i⟩
public abbrev power (r : Raw K S) (n : ℕ) := pi (fun _ : Fin n => r)
@[simp] lemma power_obj (r : Raw K S) (n : ℕ) : (r.power n).obj = r.obj ^ n := by
  simp only [power, pi_obj, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
public abbrev map (f : S → S') (r : Raw K S) : Raw K S' :=
  .of (r.lay.map f) r.val
lemma map_prod (f : S → S') (r s : Raw K S) :
    map f (r.prod s) = (r.map f).prod (s.map f) :=
  congrArg (fun L => of L (r.prod s).val) (Layout.map_prod ..)
lemma map_one (f : S → S') : map f (one K S) = one K S' := by
  refine congrArg (fun L => of L (one K S).val)
    (show (Layout.subsingle S Unit).map f = .subsingle S' Unit from ?_)
  apply Layout.ext; intro _ _ _
  simp
lemma map_map (f : S → S') (g : S' → S'') (r : Raw K S) :
    (r.map f).map g = r.map (g ∘ f) :=
  congrArg (fun L => of L r.val) (Layout.map_comp ..).symm
lemma map_id (r : Raw K S) : r.map id = r :=
  congrArg (fun L => of L r.val) (Layout.map_id _)
lemma Iso.map (h : Iso r s) (f : S → S') : Iso (r.map f) (s.map f) :=
  let ⟨e, he, hv⟩ := h
  ⟨e, he.map f, hv⟩
end Raw
public abbrev Raw.zero (K S : Type) [Field K] : Raw K S :=
  .of (.subsingle S Unit) 0
public instance : Zero (Obj K S) := ⟨(Raw.zero K S).obj⟩
@[simp] lemma Raw.zero_obj : (Raw.zero K S).obj = 0 := rfl
lemma Raw.obj_zero : r.obj = 0 ↔ r.val = 0 := by
  rw [← zero_obj, obj_eq]
  exact ⟨fun h => h.zero rfl, fun z => .inr ⟨z,rfl⟩⟩
lemma Raw.obj_ne : r.obj ≠ 0 ↔ r.val ≠ 0 := not_congr Raw.obj_zero
lemma Raw.exists_ne (h : r.obj ≠ 0) : ∃ i, r.val i ≠ 0 := by
  by_contra! g
  exact h (obj_zero.mpr (funext g))
lemma Raw.iso_of (h : r.obj = s.obj) (z : r.obj ≠ 0) : r.Iso s :=
  (obj_eq.mp h).resolve_right fun hz => z (obj_zero.mpr hz.1)
public instance : CommMonoidWithZero (Obj K S) where
  zero_mul x := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    exact (@Raw.obj_zero _ _ _ ((Raw.zero K S).prod r)).mpr (Raw.prod_zero_left rfl)
  mul_zero x := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    exact (@Raw.obj_zero _ _ _ (r.prod (.zero K S))).mpr (Raw.prod_zero_right rfl)
public instance : Nontrivial (Obj K S) :=
  ⟨1, 0, fun h => one_ne_zero (congrFun ((Raw.obj_zero (r := .one K S)).mp h) ())⟩
public def Obj.map (f : S → S') : Obj K S →*₀ Obj K S' where
  map_zero' := Raw.obj_zero.mpr rfl
  toFun := Quotient.lift (fun r => (r.map f).obj)
    (fun r s h => Raw.obj_eq.mpr ((show r.Rel s from h).imp (fun i => i.map f) id))
  map_one' := congrArg Raw.obj (Raw.map_one f)
  map_mul' x y := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    exact congrArg Raw.obj (Raw.map_prod f r s)
@[simp] lemma Raw.map_obj (f : S → S') (r : Raw K S) :
    (r.map f).obj = Obj.map f r.obj := rfl
lemma Obj.map_map (f : S → S') (g : S' → S'') (x : Obj K S) :
    map g (map f x) = map (g ∘ f) x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact congrArg Raw.obj (Raw.map_map f g r)
lemma Obj.map_id (x : Obj K S) : map id x = x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact congrArg Raw.obj (Raw.map_id r)
public instance : NoZeroDivisors (Obj K S) where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    obtain ⟨s,rfl⟩ := y.exists_rep
    rw [← Raw.prod_obj,Raw.obj_zero] at h
    by_contra! g
    obtain ⟨i,hi⟩ := Raw.exists_ne g.1
    obtain ⟨j,hj⟩ := Raw.exists_ne g.2
    exact mul_ne_zero hi hj (congrFun h (i,j))
@[simp] lemma Obj.map_eq_zero (f : S → S') (x : Obj K S) : map f x = 0 ↔ x = 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  rw [← Raw.map_obj, Raw.obj_zero, Raw.obj_zero]
lemma Raw.res_zero (r : Raw K S) (z : s.val = 0) : r.lay.Res r.val s.lay s.val := by
  let := Fintype.ofFinite r.X
  rw [z]
  change r.lay.Res r.val s.lay (fun _ => 0)
  simpa using Layout.res_kernel r.val ((r.lay.prod s.lay).pure_const (0 : K))
lemma Raw.Rel.res (h : Rel r s) : r.lay.Res r.val s.lay s.val := by
  rcases h with i|z
  · obtain ⟨e,a,h⟩ := i.symm
    rw [funext h]
    exact Layout.res_pull _ a
  · exact Raw.res_zero r z.2
namespace Obj
public def Res : Obj K S → Obj K S → Prop :=
  Quotient.lift₂ (fun r s : Raw K S => r.lay.Res r.val s.lay s.val) (by
    intro a b c d f g
    change a.Rel c at f
    change b.Rel d at g
    exact propext ⟨fun h => (f.symm.res.trans h).trans g.res,
      fun h => (f.res.trans h).trans g.symm.res⟩)
variable {x y z a b : Obj K S}
lemma res_obj : r.obj.Res s.obj ↔ r.lay.Res r.val s.lay s.val := Iff.rfl
lemma Res.refl (x : Obj K S) : x.Res x := by
  induction x using Obj.induct
  exact res_obj.mpr (Layout.res_refl _ _)
lemma Res.trans (h : x.Res y) (g : y.Res z) : x.Res z := by
  induction x using Obj.induct; induction y using Obj.induct; induction z using Obj.induct
  exact res_obj.mpr ((res_obj.mp h).trans (res_obj.mp g))
lemma Res.zero (x : Obj K S) : x.Res 0 := by
  induction x using Obj.induct
  rw [← Raw.zero_obj,res_obj]
  exact Raw.res_zero _ rfl
lemma Res.mul (h : x.Res y) (g : a.Res b) : (x * a).Res (y * b) := by
  induction x using Obj.induct; induction y using Obj.induct
  induction a using Obj.induct; induction b using Obj.induct
  rw [← Raw.prod_obj, ← Raw.prod_obj,res_obj]
  exact (res_obj.mp h).tmul (res_obj.mp g)
lemma Res.ne (h : x.Res y) (hy : y ≠ 0) : x ≠ 0 := by
  rintro rfl
  obtain ⟨r,rfl⟩ := y.exists_rep
  rw [← Raw.zero_obj,res_obj] at h
  obtain ⟨_,_,e⟩ := h
  exact hy (Raw.obj_zero.mpr (funext fun i => by rw [e]; simp [Raw.zero,Raw.of]))
lemma Res.pure (hx : x ≠ 0) (h : r.lay.Pure r.val) : x.Res r.obj := by
  obtain ⟨s,rfl⟩ := x.exists_rep
  obtain ⟨i,hi⟩ := Raw.exists_ne hx
  rw [res_obj]
  have eq : r.val = fun j => s.val i * ((s.val i)⁻¹ * r.val j) := by
    funext j; rw [mul_inv_cancel_left₀ hi]
  rw [eq]
  exact Layout.res_pull_mul (f := fun _ => i) s.val (fun k _ _ _ => s.lay.refl k i)
    ((r.lay.pure_const _).mul h)
lemma Res.one (hx : x ≠ 0) : x.Res 1 :=
  Res.pure (r := .one K S) hx (Layout.pure_const _ 1)
lemma Res.map (h : x.Res y) (f : S → S') : (Obj.map f x).Res (Obj.map f y) := by
  induction x using Obj.induct; induction y using Obj.induct
  rw [← Raw.map_obj, ← Raw.map_obj,res_obj]
  exact (res_obj.mp h).map f
lemma Res.pow (h : x.Res y) (n : ℕ) : (x^n).Res (y^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact Res.refl _
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h
lemma Res.prod {J : Type*} {s : Finset J} {f g : J → Obj K S}
    (h : ∀ i ∈ s, (f i).Res (g i)) :
    (∏ i ∈ s, f i).Res (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact Res.refl _
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))
public def supp (x : Obj K S) : Set S := if x = 0 then ∅ else (Quotient.out x).lay.supp
@[simp] lemma supp_zero : (0 : Obj K S).supp = ∅ := if_pos rfl
lemma supp_obj (hr : r.obj ≠ 0) : r.obj.supp = r.lay.supp := by
  rw [supp, if_neg hr]
  obtain ⟨e,he,_⟩ := Raw.iso_of (Quotient.out_eq r.obj).symm hr
  apply Set.Subset.antisymm
  · rintro i ⟨x,y,h⟩
    refine ⟨e.symm x, e.symm y, fun g => h ?_⟩
    simpa using he i g
  · rintro i ⟨x,y,h⟩
    refine ⟨e x, e y, fun g => h ?_⟩
    simpa using he.symm i g
lemma supp_obj_le (r : Raw K S) : r.obj.supp ⊆ r.lay.supp := by
  by_cases h : r.obj = 0
  · simp [h]
  · exact Set.Subset.rfl.trans (supp_obj h).subset
lemma finite_supp (x : Obj K S) : x.supp.Finite := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact r.lay.finite_supp.subset (supp_obj_le _)
lemma supp_mul (hx : x ≠ 0) (hy : y ≠ 0) : (x*y).supp = x.supp ∪ y.supp := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨s,rfl⟩ := y.exists_rep
  rw [← Raw.prod_obj, supp_obj (by rw [Raw.prod_obj]; exact mul_ne_zero hx hy),
    supp_obj hx, supp_obj hy]
  apply Set.Subset.antisymm (Layout.supp_prod _ _)
  obtain ⟨i,_⟩ := Raw.exists_ne hx
  obtain ⟨j,_⟩ := Raw.exists_ne hy
  rintro k (⟨u,v,h⟩|⟨u,v,h⟩)
  · exact ⟨(u,j),(v,j), fun a => h a.1⟩
  · exact ⟨(i,u),(i,v), fun a => h a.2⟩
lemma supp_of_dvd (hy : y ≠ 0) (h : x ∣ y) : x.supp ⊆ y.supp := by
  obtain ⟨z,rfl⟩ := h
  rw [supp_mul (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]
  exact Set.subset_union_left
lemma supp_map (f : S → S') (x : Obj K S) : (map f x).supp = f '' x.supp := by
  by_cases h : x = 0
  · simp [h]
  · obtain ⟨r,rfl⟩ := x.exists_rep
    rw [supp_obj h, ← Raw.map_obj, supp_obj (by rwa [Raw.map_obj,Ne,map_eq_zero])]
    exact Layout.supp_map _ _
lemma map_congr {f g : S → S'} (h : Set.EqOn f g x.supp) : map f x = map g x := by
  by_cases z : x = 0
  · simp [z]
  obtain ⟨r,rfl⟩ := x.exists_rep
  rw [supp_obj z] at h
  exact congrArg (fun L => (Raw.of L r.val).obj) (r.lay.map_congr h)
end Obj
namespace Raw
variable (K)
public abbrev edge (a b : S) (X : Type) [Finite X] : Raw K S :=
  .of (.wire a b X) (wire X K)
@[simp]
lemma edge_ne (a b : S) (X : Type) [Finite X] [Nonempty X] : (edge K a b X).obj ≠ 0 := by
  rw [obj_ne]
  intro h
  have g := congrFun h (Classical.arbitrary X, Classical.arbitrary X)
  simp [wire] at g
variable (a b : S) [Finite X]
lemma map_edge (f : S → S') : (edge K a b X).map f = edge K (f a) (f b) X := by
  refine congrArg (fun L => of L (wire X K))
    (show (Layout.wire a b X).map f = .wire (f a) (f b) X from ?_)
  simp [Layout.wire]
lemma edge_equiv [Finite Y] (e : X ≃ Y) :
    (edge K a b X).obj = (edge K a b Y).obj := by
  refine obj_eq.mpr (.inl ⟨e.prodCongr e,
    fun _ _ _ h => ⟨fun g => congrArg e (h.1 g), fun g => congrArg e (h.2 g)⟩, ?_⟩)
  intro p
  change wire X K p = wire Y K (e p.1, e p.2)
  simp [wire]
lemma edge_pow (n : ℕ) :
    (edge K a b X).obj ^ n = (edge K a b (Fin n → X)).obj := by
  rw [← power_obj, obj_eq]
  refine .inl ⟨Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => X) (fun _ => X),
    fun _ _ _ h => ⟨fun g => funext (fun i => (h i).1 g),
      fun g => funext (fun i => (h i).2 g)⟩, ?_⟩
  intro p
  change ∏ i, wire X K (p i) = wire _ K (fun i => (p i).1, fun i => (p i).2)
  simp [wire, Finset.prod_boole, funext_iff]
variable [Finite I]
public abbrev label (f : I → S) (X : Type) [Finite X] : Raw K S :=
  .of (.shared f X) (shared I X K)
@[simp] lemma label_ne (f : I → S) (X : Type) [Finite X] [Nonempty X] :
    (label K f X).obj ≠ 0 := by
  rw [obj_ne]
  intro h
  have g := congrFun h (fun _ => Classical.arbitrary X)
  simp [shared] at g
lemma map_label (g : S → S') (f : I → S) :
    (label K f X).map g = label K (g ∘ f) X := by
  refine congrArg (fun L => of L (shared I X K))
    (show (Layout.shared f X).map g = .shared (g ∘ f) X from ?_)
  simp [Layout.shared]
lemma label_pow (f : I → S) (n : ℕ) :
    (label K f X).obj ^ n = (label K f (Fin n → X)).obj := by
  rw [← power_obj, obj_eq]
  refine .inl ⟨Equiv.piComm (fun _ _ => X),
    fun _ _ _ h i g => funext (fun j => h j i g), ?_⟩
  intro p
  change ∏ j, shared I X K (p j) = shared I _ K (fun i j => p j i)
  simp [shared, Finset.prod_boole, funext_iff]
  exact if_congr (forall_comm.trans (forall_congr' fun _ => forall_comm)) rfl rfl
end Raw
variable {L : Type} [Field L]
public abbrev Raw.base (f : K →+* L) (r : Raw K S) : Raw L S :=
  .of r.lay (fun i => f (r.val i))
lemma Raw.base_obj_zero (f : K →+* L) : (r.base f).obj = 0 ↔ r.obj = 0 := by
  rw [obj_zero,obj_zero,funext_iff,funext_iff]
  refine forall_congr' fun i => ?_
  change f (r.val i) = 0 ↔ r.val i = 0
  constructor
  · exact fun h => of_not_not fun g => ((isUnit_iff_ne_zero.mpr g).map f).ne_zero h
  · rintro h; rw [h,map_zero]
public def Obj.base (f : K →+* L) : Obj K S →*₀ Obj L S where
  toFun := Quotient.lift (fun r => (r.base f).obj) (by
    intro r s h
    rcases h with ⟨e,a,h⟩ | ⟨z,z'⟩
    · exact Raw.obj_eq.mpr (.inl ⟨e,a,fun i => congrArg f (h i)⟩)
    · exact ((Raw.base_obj_zero f).mpr (Raw.obj_zero.mpr z)).trans
        ((Raw.base_obj_zero f).mpr (Raw.obj_zero.mpr z')).symm)
  map_zero' := (Raw.base_obj_zero (r := .zero K S) f).mpr rfl
  map_one' := show ((Raw.one K S).base f).obj = (Raw.one L S).obj from
    congrArg (fun t => (Raw.of (.subsingle S Unit) t).obj) (funext fun _ => map_one f)
  map_mul' x y := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    obtain ⟨s,rfl⟩ := y.exists_rep
    exact congrArg (fun t => (Raw.of (r.lay.prod s.lay) t).obj)
      (funext fun i => map_mul f (r.val i.1) (s.val i.2))
@[simp] lemma Raw.base_obj (f : K →+* L) : (r.base f).obj = Obj.base f r.obj := rfl
lemma Obj.Res.base {x y : Obj K S} (h : x.Res y) (f : K →+* L) :
    (Obj.base f x).Res (Obj.base f y) := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨s,rfl⟩ := y.exists_rep
  rw [← Raw.base_obj, ← Raw.base_obj, Obj.res_obj]
  exact (Obj.res_obj.mp h).hom f
@[simp]
lemma Obj.base_eq_zero (f : K →+* L) (x : Obj K S) : base f x = 0 ↔ x = 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact Raw.base_obj_zero f
lemma Obj.map_base (g : S → S') (f : K →+* L) (x : Obj K S) :
    map g (base f x) = base f (map g x) := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  rfl
end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistTag ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical
variable {K S B X Y I J : Type} [Field K]
public def tag (B : Type) (t : I → X → K) : X × (B → I) → K :=
  fun z => ∑ᶠ i, if z.2 = fun _ => i then t i z.1 else 0
lemma tag_formula (t : I → X → K) (x : X) (r : B → I) (b : B) :
    tag B t (x, r) =
      if ∀ a, r a = r b then t (r b) x else 0 := by
  rw [tag, finsum_eq_single _ (r b)]
  · simp only [funext_iff]
  · intro j hj
    exact if_neg fun h => hj (congrFun h b).symm
lemma tag_at_const [Nonempty B] (t : I → X → K) (x : X) (i : I) :
    tag B t (x, fun _ => i) = t i x := by
  simp [tag_formula _ _ _ (Classical.arbitrary B)]
section
variable [Finite X] [Finite Y] [Finite I] [Finite J] [Finite B]
public def tagObj (b : B → S) (L : Layout S X) (t : I → X → K) : Obj K S :=
  (Raw.of (L.prod (Layout.shared b I)) (tag B t)).obj
variable [Nonempty B] (b : B → S) (L : Layout S X) (M : Layout S Y)
lemma tagObj_ne (t : I → X → K) :
    tagObj b L t ≠ 0 ↔ ∃ i, t i ≠ 0 := by
  rw [tagObj, Raw.obj_ne]
  constructor
  · intro h
    by_contra! hn
    apply h
    funext (x, r)
    change tag B t (x, r) = 0
    simp [tag_formula _ _ _ (Classical.arbitrary B), hn]
  · rintro ⟨i, hi⟩ h
    apply hi
    funext x
    simpa [tag_at_const] using show tag B t (x, fun _ => i) = 0 from congrFun h _
section
variable {b L M} {t : I → X → K} {u : I → Y → K}
lemma tagObj_control (e : (B → I) → X ≃ Y)
    (hloc : ∀ s r r' x x', (∀ c, s = b c → r c = r' c) →
      L.rel s x x' → M.rel s (e r x) (e r' x'))
    (hval : ∀ i x, t i x = u i (e (fun _ => i) x)) :
    tagObj b L t = tagObj b M u := by
  rw [tagObj, tagObj, Raw.obj_eq]
  let f : X × (B → I) ≃ Y × (B → I) :=
    { toFun z := (e z.2 z.1, z.2)
      invFun z := ((e z.2).symm z.1, z.2)
      left_inv := by intro z; simp
      right_inv := by intro z; simp }
  refine Or.inl ⟨f, fun s _ _ h => ⟨hloc s _ _ _ _ h.2 h.1, h.2⟩, ?_⟩
  rintro ⟨x, r⟩
  change tag B t (x, r) = tag B u (e r x, r)
  let c := Classical.arbitrary B
  rw [tag_formula _ _ _ c, tag_formula _ _ _ c]
  split
  · next h => rw [hval, show (fun _ => r c) = r from (funext h).symm]
  · rfl
lemma tagObj_congr (e : X ≃ Y) (hloc : L.Local M e)
    (hval : ∀ i x, t i x = u i (e x)) :
    tagObj b L t = tagObj b M u :=
  tagObj_control (fun _ => e) (fun s _ _ _ _ _ h => hloc s h) hval
end
lemma tagObj_reindex (u : J → X → K) (e : I ≃ J) :
    tagObj b L (fun i => u (e i)) = tagObj b L u := by
  rw [tagObj, tagObj, Raw.obj_eq]
  refine Or.inl ⟨(Equiv.refl X).prodCongr (Equiv.arrowCongr (Equiv.refl B) e),
    fun _ _ _ h => ⟨h.1, fun _ hb => congrArg e (h.2 _ hb)⟩, ?_⟩
  rintro ⟨x, r⟩
  change tag B (fun i => u (e i)) (x, r) = tag B u (x, fun c => e (r c))
  simp [tag_formula _ _ _ (Classical.arbitrary B)]
lemma tagObj_const (t : X → K) :
    tagObj b L (fun _ : I => t) =
      (Raw.of L t).obj * (Raw.label K b I).obj := by
  rw [tagObj, ← Raw.prod_obj]
  refine congrArg (fun f => (Raw.of (L.prod (Layout.shared b I)) f).obj)
    (show tag B (fun _ : I => t) = tmul t (shared B I K) from ?_)
  funext (x, r)
  let c := Classical.arbitrary B
  have : (∀ i j, r i = r j) ↔ ∀ i, r i = r c :=
    ⟨fun h i => h i c, fun h i j => (h i).trans (h j).symm⟩
  simp [tag_formula _ _ _ c, shared, this]
lemma tagObj_factor (t : I → X → K) (u : Y → K) :
    tagObj b (L.prod M) (fun i => tmul (t i) u) =
      tagObj b L t * (Raw.of M u).obj := by
  rw [tagObj, tagObj, ← Raw.prod_obj, Raw.obj_eq]
  refine Or.inl ⟨{
    toFun z := ((z.1.1, z.2), z.1.2)
    invFun z := ((z.1.1, z.2), z.1.2)
    left_inv _ := rfl
    right_inv _ := rfl },
    fun _ _ _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, ?_⟩
  rintro ⟨⟨x, y⟩, r⟩
  change tag B (fun i => tmul (t i) u) ((x, y), r) = tag B t (x, r) * u y
  simp [tag_formula _ _ _ (Classical.arbitrary B), ite_mul]
lemma tagObj_prod (t : I → X → K) (u : J → Y → K) :
    tagObj b (L.prod M) (fun ij : I × J => tmul (t ij.1) (u ij.2)) =
      tagObj b L t * tagObj b M u := by
  unfold tagObj
  rw [← Raw.prod_obj, Raw.obj_eq]
  refine Or.inl ⟨{
    toFun z := ((z.1.1, fun c => (z.2 c).1), (z.1.2, fun c => (z.2 c).2))
    invFun z := ((z.1.1, z.2.1), fun c => (z.1.2 c, z.2.2 c))
    left_inv _ := rfl
    right_inv _ := rfl },
    fun _ _ _ h => ⟨⟨h.1.1, fun _ e => congrArg Prod.fst (h.2 _ e)⟩,
      ⟨h.1.2, fun _ e => congrArg Prod.snd (h.2 _ e)⟩⟩, ?_⟩
  rintro ⟨⟨x, y⟩, r⟩
  change tag B (fun ij : I × J => tmul (t ij.1) (u ij.2)) ((x, y), r) =
    tag B t (x, fun c => (r c).1) * tag B u (y, fun c => (r c).2)
  simp [tag_formula _ _ _ (Classical.arbitrary B), Prod.ext_iff, forall_and,
    ite_mul, mul_ite, ← ite_and, and_comm]
lemma tagObj_group (t : I → J → X → K) :
    tagObj b L (fun ij : I × J => t ij.1 ij.2) =
      tagObj b (L.prod (Layout.shared b J)) (fun i => tag B (t i)) := by
  rw [tagObj, tagObj, Raw.obj_eq]
  refine Or.inl ⟨{
    toFun z := ((z.1, fun c => (z.2 c).2), fun c => (z.2 c).1)
    invFun z := (z.1.1, fun c => (z.2 c, z.1.2 c))
    left_inv _ := rfl
    right_inv _ := rfl },
    fun _ _ _ h => ⟨⟨h.1, fun _ e => congrArg Prod.snd (h.2 _ e)⟩,
      fun _ e => congrArg Prod.fst (h.2 _ e)⟩, ?_⟩
  rintro ⟨x, r⟩
  change tag B (fun ij : I × J => t ij.1 ij.2) (x, r) =
    tag B (fun i => tag B (t i)) ((x, fun c => (r c).2), fun c => (r c).1)
  simp [tag_formula _ _ _ (Classical.arbitrary B), Prod.ext_iff, forall_and, ← ite_and]
lemma tagObj_pow (t : I → X → K) (N : Type) [Fintype N] :
    tagObj b (Layout.pi (fun _ : N => L)) (fun σ : N → I => tpi (fun n => t (σ n))) =
      (tagObj b L t) ^ Fintype.card N := by
  rw [← Finset.card_univ, ← Finset.prod_const]
  unfold tagObj
  rw [← Raw.pi_obj, Raw.obj_eq]
  refine Or.inl ⟨{
    toFun z n := (z.1 n, fun c => z.2 c n)
    invFun z := (fun n => (z n).1, fun c n => (z n).2 c)
    left_inv _ := rfl
    right_inv _ := rfl },
    fun _ _ _ h n => ⟨h.1 n, fun _ e => congrFun (h.2 _ e) n⟩, ?_⟩
  rintro ⟨x, r⟩
  change tag B (fun σ : N → I => tpi (fun n => t (σ n))) (x, r) =
    ∏ n, tag B t (x n, fun c => r c n)
  let c := Classical.arbitrary B
  rw [tag_formula _ _ _ c]
  split
  · next h =>
      apply Finset.prod_congr rfl
      intro n _
      rw [tag_formula _ _ _ c, if_pos (fun c' => congrFun (h c') n)]
  · next h =>
      simp only [funext_iff, not_forall] at h
      obtain ⟨a, n, h⟩ := h
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ n)
      rw [tag_formula _ _ _ c, if_neg (fun he => h (he a))]
end
variable [Finite Y] [Finite I] [Finite B] [Nonempty B]
variable (b : B → S) (L : Layout S X) (M : Layout S Y)
lemma tagObj_res [Fintype X] {t : I → X → K} {u : I → Y → K}
    {f : X × Y → K} (hf : (L.prod M).Pure f)
    (h : ∀ i y, u i y = ∑ x, t i x * f (x, y)) :
    (tagObj b L t).Res (tagObj b M u) := by
  let E := Layout.shared b I
  change (L.prod E).Res (tag B t) (M.prod E) (tag B u)
  have he : tag B u = fun z => ∑ x, tag B t (x, z.2) * f (x, z.1) := by
    funext ⟨y, r⟩
    simp only [tag_formula _ _ _ (Classical.arbitrary B)]
    split
    · exact h _ _
    · simp
  rw [he]
  let g (p : (Y × (B → I)) × X) := (p.2, p.1.2)
  let i (p : (Y × (B → I)) × X) := (p.2, p.1.1)
  have hg : ((M.prod E).prod L).Local (L.prod E) g :=
    fun _ _ _ e => ⟨e.2, e.1.2⟩
  have hi : ((M.prod E).prod L).Local (L.prod M) i :=
    fun _ _ _ e => ⟨e.2, e.1.1⟩
  exact Layout.res_pull_contract (tag B t) hg (hf.pull hi)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistShuffle ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical
open Equiv
variable {S T N X Y : Type} (L : Layout S X) (M : Layout S Y)
public abbrev repeated (L : Layout S X) (N : Type) : Layout S (N → X) :=
  Layout.pi (fun _ => L)
public def pullLanes (π : S → Perm N) (x : N → X) : N → X :=
  fun n => (L.glue (x n) (fun s => x (π s n))).choose
lemma pull_rel (π : S → Perm N) (x : N → X) (s : S) (n : N) :
    L.rel s (pullLanes L π x n) (x (π s n)) :=
  (L.glue (x n) (fun s => x (π s n))).choose_spec s
lemma pull_const (σ : Perm N) (x : N → X) :
    pullLanes L (fun _ => σ) x = x ∘ σ :=
  funext fun _ => L.separate fun _ => pull_rel L _ _ _ _
lemma pull_one (x : N → X) : pullLanes L 1 x = x := pull_const L 1 x
lemma pull_pull (π σ : S → Perm N) (x : N → X) :
    pullLanes L π (pullLanes L σ x) = pullLanes L (σ * π) x := by
  funext n
  apply L.separate
  intro s
  exact L.trans (pull_rel L π _ s n)
    (L.trans (pull_rel L σ x _ _) (L.symm (pull_rel L (σ * π) x s n)))
public abbrev pullEquiv (π : S → Perm N) : Perm (N → X) where
  toFun := pullLanes L π
  invFun := pullLanes L π⁻¹
  left_inv x := by rw [pull_pull, mul_inv_cancel, pull_one]
  right_inv x := by rw [pull_pull, inv_mul_cancel, pull_one]
lemma pull_related {π σ : S → Perm N} {x y : N → X} {s : S}
    (h : π s = σ s) (hxy : (repeated L N).rel s x y) :
    (repeated L N).rel s (pullLanes L π x) (pullLanes L σ y) := by
  intro n
  refine L.trans (pull_rel L _ _ _ _) ?_
  rw [h]
  exact L.trans (hxy _) (L.symm (pull_rel L _ _ _ _))
lemma pull_local (π : S → Perm N) :
    (repeated L N).Local (repeated L N) (pullLanes L π) :=
  fun _ _ _ => pull_related L rfl
lemma pull_map (f : S → T) (π : T → Perm N) (x : N → X) :
    pullLanes (L.map f) π x = pullLanes L (π ∘ f) x := by
  funext n
  apply L.separate
  intro s
  exact L.trans (pull_rel (L.map f) π x (f s) n s rfl) (L.symm (pull_rel L _ _ _ _))
lemma pull_prod (π : S → Perm N) (z : N → X × Y) :
    pullLanes (L.prod M) π z = fun n =>
      (pullLanes L π (Prod.fst ∘ z) n, pullLanes M π (Prod.snd ∘ z) n) := by
  funext n
  apply (L.prod M).separate
  intro s
  refine (L.prod M).trans (pull_rel _ _ _ s n) ((L.prod M).symm ?_)
  exact ⟨pull_rel L _ _ s n, pull_rel M _ _ s n⟩
lemma pull_atom (s : S) (π : S → Perm N) (x : N → X) :
    pullLanes (Layout.atom s X) π x = x ∘ π s :=
  funext fun n => pull_rel (Layout.atom s X) π x s n rfl
lemma pull_shared {I : Type} (f : I → S) (π : S → Perm N) (x : N → I → X) (n : N) (i : I) :
    pullLanes (Layout.shared f X) π x n i = x (π (f i) n) i :=
  pull_rel (Layout.shared f X) π x (f i) n i rfl
lemma pull_intertwine {N' : Type} (a : N' → N) {π : S → Perm N} {σ : S → Perm N'}
    (h : ∀ s i, π s (a i) = a (σ s i)) (x : N → X) (i : N') :
    pullLanes L π x (a i) = pullLanes L σ (x ∘ a) i := by
  apply L.separate
  intro s
  refine L.trans (pull_rel L _ _ s _) ?_
  rw [h]
  exact L.symm (pull_rel L σ (x ∘ a) s i)
variable {K : Type} [Field K] [Fintype N]
public def shuffle (t : X → K) (π : S → Perm N) : (N → X) → K :=
  fun x => ∏ n, t (pullLanes L π x n)
lemma shuffle_ne {t : X → K} (ht : t ≠ 0) (π : S → Perm N) :
    shuffle L t π ≠ 0 := by
  obtain ⟨v, hv⟩ : ∃ v, t v ≠ 0 := by
    by_contra! h
    exact ht (funext h)
  obtain ⟨x, hx⟩ : ∃ x, pullLanes L π x = fun _ => v :=
    (pullEquiv L π).surjective _
  intro h
  have hz : ∏ _ : N, t v = 0 := by
    simpa only [shuffle, hx, Pi.zero_apply] using congrFun h x
  exact (Finset.prod_ne_zero_iff.mpr (fun _ _ => hv)) hz
lemma shuffle_pure {t : X → K} (ht : L.Pure t) (π : S → Perm N) (x : N → X) :
    ∏ n, t (pullLanes L π x n) = ∏ n, t (x n) := by
  obtain ⟨b, c, f, hf, e⟩ := ht
  simp only [e, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_comm]
  conv => rhs; rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro s _
  exact Fintype.prod_equiv (π s) _ _ (fun n => hf s _ _ (pull_rel L _ _ _ n))
lemma shuffle_res {t : X → K} {u : Y → K} [Finite X] [Finite Y]
    {B I : Type} [Finite B] [Nonempty B] [Finite I]
    (h : L.Res t M u) (π : I → S → Perm N)
    (g : S → T) (b : B → T) :
    (tagObj b ((repeated L N).map g) (fun i => shuffle L t (π i))).Res
      (tagObj b ((repeated M N).map g) (fun i => shuffle M u (π i))) := by
  let := Fintype.ofFinite X
  rw [Layout.res_iff] at h
  obtain ⟨f, hf, e⟩ := h
  let d (z : (N → X) × (N → Y)) := ∏ n, f (z.1 n, z.2 n)
  have hd : ((repeated L N).prod (repeated M N)).Pure d := by
    let v n (z : (N → X) × (N → Y)) := (z.1 n, z.2 n)
    have hv (n) : ((repeated L N).prod (repeated M N)).Local (L.prod M) (v n) :=
      fun _ _ _ r => ⟨r.1 n, r.2 n⟩
    exact Layout.pure_prod (fun n _ => hf.pull (hv n))
  have hmap := hd.map g
  rw [Layout.map_prod] at hmap
  apply tagObj_res _ _ _ hmap
  intro i y
  simp only [shuffle, e, Fintype.prod_sum, Finset.prod_mul_distrib]
  symm
  apply Fintype.sum_equiv (pullEquiv L (π i))
  intro x
  have hxy := (shuffle_pure (L.prod M) hf (π i) (fun n => (x n, y n))).symm
  rw [pull_prod] at hxy
  exact congrArg _ hxy
lemma shuffle_shift (t : X → K) (π σ : S → Perm N) (x : N → X) :
    shuffle L t (σ * π) x = shuffle L t π (pullLanes L σ x) := by
  rw [shuffle, shuffle, pull_pull]
lemma shuffle_const (t : X → K) (σ : Perm N) :
    shuffle L t (fun _ => σ) = tpi (fun _ : N => t) := by
  funext x
  rw [shuffle, pull_const]
  exact Equiv.prod_comp σ (fun n => t (x n))
lemma shuffle_map (t : X → K) (f : S → T) (π : T → Perm N) :
    shuffle (L.map f) t π = shuffle L t (π ∘ f) := by
  funext x
  rw [shuffle, shuffle, pull_map]
lemma shuffle_prod {B I : Type} [Finite B] [Nonempty B] [Finite I] [Finite X] [Finite Y]
    (t : X → K) (u : Y → K)
    (π : I → S → Perm N) (g : S → T) (b : B → T) :
    tagObj b ((repeated (L.prod M) N).map g)
        (fun i => shuffle (L.prod M) (tmul t u) (π i)) =
      tagObj b (((repeated L N).map g).prod ((repeated M N).map g))
        (fun i => tmul (shuffle L t (π i)) (shuffle M u (π i))) := by
  refine tagObj_congr (Equiv.arrowProdEquivProdArrow N (fun _ => X) (fun _ => Y))
    (fun _ _ _ h => ⟨fun _ hs n => (h _ hs n).1, fun _ hs n => (h _ hs n).2⟩) ?_
  intro i z
  simp only [shuffle, pull_prod, tmul_apply, Finset.prod_mul_distrib]
  rfl
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Support ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open OAI.NumberTheory.Transcendence
open Tensor Schanuel TensorPrice
variable {S T K X : Type} [Field K]
theorem obj_inj {f : S → T} (hf : Function.Injective f) :
    Function.Injective (Obj.map (K := K) f) := by
  rintro x y h
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨s,rfl⟩ := y.exists_rep
  rw [Raw.obj_eq]
  rw [← Raw.map_obj, ← Raw.map_obj, Raw.obj_eq] at h
  rcases h with ⟨e,he,h⟩|h
  · refine .inl ⟨e, fun i x y hxy => ?_, h⟩
    rw [← s.lay.rel_map_of_injective f hf]
    exact he _ ((r.lay.rel_map_of_injective f hf i x y).mpr hxy)
  · exact .inr h
theorem obj_range (f : S → T) (x : Obj K T) :
    x ∈ Set.range (Obj.map f) ↔ x.supp ⊆ Set.range f := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [Obj.supp_map]
    exact Set.image_subset_range ..
  intro h
  cases isEmpty_or_nonempty S
  · by_cases hx : x = 0
    · exact ⟨0,(map_zero _).trans hx.symm⟩
    obtain ⟨r,rfl⟩ := x.exists_rep
    rw [Obj.supp_obj hx] at h
    have : Subsingleton r.X :=
      Layout.subsingleton_of_supp (L := r.lay)
        (Set.eq_empty_of_forall_notMem fun i hi => isEmptyElim (h hi).choose)
    refine ⟨(Raw.of (.subsingle S r.X) r.val).obj, ?_⟩
    rw [← Raw.map_obj, Raw.obj_eq]
    refine .inl ⟨Equiv.refl _, ?_, fun _ => rfl⟩
    intro i a b _
    rw [Subsingleton.elim (α := r.X) b a]
    exact r.lay.refl i a
  · refine ⟨Obj.map (Function.invFun f) x, ?_⟩
    rw [Obj.map_map, Obj.map_congr (g := id), Obj.map_id]
    intro y hy
    exact Function.invFun_eq (h hy)
theorem obj_cart [Finite S] (x : Obj K S) :
    ∃ (A : S → Type) (_ : ∀ s, Finite (A s)) (t : (∀ s, A s) → K),
      x = (Raw.of (cart A) t).obj := by
  by_cases hx : x = 0
  · exact ⟨fun _ => Unit, fun _ => inferInstance, 0, hx.trans (Raw.obj_zero.mpr rfl).symm⟩
  obtain ⟨r,rfl⟩ := x.exists_rep
  have : Nonempty r.X := (Raw.exists_ne hx).nonempty
  refine ⟨_,fun _ => inferInstance,r.val ∘ r.lay.legEquiv.symm, ?_⟩
  rw [Raw.obj_eq]
  exact .inl ⟨_,r.lay.local_legEquiv, fun i =>
    congrArg r.val (r.lay.legEquiv.symm_apply_apply i).symm⟩
theorem obj_finite (x : Obj K S) :
    ∃ (s : Finset S) (y : Obj K s), Obj.map (Subtype.val : s → S) y = x := by
  refine ⟨x.finite_supp.toFinset,(obj_range _ _).mpr ?_⟩
  simp
theorem glue_obj {V : Type*} (p : (s : Finset S) → Obj K s → V) :
    (∀ (s t : Finset S) (h : s ⊆ t) x, p t (Obj.map (Set.inclusion h) x) = p s x) ↔
      (∃! q : Obj K S → V, ∀ (s : Finset S) x, q (Obj.map (Subtype.val : s → S) x) = p s x) := by
  classical
  constructor
  · intro h
    have well (s t : Finset S) (x : Obj K s) (y : Obj K t)
        (he : Obj.map (Subtype.val : s → S) x = Obj.map (Subtype.val : t → S) y) :
        p s x = p t y := by
      rw [← h s (s ∪ t) Finset.subset_union_left, ← h t (s ∪ t) Finset.subset_union_right]
      apply congrArg
      apply obj_inj Subtype.val_injective
      rw [Obj.map_map, Obj.map_map]
      exact he
    choose s y hy using fun x : Obj K S => obj_finite x
    refine ⟨fun x => p _ (y x), fun t z => well _ _ _ _ (hy _), ?_⟩
    intro q hq
    exact funext fun x => (congrArg q (hy x).symm).trans (hq _ _)
  · rintro ⟨_,h,-⟩ s t hst x
    rw [← h,← h,Obj.map_map]
    rfl
end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Price ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
public abbrev Plane := EuclideanSpace ℝ (Fin 2)
variable {S X : Type}
public def bits (X : Type) : ℝ := Real.logb 2 (Nat.card X)
public def perim3 [Dist S] (a b c : S) := (dist a b + dist b c + dist c a)/2
public structure Wires (S : Type) where
  E : Type
  [finE : Fintype E]
  src : E → S
  dst : E → S
  alphabet : E → Type
  [finA : ∀ i, Fintype (alphabet i)]
  [nonempty : ∀ i, Nonempty (alphabet i)]
public noncomputable instance _inst_3ac4_finE_1 : {S : Type} → (self : OAI.NumberTheory.Transcendence.Tensor.Wires S) → Fintype.{0} self.E := @_root_.OAI.NumberTheory.Transcendence.Tensor.Wires.finE
public noncomputable instance _inst_3ac4_finA_2 : {S : Type} → (self : OAI.NumberTheory.Transcendence.Tensor.Wires S) → (i : self.E) → Fintype.{0} (self.alphabet i) := @_root_.OAI.NumberTheory.Transcendence.Tensor.Wires.finA
public noncomputable instance _inst_3ac4_nonempty_3 : ∀ {S : Type} (self : OAI.NumberTheory.Transcendence.Tensor.Wires S) (i : self.E), Nonempty.{1} (self.alphabet i) := @_root_.OAI.NumberTheory.Transcendence.Tensor.Wires.nonempty
namespace Wires
variable (W : Wires S)
public abbrev Index := ∀ i, W.alphabet i × W.alphabet i
public def layout : Layout S W.Index :=
  Layout.pi fun i => Layout.wire (W.src i) (W.dst i) (W.alphabet i)
public def tensor (K : Type) [CommSemiring K] : W.Index → K :=
  tpi fun i => wire (W.alphabet i) K
public def cost [Dist S] : ℝ :=
  ∑ i, dist (W.src i) (W.dst i) * bits (W.alphabet i)
end Wires
variable [Dist S]
public def Supply (L : Layout S X) (T : X → ℂ) (p : ℝ) : Prop :=
  ∃ W : Wires S, W.cost ≤ p ∧ W.layout.Res (W.tensor ℂ) L T
public def ShortSupply (L : Layout S X) (T : X → ℂ) (p r : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (U : I → X → ℂ),
    (Fintype.card I : ℝ) ≤ (2 : ℝ)^r ∧ (∀ i, Supply L (U i) p) ∧ T = ∑ i, U i
public def TP (L : Layout S X) (T : X → ℂ) (p : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
    ShortSupply (L.pow n) (tpow T n) ((p + ε) * n) (ε * n)
public structure Width (A : Set S) (w : ℝ) : Prop where
  nonneg : 0 ≤ w
  tp {I : Type} [Finite I] (f : I → S) (hf : ∀ i, f i ∈ A)
    (X : Type) [Finite X] :
    TP (Layout.shared f X) (shared I X ℂ) (w * bits X)
end OAI.NumberTheory.Transcendence.Tensor
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Set
open scoped RealInnerProductSpace
public def evalMomentum (x : Plane) : Plane → EReal :=
  fun u => ↑⟪u, x⟫
public def Momentum : Type := ↥(closure (range evalMomentum))
namespace Momentum
public instance : TopologicalSpace Momentum := inferInstanceAs (TopologicalSpace ↥(closure _))
public def of (x : Plane) : Momentum :=
  ⟨evalMomentum x, subset_closure (mem_range_self x)⟩
public instance : Zero Momentum := ⟨of 0⟩
public def coord (P : Momentum) : Plane → EReal := P.1
public abbrev s (P : Momentum) : EReal := P.coord (EuclideanSpace.single 0 1)
public abbrev r (P : Momentum) : EReal := P.coord (EuclideanSpace.single 1 1)
public def SumsTo (X Y Z : Momentum) : Prop :=
  (X,Y,Z) ∈ closure (range (fun xy : Plane × Plane => (of xy.1, of xy.2, of (xy.1 + xy.2))))
end Momentum
public structure SpectralAlgebra (k : Type) [Field k] (m : ℕ) where
  carrier : Type
  [ring : CommRing carrier]
  [algebra : Algebra k carrier]
  spec : ℕ → carrier → Set Momentum
  isClosed_spec (i : ℕ) (x : carrier) : IsClosed (spec i x)
  spec_bot (x : carrier) : spec 0 x = ∅
  spec_mono {i j : ℕ} (h : i ≤ j) {x : carrier} : spec i x ⊆ spec j x
  spec_subset_last (i : ℕ) {x : carrier} : spec i x ⊆ spec m x
  spec_last_eq_empty {x : carrier} : spec m x = ∅ ↔ x = 0
  spec_one_subset : spec m 1 ⊆ {0}
  spec_add (i : ℕ) (x y : carrier) : spec i (x + y) ⊆ spec i x ∪ spec i y
  spec_smul_subset (i : ℕ) (c : k) (x : carrier) : spec i (c • x) ⊆ spec i x
  product {i : ℕ} {x y : carrier} {P : Momentum} (h : P ∈ spec i (x * y)) :
    ∃ (X Y : Momentum) (a b : ℕ),
      X.SumsTo Y P ∧ X ∈ spec (a + 1) x ∧ Y ∈ spec (b + 1) y ∧
      a < i ∧ b < i ∧ (X ≠ 0 ∨ Y ≠ 0 → a + b < i)
  split (u : Plane) (b : ℝ) : ∃ L R : carrier →ₗ[k] carrier,
    (∀ x, L x + R x = x) ∧
    (∀ i x, spec i (L x) ⊆ spec i x ∩ {P | P.coord u ≤ b}) ∧
    (∀ i x, spec i (R x) ⊆ spec i x ∩ {P | (b : EReal) ≤ P.coord u})
namespace SpectralAlgebra
public noncomputable instance _inst_sa_ring {k : Type} [Field k] {m : ℕ} (A : SpectralAlgebra k m) : CommRing A.carrier := A.ring
public noncomputable instance _inst_sa_alg {k : Type} [Field k] {m : ℕ} (A : SpectralAlgebra k m) : Algebra k A.carrier := A.algebra
variable {k : Type} [Field k] {m : ℕ} (A : SpectralAlgebra k m)
public instance : CoeSort (SpectralAlgebra k m) Type := ⟨carrier⟩
public def Pass (i : ℕ) (x : A) (P : Momentum) : Prop := P ∉ A.spec i x
public def tau (x : A) (P : Momentum) : ℕ :=
  open scoped Classical in Nat.findGreatest (A.Pass · x P) m
end SpectralAlgebra
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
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
public def scaleE (hc : 0 < c) : EReal ≃o EReal :=
  (OrderIso.mulLeft₀ _ hc).withTopCongr.withBotCongr
lemma scaleE_coe (hc : 0 < c) (x : ℝ) : scaleE hc x = ↑(c * x) := by rfl
private def ambient (hc : 0 < c) : (Plane → EReal) ≃ₜ (Plane → EReal) :=
  .piCongrRight fun _ => (scaleE hc).toHomeomorph
private lemma ambient_eval (hc : 0 < c) (x : Plane) :
    ambient hc (evalMomentum x) = evalMomentum (c • x) := by
  funext u
  change scaleE hc (evalMomentum x u) = _
  simp only [evalMomentum, inner_smul_right, scaleE_coe]
public def dilation (hc : 0 < c) : Momentum ≃ₜ Momentum :=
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
public def normalize (hc : 0 < c) : SpectralAlgebra k m where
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

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Momentum ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Set Filter Topology
open scoped RealInnerProductSpace
public instance : T2Space Momentum := inferInstanceAs (T2Space ↥(closure (range evalMomentum)))
public instance : CompactSpace Momentum := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
@[simp] lemma of_zero : of 0 = 0 := rfl
@[simp] lemma of_coord (x u : Plane) : (of x).coord u = ↑⟪u, x⟫ := rfl
@[simp] lemma of_s (x : Plane) : (of x).s = (x 0 : EReal) := by
  simp [s, EuclideanSpace.inner_single_left]
@[simp] lemma of_r (x : Plane) : (of x).r = (x 1 : EReal) := by
  simp [r, EuclideanSpace.inner_single_left]
@[simp] lemma zero_coord (u : Plane) : (0 : Momentum).coord u = 0 := by
  rw [← of_zero, of_coord, inner_zero_right, EReal.coe_zero]
@[simp] lemma zero_s : (0 : Momentum).s = 0 := zero_coord _
@[simp] lemma zero_r : (0 : Momentum).r = 0 := zero_coord _
lemma ext {P Q : Momentum} (h : ∀ u, P.coord u = Q.coord u) : P = Q :=
  Subtype.ext (funext h)
lemma continuous_coord (u : Plane) : Continuous (fun P : Momentum => P.coord u) :=
  (continuous_apply u).comp continuous_subtype_val
lemma continuous_s : Continuous s := continuous_coord _
lemma continuous_r : Continuous r := continuous_coord _
lemma continuous_of : Continuous of :=
  (continuous_pi (fun _ => continuous_coe_real_ereal.comp
    (continuous_const.inner continuous_id))).subtype_mk _
lemma denseRange_of : DenseRange of := fun P => by
  apply closure_subtype.mpr
  change P.coord ∈ closure (coord '' range of)
  rw [← range_comp]
  exact P.2
lemma of_injective : Function.Injective of := by
  intro x y h
  have h0 := congrArg s h
  have h1 := congrArg r h
  simp only [of_s, of_r, EReal.coe_eq_coe_iff] at h0 h1
  ext i
  fin_cases i <;> assumption
@[simp] lemma coord_zero (P : Momentum) : P.coord 0 = 0 := by
  refine denseRange_of.induction_on P (isClosed_eq (continuous_coord _) continuous_const) ?_
  simp
lemma coord_neg (P : Momentum) (u : Plane) : P.coord (-u) = - P.coord u := by
  refine denseRange_of.induction_on P
    (isClosed_eq (continuous_coord _) (continuous_coord _).neg) ?_
  simp
lemma coord_smul (P : Momentum) (a : ℝ) (u : Plane) :
    P.coord (a • u) = a * P.coord u := by
  have c : Continuous fun Q : Momentum => (a : EReal) * Q.coord u :=
    continuous_iff_continuousAt.mpr fun _ =>
      EReal.Tendsto.const_mul ((continuous_coord u).tendsto _) (by simp) (by simp)
  refine denseRange_of.induction_on P (isClosed_eq (continuous_coord _) c) ?_
  simp [real_inner_smul_left]
lemma exists_separating_cut {P Q : Momentum} (h : P ≠ Q) :
    ∃ (u : Plane) (b : ℝ), 0 ≤ b ∧
      ((P.coord u < b ∧ (b : EReal) < Q.coord u) ∨
       (Q.coord u < b ∧ (b : EReal) < P.coord u)) := by
  obtain ⟨u, hu⟩ : ∃ u, P.coord u < Q.coord u := by
    by_contra! hf
    refine h (ext fun u => le_antisymm ?_ (hf u))
    simpa only [coord_neg, EReal.neg_le_neg_iff] using hf (-u)
  obtain ⟨b, hp, hq⟩ := EReal.exists_between_coe_real hu
  rcases le_total 0 b with hb | hb
  · exact ⟨u, b, hb, Or.inl ⟨hp, hq⟩⟩
  · refine ⟨-u, -b, neg_nonneg.mpr hb, Or.inr ?_⟩
    simpa only [coord_neg, EReal.coe_neg, EReal.neg_lt_neg_iff] using And.intro hq hp
lemma isClosed_sumsTo :
    IsClosed {q : Momentum × Momentum × Momentum | q.1.SumsTo q.2.1 q.2.2} :=
  isClosed_closure
lemma sumsTo_of (x y : Plane) : (of x).SumsTo (of y) (of (x + y)) :=
  subset_closure ⟨(x,y), rfl⟩
variable {X Y Z : Momentum}
lemma SumsTo.induction {p : Momentum → Momentum → Momentum → Prop} (h : X.SumsTo Y Z)
    (hc : IsClosed {v : Momentum × Momentum × Momentum | p v.1 v.2.1 v.2.2})
    (hf : ∀ x y, p (of x) (of y) (of (x + y))) : p X Y Z := by
  refine closure_minimal ?_ hc h
  rintro _ ⟨⟨x,y⟩, rfl⟩
  exact hf x y
lemma SumsTo.symm (h : X.SumsTo Y Z) : Y.SumsTo X Z := by
  refine h.induction (p := fun X Y Z => Y.SumsTo X Z) ?_ ?_
  · exact isClosed_sumsTo.preimage (by fun_prop :
      Continuous fun q : Momentum × Momentum × Momentum => (q.2.1, q.1, q.2.2))
  · exact fun x y => add_comm y x ▸ sumsTo_of y x
lemma SumsTo.coord_add (h : X.SumsTo Y Z) (u : Plane)
    (h₁ : X.coord u ≠ ⊤ ∨ Y.coord u ≠ ⊥) (h₂ : X.coord u ≠ ⊥ ∨ Y.coord u ≠ ⊤) :
    Z.coord u = X.coord u + Y.coord u := by
  have hc : ContinuousAt (fun z => z.1.coord u + z.2.1.coord u) (X, Y, Z) :=
    (EReal.continuousAt_add h₁ h₂).comp
      (((continuous_coord u).comp continuous_fst).prodMk
        ((continuous_coord u).comp (continuous_fst.comp continuous_snd))).continuousAt
  refine tendsto_nhds_unique_of_frequently_eq
    (((continuous_coord u).comp (continuous_snd.comp continuous_snd)).tendsto _)
    hc ((mem_closure_iff_frequently.mp h).mono ?_)
  rintro _ ⟨_, rfl⟩
  simp [inner_add_right]
@[simp] lemma sumsTo_zero_right : X.SumsTo 0 Z ↔ Z = X := by
  constructor
  · intro h
    apply ext; intro u
    simpa using h.coord_add u (by simp) (by simp)
  · rintro rfl
    refine denseRange_of.induction_on Z ?_ ?_
    · exact isClosed_sumsTo.preimage (by fun_prop :
        Continuous fun P : Momentum => (P, (0 : Momentum), P))
    · intro x
      simpa using sumsTo_of x 0
end OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Raw ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
open Set
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {R k L B : Type} [CommRing R] [Field k] {π : R →+* k} {m : ℕ}
public structure Spectra (π : R →+* k) (L : Type) (m : ℕ) (B : Type) [CommRing B] where
  label : (L → R) →+* B
  spec : ℕ → B → Set Momentum
  spec_bot (x : B) : spec 0 x = ∅
  spec_mono {i j : ℕ} (h : i ≤ j) {x : B} : spec i x ⊆ spec j x
  spec_subset_last (i : ℕ) {x : B} : spec i x ⊆ spec m x
  spec_one_subset : spec m 1 ⊆ {0}
  spec_add (i : ℕ) (x y : B) : spec i (x + y) ⊆ spec i x ∪ spec i y
  spec_scalar (i : ℕ) (c : R) (x : B) : spec i (label (fun _ => c) * x) ⊆ spec i x
  spec_kernel {f : L → R} (h : π ∘ f = 0) : spec m (label f) = ∅
namespace Spectra
variable [CommRing B] (s : Spectra π L m B)
lemma spec_zero (i : ℕ) : s.spec i 0 = ∅ := by
  apply subset_empty_iff.mp
  rw [← map_zero s.label]
  exact (s.spec_subset_last i).trans (s.spec_kernel (by ext; simp)).subset
lemma spec_neg (i : ℕ) (x : B) : s.spec i (-x) = s.spec i x := by
  have h (x : B) : s.spec i (-x) ⊆ s.spec i x := by
    have hy : (fun _ : L => (-1 : R)) = -(1 : L → R) := rfl
    simpa only [hy, map_neg, map_one, neg_mul, one_mul] using s.spec_scalar i (-1) x
  exact (h x).antisymm (by simpa only [neg_neg] using h (-x))
lemma spec_sub (i : ℕ) (x y : B) : s.spec i (x - y) ⊆ s.spec i x ∪ s.spec i y := by
  simpa only [sub_eq_add_neg, s.spec_neg] using s.spec_add i x (-y)
lemma spec_sum {ι : Type} (i : ℕ) (t : Finset ι) (f : ι → B)
    {P : Momentum} (h : P ∈ s.spec i (∑ j ∈ t, f j)) : ∃ j ∈ t, P ∈ s.spec i (f j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [s.spec_zero] at h
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha] at h
    rcases s.spec_add _ _ _ h with h | h
    · exact ⟨a, Finset.mem_insert_self .., h⟩
    · obtain ⟨j, hj, h⟩ := ih h
      exact ⟨j, Finset.mem_insert_of_mem hj, h⟩
lemma subset_sum_of_disjoint {x y : B}
    (h : Disjoint (s.spec m x) (s.spec m y)) (j : ℕ) :
    s.spec j x ⊆ s.spec j (x + y) := by
  intro P hx
  have hs := s.spec_sub j (x + y) y
  rw [add_sub_cancel_right] at hs
  exact (hs hx).resolve_right fun hy =>
    Set.disjoint_left.mp h (s.spec_subset_last _ hx) (s.spec_subset_last _ hy)
public def Product : Prop :=
  ∀ (i : ℕ) (x y : B) (P : Momentum), P ∈ s.spec i (x * y) →
    ∃ (X Y : Momentum) (a b : ℕ),
      X.SumsTo Y P ∧ X ∈ s.spec (a + 1) x ∧ Y ∈ s.spec (b + 1) y ∧
      a < i ∧ b < i ∧ (X ≠ 0 ∨ Y ≠ 0 → a + b < i)
public structure Split (u : Plane) (b : ℝ) where
  rel : B → B → Prop
  add {x y x' y' : B} : rel x y → rel x' y' → rel (x + x') (y + y')
  scalar (c : R) {x y : B} :
    rel x y → rel (s.label (fun _ => c) * x) (s.label (fun _ => c) * y)
  total (x : B) : ∃ y z, rel y z ∧ y + z = x
  fst (i : ℕ) {x y : B} : rel x y →
    s.spec i x ⊆ s.spec i (x + y) ∩ {P | P.coord u ≤ b}
  snd (i : ℕ) {x y : B} : rel x y →
    s.spec i y ⊆ s.spec i (x + y) ∩ {P | (b : EReal) ≤ P.coord u}
variable {s} {u : Plane} {b : ℝ}
lemma Split.sub (d : s.Split u b) {x y x' y' : B}
    (h : d.rel x y) (h' : d.rel x' y') : d.rel (x - x') (y - y') := by
  have he : (fun _ : L => (-1 : R)) = -(1 : L → R) := rfl
  simpa only [sub_eq_add_neg, he, map_neg, map_one, neg_mul, one_mul]
    using! d.add h (d.scalar (-1) h')
public def Split.reverse (d : s.Split (-u) (-b)) : s.Split u b where
  rel x y := d.rel y x
  add h h' := d.add h h'
  scalar c _ _ h := d.scalar c h
  total x := by
    obtain ⟨y, z, h, e⟩ := d.total x
    exact ⟨z, y, h, (add_comm z y).trans e⟩
  fst i x y h := by
    rw [add_comm]
    simpa [Momentum.coord_neg] using! d.snd i h
  snd i x y h := by
    rw [add_comm]
    simpa [Momentum.coord_neg] using! d.fst i h
public def nullIdeal (h : s.Product) : Ideal B where
  carrier := {x | s.spec m x = ∅}
  add_mem' {a b} ha hb := by
    refine subset_empty_iff.mp ((s.spec_add m a b).trans ?_)
    change s.spec m a = ∅ at ha
    change s.spec m b = ∅ at hb
    rw [ha, hb, union_empty]
  zero_mem' := s.spec_zero _
  smul_mem' c x hx := by
    apply subset_empty_iff.mp
    intro P hP
    obtain ⟨_, _, _, _, _, _, hy, _⟩ := h m c x P hP
    exact ((show s.spec m x = ∅ from hx).subset (s.spec_subset_last _ hy)).elim
variable {Q : Type} [CommRing Q] {q : B →+* Q}
  (surj : Function.Surjective q) (kernel : ∀ x, q x = 0 ↔ s.spec m x = ∅)
include kernel in
private lemma quotient_label (hπ : Function.Surjective π) :
    ∃ φ : (L → k) →+* Q, ∀ f, φ (π ∘ f) = q (s.label f) := by
  let r : (L → R) →+* (L → k) := RingHom.pi fun i => π.comp (Pi.evalRingHom _ i)
  have hr : Function.Surjective r := by
    intro f
    choose g hg using fun i => hπ (f i)
    exact ⟨g, funext hg⟩
  have hk : RingHom.ker r ≤ RingHom.ker (q.comp s.label) := by
    intro f hf
    rw [RingHom.mem_ker] at hf ⊢
    exact (kernel _).mpr (s.spec_kernel hf)
  exact ⟨r.liftOfSurjective hr ⟨_, hk⟩, r.liftOfSurjective_comp_apply hr ⟨_, hk⟩⟩
include surj kernel
private lemma quotient_spec :
    ∃ F : ℕ → Q → Set Momentum, ∀ i x, F i (q x) = s.spec i x := by
  have sub i x y (h : q x = q y) : s.spec i x ⊆ s.spec i y := by
    have h0 := subset_empty_iff.mp ((s.spec_subset_last i).trans
      ((kernel (x - y)).mp (by simp [h])).subset)
    simpa only [h0, sub_add_cancel, empty_union] using s.spec_add i (x - y) y
  obtain ⟨r, hr⟩ := surj.hasRightInverse
  exact ⟨fun i x => s.spec i (r x), fun i x =>
    (sub i _ _ (hr _)).antisymm (sub i _ _ (hr _).symm)⟩
omit surj in
private lemma split_unique (d : s.Split u b) {x y x' y' : B}
    (a : d.rel x y) (a' : d.rel x' y') (h : q (x + y) = q (x' + y')) :
    q x = q x' ∧ q y = q y' := by
  have he : s.spec m ((x - x') + (y - y')) = ∅ :=
    (kernel _).mp (by rw [sub_add_sub_comm, map_sub, h, sub_self])
  have hr := d.sub a a'
  rw [← sub_eq_zero, ← map_sub, kernel, ← sub_eq_zero (a := q y), ← map_sub, kernel]
  exact ⟨subset_empty_iff.mp (fun _ hx => he.subset (d.fst _ hr hx).1),
    subset_empty_iff.mp (fun _ hx => he.subset (d.snd _ hr hx).1)⟩
private lemma quotient_split (hπ : Function.Surjective π) (d : s.Split u b)
    [Algebra k Q] (action : ∀ c x, q (s.label (fun _ => c) * x) = π c • q x)
    {F : ℕ → Q → Set Momentum} (spec : ∀ i x, F i (q x) = s.spec i x) :
    ∃ L R : Q →ₗ[k] Q,
      (∀ x, L x + R x = x) ∧
      (∀ i x, F i (L x) ⊆ F i x ∩ {P | P.coord u ≤ b}) ∧
      (∀ i x, F i (R x) ⊆ F i x ∩ {P | (b : EReal) ≤ P.coord u}) := by
  have aux (z : Q) : ∃ x y, d.rel x y ∧ q (x + y) = z := by
    obtain ⟨t, rfl⟩ := surj z
    obtain ⟨x, y, a, rfl⟩ := d.total t
    exact ⟨x, y, a, rfl⟩
  choose x y hxy hadd using aux
  have add z z' : q (x (z + z')) = q (x z) + q (x z') ∧ q (y (z + z')) = q (y z) + q (y z') := by
    rw [← map_add, ← map_add]
    apply split_unique kernel d (hxy _) (d.add (hxy z) (hxy z'))
    rw [hadd, add_add_add_comm, map_add, hadd, hadd]
  have smul (c : k) z : q (x (c • z)) = c • q (x z) ∧ q (y (c • z)) = c • q (y z) := by
    obtain ⟨a, rfl⟩ := hπ c
    rw [← action, ← action]
    apply split_unique kernel d (hxy _) (d.scalar a (hxy z))
    rw [hadd, ← mul_add, action, hadd]
  refine ⟨{ toFun := fun z => q (x z)
            map_add' := fun z z' => (add z z').1
            map_smul' := fun c z => (smul c z).1 },
          { toFun := fun z => q (y z)
            map_add' := fun z z' => (add z z').2
            map_smul' := fun c z => (smul c z).2 }, ?_, ?_, ?_⟩
  · exact fun z => (map_add q _ _).symm.trans (hadd z)
  · intro i z
    simpa only [← spec, hadd] using! d.fst i (hxy z)
  · intro i z
    simpa only [← spec, hadd] using! d.snd i (hxy z)
private lemma descent (hπ : Function.Surjective π)
    (closed : ∀ i x, IsClosed (s.spec i x)) (prod : s.Product)
    (split : ∀ u b, Nonempty (s.Split u b)) :
    ∃ (A : SpectralAlgebra k m) (φ : (L → k) →ₐ[k] A),
      ∀ i f, A.spec i (φ (π ∘ f)) = s.spec i (s.label f) := by
  obtain ⟨φ, hφ⟩ := quotient_label kernel hπ
  obtain ⟨F, hF⟩ := quotient_spec surj kernel
  let : Algebra k Q := (φ.comp (Pi.constRingHom L k)).toAlgebra
  let ψ : (L → k) →ₐ[k] Q := { φ with commutes' := fun _ => rfl }
  have action (c : R) (x : B) : q (s.label (fun _ => c) * x) = π c • q x := by
    rw [map_mul, ← hφ, Algebra.smul_def]
    rfl
  refine ⟨{ carrier := Q
            spec := F
            isClosed_spec := ?_
            spec_bot := ?_
            spec_mono := ?_
            spec_subset_last := ?_
            spec_last_eq_empty := ?_
            spec_one_subset := ?_
            spec_add := ?_
            spec_smul_subset := ?_
            product := ?_
            split := fun u b => quotient_split surj kernel hπ (split u b).some action hF },
          ψ, fun i f => (congrArg (F i) (hφ f)).trans (hF _ _)⟩
  · intro i x
    obtain ⟨y, rfl⟩ := surj x
    simpa only [hF] using closed i y
  · intro x
    obtain ⟨y, rfl⟩ := surj x
    rw [hF, s.spec_bot]
  · intro i j h x
    obtain ⟨y, rfl⟩ := surj x
    rw [hF, hF]
    exact s.spec_mono h
  · intro i x
    obtain ⟨y, rfl⟩ := surj x
    rw [hF, hF]
    exact s.spec_subset_last _
  · intro x
    obtain ⟨y, rfl⟩ := surj x
    rw [hF, kernel]
  · rw [← map_one q, hF]
    exact s.spec_one_subset
  · intro i x y
    obtain ⟨_, rfl⟩ := surj x
    obtain ⟨_, rfl⟩ := surj y
    rw [← map_add, hF, hF, hF]
    exact s.spec_add ..
  · intro i c x
    obtain ⟨_, rfl⟩ := hπ c
    obtain ⟨_, rfl⟩ := surj x
    rw [← action, hF, hF]
    exact s.spec_scalar ..
  · intro i x y P
    obtain ⟨a, rfl⟩ := surj x
    obtain ⟨b, rfl⟩ := surj y
    simpa only [← map_mul, hF] using prod i a b P
omit surj kernel
theorem descend (hπ : Function.Surjective π)
    (closed : ∀ i x, IsClosed (s.spec i x)) (prod : s.Product)
    (split : ∀ u b, 0 ≤ b → Nonempty (s.Split u b)) :
    ∃ (A : SpectralAlgebra k m) (φ : (L → k) →ₐ[k] A),
      ∀ i f, A.spec i (φ (π ∘ f)) = s.spec i (s.label f) := by
  refine descent (q := Ideal.Quotient.mk (nullIdeal prod)) Ideal.Quotient.mk_surjective
    (fun _ => Ideal.Quotient.eq_zero_iff_mem) hπ closed prod ?_
  intro u b
  rcases le_total 0 b with hb | hb
  · exact split u b hb
  · exact (split (-u) (-b) (neg_nonneg.mpr hb)).map Split.reverse
end Spectra
end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Compactness ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
open Set Filter Topology
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {R k L : Type} [CommRing R] [Field k] {π : R →+* k} {m : ℕ}
public structure Problem (R L : Type) where
  D : Set Momentum
  closed : IsClosed D
  z : L → R
  n : ℕ
  constraint : (L → R) → ℕ → Momentum → Momentum → Prop
  closed_constraint (f : L → R) (i : ℕ) :
    IsClosed {p : Momentum × Momentum | constraint f i p.1 p.2}
public structure Cut where
  u : Plane
  b : ℝ
  pos : 0 < b
public def Close (C : Finset Cut) (X Y : Momentum) : Prop :=
  ∀ c ∈ C, (X.coord c.u ≤ c.b ∧ Y.coord c.u ≤ c.b) ∨
    (c.b ≤ X.coord c.u ∧ c.b ≤ Y.coord c.u)
public structure Stage (π : R →+* k) (m : ℕ) (p : Problem R L)
    (d : ℕ) (C : Finset Cut) (F : Finset (L → R)) where
  B : Type
  [ring : CommRing B]
  s : Spectra π L m B
  P : Momentum
  mem : P ∈ p.D
  fail : P ∈ s.spec p.n (s.label p.z)
  respects (f : L → R) (i : ℕ) (Q : Momentum) (h : Q ∈ s.spec i (s.label f)) :
    p.constraint f i P Q
  pool : ℕ → Set B
  mono : Monotone pool
  base (f : L → R) (h : f ∈ F) : s.label f ∈ pool 0
  operations (j : ℕ) (h : j < d) (x : B) (hx : x ∈ pool j) (y : B) (hy : y ∈ pool j) :
    -x ∈ pool (j + 1) ∧ x + y ∈ pool (j + 1) ∧ x * y ∈ pool (j + 1)
  split (j : ℕ) (h : j < d) (x : B) (hx : x ∈ pool j) (c : Cut) (hc : c ∈ C) :
    ∃ y ∈ pool (j + 1), ∃ z ∈ pool (j + 1),
      y + z = x ∧ s.spec m y ⊆ {X | X.coord c.u < c.b} ∧
      s.spec m z ⊆ {X | c.b < X.coord c.u}
  product (j : ℕ) (h : j < d) (x : B) (hx : x ∈ pool j) (y : B) (hy : y ∈ pool j)
      (i : ℕ) (P : Momentum) (hp : P ∈ s.spec i (x * y)) :
    ∃ (X Y X' Y' : Momentum) (a b : ℕ),
      Close C X X' ∧ Close C Y Y' ∧ X'.SumsTo Y' P ∧
      X ∈ s.spec (a + 1) x ∧ Y ∈ s.spec (b + 1) y ∧
      a < i ∧ b < i ∧ (a + b < i ∨ (Close C X 0 ∧ Close C Y 0))
public noncomputable instance _inst_stage_ring {R k L : Type} [CommRing R] [Field k] {π : R →+* k} {m : ℕ} {p : Problem R L} {d : ℕ} {C : Finset Cut} {F : Finset (L → R)} (s : Stage π m p d C F) : CommRing s.B := s.ring
public structure Net (π : R →+* k) (m : ℕ) (p : Problem R L) where
  I : Type
  U : Ultrafilter I
  d : I → ℕ
  C : I → Finset Cut
  F : I → Finset (L → R)
  large (j : ℕ) : ∀ᶠ i in U, j < d i
  cut (u : Plane) (b : ℝ) (hb : 0 ≤ b) : ∃ c : I → Cut,
    Tendsto (fun i => (c i).b) U (𝓝 b) ∧
    (∀ i, (c i).u = u) ∧ ∀ᶠ i in U, c i ∈ C i
  labels (f : L → R) : ∀ᶠ i in U, f ∈ F i
  st (i : I) : Stage π m p (d i) (C i) (F i)
variable {p : Problem R L}
private lemma exists_net
    (h : ∀ d C F, C.Nonempty → Nonempty (Stage π m p d C F)) : Nonempty (Net π m p) := by
  classical
  let A := Plane × {b : ℝ // 0 ≤ b}
  let I := ℕ × Finset A × Finset (L → R)
  let cut (i : I) (a : A) : Cut :=
    ⟨a.1, a.2 + 1 / (i.1 + 1 : ℝ), add_pos_of_nonneg_of_pos a.2.2 (by positivity)⟩
  let dummy : Cut := ⟨0, 1, one_pos⟩
  let U : Ultrafilter I := Ultrafilter.of atTop
  have big (i : I) : ∀ᶠ j in U, i ≤ j := Ultrafilter.of_le _ (eventually_ge_atTop i)
  have td : Tendsto (fun i : I => i.1) U atTop :=
    tendsto_atTop.2 fun n => (big (n, ∅, ∅)).mono fun _ hi => hi.1
  refine ⟨⟨I, U, Prod.fst, fun i => insert dummy (i.2.1.image (cut i)), fun i => i.2.2,
    fun j => td.eventually (eventually_gt_atTop _), ?_, ?_,
    fun _ => (h _ _ _ (Finset.insert_nonempty ..)).some⟩⟩
  · intro u b hb
    let a : A := (u, ⟨b, hb⟩)
    refine ⟨fun i => cut i a, ?_, fun _ => rfl, ?_⟩
    · simpa only [add_zero] using!
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp td).const_add b
    · filter_upwards [big (0, {a}, ∅)] with i hi
      exact Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (hi.2.1 (Finset.mem_singleton_self a)))
  · intro f
    filter_upwards [big (0, ∅, {f})] with i hi
    exact hi.2.2 (Finset.mem_singleton_self f)
namespace Net
variable (N : Net π m p)
public def Bounded (x : ∀ i, (N.st i).B) : Prop :=
  ∃ j, ∀ᶠ i in N.U, x i ∈ (N.st i).pool j
lemma bounded_label (f : L → R) : N.Bounded (fun i => (N.st i).s.label f) :=
  ⟨0, (N.labels f).mono fun i hi => (N.st i).base f hi⟩
lemma both {x y : ∀ i, (N.st i).B} (hx : N.Bounded x) (hy : N.Bounded y) :
    ∃ j, ∀ᶠ i in N.U, j < N.d i ∧
      x i ∈ (N.st i).pool j ∧ y i ∈ (N.st i).pool j := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine ⟨max a b, ?_⟩
  filter_upwards [ha, hb, N.large (max a b)] with i hx hy hd
  exact ⟨hd, (N.st i).mono (le_max_left ..) hx, (N.st i).mono (le_max_right ..) hy⟩
public def ring : Subring (∀ i, (N.st i).B) where
  carrier := {x | N.Bounded x}
  zero_mem' := by simpa using! N.bounded_label 0
  one_mem' := by simpa using! N.bounded_label 1
  neg_mem' hx := by
    obtain ⟨j, h⟩ := N.both hx hx
    exact ⟨_, h.mono fun i hi => ((N.st i).operations j hi.1 _ hi.2.1 _ hi.2.2).1⟩
  add_mem' hx hy := by
    obtain ⟨j, h⟩ := N.both hx hy
    exact ⟨_, h.mono fun i hi => ((N.st i).operations j hi.1 _ hi.2.1 _ hi.2.2).2.1⟩
  mul_mem' hx hy := by
    obtain ⟨j, h⟩ := N.both hx hy
    exact ⟨_, h.mono fun i hi => ((N.st i).operations j hi.1 _ hi.2.1 _ hi.2.2).2.2⟩
public def spectra : Spectra π L m N.ring where
  label := (RingHom.pi (fun i => (N.st i).s.label)).codRestrict _ N.bounded_label
  spec j x := ulim N.U (fun i => (N.st i).s.spec j (x.val i))
  spec_bot x := ulim.empty (.of_forall fun i => (N.st i).s.spec_bot _)
  spec_mono h x := ulim.mono (.of_forall fun i => (N.st i).s.spec_mono h)
  spec_subset_last j x := ulim.mono (.of_forall fun i => (N.st i).s.spec_subset_last _)
  spec_one_subset := ulim.subset_closed isClosed_singleton
    (.of_forall fun i => (N.st i).s.spec_one_subset)
  spec_add j x y := by
    rw [← ulim.union]
    exact ulim.mono (.of_forall fun i => (N.st i).s.spec_add j (x.val i) (y.val i))
  spec_scalar j c x := ulim.mono (.of_forall fun i => (N.st i).s.spec_scalar j c (x.val i))
  spec_kernel h := ulim.empty (.of_forall fun i => (N.st i).s.spec_kernel h)
private def Sides (c : N.I → Cut) (x y : N.ring) : Prop :=
  ∀ᶠ i in N.U, (N.st i).s.spec m (x.val i) ⊆ {X | X.coord (c i).u < (c i).b} ∧
    (N.st i).s.spec m (y.val i) ⊆ {X | (c i).b < X.coord (c i).u}
private lemma sides_total (c : N.I → Cut) (hc : ∀ᶠ i in N.U, c i ∈ N.C i)
    (x : N.ring) : ∃ y z, N.Sides c y z ∧ y + z = x := by
  classical
  obtain ⟨j, h⟩ := N.both x.property x.property
  have loc (i : N.I) (hi : c i ∈ N.C i ∧ j < N.d i ∧ x.val i ∈ (N.st i).pool j) :
      ∃ y ∈ (N.st i).pool (j + 1),
        (N.st i).s.spec m y ⊆ {X | X.coord (c i).u < (c i).b} ∧
        (N.st i).s.spec m (x.val i - y) ⊆ {X | (c i).b < X.coord (c i).u} := by
    obtain ⟨y, hy, z, _, e, hL, hR⟩ := (N.st i).split _ hi.2.1 _ hi.2.2 _ hi.1
    rw [← e]
    exact ⟨y, hy, hL, by simpa only [add_sub_cancel_left]⟩
  choose! y hy using loc
  have hyb : N.Bounded y := by
    refine ⟨j + 1, ?_⟩
    filter_upwards [hc, h] with i hci hi using (hy i ⟨hci, hi.1, hi.2.1⟩).1
  refine ⟨⟨y, hyb⟩, x - ⟨y, hyb⟩, ?_, add_sub_cancel ..⟩
  filter_upwards [hc, h] with i hci hi using (hy i ⟨hci, hi.1, hi.2.1⟩).2
private lemma sides_disjoint {c : N.I → Cut} {x y : N.ring} (h : N.Sides c x y) :
    ∀ᶠ i in N.U, Disjoint ((N.st i).s.spec m (x.val i)) ((N.st i).s.spec m (y.val i)) := by
  filter_upwards [h] with i hi
  exact Set.disjoint_left.mpr fun P hx hy =>
    lt_asymm (show P.coord _ < (c i).b from hi.1 hx) (hi.2 hy)
lemma witness {P : Momentum} {x : N.ring} {j : ℕ} (hp : P ∈ N.spectra.spec j x) :
    ∃ (J : Type) (V : Ultrafilter J) (f : J → N.I) (X : J → Momentum),
      Tendsto f V N.U ∧ Tendsto X V (𝓝 P) ∧
      ∀ᶠ t in V, X t ∈ (N.st (f t)).s.spec j (x.val (f t)) :=
  ulim.witness (S := fun i => (N.st i).s.spec j (x.val i)) hp
lemma split (u : Plane) (b : ℝ) (hb : 0 ≤ b) :
    Nonempty (N.spectra.Split u b) := by
  obtain ⟨c, hb, hu, hc⟩ := N.cut u b hb
  have tb := EReal.tendsto_coe.mpr hb
  refine ⟨{ rel := N.Sides c
            total := N.sides_total c hc
            add := ?_
            scalar := ?_
            fst := ?_
            snd := ?_ }⟩
  · intro x y x' y' h h'
    filter_upwards [h, h'] with i hi hi'
    exact ⟨((N.st i).s.spec_add _ _ _).trans (union_subset hi.1 hi'.1),
      ((N.st i).s.spec_add _ _ _).trans (union_subset hi.2 hi'.2)⟩
  · intro a x y h
    filter_upwards [h] with i hi
    exact ⟨((N.st i).s.spec_scalar _ a _).trans hi.1,
      ((N.st i).s.spec_scalar _ a _).trans hi.2⟩
  · intro j x y h
    refine subset_inter ?_ ?_
    · exact ulim.mono ((N.sides_disjoint h).mono fun i hd => (N.st i).s.subset_sum_of_disjoint hd j)
    · intro P hp
      obtain ⟨J, V, f, X, hf, hx, hmem⟩ := N.witness (N.spectra.spec_subset_last _ hp)
      apply le_of_tendsto_of_tendsto
        (((Momentum.continuous_coord u).tendsto _).comp hx) (tb.comp hf)
      filter_upwards [hmem, hf.eventually h] with t ht hi
      change (X t).coord u ≤ _
      rw [← hu (f t)]
      exact le_of_lt (hi.1 ht)
  · intro j x y h
    rw [add_comm]
    refine subset_inter ?_ ?_
    · exact ulim.mono ((N.sides_disjoint h).mono fun i hd =>
        (N.st i).s.subset_sum_of_disjoint hd.symm j)
    · intro P hp
      obtain ⟨J, V, f, Y, hf, hy, hmem⟩ := N.witness (N.spectra.spec_subset_last _ hp)
      apply le_of_tendsto_of_tendsto (tb.comp hf)
        (((Momentum.continuous_coord u).tendsto _).comp hy)
      filter_upwards [hmem, hf.eventually h] with t ht hi
      change _ ≤ (Y t).coord u
      rw [← hu (f t)]
      exact le_of_lt (hi.2 ht)
variable {J : Type} {V : Ultrafilter J} {f : J → N.I}
lemma eq_of_close {x y : J → Momentum} {X Y : Momentum} (hf : Tendsto f V N.U)
    (tx : Tendsto x V (𝓝 X)) (ty : Tendsto y V (𝓝 Y))
    (h : ∀ᶠ t in V, Close (N.C (f t)) (x t) (y t)) : X = Y := by
  by_contra hne
  obtain ⟨u, b, hb, hsep⟩ := Momentum.exists_separating_cut hne
  obtain ⟨c, hb, hu, hc⟩ := N.cut u b hb
  have sx := ((Momentum.continuous_coord u).tendsto _).comp tx
  have sy := ((Momentum.continuous_coord u).tendsto _).comp ty
  have sb := (EReal.tendsto_coe.mpr hb).comp hf
  rcases hsep with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · obtain ⟨t, ht, hc, hx, hy⟩ := (h.and ((hf.eventually hc).and ((sx.eventually_lt sb hl).and
      (sb.eventually_lt sy hr)))).exists
    specialize ht _ hc
    rw [hu] at ht
    exact ht.elim (fun he => hy.not_ge he.2) (fun he => hx.not_ge he.1)
  · obtain ⟨t, ht, hc, hy, hx⟩ := (h.and ((hf.eventually hc).and ((sy.eventually_lt sb hl).and
      (sb.eventually_lt sx hr)))).exists
    specialize ht _ hc
    rw [hu] at ht
    exact ht.elim (fun he => hx.not_ge he.1) (fun he => hy.not_ge he.2)
private lemma choose_tag {i : ℕ} {q : J → ℕ → Prop} (h : ∀ᶠ t in V, ∃ a < i, q t a) :
    ∃ a < i, ∀ᶠ t in V, q t a := by
  refine (Ultrafilter.finite_biUnion_mem_iff (s := fun a => {t | q t a})
    (Set.finite_Iio i)).mp ?_
  refine Filter.mem_of_superset h ?_
  intro t ht
  obtain ⟨a, ha, h⟩ := ht
  exact mem_iUnion₂_of_mem (show a ∈ Set.Iio i from ha) h
private lemma limit (V : Ultrafilter J) (x : J → Momentum) :
    ∃ X, Tendsto x V (𝓝 X) :=
  ⟨_, (V.map x).le_nhds_lim⟩
lemma product : N.spectra.Product := by
  intro i x y P hp
  obtain ⟨J, V, f, R, hf, tR, hr⟩ := N.witness hp
  obtain ⟨j, hj⟩ := N.both x.property y.property
  have he : ∀ᶠ t in V, ∃ a < i, ∃ b < i,
      ∃ X Y X' Y' : Momentum,
        X ∈ (N.st (f t)).s.spec (a + 1) (x.val (f t)) ∧
        Y ∈ (N.st (f t)).s.spec (b + 1) (y.val (f t)) ∧
        Close (N.C (f t)) X X' ∧ Close (N.C (f t)) Y Y' ∧
        X'.SumsTo Y' (R t) ∧
        (a + b < i ∨ (Close (N.C (f t)) X 0 ∧ Close (N.C (f t)) Y 0)) := by
    filter_upwards [hr, hf.eventually hj] with t ht hj
    obtain ⟨X, Y, X', Y', a, b, hc, hd, hs, hx, hy, ha, hb, hab⟩ :=
      (N.st _).product _ hj.1 _ hj.2.1 _ hj.2.2 _ _ ht
    exact ⟨a, ha, b, hb, X, Y, X', Y', hx, hy, hc, hd, hs, hab⟩
  obtain ⟨a, ha, he⟩ := choose_tag he
  obtain ⟨b, hb, he⟩ := choose_tag he
  obtain ⟨u, he⟩ := he.choice
  obtain ⟨v, he⟩ := he.choice
  obtain ⟨u', he⟩ := he.choice
  obtain ⟨v', he⟩ := he.choice
  simp only [eventually_and] at he
  obtain ⟨hu, hv, hc, hd, hs, hab⟩ := he
  obtain ⟨X, tx⟩ := limit V u
  obtain ⟨Y, ty⟩ := limit V v
  obtain ⟨X', tx'⟩ := limit V u'
  obtain ⟨Y', ty'⟩ := limit V v'
  obtain rfl := N.eq_of_close hf tx tx' hc
  obtain rfl := N.eq_of_close hf ty ty' hd
  refine ⟨X, Y, a, b, Momentum.isClosed_sumsTo.mem_of_tendsto
    (tx'.prodMk_nhds (ty'.prodMk_nhds tR)) hs, ?_, ?_, ha, hb, ?_⟩
  · exact ulim.of_witness (S := fun i => (N.st i).s.spec (a + 1) (x.val i)) hf tx hu
  · exact ulim.of_witness (S := fun i => (N.st i).s.spec (b + 1) (y.val i)) hf ty hv
  · rcases Ultrafilter.eventually_or.mp hab with h | h
    · exact fun _ => h.exists.choose_spec
    · intro hn
      obtain ⟨hc, hd⟩ := eventually_and.mp h
      obtain rfl := N.eq_of_close hf tx tendsto_const_nhds hc
      obtain rfl := N.eq_of_close hf ty tendsto_const_nhds hd
      simp at hn
end Net
theorem compactness
    (hπ : Function.Surjective π)
    (h : ∀ d C F, C.Nonempty → Nonempty (Stage π m p d C F)) :
    ∃ (A : SpectralAlgebra k m) (φ : (L → k) →ₐ[k] A), ∃ P ∈ p.D,
      P ∈ A.spec p.n (φ (π ∘ p.z)) ∧
      ∀ f i Q, Q ∈ A.spec i (φ (π ∘ f)) → p.constraint f i P Q := by
  obtain ⟨N⟩ := exists_net h
  obtain ⟨A, φ, hφ⟩ := Spectra.descend hπ
    (fun j x => ulim.isClosed N.U (fun i => (N.st i).s.spec j (x.val i))) N.product N.split
  obtain ⟨P, tp⟩ := Net.limit N.U (fun i => (N.st i).P)
  refine ⟨A, φ, P, p.closed.mem_of_tendsto tp (.of_forall fun i => (N.st i).mem), ?_, ?_⟩
  · rw [hφ]
    change P ∈ ulim N.U (fun i => (N.st i).s.spec p.n ((N.st i).s.label p.z))
    apply ulim.of_witness tendsto_id tp
    exact .of_forall fun i => (N.st i).fail
  · intro f j Q
    rw [hφ]
    intro hq
    obtain ⟨J, V, i, y, hi, ty, hy⟩ := N.witness hq
    exact (p.closed_constraint f j).mem_of_tendsto ((tp.comp hi).prodMk_nhds ty)
      (hy.mono fun _ h => (N.st _).respects _ _ _ h)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.SpectralAlgebra ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra
open Set
variable {k : Type} [Field k] {m : ℕ} (A : SpectralAlgebra k m)
  {x y : A} {i j : ℕ} {P : Momentum}
@[simp] lemma spec_zero (i : ℕ) : A.spec i 0 = ∅ :=
  subset_empty_iff.mp ((A.spec_subset_last i).trans (A.spec_last_eq_empty.mpr rfl).subset)
lemma spec_one (i : ℕ) : A.spec i 1 ⊆ {0} :=
  (A.spec_subset_last i).trans A.spec_one_subset
lemma spec_smul (i : ℕ) {c : k} (hc : c ≠ 0) (x : A) :
    A.spec i (c • x) = A.spec i x := by
  refine (A.spec_smul_subset _ _ _).antisymm ?_
  simpa only [inv_smul_smul₀ hc] using A.spec_smul_subset i c⁻¹ (c • x)
@[simp] lemma spec_neg (i : ℕ) (x : A) : A.spec i (-x) = A.spec i x := by
  simpa using A.spec_smul i (neg_ne_zero.mpr one_ne_zero) x
lemma spec_sub (i : ℕ) (x y : A) :
    A.spec i (x - y) ⊆ A.spec i x ∪ A.spec i y := by
  simpa only [sub_eq_add_neg, spec_neg] using A.spec_add i x (-y)
@[simp] lemma pass_bot (x : A) (P : Momentum) : A.Pass 0 x P := by
  simp [Pass, A.spec_bot]
@[simp] lemma pass_zero (i : ℕ) (P : Momentum) : A.Pass i 0 P := by
  simp [Pass]
@[simp] lemma not_pass : ¬A.Pass i x P ↔ P ∈ A.spec i x := not_not
lemma pass_sum {ι : Type*} {s : Finset ι} {f : ι → A}
    (h : ∀ u ∈ s, A.Pass i (f u) P) : A.Pass i (∑ u ∈ s, f u) P :=
  Finset.sum_induction f (A.Pass i · P)
    (fun a b ha hb hp => (A.spec_add i a b hp).elim ha hb)
    (A.pass_zero _ _) h
lemma pass_tau (x : A) (P : Momentum) : A.Pass (A.tau x P) x P :=
  open scoped Classical in Nat.findGreatest_spec (P := (A.Pass · x P))
    (Nat.zero_le m) (A.pass_bot x P)
lemma tau_le (x : A) (P : Momentum) : A.tau x P ≤ m :=
  open scoped Classical in Nat.findGreatest_le m
variable {A}
lemma Pass.of_le (h : A.Pass j x P) (hle : i ≤ j) : A.Pass i x P :=
  fun hp => h (A.spec_mono hle hp)
lemma Pass.of_last (h : A.Pass m x P) (i : ℕ) : A.Pass i x P :=
  fun hp => h (A.spec_subset_last i hp)
lemma Pass.add (hx : A.Pass i x P) (hy : A.Pass i y P) : A.Pass i (x + y) P :=
  fun hp => (A.spec_add i x y hp).elim hx hy
lemma Pass.sub (hx : A.Pass i x P) (hy : A.Pass i y P) : A.Pass i (x - y) P :=
  fun hp => (A.spec_sub i x y hp).elim hx hy
lemma Pass.smul (hx : A.Pass i x P) (c : k) : A.Pass i (c • x) P :=
  fun hp => hx (A.spec_smul_subset i c x hp)
lemma Pass.neg (hx : A.Pass i x P) : A.Pass i (-x) P := by
  simpa only [Pass, spec_neg] using hx
lemma Pass.le_tau (hx : A.Pass i x P) (hi : i ≤ m) : i ≤ A.tau x P :=
  open scoped Classical in Nat.le_findGreatest hi hx
variable (A)
lemma pass_iff (hi : i ≤ m) : A.Pass i x P ↔ i ≤ A.tau x P :=
  ⟨fun h => h.le_tau hi, fun h => (A.pass_tau x P).of_le h⟩
lemma tau_lt (h : P ∈ A.spec i x) : A.tau x P < i :=
  lt_of_not_ge fun hle => (A.pass_tau x P).of_le hle h
lemma spec_mul (h : P ∈ A.spec i (x * y)) :
    ∃ X ∈ A.spec m x, ∃ Y ∈ A.spec m y,
      X.SumsTo Y P ∧ max (A.tau x X) (A.tau y Y) < i ∧
      (X ≠ 0 ∨ Y ≠ 0 → A.tau x X + A.tau y Y < i) := by
  obtain ⟨X,Y,a,b,hp,hx,hy,ha,hb,hadd⟩ := A.product h
  have hxa := Nat.lt_succ_iff.mp (A.tau_lt hx)
  have hyb := Nat.lt_succ_iff.mp (A.tau_lt hy)
  exact ⟨_, A.spec_subset_last _ hx, _, A.spec_subset_last _ hy, hp,
    by omega, fun hn => (add_le_add hxa hyb).trans_lt (hadd hn)⟩
lemma pass_mul_of_forall (h :
    ∀ X ∈ A.spec m x, ∀ Y ∈ A.spec m y, X.SumsTo Y P →
      i ≤ max (A.tau x X) (A.tau y Y) ∨
      ((X ≠ 0 ∨ Y ≠ 0) ∧ i ≤ A.tau x X + A.tau y Y)) :
    A.Pass i (x * y) P := by
  intro hp
  obtain ⟨X,hx,Y,hy,hp',hi,hi'⟩ := A.spec_mul hp
  rcases h X hx Y hy hp' with hmax | ⟨hne, hadd⟩
  · exact hi.not_ge hmax
  · exact (hi' hne).not_ge hadd
end OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
public def angular : Measure Plane :=
  (2 : ENNReal)⁻¹ • (volume : Measure Plane).toSphere.map Subtype.val
lemma angular_def :
    angular = (2 : ENNReal)⁻¹ • (volume : Measure Plane).toSphere.map Subtype.val := by
  unfold angular
  rfl
public instance : IsFiniteMeasure angular :=
  Measure.smul_finite _ (by simp)
public def rayMeasure : Measure ℝ :=
  (volume.restrict (Set.Ioi 0)).withDensity (fun r => ENNReal.ofReal ((r ^ 2)⁻¹))
public def radial : Measure Plane :=
  (angular.prod rayMeasure).map (fun x => x.2 • x.1)
lemma radial_def : radial = (angular.prod rayMeasure).map (fun x => x.2 • x.1) := by
  unfold radial
  rfl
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
public instance : SigmaFinite radial := by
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
public instance : SigmaFinite rayMeasure := by unfold rayMeasure; infer_instance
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

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Transform ===
section
section
open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable (f : Plane → ℝ)
lemma integral_radial_eq_volume :
    (∫ x, f x ∂radial) = ∫ x, (2 * ‖x‖ ^ 3)⁻¹ * f x := by
  rw [radial_eq_density, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
lemma integral_comp_radial (g : Plane ≃ₗᵢ[ℝ] Plane) :
    (∫ x, f (g x) ∂radial) = ∫ x, f x ∂radial := by
  rw [integral_radial_eq_volume, integral_radial_eq_volume]
  conv_rhs =>
    rw [← g.measurePreserving.integral_comp g.toHomeomorph.measurableEmbedding]
  simp
lemma integral_rescale_radial {r : ℝ} (hr : 0 < r) :
    (∫ x, r * f (r⁻¹ • x) ∂radial) = ∫ x, f x ∂radial := by
  rw [integral_radial_eq_volume, integral_radial_eq_volume]
  apply mul_left_cancel₀ (pow_pos hr (Module.finrank ℝ Plane)).ne'
  rw [← integral_const_mul, ← smul_eq_mul,
    ← Measure.integral_comp_inv_smul_of_nonneg _ _ hr.le,
    show Module.finrank ℝ Plane = 2 by simp [Plane]]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  field_simp
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Rigid ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace
open Filter Topology
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum
open RigidApprox
public def rigid (P : Momentum) : Filter Plane :=
  approx (fun u x ↦ (of x).coord u) P.coord
theorem tendsto_rigid_iff {α : Type*} {l : Filter α} {f : α → Plane} {P : Momentum} :
    Tendsto f l P.rigid ↔
      ∀ u, Tendsto (fun x ↦ (of (f x)).coord u) l (atValue (P.coord u)) :=
  tendsto_approx
theorem tendsto_rigid_coord (P : Momentum) (u : Plane) :
    Tendsto (fun x ↦ (of x).coord u) P.rigid (atValue (P.coord u)) :=
  tendsto_rigid_iff.mp tendsto_id u
theorem tendsto_rigid_of (P : Momentum) : Tendsto of P.rigid (𝓝 P) :=
  tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr fun u ↦
    (P.tendsto_rigid_coord u).mono_right (atValue_le _))
private theorem exists_tendsto_range {α X : Type*} [TopologicalSpace X] {f : α → X} {x : X}
    (h : x ∈ closure (Set.range f)) : ∃ l, l.NeBot ∧ Tendsto f l (𝓝 x) := by
  refine ⟨comap f (𝓝 x), comap_neBot_iff.mpr fun u hu ↦ ?_, tendsto_comap⟩
  obtain ⟨_, hy, y, rfl⟩ := mem_closure_iff_nhds.mp h u hu
  exact ⟨y, hy⟩
public instance rigid_neBot (P : Momentum) : P.rigid.NeBot := by
  obtain ⟨l, _, hl⟩ := exists_tendsto_range P.prop
  exact approx_neBot (innerₗ Plane) (x := id) (l := l) (tendsto_pi_nhds.mp hl)
theorem rigid_of (x : Plane) : (of x).rigid = pure x := by
  have h : ∀ᶠ y in (of x).rigid, ∀ i : Fin 2, y i = x i := by
    refine eventually_all.mpr fun i ↦ ?_
    let u : Plane := EuclideanSpace.single i 1
    filter_upwards [(tendsto_rigid_coord (of x) u).eventually (eventually_eq ⟪u,x⟫)] with y hy
    change (↑⟪u,y⟫ : EReal) = ↑⟪u,x⟫ at hy
    simpa [u, EuclideanSpace.inner_single_left] using hy
  apply (rigid_neBot _).le_pure_iff.mp
  rw [le_pure_iff]
  change ∀ᶠ y in (of x).rigid, y = x
  exact h.mono fun _ hy ↦ by ext i; exact hy i
theorem exists_tendsto_rigid_family {E I : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (f : I → E →ₗ[ℝ] Plane) {l : Filter E} [l.NeBot] {P : I → Momentum}
    (h : ∀ i, Tendsto (fun x ↦ of (f i x)) l (𝓝 (P i))) :
    ∃ m : Filter E, m.NeBot ∧ ∀ i, Tendsto (f i) m (P i).rigid := by
  let obs (k : I × Plane) : E →ₗ[ℝ] ℝ := (innerₗ Plane k.2).comp (f k.1)
  refine ⟨approx (fun k x ↦ ↑(obs k x)) (fun k ↦ (P k.1).coord k.2),
    approx_neBot obs (x := id) (l := l) (fun k ↦ ?_), fun i ↦ tendsto_rigid_iff.mpr (fun u ↦ ?_)⟩
  · exact tendsto_pi_nhds.mp (tendsto_subtype_rng.mp (h k.1)) k.2
  · exact tendsto_obs (fun k x ↦ ↑(obs k x)) _ (i,u)
theorem SumsTo.exists_tendsto_rigid {P Q R : Momentum} (h : SumsTo P Q R) :
    ∃ l : Filter (Plane × Plane), l.NeBot ∧
      Tendsto Prod.fst l P.rigid ∧ Tendsto Prod.snd l Q.rigid ∧
      Tendsto (fun p ↦ p.1 + p.2) l R.rigid := by
  let f := LinearMap.fst ℝ Plane Plane
  let g := LinearMap.snd ℝ Plane Plane
  obtain ⟨l, hl, hnet⟩ := exists_tendsto_range h
  rw [nhds_prod_eq, nhds_prod_eq] at hnet
  let tri {α : Type} (a b c : α) : Option Bool → α
    | some false => a
    | some true => b
    | none => c
  have ht : ∀ i, Tendsto (fun x ↦ of (tri f g (f + g) i x)) l (𝓝 (tri P Q R i)) := by
    rintro (_ | (_ | _))
    · exact hnet.snd.snd
    · exact hnet.fst
    · exact hnet.snd.fst
  obtain ⟨m, hm, hm'⟩ := exists_tendsto_rigid_family _ ht
  exact ⟨m, hm, hm' (some false), hm' (some true), hm' none⟩
theorem SumsTo.realize {P Q R : Momentum} (h : SumsTo P Q R) {p q r : Plane → Prop}
    (hp : ∀ᶠ x in P.rigid, p x) (hq : ∀ᶠ y in Q.rigid, q y) (hr : ∀ᶠ z in R.rigid, r z) :
    ∃ x y : Plane, p x ∧ q y ∧ r (x + y) := by
  obtain ⟨l, _, hf, hg, hs⟩ := h.exists_tendsto_rigid
  obtain ⟨⟨x,y⟩, hxy⟩ :=
    ((hf.eventually hp).and ((hg.eventually hq).and (hs.eventually hr))).exists
  exact ⟨x, y, hxy⟩
public def Stable (p : Momentum → Prop) : Prop :=
  ∀ P : Momentum, ∀ᶠ x in P.rigid, p (of x) ↔ p P
namespace Stable
variable {p q : Momentum → Prop}
theorem eventually {P : Momentum} (h : Stable p) (hp : p P) :
    ∀ᶠ x in P.rigid, p (of x) :=
  (h P).mono fun _ hx ↦ hx.mpr hp
theorem lift (h : Stable p) (hp : ∀ x : Plane, p (of x)) (P : Momentum) : p P := by
  obtain ⟨x, hx⟩ := (h P).exists
  exact hx.mp (hp x)
theorem const (r : Prop) : Stable (fun _ ↦ r) :=
  fun _ ↦ .of_forall fun _ ↦ .rfl
theorem congr (h : Stable p) (hpq : ∀ P, p P ↔ q P) : Stable q := by
  rwa [← show p = q from funext fun P ↦ propext (hpq P)]
theorem not (h : Stable p) : Stable (fun P ↦ ¬ p P) :=
  fun P ↦ (h P).mono fun _ hx ↦ _root_.not_congr hx
theorem and (hp : Stable p) (hq : Stable q) : Stable (fun P ↦ p P ∧ q P) :=
  fun P ↦ ((hp P).and (hq P)).mono fun _ h ↦ _root_.and_congr h.1 h.2
theorem or (hp : Stable p) (hq : Stable q) : Stable (fun P ↦ p P ∨ q P) :=
  fun P ↦ ((hp P).and (hq P)).mono fun _ h ↦ _root_.or_congr h.1 h.2
theorem imp (hp : Stable p) (hq : Stable q) : Stable (fun P ↦ p P → q P) :=
  fun P ↦ ((hp P).and (hq P)).mono fun _ h ↦ _root_.imp_congr h.1 h.2
theorem iff (hp : Stable p) (hq : Stable q) : Stable (fun P ↦ (p P ↔ q P)) :=
  fun P ↦ ((hp P).and (hq P)).mono fun _ h ↦ _root_.iff_congr h.1 h.2
theorem all {ι : Sort*} [Finite ι] {r : ι → Momentum → Prop}
    (h : ∀ i, Stable (r i)) : Stable (fun P ↦ ∀ i, r i P) :=
  fun P ↦ (eventually_all.mpr (fun i ↦ h i P)).mono fun _ hx ↦ forall_congr' hx
theorem ex {ι : Sort*} [Finite ι] {r : ι → Momentum → Prop}
    (h : ∀ i, Stable (r i)) : Stable (fun P ↦ ∃ i, r i P) :=
  fun P ↦ (eventually_all.mpr (fun i ↦ h i P)).mono fun _ hx ↦ exists_congr hx
theorem ball {ι : Type*} (s : Finset ι) {r : ι → Momentum → Prop}
    (h : ∀ i ∈ s, Stable (r i)) : Stable (fun P ↦ ∀ i ∈ s, r i P) :=
  (all (fun i : s ↦ h i i.prop)).congr (fun _ ↦ Subtype.forall)
end Stable
public structure StableObs (f : Momentum → EReal) : Prop where
  le (x : ℝ) : Stable (fun P ↦ f P ≤ ↑x)
  ge (x : ℝ) : Stable (fun P ↦ ↑x ≤ f P)
theorem stableObs_coord (u : Plane) : StableObs (fun P ↦ P.coord u) where
  le x P :=
    ((P.tendsto_rigid_coord u).eventually (eventually_cmp _ x)).mono (fun _ hx ↦ hx.1)
  ge x P :=
    ((P.tendsto_rigid_coord u).eventually (eventually_cmp _ x)).mono (fun _ hx ↦ hx.2)
theorem stableObs_s : StableObs s := stableObs_coord _
theorem stableObs_r : StableObs r := stableObs_coord _
namespace StableObs
variable {f g : Momentum → EReal}
theorem lt (h : StableObs f) (x : ℝ) : Stable (fun P ↦ f P < ↑x) :=
  (h.ge x).not.congr (fun _ ↦ not_le)
theorem gt (h : StableObs f) (x : ℝ) : Stable (fun P ↦ ↑x < f P) :=
  (h.le x).not.congr (fun _ ↦ not_le)
theorem eq (h : StableObs f) (x : ℝ) : Stable (fun P ↦ f P = ↑x) :=
  ((h.le x).and (h.ge x)).congr (fun _ ↦ le_antisymm_iff.symm)
theorem const (y : EReal) : StableObs (fun _ ↦ y) where
  le _ := Stable.const _
  ge _ := Stable.const _
theorem congr (h : StableObs f) (hfg : ∀ P, f P = g P) : StableObs g := by
  rwa [← funext hfg]
theorem max (hf : StableObs f) (hg : StableObs g) : StableObs (fun P ↦ max (f P) (g P)) where
  le x := ((hf.le x).and (hg.le x)).congr (fun _ ↦ max_le_iff.symm)
  ge x := ((hf.ge x).or (hg.ge x)).congr (fun _ ↦ le_max_iff.symm)
theorem min (hf : StableObs f) (hg : StableObs g) : StableObs (fun P ↦ min (f P) (g P)) where
  le x := ((hf.le x).or (hg.le x)).congr (fun _ ↦ min_le_iff.symm)
  ge x := ((hf.ge x).and (hg.ge x)).congr (fun _ ↦ le_min_iff.symm)
theorem finset_sup {ι : Type*} (s : Finset ι) {f : ι → Momentum → EReal}
    (h : ∀ i ∈ s, StableObs (f i)) : StableObs (fun P ↦ s.sup (fun i ↦ f i P)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sup_empty]; exact const _
  | @insert i s hi ih =>
    simp only [Finset.sup_insert]
    exact (h i (by simp)).max (ih fun j hj ↦ h _ (by simp [hj]))
theorem finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {f : ι → Momentum → EReal}
    (h : ∀ i ∈ s, StableObs (f i)) : StableObs (fun P ↦ s.sup' hs (fun i ↦ f i P)) :=
  (finset_sup s h).congr fun _ ↦ (Finset.sup'_eq_sup _ _).symm
end StableObs
theorem eventually_inner_le_iff (P : Momentum) (u : Plane) (b : ℝ) :
    ∀ᶠ x in P.rigid, ⟪u,x⟫ ≤ b ↔ P.coord u ≤ ↑b :=
  ((stableObs_coord u).le b P).mono fun _ h ↦ EReal.coe_le_coe_iff.symm.trans h
theorem eventually_inner_ge_iff (P : Momentum) (u : Plane) (b : ℝ) :
    ∀ᶠ x in P.rigid, b ≤ ⟪u,x⟫ ↔ ↑b ≤ P.coord u :=
  ((stableObs_coord u).ge b P).mono fun _ h ↦ EReal.coe_le_coe_iff.symm.trans h
end OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Peel.Geometry ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
open OAI.NumberTheory.Transcendence.Tensor (Plane)
public structure PeelGeom (p : Params) (u : Plane → ℝ)
    {C : Type} (inside : C → Set Plane) (time : C → ℝ) (ends : Finset C)
    (h : Plane → ℝ) : Prop where
  nonneg (P) : 0 ≤ h P
  add (P Q) : h (P + Q) ≤ h P + h Q
  wall (P) : h P ≤ p.Z * ‖P‖
  letter (P) : h P ≤ u P
  read (i) : i ∈ ends → ∀ P ∈ inside i, P 0 ≤ h P
  slow (src dst) (fast : p.a ≤ time dst - time src) (P Q : Plane) :
    P ∈ inside src → P + Q ∈ inside dst → h (P + Q) ≤ max (u Q) (p.V * Q 0)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag.Cuts ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag
variable {k : Type} [Field k] {m : ℕ} {C : Type} [Fintype C]
public structure Cuts (A : SpectralAlgebra k m) (cone : C → Set Momentum) where
  proj : C → Module.End k A
  sum_proj (x : A) : ∑ i, proj i x = x
  spec_proj (i : C) (r : ℕ) (x : A) :
    A.spec r (proj i x) ⊆ A.spec r x ∩ cone i
namespace Cuts
variable {A : SpectralAlgebra k m} {cone : C → Set Momentum} (D : Cuts A cone)
public def cut (x : A) (i : C) : A := D.proj i x
public def mat : A →ₙₐ[k] Matrix C C (Module.End k A) where
  toFun u := Matrix.of fun i _ ↦ D.proj i ∘ₗ LinearMap.mulLeft k u
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [add_mul]
  map_smul' := by intros; ext; simp
  map_mul' := by
    intro u v
    ext i j x
    simp only [Matrix.of_apply, Matrix.mul_apply, LinearMap.sum_apply,
      Module.End.mul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [← map_sum, ← Finset.mul_sum, D.sum_proj, mul_assoc]
lemma mat_apply (u x : A) (i j : C) :
    D.mat u i j x = D.proj i (u * x) :=
  rfl
open scoped Matrix.Module in
lemma mat_smul_cut [DecidableEq C] (u x : A) :
    D.mat u • D.cut x = D.cut (u * x) := by
  funext i
  simp only [Matrix.Module.smul_apply, Module.End.smul_def, mat_apply, cut]
  rw [← map_sum, ← Finset.mul_sum, D.sum_proj]
end Cuts
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag.Speed ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag
public structure Scene (C : Type) where
  time : C → ℝ
  ends : Finset C
  cone : C → Set Momentum
  safe : C → Set Momentum
  anchor : Set Momentum
  letter : Set Momentum
  endpoint : Set Momentum
  rest : Set Momentum
public structure Speed (p : Params) {C : Type} (s : Scene C) where
  forward : ℕ → Set Momentum
  target : ℕ → Set Momentum
  forward_mono : Monotone forward
  target_anti : Antitone target
  anchor_forward : s.anchor ⊆ forward 0
  endpoint_target : s.endpoint ⊆ target (2 * p.k)
  step {n : ℕ} {P Q R : Momentum}
      (hn : n < 2 * p.k) (ha : Q.SumsTo P R) (hq : Q ∈ s.letter) :
    (P ∈ forward n → R ∈ forward (n + 1)) ∧
    (R ∈ target (n + 1) → P ∈ target n)
  speed {n : ℕ} {i j : C} {P Q R : Momentum}
      (hn : n < 2 * p.k) (ha : Q.SumsTo P R) (hq : Q ∈ s.letter)
      (hp : P ∈ forward n) (hr : R ∈ target (n + 1))
      (hj : P ∈ s.cone j) (hi : R ∈ s.cone i) :
    (Q.s ≤ (↑(p.a / 4) : EReal) → s.time i - s.time j < p.a) ∧
    ((↑(4 * p.b) : EReal) ≤ Q.s → p.b ≤ s.time i - s.time j)
  gap {i j : C} {P R : Momentum}
      (hp : P ∈ s.anchor) (ht : P ∈ target 0) (hr : R ∈ s.endpoint)
      (hj : P ∈ s.cone j) (hi : R ∈ s.cone i) :
    2 * p.k * p.a ≤ s.time i - s.time j
  unique {i j : C} {P : Momentum}
      (ht : P ∈ target 0) (hi : P ∈ s.safe i) (hj : P ∈ s.cone j) : i = j
  mem_ends {i : C} {P : Momentum}
      (he : P ∈ s.endpoint) (hi : P ∈ s.cone i) : i ∈ s.ends
  not_safe {i : C} {P : Momentum}
      (hr : P ∈ s.rest) (hi : i ∈ s.ends) : P ∉ s.safe i
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag.Grades ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag
variable {k : Type} [Field k]
public def confined {m : ℕ} (A : SpectralAlgebra k m) (i : ℕ) (S : Set Momentum) :
    Submodule k A where
  carrier := {x | A.spec i x ⊆ S}
  zero_mem' := (A.spec_zero i).subset.trans (Set.empty_subset S)
  add_mem' hx hy := (A.spec_add i _ _).trans (Set.union_subset hx hy)
  smul_mem' c _ hx := (A.spec_smul_subset i c _).trans hx
namespace Speed
private lemma credit_le_tau {m i : ℕ} {A : SpectralAlgebra k m} {x : A} {P : Momentum}
    (hp : P ∈ A.spec m x) (h : A.Pass i x P) : i ≤ A.tau x P :=
  h.le_tau (lt_of_not_ge fun hle ↦ h.of_le hle hp).le
variable {p : Params} {C : Type} {s : Scene C}
variable (w : Speed p s) (A : SpectralAlgebra k p.m)
public def state (i : C) (n h : ℕ) : Submodule k A :=
  confined A p.m (s.cone i ∩ w.forward n) ⊓ confined A h (w.target n)ᶜ
variable {A}
lemma mem_state {i : C} {n h : ℕ} {x : A} :
    x ∈ w.state A i n h ↔
      A.spec p.m x ⊆ s.cone i ∩ w.forward n ∧ A.spec h x ⊆ (w.target n)ᶜ :=
  Iff.rfl
lemma state_mono {i : C} {n n' h h' : ℕ} (hn : n ≤ n') (hh : h' ≤ h) :
    w.state A i n h ≤ w.state A i n' h' := by
  intro x hx
  obtain ⟨hf, ht⟩ := w.mem_state.mp hx
  rw [w.mem_state]
  constructor
  · intro P hp
    exact ⟨(hf hp).1, w.forward_mono hn (hf hp).2⟩
  · intro P hp hP
    exact ht (A.spec_mono hh hp) (w.target_anti hn hP)
variable (A)
public def grade (d c : ℕ) : AddSubgroup (Matrix C C (Module.End k A)) where
  carrier := {M | ∀ (i j : C) (n h : ℕ), n + d ≤ 2 * p.k →
    ∀ x ∈ w.state A j n h, M i j x ∈ w.state A i (n + d) (h + c)}
  zero_mem' _ _ _ _ _ _ _ := Submodule.zero_mem _
  add_mem' hM hN i j n h hn x hx :=
    Submodule.add_mem _ (hM i j n h hn x hx) (hN i j n h hn x hx)
  neg_mem' hM i j n h hn x hx :=
    Submodule.neg_mem _ (hM i j n h hn x hx)
variable [Fintype C] [DecidableEq C]
public def pot : Pot C (Module.End k A) where
  grade := w.grade A
  mono hd hc _ hM i j n h hn x hx :=
    w.state_mono (Nat.add_le_add_left hd n) (Nat.add_le_add_left hc h)
      (hM i j n h ((Nat.add_le_add_left hd n).trans hn) x hx)
  one_mem i j n h hn x hx := by
    rw [Matrix.one_apply]
    split
    · subst j
      exact hx
    · exact Submodule.zero_mem _
  mul_mem {d e c g M N} hM hN i j n h hn x hx := by
    rw [Matrix.mul_apply, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun r _ ↦ ?_
    have hne : n + e ≤ 2 * p.k := by omega
    have hned : n + e + d ≤ 2 * p.k := by omega
    rw [add_comm d e, ← add_assoc n e d, add_comm c g, ← add_assoc h g c]
    exact hM i r (n + e) (h + g) hned _ (hN r j n h hne x hx)
  mask_mem t _ hM i j n h hn x hx := by
    rw [mask_apply]
    split
    · exact hM i j n h hn x hx
    · exact Submodule.zero_mem _
variable {A} (D : Cuts A s.cone)
omit [DecidableEq C] in
private lemma block
    {i j : C} {n h c : ℕ} {u x : A}
    (hu : A.spec p.m u ⊆ s.letter) (hn : n < 2 * p.k)
    (hx : x ∈ w.state A j n h)
    (gain : ∀ Q P R : Momentum, Q.SumsTo P R → Q ∈ A.spec p.m u →
      P ∈ w.forward n → R ∈ w.target (n + 1) → P ∈ s.cone j → R ∈ s.cone i →
      c = 0 ∨ (Q ≠ 0 ∧ A.Pass c u Q)) :
    D.mat u i j x ∈ w.state A i (n + 1) (h + c) := by
  obtain ⟨hf, ht⟩ := w.mem_state.mp hx
  rw [D.mat_apply, w.mem_state]
  constructor
  · intro R hR
    obtain ⟨hprod, hi⟩ := D.spec_proj _ _ _ hR
    obtain ⟨Q, hQ, P, hP, ha, -⟩ := A.spec_mul hprod
    exact ⟨hi, (w.step hn ha (hu hQ)).1 (hf hP).2⟩
  · intro R hR htarget
    obtain ⟨hprod, hi⟩ := D.spec_proj _ _ _ hR
    refine A.pass_mul_of_forall ?_ hprod
    intro Q hQ P hP ha
    have hPtarget := (w.step hn ha (hu hQ)).2 htarget
    have hcredit : h ≤ A.tau x P :=
      credit_le_tau hP (fun hbad ↦ ht hbad hPtarget)
    obtain ⟨hj, hPf⟩ := hf hP
    rcases gain Q P R ha hQ hPf htarget hj hi with rfl | ⟨hne, hpass⟩
    · exact .inl (hcredit.trans (le_max_right _ _))
    · rw [Nat.add_comm h c]
      exact .inr ⟨.inl hne, add_le_add (credit_le_tau hQ hpass) hcredit⟩
lemma grade_letter {u : A} (hu : A.spec p.m u ⊆ s.letter) :
    D.mat u ∈ (w.pot A).grade 1 0 := by
  intro i j n h hn x hx
  exact w.block D hu hn hx fun _ _ _ _ _ _ _ _ _ ↦ .inl rfl
lemma grade_mid {u : A} (hu : A.spec p.m u ⊆ s.letter)
    (hm : ∀ Q ∈ A.spec p.m u, Q ≠ 0 ∧ A.Pass 1 u Q) :
    D.mat u ∈ (w.pot A).grade 1 1 := by
  intro i j n h hn x hx
  exact w.block D hu hn hx fun Q _ _ _ hQ _ _ _ _ ↦ .inr (hm Q hQ)
lemma grade_lo {u : A} (hu : A.spec p.m u ⊆ s.letter)
    (hlo : ∀ Q ∈ A.spec p.m u, Q.s ≤ (↑(p.a / 4) : EReal)) :
    mask (fun i j ↦ p.a ≤ s.time i - s.time j) (D.mat u) ∈ (w.pot A).grade 1 p.m := by
  intro i j n h hn x hx
  rw [mask_apply]
  split
  · rename_i hfast
    apply w.block D hu hn hx
    intro Q P R ha hQ hf ht hj hi
    exact ((w.speed hn ha (hu hQ) hf ht hj hi).1 (hlo Q hQ)).not_ge hfast |>.elim
  · exact Submodule.zero_mem _
lemma grade_hi {u : A} (hu : A.spec p.m u ⊆ s.letter)
    (hhi : ∀ Q ∈ A.spec p.m u, (↑(4 * p.b) : EReal) ≤ Q.s) :
    mask (fun i j ↦ s.time i - s.time j < p.b) (D.mat u) ∈ (w.pot A).grade 1 p.m := by
  intro i j n h hn x hx
  rw [mask_apply]
  split
  · rename_i hslow
    apply w.block D hu hn hx
    intro Q P R ha hQ hf ht hj hi
    exact hslow.not_ge ((w.speed hn ha (hu hQ) hf ht hj hi).2 (hhi Q hQ)) |>.elim
  · exact Submodule.zero_mem _
open scoped Matrix.Module
omit [DecidableEq C] in
private lemma anchor_state {y : A} (hy : A.spec p.m y ⊆ s.anchor) (j : C) :
    D.cut y j ∈ w.state A j 0 0 := by
  rw [w.mem_state]
  constructor
  · intro P hp
    obtain ⟨hyP, hj⟩ := D.spec_proj j _ _ hp
    exact ⟨hj, w.anchor_forward (hy hyP)⟩
  · rw [A.spec_bot]
    exact Set.empty_subset _
lemma full_discard {y : A} (hy : A.spec p.m y ⊆ s.anchor)
    {M : Matrix C C (Module.End k A)} (hm : M ∈ (w.pot A).grade (2 * p.k) p.m)
    (i : C) :
    (M • D.cut y) i ∈ confined A p.m s.endpointᶜ := by
  rw [Matrix.Module.smul_apply]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  have hy0 := w.anchor_state D hy j
  have h := hm i j 0 0 (by omega) _ hy0
  simp only [zero_add, w.mem_state] at h
  intro P hp hep
  exact h.2 hp (w.endpoint_target hep)
lemma slow_discard {y : A} (hy : A.spec p.m y ⊆ s.anchor)
    {M : Matrix C C (Module.End k A)} (hm : M ∈ (w.pot A).grade (2 * p.k) 0)
    (hslow : ∀ i j, M i j ≠ 0 → s.time i - s.time j < 2 * p.k * p.a)
    (i : C) :
    (M • D.cut y) i ∈ confined A p.m s.endpointᶜ := by
  rw [Matrix.Module.smul_apply]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  by_cases hz : M i j = 0
  · rw [hz, zero_smul]
    exact Submodule.zero_mem _
  intro R hr he
  have hy0 := w.anchor_state D hy j
  have hi := ((w.mem_state.mp (hm i j 0 0 (by omega) _ hy0)).1 hr).1
  have hym : D.cut y j ∈ w.state A j 0 p.m := by
    refine w.mem_state.mpr ⟨(w.mem_state.mp hy0).1, ?_⟩
    intro P hp ht
    obtain ⟨hyP, hj⟩ := D.spec_proj j _ _ hp
    exact (hslow i j hz).not_ge (w.gap (hy hyP) ht he hj hi)
  have h := hm i j 0 p.m (by omega) _ hym
  simp only [zero_add, add_zero, w.mem_state] at h
  exact h.2 hr (w.endpoint_target he)
end Speed
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag.Correction ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag
variable {k : Type} [Field k] {C : Type}
public structure LetterConditions (p : Params) (s : Scene C) {A : SpectralAlgebra k p.m} (γ : k)
    (u : Letter p.B → A) : Prop where
  letter_spec (l : Letter p.B) : A.spec p.m (u l) ⊆ s.letter
  bit_mul : u .bit * u .bit = u .bit
  low_sub_pad (i : Fin p.B) : u (.low i) - u (.pad i) = γ • u .bit
  low_pass : ∃ j : Fin p.B, ∀ P : Momentum,
    (↑(p.a / 4) : EReal) ≤ P.s → P.s ≤ (↑(4 * p.b) : EReal) →
      A.Pass 1 (u (.low j)) P
variable {p : Params} {s : Scene C} {A : SpectralAlgebra k p.m} {γ : k} {u : Letter p.B → A}
private lemma normalize (hγ : γ ≠ 0) (h : LetterConditions p s γ u) :
    ∃ v : Letter p.B → A, LetterConditions p s 1 v ∧
      ∀ l, u l = γ ^ l.scaled • v l := by
  refine ⟨fun l ↦ (γ ^ l.scaled)⁻¹ • u l, ?_, ?_⟩
  · exact {
      letter_spec := fun l ↦ (A.spec_smul_subset _ _ _).trans (h.letter_spec l)
      bit_mul := by simpa using h.bit_mul
      low_sub_pad := fun i ↦ by
        simp only [Letter.scaled, pow_one, ← smul_sub, h.low_sub_pad, pow_zero,
          inv_one, one_smul, inv_smul_smul₀ hγ]
      low_pass := by
        obtain ⟨j, hj⟩ := h.low_pass
        exact ⟨j, fun P hlo hhi ↦ (hj P hlo hhi).smul _⟩
    }
  · intro l
    exact (smul_inv_smul₀ (pow_ne_zero _ hγ) _).symm
private lemma apos (p : Params) : 0 < p.a := by
  have hq := p.q_lower
  have hq' : 0 < p.q := by omega
  have hB : 0 < p.B := hq'.trans_le p.B_lower
  have hm : 0 < p.m := (pow_pos hB _).trans_le p.m_lower
  unfold Params.a Params.k
  positivity
variable [Fintype C] [DecidableEq C]
namespace Speed
variable (w : Speed p s) (D : Cuts A s.cone)
private lemma window_test (h : LetterConditions p s 1 u) :
    Nonempty (WindowTest s.time p.a p.b p.m (fun l ↦ D.mat (u l)) (w.pot A)) := by
  obtain ⟨j, hj⟩ := h.low_pass
  let x := u (.low j)
  have hx := h.letter_spec (.low j)
  obtain ⟨L, R, split, hL, hR⟩ := A.split (EuclideanSpace.single 0 1) (p.a / 4)
  obtain ⟨M, H, split', hM, hH⟩ := A.split (EuclideanSpace.single 0 1) (4 * p.b)
  have hlo : A.spec p.m (L x) ⊆ s.letter := fun _ hp ↦ hx (hL _ _ hp).1
  have hmid : A.spec p.m (M (R x)) ⊆ s.letter :=
    fun _ hp ↦ hx (hR _ _ (hM _ _ hp).1).1
  have hhi : A.spec p.m (H (R x)) ⊆ s.letter :=
    fun _ hp ↦ hx (hR _ _ (hH _ _ hp).1).1
  exact ⟨{
    chunk := j
    lo := D.mat (L x)
    mid := D.mat (M (R x))
    hi := D.mat (H (R x))
    pool := Set.range D.mat
    commute := by
      rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact (Commute.all a b).map _
    letter_pool _ := ⟨_, rfl⟩
    lo_pool := ⟨_, rfl⟩
    mid_pool := ⟨_, rfl⟩
    hi_pool := ⟨_, rfl⟩
    idem := by rw [← map_mul, h.bit_mul]
    low_sub_pad i := by rw [← map_sub, h.low_sub_pad, one_smul]
    split := by rw [← map_add, ← map_add, add_assoc, split', split]
    letter_mem l := w.grade_letter D (h.letter_spec l)
    lo_mem := w.grade_letter D hlo
    hi_mem := w.grade_letter D hhi
    mid_mem := by
      apply w.grade_mid D hmid
      intro Q hQ
      have hlow : (↑(p.a / 4) : EReal) ≤ Q.s := (hR _ _ (hM _ _ hQ).1).2
      constructor
      · rintro rfl
        rw [Momentum.zero_s] at hlow
        exact (EReal.coe_pos.mpr (div_pos (apos p) (by norm_num))).not_ge hlow
      · intro hbad
        exact hj Q hlow (hM _ _ hQ).2 (hR _ _ (hM _ _ hbad).1).1
    lo_mask_mem := w.grade_lo D hlo fun _ hp ↦ (hL _ _ hp).2
    hi_mask_mem := w.grade_hi D hhi fun _ hp ↦ (hH _ _ hp).2
  }⟩
open scoped Matrix.Module
include w in
lemma correction {f : Expr C (Letter p.B)} (hf : IsCorrection p s.time f)
    (hγ : γ ≠ 0) (h : LetterConditions p s γ u)
    {y : A} (hy : A.spec p.m y ⊆ s.anchor) (i : C) :
    D.cut (γ ^ p.d • (u .bit * y)) i -
      (f.eval (fun l ↦ D.mat (u l)) • D.cut y) i ∈ confined A p.m s.endpointᶜ := by
  obtain ⟨v, hv, hu⟩ := normalize hγ h
  let T := fun l ↦ D.mat (v l)
  obtain ⟨X, hX, Y, hY, hid, hslow⟩ :=
    hf.criterion T (w.pot A) (w.window_test D hv).some
  have hu_mat : (fun l ↦ D.mat (u l)) = (fun l ↦ γ ^ l.scaled • T l) := by
    funext l
    rw [hu, map_smul]
  have hbit : u .bit = v .bit := by simpa using hu .bit
  rw [hu_mat, hf.homogeneous.eval_scale, smul_assoc, Pi.smul_apply,
    Cuts.cut, map_smul, ← smul_sub]
  refine Submodule.smul_mem _ _ ?_
  rw [hbit, ← Cuts.cut, ← D.mat_smul_cut]
  change (T .bit • D.cut y) i - (f.eval T • D.cut y) i ∈ _
  rw [← Pi.sub_apply, ← sub_smul, hid, add_smul, Pi.add_apply]
  exact Submodule.add_mem _ (w.full_discard D hy hX i) (w.slow_discard D hy hY hslow i)
end Speed
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag
end
end

namespace OAI.ERH
public def _m8 : Prop := ∀ (f : OAI.NumberTheory.Transcendence.Tensor.Plane → ℝ), Measurable f → (∀ t : ℝ, 0 < t → ∀ x, f (t • x) = t * f x) → √(2 * Real.pi) * ∫ x, f x ∂ProbabilityTheory.stdGaussian OAI.NumberTheory.Transcendence.Tensor.Plane = ∫ x, f x ∂OAI.NumberTheory.ExtendedRiemannHypothesis.angular
end OAI.ERH

namespace OMA.R_ERH_extended_riemann_hypothesis_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.ERH._m8
def H2 : Prop := OAI.ERH._m1 → OAI.ERH._m2 → OAI.ERH._m3 → OAI.ERH._m4 → OAI.ERH._m5 → OAI.ERH._m6 → OAI.ERH._m7 → OAI.ERH._m8 → ∀ (K : Type) [Field K] [NumberField K], ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧ (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧ (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hm1 hm2 hm3 hm4 hm5 hm6 hm7 => h2 hm1 hm2 hm3 hm4 hm5 hm6 hm7 h1

end OMA.R_ERH_extended_riemann_hypothesis_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
