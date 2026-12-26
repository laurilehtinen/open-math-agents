import OMAReductions.R_RiemannZetaValues_irrational_odd_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.MesoSpec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Codec
public def port : Codec Port := Codec.fin 4
public def env {α : Type} (c : Codec α) : Codec (Env α) :=
  (c.prod (Codec.pi fun _ => c.prod port)).equiv Env.equiv
variable {σ α β : Type} {c : Codec α} {w k : ℕ} {S : Signals σ} {z : σ → Env α}
@[simp] theorem len_port : port.len = 2 := by
  change Nat.card (Fin (Nat.clog 2 4)) = _
  rw [Nat.card_fin]
  decide
theorem fast_port : port.Fast w 3 := by
  simpa using Codec.fast_short (c := port) (w := w) (by rw [len_port]; omega)
theorem easy_env_iff :
    c.env.Easy w S k z ↔ c.Easy w S k (fun x => (z x).self) ∧
      ∀ i, (c.prod port).Easy w S k (fun x => (z x).nbr i) := by
  rw [env, easy_equiv_iff, easy_prod_iff, easy_pi_iff]
  rfl
theorem Easy.self (h : c.env.Easy w S k z) :
    c.Easy w S k (fun x => (z x).self) :=
  (easy_env_iff.mp h).1
theorem Easy.nbr (h : c.env.Easy w S k z) (i : Port) :
    (c.prod port).Easy w S k (fun x => (z x).nbr i) :=
  (easy_env_iff.mp h).2 i
theorem Fast.env (h : c.Fast w k) :
    c.env.Fast w (5*k+24) :=
  ((h.prod (.pi fun _ => h.prod fast_port)).equiv Env.equiv).mono (by rw [Nat.card_fin]; omega)
@[simp] theorem len_env : c.env.len = c.len + 4 * (c.len + 2) := by
  simp [env, len_pi]
end Codec
namespace Scale
public abbrev mesoNames (s : Scale) := 2 ^ s.B (10^20)
public abbrev mesoShrink (s : Scale) := s.B (2*gap)
public abbrev mesoSize (s : Scale) := s.B (10^950)
public abbrev mesoBudget (s : Scale) := s.B (10^100)
public abbrev mesoWidth (s : Scale) := s.B 1000
end Scale
public structure MesoScheme (s : Scale)
    extends SepScheme s.mesoNames s.mesoShrink s.mesoSize where
  codec : Codec alphabet
  fast : codec.Fast s.mesoWidth s.mesoBudget
  key_easy : (Codec.fin s.mesoNames).Easy s.mesoWidth codec.src s.mesoBudget key
  test_easy : Test s.mesoWidth (((Codec.fin s.mesoNames).prod codec).env.src) s.mesoBudget test
public class HasMeso : Prop where
  scheme (s : Scale) : Nonempty (MesoScheme s)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchNetwork ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
public structure Network (V : Type) where
  graph : Map V
  rule : V → LocalRule
public abbrev Signal := ℕ × ℕ
namespace Network
variable {V W : Type}
public abbrev States (A : Network V) := ∀ v, (A.rule v).state
public abbrev msg (A : Network V) : A.States → Dart V → Signal := LocalRule.messages A.rule
public def weight (A : Network V) (s : A.States) : ℤ := ∏ᶠ v, (A.rule v).wt (s v)
public structure Legal (A : Network V) (l : List (Dart V)) (s : A.States)
    (x : List Signal) : Prop where
  flip (d) (hd : d ∉ l) : A.msg s (A.graph.flip d) = (A.msg s d).swap
  boundary : l.map (A.msg s) = x
open Classical in
public def eval (A : Network V) (l : List (Dart V)) (x : List Signal) : ℤ :=
  ∑ᶠ s, if A.Legal l s x then A.weight s else 0
public structure Good (A : Network V) (l : List (Dart V)) : Prop where
  nodup : l.Nodup
  stub (d) (hd : d ∈ l) : A.graph.flip d = d
  disk : A.graph.Disk l
  preconn : A.graph.Preconn
public abbrev left : Dart V → Dart (V ⊕ W) := onDart Sum.inl
public abbrev right : Dart W → Dart (V ⊕ W) := onDart Sum.inr
theorem left_inj : Function.Injective (left (V := V) (W := W)) := by
  rintro ⟨_, _⟩ ⟨_, _⟩
  simp [left, onDart]
theorem right_inj : Function.Injective (right (V := V) (W := W)) := by
  rintro ⟨_, _⟩ ⟨_, _⟩
  simp [right, onDart]
public structure Joint (A : Network V) (B : Network W) (l : List (Dart V))
    (p : Dart V) (r : List (Dart V)) (q : Dart W) (t : List (Dart W)) : Prop where
  first : A.Good (l ++ p::r)
  second : B.Good (q::t)
namespace Joint
open Classical
variable {A : Network V} {B : Network W} {l r : List (Dart V)} {p : Dart V}
  {q : Dart W} {t : List (Dart W)} (J : Joint A B l p r q t)
public def legs (_ : Joint A B l p r q t) : List (Dart (V ⊕ W)) :=
  l.map left ++ t.map right ++ r.map left
public def swap (_ : Joint A B l p r q t) : Dart (V ⊕ W) → Dart (V ⊕ W)
  | (.inl v, i) => if (v,i) = p then right q else left (A.graph.flip (v,i))
  | (.inr w, i) => if (w,i) = q then left p else right (B.graph.flip (w,i))
theorem swap_left (d : Dart V) :
    J.swap (left d) = if d = p then right q else left (A.graph.flip d) := rfl
theorem swap_right (d : Dart W) :
    J.swap (right d) = if d = q then left p else right (B.graph.flip d) := rfl
theorem darts {P : Dart (V ⊕ W) → Prop}
    (h₁ : ∀ d, P (left d)) (h₂ : ∀ d, P (right d)) : ∀ d, P d
  | (.inl v,i) => h₁ (v,i)
  | (.inr w,i) => h₂ (w,i)
public def graft : Network (V ⊕ W) where
  rule := Sum.elim A.rule B.rule
  graph := ⟨J.swap, by
    apply darts
    · intro d
      by_cases h : d = p
      · simp [h, swap_left, swap_right]
      have h' : A.graph.flip d ≠ p := by
        rw [← J.first.stub p (by simp)]
        exact fun e => h (A.graph.involutive.injective e)
      simp [swap_left, h, h']
    · intro d
      by_cases h : d = q
      · simp [h, swap_right, swap_left]
      have h' : B.graph.flip d ≠ q := by
        rw [← J.second.stub q (by simp)]
        exact fun e => h (B.graph.involutive.injective e)
      simp [swap_right, h, h']⟩
theorem flip_left (d : Dart V) :
    J.graft.graph.flip (left d) = if d = p then right q else left (A.graph.flip d) := rfl
theorem flip_right (d : Dart W) :
    J.graft.graph.flip (right d) = if d = q then left p else right (B.graph.flip d) := rfl
theorem left_mem (d : Dart V) :
    left d ∈ J.legs ↔ d ∈ l ++ p::r ∧ d ≠ p := by
  have ne (e : Dart W) : right e ≠ left d := by simp [right,left,onDart]
  by_cases h : d = p
  · subst d
    obtain ⟨-, hr, hlr⟩ := List.nodup_append.mp J.first.nodup
    have hl : p ∉ l := fun he => hlr p he p List.mem_cons_self rfl
    simp [legs, left_inj.eq_iff, ne, hl, (List.nodup_cons.mp hr).1]
  simp [legs, left_inj.eq_iff, ne, h]
theorem right_mem (d : Dart W) :
    right d ∈ J.legs ↔ d ∈ q::t ∧ d ≠ q := by
  have ne (e : Dart V) : left e ≠ right d := by simp [right,left,onDart]
  by_cases h : d = q
  · subst d
    simp [legs, right_inj.eq_iff, ne, (List.nodup_cons.mp J.second.nodup).1]
  simp [legs, right_inj.eq_iff, ne, h]
theorem matches_iff {α : Type} (m : Dart (V ⊕ W) → α) {op : α → α}
    (hi : Function.Involutive op) :
    (∀ d, d ∉ J.legs → m (J.graft.graph.flip d) = op (m d)) ↔
      (∀ d, d ∉ l ++ p::r → m (left (A.graph.flip d)) = op (m (left d))) ∧
      (∀ d, d ∉ q::t → m (right (B.graph.flip d)) = op (m (right d))) ∧
      m (left p) = op (m (right q)) := by
  constructor
  · intro h
    refine ⟨fun d hd => ?_, fun d hd => ?_, ?_⟩
    · have ne : d ≠ p := by rintro rfl; simp at hd
      simpa [J.flip_left, ne] using h (left d) (fun he => hd ((J.left_mem _).mp he).1)
    · have ne : d ≠ q := by rintro rfl; simp at hd
      simpa [J.flip_right, ne] using h (right d) (fun he => hd ((J.right_mem _).mp he).1)
    · simpa [J.flip_right] using h (right q) (by simp [J.right_mem])
  · rintro ⟨hL,hR,h⟩
    apply darts
    · intro d hd
      rw [J.flip_left]
      split
      · subst d; rw [h, hi]
      · rename_i ne
        exact hL d (fun he => hd ((J.left_mem _).mpr ⟨he,ne⟩))
    · intro d hd
      rw [J.flip_right]
      split
      · subst d; exact h
      · rename_i ne
        exact hR d (fun he => hd ((J.right_mem _).mpr ⟨he,ne⟩))
theorem preconn : J.graft.graph.Preconn := by
  have h (x : V ⊕ W) : J.graft.graph.Reach (.inl p.1) x := by
    cases x with
    | inl v =>
      apply (J.first.preconn p.1 v).map
      intro d
      by_cases hd : d = p
      · subst d; rw [J.first.stub p (by simp)]; exact .refl _
      simpa only [J.flip_left, if_neg hd] using J.graft.graph.reach_flip (left d)
    | inr w =>
      have hp := J.graft.graph.reach_flip (left p)
      rw [J.flip_left, if_pos rfl] at hp
      refine hp.trans ((J.second.preconn q.1 w).map Sum.inr fun d => ?_)
      by_cases hd : d = q
      · subst d; rw [J.second.stub q (by simp)]; exact .refl _
      simpa only [J.flip_right, if_neg hd] using J.graft.graph.reach_flip (right d)
  exact fun x y => (h x).symm.trans (h y)
private theorem area_subst (a b c : List Map.Plane) {x y : Map.Plane} (hx : x = -y)
    (hc : (y::c).sum = 0) :
    Map.area (a ++ x::b) + Map.area (y::c) = Map.area (a ++ c ++ b) := by
  rw [List.sum_cons] at hc
  have e : c.sum = x := hx.symm ▸ eq_neg_of_add_eq_zero_right hc
  rw [Map.area_cons_closed _ _ hc, Map.area_append, Map.area_cons, List.append_assoc,
    Map.area_append, Map.area_append, List.sum_cons, List.sum_append, e]
  ac_rfl
theorem disk [Finite V] [Finite W] : J.graft.graph.Disk J.legs := by
  intro u hu
  obtain ⟨hL,hR,h⟩ := (J.matches_iff u neg_neg).mp hu.neg
  have hL' : A.graph.Flow (l ++ p::r) (u ∘ left) := ⟨fun v => hu.sum (.inl v), hL⟩
  have hR' : B.graph.Flow (q::t) (u ∘ right) := ⟨fun w => hu.sum (.inr w), hR⟩
  have eq : Map.totalArea u = Map.totalArea (u ∘ left) + Map.totalArea (u ∘ right) := by
    let := Fintype.ofFinite V
    let := Fintype.ofFinite W
    rw [Map.totalArea_eq, Map.totalArea_eq, Map.totalArea_eq, Fintype.sum_sum_type]
    rfl
  rw [eq, J.first.disk _ hL', J.second.disk _ hR']
  simp only [List.map_append, List.map_cons, List.map_map, legs]
  exact area_subst _ _ _ h <| hR'.boundary_sum J.second.nodup J.second.stub
theorem good [Finite V] [Finite W] : J.graft.Good J.legs where
  stub := by
    apply darts
    · intro d hd
      obtain ⟨h,ne⟩ := (J.left_mem d).mp hd
      rw [J.flip_left, if_neg ne, J.first.stub d h]
    · intro d hd
      obtain ⟨h,ne⟩ := (J.right_mem d).mp hd
      rw [J.flip_right, if_neg ne, J.second.stub d h]
  disk := J.disk
  preconn := J.preconn
  nodup := by
    obtain ⟨hl,hr,hd⟩ := List.nodup_append.mp J.first.nodup
    simp only [legs, List.nodup_append, List.mem_append, List.mem_map]
    refine ⟨⟨hl.map left_inj, (List.nodup_cons.mp J.second.nodup).2.map right_inj, ?_⟩,
      (List.nodup_cons.mp hr).2.map left_inj, ?_⟩
    · rintro _ ⟨_,_,rfl⟩ _ ⟨_,_,rfl⟩; simp [left,right,onDart]
    · rintro _ (⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩) _ ⟨b,hb,rfl⟩
      · exact fun e => hd a ha b (by simp [hb]) (left_inj e)
      · simp [left,right,onDart]
theorem small {w : ℕ} (ha : ∀ v, (A.rule v).Small w) (hb : ∀ v, (B.rule v).Small w) :
    ∀ v, (J.graft.rule v).Small w
  | .inl v => ha v
  | .inr v => hb v
public def split : J.graft.States ≃ A.States × B.States :=
  Equiv.sumPiEquivProdPi _
theorem msg_left (s) : J.graft.msg s ∘ left = A.msg (J.split s).1 := rfl
theorem msg_right (s) : J.graft.msg s ∘ right = B.msg (J.split s).2 := rfl
theorem weight_eq [Finite V] [Finite W] (s) :
    J.graft.weight s = A.weight (J.split s).1 * B.weight (J.split s).2 := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite W
  simp only [weight, finprod_eq_prod_of_fintype, Fintype.prod_sum_type]
  rfl
theorem legal_iff (s) {x y : List Signal} (hx : x.length = l.length)
    (hy : y.length = t.length) (z : List Signal) :
    J.graft.Legal J.legs s (x ++ y ++ z) ↔
      A.Legal (l ++ p::r) (J.split s).1
        (x ++ (B.msg (J.split s).2 q).swap :: z) ∧
      B.Legal (q::t) (J.split s).2 (B.msg (J.split s).2 q :: y) := by
  have m := J.matches_iff (J.graft.msg s) Prod.swap_swap
  constructor
  · rintro ⟨hf,hb⟩
    obtain ⟨hL,hR,h⟩ := m.mp hf
    simp only [legs, List.map_append, List.map_map, msg_left, msg_right] at hb
    obtain ⟨hxy,rfl⟩ := List.append_inj hb (by simp [hx,hy])
    obtain ⟨rfl,rfl⟩ := List.append_inj hxy (by simp [hx])
    refine ⟨⟨hL, ?_⟩, ⟨hR, rfl⟩⟩
    rw [List.map_append, List.map_cons,
      show A.msg (J.split s).1 p = (B.msg (J.split s).2 q).swap from h]
  · rintro ⟨⟨hL,hb⟩,⟨hR,hb'⟩⟩
    rw [List.map_append, List.map_cons] at hb
    obtain ⟨rfl,hpz⟩ := List.append_inj hb (by simp [hx])
    obtain ⟨h,rfl⟩ := List.cons.inj hpz
    obtain ⟨_,rfl⟩ := List.cons.inj hb'
    exact ⟨m.mpr ⟨hL,hR,h⟩, by simp [legs, msg_left, msg_right]⟩
theorem eval_graft [Finite V] [Finite W] {I : Type} [Fintype I]
    (label : I → Signal) (inj : Function.Injective label)
    (hb : ∀ s, B.msg s q ∈ Set.range label)
    {x y : List Signal} (hx : x.length = l.length) (hy : y.length = t.length)
    (z : List Signal) :
    J.graft.eval J.legs (x ++ y ++ z) =
      ∑ i, A.eval (l ++ p::r) (x ++ (label i).swap :: z) *
        B.eval (q::t) (label i :: y) := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite W
  let := Fintype.ofFinite A.States
  let := Fintype.ofFinite B.States
  let := Fintype.ofFinite J.graft.States
  simp only [eval, finsum_eq_sum_of_fintype, Fintype.sum_mul_sum]
  simp only [← Fintype.sum_prod_type']
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Fintype.sum_equiv J.split
  intro s
  obtain ⟨i,hi⟩ := hb (J.split s).2
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp only [hi, J.legal_iff s hx hy z, J.weight_eq]
    rw [ite_mul, zero_mul, mul_ite, mul_zero, ← ite_and]
  · intro j _ hj
    rw [if_neg (show ¬ B.Legal (q::t) (J.split s).2 (label j :: y) from ?_), mul_zero]
    intro h
    exact hj (inj ((List.cons.inj h.boundary).1.symm.trans hi.symm))
end Joint
variable (A : Network V)
public def rename (e : V ≃ W) : Network W :=
  ⟨A.graph.rename e, A.rule ∘ e.symm⟩
theorem good_rename (e : V ≃ W) {l} (h : A.Good l) :
    (A.rename e).Good (l.map (onDart e)) where
  nodup := h.nodup.map (e.prodCongr (Equiv.refl Port)).injective
  stub d hd := by
    obtain ⟨d,hmem,rfl⟩ := List.mem_map.mp hd
    exact (A.graph.rename_flip_apply e d).trans (congrArg _ (h.stub d hmem))
  disk := h.disk.rename e
  preconn := h.preconn.rename e
theorem eval_rename [Finite V] [Finite W] (e : V ≃ W) (l) (x) :
    (A.rename e).eval (l.map (onDart e)) x = A.eval l x := by
  classical
  let B := A.rename e
  let f : Dart V ≃ Dart W := e.prodCongr (Equiv.refl Port)
  let σ : A.States ≃ B.States := Equiv.piCongrLeft' _ e
  let := Fintype.ofFinite V
  let := Fintype.ofFinite W
  let := Fintype.ofFinite A.States
  let := Fintype.ofFinite B.States
  change B.eval (l.map f) x = _
  simp only [eval, finsum_eq_sum_of_fintype]
  symm
  apply Fintype.sum_equiv σ
  intro s
  have eq (d : Dart V) : B.msg (σ s) (f d) = A.msg s d := by
    change A.msg s (f.symm (f d)) = _
    rw [f.symm_apply_apply]
  have boundary : (l.map f).map (B.msg (σ s)) = l.map (A.msg s) := by
    rw [List.map_map, show B.msg (σ s) ∘ f = A.msg s from funext eq]
  have flip (d) : B.graph.flip (f d) = f (A.graph.flip d) := A.graph.rename_flip_apply e d
  apply if_congr
  · constructor
    · intro h
      refine ⟨fun d hd => ?_, boundary.trans h.boundary⟩
      obtain ⟨d,rfl⟩ := f.surjective d
      rw [flip, eq, eq]
      exact h.flip d fun h' => hd (List.mem_map_of_mem h')
    · intro h
      refine ⟨fun d hd => ?_, boundary.symm.trans h.boundary⟩
      simpa only [flip, eq] using h.flip (f d) (by simp [hd])
  · simp only [weight, finprod_eq_prod_of_fintype]
    exact (e.symm.prod_comp _).symm
  · rfl
theorem eval_ofFn {s : ℕ} (legs : Fin s → Dart V) (x) :
    A.eval (List.ofFn legs) (List.ofFn x) = A.graph.partition A.rule legs x := by
  classical
  apply finsum_congr
  intro u
  apply if_congr _ rfl rfl
  have eq : (List.ofFn legs).map (A.msg u) = List.ofFn x ↔ ∀ i, A.msg u (legs i) = x i := by
    rw [List.map_ofFn, List.ofFn_inj, funext_iff]
    rfl
  exact ⟨fun h => ⟨fun d hd => h.flip d (by simpa using hd), eq.mp h.boundary⟩,
    fun h => ⟨fun d hd => h.flip d (by simpa using hd), eq.mpr h.leg⟩⟩
theorem to_piece [Finite V] {s w : ℕ} {l} (h : A.Good l) (hl : l.length = s)
    (hw : ∀ v, (A.rule v).Small w) (hn : Nat.card V ≤ 3*s) (z : ℤ) :
    ∃ t : Piece s, t.e = z ∧ (∀ v, (t.rule v).Small w) ∧
      ∀ x, t.eval x = A.eval l (List.ofFn x) := by
  let e := Finite.equivFin V
  have h' := A.good_rename e h
  have hs : (l.map (onDart e)).length = s := by simpa using hl
  cases hs
  rw [← List.ofFn_get (l.map (onDart e))] at h'
  refine ⟨⟨_, hn, _, (A.rename e).rule, _, List.nodup_ofFn.mp h'.nodup,
    fun i => h'.stub _ (List.mem_ofFn.mpr ⟨i,rfl⟩), h'.preconn, h'.disk, z⟩,
    rfl, fun v => hw _, fun x => ?_⟩
  exact ((A.rename e).eval_ofFn _ _).symm.trans <| by rw [List.ofFn_get, A.eval_rename]
end Network
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchDecoder ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open Crossing
public abbrev Msg (w : ℕ) := Label w × Label w
public abbrev Bdy (w s : ℕ) := Fin s → Msg w
variable {w s : ℕ}
public def send (a : Msg w) : Signal := (a.1, a.2)
public def encode (x : Bdy w s) : Fin s → Signal := send ∘ x
public def diag (i : Label w) : Signal := (i,i)
theorem send_inj : Function.Injective (@send w) := by
  rintro ⟨_,_⟩ ⟨_,_⟩
  simp [send, Fin.ext_iff]
theorem diag_inj : Function.Injective (@diag w) := fun _ _ e => Fin.ext (congrArg Prod.fst e)
@[simp] theorem diag_swap (i : Label w) : (diag i).swap = diag i := rfl
public def Fits (w : ℕ) (x : Signal) : Prop := x.1 < 2^w ∧ x.2 < 2^w
theorem Fits.mono {d} {x : Signal} (h : Fits d x) (hd : d ≤ w) : Fits w x :=
  let e := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  ⟨h.1.trans_le e, h.2.trans_le e⟩
theorem fits_diag (i : Label w) : Fits w (diag i) := ⟨i.isLt, i.isLt⟩
theorem fits_send (a : Msg w) : Fits w (send a) := ⟨a.1.isLt, a.2.isLt⟩
namespace Node
public def port (p : Port) : Dart Unit := ((),p)
public def legs (k : ℕ) : List (Dart Unit) := (List.ofFn port).take k
@[simp] theorem mem_legs {k : ℕ} (p : Port) : port p ∈ legs k ↔ p.val < k := by
  constructor
  · rintro h
    obtain ⟨i,hi,e⟩ := List.getElem_of_mem h
    simp only [legs, List.getElem_take, List.getElem_ofFn, port, Prod.mk.injEq,
      true_and] at e
    subst p
    simp [legs] at hi
    exact hi.1
  · intro h
    have hl : p.val < (legs k).length := by simp [legs, h, p.isLt]
    exact List.mem_iff_getElem.mpr ⟨p.val,hl,by simp only [legs, List.getElem_take, List.getElem_ofFn, Fin.eta]⟩
variable {α : Type} [Finite α] (f : α → List Signal) (g : α → ℤ)
public def box : Network Unit where
  graph := ⟨id, fun _ => rfl⟩
  rule _ := {
    state := α
    msg a p := (f a)[p.val]?.getD (0,0)
    wt := g
  }
theorem good {k : ℕ} (hk : k ≤ 4) : (box f g).Good (legs k) where
  preconn := by rintro ⟨⟩ ⟨⟩; exact Map.reach_refl _ _
  stub _ _ := rfl
  nodup := (List.nodup_ofFn.mpr (fun _ _ e => congrArg Prod.snd e :
    Function.Injective port)).sublist (List.take_sublist _ _)
  disk := by
    intro u hu
    rw [Map.totalArea, finsum_unique]
    suffices ∀ i, k ≤ i → i ≤ 4 →
        Map.area ((legs i).map u) = Map.area ((legs k).map u) from this 4 hk le_rfl
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ i hi ih =>
      intro hi'
      let p : Port := ⟨i,hi'⟩
      have hz := hu.zero (port p) (by simpa [p] using hi) rfl
      have e : legs (i+1) = legs i ++ [port p] := by
        rw [legs, List.take_add_one,
          List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hi'),
          List.getElem_ofFn]
        rfl
      rw [e, List.map_append, List.map_singleton, hz, Map.area_concat_zero]
      exact ih (by omega)
theorem small {b : ℕ} (hc : Nat.card α ≤ 2^b) (hf : ∀ a, ∀ x ∈ f a, Fits b x)
    (hg : ∀ a, |g a| ≤ 1) (v) : ((box f g).rule v).Small b := by
  have fit (a : α) (p : Port) : Fits b ((f a)[p.val]?.getD (0,0)) := by
    by_cases h : p.val < (f a).length
    · rw [List.getElem?_eq_getElem h]; exact hf a _ (List.getElem_mem h)
    · rw [List.getElem?_eq_none (by omega)]
      exact ⟨Nat.two_pow_pos b, Nat.two_pow_pos b⟩
  exact ⟨hc, fun a p => (fit a p).1, fun a p => (fit a p).2, hg⟩
theorem eval {k : ℕ} (hk : k ≤ 4) (hl : ∀ a, (f a).length = k)
    (hf : Function.Injective f) (a : α) :
    (box f g).eval (legs k) (f a) = g a := by
  let A := box f g
  have eq (s : A.States) : (legs k).map (A.msg s) = f (s ()) := by
    apply List.ext_getElem
    · rw [List.length_map, hl (s ()), legs, List.length_take, List.length_ofFn, min_eq_left hk]
    · intro i h h'
      simp only [List.getElem_map, legs, List.getElem_take, List.getElem_ofFn]
      change (f (s ()))[i]?.getD _ = _
      rw [List.getElem?_eq_getElem h']
      rfl
  let s : A.States := fun _ => a
  have legally : A.Legal (legs k) s (f a) := by
    refine ⟨?_, eq s⟩
    rintro ⟨⟨⟩,p⟩ hp
    have h : (f a).length ≤ p.val := by
      rw [hl]
      exact not_lt.mp (fun e => hp ((mem_legs p).mpr e))
    change (f a)[p.val]?.getD (0,0) = ((f a)[p.val]?.getD (0,0)).swap
    rw [List.getElem?_eq_none h]
    rfl
  change A.eval (legs k) (f a) = _
  rw [Network.eval, finsum_eq_single _ s]
  · rw [if_pos legally, Network.weight, finprod_unique]
    rfl
  · intro t ht
    exact if_neg (fun h => ht (funext fun | () => hf ((eq t).symm.trans h.boundary)))
end Node
variable {d : ℕ}
public def Decoder (l : List (Fin s)) (M : Bdy w s → Label d → ℤ) : Prop :=
  ∃ (V : Type) (_ : Finite V) (A : Network V) (p : Dart V) (t : List (Dart V)),
    A.Good (p::t) ∧
    (∀ v, (A.rule v).Small (3*d + 2*w)) ∧
    (∀ a, A.msg a p ∈ Set.range (@diag d)) ∧
    t.length = l.length ∧
    Nat.card V + 1 ≤ 2*l.length ∧
    ∀ x i, A.eval (p::t) (diag i :: l.map (encode x)) = M x i
namespace Decoder
open Node
open Network (left right)
theorem leaf (k : Fin s) (g : Msg w → Label d → ℤ) (hg : ∀ a i, |g a i| ≤ 1) :
    Decoder [k] (fun x i => g (x k) i) := by
  let f (p : Msg w × Label d) := [diag p.2, send p.1]
  have inj : Function.Injective f := by
    rintro ⟨_,_⟩ ⟨_,_⟩
    simp [f,diag_inj.eq_iff,send_inj.eq_iff]
    exact fun h h' => ⟨h',h⟩
  refine ⟨Unit, inferInstance, box f (Function.uncurry g), port 0, [port 1],
    good _ _ (by decide : 2 ≤ 4), small _ _ ?_ ?_ (fun _ => hg _ _),
    (fun a => ⟨(a ()).2,rfl⟩), rfl, by simp, fun x i => ?_⟩
  · rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro a b hb
    simp [f] at hb
    rcases hb with rfl|rfl
    · exact (fits_diag _).mono (by omega)
    · exact (fits_send _).mono (by omega)
  · exact eval _ _ (by decide : 2 ≤ 4) (fun _ => rfl) inj (x k,i)
variable {l r : List (Fin s)} {L R : Bdy w s → Label d → ℤ}
theorem fork (hL : Decoder l L) (hR : Decoder r R)
    (g : Label d → Label d → Label d → ℤ)
    (hg : ∀ i j k, |g i j k| ≤ 1) :
    Decoder (l ++ r) (fun x k => ∑ i, (∑ j, g i j k * R x j) * L x i) := by
  obtain ⟨V, _, A, p, t, ha, sa, ma, ht, hn, hL⟩ := hL
  obtain ⟨W, _, B, q, u, hb, sb, mb, hu, hn', hR⟩ := hR
  let f (a : Label d × Label d × Label d) := [diag a.1, diag a.2.1, diag a.2.2]
  have inj : Function.Injective f := by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩
    simp [f,diag_inj.eq_iff]
  let C := box f (fun a => g a.2.1 a.2.2 a.1)
  let J : C.Joint B [port 0, port 1] (port 2) [] q u :=
    ⟨good _ _ (by decide : 3 ≤ 4), hb⟩
  let r' := u.map (right (V := Unit)) ++ []
  let I : J.graft.Joint A [left (port 0)] (left (port 1)) r' p t := ⟨J.good,ha⟩
  have sc : ∀ v, (C.rule v).Small (3*d + 2*w) := by
    refine small _ _ ?_ ?_ (fun _ => hg _ _ _)
    · rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · intro a b hb
      simp [f] at hb
      rcases hb with rfl|rfl|rfl <;> exact (fits_diag _).mono (by omega)
  have legsEq : I.legs = left (left (port 0)) :: (t.map right ++ r'.map left) := by
    simp [Network.Joint.legs]
  refine ⟨_, inferInstance, I.graft, left (left (port 0)), t.map right ++ r'.map left,
    legsEq ▸ I.good, I.small (J.small sc sb) sa, ?_, by simp [r',ht,hu], ?_, ?_⟩
  · intro a
    exact ⟨(a (.inl (.inl ()))).1,rfl⟩
  · simp [Nat.card_sum]
    omega
  intro x k
  rw [← legsEq, List.map_append]
  change I.graft.eval I.legs ([diag k] ++ l.map _ ++ r.map _) = _
  rw [I.eval_graft diag diag_inj ma rfl (by simp [ht])]
  apply Finset.sum_congr rfl
  intro i _
  rw [hL, diag_swap]
  congr 1
  change J.graft.eval J.legs ([diag k, diag i] ++ r.map _) = _
  rw [← List.append_nil ([_,_] ++ _), J.eval_graft diag diag_inj mb rfl (by simp [hu])]
  apply Finset.sum_congr rfl
  intro j _
  rw [hR, diag_swap]
  congr 1
  exact eval _ _ (by decide : 3 ≤ 4) (fun _ => rfl) inj (k,i,j)
theorem finish (h : Decoder (List.ofFn id) L) (g : Label d → ℤ)
    (hg : ∀ i, |g i| ≤ 1) (z : ℤ) :
    ∃ t : Piece s, t.e = z ∧ (∀ v, (t.rule v).Small (3*d + 2*w)) ∧
      ∀ x : Bdy w s, t.eval (encode x) = ∑ i, g i * L x i := by
  obtain ⟨V, _, A, p, t, ha, sa, ma, ht, hn, hL⟩ := h
  simp only [List.length_ofFn, List.map_ofFn, Function.comp_id] at ht hn hL
  let f (i : Label d) := [diag i]
  let C := box f g
  let J : C.Joint A [] (port 0) [] p t := ⟨good _ _ (by decide : 1 ≤ 4), ha⟩
  have sc : ∀ v, (C.rule v).Small (3*d + 2*w) := by
    refine small _ _ ?_ ?_ hg
    · rw [Nat.card_fin]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · intro i b hb
      simp [f] at hb; subst b
      exact (fits_diag _).mono (by omega)
  have len : J.legs.length = s := by simp [Network.Joint.legs, ht]
  have size : Nat.card (Unit ⊕ V) ≤ 3*s := by simp [Nat.card_sum]; omega
  obtain ⟨u, hu, su, he⟩ := J.graft.to_piece J.good len (J.small sc sa) size z
  refine ⟨u,hu,su,fun x => ?_⟩
  rw [he, ← List.nil_append (List.ofFn _), ← List.append_nil ([] ++ _),
    J.eval_graft diag diag_inj ma rfl (by simp [ht])]
  apply Finset.sum_congr rfl
  intro i _
  rw [hL, diag_swap]
  congr 1
  exact eval _ _ (by decide : 1 ≤ 4) (fun _ => rfl)
    (fun _ _ e => diag_inj (List.cons.inj e).1) i
end Decoder
public def splice (l : List (Fin s)) (x y : Bdy w s) : Bdy w s :=
  fun i => if i ∈ l then x i else y i
lemma splice_append (l r : List (Fin s)) (x y z : Bdy w s) :
    splice l x (splice r y z) = splice (l ++ r) (splice l x y) z := by
  funext i
  by_cases h : i ∈ l <;> simp [splice,h]
lemma splice_comm {l r : List (Fin s)} (h : l.Disjoint r) (x y z : Bdy w s) :
    splice l x (splice r y z) = splice r y (splice l x z) := by
  funext i
  by_cases hi : i ∈ l
  · simp [splice,hi,show i ∉ r from h hi]
  · simp [splice,hi]
public def Spanned (τ : Bdy w s → ℤ) (d : ℕ) (l : List (Fin s)) : Prop :=
  ∃ rep : Label d → Bdy w s, ∀ x, ∃ c : Label d → ℤ,
    (∀ i, |c i| ≤ 1) ∧ ∀ z, τ (splice l x z) = ∑ i, τ (splice l (rep i) z) * c i
public def Thin (τ : Bdy w s → ℤ) (d : ℕ) (l : List (Fin s)) : Prop :=
  ∃ (rep : Label d → Bdy w s) (M : Bdy w s → Label d → ℤ),
    Decoder l M ∧ ∀ x z, τ (splice l x z) = ∑ i, τ (splice l (rep i) z) * M x i
variable {τ : Bdy w s → ℤ}
theorem Thin.leaf (k : Fin s) (h : Spanned τ d [k]) : Thin τ d [k] := by
  obtain ⟨rep,h⟩ := h
  choose g hg he using fun a => h (fun _ => a)
  refine ⟨rep, _, Decoder.leaf k g hg, fun x z => ?_⟩
  rw [show splice [k] x z = splice [k] (fun _ => x k) z by
    funext i
    by_cases hi : i = k <;> simp [splice,hi]]
  exact he _ _
theorem Thin.fork {l r} (hL : Thin τ d l) (hR : Thin τ d r)
    (hd : l.Disjoint r) (h : Spanned τ d (l ++ r)) : Thin τ d (l ++ r) := by
  obtain ⟨a,L,dL,eL⟩ := hL
  obtain ⟨b,R,dR,eR⟩ := hR
  obtain ⟨rep,h⟩ := h
  choose g hg eg using fun i j => h (splice l (a i) (b j))
  refine ⟨rep, _, dL.fork dR g hg, fun x z => ?_⟩
  have e : splice (l ++ r) x z = splice l x (splice r x z) := by
    rw [splice_append, show splice l x x = x by funext; simp [splice]]
  simp only [Finset.mul_sum]
  rw [e, eL]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [splice_comm hd, eR]
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← splice_comm hd, splice_append, eg]
  simp only [Finset.sum_mul, mul_assoc]
theorem exists_digits (n : ℕ) (x : ℤ) (hx : |x| ≤ 2^n) :
    ∃ g : Fin (n+1) → ℤ, (∀ i, |g i| ≤ 1) ∧ x = ∑ i, 2^i.val * g i := by
  induction n generalizing x with
  | zero => exact ⟨fun _ => x, fun _ => by simpa using hx, by simp⟩
  | succ n ih =>
    rw [pow_succ, abs_le] at hx
    obtain ⟨g,hg,eq⟩ := ih (x/2) (by rw [abs_le]; omega)
    refine ⟨Fin.cons (x % 2) g, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => rw [Fin.cons_zero, abs_le]; omega
      | succ j => simpa using hg j
    · rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.cons_zero, Fin.val_succ,
        Fin.cons_succ, pow_succ', mul_assoc, ← Finset.mul_sum, ← eq]
      omega
public def Piece.small (t : Piece s) (b : ℕ) : Prop := ∀ v, (t.rule v).Small b
theorem Piece.small.mono {t : Piece s} {b c : ℕ} (h : t.small b) (hle : b ≤ c) : t.small c :=
  fun v => (h v).mono hle
public def Piece.term (t : Piece s) (x : Bdy w s) : ℝ := (2:ℝ)^t.e * (t.eval (encode x) : ℝ)
theorem Thin.expand (h : Thin τ d (List.ofFn id)) (e : ℤ)
    (n : ℕ) (hb : ∀ x, |τ x| ≤ 2^n) :
    ∃ t : Fin (n+1) → Piece s, (∀ k, (t k).small (3*d + 2*w)) ∧
      (∀ k, (t k).e = e + k.val) ∧
      ∀ x, (2:ℝ)^e * τ x = ∑ k, (t k).term x := by
  obtain ⟨a,M,hM,eq⟩ := h
  choose g hg eg using fun i => exists_digits n (τ (a i)) (hb _)
  choose t ht st et using fun k =>
    hM.finish (fun i => g i k) (fun i => hg i k) (e + k.val)
  refine ⟨t,st,ht,fun x => ?_⟩
  have decomp : τ x = ∑ k : Fin (n+1), 2^k.val * (t k).eval (encode x) := by
    have eq' := eq x x
    have sp (y : Bdy w s) : splice (List.ofFn id) y x = y := by
      funext; simp [splice]
    simp only [sp, eg, Finset.sum_mul] at eq'
    rw [eq', Finset.sum_comm]
    simp only [et, Finset.mul_sum, mul_assoc]
  rw [decomp]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Finset.mul_sum,
    Piece.term, ht, zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num), zpow_natCast, mul_assoc]
theorem spanned_of_small_family {l} {I : Type} [Fintype I] (a : I → Bdy w s)
    (hI : Fintype.card I ≤ 2^d)
    (h : ∀ x, ∃ c : I → ℤ,
      (∀ i, |c i| ≤ 1) ∧ ∀ z, τ (splice l x z) = ∑ i, τ (splice l (a i) z) * c i) :
    Spanned τ d l := by
  classical
  obtain ⟨f⟩ : Nonempty (I ↪ Label d) := Function.Embedding.nonempty_of_card_le (by
    simpa [Label] using hI)
  refine ⟨Function.extend f a (fun _ => default), fun x => ?_⟩
  obtain ⟨c,hc,ec⟩ := h x
  refine ⟨Function.extend f c 0, fun j => ?_, fun z => ?_⟩
  · by_cases hj : j ∈ Set.range f
    · obtain ⟨i,rfl⟩ := hj
      rw [f.injective.extend_apply]; exact hc i
    · rw [Function.extend_apply' _ _ _ hj]
      simp
  · rw [ec]
    refine Fintype.sum_of_injective f f.injective _ _ (fun j hj => ?_) (fun i => ?_)
    · rw [Function.extend_apply' c _ _ hj]
      simp
    · rw [f.injective.extend_apply, f.injective.extend_apply]
theorem card_bdy : Fintype.card (Bdy w s) = 2^(2*w*s) := by
  simp only [Bdy, Msg, Label, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    two_mul, pow_mul, pow_add]
theorem thin_wide (τ : Bdy w s → ℤ) (hs : 0 < s) :
    Thin τ (2*w*s) (List.ofFn id) := by
  classical
  have span (l) : Spanned τ (2*w*s) l :=
    spanned_of_small_family id card_bdy.le fun x =>
      ⟨fun y => if y = x then 1 else 0, fun y => by by_cases h : y=x <;> simp [h],
       fun z => by simp⟩
  suffices ∀ l : List (Fin s), l.Nodup → 0 < l.length → Thin τ (2*w*s) l from
    this _ (List.nodup_ofFn.mpr Function.injective_id) (by simpa)
  intro l
  induction l with
  | nil => simp
  | cons k l ih =>
    intro h _
    have hk := Thin.leaf k (span [k])
    by_cases hl : l = []
    · subst l; exact hk
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp h
    exact hk.fork (ih hd (List.length_pos_iff.mpr hl))
      (fun _ hx => (List.mem_singleton.mp hx).symm ▸ hn) (span _)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchCut ===
section
section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
private theorem dissociated_size {A : Type} [AddCommGroup A] [Fintype A]
    (u : Finset A) (hu : AddDissociated (u : Set A)) :
    2^u.card ≤ Fintype.card A := by
  rw [← Finset.card_powerset, ← Fintype.card_coe]
  exact Fintype.card_le_of_injective (fun t => ∑ x ∈ t.val, x)
    (fun t s e => Subtype.ext (hu (Finset.mem_powerset.mp t.property)
      (Finset.mem_powerset.mp s.property) e))
theorem signed_family {X T : Type} [Fintype X] [Fintype T]
    (φ : X → T → ℤ) {b d : ℕ}
    (hb : ∀ x t, |φ x t| ≤ 2^b)
    (hT : (b+d+2) * Fintype.card T ≤ 2^d) :
    ∃ (I : Type) (_ : Fintype I) (rep : I → X),
      Fintype.card I ≤ 2^d ∧
      ∀ x, ∃ c : I → ℤ, (∀ i, |c i| ≤ 1) ∧
        ∀ t, φ x t = ∑ i, φ (rep i) t * c i := by
  classical
  let m := 2^(b+d+2)
  have : NeZero m := ⟨(Nat.two_pow_pos _).ne'⟩
  let f (x) (t) : ZMod m := φ x t
  obtain ⟨s,hs,hc,h⟩ :=
    Finset.exists_subset_addSpan_card_le_of_forall_addDissociated
      (s := Finset.univ.image f) (d := 2^d) fun u _ hu => by
        have h := dissociated_size u hu
        rw [Fintype.card_fun, ZMod.card] at h
        change 2^u.card ≤ (2^(b+d+2)) ^ Fintype.card T at h
        rw [← pow_mul,
          pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))] at h
        exact h.trans hT
  choose rep _ e using fun i : s => Finset.mem_image.mp (hs i.property)
  have hc' : Fintype.card s ≤ 2^d := by simpa
  refine ⟨s, inferInstance, rep, hc', fun x => ?_⟩
  obtain ⟨c,hsign,eq⟩ := Finset.mem_addSpan.mp <| h (Finset.mem_image_of_mem f (Finset.mem_univ x))
  have hsign' (i : s) : |c i| ≤ 1 := by rcases hsign i with h|h|h <;> simp [h]
  refine ⟨fun i => c i, hsign', fun t => ?_⟩
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_abs_lt_dvd (m := m)
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul, sub_eq_zero]
    change f x t = ∑ i : s, f (rep i) t * c i
    rw [← eq, ← s.sum_attach, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.smul_apply, zsmul_eq_mul, e, mul_comm]
  · have hsum : ∑ i : s, |φ (rep i) t * c i| ≤ 2^d * (2:ℤ)^b := by
      refine (Finset.sum_le_sum (g := fun _ => (2:ℤ)^b) (fun i _ => ?_)).trans ?_
      · rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hsign' i)).trans (hb ..)
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc') (by positivity)
    refine (abs_sub ..).trans_lt <| (add_le_add (hb x t)
      ((Finset.abs_sum_le_sum_abs ..).trans hsum)).trans_lt ?_
    simp only [m, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
    nlinarith only [show 0 < (2:ℤ)^b by positivity, one_le_pow₀ (n := d) (show 1 ≤ (2:ℤ) by decide)]
variable {w s : ℕ}
theorem spanned_of_decomp {τ : Bdy w s → ℤ} {b d : ℕ}
    {l : List (Fin s)} {T : Type} [Fintype T] (piece : T → Bdy w s → ℤ)
    (sum : ∀ x, τ x = ∑ t, piece t x)
    (bound : ∀ t x, |piece t x| ≤ 2^b)
    (rect : ∀ t x y, piece t (splice l x y) * piece t (splice l y x) =
      piece t x * piece t y)
    (hT : (b+d+2) * Fintype.card T ≤ 2^d) :
    Spanned τ d l := by
  classical
  let p (t) := if h : ∃ x, piece t x ≠ 0 then h.choose else default
  let φ x t := piece t (splice l x (p t))
  obtain ⟨I,_,rep,hI,h⟩ := signed_family φ (fun _ _ => bound ..) hT
  refine spanned_of_small_family rep hI fun x => ?_
  obtain ⟨c,hc,eq⟩ := h x
  refine ⟨c,hc,fun z => ?_⟩
  simp only [sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  by_cases hz : ∃ a, piece t a ≠ 0
  · have hp : piece t (p t) ≠ 0 := by simpa only [p, dif_pos hz] using hz.choose_spec
    have factor (y) :
        piece t (splice l y z) * piece t (p t) =
          φ y t * piece t (splice l (p t) z) := by
      rw [← rect]
      unfold φ
      congr 2 <;> funext <;> simp +contextual [splice]
    apply mul_right_cancel₀ hp
    rw [factor, eq, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [mul_right_comm _ (c i) _, ← factor, mul_right_comm]
  · push Not at hz
    simp [hz]
public def Noncrossing (chord : ℕ → ℕ → Prop) : Prop :=
  ∀ a i b j, a < i → i < b → b < j → chord a b → chord i j → False
public def Allowed (chord : ℕ → ℕ → Prop) (a b : ℕ) : Prop :=
  ∀ i j, chord i j → (¬ (a < i ∧ i < b ∧ b < j)) ∧ (¬ (i < a ∧ a < j ∧ j < b))
variable {chord : ℕ → ℕ → Prop} {a b : ℕ}
theorem Allowed.split (h : Allowed chord a b) (hplan : Noncrossing chord) (hab : a+1 < b) :
    ∃ m, a < m ∧ m < b ∧ Allowed chord a m ∧ Allowed chord m b := by
  classical
  let P (m) := m = a+1 ∨ chord a m
  let m := Nat.findGreatest P (b-1)
  have ham : a < m := Nat.le_findGreatest (by omega) (show P (a+1) from .inl rfl)
  have hmb : m < b := by
    have : m ≤ b-1 := Nat.findGreatest_le _
    omega
  have hm : P m := Nat.findGreatest_spec (by omega) (show P (a+1) from .inl rfl)
  have hl : Allowed chord a m := by
    intro i j hij
    rcases hm with e|e
    · omega
    · exact ⟨fun ⟨x,y,z⟩ => hplan _ _ _ _ x y z e hij,
             fun ⟨x,y,z⟩ => hplan _ _ _ _ x y z hij e⟩
  refine ⟨m,ham,hmb,hl,fun i j hij => ?_⟩
  have hab' := h i j hij
  have hl' := hl i j hij
  refine ⟨by omega, fun hc => ?_⟩
  have : i = a := by omega
  subst i
  exact Nat.not_le_of_gt hc.2.1 (Nat.le_findGreatest (by omega) (show P j from .inr hij))
public def interval (s a b : ℕ) : List (Fin s) := ((List.ofFn id).take b).drop a
theorem mem_interval (i : Fin s) : i ∈ interval s a b ↔ a ≤ i.val ∧ i.val < b := by
  rw [interval, List.mem_drop_iff_getElem]
  constructor
  · rintro ⟨j,h,rfl⟩
    simp only [List.getElem_take, List.getElem_ofFn, id_eq]
    simp only [List.length_take,List.length_ofFn] at h
    omega
  · rintro ⟨h₁,h₂⟩
    refine ⟨i.val-a, by rw [List.length_take,List.length_ofFn]; omega, ?_⟩
    simp only [List.getElem_take, List.getElem_ofFn, id_eq]
    exact Fin.ext (by dsimp; omega)
theorem interval_append {m : ℕ} (ham : a ≤ m) (hmb : m ≤ b) :
    interval s a b = interval s a m ++ interval s m b := by
  have t : (interval s a b).take (m-a) = interval s a m := by
    simp only [interval, List.drop_take, List.take_take, min_eq_left (show m-a ≤ b-a by omega)]
  have d : (interval s a b).drop (m-a) = interval s m b := by
    simp only [interval, List.drop_drop, Nat.add_sub_of_le ham]
  rw [← t, ← d, List.take_append_drop]
theorem thin_noncrossing {τ : Bdy w s → ℤ} {d N : ℕ}
    (hplan : Noncrossing chord) (hs : 0 < s) (hsN : s ≤ N)
    (hc : ∀ i j, chord i j → j < N)
    (hspan : ∀ a b, Allowed chord a b → Spanned τ d (interval s a b)) :
    Thin τ d (List.ofFn id) := by
  suffices ∀ n a b, a < s → a < b → b-a ≤ n → Allowed chord a b →
      Thin τ d (interval s a b) by
    have hall : Allowed chord 0 N := fun i j hij => by have := hc i j hij; omega
    have he : interval s 0 N = List.ofFn id := by
      rw [interval, List.drop_zero, List.take_of_length_le (by simpa)]
    rw [← he]
    exact this N 0 N hs (by omega) (by omega) hall
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro a b ha hab hlen h
    by_cases hspl : a+1 < b
    · obtain ⟨m,ham,hmb,hL,hR⟩ := h.split hplan hspl
      have h₁ := ih a m ha ham (by omega) hL
      rw [interval_append ham.le hmb.le]
      by_cases hm : m < s
      · refine h₁.fork (ih m b hm hmb (by omega) hR) ?_ ?_
        · intro i h₁ h₂
          rw [mem_interval] at h₁ h₂
          omega
        · rw [← interval_append ham.le hmb.le]
          exact hspan a b h
      · have : interval s m b = [] := by
          apply List.length_eq_zero_iff.mp
          rw [interval, List.length_drop, List.length_take, List.length_ofFn]
          omega
        rwa [this, List.append_nil]
    · have hone : (interval s a b).length = 1 := by
        rw [interval, List.length_drop, List.length_take, List.length_ofFn]
        omega
      obtain ⟨k,hk⟩ := List.length_eq_one_iff.mp hone
      rw [hk]
      apply Thin.leaf
      rw [← hk]
      exact hspan a b h
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchPolygon ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open Crossing
public abbrev Slice := ℕ → Bool
public structure Space where
  el : Type
  [finite : Fintype el]
  mix : Slice → el → el → el
  mix_mix S x y : mix S (mix S x y) (mix S y x) = x
public instance inst_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Patch_Space_finite_0 : (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Space) → Fintype self.el := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Space.finite
public def Space.prod (X Y : Space) : Space where
  el := X.el × Y.el
  mix S x y := (X.mix S x.1 y.1, Y.mix S x.2 y.2)
  mix_mix _ _ _ := by simp [Space.mix_mix]
public def Space.atom (α : Type) [Fintype α] (i : ℕ) : Space where
  el := α
  mix S x y := if S i then x else y
  mix_mix _ _ _ := by split <;> rfl
public def Space.family {V : Type} (pos : V → ℕ) (α : V → Type) [Fintype (∀ v, α v)] : Space where
  el := ∀ v, α v
  mix S x y v := if S (pos v) then x v else y v
  mix_mix _ _ _ := by funext; beta_reduce; split <;> rfl
variable {X Y : Space} {α β : Type}
public def Preserves (p : X.el → Y.el) : Prop :=
  ∀ S x y, p (X.mix S x y) = Y.mix S (p x) (p y)
public def Local (i : ℕ) (f : X.el → α) : Prop :=
  ∀ S x y, f (X.mix S x y) = if S i then f x else f y
public def SeparableAt (S : Slice) (g : X.el → ℤ) : Prop :=
  ∀ x y, g (X.mix S x y) * g (X.mix S y x) = g x * g y
public def Separable (g : X.el → ℤ) : Prop := ∀ S, SeparableAt S g
lemma Local.post {i : ℕ} {f : X.el → α} (hf : Local i f) (p : α → β) :
    Local i (fun x => p (f x)) := fun S x y => by beta_reduce; rw [hf]; split <;> rfl
lemma Local.pull {i : ℕ} {f : Y.el → α} (hf : Local i f)
    {p : X.el → Y.el} (hp : Preserves p) :
    Local i (fun x => f (p x)) := fun S x y => by beta_reduce; rw [hp, hf]
lemma Local.pair {i : ℕ} {f : X.el → α} {g : X.el → β}
    (hf : Local i f) (hg : Local i g) :
    Local i (fun x => (f x, g x)) := fun S x y => by beta_reduce; rw [hf,hg]; split <;> rfl
lemma Local.separable {i : ℕ} {g : X.el → ℤ} (h : Local i g) : Separable g :=
  fun S x y => by rw [h,h]; split; exact rfl; exact mul_comm ..
lemma Separable.mul {g t : X.el → ℤ} (h : Separable g) (k : Separable t) :
    Separable (fun x => g x * t x) :=
  fun S x y => by rw [mul_mul_mul_comm,h,k,mul_mul_mul_comm]
lemma Separable.pull {g : Y.el → ℤ} (hg : Separable g)
    {p : X.el → Y.el} (hp : Preserves p) :
    Separable (fun x => g (p x)) := fun S x y => by beta_reduce; rw [hp,hp,hg]
 public structure Edge (N : ℕ) where
  src : ℕ
  tgt : ℕ
  le : src ≤ tgt
  lt : tgt < N
variable {N : ℕ}
public def Edge.code (e : Edge N) : Fin N × Fin N :=
  (⟨_, e.le.trans_lt e.lt⟩, ⟨_,e.lt⟩)
theorem Edge.ext_iff {e f : Edge N} : e = f ↔ e.src = f.src ∧ e.tgt = f.tgt := by
  cases e; cases f; simp
theorem Edge.inj : Function.Injective (@Edge.code N) := by
  intro e f h
  simpa [Edge.code, Edge.ext_iff] using h
public instance : Fintype (Edge N) := Fintype.ofInjective _ Edge.inj
theorem card_edge : Fintype.card (Edge N) ≤ N*N := by
  simpa using Fintype.card_le_of_injective _ (@Edge.inj N)
public def Edge.cuts (S : Slice) (e : Edge N) : Bool := S e.src != S e.tgt
public structure Strand (X : Space) (e : Edge N) where
  d : ℕ
  a : X.el → Label d
  b : X.el → Label d
  la : Local e.src a
  lb : Local e.tgt b
variable {e : Edge N}
public def Strand.Ok (s : Strand X e) (x : X.el) : Prop := s.a x = s.b x
public def pack (a b : ℕ) : Label a × Label b ≃ Label (a+b) :=
  Fintype.equivOfCardEq (by simp [Label,pow_add])
lemma Strand.combine (s t : Strand X e) :
    ∃ u : Strand X e, u.d = s.d + t.d ∧ ∀ x, u.Ok x ↔ s.Ok x ∧ t.Ok x :=
  ⟨⟨_, _, _, (s.la.pair t.la).post (pack ..), (s.lb.pair t.lb).post (pack ..)⟩,
   rfl, fun x => by simp [Ok]⟩
lemma Strand.split (s : Strand X e) {k : ℕ} (hk : k ≤ s.d) :
    ∃ (a b : X.el → Label k) (t : Strand X e),
      Local e.src a ∧ Local e.tgt b ∧ s.d = t.d + k ∧
      ∀ x, s.Ok x ↔ t.Ok x ∧ a x = b x := by
  let f : Label s.d ≃ Label (s.d - k) × Label k :=
    Fintype.equivOfCardEq (by simp [Label, ← pow_add, hk])
  refine ⟨_, _, ⟨_, _, _, s.la.post (fun i => (f i).1), s.lb.post (fun i => (f i).1)⟩,
    s.la.post (fun i => (f i).2), s.lb.post (fun i => (f i).2),
    (Nat.sub_add_cancel hk).symm, fun x => ?_⟩
  exact f.injective.eq_iff.symm.trans Prod.ext_iff
public structure Web (N : ℕ) (X : Space) where
  strand : (e : Edge N) → Strand X e
namespace Web
variable (W : Web N X)
public def d (e : Edge N) := (W.strand e).d
public def Ok (x : X.el) : Prop := ∀ e, (W.strand e).Ok x
public def cost (f : Edge N → ℕ) : ℕ := ∑ e, W.d e * f e
public def pull {p : Y.el → X.el} (hp : Preserves p) : Web N Y :=
  ⟨fun e => ⟨_, _, _, (W.strand e).la.pull hp, (W.strand e).lb.pull hp⟩⟩
theorem ok_pull {p : Y.el → X.el} (hp : Preserves p) (y) :
    (W.pull hp).Ok y ↔ W.Ok (p y) := Iff.rfl
theorem cost_pull {p : Y.el → X.el} (hp : Preserves p) (f) :
    (W.pull hp).cost f = W.cost f := rfl
theorem zero : ∃ W : Web N X, (∀ x, W.Ok x) ∧ ∀ f, W.cost f = 0 := by
  let W : Web N X := ⟨fun _ =>
    ⟨0, fun _ => default, fun _ => default, fun _ _ _ => (ite_self ..).symm, fun _ _ _ => (ite_self ..).symm⟩⟩
  exact ⟨W, fun _ _ => rfl, fun _ => by simp [W,cost,d]⟩
private theorem change_strand (t : Strand X e) :
    ∃ V : Web N X, V.strand e = t ∧ ∀ p, p ≠ e → V.strand p = W.strand p := by
  classical
  exact ⟨⟨Function.update W.strand e t⟩, Function.update_self e t W.strand, fun _ hp => Function.update_of_ne hp ..⟩
private theorem change_effect {V : Web N X}
    (rest : ∀ p, p ≠ e → V.strand p = W.strand p)
    {k : ℕ} (hd : (V.strand e).d = (W.strand e).d + k)
    {P : X.el → Prop}
    (hok : ∀ x, (V.strand e).Ok x ↔ (W.strand e).Ok x ∧ P x) :
    (∀ x, V.Ok x ↔ W.Ok x ∧ P x) ∧ (∀ f, V.cost f = W.cost f + k * f e) := by
  classical
  constructor
  · intro x
    constructor
    · intro h
      have z := (hok x).mp (h e)
      refine ⟨fun p => ?_, z.2⟩
      by_cases hp : p = e
      · subst p; exact z.1
      · rw [← rest p hp]; exact h p
    · rintro ⟨h,hx⟩ p
      by_cases hp : p = e
      · subst p; exact (hok x).mpr ⟨h e,hx⟩
      · rw [rest p hp]; exact h p
  · intro f
    have eq (p) : V.d p = W.d p + if p = e then k else 0 := by
      unfold d
      by_cases hp : p = e
      · subst p; simpa
      · simp [rest p hp,hp]
    simp [cost, eq, add_mul, Finset.sum_add_distrib]
theorem add (t : Strand X e) :
    ∃ V : Web N X, (∀ x, V.Ok x ↔ W.Ok x ∧ t.Ok x) ∧
      (∀ f, V.cost f = W.cost f + t.d * f e) := by
  obtain ⟨u,hd,hok⟩ := (W.strand e).combine t
  obtain ⟨V,rfl,rest⟩ := W.change_strand u
  exact ⟨V, W.change_effect rest hd hok⟩
theorem split {k : ℕ} (hd : k ≤ W.d e) :
    ∃ (a b : X.el → Label k) (V : Web N X),
      Local e.src a ∧ Local e.tgt b ∧
      (∀ p, p ≠ e → V.d p = W.d p) ∧
      (∀ x, W.Ok x ↔ V.Ok x ∧ a x = b x) ∧
      (∀ f, W.cost f = V.cost f + k * f e) := by
  obtain ⟨a,b,t,ha,hb,h,hok⟩ := (W.strand e).split hd
  obtain ⟨V,rfl,rest⟩ := W.change_strand t
  exact ⟨a,b,V,ha,hb,fun p hp => congrArg Strand.d (rest p hp),
    V.change_effect (fun p hp => (rest p hp).symm) h hok⟩
public abbrev Tag (S : Slice) :=
  (p : {e : Edge N // e.cuts S}) → Label (W.d p)
variable (S : Slice)
open Classical in
theorem card_tag :
    Fintype.card (W.Tag S) =
    2 ^ ∑ e, (if Edge.cuts S e then W.d e else 0) := by
  rw [Fintype.card_pi]
  simp only [Label, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
  congr 1
  exact Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
    (fun e he => if_neg (fun h => he ⟨⟨_,h⟩,rfl⟩)) (fun e => (if_pos e.property).symm)
public def tag (x : X.el) : W.Tag S :=
  fun p => (W.strand p).a x
variable {S}
theorem rect {t : W.Tag S} {x y}
    (hx : W.Ok x ∧ W.tag S x = t) (hy : W.Ok y ∧ W.tag S y = t) :
    W.Ok (X.mix S x y) ∧ W.tag S (X.mix S x y) = t := by
  constructor
  · intro e
    unfold Strand.Ok
    rw [(W.strand e).la, (W.strand e).lb, ← hx.1 e, ← hy.1 e]
    by_cases h : S e.src = S e.tgt
    · rw [h]
    · have ht : e.cuts S := by simpa [Edge.cuts]
      have eq : (W.strand e).a x = (W.strand e).a y :=
        congrFun (hx.2.trans hy.2.symm) ⟨e,ht⟩
      simp [eq]
  · funext p
    rw [tag, (W.strand p).la]
    split
    · exact congrFun hx.2 p
    · exact congrFun hy.2 p
public def Fat (k a b : ℕ) : Prop :=
  ∃ e, e.src = a ∧ e.tgt = b ∧ k ≤ W.d e
end Web
public def inc (i : ℕ) (e : Edge N) : ℕ :=
  (if i = e.src then 1 else 0) + (if i = e.tgt then 1 else 0)
public def band (a b : ℕ) : Slice := fun i => decide (a ≤ i ∧ i < b)
public def potential (e : Edge N) : ℕ :=
  (e.tgt - e.src) * (N - (e.tgt - e.src))
lemma thin_cut_bound (W : Web N X) {k a b : ℕ} (h : Allowed (W.Fat k) a b) :
    ∑ e, (if Edge.cuts (band a b) e then W.d e else 0)
    ≤ W.cost (inc a) + W.cost (inc b) + (N*N)*k := by
  suffices ∀ e, (if Edge.cuts (band a b) e then W.d e else 0)
      ≤ W.d e * inc a e + W.d e * inc b e + k by
    refine (Finset.sum_le_sum (fun e _ => this e)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
      smul_eq_mul, Finset.card_univ]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ card_edge) _
  intro e
  split
  next hcut =>
    by_cases hd : k ≤ W.d e
    · have hall := h _ _ ⟨e,rfl,rfl,hd⟩
      have he := e.le
      have touch : a = e.src ∨ a = e.tgt ∨ b = e.src ∨ b = e.tgt := by
        have : ¬((a ≤ e.src ∧ e.src < b) ↔ (a ≤ e.tgt ∧ e.tgt < b)) := by
          intro eq
          simp [Edge.cuts, band, eq] at hcut
        omega
      have hi : 1 ≤ inc a e + inc b e := by
        rcases touch with t|t|t|t <;> unfold inc <;> rw [if_pos t] <;> omega
      rw [← mul_add]
      exact (Nat.le_mul_of_pos_right _ hi).trans (Nat.le_add_right ..)
    · omega
  next => exact Nat.zero_le _
lemma potential_le (e : Edge N) : potential e ≤ N*N :=
  Nat.mul_le_mul ((Nat.sub_le ..).trans e.lt.le) (Nat.sub_le ..)
lemma energy_le (W : Web N X) {d : ℕ} (h : ∀ i, W.cost (inc i) ≤ d) :
    W.cost potential ≤ (N*N)*(d*(N*N)) := by
  suffices ∀ e, W.d e * potential e ≤ d * (N*N) by
    refine (Finset.sum_le_sum (fun e _ => this e)).trans ?_
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
    exact Nat.mul_le_mul_right _ card_edge
  intro e
  refine Nat.mul_le_mul ?_ (potential_le e)
  calc
    W.d e ≤ W.d e * inc e.src e := Nat.le_mul_of_pos_right _ (by unfold inc; rw [if_pos rfl]; omega)
    _ ≤ W.cost (inc e.src) :=
      Finset.single_le_sum (f := fun p => W.d p * inc e.src p) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    _ ≤ d := h _
public def terminal (w s : ℕ) : Space := Space.family (@Fin.val s) (fun _ => Msg w)
public abbrev Joint (w s : ℕ) (X : Space) := (terminal w s).prod X
public structure Polygon (N w s : ℕ) where
  Ω : Space
  web : Web N (Joint w s Ω)
  g : (Joint w s Ω).el → ℤ
  sep : Separable g
lemma SeparableAt.trace {S : Slice} {g : (X.prod Y).el → ℤ} (hg : SeparableAt S g) :
    SeparableAt S (fun x : X.el => ∑ y : Y.el, g (x,y)) := by
  intro x x'
  let σ (p : Y.el × Y.el) := (Y.mix S p.1 p.2, Y.mix S p.2 p.1)
  have hs : Function.Involutive σ := fun ⟨_,_⟩ => by simp [σ, Space.mix_mix]
  beta_reduce
  symm
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum,
    ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (hs.toPerm σ) _ _ (fun p => (hg (x,p.1) (x',p.2)).symm)
open Classical in
lemma SeparableAt.mask {S : Slice} {g : X.el → ℤ} (hg : SeparableAt S g)
    (P : X.el → Prop) [DecidablePred P] (h : ∀ x y, P x → P y → P (X.mix S x y)) :
    SeparableAt S (fun x => if P x then g x else 0) := by
  intro x y
  have iff : P (X.mix S x y) ∧ P (X.mix S y x) ↔ P x ∧ P y := by
    constructor
    · rintro ⟨a,b⟩
      simpa [Space.mix_mix] using And.intro (h _ _ a b) (h _ _ b a)
    · rintro ⟨a,b⟩
      exact ⟨h _ _ a b, h _ _ b a⟩
  beta_reduce
  simp only [ite_mul, zero_mul]
  simp only [mul_ite, mul_zero, ← ite_and, hg x y, iff]
namespace Polygon
variable {w s : ℕ} (P : Polygon N w s)
open Classical in
public def eval (x : Bdy w s) : ℤ :=
  ∑ y : P.Ω.el, if P.web.Ok (x,y) then P.g (x,y) else 0
public structure Small (C : ℕ) : Prop where
  card : Fintype.card P.Ω.el ≤ 2^(C*w)
  weight : ∀ z, |P.g z| ≤ 2^(C*w)
  load : ∀ i, P.web.cost (inc i) ≤ 32*w
public def energy := P.web.cost potential
variable {P} {C : ℕ}
theorem Small.sum_bound (h : P.Small C)
    (q : P.Ω.el → Prop) [DecidablePred q] (x : Bdy w s) :
    |∑ y, if q y then P.g (x,y) else 0| ≤ 2^((2*C)*w) := by
  refine (Finset.abs_sum_le_sum_abs ..).trans <|
    (Finset.sum_le_sum (g := fun _ => (2:ℤ)^(C*w)) (fun _ _ => ?_)).trans ?_
  · split
    · exact h.weight _
    · rw [abs_zero]; exact pow_nonneg (by decide) _
  · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      two_mul, add_mul, pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.card) (pow_nonneg (by decide) _)
theorem Small.eval_bound (h : P.Small C) (x : Bdy w s) :
    |P.eval x| ≤ 2^((2*C)*w) := by
  classical
  exact h.sum_bound (fun y => P.web.Ok (x,y)) x
theorem Small.interval_span (h : P.Small C)
    {a b k : ℕ} (hk : (N*N)*k ≤ w) (hall : Allowed (P.web.Fat k) a b)
    (hsave : (2*C)*w + 100*w + 2 ≤ 2^(35*w)) :
    Spanned P.eval (100*w) (interval s a b) := by
  classical
  let S := band a b
  let good (t : P.web.Tag S) z := P.web.Ok z ∧ P.web.tag S z = t
  let kernel t z := if good t z then P.g z else 0
  let part t (x : Bdy w s) := ∑ y : P.Ω.el, kernel t (x,y)
  have sep t : SeparableAt S (kernel t) :=
    (P.sep S).mask (good t) (fun _ _ => P.web.rect)
  have sp (x y : Bdy w s) :
      splice (interval s a b) x y = (terminal w s).mix S x y := by
    funext i
    change (if _ then _ else _) = if S i.val then x i else y i
    simp [mem_interval, S, band]
  refine spanned_of_decomp part ?_ (fun t x => h.sum_bound (fun y => good t (x,y)) x) ?_ ?_
  · intro x
    unfold eval part
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : P.web.Ok (x,y) <;> simp [kernel,good,hy]
  · intro t x y
    rw [sp,sp]
    exact (sep t).trace x y
  · have ht : Fintype.card (P.web.Tag S) ≤ 2^(65*w) := by
      rw [Web.card_tag]
      refine Nat.pow_le_pow_right (by decide) ((thin_cut_bound _ hall).trans ?_)
      have := h.load a
      have := h.load b
      omega
    refine (Nat.mul_le_mul hsave ht).trans ?_
    rw [← pow_add, ← add_mul]
theorem Small.thin (h : P.Small C)
    {k : ℕ} (hk : (N*N)*k ≤ w) (hs : 0 < s) (hsN : s ≤ N)
    (hsave : (2*C)*w + 100*w + 2 ≤ 2^(35*w))
    (hplan : Noncrossing (P.web.Fat k)) :
    Thin P.eval (100*w) (List.ofFn id) := by
  refine thin_noncrossing hplan hs hsN ?_ (fun _ _ ha => h.interval_span hk ha hsave)
  rintro _ _ ⟨e,rfl,rfl,_⟩
  exact e.lt
end Polygon
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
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

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchStraighten ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
public def Below (k : ℤ) (x : ℝ) := |x| ≤ (2:ℝ)^k
public def Above (k : ℤ) (x : ℝ) := ∃ z : ℤ, x = (2:ℝ)^k * z
section
variable {k l : ℤ} {x y : ℝ}
theorem Below.mono (h : Below k x) (e : k ≤ l) : Below l x :=
  le_trans h (zpow_le_zpow_right₀ (by norm_num) e)
theorem Below.zero (k) : Below k 0 := by unfold Below; rw [abs_zero]; exact zpow_nonneg (by norm_num) _
theorem Below.pow (k) : Below k ((2:ℝ)^k) :=
  (abs_of_nonneg (zpow_nonneg (by norm_num) _)).le
theorem Below.int {n : ℕ} {z : ℤ} (h : |z| ≤ 2^n) : Below n z := by
  rw [Below, zpow_natCast]
  exact_mod_cast h
theorem Below.neg (h : Below k x) : Below k (-x) := by rwa [Below,abs_neg]
theorem Below.add (h : Below k x) (j : Below k y) : Below (k+1) (x+y) := by
  rw [Below,zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num), zpow_one,mul_two]
  exact (abs_add_le ..).trans (add_le_add h j)
theorem Below.sub (h : Below k x) (j : Below k y) : Below (k+1) (x-y) := h.add j.neg
theorem Below.mul (h : Below k x) (j : Below l y) : Below (k+l) (x*y) := by
  rw [Below, abs_mul, zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num)]
  exact mul_le_mul h j (abs_nonneg _) (zpow_nonneg (by norm_num) _)
theorem Below.sum {I : Type} [Fintype I] {f : I → ℝ}
    (h : ∀ i, Below k (f i)) {n : ℕ} (hc : Fintype.card I ≤ 2^n) :
    Below (↑n+k) (∑ i, f i) := by
  rw [Below, zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num), zpow_natCast]
  refine (Finset.abs_sum_le_sum_abs ..).trans <|
    (Finset.sum_le_sum (g := fun _ => (2:ℝ)^k) (fun i _ => h i)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (zpow_nonneg (by norm_num) _)
theorem Above.zero (k) : Above k 0 := ⟨0, by simp⟩
theorem Above.pow (k) : Above k ((2:ℝ)^k) := ⟨1, by simp⟩
theorem Above.int (z : ℤ) : Above 0 z := ⟨z, by simp⟩
theorem Above.mono (h : Above k x) (e : l ≤ k) : Above l x := by
  obtain ⟨z,rfl⟩ := h
  let n := (k-l).toNat
  refine ⟨2^n*z, ?_⟩
  conv => lhs; rw [show k = l + n by omega]
  simp [zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num), mul_assoc]
theorem Above.add (h : Above k x) (j : Above k y) : Above k (x+y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := j
  exact ⟨a+b, by rw [Int.cast_add,mul_add]⟩
theorem Above.sub (h : Above k x) (j : Above k y) : Above k (x-y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := j
  exact ⟨a-b, by rw [Int.cast_sub,mul_sub]⟩
theorem Above.mul (h : Above k x) (j : Above l y) : Above (k+l) (x*y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := j
  exact ⟨a*b, by rw [Int.cast_mul, mul_mul_mul_comm,
    zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num)]⟩
theorem Above.sum {I : Type} [Fintype I] {f : I → ℝ} (h : ∀ i, Above k (f i)) :
    Above k (∑ i, f i) := by
  choose z e using h
  exact ⟨∑ i, z i, by simp [e,Finset.mul_sum]⟩
theorem strip (h : Above k x) {n : ℕ} (b : Below (k+n) x) :
    ∃ z : ℤ, |z| ≤ 2^n ∧ x = (2:ℝ)^k * z := by
  obtain ⟨z,rfl⟩ := h
  refine ⟨z,?_,rfl⟩
  have p : 0 < (2:ℝ)^k := zpow_pos (by norm_num) _
  rw [Below, abs_mul, abs_of_pos p, zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num),
    zpow_natCast] at b
  exact_mod_cast le_of_mul_le_mul_left b p
end
public def Almost (m : ℕ) (x y : ℝ) : Prop :=
  ∃ z, Above m z ∧ Below (-(m:ℤ)) (x-y-z)
namespace Almost
variable {m n : ℕ} {x y : ℝ}
theorem refl (m x) : Almost m x x :=
  ⟨0, Above.zero _, by rw [sub_self, sub_zero]; exact Below.zero _⟩
theorem mono (h : Almost m x y) (e : n ≤ m) : Almost n x y := by
  obtain ⟨z,a,b⟩ := h
  exact ⟨z,a.mono (by omega),b.mono (by omega)⟩
theorem trans {z} (h : Almost (m+1) x y) (j : Almost (m+1) y z) :
    Almost m x z := by
  obtain ⟨u,a,b⟩ := h
  obtain ⟨v,c,d⟩ := j
  refine ⟨u+v,(a.add c).mono (by omega),?_⟩
  rw [show x-z-(u+v) = (x-y-u)+(y-z-v) by ring]
  exact (b.add d).mono (by omega)
theorem scale (h : Almost m x y) {z : ℝ} {k : ℕ}
    (a : Above (-(k:ℤ)) z) (b : Below k z) (e : k+n ≤ m) :
    Almost n (z*x) (z*y) := by
  obtain ⟨u,c,d⟩ := h
  refine ⟨z*u,(a.mul c).mono (by omega),?_⟩
  rw [← mul_sub, ← mul_sub]
  exact (b.mul d).mono (by omega)
theorem sum {I : Type} [Fintype I] {f g : I → ℝ} (h : ∀ i, Almost m (f i) (g i))
    {k : ℕ} (hc : Fintype.card I ≤ 2^k) (e : k+n ≤ m) :
    Almost n (∑ i, f i) (∑ i, g i) := by
  choose z a b using h
  refine ⟨∑ i, z i, (Above.sum a).mono (by omega), ?_⟩
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact (Below.sum b hc).mono (by omega)
end Almost
open Filter
theorem tendsto_div_const (D : ℕ) (hD : 0 < D) :
    Tendsto (fun w : ℕ => w/D) atTop atTop :=
  tendsto_atTop.2 fun n =>
    (eventually_ge_atTop (n*D)).mono (fun _ h => (Nat.le_div_iff_mul_le hD).mpr h)
theorem eventually_exp (a b D : ℕ) (hD : 0 < D) :
    ∀ᶠ w : ℕ in atTop, a*w+b ≤ 2^(w/D) := by
  let d := D*2
  have hd : 0 < d := Nat.mul_pos hD (by decide)
  filter_upwards [(tendsto_div_const d hd).eventually
    (eventually_ge_atTop (a*d+b))] with w h
  let n := w/d
  change a*d+b ≤ n at h
  have hw : w ≤ d*(n+1) := by
    rw [mul_comm,add_mul,one_mul]
    exact (Nat.lt_div_mul_add hd).le
  calc
    a*w+b ≤ a*(d*(n+1))+b*(n+1) :=
      add_le_add (Nat.mul_le_mul_left _ hw) (Nat.le_mul_of_pos_right _ (by omega))
    _ ≤ 2^n * 2^n := by
      rw [← mul_assoc, ← add_mul]
      exact Nat.mul_le_mul (h.trans Nat.lt_two_pow_self.le) Nat.lt_two_pow_self
    _ ≤ _ := by
      rw [← pow_add]
      refine Nat.pow_le_pow_right (by decide) ?_
      have : n = w/D/2 := (Nat.div_div_eq_div_mul ..).symm
      omega
theorem div_lower (w D : ℕ) (hD : 0 < D) (hw : D ≤ w) :
    w ≤ (2*D)*(w/D) := by
  rw [mul_assoc,mul_comm D]
  have h : D ≤ w/D*D := Nat.le_mul_of_pos_left _ (Nat.div_pos hw hD)
  have := Nat.lt_div_mul_add (a := w) hD
  omega
namespace Polygon
open Crossing
variable {N w s k C B : ℕ}
public def Approx (P : Polygon N w s) (n d : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (t : I → Piece s),
    Fintype.card I ≤ 2^d ∧
    (∀ i, (t i).small (1000*w)) ∧
    ∀ x, Almost n (P.eval x) (∑ i, (t i).term x)
variable {P : Polygon N w s}
theorem Approx.of_thin {n d : ℕ} (h : Thin P.eval (100*w) (List.ofFn id))
    (hP : P.Small C) (hd : 2*C*w+1 ≤ 2^d) :
    P.Approx n d := by
  obtain ⟨t,ht,_,eq⟩ := h.expand 0 _ hP.eval_bound
  simp only [zpow_zero,one_mul] at eq
  exact ⟨_, inferInstance, t, by simpa, fun i => (ht i).mono (by omega),
    fun x => by rw [← eq]; exact Almost.refl ..⟩
theorem Approx.combine {n m d d₁ d₂ r cap : ℕ}
    (e : Fin r → ℤ) (he : ∀ i, |e i| ≤ cap)
    (Q : Fin r → Polygon N w s) (ha : ∀ i, (Q i).Approx m d₂)
    (hp : ∀ x, Almost (n+1) (P.eval x)
      (∑ i, (2:ℝ)^(e i) * ((Q i).eval x : ℝ)))
    (hr : r ≤ 2^d₁) (hd : d₁+d₂ ≤ d) (hm : cap + (d₁ + (n+1)) ≤ m) :
    P.Approx n d := by
  choose I fin t hc ht ha using ha
  let u (p : Sigma I) : Piece s :=
    { t p.1 p.2 with e := e p.1 + (t p.1 p.2).e }
  refine ⟨_, inferInstance, u, ?_, fun p => ht p.1 p.2, fun x => ?_⟩
  · rw [Fintype.card_sigma]
    refine (Finset.sum_le_sum (fun i _ => hc i)).trans ?_
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin]
    refine (Nat.mul_le_mul_right _ hr).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) hd
  · apply (hp x).trans
    rw [Fintype.sum_sigma]
    refine Almost.sum (fun i => ?_) (k := d₁) (by simpa) le_rfl
    have eq (j) : (u ⟨i,j⟩).term x = (2:ℝ)^(e i) * (t i j).term x := by
      change (2:ℝ)^(e i + (t i j).e) * ((t i j).eval _ : ℝ) = _
      rw [zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num), mul_assoc]
      rfl
    simp only [eq, ← Finset.mul_sum]
    have hb := abs_le.mp (he i)
    exact (ha i x).scale ((Above.pow _).mono hb.1) ((Below.pow _).mono hb.2) hm
theorem Spot.approx (spot : P.Spot k) (hP : P.Small C) (hk : k ≤ w)
    {r prec n m d d₁ d₂ : ℕ}
    (t : Fin r → Term k) (ht : ∀ i, (t i).Small B)
    (htest : ∀ z, Almost prec (spot.test z)
      (∑ i, (2:ℝ)^(t i).e * (spot.resolved (t i) z : ℝ)))
    (ih : ∀ Q : Polygon N w s,
      Q.Small (C+4*B+4) → Q.energy + k ≤ P.energy → Q.Approx m d₂)
    (hr : r ≤ 2^d₁) (hd : d₁+d₂ ≤ d)
    (hp : C*w + (C*w + (n+1)) ≤ prec)
    (hm : B*k + (d₁ + (n+1)) ≤ m) :
    P.Approx n d := by
  choose Q hQ he eq using fun i => spot.child (t i) hk hP (ht i)
  refine Approx.combine (fun i => (t i).e) (fun i => (ht i).1) Q
    (fun i => ih _ (hQ i) (he i)) ?_ hr hd hm
  intro x
  rw [spot.eval_test]
  simp only [eq, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin r)))]
  refine Almost.sum (fun y => ?_) hP.card le_rfl
  have hb : |spot.kernel (x,y)| ≤ 2^(C*w) := by
    unfold Spot.kernel
    split
    · exact hP.weight _
    · rw [abs_zero]; positivity
  simp only [mul_left_comm _ (spot.kernel (x,y) : ℝ), ← Finset.mul_sum]
  exact (htest _).scale ((Above.int _).mono (by omega)) (Below.int hb) hp
private theorem depth_lemma (cross : CrossingRule) (N J : ℕ)
    (hJ : 0 < J) (hN : N*N ≤ J) (depth : ℕ) :
    ∀ (C A D : ℕ), 0 < D → ∀ᶠ w in atTop,
      ∀ s : ℕ, 0 < s → s ≤ N →
      ∀ P : Polygon N w s, P.Small C → P.energy < depth * (w/J) →
        P.Approx (A*w) (w/D) := by
  induction depth with
  | zero => simp
  | succ depth ih =>
    intro C A D hD
    let R := (C+C+A+1) * (2*J)
    obtain ⟨B,hcross⟩ := cross R (D*2) (by omega)
    have hchild := ih (C+4*B+4) (B+A+2) (D*2) (by omega)
    filter_upwards [(tendsto_div_const J hJ).eventually hcross,
      hchild, eventually_ge_atTop J, eventually_exp (2*C+100) 2 D hD] with w hw child ge grows
    intro s hs hsN P hP hen
    let k := w/J
    have hk : k ≤ w := Nat.div_le_self ..
    have hwpos : 0 < w := hJ.trans_le ge
    by_cases plan : Noncrossing (P.web.Fat k)
    · have hkN : (N*N)*k ≤ w :=
        (Nat.mul_le_mul_right k hN).trans (Nat.mul_div_le ..)
      rw [add_mul] at grows
      have gd : w/D ≤ w := Nat.div_le_self ..
      have save := grows.trans (Nat.pow_le_pow_right (by decide)
        (show w/D ≤ 35*w by omega))
      exact Approx.of_thin (hP.thin hkN hs hsN save plan) hP (by omega)
    obtain ⟨S⟩ := spot plan
    obtain ⟨r,t,hr,ht,test⟩ := hw
    have kd : k/(D*2) ≤ w/(D*2) := Nat.div_le_div_right hk
    refine S.approx hP hk (prec := R*k) (m := (B+A+2)*w) (d₂ := w/(D*2))
      t ht ?_ ?_ hr ?_ ?_ ?_
    · intro z
      obtain ⟨v,hv⟩ := test (S.a z) (S.b z) (S.c z) (S.d z)
      refine ⟨(2:ℝ)^((R*k : ℕ) : ℤ) * v, ⟨v,rfl⟩, ?_⟩
      rw [Below,zpow_neg,zpow_natCast,Spot.test]
      push_cast
      exact hv
    · intro Q hQ drop
      rw [Nat.succ_mul] at hen
      exact child s hs hsN Q hQ (Nat.add_lt_add_iff_right.mp (drop.trans_lt hen))
    · change k/(D*2)+_ ≤ _
      rw [← Nat.div_div_eq_div_mul w] at kd ⊢
      omega
    · calc
        _ ≤ (C+C+A+1)*w := by rw [add_mul,add_mul,add_mul]; omega
        _ ≤ R*k := by
          rw [show R*k = (C+C+A+1)*(2*J*k) from mul_assoc ..]
          exact Nat.mul_le_mul_left _ (div_lower w J hJ ge)
    · change _ + (k/(D*2) + _) ≤ _
      rw [add_mul,add_mul]
      have := Nat.mul_le_mul_left B hk
      have := (Nat.div_le_self k (D*2)).trans hk
      omega
theorem straighten (cross : CrossingRule) (N C A : ℕ) :
    ∀ᶠ w in atTop,
      ∀ s : ℕ, 0 < s → s ≤ N →
      ∀ P : Polygon N w s, P.Small C → P.Approx (A*w) w := by
  let J := N*N+1
  have hJ : 0 < J := Nat.succ_pos _
  let cap := (N*N) * (32 * (N*N))
  filter_upwards [depth_lemma cross N J hJ (Nat.le_succ _) (cap*(2*J)+1)
    C A 1 (by decide), eventually_ge_atTop J] with w h hw
  intro s hs hsN P hP
  have he : P.energy < (cap*(2*J)+1) * (w/J) := calc
    _ ≤ (N*N) * (32*w*(N*N)) := energy_le P.web hP.load
    _ = cap*w := by unfold cap; ring
    _ ≤ cap*(2*J) * (w/J) := by
      rw [mul_assoc cap]
      exact Nat.mul_le_mul_left _ (div_lower w J hJ hw)
    _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.div_pos hw hJ)
  simpa using h s hs hsN P hP he
end Polygon
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchFinish ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Patch
theorem clip {I : Type} [Fintype I]
    (x : ℤ) (e : I → ℤ) (f : I → ℝ) {b w : ℕ}
    (hx : |x| ≤ 2^b) (ha : ∀ i, Above (e i) (f i)) (hb : ∀ i, Below (e i+b) (f i))
    (hc : Fintype.card I ≤ 2^w)
    (l h m : ℕ) (hm : b+w+2 ≤ m)
    (approx : Almost (l+h) x (∑ i, f i)) :
    ∃ y z : ℤ, |y| ≤ 2^m ∧ |z| ≤ 2^m ∧
      (x : ℝ) =
        (∑ i : {i // -(l:ℤ) ≤ e i ∧ e i ≤ h}, f i) +
        ((2:ℝ)^(-(l:ℤ)) * y + (2:ℝ)^(h:ℤ) * z) := by
  let mid := ∑ i : {i // -(l:ℤ) ≤ e i ∧ e i ≤ h}, f i
  let low (i) := if e i < -(l:ℤ) then f i else 0
  let high (i) := if (h:ℤ) < e i then f i else 0
  have sum_eq : ∑ i, f i = mid + (∑ i, low i) + ∑ i, high i := by
    have eq : mid = ∑ i, if -(l:ℤ) ≤ e i ∧ e i ≤ h then f i else 0 :=
      Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
        (fun i hi => if_neg (fun z => hi ⟨⟨_,z⟩,rfl⟩))
        (fun i => (if_pos i.property).symm)
    rw [eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold low high
    split_ifs <;> first | omega | simp
  have ma : Above (-(l:ℤ)) mid := Above.sum (fun i => (ha i).mono i.property.1)
  have mb : Below ((w:ℤ)+((h:ℤ)+b)) mid :=
    Below.sum (fun (i : {i // -(l:ℤ) ≤ e i ∧ e i ≤ h}) => (hb i).mono (add_le_add i.property.2 le_rfl))
      ((Fintype.card_subtype_le _).trans hc)
  rw [sum_eq] at approx
  obtain ⟨u,ua,ub⟩ := approx
  let hi := u + ∑ i, high i
  let lo := (x:ℝ) - mid - hi
  have hia : Above (h:ℤ) hi := (ua.mono (by omega)).add (Above.sum (fun i => by
    unfold high
    split
    · exact (ha i).mono (by omega)
    · exact Above.zero _))
  have loa : Above (-(l:ℤ)) lo :=
    (((Above.int x).mono (by omega)).sub ma).sub (hia.mono (by omega))
  have lob : Below ((w:ℤ)+(-(l:ℤ)+b)+1) lo := by
    rw [show lo = ((x:ℝ)-(mid + (∑ i, low i) + ∑ i, high i)-u) + ∑ i, low i
        by unfold lo hi; ring]
    refine Below.add (ub.mono (by omega)) (Below.sum (fun i => ?_) hc)
    unfold low
    split
    · exact (hb i).mono (by omega)
    · exact Below.zero _
  have hib : Below ((w:ℤ)+((h:ℤ)+b)+1+1) hi := by
    rw [show hi = ((x:ℝ)-mid)-lo by unfold lo; ring]
    exact (((Below.int hx).mono (by omega)).sub mb).sub (lob.mono (by omega))
  obtain ⟨y,by',ey⟩ := strip (n := m) loa (lob.mono (by omega))
  obtain ⟨z,bz,ez⟩ := strip (n := m) hia (hib.mono (by omega))
  refine ⟨y,z,by',bz,?_⟩
  change _ = mid + _
  rw [← ey, ← ez]
  unfold lo
  ring
variable {K M L H w s : ℕ}
theorem edge_expansion (hs : 0 < s) (hsK : s ≤ 4*K)
    (τ : Bdy w s → ℤ) (b : ∀ x, |τ x| ≤ 2^(M*w))
    (e : ℤ) (he : e = -((L*w : ℕ) : ℤ) ∨ e = ((H*w : ℕ) : ℤ)) :
    ∃ t : Fin (M*w+1) → Piece s,
      (∀ i, (t i).Bounds K M L H w) ∧
      ∀ x, (2:ℝ)^e * τ x = ∑ i, (t i).term x := by
  obtain ⟨t,tw,te,eq⟩ := (thin_wide τ hs).expand e _ b
  have widen : 3*(2*w*s)+2*w ≤ 1000*(K+1)*w := by
    have : w*s ≤ 4*(K*w) := calc
      _ ≤ w*(4*K) := Nat.mul_le_mul_left _ hsK
      _ = _ := by ring
    rw [mul_assoc 2, mul_assoc 1000, add_mul,one_mul]
    omega
  refine ⟨t,fun i => ?_,eq⟩
  have ilo : 0 ≤ (i.val:ℤ) := by omega
  have ihi : (i.val:ℤ) ≤ (M:ℤ)*w := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have lo : 0 ≤ (L:ℤ)*w := by exact_mod_cast Nat.zero_le _
  have hi : 0 ≤ (H:ℤ)*w := by exact_mod_cast Nat.zero_le _
  simp only [Nat.cast_mul] at he
  refine ⟨?_, ?_, (tw i).mono widen, ?_⟩
  · rw [te, neg_mul]; omega
  · rw [te, add_mul]; omega
  · rw [te, add_mul, neg_mul]
    intro h₁ h₂
    exfalso
    omega
theorem Polygon.Approx.exact_expansion {N : ℕ} {P : Polygon N w s}
    (ha : P.Approx ((L+H)*w) w)
    (hp : P.Small K) (hs : 0 < s) (hsK : s ≤ 4*K)
    (hm : 12000*K*w+w+2 ≤ M*w) :
    ∃ (J : Type) (_ : Fintype J) (u : J → Piece s),
      Fintype.card J ≤ 2^w + 2*(M*w+1) ∧
      (∀ i, (u i).Bounds K M L H w) ∧
      ∀ x, (P.eval x : ℝ) = ∑ i, (u i).term x := by
  rw [add_mul] at ha
  obtain ⟨I,_,t,hc,ht,eq⟩ := ha
  have hx (x) : |P.eval x| ≤ 2^(12000*K*w) :=
    (hp.eval_bound x).trans (pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_right _ (by omega)))
  have hb i (x : Bdy w s) :
      Below ((t i).e + ((12000*K*w : ℕ) : ℤ)) ((t i).term x) := by
    refine (Below.pow (t i).e).mul (Below.int ?_)
    refine (Map.abs_partition_le _ _ _ _ (ht i)).trans (pow_le_pow_right₀ (by decide) ?_)
    rw [Nat.card_fin]
    have hn : (t i).n ≤ 12*K := (t i).size.trans (by omega)
    exact (Nat.mul_le_mul_left (1000*w) hn).trans (by exact le_of_eq (by ring))
  choose y z hy hz dec using fun x =>
    clip (P.eval x) (fun i => (t i).e) (fun i => (t i).term x) (hx x)
      (fun i => ⟨_,rfl⟩) (fun i => hb i x) hc (L*w) (H*w) (M*w) hm (eq x)
  obtain ⟨a,ba,ey⟩ := edge_expansion (L := L) (H := H) hs hsK y hy _ (.inl rfl)
  obtain ⟨b,bb,ez⟩ := edge_expansion (L := L) (H := H) hs hsK z hz _ (.inr rfl)
  let R := {i : I // -((L*w : ℕ) : ℤ) ≤ (t i).e ∧ (t i).e ≤ ((H*w : ℕ) : ℤ)}
  refine ⟨_, inferInstance, Sum.elim (fun i : R => t i) (Sum.elim a b), ?_, ?_, ?_⟩
  · rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,two_mul]
    exact add_le_add ((Fintype.card_subtype_le _).trans hc) le_rfl
  · rintro (i|i|i)
    · change (t i).Bounds ..
      have mem := i.property
      simp only [Nat.cast_mul] at mem
      refine ⟨by rw [neg_mul]; exact mem.1, mem.2.trans ?_, (ht i).mono ?_, fun _ _ => ht i⟩
      · exact_mod_cast Nat.mul_le_mul_right w (Nat.le_add_right H M)
      · exact Nat.mul_le_mul_right _ (by omega)
    · exact ba i
    · exact bb i
  · intro x
    rw [dec, ey, ez, Fintype.sum_sum_type,Fintype.sum_sum_type]
    rfl
section mask
variable {V : Type} (w : ℕ) (r : V → LocalRule) (leg : Fin s → Dart V)
public def Keeps (v : V) (a : (r v).state) : Prop :=
  ∀ p, (v,p) ∈ Set.range leg → Fits w ((r v).msg a p)
open Classical in
public def mask (v : V) : LocalRule :=
  { r v with wt := fun a => if Keeps w r leg v a then (r v).wt a else 0 }
theorem mask_small (v : V) {d : ℕ} (h : (r v).Small d) :
    (mask w r leg v).Small d := by
  refine ⟨h.card,h.fst,h.snd,fun a => ?_⟩
  dsimp [mask]
  split
  · exact h.wt _
  · simp
theorem mask_id (h : ∀ v, (r v).Small w) :
    mask w r leg = r := by
  have key (v a) : Keeps w r leg v a := fun p _ => ⟨(h v).fst a p, (h v).snd a p⟩
  funext v
  simp [mask,key]
public def Legal (x : Fin s → ℕ × ℕ) : Prop := ∀ i, Fits w (x i)
theorem to_bdy (x : Fin s → ℕ × ℕ) (hx : Legal w x) :
    ∃ y : Bdy w s, x = encode y :=
  ⟨fun i => (⟨_,(hx i).1⟩, ⟨_,(hx i).2⟩), rfl⟩
open Classical in
theorem partition_mask [Finite V] (G : Map V) (x : Fin s → ℕ × ℕ) :
    G.partition (mask w r leg) leg x =
      if Legal w x then G.partition r leg x else 0 := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite (∀ v, (r v).state)
  change (∑ᶠ a : ∀ v, (r v).state,
    if G.Matched leg x (LocalRule.messages r a)
    then ∏ᶠ v, (mask w r leg v).wt (a v)
    else 0) = _
  simp only [finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype]
  by_cases hx : Legal w x
  · rw [if_pos hx, Map.partition_eq]
    apply Finset.sum_congr rfl
    intro a _
    split
    next ha =>
      refine Finset.prod_congr rfl (fun v _ => if_pos ?_)
      rintro p ⟨i,hi⟩
      change Fits w (LocalRule.messages r a (v,p))
      rw [← hi, ha.leg]
      exact hx i
    next => rfl
  · rw [if_neg hx]
    obtain ⟨i,hi⟩ := not_forall.mp hx
    apply Finset.sum_eq_zero
    intro a _
    split
    next ha =>
      refine Finset.prod_eq_zero (Finset.mem_univ (leg i).1) (if_neg ?_)
      intro h
      apply hi
      rw [← ha.leg]
      exact h (leg i).2 ⟨i,rfl⟩
    next => rfl
public def Piece.masked (t : Piece s) : Piece s :=
  { t with rule := mask w t.rule t.leg }
theorem Piece.Bounds.masked {t : Piece s} (h : t.Bounds K M L H w) :
    (t.masked w).Bounds K M L H w :=
  ⟨h.lower,h.upper,fun v => mask_small _ _ _ _ (h.wide v),
   fun a b v => mask_small _ _ _ _ (h.narrow a b v)⟩
end mask
end Patch
open Patch Filter
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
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
public instance inst_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Loom_finite_0 : ∀ {s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom s), Finite self.R := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.finite
public instance inst_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Loom_finiteD_1 : ∀ {s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom s), Finite self.D := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.finiteD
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
public instance inst_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Bus_finite_0 : ∀ {s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus s), Finite self.D := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.finite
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
public instance inst_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Bus_Snapshot_finite_0 : ∀ {s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale} {B : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus s} {x : s.Input} (self : B.Snapshot x), Finite self.V := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Snapshot.finite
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
public instance inst_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Bus_Run_finite_0 : ∀ {s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale} {B : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus s} {x : s.Input} {t : B.Deal x} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Run t) (p : s.pid), Finite (self.V p) := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Run.finite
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
  row_fast : row.Fast s.mesoWidth s.loomBudget
  test : Test s.mesoWidth row.env.src s.loomBudget L.test
  mark : Bit s.mesoWidth row.src s.loomBudget L.mark
  label : (Soup.inputCodec s).Easy s.mesoWidth row.src s.loomBudget L.label
  weight : Digits s.mesoWidth row.src s.loomBudget L.weight
  exp : Digits s.mesoWidth row.src s.loomBudget L.exp
  exp_small (r) : (L.exp r).natAbs ≤ 2^s.loomBudget
  charge (d) : Digits s.mesoWidth row.src s.loomBudget (fun r => L.charge r d)
  charge_small (r d) : (L.charge r d).natAbs ≤ 2^s.loomBudget
variable {L : Loom s} {row : Codec L.R}
private theorem row_fast_ps (h : L.Fast row) (P : L.CutParams)
    (hn : ∀ {σ : Type} {S : Signals σ} {f : σ → L.R}, row.Easy s.mesoWidth S 0 f →
      ((Codec.fin s.mesoNames)).Easy s.mesoWidth S 0 (fun i => P.name (f i))) :
    (((row.prod P.sep.codec).env).subtype P.good).Fast s.mesoWidth (s.B (10^200)) := by
  let σ := Env P.Color
  let src := (row.prod P.sep.codec).env.src
  have self : (row.prod P.sep.codec).env.Easy s.mesoWidth src 0 id := .id _
  have first : row.env.Easy s.mesoWidth src 0 (fun e : σ => e.map Prod.fst) :=
    easy_env_iff.mpr ⟨self.self.fst, fun i => (self.nbr i).fst.fst.prod (self.nbr i).snd⟩
  have second : (((Codec.fin s.mesoNames)).prod P.sep.codec).env.Easy s.mesoWidth src 0
      (fun e : σ => e.map fun p => (P.name p.1,p.2)) :=
    easy_env_iff.mpr ⟨(hn self.self.fst).prod self.self.snd, fun i =>
      ((hn (self.nbr i).fst.fst).prod (self.nbr i).fst.snd).prod (self.nbr i).snd⟩
  have t := (h.test.comp first).and (P.sep.test_easy.comp second)
  exact (((h.row_fast.prod P.sep.fast).env).subtype t).mono (by
    simp only [Nat.mul_zero, Nat.zero_add]
    have hr := h.row_fast.len_le
    have hsp := P.sep.fast.len_le
    have h2 : s.loomBudget ≤ s.B (10^100) := s.B_mono (ten_pow_le (by decide))
    have hmb : s.mesoBudget = s.B (10^100) := rfl
    have hp : 1 ≤ s.B (10^100) := s.B_pos (10^100)
    calc
      5 * (s.loomBudget + s.mesoBudget + 1) + 24 + (s.loomBudget + s.mesoBudget + 1) + 1 ≤ 45 * s.B (10^100) := by omega
      _ ≤ s.B (10^200) := s.mul_B_le_ten ((by decide : 45 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide))
private theorem ticket_easy {σ : Type} {S : Signals σ} {b : σ → Bool} {a : σ → s.pid × Bool}
    (hb : Bit s.mesoWidth S s.loomBudget b) (ha : (Soup.inputCodec s).Easy s.mesoWidth S s.loomBudget a)
    (v : Bool → ℤ) (hv : ∀ i, (v i).natAbs ≤ 1) :
    ((bool.prod (Soup.inputCodec s))).Emits s.mesoWidth S (s.loomBudget+1+(s.loomBudget+1)) (fun x => ticket (v (b x)) (a x)) := by
  have key (p : Bool) : ((bool.prod (Soup.inputCodec s))).Easy s.mesoWidth S (s.loomBudget+1) (fun x => (p,a x)) :=
    Easy.prod (.const _) (ha.mono (Nat.le_succ _))
  have bound (i) : (v i).natAbs ≤ 2^(s.loomBudget+1) := (hv i).trans (Nat.one_le_pow _ _ (by decide))
  exact Emits.add
    (.single (key true) (fun i => hb.map (fun j => (v j).testBit i))
      (fun x => bound _) (Nat.zero_lt_succ _))
    (.single (key false) (fun i => hb.map (fun j => (-v j).testBit i))
      (fun x => by simpa using bound (b x)) (Nat.zero_lt_succ _))
private theorem tiny_fast (h : L.Fast row) : (tiny L.D).Fast s.mesoWidth s.loomBudget := by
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
    (hn : ∀ {σ : Type} {S : Signals σ} {f : σ → L.R}, row.Easy s.mesoWidth S 0 f →
      ((Codec.fin s.mesoNames)).Easy s.mesoWidth S 0 (fun i => P.name (f i))) :
    P.soup.FastA := by
  let color := row.prod P.sep.codec
  let dart := color.prod port
  let rowC := color.env.subtype P.good
  let coord := ((bool.prod (Soup.inputCodec s))).sum ((tiny L.D).sum (dart.prod dart))
  have rk : row.len * 0 + s.loomBudget ≤ s.loomBudget := by rw [Nat.mul_zero, Nat.zero_add]
  have kc : s.loomBudget ≤ (s.B (10^200)) := s.B_mono (ten_pow_le (by decide))
  have input : rowC.Easy s.mesoWidth rowC.src 0 id := .id _
  have self : color.env.Easy s.mesoWidth rowC.src 0 (fun r : P.Row => r.val) := input.val
  have base : row.Easy s.mesoWidth rowC.src 0 P.base := self.self.fst
  refine ⟨{
    row := rowC
    key := (Codec.fin s.mesoNames)
    coord := coord
    row_fast := row_fast_ps h P hn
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
    have hk1 : 1 ≤ s.loomBudget := s.B_pos (10^20)
    calc
      (Nat.clog 2 s.mesoNames + 3) * 3 ≤ (s.loomBudget + 3) * 3 := by omega
      _ ≤ 12 * s.loomBudget := by omega
      _ ≤ (s.B (10^200)) := s.mul_B_le_ten ((by decide : 12 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide)
  · have r : ((bool.prod (Soup.inputCodec s))).Fast s.mesoWidth s.loomBudget :=
      (fast_bool.prod ((fast_word _).prod fast_bool)).mono (by
        rw [Nat.card_fin]
        have hL : s.L ≤ s.B (10^10) := s.L_le_B_ten (by decide)
        calc
          1 + (s.L + 1 + 1) + 1 ≤ 5 * s.B (10^10) := by have := s.B_pos (10^10); omega
          _ ≤ s.B (10^20) := s.mul_B_le_ten ((by decide : 5 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
    have d := (h.row_fast.prod P.sep.fast).prod fast_port
    refine (r.sum ((tiny_fast h).sum (d.prod d))).mono ?_
    have hmb : s.mesoBudget = s.B (10^100) := rfl
    have hk100 : s.loomBudget ≤ s.B (10^100) := s.B_mono (ten_pow_le (by decide))
    have hp100 : 1 ≤ s.B (10^100) := s.B_pos _
    calc
      3 * (s.loomBudget + (3 * (s.loomBudget + (s.loomBudget + s.B (10^100) + 1 + 3 + 1 + (s.loomBudget + s.B (10^100) + 1 + 3 + 1) + 1)) + 5)) + 5
          ≤ 200 * s.B (10^100) := by omega
      _ ≤ (s.B (10^200)) := s.mul_B_le_ten ((by decide : 200 ≤ 10^3).trans (ten_pow_le_horizon (by decide))) (by decide)
  · let := Fintype.ofFinite L.D
    have m := ticket_easy ((h.mark.comp base).mono rk) ((h.label.comp base).mono rk)
      (fun b => if b then 1 else 0) (by decide)
    have c : (tiny L.D).Emits s.mesoWidth rowC.src s.loomBudget (fun r => L.charge (P.base r)) :=
      Emits.dense (fun d => ((h.charge d).comp base).mono rk)
        (fun r d => h.charge_small _ _) (by
          rw [← Nat.card_eq_fintype_card]
          exact h.dim.trans (s.B_mono (ten_pow_pos 20)))
    have p (i) : (dart.prod dart).Easy s.mesoWidth rowC.src 1 (fun r => P.sock r i) :=
      ((self.self.prod (.const i)).prod (self.nbr i)).mono (by decide)
    refine (m.sumElim (c.sumElim (emits_socketCharge p le_rfl))).mono ?_
    have h1 : 1 ≤ s.loomBudget := s.B_pos _
    calc
      (s.loomBudget + 1 + (s.loomBudget + 1)) + (s.loomBudget + 4 * (1 + 1)) ≤ 15 * s.loomBudget := by omega
      _ ≤ (s.B (10^200)) := s.mul_B_le_ten ((by decide : 15 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide)
  · exact ((ticket_easy (.const true) (.id _) (fun _ => -1) (by decide)).inl _).mono (by
      have h1 : 1 ≤ s.loomBudget := s.B_pos _
      calc
        s.loomBudget + 1 + (s.loomBudget + 1) ≤ 4 * s.loomBudget := by omega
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
theorem narrow (h : B.Small) : (tiny B.kit.R).len ≤ max 4 s.mesoWidth :=
  le_trans (h.tile_len.trans (s.B_mono (by omega : 200 ≤ 1000))) (le_max_right _ s.mesoWidth)
variable {σ : Type} {S : Signals σ}
theorem preamble (h : B.Small) {r : σ → B.Record} (hr : B.recordCodec.Easy s.mesoWidth S 0 r) :
    Test s.mesoWidth S (s.B (10^9)) (fun x => B.Preamble (r x)) := by
  have first (a) : Bit s.mesoWidth S 0 (fun x => s.headerBit (r x).1 a) := hr.fst _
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
    (hd : (B.recordCodec.prod port).Easy s.mesoWidth S 0 d)
    (hd' : (B.recordCodec.prod port).Easy s.mesoWidth S 0 d') :
    Test s.mesoWidth S (s.B (10^10)) (fun x => B.Linked (d x) (d' x)) := by
  have tiles := (hd.fst.snd.prod hd.snd).prod (hd'.fst.snd.prod hd'.snd)
  have hr := hd.fst.fst
  have hr' := hd'.fst.fst
  have gate (p : Dart B.kit.R × Dart B.kit.R → Prop) :
      Test s.mesoWidth S 1 (fun x => p (B.forget (d x), B.forget (d' x))) :=
    (tiles.gate_test (by
      apply le_trans _ (le_max_right _ _)
      simp only [len_prod, len_port]
      change (tiny B.kit.R).len + 2 + ((tiny B.kit.R).len + 2) ≤ s.mesoWidth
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
    Test s.mesoWidth B.recordCodec.env.src s.loomBudget B.loom.test := by
  have hr : B.recordCodec.env.Easy s.mesoWidth B.recordCodec.env.src 0 id := .id _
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
  have r : B.recordCodec.Easy s.mesoWidth src 0 id := .id _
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
  have hQR_K : ((s.B (10^9)) + 2) * ((s.B (10^9)) + (s.B (10^10)) + 4) ≤ s.loomBudget := by
    have h1 : 1 ≤ (s.B (10^10)) := s.B_pos (10^10)
    have ha : (s.B (10^9)) + 2 ≤ 3 * (s.B (10^10)) := by omega
    have hb : (s.B (10^9)) + (s.B (10^10)) + 4 ≤ 6 * (s.B (10^10)) := by omega
    calc
      ((s.B (10^9)) + 2) * ((s.B (10^9)) + (s.B (10^10)) + 4) ≤ (3 * (s.B (10^10))) * (6 * (s.B (10^10))) := Nat.mul_le_mul ha hb
      _ = 18 * ((s.B (10^10)) * (s.B (10^10))) := by ring
      _ ≤ 18 * s.B (10^11) := Nat.mul_le_mul_left 18
        (s.B_mul_B_le_ten (a := 10) (b := 10) (c := 11) (by decide) (by decide))
      _ ≤ s.loomBudget := s.mul_B_le_ten ((by decide : 18 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide)
  have hQZ_K : ((s.B (10^9)) + 2) * (1 + ((s.B (10^9)) + (s.B (10^12)) + 1) + 2) ≤ s.loomBudget := by
    have h1 : 1 ≤ (s.B (10^12)) := s.B_pos (10^12)
    have ha : (s.B (10^9)) + 2 ≤ 3 * (s.B (10^12)) := by omega
    have hb : 1 + ((s.B (10^9)) + (s.B (10^12)) + 1) + 2 ≤ 6 * (s.B (10^12)) := by omega
    calc
      ((s.B (10^9)) + 2) * (1 + ((s.B (10^9)) + (s.B (10^12)) + 1) + 2) ≤ (3 * (s.B (10^12))) * (6 * (s.B (10^12))) := Nat.mul_le_mul ha hb
      _ = 18 * ((s.B (10^12)) * (s.B (10^12))) := by ring
      _ ≤ 18 * s.B (10^13) := Nat.mul_le_mul_left 18
        (s.B_mul_B_le_ten (a := 12) (b := 12) (c := 13) (by decide) (by decide))
      _ ≤ s.loomBudget := s.mul_B_le_ten ((by decide : 18 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide)
  have mark : Bit s.mesoWidth src 1 (fun t => B.marked t.2) :=
    (r.snd.gate h.narrow B.marked).mono (by rw [Nat.mul_zero])
  have anchor : Test s.mesoWidth src (s.B (10^9)) (fun t => B.marked t.2 ∧ t.1.1 = s.origin) :=
    (mark.test.and (r.fst.fst.eq_const s.origin)).mono (by
      rw [s.pid_len]
      have hL := s.L_le_B_ten (c := 8) (by decide)
      have h1 := s.B_pos (10^8)
      calc
        _ ≤ 10 * s.B (10^8) := by omega
        _ ≤ (s.B (10^9)) := s.mul_B_le_ten ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
  have shift : Digits s.mesoWidth src (s.B (10^10)) (fun t => s.shift t.1.2.2) :=
    (r.fst.snd.snd.fin_val.cast.neg (s.B (10^9))
      (fun _ => (pin_bound _).trans hD_le)).mono (by
        have h1 := s.B_pos (10^9)
        calc
          _ ≤ 10 * (s.B (10^9)) := by omega
          _ ≤ (s.B (10^10)) := s.mul_B_le_ten ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
  have offset (d : B.D) : Digits s.mesoWidth src (s.B (10^12)) (fun t => B.offset t.1.2.2 d) := by
    have a : Digits s.mesoWidth src 0 (fun _ => B.gate.slope d) := .const _
    have b : Digits s.mesoWidth src 0 (fun _ => B.gate.limit d) := .const _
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
  have zero : Digits s.mesoWidth src 0 (fun _ => 0) := .const _
  have tile (d : B.D) : Digits s.mesoWidth src 1 (fun t => B.kit.charge t.2 d) :=
    (r.snd.gate_digits h.narrow (fun v => B.kit.charge v d)).mono (by rw [Nat.mul_zero])
  have le : 2^(s.B (10^9)) ≤ 2^s.loomBudget := Nat.pow_le_pow_right (by decide) (s.B_mono (ten_pow_le (by decide)))
  refine {
    dim := h.dim
    row_fast := (s.fast_headerCodec.prod (fast_short h.narrow)).mono (by
      have ht : (tiny B.kit.R).len ≤ (s.B (10^9)) := h.tile_len.trans (s.B_mono (le_trans (by omega : 200 ≤ 10^3) (ten_pow_le (by decide))))
      have hp : 1 ≤ (s.B (10^9)) := s.B_pos (10^9)
      calc
        (s.B (10^9)) + ((tiny B.kit.R).len + 1) + 1 ≤ 10 * (s.B (10^9)) := by omega
        _ ≤ s.loomBudget := s.mul_B_le_ten ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
    test := h.test
    mark := mark.mono (s.B_pos _)
    label := (r.fst.fst.prod r.fst.snd.fst).mono (Nat.zero_le _)
    weight := (r.snd.gate_digits h.narrow B.kit.wt).mono (by rw [Nat.mul_zero]; exact s.B_pos _)
    exp := ((Digits.ite anchor shift zero).add (tile B.gate.τ) (s.B (10^9)) h.exp_bound).mono (by
      have h1 : 1 ≤ (s.B (10^10)) := s.B_pos (10^10)
      calc
        ((s.B (10^9)) + 2) * ((s.B (10^9)) + (s.B (10^10)) + 0 + 1 + 1 + 2) ≤ ((s.B (10^9)) + 2) * ((s.B (10^9)) + (s.B (10^10)) + 4) := Nat.mul_le_mul le_rfl (by omega)
        _ ≤ s.loomBudget := hQR_K)
    exp_small := fun t => (h.exp_bound t).trans le
    charge := fun d => ?_
    charge_small := fun t d => (h.charge_bound t d).trans le
  }
  have bonus : Digits s.mesoWidth src ((s.B (10^9))+(s.B (10^12))+0+1) (fun t => B.bonus B.offset t d) :=
    (Digits.ite anchor (offset d) zero).congr (by intro t; rw [Bus.bonus]; split <;> rfl)
  exact ((tile d).add bonus (s.B (10^9)) (fun t => h.charge_bound t d)).mono hQZ_K
end Small
end Bus
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLRealize ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open scoped Classical
variable {σ τ α β I : Type}
variable {S : Signals σ} {w k l m : ℕ}
variable {J : Type}
namespace WirePlan
public abbrev Ref (I : Type) (k : ℕ) := Bool ⊕ I ⊕ Fin k
public def read (u : I → Bool) (t : Fin k → Bool) : Ref I k → Bool :=
  Sum.elim id (Sum.elim u t)
end WirePlan
open WirePlan (Ref read)
public structure WirePlan (I J : Type) (w k : ℕ) where
  arg : Fin k → Fin (max 4 w) → Ref I k
  op : Fin k → (Fin (max 4 w) → Bool) → Bool
  out : J → Ref I k
  trace : (I → Bool) → Fin k → Bool
  trace_iff (u : I → Bool) (t : Fin k → Bool) :
    t = trace u ↔ ∀ i, t i = op i (fun j => read u t (arg i j))
namespace WirePlan
public def eval (P : WirePlan I J w k) (u : I → Bool) (j : J) : Bool :=
  read u (P.trace u) (P.out j)
private def fromIn (k : ℕ) : Bool ⊕ I → Ref I k := Sum.map id Sum.inl
private theorem read_fromIn (u : I → Bool) (t : Fin k → Bool) (a : Bool ⊕ I) :
    read u t (fromIn k a) = Sum.elim id u a := by cases a <;> rfl
private theorem blank (w k : ℕ) (outs : J → Bool ⊕ I) :
    ∃ P : WirePlan I J w k, ∀ u j, P.eval u j = Sum.elim id u (outs j) :=
  ⟨{ arg := fun _ _ => .inl false
     op := fun _ _ => false
     out := fun j => fromIn k (outs j)
     trace := fun _ _ => false
     trace_iff := fun _ _ => funext_iff }, fun _ _ => read_fromIn ..⟩
private def extend (b : Bool) (u : I → Bool) : Option I → Bool :=
  (·.elim b u)
private def shift : Ref (Option I) k → Ref I (k+1)
  | .inl b => .inl b
  | .inr (.inl none) => .inr (.inr 0)
  | .inr (.inl (some i)) => .inr (.inl i)
  | .inr (.inr g) => .inr (.inr g.succ)
private theorem read_shift (u : I → Bool) (t : Fin (k+1) → Bool) (a : Ref (Option I) k) :
    read u t (shift a) = read (extend (t 0) u) (Fin.tail t) a := by
  rcases a with (_|((_|_)|_)) <;> rfl
private theorem cons (A : Fin (max 4 w) → Bool ⊕ I)
    (f : (Fin (max 4 w) → Bool) → Bool)
    (P : WirePlan (Option I) J w k) :
    ∃ Q : WirePlan I J w (k+1), ∀ u,
      Q.eval u = P.eval (extend (f (fun i => Sum.elim id u (A i))) u) := by
  let b (u : I → Bool) := f (fun i => Sum.elim id u (A i))
  let v (u : I → Bool) := extend (b u) u
  let tr (u : I → Bool) : Fin (k+1) → Bool := Fin.cons (b u) (P.trace (v u))
  refine ⟨{ arg := Fin.cons (fun i => fromIn _ (A i)) (fun g i => shift (P.arg g i))
            op := Fin.cons f P.op
            out := fun j => shift (P.out j)
            trace := tr
            trace_iff := ?_ }, ?_⟩
  swap
  · intro u
    funext j
    change read u (tr u) (shift (P.out j)) = read (v u) (P.trace (v u)) (P.out j)
    simp [tr, read_shift, v]
  · intro u t
    rw [Fin.forall_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, read_fromIn, read_shift]
    change t = tr u ↔ t 0 = b u ∧ ∀ i, Fin.tail t i = _
    rw [← P.trace_iff]
    constructor
    · rintro rfl
      simp [tr, v]
    · rintro ⟨h0,h⟩
      calc
        _ = Fin.cons (t 0) (Fin.tail t) := (Fin.cons_self_tail t).symm
        _ = _ := by rw [h,h0]
private theorem from_available {x : σ → I → Bool} {a : σ → Bool}
    (hs : S ⊆ Set.range (fun i s => x s i)) (ha : a ∈ available S) :
    ∃ r, ∀ s, Sum.elim id (x s) r = a s := by
  rcases ha with (ha|⟨b,rfl⟩)
  · obtain ⟨i,rfl⟩ := hs ha
    exact ⟨.inr i, fun _ => rfl⟩
  · exact ⟨.inl b, fun _ => rfl⟩
end WirePlan
open WirePlan in
theorem Makes.realize_from {D : Signals σ} (h : Makes w S k D)
    (x : σ → I → Bool) (hx : S ⊆ Set.range (fun i s => x s i))
    (y : σ → J → Bool) (hy : ∀ j, (y · j) ∈ D) :
    ∃ P : WirePlan I J w k, ∀ s, P.eval (x s) = y s := by
  induction h generalizing I with
  | @stop _ k _ hd =>
    choose r hr using fun j => from_available hx (hd (hy j))
    obtain ⟨P,hP⟩ := blank w k r
    exact ⟨P, fun s => funext (fun j => (hP _ j).trans (hr j s))⟩
  | @step S _ _ n hn A hA f _ ih =>
    let b (s : σ) := f (A · s)
    let v (s : σ) := WirePlan.extend (b s) (x s)
    have hv : insert b S ⊆ Set.range (fun i s => v s i) := by
      rintro a (rfl|ha)
      · exact ⟨none,rfl⟩
      · obtain ⟨i,rfl⟩ := hx ha
        exact ⟨some i,rfl⟩
    obtain ⟨P,hP⟩ := ih v hv hy
    choose r hr using fun i => from_available hx (hA i)
    let R : Fin (max 4 w) → Bool ⊕ I :=
      Function.extend (Fin.castLEEmb hn) r (fun _ => .inl false)
    let F (u : Fin (max 4 w) → Bool) := f (fun i => u (Fin.castLEEmb hn i))
    obtain ⟨Q,hQ⟩ := WirePlan.cons R F P
    refine ⟨Q, fun s => ?_⟩
    have hb : F (fun i => Sum.elim id (x s) (R i)) = b s :=
      congrArg f (funext (fun i => by
        dsimp only
        rw [show R (Fin.castLEEmb hn i) = r i from (Fin.castLEEmb hn).injective.extend_apply ..]
        exact hr i s))
    rw [hQ, hb]
    exact hP s
theorem Makes.realize {y : (I → Bool) → J → Bool}
    (h : Makes w (coords I) k (Set.range (fun j u => y u j))) :
    ∃ P : WirePlan I J w k, P.eval = y := by
  obtain ⟨P,hP⟩ := h.realize_from id Set.Subset.rfl y (fun j => ⟨j,rfl⟩)
  exact ⟨P, funext hP⟩
namespace Codec.Fast
theorem realize {c : Codec α} (h : c.Fast w k)
    (y : α → J → Bool) (hy : Makes w c.src l (Set.range (fun j a => y a j)))
    (hm : k+l ≤ m) :
    ∃ P : WirePlan c.idx (Option J) w m,
      (∀ u, P.eval u none = true ↔ u ∈ Set.range c.val) ∧
      ∀ a j, P.eval (c.val a) (some j) = y a j := by
  obtain ⟨D,hD,hsub⟩ := hy.extend (coords_pull_val c).symm.subset
  choose v hv he using fun j => hsub (Set.mem_range_self j)
  let z (u : c.idx → Bool) : Option J → Bool :=
    (·.elim (decide (u ∈ Set.range c.val)) (fun j => v j u))
  have hz : Makes w (coords c.idx) m (Set.range (fun j u => z u j)) := by
    apply ((Makes.union h.test.bit hD).mono hm).sub
    rintro _ ⟨(_|j),rfl⟩
    · left; exact Set.mem_singleton _
    · exact .inr (hv _)
  obtain ⟨P,hP⟩ := hz.realize
  refine ⟨P, ?_⟩
  rw [hP]
  exact ⟨by simp [z], fun a j => congrFun (he j) a⟩
theorem realize_easy {c : Codec α} (h : c.Fast w k)
    {d : Codec β} {y : α → β} (hy : d.Easy w c.src l y)
    (hm : k+d.len*l ≤ m) :
    ∃ P : WirePlan c.idx (Option d.idx) w m,
      (∀ u, P.eval u none = true ↔ u ∈ Set.range c.val) ∧
      ∀ a j, P.eval (c.val a) (some j) = d.val (y a) j :=
  h.realize (fun a => d.val (y a)) hy.make hm
end Codec.Fast
variable {b n : ℕ}
public structure RealizationLoom {α : Type} {b : ℕ} (lab : α → Fin b → Bool)
    (wt : α → ℤ) (n m : ℕ) where
  le : b ≤ m+1
  Word : Type
  [finite : Finite Word]
  ok : Fin (n+1) → Fin (m+1) → Bool → Word → Prop
  bit : Word → Bool
  score : Word → ℤ
  small : ∀ v, (score v).natAbs ≤ 1
  row : α → Fin (n+1) → Bool
  col : α → Fin (m+1) → Word
  inj : Function.Injective row
  valid : ∀ a i j, ok i j (row a i) (col a j)
  onto : ∀ u v, (∀ i j, ok i j (u i) (v j)) → ∃ a, row a = u ∧ col a = v
  score_col : ∀ a j, score (col a j) = wt a
  bit_col : ∀ a j, bit (col a (Fin.castLE le j)) = lab a j
public instance inst_OAI_NumberTheory_Transcendence_Tensor_Diagonal_RealizationLoom_finite_0 : ∀ {α : Type} {b : ℕ} {lab : α → Fin b → Bool} {wt : α → ℤ} {n m : ℕ} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.RealizationLoom lab wt n m), Finite self.Word := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.RealizationLoom.finite
namespace WirePlan
private abbrev Slot (w : ℕ) :=
  Option (Fin 2 ⊕ Unit ⊕ Unit ⊕ Fin (max 4 w))
private abbrev Word (w : ℕ) := Slot w → Bool
variable (P : WirePlan I (Option (Fin 2 ⊕ Fin b)) w (m+1))
private abbrev smallQ (i : Fin 2) : Slot w := some (.inl i)
private abbrev bitQ : Slot w := some (.inr (.inl ()))
private abbrev rowQ : Slot w := some (.inr (.inr (.inl ())))
private abbrev argQ (i : Fin (max 4 w)) : Slot w := some (.inr (.inr (.inr i)))
private def query (j : Fin (m+1)) : Slot w → Ref I (m+1)
  | none => P.out none
  | some (.inl i) => P.out (some (.inl i))
  | some (.inr (.inl _)) =>
      if h : j.val < b then P.out (some (.inr ⟨j,h⟩)) else .inl false
  | some (.inr (.inr (.inl _))) => .inr (.inr j)
  | some (.inr (.inr (.inr k))) => P.arg j k
private def rows (u : I → Bool) : Ref I (m+1) → Bool := read u (P.trace u)
private def cols (u : I → Bool) (j : Fin (m+1)) : Word w :=
  fun s => rows P u (query P j s)
private def ok (i : Ref I (m+1)) (j : Fin (m+1)) (h : Bool) (v : Word w) : Prop :=
  (∀ d, i = .inl d → h = d) ∧
  (∀ s, i = query P j s → h = v s) ∧
  v none = true ∧ v rowQ = P.op j (v <| argQ ·)
private theorem valid (u : I → Bool) (hu : P.eval u none = true) (i j) :
    ok P i j (rows P u i) (cols P u j) :=
  ⟨by rintro _ rfl; rfl, by rintro _ rfl; rfl, hu, ((P.trace_iff u _).mp rfl) j⟩
private theorem onto (r v) (h : ∀ i j, ok P i j (r i) (v j)) :
    ∃ u, P.eval u none = true ∧ rows P u = r ∧ cols P u = v := by
  let u (i : I) := r (.inr (.inl i))
  let t (j : Fin (m+1)) := r (.inr (.inr j))
  have hr : read u t = r := by
    funext i
    rcases i with (d|(_|_))
    · exact ((h (.inl d) 0).1 d rfl).symm
    · rfl
    · rfl
  have hv (j s) : read u t (query P j s) = v j s := by
    rw [hr]
    exact (h _ j).2.1 s rfl
  have ht : t = P.trace u := by
    apply (P.trace_iff _ _).mpr
    intro j
    exact (hv j rowQ).trans ((h (.inl false) j).2.2.2.trans
      (congrArg _ (funext (fun i => (hv j (argQ i)).symm))))
  rw [ht] at hr hv
  exact ⟨u,(hv 0 none).trans (h (.inl false) 0).2.2.1,hr,funext (fun j => funext (hv j))⟩
private theorem rows_inj : Function.Injective (rows P) :=
  fun _ _ h => funext (fun i => congrFun h (.inr (.inl i)))
private def score (v : Word w) : ℤ :=
  if v (smallQ 1) then -1 else if v (smallQ 0) then 1 else 0
private theorem small (v : Word w) : (score v).natAbs ≤ 1 := by
  unfold score
  split
  · decide
  split <;> decide
private theorem score_of (v : Word w) (z : ℤ) (hz : z.natAbs ≤ 1)
    (hv : ∀ i : Fin 2, v (smallQ i) = z.testBit i.val) :
    score v = z := by
  rw [score, hv, hv]
  have : z = -1 ∨ z = 0 ∨ z = 1 := by omega
  rcases this with (rfl|rfl|rfl) <;> decide
private theorem score_cols (u : I → Bool) (z : ℤ) (hz : z.natAbs ≤ 1)
    (h : ∀ i : Fin 2, P.eval u (some (.inl i)) = z.testBit i.val) (j) :
    score (cols P u j) = z :=
  score_of _ _ hz h
private theorem bit_cols (u : I → Bool) (hb : b ≤ m+1) (j : Fin b) :
    cols P u (Fin.castLE hb j) bitQ = P.eval u (some (.inr j)) := by
  rw [cols]
  simp [query, j.isLt]
  rfl
private theorem card_word (w : ℕ) :
    Nat.card (Word w) ≤ 2^(max 4 w + 5) := by
  simp [Word, Slot, Nat.card_eq_fintype_card]
  exact Nat.pow_le_pow_right (by decide) (by omega)
end WirePlan
open WirePlan in
theorem Codec.Fast.loom {c : Codec α} (h : c.Fast w k)
    {lab : α → Fin b → Bool} (hl : (Codec.word (Fin b)).Easy w c.src k lab)
    {wt : α → ℤ} (hw : Digits w c.src k wt) (hs : ∀ a, (wt a).natAbs ≤ 1)
    (hb : b ≤ m+1) (hm : k + (2+b)*k ≤ m+1) :
    ∃ L : RealizationLoom lab wt (2+c.len+m) m,
      Nat.card L.Word ≤ 2^(max 4 w + 5) := by
  let y (a : α) : Fin 2 ⊕ Fin b → Bool :=
    Sum.elim (fun i => (wt a).testBit i) (lab a)
  have hy (j) : Bit w c.src k (y · j) := by
    cases j with
    | inl i => exact hw i
    | inr i => exact hl i
  obtain ⟨P,hP,hout⟩ := h.realize y (Makes.range hy)
    (m:=m+1) (by simpa [Nat.card_sum] using hm)
  let e : Fin (2+c.len+m+1) ≃ Ref c.idx (m+1) :=
    (Finite.equivFinOfCardEq (by simp [Ref, Nat.card_sum, len, add_assoc])).symm
  refine ⟨{
    le := hb
    Word := Word w
    ok := fun i => ok P (e i)
    bit := (· bitQ)
    score := score
    small := small
    row := fun a i => rows P (c.val a) (e i)
    col := fun a => cols P (c.val a)
    inj := ?_
    valid := fun a i j => valid P _ ((hP _).mpr ⟨a,rfl⟩) _ j
    onto := ?_
    score_col := fun a => score_cols P _ _ (hs a) (fun i => hout a (.inl i))
    bit_col := fun a j => (bit_cols P _ hb j).trans (hout a (.inr j))
  }, card_word _⟩
  · intro a b he
    apply c.inj
    apply rows_inj P
    funext i
    obtain ⟨i,rfl⟩ := e.surjective i
    exact congrFun he i
  · intro r v hv
    obtain ⟨u,hu,hr,hc⟩ := onto P (r ∘ e.symm) v (by
      intro i j
      obtain ⟨i,rfl⟩ := e.surjective i
      simpa using hv i j)
    obtain ⟨a,rfl⟩ := (hP _).mp hu
    exact ⟨a, by simp [hr], hc⟩
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLGrid ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open scoped Classical
namespace LoomGrid
variable {n m b : ℕ}
public abbrev V (n m : ℕ) := Fin (n+1) × Fin (m+1)
public def turn : Dart (V n m) → Dart (V n m)
  | ((i,j),0) => Fin.cases ((0,j),0) (fun i => ((i.castSucc,j),2)) i
  | ((i,j),1) => Fin.lastCases ((i,Fin.last m),1) (fun j => ((i,j.succ),3)) j
  | ((i,j),2) => Fin.lastCases ((Fin.last n,j),2) (fun i => ((i.succ,j),0)) i
  | ((i,j),3) => Fin.cases ((i,0),3) (fun j => ((i,j.castSucc),1)) j
@[simp] theorem turn_up_end (j : Fin (m+1)) :
    turn (n:=n) (m:=m) ((0,j),0) = ((0,j),0) := by simp [turn]
@[simp] theorem turn_up (i : Fin n) (j : Fin (m+1)) :
    turn ((i.succ,j),0) = ((i.castSucc,j),2) := by simp [turn]
@[simp] theorem turn_right_end (i : Fin (n+1)) :
    turn (n:=n) (m:=m) ((i,Fin.last m),1) = ((i,Fin.last m),1) := by simp [turn]
@[simp] theorem turn_right (j : Fin m) (i : Fin (n+1)) :
    turn ((i,j.castSucc),1) = ((i,j.succ),3) := by simp [turn]
@[simp] theorem turn_down_end (j : Fin (m+1)) :
    turn (n:=n) (m:=m) ((Fin.last n,j),2) = ((Fin.last n,j),2) := by simp [turn]
@[simp] theorem turn_down (i : Fin n) (j : Fin (m+1)) :
    turn ((i.castSucc,j),2) = ((i.succ,j),0) := by simp [turn]
@[simp] theorem turn_left_end (i : Fin (n+1)) :
    turn (n:=n) (m:=m) ((i,0),3) = ((i,0),3) := by simp [turn]
@[simp] theorem turn_left (j : Fin m) (i : Fin (n+1)) :
    turn ((i,j.succ),3) = ((i,j.castSucc),1) := by simp [turn]
public def grid (n m : ℕ) : Map (V n m) where
  flip := turn
  involutive := by
    rintro ⟨⟨i,j⟩,p⟩
    fin_cases p
    · cases i using Fin.cases <;> simp
    · cases j using Fin.lastCases <;> simp
    · cases i using Fin.lastCases <;> simp
    · cases j using Fin.cases <;> simp
@[simp] theorem flip : (grid n m).flip = turn := rfl
theorem connected : (grid n m).Preconn := by
  have h (i j) : (grid n m).Reach (0,0) (i,j) := by
    induction i using Fin.induction with
    | zero =>
      induction j using Fin.induction with
      | zero => exact .refl _
      | succ j ih =>
        apply ih.trans
        simpa using (grid n m).reach_flip ((0,j.castSucc),1)
    | succ i ih =>
      apply ih.trans
      simpa using (grid n m).reach_flip ((i.castSucc,j),2)
  exact fun (i,j) (i',j') => (h i j).symm.trans (h i' j')
section
open Map
theorem cell_glue (u r d l : Map.Plane) (closed : u + r + d + l = 0)
    (X : List Map.Plane) (h : X.sum = r) :
    (u :: (X ++ [d])).sum + l = 0 ∧
    area [u,r,d,l] + area X = area (u :: (X ++ [d])) := by
  refine ⟨by simpa [h, ← add_assoc], ?_⟩
  change area ([u,r,d] ++ [l]) + _ = _
  rw [area_append_closed _ _ (by simpa [← add_assoc])]
  simp [area_cons, area_append, h, add_comm, add_left_comm]
theorem row_sweep (u r d l : Fin (m+1) → Map.Plane)
    (closed : ∀ j, u j + r j + d j + l j = 0)
    (adjacent : ∀ j : Fin m, l j.succ = - r j.castSucc)
    (right : r (Fin.last m) = 0) :
    (List.ofFn u ++ (List.ofFn d).reverse).sum + l 0 = 0 ∧
    ∑ j, area [u j,r j,d j,l j] = area (List.ofFn u ++ (List.ofFn d).reverse) := by
  induction m with
  | zero =>
    simpa [List.ofFn_succ] using cell_glue _ _ _ _ (closed 0) [] right.symm
  | succ m ih =>
    obtain ⟨hs,ha⟩ := ih (u <| Fin.succ ·) (r <| Fin.succ ·) (d <| Fin.succ ·) (l <| Fin.succ ·)
      (fun j => closed _) (fun j => adjacent j.succ) right
    rw [adjacent, Fin.castSucc_zero, ← sub_eq_add_neg, sub_eq_zero] at hs
    rw [List.ofFn_succ, List.ofFn_succ (f:=d), List.reverse_cons, List.cons_append,
      ← List.append_assoc, Fin.sum_univ_succ, ha]
    exact cell_glue _ _ _ _ (closed 0) _ hs
theorem area_prefix {t : ℕ} (f : Fin t → Map.Plane) (hb : b ≤ t)
    (h : ∀ j, b ≤ j.val → f j = 0) :
    area (List.ofFn f) = area (List.ofFn (fun j => f (Fin.castLE hb j))) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hb
  have he : List.ofFn (fun j => f (Fin.natAdd b j)) = List.replicate k 0 := by
    refine List.eq_replicate_iff.mpr ⟨by simp, ?_⟩
    rintro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact h _ (Nat.le_add_right ..)
  rw [List.ofFn_add, he, area_append]
  simp
public def start (hb : b ≤ m+1) (k : Fin b) : V n m :=
  (0, Fin.castLE hb k)
theorem disk (hb : b ≤ m+1) :
    (grid n m).Disk (List.ofFn fun k : Fin b => (start hb k,0)) := by
  intro u hu
  let A (i) (p) := area (List.ofFn fun j => u ((i,j),p))
  have off (i j) {p : Port} (hp : p ≠ 0) :
      ((i,j),p) ∉ List.ofFn (fun k => (start (n:=n) hb k,0)) := by
    simp [Ne.symm hp]
  have hrow (i) : ∑ j, vertexArea u (i,j) = A i 0 - A i 2 := by
    have left := hu.zero ((i,0),3) (off _ _ (by decide)) (by simp)
    have right := hu.zero ((i,Fin.last m),1) (off _ _ (by decide)) (by simp)
    obtain ⟨hs,ha⟩ := row_sweep
      (fun j => u ((i,j),0)) (fun j => u ((i,j),1))
      (fun j => u ((i,j),2)) (fun j => u ((i,j),3))
      (fun j => by simpa [Fin.sum_univ_four] using hu.sum (i,j))
      (fun j => by simpa using hu.neg ((i,j.castSucc),1) (off _ _ (by decide))) right
    rw [left, add_zero, List.sum_append] at hs
    rw [area_append_closed _ _ hs, area_reverse] at ha
    rw [sub_eq_add_neg]
    exact ha
  have hstep (i : Fin n) : A i.succ 0 = A i.castSucc 2 := by
    unfold A
    rw [← area_map_neg (List.ofFn fun j => u ((i.castSucc,j),2)), List.map_ofFn]
    exact congrArg (area ∘ List.ofFn) (funext (fun j => by
      simpa using hu.neg ((i.castSucc,j),2) (off _ _ (by decide))))
  have hlast : A (Fin.last n) 2 = 0 := by
    unfold A
    rw [area_prefix _ (Nat.zero_le _) (fun j _ =>
      hu.zero _ (off _ _ (by decide)) (by simp))]
    simp
  rw [totalArea_eq, Fintype.sum_prod_type, List.map_ofFn]
  simp_rw [hrow]
  rw [Finset.sum_sub_distrib, Fin.sum_univ_succ,
    Fin.sum_univ_castSucc (fun i => A i 2), hlast, add_zero]
  simp_rw [hstep]
  rw [add_sub_cancel_right]
  apply area_prefix _ hb
  intro j hj
  apply hu.zero _ _ (by simp)
  intro he
  obtain ⟨k,he⟩ := List.mem_ofFn.mp he
  have hj' : Fin.castLE hb k = j := congrArg (fun x => x.1.2) he
  subst j
  exact Nat.not_lt_of_ge hj k.isLt
end
public def terminal (b : ℕ) (v : V n m) : Option (Fin b) :=
  if h : v.1 = 0 ∧ v.2.val < b then some ⟨v.2,h.2⟩ else none
theorem terminal_iff (hb : b ≤ m+1) (v : V n m) (k : Fin b) :
    terminal b v = some k ↔ v = start hb k := by
  constructor
  · unfold terminal
    split
    · rintro h
      obtain rfl := Option.some.inj h
      exact Prod.ext (by rename_i h'; exact h'.1) rfl
    · simp
  · rintro rfl
    simp [terminal, start]
theorem panel (hb : b ≤ m+1) : (grid n m).Panel (terminal b) where
  preconn := connected
  each k := by simp [terminal_iff hb]
  stub := by
    rintro ⟨i,j⟩ h
    simp [terminal] at h
    simp [h.1]
  disk_of r hr := by
    rw [show r = start hb from funext (fun k => (terminal_iff hb _ _).mp (hr k))]
    exact disk hb
variable {α : Type} {lab : α → Fin b → Bool} {wt : α → ℤ}
  (L : RealizationLoom lab wt n m)
public abbrev State (v : V n m) :=
  {q : Bool × L.Word // L.ok v.1 v.2 q.1 q.2}
public def name {X : Type} [Finite X] (x : X) : ℕ := Finite.equivFin X x
theorem name_lt {X : Type} [Finite X] (x : X) : name x < Nat.card X :=
  (Finite.equivFin X x).isLt
theorem name_inj {X : Type} [Finite X] : Function.Injective (name (X:=X)) :=
  Fin.val_injective.comp (Finite.equivFin X).injective
public def label {v : V n m} (s : State L v) (p : Port) : ℕ :=
  if p = 0 ∨ p = 2 then name s.val.2 else name s.val.1
public def rule (v : V n m) : LocalRule where
  state := State L v
  msg := fun s p => (label L s p, label L s p)
  wt := fun s => if v = (0,0) then L.score s.val.2 else 1
public def slab : Slab b where
  V := V n m
  G := grid n m
  terminal := terminal b
  panel := panel L.le
  rule := rule L
  bit := fun _ s => L.bit s.val.2
public def run (a : α) : ∀ v, State L v :=
  fun v => ⟨(L.row a v.1, L.col a v.2), L.valid a _ _⟩
theorem run_inj : Function.Injective (run L) := by
  intro a b h
  apply L.inj
  funext i
  exact congrArg (fun s => s.val.1) (congrFun h (i,0))
public def valid (u : ∀ v, State L v) : Prop :=
  (grid n m).Match (LocalRule.messages (rule L) u)
theorem valid_run (a : α) : valid L (run L a) := by
  rintro ⟨⟨i,j⟩,p⟩
  rw [flip]
  fin_cases p
  · cases i using Fin.cases <;> simp only [Fin.reduceFinMk, turn_up, turn_up_end] <;> rfl
  · cases j using Fin.lastCases <;> simp only [Fin.reduceFinMk, turn_right, turn_right_end] <;> rfl
  · cases i using Fin.lastCases <;> simp only [Fin.reduceFinMk, turn_down, turn_down_end] <;> rfl
  · cases j using Fin.cases <;> simp only [Fin.reduceFinMk, turn_left, turn_left_end] <;> rfl
theorem range_of_valid {u : ∀ v, State L v} (h : valid L u) :
    u ∈ Set.range (run L) := by
  let x i := (u (i,0)).val.1
  let y j := (u (0,j)).val.2
  have hx (i j) : (u (i,j)).val.1 = x i := by
    induction j using Fin.induction with
    | zero => exact .refl _
    | succ j ih =>
      rw [← ih]
      apply name_inj
      have he := h ((i,j.castSucc),1)
      rw [flip, turn_right] at he
      exact congrArg Prod.fst he
  have hy (i j) : (u (i,j)).val.2 = y j := by
    induction i using Fin.induction with
    | zero => exact .refl _
    | succ i ih =>
      rw [← ih]
      apply name_inj
      have he := h ((i.castSucc,j),2)
      rw [flip, turn_down] at he
      exact congrArg Prod.fst he
  obtain ⟨a,hx',hy'⟩ := L.onto x y (by
    intro i j
    rw [← hx i j, ← hy i j]
    exact (u (i,j)).property)
  exact ⟨a, funext (fun (i,j) => Subtype.ext (Prod.ext
    ((congrFun hx' i).trans (hx i j).symm)
    ((congrFun hy' j).trans (hy i j).symm)))⟩
theorem term_run (x : Fin b → Bool) (a : α) :
    (∀ v k, (slab L).terminal v = some k → (slab L).bit v (run L a v) = x k)
    ↔ lab a = x := by
  change (∀ v : V n m, ∀ k, terminal b v = some k → L.bit (L.col a v.2) = x k) ↔ _
  simp_rw [terminal_iff L.le]
  exact ⟨fun h => funext (fun k => (L.bit_col a k).symm.trans (h _ k rfl)),
    by rintro rfl v k rfl; exact L.bit_col a k⟩
theorem weight_run (a : α) :
    ∏ᶠ v, ((slab L).rule v).wt (run L a v) = wt a := by
  change ∏ᶠ v : V n m, (if v = (0,0) then L.score (L.col a v.2) else 1) = _
  rw [finprod_eq_single _ (0,0) (fun _ hv => if_neg hv), if_pos rfl]
  exact L.score_col a _
theorem push_sum {X Y : Type} {f : X → ℤ} {g : Y → ℤ}
    {e : Y → X} (he : Function.Injective e)
    (hz : ∀ x, x ∉ Set.range e → f x = 0)
    (hv : ∀ y, f (e y) = g y) :
    ∑ᶠ x, f x = ∑ᶠ y, g y := by
  rw [← funext hv, ← finsum_mem_range he, finsum_mem_def]
  refine finsum_congr (fun x => ?_)
  by_cases h : x ∈ Set.range e <;> simp [h, hz]
theorem value (x : Fin b → Bool) :
    (slab L).value x = ∑ᶠ a, if lab a = x then wt a else 0 := by
  rw [Slab.value]
  apply push_sum (run_inj L)
  · exact fun u hu => if_neg (fun h => hu (range_of_valid L h.1))
  · intro a
    rw [term_run L x a, weight_run L a]
    simp only [show (slab L).G.Match (LocalRule.messages (slab L).rule (run L a)) from valid_run L a,
      true_and]
theorem small {w : ℕ} (h : Nat.card L.Word ≤ 2^w) :
    (slab L).Small ((n+1)*(m+1)) (w+1) where
  size := by
    change Nat.card (V n m) ≤ _
    simp [V]
  small (v : V n m) := by
    have hl (s : State L v) (p : Port) : label L s p < 2^(w+1) := by
      unfold label
      split
      · exact (name_lt _).trans_le (h.trans (Nat.pow_le_pow_right (by decide) (by omega)))
      · exact (name_lt _).trans_le (by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ w+1 by omega)
          simpa [Nat.card_eq_fintype_card] using this)
    refine ⟨?_, hl, hl, ?_⟩
    · calc
        Nat.card (State L v) ≤ Nat.card (Bool × L.Word) :=
          Nat.card_le_card_of_injective _ Subtype.val_injective
        _ = 2 * Nat.card L.Word := by rw [Nat.card_prod]; simp [Nat.card_eq_fintype_card]
        _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_left _ h
    · intro (s : State L v)
      change |if v = (0,0) then L.score s.val.2 else 1| ≤ 1
      split
      · have := L.small s.val.2
        rw [abs_le]
        omega
      · simp
end LoomGrid
open LoomGrid in
theorem Codec.Fast.slab {α : Type} {c : Codec α} {w k b : ℕ} (h : c.Fast w k)
    {lab : α → Fin b → Bool} (hl : (Codec.word (Fin b)).Easy w c.src k lab)
    {wt : α → ℤ} (hw : Digits w c.src k wt) (hs : ∀ a, |wt a| ≤ 1) :
    ∃ s : Slab b, s.Small ((b+k+6)^4) (w+10) ∧
      ∀ x, s.value x = ∑ᶠ a, if lab a = x then wt a else 0 := by
  have hs' (a) : (wt a).natAbs ≤ 1 := by
    have := abs_le.mp (hs a)
    omega
  let m := (2+b+1)*(k+1)
  have hb : b ≤ m+1 := by unfold m; rw [Nat.mul_succ]; omega
  have hm : k + (2+b)*k ≤ m+1 := by unfold m; rw [Nat.mul_succ, Nat.succ_mul (2+b)]; omega
  obtain ⟨L,hL⟩ := h.loom hl hw hs' hb hm
  refine ⟨_, (small L hL).mono ?_ (by omega), value L⟩
  have hn : 2+c.len+m+1 ≤ (b+k+6)^2 :=
    calc
      _ ≤ (2+b+2)*(k+2) := by
        have := h.len_le
        unfold m
        rw [Nat.mul_succ _ (k+1), Nat.succ_mul (2+b+1)]
        omega
      _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  rw [show 4 = 2+2 from rfl, pow_add]
  exact Nat.mul_le_mul hn (by omega)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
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

namespace OAI.MT
public def M13 : Prop := OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch
end OAI.MT
namespace OMA.R_RiemannZetaValues_irrational_odd_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.MT.M13
def H2 : Prop := OAI.MT.M1 → OAI.MT.M2 → OAI.MT.M3 → OAI.MT.M4 → OAI.MT.M5 → OAI.MT.M6 → OAI.MT.M7 → OAI.MT.M8 → OAI.MT.M9 → OAI.MT.M10 → OAI.MT.M11 → OAI.MT.M12 → OAI.MT.M13 → ∀ (n : ℕ), 0 < n → ∃ x : ℝ, Irrational x ∧ riemannZeta (2 * (n : ℂ) + 1) = (x : ℂ)
theorem main : H1 → H2 → OMA.R_RiemannZetaValues_irrational_odd_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hm10 hm11 hm12 => h2 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hm10 hm11 hm12 h1
end OMA.R_RiemannZetaValues_irrational_odd_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
