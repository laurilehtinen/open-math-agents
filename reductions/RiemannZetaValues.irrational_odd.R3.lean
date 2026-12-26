import FormalConjectures.Wikipedia.RiemannZetaValues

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

-- === MOD: OAI.NumberTheory.Transcendence.Basic ===
section
namespace OAI.NumberTheory.Transcendence
public noncomputable abbrev qbar : IntermediateField ℚ ℂ :=
  algebraicClosure ℚ ℂ
public instance : IsAlgClosure ℚ qbar := algebraicClosure.isAlgClosure ℚ ℂ
public instance : IsAlgClosed qbar := IsAlgClosure.isAlgClosed ℚ
end OAI.NumberTheory.Transcendence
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

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.Shuffle ===
section
section
namespace OAI.NumberTheory.Transcendence.Curves
variable {α β M N R : Type*}
public def shufflesStep (a : α) (u : List α) (tail : List α → List (List α)) :
    List α → List (List α)
  | [] => [a :: u]
  | b :: v => (tail (b :: v)).map (a :: ·) ++ (shufflesStep a u tail v).map (b :: ·)
public def shuffles : List α → List α → List (List α)
  | [] => fun v => [v]
  | a :: u => shufflesStep a u (shuffles u)
@[simp] theorem shuffles_nil_left (v : List α) : shuffles [] v = [v] := rfl
@[simp] theorem shuffles_nil_right (u : List α) : shuffles u [] = [u] := by cases u <;> rfl
theorem shuffles_cons_cons (a b : α) (u v : List α) : shuffles (a :: u) (b :: v) =
    ((shuffles u (b :: v)).map (a :: ·)) ++ ((shuffles (a :: u) v).map (b :: ·)) := rfl
variable {u v w : List α}
theorem shuffles_induction {motive : List α → List β → Prop}
    (nil_left : ∀ v, motive [] v)
    (nil_right : ∀ u, motive u [])
    (cons : ∀ a u b v, motive u (b :: v) → motive (a :: u) v → motive (a :: u) (b :: v))
    (u v) : motive u v := by
  induction u generalizing v with
  | nil => exact nil_left _
  | cons a u hu =>
    induction v with
    | nil => exact nil_right _
    | cons b v hv => exact cons _ _ _ _ (hu _) hv
theorem shuffles_comm (u v : List α) : (shuffles u v).Perm (shuffles v u) := by
  induction u, v using shuffles_induction with
  | nil_left => simp
  | nil_right => simp
  | cons a u b v h h' =>
    rw [shuffles_cons_cons, shuffles_cons_cons]
    exact ((h.map _).append (h'.map _)).trans List.perm_append_comm
theorem shuffles_map (f : α → β) (u v : List α) :
    shuffles (u.map f) (v.map f) = (shuffles u v).map (List.map f) := by
  induction u, v using shuffles_induction with
  | nil_left => simp
  | nil_right => simp
  | cons a u b v h h' =>
    simp only [List.map_cons] at h h' ⊢
    rw [shuffles_cons_cons, shuffles_cons_cons, h, h']
    simp [Function.comp_def]
theorem perm_of_mem_shuffles (h : w ∈ shuffles u v) : w.Perm (u ++ v) := by
  induction u, v using shuffles_induction generalizing w with
  | nil_left => simp_all
  | nil_right => simp_all
  | cons a u b v hu hv =>
    simp only [shuffles_cons_cons, List.mem_append, List.mem_map] at h
    rcases h with ⟨_, h, rfl⟩ | ⟨_, h, rfl⟩
    · exact List.Perm.cons a (hu h)
    · exact (List.Perm.cons b (hv h)).trans List.perm_middle.symm
theorem length_of_mem_shuffles (h : w ∈ shuffles u v) :
    w.length = u.length + v.length := by
  rw [(perm_of_mem_shuffles h).length_eq, List.length_append]
theorem length_shuffles (u v : List α) :
    (shuffles u v).length = (u.length + v.length).choose u.length := by
  induction u, v using shuffles_induction with
  | nil_left => simp
  | nil_right => simp
  | cons a u b v h h' =>
    rw [shuffles_cons_cons, List.length_append, List.length_map, List.length_map, h, h']
    simp only [List.length_cons]
    rw [show u.length + (v.length + 1) = u.length + 1 + v.length by omega]
    exact (Nat.choose_succ_succ _ _).symm
theorem shuffles_replicate (a : α) (m n : ℕ) :
    shuffles (List.replicate m a) (List.replicate n a) =
    List.replicate ((m + n).choose m) (List.replicate (m + n) a) := by
  rw [List.eq_replicate_iff]
  refine ⟨by simp [length_shuffles], ?_⟩
  intro w hw
  have h := perm_of_mem_shuffles hw
  rw [← List.replicate_add] at h
  rw [List.eq_replicate_iff]
  simp [h.length_eq, h.mem_iff]
section
variable [AddMonoid M] {f g : List α → M}
public def shuffleSum (f : List α → M) (u v : List α) : M :=
  ((shuffles u v).map f).sum
@[simp] theorem shuffleSum_nil_left (f : List α → M) (v : List α) :
    shuffleSum f [] v = f v := by simp [shuffleSum]
@[simp] theorem shuffleSum_nil_right (f : List α → M) (u : List α) :
    shuffleSum f u [] = f u := by simp [shuffleSum]
theorem shuffleSum_cons_cons (f : List α → M) (a b : α) (u v : List α) :
    shuffleSum f (a :: u) (b :: v) =
    shuffleSum (fun w => f (a :: w)) u (b :: v) +
    shuffleSum (fun w => f (b :: w)) (a :: u) v := by
  simp [shuffleSum, shuffles_cons_cons, Function.comp_def]
theorem shuffleSum_congr (h : ∀ w ∈ shuffles u v, f w = g w) :
    shuffleSum f u v = shuffleSum g u v := by
  unfold shuffleSum
  rw [List.map_congr_left h]
theorem map_shuffleSum [AddMonoid N] {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N]
    (g : F) (f : List α → M) (u v : List α) :
    g (shuffleSum f u v) = shuffleSum (fun w => g (f w)) u v := by
  simp [shuffleSum, map_list_sum, Function.comp_def]
theorem shuffleSum_map (f : List β → M) (g : α → β) (u v : List α) :
    shuffleSum f (u.map g) (v.map g) = shuffleSum (fun w => f (w.map g)) u v := by
  simp [shuffleSum, shuffles_map, Function.comp_def]
@[simp] theorem shuffleSum_zero (u v : List α) : shuffleSum (fun _ => (0 : M)) u v = 0 :=
  List.sum_map_zero
theorem shuffleSum_replicate (f : List α → M) (a : α) (m n : ℕ) :
    shuffleSum f (List.replicate m a) (List.replicate n a) =
      (m + n).choose m • f (List.replicate (m + n) a) := by
  simp [shuffleSum, shuffles_replicate]
end
theorem shuffleSum_comm [AddCommMonoid M] (f : List α → M) (u v : List α) :
    shuffleSum f u v = shuffleSum f v u := ((shuffles_comm u v).map f).sum_eq
theorem shuffleSum_add [AddCommMonoid M] (f g : List α → M) (u v : List α) :
    shuffleSum (fun w => f w + g w) u v = shuffleSum f u v + shuffleSum g u v :=
  List.sum_map_add
theorem shuffleSum_mul_left [Semiring R] (a : R) (f : List α → R) (u v : List α) :
    shuffleSum (fun w => a * f w) u v = a * shuffleSum f u v :=
  List.sum_map_mul_left _ _ _
theorem shuffleSum_mul_right [Semiring R] (f : List α → R) (a : R) (u v : List α) :
    shuffleSum (fun w => f w * a) u v = shuffleSum f u v * a :=
  List.sum_map_mul_right _ _ _
variable [Semiring R]
public structure IsShuffle (f : List α → R) : Prop where
  nil : f [] = 1
  shuffle (u v : List α) : shuffleSum f u v = f u * f v
theorem IsShuffle.map {f : List α → R} (hf : IsShuffle f)
    {S F : Type*} [Semiring S] [FunLike F R S] [RingHomClass F R S] (g : F) :
    IsShuffle (fun w => g (f w)) where
  nil := by rw [hf.nil, map_one]
  shuffle u v := by rw [← map_shuffleSum, hf.shuffle, map_mul]
theorem IsShuffle.pull {f : List β → R} (hf : IsShuffle f) (g : α → β) :
    IsShuffle (fun w => f (w.map g)) where
  nil := hf.nil
  shuffle u v := by rw [← shuffleSum_map, hf.shuffle]
theorem IsShuffle.factorial_mul_replicate {f : List α → R} (hf : IsShuffle f) (a : α) (n : ℕ) :
    n.factorial * f (List.replicate n a) = f [a] ^ n := by
  induction n with
  | zero => simp [hf.nil]
  | succ n ih =>
    have h := hf.shuffle (List.replicate n a) (List.replicate 1 a)
    rw [shuffleSum_replicate, nsmul_eq_mul, Nat.choose_succ_self_right, List.replicate_one] at h
    rw [pow_succ, ← ih, Nat.factorial_succ, Nat.mul_comm, Nat.cast_mul, mul_assoc, h, mul_assoc]
end OAI.NumberTheory.Transcendence.Curves
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.TWordsCore ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
public inductive Bound where
  | fin (n : ℕ)
  | top
deriving DecidableEq
variable {α R S T : Type*} {b c : Bound} {m n : ℕ}
namespace Bound
public def Allows (b : Bound) (n : ℕ) : Prop :=
  match b with
  | .fin m => n ≤ m
  | .top => True
public instance : Decidable (b.Allows n) := by cases b <;> unfold Allows <;> infer_instance
@[simp] theorem fin_allows : (fin m).Allows n ↔ n ≤ m := Iff.rfl
@[simp] theorem top_allows : top.Allows n := trivial
theorem Allows.mono (h : b.Allows n) (hle : m ≤ n) : b.Allows m := by
  cases b
  · exact hle.trans h
  · trivial
@[simp] theorem allows_zero (b : Bound) : b.Allows 0 := by cases b <;> simp
public instance : PartialOrder Bound where
  le b c := ∀ ⦃n⦄, b.Allows n → c.Allows n
  le_refl _ _ := id
  le_trans _ _ _ hf hg _ h := hg (hf h)
  le_antisymm b c h g := by
    cases b <;> cases c
    · rename_i m n
      exact congrArg fin (Nat.le_antisymm (@h m le_rfl) (@g n le_rfl))
    · rename_i m
      exact (Nat.not_succ_le_self m (@g (m+1) trivial)).elim
    · rename_i n
      exact (Nat.not_succ_le_self n (@h (n+1) trivial)).elim
    · rfl
@[simp] theorem le_top (b : Bound) : b ≤ top := fun _ _ => trivial
@[simp] theorem fin_le : fin n ≤ b ↔ b.Allows n :=
  ⟨fun h => @h n le_rfl, fun h _ hi => h.mono hi⟩
theorem Allows.of_le (h : b.Allows n) (hle : b ≤ c) : c.Allows n := hle h
end Bound
public structure BWord (α : Type*) (b : Bound) where
  val : List α
  isLe : b.Allows val.length
deriving DecidableEq
theorem _root_.OAI.NumberTheory.Transcendence.Curves.BWord.ext.{_w0} : ∀ {α : Type _w0} {b : OAI.NumberTheory.Transcendence.Curves.Bound} {x y : OAI.NumberTheory.Transcendence.Curves.BWord.{_w0} α b}, Eq.{_w0 + 1} (OAI.NumberTheory.Transcendence.Curves.BWord.val.{_w0} x) (OAI.NumberTheory.Transcendence.Curves.BWord.val.{_w0} y) → Eq.{_w0 + 1} x y := by intros; rename_i _x _y _h1; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.Curves.BWord.ext_iff.{_w0} : ∀ {α : Type _w0} {b : OAI.NumberTheory.Transcendence.Curves.Bound} {x y : OAI.NumberTheory.Transcendence.Curves.BWord.{_w0} α b}, Eq.{_w0 + 1} x y ↔ Eq.{_w0 + 1} (OAI.NumberTheory.Transcendence.Curves.BWord.val.{_w0} x) (OAI.NumberTheory.Transcendence.Curves.BWord.val.{_w0} y) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.Curves.BWord.ext; exact _h⟩
public instance : CoeOut (BWord α b) (List α) := ⟨BWord.val⟩
public instance : Inhabited (BWord α b) := ⟨⟨[], b.allows_zero⟩⟩
public abbrev Word (α : Type*) (n : ℕ) := BWord α (.fin n)
@[simp] theorem BWord.allows_length (w : BWord α b) : b.Allows w.val.length := w.isLe
@[simp] theorem Word.length_le (w : Word α n) : w.val.length ≤ n := w.isLe
public structure Series (R : Type*) (α : Type*) (b : Bound) where
  ofFn ::
  coeff : BWord α b → R
public abbrev Words (R : Type*) (α : Type*) := Series R α .top
public abbrev TWords (R : Type*) (α : Type*) (n : ℕ) := Series R α (.fin n)
namespace Series
variable {l : List α}
public def coeffEquiv : Series R α b ≃ (BWord α b → R) where
  toFun := coeff
  invFun := ofFn
theorem coeff_injective : Function.Injective (coeff : Series R α b → _) := coeffEquiv.injective
public def of (f : List α → R) : Series R α b := ⟨fun w => f w⟩
section
variable [Zero R] (f : Series R α b)
public def get (l : List α) : R := if h : b.Allows l.length then f.coeff ⟨l, h⟩ else 0
public instance : CoeFun (Series R α b) (fun _ => List α → R) := ⟨get⟩
@[simp] theorem coeff_eq (w : BWord α b) : f.coeff w = f w :=
  by rw [get, dif_pos w.isLe]
theorem apply_long (hl : ¬ b.Allows l.length) : f l = 0 := dif_neg hl
theorem ext {f g : Series R α b}
    (h : ∀ (l : List α), b.Allows l.length → f l = g l) : f = g :=
  coeff_injective <| funext fun w => by rw [coeff_eq, coeff_eq]; exact h _ w.isLe
@[simp] theorem of_apply (p : List α → R) (hl : b.Allows l.length) :
    (of p : Series R α b) l = p l := dif_pos hl
@[simp] theorem of_get : (of f : Series R α b) = f :=
  ext fun _ hl => of_apply _ hl
@[simp] theorem ofFn_apply (p : BWord α b → R) (w : BWord α b) :
    ofFn p w = p w := (coeff_eq _ w).symm
theorem get_injective : Function.Injective (get : Series R α b → _) :=
  fun _ _ h => ext fun _ _ => congrFun h _
end
public instance [Zero R] : Zero (Series R α b) := ⟨⟨0⟩⟩
public instance [Zero R] : Inhabited (Series R α b) := ⟨0⟩
public instance [Add R] : Add (Series R α b) := ⟨fun f g => ⟨f.coeff + g.coeff⟩⟩
public instance [Neg R] : Neg (Series R α b) := ⟨fun f => ⟨-f.coeff⟩⟩
public instance [Sub R] : Sub (Series R α b) := ⟨fun f g => ⟨f.coeff - g.coeff⟩⟩
public instance [SMul S R] : SMul S (Series R α b) := ⟨fun s f => ⟨s • f.coeff⟩⟩
public instance [AddCommMonoid R] : AddCommMonoid (Series R α b) :=
  Function.Injective.addCommMonoid coeff coeff_injective rfl
    (fun _ _ => rfl) (fun _ _ => rfl)
public instance [AddCommGroup R] : AddCommGroup (Series R α b) :=
  Function.Injective.addCommGroup coeff coeff_injective rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
public instance [AddCommMonoid R] [Semiring S] [Module S R] : Module S (Series R α b) :=
  Function.Injective.module S (M := BWord α b → R)
    { toFun := coeff, map_zero' := rfl, map_add' := fun _ _ => rfl }
    coeff_injective (fun _ _ => rfl)
public instance [SMul S T] [SMul S R] [SMul T R] [IsScalarTower S T R] :
    IsScalarTower S T (Series R α b) where
  smul_assoc s t f := coeff_injective <| smul_assoc s t f.coeff
public instance [SMul S R] [SMul T R] [SMulCommClass S T R] :
    SMulCommClass S T (Series R α b) where
  smul_comm s t f := coeff_injective <| smul_comm s t f.coeff
@[simp] theorem zero_apply [Zero R] (l : List α) : (0 : Series R α b) l = 0 := by
  unfold get; split <;> rfl
@[simp] theorem add_apply [AddZeroClass R] (f g : Series R α b) (l : List α) :
    (f + g) l = f l + g l := by
  unfold get; split
  · rfl
  · rw [add_zero]
@[simp] theorem neg_apply [AddGroup R] (f : Series R α b) (l : List α) :
    (-f) l = -f l := by
  unfold get; split
  · rfl
  · rw [neg_zero]
@[simp] theorem sub_apply [AddGroup R] (f g : Series R α b) (l : List α) :
    (f - g) l = f l - g l := by
  unfold get; split
  · rfl
  · rw [sub_zero]
@[simp] theorem smul_apply [Zero R] [SMulZeroClass S R] (s : S)
    (f : Series R α b) (l : List α) : (s • f) l = s • f l := by
  unfold get; split
  · rfl
  · rw [smul_zero]
@[simp] theorem sum_apply [AddCommMonoid R] {ι : Type*} (s : Finset ι)
    (f : ι → Series R α b) (l : List α) :
    (∑ i ∈ s, f i) l = ∑ i ∈ s, f i l :=
  map_sum (⟨⟨fun f => f l, zero_apply l⟩, fun _ _ => add_apply _ _ _⟩ :
    Series R α b →+ R) f s
open scoped Classical in
public def splits (l : List α) : Finset (List α × List α) :=
  (Finset.range (l.length + 1)).image (fun i => (l.take i, l.drop i))
@[simp] theorem mem_splits {p : List α × List α} :
    p ∈ splits l ↔ p.1 ++ p.2 = l := by
  classical
  obtain ⟨x, y⟩ := p
  rw [splits, Finset.mem_image]
  constructor
  · rintro ⟨_, _, h⟩; cases h; simp
  · rintro rfl; exact ⟨x.length, by simp [Nat.lt_succ_iff], by simp⟩
@[simp] theorem splits_nil : splits ([] : List α) = {([], [])} := by
  classical
  simp [splits]
theorem split_lengths {p : List α × List α} (hp : p ∈ splits l) :
    p.1.length + p.2.length = l.length := by rw [← mem_splits.mp hp, List.length_append]
theorem allows_split (hl : b.Allows l.length)
    {p : List α × List α} (hp : p ∈ splits l) :
    b.Allows p.1.length ∧ b.Allows p.2.length := by
  rw [← split_lengths hp] at hl
  exact ⟨hl.mono (Nat.le_add_right ..), hl.mono (Nat.le_add_left ..)⟩
private theorem splits_injOn (l : List α) :
    Set.InjOn (fun i => (l.take i, l.drop i))
      (Finset.range (l.length + 1) : Set ℕ) := by
  intro i hi j hj h
  simpa only [List.length_take,
      min_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)),
      min_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))] using
    congrArg (fun p => p.1.length) h
@[simp] theorem card_splits (l : List α) : (splits l).card = l.length + 1 := by
  classical
  rw [splits, Finset.card_image_of_injOn (splits_injOn l), Finset.card_range]
section
variable [AddCommMonoid R]
theorem sum_splits (l : List α) (f : List α × List α → R) :
    ∑ p ∈ splits l, f p = ∑ i ∈ Finset.range (l.length+1), f (l.take i, l.drop i) := by
  classical
  exact Finset.sum_image (splits_injOn l)
theorem sum_splits_cons (a : α) (l : List α) (f : List α × List α → R) :
    ∑ p ∈ splits (a::l), f p =
      f ([], a::l) + ∑ p ∈ splits l, f (a::p.1, p.2) := by
  rw [sum_splits, sum_splits, List.length_cons, Finset.sum_range_succ', add_comm]
  simp
theorem sum_splits_assoc (l : List α) (f : List α → List α → List α → R) :
    ∑ p ∈ splits l, ∑ q ∈ splits p.1, f q.1 q.2 p.2 =
      ∑ p ∈ splits l, ∑ q ∈ splits p.2, f p.1 q.1 q.2 := by
  induction l generalizing f with
  | nil => simp
  | cons a l ih =>
    simp only [sum_splits_cons, splits_nil, Finset.sum_singleton, Finset.sum_add_distrib]
    rw [ih (fun x y z => f (a::x) y z), ← add_assoc]
end
section
variable [Semiring R]
public instance : Mul (Series R α b) :=
  ⟨fun f g => of fun l => ∑ p ∈ splits l, f p.1 * g p.2⟩
theorem mul_apply (f g : Series R α b) (hl : b.Allows l.length) :
    (f * g) l = ∑ p ∈ splits l, f p.1 * g p.2 :=
  of_apply _ hl
@[simp] theorem mul_apply_nil (f g : Series R α b) :
    (f * g) [] = f [] * g [] := by simp [mul_apply]
private theorem assoc (f g h : Series R α b) : f * g * h = f * (g * h) := by
  apply Series.ext; intro l hl
  rw [mul_apply _ _ hl, mul_apply _ _ hl]
  refine Eq.trans ?_ ((sum_splits_assoc l (fun x y z => f x * g y * h z)).trans ?_)
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [mul_apply _ _ (allows_split hl hp).1, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [mul_apply _ _ (allows_split hl hp).2, Finset.mul_sum]
    simp_rw [mul_assoc]
public def const (r : R) : Series R α b :=
  of (fun l => match l with
    | [] => r
    | _ => 0)
@[simp] theorem const_apply_nil (r : R) : (const r : Series R α b) [] = r := by simp [const]
@[simp] theorem const_apply_cons (r : R) (a : α) (l : List α) :
    (const r : Series R α b) (a::l) = 0 := by
  by_cases h : b.Allows (a :: l).length
  · exact of_apply _ h
  · exact apply_long _ h
theorem const_apply (r : R) (l : List α) :
    (const r : Series R α b) l = if l = [] then r else 0 := by cases l <;> simp
@[simp] theorem const_mul_apply (r : R) (f : Series R α b) (l : List α) :
    (const r * f : Series R α b) l = r * f l := by
  by_cases h : b.Allows l.length
  · rw [mul_apply _ _ h, Finset.sum_eq_single_of_mem ([], l) (by simp)]
    · simp
    · rintro ⟨_|_, q⟩ hp hne
      · simp only [mem_splits, List.nil_append] at hp; subst q; contradiction
      · simp
  · rw [apply_long _ h, apply_long _ h, mul_zero]
@[simp] theorem mul_const_apply (f : Series R α b) (r : R) (l : List α) :
    (f * const r : Series R α b) l = f l * r := by
  by_cases h : b.Allows l.length
  · rw [mul_apply _ _ h, Finset.sum_eq_single_of_mem (l, []) (by simp)]
    · simp
    · rintro ⟨q, _|_⟩ hp hne
      · simp only [mem_splits, List.append_nil] at hp; subst q; contradiction
      · simp
  · rw [apply_long _ h, apply_long _ h, zero_mul]
public instance : One (Series R α b) := ⟨const 1⟩
@[simp] theorem const_zero : const (0 : R) = (0 : Series R α b) := by apply Series.ext; intro l _; simp [const_apply]
@[simp] theorem const_add (r s : R) :
    const (r+s) = (const r + const s : Series R α b) := by
  apply Series.ext; intro l _
  cases l <;> simp
@[simp] theorem const_one : const (1 : R) = (1 : Series R α b) := rfl
@[simp] theorem const_mul (r s : R) :
    const (r*s) = (const r * const s : Series R α b) := by
  apply Series.ext; intro l _
  cases l <;> simp
@[simp] theorem one_apply (l : List α) : (1 : Series R α b) l = if l = [] then 1 else 0 :=
  const_apply 1 l
public instance : Semiring (Series R α b) where
  mul_assoc := by exact assoc
  one_mul f := by apply Series.ext; intro _ _; rw [← const_one, const_mul_apply, one_mul]
  mul_one f := by apply Series.ext; intro _ _; rw [← const_one, mul_const_apply, mul_one]
  zero_mul f := by apply Series.ext; intro l h; rw [mul_apply _ _ h]; simp
  mul_zero f := by apply Series.ext; intro l h; rw [mul_apply _ _ h]; simp
  left_distrib f g h := by
    apply Series.ext; intro l hl
    simp only [add_apply, mul_apply _ _ hl, mul_add, Finset.sum_add_distrib]
  right_distrib f g h := by
    apply Series.ext; intro l hl
    simp only [add_apply, mul_apply _ _ hl, add_mul, Finset.sum_add_distrib]
  natCast n := const n
  natCast_zero := by change const _ = _; simp
  natCast_succ n := by change const _ = const _ + _; simp
public def C : R →+* Series R α b where
  toFun := const
  map_add' := const_add
  map_zero' := const_zero
  map_mul' := const_mul
  map_one' := const_one
public instance [CommSemiring S] [Algebra S R] : Algebra S (Series R α b) where
  algebraMap := C.comp (algebraMap S R)
  commutes' s f := by
    change (const _ * f : Series R α b) = f * const _
    apply Series.ext; intro _ _; rw [const_mul_apply, mul_const_apply, Algebra.commutes]
  smul_def' s f := by
    change _ = (const _ * f : Series R α b)
    apply Series.ext; intro _ _; rw [const_mul_apply, smul_apply, Algebra.smul_def]
theorem algebraMap_eq [CommSemiring S] [Algebra S R] (s : S) :
    algebraMap S (Series R α b) s = const (algebraMap S R s) := rfl
@[simp] theorem algebraMap_apply [CommSemiring S] [Algebra S R] (s : S) (l : List α) :
    algebraMap S (Series R α b) s l = if l = [] then algebraMap S R s else 0 :=
  const_apply _ _
@[simp] theorem natCast_apply (n : ℕ) (l : List α) :
    (n : Series R α b) l = if l = [] then (n : R) else 0 :=
  const_apply _ _
public instance [Nontrivial R] : Nontrivial (Series R α b) :=
  ⟨0, 1, fun he => by simpa using congrArg (fun f => f []) he⟩
end
public instance [Ring R] : Ring (Series R α b) where
  intCast n := const n
  intCast_ofNat n := by change const _ = _; rw [Int.cast_natCast]; rfl
  intCast_negSucc n := by
    change const _ = - const _
    apply Series.ext; intro l _; cases l <;> simp
@[simp] theorem intCast_apply [Ring R] (n : ℤ) (l : List α) :
    (n : Series R α b) l = if l = [] then (n : R) else 0 :=
  const_apply _ _
section
variable [Semiring R]
@[simp] theorem ofNat_apply (n : ℕ) [n.AtLeastTwo] (l : List α) :
    (ofNat(n) : Series R α b) l = if l = [] then ofNat(n) else 0 :=
  natCast_apply n l
open scoped Classical in
public def W (l : List α) : Series R α b := of (fun q => if l = q then 1 else 0)
@[simp] theorem W_apply [DecidableEq α] (l q : List α) :
    (W l : Series R α b) q = if l = q ∧ b.Allows q.length then 1 else 0 := by
  by_cases h : b.Allows q.length
  · rw [W, of_apply _ h]
    by_cases hl : l = q <;> simp [hl, h]
  · rw [apply_long _ h]; simp [h]
theorem W_long (hl : ¬ b.Allows l.length) : W l = (0 : Series R α b) := by
  classical
  apply Series.ext; intro q hq
  have hne : l ≠ q := by rintro rfl; contradiction
  simp [hne]
@[simp] theorem W_nil : W [] = (1 : Series R α b) := by
  classical
  apply Series.ext; intro q _
  cases q <;> simp
@[simp] theorem W_mul_W (l q : List α) :
    (W l * W q : Series R α b) = W (l ++ q) := by
  classical
  apply Series.ext; intro s hs
  rw [mul_apply _ _ hs]
  calc
    _ = ∑ p ∈ splits s, if (l,q) = p then (1 : R) else 0 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨h1,h2⟩ := allows_split hs hp
      simp [h1, h2, Prod.ext_iff, and_comm, ← ite_and]
    _ = _ := by simp [hs]
public def X (a : α) : Series R α b := W [a]
theorem W_singleton (a : α) : (W [a] : Series R α b) = X a := rfl
@[simp] theorem X_apply [DecidableEq α] (a : α) (q : List α) :
    (X a : Series R α b) q = if [a] = q ∧ b.Allows q.length then 1 else 0 :=
  W_apply _ _
@[simp] theorem X_apply_nil (a : α) : (X a : Series R α b) [] = 0 := by
  classical
  simp
theorem W_cons (a : α) (l : List α) : W (a :: l) = (X a * W l : Series R α b) :=
  (W_mul_W [a] l).symm
@[simp] theorem prod_X (l : List α) :
    (l.map X).prod = (W l : Series R α b) := by
  induction l with
  | nil => simp
  | cons _ _ ih => rw [List.map_cons, List.prod_cons, ih, W_cons]
end
section
variable [CommSemiring R]
public def aug : Series R α b →ₐ[R] R where
  toFun f := f []
  map_zero' := by simp
  map_one' := by simp
  map_add' := by simp
  map_mul' := by simp
  commutes' := by simp
theorem aug_apply (f : Series R α b) : aug f = f [] := rfl
@[simp] theorem aug_X (a : α) : aug (X a : Series R α b) = 0 := X_apply_nil _
@[simp] theorem aug_W (l : List α) :
    aug (W l : Series R α b) = if l = [] then 1 else 0 := by
  classical
  simp [aug_apply]
end
section
variable [Semiring R] [Semiring S] [Semiring T]
public def map (φ : R →+* S) : Series R α b →+* Series S α b where
  toFun f := of (fun l => φ (f l))
  map_zero' := by apply Series.ext; intro _ h; simp [h]
  map_one' := by apply Series.ext; intro _ h; simp [h, apply_ite φ]
  map_add' _ _ := by apply Series.ext; intro _ h; simp [h]
  map_mul' f g := by
    apply Series.ext; intro _ h
    rw [of_apply _ h, mul_apply _ _ h, mul_apply _ _ h, map_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [map_mul, of_apply _ (allows_split h hp).1, of_apply _ (allows_split h hp).2]
@[simp] theorem map_apply (φ : R →+* S) (f : Series R α b) (l : List α) :
    map φ f l = φ (f l) := by
  by_cases h : b.Allows l.length
  · exact of_apply (fun l => φ (f l)) h
  · rw [apply_long _ h, apply_long _ h, map_zero]
@[simp] theorem map_id (f : Series R α b) : map (.id R) f = f := by apply Series.ext; intro _ _; simp
theorem map_map (ψ : S →+* T) (φ : R →+* S) (f : Series R α b) :
    map ψ (map φ f) = map (ψ.comp φ) f := by apply Series.ext; intro _ _; simp
@[simp] theorem map_W (φ : R →+* S) (l : List α) :
    map φ (W l : Series R α b) = W l := by
  classical
  apply Series.ext; intro _ _; simp [apply_ite φ]
@[simp] theorem map_X (φ : R →+* S) (a : α) :
    map φ (X a : Series R α b) = X a := map_W _ _
theorem map_smul_coeff (φ : R →+* S) (r : R) (f : Series R α b) :
    map φ (r • f) = φ r • map φ f := by apply Series.ext; intro _ _; simp
@[simp] theorem map_const (φ : R →+* S) (r : R) :
    map φ (const r : Series R α b) = const (φ r) := by apply Series.ext; intro l _; cases l <;> simp
theorem map_injective {φ : R →+* S} (h : Function.Injective φ) :
    Function.Injective (map φ : Series R α b → _) := by
  intro f g he
  apply Series.ext; intro l _
  apply h
  rw [← map_apply, ← map_apply, he]
theorem map_surjective {φ : R →+* S} (h : Function.Surjective φ) :
    Function.Surjective (map φ : Series R α b → _) := by
  intro f
  choose g hg using fun l => h (f l)
  exact ⟨of g, ext fun l hl => by rw [map_apply, of_apply _ hl, hg]⟩
end
public def mapₐ [CommSemiring T] [Semiring R] [Semiring S] [Algebra T R] [Algebra T S]
    (φ : R →ₐ[T] S) : Series R α b →ₐ[T] Series S α b where
  __ := map φ.toRingHom
  toFun := map φ.toRingHom
  commutes' t := by rw [algebraMap_eq, map_const, algebraMap_eq]; simp
@[simp] theorem mapₐ_apply [CommSemiring T] [Semiring R] [Semiring S]
    [Algebra T R] [Algebra T S] (φ : R →ₐ[T] S) (f : Series R α b) :
    mapₐ φ f = map φ.toRingHom f := rfl
@[simp] theorem aug_map [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (f : Series R α b) : aug (map φ f) = φ (aug f) := map_apply _ _ _
variable [CommSemiring R]
public def trunc (h : b ≤ c) : Series R α c →ₐ[R] Series R α b where
  toFun f := of f
  map_zero' := by apply Series.ext; intro _ hl; simp [hl]
  map_one' := by apply Series.ext; intro _ hl; simp [hl]
  map_add' _ _ := by apply Series.ext; intro _ hl; simp [hl]
  commutes' _ := by apply Series.ext; intro _ hl; simp [hl]
  map_mul' _ _ := by
    apply Series.ext; intro _ hl
    rw [of_apply _ hl, mul_apply _ _ (hl.of_le h), mul_apply _ _ hl]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [of_apply _ (allows_split hl hp).1, of_apply _ (allows_split hl hp).2]
@[simp] theorem trunc_apply (h : b ≤ c) (f : Series R α c) (hl : b.Allows l.length) :
    trunc h f l = f l := of_apply _ hl
@[simp] theorem trunc_refl (f : Series R α b) : trunc (le_refl b) f = f := of_get _
@[simp] theorem trunc_trunc {d : Bound} (g : b ≤ c) (h : c ≤ d) (f : Series R α d) :
    trunc g (trunc h f) = trunc (le_trans g h) f := by
  apply Series.ext; intro _ hl; simp [hl, hl.of_le g]
@[simp] theorem trunc_of (h : b ≤ c) (f : List α → R) :
    trunc h (of f) = of f := by
  apply Series.ext; intro _ hl; simp [hl, hl.of_le h]
theorem trunc_surjective (h : b ≤ c) :
    Function.Surjective (trunc h : Series R α c → _) :=
  fun f => ⟨of f, by rw [trunc_of, of_get]⟩
@[simp] theorem trunc_W (h : b ≤ c) (l : List α) :
    trunc h (W l : Series R α c) = W l := trunc_of _ _
@[simp] theorem trunc_X (h : b ≤ c) (a : α) :
    trunc h (X a : Series R α c) = X a := trunc_W _ _
@[simp] theorem trunc_const (h : b ≤ c) (r : R) :
    trunc h (const r : Series R α c) = const r := trunc_of _ _
@[simp] theorem aug_trunc (h : b ≤ c) (f : Series R α c) :
    aug (trunc h f) = aug f := trunc_apply _ _ (by simp)
@[simp] theorem trunc_map [CommSemiring S] (h : b ≤ c) (φ : R →+* S)
    (f : Series R α c) : trunc h (map φ f) = map φ (trunc h f) := by
  apply Series.ext; intro _ hl; simp [hl]
theorem trunc_ext {f g : Series R α b}
    (h : ∀ n (hn : Bound.fin n ≤ b), trunc hn f = trunc hn g) : f = g := by
  apply Series.ext; intro l hl
  have hle := Bound.fin_le.mpr hl
  rw [← trunc_apply hle f (Bound.fin_allows.mpr le_rfl), h]
  exact trunc_apply _ _ le_rfl
public def ofTrunc (f : ∀ n, Bound.fin n ≤ b → TWords R α n) : Series R α b :=
  ofFn (fun w => f w.val.length (Bound.fin_le.mpr w.isLe) w.val)
theorem trunc_ofTrunc (f : ∀ n, Bound.fin n ≤ b → TWords R α n)
    (hf : ∀ m n (g : Bound.fin m ≤ .fin n) (h : Bound.fin n ≤ b),
      trunc g (f n h) = f m (g.trans h))
    (n : ℕ) (hn : Bound.fin n ≤ b) :
    trunc hn (ofTrunc f) = f n hn := by
  apply Series.ext; intro l hl
  have hle := Bound.fin_le.mpr hl
  rw [trunc_apply _ _ hl, get, dif_pos (hl.of_le hn)]
  change f l.length _ l = _
  rw [← hf _ _ hle hn]
  exact trunc_apply _ _ le_rfl
public abbrev cut (n : ℕ) : Words R α →ₐ[R] TWords R α n := trunc (Bound.le_top _)
theorem cut_ext {f g : Words R α} (h : ∀ n, cut n f = cut n g) : f = g :=
  trunc_ext fun n _ => h n
end Series
end OAI.NumberTheory.Transcendence.Curves
theorem _root_.OAI.NumberTheory.Transcendence.Curves.Series.ext_iff.{_w0,_w1} : ∀ {α : Type _w0} {R : Type _w1} {b : OAI.NumberTheory.Transcendence.Curves.Bound} [inst : Zero.{_w1} R] {f g : OAI.NumberTheory.Transcendence.Curves.Series.{_w1, _w0} R α b}, Eq.{max (_w0 + 1) (_w1 + 1)} f g ↔ ∀ (l : List.{_w0} α), b.Allows (List.length.{_w0} l) → Eq.{_w1 + 1} (OAI.NumberTheory.Transcendence.Curves.Series.get.{_w0, _w1} f l) (OAI.NumberTheory.Transcendence.Curves.Series.get.{_w0, _w1} g l) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.ext; exact _h⟩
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

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.TWordsBasis ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
variable {α β γ R S T : Type*} {b c d : Bound} {l : List α} {m n : ℕ}
public def Word.equiv : Word α n ≃ (Σ i : Fin (n+1), List.Vector α i.val) where
  toFun w := ⟨⟨w.val.length, Nat.lt_succ_iff.mpr w.isLe⟩, w.val, rfl⟩
  invFun
    | ⟨i, v⟩ => ⟨v.val, by rw [v.property]; exact Nat.lt_succ_iff.mp i.isLt⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨_,_⟩, l, h⟩
    cases h
    rfl
public instance [Finite α] : Fintype (Word α n) := by
  letI := Fintype.ofFinite α
  exact Fintype.ofEquiv _ Word.equiv.symm
theorem Word.card [Fintype α] :
    Fintype.card (Word α n) =
      ∑ i : Fin (n+1), Fintype.card α ^ i.val := by
  rw [Fintype.card_congr Word.equiv]
  simp
namespace Series
public instance [Finite α] [Finite R] : Fintype (TWords R α n) := by
  classical
  letI := Fintype.ofFinite R
  exact Fintype.ofEquiv _ coeffEquiv.symm
theorem card [Finite α] [Fintype R] :
    Fintype.card (TWords R α n) = Fintype.card R ^ Fintype.card (Word α n) := by
  classical
  rw [Fintype.card_congr coeffEquiv, Fintype.card_fun]
section
variable (S) [Semiring S] [AddCommMonoid R] [Module S R]
public def coeffEquivₗ : Series R α b ≃ₗ[S] (BWord α b → R) where
  __ := coeffEquiv
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp] theorem coeffEquivₗ_apply (f : Series R α b) : coeffEquivₗ S f = f.coeff := rfl
@[simp] theorem coeffEquivₗ_symm_apply (f : BWord α b → R) :
    (coeffEquivₗ S).symm f = ofFn f := rfl
public def coeffₗ (l : List α) : Series R α b →ₗ[S] R where
  toFun f := f l
  map_add' _ _ := add_apply ..
  map_smul' _ _ := smul_apply ..
@[simp] theorem coeffₗ_apply (l : List α) (f : Series R α b) : coeffₗ S l f = f l := rfl
public instance [Finite α] [Module.Finite S R] : Module.Finite S (TWords R α n) :=
  Module.Finite.equiv (coeffEquivₗ S).symm
end
theorem W_of_length_gt [Semiring R] (hl : n < l.length) :
    W l = (0 : TWords R α n) := W_long (by simpa using hl)
theorem apply_of_length_gt [Zero R] (f : TWords R α n) (hl : n < l.length) :
    f l = 0 := apply_long _ (by simpa using hl)
section
variable [Semiring R] [Finite α]
public def basis (R α : Type*) [Semiring R] [Finite α] (n : ℕ) :
    Module.Basis (Word α n) R (TWords R α n) :=
  Module.Basis.ofEquivFun (coeffEquivₗ R)
public instance : Module.Free R (TWords R α n) := Module.Free.of_basis (basis R α n)
@[simp] theorem basis_repr (f : TWords R α n) (w : Word α n) :
    (basis R α n).repr f w = f w := by
  simp [basis, Module.Basis.ofEquivFun_repr_apply]
@[simp] theorem basis_equivFun :
    (basis R α n).equivFun = coeffEquivₗ R := Module.Basis.equivFun_ofEquivFun _
@[simp] theorem basis_apply (w : Word α n) :
    basis R α n w = W w := by
  classical
  apply (basis R α n).ext_elem
  intro q
  rw [Module.Basis.repr_self_apply, basis_repr, W_apply]
  simp [BWord.ext_iff]
theorem sum_W (f : TWords R α n) :
    ∑ w : Word α n, f w • W w = f := by
  simpa using (basis R α n).sum_repr f
theorem induction {P : TWords R α n → Prop}
    (zero : P 0) (add : ∀ f g, P f → P g → P (f+g))
    (smul : ∀ (r : R) f, P f → P (r • f))
    (word : ∀ (l : List α), l.length ≤ n → P (W l))
    (f : TWords R α n) : P f := by
  rw [← sum_W f]
  exact Finset.sum_induction _ _ add zero (fun w _ => smul _ _ (word _ w.isLe))
variable {M : Type*} [AddCommMonoid M] [Module R M]
theorem linear_ext {f g : TWords R α n →ₗ[R] M}
    (h : ∀ (l : List α), l.length ≤ n → f (W l) = g (W l)) : f = g :=
  (basis R α n).ext fun w => by rw [basis_apply]; exact h _ w.isLe
public def constr (x : Word α n → M) : TWords R α n →ₗ[R] M :=
  (basis R α n).constr ℕ x
@[simp] theorem constr_W (x : Word α n → M) (hl : l.length ≤ n) :
    (constr x : TWords R α n →ₗ[R] M) (W l) = x ⟨l, hl⟩ := by
  simpa [constr] using (basis R α n).constr_basis ℕ x ⟨l, hl⟩
theorem constr_apply (x : Word α n → M) (f : TWords R α n) :
    constr x f = ∑ w : Word α n, f w • x w := by
  simp [constr]
end
section
variable [CommSemiring R] [Finite α] [Semiring S] [Algebra R S]
theorem alg_ext {f g : TWords R α n →ₐ[R] S}
    (h : ∀ a, f (X a) = g (X a)) : f = g := by
  apply AlgHom.toLinearMap_injective
  refine linear_ext fun l hl => ?_
  clear hl
  change f (W l) = g (W l)
  induction l with
  | nil => simp
  | cons a l ih => rw [W_cons, map_mul, map_mul, h, ih]
variable (x : α → S) (hx : ∀ (l : List α), n < l.length → (l.map x).prod = 0)
include hx
private theorem eval_aux (l : List α) :
    constr (fun w => (w.val.map x).prod) (W l : TWords R α n) = (l.map x).prod := by
  by_cases h : l.length ≤ n
  · rw [constr_W _ h]
  · rw [W_of_length_gt (Nat.lt_of_not_ge h), map_zero, hx _ (Nat.lt_of_not_ge h)]
public def eval : TWords R α n →ₐ[R] S :=
  .ofLinearMap (constr (fun w => (w.val.map x).prod))
    (by rw [← W_nil, eval_aux x hx]; rfl)
    (by
      intro f g
      induction f using Series.induction with
      | zero => simp
      | add _ _ i j => rw [add_mul, map_add, map_add, add_mul, i, j]
      | smul _ _ i => rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, i]
      | word l _ =>
        induction g using Series.induction with
        | zero => simp
        | add _ _ i j => rw [mul_add, map_add, map_add, mul_add, i, j]
        | smul _ _ i => rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, i]
        | word _ _ => simp only [W_mul_W, eval_aux x hx, List.map_append, List.prod_append])
@[simp] theorem eval_W (l : List α) :
    eval x hx (W l : TWords R α n) = (l.map x).prod := eval_aux x hx l
@[simp] theorem eval_X (a : α) :
    eval x hx (X a : TWords R α n) = x a := by simp [X]
theorem eval_apply (f : TWords R α n) :
    eval x hx f = ∑ w : Word α n, f w • (w.val.map x).prod := constr_apply _ _
end
public def OrderGE [Zero R] (f : Series R α b) (n : ℕ) : Prop :=
  ∀ l : List α, l.length < n → f l = 0
section
variable [Zero R] {f : Series R α b}
@[simp] theorem orderGE_zero (f : Series R α b) : f.OrderGE 0 :=
  fun _ h => (Nat.not_lt_zero _ h).elim
theorem OrderGE.mono (hf : f.OrderGE n) (hm : m ≤ n) : f.OrderGE m :=
  fun l hl => hf l (hl.trans_le hm)
@[simp] theorem OrderGE.zero (n : ℕ) : (0 : Series R α b).OrderGE n :=
  fun _ _ => zero_apply _
theorem OrderGE.eq_zero (hf : f.OrderGE n) (h : ¬ b.Allows n) : f = 0 :=
  ext fun l hl => by rw [hf l (lt_of_not_ge (fun hle => h (hl.mono hle))), zero_apply]
@[simp] theorem orderGE_succ_iff (f : TWords R α n) : f.OrderGE (n+1) ↔ f = 0 :=
  ⟨fun h => h.eq_zero (by simp), by rintro rfl; simp⟩
theorem orderGE_one_nil : f.OrderGE 1 ↔ f [] = 0 := by
  simp [OrderGE]
end
@[simp] theorem orderGE_one [CommSemiring R] {f : Series R α b} :
    f.OrderGE 1 ↔ aug f = 0 := orderGE_one_nil
namespace OrderGE
variable {f g : Series R α b}
theorem add [AddZeroClass R] (hf : f.OrderGE n) (hg : g.OrderGE n) :
    (f+g).OrderGE n := fun l hl => by rw [add_apply, hf _ hl, hg _ hl, add_zero]
theorem neg [AddGroup R] (hf : f.OrderGE n) :
    (-f).OrderGE n := fun l hl => by rw [neg_apply, hf _ hl, neg_zero]
theorem sub [AddGroup R] (hf : f.OrderGE n) (hg : g.OrderGE n) :
    (f-g).OrderGE n := fun l hl => by rw [sub_apply, hf _ hl, hg _ hl, sub_zero]
theorem sum [AddCommMonoid R] {ι : Type*} {s : Finset ι} {f : ι → Series R α b}
    (h : ∀ i ∈ s, (f i).OrderGE n) : (∑ i ∈ s, f i).OrderGE n := by
  intro l hl
  rw [sum_apply]
  exact Finset.sum_eq_zero fun i hi => h i hi _ hl
theorem smul [Zero R] [SMulZeroClass S R] (hf : f.OrderGE n) (s : S) :
    (s • f).OrderGE n := fun l hl => by rw [smul_apply, hf _ hl, smul_zero]
variable [Semiring R]
theorem mul (hf : f.OrderGE m) (hg : g.OrderGE n) :
    (f*g).OrderGE (m+n) := by
  intro l hl
  by_cases h : b.Allows l.length
  · rw [mul_apply _ _ h]
    refine Finset.sum_eq_zero fun p hp => ?_
    by_cases hm : p.1.length < m
    · rw [hf _ hm, zero_mul]
    · rw [hg _ (by have := split_lengths hp; omega), mul_zero]
  · exact apply_long _ h
theorem mul_right (hf : f.OrderGE n) (g : Series R α b) :
    (f*g).OrderGE n := hf.mul (orderGE_zero _)
theorem mul_left (hg : g.OrderGE n) (f : Series R α b) :
    (f*g).OrderGE n := by simpa using (orderGE_zero f).mul hg
theorem pow (hf : f.OrderGE m) (n : ℕ) : (f^n).OrderGE (m*n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hf
theorem map [Semiring S] (hf : f.OrderGE n) (φ : R →+* S) :
    (map φ f).OrderGE n := fun l hl => by rw [map_apply, hf _ hl, map_zero]
end OrderGE
section
variable [Semiring R]
@[simp] theorem orderGE_W (l : List α) : (W l : Series R α b).OrderGE l.length := by
  classical
  intro q hq
  have : l ≠ q := by rintro rfl; exact lt_irrefl _ hq
  simp [this]
theorem orderGE_X (a : α) : (X a : Series R α b).OrderGE 1 := orderGE_W [a]
end
section
variable [CommSemiring R]
theorem OrderGE.trunc {f : Series R α b} (hf : f.OrderGE n) (h : c ≤ b) :
    (trunc h f).OrderGE n := by
  intro l hl
  by_cases h' : c.Allows l.length
  · rw [trunc_apply _ _ h', hf _ hl]
  · exact apply_long _ h'
theorem trunc_eq_zero (h : Bound.fin n ≤ b) {f : Series R α b} :
    trunc h f = 0 ↔ f.OrderGE (n+1) := by
  constructor
  · intro hf l hl
    have hm : (Bound.fin n).Allows l.length := Nat.lt_succ_iff.mp hl
    rw [← trunc_apply h f hm, hf, zero_apply]
  · intro hf
    exact (hf.trunc h).eq_zero (by simp)
theorem orderGE_pow {f : Series R α b} (hf : aug f = 0) (n : ℕ) :
    (f^n).OrderGE n := by simpa using (orderGE_one.mpr hf).pow n
theorem pow_eq_zero {f : TWords R α n} (hf : aug f = 0) :
    f^(n+1) = 0 := (orderGE_succ_iff _).mp (orderGE_pow hf _)
theorem orderGE_prod {x : β → Series R α b} (hx : ∀ i, aug (x i) = 0) (l : List β) :
    (l.map x).prod.OrderGE l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
    exact (orderGE_one.mpr (hx i)).mul ih
theorem prod_eq_zero {x : β → TWords R α n} (hx : ∀ i, aug (x i) = 0)
    (l : List β) (hl : n < l.length) : (l.map x).prod = 0 :=
  (orderGE_prod hx l).eq_zero (by simpa)
end
section
variable [Semiring R] [DecidableEq α]
theorem X_mul_apply_cons (a a' : α) (f : Series R α b)
    (hl : b.Allows (a' :: l).length) :
    (X a * f : Series R α b) (a' :: l) = if a = a' then f l else 0 := by
  have hb : b.Allows 1 := hl.mono (by simp)
  rw [mul_apply _ _ hl, sum_splits_cons, X_apply_nil, zero_mul, zero_add]
  rw [Finset.sum_eq_single_of_mem ([],l) (by simp)]
  · by_cases ha : a = a' <;> simp [ha, hb]
  · rintro ⟨_|_, q⟩ hp hne
    · simp at hp; subst q; contradiction
    · simp
end
section
variable [CommSemiring R]
public def tail (a : α) : Series R α b →ₗ[R] Series R α b where
  toFun f := of (fun l => f (a :: l))
  map_add' _ _ := by apply Series.ext; intro _ h; simp [h]
  map_smul' _ _ := by apply Series.ext; intro _ h; simp [h]
@[simp] theorem tail_apply (a : α) (f : Series R α b) (l : List α) :
    tail a f l = f (a :: l) := by
  by_cases h : b.Allows l.length
  · exact of_apply (fun l => f (a :: l)) h
  · rw [apply_long _ h, apply_long _ (fun h' => h (h'.mono (by simp)))]
theorem OrderGE.tail {f : Series R α b} (hf : f.OrderGE (n+1)) (a : α) :
    (tail a f).OrderGE n := fun l hl => by rw [tail_apply, hf _ (by simpa)]
theorem split_tail [Fintype α] (f : Series R α b) :
    const (aug f) + ∑ a : α, X a * tail a f = f := by
  classical
  apply Series.ext; intro l hl
  cases l with
  | nil => simp [aug_apply]
  | cons _ _ => simp [X_mul_apply_cons _ _ _ hl]
end
section
variable [CommSemiring R] [CommSemiring S] [Finite α]
theorem OrderGE.hom (φ : Series R α b →+* Series S β c)
    (hx : ∀ i, aug (φ (X i)) = 0)
    {f : Series R α b} (hf : f.OrderGE n) : (φ f).OrderGE n := by
  let := Fintype.ofFinite α
  induction n generalizing f with
  | zero => exact orderGE_zero _
  | succ n ih =>
    have hz : aug f = 0 := hf [] (by simp)
    rw [← split_tail f, hz, const_zero, zero_add, map_sum]
    refine OrderGE.sum fun i _ => ?_
    rw [map_mul, Nat.add_comm]
    exact (orderGE_one.mpr (hx i)).mul (ih (hf.tail i))
theorem ring_ext_aug {φ ψ : Series R α b →+* Series S β c}
    (hC : ∀ r, φ (const r) = ψ (const r)) (hX : ∀ i, φ (X i) = ψ (X i))
    (h : ∀ i, aug (φ (X i)) = 0) : φ = ψ := by
  let := Fintype.ofFinite α
  suffices hm : ∀ n (f : Series R α b) (l : List β), l.length < n → φ f l = ψ f l from
    RingHom.ext fun f => ext fun l _ => hm _ f l (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro f l hl
    by_cases hc : c.Allows l.length
    · rw [← split_tail f, map_add, map_add, hC, map_sum, map_sum, add_apply, add_apply,
          sum_apply, sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_mul, ← hX, mul_apply _ _ hc, mul_apply _ _ hc]
      refine Finset.sum_congr rfl fun p hp => ?_
      by_cases hp0 : p.1 = []
      · rw [hp0, ← aug_apply, h, zero_mul, zero_mul]
      · have : p.2.length < n := by
          have hne : 0 < p.1.length := Nat.pos_of_ne_zero (by simpa)
          have := split_lengths hp
          omega
        rw [ih _ _ this]
    · rw [apply_long _ hc, apply_long _ hc]
variable [Algebra R S]
omit [Finite α] in
theorem alg_const (φ : Series R α b →ₐ[R] Series S β c) (r : R) :
    φ (const r) = const (algebraMap R S r) :=
  φ.commutes r
theorem alg_ext_aug {φ ψ : Series R α b →ₐ[R] Series S β c}
    (hX : ∀ i, φ (X i) = ψ (X i))
    (h : ∀ i, aug (φ (X i)) = 0) : φ = ψ :=
  AlgHom.coe_ringHom_injective <|
    ring_ext_aug (fun r => (alg_const φ r).trans (alg_const ψ r).symm) hX h
theorem OrderGE.alg (φ : Series R α b →ₐ[R] Series S β c)
    (hx : ∀ i, aug (φ (X i)) = 0)
    {f : Series R α b} (hf : f.OrderGE n) : (φ f).OrderGE n := hf.hom φ.toRingHom hx
theorem aug_alg (φ : Series R α b →ₐ[R] Series S β c)
    (hx : ∀ i, aug (φ (X i)) = 0) (f : Series R α b) :
    aug (φ f) = algebraMap R S (aug f) := by
  let := Fintype.ofFinite α
  have hc (s : S) : aug (const s : Series S β c) = s := const_apply_nil _
  conv_lhs => rw [← split_tail f]
  simp [hx, alg_const, hc]
end
section
variable [CommSemiring R] [Semiring S] [Algebra R S]
variable (f : ∀ n, Bound.fin n ≤ b → S →ₐ[R] TWords R α n)
  (hf : ∀ m n (g : Bound.fin m ≤ .fin n) (h : Bound.fin n ≤ b) (s : S),
    trunc g (f n h s) = f m (g.trans h) s)
include hf
public def ofTruncAlg : S →ₐ[R] Series R α b where
  toFun s := ofTrunc (fun n h => f n h s)
  map_zero' := trunc_ext (by
    intro n h
    rw [trunc_ofTrunc _ (fun _ _ _ _ => hf ..), map_zero, map_zero])
  map_one' := trunc_ext (by
    intro n h
    rw [trunc_ofTrunc _ (fun _ _ _ _ => hf ..), map_one, map_one])
  map_add' s t := trunc_ext (by
    intro n h
    rw [map_add, trunc_ofTrunc, trunc_ofTrunc, trunc_ofTrunc, map_add] <;>
      exact fun _ _ _ _ => hf ..)
  map_mul' s t := trunc_ext (by
    intro n h
    rw [map_mul, trunc_ofTrunc, trunc_ofTrunc, trunc_ofTrunc, map_mul] <;>
      exact fun _ _ _ _ => hf ..)
  commutes' r := trunc_ext (by
    intro n h
    rw [trunc_ofTrunc _ (fun _ _ _ _ => hf ..), AlgHom.commutes, AlgHom.commutes])
theorem trunc_ofTruncAlg (n : ℕ) (h : Bound.fin n ≤ b) (s : S) :
    trunc h (ofTruncAlg f hf s) = f n h s :=
  trunc_ofTrunc (fun n h => f n h s) (fun _ _ _ _ => hf ..) n h
end
section
variable [CommSemiring R] [Finite α]
variable (x : α → Series R β b) (hx : ∀ i, aug (x i) = 0)
include hx
public def subst : Series R α b →ₐ[R] Series R β b :=
  ofTruncAlg
    (fun n h => (eval (fun i => trunc h (x i)) (prod_eq_zero (by simp [hx]))).comp (trunc h))
    (by
      intro m n g h f
      rw [← AlgHom.comp_apply]
      apply DFunLike.congr_fun
      apply alg_ext_aug
      · simp
      · simp [hx])
@[simp] theorem subst_X (i : α) : subst x hx (X i) = x i := by
  refine trunc_ext fun n h => ?_
  rw [subst, trunc_ofTruncAlg, AlgHom.comp_apply, trunc_X, eval_X]
@[simp] theorem aug_subst (f : Series R α b) : aug (subst x hx f) = aug f :=
  aug_alg _ (by simp [hx]) _
@[simp] theorem subst_const (r : R) : subst x hx (const r) = const r := alg_const _ _
@[simp] theorem subst_W (l : List α) : subst x hx (W l) = (l.map x).prod := by
  induction l with
  | nil => simp
  | cons _ _ ih => rw [W_cons, map_mul, subst_X, ih, List.map_cons, List.prod_cons]
theorem OrderGE.subst {f : Series R α b} (hf : f.OrderGE n) :
    (subst x hx f).OrderGE n := hf.alg _ (by simp [hx])
theorem trunc_subst (h : c ≤ b) (f : Series R α b) :
    trunc h (subst x hx f) =
      subst (fun i => trunc h (x i)) (by simp [hx]) (trunc h f) := by
  simp only [← AlgHom.comp_apply]
  apply DFunLike.congr_fun
  apply alg_ext_aug
  · simp
  · simp [hx]
theorem subst_subst [Finite β] (y : β → Series R γ b) (hy : ∀ i, aug (y i) = 0)
    (f : Series R α b) :
    subst y hy (subst x hx f) = subst (fun i => subst y hy (x i)) (by simp [hx]) f := by
  rw [← AlgHom.comp_apply]
  apply DFunLike.congr_fun
  apply alg_ext_aug
  · simp
  · simp [hx]
theorem map_subst [CommSemiring S] (φ : R →+* S) (f : Series R α b) :
    map φ (subst x hx f) =
      subst (fun i => map φ (x i)) (by simp [hx]) (map φ f) := by
  let y := fun i => map φ (x i)
  have hy : ∀ i, aug (y i) = 0 := by simp [y, hx]
  suffices h : (map φ).comp (subst x hx).toRingHom =
      (subst y hy).toRingHom.comp (map φ) from DFunLike.congr_fun h f
  apply ring_ext_aug
  · simp
  · simp [y]
  · simp [hx]
omit hx in
@[simp] theorem subst_id (f : Series R α b) :
    subst X aug_X f = f :=
  DFunLike.congr_fun (g := AlgHom.id R _) (alg_ext_aug (by simp) (by simp)) f
end
section
variable [CommSemiring R] [Finite α]
theorem subst_fin (x : α → TWords R β n) (hx : ∀ i, aug (x i) = 0) :
    subst x hx = eval x (prod_eq_zero hx) := alg_ext (by simp)
theorem subst_fin_apply (x : α → TWords R β n) (hx : ∀ i, aug (x i) = 0)
    (f : TWords R α n) :
    subst x hx f = ∑ w : Word α n, f w • (w.val.map x).prod := by
  rw [subst_fin, eval_apply]
theorem subst_apply (x : α → Series R β b) (hx : ∀ i, aug (x i) = 0)
    (f : Series R α b) (l : List β) :
    subst x hx f l = ∑ w : Word α l.length, f w • (w.val.map x).prod l := by
  by_cases hl : b.Allows l.length
  · have h := Bound.fin_le.mpr hl
    have h' : (Bound.fin l.length).Allows l.length := le_rfl
    rw [← trunc_apply h _ h', trunc_subst, subst_fin_apply, sum_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [smul_apply, trunc_apply _ _ w.isLe, ← trunc_apply h (w.val.map x).prod h',
        map_list_prod, List.map_map, Function.comp_def]
  · simp [apply_long _ hl]
end
theorem map_ring_inverse {M N F : Type*} [MonoidWithZero M] [MonoidWithZero N]
    [FunLike F M N] [MonoidHomClass F M N] (φ : F) {x : M} (h : IsUnit x) :
    φ (Ring.inverse x) = Ring.inverse (φ x) :=
  left_inv_eq_right_inv (by rw [← map_mul, Ring.inverse_mul_cancel _ h, map_one])
    (Ring.mul_inverse_cancel _ (h.map φ))
variable [CommRing R]
private theorem geom {f : TWords R α n} (hf : aug f = 1) :
    let g := ∑ i ∈ Finset.range (n+1), (1 - f)^i
    f * g = 1 ∧ g * f = 1 := by
  have hz : (1-f)^(n+1) = 0 := pow_eq_zero (by simp [hf])
  constructor
  · simpa [hz] using mul_neg_geom_sum (1-f) (n+1)
  · simpa [hz] using geom_sum_mul_neg (1-f) (n+1)
private theorem unit_fin {f : TWords R α n} (hf : aug f = 1) : IsUnit f :=
  isUnit_iff_exists.mpr ⟨_, geom hf⟩
theorem isUnit_of_aug_one {f : Series R α b} (hf : aug f = 1) : IsUnit f := by
  let g := ofTrunc (fun _ h => Ring.inverse (trunc h f))
  have hu (n) (h : Bound.fin n ≤ b) : IsUnit (trunc h f) := unit_fin (by simp [hf])
  have hg (n) (h : Bound.fin n ≤ b) : trunc h g = Ring.inverse (trunc h f) :=
    trunc_ofTrunc _ (fun _ _ _ _ => by rw [map_ring_inverse _ (hu ..), trunc_trunc]) n h
  refine isUnit_iff_exists.mpr ⟨g, trunc_ext fun n h => ?_, trunc_ext fun n h => ?_⟩
  · rw [map_mul, map_one, hg, Ring.mul_inverse_cancel _ (hu n h)]
  · rw [map_mul, map_one, hg, Ring.inverse_mul_cancel _ (hu n h)]
theorem isUnit_iff {f : Series R α b} : IsUnit f ↔ IsUnit (aug f) := by
  refine ⟨fun h => h.map aug, ?_⟩
  rintro ⟨u, hu⟩
  have h : aug (C (↑(u⁻¹ : Rˣ) : R) * f) = 1 := by
    rw [map_mul, ← hu]
    rw [show aug (C (↑(u⁻¹ : Rˣ) : R) : Series R α b) = _ from const_apply_nil _]
    exact Units.inv_mul u
  simpa [← mul_assoc, ← map_mul] using
    (u.isUnit.map C).mul (isUnit_of_aug_one h)
theorem inverse_eq_sum {f : TWords R α n} (hf : aug f = 1) :
    Ring.inverse f = ∑ i ∈ Finset.range (n+1), (1-f)^i :=
  left_inv_eq_right_inv (Ring.inverse_mul_cancel _ (isUnit_of_aug_one hf)) (geom hf).1
@[simp] theorem aug_inverse (f : Series R α b) :
    aug (Ring.inverse f) = Ring.inverse (aug f) := by
  by_cases h : IsUnit f
  · exact map_ring_inverse _ h
  · rw [Ring.inverse_non_unit _ h, Ring.inverse_non_unit _ (mt isUnit_iff.mpr h), map_zero]
@[simp] theorem trunc_inverse (h : c ≤ b) (f : Series R α b) :
    trunc h (Ring.inverse f) = Ring.inverse (trunc h f) := by
  by_cases hu : IsUnit f
  · exact map_ring_inverse _ hu
  · have hu' : ¬ IsUnit (trunc h f) := by simpa [isUnit_iff] using hu
    rw [Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ hu', map_zero]
@[simp] theorem subst_inverse [Finite α] (x : α → Series R β b)
    (hx : ∀ i, aug (x i) = 0) (f : Series R α b) :
    subst x hx (Ring.inverse f) = Ring.inverse (subst x hx f) := by
  by_cases hu : IsUnit f
  · exact map_ring_inverse _ hu
  · have hu' : ¬ IsUnit (subst x hx f) := by simpa [isUnit_iff] using hu
    rw [Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ hu', map_zero]
public def principal (R α : Type*) [CommRing R] (b : Bound) : Submonoid (Series R α b) where
  carrier := {f | aug f = 1}
  one_mem' := map_one aug
  mul_mem' := by simp +contextual
@[simp] theorem mem_principal {f : Series R α b} :
    f ∈ principal R α b ↔ aug f = 1 := Iff.rfl
@[simp] theorem aug_principal (f : principal R α b) : aug (f : Series R α b) = 1 := f.property
public instance : Group (principal R α b) where
  inv f := ⟨Ring.inverse f.val, by simp [Ring.inverse_one]⟩
  inv_mul_cancel f := Subtype.ext (Ring.inverse_mul_cancel _ (isUnit_of_aug_one f.property))
@[simp] theorem coe_principal_inv (f : principal R α b) :
    ((f⁻¹ : principal R α b) : Series R α b) = Ring.inverse f.val := rfl
end Series
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.Structure.Jordan ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix Polynomial
variable {K L n : Type*} [Field K] [Field L] [Fintype n] [DecidableEq n]
public def IsSS (A : Matrix n n K) : Prop := Module.End.IsSemisimple (Matrix.toLinAlgEquiv' A)
public def IsUnip (g : GL n K) : Prop := IsNilpotent (g.val - 1)
public def Unipotent (G : Subgroup (GL n K)) : Prop := ∀ ⦃g⦄, g ∈ G → IsUnip g
private abbrev matEnd : Matrix n n K ≃ₐ[K] Module.End K (n → K) := Matrix.toLinAlgEquiv'
theorem isSS_iff_exists_annihilator {A : Matrix n n K} :
    IsSS A ↔ ∃ p : K[X], Squarefree p ∧ aeval A p = 0 := by
  change Module.End.IsSemisimple (matEnd A) ↔ _
  constructor
  · intro h
    refine ⟨_, h.minpoly_squarefree, matEnd.injective ?_⟩
    rw [← aeval_algHom_apply, minpoly.aeval, map_zero]
  · rintro ⟨p, hp, h⟩
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp
    rw [aeval_algHom_apply, h, map_zero]
theorem isSS_one : IsSS (1 : Matrix n n K) := by
  change Module.End.IsSemisimple (matEnd (1 : Matrix n n K))
  rw [map_one]
  exact Module.End.isSemisimple_id
theorem isUnip_one : IsUnip (1 : GL n K) := by simp [IsUnip]
theorem IsSS.map [PerfectField K] {A : Matrix n n K} (h : IsSS A) (σ : K →+* L) :
    IsSS (A.map σ) := by
  obtain ⟨p, hp, h⟩ := isSS_iff_exists_annihilator.mp h
  have hc : (algebraMap L (Matrix n n L)).comp σ =
      σ.mapMatrix.comp (algebraMap K (Matrix n n K)) := by
    ext a i j
    simp [Matrix.algebraMap_matrix_apply, apply_ite σ]
  refine isSS_iff_exists_annihilator.mpr
    ⟨p.map σ, ((PerfectField.separable_iff_squarefree.mpr hp).map).squarefree, ?_⟩
  change aeval (σ.mapMatrix A) _ = _
  rw [← map_aeval_eq_aeval_map hc, h, map_zero]
theorem IsUnip.map {g : GL n K} (h : IsUnip g) (σ : K →+* L) :
    IsUnip (GeneralLinearGroup.map σ g) := by
  have hn := IsNilpotent.map h σ.mapMatrix
  rw [map_sub, map_one] at hn
  exact hn
section Perfect
variable [PerfectField K]
theorem matrix_additive_jordan_exists (A : Matrix n n K) :
    ∃ S : Matrix n n K, IsSS S ∧ IsNilpotent (A - S) ∧ Commute A S := by
  obtain ⟨N, -, S, hSm, hN, hS, h⟩ := Module.End.exists_isNilpotent_isSemisimple
    (f := matEnd A)
  have hNS : matEnd A - S = N := sub_eq_iff_eq_add.mpr h
  refine ⟨matEnd.symm S, ?_, ?_, ?_⟩
  · change Module.End.IsSemisimple (matEnd (matEnd.symm S))
    simpa only [AlgEquiv.apply_symm_apply] using hS
  · rw [← hNS] at hN
    simpa using hN.map matEnd.symm
  · have hc := Algebra.commute_of_mem_adjoin_singleton_of_commute hSm (.refl _)
    simpa using hc.map matEnd.symm
theorem matrix_additive_jordan_unique {A S T : Matrix n n K}
    (hs : IsSS S) (hns : IsNilpotent (A - S)) (hcs : Commute A S)
    (ht : IsSS T) (hnt : IsNilpotent (A - T)) (hct : Commute A T) : S = T := by
  apply matEnd.injective
  refine (Module.End.isNilpotent_isSemisimple_unique (hns.map matEnd) hs (hnt.map matEnd) ht
    ((hcs.sub_left (.refl _)).map matEnd) ((hct.sub_left (.refl _)).map matEnd) ?_).2
  simp
theorem exists_ssPart (g : GL n K) :
    ∃ s : GL n K, IsSS s.val ∧ IsNilpotent (g.val - s.val) ∧ Commute g s := by
  obtain ⟨S, hs, hn, hc⟩ := matrix_additive_jordan_exists g.val
  have hu : IsUnit S := by
    have := hn.neg.isUnit_add_right_of_commute g.isUnit
      (((Commute.refl _).sub_left hc.symm).neg_left)
    simpa using this
  exact ⟨hu.unit, hs, hn, Commute.units_val_iff.mp hc⟩
public def ssPart (g : GL n K) : GL n K := (exists_ssPart g).choose
public def uPart (g : GL n K) : GL n K := (ssPart g)⁻¹ * g
theorem isSS_ssPart (g : GL n K) : IsSS (ssPart g).val :=
  (exists_ssPart g).choose_spec.1
theorem isNilpotent_sub_ssPart (g : GL n K) : IsNilpotent (g.val - (ssPart g).val) :=
  (exists_ssPart g).choose_spec.2.1
theorem commute_ssPart (g : GL n K) : Commute g (ssPart g) :=
  (exists_ssPart g).choose_spec.2.2
theorem isUnip_uPart (g : GL n K) : IsUnip (uPart g) := by
  have := (((commute_ssPart g).symm.units_val.sub_right (.refl _)).units_inv_left).isNilpotent_mul_left
    (isNilpotent_sub_ssPart g)
  simpa [mul_sub, IsUnip, uPart] using this
theorem commute_parts (g : GL n K) : Commute (ssPart g) (uPart g) :=
  (Commute.refl _).inv_right.mul_right (commute_ssPart g).symm
theorem ssPart_mul_uPart (g : GL n K) : ssPart g * uPart g = g := mul_inv_cancel_left _ _
theorem jordan_unique {g s u : GL n K} (hs : IsSS s.val) (hu : IsUnip u) (h : Commute s u)
    (he : s * u = g) :
    ssPart g = s ∧ uPart g = u := by
  subst g
  have he : ssPart (s * u) = s := by
    apply Units.ext
    refine matrix_additive_jordan_unique (isSS_ssPart _) (isNilpotent_sub_ssPart _)
      (commute_ssPart _).units_val hs ?_ (((Commute.refl _).mul_left h.symm).units_val)
    simpa [mul_sub] using (h.units_val.sub_right (.one_right _)).isNilpotent_mul_left hu
  exact ⟨he, by rw [uPart, he, inv_mul_cancel_left]⟩
theorem IsSS.ssPart_eq {g : GL n K} (h : IsSS g.val) :
    ssPart g = g :=
  (jordan_unique h isUnip_one (.one_right _) (mul_one _)).1
theorem IsUnip.ssPart_eq {g : GL n K} (h : IsUnip g) :
    ssPart g = 1 :=
  (jordan_unique (g := g) (s := 1) isSS_one h (.one_left _) (one_mul _)).1
theorem IsUnip.eq_one_of_isSS {g : GL n K} (h : IsUnip g) (hs : IsSS g.val) :
    g = 1 :=
  hs.ssPart_eq.symm.trans h.ssPart_eq
theorem ssPart_map [PerfectField L] (σ : K →+* L) (g : GL n K) :
    ssPart (GeneralLinearGroup.map σ g) = GeneralLinearGroup.map σ (ssPart g) := by
  refine (jordan_unique (s := GeneralLinearGroup.map σ (ssPart g))
    ((isSS_ssPart g).map σ) ((isUnip_uPart g).map σ)
    ((commute_parts g).map (GeneralLinearGroup.map σ)) ?_).1
  rw [← map_mul, ssPart_mul_uPart]
theorem uPart_map [PerfectField L] (σ : K →+* L) (g : GL n K) :
    uPart (GeneralLinearGroup.map σ g) = GeneralLinearGroup.map σ (uPart g) := by
  rw [uPart, uPart, map_mul, map_inv, ssPart_map]
end Perfect
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.Structure.NilExp ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
namespace NilSeries
open PowerSeries
private lemma deriv_eq_imp_eq {f g : ℚ⟦X⟧}
    (h0 : constantCoeff f = constantCoeff g)
    (hd : PowerSeries.derivative ℚ f = PowerSeries.derivative ℚ g) : f = g := by
  ext n
  cases n with
  | zero => simpa using h0
  | succ n =>
    have h := congrArg (coeff n) hd
    simp only [coeff_derivative] at h
    exact mul_right_cancel₀ (by positivity : ((n : ℚ) + 1) ≠ 0) h
private lemma one_add_X_mul_deriv_log :
    (1 + X : ℚ⟦X⟧) * PowerSeries.derivative ℚ (log ℚ) = 1 := by
  rw [deriv_log]
  ext n
  cases n with
  | zero => simp [add_mul, coeff_one]
  | succ n =>
    simp [add_mul, coeff_one, coeff_succ_X_mul, pow_succ]
private lemma constCoeff_subst_zero {f g : ℚ⟦X⟧} (hg : HasSubst g) (hg0 : constantCoeff g = 0) :
    constantCoeff (f.subst g) = constantCoeff f := by
  change MvPowerSeries.constantCoeff (f.subst g) = constantCoeff f
  rw [constantCoeff_subst hg, finsum_eq_single _ 0]
  · simp
  · intro d hd
    have hpow : MvPowerSeries.constantCoeff (g ^ d) = 0 := by
      change constantCoeff (g ^ d) = 0
      rw [map_pow, hg0, zero_pow hd]
    rw [hpow, smul_zero]
private theorem log_exp : (log ℚ).subst (exp ℚ - 1) = X := by
  have hg0 : constantCoeff (exp ℚ - 1) = 0 := by
    rw [map_sub, constantCoeff_exp, map_one, sub_self]
  have hg : HasSubst (exp ℚ - 1) := HasSubst.of_constantCoeff_zero hg0
  have h1 : (exp ℚ) * (PowerSeries.derivative ℚ (log ℚ)).subst (exp ℚ - 1) = 1 := by
    have hs := congrArg (substAlgHom hg) one_add_X_mul_deriv_log
    simp only [map_mul, map_add, map_one, substAlgHom_X, coe_substAlgHom] at hs
    simpa [add_sub_cancel] using hs
  apply deriv_eq_imp_eq
  · rw [constCoeff_subst_zero hg hg0, constantCoeff_log, constantCoeff_X]
  · rw [derivative_subst hg, map_sub, derivative_exp, (PowerSeries.derivative ℚ).map_one_eq_zero,
        sub_zero, mul_comm, h1, derivative_X]
private theorem exp_log : (exp ℚ - 1).subst (log ℚ) = X := by
  have hlog : HasSubst (log ℚ) := HasSubst.log
  have h : (exp ℚ).subst (log ℚ) = 1 + X := by
    set f : ℚ⟦X⟧ := (exp ℚ).subst (log ℚ)
    have hode : (1 + X : ℚ⟦X⟧) * PowerSeries.derivative ℚ f = f := by
      have hd : PowerSeries.derivative ℚ f = f * PowerSeries.derivative ℚ (log ℚ) := by
        simpa [f, derivative_exp] using derivative_subst hlog (f := exp ℚ)
      rw [hd, ← mul_assoc, mul_comm (1 + X), mul_assoc, one_add_X_mul_deriv_log, mul_one]
    have hrec : ∀ n : ℕ, ((n + 1 : ℕ) : ℚ) * coeff (n + 1) f = (1 - (n : ℚ)) * coeff n f := by
      intro n
      have hc := congrArg (coeff n) hode
      cases n with
      | zero =>
        simp only [add_mul, one_mul, map_add, coeff_zero_X_mul, add_zero, coeff_derivative] at hc
        simpa using hc
      | succ m =>
        simp only [add_mul, one_mul, map_add, coeff_succ_X_mul, coeff_derivative] at hc
        push_cast at hc ⊢
        linarith
    have hc0 : coeff 0 f = 1 := by
      rw [coeff_zero_eq_constantCoeff]
      rw [constCoeff_subst_zero hlog constantCoeff_log, constantCoeff_exp]
    have hc1 : coeff 1 f = 1 := by
      have h0 := hrec 0; rw [hc0] at h0; norm_num at h0; exact h0
    have hcge : ∀ k : ℕ, coeff (k + 2) f = 0 := by
      intro k
      induction k with
      | zero =>
        have h1 := hrec 1; rw [hc1] at h1; norm_num at h1; exact h1
      | succ m ih =>
        have hm := hrec (m + 2); rw [ih, mul_zero] at hm
        exact (mul_eq_zero.mp hm).resolve_left (by positivity)
    ext n
    rcases n with _ | _ | k
    · simp [hc0]
    · simp [hc1]
    · simp [hcge k, coeff_one, coeff_X]
  rw [subst_sub hlog, h, ← coe_substAlgHom hlog, map_one, add_sub_cancel_left]
variable {A : Type*} [Ring A] [Algebra ℚ A] {a : A}
private theorem exists_hom (h : IsNilpotent a) :
    ∃ f : ℚ⟦X⟧ →ₐ[ℚ] A, f X = a := by
  obtain ⟨m, hm⟩ := h
  have ht (p : Polynomial ℚ) :
      Polynomial.aeval a (trunc (m+2) (p : ℚ⟦X⟧)) = Polynomial.aeval a p := by
    have hd : Polynomial.X ^ (m+2) ∣ trunc (m+2) (p : ℚ⟦X⟧) - p :=
      Polynomial.X_pow_dvd_iff.mpr fun i hi => by simp [coeff_trunc, hi]
    obtain ⟨q, hq⟩ := hd
    rw [← sub_eq_zero, ← map_sub, hq, map_mul, map_pow, Polynomial.aeval_X,
      pow_add, hm, zero_mul, zero_mul]
  let f : ℚ⟦X⟧ →ₐ[ℚ] A := {
    toFun x := Polynomial.aeval a (trunc (m+2) x)
    map_one' := by rw [trunc_one, map_one]
    map_zero' := by rw [map_zero, map_zero]
    map_add' := by intros; rw [map_add, map_add]
    map_mul' := by
      intro x y
      rw [← trunc_trunc_mul_trunc, ← Polynomial.coe_mul, ht, map_mul]
    commutes' := by
      intro q
      change Polynomial.aeval a (trunc _ (C q)) = _
      rw [trunc_C, Polynomial.aeval_C]
  }
  refine ⟨f, ?_⟩
  change Polynomial.aeval a (trunc _ X) = _
  rw [trunc_X, Polynomial.aeval_X]
private theorem hom_eq_sum (f : ℚ⟦X⟧ →ₐ[ℚ] A) {n : ℕ} (hn : f X ^ n = 0) (s : ℚ⟦X⟧) :
    f s = ∑ i ∈ Finset.range n, coeff i s • f X ^ i := by
  let t := ∑ i ∈ Finset.range n, coeff i s • (X : ℚ⟦X⟧) ^ i
  have hd : X ^ n ∣ s - t := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    simp [t, coeff_X_pow, hi]
  have h : f s = f t := by
    obtain ⟨q, hq⟩ := hd
    rw [← sub_eq_zero, ← map_sub, hq, map_mul, map_pow, hn, zero_mul]
  rw [h]
  simp [t]
private theorem hom_exp (f : ℚ⟦X⟧ →ₐ[ℚ] A) (h : IsNilpotent (f X)) :
    f (exp ℚ) = IsNilpotent.exp (f X) := by
  obtain ⟨n, hn⟩ := h
  rw [hom_eq_sum f hn, IsNilpotent.exp_eq_sum hn]
  simp [coeff_exp]
public def logOnePlus (a : A) : A :=
  ∑ i ∈ Finset.range (nilpotencyClass a), ((-1 : ℚ) ^ (i+1) / i) • a ^ i
private theorem hom_log_aux (f : ℚ⟦X⟧ →ₐ[ℚ] A) {n : ℕ} (hn : f X ^ n = 0) :
    f (log ℚ) = ∑ i ∈ Finset.range n, ((-1 : ℚ) ^ (i+1) / i) • f X ^ i := by
  rw [hom_eq_sum f hn]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i = 0 <;> simp [h]
private theorem hom_log (f : ℚ⟦X⟧ →ₐ[ℚ] A) (h : IsNilpotent (f X)) :
    f (log ℚ) = logOnePlus (f X) :=
  hom_log_aux f (pow_nilpotencyClass h)
theorem logOnePlus_eq_sum {n : ℕ} (hn : a ^ n = 0) :
    logOnePlus a = ∑ i ∈ Finset.range n, ((-1 : ℚ) ^ (i+1) / i) • a ^ i := by
  have h : IsNilpotent a := ⟨n, hn⟩
  obtain ⟨f, rfl⟩ := exists_hom h
  rw [← hom_log f h, hom_log_aux f hn]
theorem isNilpotent_log (h : IsNilpotent a) : IsNilpotent (logOnePlus a) := by
  obtain ⟨f, rfl⟩ := exists_hom h
  obtain ⟨s, hs⟩ := X_dvd_iff.mpr (constantCoeff_log (A := ℚ))
  rw [← hom_log f h, hs, map_mul]
  exact ((Commute.all X s).map f).isNilpotent_mul_right h
theorem logOnePlus_exp_sub_one (h : IsNilpotent a) :
    logOnePlus (IsNilpotent.exp a - 1) = a := by
  obtain ⟨f, rfl⟩ := exists_hom h
  let g := f.comp (substAlgHom HasSubst.exp_sub_one)
  have hg : g X = IsNilpotent.exp (f X) - 1 := by
    dsimp only [g]
    rw [AlgHom.comp_apply, substAlgHom_X, map_sub, map_one, hom_exp f h]
  rw [← hg, ← hom_log g (hg.symm ▸ h.isNilpotent_exp_sub_one)]
  dsimp only [g]
  rw [AlgHom.comp_apply, coe_substAlgHom, log_exp]
theorem exp_logOnePlus (h : IsNilpotent a) :
    IsNilpotent.exp (logOnePlus a) = a + 1 := by
  obtain ⟨f, rfl⟩ := exists_hom h
  let g := f.comp (substAlgHom HasSubst.log)
  have hg : g X = logOnePlus (f X) := by
    dsimp only [g]
    rw [AlgHom.comp_apply, substAlgHom_X, hom_log f h]
  rw [← hg, ← hom_exp g (hg.symm ▸ isNilpotent_log h), ← sub_eq_iff_eq_add, ← map_one g,
    ← map_sub]
  dsimp only [g]
  rw [AlgHom.comp_apply, coe_substAlgHom, exp_log]
end NilSeries
open Matrix
variable {K L n : Type*} [Field K] [Field L] [Fintype n] [DecidableEq n]
variable {X Y : Matrix n n K} {g h : GL n K}
theorem isNilpotent_iff_pow_card : IsNilpotent X ↔ X ^ Fintype.card n = 0 := by
  refine ⟨fun h => ?_, fun h => ⟨_, h⟩⟩
  have he := X.aeval_self_charpoly
  rw [sub_eq_zero.mp (isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero,
    map_pow, Polynomial.aeval_X] at he
  exact he
variable [CharZero K] [CharZero L]
open Classical in
public def nilExp (X : Matrix n n K) : GL n K :=
  if h : IsNilpotent X then h.isUnit_exp.unit else 1
public def nilLog (g : GL n K) : Matrix n n K :=
  ∑ i ∈ Finset.range (Fintype.card n),
    ((-1 : ℚ) ^ (i+1) / i) • (g.val - 1) ^ i
theorem nilExp_val (hX : IsNilpotent X) : (nilExp X).val = IsNilpotent.exp X := by
  rw [nilExp, dif_pos hX, IsUnit.unit_spec]
theorem nilExp_val_sum (hX : IsNilpotent X) :
    (nilExp X).val =
      ∑ i ∈ Finset.range (Fintype.card n), (i.factorial : ℚ)⁻¹ • X ^ i :=
  (nilExp_val hX).trans (IsNilpotent.exp_eq_sum (isNilpotent_iff_pow_card.mp hX))
theorem isUnip_nilExp (X : Matrix n n K) : IsUnip (nilExp X) := by
  by_cases h : IsNilpotent X
  · rw [IsUnip, nilExp_val h]
    exact h.isNilpotent_exp_sub_one
  · rw [nilExp, dif_neg h]
    exact isUnip_one
theorem nilLog_eq (hg : IsUnip g) :
    nilLog g = NilSeries.logOnePlus (g.val - 1) :=
  (NilSeries.logOnePlus_eq_sum (isNilpotent_iff_pow_card.mp hg)).symm
theorem isNilpotent_nilLog (hg : IsUnip g) : IsNilpotent (nilLog g) := by
  rw [nilLog_eq hg]
  exact NilSeries.isNilpotent_log hg
theorem nilLog_nilExp (hX : IsNilpotent X) : nilLog (nilExp X) = X := by
  rw [nilLog_eq (isUnip_nilExp X), nilExp_val hX]
  exact NilSeries.logOnePlus_exp_sub_one hX
theorem nilExp_nilLog (hg : IsUnip g) : nilExp (nilLog g) = g := by
  apply Units.ext
  rw [nilExp_val (isNilpotent_nilLog hg), nilLog_eq hg,
    NilSeries.exp_logOnePlus hg, sub_add_cancel]
@[simp]
theorem nilExp_zero : nilExp (0 : Matrix n n K) = 1 := by
  apply Units.ext
  rw [nilExp_val IsNilpotent.zero, IsNilpotent.exp_zero]
  rfl
@[simp]
theorem nilLog_one : nilLog (1 : GL n K) = 0 := by
  rw [← nilExp_zero, nilLog_nilExp IsNilpotent.zero]
theorem nilExp_add (hX : IsNilpotent X) (hY : IsNilpotent Y) (h : Commute X Y) :
    nilExp (X + Y) = nilExp X * nilExp Y := by
  apply Units.ext
  rw [nilExp_val (h.isNilpotent_add hX hY), Units.val_mul, nilExp_val hX, nilExp_val hY]
  exact IsNilpotent.exp_add_of_commute h hX hY
theorem nilExp_neg (X : Matrix n n K) :
    nilExp (-X) = (nilExp X)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one]
  by_cases h : IsNilpotent X
  · rw [← nilExp_add h.neg h (.neg_left (.refl _)), neg_add_cancel, nilExp_zero]
  · simp [nilExp, h]
theorem nilExp_add_smul (hX : IsNilpotent X) (s t : K) :
    nilExp ((s+t) • X) = nilExp (s • X) * nilExp (t • X) := by
  rw [add_smul]
  exact nilExp_add (hX.smul _) (hX.smul _) (((Commute.refl _).smul_left _).smul_right _)
theorem nilExp_natCast_smul (hX : IsNilpotent X) (m : ℕ) :
    nilExp ((m : K) • X) = nilExp X ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ, nilExp_add_smul hX, ih, one_smul, pow_succ]
theorem commute_nilLog (h : Commute X g.val) : Commute X (nilLog g) :=
  Commute.sum_right _ _ _ fun _ _ =>
    ((h.sub_right (.one_right _)).pow_right _).smul_right _
theorem commute_nilExp (h : Commute X Y) : Commute X (nilExp Y).val := by
  by_cases hY : IsNilpotent Y
  · rw [nilExp_val_sum hY]
    exact Commute.sum_right _ _ _ fun _ _ => (h.pow_right _).smul_right _
  · rw [nilExp, dif_neg hY]
    exact Commute.one_right _
theorem nilLog_mul (hg : IsUnip g) (hh : IsUnip h) (hc : Commute g h) :
    nilLog (g * h) = nilLog g + nilLog h := by
  have he := commute_nilLog (commute_nilLog hc.symm.units_val).symm
  have h₁ := isNilpotent_nilLog hg
  have h₂ := isNilpotent_nilLog hh
  have heq := nilExp_add h₁ h₂ he
  rw [nilExp_nilLog hg, nilExp_nilLog hh] at heq
  rw [← heq]
  exact nilLog_nilExp (he.isNilpotent_add h₁ h₂)
theorem nilLog_inv (hg : IsUnip g) : nilLog g⁻¹ = -nilLog g := by
  have he := nilExp_neg (nilLog g)
  rw [nilExp_nilLog hg] at he
  rw [← he, nilLog_nilExp (isNilpotent_nilLog hg).neg]
section Map
variable (f : Matrix n n K →+* Matrix n n L)
theorem map_nilLog (g : GL n K) :
    f (nilLog g) = nilLog (Units.map f.toMonoidHom g) := by
  simp [nilLog, map_rat_smul]
theorem map_nilExp (hf : Function.Injective f) (X : Matrix n n K) :
    Units.map f.toMonoidHom (nilExp X) = nilExp (f X) := by
  by_cases h : IsNilpotent X
  · apply Units.ext
    change f (nilExp X).val = _
    rw [nilExp_val h, nilExp_val (h.map f)]
    exact h.map_exp f
  · have h' : ¬ IsNilpotent (f X) := by
      rintro ⟨k, hk⟩
      exact h ⟨k, hf (by rw [map_pow, hk, map_zero])⟩
    simp [nilExp, h, h']
end Map
theorem nilLog_map (σ : K →+* L) (g : GL n K) :
    nilLog (GeneralLinearGroup.map σ g) = (nilLog g).map σ :=
  (map_nilLog σ.mapMatrix g).symm
theorem nilExp_map (σ : K →+* L) (X : Matrix n n K) :
    nilExp (X.map σ) = GeneralLinearGroup.map σ (nilExp X) :=
  (map_nilExp σ.mapMatrix (Matrix.map_injective σ.injective) X).symm
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.TWordsExp ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Series
variable {α β R S : Type*} {b c : Bound} {m n : ℕ}
variable [CommRing R] [CommRing S]
public def antipode : Series R α b →ₗ[R] Series R α b where
  toFun f := of (fun l => (-1)^l.length * f l.reverse)
  map_add' _ _ := by apply Series.ext; intro _ hl; simp [hl, mul_add]
  map_smul' _ _ := by apply Series.ext; intro _ hl; simp [hl, mul_left_comm]
@[simp] theorem antipode_apply (f : Series R α b) (l : List α) :
    antipode f l = (-1)^l.length * f l.reverse := by
  by_cases hl : b.Allows l.length
  · exact of_apply (fun l => (-1)^l.length * f l.reverse) hl
  · rw [apply_long _ hl, apply_long _ (by simpa), mul_zero]
@[simp] theorem aug_antipode (f : Series R α b) :
    aug (antipode f) = aug f := by simp [aug_apply]
@[simp] theorem antipode_one : antipode (1 : Series R α b) = 1 := by
  apply Series.ext; intro l _; cases l <;> simp
@[simp] theorem antipode_const (r : R) :
    antipode (const r : Series R α b) = const r := by
  apply Series.ext; intro l _; cases l <;> simp [const_apply]
@[simp] theorem antipode_antipode (f : Series R α b) :
    antipode (antipode f) = f := by
  apply Series.ext; intro _ _; simp [← mul_assoc, ← mul_pow]
@[simp] theorem antipode_W (l : List α) :
    antipode (W l : Series R α b) = ((-1 : R)^l.length) • W l.reverse := by
  classical
  apply Series.ext; intro q hq
  by_cases h : l = q.reverse
  · subst l; simp [hq]
  · have : l.reverse ≠ q := by rintro rfl; simp at h
    simp [h, this]
@[simp] theorem antipode_X (a : α) :
    antipode (X a : Series R α b) = - X a := by simp [X]
omit [CommRing R] in
theorem sum_splits_reverse [AddCommMonoid R] (l : List α)
    (f : List α × List α → R) :
    ∑ p ∈ splits l.reverse, f p = ∑ p ∈ splits l, f (p.2.reverse, p.1.reverse) := by
  symm
  let g : List α × List α → List α × List α := fun p => (p.2.reverse, p.1.reverse)
  refine Finset.sum_nbij' g g ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp; simp [g, ← List.reverse_append, mem_splits.mp hp]
  · intro p hp; simp [g, ← List.reverse_append, mem_splits.mp hp]
  · simp [g]
  · simp [g]
@[simp] theorem antipode_mul (f g : Series R α b) :
    antipode (f*g) = antipode g * antipode f := by
  apply Series.ext; intro l hl
  have hr : b.Allows l.reverse.length := by simpa
  rw [antipode_apply, mul_apply _ _ hr, mul_apply _ _ hl, sum_splits_reverse, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [antipode_apply, antipode_apply, ← split_lengths hp, pow_add]
  dsimp
  ac_rfl
@[simp] theorem antipode_pow (f : Series R α b) (n : ℕ) :
    antipode (f^n) = antipode f ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, antipode_mul, ih, pow_succ']
@[simp] theorem trunc_antipode (h : c ≤ b) (f : Series R α b) :
    trunc h (antipode f) = antipode (trunc h f) := by
  apply Series.ext; intro _ hl; simp [hl]
@[simp] theorem map_antipode (φ : R →+* S) (f : Series R α b) :
    map φ (antipode f) = antipode (map φ f) := by apply Series.ext; intro _ _; simp
public def pos : Series R α b →ₗ[R] Series R α b :=
  LinearMap.id - (Algebra.linearMap R (Series R α b)).comp aug.toLinearMap
theorem pos_eq (f : Series R α b) : pos f = f - const (aug f) := rfl
@[simp] theorem aug_pos (f : Series R α b) : aug (pos f) = 0 := by
  simp [aug_apply, pos_eq]
@[simp] theorem pos_of_aug_zero {f : Series R α b} (hf : aug f = 0) : pos f = f := by
  simp [pos_eq, hf]
theorem pos_of_aug_one {f : Series R α b} (hf : aug f = 1) : pos f = f - 1 := by
  simp [pos_eq, hf]
@[simp] theorem pos_one : pos (1 : Series R α b) = 0 := by simp [pos_eq]
@[simp] theorem trunc_pos (h : c ≤ b) (f : Series R α b) :
    trunc h (pos f) = pos (trunc h f) := by simp [pos_eq]
@[simp] theorem map_pos (φ : R →+* S) (f : Series R α b) :
    map φ (pos f) = pos (map φ f) := by simp [pos_eq]
@[simp] theorem subst_pos [Finite α] (x : α → Series R β b) (hx : ∀ i, aug (x i) = 0)
    (f : Series R α b) :
    subst x hx (pos f) = pos (subst x hx f) := by simp [pos_eq]
@[simp] theorem antipode_pos (f : Series R α b) :
    antipode (pos f) = pos (antipode f) := by simp [pos_eq]
public def univariate (a : ℕ → R) (f : Series R α b) : Series R α b :=
  of (fun l => (∑ i ∈ Finset.range (l.length+1), a i • (pos f)^i : Series R α b) l)
theorem univariate_apply (a : ℕ → R) (f : Series R α b) (l : List α) :
    univariate a f l =
      (∑ i ∈ Finset.range (l.length+1), a i • (pos f)^i : Series R α b) l := by
  by_cases hl : b.Allows l.length
  · rw [univariate, of_apply _ hl]
  · rw [apply_long _ hl, apply_long _ hl]
theorem univariate_fin (a : ℕ → R) (f : TWords R α n) :
    univariate a f = ∑ i ∈ Finset.range (n+1), a i • (pos f)^i := by
  apply Series.ext; intro l hl
  rw [univariate_apply, sum_apply, sum_apply]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hl)) fun i _ hi => ?_
  exact (orderGE_pow (aug_pos f) i).smul (a i) l (by simpa [Nat.lt_succ_iff] using hi)
@[simp] theorem aug_univariate (a : ℕ → R) (f : Series R α b) :
    aug (univariate a f) = a 0 := by simp [aug_apply, univariate_apply]
@[simp] theorem trunc_univariate (h : c ≤ b) (a : ℕ → R) (f : Series R α b) :
    trunc h (univariate a f) = univariate a (trunc h f) := by
  apply Series.ext; intro l hl
  rw [trunc_apply _ _ hl, univariate_apply, univariate_apply, ← trunc_apply h _ hl]
  simp only [map_sum, map_smul, map_pow, trunc_pos]
theorem map_univariate (φ : R →+* S) (a : ℕ → R) (f : Series R α b) :
    map φ (univariate a f) = univariate (fun i => φ (a i)) (map φ f) := by
  apply trunc_ext
  intro n h
  simp [univariate_fin, map_smul_coeff]
@[simp] theorem antipode_univariate (a : ℕ → R) (f : Series R α b) :
    antipode (univariate a f) = univariate a (antipode f) := by
  apply trunc_ext
  intro n h
  simp [univariate_fin]
@[simp] theorem subst_univariate [Finite α] (x : α → Series R β b)
    (hx : ∀ i, aug (x i) = 0) (a : ℕ → R) (f : Series R α b) :
    subst x hx (univariate a f) = univariate a (subst x hx f) := by
  apply trunc_ext
  intro n h
  simp [trunc_subst, univariate_fin]
theorem commute_univariate {f g : Series R α b} (h : Commute f g) (a : ℕ → R) :
    Commute f (univariate a g) := by
  change f * univariate a g = univariate a g * f
  refine trunc_ext fun n hn => ?_
  rewrite [map_mul, map_mul, trunc_univariate, univariate_fin]
  have hp : Commute (trunc hn f) (pos (trunc hn g)) :=
    (h.map (trunc hn)).sub_right (Algebra.commutes (aug (trunc hn g)) _).symm
  change Commute (trunc hn f) (∑ i ∈ Finset.range (n+1), a i • (pos (trunc hn g))^i)
  exact Commute.sum_right _ _ _ (fun i _ => (hp.pow_right i).smul_right (a i))
variable [Algebra ℚ R] [Algebra ℚ S]
public def exp (f : Series R α b) : Series R α b :=
  univariate (fun i => algebraMap ℚ R (i.factorial : ℚ)⁻¹) f
public def log (f : Series R α b) : Series R α b :=
  univariate (fun i => algebraMap ℚ R ((-1 : ℚ)^(i+1) / i)) f
@[simp] theorem aug_exp (f : Series R α b) : aug (exp f) = 1 := by simp [exp]
@[simp] theorem aug_log (f : Series R α b) : aug (log f) = 0 := by simp [log]
@[simp] theorem trunc_exp (h : c ≤ b) (f : Series R α b) :
    trunc h (exp f) = exp (trunc h f) := trunc_univariate ..
@[simp] theorem subst_exp [Finite α] (x : α → Series R β b) (hx : ∀ i, aug (x i) = 0)
    (f : Series R α b) : subst x hx (exp f) = exp (subst x hx f) := subst_univariate ..
@[simp] theorem antipode_exp (f : Series R α b) :
    antipode (exp f) = exp (antipode f) := antipode_univariate ..
theorem commute_exp {f g : Series R α b} (h : Commute f g) :
    Commute f (exp g) := commute_univariate h _
@[simp] theorem map_exp (φ : R →+* S) (f : Series R α b) :
    map φ (exp f) = exp (map φ f) := by
  simp [exp, map_univariate, RingHom.map_rat_algebraMap]
@[simp] theorem trunc_log (h : c ≤ b) (f : Series R α b) :
    trunc h (log f) = log (trunc h f) := trunc_univariate ..
@[simp] theorem subst_log [Finite α] (x : α → Series R β b) (hx : ∀ i, aug (x i) = 0)
    (f : Series R α b) : subst x hx (log f) = log (subst x hx f) := subst_univariate ..
@[simp] theorem antipode_log (f : Series R α b) :
    antipode (log f) = log (antipode f) := antipode_univariate ..
theorem commute_log {f g : Series R α b} (h : Commute f g) :
    Commute f (log g) := commute_univariate h _
@[simp] theorem map_log (φ : R →+* S) (f : Series R α b) :
    map φ (log f) = log (map φ f) := by
  simp [log, map_univariate, RingHom.map_rat_algebraMap]
theorem exp_fin (f : TWords R α n) :
    exp f = ∑ i ∈ Finset.range (n+1), (i.factorial : ℚ)⁻¹ • (pos f)^i := by
  simp [exp, univariate_fin]
theorem log_fin (f : TWords R α n) :
    log f = ∑ i ∈ Finset.range (n+1), ((-1 : ℚ)^(i+1)/i) • (pos f)^i := by
  simp [log, univariate_fin]
omit [Algebra ℚ R] in
theorem nilpotent_pos (f : TWords R α n) : IsNilpotent (pos f) :=
  ⟨_, pow_eq_zero (aug_pos f)⟩
theorem exp_eq_nilpotent_exp_pos (f : TWords R α n) :
    exp f = IsNilpotent.exp (pos f) := by
  rw [exp_fin, IsNilpotent.exp_eq_sum (pow_eq_zero (aug_pos f))]
theorem exp_eq_nilpotent_exp {f : TWords R α n} (hf : aug f = 0) :
    exp f = IsNilpotent.exp f := by rw [exp_eq_nilpotent_exp_pos, pos_of_aug_zero hf]
open Groups.NilSeries
private theorem log_eq_nil_pos (f : TWords R α n) :
    log f = logOnePlus (pos f) := by
  rw [log_fin, logOnePlus_eq_sum (pow_eq_zero (aug_pos f))]
theorem log_exp_eq (f : Series R α b) : log (exp f) = pos f := by
  refine trunc_ext fun n h => ?_
  rw [trunc_log, trunc_exp, trunc_pos, log_eq_nil_pos, pos_of_aug_one (aug_exp _),
      exp_eq_nilpotent_exp_pos, logOnePlus_exp_sub_one (nilpotent_pos _)]
theorem exp_log_eq (f : Series R α b) : exp (log f) = pos f + 1 := by
  refine trunc_ext fun n h => ?_
  rw [trunc_exp, trunc_log, map_add, trunc_pos, map_one, exp_eq_nilpotent_exp (aug_log _),
      log_eq_nil_pos, exp_logOnePlus (nilpotent_pos _)]
@[simp] theorem log_exp {f : Series R α b} (hf : aug f = 0) :
    log (exp f) = f := (log_exp_eq _).trans (pos_of_aug_zero hf)
@[simp] theorem exp_log {f : Series R α b} (hf : aug f = 1) :
    exp (log f) = f := by rw [exp_log_eq, pos_of_aug_one hf, sub_add_cancel]
@[simp] theorem exp_zero : exp (0 : Series R α b) = 1 := by
  refine trunc_ext fun _ _ => ?_
  rw [trunc_exp, map_zero, map_one, exp_eq_nilpotent_exp (map_zero _), IsNilpotent.exp_zero]
@[simp] theorem log_one : log (1 : Series R α b) = 0 := by
  rw [← exp_zero, log_exp (map_zero _)]
omit [Algebra ℚ R] in
theorem commute_pos {f g : Series R α b} (h : Commute f g) :
    Commute f (pos g) := h.sub_right (Algebra.commutes (aug g) _).symm
theorem exp_add {f g : Series R α b} (h : Commute f g) :
    exp (f+g) = exp f * exp g := by
  refine trunc_ext fun n hn => ?_
  rewrite [map_mul, trunc_exp, trunc_exp, trunc_exp, map_add,
      exp_eq_nilpotent_exp_pos, exp_eq_nilpotent_exp_pos,
      exp_eq_nilpotent_exp_pos, map_add]
  exact IsNilpotent.exp_add_of_commute
    (commute_pos (commute_pos (h.symm.map (trunc hn))).symm)
    (nilpotent_pos _) (nilpotent_pos _)
@[simp] theorem inverse_exp (f : Series R α b) :
    Ring.inverse (exp f) = exp (-f) := by
  refine left_inv_eq_right_inv
    (Ring.inverse_mul_cancel _ (isUnit_of_aug_one (aug_exp f))) ?_
  rw [← exp_add (Commute.refl f).neg_right, add_neg_cancel, exp_zero]
theorem log_mul {f g : Series R α b} (hf : aug f = 1) (hg : aug g = 1)
    (h : Commute f g) :
    log (f*g) = log f + log g := by
  have hc := commute_log (commute_log h.symm).symm
  have he := exp_add hc
  rw [exp_log hf, exp_log hg] at he
  rw [← he, log_exp (by simp)]
@[simp] theorem log_inverse {f : Series R α b} (hf : aug f = 1) :
    log (Ring.inverse f) = -log f := by
  conv_lhs => rw [← exp_log hf, inverse_exp, log_exp (by simp)]
theorem exp_nsmul (n : ℕ) (f : Series R α b) :
    exp (n • f) = exp f ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, exp_add ((Commute.refl f).smul_left _), ih, pow_succ]
theorem log_pow {f : Series R α b} (hf : aug f = 1) (n : ℕ) :
    log (f^n) = n • log f := by
  conv_lhs => rw [← exp_log hf, ← exp_nsmul, log_exp (by simp)]
@[simp] theorem exp_apply_singleton (f : Series R α b) (i : α) :
    exp f [i] = f [i] := by
  rw [exp, univariate_apply]
  simp [Finset.sum_range_succ, pos_eq]
@[simp] theorem log_apply_singleton (f : Series R α b) (i : α) :
    log f [i] = f [i] := by
  rw [log, univariate_apply]
  simp [Finset.sum_range_succ, pos_eq]
omit [Algebra ℚ R] in
theorem X_pow (i : α) (n : ℕ) :
    (X i : Series R α b)^n = W (List.replicate n i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', ih, List.replicate_succ, W_cons]
omit [Algebra ℚ R] in
theorem univariate_smul_X_apply [DecidableEq α]
    (a : ℕ → R) (r : R) (i : α) (l : List α) :
    univariate a (r • X i : Series R α b) l =
      if List.replicate l.length i = l ∧ b.Allows l.length then
        a l.length * r^l.length
      else 0 := by
  rw [univariate_apply, pos_of_aug_zero (by simp), sum_apply,
      Finset.sum_eq_single_of_mem l.length (by simp)]
  · simp [smul_pow, X_pow]
  · intro j _ hj
    have : List.replicate j i ≠ l := by rintro rfl; simp at hj
    simp [smul_pow, X_pow, this]
omit [Algebra ℚ R] in
theorem univariate_intertwine {f g u : Series R α b}
    (h : u * f = g * u) (ha : aug f = aug g) (a : ℕ → R) :
    u * univariate a f = univariate a g * u := by
  have hp : SemiconjBy u (pos f) (pos g) := by
    rw [pos_eq, pos_eq, ha]
    exact SemiconjBy.sub_right h (Algebra.commutes (aug g) u).symm
  refine trunc_ext fun n hn => ?_
  rewrite [map_mul, map_mul, trunc_univariate, trunc_univariate,
      univariate_fin, univariate_fin, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← trunc_pos, ← trunc_pos,
      ((hp.map (trunc hn)).pow_right i).eq]
theorem exp_intertwine {f g u : Series R α b}
    (h : u * f = g * u) (ha : aug f = aug g) :
    u * exp f = exp g * u := univariate_intertwine h ha _
theorem log_intertwine {f g u : Series R α b}
    (h : u * f = g * u) (ha : aug f = aug g) :
    u * log f = log g * u := univariate_intertwine h ha _
end OAI.NumberTheory.Transcendence.Curves.Series
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman
open OAI.NumberTheory.Transcendence.Curves Series
public def period : ℂ := 2 * Real.pi * Complex.I
public def tuple (A : Words ℂ Bool) (z : ℂ) : Option (List Bool) → ℂ
  | none => z
  | some w => A w
public structure Actor (A : Words ℂ Bool) (Γ : Type*) [Group Γ] [TopologicalSpace Γ] where
  kz : IsKZ A
  compact : CompactSpace Γ
  ι : (ℤ_[2]) →+* ℂ
  injective : Function.Injective ι
  χ : Γ →* (ℤ_[2])
  c : Γ
  g : Γ
  χ_c : χ c = -1
  χ_g : χ g = 5
  continuous_χ : Continuous χ
  h : Γ → Words (ℤ_[2]) Bool
  φ : Γ → Words (ℤ_[2]) Bool →ₐ[(ℤ_[2])] Words (ℤ_[2]) Bool
  continuous_h (w : List Bool) : Continuous fun s => h s w
  aug_h (s : Γ) : aug (h s) = 1
  h_one : h 1 = 1
  h_mul (s t : Γ) : h (s * t) = h s * φ s (h t)
  h_c : h c = 1
  aug_φ (s : Γ) (a) : aug (φ s a) = aug a
  φ_ker {s : Γ} (hs : χ s = 1) :
    φ s (1 + X false) = 1 + X false ∧
    h s * φ s (1 + X true) = (1 + X true) * h s
  φ_g :
    φ g (1 + X false) = (1 + X false) ^ 5 ∧
    h g * φ g (1 + X true) = (1 + X true) ^ 5 * h g
  φ_c (b : Bool) : (1 + X b) * φ c (1 + X b) = 1
  ψ : Words ℂ Bool →ₐ[ℂ] Words ℂ Bool
  aug_ψ (a) : aug (ψ a) = aug a
  ψ_X : ψ (1 + X false) = exp (period • X false)
  ψ_Y : A * ψ (1 + X true) = exp (period • X true) * A
  transfer (s : Γ) (p : MvPolynomial (Option (List Bool)) ℚ) :
    MvPolynomial.aeval (tuple A period) p = 0 →
    MvPolynomial.aeval (tuple (A * ψ (Series.map ι (h s))) (ι (χ s) * period)) p = 0
public def ActorAssembly : Prop :=
  ∃ (A : Words ℂ Bool) (Γ : Type) (_ : Group Γ) (_ : TopologicalSpace Γ),
    Nonempty (Actor A Γ)
end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Drive.AGL ===
section
section
noncomputable section
open Matrix
namespace OAI.NumberTheory.Transcendence
public structure AGL (ι R : Type*) [DecidableEq ι] [Fintype ι] [CommRing R] where
  lin : GL ι R
  offset : ι → R
namespace AGL
theorem ext {ι R : Type*} [DecidableEq ι] [Fintype ι] [CommRing R] {g h : AGL ι R} (h1 : g.lin = h.lin) (h2 : g.offset = h.offset) : g = h := by cases g; cases h; cases h1; cases h2; rfl
variable {ι R S T : Type*} [DecidableEq ι] [Fintype ι] [CommRing R] [CommRing S] [CommRing T]
public def act (g : AGL ι R) (x : ι → R) : ι → R :=
  g.lin.val *ᵥ x + g.offset
public instance : Mul (AGL ι R) := ⟨fun g h => ⟨g.lin * h.lin, g.act h.offset⟩⟩
public instance : One (AGL ι R) := ⟨⟨1, 0⟩⟩
public instance : Inv (AGL ι R) := ⟨fun g => ⟨g.lin⁻¹, -(g.lin⁻¹.val *ᵥ g.offset)⟩⟩
section
variable (g h : AGL ι R)
@[simp] lemma lin_mul : (g * h).lin = g.lin * h.lin := rfl
@[simp] lemma lin_one : (1 : AGL ι R).lin = 1 := rfl
@[simp] lemma lin_inv : g⁻¹.lin = g.lin⁻¹ := rfl
@[simp] lemma offset_mul : (g * h).offset = g.act h.offset := rfl
@[simp] lemma offset_one : (1 : AGL ι R).offset = 0 := rfl
lemma offset_inv : g⁻¹.offset = -(g.lin⁻¹.val *ᵥ g.offset) := rfl
@[simp] lemma act_zero : g.act 0 = g.offset := by simp [act]
@[simp] lemma act_one (x : ι → R) : (1 : AGL ι R).act x = x := by simp [act]
lemma act_mul (x : ι → R) : (g * h).act x = g.act (h.act x) := by
  simp [act, mulVec_add, add_assoc]
end
public instance : Group (AGL ι R) where
  one_mul g := AGL.ext (by simp) (by simp)
  mul_one g := AGL.ext (by simp) (by simp)
  mul_assoc g h i := AGL.ext (by simp [mul_assoc]) (by simp [act_mul])
  inv_mul_cancel g := AGL.ext (by simp) (by simp [act, offset_inv])
lemma ext_act {g h : AGL ι R} (H : ∀ x, g.act x = h.act x) : g = h := by
  have hb : g.offset = h.offset := by simpa using H 0
  exact AGL.ext (Units.ext <| mulVec_injective <| funext fun x => by
    simpa [act, hb] using H x) hb
public def linear : GL ι R →* AGL ι R where
  toFun A := ⟨A, 0⟩
  map_one' := rfl
  map_mul' A B := AGL.ext rfl (by simp)
@[simp] lemma lin_linear (A : GL ι R) : (linear A).lin = A := rfl
@[simp] lemma offset_linear (A : GL ι R) : (linear A).offset = 0 := rfl
@[simp] lemma act_linear (A : GL ι R) (x) : (linear A).act x = A.val *ᵥ x := by simp [act]
public def shift (x : ι → R) : AGL ι R := ⟨1, x⟩
section
variable (x y : ι → R)
@[simp] lemma lin_shift : (shift x).lin = 1 := rfl
@[simp] lemma offset_shift : (shift x).offset = x := rfl
@[simp] lemma act_shift : (shift x).act y = y + x := by simp [act]
@[simp] lemma shift_zero : shift (0 : ι → R) = 1 := rfl
lemma shift_add : shift (x + y) = shift x * shift y :=
  AGL.ext (by simp) (by simp [add_comm])
lemma shift_neg : shift (-x) = (shift x)⁻¹ :=
  inv_eq_of_mul_eq_one_left (by simp [← shift_add]) |>.symm
lemma conj_shift (g : AGL ι R) (x : ι → R) :
    g * shift x * g⁻¹ = shift (g.lin.val *ᵥ x) := by
  rw [mul_inv_eq_iff_eq_mul]
  exact AGL.ext (by simp) (by simp [act, add_comm])
lemma decompose (g : AGL ι R) :
    shift g.offset * linear g.lin = g :=
  AGL.ext (by simp) (by simp)
end
public def map (f : R →+* S) : AGL ι R →* AGL ι S where
  toFun g := ⟨GeneralLinearGroup.map f g.lin, f ∘ g.offset⟩
  map_one' := AGL.ext (by simp) (by ext; simp)
  map_mul' g h := AGL.ext (by simp) (by
    funext i
    simp [act, RingHom.map_mulVec])
section
variable (f : R →+* S) (g : AGL ι R)
@[simp] lemma lin_map : (map f g).lin = GeneralLinearGroup.map f g.lin := rfl
@[simp] lemma offset_map : (map f g).offset = f ∘ g.offset := rfl
@[simp] lemma map_linear (A : GL ι R) :
    map f (linear A) = linear (GeneralLinearGroup.map f A) :=
  AGL.ext rfl (by ext; simp)
@[simp] lemma map_shift (x : ι → R) : map f (shift x) = shift (f ∘ x) :=
  AGL.ext (by simp) rfl
lemma map_act (x : ι → R) : f ∘ g.act x = (map f g).act (f ∘ x) := by
  exact congrArg offset (_root_.map_mul (map f) g (shift x))
@[simp] lemma map_id : map (RingHom.id R) g = g := rfl
lemma map_map (f : S →+* T) (h : R →+* S) (g : AGL ι R) :
    map f (map h g) = map (f.comp h) g := rfl
end
public inductive Coord (ι : Type*)
  | lin (i j : ι)
  | linInv (i j : ι)
  | offset (i : ι)
  | offsetInv (i : ι)
  deriving DecidableEq, Fintype
@[simp]
public def coord (g : AGL ι R) : Coord ι → R
  | .lin i j => g.lin.val i j
  | .linInv i j => g.lin⁻¹.val i j
  | .offset i => g.offset i
  | .offsetInv i => g⁻¹.offset i
lemma coord_injective : Function.Injective (coord (ι := ι) (R := R)) := by
  intro g h e
  exact AGL.ext (Units.ext <| Matrix.ext fun i j => congrFun e (.lin i j))
    (funext fun i => congrFun e (.offset i))
lemma coord_map (f : R →+* S) (g : AGL ι R) :
    (map f g).coord = f ∘ g.coord := by
  funext v
  cases v with
  | offsetInv => rw [coord, ← map_inv]; rfl
  | _ => rfl
public instance [Finite R] : Finite (AGL ι R) :=
  .of_injective coord coord_injective
public instance [Finite R] : Fintype (AGL ι R) := Fintype.ofFinite _
lemma card_le [Fintype R] :
    Fintype.card (AGL ι R) ≤ Fintype.card R ^ Fintype.card (Coord ι) := by
  simpa using Fintype.card_le_of_injective (coord (ι := ι) (R := R)) coord_injective
end AGL
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.AlgHeight.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
variable {K ι : Type*} [Field K] [CharZero K]
public def jointDegree (x : ι → K) : ℕ :=
  Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range x))
open Classical in
public def projectiveHeight (x : ι → K) : ℝ :=
  let F := IntermediateField.adjoin ℚ (Set.range x)
  if h : (Set.range x).Finite ∧ NumberField F then
    letI : NumberField F := h.2
    let y : ι → F := fun i ↦ ⟨x i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
    Height.logHeight y / jointDegree x
  else 0
public def affineHeight (x : ι → K) : ℝ :=
  projectiveHeight (fun i ↦ Option.elim i 1 x)
public def height (x : K) : ℝ := affineHeight (fun _ : Unit ↦ x)
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Galois ===
section
noncomputable section
open IntermediateField Filter
open scoped Topology
namespace OAI.NumberTheory.Transcendence
section Krull
variable {F E : Type*} [Field F] [Field E] [Algebra F E]
theorem eventually_krull_apply_eq {x : E} (hx : IsAlgebraic F x)
    (g : Gal(E/F)) : ∀ᶠ h : Gal(E/F) in 𝓝 g, h x = g x := by
  let L := adjoin F {x}
  have : FiniteDimensional F L := adjoin.finiteDimensional hx.isIntegral
  have ht : Tendsto (fun h => g⁻¹ * h) (𝓝 g) (𝓝 1) := by
    simpa only [inv_mul_cancel] using
      (continuous_id'.const_mul g⁻¹).tendsto g
  filter_upwards [ht.eventually (L.fixingSubgroup_isOpen.mem_nhds (L.fixingSubgroup.one_mem))]
    with h hh
  have hfix : g.symm (h x) = x :=
    (L.mem_fixingSubgroup_iff _).mp hh x (mem_adjoin_simple_self F x)
  exact g.symm.injective (by rw [hfix, g.symm_apply_apply])
theorem tendsto_krull_iff {X : Type*} {l : Filter X}
    {f : X → Gal(E/F)} {g : Gal(E/F)} :
    Tendsto f l (𝓝 g) ↔
    ∀ x : E, IsAlgebraic F x → ∀ᶠ i in l, f i x = g x := by
  refine ⟨fun h _ hx => h.eventually (eventually_krull_apply_eq hx g), fun h => ?_⟩
  suffices ht : Tendsto (fun i => g⁻¹ * f i) l (𝓝 1) by
    simpa using ht.const_mul g
  intro s hs
  obtain ⟨L, hL, hs⟩ := (krullTopology_mem_nhds_one_iff F E s).mp hs
  let b := Module.finBasis F L
  have hb : ∀ᶠ i in l, ∀ j, f i (b j) = g (b j) := by
    refine eventually_all.mpr fun j => h _ ?_
    exact (Algebra.IsAlgebraic.isAlgebraic (b j)).algHom L.val
  change ∀ᶠ i in l, g⁻¹ * f i ∈ s
  filter_upwards [hb] with i hi
  apply hs
  refine (L.mem_fixingSubgroup_iff _).mpr fun x hx => ?_
  have hfg : ((f i).toAlgHom.comp L.val).toLinearMap = (g.toAlgHom.comp L.val).toLinearMap :=
    b.ext hi
  have hx' : f i x = g x := DFunLike.congr_fun hfg ⟨x, hx⟩
  change g.symm (f i x) = x
  rw [hx', g.symm_apply_apply]
theorem continuous_krull_iff {X : Type*} [TopologicalSpace X]
    {f : X → Gal(E/F)} :
    Continuous f ↔
    ∀ x : E, IsAlgebraic F x → ∀ i, ∀ᶠ j in 𝓝 i, f j x = f i x := by
  rw [continuous_iff_continuousAt]
  simp only [ContinuousAt, tendsto_krull_iff]
  exact ⟨fun h x hx i => h i x hx, fun h i x hx => h x hx i⟩
end Krull
public abbrev GQ := Gal(qbar/ℚ)
public def galRes : Gal(ℂ/ℚ) →* GQ :=
  AlgEquiv.restrictNormalHom qbar
@[simp]
theorem coe_galRes (g : Gal(ℂ/ℚ)) (x : qbar) : (galRes g x : ℂ) = g x :=
  AlgEquiv.restrictNormalHom_apply _ _ _
theorem continuous_galRes : Continuous galRes := by
  refine continuous_krull_iff.mpr fun x hx g => ?_
  filter_upwards [eventually_krull_apply_eq (show IsAlgebraic ℚ (x : ℂ) from hx.algHom qbar.val) g]
    with h hh
  apply Subtype.ext
  rwa [coe_galRes, coe_galRes]
variable (K : IntermediateField ℚ ℂ)
public def qPart : IntermediateField ℚ qbar := K.comap qbar.val
@[simp]
theorem mem_qPart {x : qbar} : x ∈ qPart K ↔ (x : ℂ) ∈ K := Iff.rfl
public def GK : Subgroup GQ := (qPart K).fixingSubgroup
theorem mem_GK {g : GQ} : g ∈ GK K ↔ ∀ x : qbar, (x : ℂ) ∈ K → g x = x :=
  (qPart K).mem_fixingSubgroup_iff _
theorem GK_antitone : Antitone GK := by
  intro S T h g hg
  exact (mem_GK S).mpr fun x hx => (mem_GK T).mp hg x (h hx)
theorem isClosed_GK : IsClosed (GK K : Set GQ) :=
  InfiniteGalois.fixingSubgroup_isClosed (qPart K)
public instance compactSpace_GK : CompactSpace (GK K) :=
  isCompact_iff_compactSpace.mp (isClosed_GK K).isCompact
@[simp]
theorem fixedField_GK : fixedField (GK K) = qPart K :=
  InfiniteGalois.fixedField_fixingSubgroup _
theorem forall_GK_apply_eq_iff {x : qbar} :
    (∀ g ∈ GK K, g x = x) ↔ (x : ℂ) ∈ K := by
  rw [← mem_qPart, ← fixedField_GK]
  exact (mem_fixedField_iff ..).symm
@[simp]
theorem qPart_map (L : IntermediateField ℚ qbar) : qPart (L.map qbar.val) = L :=
  IntermediateField.comap_map ..
@[simp]
theorem GK_map (L : IntermediateField ℚ qbar) : GK (L.map qbar.val) = L.fixingSubgroup := by
  rw [GK, qPart_map]
@[simp]
theorem qPart_bot : qPart ⊥ = ⊥ := by
  ext x
  change (x : ℂ) ∈ (⊥ : IntermediateField ℚ ℂ) ↔ x ∈ (⊥ : IntermediateField ℚ qbar)
  rw [IntermediateField.mem_bot, IntermediateField.mem_bot]
  exact ⟨fun ⟨q, hq⟩ => ⟨q, Subtype.ext hq⟩, fun ⟨q, hq⟩ => ⟨q, congrArg Subtype.val hq⟩⟩
@[simp]
theorem GK_bot : GK ⊥ = ⊤ := by simp [GK]
@[simp]
theorem qPart_qbar : qPart qbar = ⊤ := by
  exact top_unique (fun x _ => x.prop)
@[simp]
theorem GK_qbar : GK qbar = ⊥ := by simp [GK]
section Instances
variable {L M : Type*} [Field L] [CharZero L] [Field M] [CharZero M]
  (S T : IntermediateField ℚ L) [NumberField S] [NumberField T]
public instance numberField_bot : NumberField (⊥ : IntermediateField ℚ L) :=
  NumberField.of_module_finite ℚ _
public instance numberField_sup : NumberField ↥(S ⊔ T) :=
  NumberField.of_module_finite ℚ _
public instance numberField_map (i : L →ₐ[ℚ] M) : NumberField (S.map i) :=
  NumberField.of_ringEquiv _ _ (S.equivMap i).toRingEquiv
end Instances
section Finite
variable [NumberField K]
theorem nf_le_qbar : K ≤ qbar := le_algebraicClosure ℚ ℂ K
public def inclQbar : K →ₐ[ℚ] qbar := inclusion (nf_le_qbar K)
@[simp]
theorem coe_inclQbar (x : K) : (inclQbar K x : ℂ) = x := rfl
theorem inclQbar_injective : Function.Injective (inclQbar K) := (inclQbar K).injective
public def equivQPart : K ≃ₐ[ℚ] qPart K where
  __ := (inclQbar K).codRestrict (qPart K).toSubalgebra (fun x => x.prop)
  invFun x := ⟨x.1.1, x.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
@[simp]
theorem coe_equivQPart (x : K) : (equivQPart K x : qbar) = inclQbar K x := rfl
public instance numberField_qPart : NumberField (qPart K) :=
  NumberField.of_ringEquiv _ _ (equivQPart K).toRingEquiv
theorem isOpen_GK : IsOpen (GK K : Set GQ) := fixingSubgroup_isOpen _
theorem index_GK : (GK K).index = Module.finrank ℚ K :=
  ((equivQPart K).toLinearEquiv.finrank_eq.trans
    (IntermediateField.finrank_eq_fixingSubgroup_index qbar (qPart K))).symm
public instance finiteIndex_GK : (GK K).FiniteIndex where
  index_ne_zero := by rw [index_GK]; exact Module.finrank_pos.ne'
theorem normal_GK_iff : (GK K).Normal ↔ IsGalois ℚ K :=
  (InfiniteGalois.normal_iff_isGalois (qPart K)).trans (equivQPart K).transfer_galois.symm
public instance normal_GK [IsGalois ℚ K] : (GK K).Normal := (normal_GK_iff K).mpr inferInstance
theorem mem_GK_iff_incl {g : GQ} :
    g ∈ GK K ↔ ∀ x, g (inclQbar K x) = inclQbar K x := by
  rw [mem_GK]
  exact ⟨fun h x => h _ x.prop, fun h x hx => h ⟨x, hx⟩⟩
@[simp]
theorem apply_inclQbar (g : GK K) (x : K) : (g : GQ) (inclQbar K x) = inclQbar K x :=
  (mem_GK_iff_incl K).mp g.prop x
theorem galRes_mem_GK {g : Gal(ℂ/ℚ)} :
    galRes g ∈ GK K ↔ ∀ x ∈ K, g x = x := by
  simp_rw [mem_GK_iff_incl, Subtype.ext_iff, coe_galRes, coe_inclQbar]
  exact Subtype.forall
theorem comap_galRes_GK : (GK K).comap galRes = K.fixingSubgroup := by
  ext g
  rw [Subgroup.mem_comap, galRes_mem_GK, K.mem_fixingSubgroup_iff]
variable (L : IntermediateField ℚ ℂ) [NumberField L]
omit [NumberField K] in
theorem GK_le_iff : GK K ≤ GK L ↔ L ≤ K := by
  refine ⟨fun h x hx => ?_, fun h => GK_antitone h⟩
  exact (forall_GK_apply_eq_iff K (x := inclQbar L ⟨x, hx⟩)).mp fun _ hg =>
    (mem_GK_iff_incl L).mp (h hg) _
@[simp]
theorem map_qPart : (qPart K).map qbar.val = K := by
  ext x
  exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy,
    fun hx => ⟨inclQbar K ⟨x, hx⟩, hx, rfl⟩⟩
theorem qPart_sup : qPart (K ⊔ L) = qPart K ⊔ qPart L := by
  apply le_antisymm
  · intro x hx
    have hmap : ((qPart K ⊔ qPart L).map qbar.val) = K ⊔ L := by
      apply le_antisymm
      · refine IntermediateField.map_le_iff_le_comap.mpr ?_
        exact sup_le (IntermediateField.map_le_iff_le_comap.mp ((map_qPart K).le.trans le_sup_left))
          (IntermediateField.map_le_iff_le_comap.mp ((map_qPart L).le.trans le_sup_right))
      · refine sup_le ?_ ?_
        · intro z hz
          have hz' : z ∈ (qPart K).map qbar.val := (map_qPart K).symm ▸ hz
          obtain ⟨y, hy, rfl⟩ := hz'
          exact ⟨y, le_sup_left (a := qPart K) (b := qPart L) hy, rfl⟩
        · intro z hz
          have hz' : z ∈ (qPart L).map qbar.val := (map_qPart L).symm ▸ hz
          obtain ⟨y, hy, rfl⟩ := hz'
          exact ⟨y, le_sup_right (a := qPart K) (b := qPart L) hy, rfl⟩
    have hx' : (x : ℂ) ∈ (qPart K ⊔ qPart L).map qbar.val := hmap.symm ▸ hx
    obtain ⟨y, hy, hyx⟩ := hx'
    exact Subtype.ext hyx ▸ hy
  · exact sup_le (fun x hx => le_sup_left (a := K) (b := L) hx)
      (fun x hx => le_sup_right (a := K) (b := L) hx)
theorem GK_sup : GK (K ⊔ L) = GK K ⊓ GK L := by
  unfold GK
  rw [qPart_sup, fixingSubgroup_sup]
end Finite
theorem exists_galois_GK_subset [NumberField K] {s : Set GQ} (hs : s ∈ 𝓝 (1 : GQ)) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ IsGalois ℚ L ∧ K ≤ L ∧
      (GK L : Set GQ) ⊆ s := by
  obtain ⟨L, hL, hLn, hLs⟩ := (krullTopology_mem_nhds_one_iff_of_normal ℚ qbar _).mp
    (inter_mem hs ((isOpen_GK K).mem_nhds (GK K).one_mem))
  haveI : FiniteDimensional ℚ L := hL
  haveI : Normal ℚ L := hLn
  haveI : NumberField L := NumberField.of_module_finite ℚ _
  haveI : FiniteDimensional ℚ (L.map qbar.val) :=
    Module.Finite.equiv (L.equivMap qbar.val).toLinearEquiv
  have hMapNf : NumberField (L.map qbar.val) := NumberField.of_module_finite ℚ _
  have hMapNorm : Normal ℚ (L.map qbar.val) := Normal.of_algEquiv (L.equivMap qbar.val)
  have hMapGal : IsGalois ℚ (L.map qbar.val) := ⟨⟩
  have hex : (GK (L.map qbar.val) : Set GQ) ⊆ s ∩ (GK K : Set GQ) := by
    rw [GK_map]
    exact hLs
  exact ⟨L.map qbar.val, hMapNf, hMapGal,
    (GK_le_iff _ _).mp (hex.trans Set.inter_subset_right), hex.trans Set.inter_subset_left⟩
theorem exists_GK_eq (U : Subgroup GQ) (h : IsOpen (U : Set GQ)) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ GK L = U := by
  let L := fixedField U
  have he : L.fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U, U.isClosed_of_isOpen h⟩
  have hf : FiniteDimensional ℚ L :=
    (InfiniteGalois.isOpen_iff_finite L).mp (by rw [he]; exact h)
  haveI : FiniteDimensional ℚ L := hf
  haveI : FiniteDimensional ℚ (L.map qbar.val) :=
    Module.Finite.equiv (L.equivMap qbar.val).toLinearEquiv
  haveI : NumberField (L.map qbar.val) := NumberField.of_module_finite ℚ _
  exact ⟨L.map qbar.val, inferInstance, (GK_map L).trans he⟩
theorem exists_galois_GK_subset' [NumberField K] {s : Set (GK K)} (hs : s ∈ 𝓝 1) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ IsGalois ℚ L ∧
      ∃ h : K ≤ L, ∀ g : GK L, Subgroup.inclusion (GK_antitone h) g ∈ s := by
  rw [nhds_subtype] at hs
  obtain ⟨t, ht, hts⟩ := hs
  obtain ⟨L, hL, hG, hK, hLt⟩ := exists_galois_GK_subset K ht
  exact ⟨L, hL, hG, hK, fun g => hts (hLt g.prop)⟩
section Restrict
variable [NumberField K] [Normal ℚ K]
public def restrictK : GQ →* Gal(K/ℚ) :=
  letI := (inclQbar K).toRingHom.toAlgebra
  AlgEquiv.restrictNormalHom K
@[simp]
theorem inclQbar_restrictK (g : GQ) (x : K) :
    inclQbar K (restrictK K g x) = g (inclQbar K x) :=
  letI := (inclQbar K).toRingHom.toAlgebra
  AlgEquiv.restrictNormal_commutes g K x
@[simp]
theorem coe_restrictK (g : GQ) (x : K) :
    (restrictK K g x : ℂ) = g (inclQbar K x) :=
  congrArg Subtype.val (inclQbar_restrictK K g x)
theorem restrictK_surjective : Function.Surjective (restrictK K) :=
  letI := (inclQbar K).toRingHom.toAlgebra
  AlgEquiv.restrictNormalHom_surjective _
@[simp]
theorem ker_restrictK : (restrictK K).ker = GK K := by
  ext g
  rw [MonoidHom.mem_ker, mem_GK_iff_incl, AlgEquiv.ext_iff]
  simp_rw [← inclQbar_restrictK, (inclQbar_injective K).eq_iff]
  rfl
theorem continuous_restrictK : Continuous (restrictK K) := by
  refine continuous_krull_iff.mpr fun x hx g => ?_
  filter_upwards [eventually_krull_apply_eq (hx.algHom (inclQbar K)) g] with h hh
  apply inclQbar_injective K
  rwa [inclQbar_restrictK, inclQbar_restrictK]
end Restrict
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
variable {m n K : Type*}
public def MatSmall [Norm K] (h : ℝ) (A : Matrix m n K) : Prop :=
  ∀ i j, ‖A i j‖ ≤ Real.exp h
public def LowRank [Fintype n] [Field K] (r : ℝ) (A : Matrix m n K) : Prop :=
  (A.rank : ℝ) ≤ r
public def Near [Fintype n] [NormedField K] (r h : ℝ) (A B : Matrix m n K) : Prop :=
  ∃ X, LowRank r X ∧ MatSmall h (A - B - X)
public structure Coord (m n K : Type*) [Fintype m] [Fintype n] [Semiring K] where
  mat : Matrix m n K
  inv : Matrix n m K
  mat_inv [DecidableEq m] : mat * inv = 1
  inv_mat [DecidableEq n] : inv * mat = 1
namespace Coord
variable {p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Semiring K]
@[simp] theorem mat_inv_simp [DecidableEq m] (G : Coord m n K) : G.mat * G.inv = 1 := G.mat_inv
@[simp] theorem inv_mat_simp [DecidableEq n] (G : Coord m n K) : G.inv * G.mat = 1 := G.inv_mat
public def symm (G : Coord m n K) : Coord n m K where
  mat := G.inv
  inv := G.mat
  mat_inv := G.inv_mat
  inv_mat := G.mat_inv
public def comp (G : Coord m n K) (H : Coord n p K) : Coord m p K where
  mat := G.mat * H.mat
  inv := H.inv * G.inv
  mat_inv := by
    intro
    classical
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc H.mat, mat_inv, Matrix.one_mul, mat_inv]
  inv_mat := by
    intro
    classical
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc G.inv, inv_mat, Matrix.one_mul, inv_mat]
public def change (G : Coord m n K) (H : Coord p q K) (A : Matrix n q K) : Matrix m p K :=
  G.mat * A * H.inv
public def Small [Norm K] (G : Coord m n K) (h : ℝ) : Prop :=
  MatSmall h G.mat ∧ MatSmall h G.inv
end Coord
variable {ι : Type*} [Fintype ι] {μ ν : ι → Type*} [CommMonoid K]
public def piKronecker (A : ∀ i, Matrix (μ i) (ν i) K) : Matrix (∀ i, μ i) (∀ i, ν i) K :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)
theorem piKronecker_apply (A : ∀ i, Matrix (μ i) (ν i) K)
    (x : ∀ i, μ i) (y : ∀ i, ν i) :
    piKronecker A x y = ∏ i, A i (x i) (y i) := rfl
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Torsion.ZHat ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
public instance zhatFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩
public abbrev ZHat := ∀ p : Nat.Primes, ℤ_[p.val]
public abbrev QZ := AddCircle (1 : ℚ)
namespace ZHat
open Function Topology Filter
public def proj (p : Nat.Primes) : ZHat →+* ℤ_[p.val] :=
  Pi.evalRingHom _ _
@[simp] lemma proj_apply (p : Nat.Primes) (x : ZHat) : proj p x = x p := rfl
lemma continuous_proj (p : Nat.Primes) : Continuous (proj p) :=
  continuous_apply p
lemma surjective_proj (p : Nat.Primes) : Surjective (proj p) := by
  classical
  exact fun x => ⟨Pi.single p x, by simp⟩
lemma dvd_iff {x y : ZHat} : x ∣ y ↔ ∀ p, x p ∣ y p := by
  refine ⟨fun h p => map_dvd (proj p) h, fun h => ?_⟩
  choose z hz using h
  exact ⟨z, funext hz⟩
lemma prime_pow_dvd (p : Nat.Primes) (k : ℕ) {x : ZHat} :
    (p.val : ZHat) ^ k ∣ x ↔ (p.val : ℤ_[p.val]) ^ k ∣ x p := by
  simp only [dvd_iff, Pi.pow_apply, Pi.natCast_apply]
  refine ⟨fun h => h p, fun h q => ?_⟩
  rcases eq_or_ne q p with (rfl | hp)
  · exact h
  · have hunit : IsUnit (p.val : ℤ_[q.val]) := by
      rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff, Nat.coprime_primes q.2 p.2]
      exact fun e => hp (Subtype.ext e)
    exact (hunit.pow k).dvd
public instance : CharZero ZHat := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  constructor
  intro m n h
  simpa using congrArg (proj p) h
lemma exists_mod (m : ℕ) (h : m ≠ 0) :
    ∃ f : ZHat →+* ZMod m, ∀ x, f x = 0 → (m : ZHat) ∣ x := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => contradiction
  | prime_pow p k hp =>
    let q : Nat.Primes := ⟨p, hp⟩
    have : Fact p.Prime := ⟨hp⟩
    change ∃ f : ZHat →+* ZMod (q.val ^ k), _
    refine ⟨(PadicInt.toZModPow k).comp (proj q), fun x hx => ?_⟩
    rw [Nat.cast_pow, prime_pow_dvd q]
    rwa [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
  | coprime a b ha hb hc ia ib =>
    obtain ⟨f, hf⟩ := ia (by omega)
    obtain ⟨g, hg⟩ := ib (by omega)
    let e := (ZMod.chineseRemainder hc).symm
    refine ⟨e.toRingHom.comp (f.prod g), fun x hx => ?_⟩
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp (e.map_eq_zero_iff.mp hx)
    have hab : IsCoprime (a : ZHat) (b : ZHat) := by
      simpa using hc.isCoprime.map (Int.castRingHom ZHat)
    rw [Nat.cast_mul]
    exact hab.mul_dvd (hf x h₁) (hg x h₂)
public def mod (m : ℕ) [NeZero m] : ZHat →+* ZMod m :=
  (exists_mod m (NeZero.ne _)).choose
section Mod
variable (m : ℕ) [NeZero m]
lemma mod_eq_zero (x : ZHat) :
    mod m x = 0 ↔ (m : ZHat) ∣ x := by
  refine ⟨(exists_mod m (NeZero.ne _)).choose_spec _, ?_⟩
  rintro ⟨y, rfl⟩
  simp
lemma mod_eq (x y : ZHat) :
    mod m x = mod m y ↔ (m : ZHat) ∣ x - y := by
  rw [← sub_eq_zero, ← map_sub, mod_eq_zero]
lemma dvd_sub_mod_val (x : ZHat) : (m : ZHat) ∣ x - (mod m x).val := by
  rw [← mod_eq]
  simp
lemma ker_mod : RingHom.ker (mod m) = Ideal.span {(m : ZHat)} := by
  ext x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, mod_eq_zero]
lemma surjective_mod : Surjective (mod m) :=
  ZMod.ringHom_surjective _
lemma eq_mod (f : ZHat →+* ZMod m) : f = mod m := by
  ext x
  simpa [sub_eq_zero] using map_dvd f (dvd_sub_mod_val m x)
lemma continuous_mod : Continuous (mod m) := by
  refine continuous_iff_isClosed.mpr (fun s _ => ?_)
  rw [show mod m ⁻¹' s = ⋃ i ∈ s, {x | mod m x = i} by ext; simp]
  refine s.toFinite.isClosed_biUnion (fun i _ => ?_)
  obtain ⟨y, rfl⟩ := surjective_mod m i
  let f (z : ZHat) := (m : ZHat) * z + y
  rw [show {x | mod m x = mod m y} = Set.range f by
    ext x
    simp only [Set.mem_ofPred_eq, mod_eq, dvd_def, sub_eq_iff_eq_add, Set.mem_range, f]
    exact exists_congr fun _ => eq_comm]
  exact (isCompact_range (by unfold f; fun_prop)).isClosed
end Mod
lemma cast_mod {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) (x : ZHat) :
    (mod n x).cast = mod m x := by
  exact DFunLike.congr_fun (eq_mod _ ((ZMod.castHom h (ZMod m)).comp (mod n))) _
lemma mod_eq_of_dvd {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) {x y : ZHat}
    (e : mod n x = mod n y) : mod m x = mod m y := by
  rw [← cast_mod h x, ← cast_mod h y, e]
lemma mod_prime_pow (p : Nat.Primes) (k : ℕ) (x : ZHat) :
    mod (p.val ^ k) x = PadicInt.toZModPow k (x p) :=
  DFunLike.congr_fun (eq_mod _ ((PadicInt.toZModPow k).comp (proj p))).symm _
lemma mod_prime (p : Nat.Primes) (x : ZHat) :
    mod p.val x = PadicInt.toZMod (x p) :=
  DFunLike.congr_fun (eq_mod _ (PadicInt.toZMod.comp (proj p))).symm _
lemma eq_of_mod {x y : ZHat} (h : ∀ m : ℕ, [NeZero m] → mod m x = mod m y) :
    x = y := by
  funext p
  refine PadicInt.ext_of_toZModPow.mp (fun k => ?_)
  rw [← mod_prime_pow, ← mod_prime_pow, h]
lemma exists_all_pnat {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (s : ℕ+ → Set X) (hc : ∀ m, IsClosed (s m)) (hne : ∀ m, (s m).Nonempty)
    (hd : ∀ (m n : ℕ+), m.val ∣ n.val → s n ⊆ s m) :
    ∃ x, ∀ m, x ∈ s m := by
  simp only [← Set.mem_iInter]
  refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed s ?_ hne
    (fun m => (hc m).isCompact) hc
  intro m n
  exact ⟨m*n, hd _ _ (dvd_mul_right m.val n.val), hd _ _ (dvd_mul_left n.val m.val)⟩
lemma exists_of_compatible (f : ∀ m : ℕ+, ZMod m)
    (h : ∀ m n : ℕ+, m.val ∣ n.val → (f n).cast = f m) :
    ∃ x, ∀ m : ℕ+, mod m x = f m := by
  apply exists_all_pnat (fun m => {x | mod m x = f m}) (fun m =>
    isClosed_eq (continuous_mod _) continuous_const) (fun m => surjective_mod _ _)
  intro m n d x hx
  change mod m x = f m
  rw [← cast_mod d, show mod n x = f n from hx, h _ _ d]
public def lift (f : ∀ m : ℕ+, ZMod m)
    (h : ∀ m n : ℕ+, m.val ∣ n.val → (f n).cast = f m) : ZHat :=
  (exists_of_compatible f h).choose
@[simp]
lemma mod_lift (f : ∀ m : ℕ+, ZMod m)
    (h : ∀ m n : ℕ+, m.val ∣ n.val → (f n).cast = f m)
    (m : ℕ+) : mod m (lift f h) = f m :=
  (exists_of_compatible f h).choose_spec m
lemma hasBasis_mod (x : ZHat) :
    (𝓝 x).HasBasis (fun _ : ℕ+ => True) (fun m => {y | mod m y = mod m x}) := by
  constructor
  intro s
  simp only [true_and]
  constructor
  · intro hs
    obtain ⟨u, hus, hu, hx⟩ := mem_nhds_iff.mp hs
    by_contra! h
    let t (m : ℕ+) := {y | mod m y = mod m x} ∩ uᶜ
    have hc m : IsClosed (t m) :=
      (isClosed_eq (continuous_mod _) continuous_const).inter hu.isClosed_compl
    have hn m : (t m).Nonempty := by
      obtain ⟨y, h₁, h₂⟩ := Set.not_subset.mp (h m)
      exact ⟨y, h₁, fun hy => h₂ (hus hy)⟩
    obtain ⟨y, hy⟩ := exists_all_pnat t hc hn
      (fun _ _ d _ hz => ⟨mod_eq_of_dvd d hz.1, hz.2⟩)
    have he : y = x := eq_of_mod (fun m _ => (hy ⟨m, NeZero.pos _⟩).1)
    subst y
    exact (hy 1).2 hx
  · rintro ⟨m, hm⟩
    exact mem_of_superset ((continuous_mod (m:ℕ)).continuousAt
      (show {mod m x} ∈ 𝓝 _ from (isOpen_discrete _).mem_nhds rfl)) hm
lemma tendsto_iff {X : Type*} {l : Filter X} {f : X → ZHat} {x : ZHat} :
    Tendsto f l (𝓝 x) ↔ ∀ m : ℕ+, ∀ᶠ i in l, mod m (f i) = mod m x := by
  simp only [(hasBasis_mod x).tendsto_right_iff, true_implies, Set.mem_ofPred_eq]
lemma continuous_iff {X : Type*} [TopologicalSpace X] {f : X → ZHat} :
    Continuous f ↔ ∀ m : ℕ+, Continuous (mod m ∘ f) := by
  refine ⟨fun h m => (continuous_mod _).comp h, fun h => ?_⟩
  exact continuous_iff_continuousAt.mpr (fun x => tendsto_iff.mpr (fun m =>
    (h m).continuousAt (show {mod m (f x)} ∈ 𝓝 _ from (isOpen_discrete _).mem_nhds rfl)))
lemma denseRange_natCast : DenseRange (Nat.cast : ℕ → ZHat) := by
  intro x
  refine mem_closure_iff_nhds.mpr (fun t ht => ?_)
  obtain ⟨m, _, hm⟩ := (hasBasis_mod x).mem_iff.mp ht
  exact ⟨(mod m x).val, hm (by simp), (mod m x).val, rfl⟩
lemma denseRange_intCast : DenseRange (Int.cast : ℤ → ZHat) := by
  intro x
  refine closure_mono ?_ (denseRange_natCast x)
  rintro _ ⟨n, rfl⟩
  exact ⟨(n:ℤ), by simp⟩
end ZHat
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Drive.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Drive
open Matrix MatrixApprox
public structure Vertex (K : IntermediateField ℚ ℂ) (ι : Type) [DecidableEq ι] [Fintype ι] where
  P : GL ι ℂ
  gal : GK K →* GL ι ZHat
theorem _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.ext : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {ι : Type} {inst : DecidableEq.{1} ι} {inst_1 : Fintype.{0} ι} {x y : OAI.NumberTheory.Transcendence.Drive.Vertex K ι}, Eq.{1} x.P y.P → Eq.{1} x.gal y.gal → Eq.{1} x y := by intros; rename_i _x _y _h1 _h2; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.ext_iff : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {ι : Type} {inst : DecidableEq.{1} ι} {inst_1 : Fintype.{0} ι} {x y : OAI.NumberTheory.Transcendence.Drive.Vertex K ι}, Eq.{1} x y ↔ Eq.{1} x.P y.P ∧ Eq.{1} x.gal y.gal := by intros; refine ⟨by rintro rfl; simp, by rintro ⟨_h0, _h1⟩; exact _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.ext _h0 _h1⟩
variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
public def Vertex.galMod (V : Vertex K ι) (n : ℕ) [NeZero n] :
    GK K →* GL ι (ZMod n) :=
  (GeneralLinearGroup.map (ZHat.mod n)).comp V.gal
public def Vertex.dR (V : Vertex K ι) : AGL ι ℤ →* AGL ι ℂ :=
  (MulAut.conj (AGL.linear V.P)).toMonoidHom.comp (AGL.map (Int.castRingHom ℂ))
lemma Vertex.dR_shift (V : Vertex K ι) (x : ι → ℤ) :
    V.dR (AGL.shift x) = AGL.shift (V.P.val *ᵥ fun i => (x i : ℂ)) := by
  simp [Vertex.dR, AGL.conj_shift, Function.comp_def]
public structure Deck (K : IntermediateField ℚ ℂ) (ι : Type) [DecidableEq ι] [Fintype ι] (n : ℕ) where
  H : Type
  [decEq : DecidableEq H]
  [fin : Fintype H]
  [ne : Nonempty H]
  frame : H → AGL ι (ZMod n)
  gal : GK K →* Equiv.Perm H
  move : (ι → ℤ) → Equiv.Perm H
  threshold : ℕ
  tile : ℕ → H → AGL ι ℤ
public instance {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι] {n : ℕ} (D : Deck K ι n) : DecidableEq D.H := D.decEq
public instance {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι] {n : ℕ} (D : Deck K ι n) : Fintype D.H := D.fin
public instance {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι] {n : ℕ} (D : Deck K ι n) : Nonempty D.H := D.ne
variable {n : ℕ} {J : Type} [DecidableEq J] [Fintype J]
public structure SmallRep (d : ℕ) (ρ : AGL ι ℂ →* Matrix J J ℂ) : Prop where
  card : (Fintype.card J : ℝ) ≤ Real.exp d
  polynomial (i j : J) :
    ∃ p : MvPolynomial (AGL.Coord ι) ℤ, p.totalDegree ≤ d ∧
      (∑ e ∈ p.support, ‖p.coeff e‖) ≤ Real.exp d ∧
      ∀ g, MvPolynomial.aeval g.coord p = ρ g i j
public def Cube (ι : Type) (A : ℕ) :=
  {a : ι → ℤ // ∀ i, (a i).natAbs ≤ A}
public instance {A : ℕ} : Fintype (Cube ι A) := by
  let f : Cube ι A → ι → Set.Icc (-(A : ℤ)) (A : ℤ) :=
    fun a i => ⟨a.1 i, by have := a.2 i; constructor <;> omega⟩
  exact Fintype.ofInjective f fun _ _ h =>
    Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
namespace Deck
variable (D : Deck K ι n)
public def center (B : ℕ) (h : D.H) : AGL ι (ZMod n) :=
  (AGL.map (Int.castRingHom _) (D.tile B h))⁻¹ * D.frame h
public structure Good [NeZero n] (V : Vertex K ι) (c A : ℕ) : Prop where
  card : Fintype.card D.H ≤ (n * A)^c
  small {B : ℕ} (hB : 2 ≤ B) (hBA : B ≤ A) (h : D.H) (i : AGL.Coord ι) :
    ((D.tile B h).coord i).natAbs ≤ B^c
  frame_gal (σ : GK K) (h : D.H) :
    D.frame (D.gal σ h) = AGL.linear (V.galMod n σ) * D.frame h
  frame_move (a : ι → ℤ) (h : D.H) :
    D.frame (D.move a h) = AGL.shift (fun i => (a i : ZMod n)) * D.frame h
  move_add (a b : ι → ℤ) : D.move (a + b) = D.move a * D.move b
public abbrev State (m : ℕ) (J : Type) := (D.H × Fin m) × J
variable {m : ℕ}
public def Invariant (M : Matrix (D.State m J) (D.State m J) qbar) : Prop :=
  ∀ (σ : GK K) h' b' j' h b j, (σ : GQ) (M ((h', b'), j') ((h, b), j)) =
    M ((D.gal σ h', b'), j') ((D.gal σ h, b), j)
variable (V : Vertex K ι) (ρ : AGL ι ℂ →* Matrix J J ℂ)
public def ideal (m : ℕ) (a : ι → ℤ) : Matrix (D.State m J) (D.State m J) ℂ :=
  of fun ((h', b'), j') ((h, b), j) =>
    if h' = D.move a h ∧ b' = b then ρ (V.dR (AGL.shift a)) j' j else 0
public def Localizes (B : ℕ) (M : Matrix (D.State m J) (D.State m J) ℂ) : Prop :=
  ∀ h' b' h b, ∃ z : ℂ, (z ≠ 0 → D.center B h' = D.center B h) ∧
    ∀ j' j,
      M ((h', b'), j') ((h, b), j) = z * ρ (V.dR (D.tile B h' * (D.tile B h)⁻¹)) j' j
end Deck
public structure Gate (V : Vertex K ι) (D : Deck K ι n) (ρ : AGL ι ℂ →* Matrix J J ℂ)
    (k c A d m : ℕ) where
  mat : Cube ι A → Matrix (D.State m J) (D.State m J) qbar
  invariant (a) : D.Invariant (mat a)
  height :
    Arith.affineHeight (fun t : Cube ι A × D.State m J × D.State m J =>
      mat t.1 t.2.1 t.2.2) ≤ c * m * Real.log ((n : ℝ) * d * A)
  ref (a) :
    MatSmall (-((k : ℝ) * m)) ((mat a).map qbar.val - D.ideal V ρ m a.1)
  loc (a : Cube ι A) {B : ℕ} :
    2 ≤ B → B ≤ A → (∀ i, (a.1 i).natAbs ≤ B) →
    ∃ M, D.Localizes V ρ B M ∧
      Near ((Fintype.card (D.State m J) : ℝ) / B) (-((B : ℝ) * m)) ((mat a).map qbar.val) M
public structure Deck.Works (D : Deck K ι n) [NeZero n] (V : Vertex K ι) (Q : Prop)
    (k c A : ℕ) : Prop extends D.Good V c A where
  quant : Q → D.threshold = 0
  gate {J : Type} [DecidableEq J] [Fintype J] {d m : ℕ}
      {ρ : AGL ι ℂ →* Matrix J J ℂ} :
    2 ≤ d → (n * d * A)^c ≤ m → D.threshold ≤ m →
      SmallRep d ρ → Nonempty (Gate V D ρ k c A d m)
public def Vertex.HasDecks (V : Vertex K ι) (Q : Prop) (k c : ℕ) : Prop :=
  ∀ {n A : ℕ} [NeZero n], 2 ≤ n → 2 ≤ A →
    ∃ D : Deck K ι n, D.Works V Q k c A
public def Vertex.Ready (V : Vertex K ι) (Q : Prop) : Prop :=
  ∀ k : ℕ, ∃ c : ℕ, 2 ≤ c ∧ V.HasDecks Q k c
variable {Q Q' : Prop}
lemma Vertex.HasDecks.mono {V : Vertex K ι} {k c : ℕ} (hv : V.HasDecks Q k c)
    (h : Q' → Q) : V.HasDecks Q' k c := by
  intro n A _ hn hA
  obtain ⟨D, hd⟩ := hv hn hA
  exact ⟨D, { hd with quant := hd.quant ∘ h }⟩
lemma Vertex.Ready.mono {V : Vertex K ι} (hv : V.Ready Q)
    (h : Q' → Q) : V.Ready Q' := by
  intro k
  obtain ⟨c, hc, hv'⟩ := hv k
  exact ⟨c, hc, hv'.mono h⟩
end OAI.NumberTheory.Transcendence.Drive
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Coefficient ===
section
namespace MvPolynomial
variable {σ R : Type*} [CommSemiring R]
theorem coeff_add_apply (m : σ →₀ ℕ) (p q : MvPolynomial σ R) :
    coeff m (p + q) = coeff m p + coeff m q := by
  simp [coeff]
@[simp] theorem coeff_zero_apply (m : σ →₀ ℕ) : coeff m (0 : MvPolynomial σ R) = 0 := by
  simp [coeff]
theorem coeff_X_apply [DecidableEq σ] (m : σ →₀ ℕ) (i : σ) :
    coeff m (X i : MvPolynomial σ R) = if Finsupp.single i 1 = m then 1 else 0 :=
  coeff_X i m
@[simp]
theorem coeff_monomial_apply [DecidableEq σ] (m n : σ →₀ ℕ) (a : R) :
    coeff m (monomial n a) = if n = m then a else 0 :=
  coeff_monomial m n a
theorem coeff_mul_apply [DecidableEq σ] (p q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    coeff m (p * q) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, coeff ij.1 p * coeff ij.2 q :=
  coeff_mul p q m
theorem coeff_smul_apply {S : Type*} [SMulZeroClass S R]
    (m : σ →₀ ℕ) (a : S) (p : MvPolynomial σ R) :
    coeff m (a • p) = a • coeff m p :=
  coeff_smul m a p
theorem coeff_neg_apply {T : Type*} [CommRing T] (m : σ →₀ ℕ)
    (p : MvPolynomial σ T) : coeff m (-p) = -coeff m p :=
  coeff_neg σ m p
theorem coeff_sub_apply {T : Type*} [CommRing T] (m : σ →₀ ℕ)
    (p q : MvPolynomial σ T) : coeff m (p - q) = coeff m p - coeff m q := by
  rw [sub_eq_add_neg, coeff_add_apply, coeff_neg_apply, ← sub_eq_add_neg]
theorem coeff_one_apply [DecidableEq σ] (m : σ →₀ ℕ) :
    coeff m (1 : MvPolynomial σ R) = if 0 = m then 1 else 0 :=
  coeff_one m
theorem coeff_map_apply {T : Type*} [CommSemiring T] (f : R →+* T)
    (p : MvPolynomial σ R) (m : σ →₀ ℕ) : coeff m (map f p) = f (coeff m p) :=
  coeff_map f p m
theorem coeff_sum_apply {I : Type*} (s : Finset I) (f : I → MvPolynomial σ R)
    (m : σ →₀ ℕ) : coeff m (∑ i ∈ s, f i) = ∑ i ∈ s, coeff m (f i) :=
  coeff_sum s f m
theorem coeff_C_apply [DecidableEq σ] (m : σ →₀ ℕ) (a : R) :
  coeff m (C a : MvPolynomial σ R) = if 0 = m then a else 0 :=
  coeff_C m a
theorem coeff_C_mul_apply (m : σ →₀ ℕ) (a : R) (p : MvPolynomial σ R) :
    coeff m (C a * p) = a * coeff m p :=
  coeff_C_mul m a p
theorem coeff_X_mul_apply [DecidableEq σ] (m : σ →₀ ℕ) (i : σ)
    (p : MvPolynomial σ R) :
    coeff m (X i * p) = if i ∈ m.support then coeff (m - Finsupp.single i 1) p else 0 :=
  coeff_X_mul' m i p
end MvPolynomial
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.PolyAction.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction
public structure Mon (σ : Type*) (d : ℕ) where
  val : σ →₀ ℕ
  le : val.degree ≤ d
variable {σ τ : Type*} {d : ℕ}
namespace Mon
public instance : Zero (Mon σ d) := ⟨⟨0, by simp⟩⟩
@[simp] lemma val_zero : (0 : Mon σ d).val = 0 := rfl
theorem ext {x y : Mon σ d} (h : x.val = y.val) : x = y := by cases x; cases y; cases h; rfl
theorem val_injective : Function.Injective (@val σ d) := fun _ _ => Mon.ext
public def equivSubtype : Mon σ d ≃ {v : σ →₀ ℕ | v.degree ≤ d} where
  toFun m := ⟨m.val, m.le⟩
  invFun v := ⟨v.val, v.property⟩
public instance [Finite σ] : Fintype (Mon σ d) :=
  letI := (Finsupp.finite_of_degree_le (σ := σ) d).fintype
  Fintype.ofEquiv _ equivSubtype.symm
public instance [DecidableEq σ] : DecidableEq (Mon σ d) :=
  val_injective.decidableEq
public instance : Inhabited (Mon σ d) := ⟨0⟩
theorem apply_le (m : Mon σ d) (i : σ) : m.val i ≤ d :=
  (Finsupp.le_degree i m.val).trans m.le
theorem card_le (σ : Type*) [Fintype σ] (d : ℕ) :
    Fintype.card (Mon σ d) ≤ (d + 1) ^ Fintype.card σ := by
  classical
  let f (m : Mon σ d) (i : σ) : Fin (d+1) := ⟨m.val i, Nat.lt_succ_iff.mpr (m.apply_le i)⟩
  have hf : Function.Injective f := by
    intro x y h; apply Mon.ext; ext i
    exact congrArg Fin.val (congrFun h i)
  simpa using Fintype.card_le_of_injective f hf
end Mon
public def evalVec {R : Type*} [CommMonoid R] (d : ℕ) (x : σ → R) : Mon σ d → R :=
  fun m => m.val.prod (fun i n => x i ^ n)
open MvPolynomial
variable {R : Type*} [CommSemiring R]
public def subMat {I J : Type*} (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ)
    (f : τ → MvPolynomial σ R) : Matrix I J R :=
  .of fun i j => coeff (inp j) ((out i).prod fun k n => f k ^ n)
variable [Fintype σ]
public def affine (M : Matrix τ σ R) (b : τ → R) (i : τ) : MvPolynomial σ R :=
  (∑ j, C (M i j) * X j) + C (b i)
public def affMat (d : ℕ) (M : Matrix τ σ R) (b : τ → R) : Matrix (Mon τ d) (Mon σ d) R :=
  subMat Mon.val Mon.val (affine M b)
end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.PolyAction.Coords ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction
variable {σ : Type*} {d : ℕ}
private lemma degree_opt (m : Option σ →₀ ℕ) : m.degree = m none + m.some.degree :=
  m.sum_option_index (fun _ x => x) (by intros; rfl) (by intros; rfl)
public def Mon.homogEquiv : Mon σ d ≃ {m : Option σ →₀ ℕ // m.degree = d} where
  toFun m := ⟨m.val.optionElim (d - m.val.degree), by
    rw [degree_opt, Finsupp.some_optionElim, Finsupp.optionElim_apply_none,
      Nat.sub_add_cancel m.le]⟩
  invFun m := ⟨m.val.some, by
    exact le_trans (Nat.le_add_left _ (m.val none))
      ((degree_opt m.val).symm.trans m.property).le⟩
  left_inv m := Mon.ext (Finsupp.some_optionElim _ _)
  right_inv m := Subtype.ext <| by
    change m.val.some.optionElim (d - m.val.some.degree) = m.val
    rw [show d - m.val.some.degree = m.val none by
          have := (degree_opt m.val).symm.trans m.property
          omega, Finsupp.optionElim_some]
@[simp] lemma Mon.homogEquiv_apply (m : Mon σ d) :
    (Mon.homogEquiv m).val = m.val.optionElim (d - m.val.degree) :=
  rfl
theorem Mon.card [Fintype σ] :
    Fintype.card (Mon σ d) = (d + Fintype.card σ).choose (Fintype.card σ) := by
  classical
  rw [Fintype.card_congr (Mon.homogEquiv.trans (Sym.equivNatSum (Option σ) d).symm),
      Sym.card_sym_eq_choose, Fintype.card_option,
      show Fintype.card σ + 1 + d - 1 = d + Fintype.card σ by omega, Nat.choose_symm_add]
variable {R S : Type*}
section
variable [CommMonoid R] [CommMonoid S]
lemma map_evalVec {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (f : F) (x : σ → R) (m : Mon σ d) :
    f (evalVec d x m) = evalVec d (fun i => f (x i)) m := by
  simp only [evalVec, map_finsuppProd, map_pow]
lemma evalVec_prod [Fintype σ] (x : σ → R) (m : Mon σ d) :
    evalVec d x m = ∏ i, x i ^ m.val i :=
  Finsupp.prod_fintype _ _ (fun _ => pow_zero _)
@[simp] lemma evalVec_apply_zero (x : σ → R) : evalVec d x 0 = 1 := by
  simp [evalVec]
lemma evalVec_smul (a : R) (x : σ → R) (m : Mon σ d) :
    evalVec d (a • x) m = a ^ m.val.degree * evalVec d x m := by
  simp only [evalVec, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
             Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
end
open MvPolynomial
variable [CommSemiring R] [CommSemiring S]
public def coeffVec (d : ℕ) : MvPolynomial σ R →ₗ[R] (Mon σ d → R) where
  toFun p m := coeff m.val p
  map_add' p q := by funext m; simp [coeff_add_apply]
  map_smul' a p := by funext m; simp
lemma coeffVec_apply (m : Mon σ d) (p : MvPolynomial σ R) : coeffVec d p m = coeff m.val p :=
  rfl
lemma coeffVec_ext {p q : MvPolynomial σ R} (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d)
    (h : coeffVec d p = coeffVec d q) : p = q := by
  ext m
  by_cases hm : m.degree ≤ d
  · exact congrFun h ⟨m, hm⟩
  · have H (r : MvPolynomial σ R) (hr : r.totalDegree ≤ d) : coeff m r = 0 := by
      by_contra hn
      exact hm ((le_totalDegree (mem_support_iff.mpr hn)).trans hr)
    exact (H p hp).trans (H q hq).symm
lemma coeffVec_map (f : R →+* S) (p : MvPolynomial σ R) :
    coeffVec d (map f p) = fun m => f (coeffVec d p m) := by
  funext m
  exact coeff_map_apply f p m.val
variable [Finite σ]
public def fromCoeffs : (Mon σ d → R) →ₗ[R] MvPolynomial σ R where
  toFun c := ∑ m, monomial m.val (c m)
  map_add' c b := by simp [Finset.sum_add_distrib]
  map_smul' a c := by simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]
lemma fromCoeffs_apply (c : Mon σ d → R) :
    fromCoeffs c = ∑ m, monomial m.val (c m) :=
  rfl
lemma totalDegree_fromCoeffs (c : Mon σ d → R) :
    (fromCoeffs c).totalDegree ≤ d :=
  totalDegree_finsetSum_le fun m _ => (totalDegree_monomial_le _ _).trans m.le
@[simp] lemma coeffVec_fromCoeffs (c : Mon σ d → R) : coeffVec d (fromCoeffs c) = c := by
  classical
  funext m
  simp [coeffVec_apply, fromCoeffs_apply, coeff_sum_apply, Mon.val_injective.eq_iff]
@[simp] lemma fromCoeffs_coeffVec {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    fromCoeffs (coeffVec d p) = p :=
  coeffVec_ext (totalDegree_fromCoeffs _) hp (coeffVec_fromCoeffs _)
lemma map_fromCoeffs (f : R →+* S) (c : Mon σ d → R) :
    map f (fromCoeffs c) = fromCoeffs (fun m => f (c m)) := by
  simp only [fromCoeffs_apply, map_sum, map_monomial]
lemma eval₂Hom_fromCoeffs (f : R →+* S) (x : σ → S) (c : Mon σ d → R) :
    eval₂Hom f x (fromCoeffs c) = (fun m => f (c m)) ⬝ᵥ evalVec d x := by
  simp only [fromCoeffs_apply, map_sum, eval₂Hom_monomial, dotProduct, evalVec]
lemma eval_fromCoeffs (x : σ → R) (c : Mon σ d → R) :
    eval x (fromCoeffs c) = c ⬝ᵥ evalVec d x :=
  eval₂Hom_fromCoeffs (.id R) x c
lemma aeval_fromCoeffs [Algebra R S] (x : σ → S) (c : Mon σ d → R) :
    aeval x (fromCoeffs c) = (fun m => algebraMap R S (c m)) ⬝ᵥ evalVec d x :=
  eval₂Hom_fromCoeffs (algebraMap R S) x c
lemma coeffVec_dotProduct (x : σ → R) {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    coeffVec d p ⬝ᵥ evalVec d x = eval x p := by
  rw [← eval_fromCoeffs, fromCoeffs_coeffVec hp]
lemma map_coeffVec_dotProduct (f : R →+* S) (x : σ → S)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    (fun m => f (coeffVec d p m)) ⬝ᵥ evalVec d x = eval₂Hom f x p := by
  rw [← eval₂Hom_fromCoeffs, fromCoeffs_coeffVec hp]
end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support ===
section
section
namespace MvPolynomial
variable {σ τ R S : Type*} [CommSemiring R] [CommSemiring S]
lemma eq_of_mem_support_monomial {d e : σ →₀ ℕ} {a : R}
    (h : e ∈ (monomial d a).support) : e = d :=
  Finset.mem_singleton.mp (support_monomial_subset h)
lemma eq_zero_of_mem_support_C {a : R} {e : σ →₀ ℕ}
    (h : e ∈ (C a).support) : e = 0 :=
  eq_of_mem_support_monomial h
lemma eq_single_of_mem_support_X {i : σ} {e : σ →₀ ℕ}
    (h : e ∈ (X i : MvPolynomial σ R).support) : e = Finsupp.single i 1 :=
  eq_of_mem_support_monomial h
lemma mem_support_add {p q : MvPolynomial σ R} {e}
    (h : e ∈ (p + q).support) : e ∈ p.support ∨ e ∈ q.support := by
  classical
  exact Finset.mem_union.mp (support_add h)
lemma mem_support_sum {ι : Type*} {s : Finset ι} {p : ι → MvPolynomial σ R} {e}
    (h : e ∈ (∑ i ∈ s, p i).support) : ∃ i ∈ s, e ∈ (p i).support := by
  classical
  exact Finset.mem_biUnion.mp (support_sum h)
lemma mem_support_mul {p q : MvPolynomial σ R} {e}
    (h : e ∈ (p * q).support) :
    ∃ d ∈ p.support, ∃ d' ∈ q.support, d + d' = e := by
  classical
  exact Finset.mem_add.mp (support_mul p q h)
open scoped Pointwise in
lemma mem_support_prod {ι : Type*} {s : Finset ι} {p : ι → MvPolynomial σ R} {e}
    (h : e ∈ (∏ i ∈ s, p i).support) :
    ∃ d : ι → σ →₀ ℕ, (∀ i ∈ s, d i ∈ (p i).support) ∧ ∑ i ∈ s, d i = e := by
  classical
  have : e ∈ ∑ i ∈ s, ((p i).support : Set (σ →₀ ℕ)) := by
    induction s using Finset.induction_on generalizing e with
    | empty =>
      rw [Finset.sum_empty, Set.mem_zero]
      rw [Finset.prod_empty] at h
      exact eq_zero_of_mem_support_C (a := (1 : R)) h
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi] at h
      obtain ⟨d, hd, d', hd', rfl⟩ := mem_support_mul h
      rw [Finset.sum_insert hi]
      exact Set.add_mem_add hd (ih hd')
  obtain ⟨d, hd, hsum⟩ := (Set.mem_finsetSum ..).mp this
  exact ⟨d, fun _ => hd, hsum⟩
lemma mem_support_pow {p : MvPolynomial σ R} {n : ℕ} {e}
    (h : e ∈ (p ^ n).support) :
    ∃ d : Fin n → σ →₀ ℕ, (∀ i, d i ∈ p.support) ∧ ∑ i, d i = e := by
  rw [show p ^ n = ∏ _ : Fin n, p by simp] at h
  simpa using mem_support_prod h
theorem _root_.Finsupp.induction_single_one {motive : (σ →₀ ℕ) → Prop} (d : σ →₀ ℕ)
    (zero : motive 0) (step : ∀ (d : σ →₀ ℕ) (i : σ), motive d → motive (d + Finsupp.single i 1)) :
    motive d := by
  induction d using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i n d _ _hn ih =>
    clear _hn
    induction n with
    | zero => simpa
    | succ n h =>
      rw [Finsupp.single_add, ← add_assoc]
      exact step _ _ h
lemma mem_support_eval₂Hom_rel
    (r : (σ →₀ ℕ) → (τ →₀ ℕ) → Prop)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    {φ : R →+* MvPolynomial τ S} {x : σ → MvPolynomial τ S}
    (hφ : ∀ a, ∀ e ∈ (φ a).support, r 0 e)
    (hx : ∀ i, ∀ e ∈ (x i).support, r (Finsupp.single i 1) e)
    {p : MvPolynomial σ R} {e} (h : e ∈ (eval₂Hom φ x p).support) :
    ∃ d ∈ p.support, r d e := by
  rw [p.as_sum, map_sum] at h
  obtain ⟨d, hd, h⟩ := mem_support_sum h
  refine ⟨d, hd, ?_⟩
  revert h
  clear hd h
  generalize coeff d p = a
  induction d using Finsupp.induction_single_one generalizing e with
  | zero =>
    rw [monomial_zero', eval₂Hom_C]
    exact hφ _ _
  | step d i ih =>
    rw [monomial_add_single, pow_one, map_mul, eval₂Hom_X']
    intro h
    obtain ⟨e₁, h₁, e₂, h₂, rfl⟩ := mem_support_mul h
    exact hadd (ih h₁) (hx i _ h₂)
lemma mem_support_bind₁_rel
    (r : (σ →₀ ℕ) → (τ →₀ ℕ) → Prop)
    (h0 : r 0 0)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    {x : σ → MvPolynomial τ R}
    (hx : ∀ i, ∀ e ∈ (x i).support, r (Finsupp.single i 1) e)
    {p : MvPolynomial σ R} {e} (h : e ∈ (bind₁ x p).support) :
    ∃ d ∈ p.support, r d e :=
  mem_support_eval₂Hom_rel (φ := C) r hadd
    (fun _ _ he => by rw [eq_zero_of_mem_support_C he]; exact h0) hx h
section Weight
variable {M : Type*} [AddCommMonoid M]
    (a : (σ →₀ ℕ) →+ M) (b : (τ →₀ ℕ) →+ M)
    {x : σ → MvPolynomial τ R}
    {p : MvPolynomial σ R} {e : τ →₀ ℕ}
lemma mem_support_bind₁_eq
    (hx : ∀ i, ∀ e ∈ (x i).support, b e = a (Finsupp.single i 1))
    (h : e ∈ (bind₁ x p).support) :
    ∃ d ∈ p.support, b e = a d :=
  mem_support_bind₁_rel (fun d e => b e = a d) (by simp)
    (fun h h' => by rw [map_add, h, h', map_add]) hx h
lemma mem_support_bind₁_le [Preorder M] [IsOrderedAddMonoid M]
    (hx : ∀ i, ∀ e ∈ (x i).support, b e ≤ a (Finsupp.single i 1))
    (h : e ∈ (bind₁ x p).support) :
    ∃ d ∈ p.support, b e ≤ a d :=
  mem_support_bind₁_rel (fun d e => b e ≤ a d) (by simp)
    (fun h h' => by rw [map_add, map_add]; exact add_le_add h h') hx h
end Weight
lemma totalDegree_le_iff {p : MvPolynomial σ R} {n : ℕ} :
    p.totalDegree ≤ n ↔ ∀ d ∈ p.support, d.degree ≤ n :=
  Finset.sup_le_iff
lemma degree_le_totalDegree {p : MvPolynomial σ R} {d : σ →₀ ℕ}
    (h : d ∈ p.support) : d.degree ≤ p.totalDegree :=
  le_totalDegree h
lemma totalDegree_bind₁_le {x : σ → MvPolynomial τ R} {n : ℕ}
    (hx : ∀ i, (x i).totalDegree ≤ n) (p : MvPolynomial σ R) :
    (bind₁ x p).totalDegree ≤ p.totalDegree * n := by
  refine totalDegree_le_iff.mpr fun e he => ?_
  obtain ⟨d, hd, hb⟩ := mem_support_bind₁_rel (fun d e => e.degree ≤ d.degree * n)
    (by simp) (fun h h' => by rw [map_add, map_add, add_mul]; exact add_le_add h h')
    (fun i _ h => by simpa using (degree_le_totalDegree h).trans (hx i)) he
  exact hb.trans (Nat.mul_le_mul_right n (degree_le_totalDegree hd))
lemma as_sum_of_support_subset {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) : p = ∑ d ∈ s, monomial d (coeff d p) :=
  p.as_sum.trans <| Finset.sum_subset h fun d _ hd => by simp [notMem_support_iff.mp hd]
lemma _root_.Finsupp.card_le_of_apply_le [Fintype σ] {s : Finset (σ →₀ ℕ)} {b : σ → ℕ}
    (h : ∀ d ∈ s, ∀ i, d i ≤ b i) : s.card ≤ ∏ i, (b i + 1) := by
  classical
  let f (d : s) (i : σ) : Fin (b i + 1) := ⟨d.val i, Nat.lt_succ_iff.mpr (h d d.property i)⟩
  have hf : Function.Injective f := by
    intro d e hde
    ext i
    exact congrArg Fin.val (congrFun hde i)
  simpa [Fintype.card_pi] using Fintype.card_le_of_injective f hf
lemma _root_.Finsupp.card_le_of_degree_le [Fintype σ] {s : Finset (σ →₀ ℕ)} {b : ℕ}
    (h : ∀ d ∈ s, d.degree ≤ b) : s.card ≤ (b + 1) ^ Fintype.card σ := by
  simpa using Finsupp.card_le_of_apply_le (b := fun _ => b)
    (fun d hd i => (Finsupp.le_degree i d).trans (h d hd))
lemma card_support_le [Fintype σ] (p : MvPolynomial σ R) :
    p.support.card ≤ (p.totalDegree + 1) ^ Fintype.card σ :=
  Finsupp.card_le_of_degree_le fun _ => degree_le_totalDegree
end MvPolynomial
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.PolyAction.Basic ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction
variable {σ τ υ : Type*} {R S : Type*} {I J K : Type*} {d : ℕ}
section
variable [CommMonoid R] [CommMonoid S]
public def monoEval (m : σ →₀ ℕ) (x : σ → R) : R :=
  m.prod (fun i n => x i ^ n)
lemma evalVec_eq (x : σ → R) (m : Mon σ d) : evalVec d x m = monoEval m.val x :=
  rfl
lemma monoEval_prod [Fintype σ] (m : σ →₀ ℕ) (x : σ → R) :
    monoEval m x = ∏ i, (x i) ^ m i :=
  Finsupp.prod_fintype m _ (fun _ => pow_zero _)
@[simp] lemma monoEval_zero (x : σ → R) : monoEval 0 x = 1 := by
  simp [monoEval]
lemma monoEval_add (m n : σ →₀ ℕ) (x : σ → R) :
    monoEval (m + n) x = monoEval m x * monoEval n x := by
  unfold monoEval
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)
@[simp] lemma monoEval_single (i : σ) (n : ℕ) (x : σ → R) :
    monoEval (Finsupp.single i n) x = (x i) ^ n := by
  simp [monoEval]
lemma monoEval_mul (m : σ →₀ ℕ) (x y : σ → R) :
    monoEval m (x * y) = monoEval m x * monoEval m y := by
  simp [monoEval, mul_pow, Finsupp.prod, Finset.prod_mul_distrib]
lemma monoEval_mapDomain (f : σ → τ) (m : σ →₀ ℕ) (x : τ → R) :
    monoEval (Finsupp.mapDomain f m) x = monoEval m (x ∘ f) := by
  unfold monoEval
  exact Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ => pow_add _)
lemma map_monoEval {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (f : F) (m : σ →₀ ℕ) (x : σ → R) :
    f (monoEval m x) = monoEval m (fun i => f (x i)) := by
  simp [monoEval, map_finsuppProd]
end
open MvPolynomial
open scoped Matrix
variable [CommSemiring R] [CommSemiring S]
lemma monoEval_X (m : σ →₀ ℕ) :
    monoEval m X = monomial m (1 : R) := by
  rw [monomial_eq, map_one, one_mul, monoEval]
lemma bind₁_monomial_eq (f : τ → MvPolynomial σ R) (m : τ →₀ ℕ) (c : R) :
    bind₁ f (monomial m c) = C c * monoEval m f :=
  bind₁_monomial f m c
lemma bind₁_monomial_one (f : τ → MvPolynomial σ R) (m : τ →₀ ℕ) :
    bind₁ f (monomial m 1) = monoEval m f := by
  rw [bind₁_monomial_eq, map_one, one_mul]
lemma sum_monomial_coeff_on [Fintype I] (idx : I → σ →₀ ℕ)
    (hi : Function.Injective idx) (p : MvPolynomial σ R)
    (hp : ∀ m ∈ p.support, m ∈ Set.range idx) :
    ∑ i, monomial (idx i) (coeff (idx i) p) = p := by
  classical
  ext m
  by_cases hm : m ∈ Set.range idx
  · obtain ⟨i, rfl⟩ := hm
    rw [coeff_sum]
    simp [coeff_monomial, hi.eq_iff]
  · have hne (i : I) : idx i ≠ m := fun h => hm ⟨i, h⟩
    have hz : coeff m p = 0 := notMem_support_iff.mp fun h => hm (hp _ h)
    rw [coeff_sum, hz]
    exact Finset.sum_eq_zero fun i _ => by simp [coeff_monomial, hne i]
section subMat
variable (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ) (f : τ → MvPolynomial σ R)
lemma subMat_apply (i : I) (j : J) :
    subMat out inp f i j = coeff (inp j) (monoEval (out i) f) :=
  rfl
lemma map_subMat (φ : R →+* S) :
    (subMat out inp f).map φ = subMat out inp (fun i => map φ (f i)) := by
  ext i j
  rw [Matrix.map_apply, subMat_apply, ← coeff_map, map_monoEval, subMat_apply]
lemma subMat_X [DecidableEq J] (hi : Function.Injective inp) :
    subMat inp inp X = (1 : Matrix J J R) := by
  classical
  ext i j
  simp [subMat_apply, monoEval_X, coeff_monomial, hi.eq_iff, Matrix.one_apply]
public def ClosedOn : Prop :=
  ∀ i, ∀ m ∈ (monoEval (out i) f).support, m ∈ Set.range inp
lemma closedOn_X : ClosedOn (R := R) inp inp X := by
  classical
  intro i m hm
  rw [monoEval_X, mem_support_iff, coeff_monomial] at hm
  exact ⟨i, of_not_not fun h => hm (if_neg h)⟩
variable {out inp f}
lemma ClosedOn.map (h : ClosedOn out inp f) (φ : R →+* S) :
    ClosedOn out inp (fun i => map φ (f i)) := by
  intro i m hm
  rw [← map_monoEval] at hm
  exact h i m (support_map_subset _ _ hm)
lemma ClosedOn.bind (h : ClosedOn out inp f) {p : MvPolynomial τ R}
    (hp : ∀ m ∈ p.support, m ∈ Set.range out) :
    ∀ m ∈ (bind₁ f p).support, m ∈ Set.range inp := by
  intro m hm
  rw [p.as_sum, map_sum, mem_support_iff, coeff_sum] at hm
  obtain ⟨n, hn, hnm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  obtain ⟨i, rfl⟩ := hp n hn
  rw [bind₁_monomial_eq, coeff_C_mul] at hnm
  exact h i m (mem_support_iff.mpr (right_ne_zero_of_mul hnm))
lemma ClosedOn.comp (h : ClosedOn out inp f) {inp' : K → υ →₀ ℕ}
    {g : σ → MvPolynomial υ R} (hg : ClosedOn inp inp' g) :
    ClosedOn out inp' (fun i => bind₁ g (f i)) := by
  intro i
  rw [← map_monoEval]
  exact hg.bind (h i)
lemma coeff_bind₁_of_support [Fintype I] (hi : Function.Injective out)
    {p : MvPolynomial τ R} (hp : ∀ m ∈ p.support, m ∈ Set.range out)
    (f : τ → MvPolynomial σ R) (m : σ →₀ ℕ) :
    coeff m (bind₁ f p) = ∑ i, coeff (out i) p * coeff m (monoEval (out i) f) := by
  conv_lhs => rw [← sum_monomial_coeff_on out hi p hp]
  simp_rw [map_sum, coeff_sum, bind₁_monomial_eq, coeff_C_mul]
lemma coeff_vecMul_subMat [Fintype I] (hi : Function.Injective out)
    {p : MvPolynomial τ R} (hp : ∀ m ∈ p.support, m ∈ Set.range out)
    (inp : J → σ →₀ ℕ) (f : τ → MvPolynomial σ R) :
    (fun i => coeff (out i) p) ᵥ* subMat out inp f =
      fun j => coeff (inp j) (bind₁ f p) := by
  funext j
  exact (coeff_bind₁_of_support hi hp f (inp j)).symm
variable [Fintype J]
lemma ClosedOn.sum_monomial (h : ClosedOn out inp f) (hi : Function.Injective inp) (i : I) :
    ∑ j, monomial (inp j) (subMat out inp f i j) = monoEval (out i) f :=
  sum_monomial_coeff_on inp hi _ (h i)
lemma subMat_mul_apply_of_support (hi : Function.Injective inp) {i : I}
    (h : ∀ m ∈ (monoEval (out i) f).support, m ∈ Set.range inp)
    (inp' : K → υ →₀ ℕ) (g : σ → MvPolynomial υ R) (j : K) :
    (subMat out inp f * subMat inp inp' g) i j =
      subMat out inp' (fun k => bind₁ g (f k)) i j := by
  rw [subMat_apply, ← map_monoEval]
  exact (coeff_bind₁_of_support hi h g (inp' j)).symm
lemma subMat_mul_of_closed (hi : Function.Injective inp)
    (h : ClosedOn out inp f) (inp' : K → υ →₀ ℕ) (g : σ → MvPolynomial υ R) :
    subMat out inp f * subMat inp inp' g = subMat out inp' (fun k => bind₁ g (f k)) := by
  ext i j
  exact subMat_mul_apply_of_support hi (h i) inp' g j
lemma map_subMat_mulVec_monoEval (hi : Function.Injective inp)
    (h : ClosedOn out inp f) (φ : R →+* S) (x : σ → S) :
    (subMat out inp f).map φ *ᵥ (fun j => monoEval (inp j) x) =
      fun i => monoEval (out i) (fun k => eval₂Hom φ x (f k)) := by
  funext i
  rw [← map_monoEval, ← h.sum_monomial hi i, map_sum]
  simp_rw [eval₂Hom_monomial]
  rfl
lemma subMat_mulVec_monoEval (hi : Function.Injective inp)
    (h : ClosedOn out inp f) (x : σ → R) :
    subMat out inp f *ᵥ (fun j => monoEval (inp j) x) =
      fun i => monoEval (out i) (fun k => eval x (f k)) :=
  map_subMat_mulVec_monoEval hi h (.id R) x
end subMat
section affine
variable [Fintype σ] (M : Matrix τ σ R) (b : τ → R)
lemma affine_eq :
    affine M b = M.map C *ᵥ X + C ∘ b :=
  rfl
lemma eval₂Hom_affine (φ : R →+* S) (x : σ → S) (i : τ) :
    eval₂Hom φ x (affine M b i) = (M.map φ *ᵥ x + φ ∘ b) i := by
  simp [affine, Matrix.mulVec, dotProduct]
lemma eval_affine (x : σ → R) (i : τ) :
    eval x (affine M b i) = (M *ᵥ x + b) i :=
  eval₂Hom_affine M b (.id R) x i
lemma map_affine (φ : R →+* S) (i : τ) :
    map φ (affine M b i) = affine (M.map φ) (φ ∘ b) i := by
  simp [affine]
lemma bind₁_affine (g : σ → MvPolynomial υ R) (i : τ) :
    bind₁ g (affine M b i) = (M.map C *ᵥ g) i + C (b i) :=
  eval₂Hom_affine M b C g i
lemma bind₁_affine_affine [Fintype υ] (N : Matrix σ υ R) (c : σ → R) (i : τ) :
    bind₁ (affine N c) (affine M b i) =
      affine (M * N) (M *ᵥ c + b) i := by
  rw [bind₁_affine]
  simp [affine_eq, Matrix.mulVec_add, Matrix.map_mul, RingHom.map_mulVec,
    add_assoc]
lemma bind₁_affine_comp [Fintype υ] (N : Matrix σ υ R) (c : σ → R) (p : MvPolynomial τ R) :
    bind₁ (affine N c) (bind₁ (affine M b) p) =
      bind₁ (affine (M * N) (M *ᵥ c + b)) p := by
  simp_rw [bind₁_bind₁, bind₁_affine_affine]
@[simp] lemma affine_one [DecidableEq σ] :
    affine (1 : Matrix σ σ R) 0 = X := by
  funext i
  simp [affine, Matrix.one_apply]
lemma affine_diagonal [DecidableEq σ] (a : σ → R) :
    affine (Matrix.diagonal a) 0 = (C ∘ a) * X := by
  funext i
  simp [affine, Matrix.diagonal_apply, apply_ite C]
lemma monoEval_affine_diagonal [DecidableEq σ] (a : σ → R) (m : σ →₀ ℕ) :
    monoEval m (affine (Matrix.diagonal a) 0) = monomial m (monoEval m a) := by
  rw [affine_diagonal, monoEval_mul, Function.comp_def, ← map_monoEval, monoEval_X,
    C_mul_monomial, mul_one]
@[simp] lemma coeff_zero_affine (i : τ) :
    coeff 0 (affine M b i) = b i := by
  classical
  simp only [affine, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Function.comp_apply, coeff_add, coeff_sum, coeff_C_mul, coeff_X', coeff_C, if_pos rfl]
  have hz : ∀ j : σ, Finsupp.single j (1 : ℕ) ≠ 0 := fun j => by simp
  simp [hz]
@[simp] lemma coeff_single_affine (i : τ) (j : σ) :
    coeff (Finsupp.single j 1) (affine M b i) = M i j := by
  classical
  have ne : (0 : σ →₀ ℕ) ≠ Finsupp.single j (1 : ℕ) := Ne.symm (by simp)
  simp only [affine, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Function.comp_apply, coeff_add, coeff_sum, coeff_C_mul, coeff_X', coeff_C,
    if_neg ne, add_zero]
  simp [(Finsupp.single_left_injective (one_ne_zero (α := ℕ))).eq_iff]
lemma mem_support_affine (i : τ) (m : σ →₀ ℕ) :
    m ∈ (affine M b i).support ↔
      (∃ j, m = Finsupp.single j 1 ∧ M i j ≠ 0) ∨ (m = 0 ∧ b i ≠ 0) := by
  classical
  rw [mem_support_iff]
  change coeff m (affine M b i) ≠ 0 ↔ _
  constructor
  · intro h
    by_cases hz : 0 = m
    · subst m
      rw [coeff_zero_affine] at h
      exact .inr ⟨rfl, h⟩
    by_cases hs : ∃ j, Finsupp.single j 1 = m
    · obtain ⟨j, rfl⟩ := hs
      rw [coeff_single_affine] at h
      exact .inl ⟨j, rfl, h⟩
    push Not at hs
    simp only [affine, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Function.comp_apply, coeff_add, coeff_sum, coeff_C_mul, coeff_X', coeff_C,
      if_neg hz, add_zero] at h
    have hsum : ∑ j : σ, M i j * (if Finsupp.single j 1 = m then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [hs j]
    exact absurd hsum h
  · rintro (⟨j, rfl, hj⟩ | ⟨rfl, hb⟩)
    · rwa [coeff_single_affine]
    · rwa [coeff_zero_affine]
lemma totalDegree_affine_le (i : τ) :
    (affine M b i).totalDegree ≤ 1 := by
  refine totalDegree_le_iff.mpr fun m hm => ?_
  rcases (mem_support_affine ..).mp hm with ⟨j, rfl, -⟩|⟨rfl, -⟩ <;> simp
lemma totalDegree_bind₁_affine_le (p : MvPolynomial τ R) :
    (bind₁ (affine M b) p).totalDegree ≤ p.totalDegree := by
  simpa using totalDegree_bind₁_le (totalDegree_affine_le M b) p
end affine
lemma totalDegree_monoEval_le {f : τ → MvPolynomial σ R}
    (hf : ∀ i, (f i).totalDegree ≤ d) (m : τ →₀ ℕ) :
    (monoEval m f).totalDegree ≤ m.degree * d := by
  rw [← bind₁_monomial_one]
  exact (totalDegree_bind₁_le hf _).trans
    (Nat.mul_le_mul_right d (totalDegree_monomial_le _ _))
lemma totalDegree_le_iff_Mon {p : MvPolynomial σ R} :
    p.totalDegree ≤ d ↔ ∀ m ∈ p.support, m ∈ Set.range (@Mon.val σ d) := by
  rw [totalDegree_le_iff]
  constructor
  · exact fun h m hm => ⟨⟨m, h m hm⟩, rfl⟩
  · intro h m hm
    obtain ⟨j, rfl⟩ := h m hm
    exact j.le
section affMat
variable [Fintype σ] (d : ℕ) (M : Matrix τ σ R) (b : τ → R)
lemma totalDegree_monoEval_affine_le (m : τ →₀ ℕ) :
    (monoEval m (affine M b)).totalDegree ≤ m.degree := by
  simpa using totalDegree_monoEval_le (totalDegree_affine_le M b) m
lemma closedOn_affine :
    ClosedOn (@Mon.val τ d) (@Mon.val σ d) (affine M b) :=
  fun m => totalDegree_le_iff_Mon.mp ((totalDegree_monoEval_affine_le M b m.val).trans m.le)
lemma affMat_apply (m : Mon τ d) (n : Mon σ d) :
    affMat d M b m n = coeff n.val (monoEval m.val (affine M b)) :=
  rfl
@[simp] lemma affMat_one [DecidableEq σ] :
    affMat d (1 : Matrix σ σ R) 0 = 1 := by
  rw [affMat, affine_one, subMat_X _ Mon.val_injective]
lemma affMat_mul [Fintype υ] (N : Matrix σ υ R) (c : σ → R) :
    affMat d M b * affMat d N c = affMat d (M * N) (M *ᵥ c + b) := by
  unfold affMat
  rw [subMat_mul_of_closed Mon.val_injective (closedOn_affine d M b)]
  simp_rw [bind₁_affine_affine]
lemma affMat_mul_linear [Fintype υ] (N : Matrix σ υ R) :
    affMat d (M * N) 0 = affMat d M 0 * affMat d N 0 := by
  simp [affMat_mul]
lemma map_affMat (φ : R →+* S) :
    (affMat d M b).map φ = affMat d (M.map φ) (φ ∘ b) := by
  simp_rw [affMat, map_subMat, map_affine]
lemma map_affMat_linear (φ : R →+* S) :
    (affMat d M 0).map φ = affMat d (M.map φ) 0 := by
  rw [map_affMat]
  congr
  ext; simp
lemma map_affMat_apply {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (φ : F) (m : Mon τ d) (n : Mon σ d) :
    φ (affMat d M b m n) = affMat d (M.map φ) (φ ∘ b) m n :=
  congrFun (congrFun (map_affMat d M b (φ : R →+* S)) m) n
lemma affMat_diagonal [DecidableEq σ] (a : σ → R) :
    affMat d (Matrix.diagonal a) 0 = Matrix.diagonal (evalVec d a) := by
  ext m n
  simp [affMat_apply, monoEval_affine_diagonal, coeff_monomial, Matrix.diagonal_apply,
    evalVec_eq, Mon.val_injective.eq_iff]
lemma affMat_mulVec_evalVec (x : σ → R) :
    affMat d M b *ᵥ evalVec d x = evalVec d (M *ᵥ x + b) := by
  have h := subMat_mulVec_monoEval Mon.val_injective (closedOn_affine d M b) x
  simp_rw [eval_affine] at h
  exact h
lemma affMat_mulVec_evalVec_linear (x : σ → R) :
    affMat d M 0 *ᵥ evalVec d x = evalVec d (M *ᵥ x) := by
  rw [affMat_mulVec_evalVec, add_zero]
lemma fromCoeffs_affMat (m : Mon τ d) :
    fromCoeffs (affMat d M b m) = monoEval m.val (affine M b) :=
  (closedOn_affine d M b).sum_monomial Mon.val_injective m
variable {d} [Finite τ]
lemma coeffVec_bind₁_affine {p : MvPolynomial τ R} (hp : p.totalDegree ≤ d) :
    coeffVec d (bind₁ (affine M b) p) = coeffVec d p ᵥ* affMat d M b :=
  (coeff_vecMul_subMat Mon.val_injective (totalDegree_le_iff_Mon.mp hp) _ _).symm
lemma bind₁_affine_fromCoeffs (c : Mon τ d → R) :
    bind₁ (affine M b) (fromCoeffs c) = fromCoeffs (c ᵥ* affMat d M b) := by
  apply coeffVec_ext ((totalDegree_bind₁_affine_le M b _).trans (totalDegree_fromCoeffs c))
    (totalDegree_fromCoeffs _)
  rw [coeffVec_bind₁_affine M b (totalDegree_fromCoeffs c),
    coeffVec_fromCoeffs, coeffVec_fromCoeffs]
end affMat
section Weight
lemma mem_support_monoEval_rel
    (r : (τ →₀ ℕ) → (σ →₀ ℕ) → Prop)
    (h0 : r 0 0)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    {f : τ → MvPolynomial σ R}
    (hf : ∀ i, ∀ n ∈ (f i).support, r (Finsupp.single i 1) n)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ} (h : n ∈ (monoEval m f).support) :
    r m n := by
  rw [← bind₁_monomial_one] at h
  obtain ⟨k, hk, hk'⟩ := mem_support_bind₁_rel r h0 hadd hf h
  rwa [← eq_of_mem_support_monomial hk]
variable [Fintype σ] {M : Matrix τ σ R} {b : τ → R}
lemma mem_support_monoEval_affine_rel
    (r : (τ →₀ ℕ) → (σ →₀ ℕ) → Prop)
    (h0 : r 0 0)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    (hM : ∀ i j, M i j ≠ 0 → r (Finsupp.single i 1) (Finsupp.single j 1))
    (hb : ∀ i, b i ≠ 0 → r (Finsupp.single i 1) 0)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ} (h : n ∈ (monoEval m (affine M b)).support) :
    r m n := by
  refine mem_support_monoEval_rel r h0 hadd (fun i k hk => ?_) h
  rcases (mem_support_affine ..).mp hk with ⟨j, rfl, hj⟩|⟨rfl, h⟩
  · exact hM i j hj
  · exact hb i h
variable {W : Type*} [AddCommMonoid W] (w : τ → W) (v : σ → W)
lemma weight_eq_of_mem_support_monoEval_affine
    (hM : ∀ i j, M i j ≠ 0 → v j = w i)
    (hb : ∀ i, b i ≠ 0 → 0 = w i)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ}
    (h : n ∈ (monoEval m (affine M b)).support) :
    Finsupp.weight v n = Finsupp.weight w m :=
  mem_support_monoEval_affine_rel (fun m n => Finsupp.weight v n = Finsupp.weight w m)
    (by simp) (fun h h' => by rw [map_add, map_add]; exact congrArg₂ (· + ·) h h')
    (fun i j h => by simpa [Finsupp.weight_single] using hM i j h)
    (fun i h => by simpa [Finsupp.weight_single] using hb i h) h
lemma weight_eq_of_affMat
    (hM : ∀ i j, M i j ≠ 0 → v j = w i)
    (hb : ∀ i, b i ≠ 0 → 0 = w i)
    {m : Mon τ d} {n : Mon σ d} (h : affMat d M b m n ≠ 0) :
    Finsupp.weight v n.val = Finsupp.weight w m.val :=
  weight_eq_of_mem_support_monoEval_affine w v hM hb (mem_support_iff.mpr h)
variable [Preorder W] [IsOrderedAddMonoid W]
lemma weight_le_of_mem_support_monoEval_affine
    (hM : ∀ i j, M i j ≠ 0 → v j ≤ w i)
    (hb : ∀ i, b i ≠ 0 → 0 ≤ w i)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ}
    (h : n ∈ (monoEval m (affine M b)).support) :
    Finsupp.weight v n ≤ Finsupp.weight w m :=
  mem_support_monoEval_affine_rel (fun m n => Finsupp.weight v n ≤ Finsupp.weight w m)
    (by simp) (fun h h' => by rw [map_add, map_add]; exact add_le_add h h')
    (fun i j h => by simpa [Finsupp.weight_single] using hM i j h)
    (fun i h => by simpa [Finsupp.weight_single] using hb i h) h
lemma weight_le_of_affMat
    (hM : ∀ i j, M i j ≠ 0 → v j ≤ w i)
    (hb : ∀ i, b i ≠ 0 → 0 ≤ w i)
    {m : Mon τ d} {n : Mon σ d} (h : affMat d M b m n ≠ 0) :
    Finsupp.weight v n.val ≤ Finsupp.weight w m.val :=
  weight_le_of_mem_support_monoEval_affine w v hM hb (mem_support_iff.mpr h)
lemma weight_ge_of_mem_support_monoEval_affine
    (hM : ∀ i j, M i j ≠ 0 → v j ≥ w i)
    (hb : ∀ i, b i ≠ 0 → 0 ≥ w i)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ}
    (h : n ∈ (monoEval m (affine M b)).support) :
    Finsupp.weight v n ≥ Finsupp.weight w m :=
  weight_le_of_mem_support_monoEval_affine (W := Wᵒᵈ) w v hM hb h
lemma weight_ge_of_affMat
    (hM : ∀ i j, M i j ≠ 0 → v j ≥ w i)
    (hb : ∀ i, b i ≠ 0 → 0 ≥ w i)
    {m : Mon τ d} {n : Mon σ d} (h : affMat d M b m n ≠ 0) :
    Finsupp.weight v n.val ≥ Finsupp.weight w m.val :=
  weight_ge_of_mem_support_monoEval_affine w v hM hb (mem_support_iff.mpr h)
lemma degree_le_of_affMat {m : Mon τ d} {n : Mon σ d}
    (h : affMat d M b m n ≠ 0) : n.val.degree ≤ m.val.degree := by
  simp only [Finsupp.degree_eq_weight_one]
  exact weight_le_of_affMat _ _ (by simp) (by simp) h
lemma degree_eq_of_affMat {m : Mon τ d} {n : Mon σ d}
    (h : affMat d M 0 m n ≠ 0) : n.val.degree = m.val.degree := by
  simp only [Finsupp.degree_eq_weight_one]
  exact weight_eq_of_affMat _ _ (by simp) (by simp) h
end Weight
end OAI.NumberTheory.Transcendence.PolyAction
namespace OAI.NumberTheory.Transcendence.AGL
open Matrix PolyAction
variable {ι R S : Type*} [DecidableEq ι] [Fintype ι] [CommRing R] [CommRing S]
variable (d : ℕ)
public def sym : AGL ι R →* GL (Mon ι d) R :=
  MonoidHom.toHomUnits {
    toFun := fun g => affMat d g.lin.val g.offset
    map_one' := affMat_one d
    map_mul' := fun g h => (affMat_mul d g.lin.val g.offset h.lin.val h.offset).symm
  }
lemma val_sym (g : AGL ι R) :
    (sym d g).val = affMat d g.lin.val g.offset := rfl
lemma map_sym (φ : R →+* S) (g : AGL ι R) :
    GeneralLinearGroup.map φ (sym d g) = sym d (map φ g) :=
  Units.ext (map_affMat d g.lin.val g.offset φ)
lemma map_val_sym (φ : R →+* S) (g : AGL ι R) :
    (sym d g).val.map φ = (sym d (map φ g)).val :=
  map_affMat d g.lin.val g.offset φ
lemma sym_mulVec_evalVec (g : AGL ι R) (x : ι → R) :
    (sym d g).val *ᵥ evalVec d x = evalVec d (g.act x) :=
  affMat_mulVec_evalVec d g.lin.val g.offset x
open MvPolynomial (aeval X)
variable (ι) in
public def symPoly (d : ℕ) : Matrix (Mon ι d) (Mon ι d) (MvPolynomial (Coord ι) ℤ) :=
  affMat d (.of fun i j => X (.lin i j)) (fun i => X (.offset i))
lemma aeval_symPoly (g : AGL ι R) (m n : Mon ι d) :
    aeval g.coord (symPoly ι d m n) = (sym d g).val m n := by
  simp only [symPoly, map_affMat_apply, val_sym]
  congr 1 <;> ext <;> simp
lemma map_symPoly (g : AGL ι R) :
    (symPoly ι d).map (aeval g.coord) = (sym d g).val :=
  Matrix.ext (aeval_symPoly d g)
variable (ι) in
public def symInvPoly (d : ℕ) : Matrix (Mon ι d) (Mon ι d) (MvPolynomial (Coord ι) ℤ) :=
  affMat d (.of fun i j => X (.linInv i j)) (fun i => X (.offsetInv i))
lemma aeval_symInvPoly (g : AGL ι R) (m n : Mon ι d) :
    aeval g.coord (symInvPoly ι d m n) = (sym d g⁻¹).val m n := by
  simp only [symInvPoly, map_affMat_apply, val_sym]
  congr 1 <;> ext <;> simp
lemma map_symInvPoly (g : AGL ι R) :
    (symInvPoly ι d).map (aeval g.coord) = (sym d g⁻¹).val :=
  Matrix.ext (aeval_symInvPoly d g)
end OAI.NumberTheory.Transcendence.AGL
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RSys.Matrix ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
open scoped Kronecker TensorProduct
public structure FI where
  α : Type
  [dec : DecidableEq α]
  [fin : Fintype α]
public instance _mtInst_102 : (self : OAI.NumberTheory.Transcendence.Groups.FI) → DecidableEq.{1} self.α := @_root_.OAI.NumberTheory.Transcendence.Groups.FI.dec
public instance _mtInst_103 : (self : OAI.NumberTheory.Transcendence.Groups.FI) → Fintype.{0} self.α := @_root_.OAI.NumberTheory.Transcendence.Groups.FI.fin
public instance : CoeSort FI Type := ⟨FI.α⟩
public abbrev FI.of (n : Type) [DecidableEq n] [Fintype n] : FI := ⟨n⟩
public inductive TensorExpr
  | x
  | one
  | plus (e f : TensorExpr)
  | tens (e f : TensorExpr)
  | dual (e : TensorExpr)
namespace TensorExpr
public abbrev idxFI (e : TensorExpr) (n : FI) : FI :=
  TensorExpr.rec (motive := fun _ => FI) n (.of Unit)
    (fun _ _ i j => .of (i ⊕ j)) (fun _ _ i j => .of (i × j)) (fun _ i => i) e
public abbrev idx (e : TensorExpr) (n : Type) [DecidableEq n] [Fintype n] : Type :=
  e.idxFI (.of n)
end TensorExpr
section linear
variable {m n R S : Type*} [CommRing R] [CommRing S]
variable [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
public def glSum : GL m R × GL n R →* GL (m ⊕ n) R :=
  MonoidHom.toHomUnits
    { toFun := fun x ↦ fromBlocks x.1.val 0 0 x.2.val
      map_one' := fromBlocks_one
      map_mul' := fun x y ↦ by simp [fromBlocks_multiply] }
@[simp]
lemma glSum_val (x : GL m R × GL n R) :
    (glSum x).val = fromBlocks x.1.val 0 0 x.2.val := rfl
@[simp]
lemma glSum_inv_val (x : GL m R × GL n R) :
    ((glSum x)⁻¹).val = fromBlocks (x.1⁻¹).val 0 0 (x.2⁻¹).val := rfl
lemma glSum_injective : Function.Injective (glSum (m := m) (n := n) (R := R)) := by
  intro x y h
  rw [Units.ext_iff, glSum_val, glSum_val, fromBlocks_inj] at h
  exact Prod.ext (Units.ext h.1) (Units.ext h.2.2.2)
public def glTens : GL m R × GL n R →* GL (m × n) R where
  toFun x := x.1.kronecker x.2
  map_one' := Units.ext one_kronecker_one
  map_mul' x y := Units.ext (mul_kronecker_mul x.1.val y.1.val x.2.val y.2.val)
@[simp]
lemma glTens_val (x : GL m R × GL n R) :
    (glTens x).val = x.1.val ⊗ₖ x.2.val := rfl
@[simp]
lemma glTens_inv_val (x : GL m R × GL n R) :
    ((glTens x)⁻¹).val = (x.1⁻¹).val ⊗ₖ (x.2⁻¹).val := rfl
public def glDual : GL n R →* GL n R :=
  MonoidHom.toHomUnits
    { toFun := fun x ↦ (x⁻¹).valᵀ
      map_one' := transpose_one
      map_mul' := fun x y ↦ (transpose_mul (y⁻¹).val (x⁻¹).val) }
@[simp]
lemma glDual_val (x : GL n R) : (glDual x).val = (x⁻¹).valᵀ := rfl
@[simp]
lemma glDual_inv_val (x : GL n R) : ((glDual x)⁻¹).val = x.valᵀ := rfl
@[simp]
lemma glDual_glDual (x : GL n R) : glDual (glDual x) = x := rfl
public def glReindex (e : m ≃ n) : GL m R ≃* GL n R :=
  Units.mapEquiv (reindexRingEquiv R e).toMulEquiv
@[simp]
lemma glReindex_symm (e : m ≃ n) : (glReindex (R := R) e).symm = glReindex e.symm := rfl
@[simp]
lemma glReindex_val (e : m ≃ n) (x : GL m R) :
    (glReindex e x).val = reindex e e x.val := rfl
@[simp]
lemma glReindex_inv_val (e : m ≃ n) (x : GL m R) :
    ((glReindex e x)⁻¹).val = reindex e e (x⁻¹).val := rfl
lemma map_glSum (σ : R →+* S) (x : GL m R) (y : GL n R) :
    GeneralLinearGroup.map σ (glSum (x, y)) =
      glSum (GeneralLinearGroup.map σ x, GeneralLinearGroup.map σ y) := by
  ext i j
  cases i <;> cases j <;> first | rfl | exact map_zero σ
lemma map_glTens (σ : R →+* S) (x : GL m R) (y : GL n R) :
    GeneralLinearGroup.map σ (glTens (x, y)) =
      glTens (GeneralLinearGroup.map σ x, GeneralLinearGroup.map σ y) := by
  ext i j
  exact map_mul σ _ _
lemma map_glDual (σ : R →+* S) (x : GL n R) :
    GeneralLinearGroup.map σ (glDual x) = glDual (GeneralLinearGroup.map σ x) :=
  rfl
lemma map_glReindex (σ : R →+* S) (e : m ≃ n) (x : GL m R) :
    GeneralLinearGroup.map σ (glReindex e x) = glReindex e (GeneralLinearGroup.map σ x) :=
  rfl
public def glLinear : GL n R ≃* ((n → R) ≃ₗ[R] (n → R)) :=
  GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv ..)
lemma glLinear_apply (x : GL n R) (v : n → R) :
    glLinear x v = x.val *ᵥ v := rfl
lemma glLinear_eq_smul (x : GL n R) (v : n → R) :
    glLinear x v = x • v := rfl
lemma glLinear_toLinearMap (x : GL n R) :
    (glLinear x).toLinearMap = x.val.toLin' := rfl
lemma glLinear_symm_val (e : (n → R) ≃ₗ[R] (n → R)) :
    (glLinear.symm e).val = LinearMap.toMatrix' e.toLinearMap := rfl
@[simp]
lemma glLinear_symm_mulVec (e : (n → R) ≃ₗ[R] (n → R)) (v : n → R) :
    (glLinear.symm e).val *ᵥ v = e v :=
  congrArg (fun e => DFunLike.coe e v) (glLinear.apply_symm_apply e)
end linear
namespace TensorExpr
variable {n : Type} [DecidableEq n] [Fintype n] {R S : Type*} [CommRing R] [CommRing S]
public def eval (e : TensorExpr) : GL n R →* GL (e.idx n) R :=
  TensorExpr.rec (motive := fun e => GL n R →* GL (e.idx n) R)
    (.id _) 1 (fun _ _ g h => glSum.comp (g.prod h)) (fun _ _ g h => glTens.comp (g.prod h))
    (fun _ g => glDual.comp g) e
lemma eval_x (g : GL n R) : x.eval g = g := rfl
lemma eval_one (g : GL n R) : one.eval g = 1 := rfl
lemma eval_plus (e f : TensorExpr) (g : GL n R) :
    (plus e f).eval g = glSum (e.eval g, f.eval g) := rfl
lemma eval_tens (e f : TensorExpr) (g : GL n R) :
    (tens e f).eval g = glTens (e.eval g, f.eval g) := rfl
lemma eval_dual (e : TensorExpr) (g : GL n R) : e.dual.eval g = glDual (e.eval g) := rfl
lemma map_eval (σ : R →+* S) (e : TensorExpr) (g : GL n R) :
    GeneralLinearGroup.map σ (e.eval g) = e.eval (GeneralLinearGroup.map σ g) := by
  induction e with
  | x => rfl
  | one => exact map_one (GeneralLinearGroup.map σ)
  | plus _ _ ih jh => rw [eval_plus, eval_plus, map_glSum, ih, jh]
  | tens _ _ ih jh => rw [eval_tens, eval_tens, map_glTens, ih, jh]
  | dual _ ih => rw [eval_dual, eval_dual, map_glDual, ih]
end TensorExpr
variable {m n m' n' R : Type*} [CommRing R]
section sum
variable (m n R) in
public def vecSumEquiv : ((m → R) × (n → R)) ≃ₗ[R] (m ⊕ n → R) :=
  (LinearEquiv.sumArrowLequivProdArrow ..).symm
@[simp]
lemma vecSumEquiv_apply (p : (m → R) × (n → R)) :
    vecSumEquiv m n R p = Sum.elim p.1 p.2 := rfl
@[simp]
lemma vecSumEquiv_symm_apply (v : m ⊕ n → R) :
    (vecSumEquiv m n R).symm v = (v ∘ Sum.inl, v ∘ Sum.inr) := rfl
variable [Fintype m] [Fintype n]
lemma fromBlocks_mulVec_sumElim
    (A : Matrix m' m R) (B : Matrix m' n R) (C : Matrix n' m R) (D : Matrix n' n R)
    (x : m → R) (y : n → R) :
    fromBlocks A B C D *ᵥ Sum.elim x y =
      Sum.elim (A *ᵥ x + B *ᵥ y) (C *ᵥ x + D *ᵥ y) :=
  fromBlocks_mulVec ..
lemma fromBlocks_mulVec_sumElim_diag
    (A : Matrix m' m R) (D : Matrix n' n R) (x : m → R) (y : n → R) :
    fromBlocks A 0 0 D *ᵥ Sum.elim x y = Sum.elim (A *ᵥ x) (D *ᵥ y) := by
  rw [fromBlocks_mulVec_sumElim, zero_mulVec, zero_mulVec, add_zero, zero_add]
lemma fromBlocks_mulVec_vecSumEquiv
    (A : Matrix m' m R) (D : Matrix n' n R) (p : (m → R) × (n → R)) :
    fromBlocks A 0 0 D *ᵥ vecSumEquiv m n R p =
      vecSumEquiv m' n' R ((A.mulVecLin.prodMap D.mulVecLin) p) :=
  fromBlocks_mulVec_sumElim_diag ..
end sum
section tensor
public def vecTensor : (m → R) →ₗ[R] (n → R) →ₗ[R] (m × n → R) :=
  LinearMap.mk₂ R (fun x y i => x i.1 * y i.2)
    (fun _ _ _ => funext fun _ => add_mul ..) (fun _ _ _ => funext fun _ => mul_assoc ..)
    (fun _ _ _ => funext fun _ => mul_add ..) (fun _ _ _ => funext fun _ => mul_left_comm ..)
@[simp]
lemma vecTensor_apply (x : m → R) (y : n → R) (i : m × n) :
    vecTensor x y i = x i.1 * y i.2 := rfl
lemma vecTensor_add_left (x x' : m → R) (y : n → R) :
    vecTensor (x + x') y = vecTensor x y + vecTensor x' y := by
  rw [map_add, LinearMap.add_apply]
lemma vecTensor_smul_left (r : R) (x : m → R) (y : n → R) :
    vecTensor (r • x) y = r • vecTensor x y := by
  rw [map_smul, LinearMap.smul_apply]
lemma vecTensor_single_single [DecidableEq m] [DecidableEq n]
    (i : m) (j : n) (a b : R) :
    vecTensor (Pi.single i a) (Pi.single j b) = Pi.single (i, j) (a * b) := by
  funext ⟨k, l⟩
  by_cases h : l = j <;> simp [Pi.single_apply, h, ite_mul]
section equivalence
variable [Finite m] [Finite n]
variable (m n R) in
public def vecTensorEquiv : (m → R) ⊗[R] (n → R) ≃ₗ[R] (m × n → R) :=
  ((Pi.basisFun R m).tensorProduct (Pi.basisFun R n)).equivFun
@[simp]
lemma vecTensorEquiv_tmul (x : m → R) (y : n → R) :
    vecTensorEquiv m n R (x ⊗ₜ[R] y) = vecTensor x y := by
  funext ⟨i, j⟩
  rw [vecTensorEquiv, Module.Basis.equivFun_apply, Module.Basis.tensorProduct_repr_tmul_apply,
    Pi.basisFun_repr, Pi.basisFun_repr]
  exact _root_.mul_comm ..
@[simp]
lemma vecTensorEquiv_symm_vecTensor (x : m → R) (y : n → R) :
    (vecTensorEquiv m n R).symm (vecTensor x y) = x ⊗ₜ[R] y := by
  rw [← vecTensorEquiv_tmul, LinearEquiv.symm_apply_apply]
lemma vecTensor_induction {motive : (m × n → R) → Prop} (v : m × n → R)
    (tmul : ∀ x y, motive (vecTensor x y))
    (add : ∀ u v, motive u → motive v → motive (u + v)) : motive v := by
  obtain ⟨t, rfl⟩ := (vecTensorEquiv m n R).surjective v
  induction t with
  | zero => rw [map_zero]; simpa [vecTensor] using tmul 0 0
  | tmul x y => rw [vecTensorEquiv_tmul]; exact tmul ..
  | add x y ih jh => rw [map_add]; exact add _ _ ih jh
end equivalence
variable [Fintype m] [Fintype n]
lemma dotProduct_vecTensor_vecTensor (x : m → R) (y : n → R) (x' : m → R) (y' : n → R) :
    vecTensor x y ⬝ᵥ vecTensor x' y' = (x ⬝ᵥ x') * (y ⬝ᵥ y') := by
  unfold dotProduct
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..
lemma kronecker_mulVec_vecTensor
    (A : Matrix m' m R) (B : Matrix n' n R) (x : m → R) (y : n → R) :
    (A ⊗ₖ B) *ᵥ vecTensor x y = vecTensor (A *ᵥ x) (B *ᵥ y) := by
  funext i
  exact dotProduct_vecTensor_vecTensor (A i.1) (B i.2) x y
lemma kronecker_mulVec_vecTensorEquiv [Finite m'] [Finite n']
    (A : Matrix m' m R) (B : Matrix n' n R) (t : (m → R) ⊗[R] (n → R)) :
    (A ⊗ₖ B) *ᵥ vecTensorEquiv m n R t =
      vecTensorEquiv m' n' R (TensorProduct.map A.mulVecLin B.mulVecLin t) := by
  induction t with
  | zero => simp
  | tmul x y =>
    rw [vecTensorEquiv_tmul, TensorProduct.map_tmul, vecTensorEquiv_tmul]
    exact kronecker_mulVec_vecTensor ..
  | add x y ih jh => rw [map_add, mulVec_add, map_add, map_add, ih, jh]
end tensor
section dual
variable [Fintype m] [Fintype n]
lemma transpose_mulVec_dotProduct (A : Matrix m n R) (x : m → R) (y : n → R) :
    (Aᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (A *ᵥ y) := by
  rw [mulVec_transpose, dotProduct_mulVec]
variable [DecidableEq m] [DecidableEq n]
lemma dotProductEquiv_transpose_mulVec (A : Matrix m n R) (x : m → R) :
    dotProductEquiv R n (Aᵀ *ᵥ x) =
      A.mulVecLin.dualMap (dotProductEquiv R m x) :=
  LinearMap.ext fun _ => transpose_mulVec_dotProduct ..
lemma dotProduct_glDual_mulVec (g : GL n R) (x y : n → R) :
    ((glDual g).val *ᵥ x) ⬝ᵥ (g.val *ᵥ y) = x ⬝ᵥ y := by
  rw [glDual_val, transpose_mulVec_dotProduct, mulVec_mulVec, Units.inv_mul, one_mulVec]
end dual
end OAI.NumberTheory.Transcendence.Groups
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RSys.Block ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
variable {ι : Type*} {d : ι → Type*}
variable [DecidableEq ι] [Fintype ι] [∀ i, DecidableEq (d i)] [∀ i, Fintype (d i)]
variable {R S : Type*} [CommRing R] [CommRing S]
public def glBlock : (∀ i, GL (d i) R) →* GL (Σ i, d i) R :=
  MonoidHom.toHomUnits
    { toFun := fun x => blockDiagonal' fun i => (x i).val
      map_one' := blockDiagonal'_one
      map_mul' := fun _ _ => blockDiagonal'_mul _ _ }
@[simp]
lemma glBlock_val (x : ∀ i, GL (d i) R) :
    (glBlock x).val = blockDiagonal' fun i => (x i).val := rfl
@[simp]
lemma glBlock_inv_val (x : ∀ i, GL (d i) R) :
    ((glBlock x)⁻¹).val = blockDiagonal' fun i => (x i)⁻¹.val := rfl
lemma glBlock_injective : Function.Injective (glBlock (d := d) (R := R)) := by
  intro x y h
  rw [Units.ext_iff, glBlock_val, glBlock_val, blockDiagonal'_inj] at h
  exact funext fun i => Units.ext (congrFun h i)
lemma map_glBlock (σ : R →+* S) (x : ∀ i, GL (d i) R) :
    GeneralLinearGroup.map σ (glBlock x) =
      glBlock (fun i => GeneralLinearGroup.map σ (x i)) :=
  Units.ext (blockDiagonal'_map (fun i => (x i).val) σ (map_zero σ))
section Continuous
variable {m n : Type*} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
variable [TopologicalSpace R]
lemma continuous_glBlock :
    Continuous (glBlock (d := d) (R := R)) :=
  Units.continuous_iff.mpr
    ⟨(continuous_pi fun i => Units.continuous_val.comp (continuous_apply i)).matrix_blockDiagonal',
     (continuous_pi fun i => Units.continuous_coe_inv.comp (continuous_apply i)).matrix_blockDiagonal'⟩
lemma continuous_glSum :
    Continuous (glSum (m := m) (n := n) (R := R)) :=
  Units.continuous_iff.mpr
    ⟨(Units.continuous_val.comp continuous_fst).matrix_fromBlocks
      continuous_const continuous_const (Units.continuous_val.comp continuous_snd),
     (Units.continuous_coe_inv.comp continuous_fst).matrix_fromBlocks
      continuous_const continuous_const (Units.continuous_coe_inv.comp continuous_snd)⟩
lemma continuous_glReindex (e : m ≃ n) :
    Continuous (glReindex (R := R) e) :=
  Units.continuous_iff.mpr
    ⟨Units.continuous_val.matrix_reindex _ _, Units.continuous_coe_inv.matrix_reindex _ _⟩
lemma continuous_glDual :
    Continuous (glDual (n := n) (R := R)) :=
  Units.continuous_iff.mpr
    ⟨Units.continuous_coe_inv.matrix_transpose, Units.continuous_val.matrix_transpose⟩
lemma continuous_glTens [ContinuousMul R] :
    Continuous (glTens (m := m) (n := n) (R := R)) :=
  Units.continuous_iff.mpr
    ⟨continuous_matrix fun i j =>
      ((Units.continuous_val.comp continuous_fst).matrix_elem i.1 j.1).mul
        ((Units.continuous_val.comp continuous_snd).matrix_elem i.2 j.2),
     continuous_matrix fun i j =>
      ((Units.continuous_coe_inv.comp continuous_fst).matrix_elem i.1 j.1).mul
        ((Units.continuous_coe_inv.comp continuous_snd).matrix_elem i.2 j.2)⟩
end Continuous
section Split
public def blockSplit (d : ι → Type*) (i : ι) :
    (Σ j : ι, d j) ≃ d i ⊕ (Σ j : {j // j ≠ i}, d j) where
  toFun
    | ⟨j, k⟩ => if h : j = i then .inl (h ▸ k) else .inr ⟨⟨j, h⟩, k⟩
  invFun := Sum.elim (fun k => ⟨i, k⟩) (fun ⟨j, k⟩ => ⟨j, k⟩)
  left_inv := by
    rintro ⟨j, k⟩
    dsimp
    split_ifs with h
    · subst j; rfl
    · rfl
  right_inv := by
    rintro (k | ⟨⟨j, h⟩, k⟩) <;> simp_all
lemma glBlock_split (x : ∀ i, GL (d i) R) (i : ι) :
    glReindex (blockSplit d i) (glBlock x) =
      glSum (x i, glBlock (fun j : {j // j ≠ i} => x j)) := by
  apply Units.ext
  apply Matrix.ext
  rintro (k | ⟨j, k⟩) (l | ⟨j', l⟩)
  · exact blockDiagonal'_apply_eq (fun j => (x j).val) _ _ _
  · exact blockDiagonal'_apply_ne (fun j => (x j).val) _ _ j'.2.symm
  · exact blockDiagonal'_apply_ne (fun j => (x j).val) _ _ j.2
  · change blockDiagonal' (fun a => (x a).val) ⟨j, k⟩ ⟨j', l⟩ =
      blockDiagonal' (fun a : {j // j ≠ i} => (x a).val) ⟨j, k⟩ ⟨j', l⟩
    rcases eq_or_ne j j' with h|h
    · subst j'
      rw [blockDiagonal'_apply_eq, blockDiagonal'_apply_eq]
    · rw [blockDiagonal'_apply_ne _ _ _ (fun e => h (Subtype.ext e)),
          blockDiagonal'_apply_ne _ _ _ h]
end Split
section Copies
variable (J : Type*) [DecidableEq J] [Fintype J]
public def glCopies : GL ι R →* GL (J × ι) R :=
  glTens.comp (MonoidHom.inr _ _)
lemma glCopies_val (x : GL ι R) :
    (glCopies J x).val = kronecker 1 x.val := rfl
lemma glCopies_val_apply (x : GL ι R) (ij kl : J × ι) :
    (glCopies J x).val ij kl = if ij.1 = kl.1 then x.val ij.2 kl.2 else 0 := by
  simp [glCopies_val, one_apply]
lemma map_glCopies (σ : R →+* S) (x : GL ι R) :
    GeneralLinearGroup.map σ (glCopies J x) =
      glCopies J (GeneralLinearGroup.map σ x) := by
  simpa [glCopies] using map_glTens σ (1 : GL J R) x
lemma glCopies_mulVec (x : GL ι R) (v : J × ι → R) (j : J) (i : ι) :
    ((glCopies J x).val *ᵥ v) (j, i) = (x.val *ᵥ (fun k => v (j, k))) i := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, glCopies_val_apply, ite_mul]
lemma glCopies_eq_block (x : GL ι R) :
    glCopies J x = glReindex (Equiv.sigmaEquivProd J ι)
      (glBlock (fun _ : J => x)) := by
  apply Units.ext
  ext ⟨j, i⟩ ⟨l, k⟩
  rw [glCopies_val_apply, glReindex_val, glBlock_val]
  change (if j = l then _ else _) =
    blockDiagonal' (fun _ : J => x.val) ⟨j, i⟩ ⟨l, k⟩
  split_ifs with h
  · subst l; rw [blockDiagonal'_apply_eq]
  · rw [blockDiagonal'_apply_ne _ _ _ h]
lemma continuous_glCopies [TopologicalSpace R] :
    Continuous (glCopies J (ι := ι) (R := R)) := by
  simp_rw [show ⇑(glCopies J (ι := ι) (R := R)) = _ from
    funext (glCopies_eq_block (R := R) (ι := ι) J)]
  exact (continuous_glReindex _).comp
    (continuous_glBlock.comp (continuous_pi fun _ => continuous_id))
end Copies
end OAI.NumberTheory.Transcendence.Groups
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.LoopD.Rep ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.LoopD
open Matrix Groups PolyAction
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {R S : Type*} [CommRing R] [CommRing S] (d : ℕ)
public def rep : AGL ι R →* GL (Mon ι d) R :=
  glDual.comp (AGL.sym d)
public def lin : GL ι R →* GL (Mon ι d) R :=
  (rep d).comp AGL.linear
public def rho : GL ι R →* GL (Mon (ι × ι) d) R :=
  (lin d).comp (glCopies ι)
lemma lin_eq (g : GL ι R) : lin d g = rep d (AGL.linear g) := rfl
lemma rho_eq (g : GL ι R) : rho d g = lin d (glCopies ι g) := rfl
lemma val_rep (g : AGL ι R) :
    (rep d g).val = (AGL.sym d g⁻¹).valᵀ := by
  rw [map_inv]; rfl
lemma val_lin (g : GL ι R) :
    (lin d g).val = (affMat d g⁻¹.val 0)ᵀ := by
  rw [lin_eq, val_rep, ← map_inv]
  rfl
lemma val_rho (g : GL ι R) :
    (rho d g).val = (affMat d (glCopies ι g⁻¹).val 0)ᵀ := by
  rw [rho_eq, val_lin, map_inv]
lemma map_rep (σ : R →+* S) (g : AGL ι R) :
    GeneralLinearGroup.map σ (rep d g) = rep d (AGL.map σ g) := by
  simp only [rep, MonoidHom.comp_apply, map_glDual, AGL.map_sym]
lemma map_lin (σ : R →+* S) (g : GL ι R) :
    GeneralLinearGroup.map σ (lin d g) = lin d (GeneralLinearGroup.map σ g) := by
  rw [lin_eq, lin_eq, map_rep, AGL.map_linear]
lemma map_rho (σ : R →+* S) (g : GL ι R) :
    GeneralLinearGroup.map σ (rho d g) = rho d (GeneralLinearGroup.map σ g) := by
  rw [rho_eq, rho_eq, map_lin, map_glCopies]
omit [Fintype ι] in
lemma evalVec_zero :
    evalVec d (0 : ι → R) = Pi.single 0 1 := by
  funext m
  by_cases h : m = 0
  · simp [h]
  have hm : m.val.degree ≠ 0 := fun e => h (Mon.ext ((Finsupp.degree_eq_zero_iff _).mp e))
  rw [Pi.single_apply, if_neg h]
  simpa only [zero_smul, zero_pow hm, zero_mul] using evalVec_smul (0 : R) 0 m
lemma rep_read (g : AGL ι R) :
    (rep d g).val 0 = evalVec d g⁻¹.offset := by
  rw [val_rep]
  have h := AGL.sym_mulVec_evalVec d g⁻¹ 0
  rw [evalVec_zero, mulVec_single_one, AGL.act_zero] at h
  exact h
lemma rep_shift_read (x : ι → R) :
    (rep d (AGL.shift (-x))).val 0 = evalVec d x := by
  rw [rep_read, AGL.shift_neg, inv_inv, AGL.offset_shift]
lemma lin_reader (g : GL ι R) (v : Mon ι d → R) :
    ((lin d g).val *ᵥ v) 0 = v 0 := by
  change (rep d (AGL.linear g)).val 0 ⬝ᵥ v = _
  rw [rep_read, ← map_inv, AGL.offset_linear, evalVec_zero, single_dotProduct, one_mul]
open MvPolynomial (bind₁)
lemma rep_mulVec_coeffVec (g : AGL ι R) {p : MvPolynomial ι R}
    (hp : p.totalDegree ≤ d) :
    (rep d g).val *ᵥ coeffVec d p =
      coeffVec d (bind₁ (affine g⁻¹.lin.val g⁻¹.offset) p) := by
  rw [val_rep, AGL.val_sym, mulVec_transpose, coeffVec_bind₁_affine _ _ hp]
lemma rho_mulVec_coeffVec (g : GL ι R) {p : MvPolynomial (ι × ι) R}
    (hp : p.totalDegree ≤ d) :
    (rho d g).val *ᵥ coeffVec d p =
      coeffVec d (bind₁ (affine (glCopies ι g⁻¹).val 0) p) := by
  rw [val_rho, mulVec_transpose, coeffVec_bind₁_affine _ _ hp]
end OAI.NumberTheory.Transcendence.LoopD
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Often ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open MeasureTheory
namespace Often
scoped instance measurableSpaceGQ : MeasurableSpace GQ := borel GQ
scoped instance : BorelSpace GQ := ⟨rfl⟩
end Often
open scoped Often
public abbrev haarGQ : Measure GQ := Measure.haarMeasure ⊤
public instance : IsProbabilityMeasure haarGQ :=
  ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩
public def Often (δ : ℝ) (P : GQ → Prop) : Prop :=
  ∃ s : Set GQ, IsClopen s ∧ δ ≤ haarGQ.real s ∧ ∀ g ∈ s, P g
namespace Often
variable {δ δ' : ℝ} {P P' : GQ → Prop}
lemma mono (h : Often δ P) (hδ : δ' ≤ δ) (hp : ∀ g, P g → P' g) : Often δ' P' :=
  let ⟨s, hs, hle, h⟩ := h
  ⟨s, hs, hδ.trans hle, fun g hg => hp g (h g hg)⟩
lemma of_forall (h : ∀ g, P g) : Often 1 P :=
  ⟨Set.univ, isClopen_univ, by simp, fun g _ => h g⟩
lemma exists_of_pos (h : Often δ P) (hδ : 0 < δ) : ∃ g, P g := by
  obtain ⟨s, -, hle, h⟩ := h
  rcases Set.eq_empty_or_nonempty s with h0|⟨g,hg⟩
  · simpa [h0] using hδ.trans_le hle
  · exact ⟨g, h g hg⟩
lemma comp_mul_left (h : Often δ P) (g : GQ) : Often δ (fun x => P (g*x)) := by
  obtain ⟨s, hs, hδ, h⟩ := h
  refine ⟨(g * ·) ⁻¹' s, hs.preimage (continuous_const.mul continuous_id'), ?_, fun _ hy => h _ hy⟩
  rwa [Measure.real_def, measure_preimage_mul]
lemma mass_subgroup (H : Subgroup GQ) (hH : IsOpen (H : Set GQ)) :
    haarGQ.real H = (H.index : ℝ)⁻¹ := by
  have : H.FiniteIndex := by
    obtain ⟨K, _, rfl⟩ := exists_GK_eq H hH
    infer_instance
  apply eq_inv_of_mul_eq_one_right
  simpa [Measure.real_def] using congrArg ENNReal.toReal
    (MeasureTheory.Subgroup.index_mul_measure H hH.measurableSet haarGQ)
lemma subgroup (H : Subgroup GQ) (hH : IsOpen (H : Set GQ)) :
    Often ((H.index : ℝ)⁻¹) (· ∈ H) :=
  ⟨H, ⟨H.isClosed_of_isOpen hH, hH⟩, (mass_subgroup H hH).ge, fun _ => id⟩
lemma fixing (K : IntermediateField ℚ ℂ) [NumberField K] :
    Often ((Module.finrank ℚ K : ℝ)⁻¹) (· ∈ GK K) := by
  rw [← index_GK]
  exact subgroup _ (isOpen_GK K)
end Often
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.Kalman ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Kalman
open Arith Matrix
irreducible_def alphabet (s : ℕ) : ℕ := 2 ^ (s ^ 10000)
irreducible_def digits (s : ℕ) : ℕ := s ^ 20000
public def primary (s : ℕ) (p : Nat.Primes) : ℕ := p.val ^ digits s
irreducible_def extra (s : ℕ) : ℕ := 2 ^ (s ^ 5000) + 1
public def level (s : ℕ) (p : Nat.Primes) : ℕ := primary s p * extra s
theorem primary_dvd_level (s : ℕ) (p : Nat.Primes) : primary s p ∣ level s p :=
  dvd_mul_right ..
public instance (s : ℕ) : NeZero (alphabet s) :=
  ⟨by rw [alphabet_def]; positivity⟩
public instance (s : ℕ) (p : Nat.Primes) : NeZero (primary s p) :=
  ⟨pow_ne_zero _ p.2.ne_zero⟩
public instance (s : ℕ) : NeZero (extra s) :=
  ⟨by rw [extra_def]; exact Nat.succ_ne_zero _⟩
public instance (s : ℕ) (p : Nat.Primes) : NeZero (level s p) :=
  ⟨mul_ne_zero (NeZero.ne (primary s p)) (NeZero.ne (extra s))⟩
irreducible_def lastWidth (s : ℕ) : ℕ := 2 ^ (s ^ 6000)
irreducible_def precision (s : ℕ) : ℝ := Real.exp ((s:ℝ) ^ 30000)
variable (s : ℕ) (p : Nat.Primes) (K : IntermediateField ℚ ℂ)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
public def Win (gal : GK K →* GL ι (ZMod (level s p))) (e : ι → ℤ) :
    ℕ → Set (ι → ZMod (level s p)) → Prop
  | 0, W => W.ncard ≤ lastWidth s
  | d+1, W =>
      Often (Real.exp (-((s:ℝ)^2))) fun g =>
        ∃ hg : g ∈ GK K, ∃ W', Win gal e d W' ∧
          ∀ x ∈ W, ∃ c : ℕ, c ≤ primary s p ∧
            (gal ⟨g, hg⟩).val *ᵥ x + (fun i => c * (e i : ZMod (level s p))) ∈ W'
public structure Test (P : GL ι ℂ) (B : ℝ) (f : ι → qbar) (e v : ι → ℤ) : Prop where
  dim_le : Fintype.card ι ^ 2 ≤ s
  prime_le : p.val ≤ s
  field_le : Module.finrank ℚ K ≤ 2 ^ s
  height_ge : 1 ≤ B
  defined_over (i : ι) : (f i : ℂ) ∈ K
  height_le : affineHeight f ≤ B
  impulse_le (i : ι) : ‖e i‖ ≤ 2 ^ s
  tiny : ‖(fun i => (f i : ℂ)) ⬝ᵥ (P.val *ᵥ (fun i => (e i : ℂ)))‖ ≤
    Real.exp (-(precision s * B))
  lift_le (i : ι) : ‖v i‖ * (alphabet s : ℝ) ^ 100 ≤ level s p
  separation : Real.exp (-B) ≤
    ‖(fun i => (f i : ℂ)) ⬝ᵥ (P.val *ᵥ (fun i => (v i : ℂ)))‖
public def Obstacle (P : GL ι ℂ) (gal : GK K →* GL ι (ZMod (level s p))) (B : ℝ) : Prop :=
  ∀ f e v, Test s p K P B f e v →
  ∀ d : ℕ, (d:ℝ) ≤ Real.exp ((s:ℝ)^2) →
  ∀ W, (∀ t : ℕ, (fun i => t * (v i : ZMod (level s p))) ∈ W) →
  ¬ Win s p K gal e d W
public def project (s : ℕ) (p : Nat.Primes) : ZMod (level s p) →+* ZMod (primary s p) :=
  ZMod.castHom (primary_dvd_level s p) _
public def reachable (gal : GK K →* GL ι (ZMod (level s p))) (e : ι → ℤ) :
    Submodule (ZMod (primary s p)) (ι → ZMod (primary s p)) :=
  Submodule.span _ (Set.range fun g =>
    ((gal g).val.map (project s p)) *ᵥ (fun i => (e i : ZMod (primary s p))))
public def Rigid (P : GL ι ℂ) (gal : GK K →* GL ι (ZMod (level s p))) (B : ℝ) : Prop :=
  ∀ f e v, Test s p K P B f e v →
  (fun i => (v i : ZMod (primary s p))) ∉ reachable s p K gal e
public def ControlLaw : Prop :=
  ∀ᶠ s in Filter.atTop,
  ∀ (p : Nat.Primes) (K : IntermediateField ℚ ℂ) [NumberField K]
    (ι : Type) [Fintype ι] [DecidableEq ι]
    (P : GL ι ℂ) (gal : GK K →* GL ι (ZMod (level s p))) (_ : Continuous gal)
    (B : ℝ), Obstacle s p K P gal B → Rigid s p K P gal B
end OAI.NumberTheory.Transcendence.MixedTate.Kalman
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.LoopD.Lower ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.LoopD
open Arith MixedTate.Kalman Matrix
open Real (exp)
variable {b : Type} [Fintype b]
public structure Admissible (s : ℕ) (K : IntermediateField ℚ ℂ)
    (B : ℝ) (f : b → qbar) (e : b → ℤ) : Prop where
  dim_le : Fintype.card b ^ 2 ≤ s
  field_le : Module.finrank ℚ K ≤ 2 ^ s
  height_ge : 1 ≤ B
  defined_over (i : b) : (f i : ℂ) ∈ K
  height_le : affineHeight f ≤ B
  impulse_le (i : b) : ‖e i‖ ≤ 2 ^ s
variable [DecidableEq b]
public def reading (P : GL b ℂ) (f : b → qbar) (e : b → ℤ) : ℂ :=
  (fun i => (f i : ℂ)) ⬝ᵥ (P.val *ᵥ (fun i => (e i : ℂ)))
public def Lower (s : ℕ) (K : IntermediateField ℚ ℂ) (P : GL b ℂ) (B : ℝ) : Prop :=
  ∀ f e, Admissible s K B f e → reading P f e ≠ 0 →
    exp (-(precision s * B)) < ‖reading P f e‖
variable {s : ℕ} {K : IntermediateField ℚ ℂ}
variable {P : GL b ℂ} {B : ℝ} {f : b → qbar} {e : b → ℤ}
theorem admissible_of_test {p : Nat.Primes} {v : b → ℤ}
    (t : Test s p K P B f e v) : Admissible s K B f e :=
  { t with }
omit [DecidableEq b] in
theorem Admissible.mono (a : Admissible s K B f e)
    {B' : ℝ} (h : B ≤ B') : Admissible s K B' f e :=
  { a with
    height_ge := a.height_ge.trans h
    height_le := a.height_le.trans h }
theorem lower_of_ne
    (ne : ∀ B' ≥ B, ∀ f e, Admissible s K B' f e →
      ‖reading P f e‖ ≠ exp (-(precision s * B'))) :
    Lower s K P B := by
  intro f e a h
  by_contra! hle
  have hx : 0 < ‖reading P f e‖ := norm_pos_iff.mpr h
  have hp : 0 < precision s := by rw [precision_def]; positivity
  let B' := -Real.log ‖reading P f e‖ / precision s
  have hb : B ≤ B' := by
    apply (le_div_iff₀ hp).mpr
    rw [mul_comm]
    simpa only [neg_neg] using neg_le_neg ((Real.log_le_iff_le_exp hx).mpr hle)
  apply ne B' hb f e (a.mono hb)
  rw [mul_comm]
  unfold B'
  rw [div_mul_cancel₀ _ hp.ne', neg_neg, Real.exp_log hx]
end OAI.NumberTheory.Transcendence.LoopD
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.LoopD.Drive ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.LoopD
open Drive MixedTate.Kalman
public def DRigid : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
    (ι : Type) [DecidableEq ι] [Fintype ι] (V : Vertex K ι),
    V.Ready False → Continuous V.gal →
    ∀ (d : ℕ) (p : Nat.Primes),
      ∀ᶠ s in Filter.atTop, ∀ᶠ B in Filter.atTop,
        Rigid s p K (rho d V.P) ((rho d).comp (V.galMod (level s p))) B
public def DAmp : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
    (ι : Type) [DecidableEq ι] [Fintype ι] (V : Vertex K ι)
    (Q : Prop), V.Ready Q → Continuous V.gal →
    ∃ c : ℕ, ∀ d s : ℕ, (d+2)^c ≤ s →
      ∃ B₀ : ℝ, 1 ≤ B₀ ∧ (Q → B₀ = 1) ∧
      ∀ B ≥ B₀, ∀ (L : IntermediateField ℚ ℂ) [NumberField L],
        K ≤ L → Lower s L (rho d V.P) B
end OAI.NumberTheory.Transcendence.LoopD
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Mobile.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile
open Matrix
open Real (exp)
open Arith
open PolyAction
open MatrixApprox
public structure Config where
  s : ℕ
  k : ℕ
  n : ℕ
  ℓ : ℝ
namespace Config
variable (c : Config)
public structure Valid (B : Type) [Fintype B] : Prop where
  b_pos : 0 < Fintype.card B
  b_le : Fintype.card B ≤ c.s
  k_ge : exp ((c.s:ℝ)^1000) ≤ c.k
  n_ge : exp ((c.s:ℝ)^250) ≤ c.n
  n_le : (c.n:ℝ) ≤ exp c.ℓ
  ell_ge : (c.k:ℝ) ^ (Fintype.card B + 10) ≤ c.ℓ
public def D (B : Type) [Fintype B] : ℕ :=
  200 * Fintype.card B * c.k
public def goodPrec : ℝ := (c.k:ℝ)^1000 * c.ℓ
public def stepPrec (H : ℝ) : ℝ := exp ((c.s:ℝ)^10) * H
public def rankRatio : ℝ := exp (- ((c.s:ℝ)^50))
public def mass : ℝ := exp (- ((c.s:ℝ)^2))
public def maxDepth : ℝ := exp (2 * (c.s:ℝ)^2)
public def frameBound : ℝ := (c.s:ℝ)^200
public def tiny : ℝ := exp (- ((c.s:ℝ)^250))
public def planeCount : ℝ := (c.k:ℝ) ^ (1 - (c.s:ℝ)⁻¹)
end Config
public abbrev Joint (B : Type) [Fintype B] (c : Config) :=
  Mon (B ⊕ B ⊕ B) (c.D B)
public abbrev Sample (B : Type) [Fintype B] (c : Config) :=
  B → Fin (c.D B)
public structure World (B : Type) [Fintype B] [DecidableEq B] (c : Config) (J : Type) where
  P : Bool → GL B ℂ
  r : B
  handle : Bool → J → GL B (ZMod c.n)
  Param : Type
  move : Bool → B → Matrix (J × Joint B c) (J × Joint B c) (MvPolynomial Param qbar)
  H : ℝ
public structure Samples (B : Type) [Fintype B] (c : Config) where
  label : Sample B c → B → ZMod c.n
  Param : Type
  η : Sample B c → B → MvPolynomial Param qbar
variable {B : Type} [Fintype B] [DecidableEq B] {c : Config} {J : Type}
public def World.atPlace (w : World B c J) {K : Type} [CommSemiring K]
    (σ : qbar →+* K) (u : w.Param → K) (v : Bool) (a : B) :
    Matrix (J × Joint B c) (J × Joint B c) K :=
  (w.move v a).map (MvPolynomial.eval₂Hom σ u)
public def Samples.atPlace (z : Samples B c) {K : Type} [CommSemiring K]
    (σ : qbar →+* K) (u : z.Param → K) (s : Sample B c) (i : B) : K :=
  MvPolynomial.eval₂Hom σ u (z.η s i)
public def UnitBound {ι K : Type} [Norm K] (u : ι → K) : Prop :=
  ∀ i, ‖u i‖ ≤ 1
public abbrev refHom : qbar →+* ℂ := qbar.val.toRingHom
public def conjHom (g : GQ) : qbar →+* ℂ :=
  refHom.comp g.toRingEquiv.toRingHom
public def GLBound {K : Type} [CommRing K] [Norm K] (r : ℝ) (g : GL B K) : Prop :=
  (∀ i j, ‖g.val i j‖ ≤ exp r) ∧ (∀ i j, ‖(g⁻¹).val i j‖ ≤ exp r)
public abbrev glCast (K : Type) [CommRing K] : GL B ℤ →* GL B K :=
  GeneralLinearGroup.map (Int.castRingHom K)
public def reduce (n : ℕ) (v : B → ℤ) : B → ZMod n :=
  fun i => (v i : ZMod n)
public def frac (n : ℕ) (v : B → ℤ) : B → ℂ :=
  fun i => (v i : ℂ) / n
public def registerMat (c : Config) {K : Type} [CommRing K] (T : Matrix B B K) :
    Matrix (Joint B c) (Joint B c) K :=
  affMat (c.D B) (Matrix.fromBlocks T 0 0 1) 0
public def World.action (w : World B c J) (v : Bool) (T : GL B ℤ) : GL B ℂ :=
  w.P (!v) * glCast ℂ T * (w.P v)⁻¹
public def Config.moveRank (c : Config) (B : Type) [Fintype B] [DecidableEq B]
    (J : Type) [Fintype J] : ℝ :=
  c.rankRatio * Fintype.card (J × Joint B c)
public def World.ideal [DecidableEq J] (w : World B c J) (v : Bool) (T : GL B ℤ) (p : Equiv.Perm J) :
    Matrix (J × Joint B c) (J × Joint B c) ℂ :=
  Matrix.of fun i j => if i.1 = p j.1 then
    registerMat c (w.action v T).val i.2 j.2 else 0
public def reads (r : B) (T : B → GL B ℤ) : Matrix B B ℂ :=
  .of fun a i => ((T a).val r i : ℂ)
public def World.Good [DecidableEq J] [Fintype J] (w : World B c J) : Prop :=
  ∃ (T : B → GL B ℤ) (p : B → Equiv.Perm J) (u : w.Param → ℂ),
    (∀ a, GLBound c.s (T a)) ∧
    (∃ L : Matrix B B ℂ, MatSmall c.s L ∧ L * reads w.r T = 1) ∧
    (∀ a i, w.handle true (p a i) = glCast _ (T a) * w.handle false i) ∧
    (∀ a, Near (c.moveRank B J) (-c.goodPrec) (w.atPlace refHom u false a)
        (w.ideal false (T a) (p a))) ∧
    (∀ a, Near (c.moveRank B J) (-c.goodPrec) (w.atPlace refHom u true a)
        (w.ideal true (T a)⁻¹ (p a).symm))
public def SumPoint (P : GL B ℂ) (n : ℕ) (η : B → ℂ) (x : B → ℤ) : B → ℂ :=
  (P⁻¹).val *ᵥ η + frac n x
public def Samples.Good (z : Samples B c) (P : GL B ℂ) : Prop :=
  ∃ (u : z.Param → ℂ) (x : Sample B c → B → ℤ) (M : Matrix B B ℂ)
      (grid : B → Fin (c.D B) → ℂ),
    (∀ s i, ‖z.atPlace refHom u s i‖ ≤ exp c.ℓ) ∧
    (∀ s, reduce c.n (x s) = z.label s) ∧
    (∀ s i, ‖frac c.n (x s) i‖ ≤ exp c.s) ∧
    MatSmall c.ℓ M ∧
    (∀ s i, (M *ᵥ SumPoint P c.n (z.atPlace refHom u s) (x s)) i = grid i (s i)) ∧
    (∀ i j, ‖grid i j‖ ≤ exp c.ℓ) ∧
    (∀ i j j', j ≠ j' → exp (-c.ℓ) ≤ ‖grid i j - grid i j'‖)
public def World.fromFrames (w : World B c J) (v : Bool)
    (F : Bool → J → GL B ℤ) (U : Matrix J J ℂ) :
    Matrix (J × Joint B c) (J × Joint B c) ℂ :=
  Matrix.of fun i j =>
    U i.1 j.1 * registerMat c (w.action v (F (!v) i.1 * (F v j.1)⁻¹)).val i.2 j.2
public def World.Localizes [Fintype J] (w : World B c J) : Prop :=
  ∀ u, UnitBound u → ∃ F : Bool → J → GL B ℤ,
    (∀ v i, GLBound c.frameBound (F v i)) ∧
    ∀ v a, ∃ U : Matrix J J ℂ,
      (∀ i j, U i j ≠ 0 →
        glCast _ (F (!v) i * (F v j)⁻¹) = w.handle (!v) i * (w.handle v j)⁻¹) ∧
      Near (c.moveRank B J) (-c.stepPrec w.H) (w.atPlace refHom u v a)
        (w.fromFrames v F U)
public def HandleMatch (w w' : World B c J) (g : GL B (ZMod c.n))
    (p : Bool → Equiv.Perm J) : Prop :=
  ∃ g' h : GL B (ZMod c.n),
    (∀ i, w'.handle false (p false i) * h = g * w.handle false i) ∧
    (∀ i, w'.handle true (p true i) * h = g' * w.handle true i) ∧
    ∀ x : B → ZMod c.n, (g'.val *ᵥ x) w'.r = x w.r
public def reindexed {K : Type} (p : Bool → Equiv.Perm J) (v : Bool)
    (A : Matrix (J × Joint B c) (J × Joint B c) K) :
    Matrix (J × Joint B c) (J × Joint B c) K :=
  Matrix.of fun i j => A (p (!v) i.1, i.2) (p v j.1, j.2)
public def World.Remarks (w : World B c J) (σ : GQ) (g : GL B (ZMod c.n)) : Prop :=
  ∃ p : Bool → Equiv.Perm J,
    HandleMatch w w g p ∧
    ∀ u, UnitBound u → ∃ u', UnitBound u' ∧
      ∀ v a, w.atPlace (conjHom σ) u v a =
        reindexed p v (w.atPlace refHom u' v a)
public def Terminal (z : Samples B c) (P : GL B ℂ)
    (σ : GQ) (g : GL B (ZMod c.n)) : Prop :=
  ∀ u, UnitBound u →
    ∃ (x : Sample B c → B → ℤ) (f : B → ℂ) (values : Finset ℂ),
      (∀ s, reduce c.n (x s) = g.val *ᵥ z.label s) ∧
      (∀ s i, ‖frac c.n (x s) i‖ ≤ exp c.frameBound) ∧
      f ≠ 0 ∧ (values.card : ℝ) ≤ c.planeCount ∧
      ∀ s, f ⬝ᵥ SumPoint P c.n (z.atPlace (conjHom σ) u s) (x s) ∈ values
public def Tiny (z z' : Samples B c) (P : GL B ℂ) (H : ℝ)
    (σ : GQ) (g : GL B (ZMod c.n)) : Prop :=
  ∀ u, UnitBound u → ∃ (u' : z'.Param → ℂ) (d : Sample B c → B → ℤ),
    (∀ s, g.val *ᵥ z.label s + reduce c.n (d s) = z'.label s) ∧
    (∀ s i, ‖frac c.n (d s) i‖ ≤ c.tiny) ∧
    ∀ s i,
      ‖z'.atPlace refHom u' s i -
        (z.atPlace (conjHom σ) u s i - (P.val *ᵥ frac c.n (d s)) i)‖ ≤
        exp (-c.stepPrec H)
section
variable {K : Type} [NormedField K]
open scoped Kronecker
public def MoveBridge [DecidableEq J] [Fintype J] (w w' : World B c J) (σ τ : qbar →+* K)
    (D : Bool → GL B K) (g : GL B (ZMod c.n)) : Prop :=
  (∀ v, GLBound c.ℓ (D v)) ∧
  (∀ x : B → K, ((D true).val *ᵥ x) w'.r = x w.r) ∧
  ∃ p : Bool → Equiv.Perm J, HandleMatch w w' g p ∧
    ∀ u, UnitBound u → ∃ u', ∀ v a,
      MatSmall (-c.stepPrec w.H)
        (((1 : Matrix J J K) ⊗ₖ registerMat c (D (!v)).val) *
            w.atPlace σ u v a -
          reindexed p v (w'.atPlace τ u' v a) *
            ((1 : Matrix J J K) ⊗ₖ registerMat c (D v).val))
public def SampleBridge (z z' : Samples B c) (σ τ : qbar →+* K)
    (D : GL B K) (g : GL B (ZMod c.n)) (H : ℝ) : Prop :=
  (∀ s, z'.label s = g.val *ᵥ z.label s) ∧
  ∀ u, UnitBound u → ∃ u', ∀ s i,
    ‖z'.atPlace τ u' s i - (D.val *ᵥ z.atPlace σ u s) i‖ ≤
      exp (-c.stepPrec H)
public def Bridge [DecidableEq J] [Fintype J] (w w' : World B c J) (z z' : Samples B c)
    (σ : qbar →+* K) : Prop :=
  ∃ (τ : qbar →+* K) (D : Bool → GL B K) (g : GL B (ZMod c.n)),
    MoveBridge w w' σ τ D g ∧ SampleBridge z z' σ τ (D false) g w.H
end
end OAI.NumberTheory.Transcendence.Mobile
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Adelic.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
section
lemma primes_fact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩
local instance instPrimesFact (p : Nat.Primes) : Fact p.val.Prime := primes_fact p
public abbrev closureAt : Option Nat.Primes → Type
  | none => ℂ
  | some p => PadicAlgCl p.val
public abbrev completedAt : Option Nat.Primes → Type
  | none => ℂ
  | some p => ℂ_[p.val]
section
variable (p : Option Nat.Primes)
public instance : NontriviallyNormedField (closureAt p) := by cases p <;> infer_instance
public instance : NontriviallyNormedField (completedAt p) := by cases p <;> infer_instance
public instance : CharZero (closureAt p) := by cases p <;> infer_instance
public instance : CharZero (completedAt p) := by cases p <;> infer_instance
public instance : IsAlgClosed (closureAt p) := by cases p <;> infer_instance
public instance : IsAlgClosed (completedAt p) := by cases p <;> infer_instance
public instance : CompleteSpace (completedAt p) := by cases p <;> infer_instance
public instance : NormedAlgebra (closureAt p) (completedAt p) := by cases p <;> infer_instance
lemma closureAt.isUltrametricDist {p : Option Nat.Primes} (h : p ≠ none) :
    IsUltrametricDist (closureAt p) := by
  cases p with
  | none => exact (h rfl).elim
  | some _ => infer_instance
lemma completedAt.isUltrametricDist {p : Option Nat.Primes} (h : p ≠ none) :
    IsUltrametricDist (completedAt p) := by
  cases p with
  | none => exact (h rfl).elim
  | some _ => infer_instance
lemma closureAt.denseRange_algebraMap : DenseRange (algebraMap (closureAt p) (completedAt p)) := by
  cases p with
  | none => exact denseRange_id
  | some _ => exact UniformSpace.Completion.denseRange_coe
end
public structure Emb (K : Type*) [Field K] where
  base : Option Nat.Primes
  hom : K →+* closureAt base
namespace Emb
variable {K L : Type*} [Field K] [Field L] (v : Emb K)
public def cHom : K →+* completedAt v.base :=
  (algebraMap _ _).comp v.hom
lemma cHom_apply (x : K) : v.cHom x = algebraMap _ _ (v.hom x) := rfl
public def abv : AbsoluteValue K ℝ := NumberField.place v.hom
@[simp] lemma norm_hom (x : K) : ‖v.hom x‖ = v.abv x := rfl
@[simp] lemma norm_cHom (x : K) : ‖v.cHom x‖ = v.abv x := by
  rw [cHom_apply, norm_algebraMap', norm_hom]
lemma isNonarchimedean (h : v.base ≠ none) : IsNonarchimedean v.abv := by
  have := closureAt.isUltrametricDist h
  intro x y
  rw [← norm_hom, ← norm_hom, ← norm_hom, map_add]
  exact IsUltrametricDist.norm_add_le_max ..
public def arch (c : ℝ) : ℝ := if v.base = none then c else 0
@[simp] lemma arch_zero : v.arch 0 = 0 := by simp [arch]
lemma arch_nonneg {c : ℝ} (h : 0 ≤ c) : 0 ≤ v.arch c := by
  unfold arch
  split
  · exact h
  · exact le_rfl
lemma arch_le {c : ℝ} (h : 0 ≤ c) : v.arch c ≤ c := by
  unfold arch
  split
  · exact le_rfl
  · exact h
lemma arch_add (a b : ℝ) : v.arch (a + b) = v.arch a + v.arch b := by
  unfold arch
  split <;> simp
lemma arch_mono : Monotone v.arch := by
  intro a b h
  unfold arch
  split
  · exact h
  · exact le_rfl
public def comap (f : K →+* L) (w : Emb L) : Emb K := ⟨w.base, w.hom.comp f⟩
section
variable (f : K →+* L) (w : Emb L)
@[simp] lemma base_comap : (w.comap f).base = w.base := rfl
lemma hom_comap : (w.comap f).hom = w.hom.comp f := rfl
lemma cHom_comap : (w.comap f).cHom = w.cHom.comp f := rfl
@[simp] lemma abv_comap (x : K) : (w.comap f).abv x = w.abv (f x) := rfl
@[simp] lemma arch_comap (c : ℝ) : (w.comap f).arch c = w.arch c := rfl
end
public def light (f : Emb K → ℝ) : Prop :=
  ∃ g : Option Nat.Primes → ℝ, Summable g ∧ ∀ w, |f w| ≤ g w.base
end Emb
end
namespace Emb
open Filter Topology
section
variable {ι : Type*} (l : Filter ι) [l.NeBot]
lemma exists_limLinear :
    ∃ m : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ f x, Tendsto f l (𝓝 x) → m f = x := by
  let C : Submodule ℝ (ι → ℝ) :=
    { carrier := {f | ∃ x, Tendsto f l (𝓝 x)}
      zero_mem' := ⟨_, tendsto_const_nhds⟩
      add_mem' := by
        rintro f g ⟨x, hx⟩ ⟨y, hy⟩
        exact ⟨_, hx.add hy⟩
      smul_mem' := by
        rintro c f ⟨x, hx⟩
        exact ⟨_, hx.const_smul c⟩ }
  choose m₀ hm₀ using (fun f : C ↦ show ∃ x, Tendsto f.val l (𝓝 x) from f.property)
  let m₁ : C →ₗ[ℝ] ℝ :=
    { toFun := m₀
      map_add' := fun f g ↦ tendsto_nhds_unique (hm₀ _) ((hm₀ f).add (hm₀ g))
      map_smul' := fun c f ↦ tendsto_nhds_unique (hm₀ _) ((hm₀ f).const_smul c) }
  obtain ⟨m, hm⟩ := m₁.exists_extend
  refine ⟨m, fun f x h ↦ ?_⟩
  have h' : f ∈ C := ⟨_, h⟩
  exact (LinearMap.congr_fun hm ⟨f, h'⟩).trans (tendsto_nhds_unique (hm₀ _) h)
public def limLinear : (ι → ℝ) →ₗ[ℝ] ℝ := (exists_limLinear l).choose
lemma limLinear_eq {f : ι → ℝ} {x : ℝ} (h : Tendsto f l (𝓝 x)) : limLinear l f = x :=
  (exists_limLinear l).choose_spec _ _ h
lemma limLinear_mem (U : Ultrafilter ι) {f : ι → ℝ} {S : Set ℝ} (hS : IsCompact S)
    (h : ∀ i, f i ∈ S) : limLinear (U : Filter ι) f ∈ S := by
  obtain ⟨x, hx, ht⟩ := hS.ultrafilter_le_nhds' (U.map f)
    (show ∀ᶠ i in (U : Filter ι), f i ∈ S from .of_forall h)
  rw [limLinear_eq _ (x := x) ht]
  exact hx
end
open scoped BigOperators
section
variable {E F A : Type*} [Field E] [Field F] [Field A]
lemma exists_comp_eq [CharZero E] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed A]
    (i : E →+* F) (σ : E →+* A) : ∃ τ : F →+* A, τ.comp i = σ := by
  let := i.toAlgebra
  let := σ.toAlgebra
  have : Algebra.IsAlgebraic E F := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  let τ : F →ₐ[E] A := IsAlgClosed.lift
  exact ⟨τ.toRingHom, τ.comp_algebraMap⟩
lemma card_fiber_comp [CharZero E] [Algebra E F] [FiniteDimensional E F] [IsAlgClosed A]
    (σ : E →+* A) :
    Nat.card {τ : F →+* A // τ.comp (algebraMap E F) = σ} = Module.finrank E F := by
  let := σ.toAlgebra
  let e : {τ : F →+* A // τ.comp (algebraMap E F) = σ} ≃ (F →ₐ[E] A) :=
    { toFun := fun τ ↦ { τ.val with commutes' := RingHom.congr_fun τ.property }
      invFun := fun τ ↦ ⟨τ.toRingHom, τ.comp_algebraMap⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, AlgHom.card]
variable [NumberField E] [NumberField F] [CharZero A] [IsAlgClosed A]
lemma expect_comp (i : E →+* F) (f : (E →+* A) → ℝ) :
    𝔼 τ : F →+* A, f (τ.comp i) = 𝔼 σ, f σ := by
  classical
  let := i.toAlgebra
  have fibers (σ : E →+* A) :
      Fintype.card {τ : F →+* A // τ.comp i = σ} = Module.finrank E F := by
    rw [Fintype.card_eq_nat_card]
    exact card_fiber_comp σ
  apply mul_left_cancel₀ (show (Fintype.card (F →+* A) : ℝ) ≠ 0 from by positivity)
  rw [Fintype.card_mul_expect, ← Fintype.sum_fiberwise' (fun τ : F →+* A ↦ τ.comp i) f]
  simp only [Finset.sum_const, Finset.card_univ, fibers, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Fintype.card_mul_expect]
  rw [NumberField.Embeddings.card, NumberField.Embeddings.card,
    ← Module.finrank_mul_finrank ℚ E F, Nat.cast_mul,
    ← mul_assoc, mul_comm (Module.finrank E F : ℝ)]
end
variable (K : Type*) [Field K] [CharZero K]
public structure Stage where
  field : IntermediateField ℚ K
  fd : FiniteDimensional ℚ field
namespace Stage
variable {K}
public instance (s : Stage K) : NumberField s.field :=
  @NumberField.mk _ _ _ s.fd
public instance : Nonempty (Stage K) := ⟨⟨⊥, inferInstance⟩⟩
public instance : Preorder (Stage K) := Preorder.lift field
public instance : IsDirectedOrder (Stage K) :=
  ⟨fun s t ↦ ⟨⟨s.field ⊔ t.field, inferInstance⟩,
    show s.field ≤ s.field ⊔ t.field from le_sup_left,
    show t.field ≤ s.field ⊔ t.field from le_sup_right⟩⟩
lemma eventually_contains {E : Type*} [Field E] [NumberField E] (i : E →+* K) :
    ∀ᶠ s : Stage K in atTop, ∀ x, i x ∈ s.field := by
  let j := i.toRatAlgHom
  let s₀ : Stage K := ⟨j.fieldRange, j.equivFieldRange.toLinearEquiv.finiteDimensional⟩
  exact (eventually_ge_atTop s₀).mono fun _ hs x ↦
    (show j.fieldRange ≤ _ from hs) (show i x ∈ j.fieldRange from ⟨x, rfl⟩)
variable [Algebra.IsAlgebraic ℚ K]
variable (s : Stage K) {A : Type*} [Field A] [IsAlgClosed A]
public def lift (σ : s.field →+* A) : K →+* A :=
  (exists_comp_eq (algebraMap s.field K) σ).choose
lemma lift_apply (σ : s.field →+* A) (x : s.field) : s.lift σ x = σ x :=
  RingHom.congr_fun (exists_comp_eq (algebraMap s.field K) σ).choose_spec x
variable [CharZero A]
public def approx : ((K →+* A) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := 𝔼 τ, f (s.lift τ)
  map_add' f g := Finset.expect_add_distrib _ (fun τ ↦ f (s.lift τ)) (fun τ ↦ g (s.lift τ))
  map_smul' a f := (Finset.smul_expect a Finset.univ (fun τ ↦ f (s.lift τ))).symm
lemma approx_mem_Icc {f : (K →+* A) → ℝ} {a b : ℝ}
    (h : ∀ σ, f σ ∈ Set.Icc a b) : s.approx f ∈ Set.Icc a b :=
  ⟨Finset.le_expect Finset.univ_nonempty (fun _ _ ↦ (h _).1),
   Finset.expect_le Finset.univ_nonempty (fun _ _ ↦ (h _).2)⟩
lemma approx_comp {E : Type*} [Field E] [NumberField E] (i : E →+* K)
    (f : (E →+* A) → ℝ) (h : ∀ x, i x ∈ s.field) :
    s.approx (fun σ ↦ f (σ.comp i)) = 𝔼 τ, f τ := by
  let j := i.codRestrict s.field h
  rw [← expect_comp j f]
  refine Finset.expect_congr rfl (fun τ _ ↦ congrArg f ?_)
  exact RingHom.ext fun x ↦ s.lift_apply τ (j x)
end Stage
variable [Algebra.IsAlgebraic ℚ K]
public def localMean (p : Option Nat.Primes) : ((K →+* closureAt p) → ℝ) →ₗ[ℝ] ℝ :=
  (limLinear (Ultrafilter.of (atTop : Filter (Stage K)) : Filter _)).comp
    (LinearMap.pi (fun s : Stage K ↦ s.approx))
variable {K} {p : Option Nat.Primes}
lemma localMean_mem_Icc {f : (K →+* closureAt p) → ℝ} {a b : ℝ}
    (h : ∀ σ, f σ ∈ Set.Icc a b) : localMean K p f ∈ Set.Icc a b :=
  limLinear_mem _ isCompact_Icc (fun s : Stage K ↦ s.approx_mem_Icc h)
lemma localMean_comp {E : Type*} [Field E] [NumberField E] (i : E →+* K)
    (f : (E →+* closureAt p) → ℝ) :
    localMean K p (fun σ ↦ f (σ.comp i)) = 𝔼 τ, f τ := by
  rw [localMean, LinearMap.comp_apply]
  apply limLinear_eq
  refine tendsto_const_nhds.congr' ((Ultrafilter.of_le _) ?_)
  exact (Stage.eventually_contains i).mono fun s hs ↦ (s.approx_comp i f hs).symm
public def contribution (p : Option Nat.Primes) : (Emb K → ℝ) →ₗ[ℝ] ℝ :=
  (localMean K p).comp (LinearMap.funLeft ℝ ℝ (mk p))
lemma contribution_apply (p : Option Nat.Primes) (f : Emb K → ℝ) :
    contribution p f = localMean K p (fun σ ↦ f ⟨p, σ⟩) := rfl
variable (K) in
public def mean : (Emb K → ℝ) →ₗ[ℝ] ℝ :=
  (limLinear atTop).comp (LinearMap.pi (fun s : Finset (Option Nat.Primes) ↦
    ∑ p ∈ s, contribution p))
lemma mean_eq_of_hasSum {f : Emb K → ℝ} {x : ℝ}
    (h : HasSum (fun p ↦ contribution p f) x) : mean K f = x := by
  rw [mean, LinearMap.comp_apply]
  apply limLinear_eq
  exact (show Tendsto (fun s : Finset _ ↦ ∑ p ∈ s, contribution p f) atTop (𝓝 x)
    from h).congr (fun s ↦ (LinearMap.sum_apply ..).symm)
end Emb
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Mobile.Spec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile
open Matrix
open Real (exp)
open Arith
open MatrixApprox
variable {B : Type} [Fintype B] [DecidableEq B] {c : Config} {J : Type}
public def Charge (H : ℝ) (Bound : Emb qbar → ℝ → Prop) : Prop :=
  ∃ h : Emb qbar → ℝ, Emb.light h ∧ (∀ v, 0 ≤ h v) ∧ Emb.mean qbar h ≤ H ∧
    ∀ v, Bound v (h v)
public structure World.Valid [Fintype J] (w : World B c J) : Prop where
  P_bound : ∀ v, GLBound c.s (w.P v)
  reader : ∀ x : B → ℂ, ((w.P true).val *ᵥ x) w.r = x w.r
  H_ge : c.goodPrec ≤ w.H
  height : Charge w.H fun v h =>
    ∀ u, UnitBound u → ∀ p a, MatSmall h (w.atPlace v.cHom u p a)
public def Samples.Valid (z : Samples B c) : Prop :=
  Charge c.ℓ fun v h =>
    ∀ u, UnitBound u → ∀ s i, ‖z.atPlace v.cHom u s i‖ ≤ exp h
variable [Fintype J] [DecidableEq J]
public def Collapse (w : World B c J) (z : Samples B c) : ℕ → Prop
  | 0 => w.Valid ∧ z.Valid ∧ w.Localizes ∧ Often c.mass fun σ =>
      ∃ g, w.Remarks σ g ∧ Terminal z (w.P false) σ g
  | d+1 => w.Valid ∧ z.Valid ∧ (
      (w.Localizes ∧ Often c.mass (fun σ =>
        ∃ g z', w.Remarks σ g ∧ Tiny z z' (w.P false) w.H σ g ∧ Collapse w z' d))
      ∨ ∃ (p : ℕ) (_ : Fact p.Prime) (σ : qbar →+* ℂ_[p]), Often c.mass fun a =>
        ∃ w' z', Bridge w w' z z' (σ.comp a.toRingEquiv.toRingHom) ∧ Collapse w' z' d)
public def MobilePrinciple : Prop :=
  ∃ S : ℕ,
    ∀ (B : Type) [Fintype B] [DecidableEq B] (c : Config), S ≤ c.s → c.Valid B →
    ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J],
      (Fintype.card J : ℝ) ≤ exp c.ℓ →
    ∀ (w : World B c J) (z : Samples B c), w.Good → z.Good (w.P false) →
    ∀ d : ℕ, (d : ℝ) ≤ c.maxDepth → ¬ Collapse w z d
public def World.GoodAt (w : World B c J) (u : w.Param → ℂ) : Prop :=
  ∃ (T : B → GL B ℤ) (p : B → Equiv.Perm J),
    (∀ a, GLBound c.s (T a)) ∧
    (∃ L : Matrix B B ℂ, MatSmall c.s L ∧ L * reads w.r T = 1) ∧
    (∀ a i, w.handle true (p a i) = glCast _ (T a) * w.handle false i) ∧
    (∀ a, Near (c.moveRank B J) (-c.goodPrec) (w.atPlace refHom u false a)
        (w.ideal false (T a) (p a))) ∧
    (∀ a, Near (c.moveRank B J) (-c.goodPrec) (w.atPlace refHom u true a)
        (w.ideal true (T a)⁻¹ (p a).symm))
public def World.LocalAt (w : World B c J) (u : w.Param → ℂ) (frame precision : ℝ) : Prop :=
  ∃ F : Bool → J → GL B ℤ,
    (∀ v i, GLBound frame (F v i)) ∧
    ∀ v a, ∃ U : Matrix J J ℂ,
      (∀ i j, U i j ≠ 0 →
        glCast _ (F (!v) i * (F v j)⁻¹) = w.handle (!v) i * (w.handle v j)⁻¹) ∧
      Near (c.moveRank B J) (-precision) (w.atPlace refHom u v a)
        (w.fromFrames v F U)
public def World.GoodAmp (w : World B c J) (F U : ℝ) : Prop :=
  ∃ u : w.Param → ℂ, w.GoodAt u ∧
    (∀ v a, MatSmall U (w.atPlace refHom u v a)) ∧
    w.LocalAt u F ((c.k:ℝ)^100 * U)
public def Samples.GoodAmp (z : Samples B c) (P : GL B ℂ) (F U : ℝ) : Prop :=
  ∃ (u : z.Param → ℂ) (x : Sample B c → B → ℤ) (M : GL B ℂ)
      (grid : B → Fin (c.D B) → ℂ),
    (∀ s i, ‖z.atPlace refHom u s i‖ ≤ exp c.ℓ) ∧
    (∀ s, reduce c.n (x s) = z.label s) ∧
    (∀ s i, ‖frac c.n (x s) i‖ ≤ exp (-100 * F)) ∧
    GLBound c.ℓ M ∧
    (∀ s i, (M.val *ᵥ SumPoint P c.n (z.atPlace refHom u s) (x s)) i = grid i (s i)) ∧
    (∀ i j, ‖grid i j‖ ≤ exp c.ℓ) ∧
    (∀ i j j', j ≠ j' → exp (-U) ≤ ‖grid i j - grid i j'‖)
public structure Config.ValidAmp (c : Config) (F U : ℝ) : Prop where
  frame : (c.s:ℝ)^250 ≤ F
  level : exp (100 * F) ≤ c.n
  ample : c.goodPrec ≤ U
public def AmpPrinciple : Prop :=
  ∃ S : ℕ,
    ∀ (B : Type) [Fintype B] [DecidableEq B] (c : Config), S ≤ c.s → c.Valid B →
    ∀ F U, c.ValidAmp F U →
    ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J],
      (Fintype.card J : ℝ) ≤ exp c.ℓ →
    ∀ (w : World B c J) (z : Samples B c), w.GoodAmp F U → z.GoodAmp (w.P false) F U →
    ∀ d : ℕ, (d : ℝ) ≤ c.maxDepth → ¬ Collapse w z d
end OAI.NumberTheory.Transcendence.Mobile
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.LoopD.World ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.LoopD
open Arith Mobile MixedTate.Kalman Matrix
open Real (exp)
irreducible_def overhead (s : ℕ) (B : ℝ) : ℝ :=
  exp ((s:ℝ)^25000) * B
public abbrev cfg (s : ℕ) (p : Nat.Primes) (B : ℝ) : Config where
  s
  k := alphabet s
  n := level s p
  ℓ := overhead s B
lemma cfg_s (s p B) : (cfg s p B).s = s := rfl
lemma cfg_k (s p B) : (cfg s p B).k = alphabet s := rfl
lemma cfg_n (s p B) : (cfg s p B).n = level s p := rfl
lemma cfg_ell (s p B) : (cfg s p B).ℓ = overhead s B := rfl
irreducible_def hcap (s : ℕ) (B : ℝ) : ℝ :=
  precision s * B / exp ((s:ℝ)^90)
public structure WorldInputs {s p B}
    {K : IntermediateField ℚ ℂ}
    {b : Type} [Fintype b] [DecidableEq b]
    {J : Type} [Fintype J] [DecidableEq J]
    (w : World b (cfg s p B) J) (gal : GK K →* GL b (ZMod (level s p))) : Prop where
  card_le : (Fintype.card J : ℝ) ≤ exp (overhead s B)
  valid : w.Valid
  capped : w.H ≤ hcap s B
  localizes : w.Localizes
  remarks : ∀ σ : GK K, w.Remarks σ (gal σ)
public def WorldLaw : Prop :=
  ∀ᶠ s in Filter.atTop,
  ∀ (p : Nat.Primes) (B : ℝ) (K : IntermediateField ℚ ℂ) [NumberField K]
    (b : Type) [Fintype b] [DecidableEq b]
    (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
    (w : World b (cfg s p B) J)
    (gal : GK K →* GL b (ZMod (level s p))),
    WorldInputs w gal → w.Good → Obstacle s p K (w.P false) gal B
irreducible_def ampFrame (s : ℕ) : ℝ := (s:ℝ)^12000
public def ampU (s : ℕ) (B : ℝ) : ℝ := 2 * (precision s * B)
public def AmpLaw : Prop :=
  ∀ᶠ s in Filter.atTop,
  ∀ (p : Nat.Primes) (B : ℝ) (K : IntermediateField ℚ ℂ) [NumberField K]
    (b : Type) [Fintype b] [DecidableEq b]
    (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
    (w : World b (cfg s p B) J)
    (gal : GK K →* GL b (ZMod (level s p))),
    p.val ≤ s → Continuous gal →
    WorldInputs w gal → w.GoodAmp (ampFrame s) (ampU s B) →
    ∀ f e, Admissible s K B f e →
      ‖reading (w.P false) f e‖ ≠ exp (-(precision s * B))
end OAI.NumberTheory.Transcendence.LoopD
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Drive.Operations ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Drive
open Matrix Groups
variable {Q : Prop} {K L : IntermediateField ℚ ℂ} {ι J : Type}
variable [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]
variable {δ : ι → Type} [∀ i, DecidableEq (δ i)] [∀ i, Fintype (δ i)]
public instance [IsEmpty ι] : Subsingleton (Vertex K ι) :=
  ⟨fun _ _ => Vertex.ext (Subsingleton.elim ..) (MonoidHom.ext fun _ => Subsingleton.elim ..)⟩
lemma Vertex.continuous_galMod (V : Vertex K ι) (hv : Continuous V.gal) (n : ℕ) [NeZero n] :
    Continuous (V.galMod n) :=
  (ZHat.continuous_mod n).generalLinearGroup_map.comp hv
public def Vertex.baseChange (V : Vertex K ι) (h : K ≤ L) : Vertex L ι where
  P := V.P
  gal := V.gal.comp (Subgroup.inclusion (GK_antitone h))
@[simp]
lemma Vertex.baseChange_P (V : Vertex K ι) (h : K ≤ L) :
    (V.baseChange h).P = V.P := rfl
@[simp]
lemma Vertex.baseChange_gal (V : Vertex K ι) (h : K ≤ L) (σ : GK L) :
    (V.baseChange h).gal σ = V.gal (Subgroup.inclusion (GK_antitone h) σ) := rfl
lemma Vertex.continuous_gal_baseChange {V : Vertex K ι} (hv : Continuous V.gal) (h : K ≤ L) :
    Continuous (V.baseChange h).gal :=
  hv.comp (continuous_subtype_val.subtype_mk _)
public def Deck.baseChange {n : ℕ} (D : Deck K ι n) (h : K ≤ L) : Deck L ι n :=
  { D with gal := D.gal.comp (Subgroup.inclusion (GK_antitone h)) }
lemma Vertex.HasDecks.baseChange {V : Vertex K ι} {k c : ℕ}
    (hv : V.HasDecks Q k c) (h : K ≤ L) :
    (V.baseChange h).HasDecks Q k c := by
  intro n A _ hn hA
  obtain ⟨D, hd⟩ := hv hn hA
  refine ⟨D.baseChange h, {
    quant := hd.quant
    card := hd.card
    small := hd.small
    frame_gal := fun σ => hd.frame_gal (Subgroup.inclusion (GK_antitone h) σ)
    frame_move := hd.frame_move
    move_add := hd.move_add
    gate := ?_
  }⟩
  intro J _ _ d m ρ hd' hm ht hρ
  obtain ⟨G⟩ := hd.gate hd' hm ht hρ
  exact ⟨{ G with invariant := fun a σ => G.invariant a (Subgroup.inclusion (GK_antitone h) σ) }⟩
lemma Vertex.Ready.baseChange {V : Vertex K ι} (hv : V.Ready Q) (h : K ≤ L) :
    (V.baseChange h).Ready Q := by
  intro k
  obtain ⟨c,hc,hv'⟩ := hv k
  exact ⟨c,hc,hv'.baseChange h⟩
namespace Vertex
public def unit (K : IntermediateField ℚ ℂ) (ι : Type) [DecidableEq ι] [Fintype ι] :
    Vertex K ι where
  P := 1
  gal := 1
@[simp] lemma unit_P : (unit K ι).P = 1 := rfl
@[simp] lemma unit_gal (σ : GK K) : (unit K ι).gal σ = 1 := rfl
public def reindex (V : Vertex K ι) (e : ι ≃ J) : Vertex K J where
  P := glReindex e V.P
  gal := (glReindex e).toMonoidHom.comp V.gal
public def sum (V : Vertex K ι) (W : Vertex K J) : Vertex K (ι ⊕ J) where
  P := glSum (V.P, W.P)
  gal := glSum.comp (V.gal.prod W.gal)
public def sigma (V : ∀ i, Vertex K (δ i)) : Vertex K (Σ i, δ i) where
  P := glBlock fun i => (V i).P
  gal := glBlock.comp (MonoidHom.pi fun i => (V i).gal)
public def copies (J : Type) [DecidableEq J] [Fintype J] (V : Vertex K ι) : Vertex K (J × ι) where
  P := glCopies J V.P
  gal := (glCopies J).comp V.gal
section
variable (V : Vertex K ι) (W : Vertex K J)
@[simp] lemma sum_P :
    (V.sum W).P = glSum (V.P, W.P) := rfl
@[simp] lemma sum_gal (σ : GK K) :
    (V.sum W).gal σ = glSum (V.gal σ, W.gal σ) := rfl
@[simp] lemma sum_galMod (n : ℕ) [NeZero n] (σ : GK K) :
    (V.sum W).galMod n σ = glSum (V.galMod n σ, W.galMod n σ) :=
  map_glSum _ _ _
end
section
variable (V : ∀ i, Vertex K (δ i))
@[simp] lemma sigma_P :
    (sigma V).P = glBlock (fun i => (V i).P) := rfl
@[simp] lemma sigma_gal (σ : GK K) :
    (sigma V).gal σ = glBlock (fun i => (V i).gal σ) := rfl
@[simp] lemma sigma_galMod (n : ℕ) [NeZero n] (σ : GK K) :
    (sigma V).galMod n σ = glBlock (fun i => (V i).galMod n σ) :=
  map_glBlock _ _
end
section
variable (V : Vertex K ι)
@[simp] lemma copies_P :
    (V.copies J).P = glCopies J (V.P) := rfl
@[simp] lemma copies_gal (σ : GK K) :
    (V.copies J).gal σ = glCopies J (V.gal σ) := rfl
@[simp] lemma copies_galMod (n : ℕ) [NeZero n] (σ : GK K) :
    (V.copies J).galMod n σ = glCopies J (V.galMod n σ) :=
  map_glCopies _ _ _
end
section
variable (V : Vertex K ι) (e : ι ≃ J)
@[simp] lemma reindex_P :
    (V.reindex e).P = glReindex e (V.P) := rfl
@[simp] lemma reindex_gal (σ : GK K) :
    (V.reindex e).gal σ = glReindex e (V.gal σ) := rfl
@[simp] lemma reindex_galMod (n : ℕ) [NeZero n] (σ : GK K) :
    (V.reindex e).galMod n σ = glReindex e (V.galMod n σ) :=
  rfl
end
lemma continuous_gal_reindex {V : Vertex K ι} (hv : Continuous V.gal) (e : ι ≃ J) :
    Continuous (V.reindex e).gal :=
  (continuous_glReindex e).comp hv
lemma continuous_gal_sum {V : Vertex K ι} {W : Vertex K J}
    (hv : Continuous V.gal) (hw : Continuous W.gal) :
    Continuous (V.sum W).gal :=
  continuous_glSum.comp (hv.prodMk hw)
lemma continuous_gal_sigma {V : ∀ i, Vertex K (δ i)} (hv : ∀ i, Continuous (V i).gal) :
    Continuous (sigma V).gal :=
  continuous_glBlock.comp (continuous_pi hv)
lemma continuous_gal_copies {V : Vertex K ι} (hv : Continuous V.gal) :
    Continuous (V.copies J).gal :=
  (continuous_glCopies J).comp hv
lemma sigma_split (V : ∀ i, Vertex K (δ i)) (i : ι) :
    (sigma V).reindex (blockSplit δ i) =
      (V i).sum (sigma (fun j : {j // j ≠ i} => V j)) :=
  Vertex.ext (glBlock_split _ _) (MonoidHom.ext fun _ => glBlock_split _ _)
lemma copies_eq_sigma (V : Vertex K ι) :
    V.copies J = (sigma fun _ : J => V).reindex (Equiv.sigmaEquivProd J ι) :=
  Vertex.ext (glCopies_eq_block _ _) (MonoidHom.ext fun _ => glCopies_eq_block _ _)
@[simp]
lemma reindex_symm_reindex (V : Vertex K ι) (e : ι ≃ J) :
    (V.reindex e).reindex e.symm = V :=
  Vertex.ext ((glReindex _).symm_apply_apply _) (MonoidHom.ext fun _ => (glReindex _).symm_apply_apply _)
end Vertex
public class Closure : Prop where
  empty {Q : Prop} {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
      [IsEmpty ι] (V : Vertex K ι) : V.Ready Q
  sum {Q : Prop} {K : IntermediateField ℚ ℂ} {ι J : Type}
      [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]
      {V : Vertex K ι} {W : Vertex K J} :
      V.Ready Q → W.Ready Q → (V.sum W).Ready Q
  reindex {Q : Prop} {K : IntermediateField ℚ ℂ} {ι J : Type}
      [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]
      {V : Vertex K ι} :
      V.Ready Q → ∀ e : ι ≃ J, (V.reindex e).Ready Q
namespace Vertex.Ready
variable [Closure]
lemma sum {V : Vertex K ι} {W : Vertex K J} (hv : V.Ready Q) (hw : W.Ready Q) :
    (V.sum W).Ready Q := Closure.sum hv hw
lemma reindex {V : Vertex K ι} (hv : V.Ready Q) (e : ι ≃ J) :
    (V.reindex e).Ready Q := Closure.reindex hv e
lemma sigma {V : ∀ i, Vertex K (δ i)} (hv : ∀ i, (V i).Ready Q) :
    (Vertex.sigma V).Ready Q := by
  induction h : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    cases isEmpty_or_nonempty ι
    · exact Closure.empty _
    · obtain ⟨i⟩ := ‹Nonempty ι›
      rw [← Vertex.reindex_symm_reindex (Vertex.sigma V) (blockSplit δ i), Vertex.sigma_split]
      apply reindex
      apply sum (hv i)
      refine ih _ ?_ (fun j => hv j) rfl
      rw [← h]
      exact Fintype.card_subtype_lt (x := i) (by simp)
variable (J) in
lemma copies {V : Vertex K ι} (hv : V.Ready Q) :
    (V.copies J).Ready Q := by
  rw [Vertex.copies_eq_sigma]
  exact reindex (sigma (fun _ => hv)) _
end Vertex.Ready
end OAI.NumberTheory.Transcendence.Drive
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
variable {m n p q ι K : Type*} {r s a b : ℝ} {A A' B B' : Matrix m n K}
section rank
variable [Field K] [Fintype n]
theorem rank_add_le (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank := by
  unfold rank
  rw [mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
namespace LowRank
theorem mono (h : LowRank r A) (hrs : r ≤ s) : LowRank s A := le_trans h hrs
theorem nonneg (h : LowRank r A) : 0 ≤ r := le_trans (Nat.cast_nonneg _) h
theorem zero : LowRank 0 (0 : Matrix m n K) := by simp [LowRank]
theorem eq_zero (h : LowRank 0 A) : A = 0 := by
  classical
  have he : A.rank = 0 := by simpa [LowRank] using h
  have hf : A.mulVecLin = 0 :=
    LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp he)
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [zero_mulVec]
  exact DFunLike.congr_fun hf _
theorem width (A : Matrix m n K) : LowRank (Fintype.card n) A :=
  Nat.cast_le.mpr A.rank_le_card_width
theorem height [Fintype m] (A : Matrix m n K) : LowRank (Fintype.card m) A :=
  Nat.cast_le.mpr A.rank_le_card_height
theorem add (h : LowRank r A) (h' : LowRank s B) : LowRank (r+s) (A+B) := by
  have H := (Nat.cast_le (α:=ℝ)).mpr (rank_add_le A B)
  rw [Nat.cast_add] at H
  exact H.trans (add_le_add h h')
theorem mul_right [Fintype p] (h : LowRank r A) (B : Matrix n p K) : LowRank r (A * B) :=
  (Nat.cast_le.mpr (A.rank_mul_le_left B)).trans h
theorem mul_left [Fintype m] (h : LowRank r A) (B : Matrix p m K) : LowRank r (B * A) :=
  (Nat.cast_le.mpr (B.rank_mul_le_right A)).trans h
theorem mul [Fintype p] (A : Matrix m p K) (B : Matrix p n K) :
    LowRank (Fintype.card p) (A * B) :=
  (width A).mul_right B
theorem smul (h : LowRank r A) (c : K) : LowRank r (c • A) := by
  classical
  simpa only [Matrix.mul_smul, Matrix.mul_one] using
    h.mul_right (c • (1 : Matrix n n K))
theorem neg (h : LowRank r A) : LowRank r (-A) := by simpa using h.smul (-1)
theorem sub (h : LowRank r A) (h' : LowRank s B) : LowRank (r+s) (A-B) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg
theorem transpose [Fintype m] (h : LowRank r A) : LowRank r Aᵀ := by
  simpa only [LowRank, rank_transpose] using h
theorem submatrix [Fintype q] (h : LowRank r A) (f : p → m) (g : q → n) :
    LowRank r (A.submatrix f g) :=
  (Nat.cast_le.mpr (A.rank_submatrix_le f g)).trans h
theorem reindex [Fintype q] (h : LowRank r A) (f : m ≃ p) (g : n ≃ q) :
    LowRank r (reindex f g A) := h.submatrix _ _
theorem finset_sum {T : Finset ι} {A : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i ∈ T, LowRank (r i) (A i)) :
    LowRank (∑ i ∈ T, r i) (∑ i ∈ T, A i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem sum [Fintype ι] {A : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i, LowRank (r i) (A i)) :
    LowRank (∑ i, r i) (∑ i, A i) :=
  finset_sum (fun i _ => h i)
theorem vecMulVec (u : m → K) (v : n → K) : LowRank 1 (vecMulVec u v) := by
  simpa only [LowRank, Nat.cast_one] using (Nat.cast_le (α:=ℝ)).mpr (rank_vecMulVec_le u v)
theorem mul_sub_mul [Fintype p] {B B' : Matrix n p K}
    (h : LowRank r (A-A')) (h' : LowRank s (B-B')) :
    LowRank (r+s) (A*B - A'*B') := by
  simpa only [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel] using
    (h.mul_right B).add (h'.mul_left A')
theorem of_cols (P : n → Prop) [DecidablePred P]
    (h : ∀ i j, ¬P j → A i j = 0) :
    LowRank (Fintype.card {j // P j}) A := by
  classical
  let V : Matrix {j // P j} n K := Matrix.of fun j k => if j.val = k then 1 else 0
  suffices A.submatrix id Subtype.val * V = A from this ▸ mul _ V
  apply Matrix.ext; intro i k
  change ∑ j : {j // P j}, A.submatrix id Subtype.val i j * V j k = A i k
  simp only [V, submatrix_apply, id_eq, of_apply]
  by_cases hk : P k
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : {j // P j})]
    · simp
    · intro j _ hj
      rw [if_neg (fun he => hj (Subtype.ext he)), mul_zero]
    · simp
  · rw [h i k hk, Finset.sum_eq_zero]
    intro j _
    rw [if_neg (fun he : j.val = k => hk (he ▸ j.2)), mul_zero]
theorem of_rows [Fintype m] (P : m → Prop) [DecidablePred P]
    (h : ∀ i j, ¬P i → A i j = 0) :
    LowRank (Fintype.card {i // P i}) A := by
  simpa using (of_cols (A:=Aᵀ) P (fun i j => h j i)).transpose
end LowRank
end rank
section small
variable [NormedField K]
theorem norm_mul_le_exp {x y : K} (hx : ‖x‖ ≤ exp a) (hy : ‖y‖ ≤ exp b) :
    ‖x*y‖ ≤ exp (a+b) := by
  rw [norm_mul, Real.exp_add]
  exact mul_le_mul hx hy (norm_nonneg _) (Real.exp_pos _).le
theorem norm_add_le_exp {x y : K} (hx : ‖x‖ ≤ exp a) (hy : ‖y‖ ≤ exp b) :
    ‖x+y‖ ≤ exp (max a b + 1) := by
  rw [Real.exp_add]
  calc
    _ ≤ ‖x‖ + ‖y‖ := norm_add_le _ _
    _ ≤ exp (max a b) + exp (max a b) :=
      add_le_add (hx.trans (Real.exp_le_exp.mpr (le_max_left ..)))
        (hy.trans (Real.exp_le_exp.mpr (le_max_right ..)))
    _ ≤ _ := by
      simpa only [mul_add, mul_one] using
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos (max a b)).le
theorem norm_finset_sum_le_exp {T : Finset ι} {f : ι → K}
    (h : ∀ i ∈ T, ‖f i‖ ≤ exp a) :
    ‖∑ i ∈ T, f i‖ ≤ exp (a + log T.card) := by
  refine (norm_sum_le_of_le T h).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  rcases (Nat.cast_nonneg (α:=ℝ) T.card).eq_or_lt with he|hp
  · rw [← he, zero_mul]
    exact (Real.exp_pos _).le
  · rw [Real.exp_add, Real.exp_log hp, mul_comm]
theorem norm_sum_le_exp [Fintype ι] {f : ι → K} (h : ∀ i, ‖f i‖ ≤ exp a) :
    ‖∑ i, f i‖ ≤ exp (a + log (Fintype.card ι)) :=
  norm_finset_sum_le_exp (fun i _ => h i)
namespace MatSmall
theorem mono (h : MatSmall a A) (hab : a ≤ b) : MatSmall b A :=
  fun i j => (h i j).trans (Real.exp_le_exp.mpr hab)
theorem zero : MatSmall a (0 : Matrix m n K) := by
  intro i j; simpa using (Real.exp_pos a).le
theorem neg (h : MatSmall a A) : MatSmall a (-A) := by
  intro i j; simpa using h i j
theorem add (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (max a b + 1) (A+B) :=
  fun i j => norm_add_le_exp (h i j) (h' i j)
theorem sub (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (max a b + 1) (A-B) := by rw [sub_eq_add_neg]; exact h.add h'.neg
theorem smul (h : MatSmall a A) {c : K} (h' : ‖c‖ ≤ exp b) :
    MatSmall (b+a) (c • A) :=
  fun i j => norm_mul_le_exp h' (h i j)
theorem mul [Fintype n] {B : Matrix n p K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a+b + log (Fintype.card n)) (A*B) := by
  intro i j; rw [Matrix.mul_apply]
  exact norm_sum_le_exp (fun k => norm_mul_le_exp (h i k) (h' k j))
theorem transpose (h : MatSmall a A) : MatSmall a Aᵀ := fun i j => h j i
theorem submatrix (h : MatSmall a A) (f : p → m) (g : q → n) :
    MatSmall a (A.submatrix f g) :=
  fun i j => h (f i) (g j)
theorem reindex (h : MatSmall a A) (f : m ≃ p) (g : n ≃ q) :
    MatSmall a (reindex f g A) := h.submatrix _ _
theorem finset_sum {T : Finset ι} {A : ι → Matrix m n K}
    (h : ∀ i ∈ T, MatSmall a (A i)) :
    MatSmall (a + log T.card) (∑ i ∈ T, A i) := by
  intro i j; rw [Matrix.sum_apply]
  exact norm_finset_sum_le_exp (fun k hk => h k hk i j)
theorem sum [Fintype ι] {A : ι → Matrix m n K} (h : ∀ i, MatSmall a (A i)) :
    MatSmall (a + log (Fintype.card ι)) (∑ i, A i) :=
  finset_sum (fun i _ => h i)
theorem diagonal [DecidableEq m] {f : m → K} (h : ∀ i, ‖f i‖ ≤ exp a) :
    MatSmall a (diagonal f) := by
  intro i j
  rw [diagonal_apply]
  split
  · exact h _
  · simpa using (Real.exp_pos a).le
theorem one [DecidableEq m] : MatSmall 0 (1 : Matrix m m K) := by
  intro i j; rw [one_apply]; split <;> simp
end MatSmall
end small
section near
variable [NormedField K] [Fintype n]
theorem MatSmall.near (h : MatSmall a (A-B)) : Near 0 a A B :=
  ⟨0, LowRank.zero, by simpa⟩
theorem LowRank.near (h : LowRank r (A-B)) (a : ℝ) : Near r a A B :=
  ⟨_, h, by rw [sub_self]; exact MatSmall.zero⟩
namespace Near
theorem mono (h : Near r a A B) (hrs : r ≤ s) (hab : a ≤ b) : Near s b A B := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨X, hX.mono hrs, e.mono hab⟩
theorem nonneg (h : Near r a A B) : 0 ≤ r := by
  obtain ⟨_, hX, _⟩ := h
  exact hX.nonneg
theorem refl (a : ℝ) (A : Matrix m n K) : Near 0 a A A :=
  MatSmall.near (by rw [sub_self]; exact MatSmall.zero)
theorem symm (h : Near r a A B) : Near r a B A := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨-X, hX.neg, by rw [show B-A - -X = -(A-B-X) by abel]; exact e.neg⟩
theorem small (h : Near 0 a A B) : MatSmall a (A-B) := by
  obtain ⟨X, hX, e⟩ := h
  simpa [hX.eq_zero] using e
theorem of_corrected {C : Matrix m n K} (e : MatSmall a (A-C)) (h : LowRank r (C-B)) :
    Near r a A B := ⟨_, h, by simpa⟩
theorem corrected (h : Near r a A B) :
    ∃ C, MatSmall a (A-C) ∧ LowRank r (C-B) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨B+X, by rwa [← sub_sub], by simpa⟩
theorem corrected' (h : Near r a A B) :
    ∃ C, LowRank r (A-C) ∧ MatSmall a (C-B) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨A-X, by simpa, by rwa [sub_right_comm]⟩
theorem trans (h : Near r a A B) (h' : Near s b B B') :
    Near (r+s) (max a b + 1) A B' := by
  obtain ⟨X, hX, e⟩ := h
  obtain ⟨Y, hY, f⟩ := h'
  refine ⟨_, hX.add hY, ?_⟩
  rw [show A-B'-(X+Y) = (A-B-X)+(B-B'-Y) by abel]
  exact e.add f
theorem trans_lowRank (h : Near r a A B) (h' : LowRank s (B-B')) :
    Near (r+s) a A B' := by
  obtain ⟨C, e, hC⟩ := h.corrected
  exact of_corrected e (by simpa using hC.add h')
theorem neg (h : Near r a A A') : Near r a (-A) (-A') := by
  obtain ⟨X, hX, e⟩ := h.symm
  exact ⟨X, hX, by rw [show -A - -A' = A'-A by abel]; exact e⟩
theorem add (h : Near r a A A') (h' : Near s b B B') :
    Near (r+s) (max a b + 1) (A+B) (A'+B') := by
  obtain ⟨X, hX, e⟩ := h
  obtain ⟨Y, hY, f⟩ := h'
  refine ⟨_, hX.add hY, ?_⟩
  rw [show A+B-(A'+B')-(X+Y) = (A-A'-X)+(B-B'-Y) by abel]
  exact e.add f
theorem sub (h : Near r a A A') (h' : Near s b B B') :
    Near (r+s) (max a b + 1) (A-B) (A'-B') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg
theorem smul (h : Near r a A A') {c : K} (h' : ‖c‖ ≤ exp b) :
    Near r (b+a) (c • A) (c • A') := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.smul c, by simpa only [smul_sub] using e.smul h'⟩
theorem transpose [Fintype m] (h : Near r a A A') : Near r a Aᵀ A'ᵀ := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.transpose, by simpa using e.transpose⟩
theorem submatrix [Fintype q] (h : Near r a A A') (f : p → m) (g : q → n) :
    Near r a (A.submatrix f g) (A'.submatrix f g) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.submatrix f g, e.submatrix f g⟩
theorem reindex [Fintype q] (h : Near r a A A') (f : m ≃ p) (g : n ≃ q) :
    Near r a (reindex f g A) (reindex f g A') := h.submatrix _ _
theorem finset_sum {T : Finset ι} {A B : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i ∈ T, Near (r i) a (A i) (B i)) :
    Near (∑ i ∈ T, r i) (a + log T.card) (∑ i ∈ T, A i) (∑ i ∈ T, B i) := by
  unfold Near at h
  choose! X hX e using h
  exact ⟨_, LowRank.finset_sum hX, by
    simpa only [Finset.sum_sub_distrib] using MatSmall.finset_sum e⟩
theorem sum [Fintype ι] {A B : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i, Near (r i) a (A i) (B i)) :
    Near (∑ i, r i) (a + log (Fintype.card ι)) (∑ i, A i) (∑ i, B i) :=
  finset_sum (fun i _ => h i)
theorem mul_right [Fintype p] {B : Matrix n p K} (h : Near r a A A') (hB : MatSmall b B) :
    Near r (a+b + log (Fintype.card n)) (A*B) (A'*B) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_right B, by simpa only [Matrix.sub_mul] using e.mul hB⟩
theorem mul_left [Fintype m] {B : Matrix p m K} (h : Near r a A A') (hB : MatSmall b B) :
    Near r (b+a + log (Fintype.card m)) (B*A) (B*A') := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_left B, by simpa only [Matrix.mul_sub] using hB.mul e⟩
variable [Fintype p] {B B' : Matrix n p K} {e f : ℝ}
theorem mul_cross (h : Near r e A A') (h' : Near s f B B')
    (hA : MatSmall a A') (hB : MatSmall b B) :
    Near (r+s) (max (e+b) (a+f) + log (Fintype.card n) + 1) (A*B) (A'*B') := by
  rw [← max_add_add_right]
  exact (h.mul_right hB).trans (h'.mul_left hA)
theorem error_arithmetic (a b e f d : ℝ) :
    max (e+b+d) (max a e + 1 + f + d) + 1 ≤
      max (e+b) (max (a+f) (e+f)) + d + 2 := by
  rw [max_add_add_right a e f]
  rw [← max_add_add_right _ _ 1]
  exact max_le (by linarith [le_max_left (e+b) (max a e + f)])
    (by linarith [le_max_right (e+b) (max a e + f)])
theorem mul (h : Near r e A A') (h' : Near s f B B')
    (hA : MatSmall a A) (hB : MatSmall b B) :
    Near (r+s) (max (e+b) (max (a+f) (e+f)) + log (Fintype.card n) + 2) (A*B) (A'*B') := by
  obtain ⟨C, hC, rC⟩ := h.corrected
  obtain ⟨D, hD, rD⟩ := h'.corrected
  refine of_corrected ?_ (rC.mul_sub_mul rD)
  have hCs : MatSmall (max a e + 1) C := by simpa using hA.sub hC
  have hsum := (hC.mul hB).add (hCs.mul hD)
  rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel] at hsum
  exact hsum.mono (error_arithmetic ..)
theorem mul_precision {c : ℝ} (h : Near r (a-c) A A') (h' : Near s (b-c) B B')
    (hA : MatSmall a A) (hB : MatSmall b B) (hc : 0 ≤ c) :
    Near (r+s) (a+b + log (Fintype.card n) + 2 - c) (A*B) (A'*B') := by
  refine (h.mul h' hA hB).mono le_rfl ?_
  rw [max_eq_left (show a-c+(b-c) ≤ a+(b-c) by linarith),
      max_eq_left (show a+(b-c) ≤ a-c+b by linarith)]
  linarith
end Near
end near
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Mobile.Graph ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile
open Matrix MatrixApprox
open MvPolynomial (C X eval₂Hom)
open Real (exp log)
variable {B : Type} [Fintype B]
section Skew
variable {R S : Type*} [CommRing R] [CommRing S]
public def skew (f x y : B → R) : B → R :=
  (f ⬝ᵥ x) • y - (f ⬝ᵥ y) • x
theorem dotProduct_skew (f x y : B → R) : f ⬝ᵥ skew f x y = 0 := by
  rw [skew, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, mul_comm, sub_self]
theorem map_skew (σ : R →+* S) (f x y : B → R) :
    σ ∘ (skew f x y) = skew (σ ∘ f) (σ ∘ x) (σ ∘ y) := by
  funext i
  simp [skew, dotProduct]
theorem exists_skew_eq {K : Type*} [Field K] {f : B → K} (hf : f ≠ 0)
    {v : B → K} (hv : f ⬝ᵥ v = 0) : ∃ x y, skew f x y = v := by
  classical
  obtain ⟨i, hi : f i ≠ 0⟩ := Function.ne_iff.mp hf
  exact ⟨Pi.single i (f i)⁻¹, v, by simp [skew, hi, hv]⟩
end Skew
section Norm
variable {K : Type} [NormedField K] {r s : ℝ}
theorem norm_dot_le_exp {x y : B → K} (hx : ∀ i, ‖x i‖ ≤ exp r)
    (hy : ∀ i, ‖y i‖ ≤ exp s) :
    ‖x ⬝ᵥ y‖ ≤ exp (r + s + log (Fintype.card B)) :=
  norm_sum_le_exp fun i => norm_mul_le_exp (hx i) (hy i)
theorem norm_sub_le_exp {x y : K} (hx : ‖x‖ ≤ exp r) (hy : ‖y‖ ≤ exp s) :
    ‖x - y‖ ≤ exp (max r s + 1) :=
  sub_eq_add_neg x y ▸ norm_add_le_exp hx (by simpa only [norm_neg] using hy)
private theorem norm_mul_of_unit {x y : K} (hx : ‖x‖ ≤ exp r)
    (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ exp r := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg x) hy).trans hx
theorem norm_skew {f x y : B → K} (hf : ∀ i, ‖f i‖ ≤ exp r)
    (hx : UnitBound x) (hy : UnitBound y) (i : B) :
    ‖skew f x y i‖ ≤ exp (r + log (Fintype.card B) + 1) := by
  have h {z : B → K} (hz : UnitBound z) :=
    norm_sum_le_exp fun i => norm_mul_of_unit (hf i) (hz i)
  simpa only [max_self] using!
    norm_sub_le_exp (norm_mul_of_unit (h hx) (hy i)) (norm_mul_of_unit (h hy) (hx i))
theorem norm_skew_ultra [IsUltrametricDist K] {f x y : B → K}
    (hf : ∀ i, ‖f i‖ ≤ exp r) (hx : UnitBound x) (hy : UnitBound y) (i : B) :
    ‖skew f x y i‖ ≤ exp r := by
  have h {z : B → K} (hz : UnitBound z) : ‖f ⬝ᵥ z‖ ≤ exp r :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_pos _).le fun i _ =>
      norm_mul_of_unit (hf i) (hz i)
  rw [skew, Pi.sub_apply, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max ..).trans ?_
  rw [norm_neg]
  exact max_le (norm_mul_of_unit (h hx) (hy i)) (norm_mul_of_unit (h hy) (hx i))
end Norm
variable {τ : Type} [Fintype τ]
public abbrev Labels (B : Type) [Fintype B] (c : Config) :=
  Sample B c → B → ZMod c.n
public def family (c : Config) (F : Matrix τ B qbar) (l : Labels B c) : Samples B c where
  label := l
  Param := τ ⊕ (Sample B c × Bool × B)
  η s := skew
    ((fun i => X (Sum.inl i)) ᵥ* F.map C)
    (fun i => X (Sum.inr (s, false, i))) (fun i => X (Sum.inr (s, true, i)))
variable {c : Config} {l : Labels B c}
section Formula
variable {F : Matrix τ B qbar} {K : Type} [Field K]
variable (σ : qbar →+* K)
@[simp] theorem family_label (F : Matrix τ B qbar) (l : Labels B c) :
    (family c F l).label = l := rfl
private theorem family_apply (u : (family c F l).Param → K) (s : Sample B c) :
    (family c F l).atPlace σ u s =
      skew ((fun i => u (Sum.inl i)) ᵥ* F.map σ)
        (fun i => u (Sum.inr (s, false, i))) (fun i => u (Sum.inr (s, true, i))) := by
  change τ ⊕ (Sample B c × Bool × B) → K at u
  change eval₂Hom σ u ∘ skew _ _ _ = _
  rw [map_skew]
  congr 1 <;> funext i <;>
    simp only [Function.comp_apply, vecMul, dotProduct, map_apply, map_sum, map_mul,
      MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]
theorem family_dot (hF : F ≠ 0) (u : (family c F l).Param → K) :
    ∃ t : τ → K, t ᵥ* F.map σ ≠ 0 ∧ ∀ s,
      (t ᵥ* F.map σ) ⬝ᵥ ((family c F l).atPlace σ u s) = 0 := by
  classical
  simp only [family_apply]
  by_cases h : (fun i => u (Sum.inl i)) ᵥ* F.map σ ≠ 0
  · exact ⟨_, h, fun s => dotProduct_skew ..⟩
  obtain ⟨i, j, hij⟩ : ∃ i j, F i j ≠ 0 := by
    by_contra! h0
    exact hF (Matrix.ext h0)
  refine ⟨Pi.single i 1, ?_, ?_⟩
  · rw [single_vecMul, one_smul]
    exact Function.ne_iff.mpr ⟨j, (map_ne_zero σ).mpr hij⟩
  · simp [not_ne_iff.mp h, skew]
theorem family_surj (l : Labels B c)
    {t : τ → K} (ht : t ᵥ* F.map σ ≠ 0) {v : Sample B c → B → K}
    (hv : ∀ s, (t ᵥ* F.map σ) ⬝ᵥ v s = 0) :
    ∃ u, (family c F l).atPlace σ u = v := by
  choose x y h using fun s => exists_skew_eq ht (hv s)
  use Sum.elim t (fun i => cond i.2.1 (y i.1 i.2.2) (x i.1 i.2.2))
  funext s
  erw [family_apply]
  exact h s
end Formula
section Size
variable {F : Matrix τ B qbar} {K : Type} [NormedField K]
variable (σ : qbar →+* K)
variable {u : (family c F l).Param → K} {r : ℝ}
theorem family_bound (hF : ∀ i j, ‖σ (F i j)‖ ≤ exp r) (hu : UnitBound u)
    (s : Sample B c) (j : B) :
    ‖(family c F l).atPlace σ u s j‖ ≤
      exp (r + log (Fintype.card τ) + log (Fintype.card B) + 1) := by
  rw [family_apply]
  refine norm_skew ?_ (fun i => hu _) (fun i => hu _) _
  intro i
  rw [vecMul, dotProduct_comm]
  exact norm_sum_le_exp fun j => norm_mul_of_unit (hF _ _) (hu _)
theorem family_bound_ultra [IsUltrametricDist K]
    (hF : ∀ i j, ‖σ (F i j)‖ ≤ exp r) (hu : UnitBound u)
    (s : Sample B c) (j : B) :
    ‖(family c F l).atPlace σ u s j‖ ≤ exp r := by
  rw [family_apply]
  refine norm_skew_ultra ?_ (fun i => hu _) (fun i => hu _) _
  intro i
  rw [vecMul, dotProduct_comm]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_pos _).le fun j _ =>
    norm_mul_of_unit (hF _ _) (hu _)
end Size
public abbrev graph (c : Config) (f : B → qbar) : Labels B c → Samples B c :=
  family c (replicateRow Unit f)
variable {f : B → qbar}
section Graph
variable {K : Type} [Field K]
variable (σ : qbar →+* K)
theorem graph_dot (u : (graph c f l).Param → K) (s : Sample B c) :
    (σ ∘ f) ⬝ᵥ (graph c f l).atPlace σ u s = 0 := by
  rw [family_apply, show
      (fun i => u (Sum.inl i)) ᵥ* (replicateRow Unit f).map σ =
        u (Sum.inl ()) • (σ ∘ f)
      by ext; simp [vecMul, dotProduct]]
  rw [skew, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      smul_dotProduct, smul_dotProduct]
  simp only [smul_eq_mul]
  ring
omit [Fintype B] in
theorem postcomp_ne_zero (hf : f ≠ 0) : σ ∘ f ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hf
  exact Function.ne_iff.mpr ⟨i, (map_ne_zero σ).mpr hi⟩
theorem graph_surj (l : Labels B c) (hf : f ≠ 0) {v : Sample B c → B → K}
    (hv : ∀ s, (σ ∘ f) ⬝ᵥ v s = 0) :
    ∃ u, (graph c f l).atPlace σ u = v := by
  have e : (1 : Unit → K) ᵥ* (replicateRow Unit f).map σ = σ ∘ f := by
    ext; simp [vecMul, dotProduct]
  refine family_surj (t := 1) σ l ?_ ?_
  · exact e ▸ postcomp_ne_zero σ hf
  · exact e ▸ hv
end Graph
section Projection
variable {K : Type} [NormedField K] {g : B → K}
theorem correct (w : B → K) {i : B} (hi : g i ≠ 0) :
    ∃ v, g ⬝ᵥ v = 0 ∧ (∀ j, j ≠ i → v j = w j) ∧
      ∀ j, ‖v j - w j‖ ≤ ‖(g ⬝ᵥ w) / g i‖ := by
  classical
  refine ⟨w - Pi.single i ((g ⬝ᵥ w) / g i), ?_, ?_, ?_⟩
  · rw [dotProduct_sub, dotProduct_single, mul_div_cancel₀ _ hi, sub_self]
  · intro j h
    simp [h]
  · intro j
    by_cases h : j = i <;> simp [h]
    positivity
end Projection
variable [DecidableEq B]
theorem P_sumPoint (P : GL B ℂ) (n : ℕ) (z : B → ℂ) (x : B → ℤ) :
    P.val *ᵥ SumPoint P n z x = z + P.val *ᵥ frac n x := by
  rw [SumPoint, mulVec_add, mulVec_mulVec, Units.mul_inv, one_mulVec]
private theorem reflection {f : B → ℂ} (hf : f ≠ 0) :
    ∃ (i : B) (T : GL B ℂ), GLBound 0 T ∧
      ∀ v, f ⬝ᵥ v = (-f i) * (T.val *ᵥ v) i := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hf
  have : Nonempty B := ⟨k⟩
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_max_image Finset.univ (fun i => ‖f i‖) Finset.univ_nonempty
  simp only [Finset.mem_univ, true_implies] at hi
  have hpos : 0 < ‖f i‖ := (norm_pos_iff.mpr (show f k ≠ 0 from hk)).trans_le (hi k)
  have hn := norm_pos_iff.mp hpos
  let g := (-f i)⁻¹ • f
  have he : g i = -1 := by simp [g, hn]
  let T := updateRow 1 i g
  have ht (x) : T *ᵥ x = x + Pi.single i (g ⬝ᵥ x - x i) := by
    unfold T
    rw [updateRow_mulVec, one_mulVec]
    ext j
    by_cases h : j = i <;> simp [h]
  have ht2 : T * T = 1 := by
    apply mulVec_injective
    funext x
    rw [← mulVec_mulVec, one_mulVec]
    unfold T at ht ⊢
    rw [updateRow_mulVec, one_mulVec, ht, dotProduct_add, dotProduct_single, he]
    ext j
    by_cases h : j = i <;> simp [h]
  have hb : MatSmall 0 T := by
    intro j k
    unfold T
    rw [Real.exp_zero]
    rcases eq_or_ne j i with rfl|h
    · rw [updateRow_self]
      simp only [g, Pi.smul_apply, smul_eq_mul, norm_div, norm_neg, ← div_eq_inv_mul]
      exact (div_le_one hpos).mpr (hi k)
    · rw [updateRow_ne h, Matrix.one_apply]
      split <;> simp
  refine ⟨i, ⟨T, T, ht2, ht2⟩, ⟨hb, hb⟩, fun v => ?_⟩
  change _ = (-f i) * (T i ⬝ᵥ v)
  unfold T g
  rw [updateRow_self, smul_dotProduct, smul_eq_mul, mul_inv_cancel_left₀ (neg_ne_zero.mpr hn)]
public def Samples.GridAligned (z : Samples B c) (P : GL B ℂ) (r U : ℝ) : Prop :=
  ∃ (u : z.Param → ℂ) (x : Sample B c → B → ℤ) (M : GL B ℂ)
      (grid : B → Fin (c.D B) → ℂ),
    (∀ s i, ‖z.atPlace refHom u s i‖ ≤ exp c.ℓ) ∧
    (∀ s, reduce c.n (x s) = z.label s) ∧
    (∀ s i, ‖frac c.n (x s) i‖ ≤ exp r) ∧
    GLBound c.ℓ M ∧
    (∀ s i, (M.val *ᵥ SumPoint P c.n (z.atPlace refHom u s) (x s)) i = grid i (s i)) ∧
    (∀ i j, ‖grid i j‖ ≤ exp c.ℓ) ∧
    (∀ i j j', j ≠ j' → exp (-U) ≤ ‖grid i j - grid i j'‖)
theorem Samples.GridAligned.good {z : Samples B c} {P : GL B ℂ}
    (h : z.GridAligned P c.s c.ℓ) : z.Good P := by
  obtain ⟨u, x, M, g, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨u, x, M.val, g, h1, h2, h3, h4.1, h5, h6, h7⟩
theorem exists_good_graph {R r U : ℝ} {P : GL B ℂ}
    (hr : r ≤ R) (hR : 1 ≤ R) (hb : log (Fintype.card B) ≤ R)
    (hell : 10 * R ≤ c.ℓ)
    (hP : GLBound R P)
    (hf : f ≠ 0) (hfr : ∀ i, ‖refHom (f i)‖ ≤ exp R)
    (x : Fin (c.D B) → B → ℤ) (hx : ∀ j i, ‖frac c.n (x j) i‖ ≤ exp r)
    (hsep : ∀ j k, j ≠ k → exp (R - U) ≤
      ‖(refHom ∘ f) ⬝ᵥ (P.val *ᵥ frac c.n (x j)) -
       (refHom ∘ f) ⬝ᵥ (P.val *ᵥ frac c.n (x k))‖) :
    ∃ l : Labels B c,
      (∀ s, ∃ j, l s = reduce c.n (x j)) ∧ (graph c f l).GridAligned P r U := by
  obtain ⟨i, T, hT, ht⟩ := reflection (postcomp_ne_zero refHom hf)
  let z j := P.val *ᵥ frac c.n (x j)
  let a j := (T.val *ᵥ z j) i
  let grid (s : Sample B c) (k : B) := a (s k)
  let v s := (T⁻¹).val *ᵥ grid s - z (s i)
  have hv (s) : (refHom ∘ f) ⬝ᵥ v s = 0 := by
    rw [ht]
    simp [v, mulVec_sub, grid, a]
  have hz j k : ‖z j k‖ ≤ exp (3 * R) :=
    (norm_dot_le_exp (hP.1 k) (hx j)).trans (Real.exp_le_exp.mpr (by linarith only [hr, hb]))
  have ha j : ‖a j‖ ≤ exp (4 * R) :=
    (norm_dot_le_exp (hT.1 i) (hz j)).trans (Real.exp_le_exp.mpr (by linarith only [hb]))
  let l (s : Sample B c) := reduce c.n (x (s i))
  obtain ⟨u, hu⟩ := graph_surj refHom l hf hv
  refine ⟨l, (fun s => ⟨s i, rfl⟩), u, (fun s => x (s i)), T * P, (fun _ => a),
    ?_, (fun _ => rfl), (fun s => hx (s i)), ?_, ?_, ?_, ?_⟩
  · intro s k
    rw [hu]
    have h : ‖((T⁻¹).val *ᵥ grid s) k‖ ≤ exp (5 * R) :=
      (norm_dot_le_exp (y := grid s) (hT.2 k) (fun i => ha _)).trans
        (Real.exp_le_exp.mpr (by linarith only [hb]))
    refine (norm_sub_le_exp h (hz _ _)).trans (Real.exp_le_exp.mpr ?_)
    rw [max_eq_left (by linarith only [hR])]
    linarith only [hR, hell]
  · constructor
    · exact (MatSmall.mul hT.1 hP.1).mono (by linarith only [hR, hb, hell])
    · rw [_root_.mul_inv_rev]
      exact (MatSmall.mul hP.2 hT.2).mono (by linarith only [hR, hb, hell])
  · intro s k
    rw [hu, Units.val_mul, ← mulVec_mulVec, P_sumPoint]
    change (T.val *ᵥ (v s + z (s i))) k = _
    simp [v, grid]
  · intro _ j
    exact (ha _).trans (Real.exp_le_exp.mpr (by linarith only [hR, hell]))
  · intro _ j k hj
    have h := hsep j k hj
    rw [ht, ht, ← mul_sub, norm_mul, norm_neg, sub_eq_add_neg R, Real.exp_add] at h
    exact le_of_mul_le_mul_left (h.trans
      (mul_le_mul_of_nonneg_right (hfr i) (norm_nonneg _))) (Real.exp_pos _)
end OAI.NumberTheory.Transcendence.Mobile
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.Kalman.Reach ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Kalman
open Arith Matrix
public def ReachLaw : Prop :=
  ∀ᶠ s in Filter.atTop,
  ∀ (p : Nat.Primes), p.val ≤ s →
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K], Module.finrank ℚ K ≤ 2 ^ s →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι ^ 2 ≤ s →
  ∀ (gal : GK K →* GL ι (ZMod (level s p))), Continuous gal →
  ∀ e, ∃ d : ℕ, (d:ℝ) ≤ Real.exp ((s:ℝ)^2) ∧
    Win s p K gal e d {x | (fun i => project s p (x i)) ∈ reachable s p K gal e}
variable {s : ℕ} {p : Nat.Primes} {K : IntermediateField ℚ ℂ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {gal : GK K →* GL ι (ZMod (level s p))} {e : ι → ℤ}
lemma self_mem_reachable :
    (fun i => (e i : ZMod (primary s p))) ∈ reachable s p K gal e := by
  apply Submodule.subset_span
  refine ⟨1, ?_⟩
  simp
lemma project_mul_mem {v : ι → ℤ}
    (h : (fun i => (v i : ZMod (primary s p))) ∈ reachable s p K gal e) (t : ℕ) :
    (fun i => project s p (t * (v i : ZMod (level s p)))) ∈ reachable s p K gal e := by
  simp only [map_mul, map_natCast, map_intCast]
  exact Submodule.smul_mem _ (t : ZMod (primary s p)) h
end OAI.NumberTheory.Transcendence.MixedTate.Kalman
end
end
end

namespace OAI.MT
public def M1 : Prop := OAI.NumberTheory.Transcendence.MixedTate.Kalman.ReachLaw → OAI.NumberTheory.Transcendence.MixedTate.Kalman.ControlLaw
end OAI.MT
namespace OMA.R_RiemannZetaValues_irrational_odd_R3
def H1 : Prop := OAI.MT.M1
def H2 : Prop := OAI.MT.M1 → ∀ (n : ℕ), 0 < n → ∃ x : ℝ, Irrational x ∧ riemannZeta (2 * (n : ℂ) + 1) = (x : ℂ)
theorem main : H1 → H2 → type_of% @RiemannZetaValues.irrational_odd :=
  fun h1 h2 => h2 h1
end OMA.R_RiemannZetaValues_irrational_odd_R3
