import OMAReductions.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Labels ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor
open scoped Classical
open Filter Topology
open scoped Pointwise
variable {K S S' I X : Type} [Field K]
variable {Y J : Type}
section
variable [Finite I] [Finite J] [Finite X] [Finite Y]
namespace Raw
variable (K)
lemma label_drop {f : I → S} {g : J → S} (hs : Set.range g ⊆ Set.range f) [Nonempty X] :
    (label K f X).obj.Res (label K g X).obj := by
  rcases isEmpty_or_nonempty J with h|h
  · refine Obj.Res.pure (label_ne _ _ _) ?_
    exact ((Layout.shared g X).pure_const (1 : K)).congr (by
      intro x
      change _ = shared _ _ _ x
      simp [shared])
  let := Fintype.ofFinite X
  let := Fintype.ofFinite I
  choose j hj using fun k => hs (Set.mem_range_self (f := g) k)
  let := Fintype.ofFinite J
  have : Nonempty I := Nonempty.map j inferInstance
  have hf : ((Layout.shared f X).prod (Layout.shared g X)).Local (Layout.shared g X)
      (fun a k => a.1 (j k)) :=
    fun _ _ _ e k t => e.1 (j k) (t.trans (hj k).symm)
  apply Obj.res_obj.mpr
  change (Layout.shared f X).Res (shared I X K) _ (shared J X K)
  rw [Layout.res_iff]
  refine ⟨_, Layout.pure_eq hf (Layout.local_snd _ _), ?_⟩
  intro y
  rw [Layout.sum_shared_mul]
  simpa using Layout.sum_shared_mul
    (fun z : J → X => if z = y then (1 : K) else 0)
lemma label_inj (f : I → S) (e : X ↪ Y) :
    (label K f Y).obj.Res (label K f X).obj := by
  have hf : (Layout.shared f X).Local (Layout.shared f Y) (fun a i => e (a i)) :=
    fun _ _ _ g i t => congrArg _ (g i t)
  apply Obj.res_obj.mpr
  change (Layout.shared f Y).Res (shared I Y K) _ (shared I X K)
  have k : shared I X K = fun a => shared I Y K (fun i => e (a i)) := by
    ext; simp [shared]
  rw [k]
  exact Layout.res_pull _ hf
lemma label_le_bits (f : I → S) [Nonempty X] [Nonempty Y] (h : bits X ≤ bits Y) :
    (label K f Y).obj.Res (label K f X).obj := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [bits_le_iff, rpow_bits, Nat.cast_le] at h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  exact label_inj _ _ e
lemma edge_label (a b : S) :
    (edge K a b X).obj = (label K (fun i : Bool => if i then b else a) X).obj := by
  refine (obj_eq.mpr (.inl ⟨Equiv.boolArrowEquivProd X, ?_, ?_⟩)).symm
  · exact fun _ _ _ h => ⟨h false,h true⟩
  · intro x
    change shared Bool X K x = wire X K (x false,x true)
    simp [shared, wire, eq_comm]
lemma edge_symm (a b : S) :
    (edge K a b X).obj = (edge K b a X).obj := by
  refine obj_eq.mpr (.inl ⟨Equiv.prodComm _ _, fun _ _ _ h => ⟨h.2,h.1⟩, ?_⟩)
  rintro ⟨x,y⟩
  change wire X K (x,y) = wire X K (y,x)
  simp [wire, eq_comm]
end Raw
end
lemma bits_two : bits (Fin 2) = 1 := by norm_num [bits]
namespace Price
variable [Finite I] [Finite J] [Finite X] (p : Price K S)
lemma width_mono {f : I → S} {g : J → S} (h : Set.range f ⊆ Set.range g) :
    p.width f ≤ p.width g :=
  p.res (Raw.label_drop _ h)
lemma d_width (g : I → S) (i j : I) : p.d (g i) (g j) ≤ p.width g := by
  rw [d,Raw.edge_label]
  refine p.width_mono ?_
  rintro _ ⟨b,rfl⟩
  dsimp only
  split <;> exact Set.mem_range_self _
lemma d_symm (a b) : p.d a b = p.d b a := by
  rw [d,d,Raw.edge_symm]
lemma label [Nonempty X] (g : I → S) :
    p (Raw.label K g X).obj = p.width g * bits X := by
  by_contra hx
  have hp := abs_pos.mpr (sub_ne_zero.mpr hx)
  obtain ⟨n, hn⟩ := exists_nat_gt
    (p.width g / |p (Raw.label K g X).obj - p.width g * bits X|)
  rw [div_lt_iff₀ hp, ← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul] at hn
  let m := ⌊n * bits X⌋₊
  have lo : (m:ℝ) ≤ n * bits X :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _))
  have hi : n * bits X ≤ m + 1 := (Nat.lt_floor_add_one _).le
  have h1 : m * p.width g ≤ n * p (Raw.label K g X).obj := by
    rw [width, ← p.pow, ← p.pow, Raw.label_pow, Raw.label_pow]
    apply p.res
    apply Raw.label_le_bits
    simpa [bits_fun,bits_two]
  have h2 : n * p (Raw.label K g X).obj ≤ ↑(m + 1 : ℕ) * p.width g := by
    rw [width, ← p.pow, ← p.pow, Raw.label_pow, Raw.label_pow]
    apply p.res
    apply Raw.label_le_bits
    simpa [bits_fun,bits_two]
  push_cast at h2
  apply hn.not_ge
  rw [abs_le]
  constructor <;> linarith only [h1, h2, mul_le_mul_of_nonneg_right lo (p.width_nonneg g),
    mul_le_mul_of_nonneg_right hi (p.width_nonneg g)]
lemma edge [Nonempty X] (a b : S) :
    p (Raw.edge K a b X).obj = p.d a b * bits X := by
  rw [d,Raw.edge_label,Raw.edge_label,p.label]
  rfl
end Price
lemma Raw.select [Finite I] [Finite X] [Fintype J] [Nonempty J]
    (g : I → S) (r : Raw K S) (hr : r.lay.supp ⊆ Set.range g)
    (L : Layout S X) (hL : L.supp ⊆ Set.range g)
    (u : J → X → K) (hu : ∀ j, r.obj.Res (Raw.of L (u j)).obj) :
    (r.obj * (Raw.label K g J).obj).Res (Raw.of L (∑ j, u j)).obj := by
  let s := (Set.finite_range g).toFinset
  have e : (s : Set S) = Set.range g := Set.Finite.coe_toFinset _
  have sub : Set.range (fun i : s => (i : S)) ⊆ Set.range g := by
    rintro _ ⟨i,rfl⟩
    rw [← e]
    exact i.2
  refine ((Obj.Res.refl _).mul (Raw.label_drop _ sub)).trans ?_
  rw [← Raw.prod_obj, Obj.res_obj, show ∑ j, u j = fun x => ∑ j, u j x by ext; simp]
  exact Layout.res_sum_shared s (hr.trans (le_of_eq e.symm)) (hL.trans (le_of_eq e.symm))
    (fun j => Obj.res_obj.mp (hu j))
lemma Raw.format [Finite I] (g : I → S) (r : Raw K S) [Nonempty r.X]
    (hr : r.lay.supp ⊆ Set.range g) :
    (label K g r.X).obj.Res r.obj := by
  let := Fintype.ofFinite r.X
  let u (x y : r.X) := (if y = x then (1:K) else 0) * r.val x
  have h (x) : (Raw.one K S).obj.Res (Raw.of r.lay (u x)).obj :=
    Obj.Res.pure one_ne_zero ((Layout.pure_eq r.lay.local_id
      (r.lay.local_const _ x)).mul (r.lay.pure_const _))
  have e : ∑ x, u x = r.val := by ext; simp [u]
  have a := Raw.select g (Raw.one K S) (by
      rintro _ ⟨x,y,n⟩
      exact (n trivial).elim) r.lay hr u h
  rw [one_obj,one_mul,e] at a
  exact a
lemma Price.cost [Finite I] (p : Price K S) (r : Raw K S) (g : I → S)
    (hr : r.lay.supp ⊆ Set.range g) :
    p r.obj ≤ p.width g * bits r.X := by
  by_cases z : r.obj = 0
  · rw [z,p.zero]; exact mul_nonneg (p.width_nonneg g) (bits_nonneg _)
  obtain ⟨x,_⟩ := r.exists_ne z
  have : Nonempty r.X := ⟨x⟩
  rw [← p.label]
  exact p.res (r.format g hr)
public def coin (K S : Type) [Field K] [Finite S] : Obj K S :=
  (Raw.label K id (Fin 2)).obj
section Compare
variable [Finite S]
lemma coin_ne : coin K S ≠ 0 := Raw.label_ne _ _ _
lemma coin_large (x : Obj K S) :
    ∀ᶠ n in atTop, ((coin K S)^n).Res x := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  by_cases z : r.obj = 0
  · exact Eventually.of_forall (fun _ => by rw [z]; exact Obj.Res.zero _)
  obtain ⟨i,_⟩ := r.exists_ne z
  have : Nonempty r.X := ⟨i⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (bits r.X))]
    with n hn
  rw [coin,Raw.label_pow]
  refine Obj.Res.trans ?_ (r.format id (by simp))
  apply Raw.label_le_bits
  simpa [bits_fun,bits_two]
lemma coin_unit : Tropical.IsPowerUnit Menu.R (Menu.single (coin K S) coin_ne) := by
  intro m
  obtain ⟨n,hn⟩ := (eventually_all.mpr (fun x : m => coin_large (x : Obj K S))).exists
  exact ⟨n,Dominated.tx (fun x hx => ⟨_,Set.pow_mem_pow (Set.mem_singleton _),hn ⟨x,hx⟩⟩)⟩
lemma AsymptoticOrder.of_prices (U V : Set (Obj K S)) (hu : U.Finite) (hu' : Live U)
    (hv : V.Finite) (hv' : Live V)
    (h : ∀ (p : Price K S) x, x ∈ U → ∃ y ∈ V, p x ≤ p y) :
    AsymptoticOrder U V :=
  Menu.compare_of_unit coin_ne coin_unit (m := ⟨U,hu,hu'⟩) (n := ⟨V,hv,hv'⟩)
    (fun p => p.pay_le_pay.mpr (h p))
end Compare
lemma relay [Finite X] [Fintype I] [Finite Y] (t : X → K)
    (L M : Layout S X)
    (c : I → X → Y) (a b : I → S)
    (hold : ∀ i, L.At (b i) (c i)) (hnew : ∀ i, M.At (a i) (c i))
    (hsep : ∀ x y, (∀ i, c i x = c i y) → x = y) :
    ((Raw.of L t).obj * ∏ i, (Raw.edge K (a i) (b i) Y).obj).Res
      (Raw.of M t).obj := by
  let := Fintype.ofFinite X
  let E := fun i => Raw.edge K (a i) (b i) Y
  let q := (Raw.of L t).prod (Raw.pi E)
  rw [← Raw.pi_obj E, ← Raw.prod_obj, Obj.res_obj]
  change q.lay.Res q.val M t
  let f : X × X → q.X := fun p => (p.2, fun i => (c i p.1,c i p.2))
  have hf : (M.prod L).Local q.lay f := by
    intro s x y e
    refine ⟨e.2,fun i => ⟨?_,?_⟩⟩
    · rintro rfl; exact hnew i _ _ e.1
    · rintro rfl; exact hold i _ _ e.2
  have k (x y : X) : q.val (f (x,y)) = t y * (if x = y then 1 else 0) := by
    change t y * ∏ i, (if c i x = c i y then (1:K) else 0) = _
    rw [Finset.prod_boole]
    simp [show (∀ i, c i x = c i y) ↔ x = y from ⟨hsep x y,by rintro rfl; simp⟩]
  simpa [k] using Layout.res_pull_contract q.val hf ((M.prod L).pure_const 1)
namespace Price
variable (p : Price K S)
lemma relay_cost [Finite X] [Fintype I] [Finite Y] [Nonempty Y]
    (t : X → K) (L M : Layout S X)
    (c : I → X → Y) (a b : I → S)
    (hold : ∀ i, L.At (b i) (c i)) (hnew : ∀ i, M.At (a i) (c i))
    (hsep : ∀ x y, (∀ i, c i x = c i y) → x = y) :
    p (Raw.of M t).obj ≤ p (Raw.of L t).obj + (∑ i, p.d (a i) (b i)) * bits Y := by
  refine (p.res (relay t L M c a b hold hnew hsep)).trans ((p.mul_le _ _).trans ?_)
  gcongr
  exact (p.prod_le _ _).trans (by simp only [p.edge, Finset.sum_mul]; rfl)
lemma pure_cost (r : Raw K S) (h : r.lay.Pure r.val) : p r.obj = 0 :=
  le_antisymm ((p.res (Obj.Res.pure one_ne_zero h)).trans p.one.le) (p.nonneg _)
lemma colocate (x : Obj K S') (a : S) :
    p (Obj.map (fun _ => a) x) = 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  rw [← Raw.map_obj]
  apply p.pure_cost
  have h : (r.lay.map (fun _ => a)).At a r.val :=
    fun _ _ e => congrArg r.val (r.lay.separate (fun i => e i rfl))
  exact h.pure
lemma width_star [Fintype I] (g : I → S) (a : S) :
    p.width g ≤ ∑ i, p.d a (g i) := by
  let r := Raw.label K g (Fin 2)
  let c (i : I) (x : I → Fin 2) := x i
  have h (i : I) : r.lay.At (g i) (c i) := fun _ _ e => e i rfl
  refine (p.relay_cost r.val (r.lay.map (fun _ => a)) r.lay c g (fun _ => a)
    (fun i => (h i).map _) h (fun _ _ e => funext e)).trans ?_
  change p (Obj.map (fun _ => a) r.obj) + _ ≤ _
  simp_rw [p.colocate, zero_add, bits_two, mul_one]
  exact le_of_eq (Finset.sum_congr rfl (fun i _ => p.d_symm _ _))
lemma move (r : Raw K S') (s : Finset S') (hs : r.lay.supp ⊆ s) (f g : S' → S) :
    p (Obj.map f r.obj) ≤ p (Obj.map g r.obj) + (∑ i ∈ s, p.d (f i) (g i)) * bits r.X := by
  by_cases z : r.obj = 0
  · rw [z,map_zero,map_zero,p.zero,zero_add]
    exact mul_nonneg (Finset.sum_nonneg (fun _ _ => p.d_nonneg ..)) (bits_nonneg _)
  obtain ⟨x,_⟩ := r.exists_ne z
  have : Nonempty r.X := ⟨x⟩
  let c (i : s) (x : r.X) := (r.lay.coord i x).out
  have h (i : s) : r.lay.At i (c i) := (r.lay.at_coord i).then_apply _
  have k (y z : r.X) (e : ∀ i, c i y = c i z) : y = z := by
    refine r.lay.separate (fun i => ?_)
    by_cases hi : i ∈ r.lay.supp
    · rw [← r.lay.coord_eq_iff]
      simpa only [c,Layout.coord_out] using congrArg (r.lay.coord i) (e ⟨i,hs hi⟩)
    exact r.lay.rel_of_notMem hi y z
  rw [← Finset.sum_attach]
  exact p.relay_cost r.val (r.lay.map g) (r.lay.map f) c (fun i => f i) (fun i => g i)
    (fun i => (h i).map g) (fun i => (h i).map f) k
lemma empty_sites [IsEmpty S] (x : Obj K S) : p x = 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  by_cases z : r.obj = 0
  · rw [z,p.zero]
  obtain ⟨i,_⟩ := r.exists_ne z
  exact p.pure_cost r ((r.lay.pure_const (r.val i)).congr (fun _ =>
    congrArg r.val (r.lay.separate (by simp))))
lemma bound (D : S → S → ℝ) (x : Obj K S) :
    ∃ (M : ℝ) (s : Finset S), ∀ p : Price K S,
      (∀ a ∈ s, ∀ b ∈ s, p.d a b ≤ D a b) → p x ≤ M := by
  rcases isEmpty_or_nonempty S with e | ⟨⟨a⟩⟩
  · exact ⟨0, ∅, fun p _ => (p.empty_sites _).le⟩
  obtain ⟨r,rfl⟩ := x.exists_rep
  let s := r.lay.finite_supp.toFinset
  refine ⟨(∑ i ∈ s, D i a) * bits r.X, insert a s, fun p h => ?_⟩
  have k := p.move r s (by simp [s]) id (fun _ => a)
  rw [Obj.map_id,p.colocate,zero_add] at k
  exact k.trans (mul_le_mul_of_nonneg_right
    (Finset.sum_le_sum (fun _ hi => h _ (Finset.mem_insert_of_mem hi) _ (by simp)))
    (bits_nonneg _))
lemma compact (D : S → S → ℝ) :
    IsCompact {p : Price K S | ∀ a b, p.d a b ≤ D a b} := by
  apply compact_of
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun a =>
      isClosed_iInter (fun b => isClosed_le (continuous_d a b) continuous_const))
  · intro x
    obtain ⟨_,_,h⟩ := bound D x
    exact ⟨_,fun p hp => h p (fun a _ b _ => hp a b)⟩
lemma ultralimit {A : Type*} (D : S → S → ℝ) (f : A → Price K S) (l : Ultrafilter A)
    (h : ∀ a b, ∀ᶠ i in (l : Filter A), (f i).d a b ≤ D a b) :
    ∃ p, Tendsto f (l : Filter A) (𝓝 p) := by
  have lim (x) : ∃ v, Tendsto (fun i => f i x) (l : Filter A) (𝓝 v) := by
    obtain ⟨M,s,hM⟩ := bound D x
    have ev : ∀ᶠ i in (l : Filter A), ∀ a ∈ s, ∀ b ∈ s, (f i).d a b ≤ D a b :=
      (eventually_all_finset _).mpr (fun a _ =>
        (eventually_all_finset _).mpr (fun b _ => h a b))
    obtain ⟨v,_,k⟩ := isCompact_Icc.ultrafilter_le_nhds
      (s := Set.Icc 0 M) (l.map (fun i => f i x))
      (le_principal_iff.mpr (ev.mono (fun i hi => ⟨(f i).nonneg _,hM _ hi⟩)))
    exact ⟨_,k⟩
  choose v hv using lim
  have t : Tendsto (fun i => (f i : Obj K S → ℝ)) (l : Filter A) (𝓝 v) :=
    tendsto_pi_nhds.mpr hv
  exact ⟨⟨v,closed.mem_of_tendsto t (Eventually.of_forall (fun i => (f i).spec))⟩,
    tendsto_subtype_rng.mpr t⟩
end Price
section Sum
variable [Finite I] [Finite X] [Fintype J] [Nonempty J]
lemma tx_sum (L : Layout S X) (t : J → X → K)
    (g : I → S) (h : L.supp ⊆ Set.range g)
    (V : Set (Obj K S)) (hl : Live V)
    (hV : ∀ j, (Raw.of L (t j)).obj * (Raw.label K g J).obj ∈ V) :
    AsymptoticOrder {(Raw.of L (∑ j, t j)).obj} V := by
  apply tx_of_exact hl
  intro ε he
  obtain ⟨n,hn,hcard⟩ :=
    ((eventually_gt_atTop 0).and (eventually_bits_types J he)).exists
  let w (f : Fin n → J) := tpi (fun i => t (f i))
  have eq (f) : (Raw.of (L.pow n) (w f)).obj = ∏ i, (Raw.of L (t (f i))).obj :=
    Raw.pi_obj (fun i => Raw.of L (t (f i)))
  refine ⟨n,hn,(Raw.of L (∑ j, t j)).power n, Raw.power_obj ..,
    J → Fin (n+1), inferInstance, inferInstance, hcard,
    fun a => ∑ f, if wordType f = a then w f else 0, ?_, ?_⟩
  · intro x
    change ∏ i, (∑ j, t j) (x i) = ∑ _, _
    rw [show (∑ j, t j) = fun y => ∑ j, t j y by ext; simp, Fintype.prod_sum]
    simp only [Finset.sum_apply]
    rw [Finset.sum_comm]
    simp [w,ite_apply]
  intro a
  obtain ⟨f,hf⟩ : ∃ f : Fin n → J, ∀ b, wordType b = a → wordType f = a := by
    by_cases k : ∃ f : Fin n → J, wordType f = a
    · exact ⟨_,fun _ _ => k.choose_spec⟩
    · exact ⟨Classical.ofNonempty,fun _ q => (k ⟨_,q⟩).elim⟩
  have hs := (L.supp_pow n).trans h
  refine ⟨_,?_,Raw.select g (Raw.of (L.pow n) (w f)) hs (L.pow n) hs _ (fun b => ?_)⟩
  · rw [eq, ← Raw.label_pow]
    exact Set.mem_pow_iff_prod.mpr
      ⟨fun i => (Raw.of L (t (f i))).obj * (Raw.label K g J).obj, fun i => hV _,
        by simp [Finset.prod_mul_distrib]⟩
  · dsimp only
    split
    next hb =>
      obtain ⟨e,he⟩ := perm_of_wordType_eq ((hf b hb).trans hb.symm)
      rw [eq,eq,Fintype.prod_equiv e _ (fun i => (Raw.of L (t (b i))).obj)
        (fun i => by simp only [he])]
      exact .refl _
    next =>
      rw [(Raw.obj_zero (r := Raw.of _ 0)).mpr rfl]
      exact Obj.Res.zero _
namespace Price
variable (p : Price K S)
lemma sum_hit (L : Layout S X) (t : J → X → K)
    (g : I → S) (h : L.supp ⊆ Set.range g)
    (z : (Raw.of L (∑ j, t j)).obj ≠ 0) :
    ∃ j, (Raw.of L (t j)).obj ≠ 0 ∧
      p (Raw.of L (∑ j, t j)).obj ≤ p (Raw.of L (t j)).obj + p.width g * bits J := by
  have hn : ∃ j, t j ≠ 0 := by
    by_contra! k
    exact Raw.obj_ne.mp z (show ∑ j, t j = _ from Finset.sum_eq_zero (fun _ _ => k _))
  obtain ⟨i,hi⟩ := hn
  let y (j) := (Raw.of L (t j)).obj * (Raw.label K g J).obj
  let V : Menu K S := ⟨Set.range y, Set.finite_range _,
    y i, Set.mem_range_self _, mul_ne_zero (Raw.obj_ne.mpr hi) (Raw.label_ne _ _ _)⟩
  obtain ⟨_,⟨j,rfl⟩,hz,e⟩ := p.pay_achieve V
  obtain ⟨_,hx,k⟩ := p.tx V.finite V.live
    (tx_sum L t g h _ V.live (fun _ => Set.mem_range_self _))
  rw [← p.label]
  exact ⟨j,(mul_ne_zero_iff.mp hz).1,
    k.trans ((p.le_pay hx).trans (e.le.trans (p.mul_le _ _)))⟩
lemma summation (L : Layout S X) (t : J → X → K)
    (g : I → S) (h : L.supp ⊆ Set.range g) :
    ∃ j, p (Raw.of L (∑ j, t j)).obj ≤ p (Raw.of L (t j)).obj + p.width g * bits J := by
  by_cases z : (Raw.of L (∑ j, t j)).obj = 0
  · rw [z,p.zero]
    exact ⟨Classical.ofNonempty,
      add_nonneg (p.nonneg _) (mul_nonneg (p.width_nonneg _) (bits_nonneg _))⟩
  obtain ⟨_,_,b⟩ := p.sum_hit L t g h z
  exact ⟨_,b⟩
lemma ρ_sum (L : Layout S X) (t : J → X → K)
    (g : I → S) (h : L.supp ⊆ Set.range g) :
    ∃ j, p.ρ (Raw.of L (∑ j, t j)).obj ≤
      p.ρ (Raw.of L (t j)).obj * 2 ^ (p.width g * bits J) := by
  by_cases z : (Raw.of L (∑ j, t j)).obj = 0
  · rw [z,p.ρ_zero]
    exact ⟨Classical.ofNonempty,mul_nonneg (p.nonneg_ρ _) (by positivity)⟩
  obtain ⟨j,hj,k⟩ := p.sum_hit L t g h z
  refine ⟨j,?_⟩
  rw [p.ρ_of z,p.ρ_of hj,← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) k
end Price
end Sum
lemma profile (p : Price ℂ Plane) :
    ∃ v : Flat.Profile, ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X) t,
      v.ρ L t = p.ρ (Raw.of L t).obj := by
  let r {X} (L : Layout Plane X) t :=
    if _ : Finite X then p.ρ (Raw.of L t).obj else 0
  have eq {X} [Finite X] (L : Layout Plane X) t : r L t = p.ρ (Raw.of L t).obj :=
    dif_pos (by assumption)
  let v : Flat.Profile := {
    ρ := r
    nonneg := by intros; rw [eq]; exact p.nonneg_ρ _
    zero := by intros; rw [eq,Raw.obj_zero.mpr, p.ρ_zero]; rfl
    mono := by intros; rw [eq,eq]; apply p.ρ_res; exact Obj.res_obj.mpr (by assumption)
    prod := by
      intro J _ X _ _ L t
      simp only [eq, ← p.ρ_prod]
      exact congrArg p.ρ (Raw.pi_obj (fun i => Raw.of (L i) (t i)))
    weak := by
      intro s
      let g (i : s) := (i : Plane)
      refine ⟨_,p.width_nonneg g,?_⟩
      intro X _ _ L h J _ _ t
      simp only [eq]
      exact p.ρ_sum L t g (fun _ hx => ⟨⟨_,h hx⟩,rfl⟩)
  }
  exact ⟨v,fun _ _ => eq ..⟩
open WireGeometry
public def Price.logPrice [Finite S] (p : Price ℂ S) : LogPrice S where
  val L T := p (Raw.of L T).obj
  d := p.d
  penalty := p.width id
  penalty_nonneg := p.width_nonneg _
  restriction _ h := p.res (Obj.res_obj.mpr h)
  prod L M T U h k := p.mul (x := (Raw.of L T).obj) (y := (Raw.of M U).obj) (Raw.obj_ne.mpr h) (Raw.obj_ne.mpr k)
  pow L T _ n := by
    change p ((Raw.of L T).power n).obj = _
    rw [Raw.power_obj,p.pow]
  wire _ _ _ _ _ := p.edge _ _
  add {X} _ L {T U} _ _ _ := by
    obtain ⟨j,b⟩ := p.summation L (fun b : Bool => if b then T else U) id (by simp)
    simp only [bits_bool,mul_one,Fintype.sum_bool,↓reduceIte,Bool.false_eq_true] at b
    apply b.trans
    split
    · gcongr; exact le_max_left _ _
    · gcongr; exact le_max_right _ _
lemma Price.complex_laws [PriceGeometry] (p : Price ℂ S) : WireLaws p.d := by
  have h {J : Type} [Finite J] [Nonempty J] (f : J → S) : WireLaws (Distance.pull p.d f) := by
    rw [show Distance.pull p.d f = (p.pull f).d from funext
      (fun _ => funext (fun _ => (p.d_pull ..).symm))]
    exact PriceGeometry.laws (p.pull f).logPrice
  exact {
    self := fun x => (h ![x]).self 0
    comm := p.d_symm
    triangle := fun x y z => (h ![x,y,z]).triangle 0 1 2
    convex := fun a b z a' b' z' => (h ![a,b,z,a',b',z']).convex 0 1 2 3 4 5
    crossing := fun x y z w t u δ ht hu hl hr a a' m m' =>
      (h ![x,y,z,w,a,a',m,m']).crossing 0 1 2 3 t u δ ht hu hl hr 4 5 6 7
  }
end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Routing ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical
variable {K X I J : Type} [Field K]
lemma label_join [Finite I] [Finite J] (f : I → X) (g : J → X)
    (D : Type) [Finite D] {i : I} {j : J} (h : f i = g j) :
    ((Raw.label K f D).obj * (Raw.label K g D).obj).Res
      (Raw.label K (Sum.elim f g) D).obj := by
  let L := Layout.shared (Sum.elim f g) D
  rw [← Raw.prod_obj, Obj.res_obj]
  let u := tmul (shared I D K) (shared J D K)
  let e (x : I ⊕ J → D) := (x ∘ Sum.inl, x ∘ Sum.inr)
  let test (x : I ⊕ J → D) := if x (.inl i) = x (.inr j) then (1 : K) else 0
  have ht : L.At (f i) test := fun _ _ r => by
    unfold test
    rw [r (.inl i) rfl, r (.inr j) h]
  change ((Layout.shared f D).prod (Layout.shared g D)).Res u L (shared (I ⊕ J) D K)
  suffices shared (I ⊕ J) D K = fun x => u (e x) * test x by
    rw [this]
    exact Layout.res_pull_mul _ (fun _ _ _ r =>
      ⟨fun a => r (.inl a), fun b => r (.inr b)⟩) ht.pure
  funext x
  have eq : (∀ a b, x a = x b) ↔
      (∀ a b, x (.inl a) = x (.inl b)) ∧
      (∀ a b, x (.inr a) = x (.inr b)) ∧ x (.inl i) = x (.inr j) := by
    refine ⟨fun g => ⟨fun _ _ => g .., fun _ _ => g .., g ..⟩, ?_⟩
    rintro ⟨g₁, g₂, g₃⟩
    have hh : ∀ a, x a = x (.inl i) :=
      Sum.rec (fun _ => g₁ ..) (fun _ => (g₂ _ j).trans g₃.symm)
    exact fun a b => (hh a).trans (hh b).symm
  simp only [u, e, tmul_apply, shared, eq, test, Function.comp_apply,
    and_assoc, ite_mul, zero_mul, one_mul, ← ite_and]
lemma edge_route (a b c : X) (D : Type) [Finite D] [Nonempty D] :
    ((Raw.edge K a b D).obj * (Raw.edge K c b D).obj).Res (Raw.edge K a c D).obj := by
  simp only [Raw.edge_label]
  refine Obj.Res.trans (label_join _ _ D (i := true) (j := true) ?_) (Raw.label_drop K ?_)
  · rfl
  rintro _ ⟨t, rfl⟩
  cases t
  · exact ⟨.inl false, rfl⟩
  · exact ⟨.inr false, rfl⟩
lemma supply_pages {S : Finset Plane} [Nonempty ↥S] (x : Obj K (Pages S)) :
    ∃ y z, (Obj.map (page1 S) y * Obj.map (page2 S) z).Res x := by
  by_cases hx : x = 0
  · subst x
    exact ⟨1, 1, Obj.Res.zero _⟩
  obtain ⟨r, rfl⟩ := x.exists_rep
  have : Nonempty r.X := ⟨(r.exists_ne hx).choose⟩
  let a := Classical.arbitrary ↥S
  have : Finite r.lay.supp := r.lay.finite_supp
  let f : Option r.lay.supp → Plane := (Option.elim · a.val (fun s => foldPages s.val))
  let y := (Raw.label K f r.X).obj
  refine ⟨y, y, ?_⟩
  simp only [y, ← Raw.map_obj, Raw.map_label]
  refine Obj.Res.trans (label_join _ _ _ (i := none) (j := none) ?_) (r.format _ ?_)
  · exact page_eq a.property
  · intro s hs
    cases s with
    | inl b => exact ⟨.inl (some ⟨_, hs⟩), rfl⟩
    | inr b => exact ⟨.inr (some ⟨_, hs⟩), page2_of_notMem b.property⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistTagPrice ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical
open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
variable {K S B X I : Type} [Field K] [Finite B] [Finite X]
lemma tagObj_eq_stamp [Fintype I] (b : B → S) (L : Layout S X) (t : I → X → K) :
    tagObj b L t = (stamp L t b).obj := by
  unfold stamp tagObj
  congr 2
  funext z
  simp [tag, finsum_eq_sum_of_fintype]
variable [Nonempty B] [Finite I]
lemma tag_lower [PriceCorrespondence] (copy : CopyLaw) [Nonempty I]
    (p : TensorPrice.Price K S) (b : B → S) (L : Layout S X)
    (t : I → X → K) (r : ℝ) (hne : ∀ i, (Raw.of L (t i)).obj ≠ 0)
    (he : ∀ i, p (Raw.of L (t i)).obj = r) :
    p.width b * bits I + r ≤ p (tagObj b L t) := by
  let := Fintype.ofFinite I
  let M := Layout.shared b I
  let d i : (B → I) → K := fun z => if z = fun _ => i then 1 else 0
  let u i := tmul (t i) (d i)
  have hd (i) : (Raw.of M (d i)).obj ≠ 0 :=
    Raw.obj_ne.mpr fun h =>
      one_ne_zero ((show d i (fun _ => i) = 1 from if_pos rfl).symm.trans (congrFun h _))
  have hu (i) : u i ≠ 0 :=
    (Raw.obj_ne (r := (Raw.of L (t i)).prod (Raw.of M (d i)))).mp
      (mul_ne_zero (hne i) (hd i))
  have cost (i) : p (Raw.of (L.prod M) (u i)).obj = r := by
    have hd0 : p (Raw.of M (d i)).obj = 0 :=
      p.pure_cost _ (Layout.pure_eq M.local_id (M.local_const _ _))
    change p ((Raw.of L (t i)).obj * (Raw.of M (d i)).obj) = _
    rw [p.mul (hne i) (hd i), hd0, he, add_zero]
  have atTag (i : I) (z) (hz : u i z ≠ 0) : z.2 = fun _ => i := by
    by_contra h
    exact hz (by simp [u, d, h])
  have read (c) : Reads (L.prod M) u (b c) := by
    intro i j x y hx hy h
    have := h.2 c rfl
    rwa [atTag _ _ hx, atTag _ _ hy] at this
  rw [tagObj_eq_stamp]
  let w := (Fintype.card I : ℝ)⁻¹
  have hc : (Fintype.card I : ℝ) ≠ 0 := by positivity
  have avg (x : ℝ) : ∑ _i : I, w * x = x := by simp [w, hc]
  let q : Rates K S := ⟨_, PriceCorrespondence.rates p⟩
  have h : p.width b * (-(∑ _i : I, w * Real.logb 2 w)) +
      ∑ i, w * p (Raw.of (L.prod M) (u i)).obj ≤ p (stamp L t b).obj :=
    (copy q (L.prod M) u b read).2 (fun _ => w) (fun _ => inv_nonneg.mpr (by positivity))
      (fun i _ => hu i) (by simpa using avg 1)
  simp only [cost, avg] at h
  simpa [w, bits, Nat.card_eq_fintype_card, Real.logb_inv] using h
lemma tag_partition {F D : Type} [Finite F] [Nonempty F] [Finite D] [Nonempty D]
    (p : TensorPrice.Price K S) (b : B → S) (L : Layout S X)
    (t : I → X → K) (f : I → F) (sites : D → S)
    (hs : (L.prod (Layout.shared b I)).supp ⊆ Set.range sites)
    (hne : tagObj b L t ≠ 0) :
    ∃ a : F,
      tagObj b L (fun i : {i // f i = a} => t i) ≠ 0 ∧
      p (tagObj b L t) ≤
        p (tagObj b L (fun i : {i // f i = a} => t i)) + p.width sites * bits F := by
  let := Fintype.ofFinite F
  let u (a : F) := tag B (fun i => if f i = a then t i else 0)
  let c := Classical.arbitrary B
  have h : tag B t = ∑ a, u a := by
    funext (x, r)
    simp only [u, Finset.sum_apply, tag_formula _ _ _ c]
    split
    · simp [ite_apply]
    · simp
  unfold tagObj at hne ⊢
  rw [h] at hne ⊢
  obtain ⟨a, nz, ha⟩ := p.sum_hit _ _ _ hs hne
  let Ia := {i // f i = a}
  let e (z : X × (B → Ia)) : X × (B → I) := (z.1, fun c => z.2 c)
  have he : (L.prod (Layout.shared b Ia)).Local (L.prod (Layout.shared b I)) e :=
    fun _ _ _ h => ⟨h.1, fun _ h' => congrArg Subtype.val (h.2 _ h')⟩
  have inj : Function.Injective e :=
    fun _ _ h => Prod.ext (congrArg (@Prod.fst X (B → I)) h)
      (funext fun c => Subtype.ext (congrFun (congrArg Prod.snd h) c))
  have on (z) : u a (e z) = tag B (fun i : Ia => t i) z := by
    rcases z with ⟨x, r⟩
    simp only [u, e, tag_formula _ _ _ c, Subtype.val_inj, (r c).property, ite_true]
  have off : ∀ z ∉ Set.range e, u a z = 0 := by
    rintro ⟨x, r⟩ hr
    rw [show u a _ = _ from tag_formula _ x r c]
    split
    · next h =>
        split
        · next h' =>
            exact (hr ⟨(x, fun _ => ⟨r c, h'⟩), Prod.ext rfl (funext h).symm⟩).elim
        · rfl
    · rfl
  have res := (tensorClass_eq.mp (tensorClass_embed he inj on off)).1
  exact ⟨a, res.ne nz, ha.trans (by gcongr; exact p.res res)⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistControlled ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical
variable {K I X N C : Type} [Field K] (S : Finset Plane)
public def cv [Finite I] [Finite X] (v : I → X → K) : Obj K Plane :=
  tagObj (ctr S) (Layout.atom tip X) v
public def expand [Fintype N] (v : I → X → K) (w : C → N → I) : C → (N → X) → K :=
  fun c => tpi (fun n => v (w c n))
variable [Finite X] [Nonempty ↥S] (v : I → X → K)
lemma cv_pow [Finite I] (N : Type) [Fintype N] :
    cv S (expand v (id : (N → I) → (N → I))) = cv S v ^ Fintype.card N := by
  unfold cv
  rw [← tagObj_pow]
  exact tagObj_congr (Equiv.refl _) (fun _ _ _ h n hs => congrFun (h hs) n) (fun _ _ => rfl)
public def blocksList (A : Type) (w : C → N → I) : (A → C) → (A × N) → I :=
  fun c an => w (c an.1) an.2
lemma cv_blocks [Finite C] [Fintype N] (A : Type) [Fintype A] (w : C → N → I) :
    cv S (expand v (blocksList A w)) = cv S (expand v w) ^ Fintype.card A := by
  rw [← cv_pow]
  unfold cv
  refine tagObj_congr (Equiv.curry _ _ _) (fun _ _ _ h hs => congrArg _ (h hs)) ?_
  intro c x
  simp only [expand, tpi_apply, Fintype.prod_prod_type]
  rfl
lemma inhabited_of_cv [Finite I] (h : cv S v ≠ 0) : Nonempty I := by
  obtain ⟨i, _⟩ := (tagObj_ne _ _ _).mp h
  exact ⟨i⟩
variable [Finite I]
public abbrev WordsOf {n : ℕ} (t : I → Fin (n+1)) :=
  {x : Fin n → I // wordType x = t}
public def cvType {n : ℕ} (t : I → Fin (n+1)) :=
  cv S (expand v (Subtype.val : WordsOf t → Fin n → I))
open Filter
lemma cv_select (h : cv S v ≠ 0) (p : TensorPrice.Price K Plane) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (_ : 0 < n) (t : I → Fin (n+1)),
      Nonempty (WordsOf t) ∧
      n * (p (cv S v) - ε) ≤ p (cvType S v t) := by
  let sites : Option S → Plane := (Option.elim · tip (ctr S))
  have hw := p.width_nonneg sites
  let δ : ℝ := ε / (1 + p.width sites)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : p.width sites * δ ≤ ε := by
    calc
      _ ≤ (1 + p.width sites) * δ := by linarith
      _ = ε := by unfold δ; field_simp
  obtain ⟨n, hn, hb⟩ := ((eventually_gt_atTop 0).and (eventually_bits_types I hδ)).exists
  let L := Layout.atom tip (Fin n → X)
  let u := expand v (id : (Fin n → I) → _)
  have hu : tagObj (ctr S) L u = cv S v ^ n := by
    simpa only [cv, Fintype.card_fin] using cv_pow S v (Fin n)
  have hs : (L.prod (Layout.shared (ctr S) (Fin n → I))).supp ⊆ Set.range sites := by
    rintro s ⟨_, _, hs⟩
    by_contra h
    exact hs ⟨fun e => (h ⟨none, e.symm⟩).elim, fun i e => (h ⟨some i, e.symm⟩).elim⟩
  obtain ⟨t, hz, ht⟩ := tag_partition p _ _ u wordType _ hs (by rw [hu]; exact pow_ne_zero _ h)
  refine ⟨n, hn, t, inhabited_of_cv S _ hz, ?_⟩
  rw [hu, p.pow] at ht
  have hb' : p.width sites * bits (I → Fin (n+1)) ≤ ε * n := by
    apply (mul_le_mul_of_nonneg_left hb hw).trans
    rw [← mul_assoc]
    gcongr
  change _ ≤ p (cvType S v t) + _ at ht
  linarith only [hb', ht]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistCost ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical
open Equiv OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
variable {K N I : Type} [Field K] {S : Finset Plane} [Fintype N] [Finite I]
variable (p : TensorPrice.Price K Plane) (π : I → Perm N)
public def cost (x : Obj K (Pages S)) : ℝ :=
  if x = 0 then 0 else p (twist π (Quotient.out x)) - wid p S * bits I
lemma cost_zero : cost p π (0 : Obj K (Pages S)) = 0 := if_pos rfl
variable [Nonempty ↥S]
lemma cost_eq {U : Raw K (Pages S)} (h : U.obj ≠ 0) :
    cost p π U.obj = p (twist π U) - wid p S * bits I := by
  have hout : (Quotient.out U.obj).obj = U.obj := Quotient.out_eq _
  have he : p (twist π (Quotient.out U.obj)) = p (twist π U) :=
    le_antisymm (p.res (twist_res π (by rw [hout]; exact .refl _)))
      (p.res (twist_res π (by rw [hout]; exact .refl _)))
  rw [cost, if_neg h, he]
variable [Nonempty I]
lemma cost_one : cost p π (1 : Obj K (Pages S)) = 0 := by
  rw [← Raw.one_obj, cost_eq p π one_ne_zero, twist_one, p.label]
  exact sub_self _
omit [Nonempty I] in
private lemma res_ne {x y : Obj K (Pages S)} (h : x.Res y) (hy : y ≠ 0) :
    cost p π y ≤ cost p π x := by
  obtain ⟨U, rfl⟩ := x.exists_rep
  obtain ⟨V, rfl⟩ := y.exists_rep
  rw [cost_eq p π hy, cost_eq p π (h.ne hy)]
  gcongr
  exact p.res (twist_res π h)
lemma cost_nonneg (x : Obj K (Pages S)) : 0 ≤ cost p π x := by
  obtain rfl | hx := eq_or_ne x 0
  · exact (cost_zero p π).ge
  · simpa only [cost_one] using res_ne p π (Obj.Res.one hx) one_ne_zero
lemma cost_res {x y : Obj K (Pages S)} (h : x.Res y) : cost p π y ≤ cost p π x := by
  obtain rfl | hy := eq_or_ne y 0
  · exact (cost_zero p π).le.trans (cost_nonneg p π x)
  · exact res_ne p π h hy
lemma cost_factor {x : Obj K (Pages S)} {y} (hx : x ≠ 0) (hy : y ≠ 0)
    {f} (hf : f = page1 S ∨ f = page2 S) :
    cost p π (x * Obj.map f y) = cost p π x + Fintype.card N * p y := by
  obtain ⟨U, rfl⟩ := x.exists_rep
  obtain ⟨V, rfl⟩ := y.exists_rep
  have h : (U.prod (V.map f)).obj ≠ 0 := by simpa using And.intro hx hy
  have eq : twist π (U.prod (V.map f)) = twist π U * V.obj ^ Fintype.card N := by
    rcases hf with rfl | rfl
    · exact twist_factor1 π U V
    · exact twist_factor2 π U V
  rw [← Raw.map_obj, ← Raw.prod_obj, cost_eq p π h, eq,
    p.mul (twist_ne π hx) (pow_ne_zero _ hy), p.pow, cost_eq p π hx]
  ring
lemma cost_bound (x : Obj K (Pages S)) :
    ∃ C : ℝ, ∀ (N : Type) [Fintype N], cost p (full N) x ≤ Fintype.card N * C := by
  obtain rfl | hx := eq_or_ne x 0
  · exact ⟨0, by simp [cost_zero]⟩
  obtain ⟨y, z, h⟩ := supply_pages x
  obtain ⟨hy, hz⟩ := mul_ne_zero_iff.mp (h.ne hx)
  refine ⟨p y + p z, ?_⟩
  intro M _
  have a := cost_factor (S := S) (y := y) p (full M) one_ne_zero (by simpa using hy) (.inl rfl)
  rw [one_mul, cost_one, zero_add] at a
  apply (cost_res p _ h).trans
  rw [cost_factor _ _ hy (by simpa using hz) (.inr rfl), a, mul_add]
section LaneChange
variable {M : Type} [Fintype M]
lemma cost_congr (x : Obj K (Pages S)) (e : N ≃ M) :
    cost p (full N) x = cost p (full M) x := by
  obtain ⟨U, rfl⟩ := x.exists_rep
  by_cases hx : U.obj = 0
  · rw [hx, cost_zero, cost_zero]
  rw [cost_eq _ _ hx, cost_eq _ _ hx, twist_congr U e,
    bits, bits, Nat.card_congr e.permCongr]
lemma cost_blocks (x : Obj K (Pages S)) :
    cost p (blocks N M) x = cost p (full N) x + cost p (full M) x := by
  obtain ⟨U, rfl⟩ := x.exists_rep
  by_cases hx : U.obj = 0
  · simp [hx, cost_zero]
  simp only [cost_eq _ _ hx, twist_blocks]
  rw [p.mul (twist_ne _ hx) (twist_ne _ hx), bits_prod]
  ring
end LaneChange
variable [PriceCorrespondence] (copy : CopyLaw)
include copy
lemma cost_pair (x y : Obj K (Pages S)) :
    cost p π (x * y) ≤ cost p π x + cost p (full N) y := by
  obtain rfl | hx := eq_or_ne x 0
  · simpa [cost_zero] using cost_nonneg p (full N) y
  obtain rfl | hy := eq_or_ne y 0
  · simpa [cost_zero] using cost_nonneg p π x
  obtain ⟨U, rfl⟩ := x.exists_rep
  obtain ⟨V, rfl⟩ := y.exists_rep
  obtain ⟨X, _, L, t, htag, ht⟩ := twist_pair π U V
  have hn : (U.prod V).obj ≠ 0 := mul_ne_zero hx hy
  have h : wid p S * bits (Perm N) + p (twist π (U.prod V)) ≤
      p (twist π U) + p (twist (full N) V) := by
    apply le_trans _ (p.mul_le _ _)
    rw [htag]
    exact tag_lower copy p _ _ _ _
      (fun σ => by rw [ht]; exact twist_ne π hn) (fun σ => congrArg _ (ht σ))
  rw [← Raw.prod_obj, cost_eq _ _ hn, cost_eq _ _ hx, cost_eq _ _ hy]
  linarith only [h]
lemma cost_list_le (x : Obj K (Pages S)) :
    cost p π x ≤ cost p (full N) x := by
  simpa only [one_mul, cost_one, zero_add] using cost_pair p π copy 1 x
lemma cost_add (x : Obj K (Pages S)) (m n : ℕ) :
    cost p (full (Fin m)) x + cost p (full (Fin n)) x ≤ cost p (full (Fin (m + n))) x := by
  rw [← cost_blocks, ← cost_congr p x finSumFinEquiv]
  exact cost_list_le p _ copy x
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistLimit ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical
open Equiv Filter Topology OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
variable {K : Type} [Field K] {S : Finset Plane} (p : TensorPrice.Price K Plane)
public def twistPrice (x : Obj K (Pages S)) : ℝ :=
  -sInf ((fun n => -cost p (full (Fin n)) x / n) '' Set.Ici 1)
variable [PriceCorrespondence] [Nonempty ↥S] (copy : CopyLaw)
include copy
lemma twistPrice_limit (x : Obj K (Pages S)) :
    Tendsto (fun n => cost p (full (Fin n)) x / n) atTop (𝓝 (twistPrice p x)) ∧
      ∀ n, 0 < n → cost p (full (Fin n)) x / n ≤ twistPrice p x := by
  obtain ⟨C, hC⟩ := cost_bound p x
  have hb : BddBelow (Set.range fun n => -cost p (full (Fin n)) x / n) := by
    refine ⟨min (-C) 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    refine (min_le_left _ _).trans ?_
    dsimp only
    rw [neg_div, neg_le_neg_iff, div_le_iff₀' (by positivity : 0 < (n:ℝ))]
    simpa using hC (Fin n)
  have hs : Subadditive (fun n => -cost p (full (Fin n)) x) := by
    intro m n
    simpa only [← neg_add, neg_le_neg_iff] using cost_add p copy x m n
  rw [show twistPrice p x = -hs.lim by rw [twistPrice, Subadditive.lim]]
  constructor
  · simpa only [neg_div, neg_neg] using (hs.tendsto_lim hb).neg
  · intro n hn
    rw [← neg_le_neg_iff, neg_neg, ← neg_div]
    exact hs.lim_le_div hb hn.ne'
lemma cost_le {N I : Type} [Fintype N] [Nonempty N] [Finite I] [Nonempty I]
    (π : I → Perm N) (x : Obj K (Pages S)) :
    cost p π x ≤ Fintype.card N * twistPrice p x := by
  apply (cost_list_le p π copy x).trans
  rw [cost_congr p x (Fintype.equivFin N)]
  exact (div_le_iff₀' (by positivity)).mp ((twistPrice_limit p copy x).2 _ Fintype.card_pos)
lemma twistPrice_laws : CoreLaws p (twistPrice (S := S) p) := by
  have lim := fun x : Obj K (Pages S) => (twistPrice_limit p copy x).1
  have factor {x : Obj K (Pages S)} {y} (hx : x ≠ 0) (hy : y ≠ 0)
      {f} (hf : f = page1 S ∨ f = page2 S) :
      twistPrice p (x * Obj.map f y) = twistPrice p x + p y := by
    refine tendsto_nhds_unique (lim _) (((lim x).add_const _).congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [cost_factor _ _ hx hy hf, Fintype.card_fin, add_div, mul_div_cancel_left₀]
    positivity
  exact {
    zero := tendsto_nhds_unique (lim _) (by simp [cost_zero])
    one := tendsto_nhds_unique (lim _) (by simp [cost_one])
    res := fun h => le_of_tendsto_of_tendsto' (lim _) (lim _) fun n =>
      div_le_div_of_nonneg_right (cost_res p _ h) (Nat.cast_nonneg _)
    mul_le := fun x y => le_of_tendsto_of_tendsto' (lim _) ((lim x).add (lim y)) fun n => by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (cost_pair p _ copy _ _) (Nat.cast_nonneg _)
    mul_page1 := fun hx hy => factor hx hy (.inl rfl)
    mul_page2 := fun hx hy => factor hx hy (.inr rfl) }
variable {A : Type} [Finite A]
omit copy [PriceCorrespondence] in
lemma twist_mirror (a : A → Plane) (b : Plane) (hb : b ∉ S) (D : Type) [Finite D] (n : ℕ) :
    twist (full (Fin n)) (Raw.label K (double a b S) D) = (mirrorRaw K a b S D n).obj := by
  rw [twist, mirrorRaw, ← tagObj_eq_stamp]
  apply tagObj_congr (Equiv.piComm (fun (_ : Fin n) (_ : Option A) => D))
  · intro s x y h i hi
    have e : s = foldPages (double a b S i) := by
      rw [hi]; cases i <;> simp [double]
    exact funext fun k => h _ e.symm k i rfl
  · intro σ x
    let y := pullLanes (Layout.shared (double a b S) D) (action S σ) x
    change (∏ k, shared (Option A) D K (y k)) = _
    have cond (z : Option A → D) : (∀ i j, z i = z j) ↔ ∀ i, z none = z (some i) := by
      refine ⟨fun h i => h .., fun h i j => ?_⟩
      have h' (i) : z none = z i := by cases i; rfl; exact h _
      exact (h' i).symm.trans (h' j)
    simp only [shared, cond, y, pull_shared, double, Option.elim_none, Option.elim_some,
      Function.comp_apply, action_page1, Perm.one_apply, action_page2, if_neg hb,
      Finset.prod_boole, Finset.mem_univ, forall_true_left, funext_iff]
    exact if_congr forall_comm rfl rfl
lemma mirror_limit (a : A → Plane) (b : Plane) (hb : b ∉ S)
    (D : Type) [Finite D] [Nonempty D] :
    Tendsto (fun n => (p (mirrorRaw K a b S D n).obj -
      wid p S * bits (Equiv.Perm (Fin n))) / n) atTop
      (𝓝 (twistPrice p (Raw.label K (double a b S) D).obj)) :=
  (twistPrice_limit p copy _).1.congr (fun n => by
    rw [cost_eq _ _ (Raw.label_ne _ _ _), twist_mirror _ _ hb])
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistMatching ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical
open Equiv
variable {K N D I X : Type} [Field K] {S : Finset Plane}
public abbrev spanWire (K : Type) [Field K] (S : Finset Plane) (D : Type) [Finite D] :=
  Raw.edge K (page1 S tip) (page2 S tip) D
section Contract
variable [Fintype N] [Fintype D] (htip : tip ∉ S)
include htip
lemma contract_packet (σ : Perm N) (l r : N → D → K) :
    ∑ z : N → D × D, packet (spanWire K S D) σ z *
      (∏ n, l n (z n).1 * r n (z n).2) =
        ∏ n, ∑ d : D, l n d * r (σ n) d := by
  have h (n) :
      ∑ d : D, l n d * r (σ n) d =
        ∑ z : D × D, wire D K z * (l n z.1 * r (σ n) z.2) := by
    simp [Fintype.sum_prod_type, wire]
  simp_rw [h]
  rw [Fintype.prod_sum]
  let L := Layout.wire (page1 S tip) (page2 S tip) D
  apply Fintype.sum_equiv (pullEquiv L (action S σ))
  intro z
  rw [Finset.prod_mul_distrib (f := fun n => wire D K _)]
  apply congrArg (_ * ·)
  have eq (n) : (pullEquiv L (action S σ)) z n = ((z n).1, (z (σ n)).2) := by
    apply Prod.ext
    · exact (pull_rel L (action S σ) z (page1 S tip) n).1 rfl
    · have := (pull_rel L (action S σ) z (page2 S tip) n).2 rfl
      rw [action_page2, if_neg htip] at this
      exact this
  simp only [eq, Finset.prod_mul_distrib]
  rw [Equiv.prod_comp σ (fun n => r n (z n).2)]
lemma match_cv {C : Type} [Finite C] [Finite X] [Nonempty ↥S]
    (v : I → X → K) (w : C → N → I) (π : C × C → Perm N)
    (l r : N → X → D → K)
    (h : ∀ c n x y,
      ∑ d : D, l n x d * r (π c n) y d = v (w c.1 n) x * v (w c.2 (π c n)) y) :
    (twist π (spanWire K S D)).Res (cv S (expand v w) ^ 2) := by
  let f (p : (N → D × D) × (N → X) × (N → X)) :=
    ∏ n, l n (p.2.1 n) (p.1 n).1 * r n (p.2.2 n) (p.1 n).2
  let M := Layout.atom tip (N → X)
  have hf : ((placed (spanWire K S D) N).prod (M.prod M)).At tip f := by
    intro p q e
    apply congrArg f
    refine Prod.ext (funext fun n => ?_) (Prod.ext (e.2.1 rfl) (e.2.2 rfl))
    exact Prod.ext ((e.1 _ fold_page1 n).1 rfl) ((e.1 _ fold_page2 n).2 rfl)
  rw [twist, pow_two, cv, ← tagObj_prod]
  refine tagObj_res _ _ _ hf.pure ?_
  rintro c ⟨x, y⟩
  symm
  refine (contract_packet htip (π c) (fun n => l n (x n)) (fun n => r n (y n))).trans ?_
  simp only [h, Finset.prod_mul_distrib, tmul_apply, expand, tpi_apply]
  rw [Equiv.prod_comp (π c) (fun n => v (w c.2 n) (y n))]
end Contract
lemma lane_pairing {A : Type} {n : ℕ} {t : I → Fin (n+1)} [Nonempty (WordsOf t)]
    (τ : I → Perm A) (left right : A → WordsOf t) :
    ∃ σ : Perm (A × Fin n), ∀ z,
      (right (σ z).1).val (σ z).2 = (left z.1).val z.2 ∧
      (σ z).1 = τ ((left z.1).val z.2) z.1 := by
  let base := Classical.arbitrary (WordsOf t)
  choose l hl using fun a => perm_of_wordType_eq ((left a).property.trans base.property.symm)
  choose r hr using fun a => perm_of_wordType_eq (base.property.trans (right a).property.symm)
  let middle : Perm (A × Fin n) :=
    (Equiv.prodComm ..).trans <|
      ((Equiv.refl _).prodShear (τ ∘ base.val)).trans (Equiv.prodComm ..)
  refine ⟨((Equiv.refl _).prodShear l).trans
    (middle.trans ((Equiv.refl _).prodShear r)), ?_⟩
  rintro ⟨a, j⟩
  rw [← hl]
  exact ⟨hr _ _, rfl⟩
lemma systems [Finite K] [Nonempty ↥S] [Finite I] [Finite X] (htip : tip ∉ S)
    (v : I → X → K) {n : ℕ} (t : I → Fin (n+1)) [Nonempty (WordsOf t)] :
    ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A)
      (π : (A → WordsOf t) × (A → WordsOf t) → Perm (A × Fin n)),
      (twist π (spanWire K S (X ⊕ X))).Res ((cvType S v t ^ Fintype.card A) ^ 2) := by
  let := Fintype.ofFinite X
  let A := X → X → K
  let := Fintype.ofFinite A
  let τ (i : I) : Perm A := Equiv.subLeft (fun x y => v i x * v i y)
  choose π hπ using fun c : (A → WordsOf t) × (A → WordsOf t) =>
    lane_pairing τ c.1 c.2
  refine ⟨A, inferInstance, inferInstance, π, ?_⟩
  rw [cvType, ← cv_blocks]
  let δ (x y : X) := if x = y then (1 : K) else 0
  let l (a : A) (x : X) := Sum.elim (δ x) (a x)
  let r (b : A) (y : X) := Sum.elim (fun x => b x y) (δ y)
  have contract (a b : A) (x y : X) :
      ∑ d, l a x d * r b y d = b x y + a x y := by
    simp [Fintype.sum_sum_type, l, r, δ]
  refine match_cv htip _ _ _ (fun z => l z.1) (fun z => r z.1) ?_
  intro c z x y
  simp only [contract, blocksList]
  rw [(hπ c z).1, (hπ c z).2]
  exact sub_add_cancel _ _
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistWire ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical
open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
variable {K : Type} [Field K] {S : Finset Plane}
section Comparison
variable {p : TensorPrice.Price K Plane} {t : Obj K (Pages S) → ℝ} (h : CoreLaws p t)
include h
lemma wire_upper (hS : Controls S) (hp : p.d = dist) (D : Type) [Finite D] [Nonempty D] :
    t (spanWire K S D).obj ≤ 2 * bits D := by
  let x := (Raw.edge K tip 0 D).obj
  have hx : x ≠ 0 := Raw.edge_ne _ _ _ _
  have e : t (Obj.map (page1 S) x) = p x := by
    simpa [h.one] using h.mul_page1 one_ne_zero hx
  have r : (Obj.map (page1 S) x * Obj.map (page2 S) x).Res (spanWire K S D).obj := by
    simp only [x, ← Raw.map_obj, Raw.map_edge, ← page_eq hS.origin]
    exact edge_route _ _ _ _
  apply (h.res r).trans
  rw [h.mul_page2 (by simpa using hx) hx, e]
  simp [x, p.edge, hp, two_mul]
private lemma t_nonneg (x) : 0 ≤ t x :=
  h.zero.ge.trans (h.res (.zero x))
lemma wire_compare (D : Type) [Finite D] [Nonempty D] (hD : 0 < bits D)
    (E : Type) [Finite E] [Nonempty E] :
    t (spanWire K S E).obj ≤
      (bits E + bits D) * (t (spanWire K S D).obj / bits D) := by
  have pw (x) (n : ℕ) : t (x^n) ≤ n * t x := by
    induction n with
    | zero => simp [h.one]
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact (h.mul_le _ _).trans (by gcongr)
  let b := ⌈bits E / bits D⌉₊
  have res : ((spanWire K S D).obj ^ b).Res (spanWire K S E).obj := by
    unfold spanWire
    rw [Raw.edge_pow, Raw.edge_label, Raw.edge_label]
    apply Raw.label_le_bits
    rw [bits_fun, Nat.card_fin, ← div_le_iff₀ hD]
    exact Nat.le_ceil _
  have hb : (b : ℝ) ≤ bits E / bits D + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg (bits_nonneg _) hD.le)).le
  apply ((h.res res).trans (pw _ _)).trans
  rw [mul_div_left_comm, mul_comm _ ((_ + _) / _), add_div, div_self hD.ne']
  exact mul_le_mul_of_nonneg_right hb (t_nonneg h _)
end Comparison
section TypeEstimate
variable [PriceCorrespondence] [Finite K] [Nonempty ↥S]
variable {I X : Type} [Finite I] [Finite X] [Nonempty X]
variable (copy : CopyLaw) (htip : tip ∉ S) (p : TensorPrice.Price K Plane)
include copy htip
lemma wire_type (v : I → X → K) {n : ℕ} (hn : 0 < n)
    (t : I → Fin (n+1)) [Nonempty (WordsOf t)] :
    2 * (p (cvType S v t) - wid p S * bits (WordsOf t)) ≤
      n * twistPrice p (spanWire K S (X ⊕ X)).obj := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨A, _, _, π, res⟩ := systems htip v t
  have hc := cost_le p copy π (spanWire K S (X ⊕ X)).obj
  have ne : (spanWire K S (X ⊕ X)).obj ≠ 0 := Raw.edge_ne _ _ _ _
  rw [cost_eq _ _ ne, bits_prod, bits_fun, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul] at hc
  have h := p.res res
  rw [p.pow, p.pow, Nat.cast_ofNat] at h
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < Fintype.card A)
  linarith only [hc, h]
lemma wire_cv [Nonempty I] (v : I → X → K) (h : cv S v ≠ 0) :
    2 * (p (cv S v) - wid p S * bits I) ≤ twistPrice p (spanWire K S (X ⊕ X)).obj := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n, hn, t, _, ht⟩ := cv_select S v h p (half_pos hε)
  have hb : bits (WordsOf t) ≤ n * bits I := by
    let := Fintype.ofFinite I
    rw [show (n:ℝ) = Nat.card (Fin n) by simp, ← bits_fun, bits_le_iff, rpow_bits,
      Nat.cast_le]
    exact Fintype.card_subtype_le _
  have hb' := mul_le_mul_of_nonneg_left hb (show 0 ≤ wid p S from p.width_nonneg _)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < n)
  linarith only [hb', ht, wire_type copy htip p v hn t]
end TypeEstimate
lemma cv_eq_controlled (S : Finset Plane) {I X : Type} [Fintype I] [Finite X]
    (v : I → X → K) : cv S v = Capacity.controlled S v := by
  rw [cv, tagObj, Capacity.controlled, Raw.obj_eq]
  refine Or.inl ⟨Equiv.prodComm _ _, fun _ _ _ h => ⟨h.2, h.1⟩, ?_⟩
  rintro ⟨x, r⟩
  change tag S v (x, r) = ∑ i, if r = fun _ => i then v i x else 0
  simp [tag, finsum_eq_sum_of_fintype]
variable [PriceCorrespondence] [Finite K]
lemma wire_price (copy : CopyLaw) (cap : Capacity.ControlledVectors)
    (hS : Controls S) (p : TensorPrice.Price K Plane) (hp : p.d = dist)
    (D : Type) [Finite D] [Nonempty D] :
    twistPrice p (spanWire K S D).obj = 2 * bits D := by
  have : Nonempty ↥S := ⟨⟨0, hS.origin⟩⟩
  have h := twistPrice_laws (S := S) p copy
  refine le_antisymm (wire_upper h hS hp D) ?_
  rcases (bits_nonneg D).eq_or_lt with hz | hD
  · rw [← hz, mul_zero]
    exact t_nonneg h _
  let r := twistPrice p (spanWire K S D).obj / bits D
  rw [← le_div_iff₀ hD]
  by_contra! hr : r < 2
  obtain ⟨ε, hε, hgap⟩ : ∃ ε : ℝ, 0 < ε ∧ 0 < 2 * (1 - ε) - r :=
    ⟨(2 - r) / 4, by linarith, by linarith⟩
  let bound := (1 + bits D) * r / (2 * (1 - ε) - r)
  obtain ⟨N, hN⟩ := exists_nat_gt ((2:ℝ) ^ bound)
  have hK : ¬ NumberField K := fun _ => not_finite K
  obtain ⟨I, X, _, _, _, _, hcard, v, hv, hc⟩ := cap hK hS p hp ε hε N
  have hX : (1 + bits D) * r < bits X * (2 * (1 - ε) - r) := by
    rw [← div_lt_iff₀ hgap, ← not_le, bits_le_iff, not_le]
    exact hN.trans_le (by exact_mod_cast hcard)
  have be : bits (X ⊕ X) = 1 + bits X := by
    rw [bits_eq, bits_eq, Fintype.card_sum, Nat.cast_add, ← two_mul,
      Real.logb_mul (by norm_num) (by positivity)]
    norm_num
  rw [← cv_eq_controlled] at hv hc
  have hwire : 2 * (p (cv S v) - wid p S * bits I) ≤ (1 + bits X + bits D) * r := by
    rw [← be]
    exact (wire_cv copy hS.tip_notMem p v hv).trans (wire_compare h D hD _)
  linarith only [hwire, hc, hX]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistMain ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical
open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
theorem statement [PriceCorrespondence] (copy : CopyLaw) (cap : Capacity.ControlledVectors) :
    Statement := by
  intro K _ _ S hS p hp
  have : Nonempty ↥S := ⟨⟨0, hS.origin⟩⟩
  refine ⟨twistPrice p, ⟨twistPrice_laws p copy, ?_⟩, ?_⟩
  · exact wire_price copy cap hS p hp
  · intro A _ _ a b hb D _ _
    exact mirror_limit p copy a b hb D
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice.Polynomial ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice
open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice Filter
variable {K S X : Type} [Field K]
private theorem interpolate {I : Type} [Fintype I] [DecidableEq I]
    (v : I → K) (hv : Function.Injective v)
    (f : X → Polynomial K)
    (D : ℕ) (hd : ∀ x, (f x).natDegree ≤ D)
    (n : ℕ) (hn : n * D < Fintype.card I) :
    tpow (fun x => (f x).eval 0) n =
      ∑ i : I, fun y => tpow (fun x => (f x).eval (v i)) n y *
        (Lagrange.basis Finset.univ v i).eval 0 := by
  funext y
  let p := ∏ j, f (y j)
  have hpd : p.natDegree ≤ n * D := by
    calc
      _ ≤ ∑ j, (f (y j)).natDegree := Polynomial.natDegree_prod_le ..
      _ ≤ ∑ _ : Fin n, D := Finset.sum_le_sum (fun _ _ => hd _)
      _ = _ := by simp
  have hp : p.degree < (Finset.univ : Finset I).card := by
    apply Polynomial.degree_le_natDegree.trans_lt
    rw [Finset.card_univ]
    exact_mod_cast hpd.trans_lt hn
  have e := congrArg (Polynomial.eval 0) (Lagrange.eq_interpolate hv.injOn hp)
  simpa only [p, Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_prod, tpow_apply, Finset.sum_apply] using e
theorem polynomial_curve [Finite X]
    (p : Schanuel.TensorPrice.Price K S) (u : Obj K S) (M : Layout S X) (f : X → Polynomial K)
    (hf : {t | u.Res (Raw.of M (fun x => (f x).eval t)).obj}.Infinite)
    (hz : (Raw.of M (fun x => (f x).eval 0)).obj ≠ 0) :
    u ≠ 0 ∧ p (Raw.of M (fun x => (f x).eval 0)).obj ≤ p u := by
  classical
  let := Fintype.ofFinite X
  let O := M.finite_supp.toFinset
  let g := (Subtype.val : O → S)
  let w := p.width g
  have hw : 0 ≤ w := p.width_nonneg _
  let r (t : K) := Raw.of M (fun x => (f x).eval t)
  suffices h : ∀ ε > (0 : ℝ), u ≠ 0 ∧ p (r 0).obj ≤ p u + w * ε by
    refine ⟨(h 1 one_pos).1, le_of_forall_pos_le_add fun ε he => ?_⟩
    refine ((h (ε / (w + 1)) (by positivity)).2.trans ?_)
    gcongr
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  intro ε he
  let D := Finset.univ.sup (fun x => (f x).natDegree)
  obtain ⟨n, hn, hbits⟩ :=
    ((eventually_gt_atTop D).and (eventually_bits_types (Fin 2) he)).exists
  have hn' : 0 < n := Nat.zero_le D |>.trans_lt hn
  let I := Fin 2 → Fin (n + 1)
  obtain ⟨v, hv, hres⟩ : ∃ v : I → K, Function.Injective v ∧ ∀ i, u.Res (r (v i)).obj := by
    obtain ⟨a, ha⟩ := Countable.exists_injective_nat I
    let e := Set.Infinite.natEmbedding _ hf
    exact ⟨Subtype.val ∘ e ∘ a, Subtype.val_injective.comp (e.injective.comp ha),
      fun i => (e (a i)).property⟩
  let m (i : I) := (Lagrange.basis Finset.univ v i).eval 0
  let t (i : I) (y : Fin n → X) := tpow (fun x => (f x).eval (v i)) n y * m i
  have e : (Raw.of (M.pow n) (∑ i, t i)).obj = (r 0).obj ^ n := by
    have hsize : n * D < Fintype.card I := by
      simp only [I, Fintype.card_fun, Fintype.card_fin]
      nlinarith
    rw [show ∑ i, t i = _ from (interpolate v hv f D
      (fun x => Finset.le_sup (f := fun x => (f x).natDegree) (Finset.mem_univ x)) n hsize).symm]
    exact (r 0).power_obj n
  have hs : (M.pow n).supp ⊆ Set.range g :=
    (M.supp_pow n).trans (by simp [g, O])
  obtain ⟨i, hi, hp⟩ := p.sum_hit _ t g hs (e.symm ▸ pow_ne_zero _ hz)
  have hri : (u ^ n).Res (Raw.of (M.pow n) (t i)).obj := by
    apply ((hres i).pow n).trans
    rw [← Raw.power_obj]
    exact Obj.res_obj.mpr (Layout.res_mul _ ((M.pow n).pure_const (m i)))
  refine ⟨fun h => hri.ne hi (by rw [h, zero_pow hn'.ne']), ?_⟩
  rw [e, p.pow] at hp
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) by positivity)
  rw [mul_add, ← p.pow u, mul_comm _ (w * ε), mul_assoc]
  exact hp.trans (add_le_add (p.res hri) (mul_le_mul_of_nonneg_left hbits hw))
end OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy.Estimates ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy
open OAI.NumberTheory.Transcendence
open Tensor Schanuel.TensorPrice
open scoped Classical
variable {K S T I X Y : Type} [Field K]
variable {s u : Finset S} {p : Schanuel.TensorPrice.Price K S} {x y : Obj K S} {c d : ℝ}
section lot
variable [Finite X]
@[simp]
lemma lot_zero {L : Layout S X} {t : X → K} : lot L t = 0 ↔ t = 0 := Raw.obj_zero
lemma lot_ne {L : Layout S X} {t : X → K} : lot L t ≠ 0 ↔ t ≠ 0 := Raw.obj_ne
lemma lot_supp {L : Layout S X} {t : X → K} : (lot L t).supp ⊆ L.supp :=
  Obj.supp_obj_le _
lemma lot_prod [Finite Y] (L : Layout S X) (M : Layout S Y) (t : X → K) (v : Y → K) :
    lot (L.prod M) (tmul t v) = lot L t * lot M v := rfl
lemma lot_pi {D : I → Type} [Fintype I] [∀ i, Finite (D i)]
    (L : ∀ i, Layout S (D i)) (t : ∀ i, D i → K) :
    lot (Layout.pi L) (tpi t) = ∏ i, lot (L i) (t i) :=
  Raw.pi_obj (fun i => Raw.of (L i) (t i))
lemma lot_power (L : Layout S X) (t : X → K) (n : ℕ) :
    lot (L.pow n) (tpow t n) = lot L t ^ n :=
  (Raw.of L t).power_obj n
lemma lot_map (f : S → T) (L : Layout S X) (t : X → K) :
    lot (L.map f) t = Obj.map f (lot L t) := rfl
end lot
lemma pull_extend {i : S → T} (hi : Function.Injective i) [Nonempty S]
    (p : Schanuel.TensorPrice.Price K S) : ∃ q : Schanuel.TensorPrice.Price K T, q.pull i = p := by
  obtain ⟨f,h⟩ := hi.hasLeftInverse
  refine ⟨p.pull f, ?_⟩
  apply Schanuel.TensorPrice.Price.ext; intro _
  rw [←Schanuel.TensorPrice.Price.pull_comp, h.comp_eq_id, Schanuel.TensorPrice.Price.pull_apply, Obj.map_id]
lemma wid_nonneg (p : Schanuel.TensorPrice.Price K S) (s : Finset S) : 0 ≤ wid p s := p.width_nonneg _
lemma wid_mono (p : Schanuel.TensorPrice.Price K S) (hs : s ⊆ u) : wid p s ≤ wid p u := by
  apply p.width_mono
  simpa using (show (s : Set S) ⊆ u from hs)
lemma width_value (p : Schanuel.TensorPrice.Price K S) [Finite I] {g : I → S} {s : Finset S}
    (h : Set.range g = s) : p.width g = wid p s := by
  apply le_antisymm <;> apply p.width_mono <;> simp [h]
lemma wid_pair [DecidableEq S] (p : Schanuel.TensorPrice.Price K S) (a b : S) : wid p {a,b} = p.d a b := by
  rw [Schanuel.TensorPrice.Price.d, Raw.edge_label]
  exact (width_value p (by ext; simp [eq_comm])).symm
lemma d_self (p : Schanuel.TensorPrice.Price K S) (a : S) : p.d a a = 0 := by
  have h := p.colocate (Raw.edge K a a (Fin 2)).obj a
  rw [← Raw.map_obj, Raw.map_edge] at h
  exact h
lemma wid_single (p : Schanuel.TensorPrice.Price K S) (a : S) : wid p {a} = 0 := by
  simpa [d_self] using wid_pair p a a
lemma wid_empty (p : Schanuel.TensorPrice.Price K S) : wid p ∅ = 0 := by
  cases isEmpty_or_nonempty S with
  | inl _ => exact p.empty_sites _
  | inr h =>
    obtain ⟨a⟩ := h
    exact (wid_nonneg p ∅).antisymm' <| (wid_mono p (Finset.empty_subset _)).trans
      (wid_single p a).le
lemma fits_self (p : Schanuel.TensorPrice.Price K S) (x : Obj K S) : Fits p x (p x) := fun _ => le_rfl
lemma fits_zero (p : Schanuel.TensorPrice.Price K S) (c : ℝ) : Fits p 0 c := fun h => (h rfl).elim
namespace Fits
lemma mono (h : Fits p x c) (he : c ≤ d) : Fits p x d := fun z => (h z).trans he
lemma res (h : Fits p x c) (g : x.Res y) : Fits p y c :=
  fun z => (p.res g).trans (h (g.ne z))
lemma mul (h : Fits p x c) (g : Fits p y d) : Fits p (x*y) (c+d) :=
  fun z => (p.mul_le x y).trans <| add_le_add (h (left_ne_zero_of_mul z))
    (g (right_ne_zero_of_mul z))
lemma cancel {y : Obj K S} (h : Fits p (x*y) c) (hy : y ≠ 0) :
    Fits p x (c - p y) :=
  fun z => le_sub_iff_add_le.mpr (p.mul z hy ▸ h (mul_ne_zero z hy))
lemma apply (h : Fits p x c) (he : 0 ≤ c) : p x ≤ c := by
  by_cases z : x = 0
  · simpa [z]
  · exact h z
lemma pow (h : Fits p x c) (n : ℕ) : Fits p (x^n) (n*c) := by
  intro z
  cases n with
  | zero => simp
  | succ n =>
    rw [p.pow]
    gcongr
    exact h (right_ne_zero_of_mul (pow_succ x n ▸ z))
lemma prod [Fintype I] {x : I → Obj K S} {c : I → ℝ}
    (h : ∀ i, Fits p (x i) (c i)) :
    Fits p (∏ i, x i) (∑ i, c i) :=
  fun z => (p.prod_le _ _).trans (Finset.sum_le_sum fun i hi =>
    h i (Finset.prod_ne_zero_iff.mp z i hi))
lemma sum [Finite X] [Fintype I] {L : Layout S X} {t : I → X → K}
    (h : ∀ i, Fits p (lot L (t i)) c) (hL : L.supp ⊆ s) :
    Fits p (lot L (∑ i, t i)) (c + wid p s * bits I) := by
  intro z
  have : Nonempty I := by
    by_contra! hi
    simp at z
  obtain ⟨i,zi,g⟩ := p.sum_hit L t ((↑) : s → S) (by simpa) z
  exact g.trans (add_le_add_left (h i zi) _)
lemma scale (h : Fits p x c) (r) (hr : 0 ≤ r) : Fits (p.scale r hr) x (r*c) :=
  fun z => mul_le_mul_of_nonneg_left (h z) hr
lemma unscale {r} (hr : 0 < r) (h : Fits (p.scale r hr.le) x (r*c)) :
    Fits p x c :=
  fun z => le_of_mul_le_mul_left (h z) hr
end Fits
lemma fits_pull {f : S → T} {p : Schanuel.TensorPrice.Price K T} :
    Fits (p.pull f) x c ↔ Fits p (Obj.map f x) c := by simp [Fits]
end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy.Packing ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open OAI.NumberTheory.Transcendence
open Tensor Schanuel.TensorPrice
open scoped Classical
variable {K S T I X Y Z : Type} [Field K]
namespace Copy
section
variable [Finite X] [Finite Y] {L : Layout S X} {M : Layout S Y}
  {x : X → K} {y : Y → K}
lemma lot_equiv (e : X ≃ Y) (he : L.Local M e) (h : ∀ i, x i = y (e i)) :
    lot L x = lot M y := Raw.obj_eq.mpr (.inl ⟨e,he,h⟩)
lemma res_pull {f : Y → X} (hf : M.Local L f) (h : ∀ j, y j = x (f j)) :
    (lot L x).Res (lot M y) := by
  rw [funext h]
  exact Layout.res_pull x hf
lemma res_mask {f : Y → X} (hf : M.Local L f) {m : Y → K}
    (hm : M.Pure m) (h : ∀ j, y j = x (f j) * m j) :
    (lot L x).Res (lot M y) := by
  rw [funext h]
  exact Layout.res_pull_mul x hf hm
lemma res_sum [Fintype Z] {N : Layout S Z}
    {f : Y × Z → X} (hf : (M.prod N).Local L f)
    (h : ∀ j, y j = ∑ z, x (f (j,z))) :
    (lot L x).Res (lot M y) := by
  rw [funext h]
  change L.Res x M _
  simpa only [mul_one] using Layout.res_pull_contract x hf ((M.prod N).pure_const 1)
end
lemma dep_relay [Finite X] [Fintype I] {Y : I → Type} [∀ i, Finite (Y i)] (t : X → K)
    (L M : Layout S X)
    (c : ∀ i, X → Y i) (a b : I → S)
    (hold : ∀ i, L.At (b i) (c i)) (hnew : ∀ i, M.At (a i) (c i))
    (hsep : ∀ x y, (∀ i, c i x = c i y) → x = y) :
    ((Raw.of L t).obj * ∏ i, (Raw.edge K (a i) (b i) (Y i)).obj).Res
      (Raw.of M t).obj := by
  let := Fintype.ofFinite X
  let E := fun i => Raw.edge K (a i) (b i) (Y i)
  let q := (Raw.of L t).prod (Raw.pi E)
  rw [← Raw.pi_obj E, ← Raw.prod_obj, Obj.res_obj]
  change q.lay.Res q.val M t
  let f : X × X → q.X := fun p => (p.2, fun i => (c i p.1,c i p.2))
  have hf : (M.prod L).Local q.lay f := by
    intro s x y e
    refine ⟨e.2,fun i => ⟨?_,?_⟩⟩
    · rintro rfl; exact hnew i _ _ e.1
    · rintro rfl; exact hold i _ _ e.2
  have k (x y : X) : q.val (f (x,y)) = t y * (if x = y then 1 else 0) := by
    change t y * ∏ i, (if c i x = c i y then (1:K) else 0) = _
    rw [Finset.prod_boole]
    simp [show (∀ i, c i x = c i y) ↔ x = y from ⟨hsep x y,by rintro rfl; simp⟩]
  simpa [k] using Layout.res_pull_contract q.val hf ((M.prod L).pure_const 1)
lemma Fits.relay [Finite X] [Fintype I] {D : I → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {p : Schanuel.TensorPrice.Price K S} {r} {t : X → K} {L M : Layout S X} (h : Fits p (lot L t) r)
    (c : ∀ i, X → D i) (a b : I → S)
    (hold : ∀ i, L.At (b i) (c i)) (hnew : ∀ i, M.At (a i) (c i))
    (hsep : ∀ x y, (∀ i, c i x = c i y) → x = y) :
    Fits p (lot M t) (r + ∑ i, p.d (a i) (b i) * bits (D i)) :=
  (h.mul (Fits.prod (fun _ _ => (p.edge ..).le))).res
    (dep_relay t _ _ c a b hold hnew hsep)
section legs
variable {D : I → Type}
lemma legs_at (x : I → S) (i : I) : (legs D x).At (x i) (fun u => u i) :=
  fun _ _ h => h i rfl
lemma legs_supp {x : I → S} {s : Set S} (h : ∀ i, x i ∈ s) : (legs D x).supp ⊆ s := by
  rintro z ⟨_,_,g⟩
  by_contra n
  exact g (fun i e => (n (e ▸ h i)).elim)
lemma legs_map (x : I → S) (f : S → T) :
    (legs D x).map f = legs D (f ∘ x) := by simp [legs]
lemma Fits.move [Fintype I] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {x : I → S} {p : Schanuel.TensorPrice.Price K S} {r} {t : (∀ i, D i) → K}
    (h : Fits p (lot (legs D x) t) r) (y : I → S) :
    Fits p (lot (legs D y) t) (r + ∑ i, p.d (y i) (x i) * bits (D i)) :=
  h.relay _ y x (legs_at _) (legs_at _) (fun _ _ => funext)
end legs
end Copy
end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy.Mask ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy.Mask
open OAI.NumberTheory.Transcendence
open Tensor Schanuel.TensorPrice
open scoped Classical
variable {K S X I : Type} [Field K]
public def PriceBound [Finite X] (p : Schanuel.TensorPrice.Price K S) (L : Layout S X) (P : X → Prop) (c : ℝ) : Prop :=
  Fits p (lot L (fun x => if P x then (1 : K) else 0)) c
section
variable [Finite X] {p : Schanuel.TensorPrice.Price K S} {L : Layout S X}
lemma pure_fits (p : Schanuel.TensorPrice.Price K S) {t : X → K} (ht : L.Pure t) : Fits p (lot L t) 0 :=
  fun _ => (p.pure_cost (Raw.of L t) ht).le
lemma PriceBound.mono {P : X → Prop} {c d : ℝ} (h : PriceBound p L P c) (hcd : c ≤ d) :
    PriceBound p L P d := Fits.mono h hcd
lemma PriceBound.and {P Q : X → Prop} {c d : ℝ} (h : PriceBound p L P c) (g : PriceBound p L Q d) :
    PriceBound p L (fun x => P x ∧ Q x) (c+d) := by
  apply (Fits.mul h g).res
  rw [← lot_prod]
  apply res_pull (L.local_id.prod L.local_id)
  intro x
  by_cases hP : P x <;> simp [hP]
lemma PriceBound.all [Fintype I] {P : I → X → Prop} {c} (h : ∀ i, PriceBound p L (P i) c) :
    PriceBound p L (fun x => ∀ i, P i x) (Fintype.card I * c) := by
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  apply (Fits.prod h).res
  rw [← lot_pi]
  apply res_pull (f := fun x i => x)
  · exact fun _ _ _ h _ => h
  intro x
  rw [tpi_apply]
  split
  next g => simp [g]
  next g =>
    obtain ⟨i,hi⟩ := not_forall.mp g
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm
end
public def Tally (L : Layout S X) (f : X → ℤ) (r : ℕ) : Prop :=
  (∀ K : Type, ∀ [Field K], ∀ z : K, z ≠ 0 → L.Pure (fun x => z ^ (f x))) ∧
  ∀ x, |f x| ≤ r
namespace Tally
variable {L : Layout S X} {f g : X → ℤ} {r s : ℕ}
lemma mono (h : Tally L f r) (hrs : r ≤ s) : Tally L f s :=
  ⟨h.1, fun x => (h.2 x).trans (by exact_mod_cast hrs)⟩
lemma site {a} (hf : L.At a f) (hr : ∀ x, |f x| ≤ r) : Tally L f r :=
  ⟨fun _ _ z _ => (hf.then_apply (z ^ ·)).pure, hr⟩
lemma add (hf : Tally L f r) (hg : Tally L g s) : Tally L (fun x => f x + g x) (r+s) :=
  ⟨fun _ _ _ hz => ((hf.1 _ _ hz).mul (hg.1 _ _ hz)).congr
    fun _ => (zpow_add₀ hz ..).symm, fun x => by
    rw [Nat.cast_add]
    exact (abs_add_le ..).trans (add_le_add (hf.2 x) (hg.2 x))⟩
lemma sub (hf : Tally L f r) (hg : Tally L g s) : Tally L (fun x => f x - g x) (r+s) := by
  simp only [sub_eq_add_neg]
  refine hf.add ⟨fun _ _ z hz => ?_, by simpa only [abs_neg] using hg.2⟩
  simpa only [inv_zpow, zpow_neg] using hg.1 _ _ (inv_ne_zero hz)
lemma sum [Fintype I] {f : I → X → ℤ} (hf : ∀ i, Tally L (f i) r) :
    Tally L (fun x => ∑ i, f i x) (Fintype.card I * r) := by
  rw [← Finset.card_univ]
  induction Finset.univ (α := I) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, zero_mul]
    exact ⟨fun _ _ _ _ => L.pure_const _, by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi,
      add_mul, one_mul]
    rw [add_comm _ r]
    exact (hf i).add ih
lemma badge [Finite X] [Infinite K] {u : Finset S} (hf : Tally L f r)
    (hL : L.supp ⊆ u) (p : Schanuel.TensorPrice.Price K S) :
    PriceBound p L (fun x => f x = 0) (wid p u * bits (Fin (2*r+1))) := by
  let a : Fin (2*r+1) := ⟨r,by omega⟩
  let R := ({0} : Set K)ᶜ
  have : Infinite R := (Set.finite_singleton _).infinite_compl.to_subtype
  let e := Infinite.natEmbedding R
  let z (i : Fin (2*r+1)) : K := (e i).1
  let M := Matrix.vandermonde z
  have hM : M⁻¹ * M = 1 := M.nonsing_inv_mul (isUnit_iff_ne_zero.mpr <|
    Matrix.det_vandermonde_ne_zero_iff.mpr
      (Subtype.val_injective.comp (e.injective.comp Fin.val_injective)))
  let v (i : Fin (2*r+1)) (x : X) := M⁻¹ a i * (z i ^ (r + f x))
  have hp (i) : L.Pure (v i) := by
    have hz : z i ≠ 0 := (e i).2
    simp only [v, zpow_add₀ hz]
    exact (L.pure_const _).mul ((L.pure_const _).mul (hf.1 _ _ hz))
  have cost := Fits.sum (fun i => pure_fits p (hp i)) hL
  have hv : (∑ i, v i) = fun x => if f x = 0 then 1 else 0 := by
    ext x
    have hr := abs_le.mp (hf.2 x)
    let b : Fin (2*r+1) := ⟨(r + f x).toNat, by omega⟩
    have hb : (b.val : ℤ) = r + f x := by simp [b]; omega
    rw [Finset.sum_apply]
    simp only [v, ← hb, zpow_natCast]
    change (M⁻¹ * M) a b = _
    rw [hM, Matrix.one_apply]
    congr 1
    rw [Fin.ext_iff]
    change (r = b.val) = _
    exact propext (by omega)
  rw [hv, zero_add] at cost
  unfold PriceBound
  convert cost using 3
  congr
end Tally
variable {A B J : Type}
public abbrev Table (A B J : Type) := (A → J) × (B → J) × (A → J)
public abbrev sites (a : A → S) (b : B → S) (J : Type) : Layout S (Table A B J) :=
  (Layout.shared a J).prod ((Layout.shared b J).prod (Layout.shared a J))
lemma zero_variance {k : ℕ} [Fintype I] {g : Fin k → I → ℤ} {f : Fin k → ℤ}
    (h : (∑ d, ((∑ i, (g d i ^ 2 - f d ^ 2)) - 2*f d * ∑ i, (g d i - f d))) = 0) :
    ∀ d i, g d i = f d := by
  have : ∑ d, ∑ i, (g d i - f d)^2 = 0 := by
    rw [← h]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)] at this
  intro d i
  simpa [sub_eq_zero] using
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
      (this d (Finset.mem_univ _)) i (Finset.mem_univ _)
variable [Fintype A] [Fintype B]
section
variable (o : A) {k : ℕ} (v : J ↪ (Fin k → ℤ))
public def test (x : Table A B J) : Prop :=
  let r i d := v (x.1 i) d
  let g j d := v (x.2.1 j) d
  let u i d := v (x.2.2 i) d
  (∀ d, (∑ j, (g j d - r o d)) - (∑ i, (u i d - u o d)) = 0) ∧
  (∑ d, ((∑ j, (g j d ^ 2 - r o d ^ 2)) -
      ∑ i, (2 * r i d * u i d - 2 * r o d * u o d))) = 0 ∧
  (∑ d, ∑ i, (u i d ^ 2 - u o d ^ 2)) = 0
lemma check (r : J) (g : B → J) (u : A → J) :
    test o v ((fun _ => r),g,u) ↔ (∀ j, g j = r) ∧ ∀ i i', u i = u i' := by
  constructor
  · rintro ⟨hl, hm, hu⟩
    dsimp at hl hm hu
    simp only [sub_eq_zero] at hl
    have hg : ∀ d j, v (g j) d = v r d := by
      apply zero_variance
      simp_rw [hl, Finset.mul_sum, mul_sub]
      exact hm
    have he : ∀ d i, v (u i) d = v (u o) d := by
      apply zero_variance
      simpa [← hl,hg] using hu
    exact ⟨fun j => v.injective (funext fun d => hg d j),
      fun i l => v.injective <| funext fun d => (he d i).trans (he d l).symm⟩
  · rintro ⟨g0,u0⟩
    have h : u = fun _ => u o := funext fun _ => u0 _ _
    rw [h]
    simp [test,g0]
omit [Fintype A] [Fintype B] in
lemma priced [Infinite K] [Finite X] {L : Layout S X}
    {s : Finset S} (hL : L.supp ⊆ s) (p : Schanuel.TensorPrice.Price K S) (C h : ℕ) {f : X → ℤ}
    (hf : Tally L f (C * 2^h)) :
    PriceBound p L (fun x => f x = 0)
      (wid p s * (Real.logb 2 (2*C+1) + h)) := by
  apply (hf.badge hL p).mono
  apply mul_le_mul_of_nonneg_left _ (wid_nonneg ..)
  rw [bits_eq,Fintype.card_fin]
  push_cast
  have e : (h:ℝ) = Real.logb 2 (2^h) := by
    rw [Real.logb_pow,Real.logb_self_eq_one,mul_one]; norm_num
  rw [e,← Real.logb_mul (by positivity) (by positivity)]
  refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
  linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := h)]
lemma account [Finite J] [Infinite K] (a : A → S) (b : B → S)
    (p : Schanuel.TensorPrice.Price K S) (h : ℕ) (hv : ∀ j d, |v j d| ≤ 2 ^ h) :
    let C := (k+1)*(Fintype.card A * 4 + Fintype.card B * 2)
    PriceBound p (sites a b J) (test o v)
      (p.width (Sum.elim a b) * ((k+2)*Real.logb 2 (2*C+1) + (k+4)*h)) := by
  intro C
  let s := Finset.univ.image (Sum.elim a b)
  let L := sites a b J
  have ha : (Layout.shared a J).supp ⊆ s :=
    legs_supp fun i => Finset.mem_image.mpr ⟨Sum.inl i, Finset.mem_univ _, rfl⟩
  have hb : (Layout.shared b J).supp ⊆ s :=
    legs_supp fun i => Finset.mem_image.mpr ⟨Sum.inr i, Finset.mem_univ _, rfl⟩
  have hL : L.supp ⊆ s := (Layout.supp_prod ..).trans (Set.union_subset ha
    ((Layout.supp_prod ..).trans (Set.union_subset hb ha)))
  rw [width_value p (s := s) (by simp [s])]
  let l := Real.logb 2 (2*C+1)
  let w := wid p s
  have cost : w * ((k+2)*l + (k+4)*h) =
      (Fintype.card (Fin k) : ℝ) * (w * (l+h)) +
      (w * (l + ((h+h : ℕ):ℝ)) + w * (l + ((h+h : ℕ):ℝ))) := by
    rw [Fintype.card_fin,Nat.cast_add]
    ring
  rw [cost]
  have r (i : A) : L.At (a i) (fun x => x.1 i) := fun _ _ e => e.1 i rfl
  have g (i : B) : L.At (b i) (fun x => x.2.1 i) := fun _ _ e => e.2.1 i rfl
  have u (i : A) : L.At (a i) (fun x => x.2.2 i) := fun _ _ e => e.2.2 i rfl
  have lin {s f} (d) (e : L.At s f) : Tally L (fun x => v (f x) d) (2^h) :=
    .site (e.then_apply (fun j => v j d)) (by push_cast; exact fun _ => hv ..)
  have quad {s f} (d) (e : L.At s f) : Tally L (fun x => v (f x) d ^ 2) (2^(h+h)) :=
    .site (e.then_apply (fun j => v j d ^ 2)) (fun x => by
      push_cast
      rw [pow_add, sq, abs_mul]
      gcongr <;> exact hv ..)
  have cross (i d) : Tally L (fun x => 2 * v (x.1 i) d * v (x.2.2 i) d) (2 * 2^(h+h)) :=
    .site (a := a i) (fun x y e => congrArg₂ (fun j l => 2 * v j d * v l d)
      (r i x y e) (u i x y e)) (fun x => by
      push_cast
      rw [mul_assoc, abs_mul, abs_mul, pow_add, abs_of_pos (by norm_num : (0:ℤ)<2)]
      gcongr <;> exact hv ..)
  unfold test
  refine PriceBound.and (.all fun d => priced hL p C h ?_) (.and
    (priced hL p C (h+h) ?_) (priced hL p C (h+h) ?_))
  · apply ((Tally.sum fun i => (lin d (g i)).sub (lin d (r o))).sub
      (Tally.sum fun i => (lin d (u i)).sub (lin d (u o)))).mono
    unfold C
    ring_nf
    omega
  · apply (Tally.sum fun d => (Tally.sum fun i => (quad d (g i)).sub (quad d (r o))).sub
      (Tally.sum fun i => (cross i d).sub (cross o d))).mono
    rw [Fintype.card_fin]
    unfold C
    ring_nf
    omega
  · apply (Tally.sum fun d => Tally.sum fun i => (quad d (u i)).sub (quad d (u o))).mono
    rw [Fintype.card_fin]
    unfold C
    ring_nf
    omega
end
lemma masks (K : Type) [Field K] [Infinite K]
    (a : A → S) (b : B → S) [Nonempty A] {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, ∀ (J : Type) [Fintype J] [Nonempty J], ∃ P : Table A B J → Prop,
      (∀ r g u, P ((fun _ => r),g,u) ↔ (∀ j, g j = r) ∧ ∀ i i', u i = u i') ∧
      ∀ p : Schanuel.TensorPrice.Price K S, PriceBound p (sites a b J) P
        (p.width (Sum.elim a b) * ((1+ε)*bits J + c)) := by
  obtain ⟨o⟩ := ‹Nonempty A›
  obtain ⟨k,hk⟩ := exists_nat_gt (4/ε)
  have pos : 0 < (k:ℝ) := lt_trans (by positivity) hk
  let C := (k+1)*(Fintype.card A * 4 + Fintype.card B * 2)
  let l := Real.logb 2 (2*C+1)
  refine ⟨(k+2)*l + (k+4), fun J _ _ => ?_⟩
  let h := ⌈bits J / k⌉₊
  obtain ⟨e⟩ : Nonempty (J ↪ (Fin k → Fin (2^h))) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    have hk' : bits J ≤ ((h*k : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      exact (div_le_iff₀ pos).mp (Nat.le_ceil _)
    rw [bits_le_iff,Real.rpow_natCast] at hk'
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin, ← pow_mul]
    exact_mod_cast hk'
  let v : J ↪ (Fin k → ℤ) :=
    ⟨fun x d => (e x d).val, fun x y hxy =>
      e.injective <| funext fun d => Fin.ext (Int.ofNat_inj.mp (congrFun hxy d))⟩
  refine ⟨_,check o v, fun p => ?_⟩
  have hv : ∀ j d, |v j d| ≤ 2^h := by
    intro j d
    change |((e j d).val:ℤ)| ≤ _
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (e j d).isLt.le
  apply (account o v a b p h hv).mono
  apply mul_le_mul_of_nonneg_left _ (p.width_nonneg _)
  change (k+2)*l + _ ≤ _
  calc
    _ ≤ (k+2)*l + (k+4)*(bits J / k + 1) := by
      gcongr
      exact (Nat.ceil_lt_add_one (div_nonneg (bits_nonneg J) pos.le)).le
    _ ≤ _ := by
      have hlin : (k+4:ℝ) / k ≤ 1+ε :=
        (div_le_iff₀ pos).mpr (by linarith only [(div_lt_iff₀ hε).mp hk])
      simp only [div_eq_mul_inv] at hlin ⊢
      linarith only [mul_le_mul_of_nonneg_right hlin (bits_nonneg J)]
end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy.Mask
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy.Cost ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open OAI.NumberTheory.Transcendence
open Tensor Schanuel.TensorPrice
open scoped Classical
namespace Copy.Mask
variable {K S X J A B : Type} [Field K]
lemma extract [Nonempty J] (L : Layout S X) (s : S) (P : X → J → Prop)
    (h : ∀ x y j k, P x j → P y k → L.rel s x y → j = k) :
    ∃ r, L.At s r ∧ ∀ x j, P x j → r x = j := by
  have e (i : L.Leg s) : ∃ j, ∀ x k, P x k → L.coord s x = i → j = k := by
    by_cases hx : ∃ x j, P x j ∧ L.coord s x = i
    · obtain ⟨x,j,hx,rfl⟩ := hx
      exact ⟨j, fun y k hy he => h x y _ _ hx hy ((L.coord_eq_iff ..).mp he.symm)⟩
    exact ⟨Classical.ofNonempty, fun x k hx' he => (hx ⟨x,k,hx',he⟩).elim⟩
  choose f hf using e
  exact ⟨_,(L.at_coord s).then_apply f, fun _ _ hp => hf _ _ _ hp rfl⟩
lemma homogenize (c : ℝ) {x y : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, ∀ n : ℕ, n*x ≤ n*(y+ε*c) + d) : x ≤ y := by
  by_contra! hx
  obtain ⟨ε,hε,e⟩ : ∃ ε : ℝ, 0 < ε ∧ ε*c < x-y := by
    obtain ⟨ε,hε,e⟩ := exists_between (div_pos (sub_pos.mpr hx)
      (show 0 < |c|+1 by positivity))
    exact ⟨ε,hε,(mul_le_mul_of_nonneg_left
      (show c ≤ |c|+1 by linarith only [le_abs_self c]) hε.le).trans_lt <|
        (lt_div_iff₀ (by positivity)).mp e⟩
  obtain ⟨d,hd⟩ := h ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (d/(x-y-ε*c))
  linarith only [(div_lt_iff₀ (by linarith only [e])).mp hn, hd n]
lemma many [Infinite K] [Finite X] [Fintype A] [Fintype B] [Nonempty A]
    [Fintype J] [Nonempty J]
    (p : Schanuel.TensorPrice.Price K S) (a : A → S) (b : B → S)
    (L : Layout S X) (t : X → K) (j : X → J)
    (read : ∀ i x y, t x ≠ 0 → t y ≠ 0 → L.rel (a i) x y → j x = j y) :
    let M := L.prod (Layout.shared b J)
    let y (z : X × (B → J)) := if ∀ k, z.2 k = j z.1 then t z.1 else 0
    p (lot M y) ≤ p (lot L t) + (p.width (Sum.elim a b) - p.width a)*bits J := by
  intro M y
  by_cases hy : lot M y = 0
  · simp only [hy, Schanuel.TensorPrice.Price.zero]
    refine add_nonneg (p.nonneg _) (mul_nonneg (sub_nonneg.mpr <| p.width_mono ?_)
      (bits_nonneg _))
    rintro _ ⟨i,rfl⟩
    exact ⟨Sum.inl i, rfl⟩
  choose r hr er using fun i => extract L (a i) (fun x k => t x ≠ 0 ∧ j x = k)
    (by rintro x z _ _ ⟨hx,rfl⟩ ⟨hz,rfl⟩; exact read i x z hx hz)
  apply homogenize (p.width (Sum.elim a b)*bits J)
  intro ε hε
  obtain ⟨c,hc⟩ := masks K a b hε
  refine ⟨p.width (Sum.elim a b)*c, fun n => ?_⟩
  obtain ⟨P,chk,hP⟩ := hc (Fin n → J)
  have bill := Fits.mul ((fits_self p (lot L t)).pow n) (hP p)
  let catalyst := (Raw.label K a (Fin n → J)).obj
  have get : (((lot L t)^n) *
      lot (sites a b _) (fun z => if P z then (1:K) else 0)).Res
      ((lot M y)^n * catalyst) := by
    change Obj.Res _ (_ * lot (Layout.shared a _) (shared A (Fin n → J) K))
    rw [← lot_power, ← lot_power, ← lot_prod, ← lot_prod]
    apply res_pull (f := fun z => ((fun d => (z.1 d).1),
      (fun i d => r i (z.1 d).1), (fun k d => (z.1 d).2 k), z.2))
    · intro s x x' h
      refine ⟨fun d => (h.1 d).1, ?_, ?_, h.2⟩
      · rintro i rfl
        exact funext fun d => hr i _ _ (h.1 d).1
      exact fun k e => funext fun d => (h.1 d).2 k e
    · rintro ⟨z,u⟩
      simp only [tmul_apply, tpow_apply]
      by_cases nz : ∀ d, t (z d).1 ≠ 0
      · simp only [er _ _ _ ⟨nz _,rfl⟩, chk, shared, y]
        simp [Finset.prod_ite_zero, funext_iff, forall_comm (α := B) (β := Fin n)]
        rw [← ite_and]
        congr 1
        exact propext and_comm
      · obtain ⟨d,hd⟩ := not_forall.mp nz
        have h := not_ne_iff.mp hd
        have h' : y (z d) = 0 := by simp [y,h]
        rw [Finset.prod_eq_zero (Finset.mem_univ d) h',
          Finset.prod_eq_zero (Finset.mem_univ d) h, zero_mul, zero_mul]
  have pay := ((bill.res get).cancel (Raw.label_ne _ _ _)) (pow_ne_zero _ hy)
  dsimp only [catalyst] at pay
  rw [p.pow, p.label, bits_fun, Nat.card_fin] at pay
  linarith only [pay]
end Copy.Mask
theorem labelCopyBound : LabelCopyBound where
  copy {K S X J A B} _ _ _ _ _ _ _ _ p L t a b read := by
    let := Fintype.ofFinite A
    let := Fintype.ofFinite B
    obtain ⟨o⟩ := ‹Nonempty A›
    obtain ⟨j,_,e⟩ := Copy.Mask.extract L (a o) (fun x k => t k x ≠ 0)
      (fun x y j k => read o j k x y)
    let v := ∑ k, t k
    have off x k (h : k ≠ j x) : t k x = 0 :=
      not_ne_iff.mp fun g => h (e x k g).symm
    have hv x : v x = t (j x) x := by
      unfold v
      rw [Finset.sum_apply,Fintype.sum_eq_single (j x)]
      exact off x
    have h := Copy.Mask.many p a b L v j fun i x y hx hy =>
      read i _ _ x y ((hv x) ▸ hx) ((hv y) ▸ hy)
    refine le_trans (p.res ?_) h
    unfold stamp
    apply Copy.res_pull (Layout.local_id _)
    intro z
    rw [Finset.sum_apply, Fintype.sum_eq_single (j z.1)]
    · simp [funext_iff,hv]
    · intro k hk
      simp [off _ _ hk]
end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Crossing ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Crossing
open OAI.NumberTheory.Transcendence
open Tensor Schanuel.TensorPrice
open Filter Topology
variable (K : Type) [Field K]
public abbrev W (X : Type) := wire X K
public abbrev wl {S : Type} := @Layout.wire S
public abbrev Quad (X Y : Type) := (X × X) × (Y × Y)
public def rev {X Y : Type} (q : Quad X Y) : Quad X Y := (q.1, q.2.swap)
variable {X Y R R' : Type}
public structure Cut (X Y R : Type) where
  left : X → Y → R → K
  right : X → Y → R → K
variable {K}
public def Cut.eval [Fintype R] (f : Cut K X Y R) (q : Quad X Y) : K :=
  ∑ r, f.left q.1.1 q.2.1 r * f.right q.1.2 q.2.2 r
public def Works [Fintype R] [Fintype R'] (f : Cut K X Y R) (g : Cut K X Y R') :=
  tmul (W K X) (W K Y) = f.eval + g.eval ∘ rev
variable (K)
open OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion
public def CutSizes (x y r r' : ℝ) (n : ℕ) :=
  ∃ (X Y R R' : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype R) (_ : Fintype R')
    (f : Cut K X Y R) (g : Cut K X Y R'),
    bits X = x * n ∧ bits Y = y * n ∧ bits R = r * n ∧ bits R' = r' * n ∧ Works f g
theorem shifted (t u δ : ℝ) (ht : 0 < t) (hu : 0 < u)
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
      simpa [W, wire, Cut.eval, rev, OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion.Factors.entry, he, he'] using congrArg (Int.cast : ℤ → K) (hF i j a b).symm
theorem nonempty_of_bits_eq {x : ℝ} {n : ℕ} (hn : 0 < n) (hx : 0 < x)
    (he : bits X = x * n) : Nonempty X := by
  by_contra! he'
  rw [bits_subsingleton] at he
  exact (mul_pos hx (by exact_mod_cast hn)).ne he
variable {K} {S : Type} (P : Schanuel.TensorPrice.Price K S)
public def Charge [Finite X] (L : Layout S X) (T : X → K) (p : ℝ) : Prop :=
  P (Raw.of L T).obj ≤ p
section Calculus
variable [Finite X]
variable {L : Layout S X} {T : X → K} {M : Layout S Y} {U : Y → K} {p q : ℝ}
variable {P}
theorem Charge.res [Finite Y] (h : Charge P L T p) (hr : L.Res T M U) : Charge P M U p := by
  exact (P.res (Obj.res_obj.mpr hr)).trans h
theorem Charge.pull [Finite Y] (h : Charge P L T p) {f : Y → X} (hf : M.Local L f) :
    Charge P M (fun y => T (f y)) p :=
  h.res (Layout.res_pull _ hf)
theorem Charge.contract [Fintype Y] {V : X × Y → K} (h : Charge P (L.prod M) V p) :
    Charge P L (fun x => ∑ y, V (x,y)) p :=
  h.res (Layout.res_contract ..)
theorem Charge.mul {T' : X → K} (h : Charge P L T p) (k : Charge P L T' q) :
    Charge P L (fun x => T x * T' x) (p+q) := by
  apply Charge.pull (T := tmul T T') _ (L.local_id.prod L.local_id)
  exact (P.mul_le (Raw.of L T).obj (Raw.of L T').obj).trans (add_le_add h k)
theorem Charge.add [Finite S] {T' : X → K} (h : Charge P L T p) (k : Charge P L T' q) :
    Charge P L (T+T') (max p q + P.width id) := by
  obtain ⟨j,b⟩ := P.summation L (fun b : Bool => if b then T else T') id (by simp)
  simp only [bits_bool,mul_one,Fintype.sum_bool,↓reduceIte,Bool.false_eq_true] at b
  apply b.trans
  split
  · exact add_le_add_left (le_trans h (le_max_left ..)) _
  · exact add_le_add_left (le_trans k (le_max_right ..)) _
variable (P)
theorem wire_charge (a b : S) (X : Type) [Finite X] [Nonempty X] :
    Charge P (wl a b X) (W K X) (P.d a b * bits X) :=
  (P.edge ..).le
theorem at_charge {a : S} (h : L.At a T) : Charge P L T 0 := by
  exact (P.pure_cost _ h.pure).le
variable {P}
theorem Charge.send [Fintype Y] [Nonempty Y] {a b : S} {T : X × Y → K}
    (h : Charge P (L.prod (.atom b Y)) T p) {f : X → Y} (hf : L.At a f) :
    Charge P L (fun x => T (x,f x)) (p + P.d a b * bits Y) := by
  have hk : (L.prod (.atom b Y)).Local (wl a b Y) (fun x => (f x.1, x.2)) :=
    (hf.local_atom.comp (Layout.local_fst _ _)).prod (Layout.local_snd _ _)
  classical
  simpa [W, Tensor.wire] using (h.mul ((wire_charge P _ _ _).pull hk)).contract
end Calculus
section Cut
variable [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
theorem centered {I : Type} [Finite I] {L : Layout S I} (f : X → Y → R → K)
    {i : I → X} {j : I → Y} {r : I → R} {x y p : S}
    (hi : L.At x i) (hj : L.At y j) (hr : L.At p r) :
    Charge P L (fun a => f (i a) (j a) (r a)) (P.d x p * bits X + P.d y p * bits Y) := by
  have h : ((L.prod (.atom p Y)).prod (.atom p X)).At p
      (fun a => f a.2 a.1.2 (r a.1.1)) :=
    fun _ _ he => by dsimp only; rw [he.2 rfl, he.1.2 rfl, hr _ _ he.1.1]
  simpa only [zero_add] using
    ((at_charge P h).send (hi.pull (L.local_fst _))).send hj
public def cost (x y z w p p' : S) (t u v : ℝ) :=
  t * (P.d x p + P.d y p') + u * (P.d z p + P.d w p') + v * P.d p p'
theorem cut [Fintype R] [Nonempty R] (f : Cut K X Y R) (x y z w p p' : S) :
    Charge P ((wl x y X).prod (wl z w Y)) f.eval
      (cost P x y z w p p' (bits X) (bits Y) (bits R)) := by
  let L := ((wl x y X).prod (wl z w Y)).prod (.atom p R)
  have hr : L.At p Prod.snd := fun _ _ h => h.2 rfl
  have hl := centered P f.left (i := fun a : Quad X Y × R => a.1.1.1)
    (j := fun a => a.1.2.1) (x := x) (y := z) (L := L)
    (fun _ _ h => h.1.1.1 rfl) (fun _ _ h => h.1.2.1 rfl) hr
  have hh := centered P f.right (L := L.prod (.atom p' R))
    (i := fun a => a.1.1.1.2) (j := fun a => a.1.1.2.2) (r := Prod.snd)
    (x := y) (y := w) (p := p')
    (fun _ _ h => h.1.1.1.2 rfl) (fun _ _ h => h.1.1.2.2 rfl) (fun _ _ h => h.2 rfl)
  convert (hl.mul (hh.send hr)).contract using 1
  · rfl
  · unfold cost; ring
theorem cut_rev [Fintype R] [Nonempty R] (f : Cut K X Y R) (x y z w p p' : S) :
    Charge P ((wl x y X).prod (wl z w Y)) (f.eval ∘ rev)
      (cost P x y w z p p' (bits X) (bits Y) (bits R)) :=
  (cut P f x y w z _ _).pull (f := rev) (fun _ _ _ h => ⟨h.1,h.2.2,h.2.1⟩)
end Cut
theorem crossing [Finite S] (x y z w : S) (t u δ : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hl : -(t^2+u^2) < δ) (hr : δ < t^2+u^2)
    (p p' m m' : S) :
    t * P.d x y + u * P.d z w ≤
      max (cost P x y z w p p' t u (Real.sqrt (t^2+u^2+δ)))
          (cost P x y w z m m' t u (Real.sqrt (t^2+u^2-δ))) := by
  obtain ⟨t',u',r,s,ht',hu',hr',hs,h⟩ := shifted K t u δ ht hu hl hr
  have cp (z w p p' : S) {v : ℝ} {v' : ℕ → ℝ} (hv : Tendsto v' atTop (𝓝 v)) :
      Tendsto (fun n => cost P x y z w p p' (t' n) (u' n) (v' n)) atTop
        (𝓝 (cost P x y z w p p' t u v)) :=
    ((ht'.mul_const _).add (hu'.mul_const _)).add (hv.mul_const _)
  rw [← add_zero (max _ _)]
  apply le_of_tendsto_of_tendsto ((ht'.mul_const _).add (hu'.mul_const _))
    (((cp z w p p' hr').max (cp w z m m' hs)).add
      (tendsto_const_nhds.div_atTop (a := P.width id) tendsto_natCast_atTop_atTop))
  filter_upwards [eventually_gt_atTop 0, ht'.eventually_const_lt ht, hu'.eventually_const_lt hu,
    hr'.eventually_const_lt (Real.sqrt_pos.mpr (by linarith only [hl])),
    hs.eventually_const_lt (Real.sqrt_pos.mpr (by linarith only [hr])), h]
    with n hn ha hb hc hd he
  obtain ⟨X,Y,R,R',_,_,_,_,f,g,hX,hY,hR,hR',hw⟩ := he
  have := nonempty_of_bits_eq hn ha hX
  have := nonempty_of_bits_eq hn hb hY
  have := nonempty_of_bits_eq hn hc hR
  have := nonempty_of_bits_eq hn hd hR'
  have hq := (cut P f x y z w p p').add (cut_rev P g x y z w m m')
  rw [← hw] at hq
  change P ((Raw.edge K x y X).obj * (Raw.edge K z w Y).obj) ≤ _ at hq
  rw [P.mul (Raw.edge_ne K x y X) (Raw.edge_ne K z w Y), P.edge, P.edge, hX,hY,hR,hR'] at hq
  have hnp : 0 < (n : ℝ) := by positivity
  refine le_of_mul_le_mul_right ?_ hnp
  rw [add_mul (max _ _), div_mul_cancel₀ _ hnp.ne', max_mul_of_nonneg _ _ hnp.le]
  refine (le_of_eq (by ring)).trans (hq.trans_eq ?_)
  congr 1; congr 1 <;> (unfold cost; ring)
end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Crossing
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Rank ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open OAI.NumberTheory.Transcendence
open Tensor Schanuel TensorPrice
variable {K S J X : Type} [Field K]
open TensorClass
namespace Point
variable (φ : Point K S)
lemma res {x y} (h : x.Res y) : φ y ≤ φ x := φ.2.res h
public def toMonoid : Obj K S →*₀ ℝ where
  toFun := φ
  map_mul' := φ.2.mul
  map_zero' := φ.2.zero
  map_one' := φ.2.one
lemma mul (x y) : φ (x*y) = φ x * φ y := φ.2.mul x y
lemma pow (x) (n : ℕ) : φ (x^n) = φ x ^ n := map_pow φ.toMonoid x n
lemma nonneg (x) : 0 ≤ φ x := φ.2.nonneg x
lemma one_le {x} (h : x ≠ 0) : 1 ≤ φ x := by rw [← φ.2.one]; exact φ.res (.one h)
lemma pos {x} (h : x ≠ 0) : 0 < φ x := lt_of_lt_of_le zero_lt_one (φ.one_le h)
variable [Finite S] [Nonempty S]
lemma exists_value : ∃ f : TensorClass K S →+* ℝ, (∀ x, f (tensorClass x) = φ x) := by
  obtain ⟨g,h,_⟩ := (point_iff TensorClass.ops _).mp φ.2
  exact ⟨NNReal.toRealHom.comp g, fun x => (h x).symm⟩
public def value : TensorClass K S →+* ℝ := φ.exists_value.choose
lemma value_tensorClass (x) : φ.value (tensorClass x) = φ x := φ.exists_value.choose_spec _
lemma monotone : Monotone φ.value := by
  intro x y
  obtain ⟨x,rfl⟩ := tensorClass_onto x
  obtain ⟨y,rfl⟩ := tensorClass_onto y
  rw [value_tensorClass,value_tensorClass,tensorClass_le]
  exact φ.res
lemma diag (X : Type) [Fintype X] :
    φ (Raw.label K id X).obj = Fintype.card X := by
  rw [← value_tensorClass,TensorClass.diag,map_natCast]
lemma bit : φ (coin K S) = 2 := by
  rw [coin, φ.diag]; norm_num
end Point
variable [Finite S] [Nonempty S]
lemma tensorClass_le_sum [Finite X] (L : Layout S X) (t : X → K) [Fintype J] (x : J → TensorClass K S) :
    tensorClass (Raw.of L t).obj ≤ ∑ j, x j ↔
      ∃ u : J → X → K, t = ∑ j, u j ∧ ∀ j, tensorClass (Raw.of L (u j)).obj ≤ x j := by
  open scoped Pointwise in
    change t ∈ down L (∑ j, x j) ↔ _
  rw [down_sum, Set.mem_fintype_sum]
  exact exists_congr fun u => by rw [exists_prop, and_comm, eq_comm]; rfl
lemma tensorClass_le_card {x : TensorClass K S} (m n : ℕ) (h : m ≤ n) (hx : x ≤ m) : x ≤ n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.cast_add]
  exact le_trans hx (le_add_of_nonneg_right (TensorClass.nonneg _))
lemma exists_nat_bound (x : TensorClass K S) : ∃ n : ℕ, x ≤ n := by
  obtain ⟨x,rfl⟩ := tensorClass_onto x
  obtain ⟨r,rfl⟩ := x.exists_rep
  by_cases z : r.obj = 0
  · exact ⟨0, by rw [z, tensorClass_zero,Nat.cast_zero]⟩
  let := Fintype.ofFinite r.X
  have : Nonempty r.X := (Raw.exists_ne z).nonempty
  refine ⟨Fintype.card r.X, ?_⟩
  rw [← diag,tensorClass_le]
  exact r.format id (by simp)
lemma rank_iff (x : Obj K S) (n : ℕ) : tensorRank x ≤ n ↔ tensorClass x ≤ n := by
  simp only [tensorRank,← tensorClass_le,diag_fin]
  have ne : {n : ℕ | tensorClass x ≤ n}.Nonempty := exists_nat_bound (tensorClass x)
  exact ⟨fun h => tensorClass_le_card _ _ h (Nat.sInf_mem ne), fun h => Nat.sInf_le h⟩
lemma Point.le_rank (φ : Point K S) (x) : φ x ≤ tensorRank x := by
  simpa only [Point.value_tensorClass,map_natCast] using φ.monotone ((rank_iff x _).mp le_rfl)
theorem rankBounds : RankBounds := by
  intro K S _ _ _
  exact {
    zero := Nat.eq_zero_of_le_zero ((rank_iff ..).mpr (by rw [tensorClass_zero,Nat.cast_zero]))
    res := fun x n => by rw [rank_iff,← tensorClass_le,diag_fin]
    decomp := by
      intro X _ L t n
      simpa only [rank_iff,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_one, pure_iff] using tensorClass_le_sum L t (fun _ : Fin n => 1)
    bounds := fun φ x => ⟨φ.one_le,φ.le_rank x⟩
    pure := by
      intro φ X _ L t ht hne
      rw [← Point.value_tensorClass, pure_tensorClass L t ht hne,map_one]
  }
end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Compactness ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open OAI.NumberTheory.Transcendence
open Tensor
open Schanuel TensorPrice
open scoped Classical
namespace Point
open Topology
variable {K S : Type} [Field K]
lemma continuous_eval (x) : Continuous (fun p : Point K S => p x) :=
  (continuous_apply x).comp continuous_subtype_val
lemma continuous_of {A : Type*} [TopologicalSpace A] {f : A → Point K S}
    (h : ∀ x, Continuous (fun a => f a x)) : Continuous f :=
  IsInducing.subtypeVal.continuous_iff.mpr (continuous_pi h)
public instance : T2Space (Point K S) := inferInstanceAs (T2Space {p : Obj K S → ℝ // IsPoint p})
lemma closed : IsClosed {p : Obj K S → ℝ | IsPoint p} := by
  rw [← closure_subset_iff_isClosed]
  intro q h
  have aux (E : Set _) (hc : IsClosed E) (hs : {p | IsPoint p} ⊆ E) : q ∈ E :=
    closure_minimal hs hc h
  have e (x) : Continuous (fun p : Obj K S → ℝ => p x) := continuous_apply x
  exact {
    zero := aux {p | p 0 = 0} (isClosed_eq (e _) continuous_const) (fun _ g => g.zero)
    one := aux {p | p 1 = 1} (isClosed_eq (e _) continuous_const) (fun _ g => g.one)
    nonneg := fun x =>
      aux {p | 0 ≤ p x} (isClosed_le continuous_const (e _)) (fun _ g => g.nonneg _)
    mul := fun x y =>
      aux {p | p (x*y) = p x * p y}
        (isClosed_eq (e _) ((e x).mul (e y))) (fun _ g => g.mul _ _)
    res := fun {x y} hxy =>
      aux {p | p y ≤ p x} (isClosed_le (e y) (e x)) (fun _ g => g.res hxy)
    direct := fun L t hr =>
      aux {p | p (Raw.of L (∑ j, t j)).obj = ∑ j, p (Raw.of L (t j)).obj}
        (isClosed_eq (e _) (continuous_finsetSum _ (fun _ _ => e _)))
        (fun _ g => g.direct L t hr)
  }
lemma compact [Finite S] [Nonempty S] : IsCompact {p : Obj K S → ℝ | IsPoint p} :=
  (isCompact_univ_pi fun x => isCompact_Icc (a := (0 : ℝ)) (b := tensorRank x))
    |>.of_isClosed_subset closed fun p hp _ _ =>
      ⟨hp.nonneg _,(show Point K S from ⟨p,hp⟩).le_rank _⟩
public instance [Finite S] [Nonempty S] : CompactSpace (Point K S) := isCompact_iff_compactSpace.mp compact
end Point
end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.FullWidth ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open OAI.NumberTheory.Transcendence
open Tensor
open Schanuel TensorPrice
open scoped Classical
variable {K S X I J : Type} [Field K]
namespace Full
open TensorClass Filter
variable (p : TensorPrice.Price K S)
public def value : TensorClass K S →*₀ ℝ where
  toFun := Quotient.lift p.ρ fun _ _ h => le_antisymm (p.ρ_res h.2) (p.ρ_res h.1)
  map_one' := p.ρ_one
  map_zero' := p.ρ_zero
  map_mul' := by
    intro x y
    obtain ⟨x,rfl⟩ := tensorClass_onto x
    obtain ⟨y,rfl⟩ := tensorClass_onto y
    exact p.ρ_mul x y
lemma value_tensorClass (x) : value p (tensorClass x) = p.ρ x := rfl
lemma mono : Monotone (value p) := by
  intro x y h
  obtain ⟨x,rfl⟩ := tensorClass_onto x
  obtain ⟨y,rfl⟩ := tensorClass_onto y
  exact p.ρ_res (tensorClass_le.mp h)
lemma nn (x) : 0 ≤ value p x := (map_zero (value p)).symm.le.trans (mono p (TensorClass.nonneg x))
lemma remove_linear {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ n : ℕ, a^n ≤ (n+1) * b^n) : a ≤ b := by
  by_contra! ba
  have ha := hb.trans_lt ba
  have h₁ := div_nonneg hb ha.le
  have h₂ := (div_lt_one ha).mpr ba
  obtain ⟨n, hn⟩ := (((tendsto_pow_const_mul_const_pow_of_lt_one 1 h₁ h₂).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one h₁ h₂)).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) + 0 < 1))).exists
  rw [pow_one, ← add_one_mul, div_pow, ← mul_div_assoc, div_lt_one (pow_pos ha n)] at hn
  exact hn.not_ge (h n)
variable [Finite S] [Nonempty S]
lemma sandwich (hp : p.width id = 1) [Fintype J] [Nonempty J] (x : J → TensorClass K S) :
    value p (∑ j, x j) ≤ Fintype.card J * ∑ j, value p (x j) ∧
    ∑ j, value p (x j) ≤ Fintype.card J * value p (∑ j, x j) := by
  constructor
  · obtain ⟨X,_,L,t,h,ht⟩ := (readingRules K S).exists_rep x
    obtain ⟨j,hj⟩ := p.ρ_sum L t id (by simp)
    rw [hp,one_mul,rpow_bits,mul_comm,← value_tensorClass,← value_tensorClass,direct L t h] at hj
    simp only [ht] at hj
    exact hj.trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun _ _ => nn p _) (Finset.mem_univ j)) (by positivity))
  · rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun _ hj =>
      mono p (Finset.single_le_sum (fun _ _ => TensorClass.nonneg _) hj))
lemma nat (hp : p.width id = 1) (n : ℕ) : value p n = n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [← diag_fin,value_tensorClass,p.ρ_of (Raw.label_ne _ _ _),p.label,hp,one_mul,
      rpow_bits,Fintype.card_fin]
lemma add (hp : p.width id = 1) (x y : TensorClass K S) :
    value p (x+y) = value p x + value p y := by
  have pair (n : ℕ) :
      value p (x+y)^n ≤ (n+1) * (value p x + value p y)^n ∧
      (value p x + value p y)^n ≤ (n+1) * value p (x+y)^n := by
    rw [← map_pow,add_pow,add_pow,← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
    simpa only [map_mul,map_pow,nat p hp,Fintype.card_fin,Nat.cast_add,Nat.cast_one] using
      sandwich p hp (fun i : Fin (n+1) => x^i.val * y^(n-i.val) * (n.choose i.val : TensorClass K S))
  exact le_antisymm
    (remove_linear (add_nonneg (nn p _) (nn p _)) fun n => (pair n).1)
    (remove_linear (nn p _) fun n => (pair n).2)
lemma isPoint (hp : p.width id = 1) : IsPoint p.ρ where
  zero := p.ρ_zero
  one := p.ρ_one
  nonneg := p.nonneg_ρ
  mul := p.ρ_mul
  res := p.ρ_res
  direct L t h := by
    simp only [← value_tensorClass,direct L t h]
    exact map_sum (⟨⟨value p,map_zero _⟩,add p hp⟩ : TensorClass K S →+ ℝ) ..
end Full
namespace Full
variable (p : TensorPrice.Price K S)
lemma log (x) : Real.logb 2 (p.ρ x) = p x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [p.ρ_of hx,Real.logb_rpow (by norm_num) (by norm_num)]
lemma scale (r : ℝ) (hr : 0 < r) (x) :
    (p.scale r hr.le).ρ x = p.ρ x ^ r := by
  by_cases hx : x = 0
  · simp [hx,Real.zero_rpow hr.ne']
  rw [TensorPrice.Price.ρ_of _ hx,p.ρ_of hx, TensorPrice.Price.scale_apply,mul_comm,
    Real.rpow_mul (by positivity)]
lemma pull {I : Type} (f : I → S) (x : Obj K I) :
    (p.pull f).ρ x = p.ρ (Obj.map f x) := by
  simp [TensorPrice.Price.ρ,Obj.map_eq_zero]
section
variable [Finite S]
lemma collapsed (hw : p.width id = 0) (x) : p x = 0 := by
  obtain ⟨n,hn⟩ := (coin_large x).exists
  refine le_antisymm ((p.res hn).trans ?_) (p.nonneg x)
  rw [TensorPrice.Price.pow,show p (coin K S) = 0 from hw,mul_zero]
public def normalized (hw : 0 < p.width id) :=
  p.scale _ (inv_pos.mpr hw).le
lemma norm_width (hw) : (normalized p hw).width id = 1 :=
  inv_mul_cancel₀ hw.ne'
lemma norm_un (hw) (x) :
    p.width id * normalized p hw x = p x :=
  mul_inv_cancel_left₀ hw.ne' _
lemma scaled : Scaled (p : Obj K S → ℝ) := by
  cases isEmpty_or_nonempty S
  · exact Or.inl p.empty_sites
  rcases (p.width_nonneg id).eq_or_lt with hw | hw
  · exact Or.inl (collapsed p hw.symm)
  · refine Or.inr ⟨⟨_,isPoint _ (norm_width p hw)⟩,_,hw, fun x => ?_⟩
    rw [show Real.logb 2 _ = normalized p hw x from log _ x, norm_un]
open TensorClass in
lemma soft [Nonempty S] [Fintype J] [Finite X]
    (L : Layout S X) (t : J → X → K) (read : ∀ s, Reads L t s) :
    SoftEq (p.width id) (p.ρ (Raw.of L (∑ j, t j)).obj) (fun j => p.ρ (Raw.of L (t j)).obj) := by
  unfold SoftEq
  split
  next hw =>
    simpa only [normalized,scale p _ (inv_pos.mpr hw)] using
      (isPoint _ (norm_width p hw)).direct L t read
  next h =>
    have z := le_antisymm (not_lt.mp h) (p.width_nonneg id)
    intro b
    constructor
    · exact fun e => ⟨(p.nonneg_ρ _).trans e,
        fun j => le_trans (p.ρ_res (tensorClass_le.mp (by
          rw [direct L t read]
          exact Finset.single_le_sum (fun i _ =>
            TensorClass.nonneg (tensorClass (Raw.of L (t i)).obj)) (Finset.mem_univ j)))) e⟩
    rintro ⟨hb,hb'⟩
    cases isEmpty_or_nonempty J
    · have hz : (Raw.of L (∑ j, t j)).obj = 0 :=
        Raw.obj_zero.mpr (show ∑ j, t j = 0 by simp)
      rwa [hz,p.ρ_zero]
    obtain ⟨j,hj⟩ := p.ρ_sum L t id (by simp)
    rw [z,zero_mul,Real.rpow_zero,mul_one] at hj
    exact hj.trans (hb' j)
end
lemma rates : IsRates (p : Obj K S → ℝ) :=
  fun _ => scaled (p.pull _)
lemma direct [Finite I] [Nonempty I] [Fintype J] [Finite X]
    (L : Layout S X) (t : J → X → K) (g : I → S)
    (supp : L.supp ⊆ Set.range g) (read : ∀ i, Reads L t (g i)) :
    SoftEq (p.width g) (p.ρ (Raw.of L (∑ j, t j)).obj) (fun j => p.ρ (Raw.of L (t j)).obj) := by
  let ι : Set.range g → S := Subtype.val
  let f := Function.invFun ι
  have hf : Function.LeftInverse f ι := Function.leftInverse_invFun Subtype.val_injective
  have hl : (L.map f).map ι = L := by
    rw [← Layout.map_comp]
    refine (L.map_congr ?_).trans L.map_id
    exact fun x hx => congrArg ι (hf ⟨x,supp hx⟩)
  have hr (a) : Reads (L.map f) t a := by
    have ha : Reads L t (ι a) := by
      obtain ⟨i,hi⟩ := a.2
      rw [show ι a = g i from hi.symm]
      exact read i
    exact fun j k x y hx hy e => ha j k x y hx hy (e _ (hf a))
  have e (u) : (p.pull ι).ρ (Raw.of (L.map f) u).obj = p.ρ (Raw.of L u).obj := by
    rw [pull]
    change p.ρ (Raw.of ((L.map f).map ι) u).obj = _
    rw [hl]
  have w : p.width ι = p.width g :=
    le_antisymm (p.width_mono (by simp [ι]; exact Set.Subset.rfl)) (p.width_mono (by simp [ι]; exact Set.Subset.rfl))
  simpa only [e,TensorPrice.Price.width_pull,Function.comp_id,w] using soft (p.pull ι) _ _ hr
end Full
end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.LogApprox ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open OAI.NumberTheory.Transcendence
open Tensor
open Schanuel TensorPrice
open scoped Classical
open TensorClass
namespace LogApprox
variable {K S : Type} [Field K] {A : Type*} (v : A → Point K S)
public def Approximable (f : A → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ x y : Obj K S, x ≠ 0 ∧ y ≠ 0 ∧
    ∀ a, |Real.log (v a x) - Real.log (v a y) - f a| ≤ ε
lemma add {f g : A → ℝ} (hf : Approximable v f) (hg : Approximable v g) : Approximable v (f+g) := by
  intro ε he
  obtain ⟨x,y,hx,hy,h⟩ := hf _ (half_pos he)
  obtain ⟨x',y',hx',hy',h'⟩ := hg _ (half_pos he)
  refine ⟨_,_,mul_ne_zero hx hx',mul_ne_zero hy hy', fun a => ?_⟩
  rw [Point.mul,Point.mul,Real.log_mul ((v a).pos hx).ne' ((v a).pos hx').ne',
    Real.log_mul ((v a).pos hy).ne' ((v a).pos hy').ne',Pi.add_apply]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (h a),abs_le.mp (h' a)]
lemma neg {f : A → ℝ} (hf : Approximable v f) : Approximable v (-f) := by
  intro ε he
  obtain ⟨x,y,hx,hy,h⟩ := hf _ he
  exact ⟨y,x,hy,hx,fun a => by rw [Pi.neg_apply,← abs_neg]; convert h a using 2; ring⟩
private lemma error (B c : ℝ) (hc : 0 ≤ c) (ε : ℝ) (he : 0 < ε) :
    ∃ n m : ℕ, 0 < n ∧ ∀ t : ℝ, 0 ≤ t → t ≤ B →
      |(m * Real.log (n+t) - m * Real.log n) - c*t| ≤ ε := by
  obtain ⟨n,h⟩ := exists_nat_gt (max 0 (((c*B)+1)*B/ε))
  have hn := (max_lt_iff.mp h).1
  let m := ⌊c*n⌋₊
  refine ⟨n,m,by exact_mod_cast hn, fun t ht hb => ?_⟩
  have hp := add_pos_of_pos_of_nonneg hn ht
  rw [← mul_sub,abs_sub_le_iff]
  constructor
  · apply sub_le_iff_le_add.mpr
    calc
      _ ≤ (m : ℝ) * (t/n) := by
        rw [← Real.log_div hp.ne' hn.ne']
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (Real.log_le_sub_one_of_pos (div_pos hp hn)).trans ?_
        field_simp
        linarith
      _ ≤ (c*n) * (t/n) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg hc hn.le)) (by positivity)
      _ ≤ _ := by field_simp; linarith
  · have lo : (m : ℝ) * (t/(n+t)) ≤ m * (Real.log (n+t) - Real.log n) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have q := Real.log_le_sub_one_of_pos (div_pos hn hp)
      rw [Real.log_div hn.ne' hp.ne'] at q
      have : n / (n+t) + t / (n+t) = 1 := by rw [← add_div,div_self hp.ne']
      linarith only [this,q]
    refine (sub_le_sub_left lo _).trans ?_
    have H : (c*(n+t) - (m:ℝ))*t ≤ (n+t)*ε := calc
      _ ≤ ((c*B)+1)*t := mul_le_mul_of_nonneg_right (by
        linarith only [show c*n < (m:ℝ)+1 from Nat.lt_floor_add_one _,
          mul_le_mul_of_nonneg_left hb hc]) ht
      _ ≤ ((c*B)+1)*B := by
        have := ht.trans hb
        gcongr
      _ ≤ _ := ((div_lt_iff₀ he).mp (max_lt_iff.mp h).2).le.trans (by gcongr; linarith)
    field_simp
    linarith only [H]
variable [Finite S] [Nonempty S]
lemma basic_nn (x : Obj K S) (c : ℝ) (hc : 0 ≤ c) : Approximable v (fun a => c * v a x) := by
  intro ε he
  obtain ⟨n,m,hn,h⟩ := error (tensorRank x) c hc ε he
  have : NeZero n := ⟨hn.ne'⟩
  let y : Obj K S := (Raw.label K id (Fin n)).obj
  have hy : y ≠ 0 := Raw.label_ne _ _ _
  obtain ⟨z,hz⟩ := tensorClass_onto (tensorClass y + tensorClass x)
  have hz' : z ≠ 0 :=
    (tensorClass_le.mp (show tensorClass y ≤ tensorClass z by rw [hz]; exact le_add_of_nonneg_right (TensorClass.nonneg _))).ne hy
  refine ⟨_,_,pow_ne_zero m hz',pow_ne_zero m hy, fun a => ?_⟩
  have vy : (v a) y = n := by rw [← Point.value_tensorClass,diag_fin,map_natCast]
  rw [Point.pow,Point.pow,vy,← Point.value_tensorClass,hz,map_add,Point.value_tensorClass,vy,Point.value_tensorClass,
    Real.log_pow,Real.log_pow]
  exact h _ ((v a).nonneg _) ((v a).le_rank _)
lemma basic (x : Obj K S) (c : ℝ) : Approximable v (fun a => c * v a x) := by
  rcases le_total 0 c with h | h
  · exact basic_nn _ _ _ h
  · convert neg v (basic_nn v x _ (neg_nonneg.mpr h)) using 1
    ext; simp
lemma zero : Approximable v 0 := by
  convert basic v 1 0 using 1
  ext; simp
theorem all [TopologicalSpace A] [CompactSpace A]
    (hv : Continuous v) (hi : Function.Injective v)
    (f : A → ℝ) (hf : Continuous f) : Approximable v f := by
  let eval : Obj K S →* C(A,ℝ) := {
    toFun := fun x => ⟨fun a => v a x,(Point.continuous_eval x).comp hv⟩
    map_one' := ContinuousMap.ext fun a => (v a).2.one
    map_mul' := fun x y => ContinuousMap.ext fun a => (v a).mul x y
  }
  let B := Algebra.adjoin ℝ (MonoidHom.mrange eval : Set C(A,ℝ))
  have sep : B.SeparatesPoints := by
    intro a b hab
    obtain ⟨x,hx⟩ : ∃ x, v a x ≠ v b x := by
      by_contra! he
      exact hab (hi (Subtype.ext (funext he)))
    exact ⟨_,⟨eval x,Algebra.subset_adjoin ⟨x,rfl⟩,rfl⟩,hx⟩
  have ok (g) (hg : g ∈ B.toSubmodule) : ∀ c : ℝ, Approximable v (⇑(c • g)) := by
    rw [Algebra.adjoin_eq_span,Submonoid.closure_eq] at hg
    induction hg using Submodule.span_induction with
    | mem _ hx => obtain ⟨x,rfl⟩ := hx; exact basic v x
    | zero => intro c; rw [smul_zero]; exact zero v
    | add x y _ _ ix iy => intro c; rw [smul_add]; exact add v (ix c) (iy c)
    | smul r x _ ix => intro c; rw [smul_smul]; exact ix _
  intro ε he
  obtain ⟨⟨g,hg⟩,h⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
      B sep f hf _ (half_pos he)
  obtain ⟨x,y,hx,hy,hxy⟩ := (show Approximable v g from one_smul ℝ g ▸ ok g hg 1) _ (half_pos he)
  refine ⟨x,y,hx,hy,fun a => ?_⟩
  have : |g a - f a| < ε/2 := h a
  exact (abs_sub_le _ (g a) _).trans
    ((add_le_add (hxy a) this.le).trans (add_halves _).le)
theorem detect (φ : Point K S) (s : Set (Point K S)) (hs : IsClosed s)
    (h : ∀ (x y : Obj K S), x ≠ 0 → y ≠ 0 →
      (∀ ψ ∈ s, (ψ : Point K S) x ≤ ψ y) → φ x ≤ φ y) :
    φ ∈ s := by
  by_contra hφ
  obtain ⟨f,h₀,h₁,_⟩ := exists_continuous_zero_one_of_isClosed hs isClosed_singleton
    (Set.disjoint_singleton_right.mpr hφ)
  obtain ⟨x,y,hx,hy,k⟩ := all id continuous_id Function.injective_id
    (fun ψ => f ψ - 1/2) (f.continuous.sub continuous_const) (1/4) (by norm_num)
  simp only [id_eq,abs_le] at k
  have e := h x y hx hy (fun ψ hψ =>
    (Real.log_le_log_iff (ψ.pos hx) (ψ.pos hy)).mp
      (by linarith only [k ψ, show f ψ = 0 from h₀ hψ]))
  linarith only [k φ, show f φ = 1 from h₁ rfl, Real.log_le_log (φ.pos hx) e]
end LogApprox
theorem compactLogApprox : CompactApprox := by
  intro K S _ _ _ s hs f hf ε he
  let := isCompact_iff_compactSpace.mp hs
  obtain ⟨x,y,hx,hy,h⟩ := LogApprox.all _ continuous_subtype_val Subtype.val_injective f hf ε he
  exact ⟨x,y,1,hx,hy,Nat.one_pos,fun a => by simpa using h a⟩
theorem pointLogApprox : PointApprox where
  approx f hf ε he := by
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    obtain ⟨x,y,hx,hy,h⟩ := LogApprox.all id continuous_id Function.injective_id
      _ (hf.mul (continuous_const (y := Real.log 2))) _ (mul_pos he hl)
    refine ⟨x,y,1,hx,hy,Nat.one_pos, fun a => ?_⟩
    rw [Nat.cast_one,div_one,Real.logb,Real.logb,← sub_div,div_sub' hl.ne',
      abs_div,abs_of_pos hl,div_le_iff₀ hl,mul_comm (Real.log _)]
    exact h a
end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Restriction ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open OAI.NumberTheory.Transcendence
open Tensor
open Schanuel TensorPrice
open scoped Classical
variable {K S I J X : Type} [Field K]
namespace Wiring
lemma Couples.res {x y : Raw K S} {k : x.X × y.X → K}
    (h : Couples x y k) : x.obj.Res y.obj := by
  rw [Obj.res_obj]
  exact ⟨k,h⟩
private lemma pure_all [Finite X] (L : Layout S X) (p : X → S → Prop)
    (h : ∀ s x y, L.rel s x y → p x s → p y s) :
    L.Pure (fun x => if ∀ s, p x s then (1:K) else 0) := by
  let D := {x // ¬ (∀ s, p x s)}
  let := Fintype.ofFinite D
  choose f hf using fun i : D => not_forall.mp i.property
  have hp : L.Pure (fun x => ∏ i : D, if p x (f i) then (1:K) else 0) :=
    Layout.pure_prod fun i _ => Layout.At.pure (s := f i)
      (fun x y e => if_congr ⟨h _ _ _ e, h _ _ _ (L.symm e)⟩ rfl rfl)
  refine hp.congr ?_
  intro x
  rw [Finset.prod_boole]
  split_ifs with g u u
  · rfl
  · exact (hf ⟨x,u⟩ (g _ (Finset.mem_univ _))).elim
  · exact (g (fun _ _ => u _)).elim
  · rfl
private lemma couple_tree [Finite I] [Fintype J] [Finite X]
    (f : I → S) (a b : J → S) (h : Spans f a b) (d : X) :
    Couples (Raw.pi (fun j => Raw.edge K (a j) (b j) X)) (Raw.label K f X)
      (fun p => if ∀ s, Vertex f a b d p s then 1 else 0) := by
  refine ⟨pure_all _ _ ?_, ?_⟩
  · rintro s p q e ⟨x,l,w,u,v⟩
    exact ⟨x,l,fun i hi => by subst s; exact (e.2 i rfl).symm.trans (w i rfl),
      fun j hj => by subst s; exact ((e.1 j).1 rfl).symm.trans (u j rfl),
      fun j hj => by subst s; exact ((e.1 j).2 rfl).symm.trans (v j rfl)⟩
  intro (o : I → X)
  change (shared I X K) o =
    ∑ᶠ e : J → X × X, (∏ j, wire X K (e j)) *
      if ∀ s, Vertex f a b d (e,o) s then 1 else 0
  obtain ⟨r,hr⟩ : ∃ r : X, ∀ i, (∀ i' j, o i' = o j) → o i = r := by
    cases isEmpty_or_nonempty I
    · exact ⟨d,fun i _ => isEmptyElim i⟩
    · exact ⟨o Classical.ofNonempty, fun i g => g _ _⟩
  let v s := if Linked f a b s then r else d
  let g (j : J) := (v (a j), v (b j))
  have iff (e : J → X × X) :
      ((∀ j, (e j).1 = (e j).2) ∧ (∀ s, Vertex f a b d (e,o) s)) ↔
      (∀ i j, o i = o j) ∧ e = g := by
    constructor
    · rintro ⟨E,V⟩
      choose u L o' a' b' using V
      have A (j) : (e j).1 = u (a j) := a' _ _ rfl
      have B (j) : (e j).2 = u (b j) := b' _ _ rfl
      have O (i) : o i = u (f i) := o' _ _ rfl
      have eq (j) : u (a j) = u (b j) := by rw [← A,← B,E]
      have iso (x : X) (j) :
          a j ∈ {s | u s = x} ↔ b j ∈ {s | u s = x} := by simp only [Set.mem_ofPred_eq,eq]
      have R (i j) : o i = o j := (O i).trans ((h _ (iso (o j)) i j).mpr (O j).symm)
      have uq (s) : u s = v s := by
        unfold v
        split_ifs with l
        · exact l _ (fun i => (O i).symm.trans (hr i R)) (iso r)
        exact L s l
      exact ⟨R,funext fun j => Prod.ext ((A j).trans (uq _)) ((B j).trans (uq _))⟩
    · rintro ⟨R,rfl⟩
      refine ⟨fun j => if_congr ?_ rfl rfl, fun s =>
        ⟨v s,fun h => if_neg h,?_,fun _ h => congrArg v h,fun _ h => congrArg v h⟩⟩
      · exact ⟨fun ha c i k => (k j).mp (ha c i k),fun hb c i k => (k j).mpr (hb c i k)⟩
      · rintro i rfl
        exact (hr i R).trans (if_pos (show Linked f a b (f i) from fun _ hf _ => hf i)).symm
  let := Fintype.ofFinite X
  simp only [finsum_eq_sum_of_fintype, wire, Finset.prod_boole, Finset.mem_univ,
    forall_const, ite_mul, one_mul, zero_mul, ← ite_and, iff]
  simp [shared, and_comm (a := ∀ i j, o i = o j), ite_and]
end Wiring
theorem explicitWiring : ExplicitWiring where
  tree := Wiring.couple_tree
  contract {K S X Y} _ _ _ L t a b := by
    refine ⟨Layout.pure_eq (M := L.prod (.wire a b Y)) ?_ ?_, ?_⟩
    · exact fun _ _ _ e => ⟨e.1.1.1,e.1.1.2,e.1.2.2⟩
    · exact fun _ _ _ e => ⟨e.2.1,e.1.2.1,e.2.2⟩
    rintro ⟨x,y⟩
    change t (x,y) = ∑ᶠ p : (X × Y) × (Y × Y),
      t p.1 * wire Y K p.2 *
        if (p.1.1,p.1.2,p.2.2) = (x,p.2.1,y) then 1 else 0
    rw [finsum_eq_single _ ((x,y),(y,y))]
    · simp [wire]
    · rintro ⟨⟨_,_⟩,u,v⟩ h
      simp only [Prod.mk.injEq, wire]
      split_ifs with e g
      · obtain ⟨rfl,rfl,rfl⟩ := g
        subst_vars; contradiction
      all_goals simp
lemma wiring : Wiring K S := by
  let := explicitWiring
  have move {X Y : Type} [Finite X] [Finite Y]
      (L : Layout S X) (t : X × Y → K) (a b : S) :
      let x s := (Raw.of (L.prod (Layout.atom s Y)) t).obj
      (x a * (Raw.edge K a b Y).obj).Res (x b) := by
    simpa only [Raw.prod_obj] using (ExplicitWiring.contract L t a b).res
  refine ⟨?_,?_,fun a b c X _ _ => move (.atom a X) (wire X K) b c,@move⟩
  · intros I J _ _ f a b h X _ _
    rw [← Raw.pi_obj]
    exact (ExplicitWiring.tree f a b h (Classical.ofNonempty : X)).res
  · intros I _ f i j X _ _
    rw [Raw.edge_label]
    refine Raw.label_drop K ?_
    rintro _ ⟨b,rfl⟩
    cases b
    · exact ⟨i,rfl⟩
    · exact ⟨j,rfl⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Extension ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor
open scoped Classical
open Filter Topology
open scoped Pointwise
variable {K S S' I X : Type} [Field K]
lemma AsymptoticSpan.unmap {x : Obj K S} {i : S → S'} {f : S' → S}
    {Y : Set (Obj K S')} {Z : Set (Obj K S)}
    (h : AsymptoticSpan (Obj.map i x) Y) (hi : Function.LeftInverse f i)
    (g : (Packets Y).pre i ⊆ Packets Z) :
    AsymptoticSpan x Z := by
  intro c ε he
  obtain ⟨A,hf,ha,t⟩ := h c ε he
  refine ⟨A.pre i, Alpha.finite_pre hf hi, fun p hp => g (ha hp), ?_⟩
  filter_upwards [t] with n tn
  rw [← map_pow] at tn
  exact tn.word_unmap hi
lemma AsymptoticOrder.retract {i : S → S'}
    {A Z : Set (Obj K S)} {Y : Set (Obj K S')}
    (h : AsymptoticOrder (Obj.map i '' A) Y)
    [Finite I] [Nonempty I] (f : I → S' → S)
    (hf : ∀ j, Function.LeftInverse (f j) i)
    (g : ∀ (m : ℕ) y, y ∈ Y^m → ∃ j, Obj.map (f j) y ∈ Z^m) :
    AsymptoticOrder A Z := by
  intro T _ _ r m x hx s z hr
  let d : T → I → T := fun a _ => a
  let e : I → (I → T) → T := fun j u => u j
  have hed (j) : Function.LeftInverse (e j) d := fun _ => rfl
  let b : S' → I → T := fun s j => r (f j s)
  have hx' : Obj.map d x ∈ (Obj.map b '' (Obj.map i '' A)) ^ m := by
    rw [← Set.image_pow] at hx
    rw [← Set.image_pow, ← Set.image_pow]
    obtain ⟨x,hx,rfl⟩ := hx
    refine ⟨_, ⟨x,hx,rfl⟩,?_⟩
    rw [Obj.map_map,Obj.map_map,
      show b ∘ i = d ∘ r from funext (fun _ => funext (fun j => congrArg r (hf j _)))]
  have hr' := hr.map d
  rw [map_mul] at hr'
  refine (h _ b m _ hx' _ _ hr').unmap (hed Classical.ofNonempty) ?_
  rintro ⟨n,u⟩ ⟨w,hw,k⟩
  change w.Res (Obj.map d u) at k
  rw [mul_pow, Set.singleton_pow, ← pow_mul, ← Set.image_pow] at hw
  obtain ⟨_,rfl,_,⟨y,hy,rfl⟩,rfl⟩ := hw
  obtain ⟨j,hj⟩ := g _ _ hy
  have mvd : Obj.map (e j) (Obj.map b y) = Obj.map r (Obj.map (f j) y) := by
    rw [Obj.map_map,Obj.map_map]
    rfl
  have k' := k.map (e j)
  rw [map_mul,map_pow,mvd,Obj.leftInverse_map (hed j),Obj.leftInverse_map (hed j)] at k'
  refine ⟨_,?_,k'⟩
  rw [mul_pow,Set.singleton_pow, ← pow_mul, ← Set.image_pow]
  exact Set.mul_mem_mul rfl ⟨_,hj,rfl⟩
lemma balance {k m : ℕ} (hk : 0 < k) (w : Fin (k*m) → ℝ) (b M : ℝ)
    (hw : ∀ i, w i ∈ Set.Icc 0 M)
    (h : ∑ i, w i ≤ m*b) :
    ∃ e : Fin m × Fin k ≃ Fin (k*m), ∀ i, ∑ j, w (e (i,j)) ≤ b + M := by
  obtain _|k := k
  · cases hk
  let e := (Equiv.prodComm (Fin m) (Fin (k+1))).trans
    (finProdFinEquiv.trans (Tuple.sort w))
  refine ⟨e,fun i => ?_⟩
  have dif (i') : ∑ j, w (e (i,j)) ≤ ∑ j, w (e (i',j)) + M := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun j => w (e (i',j)))]
    refine add_le_add ((Finset.sum_le_sum (fun j _ => ?_)).trans
      (le_add_of_nonneg_left (hw _).1)) (hw _).2
    refine Tuple.monotone_sort w (a := finProdFinEquiv (j.castSucc,i))
      (b := finProdFinEquiv (j.succ,i')) ?_
    change i.val + m*j.val ≤ i'.val + m*(j.val + 1)
    rw [Nat.mul_add,Nat.mul_one];omega
  have sum : ∑ i', ∑ j, w (e (i',j)) = ∑ a, w a :=
    (Fintype.sum_prod_type (fun p => w (e p))).symm.trans (e.sum_comp _)
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  rw [← mul_le_mul_iff_right₀ hm,mul_add]
  have d := Finset.sum_le_sum (s := Finset.univ) (fun i' _ => dif i')
  simp only [Finset.sum_add_distrib, sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at d
  exact d.trans (add_le_add h le_rfl)
section
variable [Fintype I] [Nonempty I] (p : Price K S)
  (i : S → S') (f : I → S' → S)
  (hf : ∀ j, Function.LeftInverse (f j) i)
  (t : I → ℝ) (ht : ∀ j, 0 ≤ t j) (hone : ∑ j, t j = 1)
include ht hone in
lemma some_le_average (c : I → ℝ) :
    ∃ j, c j ≤ ∑ l, t l * c l := by
  obtain ⟨j,hj⟩ := Finite.exists_min c
  exact ⟨j, calc
    c j = ∑ l, t l * c j := by rw [← Finset.sum_mul,hone,one_mul]
    _ ≤ _ := Finset.sum_le_sum (fun _ _ => mul_le_mul_of_nonneg_left (hj _) (ht _))⟩
include hf ht hone
lemma stretch_bound (A : Menu K S) (Y : Menu K S') (b : ℝ)
    (hb : ∀ y ∈ Y, ∑ j, t j * p (Obj.map (f j) y) ≤ b)
    (h : Menu.R (Menu.map i A) Y) :
    p.pay A ≤ b := by
  let W := Finset.univ.sup' Finset.univ_nonempty (fun j => Menu.map (f j) Y)
  have mem (j) (y) (hy : y ∈ Y) : Obj.map (f j) y ∈ W :=
    (Menu.mem_sup' _).mpr ⟨j,Finset.mem_univ _,Menu.mem_map.mpr ⟨y,hy,rfl⟩⟩
  let M := p.pay W
  apply Tropical.le_of_amortized M
  intro k hk
  let Z : Menu K S := ⟨{x | x ∈ W^k ∧ p x ≤ k*b+M}, ((W^k).finite).subset
    (fun _ hx => hx.1), by
      obtain ⟨y,hy,z⟩ := Y.live
      obtain ⟨j,hj⟩ := some_le_average t ht hone (fun j => p (Obj.map (f j) y))
      refine ⟨_, ⟨Menu.pow_mem (mem j y hy) k,?_⟩, pow_ne_zero k (by simpa using z)⟩
      rw [p.pow]
      exact (mul_le_mul_of_nonneg_left (hj.trans (hb y hy)) (by positivity)).trans
        (le_add_of_nonneg_right (p.pay_nonneg _))⟩
  rw [← p.pay_pow]
  suffices H : Menu.R (A^k) Z from
    (p.pay_tx H).trans (p.pay_le.mpr (fun _ hx => hx.2))
  have hk' : Menu.R (Menu.map i (A^k)) (Y^k) := by
    rw [map_pow]
    exact AsymptoticOrder.pow h _
  refine AsymptoticOrder.retract hk' f hf ?_
  intro m y hy
  rw [Menu.coe_pow, ← pow_mul] at hy
  obtain ⟨w,hw,rfl⟩ := Set.mem_pow_iff_prod.mp hy
  obtain ⟨j,hj⟩ := some_le_average t ht hone (fun j => ∑ l, p (Obj.map (f j) (w l)))
  simp_rw [Finset.mul_sum] at hj
  rw [Finset.sum_comm] at hj
  let x := fun l => Obj.map (f j) (w l)
  have hx (l) : x l ∈ W := mem _ _ (hw l)
  have tot : ∑ l, p (x l) ≤ m*(k*b) := by
    calc
      _ ≤ ∑ _l : Fin (k*m), b := hj.trans (Finset.sum_le_sum (fun _ _ => hb _ (hw _)))
      _ = _ := by simp; ring
  obtain ⟨e,he⟩ := balance hk (fun l => p (x l)) _ M
    (fun l => ⟨p.nonneg _,p.le_pay (hx l)⟩) tot
  refine ⟨j,Set.mem_pow_iff_prod.mpr ⟨fun u => ∏ l, x (e (u,l)), fun u =>
    ⟨Set.mem_pow_iff_prod.mpr ⟨_,fun _ => hx _,rfl⟩,
      (p.prod_le _ _).trans (he u)⟩,?_⟩⟩
  rw [map_prod]
  exact (Fintype.prod_prod_type (fun a => x (e a))).symm.trans (e.prod_comp _)
lemma stretch_finite [Finite S'] :
    ∃ q : Price K S', q.pull i = p ∧
      ∀ x, q x ≤ ∑ j, t j * p (Obj.map (f j) x) := by
  let r x := ∑ j, t j * p (Obj.map (f j) x)
  let L (m : Menu K S') b := ∃ A, Menu.map i A = m ∧ p.pay A = b
  let U (m : Menu K S') b := ∀ x ∈ m, r x ≤ b
  have c : Tropical.Constraints L U := {
    one := ⟨1,map_one _,p.pay_one⟩
    upper := by
      rintro _ _ ⟨A,rfl,rfl⟩ _ ⟨x,hx,rfl⟩
      have e (j) := Obj.leftInverse_map (hf j) x
      simp only [r,e,← Finset.sum_mul,hone,one_mul]
      exact p.le_pay hx
    mul := by
      rintro _ _ _ _ ⟨A,rfl,rfl⟩ ⟨B,rfl,rfl⟩
      exact ⟨_,map_mul _ _ _,p.pay_mul _ _⟩
    mul_upper := by
      rintro m n a b ha hb _ ⟨x,hx,y,hy,rfl⟩
      refine le_trans ?_ (add_le_add (ha x hx) (hb y hy))
      unfold r
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun j _ => ?_)
      rw [map_mul,← mul_add]
      exact mul_le_mul_of_nonneg_left (p.mul_le _ _) (ht j)
    sup := by
      rintro _ _ _ _ ha hb x (h|h)
      · exact le_max_of_le_left (ha x h)
      · exact le_max_of_le_right (hb x h)
  }
  have up {x} (h : x ≠ 0) : U (Menu.single x h) (r x) := fun _ hy => (congrArg r hy).le
  obtain ⟨v,hv,he,hb⟩ := Menu.compatible.extend coin_unit (up coin_ne) c (by
    rintro _ Y _ b ⟨A,rfl,rfl⟩
    exact stretch_bound p i f hf t ht hone A Y b)
  obtain ⟨q,rfl⟩ := Price.of_tropical hv
  refine ⟨q,Price.ext_pay (fun A => (q.pay_pull i A).trans (he _ _ ⟨_,rfl,rfl⟩)),
    fun x => ?_⟩
  by_cases z : x = 0
  · simp [z]
  rw [← q.pay_single z]
  exact hb _ _ (up z)
end
lemma stretch [Finite S'] (p : Price K S) (i : S → S') (f g : S' → S)
    (hf : Function.LeftInverse f i) (hg : Function.LeftInverse g i)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ q : Price K S', q.pull i = p ∧
      ∀ x, q x ≤ (1-t) * p (Obj.map f x) + t * p (Obj.map g x) := by
  simpa [Fintype.sum_bool] using stretch_finite p i (fun b : Bool => cond b f g)
    (by rintro (_|_); exact hg; exact hf) (fun b => cond b (1-t) t)
    (by rintro (_|_); exact ht.1; exact sub_nonneg.mpr ht.2) (by simp)
end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Mask ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor
open scoped Classical
open Filter Topology
open scoped Pointwise
variable {K S S' I X : Type} [Field K]
variable {Y : Type}
public def Mask (r s : Raw K S) : Prop :=
  ∃ k : r.X × s.X → ℤ, (r.lay.prod s.lay).Pure k ∧
    (∀ p, k p = 0 ∨ k p = 1) ∧
    ∀ j, s.val j = ∑ᶠ i, r.val i * (k (i,j) : K)
lemma Mask.res {r s : Raw K S} (h : Mask r s) : r.obj.Res s.obj :=
  let ⟨_,hk,_,e⟩ := h
  Obj.res_obj.mpr ⟨_,hk.hom (Int.castRingHom K),e⟩
lemma mask_basis (r : Raw K S) (hz : r.obj ≠ 0) [Finite X] (L : Layout S X) (i : X) :
    ∃ d : K, d ≠ 0 ∧ Mask r (Raw.of L (fun j => if j = i then d else 0)) := by
  let := Fintype.ofFinite r.X
  obtain ⟨x,z⟩ := r.exists_ne hz
  refine ⟨r.val x,z,_,Layout.pure_eq (r.lay.prod L).local_id
    ((r.lay.prod L).local_const _ (x,i)),?_,?_⟩
  · intro; split <;> simp
  · intro j
    change (if j = i then _ else _) = _
    simp [finsum_eq_sum_of_fintype, ite_and]
public def Receives (A : Alpha K S) (V : Set (Obj K S)) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ x ∈ V^m, ∃ r : Raw K S, r.obj = x ∧
    ∀ (n : ℕ), 0 < n → ∀ s : Raw K S, Mask (r.power n) s → (m*n,s.obj) ∈ A
section
variable {A : Alpha K S} {V : Set (Obj K S)}
lemma Receives.complete (h : Receives A V) (hl : Live V) : Complete A := by
  apply complete_of_basis
  intro m hm X _ L i
  obtain ⟨x,hx,z⟩ := hl.pow m
  obtain ⟨r,rfl,hr⟩ := h m hm x hx
  obtain ⟨d,hd,k⟩ := mask_basis (r.power 1) (by rwa [Raw.power_obj,pow_one]) L i
  exact ⟨d,hd,by simpa using hr _ Nat.one_pos _ k⟩
variable [Finite S]
lemma rate_mask (hc : Complete A) {m : ℕ} (hm : 0 < m)
    (r s : Raw K S) (h : r.obj.Res s.obj)
    (g : ∀ n : ℕ, 0 < n → ∀ z : Raw K S, Mask (r.power n) z → (m*n,z.obj) ∈ A) :
    Rate A m s.obj 0 := by
  let := Fintype.ofFinite S
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite s.X
  obtain ⟨k,hk,e⟩ := (Layout.res_iff ..).mp (Obj.res_obj.mp h)
  apply rate_of_exact hc hm
  intro ε he
  obtain ⟨n,hn,np⟩ := ((eventually_gt_atTop 0).and
    (eventually_poly_le (Fintype.card (r.X × s.X))
      (show 0 < ε*m by positivity))).exists
  obtain ⟨B,_,hB,c,k',sync,pure,zeroone⟩ := TensorHeight.mask_pow hk n
  let mask (b : B) (z : (Fin n → r.X) × (Fin n → s.X)) :=
    k' b (fun i => (z.1 i,z.2 i))
  have sync' (x : Fin n → r.X) (y : Fin n → s.X) :
      ∏ i, k (x i,y i) = ∑ b, c b * mask b (x,y) :=
    sync (fun i => (x i,y i))
  let t b y := ∑ x, tpow r.val n x * (mask b (x,y) : K)
  have sum (y) : tpow s.val n y = ∑ b, c b * t b y := by
    simp_rw [tpow_apply,e,Fintype.prod_sum, Finset.prod_mul_distrib, sync', Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [t, Finset.mul_sum,mul_left_comm]
  have masks (b) : Mask (r.power n) (Raw.of (s.lay.pow n) (t b)) := by
    refine ⟨mask b,(pure b).pull (fun _ _ _ h i => ⟨h.1 i,h.2 i⟩),fun _ => zeroone b _,?_⟩
    intro y
    rw [finsum_eq_sum_of_fintype]
  refine ⟨n,hn,?_⟩
  rw [← Raw.power_obj]
  refine (Single.of_sum (s.lay.pow n) _ t c sum
    (fun b => Single.atom (g n hn _ (masks b)) (by positivity))).mono Set.Subset.rfl ?_
  rw [add_zero,Nat.cast_mul,← mul_assoc]
  rcases isEmpty_or_nonempty B with _|_
  · rw [bits_subsingleton]; positivity
  · rw [bits_le_iff]
    exact le_trans (by exact_mod_cast hB) np
lemma AsymptoticSpan.mask {x : Obj K S} (buy : AsymptoticSpan x V) (hl : Live V) (h : Receives A V) :
    Rate A 1 x 0 := by
  have hc := h.complete hl
  refine (buy_iff.mp buy).substitute hc Nat.one_pos ?_
  rintro m z ⟨y,hy,k⟩ hm
  obtain ⟨r,rfl,g⟩ := h m hm y hy
  obtain ⟨s,rfl⟩ := z.exists_rep
  exact rate_mask hc hm _ _ k g
end
variable {F : Type} [Field F] (σ : K →+* F)
lemma Raw.unbase [Finite X] (L : Layout S X) (t : X → F)
    (x : Obj K S) (h : (of L t).obj = Obj.base σ x) :
    ∃ u : X → K, (of L u).obj = x ∧ ∀ i, σ (u i) = t i := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  rw [← base_obj] at h
  rcases obj_eq.mp h with ⟨e,he,k⟩ | ⟨z,k⟩
  · exact ⟨fun i => r.val (e i),obj_eq.mpr (.inl ⟨e,he,fun _ => rfl⟩),fun i => (k i).symm⟩
  · refine ⟨0,(obj_zero.mpr rfl).trans ((base_obj_zero σ).mp (obj_zero.mpr k)).symm,?_⟩
    change t = 0 at z
    simp [z]
lemma ShortEntry.base {c : ℝ} {x : K} (h : ShortEntry c x) : ShortEntry c (σ x) := by
  intro hf
  obtain ⟨hx,g⟩ := h (NumberField.of_ringEquiv _ _ σ.rangeRestrictFieldEquiv.symm)
  exact ⟨hx.map σ.toIntAlgHom,fun τ => g (τ.comp σ)⟩
lemma DualBound.unbase {A : Set (Obj K S)} {B : Set (Obj F S)}
    {c b : ℝ} {x : Obj K S}
    (t : DualBound B c b (Obj.base σ x)) (g : B ⊆ Obj.base σ '' A) :
    DualBound A c b x := by
  rintro X _ L v rfl
  obtain ⟨W,n,m,h⟩ := t _ L (fun i => σ (v i)) rfl
  have lift (w) (hw : w ∈ W) : ∃ u : X → K, (Raw.of L u).obj ∈ A ∧ ∀ i, σ (u i) = w i := by
    obtain ⟨y,hy,e⟩ := g (m w hw)
    obtain ⟨u,rfl,k⟩ := Raw.unbase σ L w y e.symm
    exact ⟨_,hy,k⟩
  choose! u hu e using lift
  refine Tests.of_family W u n hu (fun f hf k => σ.injective ?_)
  rw [map_zero,map_sum]
  simp_rw [map_mul]
  refine h (fun i => σ (f i)) (fun i => (hf i).base _) (fun w hw => ?_)
  simpa [map_sum,e w hw] using congrArg σ (k w hw)
lemma Mask.unbase (r : Raw K S) (s : Raw F S) (h : Mask (r.base σ) s) :
    ∃ x : Obj K S, r.obj.Res x ∧ Obj.base σ x = s.obj := by
  let := Fintype.ofFinite r.X
  obtain ⟨k,hk,d,e⟩ := h
  let t (j : s.X) := ∑ i, r.val i * (k (i,j) : K)
  have m : Mask r (Raw.of s.lay t) :=
    ⟨k,hk,d,fun _ => by rw [finsum_eq_sum_of_fintype]⟩
  have eq : (fun j => σ (t j)) = s.val := by
    funext j
    rw [e,finsum_eq_sum_of_fintype]
    simp only [t,map_sum,map_mul,map_intCast]
  exact ⟨_,m.res,congrArg (fun v => (Raw.of s.lay v).obj) eq⟩
lemma Raw.base_power (r : Raw K S) (n : ℕ) :
    (r.power n).base σ = (r.base σ).power n :=
  congrArg (Raw.of (r.lay.pow n)) (funext (fun x => _root_.map_prod σ (fun i => r.val (x i)) Finset.univ))
variable {V : Set (Obj K S)}
public def basePkt (p : ℕ × Obj K S) : ℕ × Obj F S := (p.1,Obj.base σ p.2)
lemma receives_base :
    Receives (basePkt σ '' Packets V) (Obj.base σ '' V) := by
  intro m _ x hx
  rw [← Set.image_pow] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  obtain ⟨r,rfl⟩ := y.exists_rep
  refine ⟨r.base σ, rfl, fun n _ s h => ?_⟩
  rw [← Raw.base_power] at h
  obtain ⟨z,hz,e⟩ := h.unbase σ _ _
  refine ⟨(m*n,z),⟨_,?_,hz⟩,Prod.ext rfl e⟩
  change _ ∈ V^(m*n)
  rw [pow_mul,Raw.power_obj]
  exact Set.pow_mem_pow hy
lemma words_base {A : Alpha K S} {B : Alpha F S} (h : B ⊆ basePkt σ '' A)
    (n : ℕ) :
    Words B n ⊆ Obj.base σ '' Words A n := by
  rintro _ ⟨I,_,l,w,hl,hw,rfl,rfl⟩
  have e (i) : ∃ x, (l i,x) ∈ A ∧ Obj.base σ x = w i := by
    obtain ⟨⟨m,x⟩,hx,k⟩ := h (hw i)
    change (m,_) = _ at k
    obtain ⟨rfl,g⟩ := Prod.mk.inj k
    exact ⟨_,hx,g⟩
  choose x hx g using e
  exact ⟨_,⟨_,inferInstance,_,_,hl,hx,rfl,rfl⟩,by rw [map_prod]; simp [g]⟩
lemma Live.base (h : Live V) : Live (Obj.base σ '' V) :=
  let ⟨_,hx,z⟩ := h
  ⟨_,⟨_,hx,rfl⟩,by simpa using z⟩
lemma AsymptoticSpan.unbase [Finite S] {x : Obj K S}
    (buy : AsymptoticSpan (Obj.base σ x) (Obj.base σ '' V)) (hl : Live V) :
    AsymptoticSpan x V := by
  rw [buy_iff]
  intro c hc ε he
  obtain ⟨D,hD,h,t⟩ := buy.mask (hl.base σ) (receives_base σ) c hc ε he
  have := hD.fintype
  choose a ha e using fun d : D => h d.2
  refine ⟨Set.range a, Set.finite_range _,Set.range_subset_iff.mpr ha,?_⟩
  filter_upwards [t] with n tn
  rw [← map_pow] at tn
  exact tn.unbase σ (words_base σ (fun d hd => ⟨_,Set.mem_range_self ⟨d,hd⟩,e _⟩) _)
lemma AsymptoticOrder.unbase {U : Set (Obj K S)}
    (t : AsymptoticOrder (Obj.base σ '' U) (Obj.base σ '' V)) (hl : Live V) :
    AsymptoticOrder U V := by
  intro T _ _ f m x hx s z k
  by_cases z0 : z = 0
  · rw [z0]; exact AsymptoticSpan.zero _
  have sl := Live.singleton ((mul_ne_zero_iff.mp (k.ne z0)).1)
  refine AsymptoticSpan.unbase σ ?_ (sl.mul ((hl.map f).pow _))
  have eq (W : Set (Obj K S)) :
      (Obj.map f '' (Obj.base σ '' W))^m =
      Obj.base σ '' (Obj.map f '' W)^m := by
    rw [Set.image_pow,Set.image_image,Set.image_image]
    simp_rw [Obj.map_base]
  rw [Set.image_mul,Set.image_singleton,← eq]
  refine t _ f m (Obj.base σ x) (by rw [eq]; exact ⟨_,hx,rfl⟩) _ _ ?_
  rw [← map_mul]
  exact k.base σ
public def Menu.base : Menu K S →* Menu F S where
  toFun m := ⟨_,m.finite.image _,m.live.base σ⟩
  map_one' := SetLike.coe_injective (by
    change _ '' (1 : Set (Obj K S)) = 1
    rw [Set.image_one,map_one]
    rfl)
  map_mul' _ _ := SetLike.coe_injective (Set.image_mul _)
lemma Menu.base_single {x : Obj K S} (hx : x ≠ 0) :
    base σ (single x hx) = single (Obj.base σ x) (by simpa using hx) :=
  SetLike.coe_injective Set.image_singleton
lemma Raw.base_label [Finite I] (g : I → S) [Finite X] :
    (label K g X).base σ = label F g X := by
  refine congrArg (of (Layout.shared g X)) (funext (fun x => ?_))
  change σ (shared _ _ _ x) = shared _ _ _ x
  unfold shared
  split <;> simp
lemma Raw.base_edge (a b : S) [Finite X] :
    (edge K a b X).base σ = edge F a b X := by
  refine congrArg (of (Layout.wire a b X)) (funext (fun x => ?_))
  change σ (wire _ _ x) = wire _ _ x
  unfold wire
  split <;> simp
lemma Menu.base_coin [Finite S] :
    base σ (single (coin K S) coin_ne) = single (coin F S) coin_ne := by
  apply SetLike.coe_injective
  rw [base_single]
  simp only [coe_single,coin,← Raw.base_obj,Raw.base_label]
lemma extend_finite [Finite S] (p : Price K S) :
    ∃ q : Price F S, ∀ x, q (Obj.base σ x) = p x := by
  obtain ⟨v,hv,h⟩ := Menu.compatible.extend_image p.tropical (Menu.base σ)
    (fun _ _ => SetLike.coe_injective (Set.image_union ..))
    (fun _ m t => AsymptoticOrder.unbase σ t m.live) (by rw [Menu.base_coin]; exact coin_unit)
  obtain ⟨q,rfl⟩ := Price.of_tropical hv
  refine ⟨q,fun x => ?_⟩
  by_cases z : x = 0
  · simp [z]
  simpa [Menu.base_single] using h (Menu.single x z)
lemma glue [Nonempty S] (D : S → S → ℝ)
    (C : Finset S → Set (Price K S)) (hc : ∀ s, IsClosed (C s))
    (hm : Antitone C)
    (he : ∀ s : Finset S, [Nonempty s] → ∃ p ∈ C s, ∀ a ∈ s, ∀ b ∈ s, p.d a b = D a b) :
    ∃ p : Price K S, p.d = D ∧ ∀ s, p ∈ C s := by
  have h (s) : ∃ p ∈ C s, ∀ a ∈ s, ∀ b ∈ s, p.d a b = D a b := by
    let s' := insert (Classical.arbitrary S) s
    have : Nonempty s' := ⟨_,Finset.mem_insert_self _ _⟩
    have le : s ≤ s' := Finset.subset_insert _ _
    obtain ⟨p,hp,g⟩ := he s'
    exact ⟨_,hm le hp,fun _ ha _ hb => g _ (le ha) _ (le hb)⟩
  choose f hf hd using h
  obtain ⟨l,hl⟩ := Ultrafilter.exists_le (atTop : Filter (Finset S))
  have ev (a b) : ∀ᶠ s in (l : Filter (Finset S)), (f s).d a b = D a b :=
    ((eventually_ge_atTop ({a,b} : Finset S)).filter_mono hl).mono (fun s hs =>
      hd s a (hs (by simp)) b (hs (by simp)))
  obtain ⟨p,hp⟩ := Price.ultralimit D f l (fun a b => (ev a b).mono (fun _ e => e.le))
  exact ⟨p, funext (fun a => funext (fun b =>
    (isClosed_eq (Price.continuous_d a b) continuous_const).mem_of_tendsto hp (ev a b))),
    fun s => (hc s).mem_of_tendsto hp
      (((eventually_ge_atTop s).filter_mono hl).mono (fun t h => hm h (hf t)))⟩
lemma extended_d (p : Price K S) (q : Price F S)
    (h : ∀ x, q (Obj.base σ x) = p x) :
    q.d = p.d := by
  funext a b
  rw [Price.d,Price.d,← h,← Raw.base_obj,Raw.base_edge]
lemma extend_field (p : Price K S) :
    ∃ q : Price F S, ∀ x, q (Obj.base σ x) = p x := by
  rcases isEmpty_or_nonempty S with _|_
  · exact extend_finite σ p
  let C (s : Finset S) : Set (Price F S) :=
    {q | ∀ x : Obj K S, x.supp ⊆ s → q (Obj.base σ x) = p x}
  have closed (s) : IsClosed (C s) := by
    simp only [C,Set.ofPred_forall]
    exact isClosed_iInter (fun _ => isClosed_iInter (fun _ =>
      isClosed_eq (Price.continuous_eval _) continuous_const))
  have mono : Antitone C := fun _ _ h _ hq x hx => hq x (hx.trans h)
  obtain ⟨q,_,hq⟩ := glue p.d C closed mono (by
    intro s _
    let i : s → S := Subtype.val
    obtain ⟨v,hv⟩ := extend_finite σ (p.pull i)
    let f (a : S) : s := if h : a ∈ s then ⟨a,h⟩ else Classical.ofNonempty
    have eq : Set.EqOn (i ∘ f) id s := fun _ ha => by simp [i,f,Finset.mem_coe.mp ha]
    refine ⟨v.pull f, ?_, fun a ha b hb => ?_⟩
    · intro x hx
      rw [Price.pull_apply, Obj.map_base, hv, Price.pull_apply, Obj.map_map,
        Obj.map_congr (eq.mono hx), Obj.map_id]
    · rw [Price.d_pull, extended_d σ _ _ hv, Price.d_pull]
      exact congrArg₂ p.d (eq ha) (eq hb))
  exact ⟨q,fun x => hq x.finite_supp.toFinset x (by simp)⟩
lemma wirelaws [WireGeometry.PriceGeometry] (f : K →+* ℂ) (p : Price K S) :
    WireGeometry.WireLaws p.d := by
  obtain ⟨q,hq⟩ := extend_field f p
  rw [← extended_d f p q hq]
  exact q.complex_laws
end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Powers ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open OAI.NumberTheory.Transcendence
open Tensor
open Schanuel TensorPrice
open scoped Classical
open TensorClass Filter
open scoped Pointwise
variable {K F S : Type} [Field K] [Field F]
lemma res_scalar {X : Type} [Finite X] (L : Layout S X) (t : X → K) (c : K) :
    (Raw.of L t).obj.Res (Raw.of L (c • t)).obj := by
  apply Obj.res_obj.mpr
  change L.Res t L (c • t)
  rw [show c • t = t * (fun _ => c) by funext; simp [mul_comm]]
  exact Layout.res_mul _ (L.pure_const _)
namespace PowerComparison
lemma span {X I : Type} [Fintype X] [Fintype I] (w : I → X → K) (t : X → K)
    (h : ∀ f : X → K, (∀ i, ∑ x, f x * w i x = 0) → ∑ x, f x * t x = 0) :
    ∃ c : I → K, ∑ i, c i • w i = t := by
  apply (Submodule.mem_span_range_iff_exists_fun K).mp
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff ..).mp
  intro φ hφ
  have e (u : X → K) : φ u = ∑ x, φ (Pi.single x 1) * u x := by
    conv_lhs => rw [show u = ∑ x, u x • Pi.single x 1 by ext; simp [Pi.single_apply]]
    simp [mul_comm]
  rw [e]
  refine h _ (fun i => ?_)
  rw [← e]
  exact (Submodule.mem_dualAnnihilator φ).mp hφ _ (Submodule.subset_span (Set.mem_range_self i))
variable [Finite S] [Nonempty S] (σ : K →+* F) (nf : ¬ NumberField F)
include nf
lemma ticket {B : Set (Obj F S)}
    {c b : ℝ} {x y : Obj K S}
    (t : DualBound B c b (Obj.base σ x))
    (g : B ⊆ Obj.base σ '' {z | y.Res z}) :
    ∃ m : ℕ, (m : ℝ) ≤ 2 ^ b ∧ tensorClass x ≤ m * tensorClass y := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  obtain ⟨W,n,m,h⟩ := t _ r.lay (fun i => σ (r.val i)) rfl
  have lift (w : W) : ∃ u : r.X → K, y.Res (Raw.of r.lay u).obj ∧ ∀ i, σ (u i) = w.val i := by
    obtain ⟨z,hz,e⟩ := g (m _ w.2)
    obtain ⟨u,rfl,k⟩ := Raw.unbase σ _ _ z e.symm
    exact ⟨_,hz,k⟩
  choose u hu e using lift
  obtain ⟨d,hd⟩ := span u r.val (by
    intro f k
    apply σ.injective
    rw [map_zero,map_sum]
    simp_rw [map_mul]
    refine h (fun i => σ (f i)) (fun _ g => (nf g).elim) (fun w hw => ?_)
    simpa [map_sum,e] using congrArg σ (k ⟨w,hw⟩))
  refine ⟨W.card,n,?_⟩
  have hx : tensorClass r.obj ≤ ∑ _w : W, tensorClass y :=
    (tensorClass_le_sum r.lay r.val _).mpr ⟨_,hd.symm,fun w =>
      tensorClass_le.mpr ((hu w).trans (res_scalar _ _ _))⟩
  simpa [nsmul_eq_mul] using hx
lemma powers {x y : Obj K S} (hy : y ≠ 0)
    (h : AsymptoticOrder {Obj.base σ x} {Obj.base σ y})
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, (m : ℝ) ≤ (2 ^ ε) ^ n ∧ (tensorClass x)^n ≤ m * (tensorClass y)^n := by
  rw [← show (Obj.base σ) '' {y} = _ from Set.image_singleton] at h
  obtain ⟨D,_,g,t⟩ := (h.buy (Set.mem_singleton _)).mask
    ((Live.singleton hy).base σ) (receives_base σ) 1 one_pos ε he
  filter_upwards [t] with n tn
  rw [one_mul,zero_add,← map_pow] at tn
  rw [← tensorClass_pow,← tensorClass_pow,← Real.rpow_mul_natCast (by positivity)]
  apply ticket σ nf tn
  refine (words_base σ g _).trans (Set.image_mono ?_)
  intro z hz
  obtain ⟨w,hw,hz⟩ := goods_of_word hz
  rw [Set.singleton_pow,Set.mem_singleton_iff] at hw
  exact hw ▸ hz
lemma compare (φ : Point K S) {x y : Obj K S} (hy : y ≠ 0)
    (h : AsymptoticOrder {Obj.base σ x} {Obj.base σ y}) :
    φ x ≤ φ y := by
  have le (ε : ℝ) (he : 0 < ε) : φ x ≤ 2 ^ ε * φ y := by
    obtain ⟨n,hn,m,hm,g⟩ := ((eventually_gt_atTop 0).and (powers σ nf hy h ε he)).exists
    apply le_of_pow_le_pow_left₀ hn.ne' (mul_nonneg (by positivity) (φ.nonneg _))
    rw [mul_pow]
    have k := φ.monotone g
    rw [map_pow,map_mul,map_natCast,map_pow,Point.value_tensorClass,Point.value_tensorClass] at k
    exact k.trans (mul_le_mul_of_nonneg_right hm (pow_nonneg (φ.nonneg _) _))
  have cont : Continuous (fun ε : ℝ => (2:ℝ) ^ ε * φ y) := by fun_prop (disch := norm_num)
  simpa using ge_of_tendsto (cont.tendsto' (0:ℝ) _ rfl |>.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))) (eventually_nhdsWithin_of_forall le)
end PowerComparison
end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.FitFinite ===
section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate TensorClass
open Filter
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Fit
variable {K S : Type} [Field K] [Nonempty S]
private lemma finite_pair (x y : Obj K S) :
    ∃ s : Finset S, Nonempty s ∧
      x ∈ Set.range (Obj.map (Subtype.val : s → S)) ∧
      y ∈ Set.range (Obj.map (Subtype.val : s → S)) := by
  classical
  let e : S := Classical.ofNonempty
  let s := insert e (x.finite_supp.toFinset ∪ y.finite_supp.toFinset)
  refine ⟨s, ⟨e, Finset.mem_insert_self ..⟩, (obj_range ..).mpr ?_, (obj_range ..).mpr ?_⟩ <;>
    intro i hi <;> exact ⟨⟨i, by simp [s, hi]⟩, rfl⟩
private lemma compare_finite [Finite S] (nf : ¬ NumberField K) {x y : Obj K S}
    (hx : x ≠ 0) (hy : y ≠ 0) (h : ∀ q : TensorPrice.Price K S, q x ≤ q y) :
    ∃ n : ℕ, 0 < n ∧ ((coin K S * y) ^ n).Res (x ^ n) := by
  have tx : AsymptoticOrder {x} {y} := AsymptoticOrder.of_prices _ _ (Set.finite_singleton _) (.singleton hx)
    (Set.finite_singleton _) (.singleton hy) (by simpa using h)
  have base (z : Obj K S) : Obj.base (RingHom.id K) z = z := by
    obtain ⟨_, rfl⟩ := z.exists_rep
    rfl
  obtain ⟨n, hn, m, hm, res⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and
      (PowerComparison.powers (x := x) (RingHom.id K) nf hy
        (by simpa only [base] using tx) 1 one_pos)).exists
  have hm' : m ≤ 2 ^ n := by
    rw [Real.rpow_one] at hm
    exact_mod_cast hm
  refine ⟨n, hn, tensorClass_le.mp ?_⟩
  rw [tensorClass_pow, tensorClass_pow, tensorClass_mul, coin, diag_fin, mul_pow,
    ← Nat.cast_pow]
  refine res.trans ?_
  rw [← nsmul_eq_mul, ← nsmul_eq_mul]
  exact nsmul_le_nsmul_left (TensorClass.nonneg _) hm'
lemma compare (nf : ¬ NumberField K) {x y : Obj K S}
    (hx : x ≠ 0) (hy : y ≠ 0) (h : ∀ q : TensorPrice.Price K S, q x ≤ q y) :
    ∃ s : Finset S, ∀ m : ℕ, ∃ n : ℕ, 0 < n ∧
      (((Raw.label K (Subtype.val : s → S) (Fin 2)).obj * y ^ m) ^ n).Res ((x ^ m) ^ n) := by
  obtain ⟨s, hs, ⟨x, rfl⟩, ⟨y, rfl⟩⟩ := finite_pair x y
  refine ⟨s, fun m => ?_⟩
  simp only [ne_eq, Obj.map_eq_zero] at hx hy
  obtain ⟨n, hn, r⟩ :=
    compare_finite nf (pow_ne_zero m hx) (pow_ne_zero m hy) fun q => by
      obtain ⟨g, hg⟩ := Function.Injective.hasLeftInverse
        (Subtype.val_injective (p := (· ∈ s)))
      specialize h (q.pull g)
      rw [TensorPrice.Price.pull_apply, TensorPrice.Price.pull_apply, Obj.leftInverse_map hg x,
        Obj.leftInverse_map hg y] at h
      rw [q.pow, q.pow]
      exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
  refine ⟨n, hn, ?_⟩
  have eq : Obj.map (Subtype.val : s → S) (coin K s) = _ :=
    (Raw.map_obj ..).symm.trans (congrArg Raw.obj (Raw.map_label ..))
  simpa only [map_pow, map_mul, eq, Function.comp_id] using r.map Subtype.val
private lemma max_finite [Finite S] (p : TensorPrice.Price K S) (x y : Obj K S) :
    ∃ z, z.Res x ∧ z.Res y ∧ p z ≤ max (p x) (p y) + p.width id * bits Bool := by
  obtain ⟨_, _, L, t, hr, ht⟩ := (readingRules K S).exists_rep (cond · (tensorClass x) (tensorClass y))
  let z := (Raw.of L (∑ j, t j)).obj
  have hz : tensorClass z = tensorClass x + tensorClass y :=
    (direct L t hr).trans (by simp [ht])
  refine ⟨z, tensorClass_le.mp ?_, tensorClass_le.mp ?_, ?_⟩
  · rw [hz]; exact le_add_of_nonneg_right (TensorClass.nonneg _)
  · rw [hz]; exact le_add_of_nonneg_left (TensorClass.nonneg _)
  · obtain ⟨j, hj⟩ := p.summation L t id (by simp)
    refine hj.trans (add_le_add ?_ le_rfl)
    cases j
    · exact (p.res (tensorClass_le.mp (ht false).le)).trans (le_max_right _ _)
    · exact (p.res (tensorClass_le.mp (ht true).le)).trans (le_max_left _ _)
lemma max_probe (p : TensorPrice.Price K S) (x y : Obj K S) :
    ∃ B, ∀ n : ℕ, ∃ z, z.Res (x ^ n) ∧ z.Res (y ^ n) ∧
      p z ≤ n * max (p x) (p y) + B := by
  obtain ⟨s, hs, ⟨x, rfl⟩, ⟨y, rfl⟩⟩ := finite_pair x y
  let i : s → S := Subtype.val
  let q := p.pull i
  refine ⟨q.width id * bits Bool, fun n => ?_⟩
  obtain ⟨z, hx, hy, h⟩ := max_finite q (x ^ n) (y ^ n)
  refine ⟨Obj.map i z, ?_, ?_, ?_⟩
  · rw [← map_pow]; exact hx.map i
  · rw [← map_pow]; exact hy.map i
  · rw [q.pow, q.pow, ← mul_max_of_nonneg _ _ (Nat.cast_nonneg _)] at h
    exact h
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Fit
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.FitTheorem ===
section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Filter Topology
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Fit
variable {K S : Type} [Field K]
section
public structure Bounds (K S : Type) [Field K] where
  rel : Obj K S → ℝ → Prop
  ne {x r} : rel x r → x ≠ 0
  one : rel 1 0
  mul {x y r u} : rel x r → rel y u → rel (x * y) (r + u)
public instance : CoeFun (Bounds K S) (fun _ => Obj K S → ℝ → Prop) := ⟨Bounds.rel⟩
public def Consistent (L U : Bounds K S) : Prop :=
  ∀ ⦃x y : Obj K S⦄ ⦃r u : ℝ⦄, L x r → U y u → y.Res x → r ≤ u
public structure Page (L U : Bounds K S) (A : Obj K S) (R : ℝ) where
  space : Type
  nonempty : Nonempty space
  price : TensorPrice.Price K space
  site : space → S
  lower {x} : x ≠ 0 → L (Obj.map site x) (price x)
  upper {x} : x ≠ 0 → U (Obj.map site x) (price x)
  anchored : ∃ x, Obj.map site x = A ∧ price x = R
end
variable {L U : Bounds K S} {A T : Obj K S} {R M : ℝ}
private lemma Bounds.pow (B : Bounds K S) {x r} (hx : B x r) (n : ℕ) :
    B (x ^ n) (n * r) := by
  induction n with
  | zero => simpa using B.one
  | succ n ih => simpa [pow_succ, add_mul] using B.mul ih hx
private lemma Bounds.prod (B : Bounds K S) {ι : Type} (s : Finset ι)
    (x : ι → Obj K S) (r : ι → ℝ) (h : ∀ i, B (x i) (r i)) :
    B (∏ i ∈ s, x i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using B.one
  | insert i _ hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact B.mul (h i) ih
private def Stronger (L U : Bounds K S) : Prop :=
  ∀ ⦃x y : Obj K S⦄ ⦃r u : ℝ⦄, L x r → U y u →
    (∀ q : TensorPrice.Price K S, q x ≤ q y) → r ≤ u
private lemma stronger (nf : ¬ NumberField K) (hc : Consistent L U)
    (o : S) (edges : ∀ s, ∃ r, U (Raw.edge K s o (Fin 2)).obj r) :
    Stronger L U := by
  intro x y r u hx hy cmp
  have : Nonempty S := ⟨o⟩
  obtain ⟨s, hs⟩ := compare nf (L.ne hx) (U.ne hy) cmp
  choose c edge using edges
  let C := ∑ i : s, c i
  let z := ∏ i : s, (Raw.edge K i.val o (Fin 2)).obj
  have hz : U z C := U.prod _ _ _ fun i => edge i
  have rz := OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.wiring (K := K) (S := S) |>.tree (Subtype.val : s → S)
    Subtype.val (fun _ : s => o) (fun _ h i j => (h i).trans (h j).symm) (Fin 2)
  by_contra! he
  obtain ⟨m, hm⟩ := exists_nat_gt (C / (r - u))
  obtain ⟨n, hn, h⟩ := hs m
  have hp := hc (L.pow (L.pow hx m) n) (U.pow (U.mul hz (U.pow hy m)) n)
    (((rz.mul (.refl _)).pow n).trans h)
  rw [mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < n)] at hp
  linarith only [hp, (div_lt_iff₀ (sub_pos.mpr he)).mp hm]
private def Penalty (L U : Bounds K S) (f : TensorPrice.Price K S → ℝ) : Prop :=
  (∀ q, 0 ≤ f q) ∧ ∃ B, ∀ n : ℕ,
    ∃ x y r u, L x r ∧ U y u ∧ u - r ≤ B ∧ ∀ q : TensorPrice.Price K S, n * f q ≤ q y - q x
private lemma penalty_zero : Penalty L U 0 :=
  ⟨fun _ => le_rfl, 0, fun _ => ⟨_, _, _, _, L.one, U.one, by simp, by simp⟩⟩
private lemma Penalty.add {f g} (hf : Penalty L U f) (hg : Penalty L U g) :
    Penalty L U (f + g) := by
  obtain ⟨f0, B, hf⟩ := hf
  obtain ⟨g0, C, hg⟩ := hg
  refine ⟨fun q => add_nonneg (f0 q) (g0 q), B + C, fun n => ?_⟩
  obtain ⟨_, _, _, _, x, y, b, ef⟩ := hf n
  obtain ⟨_, _, _, _, x', y', c, eg⟩ := hg n
  refine ⟨_, _, _, _, L.mul x x', U.mul y y', ?_, fun q => ?_⟩
  · rw [add_sub_add_comm]
    exact add_le_add b c
  · rw [q.mul (U.ne y) (U.ne y'), q.mul (L.ne x) (L.ne x'),
      add_sub_add_comm, Pi.add_apply, mul_add]
    exact add_le_add (ef q) (eg q)
private lemma Penalty.nsmul {f} (hf : Penalty L U f) (n : ℕ) :
    Penalty L U (n • f) := by
  induction n with
  | zero => simpa using penalty_zero
  | succ n ih => rw [succ_nsmul]; exact ih.add hf
private lemma gap {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hR : 0 < R) (B : ℝ) :
    ∃ n m : ℕ, 0 < (n : ℝ) ∧ n * a + B < m * R ∧ m * R < n * b := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((|B| + R) / (b - a))
  have hp : 0 < (n : ℝ) := lt_trans (by positivity) hn
  let x := (n * a + |B|) / R
  refine ⟨n, ⌊x⌋₊ + 1, hp, ?_, ?_⟩
  · push_cast
    exact lt_of_le_of_lt (add_le_add le_rfl (le_abs_self _))
      ((div_lt_iff₀ hR).mp (Nat.lt_floor_add_one x))
  · push_cast
    have hx : 0 ≤ x := by unfold x; positivity
    linarith only [(le_div_iff₀ hR).mp (Nat.floor_le hx),
      (div_lt_iff₀ (sub_pos.mpr hab)).mp hn]
private lemma approx (hc : Stronger L U)
    (hA : L A R) (hR : 0 < R) (hT : U T M)
    {f} (hf : Penalty L U f) {ε} (hε : 0 < ε) :
    ∃ q : TensorPrice.Price K S, q A = R ∧ q T + f q ≤ M + ε := by
  obtain ⟨hf0, B, cert⟩ := hf
  have hM : 0 ≤ M := hc L.one hT (fun q => by simpa using q.nonneg T)
  obtain ⟨n, m, hn, hm, hm'⟩ := gap hM (lt_add_of_pos_right M hε) hR B
  obtain ⟨x, y, r, u, hx, hy, bound, hf⟩ := cert n
  have hb : u + n * M < r + m * R := by linarith only [hm, bound]
  have := mt (hc (L.mul hx (L.pow hA m)) (U.mul hy (U.pow hT n))) hb.not_ge
  push Not at this
  obtain ⟨p, hp⟩ := this
  have split (q : TensorPrice.Price K S)
      (h : q (y * T ^ n) < q (x * A ^ m)) :
      n * (q T + f q) < m * q A := by
    rw [q.mul (U.ne hy) (U.ne (U.pow hT n)),
      q.mul (L.ne hx) (L.ne (L.pow hA m)), q.pow, q.pow] at h
    linarith only [h, hf q]
  have ha : 0 < p A := pos_of_mul_pos_right
    (lt_of_le_of_lt (mul_nonneg hn.le (add_nonneg (p.nonneg T) (hf0 p))) (split p hp))
    (Nat.cast_nonneg _)
  let q := p.scale (R / p A) (div_pos hR ha).le
  have qa : q A = R := div_mul_cancel₀ R ha.ne'
  refine ⟨q, qa, ?_⟩
  have h := split q (mul_lt_mul_of_pos_left hp (div_pos hR ha))
  rw [qa] at h
  exact le_of_lt ((mul_lt_mul_iff_right₀ hn).mp (h.trans hm'))
private lemma selecting (hc : Stronger L U)
    (hA : L A R) (hR : 0 < R) (hT : U T M) :
    ∃ l : Ultrafilter (TensorPrice.Price K S),
      (∀ᶠ q in (l : Filter (TensorPrice.Price K S)), q A = R) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ q in (l : Filter (TensorPrice.Price K S)), q T ≤ M + ε) ∧
      (∀ f, Penalty L U f → Tendsto f (l : Filter (TensorPrice.Price K S)) (𝓝 0)) := by
  let I := {f // Penalty L U f} × {ε : ℝ // 0 < ε}
  have : Nonempty I := ⟨⟨0, penalty_zero⟩, ⟨1, one_pos⟩⟩
  let F (i : I) := principal {q : TensorPrice.Price K S | q A = R ∧ q T + i.1.val q ≤ M + i.2}
  have hd : Directed (· ≥ ·) F := by
    rintro ⟨⟨f, hf⟩, ε⟩ ⟨⟨g, hg⟩, δ⟩
    refine ⟨(⟨_, hf.add hg⟩, ⟨min ε.val δ.val, lt_min ε.property δ.property⟩),
      principal_mono.mpr ?_, principal_mono.mpr ?_⟩
    · exact fun ⦃q⦄ h => ⟨h.1, (add_le_add le_rfl (le_add_of_nonneg_right (hg.1 q))).trans
        (h.2.trans (add_le_add le_rfl (min_le_left _ _)))⟩
    · exact fun ⦃q⦄ h => ⟨h.1, (add_le_add le_rfl (le_add_of_nonneg_left (hf.1 q))).trans
        (h.2.trans (add_le_add le_rfl (min_le_right _ _)))⟩
  have : NeBot (iInf F) := iInf_neBot_of_directed' hd
    fun i => principal_neBot_iff.mpr (approx hc hA hR hT i.1.2 i.2.2)
  obtain ⟨l, hl⟩ := (iInf F).exists_ultrafilter_le
  have ev {f} (hf : Penalty L U f) {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ q in (l : Filter (TensorPrice.Price K S)), q A = R ∧ q T + f q ≤ M + ε :=
    le_principal_iff.mp (hl.trans (iInf_le F (⟨_, hf⟩, ⟨ε, hε⟩)))
  refine ⟨l, ((ev penalty_zero one_pos).mono fun _ h => h.1),
    (fun ε hε => (ev penalty_zero hε).mono fun _ h => by simpa using h.2), fun f hf => ?_⟩
  refine tendsto_order.2 ⟨fun _ hb => Eventually.of_forall fun q => hb.trans_le (hf.1 q),
    fun b hb => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((M + 1) / b)
  filter_upwards [ev (hf.nsmul n) one_pos] with q hq
  by_contra! h
  have : n * b ≤ M + 1 := calc
    (n : ℝ) * b ≤ (n : ℝ) * f q := by gcongr
    _ = (n • f) q := by simp
    _ ≤ _ := (le_add_of_nonneg_left (q.nonneg T)).trans hq.2
  exact this.not_gt ((div_lt_iff₀ hb).mp hn)
private lemma Page.penalty (p : Page L U A R)
    {x y : Obj K p.space} (hy : y ≠ 0) (h : p.price x ≤ p.price y) :
    Penalty L U (fun q => max ((q.pull p.site) x - (q.pull p.site) y) 0) := by
  let := p.nonempty
  obtain ⟨B, hB⟩ := max_probe p.price x y
  refine ⟨fun _ => le_max_right .., B, fun n => ?_⟩
  obtain ⟨z, hx, hy', hz⟩ := hB n
  have hn := pow_ne_zero n hy
  refine ⟨_, _, _, _, p.lower hn, p.upper (hy'.ne hn), ?_, fun q => ?_⟩
  · rwa [max_eq_right h, ← TensorPrice.Price.pow, ← sub_le_iff_le_add'] at hz
  · let q' := q.pull p.site
    change (n : ℝ) * max (q' x - q' y) 0 ≤ q' z - q' (y ^ n)
    rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg _), mul_zero, mul_sub, ← q'.pow, ← q'.pow]
    exact max_le (sub_le_sub_right (q'.res hx) _) (sub_nonneg.mpr (q'.res hy'))
private lemma Page.tendsto_eval (p : Page L U A R) (hR : 0 < R)
    {l : Filter (TensorPrice.Price K S)} (ha : ∀ᶠ q in l, q A = R)
    (hp : ∀ f, Penalty L U f → Tendsto f l (𝓝 0))
    (x : Obj K p.space) :
    Tendsto (fun q => (q.pull p.site) x) l (𝓝 (p.price x)) := by
  obtain ⟨a, ea, va⟩ := p.anchored
  have na : a ≠ 0 := by
    intro h
    exact hR.ne (by simpa [h] using va)
  have cmp (x y : Obj K p.space) (hy : y ≠ 0) (h : p.price x ≤ p.price y)
      (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ q in l, (q.pull p.site) x - (q.pull p.site) y < ε :=
    ((hp _ (p.penalty hy h)).eventually (gt_mem_nhds hε)).mono
      fun _ h => (le_max_left ..).trans_lt h
  have anchor (q : TensorPrice.Price K S) : (q.pull p.site) a = q A := by
    rw [TensorPrice.Price.pull_apply, ea]
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · rcases lt_or_ge b 0 with hb0 | hb0
    · exact Eventually.of_forall fun q => hb0.trans_le ((q.pull _).nonneg _)
    have nx : x ≠ 0 := by
      intro h
      exact (hb0.trans_lt hb).ne (by simp [h])
    obtain ⟨n, m, hn, hm, hm'⟩ := gap hb0 hb hR 0
    rw [add_zero] at hm
    have ev := cmp (a ^ m) (x ^ n) (pow_ne_zero n nx)
      (by simpa [TensorPrice.Price.pow, va] using hm'.le) _ (sub_pos.mpr hm)
    filter_upwards [ha, ev] with q hq he
    rw [TensorPrice.Price.pow, TensorPrice.Price.pow, anchor, hq] at he
    exact lt_of_mul_lt_mul_left (by linarith only [he]) hn.le
  · obtain ⟨n, m, hn, hm, hm'⟩ := gap (p.price.nonneg x) hb hR 0
    rw [add_zero] at hm
    have ev := cmp (x ^ n) (a ^ m) (pow_ne_zero m na)
      (by simpa [TensorPrice.Price.pow, va] using hm.le) _ (sub_pos.mpr hm')
    filter_upwards [ha, ev] with q hq he
    rw [TensorPrice.Price.pow, TensorPrice.Price.pow, anchor, hq] at he
    exact lt_of_mul_lt_mul_left (by linarith only [he]) hn.le
private lemma penalty_tight {x y : Obj K S} {r : ℝ} (hx : L x r) (hy : U y r)
    (h : y.Res x) :
    Penalty L U (fun q => q y - q x) := by
  refine ⟨fun q => sub_nonneg.mpr (q.res h), 0, fun n =>
    ⟨_, _, _, _, L.pow hx n, U.pow hy n, (sub_self _).le, fun q => ?_⟩⟩
  exact le_of_eq (by rw [q.pow, q.pow, mul_sub])
theorem fit_prices (nf : ¬ NumberField K) (L U : Bounds K S)
    (hc : Consistent L U)
    (hA : L A R) (hR : 0 < R)
    (hT : U T M)
    (o : S)
    (star : ∀ s : S, (Raw.edge K s o (Fin 2)).obj = T ∨
        ∃ page : Page L U A R,
          s ∈ Set.range page.site ∧ o ∈ Set.range page.site) :
    ∃ q : TensorPrice.Price K S, q A = R ∧ q T ≤ M ∧
      (∀ page : Page L U A R, q.pull page.site = page.price) ∧
      (∀ {x y r}, L x r → U y r → y.Res x → q y = q x) := by
  have edges (s : S) : ∃ r, U (Raw.edge K s o (Fin 2)).obj r := by
    rcases star s with h | ⟨p, ⟨s, rfl⟩, ⟨b, hb⟩⟩
    · rw [h]
      exact ⟨_, hT⟩
    · have := p.upper (Raw.edge_ne K s b (Fin 2))
      rw [← Raw.map_obj, Raw.map_edge, hb] at this
      exact ⟨_, this⟩
  obtain ⟨l, ha, ht, hp⟩ := selecting (stronger nf hc o edges) hA hR hT
  have radial (s : S) : ∃ r, ∀ᶠ q in (l : Filter (TensorPrice.Price K S)), q.d s o ≤ r := by
    rcases star s with h | ⟨p, ⟨s, rfl⟩, ⟨b, hb⟩⟩
    · simp only [TensorPrice.Price.d, h]
      exact ⟨_, ht 1 one_pos⟩
    · obtain ⟨r, hr⟩ := exists_gt (p.price.d s b)
      have conv := p.tendsto_eval hR ha hp (Raw.edge K s b (Fin 2)).obj
      refine ⟨r, (conv.eventually (ge_mem_nhds hr)).mono fun q hq => ?_⟩
      rwa [← hb, ← TensorPrice.Price.d_pull]
  choose d hd using radial
  obtain ⟨q, hq⟩ := TensorPrice.Price.ultralimit (fun x y => d x + d y) id l fun x y => by
    filter_upwards [hd x, hd y] with v hx hy
    have tri : v.d x y ≤ v.d x o + v.d o y :=
      (v.res (OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.wiring.join x o y (Fin 2))).trans (v.mul_le _ _)
    exact tri.trans (add_le_add hx ((v.d_symm o y).le.trans hy))
  have at_obj (x : Obj K S) : Tendsto (fun p : TensorPrice.Price K S => p x) (l : Filter (TensorPrice.Price K S))
      (𝓝 (q x)) :=
    ((TensorPrice.Price.continuous_eval x).tendsto q).comp hq
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · exact tendsto_nhds_unique (at_obj A) (tendsto_const_nhds.congr' (ha.mono fun _ h => h.symm))
  · exact le_of_forall_pos_le_add fun ε hε => le_of_tendsto (at_obj T) (ht ε hε)
  · exact fun p => TensorPrice.Price.ext fun x => tendsto_nhds_unique (at_obj _) (p.tendsto_eval hR ha hp x)
  · intro x y r hx hy h
    exact sub_eq_zero.mp (tendsto_nhds_unique ((at_obj y).sub (at_obj x))
      (hp _ (penalty_tight hx hy h)))
namespace Bounds
section
public def join (B C : Bounds K S) : Bounds K S where
  rel z s := ∃ x y r u, B x r ∧ C y u ∧ x * y = z ∧ r + u = s
  ne := by
    rintro _ _ ⟨_, _, _, _, hx, hy, rfl, rfl⟩
    exact mul_ne_zero (B.ne hx) (C.ne hy)
  one := ⟨_, _, _, _, B.one, C.one, one_mul _, add_zero _⟩
  mul := by
    rintro _ _ _ _ ⟨_, _, _, _, x, y, rfl, rfl⟩ ⟨_, _, _, _, x', y', rfl, rfl⟩
    exact ⟨_, _, _, _, B.mul x x', C.mul y y', mul_mul_mul_comm .., add_add_add_comm ..⟩
lemma left {B C : Bounds K S} {x r} (hx : B x r) : B.join C x r :=
  ⟨_, _, _, _, hx, C.one, mul_one _, add_zero _⟩
lemma right {B C : Bounds K S} {x r} (hx : C x r) : B.join C x r :=
  ⟨_, _, _, _, B.one, hx, one_mul _, zero_add _⟩
public def single {x : Obj K S} (hx : x ≠ 0) (r : ℝ) : Bounds K S where
  rel y u := ∃ n : ℕ, x ^ n = y ∧ n * r = u
  ne := by rintro _ _ ⟨n, rfl, rfl⟩; exact pow_ne_zero n hx
  one := ⟨0, pow_zero _, by simp⟩
  mul := by
    rintro _ _ _ _ ⟨a, rfl, rfl⟩ ⟨b, rfl, rfl⟩
    exact ⟨a + b, pow_add .., by rw [Nat.cast_add, add_mul]⟩
lemma has_single {x : Obj K S} {hx : x ≠ 0} {r : ℝ} : single hx r x r :=
  ⟨1, pow_one _, by simp⟩
public def priced {X : Type} (p : TensorPrice.Price K X) (f : X → S) : Bounds K S where
  rel y r := ∃ x, x ≠ 0 ∧ Obj.map f x = y ∧ p x = r
  ne := by rintro _ _ ⟨x, hx, rfl, rfl⟩; simpa using hx
  one := ⟨1, one_ne_zero, map_one _, p.one⟩
  mul := by
    rintro _ _ _ _ ⟨x, hx, rfl, rfl⟩ ⟨y, hy, rfl, rfl⟩
    exact ⟨x * y, mul_ne_zero hx hy, map_mul .., p.mul hx hy⟩
lemma has_priced {X : Type} {p : TensorPrice.Price K X} {f : X → S} {x} (hx : x ≠ 0) :
    priced p f (Obj.map f x) (p x) :=
  ⟨x, hx, rfl, rfl⟩
end
end Bounds
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Fit
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.FitAddProof ===
section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
open Fit Bounds
theorem add_point : AddPoint := by
  intro K _ nf S _ p pd M h
  let plus := Option.map (Subtype.val : S → Plane)
  let D := (Raw.label K plus (Fin 2)).obj
  have Dne : D ≠ 0 := Raw.label_ne _ _ _
  let T := (Raw.edge K none (some tip) (Fin 2)).obj
  have Tne : T ≠ 0 := Raw.edge_ne _ _ _ _
  let L := priced p some
  let U := (L.join (single Dne (wid p S))).join (single Tne M)
  have hc : Consistent L U := by
    rintro _ _ _ _ ⟨x, hx, rfl, rfl⟩ ⟨_, _, _, _,
      ⟨_, _, _, _, ⟨y, hy, rfl, rfl⟩, ⟨a, rfl, rfl⟩, rfl, rfl⟩,
      ⟨b, rfl, rfl⟩, rfl, rfl⟩
    exact h x y hx hy a b
  let A := (Raw.edge K 0 tip (Fin 2)).obj
  have a : L (Obj.map some A) (p A) := has_priced (Raw.edge_ne _ _ _ _)
  have pos : 0 < p A := by
    change 0 < p.d _ _
    rw [pd]
    simp
  let page : Page L U (Obj.map some A) (p A) :=
    { space := Plane
      nonempty := inferInstance
      price := p
      site := some
      lower := has_priced
      upper := fun hx => left (left (has_priced hx))
      anchored := ⟨A, rfl, rfl⟩ }
  have tu : U T M := right has_single
  obtain ⟨q, _, ht, pull, tight⟩ := fit_prices nf L U hc a pos tu (some tip) (by
    rintro (_ | x)
    · exact Or.inl rfl
    · exact Or.inr ⟨page, ⟨x, rfl⟩, tip, rfl⟩)
  have eq : q.pull some = p := pull page
  refine ⟨q, eq, ?_, ht⟩
  let old := (Raw.label K (Subtype.val : S → Plane) (Fin 2)).obj
  have lo : L (Obj.map some old) (wid p S) := has_priced (Raw.label_ne _ _ _)
  have up : U D (wid p S) := left (right has_single)
  have res : D.Res (Obj.map some old) := by
    unfold old
    rw [← Raw.map_obj, Raw.map_label]
    exact Raw.label_drop _ (by rintro _ ⟨x, rfl⟩; exact ⟨some x, rfl⟩)
  calc
    _ ≤ q.width plus := q.width_mono (by
      rintro _ ⟨⟨x, hx⟩, rfl⟩
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact ⟨none, rfl⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx2
        exact ⟨some ⟨y, hy⟩, rfl⟩)
    _ = (q.pull some) old := tight lo up res
    _ = _ := by rw [eq]; rfl
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.FitUnfoldProof ===
section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
open Fit Bounds
theorem unfold_pages : UnfoldPages := by
  intro K _ nf S hc p pd t ht u hu
  let W := (Raw.edge K (page1 S tip) (page2 S tip) (Fin 2)).obj
  have Wne : W ≠ 0 := Raw.edge_ne _ _ _ _
  let L := ((single Wne 2).join (priced p (page1 S))).join (priced p (page2 S))
  let U : Bounds K (Pages S) :=
    { rel := fun x r => x ≠ 0 ∧ t x ≤ r
      ne := fun h => h.1
      one := ⟨one_ne_zero, ht.one.le⟩
      mul := fun hx hy => ⟨mul_ne_zero hx.1 hy.1, (ht.mul_le ..).trans (add_le_add hx.2 hy.2)⟩ }
  have tightL {z r} : L z r → t z = r := by
    rintro ⟨_, _, _, _,
      ⟨_, _, _, _, ⟨a, rfl, rfl⟩, ⟨x, hx, rfl, rfl⟩, rfl, rfl⟩,
      ⟨y, hy, rfl, rfl⟩, rfl, rfl⟩
    have na := pow_ne_zero a Wne
    rw [ht.mul_page2 (mul_ne_zero na (by simpa using hx)) hy, ht.mul_page1 na hx]
    unfold W
    rw [Raw.edge_pow, ht.wire]
    simp [bits_fun, bits_two, mul_comm (2 : ℝ)]
  have up {z r} (hz : L z r) : U z r := ⟨L.ne hz, (tightL hz).le⟩
  have consistent : Consistent L U :=
    fun _ _ _ _ hx hy h => ((tightL hx).symm.le.trans (ht.res h)).trans hy.2
  have page₁ {x} (hx : x ≠ 0) : L (Obj.map (page1 S) x) (p x) := left (right (has_priced hx))
  have page₂ {x} (hx : x ≠ 0) : L (Obj.map (page2 S) x) (p x) := right (has_priced hx)
  obtain ⟨a, ha, b, hb, hab⟩ := hc.nontrivial
  let C := (Raw.edge K a b (Fin 2)).obj
  let A := Obj.map (page1 S) C
  have anchor : L A (p C) := page₁ (Raw.edge_ne _ _ _ _)
  have pos : 0 < p C := by
    change 0 < p.d _ _
    rw [pd]
    exact dist_pos.mpr hab
  let P : Page L U A (p C) :=
    ⟨Plane, inferInstance, p, page1 S, page₁, (fun hx => up (page₁ hx)), C, rfl, rfl⟩
  have eq : Obj.map (page2 S) C = A := by
    unfold A C
    rw [← Raw.map_obj, Raw.map_edge, ← Raw.map_obj, Raw.map_edge, page_eq ha, page_eq hb]
  let P' : Page L U A (p C) :=
    ⟨Plane, inferInstance, p, page2 S, page₂, (fun hx => up (page₂ hx)), C, eq, rfl⟩
  have target : U u (t u) := ⟨hu, le_rfl⟩
  have shared := page_eq hc.origin
  obtain ⟨q, _, qu, pages, tight⟩ := fit_prices nf L U consistent anchor pos target
    (page1 S 0) (by
      rintro (x | ⟨x, hx⟩)
      · exact Or.inr ⟨P, ⟨x, rfl⟩, 0, rfl⟩
      · exact Or.inr ⟨P', ⟨x, page2_of_notMem hx⟩, 0, shared.symm⟩)
  have q₁ : q.pull (page1 S) = p := pages P
  have q₂ : q.pull (page2 S) = p := pages P'
  refine ⟨q, q₁, q₂, ?_, qu⟩
  let E := (Raw.edge K tip 0 (Fin 2)).obj
  let F := (Raw.edge K 0 tip (Fin 2)).obj
  have sum : p E + p F = 2 := by
    change p.d _ _ + p.d _ _ = _
    rw [pd]
    norm_num
  have e : L (Obj.map (page1 S) E) (p E) := page₁ (Raw.edge_ne _ _ _ _)
  have f : L (Obj.map (page2 S) F) (p F) := page₂ (Raw.edge_ne _ _ _ _)
  have route := up (L.mul e f)
  rw [sum] at route
  have lo : L W 2 := left (left has_single)
  have res : ((Obj.map (page1 S) E) * Obj.map (page2 S) F).Res W := by
    unfold E F
    rw [← Raw.map_obj, Raw.map_edge, ← Raw.map_obj, Raw.map_edge, shared]
    exact OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.wiring.join ..
  change q W = 2
  rw [← tight lo route res, q.mul (L.ne e) (L.ne f), ← TensorPrice.Price.pull_apply, ← TensorPrice.Price.pull_apply,
    q₁, q₂, sum]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.PriceImage ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open OAI.NumberTheory.Transcendence
open Tensor
open Schanuel TensorPrice
open scoped Classical
variable {K F E S : Type} [Field K] [Field F] [Field E]
lemma base_id (x : Obj K S) : Obj.base (RingHom.id K) x = x := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  rfl
lemma base_base (σ : K →+* F) (τ : F →+* E) (x : Obj K S) :
    Obj.base τ (Obj.base σ x) = Obj.base (τ.comp σ) x := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  rfl
lemma base_ne (σ : K →+* F) {x : Obj K S} (hx : x ≠ 0) : Obj.base σ x ≠ 0 :=
  mt (Obj.base_eq_zero σ x).mp hx
public def Point.base (σ : K →+* F) (φ : Point F S) : Point K S :=
  ⟨fun x => φ (Obj.base σ x), {
    zero := by rw [map_zero,φ.2.zero]
    one := by rw [map_one,φ.2.one]
    nonneg := fun _ => φ.nonneg _
    res := fun h => φ.res (h.base σ)
    mul := fun _ _ => by rw [map_mul,Point.mul]
    direct := fun L t h => by
      change φ (Raw.of L (fun i => σ ((∑ j, t j) i))).obj = _
      rw [show (fun i => σ ((∑ j, t j) i)) = ∑ j, σ ∘ t j by ext; simp]
      exact φ.2.direct L _ (fun s j k x y hx hy => h s j k x y
        (by simpa using hx) (by simpa using hy))
  }⟩
lemma not_nf_real_card (f : ℝ → F) (hf : Function.Injective f) : ¬ NumberField F := by
  intro h
  have : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  exact not_countable hf.countable
lemma exists_big (K : Type) [Field K] :
    ∃ (F : Type) (_ : Field F) (_ : K →+* F), ¬ NumberField F ∧ Infinite F := by
  let F := FractionRing (MvPolynomial ℝ K)
  let f : ℝ → F := algebraMap (MvPolynomial ℝ K) F ∘ MvPolynomial.X
  have hf : Function.Injective f :=
    (IsFractionRing.injective _ _).comp MvPolynomial.X_injective
  exact ⟨F,_,algebraMap K F,not_nf_real_card f hf,Infinite.of_injective _ hf⟩
namespace Full
variable [Finite S]
lemma exchange {x y : Obj K S} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ p : TensorPrice.Price K S, p.width id = 1 → p.ρ x ≤ p.ρ y) :
    AsymptoticOrder {x} {y} := by
  apply AsymptoticOrder.of_prices _ _ (Set.finite_singleton x) (.singleton hx) (Set.finite_singleton y)
    (.singleton hy)
  intro p z' e
  obtain rfl : z' = x := e
  refine ⟨_,Set.mem_singleton _,?_⟩
  rcases (p.width_nonneg id).eq_or_lt with z | hw
  · rw [collapsed p z.symm,collapsed p z.symm]
  · have t := h _ (norm_width p hw)
    rw [TensorPrice.Price.ρ_of _ hx,TensorPrice.Price.ρ_of _ hy,
      Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)] at t
    rw [← norm_un p hw,← norm_un p hw y]
    exact mul_le_mul_of_nonneg_left t hw.le
lemma compact_prices : IsCompact {p : TensorPrice.Price K S | p.width id = 1} := by
  refine (TensorPrice.Price.compact (fun _ _ => 1)).of_isClosed_subset
    (isClosed_eq (TensorPrice.Price.continuous_eval _) continuous_const) ?_
  exact fun p h a b => (p.d_width id a b).trans (le_of_eq h)
variable [Nonempty S]
lemma priced (σ : K →+* F) (φ : Point K S)
    (h : ∀ x y : Obj K S, x ≠ 0 → y ≠ 0 →
      AsymptoticOrder {Obj.base σ x} {Obj.base σ y} → φ x ≤ φ y) :
    ∃ p : TensorPrice.Price F S, p.width id = 1 ∧ ∀ x, p.ρ (Obj.base σ x) = φ x := by
  let s := {p : TensorPrice.Price F S | p.width id = 1}
  let : CompactSpace s := isCompact_iff_compactSpace.mp compact_prices
  let f (p : s) : Point K S := Point.base σ ⟨_, isPoint p.val p.prop⟩
  have cf : Continuous f := by
    apply Point.continuous_of
    intro x
    change Continuous (fun p : s => p.val.ρ (Obj.base σ x))
    by_cases z : Obj.base σ x = 0
    · simp [z]
      exact continuous_const
    simp_rw [TensorPrice.Price.ρ_of _ z]
    exact continuous_const.rpow ((TensorPrice.Price.continuous_eval _).comp continuous_subtype_val)
      fun _ => .inl (by norm_num)
  have hit : φ ∈ Set.range f := by
    refine LogApprox.detect φ _ (isCompact_range cf).isClosed ?_
    intro x y hx hy g
    exact h x y hx hy (exchange (base_ne σ hx) (base_ne σ hy)
      (fun p hp => g _ (Set.mem_range_self (⟨p,hp⟩ : s))))
  obtain ⟨p,rfl⟩ := hit
  exact ⟨_,p.prop,fun _ => rfl⟩
lemma priced_nf (σ : K →+* F) (nf : ¬ NumberField F) (φ : Point K S) :
    ∃ p : TensorPrice.Price F S, p.width id = 1 ∧ ∀ x, p.ρ (Obj.base σ x) = φ x :=
  priced σ φ (fun _ _ _ hy => PowerComparison.compare σ nf φ hy)
lemma extension (σ : K →+* F) (f : Obj K S → ℝ) :
    IsPoint f ↔ ∃ φ : Point F S, ∀ x, φ (Obj.base σ x) = f x := by
  constructor
  · intro h
    obtain ⟨E,_,τ,nf,_⟩ := exists_big F
    obtain ⟨p,hp,hp'⟩ := priced_nf (τ.comp σ) nf (⟨f,h⟩ : Point K S)
    refine ⟨Point.base τ ⟨_, isPoint p hp⟩, fun x => ?_⟩
    change p.ρ (Obj.base τ _) = _
    rw [base_base]
    exact hp' x
  · rintro ⟨φ,hφ⟩
    rw [← funext hφ]
    exact (Point.base σ φ).prop
end Full
end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.BaseChange ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open OAI.NumberTheory.Transcendence
open Tensor
open Schanuel TensorPrice
open scoped Classical
variable {K F S T : Type} [Field K] [Field F]
public def PriceLift (σ : K →+* F) (p : Obj K S → ℝ) (q : TensorPrice.Price F S) : Prop :=
  ∀ x, q (Obj.base σ x) = p x
lemma PriceLift.d {σ : K →+* F} {p : Obj K S → ℝ} {q : TensorPrice.Price F S} (h : PriceLift σ p q)
    (a b : S) :
    q.d a b = p (Raw.edge K a b (Fin 2)).obj := by
  rw [← h,← Raw.base_obj,Raw.base_edge]; rfl
lemma PriceLift.width {σ : K →+* F} {p : Obj K S → ℝ} {q : TensorPrice.Price F S} (h : PriceLift σ p q)
    {I : Type} [Finite I] (f : I → S) :
    q.width f = p (Raw.label K f (Fin 2)).obj := by
  rw [← h,← Raw.base_obj,Raw.base_label]; rfl
lemma lift_global (σ : K →+* F) (p : Obj K S → ℝ)
    (h : ∀ s : Finset S, ∃ q,
      PriceLift σ (fun x => p (Obj.map (Subtype.val : s → S) x)) q) :
    ∃ q, PriceLift σ p q := by
  let C (s : Finset S) : Set (TensorPrice.Price F S) :=
    {q | ∀ x, x.supp ⊆ (s : Set S) → q (Obj.base σ x) = p x}
  have closed (s) : IsClosed (C s) := by
    simp only [C,Set.ofPred_forall]
    exact isClosed_iInter (fun _ => isClosed_iInter (fun _ =>
      isClosed_eq (TensorPrice.Price.continuous_eval _) continuous_const))
  have mono : Antitone C := fun _ _ g _ hq x hx => hq x (hx.trans g)
  let D (a b : S) := p (Raw.edge K a b (Fin 2)).obj
  have step (s : Finset S) (f : S → s)
      (e : Set.EqOn (Subtype.val ∘ f) id s) :
      ∃ q ∈ C s, ∀ a ∈ s, ∀ b ∈ s, q.d a b = D a b := by
    obtain ⟨v,hv⟩ := h s
    refine ⟨v.pull f, ?_, fun a ha b hb => ?_⟩
    · intro x hx
      rw [TensorPrice.Price.pull_apply, Obj.map_base, hv]
      dsimp only
      rw [Obj.map_map,
        Obj.map_congr (e.mono hx), Obj.map_id]
    · rw [TensorPrice.Price.d_pull, hv.d,← Raw.map_obj,Raw.map_edge]
      exact congrArg₂ D (e ha) (e hb)
  cases isEmpty_or_nonempty S
  · obtain ⟨q,hq,_⟩ := step ∅ isEmptyElim (fun x => isEmptyElim x)
    exact ⟨q,fun x => hq x (fun {a} => isEmptyElim a)⟩
  obtain ⟨q,_,hq⟩ := glue D C closed mono (by
    intro s _
    exact step s (fun a => if ha : a ∈ s then ⟨a,ha⟩ else Classical.ofNonempty)
      (fun _ ha => by simp [Finset.mem_coe.mp ha]))
  exact ⟨q,fun x => hq x.finite_supp.toFinset x (by simp)⟩
lemma lift_zero (σ : K →+* F) (p : Obj K S → ℝ) (h : ∀ x, p x = 0) :
    ∃ q, PriceLift σ p q := ⟨0, fun x => (h x).symm⟩
lemma lift_scaled (σ : K →+* F)
    (φ : Point K S) (a : ℝ) (ha : 0 ≤ a) {p : Obj K S → ℝ}
    (hp : ∀ x, p x = a * Real.logb 2 (φ x))
    (q : TensorPrice.Price F S) (hq : ∀ x, q.ρ (Obj.base σ x) = φ x) :
    ∃ r, PriceLift σ p r := by
  refine ⟨q.scale a ha,fun x => ?_⟩
  rw [TensorPrice.Price.scale_apply,hp,← hq,Full.log]
lemma price_id {p : Obj K S → ℝ} (h : ∃ q, PriceLift (RingHom.id K) p q) : IsPrice p := by
  obtain ⟨q,hq⟩ := h
  rw [show p = (q : Obj K S → ℝ) by funext; rw [← hq,base_id]]
  exact q.spec
lemma scaled_lone [Subsingleton S] (p : Obj K S → ℝ) :
    Scaled p ↔ ∀ x, p x = 0 := by
  refine ⟨?_,Or.inl⟩
  rintro (g|⟨φ,a,_,g⟩) x
  · exact g x
  rw [g]
  by_cases z : x = 0
  · simp [z,φ.2.zero]
  rw [show φ x = φ 1 from le_antisymm (φ.res (res_lone one_ne_zero x)) (φ.res (res_lone z 1)),
    φ.2.one,Real.logb_one,mul_zero]
lemma Scaled.base (σ : K →+* F) {p : Obj F S → ℝ} (h : Scaled p) :
    Scaled (fun x => p (Obj.base σ x)) := by
  rcases h with g | ⟨φ,a,ha,g⟩
  · exact Or.inl (fun _ => g _)
  exact Or.inr ⟨φ.base σ,a,ha,fun _ => g _⟩
lemma Scaled.lift [Finite S] (σ : K →+* F) (nf : ¬ NumberField F)
    {p : Obj K S → ℝ} (h : Scaled p) :
    ∃ q, PriceLift σ p q := by
  cases isEmpty_or_nonempty S
  · exact lift_zero σ p ((scaled_lone p).mp h)
  rcases h with g | ⟨φ,a,ha,g⟩
  · exact lift_zero σ p g
  obtain ⟨q,_,hq⟩ := Full.priced_nf σ nf φ
  exact lift_scaled σ φ a ha.le g q hq
lemma IsRates.lift (σ : K →+* F) (nf : ¬ NumberField F)
    {p : Obj K S → ℝ} (h : IsRates p) :
    ∃ q, PriceLift σ p q :=
  lift_global σ p (fun s => (h s).lift σ nf)
lemma Rates.big (p : Rates K S) :
    ∃ (E : Type) (_ : Field E) (σ : K →+* E) (_ : ¬ NumberField E)
      (_ : Infinite E) (q : TensorPrice.Price E S),
      PriceLift σ (p : Obj K S → ℝ) q := by
  obtain ⟨E,_,σ,nf,ie⟩ := exists_big K
  exact ⟨E,_,σ,nf,ie,p.2.lift σ nf⟩
lemma IsRates.base (σ : K →+* F) {p : Obj F S → ℝ} (h : IsRates p) :
    IsRates (fun x => p (Obj.base σ x)) := by
  intro s
  simp_rw [← Obj.map_base]
  exact (h s).base σ
lemma PriceLift.rates {σ : K →+* F} {p : Obj K S → ℝ} {q : TensorPrice.Price F S}
    (h : PriceLift σ p q) : IsRates p := by
  rw [← funext h]
  exact (Full.rates q).base σ
lemma PriceLift.pull {σ : K →+* F} {p : Obj K S → ℝ} {q : TensorPrice.Price F S}
    (h : PriceLift σ p q) (f : T → S) :
    PriceLift σ (fun x => p (Obj.map f x)) (q.pull f) := by
  intro x; rw [TensorPrice.Price.pull_apply,Obj.map_base,h]
lemma Rates.is_pull (p : Rates K S) (f : T → S) :
    IsRates (fun x => p (Obj.map f x)) := by
  obtain ⟨_,_,_,_,_,_,g⟩ := p.big
  exact (g.pull f).rates
lemma finite_rates [Finite S] (p : Obj K S → ℝ) :
    Scaled p ↔ IsRates p := by
  obtain ⟨E,_,σ,nf,_⟩ := exists_big K
  constructor
  · intro h
    obtain ⟨_,hq⟩ := h.lift σ nf
    exact hq.rates
  · intro h
    obtain ⟨q,hq⟩ := h.lift σ nf
    rw [← funext hq]
    exact (Full.scaled q).base σ
theorem priceCorrespondence : PriceCorrespondence where
  rates := Full.rates
  price h p := price_id (p.2.lift _ h)
  lift σ h p := p.2.lift σ h
  base σ p := p.2.base σ
  pull := Rates.is_pull
  direct p L t g := Full.direct p L t g
public instance : T2Space (Rates K S) := inferInstanceAs (T2Space {p : Obj K S → ℝ // IsRates p})
variable [Finite S]
lemma Point.atWidth_rates (φ : Point K S) {w : ℝ} (hw : 0 ≤ w) :
    IsRates (φ.atWidth w) := by
  apply (finite_rates _).mp
  rcases hw.eq_or_lt with rfl|hw
  · exact Or.inl (fun _ => zero_mul _)
  exact Or.inr ⟨φ,w,hw,fun _ => rfl⟩
lemma Rates.collapsed (p : Rates K S) (h : p.width id ≤ 0) (x) : p x = 0 := by
  obtain ⟨_,_,_,_,_,q,g⟩ := p.big
  have le : q.width id ≤ 0 := (g.width id).le.trans h
  rw [← g]
  exact Full.collapsed q (le_antisymm le (q.width_nonneg id)) _
variable [Nonempty S]
lemma Point.bit_width (φ : Point K S) (w : ℝ) : φ.atWidth w (coin K S) = w := by
  rw [atWidth,φ.bit]; norm_num
open Topology in
lemma width_homeo {w : ℝ} (hw : 0 < w) :
    ∃ e : Point K S ≃ₜ {p : Rates K S // p.width id = w},
      ∀ φ x, (e φ).val x = φ.atWidth w x := by
  let f (φ : Point K S) : {p : Rates K S // p.width id = w} :=
    ⟨⟨_,φ.atWidth_rates hw.le⟩,φ.bit_width w⟩
  have cf : Continuous f := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_pi
    intro x
    by_cases z : x = 0
    · simp [z,Point.atWidth,show ∀ φ : Point K S, φ 0 = 0 from fun φ => φ.2.zero]
      exact continuous_const
    exact continuous_const.mul (((Point.continuous_eval x).log
      (fun φ => (φ.pos z).ne')).div_const _)
  have hf : Function.Bijective f := by
    constructor
    · intro φ ψ e
      apply Subtype.ext
      funext x
      by_cases z : x = 0
      · rw [z,φ.2.zero,ψ.2.zero]
      have h : φ.atWidth w x = ψ.atWidth w x :=
        congrArg (fun p => p.val x) e
      have logeq := (div_left_inj' (Real.log_pos (by norm_num : (1:ℝ)<2)).ne').mp
        (mul_left_cancel₀ hw.ne' h)
      exact Real.log_injOn_pos (φ.pos z) (ψ.pos z) logeq
    · rintro ⟨p,hp⟩
      change p (coin K S) = w at hp
      rcases (finite_rates _).mpr p.prop with h|⟨φ,a,_,g⟩
      · exact (hw.ne' (hp.symm.trans (h _))).elim
      · have ea : w = a := hp.symm.trans ((g _).trans (φ.bit_width a))
        refine ⟨φ,Subtype.ext (Subtype.ext (funext fun x => ?_))⟩
        change φ.atWidth w x = p x
        rw [ea]; exact (g x).symm
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf) cf,fun _ _ => rfl⟩
theorem widthScale : WidthScale where
  of_point φ _ hw := ⟨φ.atWidth_rates hw,φ.bit_width _⟩
  collapsed := Rates.collapsed
  homeo _ _ _ _ _ _ hw := width_homeo hw
  rho {K S} _ _ _ p := by
    refine ⟨fun h => ?_, Full.isPoint p⟩
    change p (coin K S) = 1
    have b : p.ρ (coin K S) = 2 := Point.bit ⟨_,h⟩
    rw [← Full.log,b]; norm_num
  ordinary h φ := by simpa only [base_id] using Full.priced_nf (RingHom.id _) h φ
  notNF K _ := not_nf_real_card _ (algebraMap ℝ K).injective
end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice.TensorPrice ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open TensorPrice (Raw Obj)
open scoped Classical
variable {S K : Type} [Field K] {W : Finset S → ℝ}
variable (p : Price W (trivAV K))
private def quoteVal : Obj K S → WithBot ℝ :=
  Quotient.lift (fun r => p.val r.lay r.val) (by
    intro r s h
    change Raw.Rel r s at h
    exact le_antisymm (p.val_le_of_res h.symm.res)
      (p.val_le_of_res h.res))
private lemma quoteVal_bot {x} : p.quoteVal x = ⊥ ↔ x = 0 := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact p.val_eq_bot.trans Raw.obj_zero.symm
private lemma quoteVal_res {x y : Obj K S} (h : x.Res y) :
    p.quoteVal y ≤ p.quoteVal x := by
  obtain ⟨_, rfl⟩ := x.exists_rep
  obtain ⟨_, rfl⟩ := y.exists_rep
  exact p.val_le_of_res (Obj.res_obj.mp h)
private lemma quoteVal_mul (x y : Obj K S) :
    p.quoteVal (x * y) = p.quoteVal x + p.quoteVal y := by
  obtain ⟨_, rfl⟩ := x.exists_rep
  obtain ⟨_, rfl⟩ := y.exists_rep
  exact p.val_tmul ..
private lemma quoteVal_one : p.quoteVal 1 = 0 :=
  p.val_one (.subsingle S Unit)
private lemma quoteVal_label {I : Type} [Finite I] [Nonempty I]
    (g : I → S) (X : Type) [Finite X] [Nonempty X] :
    p.quoteVal (Raw.label K g X).obj =
      ↑(W (Set.finite_range g).toFinset * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite I
  rw [show (Set.finite_range g).toFinset = Finset.univ.image g by ext; simp]
  exact p.val_shared g X
private lemma quoteVal_point {s : Finset S} (hs : s.Nonempty) (hW : 0 < W s) :
    IsPoint (fun x => expBot (scaleBot (W s)⁻¹
      (p.quoteVal (Obj.map (Subtype.val : s → S) x)))) where
  nonneg _ := expBot_nonneg _
  zero := by rw [map_zero, p.quoteVal_bot.mpr rfl, scaleBot_bot, expBot_bot]
  one := by rw [map_one, p.quoteVal_one, scaleBot_zero, expBot_zero]
  res h := expBot_le_expBot.mpr <|
    scaleBot_mono (inv_nonneg.mpr hW.le) <| p.quoteVal_res (h.map _)
  mul _ _ := by rw [map_mul, p.quoteVal_mul, scaleBot_add, expBot_add]
  direct L t hr := by
    let M := L.map (Subtype.val : s → S)
    change expBot (scaleBot (W s)⁻¹ (p.val M (∑ j, t j))) =
      ∑ j, expBot (scaleBot (W s)⁻¹ (p.val M (t j)))
    have hm : M.supp ⊆ s := by
      unfold M
      rw [Layout.supp_map]
      rintro _ ⟨a, _, rfl⟩
      exact a.property
    have ht : IsBlock s M t :=
      fun a ha _ _ _ _ h h₁ h₂ =>
        hr ⟨a, ha⟩ _ _ _ _ h₁ h₂ (h ⟨a, ha⟩ rfl)
    rw [p.direct hs hm ht, expBot_soft hW.ne']
private lemma quoteVal_zero {s : Finset S} (h : s.Nonempty → W s = 0)
    {x : Obj K s} (hx : x ≠ 0) :
    p.quoteVal (Obj.map (Subtype.val : s → S) x) = 0 := by
  let F := Obj.map (K := K) (Subtype.val : s → S)
  apply le_antisymm
  · by_cases hs : s.Nonempty
    · have := hs.to_subtype
      obtain ⟨r, rfl⟩ := x.exists_rep
      obtain ⟨i, _⟩ := r.exists_ne hx
      have : Nonempty r.X := ⟨i⟩
      have ef := (Raw.format id r (by simp)).map (Subtype.val : s → S)
      refine (p.quoteVal_res ef).trans ?_
      rw [← Raw.map_obj, Raw.map_label, Function.comp_id, p.quoteVal_label]
      simp [h hs]
    · have : Subsingleton (↥s) := ⟨fun a => (hs ⟨a, a.property⟩).elim⟩
      have e : (F 1).Res (F x) := (res_lone one_ne_zero x).map _
      simpa only [map_one, p.quoteVal_one] using p.quoteVal_res e
  · have e : (F x).Res (F 1) := (Obj.Res.one hx).map _
    simpa only [map_one, p.quoteVal_one] using p.quoteVal_res e
private lemma quoteVal_isRates :
    IsRates (fun x => (p.quoteVal x).unbotD 0 / Real.log 2) := by
  intro s
  by_cases h : s.Nonempty ∧ 0 < W s
  · refine Or.inr ⟨⟨_, p.quoteVal_point h.1 h.2⟩, _, h.2, fun x => ?_⟩
    suffices ∀ y : WithBot ℝ, y.unbotD 0 / Real.log 2 =
        W s * Real.logb 2 (expBot (scaleBot (W s)⁻¹ y)) from this _
    intro y
    cases y with
    | bot =>
      change (0 : ℝ) / Real.log 2 = W s * Real.logb 2 0
      simp
    | coe y =>
      change y / Real.log 2 = W s * Real.logb 2 (Real.exp ((W s)⁻¹ * y))
      rw [Real.logb, Real.log_exp, ← mul_div_assoc, mul_inv_cancel_left₀ h.2.ne']
  · have hz : s.Nonempty → W s = 0 :=
      fun hs => le_antisymm (le_of_not_gt fun hw => h ⟨hs, hw⟩) (p.width_nonneg _ hs)
    refine Or.inl fun x => ?_
    dsimp only
    by_cases hx : x = 0
    · rw [hx, map_zero, p.quoteVal_bot.mpr rfl, WithBot.unbotD_bot, zero_div]
    · rw [p.quoteVal_zero hz hx]
      exact zero_div _
public def toRates : Rates K S := ⟨_, p.quoteVal_isRates⟩
theorem toRates_apply {X : Type} [Finite X] (L : Layout S X) (t : X → K) :
    p.toRates (Raw.of L t).obj = p.real L t / Real.log 2 := Eq.refl _
theorem toRates_width {I : Type} [Finite I] [Nonempty I] (g : I → S) :
    p.toRates.width g = W (Set.finite_range g).toFinset := by
  change (p.quoteVal (Raw.label K g (Fin 2)).obj).unbotD 0 / Real.log 2 = _
  rw [p.quoteVal_label, WithBot.unbotD_coe, Nat.card_fin, Nat.cast_ofNat,
    mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']
local instance _inst_priceCorr : PriceCorrespondence := priceCorrespondence
public def toTensorPrice (hn : ¬ NumberField K) : TensorPrice.Price K S :=
  ⟨_, PriceCorrespondence.price hn p.toRates⟩
theorem toTensorPrice_apply (hn : ¬ NumberField K) {X : Type} [Finite X]
    (L : Layout S X) (t : X → K) :
    p.toTensorPrice hn (Raw.of L t).obj = p.real L t / Real.log 2 := Eq.refl _
theorem toTensorPrice_width (hn : ¬ NumberField K) {I : Type}
    [Finite I] [Nonempty I] (g : I → S) :
    (p.toTensorPrice hn).width g = W (Set.finite_range g).toFinset :=
  p.toRates_width g
theorem toTensorPrice_d (q : PlanePrice (trivAV K)) (hn : ¬ NumberField K) :
    (q.toTensorPrice hn).d = dist := by
  funext a b
  rw [TensorPrice.Price.d, Raw.edge_label]
  let f (i : Bool) := if i = true then b else a
  change (q.toTensorPrice hn).width f = _
  have e : (Set.finite_range f).toFinset = {a, b} := by
    ext
    simp [f, eq_comm]
  rw [q.toTensorPrice_width, e, Flat.Cap.width_pair]
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Bound ===
section
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open Filter Topology
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
variable [WidthLaw] [PriceHull] (hu : UnfoldPages)
section Double
variable {K : Type} [Field K] [Finite K] {T : ℝ} {K₀ K₁ S : Finset Plane}
public def sites (K₁ S : Finset Plane) : Option K₁ → Pages S :=
  Twist.double Subtype.val revealSite S
omit [WidthLaw] [PriceHull] in
lemma not_number_field : ¬ NumberField K := fun _ => not_finite K
include hu in
lemma lower (h : MirrorData T K₀ K₁ S) (p : TensorPrice.Price K Plane) (hd : p.d = dist)
    {t : Obj K (Pages S) → ℝ} (ht : Twist.Laws p t) :
    (mixed T K₀ K₁ + Flat.width K₁) * bits K ≤ t (Raw.label K (sites K₁ S) K).obj := by
  classical
  obtain ⟨r, h₁, h₂, htip, hprice⟩ := hu not_number_field h.controls p hd ht _
    (Raw.label_ne K (sites K₁ S) K)
  apply le_trans _ hprice
  have hr : Set.range (sites K₁ S) =
      (insert (page2 S revealSite) (K₁.image (page1 S)) : Finset (Pages S)) := by
    ext
    simp [Set.mem_range, sites, Twist.double, Option.exists, eq_comm]
  rw [r.label, ← WidthLaw.eq_width r _ _ hr]
  exact mul_le_mul_of_nonneg_right (mixed_le h p hd r h₁ h₂ htip) (bits_nonneg _)
end Double
omit [WidthLaw] [PriceHull] in
lemma pos_log_q {q : ℕ} [Fact q.Prime] : 0 < Real.log q :=
  Real.log_pos (by exact_mod_cast (Fact.out : q.Prime).one_lt)
variable (htwist : Twist.Statement)
include hu htwist
lemma mirror_limit {q : ℕ} [Fact q.Prime] (J : PlanePrice (trivAV (ZMod q)))
    {T : ℝ} {K₀ K₁ S : Finset Plane} (h : MirrorData T K₀ K₁ S) :
    ∃ z,
      (∫ P in {P : Plane | (0 < P 0 ∧ P 0 < P 1) ∧ P 1 ≤ T * P 0}, (P 1 - P 0) ∂angular)
        ≤ z ∧
      Tendsto (fun n =>
        (J.center (baseView q n S K₁ ⊔ View.copy revealSite permuted) -
         J.center (baseView q n S K₁)) / (n * Real.log q)) atTop (𝓝 z) := by
  have hk := h.subset h.origin
  have : Nonempty (↥K₁) := ⟨⟨0, hk⟩⟩
  have hb : revealSite ∉ S := fun hx => by
    have := h.lower _ hx
    norm_num [revealSite] at this
  let p := J.toTensorPrice not_number_field
  have hd : p.d = dist := J.toTensorPrice_d _
  obtain ⟨t, ht, lim⟩ := htwist h.controls p hd
  have bq : bits (ZMod q) = Real.log q / Real.log 2 := by
    rw [bits, Real.logb, Nat.card_zmod]
  have lq := pos_log_q (q := q)
  have l₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨t (Raw.label (ZMod q) (sites K₁ S) (ZMod q)).obj / bits (ZMod q) - Flat.width K₁,
    (truncated_le_mixed h).trans (le_sub_iff_add_le.mpr ?_), ?_⟩
  · exact (le_div_iff₀ (by rw [bq]; positivity)).mpr (lower hu h p hd ht)
  apply (((lim (Subtype.val : K₁ → Plane) _ hb (ZMod q)).div_const
    (bits (ZMod q))).sub_const (Flat.width K₁)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  let y := rawAfter q n S K₁ revealSite
  have pr : p y.obj = J.real y.lay y.val / Real.log 2 :=
    J.toTensorPrice_apply _ y.lay y.val
  change ((p y.obj - _) / _) / _ - _ = _
  rw [pr, center_after J h.shared hk, center_base J h.shared hk,
    WidthLaw.plane p hd, bq, bits, Real.logb]
  field_simp
  ring
theorem mirrorBound_of : MirrorBound := by
  intro q _ J T K₀ K₁ S h
  obtain ⟨z, hz, ht⟩ := mirror_limit hu htwist J h
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one h.one_le
  have slack :=
    lt_of_lt_of_le (sub_lt_sub_left
      (div_lt_div_of_pos_right (by norm_num : (4 : ℝ) < 5) hT) _)
      ((full_le_truncated hT).trans hz)
  filter_upwards [eventually_gt_atTop (0 : ℕ), ht.eventually (le_mem_nhds slack)] with n hn hle
  rw [← mul_assoc]
  exact (le_div_iff₀' (mul_pos (by positivity) pos_log_q)).mp hle
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice.Reveal ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence Tensor Schanuel OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open TensorPrice (Raw)
variable {S K : Type} [Field K] {W : Finset S → ℝ}
theorem val_reveal (p : Price W (trivAV K))
    {X A : Type} [Finite X] [Finite A] [Nonempty A]
    (L : Layout S X) (T : X → K) (x : X → A)
    [DecidableEq S] [DecidableEq A]
    (s t : Finset S) (hs : s.Nonempty)
    (hx : ∀ i ∈ s, ∀ a b, T a ≠ 0 → T b ≠ 0 → L.rel i a b → x a = x b) :
    p.val (L.prod (Layout.shared (fun i : t => i.val) A))
      (fun z => if ∀ i, z.2 i = x z.1 then T z.1 else 0)
      ≤ p.val L T + ↑((W (s ∪ t) - W s) * Real.log (Nat.card A)) := by
  let := Fintype.ofFinite A
  have := hs.to_subtype
  let a := Subtype.val (p := (· ∈ s))
  let b := Subtype.val (p := (· ∈ t))
  let M := L.prod (Layout.shared b A)
  let U (z : X × (↥t → A)) := if ∀ i, z.2 i = x z.1 then T z.1 else 0
  change p.val M U ≤ _
  by_cases hU : U = 0
  · rw [p.val_eq_bot.mpr hU]
    exact bot_le
  have hT : T ≠ 0 := fun h => hU (by ext; simp [U, h])
  obtain ⟨E, _, σ, _, _, q, hq⟩ := p.toRates.big
  have cost {Y : Type} [Finite Y] (N : Layout S Y) (v : Y → K) :
      q (Raw.of N (σ ∘ v)).obj = p.real N v / Real.log 2 :=
    (hq (Raw.of N v).obj).trans (p.toRates_apply N v)
  have width {I : Type} [Finite I] [Nonempty I] (g : I → S) :
      q.width g = W (Set.finite_range g).toFinset :=
    (hq.width g).trans (p.toRates_width g)
  have hw : q.width (Sum.elim a b) = W (s ∪ t) := by
    rw [width]
    congr 1
    ext
    simp [a, b]
  have hw' : q.width a = W s := by rw [width]; simp [a]
  have h : q (Raw.of M (σ ∘ U)).obj ≤ q (Raw.of L (σ ∘ T)).obj +
      (q.width (Sum.elim a b) - q.width a) * bits A := by
    refine Eq.le ?_ |>.trans (Copy.Mask.many q a b L (σ ∘ T) x
      (fun i j k hj hk => hx i i.property j k
        (fun e => hj (by simp [e])) (fun e => hk (by simp [e]))))
    refine congrArg (fun v => q (Raw.of M v).obj) ?_
    funext z
    simp only [Function.comp_apply, U]
    split_ifs <;> simp
  rw [cost, cost, hw, hw', bits, Real.logb, ← mul_div_assoc, ← add_div,
    div_le_div_iff_of_pos_right (Real.log_pos (by norm_num))] at h
  rw [p.val_eq_real _ hU, p.val_eq_real _ hT,
    ← WithBot.coe_add, WithBot.coe_le_coe]
  exact h
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.LocalCost ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence.Tensor
theorem cost_reveal {S K X A : Type} [Field K] [Finite X]
    [Finite A] [Nonempty A] [DecidableEq S] {W : Finset S → ℝ}
    (p : Price W (trivAV K))
    (V : View S X) (T : X → K) (x : X → A)
    (s t : Finset S) (hs : s.Nonempty) (hx : ∀ i ∈ s, V.Has i x) :
    p.cost (V ⊔ View.copies t x) T ≤
      p.cost V T + ↑((W (s ∪ t) - W s) * Real.log (Nat.card A)) := by
  classical
  obtain ⟨i, hi⟩ := hs
  let x' : V.Space → A := fun z => Quotient.lift x (fun _ _ h => hx i hi h) (z i)
  have x'e (a) : x' (V.encode a) = x a := rfl
  let f (z : V.Space) := (z, fun _ : t => x' z)
  let L := V.layout.prod (Layout.shared (fun j : t => j.val) A)
  have hView : V ⊔ View.copies t x = (L.view.comap f).comap V.encode := by
    apply View.ext; intro j a b
    simp only [View.rel_sup, View.rel_copies, View.rel_comap, L, f, Layout.rel_view,
      Layout.rel_prod, View.rel_layout_encode, Layout.shared, Layout.rel_pi, Layout.rel_atom,
      x'e]
    constructor
    · rintro ⟨h, g⟩
      refine ⟨h, ?_⟩
      rintro k rfl
      exact g k.property
    · rintro ⟨h, g⟩
      exact ⟨h, fun hj => g ⟨j, hj⟩ rfl⟩
  have hpush : View.push f (V.expand T) = fun z =>
      if ∀ j, z.2 j = x' z.1 then V.expand T z.1 else 0 := by
    funext ⟨a, b⟩
    let := Fintype.ofFinite V.Space
    rw [View.push_apply, Finset.sum_eq_single a]
    · simp [f, funext_iff, eq_comm]
    · intro c _ h
      exact if_neg (fun e => h (congrArg Prod.fst e))
    · simp
  rw [hView, cost_comap, cost_comap, cost_view, ← View.expand, hpush]
  refine p.val_reveal V.layout (V.expand T) x' s t ⟨i, hi⟩ ?_
  intro j hj a b ha hb hab
  obtain ⟨a, rfl, _⟩ := V.expand_apply_ne_zero ha
  obtain ⟨b, rfl, _⟩ := V.expand_apply_ne_zero hb
  rw [x'e, x'e]
  exact hx j hj ((V.rel_layout_encode ..).mp hab)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Reveal ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
namespace Price
open scoped Classical
variable {E K : Type} [Finite E] [Field K]
lemma center_copies_width {v : AbsoluteValue K ℝ} (p : PlanePrice v)
    (E : Type) [Finite E] (s : Finset Plane) :
    p.center (View.copies s (id : E → E)) = (Cell.hull s).width * Real.log (Nat.card E) := by
  rw [center_copies, Cell.width_hull]
variable (p : PlanePrice (trivAV K))
lemma cost_reveal_width {X : Type} [Finite X] [Nonempty X]
    (V : View Plane E) (T : E → K) (x : E → X)
    (U : Cell) (s : Finset Plane) (hx : V.HoldsOn U x) :
    p.cost (V ⊔ View.copies s x) T ≤
      p.cost V T + ↑(((U ⊔ Cell.hull s).width - U.width) * Real.log (Nat.card X)) := by
  have ha : V.HoldsOn (insert 0 U.vertices : Finset Plane) x := by
    refine hx.subset ?_
    rw [Finset.coe_insert]
    exact Set.insert_subset U.zero_mem U.vertices_subset
  have h := p.cost_reveal (V ⊔ View.copies (insert 0 U.vertices) x) T x
    (insert 0 U.vertices) s (Finset.insert_nonempty ..)
    (fun _ hz => (View.has_copies hz x).mono le_sup_right)
  have hu : Cell.hull (U.vertices ∪ s) = U ⊔ Cell.hull s := by
    rw [Cell.hull_eq_sup, Finset.sup_union, ← Cell.hull_eq_sup, Cell.hull_vertices,
      ← Cell.hull_eq_sup]
  rw [p.cost_sup_copies T ha, Finset.insert_union,
    ← Cell.width_hull, hu, ← Cell.width_hull, Cell.hull_vertices] at h
  exact le_trans (p.cost_mono (sup_le_sup_right le_sup_left _) T) h
variable [Nonempty E]
lemma center_reveal_width {X : Type} [Finite X]
    (V : View Plane E) (x : E → X)
    (U : Cell) (s : Finset Plane) (hx : V.center.HoldsOn U x) :
    p.center (V ⊔ View.copies s x) ≤
      p.center V + ((U ⊔ Cell.hull s).width - U.width) * Real.log (Nat.card X) := by
  have : Nonempty X := ⟨x Classical.ofNonempty⟩
  rw [← WithBot.coe_le_coe, WithBot.coe_add, coe_center, coe_center, View.center_sup_left]
  exact p.cost_reveal_width V.center 1 x U s hx
lemma center_reveal_many {ι : Type*} [Fintype ι] {X : ι → Type} [∀ i, Finite (X i)]
    (V : View Plane E) (x : ∀ i, E → X i)
    (U : ι → Cell) (s : ι → Finset Plane) (hx : ∀ i, V.center.HoldsOn (U i) (x i)) :
    p.center (V ⊔ View.join fun i => View.copies (s i) (x i)) ≤
      p.center V +
        ∑ i, ((U i ⊔ Cell.hull (s i)).width - (U i).width) * Real.log (Nat.card (X i)) := by
  rw [View.join_eq_sup]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.sup_insert, sup_comm (View.copies _ _), ← sup_assoc,
      Finset.sum_insert hi, add_comm _ (∑ _ ∈ _, _), ← add_assoc]
    exact (p.center_reveal_width _ (x i) (U i) (s i)
      ((hx i).mono (View.center_mono le_sup_left))).trans (add_le_add_left ih _)
end Price
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Read.CostBounds ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open Read Profile
namespace ColdPrice
variable {K E : Type} [Field K] (p : ColdPrice K)
variable (G : Type) [AddCommGroup G] [Finite G]
variable [Finite E] [Nonempty E]
variable {ι κ : Type} [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]
lemma baseline_formula (s : ι → Finset Plane) :
    p.baseline G s = total G s - value G (mask s) := by
  rw [← p.freshCost_eq_value, freshCost_eq, sub_sub_cancel]
variable {G}
variable (V : View Plane E) (x : E → G)
lemma enlarge {s t : ι → Finset Plane} (h : ∀ i, s i ⊆ t i) :
    p.maskCost V x t - p.maskCost V x s ≤ value G (mask t) - value G (mask s) := by
  have raw : p.center (V.read x t) - p.center (V.read x s) ≤ total G t - total G s := by
    cases nonempty_fintype ι
    let u (i : ι) (a : Shares ι x) := a.part i
    have hold (i : ι) : (V.read x s).center.HoldsOn (s i) (u i) :=
      fun _ hr => ((V.has_read_part x s i _ hr).center).holds
    have vw : V.read x t = V.read x s ⊔ View.join (fun i => View.copies (t i) (u i)) := by
      apply View.ext; intro r a b
      constructor
      · rintro ⟨ha, hb, hc⟩
        exact ⟨⟨ha, hb, fun i hr => hc i (h i hr)⟩, hc⟩
      · rintro ⟨⟨ha, hb, -⟩, hc⟩
        exact ⟨ha, hb, hc⟩
    rw [vw, sub_le_iff_le_add']
    have hu (i : ι) : Cell.hull (s i) ⊔ Cell.hull (t i) = Cell.hull (t i) :=
      sup_eq_right.mpr (span_le_span.mp (span_mono (h i)))
    simpa only [hu, sub_mul, total, finsum_eq_sum_of_fintype, value_span,
      Finset.sum_sub_distrib] using p.center_reveal_many _ u (fun i => Cell.hull (s i)) t
        (fun i => View.holdsOn_hull_iff.mpr (hold i))
  rw [Price.maskCost, Price.maskCost, baseline_formula, baseline_formula]
  linarith only [raw]
lemma compare_masks (s : ι → Finset Plane) (t : κ → Finset Plane) :
    p.maskCost V x s - p.maskCost V x t ≤ value G (mask s ⊔ mask t) - value G (mask t) := by
  let u (i : ι × κ) := s i.1 ∪ t i.2
  have hs : p.maskCost V x s ≤ p.maskCost V x u :=
    p.maskCost_group _ _ fun i => ⟨i.1, span_mono Finset.subset_union_left⟩
  have h := p.enlarge V x (s := t ∘ Prod.snd) (t := u)
    (fun _ => Finset.subset_union_right)
  rw [maskCost_comp _ _ _ _ _ Prod.snd_surjective, mask_comp _ _ Prod.snd_surjective,
    mask_union] at h
  exact (sub_le_sub_right hs _).trans h
lemma maskCost_le (s : ι → Finset Plane) (t : κ → Finset Plane)
    (h : mask s ≤ mask t) :
    p.maskCost V x s ≤ p.maskCost V x t := by
  apply sub_nonpos.mp
  simpa only [sup_eq_right.mpr h, sub_self] using p.compare_masks V x s t
lemma eval_mask (s : ι → Finset Plane) :
    p.readCost V x (mask s) = p.maskCost V x s := by
  have least : IsLeast {r | ∃ (κ : Type) (_ : Finite κ) (_ : Nonempty κ) (t : κ → Finset Plane),
      mask t = mask s ∧ p.maskCost V x t = r} (p.maskCost V x s) := by
    refine ⟨⟨_, inferInstance, inferInstance, s, rfl, rfl⟩, ?_⟩
    rintro _ ⟨_, _, _, t, h, rfl⟩
    exact p.maskCost_le _ _ _ _ h.ge
  exact least.csInf_eq
end ColdPrice
open ColdPrice
theorem finiteRead : FiniteRead where
  baseline_eq p G _ _ ι _ _ s := by
    cases nonempty_fintype ι
    rw [baseline_formula, mul_sub]
    simp [total, value, finsum_eq_sum_of_fintype, Finset.mul_sum]
  readCost_mask p := fun V x => fun s => p.eval_mask V x s
  readCost_nonneg p := fun V x f => by
    obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
    rw [eval_mask]
    exact p.maskCost_nonneg ..
  readCost_zero p := fun V x => by
    have h := p.eval_mask V x (fun _ : Unit => ∅)
    rw [p.maskCost_single, View.copies_empty, sup_bot_eq, sub_self, mask_const, span_empty] at h
    exact h
  readCost_sub_le p := fun V x f g => by
    obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
    obtain ⟨_, _, _, t, rfl⟩ := g.exists_mask
    rw [eval_mask, eval_mask, mul_sub]
    exact p.compare_masks V x s t
  convexOn_readCost p := fun V x f => by
    obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
    refine (p.convexOn_maskCost V x s).congr fun a ha => ?_
    rw [← mask_image_smul _ ha, eval_mask]
    rfl
  readCost_diag p G := fun s f => by
    obtain ⟨_, _, _, t, rfl⟩ := f.exists_mask
    rw [eval_mask, maskCost_copies, freshCost_eq_value, freshCost_eq_value,
      mask_sumElim, mask_const, inf_comm, mul_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (value_modular G (mask t) (span s)).symm
  readCost_prod_fst p := fun V W x f => by
    obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
    rw [eval_mask, eval_mask]
    exact p.maskCost_prod_fst V W x s
  readCost_prod_snd p := fun V W x f => by
    obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
    rw [eval_mask, eval_mask]
    exact p.maskCost_prod_snd V W x s
  readCost_swap p := fun V x s y t => by
    simp only [eval_mask]
    exact p.maskCost_swap V x s y t
  le_cost_read p := fun V T x => fun s => p.le_cost_read_aux V T x s
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Binary ===
section
noncomputable section
open NumberField Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
open Birth
variable {K : Type} [Field K] {Q h : ℝ} (P : Pad K Q h)
variable {E : Type} (x : E → 𝓞 K) (A B : Cell)
private def gadget : View Plane (E × P.G) :=
  View.copies A.vertices Prod.snd ⊔
    View.copies B.vertices (fun z => P.tag (x z.1 - P.rep z.2))
private lemma gadget_has (wx : ∀ e, WidthLE (x e) h)
    {b : Plane} (hb : b ∈ B.vertices) :
    (gadget P x A B).Has b (fun z => x z.1 - P.rep z.2) :=
  fun _ _ he => P.tag_inj (wx _) (wx _) (he.2 hb)
private lemma read_le_gadget (V : View Plane E) (wx : ∀ e, WidthLE (x e) h) :
    V.read (fun e => P.red (x e)) ![A.vertices, B.vertices] ≤
      ((V.comap Prod.fst ⊔ gadget P x A B).comap (fun z => (z.base, z.part 0))).center := by
  have second (z : Shares (Fin 2) (fun e => P.red (x e))) :
      z.part 1 = P.red (x z.base - P.rep (z.part 0)) := by
    rw [map_sub, P.red_rep, eq_sub_iff_add_eq, add_comm]
    simpa only [finsum_eq_sum_of_fintype, Fin.sum_univ_two] using z.sum_part
  intro a z z' he
  refine ⟨he.1.1, fun h => congrArg Shares.part (he.2 h), ?_⟩
  intro i ha
  fin_cases i
  · exact he.1.2.1 ha
  · change z.part 1 = z'.part 1
    rw [second, second]
    exact congrArg P.red (gadget_has P x A B wx ha he.1.2)
private def zeroShares {G : Type} [AddCommGroup G] (g : G) :
    Shares (Fin 2) (fun _ : Unit => (0 : G)) where
  base := ()
  part := ![g, -g]
  sum_part := by simp [finsum_eq_sum_of_fintype, Fin.sum_univ_two]
private lemma diagonal_le_read (G : Type) [AddCommGroup G] :
    View.copies (A ⊔ B).vertices (id : G → G) ≤
      ((⊥ : View Plane Unit).read (fun _ => (0 : G))
        ![A.vertices, B.vertices]).comap zeroShares := by
  classical
  intro a g g' he ha
  rcases Finset.mem_union.mp (A.vertices_sup_subset B ha) with h | h
  · exact he.2.2 0 h
  · exact neg_injective (show -g = -g' from he.2.2 1 h)
private lemma combine (q : 10000 ≤ Q)
    (u a b j : ℝ) (hub : u ≤ b)
    (cost : b - u ≤ 8 * Q ^ 210)
    (defect : a + b - u - j ≤ 9 / Q ^ 190) :
    a * log (Nat.card P.G) + (b - u) * log (Nat.card P.H) ≤
      j * log (Nat.card P.G) + 1 / Q ^ 160 := by
  have q1 : 1 ≤ Q := by linarith
  have q0 : 0 < Q := by linarith
  let g := log (Nat.card P.G)
  have g0 : 0 ≤ g := log_nonneg (by exact_mod_cast (Nat.card_pos (α := P.G)))
  rw [← sub_le_iff_le_add']
  calc
    _ = (a + b - u - j) * g + (b - u) * (log (Nat.card P.H) - g) := by dsimp [g]; ring
    _ ≤ (9 / Q ^ 190) * Q ^ 6 + (8 * Q ^ 210) * (1 / Q ^ 496) := by
      apply add_le_add (mul_le_mul defect P.log_G g0 (by positivity))
      exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr P.log_H)
        (sub_nonneg.mpr hub)).trans
          (mul_le_mul_of_nonneg_right cost (by positivity))
    _ = 9 / Q ^ 184 + 8 / Q ^ 286 := by field_simp
    _ ≤ 9 / Q ^ 161 + 8 / Q ^ 161 := by gcongr <;> decide
    _ ≤ 1 / Q ^ 160 := by
      rw [← add_div]
      field_simp
      linarith
section Price
variable {F : Type} [Field F] [Finite E] [Nonempty E]
  (p : ColdPrice F) (V : View Plane E)
private lemma lower (wx : ∀ e, WidthLE (x e) h) :
    (A ⊔ B).width * log (Nat.card P.G) ≤
      p.center (V.comap Prod.fst ⊔ gadget P x A B) - p.center V := by
  let s := ![A.vertices, B.vertices]
  let r (e : E) := P.red (x e)
  calc
    _ = p.center (View.copies (A ⊔ B).vertices (id : P.G → P.G)) := by
      rw [p.center_copies_width, Cell.hull_vertices]
    _ ≤ p.baseline P.G s :=
      (p.center_mono (diagonal_le_read A B P.G)).trans (p.center_comap_le ..)
    _ ≤ p.center (V.read r s) - p.center V :=
      sub_nonneg.mp (p.maskCost_nonneg V r s)
    _ ≤ _ := by
      gcongr
      refine (p.center_mono (read_le_gadget P x A B V wx)).trans ?_
      rw [p.center_center]
      exact p.center_comap_le ..
private lemma upper (U : Cell) (ha : U ≤ A) (hb : U ≤ B)
    (hx : V.center.HoldsOn U x) :
    p.center (V.comap Prod.fst ⊔ gadget P x A B) - p.center V ≤
      A.width * log (Nat.card P.G) + (B.width - U.width) * log (Nat.card P.H) := by
  let W := V.prod (View.copies A.vertices (id : P.G → P.G))
  have hw : p.center W = p.center V + A.width * log (Nat.card P.G) := by
    rw [p.center_prod, p.center_copies_width, Cell.hull_vertices]
  have hg : W.center.HoldsOn A Prod.snd :=
    View.holdsOn_vertices_iff.mp (fun a ha =>
      View.Holds.actual fun _ _ hz => hz.1.2 ha)
  have hx' : W.center.HoldsOn U (fun z => x z.1) :=
    hx.pull_center (le_sup_left.trans W.le_center)
  let y (z : E × P.G) := P.tag (x z.1 - P.rep z.2)
  have hy : W.center.HoldsOn U y :=
    hx'.map₂ (hg.subset ha) (fun a g => P.tag (a - P.rep g))
  have reveal := p.center_reveal_width W y U B.vertices hy
  rw [Cell.hull_vertices, sup_eq_right.mpr hb, hw] at reveal
  rw [gadget, ← sup_assoc, sub_le_iff_le_add', ← add_assoc]
  exact reveal
end Price
theorem binary (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, ∀ Q ≥ C, ∀ v : Plane, v ≠ 0 →
      Binary K Q (wall Q v) (wall Q (-v)) := by
  obtain ⟨C, pads⟩ := pads_exist K
  refine ⟨max 10000 C, ?_⟩
  intro Q hQ v hv S U x h h0 h4 wx hx
  obtain ⟨q, hc⟩ := max_le_iff.mp hQ
  obtain ⟨P⟩ := pads Q hc h0 h4
  let A := U ⊔ wall Q v
  let B := U ⊔ wall Q (-v)
  let G := gadget P x A B
  have nominal : Nominal (.fresh S G) ((A ⊔ B).width * log (Nat.card P.G))
      (1 / Q ^ 160) := by
    apply Nominal.fresh
    intro T f F _ p
    constructor
    · exact lower P (x ∘ f) A B p T.view (fun _ => wx _)
    · apply (upper P (x ∘ f) A B p T.view U le_sup_left le_sup_left
        (hx.pull f.map)).trans
      have q1 : 1 ≤ Q := by linarith
      exact combine P q _ _ _ _ (Cell.width_mono le_sup_left)
        (wall_width q1 (neg_ne_zero.mpr hv) U)
        (wall_defect (zero_lt_one.trans_le q1) hv U)
  let a (z : S.E × P.G) := P.rep z.2
  let b (z : S.E × P.G) := x z.1 - P.rep z.2
  have ha : (S.fresh G).center.HoldsOn A a :=
    View.holdsOn_vertices_iff.mp fun _ ha =>
      View.Holds.actual fun _ _ hz => congrArg P.rep (hz.1.2.1 ha)
  have hb : (S.fresh G).center.HoldsOn B b :=
    View.holdsOn_vertices_iff.mp fun _ hb =>
      View.Holds.actual fun _ _ hz => gadget_has P x A B wx hb hz.1.2
  refine ⟨S.fresh G, .fresh S G, ⟨Hom.surjective_fresh S G, _, nominal⟩,
    (fun z => (a z, b z)), ?_⟩
  intro T f
  exact ⟨fun _ => add_sub_cancel _ _, ha.pull f.map, hb.pull f.map,
    fun _ => P.rep_width _, fun _ => P.sub_width (wx _) _⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Theorem ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
theorem splitting : SplittingThm := by
  intro K _ _
  obtain ⟨C, h⟩ := binary K
  exact ⟨max 10000 C, fun Q hQ =>
    splitting_of_binary (max_le_iff.mp hQ).1 (h Q (max_le_iff.mp hQ).2)⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice.Specialization ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence Tensor Schanuel OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open TensorPrice (Raw Obj)
variable {S K : Type} [Field K] {W : Finset S → ℝ}
theorem val_specialize (p : Price W (trivAV K))
    {E : Type} [Field E] [Infinite E] (σ : K →+* E)
    {X Y : Type} [Finite X] [Finite Y]
    (L : Layout S X) (T : X → K)
    (M : Layout S Y) (U : Y → K)
    (f : Y → Polynomial E)
    (hf : ∀ t : E, t ≠ 0 → L.Res (σ ∘ T) M (fun y => (f y).eval t))
    (hz : ∀ y, (f y).eval 0 = σ (U y)) :
    p.val M U ≤ p.val L T := by
  by_cases hU : U = 0
  · rw [p.val_eq_bot.mpr hU]
    exact bot_le
  obtain ⟨F, _, τ, hn, _⟩ := exists_big E
  let ι := τ.comp σ
  let t := Obj.base ι (Raw.of L T).obj
  let u := Obj.base ι (Raw.of M U).obj
  obtain ⟨q, hq⟩ := p.toRates.2.lift ι hn
  have hu : u ≠ 0 := (Obj.base_eq_zero ..).not.mpr (Raw.obj_ne.mpr hU)
  have hz' : (fun y => ((f y).map τ).eval 0) = ι ∘ U := by
    rw [← map_zero τ]
    funext y
    rw [Polynomial.eval_map_apply, hz]
    rfl
  have h : t ≠ 0 ∧ q u ≤ q t := by
    have step : {z : F | t.Res (Raw.of M (fun y => ((f y).map τ).eval z)).obj}.Infinite := by
      apply ((Set.finite_singleton 0).infinite_compl.image τ.injective.injOn).mono
      rintro _ ⟨z, hz, rfl⟩
      simp only [Set.mem_ofPred_eq, Polynomial.eval_map_apply]
      exact (hf z hz).hom τ
    have hpoly := SpectralPrice.polynomial_curve q t M (fun y => (f y).map τ) step
    rw [hz'] at hpoly
    exact hpoly hu
  have hT : T ≠ 0 := Raw.obj_ne.mp ((Obj.base_eq_zero ..).not.mp h.1)
  have h' := h.2
  unfold u t at h'
  rw [hq, hq, toRates_apply, toRates_apply,
    div_le_div_iff_of_pos_right (Real.log_pos (by norm_num))] at h'
  rw [p.val_eq_real _ hU, p.val_eq_real _ hT,
    WithBot.coe_le_coe]
  exact h'
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.Bound ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
variable {S K X Y : Type}
theorem View.res_kernel {Z : Type} [CommRing K] [Finite X] [Fintype Y] [Finite Z]
    {V : View S X} {W : View S Y} {L : Layout S Z}
    {T : X × Y → K} {U : X × Z → K} {k : X × Y × Z → K}
    (hk : (V.prod (W.prod L.view)).Pure k)
    (h : ∀ x z, U (x, z) = ∑ y, T (x, y) * k (x, y, z)) :
    (V.prod W).Res T (V.prod L.view) U := by
  let i : K →+* (⊤ : Subring K) := (RingHom.id K).codRestrict ⊤ (by simp)
  exact ires_kernel (hk.hom i) h
theorem Price.cost_specialize [Field K] [Finite X] [Finite Y] {W : Finset S → ℝ}
    (p : Price W (trivAV K)) {E : Type} [Field E] [Infinite E] (σ : K →+* E)
    (V : View S X) (T : X → K)
    (V' : View S Y) (U : Y → K)
    (f : Y → Polynomial E)
    (hf : ∀ t : E, t ≠ 0 → V.Res (σ ∘ T) V' (fun y => (f y).eval t))
    (hz : ∀ y, (f y).eval 0 = σ (U y)) :
    p.cost V' U ≤ p.cost V T := by
  apply p.val_specialize σ _ _ _ _ (V'.expand f)
  · intro t ht
    change V.layout.Res _ _ (Polynomial.evalRingHom t ∘ V'.expand f)
    rw [← View.expand_hom, ← View.expand_hom]
    exact Layout.ires_top.mp (hf t ht)
  · suffices Polynomial.evalRingHom 0 ∘ V'.expand f = σ ∘ V'.expand U from congrFun this
    rw [← View.expand_hom, ← View.expand_hom]
    exact congrArg _ (funext hz)
end OAI.NumberTheory.ExtendedRiemannHypothesis
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal
open OAI.NumberTheory.Transcendence.Tensor
variable {S E X G I J K F : Type} [Zero S] [Field K] [Field F] [Infinite F]
variable [Finite E] [Finite G] [Fintype X] [Fintype I] [Fintype J]
variable {L : I → X → G} {M : J → X → G}
variable {n m : ℕ} {W : Finset S → ℝ}
theorem Kernel.step (k : Kernel F L M n m) (p : Price W (trivAV K)) (σ : K →+* F)
    (s : I → S) (r : J → S) (V : View S E) (T : E → K) (x : E → X)
    (hx : V.Has 0 x) (hold : (observe s L).comap x ≤ V) :
    n • p.cost (V ⊔ (observe r M).comap x) T + n • p.cost (observe s L).center 1 ≤
      n • p.cost V T + m • p.cost (observe s L ⊔ observe r M).center 1 := by
  classical
  simp only [← Price.cost_tpow, ← Price.cost_tmul]
  let out := (Layout.atom 0 (Fin n → X)).prod
    ((Layout.shared s (Fin n → G)).prod (Layout.shared r (Fin n → G)))
  let graph (z : (Fin n → E) × (Fin n → X)) :=
    (z.1, z.2, (fun i => L i ∘ z.2), (fun j => M j ∘ x ∘ z.1))
  have hgraph : ((V ⊔ (observe r M).comap x).pow n).prod ((observe s L).center.pow n) =
      ((V.pow n).prod out.view).comap graph := by
    apply View.ext; intro _ _ _
    constructor
    · rintro ⟨h, g⟩
      exact ⟨fun l => (h l).1, fun h0 => funext fun l => (g l).2 h0,
        fun i hi => funext fun l => (g l).1 i hi,
        fun j hj => funext fun l => (h l).2 j hj⟩
    · rintro ⟨h, h0, hL, hM⟩
      exact ⟨fun l => ⟨h l, fun j hj => congrFun (hM j hj) l⟩,
        fun l => ⟨fun i hi => congrFun (hL i hi) l, fun h => congrFun (h0 h) l⟩⟩
  rw [hgraph, Price.cost_comap]
  apply p.cost_specialize σ _ _ _ _ (fun ⟨e, u, a, b⟩ =>
    Polynomial.C (σ (tpow T n e)) * k.poly (x ∘ e) u a b)
  ·
    intro t ht
    apply View.res_kernel (k := fun ⟨e, y, u, a, b⟩ =>
      k.center t (x ∘ e) y u *
        ((∏ i, k.old t (L i ∘ x ∘ e) (L i ∘ y) (a i)) *
          (∏ j, k.added t (M j ∘ y) (b j))))
    · refine View.Pure.mul ?_ (View.Pure.mul (View.pure_prod ?_) (View.pure_prod ?_))
      · apply View.Has.pure (s := 0)
        rintro a b ⟨h, g, h0, _⟩
        exact congr (congrArg₂ (k.center t) (funext fun l => hx (h l))
          (funext fun l => (g l).2 rfl)) (h0 rfl)
      · intro i _
        apply View.Has.pure (s := s i)
        rintro a b ⟨h, g, _, hL, _⟩
        exact congr (congrArg₂ (k.old t) (funext fun l => hold (h l) i rfl)
          (funext fun l => (g l).1.1 i rfl)) (hL i rfl)
      · intro j _
        apply View.Has.pure (s := r j)
        rintro a b ⟨_, g, _, _, hM⟩
        exact congrArg₂ (k.added t) (funext fun l => (g l).1.2 j rfl) (hM j rfl)
    · intro e z
      rw [Polynomial.eval_mul, Polynomial.eval_C, k.eval _ _ _ _ ht, Finset.mul_sum]
      simp [tpow]
  ·
    let := Fintype.ofFinite E
    rintro ⟨e, u, a, b⟩
    rw [Polynomial.eval_mul, Polynomial.eval_C, k.at_zero]
    rw [View.push_apply, Finset.sum_eq_single (e, u)]
    · simp [graph, apply_ite σ, funext_iff, tpow]
    · intro z _ hz
      exact if_neg fun h => hz (congrArg (fun z => (z.1, z.2.1)) h)
    · simp
end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal
private lemma amplifying {x y : WithBot ℝ} {u v : ℝ} (c : ℕ)
    (h : ∀ (n : ℕ), n ≠ 0 → n • y + n • (u : WithBot ℝ) ≤ n • x + (n + c) • (v : WithBot ℝ)) :
    y ≤ x + ↑(v - u) := by
  induction y
  · exact bot_le
  rename_i y
  induction x
  · simpa [← WithBot.coe_add] using h 1 one_ne_zero
  rename_i x
  simp only [← WithBot.coe_nsmul, ← WithBot.coe_add, WithBot.coe_le_coe] at h ⊢
  by_contra! hx
  obtain ⟨n, hn⟩ := exists_lt_nsmul (sub_pos.mpr hx) (c • v)
  specialize h (n + 1) (by simp)
  simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hn h
  linarith
variable {S K : Type} [Zero S] [Field K] {W : Finset S → ℝ}
theorem bound (p : Price W (trivAV K)) (q e : ℕ) [Fact q.Prime] [CharP K q] :
    Bound p (ZMod (q ^ e)) := by
  classical
  rintro E A _ _ V T x _ _ ⟨I, _, s, L, hL, rfl⟩ ⟨J, _, r, M, hM, rfl⟩ hx hold
  obtain ⟨c, hc⟩ := kernels (AlgebraicClosure K) L M hL hM
  apply amplifying c
  intro n hn
  obtain ⟨k⟩ := hc n hn
  rw [p.coe_center, p.coe_center]
  exact k.step p (algebraMap K _) s r V T x hx hold
theorem Bound.center {p : Price W (trivAV K)}
    {G E A : Type} [AddCommGroup G] [Finite G] [Finite E] [Nonempty E] [Fintype A]
    (hb : Bound p G) (V : View S E) (x : E → A → G) (U U' : View S (A → G))
    (hU : LinearView U) (hU' : LinearView U') (hold : U.comap x ≤ V.center) :
    p.center (V ⊔ U'.comap x) - p.center V ≤ p.center (U ⊔ U') - p.center U := by
  rw [sub_le_iff_le_add', ← WithBot.coe_le_coe, WithBot.coe_add, p.coe_center, p.coe_center,
    View.center_sup_left]
  exact hb V.center 1 x U U' hU hU' (V.has_center_zero x) hold
end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.ThirdRead ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
namespace Marginal
variable {E ι κ ν : Type} [Finite ι] [Finite κ] [Finite ν] {q e : ℕ}
variable (ι κ ν) in
private abbrev Triple (x : E → (ZMod (q ^ e))) :=
  Shares ν (fun z : Shares κ (fun w : Shares ι x => x w.base) => x z.base.base)
private def fresh (x : E → (ZMod (q ^ e))) : Triple ι κ ν x → (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e)))) :=
  let f := Shares.mapBase (ι := ι) x (x := id)
  let g := Shares.mapBase (ι := κ) f (x := Shares.base)
  Shares.mapBase (ι := ν) g (x := fun z => z.base.base)
private theorem share_combo {α : Type} [Fintype α] (w : α → (ZMod (q ^ e)))
    {x : E → (ZMod (q ^ e))} (z : α → Shares ι x) :
    ∑ᶠ i, ∑ a, (z a).part i * w a = ∑ a, x (z a).base * w a := by
  let := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_mul, ← finsum_eq_sum_of_fintype, Shares.sum_part]
private def combo [Fintype (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e))))] (w : (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e)))) → (ZMod (q ^ e))) : (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e)))) :=
  { base :=
      { base :=
          { base := ∑ a, a.base.base.base * w a
            part := fun i => ∑ a, a.base.base.part i * w a
            sum_part := share_combo w (fun a => a.base.base) }
        part := fun j => ∑ a, a.base.part j * w a
        sum_part := share_combo w Shares.base }
    part := fun k => ∑ a, a.part k * w a
    sum_part := share_combo w (fun a => a) }
private theorem combo_surjective [Fintype (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e))))] : Function.Surjective (combo : _ → (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e))))) := by
  classical
  intro a
  refine ⟨fun b => if b = a then 1 else 0, ?_⟩
  exact Shares.ext (Shares.ext (Shares.ext (by simp [combo]) (by funext _; simp [combo]))
    (by funext _; simp [combo])) (by funext _; simp [combo])
private def copies (s : ι → Finset Plane) (f : E → ι → (ZMod (q ^ e))) : View Plane E :=
  View.copy 0 f ⊔ View.join fun i => View.copies (s i) (fun z => f z i)
private theorem LinearView.copies_combo {α : Type} [Fintype α] (s : ι → Finset Plane)
    (c : α → ι → (ZMod (q ^ e))) :
    LinearView (copies s (fun w : α → (ZMod (q ^ e)) => fun i => ∑ a, c a i * w a)) := by
  classical
  let := Fintype.ofFinite ι
  let f (w : α → (ZMod (q ^ e))) (i) := ∑ a, c a i * w a
  refine ⟨(i : ι) × ↥(insert 0 (s i)), inferInstance, fun j => j.2.val, fun j w => f w j.1, ?_, ?_⟩
  · intro j
    choose z hz using fun a => ZMod.intCast_surjective (c a j.1)
    exact ⟨z, fun _ => Finset.sum_congr rfl fun a _ => by rw [zsmul_eq_mul, hz]⟩
  · change copies s f = _
    apply View.ext; intro t x y
    constructor
    · rintro ⟨h0, hs⟩ ⟨i, u, hu⟩ rfl
      rcases Finset.mem_insert.mp hu with hu | hu
      · exact congrFun (h0 hu) i
      exact hs i hu
    · intro h
      refine ⟨?_, ?_⟩
      · rintro rfl
        funext i
        exact h ⟨i, 0, Finset.mem_insert_self ..⟩ rfl
      · exact fun i ht => h ⟨i, t, Finset.mem_insert_of_mem ht⟩ rfl
private theorem LinearView.sup {S B α : Type} [AddCommGroup B] [Fintype α]
    {U V : View S (α → B)} (hU : LinearView U) (hV : LinearView V) :
    LinearView (U ⊔ V) := by
  obtain ⟨I, _, s, L, hL, rfl⟩ := hU
  obtain ⟨J, _, t, M, hM, rfl⟩ := hV
  refine ⟨I ⊕ J, inferInstance, Sum.elim s t, Sum.elim L M, ?_, ?_⟩
  · exact Sum.forall.mpr ⟨hL, hM⟩
  · apply View.ext; intro _ _ _
    simp [observe, Sum.forall]
variable {K : Type} [Field K]
variable [Fact q.Prime] [CharP K q]
variable [Finite E] [Nonempty E] [Nonempty ι] [Nonempty κ] [Nonempty ν]
theorem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.maskCost_marginal (p : PlanePrice (trivAV K))
    (V : View Plane E) (x : E → (ZMod (q ^ e)))
    (s : ι → Finset Plane) (t : κ → Finset Plane) (r : ν → Finset Plane) :
    p.maskCost ((V.read x s).read (fun z => x z.base) t) (fun z => x z.base.base) r ≤
      p.maskCost (((⊥ : View Plane (ZMod (q ^ e))).read (fun z => z) s).read (fun z => z.base) t)
        (fun z => z.base.base) r := by
  let := Fintype.ofFinite (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e))))
  let V₀ : View Plane (Triple ι κ ν x) :=
    ((V.read x s).read (fun z => x z.base) t).comap Shares.base
  let U : View Plane (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e)))) :=
    (((⊥ : View Plane (ZMod (q ^ e))).read (fun z => z) s).read (fun z => z.base) t).comap Shares.base
  let U' : View Plane (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e)))) := copies r Shares.part
  have hu : LinearView (U.comap combo) := by
    simp only [U, View.read, View.comap_sup, View.comap_bot]
    rw [bot_sup_eq]
    exact (LinearView.copies_combo s (fun z : (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e)))) => z.base.base.part)).sup
      (LinearView.copies_combo t (fun z : (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e)))) => z.base.part))
  have hu' : LinearView (U'.comap combo) :=
    LinearView.copies_combo r (fun z : (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e)))) => z.part)
  choose vars hv using fun z : Triple ι κ ν x => combo_surjective (fresh x z)
  have hv' : combo ∘ vars = fresh x := funext hv
  have hav : (U.comap combo).comap vars ≤ V₀.center := by
    rw [View.comap_comap, hv']
    intro i a b h
    exact ⟨⟨trivial, h.1.1.2⟩, h.1.2⟩
  have h := (bound p q e).center V₀ vars _ _ hu hu' hav
  rw [View.comap_comap, hv', ← View.comap_sup U U',
    p.center_comap _ _ combo_surjective, p.center_comap _ _ combo_surjective] at h
  dsimp only [V₀, U] at h
  rw [p.center_comap _ _ Shares.base_surjective,
    p.center_comap _ _ Shares.base_surjective] at h
  unfold Price.maskCost
  exact sub_le_sub_right h _
end Marginal
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Read.FreeCost ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open Profile
variable {K E ι κ G H J : Type} [Field K] [Finite ι] [Finite κ]
variable [AddCommGroup G] [AddCommGroup H] [AddCommGroup J]
local instance _inst_finiteRead : FiniteRead := finiteRead
public def interMask (s : ι → Finset Plane) (t : κ → Finset Plane) (ij : ι × κ) :
    Finset Plane :=
  (Cell.hull (s ij.1) ⊓ Cell.hull (t ij.2)).vertices
lemma interMask_attained [Nonempty ι] [Nonempty κ]
    (s : ι → Finset Plane) (t : κ → Finset Plane) (P : Plane) :
    ∃ Q R, P = Q + R ∧ mask s Q + mask t R ≤ mask (interMask s t) P := by
  obtain ⟨⟨i, j⟩, eq⟩ := exists_mask_eq (interMask s t) P
  rw [eq, interMask, span_vertices, Cell.profile_apply, Cell.support_inf]
  obtain ⟨Q, R, eq, h⟩ :=
    (Cell.finiteConv_support (Cell.hull (s i)) (Cell.hull (t j))).attain P
  exact ⟨Q, R, eq.symm, (add_le_add (mask_le s i Q) (mask_le t j R)).trans h.ge⟩
namespace View.Shared
variable {V : View Plane E} {x : E → G}
variable {s : ι → Finset Plane} {t : κ → Finset Plane}
lemma map (hx : V.Shared x s) (m : G →+ H) : V.Shared (m ∘ x) s := by
  obtain ⟨u, hu, hold⟩ := hx
  refine ⟨fun i e => m (u i e), fun e => ?_, fun i => (hold i).map m⟩
  cases nonempty_fintype ι
  simp [← hu, finsum_eq_sum_of_fintype, map_sum]
lemma add {y : E → G} (hx : V.Shared x s) (hy : V.Shared y s) :
    V.Shared (x + y) s := by
  obtain ⟨u, hu, hu'⟩ := hx
  obtain ⟨v, hv, hv'⟩ := hy
  refine ⟨fun i e => u i e + v i e, fun e => ?_, fun i => (hu' i).map₂ (hv' i) (· + ·)⟩
  cases nonempty_fintype ι
  simp [← hu, ← hv, finsum_eq_sum_of_fintype, Finset.sum_add_distrib]
lemma biadd {y : E → H} (hx : V.Shared x s) (hy : V.Shared y t) (m : G →+ H →+ J) :
    V.Shared (fun e => m (x e) (y e)) (interMask s t) := by
  obtain ⟨u, hu, hu'⟩ := hx
  obtain ⟨v, hv, hv'⟩ := hy
  refine ⟨fun ij e => m (u ij.1 e) (v ij.2 e), fun e => ?_, ?_⟩
  · cases nonempty_fintype ι
    cases nonempty_fintype κ
    dsimp only
    rw [← hu, ← hv, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      finsum_eq_sum_of_fintype, Fintype.sum_prod_type, map_sum m,
      AddMonoidHom.finsetSum_apply]
    simp only [map_sum]
  · rintro ⟨i, j⟩ a ha
    have ha' := (Cell.hull (s i) ⊓ Cell.hull (t j)).vertices_subset ha
    obtain ⟨hi, hj⟩ := (Cell.mem_inf _ _).mp ha'
    exact (View.holdsOn_hull_iff.mpr (hu' i) a hi).map₂
      (View.holdsOn_hull_iff.mpr (hv' j) a hj)
      (fun x' y' => m x' y')
end View.Shared
namespace ColdPrice
variable [Finite G] [Finite H] [Finite J] [Nonempty ι] [Nonempty κ]
lemma valid_of_shared (p : ColdPrice K) {V : View Plane E} {x : E → G}
    {s : ι → Finset Plane} (hx : V.Shared x s) :
    p.Valid V x (mask s) := by
  intro _ _ _ W j hj
  rw [readCost_mask]
  exact p.maskCost_eq_zero (hx.pull hj)
lemma valid_transfer {p : ColdPrice K} {V : View Plane E}
    {x : E → G} {y : E → H} {z : E → J}
    {s : ι → Finset Plane} {t : κ → Finset Plane} {f : Profile}
    (hx : p.Valid V x (mask s)) (hy : p.Valid V y (mask t))
    (h : ∀ {D : Type} (W : View Plane D) (j : D → E),
      W.Shared (x ∘ j) s → W.Shared (y ∘ j) t → p.Valid W (z ∘ j) f) :
    p.Valid V z f := by
  intro _ _ _ W j hj
  rw [← (hx.pull hj).readCost_after, ← ((hy.pull hj).read _ _).readCost_after]
  refine (h _ (j ∘ Shares.base ∘ Shares.base) ?_ ?_).eq_zero
  · exact (W.shared_read (x ∘ j) s).pull ((View.comap_le_read ..).trans le_sup_left)
  · exact View.shared_read ..
lemma valid_map {p : ColdPrice K} {V : View Plane E} {x : E → G} {f : Profile}
    (hx : p.Valid V x f) (m : G →+ H) :
    p.Valid V (m ∘ x) f := by
  obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
  exact valid_transfer hx hx fun _ _ sx _ => p.valid_of_shared (sx.map m)
lemma valid_add {p : ColdPrice K} {V : View Plane E} {x y : E → G} {f : Profile}
    (hx : p.Valid V x f) (hy : p.Valid V y f) :
    p.Valid V (x + y) f := by
  obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
  exact valid_transfer hx hy fun _ _ sx sy => p.valid_of_shared (sx.add sy)
lemma valid_biadd {p : ColdPrice K} {V : View Plane E} {x : E → G} {y : E → H} {f g : Profile}
    (hx : p.Valid V x f) (hy : p.Valid V y g) (m : G →+ H →+ J) :
    ∃ h : Profile, p.Valid V (fun e => m (x e) (y e)) h ∧
      ∀ P : Plane, ∃ Q R, P = Q + R ∧ f Q + g R ≤ h P := by
  obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
  obtain ⟨_, _, _, t, rfl⟩ := g.exists_mask
  refine ⟨_, ?_, interMask_attained s t⟩
  exact valid_transfer hx hy fun _ _ sx sy => p.valid_of_shared (sx.biadd sy m)
open Read
lemma readCost_fresh (p : ColdPrice K)
    (G : Type) [AddCommGroup G] [Finite G] (s : ι → Finset Plane) (g : Profile) :
    p.readCost (View.read ⊥ (id : G → G) s) Shares.base g =
      value G (mask s ⊔ g) - value G (mask s) := by
  obtain ⟨_, _, _, t, rfl⟩ := g.exists_mask
  rw [p.readCost_mask, maskCost_fresh, freshCost_eq_value, freshCost_eq_value, mask_sumElim]
  linarith only [value_modular G (mask s) (mask t)]
lemma fresh_third (p : ColdPrice K)
    (G : Type) [AddCommGroup G] [Finite G] (s : ι → Finset Plane) (t : κ → Finset Plane) :
    p.readCost ((View.read ⊥ (id : G → G) s).read Shares.base t)
      (Shares.base ∘ Shares.base) (mask s ⊔ mask t) = 0 := by
  obtain ⟨_, _, _, u, hu⟩ := (mask s ⊔ mask t).exists_mask
  let W := View.read ⊥ (id : G → G) s
  have ht : p.Valid (W.read Shares.base u) (Shares.base ∘ Shares.base) (mask t) :=
    (p.valid_of_shared (W.shared_read Shares.base u)).mono (hu.symm ▸ le_sup_right)
  have eq := p.readCost_swap W Shares.base t Shares.base u
  rw [ht.eq_zero, hu, p.readCost_fresh, p.readCost_fresh, sup_left_idem] at eq
  exact add_left_cancel eq
lemma valid_sup {p : ColdPrice K} {q n : ℕ} [Fact q.Prime] [CharP K q]
    {V : View Plane E} {x : E → ZMod (q ^ n)} {f g : Profile}
    (hf : p.Valid V x f) (hg : p.Valid V x g) :
    p.Valid V x (f ⊔ g) := by
  obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
  obtain ⟨_, _, _, t, rfl⟩ := g.exists_mask
  intro _ _ _ W j hj
  rw [← (hf.pull hj).readCost_after, ← ((hg.pull hj).read _ _).readCost_after]
  refine le_antisymm ?_ (p.readCost_nonneg ..)
  obtain ⟨_, _, _, u, hu⟩ := (mask s ⊔ mask t).exists_mask
  rw [← p.fresh_third (ZMod (q ^ n)) s t, ← hu, p.readCost_mask, p.readCost_mask]
  exact p.maskCost_marginal W (x ∘ j) s t u
end ColdPrice
open ColdPrice
theorem readKnowledge : ReadKnowledge where
  toFiniteRead := finiteRead
  holds p := fun C h => by
    rw [← span_vertices, ← mask_const (ι := Unit)]
    exact p.valid_of_shared (.single () (fun _ ha => h _ (C.vertices_subset ha)))
  const p := fun V c f => by
    obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
    exact p.valid_of_shared (.single (Classical.arbitrary _) (fun _ _ => View.holds_const ..))
  of_read p := fun V x => fun s => p.valid_of_shared (V.shared_read x s)
  map hx m := valid_map hx m
  add hx hy := valid_add hx hy
  biadd hx hy m := valid_biadd hx hy m
  sup hf hg := valid_sup hf hg
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Distance ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open OAI.NumberTheory.Transcendence
open Tensor Schanuel TensorPrice
open scoped Classical
variable {K F S T I J X : Type} [Field K] [Field F]
namespace PlacementMetric
variable (p : TensorPrice.Price K S)
lemma d_self (a : S) : p.d a a = 0 := by
  apply p.pure_cost
  exact Layout.At.pure (s := a) (fun _ _ e =>
    congrArg (wire _ K) (Prod.ext (e.1 rfl) (e.2 rfl)))
lemma triangle (a b c : S) : p.d a c ≤ p.d a b + p.d b c :=
  (p.res (wiring.join a b c (Fin 2))).trans (p.mul_le _ _)
lemma pair (a b : S) : p.width (cond · a b) = p.d a b := by
  rw [p.d_symm,TensorPrice.Price.d,Raw.edge_label,TensorPrice.Price.width,
    show (cond · a b) = (fun i : Bool => if i then a else b)
      from funext fun i => by cases i <;> rfl]
lemma width_le [Finite I] [Fintype J]
    (f : I → S) (a b : J → S) (h : Spans f a b) :
    p.width f ≤ ∑ j, p.d (a j) (b j) :=
  (p.res (wiring.tree f a b h (Fin 2))).trans (p.prod_le _ _)
public def pseudo : PseudoMetricSpace S where
  dist := p.d
  dist_self := d_self p
  dist_comm := p.d_symm
  dist_triangle := triangle p
lemma pull_eq (f g : T → S) (h : ∀ i, p.d (f i) (g i) = 0) :
    p.pull f = p.pull g := by
  apply Subtype.ext
  funext x
  obtain ⟨r,rfl⟩ := x.exists_rep
  have h' : ∀ i, p.d (g i) (f i) = 0 := fun i => (p.d_symm ..).trans (h i)
  let b := p.move r r.lay.finite_supp.toFinset (by simp)
  exact le_antisymm (by simpa [h] using b f g) (by simpa [h'] using b g f)
lemma separate :
    ∃ (B : Type) (_ : MetricSpace B) (f : S → B) (q : TensorPrice.Price K B),
      q.d = dist ∧ Function.Surjective f ∧ q.pull f = p := by
  let := pseudo p
  let f : S → SeparationQuotient S := SeparationQuotient.mk
  have surj : Function.Surjective f := SeparationQuotient.surjective_mk
  obtain ⟨g,hg⟩ := surj.hasRightInverse
  refine ⟨_,inferInstance,f,p.pull g,?_,surj,?_⟩
  · funext a b
    rw [TensorPrice.Price.d_pull]
    exact congrArg₂ dist (hg a) (hg b)
  · apply Subtype.ext
    funext x
    rw [TensorPrice.Price.pull_apply,TensorPrice.Price.pull_apply,Obj.map_map]
    have eq := pull_eq p (g ∘ f) id (fun i => by
      change dist (f (g (f i))) (f i) = _
      rw [hg,dist_self])
    rw [← TensorPrice.Price.pull_apply,eq,TensorPrice.Price.pull_apply,Obj.map_id]
section
variable [Fintype I] (A : I → Type) [∀ i, Finite (A i)]
  (t : (∀ i, A i) → K) (f g : I → S)
lemma relay :
    (deployed A t g * ∏ i, (Raw.edge K (f i) (g i) (A i)).obj).Res
      (deployed A t f) := by
  let := Fintype.ofFinite (∀ i, A i)
  let L := Layout.pi (fun i => Layout.atom (g i) (A i))
  let M := Layout.pi (fun i => Layout.atom (f i) (A i))
  let E := fun i => Raw.edge K (f i) (g i) (A i)
  let q := (Raw.of L t).prod (Raw.pi E)
  unfold deployed
  rw [← Raw.pi_obj E, ← Raw.prod_obj, Obj.res_obj]
  change q.lay.Res q.val M t
  let e : (∀ i, A i) × (∀ i, A i) → q.X := fun p => (p.2,fun i => (p.1 i,p.2 i))
  have he : (M.prod L).Local q.lay e :=
    fun _ _ _ h => ⟨h.2,fun i => ⟨h.1 i,h.2 i⟩⟩
  have k (x y) : q.val (e (x,y)) = t y * (if x = y then 1 else 0) := by
    change t y * ∏ i, wire (A i) K (x i,y i) = _
    simp [wire, Finset.prod_boole, ← funext_iff]
  simpa [k] using Layout.res_pull_contract q.val he ((M.prod L).pure_const 1)
lemma move_le :
    p (deployed A t f) - p (deployed A t g) ≤
      ∑ i, p.d (f i) (g i) * bits (A i) := by
  rw [sub_le_iff_le_add']
  refine (p.res (relay A t f g)).trans ((p.mul_le ..).trans ?_)
  gcongr
  refine (p.prod_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  cases isEmpty_or_nonempty (A i)
  · have z : (Raw.edge K (f i) (g i) (A i)).obj = 0 :=
      Raw.obj_zero.mpr (funext (fun x => isEmptyElim x.1))
    rw [z,p.zero]
    exact mul_nonneg (p.d_nonneg ..) (bits_nonneg _)
  exact (p.edge ..).le
lemma move :
    |p (deployed A t f) - p (deployed A t g)| ≤
      ∑ i, p.d (f i) (g i) * bits (A i) :=
  abs_sub_le_iff.mpr ⟨move_le p A t f g,(move_le p A t g f).trans_eq
    (Finset.sum_congr rfl (fun _ _ => by rw [p.d_symm]))⟩
end
end PlacementMetric
lemma base_tensor (σ : K →+* F) [Finite X] (L : Layout S X) (t : X → K) :
    Obj.base σ (Raw.of L t).obj = (Raw.of L (σ ∘ t)).obj := rfl
lemma base_sum (σ : K →+* F) [Finite X] [Fintype J] (L : Layout S X) (t : J → X → K) :
    Obj.base σ (Raw.of L (∑ j, t j)).obj = (Raw.of L (∑ j, σ ∘ t j)).obj := by
  rw [base_tensor, show σ ∘ (∑ j, t j) = ∑ j, σ ∘ t j by ext; simp]
lemma Reads.field {L : Layout S X} {t : J → X → K} {s : S}
    (h : Reads L t s) (σ : K →+* F) : Reads L (fun j => σ ∘ t j) s := by
  intro i j x y a b
  exact h i j x y (by simpa using a) (by simpa using b)
lemma rates_rules (p : Rates K S) : PlacementRules p := by
  obtain ⟨E,_,σ,_,_,q,g⟩ := p.big
  have r (x) : q.ρ (Obj.base σ x) = p.ρ x := by
    simp only [TensorPrice.Price.ρ,Rates.ρ,Obj.base_eq_zero,g x]
  have D : p.d = q.d := (funext fun a => funext (g.d a)).symm
  have W {I : Type} [Finite I] (f : I → S) : p.width f = q.width f := (g.width f).symm
  refine {
    d_self := D.symm ▸ PlacementMetric.d_self q
    d_comm := D.symm ▸ q.d_symm
    d_nonneg := D.symm ▸ q.d_nonneg
    triangle := D.symm ▸ PlacementMetric.triangle q
    width_mono := fun _ _ h => by rw [W,W]; exact q.width_mono h
    label := fun _ _ _ _ => by rw [W,← g,← Raw.base_obj,Raw.base_label,q.label]
    wire := fun _ _ _ _ _ => by rw [D,← g,← Raw.base_obj,Raw.base_edge,q.edge]
    width_pair := fun _ _ => by rw [D,W,PlacementMetric.pair]
    width_ge := fun _ _ _ => by rw [D,W]; exact q.d_width ..
    width_le := fun _ _ _ h => by rw [D,W]; exact PlacementMetric.width_le _ _ _ _ h
    move := fun A _ t f e => by
      rw [D,← g,← g]; exact PlacementMetric.move q A (σ ∘ t) f e
    sum := ?_
    direct := ?_
  }
  · intro I J X _ _ _ _ f L supp t z
    cases isEmpty_or_nonempty J
    · simp at z
    obtain ⟨j,n,h⟩ := q.sum_hit L (fun j => σ ∘ t j) f supp (by
      rw [← base_sum]; exact base_ne σ (Raw.obj_ne.mpr z))
    rw [← base_tensor,ne_eq,Obj.base_eq_zero] at n
    refine ⟨j,Raw.obj_ne.mp n,?_⟩
    rw [← g,← g,W,base_sum]
    exact h
  · intro I J X _ _ _ _ f L supp t read
    simp_rw [W,← r]
    rw [base_sum]
    exact Full.direct q L _ f supp (fun i => (read i).field σ)
theorem placementRules : Placements where
  finite := finite_rates
  wiring _ _ _ := TensorRate.wiring
  collapsed := scaled_lone
  rules := rates_rules
  separate p := by
    obtain ⟨E,_,σ,_,_,q,g⟩ := p.big
    obtain ⟨T,_,f,q',D,surj,rfl⟩ := PlacementMetric.separate q
    have b : PriceLift σ (fun x => q' (Obj.base σ x)) q' := fun _ => rfl
    refine ⟨T,_,f,⟨_,b.rates⟩, (funext fun a => funext (b.d a)).symm.trans D,
      surj, fun a c => (g.d a c).symm.trans ?_, ?_⟩
    · rw [TensorPrice.Price.d_pull,D]
    · intro x; rw [← g,TensorPrice.Price.pull_apply,Obj.map_base]
end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.CopyCost ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open OAI.NumberTheory.Transcendence
open Tensor
open Schanuel TensorPrice
open scoped Classical
variable {K S I J A B X : Type} [Field K]
lemma Rates.copy_cost [LabelCopyBound] [Finite X] [Fintype J] [Nonempty J]
    [Finite A] [Finite B] [Nonempty A]
    (p : Rates K S) (L : Layout S X) (t : J → X → K)
    (a : A → S) (b : B → S) (h : ∀ i, Reads L t (a i)) :
    p (stamp L t b).obj ≤ p (Raw.of L (∑ j, t j)).obj +
      (p.width (Sum.elim a b) - p.width a) * bits J := by
  obtain ⟨E,_,σ,_,_,q,g⟩ := p.big
  have stamp' : Obj.base σ (stamp L t b).obj = (stamp L (fun j => σ ∘ t j) b).obj := by
    rw [stamp,stamp,base_sum]
    apply congrArg (fun z => (Raw.of _ z).obj)
    apply Finset.sum_congr rfl
    intro j _
    funext xy
    simp only [Function.comp_apply, tmul_apply, map_mul, apply_ite σ, map_one, map_zero]
  rw [← g, ← g, stamp', base_sum, Rates.width, ← g.width, Rates.width, ← g.width]
  exact LabelCopyBound.copy q L _ a b fun i => (h i).field σ
lemma Rates.width_congr (p : Rates K S) [Finite I] [Finite J]
    {f : I → S} {g : J → S} (h : Set.range f = Set.range g) :
    p.width f = p.width g :=
  le_antisymm ((rates_rules p).width_mono _ _ h.le) ((rates_rules p).width_mono _ _ h.ge)
lemma Rates.width_empty (p : Rates K S) [Finite I] [IsEmpty I] (f : I → S) :
    p.width f = 0 := by
  obtain ⟨E,_,σ,_,_,q,g⟩ := p.big
  rw [Rates.width, ← g.width]
  have e : (q.pull f).width id = 0 := (q.pull f).empty_sites _
  rw [q.width_pull, Function.comp_id] at e
  exact e
end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Entropy ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open OAI.NumberTheory.Transcendence
open Tensor
open Schanuel TensorPrice
open scoped Classical
namespace Reader
open Real
variable {K S A X J : Type} [Field K] [Finite X] [Fintype J] [Nonempty J]
  [Finite A] [Nonempty A]
public abbrev obj (L : Layout S X) (u : X → K) : Obj K S := (Raw.of L u).obj
variable (p : TensorPrice.Price K S) (L : Layout S X) (t : J → X → K)
  (a : A → S)
lemma part {s : S} (r : Reads L t s) {I : Type} [Fintype I]
    (e : I → J) (he : Function.Injective e) :
    (obj L (∑ j, t j)).Res (obj L (∑ i, t (e i))) := by
  obtain ⟨d,loc,h⟩ := r.decode
  let c j : K := if j ∈ Set.range e then 1 else 0
  have eq : (∑ i, t (e i)) = fun x => (∑ j, t j) x * c (d x) := by
    ext x
    simp only [Finset.sum_apply, Finset.sum_mul]
    apply Fintype.sum_of_injective e he
    · intro j hj
      by_cases z : t j x = 0
      · simp [z]
      rw [h _ _ z, show c j = 0 from if_neg hj, mul_zero]
    · intro i
      by_cases z : t (e i) x = 0
      · simp [z]
      simp [h _ _ z, c]
  rw [eq]
  exact Obj.res_obj.mpr (Layout.res_mul _ (loc.then_apply c).pure)
lemma single {s : S} (r : Reads L t s) (j : J) :
    (obj L (∑ j, t j)).Res (obj L (t j)) := by
  simpa using part L t r (fun _ : Unit => j) (Function.injective_of_subsingleton _)
lemma award (r : J → ℝ) (pos : ∀ j, 0 ≤ r j) {w : ℝ} (hw : 0 < w)
    (j : J) (e : ∀ i, r i = r j) :
    ∑ i, r i ^ w⁻¹ = (r j * 2 ^ (w * bits J)) ^ w⁻¹ := by
  rw [mul_rpow (pos _) (by positivity), ← rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    mul_right_comm, mul_inv_cancel₀ hw.ne', one_mul, rpow_bits, mul_comm,
    ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun i _ => by rw [e i]
variable [LabelCopyBound] [Infinite K]
lemma uniform
    (r : ∀ i, Reads L t (a i)) (wa : 0 < p.width a)
    (eq : ∀ i j, p.ρ (obj L (t i)) = p.ρ (obj L (t j))) :
    (∑ j, p.ρ (obj L (t j)) ^ (p.width a)⁻¹) ≤
      p.ρ (obj L (∑ j, t j)) ^ (p.width a)⁻¹ := by
  let : Finite L.supp := L.finite_supp
  let B := A ⊕ L.supp
  let b : B → S := Sum.elim a Subtype.val
  have inc : Set.range a ⊆ Set.range b := fun _ ⟨i,h⟩ => ⟨.inl i,h⟩
  have wb := wa.trans_le (p.width_mono inc)
  let j : J := Classical.ofNonempty
  rw [award _ (fun _ => p.nonneg_ρ _) wa j (fun i => eq i j)]
  apply rpow_le_rpow (mul_nonneg (p.nonneg_ρ _) (by positivity)) _ (by positivity)
  by_cases z : obj L (t j) = 0
  · simpa [z] using p.nonneg_ρ (obj L (∑ i, t i))
  let H := Layout.shared b J
  let f i : (B → J) → K := fun y => if y = fun _ => i then 1 else 0
  let u i := tmul (t i) (f i)
  have cost (i : J) : p.ρ (obj H (f i)) = 1 := by
    have nz : obj H (f i) ≠ 0 :=
      Raw.obj_ne.mpr fun h => by simpa [f] using congrFun h (fun _ => i)
    rw [p.ρ_of nz,p.pure_cost _ (Layout.pure_eq H.local_id (H.local_const _ _)),rpow_zero]
  have drop (i : J) : p.ρ (obj (L.prod H) (u i)) = p.ρ (obj L (t i)) := by
    rw [show obj (L.prod H) (u i) = obj L (t i) * obj H (f i) from
        Raw.prod_obj (Raw.of L (t i)) (Raw.of H (f i)),
      p.ρ_mul, cost, mul_one]
  have support : (L.prod H).supp ⊆ Set.range b := by
    refine (L.supp_prod _).trans (Set.union_subset
      (fun s h => ⟨.inr ⟨s,h⟩, rfl⟩)
      ((Layout.supp_pi _).trans (Set.iUnion_subset fun i => ?_)))
    exact (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr (Set.mem_range_self _))
  have read (k) : Reads (L.prod H) u (b k) := by
    rintro i m ⟨x,y⟩ ⟨z,v⟩ hx hz h
    have hy : y = fun _ => i := by
      by_contra w
      exact hx (by simp [u,f,w])
    have hv : v = fun _ => m := by
      by_contra w
      exact hz (by simp [u,f,w])
    have g : y k = v k := h.2 k rfl
    rwa [hy,hv] at g
  let o := (stamp L t b).obj
  have bonus : p.ρ o = p.ρ (obj L (t j)) * 2 ^ (p.width b * bits J) := by
    have key := Full.direct p _ _ b support read
    change SoftEq _ (p.ρ o) (fun i => p.ρ (obj (L.prod H) (u i))) at key
    simp only [SoftEq, if_pos wb, drop] at key
    rw [award _ (fun _ => p.nonneg_ρ _) wb j (fun i => eq i j)] at key
    exact (rpow_left_inj (p.nonneg_ρ _) (mul_nonneg (p.nonneg_ρ _) (by positivity))
      (inv_ne_zero wb.ne')).mp key
  have cheap := LabelCopyBound.copy p L t a b r
  rw [show p.width (Sum.elim a b) = p.width b by
    apply le_antisymm
    · exact p.width_mono (by rw [Set.Sum.elim_range]; exact Set.union_subset inc Set.Subset.rfl)
    · exact p.width_mono fun _ ⟨i,h⟩ => ⟨.inr i,h⟩] at cheap
  have no : o ≠ 0 := by
    intro h
    rw [h,p.ρ_zero] at bonus
    exact (mul_pos (p.pos_ρ z) (by positivity)).ne bonus
  have total := (single _ _ (r Classical.ofNonempty) j).ne z
  rw [p.ρ_of no, p.ρ_of z, ← rpow_add (by norm_num : (0:ℝ) < 2)] at bonus
  change p o ≤ p (obj L _) + _ at cheap
  rw [(rpow_right_inj (by norm_num : (0:ℝ) < 2) (by norm_num)).mp bonus] at cheap
  rw [p.ρ_of z, p.ρ_of total, ← rpow_add (by norm_num : (0:ℝ) < 2)]
  exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [cheap])
lemma power
    (r : ∀ i, Reads L t (a i)) (wa : 0 < p.width a) :
    (∑ j, p.ρ (obj L (t j)) ^ (p.width a)⁻¹) ≤
      p.ρ (obj L (∑ j, t j)) ^ (p.width a)⁻¹ := by
  let w := (p.width a)⁻¹
  let T := ∑ j, t j
  have nn := rpow_nonneg (p.nonneg_ρ (obj L T)) w
  refine Flat.Profile.le_of_slow J nn zero_le_one fun n => ?_
  let W := Fin n → J
  let M := L.pow n
  let x (f : W) := tpi (fun i => t (f i))
  let c f := p.ρ (obj M (x f))
  have prod (z : Fin n → X → K) :
      p.ρ (obj M (tpi z)) = ∏ i, p.ρ (obj L (z i)) := by
    rw [← p.ρ_prod]
    exact congrArg _ (Raw.pi_obj (fun i => Raw.of L (z i)))
  have prodc f : c f = ∏ i, p.ρ (obj L (t (f i))) := prod _
  have pool : (∑ j, p.ρ (obj L (t j)) ^ w) ^ n = ∑ f, c f ^ w := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      finsetProd_rpow _ _ (fun _ _ => p.nonneg_ρ _), ← prodc] using
      Fintype.prod_sum (fun (_ : Fin n) j => p.ρ (obj L (t j)) ^ w)
  have cost : p.ρ (obj M (∑ f, x f)) = p.ρ (obj L T) ^ n := by
    rw [show (∑ f, x f) = tpi (fun _ : Fin n => T) by
      ext; simp [x,T,W,Fintype.prod_sum], prod]
    simp
  have read (i) : Reads M x (a i) := by
    intro f g y z hy hz h
    simp [x, Finset.prod_eq_zero_iff] at hy hz
    exact funext (fun j => r i _ _ _ _ (hy j) (hz j) (h j))
  rw [pool, ← Fintype.sum_fiberwise wordType, one_mul, rpow_bits, mul_comm,
    ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun d _ => ?_
  let e : {f : W // wordType f = d} → W := Subtype.val
  rcases isEmpty_or_nonempty {f : W // wordType f = d} with _|_
  · rw [Fintype.sum_empty]; exact pow_nonneg nn _
  refine le_trans (uniform p M (fun j => x (e j)) a
    (fun i _ _ _ _ hy hz h => Subtype.ext (read i _ _ _ _ hy hz h)) wa ?_) ?_
  · intro f g
    obtain ⟨σ,hs⟩ := perm_of_wordType_eq (f.property.trans g.property.symm)
    change c f = c g
    rw [prodc,prodc]
    exact Fintype.prod_equiv σ _ _ (fun j => by rw [hs])
  · rw [Flat.Profile.pow_rpow_comm (p.nonneg_ρ _), ← cost]
    exact rpow_le_rpow (p.nonneg_ρ _) (p.ρ_res
      (part M x (read Classical.ofNonempty) e Subtype.val_injective)) (inv_pos.mpr wa).le
lemma entropy
    (r : ∀ i, Reads L t (a i))
    (w : J → ℝ) (nn : ∀ j, 0 ≤ w j) (one : (∑ j, w j) = 1)
    (nz : ∀ j, 0 < w j → obj L (t j) ≠ 0) :
    p.width a * (-(∑ j, w j * logb 2 (w j))) + ∑ j, w j * p (obj L (t j))
      ≤ p (obj L (∑ j, t j)) := by
  have mono := single L t (r Classical.ofNonempty)
  rcases (p.width_nonneg a).eq_or_lt with z|wa
  · rw [← z,zero_mul,zero_add]
    exact le_trans (Finset.sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_left (p.res (mono j)) (nn j))) (by rw [← Finset.sum_mul, one, one_mul])
  let T := obj L (∑ j, t j)
  let c := log 2 * (p.width a)⁻¹
  let rj j := p (obj L (t j)) * c - log (w j)
  have l := log_pos (by norm_num : (1:ℝ) < 2)
  have eq {x} (z : x ≠ 0) : p.ρ x ^ (p.width a)⁻¹ = exp (p x * c) := by
    rw [p.ρ_of z, ← rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      rpow_def_of_pos (by norm_num : (0:ℝ) < 2), mul_left_comm]
  have jensen : (∑ j, w j * rj j) ≤ p T * c := by
    rw [← exp_le_exp]
    calc
      _ ≤ ∑ j, w j * exp (rj j) :=
        convexOn_exp.map_sum_le (fun j _ => nn j) one (fun _ _ => Set.mem_univ _)
      _ ≤ p.ρ T ^ (p.width a)⁻¹ := le_trans (Finset.sum_le_sum (fun j _ => by
        rcases (nn j).eq_or_lt with h|h
        · rw [← h, zero_mul]
          exact rpow_nonneg (p.nonneg_ρ _) _
        unfold rj
        rw [exp_sub, exp_log h, mul_div_cancel₀ _ h.ne', eq (nz j h)]
      )) (power p L t a r wa)
      _ ≤ _ := by
        by_cases z : T = 0
        · rw [z,p.ρ_zero, zero_rpow (by positivity)]; positivity
        exact (eq z).le
  apply le_of_mul_le_mul_right _ (by unfold c; positivity : 0 < c)
  refine le_trans ?_ jensen
  rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  unfold rj logb c
  apply le_of_eq
  field_simp
  ring
end Reader
theorem entropyCopyLaw [LabelCopyBound] : CopyLaw := by
  intro K S X J A _ _ _ _ _ _ p L t a r
  dsimp only
  refine ⟨fun b => Rates.copy_cost p L t a b r, ?_⟩
  intro w nn nz one
  obtain ⟨E,_,σ,_,_,q,g⟩ := p.big
  simp_rw [Rates.width, ← g.width, ← g _]
  rw [base_sum]
  exact Reader.entropy q L _ a (fun i => (r i).field σ) w nn one
    (fun j h => base_ne σ (show Reader.obj L (t j) ≠ 0 from Raw.obj_ne.mpr (nz j h)))
end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.StrictComparison ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open OAI.NumberTheory.Transcendence
open Tensor
open Schanuel TensorPrice
open scoped Classical
variable {K S : Type} [Field K] [Finite S] [Nonempty S]
namespace TensorClass
omit [Finite S] [Nonempty S] in
lemma mul_le_mul_token {x y u v : TensorClass K S} (h : x ≤ y) (g : u ≤ v) :
    x*u ≤ y*v := by
  obtain ⟨x,rfl⟩ := tensorClass_onto x
  obtain ⟨y,rfl⟩ := tensorClass_onto y
  obtain ⟨u,rfl⟩ := tensorClass_onto u
  obtain ⟨v,rfl⟩ := tensorClass_onto v
  rw [← tensorClass_mul, ← tensorClass_mul, tensorClass_le]
  exact (tensorClass_le.mp h).mul (tensorClass_le.mp g)
scoped instance : IsOrderedRing (TensorClass K S) where
  zero_le_one := nonneg _
  mul_le_mul_of_nonneg_left _ _ _ _ h := mul_le_mul_token le_rfl h
  mul_le_mul_of_nonneg_right _ _ _ _ h := mul_le_mul_token h le_rfl
end TensorClass
open TensorClass
lemma all_with_catalyst {x y : TensorClass K S} (hx : 1 ≤ x) (hy : 1 ≤ y)
    {c d : ℕ} (hc : 0 < c) (hd : 0 < d) (h : c * x^d ≤ c * y^d) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, x^n ≤ C * y^n := by
  obtain ⟨m,hm⟩ := exists_nat_bound (x^d)
  refine ⟨(m+1)*c, by positivity, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases le_total n d with hn | hn
    · refine (pow_le_pow_right₀ hx hn).trans (hm.trans ?_)
      rw [← mul_one (m : TensorClass K S)]
      exact mul_le_mul_token
        (tensorClass_le_card _ _ ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hc)) le_rfl)
        (one_le_pow₀ hy)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add,pow_add]
    refine (mul_le_mul_token le_rfl (ih k (by omega))).trans ?_
    rw [Nat.cast_mul]
    calc
      _ = ↑(m+1 : ℕ) * (c * x^d) * y^k := by ac_rfl
      _ ≤ _ := by
        rw [← mul_assoc _ (y^d), mul_assoc _ (c : TensorClass K S) (y^d)]
        exact mul_le_mul_token (mul_le_mul_token le_rfl h) le_rfl
lemma spare {x y : Obj K S} (hx : x ≠ 0)
    (h : ∀ φ : Point K S, φ x < φ y) :
    ∃ d : ℕ, 0 < d ∧ ∀ φ : Point K S, φ (coin K S * x^d) ≤ φ (y^d) := by
  cases isEmpty_or_nonempty (Point K S)
  · exact ⟨1,Nat.one_pos,isEmptyElim⟩
  have cf : Continuous (fun φ : Point K S => φ y / φ x) :=
    (Point.continuous_eval y).div (Point.continuous_eval x) (fun φ => (φ.pos hx).ne')
  obtain ⟨ψ,_,g⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty cf.continuousOn
  have hp : 1 < ψ y / ψ x := (one_lt_div (ψ.pos hx)).mpr (h _)
  obtain ⟨d,hd,hd'⟩ := ((Filter.eventually_gt_atTop (0 : ℕ)).and
    ((tendsto_pow_atTop_atTop_of_one_lt hp).eventually (Filter.eventually_ge_atTop 2))).exists
  refine ⟨d,hd, fun φ => ?_⟩
  rw [φ.mul,φ.bit,φ.pow,φ.pow,← le_div_iff₀ (pow_pos (φ.pos hx) d),← div_pow]
  exact hd'.trans (pow_le_pow_left₀ (by positivity) (g (Set.mem_univ φ)) d)
lemma strict_comparison {x y : Obj K S} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ φ : Point K S, φ x < φ y) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, ((Raw.label K id (Fin C)).obj * y^n).Res (x^n) := by
  obtain ⟨d,hd,g⟩ := spare hx h
  obtain ⟨F,_,σ,nf,_⟩ := exists_big K
  obtain ⟨n,hn,m,hm,t⟩ := ((Filter.eventually_gt_atTop (0 : ℕ)).and
    (PowerComparison.powers σ nf (pow_ne_zero d hy) (Full.exchange
      (base_ne σ (mul_ne_zero coin_ne (pow_ne_zero d hx))) (base_ne σ (pow_ne_zero d hy))
      (fun p hp => g (Point.base σ ⟨_,Full.isPoint p hp⟩))) 1 one_pos)).exists
  rw [Real.rpow_one] at hm
  have less : m ≤ 2^n := by exact_mod_cast hm
  simp only [← tensorClass_le,tensorClass_mul,tensorClass_pow,diag_fin]
  refine all_with_catalyst (TensorClass.one_le hx) (TensorClass.one_le hy)
    (c := 2^n) (by positivity) (Nat.mul_pos hd hn) ?_
  rw [tensorClass_mul,tensorClass_pow,tensorClass_pow,mul_pow,coin,diag_fin,← Nat.cast_pow,
    ← pow_mul,← pow_mul] at t
  exact t.trans (mul_le_mul_token (tensorClass_le_card _ _ less le_rfl) le_rfl)
theorem spectralComparison : Spectral where
  compact _ _ _ _ _ := inferInstance
  strict _ _ := strict_comparison
  extension := Full.extension
end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Triangle ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open OAI.NumberTheory.Transcendence
open Tensor Schanuel TensorPrice
open scoped Classical
variable {K S : Type} [Field K]
namespace Triple
lemma pull {n : ℕ} {s : Finset ℕ}
    (hn : s ⊆ Finset.range n) (free : ThreeAPFree (s : Set ℕ))
    (a : Fin 3 → S) :
    let W := Fin (3*n)
    ((Raw.edge K (a 0) (a 1) W).obj * (Raw.edge K (a 1) (a 2) W).obj *
      (Raw.edge K (a 2) (a 0) W).obj).Res
      (Raw.label K a (Fin n × s)).obj := by
  intro W
  rw [← Raw.prod_obj, ← Raw.prod_obj, Obj.res_obj]
  let V := Fin n × s
  have short (i : V) : i.2.val < n := Finset.mem_range.mp (hn i.2.property)
  let b (i : V) : W := ⟨i.1, by omega⟩
  let c (i : V) : W := ⟨i.1.val + i.2.val, by have := short i; omega⟩
  let d (i : V) : W := ⟨i.1.val + 2*i.2.val, by have := short i; omega⟩
  let u := ((Raw.edge K (a 0) (a 1) W).prod (Raw.edge K (a 1) (a 2) W)).prod
    (Raw.edge K (a 2) (a 0) W)
  change u.lay.Res u.val (Layout.shared a V) (shared _ _ _)
  let f (x : Fin 3 → V) : u.X := (((b (x 0),b (x 1)),(c (x 1),c (x 2))),d (x 2),d (x 0))
  have valid (x : Fin 3 → V) :
      (b (x 0) = b (x 1) ∧ c (x 1) = c (x 2) ∧ d (x 2) = d (x 0)) ↔
      ∀ i j, x i = x j := by
    refine ⟨?_,fun h => ⟨congrArg _ (h ..), congrArg _ (h ..), congrArg _ (h ..)⟩⟩
    simp only [b, c, d, W, Fin.mk.injEq]
    rintro ⟨e₀,e₁,e₂⟩
    have e := free (x 1).2.property (x 0).2.property (x 2).2.property (by omega)
    have q (i) : x i = x 0 := by
      apply Prod.ext
      · apply Fin.ext; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> omega
      apply Subtype.ext; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> omega
    exact fun i j => (q i).trans (q j).symm
  have eq : shared (Fin 3) V K = fun x => u.val (f x) := by
    funext x
    change _ = wire W K (b (x 0),b (x 1)) * wire W K (c (x 1),c (x 2)) *
      wire W K (d (x 2),d (x 0))
    simp only [wire, ite_mul, one_mul, zero_mul, ← ite_and, and_assoc, valid, shared]
    split_ifs <;> rfl
  rw [eq]
  refine Layout.res_pull _ (fun _ _ _ h => ?_)
  exact ⟨⟨⟨fun e => congrArg b (h 0 e), fun e => congrArg b (h 1 e)⟩,
    fun e => congrArg c (h 1 e), fun e => congrArg c (h 2 e)⟩,
    fun e => congrArg d (h 2 e), fun e => congrArg d (h 0 e)⟩
open Real Filter Topology
lemma tri (p : TensorPrice.Price K S) (a : Fin 3 → S) :
    2 * p.width a ≤ p.d (a 0) (a 1) + p.d (a 1) (a 2) + p.d (a 2) (a 0) := by
  let D := p.d (a 0) (a 1) + p.d (a 1) (a 2) + p.d (a 2) (a 0)
  let w := p.width a
  suffices 2*w - D ≤ 0 by exact sub_nonpos.mp this
  have hL : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hg : Tendsto (fun n : ℕ => (D * log 3) / log n + 4*w / √(log n)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := D * log 3)).div_atTop hL).add
      ((tendsto_const_nhds (x := 4*w)).div_atTop (tendsto_sqrt_atTop.comp hL))
  refine ge_of_tendsto hg ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn' : 0 < n := by omega
  obtain ⟨s, hs, card, free⟩ := rothNumberNat_spec n
  have large : (n : ℝ) * exp (-4 * √(log n)) ≤ s.card := card ▸ Behrend.roth_lower_bound
  have spos : 0 < (s.card : ℝ) := lt_of_lt_of_le (by positivity) large
  have logS := log_le_log (by positivity) large
  have : NeZero n := ⟨hn'.ne'⟩
  have : Nonempty (s : Type) := (Finset.card_pos.mp (by exact_mod_cast spos)).to_subtype
  have h : w * bits (Fin n × s) ≤ D * bits (Fin (3*n)) := by
    rw [show w = p.width a from rfl, ← TensorPrice.Price.label]
    refine (p.res (Triple.pull hs free a)).trans ((p.mul_le ..).trans
      ((add_le_add (p.mul_le ..) le_rfl).trans ?_))
    rw [TensorPrice.Price.edge, TensorPrice.Price.edge, TensorPrice.Price.edge, ← add_mul, ← add_mul]
  simp only [bits_eq, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
    Nat.cast_mul, Nat.cast_ofNat, Real.logb, ← mul_div_assoc] at h
  rw [div_le_div_iff_of_pos_right (log_pos (by norm_num)),
    log_mul (by positivity) spos.ne', log_mul (by norm_num) (by positivity)] at h
  rw [log_mul (by positivity) (by positivity), log_exp] at logS
  have t : 0 < log n := log_pos (by exact_mod_cast hn)
  rw [show 4*w/√(log n) = (4*w*√(log n))/log n by
    rw [div_eq_div_iff (by positivity) t.ne', mul_assoc (4*w), ← sq, sq_sqrt t.le],
    ← add_div, le_div_iff₀ t]
  linarith only [h, mul_le_mul_of_nonneg_left logS (show 0 ≤ w from p.width_nonneg _)]
end Triple
theorem triangleWidthLaw : TriangleWidthLaw := by
  intro K S _ p a
  obtain ⟨E,_,σ,_,_,q,g⟩ := p.big
  unfold Rates.width Rates.d
  rw [← g.width, ← g.d, ← g.d, ← g.d]
  exact Triple.tri q a
end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Tropical.Laws ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Tropical
open WireGeometry Filter
variable {S S' X Y I : Type} {m : Mode}
public def distOf (v : Traj S m → ℝ) : Distance S := fun a b =>
  v (ray m (Raw.edge a b (Fin 2)).obj)
variable {v : Traj S m → ℝ}
lemma distOf_pull (f : S' → S) :
    distOf (fun x => v (Traj.map f x)) = (distOf v : Distance S).pull f := by
  funext a b
  dsimp only [distOf, Distance.pull]
  rw [map_ray (Raw.edge_allowed a b), ← Raw.map_obj, Raw.map_edge]
lemma bits_fin_two : bits (Fin 2) = 1 := by norm_num [bits_eq]
lemma bits_le_bits [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] :
    bits X ≤ bits Y ↔ Fintype.card X ≤ Fintype.card Y := by
  rw [bits_le_iff, rpow_bits, Nat.cast_le]
lemma Tx.edge_mono [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (a b : S) (h : bits X ≤ bits Y) :
    Tx (ray m (Raw.edge a b X).obj) (ray m (Raw.edge a b Y).obj) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (bits_le_bits.mp h)
  apply Tx.ray_res (Raw.edge_allowed _ _) (Raw.edge_allowed _ _)
  have hf : (Layout.wire a b X).Local (.wire a b Y) (fun p => (e p.1, e p.2)) :=
    fun _ _ _ h => ⟨fun g => congrArg e (h.1 g), fun g => congrArg e (h.2 g)⟩
  have eq : (fun p => wire Y ℂ (e p.1, e p.2)) = wire X ℂ :=
    funext fun _ => if_congr e.injective.eq_iff rfl rfl
  change (Layout.wire a b Y).Res (wire Y ℂ) (.wire a b X) (wire X ℂ)
  exact eq ▸ Layout.res_pull (wire Y ℂ) hf
lemma IsPrice.edge_compare (hv : IsPrice Tx v)
    [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (a b : S) (n k : ℕ) (h : n * bits X ≤ k * bits Y) :
    n * v (ray m (Raw.edge a b X).obj) ≤ k * v (ray m (Raw.edge a b Y).obj) := by
  simp only [← hv.pow, ← ray_pow (Raw.edge_allowed a b), Raw.edge_pow]
  exact hv.mono (.edge_mono _ _ (by simpa only [bits_fun, Nat.card_fin]))
variable [Fintype S] [Nonempty S]
lemma IsPrice.edge (hv : IsPrice Tx v) (a b : S) (X : Type) [Finite X] [Nonempty X] :
    v (ray m (Raw.edge a b X).obj) = distOf v a b * bits X := by
  unfold distOf
  rw [mul_comm]
  apply le_antisymm <;> apply le_of_amortized (v (ray m (Raw.edge a b (Fin 2)).obj)) <;>
    intro n hn
  · refine (hv.edge_compare a b n ⌈n * bits X⌉₊ (Y := Fin 2) ?_).trans ?_
    · rw [bits_fin_two, mul_one]
      exact Nat.le_ceil _
    rw [← mul_assoc, ← add_one_mul]
    exact mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _))).le
      (hv.nonneg tx_compatible _)
  · rw [← mul_assoc]
    refine le_trans ?_ (add_le_add_left (hv.edge_compare a b ⌊n * bits X⌋₊ n
      (X := Fin 2) (by
        rw [bits_fin_two, mul_one]
        exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _)))) _)
    rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le (hv.nonneg tx_compatible _)
lemma IsPrice.star_price (hv : IsPrice Tx v) (a : S) (X : Type) [Finite X] [Nonempty X] :
    v (ray m (Raw.star a X).obj) = (∑ b, distOf v a b) * bits X := by
  rw [Raw.star_obj, ray_prod _ (fun _ => Raw.edge_allowed _ _), hv.prod]
  simp only [hv.edge, Finset.sum_mul]
lemma card_small_of_rate (d n : ℕ) (hd : 0 < d) (hn : 2 * d ≤ n) (X : Type) [Fintype X]
    (h : (Fintype.card X : ℝ) ≤ (2:ℝ) ^ ((2 * d : ℝ)⁻¹ * n)) : Nat.card X ≤ 2 ^ (n / d) := by
  rw [Nat.card_eq_fintype_card, ← Nat.cast_le (α := ℝ), Nat.cast_pow, Nat.cast_ofNat,
    ← Real.rpow_natCast]
  refine h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  rw [inv_mul_le_iff₀ (by positivity)]
  norm_cast
  rw [mul_assoc]
  have := Nat.div_add_mod n d
  have := Nat.mod_lt n hd
  omega
omit [Nonempty S] in
lemma Realizes.sum_mux (a : S)
    [Finite X] (L : Layout S X) [Fintype I] [Nonempty I]
    (U : I → X → ℂ) (hU : ∀ i, U i ≠ 0)
    (P : I → Prop) [DecidablePred P] (i : I)
    (h : ∀ j, P j →
     (Raw.of L _ (hU i)).obj = (Raw.of L _ (hU j)).obj) :
    Realizes ((Raw.of L _ (hU i)).prod (Raw.star a I)) L 0
      (fun x => ∑ j, if P j then U j x else 0) := by
  classical
  let := Fintype.ofFinite X
  have hex (j) : ∃ e : X ≃ X, L.Local L e ∧ (P j → ∀ x, U i x = U j (e x)) := by
    by_cases hj : P j
    · obtain ⟨e, hl, he⟩ := Raw.obj_eq.mp (h _ hj)
      exact ⟨e, hl, fun _ => he⟩
    exact ⟨Equiv.refl _, L.local_id, fun g => (hj g).elim⟩
  choose e hl he using hex
  refine (mux a _ hl (fun j => if P j then 1 else 0) (by intro; split <;> simp)).congr ?_
  intro x
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : P j
  · rw [Finset.sum_eq_single ((e j).symm x)]
    · simpa only [Equiv.apply_symm_apply, hj, ite_true, mul_one, eq_self_iff_true] using
        he j hj ((e j).symm x)
    · intro b _ hb
      apply if_neg
      intro hb'
      exact hb ((e j).injective (hb'.trans ((e j).apply_symm_apply x).symm))
    · simp
  · simp [hj]
public def summands [Finite X] (L : Layout S X) (T : I → X → ℂ) (hT : ∀ i, T i ≠ 0) :
    Basket S .strict I where
  letter i := (Raw.of L _ (hT i)).obj
  allowed _ := Obj.allowed_strict _
  weight _ := 1
  pos _ := one_pos
omit [Nonempty S] in
lemma Tx.ordinary_sum [Finite X] [Fintype I] [Nonempty I]
    (L : Layout S X) (T : I → X → ℂ) (hT : ∀ i, T i ≠ 0)
    (hs : ∑ i, T i ≠ 0) (a : S) :
    Tx (ray .strict (Raw.of L _ hs).obj)
      ((summands L T hT).traj * ray .strict (Raw.star a I).obj) := by
  classical
  intro p d hd
  refine ⟨0, ?_⟩
  have hpos : 0 < (2 * (d:ℝ))⁻¹ := by positivity
  filter_upwards [eventually_ge_atTop (2 * d), eventually_bits_types I hpos] with n hn hbits
  rw [zero_mul, ray_atN (Obj.allowed_strict _), ← Raw.power_obj]
  apply Play.singleton
  let r i := Raw.of L _ (hT i)
  let R (f : Fin n → I) := Raw.pi (fun j => r (f j))
  let U (f : Fin n → I) : (Fin n → X) → ℂ := (R f).val
  refine ⟨I → Fin (n + 1), inferInstance,
    (fun c x => ∑ f, if wordType f = c then U f x else 0),
    card_small_of_rate d n hd hn _ ((bits_le_iff _ _).mp hbits), fun c => ?_, ?_⟩
  · let f := Classical.epsilon (fun f => wordType f = c)
    refine ⟨(R f).prod (Raw.star a (Fin n → I)), ?_, Realizes.sum_mux a (L.pow n) U
      (fun g => (R g).ne_zero) (fun g => wordType g = c) f ?_⟩
    · rw [Raw.prod_obj, Traj.mul_atN, ray_atN (Obj.allowed_strict _), Raw.star_pow]
      refine Set.mul_mem_mul ?_ (Set.mem_singleton _)
      unfold R
      rw [Raw.pi_obj]
      apply (summands L T hT).menu_mono _ ((summands L T hT).word_mem Finset.univ f)
      simp [summands]
    · intro g hg
      have hf : wordType f = c := Classical.epsilon_spec (p := fun f => wordType f = c) ⟨g, hg⟩
      obtain ⟨e, he⟩ := perm_of_wordType_eq (hf.trans hg.symm)
      change (R f).obj = (R g).obj
      simp only [R, Raw.pi_obj]
      exact Fintype.prod_equiv e _ _ (fun j => by rw [he])
  · intro x
    change ∏ j, (∑ i, T i) (x j) = _
    simp only [Finset.sum_apply]
    rw [Finset.sum_comm]
    simp only [Fintype.sum_ite_eq]
    exact Fintype.prod_sum _
public def charge (v : Traj S m → ℝ) : ℝ :=
  ∑ b, distOf v (Classical.arbitrary S) b
lemma IsPrice.charge_nonneg (hv : IsPrice Tx v) : 0 ≤ charge v :=
  Finset.sum_nonneg (fun _ _ => hv.nonneg tx_compatible _)
section Strict
variable {w : Traj S .strict → ℝ}
open Classical in
public def valOf (w : Traj S .strict → ℝ) [Finite X] (L : Layout S X) (T : X → ℂ) : ℝ :=
  if h : T ≠ 0 then w (ray .strict (Raw.of L T h).obj) else 0
omit [Fintype S] [Nonempty S] in
lemma valOf_ne [Finite X] (L : Layout S X) {T : X → ℂ} (h : T ≠ 0) :
    valOf w L T = w (ray .strict (Raw.of L T h).obj) :=
  dif_pos h
omit [Fintype S] [Nonempty S] in
lemma valOf_raw (r : Raw S) :
    valOf w r.lay r.val = w (ray .strict r.obj) :=
  valOf_ne _ r.ne_zero
lemma IsPrice.sum_nonzero [Finite X] [Fintype I] [Nonempty I] (hw : IsPrice Tx w)
    (L : Layout S X) (T : I → X → ℂ) (hT : ∀ i, T i ≠ 0)
    (hs : ∑ i, T i ≠ 0) {p : ℝ}
    (h : ∀ i, valOf w L (T i) ≤ p) :
    valOf w L (∑ i, T i) ≤ p + charge w * bits I := by
  simp only [valOf_ne _ (hT _)] at h
  rw [valOf_ne _ hs]
  refine (hw.mono (.ordinary_sum L T hT hs (Classical.arbitrary _))).trans ?_
  rw [hw.mul, hw.star_price]
  refine add_le_add ((summands L T hT).price_le hw ?_ ?_) le_rfl
  · exact (hw.nonneg tx_compatible _).trans (h (Classical.arbitrary I))
  · intro i
    change _ ≤ 1 * p
    rw [one_mul]
    exact h i
lemma IsPrice.sum_val [Finite X] [Fintype I] (hw : IsPrice Tx w)
    (L : Layout S X) (T : I → X → ℂ) (hs : ∑ i, T i ≠ 0) {p e : ℝ}
    (hc : (Fintype.card I : ℝ) ≤ (2:ℝ) ^ e)
    (h : ∀ i, T i ≠ 0 → valOf w L (T i) ≤ p) :
    valOf w L (∑ i, T i) ≤ p + charge w * e := by
  classical
  let J := {i // T i ≠ 0}
  have eq : ∑ i : J, T i = ∑ i, T i :=
    Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
      (fun i hi => not_not.mp (fun g => hi ⟨⟨i, g⟩, rfl⟩)) (fun _ => rfl)
  rw [← eq] at hs ⊢
  have : Nonempty J := not_isEmpty_iff.mp (fun _ => hs (Fintype.sum_empty _))
  refine (hw.sum_nonzero L _ (fun i => i.property) hs
    (fun i => h i i.property)).trans (add_le_add_right ?_ _)
  refine mul_le_mul_of_nonneg_left ((bits_le_iff _ _).mpr ?_) hw.charge_nonneg
  exact (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans hc
omit [Fintype S] [Nonempty S] in
lemma IsPrice.val_res [Finite X] [Finite Y]
    {L : Layout S X} {T} {M : Layout S Y} {U}
    (hw : IsPrice Tx w) (hU : U ≠ 0) (h : L.Res T M U) :
    valOf w M U ≤ valOf w L T := by
  have hT : T ≠ 0 := by
    rintro rfl
    obtain ⟨F, _, he⟩ := h
    exact hU (funext (fun y => by simp [he]))
  rw [valOf_ne _ hU, valOf_ne _ hT]
  exact hw.mono (.ray_res (Obj.allowed_strict _) (Obj.allowed_strict _) h)
omit [Fintype S] [Nonempty S] in
lemma IsPrice.val_pow [Finite X] (hw : IsPrice Tx w)
    (L : Layout S X) {T : X → ℂ} (hT : T ≠ 0) (n : ℕ) :
    valOf w (L.pow n) (tpow T n) = n * valOf w L T :=
  (valOf_raw ((Raw.of L T hT).power n)).trans (by
    rw [Raw.power_obj, ray_pow (Obj.allowed_strict _), hw.pow, valOf_ne _ hT])
public def logPrice (hw : IsPrice Tx w) : LogPrice S where
  val := valOf w
  d := distOf w
  penalty := charge w
  penalty_nonneg := hw.charge_nonneg
  restriction := hw.val_res
  prod L M _ _ hT hU :=
    (valOf_raw ((Raw.of L _ hT).prod (Raw.of M _ hU))).trans (by
      rw [Raw.prod_obj, ray_mul (Obj.allowed_strict _) (Obj.allowed_strict _), hw.mul,
        valOf_ne _ hT, valOf_ne _ hU])
  pow := hw.val_pow
  wire a b X _ _ := (valOf_raw (Raw.edge a b X)).trans (hw.edge a b X)
  add L T U hT hU h := by
    let V (i : Bool) := if i then T else U
    have hv : ∀ i, V i ≠ 0 := by
      rintro (_|_)
      · exact hU
      · exact hT
    have he : ∑ i, V i = T + U := by simp [V]
    rw [← he] at h ⊢
    rw [← mul_one (charge _), ← bits_bool]
    apply hw.sum_nonzero L V hv h
    rintro (_|_)
    · exact le_max_right _ _
    · exact le_max_left _ _
end Strict
lemma IsPrice.wireLaws [PriceGeometry] (hv : IsPrice Tx v) : WireLaws (distOf v) := by
  cases m with
  | strict => exact PriceGeometry.laws (logPrice hv)
  | mod =>
    obtain ⟨w, hw, he⟩ := hv.extend_strict
    have eq : distOf v = distOf w := by
      funext a b
      dsimp only [distOf]
      rw [← he, lift_ray (Raw.edge_allowed a b)]
    rw [eq]
    exact PriceGeometry.laws (logPrice hw)
lemma closed_distOf (P : (Traj S m → ℝ) → Prop) (hP : IsClosed {v|P v}) :
    IsClosed {d | ∃ v, IsPrice Tx v ∧ P v ∧ distOf v = d} := by
  refine isClosed_of_closure_subset fun d hd => ?_
  let a := Classical.arbitrary S
  let g (d : Distance S) := ∑ b, d a b
  let R := g d + 1
  have ho : IsOpen {d' | g d' < R} :=
    isOpen_lt (continuous_finsetSum _ fun b _ => (continuous_apply b).comp
      (continuous_apply a)) continuous_const
  let K := {v | IsPrice Tx v ∧ v (ray m (Raw.star a (Fin 2)).obj) ≤ R} ∩ {v | P v}
  have hk : IsCompact K := (tx_compatible.isCompact_price (star_unit a) R).inter_right hP
  have hc : IsClosed (distOf '' K) := (hk.image (continuous_pi fun _ =>
    continuous_pi fun _ => continuous_apply _)).isClosed
  have hi : d ∈ distOf '' K := by
    refine closure_minimal ?_ hc (ho.inter_closure ⟨lt_add_one (g d), hd⟩)
    rintro _ ⟨h, v, hv, hp, rfl⟩
    refine ⟨v, ⟨⟨hv, ?_⟩, hp⟩, rfl⟩
    rw [hv.star_price, bits_fin_two, mul_one]
    exact le_of_lt h
  obtain ⟨v, ⟨⟨hv, _⟩, hp⟩, eq⟩ := hi
  exact ⟨v, hv, hp, eq⟩
section Geometry
variable [PriceGeometry]
lemma IsPrice.insert (hv : IsPrice Tx v) (a b : S) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ w, IsPrice Tx w ∧ (∀ x, w (Traj.map some x) = v x) ∧
      (distOf w).pull some = distOf v ∧ Between (distOf w) (some a) (some b) none t := by
  obtain ⟨w, hw, he, h⟩ := hv.site_extend some (fun x => x.getD a) (fun x => x.getD b)
    rfl rfl ht
  have eq : (distOf w).pull some = distOf v := by rw [← distOf_pull, funext he]
  refine ⟨w, hw, he, eq, ?_⟩
  have hd (x y) : distOf w x y ≤
      (1-t) * distOf v (x.getD a) (y.getD a) + t * distOf v (x.getD b) (y.getD b) := by
    apply (h _).trans
    rw [map_ray (Raw.edge_allowed x y), ← Raw.map_obj, Raw.map_edge,
      map_ray (Raw.edge_allowed x y), ← Raw.map_obj, Raw.map_edge]
    exact le_rfl
  have l := hd (some a) none
  have r := hd none (some b)
  simp only [Option.getD_some, Option.getD_none, hv.wireLaws.self, mul_zero,
    add_zero, zero_add] at l r
  have he' : distOf v a b = distOf w (some a) (some b) := congrFun (congrFun eq.symm a) b
  rw [he'] at l r
  have tri := hw.wireLaws.triangle (some a) none (some b)
  constructor <;> linarith only [l, r, tri]
public def wireFamily (m : Mode) : Family where
  good {S} _ _ d := ∃ v : Traj S m → ℝ, IsPrice Tx v ∧ distOf v = d
  closed S _ _ := by
    simpa only [true_and] using closed_distOf
      (fun _ : Traj S m → ℝ => True) isClosed_univ
  pull := by
    rintro _ _ _ _ _ _ _ ⟨v, hv, rfl⟩ f
    exact ⟨_, hv.comap f, distOf_pull f⟩
  smul := by
    rintro _ _ _ _ ⟨v, hv, rfl⟩ _ hs
    exact ⟨_, hv.scale hs.le, rfl⟩
  insert := by
    rintro _ _ _ _ ⟨v, hv, rfl⟩ a b _ ht
    obtain ⟨w, hw, _, he, hb⟩ := hv.insert a b ht
    exact ⟨_, ⟨w, hw, rfl⟩, he, hb⟩
  laws := by
    rintro _ _ _ _ ⟨v, hv, rfl⟩
    exact hv.wireLaws
public def pin (v : Traj S m → ℝ) : Constraint (wireFamily m) S where
  holds f d := ∃ w, IsPrice Tx w ∧ (∀ x, w (Traj.map f x) = v x) ∧ distOf w = d
  closed f := closed_distOf (fun w => ∀ x, w (Traj.map f x) = v x) (by
    rw [Set.ofPred_forall]
    exact isClosed_iInter (fun x => isClosed_eq (continuous_apply _) continuous_const))
  good := by
    rintro _ _ _ _ _ ⟨w, hw, _, rfl⟩
    exact ⟨w, hw, rfl⟩
  pull := by
    rintro _ _ _ _ _ _ _ f _ ⟨w, hw, he, rfl⟩
    exact ⟨_, hw.comap f, (fun x => by rw [Traj.map_map, he]), distOf_pull f⟩
  insert := by
    rintro _ _ _ _ _ ⟨w, hw, he, rfl⟩ a b _ ht
    obtain ⟨w', hw', he', hr, hb⟩ := hw.insert a b ht
    exact ⟨_, ⟨w', hw', (fun x => by rw [← Traj.map_map, he', he]), rfl⟩, hr, hb⟩
variable [MetricResults]
lemma IsPrice.extend_plane (hv : IsPrice Tx v) [Fintype S'] [Nonempty S']
    (f : S → S') (hf : Function.Injective f) (p : S' → Plane)
    {s : ℝ} (hs : 0 ≤ s) (hd : ∀ a b, distOf v a b ≤ s * dist (p (f a)) (p (f b))) :
    ∃ w, IsPrice Tx w ∧ (∀ x, w (Traj.map f x) = v x) ∧
      ∀ a b, distOf w a b ≤ s * dist (p a) (p b) := by
  have h : (pin v).holds id (distOf v) := ⟨v, hv, (fun x => by rw [Traj.map_id]), rfl⟩
  obtain ⟨_, ⟨w, hw, he, rfl⟩, _, hg⟩ := MetricResults.extend _ (pin v) h f hf p hs hd
  exact ⟨w, hw, he, hg⟩
end Geometry
public abbrev Raw.wires (W : Wires S') : Raw S' :=
  .pi fun i => .edge (W.src i) (W.dst i) (W.alphabet i)
lemma Raw.wires_allowed (W : Wires S') : (Raw.wires W).obj.Allowed m := by
  rw [Raw.wires, Raw.pi_obj]
  exact Obj.allowed_prod _ (fun _ => Raw.edge_allowed _ _)
lemma IsPrice.wires_map (hv : IsPrice Tx v) (W : Wires S') (f : S' → S) :
    v (ray m ((Raw.wires W).map f).obj) =
      ∑ i, distOf v (f (W.src i)) (f (W.dst i)) * bits (W.alphabet i) := by
  rw [Raw.map_obj, Raw.wires, Raw.pi_obj, map_prod]
  simp only [← Raw.map_obj, Raw.map_edge]
  rw [ray_prod _ (fun _ => Raw.edge_allowed _ _), hv.prod]
  simp only [hv.edge]
public def endpoints (W : Wires S') : Set S' :=
  Set.range W.src ∪ Set.range W.dst
lemma endpoints_finite (W : Wires S') : (endpoints W).Finite :=
  (Set.finite_range _).union (Set.finite_range _)
lemma src_mem (W : Wires S') (i) : W.src i ∈ endpoints W := .inl ⟨_, rfl⟩
lemma dst_mem (W : Wires S') (i) : W.dst i ∈ endpoints W := .inr ⟨_, rfl⟩
lemma finite_sites (A : Set Plane) (h : A.Finite) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (q : J → Plane) (r : Plane → J),
      Function.Injective q ∧ ∀ x ∈ A, q (r x) = x := by
  let D := insert (0 : Plane) A
  let q : D → Plane := Subtype.val
  have : Nonempty D := ⟨⟨_, Set.mem_insert _ _⟩⟩
  obtain ⟨r, hr⟩ := (Subtype.val_injective (p := (· ∈ D))).hasLeftInverse
  exact ⟨D, (h.insert 0).fintype, inferInstance, q, r, Subtype.val_injective,
    fun x hx => congrArg q (hr ⟨x, Set.mem_insert_of_mem _ hx⟩)⟩
variable [PriceGeometry] [MetricResults] {w : Traj S .strict → ℝ} {p : S → Plane}
variable {s : ℝ} (hw : IsPrice Tx w) (hp : Function.Injective p) (hs : 0 ≤ s)
  (hd : ∀ a b, distOf w a b ≤ s * dist (p a) (p b))
include hw hp hs hd
variable [Finite X] {L : Layout S X} {T : X → ℂ} {c : ℝ}
lemma IsPrice.val_supply (hT : T ≠ 0) (h : Supply (L.map p) T c) :
    valOf w L T ≤ s * c := by
  obtain ⟨W, hcost, hres⟩ := h
  obtain ⟨J, _, _, q, r, _, hr⟩ := finite_sites _ ((endpoints_finite W).union (Set.finite_range p))
  let f := r ∘ p
  have hf (x) : q (f x) = p x := hr _ (.inr ⟨_, rfl⟩)
  have hi : Function.Injective f :=
    fun _ _ g => hp (by rw [← hf, ← hf, g])
  obtain ⟨u, hu, he, hg⟩ := hw.extend_plane f hi q hs (by simp_rw [hf]; exact hd)
  have hx : Tx (ray .strict ((Raw.of L _ hT).map f).obj)
      (ray .strict ((Raw.wires W).map r).obj) := by
    apply Tx.ray_res (Obj.allowed_strict _) (Obj.allowed_strict _)
    have hk := hres.map r
    rw [← Layout.map_comp] at hk
    exact hk
  rw [valOf_ne _ hT, ← he, map_ray (Obj.allowed_strict _), ← Raw.map_obj]
  refine (hu.mono hx).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hcost hs))
  rw [hu.wires_map, Wires.cost, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((hg _ _).trans ?_) (bits_nonneg _)
  rw [hr _ (.inl (src_mem W i)), hr _ (.inl (dst_mem W i))]
theorem IsPrice.val_tp (hT : T ≠ 0) (h : TP (L.map p) T c) :
    valOf w L T ≤ s * c := by
  have step (ε : ℝ) (hε : 0 < ε) : valOf w L T ≤ s * (c+ε) + charge w * ε := by
    obtain ⟨n, ⟨I, _, U, hc, hU, he⟩, hn⟩ := ((h ε hε).and (eventually_gt_atTop 0)).exists
    have hne : ∑ i, U i ≠ 0 := he ▸ ((Raw.of L _ hT).power n).ne_zero
    rw [← mul_le_mul_iff_left₀ (Nat.cast_pos (α := ℝ) |>.mpr hn), mul_comm,
      ← hw.val_pow L hT, he, add_mul, mul_assoc, mul_assoc]
    refine hw.sum_val (L.pow n) U hne hc (fun i hi => hw.val_supply hp hs hd hi ?_)
    rw [Layout.pow, Layout.map_pi]
    exact hU i
  refine le_of_amortized (s + charge w) (fun k hk => ?_)
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  refine (mul_le_mul_of_nonneg_left (step _ (inv_pos.mpr hk')) hk'.le).trans ?_
  exact le_of_eq (by field_simp; ring)
end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Plane ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor TensorPrice
open Filter
theorem fence_plane {K} [Field K] [NumberField K] (H : Price K Plane)
    (h : ∀ {S} [Finite S] [Nonempty S] (f : S → Plane), FiniteObstruction K S (H.pull f)) :
    FiniteObstruction K Plane H := by
  intro X tX L v hn hv a ha δ hd fail
  obtain ⟨S, _, _, f, g, _, eg⟩ := Tropical.finite_sites _ L.finite_supp
  let M := L.map g
  have e : M.map f = L := by
    rw [← Layout.map_comp]
    exact (L.map_congr (g:=id) (fun x => eg x)).trans L.map_id
  apply h f M v hn hv a ha δ hd
  have eq : H.pull f (Raw.of M v).obj = H (Raw.of L v).obj := by rw [← e]; rfl
  filter_upwards [fail] with n h
  have en : (M.pow n).map f = L.pow n := by
    simp only [Layout.pow, Layout.map_pi, e]
  intro t
  obtain ⟨w, hw, g⟩ := h t
  refine ⟨w, hw, ?_⟩
  rw [eq]
  intro nz
  have mapnz : Obj.map f (Raw.of (M.pow n) (tpow v n - w)).obj ≠ 0 := by
    simpa using nz
  rw [← en] at g
  exact g mapnz
theorem height_of_fence (K : Subfield ℂ) [NumberField K]
    (H : Price K Plane) (p : Flat.Profile)
    (match_price : ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X) (v : X → K),
      p.ρ L (K.subtype ∘ v) = H.ρ (Raw.of L v).obj)
    (fence : FiniteObstruction K Plane H) : ThermalPrice.Height K p := by
  intro X tX ne L v hn hv a b δ hd ha fail
  have ice : ThermalPrice.ice p L (K.subtype ∘ v) = H (Raw.of L v).obj * Real.log 2 := by
    rw [ThermalPrice.ice, match_price, H.ρ_of (mt Raw.obj_zero.mp hn),
      Real.log_rpow (by norm_num)]
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let u (t : LocalIndex K) : ℝ := t.elim b a / Real.log 2
  have hu : tax u < 0 := by
    rw [tax_neg_iff]
    simp only [u, Option.elim, ← add_div, ← Finset.sum_div]
    exact div_neg_of_neg_of_pos ha hp
  apply fence L v hn hv u hu (δ / Real.log 2) (div_pos hd hp)
  filter_upwards [fail] with n h
  have cheap (e : (Fin n → X) → K)
      (he : p.ρ (L.pow n) (K.subtype ∘ (tpow v n - e)) ≤
        Real.exp (n * (ThermalPrice.ice p L (K.subtype ∘ v) - δ))) :
      AtMost H (Raw.of (L.pow n) (tpow v n - e)).obj
        (n * (H (Raw.of L v).obj - δ / Real.log 2)) := by
    intro nz
    rw [match_price, H.ρ_of nz, ice, Real.rpow_def_of_pos (by norm_num),
      mul_comm (Real.log 2), Real.exp_le_exp] at he
    apply le_of_mul_le_mul_right _ hp
    rwa [mul_assoc (n:ℝ), sub_mul, div_mul_cancel₀ δ hp.ne']
  have conv (t) : 2 ^ (n * u t) = Real.exp (n * t.elim b a) := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_left_comm, mul_comm (Real.log 2),
      div_mul_cancel₀ _ hp.ne']
  intro t
  cases t with
  | none =>
    obtain ⟨e, he, k, d, odd, sz, hi⟩ := h.2
    refine ⟨e, fun i => ⟨-k, ?_, d, odd, hi i⟩, cheap e he⟩
    apply (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)).mp
    rw [conv, Real.rpow_intCast]
    exact sz
  | some σ =>
    obtain ⟨e, he, sz⟩ := h.1 σ
    refine ⟨e, ?_, cheap e he⟩
    rw [LocalBound, conv]
    exact (ThermalPrice.eu_sq (σ ∘ e)).symm.trans_le
      (pow_le_pow_left₀ (ThermalPrice.eu_nonneg _) sz 2)
end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Existence ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
theorem HeightObstruction.of_estimates : TensorPrice.Laws → Cube.Amplification → HeightObstruction := by
  intro laws cube K _ _
  obtain ⟨H, metric, square, v, tight, conic, eq⟩ := cube K K.subtype
  exact ⟨v, tight, conic, height_of_fence K H v eq (fence_plane H
    (fun f => fence_square H metric square f))⟩
end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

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
lemma entry_le {z : GaussianInt} {k : ℕ} (h : ‖(GaussianInt.toComplex) z‖ ≤ B k) (i j : Bool) :
    |entry z i j| ≤ 2 ^ k := by
  have hr := (Complex.abs_re_le_norm _).trans h
  have hi := (Complex.abs_im_le_norm _).trans h
  rw [GaussianInt.re_toComplex, B] at hr
  rw [GaussianInt.im_toComplex, B] at hi
  cases i <;> cases j <;> simp only [entry, abs_neg] <;>
    [exact_mod_cast hr; exact_mod_cast hi; exact_mod_cast hi; exact_mod_cast hr]
lemma scaled_re {a b c d : GaussianInt} {a' b' c' d' : ℂ} {k : ℕ}
    (ha : 2 ^ k * a' = (GaussianInt.toComplex) a) (hb : 2 ^ k * b' = (GaussianInt.toComplex) b)
    (hc : 2 ^ k * c' = (GaussianInt.toComplex) c) (hd : 2 ^ k * d' = (GaussianInt.toComplex) d) :
    (a'*b'*c'*d').re = ∑ p, (2:ℝ) ^ (-((k * 4 : ℕ):ℤ)) * (entryProd a b c d p : ℝ) := by
  have eq : ((2 ^ (k * 4):ℝ):ℂ) * (a'*b'*c'*d') = (GaussianInt.toComplex) (a * b * c * d) := by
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

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic
open Tensor Tensor.WireGeometry TensorPrice Set Filter Topology
open scoped Classical unitInterval
variable {K S T : Type} [Field K]
public class Geometry (K : Type) [Field K] : Prop where
  wirelaws {S : Type} (p : Price K S) : WireLaws p.d
  compact {S : Type} (D : S → S → ℝ) :
    IsCompact {p : Price K S | ∀ a b, p.d a b ≤ D a b}
  stretch {S T : Type} [Finite S] [Nonempty S] [Finite T] [Nonempty T]
    (p : Price K S) (i : S → T) (f g : T → S)
    (hf : Function.LeftInverse f i) (hg : Function.LeftInverse g i)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ q : Price K T, q.pull i = p ∧
      ∀ x, q x ≤ (1-t) * p (Obj.map f x) + t * p (Obj.map g x)
lemma geometry [Laws] (e : K →+* ℂ) : Geometry K where
  wirelaws := Laws.wirelaws e
  compact := Laws.compact
  stretch := Laws.stretch
lemma pull_id (p : Price K S) : p.pull id = p := by
  apply Price.ext; intro _; rw [Price.pull_apply, Obj.map_id]
lemma dist_pull (p : Price K T) (f : S → T) :
    (p.pull f).d = Distance.pull p.d f :=
  funext fun a => funext fun b => Price.d_pull _ _ a b
lemma lift_obj {A : Type} [Nonempty A] (x : Obj K S) (e : A → S)
    (h : x.supp ⊆ range e) : ∃ y : Obj K A, Obj.map e y = x := by
  use Obj.map (Function.invFun e) x
  rw [Obj.map_map, Obj.map_congr (f := e ∘ Function.invFun e) (g := id)
      (fun _ hi => Function.invFun_eq (h hi)), Obj.map_id]
lemma finite_source [Nonempty S] (x : Obj K S) :
    ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (e : A → S) (y : Obj K A), Obj.map e y = x := by
  let a := Classical.arbitrary S
  let s := insert a x.supp
  have : Nonempty s := ⟨⟨a, mem_insert ..⟩⟩
  exact ⟨s, x.finite_supp.insert _, this, Subtype.val,
    lift_obj x _ (fun _ hi => ⟨⟨_, Or.inr hi⟩, rfl⟩)⟩
variable [Geometry K]
theorem proper [Nonempty S] : IsProperMap (Price.d : Price K S → Distance S) := by
  refine isProperMap_iff_ultrafilter_of_t2.mpr
    ⟨continuous_pi fun _ => continuous_pi fun _ => Price.continuous_d .., ?_⟩
  intro F d hd
  have lim (x : Obj K S) : ∃ r, Tendsto (fun p : Price K S => p x) F (𝓝 r) := by
    obtain ⟨A, _, _, e, y, rfl⟩ := finite_source x
    let P (p : Price K S) := p.pull e
    have bound : ∀ᶠ p in F, ∀ a b, (P p).d a b ≤ d (e a) (e b) + 1 := by
      refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
      unfold P; simp only [Price.d_pull]
      exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hd (e a)) (e b) (ge_mem_nhds (lt_add_one _))
    obtain ⟨q, _, h⟩ := (Geometry.compact (K := K) fun a b => d (e a) (e b) + 1)
      |>.ultrafilter_le_nhds (F.map P) (le_principal_iff.mpr bound)
    exact ⟨_, ((Price.continuous_eval y).tendsto q).comp (show Tendsto P F (𝓝 q) from h)⟩
  choose p hp using lim
  exact ⟨⟨p, Price.closed.mem_of_tendsto (tendsto_pi_nhds.mpr hp) (Eventually.of_forall Price.spec)⟩,
    tendsto_id'.mp (IsInducing.subtypeVal.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr hp))⟩
theorem stretch [Finite S] [Nonempty S] [Finite T] [Nonempty T]
    (p : Price K S) (i : S → T) (f g : T → S)
    (hf : Function.LeftInverse f i) (hg : Function.LeftInverse g i)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ q : Price K T, q.pull i = p ∧
      (∀ x, q x ≤ (1-t) * p (Obj.map f x) + t * p (Obj.map g x)) ∧
      ∀ z, Between q.d (i (f z)) (i (g z)) z t := by
  obtain ⟨q, eq, h⟩ := Geometry.stretch p i f g hf hg t ht
  refine ⟨q, eq, h, fun z => ?_⟩
  have d (x y) : q.d x y ≤ (1-t)*p.d (f x) (f y) + t*p.d (g x) (g y) := by
    rw [← Price.d_pull, ← Price.d_pull]
    exact h _
  have a := d (i (f z)) z
  have b := d z (i (g z))
  have e : q.d (i (f z)) (i (g z)) = p.d (f z) (g z) := by rw [← Price.d_pull, eq]
  rw [hf, hg, (Geometry.wirelaws p).self] at a b
  have c := (Geometry.wirelaws q).triangle (i (f z)) z (i (g z))
  unfold Between
  rw [e] at c ⊢
  constructor <;> linarith only [a, b, c]
theorem addSite [Finite S] [Nonempty S] (p : Price K S) (a b : S)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ q : Price K (Option S), q.pull some = p ∧ Between q.d (some a) (some b) none t :=
  let ⟨q, e, _, h⟩ := stretch p some (·.getD a) (·.getD b) (fun _ => rfl) (fun _ => rfl) ht
  ⟨q, e, h none⟩
public def family (K : Type) [Field K] [Geometry K] : Family where
  good {S} _ _ d := ∃ p : Price K S, p.d = d
  closed _ _ _ := proper.isClosed_range
  pull := by
    rintro _ _ _ _ _ _ _ ⟨p, rfl⟩ f; exact ⟨_, dist_pull p f⟩
  smul := by
    rintro _ _ _ _ ⟨p, rfl⟩ s hs; exact ⟨p.scale s hs.le, rfl⟩
  insert := by
    rintro _ _ _ _ ⟨p, rfl⟩ a b t ht
    obtain ⟨q, e, h⟩ := addSite p a b ht
    exact ⟨q.d, ⟨q, rfl⟩, by rw [← dist_pull, e], h⟩
  laws := by
    rintro _ _ _ _ ⟨p, rfl⟩; exact Geometry.wirelaws p
theorem plane [Finite S] [Nonempty S] (p : Price K S) (h : NonTree p.d) :
    ∃ q : Price K Plane, q.d = dist := by
  let := Fintype.ofFinite S
  let A := Finset Plane
  let site (s : A) : Option s → Plane := fun x => x.elim 0 Subtype.val
  let f (s : A) (x : Plane) : Option s := if hx : x ∈ s then some ⟨x, hx⟩ else none
  let d (s : A) (x y : Plane) := dist (site s (f s x)) (site s (f s y))
  have lim : Tendsto d atTop (𝓝 dist) := by
    refine tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun y =>
      tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_finset_mem_atTop x, eventually_finset_mem_atTop y]
      with s (hx : x ∈ s) (hy : y ∈ s)
    simp [d, f, site, hx, hy]
  apply proper.isClosed_range.mem_of_tendsto lim
  refine Eventually.of_forall fun s => ?_
  obtain ⟨q, e⟩ := (family K).plane ⟨p, rfl⟩ h (site s)
  exact ⟨q.pull (f s), by rw [dist_pull, e]; rfl⟩
lemma space_of_segments [MetricSpace S] (p : Price K S) (e : p.d = dist)
    (h : ∀ (a b : S) (t : I), ∃ c, Between dist a b c t) : CAT.Space S where
  segment a b t := by
    obtain ⟨c, hc⟩ := h a b t
    refine ⟨c, fun z => ?_⟩
    let f : Fin 4 → S := ![a, b, c, z]
    have g : (family K).good (fun i j => dist (f i) (f j)) :=
      ⟨p.pull f, by rw [dist_pull, e]; rfl⟩
    rw [dist_comm z c, dist_comm z a, dist_comm z b,
      mul_comm (1 - (t : ℝ)) (t : ℝ)]
    exact (family K).cat (x := 0) (y := 1) (o := 2) g t.2 hc 3
public inductive Term (S : Type)
| leaf (s : S)
| join (a b : Term S) (t : I)
open Term
public def Term.height : Term S → ℕ
  | .leaf _ => 0
  | .join a b _ => max a.height b.height + 1
public def request (K : Type) [Field K] : Term S → Set (Price K (Term S))
  | .leaf _ => univ
  | .join a b t => {q | Between q.d a b (join a b t) t}
omit [Geometry K] in
lemma closed_request (v : Term S) : IsClosed (request K v) := by
  cases v with
  | leaf => exact isClosed_univ
  | join a b t =>
    exact (isClosed_eq (Price.continuous_d ..)
        (continuous_const.mul (Price.continuous_d ..))).inter
      (isClosed_eq (Price.continuous_d ..) (continuous_const.mul (Price.continuous_d ..)))
private lemma extension [Finite S] [Nonempty S] (p : Price K S) (a b : S) (t : I)
    {M : ℝ} (hd : ∀ x y, p.d x y ≤ M) :
    ∃ q : Price K (Option S), (∀ x y, q.d x y ≤ M) ∧
      q.pull some = p ∧ Between q.d (some a) (some b) none t := by
  let f (x : Option S) := x.getD a
  let g (x : Option S) := x.getD b
  obtain ⟨q, eq, h, h'⟩ := stretch p some f g (fun _ => rfl) (fun _ => rfl) t.2
  refine ⟨q, fun x y => ?_, eq, h' none⟩
  calc
    _ ≤ (1-(t:ℝ)) * (p.pull f).d x y + t * (p.pull g).d x y := h _
    _ ≤ (1-(t:ℝ)) * M + t * M := by
      rw [Price.d_pull, Price.d_pull]
      exact add_le_add (mul_le_mul_of_nonneg_left (hd ..) (sub_nonneg.mpr t.2.2))
        (mul_le_mul_of_nonneg_left (hd ..) t.2.1)
    _ = M := by ring
private lemma finiteRequests [Finite S] [Nonempty S] (p : Price K S) {M : ℝ}
    (hd : ∀ x y, p.d x y ≤ M) (s : Finset (Term S)) :
    ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (q : Price K A) (f : Term S → A),
      (∀ x y, q.d x y ≤ M) ∧ q.pull (f ∘ leaf) = p ∧
      ∀ v ∈ s, q.pull f ∈ request K v := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hne
    · let f : Term S → S
        | .leaf i => i
        | _ => Classical.arbitrary S
      exact ⟨S, inferInstance, inferInstance, p, f, hd, pull_id p, by simp⟩
    obtain ⟨v, hv, hmax⟩ := s.exists_max_image Term.height hne
    obtain ⟨A, _, _, q, f, hq, he, req⟩ := ih _ (Finset.erase_ssubset hv)
    cases v with
    | leaf i =>
      refine ⟨A, inferInstance, inferInstance, q, f, hq, he, fun w hw => ?_⟩
      rcases eq_or_ne w (leaf i) with rfl|ne
      · trivial
      · exact req _ (Finset.mem_erase.mpr ⟨ne, hw⟩)
    | join a b t =>
      let v := join a b t
      obtain ⟨q', hq', e, bet⟩ := extension q (f a) (f b) t hq
      let g (u : Term S) := if u = v then none else some (f u)
      refine ⟨Option A, inferInstance, inferInstance, q', g, hq', ?_, ?_⟩
      · rw [show g ∘ leaf = some ∘ (f ∘ leaf) by ext; simp [g, v], Price.pull_comp, e, he]
      intro w hw
      cases w with
      | leaf => trivial
      | join x y z =>
        have lt : max x.height y.height + 1 ≤ v.height := hmax _ hw
        have hx : x ≠ v := ne_of_apply_ne Term.height (by omega)
        have hy : y ≠ v := ne_of_apply_ne Term.height (by omega)
        change Between (q'.pull g).d x y (join x y z) z
        simp only [Between, Price.d_pull, g, if_neg hx, if_neg hy]
        split
        · rename_i hh
          obtain ⟨rfl, rfl, rfl⟩ := Term.join.inj hh
          exact bet
        · rename_i hh
          have r : Between (q.pull f).d x y (join x y z) z :=
            req _ (Finset.mem_erase.mpr ⟨hh, hw⟩)
          simpa only [← e, Between, Price.d_pull] using r
lemma terms [Finite S] [Nonempty S] (p : Price K S) :
    ∃ q : Price K (Term S), q.pull leaf = p ∧ ∀ v, q ∈ request K v := by
  obtain ⟨M, hM⟩ := (finite_range (Function.uncurry p.d)).bddAbove
  have cmp := (Geometry.compact (fun _ _ => M)).inter_right
    (isClosed_eq (Price.continuous_pull Term.leaf) (continuous_const (y := p)))
  obtain ⟨r, ⟨-, hr⟩, h⟩ := cmp.inter_iInter_nonempty (request K) closed_request fun s => by
    obtain ⟨A, _, _, q, f, hq, he, req⟩ := finiteRequests p
      (fun x y => hM (mem_range_self (x, y))) s
    rw [Price.pull_comp] at he
    exact ⟨_, ⟨fun x y => (q.d_pull f x y).le.trans (hq ..), he⟩, mem_iInter₂.mpr req⟩
  exact ⟨r, hr, mem_iInter.mp h⟩
variable [Laws]
omit [Geometry K] in
private lemma pull_le (p : Price K T) (f g : S → T) (h : ∀ i, p.d (f i) (g i) = 0)
    (x : Obj K S) : p.pull f x ≤ p.pull g x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  simpa [h] using Laws.move p r (r.lay.finite_supp.toFinset) (by simp) f g
lemma pull_eq (p : Price K T) (f g : S → T) (h : ∀ i, p.d (f i) (g i) = 0) :
    p.pull f = p.pull g :=
  Price.ext fun x => (pull_le p f g h x).antisymm (pull_le _ _ _
    (fun i => ((Geometry.wirelaws p).comm ..).trans (h i)) _)
theorem realize [Finite S] [Nonempty S] (p : Price K S) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CAT.Space X)
      (p' : Price K X) (f : S → X), p'.d = dist ∧ p'.pull f = p := by
  obtain ⟨q, he, req⟩ := terms p
  let := (Geometry.wirelaws q).space
  let X := SeparationQuotient (Term S)
  let π : Term S → X := SeparationQuotient.mk
  choose g hg using (show Function.Surjective π from SeparationQuotient.surjective_mk)
  have iso (x y) : q.d x y = dist (π x) (π y) := rfl
  have e : (q.pull g).d = dist := by
    funext x y
    rw [Price.d_pull, iso, hg, hg]
  have sp : CAT.Space X := space_of_segments _ e fun x y t => by
    rw [← hg x, ← hg y]
    refine ⟨π (join (g x) (g y) t), req (join (g x) (g y) t)⟩
  refine ⟨X, inferInstance, sp, q.pull g, π ∘ leaf, e, ?_⟩
  rw [← Price.pull_comp, ← he]
  apply pull_eq
  intro i; rw [iso, Function.comp_apply, hg]; exact dist_self _
private lemma joint_finite [Finite S] [Finite T] [Nonempty T]
    (p : Price K T) (a b c : S → T) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hb : ∀ i, Between p.d (a i) (b i) (c i) t) (x : Obj K S) :
    p.pull c x ≤ (1-t)*p.pull a x + t*p.pull b x := by
  obtain ⟨q, rfl, h, h'⟩ := stretch p Sum.inl (Sum.elim id a) (Sum.elim id b)
    (fun _ => rfl) (fun _ => rfl) ht
  have laws := Geometry.wirelaws q
  have eq : q.pull (Sum.inl ∘ c) = q.pull Sum.inr := by
    apply pull_eq
    intro i
    have bet : Between q.d (.inl (a i)) (.inl (b i)) (.inl (c i)) t := by
      simpa only [Between, Price.d_pull] using hb i
    have bet' : Between q.d (.inl (a i)) (.inl (b i)) (.inr i) t := h' (.inr i)
    exact le_antisymm
      ((laws.convex _ _ _ _ _ _ _ ht bet bet').trans (by simp [laws.self]))
      (q.d_nonneg ..)
  rw [← Price.pull_comp, eq]
  specialize h (Obj.map Sum.inr x)
  rw [Obj.map_map, Obj.map_map] at h
  exact h
theorem joint (p : Price K T) (a b c : S → T) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hb : ∀ i, Between p.d (a i) (b i) (c i) t) (x : Obj K S) :
    p.pull c x ≤ (1-t)*p.pull a x + t*p.pull b x := by
  rcases isEmpty_or_nonempty S with he|hne
  · rw [Subsingleton.elim a c, Subsingleton.elim b c]
    exact le_of_eq (by ring)
  obtain ⟨A, _, _, e, y, rfl⟩ := finite_source x
  let f := Sum.elim (a ∘ e) (Sum.elim (b ∘ e) (c ∘ e))
  have h := joint_finite (p.pull f) Sum.inl (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr)
    ht (fun i => by simp only [Between, Price.d_pull]; exact hb (e i)) y
  simp only [Price.pull_apply, Obj.map_map] at h ⊢
  exact h
theorem chord [MetricSpace T] [CAT.Space T] (p : Price K T) (e : p.d = dist)
    (a b : S → T) (t : I) (x : Obj K S) :
    p.pull (fun i => CAT.chord (a i) (b i) t) x ≤
      (1-(t:ℝ))*p.pull a x + t*p.pull b x := by
  refine joint p a b _ t.2 (fun i => ?_) x
  rw [e]
  exact ⟨(dist_comm ..).trans (CAT.dist_chord_left ..), CAT.dist_chord_right ..⟩
end OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.NoFork ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Crossing
open OAI.NumberTheory.Transcendence
open Tensor WireGeometry
open Schanuel TensorPrice
variable {K S T : Type} [Field K]
lemma between (p : TensorPrice.Price K S) {x y z : S} {t : ℝ}
    (h : p.d x z ≤ t * p.d x y) (h' : p.d z y ≤ (1-t) * p.d x y) :
    Between p.d x y z t := by
  constructor <;> linarith only [PlacementMetric.triangle p x z y,h,h']
section
variable [Finite S]
omit [Finite S] in
lemma span [Finite T] (p : TensorPrice.Price K S)
    (i : S → T) (f g : T → S)
    (hf : Function.LeftInverse f i) (hg : Function.LeftInverse g i)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ q : TensorPrice.Price K T, q.pull i = p ∧
      (∀ x, q x ≤ (1-t) * p (Obj.map f x) + t * p (Obj.map g x)) ∧
      ∀ z, Between q.d (i (f z)) (i (g z)) z t := by
  obtain ⟨q, eq, h⟩ := stretch p i f g hf hg t ht
  refine ⟨q, eq, h, fun z => ?_⟩
  have d (x y) : q.d x y ≤ (1-t)*p.d (f x) (f y) + t*p.d (g x) (g y) := by
    rw [← TensorPrice.Price.d_pull, ← TensorPrice.Price.d_pull]
    exact h _
  have a := d (i (f z)) z
  have b := d z (i (g z))
  rw [hf,hg,PlacementMetric.d_self,mul_zero] at a b
  apply between <;> rw [← TensorPrice.Price.d_pull q i (f z) (g z),eq]
  · simpa only [zero_add] using a
  · simpa only [add_zero] using b
lemma shift (p : TensorPrice.Price K S) {x y z z' w w' : S} {h : ℝ} (hh : 0 < h)
    (hz : p.d x z + h + p.d z' y = p.d x y)
    (hw : p.d x w + h + p.d w' y = p.d x y)
    (ez : p.d z z' = h) (ew : p.d w w' = h) :
    2 * p.d z w ≤ p.d z' w + p.d z w' := by
  let c := (p.d z w' - p.d z' w)/2 / h
  have hc : c * h = (p.d z w' - p.d z' w)/2 := div_mul_cancel₀ _ hh.ne'
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let η := ε/2 / h
  have hη : 0 < η := by unfold η; positivity
  have eη : η * h = ε/2 := div_mul_cancel₀ _ hh.ne'
  obtain ⟨t,ht⟩ := exists_gt (max (2*|c|) (1/(2*η)))
  rw [max_lt_iff, div_lt_iff₀ (by positivity : 0 < 2*η)] at ht
  have t0 : 0 < t := lt_of_le_of_lt (by positivity) ht.1
  have ac : 2*c < t := by linarith only [ht.1, le_abs_self c]
  have bc : -(2*c) < t := by linarith only [ht.1, neg_le_abs c]
  have a : Real.sqrt (t^2+1^2+2*t*c) ≤ t+c+η := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith only [bc,t0,hη], by linarith only [ht.2, sq_nonneg (c+η)]⟩
  have b : Real.sqrt (t^2+1^2-2*t*c) ≤ t-c+η := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith only [ac,t0,hη], by linarith only [ht.2, sq_nonneg (-c+η)]⟩
  have le := crossing p x y z w t 1 (2*t*c) t0 zero_lt_one
    (by linarith only [mul_lt_mul_of_pos_left bc t0])
    (by linarith only [mul_lt_mul_of_pos_left ac t0]) z z' w w'
  unfold cost at le
  rw [ez,ew,PlacementMetric.d_self,PlacementMetric.d_self,p.d_symm y z',p.d_symm y w',p.d_symm w z'] at le
  rcases le_max_iff.mp le with l|l
  · rw [← hz] at l
    linarith only [l,hc,eη,mul_le_mul_of_nonneg_right a hh.le]
  · rw [← hw] at l
    linarith only [l,hc,eη,mul_le_mul_of_nonneg_right b hh.le]
public def Arm (p : TensorPrice.Price K S) (x y z : S) (a : ℝ) : Prop :=
  p.d x z + a = p.d x y ∧ p.d z y = a
omit [Finite S] in
lemma arm_pull (q : TensorPrice.Price K T) (f : S → T) (x y z : S) (a : ℝ) :
    Arm (q.pull f) x y z a ↔ Arm q (f x) (f y) (f z) a := by
  simp only [Arm,TensorPrice.Price.d_pull]
lemma advance (p : TensorPrice.Price K S) {x y z : S} {a h : ℝ}
    (ha : 0 ≤ a) (hh : 0 < h) (hz : Arm p x y z (a+h)) :
    ∃ q : TensorPrice.Price K (Option S), q.pull some = p ∧
      q.d (some z) none = h ∧ Arm q (some x) (some y) none a := by
  have hp : 0 < a+h := by positivity
  obtain ⟨q,rfl,_,b⟩ := span p some (·.getD z) (·.getD y)
    (fun _ => rfl) (fun _ => rfl) (t := h/(a+h))
    ⟨by positivity,(div_le_one hp).mpr (by linarith only [ha])⟩
  rw [arm_pull] at hz
  have k : Between q.d (some z) (some y) none (h/(a+h)) := b none
  rw [Between,hz.2,sub_mul,one_mul,div_mul_cancel₀ _ hp.ne', add_sub_cancel_right] at k
  refine ⟨q,rfl,k.1,?_,k.2⟩
  linarith only [hz.1,k.1,k.2,PlacementMetric.triangle q (some x) none (some y),
    PlacementMetric.triangle q (some x) (some z) none]
lemma walk {h : ℝ} (hh : 0 < h) (n i j : ℕ) (hn : i+j ≤ n)
    (p : TensorPrice.Price K S) {x y z w : S}
    (hz : Arm p x y z (i*h)) (hw : Arm p x y w (j*h)) :
    p.d z w ^ 2 ≤ ((i:ℝ)*h - j*h)^2 + ((i:ℝ)+j) * h^2 := by
  induction n using Nat.strong_induction_on generalizing i j S x y z w with
  | h n ih =>
    cases i
    · simp only [Nat.cast_zero,zero_mul,zero_sub,neg_sq,zero_add] at hz ⊢
      apply le_add_of_le_of_nonneg _ (by positivity)
      apply pow_le_pow_left₀ (p.d_nonneg ..)
      apply (PlacementMetric.triangle p z y w).trans
      rw [hz.2,p.d_symm,hw.2,zero_add]
    cases j
    · simp only [Nat.cast_zero,zero_mul,sub_zero,add_zero] at hw ⊢
      apply le_add_of_le_of_nonneg _ (by positivity)
      apply pow_le_pow_left₀ (p.d_nonneg ..)
      apply (PlacementMetric.triangle p z y w).trans
      rw [hz.2,p.d_symm,hw.2,add_zero]
    rename_i i j
    have hz₀ := hz
    rw [Nat.cast_succ,add_mul,one_mul] at hz₀
    obtain ⟨p',rfl,ez,hz'⟩ := advance p (by positivity) hh hz₀
    rw [arm_pull] at hw hz
    have hw₀ := hw
    rw [Nat.cast_succ,add_mul,one_mul] at hw₀
    obtain ⟨q,rfl,ew,hw'⟩ := advance p' (by positivity) hh hw₀
    rw [TensorPrice.Price.d_pull] at ez
    rw [arm_pull] at hw hz hz'
    rw [TensorPrice.Price.d_pull,TensorPrice.Price.d_pull]
    have a := ih (n-1) (by omega) i (j+1) (by omega) q hz' hw
    have b := ih (n-1) (by omega) (i+1) j (by omega) q hz hw'
    have s := shift q (x := some (some x)) (y := some (some y)) hh (ez := ez) (ew := ew)
      (by rw [hz'.2, ← hz.1,Nat.cast_succ]; ring)
      (by rw [hw'.2, ← hw.1,Nat.cast_succ]; ring)
    have avg {x y z : ℝ} (hz : 0 ≤ z) (h : 2*z ≤ x+y) :
        z^2 ≤ (x^2 + y^2)/2 := by
      linarith only [pow_le_pow_left₀ (by positivity) h 2, sq_nonneg (x-y)]
    refine ((avg (q.d_nonneg ..) s).trans (div_le_div_of_nonneg_right
      (add_le_add a b) (by norm_num))).trans_eq ?_
    push_cast
    ring
lemma noFork (p : TensorPrice.Price K S) {x y z w : S} {t : ℝ}
    (hz : Between p.d x y z t) (hw : Between p.d x y w t) :
    p.d z w = 0 := by
  by_contra g
  have pos := lt_of_le_of_ne (p.d_nonneg ..) (Ne.symm g)
  have hp : 0 < p.d z y := by
    have a := PlacementMetric.triangle p z y w
    rw [p.d_symm y w,hw.2,← hz.2] at a
    linarith only [pos,a]
  obtain ⟨n,hn⟩ := exists_nat_gt (2 * p.d z y ^ 2 / p.d z w ^ 2)
  have hn0 : 0 < (n:ℝ) := lt_trans (by positivity) hn
  rw [div_lt_iff₀ (by positivity)] at hn
  let h := p.d z y / n
  have e : n * h = p.d z y := mul_div_cancel₀ _ hn0.ne'
  have a : Arm p x y z (n*h) :=
    ⟨by rw [e,hz.1,hz.2]; ring,e.symm⟩
  have b : Arm p x y w (n*h) :=
    ⟨by rw [e,hw.1,hz.2]; ring, by rw [e,hw.2,hz.2]⟩
  have l := mul_le_mul_of_nonneg_left
    (walk (show 0 < h from div_pos hp hn0) (n+n) n n le_rfl p a b) hn0.le
  rw [← e] at hn
  linarith only [hn,l]
end
open Set
private lemma joint_finite [Finite S] [Finite T]
    (p : TensorPrice.Price K T) (a b c : S → T) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hb : ∀ i, Between p.d (a i) (b i) (c i) t) (x : Obj K S) :
    p.pull c x ≤ (1-t)*p.pull a x + t*p.pull b x := by
  obtain ⟨q, rfl, h, h'⟩ := span p Sum.inl (Sum.elim id a) (Sum.elim id b)
    (fun _ => rfl) (fun _ => rfl) ht
  have eq : q.pull (Sum.inl ∘ c) = q.pull Sum.inr := by
    apply PlacementMetric.pull_eq
    intro i
    have bet : Between q.d (.inl (a i)) (.inl (b i)) (.inl (c i)) t := by
      simpa only [Between, TensorPrice.Price.d_pull] using hb i
    have bet' : Between q.d (.inl (a i)) (.inl (b i)) (.inr i) t := h' (.inr i)
    exact noFork q bet bet'
  rw [← TensorPrice.Price.pull_comp, eq]
  specialize h (Obj.map Sum.inr x)
  rw [Obj.map_map, Obj.map_map] at h
  exact h
theorem joint (p : TensorPrice.Price K T) (a b c : S → T) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hb : ∀ i, Between p.d (a i) (b i) (c i) t) (x : Obj K S) :
    p.pull c x ≤ (1-t)*p.pull a x + t*p.pull b x := by
  rcases isEmpty_or_nonempty S with he|hne
  · rw [Subsingleton.elim a c, Subsingleton.elim b c]
    exact le_of_eq (by ring)
  obtain ⟨A, _, _, e, y, rfl⟩ := Cube.Geodesic.finite_source x
  let f := Sum.elim (a ∘ e) (Sum.elim (b ∘ e) (c ∘ e))
  have h := joint_finite (p.pull f) Sum.inl (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr)
    ht (fun i => by simp only [Between, TensorPrice.Price.d_pull]; exact hb (e i)) y
  simp only [TensorPrice.Price.pull_apply, Obj.map_map] at h ⊢
  exact h
theorem wires (p : TensorPrice.Price K S) : WireLaws p.d where
  self := PlacementMetric.d_self p
  comm := p.d_symm
  triangle := PlacementMetric.triangle p
  convex a b z a' b' z' t ht hz hz' := by
    have d (x y : S) : p.d x y = (p.pull (cond · x y)).d true false := by
      rw [TensorPrice.Price.d_pull]; rfl
    rw [d z z',d a a',d b b']
    exact joint p _ _ _ ht (fun i => by cases i; exact hz'; exact hz) _
  crossing x y z w t u δ ht hu hl hr a a' m m' := by
    have h := crossing (p.pull ![x,y,z,w,a,a',m,m']) 0 1 2 3 t u δ ht hu hl hr 4 5 6 7
    simp only [cost,TensorPrice.Price.d_pull] at h
    exact h
theorem geometry (K : Type) [Field K] : Cube.Geodesic.Geometry K where
  wirelaws := wires
  compact := TensorPrice.Price.compact
  stretch := stretch
end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Crossing
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Hull ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Crossing
open OAI.NumberTheory.Transcendence
open Tensor WireGeometry
open Schanuel TensorPrice CAT
open Filter Topology
open scoped Classical
variable {K S T I J : Type} [Field K]
lemma tendsto_move {A : I → Type} (p : ∀ i, TensorPrice.Price K (A i))
    (x : Obj K S) {l : Filter I} (f g : ∀ i, S → A i) {b : ℝ}
    (h : Tendsto (fun i => (p i).pull (f i) x) l (𝓝 b))
    (hg : ∀ s, Tendsto (fun i => (p i).d (f i s) (g i s)) l (𝓝 0)) :
    Tendsto (fun i => (p i).pull (g i) x) l (𝓝 b) := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  let t := r.lay.finite_supp.toFinset
  have u : Tendsto (fun i => (∑ s ∈ t, (p i).d (f i s) (g i s)) * bits r.X) l (𝓝 0) := by
    simpa using (tendsto_finsetSum t (fun s _ => hg s)).mul_const (bits r.X)
  refine h.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (.of_forall fun i => ?_) u)
  rw [Real.dist_eq,abs_sub_le_iff]
  have k := (p i).move r t (by simp [t])
  refine ⟨sub_le_iff_le_add'.mpr (k _ _), sub_le_iff_le_add'.mpr ((k _ (f i)).trans_eq ?_)⟩
  simp only [TensorPrice.Price.pull_apply,(p i).d_symm]
lemma tendsto_place (p : TensorPrice.Price K T) (x : Obj K S) {l : Filter I}
    (f : I → S → T) (g : S → T)
    (hg : ∀ s, Tendsto (fun i => p.d (f i s) (g s)) l (𝓝 0)) :
    Tendsto (fun i => p.pull (f i) x) l (𝓝 (p.pull g x)) :=
  tendsto_move (fun _ => p) x (fun _ => g) f tendsto_const_nhds
    (fun s => (hg s).congr (fun _ => p.d_symm ..))
lemma systemLimit (u : Ultrafilter I) {A : I → Type}
    (p : ∀ i, TensorPrice.Price K (A i)) (f : ∀ i, S → A i)
    (d : S → S → ℝ)
    (h : ∀ a b, Tendsto (fun i => (p i).d (f i a) (f i b)) u (𝓝 (d a b))) :
    ∃ q : TensorPrice.Price K S, q.d = d ∧
      ∀ {J : Type} (x : Obj K J) (g : J → S) (k : ∀ i, J → A i),
        (∀ j, Tendsto (fun i => (p i).d (f i (g j)) (k i j)) u (𝓝 0)) →
        Tendsto (fun i => (p i).pull (k i) x) u (𝓝 (q.pull g x)) := by
  simp_rw [← TensorPrice.Price.d_pull] at h
  obtain ⟨q,tq⟩ := TensorPrice.Price.ultralimit (fun a b => d a b + 1)
    (fun i => (p i).pull (f i)) u (fun a b => h a b (ge_mem_nhds (lt_add_one _)))
  refine ⟨q,funext fun a => funext fun b => ?_,?_⟩
  · exact tendsto_nhds_unique (((TensorPrice.Price.continuous_d a b).tendsto q).comp tq) (h a b)
  · intro J x g k hk
    refine tendsto_move p x (fun i => f i ∘ g) _ ?_ hk
    simp_rw [TensorPrice.Price.pull_comp]
    exact ((TensorPrice.Price.continuous_eval (Obj.map g x)).tendsto q).comp tq
lemma extendDense [MetricSpace T] (p : TensorPrice.Price K S) (e : S → T)
    (he : DenseRange e) (hd : ∀ a b, dist (e a) (e b) = p.d a b) :
    ∃ q : TensorPrice.Price K T, q.d = dist ∧ q.pull e = p := by
  have (a : T) : ∃ f : ℕ → S, Tendsto (fun n => e (f n)) (hyperfilter ℕ) (𝓝 a) := by
    obtain ⟨g,hg,t⟩ := mem_closure_iff_seq_limit.mp (he a)
    choose f eq using hg
    rw [← funext eq] at t
    exact ⟨f,t.mono_left Nat.hyperfilter_le_atTop⟩
  choose f h using this
  obtain ⟨q,d,tq⟩ := systemLimit (hyperfilter ℕ) (fun _ => p)
    (fun n a => f a n) dist (fun a b => by simp_rw [← hd]; exact (h a).dist (h b))
  refine ⟨q,d,TensorPrice.Price.ext fun x => ?_⟩
  refine tendsto_nhds_unique (tq x e (fun _ => id) (fun j => ?_)) ?_
  · simp_rw [← hd]
    exact tendsto_iff_dist_tendsto_zero.mp (h (e j))
  · simpa only [TensorPrice.Price.pull_apply,Obj.map_id] using tendsto_const_nhds
lemma ul (u : Ultrafilter I) {A : I → Type} [∀ i, MetricSpace (A i)]
    (o : ∀ i, A i) (p : ∀ i, TensorPrice.Price K (A i))
    (hd : ∀ i, (p i).d = dist) :
    ∃ q : TensorPrice.Price K (UL u o), q.d = dist ∧
      ∀ {J : Type} (x : Obj K J) (k : ∀ i, J → A i) (g : J → UL u o),
        (∀ j, UL.Lim (fun i => k i j) (g j)) →
        Tendsto (fun i => (p i).pull (k i) x) u (𝓝 (q.pull g x)) := by
  obtain ⟨q,d,tq⟩ := systemLimit u p (fun i (a : UL u o) => a.rep i) dist
    (fun a b => by simp_rw [hd]; exact a.lim_rep.dist b.lim_rep)
  exact ⟨q,d, fun x k g h => tq x g k
    (fun j => by simp_rw [hd]; simpa using (g j).lim_rep.dist (h j))⟩
local instance _inst_geom (K : Type) [Field K] : Transcendence.Schanuel.Cube.Geodesic.Geometry K := geometry K
private lemma finiteHull [Finite S] [Nonempty S] (p : TensorPrice.Price K S) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CAT.Space X)
      (p' : TensorPrice.Price K X) (f : S → X), p'.d = dist ∧ p'.pull f = p := by
  obtain ⟨q,he,h⟩ := Cube.Geodesic.terms p
  obtain ⟨X,_,f,r,d,surj,rfl⟩ := PlacementMetric.separate q
  have b : CAT.Space X := Cube.Geodesic.space_of_segments r d (by
    intro x y t
    obtain ⟨x,rfl⟩ := surj x
    obtain ⟨y,rfl⟩ := surj y
    refine ⟨f (.join x y t),?_⟩
    have k : Between (r.pull f).d x y (.join x y t) t := h (.join x y t)
    simpa only [Between,TensorPrice.Price.d_pull,d] using k)
  exact ⟨X,_,b,r,f ∘ Cube.Geodesic.Term.leaf,d, by rw [TensorPrice.Price.pull_comp,he]⟩
private lemma approximate [Nonempty S] (p : TensorPrice.Price K S) (s : Finset S) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CAT.Space X)
      (p' : TensorPrice.Price K X) (f : S → X), p'.d = dist ∧
      ∀ x : Obj K S, x.supp ⊆ s → p'.pull f x = p x := by
  let i : Option s → S := fun a => a.elim Classical.ofNonempty Subtype.val
  let g : S → Option s := fun a => if h : a ∈ s then some ⟨a,h⟩ else none
  have h : Set.EqOn (i ∘ g) id s := fun _ ha => by simp [i,g,Finset.mem_coe.mp ha]
  obtain ⟨X,_,_,r,f,d,e⟩ := finiteHull (p.pull i)
  refine ⟨X,_,inferInstance,r,f ∘ g,d, fun x hx => ?_⟩
  rw [TensorPrice.Price.pull_comp,e,← TensorPrice.Price.pull_comp,TensorPrice.Price.pull_apply,
    Obj.map_congr (h.mono hx),Obj.map_id]
theorem hull (p : TensorPrice.Price K S) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteSpace X) (_ : CAT.Space X)
      (r : TensorPrice.Price K X) (f : S → X), r.d = dist ∧ r.pull f = p := by
  cases isEmpty_or_nonempty S
  · refine ⟨Empty,inferInstance,inferInstance,⟨by simp⟩,0,isEmptyElim,funext fun a => isEmptyElim a,?_⟩
    exact TensorPrice.Price.ext fun x => (p.empty_sites x).symm
  let l : Filter (Finset S × ℕ) := atTop ×ˢ atTop
  let u := Ultrafilter.of l
  have hu : (u : Filter _) ≤ l := Ultrafilter.of_le l
  have : UL.Free u := ⟨Prod.snd,tendsto_snd.mono_left hu⟩
  choose X met cat r f d e using fun i : Finset S × ℕ => approximate p i.1
  have ev (x) : Tendsto (fun i => (r i).pull (f i) x) u (𝓝 (p x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_fst.mono_left hu).eventually
      (eventually_ge_atTop x.finite_supp.toFinset)] with i hi
    exact (e i x ((by simp : x.supp ⊆ (↑x.finite_supp.toFinset : Set S)).trans hi)).symm
  have near (a b) : UL.Near u (fun i => f i a) (fun i => f i b) := by
    apply UL.Near.of_tendsto (a := p.d a b)
    simp_rw [← d,← TensorPrice.Price.d_pull]
    exact ev _
  let o : S := Classical.ofNonempty
  obtain ⟨q,hq,tq⟩ := ul u (fun i => f i o) r d
  refine ⟨_,inferInstance,inferInstance,inferInstance,q,fun a => (near a o).pt,hq,TensorPrice.Price.ext fun x => ?_⟩
  exact tendsto_nhds_unique (tq x f _ (fun a => (near a o).lim_pt)) (ev x)
end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Crossing
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Convexity ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open OAI.NumberTheory.Transcendence
open Tensor WireGeometry
open Schanuel TensorPrice
open Filter Topology
open scoped Classical
variable {K F S T I : Type} [Field K] [Field F]
public def back (σ : K →+* F) (p : TensorPrice.Price F S) : Rates K S :=
  ⟨fun x => p (Obj.base σ x), (Full.rates p).base σ⟩
lemma back_obj (σ : K →+* F) (p : TensorPrice.Price F S) (x : Obj K S) :
    back σ p x = p (Obj.base σ x) := rfl
lemma back_place (σ : K →+* F) (p : TensorPrice.Price F S) (f : T → S) (x : Obj K T) :
    back σ p (Obj.map f x) = back σ (p.pull f) x := by
  rw [back_obj,back_obj,TensorPrice.Price.pull_apply,Obj.map_base]
lemma back_d (σ : K →+* F) (p : TensorPrice.Price F S) :
    (back σ p).d = p.d := by
  funext a b; rw [Rates.d,back_obj,← Raw.base_obj,Raw.base_edge]; rfl
lemma back_dist (σ : K →+* F) [MetricSpace S] (p : TensorPrice.Price F S) (e : p.d = dist)
    (f : T → S) (a b : T) :
    dist (f a) (f b) = (back σ (p.pull f)).d a b := by rw [back_d,TensorPrice.Price.d_pull,e]
lemma Rates.back (p : Rates K S) :
    ∃ (E : Type) (_ : Field E) (σ : K →+* E) (q : TensorPrice.Price E S),
      p = TensorRate.back σ q := by
  obtain ⟨E,_,σ,_,_,q,h⟩ := p.big
  exact ⟨E,_,σ,q,Subtype.ext (funext fun x => (h x).symm)⟩
lemma service [ModularLaws] (K : Type) [Field K] (m : Prop) :
    ∃ (E : Type) (_ : Field E) (σ : K →+* E),
      (∀ {S : Type} (p : Rates K S), (m → IsModRates p) →
        ∃ q : TensorPrice.Price E S, p = back σ q) ∧
      (∀ {S : Type} (q : TensorPrice.Price E S), m → IsModRates (back σ q)) := by
  by_cases hm : m
  · refine ⟨K,_,RingHom.id _, ?_,?_⟩
    · intro S p h
      have a := (ModularLaws.system _).mpr (h hm)
      refine ⟨⟨_,a⟩,Subtype.ext (funext fun x => ?_)⟩
      exact congrArg (fun y => p y) (base_id x).symm
    · intro S q _
      rw [← ModularLaws.system]
      exact price_id ⟨q,fun _ => rfl⟩
  · obtain ⟨E,_,σ,nf,_⟩ := exists_big K
    refine ⟨E,_,σ,?_,fun _ e => (hm e).elim⟩
    intro S p _
    obtain ⟨q,g⟩ := p.2.lift σ nf
    exact ⟨q,Subtype.ext (funext fun x => (g x).symm)⟩
lemma serve [ModularLaws] (p : Rates K S) :
    ∃ (E : Type) (_ : Field E) (σ : K →+* E) (q : TensorPrice.Price E S),
      p = back σ q ∧
      (∀ {T : Type} (r : TensorPrice.Price E T), IsModRates p → IsModRates (back σ r)) := by
  obtain ⟨E,_,σ,g,h⟩ := service K (IsModRates p)
  obtain ⟨q,e⟩ := g p id
  exact ⟨E,_,σ,q,e,h⟩
theorem priceHull : PriceHull where
  hull := Crossing.hull
  joint p x f g h _ ht a b := Crossing.joint p f g h ht (fun i => Crossing.between p (a i) (b i)) x
theorem jointConvexity [PriceHull] : JointConvexity := by
  intro K S T _ p x f g h t ht a b
  obtain ⟨E,_,σ,q,rfl⟩ := p.back
  rw [back_d] at a b
  simp only [back_obj,← Obj.map_base]
  exact PriceHull.joint q _ f g h t ht a b
local instance _inst_cgeom (K : Type) [Field K] : Transcendence.Schanuel.Cube.Geodesic.Geometry K := Crossing.geometry K
lemma cn (p : TensorPrice.Price K S) (a b c z : S) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hac : p.d a c ≤ t*p.d a b) (hbc : p.d b c ≤ (1-t)*p.d a b) :
    p.d z c ^ 2 ≤ (1-t)*p.d z a^2 + t*p.d z b^2 - t*(1-t)*p.d a b^2 := by
  let f : Fin 4 → S := ![a,b,c,z]
  have g : (Cube.Geodesic.family K).good (fun i j => p.d (f i) (f j)) :=
    ⟨p.pull f,Cube.Geodesic.dist_pull p f⟩
  rw [p.d_symm z c,p.d_symm z a,p.d_symm z b]
  exact (Cube.Geodesic.family K).cat (x := 0) (y := 1) (o := 2) g ht
    (Crossing.between p hac (by rwa [p.d_symm])) 3
theorem spatialCAT : SpatialCAT where
  cn p a b c z _ ht h k := by
    obtain ⟨_,_,_,q,rfl⟩ := p.back
    rw [back_d] at h k ⊢
    exact TensorRate.cn q a b c z ht h k
  space p e h := by
    obtain ⟨_,_,_,q,rfl⟩ := p.back
    rw [back_d] at e
    rw [← e] at h
    apply Cube.Geodesic.space_of_segments q e
    intro a b t
    rw [← e]
    obtain ⟨c,hac,hbc⟩ := h a b t t.2
    exact ⟨c,Crossing.between q hac (by rwa [q.d_symm])⟩
theorem spatialExtension [ModularLaws] [PriceHull] : SpatialExtension := by
  intro K S _ p
  obtain ⟨_,_,σ,q,rfl,h⟩ := serve p
  obtain ⟨T,_,_,_,r,f,d,rfl⟩ := PriceHull.hull q
  exact ⟨T,_,inferInstance,inferInstance,back σ r,f,(back_d ..).trans d,
    back_dist _ _ d f, back_place σ r f, h r⟩
open CAT in
theorem spatialStability [ModularLaws] : SpatialStability where
  pull p f := by
    obtain ⟨_,_,σ,q,rfl,h⟩ := serve p
    exact ⟨back σ (q.pull f),fun x => (back_place ..).symm,h _⟩
  separate p := by
    obtain ⟨_,_,σ,q,rfl,h⟩ := serve p
    obtain ⟨T,_,f,r,d,surj,rfl⟩ := PlacementMetric.separate q
    exact ⟨T,_,back σ r,f,(back_d ..).trans d,surj,
      back_dist _ _ d f, back_place σ r f,h _⟩
  scale p r hr := by
    obtain ⟨_,_,σ,q,rfl,h⟩ := serve p
    exact ⟨back σ (q.scale r hr),fun _ => rfl,fun _ _ => rfl,h _⟩
  completion p e de d := by
    obtain ⟨_,_,σ,q,rfl,h⟩ := serve p
    rw [back_d] at d
    obtain ⟨r,dr,rfl⟩ := Crossing.extendDense q e de d
    refine ⟨back σ r,(back_d ..).trans dr,h _,back_place σ r e,?_⟩
    intro I J x l f g hg
    simp only [back_obj,← Obj.map_base,TensorPrice.Price.pull_apply,Obj.map_map]
    exact Crossing.tendsto_place r (Obj.base σ x) (fun i => e ∘ f i) g
      (fun j => by rw [dr]; exact tendsto_iff_dist_tendsto_zero.mp (hg j))
  ultralimit {K I} _ u S _ o p hp := by
    obtain ⟨_,_,σ,g,h⟩ := service K (∀ i, IsModRates (p i))
    choose q eq using fun i => g (p i) (fun m => m i)
    obtain ⟨r,d,t⟩ := Crossing.ul u o q (fun i => by rw [← back_d σ,← eq,hp])
    let e (x : NearCenter u o) := UL.Near.pt x.prop
    have lim (x) : UL.Lim x.val (e x) := UL.Near.lim_pt x.prop
    refine ⟨_,inferInstance,e,back σ r,(back_d ..).trans d,h _,?_,
      fun a b => (lim a).dist (lim b),?_⟩
    · intro a
      obtain ⟨x,hx,g⟩ := UL.exists_lim a
      exact ⟨⟨x,hx⟩,g⟩
    · intro J x f
      simp only [eq,back_obj,← Obj.map_base]
      exact t (Obj.base σ x) (fun i j => (f j).val i) _ (fun j => lim (f j))
lemma widen [Finite S] (p : TensorPrice.Price K S) (a b : S) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ q : TensorPrice.Price K (Option S), q.pull some = p ∧
      Between q.d (some a) (some b) none t ∧ q.width id = p.width id := by
  obtain ⟨q,rfl,h,k⟩ := Crossing.span p some (·.getD a) (·.getD b)
    (fun _ => rfl) (fun _ => rfl) ht
  refine ⟨q,rfl,k none,le_antisymm ?_ ?_⟩
  · refine (h _).trans ?_
    let z := q.pull some
    change (1-t)*(z.pull (Option.getD · a)).width id + t*(z.pull (Option.getD · b)).width id ≤ z.width id
    rw [z.width_pull,z.width_pull]
    have bound (f : Option S → S) : z.width f ≤ z.width id := z.width_mono (by simp)
    refine (add_le_add (mul_le_mul_of_nonneg_left (bound _) (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left (bound _) ht.1)).trans_eq ?_
    ring
  · rw [TensorPrice.Price.width_pull]; exact q.width_mono (by simp)
theorem segmentInsertion [ModularLaws] : SegmentInsertion := by
  intro K S _ _ _ φ m a b t ht
  obtain ⟨p,w,e⟩ := (ModularLaws.normalized φ).mp m
  obtain ⟨q,rfl,g,wq⟩ := widen p a b ht
  let ψ : Point K (Option S) := ⟨q.ρ,Full.isPoint q (wq.trans w)⟩
  have d : ψ.d = q.d := funext fun a => funext fun b => Full.log q _
  have d' : φ.d a b = q.d (some a) (some b) := by
    rw [Point.d,← e,Full.log,← TensorPrice.Price.d_pull]; rfl
  refine ⟨ψ,(ModularLaws.normalized ψ).mpr ⟨q,wq.trans w,fun _ => rfl⟩,?_,?_⟩
  · intro x
    rw [← e]
    change q.ρ _ = _
    simp [TensorPrice.Price.ρ]
  · rw [d,d',q.d_symm (some b)]
    exact g
theorem scalingLaws [ModularLaws] : ScalingLaws where
  nonneg p _ := by obtain ⟨_,_,_,q,rfl⟩ := p.back; exact q.nonneg _
  zero p := by obtain ⟨_,_,_,q,rfl⟩ := p.back; rw [back_obj,map_zero,q.zero]
  mul p x y hx hy := by
    obtain ⟨_,_,σ,q,rfl⟩ := p.back
    rw [back_obj,map_mul]
    exact q.mul (base_ne σ hx) (base_ne σ hy)
  res p _ _ h := by obtain ⟨_,_,σ,q,rfl⟩ := p.back; exact q.res (h.base σ)
  pure p _ L t h := by
    obtain ⟨_,_,σ,q,rfl⟩ := p.back
    exact q.pure_cost (Raw.of L (σ ∘ t)) (h.hom σ)
  scale φ a ha := by
    refine ⟨⟨_,φ.atWidth_rates ha⟩,fun _ => rfl,φ.bit_width a,fun h => ?_⟩
    rw [← ModularLaws.system,ModularLaws.finite]
    rcases ha.eq_or_lt with rfl|ha
    · exact Or.inl (fun _ => zero_mul _)
    exact Or.inr ⟨φ,h,a,ha,fun _ => rfl⟩
  normalize {K S I} _ _ _ p f := by
    let q := fun x => p (Obj.map f x)
    have h : (∀ x, q x = 0) ∨ ∃ (φ : Point K I) (a : ℝ), 0 < a ∧
        (∀ x, q x = a * Real.logb 2 (φ x)) ∧ (IsModRates p → φ.Modular) := by
      by_cases m : IsModRates p
      · let v : TensorPrice.Price K S := ⟨_,(ModularLaws.system _).mpr m⟩
        rcases (ModularLaws.finite q).mp (v.pull f).spec with h|⟨φ,hφ,a,ha,h⟩
        · exact Or.inl h
        exact Or.inr ⟨φ,a,ha,h,fun _ => hφ⟩
      rcases (finite_rates q).mpr (p.is_pull f) with h|⟨φ,a,ha,h⟩
      · exact Or.inl h
      exact Or.inr ⟨φ,a,ha,h,fun e => (m e).elim⟩
    have w : p.width f = q (coin K I) := by
      unfold q coin
      rw [← Raw.map_obj,Raw.map_label]
      rfl
    rcases h with h | ⟨φ,a,ha,g,d⟩
    · exact Or.inl ⟨w.trans (h _),h⟩
    · rw [w,g,show a * Real.logb 2 (φ (coin K I)) = a from φ.bit_width a]
      exact Or.inr ⟨ha,φ,g,d⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.Cube.Plane ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Cube
open Tensor TensorPrice Set Filter Topology
open Geodesic (Geometry)
open scoped Classical
variable {K S : Type} [Field K]
public structure Base (H : Price K Plane) : Prop where
  dist : H.d = dist
  minimal (p : Price K Plane) : p.d = Dist.dist → (∀ x, p x ≤ H x) → p = H
public def Homog (p : Price K Plane) : Prop :=
  ∀ (t : ℝ), 0 ≤ t → ∀ x, p.pull (t • ·) x = t * p x
private lemma minimal {D : Set (Price K S)} (h : IsCompact D) (hne : D.Nonempty) :
    ∃ p ∈ D, ∀ q ∈ D, (∀ x, q x ≤ p x) → q = p := by
  let : PartialOrder (Price K S) :=
    PartialOrder.lift (fun p => OrderDual.toDual p.1) Subtype.val_injective
  obtain ⟨p₀, hp₀⟩ := hne
  refine (zorn_le_nonempty₀ D ?_ p₀ hp₀).elim fun p ⟨_, m⟩ =>
    ⟨p, m.prop, fun _ g k => (m.eq_of_le g k).symm⟩
  intro c hc hc' y hy
  have : Nonempty c := ⟨⟨y, hy⟩⟩
  have := hc'.directedOn.isDirectedOrder
  obtain ⟨p, hp, hp'⟩ := h.exists_mapClusterPt (f := atTop) (u := Subtype.val)
    (le_principal_iff.mpr (mem_map.mpr <| Eventually.of_forall fun x : c => hc x.2))
  refine ⟨p, hp, fun z hz x => ?_⟩
  exact (isClosed_le (Price.continuous_eval x) (continuous_const (y := z x))).mem_of_mapClusterPt hp'
    ((eventually_ge_atTop (⟨z, hz⟩ : c)).mono fun _ g => g x)
lemma compact_plane [Geometry K] : IsCompact {p : Price K Plane | p.d = dist} :=
  Geodesic.proper.isCompact_preimage (isCompact_singleton (x := dist))
lemma base [Laws] [NumberField K] [Geometry K] : ∃ H : Price K Plane, Base H :=
  let ⟨H, h, m⟩ := minimal compact_plane (Laws.plane K)
  ⟨H, h, m⟩
lemma Homog.place {p : Price K Plane} (h : Homog p) {t : ℝ} (ht : 0 ≤ t)
    (v : S → Plane) (x) : p.pull (fun i => t • v i) x = t * p.pull v x := by
  rw [show (fun i => t • v i) = (t • ·) ∘ v from rfl, Price.pull_comp]
  exact h _ ht (Obj.map v x)
private def zoom (p : Price K Plane) {t : ℝ} (ht : 0 < t) :=
  (p.pull (t • ·)).scale t⁻¹ (by positivity)
private lemma zoom_d {p : Price K Plane} (h : p.d = dist) {t : ℝ} (ht : 0 < t) :
    (zoom p ht).d = dist := by
  funext x y
  rw [zoom, Price.d_scale, Price.d_pull, h, dist_smul₀, Real.norm_of_nonneg ht.le,
    inv_mul_cancel_left₀ ht.ne']
section
variable [Laws] [Geometry K] {p : Price K Plane}
private lemma convex (h : p.d = dist) (f g : S → Plane)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (x) :
    p.pull (fun i => (1-t) • f i + t • g i) x ≤
      (1-t) * p.pull f x + t * p.pull g x := by
  refine Geodesic.joint p f g _ ht (fun i => ?_) x
  rw [h, ← AffineMap.lineMap_apply_module]
  constructor
  · rw [dist_left_lineMap, Real.norm_of_nonneg ht.1]
  · rw [dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
private lemma zoom_le (h : p.d = dist) {t : ℝ} (ht : 0 < t) (hle : t ≤ 1)
    (x) : zoom p ht x ≤ p x := by
  rw [zoom, Price.scale_apply, inv_mul_le_iff₀ ht]
  have g := convex h (fun _ => 0) id ⟨ht.le, hle⟩ x
  rw [Geodesic.pull_id, show p.pull (fun _ => 0) x = 0 from Laws.colocate ..] at g
  simpa only [mul_zero, smul_zero, zero_add, id_eq] using g
omit [Geometry K] in
private lemma homogeneous (h : ∀ {t : ℝ} (ht : 0 < t), t ≤ 1 → zoom p ht = p) : Homog p := by
  have small (t : ℝ) (ht : 0 < t) (hle : t ≤ 1) (x) :
      p.pull (t • ·) x = t * p x := by
    rw [← inv_mul_eq_iff_eq_mul₀ ht.ne']
    exact congrArg (fun q : Price K Plane => q x) (h ht hle)
  intro t ht x
  rcases ht.eq_or_lt with rfl|ht
  · simp only [zero_smul, zero_mul]; exact Laws.colocate ..
  rcases le_total t 1 with le|le
  · exact small t ht le x
  have g := small t⁻¹ (by positivity) (inv_le_one_of_one_le₀ le) (Obj.map (t • ·) x)
  rw [Price.pull_apply, Obj.map_map, show ((t⁻¹ • ·) ∘ (t • ·)) = id from
    funext fun _ => inv_smul_smul₀ ht.ne' _, Obj.map_id] at g
  exact (inv_mul_eq_iff_eq_mul₀ ht.ne').mp g.symm
lemma Base.homog (h : Base p) : Homog p :=
  homogeneous fun ht hle => h.minimal _ (zoom_d h.dist ht) (zoom_le h.dist ht hle)
lemma Homog.add (h : Homog p) (hd : p.d = dist)
    (f g : S → Plane) (x) :
    p.pull (fun i => f i + g i) x ≤ p.pull f x + p.pull g x := by
  have a := convex hd f g (t := 1/2) (by constructor <;> norm_num) x
  have b := h.place (t := 1/2) (by norm_num) (fun i => f i + g i) x
  simp_rw [smul_add] at b
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num, b] at a
  linarith only [a]
end
private lemma base_edge (e : K →+* ℂ) (a b : S) :
    Obj.base e (Raw.edge K a b (Fin 2)).obj = (Raw.edge ℂ a b (Fin 2)).obj := by
  apply congrArg (fun t => (Raw.of (Layout.wire a b (Fin 2)) t).obj)
  show (fun i => e (wire _ K i)) = _
  ext; simp [wire]
private lemma extends_homog [Laws] (p : Price K Plane) (hd : p.d = dist)
    (h : Homog p) (e : K →+* ℂ) :
    ∃ q : Price ℂ Plane, q.d = dist ∧ Homog q ∧ ∀ x, q (Obj.base e x) = p x := by
  have := Geodesic.geometry (RingHom.id ℂ)
  let D := {q : Price ℂ Plane | ∀ x, q (Obj.base e x) = p x}
  have dist' (q) (hq : q ∈ D) : q.d = dist := by
    rw [← hd]
    funext a b
    rw [Price.d, ← base_edge e]; exact hq _
  have cmp : IsCompact D := compact_plane.of_isClosed_subset
    (by
      unfold D; rw [ofPred_forall]
      exact isClosed_iInter fun x => isClosed_eq (Price.continuous_eval _) continuous_const)
    (fun q hq => dist' q hq)
  obtain ⟨q, hq, m⟩ := minimal cmp (Laws.lift e p)
  have dq := dist' q hq
  refine ⟨q, dq, homogeneous ?_, hq⟩
  intro t ht le
  refine m _ ?_ (zoom_le dq ht le)
  intro x
  rw [zoom, Price.scale_apply, inv_mul_eq_iff_eq_mul₀ ht.ne',
    Price.pull_apply, Obj.map_base, hq]
  exact h _ ht.le _
lemma Base.profile [Laws] {p : Price K Plane} (h : Base p) (e : K →+* ℂ) :
    ∃ v : Flat.Profile, v.Tight ∧ PeriodRelations.Score.Conic v ∧
      ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (T : X → K),
        v.ρ L (e ∘ T) = p.ρ (Raw.of L T).obj := by
  have := Geodesic.geometry e
  obtain ⟨q, hd, hom, ext⟩ := extends_homog p h.dist h.homog e
  have cx := Geodesic.geometry (RingHom.id ℂ)
  obtain ⟨v, hv⟩ := Laws.profile q
  have log {X} [Finite X] [Nonempty X] (L : Layout Plane X) T :
      v.log L T = q (Raw.of L T).obj := by
    rw [Flat.Profile.log, hv]
    by_cases hx : (Raw.of L T).obj = 0
    · simp [hx]
    · rw [q.ρ_of hx, Real.logb_rpow (by norm_num) (by norm_num)]
  refine ⟨v, ?_, ?_, ?_⟩
  · intro a b
    rw [← hd]
    have g := log (Layout.wire a b (Fin 2)) (wire _ ℂ)
    rw [Flat.Profile.log, v.wire_eq, Real.logb_rpow (by norm_num) (by norm_num),
      show bits (Fin 2) = 1 by norm_num [bits], mul_one] at g
    exact g
  · intro S X _ _ L T f g a b ha hb
    rw [log, log, log]
    have z := hom.add hd (fun i => a • f i) (fun i => b • g i) (Raw.of L T).obj
    rw [hom.place ha, hom.place hb] at z
    exact z
  · intro X _ _ L T
    rw [hv]
    change q.ρ (Obj.base e (Raw.of L T).obj) = _
    simp only [Price.ρ, Obj.base_eq_zero, ext]
public def Certified (H : Price K Plane) (v : S → Plane) (T : Obj K S)
    (L : Finset (Obj K S)) (η : ℝ) : Prop :=
  ∀ q : Price K S,
    (∀ i j, |q.d i j - dist (v i) (v j)| ≤ η) →
    (∀ x ∈ L, q x ≤ H.pull v x + η) →
    H.pull v T - 1/8 ≤ q T
private lemma compactness [Geometry K] {H : Price K Plane} (h : Base H)
    (tgt : Obj K Plane) :
    ∃ (A : Finset Plane) (B : Finset (Obj K Plane)) (η : ℝ), 0 < η ∧ η ≤ 1/4 ∧
      ∀ p : Price K Plane,
        (∀ a ∈ A, ∀ b ∈ A, |p.d a b - dist a b| ≤ η) →
        (∀ x ∈ B, p x ≤ H x + η) → H tgt - 1/8 ≤ p tgt := by
  by_contra! bad
  let J := Finset Plane × Finset (Obj K Plane) × ℕ
  let F : Ultrafilter J := Ultrafilter.of (atTop ×ˢ (atTop ×ˢ atTop))
  have f : (F : Filter J) ≤ atTop ×ˢ (atTop ×ˢ atTop) := Ultrafilter.of_le _
  have ta : Tendsto (fun i : J => i.1) F atTop := tendsto_fst.mono_left f
  have tb : Tendsto (fun i : J => i.2.1) F atTop :=
    (tendsto_fst.comp tendsto_snd).mono_left f
  have tn : Tendsto (fun i : J => i.2.2) F atTop :=
    (tendsto_snd.comp tendsto_snd).mono_left f
  let η (i : J) : ℝ := min (1/(i.2.2+1 : ℝ)) (1/4)
  choose p hd hb hlo using fun i : J =>
    bad i.1 i.2.1 (η i) (by unfold η; positivity) (min_le_right ..)
  have lim : Tendsto η F (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat.comp tn).min
      (tendsto_const_nhds (x := (1:ℝ)/4))
    rwa [min_eq_left (by norm_num : (0:ℝ) ≤ 1/4)] at this
  have limd : Tendsto Price.d (F.map p : Filter (Price K Plane)) (𝓝 dist) := by
    refine tendsto_map'_iff.mpr (tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b =>
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ =>
        dist_nonneg) ?_ lim))
    filter_upwards [ta.eventually (eventually_finset_mem_atTop a),
      ta.eventually (eventually_finset_mem_atTop b)] with i ha hb'
    exact hd i a ha b hb'
  obtain ⟨q, hq, lq⟩ := Geodesic.proper.ultrafilter_le_nhds_of_tendsto limd
  have l (x) := ((Price.continuous_eval x).tendsto q).comp (show Tendsto p F (𝓝 q) from lq)
  have eq : q = H := by
    refine h.minimal q hq fun x => ?_
    rw [← add_zero (H x)]
    refine le_of_tendsto_of_tendsto (l x) (tendsto_const_nhds.add lim) ?_
    filter_upwards [tb.eventually (eventually_finset_mem_atTop x)] with i hi
    exact hb i x hi
  have low := le_of_tendsto' (l tgt) fun i => (hlo i).le
  rw [eq] at low
  linarith only [low]
lemma Base.certified [Geometry K] {H : Price K Plane} (h : Base H) [Finite S]
    (s : S → Plane) (T : Obj K S) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (v : ι → Plane) (k : S → ι),
      v ∘ k = s ∧ ∃ L η, 0 < η ∧ η ≤ 1/4 ∧ Certified H v (Obj.map k T) L η := by
  obtain ⟨A, B, η, hη, le, g⟩ := compactness h (Obj.map s T)
  let D := insert (0:Plane) (range s ∪ A ∪ ⋃ x ∈ B, x.supp)
  have hd : D.Finite :=
    (((finite_range s).union A.finite_toSet).union (B.finite_toSet.biUnion
      fun x _ => x.finite_supp)).insert _
  have : Nonempty D := ⟨⟨0, mem_insert ..⟩⟩
  let v : D → Plane := Subtype.val
  let f := Function.invFun v
  have e {a} (ha : a ∈ D) : v (f a) = a := Function.invFun_eq ⟨⟨_, ha⟩, rfl⟩
  have vk : v ∘ (f ∘ s) = s :=
    funext fun i => e (.inr (.inl (.inl (mem_range_self i))))
  refine ⟨D, hd.fintype, this, v, f ∘ s, vk, B.image (Obj.map f), η, hη, le, ?_⟩
  intro q dq test
  rw [Price.pull_apply, Obj.map_map, vk, ← Obj.map_map]
  refine g (q.pull f) ?_ ?_
  · intro a ha b hb
    specialize dq (f a) (f b)
    rw [e (.inr (.inl (.inr ha))), e (.inr (.inl (.inr hb)))] at dq
    rwa [Price.d_pull]
  · intro x hx
    specialize test _ (Finset.mem_image_of_mem _ hx)
    have eq : EqOn (v ∘ f) id x.supp :=
      fun _ hi => e (.inr (.inr (mem_iUnion₂_of_mem hx hi)))
    rw [Price.pull_apply, Obj.map_map, Obj.map_congr eq, Obj.map_id] at test
    exact test
variable {ι B : Type}
public abbrev Device.reindex (d : Device K ι B) (k : S → ι) : Device K S B :=
  { d with tile := fun i => d.tile i ∘ k }
lemma Device.place_map (d : Device K ι B) (k : S → ι) (i) (T) :
    d.place i (Obj.map k T) = (d.reindex k).place i T :=
  Obj.map_map ..
lemma Good.reindex {H : Price K Plane} {w : Outline H}
    {v : ι → Plane} {k : S → ι} {T : Obj K S} {L : Finset (Obj K S)}
    {L' : Finset (Obj K ι)} {d : Device K ι w.B}
    (g : Good w v (Obj.map k T) L' d)
    (h : ∀ x ∈ L, Obj.map k x ∈ L') :
    Good w (v ∘ k) T L (d.reindex k) where
  sparse := g.sparse
  lower q hq := by
    have := g.lower q hq
    simp_rw [Device.place_map] at this
    rw [Price.pull_comp]
    exact this
  upper f p hp := by
    obtain ⟨q, eq, bound, e, nn, le, tile⟩ := g.upper f p hp
    refine ⟨q, eq, bound, e, nn, le, fun i x hx => ?_⟩
    specialize tile i _ (h x hx)
    rw [Device.place_map] at tile
    rw [Price.pull_comp]
    exact tile
  rough f p := by
    obtain ⟨q, eq, bound, tile⟩ := g.rough f p
    refine ⟨q, eq, bound, fun i x => ?_⟩
    rw [← Device.place_map]
    exact tile ..
public structure Challenge (K ι : Type) [Field K] where
  H : Price K Plane
  base : Base H
  v : ι → Plane
  T : Obj K ι
  L : Finset (Obj K ι)
  target : T ∈ L
  η : ℝ
  pos : 0 < η
  le : η ≤ 1/4
  cert : Certified H v T L η
public def Challenge.Won (c : Challenge K ι) : Prop :=
  ∃ w : Outline c.H, ∀ t : ℕ, ∃ d : Device K ι w.B, t ≤ d.N ∧ Good w c.v c.T c.L d
lemma reduction [Geometry K]
    (win : ∀ {ι : Type} [Fintype ι] [Nonempty ι] (c : Challenge K ι), c.Won)
    {H : Price K Plane} (h : Base H) : Square H := by
  intro S _ _ s T L
  obtain ⟨ι, _, _, v, k, rfl, B, η, pos, le, cert⟩ := h.certified s T
  let M := insert (Obj.map k T) (B ∪ L.image (Obj.map k))
  let c : Challenge K ι :=
    ⟨H, h, v, Obj.map k T, M, Finset.mem_insert_self .., η, pos, le,
      fun q g e => cert q g (fun x hx => e x
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)))⟩
  obtain ⟨w, p⟩ := win c
  refine ⟨w, fun t => ?_⟩
  obtain ⟨d, large, good⟩ := p t
  exact ⟨d.reindex k, large, good.reindex fun x hx => Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))⟩
end OAI.NumberTheory.Transcendence.Schanuel.Cube
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.Cube.Scaffold ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Cube
open Tensor TensorPrice Finset Filter Topology
open Geodesic (Geometry)
open scoped Classical
variable {K ι : Type} [Field K] [Fintype ι] (r b : Batch)
public def J (ι : Type) [Fintype ι] (r b : Batch) := N r b ^ (Fintype.card ι - 1)
public def budget (ι : Type) [Fintype ι] (r : Batch) := Fintype.card (Cell ι r) * r.side
lemma J_pos (ι : Type) [Fintype ι] (r b : Batch) : 0 < J ι r b := pow_pos (N_pos ..) _
lemma tiles [Nonempty ι] : Fintype.card (Tile ι r b) = N r b * J ι r b := by
  unfold Tile
  rw [Fintype.card_coe, card_grid, J, ← pow_succ', Nat.sub_add_cancel Fintype.card_pos]
public abbrev Slots (ι : Type) [Fintype ι] (r b : Batch) :=
  Cell ι r × Fin (r.side * J ι r b)
variable (K ι)
public abbrev scaffold : Raw K (Sites ι r b) :=
  Raw.pi fun s : Slots ι r b => Raw.label K (span b s.1) (Fin 2)
lemma support (x : (scaffold K ι r b).X) (h : (scaffold K ι r b).val x ≠ 0) :
    (scaffold K ι r b).val x = 1 ∧
      ∃ f : Slots ι r b → Fin 2, x = fun s _ => f s := by
  change (∏ s, shared _ _ K (x s)) ≠ 0 at h
  have k (s) : ∀ i j, x s i = x s j := by
    by_contra e
    exact prod_ne_zero_iff.mp h s (mem_univ _) (if_neg e)
  constructor
  · apply prod_eq_one
    intro s _
    exact if_pos (k s)
  · exact ⟨fun s => x s (.inl boxZero), funext fun s => funext fun _ => k ..⟩
lemma sparse : (Function.support (scaffold K ι r b).val).ncard ≤
    2 ^ (budget ι r * J ι r b) := by
  let g (f : Slots ι r b → Fin 2) : (scaffold K ι r b).X := fun s _ => f s
  have sub : Function.support (scaffold K ι r b).val ⊆ g '' Set.univ := by
    intro x hx
    obtain ⟨f, rfl⟩ := (support K ι r b x hx).2
    exact ⟨f, trivial, rfl⟩
  apply (Set.ncard_le_ncard sub).trans
  apply (Set.ncard_image_le (Set.finite_univ)).trans
  simp only [Set.ncard_univ, Nat.card_eq_fintype_card, Slots, Fintype.card_fun,
    Fintype.card_prod, Fintype.card_fin, budget, mul_assoc, le_refl]
public abbrev device [Nonempty ι] : Device K ι (Boundary ι r) where
  N := N r b
  J := J ι r b
  Npos := N_pos ..
  Jpos := J_pos ..
  Tile := Tile ι r b
  card := tiles ..
  X := Hidden ι r b
  tile := place
  scaffold := scaffold K ι r b
  live := by
    unfold scaffold
    rw [Raw.pi_obj]
    exact prod_ne_zero_iff.mpr fun _ _ => Raw.label_ne _ _ _
  indicator x := or_iff_not_imp_left.mpr fun h => (support _ _ _ _ x h).1
variable {K ι r b}
public def baseline (p : Price K (Boundary ι r)) : ℝ :=
  r.side * ∑ c, p.width (pins c)
lemma baseline_nonneg (p : Price K (Boundary ι r)) : 0 ≤ baseline p :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => p.width_nonneg _)
lemma continuous_baseline : Continuous (baseline : Price K (Boundary ι r) → _) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ => Price.continuous_eval _)
lemma expense (q : Price K (Sites ι r b)) :
    q (scaffold K ι r b).obj =
      J ι r b * (r.side * ∑ c, q.width (span b c)) := by
  unfold scaffold
  rw [Raw.pi_obj, q.prod, Fintype.sum_prod_type]
  change (∑ c, ∑ _ : Fin (r.side * J ι r b), q.width (span b c)) = _
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
    ← mul_sum]
  ring
  exact fun _ _ => Raw.label_ne _ _ _
lemma expense_le (q : Price K (Sites ι r b))
    (h : ∀ c, q.width (span b c) ≤ (q.pull Sum.inl).width (pins c)) :
    q (scaffold K ι r b).obj ≤ J ι r b * baseline (q.pull Sum.inl) := by
  rw [expense, baseline]
  gcongr with c
  exact h c
lemma pins_le [Laws] (q : Price K (Sites ι r b)) (c) :
    (q.pull Sum.inl).width (pins c) ≤ q.width (span b c) := by
  rw [Price.width_pull]
  apply Laws.width_mono
  rintro _ ⟨z, rfl⟩
  exact ⟨.inl z, rfl⟩
lemma expense_ge [Laws] (q : Price K (Sites ι r b)) :
    J ι r b * baseline (q.pull Sum.inl) ≤ q (scaffold K ι r b).obj := by
  rw [expense, baseline]
  gcongr with c
  exact pins_le q c
lemma width_gap [Laws] (q : Price K (Sites ι r b)) {g : ℝ}
    (h : q (scaffold K ι r b).obj ≤ J ι r b * (baseline (q.pull Sum.inl) + g)) (c) :
    q.width (span b c) - (q.pull Sum.inl).width (pins c) ≤ r.h ^ 2 * g := by
  rw [expense, mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (J_pos ..)), ← sub_le_iff_le_add',
    baseline, ← mul_sub, ← sum_sub_distrib] at h
  rw [← r.inv_side, le_inv_mul_iff₀ (Nat.cast_pos.mpr r.side_pos)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h
  exact single_le_sum (fun i _ => sub_nonneg.mpr (pins_le q i)) (mem_univ c)
lemma rough [Laws] [Nonempty ι] {B' : Type}
    (f : Boundary ι r → B') (p : Price K B') :
    ∃ q' : Price K (B' ⊕ Hidden ι r b), q'.pull Sum.inl = p ∧
      let q := q'.pull (Sum.map f id)
      q (scaffold K ι r b).obj ≤ (budget ι r:ℝ) * J ι r b * p.width f ∧
        ∀ i W, q ((device K ι r b).place i W) = 0 := by
  let a := anchor (ι := ι) r 0
  let k : B' ⊕ Hidden ι r b → B' := Sum.elim id (fun _ => f a)
  refine ⟨p.pull k, by rw [← Price.pull_comp]; exact Geodesic.pull_id p, ?_⟩
  dsimp only
  rw [← Price.pull_comp]
  let q := p.pull (k ∘ Sum.map f id)
  have hw (c : Cell ι r) : q.width (span b c) ≤ p.width f := by
    unfold q
    rw [Price.width_pull]
    apply Laws.width_mono
    rintro _ ⟨z|x, rfl⟩
    · exact ⟨pins c z, rfl⟩
    · exact ⟨a, rfl⟩
  constructor
  · rw [expense]
    calc
      _ ≤ J ι r b * (r.side * ∑ _ : Cell ι r, p.width f) := by
        gcongr with c; exact hw c
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, budget, Nat.cast_mul]; ring
  · intro i W
    rw [Price.pull_apply, Device.place, Obj.map_map]
    exact Laws.colocate p W (f a)
namespace Challenge
variable (c : Challenge K ι)
public def price : Price K ι := c.H.pull c.v
public def ref (r) := c.H.pull (refPos r c.v)
public structure Near (p : Price K (Boundary ι r)) : Prop where
  pairs (i j) : |p.d i j - dist (refPos r c.v i) (refPos r c.v j)| ≤ r.h ^ 3
  estimate : |baseline p - baseline (c.ref r)| ≤ 1/8
  remote (W) : W ∈ c.L → r.h * p.pull (far r) W ≤ c.price W + c.η
lemma ref_remote [Laws] [Geometry K] (r) (W) :
    r.h * (c.ref r).pull (far r) W = c.price W := by
  rw [ref, ← Price.pull_comp]
  have e : refPos r c.v ∘ far r = fun i => (r.n:ℝ) • c.v i := rfl
  rw [e, c.base.homog.place r.pos_real.le, ← mul_assoc, mul_comm r.h,
    r.n_mul_h, one_mul, price]
private lemma eventually_abs {A : Type*} [TopologicalSpace A] (x : A) {f : A → ℝ}
    (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, |f y - f x| ≤ ε :=
  (hf.tendsto x).eventually (Metric.closedBall_mem_nhds _ hε)
lemma nhds [Laws] [Geometry K] (r) : ∀ᶠ p in 𝓝 (c.ref r), c.Near p := by
  have hp : ∀ᶠ p in 𝓝 (c.ref r), ∀ i j,
      |p.d i j - dist (refPos r c.v i) (refPos r c.v j)| ≤ r.h ^ 3 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    rw [← c.base.dist, ← Price.d_pull]
    exact eventually_abs _ (Price.continuous_d i j) (pow_pos r.hpos _)
  have h : ∀ᶠ p in 𝓝 (c.ref r), ∀ W ∈ c.L, r.h * p.pull (far r) W ≤ c.price W + c.η := by
    refine (eventually_all_finset _).mpr fun W _ => ?_
    have cont : Continuous (fun p : Price K (Boundary ι r) => r.h * p.pull (far r) W) :=
      continuous_const.mul (Price.continuous_eval _)
    exact (cont.tendsto _).eventually (ge_mem_nhds (by rw [c.ref_remote]; exact lt_add_of_pos_right _ c.pos))
  filter_upwards [hp, eventually_abs (c.ref r) continuous_baseline (ε := 1/8) (by norm_num), h]
    with p hp' hb h'
  exact ⟨hp', hb, h'⟩
public abbrev outline [Laws] [Geometry K] (r : Batch) : Outline c.H where
  B := Boundary ι r
  b := refPos r c.v
  unit := ⟨_, _, ref_unit ..⟩
  U := {p | c.Near p}
  nhds := c.nhds r
  β := baseline (c.ref r)
  nonneg := baseline_nonneg _
  C := budget ι r
public def allowance : ℝ :=
  Fintype.card (Corner ι) * (extent c.v + 1) + c.price c.T
lemma allowance_nonneg : 0 ≤ c.allowance := by
  have := extent_nonneg c.v
  have := c.price.nonneg c.T
  unfold allowance; positivity
variable {c}
lemma Near.pins_bound [Laws] {p : Price K (Boundary ι r)} (h : c.Near p) (i) :
    p.width (pins i) ≤ r.h^2 * (Fintype.card (Corner ι) * (extent c.v + 1)) := by
  refine (Laws.width_star p _ (anchor r i.val)).trans ?_
  calc
    _ ≤ ∑ _ : Corner ι, (r.h^2 * extent c.v + r.h^2) := by
      apply sum_le_sum
      intro z _
      refine (sub_le_iff_le_add'.mp (abs_le.mp (h.pairs _ _)).2).trans ?_
      exact add_le_add (ref_pins c.v i z)
        (pow_le_pow_of_le_one r.hpos.le r.h_le (by decide : 2 ≤ 3))
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
lemma Near.close [Laws] {q : Price K (Sites ι r b)} (h : c.Near (q.pull Sum.inl))
    (low : q (scaffold K ι r b).obj ≤
      J ι r b * (baseline (q.pull Sum.inl) + c.price c.T)) (x : Hidden ι r b) :
    q.d (.inr x) (.inl (mark r b x.val)) ≤ r.h^2 * c.allowance := by
  let i : Cell ι r := ⟨_, cell_box b.pos x.2⟩
  have w : q.width (span b i) ≤ r.h^2 * c.allowance := by
    rw [allowance, mul_add]
    exact (sub_le_iff_le_add'.mp (width_gap q low i)).trans (add_le_add (h.pins_bound _) le_rfl)
  change q.d _ (.inl (anchor r i.val)) ≤ _
  rw [← pins_zero]
  exact (Laws.d_width q (span b i) (.inr ⟨x, rfl⟩) (.inl boxZero)).trans w
lemma Near.net {X : Type} [MetricSpace X] {p : Price K X} (e : p.d = dist)
    {A : Boundary ι r → X} (h : c.Near (p.pull A)) : Net c.v A := by
  intro a b
  rw [← e, ← Price.d_pull]
  exact h.pairs ..
end Challenge
public def stencil {ι X : Type} (g : Mesh ι X) (x : ι → ℕ) : ι → X :=
  fun i => g (x + step i 1)
variable {X : Type}
public def fill (b) (A : Boundary ι r → X) (g : Mesh ι X) : Sites ι r b → X :=
  Sum.elim A (fun x => g x.val)
lemma tile_fill [Nonempty ι] (p : Price K X)
    (A : Boundary ι r → X) (g : Mesh ι X) (x : Tile ι r b) (T) :
    p.pull (fill b A g) ((device K ι r b).place x T) =
      p.pull (stencil g x.val) T := by
  rw [Device.place, Price.pull_apply, Obj.map_map]
  rfl
open CAT
variable [Laws] [Geometry K] [MetricSpace X] [Space X] {p : Price K X}
lemma Smooth.sum (e : p.d = dist) {l m n : ℕ} {f g : Mesh ι X}
    (h : Smooth l f g) (hm : m+l ≤ n) (T) :
    ∑ x ∈ grid ι m, p.pull (stencil g x) T ≤
      ∑ x ∈ grid ι n, p.pull (stencil f x) T := by
  refine h (fun g => (∑ x ∈ grid ι m, p.pull (stencil g x) T) ≤
      ∑ x ∈ grid ι n, p.pull (stencil f x) T) ?_ ?_
  · intro y hy
    calc
      _ = ∑ z ∈ (grid ι m).image (· + y), p.pull (stencil f z) T := by
        rw [sum_image (fun _ _ _ _ he => add_right_cancel he)]
        refine sum_congr rfl fun x _ => ?_
        rw [show stencil (fun t => f (t + y)) x = stencil f (x+y) from
          funext fun i => congrArg f (add_right_comm ..)]
      _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Price.nonneg ..)
        intro z hz
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
        exact mem_grid.mpr fun i =>
          (add_lt_add_of_lt_of_le (mem_grid.mp hx i) (mem_box.mp hy i)).trans_le hm
  · intro u v hu hv
    refine (sum_le_sum (fun x _ =>
      Geodesic.chord p e (stencil u x) (stencil v x) halfTime T)).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, coe_halfTime]
    linarith only [hu, hv]
omit [Laws] [Geometry K] [MetricSpace X] [Space X] in
lemma boundary_fill (b) (A : Boundary ι r → X) (g : Mesh ι X) :
    (p.pull (fill b A g)).pull Sum.inl = p.pull A :=
  (Price.pull_comp ..).symm
lemma Smooth.expense (e : p.d = dist) {A : Boundary ι r → X} {g}
    (h : Smooth b.n (A ∘ mark r b) g) :
    p.pull (fill b A g) (scaffold K ι r b).obj ≤
      J ι r b * baseline (p.pull A) := by
  refine h (fun g => p.pull (fill b A g) _ ≤ _) ?_ ?_
  · intro y hy
    rw [← boundary_fill b A (fun x => (A ∘ mark r b) (x+y))]
    apply expense_le
    intro c
    rw [boundary_fill, Price.width_pull, Price.width_pull]
    apply Laws.width_mono
    rintro _ ⟨z|x, rfl⟩
    · exact ⟨z, rfl⟩
    · obtain ⟨z, hz, eq⟩ := cell_add b.pos x.val.val hy
      refine ⟨⟨z, hz⟩, ?_⟩
      change A (anchor r (c.val + z)) = A (anchor r (cell b.n (x.val.val+y)))
      rw [eq, x.property]
  · intro u v hu hv
    have eq : fill b A (mid u v) =
        fun i => chord (fill b A u i) (fill b A v i) halfTime := by
      ext i
      cases i with
      | inl i => exact (chord_same (A i) halfTime).symm
      | inr => rfl
    rw [eq]
    refine (Geodesic.chord p e ..).trans ?_
    rw [coe_halfTime]
    linarith only [hu, hv]
end OAI.NumberTheory.Transcendence.Schanuel.Cube
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.Cube.Amplification ===
section
namespace OAI.NumberTheory.Transcendence.Schanuel.Cube
open Tensor TensorPrice CAT Finset Filter Topology
open Geodesic (Geometry)
open scoped Classical BigOperators
namespace Challenge
variable {K ι : Type} [Field K] [Fintype ι]
public structure Ready (c : Challenge K ι) (A : ℝ) (r : Batch) : Prop where
  nn : 0 ≤ A
  motion {X : Type} (p : Price K X) (f g : ι → X) {W} :
    W ∈ c.L → p.pull f W ≤ p.pull g W + (∑ i, p.d (f i) (g i)) * A
  pay : c.price c.T ≤ c.η ^ 2 * A
  small : Frame.billBound c.v (tol c.v c.allowance r.h) * A ≤ 1/4
  core :
    c.price c.T - 3/4 ≤ (1 - r.h) ^ Fintype.card ι * (c.price c.T - 1/2)
lemma prep [Laws] (c : Challenge K ι) : ∃ A r, Ready c A r := by
  choose m nn move using fun W : Obj K ι => obj_motion W
  let A := max (∑ W ∈ c.L, m W) (c.price c.T / c.η^2)
  let fee h := Frame.billBound c.v (tol c.v c.allowance h) * A
  let floor h := ((1:ℝ)-h) ^ Fintype.card ι * (c.price c.T - 1/2)
  have f₀ : fee 0 = 0 := by simp [fee, tol, Frame.billBound_zero]
  have hi : c.price c.T - 3/4 < floor 0 := by simp [floor]; norm_num
  have lim (f : ℝ → ℝ) (hf : Continuous f) :
      Tendsto (fun k => f (Batch.of k).h) atTop (𝓝 (f 0)) :=
    (hf.tendsto _).comp Batch.tendsto_h
  obtain ⟨k, hs, hc⟩ := (((lim fee (by unfold fee tol; have := Frame.continuous_billBound c.v; fun_prop)).eventually
    (ge_mem_nhds (show fee 0 < 1/4 by rw [f₀]; norm_num))).and
    ((lim floor (by unfold floor; fun_prop)).eventually (le_mem_nhds hi))).exists
  refine ⟨A, Batch.of k, ⟨?_, ?_, ?_, hs, hc⟩⟩
  · exact (sum_nonneg (fun W _ => nn W)).trans (le_max_left ..)
  · intro X p f g W hW
    exact (move W p f g).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((single_le_sum (fun x _ => nn x) hW).trans (le_max_left ..))
      (sum_nonneg fun _ _ => p.d_nonneg ..)))
  · rw [← div_le_iff₀' (pow_pos c.pos _)]
    exact le_max_right ..
variable [Laws] [Geometry K] {c : Challenge K ι} {A : ℝ} {r b : Batch}
lemma Ready.frame (ok : Ready c A r)
    {X : Type} [MetricSpace X] [Space X] {p : Price K X} (e : p.d = dist)
    {a : Boundary ι r → X} (near : c.Near (p.pull a))
    (D : Frame c.v r b (tol c.v c.allowance r.h) X)
    (hF : D.F = a ∘ far r) :
    ∃ err : (ι → ℕ) → ℝ, (∀ x, 0 ≤ err x) ∧
      (𝔼 x ∈ grid ι D.m, err x) ≤ 1/2 ∧
      ∀ x,
        c.price c.T ≤ N r b * p.pull (stencil D.g x) c.T + err x ∧
        ∀ W ∈ c.L, N r b * p.pull (stencil D.g x) W ≤ c.price W + err x := by
  refine ⟨fun x => 1/4 + D.bill x * A, fun x => add_nonneg (by norm_num)
    (mul_nonneg (D.bill_nonneg x) ok.nn), ?_, ?_⟩
  · rw [expect_add_distrib, expect_const (grid_nonempty D.m_pos), ← expect_mul]
    have := (mul_le_mul_of_nonneg_right D.bill_avg ok.nn).trans ok.small
    linarith only [this]
  intro x
  let q := p.scale (N r b) (by positivity)
  let f := stencil D.g x
  let g := D.y x
  have up W (hW : W ∈ c.L) : q.pull g W ≤ c.price W + c.η := by
    have t := Geodesic.chord p e (fun _ => D.g x) D.F (Frame.time r b) W
    rw [show p.pull (fun _ => D.g x) W = 0 from Laws.colocate .., mul_zero, zero_add] at t
    refine (mul_le_mul_of_nonneg_left t (show (0:ℝ) ≤ N r b by positivity)).trans ?_
    rw [← mul_assoc, Frame.n_mul_time, hF, Price.pull_comp]
    exact near.remote _ hW
  have d i j : q.d i j = N r b * dist i j := by rw [← e]; rfl
  have bill : (∑ i, q.d (f i) (g i)) * A ≤ D.bill x * A := by
    simp_rw [d]
    exact mul_le_mul_of_nonneg_right (D.loss_le_bill x) ok.nn
  constructor
  · change c.price c.T ≤ q.pull f c.T + _
    rcases le_total (D.bill x) (c.η^2) with small|big
    ·
      have l : c.price c.T - 1/8 ≤ q.pull g c.T := by
        refine c.cert _ (fun i j => ?_) up
        rw [Price.d_pull, d]
        exact le_of_sq_le_sq (by rw [sq_abs]; exact (D.pair_le_bill x i j).trans small) c.pos.le
      have h := ok.motion q g f c.target
      simp_rw [show ∀ i, q.d (g i) (f i) = q.d (f i) (g i)
        from fun _ => (Geometry.wirelaws q).comm ..] at h
      linarith only [bill, l, h]
    ·
      linarith only [ok.pay.trans (mul_le_mul_of_nonneg_right big ok.nn),
        (q.pull f).nonneg c.T]
  · intro W hW
    change q.pull f W ≤ _
    linarith only [ok.motion q f g hW, up W hW, c.le, bill]
variable [Nonempty ι]
omit [Laws] in
lemma tiles_real (r b : Batch) :
    (#(grid ι (N r b)):ℝ) = N r b * (J ι r b:ℝ) := by
  rw [← Fintype.card_coe]
  exact_mod_cast tiles (ι := ι) r b
omit [Laws] in
lemma core_real (r b : Batch) :
    (#(grid ι (Cube.core r b)):ℝ) =
      N r b * (J ι r b:ℝ) * (1-r.h)^Fintype.card ι := by
  rw [← tiles_real, card_grid, card_grid, Nat.cast_pow, Nat.cast_pow,
    ← mul_pow, ← core_div_N r b, mul_div_cancel₀ _ (by exact_mod_cast (N_pos ..).ne')]
omit [Nonempty ι] in
lemma hull (q : Price K (Sites ι r b)) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Space X) (p : Price K X)
      (a : Boundary ι r → X) (f : Mesh ι X),
      p.d = dist ∧ p.pull (fill b a f) = q := by
  obtain ⟨X, _, _, p, t, e, h⟩ := Geodesic.realize q
  let a := t ∘ Sum.inl
  let f x := t (.inr (clip _ x))
  refine ⟨X, inferInstance, inferInstance, p, a, f, e, ?_⟩
  have eq : fill b a f = t := by
    ext i
    cases i with
    | inl => rfl
    | inr x =>
      change t (.inr (clip _ x.val)) = _
      rw [clip_val]
  rwa [eq]
lemma Ready.tile_bound (ok : Ready c A r) (q : Price K (Sites ι r b))
    (h : c.Near (q.pull Sum.inl))
    (cheap : q (scaffold K ι r b).obj ≤
      J ι r b * (baseline (q.pull Sum.inl) + c.price c.T)) :
    J ι r b * (c.price c.T - 3/4) ≤
      ∑ x : Tile ι r b, q ((device K ι r b).place x c.T) := by
  obtain ⟨X, _, _, p, a, f, e, rfl⟩ := hull q
  have near : c.Near (p.pull a) := by rwa [boundary_fill] at h
  have close : ∀ x ∈ box ι (N r b),
      dist (f x) (a (mark r b x)) ≤ r.h^2 * c.allowance := by
    intro x hx
    have t := h.close cheap (⟨x, hx⟩ : Hidden ι r b)
    rw [Price.d_pull, e] at t
    exact t
  obtain ⟨D, hm, hF, smooth⟩ := (near.net e).lower c.allowance_nonneg close
  obtain ⟨err, _, avg, good⟩ := ok.frame e near D hF
  let price x := p.pull (stencil D.g x) c.T
  have lo : c.price c.T - 1/2 ≤ N r b * 𝔼 x ∈ grid ι D.m, price x := by
    have hl := expect_le_expect (s := grid ι D.m) (fun x _ => (good x).1)
    rw [expect_const (grid_nonempty D.m_pos), expect_add_distrib, ← mul_expect] at hl
    exact sub_le_iff_le_add.mpr (hl.trans (add_le_add le_rfl avg))
  calc
    _ ≤ J ι r b * ((1-r.h)^Fintype.card ι * (N r b * 𝔼 x ∈ grid ι D.m, price x)) :=
      mul_le_mul_of_nonneg_left (ok.core.trans
        (mul_le_mul_of_nonneg_left lo (pow_nonneg (sub_nonneg.mpr r.h_le) _))) (by positivity)
    _ = ∑ x ∈ grid ι D.m, price x := by
      rw [← card_mul_expect, hm, core_real]
      ring
    _ ≤ ∑ x ∈ grid ι (N r b), p.pull (stencil f x) c.T :=
      smooth.sum e (by rw [hm, core_L]) c.T
    _ = _ := by
      rw [← sum_attach]
      exact sum_congr rfl fun x _ => (tile_fill p a f x c.T).symm
lemma Ready.lower (ok : Ready c A r) (q : Price K (Sites ι r b))
    (h : c.Near (q.pull Sum.inl)) :
    J ι r b * (baseline (c.ref r) + c.price c.T - 1) ≤
      q (scaffold K ι r b).obj + ∑ x : Tile ι r b, q ((device K ι r b).place x c.T) := by
  have est := (abs_le.mp h.estimate).1
  rcases le_total (q (scaffold K ι r b).obj)
      (J ι r b * (baseline (q.pull Sum.inl) + c.price c.T)) with cheap|expensive
  · refine le_trans ?_ (add_le_add (expense_ge q) (ok.tile_bound q h cheap))
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [est]) (by positivity)
  · refine le_add_of_le_of_nonneg (le_trans ?_ expensive) (sum_nonneg fun _ _ => q.nonneg _)
    exact mul_le_mul_of_nonneg_left (by linarith only [est]) (by positivity)
lemma Ready.good (ok : Ready c A r) (b) :
    Good (c.outline r) c.v c.T c.L (device K ι r b) where
  sparse := sparse ..
  rough f p := rough f p
  lower := ok.lower
  upper := by
    intro B' _ f q h
    change Boundary ι r → B' at f
    change c.Near (q.pull f) at h
    have : Nonempty B' := ⟨f (anchor r 0)⟩
    obtain ⟨X, _, _, p, k, e, rfl⟩ := Geodesic.realize q
    rw [← Price.pull_comp] at h
    obtain ⟨D, hm, hF, smooth⟩ := (h.net e).upper b c.allowance_nonneg
    obtain ⟨err, nn, avg, good⟩ := ok.frame e h D hF
    let F : B' ⊕ Hidden ι r b → X := Sum.elim k (fun x => D.g x.val)
    refine ⟨p.pull F, (Price.pull_comp ..).symm, ?_⟩
    have eq : (p.pull F).pull (Sum.map f id) = p.pull (fill b (k ∘ f) D.g) := by
      rw [← Price.pull_comp]
      congr 1
      funext i
      cases i <;> rfl
    rw [eq]
    refine ⟨?_, fun x : Tile ι r b => err x.val, fun x => nn _, ?_, ?_⟩
    · refine (smooth.expense e).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      change _ ≤ baseline (c.ref r) + 1
      linarith only [(abs_le.mp h.estimate).2]
    · refine le_trans (sum_attach (grid ι (N r b)) err).le ?_
      change _ ≤ (N r b : ℝ) * (J ι r b:ℝ)
      rw [← tiles_real, ← hm, ← card_mul_expect]
      exact mul_le_of_le_one_right (by positivity) (avg.trans (by norm_num))
    · intro x W hW
      rw [tile_fill]
      exact (good x.val).2 W hW
lemma wins (c : Challenge K ι) : c.Won := by
  obtain ⟨_, r, ok⟩ := prep c
  refine ⟨c.outline r, fun t => ?_⟩
  obtain ⟨b, hb⟩ := Batch.exists_ge t
  exact ⟨device K ι r b, hb.trans (n_le_N ..), ok.good b⟩
end Challenge
theorem of_estimates [Laws] : Amplification := by
  intro K _ _ e
  have := Geodesic.geometry e
  obtain ⟨H, h⟩ := base (K := K)
  exact ⟨H, h.dist, reduction Challenge.wins h, h.profile e⟩
end OAI.NumberTheory.Transcendence.Schanuel.Cube
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor Tensor.WireGeometry
open scoped Classical
open Filter Topology
open scoped Pointwise
namespace Square
public abbrev S := Fin 4
public def put : S → Plane :=
  ![!₂[0,0], !₂[3,0], !₂[3,4], !₂[0,4]]
public abbrev bridge (a b : S) := (Raw.edge ℚ a b (Fin 2)).obj
public abbrev Side₁ := bridge 0 1 * bridge 2 3
public abbrev Side₂ := bridge 0 3 * bridge 2 1
public abbrev diagonal := (Raw.edge ℚ (0 : S) 2 (Fin 2)).prod (Raw.edge ℚ (1 : S) 3 (Fin 2))
public abbrev cross := diagonal.obj
public def stock : Set (Obj ℚ S) := {Side₁, Side₂}
lemma distdata :
    dist (put 0) (put 1) = 3 ∧ dist (put 2) (put 3) = 3 ∧
    dist (put 0) (put 3) = 4 ∧ dist (put 2) (put 1) = 4 ∧
    dist (put 0) (put 2) = 5 ∧ dist (put 1) (put 3) = 5 := by
  rw [show put 2 = !₂[3,4] from rfl, show put 3 = !₂[0,4] from rfl]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals rw [EuclideanSpace.dist_eq]
  all_goals apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  all_goals norm_num [put, Fin.sum_univ_two, Real.dist_eq]
lemma bridge_ne {a b : S} : bridge a b ≠ 0 := Raw.edge_ne _ _ _ _
lemma live : Live stock :=
  ⟨Side₁, .inl rfl, mul_ne_zero bridge_ne bridge_ne⟩
lemma buy (h : ∀ p : Price ℚ S, ¬ NonTree p.d) : AsymptoticSpan cross stock := by
  refine AsymptoticOrder.buy (AsymptoticOrder.of_prices {cross} stock (Set.finite_singleton _) ?_
    ((Set.finite_singleton _).insert _) live ?_) rfl
  · exact ⟨cross, rfl, mul_ne_zero bridge_ne bridge_ne⟩
  rintro p _ (rfl : _ = cross)
  have pair (a b c d : S) : p (bridge a b * bridge c d) = p.d a b + p.d c d :=
    p.mul bridge_ne bridge_ne
  have g : p cross ≤ max (p Side₁) (p Side₂) := by
    unfold cross diagonal Side₁ Side₂
    rw [Raw.prod_obj, pair, pair, pair]
    exact le_of_not_gt fun e => h p ⟨0,2,1,3,e⟩
  rcases le_max_iff.mp g with g|g
  · exact ⟨Side₁, .inl rfl, g⟩
  · exact ⟨Side₂, .inr rfl, g⟩
public abbrev Cheap (b : ℝ) (r : Raw ℚ S) :=
  TP (r.lay.map put) (fun i => (r.val i : ℂ)) b
lemma cheap_res {b : ℝ} {r s : Raw ℚ S} (h : Cheap b r) (g : r.obj.Res s.obj) :
    Cheap b s :=
  h.res (Obj.res_obj.mp ((g.map put).base (Rat.castHom ℂ)))
public def Safe (f a b : ℝ) (x : Obj ℚ S) :=
  ∀ r : Raw ℚ S, r.obj = x →
    (∀ i, ShortEntry (a - f * bits r.X) (r.val i)) ∧ Cheap b r
variable {f a b a' b' : ℝ} {x y : Obj ℚ S}
lemma safe {r : Raw ℚ S} (t : ∀ i, ShortEntry (a - f * bits r.X) (r.val i)) (h : Cheap b r) :
    Safe f a b r.obj := by
  intro s g
  refine ⟨fun i => ?_,cheap_res h (g ▸ Obj.Res.refl _)⟩
  by_cases z : s.obj = 0
  · rw [Raw.obj_zero.mp z]
    exact ShortEntry.zero _
  obtain ⟨e,-,v⟩ := Raw.iso_of g z
  rw [v, bits_congr e]
  exact t _
lemma Safe.mul (h : Safe f a b x) (h' : Safe f a' b' y) :
    Safe f (a + a') (b + b') (x * y) := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨s,rfl⟩ := y.exists_rep
  obtain ⟨t,c⟩ := h r rfl
  obtain ⟨t',c'⟩ := h' s rfl
  rw [← Raw.prod_obj]
  apply safe
  · rintro ⟨i,j⟩
    have : Nonempty r.X := ⟨i⟩
    have : Nonempty s.X := ⟨j⟩
    change ShortEntry (_ - _ * bits (r.X × s.X)) (r.val i * s.val j)
    rw [bits_prod, mul_add, add_sub_add_comm]
    exact (t _).mul (t' _)
  · change TP ((r.lay.prod _).map _) _ _
    rw [Layout.map_prod]
    exact (c.tmul c').congr fun i => (Rat.cast_mul ..).symm
lemma Safe.one : Safe f 0 0 1 := by
  rw [← Raw.one_obj]
  apply safe
  · intro i
    rw [bits_subsingleton, mul_zero, sub_zero]
    exact ShortEntry.one
  · exact TP.const ((Raw.one ℚ S).lay.map _) (1 : ℚ)
lemma Safe.mask {r s : Raw ℚ S} (h : Safe 1 a b r.obj) (m : Mask r s) : Safe 0 a b s.obj := by
  obtain ⟨t,c⟩ := h r rfl
  refine safe (fun j => ?_) (cheap_res c m.res)
  obtain ⟨k,-,k01,e⟩ := m
  let := Fintype.ofFinite r.X
  rw [e, finsum_eq_sum_of_fintype]
  apply ShortEntry.mono (ShortEntry.sum (a := a - 1 * bits r.X) _ _) (by linarith)
  intro i
  rcases k01 (i,j) with v|v
  · rw [v, Int.cast_zero, mul_zero]
    exact ShortEntry.zero _
  · rw [v, Int.cast_one, mul_one]
    exact t i
lemma bit : bits (Fin 2) = 1 := by norm_num [bits_eq]
lemma safe_bridge {a b : S} (h : dist (put a) (put b) ≤ 4) : Safe 1 2 4 (bridge a b) := by
  apply safe
  · intro i
    change ShortEntry (2-1*bits (Fin 2 × Fin 2)) (wire (Fin 2) ℚ i)
    norm_num [bits_prod, bit]
    unfold wire
    split
    · exact ShortEntry.one
    · exact ShortEntry.zero _
  · change TP ((Layout.wire ..).map put) (fun i => (wire _ ℚ i : ℂ)) _
    simp only [Layout.wire, Layout.map_prod, Layout.map_atom]
    exact ((tp_wire (put a) (put b) (Fin 2)).mono (by rwa [bit, mul_one])).congr
      fun i => by unfold wire; split <;> simp
public def SafeAt (f : ℝ) (m : ℕ) (x : Obj ℚ S) :=
  Safe f (4*m) (8*m) x
lemma safeAt_mul {m n : ℕ} (h : SafeAt f m x) (g : SafeAt f n y) : SafeAt f (m+n) (x*y) := by
  simpa [SafeAt,mul_add] using Safe.mul h g
lemma safeAt_one : SafeAt f 0 1 := by
  simpa [SafeAt] using Safe.one (f := f)
lemma stocked {m : ℕ} (h : x ∈ stock^m) : SafeAt 1 m x := by
  induction m generalizing x with
  | zero =>
    rw [pow_zero, Set.mem_one] at h
    exact h.symm ▸ safeAt_one
  | succ m ih =>
    rw [pow_succ] at h
    obtain ⟨y,hy,z,hz,rfl⟩ := h
    apply safeAt_mul (ih hy)
    unfold SafeAt
    rw [show 4 * ((1:ℕ):ℝ) = 2+2 by norm_num, show 8 * ((1:ℕ):ℝ) = 4+4 by norm_num]
    obtain ⟨h₁,h₂,h₃,h₄,-⟩ := distdata
    rcases hz with (rfl|hz)
    · exact (safe_bridge (by linarith)).mul (safe_bridge (by linarith))
    · obtain rfl : z = Side₂ := hz
      exact (safe_bridge h₃.le).mul (safe_bridge h₄.le)
public def alphabet : Alpha ℚ S := {p | SafeAt 0 p.1 p.2}
lemma receives : Receives alphabet stock := by
  intro m _ x hx
  obtain ⟨r,rfl⟩ := x.exists_rep
  refine ⟨r,rfl,fun n _ s h => Safe.mask (stocked ?_) h⟩
  rw [Raw.power_obj, pow_mul]
  exact Set.pow_mem_pow hx
lemma safe_word {n : ℕ} (h : x ∈ Words alphabet n) : SafeAt 0 n x :=
  word_induction h safeAt_one (fun _ _ _ g => g) (fun _ _ _ _ => safeAt_mul)
public abbrev X := diagonal.X
public abbrev I (n : ℕ) := Fin n → X
public abbrev layout : Layout Plane X := diagonal.lay.map put
public abbrev Y : X → ℂ := tmul (wire (Fin 2) ℂ) (wire (Fin 2) ℂ)
public abbrev Yn (n : ℕ) : I n → ℤ := tpow (tmul (wire (Fin 2) ℤ) (wire (Fin 2) ℤ)) n
variable {n : ℕ}
lemma bitsI (n) : bits (I n) = 4*n := by
  change bits (Fin n → (Fin 2 × Fin 2) × Fin 2 × Fin 2) = _
  simp only [bits_fun,bits_prod,bit,Nat.card_fin]
  ring
lemma cardI (n) : (Fintype.card (I n) : ℝ) = 2 ^ (4*n) := by
  rw [← rpow_bits, bitsI, ← Real.rpow_natCast]
  norm_cast
lemma target : IsTarget layout Y 10 := by
  have z := (IsTarget.wire (put 0) (put 2) (Fin 2)).prod
    (IsTarget.wire (put 1) (put 3) (Fin 2))
  obtain ⟨-,-,-,-,d,d'⟩ := distdata
  rw [d,d',bit, mul_one, show (5+5:ℝ) = 10 by norm_num] at z
  change IsTarget (((Layout.wire ..).prod (Layout.wire ..)).map put) _ _
  simpa only [Layout.wire,Layout.map_prod,Layout.map_atom] using z
lemma YnQ (i : I n) : (Yn n i : ℚ) = (diagonal.power n).val i := by
  change _ = tpow (tmul (wire _ ℚ) (wire _ ℚ)) n i
  simp [Yn,tpow,wire,apply_ite]
  refine Finset.prod_congr rfl fun _ _ => ?_
  split_ifs <;> rfl
lemma YnC (i : I n) : (Yn n i : ℂ) = tpow Y n i := by
  simp [Yn,Y,tpow,wire,apply_ite]
  refine Finset.prod_congr rfl fun _ _ => ?_
  split_ifs <;> rfl
lemma width (n) : Width (layout.pow n).supp 7 := by
  obtain ⟨a,b,c,d,-⟩ := distdata
  have h := width_quad (put 0) (put 1) (put 2) (put 3)
  rw [dist_comm (put 3),dist_comm (put 1),a,b,c,d] at h
  norm_num at h
  apply h.subset
  refine (layout.supp_pow n).trans ?_
  rw [layout, Layout.supp_map]
  rintro _ ⟨i,-,rfl⟩
  fin_cases i <;> simp
public def GoodSpace (n : ℕ) (V : Submodule ℂ (I n → ℂ)) :=
  ∀ t ∈ V, TP (layout.pow n) t (9*n)
public def gap (n : ℕ) (V : Submodule ℂ (I n → ℂ)) :=
  ¬ ∃ z d : I n → ℤ, (fun i => (z i : ℂ)) ∈ V ∧
      ∀ i, |(Yn n i : ℝ) - z i / (↑((2:ℤ)^(22*n)) : ℝ) - ↑((2:ℤ)^(400*n)) * d i| ≤
        (Fintype.card (I n) : ℝ)^2 / 2^(13*n)
lemma far [RobustPrice] : ∀ᶠ n in atTop, ∀ V, GoodSpace n V → gap n V := by
  filter_upwards [RobustPrice.obstruction target (u := 22) (v := 400) (g := 1) (h := 18)
    (by norm_num) (by norm_num) (by norm_num)] with n h
  rintro V good ⟨z,d,mem,close⟩
  apply h
  refine ⟨(fun i => z i / (2:ℂ)^(22*n)), (fun i => (2:ℂ)^(400*n) * d i),
    ?_, ?_, fun i => ⟨_,rfl⟩, fun i => ⟨_,rfl⟩, ?_⟩
  · rw [show (10-1:ℝ)=9 by norm_num]
    apply good
    simp only [div_eq_inv_mul]
    exact V.smul_mem _ mem
  · exact (tp_format (width n) _).mono (by rw [bitsI]; linarith)
  · refine le_trans (Finset.sum_le_sum (g := fun _ =>
      (Fintype.card (I n) : ℝ)^2 / 2^(13*n)) fun i _ => ?_) ?_
    · have t := close i
      rw [← Real.norm_eq_abs, ← Complex.norm_real] at t
      push_cast at t
      rwa [← YnC]
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cardI, ← mul_div_assoc,
        ← pow_mul, ← pow_add, inv_eq_one_div,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add,
        show 4*n + 4*n*2 + n = 13*n by omega]
lemma needle [Arith.TransferLaws] (hn : 0 < n)
    (V : Submodule ℂ (I n → ℂ)) (h : gap n V) :
    ∃ f : I n → ℚ, (∀ i, ShortEntry (413*n) (f i)) ∧
      ∑ i, f i * (diagonal.power n).val i ≠ 0 ∧
      ∀ w : I n → ℚ, (∀ i, ShortEntry (4*n) (w i)) → (fun i => (w i : ℂ)) ∈ V →
        ∑ i, f i * w i = 0 := by
  obtain ⟨f,b,ne,ann⟩ := Dual.mesh_separate V (Yn n) (2^(22*n)) (2^(400*n))
    (by positivity) (by positivity) (2^(13*n)) (2^(4*n)) (by positivity)
    (by rw [cardI, ← pow_add, ← pow_add]; push_cast
        exact pow_lt_pow_right₀ (by norm_num) (by omega)) h
  refine ⟨(fun i => f i),fun i => ShortEntry.int _ ((b i).trans ?_),?_,fun w t m => ?_⟩
  · push_cast
    rw [← pow_add, ← Real.rpow_natCast]
    push_cast
    exact le_of_eq (by ring_nf)
  · rw [← show (fun i => (Yn n i : ℚ)) = (diagonal.power n).val from funext YnQ]
    unfold dotProduct at ne
    beta_reduce
    exact_mod_cast ne
  · have p := ann (fun i => (w i : qbar))
      (fun i => (t i inferInstance).1.map ((Rat.castHom qbar).toIntAlgHom))
      (fun σ i => by
        rw [map_ratCast, ← Real.rpow_natCast]
        push_cast
        exact (t i inferInstance).2 (Rat.castHom ℂ))
      (fun σ => by simpa only [Function.comp_def,map_ratCast] using m)
    apply (Rat.castHom qbar).injective
    simpa [dotProduct] using p
lemma nonTree [Arith.TransferLaws] [RobustPrice] :
    ∃ p : Price ℚ S, NonTree p.d := by
  by_contra! h
  obtain ⟨D,-,sub,bought⟩ := (buy h).mask live receives 413 (by norm_num) (1/8) (by norm_num)
  obtain ⟨n,hn,gaps,tk⟩ := ((eventually_gt_atTop 0).and (far.and bought)).exists
  rw [one_mul, zero_add] at tk
  obtain ⟨W,card,mem,test⟩ := tk (I n) (diagonal.power n).lay (diagonal.power n).val
    (diagonal.power_obj n)
  have hm (w) (hw : w ∈ W) :
      (∀ i, ShortEntry (4*n) (w i)) ∧ TP (layout.pow n) (fun i => (w i : ℂ)) (8*n) := by
    obtain ⟨t,p⟩ := safe_word (words_mono sub (mem w hw)) _ rfl
    rw [zero_mul, sub_zero] at t
    change TP ((Layout.pi (fun _ => diagonal.lay)).map _) _ _ at p
    rw [Layout.map_pi] at p
    exact ⟨t,p⟩
  let G (w : W) (i : I n) := (w.val i : ℂ)
  let V := Submodule.span ℂ (Set.range G)
  have good : GoodSpace n V := by
    intro z m
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp m
    rw [Finset.sum_fn]
    apply (TP.sum (width n) (fun w : W => (hm _ w.2).2.smul (c w))).mono
    have b : bits W ≤ 1/8*n := by
      cases isEmpty_or_nonempty (↥W)
      · rw [bits_subsingleton]; positivity
      · rwa [bits_le_iff, Fintype.card_coe]
    linarith
  obtain ⟨f,t,ne,ann⟩ := needle hn V (gaps _ good)
  exact ne (test f t fun w m => ann w (hm _ m).1
    (Submodule.subset_span (Set.mem_range_self (⟨w,m⟩ : W))))
end Square
lemma plane [Arith.TransferLaws] [RobustPrice] [PriceGeometry] (K : Type) [Field K] [CharZero K] :
    ∃ q : Price K Plane, q.d = dist := by
  obtain ⟨p,h⟩ := Square.nonTree
  have : Cube.Geodesic.Geometry ℚ := ⟨wirelaws (Rat.castHom ℂ), Price.compact, stretch⟩
  obtain ⟨u,e⟩ := Cube.Geodesic.plane p h
  obtain ⟨q,g⟩ := extend_field (Rat.castHom K) u
  exact ⟨q, (extended_d _ u q g).trans e⟩
theorem of_estimates [Arith.TransferLaws] [RobustPrice] [PriceGeometry] :
    Laws where
  splice := splice
  compare := AsymptoticOrder.of_prices
  wirelaws := wirelaws
  stretch := stretch
  plane K := plane K
  compact := Price.compact
  lift := extend_field
  profile := profile
  summation p := p.summation
  wire p a b _ := p.edge a b
  label p := fun g _ => p.label g
  width_mono p := fun _ _ => p.width_mono
  d_width p := p.d_width
  width_star p := p.width_star
  cost p r := p.cost r
  colocate := Price.colocate
  move := Price.move
end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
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

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.TensorHeight ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
open OAI.NumberTheory.Transcendence Tensor Diagonal WireGeometry
open OAI.NumberTheory.Transcendence.Schanuel
private theorem noCrossing : NoCrossing := by
  have panels := @HasPanelCert.assemblyStep HasNames.assemblyStep
  have compression := @PatchImpliesCompression.assemblyStep panels
    HasOpenLift.assemblyStep SparseGenus.assemblyStep HasSeparator.assemblyStep
  have meso := @HasMeso.assemblyStep Graded.Numeric.assemblyStep
  have phaseA := @CompressionImpliesPhaseA.assemblyStep SparseGenus.assemblyStep meso
  exact NoCrossing.assemblyStep Host.assemblyStep CrossingImpliesPatch.assemblyStep
    compression phaseA Recut.assemblyStep
theorem heightObstruction : TensorHeight.HeightObstruction := by
  have block := @Tropical.assemblyStepBlock PriceGeometry.assemblyStep
    MetricResults.assemblyStep noCrossing
  have laws := @TensorPrice.of_estimates Arith.TransferLaws.assemblyStep
    (@RobustPrice.assemblyStep block) PriceGeometry.assemblyStep
  exact TensorHeight.HeightObstruction.of_estimates laws (@Cube.of_estimates laws)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Close ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
open OAI.NumberTheory.Transcendence.Schanuel
theorem exists_price : HeightInput := by
  intro K _ h
  obtain ⟨H, ho, ht⟩ := exists_of_heightObstruction heightObstruction K h
  exact ⟨H, archOnly_height ho, ht⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Global ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
theorem Price.localProductFormula : Price.LocalProductFormula :=
  Envelope.localProductFormula_of_height Price.Height.exists_price
theorem ColdPrice.exists_pf (A : Type)
    [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A] :
    ∃ H : ColdPrice A, H.ProductFormula :=
  Price.localProductFormula.global
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Theorem ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField Primes OAI.NumberTheory.Transcendence.Tensor Real
namespace Activation
section
variable {K : Type} [Field K] [NumberField K] (Q : DigitPrime K)
  {E ι : Type} {n : ℕ}
private lemma withFinal_conj [Finite ι] (V : View Plane E) (lows : ι → Low Q E)
    (y : Fin n → E → 𝓞 K) (g : Gal(K/ℚ)) :
    V.withFinal lows (g • y) = V.withFinal lows y := by
  apply View.ext; intro s e e'
  simp only [View.withFinal, View.rel_sup, View.rel_copy, funext_iff, Pi.smul_apply,
    smul_left_cancel_iff]
private lemma height_bounds (sa : ScaleParams) (s : Scale Q.q sa) (C : ℕ) :
    let h := High.height s (Module.finrank ℚ K) C
    0 ≤ h ∧ h ≤ (Q.c + C) * s.m := by
  change _ ∧ s.m * Q.c + C * _ ≤ (Q.c + C) * s.m
  have hm : (1 : ℝ) ≤ s.m := by exact_mod_cast s.m_pos
  constructor
  · change 0 ≤ s.m * Q.c + C * √(log s.m)
    have := Q.c_pos
    positivity
  · rw [add_mul, mul_comm (s.m : ℝ)]
    gcongr
    exact (Real.sqrt_le_sqrt (Real.log_le_self (by linarith))).trans
      (Real.sqrt_le_self_iff.mpr (.inr hm))
end
private lemma residue {K A : Type} [Field K] [NumberField K] [Field A]
    {H : ColdPrice A} {i : K →+* A} (hPF : H.ProductFormulaAt i) {p : ℕ} [Fact p.Prime]
    (ρ : 𝓞 K →+* ZMod p) :
    ∃ J : ColdPrice (ZMod p), Extraction.IsReduction (H.global i) ρ J :=
  hPF.exists_reduction ρ (ZMod.ringHom_surjective ρ)
private theorem estimate [Extraction.Law] (low : LowSensors.Law) (high : High.Law)
    {K A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
    (cheb : Chebotarev K) (Q : DigitPrime K)
    (H : ColdPrice A) (i : K →+* A) (hPF : H.ProductFormulaAt i)
    (J : ColdPrice (ZMod Q.q)) (hJ : Extraction.IsReduction (H.global i) Q.res J)
    (sa : ScaleParams) (g : Gal(K/ℚ)) (C : ℕ) :
    ∀ᶠ s in Scale.large Q.q sa, s.Excess g →
    ∀ {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K},
      Admissible Q s C V lows y →
      gain (H.restrict i) J V lows y ≤ 5 := by
  obtain ⟨D, hD, stage⟩ := high K cheb Q.q sa C
  have ext := Extraction.Law.extract K (Q.c + C) D 1
    (add_nonneg Q.c_pos.le (Nat.cast_nonneg _)) hD.le zero_lt_one
  filter_upwards [low Q sa C, stage, Scale.tendsto_m_real.eventually cheb.auxPrime,
    Scale.tendsto_m.eventually ext] with s low' stage' aux ext'
  intro excess E _ _ ι _ n _ V lows y adm
  obtain ⟨p, hp, hp', hs⟩ := aux
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨ρ⟩ := hs.exists_map
  obtain ⟨J', hJ'⟩ := residue hPF ρ
  obtain ⟨S, hS, hc, cover, cert⟩ := low' (H.global i) adm
  have hz (j : Fin n) (e : E) :
      WidthLE ((g • y) j e) (High.height s (Module.finrank ℚ K) C) :=
    (adm.height j e).map (MulSemiringAction.toRingHom _ _ g)
  obtain ⟨h0, hw⟩ := height_bounds Q sa s C
  obtain ⟨T, hST, cover', hT⟩ := stage' g excess p.val p.property.one_lt hp'
    H i hPF V (g • y) S h0 hz hc (cert g)
  have bound := ext' H i Q J hJ p.val ρ J' hJ' hp V lows (g • y) T
    (fun a => (cover a).mono hST) cover' (fun j e => (hz j e).mono hw)
  rw [withFinal_conj] at bound
  rw [gain, H.restrict_center, div_le_iff₀ (by exact_mod_cast NeZero.pos n)]
  change _ ≤ H.center V + _ + _ at hS
  linarith only [hS, hT, bound]
end Activation
open Activation
theorem arithmeticBound : ArithmeticBound := by
  have := Mask.law
  have := LocalData.envelope
  have := Sensors.law
  have := Gain.law
  have := Extraction.law
  have low : LowSensors.Law := LowSensors.law Transfer.transfer
  have high : High.Law := High.law
  obtain ⟨H, hPF⟩ := @ColdPrice.exists_pf (AlgebraicClosure ℚ) _ _
    (AlgebraicClosure.isAlgebraic ℚ)
  intro K _ _ _ cheb Q
  let i := (IsAlgClosed.lift : K →ₐ[ℚ] AlgebraicClosure ℚ).toRingHom
  obtain ⟨J, hJ⟩ := residue (hPF i) Q.res
  exact ⟨H.restrict i, J, fun sa g C =>
    ⟨5, estimate low high cheb Q H i (hPF i) J hJ sa g C⟩⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.Transcendence.Torsion.ZHat ===
section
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
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Cyclo.Auxiliary ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open NumberField
variable {K : Type*} [Field K] [NumberField K]
namespace Idele
public def cycloHat : Idele K →* ZHat where
  toFun x p := cyclo p.val x
  map_one' := by funext; simp
  map_mul' x y := by funext; simp
@[simp] lemma cycloHat_apply (x : Idele K) (p : Nat.Primes) :
    cycloHat x p = cyclo p.val x := rfl
lemma continuous_cycloHat : Continuous (cycloHat (K := K)) :=
  continuous_pi fun p => Units.continuous_val.comp (continuous_cyclo p.val)
variable (m : ℕ) [NeZero m]
public def cycloMod : Idele K →* (ZMod m)ˣ :=
  ((ZHat.mod m).toMonoidHom.comp cycloHat).toHomUnits
lemma continuous_cycloMod : Continuous (cycloMod m (K := K)) :=
  Units.continuous_iff.mpr ⟨(ZHat.continuous_mod m).comp continuous_cycloHat,
    ((ZHat.continuous_mod m).comp continuous_cycloHat).comp continuous_inv⟩
@[simp] lemma cycloMod_diag (x : Kˣ) : cycloMod m (diag x) = 1 := by
  apply Units.ext
  have : cycloHat (diag x) = 1 := by funext; simp
  change ZHat.mod m (cycloHat _) = _
  rw [this, map_one]
  rfl
lemma cycloMod_inf_neg_one {v : InfinitePlace K} (hv : v.IsReal) :
    cycloMod m (single (.inf v) (-1)) = -1 := by
  have : cycloHat (single (.inf v) (-1)) = -1 := by funext; simp [cyclo_inf_neg_one _ hv]
  apply Units.ext
  change ZHat.mod m (cycloHat _) = _
  rw [this, map_neg, map_one]
  rfl
lemma cycloMod_away {v : FinPlace K} (hv : ¬ v.resPrime.val ∣ m)
    {x : v.place.Completionˣ} (hx : v.ord x = 1) :
    (cycloMod m (single _ x) : ZMod m) = v.asIdeal.absNorm := by
  change ZHat.mod m (cycloHat _) = _
  rw [← map_natCast (ZHat.mod m), ZHat.mod_eq, ZHat.dvd_iff]
  intro p
  simp only [Pi.sub_apply, Pi.natCast_apply, cycloHat_apply]
  by_cases h : v.resPrime.val = p.val
  · apply IsUnit.dvd
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact p.property.coprime_iff_not_dvd.mpr (h ▸ hv)
  · have e : (cyclo p.val (single _ x) : ℤ_[p.val]) = v.asIdeal.absNorm := by
      apply Subtype.ext
      rw [cyclo_away h, hx, zpow_one, PadicInt.coe_natCast]
    rw [e, sub_self]
    exact dvd_zero _
end Idele
namespace CFT
variable (K) in
public def cycloHecke {m : ℕ} [NeZero m] (φ : (ZMod m)ˣ →* qbar) : Hecke K where
  toMonoidHom := φ.comp (Idele.cycloMod m)
  isOpen_ker := (isOpen_discrete {x | φ x = 1}).preimage (Idele.continuous_cycloMod m)
  principal x := by change φ (Idele.cycloMod m _) = 1; simp
lemma cycloHecke_apply {m : ℕ} [NeZero m] (φ : (ZMod m)ˣ →* qbar) (x : Idele K) :
    cycloHecke K φ x = φ (Idele.cycloMod m x) := rfl
theorem CycloAux.assemblyStep : CycloAux where
  exists_cyclo K _ m _ φ := by
    refine ⟨cycloHecke K φ, ?_, ?_⟩
    · intro v hv x hx z hz
      have h : Idele.cycloMod m (Idele.single _ x) = z :=
        Units.ext ((Idele.cycloMod_away m hv hx).trans hz.symm)
      rw [Hecke.component_apply, cycloHecke_apply, h]
    · intro v hv
      rw [Hecke.parity, Hecke.component_apply, cycloHecke_apply, Idele.cycloMod_inf_neg_one m hv]
end CFT
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Torsion.Tate ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
public def cycHatVal (g : GQ) : ZHat :=
  ZHat.lift (fun n => modCyc n g) fun _ _ h => cast_modCyc h g
lemma mod_cycHatVal (n : ℕ) [NeZero n] (g : GQ) :
    ZHat.mod n (cycHatVal g) = modCyc n g :=
  ZHat.mod_lift _ _ ⟨n, NeZero.pos n⟩
public def cycHat : GQ →* ZHatˣ :=
  MonoidHom.toHomUnits
    { toFun := cycHatVal
      map_one' := ZHat.eq_of_mod fun n _ => by simp [mod_cycHatVal]
      map_mul' := fun _ _ => ZHat.eq_of_mod fun n _ => by simp [mod_cycHatVal] }
lemma mod_cycHat (n : ℕ) [NeZero n] (g : GQ) :
    ZHat.mod n (cycHat g) = modCyc n g :=
  mod_cycHatVal n g
lemma continuous_cycHat : Continuous cycHat := by
  have hc : Continuous (Units.val ∘ cycHat) := by
    refine ZHat.continuous_iff.mpr fun n => ?_
    simp_rw [Function.comp_def, mod_cycHat]
    exact ((isLocallyConstant_modCyc n).comp Units.val).continuous
  refine Units.continuous_iff.mpr ⟨hc, ?_⟩
  simp_rw [← map_inv]
  exact hc.comp continuous_inv
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Local.CycBridge ===
section
section
namespace OAI.NumberTheory.Transcendence.Arith.Local
lemma cycQ_toZModPow (p : ℕ) [Fact p.Prime] (g : GQ) (n : ℕ) :
    PadicInt.toZModPow n (cycQ p g).val = (modCyc (p^n) g).val := by
  rw [modCyc_apply]
  exact cyclotomicCharacter.toZModPow ..
lemma proj_cycHat (p : Nat.Primes) (g : GQ) :
    ZHat.proj p (cycHat g) = cycQ p.val g := by
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  rw [cycQ_toZModPow, ZHat.proj_apply, ← ZHat.mod_prime_pow, mod_cycHat]
lemma cycHat_apply (g : GQ) (p : Nat.Primes) :
    (cycHat g).val p = cycQ p.val g :=
  proj_cycHat p g
end OAI.NumberTheory.Transcendence.Arith.Local
end
end

namespace OAI.ERH
public def _m13 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] [OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Laws] (c : OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge K ι), ∃ A r, OAI.NumberTheory.Transcendence.Schanuel.Cube.Challenge.Ready c A r
end OAI.ERH

namespace OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.ERH._m13
def H2 : Prop := OAI.ERH._m1 → OAI.ERH._m2 → OAI.ERH._m3 → OAI.ERH._m4 → OAI.ERH._m5 → OAI.ERH._m6 → OAI.ERH._m7 → OAI.ERH._m8 → OAI.ERH._m9 → OAI.ERH._m10 → OAI.ERH._m11 → OAI.ERH._m12 → OAI.ERH._m13 → ∀ (K : Type) [Field K] [NumberField K], ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧ (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧ (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)

theorem main : H1 → H2 → OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hm10 hm11 hm12 => h2 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hm10 hm11 hm12 h1

end OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
