import OMAReductions.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Label.ReadEquiv ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
namespace Shares
variable {E F G H : Type} [AddCommGroup G] [AddCommGroup H]
public def mapBase {ι : Type} (f : F → E) {x : E → G} :
    Shares ι (x ∘ f) → Shares ι x :=
  fun a => ⟨f a.base, a.part, a.sum_part⟩
@[simp] lemma mapBase_base {ι : Type} (f : F → E) {x : E → G} (a : Shares ι (x ∘ f)) :
    (mapBase f a).base = f a.base := rfl
@[simp] lemma mapBase_part {ι : Type} (f : F → E) {x : E → G} (a : Shares ι (x ∘ f)) :
    (mapBase f a).part = a.part := rfl
lemma mapBase_surjective {ι : Type} {f : F → E} (hf : Function.Surjective f) (x : E → G) :
    Function.Surjective (mapBase f : _ → Shares ι x) := by
  rintro ⟨e, p, hp⟩
  obtain ⟨a, rfl⟩ := hf e
  exact ⟨⟨a, p, hp⟩, rfl⟩
public def swap (ι κ : Type) (x : E → G) (y : E → H) :
    Shares κ (fun a : Shares ι x => y a.base) ≃
      Shares ι (fun a : Shares κ y => x a.base) where
  toFun a := ⟨⟨a.base.base, a.part, a.sum_part⟩, a.base.part, a.base.sum_part⟩
  invFun b := ⟨⟨b.base.base, b.part, b.sum_part⟩, b.base.part, b.base.sum_part⟩
  left_inv _ := rfl
  right_inv _ := rfl
public def prod (ι : Type) (x : E → G) (F : Type) :
    Shares ι (fun e : E × F => x e.1) ≃ Shares ι x × F where
  toFun a := (⟨a.base.1, a.part, a.sum_part⟩, a.base.2)
  invFun b := ⟨(b.1.base, b.2), b.1.part, b.1.sum_part⟩
  left_inv _ := rfl
  right_inv _ := rfl
public def subtract {ι : Type} [Finite ι] {x : E → G}
    (u : ι → E → G) (hu : ∀ e, ∑ᶠ i, u i e = x e) :
    Shares ι x ≃ E × Shares ι (fun _ : Unit => (0 : G)) where
  toFun a := (a.base, ⟨(), fun i => a.part i - u i a.base, by
    cases nonempty_fintype ι
    rw [finsum_eq_sum_of_fintype, Finset.sum_sub_distrib, ← finsum_eq_sum_of_fintype,
      ← finsum_eq_sum_of_fintype, a.sum_part, hu, sub_self]⟩)
  invFun b := ⟨b.1, fun i => b.2.part i + u i b.1, by
    cases nonempty_fintype ι
    rw [finsum_eq_sum_of_fintype, Finset.sum_add_distrib, ← finsum_eq_sum_of_fintype,
      ← finsum_eq_sum_of_fintype, b.2.sum_part, hu, zero_add]⟩
  left_inv a := Shares.ext rfl (funext fun i => sub_add_cancel ..)
  right_inv b := Prod.ext rfl (Shares.ext rfl (funext fun i => add_sub_cancel_right ..))
end Shares
namespace View
variable {ι κ E F G H : Type} [Finite ι] [Finite κ] [AddCommGroup G] [AddCommGroup H]
lemma read_comap (f : F → E) (V : View Plane E) (x : E → G) (s : ι → Finset Plane) :
    (V.comap f).read (x ∘ f) s = (V.read x s).comap (Shares.mapBase f) := rfl
lemma read_swap (V : View Plane E) (x : E → G) (s : ι → Finset Plane)
    (y : E → H) (t : κ → Finset Plane) :
    (V.read x s).read (fun a => y a.base) t =
      ((V.read y t).read (fun b => x b.base) s).comap (Shares.swap ι κ x y) := by
  apply View.ext; intro _ _ _
  simp only [rel_read, rel_comap]
  exact ⟨fun ⟨⟨h, hx⟩, hy⟩ => ⟨⟨h, hy⟩, hx⟩, fun ⟨⟨h, hy⟩, hx⟩ => ⟨⟨h, hx⟩, hy⟩⟩
lemma read_prod (V : View Plane E) (W : View Plane F) (x : E → G)
    (s : ι → Finset Plane) :
    (V.prod W).read (fun a => x a.1) s =
      ((V.read x s).prod W).comap (Shares.prod ι x F) := by
  apply View.ext; intro _ _ _
  simp only [rel_read, rel_prod, rel_comap]
  exact ⟨fun ⟨⟨h, w⟩, hx⟩ => ⟨⟨h, hx⟩, w⟩, fun ⟨⟨h, hx⟩, w⟩ => ⟨⟨h, w⟩, hx⟩⟩
lemma read_subtract (V : View Plane E) (x : E → G) (s : ι → Finset Plane)
    (u : ι → E → G) (hu : ∀ e, ∑ᶠ i, u i e = x e)
    (h₀ : ∀ i, V.Has 0 (u i)) (h : ∀ i t, t ∈ s i → V.Has t (u i)) :
    V.read x s =
      (V.prod ((⊥ : View Plane Unit).read (fun _ => (0 : G)) s)).comap (Shares.subtract u hu) := by
  apply View.ext; intro t a b
  simp only [rel_read, rel_prod, rel_comap, rel_bot, true_and]
  constructor
  · rintro ⟨hV, ha, ht⟩
    refine ⟨hV, ?_, fun i hi => congrArg₂ (· - ·) (ht i hi) (h i t hi hV)⟩
    rintro rfl
    exact funext fun i => congrArg₂ (· - ·) (congrFun (ha rfl) i) (h₀ i hV)
  · rintro ⟨hV, ha, ht⟩
    change V.rel t a.base b.base at hV
    refine ⟨hV, ?_, ?_⟩
    · rintro rfl
      funext i
      have e : a.part i - u i a.base = b.part i - u i b.base := congrFun (ha rfl) i
      rw [h₀ i hV] at e
      exact sub_left_inj.mp e
    · intro i hi
      have e : a.part i - u i a.base = b.part i - u i b.base := ht i hi
      rw [h i t hi hV] at e
      exact sub_left_inj.mp e
end View
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Restriction ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
variable {S K A E : Type} [Field K] [Field A] {W : Finset S → ℝ}
    {v : AbsoluteValue A ℝ} {w : AbsoluteValue K ℝ} [Finite E]
lemma Price.restrict_cost (p : Price W v) (i : K →+* A) (h : ∀ x, v (i x) = w x)
    (V : View S E) (T : E → K) :
    (p.restrict i h).cost V T = p.cost V (i ∘ T) := by
  simp only [cost, restrict_val, View.expand_hom]
lemma Price.restrict_center [Zero S] (p : Price W v) (i : K →+* A) (h : ∀ x, v (i x) = w x)
    (V : View S E) :
    (p.restrict i h).center V = p.center V := by
  rw [center, center, restrict_cost, show i ∘ (1 : E → K) = 1 from funext fun _ => map_one i]
lemma ColdPrice.restrict_cost (p : ColdPrice A) (i : K →+* A)
    (V : View Plane E) (T : E → K) :
    (p.restrict i).cost V T = p.cost V (i ∘ T) := by
  simp only [ColdPrice.restrict, Price.restrict_cost]
lemma ColdPrice.restrict_center (p : ColdPrice A) (i : K →+* A)
    (V : View Plane E) :
    (p.restrict i).center V = p.center V := by
  simp only [ColdPrice.restrict, Price.restrict_center]
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.LinearView ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal
variable {S : Type}
public def observe {X I G : Type} [Finite I] (s : I → S) (L : I → X → G) : View S X :=
  View.join (fun i => View.copy (s i) (L i))
public def LinearView {A G : Type} [Fintype A] [AddCommGroup G] (U : View S (A → G)) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (s : I → S) (L : I → (A → G) → G),
    (∀ i, ∃ c : A → ℤ, ∀ v, L i v = ∑ a, c a • v a) ∧ U = observe s L
variable [Zero S] {K : Type} [Field K] {W : Finset S → ℝ}
public def Bound (p : Price W (trivAV K)) (G : Type) [AddCommGroup G] [Finite G] : Prop :=
  ∀ ⦃E A : Type⦄ [Finite E] [Fintype A] (V : View S E) (T : E → K)
    (x : E → A → G) (U U' : View S (A → G)),
    LinearView U → LinearView U' → V.Has 0 x → U.comap x ≤ V →
    p.cost (V ⊔ U'.comap x) T ≤ p.cost V T + ↑(p.center (U ⊔ U') - p.center U)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor Graded
public structure Graded (K L X I : Type) where
  label : View Plane L
  row : X → Plane
  tap : I → Plane
  score : Deg X I →+ ℝ
  coeff : L → Deg X I → K
namespace Graded
theorem ext {K L X I : Type} {a b : Graded K L X I}
    (h1 : a.label = b.label) (h2 : a.row = b.row) (h3 : a.tap = b.tap)
    (h4 : a.score = b.score) (h5 : a.coeff = b.coeff) : a = b := by
  cases a; cases b; simp only [mk.injEq]; exact ⟨h1, h2, h3, h4, h5⟩
variable {K L X I : Type} (a : Graded K L X I)
public def sector [CommMonoid K] (n : ℕ) (d : Deg X I)
    (x : (Fin n → L) × Word n d) : K :=
  ∏ i, a.coeff (x.1 i) (x.2 i)
variable [Finite X] [Finite I]
public def degreeView : View Plane (Deg X I) :=
  let place (J : Type) [Finite J] (loc : J → Plane) : View Plane (J →₀ ℕ) :=
    (View.pi (fun j => View.atom (loc j) ℕ)).comap (fun f => f)
  (place X a.row).prod (place I a.tap)
@[simp] theorem degreeView_rel (s : Plane) (d e : Deg X I) :
    a.degreeView.rel s d e ↔
      (∀ x, s = a.row x → d.1 x = e.1 x) ∧
      (∀ i, s = a.tap i → d.2 i = e.2 i) := Iff.rfl
public def sectorView (n : ℕ) (d : Deg X I) : View Plane ((Fin n → L) × Word n d) :=
  (a.label.center.pow n).prod ((a.degreeView.pow n).comap Word.val)
variable [Finite L] [Field K] {v : AbsoluteValue K ℝ}
public def cost (p : PlanePrice v) (n : ℕ) (d : Deg X I) : WithBot ℝ :=
  p.cost (a.sectorView n d) (a.sector n d)
public def rate (p : PlanePrice v) (n : ℕ) (d : Deg X I) : ℝ :=
  ((a.cost p n d).unbotD 0 + a.score d) / n
public def pressure (p : PlanePrice v) : EReal :=
  ⨆ (n : ℕ) (_ : 0 < n) (d : Deg X I) (_ : a.sector n d ≠ 0), (a.rate p n d : EReal)
end Graded
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Press ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open Graded
variable {R K L X : Type} [CommRing R] [Field K] (T : Bose R L X)
public def score (t : ℝ) : Deg X T.I →+ ℝ where
  toFun d :=
    (d.2.sum (fun i n => (n : ℝ) * (T.loc i).b) -
      d.1.sum (fun x n => (n : ℝ) * (T.row x).b)) / t
  map_zero' := by simp
  map_add' d e := by
    rw [Prod.fst_add, Prod.snd_add, Finsupp.sum_add_index', Finsupp.sum_add_index']
    · rw [← add_div]
      congr 1; abel
    all_goals simp [add_mul]
public def powers (d : T.I →₀ ℕ) : Signal R L X :=
  d.prod fun i n => T.tap i ^ n
public def graded (t : ℝ) (w : BoseWeight R L X) : Graded R L X T.I where
  label := T.label
  row x := (T.row x).site
  tap i := (T.loc i).site
  score := T.score t
  coeff l d := MvPowerSeries.coeff d.1 (w l * ↑(T.powers d.2 l))
public def press [Finite L] [Finite X] (P : Pricing R K) (t : ℝ)
    (w : BoseWeight K L X := 1) : EReal :=
  ((T.map P.map).graded t w).pressure P.price
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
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
public def splitTaps : Deg X (I ⊕ J) ≃+ Deg X I × (J →₀ ℕ) :=
  (AddEquiv.prodCongr (.refl _) Finsupp.sumFinsuppAddEquivProdFinsupp).trans
    AddEquiv.prodAssoc.symm
@[simp] lemma splitTaps_row (d : Deg X (I ⊕ J)) : (splitTaps d).1.1 = d.1 := rfl
@[simp] lemma splitTaps_tap (d : Deg X (I ⊕ J)) (i : I) :
    (splitTaps d).1.2 i = d.2 (.inl i) := rfl
@[simp] lemma splitTaps_new (d : Deg X (I ⊕ J)) (j : J) :
    (splitTaps d).2 j = d.2 (.inr j) := rfl
lemma splitTaps_symm (d : Deg X I × (J →₀ ℕ)) :
    splitTaps.symm d = (d.1.1, d.1.2.sumElim d.2) := rfl
public def splitTap : Deg X (I ⊕ Unit) ≃+ Deg X I × ℕ :=
  splitTaps.trans (AddEquiv.prodCongr (.refl _) (Finsupp.uniqueAddEquiv ()))
@[simp] lemma splitTap_row (d : Deg X (I ⊕ Unit)) : (splitTap d).1.1 = d.1 := rfl
@[simp] lemma splitTap_tap (d : Deg X (I ⊕ Unit)) (i : I) :
    (splitTap d).1.2 i = d.2 (.inl i) := rfl
@[simp] lemma splitTap_new (d : Deg X (I ⊕ Unit)) :
    (splitTap d).2 = d.2 (.inr ()) := rfl
lemma splitTap_symm (d : Deg X I × ℕ) :
    splitTap.symm d = (d.1.1, d.1.2.sumElim (Finsupp.single () d.2)) := rfl
variable {Y : Type}
public def splitRows : Deg (X ⊕ Y) I ≃+ Deg X I × (Y →₀ ℕ) :=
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

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {R L X : Type} [CommRing R]
public def Bose.paired (T : Bose R L X) (A J B : Pair) : Bose R L (X ⊕ Bool) :=
  (T.addRows (fun i => cond i B A)).addTap J (Signal.var (.inr false))
namespace LocalData
open Filter
variable {K : Type} [Field K] {p : ℕ}
public def Rel (D : LocalData R K p) (f g : Pricing R K → ℝ → EReal) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop,
    ∀ P H, D.Admissible t P H → f P t ≤ g H t + ε
public def Balanced [Finite X] [Finite L] (D : LocalData R K p)
    (T : Bose R L X) (w : BoseWeight K L X) : Prop :=
  D.Rel (fun P t => T.press P t w) (fun H t => T.press H t w)
public def pairedWeight [Finite X] [CharZero K] (D : LocalData R K p)
    (w : BoseWeight K L X) : BoseWeight K L (X ⊕ Bool) :=
  BoseWeight.rename Sum.inl w *
    D.phase 0 (-Signal.var (.inr false) * Signal.var (.inr true))
end LocalData
end OAI.NumberTheory.ExtendedRiemannHypothesis
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
public class PairedLaw : Prop where
  cancel {R K L X : Type} [CommRing R] [Field K] [CharZero K]
    [Finite X] [Finite L] {p : ℕ} [Fact p.Prime]
    {D : LocalData R K p} {T : Bose R L X} {w : BoseWeight K L X}
    {A J B : Pair} (hJ : J.b < A.b) (hB : -B.b < A.b) :
    D.Balanced (T.paired A J B) (D.pairedWeight w) → D.Balanced T w
namespace Rel
variable {R K : Type} [CommRing R] [Field K] {p : ℕ} {D : LocalData R K p}
  {f g f' g' : Pricing R K → ℝ → EReal}
lemma of_le (h : ∀ t P H, D.Admissible t P H → f P t ≤ g H t) : D.Rel f g :=
  fun _ he => Filter.Eventually.of_forall fun t P H ha =>
    (h t P H ha).trans (le_add_of_nonneg_right (EReal.coe_nonneg.mpr he.le))
lemma mono (h : D.Rel f g)
    (hl : ∀ t P H, D.Admissible t P H → f' P t ≤ f P t)
    (hr : ∀ t P H, D.Admissible t P H → g H t ≤ g' H t) :
    D.Rel f' g' := by
  intro ε he
  filter_upwards [h ε he] with t ht P H ha
  exact (hl t P H ha).trans ((ht P H ha).trans (add_le_add_left (hr t P H ha) _))
lemma sub (h : D.Rel f g) (d : ℝ → ℝ) :
    D.Rel (fun P t => f P t - d t) (fun H t => g H t - d t) := by
  intro ε he
  filter_upwards [h ε he] with t ht P H ha
  simp only [sub_eq_add_neg]
  rw [add_right_comm]
  exact add_le_add_left (ht P H ha) _
end Rel
end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
public def Mask.dummy (M : Mask) (t : ℝ) : ℝ :=
  ∫ x, M.dummyProfile x ∂bose t
namespace Bose
variable {R K L X α : Type} [CommRing R] [Field K] [Finite L] [Finite X]
public def normPress [Finite α] (T : Bose R L X) (P : Pricing R K) (t : ℝ)
    (M : α → Mask) (z : α → Signal R L X)
    (w : BoseWeight K L X := 1) : EReal :=
  (T.masks M z).press P t (BoseWeight.rename Sum.inl w) -
    (↑(∑ᶠ i, (M i).dummy t) : EReal)
lemma normPress_eq [Fintype α] (T : Bose R L X) (P : Pricing R K) (t : ℝ)
    (M : α → Mask) (z : α → Signal R L X) (w : BoseWeight K L X) :
    T.normPress P t M z w =
      (T.masks M z).press P t (BoseWeight.rename Sum.inl w) -
        (↑(∑ i, (M i).dummy t) : EReal) := by
  rw [normPress, finsum_eq_sum_of_fintype]
end Bose
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
variable {R K L α : Type} [CommRing R] [Field K] [Finite α]
public abbrev View.maskBose (V : View Plane L) (M : α → Mask) (x : α → L → R) :=
  (Bose.empty R V).masks M (fun i => Signal.C (x i))
public def Pricing.maskPrice [Finite L] (P : Pricing R K) (t : ℝ) (V : View Plane L)
    (M : α → Mask) (x : α → L → R) : ℝ :=
  ((Bose.empty R V).normPress P t M (fun i => Signal.C (x i))).toReal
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

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open Filter
public abbrev barFilter : Filter ℝ := (Ultrafilter.of atTop : Ultrafilter ℝ)
lemma barFilter_le : barFilter ≤ atTop := Ultrafilter.of_le _
lemma barFilter_pos : ∀ᶠ t in barFilter, 0 < t :=
  (eventually_gt_atTop 0).filter_mono barFilter_le
namespace Sensors
open OAI.NumberTheory.Transcendence.Tensor
variable {R L A : Type} (S : Sensors R L)
public def dummy (t : ℝ) : ℝ := ∑ i, (S.masks i).dummy t
variable [CommRing R] (V : View Plane L)
public abbrev bose := V.maskBose S.masks S.z
variable [Finite L] [Field A] (P : Pricing R A)
public def price (t : ℝ) : ℝ := P.maskPrice t V S.masks S.z
public def bar : ℝ := limUnder barFilter (S.price V P)
end Sensors
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Statement ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
open NumberField OAI.NumberTheory.Transcendence.Tensor
public class Law : Prop where
  extract (K : Type) [Field K] [NumberField K]
    (w C ε : ℝ) (hw : 0 ≤ w) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in Filter.atTop,
      ∀ {A : Type} [Field A] (H : ColdPrice A) (i : K →+* A)
        (Q : DigitPrime K) (J : ColdPrice (ZMod Q.q)),
      IsReduction (H.global i) Q.res J →
      ∀ (p : ℕ) [Fact p.Prime] (ρ : 𝓞 K →+* ZMod p) (J' : ColdPrice (ZMod p)),
      IsReduction (H.global i) ρ J' →
      (m : ℝ) ^ 2 ≤ Real.log p →
      ∀ {E ι : Type} [Finite E] [Nonempty E] [Fintype ι] {n : ℕ}
        (V : View Plane E) (lows : ι → Low Q E) (z : Fin n → E → 𝓞 K)
        (S : Sensors (𝓞 K) E),
      (∀ a, S.Covers (lows a).x Q.q (lows a).v) →
      (∀ j, S.CoversSmall (z j) p (1 / 100) C) →
      (∀ j e, WidthLE (z j e) (w * m)) →
      J.center (V.withFinal lows z) ≤ S.bar V (H.global i) + n * ε
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Eligible ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open Real NumberField Primes OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
variable {K L : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}
public def Eligible (s : Scale q P) (g : Gal(K/ℚ)) (V : View Plane L)
    (S : Sensors (𝓞 K) L) (z : L → 𝓞 K) : Prop :=
  ∀ T : Sensors (𝓞 K) L, (∀ ⦃w t⦄, S.Has w t → T.Has w t) →
    ∃ ρ > 0, ∀ v : FinPlace K, IsFrob v g → s.m < v.resPrime.val →
      ∀ x > (0 : ℝ), x * v.resPrime.val ∈ s.core.carrier →
        ((T.map v.toWhole).bose V).VTag v.resPrime.val s.m (v.toWhole ∘ z)
          (fun f => ∀ y : Plane, 0 < y 0 → |log (y 0) - log x| ≤ ρ → 3 / 4 * y 0 ≤ f y)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.Law ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors
open Filter Topology OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith NumberField Real
public def Charged {K A L : Type} [Field K] [NumberField K] [Field A] [Finite L]
    (S : Sensors (𝓞 K) L) (V : View Plane L) (P : Pricing (𝓞 K) A)
    (U : ℝ) : Prop :=
  ∃ h R d : S.I → ℝ, (∀ j, 0 ≤ h j) ∧ (∀ j, 0 ≤ R j) ∧
    (∀ j l, WidthLE (S.z j l) (h j)) ∧
    (∀ j, (S.tent j).ValidCut (d j)) ∧
    ∀ (T : Sensors (𝓞 K) L) (a : ℝ), 0 ≤ a →
      (S ++ T).bar V P - (S.lower (fun j => a * (h j + R j)) ++ T).bar V P ≤
      a * (U - 4 * ∑ j, exp (-R j) / d j)
public class Law : Prop where
  tendsto {R A L : Type} [CommRing R] [Field A] [Finite L] [Nonempty L]
      (S : Sensors R L) (V : View Plane L) (P : Pricing R A) :
    Tendsto (S.price V P) barFilter (𝓝 (S.bar V P))
  mono {R A L : Type} [CommRing R] [Field A] [Finite L] [Nonempty L]
      (V : View Plane L) (P : Pricing R A) {S T : Sensors R L}
      (h : ∀ j, (∀ x, (S.tent j).W x ≤ 0) ∨ ∃ t, T.Has (S.z j) t ∧
        ∀ x, (S.tent j).W x ≤ max (t.W x) 0) :
    S.bar V P ≤ T.bar V P
  convex {R A L : Type} [CommRing R] [Field A] [Finite L] [Nonempty L]
      (S T : Sensors R L) (V : View Plane L) (P : Pricing R A) :
    ConvexOn ℝ (Set.Ici 0) (fun r => (S ++ T.lower (fun _ => r)).bar V P)
  exists_charged {K A L : Type} [Field K] [NumberField K] [Field A] [Finite L] [Nonempty L]
      (S : Sensors (𝓞 K) L) (V : View Plane L) (P : Pricing (𝓞 K) A) :
    ∃ U, 0 ≤ U ∧ S.Charged V P U
  pf {K A L : Type} [Field K] [NumberField K] [Field A] [Finite L] [Nonempty L]
      {H : ColdPrice A} {i : K →+* A} (hPF : H.ProductFormulaAt i)
      {V : View Plane L} {S T : Sensors (𝓞 K) L} {U h R M c : ℝ}
      {d : T.I → ℝ} {D : Finset (FinPlace K)} {B : D → ℝ}
      (old : S.Charged V (H.global i) U)
      (hh : 0 ≤ h) (hR : 0 ≤ R)
      (hw : ∀ j l, WidthLE (T.z j l) h)
      (cut : ∀ j, (T.tent j).ValidCut (d j))
      (hm : M = ∑ v : D, v.val.place.weight)
      (hM : 0 < M) (hc : 0 < c)
      (hb : ∀ ε > 0, ∀ᶠ t in barFilter,
        ∀ (v : D) (p : H.Sample i (c / t) v) (ht : 0 ≤ c / t),
          (S ++ T).price V (p.pricing ht) t ≤ B v + ε) :
    M * (S ++ T.lower (fun _ => c / M * (h + R))).bar V (H.global i) ≤
      (∑ v : D, v.val.place.weight * B v) + c * (U + 4 * ∑ j, exp (-R) / d j)
variable [Law] {R A L : Type} [CommRing R] [Field A] [Finite L] [Nonempty L]
  (S : Sensors R L)
lemma bar_append_mono (V : View Plane L) (P : Pricing R A) {T T' : Sensors R L}
    (h : ∀ j, (∀ x, (T.tent j).W x ≤ 0) ∨ ∃ t, T'.Has (T.z j) t ∧
      ∀ x, (T.tent j).W x ≤ max (t.W x) 0) :
    (S ++ T).bar V P ≤ (S ++ T').bar V P := by
  apply Law.mono
  rintro (j | j)
  · exact .inr ⟨_, (S.has j).inl _, fun _ => le_max_left ..⟩
  rcases h j with h | ⟨_, h, h'⟩
  · exact .inl h
  · exact .inr ⟨_, h.inr _, h'⟩
lemma bar_append_le (V : View Plane L) (P : Pricing R A) {T : Sensors R L}
    (h : ∀ j x, (T.tent j).W x ≤ 0) :
    (S ++ T).bar V P ≤ S.bar V P := by
  apply Law.mono
  rintro (j | j)
  · exact .inr ⟨_, S.has j, fun _ => le_max_left ..⟩
  · exact .inl (h j)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Statement ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
open NumberField OAI.NumberTheory.Transcendence Tensor Arith Primes
public def Gains {K L : Type} [Field K] [NumberField K]
    (S : Sensors (𝓞 K) L) (V : View Plane L) (z : L → 𝓞 K) (t : Tent)
    (d u goal : ℝ) : Prop :=
  ∃ ρ, 0 < ρ ∧ ∃ δ, 0 < δ ∧
    ∀ s ∈ Set.Icc d u,
    ∃ (D : Finset (FinPlace K)) (n : FinPlace K → ℕ),
      goal ≤ (∑ v ∈ D, v.place.weight * (n v * dLog v.resPrime)) ∧
      ∀ v ∈ D, n v ≤ v.resPrime.val ∧
        ((S.map v.toWhole).bose V).VTag v.resPrime.val (n v) (v.toWhole ∘ z)
          (fun g => ∀ P : Plane, P 0 ∈ Set.Icc d u → |Real.log (P 0) - Real.log s| ≤ ρ →
            t.W (P 0) + δ ≤ g P)
public class Law : Prop where
  activation {K A L : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
      [Finite L] [Nonempty L] {H : ColdPrice A} {i : K →+* A} (hPF : H.ProductFormulaAt i)
      {V : View Plane L} {S T : Sensors (𝓞 K) L} {U h r peak : ℝ} {d u : T.I → ℝ}
      (old : S.Charged V (H.global i) U)
      (hU : 0 ≤ U) (hh : 0 ≤ h) (hr : 0 < r) (hp : 0 < peak)
      (hw : ∀ j l, WidthLE (T.z j l) h)
      (window : ∀ j, (T.tent j).Window (d j) (u j) peak)
      (gain : ∀ j, Gains S V (T.z j) (T.tent j) (d j) (u j) (h + r)) :
    (r / 2) * ((S ++ T).bar V (H.global i) - S.bar V (H.global i)) ≤
      peak * (U + 4 * Real.exp (-(r / 2)) * ∑ j, 1 / d j)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Thermal ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
open NumberField OAI.NumberTheory.Transcendence Tensor Arith Primes Filter
public def Covered {K L : Type} [Field K] [NumberField K] (S : Sensors (𝓞 K) L)
    (V : View Plane L) (v : FinPlace K) (c : ℝ)
    (z : L → 𝓞 K) (plus minus : Tent) : Prop :=
  ∃ α : Type, Finite α ∧
    ∃ (n : α → ℕ) (req : α → PL → Prop) (δ : ℝ), 0 < δ ∧
      (∀ a, n a ≤ v.resPrime.val ∧
        ((S.map v.toWhole).bose V).VTag v.resPrime.val (n a) (v.toWhole ∘ z) (req a)) ∧
      ∀ P : Plane, max 0 (minus.W (P 0)) < plus.W (P 0) → ∃ a,
        plus.W (P 0) ≤ max 0 (minus.W (P 0)) + c * (n a * dLog v.resPrime) ∧
        ∀ g, req a g → plus.W (P 0) + δ ≤ g P
public def Thermal : Prop :=
  ∀ {K A L : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
    [Finite L] [Nonempty L] (H : ColdPrice A) (i : K →+* A) (V : View Plane L)
    (S T : Sensors (𝓞 K) L) (minus : T.I → Tent) (v : FinPlace K) {c : ℝ} (_ : 0 < c),
    (∀ j, Covered S V v c (T.z j) (T.tent j) (minus j)) →
    ∀ ε > 0, ∀ᶠ t in barFilter, ∀ (p : H.Sample i (c / t) v) (ht : 0 ≤ c / t),
      (S ++ T).price V (p.pricing ht) t ≤
        (S ++ { T with tent := minus }).bar V (H.global i) + ε
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Global ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
open NumberField OAI.NumberTheory.Transcendence Tensor Arith Primes Filter Set
open scoped Topology
variable {K L : Type} [Field K] [NumberField K]
variable {V : View Plane L} {S T : Sensors (𝓞 K) L}
variable {peak goal : ℝ} {d u : T.I → ℝ}
private structure Design (S T : Sensors (𝓞 K) L) (V : View Plane L)
    (d : T.I → ℝ) (peak goal : ℝ) where
  Knob : Type
  [fin : Finite Knob]
  region : Set (Knob → ℝ)
  region_mem : region ∈ 𝓝 0
  tent : (Knob → ℝ) → T.I → Tent
  cut {θ} (h : θ ∈ region) (j) : (tent θ j).ValidCut (d j)
  bound {θ} (h : θ ∈ region) (j s) : (tent θ j).W s ≤ peak
  anchor {θ} (h : θ ∈ region) (j s) (hs : 0 < (T.tent j).W s) :
    (T.tent j).W s ≤ (tent θ j).W s
  mono {θ φ} (h : θ ∈ region) (h' : φ ∈ region) (hle : θ ≤ φ) (j s) :
    (tent θ j).W s ≤ (tent φ j).W s
  shift {θ φ} (h : θ ∈ region) (h' : φ ∈ region)
    {r : ℝ} (hr : 0 ≤ r) (hshift : ∀ i, φ i = θ i - r) (j s) :
    ((tent θ j).lower r).W s = (tent φ j).W s
  D : Finset (FinPlace K)
  nonempty : D.Nonempty
  dir : FinPlace K → Knob → ℝ
  gain (i) : goal ≤ ∑ v ∈ D, v.place.weight * dir v i
  cover {θ φ} (h : θ ∈ region) (h' : φ ∈ region)
    (v : FinPlace K) (c : ℝ) (hstep : φ = θ - c • dir v) (j) :
    Covered S V v c (T.z j) (tent θ j) (tent φ j)
local instance _inst_design_fin {K L : Type} [Field K] [NumberField K] {S T : Sensors (𝓞 K) L} {V : View Plane L} {d : T.I → ℝ} {peak goal : ℝ} (D : Design S T V d peak goal) : Finite D.Knob := D.fin
private lemma design [Nonempty T.I] (hp : 0 < peak) (hg : 0 < goal)
    (window : ∀ j, (T.tent j).Window (d j) (u j) peak)
    (gain : ∀ j, Gains S V (T.z j) (T.tent j) (d j) (u j) goal) :
    Nonempty (Design S T V d peak goal) := by
  classical
  choose ρ hρ hex using gain
  choose δ hδ gains using hex
  let P := fun j => (perturb hp (hρ j) (half_pos (hδ j)) (window j)).some
  let Knob := Σ j, (P j).I
  choose E n total cert using fun i : Knob =>
    gains i.1 ((P i.1).center i.2) ((P i.1).center_mem i.2)
  let D := Finset.univ.biUnion E
  let dir (v : FinPlace K) (i : Knob) : ℝ :=
    if v ∈ E i then (n i v : ℝ) * dLog v.resPrime else 0
  have totals (i : Knob) : goal ≤ ∑ v ∈ D, v.place.weight * dir v i := by
    rw [← Finset.sum_subset (s₁ := E i) (s₂ := D)]
    · apply (total i).trans_eq
      exact Finset.sum_congr rfl fun v hv => by simp [dir, hv]
    · intro v hv
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩
    · intro v _ hv; simp [dir, hv]
  have hD : D.Nonempty := by
    let i : Knob := ⟨Classical.ofNonempty, Classical.ofNonempty⟩
    contrapose! hg
    simpa [hg] using totals i
  let slice (θ : Knob → ℝ) (j : T.I) := fun k => θ ⟨j, k⟩
  refine ⟨{
    Knob := Knob
    region := {θ | ∀ j, slice θ j ∈ (P j).region}
    region_mem := eventually_all.mpr fun j => by
      have hc : ContinuousAt (fun θ => slice θ j) 0 :=
        (continuous_pi (fun k => continuous_apply (⟨j, k⟩ : Knob))).continuousAt
      exact hc.eventually (P j).region_mem
    tent θ j := (P j).tent (slice θ j)
    cut h j := (P j).cut (h j)
    bound h j := (P j).bound (h j)
    anchor h j := (P j).anchor (h j)
    mono h h' hle j := (P j).mono (h j) (h' j) (fun _ => hle _)
    shift h h' _ hr hshift j := (P j).shift (h j) (h' j) hr (fun _ => hshift _)
    D := D
    nonempty := hD
    dir := dir
    gain := totals
    cover := ?_
  }⟩
  intro θ φ h h' v c hstep j
  refine ⟨{k : (P j).I // v ∈ E ⟨j, k⟩}, inferInstance,
    fun a => n ⟨j, a.1⟩ v,
    fun a g => ∀ q : Plane, q 0 ∈ Icc (d j) (u j) →
      |Real.log (q 0) - Real.log ((P j).center a.1)| ≤ ρ j →
      (T.tent j).W (q 0) + δ j ≤ g q,
    _, half_pos (hδ j), fun a => cert _ v a.2, ?_⟩
  intro q hq
  obtain ⟨k, loss, hopen⟩ := (P j).loss (h j) (h' j) (q 0)
  have hj : slice θ j k - slice φ j k = c * dir v ⟨j, k⟩ := by
    simp [hstep, slice]
  rw [hj] at loss
  have hv : v ∈ E ⟨j, k⟩ := by
    by_contra hn
    simp only [dir, if_neg hn, mul_zero, sub_nonpos] at loss
    exact hq.not_ge (loss.trans (le_max_right ..))
  simp only [dir, if_pos hv] at loss
  refine ⟨⟨k, hv⟩, (sub_le_iff_le_add'.mp loss).trans (add_le_add_left (le_max_right ..) _), ?_⟩
  obtain ⟨hs, close, hb⟩ := hopen ((le_max_left ..).trans_lt hq)
  intro g hreq
  apply le_trans _ (hreq q hs close)
  linarith only [hb]
theorem law_of_thermal [Sensors.Law] (heat : Thermal) : Law := by
  constructor
  intro K A L _ _ _ _ _ _ H i hPF V S T U h r peak d u old hU hh hr hp hw window gain
  let R := r / 2
  have hR : 0 ≤ R := (half_pos hr).le
  rcases isEmpty_or_nonempty T.I with hempty | hT
  · have hle := S.bar_append_le (T := T) V (H.global i) (fun j => isEmptyElim j)
    rw [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero]
    exact (mul_nonpos_of_nonneg_of_nonpos hR (sub_nonpos.mpr hle)).trans (mul_nonneg hp.le hU)
  obtain ⟨f⟩ := design hp (add_pos_of_nonneg_of_pos hh hr) window gain
  let bent (θ : f.Knob → ℝ) := { T with tent := f.tent θ }
  let P := H.global i
  let B θ := (S ++ bent θ).bar V P
  let C θ t := (S ++ (bent θ).lower (fun _ => t)).bar V P
  have lower : Lowering f.region B C := by
    constructor
    · intro θ hθ φ hφ hle
      exact S.bar_append_mono V P (fun j => .inr
        ⟨_, (bent φ).has j, fun s => le_max_of_le_left (f.mono hθ hφ hle j s)⟩)
    · exact fun _ _ => Sensors.Law.convex ..
    · intro θ φ t hθ hφ ht hs
      apply le_antisymm
      · exact S.bar_append_mono V P (fun j => .inr
          ⟨_, (bent φ).has j, fun s => le_max_of_le_left (f.shift hθ hφ ht hs j s).le⟩)
      · exact S.bar_append_mono V P (fun j => .inr
          ⟨_, ((bent θ).lower (fun _ => t)).has j,
            fun s => le_max_of_le_left (f.shift hθ hφ ht hs j s).ge⟩)
  have hz : ∀ θ ∈ f.region, C θ peak ≤ S.bar V P := by
    intro θ hθ
    apply S.bar_append_le
    intro j s
    change ((f.tent θ j).lower peak).W s ≤ 0
    rw [Tent.W_lower, max_eq_left hp.le]
    exact sub_nonpos.mpr (f.bound hθ j s)
  have hb : ∀ θ ∈ f.region, (S ++ T).bar V P ≤ B θ := by
    intro θ hθ
    apply S.bar_append_mono
    intro j
    refine .inr ⟨_, (bent θ).has j, fun s => ?_⟩
    rcases le_or_gt ((T.tent j).W s) 0 with hs | hs
    · exact le_max_of_le_right hs
    · exact le_max_of_le_left (f.anchor hθ j s hs)
  have : Nonempty f.D := f.nonempty.to_subtype
  let w (v : f.D) := v.val.place.weight
  have mass : 0 < ∑ v, w v :=
    Finset.sum_pos (fun v _ => v.val.place.weight_pos) Finset.univ_nonempty
  have gains : ∀ k, h + R + R ≤ ∑ v, w v * f.dir v k := by
    intro k
    rw [add_assoc, add_halves]
    exact (f.gain k).trans_eq (f.D.sum_attach (fun v => v.place.weight * f.dir v k)).symm
  rw [mul_assoc (4 : ℝ), Finset.mul_sum]
  simp_rw [mul_one_div]
  refine penalty_bound lower f.region_mem hp hz hb (add_nonneg hh hR) hR
    rfl mass (a := fun (v : f.D) => f.dir v) gains ?_
  intro θ hθ
  have hθ' := mem_of_mem_nhds hθ
  have near : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ v : f.D, θ - c • f.dir v ∈ f.region := by
    rw [eventually_all]
    intro v
    have ct : ContinuousAt (fun c : ℝ => θ - c • f.dir v) 0 := by fun_prop
    exact ct.eventually (by simpa)
  filter_upwards [near.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with c step (hc : 0 < c)
  refine Sensors.Law.pf (T := bent θ) (D := f.D) (d := d) (B := fun v => B (θ - c • f.dir v))
    hPF old hh hR hw (f.cut hθ') rfl mass hc ?_
  exact fun ε hε => eventually_all.mpr fun v =>
    heat H i V S (bent θ) (f.tent (θ - c • f.dir v)) v hc (f.cover hθ' (step v) v c rfl) ε hε
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Statement ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open Real NumberField Primes OAI.NumberTheory.Transcendence.Tensor
public def Law : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (_ : Chebotarev K)
    (q : ℕ) (P : ScaleParams) (C : ℝ),
  ∃ D > 0, ∀ᶠ s in Scale.large q P,
    ∀ h : Gal(K/ℚ), s.Excess h →
    ∀ ell : ℕ, 1 < ell → log ell ≤ 2 * (s.m : ℝ) ^ 2 →
    ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A), H.ProductFormulaAt i →
    ∀ {L : Type} [Finite L] [Nonempty L] {n : ℕ} [NeZero n]
      (V : View Plane L) (z : Fin n → L → 𝓞 K) (S : Sensors (𝓞 K) L),
      0 ≤ height s (Module.finrank ℚ K) C →
      (∀ j l, WidthLE (z j l) (height s (Module.finrank ℚ K) C)) →
      S.Charged V (H.global i) (n * budget s) →
      (∀ j, Eligible s h⁻¹ V S (z j)) →
      ∃ T : Sensors (𝓞 K) L,
        (∀ ⦃w t⦄, S.Has w t → T.Has w t) ∧
        (∀ j, T.CoversSmall (z j) ell (1 / 100) D) ∧
        T.bar V (H.global i) ≤ S.bar V (H.global i) + 3 * n
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Statement ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors
open Primes NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)
public def Law : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (Q : DigitPrime K) (sa : ScaleParams) (C : ℕ),
    ∀ᶠ s in Scale.large Q.q sa,
    ∀ {A : Type} [Field A] (P : Pricing (𝓞 K) A)
      {E ι : Type} [Finite E] [Nonempty E] [Fintype ι] {n : ℕ}
      {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K},
      Admissible Q s C V lows y →
      ∃ S : Sensors (𝓞 K) E,
        S.bar V P ≤ P.price.center V + charge lows + n ∧
        S.Charged V P (n * ((s.m : ℝ) ^ 2 * (s.b : ℝ) ^ 60)) ∧
        (∀ i, S.Covers (lows i).x Q.q (lows i).v) ∧
        (∀ (h : Gal(K/ℚ)) (j : Fin n), High.Eligible s h⁻¹ V S (h • y j))
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors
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

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Law ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
public def TagCover {R K L X : Type} [CommRing R] [Field K] {p : ℕ}
    (D : LocalData R K p) (T : Bose R L X) (z : Signal R L X)
    (f g : PL) : Prop :=
  ∃ α : Type, Finite α ∧
    ∃ (n : α → ℕ) (l : α → PL) (δ : α → ℝ),
      (∀ a, n a ≤ p ∧ T.Tag p (n a) z (l a) ∧ 0 < δ a) ∧
      (∀ P, max 0 (g P) < f P → ∃ a,
        f P ≤ max 0 (g P) + n a * D.beta ∧ f P + δ a ≤ l a P)
public class EnvelopeLaw : Prop where
  compare {R K L X ι : Type} [CommRing R] [Field K] [CharZero K]
    [Finite L] [Finite X] [Finite ι] {p : ℕ} [Fact p.Prime]
    (D : LocalData R K p) (T : Bose R L X)
    (plus minus : ι → Mask) (z : ι → Signal R L X)
    (hz : ∀ i, T.Taps (z i) 0) (h0 : ∀ i, (plus i).profile 0 < 0)
    (hc : ∀ i, D.TagCover T (z i) (plus i).profile (minus i).profile) :
    D.Rel (fun P t => T.normPress P t plus z) (fun H t => T.normPress H t minus z)
end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Cover ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Pressure.Exchange
variable {R K L X : Type} [CommRing R] [Field K]
public structure Bose.Eligible (T : Bose R L X) (p : ℕ) (z : Signal R L X)
    (F : SimpleMask) (n : ℕ) : Prop where
  read : T.Read z 0
  neg : F.head.b < 0
  small : n ≤ p
  gap : ∃ (l : PL) (δ : ℝ), T.Tag p n z l ∧ 0 < δ ∧ ∀ P, F.profile P + δ ≤ l P
namespace LocalData
variable {p : ℕ}
public abbrev lower (D : LocalData R K p) (F : SimpleMask) (n : ℕ) : Mask :=
  F.mask.shift (-(n * D.beta))
lemma lower_profile (D : LocalData R K p) (F : SimpleMask) (n : ℕ) (P) :
    (D.lower F n).profile P = F.profile P - n * D.beta :=
  (F.mask.shift_profile_apply _ _).trans (sub_eq_add_neg ..).symm
variable {D : LocalData R K p} {T : Bose R L X} {z : Signal R L X}
lemma TagCover.exists_eligible {f g : PL} (hf : D.TagCover T z f g)
    (hz : T.Read z 0) (hf0 : f 0 < 0) :
    ∃ (ι : Type) (_ : Finite ι) (F : ι → SimpleMask) (n : ι → ℕ),
      (∀ i, T.Eligible p z (F i) (n i)) ∧
      (∀ i, (D.lower (F i) (n i)).profile ≤ 0 ⊔ g) ∧
      ∀ P, max 0 (g P) < f P → ∃ i, f P ≤ (F i).profile P := by
  obtain ⟨α, _, n, l, δ, hcert, hcover⟩ := hf
  let q a := f ⊓ (l a - .const (δ a)) ⊓ ((0 ⊔ g) + .const (n a * D.beta))
  have hq (a) (P) : q a P = min (min (f P) (l a P - δ a)) (max 0 (g P) + n a * D.beta) := rfl
  have hq0 (a) : q a 0 < 0 := by simp [hq, hf0]
  choose β hβ F hle hhit using fun a => SimpleMask.cover (q a) (hq0 a)
  refine ⟨Σ a, β a, inferInstance, fun i => F i.1 i.2, fun i => n i.1, ?_, ?_, ?_⟩
  · rintro ⟨a, j⟩
    obtain ⟨hs, hl, hδ⟩ := hcert a
    refine ⟨hz, ?_, hs, _, _, hl, hδ, fun P => ?_⟩
    · rw [← SimpleMask.profile_zero]
      exact (hle a j 0).trans_lt (hq0 a)
    · rw [← le_sub_iff_add_le]
      exact (hle a j P).trans (le_trans (min_le_left ..) (min_le_right ..))
  · rintro ⟨a, j⟩ P
    rw [lower_profile, sub_le_iff_le_add]
    exact (hle a j P).trans (min_le_right ..)
  · intro P hp
    obtain ⟨a, hg, hl⟩ := hcover P hp
    have h : f P ≤ q a P := le_min (le_min le_rfl (le_sub_iff_add_le.mpr hl)) hg
    obtain ⟨j, hj⟩ := hhit a P ((max_lt_iff.mp hp).1.trans_le h)
    exact ⟨⟨a, j⟩, h.trans hj⟩
end LocalData
lemma Bose.Eligible.lower_neg {p : ℕ} [Fact p.Prime] {T : Bose R L X}
    {z : Signal R L X} {F : SimpleMask} {n} (he : T.Eligible p z F n)
    (D : LocalData R K p) :
    (D.lower F n).profile 0 < 0 := by
  rw [LocalData.lower_profile, F.profile_zero]
  exact sub_neg.mpr (he.neg.trans_le (mul_nonneg (Nat.cast_nonneg _) D.beta_pos.le))
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Axes ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
open OAI.NumberTheory.Transcendence.Tensor
variable {K L X I : Type} [Finite X] [Finite I] (a : Graded K L X I)
    (n : ℕ) (d : Deg X I)
public def wordLayout : Layout Plane (Word n d) :=
  let rows := Layout.pi fun x => Layout.atom (a.row x) (Word n (d.1 x))
  let taps := Layout.pi fun i => Layout.atom (a.tap i) (Word n (d.2 i))
  (rows.prod taps).comap <| (Word.prodEquiv n d).trans <|
    Equiv.prodCongr (Word.axesEquiv ..) (Word.axesEquiv ..)
theorem view_wordLayout :
    (a.wordLayout n d).view = (a.degreeView.pow n).comap Word.val := by
  apply View.ext; intro s u v
  constructor
  · intro h i
    exact ⟨fun x e => congrArg (fun w => Word.val w i) (h.1 x e),
      fun j e => congrArg (fun w => Word.val w i) (h.2 j e)⟩
  · intro h
    exact ⟨fun x e => Word.ext fun i => (h i).1 x e,
      fun j e => Word.ext fun i => (h i).2 j e⟩
theorem sectorView_eq :
    a.sectorView n d = (a.label.center.pow n).prod (a.wordLayout n d).view := by
  rw [view_wordLayout]
  rfl
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Basic ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
open OAI.NumberTheory.Transcendence.Tensor
variable {K L X I : Type} (a : Graded K L X I)
    {n : ℕ} {d : Deg X I}
theorem sector_apply [CommMonoid K] (z : (Fin n → L) × Word n d) :
    a.sector n d z = ∏ i, a.coeff (z.1 i) (z.2 i) := rfl
theorem sector_map {K' : Type} [CommMonoid K] [CommMonoid K']
    {F : Type*} [FunLike F K K'] [MonoidHomClass F K K']
    (b : Graded K' L X I) (φ : F)
    (h : ∀ l d, b.coeff l d = φ (a.coeff l d))
    (z : (Fin n → L) × Word n d) :
    b.sector n d z = φ (a.sector n d z) := by
  simp only [sector_apply, h, map_prod]
variable [Finite X] [Finite I]
theorem degreeView_separates : a.degreeView.Separates := by
  intro d e h
  exact Prod.ext (Finsupp.ext fun x => (h (a.row x)).1 x rfl)
    (Finsupp.ext fun i => (h (a.tap i)).2 i rfl)
theorem sectorView_separates (n : ℕ) (d : Deg X I) :
    (a.sectorView n d).Separates := by
  intro x y h
  exact Prod.ext
    (funext fun i => ((h 0).1 i).2 rfl)
    (Word.ext fun i => a.degreeView_separates (fun s => (h s).2 i))
variable [Field K] [Finite L] {v : AbsoluteValue K ℝ}
theorem pressure_le {p : PlanePrice v} {e : EReal}
    (h : ∀ n, 0 < n → ∀ d, a.sector n d ≠ 0 → (a.rate p n d : EReal) ≤ e) :
    a.pressure p ≤ e := by
  simpa only [pressure, iSup_le_iff] using h
theorem lt_pressure_iff {p : PlanePrice v} {e : EReal} :
    e < a.pressure p ↔
    ∃ n : ℕ, 0 < n ∧ ∃ d : Deg X I, a.sector n d ≠ 0 ∧ e < a.rate p n d := by
  simp only [pressure, lt_iSup_iff, exists_prop]
theorem rate_le_pressure (p : PlanePrice v) (hn : 0 < n) (h : a.sector n d ≠ 0) :
    (a.rate p n d : EReal) ≤ a.pressure p := by
  exact le_iSup_of_le n (le_iSup_of_le hn (le_iSup_of_le d (le_iSup_of_le h le_rfl)))
theorem pressure_eq_bot (p : PlanePrice v) :
    a.pressure p = ⊥ ↔ a.coeff = 0 := by
  constructor
  · intro h
    funext l d
    have hs : a.sector 1 d = 0 := by
      by_contra hne
      have := a.rate_le_pressure p (by decide) hne
      rw [h, le_bot_iff] at this
      exact EReal.coe_ne_bot _ this
    simpa [sector_apply] using congrFun hs (fun _ => l, ⟨fun _ => d, by simp⟩)
  · intro h
    apply le_bot_iff.mp
    apply pressure_le
    intro n hn d hs
    exfalso
    apply hs
    funext z
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hn⟩ : Fin n)) (by rw [h]; rfl)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch.ProductFormula ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
variable {K A : Type} [Field K] [NumberField K] [Field A]
section View
variable {X : Type} {V : View Plane X}
theorem pf_view {H : ColdPrice A} {i : K →+* A} (pf : H.ProductFormulaAt i)
    [Finite X] (sep : V.Separates)
    {T : X → K} (hne : T ≠ 0) (hint : ∀ x, IsIntegral ℤ (T x))
    (s : Finset (FinPlace K)) {τ : ℝ} (hτ : 0 < τ) :
    ∃ P : ∀ v : s, H.Sample i τ v,
      0 ≤ (∑ v : s, v.val.place.weight *
        (((P v).price.cost V (i ∘ T)).unbotD 0 - (H.cost V (i ∘ T)).unbotD 0)) +
        τ * Price.arch T := by
  have ne : V.expand T ≠ 0 := (sep.expand_eq_zero T).not.mpr hne
  have int : ∀ y, IsIntegral ℤ (V.expand T y) := by
    intro y
    by_cases hy : y ∈ Set.range V.encode
    · obtain ⟨x, rfl⟩ := hy
      rw [sep.expand_encode T]
      exact hint x
    · rw [V.expand_of_notMem T hy]
      exact isIntegral_zero
  have arch : Price.arch T = Price.arch (V.expand T) := by
    unfold Price.arch Price.archEu
    let := Fintype.ofFinite X
    let := Fintype.ofFinite V.Space
    refine Finset.sum_congr rfl fun v _ =>
      congrArg (fun x => (Place.inf v).weight * Real.log (Real.sqrt x)) ?_
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    exact Fintype.sum_of_injective V.encode sep.injective _ _
      (fun y hy => by simp [V.expand_of_notMem T hy]) (fun x => by rw [sep.expand_encode T])
  unfold Price.cost
  rw [V.expand_hom i T, arch]
  exact pf V.layout ne int s hτ
end View
open Graded
variable {L X I : Type} [Finite L] [Finite X] [Finite I]
private theorem pf_arithmetic {V : Type} [Fintype V]
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (M : ℝ) (hM : M = ∑ v, w v)
    (n : ℝ) (hn : 0 < n) (C c arch τ : ℝ)
    (hτ : 0 ≤ τ) (harch : arch ≤ n * C + c)
    (cost neg pos negPrice : ℝ) (thermal posPrice : V → ℝ)
    (hpf : 0 ≤ (∑ v, w v * (thermal v - cost)) + τ * arch)
    (hneg : M * (n * negPrice) ≤ M * (cost + neg) + τ * n)
    (hsco : M * (pos - neg) = τ * c)
    (hprice : ∀ v, (thermal v + pos) / n ≤ posPrice v) :
    M * negPrice ≤ (∑ v, w v * posPrice v) + τ * (C + 1) := by
  apply le_of_mul_le_mul_left _ hn
  have hp : ∑ v, w v * thermal v + M * pos ≤ n * ∑ v, w v * posPrice v := by
    rw [hM, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← mul_add, mul_comm n, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hn).mp (hprice v)) (hw v)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hM] at hpf
  linarith [mul_le_mul_of_nonneg_left harch hτ]
theorem pf_pressure {H : ColdPrice A} {i : K →+* A}
    (pf : H.ProductFormulaAt i)
    (a : L → Deg X I → 𝓞 K) (budget : Deg X I →+ ℝ)
    (hs : ∀ v : InfinitePlace K, Summable fun p : L × Deg X I =>
      v (a p.1 p.2) * Real.exp (-budget p.2)) :
    ∃ C : ℝ, ∀ (s : Finset (FinPlace K)) (M τ : ℝ) (_ : M = ∑ v : s, v.val.place.weight)
      (_ : 0 < M) (_ : 0 < τ)
      (neg pos : Graded A L X I)
      (_ : ∀ n d, neg.sectorView n d = pos.sectorView n d)
      (_ : neg.coeff = fun l d => i (a l d))
      (_ : pos.coeff = fun l d => i (a l d))
      (_ : ∀ d, M * (pos.score d - neg.score d) = τ * budget d)
      (r : ℝ) (q : ∀ v : s, H.Sample i τ v → ℝ)
      (_ : neg.pressure H.toPrice = r)
      (_ : ∀ v P, pos.pressure (P : H.Sample i τ v.val).price = q v P),
      ∃ P : ∀ v : s, H.Sample i τ v,
        M * r ≤ (∑ v, v.val.place.weight * q v (P v)) + τ * C := by
  obtain ⟨C, hC⟩ := arch_words (fun p : L × Deg X I => (a p.1 p.2 : K)) (fun p => budget p.2) hs
  refine ⟨C + 1, ?_⟩
  intro s M τ hm hM hτ neg pos view cn cp score r q hr hq
  obtain ⟨n, hn, d, ne, near⟩ :=
    (neg.lt_pressure_iff (p := H.toPrice) (e := ((r - τ / M : ℝ) : EReal))).mp <| by
      rw [hr]
      exact EReal.coe_lt_coe_iff.mpr (sub_lt_self _ (div_pos hτ hM))
  rw [EReal.coe_lt_coe_iff] at near
  have same : pos.sector n d = neg.sector n d := by funext; simp only [sector, cn, cp]
  let T (x : (Fin n → L) × Word n d) : K := ∏ j, (a (x.1 j) (x.2 j) : K)
  have map : i ∘ T = neg.sector n d := by
    funext
    simp only [Function.comp_apply, T, map_prod, sector, cn]
  have ne' : T ≠ 0 := fun h => ne (by rw [← map, h]; ext; simp)
  have int (x) : IsIntegral ℤ (T x) :=
    show T x ∈ (integralClosure ℤ K) from
      prod_mem fun j _ => (a (x.1 j) (x.2 j)).property
  have harch : Price.arch T ≤ n * C + budget d := by
    refine hC n (fun (x : (Fin n → L) × Word n d) j => (x.1 j, x.2 j)) ?_ _ ?_ T (fun _ => rfl) ne'
    · intro x y h
      exact Prod.ext (funext fun j => congrArg Prod.fst (congrFun h j))
        (Word.ext fun j => congrArg Prod.snd (congrFun h j))
    · intro x
      simp only [← map_sum, Word.sum_eq]
  obtain ⟨P, hP⟩ := pf_view pf (neg.sectorView_separates n d) ne' int s hτ
  rw [map] at hP
  have n_pos : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨P, pf_arithmetic (fun v : s => v.val.place.weight) (fun v => v.val.place.weight_pos.le)
    M hm n n_pos C _ _ _ hτ.le harch ((neg.cost H.toPrice n d).unbotD 0) _ _ _
    (fun v => (neg.cost (P v).price n d).unbotD 0) _ hP ?_ (score d) ?_⟩
  · rw [rate, sub_lt_iff_lt_add, div_add_div _ _ n_pos.ne' hM.ne',
      lt_div_iff₀ (mul_pos n_pos hM)] at near
    linarith
  · intro v
    have h := pos.rate_le_pressure (P v).price hn (same.symm ▸ ne)
    simpa only [hq, rate, Graded.cost, same, ← view, EReal.coe_le_coe_iff] using h
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch.Bose ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch
open Graded NumberField OAI.NumberTheory.Transcendence Arith
variable {K A L X : Type} [Field K] [Field A]
public def normIntegral (v : InfinitePlace K) : MulRingNorm (𝓞 K) :=
  MulRingNorm.mulRingNormEquivAbsoluteValue.symm
    (v.val.comp RingOfIntegers.coe_injective)
variable (T : Bose (𝓞 K) L X) (a : X → ℝ) (b : T.I → ℝ)
public def damp (c : ℝ) : Bose (𝓞 K) L X :=
  T.place (fun x => ⟨(T.row x).site, (T.row x).b - c * a x⟩)
    (fun i => ⟨(T.loc i).site, (T.loc i).b - c * b i⟩)
private def budget : Deg X T.I →+ ℝ :=
  (T.place (fun x => ⟨0, a x⟩) (fun i => ⟨0, b i⟩)).score 1
private theorem score_apply (d : Deg X T.I) (t : ℝ) :
    T.score t d =
      (d.2.sum (fun i n => n * (T.loc i).b) - d.1.sum (fun x n => n * (T.row x).b)) / t := rfl
private theorem score_damp (d : Deg X T.I) (c t : ℝ) :
    T.score t d - (damp T a b c).score t d = (c * budget T a b d) / t := by
  unfold budget
  erw [score_apply, score_apply, score_apply, div_one, ← sub_div]
  simp only [damp, Bose.place]
  congr 1
  simp_rw [mul_sub, mul_left_comm _ c, Finsupp.sum_sub, ← Finsupp.mul_sum]
  abel
variable [Finite L] [Finite X]
private theorem summable
    (h : ∀ v i l, MvPolynomial.l1 (normIntegral v) (radius ∘ a) (T.tap i l) < Real.exp (b i))
    (v : InfinitePlace K) :
    Summable (fun p : L × Deg X T.I =>
      v ((T.graded 1 1).coeff p.1 p.2) * Real.exp (-budget T a b p.2)) := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite T.I
  let := Fintype.ofFinite L
  refine (summable_prod_of_nonneg ?_).mpr ⟨fun l => ?_, (hasSum_fintype _).summable⟩
  · exact fun _ => mul_nonneg (v.val.nonneg _) (Real.exp_nonneg _)
  have H := summable_weighted (normIntegral v) a b (fun i => T.tap i l) (fun i => h v i l)
  have formula (d : Deg X T.I) :
      budget T a b d = (∑ i, d.2 i * b i) - ∑ x, d.1 x * a x := by
    unfold budget
    erw [score_apply, div_one]
    simp only [Bose.place]
    rw [Finsupp.sum_fintype, Finsupp.sum_fintype] <;> simp
  simp_rw [formula, Bose.graded_coeff, Pi.one_apply, one_mul, MvPolynomial.coeff_coe,
    Bose.powers, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finset.prod_apply, Pi.pow_apply]
  exact H
variable [NumberField K]
theorem pf_bose
    (h : ∀ v j l, MvPolynomial.l1 (normIntegral v) (radius ∘ a) (T.tap j l) < Real.exp (b j))
    {H : ColdPrice A} {i : K →+* A} (pf : H.ProductFormulaAt i) :
    let f := i.comp (algebraMap (𝓞 K) K)
    ∃ C : ℝ, ∀ (s : Finset (FinPlace K)) (M c t τ : ℝ),
      M = ∑ v : s, v.val.place.weight → 0 < M →
      τ = M * c / t → 0 < τ →
      ∀ (r : ℝ) (q : ∀ v : s, H.Sample i τ v → ℝ),
      (((damp T a b c).map f).graded t 1).pressure H.toPrice = r →
      (∀ v P, ((T.map f).graded t 1).pressure (P : H.Sample i τ v.val).price = q v P) →
      ∃ P : ∀ v : s, H.Sample i τ v,
        M * r ≤ (∑ v, v.val.place.weight * q v (P v)) + τ * C := by
  intro f
  obtain ⟨C, hC⟩ := pf_pressure pf _ _ (summable T a b h)
  refine ⟨C, ?_⟩
  intro s M c t τ hm hM hτ hτ' r q hr hq
  have coeff : ((T.map f).graded t 1).coeff =
      fun l d => f ((T.graded 1 1).coeff l d) := by
    funext l d
    have := T.graded_map_coeff t f 1 l d
    rw [map_one] at this
    exact this
  exact hC s M τ hm hM hτ'
    (((damp T a b c).map f).graded t 1)
    ((T.map f).graded t 1)
    (fun _ _ => rfl)
    coeff coeff
    (fun d => by
      change M * (T.score t d - (damp T a b c).score t d) = _
      rw [score_damp, hτ]
      ring)
    r q hr hq
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch.Sensor ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch
open NumberField OAI.NumberTheory.Transcendence Tensor Arith
open Real MvPolynomial
private theorem head_budget {K X : Type} [Field K] (v : InfinitePlace K) (a : X → ℝ)
    (x : X) (h R : ℝ) (hx : a x = h + R) (z : 𝓞 K) (hz : v z ≤ exp h) :
    l1 (normIntegral v) (radius ∘ a) (C z - MvPolynomial.X x) <
      exp (h + R + exp (-R)) := by
  refine lt_of_le_of_lt (map_sub_le_add _ _ _) ?_
  rw [l1_C, l1_X, map_one, one_mul]
  change v z + exp (a x) < _
  rw [hx, exp_add (h + R)]
  calc
    _ ≤ exp h + exp (h + R) := by gcongr
    _ = exp (h + R) * (exp (-R) + 1) := by rw [mul_add, mul_one, ← exp_add]; ring_nf
    _ < _ := mul_lt_mul_of_pos_left (add_one_lt_exp (exp_pos _).ne') (exp_pos _)
variable {K A L : Type} [Field K] [Field A] (S : Sensors (𝓞 K) L)
  (V : View Plane L) (h R δ : S.I → ℝ)
private abbrev Rows := Empty ⊕ Σ i, (S.masks i).Y
private abbrev Taps := Empty ⊕ Σ i, (S.masks i).Tap
private def rowBudget : Rows S → ℝ :=
  Sum.elim Empty.elim fun y => h y.1 + R y.1
private def tapBudget : Taps S → ℝ :=
  Sum.elim Empty.elim fun y =>
    h y.1 + R y.1 + Sum.elim (fun _ => exp (-R y.1)) (fun _ => δ y.1) y.2
private theorem budget_ok (hd : ∀ i, 0 < δ i)
    (hz : ∀ i l (v : InfinitePlace K), v (S.z i l) ≤ exp (h i)) :
    ∀ v j l, l1 (normIntegral v) (radius ∘ rowBudget S h R) ((S.bose V).tap j l) <
      exp (tapBudget S h R δ j) := by
  intro v j l
  change Taps S at j
  rcases j with j | ⟨i, f | ⟨y, g⟩⟩
  · exact j.elim
  ·
    let row (y : (S.masks i).Y) : Rows S := .inr ⟨i, y⟩
    change l1 (normIntegral v) (radius ∘ rowBudget S h R)
      ((Signal.rename (Sum.inl : Empty → Rows S) (Signal.C (S.z i)) -
        ∑ y, Signal.var (L := L) (R := 𝓞 K) (row y)) l) < _
    rw [Signal.rename_C]
    rw [Fintype.sum_unique]
    exact head_budget v _ (row default) _ _ rfl _ (hz i l v)
  ·
    change l1 (normIntegral v) (radius ∘ rowBudget S h R) (X (Sum.inr ⟨i, y⟩)) <
      exp (h i + R i + δ i)
    rw [l1_X, map_one, one_mul]
    exact exp_lt_exp.mpr (lt_add_of_pos_right _ (hd i))
private theorem damp_bose (hb : ∀ i, 0 ≤ h i + R i) (hd : ∀ i, 0 < δ i)
    (u : ℝ) (hu : 0 ≤ u) :
    damp (S.bose V) (rowBudget S h R) (tapBudget S h R δ) u =
      (S.damp (fun i => u * (h i + R i)) (fun i => u * exp (-R i))
        (fun i => u * δ i)).bose V := by
  let U := (S.damp (fun i => u * (h i + R i)) (fun i => u * exp (-R i))
      (fun i => u * δ i)).bose V
  change _ = (S.bose V).place U.row U.loc
  unfold damp
  congr 1
  · funext x
    change Rows S at x
    rcases x with x | ⟨i, y⟩
    · exact x.elim
    refine Pair.ext rfl ?_
    change (S.tent i).row.b - u * (h i + R i) =
      (S.tent i).row.b - max (u * (h i + R i)) 0
    rw [max_eq_left (mul_nonneg hu (hb i))]
  · funext j
    change Taps S at j
    rcases j with j | ⟨i, f | ⟨y, g⟩⟩
    · exact j.elim
    · refine Pair.ext rfl ?_
      change ((S.tent i).head f).b - u * (h i + R i + exp (-R i)) =
        ((S.tent i).head f).b - (max (u * (h i + R i)) 0 + max (u * exp (-R i)) 0)
      rw [max_eq_left (mul_nonneg hu (hb i)), max_eq_left (mul_nonneg hu (exp_nonneg _)),
        ← mul_add]
    · refine Pair.ext rfl ?_
      change ((S.tent i).side g).b - u * (h i + R i + δ i) =
        ((S.tent i).side g).b - (max (u * (h i + R i)) 0 + max (u * δ i) 0)
      rw [max_eq_left (mul_nonneg hu (hb i)), max_eq_left (mul_nonneg hu (hd i).le),
        ← mul_add]
variable [NumberField K] [Finite L]
theorem pf_sensor (hb : ∀ i, 0 ≤ h i + R i) (hd : ∀ i, 0 < δ i)
    (hz : ∀ i l (v : InfinitePlace K), v (S.z i l) ≤ exp (h i))
    {H : ColdPrice A} {ι : K →+* A} (pf : H.ProductFormulaAt ι) :
    ∃ C : ℝ, ∀ (s : Finset (FinPlace K)) (M c t : ℝ)
      (_ : M = ∑ v : s, v.val.place.weight)
      (_ : 0 < M) (hc : 0 < c) (ht : 0 < t),
      let U := S.damp (fun i => c / M * (h i + R i)) (fun i => c / M * exp (-R i))
        (fun i => c / M * δ i)
      ∀ (r : ℝ) (q : ∀ v : s, H.Sample ι (c / t) v → ℝ),
        (U.bose V).press (H.global ι) t = r →
        (∀ (v : s) (P : H.Sample ι (c / t) v),
          (S.bose V).press (P.pricing (div_pos hc ht).le) t = q v P) →
        ∃ P : ∀ v : s, H.Sample ι (c / t) v,
          M * r ≤ (∑ v, v.val.place.weight * q v (P v)) + c / t * C := by
  obtain ⟨C, hC⟩ := pf_bose (S.bose V) (rowBudget S h R) (tapBudget S h R δ)
    (budget_ok S V h R δ hd hz) pf
  refine ⟨C, ?_⟩
  intro s M c t hm hM hc ht U r q hr hq
  refine hC s M (c / M) t (c / t) hm hM ?_ (div_pos hc ht) r q ?_ hq
  · rw [mul_div_cancel₀ _ hM.ne']
  · rw [damp_bose S V h R δ hb hd _ (div_pos hc hM).le]
    exact hr
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Law ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
variable {K : Type}
public def split {X I Y J : Type} : Deg (X ⊕ Y) (I ⊕ J) ≃+ Deg X I × Deg Y J :=
  (AddEquiv.prodCongr Finsupp.sumFinsuppAddEquivProdFinsupp
    Finsupp.sumFinsuppAddEquivProdFinsupp).trans (.prodProdProdComm ..)
public def prod {L X I L' Y J : Type} [Mul K] (a : Graded K L X I) (b : Graded K L' Y J) :
    Graded K (L × L') (X ⊕ Y) (I ⊕ J) where
  label := a.label.prod b.label
  row := Sum.elim a.row b.row
  tap := Sum.elim a.tap b.tap
  score := (a.score.coprod b.score).comp split.toAddMonoidHom
  coeff l d := a.coeff l.1 (split d).1 * b.coeff l.2 (split d).2
variable [Field K] {v : AbsoluteValue K ℝ}
public structure Laws (p : PlanePrice v) : Prop where
  prod {L X I L' Y J} [Finite L] [Finite X] [Finite I] [Finite L'] [Finite Y] [Finite J]
    (a : Graded K L X I) (b : Graded K L' Y J) :
    (a.prod b).pressure p = a.pressure p + b.pressure p
  finite {L X I} [Finite L] [Finite X] [Finite I] [Subsingleton (Deg X I)]
      (a : Graded K L X I) (h : a.coeff ≠ 0) :
    a.pressure p = ((p.cost a.label.center (fun l => a.coeff l 0)).unbotD 0 : ℝ)
  reindex {L X I L' Y J} [Finite L] [Finite X] [Finite I] [Finite L'] [Finite Y] [Finite J]
      (a : Graded K L X I) (b : Graded K L' Y J)
      (f : L ≃ L') (g : Deg X I ≃+ Deg Y J)
      (hl : a.label.center = b.label.center.comap f)
      (hg : a.degreeView = b.degreeView.comap g)
      (hcoeff : ∀ l d, a.coeff l d = b.coeff (f l) (g d))
      (hscore : ∀ d, a.score d = b.score (g d)) :
    a.pressure p = b.pressure p
  label {L X I} [Finite L] [Finite X] [Finite I]
      (a : Graded K L X I) (B : View Plane L) (h : B.center ≤ a.label.center) :
    ({ a with label := B }).pressure p ≤ a.pressure p
  face {L X I} [Finite L] [Finite X] [Finite I]
      (a : Graded K L X I)
      (w : Deg X I →+ ℝ) (hw : ∀ l d, a.coeff l d ≠ 0 → 0 ≤ w d) :
    ({ a with coeff := fun l d => if w d = 0 then a.coeff l d else 0 }).pressure p
      ≤ a.pressure p
  diagonal {L X I Y J} [Finite L] [Finite X] [Finite I] [Finite Y] [Finite J]
      (a : Graded K L X I) (b : Graded K L Y J)
      (r : Deg Y J ≃+ Deg X I)
      (u : Deg X I → K)
      (hu : a.degreeView.Pure u)
      (hr : b.degreeView = a.degreeView.comap r)
      (hl : b.label.center ≤ a.label.center)
      (hcoeff : ∀ l e, b.coeff l e = a.coeff l (r e) * u (r e))
      {η : ℝ}
      (hscore : ∀ e, u (r e) ≠ 0 →
        b.score e + Real.log (v (u (r e))) ≤ a.score (r e) + η) :
    b.pressure p ≤ a.pressure p + η
  kernel {L X I Y J} [Finite L] [Finite X] [Finite I] [Finite Y] [Finite J]
      (a : Graded K L X I) (b : Graded K L Y J)
      {R : Type} [CommSemiring R] (φ : R →+* K) (hv : ∀ x, v (φ x) ≤ 1)
      (U : L → Deg X I → Deg Y J → R)
      (hl : b.label.center ≤ a.label.center)
      (hp : (a.label.center.prod (a.degreeView.prod b.degreeView)).Pure
        (fun z => U z.1 z.2.1 z.2.2))
      (hfin : ∀ l e, (Function.support (fun d => a.coeff l d * φ (U l d e))).Finite)
      (hcoeff : ∀ l e, b.coeff l e = ∑ᶠ d, a.coeff l d * φ (U l d e))
      {η : ℝ}
      (hscore : ∀ l d e, a.coeff l d * φ (U l d e) ≠ 0 → b.score e ≤ a.score d + η) :
    b.pressure p ≤ a.pressure p + η
  kernel_copy {L X I L' Y J} [Finite L] [Finite X] [Finite I] [Finite L'] [Finite Y] [Finite J]
      (a : Graded K L X I) (b : Graded K L' Y J)
      {R : Type} [CommSemiring R] (φ : R →+* K) (hv : ∀ x, v (φ x) ≤ 1)
      (f : L → L') (B : View Plane L')
      (hf : B.comap f ≤ a.label.center)
      {Q : Type} (s : Plane) (g : L' → Q)
      (hl : b.label.center ≤ B ⊔ View.copy s g)
      (U : L → Deg X I → Deg Y J → Q → R)
      (hp : (a.label.center.prod (a.degreeView.prod (b.degreeView.prod (View.atom s Q)))).Pure
        (fun z => U z.1 z.2.1 z.2.2.1 z.2.2.2))
      (hfin : ∀ l e j, (Function.support (fun d => a.coeff l d * φ (U l d e j))).Finite)
      (hcoeff : ∀ l' e j, (if g l' = j then b.coeff l' e else 0) =
        ∑ᶠ l : {l // f l = l'}, ∑ᶠ d, a.coeff l d * φ (U l d e j))
      {η : ℝ}
      (hscore : ∀ l d e j, a.coeff l d * φ (U l d e j) ≠ 0 → b.score e ≤ a.score d + η) :
    b.pressure p ≤ a.pressure p + η
  convex {L X I} [Finite L] [Finite X] [Finite I]
      (a b c : Graded K L X I)
      (hc₁ : c.coeff = a.coeff)
      (hc₂ : c.coeff = b.coeff)
      (hl₁ : c.label = a.label)
      (hl₂ : c.label = b.label)
      {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
      (hr : ∀ x, c.row x = s • a.row x + t • b.row x)
      (ha : ∀ i, c.tap i = s • a.tap i + t • b.tap i)
      (hscore : ∀ d, c.score d ≤ s * a.score d + t * b.score d) :
    c.pressure p ≤ s * a.pressure p + t * b.pressure p
  translate {L X I} [Finite L] [Finite X] [Finite I] [Subsingleton L]
      (a : Graded K L X I) (c : Plane) :
    ({ a with row := fun x => a.row x + c, tap := fun i => a.tap i + c }).pressure p =
      a.pressure p
  wire {L X I} [Finite L] [Finite X] [Finite I] [Subsingleton L] [Nonempty L]
      [Subsingleton X] [Subsingleton I]
      (a : Graded K L X I) (x : X) (i : I)
      (hcoeff : ∀ l d, a.coeff l d = if d.1 x = d.2 i then 1 else 0)
      {b : ℝ} (hb : b < 0)
      (hscore : ∀ d : Deg X I, d.1 x = d.2 i → a.score d = b * d.1 x) :
    a.pressure p =
      (‖a.tap i - a.row x‖ * Real.log (1 / (1 - Real.exp (b / ‖a.tap i - a.row x‖))) : ℝ)
public class Law : Prop where
  press {K : Type} [Field K] {v : AbsoluteValue K ℝ} (p : PlanePrice v) : Laws p
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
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

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Bridge ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open Graded
variable {R K L X Y : Type} [CommRing R] [Field K]
public def series (P : Pricing R K) (l : L) : Signal R L X →+* MvPowerSeries X K :=
  MvPolynomial.coeToMvPowerSeries.ringHom.comp ((Pi.evalRingHom _ l).comp (Signal.map P.map))
section
variable (P : Pricing R K) (l : L)
lemma series_def (z : Signal R L X) :
    series P l z = ↑(Signal.map P.map z l) := rfl
lemma series_C (z : L → R) :
    series P l (X := X) (Signal.C z) = MvPowerSeries.C (P.map (z l)) := by
  rw [series_def, Signal.map_C, Signal.C_apply, MvPolynomial.coe_C]
  rfl
lemma series_var (x : X) : series P l (Signal.var x) = MvPowerSeries.X x := by
  rw [series_def, Signal.map_var, Signal.var_apply, MvPolynomial.coe_X]
lemma series_rename [Finite X] (f : X → Y) (z : Signal R L X) :
    series P l (Signal.rename f z) = MvPowerSeries.rename f (series P l z) := by
  rw [series_def, Signal.map_rename, Signal.rename_apply,
    series_def, MvPowerSeries.rename_coe]
end
section
variable (T : Bose R L X) (P : Pricing R K) (t : ℝ) (w : BoseWeight K L X)
public def entry (l : L) (d : Deg X T.I) : K :=
  MvPowerSeries.coeff d.1 (w l * series P l (T.powers d.2))
public def table : Graded K L X T.I where
  label := T.label
  row x := (T.row x).site
  tap i := (T.loc i).site
  score := T.score t
  coeff := T.entry P w
lemma table_pressure [Finite L] [Finite X] :
    (T.table P t w).pressure P.price = T.press P t w := by
  have h : T.table P t w = (T.map P.map).graded t w := by
    refine Graded.ext rfl rfl rfl rfl (funext fun l => funext fun d => ?_)
    exact congrArg (fun z : Signal K L X =>
      MvPowerSeries.coeff d.1 (w l * (z l : MvPowerSeries X K))) (T.powers_map P.map d.2).symm
  rw [h]
  rfl
public def seat [Finite X] : View OAI.NumberTheory.Transcendence.Tensor.Plane (Deg X T.I) :=
  (T.graded 0 1).degreeView
lemma seat_rel [Finite X] (s : OAI.NumberTheory.Transcendence.Tensor.Plane) (d e : Deg X T.I) :
    T.seat.rel s d e ↔
      (∀ x, s = (T.row x).site → d.1 x = e.1 x) ∧
      (∀ i, s = (T.loc i).site → d.2 i = e.2 i) := Iff.rfl
end
variable [Graded.Law] [Finite L] [Finite X] [Finite Y]
  (P : Pricing R K) (t : ℝ)
  (T : Bose R L X) (U : Bose R L Y)
  (w : BoseWeight K L X) (v : BoseWeight K L Y)
open Function
lemma press_le_branch {J : Type}
    (req : Deg Y U.I → J → Deg X T.I) (pick : Deg X T.I → J)
    (m : L → Deg Y U.I → J → R)
    (hl : U.label.center ≤ T.label.center)
    (hi : ∀ e j, pick (req e j) = j)
    (hreq : T.seat.comap (fun p => req p.2 (pick p.1)) ≤ T.seat.prod U.seat)
    (hm : (T.label.center.prod (T.seat.prod U.seat)).Pure (fun z =>
      m z.1 z.2.2 (pick z.2.1)))
    (hfin : ∀ l e, (support fun j => T.entry P w l (req e j) * P.map (m l e j)).Finite)
    (hc : ∀ l e, U.entry P v l e = ∑ᶠ j, T.entry P w l (req e j) * P.map (m l e j))
    (hs : ∀ l e j, T.entry P w l (req e j) * P.map (m l e j) ≠ 0 →
      U.score t e ≤ T.score t (req e j)) :
    U.press P t v ≤ T.press P t w := by
  classical
  let k (l : L) (d : Deg X T.I) (e : Deg Y U.I) :=
    (if req e (pick d) = d then 1 else 0) * m l e (pick d)
  let g l e d := T.entry P w l d * P.map (k l d e)
  let f l e j := T.entry P w l (req e j) * P.map (m l e j)
  have hg l e j : g l e (req e j) = f l e j := by simp [g, k, hi, f]
  have hp l e d (hd : g l e d ≠ 0) : req e (pick d) = d := by
    by_contra h
    simp [g, k, h] at hd
  have bij l e : Set.BijOn (req e) (support (f l e)) (support (g l e)) := by
    refine ⟨fun j h => ?_, (LeftInverse.injective (hi e)).injOn, fun d h => ?_⟩
    · simpa only [mem_support, hg] using h
    · have r := hp l e d h
      exact ⟨pick d, by rwa [mem_support, ← hg, r], r⟩
  rw [← T.table_pressure, ← U.table_pressure, ← add_zero ((T.table ..).pressure P.price),
    ← EReal.coe_zero]
  refine (Graded.Law.press P.price).kernel _ _ _ P.integral k hl ?_ ?_ ?_ ?_
  · have sep : T.seat.Separates := (T.graded 0 1).degreeView_separates
    refine View.Pure.mul ?_ hm
    refine View.pure_eq sep ?_ ?_
    · exact fun _ _ _ h => hreq h.2
    · exact fun _ _ _ h => h.2.1
  · intro l e
    change (support (g l e)).Finite
    rw [← (bij l e).image_eq]
    exact (hfin l e).image _
  · intro l e
    change U.entry P v l e = ∑ᶠ d, g l e d
    refine (hc l e).trans (show (∑ᶠ j, f l e j) = _ from ?_)
    rw [← finsum_mem_support (f l e), ← finsum_mem_support (g l e)]
    exact finsum_mem_eq_of_bijOn _ (bij l e) fun _ _ => (hg _ _ _).symm
  · intro l d e h
    obtain ⟨j, hj, rfl⟩ := (bij l e).surjOn h
    rw [add_zero]
    exact hs l e j hj
lemma press_le_pull (req : Deg Y U.I → Deg X T.I) (m : L → Deg Y U.I → R)
    (hl : U.label.center ≤ T.label.center)
    (hreq : T.seat.comap req ≤ U.seat)
    (hm : (T.label.center.prod U.seat).Pure (fun z => m z.1 z.2))
    (hc : ∀ l e, U.entry P v l e = T.entry P w l (req e) * P.map (m l e))
    (hs : ∀ l e, T.entry P w l (req e) * P.map (m l e) ≠ 0 →
      U.score t e ≤ T.score t (req e)) :
    U.press P t v ≤ T.press P t w := by
  refine press_le_branch P t T U w v (fun e _ => req e) (fun _ => ())
    (fun l e _ => m l e) hl (fun _ _ => rfl) (fun _ _ _ h => hreq h.2) ?_
    (fun _ _ => Set.toFinite _) (fun l e => ?_) (fun l e _ => hs l e)
  · exact hm.pull (W := T.label.center.prod (T.seat.prod U.seat))
      (f := fun z => (z.1, z.2.2)) (fun _ _ _ h => ⟨h.1, h.2.2⟩)
  · simpa [finsum_eq_sum_of_fintype] using hc l e
lemma press_le_copy (req : Deg Y U.I → Deg X T.I)
    (hl : U.label.center ≤ T.label.center)
    (hreq : T.seat.comap req ≤ U.seat)
    (hc : ∀ l e, U.entry P v l e = T.entry P w l (req e))
    (hs : ∀ l e, T.entry P w l (req e) ≠ 0 → U.score t e ≤ T.score t (req e)) :
    U.press P t v ≤ T.press P t w := by
  refine press_le_pull P t T U w v req (fun _ _ => 1) hl hreq (View.pure_const ..) ?_ ?_
  · simpa using hc
  · simpa using hs
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Face ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
section Series
variable {B K : Type} [CommSemiring K]
public structure OnFace (h : ℝ) (x y : K) : Prop where
  nonneg : x ≠ 0 → 0 ≤ h
  eqn : y = if h = 0 then x else 0
namespace OnFace
variable {h k : ℝ} {x y u v : K}
lemma add (hx : OnFace h x y) (hu : OnFace h u v) : OnFace h (x + u) (y + v) := by
  constructor
  · intro hs
    by_cases hx' : x = 0
    · exact hu.nonneg (by simpa [hx'] using hs)
    · exact hx.nonneg hx'
  · rw [hx.eqn, hu.eqn]
    split <;> simp
lemma sum {ι : Type} {s : Finset ι} {x y : ι → K}
    (hx : ∀ i ∈ s, OnFace h (x i) (y i)) : OnFace h (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  constructor
  · intro hs
    obtain ⟨i, hi, hx'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    exact (hx i hi).nonneg hx'
  · rw [Finset.sum_congr rfl (fun i hi => (hx i hi).eqn)]
    split <;> simp
lemma mul (hx : OnFace h x y) (hu : OnFace k u v) :
    OnFace (h + k) (x * u) (y * v) := by
  rw [hx.eqn, hu.eqn]
  by_cases hx' : x = 0
  · constructor <;> simp [hx']
  by_cases hu' : u = 0
  · constructor <;> simp [hu']
  constructor
  · exact fun _ => add_nonneg (hx.nonneg hx') (hu.nonneg hu')
  · simp only [add_eq_zero_iff_of_nonneg (hx.nonneg hx') (hu.nonneg hu')]
    by_cases hh : h = 0 <;> by_cases hk : k = 0 <;> simp [hh, hk]
lemma weight_zero (hx : OnFace h x y) (hy : y ≠ 0) : h = 0 := by
  by_contra h
  exact hy (hx.eqn.trans (if_neg h))
end OnFace
open MvPowerSeries
public def IsFace (w : B → ℝ) (c : ℝ) (F G : MvPowerSeries B K) : Prop :=
  ∀ d, OnFace (Finsupp.weight w d - c) (coeff d F) (coeff d G)
namespace IsFace
variable {w : B → ℝ} {c r : ℝ} {F G H U : MvPowerSeries B K}
lemma homogeneous (h : ∀ d, coeff d F ≠ 0 → Finsupp.weight w d = c) :
    IsFace w c F F := by
  intro d
  by_cases hd : coeff d F = 0
  · constructor <;> simp [hd]
  · constructor <;> simp [h d hd]
lemma zero_lower (h : IsFace w c F G) (hr : r < c) : IsFace w r F 0 := by
  intro d
  by_cases hd : coeff d F = 0
  · constructor <;> simp [hd]
  · have hs : 0 < Finsupp.weight w d - r :=
      sub_pos.mpr (hr.trans_le (sub_nonneg.mp ((h d).nonneg hd)))
    exact ⟨fun _ => hs.le, by simp [hs.ne']⟩
lemma const (w : B → ℝ) (x : K) : IsFace w 0 (C x) (C x) := by
  classical
  apply homogeneous
  intro d hd
  rw [coeff_C] at hd
  split at hd
  · subst d
    rw [map_zero]
  · exact (hd rfl).elim
lemma one (w : B → ℝ) : IsFace (K := K) w 0 1 1 := by
  simpa using const w (1 : K)
lemma var (w : B → ℝ) (i : B) : IsFace (K := K) w (w i) (X i) (X i) := by
  classical
  apply homogeneous
  intro d hd
  rw [coeff_X] at hd
  split at hd
  · subst d
    rw [Finsupp.weight_single, one_smul]
  · exact (hd rfl).elim
lemma add (h : IsFace w c F G) (h' : IsFace w c H U) : IsFace w c (F + H) (G + U) := by
  intro d
  rw [map_add, map_add]
  exact (h d).add (h' d)
lemma sum {ι : Type} {s : Finset ι} {F G : ι → MvPowerSeries B K}
    (h : ∀ i ∈ s, IsFace w c (F i) (G i)) : IsFace w c (∑ i ∈ s, F i) (∑ i ∈ s, G i) := by
  intro d
  rw [map_sum, map_sum]
  exact OnFace.sum fun i hi => h i hi d
lemma mul (h : IsFace w c F G) (h' : IsFace w r H U) : IsFace w (c + r) (F * H) (G * U) := by
  classical
  intro d
  rw [coeff_mul, coeff_mul]
  refine OnFace.sum fun p hp => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, map_add, add_sub_add_comm]
  exact (h _).mul (h' _)
lemma pow (h : IsFace w c F G) (n : ℕ) : IsFace w (n • c) (F ^ n) (G ^ n) := by
  induction n with
  | zero => rw [zero_smul, pow_zero, pow_zero]; exact one _
  | succ _ ih => rw [succ_nsmul, pow_succ, pow_succ]; exact ih.mul h
lemma rename_zero {A : Type} [Finite A] {f : A → B} (hf : ∀ x, w (f x) = 0)
    (F : MvPowerSeries A K) : IsFace w 0 (rename f F) (rename f F) := by
  apply homogeneous
  intro d hd
  rw [coeff_rename] at hd
  obtain ⟨e, he, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  rw [Set.Finite.mem_toFinset] at he
  change e.mapDomain f = d at he
  rw [← he, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
  simp [hf]
end IsFace
end Series
open Graded
variable {R K L X Y : Type} [CommRing R] [Field K]
  (P : Pricing R K) (t : ℝ)
lemma face_lin [Fintype Y] (l : L) (a : Y → R) {w : X → ℝ} {f : Y → X}
    {c : ℝ} (hf : ∀ y, w (f y) = c) :
    IsFace w c
      (series P l (Signal.lin a (fun y => Signal.var (f y))))
      (series P l (Signal.lin a (fun y => Signal.var (f y)))) := by
  rw [Signal.lin, map_sum]
  refine IsFace.sum fun y _ => ?_
  rw [Algebra.smul_def, map_mul, series_var]
  change IsFace w c (series P l (Signal.C (fun _ => a y)) * _) (series P l (Signal.C _) * _)
  rw [series_C, ← hf y, ← zero_add (w (f y))]
  exact (IsFace.const _ _).mul (IsFace.var _ _)
lemma face_rename [Finite Y] (l : L) {w : X → ℝ} {f : Y → X}
    (hf : ∀ y, w (f y) = 0) (z : Signal R L Y) :
    IsFace w 0 (series P l (Signal.rename f z)) (series P l (Signal.rename f z)) := by
  rw [series_rename]
  exact .rename_zero hf _
section
variable (T : Bose R L X) (w : X → ℝ) (c : T.I → ℝ)
  (z : T.I → Signal R L X) {u v : BoseWeight K L X}
  (hz : ∀ l i, IsFace w (c i) (series P l (T.tap i)) (series P l (z i)))
  (hu : ∀ l, IsFace w 0 (u l) (v l))
include hz hu
lemma entry_face (l : L) (d : Deg X T.I) :
    OnFace (Finsupp.weight w d.1 - Finsupp.weight c d.2)
      (T.entry P u l d) (({ T with tap := z } : Bose R L X).entry P v l d) := by
  let U := { T with tap := z }
  have hp (e : T.I →₀ ℕ) : IsFace w (Finsupp.weight c e)
      (series P l (T.powers e)) (series P l (U.powers e)) := by
    induction e using Finsupp.induction_linear with
    | zero =>
      rw [map_zero, powers_zero, powers_zero, map_one]
      exact .one _
    | add _ _ ie ie' =>
      rw [map_add, powers_add, powers_add, map_mul, map_mul]
      exact ie.mul ie'
    | single i n =>
      rw [Finsupp.weight_single, powers_single, powers_single, map_pow, map_pow]
      exact (hz l i).pow n
  rw [← zero_add (Finsupp.weight c d.2)]
  exact (hu l).mul (hp _) _
lemma press_face [Graded.Law] [Finite L] [Finite X] :
    ({ T with tap := z } : Bose R L X).press P t v ≤ T.press P t u := by
  let h : Deg X T.I →+ ℝ := (Finsupp.weight w).coprod (-Finsupp.weight c)
  let a := T.table P t u
  let b := ({ T with tap := z } : Bose R L X).table P t v
  have hf l d : OnFace (h d) (a.coeff l d) (b.coeff l d) :=
    entry_face P T w c z hz hu l d
  have hb : b = { a with coeff := fun l d => if h d = 0 then a.coeff l d else 0 } :=
    Graded.ext rfl rfl rfl rfl (funext fun l => funext fun d => (hf l d).eqn)
  rw [← table_pressure, ← table_pressure]
  change b.pressure P.price ≤ _
  rw [hb]
  exact (Graded.Law.press P.price).face a h fun l d => (hf l d).nonneg
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Gates ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open OAI.NumberTheory.Transcendence.Tensor Graded
variable {R K L X : Type} [CommRing R] [Field K]
  (T : Bose R L X) (P : Pricing R K) (t : ℝ) (w : BoseWeight K L X)
private def payload (l : L) (d : Deg X T.I) : MvPowerSeries X K :=
  w l * series P l (T.powers d.2)
private lemma entry_eq (l : L) (d : Deg X T.I) :
    T.entry P w l d = MvPowerSeries.coeff d.1 (T.payload P w l d) := rfl
section
variable (a : Pair) (z : Signal R L X)
private lemma payload_addTap (l : L) (d : Deg X (T.I ⊕ Unit)) :
    (T.addTap a z).payload P w l d =
      T.payload P w l (splitTap d).1 * series P l z ^ (splitTap d).2 := by
  obtain ⟨⟨e, n⟩, rfl⟩ := splitTap.symm.surjective d
  simp only [AddEquiv.apply_symm_apply, payload]
  rw [splitTap_symm]
  simp only [powers_addTap, map_mul, map_pow, mul_assoc]
lemma score_split (d : Deg X (T.I ⊕ Unit)) :
    (T.addTap a z).score t d = T.score t (splitTap d).1 + (splitTap d).2 * a.b / t := by
  obtain ⟨⟨e, n⟩, rfl⟩ := splitTap.symm.surjective d
  rw [score_addTap, AddEquiv.apply_symm_apply]
lemma seat_addTap [Finite X] {s : Plane} {d e : Deg X (T.I ⊕ Unit)} :
    (T.addTap a z).seat.rel s d e ↔
      T.seat.rel s (splitTap d).1 (splitTap e).1 ∧
        (s = a.site → (splitTap d).2 = (splitTap e).2) := by
  rw [seat_rel, seat_rel]
  constructor
  · exact fun h => ⟨⟨h.1, fun i => h.2 (.inl i)⟩, h.2 (.inr ())⟩
  · intro h
    refine ⟨h.1.1, ?_⟩
    rintro (i | _)
    · exact h.1.2 i
    · exact h.2
end
variable [Graded.Law] [Finite L] [Finite X]
lemma press_addTap_C (a : Pair) {z : L → R} (hz : T.label.center.Has a.site z)
    (ha : a.b = 0 ∨ z = 0) :
    (T.addTap a (Signal.C z)).press P t w ≤ T.press P t w := by
  refine press_le_pull P t _ _ w w (fun e => (splitTap e).1)
    (fun l e => z l ^ (splitTap e).2) le_rfl ?_ ?_ ?_ ?_
  · intro s _ _ h
    exact ((T.seat_addTap _ _).mp h).1
  · apply View.Has.pure (s := a.site)
    intro x y h
    exact congrArg₂ (fun (r : R) (n : ℕ) => r ^ n)
      (hz h.1) (((T.seat_addTap _ _).mp h.2).2 rfl)
  · intro l e
    rw [entry_eq, payload_addTap, series_C, ← map_pow, MvPowerSeries.coeff_mul_C,
      entry_eq, map_pow P.map]
    rfl
  · intro l e h
    rw [score_split]
    rcases ha with ha | rfl
    · simp [ha]
    · by_cases hn : (splitTap e).2 = 0
      · rw [hn]; simp
      · rw [Pi.zero_apply, zero_pow hn, map_zero, mul_zero] at h
        exact (h rfl).elim
omit [Graded.Law] [Finite L] [Finite X] in
lemma score_row_single (x : X) (n : ℕ) :
    T.score t (Finsupp.single x n, 0) = -(n * (T.row x).b / t) := by
  simp [score, neg_div]
lemma press_addTap_row (x : X) :
    (T.addTap (T.row x) (Signal.var x)).press P t w ≤ T.press P t w := by
  classical
  refine press_le_pull P t _ _ w w
    (fun e => (e.1 - Finsupp.single x (splitTap e).2, (splitTap e).1.2))
    (fun _ e => if (splitTap e).2 ≤ e.1 x then 1 else 0) le_rfl ?_ ?_ ?_ ?_
  · intro s d e h
    obtain ⟨⟨hr, ht⟩, hp⟩ := (T.seat_addTap _ _).mp h
    refine ⟨?_, ht⟩
    intro y hy
    have he : d.1 y = e.1 y := hr y hy
    simp only [Finsupp.tsub_apply, Finsupp.single_apply, he]
    split
    · subst y
      rw [hp hy]
    · rfl
  · apply View.Has.pure (s := (T.row x).site)
    intro d e h
    exact congrArg₂ (fun n m : ℕ => if n ≤ m then 1 else (0 : R))
      (((T.seat_addTap _ _).mp h.2).2 rfl) (h.2.1 x rfl)
  · intro l e
    rw [entry_eq, payload_addTap, series_var, MvPowerSeries.X_pow_eq,
      MvPowerSeries.coeff_mul_monomial]
    simp only [Finsupp.single_le_iff]
    split
    · rw [map_one]
      rfl
    · rw [map_zero, mul_zero]
  · intro l e h
    split at h
    next hn =>
      have he : (e.1 - Finsupp.single x (splitTap e).2, (splitTap e).1.2) +
          ((Finsupp.single x (splitTap e).2, 0) : Deg X T.I) = (splitTap e).1 :=
        Prod.ext (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hn)) (add_zero _)
      rw [score_split, ← congrArg (T.score t) he, map_add, score_row_single,
        neg_add_cancel_right]
    · rw [map_zero, mul_zero] at h
      exact (h rfl).elim
variable (x y : Signal R L X)
lemma press_addTap_mul (s : Plane) (a b : ℝ) :
    (T.addTap ⟨s, a + b⟩ (x * y)).press P t w ≤
      ((T.addTap ⟨s, a⟩ x).addTap ⟨s, b⟩ y).press P t w := by
  refine press_le_copy P t _ _ w w
    (fun e => splitTap.symm (splitTap.symm ((splitTap e).1, (splitTap e).2), (splitTap e).2))
    le_rfl ?_ ?_ ?_
  · intro r d e h
    obtain ⟨ho, hn⟩ := (T.seat_addTap _ _).mp h
    simp only [View.rel_comap, seat_addTap, AddEquiv.apply_symm_apply]
    exact ⟨⟨ho, hn⟩, hn⟩
  · intro l e
    simp only [entry_eq, payload_addTap, map_mul, AddEquiv.apply_symm_apply, mul_pow, mul_assoc]
    rfl
  · intro l e _
    rw [score_split, score_addTap, score_addTap]
    simp only [mul_add, add_div, add_assoc, le_refl]
lemma press_addTap_add (a : Pair) :
    (T.addTap a (x + y)).press P t w ≤ ((T.addTap a x).addTap a y).press P t w := by
  have hk {n j : ℕ} {c : K} (h : c * P.map (n.choose j) ≠ 0) : j ∈ Finset.range (n + 1) := by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    by_contra! hj
    exact h (by simp [Nat.choose_eq_zero_of_lt hj])
  refine press_le_branch P t _ _ w w
    (fun e j => splitTap.symm (splitTap.symm ((splitTap e).1, j), (splitTap e).2 - j))
    (fun d => (splitTap (splitTap d).1).2)
    (fun _ e j => (splitTap e).2.choose j)
    le_rfl ?_ ?_ ?_ ?_ ?_ ?_
  · intro e j
    simp only [AddEquiv.apply_symm_apply]
  · intro s p q h
    obtain ⟨ho, hn⟩ := (T.seat_addTap _ _).mp h.2
    have hx := ((T.seat_addTap _ _).mp ((seat_addTap _ _ _).mp h.1).1).2
    simp only [View.rel_comap, seat_addTap, AddEquiv.apply_symm_apply]
    exact ⟨⟨ho, hx⟩, fun e => congrArg₂ _ (hn e) (hx e)⟩
  · apply View.Has.pure (s := a.site)
    intro p q h
    exact congrArg₂ (fun n j : ℕ => (n.choose j : R))
      (((T.seat_addTap _ _).mp h.2.2).2 rfl)
      (((T.seat_addTap _ _).mp ((seat_addTap _ _ _).mp h.2.1).1).2 rfl)
  · intro l e
    exact (Finset.finite_toSet _).subset fun _ h => hk h
  · intro l e
    rw [finsum_eq_sum_of_support_subset _ (fun _ h => hk h)]
    rw [entry_eq, payload_addTap, map_add, add_pow, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [entry_eq, payload_addTap, AddEquiv.apply_symm_apply, map_natCast, ← mul_assoc]
    rw [← map_natCast (MvPowerSeries.C (σ := X) (R := K)), MvPowerSeries.coeff_mul_C]
    rfl
  · intro l e j h
    have hj := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hk h))
    rw [score_split, score_addTap, score_addTap, Nat.cast_sub hj, add_assoc, ← add_div,
      ← add_mul, add_sub_cancel]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Law ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open OAI.NumberTheory.Transcendence.Tensor
public structure LawAt {R K : Type} [CommRing R] [Field K] (P : Pricing R K) (t : ℝ) : Prop where
  press_empty {L : Type} [Finite L] [Nonempty L] (V : View Plane L) :
    (empty R V).press P t = ↑(P.price.center V)
  press_comap {L L' X : Type} [Finite L] [Finite L'] [Finite X]
      (T : Bose R L X) (e : L' ≃ L) (w : BoseWeight K L X) :
    (T.comap e).press P t (BoseWeight.comap e w) = T.press P t w
  press_prod {L L' X Y : Type} [Finite L] [Finite L'] [Finite X] [Finite Y]
      (T : Bose R L X) (U : Bose R L' Y) (w : BoseWeight K L X) (u : BoseWeight K L' Y) :
    (T.prod U).press P t (BoseWeight.prod w u) = T.press P t w + U.press P t u
  press_addRows {L X Y : Type} [Finite L] [Finite X] [Finite Y]
      (T : Bose R L X) (r : Y → Pair) (w : BoseWeight K L X) :
    (T.addRows r).press P t (BoseWeight.rename Sum.inl w) = T.press P t w
  press_mono {L X Y : Type} [Finite L] [Finite X] [Finite Y]
      {T : Bose R L X} {U : Bose R L Y} {f : X → Y} (h : T.Embeds U f)
      (w : BoseWeight K L X) :
    T.press P t w ≤ U.press P t (BoseWeight.rename f w)
  press_convex {L X : Type} [Finite L] [Finite X]
      (T : Bose R L X) (r₁ r₂ : X → Pair) (a₁ a₂ : T.I → Pair)
      {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1)
      (w : BoseWeight K L X) :
    (T.place (u • r₁ + v • r₂) (u • a₁ + v • a₂)).press P t w ≤
      (u : EReal) * (T.place r₁ a₁).press P t w + (v : EReal) * (T.place r₂ a₂).press P t w
  shift_le {L X Y : Type} [Finite L] [Finite X] [Finite Y]
      (T : Bose R L (X ⊕ Y)) (z : Y → Signal R L X)
      (htap : ∀ y, T.Taps (Signal.rename Sum.inl (z y)) (T.row (.inr y)))
      (hzero : ∀ y l, MvPolynomial.constantCoeff (z y l) = 0)
      (w : BoseWeight K L (X ⊕ Y)) :
    (T.shift z).press P t (BoseWeight.shift (fun y => Signal.map P.map (z y)) w) ≤
      T.press P t w
  model_translate {X I : Type} [Fintype X] [Finite I]
      (r : X → Pair) (a : I → Pair) (A : I → X → R) (s : Pair) :
    (model (fun x => r x + s) (fun i => a i + s) A).press P t =
      (model r a A).press P t
  affine_lower {L X Y I : Type} [Finite L] [Finite X] [Fintype Y] [Finite I]
      (T : Bose R L X) (r : Y → Pair) (a : I → Pair) (A : I → Y → R)
      (z : I → Signal R L X) (w : BoseWeight K L X) :
    T.press P t w + (model r a A).press P t ≤
      ((T.addRows r).addTaps a (fun i =>
        Signal.lin (A i) (fun y => Signal.var (.inr y)) +
        Signal.rename Sum.inl (z i))).press P t (BoseWeight.rename Sum.inl w)
  increment {L X Y I J : Type} [Finite L] [Finite X] [Fintype Y] [Finite I] [Finite J]
      (T : Bose R L X) (r : Y → Pair) (a : I → Pair) (b : J → Pair)
      (A : I → Y → R) (B : J → Y → R)
      (z : Y → Signal R L X) (hr : ∀ y, T.Taps (z y) (r y))
      (ha : ∀ i, T.Taps (Signal.lin (A i) z) (a i))
      (w : BoseWeight K L X) :
    (T.addTaps b (fun j => Signal.lin (B j) z)).press P t w + (model r a A).press P t ≤
      T.press P t w +
        ((model r a A).addTaps b (fun j => Signal.lin (B j) Signal.var)).press P t
  wire (r a : Pair) (h : a.b < r.b) :
    (model (fun _ : Unit => r) (fun _ : Unit => a) (fun _ _ => 1)).press P t =
      (‖a.site - r.site‖ *
        Real.log (1 / (1 - Real.exp ((a.b - r.b) / t / ‖a.site - r.site‖))) : ℝ)
public class Law : Prop extends Graded.Law where
  at_scale {R K : Type} [CommRing R] [Field K] (P : Pricing R K) {t : ℝ} (ht : 0 < t) :
    LawAt P t
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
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

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.API ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
variable {R K L L' X Y I J : Type} [CommRing R] [Field K]
  {P : Pricing R K} {t : ℝ}
section model
variable [Fintype Y] [Finite I] (T : Bose R L X)
  (r : Y → Pair) (a : I → Pair) (A : I → Y → R)
lemma model_addTaps [Finite J] (b : J → Pair) (B : J → Y → R) :
    (model r a A).addTaps b (fun j => Signal.lin (B j) Signal.var) =
      model r (Sum.elim a b) (Sum.elim A B) := by
  refine ext rfl rfl rfl HEq.rfl (heq_of_eq (funext ?_))
  rintro (i | j) <;> rfl
lemma prod_model :
    (T.prod (model r a A)).comap (Equiv.prodPUnit L).symm =
      (T.addRows r).addTaps a (fun i => Signal.lin (A i) (fun y => Signal.var (.inr y))) := by
  refine ext ?_ rfl rfl HEq.rfl (heq_of_eq (funext ?_))
  · exact View.ext fun _ _ _ => and_iff_left trivial
  · rintro (i | j)
    · rfl
    · change Signal.comap (fun _ => ()) (Signal.rename Sum.inr (Signal.lin (A j) Signal.var)) =
        Signal.lin (A j) (fun y => Signal.var (.inr y))
      simp [Signal.lin]
end model
lemma comap_weight_one [Finite X] [Finite Y] (w : BoseWeight K L X) :
    BoseWeight.comap (Equiv.prodPUnit L).symm (BoseWeight.prod w (Y := Y) (L' := Unit) 1) =
      BoseWeight.rename Sum.inl w := by
  rw [BoseWeight.prod, map_one, map_one, mul_one]
  rfl
namespace LawAt
variable [Finite L] [Finite X] (h : LawAt P t)
include h
lemma press_addModel [Fintype Y] [Finite I] (T : Bose R L X)
    (r : Y → Pair) (a : I → Pair) (A : I → Y → R) (w : BoseWeight K L X) :
    ((T.addRows r).addTaps a (fun i => Signal.lin (A i) (fun y => Signal.var (.inr y)))).press
        P t (BoseWeight.rename Sum.inl w) =
      T.press P t w + (model r a A).press P t := by
  rw [← prod_model, ← comap_weight_one, h.press_comap, h.press_prod]
lemma press_mono_id {T U : Bose R L X} (e : T.Embeds U id) (w : BoseWeight K L X) :
    T.press P t w ≤ U.press P t w := by
  simpa only [BoseWeight.rename_id] using h.press_mono e w
lemma press_addTaps [Finite J] {T : Bose R L X}
    {b : J → Pair} {z : J → Signal R L X} (hz : ∀ j, T.Taps (z j) (b j)) (w : BoseWeight K L X) :
    (T.addTaps b z).press P t w = T.press P t w := by
  refine le_antisymm (h.press_mono_id ?_ w) (h.press_mono_id (T.embeds_addTaps b z) w)
  exact (Embeds.refl T).addTaps fun j => by simpa using hz j
lemma press_comap_one [Finite L'] (T : Bose R L X) (e : L' ≃ L) :
    (T.comap e).press P t = T.press P t := by
  simpa only [map_one] using h.press_comap T e 1
variable [Finite Y]
lemma press_mono_one {T : Bose R L X} {U : Bose R L Y} {f : X → Y} (e : T.Embeds U f) :
    T.press P t ≤ U.press P t := by
  simpa only [map_one] using h.press_mono e 1
lemma press_addRows_one (T : Bose R L X) (r : Y → Pair) :
    (T.addRows r).press P t = T.press P t := by
  simpa only [map_one] using h.press_addRows T r 1
lemma press_prod_one [Finite L'] (T : Bose R L X) (U : Bose R L' Y) :
    (T.prod U).press P t = T.press P t + U.press P t := by
  simpa only [BoseWeight.prod_one_one] using h.press_prod T U 1 1
end LawAt
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Mono ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open Graded
variable {R K L X Y : Type} [CommRing R] [Field K]
private def Includes (T : Bose R L X) (z : Signal R L X) (a : Pair) : Prop :=
  ∃ i : T.I, T.tap i = z ∧ T.loc i = a
private structure Sub (T U : Bose R L X) : Prop where
  label : U.label = T.label
  row : U.row = T.row
  taps (i : T.I) : U.Includes (T.tap i) (T.loc i)
private lemma Includes.addTap {T : Bose R L X} {b : Pair} {y : Signal R L X}
    (h : T.Includes y b) (a : Pair) (z : Signal R L X) :
    (T.addTap a z).Includes y b := by
  obtain ⟨i, hi⟩ := h
  exact ⟨Sum.inl i, hi⟩
private lemma Sub.addTap {T U : Bose R L X}
    (h : T.Sub U) (a : Pair) (z : Signal R L X) : T.Sub (U.addTap a z) :=
  ⟨h.label, h.row, fun i => (h.taps i).addTap a z⟩
private lemma fiber {A B : Type} [Finite A] (f : A → B) (x y : A →₀ ℕ) (b : B)
    (h : ∀ a, f a = b → x a = y a) :
    x.mapDomain f b = y.mapDomain f b := by
  classical
  let := Fintype.ofFinite A
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.mapDomain, Finsupp.sum_apply,
    Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp)]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : f a = b
  · rw [h _ ha]
  · simp [ha]
variable [Graded.Law] [Finite L] [Finite X] [Finite Y]
  (P : Pricing R K) (t : ℝ)
private lemma press_mono_literal (T : Bose R L X) (U : Bose R L Y)
    {f : X → Y} (hf : Function.Injective f) (hl : T.label.center ≤ U.label.center)
    (hr : ∀ x, U.row (f x) = T.row x)
    (hi : ∀ i, U.Includes (Signal.rename f (T.tap i)) (T.loc i))
    (w : BoseWeight K L X) :
    T.press P t w ≤ U.press P t (BoseWeight.rename f w) := by
  choose g ht hg using hi
  refine press_le_copy P t U T _ _ (fun d => (d.1.mapDomain f, d.2.mapDomain g)) hl ?_ ?_ ?_
  · intro s d e h
    simp only [View.rel_comap, seat_rel] at h ⊢
    constructor
    · intro y hy
      refine fiber _ _ _ _ ?_
      rintro x rfl
      exact h.1 x (by rwa [← hr])
    · intro j hj
      refine fiber _ _ _ _ ?_
      rintro i rfl
      exact h.2 i (by rwa [← hg])
  · intro l d
    have h : U.powers (d.2.mapDomain g) = Signal.rename f (T.powers d.2) := by
      unfold powers
      rw [Finsupp.prod_mapDomain_index (by simp) (by simp [pow_add]), map_finsuppProd]
      simp only [ht, map_pow]
    simp only [entry, h, series_rename, BoseWeight.rename_apply, ← map_mul]
    simpa only [Finsupp.embDomain_eq_mapDomain] using!
      (MvPowerSeries.coeff_embDomain_rename ⟨f, hf⟩ _ d.1).symm
  · intro _ d _
    simp only [score, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.sum_mapDomain_index_inj hf]
    rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
    simp only [hr, hg, le_refl]
private lemma press_addTap_includes {T : Bose R L X} {z : Signal R L X} {a : Pair}
    (h : T.Includes z a) (w : BoseWeight K L X) :
    (T.addTap a z).press P t w ≤ T.press P t w := by
  nth_rw 2 [← BoseWeight.rename_id w]
  refine press_mono_literal P t (T.addTap a z) T Function.injective_id le_rfl (fun _ => rfl) ?_ w
  rintro (i | _) <;> rw [Signal.rename_id]
  · exact ⟨i, rfl, rfl⟩
  · exact h
lemma press_convex (T : Bose R L X) (r₁ r₂ : X → Pair) (a₁ a₂ : T.I → Pair)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1)
    (w : BoseWeight K L X) :
    (T.place (u • r₁ + v • r₂) (u • a₁ + v • a₂)).press P t w ≤
      (u : EReal) * (T.place r₁ a₁).press P t w + (v : EReal) * (T.place r₂ a₂).press P t w := by
  rw [← table_pressure, ← table_pressure, ← table_pressure]
  refine (Graded.Law.press P.price).convex
    ((T.place r₁ a₁).table P t w)
    ((T.place r₂ a₂).table P t w)
    ((T.place (u • r₁ + v • r₂) (u • a₁ + v • a₂)).table P t w)
    rfl rfl rfl rfl hu hv hs
    (fun _ => rfl) (fun _ => rfl) (fun d => le_of_eq ?_)
  have comb {A : Type} (e : A →₀ ℕ) (b c : A → Pair) :
      e.sum (fun i n => (n : ℝ) * ((u • b + v • c) i).b) =
        u * e.sum (fun i n => (n : ℝ) * (b i).b) +
        v * e.sum (fun i n => (n : ℝ) * (c i).b) := by
    rw [Finsupp.mul_sum, Finsupp.mul_sum, ← Finsupp.sum_add]
    congr 1
    funext i n
    simp only [Pi.add_apply, Pi.smul_apply, Pair.add_b, Pair.smul_b, smul_eq_mul]
    ring
  simp only [table, score, AddMonoidHom.coe_mk, ZeroHom.coe_mk, place, comb]
  ring
private lemma press_addTap_combo (T : Bose R L X) (z : Signal R L X) (a b : Pair)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1)
    (w : BoseWeight K L X) {c : EReal}
    (ha : (T.addTap a z).press P t w ≤ c) (hb : (T.addTap b z).press P t w ≤ c) :
    (T.addTap (u • a + v • b) z).press P t w ≤ c := by
  have h := press_convex P t (T.addTap a z) T.row T.row
    (T.addTap a z).loc (T.addTap b z).loc hu hv hs w
  have e : u • (T.addTap a z).loc + v • (show (T.addTap a z).I → Pair from (T.addTap b z).loc) =
      (T.addTap (u • a + v • b) z).loc := by
    funext i
    rcases i with i | i
    · change u • T.loc i + v • T.loc i = T.loc i
      rw [← add_smul, hs, one_smul]
    · rfl
  rw [e, ← add_smul, hs, one_smul] at h
  have hu' : (0 : EReal) ≤ u := by exact_mod_cast hu
  have hv' : (0 : EReal) ≤ v := by exact_mod_cast hv
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left ha hu')
    (mul_le_mul_of_nonneg_left hb hv')).trans ?_)
  rw [← EReal.right_distrib_of_nonneg hu' hv', ← EReal.coe_add, hs, EReal.coe_one, one_mul]
variable {t : ℝ} (ht : 0 < t)
include ht
open OAI.NumberTheory.Transcendence.Tensor
private lemma press_addTap_lower_mono (T : Bose R L X) (z : Signal R L X)
    (s : Plane) {a b : ℝ} (h : b ≤ a) (w : BoseWeight K L X) :
    (T.addTap ⟨s, b⟩ z).press P t w ≤ (T.addTap ⟨s, a⟩ z).press P t w := by
  refine press_le_copy P t (T.addTap ⟨s, a⟩ z) (T.addTap ⟨s, b⟩ z) w w id
    le_rfl ?_ (fun _ _ => rfl) ?_
  · intro _ _ _
    simp only [View.rel_comap, id_eq, seat_addTap]
    exact id
  · intro l e _
    rw [score_split, score_split]
    simp only [id_eq]
    gcongr
private lemma Taps.free {T U : Bose R L X} {z : Signal R L X} {a : Pair}
    (hz : T.Taps z a) (h : T.Sub U) (w : BoseWeight K L X) :
    (U.addTap a z).press P t w ≤ U.press P t w := by
  induction hz generalizing U with
  | tap i => exact press_addTap_includes P t (h.taps i) w
  | row x =>
    rw [← h.row]
    exact press_addTap_row ..
  | has hx =>
    exact press_addTap_C U P t w _ (h.label.symm ▸ hx) (.inl rfl)
  | zero a =>
    simpa only [map_zero] using press_addTap_C U P t w a (z := 0)
      (fun _ _ _ => rfl) (.inr rfl)
  | add _ _ ix iy =>
    exact (press_addTap_add ..).trans ((iy (h.addTap ..)).trans (ix h))
  | mul _ _ ix iy =>
    exact (press_addTap_mul ..).trans ((iy (h.addTap ..)).trans (ix h))
  | convex _ _ hu hv hs ia ib =>
    exact press_addTap_combo P t U _ _ _ hu hv hs w (ia h) (ib h)
  | lower _ he ia =>
    exact (press_addTap_lower_mono P ht U _ _ he w).trans (ia h)
private lemma realize {J : Type} {T : Bose R L X}
    {a : J → Pair} {z : J → Signal R L X} (hz : ∀ j, T.Taps (z j) (a j))
    (w : BoseWeight K L X) (s : Finset J) :
    ∃ U : Bose R L X, T.Sub U ∧ (∀ j ∈ s, U.Includes (z j) (a j)) ∧
      U.press P t w ≤ T.press P t w := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨T, ⟨rfl, rfl, fun i => ⟨i, rfl, rfl⟩⟩, by simp, le_rfl⟩
  | cons j _ _ ih =>
    obtain ⟨U, h, hi, hp⟩ := ih
    refine ⟨U.addTap (a j) (z j), h.addTap .., ?_, ((hz j).free P ht h w).trans hp⟩
    intro i him
    rcases Finset.mem_cons.mp him with rfl | him
    · exact ⟨Sum.inr (), rfl, rfl⟩
    · exact (hi _ him).addTap ..
lemma press_mono {T : Bose R L X} {U : Bose R L Y}
    {f : X → Y} (h : T.Embeds U f) (w : BoseWeight K L X) :
    T.press P t w ≤ U.press P t (BoseWeight.rename f w) := by
  let := Fintype.ofFinite T.I
  obtain ⟨V, hV, hi, hp⟩ := realize P ht h.tap (BoseWeight.rename f w) Finset.univ
  refine (press_mono_literal P t T V h.inj ?_ ?_ (fun i => hi i (Finset.mem_univ i)) w).trans hp
  · rw [hV.label]
    exact h.label
  · rw [hV.row]
    exact h.row
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Products ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open OAI.NumberTheory.Transcendence.Tensor Graded
variable {R K L L' X Y : Type} [CommRing R] [Field K]
  (P : Pricing R K) (t : ℝ)
section
variable [Graded.Law] [Finite L] [Finite L'] [Finite X]
lemma press_comap (T : Bose R L X) (e : L' ≃ L) (w : BoseWeight K L X) :
    (T.comap e).press P t (BoseWeight.comap e w) = T.press P t w := by
  rw [← table_pressure, ← table_pressure]
  refine (Graded.Law.press P.price).reindex _ _ e (.refl _) ?_
    (View.ext (fun _ _ _ => Iff.rfl)) ?_ (fun _ => rfl)
  · refine View.ext fun s l m => ?_
    simp only [View.rel_center, View.rel_comap, Equiv.apply_eq_iff_eq]
    rfl
  · intro l d
    simp only [table, entry, powers_comap]
    rfl
lemma press_empty [Nonempty L] (V : View Plane L) :
    (empty R V).press P t = ↑(P.price.center V) := by
  let a : Graded K L Empty Empty := (empty R V).table P t 1
  have h : (fun l => a.coeff l 0) = 1 := by
    funext l
    simp [a, table, entry]
  have hn : a.coeff ≠ 0 := by
    intro hzero
    rw [hzero] at h
    exact zero_ne_one (congrFun h (Classical.arbitrary L))
  rw [← table_pressure, (Graded.Law.press P.price).finite a hn, h]
  rfl
lemma wire {t : ℝ} (ht : 0 < t) (r a : Pair) (h : a.b < r.b) :
    (model (fun _ : Unit => r) (fun _ : Unit => a) (fun _ _ => 1)).press P t =
      (‖a.site - r.site‖ *
        Real.log (1 / (1 - Real.exp ((a.b - r.b) / t / ‖a.site - r.site‖))) : ℝ) := by
  let T : Bose R Unit Unit := model (fun _ => r) (fun _ : Unit => a) (fun _ _ => 1)
  rw [← table_pressure]
  refine (Graded.Law.press P.price).wire (I := Unit) (T.table P t 1) () () ?_
    (div_neg_of_neg_of_pos (sub_neg.mpr h) ht) ?_
  · intro l d
    have htap : T.tap () = Signal.var () := by simp [T, model, Signal.lin]
    simp only [table, entry, Pi.one_apply, one_mul]
    rw [Finsupp.unique_single d.2, powers_single, htap, map_pow, series_var,
      MvPowerSeries.coeff_X_pow]
    simp [Finsupp.ext_iff, Unique.forall_iff]
  · intro d hd
    simp [table, score, T, model, Finsupp.sum_fintype, hd]
    ring
end
lemma series_comap (f : L' → L) (z : Signal R L X) (l : L') :
    series P l (Signal.comap f z) = series P (f l) z := rfl
section
variable (T : Bose R L X) (U : Bose R L' Y)
lemma powers_prod (i : T.I →₀ ℕ) (j : U.I →₀ ℕ) :
    (T.prod U).powers (i.sumElim j) =
      Signal.comap Prod.fst (Signal.rename Sum.inl (T.powers i)) *
      Signal.comap Prod.snd (Signal.rename Sum.inr (U.powers j)) := by
  simp only [powers, prod, Finsupp.prod_sumElim, map_finsuppProd, map_pow]
  rfl
private lemma score_prod (d : Deg X T.I) (e : Deg Y U.I) :
    (T.prod U).score t (Graded.split.symm (d, e)) = T.score t d + U.score t e := by
  have hd : Graded.split.symm (d, e) = (d.1.sumElim e.1, d.2.sumElim e.2) := rfl
  simp only [hd, score, AddMonoidHom.coe_mk, ZeroHom.coe_mk, prod, Finsupp.sum_sumElim]
  rw [add_sub_add_comm, add_div]
  rfl
variable [Finite X] [Finite Y] (w : BoseWeight K L X) (v : BoseWeight K L' Y)
private lemma entry_prod (l : L × L') (d : Deg X T.I) (e : Deg Y U.I) :
    (T.prod U).entry P (BoseWeight.prod w v) l (Graded.split.symm (d, e)) =
      T.entry P w l.1 d * U.entry P v l.2 e := by
  have hd : Graded.split.symm (d, e) = (d.1.sumElim e.1, d.2.sumElim e.2) := rfl
  simp only [hd, entry, powers_prod, map_mul, series_comap, series_rename,
    BoseWeight.prod, Pi.mul_apply, BoseWeight.comap_apply, BoseWeight.rename_apply]
  rw [mul_mul_mul_comm, ← map_mul, ← map_mul]
  exact OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.coeff_block_mul ..
lemma table_prod :
    (T.prod U).table P t (BoseWeight.prod w v) =
      (T.table P t w).prod (U.table P t v) := by
  refine Graded.ext rfl (funext ?_) (funext ?_) ?_ (funext fun l => funext fun d => ?_)
  · rintro (_ | _) <;> rfl
  · rintro (_ | _) <;> rfl
  · apply AddMonoidHom.ext
    intro d
    obtain ⟨⟨i, j⟩, rfl⟩ := Graded.split.symm.surjective d
    simpa [Graded.prod, table] using score_prod (T := T) (U := U) t i j
  · obtain ⟨⟨i, j⟩, rfl⟩ := Graded.split.symm.surjective d
    simp only [table, Graded.prod, entry_prod, AddEquiv.apply_symm_apply]
lemma press_prod [Graded.Law] [Finite L] [Finite L'] :
    (T.prod U).press P t (BoseWeight.prod w v) = T.press P t w + U.press P t v := by
  rw [← table_pressure, ← table_pressure, ← table_pressure, table_prod]
  exact (Graded.Law.press P.price).prod ..
end
section
variable [Finite X] [Finite Y] (T : Bose R L X) (r : Y → Pair)
  (w : BoseWeight K L X)
open scoped Classical in
private lemma entry_addRows (l : L) (d : Deg X T.I) (n : Y →₀ ℕ) :
    (T.addRows r).entry P (BoseWeight.rename Sum.inl w) l (splitRows.symm (d, n)) =
      T.entry P w l d * P.map (if n = 0 then 1 else 0) := by
  simp only [entry, splitRows_symm, powers_addRows, series_rename,
    BoseWeight.rename_apply, ← map_mul]
  simpa [MvPowerSeries.coeff_one] using!
    OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.coeff_block_mul d.1 n (w l * series P l (T.powers d.2)) 1
lemma press_addRows [Graded.Law] [Finite L] (ht : 0 < t) :
    (T.addRows r).press P t (BoseWeight.rename Sum.inl w) = T.press P t w := by
  classical
  refine le_antisymm ?_ (press_mono P ht (T.embeds_addRows r) w)
  refine press_le_pull P t T (T.addRows r) w _
    (fun e => (splitRows e).1) (fun _ e => if (splitRows e).2 = 0 then 1 else 0)
    le_rfl ?_ ?_ ?_ ?_
  · intro s d e h
    exact ⟨fun x hx => h.1 (.inl x) hx, h.2⟩
  · let := Fintype.ofFinite Y
    refine (View.pure_prod (s := Finset.univ)
      (T := fun y z => if (splitRows z.2).2 y = 0 then 1 else 0) ?_).congr (fun z => ?_)
    · intro y _
      apply View.Has.pure (s := (r y).site)
      intro _ _ h
      exact congrArg (fun n : ℕ => if n = 0 then (1 : R) else 0) (h.2.1 (.inr y) rfl)
    · simp only [Finset.prod_boole, Finset.mem_univ, true_implies,
        Finsupp.ext_iff, Finsupp.zero_apply]
  · intro l e
    obtain ⟨⟨d, n⟩, rfl⟩ := splitRows.symm.surjective e
    rw [entry_addRows, AddEquiv.apply_symm_apply]
  · intro l e
    obtain ⟨⟨d, n⟩, rfl⟩ := splitRows.symm.surjective e
    rw [score_addRows, AddEquiv.apply_symm_apply]
    by_cases hn : n = 0 <;> simp [hn]
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Affine ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open Graded
variable {R K L X Y I : Type} [CommRing R] [Field K] [Fintype Y] [Finite I]
  (P : Pricing R K) (t : ℝ)
section
variable [Graded.Law] [Finite L] [Finite X] (T : Bose R L X)
  (r : Y → Pair) (a : I → Pair) (A : I → Y → R)
lemma add_model_eq (w : BoseWeight K L X) :
    ((T.addRows r).addTaps a (fun i => Signal.lin (A i) (fun y => Signal.var (.inr y)))).press
        P t (BoseWeight.rename Sum.inl w) =
      T.press P t w + (model r a A).press P t := by
  rw [← prod_model, ← comap_weight_one, press_comap, press_prod]
lemma affine_lower (z : I → Signal R L X) (w : BoseWeight K L X) :
    T.press P t w + (model r a A).press P t ≤
      ((T.addRows r).addTaps a (fun i =>
        Signal.lin (A i) (fun y => Signal.var (.inr y)) +
        Signal.rename Sum.inl (z i))).press P t (BoseWeight.rename Sum.inl w) := by
  rw [← add_model_eq]
  let p (i : I) : Signal R L (X ⊕ Y) := Signal.lin (A i) (fun y => Signal.var (.inr y))
  let u : X ⊕ Y → ℝ := Sum.elim (fun _ => 0) (fun _ => -1)
  have h (x) : u (.inl x) = 0 := rfl
  refine press_face P t ((T.addRows r).addTaps a (fun i => p i + Signal.rename Sum.inl (z i)))
    u (Sum.elim (fun _ => 0) (fun _ => -1)) (((T.addRows r).addTaps a p).tap) ?_
    (fun l => IsFace.rename_zero h (w l))
  rintro l (j | i)
  · exact face_rename P l h (T.tap j)
  · change IsFace u (-1) (series P l (p i + Signal.rename Sum.inl (z i))) (series P l (p i))
    have hp : IsFace u (-1) (series P l (p i)) (series P l (p i)) :=
      face_lin P l (A i) (f := Sum.inr) (fun _ => rfl)
    rw [map_add]
    simpa using hp.add ((face_rename P l h (z i)).zero_lower (by norm_num))
end
variable (r : Y → Pair) (a : I → Pair) (A : I → Y → R)
private lemma model_support (l : Unit) (d : Deg Y I)
    (hd : (model r a A).entry P 1 l d ≠ 0) (b : ℝ) :
    Finsupp.weight (fun _ => b) d.1 = Finsupp.weight (fun _ => b) d.2 := by
  let T := model r a A
  apply sub_eq_zero.mp
  refine (entry_face P T (fun _ => b) (fun _ => b) T.tap (u := 1) (v := 1)
    ?_ (fun _ => .one _) l d).weight_zero hd
  exact fun _ i => face_lin P _ (A i) (f := id) (fun _ => rfl)
private lemma score_translation (s : Pair) (l : Unit) (d : Deg Y I)
    (hd : (model r a A).entry P 1 l d ≠ 0) :
    (model (fun y => r y + s) (fun i => a i + s) A).score t d =
      (model r a A).score t d := by
  have h := model_support P r a A l d hd s.b
  simp only [Finsupp.weight_apply, nsmul_eq_mul] at h
  simp only [score, AddMonoidHom.coe_mk, ZeroHom.coe_mk, model, Pair.add_b, mul_add,
    Finsupp.sum_add]
  rw [h, add_sub_add_right_eq_sub]
lemma model_translate [Graded.Law] (s : Pair) :
    (model (fun y => r y + s) (fun i => a i + s) A).press P t =
      (model r a A).press P t := by
  let f (p : Pair) : Pair := ⟨p.site + s.site, p.b⟩
  let U := model (f ∘ r) (f ∘ a) A
  have hu : U.press P t = (model r a A).press P t := by
    rw [← table_pressure, ← table_pressure]
    exact (Graded.Law.press P.price).translate ((model r a A).table P t 1) s.site
  rw [← hu]
  apply le_antisymm
  · refine press_le_copy P t _ _ 1 1 id le_rfl (fun _ _ _ => id) (fun _ _ => rfl) ?_
    exact fun l d hd => (score_translation P t r a A s l d hd).le
  · refine press_le_copy P t _ _ 1 1 id le_rfl (fun _ _ _ => id) (fun _ _ => rfl) ?_
    exact fun l d hd => (score_translation P t r a A s l d hd).ge
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.ShiftCost ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open Graded Slices
variable {R K L X Y : Type} [CommRing R] [Field K]
  (P : Pricing R K)
lemma press_mono_same_rows [Graded.Law] [Finite L] [Finite X]
    {t : ℝ} (ht : 0 < t) {T U : Bose R L X} (h : T.Embeds U id) (w : BoseWeight K L X) :
    T.press P t w ≤ U.press P t w := by
  simpa only [BoseWeight.rename_id] using press_mono P ht h w
variable (T : Bose R L (X ⊕ Y)) (z : Y → Signal R L X)
private lemma shift_powers (e : T.I →₀ ℕ) :
    (T.shift z).powers e = Signal.shift z (T.powers e) := by
  simp only [powers, map_finsuppProd, map_pow]
private lemma shift_score (t : ℝ) (j : Y →₀ ℕ) :
    T.score t (splitRows.symm (0, j)) =
      -(j.sum fun y k => (k : ℝ) * (T.row (.inr y)).b) / t := by
  simp only [score, splitRows_symm, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Prod.fst_zero, Prod.snd_zero, Finsupp.sum_sumElim, Finsupp.sum_zero_index, zero_add, zero_sub]
  rfl
lemma shift_cost [Graded.Law] [Finite L] [Finite X] [Finite Y]
    [TopologicalSpace K] [DiscreteTopology K] {t : ℝ} (ht : 0 < t)
    (htap : ∀ y, T.Taps (Signal.rename Sum.inl (z y)) (T.row (.inr y)))
    {w v : BoseWeight K L (X ⊕ Y)}
    (hs : ∀ l p, HasShift (fun y => series P l (z y))
      (w l * series P l p) (v l * series P l (Signal.shift z p))) :
    (T.shift z).press P t v ≤ T.press P t w := by
  let U := T.addTaps (fun y => T.row (.inr y)) (fun y => Signal.rename Sum.inl (z y))
  have hu : U.Embeds T id :=
    (Embeds.refl T).addTaps fun y => by rw [Signal.rename_id]; exact htap y
  refine le_trans ?_ (press_mono_same_rows P ht hu w)
  let req (e : Deg (X ⊕ Y) T.I) (j : Y →₀ ℕ) :=
    splitTaps.symm (e + splitRows.symm (0, j), j)
  let m (e : Deg (X ⊕ Y) T.I) (j : Y →₀ ℕ) : R :=
    ((splitRows e).2 + j).choose (splitRows e).2
  let branch l e j := U.entry P w l (req e j) * P.map (m e j)
  have he (l : L) (e : Deg (X ⊕ Y) T.I) :
      HasSum (branch l e) ((T.shift z).entry P v l e) := by
    obtain ⟨⟨d, k⟩, rfl⟩ := splitRows.symm.surjective e
    rw [entry, shift_powers]
    refine ((hs l (T.powers d.2)).coeff_formula d.1 k).congr_fun fun j => ?_
    simp only [branch, entry, req, m, AddEquiv.apply_symm_apply, ← map_add, Prod.mk_add_mk,
      add_zero, splitTaps_symm]
    simp only [U, splitRows_symm, powers_addTaps, map_natCast, map_mul, map_finsuppProd,
      map_pow, series_rename, mul_assoc]
  have hf l e := (he l e).summable.hasFiniteSupport_of_discreteTopology _
  refine press_le_branch P t U (T.shift z) w v req (fun d => (splitTaps d).2) (fun _ => m)
    le_rfl (by simp [req]) ?_ ?_ hf
    (fun l e => (he l e).tsum_eq.symm.trans (tsum_eq_finsum (hf l e))) ?_
  ·
    intro s p q h
    simp only [View.rel_comap, seat_rel, req, splitTaps_symm, splitRows_symm,
      Prod.fst_zero, Prod.snd_zero, Prod.fst_add, Prod.snd_add, add_zero]
    constructor
    · rintro (x | y) hx
      · exact h.2.1 (.inl x) hx
      · exact congrArg₂ Nat.add (h.2.1 (.inr y) hx) (h.1.2 (.inr y) hx)
    · rintro (i | y) hi
      · exact h.2.2 i hi
      · exact h.1.2 (.inr y) hi
  ·
    let := Fintype.ofFinite Y
    simp only [m, Finsupp.choose_fintype, Nat.cast_prod]
    refine View.pure_prod fun y _ => View.Has.pure (s := (T.row (.inr y)).site) ?_
    intro p q h
    exact congrArg₂ (fun k j : ℕ => ((k + j).choose k : R))
      (h.2.2.1 (.inr y) rfl) (h.2.1.2 (.inr y) rfl)
  ·
    intro l e j _
    change T.score t e ≤ (T.addTaps (fun y => T.row (.inr y)) (fun y => Signal.rename Sum.inl (z y))).score t (splitTaps.symm (e + splitRows.symm (0, j), j))
    rw [score_addTaps, map_add, shift_score, neg_div, neg_add_cancel_right]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Substitute ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open Slices
variable {R K L X Y : Type} [CommRing R] [Field K] [Finite X]
  (P : Pricing R K) {t : ℝ}
open MvPolynomial in
private lemma slice_polynomial (z : Y → Signal K L X) (l : L) (p : MvPolynomial (X ⊕ Y) K) :
    ∃ q, embed q = (p : MvPowerSeries (X ⊕ Y) K) ∧
      embed (translate (fun y => (z y l : MvPowerSeries X K)) q) =
        ↑(aeval (fun i => Signal.shiftVar z i l) p) := by
  induction p using MvPolynomial.induction_on with
  | C x =>
    refine ⟨C (MvPowerSeries.C x), ?_⟩
    rw [translate_C, embed_C, MvPowerSeries.rename_C, aeval_C]
    exact ⟨(coe_C _).symm, (coe_C _).symm⟩
  | add _ _ ih ih' =>
    obtain ⟨q, hq, ht⟩ := ih
    obtain ⟨q', hq', ht'⟩ := ih'
    exact ⟨q + q', by simp only [map_add, coe_add, hq, ht, hq', ht', and_self]⟩
  | mul_X _ i ih =>
    obtain ⟨q, hq, ht⟩ := ih
    rw [map_mul, aeval_X, coe_mul, coe_mul, coe_X]
    rcases i with x | y
    · exact ⟨q * C (MvPowerSeries.X x), by
        simp [hq, ht, embed_C, Signal.shiftVar, Signal.var_apply]⟩
    · refine ⟨q * MvPolynomial.X y, ?_⟩
      simp [hq, ht, embed_X, embed_C, Signal.shiftVar, Signal.var_apply,
        Signal.rename_apply, MvPowerSeries.rename_coe, add_comm]
variable [Graded.Law] [Finite L] [Finite Y]
lemma shift_le_independent (ht : 0 < t)
    (T : Bose R L (X ⊕ Y)) (z : Y → Signal R L X)
    (htap : ∀ y, T.Taps (Signal.rename Sum.inl (z y)) (T.row (.inr y)))
    (w : BoseWeight K L X) :
    (T.shift z).press P t (BoseWeight.rename Sum.inl w) ≤
      T.press P t (BoseWeight.rename Sum.inl w) := by
  let : TopologicalSpace K := ⊥
  have : DiscreteTopology K := ⟨rfl⟩
  refine shift_cost P T z ht htap fun l p => ?_
  obtain ⟨q, hq, htr⟩ := slice_polynomial
    (fun y => Signal.map P.map (z y)) l (Signal.map P.map p l)
  simp only [series_def, Signal.map_shift, Signal.shift_apply, BoseWeight.rename_apply]
  have hh := HasShift.of_poly
    (fun y => (Signal.map P.map (z y) l : MvPowerSeries X K))
    (MvPolynomial.C (w l) * q)
  rw [map_mul, map_mul, map_mul, MvPolynomial.translate_C, embed_C, hq, htr] at hh
  exact hh
open MvPowerSeries
open scoped MvPowerSeries.WithPiTopology in
lemma shift_le (ht : 0 < t)
    (T : Bose R L (X ⊕ Y)) (z : Y → Signal R L X)
    (htap : ∀ y, T.Taps (Signal.rename Sum.inl (z y)) (T.row (.inr y)))
    (hzero : ∀ y l, MvPolynomial.constantCoeff (z y l) = 0)
    (w : BoseWeight K L (X ⊕ Y)) :
    (T.shift z).press P t (BoseWeight.shift (fun y => Signal.map P.map (z y)) w) ≤
      T.press P t w := by
  let : UniformSpace K := ⊥
  have : DiscreteUniformity K := ⟨rfl⟩
  refine shift_cost P T z ht htap fun l p => ?_
  have hzero' : ∀ y l, MvPolynomial.constantCoeff (Signal.map P.map (z y) l) = 0 := by
    simp [Signal.map_apply, hzero]
  have h := Signal.hasSubst_shiftVar hzero' l
  let f := (substAlgHom (R := K) h).toRingHom
  have hf : ⇑f = subst (fun i =>
      (↑(Signal.shiftVar (fun y => Signal.map P.map (z y)) i l) : MvPowerSeries (X ⊕ Y) K)) :=
    funext (substAlgHom_apply h)
  rw [BoseWeight.shift_apply, series_def P l (Signal.shift z p), Signal.map_shift,
    ← Signal.subst_shiftVar, ← hf, ← map_mul]
  refine HasShift.of_continuous f ?_ ?_ ?_ _
  · rw [hf]; exact continuous_subst h
  · intro q
    rw [hf]
    exact SeriesBlocks.subst_rename_of_eq Sum.inl h (fun x => MvPolynomial.coe_X _) _
  · intro y
    rw [hf, subst_X h]
    simp [Signal.shiftVar, Signal.var_apply, Signal.rename_apply, series_def, rename_coe]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Increment ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
variable {R K L X Y I J : Type} [CommRing R] [Field K] [Fintype Y]
private lemma shift_lin (z : Y → Signal R L X) (c : Y → R) :
    Signal.shift z (Signal.lin c (fun y => Signal.var (.inr y))) =
      Signal.lin c (fun y => Signal.var (.inr y)) +
      Signal.rename Sum.inl (Signal.lin c z) := by
  simp [Signal.lin, Signal.shift_var, Signal.shiftVar, smul_add, Finset.sum_add_distrib]
lemma increment [Graded.Law] [Finite L] [Finite X] [Finite I] [Finite J]
    (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    (T : Bose R L X) (r : Y → Pair) (a : I → Pair) (b : J → Pair)
    (A : I → Y → R) (B : J → Y → R)
    (z : Y → Signal R L X) (hr : ∀ y, T.Taps (z y) (r y))
    (ha : ∀ i, T.Taps (Signal.lin (A i) z) (a i))
    (w : BoseWeight K L X) :
    (T.addTaps b (fun j => Signal.lin (B j) z)).press P t w + (model r a A).press P t ≤
      T.press P t w +
        ((model r a A).addTaps b (fun j => Signal.lin (B j) Signal.var)).press P t := by
  let linear (c : Y → R) : Signal R L (X ⊕ Y) := Signal.lin c (fun y => Signal.var (.inr y))
  let old (c : Y → R) : Signal R L (X ⊕ Y) := Signal.rename Sum.inl (Signal.lin c z)
  let u : BoseWeight K L (X ⊕ Y) := BoseWeight.rename Sum.inl w
  let start := (T.addRows r).addTaps (Sum.elim a b) (fun k => linear (Sum.elim A B k))
  let shifted := start.shift z
  let reset := ((T.addRows r).addTaps b (fun j => linear (B j) + old (B j))).addTaps a
    (fun i => linear (A i))
  let final := ((T.addTaps b (fun j => Signal.lin (B j) z)).addRows r).addTaps a
    (fun i => linear (A i))
  rw [model_addTaps, ← add_model_eq, ← add_model_eq]
  change final.press P t u ≤ start.press P t u
  have h₁ : shifted.press P t u ≤ start.press P t u := by
    have e : T.Embeds start Sum.inl :=
      (T.embeds_addRows r).trans (embeds_addTaps _ _ _)
    exact shift_le_independent P ht start z (fun y => e.taps (hr y)) w
  have h₂ : reset.press P t u ≤ shifted.press P t u := by
    have e : T.Embeds shifted Sum.inl := by
      refine ⟨Sum.inl_injective, le_rfl, fun _ => rfl, fun i => ?_⟩
      rw [← Signal.shift_rename z]
      exact Taps.tap (T := shifted) (.inl i)
    have taps k :
        shifted.Taps (linear (Sum.elim A B k) + old (Sum.elim A B k)) (Sum.elim a b k) := by
      unfold linear old
      rw [← shift_lin]
      exact Taps.tap (T := shifted) (.inr k)
    refine press_mono_same_rows P ht ?_ u
    refine embeds_id le_rfl rfl ?_
    rintro ((i | j) | i)
    · exact e.tap i
    · exact taps (.inr j)
    · have hi : shifted.Taps (linear (A i) + old (A i) - old (A i)) (a i) :=
        (taps (.inl i)).sub (e.taps (ha i))
      rw [add_sub_cancel_right] at hi
      exact hi
  refine le_trans ?_ (h₂.trans h₁)
  let wt : X ⊕ Y → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)
  have h (x) : wt (.inl x) = 0 := rfl
  refine press_face P t reset wt (Sum.elim (fun _ => 0) (fun _ => 1)) final.tap ?_
    (fun l => IsFace.rename_zero h (w l))
  intro l
  have hl c : IsFace wt 1 (series P l (linear c)) (series P l (linear c)) :=
    face_lin P l c (f := Sum.inr) (fun _ => rfl)
  rintro ((i | j) | i)
  · exact face_rename P l h (T.tap i)
  · change IsFace wt 0 (series P l (linear (B j) + old (B j))) (series P l (old (B j)))
    have hf : IsFace wt 0 (series P l (old (B j))) (series P l (old (B j))) :=
      face_rename P l h _
    rw [map_add]
    simpa only [zero_add] using ((hl (B j)).zero_lower zero_lt_one).add hf
  · exact hl (A i)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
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

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Diagonal ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
variable {L K X I Y J : Type} [Field K] [Finite L] [Finite X] [Finite I] [Finite Y] [Finite J]
    {v : AbsoluteValue K ℝ} {p : PlanePrice v}
lemma Laws.diagonal_eq (h : Laws p)
    (a : Graded K L X I) (b : Graded K L Y J)
    (r : Deg Y J ≃+ Deg X I)
    (u : Deg X I → K)
    (hn : ∀ d, u d ≠ 0)
    (hu : a.degreeView.Pure u)
    (hr : b.degreeView = a.degreeView.comap r)
    (hl : b.label.center = a.label.center)
    (hc : ∀ l e, b.coeff l e = a.coeff l (r e) * u (r e))
    (hs : ∀ e, b.score e + Real.log (v (u (r e))) = a.score (r e)) :
    b.pressure p = a.pressure p := by
  apply le_antisymm
  · simpa using h.diagonal a b r u hu hr hl.le hc (η := 0) (by simp [hs])
  rw [← add_zero (b.pressure p), ← EReal.coe_zero]
  refine h.diagonal b a r.symm (fun e => (u (r e))⁻¹) ?_ ?_ hl.ge ?_ ?_
  · rw [hr]; exact (hu.comap r).hom invMonoidHom
  · apply View.ext; intro _ _ _; simp only [hr, View.rel_comap, AddEquiv.apply_symm_apply]
  · intro l d; simp [hc, hn]
  · intro d _; simpa using (hs (r.symm d)).ge
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Transpose ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange
open Graded
variable {X I Y J : Type}
public def swap : Deg (X ⊕ Y) (I ⊕ J) ≃+ Deg (X ⊕ J) (I ⊕ Y) :=
  split.trans ((AddEquiv.prodCongr (.refl _) (.prodComm ..)).trans split.symm)
@[simp] lemma swap_block (d : Deg X I) (r : Y →₀ ℕ) (s : J →₀ ℕ) :
    swap (split.symm (d, r, s)) = split.symm (d, s, r) := by
  simp only [swap, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  rfl
@[simp] lemma swap_x (e : Deg (X ⊕ Y) (I ⊕ J)) (x : X) :
    (swap e).1 (.inl x) = e.1 (.inl x) := rfl
@[simp] lemma swap_i (e : Deg (X ⊕ Y) (I ⊕ J)) (i : I) :
    (swap e).2 (.inl i) = e.2 (.inl i) := rfl
@[simp] lemma swap_y (e : Deg (X ⊕ Y) (I ⊕ J)) (y : Y) :
    (swap e).2 (.inr y) = e.1 (.inr y) := rfl
@[simp] lemma swap_j (e : Deg (X ⊕ Y) (I ⊕ J)) (j : J) :
    (swap e).1 (.inr j) = e.2 (.inr j) := rfl
lemma degreeView_swap [Finite X] [Finite I] [Finite Y] [Finite J] {K L : Type}
    {a : Graded K L (X ⊕ Y) (I ⊕ J)} {b : Graded K L (X ⊕ J) (I ⊕ Y)}
    (hx : ∀ x, a.row (.inl x) = b.row (.inl x))
    (hi : ∀ i, a.tap (.inl i) = b.tap (.inl i))
    (hy : ∀ y, a.row (.inr y) = b.tap (.inr y))
    (hj : ∀ j, a.tap (.inr j) = b.row (.inr j)) :
    a.degreeView = b.degreeView.comap swap := by
  apply View.ext; intro p d e
  simp only [View.rel_comap, degreeView_rel, Sum.forall, hx, hi, hy, hj,
    swap_x, swap_i, swap_y, swap_j]
  tauto
lemma forall_maskDegree {p : Deg (X ⊕ Y) (I ⊕ Unit) → Prop}
    (h : ∀ d j k, p (split.symm (d, j, Finsupp.single () k))) : ∀ e, p e := by
  intro e
  obtain ⟨⟨d, j, k⟩, rfl⟩ := split.symm.surjective e
  obtain ⟨k, rfl⟩ := (Finsupp.uniqueAddEquiv ()).symm.surjective k
  exact h d j k
end OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Sides ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Graded Pressure.Exchange
variable {R K L X I Y : Type} [CommRing R] [Field K]
namespace Bose
public abbrev maskSide [Fintype Y] (T : Bose R L X) (a : Pair) (r : Y → Pair)
    (z : Signal R L X) : Bose R L (X ⊕ Y) :=
  (T.addRows r).addTap a (Signal.rename Sum.inl z - ∑ y, Signal.var (.inr y))
public abbrev phaseSide [Finite Y] (T : Bose R L X) (b : Pair) (s : Y → Pair) :
    Bose R L (X ⊕ Unit) :=
  (T.addRows (fun _ => b)).addTaps s (fun _ => Signal.var (.inr ()))
private lemma press_of_map_eq [Finite L] [Finite X] {P : Pricing R K} {φ : R →+* K}
    (T : Bose R L X) (h : P.map = φ) (t : ℝ) (w : BoseWeight K L X) :
    T.press P t w = ((T.map φ).graded t w).pressure P.price := by
  subst φ
  rfl
end Bose
namespace LocalData
variable {p : ℕ} (D : LocalData R K p)
public def phaseWeight [Finite X] [CharZero K] (n : ℕ)
    (z : Signal R L X) (w : BoseWeight K L X) : BoseWeight K L (X ⊕ Unit) :=
  BoseWeight.rename Sum.inl w *
    D.phase n (Signal.rename Sum.inl z * Signal.var (.inr ()))
section
variable (n : ℕ)
public def markedCoeff (k : ℕ) : K :=
  D.coeff k * (D.s ^ n) ^ k
public def rowFactor (j : ℕ) : K :=
  (-1) ^ j * D.markedCoeff n j
private lemma markedCoeff_eq (k : ℕ) :
    D.markedCoeff n k = (D.pi * D.s ^ n) ^ k / k.factorial := by
  rw [markedCoeff, coeff, div_mul_eq_mul_div, mul_pow]
private lemma rowFactor_eq (j : ℕ) :
    D.rowFactor n j = (-(D.pi * D.s ^ n)) ^ j / j.factorial := by
  rw [rowFactor, markedCoeff_eq, ← mul_div_assoc, ← neg_pow]
variable [Fintype Y]
public def multiplier (d : Deg (X ⊕ Unit) (I ⊕ Y)) : K :=
  (∏ y, D.rowFactor n (d.2 (.inr y))) * (D.markedCoeff n (d.1 (.inr ())))⁻¹
lemma multiplier_block (d : Deg X I) (k : ℕ) (j : Y →₀ ℕ) :
    D.multiplier n (split.symm (d, Finsupp.single () k, j)) =
      (∏ y, D.rowFactor n (j y)) * (D.markedCoeff n k)⁻¹ := by
  change _ * (D.markedCoeff n (Finsupp.single () k ()))⁻¹ = _
  rw [Finsupp.single_eq_same]
  rfl
lemma pure_multiplier [Finite X] [Finite I] (a : Graded K L (X ⊕ Unit) (I ⊕ Y)) :
    a.degreeView.Pure (D.multiplier n) := by
  unfold multiplier
  refine View.Pure.mul (View.pure_prod fun y _ => ?_) ?_
  · exact View.Has.pure (s := a.tap (.inr y)) fun d e h =>
      congrArg _ (h.2 (.inr y) rfl)
  · exact View.Has.pure (s := a.row (.inr ())) fun d e h =>
      congrArg (fun k => (D.markedCoeff n k)⁻¹) (h.1 (.inr ()) rfl)
variable [Fact p.Prime] [CharZero K]
lemma markedCoeff_ne_zero (k : ℕ) : D.markedCoeff n k ≠ 0 :=
  mul_ne_zero (D.coeff_ne_zero _) (pow_ne_zero _ (pow_ne_zero _ D.s_ne_zero))
lemma rowFactor_ne_zero (j : ℕ) : D.rowFactor n j ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (D.markedCoeff_ne_zero n _)
lemma multiplier_ne_zero (d : Deg (X ⊕ Unit) (I ⊕ Y)) :
    D.multiplier n d ≠ 0 :=
  mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => D.rowFactor_ne_zero n _)
    (inv_ne_zero (D.markedCoeff_ne_zero n _))
end
private lemma graded_coeff_map (T : Bose R L X) (t : ℝ) (w : BoseWeight K L X)
    (l : L) (d : Deg X T.I) :
    ((T.map D.φ).graded t w).coeff l d =
      MvPowerSeries.coeff d.1 (w l * D.image l (T.powers d.2)) := by
  erw [Bose.graded_coeff, Bose.powers_map, image_apply]
variable [Finite X] [Fintype Y] (T : Bose R L X) (t : ℝ) (n : ℕ)
    (a : Pair) (r : Y → Pair) (b : Pair) (s : Y → Pair)
    (z : Signal R L X) (w : BoseWeight K L X)
public def maskArray : Graded K L (X ⊕ Y) (T.I ⊕ Unit) :=
  ((T.maskSide a r z).map D.φ).graded t (BoseWeight.rename Sum.inl w)
public def phaseArray [CharZero K] : Graded K L (X ⊕ Unit) (T.I ⊕ Y) :=
  ((T.phaseSide b s).map D.φ).graded t (D.phaseWeight n z w)
lemma press_maskSide [Finite L] {P : Pricing R K} (h : P.map = D.φ) :
    (T.maskSide a r z).press P t (BoseWeight.rename Sum.inl w) =
      (D.maskArray T t a r z w).pressure P.price :=
  Bose.press_of_map_eq (T.maskSide a r z) h t _
lemma press_phaseSide [CharZero K] [Finite L] {P : Pricing R K} (h : P.map = D.φ) :
    (T.phaseSide b s).press P t (D.phaseWeight n z w) =
      (D.phaseArray T t n b s z w).pressure P.price :=
  Bose.press_of_map_eq (T.phaseSide b s) h t _
open Bose MvPowerSeries
open OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks
private def common (l : L) (d : Deg X T.I) : MvPowerSeries X K :=
  w l * D.image l (T.powers d.2)
private lemma maskArray_coeff (l : L) (d : Deg X T.I) (j : Y →₀ ℕ) (k : ℕ) :
    (D.maskArray T t a r z w).coeff l (split.symm (d, j, Finsupp.single () k)) =
      MvPowerSeries.coeff (sumIndex (d.1, j))
        (rename Sum.inl (common D T w l d) *
          (rename Sum.inl (D.image l z) - ∑ y, MvPowerSeries.X (.inr y)) ^ k) := by
  rw [maskArray, graded_coeff_map]
  change MvPowerSeries.coeff (sumIndex (d.1, j)) (_ * D.image l
    ((T.maskSide a r z).powers (d.2.sumElim (Finsupp.single () k)))) = _
  unfold maskSide
  rw [powers_addTap, powers_addRows]
  simp only [map_mul, map_pow, map_sub, map_sum, image_rename, image_var,
    BoseWeight.rename_apply, mul_assoc, common]
private lemma maskArray_score (d : Deg X T.I) (j : Y →₀ ℕ) (k : ℕ) :
    (D.maskArray T t a r z w).score (split.symm (d, j, Finsupp.single () k)) =
      T.score t d - (∑ y, j y * (r y).b) / t + k * a.b / t := by
  change (T.maskSide a r z).score t (splitTap.symm (splitRows.symm (d, j), k)) = _
  unfold maskSide
  rw [score_addTap, score_addRows, Finsupp.sum_fintype _ _ (by simp)]
variable [CharZero K]
private lemma phaseArray_coeff (l : L) (d : Deg X T.I) (j : Y →₀ ℕ) (k : ℕ) :
    (D.phaseArray T t n b s z w).coeff l (split.symm (d, Finsupp.single () k, j)) =
      MvPowerSeries.coeff (sumIndex (d.1, Finsupp.single () k))
        (rename Sum.inl (common D T w l d) *
          (PowerSeries.subst
            (rename Sum.inl (D.image l z) * MvPowerSeries.X (.inr ())) (D.exp n) *
            ∏ y, MvPowerSeries.X (.inr ()) ^ j y)) := by
  rw [phaseArray, graded_coeff_map, phaseWeight, Pi.mul_apply, BoseWeight.rename_apply]
  rw [phase_apply]
  change MvPowerSeries.coeff (sumIndex (d.1, Finsupp.single () k))
    (_ * D.image l ((T.phaseSide b s).powers (d.2.sumElim j))) = _
  unfold phaseSide
  rw [powers_addTaps, powers_addRows, Finsupp.prod_fintype _ _ (by simp)]
  simp only [map_mul, map_prod, map_pow, image_rename, image_var, common]
  rw [mul_mul_mul_comm]
private lemma phaseArray_score (d : Deg X T.I) (j : Y →₀ ℕ) (k : ℕ) :
    (D.phaseArray T t n b s z w).score (split.symm (d, Finsupp.single () k, j)) =
      T.score t d - k * b.b / t + (∑ y, j y * (s y).b) / t := by
  change (T.phaseSide b s).score t
    (splitTaps.symm (splitRows.symm (d, Finsupp.single () k), j)) = _
  unfold phaseSide
  rw [score_addTaps, score_addRows, Finsupp.sum_single_index (by simp),
    Finsupp.sum_fintype _ _ (by simp)]
lemma array_score_diff (d : Deg X T.I) (j : Y →₀ ℕ) (k : ℕ) :
    (D.maskArray T t a r z w).score (split.symm (d, j, Finsupp.single () k)) -
      (D.phaseArray T t n b s z w).score (split.symm (d, Finsupp.single () k, j)) =
    k * (a.b + b.b) / t - ∑ y, j y * ((r y).b + (s y).b) / t := by
  rw [maskArray_score, phaseArray_score, ← Finset.sum_div]
  simp only [mul_add, Finset.sum_add_distrib, add_div]
  abel
lemma array_exchange [Fact p.Prime] (l : L) :
    ∀ e, (D.maskArray T t a r z w).coeff l e =
      (D.phaseArray T t n b s z w).coeff l (swap e) * D.multiplier n (swap e) := by
  refine forall_maskDegree fun d j k => ?_
  rw [swap_block, multiplier_block, maskArray_coeff, phaseArray_coeff, ← mul_assoc,
    ← div_eq_mul_inv, eq_div_iff (D.markedCoeff_ne_zero n k), mul_comm _ (D.markedCoeff n k),
    mul_comm _ (∏ y, D.rowFactor n (j y)), markedCoeff_eq]
  simp only [rowFactor_eq]
  exact exchange_coeff ..
end LocalData
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Law ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
public class Mask.Law : Prop extends toBoseLaw : Bose.Law where
  lower {R K L X : Type} [CommRing R] [Field K] [Finite L] [Finite X]
    (T : Bose R L X) (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    (w : BoseWeight K L X) (M : Mask) (z : Signal R L X) :
    T.press P t w + (M.dummy t : EReal) ≤
      (T.mask M z).press P t (BoseWeight.rename Sum.inl w)
  upper {R K L X : Type} [CommRing R] [Field K] [Finite L] [Finite X]
    (T : Bose R L X) (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    (w : BoseWeight K L X) (M : Mask) {z : Signal R L X} {g : PL}
    (hr : T.Read z g) (hg : M.profile 0 < g 0) :
    (T.mask M z).press P t (BoseWeight.rename Sum.inl w) ≤
      T.press P t w + (M.dummy t : EReal) +
        (↑(∫ x, (M.profile x - g x)⁺ ∂bose t) : EReal)
  tap {R K L X : Type} [CommRing R] [Field K] [Finite L] [Finite X]
    (T : Bose R L X) (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    (w : BoseWeight K L X) (a : Pair) {z : Signal R L X} {g : PL}
    (hr : T.Read z g) (ha : a.b < g 0) :
    (T.addTap a z).press P t w ≤
      T.press P t w + (↑(∫ x, (a x - g x)⁺ ∂bose t) : EReal)
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Cancel ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
variable {R K L X : Type} [CommRing R] [Field K] {p : ℕ} [Finite L] [Finite X]
    {D : LocalData R K p} {T : Bose R L X} [Mask.Law]
lemma mask_cancel {M : Mask} {η : Signal R L X} {h : PL}
    (ht : T.Read η h) (hM : ∀ P, M.profile P < h P) {w : BoseWeight K L X}
    (hb : D.Balanced (T.mask M η) (BoseWeight.rename Sum.inl w)) :
    D.Balanced T w := by
  refine Rel.mono (Rel.sub hb M.dummy) (fun t P _ ha => ?_) (fun t _ H ha => ?_)
  · rw [EReal.le_sub_iff_add_le (by simp) (by simp)]
    exact Mask.Law.lower _ _ ha.pos _ _ _
  · rw [EReal.sub_le_iff_le_add (by simp) (by simp)]
    refine (Mask.Law.upper _ _ ha.pos _ _ ht (hM 0)).trans ?_
    have he (P) : (M.profile P - h P)⁺ = 0 := posPart_eq_zero.mpr (sub_nonpos.mpr (hM P).le)
    simp [he]
lemma mask_zero_cancel (M : Mask) {w : BoseWeight K L X}
    (hb : D.Balanced (T.mask M 0) (BoseWeight.rename Sum.inl w)) :
    D.Balanced T w :=
  mask_cancel (.zero (M.profile + .const 1)) (by simp) hb
end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.TapLower ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open OAI.NumberTheory.Transcendence.Tensor MeasureTheory Filter Topology
private lemma small_integral {f g : PL} (hfg : f 0 < g 0) {ε : ℝ} (he : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ ∀ (k : PL) (_ : g ≤ k) (_ : f - .const h ≤ k) (t : ℝ),
      (∫ x, (f x - k x)⁺ ∂bose t) ≤ ε := by
  let S := {x | g x ≤ f x}
  have hs : Sᶜ ∈ 𝓝 (0 : Plane) :=
    (f.continuous.continuousAt.eventually_lt g.continuous.continuousAt hfg).mono
      fun _ hx => not_le.mpr hx
  have hfin := radial_lt_top hs
  obtain ⟨h, hh, hm⟩ := exists_pos_mul_lt he (radial.real S)
  refine ⟨h, hh, fun k hgk hfk t => ?_⟩
  have hl := bose_le_radial t S
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)]
  · calc
      _ ≤ h * (bose t).real S := by
        apply (le_abs_self _).trans
        rw [← Real.norm_eq_abs]
        refine norm_setIntegral_le_of_norm_le_const (hl.trans_lt hfin) fun x _ => ?_
        rw [Real.norm_of_nonneg (posPart_nonneg _)]
        exact max_le (sub_le_comm.mp (hfk x)) hh.le
      _ ≤ h * radial.real S := mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin.ne hl) hh.le
      _ ≤ ε := by simpa [mul_comm] using hm.le
  · intro x hx
    exact posPart_eq_zero.mpr (sub_nonpos.mpr ((not_le.mp hx).le.trans (hgk x)))
lemma press_addTap_lower [Mask.Law] {R K L X : Type} [CommRing R] [Field K]
    [Finite L] [Finite X] {T : Bose R L X}
    {a : Pair} {z : Signal R L X} {g : PL}
    (hr : T.Read z g) (ha : a.b < g 0) {ε : ℝ} (he : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ ∀ (P : Pricing R K) (t : ℝ) (_ : 0 < t) (w : BoseWeight K L X),
      (T.addTap a z).press P t w ≤
        (T.addTap ⟨a.site, a.b - h⟩ z).press P t w + ε := by
  obtain ⟨h, hh, hlo⟩ := small_integral (f := a.pl) (g := g) (by simpa using ha) he
  refine ⟨h, hh, fun P t ht w => ?_⟩
  let b : Pair := ⟨a.site, a.b - h⟩
  let U := T.addTap b z
  have emb : T.Embeds U id := embeds_addTaps ..
  have hu : U.Read z (g ⊔ b.pl) :=
    (show U.Read z g by simpa using emb.read hr).sup (.tap (taps_addTaps _ _ _ ()))
  calc
    _ ≤ (U.addTap a z).press P t w := by
      have emb' : (T.addTap a z).Embeds (U.addTap a z) id := by
        unfold addTap
        refine (emb.trans (embeds_addTaps ..)).addTaps ?_
        intro i
        simp only [Function.comp_id, Signal.rename_id]
        exact taps_addTaps _ _ _ ()
      simpa using (Law.at_scale P ht).press_mono emb' w
    _ ≤ _ := by
      apply (Mask.Law.tap U P ht w a hu (ha.trans_le (le_max_left ..))).trans
      refine add_le_add_right (EReal.coe_le_coe_iff.mpr
        (hlo (g ⊔ b.pl) le_sup_left ?_ t)) _
      apply le_sup_of_le_right
      intro x
      simp [b, Pair.apply_def, add_sub_assoc]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Pressure ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Graded Pressure.Exchange
namespace Pair
public def dual (a : Pair) : Pair := ⟨a.site, -a.b⟩
variable (a : Pair)
@[simp] lemma dual_site : a.dual.site = a.site := rfl
@[simp] lemma dual_b : a.dual.b = -a.b := rfl
@[simp] lemma dual_dual : a.dual.dual = a := Pair.ext rfl (neg_neg _)
lemma dual_neg (x) : a.dual (-x) = -a x := by
  simp [apply_def, add_comm]
end Pair
namespace LocalData
variable {R K L X I Y : Type} [CommRing R] [Field K] {p : ℕ}
public def loweredDual (D : LocalData R K p) (n : ℕ) (a : Pair) : Pair :=
  (a + Pair.mk 0 (-(n * D.beta))).dual
lemma loweredDual_site (D : LocalData R K p) (n : ℕ) (a : Pair) :
    (D.loweredDual n a).site = a.site := by simp [loweredDual]
@[simp] lemma loweredDual_zero (D : LocalData R K p) (a : Pair) :
    D.loweredDual 0 a = a.dual := by
  simp [loweredDual, show Pair.mk 0 0 = 0 from rfl]
lemma loweredDual_neg (D : LocalData R K p) (n : ℕ) (a : Pair) (x) :
    D.loweredDual n a (-x) = n * D.beta - a x := by
  simp [loweredDual, Pair.dual_neg, sub_eq_add_neg]
private lemma share_read {T : Bose R L X} {z : Signal R L X} {g : PL}
    {r : Y → Pair} {c : ℝ} (hz : T.Read z g) (hg : c < g 0)
    (hr : ∀ y, c < (r y).b) (s : Finset Y) :
    ∃ f, c < f 0 ∧
      (T.addRows r).Read (Signal.rename Sum.inl z - ∑ y ∈ s, Signal.var (.inr y)) f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨g, hg, by simpa using (T.embeds_addRows r).read hz⟩
  | @insert y s hy ih =>
    obtain ⟨f, hf, hz'⟩ := ih
    refine ⟨f ⊓ (r y).pl, by simpa using And.intro hf (hr y), ?_⟩
    rw [Finset.sum_insert hy, add_comm, ← sub_sub]
    exact hz'.sub (.tap (.row _))
variable [CharZero K] [Fact p.Prime]
    {D : LocalData R K p} {P H : Pricing R K} {t : ℝ}
lemma exchange_cold [Graded.Law] [Finite X] [Fintype Y] [Finite L]
    (ha : D.Admissible t P H)
    (T : Bose R L X) (a : Pair) (r : Y → Pair)
    (n : ℕ) (z : Signal R L X) (w : BoseWeight K L X) :
    (T.maskSide a r z).press H t (BoseWeight.rename Sum.inl w) =
      (T.phaseSide a.dual (fun y => (r y).dual)).press H t (D.phaseWeight n z w) := by
  rw [press_maskSide _ _ _ _ _ _ _ ha.cold_map, press_phaseSide _ _ _ _ _ _ _ _ ha.cold_map]
  refine (Law.press H.price).diagonal_eq _ _ swap (D.multiplier n) (D.multiplier_ne_zero n)
    (D.pure_multiplier n _) ?_ rfl (D.array_exchange _ _ _ _ _ _ _ _ _) ?_
  · exact degreeView_swap (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  · refine forall_maskDegree fun d j k => ?_
    rw [ha.cold, add_zero, swap_block, ← sub_eq_zero, array_score_diff]
    simp
variable [Fintype Y]
private lemma log_multiplier (v : AbsoluteValue K ℝ) (n : ℕ) (d : Deg X I)
    (k : ℕ) (j : Y →₀ ℕ) :
    Real.log (v (D.multiplier n (split.symm (d, Finsupp.single () k, j)))) =
      (∑ y, (Real.log (v (D.coeff (j y))) + j y * (n * Real.log (v D.s)))) -
      (Real.log (v (D.coeff k)) + k * (n * Real.log (v D.s))) := by
  have hm (i : ℕ) : Real.log (v (D.markedCoeff n i)) =
      Real.log (v (D.coeff i)) + i * (n * Real.log (v D.s)) := by
    rw [markedCoeff, map_mul, Real.log_mul (v.ne_zero (D.coeff_ne_zero i))
      (v.ne_zero (pow_ne_zero _ (pow_ne_zero _ D.s_ne_zero))),
      map_pow, map_pow, Real.log_pow, Real.log_pow]
  have hr (i : ℕ) : v (D.rowFactor n i) = v (D.markedCoeff n i) := by
    rw [rowFactor, map_mul, map_pow, v.map_neg, map_one, one_pow, one_mul]
  rw [multiplier_block, map_mul, map_prod, map_inv₀]
  simp_rw [hr]
  have hz (i) := v.ne_zero (D.markedCoeff_ne_zero n i)
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr fun _ _ => hz _) (inv_ne_zero (hz k)),
    Real.log_inv, Real.log_prod (fun _ _ => hz _)]
  simp only [hm, sub_eq_add_neg]
variable [Finite X] [Finite L]
private lemma exchange_perturbed [Graded.Law] (ha : D.Admissible t P H)
    {h C : ℝ} (hc : ∀ k, -Real.log (P.v (D.coeff k)) ≤ (h * k + C) / t)
    (T : Bose R L X) (a : Pair) (r : Y → Pair)
    (n : ℕ) (z : Signal R L X) (w : BoseWeight K L X) :
    (T.maskSide ⟨a.site, a.b - h⟩ r z).press P t (BoseWeight.rename Sum.inl w) ≤
      (T.phaseSide (D.loweredDual n a) (fun y => D.loweredDual n (r y))).press P t
        (D.phaseWeight n z w) + (↑(C / t) : EReal) := by
  rw [press_maskSide _ _ _ _ _ _ _ ha.hot_map, press_phaseSide _ _ _ _ _ _ _ _ ha.hot_map]
  refine (Law.press P.price).diagonal _ _ swap (D.multiplier n) (D.pure_multiplier n _)
    ?_ ?_ (D.array_exchange _ _ _ _ _ _ _ _ _) ?_
  · exact degreeView_swap (fun _ => rfl) (fun _ => rfl)
      (fun y => (D.loweredDual_site n (r y)).symm) (fun _ => (D.loweredDual_site n a).symm)
  · exact le_refl _
  refine forall_maskDegree fun d j k _ => ?_
  rw [swap_block, log_multiplier, ha.hot_s, ← sub_le_iff_le_add', add_sub_right_comm,
    array_score_diff]
  have hr : (∑ y, (Real.log (P.v (D.coeff (j y))) + j y * (n * (D.beta / t)))) ≤
      ∑ y, j y * ((r y).b + (D.loweredDual n (r y)).b) / t := by
    refine Finset.sum_le_sum fun y _ => ?_
    simp only [loweredDual, Pair.dual_b, Pair.add_b]
    linear_combination Real.log_nonpos (P.v.nonneg _) (ha.coeff_le_one (j y))
  simp only [loweredDual, Pair.dual_b, Pair.add_b] at hr ⊢
  linear_combination hr + hc k
open Filter
omit [CharZero K] [Fact p.Prime] in
lemma Rel.trans_left {f g f' : Pricing R K → ℝ → EReal} (h : D.Rel f g)
    (h' : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ P H,
      D.Admissible t P H → f' P t ≤ f P t + ε) :
    D.Rel f' g := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with t hm hn P H ha
  refine (hn P H ha).trans ((add_le_add_left (hm P H ha) _).trans ?_)
  rw [add_assoc, ← EReal.coe_add, add_halves]
lemma exchange_hot [Mask.Law] (D : LocalData R K p)
    {T : Bose R L X} {z : Signal R L X} {g : PL}
    (a : Pair) (r : Y → Pair) (n : ℕ)
    (hz : T.Read z g) (hg : a.b < g 0) (hr : ∀ y, a.b < (r y).b)
    (w : BoseWeight K L X) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ P H, D.Admissible t P H →
      (T.maskSide a r z).press P t (BoseWeight.rename Sum.inl w) ≤
        (T.phaseSide (D.loweredDual n a) (fun y => D.loweredDual n (r y))).press P t
          (D.phaseWeight n z w) + ε := by
  intro ε hε
  obtain ⟨f, hf, hz'⟩ := share_read hz hg hr Finset.univ
  obtain ⟨h, hh, hlo⟩ :=
    Bose.press_addTap_lower (K := K) (a := a) hz' hf (half_pos hε)
  obtain ⟨C, _, hc⟩ := D.log_coeff_bound hh
  have he : ∀ᶠ t in atTop, C / t ≤ ε / 2 :=
    tendsto_const_nhds.div_atTop tendsto_id |>.eventually (ge_mem_nhds (half_pos hε))
  filter_upwards [he] with t ht P H ha
  refine (hlo P t ha.pos _).trans ?_
  apply le_trans (add_le_add_left (exchange_perturbed ha (hc ha) T a r n z w) _)
  rw [add_assoc, ← EReal.coe_add]
  exact add_le_add_right (EReal.coe_le_coe_iff.mpr (by linarith only [ht])) _
end LocalData
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Paired ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
open Bose
variable {R K L X : Type} [CommRing R] [Field K] {p : ℕ}
private def base (T : Bose R L X) (A J : Pair) : Bose R L (X ⊕ Unit) :=
  (T.addRows (fun _ => A)).addTap J (Signal.var (.inr ()))
private def negU : Signal R L (X ⊕ Unit) := -Signal.var (.inr ())
private lemma read_negU (T : Bose R L X) (A J : Pair) :
    (base T A J).Read negU A.pl :=
  Read.neg (Read.tap (.row _))
private abbrev noRows : Empty → Pair := Empty.elim
private abbrev dummy {A J B : Pair} (hJ : J.b < A.b) (hB : -B.b < A.b) : Mask where
  Y := Unit
  I := Unit
  J := fun _ => Unit
  row := fun _ => A
  head := fun _ => B.dual
  side := fun _ _ => J
  head_lt := fun _ _ => hB
  side_lt := fun _ _ => hJ
section
variable [Finite L] [Finite X] (T : Bose R L X) (P : Pricing R K)
    {t : ℝ} (ht : 0 < t) (w : BoseWeight K L X)
include ht
private lemma mask_eq [Bose.Law] {A J B : Pair} (hJ : J.b < A.b) (hB : -B.b < A.b) :
    ((base T A J).maskSide B.dual noRows negU).press P t
      (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) =
    (T.mask (dummy hJ hB) 0).press P t (BoseWeight.rename Sum.inl w) := by
  let e := Equiv.sumEmpty (X ⊕ Unit) Empty
  refine (Law.at_scale P ht).press_yoneda e ?_ ?_
  · rw [BoseWeight.rename_rename]
    exact BoseWeight.rename_id _
  · intro Z _ V f hf
    rw [maskSide, addTap_embeds_iff, addRows_embeds_iff (hf.comp e.injective)]
    change ((base T A J).Embeds V f ∧ _) ∧ _ ↔ _
    rw [base, addTap_embeds_iff, mask, addTaps_embeds_iff]
    simp only [dummy, Mask.Tap, Mask.tapSig, Mask.tapLoc, Mask.share, Option.elim_none,
      Sum.forall, Sigma.forall, Unique.forall_iff, Sum.elim_inl, Sum.elim_inr, map_zero,
      Finset.univ_unique, Finset.sum_singleton, zero_sub, IsEmpty.forall_iff,
      Finset.univ_eq_empty, Finset.sum_empty, sub_zero, negU, map_neg, Signal.rename_var,
      and_true, and_assoc]
    exact and_congr_right' and_comm
variable [CharZero K] (D : LocalData R K p)
private lemma phase_eq [Bose.Law] (A J B : Pair) (s : Empty → Pair) :
    ((base T A J).phaseSide B s).press P t
      (D.phaseWeight 0 negU (BoseWeight.rename Sum.inl w)) =
    (T.paired A J B).press P t (D.pairedWeight w) := by
  let e : ((X ⊕ Unit) ⊕ Unit) ≃ (X ⊕ Bool) :=
    (Equiv.sumAssoc ..).trans (.sumCongr (.refl _) Equiv.boolEquivPUnitSumPUnit.symm)
  refine (Law.at_scale P ht).press_yoneda e ?_ ?_
  · rw [phaseWeight, pairedWeight, map_mul, BoseWeight.rename_rename, BoseWeight.rename_rename,
      D.rename_phase 0 ((Signal.Vanishes.var _).mul_left _)]
    simp only [negU, map_mul, map_neg, Signal.rename_var]
    rfl
  · intro Z _ V f hf
    have h := hf.comp e.injective
    rw [phaseSide, base, addTaps_embeds_iff, addRows_embeds_iff h, addTap_embeds_iff,
      addRows_embeds_iff (h.comp Sum.inl_injective), paired, addTap_embeds_iff,
      addRows_embeds_iff hf]
    simp only [Signal.rename_var, IsEmpty.forall_iff, and_true, Unique.forall_iff,
      Bool.forall_bool, and_assoc]
    exact and_congr_right' (and_congr_right' and_comm)
omit ht in
private lemma balanced_dummy [Mask.Law] [Fact p.Prime]
    {A J B : Pair} (hJ : J.b < A.b) (hB : -B.b < A.b)
    (hb : D.Balanced (T.paired A J B) (D.pairedWeight w)) :
    D.Balanced (T.mask (dummy hJ hB) 0) (BoseWeight.rename Sum.inl w) := by
  have hc (t P H) (ha : D.Admissible t P H) :
      (T.paired A J B).press H t (D.pairedWeight w) ≤
      (T.mask (dummy hJ hB) 0).press H t (BoseWeight.rename Sum.inl w) := by
    rw [← mask_eq _ _ ha.pos, exchange_cold ha _ _ _ 0, Pair.dual_dual,
      phase_eq _ _ ha.pos]
  refine Rel.trans_left (Rel.mono hb (fun _ _ _ _ => le_rfl) hc) ?_
  intro ε hε
  have hx := D.exchange_hot B.dual noRows 0 (read_negU T A J) (by simpa using hB)
    (fun y => y.elim) (BoseWeight.rename Sum.inl w) ε hε
  filter_upwards [hx] with t h P H ha
  specialize h P H ha
  rw [mask_eq _ _ ha.pos _ hJ hB, loweredDual_zero, Pair.dual_dual, phase_eq _ _ ha.pos] at h
  exact h
end
theorem pairedLaw [Mask.Law] : PairedLaw where
  cancel hJ hB hb := mask_zero_cancel _ (balanced_dummy _ _ _ hJ hB hb)
end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.ProofModel ===
section
noncomputable section
open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
public structure Setup (R K : Type) [CommRing R] [Field K] where
  P : Pricing R K
  t : ℝ
  ht : 0 < t
  law : LawAt P t
variable {R K L X Y I J : Type} [CommRing R] [Field K]
public def coord (y : Y) : Y → R := by
  classical
  exact Pi.single y 1
lemma coord_ne {x y : Y} (h : x ≠ y) : coord (R := R) y x = 0 := by
  classical
  exact Pi.single_eq_of_ne h _
lemma coord_unit : coord (R := R) () = fun _ => 1 := by
  funext ⟨⟩
  simp [coord]
variable [Fintype Y] [Finite I] [Finite J]
@[simp]
lemma lin_coord (y : Y) (z : Y → Signal R L X) :
    Signal.lin (coord y) z = z y := by
  classical
  simp [Signal.lin, coord, Pi.single_apply, ite_smul]
@[simp]
lemma lin_unit (z : Unit → Signal R L X) :
    Signal.lin (fun _ => 1) z = z () := by
  simp [Signal.lin]
variable (S : Setup R K) (r : Y → Pair) (a : I → Pair) (A : I → Y → R)
lemma model_taps (i : I) : (model r a A).Taps (Signal.lin (A i) Signal.var) (a i) :=
  Taps.tap (T := model r a A) i
section
variable {r a A}
lemma model_taps_of_mem {b : Pair} {B : Y → R} (h : ∃ i, a i = b ∧ A i = B) :
    (model r a A).Taps (Signal.lin B Signal.var) b := by
  obtain ⟨i, rfl, rfl⟩ := h
  exact model_taps r a A i
end
lemma model_row (y : Y) : (model r a A).Taps (Signal.var y) (r y) :=
  Taps.row (T := model r a A) y
lemma model_embeds_iff {V : Bose R Unit X} {f : Y → X} (hf : Function.Injective f) :
    (model r a A).Embeds V f ↔
      (∀ y, V.row (f y) = r y) ∧
      ∀ i, V.Taps (Signal.lin (A i) (fun y => Signal.var (f y))) (a i) := by
  constructor
  · intro h
    refine ⟨h.row, fun i => ?_⟩
    simpa using h.taps (model_taps r a A i)
  · rintro ⟨hr, ht⟩
    refine ⟨hf, sup_le_sup bot_le le_rfl, hr, fun i => ?_⟩
    change V.Taps (Signal.rename f (Signal.lin (A i) Signal.var)) (a i)
    simpa using ht i
namespace Setup
public def cost (S : Setup R K) (r : Y → Pair) (a : I → Pair) (A : I → Y → R) : EReal :=
  (model r a A).press S.P S.t
section
variable {r a A}
lemma cost_mono {b : J → Pair} {B : J → Y → R}
    (h : ∀ i, (model r b B).Taps (Signal.lin (A i) Signal.var) (a i)) :
    S.cost r a A ≤ S.cost r b B :=
  S.law.press_mono_one (embeds_id le_rfl rfl h)
lemma cost_mono_reindex {b : J → Pair} {B : J → Y → R}
    (h : ∀ i, ∃ j, b j = a i ∧ B j = A i) :
    S.cost r a A ≤ S.cost r b B :=
  S.cost_mono fun i => model_taps_of_mem (h i)
end
lemma cost_eq_zero
    (h : ∀ (X : Type) (z : Y → Signal R Unit X) (T : Bose R Unit X),
      (∀ y, T.Taps (z y) (r y)) → ∀ i, T.Taps (Signal.lin (A i) z) (a i)) :
    S.cost r a A = 0 := by
  let T := Bose.empty R (⊥ : View _ Unit)
  have e := S.law.press_addModel T r a A 1
  rw [S.law.press_addTaps (h _ _ (T.addRows r) (fun y =>
      Taps.row (T := T.addRows r) (.inr y))), S.law.press_addRows, S.law.press_empty] at e
  have ee := congrArg (· - (↑(S.P.price.center (⊥ : View _ Unit)) : EReal)) e.symm
  rw [EReal.add_sub_cancel_left, ← EReal.coe_sub, sub_self, EReal.coe_zero] at ee
  exact ee
lemma cost_empty [IsEmpty I] : S.cost r a A = 0 :=
  S.cost_eq_zero r a A fun _ _ _ _ => isEmptyElim
lemma cost_nonneg : 0 ≤ S.cost r a A := by
  rw [← S.cost_empty r Empty.elim Empty.elim]
  exact S.cost_mono isEmptyElim
lemma increment [Finite L] [Finite X] (b : J → Pair) (B : J → Y → R)
    (T : Bose R L X) (z : Y → Signal R L X) (w : BoseWeight K L X)
    (hr : ∀ y, T.Taps (z y) (r y))
    (ha : ∀ i, T.Taps (Signal.lin (A i) z) (a i)) :
    (T.addTaps b (fun j => Signal.lin (B j) z)).press S.P S.t w + S.cost r a A ≤
      T.press S.P S.t w + S.cost r (Sum.elim a b) (Sum.elim A B) := by
  unfold cost
  rw [← model_addTaps]
  exact S.law.increment T r a b A B z hr ha w
public def scalar (c : Pair) (a : I → Pair) : EReal :=
  S.cost (fun _ : Unit => c) a (fun _ _ => 1)
lemma scalar_nonneg (c : Pair) (a : I → Pair) : 0 ≤ S.scalar c a :=
  S.cost_nonneg ..
lemma scalar_base (c : Pair) (a : I → Pair) (h : ∀ i, a i = c) : S.scalar c a = 0 := by
  refine S.cost_eq_zero _ _ _ fun _ _ _ hr i => ?_
  rw [lin_unit, h i]
  exact hr ()
lemma scalar_increment [Finite L] [Finite X] (c : Pair) (a : I → Pair) (b : J → Pair)
    (T : Bose R L X) (z : Signal R L X) (w : BoseWeight K L X)
    (hc : T.Taps z c) (ha : ∀ i, T.Taps z (a i)) :
    (T.addTaps b (fun _ => z)).press S.P S.t w + S.scalar c a ≤
      T.press S.P S.t w + S.scalar c (Sum.elim a b) := by
  have h := S.increment (fun _ : Unit => c) a (fun _ _ => 1) b (fun _ _ => 1) T
    (fun _ => z) w (fun _ => hc) (by simpa using ha)
  have he : (Sum.elim (fun _ _ => 1) (fun _ _ => 1) : I ⊕ J → Unit → R) =
      (fun _ _ => 1) := by funext i; cases i <;> rfl
  simpa only [scalar, he, lin_unit] using h
lemma diagonal {ι : Y → Type} [∀ y, Finite (ι y)] (d : ∀ y, ι y → Pair) :
    S.cost r (fun p : Σ y, ι y => d p.1 p.2) (fun p => coord p.1) =
      ∑ y, S.scalar (r y) (d y) := by
  classical
  induction h : Nat.card Y using Nat.strong_induction_on generalizing Y with
  | h n ih =>
    cases isEmpty_or_nonempty Y with
    | inl _ => rw [S.cost_empty, Fintype.sum_empty]
    | inr hY =>
      obtain ⟨y⟩ := hY
      let Z := {z // z ≠ y}
      have hlt : Nat.card Z < n := by
        rw [← h]
        exact Finite.card_subtype_lt fun hy => hy rfl
      rw [Fintype.sum_eq_add_sum_subtype_ne _ y,
        ← ih _ hlt (fun z : Z => r z) (fun z => d z) rfl, add_comm]
      symm
      unfold scalar cost
      rw [← S.law.press_addModel, map_one]
      let e : Z ⊕ Unit ≃ Y :=
        (Equiv.optionEquivSumPUnit Z).symm.trans (Equiv.optionSubtypeNe y)
      apply S.law.press_yoneda e (map_one _)
      intro X _ V f hf
      rw [addTaps_embeds_iff, addRows_embeds_iff (hf.comp e.injective),
        model_embeds_iff _ _ _ ((hf.comp e.injective).comp Sum.inl_injective),
        model_embeds_iff _ _ _ hf]
      simp only [lin_coord, lin_unit, Signal.rename_var, Sigma.forall,
        e.surjective.forall, Sum.forall, Unique.forall_iff (α := Unit)]
      rw [and_assoc]
      exact and_and_and_comm
end Setup
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.ProofRegular ===
section
noncomputable section
open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose MeasureTheory OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
variable {R K L X Y I J : Type} [CommRing R] [Field K]
public def Below (a b : Pair) : Prop := a = b ∨ a.b < b.b
lemma Below.le {a b : Pair} (h : Below a b) : a.b ≤ b.b := by
  rcases h with rfl | h
  · exact le_rfl
  · exact h.le
lemma Below.refl (a : Pair) : Below a a := .inl rfl
public def Regular (r : Y → Pair) (a : I → Pair) (A : I → Y → R) : Prop :=
  ∀ i y, A i y ≠ 0 → Below (a i) (r y)
lemma Regular.join {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
    {b : J → Pair} {B : J → Y → R} (ha : Regular r a A) (hb : Regular r b B) :
    Regular r (Sum.elim a b) (Sum.elim A B) :=
  fun
  | .inl i => ha i
  | .inr j => hb j
namespace Setup
variable [Fintype Y] [Finite I] [Finite J] (S : Setup R K)
lemma wire (c d : Pair) (hd : d.b < 0) :
    S.scalar c (fun _ : Unit => c + d) = (↑(∫ p, (d p)⁺ ∂bose S.t) : EReal) := by
  rw [integral_pair_bose S.ht hd]
  simpa only [scalar, cost, Pair.add_b, Pair.add_site, add_sub_cancel_left] using
    S.law.wire c (c + d) (by simpa using hd)
lemma cost_join (r : Y → Pair) (a : I → Pair) (A : I → Y → R)
    (b : J → Pair) (B : J → Y → R) :
    S.cost r (Sum.elim a b) (Sum.elim A B) ≤ S.cost r a A + S.cost r b B := by
  have h := S.increment r Empty.elim Empty.elim b B (model r a A) Signal.var 1
    (model_row r a A) isEmptyElim
  rw [S.cost_empty, add_zero, model_addTaps] at h
  refine h.trans (add_le_add_right (S.cost_mono_reindex ?_) _)
  rintro (e|j)
  · exact e.elim
  · exact ⟨j, rfl, rfl⟩
lemma scalar_finite (c : Pair) (a : I → Pair) (ha : ∀ i, Below (a i) c) :
    S.scalar c a < ⊤ := by
  induction h : Nat.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    cases isEmpty_or_nonempty I with
    | inl _ =>
      rw [S.scalar_base _ _ isEmptyElim]
      exact EReal.zero_lt_top
    | inr hI =>
      obtain ⟨i⟩ := hI
      have hi : S.scalar c (fun _ : Unit => a i) < ⊤ := by
        rcases ha i with he | hlt
        · rw [S.scalar_base _ _ (fun _ => he)]
          exact EReal.zero_lt_top
        · unfold scalar cost
          rw [S.law.wire c (a i) hlt]
          exact EReal.coe_lt_top _
      have hlt : Nat.card {j // j ≠ i} < n := by
        rw [← h]
        exact Finite.card_subtype_lt fun h => h rfl
      have hrest := ih _ hlt (fun j : {j // j ≠ i} => a j) (fun j => ha j) rfl
      unfold scalar at hi hrest ⊢
      apply lt_of_le_of_lt _ (EReal.add_lt_top hi.ne hrest.ne)
      refine le_trans (S.cost_mono_reindex ?_) (S.cost_join _ _ _ _ _)
      intro j
      by_cases he : j = i
      · subst j
        exact ⟨.inl (), rfl, rfl⟩
      · exact ⟨.inr ⟨j, he⟩, rfl, rfl⟩
lemma cost_finite {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
    (ha : Regular r a A) : S.cost r a A < ⊤ := by
  let d (y) (i : {i // A i y ≠ 0}) := a i
  have hsum : ∑ y, S.scalar (r y) (d y) < ⊤ :=
    Finset.sum_induction _ (· < ⊤) (fun _ _ hx hy => EReal.add_lt_top hx.ne hy.ne)
      EReal.zero_lt_top (fun y _ => S.scalar_finite _ _ (fun i => ha _ _ i.prop))
  rw [← S.diagonal] at hsum
  apply lt_of_le_of_lt _ hsum
  refine S.cost_mono fun i => Taps.sum fun y _ => ?_
  by_cases h : A i y = 0
  · rw [h, zero_smul]
    exact Taps.zero _
  · apply Taps.smul
    rw [← lin_coord y Signal.var]
    exact model_taps_of_mem ⟨⟨y, i, h⟩, rfl, rfl⟩
lemma exists_cost {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
    (ha : Regular r a A) : ∃ c : ℝ, S.cost r a A = c :=
  ⟨_, (EReal.coe_toReal (S.cost_finite ha).ne
    (lt_of_lt_of_le EReal.bot_lt_zero (S.cost_nonneg r a A)).ne').symm⟩
end Setup
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.ProofExtrusion ===
section
open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose MeasureTheory
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
variable {R K Y I : Type} [CommRing R] [Field K]
noncomputable section
public def Full (r : Y → Pair) (a : I → Pair) (A : I → Y → R) : Prop :=
  ∀ y, ∃ i, a i = r y ∧ A i = coord y
public def extrude (a : I → Pair) (d : Pair) : I ⊕ I → Pair :=
  Sum.elim a (fun i => a i + d)
lemma Regular.extrude {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
    (h : Regular r a A) {d : Pair} (hd : d.b < 0) :
    Regular r (extrude a d) (Sum.elim A A) :=
  h.join fun i y hy => .inr (by
    rw [Pair.add_b]
    exact (add_lt_of_neg_right _ hd).trans_le (h i y hy).le)
end
namespace Setup
variable [Fintype Y] [Finite I] (S : Setup R K)
  (r : Y → Pair) (a : I → Pair) (A : I → Y → R)
noncomputable section
private def E (d : Pair) : EReal :=
  S.cost r (extrude a d) (Sum.elim A A)
private def H (S : Setup R K) (Y : Type) [Fintype Y] (d : Pair) : ℝ :=
  Fintype.card Y * ∫ p, (d p)⁺ ∂bose S.t
private lemma H_wires {d : Pair} (hd : d.b < 0) :
    (↑(S.H Y d) : EReal) =
      S.cost r (fun p : Σ _ : Y, Unit => r p.1 + d) (fun p => coord p.1) := by
  rw [S.diagonal r (fun y (_ : Unit) => r y + d)]
  simp_rw [S.wire _ _ hd]
  simp [H, EReal.nsmul_eq_mul]
private lemma H_double {d : Pair} (hd : d.b < 0) :
    S.H Y (d + d) = S.H Y d + S.H Y d := by
  have e (x : ℝ) : (x + x)⁺ = x⁺ + x⁺ := by
    rw [← two_mul, ← two_mul]
    change max _ 0 = _ * max _ 0
    simpa only [mul_zero] using (mul_max_of_nonneg x 0 (by norm_num : (0 : ℝ) ≤ 2)).symm
  simp only [H, Pair.add_apply, e]
  have hi := integrable_pair_bose S.t hd
  rw [integral_add hi hi, mul_add]
private lemma E_zero : S.E r a A 0 = S.cost r a A := by
  apply le_antisymm
  · apply S.cost_mono_reindex
    rintro (i | i)
    · exact ⟨i, rfl, rfl⟩
    · exact ⟨i, (add_zero _).symm, rfl⟩
  · exact S.cost_mono_reindex fun i => ⟨.inl i, rfl, rfl⟩
private lemma H_le (h : Full r a A) {d : Pair} (hd : d.b < 0) :
    (↑(S.H Y d) : EReal) ≤ S.E r a A d := by
  rw [S.H_wires r hd]
  refine S.cost_mono_reindex fun p => ?_
  obtain ⟨i, hi, hi'⟩ := h p.1
  exact ⟨.inr i, congrArg (· + d) hi, hi'⟩
private lemma E_collapsed {d : Pair} (hd : d.b < 0) :
    S.E 0 0 A d ≤ (↑(S.H Y d) : EReal) := by
  rw [S.H_wires 0 hd]
  apply S.cost_mono
  rintro (i | i)
  · exact Taps.lin _ (fun y => model_row _ _ _ y)
  · refine Taps.lin _ fun y => ?_
    rw [← lin_coord y Signal.var]
    exact model_taps_of_mem ⟨⟨y, ()⟩, rfl, rfl⟩
private lemma halved {V : Type} [AddCommGroup V] [Module ℝ V] {x y z : V}
    (h : y + z = x + x) :
    (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z = x := by
  rw [← smul_add, h, smul_add, ← add_smul]
  norm_num
private lemma half_cost (r₁ r₂ : Y → Pair) (a₁ a₂ : I → Pair) :
    S.cost ((1 / 2 : ℝ) • r₁ + (1 / 2 : ℝ) • r₂) ((1 / 2 : ℝ) • a₁ + (1 / 2 : ℝ) • a₂) A ≤
      (↑(1 / 2 : ℝ) : EReal) * S.cost r₁ a₁ A + (↑(1 / 2 : ℝ) : EReal) * S.cost r₂ a₂ A :=
  S.law.press_convex (model r₁ a₁ A) r₁ r₂ a₁ a₂
    (by norm_num) (by norm_num) (by norm_num) 1
private lemma E_midpoint (d : Pair)
    (r₁ r₂ : Y → Pair) (a₁ a₂ : I → Pair) (d₁ d₂ : Pair)
    (hr : r₁ + r₂ = r + r) (ha : a₁ + a₂ = a + a) (hd : d₁ + d₂ = d + d) :
    S.E r a A d + S.E r a A d ≤ S.E r₁ a₁ A d₁ + S.E r₂ a₂ A d₂ := by
  have he : extrude a₁ d₁ + extrude a₂ d₂ = extrude a d + extrude a d := by
    funext i
    cases i with
    | inl i => exact congrFun ha i
    | inr i =>
      have h : a₁ i + a₂ i = a i + a i := congrFun ha i
      simp only [extrude, Pi.add_apply, Sum.elim_inr]
      rw [add_add_add_comm, h, hd, add_add_add_comm]
  have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h := S.half_cost (Sum.elim A A) r₁ r₂ (extrude a₁ d₁) (extrude a₂ d₂)
  rw [halved hr, halved he] at h
  have eq (p : EReal) : (↑(1 / 2 : ℝ) : EReal) * p + (↑(1 / 2 : ℝ) : EReal) * p = p := by
    rw [← EReal.right_distrib_of_nonneg (EReal.coe_nonneg.mpr hh) (EReal.coe_nonneg.mpr hh),
      ← EReal.coe_add]
    norm_num
  have h' := add_le_add h h
  rw [add_add_add_comm, eq, eq] at h'
  exact h'
private lemma E_bound {d : Pair} (hd : d.b < 0) :
    S.E r a A d + S.E r a A d ≤
      S.cost (r + r) (a + a) A + (↑(S.H Y d + S.H Y d) : EReal) := by
  rw [← S.H_double hd]
  apply (S.E_midpoint r a A d (r + r) 0 (a + a) 0 0 (d + d)
    (add_zero _) (add_zero _) (zero_add _)).trans
  rw [S.E_zero]
  exact add_le_add_right (S.E_collapsed A (add_neg hd hd)) _
private lemma cost_translate (d : Pair) :
    S.cost (fun y => r y + d) (fun i => a i + d) A = S.cost r a A :=
  S.law.model_translate ..
private lemma E_double (h : Full r a A) (d : Pair) :
    S.E r a A (d + d) + S.cost r a A = S.E r a A d + S.E r a A d := by
  apply le_antisymm
  ·
    have inc := S.increment (fun y => r y + d) (fun i => a i + d) A
      (fun i => a i + d + d) A (model r (extrude a d) (Sum.elim A A)) Signal.var 1
      (fun y => by
        obtain ⟨i, hi, hi'⟩ := h y
        rw [← lin_coord y Signal.var]
        exact model_taps_of_mem ⟨.inr i, congrArg (· + d) hi, hi'⟩)
      (fun i => model_taps_of_mem ⟨.inr i, rfl, rfl⟩)
    have e : Sum.elim (fun i => a i + d) (fun i => a i + d + d) =
        fun k => extrude a d k + d := by funext k; cases k <;> rfl
    rw [model_addTaps, e, S.cost_translate, S.cost_translate] at inc
    refine le_trans (add_le_add_left (S.cost_mono_reindex ?_) _) inc
    rintro (i | i)
    · exact ⟨.inl (.inl i), rfl, rfl⟩
    · exact ⟨.inr i, add_assoc _ _ _, rfl⟩
  · rw [← S.E_zero r a A]
    exact S.E_midpoint r a A d r r a a (d + d) 0 rfl rfl (add_zero _)
private lemma bounded_doubles {α : Type} (f : α → ℝ) (b c : ℝ)
    (h : ∀ x, b ≤ f x ∧ f x ≤ c ∧ ∃ y, f y = f x + f x)
    (x : α) : f x = 0 := by
  have hu : BddAbove (Set.range f) := ⟨c, by rintro _ ⟨i, rfl⟩; exact (h i).2.1⟩
  have hl : BddBelow (Set.range f) := ⟨b, by rintro _ ⟨i, rfl⟩; exact (h i).1⟩
  have : Nonempty α := ⟨x⟩
  have hu' : ⨆ i, f i ≤ (⨆ i, f i) / 2 := by
    apply ciSup_le
    intro i
    obtain ⟨j, hj⟩ := (h i).2.2
    linarith [le_ciSup hu j]
  have hl' : (⨅ i, f i) / 2 ≤ ⨅ i, f i := by
    apply le_ciInf
    intro i
    obtain ⟨j, hj⟩ := (h i).2.2
    linarith [ciInf_le hl j]
  linarith [le_ciSup hu x, ciInf_le hl x]
lemma cost_extrude (hreg : Regular r a A) (h : Full r a A)
    {d : Pair} (hd : d.b < 0) :
    S.cost r (extrude a d) (Sum.elim A A) =
      S.cost r a A +
        (↑(Fintype.card Y * ∫ p, (d p)⁺ ∂bose S.t) : EReal) := by
  obtain ⟨b, hb⟩ := S.exists_cost hreg
  have hreg' : Regular (r + r) (a + a) A := by
    intro i y hy
    rcases hreg i y hy with he | hlt
    · left
      simp [he]
    · exact .inr (add_lt_add hlt hlt)
  obtain ⟨c, hc⟩ := S.exists_cost hreg'
  choose f hf using fun x : {x : Pair // x.b < 0} =>
    show ∃ v : ℝ, S.E r a A x = v from S.exists_cost (hreg.extrude x.prop)
  change S.E r a A d = _ + (↑(S.H Y d) : EReal)
  rw [hb, ← EReal.coe_add, hf ⟨d, hd⟩, EReal.coe_eq_coe_iff, ← sub_eq_zero]
  refine bounded_doubles (fun x => f x - (b + S.H Y x)) (-b) (c / 2 - b) ?_ ⟨d, hd⟩
  intro x
  refine ⟨?_, ?_, ?_⟩
  · have lo := S.H_le r a A h x.prop
    rw [hf x, EReal.coe_le_coe_iff] at lo
    linarith
  · have hi := S.E_bound r a A x.prop
    rw [hf x, hc, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hi
    linarith
  · let y : {y : Pair // y.b < 0} := ⟨x.val + x.val, add_neg x.prop x.prop⟩
    refine ⟨y, ?_⟩
    have he := S.E_double r a A h x
    change S.E r a A y + _ = _ at he
    rw [hf y, hb, hf x, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff] at he
    have he' : S.H Y y = S.H Y x + S.H Y x := S.H_double x.prop
    linarith
end
end Setup
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.ProofBox ===
section
noncomputable section
open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose MeasureTheory OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
variable {R K L X Y I J : Type} [CommRing R] [Field K]
public def box : List Pair → Set Pair
  | [] => {0}
  | d :: l => box l ∪ (· + d) '' box l
public instance box_finite (l : List Pair) : Finite (box l) := by
  change Set.Finite (box l)
  induction l with
  | nil => exact Set.finite_singleton _
  | cons _ _ ih => exact ih.union (ih.image _)
lemma box_cons_left {l : List Pair} {x : Pair} (hx : x ∈ box l) (d : Pair) :
    x ∈ box (d :: l) := by rw [box]; exact .inl hx
lemma box_cons_right {l : List Pair} {x : Pair} (hx : x ∈ box l) (d : Pair) :
    x + d ∈ box (d :: l) := by rw [box]; exact .inr ⟨_, hx, rfl⟩
lemma zero_box (l : List Pair) : 0 ∈ box l := by
  induction l with
  | nil => simp [box]
  | cons _ _ ih => exact box_cons_left ih _
public instance box_nonempty (l : List Pair) : Nonempty (box l) :=
  ⟨⟨0, zero_box l⟩⟩
lemma Below.add {a b c d : Pair} (h : Below a b) (h' : Below c d) :
    Below (a + c) (b + d) := by
  rcases h with rfl | h
  · rcases h' with rfl | h'
    · exact .refl _
    · exact .inr (add_lt_add_right h' _)
  · exact .inr (add_lt_add_of_lt_of_le h h'.le)
lemma box_below {l : List Pair} (hl : ∀ d ∈ l, d.b < 0)
    {x : Pair} (hx : x ∈ box l) : Below x 0 := by
  induction l generalizing x with
  | nil => exact .inl (by simpa [box] using hx)
  | cons d l ih =>
    rw [List.forall_mem_cons] at hl
    rw [box] at hx
    rcases hx with hx | ⟨y, hy, rfl⟩
    · exact ih hl.2 hx
    · simpa using (ih hl.2 hy).add (show Below d 0 from .inr hl.1)
lemma box_le {l : List Pair} {x : Pair} (hx : x ∈ box l) (p : Plane) :
    x p ≤ hinges l p := by
  induction l generalizing x with
  | nil =>
    obtain rfl : x = 0 := by simpa [box] using hx
    simp
  | cons d l ih =>
    rw [hinges_cons, PL.add_apply, add_comm]
    change _ ≤ _ + (d p)⁺
    rw [box] at hx
    rcases hx with hx | ⟨y, hy, rfl⟩
    · exact (ih hx).trans (le_add_of_nonneg_right (posPart_nonneg _))
    · rw [Pair.add_apply]
      exact add_le_add (ih hy) (le_max_left ..)
lemma box_greedy (l : List Pair) (p : Plane) :
    ∃ x ∈ box l, x p = hinges l p ∧
      ∀ d ∈ l, x + (if d p ≤ 0 then d else -d) ∈ box l := by
  induction l with
  | nil => exact ⟨0, zero_box _, by simp, by simp⟩
  | cons d l ih =>
    obtain ⟨x, hx, he, ht⟩ := ih
    have eq : hinges (d :: l) p = x p + max (d p) 0 := by
      rw [hinges_cons, PL.add_apply, he, add_comm]
      rfl
    by_cases hd : d p ≤ 0
    · refine ⟨x, box_cons_left hx _, by rw [eq, max_eq_right hd, add_zero], ?_⟩
      rw [List.forall_mem_cons, if_pos hd]
      exact ⟨box_cons_right hx _, fun e h => box_cons_left (ht e h) _⟩
    · refine ⟨x + d, box_cons_right hx _, ?_, ?_⟩
      · rw [Pair.add_apply, eq, max_eq_left (le_of_not_ge hd)]
      · rw [List.forall_mem_cons, if_neg hd, add_neg_cancel_right]
        refine ⟨box_cons_left hx _, fun e h => ?_⟩
        rw [add_right_comm]
        exact box_cons_right (ht e h) _
public def boxed (a : I → Pair) (l : List Pair) : I × box l → Pair :=
  fun ix => a ix.1 + ix.2
lemma Below.boxed {a b : Pair} (h : Below a b) {l : List Pair}
    (hl : ∀ d ∈ l, d.b < 0) (x : box l) : Below (a + x) b := by
  simpa using h.add (box_below hl x.prop)
lemma Regular.boxed {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
    (h : Regular r a A) {l : List Pair} (hl : ∀ d ∈ l, d.b < 0) :
    Regular r (boxed a l) (fun ix => A ix.1) :=
  fun ix y hy => (h ix.1 y hy).boxed hl ix.2
lemma Full.boxed {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
    (h : Full r a A) (l : List Pair) :
    Full r (boxed a l) (fun ix => A ix.1) := by
  intro y
  obtain ⟨i, hi, hi'⟩ := h y
  exact ⟨(i, ⟨0, zero_box l⟩), (add_zero _).trans hi, hi'⟩
namespace Setup
variable [Fintype Y] [Finite I] (S : Setup R K)
  (r : Y → Pair) (a : I → Pair) (A : I → Y → R)
private lemma box_step (l : List Pair) (d : Pair) :
    S.cost r (boxed a (d :: l)) (fun ix => A ix.1) =
      S.cost r (extrude (boxed a l) d)
        (Sum.elim (fun ix => A ix.1) (fun ix => A ix.1)) := by
  apply le_antisymm <;> apply S.cost_mono_reindex
  · rintro ⟨i, x, hx⟩
    have hx' := hx
    rw [box] at hx'
    rcases hx' with hn | ⟨y, hy, rfl⟩
    · exact ⟨.inl (i, ⟨x, hn⟩), rfl, rfl⟩
    · exact ⟨.inr (i, ⟨y, hy⟩), add_assoc _ _ _, rfl⟩
  · rintro (⟨i, x, hx⟩ | ⟨i, x, hx⟩)
    · exact ⟨(i, ⟨_, box_cons_left hx _⟩), rfl, rfl⟩
    · exact ⟨(i, ⟨_, box_cons_right hx _⟩), (add_assoc _ _ _).symm, rfl⟩
lemma cost_boxed (hreg : Regular r a A) (h : Full r a A)
    {l : List Pair} (hl : ∀ d ∈ l, d.b < 0) :
    S.cost r (boxed a l) (fun ix => A ix.1) =
      S.cost r a A + (↑(Fintype.card Y * ∫ p, hinges l p ∂bose S.t) : EReal) := by
  induction l with
  | nil =>
    simp only [hinges_nil, PL.zero_apply, integral_zero, mul_zero, EReal.coe_zero, add_zero]
    apply le_antisymm <;> apply S.cost_mono_reindex
    · rintro ⟨i, x, hx⟩
      obtain rfl : x = 0 := by simpa [box] using hx
      exact ⟨i, (add_zero _).symm, rfl⟩
    · exact fun i => ⟨(i, ⟨0, zero_box _⟩), add_zero _, rfl⟩
  | cons d l ih =>
    rw [List.forall_mem_cons] at hl
    have eq : (fun p => hinges (d :: l) p) = fun p => hinges l p + (d p)⁺ :=
      funext fun p => by rw [hinges_cons, PL.add_apply, add_comm]; rfl
    rw [box_step, cost_extrude _ _ _ _ (hreg.boxed hl.2) (h.boxed l) hl.1,
      ih hl.2, eq, integral_add (integrable_hinges hl.2 S.t) (integrable_pair_bose S.t hl.1),
      mul_add, EReal.coe_add, add_assoc]
end Setup
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.ProofScalar ===
section
noncomputable section
open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose MeasureTheory OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
variable {R K L X Y I J : Type} [CommRing R] [Field K]
open Filter
open scoped Topology
variable [Finite I] [Nonempty I] [Finite J] [Nonempty J]
public def env (a : I → Pair) : PL := finSup (fun i => (a i).pl)
lemma le_env (a : I → Pair) (i : I) : (a i).pl ≤ env a :=
  le_finSup (fun i => (a i).pl) i
lemma env_le {a : I → Pair} {p : Plane} {b : ℝ} (h : ∀ i, a i p ≤ b) :
    env a p ≤ b := by
  rw [env, PL.finSup_apply]
  exact finSup_le h
lemma env_const (c : Pair) : env (fun _ : I => c) = c.pl := by
  simp [env]
lemma env_join (a : I → Pair) (b : J → Pair) :
    env (Sum.elim a b) = env a ⊔ env b := by
  apply le_antisymm
  · refine finSup_le ?_
    rintro (i | j)
    · exact (le_env a i).trans le_sup_left
    · exact (le_env b j).trans le_sup_right
  · refine sup_le (finSup_le ?_) (finSup_le ?_)
    · exact fun i => le_env (Sum.elim a b) (.inl i)
    · exact fun j => le_env (Sum.elim a b) (.inr j)
lemma env_boxed (a : I → Pair) (l : List Pair) :
    env (boxed a l) = env a + hinges l := by
  apply PL.ext; intro p
  rw [PL.add_apply]
  apply le_antisymm
  · refine env_le ?_
    rintro ⟨i, x, hx⟩
    rw [boxed, Pair.add_apply]
    exact add_le_add (le_env a i p) (box_le hx p)
  · obtain ⟨x, hx, he, _⟩ := box_greedy l p
    refine le_sub_iff_add_le.mp (env_le fun i => le_sub_iff_add_le.mpr ?_)
    have h := le_env (boxed a l) (i, ⟨x, hx⟩) p
    simpa only [boxed, Pair.pl_apply, Pair.add_apply, he] using h
public structure TopTap (a : I → Pair) (c : Pair) : Prop where
  mem : ∃ i, a i = c
  below : ∀ i, Below (a i) c
namespace TopTap
variable {a : I → Pair} {c : Pair}
omit [Finite I] [Nonempty I] [Finite J] [Nonempty J] in
lemma join (h : TopTap a c) {b : J → Pair} (hb : ∀ j, Below (b j) c) :
    TopTap (Sum.elim a b) c where
  mem := by
    obtain ⟨i, hi⟩ := h.mem
    exact ⟨.inl i, hi⟩
  below := Sum.rec h.below hb
lemma near (h : TopTap a c) : ∀ᶠ p in 𝓝 0, (env a - c.pl) p = 0 := by
  have hall : ∀ᶠ p in 𝓝 0, ∀ i, (a i).pl p ≤ c.pl p := by
    refine eventually_all.mpr fun i => ?_
    rcases h.below i with e | hlt
    · simp [e]
    · exact (PL.eventually_lt (f := (a i).pl) (g := c.pl)
        (by simpa using hlt)).mono fun _ hp => hp.le
  obtain ⟨i, rfl⟩ := h.mem
  exact hall.mono fun p hp => sub_eq_zero.mpr (le_antisymm (env_le hp) (le_env a i p))
lemma integrable (h : TopTap a c) (t : ℝ) :
    Integrable (fun p => env a p - c p) (bose t) :=
  PL.integrable_bose _ h.near t
end TopTap
namespace Setup
variable (S : Setup R K)
omit [Nonempty I] in
lemma scalar_boxed {a : I → Pair} {c : Pair} (h : TopTap a c)
    {l : List Pair} (hl : ∀ d ∈ l, d.b < 0) :
    S.scalar c (boxed a l) =
      S.scalar c a + (↑(∫ p, hinges l p ∂bose S.t) : EReal) := by
  obtain ⟨i, hi⟩ := h.mem
  have hf : Full (fun _ : Unit => c) a (fun _ _ => (1 : R)) :=
    fun _ => ⟨i, hi, coord_unit.symm⟩
  simpa [scalar] using S.cost_boxed _ _ _ (fun i _ _ => h.below i) hf hl
lemma scalar_mono (c : Pair) {a : I → Pair} {b : J → Pair} (h : env a ≤ env b) :
    S.scalar c a ≤ S.scalar c b := by
  refine S.cost_mono fun i => ?_
  let M := model (fun _ : Unit => c) b (fun _ _ => (1 : R))
  have hm : M.Tapped (Signal.lin (fun _ => 1) Signal.var) (env b) :=
    Tapped.finSup fun j => (model_taps _ _ _ j).tapped
  exact hm.2 _ ((le_env a i).trans h)
lemma scalar_eq {a : I → Pair} {c : Pair} (h : TopTap a c) :
    S.scalar c a = (↑(∫ p, env a p - c p ∂bose S.t) : EReal) := by
  obtain ⟨v, hv⟩ : ∃ v : ℝ, S.scalar c a = v :=
    S.exists_cost fun i _ _ => h.below i
  rw [hv, EReal.coe_eq_coe_iff]
  refine eq_integral_bose S.ht _ h.near v fun l l' hl hl' => ?_
  let b := fun _ : Unit => c
  have hb : TopTap b c := ⟨⟨(), rfl⟩, fun _ => .refl _⟩
  have e₁ : S.scalar c (boxed a l) = (↑(v + ∫ p, hinges l p ∂bose S.t) : EReal) := by
    rw [S.scalar_boxed h hl, hv, EReal.coe_add]
  have e₂ : S.scalar c (boxed b l') = (↑(∫ p, hinges l' p ∂bose S.t) : EReal) := by
    rw [S.scalar_boxed hb hl', S.scalar_base c b (fun _ => rfl), zero_add]
  constructor <;> intro hh
  · rw [← EReal.coe_le_coe_iff, ← e₁, ← e₂]
    apply S.scalar_mono
    rw [env_boxed, env_boxed, env_const]
    rwa [sub_add_eq_add_sub, sub_le_iff_le_add'] at hh
  · rw [← EReal.coe_le_coe_iff, ← e₁, ← e₂]
    apply S.scalar_mono
    rw [env_boxed, env_boxed, env_const]
    rwa [sub_add_eq_add_sub, le_sub_iff_add_le'] at hh
lemma le_add_excess [Finite L] [Finite X]
    (T : Bose R L X) (z : Signal R L X) (w : BoseWeight K L X)
    {a : I → Pair} {c : Pair} (b : J → Pair)
    (h : TopTap a c) (hb : ∀ j, Below (b j) c)
    (ha : ∀ i, T.Taps z (a i)) :
    (T.addTaps b (fun _ => z)).press S.P S.t w ≤ T.press S.P S.t w +
      (↑(∫ p, (env b p - env a p)⁺ ∂bose S.t) : EReal) := by
  have hc : T.Taps z c := by
    obtain ⟨i, rfl⟩ := h.mem
    exact ha i
  have hi := S.scalar_increment c a b T z w hc ha
  rw [S.scalar_eq h, S.scalar_eq (h.join hb)] at hi
  have he : (fun p => (env b p - env a p)⁺) =
      (fun p => (env (Sum.elim a b) p - c p) - (env a p - c p)) := by
    funext p
    rw [env_join, PL.sup_apply, sub_sub_sub_cancel_right, ← max_sub_sub_right,
      sub_self, max_comm]
    rfl
  rw [he, integral_sub ((h.join hb).integrable _) (h.integrable _), EReal.coe_sub,
    ← add_sub_assoc, EReal.le_sub_iff_add_le (by simp) (by simp)]
  exact hi
end Setup
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.ProofInsertion ===
section
section
open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose MeasureTheory
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.Setup
variable {R K L X Y I J D : Type} [CommRing R] [Field K]
  [Fintype Y] [Finite I] [Finite J] [Nonempty J] [Finite D] [Nonempty D]
  (S : Setup R K) {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
  (hreg : Regular r a A) (hf : Full r a A)
  (B : Y → R) {b : J → Pair} (hb : Regular r b (fun _ => B))
  {g : PL} (h0 : env b 0 < g 0)
  {l : List Pair} (hl : ∀ d ∈ l, d.b < 0)
  {v : D → Pair} {c : Pair} (hv : TopTap v c)
  (he : g + hinges l ≤ env v)
  (htap : ∀ i, (model r (boxed a l) (fun ix => A ix.1)).Taps
    (Signal.lin B Signal.var) (v i))
include hreg hf hb h0 hl hv he htap
lemma cost_insertion :
    S.cost r (Sum.elim a b) (Sum.elim A (fun _ => B)) ≤
      S.cost r a A + (↑(∫ p, (env b p - g p)⁺ ∂bose S.t) : EReal) := by
  have hf' : Full r (Sum.elim a b) (Sum.elim A (fun _ => B)) := by
    intro y
    obtain ⟨i, hi, hi'⟩ := hf y
    exact ⟨.inl i, hi, hi'⟩
  rw [← (EReal.addLECancellable_coe
      (Fintype.card Y * ∫ p, hinges l p ∂bose S.t)).add_le_add_iff_right,
    add_right_comm (S.cost r a A),
    ← S.cost_boxed _ _ _ hreg hf hl, ← S.cost_boxed _ _ _ (hreg.join hb) hf' hl]
  have hb' (i) : Below (boxed b l i) c := by
    have h : env (boxed b l) 0 < env v 0 := by
      rw [env_boxed]
      exact (add_lt_add_left h0 (hinges l 0)).trans_le (he 0)
    have hi := (le_env (boxed b l) i 0).trans_lt h
    have hc := hv.near.self_of_nhds
    simp only [PL.sub_apply, Pair.pl_apply, Pair.apply_zero, sub_eq_zero] at hi hc
    exact .inr (hi.trans_eq hc)
  have hs := S.le_add_excess _ _ 1 (boxed b l) hv hb' htap
  rw [model_addTaps _ _ _ _ (fun _ => B)] at hs
  refine le_trans ?_ (hs.trans ?_)
  ·
    apply S.cost_mono_reindex
    rintro ⟨(i | j), x⟩
    · exact ⟨.inl (i, x), rfl, rfl⟩
    · exact ⟨.inr (j, x), rfl, rfl⟩
  ·
    refine add_le_add le_rfl (EReal.coe_le_coe_iff.mpr ?_)
    refine integral_mono_of_nonneg (.of_forall (fun _ => posPart_nonneg _))
      (PL.integrable_excess h0 S.t) (.of_forall fun p => ?_)
    simp only [env_boxed, PL.add_apply]
    refine max_le_max ?_ le_rfl
    exact (sub_le_sub_left (he p) _).trans_eq (add_sub_add_right_eq_sub _ _ _)
lemma insertion [Finite L] [Finite X] (T : Bose R L X)
    (z : Y → Signal R L X) (w : BoseWeight K L X)
    (hr : ∀ y, T.Taps (z y) (r y))
    (ha : ∀ i, T.Taps (Signal.lin (A i) z) (a i)) :
    (T.addTaps b (fun _ => Signal.lin B z)).press S.P S.t w ≤
      T.press S.P S.t w + (↑(∫ p, (env b p - g p)⁺ ∂bose S.t) : EReal) := by
  have hc : AddLECancellable (S.cost r a A) := by
    obtain ⟨_, h⟩ := S.exists_cost hreg
    rw [h]
    exact EReal.addLECancellable_coe _
  rw [← hc.add_le_add_iff_right, add_right_comm (T.press S.P S.t w), add_assoc]
  exact (S.increment r a A b (fun _ => B) T z w hr ha).trans
    (add_le_add_right (S.cost_insertion hreg hf B hb h0 hl hv he htap) _)
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.Setup
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.ProofPath ===
section
open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose MeasureTheory OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
variable {R K L X Y I J : Type} [CommRing R] [Field K]
private lemma differences [Finite Y] (r : Y → Pair) :
    ∃ l : List Pair, (∀ d ∈ l, d.b < 0) ∧
      ∀ y z, (r y).b < (r z).b → r y - r z ∈ l := by
  classical
  let := Fintype.ofFinite Y
  let f (i : Y × Y) := r i.1 - r i.2
  refine ⟨((Finset.univ.image f).filter (·.b < 0)).toList, ?_, ?_⟩
  · simp only [Finset.mem_toList, Finset.mem_filter]
    exact fun _ h => h.2
  · intro y z h
    simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_image, Pair.sub_b]
    exact ⟨⟨(y, z), Finset.mem_univ _, rfl⟩, sub_neg.mpr h⟩
private lemma mem_box {d : Pair} {l : List Pair} (h : d ∈ l) : d ∈ box l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with e | h
    · simpa [e] using box_cons_right (zero_box l) a
    · exact box_cons_left (ih h) _
private lemma below_of_le (r : Y → Pair) (hinj : Function.Injective (fun y => (r y).b))
    {x y} (h : (r x).b ≤ (r y).b) : Below (r x) (r y) :=
  h.eq_or_lt.imp (fun e => congrArg r (hinj e)) id
private lemma common_at (r : Y → Pair) (hinj : Function.Injective (fun y => (r y).b))
    {l : List Pair} (hd : ∀ y z, (r y).b < (r z).b → r y - r z ∈ l)
    {s : Finset Y} (hs : s.Nonempty) (p : Plane) :
    ∃ y ∈ s, ∃ x ∈ box l, x p = hinges l p ∧
      ∀ z ∈ s, r y + x - r z ∈ box l := by
  obtain ⟨y, hy, hmin⟩ := s.exists_min_image (fun y => toLex (r y p, (r y).b)) hs
  obtain ⟨x, hx, he, ht⟩ := box_greedy l p
  refine ⟨y, hy, x, hx, he, fun z hz => ?_⟩
  obtain ⟨hv, htie⟩ := Prod.Lex.toLex_le_toLex'.mp (hmin z hz)
  rw [add_comm, add_sub_assoc]
  rcases lt_trichotomy (r y).b (r z).b with h | h | h
  · have h' := ht _ (hd y z h)
    rw [Pair.sub_apply, if_pos (sub_nonpos.mpr hv)] at h'
    exact h'
  · obtain rfl := hinj h
    simpa
  · have h' := ht _ (hd z y h)
    have hpos : 0 < r z p - r y p :=
      sub_pos.mpr (hv.lt_of_ne (fun e => h.not_ge (htie e)))
    rw [Pair.sub_apply, if_neg hpos.not_ge, neg_sub] at h'
    exact h'
private lemma common_taps [Finite Y] (r : Y → Pair)
    (hinj : Function.Injective (fun y => (r y).b))
    {s : I → Finset Y} {g : PL}
    (hg : ∀ p, ∃ i, ∀ y ∈ s i, g p ≤ r y p)
    (d : I → Y) (hmem : ∀ i, d i ∈ s i)
    (hmin : ∀ i, ∀ y ∈ s i, (r (d i)).b ≤ (r y).b)
    (i₀ : I) (hmax : ∀ i, (r (d i)).b ≤ (r (d i₀)).b) :
    ∃ (l : List Pair) (_ : ∀ a ∈ l, a.b < 0)
      (D : Type) (_ : Finite D) (_ : Nonempty D) (v : D → Pair),
      TopTap v (r (d i₀)) ∧ g + hinges l ≤ env v ∧
      ∀ k, ∃ i, ∀ y ∈ s i, v k - r y ∈ box l := by
  obtain ⟨l, hl, hd⟩ := differences r
  let D := {yx : Y × box l // ∃ i, ∀ y ∈ s i, r yx.1 + yx.2 - r y ∈ box l}
  let v (k : D) := r k.val.1 + k.val.2
  have hv (k) : ∃ i, ∀ y ∈ s i, v k - r y ∈ box l := k.prop
  have hc (y) (hy : y ∈ s i₀) : r (d i₀) + 0 - r y ∈ box l := by
    rw [add_zero]
    rcases below_of_le r hinj (hmin i₀ y hy) with e | h
    · rw [e, sub_self]
      exact zero_box l
    · exact mem_box (hd _ _ h)
  let k₀ : D := ⟨(d i₀, ⟨0, zero_box l⟩), i₀, hc⟩
  have : Nonempty D := ⟨k₀⟩
  refine ⟨l, hl, D, inferInstance, inferInstance, v, ⟨⟨k₀, add_zero _⟩, ?_⟩, ?_, hv⟩
  · intro k
    obtain ⟨i, hi⟩ := hv k
    simpa using (box_below hl (hi _ (hmem i))).add (below_of_le r hinj (hmax i))
  · intro p
    obtain ⟨i, hi⟩ := hg p
    obtain ⟨y, hy, x, hx, he, hall⟩ := common_at r hinj hd ⟨_, hmem i⟩ p
    apply le_trans _ (le_env v ⟨(y, ⟨x, hx⟩), i, hall⟩ p)
    change _ ≤ (r y + x) p
    rw [Pair.add_apply, he]
    exact add_le_add_left (hi y hy) _
private noncomputable def coeff (s : Finset Y) : Y → R := by
  classical
  exact fun y => if y ∈ s then 1 else 0
private lemma coeff_out {s : Finset Y} {y : Y} (hy : y ∉ s) : coeff (R := R) s y = 0 :=
  if_neg hy
section
variable [Fintype Y]
private lemma lin_coeff (s : Finset Y) (x : Y → Signal R L X) :
    Signal.lin (coeff s) x = ∑ y ∈ s, x y := by
  classical
  simp [Signal.lin, coeff, ite_smul]
private lemma lin_sub (A B : Y → R) (x : Y → Signal R L X) :
    Signal.lin (A - B) x = Signal.lin A x - Signal.lin B x := by
  simp [Signal.lin, sub_smul, Finset.sum_sub_distrib]
end
lemma Setup.path_bound [Finite L] [Finite X] [Finite Y] [Finite I] [Finite J] [Nonempty J]
    (S : Setup R K) (T : Bose R L X)
    (w : BoseWeight K L X) (b : J → Pair) {z : Signal R L X} {g : PL}
    (h0 : env b 0 < g 0)
    (x : Y → Signal R L X) (r : Y → Pair)
    (hinj : Function.Injective (fun y => (r y).b))
    (hx : ∀ y, T.Taps (x y) (r y))
    (s : I → Finset Y) (hs : ∀ i, (s i).Nonempty)
    (hz : ∀ i, ∑ y ∈ s i, x y = z)
    (hg : ∀ p, ∃ i, ∀ y ∈ s i, g p ≤ r y p) :
    (T.addTaps b (fun _ => z)).press S.P S.t w ≤ T.press S.P S.t w +
      (↑(∫ p, (env b p - g p)⁺ ∂bose S.t) : EReal) := by
  let := Fintype.ofFinite Y
  obtain ⟨ig, hig⟩ := hg 0
  have : Nonempty I := ⟨ig⟩
  choose d hmem hmin using fun i =>
    (s i).exists_min_image (fun y => (r y).b) (hs i)
  obtain ⟨i₀, hmax⟩ := Finite.exists_max (fun i => (r (d i)).b)
  let B := coeff (R := R) (s i₀)
  let A := Sum.elim coord (fun i => B - coeff (s i))
  let a := Sum.elim r (fun i => r (d i))
  have hf : Full r a A := fun y => ⟨.inl y, rfl, rfl⟩
  have hreg : Regular r a A := by
    rintro (y | i) u hu
    · obtain rfl : u = y := of_not_not fun h => hu (coord_ne h)
      exact .refl _
    · apply below_of_le r hinj
      by_cases h : u ∈ s i
      · exact hmin i u h
      · have hm : u ∈ s i₀ := by
          by_contra hn
          exact hu (show coeff (s i₀) u - coeff (s i) u = (0 : R) by
            rw [coeff_out hn, coeff_out h, sub_zero])
        exact (hmax i).trans (hmin i₀ u hm)
  have hb : Regular r b (fun _ => B) := by
    intro j y hy
    have hm : y ∈ s i₀ := of_not_not fun h => hy (coeff_out h)
    have hj : (b j).b ≤ env b 0 := by simpa using le_env b j 0
    have hc : g 0 ≤ (r (d ig)).b := by simpa using hig _ (hmem ig)
    exact .inr ((hj.trans_lt h0).trans_le ((hc.trans (hmax ig)).trans (hmin i₀ y hm)))
  have hB : Signal.lin B x = z := (lin_coeff _ _).trans (hz _)
  have ha : ∀ j, T.Taps (Signal.lin (A j) x) (a j) := by
    rintro (y | i)
    · simpa [a, A] using hx y
    · simp only [A, Sum.elim_inr, lin_sub, hB, lin_coeff, hz, sub_self]
      exact .zero _
  obtain ⟨l, hl, D, _, _, v, hv, he, hall⟩ :=
    common_taps r hinj hg d hmem hmin i₀ hmax
  rw [← hB]
  refine S.insertion hreg hf B hb h0 hl hv he ?_ T x w hx ha
  let M := model r (boxed a l) (fun ix => A ix.1)
  intro k
  obtain ⟨i, hi⟩ := hall k
  have hp : M.Taps (Signal.lin (coeff (s i)) Signal.var) (v k) := by
    rw [lin_coeff]
    refine Taps.sum fun y hy => ?_
    rw [← lin_coord y Signal.var]
    exact model_taps_of_mem ⟨(.inl y, ⟨_, hi y hy⟩), add_sub_cancel _ _, rfl⟩
  have hr : M.Taps (Signal.lin (B - coeff (s i)) Signal.var) (v k) :=
    model_taps_of_mem ⟨(.inr i, ⟨_, hi _ (hmem i)⟩), add_sub_cancel _ _, rfl⟩
  simpa only [lin_sub, sub_add_cancel, M] using hr.add hp
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.ProofTap ===
section
open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose MeasureTheory Filter
open scoped Topology
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.Setup
variable {R K L X J : Type} [CommRing R] [Field K]
private lemma pool {T : Bose R L X} {z : Signal R L X} {g : PL} (h : T.Read z g) :
    ∃ (Y : Type) (_ : Finite Y) (x : Y → Signal R L X) (r : Y → Pair),
      (∀ y, T.Taps (x y) (r y)) ∧
      ∀ p, ∃ s : Finset Y, s.Nonempty ∧ (∑ y ∈ s, x y) = z ∧ ∀ y ∈ s, g p ≤ r y p := by
  induction h with
  | @tap z a ha =>
    exact ⟨Unit, inferInstance, fun _ => z, fun _ => a, fun _ => ha,
      fun _ => ⟨{()}, Finset.singleton_nonempty _, Finset.sum_singleton _ _, fun _ _ => le_rfl⟩⟩
  | add _ _ ih ih' =>
    obtain ⟨Y, _, x, r, hx, h⟩ := ih
    obtain ⟨Y', _, x', r', hx', h'⟩ := ih'
    refine ⟨Y ⊕ Y', inferInstance, Sum.elim x x', Sum.elim r r', Sum.rec hx hx', fun p => ?_⟩
    obtain ⟨s, ⟨y, hy⟩, hz, hg⟩ := h p
    obtain ⟨s', _, hz', hg'⟩ := h' p
    refine ⟨s.disjSum s', ⟨.inl y, Finset.inl_mem_disjSum.mpr hy⟩,
      by simp [Finset.sum_disjSum, hz, hz'], ?_⟩
    rintro (u | u) hu
    · exact (min_le_left ..).trans (hg u (Finset.inl_mem_disjSum.mp hu))
    · exact (min_le_right ..).trans (hg' u (Finset.inr_mem_disjSum.mp hu))
  | @sup z g g' _ _ ih ih' =>
    obtain ⟨Y, _, x, r, hx, h⟩ := ih
    obtain ⟨Y', _, x', r', hx', h'⟩ := ih'
    refine ⟨Y ⊕ Y', inferInstance, Sum.elim x x', Sum.elim r r', Sum.rec hx hx', fun p => ?_⟩
    rcases le_total (g' p) (g p) with le | le
    · obtain ⟨s, ⟨y, hy⟩, hz, hg⟩ := h p
      refine ⟨s.disjSum ∅, ⟨.inl y, Finset.inl_mem_disjSum.mpr hy⟩, ?_, ?_⟩
      · rw [Finset.sum_disjSum, Finset.sum_empty, add_zero]
        exact hz
      · simpa [Sum.forall, max_eq_left le] using hg
    · obtain ⟨s, ⟨y, hy⟩, hz, hg⟩ := h' p
      refine ⟨Finset.disjSum ∅ s, ⟨.inr y, Finset.inr_mem_disjSum.mpr hy⟩, ?_, ?_⟩
      · rw [Finset.sum_disjSum, Finset.sum_empty, zero_add]
        exact hz
      · simpa [Sum.forall, max_eq_right le] using hg
  | mono _ hle ih =>
    obtain ⟨Y, _, x, r, hx, h⟩ := ih
    refine ⟨Y, inferInstance, x, r, hx, fun p => ?_⟩
    obtain ⟨s, hs, hz, hg⟩ := h p
    exact ⟨s, hs, hz, fun y hy => (hle p).trans (hg y hy)⟩
private lemma tendsto_excess (a : EReal) {f g : PL} (h : f 0 < g 0) (t : ℝ) :
    Tendsto (fun ε => a + (↑(∫ p, (f p - (g p - ε))⁺ ∂bose t) : EReal)) (𝓝[>] (0 : ℝ))
      (𝓝 (a + (↑(∫ p, (f p - g p)⁺ ∂bose t) : EReal))) := by
  obtain ⟨δ, hδ, hd⟩ := exists_between (sub_pos.mpr h)
  have hi (ε : ℝ) (hε : ε ≤ δ) : Integrable (fun p => (f p - (g p - ε))⁺) (bose t) :=
    PL.integrable_excess (f := f) (g := g - PL.const ε)
      (show f 0 < g 0 - ε by linarith) t
  have ht : Tendsto (fun ε => ∫ p, (f p - (g p - ε))⁺ ∂bose t) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p, (f p - g p)⁺ ∂bose t)) := by
    have he0 : Tendsto (fun ε => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have he : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ δ :=
      he0.eventually (ge_mem_nhds hδ)
    refine tendsto_integral_filter_of_dominated_convergence _
      (he.mono fun ε hε => (hi ε hε).aestronglyMeasurable) ?_ (hi δ le_rfl) ?_
    · refine he.mono fun ε hε => .of_forall fun p => ?_
      rw [Real.norm_of_nonneg (posPart_nonneg _)]
      exact max_le_max (sub_le_sub le_rfl (sub_le_sub le_rfl hε)) le_rfl
    · refine .of_forall fun p => ?_
      have hx : Tendsto (fun ε => g p - ε) (𝓝[>] (0 : ℝ)) (𝓝 (g p)) := by
        simpa using (he0.const_sub (g p))
      exact (tendsto_const_nhds.sub hx).max tendsto_const_nhds
  exact (EReal.continuousAt_add (p := (a, (↑(∫ p, (f p - g p)⁺ ∂bose t) : EReal)))
    (by simp) (by simp)).tendsto.comp
    (tendsto_const_nhds.prodMk_nhds (EReal.tendsto_coe.mpr ht))
lemma taps [Finite L] [Finite X] [Finite J] [Nonempty J]
    (S : Setup R K) (T : Bose R L X)
    (w : BoseWeight K L X) (b : J → Pair) {z : Signal R L X} {g : PL}
    (h : T.Read z g) (h0 : env b 0 < g 0) :
    (T.addTaps b (fun _ => z)).press S.P S.t w ≤ T.press S.P S.t w +
      (↑(∫ p, (env b p - g p)⁺ ∂bose S.t) : EReal) := by
  obtain ⟨Y, _, x, r, hx, hg⟩ := pool h
  let I := {s : Finset Y // s.Nonempty ∧ (∑ y ∈ s, x y) = z}
  apply ge_of_tendsto (tendsto_excess _ h0 S.t)
  have hd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < g 0 - env b 0 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr h0))
  filter_upwards [self_mem_nhdsWithin, hd] with ε (hε : 0 < ε) hsmall
  obtain ⟨r', hinj, hr⟩ := Pair.exists_b_injective_approx r hε
  refine S.path_bound T w b (g := g - PL.const ε) (show env b 0 < g 0 - ε by linarith)
    x r' hinj ?_ (fun s : I => s.val) (fun s => s.prop.1) (fun s => s.prop.2) ?_
  · exact fun y => (hx y).tapped.2 _ (fun p => (hr y p).2.le)
  · intro p
    obtain ⟨s, hs, hz, hlo⟩ := hg p
    exact ⟨⟨s, hs, hz⟩, fun y hy => (sub_le_sub (hlo y hy) le_rfl).trans (hr y p).1.le⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.Setup
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Proof ===
section
noncomputable section
open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Bose
namespace BoseInsertion.Setup
variable {R K L X : Type} [CommRing R] [Field K] [Finite L] [Finite X]
  (S : Setup R K) (M : Mask)
public def side (p : Plane) : ℝ :=
  ∑ y, (M.sideProfile y p - M.row y p)
lemma topTap (y : M.Y) : TopTap (M.sideFacet y) (M.row y) :=
  ⟨⟨none, rfl⟩, fun
    | none => .refl _
    | some j => .inr (M.side_lt y j)⟩
lemma integrable_side (t : ℝ) : Integrable (side M) (bose t) :=
  integrable_finsetSum _ (fun y _ => (topTap M y).integrable t)
public def facets (j : Σ y, Option (M.J y)) : Pair :=
  M.sideFacet j.1 j.2
lemma side_formula :
    (model M.row (facets M) (fun j => coord j.1)).press S.P S.t =
      (↑(∫ p, side M p ∂bose S.t) : EReal) := by
  unfold facets
  rw [← cost, S.diagonal]
  simp_rw [S.scalar_eq (topTap M _)]
  unfold side
  rw [integral_finsetSum]
  case hf => exact fun y _ => (topTap M y).integrable S.t
  exact (map_sum (⟨⟨(↑), EReal.coe_zero⟩, EReal.coe_add⟩ : ℝ →+ EReal) _ _).symm
lemma excess (a b : ℝ) : (a - b)⁺ = a - (a ⊓ b) := by
  rw [posPart_def, sub_inf, sub_self, sup_comm]
lemma upper (T : Bose R L X) (w : BoseWeight K L X)
    {z : Signal R L X} {g : PL} (hz : T.Read z g) (h0 : M.profile 0 < g 0) :
    (T.mask M z).press S.P S.t (BoseWeight.rename Sum.inl w) ≤
      T.press S.P S.t w + (M.dummy S.t : EReal) +
      (↑(∫ p, (M.profile p - g p)⁺ ∂bose S.t) : EReal) := by
  let c (i : Option M.Y) := i.elim g M.sideProfile
  let r := finInf c
  have rh : M.headProfile 0 < r 0 := by
    rw [PL.finInf_apply, lt_finInf_iff]
    rintro (_ | y)
    · rw [← M.profile_zero]; exact h0
    · exact (M.headProfile_lt y).trans_eq (M.sideProfile_zero y).symm
  have hcharge :
      (∫ p, side M p ∂bose S.t) + (∫ p, (M.headProfile p - r p)⁺ ∂bose S.t) =
        M.dummy S.t + (∫ p, (M.profile p - g p)⁺ ∂bose S.t) := by
    have e : M.headProfile ⊓ r = M.profile ⊓ g := by
      apply eq_of_forall_le_iff
      intro f
      simp only [r, Mask.profile, le_inf_iff, le_finInf_iff, Option.forall]
      rw [and_assoc, and_comm (b := f ≤ g)]
      rfl
    rw [← integral_add (integrable_side M _) (PL.integrable_excess rh _), Mask.dummy,
      ← integral_add (M.integrable_dummyProfile _) (PL.integrable_excess h0 _)]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun p => ?_
    dsimp only
    rw [M.dummyProfile_apply, excess, ← PL.inf_apply, e, PL.inf_apply, excess, side]
    abel
  let W := BoseWeight.rename (Sum.inl (β := M.Y)) w
  let U := (T.addRows M.row).addTaps (facets M) (fun j => Signal.var (.inr j.1))
  let x := M.share Sum.inr (Signal.rename Sum.inl z) none
  let V := U.addTaps M.head (fun _ => x)
  have hU : U.press S.P S.t W =
      T.press S.P S.t w + (↑(∫ p, side M p ∂bose S.t) : EReal) := by
    simpa only [S.side_formula, lin_coord] using
      S.law.press_addModel T M.row (facets M) (fun j => coord j.1) w
  have e : T.Embeds U Sum.inl := (T.embeds_addRows M.row).trans (embeds_addTaps ..)
  have e' : U.Embeds V id := embeds_addTaps ..
  have hs (y : M.Y) (i : Option (M.J y)) :
      U.Taps (Signal.var (.inr y)) (M.sideFacet y i) :=
    taps_addTaps (T.addRows M.row) (facets M) (fun j => Signal.var (.inr j.1)) ⟨y, i⟩
  have hr : U.Read x r := by
    have h : U.Read (∑ y : M.Y, Signal.var (.inr y)) r :=
      .sum fun y _ => .mono (.finSup fun i => .tap (hs y i)) (finInf_le c (.some y))
    exact ((e.read hz).sub h).mono (le_inf (finInf_le c none) le_rfl)
  have hv : (T.mask M z).Embeds V id := by
    rw [mask_embeds_iff Function.injective_id]
    refine ⟨e.trans e', ⟨fun _ => rfl, ?_⟩⟩
    rintro (i | ⟨y, i⟩)
    · exact taps_addTaps U M.head (fun _ => x) i
    · have h := e'.taps (hs y (.some i))
      rw [Signal.rename_id] at h
      exact h
  rw [add_assoc, ← EReal.coe_add, ← hcharge, EReal.coe_add, ← add_assoc, ← hU]
  exact (S.law.press_mono_id hv W).trans (S.taps U W M.head hr rh)
section Complete
variable (y : M.Y)
public abbrev complete : Mask :=
  { M with
    J x := M.J x ⊕ { _i : M.I // x = y }
    finiteJ _ := inferInstance
    side x := Sum.elim (M.side x) (fun j => M.head j)
    side_lt x := Sum.rec (M.side_lt x) (fun j => M.head_lt j x) }
lemma le_complete (x : M.Y) :
    M.sideProfile x ≤ (complete M y).sideProfile x := by
  refine finSup_le ?_
  rintro (_ | j)
  · exact (complete M y).row_le x
  · exact (complete M y).side_le x (.inl j)
lemma complete_ne {x : M.Y} (h : x ≠ y) :
    (complete M y).sideProfile x = M.sideProfile x := by
  refine le_antisymm (finSup_le ?_) (le_complete M y x)
  rintro (_ | j | j)
  · exact M.row_le x
  · exact M.side_le x j
  · exact (h j.prop).elim
lemma complete_y :
    (complete M y).sideProfile y = M.sideProfile y ⊔ M.headProfile := by
  apply le_antisymm
  · refine finSup_le ?_
    rintro (_ | j | j)
    · exact le_sup_of_le_left (M.row_le y)
    · exact le_sup_of_le_left (M.side_le y j)
    · exact le_sup_of_le_right (M.head_le j)
  · exact sup_le (le_complete M y y) (finSup_le fun i =>
      (complete M y).side_le y (.inr ⟨i, rfl⟩))
lemma profile_eq :
    M.profile = M.sideProfile y ⊓ (complete M y).profile := by
  apply le_antisymm
  · refine le_inf (M.profile_le_side y) (le_finInf ?_)
    rintro (_ | x)
    · exact M.profile_le_head
    · exact (M.profile_le_side x).trans (le_complete M y x)
  · refine le_finInf ?_
    rintro (_ | x)
    · exact inf_le_of_right_le (complete M y).profile_le_head
    · rw [M.clause_some]
      by_cases h : x = y
      · subst x; exact inf_le_left
      rw [← complete_ne M y h]
      exact inf_le_of_right_le ((complete M y).profile_le_side x)
public def reach : PL := M.sideProfile y ⊔ (complete M y).profile
lemma reach_zero : M.headProfile 0 < reach M y 0 :=
  ((M.headProfile_lt y).trans_eq (M.sideProfile_zero y).symm).trans_le le_sup_left
lemma charge (s H f : ℝ) (h : f ≤ H) :
    max s H - s - (f - min s f) = (H - max s f)⁺ := by
  rw [posPart_def]
  rw [show (0 : ℝ) = max s f - max s f by simp, max_sub_sub_right,
    max_left_comm, max_eq_left h]
  linear_combination max_add_min s f
lemma complete_side (p : Plane) :
    side (complete M y) p - side M p =
      max (M.sideProfile y p) (M.headProfile p) - M.sideProfile y p := by
  classical
  unfold side
  rw [← Finset.sum_sub_distrib, Fintype.sum_eq_single y]
  · rw [complete_y, PL.sup_apply]
    exact sub_sub_sub_cancel_right ..
  · intro x hx
    rw [complete_ne M y hx]
    exact sub_self _
lemma complete_dummy (t : ℝ) :
    (complete M y).dummy t =
      M.dummy t + ∫ p, (M.headProfile p - reach M y p)⁺ ∂bose t := by
  unfold Mask.dummy
  rw [← integral_add (M.integrable_dummyProfile _) (PL.integrable_excess (reach_zero M y) _)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun p => ?_
  dsimp only
  rw [Mask.dummyProfile_apply, Mask.dummyProfile_apply, profile_eq M y, PL.inf_apply,
    reach, PL.sup_apply, ← charge _ (M.headProfile p) _ ((complete M y).profile_le_head p),
    ← complete_side]
  unfold side
  rw [show (complete M y).headProfile = M.headProfile from rfl]
  abel
variable {T : Bose R Unit M.Y}
lemma read_reach (h : M.Applied T id 0) :
    T.Read (Signal.var y) (reach M y) := by
  classical
  refine .sup (h.tappedShare (some y)).read ?_
  have e := M.sum_share (L := Unit) (R := R) id 0
  rw [Fintype.sum_eq_add_sum_subtype_ne _ (some y), M.share_some, id_eq,
    add_eq_zero_iff_eq_neg] at e
  rw [e]
  refine Read.neg (.sum fun c _ => (h.tappedShare c).read.mono ?_)
  rcases c with ⟨_ | x, hx⟩
  · exact (complete M y).profile_le_head
  · exact ((complete M y).profile_le_side x).trans
      (complete_ne M y (fun he => hx (congrArg some he))).le
lemma applied_complete (h : M.Applied T id 0) :
    (complete M y).Applied (T.addTaps M.head fun _ => Signal.var y) id 0 := by
  have h' := h.rename (T.embeds_addTaps M.head fun _ => Signal.var y)
  rw [Function.id_comp, Signal.rename_id] at h'
  refine ⟨h.row, ?_⟩
  rintro (i | ⟨x, j | ⟨i, hx⟩⟩)
  · exact h'.head i
  · exact h'.side x j
  · change (T.addTaps M.head fun _ => Signal.var y).Taps (Signal.var x) (M.head i)
    rw [hx]
    exact taps_addTaps T M.head (fun _ => Signal.var y) i
end Complete
lemma dummy_le {T : Bose R Unit M.Y} (h : M.Applied T id 0) (l : List M.Y)
    (hl : ∀ y ∉ l, M.headProfile ≤ M.sideProfile y) :
    (M.dummy S.t : EReal) ≤ T.press S.P S.t := by
  induction he : l.length generalizing M with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp he
    have ep : M.profile = M.headProfile := by
      refine le_antisymm M.profile_le_head (le_finInf ?_)
      rintro (_ | y)
      · exact le_rfl
      · exact hl y (by simp)
    have ed : (fun p => M.dummyProfile p) = side M := by
      funext p
      simp [M.dummyProfile_apply, ep, side]
    rw [Mask.dummy, ed, ← S.side_formula]
    apply S.law.press_mono_one (f := id)
    rw [model_embeds_iff _ _ _ Function.injective_id]
    simp only [lin_coord]
    exact ⟨h.row, fun j => h.sideFacet j.1 j.2⟩
  | succ n ih =>
    obtain _ | ⟨y, l⟩ := l
    · simp at he
    have hl' : ∀ x ∉ l, M.headProfile ≤ (complete M y).sideProfile x := by
      intro x hx
      by_cases e : x = y
      · rw [e, complete_y]; exact le_sup_right
      exact (hl x (by simpa [e] using hx)).trans (le_complete M y x)
    have h₁ := ih (complete M y) (applied_complete M y h) l hl' (by simpa using he)
    rw [complete_dummy, EReal.coe_add] at h₁
    have h₂ := S.taps T 1 M.head (read_reach M y h) (reach_zero M y)
    exact (EReal.addLECancellable_coe _).add_le_add_iff_right.mp (h₁.trans h₂)
public def coeff : M.Tap → M.Y → R :=
  Sum.elim (fun _ _ => -1) (fun p => coord p.1)
omit [Finite L] [Finite X] in
lemma mask_tapSig (j : M.Y → X) (z : Signal R L X) (i : M.Tap) :
    M.tapSig j z i =
      Signal.lin (coeff M i) (fun y => Signal.var (j y)) +
        Sum.elim (fun _ => z) (fun _ => 0) i := by
  cases i
  · simp [Mask.tapSig, coeff, Signal.lin, sub_eq_neg_add]
  · simp [Mask.tapSig, coeff]
lemma lower (T : Bose R L X) (w : BoseWeight K L X) (z : Signal R L X) :
    T.press S.P S.t w + (M.dummy S.t : EReal) ≤
      (T.mask M z).press S.P S.t (BoseWeight.rename Sum.inl w) := by
  let offset : M.Tap → Signal R L X := Sum.elim (fun _ => z) (fun _ => 0)
  have e : M.tapSig Sum.inr (Signal.rename Sum.inl z) =
      fun i => Signal.lin (coeff M i) (fun y => Signal.var (.inr y)) +
        Signal.rename Sum.inl (offset i) := by
    funext i
    rw [mask_tapSig]
    cases i <;> simp [offset]
  rw [mask, e]
  refine le_trans (add_le_add le_rfl ?_)
    (S.law.affine_lower T M.row M.tapLoc (coeff M) offset w)
  refine S.dummy_le M ⟨fun _ => rfl, fun i => ?_⟩ Finset.univ.toList (by simp)
  rw [mask_tapSig, show Sum.elim (fun _ => 0) (fun _ => 0) i =
    (0 : Signal R Unit M.Y) by cases i <;> rfl, add_zero]
  exact model_taps _ _ _ i
end BoseInsertion.Setup
open BoseInsertion
public def maskSetup [Bose.Law] {R K : Type} [CommRing R] [Field K] (P : Pricing R K)
    {t : ℝ} (ht : 0 < t) : Setup R K :=
  ⟨P, t, ht, Bose.Law.at_scale P ht⟩
theorem Mask.law_of_bose [Bose.Law] : Mask.Law where
  lower T P _ ht w M z := (maskSetup P ht).lower M T w z
  upper T P _ ht w M _ _ hz hg := (maskSetup P ht).upper M T w hz hg
  tap T P _ ht w a _ _ hz ha := by
    have h := (maskSetup P ht).taps T w (fun _ : Unit => a) hz (by simpa [env_const] using ha)
    rw [env_const] at h
    exact h
end OAI.NumberTheory.ExtendedRiemannHypothesis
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
public def swapRight (X Y Z : Type) : (X ⊕ Y) ⊕ Z ≃ (X ⊕ Z) ⊕ Y :=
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

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.PathPressure ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Path
private def Gap (d ε : ℝ) (a b : EReal) : Prop :=
  a + ↑d ≤ b ∧ b ≤ a + ↑d + ↑ε
private lemma Gap.refl {ε : ℝ} (h : 0 ≤ ε) (a : EReal) : Gap 0 ε a a := by
  rw [Gap, EReal.coe_zero, add_zero]
  exact ⟨le_rfl, le_add_of_nonneg_right (by exact_mod_cast h)⟩
private lemma Gap.trans {d ε d' ε' : ℝ} {a b c : EReal}
    (h : Gap d ε a b) (h' : Gap d' ε' b c) :
    Gap (d + d') (ε + ε') a c := by
  rw [Gap, EReal.coe_add, EReal.coe_add, ← add_assoc]
  refine ⟨(add_le_add_left h.1 _).trans h'.1, h'.2.trans ?_⟩
  exact (add_le_add_left (add_le_add_left h.2 _) _).trans_eq (by ac_rfl)
private lemma Gap.sub {d ε : ℝ} {a b : EReal}
    (h : Gap d ε a b) (c : EReal) :
    Gap d ε (a - c) (b - c) := by
  rw [Gap, sub_eq_add_neg, sub_eq_add_neg, add_right_comm a, add_right_comm (a + _)]
  exact ⟨add_le_add_left h.1 _, add_le_add_left h.2 _⟩
private lemma Gap.compare {d ε : ℝ} {a b a' b' C : EReal}
    (h : Gap d ε a b) (h' : Gap d ε a' b') (hb : b ≤ b' + C) :
    a ≤ a' + (↑ε + C) := by
  have : a + (d : EReal) ≤ a' + (↑ε + C) + (d : EReal) :=
    h.1.trans (hb.trans ((add_le_add_left h'.2 _).trans_eq (by ac_rfl)))
  simpa only [EReal.add_sub_cancel_right] using EReal.sub_le_of_le_add this
variable {R L X Y : Type} [CommRing R] [Finite L]
variable {K : Type} [Field K]
private lemma mask_bound [Mask.Law] [Finite X] (T : Bose R L X) (P : Pricing R K)
    {t : ℝ} (ht : 0 < t) (M : Mask) {z : Signal R L X} {g : PL} {ε : ℝ}
    (hr : T.Read z g) (h : M.profile 0 < g 0)
    (bound : ∫ x, (M.profile x - g x)⁺ ∂bose t ≤ ε) :
    Gap (M.dummy t) ε (T.press P t) ((T.mask M z).press P t) := by
  have lo := Mask.Law.lower T P ht 1 M z
  have hi := Mask.Law.upper T P ht 1 M hr h
  rw [map_one] at lo hi
  exact ⟨lo, hi.trans (add_le_add_right (EReal.coe_le_coe_iff.mpr bound) _)⟩
private lemma uniform [Mask.Law] [hx : Finite X] [hy : Finite Y]
    {t : ℝ} (ht : 0 < t) {T : Bose R L X} {U : Bose R L Y}
    {e : X → Y} {ε : ℝ} (path : T.Path U e ε) :
    ∃ d, ∀ {K : Type} [Field K] (P : Pricing R K),
      Gap d ε (T.press P t) (U.press P t) ∧
      ∀ {α : Type} [Finite α] (M : α → Mask) (x : α → Signal R L X),
        Gap d ε (T.normPress P t M x)
          (U.normPress P t M (fun i => Signal.rename e (x i))) := by
  revert hx hy
  induction path with
  | refl _ h =>
    intro _ _
    refine ⟨0, fun P => ⟨.refl h _, fun M x => ?_⟩⟩
    simp only [Signal.rename_id]
    exact .refl h _
  | @mask X T M z g ε hr h hb =>
    intro _ _
    refine ⟨M.dummy t, fun P => ⟨mask_bound T P ht M hr h (hb t ht), fun N x => ?_⟩⟩
    have hc := T.press_masks_mask_comm P ht 1 N x M z
    simp only [map_one] at hc
    simp only [normPress, map_one, ← hc]
    exact (mask_bound _ P ht M ((T.embeds_masks N x).read hr) h (hb t ht)).sub _
  | trans path _ ih ih' =>
    intro _ _
    have := path.finite
    obtain ⟨d, hd⟩ := ih
    obtain ⟨d', hd'⟩ := ih'
    refine ⟨d + d', fun P => ⟨(hd P).1.trans (hd' P).1, fun M x => ?_⟩⟩
    simp_rw [← Signal.rename_rename]
    exact ((hd P).2 M x).trans ((hd' P).2 M _)
variable [Mask.Law] [Finite X] [Finite Y] {α : Type} [Finite α]
  {T : Bose R L X} {U : Bose R L Y} {e : X → Y} {ε t : ℝ}
lemma normPress_le (path : T.Path U e ε) (ht : 0 < t)
    {P : Pricing R K} {M : α → Mask} {x : α → Signal R L X} {C : EReal}
    (h : U.normPress P t M (fun i => Signal.rename e (x i)) ≤ U.press P t + C) :
    T.normPress P t M x ≤ T.press P t + (↑ε + C) := by
  obtain ⟨d, hd⟩ := uniform ht path
  exact ((hd P).2 M x).compare (hd P).1 h
lemma compare (path : T.Path U e ε) (ht : 0 < t)
    {P Q : Pricing R K} {M N : α → Mask} {x : α → Signal R L X} {C : EReal}
    (h : U.normPress P t M (fun i => Signal.rename e (x i)) ≤
      U.normPress Q t N (fun i => Signal.rename e (x i)) + C) :
    T.normPress P t M x ≤ T.normPress Q t N x + (↑ε + C) := by
  obtain ⟨d, hd⟩ := uniform ht path
  exact ((hd P).2 M x).compare ((hd Q).2 N x) h
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Path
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

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Final ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
open NumberField OAI.NumberTheory.Transcendence Tensor Arith Primes Filter
private lemma balance [Mask.Law]
    {R R' A L : Type} [CommRing R] [CommRing R'] [Field A] [Finite L] [Nonempty L]
    (S T : Sensors R L) (V : View Plane L) (φ : R →+* R') (P : Pricing R' A)
    {t : ℝ} (ht : 0 < t) :
    ((S.map φ).bose V).normPress P t T.masks (fun j => Signal.C (φ ∘ T.z j)) =
      (↑((S ++ T).price V (P.comp φ) t + S.dummy t) : EReal) := by
  let x : S.I → Signal R' L Empty := fun i => Signal.C (φ ∘ S.z i)
  let y : T.I → Signal R' L Empty := fun i => Signal.C (φ ∘ T.z i)
  have hm : (S ++ T).masks = Sum.elim S.masks T.masks := by
    funext i
    cases i <;> rfl
  have hsig : (fun i => Signal.C (φ ∘ (S ++ T).z i)) = Sum.elim x y := by
    funext i
    cases i <;> rfl
  rw [Sensors.price, ← P.maskPrice_map, EReal.coe_add,
    P.coe_maskPrice ht V (S ++ T).neg, hm, hsig]
  change _ = (Bose.empty R' V).normPress P t (Sum.elim S.masks T.masks) (Sum.elim x y) + _
  rw [Bose.normPress_sum _ _ ht, map_one, finsum_eq_sum_of_fintype]
  simp only [y, Signal.rename_C, Sensors.dummy, EReal.sub_add_cancel]
  rfl
variable {K A : Type} [Field K] [NumberField K] [Field A]
private lemma datum [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A)
    (v : FinPlace K) {c : ℝ} (hc : 0 < c) :
    ∃ D : LocalData v.whole A v.resPrime.val,
      D.beta = c * dLog v.resPrime ∧
      ∀ t > 0, ∀ (p : H.Sample i (c / t) v) (ht : 0 ≤ c / t),
        D.Admissible t (p.atWhole ht) (H.pricing.comp (i.comp v.whole.subtype)) := by
  have hp := v.resPrime.property
  obtain ⟨π, hπ⟩ := IsAlgClosed.exists_pow_nat_eq
    (-(v.resPrime.val : A)) (Nat.sub_pos_of_lt hp.one_lt)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq
    ((v.resPrime.val : A)⁻¹ ^ (v.resPrime.val - 1)) (sq_pos_of_pos hp.pos)
  let D : LocalData v.whole A v.resPrime.val :=
    ⟨c, hc, i.comp v.whole.subtype, π, hπ, s, hs⟩
  refine ⟨D, mul_assoc .., fun t ht p ht' => ?_⟩
  refine ⟨ht, rfl, rfl, rfl, ?_, fun l _ h => p.upper l h⟩
  change Real.log (p.av _) = -(c * _) / _
  have h := p.av_map v.resPrime.val
  rw [map_natCast, FinPlace.abv_resPrime] at h
  rw [h, Real.log_rpow (inv_pos.mpr (by exact_mod_cast hp.pos)), Real.log_inv]
  ring
private lemma comparison [Mask.Law] [LocalData.EnvelopeLaw]
    [CharZero A] {L : Type} [Finite L]
    (V : View Plane L) (S T : Sensors (𝓞 K) L)
    (minus : T.I → Tent) (v : FinPlace K) (c : ℝ)
    (D : LocalData v.whole A v.resPrime.val) (hβ : D.beta = c * dLog v.resPrime)
    (cov : ∀ j, Covered S V v c (T.z j) (T.tent j) (minus j)) :
    D.Rel
      (fun P t => ((S.map v.toWhole).bose V).normPress P t T.masks
        (fun j => Signal.C (v.toWhole ∘ T.z j)))
      (fun P t => ((S.map v.toWhole).bose V).normPress P t (fun j => (minus j).mask)
        (fun j => Signal.C (v.toWhole ∘ T.z j))) := by
  intro ε hε
  choose α fin hs using cov
  choose n req δ pos cert geom using hs
  obtain ⟨Y, U, e, path, tags⟩ := Bose.VTag.realize
    (fun i : Σ j, α j => (cert i.1 i.2).2) (half_pos hε)
  have := path.finite
  have cover (j : T.I) :
      D.TagCover U (Signal.C (v.toWhole ∘ T.z j))
        (T.masks j).profile (minus j).mask.profile := by
    choose g htag hr using fun a => tags ⟨j, a⟩
    refine ⟨α j, fin j, n j, g, fun _ => δ j,
      fun a => ⟨(cert j a).1, htag a, pos j⟩, fun P => ?_⟩
    simp only [Sensors.masks, Tent.mask_profile]
    intro hp
    obtain ⟨a, hloss, hgt⟩ := geom j P hp
    refine ⟨a, ?_, hgt _ (hr a)⟩
    rw [hβ, mul_left_comm]
    exact hloss
  have : Fact v.resPrime.val.Prime := ⟨v.resPrime.property⟩
  have rel := LocalData.EnvelopeLaw.compare D U T.masks (fun j => (minus j).mask)
    (fun j => Signal.C (v.toWhole ∘ T.z j)) (fun _ => .center _) T.neg cover
  filter_upwards [rel (ε / 2) (half_pos hε)] with t h P Q hadm
  rw [← add_halves ε, EReal.coe_add]
  apply Bose.Path.compare path hadm.pos
  simpa using h P Q hadm
theorem thermal [Sensors.Law] [Mask.Law] [LocalData.EnvelopeLaw] : Thermal := by
  intro K A L _ _ _ _ _ _ H i V S T minus v c hpos cover ε hε
  let T' := { T with tent := minus }
  let Q := H.pricing.comp (i.comp v.whole.subtype)
  obtain ⟨D, hβ, adm⟩ := datum H i v hpos
  have : CharZero A := charZero_of_injective_ringHom i.injective
  have rel := comparison V S T minus v c D hβ cover
  have lim := Sensors.Law.tendsto (S ++ T') V (H.global i)
  filter_upwards [barFilter_pos, (rel (ε / 2) (half_pos hε)).filter_mono barFilter_le,
    lim.eventually (ge_mem_nhds (lt_add_of_pos_right _ (half_pos hε)))] with t ht cmp hlim p ht'
  have h := cmp (p.atWhole ht') Q (adm t ht p ht')
  rw [balance S T V v.toWhole _ ht] at h
  erw [balance S T' V v.toWhole Q ht] at h
  rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h
  change (S ++ T).price V (p.pricing ht') t + S.dummy t ≤
    (S ++ T').price V (H.global i) t + S.dummy t + ε / 2 at h
  change (S ++ T').price V (H.global i) t ≤ _ + _ at hlim
  change _ ≤ (S ++ T').bar V (H.global i) + ε
  linarith only [h, hlim]
theorem law [Sensors.Law] [Mask.Law] [LocalData.EnvelopeLaw] : Law :=
  law_of_thermal thermal
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Convex ===
section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {R K L α : Type} [CommRing R] [Field K] [Finite L]
variable [Mask.Law]
private theorem place_le [Fintype α] {X : Type} [Finite X]
    (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1)
    (W : Bose R L X)
    (r₁ r₂ : X → Pair) (a₁ a₂ : W.I → Pair)
    {p p₁ p₂ : ℝ} {d d₁ d₂ : α → ℝ}
    (h : W.press P t = ↑(p + ∑ i, d i))
    (h₁ : (W.place r₁ a₁).press P t = ↑(p₁ + ∑ i, d₁ i))
    (h₂ : (W.place r₂ a₂).press P t = ↑(p₂ + ∑ i, d₂ i))
    (hr : ∀ i, u • r₁ i + v • r₂ i = W.row i)
    (ha : ∀ i, u • a₁ i + v • a₂ i = W.loc i)
    (hd : ∀ i, d i = u * d₁ i + v * d₂ i) :
    p ≤ u * p₁ + v * p₂ := by
  have b := (Bose.Law.at_scale P ht).press_convex W r₁ r₂ a₁ a₂ hu hv hs 1
  rw [show u • r₁ + v • r₂ = W.row from funext hr,
      show u • a₁ + v • a₂ = W.loc from funext ha,
      show W.place W.row W.loc = W from rfl, h, h₁, h₂,
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at b
  simp_rw [hd] at b
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at b
  linarith
variable [Nonempty L] [Finite α]
theorem Pricing.maskPrice_le_scale
    (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    (V : View Plane L) {m : α → Mask} (hm : ∀ i, (m i).profile 0 < 0)
    (x : α → L → R)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1)
    {b c : α → ℝ} (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i)
    (h : ∀ i, u * b i + v * c i = 1) :
    P.maskPrice t V m x ≤
      u * P.maskPrice t V (fun i ↦ (m i).scale (b i) (hb i)) x +
      v * P.maskPrice t V (fun i ↦ (m i).scale (c i) (hc i)) x := by
  cases nonempty_fintype α
  let m₁ i := (m i).scale (b i) (hb i)
  let m₂ i := (m i).scale (c i) (hc i)
  have h₁ (i) : (m₁ i).profile 0 < 0 := by
    rw [Mask.scale_profile_apply]; exact mul_neg_of_pos_of_neg (hb i) (hm i)
  have h₂ (i) : (m₂ i).profile 0 < 0 := by
    rw [Mask.scale_profile_apply]; exact mul_neg_of_pos_of_neg (hc i) (hm i)
  let W₁ := V.maskBose m₁ x
  let W₂ := V.maskBose m₂ x
  refine place_le P ht hu hv hs (V.maskBose m x) W₁.row W₂.row W₁.loc W₂.loc
    (P.press_maskBose ht V hm x)
    (P.press_maskBose ht V h₁ x)
    (P.press_maskBose ht V h₂ x) ?_ ?_ ?_
  · rintro (_ | ⟨i, y⟩)
    · contradiction
    change u • (m₁ i).row y + v • (m₂ i).row y = (m i).row y
    rw [Mask.scale_row, Mask.scale_row, smul_smul, smul_smul, ← add_smul, h, one_smul]
  · rintro (_ | ⟨i, a⟩)
    · contradiction
    change u • (m₁ i).tapLoc a + v • (m₂ i).tapLoc a = (m i).tapLoc a
    rw [Mask.scale_tapLoc, Mask.scale_tapLoc, smul_smul, smul_smul, ← add_smul, h, one_smul]
  · intro i
    simp only [m₁, m₂, Mask.dummy, Mask.scale_dummyProfile, PL.smul_apply,
      MeasureTheory.integral_const_mul]
    rw [← mul_assoc, ← mul_assoc v, ← add_mul, h, one_mul]
theorem Pricing.maskPrice_shift
    (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    (V : View Plane L) (m : α → Mask) (x : α → L → R) :
    ConvexOn ℝ {c : α → ℝ | ∀ i, (m i).profile 0 + c i < 0}
      (fun c ↦ P.maskPrice t V (fun i ↦ (m i).shift (c i)) x) := by
  cases nonempty_fintype α
  let ms (c : α → ℝ) i := (m i).shift (c i)
  let S := {c : α → ℝ | ∀ i, (m i).profile 0 + c i < 0}
  have hneg {c} (hc : c ∈ S) (i) : (ms c i).profile 0 < 0 := by
    rw [Mask.shift_profile_apply]
    exact hc i
  have hS : Convex ℝ S := by
    intro b hb c hc u v hu hv hs i
    exact lt_sub_iff_add_lt'.mp <| (convex_Iio _)
      (lt_sub_iff_add_lt'.mpr (hb i)) (lt_sub_iff_add_lt'.mpr (hc i)) hu hv hs
  refine ⟨hS, ?_⟩
  intro b hb c hc u v hu hv hs
  let d := u • b + v • c
  let W₁ := V.maskBose (ms b) x
  let W₂ := V.maskBose (ms c) x
  have eqn (i : α) (a : Pair) :
      u • (a + ⟨0, b i⟩) + v • (a + ⟨0, c i⟩) = a + ⟨0, d i⟩ := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hs, one_smul]
    refine congrArg (a + ·) ?_
    apply Pair.ext <;> simp [d]
  refine place_le P ht hu hv hs (V.maskBose (ms d) x) W₁.row W₂.row W₁.loc W₂.loc
    (P.press_maskBose ht V (hneg (hS hb hc hu hv hs)) x)
    (P.press_maskBose ht V (hneg hb) x)
    (P.press_maskBose ht V (hneg hc) x) ?_ ?_ ?_
  · rintro (_ | ⟨i, y⟩)
    · contradiction
    exact eqn i ((m i).row y)
  · rintro (_ | ⟨i, a⟩)
    · contradiction
    change u • (ms b i).tapLoc a + v • (ms c i).tapLoc a = (ms d i).tapLoc a
    rw [Mask.shift_tapLoc, Mask.shift_tapLoc, Mask.shift_tapLoc]
    exact eqn ..
  · intro i
    simp only [ms, Mask.dummy, Mask.shift_dummyProfile]
    rw [← add_mul, hs, one_mul]
end OAI.NumberTheory.ExtendedRiemannHypothesis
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

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.ProductFormula ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open OAI.NumberTheory.Transcendence.Tensor MeasureTheory Filter
open scoped Topology RealInnerProductSpace
namespace Tent
public def fee (p d x : ℝ) : ℝ := if d < x then p else 0
lemma fee_nonneg {p : ℝ} (hp : 0 ≤ p) (d x : ℝ) : 0 ≤ fee p d x :=
  ite_nonneg hp le_rfl
@[simp] lemma fee_zero (d x : ℝ) : fee 0 d x = 0 := by simp [fee]
variable {p q d t : ℝ}
private lemma budget_aux {u : Plane} (ht : 0 < t) (hu : ‖u‖ = 1) (hp : 0 ≤ p) (hd : 0 < d) :
    Integrable (fun P => fee p d ⟪u, P⟫) (bose t) ∧
    (∫ P, fee p d ⟪u, P⟫ ∂(bose t)) ≤ p / d := by
  let s := {P | d < ⟪u, P⟫}
  have hs : MeasurableSet s := measurableSet_lt measurable_const (by fun_prop)
  have h : bose t s = _ := BoseMeasure.mass ht hu hd
  have he : (fun P => fee p d ⟪u, P⟫) = s.indicator (fun _ => p) := by
    ext P; simp [fee, s, Set.indicator]
  rw [he]
  refine ⟨(integrable_indicator_iff hs).mpr
    (integrableOn_const (by rw [h]; exact ENNReal.ofReal_lt_top.ne)), ?_⟩
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul, measureReal_def,
    h, ENNReal.toReal_ofReal (BoseMeasure.tail_nonneg ht hd), mul_comm _ p, div_eq_mul_inv p]
  apply mul_le_mul_of_nonneg_left _ hp
  rw [BoseMeasure.tail, div_div, ← one_div]
  apply one_div_le_one_div_of_le hd
  exact (div_le_iff₀ ht).mp (by linarith only [Real.add_one_le_exp (d / t)])
lemma budget (ht : 0 < t) (hp : 0 ≤ p) (hd : 0 < d) :
    Integrable (fun P : Plane => fee p d (P 0)) (bose t) ∧
    (∫ P, fee p d (P 0) ∂(bose t)) ≤ p / d := by
  simpa using budget_aux ht norm_axis hp hd
variable {s : Tent} (r : ℝ) {x : ℝ}
private lemma row_damp : (s.damp r p q).row x = s.row x - max r 0 :=
  Line.lower_apply ..
private lemma f_damp (hp : 0 ≤ p) :
    (s.damp r p q).f x = s.f x - (max r 0 + p) := by
  apply eq_of_forall_ge_iff
  intro
  simp only [f_le, sub_le_iff_le_add, damp, Line.lower_apply, max_eq_left hp]
private lemma g_damp (hq : 0 ≤ q) :
    s.g x ≤ (s.damp r p q).g x + (max r 0 + q) := by
  rw [g_le]
  constructor
  · have h := (s.damp r p q).row_le x
    rw [row_damp] at h
    linarith only [h, hq]
  · intro j
    rw [← sub_le_iff_le_add, ← Line.lower_apply]
    nth_rw 1 [← max_eq_left hq]
    exact (s.damp r p q).side_le x j
lemma lower_le_damp (hd : s.ValidCut d) (hq : 0 ≤ q) (hqp : q ≤ p) (x : ℝ) :
    (s.lower r).W x ≤ max ((s.damp r p q).W x) 0 + fee p d x := by
  rw [W_lower, fee]
  split_ifs with hx
  · refine le_trans ?_ (add_le_add_left (le_max_left _ _) _)
    unfold W
    rw [← min_add_add_right, sub_eq_add_neg, ← min_add_add_right]
    apply min_le_min
    · rw [f_damp _ (hq.trans hqp)]
      exact le_of_eq (by ring)
    · linarith only [g_damp (p := p) (s := s) (x := x) r hq, hqp]
  · rw [add_zero]
    exact le_max_of_le_right (sub_nonpos.mpr
      ((hd.nonpos (le_of_not_gt hx)).trans (le_max_right _ _)))
private lemma dummy_formula (s : Tent) (P : Plane) :
    s.mask.dummyProfile P = max (s.f (P 0)) (s.g (P 0)) - s.row (P 0) := by
  have hr : s.mask.row () P = s.row (P 0) := Line.pair_apply ..
  rw [Mask.dummyProfile_apply, Fintype.sum_unique, mask_headProfile, mask_sideProfile,
    mask_profile, hr, W]
  linarith only [min_add_max (s.f (P 0)) (s.g (P 0))]
private lemma row_near (hd : 0 < d) (s : Tent) :
    ∃ η, 0 < η ∧ η ≤ d ∧ ∀ x : ℝ, |x| ≤ η → s.g x ≤ s.row x := by
  have h : ∀ᶠ x in 𝓝 (0 : ℝ), s.g x ≤ s.row x := by
    simp only [g_le, le_refl, true_and, eventually_all]
    intro j
    exact ((s.side j).continuous.continuousAt.eventually_lt
      s.row.continuous.continuousAt (by simpa using s.side_lt j)).mono
        fun _ h => h.le
  obtain ⟨η, hη, hn⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  exact ⟨min η d, lt_min hη hd, min_le_right .., fun x h =>
    hn (by simpa [Metric.mem_closedBall] using (le_min_iff.mp h).1)⟩
private lemma dummy_loss (hd : s.ValidCut d) (hq : 0 ≤ q) (hqp : q ≤ p)
    {η : ℝ} (hn : ∀ x : ℝ, |x| ≤ η → s.g x ≤ s.row x) (P : Plane) :
    s.mask.dummyProfile P - (s.damp r p q).mask.dummyProfile P ≤
      fee p d (P 0) + (fee q η (P 0) + fee q η (-(P 0))) := by
  rw [dummy_formula, dummy_formula, row_damp]
  generalize P 0 = x
  have hp := hq.trans hqp
  have hf := le_max_left ((s.damp r p q).f x) ((s.damp r p q).g x)
  have hg := le_max_right ((s.damp r p q).f x) ((s.damp r p q).g x)
  have hf' := f_damp (s := s) (q := q) (x := x) r hp
  have hg' := g_damp (s := s) (p := p) (x := x) r hq
  have hnn := add_nonneg (fee_nonneg hq η x) (fee_nonneg hq η (-x))
  rcases lt_or_ge d x with hx | hx
  · rw [fee, if_pos hx]
    rcases max_choice (s.f x) (s.g x) with e | e
    · linarith only [e, hf, hf', hnn]
    · linarith only [e, hg, hg', hnn, hqp]
  · rw [fee, if_neg hx.not_gt, zero_add,
      max_eq_right ((s.f_mono hx).trans (hd.2.2.trans (s.g_anti hx)))]
    rcases le_or_gt |x| η with h | h
    · have hr := (s.damp r p q).row_le x
      rw [row_damp] at hr
      linarith only [hn x h, hg, hr, hnn]
    · have hz : q ≤ fee q η x + fee q η (-x) := by
        rcases lt_max_iff.mp h with h | h
        · rw [fee, if_pos h]
          exact le_add_of_nonneg_right (fee_nonneg hq ..)
        · rw [add_comm, fee, if_pos h]
          exact le_add_of_nonneg_right (fee_nonneg hq ..)
      linarith only [hg, hg', hz]
lemma exists_damp
    (hd : s.ValidCut d) (hp : 0 < p) {a : ℝ} (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ a * δ ≤ p ∧ ∀ t : ℝ, 0 < t →
      s.mask.dummy t ≤ (s.damp r p (a * δ)).mask.dummy t + 3 * (p / d) := by
  obtain ⟨η, hη, hηd, hn⟩ := row_near hd.1 s
  let q := η * (p / d)
  have hq : 0 < q := mul_pos hη (div_pos hp hd.1)
  have hqp : q ≤ p := by
    unfold q
    calc
      _ ≤ d * (p / d) := mul_le_mul_of_nonneg_right hηd (div_pos hp hd.1).le
      _ = p := mul_div_cancel₀ p hd.1.ne'
  refine ⟨q / a, div_pos hq ha, ?_⟩
  rw [mul_div_cancel₀ q ha.ne']
  refine ⟨hqp, fun t ht => ?_⟩
  obtain ⟨if₁, hf₁⟩ := budget ht hp.le hd.1
  obtain ⟨if₂, hf₂⟩ := budget ht hq.le hη
  have hf₃ := budget_aux ht (u := -axis) (by simp) hq.le hη
  simp only [inner_neg_left, axis_inner] at hf₃
  obtain ⟨if₃, hf₃⟩ := hf₃
  have hi := s.mask.integrable_dummyProfile t
  have hi' := (s.damp r p q).mask.integrable_dummyProfile t
  rw [add_comm, ← sub_le_iff_le_add, Mask.dummy, Mask.dummy,
    ← integral_sub hi hi']
  have h := integral_mono (hi.sub hi')
    (if₁.add (if₂.add if₃)) (dummy_loss r hd hq.le hqp hn)
  rw [integral_add' if₁ (if₂.add if₃), integral_add' if₂ if₃] at h
  have : q / η = p / d := mul_div_cancel_left₀ (p / d) hη.ne'
  exact h.trans (by linarith only [hf₁, hf₂, hf₃, this])
end Tent
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors
open Filter Topology OAI.NumberTheory.Transcendence.Tensor Real NumberField MeasureTheory
variable [Mask.Law] {R A L : Type} [CommRing R] [Field A] [Finite L] [Nonempty L]
lemma price_fee
    (S T : Sensors R L) (V : View Plane L) (P : Pricing R A) {t : ℝ} (ht : 0 < t)
    (p d : S.I → ℝ) (hp : ∀ i, 0 ≤ p i) (hd : ∀ i, 0 < d i)
    (h : ∀ i, (∀ x, (S.tent i).W x ≤ Tent.fee (p i) (d i) x) ∨
      ∃ τ, T.Has (S.z i) τ ∧ ∀ x,
        (S.tent i).W x ≤ max (τ.W x) 0 + Tent.fee (p i) (d i) x) :
    S.price V P t ≤ T.price V P t + ∑ i, p i / d i := by
  have aux (i : S.I) : ∃ g : PL,
      (T.bose V).Read (Signal.C (S.z i)) g ∧ (S.masks i).profile 0 < g 0 ∧
      ∀ x, (S.masks i).profile x ≤ g x + Tent.fee (p i) (d i) (x 0) := by
    have hz : (T.bose V).Read (Signal.C (S.z i)) 0 := by
      rw [← Pair.pl_zero]
      exact .tap (.center _)
    rcases h i with h | ⟨τ, h, h'⟩
    · exact ⟨0, hz, S.neg i, fun x => by simpa [masks] using h (x 0)⟩
    · refine ⟨_, (Has.read V h).sup hz, (S.neg i).trans_le (le_max_right ..), ?_⟩
      exact fun x => by simpa [masks] using h' (x 0)
  choose g hr hg h using aux
  apply le_trans (Pricing.maskPrice_le_sum P ht V S.neg S.z T.neg T.z hr hg)
  apply add_le_add le_rfl
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨hi, hb⟩ := Tent.budget ht (hp i) (hd i)
  refine le_trans (integral_mono_of_nonneg (.of_forall fun _ => posPart_nonneg _) hi ?_) hb
  exact .of_forall fun x => max_le (sub_le_iff_le_add'.mpr (h i x)) (Tent.fee_nonneg (hp i) _ _)
lemma price_mono
    (V : View Plane L) (P : Pricing R A) {t : ℝ} (ht : 0 < t)
    {S T : Sensors R L}
    (h : ∀ j, (∀ x, (S.tent j).W x ≤ 0) ∨ ∃ t, T.Has (S.z j) t ∧
      ∀ x, (S.tent j).W x ≤ max (t.W x) 0) :
    S.price V P t ≤ T.price V P t := by
  simpa using S.price_fee T V P ht (fun _ => 0) (fun _ => 1)
    (fun _ => le_rfl) (fun _ => zero_lt_one) (by simpa using h)
lemma price_empty
    (V : View Plane L) (P : Pricing R A) {t : ℝ} (ht : 0 < t) :
    empty.price V P t = P.price.center V := by
  have : IsEmpty (empty : Sensors R L).I := inferInstanceAs (IsEmpty Empty)
  exact Pricing.maskPrice_empty P ht V _ _
lemma tendsto_price (S : Sensors R L) (V : View Plane L) (P : Pricing R A) :
    Tendsto (S.price V P) barFilter (𝓝 (S.bar V P)) := by
  choose d hd using fun i => (S.tent i).exists_validCut
  let p (i : S.I) := max (S.tent i).row.b 0
  have bound : Set.Icc (P.price.center V) (P.price.center V + ∑ i, p i / d i)
      ∈ Ultrafilter.map (S.price V P) (Ultrafilter.of atTop) := by
    apply barFilter_pos.mono
    intro t ht
    rw [← price_empty V P ht]
    refine ⟨price_mono V P ht (fun i => Empty.elim i), ?_⟩
    refine S.price_fee _ V P ht p d (fun _ => le_max_right ..) (fun i => (hd i).1) ?_
    refine fun i => .inl (fun x => ?_)
    rw [Tent.fee]
    split_ifs with hx
    · exact ((S.tent i).W_le x).trans (le_max_left ..)
    · exact (hd i).nonpos (le_of_not_gt hx)
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ bound
  exact tendsto_nhds_limUnder ⟨x, hx⟩
lemma convex_bar (S T : Sensors R L) (V : View Plane L) (P : Pricing R A) :
    ConvexOn ℝ (Set.Ici 0) (fun r => (S ++ T.lower (fun _ => r)).bar V P) := by
  refine ⟨convex_Ici _, fun x hx y hy a b ha hb hab => ?_⟩
  apply le_of_tendsto_of_tendsto (tendsto_price ..)
    (((tendsto_price ..).const_smul a).add ((tendsto_price ..).const_smul b))
  filter_upwards [barFilter_pos] with t ht
  let U := S ++ T
  let c (r : ℝ) : U.I → ℝ := Sum.elim (fun _ => 0) (fun _ => -r)
  have he (r : ℝ) (hr : 0 ≤ r) :
      (S ++ T.lower (fun _ => r)).price V P t =
      P.maskPrice t V (fun i => (U.masks i).shift (c r i)) U.z := by
    apply congrArg (fun M => P.maskPrice t V M U.z)
    funext i
    rcases i with i | i
    · change (S.tent i).mask = (S.tent i).mask.shift 0
      simpa only [Tent.lower_zero, max_self, neg_zero] using (S.tent i).mask_lower 0
    · change ((T.tent i).lower r).mask = (T.tent i).mask.shift (-r)
      rw [Tent.mask_lower, max_eq_left hr]
  have hc (r : ℝ) (hr : 0 ≤ r) (i : U.I) : (U.masks i).profile 0 + c r i < 0 := by
    apply add_neg_of_neg_of_nonpos (U.neg i)
    rcases i with i | i
    · exact le_rfl
    · exact neg_nonpos.mpr hr
  have hc' : c (a • x + b • y) = a • c x + b • c y := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply]
    rcases i with i | i <;> simp [c, neg_add_rev, add_comm]
  rw [he _ ((convex_Ici 0) hx hy ha hb hab), he x hx, he y hy, hc']
  exact (Pricing.maskPrice_shift P ht V U.masks U.z).2 (hc x hx) (hc y hy) ha hb hab
private lemma bar_lower
    (S T : Sensors R L) (V : View Plane L) (P : Pricing R A)
    (p d : S.I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hd : ∀ i, (S.tent i).ValidCut (d i)) :
    (S ++ T).bar V P - (S.lower p ++ T).bar V P ≤ ∑ i, p i / d i := by
  rw [sub_le_iff_le_add']
  apply le_of_tendsto_of_tendsto (tendsto_price ..)
    ((tendsto_price ..).add_const _)
  filter_upwards [barFilter_pos] with t ht
  refine le_trans (price_fee (S ++ T) (S.lower p ++ T) V P ht
    (Sum.elim p (fun _ => 0)) (Sum.elim d (fun _ => 1))
    (Sum.rec hp fun _ => le_rfl)
    (Sum.rec (fun i => (hd i).1) (fun _ => zero_lt_one)) ?_) ?_
  · rintro (i | i)
    · refine .inr ⟨_, ((S.lower p).has i).inl T, fun x => ?_⟩
      change (S.tent i).W x ≤ max (((S.tent i).lower (p i)).W x) 0 +
        Tent.fee (p i) (d i) x
      rw [Tent.W_lower, max_eq_left (hp i), Tent.fee]
      split_ifs with hx
      · exact sub_le_iff_le_add.mp (le_max_left ..)
      · rw [add_zero]
        exact ((hd i).nonpos (le_of_not_gt hx)).trans (le_max_right ..)
    · refine .inr ⟨_, (T.has i).inr _, fun x => ?_⟩
      simp only [Sum.elim_inr, Tent.fee_zero, add_zero]
      exact le_max_left ..
  · simp [sum_append]
variable {K : Type} [Field K] [NumberField K]
lemma charged_generic (S : Sensors (𝓞 K) L) (V : View Plane L) (P : Pricing (𝓞 K) A) :
    ∃ U, 0 ≤ U ∧ S.Charged V P U := by
  obtain ⟨h, hh, hw⟩ : ∃ h, 0 ≤ h ∧ ∀ i l, WidthLE (S.z i l) h := by
    let f (x : S.I × L × InfinitePlace K) := x.2.2 (S.z x.1 x.2.1)
    obtain ⟨h, h'⟩ := (Set.finite_range f).bddAbove
    refine ⟨max h 0, le_max_right .., fun i l => WidthLE.of_place fun v => ?_⟩
    exact (h' (Set.mem_range_self (i, l, v))).trans
      ((le_max_left h 0).trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)))
  choose d hd using fun i => (S.tent i).exists_validCut
  refine ⟨(∑ i, h / d i) + 4 * (∑ i, 1 / d i), ?_,
    fun _ => h, fun _ => 0, d, fun _ => hh, fun _ => le_rfl, hw, hd,
    fun T a ha => ?_⟩
  · exact add_nonneg (Finset.sum_nonneg fun i _ => div_nonneg hh (hd i).1.le)
      (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun i _ => div_nonneg zero_le_one (hd i).1.le))
  · simpa [Finset.mul_sum, mul_div_assoc] using
      S.bar_lower T V P (fun _ => a * h) d (fun _ => mul_nonneg ha hh) hd
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors
open Filter Topology OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith NumberField Real
variable [Mask.Law]
section
variable {R A L : Type} [CommRing R] [Field A] [Finite L] [Nonempty L]
    (S : Sensors R L) (V : View Plane L)
private lemma press_eq (P : Pricing R A) {t : ℝ} (ht : 0 < t) :
    (S.bose V).press P t = ↑(S.price V P t + S.dummy t : ℝ) :=
  Pricing.press_maskBose P ht V S.neg S.z
private lemma restore
    (P : Pricing R A) {a : ℝ} (ha : 0 < a)
    (r p d : S.I → ℝ) (hp : ∀ j, 0 < p j) (cut : ∀ j, (S.tent j).ValidCut (d j)) :
    ∃ δ : S.I → ℝ, (∀ j, 0 < δ j) ∧ ∀ t : ℝ, 0 < t →
      let T := S.damp r p (fun j => a * δ j)
      (S.lower r).price V P t + S.dummy t ≤
        T.price V P t + T.dummy t + 4 * ∑ j, p j / d j := by
  choose δ hδ hδ' hd using fun j => Tent.exists_damp (r j)
    (cut j) (hp j) ha
  refine ⟨δ, hδ, ?_⟩
  intro t ht T
  have hdum : S.dummy t ≤ T.dummy t + 3 * ∑ j, p j / d j := by
    unfold dummy
    change (∑ j : S.I, _) ≤ (∑ j : S.I, (T.masks j).dummy t) + _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hd j t ht
  have hprice : (S.lower r).price V P t ≤ T.price V P t + ∑ j, p j / d j := by
    refine price_fee (S.lower r) T V P ht p d (fun j => (hp j).le) (fun j => (cut j).1) ?_
    exact fun j => .inr ⟨_, T.has j,
      Tent.lower_le_damp (r j) (cut j) (mul_pos ha (hδ j)).le (hδ' j)⟩
  linarith only [hdum, hprice]
end
section
variable {K A L : Type} [Field K] [NumberField K] [Field A] [Finite L] [Nonempty L]
    {H : ColdPrice A} {i : K →+* A} (hPF : H.ProductFormulaAt i)
    {V : View Plane L} {S : Sensors (𝓞 K) L} {M c : ℝ}
    (h R d : S.I → ℝ)
    (hh : ∀ j, 0 ≤ h j + R j)
    (hw : ∀ j l, WidthLE (S.z j l) (h j))
    (cut : ∀ j, (S.tent j).ValidCut (d j))
    {D : Finset (FinPlace K)}
    (hm : M = ∑ v : D, v.val.place.weight)
    (hM : 0 < M) (hc : 0 < c)
include hPF hh hw cut hm hM hc
private lemma pf_price :
    ∃ C : ℝ, ∀ (t : ℝ) (ht : 0 < t),
    ∃ P : ∀ v : D, H.Sample i (c / t) v,
      M * (S.lower (fun j => c / M * (h j + R j))).price V (H.global i) t ≤
        (∑ v : D, v.val.place.weight *
          S.price V ((P v).pricing (div_pos hc ht).le) t) +
          c / t * C + c * (4 * ∑ j, exp (-R j) / d j) := by
  let r j := c / M * (h j + R j)
  let p j := c / M * exp (-R j)
  obtain ⟨δ, hδ, hr⟩ := S.restore V (H.global i) (div_pos hc hM) r p d
    (fun j => mul_pos (div_pos hc hM) (exp_pos _)) cut
  let T := S.damp r p (fun j => c / M * δ j)
  obtain ⟨C, hC⟩ := Arch.pf_sensor S V h R δ hh hδ (fun j l => (hw j l).place) hPF
  refine ⟨C, fun t ht => ?_⟩
  obtain ⟨P, hP⟩ := hC D M c t hm hM hc ht _
    (fun _ Q => S.price V (Q.pricing (div_pos hc ht).le) t + S.dummy t)
    (T.press_eq V (H.global i) ht) (fun _ _ => S.press_eq V _ ht)
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← hm] at hP
  have hsum : M * (∑ j, p j / d j) = c * ∑ j, exp (-R j) / d j := by
    simp only [p, mul_div_assoc, ← Finset.mul_sum]
    rw [← mul_assoc, mul_div_cancel₀ c hM.ne']
  exact ⟨P, by linear_combination M * hr t ht + hP + 4 * hsum⟩
private lemma pf_bar {B : D → ℝ}
    (hb : ∀ ε > 0, ∀ᶠ t in barFilter,
        ∀ (v : D) (p : H.Sample i (c / t) v) (ht : 0 ≤ c / t),
          S.price V (p.pricing ht) t ≤ B v + ε) :
    M * (S.lower (fun j => c / M * (h j + R j))).bar V (H.global i) ≤
      (∑ v : D, v.val.place.weight * B v) + c * (4 * ∑ j, exp (-R j) / d j) := by
  obtain ⟨C, hC⟩ := pf_price (V := V) (S := S) hPF h R d hh hw cut hm hM hc
  have hz : Tendsto (fun t => c / t * C) barFilter (𝓝 0) := by
    simpa using ((tendsto_const_nhds.div_atTop (tendsto_id.mono_left barFilter_le)
      (a := c)).mul_const C)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [add_right_comm, ← add_zero ((∑ v : D, _) + ε)]
  apply le_of_tendsto_of_tendsto ((tendsto_price ..).const_mul M)
    ((hz.const_add _).add_const _)
  filter_upwards [barFilter_pos, hb _ (div_pos hε hM)] with t ht hb'
  obtain ⟨P, hP⟩ := hC t ht
  apply hP.trans
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  apply le_trans (Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (hb' v _ _) v.val.place.weight_pos.le)
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← hm, mul_div_cancel₀ ε hM.ne']
  exact le_rfl
end
theorem law : Law where
  tendsto := tendsto_price
  mono V P _ _ h := le_of_tendsto_of_tendsto (tendsto_price ..) (tendsto_price ..)
    (barFilter_pos.mono fun _ ht => price_mono V P ht h)
  convex := convex_bar
  exists_charged := charged_generic
  pf := by
    intro K A L _ _ _ _ _ H i hPF V S T U h R M c d D B old hh hR hw cut hm hM hc hb
    obtain ⟨h', R', d', hh', hR', hw', cut', pay⟩ := old
    have bound := pf_bar (S := S ++ T) hPF
      (Sum.elim h' (fun _ => h)) (Sum.elim R' (fun _ => R)) (Sum.elim d' d)
      (Sum.rec (fun j => add_nonneg (hh' j) (hR' j)) (fun _ => add_nonneg hh hR))
      (Sum.rec hw' hw) (Sum.rec cut' cut) hm hM hc hb
    let r (_ : T.I) := c / M * (h + R)
    have e :
        (fun j : (S ++ T).I => c / M * (Sum.elim h' (fun _ => h) j +
          Sum.elim R' (fun _ => R) j)) =
        Sum.elim (fun j => c / M * (h' j + R' j)) r := by
      funext j; cases j <;> rfl
    rw [e, lower_append, sum_append] at bound
    simp only [Sum.elim_inl, Sum.elim_inr] at bound
    have paid := mul_le_mul_of_nonneg_left (pay (T.lower r) _ (div_pos hc hM).le) hM.le
    rw [← mul_assoc, mul_div_cancel₀ c hM.ne'] at paid
    linear_combination bound + paid
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Transform ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
theorem Word.prod_finsum {D K : Type*} [AddCommMonoid D] [Field K] {N : ℕ}
    (u : Fin N → D → K) (hu : ∀ i, (Function.support (u i)).Finite)
    [∀ d : D, Fintype (Word N d)]
    (t : Finset D)
    (ht : ∀ d (w : Word N d), (∀ i, u i (w i) ≠ 0) → d ∈ t) :
    ∏ i, ∑ᶠ d, u i d = ∑ d ∈ t, ∑ w : Word N d, ∏ i, u i (w i) := by
  let s i := (hu i).toFinset
  let S := Fintype.piFinset s
  have hS (x) : x ∈ S ↔ ∀ i, u i (x i) ≠ 0 := by simp [S, s]
  have each (i) : ∑ᶠ d, u i d = ∑ d ∈ s i, u i d :=
    finsum_eq_sum_of_support_subset _ (by simp [s])
  have hm (x) (hx : x ∈ S) : ∑ i, x i ∈ t := ht _ ⟨x, rfl⟩ ((hS x).mp hx)
  simp_rw [each]
  rw [Finset.prod_univ_sum, ← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_congr rfl fun d _ => ?_
  let fiber := S.filter fun x => ∑ i, x i = d
  rw [← Finset.sum_attach fiber]
  let e (x : fiber) : Word N d := ⟨x, (Finset.mem_filter.mp x.property).2⟩
  refine Finset.sum_of_injOn e ?_ (fun _ _ => Finset.mem_univ _) ?_ (fun _ _ => rfl)
  · exact fun _ _ _ _ h => Subtype.ext (congrArg Word.val h)
  · intro w _ hw
    by_contra h
    have hmem : w.val ∈ fiber := Finset.mem_filter.mpr
      ⟨(hS _).mpr (fun i => Finset.prod_ne_zero_iff.mp h _ (Finset.mem_univ i)), w.sum_eq⟩
    exact hw ⟨⟨_, hmem⟩, Finset.mem_attach .., rfl⟩
variable {K L X I L' Y J : Type} [Field K] [Finite X] [Finite I] [Finite Y] [Finite J]
public structure Transform (v : AbsoluteValue K ℝ)
    (a : Graded K L X I) (b : Graded K L' Y J)
    (η : ℝ) (R Q : Type) [CommSemiring R] where
  φ : R →+* K
  hv : ∀ x, v (φ x) ≤ 1
  f : L → L'
  B : View Plane L'
  hf : B.comap f ≤ a.label.center
  s : Plane
  g : L' → Q
  hl : b.label.center ≤ B ⊔ View.copy s g
  U : L → Deg X I → Deg Y J → Q → R
  hp : (a.label.center.prod (a.degreeView.prod (b.degreeView.prod (View.atom s Q)))).Pure
    (fun z => U z.1 z.2.1 z.2.2.1 z.2.2.2)
  hfin : ∀ l e j, (Function.support (fun d => a.coeff l d * φ (U l d e j))).Finite
  hcoeff : ∀ l' e j, (if g l' = j then b.coeff l' e else 0) =
    ∑ᶠ l : {l // f l = l'}, ∑ᶠ d, a.coeff l d * φ (U l d e j)
  hscore : ∀ l d e j, a.coeff l d * φ (U l d e j) ≠ 0 → b.score e ≤ a.score d + η
public abbrev Indices (L : Type) (N : ℕ) (d : Deg X I) := (Fin N → L) × Word N d
namespace Transform
variable {v : AbsoluteValue K ℝ}
    {a : Graded K L X I} {b : Graded K L' Y J}
    {η : ℝ} {R Q : Type} [CommSemiring R] (T : Transform v a b η R Q)
    {m n : ℕ} {d : Deg X I} {e : Deg Y J}
public abbrev Extra (m n : ℕ) (e : Deg Y J) :=
  (Fin m → Word n e) × (Fin (m * n) → Set.range T.g)
public abbrev Dst (m n : ℕ) (e : Deg Y J) := (Fin (m * n) → L') × T.Extra m n e
public def deg (z : T.Extra m n e) (i : Fin (m * n)) : Deg Y J :=
  let j := finProdFinEquiv.symm i
  z.1 j.1 j.2
theorem sum_deg (z : T.Extra m n e) : ∑ i, T.deg z i = m • e := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp [deg]
public def output (m n : ℕ) (e : Deg Y J) (y : T.Dst m n e) : K :=
  ∏ i, if T.g (y.1 i) = y.2.2 i then b.coeff (y.1 i) (T.deg y.2 i) else 0
public def term (z : T.Extra m n e) (i : Fin (m * n)) (l : L) (d : Deg X I) : K :=
  a.coeff l d * T.φ (T.U l d (T.deg z i) (z.2 i))
public def piece (m n : ℕ) (e : Deg Y J) (d : Deg X I) (y : T.Dst m n e) : K :=
  ∑ᶠ x : Indices L (m * n) d,
    if T.f ∘ x.1 = y.1 then ∏ i, T.term y.2 i (x.1 i) (x.2 i) else 0
public def Live (m n : ℕ) (e : Deg Y J) (d : Deg X I) : Prop :=
  ∃ (z : T.Extra m n e) (x : Indices L (m * n) d), ∀ i, T.term z i (x.1 i) (x.2 i) ≠ 0
theorem live (h : T.piece m n e d ≠ 0) : T.Live m n e d := by
  by_contra! hn
  apply h
  funext y
  refine finsum_eq_zero_of_forall_eq_zero (fun x => ?_)
  split
  · by_contra h
    exact hn ⟨_, x, fun i => Finset.prod_ne_zero_iff.mp h _ (Finset.mem_univ i)⟩
  · rfl
theorem score (h : T.Live m n e d) :
    m * b.score e ≤ a.score d + (m * n : ℕ) * η := by
  obtain ⟨z, x, h⟩ := h
  have := Finset.sum_le_sum (s := Finset.univ) (fun i _ => T.hscore _ _ _ _ (h i))
  simpa [← map_sum, sum_deg, Finset.sum_add_distrib] using this
theorem bound [Finite L] [Finite L'] (e : Deg Y J) :
    ∃ D : Deg X I, ∀ m n d, T.Live m n e d → d ≤ (m * n) • D := by
  obtain ⟨D, hD⟩ := (Set.finite_iUnion fun l : L =>
    Set.finite_iUnion fun k : Set.Iic e =>
    Set.finite_iUnion fun j : Set.range T.g => T.hfin l k j).bddAbove
  refine ⟨D, ?_⟩
  rintro m n d ⟨z, x, h⟩
  have each (i) : x.2 i ≤ D := by
    have hle : T.deg z i ≤ e := by unfold deg; exact Word.le ..
    exact hD (Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨⟨T.deg z i, hle⟩,
      Set.mem_iUnion.mpr ⟨_, h i⟩⟩⟩)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
private theorem expand [Fintype L] (y : T.Dst m n e) (i : Fin (m * n)) :
    (if T.g (y.1 i) = y.2.2 i then b.coeff (y.1 i) (T.deg y.2 i) else 0) =
      ∑ l, if T.f l = y.1 i then ∑ᶠ d, T.term y.2 i l d else 0 := by
  rw [T.hcoeff, finsum_eq_sum_of_fintype, ← Finset.sum_filter]
  symm
  exact Finset.sum_subtype _ (fun l => by simp) _
theorem output_eq_sum [Finite L] (t : Finset (Deg X I)) (ht : ∀ d, T.Live m n e d → d ∈ t) :
    T.output m n e = ∑ d ∈ t, T.piece m n e d := by
  let := Fintype.ofFinite L
  let (d : Deg X I) := Fintype.ofFinite (Word (m * n) d)
  funext y
  simp_rw [output, T.expand, Finset.sum_apply, piece, finsum_eq_sum_of_fintype,
    Fintype.sum_prod_type]
  rw [Fintype.prod_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Finset.prod_ite_zero, Finset.mem_univ, forall_const, funext_iff,
    Function.comp_apply]
  split
  · exact Word.prod_finsum _ (fun _ => T.hfin ..) _ (fun d w h => ht d ⟨_, ⟨l, w⟩, h⟩)
  · simp
public def attach (x : Fin m → Indices L' n e) : T.Dst m n e :=
  let a i := let j := finProdFinEquiv.symm i; (x j.1).1 j.2
  (a, fun j => (x j).2, fun i => ⟨T.g (a i), ⟨_, rfl⟩⟩)
private theorem attach_label (x : Fin m → Indices L' n e) (j : Fin m × Fin n) :
    (T.attach x).1 (finProdFinEquiv j) = (x j.1).1 j.2 := by
  simp only [attach, Equiv.symm_apply_apply]
theorem attach_injective : Function.Injective (T.attach (m := m) (n := n) (e := e)) := by
  intro x y h
  funext j
  refine Prod.ext (funext fun i => ?_) (congrArg (fun z => z.2.1 j) h)
  simpa only [attach_label] using congrFun (congrArg Prod.fst h) (finProdFinEquiv (j, i))
theorem output_attach (x : Fin m → Indices L' n e) :
    T.output m n e (T.attach x) = tpow (b.sector n e) m x := by
  rw [output, ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  simp only [attach, deg, Equiv.symm_apply_apply, ↓reduceIte]
  rfl
theorem mem_range_attach (y : T.Dst m n e) (h : T.output m n e y ≠ 0) :
    y ∈ Set.range T.attach := by
  rw [output, Finset.prod_ite_zero] at h
  have hg : ∀ i ∈ Finset.univ, T.g (y.1 i) = y.2.2 i := by
    by_contra hc
    exact h (if_neg hc)
  let x (j : Fin m) : Indices L' n e := (fun k => y.1 (finProdFinEquiv (j, k)), y.2.1 j)
  have h₁ : (T.attach x).1 = y.1 := by
    funext i
    obtain ⟨j, rfl⟩ := finProdFinEquiv.surjective i
    rw [attach_label]
  refine ⟨x, Prod.ext h₁ (Prod.ext rfl (funext fun i => Subtype.ext ?_))⟩
  change T.g ((T.attach x).1 i) = _
  rw [h₁, hg i (Finset.mem_univ i)]
public def extraLayout (m n : ℕ) (e : Deg Y J) : Layout Plane (T.Extra m n e) :=
  ((b.wordLayout n e).pow m).prod (.atom T.s _)
variable [Finite L']
public def dstView (m n : ℕ) (e : Deg Y J) : View Plane (T.Dst m n e) :=
  (T.B.pow (m * n)).prod (T.extraLayout m n e).view
theorem sectorView_le :
    (b.sectorView n e).pow m ≤ (T.dstView m n e).comap T.attach := by
  rw [sectorView_eq]
  intro s x y h j
  refine ⟨fun k => T.hl ?_, h.2.1 j⟩
  let i := finProdFinEquiv (j, k)
  have ex : (T.attach x).1 i = (x j).1 k := attach_label ..
  have ey : (T.attach y).1 i = (y j).1 k := attach_label ..
  beta_reduce
  rw [← ex, ← ey]
  exact ⟨h.1 i, fun hs => congrArg Subtype.val (congrFun (h.2.2 hs) i)⟩
end Transform
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Contraction ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
variable {K L X I Y J B : Type} [Field K] {v : AbsoluteValue K ℝ} {p : PlanePrice v}
  [Finite L] [Finite X] [Finite I] [Finite Y] [Finite J]
  [TopologicalSpace K] [DiscreteTopology K]
theorem Laws.contract [AddCommMonoid B] (law : Laws p)
    (a : Graded K L X I) (b : Graded K L Y J) (r : Deg X I ≃+ Deg Y J × B)
    (u : Deg X I → K) (hu : a.degreeView.Pure u)
    (hl : b.label.center ≤ a.label.center)
    (hr : b.degreeView.comap (fun d => (r d).1) ≤ a.degreeView)
    (hsum : ∀ l e, HasSum (fun i => a.coeff l (r.symm (e, i)) * u (r.symm (e, i)))
      (b.coeff l e))
    (hscore : ∀ e i, u (r.symm (e, i)) ≠ 0 →
      b.score e + Real.log (v (u (r.symm (e, i)))) ≤ a.score (r.symm (e, i))) :
    b.pressure p ≤ a.pressure p := by
  classical
  let a' := { a with
    score := (b.score.comp (AddMonoidHom.fst ..)).comp r.toAddMonoidHom
    coeff := fun l d => a.coeff l d * u d }
  have h₁ : a'.pressure p ≤ a.pressure p := by
    rw [← add_zero (a.pressure p), ← EReal.coe_zero]
    refine law.diagonal a a' (.refl _) u hu ?_ le_rfl (fun _ _ => rfl) ?_
    · rfl
    · rintro d
      change u d ≠ 0 → b.score (r d).1 + Real.log (v (u d)) ≤ a.score d + 0
      simpa using hscore (r d).1 (r d).2
  apply le_trans _ h₁
  let U : L → Deg X I → Deg Y J → ℕ := fun _ d e => if (r d).1 = e then 1 else 0
  let φ := Nat.castRingHom K
  have hs (l) (e) : HasSum (fun d => a'.coeff l d * φ (U l d e)) (b.coeff l e) := by
    let f (i) := r.symm (e, i)
    have hi : Function.Injective f := fun _ _ h => (Prod.mk.inj (r.symm.injective h)).2
    refine (hi.hasSum_iff ?_).mp ?_
    · intro d hd
      have hne : (r d).1 ≠ e := fun h =>
        hd ⟨(r d).2, by simp [f, ← h]⟩
      simp [U, hne]
    · simpa [Function.comp_def, f, U, a'] using hsum l e
  have hf (l) (e) := (hs l e).summable.hasFiniteSupport_of_discreteTopology
  rw [← add_zero (a'.pressure p), ← EReal.coe_zero]
  refine law.kernel a' b φ (fun _ => p.ultra.apply_natCast_le_one)
    U hl ?_ hf ?_ ?_
  · exact View.pure_eq b.degreeView_separates (fun _ _ _ h => hr h.2.1) (fun _ _ _ h => h.2.2)
  · intro l e
    rw [← (hs l e).tsum_eq, tsum_eq_finsum (hf l e)]
  · intro l d e h
    by_cases h' : (r d).1 = e
    · change b.score e ≤ b.score (r d).1 + 0
      rw [h', add_zero]
    · simp [U, h'] at h
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Law ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
section
variable {R K L X : Type} [CommRing R] [Field K] {p : ℕ}
public def Integral (D : LocalData R K p) (w : BoseWeight K L X) : Prop :=
  ∀ ⦃t P H⦄, D.Admissible t P H → ∀ l, IntegralSeries P.v (w l)
public def Good [Finite X] [Finite L] (D : LocalData R K p)
    (T : Bose R L X) (w : BoseWeight K L X) : Prop :=
  ∀ ⦃Y : Type⦄ [Finite Y] ⦃U : Bose R L Y⦄ ⦃e : X → Y⦄, T.Embeds U e →
    ∀ ⦃v : BoseWeight K L Y⦄, D.Integral v →
      D.Balanced U (BoseWeight.rename e w * v)
end
public class PhaseLaw : Prop where
  phase {R K L X : Type} [CommRing R] [Field K] [CharZero K] [Finite L] [Finite X]
    {p : ℕ} [Fact p.Prime] {D : LocalData R K p} {T : Bose R L X}
    {w : BoseWeight K L X} (hw : D.Good T w)
    {n : ℕ} {x y : Signal R L X} {f g : PL} (hx : T.Tag p n x f) (hn : n ≤ p)
    (hy : T.Tapped y g) (hy0 : ∀ l, MvPolynomial.constantCoeff (y l) = 0)
    (gap : ∃ δ : ℝ, 0 < δ ∧ ∀ P, n * D.beta + δ ≤ f P + g (-P)) :
    D.Good T (w * D.phase n (x * y))
end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.PhaseIntegral ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
open PowerSeries
variable {R K L X : Type} [CommRing R] [Field K] {p : ℕ}
lemma Admissible.image {D : LocalData R K p} {t P H}
    (ha : D.Admissible t P H) (l : L) (x : Signal R L X) :
    IntegralSeries P.v (D.image l x) := by
  intro d
  rw [image_apply, Signal.map_apply]
  simp only [MvPolynomial.coeff_coe, MvPolynomial.coeff_map]
  exact ha.integral _
variable [CharZero K] [hp : Fact p.Prime] (D : LocalData R K p) {x : Signal R L X}
lemma integral_phase_unscaled (hx : x.Vanishes) : D.Integral (D.phase 0 x) := by
  intro t P H ha l
  exact (ha.image l x).subst P.price.ultra (D.hasSubst_image hx l)
    (D.integral_exp_zero P.price.ultra ha.lt_one)
lemma integral_phase_divisible {n : ℕ} (hn : n ≤ p) (hx : x.Vanishes)
    (hd : (p : Signal R L X) ∣ x) : D.Integral (D.phase n x) := by
  intro t P H ha l
  have hi := D.integral_exp_zero P.price.ultra ha.lt_one
  rw [exp, pow_zero, mul_one] at hi
  have hs := (D.hasSubst_image hx l).smul' (D.s ^ n)
  rw [D.phase_eq_exp n hx, mul_smul, ← subst_rescale _ hs]
  refine IntegralSeries.subst P.price.ultra ?_ hs hi
  obtain ⟨y, rfl⟩ := hd
  rw [map_mul, map_natCast, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul K, smul_smul, mul_comm]
  exact (ha.image l y).smul (D.av_p_mul_s_pow ha.lt_one hn)
lemma integral_phase_frob (hx : x.Vanishes) :
    D.Integral (D.phase 1 x * D.phase p (-(x ^ p))) := by
  intro t P H ha l
  rw [Pi.mul_apply, D.phase_eq_exp 1 hx, D.phase_eq_exp p (hx.pow hp.out.ne_zero).neg,
    ← subst_exp_add ((D.hasSubst_image hx l).smul' _)
      ((D.hasSubst_image (hx.pow hp.out.ne_zero).neg l).smul' _),
    pow_one, map_neg, map_pow, smul_neg, ← sub_eq_add_neg]
  have h := D.hasSubst_image hx l
  have ha' := (ha.image l x).subst P.price.ultra h (D.dwork_integral P.price.ultra ha.lt_one)
  rw [subst_comp_subst_apply (.of_constantCoeff_zero' _) h, subst_sub h,
    subst_smul h, subst_smul h, subst_pow h, subst_X h] at ha'
  · exact ha'
  · simp [PowerSeries.smul_eq_C_mul, hp.out.ne_zero]
end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Rescale ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {R K L X : Type} [CommRing R] [Field K]
namespace BoseWeight
public def rescale (c : X → R) : BoseWeight R L X →+* BoseWeight R L X :=
  RingHom.pi fun l => (MvPowerSeries.rescale c).comp (Pi.evalRingHom _ l)
lemma rescale_apply (c : X → R) (w : BoseWeight R L X) (l : L) :
    rescale c w l = MvPowerSeries.rescale c (w l) := rfl
end BoseWeight
public def Pricing.adjust (P : Pricing R K) (t : ℝ) (a : K) (J : Pair) : Pair :=
  ⟨J.site, J.b + Real.log (P.v a) * t⟩
@[simp]
lemma Pricing.adjust_one (P : Pricing R K) (t : ℝ) (J : Pair) :
    P.adjust t 1 J = J := by simp [adjust]
namespace Bose
open Graded
private def factor (c : X → K) (r : X →₀ ℕ) : K :=
  r.prod fun i n => c i ^ n
private lemma factor_ne_zero {c : X → K} (h : ∀ i, c i ≠ 0) (r) : factor c r ≠ 0 :=
  Finsupp.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (h i)
variable (P : Pricing R K)
private lemma sum_adjust (t : ℝ) {c : X → K} (h : ∀ i, c i ≠ 0) (J : X → Pair)
    (r : X →₀ ℕ) :
    r.sum (fun i n => n * (P.adjust t (c i) (J i)).b) =
      r.sum (fun i n => n * (J i).b) + Real.log (P.v (factor c r)) * t := by
  rw [factor, map_finsuppProd, Finsupp.log_prod]
  · simp only [Pricing.adjust, mul_add, ← mul_assoc, map_pow, Real.log_pow, Finsupp.sum,
      Finset.sum_add_distrib, Finset.sum_mul]
  · simp [h]
variable (T : Bose R L X) (w : BoseWeight K L X) {c : X → K} {u : T.I → K}
private lemma entry_rescale (hu : ∀ i, u i ≠ 0)
    (h : ∀ l i, MvPowerSeries.rescale c (series P l (T.tap i)) =
      u i • series P l (T.tap i)) (l : L) (d : Deg X T.I) :
    T.entry P (BoseWeight.rescale c w) l d =
      T.entry P w l d * (factor c d.1 * (factor u d.2)⁻¹) := by
  have he : MvPowerSeries.rescale c (series P l (T.powers d.2)) =
      factor u d.2 • series P l (T.powers d.2) := by
    simp only [powers, factor, map_prod, map_pow, h, smul_pow, Finsupp.prod,
      Finset.prod_smul]
  rw [← mul_assoc, mul_comm (T.entry ..) (factor ..), ← div_eq_mul_inv,
    eq_div_iff (factor_ne_zero hu _), entry, entry, factor.eq_def c,
    ← MvPowerSeries.coeff_rescale, map_mul (MvPowerSeries.rescale _), he, mul_smul_comm,
    map_smul, smul_eq_mul, BoseWeight.rescale_apply, mul_comm]
theorem press_rescale [Graded.Law] [Finite L] [Finite X] {t : ℝ} (ht : t ≠ 0)
    (hc : ∀ i, c i ≠ 0) (hu : ∀ i, u i ≠ 0)
    (h : ∀ l i, MvPowerSeries.rescale c (series P l (T.tap i)) =
      u i • series P l (T.tap i)) :
    (T.place (fun i => P.adjust t (c i) (T.row i)) (fun i => P.adjust t (u i) (T.loc i))).press
        P t (BoseWeight.rescale c w) =
      T.press P t w := by
  rw [← table_pressure, ← table_pressure]
  refine (Graded.Law.press P.price).diagonal_eq _ _ (.refl _)
    (fun d => factor c d.1 * (factor u d.2)⁻¹)
    (fun d => mul_ne_zero (factor_ne_zero hc _) (inv_ne_zero (factor_ne_zero hu _)))
    ?_ (View.ext fun _ _ _ => Iff.rfl) rfl (entry_rescale P T w hu h) ?_
  · let := Fintype.ofFinite X
    let := Fintype.ofFinite T.I
    simp only [factor, Finsupp.prod_pow]
    refine View.Pure.mul ?_ (View.Pure.hom ?_ invMonoidHom)
    · refine View.pure_prod fun i _ => View.Has.pure (s := (T.row i).site) fun _ _ e => ?_
      exact congrArg _ (e.1 i rfl)
    · refine View.pure_prod fun i _ => View.Has.pure (s := (T.loc i).site) fun _ _ e => ?_
      exact congrArg _ (e.2 i rfl)
  · intro d
    simp only [table, place, score, AddEquiv.refl_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [sum_adjust P t hc, sum_adjust P t hu, ← div_eq_mul_inv, map_div₀,
      Real.log_div ((map_ne_zero _).mpr (factor_ne_zero hc _))
        ((map_ne_zero _).mpr (factor_ne_zero hu _))]
    field_simp
    ring
end Bose
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Paired ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PairedTranslation
variable {R K L X : Type} [CommRing R] [Field K]
  {T : Bose R L X} {A J B : Pair}
  (P : Pricing R K) {t : ℝ} {w : BoseWeight K L (X ⊕ Bool)}
section Translate
variable {z : Bool → Signal R L X}
private lemma embeds_shifted :
    T.Embeds ((T.paired A J B).shift z) Sum.inl where
  inj := Sum.inl_injective
  label := le_rfl
  row _ := rfl
  tap i := by
    rw [← Signal.shift_rename z]
    exact Bose.Taps.tap (T := (T.paired A J B).shift z) (Sum.inl i)
lemma embeds (T : Bose R L X) (A J B : Pair) :
    T.Embeds (T.paired A J B) Sum.inl :=
  (T.embeds_addRows _).trans (Bose.embeds_addTaps ..)
private lemma restore (hJ : T.Taps (z false) J) :
    (T.paired A J B).Embeds ((T.paired A J B).shift z) id := by
  refine Bose.embeds_id le_rfl rfl ?_
  rintro (i | _)
  · exact (embeds_shifted (T := T)).tap i
  · let V := (T.paired A J B).shift z
    have shifted : V.Taps (Signal.shift z (Signal.var (.inr false))) J :=
      Bose.Taps.tap (T := V) (Sum.inr ())
    change V.Taps (Signal.var (.inr false)) J
    simpa [Signal.shift_var, Signal.shiftVar] using shifted.sub (embeds_shifted.taps hJ)
variable [Bose.Law] [Finite X] [Finite L]
private lemma shift_le (ht : 0 < t)
    (hA : T.Taps (z false) A) (hJ : T.Taps (z false) J) (hB : T.Taps (z true) B)
    (h0 : ∀ i l, MvPolynomial.constantCoeff (z i l) = 0) :
    (T.paired A J B).press P t (BoseWeight.shift (fun i => Signal.map P.map (z i)) w) ≤
      (T.paired A J B).press P t w := by
  have law := Bose.Law.at_scale P ht
  refine (law.press_mono_id (restore hJ) _).trans (law.shift_le _ z ?_ h0 w)
  intro i
  apply (embeds ..).taps
  cases i
  · exact hA
  · exact hB
lemma press_shift (ht : 0 < t)
    (hA : T.Taps (z false) A) (hJ : T.Taps (z false) J) (hB : T.Taps (z true) B)
    (h0 : ∀ i l, MvPolynomial.constantCoeff (z i l) = 0) :
    (T.paired A J B).press P t (BoseWeight.shift (fun i => Signal.map P.map (z i)) w) =
      (T.paired A J B).press P t w := by
  refine le_antisymm (shift_le P ht hA hJ hB h0)
    (le_trans ?_ (shift_le P (z := -z) ht hA.neg hJ.neg hB.neg (by simp [h0])))
  have e : (fun i => Signal.map P.map ((-z) i)) = -(fun i => Signal.map P.map (z i)) :=
    funext fun _ => map_neg ..
  rw [e, BoseWeight.shift_neg_shift]
  simp [Signal.map_apply, h0]
end Translate
section Scale
public def factors (a b : K) : X ⊕ Bool → K :=
  Sum.elim (fun _ => 1) (fun i => cond i b a)
lemma rescale_X (c : X → K) (i : X) :
    MvPowerSeries.rescale c (MvPowerSeries.X i) = c i • MvPowerSeries.X i := by
  rw [MvPowerSeries.rescale_eq_subst, MvPowerSeries.subst_X (.smul_X _)]
  rfl
variable [Finite X]
lemma rescale_factors_rename (a b : K) (f : MvPowerSeries X K) :
    MvPowerSeries.rescale (factors a b) (MvPowerSeries.rename Sum.inl f) =
      MvPowerSeries.rename Sum.inl f := by
  rw [MvPowerSeries.rescale_eq_subst, SeriesBlocks.subst_rename_of_eq _ (.smul_X _)]
  exact fun _ => one_smul K _
lemma rescale_rename (a b : K) (w : BoseWeight K L X) :
    BoseWeight.rescale (factors a b) (BoseWeight.rename Sum.inl w) = BoseWeight.rename Sum.inl w :=
  funext fun _ => rescale_factors_rename ..
lemma press_rescale [Graded.Law] [Finite L] (ht : t ≠ 0)
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    (T.paired (P.adjust t a A) (P.adjust t a J) (P.adjust t b B)).press P t
        (BoseWeight.rescale (factors a b) w) =
      (T.paired A J B).press P t w := by
  let u : (T.paired A J B).I → K := Sum.elim (fun _ => 1) (fun _ => a)
  refine Eq.trans ?_ ((T.paired A J B).press_rescale P w ht (c := factors a b) (u := u) ?_ ?_ ?_)
  · refine congrArg (fun V => Bose.press V P t (BoseWeight.rescale (factors a b) w))
      (Bose.ext rfl (funext ?_) rfl (heq_of_eq (funext ?_)) HEq.rfl)
    · rintro (i | i)
      · exact (P.adjust_one _ _).symm
      · cases i <;> rfl
    · rintro (i | _)
      · exact (P.adjust_one _ _).symm
      · rfl
  · simp [factors, ha, hb]
  · rintro (i | _)
    · exact one_ne_zero
    · exact ha
  · rintro l (i | _)
    · change MvPowerSeries.rescale _ (Bose.series P l (Signal.rename Sum.inl (T.tap i))) =
        (1 : K) • Bose.series P l (Signal.rename Sum.inl (T.tap i))
      rw [Bose.series_rename, rescale_factors_rename, one_smul]
    · change MvPowerSeries.rescale (factors a b) (Bose.series P l (Signal.var (.inr false))) =
        a • Bose.series P l (Signal.var (.inr false))
      rw [Bose.series_var, rescale_X]
      rfl
end Scale
end OAI.NumberTheory.ExtendedRiemannHypothesis.PairedTranslation
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Separate ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {R K L X : Type} [CommRing R] [Field K] [CharZero K]
  {p : ℕ} (D : LocalData R K p)
omit [CharZero K] in
private lemma Signal.Vanishes.map {x : Signal R L X} (h : x.Vanishes) (φ : R →+* K) :
    (Signal.map φ x).Vanishes :=
  fun _ => by simp [Signal.map_apply, h _]
namespace LocalData
private lemma rescale_phase (c : X → K) (n m : ℕ) {x : Signal R L X} (hx : x.Vanishes)
    (h : ∀ l, MvPowerSeries.rescale c (D.image l x) = D.s ^ m • D.image l x) :
    BoseWeight.rescale c (D.phase n x) = D.phase (n + m) x := by
  funext l
  rw [BoseWeight.rescale_apply, MvPowerSeries.rescale_eq_subst,
    D.subst_phase n hx _ (.smul_X _), ← MvPowerSeries.rescale_eq_subst, h l, exp,
    subst_rescale _ ((D.hasSubst_image hx l).smul' _), smul_smul, mul_assoc,
    D.phase_eq_exp _ hx, pow_add]
private lemma shift_phase {Y : Type} [Finite X] [Finite Y] {z : Y → Signal R L X}
    (hz : ∀ i, (z i).Vanishes) (n : ℕ) {x : Signal R L (X ⊕ Y)} (hx : x.Vanishes) :
    BoseWeight.shift (fun i => Signal.map D.φ (z i)) (D.phase n x) =
      D.phase n (Signal.shift z x) := by
  funext l
  rw [BoseWeight.shift_apply,
    D.subst_phase n hx _ (Signal.hasSubst_shiftVar (fun i => (hz i).map _) _),
    image_apply, Signal.subst_shiftVar, ← Signal.map_shift, phase_apply, image_apply]
open PairedTranslation
variable [Finite X] (w : BoseWeight K L X) (a b : ℕ)
public def separated (x y : Signal R L X) : BoseWeight K L (X ⊕ Bool) :=
  D.pairedWeight w * D.phase a ((Signal.rename Sum.inl) x * (Signal.var (Sum.inr true))) * D.phase b ((Signal.rename Sum.inl) y * (Signal.var (Sum.inr false)))
variable {x y : Signal R L X}
private def offset (x y : Signal R L X) (i : Bool) : Signal R L X :=
  cond i (-y) (-x)
omit [Finite X] in
private lemma offset_vanishes (hx : x.Vanishes) (hy : y.Vanishes) (i) :
    (offset x y i).Vanishes := by
  cases i
  · exact hx.neg
  · exact hy.neg
private lemma conjugate (hx : x.Vanishes) (hy : y.Vanishes) :
    BoseWeight.shift (fun i => Signal.map D.φ (offset x y i))
        (BoseWeight.rescale (factors (D.s ^ a) (D.s ^ b))
          (D.pairedWeight (w * D.phase (a + b) (x * y)))) =
      BoseWeight.rescale (factors (D.s ^ a) (D.s ^ b)) (D.separated w a b x y) := by
  have hu : (Signal.var (Sum.inr false) : Signal R L (X ⊕ Bool)).Vanishes := .var _
  have hv : (Signal.var (Sum.inr true) : Signal R L (X ⊕ Bool)).Vanishes := .var _
  have huv := hv.mul_left (-(Signal.var (Sum.inr false)))
  have hxv := hv.mul_left ((Signal.rename Sum.inl) x)
  have hyu := hu.mul_left ((Signal.rename Sum.inl) y)
  unfold separated pairedWeight
  simp only [map_mul (BoseWeight.rescale _), rescale_rename]
  rw [D.rescale_phase _ 0 (a + b) huv, zero_add, D.rescale_phase _ a b hxv,
    D.rescale_phase _ b a hyu, add_comm b a]
  ·
    have hz := offset_vanishes hx hy
    have hz' := fun i => (hz i).map D.φ
    rw [BoseWeight.shift_mul hz', BoseWeight.shift_rename hz', map_mul,
      D.rename_phase _ (hx.mul_right y), map_mul, D.shift_phase hz _ huv]
    simp only [map_mul, map_neg, Signal.shift_var, Signal.shiftVar, Sum.elim_inr, offset,
      Bool.cond_false, Bool.cond_true, mul_assoc]
    rw [← D.phase_add _ hxv hyu, ← D.phase_add _ huv (hxv.add hyu),
      ← D.phase_add _ ((hx.rename _).mul_right _) ((hv.add (hy.rename _).neg).mul_left _)]
    congr 2
    ring
  rotate_right
  · intro l
    rw [map_mul, map_neg, image_var, image_var, map_mul, map_neg, rescale_X, rescale_X,
      ← smul_neg, smul_mul_smul_comm, pow_add]
    rfl
  all_goals
    intro l
    rw [map_mul, image_rename, image_var, map_mul, rescale_factors_rename, rescale_X,
      mul_smul_comm]
    rfl
section
variable [Fact p.Prime] [Finite L] [Bose.Law] {D w a b} {T : Bose R L X} {A J B : Pair}
  (hx : x.Vanishes) (hy : y.Vanishes)
  (hA : T.Taps x ⟨A.site, A.b + a * D.beta⟩)
  (hJ : T.Taps x ⟨J.site, J.b + a * D.beta⟩)
  (hB : T.Taps y ⟨B.site, B.b + b * D.beta⟩)
include hx hy hA hJ hB
private lemma press_separated {P : Pricing R K} {t : ℝ} (ht : 0 < t) (hm : P.map = D.φ)
    (hs : Real.log (P.v D.s) * t ≤ D.beta) :
    (T.paired A J B).press P t (D.pairedWeight (w * D.phase (a + b) (x * y))) =
      (T.paired A J B).press P t (D.separated w a b x y) := by
  have ha := pow_ne_zero a D.s_ne_zero
  have hb := pow_ne_zero b D.s_ne_zero
  have h {z : Signal R L X} {n : ℕ} {C : Pair} (hz : T.Taps z ⟨C.site, C.b + n * D.beta⟩) :
      T.Taps (-z) (P.adjust t (D.s ^ n) C) := by
    unfold Pricing.adjust
    rw [map_pow, Real.log_pow, mul_assoc]
    exact hz.neg.lower (add_le_add_right (mul_le_mul_of_nonneg_left hs n.cast_nonneg) _)
  conv_lhs =>
    rw [← press_rescale P ht.ne' ha hb,
      ← press_shift P (z := offset x y) ht (h hA) (h hJ) (h hB) (offset_vanishes hx hy)]
  rw [hm, D.conjugate w a b hx hy, press_rescale P ht.ne' ha hb]
lemma balanced_of_separated (h : D.Balanced (T.paired A J B) (D.separated w a b x y)) :
    D.Balanced (T.paired A J B) (D.pairedWeight (w * D.phase (a + b) (x * y))) := by
  refine Rel.mono h (fun _ _ _ ha => ?_) (fun _ _ _ ha => ?_)
  · refine (press_separated hx hy hA hJ hB ha.pos ha.hot_map ?_).le
    rw [ha.hot_s, div_mul_cancel₀ _ ha.pos.ne']
  · refine (press_separated hx hy hA hJ hB ha.pos ha.cold_map ?_).ge
    rw [ha.cold, zero_mul]
    exact D.beta_pos.le
end
end LocalData
end OAI.NumberTheory.ExtendedRiemannHypothesis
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

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Presentation ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
open OAI.NumberTheory.Transcendence.Tensor
public def Word.congr {D D' : Type*} [AddCommMonoid D] [AddCommMonoid D']
    (g : D ≃+ D') (n : ℕ) (d : D) : Word n d ≃ Word n (g d) where
  toFun w := ⟨fun i => g (w i), by rw [← map_sum, w.sum_eq]⟩
  invFun w := ⟨fun i => g.symm (w i), by rw [← map_sum, w.sum_eq, g.symm_apply_apply]⟩
  left_inv _ := Word.ext fun _ => g.symm_apply_apply _
  right_inv _ := Word.ext fun _ => g.apply_symm_apply _
variable {K L X I L' Y J : Type} [Field K] [Finite X] [Finite I] [Finite Y] [Finite J]
    [Finite L] [Finite L'] {v : AbsoluteValue K ℝ} (p : PlanePrice v)
    (a : Graded K L X I) (b : Graded K L' Y J)
theorem pressure_eq_of_cost_eq
    (g : Deg X I ≃ Deg Y J)
    (hc : ∀ n d, a.cost p n d = b.cost p n (g d))
    (hs : ∀ d, a.score d = b.score (g d)) :
    a.pressure p = b.pressure p := by
  simp only [pressure, ne_eq, ← a.cost_eq_bot p, ← b.cost_eq_bot p, rate, hc, hs]
  exact iSup_congr fun _ => iSup_congr fun _ => by rw [← g.iSup_comp]
theorem pressure_reindex
    (f : L ≃ L') (g : Deg X I ≃+ Deg Y J)
    (hl : a.label.center = b.label.center.comap f)
    (hg : a.degreeView = b.degreeView.comap g)
    (hcoeff : ∀ l d, a.coeff l d = b.coeff (f l) (g d))
    (hscore : ∀ d, a.score d = b.score (g d)) :
    a.pressure p = b.pressure p := by
  refine pressure_eq_of_cost_eq p a b g.toEquiv (fun n d => ?_) hscore
  refine p.cost_equiv (.prodCongr (.piCongrRight fun _ => f) (Word.congr g n d)) ?_ ?_
  · rw [sectorView, sectorView, hl, hg]
    rfl
  · intro x
    simp only [sector, hcoeff]
    rfl
theorem pressure_label (B : View Plane L) (h : B.center ≤ a.label.center) :
    ({ a with label := B }).pressure p ≤ a.pressure p := by
  exact pressure_le_of_cost_le rfl fun n _ _ =>
    p.cost_mono (View.prod_mono (View.pow_mono h n) le_rfl) _
theorem pressure_face
    (w : Deg X I →+ ℝ) (hw : ∀ l d, a.coeff l d ≠ 0 → 0 ≤ w d) :
    ({ a with coeff := fun l d => if w d = 0 then a.coeff l d else 0 }).pressure p
      ≤ a.pressure p := by
  let b := { a with coeff := fun l d => if w d = 0 then a.coeff l d else 0 }
  refine pressure_le_of_cost_le (a := b) rfl (fun n _ d => ?_)
  have hs : b.sector n d = if w d = 0 then a.sector n d else 0 := by
    funext x
    simp only [sector, b, Finset.prod_ite_zero, ite_apply, Pi.zero_apply]
    by_cases h : ∏ i, a.coeff (x.1 i) (x.2 i) = 0
    · simp [h]
    have := Finset.sum_eq_zero_iff_of_nonneg (fun i hi =>
      hw _ _ (Finset.prod_ne_zero_iff.mp h i hi))
    rw [← map_sum, x.2.sum_eq] at this
    split
    · rename_i h
      rw [if_pos (this.mpr h)]
    · rename_i h
      rw [if_neg (mt this.mp h)]
  rw [cost, cost, hs]
  split
  · exact le_rfl
  · rw [p.cost_zero]
    exact bot_le
theorem cost_finite [Subsingleton (Deg X I)] (n : ℕ) (d : Deg X I) :
    a.cost p n d = n • p.cost a.label.center (fun l => a.coeff l 0) := by
  let : Unique (Word n d) :=
    ⟨⟨⟨fun _ => 0, Subsingleton.elim ..⟩⟩, fun _ => Word.ext fun _ => Subsingleton.elim ..⟩
  rw [← p.cost_tpow]
  refine p.cost_equiv (.prodUnique _ _) ?_ ?_
  · apply View.ext; intro s x y
    exact ⟨fun h => ⟨h, fun i => by rw [Subsingleton.elim x.2 y.2]; exact View.refl ..⟩,
      fun h => h.1⟩
  · intro x
    exact Finset.prod_congr rfl fun i _ => congrArg _ (Subsingleton.elim ..)
theorem pressure_finite [Subsingleton (Deg X I)] (h : a.coeff ≠ 0) :
    a.pressure p = ((p.cost a.label.center (fun l => a.coeff l 0)).unbotD 0 : ℝ) := by
  cases hc : p.cost a.label.center (fun l => a.coeff l 0) with
  | bot =>
    have hz := (p.cost_eq_bot_of_separates (View.separates_center _)).mp hc
    exfalso
    apply h
    funext l d
    rw [Subsingleton.elim d 0]
    exact congrFun hz l
  | coe x =>
    rw [WithBot.unbotD_coe]
    apply le_antisymm
    · refine pressure_le _ fun n hn d _ => ?_
      rw [Subsingleton.elim d 0, rate, cost_finite, hc, ← WithBot.coe_nsmul,
        WithBot.unbotD_coe, nsmul_eq_mul, map_zero, add_zero, mul_div_cancel_left₀]
      exact_mod_cast hn.ne'
    · apply a.le_pressure p Nat.zero_lt_one (d := 0)
      simp [cost_finite, hc]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Diagonal ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
open OAI.NumberTheory.Transcendence.Tensor
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (p : PlanePrice v)
theorem cost_diag {X Y : Type} [Finite X] [Finite Y] {V : View Plane X} {W : View Plane Y}
    (f : X → Y) (hf : W.comap f ≤ V) (hW : W.Separates)
    (T : X → K) (U : Y → K) :
    p.cost V (fun x => T x * U (f x)) ≤ p.cost V T + p.cost W U := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  let R := (⊥ : Subring K)
  let D (z : X × Y) : R := if f z.1 = z.2 then 1 else 0
  have hp : (V.prod W).Pure D :=
    View.pure_eq hW (fun _ _ _ h => hf h.1) le_sup_right
  have he : (fun x => T x * U (f x)) = View.push Prod.fst (fun z => tmul T U z * D z) := by
    funext x
    rw [View.push_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp [D, tmul, apply_ite (fun x : R => (x : K))]
  rw [← p.cost_tmul, he]
  exact le_trans (p.cost_push _ _ le_sup_left) (p.cost_mul p.toFlexPrice.integral_bot _ hp)
private theorem cost_pure {X : Type} [Finite X] {L : Layout Plane X} {T : X → K}
    (hp : L.view.Pure T)
    (r : ℝ) (hv : ∀ x, T x ≠ 0 → Real.log (v (T x)) ≤ r) :
    p.cost L.view T ≤ ↑r := by
  classical
  rcases isEmpty_or_nonempty X with h | h
  · rw [Subsingleton.elim T 0, p.cost_zero]
    exact bot_le
  let := Fintype.ofFinite X
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image _ (fun x => v (T x)) Finset.univ_nonempty
  rw [p.cost_view, p.val_pure hp x (fun y => hx y (Finset.mem_univ y)), logBot]
  split
  · exact bot_le
  · rename_i h
    exact WithBot.coe_le_coe.mpr (hv x (mt v.eq_zero.mpr h))
variable {L X I Y J : Type} [Finite L] [Finite X] [Finite I] [Finite Y] [Finite J]
theorem pressure_diagonal
    (a : Graded K L X I) (b : Graded K L Y J)
    (r : Deg Y J ≃+ Deg X I)
    (u : Deg X I → K)
    (hu : a.degreeView.Pure u)
    (hr : b.degreeView = a.degreeView.comap r)
    (hl : b.label.center ≤ a.label.center)
    (hcoeff : ∀ l e, b.coeff l e = a.coeff l (r e) * u (r e))
    {η : ℝ}
    (hscore : ∀ e, u (r e) ≠ 0 →
      b.score e + Real.log (v (u (r e))) ≤ a.score (r e) + η) :
    b.pressure p ≤ a.pressure p + η := by
  refine pressure_le _ (fun n hn e hb => ?_)
  let E := Equiv.prodCongr (Equiv.refl (Fin n → L)) (Word.congr r n e)
  let T := a.sector n (r e) ∘ E
  let U (w : Word n e) := ∏ i, u (r (w i))
  have ht : p.cost (b.sectorView n e) T ≤ a.cost p n (r e) := by
    rw [cost, ← p.cost_comap_equiv _ E]
    refine p.cost_mono ?_ _
    unfold sectorView
    rw [hr]
    exact fun _ _ _ h => ⟨fun i => hl (h.1 i), h.2⟩
  have hu' : p.cost (b.wordLayout n e).view U ≤ ↑(a.score (r e) + n * η - b.score e) := by
    apply cost_pure
    · rw [b.view_wordLayout, hr]
      exact View.pure_prod (fun i _ =>
        hu.pull (f := fun w : Word n e => r (w i)) (fun _ _ _ h => h i))
    · intro w hw
      have hne := Finset.prod_ne_zero_iff.mp hw
      have hs := Finset.sum_le_sum (fun i hi => hscore (w i) (hne i hi))
      unfold U
      rw [le_sub_iff_add_le', map_prod,
        Real.log_prod (fun i hi => v.eq_zero.not.mpr (hne i hi))]
      simpa only [Finset.sum_add_distrib, ← map_sum, w.sum_eq, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] using hs
  have hc : b.cost p n e ≤ a.cost p n (r e) + ↑(a.score (r e) + n * η - b.score e) := by
    have he : b.sector n e = fun x => T x * U x.2 := by
      funext x
      simp only [sector, hcoeff, Finset.prod_mul_distrib]
      rfl
    rw [cost, he]
    refine le_trans ?_ (add_le_add ht hu')
    exact cost_diag p Prod.snd (by rw [b.sectorView_eq]; exact le_sup_right)
      (Layout.separates_view _) T U
  rw [b.cost_eq p hn hb] at hc
  rw [← EReal.sub_le_iff_le_add (by simp) (by simp), ← EReal.coe_sub]
  apply a.le_pressure p hn (d := r e)
  refine (WithBot.add_le_add_iff_right WithBot.coe_ne_bot).mp (le_trans ?_ hc)
  rw [← WithBot.coe_add, WithBot.coe_le_coe]
  exact le_of_eq (by ring)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Good ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
variable {R K L X Y : Type} [CommRing R] [Field K] {p : ℕ}
  {D : LocalData R K p} {T : Bose R L X} {U : Bose R L Y} {w v : BoseWeight K L X}
lemma Integral.one : D.Integral (1 : BoseWeight K L X) :=
  fun {_ _ _} _ _ => IntegralSeries.one
lemma Integral.mul (hw : D.Integral w) (hv : D.Integral v) : D.Integral (w * v) :=
  fun {_ P _} ha l => (hw ha l).mul P.price.ultra (hv ha l)
variable [Finite X]
lemma Integral.rename (hw : D.Integral w) (e : X → Y) : D.Integral (BoseWeight.rename e w) :=
  fun {_ P _} ha l => (hw ha l).rename P.price.ultra e
variable [Finite L]
lemma Admissible.pressure_le {t P H} (ha : D.Admissible t P H)
    {I : Type} [Finite I] (a : Graded K L X I)
    (hi : ∀ l d, P.v (a.coeff l d) ≤ 1) :
    a.pressure P.price ≤ a.pressure H.price := by
  refine Graded.pressure_le_of_cost_le rfl fun n _ d => ha.bound _ fun i => ?_
  by_cases h : i ∈ Set.range (a.sectorView n d).encode
  · obtain ⟨j, rfl⟩ := h
    rw [(a.sectorView_separates n d).expand_encode, Graded.sector, map_prod]
    exact Finset.prod_le_one (fun _ _ => P.v.nonneg _) (fun _ _ => hi _ _)
  · rw [View.expand_of_notMem _ _ h, map_zero]
    exact zero_le_one
lemma Admissible.press_le {t P H} (ha : D.Admissible t P H) (T : Bose R L X)
    (hi : ∀ l, IntegralSeries P.v (w l)) :
    T.press P t w ≤ T.press H t w := by
  have he : T.press H t w = ((T.map P.map).graded t w).pressure H.price :=
    congrArg (fun φ => ((T.map φ).graded t w).pressure H.price)
      (ha.cold_map.trans ha.hot_map.symm)
  rw [he]
  refine ha.pressure_le _ fun l d => ?_
  erw [Bose.graded_coeff, Bose.powers_map, Signal.map_apply, Bose.coe_map]
  refine (hi l).mul P.price.ultra ?_ d.1
  intro i
  rw [MvPowerSeries.coeff_map]
  exact P.integral _
lemma Integral.balanced (hw : D.Integral w) (T : Bose R L X) : D.Balanced T w :=
  Rel.of_le fun _ _ _ ha => ha.press_le T (hw ha)
lemma Integral.good (hw : D.Integral w) (T : Bose R L X) : D.Good T w := by
  intro Y _ U e _ v hv
  exact ((hw.rename e).mul hv).balanced U
namespace Good
lemma one : D.Good T 1 := Integral.one.good _
lemma balanced (h : D.Good T w) : D.Balanced T w := by
  simpa using h (.refl T) Integral.one
lemma rename [Finite Y] {e : X → Y} (h : D.Good T w) (he : T.Embeds U e) :
    D.Good U (BoseWeight.rename e w) := by
  intro Z _ V e' he' v hv
  rw [BoseWeight.rename_rename]
  exact h (he.trans he') hv
lemma mul (h : D.Good T w) (hi : D.Integral v) : D.Good T (w * v) := by
  intro Y _ U e he u hu
  rw [map_mul, mul_assoc]
  exact h he ((hi.rename e).mul hu)
lemma mul_prod {ι : Type*} {s : Finset ι} {z : ι → BoseWeight K L X} (h : D.Good T w)
    (hi : ∀ i ∈ s, ∀ v, D.Good T v → D.Good T (v * z i)) :
    D.Good T (w * ∏ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simpa
  | @insert _ _ ha ih =>
    rw [Finset.prod_insert ha, ← mul_assoc]
    rw [Finset.forall_mem_insert] at hi
    exact ih (hi.1 w h) hi.2
end Good
end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.TagPressure ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Bose Pressure.Exchange
variable {R K L X Y ι : Type} [CommRing R] [Field K] {p : ℕ}
private lemma Bose.Embeds.eligible
    {T : Bose R L X} {U : Bose R L Y} {f : X → Y}
    (h : T.Embeds U f) {z : Signal R L X} {F : SimpleMask}
    {n : ℕ} (he : T.Eligible p z F n) :
    U.Eligible p (Signal.rename f z) F n := by
  obtain ⟨l, δ, ht, hδ, hg⟩ := he.gap
  exact ⟨h.read he.read, he.neg, he.small, l, δ, h.tag ht, hδ, hg⟩
namespace LocalData
section
variable (D : LocalData R K p) (T : Bose R L X) (F : SimpleMask) (n : ℕ)
private def swapped : Bose R L (X ⊕ Unit) :=
  T.phaseSide (D.loweredDual n F.head) (fun y => D.loweredDual n (F.row y))
private lemma embeds_swapped : T.Embeds (D.swapped T F n) Sum.inl :=
  (T.embeds_addRows _).trans (embeds_addTaps ..)
private lemma tapped_swapped :
    ∃ g, (D.swapped T F n).Tapped (Signal.var (.inr ())) g ∧
      ∀ x, n * D.beta - g (-x) ≤ F.profile x := by
  let a (y : Option F.Y) := D.loweredDual n (y.elim F.head F.row)
  refine ⟨finSup (fun y => (a y).pl), Tapped.finSup ?_, fun x => ?_⟩
  · intro y
    apply Taps.tapped
    cases y with
    | none => exact Taps.row (T := D.swapped T F n) (.inr ())
    | some y => exact taps_addTaps _ _ _ y
  · have h (y : Option F.Y) :
        n * D.beta - y.elim F.head F.row x ≤ finSup (fun y => (a y).pl) (-x) :=
      (D.loweredDual_neg n (y.elim F.head F.row) x).symm.le.trans
        (le_finSup (fun y => (a y).pl) y (-x))
    rw [F.le_profile]
    exact ⟨sub_le_comm.mp (h none), fun y => sub_le_comm.mp (h (some y))⟩
private lemma good_swapped [PhaseLaw] [Fact p.Prime] [CharZero K] [Finite X] [Finite L]
    {z : Signal R L X} (he : T.Eligible p z F n)
    {w : BoseWeight K L X} (hw : D.Good T w) :
    D.Good (D.swapped T F n) (D.phaseWeight n z w) := by
  obtain ⟨l, δ, ht, hδ, hgap⟩ := he.gap
  obtain ⟨g, hu, hg⟩ := D.tapped_swapped T F n
  have emb := D.embeds_swapped T F n
  refine PhaseLaw.phase (hw.rename emb) (emb.tag ht) he.small hu
    (Signal.Vanishes.var _) ⟨δ, hδ, fun x => ?_⟩
  linear_combination hg x + hgap x
end
variable [Finite X] [Finite L] [Finite ι]
section reorder
variable (T : Bose R L X) (w : BoseWeight K L X) (M : ι → Mask) (z : ι → Signal R L X)
    (P : Pricing R K) (t : ℝ)
private def familyPress : EReal :=
  (T.masks M z).press P t (BoseWeight.rename Sum.inl w)
variable [Bose.Law] {t} (ht : 0 < t)
include ht
private lemma peel (i : ι) (a : Pair) (ha : ∀ j, (M i).head j = a)
    (he : ∀ y, IsEmpty ((M i).J y)) :
    familyPress T w M z P t =
      ((T.masks (fun k : {k // k ≠ i} => M k) (fun k => z k)).maskSide a
        (M i).row (Signal.rename Sum.inl (z i))).press P t
        (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) := by
  rw [familyPress, T.press_masks_split P ht w M z i]
  apply (Law.at_scale P ht).press_yoneda_id
  intro Y _ V f _
  rw [mask, maskSide, addTaps_embeds_iff, addTap_embeds_iff]
  simp [Mask.Tap, Sum.forall, Mask.tapSig, Mask.tapLoc, ha]
  exact fun _ _ b => (he b.1).elim b.2
private lemma press_swap_comm [CharZero K] (D : LocalData R K p)
    (F : SimpleMask) (n : ℕ) (x : Signal R L X) :
    (D.swapped (T.masks M z) F n).press P t
      (D.phaseWeight n (Signal.rename Sum.inl x) (BoseWeight.rename Sum.inl w)) =
    familyPress (D.swapped T F n) (D.phaseWeight n x w) M
      (fun i => Signal.rename Sum.inl (z i)) P t := by
  let e := swapRight X (Σ i, (M i).Y) Unit
  unfold familyPress
  refine (Law.at_scale P ht).press_yoneda e ?_ ?_
  · simp only [phaseWeight, map_mul, BoseWeight.rename_rename,
      D.rename_phase n ((Signal.Vanishes.var _).mul_left _),
      Signal.rename_var, Signal.rename_rename]
    rfl
  · intro Z _ V f hf
    have h := hf.comp e.injective
    unfold swapped phaseSide
    rw [addTaps_embeds_iff, addRows_embeds_iff h,
      masks_embeds_iff (h.comp Sum.inl_injective), masks_embeds_iff hf,
      addTaps_embeds_iff, addRows_embeds_iff (hf.comp Sum.inl_injective)]
    simp only [Signal.rename_rename, Signal.rename_var, and_assoc]
    exact and_congr_right' (and_comm.trans and_assoc)
end reorder
variable [Fact p.Prime] [CharZero K] [Mask.Law]
section step
variable (D : LocalData R K p)
    (T : Bose R L X) (w : BoseWeight K L X)
    (z : ι → Signal R L X) (F : ι → SimpleMask) (n : ι → ℕ) (i : ι)
private lemma step_hot (he : T.Eligible p (z i) (F i) (n i)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in Filter.atTop, ∀ P H, D.Admissible t P H →
      familyPress T w (fun k => (F k).mask) z P t ≤
      familyPress (D.swapped T (F i) (n i)) (D.phaseWeight (n i) (z i) w)
        (fun k : {k // k ≠ i} => (F k).mask)
        (fun k => Signal.rename Sum.inl (z k)) P t + ε := by
  intro ε hε
  have emb := T.embeds_masks (fun k : {k // k ≠ i} => (F k).mask) (fun k => z k)
  have hx := D.exchange_hot (F i).head _ (n i) (emb.read he.read) he.neg (F i).head_lt
    (BoseWeight.rename Sum.inl w) ε hε
  filter_upwards [hx] with t ht P H ha
  rw [peel _ _ _ _ _ ha.pos i (F i).head (fun _ => rfl) (fun _ => inferInstanceAs (IsEmpty Empty)),
    ← press_swap_comm _ _ _ _ _ ha.pos]
  exact ht P H ha
private lemma step_cold {t : ℝ} {P H : Pricing R K} (ha : D.Admissible t P H) :
    familyPress T w (fun k => D.lower (F k) (n k)) z H t =
      familyPress (D.swapped T (F i) (n i)) (D.phaseWeight (n i) (z i) w)
        (fun k : {k // k ≠ i} => D.lower (F k) (n k))
        (fun k => Signal.rename Sum.inl (z k)) H t := by
  let a := (D.lower (F i) (n i)).head ()
  rw [peel _ _ _ _ _ ha.pos i a (fun _ => rfl) (fun _ => inferInstanceAs (IsEmpty Empty)),
    ← press_swap_comm _ _ _ _ _ ha.pos]
  exact exchange_cold ha _ a _ (n i) _ _
end step
variable [PhaseLaw] {D : LocalData R K p} {T : Bose R L X} {w : BoseWeight K L X}
private lemma raw (hw : D.Good T w)
    (z : ι → Signal R L X) (F : ι → SimpleMask) (n : ι → ℕ)
    (he : ∀ i, T.Eligible p (z i) (F i) (n i)) :
    D.Rel (familyPress T w (fun i => (F i).mask) z)
      (familyPress T w (fun i => D.lower (F i) (n i)) z) := by
  induction hc : Nat.card ι using Nat.strong_induction_on generalizing ι X with
  | h c ih =>
    cases isEmpty_or_nonempty ι with
    | inl _ =>
      exact Rel.mono hw.balanced
        (fun _ _ _ ha => (T.press_masks_empty _ ha.pos w _ _).le)
        (fun _ _ _ ha => (T.press_masks_empty _ ha.pos w _ _).ge)
    | inr h =>
      obtain ⟨i⟩ := h
      have hw' := D.good_swapped T (F i) (n i) (he i) hw
      have emb := D.embeds_swapped T (F i) (n i)
      have hlt : Nat.card {k // k ≠ i} < c := by
        rw [← hc]
        exact Finite.card_subtype_lt fun h => h rfl
      have hnext := ih _ hlt hw' (fun k : {k // k ≠ i} => Signal.rename Sum.inl (z k))
        (fun k => F k) (fun k => n k) (fun k => emb.eligible (he k)) rfl
      exact (hnext.trans_left (D.step_hot T w z F n i (he i))).mono
        (fun _ _ _ _ => le_rfl)
        (fun _ _ _ ha => (D.step_cold T w z F n i ha).ge)
theorem tagPressure (hw : D.Good T w)
    (z : ι → Signal R L X) (F : ι → SimpleMask) (n : ι → ℕ)
    (he : ∀ i, T.Eligible p (z i) (F i) (n i)) :
    D.Rel (fun P t => T.normPress P t (fun i => (F i).mask) z w)
      (fun H t => T.normPress H t (fun i => D.lower (F i) (n i)) z w) := by
  have hd (i : ι) (t : ℝ) : (D.lower (F i) (n i)).dummy t = (F i).mask.dummy t := by
    simp [lower, Mask.dummy]
  simp only [normPress, hd]
  exact (raw hw z F n he).sub (fun t => ∑ᶠ i, (F i).mask.dummy t)
end LocalData
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Envelope ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
open Bose Pressure.Exchange
section
variable {R K L X Y ι : Type} [CommRing R] [Field K] {p : ℕ}
    {D : LocalData R K p} {T : Bose R L X}
private lemma TagCover.rename {U : Bose R L Y} {e : X → Y}
    {z : Signal R L X} {f g : PL} (h : D.TagCover T z f g)
    (he : T.Embeds U e) :
    D.TagCover U (Signal.rename e z) f g := by
  obtain ⟨α, hf, n, l, δ, ht, hc⟩ := h
  exact ⟨α, hf, n, l, δ, fun a => ⟨(ht a).1, he.tag (ht a).2.1, (ht a).2.2⟩, hc⟩
variable [Fact p.Prime] [CharZero K] [Finite X] [Finite L] [Finite ι]
    [Mask.Law] [PhaseLaw]
private lemma relative_to_base
    (plus : ι → Mask) (z : ι → Signal R L X) (g : ι → PL)
    (hr : ∀ i, T.Read (z i) (0 ⊔ g i))
    (h0 : ∀ i, (plus i).profile 0 < 0)
    (hc : ∀ i, D.TagCover T (z i) (plus i).profile (g i)) :
    D.Rel (fun P t => T.normPress P t plus z) (fun H t => T.press H t) := by
  choose α hα F n he hl hu using fun i =>
    (hc i).exists_eligible ((hr i).mono le_sup_left) (h0 i)
  let M (j : Σ i, α i) := (F j.1 j.2).mask
  let y (j : Σ i, α i) := z j.1
  have hex := tagPressure (D := D) (T := T) Good.one y
    (fun j => F j.1 j.2) (fun j => n j.1 j.2) (fun j => he _ _)
  refine hex.mono (fun t P H ha => ?_) (fun t P H ha => ?_)
  ·
    refine T.normPress_le_of_read P ha.pos _ plus z M y (fun i => ?_)
    let f (o : Option (α i)) :=
      o.elim (0 ⊔ g i) (fun j => (F i j).profile)
    refine ⟨finSup f, Read.finSup ?_, ?_, fun x => ?_⟩
    · rintro (_ | j)
      · exact (T.embeds_masks M y).read (hr i)
      · exact T.read_masks M y ⟨i, j⟩
    · exact (h0 i).trans_le ((le_max_left _ _).trans (le_finSup f none 0))
    · rcases le_or_gt ((plus i).profile x) (max 0 (g i x)) with h | h
      · exact h.trans (le_finSup f none x)
      · obtain ⟨j, hj⟩ := hu i x h
        exact hj.trans (le_finSup f (some j) x)
  ·
    apply T.normPress_le_base_of_read H ha.pos
    rintro ⟨i, j⟩
    exact ⟨_, hr i, ((he i j).lower_neg D).trans_le (le_max_left ..), hl i j⟩
end
theorem envelopeLaw [Mask.Law] [PhaseLaw] : EnvelopeLaw where
  compare D T plus minus z hz h0 hc := by
    have emb := T.embeds_masks minus z
    have hr (i) : (T.masks minus z).Read (Signal.rename Sum.inl (z i))
        (0 ⊔ (minus i).profile) :=
      .sup (emb.read (by simpa using Read.tap (hz i))) (T.read_masks minus z i)
    have h := relative_to_base plus _ _ hr h0 (fun i => (hc i).rename emb)
    refine (h.sub (fun t => ∑ᶠ i, (minus i).dummy t)).mono ?_ ?_
    · intro t P H ha
      rw [EReal.le_sub_iff_add_le (by simp) (by simp)]
      simpa only [map_one] using T.normPress_add_le P ha.pos 1 plus z minus z
    · intro t P H ha
      rw [normPress, map_one]
end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Valid ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
variable {R K L X Y : Type} [CommRing R] [Field K] {p : ℕ}
  {T : Bose R L X} {U : Bose R L Y} {e : X → Y}
  {D : LocalData R K p} {x y z η : Signal R L X} {f g : PL} {n : ℕ}
public def Test (D : LocalData R K p) (T : Bose R L X) (n : ℕ) (f : PL)
    (η : Signal R L X) : Prop :=
  η.Vanishes ∧ ∃ g, T.Tapped η g ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ P, n * D.beta + δ ≤ f P + g (-P)
namespace Test
lemma mono (h : D.Test T n f η) (hle : f ≤ g) : D.Test T n g η := by
  obtain ⟨h0, _, ht, _, hδ, h⟩ := h
  exact ⟨h0, _, ht, _, hδ, fun P => (h P).trans (add_le_add_left (hle P) _)⟩
lemma rename (h : D.Test T n f η) (he : T.Embeds U e) :
    D.Test U n f (Signal.rename e η) := by
  obtain ⟨h0, _, ht, h⟩ := h
  exact ⟨h0.rename _, _, he.tapped ht, h⟩
lemma smul (h : D.Test T n f η) (r : R) : D.Test T n f (r • η) := by
  obtain ⟨h0, _, ht, h⟩ := h
  exact ⟨h0.smul _, _, ht.smul _, h⟩
lemma of_pair {a : Pair} (h : D.Test T n a.pl η) :
    ∃ b, n * D.beta < a.b + b ∧ T.Taps η ⟨a.site, b⟩ := by
  obtain ⟨_, _, ht, δ, hδ, h⟩ := h
  refine ⟨n * D.beta + δ - a.b, by linarith, ht.2 _ fun P => ?_⟩
  specialize h (-P)
  rw [Pair.pl_apply, Pair.apply_def, inner_neg_right, neg_neg] at h
  rw [Pair.pl_apply, Pair.mk_apply]
  linarith
lemma of_const {c : ℝ} (h : D.Test T n (.const c) η) :
    ∃ d, n * D.beta < c + d ∧ T.Taps η ⟨0, d⟩ := by
  have h' : D.Test T n (Pair.mk 0 c).pl η := h.mono fun _ => by simp
  exact h'.of_pair
lemma mk_const {c d : ℝ} (h0 : η.Vanishes) (ht : T.Taps η ⟨0, d⟩)
    (h : n * D.beta < c + d) : D.Test T n (.const c) η :=
  ⟨h0, _, ht.tapped, _, sub_pos.mpr h, by simp⟩
lemma frob [hp : Fact p.Prime] (h : D.Test T 1 f η)
    (hfg : ∀ P, p * f P ≤ g (p • P)) : D.Test T p g (η ^ p) := by
  obtain ⟨h0, _, ht, δ, hδ, h⟩ := h
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  refine ⟨h0.pow hp.out.ne_zero, _, ht.pow hp.out.pos, _, mul_pos hp' hδ, fun P => ?_⟩
  specialize hfg ((p : ℝ)⁻¹ • P)
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ hp'.ne'] at hfg
  specialize h ((p : ℝ)⁻¹ • P)
  rw [Nat.cast_one, one_mul] at h
  rw [PL.rescale_apply, smul_neg, div_inv_eq_mul]
  linarith only [hfg, mul_le_mul_of_nonneg_left h hp'.le]
end Test
variable [CharZero K] [Finite L]
public def Valid (D : LocalData R K p) (T : Bose R L X) (n : ℕ)
    (x : Signal R L X) (f : PL) : Prop :=
  ∀ ⦃Y : Type⦄ [Finite Y] ⦃U : Bose R L Y⦄ ⦃e : X → Y⦄, T.Embeds U e →
    ∀ ⦃η⦄, D.Test U n f η →
      ∀ ⦃w⦄, D.Good U w →
        D.Balanced U (w * D.phase n (Signal.rename e x * η))
namespace Valid
lemma rename (hx : D.Valid T n x f) (he : T.Embeds U e) :
    D.Valid U n (Signal.rename e x) f := by
  intro _ _ _ _ he' _ h _ hw
  rw [Signal.rename_rename]
  exact hx (he.trans he') h hw
lemma good [Finite X] (hx : D.Valid T n x f) (hη : D.Test T n f η)
    {w : BoseWeight K L X} (hw : D.Good T w) :
    D.Good T (w * D.phase n (x * η)) := by
  intro _ _ _ _ he _ hi
  rw [map_mul, D.rename_phase n (hη.1.mul_left x), map_mul, mul_right_comm]
  exact hx he (hη.rename he) ((hw.rename he).mul hi)
lemma mono (hx : D.Valid T n x f) (hle : g ≤ f) : D.Valid T n x g := by
  intro _ _ _ _ he _ hη _ hw
  exact hx he (hη.mono hle) hw
lemma smul (hx : D.Valid T n x f) (r : R) : D.Valid T n (r • x) f := by
  intro _ _ _ _ he _ hη _ hw
  rw [map_smul, smul_mul_assoc, ← mul_smul_comm]
  exact hx he (hη.smul r) hw
lemma add (hx : D.Valid T n x f) (hy : D.Valid T n y g) :
    D.Valid T n (x + y) (f ⊓ g) := by
  intro _ _ _ _ he _ hη _ hw
  rw [map_add, add_mul, D.phase_add n (hη.1.mul_left _) (hη.1.mul_left _), ← mul_assoc]
  exact hy he (hη.mono inf_le_right) ((hx.rename he).good (hη.mono inf_le_left) hw)
lemma mul {c : ℝ} (hx : D.Valid T n x (.const c)) (hy : T.Taps y 0) :
    D.Valid T n (x * y) (.const c) := by
  intro _ _ _ _ he _ hη _ hw
  obtain ⟨d, hd, ht⟩ := hη.of_const
  rw [map_mul, mul_assoc]
  refine hx he (.mk_const (hη.1.mul_left _) ?_ hd) hw
  simpa using Bose.Taps.mul (a := 0) (he.taps hy) ht
variable [Fact p.Prime]
lemma bottom : D.Valid T 0 x f := by
  intro _ _ _ _ _ _ hη _ hw
  exact (hw.mul (D.integral_phase_unscaled (hη.1.mul_left _))).balanced
lemma dvd (hx : (p : Signal R L X) ∣ x) (hn : n ≤ p) : D.Valid T n x f := by
  intro _ _ _ e _ η hη _ hw
  refine (hw.mul (D.integral_phase_divisible hn (hη.1.mul_left _) ?_)).balanced
  apply dvd_mul_of_dvd_left _ η
  simpa using map_dvd (Signal.rename e) hx
lemma frob (hz : D.Valid T p z g) (hd : (p : Signal R L X) ∣ x ^ p - z)
    (hfg : ∀ P, p * f P ≤ g (p • P)) : D.Valid T 1 x f := by
  have hx : D.Valid T p (x ^ p) g := by
    rw [← sub_add_cancel (x ^ p) z]
    exact ((dvd hd le_rfl).add hz).mono (le_inf le_rfl le_rfl)
  intro _ _ _ e he _ hη w hw
  have h0 := hη.1.mul_left (Signal.rename e x)
  have h := hx he (hη.frob hfg) (hw.mul (D.integral_phase_frob h0))
  rw [map_pow, ← mul_pow, ← mul_assoc w, mul_right_comm, mul_assoc,
    D.phase_mul_neg p (h0.pow (Fact.out : p.Prime).ne_zero), mul_one] at h
  exact h
end Valid
end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Maximum ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
open OAI.NumberTheory.Transcendence.Tensor
private lemma splitting_mask {f g h : PL} {b : ℝ}
    (hgap : ∃ δ : ℝ, 0 < δ ∧ ∀ P, b + δ ≤ (f ⊔ g) P + h (-P)) :
    ∃ M : Mask, (∀ P, M.profile P < h P) ∧
      ∀ c, ∃ k : PL, (k = f ∨ k = g) ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ P, b + δ ≤ k P + M.clause c (-P) := by
  obtain ⟨δ, hδ, hgap⟩ := hgap
  let K : Bool → PL := fun i => cond i g f
  obtain ⟨M, π, hlo, hhi⟩ := Mask.exists_approx
    (fun i => PL.const (b + δ) + (K i).rescale (-1)) (half_pos hδ)
  refine ⟨M, fun P => ?_, fun c => ?_⟩
  · specialize hgap (-P)
    rw [neg_neg, PL.sup_apply] at hgap
    have h₁ := hhi false P
    have h₂ := hhi true P
    simp [K] at h₁ h₂
    rcases max_choice (f (-P)) (g (-P)) with h | h <;> rw [h] at hgap <;> linarith
  · refine ⟨K (π c), by cases π c <;> simp [K], _, half_pos hδ, fun P => ?_⟩
    specialize hlo c (-P)
    simp at hlo
    linarith
variable {R K L X : Type} [CommRing R] [Field K] {p : ℕ} [Finite L]
  {D : LocalData R K p} {T : Bose R L X}
variable [CharZero K] {n : ℕ} {x : Signal R L X} {f g : PL}
lemma Valid.sup [Mask.Law] (hf : D.Valid T n x f) (hg : D.Valid T n x g) :
    D.Valid T n x (f ⊔ g) := by
  intro Y _ U e he η hη w hw
  obtain ⟨h0, _, ht, hgap⟩ := hη
  obtain ⟨M, hM, hs⟩ := splitting_mask hgap
  refine mask_cancel ht.read hM ?_
  let y := M.share Sum.inr (Signal.rename Sum.inl η)
  have hy0 (c) : (y c).Vanishes := by
    cases c with
    | none => exact (h0.rename _).sub (.sum (fun _ _ => .var _))
    | some a => exact .var _
  have hsplit : Signal.rename Sum.inl η = ∑ c, y c := (M.sum_share _ _).symm
  have hU := U.embeds_mask M η
  rw [map_mul, D.rename_phase n (h0.mul_left _), map_mul, Signal.rename_rename, hsplit,
    Finset.mul_sum, D.phase_sum n (fun c _ => (hy0 c).mul_left _)]
  refine Good.balanced ((hw.rename hU).mul_prod fun c _ _ hv => ?_)
  obtain ⟨k, hk, hc⟩ := hs c
  have hk' : D.Valid T n x k := hk.elim (fun e => e.symm ▸ hf) (fun e => e.symm ▸ hg)
  exact (hk'.rename (he.trans hU)).good
    ⟨hy0 c, _, (U.applied_mask M η).tappedShare c, hc⟩ hv
end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Tap ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Graded
variable {R K L X : Type} [Field K]
namespace Bose
open scoped MvPowerSeries.WithPiTopology
private lemma sum_tap [UniformSpace K] [DiscreteUniformity K]
    (T : Bose K L X) (a : Pair) (z : Signal K L X) (f : PowerSeries K)
    (t : ℝ) (w w' : BoseWeight K L X)
    (l : L) (hz : PowerSeries.HasSubst (z l : MvPowerSeries X K))
    (hw : w' l = w l * PowerSeries.subst ↑(z l) f)
    (e : Deg X T.I) :
    HasSum (fun j => ((T.addTap a z).graded t w).coeff l (splitTap.symm (e, j)) *
      PowerSeries.coeff j f)
      ((T.graded t w').coeff l e) := by
  rw [graded_coeff, hw, mul_right_comm,
    ← PowerSeries.coe_substAlgHom hz, PowerSeries.substAlgHom_eq_aeval]
  convert! ((PowerSeries.hasSum_aeval hz.hasEval f).mul_left _).map
    (MvPowerSeries.coeff e.1) (MvPowerSeries.WithPiTopology.continuous_coeff K _) using 1
  funext j
  rw [graded_coeff, splitTap_symm, powers_addTap, Pi.mul_apply, Pi.pow_apply,
    MvPolynomial.coe_mul, MvPolynomial.coe_pow, ← mul_assoc, mul_comm]
  dsimp [Function.comp_apply]
  rw [mul_smul_comm, map_smul, smul_eq_mul]
variable [Finite L] [Finite X]
private lemma tap_contraction [Graded.Law] {v : AbsoluteValue K ℝ} (p : PlanePrice v)
    (T : Bose K L X) (a : Pair) (z : Signal K L X) (f : PowerSeries K)
    (t : ℝ) (w w' : BoseWeight K L X)
    (hz : ∀ l, PowerSeries.HasSubst (z l : MvPowerSeries X K))
    (hw : ∀ l, w' l = w l * PowerSeries.subst ↑(z l) f)
    (hc : ∀ j, Real.log (v (PowerSeries.coeff j f)) ≤ j * a.b / t) :
    (T.graded t w').pressure p ≤ ((T.addTap a z).graded t w).pressure p := by
  let : UniformSpace K := ⊥
  have : DiscreteUniformity K := ⟨rfl⟩
  refine (Graded.Law.press p).contract _ _ splitTap (fun d =>
    PowerSeries.coeff (splitTap d).2 f) ?_ le_rfl ?_ ?_ ?_
  · refine View.Has.pure (s := a.site) (fun _ _ h => ?_)
    exact congrArg (fun j => PowerSeries.coeff j f) (h.2 (.inr ()) rfl)
  · exact fun _ _ _ h => ⟨h.1, fun i => h.2 (.inl i)⟩
  · intro l e
    simp only [AddEquiv.apply_symm_apply]
    exact sum_tap T a z f t w w' l (hz l) (hw l) e
  · intro e j _
    rw [AddEquiv.apply_symm_apply]
    change T.score t e + Real.log (v (PowerSeries.coeff j f)) ≤
      (T.addTap a z).score t (splitTap.symm (e, j))
    rw [score_addTap]
    gcongr
    exact hc _
end Bose
namespace LocalData
variable [CommRing R] [CharZero K] [Finite L] [Bose.Law] {p : ℕ}
  {D : LocalData R K p} {T : Bose R L X}
private lemma insert_le [Finite X] (P : Pricing R K) (hP : P.map = D.φ)
    {t : ℝ} (ht : 0 < t) (n : ℕ) (w : BoseWeight K L X)
    {z : Signal R L X} {a : Pair} (hz : T.Taps z a) (h0 : z.Vanishes)
    (hc : ∀ j, Real.log (P.v (PowerSeries.coeff j (D.exp n))) ≤ j * a.b / t) :
    T.press P t (w * D.phase n z) ≤ T.press P t w := by
  have he : (T.addTap a z).press P t w = T.press P t w :=
    (Bose.Law.at_scale P ht).press_addTaps (fun _ => hz) w
  let r (U : Bose K L X) := (U.graded t w).pressure P.price
  change r ((T.addTap a z).map P.map) = _ at he
  rw [Bose.map_addTap] at he
  rw [← he]
  refine Bose.tap_contraction _ _ _ _ (D.exp n) _ _ _ ?_ ?_ hc
  · rw [hP]
    exact D.hasSubst_image h0
  · intro l
    rw [hP]
    rfl
variable [hp : Fact p.Prime]
private lemma insertion [Finite X] {w : BoseWeight K L X}
    (hw : D.Balanced T w)
    {z : Signal R L X} {a : Pair} (hz : T.Taps z a) (h0 : z.Vanishes)
    {n : ℕ} (ha : n * D.beta ≤ a.b) :
    D.Balanced T (w * D.phase n z) := by
  refine Rel.mono hw (fun t P H h => ?_) (fun t P H h => ?_)
  · refine insert_le _ h.hot_map h.pos _ _ hz h0 (fun j => ?_)
    rw [D.coeff_exp, map_mul, Real.log_mul (P.v.pos (D.coeff_ne_zero j)).ne'
      (P.v.pos (pow_ne_zero _ (pow_ne_zero _ D.s_ne_zero))).ne',
      map_pow, map_pow, Real.log_pow, Real.log_pow, h.hot_s,
      ← mul_div_assoc, ← mul_div_assoc]
    refine (add_le_of_nonpos_left (Real.log_nonpos (P.v.nonneg _) (h.coeff_le_one j))).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)) h.pos.le
  · have hb : 0 ≤ a.b := (mul_nonneg (Nat.cast_nonneg _) D.beta_pos.le).trans ha
    have hc (j : ℕ) (x : K) : Real.log (H.v x) ≤ j * a.b / t := by
      rw [h.cold]; exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hb) h.pos.le
    have h' := insert_le _ h.cold_map h.pos n (w * D.phase n z) hz.neg h0.neg
      (fun j => hc j _)
    rwa [mul_assoc, D.phase_mul_neg _ h0, mul_one] at h'
theorem Valid.tap {x : Signal R L X} {a : Pair} (hx : T.Taps x a) {n : ℕ} :
    D.Valid T n x a.pl := by
  intro _ _ _ _ he _ hη _ hw
  obtain ⟨b, hb, ht⟩ := hη.of_pair
  exact insertion hw.balanced (Bose.Taps.mul (a := a.b) (he.taps hx) ht) (hη.1.mul_left _) hb.le
end LocalData
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Proof ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
variable {R K L X : Type} [CommRing R] [Field K] [CharZero K] [Finite L]
  {p : ℕ} [Fact p.Prime] {D : LocalData R K p} {T : Bose R L X}
  {x y : Signal R L X} {n : ℕ} {f : PL}
namespace Valid
section Paired
variable [Bose.Law] [PairedLaw] {c : ℝ} {C : Pair} {a b : ℕ}
  (hx : D.Valid T a x (.const c)) (hy : D.Valid T b y (.const c))
  (xt : T.Taps x 0) (yt : T.Taps y 0) (hc : 0 < c) (hx0 : x.Vanishes)
  (hC : T.Taps x C) (hCc : c ≤ C.b)
include hx hy xt yt hc hx0 hC hCc
private lemma paired [Finite X] {η : Signal R L X}
    (hη : D.Test T (a + b) (.const c) η) {w} (hw : D.Good T w) :
    D.Balanced T (w * D.phase (a + b) (x * (y * η))) := by
  obtain ⟨d, hd, ht⟩ := hη.of_const
  rw [Nat.cast_add, add_mul] at hd
  let A : Pair := ⟨C.site, C.b - a * D.beta⟩
  let J : Pair := ⟨0, 0 - a * D.beta⟩
  let B : Pair := ⟨0, d - b * D.beta⟩
  have hJ : J.b < A.b := sub_lt_sub_right (lt_of_lt_of_le hc hCc) _
  have hB : -B.b < A.b := by dsimp [A, B]; linarith
  change T.Taps x ⟨0, 0⟩ at xt
  change T.Taps y ⟨0, 0⟩ at yt
  refine PairedLaw.cancel hJ hB (balanced_of_separated hx0 (hη.1.mul_left y) ?_ ?_ ?_ ?_)
  · simpa only [A, sub_add_cancel] using hC
  · simpa only [J, sub_add_cancel] using xt
  · simpa only [B, sub_add_cancel, zero_add] using yt.mul ht
  have he := PairedTranslation.embeds T A J B
  have hv : D.Test (T.paired A J B) a (.const c) (Signal.var (Sum.inr true)) :=
    Test.mk_const (.var _) (Bose.Taps.row (T := T.paired A J B) _) (by linarith)
  have hu : (T.paired A J B).Taps (Signal.var (Sum.inr false)) J :=
    Bose.Taps.tap (T := T.paired A J B) (Sum.inr ())
  have hηu : D.Test (T.paired A J B) b (.const c) ((Signal.rename Sum.inl) η * (Signal.var (Sum.inr false))) :=
    Test.mk_const (.mul_left (.var _) _) ((he.taps ht).mul hu) (by linarith)
  unfold separated
  rw [map_mul, mul_assoc ((Signal.rename Sum.inl) y)]
  refine hy he hηu ((hx.rename he).good hv ?_)
  exact (hw.rename he).mul (D.integral_phase_unscaled (.mul_left (.var _) _))
private lemma mul_add : D.Valid T (a + b) (x * y) (.const c) := by
  intro _ _ _ _ he _ hη _ hw
  rw [map_mul, mul_assoc]
  exact paired (hx.rename he) (hy.rename he) (he.taps xt) (he.taps yt)
    hc (hx0.rename _) (he.taps hC) hCc hη hw
end Paired
variable [Mask.Law]
private lemma read (hx : T.Read x f) : D.Valid T n x f := by
  induction hx with
  | tap h => exact tap h
  | add _ _ ix iy => exact add ix iy
  | sup _ _ if₁ if₂ => exact sup if₁ if₂
  | mono _ h i => exact mono i h
private lemma of_tag [PairedLaw] (hx : T.Tag p n x f) (hn : n ≤ p) : D.Valid T n x f := by
  induction hx with
  | bottom => exact bottom
  | read h => exact read h
  | dvd h => exact dvd h hn
  | frob hz hd h => exact frob (read hz) hd h
  | add _ _ ix iy => exact add (ix hn) (iy hn)
  | sup _ _ if₁ if₂ => exact sup (if₁ hn) (if₂ hn)
  | mono _ h i => exact mono (i hn) h
  | smul _ r i => exact smul (i hn) r
  | mul _ hy ix => exact mul (ix hn) hy
  | mul_add _ _ xt yt hc hx0 hC hCc ix iy =>
    exact mul_add (ix (by omega)) (iy (by omega)) xt yt hc hx0 hC hCc
end Valid
theorem phaseLaw_of_paired [Mask.Law] [PairedLaw] : PhaseLaw where
  phase hw _ _ _ _ _ hx hn hy hy0 gap := (Valid.of_tag hx hn).good ⟨hy0, _, hy, gap⟩ hw
end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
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

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Label.MaskCost ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
namespace Price
variable {ι κ E F G H K : Type}
  [Finite ι] [Finite κ] [Finite E] [Finite F] [Finite G] [Finite H]
  [AddCommGroup G] [AddCommGroup H]
  [Field K] {v : AbsoluteValue K ℝ}
variable (p : PlanePrice v)
lemma baseline_nonneg (G : Type) [AddCommGroup G] [Finite G] (s : ι → Finset Plane) :
    0 ≤ p.baseline G s :=
  p.center_nonneg _
@[simp]
lemma maskCost_center (V : View Plane E) (x : E → G) (s : ι → Finset Plane) :
    p.maskCost V.center x s = p.maskCost V x s := by
  simp only [maskCost, ← V.center_read, center_center]
lemma maskCost_comap (V : View Plane E) (x : E → G) (s : ι → Finset Plane)
    (f : F → E) (hf : Function.Surjective f) :
    p.maskCost (V.comap f) (x ∘ f) s = p.maskCost V x s := by
  rw [maskCost, maskCost, View.read_comap,
    center_comap _ _ _ (Shares.mapBase_surjective hf x), center_comap _ _ _ hf]
lemma maskCost_swap (V : View Plane E) (x : E → G) (s : ι → Finset Plane)
    (y : E → H) (t : κ → Finset Plane) :
    p.maskCost V x s + p.maskCost (V.read x s) (fun a => y a.base) t =
      p.maskCost V y t + p.maskCost (V.read y t) (fun a => x a.base) s := by
  unfold maskCost
  rw [V.read_swap, center_comap_equiv]
  abel
lemma maskCost_prod_fst [Nonempty ι] [Nonempty E] [Nonempty F]
    (V : View Plane E) (W : View Plane F) (x : E → G) (s : ι → Finset Plane) :
    p.maskCost (V.prod W) (fun a => x a.1) s = p.maskCost V x s := by
  rw [maskCost, maskCost, V.read_prod, center_comap_equiv, center_prod, center_prod]
  abel
lemma maskCost_prod_snd [Nonempty ι] [Nonempty E] [Nonempty F]
    (V : View Plane E) (W : View Plane F) (x : F → G) (s : ι → Finset Plane) :
    p.maskCost (V.prod W) (fun a => x a.2) s = p.maskCost W x s := by
  rw [← maskCost_comap _ _ _ _ _ (Equiv.prodComm F E).surjective,
    show (V.prod W).comap (Equiv.prodComm F E) = W.prod V from View.ext fun _ _ _ => and_comm]
  exact p.maskCost_prod_fst W V x s
variable [Nonempty ι]
lemma coe_baseline (G : Type) [AddCommGroup G] [Finite G] (s : ι → Finset Plane) :
    (↑(p.baseline G s) : WithBot ℝ) =
      p.cost ((⊥ : View Plane Unit).read (fun _ => (0 : G)) s) 1 := by
  rw [baseline, coe_center, View.center_read]
  have h : (⊥ : View Plane Unit).center = ⊥ := by apply View.ext; intro _ _ _; simp
  rw [h]
lemma cost_read_of_has (V : View Plane E) (T : E → K) (x : E → G)
    (s : ι → Finset Plane)
    (u : ι → E → G) (hu : ∀ e, ∑ᶠ i, u i e = x e)
    (h₀ : ∀ i, V.Has 0 (u i)) (h : ∀ i t, t ∈ s i → V.Has t (u i)) :
    p.cost (V.read x s) (T ∘ Shares.base) = p.cost V T + ↑(p.baseline G s) := by
  rw [coe_baseline, ← cost_tmul]
  refine p.cost_equiv _ (V.read_subtract x s u hu h₀ h).symm ?_
  exact fun _ => mul_one _
lemma cost_read_of_has_single (V : View Plane E) (T : E → K) (x : E → G)
    (s : ι → Finset Plane) (i : ι)
    (h₀ : V.Has 0 x) (h : ∀ t, t ∈ s i → V.Has t x) :
    p.cost (V.read x s) (T ∘ Shares.base) = p.cost V T + ↑(p.baseline G s) := by
  classical
  apply cost_read_of_has _ _ _ _ _ (fun j => if j = i then x else fun _ => 0)
  · intro e
    rw [finsum_eq_single _ i (by intro j hj; simp [hj]), if_pos rfl]
  · intro j; split
    · exact h₀
    · exact V.has_const _ _
  · intro j t ht; split
    · subst j; exact h t ht
    · exact V.has_const _ _
lemma maskCost_eq_zero_of_has [Nonempty E] (V : View Plane E) (x : E → G)
    (s : ι → Finset Plane)
    (u : ι → E → G) (hu : ∀ e, ∑ᶠ i, u i e = x e)
    (h : ∀ i t, t ∈ s i → V.center.Has t (u i)) :
    p.maskCost V x s = 0 := by
  rw [maskCost, sub_eq_zero, sub_eq_iff_eq_add', ← WithBot.coe_eq_coe, WithBot.coe_add,
    coe_center, coe_center, View.center_read]
  exact p.cost_read_of_has V.center 1 x s u hu (fun _ => V.has_center_zero _) h
end Price
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Comparison ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
open OAI.NumberTheory.Transcendence.Tensor Filter
open scoped Topology
variable {K L X I L' Y J : Type} [Field K] [Finite X] [Finite I] [Finite Y] [Finite J]
    [Finite L']
namespace Transform
variable {v : AbsoluteValue K ℝ}
    {a : Graded K L X I} {b : Graded K L' Y J}
    {η : ℝ} {R Q : Type} [CommSemiring R] (T : Transform v a b η R Q)
    {m n : ℕ} {d : Deg X I} {e : Deg Y J}
    (p : PlanePrice v)
theorem cost_output (m n : ℕ) (e : Deg Y J) :
    m • b.cost p n e ≤ p.cost (T.dstView m n e) (T.output m n e) := by
  rw [cost, ← p.cost_tpow]
  refine le_trans (p.cost_mono T.sectorView_le _) ?_
  rw [p.cost_comap]
  refine le_of_eq (congrArg _ ?_)
  funext y
  by_cases h : y ∈ Set.range T.attach
  · obtain ⟨x, rfl⟩ := h
    rw [View.push_injective _ T.attach_injective, T.output_attach]
  · rw [View.push_of_notMem _ _ h]
    exact (not_ne_iff.mp (mt (T.mem_range_attach y) h)).symm
private theorem extraView_eq (m n : ℕ) (e : Deg Y J) :
    (T.extraLayout m n e).view =
      (((b.degreeView.pow n).comap Word.val).pow m).prod (View.atom T.s _) := by
  rw [← b.view_wordLayout]
  rfl
private theorem pure (m n : ℕ) (d : Deg X I) (e : Deg Y J) :
    ((a.sectorView (m * n) d).prod (T.extraLayout m n e).view).Pure
      (fun w => ∏ i, T.U (w.1.1 i) (w.1.2 i) (T.deg w.2 i) (w.2.2 i)) := by
  rw [T.extraView_eq]
  refine View.pure_prod (fun i _ =>
    T.hp.pull (f := fun w : Indices L (m * n) d × T.Extra m n e =>
      (w.1.1 i, w.1.2 i, T.deg w.2 i, w.2.2 i)) ?_)
  intro s x y h
  let j := finProdFinEquiv.symm i
  exact ⟨h.1.1 i, h.1.2 i, h.2.1 j.1 j.2, fun hs => congrArg Subtype.val (congrFun (h.2.2 hs) i)⟩
theorem cost_piece [Finite L] (m n : ℕ) (d : Deg X I) (e : Deg Y J) :
    p.cost (T.dstView m n e) (T.piece m n e d) ≤ a.cost p (m * n) d := by
  classical
  let C : Subring K :=
    { carrier := {x | v x ≤ 1}
      zero_mem' := (map_zero v).trans_le zero_le_one
      one_mem' := (map_one v).le
      neg_mem' := fun h => (v.map_neg _).trans_le h
      add_mem' := fun h k => (p.ultra ..).trans (max_le h k)
      mul_mem' := fun h k =>
        (map_mul v _ _).trans_le ((mul_le_of_le_one_left (v.nonneg _) h).trans k) }
  let := Fintype.ofFinite (Indices L (m * n) d)
  refine p.cost_kernel_image (R := C) (fun _ => id) (f := fun x => T.f ∘ x.1) ?_
    ((T.pure m n d e).hom (T.φ.codRestrict C T.hv)) ?_
  · exact fun _ _ _ h i => T.hf (h.1 i)
  · intro y z
    rw [piece, finsum_eq_sum_of_fintype, ← Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [term, Finset.prod_mul_distrib, ← map_prod]
    rfl
private theorem sites :
    ∃ S : Finset Plane, S.Nonempty ∧ ∀ m n e, (T.dstView m n e).supp ⊆ S := by
  have hfin := T.B.finite_supp.union (b.degreeView.finite_supp.union (Set.finite_singleton T.s))
  refine ⟨hfin.toFinset, ⟨T.s, hfin.mem_toFinset.mpr (Or.inr (Or.inr rfl))⟩, fun m n e => ?_⟩
  rw [Set.Finite.coe_toFinset, dstView, T.extraView_eq]
  exact (View.supp_prod ..).trans (Set.union_subset_union (View.supp_pow ..)
    ((View.supp_prod ..).trans (Set.union_subset_union
      ((View.supp_pow ..).trans ((View.supp_comap ..).trans (View.supp_pow ..)))
      (View.supp_atom ..))))
variable [Finite L]
theorem pick :
    ∃ w : ℝ, ∀ {m n : ℕ} (_ : 0 < m) (_ : 0 < n) {e} (_ : b.sector n e ≠ 0)
      (t : Finset (Deg X I)) (_ : t.Nonempty) (_ : ∀ d, T.Live m n e d → d ∈ t),
    ∃ d ∈ t, a.sector (m * n) d ≠ 0 ∧
      b.rate p n e - η - w * (Real.log t.card / (m * n : ℕ)) ≤ a.rate p (m * n) d := by
  obtain ⟨S, hS, hs⟩ := T.sites
  refine ⟨Flat.width S, ?_⟩
  intro m n hm hn e hb t hne ht
  have : Nonempty (t : Type) := ⟨⟨_, hne.choose_spec⟩⟩
  obtain ⟨⟨d, hd⟩, h⟩ := p.cost_exists_term hS (hs m n e) (fun d : t => T.piece m n e d)
  rw [Finset.sum_coe_sort, ← T.output_eq_sum t ht, Fintype.card_coe] at h
  have hcost := (T.cost_output p m n e).trans h
  rw [b.cost_eq p hn hb, ← WithBot.coe_nsmul, nsmul_eq_mul] at hcost
  have hp : T.piece m n e d ≠ 0 := by
    intro hz
    rw [hz, p.cost_zero, WithBot.bot_add, le_bot_iff] at hcost
    exact WithBot.coe_ne_bot hcost
  refine ⟨d, hd, (a.cost_lower_iff p (mul_pos hm hn) _).mp ?_⟩
  apply (WithBot.add_le_add_iff_right
    (WithBot.coe_ne_bot (a := Flat.width S * Real.log t.card))).mp
  refine le_trans ?_ (hcost.trans (add_le_add_left (T.cost_piece p m n d e) _))
  rw [← WithBot.coe_add, WithBot.coe_le_coe, mul_sub, ← mul_div_assoc,
    mul_div_cancel₀ _ (by positivity)]
  have hscore := T.score (T.live hp)
  rw [Nat.cast_mul] at hscore ⊢
  linarith only [hscore]
include T in
theorem pressure : b.pressure p ≤ a.pressure p + η := by
  classical
  refine pressure_le _ (fun n hn e hb => ?_)
  rw [← EReal.sub_le_iff_le_add (by simp) (by simp), ← EReal.coe_sub]
  obtain ⟨w, hpick⟩ := T.pick p
  obtain ⟨D, hD⟩ := T.bound e
  let t (m : ℕ) := Finset.Iic ((m * n) • D)
  have lim : Tendsto (fun m => (b.rate p n e - η) - w * (Real.log (t m).card / (m * n : ℕ)))
      atTop (𝓝 (b.rate p n e - η)) := by
    have hm : Tendsto (fun m => m * n) atTop atTop :=
      tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_right _ hn) tendsto_id
    simpa only [Function.comp_apply, t, mul_zero, sub_zero] using
      (((count D).comp hm).const_mul w).const_sub (b.rate p n e - η)
  refine le_of_tendsto (EReal.tendsto_coe.mpr lim) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  obtain ⟨d, _, ha, hle⟩ := hpick hm hn hb (t m) ⟨_, Finset.mem_Iic.mpr le_rfl⟩
    (fun d h => Finset.mem_Iic.mpr (hD m n d h))
  exact (EReal.coe_le_coe hle).trans (a.rate_le_pressure p (mul_pos hm hn) ha)
end Transform
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Kernel ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
variable {K L X I Y J : Type} [Field K] [Finite X] [Finite I] [Finite Y] [Finite J]
    {v : AbsoluteValue K ℝ} (p : PlanePrice v)
section
variable (a : Graded K L X I) (b : Graded K L Y J)
    {R : Type} [CommSemiring R] (φ : R →+* K) (hv : ∀ x, v (φ x) ≤ 1)
    (U : L → Deg X I → Deg Y J → R)
    (hl : b.label.center ≤ a.label.center)
    (hp : (a.label.center.prod (a.degreeView.prod b.degreeView)).Pure
      (fun z => U z.1 z.2.1 z.2.2))
    (hfin : ∀ l e, (Function.support (fun d => a.coeff l d * φ (U l d e))).Finite)
    (hcoeff : ∀ l e, b.coeff l e = ∑ᶠ d, a.coeff l d * φ (U l d e))
    {η : ℝ}
    (hscore : ∀ l d e, a.coeff l d * φ (U l d e) ≠ 0 → b.score e ≤ a.score d + η)
open scoped Classical in
private noncomputable def simple : Transform v a b η R Unit where
  φ := φ
  hv := hv
  f := id
  B := a.label.center
  hf := le_rfl
  s := 0
  g := fun _ => ()
  hl := hl.trans le_sup_left
  U := fun l d e _ => U l d e
  hp := by
    exact hp.pull (f := fun z : L × Deg X I × Deg Y J × Unit => (z.1, z.2.1, z.2.2.1))
      (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
  hfin := fun l e _ => hfin l e
  hcoeff l e j := by
    rw [if_pos (Subsingleton.elim ..), hcoeff, finsum_eq_single _ (⟨l, rfl⟩ : {l' // id l' = l})]
    exact fun x h => (h (Subtype.ext x.property)).elim
  hscore := fun l d e _ => hscore l d e
include hv hl hp hfin hcoeff hscore in
theorem pressure_kernel [Finite L] : b.pressure p ≤ a.pressure p + η :=
  (simple a b φ hv U hl hp hfin hcoeff hscore).pressure p
end
theorem repeat_rate [Finite L] (a : Graded K L X I)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {e} (h : a.sector n e ≠ 0) :
    a.sector (m * n) (m • e) ≠ 0 ∧ a.rate p n e ≤ a.rate p (m * n) (m • e) := by
  classical
  let φ := Nat.castRingHom K
  let U (_ : L) (d d' : Deg X I) : ℕ := if d = d' then 1 else 0
  have off (l d d') (hne : d ≠ d') : a.coeff l d * φ (U l d d') = 0 := by simp [U, hne]
  have supp (l d d') (h : a.coeff l d * φ (U l d d') ≠ 0) : d = d' :=
    by_contra fun hne => h (off _ _ _ hne)
  let T : Transform v a a 0 ℕ Unit :=
    simple a a φ (fun _ => p.ultra.apply_natCast_le_one) U le_rfl
      (View.pure_eq a.degreeView_separates (fun _ _ _ h => h.2.1) (fun _ _ _ h => h.2.2))
      (fun l d' => (Set.finite_singleton d').subset fun d h => supp _ _ _ h)
      (fun l d' => by rw [finsum_eq_single _ d' (fun d => off l d d')]; simp [U])
      (fun l d d' h => by rw [supp _ _ _ h, add_zero])
  have ht : ∀ d, T.Live m n e d → d ∈ ({m • e} : Finset (Deg X I)) := by
    rintro d ⟨z, x, h⟩
    exact Finset.mem_singleton.mpr (x.2.sum_eq.symm.trans <|
      (Finset.sum_congr rfl (fun i _ => supp _ _ _ (h i))).trans (T.sum_deg z))
  obtain ⟨_, hp⟩ := T.pick p
  simpa using hp hm hn h _ (Finset.singleton_nonempty _) ht
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Product ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
open OAI.NumberTheory.Transcendence.Tensor
variable {K L X I L' Y J : Type} [Field K] [Finite X] [Finite I] [Finite Y] [Finite J]
    [Finite L] [Finite L'] {v : AbsoluteValue K ℝ} (p : PlanePrice v)
    (a : Graded K L X I) (b : Graded K L' Y J)
omit [Finite L] [Finite L'] in
private theorem split_view :
    (a.prod b).degreeView = (a.degreeView.prod b.degreeView).comap split := by
  apply View.ext; intro s u v
  rw [degreeView_rel, Sum.forall, Sum.forall, and_and_and_comm]
  rfl
theorem cost_prod (n : ℕ) (d : Deg (X ⊕ Y) (I ⊕ J)) :
    (a.prod b).cost p n d = a.cost p n (split d).1 + b.cost p n (split d).2 := by
  unfold cost
  rw [← p.cost_tmul]
  refine p.cost_equiv ((Equiv.prodCongr (.arrowProdEquivProdArrow ..)
    ((Word.congr split n d).trans (Word.prodEquiv ..))).trans (.prodProdProdComm ..)) ?_ ?_
  · unfold sectorView
    rw [split_view, show (a.prod b).label = a.label.prod b.label from rfl, View.center_prod]
    apply View.ext; intro s u v
    simp only [View.rel_comap, View.rel_pow, View.rel_prod, forall_and]
    rw [and_and_and_comm]
    rfl
  · intro x
    simp only [tmul, sector, ← Finset.prod_mul_distrib]
    rfl
private theorem sector_prod (n : ℕ) (hn : 0 < n) (d : Deg (X ⊕ Y) (I ⊕ J)) :
    ((a.prod b).sector n d ≠ 0 ↔
     a.sector n (split d).1 ≠ 0 ∧ b.sector n (split d).2 ≠ 0) ∧
    ((a.prod b).sector n d ≠ 0 →
      (a.prod b).rate p n d = a.rate p n (split d).1 + b.rate p n (split d).2) := by
  have h := cost_prod p a b n d
  have iff : (a.prod b).sector n d ≠ 0 ↔
      a.sector n (split d).1 ≠ 0 ∧ b.sector n (split d).2 ≠ 0 := by
    simp only [ne_eq, ← cost_eq_bot _ p, h, WithBot.add_eq_bot, not_or]
  refine ⟨iff, fun hs => ?_⟩
  obtain ⟨ha, hb⟩ := iff.mp hs
  rw [cost_eq _ p hn hs, cost_eq _ p hn ha, cost_eq _ p hn hb,
    ← WithBot.coe_add, WithBot.coe_eq_coe, show (a.prod b).score d =
    a.score (split d).1 + b.score (split d).2 from rfl] at h
  apply mul_left_cancel₀ (show (n : ℝ) ≠ 0 by positivity)
  linear_combination h
theorem pressure_prod : (a.prod b).pressure p = a.pressure p + b.pressure p := by
  apply le_antisymm
  · refine pressure_le _ (fun n hn d hs => ?_)
    have h := sector_prod p a b n hn d
    obtain ⟨ha, hb⟩ := h.1.mp hs
    rw [h.2 hs, EReal.coe_add]
    exact add_le_add (a.rate_le_pressure p hn ha) (b.rate_le_pressure p hn hb)
  · apply EReal.add_le_of_forall_lt
    intro x hx y hy
    obtain ⟨n, hn, d, ha, hax⟩ := a.lt_pressure_iff.mp hx
    obtain ⟨m, hm, e, hb, hby⟩ := b.lt_pressure_iff.mp hy
    obtain ⟨ha', hle⟩ := a.repeat_rate p hm hn ha
    have hrb := b.repeat_rate p hn hm hb
    rw [Nat.mul_comm] at hrb
    obtain ⟨f, hf⟩ := split.surjective (m • d, n • e)
    have h := sector_prod p a b _ (mul_pos hm hn) f
    rw [hf] at h
    have hs := h.1.mpr ⟨ha', hrb.1⟩
    refine le_trans ?_ ((a.prod b).rate_le_pressure p (mul_pos hm hn) hs)
    rw [h.2 hs, EReal.coe_add]
    exact add_le_add (hax.le.trans (EReal.coe_le_coe hle)) (hby.le.trans (EReal.coe_le_coe hrb.2))
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Read.Mask ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
namespace Cell
public def profile (K : Cell) : Profile :=
  ⟨K.support, K.homog_support, K.support_nonneg⟩
variable (K L : Cell)
@[simp] lemma profile_toPL : K.profile.toPL = K.support := rfl
lemma profile_apply (p : Plane) : K.profile p = K.support p := rfl
@[simp] lemma profile_le_profile : K.profile ≤ L.profile ↔ K ≤ L := K.support_le_support L
@[simp] lemma profile_zero : profile 0 = 0 :=
  Profile.toPL_injective support_zero
@[simp] lemma profile_sup : (K ⊔ L).profile = K.profile ⊔ L.profile :=
  Profile.toPL_injective (support_sup ..)
@[simp] lemma profile_add : (K + L).profile = K.profile + L.profile :=
  Profile.toPL_injective (support_add ..)
lemma profile_smul {a : ℝ} (ha : 0 ≤ a) : (a • K).profile = K.profile.scale a := by
  apply Profile.toPL_injective
  rw [Profile.toPL_scale, max_eq_left ha]
  exact K.support_smul ha
end Cell
namespace Profile
public def mass (f : Profile) : ℝ := ∫ p, f p ∂angular
@[simp] theorem mass_zero : mass 0 = 0 := by simp [mass]
public def span (s : Finset Plane) : Profile := (Cell.hull s).profile
@[simp] theorem span_empty : span ∅ = 0 := by simp [span]
@[simp] theorem span_vertices (K : Cell) : span K.vertices = K.profile := by simp [span]
theorem span_le_span {s t : Finset Plane} :
    span s ≤ span t ↔ Cell.hull s ≤ Cell.hull t := Cell.profile_le_profile ..
theorem span_mono : Monotone span :=
  fun _ _ h => span_le_span.mpr <| Cell.hull_le.mpr fun _ hx => Cell.mem_hull (h hx)
variable {ι : Type} [Finite ι] [Nonempty ι] (s : ι → Finset Plane)
public def mask : Profile :=
  letI := Fintype.ofFinite ι
  Finset.univ.inf' Finset.univ_nonempty (fun i => span (s i))
theorem le_mask {g : Profile} : g ≤ mask s ↔ ∀ i, g ≤ span (s i) := by
  let := Fintype.ofFinite ι
  simp [mask, Finset.le_inf'_iff]
theorem mask_le (i : ι) : mask s ≤ span (s i) := (le_mask s).mp le_rfl i
theorem le_mask_apply {p : Plane} {a : ℝ} :
    a ≤ mask s p ↔ ∀ i, a ≤ span (s i) p := by
  let := Fintype.ofFinite ι
  simp [mask, Finset.le_inf'_iff]
theorem exists_mask_eq (p : Plane) : ∃ i, mask s p = span (s i) p := by
  obtain ⟨i, hi⟩ := Finite.exists_min (fun i => span (s i) p)
  exact ⟨i, le_antisymm (mask_le s i p) ((le_mask_apply s).mpr hi)⟩
@[simp]
theorem mask_const (s : Finset Plane) : mask (fun _ : ι => s) = span s :=
  le_antisymm (mask_le _ (Classical.arbitrary _)) ((le_mask _).mpr (fun _ => le_rfl))
end Profile
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.Frame ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open MeasureTheory
public structure ReadFrame where
  anchors : Finset Plane
  shares : Fin 3 → Finset Plane
namespace ReadFrame
variable (r : ReadFrame)
public def cell : Cell := Cell.hull r.anchors
public def F : Profile := Profile.mask r.shares
public structure Good : Prop where
  aperture_profile : ApertureProfile r.F
  width : r.cell.width + apertureMass / 100 ≤ (r.cell ⊔ Cell.seg finalSite).width
  integral : apertureMass ≤
    (r.F ⊔ Profile.span r.anchors).mass - (Profile.span r.anchors).mass
  placement (P : Momentum) (hs : P.s = 1) :
    (∃ u ∈ r.anchors, ((3 / 4 : ℝ) : EReal) < P.coord u) ∨
    (∃ x ∈ aperturePlus, P = .of x ∧ x 0 = 1 ∧
      ∀ i, ∃ u ∈ r.shares i, ((3 / 4 : ℝ) : EReal) < P.coord u)
end ReadFrame
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Read.Cost ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice
open OAI.NumberTheory.Transcendence.Tensor
variable {K E G : Type} [Field K] [AddCommGroup G] [Finite G]
variable (p : ColdPrice K)
public def readCost [Finite E] (V : View Plane E) (x : E → G) (f : Profile) : ℝ :=
  sInf {r | ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι) (s : ι → Finset Plane),
    Profile.mask s = f ∧ p.maskCost V x s = r}
public def Valid (V : View Plane E) (x : E → G) (f : Profile) : Prop :=
  ∀ ⦃E' : Type⦄ [Finite E'] [Nonempty E'] (W : View Plane E') (j : E' → E),
    V.comap j ≤ W.center →
      p.readCost W (x ∘ j) f = 0
end OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.Saturation ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Primes NumberField
public def Saturation {K : Type} [Field K] [NumberField K] {E : Type} [Finite E]
    (Q : DigitPrime K) (J : ColdPrice (ZMod Q.q)) (C : ℕ)
    {sa : ScaleParams} {s : Scale Q.q sa} (d : Digit s) (F : Profile)
    (V : View Plane E) {n : ℕ} (o : Fin n → E → 𝓞 K) : Prop :=
  n * (d.τ * apertureMass * Real.log Q.q - C / d.R) ≤
    J.readCost V (fun e i => Q.res (o i e)) (F.scale d.τ)
lemma Saturation.mono {K : Type} [Field K] [NumberField K] {E : Type} [Finite E]
    {Q : DigitPrime K} {J : ColdPrice (ZMod Q.q)} {C C' : ℕ}
    {sa : ScaleParams} {s : Scale Q.q sa} {d : Digit s} {F : Profile}
    {V : View Plane E} {n : ℕ} {o : Fin n → E → 𝓞 K}
    (h : Saturation Q J C d F V o) (hC : C ≤ C') :
    Saturation Q J C' d F V o := by
  unfold Saturation at *
  have := d.R_pos
  exact le_trans (by gcongr) h
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.DigitCircuit ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Primes NumberField
variable {K : Type} [Field K] [NumberField K]
variable {sa : ScaleParams}
public structure FullDigit (Q : DigitPrime K) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (C : ℕ) {s : Scale Q.q sa} (d : Digit s) (F : Profile)
    {E : Type} [Finite E] (V : View Plane E)
    {ι : Type} [Fintype ι] (lows : ι → Low Q E) {n : ℕ} (o z : Fin n → E → 𝓞 K) : Prop where
  low : LowOK V n lows ((s.m : ℝ) * (s.b : ℝ) ^ 10) ((s.m : ℝ) ^ C)
  height (i : Fin n) (e : E) :
    WidthLE (z i e) (d.j * Q.c + (if d.low then (s.m : ℝ) else 1) * Real.log d.R ^ C)
  tag {k : Type} [Field k] {A : SpectralAlgebra k s.m}
      (t : TagTest Q s A E) (good : t.Good V lows)
      (i : Fin n) (P : Plane) (hP : P ∈ aperturePlus) (hs : P 0 = 1) :
    A.Pass s.m (t.eval (z i)) (Momentum.of P)
  birth :
    H.center V + charge lows ≤ J.center (V.withLows lows) + n * (C / d.R)
  peel (i : Fin n) :
    (V.withLows lows).Knows Q.q (fun e => Q.red s.N (z i e - Q.β d.j * o i e)) F
  standalone : Saturation Q J C d F (V.withLows lows) o
public def HasDigitCircuits (Q : DigitPrime K) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) : Prop :=
  ∃ C : ℕ, ∀ᶠ s in Scale.large Q.q sa,
    ∀ (d : Digit s) (F : Profile), ApertureProfile F →
      ∀ᶠ n in Filter.atTop,
        ∃ (E : Type) (_ : Finite E) (_ : Nonempty E)
          (ι : Type) (_ : Fintype ι)
          (V : View Plane E) (lows : ι → Low Q E) (o z : Fin n → E → 𝓞 K),
          FullDigit Q H J C d F V lows o z
lemma FullDigit.mono {Q : DigitPrime K} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
    {C C' : ℕ} {s : Scale Q.q sa} {d : Digit s} {F : Profile}
    {E : Type} [Finite E] {V : View Plane E}
    {ι : Type} [Fintype ι] {lows : ι → Low Q E} {n : ℕ} {o z : Fin n → E → 𝓞 K}
    (h : FullDigit Q H J C d F V lows o z) (hC : C ≤ C') :
    FullDigit Q H J C' d F V lows o z where
  low := h.low.mono le_rfl (pow_le_pow_right₀ (by exact_mod_cast s.m_pos) hC)
  height i e σ := (h.height i e σ).trans (by
    have := d.one_le_log_R
    split <;> gcongr)
  tag := h.tag
  birth := h.birth.trans (by have := d.R_pos; gcongr)
  peel := h.peel
  standalone := h.standalone.mono hC
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.Invariant ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
open NumberField Primes Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
variable (Q : DigitPrime K)
public def penalty (D : ℕ) : ℝ :=
  2 * (D : ℝ) + log Q.q
public def quota (s : Scale Q.q sa) (D j : ℕ) : ℝ :=
  ((j : ℝ) + extra s.m / (100 : ℝ)) * apertureMass * log Q.q -
    credit s.N j * penalty Q D
public def residue {E : Type} {n : ℕ} (j : ℕ) (w : Fin n → E → 𝓞 K) (e : E) (i : Fin n) :
    ZMod (Q.q ^ j) :=
  Q.red j (w i e)
variable {Q}
public structure Progress (s : Scale Q.q sa) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (D : ℕ) (r : ReadFrame) (j : ℕ)
    {E : Type} [Finite E] (V : View Plane E) {ι : Type} [Fintype ι] (lows : ι → Low Q E)
    {n : ℕ} (y w : Fin n → E → 𝓞 K) : Prop where
  low : LowOK V n lows
    ((j : ℝ) * ((s.m : ℝ) * (s.b : ℝ) ^ 10))
    ((j : ℝ) * (s.m : ℝ) ^ D)
  has (i) (u) (hu : u ∈ r.anchors) : V.Has u (y i)
  output (i e) : WidthLE (y i e) (outputWidth Q s.m)
  width (i e) : WidthLE (w i e) (accWidth Q s j)
  tag {k : Type} [Field k] {A : SpectralAlgebra k s.m}
      (t : TagTest Q s A E) (good : t.Good V lows)
      (i : Fin n) (P : Plane) (hP : P ∈ aperturePlus) (hs : P 0 = 1) :
    A.Pass s.m (t.eval (w i - y i)) (Momentum.of P)
  price :
    n * quota Q s D j ≤
      J.center (V.withFinal lows y) - H.center V - charge lows +
      J.readCost (V.withFinal lows y) (residue Q j w) r.F
variable (Q)
public def Attainable (s : Scale Q.q sa) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (D : ℕ) (r : ReadFrame) (n j : ℕ) : Prop :=
  ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
    (V : View Plane E) (lows : ι → Low Q E)
    (y w : Fin n → E → 𝓞 K), Progress s H J D r j V lows y w
lemma log_q_pos : 0 < log Q.q :=
  log_pos (by exact_mod_cast Q.q_one_lt)
lemma penalty_nonneg (D : ℕ) : 0 ≤ penalty Q D :=
  add_nonneg (by positivity) (log_q_pos Q).le
lemma log_card_fin_fun (n : ℕ) (A : Type) :
    log (Nat.card (Fin n → A)) = n * log (Nat.card A) := by
  rw [Nat.card_fun, Nat.card_fin, Nat.cast_pow, log_pow]
lemma log_card_vec (q j n : ℕ) :
    log (Nat.card (Fin n → ZMod (q ^ j))) = n * (j * log q) := by
  rw [log_card_fin_fun, Nat.card_zmod, Nat.cast_pow, log_pow]
end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Read.FiniteRead ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
public class FiniteRead : Prop where
  baseline_eq {K : Type} [Field K] (p : ColdPrice K)
      (G : Type) [AddCommGroup G] [Finite G]
      {ι : Type} [Finite ι] [Nonempty ι] (s : ι → Finset Plane) :
      p.baseline G s =
        Real.log (Nat.card G) *
          ((∑ᶠ i, (Profile.span (s i)).mass) - (Profile.mask s).mass)
  readCost_mask {K : Type} [Field K] (p : ColdPrice K)
      {E G : Type} [Finite E] [Nonempty E] [AddCommGroup G] [Finite G]
      (V : View Plane E) (x : E → G)
      {ι : Type} [Finite ι] [Nonempty ι] (s : ι → Finset Plane) :
      p.readCost V x (Profile.mask s) = p.maskCost V x s
  readCost_nonneg {K : Type} [Field K] (p : ColdPrice K)
      {E G : Type} [Finite E] [Nonempty E] [AddCommGroup G] [Finite G]
      (V : View Plane E) (x : E → G) (f : Profile) :
      0 ≤ p.readCost V x f
  readCost_zero {K : Type} [Field K] (p : ColdPrice K)
      {E G : Type} [Finite E] [Nonempty E] [AddCommGroup G] [Finite G]
      (V : View Plane E) (x : E → G) :
      p.readCost V x 0 = 0
  readCost_sub_le {K : Type} [Field K] (p : ColdPrice K)
      {E G : Type} [Finite E] [Nonempty E] [AddCommGroup G] [Finite G]
      (V : View Plane E) (x : E → G) (f g : Profile) :
      p.readCost V x f - p.readCost V x g ≤
        Real.log (Nat.card G) * ((f ⊔ g).mass - g.mass)
  convexOn_readCost {K : Type} [Field K] (p : ColdPrice K)
      {E G : Type} [Finite E] [Nonempty E] [AddCommGroup G] [Finite G]
      (V : View Plane E) (x : E → G) (f : Profile) :
      ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun a => p.readCost V x (f.scale a))
  readCost_diag {K : Type} [Field K] (p : ColdPrice K)
      (G : Type) [AddCommGroup G] [Finite G] (s : Finset Plane) (f : Profile) :
      p.readCost (View.copies s (id : G → G)) id f =
        Real.log (Nat.card G) * ((f ⊔ Profile.span s).mass - (Profile.span s).mass)
  readCost_prod_fst {K : Type} [Field K] (p : ColdPrice K)
      {E F G : Type} [Finite E] [Nonempty E] [Finite F] [Nonempty F]
      [AddCommGroup G] [Finite G]
      (V : View Plane E) (W : View Plane F) (x : E → G) (f : Profile) :
      p.readCost (V.prod W) (x ∘ Prod.fst) f = p.readCost V x f
  readCost_prod_snd {K : Type} [Field K] (p : ColdPrice K)
      {E F G : Type} [Finite E] [Nonempty E] [Finite F] [Nonempty F]
      [AddCommGroup G] [Finite G]
      (V : View Plane E) (W : View Plane F) (x : F → G) (f : Profile) :
      p.readCost (V.prod W) (x ∘ Prod.snd) f = p.readCost W x f
  readCost_swap {K : Type} [Field K] (p : ColdPrice K)
      {E G H : Type} [Finite E] [Nonempty E]
      [AddCommGroup G] [Finite G] [AddCommGroup H] [Finite H]
      {ι κ : Type} [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]
      (V : View Plane E) (x : E → G) (s : ι → Finset Plane)
      (y : E → H) (t : κ → Finset Plane) :
      p.readCost V x (Profile.mask s) +
          p.readCost (V.read x s) (y ∘ Shares.base) (Profile.mask t) =
        p.readCost V y (Profile.mask t) +
          p.readCost (V.read y t) (x ∘ Shares.base) (Profile.mask s)
  le_cost_read {K : Type} [Field K] (p : ColdPrice K)
      {E G : Type} [Finite E] [AddCommGroup G] [Finite G]
      (V : View Plane E) (T : E → K) (x : E → G)
      {ι : Type} [Finite ι] [Nonempty ι] (s : ι → Finset Plane) :
      p.cost V T + ↑(p.baseline G s) ≤ p.cost (V.read x s) (T ∘ Shares.base)
namespace ColdPrice
export FiniteRead (baseline_eq readCost_mask readCost_nonneg readCost_zero readCost_sub_le
  convexOn_readCost readCost_diag readCost_prod_fst readCost_prod_snd readCost_swap le_cost_read)
variable [FiniteRead]
variable {K E G : Type} [Field K] (p : ColdPrice K)
variable [Finite E] [Nonempty E] [AddCommGroup G] [Finite G]
variable (V : View Plane E) (x : E → G)
theorem readCost_mono : Monotone (p.readCost V x) := by
  intro f g h
  apply sub_nonpos.mp
  simpa only [sup_eq_right.mpr h, sub_self, mul_zero] using p.readCost_sub_le V x f g
theorem readCost_le (f : Profile) :
    p.readCost V x f ≤ Real.log (Nat.card G) * f.mass := by
  simpa [sup_eq_left.mpr f.zero_le, p.readCost_zero] using p.readCost_sub_le V x f 0
end ColdPrice
public class ReadKnowledge : Prop extends FiniteRead where
  holds {K : Type} [Field K] (p : ColdPrice K)
      {E G : Type} [AddCommGroup G] [Finite G]
      {V : View Plane E} {x : E → G} (C : Cell)
      (h : ∀ a ∈ C, V.center.Holds a x) :
      p.Valid V x C.profile
  const {K : Type} [Field K] (p : ColdPrice K)
      {E G : Type} [AddCommGroup G] [Finite G]
      (V : View Plane E) (c : G) (f : Profile) :
      p.Valid V (fun _ => c) f
  of_read {K : Type} [Field K] (p : ColdPrice K)
      {E G : Type} [AddCommGroup G] [Finite G]
      (V : View Plane E) (x : E → G)
      {ι : Type} [Finite ι] [Nonempty ι] (s : ι → Finset Plane) :
      p.Valid (V.read x s) (x ∘ Shares.base) (Profile.mask s)
  map {K : Type} [Field K] {p : ColdPrice K}
      {E G H : Type} [AddCommGroup G] [Finite G] [AddCommGroup H] [Finite H]
      {V : View Plane E} {x : E → G} {f : Profile}
      (hx : p.Valid V x f) (m : G →+ H) :
      p.Valid V (m ∘ x) f
  add {K : Type} [Field K] {p : ColdPrice K}
      {E G : Type} [AddCommGroup G] [Finite G]
      {V : View Plane E} {x y : E → G} {f : Profile}
      (hx : p.Valid V x f) (hy : p.Valid V y f) :
      p.Valid V (x + y) f
  biadd {K : Type} [Field K] {p : ColdPrice K}
      {E G H I : Type} [AddCommGroup G] [Finite G]
      [AddCommGroup H] [Finite H] [AddCommGroup I] [Finite I]
      {V : View Plane E} {x : E → G} {y : E → H} {f g : Profile}
      (hx : p.Valid V x f) (hy : p.Valid V y g) (m : G →+ H →+ I) :
      ∃ h : Profile, p.Valid V (fun e => m (x e) (y e)) h ∧
        ∀ P : Plane, ∃ Q R, P = Q + R ∧ f Q + g R ≤ h P
  sup {K : Type} [Field K] {p : ColdPrice K}
      {q n : ℕ} [Fact q.Prime] [CharP K q] {E : Type}
      {V : View Plane E} {x : E → ZMod (q ^ n)} {f g : Profile}
      (hf : p.Valid V x f) (hg : p.Valid V x g) :
      p.Valid V x (f ⊔ g)
namespace ColdPrice.Valid
export ReadKnowledge (holds const of_read map add biadd sup)
variable {K E G : Type} [Field K] {p : ColdPrice K}
variable [AddCommGroup G] [Finite G]
variable {V : View Plane E} {x y : E → G} {f g : Profile}
theorem eq_zero [Finite E] [Nonempty E] (hx : p.Valid V x f) : p.readCost V x f = 0 :=
  hx V id le_sup_left
theorem pull {D : Type} {W : View Plane D} {j : D → E}
    (hx : p.Valid V x f) (hj : V.comap j ≤ W.center) :
    p.Valid W (x ∘ j) f := by
  intro _ _ _ U i hi
  exact hx U (j ∘ i) fun _ _ _ h => hj ⟨hi h, fun hs => congrArg i (h.2 hs)⟩
theorem read {ι H : Type} [Finite ι] [AddCommGroup H] (hx : p.Valid V x f)
    (y : E → H) (t : ι → Finset Plane) :
    p.Valid (V.read y t) (x ∘ Shares.base) f :=
  hx.pull ((V.comap_le_read y t).trans le_sup_left)
theorem mono [FiniteRead] (hx : p.Valid V x g) (h : f ≤ g) :
    p.Valid V x f := by
  intro _ _ _ W j hj
  exact le_antisymm ((p.readCost_mono W _ h).trans (hx W j hj).le) (p.readCost_nonneg ..)
variable [ReadKnowledge]
theorem neg (hx : p.Valid V x f) : p.Valid V (-x) f :=
  hx.map (-AddMonoidHom.id G)
theorem sub (hx : p.Valid V x f) (hy : p.Valid V y f) : p.Valid V (x - y) f :=
  sub_eq_add_neg x y ▸ hx.add hy.neg
end ColdPrice.Valid
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ExactSequence ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
open Function
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable {f : A →+ B} {g : B →+ C}
variable (hf : Injective f) (hg : Surjective g) (h : Exact f g)
include hf hg h
variable {ι : Type} [Finite ι] {E F : Type}
variable (V : View Plane E) (W : View Plane F)
variable (x : E → B) (y : F → A) (s : ι → Finset Plane)
private lemma pack :
    ∃ u : Shares ι (g ∘ x) → A,
      ∃ zip : Shares ι (fun ab => u ab.1 + y ab.2) → Shares ι (fun ab => x ab.1 + f (y ab.2)),
        ((V.read (g ∘ x) s).prod W).read _ s ≤
          ((V.prod W).read _ s).comap zip := by
  obtain ⟨lift, hlift⟩ := hg.hasRightInverse
  have (z : Shares ι (g ∘ x)) : ∃ a, f a = x z.base - ∑ᶠ i, lift (z.part i) := by
    apply (h _).mp
    rw [map_sub, map_finsum g (Set.toFinite _),
      finsum_congr (fun i => hlift (z.part i)), z.sum_part, comp_apply, sub_self]
  choose u hu using this
  have decode {c d : C} {a b : A} (eq : lift c + f a = lift d + f b) :
      c = d ∧ a = b := by
    have e := congrArg g eq
    simp only [map_add, hlift c, hlift d, h.apply_apply_eq_zero, add_zero] at e
    subst e
    exact ⟨rfl, hf (add_left_cancel eq)⟩
  refine ⟨u, fun z => {
    base := (z.base.1.base, z.base.2)
    part i := lift (z.base.1.part i) + f (z.part i)
    sum_part := by
      rw [finsum_add_distrib (Set.toFinite _) (Set.toFinite _),
        ← map_finsum f (Set.toFinite _), z.sum_part, map_add, hu, ← add_assoc, add_sub_cancel]
  }, ?_⟩
  rintro _ z z' ⟨⟨hv, hw⟩, h0, hz⟩
  refine ⟨⟨⟨hv, ?_, ?_⟩, hw⟩, ?_, ?_⟩
  · exact fun e => funext fun i => (decode (congrFun (h0 e) i)).1
  · exact fun i hi => (decode (hz i hi)).1
  · exact fun e => funext fun i => (decode (congrFun (h0 e) i)).2
  · exact fun i hi => (decode (hz i hi)).2
variable [FiniteRead] {K : Type} [Field K] (p : ColdPrice K)
variable [Finite A] [Finite B] [Finite C] [Nonempty ι]
private lemma baseline_add :
    p.baseline B s = p.baseline A s + p.baseline C s := by
  have card : Nat.card B = Nat.card A * Nat.card C := by
    have hA : Nat.card f.range = Nat.card A := Nat.card_range_of_injective hf
    rw [← g.ker.card_mul_index, AddSubgroup.index_ker,
      AddMonoidHom.range_eq_top.mpr hg, AddSubgroup.card_top, h.addMonoidHom_ker_eq, hA]
  rw [p.baseline_eq, p.baseline_eq, p.baseline_eq, card, Nat.cast_mul,
    Real.log_mul (Nat.cast_pos.mpr Nat.card_pos).ne' (Nat.cast_pos.mpr Nat.card_pos).ne', add_mul]
lemma exists_carry_readCost_le [Finite E] [Nonempty E] [Finite F] [Nonempty F] :
    ∃ u : Shares ι (g ∘ x) → A,
      p.readCost V (g ∘ x) (Profile.mask s) +
          p.readCost ((V.read (g ∘ x) s).prod W) (fun ab => u ab.1 + y ab.2) (Profile.mask s) ≤
        p.readCost (V.prod W) (fun ab => x ab.1 + f (y ab.2)) (Profile.mask s) := by
  obtain ⟨u, zip, hzip⟩ := pack hf hg h V W x y s
  have hcenter := (p.center_mono hzip).trans (p.center_comap_le ..)
  refine ⟨u, ?_⟩
  rw [p.readCost_mask, p.readCost_mask, p.readCost_mask]
  unfold Price.maskCost
  rw [p.center_prod, p.center_prod, baseline_add hf hg h]
  linear_combination hcenter
end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Read.Polytope ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {E : Type} {V : View Plane E} {q : ℕ} {G : Type} [AddCommGroup G] {x : E → G}
theorem HoldsOn.knows {U : Cell} (hx : V.center.HoldsOn U x) :
    V.Knows q x U.support := by
  refine .of_holds U.vertices (fun _ ha => hx _ (U.vertices_subset ha)) fun P => .inr ?_
  rw [U.support_eq]
  exact (Finset.le_sup'_iff _).mp le_rfl
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Peel.Job ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped NumberField
private theorem horiz (p : Params) (P : Plane) : P 0 ≤ p.Z * ‖P‖ := by
  have hZ : 1 ≤ p.Z := by
    have hq : (1000000 : ℝ) ≤ p.q := by exact_mod_cast p.q_lower
    have hm : (1 : ℝ) ≤ p.m := by
      have hB : 0 < p.B := lt_of_lt_of_le (by decide) (p.q_lower.trans p.B_lower)
      exact_mod_cast (pow_pos hB 500).trans_le p.m_lower
    have hM : (1 : ℝ) ≤ p.M := by linarith [p.M_lower]
    unfold Params.Z
    exact one_le_pow₀ (by nlinarith : (1 : ℝ) ≤ (p.m : ℝ) * p.M)
  rw [← axis_inner]
  exact (real_inner_le_norm axis P).trans
    (mul_le_mul_of_nonneg_right (by simpa using hZ) (norm_nonneg P))
variable {K : Type} [Field K]
  {p : Params} {γ : 𝓞 K} {E : Type}
  {C : Type} [Fintype C] [DecidableEq C]
  {inside : C → Set Plane} {time : C → ℝ} {ends : Finset C}
  {h : Plane → ℝ} {wall : C → Cell}
  {e : Expr C (Letter p.B)}
theorem Job.peel (j : Job p γ E)
    (disj : ∀ i j P, P ∈ inside i → P ∈ inside j → i = j)
    (geo : PeelGeom p j.Ux.support inside time ends h)
    (hw : ∀ i P, P ∉ inside i → p.Z * ‖P‖ ≤ (wall i).support P)
    (he : IsCorrection p time e)
    {T : View Plane E} (held : j.Held T) {r : E → 𝓞 K}
    (trace : Trace (fun i => T.center.HoldsOn (wall i)) j.letter j.y e ends r) :
    j.Peel T r := by
  intro n _ red V leV hpad
  let w i : Plane → ℝ := (wall i).support
  have run : Trace (fun i x => V.Knows p.q x (w i)) (fun l => red ∘ j.letter l)
      (red ∘ j.y) e ends (red ∘ r) :=
    trace.map (red.compLeft E) fun _ _ hx => ((hx.mono leV).map red).knows
  refine geo.peel_trace hw disj (fun i => (wall i).support_nonneg) ?_ ?_ (horiz p) he.forces run
  · intro l
    exact (((held.2 l).mono leV).map red).knows
  · intro k
    have hp := View.Knows.of_holds_single (q := p.q) ((hpad k).map red)
    refine hp.weaken fun Q => le_max_of_le_left ?_
    simp [plane_inner]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Read.Representation ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Profile
open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
open scoped Pointwise
section mass
variable (f g : Profile)
lemma integrable : Integrable f angular := f.continuous.integrable_angular
theorem mass_mono : Monotone mass :=
  fun f g => integral_mono f.integrable g.integrable
theorem mass_nonneg : 0 ≤ f.mass :=
  mass_zero ▸ mass_mono f.zero_le
theorem mass_add : (f + g).mass = f.mass + g.mass :=
  integral_add f.integrable g.integrable
theorem mass_sup_add_mass_inf :
    (f ⊔ g).mass + (f ⊓ g).mass = f.mass + g.mass := by
  rw [← mass_add, ← mass_add]
  congr 1
  apply Profile.ext; intro _
  exact max_add_min ..
theorem mass_scale {a : ℝ} (ha : 0 ≤ a) : (f.scale a).mass = a * f.mass := by
  simp_rw [mass, scale_apply _ ha]
  exact integral_const_mul ..
end mass
section span
theorem span_union (s t : Finset Plane) : span (s ∪ t) = span s ⊔ span t := by
  rw [span, Cell.hull_union, Cell.profile_sup]
  rfl
@[simp]
theorem span_insert_zero (s : Finset Plane) : span (insert 0 s) = span s := by
  rw [span, Cell.hull_insert, Cell.seg_zero, sup_eq_right.mpr (Cell.zero_le _)]
  rfl
theorem span_add {s t : Finset Plane} (hs : 0 ∈ s) (ht : 0 ∈ t) :
    span (s + t) = span s + span t := by
  rw [span, Cell.hull_add s t hs ht, Cell.profile_add]
  rfl
theorem span_image_smul (s : Finset Plane) {a : ℝ} (ha : 0 ≤ a) :
    span (s.image (a • ·)) = (span s).scale a := by
  rw [span, Cell.hull_image_smul, Cell.profile_smul _ ha]
  rfl
end span
section masks
variable {ι κ : Type} [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]
variable (s : ι → Finset Plane) (t : κ → Finset Plane)
theorem mask_sumElim :
    mask (Sum.elim s t) = mask s ⊓ mask t := by
  apply eq_of_forall_le_iff
  intro
  simp [le_mask]
theorem mask_comp (i : κ → ι) (hi : Function.Surjective i) :
    mask (s ∘ i) = mask s := by
  apply eq_of_forall_le_iff
  intro
  rw [le_mask, le_mask]
  symm
  exact hi.forall
theorem mask_transform_apply (u : ι → Finset Plane) (p : Plane)
    (F : ℝ → ℝ) (hF : Monotone F) (hu : ∀ i, span (u i) p = F (span (s i) p)) :
    mask u p = F (mask s p) := by
  obtain ⟨j, hj⟩ := exists_mask_eq s p
  refine le_antisymm ((mask_le _ j p).trans ?_) ((le_mask_apply _).mpr fun i => ?_)
  · simp [hu, hj]
  · rw [hu]
    exact hF (mask_le s i p)
theorem mask_union_span (x : Finset Plane) :
    mask (fun i => s i ∪ x) = mask s ⊔ span x := by
  apply Profile.ext; intro p
  exact mask_transform_apply s _ p (max · (span x p))
    (fun _ _ h => max_le_max h le_rfl) (by simp [span_union])
theorem mask_union :
    mask (fun i : ι × κ => s i.1 ∪ t i.2) = mask s ⊔ mask t := by
  apply Profile.ext; intro p
  obtain ⟨i, hi⟩ := exists_mask_eq s p
  obtain ⟨j, hj⟩ := exists_mask_eq t p
  refine le_antisymm ((mask_le _ (i, j) p).trans ?_) ((le_mask_apply _).mpr fun k => ?_)
  · simp [span_union, hi, hj]
  · rw [span_union]
    exact max_le_max (mask_le s k.1 p) (mask_le t k.2 p)
theorem mask_image_smul {a : ℝ} (ha : 0 ≤ a) :
    mask (fun i => (s i).image (a • ·)) = (mask s).scale a := by
  apply Profile.ext; intro p
  rw [scale_apply _ ha]
  exact mask_transform_apply s _ p (a * ·) (fun _ _ h => mul_le_mul_of_nonneg_left h ha)
    (by simp [span_image_smul _ ha, scale_apply _ ha])
end masks
theorem exists_mask (f : Profile) :
    ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι) (s : ι → Finset Plane), mask s = f := by
  obtain ⟨t, ht, eq⟩ := f.homog.exists_cell_inf' f.nonneg
  have : Nonempty t := ht.coe_sort
  refine ⟨t, inferInstance, inferInstance, fun K => K.1.vertices, eq_of_forall_le_iff ?_⟩
  intro g
  rw [le_mask]
  simp_rw [span_vertices]
  change (∀ K : t, g.toPL ≤ K.1.support) ↔ g.toPL ≤ f.toPL
  rw [eq]
  simp
theorem exists_add_span (f : Profile) :
    ∃ s t : Finset Plane, f + span s = span t := by
  obtain ⟨K, hf⟩ := f.homog.exists_cvx_add_cell
  change (f + K.profile).toPL.Cvx at hf
  obtain ⟨L, eq⟩ := hf.exists_cell (homog _) (nonneg _)
  refine ⟨K.vertices, L.vertices, ?_⟩
  rw [span_vertices, span_vertices]
  exact toPL_injective eq.symm
end OAI.NumberTheory.ExtendedRiemannHypothesis.Profile
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Read.CostComparison ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice
open OAI.NumberTheory.Transcendence.Tensor
variable {K E G H : Type} [Field K] [Finite E] [Nonempty E]
variable [AddCommGroup G] [Finite G] [AddCommGroup H] [Finite H]
section
variable [FiniteRead] {ι : Type} [Finite ι] [Nonempty ι]
lemma readCost_le_add_after (p : ColdPrice K) (V : View Plane E)
    (x : E → G) (s : ι → Finset Plane) (y : E → H) (g : Profile) :
    p.readCost V y g ≤
      p.readCost V x (Profile.mask s) + p.readCost (V.read x s) (y ∘ Shares.base) g := by
  obtain ⟨_, _, _, t, rfl⟩ := g.exists_mask
  rw [p.readCost_swap]
  exact le_add_of_nonneg_right (p.readCost_nonneg ..)
lemma Valid.readCost_after {p : ColdPrice K} {V : View Plane E}
    {x : E → G} {s : ι → Finset Plane} (hx : p.Valid V x (Profile.mask s))
    (y : E → H) (g : Profile) :
    p.readCost (V.read x s) (y ∘ Shares.base) g = p.readCost V y g := by
  obtain ⟨_, _, _, t, rfl⟩ := g.exists_mask
  simpa only [hx.eq_zero, (hx.read y t).eq_zero, add_zero, zero_add] using
    p.readCost_swap V x s y t
end
variable [ReadKnowledge] (p : ColdPrice K)
variable {V : View Plane E} {x y : E → G} {f : Profile}
private lemma readCost_le_of_sub_valid (h : p.Valid V (x - y) f) :
    p.readCost V x f ≤ p.readCost V y f := by
  obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
  refine (p.readCost_le_add_after V y s x _).trans (add_le_of_nonpos_right ?_)
  have hy := Valid.of_read p V y s
  have hxy : p.Valid (V.read y s)
      (x ∘ Shares.base - y ∘ Shares.base) (Profile.mask s) := h.read y s
  have hx := hxy.add hy
  rw [sub_add_cancel] at hx
  exact hx.eq_zero.le
theorem readCost_eq_of_sub_valid (h : p.Valid V (x - y) f) :
    p.readCost V x f = p.readCost V y f :=
  le_antisymm (p.readCost_le_of_sub_valid h)
    (p.readCost_le_of_sub_valid (neg_sub x y ▸ h.neg))
end OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.Triangular ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {K : Type} [Field K] (p : ColdPrice K)
variable {E F G : Type} [Finite E] [Nonempty E] [Finite F] [Nonempty F]
variable [AddCommGroup G] [Finite G]
variable {ι : Type} [Finite ι] [Nonempty ι]
section
variable [FiniteRead]
private lemma shallow (V : View Plane E) (x : E → G) (f : Profile)
    {τ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) :
    p.readCost V x (f.scale τ) ≤ τ * p.readCost V x f := by
  simpa [p.readCost_zero] using
    (p.convexOn_readCost V x f).2 (Set.mem_Ici.mpr zero_le_one) Set.self_mem_Ici
      hτ (sub_nonneg.mpr hτ') (add_sub_cancel ..)
private lemma after_aux (V : View Plane E) (x : E → G) (s : ι → Finset Plane)
    (y : E → G) (f : Profile) :
    p.readCost (V.read x s) (y ∘ Shares.base) f ≤
      p.readCost V y f + Real.log (Nat.card G) * (Profile.mask s).mass := by
  obtain ⟨_, _, _, t, rfl⟩ := f.exists_mask
  refine le_trans (le_add_of_nonneg_left (p.readCost_nonneg V x (Profile.mask s))) ?_
  rw [p.readCost_swap]
  exact add_le_add le_rfl (p.readCost_le ..)
end
variable [ReadKnowledge] (V : View Plane E) (W : View Plane F) (x : E → G) (y : F → G)
private lemma same_depth (s : ι → Finset Plane) :
    p.readCost ((V.prod W).read (fun a => x a.1) s)
        ((fun a => x a.1 + y a.2) ∘ Shares.base) (Profile.mask s) =
      p.readCost W y (Profile.mask s) := by
  trans p.readCost ((V.prod W).read (fun a => x a.1) s) (fun z => y z.base.2) (Profile.mask s)
  · apply p.readCost_eq_of_sub_valid
    convert ReadKnowledge.of_read p (V.prod W) (fun a => x a.1) s using 1
    exact funext fun _ => add_sub_cancel_right _ _
  rw [V.read_prod, p.readCost_mask, p.readCost_mask]
  exact (p.maskCost_comap _ (y ∘ Prod.snd) _ _ (Shares.prod ι x F).surjective).trans
    (p.maskCost_prod_snd _ _ _ _)
lemma readCost_add_lower_bound (f : Profile) {τ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) :
    p.readCost W y (f.scale τ) ≤
      τ * (p.readCost (V.prod W) (fun a => x a.1 + y a.2) f +
        Real.log (Nat.card G) * (τ * f.mass)) := by
  obtain ⟨_, _, _, s, hs⟩ := (f.scale τ).exists_mask
  rw [← hs, ← same_depth p V W x y s, hs]
  refine (shallow p _ _ f hτ hτ').trans (mul_le_mul_of_nonneg_left ?_ hτ)
  rw [← f.mass_scale hτ, ← hs]
  exact after_aux ..
end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Read.Soundness ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View.Knows
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable [ReadKnowledge] {E : Type} {V : View Plane E}
  {q : ℕ} [Fact (Nat.Prime q)] {K : Type} [Field K] [CharP K q]
  {G : Type} [AddCommGroup G] [fG : Finite G]
  {x : E → G} {f : Plane → ℝ}
theorem valid_majorant (hx : V.Knows q x f) (J : ColdPrice K) :
    x = 0 ∨ ∃ g : Profile, J.Valid V x g ∧ ∀ P, f P ≤ g P := by
  induction hx generalizing fG with
  | zero => exact .inl rfl
  | of_holds s hx hf =>
    have h := HoldsOn.convexHull (HoldsOn.insert_zero (S := ↑s) hx)
    refine .inr ⟨Profile.span s, ReadKnowledge.holds J (Cell.hull s) h, fun P => ?_⟩
    rcases hf P with h | ⟨a, ha, h⟩
    · exact h.trans ((Profile.span s).apply_nonneg P)
    · exact h.trans ((Cell.hull s).inner_le_support (Cell.mem_hull ha) P)
  | weaken_homogeneous _ hg ih =>
    rcases ih with h | ⟨f, hf, d⟩
    · exact .inl h
    refine .inr ⟨f, hf, fun P => ?_⟩
    rcases hg P with h | ⟨t, ht, h⟩
    · exact h.trans (f.apply_nonneg P)
    · rw [← mul_le_mul_iff_right₀ ht, ← f.apply_smul ht.le]
      exact h.trans (d _)
  | add _ _ ih ig =>
    rcases ih with rfl | ⟨f, hf, d⟩
    · rw [zero_add]
      exact ig
    rcases ig with rfl | ⟨g, hg, e⟩
    · rw [add_zero]
      exact .inr ⟨f, hf, d⟩
    exact .inr ⟨f ⊓ g, ReadKnowledge.add (hf.mono inf_le_left) (hg.mono inf_le_right),
      fun P => le_min (d P) (e P)⟩
  | neg _ ih =>
    rcases ih with rfl | ⟨f, hf, d⟩
    · exact .inl neg_zero
    exact .inr ⟨f, hf.neg, d⟩
  | map _ u ih =>
    rcases ih with rfl | ⟨f, hf, d⟩
    · exact .inl (funext fun _ => map_zero u)
    exact .inr ⟨f, hf.map u, d⟩
  | bilinear _ _ u hh ih ig =>
    rcases ih with rfl | ⟨f, hf, d⟩
    · exact .inl (by ext; simp)
    rcases ig with rfl | ⟨g, hg, e⟩
    · exact .inl (by ext; simp)
    obtain ⟨k, hk, hk'⟩ := hf.biadd hg u
    refine .inr ⟨k, hk, fun P => ?_⟩
    obtain ⟨Q, R, rfl, h⟩ := hk' P
    exact (hh Q R).trans ((add_le_add (d Q) (e R)).trans h)
  | sup _ _ ih ig =>
    rcases ih with h | ⟨f, hf, d⟩
    · exact .inl h
    rcases ig with h | ⟨g, hg, e⟩
    · exact .inl h
    exact .inr ⟨f ⊔ g, hf.sup hg, fun P => max_le_max (d P) (e P)⟩
theorem valid {g : Profile} (hx : V.Knows q x g) (J : ColdPrice K) :
    J.Valid V x g := by
  rcases hx.valid_majorant J with rfl | ⟨f, hf, d⟩
  · exact ReadKnowledge.const J V 0 _
  exact hf.mono d
end OAI.NumberTheory.ExtendedRiemannHypothesis.View.Knows
end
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
public def Reach {R L α : Type} (q : ℕ) (v : ℝ)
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

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Spec ===
section
noncomputable section
open Filter
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
public def permuted {q n : ℕ} (p : (Fin n → ZMod q) × Equiv.Perm (Fin n)) : Fin n → ZMod q :=
  p.1 ∘ p.2.symm
public def baseView (q n : ℕ) (S K₁ : Finset Plane) :
    View Plane ((Fin n → ZMod q) × Equiv.Perm (Fin n)) :=
  View.copies K₁ Prod.fst ⊔ View.copies S Prod.snd
public def MirrorBound : Prop :=
  ∀ {q : ℕ} [Fact q.Prime] (J : PlanePrice (trivAV (ZMod q)))
    {T : ℝ} {K₀ K₁ S : Finset Plane}, MirrorData T K₀ K₁ S →
    ∀ᶠ (n : ℕ) in atTop,
      n * (Real.log q *
        ((∫ P in {P : Plane | 0 < P 0 ∧ P 0 < P 1}, (P 1 - P 0) ∂angular) - 5 / T)) ≤
      J.center (baseView q n S K₁ ⊔ View.copy !₂[-1,1] permuted) - J.center (baseView q n S K₁)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.API ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
open OAI.NumberTheory.Transcendence.Tensor MeasureTheory
open scoped RealInnerProductSpace
variable {q : ℕ} [Fact q.Prime] {E : Type} [Finite E]
public structure Rules (J : ColdPrice (ZMod q)) (T : View Plane E)
    extends Tariff q T where
  compare {i : Type} [Finite i] (x : E → i → ZMod q) {f : PL}
    (hf : IsProbe f) (F : Profile) (h : ∀ P, f P ≤ F P) :
    cost (singleBand x f) ≤ J.readCost T x F
  complete {X} (hX : Good X)
    {i : Type} [Finite i] (x : E → i → ZMod q)
    {g : Plane → ℝ} (hg : Measurable g) (hg0 : ∀ P, 0 ≤ g P)
    (hd : ∀ a, (depth X).Has ((depth X).ι (fun e ↦ x e a)) g)
    (V : Plane) (ρ : PL) (hh : ρ.Homog) (hp : ∀ P, P ≠ 0 → 0 < ρ P) :
    J.center (T ⊔ View.copy V x) - J.center T ≤
      cost X + Nat.card i * ∫ P in ρ ⁻¹' Set.Icc 1 (q : ℝ), max (⟪V, P⟫ - g P) 0 ∂radial
public def Rulebook : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (J : ColdPrice (ZMod q)),
    ∀ (E : Type) [Finite E] [Nonempty E] (T : View Plane E), Nonempty (Rules J T)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.ComparisonSector ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
open OAI.NumberTheory.Transcendence.Tensor
variable {K L X I G ι : Type} [AddCommGroup G] [Finite ι]
public def read (a : Graded K L X I) (z : L → G)
    (s : ι → Finset Plane) : Graded K (Shares ι z) X I where
  label := a.label.read z s
  row := a.row
  tap := a.tap
  score := a.score
  coeff l := a.coeff l.base
private abbrev batch (z : L → G) {n : ℕ} {D : Type} (l : (Fin n → L) × D) : Fin n → G :=
  z ∘ l.1
private def interleave (ι : Type) [Finite ι] (z : L → G) (n : ℕ) (D : Type) :
    ((Fin n → Shares ι z) × D) ≃ Shares ι (batch (n := n) (D := D) z) where
  toFun x :=
    ⟨(fun j => (x.1 j).base, x.2), fun i j => (x.1 j).part i, by
      funext j
      rw [finsum_apply (Set.toFinite _) j]
      exact (x.1 j).sum_part⟩
  invFun y :=
    (fun j => ⟨y.base.1 j, fun i => y.part i j, by
      rw [← finsum_apply (Set.toFinite _) j, y.sum_part]; rfl⟩, y.base.2)
  left_inv _ := rfl
  right_inv _ := rfl
variable [Finite X] [Finite I]
variable (a : Graded K L X I) (z : L → G) (s : ι → Finset Plane)
private lemma sectorView_read (n : ℕ) (d : Deg X I) :
    (a.read z s).sectorView n d =
      ((a.sectorView n d).read (batch z) s).comap (interleave ι z n _) := by
  unfold sectorView
  rw [show (a.read z s).label = a.label.read z s from rfl, View.center_read]
  apply View.ext; intro v x y
  constructor
  · rintro ⟨hl, hd⟩
    exact ⟨⟨fun j => (hl j).1, hd⟩,
      fun h => funext fun i => funext fun j => congrFun ((hl j).2.1 h) i,
      fun i h => funext fun j => (hl j).2.2 i h⟩
  · rintro ⟨⟨hl, hd⟩, hc, hs⟩
    refine ⟨fun j => ⟨hl j, ?_, ?_⟩, hd⟩
    · exact fun h => funext fun i => congrFun (congrFun (hc h) i) j
    · exact fun i h => congrFun (hs i h) j
lemma pressure_add_baseline_le [FiniteRead] [Field K]
    [Finite L] [Finite G] [Nonempty ι] (p : ColdPrice K) :
    a.pressure p.toPrice + p.baseline G s ≤ (a.read z s).pressure p.toPrice := by
  refine pressure_add_le rfl fun n _ d => ?_
  have hb : p.baseline (Fin n → G) s = n * p.baseline G s := by
    rw [p.baseline_eq, p.baseline_eq, Nat.card_fun, Nat.card_fin, Nat.cast_pow,
      Real.log_pow, mul_assoc]
  rw [← hb]
  refine (p.le_cost_read (a.sectorView n d) (a.sector n d) (batch z) s).trans_eq ?_
  exact (p.cost_equiv (interleave ι z n _) (sectorView_read a z s n d).symm
    (fun _ => rfl)).symm
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open OAI.NumberTheory.Transcendence.Tensor
variable {K L X G ι : Type} [Field K] [AddCommGroup G] [Finite ι]
    (T : Bose K L X) (z : L → G) (s : ι → Finset Plane)
private lemma graded_read (t : ℝ) :
    ((T.comap Shares.base).setLabel (T.label.read z s)).graded t 1 =
      (T.graded t 1).read z s := by
  refine Graded.ext rfl rfl rfl rfl ?_
  funext l d
  change ((T.comap Shares.base).graded t 1).coeff l d = (T.graded t 1).coeff l.base d
  erw [graded_coeff, powers_comap]
  rfl
lemma press_add_baseline_le [FiniteRead] [Finite L] [Finite X]
    [Finite G] [Nonempty ι] (p : ColdPrice K) (t : ℝ) :
    T.press p.pricing t + p.baseline G s ≤
      ((T.comap Shares.base).setLabel (T.label.read z s)).press p.pricing t := by
  let U := T.map p.pricing.map
  change (U.graded t 1).pressure p.toPrice + _ ≤
    (((U.comap Shares.base).setLabel (U.label.read z s)).graded t 1).pressure p.toPrice
  rw [graded_read]
  exact Graded.pressure_add_baseline_le _ z s p
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Implementation ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
open OAI.NumberTheory.Transcendence.Tensor
variable {q : ℕ} {E α : Type}
public def Implements (X : Batch q E) (m : α → Mask) (x : α → E → ZMod q) : Prop :=
  ∀ i, ∃ f : PL, (x i, f) ∈ X ∧ ∃ δ > 0, ∀ P, (m i).profile P ≤ f P - δ
variable {X : Batch q E} {m : α → Mask} {x : α → E → ZMod q}
theorem Implements.mono (h : Implements X m x) {Y : Batch q E}
    (hXY : X ⊆ Y) : Implements Y m x := by
  intro i
  obtain ⟨f, hf, hδ⟩ := h i
  exact ⟨f, hXY hf, hδ⟩
theorem Implements.neg (h : Implements X m x) (hX : Good X) (i : α) :
    (m i).profile 0 < 0 := by
  obtain ⟨f, hf, δ, hδ, hb⟩ := h i
  exact (hb 0).trans_lt ((sub_lt_self _ hδ).trans_eq (hX.probes _ hf).zero)
open Filter Topology in
theorem Implements.margin [Finite α] (h : Implements X m x) :
    ∃ δ > 0, ∀ i, ∃ f : PL, (x i, f) ∈ X ∧ ∀ P, (m i).profile P ≤ f P - δ := by
  refine ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from eventually_mem_nhdsWithin).and
    (eventually_all.mpr ?_)).exists
  intro i
  obtain ⟨f, hf, δ, hδ, hb⟩ := h i
  filter_upwards [Ioc_mem_nhdsGT hδ] with ε hε
  exact ⟨f, hf, fun P ↦ (hb P).trans (sub_le_sub_left hε.2 _)⟩
theorem exists_mask (f : PL) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : Mask, (∀ P, f P - ε ≤ m.profile P) ∧ ∃ δ > 0, ∀ P, m.profile P ≤ f P - δ := by
  obtain ⟨m, hlo, hhi⟩ := Mask.exists_profile (f - PL.const (ε / 2)) (half_pos hε)
  refine ⟨m, fun P ↦ ?_, ε / 2, half_pos hε, fun P ↦ (hhi P).le⟩
  simpa only [PL.sub_apply, PL.const_apply, sub_sub, add_halves] using hlo P
variable [Fact q.Prime] [Finite E]
public def rates (J : ColdPrice (ZMod q)) (T : View Plane E) (X : Batch q E) : Set ℝ :=
  {v | ∃ t > 0, ∃ α : Type, ∃ _ : Finite α, ∃ m : α → Mask, ∃ x : α → E → ZMod q,
    Implements X m x ∧ v = J.pricing.maskPrice t T m x - J.center T}
variable {J : ColdPrice (ZMod q)} {T : View Plane E}
theorem rate_mem [Finite α] (J : ColdPrice (ZMod q)) (T : View Plane E)
    {t : ℝ} (ht : 0 < t) (h : Implements X m x) :
    J.pricing.maskPrice t T m x - J.center T ∈ rates J T X :=
  ⟨t, ht, α, inferInstance, m, x, h, rfl⟩
theorem rates_mono : Monotone (rates J T) := by
  rintro X Y hXY _ ⟨t, ht, α, _, m, x, h, rfl⟩
  exact rate_mem J T ht (h.mono hXY)
public def Tariff.Realizes (D : Tariff q T) (J : ColdPrice (ZMod q)) : Prop :=
  ∀ X, Good X → IsLUB (rates J T X) (D.cost X)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.ComparisonMain ===
section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Bose
variable {R E κ ι : Type} [CommRing R]
private lemma read_span {X} (T : Bose R E X) {s : Finset Plane} {z : E → R}
    (h : ∀ v ∈ s, T.label.center.Has v z) :
    T.Read (Signal.C z) (Profile.span s).toPL := by
  classical
  let u := insert (0 : Plane) s
  let f (v : Plane) := Pair.pl ⟨v, 0⟩
  refine (Read.sup' (s := u) (Finset.insert_nonempty ..) (f := f) ?_).mono ?_
  · refine fun v hv => .tap (.has ?_)
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact fun _ _ e => congrArg z (e.2 rfl)
    · exact h v hv
  · intro P
    rw [PL.sup'_apply]
    have hv (v) (hv : v ∈ u) := Finset.le_sup' (f := fun v => f v P) hv
    refine (Cell.support_hull_le s).mpr ⟨?_, ?_⟩
    · simpa only [f, Pair.pl_apply, Pair.mk_apply, inner_zero_left, add_zero, zero_add]
        using hv _ (Finset.mem_insert_self ..)
    · intro v hv'
      simpa only [f, Pair.pl_apply, Pair.mk_apply, add_zero, zero_add]
        using hv _ (Finset.mem_insert_of_mem hv')
private lemma read_lane [Finite ι] [Nonempty ι] (V : View Plane E)
    (z : E → κ → R) (s : ι → Finset Plane) (k : κ) :
    (Bose.empty R (V.read z s)).Read
      (Signal.C ((fun e => z e k) ∘ Shares.base)) (Profile.mask s).toPL := by
  let := Fintype.ofFinite ι
  have e : (fun e => z e k) ∘ Shares.base =
      ∑ i, fun l : Shares ι z => l.part i k := by
    funext l
    rw [Function.comp_apply, ← l.sum_part, finsum_eq_sum_of_fintype,
      Finset.sum_apply, Finset.sum_apply]
  rw [e, map_sum]
  refine .sum fun i _ => (read_span _ ?_).mono (Profile.mask_le s i)
  intro v hv _ _ h
  exact congrFun (V.has_read_part z s i v hv h.1) k
end Bose
namespace Probes.Tariff
variable [FiniteRead] [Mask.Law]
    {K E κ : Type} [Field K] [Finite E] [Nonempty E] [Finite κ]
    {T : View Plane E}
private lemma add_baseline_le_maskPrice
    {G α ι : Type} [AddCommGroup G] [Finite G] [Finite α] [Finite ι] [Nonempty ι]
    (J : ColdPrice K) {t : ℝ} (ht : 0 < t)
    {M : α → Mask} (hM : ∀ i, (M i).profile 0 < 0)
    (x : α → E → K) (z : E → G) (s : ι → Finset Plane) :
    J.pricing.maskPrice t T M x + J.baseline G s ≤
      J.pricing.maskPrice t (T.read z s) M (fun i => x i ∘ Shares.base) := by
  let := Fintype.ofFinite α
  have h := (T.maskBose M x).press_add_baseline_le z s J t
  rw [View.comap_maskBose] at h
  change _ ≤ ((T.read z s).maskBose M (fun i => x i ∘ Shares.base)).press _ _ at h
  rwa [J.pricing.press_maskBose ht _ hM, J.pricing.press_maskBose ht _ hM,
    ← EReal.coe_add, EReal.coe_le_coe_iff, add_right_comm, add_le_add_iff_right] at h
theorem cost_le_readCost
    {q : ℕ} [Fact q.Prime] {D : Tariff q T} {J : ColdPrice (ZMod q)}
    (h : D.Realizes J)
    (z : E → κ → ZMod q) {f : PL} {F : Profile}
    (hf : IsProbe f) (hF : ∀ P, f P ≤ F P) :
    D.cost (singleBand z f) ≤ J.readCost T z F := by
  obtain ⟨ι, _, _, s, rfl⟩ := F.exists_mask
  rw [J.readCost_mask]
  have hg := Good.singleBand z hf
  apply (h _ hg).2
  rintro _ ⟨t, ht, α, _, M, x, himpl, rfl⟩
  have hM := himpl.neg hg
  rw [Price.maskCost, sub_right_comm, sub_le_sub_iff_right, le_sub_iff_add_le]
  refine (add_baseline_le_maskPrice J ht hM x z s).trans ?_
  rw [← EReal.coe_le_coe_iff, J.pricing.coe_maskPrice ht _ hM]
  refine (Bose.normPress_le_base_of_read _ _ ht _ _ _ ?_).trans_eq
    ((Bose.Law.at_scale J.pricing ht).press_empty _)
  intro a
  obtain ⟨g, ⟨i, hi⟩, δ, hδ, he⟩ := himpl a
  obtain ⟨hx, rfl⟩ := Prod.mk.inj hi
  rw [← hx]
  exact ⟨_, Bose.read_lane T z s i, (hM a).trans_le ((Profile.mask s).nonneg 0), fun P =>
    (he P).trans ((sub_le_self _ hδ.le).trans (hF P))⟩
end Probes.Tariff
end OAI.NumberTheory.ExtendedRiemannHypothesis
open MeasureTheory Filter
open scoped RealInnerProductSpace Topology
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes.Tariff
variable [Mask.Law] {q : ℕ} [Fact q.Prime] {E κ : Type}
    [Finite E] [Nonempty E] [Finite κ] {T : View Plane E}
    {J : ColdPrice (ZMod q)} {D : Tariff q T}
    {v : Plane} {f : PL} {δ A : ℝ}
private theorem le_of_cover (h : D.Realizes J)
    (hf : IsProbe f) (hδ : 0 < δ) (hA : 0 < A)
    (hc : FrobCover q (fun P => f P - δ) v A)
    (x : E → κ → ZMod q) :
    J.center (T ⊔ View.copy v x) - J.center T ≤ D.cost (singleBand x f) := by
  let := Fintype.ofFinite κ
  let z (i) (e) := x e i
  obtain ⟨m, hlo, hhi⟩ := exists_mask f hδ
  have hcm := hc.mono hlo
  let M (_ : κ) := m
  have himpl : Implements (singleBand x f) M z := fun i =>
    ⟨f, singleBand_mem _ _ i, hhi⟩
  have hg := Good.singleBand x hf
  have hM := himpl.neg hg
  have htend : Tendsto (fun t : ℝ => Fintype.card κ * (A * q / t)) atTop (𝓝 0) := by
    simpa only [mul_zero, id_eq] using
      (tendsto_const_nhds.div_atTop (a := A * q) tendsto_id).const_mul (Fintype.card κ : ℝ)
  rw [sub_le_iff_le_add', ← add_zero (J.center T + _)]
  refine ge_of_tendsto (htend.const_add _) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  let g (V) := J.pricing.maskPrice t V M z
  have he : View.copy v x = View.join (fun i => View.copy v (z i)) :=
    View.ext fun _ _ _ => ⟨fun h i e => congrFun (h e) i,
      fun h e => funext fun i => h i e⟩
  calc
    J.center (T ⊔ View.copy v x)
        ≤ g (T ⊔ View.copy v x) := J.pricing.center_le_maskPrice ht _ hM z
    _ ≤ g T + ∑ _i : κ, (A * q / t) := by
      rw [he]
      refine View.price_join_le_add _ _ _ _ fun W _ i => ?_
      exact J.pricing.maskPrice_frob ht hM (W.read_maskBose M z i) hA hcm
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      refine add_le_add_left (sub_le_iff_le_add'.mp ?_) _
      exact (h _ hg).1 (rate_mem J T ht himpl)
theorem completion (h : D.Realizes J)
    {X} (hX : Good X)
    (x : E → κ → ZMod q) (v : Plane)
    {g : Plane → ℝ} (hg : Measurable g) (hg0 : ∀ P, 0 ≤ g P)
    (hd : ∀ i, (D.depth X).Has ((D.depth X).ι (fun e => x e i)) g)
    {ρ : PL} (hρ : ρ.Homog) (hp : ∀ P, P ≠ 0 → 0 < ρ P) :
    J.center (T ⊔ View.copy v x) - J.center T ≤ D.cost X +
      Nat.card κ * ∫ P in ρ ⁻¹' Set.Icc 1 q, max (⟪v, P⟫ - g P) 0 ∂radial := by
  have hq : (1 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
  simp_rw [max_comm _ (0 : ℝ)]
  refine le_shell_of_le_probe hq hρ hp
    (fun _ hU => radial_lt_top (by rwa [compl_compl])) v hg0 hg ?_
  intro f h0 hz hb δ hδ A hA hc
  simp_rw [max_comm (0 : ℝ)]
  have hf : IsProbe f := ⟨h0, hb, hz⟩
  exact (le_of_cover h hf hδ hA hc x).trans
    ((D.mono (hX.union (Good.singleBand x hf)) Set.subset_union_right).trans
      (D.inc_band hX hf x hg hg0 hd))
theorem extend [FiniteRead] (D : Tariff q T) (h : D.Realizes J) :
    Nonempty (Rules J T) :=
  ⟨{ toTariff := D
     compare := fun x _ hf _ hF => cost_le_readCost h x hf hF
     complete := fun hX _ _ x _ hg hg0 hd v _ hρ hp =>
       completion h hX x v hg hg0 hd hρ hp }⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes.Tariff
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Convex ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
open OAI.NumberTheory.Transcendence.Tensor
variable [Mask.Law] {q : ℕ} [Fact q.Prime] {E : Type} [Finite E] [Nonempty E]
variable {J : ColdPrice (ZMod q)} {T : View Plane E}
theorem cost_le_convex {Z X Y : Batch q E} {cZ cX cY u v : ℝ}
    (hz : Good Z)
    (hZ : IsLUB (rates J T Z) cZ)
    (hX : IsLUB (rates J T X) cX)
    (hY : IsLUB (rates J T Y) cY)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1)
    (h : ∀ z ∈ Z, ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ u * b + v * c = 1 ∧
      (z.1, b • z.2) ∈ X ∧ (z.1, c • z.2) ∈ Y) :
    cZ ≤ u * cX + v * cY := by
  apply hZ.2
  rintro _ ⟨t, ht, α, _, m, x, hm, rfl⟩
  obtain ⟨δ, hδ, hmargin⟩ := hm.margin
  choose f hf hmf using hmargin
  choose b c hb hc he hbX hcY using fun i ↦ h _ (hf i)
  have mem {S : Batch q E} {r : α → ℝ} (hr : ∀ i, 0 < r i)
      (hS : ∀ i, (x i, r i • f i) ∈ S) :
      J.pricing.maskPrice t T (fun i ↦ (m i).scale (r i) (hr i)) x - J.center T ∈ rates J T S := by
    refine rate_mem J T ht fun i ↦ ⟨_, hS i, _, mul_pos (hr i) hδ, fun P ↦ ?_⟩
    rw [Mask.scale_profile_apply, PL.smul_apply, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (hmf i P) (hr i).le
  apply le_trans _ (add_le_add
    (mul_le_mul_of_nonneg_left (hX.1 (mem hb hbX)) hu)
    (mul_le_mul_of_nonneg_left (hY.1 (mem hc hcY)) hv))
  rw [mul_sub, mul_sub, sub_add_sub_comm, ← add_mul, hs, one_mul]
  exact sub_le_sub_right (Pricing.maskPrice_le_scale J.pricing ht T (hm.neg hz) x
    hu hv hs hb hc he) _
theorem cost_convex_band {cost : Batch q E → ℝ}
    (hc : ∀ X, Good X → IsLUB (rates J T X) (cost X))
    {X} (hX : Good X) {f : PL} (hf : IsProbe f)
    {i : Type} [Finite i] (x : E → i → ZMod q) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t ↦ cost (X ∪ singleBand x (t • f))) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro b hb c hc' u v hu hv hs
  let a := u * b + v * c
  have ha : 0 < a := convex_Ioi _ hb hc' hu hv hs
  have good {t : ℝ} (ht : 0 < t) := hX.union (Good.singleBand x (hf.smul ht.le))
  refine cost_le_convex (good ha) (hc _ (good ha)) (hc _ (good hb)) (hc _ (good hc'))
    hu hv hs ?_
  rintro z (hz | ⟨j, rfl⟩)
  · refine ⟨1, 1, one_pos, one_pos, by simpa, ?_, ?_⟩
    all_goals rw [one_smul]; exact Or.inl hz
  · refine ⟨b / a, c / a, div_pos hb ha, div_pos hc' ha, ?_, Or.inr ?_, Or.inr ?_⟩
    · rw [← mul_div_assoc, ← mul_div_assoc v, ← add_div, div_self ha.ne']
    all_goals
      simp only [smul_smul, div_mul_cancel₀ _ ha.ne']
      exact singleBand_mem _ _ _
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Reach ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
open OAI.NumberTheory.Transcendence.Tensor
variable {R E I J : Type} [CommRing R]
public def Reach (W : Bose R E I) (x : Signal R E I) (f : Plane → ℝ) (ε : ℝ) : Prop :=
  x = 0 ∨ ∃ v : PL, W.Read x v ∧ ∀ P, max (f P) 0 ≤ v P + ε
namespace Reach
variable {W : Bose R E I} {x y : Signal R E I} {f g : Plane → ℝ} {ε δ : ℝ}
theorem zero : Reach W 0 f ε := .inl rfl
theorem rename (hx : Reach W x f ε)
    {V : Bose R E J} {e : I → J} (h : W.Embeds V e) :
    Reach V (Signal.rename e x) f ε := by
  rcases hx with rfl | ⟨v, hr, hv⟩
  · rw [map_zero]; exact zero
  · exact .inr ⟨v, h.read hr, hv⟩
theorem relax (hx : Reach W x f ε) (h : ε ≤ δ) : Reach W x f δ := by
  rcases hx with rfl | ⟨v, hr, hv⟩
  · exact zero
  · exact .inr ⟨v, hr, fun P ↦ (hv P).trans (add_le_add_right h _)⟩
theorem lower (hx : Reach W x f ε) (h : ∀ P, g P ≤ max (f P) 0) : Reach W x g ε := by
  rcases hx with rfl | ⟨v, hr, hv⟩
  · exact zero
  · exact .inr ⟨v, hr, fun P ↦ (max_le (h P) (le_max_right _ _)).trans (hv P)⟩
theorem sup (hf : Reach W x f ε) (hg : Reach W x g ε) :
    Reach W x (f ⊔ g) ε := by
  rcases hf with rfl | ⟨v, hr, hv⟩
  · exact zero
  rcases hg with rfl | ⟨u, hs, hu⟩
  · exact zero
  refine .inr ⟨_, hr.sup hs, fun P ↦ ?_⟩
  rw [PL.sup_apply, ← max_add_add_right]
  exact max_le
    (max_le_max ((le_max_left _ _).trans (hv P)) ((le_max_left _ _).trans (hu P)))
    (le_max_of_le_left ((le_max_right _ _).trans (hv P)))
theorem smul (hx : Reach W x f ε) (c : R) : Reach W (c • x) f ε := by
  rcases hx with rfl | ⟨v, hr, hv⟩
  · rw [smul_zero]; exact zero
  · exact .inr ⟨v, hr.smul c, hv⟩
theorem add_same (hx : Reach W x f ε) (hy : Reach W y f ε) :
    Reach W (x + y) f ε := by
  rcases hx with rfl | ⟨v, hr, hv⟩
  · rwa [zero_add]
  rcases hy with rfl | ⟨u, hs, hu⟩
  · rw [add_zero]
    exact .inr ⟨v, hr, hv⟩
  refine .inr ⟨_, hr.add hs, fun P ↦ ?_⟩
  rw [PL.inf_apply, ← min_add_add_right]
  exact le_min (hv P) (hu P)
theorem sum {α : Type*} [Fintype α] {z : α → Signal R E I}
    (h : ∀ a, Reach W (z a) f ε) : Reach W (∑ a, z a) f ε :=
  Finset.sum_induction _ (fun x ↦ Reach W x f ε)
    (fun _ _ ↦ add_same) zero (fun a _ ↦ h a)
theorem genuine {z : E → R} {v : PL} (hr : W.Read (Signal.C z) v)
    (hε : 0 ≤ ε) (hf : ∀ P, f P ≤ v P + ε) :
    Reach W (Signal.C z) f ε := by
  have h₀ : W.Read (Signal.C z) 0 := by
    rw [← Pair.pl_zero]; exact .tap (.center z)
  refine .inr ⟨_, hr.sup h₀, fun P ↦ ?_⟩
  rw [PL.sup_apply, PL.zero_apply, ← max_add_add_right]
  exact max_le_max (hf P) (by simpa)
theorem read (hx : Reach W x f ε) (u : PL) :
    ∃ v : PL, W.Read x v ∧ ∀ P, min (f P) (u P) ≤ v P + ε := by
  rcases hx with rfl | ⟨v, hr, hv⟩
  · refine ⟨u - PL.const ε, .zero _, fun P ↦ ?_⟩
    simp
  · exact ⟨v, hr, fun P ↦
      ((min_le_left _ _).trans (le_max_left _ _)).trans (hv P)⟩
theorem frob (hx : Reach W x f ε) (q j : ℕ) [Fact q.Prime] [CharP R q] :
    Reach W (x ^ q ^ j) (fun P ↦ (q : ℝ) ^ j * f (((q : ℝ) ^ j)⁻¹ • P))
      ((q : ℝ) ^ j * ε) := by
  have hq := (Fact.out : q.Prime).pos
  have h : 0 ≤ (q : ℝ) ^ j := by positivity
  rcases hx with rfl | ⟨v, hr, hv⟩
  · rw [zero_pow (by positivity)]; exact zero
  · refine .inr ⟨_, hr.frob q j, fun P ↦ ?_⟩
    rw [PL.rescale_apply, div_inv_eq_mul, mul_comm (v _), ← mul_add]
    simpa only [mul_max_of_nonneg _ _ h, mul_zero] using
      mul_le_mul_of_nonneg_left (hv (((q : ℝ) ^ j)⁻¹ • P)) h
end Reach
public def TapReach (W : Bose R E I) (x : Signal R E I) (f : Plane → ℝ) (ε : ℝ) : Prop :=
  ∃ v : PL, W.Tapped x v ∧ ∀ P, max (f P) 0 ≤ v P + ε
namespace TapReach
variable {W : Bose R E I} {x y : Signal R E I} {f g : Plane → ℝ} {ε δ : ℝ}
theorem reach (hx : TapReach W x f ε) : Reach W x f ε := by
  obtain ⟨v, hr, hv⟩ := hx
  exact .inr ⟨v, hr.read, hv⟩
theorem rename (hx : TapReach W x f ε)
    {V : Bose R E J} {e : I → J} (h : W.Embeds V e) :
    TapReach V (Signal.rename e x) f ε := by
  obtain ⟨v, hr, hv⟩ := hx
  exact ⟨v, h.tapped hr, hv⟩
theorem mul (hx : TapReach W x f ε) (hy : TapReach W y g δ) {k : Plane → ℝ}
    (hk : ∀ P Q, k (P + Q) ≤ f P + g Q) :
    TapReach W (x * y) k (ε + δ) := by
  obtain ⟨v, hr, hv⟩ := hx
  obtain ⟨u, hs, hu⟩ := hy
  have h (P Q) : max (k (P + Q)) 0 ≤ v P + u Q + (ε + δ) := by
    rw [add_add_add_comm]
    exact le_trans (max_le
      ((hk P Q).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      (add_nonneg (le_max_right _ _) (le_max_right _ _))) (add_le_add (hv P) (hu Q))
  have hc : v.FiniteConv u := ⟨-(ε + δ), fun P ↦
    neg_le_iff_add_nonneg.mpr ((le_max_right _ _).trans (h P (-P)))⟩
  refine ⟨_, hr.mul hs hc, fun R ↦ ?_⟩
  obtain ⟨P, Q, rfl, e⟩ := hc.attain R
  rw [e]
  exact h P Q
end TapReach
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Future ===
section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
variable {R E I J K : Type} [CommRing R]
variable {W : Bose R E I} {V : Bose R E J} {U : Bose R E K}
public abbrev Future (W : Bose R E I) (V : Bose R E J) (e : I → J) : Prop :=
  W.Path V e 0
namespace Future
theorem refl (W : Bose R E I) : Future W W id := Bose.Path.refl W le_rfl
theorem trans {e : I → J} {d : J → K}
    (h : Future W V e) (g : Future V U d) : Future W U (d ∘ e) := by
  simpa only [add_zero] using Bose.Path.trans h g
private theorem mask {x : Signal R E I} {v : PL} (hr : W.Read x v) (m : Mask)
    (hm : ∀ P, m.profile P < v P) : Future W (W.mask m x) Sum.inl := by
  have hz (P) : (m.profile P - v P)⁺ = 0 := posPart_eq_zero.mpr (sub_nonpos.mpr (hm P).le)
  exact Bose.Path.mask m hr (hm 0) fun t _ ↦ by simp [hz]
end Future
namespace Reach
variable {x y : Signal R E I} {f g : Plane → ℝ} {ε δ : ℝ}
private theorem decompose (hx : Reach W x f ε) (h : ε < δ)
    {α : Type} [Finite α] [Nonempty α] (p : α → PL) (hp : ∀ P, ∃ i, p i P ≤ 0) :
    ∃ (J : Type) (V : Bose R E J) (e : I → J), Future W V e ∧
      ∃ β : Type, ∃ _ : Fintype β, ∃ z : β → Signal R E J,
        (∑ b, z b) = Signal.rename e x ∧
        ∀ b, ∃ i, TapReach V (z b) (fun P ↦ f P + p i P) δ := by
  rcases hx with rfl | ⟨v, hr, hv⟩
  · exact ⟨_, W, id, .refl W, Empty, inferInstance, Empty.elim, by simp, by simp⟩
  obtain ⟨m, group, hlo, hhi⟩ := Mask.exists_approx (fun i ↦ v + (p i ⊔ 0)) (sub_pos.mpr h)
  have hm (P) : m.profile P < v P := by
    obtain ⟨i, hi⟩ := hp P
    simpa [hi] using hhi i P
  refine ⟨_, W.mask m x, _, .mask hr m hm, _, inferInstance, m.share Sum.inr _,
    m.sum_share .., fun b ↦ ⟨group b, m.clause b, ?_, fun P ↦ ?_⟩⟩
  · exact (W.applied_mask m x).tappedShare b
  · calc
      _ ≤ max (f P) 0 + max (p (group b) P) 0 :=
        max_le (add_le_add (le_max_left ..) (le_max_left ..))
          (add_nonneg (le_max_right ..) (le_max_right ..))
      _ ≤ _ := by
        have hb := hlo b P
        rw [PL.add_apply, PL.sup_apply, PL.zero_apply] at hb
        linarith only [hv P, hb]
theorem split (hx : Reach W x f ε) (h : ε < δ)
    (p q : PL) (hp : ∀ P, min (p P) (q P) ≤ 0) :
    ∃ (J : Type) (V : Bose R E J) (e : I → J), Future W V e ∧
      ∃ y, Reach V y (fun P ↦ f P + p P) δ ∧
        Reach V (Signal.rename e x - y) (fun P ↦ f P + q P) δ := by
  let r : Bool → PL := fun b ↦ if b then p else q
  have hr (P) : ∃ i, r i P ≤ 0 := (min_le_iff.mp (hp P)).elim
    (fun h ↦ ⟨true, h⟩) (fun h ↦ ⟨false, h⟩)
  obtain ⟨J, V, e, he, β, _, z, hsum, hz⟩ := hx.decompose h r hr
  choose i hi using hz
  refine ⟨_, V, e, he, ∑ b, if i b then z b else 0, sum fun b ↦ ?_, ?_⟩
  · cases hb : i b
    · exact zero
    · exact (hb ▸ hi b).reach
  rw [← hsum, ← Finset.sum_sub_distrib]
  refine sum fun b ↦ ?_
  cases hb : i b
  · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
    exact (hb ▸ hi b).reach
  · simpa only [↓reduceIte, sub_self] using zero
theorem mul (hx : Reach W x f ε) (hy : Reach W y g ε)
    (h : ε < δ / 2) {k : Plane → ℝ}
    (hk : ∀ P Q, k (P + Q) ≤ f P + g Q) :
    ∃ (J : Type) (V : Bose R E J) (e : I → J), Future W V e ∧
      Reach V (Signal.rename e (x * y)) k δ := by
  have hp : ∀ P, ∃ _ : Unit, (0 : PL) P ≤ 0 := fun _ ↦ ⟨(), le_rfl⟩
  obtain ⟨J, V, e, he, β, _, a, ea, ha⟩ := hx.decompose h (fun _ ↦ 0) hp
  obtain ⟨K, U, d, hd, γ, _, b, eb, hb⟩ :=
    (hy.rename he.embeds).decompose h (fun _ ↦ 0) hp
  simp only [exists_const, PL.zero_apply, add_zero] at ha hb
  refine ⟨_, U, _, he.trans hd, ?_⟩
  rw [map_mul, ← Signal.rename_rename, ← ea, map_sum,
      ← Signal.rename_rename, ← eb, Finset.sum_mul]
  apply sum
  intro i
  rw [Finset.mul_sum]
  refine sum fun j ↦ ?_
  simpa only [add_halves] using (((ha i).rename hd.embeds).mul (hb j) hk).reach
end Reach
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Forced ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
variable {q : ℕ} {E I J : Type}
public structure Based (T : View Plane E) (X : Batch q E)
    (W : Bose (ZMod q) E I) (ε : ℝ) : Prop where
  label : T.center ≤ W.label.center
  reach : ∀ z ∈ X, Reach W (Signal.C z.1) z.2 ε
public def Forced (T : View Plane E) (X : Batch q E) (x : E → ZMod q) (f : Plane → ℝ) : Prop :=
  ∀ δ > 0, ∃ ε > 0,
    ∀ {I : Type} (W : Bose (ZMod q) E I), Based T X W ε →
      ∃ (J : Type) (V : Bose (ZMod q) E J) (e : I → J),
        Future W V e ∧ Reach V (Signal.C x) f δ
variable {T : View Plane E} {X : Batch q E} {ε δ : ℝ}
  {W : Bose (ZMod q) E I} {V : Bose (ZMod q) E J}
  {x : E → ZMod q}
theorem Based.relax (h : Based T X W ε) (hle : ε ≤ δ) : Based T X W δ :=
  ⟨h.label, fun z hz ↦ (h.reach z hz).relax hle⟩
theorem Based.future (h : Based T X W ε) {e : I → J} (he : Future W V e) :
    Based T X V ε := by
  refine ⟨h.label.trans he.embeds.label, fun z hz ↦ ?_⟩
  simpa only [Signal.rename_C] using (h.reach z hz).rename he.embeds
theorem Forced.mono {f : Plane → ℝ} (h : Forced T X x f)
    {Y} (hXY : X ⊆ Y) : Forced T Y x f := by
  intro δ hδ
  obtain ⟨ε, hε, hf⟩ := h δ hδ
  exact ⟨ε, hε, fun W hW ↦ hf W ⟨hW.label, fun z hz ↦ hW.reach z (hXY hz)⟩⟩
theorem Forced.request {f : PL} (h : (x, f) ∈ X) : Forced T X x f :=
  fun δ hδ ↦ ⟨δ, hδ, fun W hW ↦ ⟨_, W, _, .refl _, hW.reach _ h⟩⟩
theorem Forced.holds [Finite E] {s : Plane} (h : T.center.Holds s x) :
    Forced T X x (fun P ↦ ⟪s, P⟫) := by
  intro δ hδ
  refine ⟨δ, hδ, fun W hW ↦ ⟨_, W, _, .refl _, ?_⟩⟩
  refine .genuine (.tap (.holds (h.mono hW.label))) hδ.le ?_
  simpa using hδ.le
theorem Forced.bottom [Finite E] (T : View Plane E) (X : Batch q E) (x : E → ZMod q) :
    Forced T X x 0 := by
  change Forced T X x (fun _ ↦ 0)
  simpa using (holds (X := X) (T.holds_zero x))
public structure Slot (T : View Plane E) (X : Batch q E) where
  x : E → ZMod q
  f : Plane → ℝ
  forced : Forced T X x f
  left : PL
  right : PL
  disj : ∀ P, min (left P) (right P) ≤ 0
public def Slot.Filled (s : Slot T X) (W : Bose (ZMod q) E I)
    (y : Signal (ZMod q) E I) (ε : ℝ) : Prop :=
  Reach W y (fun P ↦ s.f P + s.left P) ε ∧
    Reach W (Signal.C s.x - y) (fun P ↦ s.f P + s.right P) ε
variable {s : Slot T X} {y : Signal (ZMod q) E I}
theorem Slot.Filled.relax (h : s.Filled W y ε) (hle : ε ≤ δ) : s.Filled W y δ :=
  ⟨h.1.relax hle, h.2.relax hle⟩
theorem Slot.Filled.rename (h : s.Filled W y ε) {e : I → J} (he : Future W V e) :
    s.Filled V (Signal.rename e y) ε := by
  refine ⟨h.1.rename he.embeds, ?_⟩
  simpa only [map_sub, Signal.rename_C] using h.2.rename he.embeds
theorem fill_many (σ : Finset (Slot T X)) (hδ : 0 < δ) :
    ∃ ε > 0, ∀ {I : Type} (W : Bose (ZMod q) E I), Based T X W ε →
      ∃ (J : Type) (V : Bose (ZMod q) E J) (e : I → J),
        Future W V e ∧ ∀ s ∈ σ, ∃ y, s.Filled V y δ := by
  classical
  induction σ using Finset.induction_on with
  | empty =>
    exact ⟨δ, hδ, fun W _ ↦ ⟨_, W, _, .refl _, by simp⟩⟩
  | @insert s σ _ ih =>
    obtain ⟨ε, hε, hf⟩ := s.forced (δ / 2) (half_pos hδ)
    obtain ⟨η, hη, hall⟩ := ih
    refine ⟨min ε η, lt_min hε hη, ?_⟩
    intro I W hW
    obtain ⟨J, V, e, he, hr⟩ := hf W (hW.relax (min_le_left ..))
    obtain ⟨K, U, d, hd, y, h₁, h₂⟩ := hr.split (half_lt_self hδ) s.left s.right s.disj
    rw [Signal.rename_C] at h₂
    have hy : s.Filled U y δ := ⟨h₁, h₂⟩
    obtain ⟨L, Z, g, hg, hσ⟩ := hall U ((hW.future (he.trans hd)).relax (min_le_right ..))
    refine ⟨_, Z, _, (he.trans hd).trans hg, ?_⟩
    rw [Finset.forall_mem_insert]
    exact ⟨⟨_, hy.rename hg⟩, hσ⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end

namespace OAI.ERH
public def _m10 : Prop := ∀ (R K L L' X : Type) [CommRing R] [Field K] (P : OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing R K) (t : ℝ) [OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.Law] [Finite L] [Finite L'] [Finite X] (T : OAI.NumberTheory.ExtendedRiemannHypothesis.Bose R L X) (e : L' ≃ L) (w : OAI.NumberTheory.ExtendedRiemannHypothesis.BoseWeight K L X), (T.comap e).press P t (OAI.NumberTheory.ExtendedRiemannHypothesis.BoseWeight.comap e w) = T.press P t w
end OAI.ERH

namespace OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.ERH._m10
def H2 : Prop := OAI.ERH._m1 → OAI.ERH._m2 → OAI.ERH._m3 → OAI.ERH._m4 → OAI.ERH._m5 → OAI.ERH._m6 → OAI.ERH._m7 → OAI.ERH._m8 → OAI.ERH._m9 → OAI.ERH._m10 → ∀ (K : Type) [Field K] [NumberField K], ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧ (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧ (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)

theorem main : H1 → H2 → OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 => h2 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 h1

end OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
