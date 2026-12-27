import OMAReductions.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Increment ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
open OAI.NumberTheory.Transcendence.Tensor MeasureTheory
variable {q : ℕ} {E : Type}
private theorem exists_based {X : Batch q E} (hX : X.Finite)
    (T : View Plane E) {ε : ℝ} (hε : 0 < ε) :
    ∃ α : Type, ∃ _ : Finite α, ∃ m : α → Mask, ∃ y : α → E → ZMod q,
      Implements X m y ∧ Based T X (T.maskBose m y) ε := by
  have : Finite X := hX
  choose m lo hi using fun i : X ↦ exists_mask i.1.2 hε
  let y := fun i : X ↦ i.1.1
  refine ⟨_, inferInstance, m, y, fun i ↦ ⟨_, i.2, hi i⟩, le_rfl, fun z hz ↦
    Reach.genuine (T.read_maskBose m y ⟨z, hz⟩) hε.le ?_⟩
  exact fun P ↦ sub_le_iff_le_add.mp (lo ⟨z, hz⟩ P)
variable [Fact q.Prime] [Finite E] [Mask.Law]
variable {T : View Plane E} {X : Batch q E} {x : E → ZMod q} {f : PL} {g : Plane → ℝ}
private theorem normPress_bound (J : ColdPrice (ZMod q)) {t : ℝ} (ht : 0 < t)
    {I α : Type} [Finite I] [Finite α]
    {V : Bose (ZMod q) E I} {m : α → Mask} {y : α → E → ZMod q}
    {δ ε : ℝ} (h : ε < δ)
    (hf : IsProbe f) (hg : Measurable g) (hg0 : ∀ P, 0 ≤ g P)
    (hV : Based T X V ε)
    (hx : Reach V (Signal.C x) g ε)
    (hm : ∀ i, ∃ v : PL, (y i, v) ∈ insert (x, f) X ∧ ∀ P, (m i).profile P ≤ v P - δ) :
    V.normPress J.pricing t m (fun i ↦ Signal.C (y i)) ≤
      V.press J.pricing t + (↑(∫ P, max (f P - g P) 0 ∂radial) : EReal) := by
  let b (P : Plane) := max (f P - g P) 0
  have hb : Integrable b radial := hf.integrable_deficit hg hg0
  have hb0 (P) : 0 ≤ b P := le_max_right ..
  have hb' : Integrable b (bose t) := hb.mono_measure (bose_le_radial t)
  have hi : ∑ _ : Unit, ∫ P, b P ∂bose t ≤ ∫ P, b P ∂radial := by
    simpa using integral_mono_measure (bose_le_radial t) (.of_forall hb0) hb
  apply le_trans _ (add_le_add_right (EReal.coe_le_coe hi) _)
  refine V.normPress_le_base_budget J.pricing ht _ m _ (fun _ : Unit ↦ Signal.C x)
    (fun _ ↦ hb') (fun _ ↦ hb0) ?_
  intro i
  obtain ⟨v, hv, hlow⟩ := hm i
  rcases Set.mem_insert_iff.mp hv with heq | hvX
  · obtain ⟨hy, hvf⟩ := Prod.mk.inj heq
    subst f
    obtain ⟨u, hr, hu⟩ := hx.read v
    have hpay (P) : (m i).profile P < u P + b P := by
      have hbP : v P - b P ≤ min (g P) (v P) :=
        le_min (sub_le_comm.mpr (le_max_left ..)) (sub_le_self _ (hb0 P))
      linarith only [hbP, hlow P, hu P, h]
    rw [hy]
    refine ⟨u, hr, ?_, Or.inr ⟨(), rfl, fun P ↦ (hpay P).le⟩⟩
    simpa [b, hf.zero, hg0] using hpay 0
  · obtain ⟨u, hr, hu⟩ := (hV.reach _ hvX).read v
    change ∀ P, min (v P) (v P) ≤ _ at hu
    simp only [min_self] at hu
    have hfree (P) : (m i).profile P < u P := by linarith only [hu P, hlow P, h]
    exact ⟨u, hr, hfree 0, .inl fun P ↦ (hfree P).le⟩
theorem insert_bound [Nonempty E] {J : ColdPrice (ZMod q)} (hX : Good X)
    (hf : IsProbe f) (hg : Measurable g) (hg0 : ∀ P, 0 ≤ g P)
    (hx : Forced T X x g)
    {c : ℝ} (hc : c ∈ upperBounds (rates J T X)) :
    c + ∫ P, max (f P - g P) 0 ∂radial ∈ upperBounds (rates J T (insert (x, f) X)) := by
  let d := ∫ P, max (f P - g P) 0 ∂radial
  rintro _ ⟨t, ht, α, _, m, y, hm, rfl⟩
  obtain ⟨δ, hδ, hmargin⟩ := hm.margin
  obtain ⟨ε, hε, hforce⟩ := hx _ (half_pos hδ)
  obtain ⟨β, _, n, z, hn, hW⟩ := exists_based hX.finite T (lt_min hε (half_pos hδ))
  let W := T.maskBose n z
  obtain ⟨I, V, e, he, hr⟩ := hforce W (hW.relax (min_le_left ..))
  have hV := (hW.future he).relax (min_le_right ..)
  have : Finite I := he.finite
  have hw : W.normPress J.pricing t m (fun i ↦ Signal.C (y i)) ≤ W.press J.pricing t + ↑d := by
    rw [← zero_add (d : EReal), ← EReal.coe_zero]
    apply he.normPress_le ht
    simp only [Signal.rename_C]
    exact normPress_bound J ht (half_lt_self hδ) hf hg hg0 hV hr hmargin
  have hp : J.pricing.maskPrice t T m y ≤ J.pricing.maskPrice t T n z + d := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add,
      Pricing.coe_maskPrice _ ht T (hm.neg (hX.insert _ hf)),
      Pricing.coe_maskPrice _ ht T (hn.neg hX)]
    apply Bose.normPress_compare _ _ ht
    simpa only [Signal.rename_C, map_one] using hw
  change _ ≤ c + d
  linarith only [hp, hc (rate_mem J T ht hn)]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Model ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
open OAI.NumberTheory.Transcendence.Tensor
variable {q : ℕ} {E I J : Type} {T : View Plane E} {X : Batch q E}
namespace Model
public abbrev Poly (T : View Plane E) (X : Batch q E) :=
  MvPolynomial (Slot T X) (E → ZMod q)
public abbrev Eval (T : View Plane E) (X : Batch q E) (I : Type) :=
  Poly T X →ₐ[ZMod q] Signal (ZMod q) E I
public structure Valid (W : Bose (ZMod q) E I) (φ : Eval T X I)
    (σ : Finset (Slot T X)) (ε : ℝ) : Prop where
  based : Based T X W ε
  constant (x) : φ (MvPolynomial.C x) = Signal.C x
  fill (s) : s ∈ σ → s.Filled W (φ (MvPolynomial.X s)) ε
variable {W : Bose (ZMod q) E I} {V : Bose (ZMod q) E J}
  {φ : Eval T X I} {σ τ : Finset (Slot T X)} {ε δ : ℝ}
theorem Valid.relax (h : Valid W φ σ ε) (hσ : τ ⊆ σ) (hle : ε ≤ δ) :
    Valid W φ τ δ :=
  ⟨h.based.relax hle, h.constant, fun s hs ↦ (h.fill s (hσ hs)).relax hle⟩
theorem Valid.future (h : Valid W φ σ ε) {e : I → J} (he : Future W V e) :
    Valid V ((Signal.rename e).comp φ) σ ε := by
  refine ⟨h.based.future he, fun x ↦ ?_, fun s hs ↦ (h.fill s hs).rename he⟩
  rw [AlgHom.comp_apply, h.constant, Signal.rename_C]
theorem valid_of_filled (h : Based T X W ε) (hσ : ∀ s ∈ σ, ∃ y, s.Filled W y ε) :
    ∃ φ, Valid W φ σ ε := by
  choose! z hz using hσ
  refine ⟨MvPolynomial.aevalTower Signal.C z, h, MvPolynomial.aevalTower_C _ _,
    fun s hs ↦ ?_⟩
  rw [MvPolynomial.aevalTower_X]
  exact hz s hs
public abbrev Claim (T : View Plane E) (X : Batch q E) :=
  {I : Type} → Bose (ZMod q) E I → Eval T X I → Prop
public def Can (P : Claim T X) : Prop :=
  ∃ σ, ∃ ε > 0, ∀ {I : Type} (W : Bose (ZMod q) E I) (φ : Eval T X I),
    Valid W φ σ ε →
      ∃ (J : Type) (V : Bose (ZMod q) E J) (e : I → J),
        Future W V e ∧ P V ((Signal.rename e).comp φ)
variable {P Q : Claim T X}
theorem comp_comp {K : Type} (φ : Eval T X I) (e : I → J) (d : J → K) :
    (Signal.rename (d ∘ e)).comp φ = (Signal.rename d).comp ((Signal.rename e).comp φ) :=
  AlgHom.ext fun _ ↦ (Signal.rename_rename ..).symm
theorem Can.now (σ : Finset (Slot T X)) (hε : 0 < ε)
    (h : ∀ {I} (W : Bose (ZMod q) E I) (φ : Eval T X I), Valid W φ σ ε → P W φ) :
    Can P :=
  ⟨σ, ε, hε, fun W _ hv ↦ ⟨_, W, id, .refl W, h W _ (hv.future (.refl W))⟩⟩
theorem Can.imp (hp : Can P)
    (h : ∀ {I} (W : Bose (ZMod q) E I) (φ : Eval T X I), P W φ → Q W φ) :
    Can Q := by
  obtain ⟨σ, ε, hε, hp⟩ := hp
  refine ⟨σ, ε, hε, ?_⟩
  intro I W φ hv
  obtain ⟨J, V, e, he, hP⟩ := hp W φ hv
  exact ⟨J, V, e, he, h V _ hP⟩
variable {p r : Poly T X} {f g k : Plane → ℝ}
public def Deep (p : Poly T X) (f : Plane → ℝ) : Prop :=
  ∀ δ > 0, Can (fun W φ ↦ Reach W (φ p) f δ)
theorem Deep.both (hp : Deep p f) (hr : Deep r g) (hδ : 0 < δ) :
    Can (fun W φ ↦ Reach W (φ p) f δ ∧ Reach W (φ r) g δ) := by
  classical
  obtain ⟨σ, ε, hε, hp⟩ := hp δ hδ
  obtain ⟨τ, η, hη, hr⟩ := hr δ hδ
  refine ⟨σ ∪ τ, min ε η, lt_min hε hη, ?_⟩
  intro I W φ hv
  obtain ⟨J, V, e, he, h₁⟩ := hp W φ
    (hv.relax Finset.subset_union_left (min_le_left ..))
  obtain ⟨K, U, d, hd, h₂⟩ := hr V _
    ((hv.future he).relax Finset.subset_union_right (min_le_right ..))
  refine ⟨K, U, _, he.trans hd, ?_⟩
  rw [comp_comp]
  exact ⟨h₁.rename hd.embeds, h₂⟩
theorem deep_C_iff {x : E → ZMod q} :
    Deep (T := T) (X := X) (MvPolynomial.C x) f ↔ Forced T X x f := by
  constructor
  · intro h δ hδ
    obtain ⟨σ, ε, hε, hc⟩ := h δ hδ
    obtain ⟨η, hη, hfill⟩ := fill_many σ hε
    refine ⟨min ε η, lt_min hε hη, ?_⟩
    intro I W hW
    obtain ⟨J, V, e, he, hσ⟩ := hfill W (hW.relax (min_le_right ..))
    obtain ⟨φ, hv⟩ := valid_of_filled ((hW.future he).relax (min_le_left ..)) hσ
    obtain ⟨K, U, d, hd, hr⟩ := hc V φ hv
    rw [(hv.future hd).constant] at hr
    exact ⟨K, U, _, he.trans hd, hr⟩
  · intro h δ hδ
    obtain ⟨ε, hε, hx⟩ := h δ hδ
    refine ⟨∅, ε, hε, ?_⟩
    intro I W φ hv
    obtain ⟨J, V, e, he, hr⟩ := hx W hv.based
    refine ⟨J, V, e, he, ?_⟩
    dsimp only
    rwa [(hv.future he).constant]
theorem Deep.zero : Deep (0 : Poly T X) f := by
  intro δ hδ
  refine Can.now ∅ hδ fun W φ _ ↦ ?_
  rw [map_zero]
  exact Reach.zero
theorem Deep.lower (hp : Deep p f) (h : ∀ P, g P ≤ max (f P) 0) : Deep p g :=
  fun δ hδ ↦ (hp δ hδ).imp fun _ _ h₁ ↦ h₁.lower h
theorem Deep.mono (hp : Deep p f) (h : ∀ P, g P ≤ f P) : Deep p g :=
  hp.lower fun P ↦ le_max_of_le_left (h P)
theorem Deep.sup (hf : Deep p f) (hg : Deep p g) : Deep p (f ⊔ g) :=
  fun _ hδ ↦ (hf.both hg hδ).imp fun _ _ h ↦ h.1.sup h.2
theorem Deep.smul (hp : Deep p f) (c : ZMod q) : Deep (c • p) f := by
  intro δ hδ
  refine (hp δ hδ).imp fun W φ h ↦ ?_
  rw [map_smul]
  exact h.smul c
theorem Deep.add_same (hp : Deep p f) (hr : Deep r f) : Deep (p + r) f := by
  intro δ hδ
  refine (hp.both hr hδ).imp fun W φ h ↦ ?_
  rw [map_add]
  exact h.1.add_same h.2
theorem Deep.add (hp : Deep p f) (hr : Deep r g) : Deep (p + r) (f ⊓ g) :=
  (hp.mono (fun _ ↦ inf_le_left)).add_same (hr.mono (fun _ ↦ inf_le_right))
theorem Deep.frob [Fact q.Prime] (hp : Deep p f) (j : ℕ) :
    Deep (p ^ q ^ j) (fun P ↦ (q : ℝ) ^ j * f (((q : ℝ) ^ j)⁻¹ • P)) := by
  have hq := (Fact.out : q.Prime).pos
  have h : 0 < (q : ℝ) ^ j := by positivity
  intro δ hδ
  refine (hp _ (div_pos hδ h)).imp fun W φ hr ↦ ?_
  rw [map_pow]
  simpa only [mul_div_cancel₀ _ h.ne'] using hr.frob q j
theorem Deep.mul (hp : Deep p f) (hr : Deep r g)
    (h : ∀ P Q, k (P + Q) ≤ f P + g Q) : Deep (p * r) k := by
  intro δ hδ
  obtain ⟨η, hη, hηδ⟩ := exists_between (half_pos hδ)
  obtain ⟨σ, ε, hε, hc⟩ := hp.both hr hη
  refine ⟨σ, ε, hε, ?_⟩
  intro I W φ hv
  obtain ⟨J, V, e, he, h₁, h₂⟩ := hc W φ hv
  obtain ⟨K, U, d, hd, h₃⟩ := h₁.mul h₂ hηδ h
  refine ⟨K, U, _, he.trans hd, ?_⟩
  dsimp only
  rw [comp_comp, AlgHom.comp_apply, map_mul ((Signal.rename e).comp φ)]
  exact h₃
theorem deep_X (s : Slot T X) :
    Deep (MvPolynomial.X s) (fun P ↦ s.f P + s.left P) ∧
    Deep (MvPolynomial.C s.x - MvPolynomial.X s) (fun P ↦ s.f P + s.right P) := by
  constructor
  · exact fun _ hδ ↦ Can.now {s} hδ fun _ _ hv ↦ (hv.fill _ (by simp)).1
  · intro δ hδ
    refine Can.now {s} hδ fun W φ hv ↦ ?_
    rw [map_sub, hv.constant]
    exact (hv.fill _ (by simp)).2
theorem Deep.split {x : E → ZMod q} (h : Deep (T := T) (X := X) (MvPolynomial.C x) f)
    (l r : PL) (hd : ∀ P, min (l P) (r P) ≤ 0) :
    ∃ y : Poly T X, Deep y (fun P ↦ f P + l P) ∧
      Deep (MvPolynomial.C x - y) (fun P ↦ f P + r P) :=
  ⟨_, deep_X ⟨x, f, deep_C_iff.mp h, l, r, hd⟩⟩
theorem Deep.bottom [Finite E] (p : Poly T X) : Deep p 0 := by
  induction p using MvPolynomial.induction_on with
  | C x => exact deep_C_iff.mpr (Forced.bottom T X x)
  | add _ _ hp hr => exact hp.add_same hr
  | mul_X p s hp =>
    have hs : Deep (MvPolynomial.X s) 0 :=
      (deep_X s).1.lower fun _ ↦ le_max_right ..
    exact hp.mul hs (by simp)
end Model
open Model
theorem exists_depth [Fact q.Prime] [Finite E] [Nonempty E]
    (T : View Plane E) (X : Batch q E) :
    ∃ D : Depth q E, ∀ x f, D.Has (D.ι x) f ↔ Forced T X x f :=
  ⟨{ A := Poly T X
     ι := IsScalarTower.toAlgHom _ _ _
     Has := Deep
     zero _ := Deep.zero
     bottom := Deep.bottom
     mono := Deep.mono
     sup := Deep.sup
     add := Deep.add
     smul := Deep.smul
     mul := Deep.mul
     pow := Deep.frob
     split := Deep.split }, fun _ _ ↦ deep_C_iff⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Cost ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
open OAI.NumberTheory.Transcendence.Tensor
variable [Mask.Law] {q : ℕ} [Fact q.Prime] {E : Type} [Finite E] [Nonempty E]
  {J : ColdPrice (ZMod q)} {T : View Plane E} {X : Batch q E}
private theorem rates_empty : rates J T ∅ = {0} := by
  ext
  constructor
  · rintro ⟨t, ht, α, _, m, x, h, rfl⟩
    have : IsEmpty α := ⟨fun i ↦ (h i).elim fun _ hx ↦ hx.1⟩
    rw [Pricing.maskPrice_empty _ ht]
    exact Set.mem_singleton_iff.mpr (sub_self _)
  · rintro rfl
    refine ⟨1, one_pos, Empty, inferInstance, Empty.elim, Empty.elim, fun i ↦ i.elim, ?_⟩
    rw [Pricing.maskPrice_empty _ one_pos]
    exact (sub_self _).symm
private theorem rates_bdd (hX : Good X) : BddAbove (rates J T X) := by
  classical
  induction X, hX.finite using Set.Finite.induction_on with
  | empty =>
    rw [rates_empty]
    exact bddAbove_singleton
  | @insert p X _ _ ih =>
    obtain ⟨x, f⟩ := p
    have h := hX.subset (Set.subset_insert _ _)
    have hf : IsProbe f := hX.probes _ (Set.mem_insert _ _)
    obtain ⟨c, hc⟩ := ih h
    exact ⟨_, insert_bound h hf measurable_const (fun _ ↦ le_rfl) (Forced.bottom T X x) hc⟩
theorem exists_tariff (J : ColdPrice (ZMod q)) (T : View Plane E) :
    ∃ D : Tariff q T, D.Realizes J := by
  choose A hA using exists_depth (q := q) T
  let c (X) := sSup (rates J T X)
  have hc (X) (hX : Good X) : IsLUB (rates J T X) (c X) :=
    isLUB_csSup ⟨0, rates_mono (Set.empty_subset X) (by rw [rates_empty]; rfl)⟩ (rates_bdd hX)
  exact ⟨{
    depth := A
    request h := (hA ..).mpr (Forced.request h)
    holds _ _ _ h := (hA ..).mpr (Forced.holds h)
    persist h hx := (hA ..).mpr (((hA ..).mp hx).mono h)
    cost := c
    empty := by simp [c, rates_empty]
    mono hY h := (hc _ (hY.subset h)).mono (hc _ hY) (rates_mono h)
    inc hX hf hg hg0 hx := (hc _ (hX.insert _ hf)).2
      (insert_bound hX hf hg hg0 ((hA ..).mp hx) (hc _ hX).1)
    convex hX hf _ _ x := cost_convex_band hc hX hf x
  }, hc⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Main ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
theorem rulebook [FiniteRead] [Mask.Law] : Rulebook := by
  intro q hq J E hE hne T
  obtain ⟨D, hD⟩ := exists_tariff J T
  exact D.extend hD
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Birth.Defs ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
open OAI.NumberTheory.Transcendence.Tensor
public structure State where
  E : Type
  [finite : Finite E]
  [nonempty : Nonempty E]
  view : View Plane E
public noncomputable instance _inst_state_fin (s : State) : Finite s.E := s.finite
public noncomputable instance _inst_state_ne (s : State) : Nonempty s.E := s.nonempty
public noncomputable abbrev State.center (S : State) := S.view.center
public structure Hom (S T : State) where
  proj : T.E → S.E
  map : S.center.comap proj ≤ T.center
variable {S T U V : State}
public instance : CoeFun (Hom S T) (fun _ => T.E → S.E) := ⟨Hom.proj⟩
public def Hom.id (S : State) : Hom S S :=
  ⟨fun x => x, fun _ _ _ h => h⟩
public def Hom.trans (f : Hom S T) (g : Hom T U) : Hom S U :=
  ⟨f ∘ g, fun _ _ _ h => f.map (g.map h)⟩
public structure Square (f : Hom S T) (g : Hom S U) (h : Hom T V) (i : Hom U V) : Prop where
  comm (x : V.E) : f (h x) = g (i x)
  pair (x : T.E) (y : U.E) (hxy : f x = g y) : ∃ z : V.E, h z = x ∧ i z = y
  rel {s : Plane} {x y : V.E} :
    T.center.rel s (h x) (h y) → U.center.rel s (i x) (i y) → V.center.rel s x y
public def Nominal (f : Hom S T) (b ε : ℝ) : Prop :=
  ∀ ⦃U V : State⦄ ⦃g : Hom S U⦄ ⦃h : Hom T V⦄ ⦃i : Hom U V⦄, Square f g h i →
    ∀ ⦃K : Type⦄ [Field K] (p : ColdPrice K),
      p.center V.view - p.center U.view ∈ Set.Icc b (b + ε)
public structure Born (f : Hom S T) (ε : ℝ) : Prop where
  surj : Function.Surjective f
  nominal : ∃ b : ℝ, Nominal f b ε
public def Can (S : State) (ε : ℝ) {A : Type} (P : (T : State) → Hom S T → (T.E → A) → Prop) :
    Prop :=
  ∃ (T : State) (f : Hom S T), Born f ε ∧ ∃ x : T.E → A,
    ∀ U (g : Hom T U), P U (f.trans g) (x ∘ g)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.JobSuccess ===
section
open NumberField OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
open Birth
variable {K : Type} [Field K] [NumberField K]
public structure Job.Success {p : Params} {γ : 𝓞 K} {E : Type}
    (j : Job p γ E) (T : View Plane E) (η : ℝ) (r : E → 𝓞 K) : Prop where
  width (e : E) : WidthLE (r e) (Job.widthGoal p η)
  tag : j.Tag T r
  peel : j.Peel T r
variable (K)
public def JobConclusion (p : Params) : Prop :=
  ∀ (γ : 𝓞 K) (η : ℝ), 0 ≤ η → η ≤ (p.B : ℝ) ^ 402 →
    ∀ (S : State) (j : Job p γ S.E), j.Held S.view → j.Small η →
      Can S p.tol (fun T f => (j.comap f).Success T.view η)
public def JobThm : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ b : ℕ, ∀ p : Params,
    b ≤ p.B → JobConclusion K p
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Splitting ===
section
open NumberField
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
open Birth
public abbrev Binary (K : Type) [Field K] (Q : ℝ) (A B : Cell) : Prop :=
  ∀ (S : State) (U : Cell) (x : S.E → 𝓞 K) {h : ℝ}, 0 ≤ h → h ≤ Q ^ 4 →
    (∀ e, WidthLE (x e) h) → S.center.HoldsOn U x →
    Can S (1 / Q ^ 160) fun T g (y : T.E → 𝓞 K × 𝓞 K) =>
      (∀ e, (y e).1 + (y e).2 = x (g e)) ∧
      T.center.HoldsOn ↑(U ⊔ A) (fun e => (y e).1) ∧
      T.center.HoldsOn ↑(U ⊔ B) (fun e => (y e).2) ∧
      (∀ e, WidthLE (y e).1 (h + 1000 * Real.log Q)) ∧
      ∀ e, WidthLE (y e).2 (h + 1000 * Real.log Q)
public structure Splitting (K : Type) [Field K] [NumberField K] (Q : ℝ) : Prop where
  split {n : ℕ} (f : Fan n) (hn : n ≤ Q) : ∃ wall : Bin n → Cell,
    (∀ i P, P ∉ f.inside i → Q * ‖P‖ ≤ (wall i).support P) ∧
    ∀ (S : State) (U : Cell) (x : S.E → 𝓞 K) {h : ℝ}, 0 ≤ h → h ≤ Q →
      (∀ e, WidthLE (x e) h) → S.center.HoldsOn U x →
      Can S (1 / Q) fun T g (y : T.E → Bin n → 𝓞 K) =>
        (∀ e, ∑ i, y e i = x (g e)) ∧
        (∀ i, T.center.HoldsOn ↑(U ⊔ wall i) (fun e => y e i)) ∧
        ∀ e i, WidthLE (y e i) (h + 10000 * Real.log Q ^ 2)
  gap : Binary K Q
    (Cell.seg !₂[3 * Q ^ 10, -(Q ^ 210)])
    (Cell.seg !₂[3 * Q ^ 10,   Q ^ 210])
public abbrev SplittingThm : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ C : ℝ, ∀ Q ≥ C, Splitting K Q
end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Birth.Square ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
open OAI.NumberTheory.Transcendence.Tensor Function
variable {S T U V : State} {b c ε δ : ℝ}
theorem Hom.ext {f g : Hom S T} (h : ∀ x, f x = g x) : f = g := by
  have := funext h
  cases f; cases g; cases this; rfl
@[simp] theorem Hom.id_apply (x : S.E) : Hom.id S x = x := rfl
@[simp] theorem Hom.trans_apply (f : Hom S T) (g : Hom T U) (x : U.E) :
    f.trans g x = f (g x) := rfl
theorem Hom.rel (f : Hom S T) {s x y} (h : T.center.rel s x y) :
    S.center.rel s (f x) (f y) := f.map h
theorem Hom.price_eq (f : Hom S T) (hf : Surjective f)
    (hr : ∀ ⦃s x y⦄, S.center.rel s (f x) (f y) → T.center.rel s x y)
    {K : Type} [Field K] (p : ColdPrice K) :
    p.center S.view = p.center T.view := by
  have hi : Injective f := by
    intro x y hxy
    have : T.center.rel 0 x y := hr (by rw [hxy]; exact View.refl ..)
    exact this.2 rfl
  let e := Equiv.ofBijective f ⟨hi, hf⟩
  have h : S.center.comap e = T.center := le_antisymm f.map (fun _ _ _ hxy => hr hxy)
  symm
  unfold Price.center
  rw [p.cost_equiv e h (T := 1) (U := 1) (fun _ => rfl)]
namespace Square
variable {f : Hom S T} {g : Hom S U} {h : Hom T V} {i : Hom U V}
variable {T' V' : State}
theorem flip (hs : Square f g h i) : Square g f i h where
  comm x := (hs.comm x).symm
  pair y x hyx := by
    obtain ⟨z, hz, hz'⟩ := hs.pair x y hyx.symm
    exact ⟨z, hz', hz⟩
  rel := fun h₁ h₂ => hs.rel h₂ h₁
theorem inj (hs : Square f g h i) {x y} (ht : h x = h y) (hu : i x = i y) :
    x = y := by
  have := hs.rel (s := 0) (x := x) (y := y) (by rw [ht]; exact View.refl ..) (by rw [hu]; exact View.refl ..)
  exact this.2 rfl
theorem surj (hs : Square f g h i) (hf : Surjective f) : Surjective i := by
  intro y
  obtain ⟨x, hx⟩ := hf (g y)
  obtain ⟨z, -, hz⟩ := hs.pair x y hx
  exact ⟨z, hz⟩
theorem paste {f' : Hom T T'} {h' : Hom T' V'} {i' : Hom V V'}
    (hs : Square f g h i) (hs' : Square f' h h' i') :
    Square (f.trans f') g h' (i.trans i') where
  comm x := by rw [Hom.trans_apply, hs'.comm, hs.comm]; rfl
  pair x y hxy := by
    obtain ⟨z, hz, hz'⟩ := hs.pair (f' x) y hxy
    obtain ⟨w, hw, hw'⟩ := hs'.pair x z hz.symm
    exact ⟨w, hw, by rw [Hom.trans_apply, hw', hz']⟩
  rel h₁ h₂ := by
    refine hs'.rel h₁ (hs.rel ?_ h₂)
    rw [← hs'.comm, ← hs'.comm]
    exact f'.rel h₁
theorem id (f : Hom S T) : Square f (.id S) (.id T) f where
  comm _ := rfl
  pair x _ h := ⟨x, rfl, h⟩
  rel := fun ht _ => ht
theorem price_eq (hs : Square f g h i) {h' : Hom T V'} {i' : Hom U V'}
    (hs' : Square f g h' i') {K : Type} [Field K] (p : ColdPrice K) :
    p.center V.view = p.center V'.view := by
  choose φ hφ iφ using fun x => hs.pair _ _ (hs'.comm x)
  have hr (s) (x y) :
      V.center.rel s (φ x) (φ y) ↔ V'.center.rel s x y := by
    constructor
    · intro hxy
      exact hs'.rel (by rw [← hφ, ← hφ]; exact h.rel hxy)
        (by rw [← iφ, ← iφ]; exact i.rel hxy)
    · intro hxy
      exact hs.rel (by rw [hφ, hφ]; exact h'.rel hxy)
        (by rw [iφ, iφ]; exact i'.rel hxy)
  let e : Hom V V' := ⟨φ, fun _ _ _ => (hr ..).mpr⟩
  refine e.price_eq ?_ (fun _ _ _ => (hr ..).mp) p
  intro x
  obtain ⟨y, hy, hy'⟩ := hs'.pair _ _ (hs.comm x)
  exact ⟨y, hs.inj ((hφ y).trans hy) ((iφ y).trans hy')⟩
theorem exists_of_surjective (g : Hom S U) (hf : Surjective f) :
    ∃ (V : State) (h : Hom T V) (i : Hom U V), Square f g h i := by
  let E := {xy : T.E × U.E // f xy.1 = g xy.2}
  have : Nonempty E := by
    obtain ⟨y⟩ := U.nonempty
    obtain ⟨x, hx⟩ := hf (g y)
    exact ⟨⟨(x, y), hx⟩⟩
  let V := State.mk E (T.center.comap (fun x => x.val.1) ⊔ U.center.comap (fun x => x.val.2))
  let h : Hom T V := ⟨fun x => x.val.1, fun _ _ _ hxy => hxy.1.1⟩
  let i : Hom U V := ⟨fun x => x.val.2, fun _ _ _ hxy => hxy.1.2⟩
  refine ⟨V, h, i, fun x => x.property, fun x y hxy => ⟨⟨(x, y), hxy⟩, rfl, rfl⟩, ?_⟩
  intro s x y ht hu
  refine ⟨⟨ht, hu⟩, ?_⟩
  intro hs
  exact Subtype.ext (Prod.ext (ht.2 hs) (hu.2 hs))
end Square
variable {f : Hom S T}
theorem Nominal.of_exists (h : ∀ U (g : Hom S U),
    ∃ (V : State) (j : Hom T V) (i : Hom U V),
      Square f g j i ∧ ∀ ⦃K : Type⦄ [Field K] (p : ColdPrice K),
        p.center V.view - p.center U.view ∈ Set.Icc b (b + ε)) : Nominal f b ε := by
  intro U V g _ _ hs K _ p
  obtain ⟨_, _, _, hs', hp⟩ := h U g
  rw [hs.price_eq hs' p]
  exact hp p
theorem Nominal.interval (h : Nominal f b ε) {K : Type} [Field K] (p : ColdPrice K) :
    p.center T.view - p.center S.view ∈ Set.Icc b (b + ε) :=
  h (.id f) p
theorem Born.refl (S : State) : Born (.id S) 0 := by
  refine ⟨fun x => ⟨x, rfl⟩, 0, Nominal.of_exists ?_⟩
  intro U g
  exact ⟨_, _, _, (Square.id g).flip, fun _ _ _ => by simp⟩
theorem Born.mono (h : Born f ε) (hε : ε ≤ δ) : Born f δ := by
  obtain ⟨hs, b, hb⟩ := h
  refine ⟨hs, b, ?_⟩
  intro _ _ _ _ _ sq _ _ p
  exact ⟨(hb sq p).1, (hb sq p).2.trans (by gcongr)⟩
theorem Born.trans {g : Hom T U} (hf : Born f ε) (hg : Born g δ) :
    Born (f.trans g) (ε + δ) := by
  obtain ⟨hf, b, hb⟩ := hf
  obtain ⟨hg, c, hc⟩ := hg
  refine ⟨hf.comp hg, b + c, Nominal.of_exists ?_⟩
  intro S' i
  obtain ⟨T', h, _, sq⟩ := Square.exists_of_surjective i hf
  obtain ⟨U', _, _, sq'⟩ := Square.exists_of_surjective h hg
  refine ⟨_, _, _, sq.paste sq', ?_⟩
  intro K _ p
  obtain ⟨lb, ub⟩ := hb sq p
  obtain ⟨lb', ub'⟩ := hc sq' p
  exact ⟨by linarith, by linarith⟩
variable {g : Hom S U} {h : Hom T V} {i : Hom U V}
theorem Nominal.push (hb : Nominal f b ε) (sq : Square f g h i) : Nominal i b ε := by
  intro _ _ _ _ _ sq'
  exact hb (sq.flip.paste sq'.flip).flip
theorem Born.push (hb : Born f ε) (sq : Square f g h i) : Born i ε := by
  obtain ⟨hs, b, hb⟩ := hb
  exact ⟨sq.surj hs, b, hb.push sq⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Birth.Can ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
variable {S T : State} {A B : Type} {ε δ : ℝ}
variable {P : (T : State) → Hom S T → (T.E → A) → Prop}
variable {Q : (T : State) → Hom S T → (T.E → B) → Prop}
theorem Can.mono (h : Can S ε P) (hε : ε ≤ δ) : Can S δ P := by
  obtain ⟨T, f, hb, hx⟩ := h
  exact ⟨T, f, hb.mono hε, hx⟩
theorem Can.pure (x : S.E → A) (hε : 0 ≤ ε)
    (hx : ∀ T f, P T f (x ∘ f)) : Can S ε P :=
  ⟨S, .id S, (Born.refl S).mono hε, x, hx⟩
theorem Can.bind {budget : ℝ} (h : Can S ε P) (δ : ℝ) (hδ : ε + δ ≤ budget)
    (k : ∀ T (f : Hom S T) (x : T.E → A),
      (∀ U (g : Hom T U), P U (f.trans g) (x ∘ g)) →
      Can T δ (fun U g => Q U (f.trans g))) : Can S budget Q := by
  obtain ⟨T, f, hb, x, hx⟩ := h
  obtain ⟨U, g, hb', y, hy⟩ := k T f x hx
  exact ⟨U, f.trans g, (hb.trans hb').mono hδ, y, hy⟩
theorem Can.thenDo (h : Can S ε P)
    (k : ∀ T (f : Hom S T) (x : T.E → A),
      (∀ U (g : Hom T U), P U (f.trans g) (x ∘ g)) →
      Can T (δ - ε) (fun U g => Q U (f.trans g))) : Can S δ Q :=
  h.bind _ (by linarith) k
theorem Can.map (h : Can S ε P) (φ : S.E → A → B)
    (k : ∀ T f x, P T f x → Q T f (fun t => φ (f t) (x t))) :
    Can S ε Q := by
  refine h.thenDo ?_
  intro T f x hx
  exact .pure (fun t => φ (f t) (x t)) (by simp)
    fun U g => k U (f.trans g) (x ∘ g) (hx U g)
theorem Can.weaken {P' : (T : State) → Hom S T → (T.E → A) → Prop}
    (h : Can S ε P) (k : ∀ T f x, P T f x → P' T f x) :
    Can S ε P' :=
  h.map (fun _ x => x) k
theorem Can.push (h : Can S ε P) (g : Hom S T) :
    Can T ε (fun U i => P U (g.trans i)) := by
  obtain ⟨U, f, hb, x, hx⟩ := h
  obtain ⟨V, j, i, sq⟩ := Square.exists_of_surjective g hb.surj
  have comm : f.trans j = g.trans i := Hom.ext sq.comm
  refine ⟨V, i, hb.push sq, x ∘ j, ?_⟩
  intro W k
  change P W ((g.trans i).trans k) _
  rw [← comm]
  exact hx W (j.trans k)
theorem Can.prod (h : Can S ε P) (k : Can S δ Q) :
    Can S (ε + δ) fun U f (z : U.E → A × B) =>
      P U f (fun t => (z t).1) ∧ Q U f (fun t => (z t).2) := by
  refine h.bind δ le_rfl ?_
  intro T f x hx
  refine (k.push f).map (fun t y => (x t, y)) ?_
  intro U g y hy
  exact ⟨hx U g, hy⟩
theorem Can.pi {ι : Type} [Fintype ι] {A : ι → Type} {ε : ι → ℝ}
    {P : (i : ι) → (T : State) → Hom S T → (T.E → A i) → Prop}
    (h : ∀ i, Can S (ε i) (P i)) :
    Can S (∑ i, ε i) fun T f (x : T.E → ∀ i, A i) =>
      ∀ i, P i T f (fun t => x t i) := by
  classical
  have : ∀ i, Nonempty (A i) := by
    intro i
    obtain ⟨T, _, _, x, _⟩ := h i
    exact T.nonempty.map x
  suffices h' : ∀ s : Finset ι, Can S (∑ i ∈ s, ε i) fun T f (x : T.E → ∀ i, A i) =>
      ∀ i ∈ s, P i T f (fun t => x t i) from
    (h' Finset.univ).weaken fun _ _ _ hx i => hx i (Finset.mem_univ i)
  intro s
  induction s using Finset.induction_on with
  | empty => exact .pure (fun _ i => Classical.choice (this i)) (by simp) (by simp)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine ((h i).prod ih).map (fun _ z => Function.update z.2 i z.1) ?_
    rintro T f x ⟨hx, hy⟩ j hj
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · simpa using hx
    · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hjs hi)] using hy j hjs
end OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Integer.Realization ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
open Birth NumberField Real
namespace Realization
variable {C R : Type} [Fintype C] [CommRing R]
public def CanSplit (p : Params) (hold : (S : State) → C → (S.E → R) → Prop) : Prop :=
  ∀ (S : State) (x : S.E → R) {h : ℝ}, 0 ≤ h → h ≤ Q p → (∀ i, WidthLE (x i) h) →
    Can S (1 / Q p) fun T f (xs : T.E → C → R) =>
      (∀ i c, WidthLE (xs i c) (h + overhead p)) ∧
      IsSplit (hold T) (x ∘ f) (Function.swap xs)
variable [DecidableEq C] {p : Params} {η : ℝ} {hold : (S : State) → C → (S.E → R) → Prop}
theorem canRun (hsplit : CanSplit p hold) (hη : 0 ≤ η)
    (e : Expr C (Letter p.B))
    {h : ℝ} (hh : 0 ≤ h) (hbudget : h + charge p η e ≤ Q p)
    (S : State) (letters : Letter p.B → S.E → R) (x : S.E → C → R)
    (hl : ∀ l i, WidthLE (letters l i) ((p.B : ℝ) ^ 3 + l.cost * η))
    (hx : ∀ i c, WidthLE (x i c) h) :
    Can S (e.leaves * (1 / Q p)) fun T f (y : T.E → C → R) =>
      (∀ i c, WidthLE (y i c) (h + charge p η e)) ∧
      Run (hold T) (fun l => letters l ∘ f) e (Function.swap (x ∘ f)) (Function.swap y) := by
  induction e generalizing h S with
  | diag z keep =>
    refine Can.pure (fun i c => (if keep c then z else 0) • x i c) (by simp [Expr.leaves]) ?_
    intro T f
    refine ⟨fun i c => ?_, .diag ..⟩
    rw [Function.comp_apply, zsmul_eq_mul, add_comm]
    exact (WidthLE.intCast (charge_diag p η z keep c)).mul (hx _ _)
  | block dst src l =>
    rw [charge_block, ← add_assoc] at hbudget ⊢
    have hp := hsplit S (letters l * fun i => x i src) (by positivity)
      (le_trans (le_add_of_nonneg_right (overhead_nonneg p)) hbudget)
      (fun i => by rw [add_comm]; exact (hl _ _).mul (hx _ _))
    rw [Expr.leaves, Nat.cast_one, one_mul]
    refine hp.map (fun _ v => Pi.single dst (v dst)) ?_
    rintro T f v ⟨hv, hs⟩
    refine ⟨fun i c => ?_, ?_⟩
    · simp only [Pi.single_apply]
      split
      · exact hv _ _
      · exact .zero
    · have heq :
          Function.swap (fun i => (Pi.single dst (v i dst) : C → R)) =
            Pi.single dst (Function.swap v dst) := by
        ext c i
        by_cases hc : c = dst <;> simp [hc, Function.swap]
      rw [heq]
      exact .block hs
  | add a b ia ib =>
    have hab := charge_add p hη h a b
    have ha := exp_le_exp.mp ((le_add_of_nonneg_right (exp_pos _).le).trans hab)
    have hb := exp_le_exp.mp ((le_add_of_nonneg_left (exp_pos _).le).trans hab)
    rw [Expr.leaves, Nat.cast_add, add_mul]
    have hp := (ia hh (ha.trans hbudget) S letters x hl hx).prod
      (ib hh (hb.trans hbudget) S letters x hl hx)
    refine hp.map (fun _ z => z.1 + z.2) ?_
    rintro T f z ⟨⟨hu, hurun⟩, ⟨hv, hvrun⟩⟩
    exact ⟨fun i c => (hu i c).add_of_le (hv i c) hab, hurun.add hvrun⟩
  | mul a b ia ib =>
    rw [charge_mul, add_comm (charge p η a), ← add_assoc] at hbudget ⊢
    have hb := (le_add_of_nonneg_right (charge_nonneg p hη a)).trans hbudget
    rw [Expr.leaves, Nat.cast_add, add_mul, add_comm (_ * (1 / Q p))]
    refine (ib hh hb S letters x hl hx).bind _ le_rfl ?_
    intro T f y hy
    refine (ia (add_nonneg hh (charge_nonneg p hη b)) hbudget T (fun l => letters l ∘ f) y
      (fun _ _ => hl _ _) (hy T (.id T)).1).weaken ?_
    rintro U g z ⟨hz, hzrun⟩
    exact ⟨hz, hzrun.mul (hy U g).2⟩
end Realization
open Realization
open Fan (Bin)
theorem realization (hsplit : Fan.SplittingThm) (K : Type) [Field K] [NumberField K] :
    ∃ B₀ : ℕ, ∀ p : Params, B₀ ≤ p.B →
      ∀ {n} (fan : Fan n)
      (_ : (Fintype.card (Bin n) : ℝ) ≤ exp ((p.B : ℝ) ^ 4))
      {t : Bin n → ℝ} {e} (_ : IsCorrection p t e)
      (ends : Finset (Bin n)) {η : ℝ} (_ : 0 ≤ η) (_ : η ≤ (p.B : ℝ) ^ 402)
      (S : State) (letters : Letter p.B → S.E → 𝓞 K) (y : S.E → 𝓞 K),
      (∀ l i, WidthLE (letters l i) ((p.B : ℝ) ^ 3 + l.cost * η)) →
      (∀ i, WidthLE (y i) p.B) →
      ∃ wall : Bin n → Cell, (∀ c P, P ∉ fan.inside c → p.Z * ‖P‖ ≤ (wall c).support P) ∧
      Can S p.tol fun T f (r : T.E → 𝓞 K) =>
        (∀ i, WidthLE (r i) (((p.d : ℝ) - p.m) * η + p.m * (p.B : ℝ) ^ 200)) ∧
        Trace (fun c => T.center.HoldsOn (wall c)) (fun l => letters l ∘ f) (y ∘ f) e ends r := by
  obtain ⟨C, hC⟩ := hsplit K
  obtain ⟨B₀, hB₀⟩ := exists_nat_ge C
  refine ⟨B₀, ?_⟩
  intro p hp n fan hcard t e he ends η hη hη' S letters y hl hy
  have hCQ := (hB₀.trans (Nat.cast_le.mpr hp)).trans (base_le_Q p)
  have hn : n ≤ Fintype.card (Bin n) := by simp
  obtain ⟨wall, hwall, hw⟩ := (hC _ hCQ).split fan
    ((Nat.cast_le.mpr hn).trans (hcard.trans (cells_le_Q p)))
  refine ⟨wall, fun c P h => ?_, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_right (walls_le_Q p) (norm_nonneg _)) (hwall c P h)
  have canSplit : CanSplit (R := 𝓞 K) p (fun T c => T.center.HoldsOn (wall c)) := by
    intro T z h hlo hhi hz
    have hcan := hw T ⊥ z hlo hhi hz (by
      rintro _ rfl
      exact T.view.holds_zero _)
    simp only [bot_sup_eq] at hcan
    refine hcan.weaken ?_
    rintro U g v ⟨hs, hv, hvw⟩
    exact ⟨hvw, ⟨by funext i; rw [Finset.sum_apply]; exact hs i, hv⟩⟩
  refine (canSplit S y (Nat.cast_nonneg _) (base_le_Q p) hy).bind _ (birth p he.leaves) ?_
  intro T f x hx
  have hwidth := width_with_charge p hη he
  have hbudget := le_trans (le_add_of_nonneg_right (by positivity))
    (hwidth.trans (width_le_Q p hη hη'))
  have hrun := canRun canSplit hη e
    (add_nonneg (Nat.cast_nonneg _) (overhead_nonneg p)) hbudget T (fun l => letters l ∘ f) x
    (fun _ _ => hl _ _) (hx T (.id T)).1
  refine hrun.map (fun _ z => ∑ c ∈ ends, z c) ?_
  rintro U g z ⟨hz, hzrun⟩
  refine ⟨fun i => ?_, _, _, (hx U g).2, hzrun, by funext i; rw [Finset.sum_apply]⟩
  have hends : ends.card ≤ exp ((p.B : ℝ) ^ 4) :=
    (Nat.cast_le.mpr (Finset.card_le_univ ends)).trans hcard
  exact (WidthLE.sum_of_card (fun c _ => hz i c) hends).mono hwidth
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Birth.Ops ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
open OAI.NumberTheory.Transcendence.Tensor
variable {S T : State} {b ε : ℝ}
public def State.more (S : State) (V : View Plane S.E) : State :=
  State.mk S.E (S.view ⊔ V)
public def State.add (S : State) (V : View Plane S.E) : Hom S (S.more V) :=
  ⟨id, fun _ _ _ h => ⟨h.1.1, h.2⟩⟩
public def Hom.more (f : Hom S T) (V : View Plane S.E) :
    Hom (S.more V) (T.more (V.comap f)) := by
  refine ⟨f, ?_⟩
  intro s x y h
  have h' := f.rel (x := x) (y := y) (s := s) ⟨h.1.1, h.2⟩
  exact ⟨⟨h'.1, h.1.2⟩, h'.2⟩
theorem Square.more (f : Hom S T) (V : View Plane S.E) :
    Square f (S.add V) (T.add _) (f.more V) where
  comm _ := rfl
  pair x _ h := ⟨x, rfl, h⟩
  rel h₁ h₂ := ⟨⟨h₁.1, h₂.1.2⟩, h₁.2⟩
theorem Nominal.more {f : Hom S T} (h : Nominal f b ε) (V : View Plane S.E) :
    Nominal (f.more V) b ε :=
  h.push (Square.more ..)
theorem Born.more {f : Hom S T} (h : Born f ε) (V : View Plane S.E) :
    Born (f.more V) ε :=
  h.push (Square.more ..)
theorem Nominal.interval_more {f : Hom S T} (h : Nominal f b ε) (V : View Plane S.E)
    {K : Type} [Field K] (p : ColdPrice K) :
    p.center (T.view ⊔ V.comap f) - p.center (S.view ⊔ V) ∈ Set.Icc b (b + ε) :=
  (h.more V).interval p
variable {X : Type} [Finite X] [Nonempty X]
public def State.fresh (S : State) (V : View Plane (S.E × X)) : State :=
  State.mk (S.E × X) (S.view.comap Prod.fst ⊔ V)
public def Hom.fresh (S : State) (V : View Plane (S.E × X)) : Hom S (S.fresh V) :=
  ⟨Prod.fst, fun _ _ _ h => ⟨h.1.1, fun he => congrArg Prod.fst (h.2 he)⟩⟩
theorem Hom.surjective_fresh (S : State) (V : View Plane (S.E × X)) :
    Function.Surjective (fresh S V) :=
  Prod.fst_surjective
theorem Nominal.fresh {V : View Plane (S.E × X)}
    (h : ∀ (T) (f : Hom S T) ⦃K : Type⦄ [Field K] (p : ColdPrice K),
      p.center (T.view.comap Prod.fst ⊔ V.comap (fun x => (f x.1, x.2))) -
        p.center T.view ∈ Set.Icc b (b + ε)) :
    Nominal (.fresh S V) b ε := by
  refine .of_exists ?_
  intro T f
  let r (x : T.E × X) := (f x.1, x.2)
  let W := V.comap r
  let g := Hom.fresh T W
  let j : Hom (S.fresh V) (T.fresh W) := ⟨r, by
    intro s x y hxy
    exact ⟨⟨(f.rel (g.rel hxy)).1, hxy.1.2⟩, fun he => congrArg r (hxy.2 he)⟩⟩
  refine ⟨_, j, g, ⟨fun _ => rfl, ?_, ?_⟩, h T f⟩
  · intro x y hxy
    exact ⟨(y, x.2), Prod.ext hxy.symm rfl, rfl⟩
  · intro s x y hj hg
    refine ⟨⟨hg.1, hj.1.2⟩, fun he => ?_⟩
    exact Prod.ext (hg.2 he) (congrArg (Prod.snd : S.E × X → X) (hj.2 he))
end OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Birth.Read ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
open OAI.NumberTheory.Transcendence.Tensor
variable {S T : State} {ι G K : Type} [Finite ι] [Nonempty ι]
variable [AddCommGroup G] [Finite G] [Field K]
public noncomputable def State.read (S : State) (x : S.E → G) (s : ι → Finset Plane) : State :=
  .mk (Shares ι x) (S.view.read x s)
variable (x : S.E → G) (s : ι → Finset Plane)
public noncomputable def readHom : Hom S (S.read x s) :=
  ⟨Shares.base, fun _ _ _ h => ⟨h.1.1, fun he => congrArg Shares.base (h.2 he)⟩⟩
public noncomputable def Hom.read (f : Hom S T) : Hom (S.read x s) (T.read (x ∘ f) s) :=
  let g (a : Shares ι (x ∘ f)) : Shares ι x := ⟨f a.base, a.part, a.sum_part⟩
  ⟨g, fun _ _ _ h => ⟨⟨(f.rel ((readHom _ s).rel h)).1, h.1.2⟩,
    fun he => congrArg g (h.2 he)⟩⟩
theorem Square.read (f : Hom S T) :
    Square f (readHom x s) (readHom _ _) (f.read x s) where
  comm _ := rfl
  pair t a h := ⟨⟨t, a.part, a.sum_part.trans (congrArg x h.symm)⟩,
    rfl, Shares.ext h rfl⟩
  rel ht hu :=
    ⟨⟨ht.1, hu.1.2⟩, fun he => Shares.ext (ht.2 he) (hu.1.2.1 he)⟩
variable {x s}
theorem Born.mask {f : Hom S T} {ε : ℝ} (h : Born f ε)
    (p : ColdPrice K) (x : S.E → G) (s : ι → Finset Plane) :
    |p.maskCost T.view (x ∘ f) s - p.maskCost S.view x s| ≤ ε := by
  obtain ⟨b, hb⟩ := h.nominal
  obtain ⟨hl, hu⟩ := hb.interval p
  have h' : p.center (T.view.read (x ∘ f) s) - p.center (S.view.read x s)
      ∈ Set.Icc b (b + ε) :=
    hb (Square.read ..) p
  obtain ⟨hl', hu'⟩ := h'
  unfold Price.maskCost
  exact abs_le.mpr ⟨by linarith, by linarith⟩
theorem Born.read [FiniteRead] {f : Hom S T} {ε : ℝ} (h : Born f ε)
    (p : ColdPrice K) (x : S.E → G) (q : Profile) :
    |p.readCost T.view (x ∘ f) q - p.readCost S.view x q| ≤ ε := by
  obtain ⟨_, _, _, s, rfl⟩ := q.exists_mask
  rw [p.readCost_mask, p.readCost_mask]
  exact h.mask p x s
end OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Defs ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
namespace Params
open scoped Classical
variable {q : ℕ} (p : Params q)
public def K0sites : Finset Plane := {0, !₂[-p.W, 0], !₂[p.W, p.W]}
public def lowerSite : Plane := !₂[-p.W * p.T, -p.W]
public def Kinsites : Finset Plane := insert p.lowerSite p.K0sites
public def Kin : Cell := Cell.hull p.Kinsites
public def common : Finset Plane := {0, !₂[-p.W, 0], p.lowerSite}
public def Kcom : Cell := Cell.hull p.common
public def upTip : Plane := !₂[3 * p.B ^ 10, -(p.B ^ 210)]
public def downTip : Plane := !₂[3 * p.B ^ 10, p.B ^ 210]
public def Kup : Cell := p.Kcom ⊔ Cell.seg p.upTip
public def Kdown : Cell := p.Kcom ⊔ Cell.seg p.downTip
public def extent : ℝ := p.B ^ 6000
public def Ssites : Finset Plane :=
  p.common ∪ {p.upTip, (1000 : ℝ) • axis, (-1000 : ℝ) • axis,
              !₂[-p.extent, 0], !₂[p.extent, 0],
              !₂[-p.extent, -p.extent], !₂[p.extent, -p.extent]}
public def S : Cell := Cell.hull p.Ssites
theorem zero_mem_Kinsites : 0 ∈ p.Kinsites := by simp [Kinsites, K0sites]
theorem zero_mem_Ssites : 0 ∈ p.Ssites := by simp [Ssites, common]
theorem Kcom_le_Kin : p.Kcom ≤ p.Kin := by
  suffices h : p.common ⊆ p.Kinsites from
    Cell.hull_le.mpr fun _ hx => Cell.mem_hull (h hx)
  simp [Finset.subset_iff, common, Kinsites, K0sites]
theorem Kcom_le_Kup : p.Kcom ≤ p.Kup := le_sup_left
theorem Kcom_le_Kdown : p.Kcom ≤ p.Kdown := le_sup_left
theorem Kcom_le_S : p.Kcom ≤ p.S :=
  Cell.hull_le.mpr fun _ hx => Cell.mem_hull (Finset.mem_union_left _ hx)
theorem Kup_le_S : p.Kup ≤ p.S := by
  refine sup_le p.Kcom_le_S (Cell.seg_le.mpr ?_)
  exact Cell.mem_hull (by simp [Ssites])
theorem smul_axis_mem_S : (1000 : ℝ) • axis ∈ p.S :=
  Cell.mem_hull (by simp [Ssites])
theorem neg_smul_axis_mem_S : (-1000 : ℝ) • axis ∈ p.S :=
  Cell.mem_hull (by simp [Ssites])
variable {p}
public def Bin.Wall (i : p.Bin) (U : Cell) : Prop :=
  ∀ P ∉ i.sector, p.W * ‖P‖ ≤ U.support P
end Params
public structure Walls {q : ℕ} (p : Params q) where
  poly : p.Bin → Cell
  wall (i : p.Bin) : i.Wall (poly i)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Circuit ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
variable {q n : ℕ} {p : Params q} {E : Type} {V : View Plane E} {R : Type}
public def Held (V : View Plane E) (U : Cell) (x : Sig n E R) : Prop :=
  ∀ l, V.center.HoldsOn U (x l)
public structure Setup (p : Params q) (V : View Plane E) (n : ℕ) (R : Type) where
  walls : Walls p
  ctrl : E → Equiv.Perm (Fin n)
  Y : Sig n E R
  hctrl : V.center.HoldsOn p.S ctrl
  hY : Held V p.Kin Y
public def Setup.b (s : Setup p V n R) : Sig n E R :=
  scramble s.ctrl s.Y
public structure Branch (p : Params q) (n : ℕ) (E R : Type) where
  x : p.Bin → Sig n E R
  y : p.Bin → Sig n E R
  w : p.Bin → p.Bin → p.Bin → Sig n E R
public structure Fork (p : Params q) (n : ℕ) (E R : Type) where
  fst : Branch p n E R
  snd : Branch p n E R
variable [CommRing R]
open scoped Classical in
public def retained (d : ℕ) (i j : p.Bin) : Finset p.Bin :=
  {l | i.Retain j l d}
@[simp]
theorem mem_retained {d : ℕ} {i j l : p.Bin} :
    l ∈ retained d i j ↔ i.Retain j l d := by
  classical
  simp [retained]
public def Branch.out (g : Branch p n E R) (d : ℕ) : Sig n E R :=
  ∑ i, ∑ j, ∑ l ∈ retained d i j, g.w i j l
public def Fork.raw (f : Fork p n E R) (ctrl : E → Equiv.Perm (Fin n)) (d : ℕ) :
    Sig n E R :=
  scramble ctrl (f.fst.out d) - f.snd.out d
public structure Branch.Valid (g : Branch p n E R) (V : View Plane E) (W : Walls p)
    (U : Cell) (X Y : Sig n E R) : Prop where
  sum_x : ∑ i, g.x i = X
  sum_y : ∑ j, g.y j = Y
  sum_w (i j) : ∑ l, g.w i j l = g.x i * g.y j
  held_x (i) : Held V (U ⊔ W.poly i) (g.x i)
  held_y (j) : Held V (p.Kup ⊔ W.poly j) (g.y j)
  held_w (i j l) : Held V (p.Kcom ⊔ W.poly l) (g.w i j l)
public structure Fork.Valid (f : Fork p n E R) (s : Setup p V n R)
    (a v : Sig n E R) : Prop where
  fst : f.fst.Valid V s.walls p.Kin s.Y (scramble s.ctrl⁻¹ v)
  snd : f.snd.Valid V s.walls p.Kdown a v
public structure Gap (p : Params q) (V : View Plane E) (x u a : Sig n E R) : Prop where
  add_eq : u + a = x
  held_up : Held V p.Kup u
  held_down : Held V p.Kdown a
public inductive Run (s : Setup p V n R) (u a : Sig n E R) : ℕ → Sig n E R → Prop
| start (split : Gap p V s.b u a) : Run s u a 1 u
| step {d : ℕ} {v v' a' : Sig n E R} {f : Fork p n E R}
    (prev : Run s u a d v) (valid : f.Valid s a v)
    (split : Gap p V (f.raw s.ctrl (d + 1)) v' a') :
    Run s u a (d + 1) v'
public def Fork.Final (f : Fork p n E R) (s : Setup p V n R) : Prop :=
  ∃ u a v, Run s u a (p.k - 1) v ∧ f.Valid s a v
public def Pulse (s : Setup p V n R) (o : Sig n E R) : Prop :=
  ∃ f : Fork p n E R, f.Final s ∧ f.raw s.ctrl p.k = o
public inductive Derived (s : Setup p V n R) : ℕ → ℕ → Sig n E R → Prop
| input : Derived s 1 0 s.Y
| mono {d h h' x} (dx : Derived s d h x) (le : h ≤ h') : Derived s d h' x
| zero {d h} (hd : 0 < d) : Derived s d h 0
| sub {d h x y} (dx : Derived s d h x) (dy : Derived s d h y) :
    Derived s d h (x - y)
| perm {d h x π} (dx : Derived s d h x) (hπ : V.center.HoldsOn p.S π) :
    Derived s d (h + 1) (scramble π x)
| gap {d h x u a} (dx : Derived s d h x) (split : Gap p V x u a) :
    Derived s d h u
| fan {d h} {z : p.Bin → Sig n E R} (dz : Derived s d h (∑ i, z i))
    (held : ∀ i, Held V (p.Kcom ⊔ s.walls.poly i) (z i))
    (i : p.Bin) :
    Derived s d h (z i)
| filtered {d h x y} {z : p.Bin → Sig n E R} {i j l : p.Bin}
    (dx : Derived s 1 h x) (dy : Derived s d h y)
    (hx : Held V (p.Kcom ⊔ s.walls.poly i) x)
    (hy : Held V (p.Kcom ⊔ s.walls.poly j) y)
    (sum : ∑ l, z l = x * y)
    (held : ∀ l, Held V (p.Kcom ⊔ s.walls.poly l) (z l))
    (retain : i.Retain j l (d + 1)) :
    Derived s (d + 1) (h + 1) (z l)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.CircuitOps ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
variable {q n : ℕ} {p : Params q} {E : Type} {V : View Plane E} {R : Type}
variable {U : Cell} {x y : Sig n E R}
theorem Held.mono (hx : Held V U x) {W : Cell} (h : W ≤ U) :
    Held V W x :=
  fun i z hz ↦ hx i z (h hz)
theorem Held.mono_view (hx : Held V U x) {V' : View Plane E} (h : V.center ≤ V'.center) :
    Held V' U x :=
  fun i ↦ (hx i).mono h
theorem Held.postcomp (hx : Held V U x) {S : Type} (f : R → S) :
    Held V U (fun i e ↦ f (x i e)) :=
  fun i ↦ (hx i).map f
theorem Held.scramble (hx : Held V U x) {π : E → Equiv.Perm (Fin n)}
    (hπ : V.center.HoldsOn U π) :
    Held V U (scramble π x) :=
  fun i ↦ hπ.map₂ (.pi hx) (fun σ y ↦ y (σ.symm i))
variable [CommRing R]
theorem Held.zero : Held V U (0 : Sig n E R) :=
  fun _ _ _ ↦ V.center.holds_const _ _
theorem Held.add (hx : Held V U x) (hy : Held V U y) : Held V U (x + y) :=
  fun i ↦ (hx i).map₂ (hy i) (· + ·)
theorem Held.sub (hx : Held V U x) (hy : Held V U y) : Held V U (x - y) :=
  fun i ↦ (hx i).map₂ (hy i) (· - ·)
theorem Held.mul (hx : Held V U x) (hy : Held V U y) : Held V U (x * y) :=
  fun i ↦ (hx i).map₂ (hy i) (· * ·)
theorem Held.sigMap (hx : Held V U x) {S : Type} [CommRing S] (φ : R →+* S) :
    Held V U (sigMap φ x) :=
  hx.postcomp φ
theorem Held.lead {x : Sig n E (R × R)} (hx : Held V U x) :
    Held V U (lead x) :=
  hx.postcomp Prod.fst
theorem Held.full {x : Sig n E (R × R)} (hx : Held V U x) :
    Held V U (full x) :=
  hx.postcomp Prod.snd
theorem Held.sum {I : Type} {t : Finset I} {z : I → Sig n E R}
    (hz : ∀ i ∈ t, Held V U (z i)) :
    Held V U (∑ i ∈ t, z i) :=
  Finset.sum_induction _ _ (fun _ _ ↦ Held.add) .zero hz
omit [CommRing R] in
theorem Setup.hctrl_inv (s : Setup p V n R) : V.center.HoldsOn p.S (s.ctrl⁻¹) :=
  s.hctrl.map (·⁻¹)
omit [CommRing R] in
theorem Setup.hctrl_com (s : Setup p V n R) : V.center.HoldsOn p.Kcom s.ctrl :=
  fun z hz ↦ s.hctrl z (p.Kcom_le_S hz)
omit [CommRing R] in
theorem Setup.held_b (s : Setup p V n R) : Held V p.Kcom s.b :=
  (s.hY.mono p.Kcom_le_Kin).scramble s.hctrl_com
theorem Branch.Valid.held_out {g : Branch p n E R} {W X Y}
    (hg : g.Valid V W U X Y) (d : ℕ) :
    Held V p.Kcom (g.out d) := by
  unfold Branch.out
  exact .sum fun i _ ↦ .sum fun j _ ↦ .sum fun l _ ↦ (hg.held_w i j l).mono le_sup_left
variable {s : Setup p V n R} {u a v : Sig n E R} {d : ℕ}
theorem Fork.Valid.held_raw {f : Fork p n E R} (hf : f.Valid s a v) (d : ℕ) :
    Held V p.Kcom (f.raw s.ctrl d) :=
  ((hf.fst.held_out d).scramble s.hctrl_com).sub (hf.snd.held_out d)
theorem Run.initial (hr : Run s u a d v) : Gap p V s.b u a := by
  induction hr with
  | start sp => exact sp
  | step _ _ _ ih => exact ih
theorem Run.held (hr : Run s u a d v) : Held V p.Kup v := by
  cases hr with
  | start sp => exact sp.held_up
  | step _ _ sp => exact sp.held_up
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.CircuitMap ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
variable {q n : ℕ} {p : Params q} {E : Type} {V : View Plane E} {R : Type}
variable [CommRing R] {S : Type} [CommRing S] {V' : View Plane E}
variable (φ : R →+* S) (hv : V.center ≤ V'.center)
public def Setup.map (s : Setup p V n R) : Setup p V' n S where
  walls := s.walls
  ctrl := s.ctrl
  Y := sigMap φ s.Y
  hctrl := s.hctrl.mono hv
  hY := (s.hY.sigMap φ).mono_view hv
public def Branch.map (g : Branch p n E R) : Branch p n E S where
  x i := sigMap φ (g.x i)
  y j := sigMap φ (g.y j)
  w i j l := sigMap φ (g.w i j l)
public def Fork.map (f : Fork p n E R) : Fork p n E S where
  fst := f.fst.map φ
  snd := f.snd.map φ
theorem Branch.map_out (g : Branch p n E R) (d : ℕ) :
    (g.map φ).out d = sigMap φ (g.out d) := by
  simp [out, map]
theorem Fork.map_raw (f : Fork p n E R) (ctrl) (d : ℕ) :
    (f.map φ).raw ctrl d = sigMap φ (f.raw ctrl d) := by
  simp [raw, map, Branch.map_out, sigMap_scramble]
include hv
theorem Branch.Valid.map {g : Branch p n E R} {W U X Y} (hg : g.Valid V W U X Y) :
    (g.map φ).Valid V' W U (sigMap φ X) (sigMap φ Y) where
  sum_x := by rw [← hg.sum_x, map_sum]; rfl
  sum_y := by rw [← hg.sum_y, map_sum]; rfl
  sum_w i j := by
    change (∑ l, sigMap φ (g.w i j l)) = sigMap φ (g.x i) * sigMap φ (g.y j)
    rw [← map_sum, hg.sum_w, map_mul]
  held_x i := ((hg.held_x i).sigMap φ).mono_view hv
  held_y j := ((hg.held_y j).sigMap φ).mono_view hv
  held_w i j l := ((hg.held_w i j l).sigMap φ).mono_view hv
variable {s : Setup p V n R} {f : Fork p n E R} {x u a v : Sig n E R}
theorem Fork.Valid.map (hf : f.Valid s a v) :
    (f.map φ).Valid (s.map φ hv) (sigMap φ a) (sigMap φ v) :=
  ⟨hf.fst.map φ hv, hf.snd.map φ hv⟩
theorem Gap.map (sp : Gap p V x u a) :
    Gap p V' (sigMap φ x) (sigMap φ u) (sigMap φ a) where
  add_eq := by rw [← sp.add_eq, map_add]
  held_up := (sp.held_up.sigMap φ).mono_view hv
  held_down := (sp.held_down.sigMap φ).mono_view hv
theorem Run.map {d : ℕ} (hr : Run s u a d v) :
    Run (s.map φ hv) (sigMap φ u) (sigMap φ a) d (sigMap φ v) := by
  induction hr with
  | start sp => exact .start (sp.map φ hv)
  | @step d v v' a' f _ hf sp ih =>
    refine .step (a' := sigMap φ a') ih (hf.map φ hv) ?_
    rw [Fork.map_raw]
    exact sp.map φ hv
theorem Fork.Final.map (hf : f.Final s) : (f.map φ).Final (s.map φ hv) := by
  obtain ⟨_, _, _, hr, hf⟩ := hf
  exact ⟨_, _, _, hr.map φ hv, hf.map φ hv⟩
theorem Pulse.map {o : Sig n E R} (ho : Pulse s o) :
    Pulse (s.map φ hv) (sigMap φ o) := by
  obtain ⟨f, hf, rfl⟩ := ho
  exact ⟨_, hf.map φ hv, f.map_raw φ _ _⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Construct.Spec ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open Birth NumberField
public def Narrow {n : ℕ} {E R : Type} [Semiring R] (x : Sig n E (R × R)) (h : ℝ) : Prop :=
  ∀ i e, WidthLE (x i e).1 h ∧ WidthLE (x i e).2 h
public def BranchNarrow {q n : ℕ} {p : Params q} {E R : Type} [Semiring R]
    (b : Branch p n E (R × R)) (h : ℝ) : Prop :=
  (∀ i, Narrow (b.x i) h) ∧ (∀ j, Narrow (b.y j) h)
public abbrev Construction : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ C : ℝ, ∀ {q} (p : Params q), C ≤ p.B →
    ∀ {n} (S : State) (ctrl : S.E → Equiv.Perm (Fin n)) (Y : Sig n S.E (𝓞 K × 𝓞 K)),
      S.center.HoldsOn p.S ctrl → Held S.view p.Kin Y → Narrow Y (Real.log p.B) →
      ∃ (T : State) (f : Hom S T), Born f (n / p.B ^ 120 : ℝ) ∧
        ∃ s : Setup p T.view n (𝓞 K × 𝓞 K),
          s.ctrl = ctrl ∘ f ∧ s.Y = (fun i => Y i ∘ f) ∧
          ∃ g : Fork p n T.E (𝓞 K × 𝓞 K), g.Final s ∧
            Narrow (g.raw s.ctrl p.k) (p.k * Real.log p.B ^ 4) ∧
            BranchNarrow g.fst (p.k * Real.log p.B ^ 4) ∧
            BranchNarrow g.snd (p.k * Real.log p.B ^ 4)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Construct.Pulse ===
section
noncomputable section
open NumberField
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
namespace Build
section
variable {q : ℕ} (p : Params q)
public def step : ℝ := Real.log p.B ^ 4 / 10
public def fanFee (n : ℕ) : ℝ := n * (1 / p.W + 1 / p.W)
public def fee (n : ℕ) : ℝ := n * (1 / p.B ^ 160 + 1 / p.B ^ 160)
public def Room : Prop := 10 ^ 8 ≤ Real.log p.B
theorem step_nonneg : 0 ≤ step p := by
  unfold step
  positivity
variable {p}
namespace Room
variable (h : Room p)
include h
theorem log : Real.log p.B ≤ step p := by
  unfold step
  have hL : (10 ^ 8 : ℝ) ≤ Real.log p.B := h
  have hL1 : 1 ≤ Real.log p.B := by linarith
  have hL3 : 10 ≤ Real.log p.B ^ 3 :=
    (by linarith : (10 : ℝ) ≤ Real.log p.B).trans (le_self_pow₀ hL1 (by decide))
  have hmul : 10 * Real.log p.B ≤ Real.log p.B ^ 4 := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, pow_add, pow_one]
    exact mul_le_mul_of_nonneg_right hL3 (by linarith)
  linarith
theorem fan : 10000 * Real.log p.W ^ 2 ≤ step p := by
  unfold step
  have hL : (10 ^ 8 : ℝ) ≤ Real.log p.B := h
  have hW : Real.log p.W = 5000 * Real.log p.B := by
    rw [Params.W, Real.log_pow]
    push_cast
    rfl
  have hsq : (10 ^ 16 : ℝ) ≤ Real.log p.B ^ 2 := by
    have hmul := mul_le_mul hL hL (by positivity) (by linarith)
    rw [← sq] at hmul
    linarith
  have h4 : (25 * 10 ^ 11 : ℝ) * Real.log p.B ^ 2 ≤ Real.log p.B ^ 4 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  rw [hW]
  linarith
theorem gap : 1000 * Real.log p.B ≤ step p := by
  unfold step
  have hL : (10 ^ 8 : ℝ) ≤ Real.log p.B := h
  have hL1 : 1 ≤ Real.log p.B := by linarith
  have hL3 : 10000 ≤ Real.log p.B ^ 3 :=
    (by linarith : (10000 : ℝ) ≤ Real.log p.B).trans (le_self_pow₀ hL1 (by decide))
  have hmul : 10000 * Real.log p.B ≤ Real.log p.B ^ 4 := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, pow_add, pow_one]
    exact mul_le_mul_of_nonneg_right hL3 (by linarith)
  linarith
theorem two : Real.log 2 ≤ step p := by
  exact le_trans (Real.log_le_log (by positivity) (by linarith [p.B_ge])) h.log
theorem bins : Fintype.card p.Bin ≤ Real.exp (step p) := by
  refine p.card_bin_le.trans ?_
  rw [← Real.exp_log (pow_pos p.B_pos 381), Real.log_pow]
  apply Real.exp_le_exp.mpr
  have hL : (10 ^ 8 : ℝ) ≤ Real.log p.B := h
  have hgap := h.gap
  push_cast
  linarith
theorem fits {d : ℕ} (hd : d ≤ 10 * p.k) : d * step p ≤ p.B ^ 4 := by
  unfold step
  have hL : (10 ^ 8 : ℝ) ≤ Real.log p.B := h
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  have h1 : Real.log p.B / 5 ≤ Real.exp (Real.log p.B / 5) := by
    linarith [Real.add_one_le_exp (Real.log p.B / 5)]
  have h2 : (Real.log p.B / 5) ^ 5 ≤ p.B := calc
    (Real.log p.B / 5) ^ 5 ≤ Real.exp (Real.log p.B / 5) ^ 5 :=
      pow_le_pow_left₀ (by linarith) h1 5
    _ = Real.exp (5 * (Real.log p.B / 5)) := by rw [← Real.exp_nat_mul]; push_cast; rfl
    _ = p.B := by rw [show (5 : ℝ) * (Real.log p.B / 5) = Real.log p.B by ring, Real.exp_log p.B_pos]
  have hL4 : Real.log p.B ^ 4 ≤ p.B := by
    have h3125 : 3125 * Real.log p.B ^ 4 ≤ Real.log p.B ^ 5 := by
      rw [show (5 : ℕ) = 1 + 4 by rfl, pow_add, pow_one]
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) 4)
    rw [div_pow] at h2
    linarith
  have hd' : (d : ℝ) ≤ 10 * p.k := by exact_mod_cast hd
  calc (d : ℝ) * (Real.log p.B ^ 4 / 10)
      ≤ 10 * p.k * (Real.log p.B ^ 4 / 10) :=
        mul_le_mul_of_nonneg_right hd' (by positivity)
    _ = p.k * Real.log p.B ^ 4 := by ring
    _ ≤ p.B * p.B := mul_le_mul p.k_le hL4 (pow_nonneg (by linarith) 4) p.B_pos.le
    _ = p.B ^ 2 := by ring
    _ ≤ p.B ^ 4 := pow_le_pow_right₀ hB1 (by decide)
end Room
variable (p)
theorem fee_nonneg (n : ℕ) : 0 ≤ fee p n := by
  have := p.B_pos
  unfold fee
  positivity
theorem fee_branch (n : ℕ) :
    (Fintype.card p.Bin : ℝ) * Fintype.card p.Bin * fanFee p n ≤
      fee p n - (fanFee p n + fanFee p n) := by
  unfold fanFee fee
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  have hcard : (Fintype.card p.Bin : ℝ) * Fintype.card p.Bin + 2 ≤ p.B ^ 763 := by
    have hc := p.card_bin_le
    have hc2 : (Fintype.card p.Bin : ℝ) * Fintype.card p.Bin ≤ p.B ^ 762 := calc
      _ ≤ p.B ^ 381 * p.B ^ 381 :=
        mul_le_mul hc hc (Nat.cast_nonneg _) (pow_nonneg p.B_pos.le _)
      _ = p.B ^ 762 := by ring
    have h1 : (1 : ℝ) ≤ p.B ^ 762 := one_le_pow₀ hB1
    have h3 : 3 * p.B ^ 762 ≤ p.B ^ 763 := by
      rw [show (763 : ℕ) = 1 + 762 by rfl, pow_add, pow_one]
      exact mul_le_mul_of_nonneg_right (by linarith [p.B_ge]) (pow_nonneg p.B_pos.le _)
    linarith
  have hratio : ((Fintype.card p.Bin : ℝ) * Fintype.card p.Bin + 2) * (1 / p.W + 1 / p.W) ≤
      1 / p.B ^ 160 + 1 / p.B ^ 160 := by
    rw [show 1 / p.W + 1 / p.W = 2 / p.W by ring,
      show 1 / p.B ^ 160 + 1 / p.B ^ 160 = 2 / p.B ^ 160 by ring,
      mul_div_assoc', div_le_div_iff₀ p.W_pos (pow_pos p.B_pos 160), Params.W]
    calc ((Fintype.card p.Bin : ℝ) * Fintype.card p.Bin + 2) * 2 * p.B ^ 160
        ≤ p.B ^ 763 * 2 * p.B ^ 160 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (by positivity))
            (pow_nonneg p.B_pos.le 160)
      _ = 2 * p.B ^ 923 := by ring
      _ ≤ 2 * p.B ^ 5000 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (by decide)) (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg n)
  linarith
theorem fee_total (n : ℕ) : p.k * (3 * fee p n) ≤ n / p.B ^ 120 := by
  unfold fee
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  have h1 : (p.k : ℝ) * (3 * (1 / p.B ^ 160 + 1 / p.B ^ 160)) ≤ 1 / p.B ^ 120 := by
    rw [show (p.k : ℝ) * (3 * (1 / p.B ^ 160 + 1 / p.B ^ 160)) = 6 * p.k / p.B ^ 160 by ring,
      div_le_div_iff₀ (pow_pos p.B_pos 160) (pow_pos p.B_pos 120), one_mul]
    calc 6 * (p.k : ℝ) * p.B ^ 120 ≤ 6 * p.B * p.B ^ 120 :=
        mul_le_mul_of_nonneg_right (by linarith [p.k_le]) (pow_nonneg p.B_pos.le _)
      _ ≤ p.B * p.B * p.B ^ 120 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith [p.B_ge]) p.B_pos.le) (pow_nonneg p.B_pos.le _)
      _ = p.B ^ 122 := by ring
      _ ≤ p.B ^ 160 := pow_le_pow_right₀ hB1 (by decide)
  calc (p.k : ℝ) * (3 * (n * (1 / p.B ^ 160 + 1 / p.B ^ 160)))
      = n * (p.k * (3 * (1 / p.B ^ 160 + 1 / p.B ^ 160))) := by ring
    _ ≤ n * (1 / p.B ^ 120) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
    _ = n / p.B ^ 120 := by ring
public def allowance (d : ℕ) : ℝ := d * step p
theorem allowance_nonneg (d : ℕ) : 0 ≤ allowance p d :=
  mul_nonneg (Nat.cast_nonneg _) (step_nonneg _)
theorem allowance_mono : Monotone (allowance p) :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (step_nonneg _)
theorem allowance_succ (d : ℕ) : allowance p (d + 1) = allowance p d + step p := by
  simp [allowance, add_mul]
variable {n : ℕ} {E R : Type} [Ring R]
public def Width (x : Sig n E (R × R)) (d : ℕ) : Prop :=
  Narrow x (allowance p d)
namespace Width
variable {p} {x y : Sig n E (R × R)} {a b : ℕ}
theorem mono (hx : Width p x a) (hab : a ≤ b) : Width p x b := by
  have e := allowance_mono p hab
  exact fun i j => ⟨(hx i j).1.mono e, (hx i j).2.mono e⟩
theorem start (h : Room p) (hx : Narrow x (Real.log p.B)) : Width p x 1 := by
  have e : Real.log p.B ≤ allowance p 1 := by simpa [allowance] using h.log
  exact fun i j => ⟨(hx i j).1.mono e, (hx i j).2.mono e⟩
theorem finish (hx : Width p x (10 * p.k)) : Narrow x (p.k * Real.log p.B ^ 4) := by
  have e : allowance p (10 * p.k) = p.k * Real.log p.B ^ 4 := by
    unfold allowance step
    push_cast
    ring
  rwa [← e]
theorem scramble (hx : Width p x a) (π : E → Equiv.Perm (Fin n)) :
    Width p (scramble π x) a :=
  fun i j => hx ((π j).symm i) j
theorem sub (hx : Width p x a) (hy : Width p y a) (h : Room p) :
    Width p (x - y) (a + 1) := by
  have e := add_le_add_right h.two (allowance p a)
  intro i j
  rw [allowance_succ]
  exact ⟨((hx i j).1.sub_same (hy i j).1).mono e,
    ((hx i j).2.sub_same (hy i j).2).mono e⟩
theorem mul (hx : Width p x a) (hy : Width p y b) :
    Width p (x * y) (a + b) := by
  have e : allowance p (a + b) = allowance p a + allowance p b := by simp [allowance, add_mul]
  intro i j
  rw [e]
  exact ⟨(hx i j).1.mul (hy i j).1, (hx i j).2.mul (hy i j).2⟩
theorem sum {ι : Type} {s : Finset ι} {f : ι → Sig n E (R × R)}
    (hf : ∀ k ∈ s, Width p (f k) a) (hs : s.card ≤ Real.exp (step p)) :
    Width p (∑ k ∈ s, f k) (a + 1) := by
  intro i j
  simp only [allowance_succ, Finset.sum_apply, Prod.fst_sum, Prod.snd_sum]
  exact ⟨.sum_of_card (fun k hk => (hf k hk i j).1) hs,
    .sum_of_card (fun k hk => (hf k hk i j).2) hs⟩
end Width
end
open Birth
variable {q : ℕ} {p : Params q} {K : Type} [Field K]
variable {n : ℕ} {E : Type} {S T : State}
public abbrev Duo (K : Type) [Field K] := 𝓞 K × 𝓞 K
public abbrev Vec (K : Type) [Field K] (n : ℕ) := Fin n → Duo K
public def packet {I : Type} (y : E → I → Vec K n) (i : I) : Sig n E (Duo K) :=
  fun l e => y e i l
public def vec₁ (y : E → Vec K n × Vec K n) : Sig n E (Duo K) := fun l e => (y e).1 l
public def vec₂ (y : E → Vec K n × Vec K n) : Sig n E (Duo K) := fun l e => (y e).2 l
public def pull (f : Hom S T) (x : Sig n S.E (Duo K)) : Sig n T.E (Duo K) := fun l => x l ∘ f
public structure Packets (W : Walls p) (S : State) (U : Cell) (x : Sig n S.E (Duo K))
    (d : ℕ) (y : S.E → p.Bin → Vec K n) : Prop where
  total : ∑ i, packet y i = x
  held (i) : Held S.view (U ⊔ W.poly i) (packet y i)
  width (i) : Width p (packet y i) d
public structure Toolkit (K : Type) [Field K] (W : Walls p) : Prop where
  room : Room p
  fan {S : State} {U n x d} : Held S.view U x → Width p x d → d ≤ 10 * p.k →
    Can S (fanFee p n) fun T f (y : T.E → p.Bin → Vec K n) =>
      Packets W T U (pull f x) (d + 1) y
  gap {S : State} {n x d} : Held S.view p.Kcom x → Width p x d → d ≤ 10 * p.k →
    Can S (fee p n) fun T f (y : T.E → Vec K n × Vec K n) =>
      Gap p T.view (pull f x) (vec₁ y) (vec₂ y) ∧
        Width p (vec₁ y) (d + 1) ∧ Width p (vec₂ y) (d + 1)
theorem toolkit [NumberField K] (hr : Room p)
    (hf : Fan.Splitting K p.W) (hg : Fan.Splitting K p.B) :
    ∃ W : Walls p, Toolkit K W := by
  have hc : p.count ≤ p.W := calc
    (p.count : ℝ) ≤ Fintype.card p.Bin := by rw [p.card_bin]; push_cast; linarith
    _ ≤ p.B ^ 381 := p.card_bin_le
    _ ≤ p.W := by rw [Params.W]; exact pow_le_pow_right₀ (by linarith [p.B_ge]) (by decide)
  obtain ⟨wall, hwall, split⟩ := hf.split p.fan hc
  refine ⟨⟨wall, hwall⟩, hr, ?_, ?_⟩
  · intro S U n x d hx wx hd
    have hl := allowance_nonneg p d
    have hu : allowance p d ≤ p.W := (hr.fits hd).trans
      (by rw [Params.W]; exact pow_le_pow_right₀ (by linarith [p.B_ge]) (by decide))
    have inc : allowance p d + 10000 * Real.log p.W ^ 2 ≤ allowance p (d + 1) := by
      rw [allowance_succ]
      exact add_le_add_right hr.fan _
    have pair (i) :=
      (split S U (lead x i) hl hu (fun e => (wx i e).1) (hx.lead i)).prod
        (split S U (full x i) hl hu (fun e => (wx i e).2) (hx.full i))
    refine ((Can.pi pair).mono (by simp [fanFee, mul_add])).map
      (fun _ z j i => ((z i).1 j, (z i).2 j)) ?_
    intro T f z hz
    constructor
    · funext i e
      simp only [Finset.sum_apply]
      apply Prod.ext
      · rw [Prod.fst_sum]
        exact (hz i).1.1 e
      · rw [Prod.snd_sum]
        exact (hz i).2.1 e
    · exact fun j i => ((hz i).1.2.1 j).pair ((hz i).2.2.1 j)
    · exact fun j i e => ⟨((hz i).1.2.2 e j).mono inc, ((hz i).2.2.2 e j).mono inc⟩
  · intro S n x d hx wx hd
    have hl := allowance_nonneg p d
    have hu : allowance p d ≤ p.B ^ 4 := hr.fits hd
    have inc : allowance p d + 1000 * Real.log p.B ≤ allowance p (d + 1) := by
      rw [allowance_succ]
      exact add_le_add_right hr.gap _
    have pair (i) :=
      (hg.gap S p.Kcom (lead x i) hl hu (fun e => (wx i e).1) (hx.lead i)).prod
        (hg.gap S p.Kcom (full x i) hl hu (fun e => (wx i e).2) (hx.full i))
    refine ((Can.pi pair).mono (by simp [fee, mul_add])).map
      (fun _ z => (fun i => ((z i).1.1, (z i).2.1), fun i => ((z i).1.2, (z i).2.2))) ?_
    intro T f z hz
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · funext i e
      exact Prod.ext ((hz i).1.1 e) ((hz i).2.1 e)
    · exact fun i => (hz i).1.2.1.pair (hz i).2.2.1
    · exact fun i => (hz i).1.2.2.1.pair (hz i).2.2.2.1
    · exact fun i e => ⟨((hz i).1.2.2.2.1 e).mono inc, ((hz i).2.2.2.2.1 e).mono inc⟩
    · exact fun i e => ⟨((hz i).1.2.2.2.2 e).mono inc, ((hz i).2.2.2.2.2 e).mono inc⟩
variable {W : Walls p} {d : ℕ}
public def target (p : Params q) : ℝ := p.k * Real.log p.B ^ 4
theorem Room.sum (h : Room p) {s : Finset p.Bin} {x : p.Bin → Sig n E (Duo K)}
    (hx : ∀ i, Width p (x i) d) :
    Width p (∑ i ∈ s, x i) (d + 1) :=
  .sum (fun i _ => hx i)
    ((Nat.cast_le.mpr (Finset.card_le_univ _)).trans h.bins)
theorem Toolkit.branch (tk : Toolkit K W) (hd : d < p.k)
    {X Y : Sig n S.E (Duo K)} {U : Cell} (hU : p.Kcom ≤ U)
    (hX : Held S.view U X) (hY : Held S.view p.Kup Y)
    (wX : Width p X 2) (wY : Width p Y (10 * d)) :
    Can S (fee p n) fun T f (z : T.E → Vec K n) =>
      Width p (Function.swap z) (10 * d + 8) ∧
      ∃ b : Branch p n T.E (Duo K),
        b.Valid T.view W U (pull f X) (pull f Y) ∧
        b.out (d + 1) = Function.swap z ∧ BranchNarrow b (target p) := by
  refine ((tk.fan hX wX (by omega)).prod (tk.fan hY wY (by omega))).thenDo ?_
  intro T f xy hxy
  obtain ⟨hx, hy⟩ := hxy T (.id T)
  have prod (ij : p.Bin × p.Bin) := tk.fan
    (((hx.held ij.1).mono (hU.trans le_sup_left)).mul
      ((hy.held ij.2).mono (p.Kcom_le_Kup.trans le_sup_left)))
    (((hx.width ij.1).mul (hy.width ij.2)).mono
      (show _ ≤ 10 * d + 4 by omega))
    (by omega)
  refine ((Can.pi prod).mono ?_).map
    (fun _ w => ∑ i, ∑ j, ∑ l ∈ retained (d + 1) i j, w (i, j) l) ?_
  · simpa using fee_branch p n
  intro T' g z hz
  obtain ⟨hx', hy'⟩ := hxy T' g
  let b : Branch p n T'.E (Duo K) :=
    ⟨packet (fun e => (xy (g e)).1), packet (fun e => (xy (g e)).2),
      fun i j => packet (fun e => z e (i, j))⟩
  have v : b.Valid T'.view W U (pull (f.trans g) X) (pull (f.trans g) Y) :=
    ⟨hx'.total, hy'.total, fun i j => (hz (i, j)).total,
      hx'.held, hy'.held, fun i j => (hz (i, j)).held⟩
  have out : b.out (d + 1) = Function.swap
      (fun e => ∑ i, ∑ j, ∑ l ∈ retained (d + 1) i j, z e (i, j) l) := by
    funext k e
    simp [b, Branch.out, packet, Function.swap]
  refine ⟨?_, b, v, out, ?_, ?_⟩
  · rw [← out, Branch.out]
    exact tk.room.sum fun i => tk.room.sum fun j => tk.room.sum (hz (i, j)).width
  · exact fun i => ((hx'.width i).mono (by omega)).finish
  · exact fun j => ((hy'.width j).mono (by omega)).finish
public def later (s : Setup p S.view n (Duo K)) (f : Hom S T) : Setup p T.view n (Duo K) :=
  ⟨s.walls, s.ctrl ∘ f, pull f s.Y, s.hctrl.pull f.map, fun i => (s.hY i).pull f.map⟩
public def CanRun (s : Setup p S.view n (Duo K)) (d : ℕ) : Prop :=
  Can S (d * (3 * fee p n)) fun T f (av : T.E → Vec K n × Vec K n) =>
    Width p (vec₁ av) 2 ∧ Width p (vec₂ av) (10 * d) ∧
      ∃ u, Run (later s f) u (vec₁ av) d (vec₂ av)
public def CanEnd (s : Setup p S.view n (Duo K)) (d : ℕ) : Prop :=
  Can S (d * (3 * fee p n) + 2 * fee p n) fun T f (ar : T.E → Vec K n × Vec K n) =>
    Width p (vec₁ ar) 2 ∧ Width p (vec₂ ar) (10 * d + 9) ∧
      ∃ (u v : Sig n T.E (Duo K)) (b : Fork p n T.E (Duo K)),
        Run (later s f) u (vec₁ ar) d v ∧ b.Valid (later s f) (vec₁ ar) v ∧
        b.raw (later s f).ctrl (d + 1) = vec₂ ar ∧
        BranchNarrow b.fst (target p) ∧ BranchNarrow b.snd (target p)
namespace Toolkit
variable {s : Setup p S.view n (Duo K)}
theorem start (tk : Toolkit K s.walls) (w : Width p s.Y 1) :
    CanRun s 1 := by
  refine ((tk.gap s.held_b (w.scramble _) (by have := p.k_pos; omega)).mono ?_).map
    (fun _ z => (z.2, z.1)) ?_
  · push_cast
    linarith [fee_nonneg p n]
  · rintro T f z ⟨hz, w₁, w₂⟩
    exact ⟨w₂, w₁.mono (by decide), _, .start hz⟩
theorem fork (tk : Toolkit K s.walls) (w : Width p s.Y 1) (hd : d < p.k)
    (h : CanRun s d) : CanEnd s d := by
  refine Can.bind h (2 * fee p n) le_rfl ?_
  intro T f av hav
  obtain ⟨wa, wv, _, hr⟩ := hav T (.id T)
  let t := later s f
  have wy : Width p t.Y 1 := fun i e => w i (f e)
  have hc : T.center.HoldsOn p.Kup t.ctrl⁻¹ :=
    fun z hz => t.hctrl_inv z (p.Kup_le_S hz)
  have first := tk.branch hd p.Kcom_le_Kin t.hY
    (hr.held.scramble hc) (wy.mono (by decide)) (wv.scramble _)
  have second := tk.branch hd p.Kcom_le_Kdown hr.initial.held_down hr.held wa wv
  rw [two_mul]
  refine (first.prod second).map
    (fun e z => ((av e).1, fun i => z.1 ((t.ctrl e).symm i) - z.2 i)) ?_
  rintro U g z ⟨⟨w₁, b₁, h₁, e₁, n₁⟩, w₂, b₂, h₂, e₂, n₂⟩
  obtain ⟨wa', -, u, hr'⟩ := hav U g
  let π := (later s (f.trans g)).ctrl
  refine ⟨wa', (w₁.scramble π).sub w₂ tk.room, u, _, ⟨b₁, b₂⟩, hr', ⟨h₁, h₂⟩, ?_, n₁, n₂⟩
  change scramble π (b₁.out _) - b₂.out _ = _
  rw [e₁, e₂]
  rfl
theorem split_raw (tk : Toolkit K s.walls) (hd : d < p.k)
    (h : CanEnd s d) : CanRun s (d + 1) := by
  refine Can.bind h (fee p n) (by push_cast; exact le_of_eq (by ring)) ?_
  intro T f ar har
  obtain ⟨-, wr, _, _, _, -, hb, e, -⟩ := har T (.id T)
  have held : Held T.view p.Kcom (vec₂ ar) := e ▸ hb.held_raw (d + 1)
  refine (tk.gap held wr (by omega)).map (fun t z => ((ar t).1, z.1)) ?_
  rintro U g z ⟨hz, w, -⟩
  obtain ⟨wa, -, u, v, b, hr, hb', e', -⟩ := har U g
  refine ⟨wa, w.mono (by omega), u, .step (a' := vec₂ z) hr hb' ?_⟩
  rw [e']
  exact hz
theorem run (tk : Toolkit K s.walls) (w : Width p s.Y 1) (ld : 1 ≤ d) (hd : d ≤ p.k) :
    CanRun s d := by
  induction d, ld using Nat.le_induction with
  | base => exact tk.start w
  | succ d _ ih => exact tk.split_raw hd (tk.fork w hd (ih (by omega)))
end Toolkit
end Build
open Build Birth
theorem construct (split : Fan.SplittingThm) : Construction := by
  intro K _ _
  obtain ⟨C, splitK⟩ := split K
  refine ⟨max C (Real.exp (10 ^ 8)), ?_⟩
  intro q p hp n S ctrl Y hc hy wy
  have hr : Room p := (Real.le_log_iff_exp_le p.B_pos).mpr ((le_max_right ..).trans hp)
  have hB : C ≤ p.B := (le_max_left ..).trans hp
  have hW : C ≤ p.W := hB.trans
    (by rw [Params.W]; exact le_self_pow₀ (by linarith [p.B_ge]) (by decide))
  obtain ⟨W, tk⟩ := toolkit hr (splitK _ hW) (splitK _ hB)
  let s : Setup p S.view n (Duo K) := ⟨W, ctrl, Y, hc, hy⟩
  have w : Width p s.Y 1 := .start hr wy
  let d := p.k - 1
  have hk := p.k_ge
  have hd : d < p.k := by omega
  have de : d + 1 = p.k := by omega
  have run : CanRun s d := Toolkit.run tk w (by omega) hd.le
  have ending : CanEnd s d := Toolkit.fork tk w hd run
  obtain ⟨T, f, hf, ar, har⟩ := ending
  obtain ⟨-, wr, u, v, b, run', hb, e, n₁, n₂⟩ := har T (.id T)
  refine ⟨T, f, hf.mono ?_, later s f, rfl, rfl, b, ⟨u, _, v, run', hb⟩, ?_, n₁, n₂⟩
  · refine le_trans ?_ (fee_total p n)
    rw [← de]
    push_cast
    linarith only [fee_nonneg p n]
  · rw [de] at e
    rw [← e] at wr
    exact (wr.mono (by omega)).finish
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Derived ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
variable {q n : ℕ} {p : Params q} {E : Type} {V : View Plane E} {R : Type}
variable [CommRing R] {s : Setup p V n R} {d h : ℕ} {x y : Sig n E R}
namespace Derived
theorem pos (hx : Derived s d h x) : 0 < d := by
  induction hx <;> omega
theorem held (hx : Derived s d h x) : Held V p.Kcom x := by
  induction hx with
  | input => exact s.hY.mono p.Kcom_le_Kin
  | mono _ _ ih => exact ih
  | zero => exact .zero
  | sub _ _ ix iy => exact ix.sub iy
  | perm _ hπ ih => exact ih.scramble (fun z hz ↦ hπ z (p.Kcom_le_S hz))
  | gap _ sp => exact sp.held_up.mono p.Kcom_le_Kup
  | fan _ hw i => exact (hw i).mono le_sup_left
  | filtered _ _ _ _ _ hw => exact (hw _).mono le_sup_left
theorem neg (hx : Derived s d h x) : Derived s d h (-x) := by
  simpa using (Derived.zero hx.pos).sub hx
theorem add (hx : Derived s d h x) (hy : Derived s d h y) :
    Derived s d h (x + y) := by
  simpa using hx.sub hy.neg
theorem sum {I : Type} {t : Finset I} {z : I → Sig n E R} (hd : 0 < d)
    (hz : ∀ i ∈ t, Derived s d h (z i)) :
    Derived s d h (∑ i ∈ t, z i) :=
  Finset.sum_induction _ _ (fun _ _ ↦ add) (zero hd) hz
theorem gap_down (hx : Derived s d h x) {u a : Sig n E R}
    (sp : Gap p V x u a) : Derived s d h a := by
  simpa [← sp.add_eq] using hx.sub (hx.gap sp)
end Derived
theorem Setup.derived_b (s : Setup p V n R) :
    Derived s 1 1 s.b :=
  Derived.input.perm s.hctrl
namespace Branch.Valid
variable {g : Branch p n E R} {U : Cell} {X Y : Sig n E R}
theorem derived_x (hg : g.Valid V s.walls U X Y) (hU : p.Kcom ≤ U)
    (hX : Derived s 1 h X) (i : p.Bin) :
    Derived s 1 h (g.x i) :=
  .fan (hg.sum_x.symm ▸ hX)
    (fun _ ↦ (hg.held_x _).mono (sup_le_sup_right hU _)) i
theorem derived_y (hg : g.Valid V s.walls U X Y)
    (hY : Derived s d h Y) (j : p.Bin) :
    Derived s d h (g.y j) :=
  .fan (hg.sum_y.symm ▸ hY)
    (fun _ ↦ (hg.held_y _).mono (sup_le_sup_right p.Kcom_le_Kup _)) j
theorem derived_w (hg : g.Valid V s.walls U X Y) (hU : p.Kcom ≤ U)
    (hX : Derived s 1 h X) (hY : Derived s d h Y)
    {i j l : p.Bin} (hr : i.Retain j l (d + 1)) :
    Derived s (d + 1) (h + 1) (g.w i j l) :=
  .filtered (hg.derived_x hU hX i) (hg.derived_y hY j)
    ((hg.held_x i).mono (sup_le_sup_right hU _))
    ((hg.held_y j).mono (sup_le_sup_right p.Kcom_le_Kup _))
    (hg.sum_w i j) (hg.held_w i j) hr
theorem derived_out (hg : g.Valid V s.walls U X Y) (hU : p.Kcom ≤ U)
    (hX : Derived s 1 h X) (hY : Derived s d h Y) :
    Derived s (d + 1) (h + 1) (g.out (d + 1)) := by
  have hd : 0 < d + 1 := Nat.succ_pos _
  exact .sum hd (fun _ _ ↦ .sum hd (fun _ _ ↦ .sum hd fun _ hl ↦
    hg.derived_w hU hX hY (mem_retained.mp hl)))
end Branch.Valid
variable {u a v : Sig n E R} {f : Fork p n E R}
theorem Fork.Valid.derived_raw (hf : f.Valid s a v) (ha : Derived s 1 (h + 1) a)
    (hv : Derived s d h v) :
    Derived s (d + 1) (h + 3) (f.raw s.ctrl (d + 1)) := by
  have hv' : Derived s d (h + 1) (scramble s.ctrl⁻¹ v) := hv.perm s.hctrl_inv
  have hY : Derived s 1 (h + 1) s.Y := Derived.input.mono (Nat.zero_le _)
  have hf₁ := hf.fst.derived_out p.Kcom_le_Kin hY hv'
  have hf₂ := hf.snd.derived_out p.Kcom_le_Kdown ha (hv.mono (Nat.le_succ h))
  exact (hf₁.perm s.hctrl).sub (hf₂.mono (Nat.le_succ _))
theorem Run.derived_u (hr : Run s u a d v) : Derived s 1 1 u :=
  s.derived_b.gap hr.initial
theorem Run.derived_a (hr : Run s u a d v) : Derived s 1 1 a :=
  s.derived_b.gap_down hr.initial
theorem Run.derived (hr : Run s u a d v) : Derived s d (3 * d) v := by
  induction hr with
  | start sp =>
    exact (s.derived_b.gap sp).mono (by decide)
  | step prev hf sp ih =>
    rw [Nat.mul_succ]
    exact (hf.derived_raw (prev.derived_a.mono (Nat.succ_pos _)) ih).gap sp
theorem Run.derived_raw (hr : Run s u a d v) (hf : f.Valid s a v) :
    Derived s (d + 1) (3 * (d + 1)) (f.raw s.ctrl (d + 1)) := by
  rw [Nat.mul_succ]
  exact hf.derived_raw (hr.derived_a.mono (Nat.succ_pos _)) hr.derived
theorem Pulse.derived {o : Sig n E R} (ho : Pulse s o) : Derived s p.k (3 * p.k) o := by
  rcases ho with ⟨f, ⟨u, a, v, hr, hf⟩, rfl⟩
  simpa only [Nat.sub_add_cancel p.k_pos] using hr.derived_raw hf
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Mirror ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
open scoped Classical
open Reflection.Mirror
theorem mirrorData {q : ℕ} (p : Params q) :
    MirrorData p.T p.K0sites p.Kinsites p.Ssites where
  one_le := by
    rw [T]
    exact one_le_pow₀ (by linarith [p.B_ge])
  origin := by simp [K0sites]
  subset := Finset.subset_insert _ _
  upper := by simp [K0sites, p.W_pos.le]
  zero_cone P hP hcone := by
    intro x hx
    simp only [K0sites, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · simp
    · simpa [plane_inner] using (mul_nonneg hP.le p.W_pos.le)
    · simpa [plane_inner, ← add_mul] using
        mul_nonpos_of_nonpos_of_nonneg (show P 0 + P 1 ≤ 0 by linarith) p.W_pos.le
  same_support P _ hcone x hx := by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · refine ⟨0, by simp [K0sites], ?_⟩
      simp [plane_inner, lowerSite]
      linarith only [mul_le_mul_of_nonneg_left hcone p.W_pos.le]
    · exact ⟨x, hx', le_rfl⟩
  shared := p.zero_mem_Ssites
  lower := by
    have he : 0 ≤ p.extent := pow_nonneg p.B_pos.le _
    intro x hx
    simp only [Ssites, common, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals simp [upTip, lowerSite, p.W_pos.le, pow_nonneg p.B_pos.le, he]
  axis := by
    have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
    have ht : p.T ≤ p.extent := by rw [T, extent]; exact pow_le_pow_right₀ hB1 (by decide)
    refine ⟨-p.extent, p.extent, neg_le_neg ht, ht, by simp [Ssites], by simp [Ssites], ?_⟩
    have hw : p.W ≤ p.extent := by rw [W, extent]; exact pow_le_pow_right₀ hB1 (by decide)
    have he : 0 ≤ p.extent := p.W_pos.le.trans hw
    simp [K0sites, he, hw, (neg_nonpos.mpr he).trans p.W_pos.le,
      (neg_nonpos.mpr p.W_pos.le).trans he]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Support ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped Classical
variable {q : ℕ} (p : Params q) (P : Plane)
private theorem coords {K : Cell} (x y : ℝ) (h : !₂[x, y] ∈ K) :
    P 0 * x + P 1 * y ≤ K.support P := by
  simpa [plane_inner, mul_comm] using K.inner_le_support h P
theorem Kcom_horizontal :
    -p.W * P 0 ≤ p.Kcom.support P := by
  rw [mul_comm]
  simpa using (coords P (K := p.Kcom) (-p.W) 0 (Cell.mem_hull (by simp [common])))
theorem Kcom_lower :
    p.W * (-p.T * P 0 - P 1) ≤ p.Kcom.support P := by
  rw [show p.W * (-p.T * P 0 - P 1) =
    P 0 * (-p.W * p.T) + P 1 * (-p.W) by ring]
  exact coords P _ _ (Cell.mem_hull (by simp [common, lowerSite]))
theorem Kin_diagonal :
    p.W * (P 0 + P 1) ≤ p.Kin.support P := by
  rw [mul_comm, add_mul]
  exact coords P _ _ (Cell.mem_hull (by simp [Kinsites, K0sites]))
theorem S_lower :
    p.B ^ 6000 * (|P 0| + max (-P 1) 0) ≤ p.S.support P := by
  change p.extent * _ ≤ _
  have he : 0 ≤ p.extent := pow_nonneg p.B_pos.le _
  rw [mul_comm, add_mul, abs_eq_max_neg, max_mul_of_nonneg _ _ he, max_mul_of_nonneg _ _ he,
    neg_mul, ← mul_neg, neg_mul, ← mul_neg, show 0 * p.extent = P 1 * 0 by simp]
  simp only [max_def]; split_ifs
  all_goals exact coords P _ _ (Cell.mem_hull (by simp [Ssites]))
theorem S_horizontal :
    p.B ^ 6000 * |P 0| ≤ p.S.support P :=
  le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (le_max_right _ _))
    (pow_nonneg p.B_pos.le _)) (p.S_lower P)
private theorem gap_scale : p.g * p.B ^ 210 = p.B ^ 10 := by
  rw [show 210 = 200 + 10 by rfl, pow_add, ← mul_assoc, g,
    inv_mul_cancel₀ (pow_ne_zero _ p.B_pos.ne'), one_mul]
variable {P}
theorem Kup_lower (h : 0 < P 0) (hs : slope P ≤ 2 * p.g) :
    p.B ^ 10 * P 0 ≤ p.Kup.support P := by
  have hm : p.upTip ∈ p.Kup := Cell.seg_le.mp le_sup_right
  apply le_trans _ (coords P _ _ hm)
  have := mul_le_mul_of_nonneg_right ((div_le_iff₀ h).mp hs) (pow_nonneg p.B_pos.le 210)
  linarith only [this, congrArg (· * P 0) p.gap_scale]
theorem Kdown_lower (h : 0 < P 0) (hs : -(2 * p.g) ≤ slope P) :
    p.B ^ 10 * P 0 ≤ p.Kdown.support P := by
  have hm : p.downTip ∈ p.Kdown := Cell.seg_le.mp le_sup_right
  apply le_trans _ (coords P _ _ hm)
  have := mul_le_mul_of_nonneg_right ((le_div_iff₀ h).mp hs) (pow_nonneg p.B_pos.le 210)
  linarith only [this, congrArg (· * P 0) p.gap_scale]
private theorem gap_cost (h : p.eta ≤ P 0) : p.B ^ 4 < p.B ^ 10 * P 0 := by
  have hB1 : 1 < p.B := lt_of_lt_of_le (by norm_num) p.B_ge
  calc p.B ^ 4 < p.B ^ 8 := pow_lt_pow_right₀ hB1 (by decide)
    _ = p.B ^ 10 * p.eta := by
      rw [eta, show (10 : ℕ) = 8 + 2 by rfl, pow_add, mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ p.B_pos.ne'), mul_one]
    _ ≤ p.B ^ 10 * P 0 := mul_le_mul_of_nonneg_left h (pow_nonneg p.B_pos.le _)
theorem Kup_slope (h : p.eta ≤ P 0) (hU : p.Kup.support P ≤ p.B ^ 4) :
    2 * p.g < slope P := by
  by_contra! hs
  exact (p.gap_cost h).not_ge ((p.Kup_lower (p.eta_pos.trans_le h) hs).trans hU)
theorem Kdown_slope (h : p.eta ≤ P 0) (hD : p.Kdown.support P ≤ p.B ^ 4) :
    slope P < -(2 * p.g) := by
  by_contra! hs
  exact (p.gap_cost h).not_ge ((p.Kdown_lower (p.eta_pos.trans_le h) hs).trans hD)
theorem Kin_slope (h : p.eta ≤ P 0) (hI : p.Kin.support P ≤ p.B ^ 4) :
    slope P < -(2 * p.g) := by
  by_contra! hs
  have hp := p.eta_pos.trans_le h
  have hl : P 0 / 2 ≤ P 0 + P 1 := by
    have hsmall : 2 * p.g ≤ 1 / 2 := by
      rw [g, mul_inv_le_iff₀ (pow_pos p.B_pos _)]
      have h4 : (4 : ℝ) ≤ p.B ^ 200 :=
        (by linarith [p.B_ge] : (4 : ℝ) ≤ p.B).trans
          (le_self_pow₀ (by linarith [p.B_ge]) (by decide))
      linarith
    linarith only [(le_div_iff₀ hp).mp hs, mul_le_mul_of_nonneg_right hsmall hp.le]
  have := (mul_le_mul_of_nonneg_left hl p.W_pos.le).trans ((p.Kin_diagonal P).trans hI)
  have hbig : p.B ^ 4 < p.W * (P 0 / 2) := by
    have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
    have hB2 : 2 < p.B := by linarith [p.B_ge]
    have h1 : 2 * p.B ^ 4 < p.B ^ 4998 := calc
      2 * p.B ^ 4 < p.B * p.B ^ 4 := mul_lt_mul_of_pos_right hB2 (pow_pos p.B_pos _)
      _ = p.B ^ 5 := by ring
      _ ≤ p.B ^ 4998 := pow_le_pow_right₀ hB1 (by decide)
    have h2 : p.B ^ 4998 / 2 = p.W * (p.eta / 2) := by
      rw [W, eta, show (5000 : ℕ) = 4998 + 2 by rfl, pow_add, ← mul_div_assoc, mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ p.B_pos.ne'), mul_one]
    exact (by linarith : p.B ^ 4 < p.B ^ 4998 / 2).trans_le
      (h2 ▸ mul_le_mul_of_nonneg_left (by linarith) p.W_pos.le)
  exact (not_le_of_gt hbig) this
theorem gap_unique (h : p.eta ≤ P 0) :
    p.B ^ 4 < p.Kup.support P ∨ p.B ^ 4 < p.Kdown.support P := by
  by_contra! hh
  linarith only [p.Kup_slope h hh.1, p.Kdown_slope h hh.2, p.g_pos]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Wall ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {q : ℕ} (p : Params q) {P : Plane}
theorem wall_large (h : p.eta ≤ P 0) : p.B ^ 4 < p.W * ‖P‖ := by
  have h' : p.eta ≤ ‖P‖ :=
    h.trans ((le_abs_self _).trans (PiLp.norm_apply_le P 0))
  have hB1 : 1 < p.B := lt_of_lt_of_le (by norm_num) p.B_ge
  have h1 : p.B ^ 4 < p.B ^ 4998 := pow_lt_pow_right₀ hB1 (by decide)
  have h2 : p.B ^ 4998 = p.W * p.eta := by
    rw [W, eta, show (5000 : ℕ) = 4998 + 2 by rfl, pow_add, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ p.B_pos.ne'), mul_one]
  exact h1.trans_le (h2 ▸ mul_le_mul_of_nonneg_left h' p.W_pos.le)
variable {p}
namespace Bin
variable {i j : p.Bin} {U V : Cell}
theorem eq_of_sector_cover (hi : P ∈ i.sector) (hj : P ∈ p.fan.cover j) : i = j :=
  p.fan.unique hi hj
theorem eq_of_sector (hi : P ∈ i.sector) (hj : P ∈ j.sector) : i = j :=
  eq_of_sector_cover hi (p.fan.inside_subset_cover j hj)
theorem reg.notMem_sector (hi : i.reg)
    (hP : 0 < P 0) (hs : slope P ∈ i.I) (hj : j ≠ i) : P ∉ j.sector :=
  fun h => hj (eq_of_sector_cover h (hi.cover hP hs))
theorem Wall.mono (h : i.Wall U) (hle : U ≤ V) : i.Wall V :=
  fun P hp => (h P hp).trans (Cell.support_mono hle P)
theorem Wall.sector (h : i.Wall U)
    (hP : p.eta ≤ P 0) (hs : U.support P ≤ p.B ^ 4) :
    P ∈ i.sector := by
  by_contra ho
  exact (p.wall_large hP).not_ge ((h P ho).trans hs)
theorem Wall.unique (hi : i.Wall U) (hj : j.Wall V)
    (hP : p.eta ≤ P 0) (hU : U.support P ≤ p.B ^ 4) (hV : V.support P ≤ p.B ^ 4) :
    i = j :=
  eq_of_sector (hi.sector hP hU) (hj.sector hP hV)
theorem Wall.near (h : i.Wall U) (hs : U.support P ≤ p.B ^ 4) :
    P ∈ i.sector ∨ p.W * ‖P‖ ≤ p.B ^ 4 :=
  or_iff_not_imp_left.mpr fun hp => (h P hp).trans hs
theorem Retain.pin {x y w : p.Bin} {d : ℕ} {X Y : Plane}
    (h : x.Retain y w (d + 1)) (hd : 0 < d)
    (hx : x.Wall U) (hy : y.Wall V)
    (hX : U.support X ≤ p.B ^ 4) (hY : V.support Y ≤ p.B ^ 4)
    (e : X + Y = P) (hP : 0 < P 0) (hB : P 0 ≤ p.B ^ 2)
    (hs : slope P ∈ w.I) :
    |X 0 - P 0 / (d + 1 : ℕ)| ≤ (p.B ^ 8)⁻¹ ∧
      |Y 0 / d - P 0 / (d + 1 : ℕ)| ≤ (p.B ^ 8)⁻¹ :=
  h.pin_of_near hd (hx.near hX) (hy.near hY) e hP hB hs
end Bin
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Integration.Foundation ===
section
noncomputable section
open Filter NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
public abbrev Labels (q n : ℕ) :=
  ((Fin n → ZMod q) × Equiv.Perm (Fin n)) × (Fin n → ZMod q)
namespace Initial
variable {K : Type} [Field K] [NumberField K] (Q : DigitPrime K)
variable {q n : ℕ}
public def ctrl (e : Labels q n) : Equiv.Perm (Fin n) :=
  e.1.2
public def input : Sig n (Labels Q.q n) (𝓞 K × 𝓞 K) :=
  fun l e ↦ (Q.repOne (e.1.1 l), Q.repOne (e.2 l) + Q.α * Q.repOne (e.1.1 l))
public def height : ℝ :=
  2 * (Q.c + Q.C) + Real.log 2
lemma height_ge : Q.c + Q.C ≤ height Q := by
  unfold height
  linarith [Q.c_pos, Q.C_pos, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
lemma height_pos : 0 < height Q :=
  (add_pos Q.c_pos Q.C_pos).trans_le (height_ge Q)
variable (l : Fin n) (e : Labels Q.q n)
lemma width_fst : WidthLE (input Q l e).1 (height Q) :=
  (Q.width_repOne _).mono (height_ge Q)
lemma width_snd : WidthLE (input Q l e).2 (height Q) := by
  rw [height, two_mul]
  refine .add_same ((Q.width_repOne _).mono ?_) (Q.width_α.mul (Q.width_repOne _))
  exact le_add_of_nonneg_right (add_pos Q.c_pos Q.C_pos).le
lemma res_fst : Q.res (input Q l e).1 = e.1.1 l :=
  Q.res_repOne _
lemma res_snd : Q.res (input Q l e).2 = e.2 l := by
  simp [input]
lemma residual :
    (input Q l e).2 - Q.α * (input Q l e).1 = Q.repOne (Q.res (input Q l e).2) := by
  rw [res_snd]
  exact add_sub_cancel_right _ _
end Initial
namespace Initial
open Reflection.Mirror
variable {q : ℕ} (p : Params q) (n : ℕ)
public abbrev start [Fact q.Prime] : Birth.State where
  E := Labels q n
  view := (baseView q n p.Ssites p.Kinsites).prod (View.copies p.Kinsites id)
variable {n}
public def extra (D : Finset Plane) : View Plane (Labels q n) :=
  View.copies D Prod.snd
public def toll (D : Finset Plane) : ℝ :=
  Real.log q * ((p.Kin ⊔ Cell.hull D).width - p.Kin.width)
public def reveal : View Plane (Labels q n) :=
  View.copy !₂[-1, 1] (permuted ∘ Prod.fst)
lemma extra_empty : extra (q := q) (n := n) ∅ = ⊥ := by
  apply View.ext; intro _ _ _
  simp [extra]
lemma toll_empty : toll p ∅ = 0 := by
  rw [toll, Cell.hull_empty, show (0 : Cell) = ⊥ from rfl, sup_bot_eq, sub_self, mul_zero]
variable (n)
lemma holds_ctrl [Fact q.Prime] : (start p n).center.HoldsOn p.S ctrl := by
  rw [Params.S, Cell.coe_hull]
  exact .convexHull (.insert_zero fun _ hx ↦ .actual fun _ _ h ↦ h.1.1.2 hx)
lemma held_input {K : Type} [Field K] [NumberField K] (Q : DigitPrime K)
    (p : Params Q.q) : Held (start p n).view p.Kin (input Q) := by
  intro i
  rw [Params.Kin, Cell.coe_hull]
  refine .convexHull (.insert_zero fun _ hx ↦ .actual ?_)
  intro e e' h
  have hy : e.1.1 = e'.1.1 := h.1.1.1 hx
  have ha : e.2 = e'.2 := h.1.2 hx
  simp only [input, hy, ha]
variable [Fact q.Prime]
open scoped Classical
lemma start_extra (D : Finset Plane) :
    ((start p n).view ⊔ extra D : View Plane (Labels q n)) =
      (baseView q n p.Ssites p.Kinsites).prod (View.copies (p.Kinsites ∪ D) id) := by
  apply View.ext; intro _ _ _
  simp only [extra, View.rel_sup, View.rel_prod, View.rel_copies, Finset.mem_union,
    or_imp, and_assoc, id_eq]
lemma start_extra_reveal (D : Finset Plane) :
    ((start p n).view ⊔ extra D ⊔ reveal : View Plane (Labels q n)) =
      (baseView q n p.Ssites p.Kinsites ⊔ View.copy !₂[-1, 1] permuted).prod
        (View.copies (p.Kinsites ∪ D) id) := by
  rw [start_extra]
  apply View.ext; intro _ _ _
  simp only [reveal, View.rel_sup, View.rel_prod, View.rel_copy, Function.comp_apply]
  exact and_right_comm
end Initial
open Primes
public def exponent : ℕ := 200000
lemma exponent_pos : 0 < exponent := by decide
variable {K : Type} [Field K] [NumberField K] (Q : DigitPrime K)
variable {sa : ScaleParams} {s : Scale Q.q sa}
public structure Tuned (p : Params Q.q) (d : Digit s) : Prop where
  prime_large : 10 ^ 6 ≤ Q.q
  B : p.B = d.R
  k : p.k = if d.low then s.m else Q.q
  input : Initial.height Q ≤ Real.log p.B
  input_le : Initial.height Q ≤ s.b
  prime_le : (Q.q : ℝ) ≤ Real.log p.B
  secant : 1000 * (Q.q : ℝ) ^ 2 ≤ p.B
lemma exists_tuned (sa : ScaleParams) (hq : 10 ^ 6 ≤ Q.q) (x : ℝ) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ d : Digit s, ∃ p : Params Q.q, Tuned Q p d ∧ x ≤ p.B := by
  filter_upwards [Digit.eventually_R_ge (1000 * (Q.q : ℝ) ^ 2),
    Digit.eventually_R_ge (Real.exp Q.q),
    Digit.eventually_R_ge (Real.exp (Initial.height Q)), Digit.eventually_R_ge x,
    Scale.tendsto_b_real.eventually (eventually_ge_atTop (Initial.height Q))]
    with s h₁ h₂ h₃ h₄ h₅ d
  have hq' : (10 : ℝ) ^ 6 ≤ Q.q := by exact_mod_cast hq
  have hR : 100 * (Q.q : ℝ) ≤ d.R := by nlinarith [h₁ d]
  let p : Params Q.q :=
    { k := if d.low then s.m else Q.q
      B := d.R
      q_ge := Q.q_one_lt
      k_ge := by split; exact s.m_ge; exact Q.q_one_lt
      k_pow := by
        split
        · exact ⟨_, s.m_pow⟩
        · exact ⟨1, (pow_one _).symm⟩
      k_le := by
        split
        · next h =>
            rw [d.R_low h]
            exact le_self_pow₀ (by exact_mod_cast s.m_pos) (by decide)
        · linarith
      q_bound := hR
      B_ge := by linarith }
  exact ⟨p,
    { prime_large := hq
      B := rfl
      k := rfl
      input := (Real.le_log_iff_exp_le p.B_pos).mpr (h₃ d)
      input_le := h₅
      prime_le := (Real.le_log_iff_exp_le p.B_pos).mpr (h₂ d)
      secant := h₁ d },
    h₄ d⟩
variable {Q} {p : Params Q.q} {d : Digit s}
namespace Tuned
lemma k_low (h : Tuned Q p d) (hl : d.low) : p.k = s.m :=
  h.k.trans (if_pos hl)
lemma k_high (h : Tuned Q p d) (hl : ¬ d.low) : p.k = Q.q :=
  h.k.trans (if_neg hl)
lemma B_low (h : Tuned Q p d) (hl : d.low) : p.B = (s.m : ℝ) ^ 100 :=
  h.B.trans (d.R_low hl)
lemma τ (h : Tuned Q p d) : p.B⁻¹ ≤ d.τ := by
  rw [h.B, ← d.τ_sq]
  exact pow_le_of_le_one d.τ_pos.le d.τ_le_one (by decide)
lemma accuracy (h : Tuned Q p d) : p.B⁻¹ ≤ exponent / d.R := by
  rw [h.B, ← one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast exponent_pos) d.R_pos.le
lemma raw_size (h : Tuned Q p d) :
    p.B ^ 2000 ≤ (s.m : ℝ) ^ exponent := by
  rw [h.B, show exponent = 100 * 2000 from rfl, pow_mul]
  exact pow_le_pow_left₀ d.R_pos.le d.R_upper _
private lemma raw_width_aux (h : Tuned Q p d) (hl : ¬ d.low) :
    p.k * Real.log p.B ^ 4 ≤ Real.log d.R ^ 5 := by
  rw [h.k_high hl]
  calc
    _ ≤ Real.log p.B * Real.log p.B ^ 4 :=
      mul_le_mul_of_nonneg_right h.prime_le (by positivity)
    _ = _ := by rw [← pow_succ', h.B]
lemma raw_width (h : Tuned Q p d) (hl : ¬ d.low) :
    p.k * Real.log p.B ^ 4 ≤ Real.log d.R ^ exponent :=
  (h.raw_width_aux hl).trans (pow_le_pow_right₀ d.one_le_log_R (by decide))
lemma raw_bank_width (h : Tuned Q p d) (hl : ¬ d.low) :
    p.k * Real.log p.B ^ 4 ≤ Real.log s.m ^ exponent := by
  have hlower : 10 ^ 6 ≤ Real.log d.R :=
    le_trans (by exact_mod_cast h.prime_large) (h.B ▸ h.prime_le)
  have hupper : Real.log d.R ≤ 100 * Real.log s.m := by
    convert Real.log_le_log d.R_pos d.R_upper using 1
    rw [Real.log_pow]
    norm_num
  have hm : 100 ≤ Real.log s.m := by linarith
  calc
    _ ≤ Real.log d.R ^ 5 := h.raw_width_aux hl
    _ ≤ (Real.log s.m ^ 2) ^ 5 := by
      refine pow_le_pow_left₀ (by linarith) (hupper.trans ?_) _
      rw [sq]
      exact mul_le_mul_of_nonneg_right hm (by linarith)
    _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by decide)
lemma low_width (h : Tuned Q p d) (hl : d.low) {x : 𝓞 K}
    (hx : WidthLE x (p.k * Real.log p.B ^ 4)) :
    WidthLE (Q.quotPow d.j 1 p.k * x)
      (d.j * Q.c + s.m * Real.log d.R ^ exponent) := by
  refine ((Q.width_quotPow _ _ _).mul hx).mono ?_
  rw [← h.k_low hl, Nat.cast_one, one_mul]
  rw [add_assoc]
  refine add_le_add (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) Q.c_pos.le)) ?_
  have hC := (Initial.height_ge Q).trans h.input
  have hC' : Q.C ≤ Real.log p.B := by linarith [Q.c_pos]
  have hl3 : 3 ≤ Real.log p.B :=
    le_trans (by exact_mod_cast (show 3 ≤ Q.q from le_trans (by decide) h.prime_large)) h.prime_le
  have hl1 : 1 ≤ Real.log p.B := by linarith
  have hk : (1 : ℝ) ≤ p.k := by exact_mod_cast p.k_pos
  calc
    _ ≤ (2 * p.k) * Real.log p.B ^ 4 + p.k * Real.log p.B ^ 4 := by
      have := Q.C_pos
      gcongr
      · linarith
      · exact hC'.trans (le_self_pow₀ hl1 (by decide))
    _ = p.k * (Real.log p.B ^ 4 * 3) := by ring
    _ ≤ p.k * (Real.log p.B ^ 4 * Real.log p.B) := by gcongr
    _ ≤ _ := by
      rw [← pow_succ, ← h.B]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl1 (by decide)) (Nat.cast_nonneg _)
end Tuned
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Engine ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
open OAI.NumberTheory.Transcendence.Tensor
variable {q : ℕ}
public def thin (p : Params q) (K : Cell) : Set Plane :=
  {P | K.support P ≤ p.B ^ 4}
public def Wide (p : Params q) (K : Cell) : Prop :=
  ∀ P : Plane, p.B ^ 6000 * |P 0| ≤ K.support P
variable {p : Params q}
lemma Wide.step {K : Cell} (hK : Wide p K) {w : Window p}
    {i h : ℕ} (hi : 0 < i)
    {X Y : Plane} (hP : X + Y ∈ w.band i (h + 1))
    (hX : X ∈ thin p K) : Y ∈ w.band i h :=
  w.step_controller hi hP ((hK X).trans hX)
variable {E : Type}
public structure Propagator (w : Window p) (V : View Plane E) (R : Type) [CommRing R] where
  Good : ℕ → (E → R) → Set Plane → Prop
  subset {i x U W} : Good i x U → W ⊆ U → Good i x W
  union {i x U W} : Good i x U → Good i x W → Good i x (U ∪ W)
  zero {i U} : Good i 0 U
  sub {i x y U} : Good i x U → Good i y U → Good i (x - y) U
  wall {K : Cell} {x : E → R} {i h : ℕ} :
    V.center.HoldsOn K x → i ≤ p.k →
    Good i x (w.band i h ∩ (thin p K)ᶜ)
  mul {A B K : Cell} {x y : E → R} {i h : ℕ} :
    V.center.HoldsOn A x → V.center.HoldsOn B y →
    Good 1 x (w.band 1 h) → Good i y (w.band i h) →
    0 < i → i + 1 ≤ p.k →
    (∀ X Y : Plane, X + Y ∈ w.band (i + 1) (h + 1) ∩ thin p K →
      X ∈ thin p A → Y ∈ thin p B → X ∈ w.band 1 h ∧ Y ∈ w.band i h) →
    Good (i + 1) (x * y) (w.band (i + 1) (h + 1) ∩ thin p K)
  bit {K : Cell} {z x : E → R} {i h : ℕ} :
    V.center.HoldsOn K z → Wide p K → (∀ e, z e = 0 ∨ z e = 1) →
    Good i x (w.band i h) → 0 < i → i ≤ p.k →
    Good i (z * x) (w.band i (h + 1))
namespace Propagator
variable {w : Window p} {V : View Plane E} {R : Type} [CommRing R]
  (T : Propagator w V R)
variable {i h : ℕ} {U : Set Plane}
lemma add {x y : E → R} (hx : T.Good i x U) (hy : T.Good i y U) :
    T.Good i (x + y) U := by
  simpa only [zero_sub, sub_neg_eq_add] using T.sub hx (T.sub T.zero hy)
lemma sum {ι : Type} (s : Finset ι) (x : ι → E → R)
    (h : ∀ a ∈ s, T.Good i (x a) U) : T.Good i (∑ a ∈ s, x a) U :=
  Finset.sum_induction x (fun y => T.Good i y U) (fun _ _ => T.add) T.zero h
lemma split {ι : Type} [Fintype ι] {x : ι → E → R}
    (K : ι → Cell) (hc : ∀ a, V.center.HoldsOn (K a) (x a))
    (hik : i ≤ p.k)
    (hd : ∀ P ∈ w.band i h, ∀ a b, P ∈ thin p (K a) → P ∈ thin p (K b) → a = b)
    (a : ι)
    (hx : T.Good i (∑ b, x b) (w.band i h ∩ thin p (K a))) :
    T.Good i (x a) (w.band i h) := by
  classical
  suffices hh : T.Good i (x a) (w.band i h ∩ thin p (K a)) by
    simpa only [← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
      using T.union hh (T.wall (h := h) (hc a) hik)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at hx
  rw [← add_sub_cancel_right (x a) (∑ b ∈ Finset.univ.erase a, x b)]
  refine T.sub hx (T.sum _ _ fun b hb => ?_)
  exact T.subset (T.wall (h := h) (hc b) hik) fun P hP =>
    ⟨hP.1, fun hbad => (Finset.mem_erase.mp hb).1 (hd P hP.1 b a hbad hP.2)⟩
lemma perm {n : ℕ} {x : Sig n E R} {π : E → Equiv.Perm (Fin n)} {K : Cell}
    (hc : V.center.HoldsOn K π) (hw : Wide p K)
    (hi : 0 < i) (hik : i ≤ p.k)
    (hx : ∀ j, T.Good i (x j) (w.band i h)) :
    ∀ j, T.Good i (scramble π x j) (w.band i (h + 1)) := by
  intro j
  rw [scramble_apply_eq_sum]
  refine T.sum _ _ fun l _ => T.bit ?_ hw ?_ (hx l) hi hik
  · exact hc.map (fun π' => if l = π'.symm j then 1 else 0)
  · intro e
    simp only [permEntry]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
end Propagator
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
open OAI.NumberTheory.Transcendence.Tensor
variable {q : ℕ} {p : Params q} {E : Type} {V : View Plane E}
  {R : Type} [CommRing R] {w : Window p}
private lemma retained_step (W : Walls p)
    {i j l : p.Bin} {d h : ℕ}
    (hr : i.Retain j l (d + 1)) (hd : 0 < d) (hdk : d + 1 ≤ p.k)
    (X Y : Plane) (hp : X + Y ∈ w.band (d + 1) (h + 1) ∩ thin p (W.poly l))
    (hX : X ∈ thin p (W.poly i)) (hY : Y ∈ thin p (W.poly j)) :
    X ∈ w.band 1 h ∧ Y ∈ w.band d h := by
  obtain ⟨hpos, hs⟩ := hr.regW.sector
    ((W.wall l).sector (w.eta_le (Nat.succ_pos _) hp.1) hp.2)
  have hB : (X + Y) 0 ≤ p.B ^ 2 := by
    rw [sq]
    exact ((div_le_iff₀ (by positivity)).mp (w.div_le hp.1)).trans
      (mul_le_mul p.q_le ((Nat.cast_le.mpr hdk).trans p.k_le) (by positivity) p.B_pos.le)
  obtain ⟨hx, hy⟩ := hr.pin hd (W.wall i) (W.wall j) hX hY rfl hpos hB hs
  exact ⟨w.backstep hp.1 (by simpa using hx), w.backstep hp.1 hy⟩
namespace Propagator
variable (T : Propagator w V R) {n : ℕ} {s : Setup p V n R}
  {d h : ℕ}
private lemma gap {x u a : Sig n E R}
    (sp : Gap p V x u a) (hd : 0 < d) (hdk : d ≤ p.k) (r : Fin n)
    (hx : T.Good d (x r) (w.band d h)) :
    T.Good d (u r) (w.band d h) := by
  refine T.split (x := fun b => cond b (u r) (a r))
    (fun b => cond b p.Kup p.Kdown) ?_ hdk ?_ true ?_
  · rintro (_|_)
    · exact sp.held_down r
    · exact sp.held_up r
  · intro P hp
    have hne (hu : P ∈ thin p p.Kup) (hdn : P ∈ thin p p.Kdown) : False :=
      (p.gap_unique (w.eta_le hd hp)).elim (fun h => h.not_ge hu) (fun h => h.not_ge hdn)
    rintro (_|_) (_|_) hi hj
    exacts [rfl, (hne hj hi).elim, (hne hi hj).elim, rfl]
  · rw [Fintype.sum_bool]
    rw [← sp.add_eq] at hx
    exact T.subset hx Set.inter_subset_left
private lemma fan {z : p.Bin → Sig n E R} (W : Walls p)
    (held : ∀ i, Held V (p.Kcom ⊔ W.poly i) (z i))
    (hd : 0 < d) (hdk : d ≤ p.k) (i : p.Bin) (r : Fin n)
    (hx : T.Good d ((∑ j, z j) r) (w.band d h ∩ thin p (W.poly i))) :
    T.Good d (z i r) (w.band d h) := by
  rw [Finset.sum_apply] at hx
  exact T.split W.poly (fun j => (held j).mono le_sup_right r) hdk
    (fun _ hp i j => (W.wall i).unique (W.wall j) (w.eta_le hd hp)) i hx
theorem propagate {x : Sig n E R} (hx : Derived s d h x) (hdk : d ≤ p.k)
    (hY : ∀ r, T.Good 1 (s.Y r) (w.band 1 0)) :
    ∀ r, T.Good d (x r) (w.band d h) := by
  induction hx with
  | input => exact hY
  | mono _ le ih => exact fun r => T.subset (ih hdk r) (w.band_antitone le)
  | zero => exact fun _ => T.zero
  | sub _ _ ix iy => exact fun r => T.sub (ix hdk r) (iy hdk r)
  | perm dx hπ ih => exact T.perm hπ p.S_horizontal dx.pos hdk (ih hdk)
  | gap dx sp ih => exact fun r => T.gap sp dx.pos hdk r (ih hdk r)
  | fan dz held i ih =>
    intro r
    apply T.fan s.walls held dz.pos hdk
    exact T.subset (ih hdk r) Set.inter_subset_left
  | filtered _ dy hx hy sum held retain ix iy =>
    intro r
    apply T.fan s.walls held (Nat.succ_pos _) hdk
    rw [sum, Pi.mul_apply]
    exact T.mul (hx.mono le_sup_right r) (hy.mono le_sup_right r)
      (ix p.k_pos r) (iy (Nat.le_of_succ_le hdk) r) dy.pos hdk
      (retained_step s.walls retain dy.pos hdk)
end Propagator
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
open Set OAI.NumberTheory.Transcendence.Tensor
variable {U W : Set Plane} {f : Plane → ℝ} {P : Plane}
lemma indicator_union_le (P : Plane) :
    (U ∪ W).indicator f P ≤ max (U.indicator f P) (W.indicator f P) := by
  by_cases hp : P ∈ U ∪ W
  · rw [indicator_of_mem hp]
    rcases hp with hp | hp
    · rw [indicator_of_mem hp]
      exact le_max_left ..
    · rw [indicator_of_mem hp]
      exact le_max_right ..
  · rw [indicator_of_notMem hp,
      indicator_of_notMem (show P ∉ U from fun h => hp (.inl h))]
    exact le_max_left ..
variable {q : ℕ} {p : Params q}
lemma indicator_wall {K : Cell} (hf : ∀ P ∈ U, f P ≤ p.B ^ 4) (P : Plane) :
    (U ∩ (thin p K)ᶜ).indicator f P ≤ K.support P :=
  indicator_apply_le' (fun hp => (hf _ hp.1).trans (le_of_not_ge hp.2))
    (fun _ => K.support_nonneg_apply _)
lemma via_small (p : Params q) {x y : ℝ}
    (hf : P ∈ U → f P ≤ p.B ^ 4) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : P ∈ U → x ≤ p.B ^ 4 → y ≤ p.B ^ 4 → f P ≤ x + y) :
    U.indicator f P ≤ x + y := by
  refine indicator_apply_le' (fun hp => ?_) (fun _ => add_nonneg hx hy)
  rcases le_total (p.B ^ 4) x with h1 | h1
  · exact (hf hp).trans (h1.trans (le_add_of_nonneg_right hy))
  rcases le_total (p.B ^ 4) y with h2 | h2
  · exact (hf hp).trans (h2.trans (le_add_of_nonneg_left hx))
  exact h hp h1 h2
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.LowSpec ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open OAI.NumberTheory.Transcendence.Tensor Primes NumberField
public structure LowPropagation : Prop where
  tag {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
      {sa : ScaleParams} {s : Scale Q.q sa} {p : Params Q.q}
      {E : Type} {V : View Plane E} {n : ℕ}
      {setup : Setup p V n (𝓞 K × 𝓞 K)} {o} :
    Pulse setup o → p.k = s.m → (s.m : ℝ) ^ 100 ≤ p.B →
    ∀ {lows : Fin n → Low Q E},
      (∀ i, (lows i).x = full setup.Y i) →
      (∀ i, (lows i).v = 10 * p.k) →
      (∀ i (r : ℝ), r * p.k ∈ s.L.carrier → r ∈ (lows i).S.carrier) →
      ∀ {k : Type} [Field k] {A : SpectralAlgebra k s.m} (t : TagTest Q s A E), t.Good V lows →
        ∀ (γ : 𝓞 K) i (P : Momentum), P.s = 1 →
          A.Pass s.m (t.eval (fun e => γ * full o i e)) P
  peel {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {p : Params Q.q}
      {E : Type} {V : View Plane E} {n : ℕ}
      {setup : Setup p V n (𝓞 K × 𝓞 K)} {o} :
    Pulse setup o →
    ∀ {lows : Fin n → Low Q E},
      (∀ i, (lows i).v = 10 * p.k) →
      (∀ i, ∃ f : ZMod Q.q → 𝓞 K, ∀ e,
        f ((lows i).res e) = full setup.Y i e - Q.α * lead setup.Y i e) →
      ∀ {γ : 𝓞 K} {j}, γ * Q.α ^ p.k = Q.β j →
        ∀ N i, (V.withLows lows).Knows Q.q
          (fun e => Q.red N (γ * full o i e - Q.β j * lead o i e))
          (fun P => max (P 0) 0)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Potential ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
open OAI.NumberTheory.Transcendence.Tensor
variable {q : ℕ} (p : Params q)
public def depthWindow : Window p where
  left := 1 + p.eta / 4
  right := q - p.eta / 4
  left_bound := by
    have h1 : p.eta ≤ 1 := by
      rw [Params.eta]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [p.B_ge]))
    linarith [p.eta_pos]
  right_bound := sub_le_self _ (by have := p.eta_pos; positivity)
lemma depthWindow_trims {h : ℕ} (hh : h ≤ 4 * p.k) :
    Set.Icc (1 + p.eta / 2) (q - p.eta / 2) ⊆ (depthWindow p).trims h := by
  have hloss : h * (p.B ^ 8)⁻¹ ≤ p.eta / 4 := by
    rw [Params.eta]
    have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
    have hh' : (h : ℝ) ≤ 4 * p.k := by exact_mod_cast hh
    have h4h : 4 * (h : ℝ) ≤ p.B ^ 6 := calc
      4 * (h : ℝ) ≤ 16 * p.B := by linarith [p.k_le]
      _ ≤ p.B * p.B := mul_le_mul_of_nonneg_right (by linarith [p.B_ge]) p.B_pos.le
      _ = p.B ^ 2 := by ring
      _ ≤ p.B ^ 6 := pow_le_pow_right₀ hB1 (by decide)
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4),
      show (h : ℝ) * (p.B ^ 8)⁻¹ * 4 = 4 * h * (p.B ^ 6)⁻¹ * (p.B ^ 2)⁻¹ by
        rw [show (8 : ℕ) = 6 + 2 by rfl, pow_add, mul_inv]; ring]
    have h1 : 4 * (h : ℝ) * (p.B ^ 6)⁻¹ ≤ 1 := by
      rwa [mul_inv_le_iff₀ (pow_pos p.B_pos _), one_mul]
    simpa using mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (pow_nonneg p.B_pos.le 2))
  simp only [Window.trims, depthWindow]
  apply Set.Icc_subset_Icc <;> linarith
public def potential (i : ℕ) (P : Plane) : ℝ :=
  p.c * i * p.psi (P 0 / i)
lemma potential_le {i h : ℕ} (hi : i ≤ p.k)
    {P : Plane} (hP : P ∈ (depthWindow p).band i h) :
    potential p i P ≤ p.B ^ 4 := by
  have hc := p.c_pos
  calc
    _ ≤ p.c * i * q := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (p.psi_upper ?_).trans ((depthWindow p).div_le hP)
      apply le_trans _ ((depthWindow p).band_bounds hP).1
      exact p.eta_pos.le.trans (depthWindow p).left_bound
    _ ≤ _ := by
      have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
      have hc1 : p.c ≤ 1 := by
        rw [Params.c]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ hB1)
      have hiB : (i : ℝ) ≤ p.B := (by exact_mod_cast hi : (i : ℝ) ≤ p.k).trans p.k_le
      calc p.c * i * q ≤ 1 * p.B * p.B :=
          mul_le_mul (mul_le_mul hc1 hiB (by positivity) zero_le_one)
            p.q_le (by positivity) (by positivity)
        _ = p.B ^ 2 := by ring
        _ ≤ p.B ^ 4 := pow_le_pow_right₀ hB1 (by decide)
lemma potential_succ (X Y : Plane) {i : ℕ} (hi : 0 < i) :
    potential p (i + 1) (X + Y) ≤ potential p 1 X + potential p i Y := by
  have hi' : 0 < (i : ℝ) := by positivity
  have h := p.psi_convex.2 (Set.mem_univ (X 0)) (Set.mem_univ (Y 0 / i))
    (show 0 ≤ 1 / ((i : ℝ) + 1) by positivity)
    (show 0 ≤ i / ((i : ℝ) + 1) by positivity) (by field_simp; ring)
  simp only [smul_eq_mul] at h
  rw [show 1 / (i + 1) * X 0 + i / (i + 1) * (Y 0 / i) = (X 0 + Y 0) / (i + 1) by
    field_simp] at h
  simp only [potential, Nat.cast_add, Nat.cast_one, mul_one, div_one]
  refine (mul_le_mul_of_nonneg_left h
    (show 0 ≤ p.c * (i + 1) from mul_nonneg p.c_pos.le (by positivity))).trans ?_
  exact le_of_eq (by field_simp)
lemma lipschitz_shift {g : ℝ → ℝ} (hg : ∀ t u, g t - g u ≤ p.B ^ 4 * |t - u|)
    {K : Cell} (hw : Wide p K) (X Y : Plane) {d : ℝ} (hd : 0 < d) :
    p.c * d * g ((X + Y) 0 / d) ≤ K.support X + p.c * d * g (Y 0 / d) := by
  rw [← sub_le_iff_le_add, ← mul_sub]
  refine (mul_le_mul_of_nonneg_left (hg _ _) (mul_nonneg p.c_pos.le hd.le)).trans ?_
  rw [← sub_div, show (X + Y) 0 - Y 0 = X 0 from add_sub_cancel_right _ _,
    abs_div, abs_of_pos hd]
  calc
    _ = p.c * p.B ^ 4 * |X 0| := by field_simp
    _ ≤ _ := by
      have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
      have hc1 : p.c ≤ 1 := by
        rw [Params.c]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ hB1)
      have hpc : p.c * p.B ^ 4 ≤ p.B ^ 6000 := calc
        p.c * p.B ^ 4 ≤ 1 * p.B ^ 4 := mul_le_mul_of_nonneg_right hc1 (pow_nonneg p.B_pos.le _)
        _ = p.B ^ 4 := one_mul _
        _ ≤ p.B ^ 6000 := pow_le_pow_right₀ hB1 (by decide)
      exact (mul_le_mul_of_nonneg_right hpc (abs_nonneg _)).trans (hw X)
lemma potential_shift {K : Cell} (hw : Wide p K) (X Y : Plane) {i : ℕ} (hi : 0 < i) :
    potential p i (X + Y) ≤ K.support X + potential p i Y := by
  refine lipschitz_shift p ?_ hw X Y (by positivity)
  intro t u
  have h := p.psi_lipschitz.dist_le_mul t u
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one] at h
  exact ((le_abs_self _).trans h).trans
    (mul_le_mul_of_nonneg_right (one_le_pow₀ (by linarith [p.B_ge])) (abs_nonneg _))
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.SeedDepth ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
variable {q : ℕ}
public def Probes.Depth.Supports {E : Type} (d : Probes.Depth q E) (V : View Plane E) : Prop :=
  ∀ {K : Cell} {x}, V.center.HoldsOn K x → d.Has (d.ι x) K.support
namespace Resonance.Params
variable (p : Params q)
public def seedBase (P : Plane) : ℝ :=
  if 1 + p.eta / 4 ≤ P 0 ∧ P 0 ≤ q - p.eta / 4 then p.c * p.psi (P 0)
  else 0
public def seedDep (i : ℕ) (P : Plane) : ℝ :=
  if 1 + p.eta / 2 ≤ P 0 / i ∧ P 0 / i ≤ q - p.eta / 2 then p.c * i * p.psi (P 0 / i)
  else 0
end Resonance.Params
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.ProbeSpec ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open OAI.NumberTheory.Transcendence.Tensor Probes
public def Setup.Seeded {q : ℕ} {p : Params q} {E : Type} {V : View Plane E} {n : ℕ}
    (s : Setup p V n (ZMod q)) (d : Depth q E) : Prop :=
  ∀ {i h x}, Derived s i h x → i ≤ p.k → h ≤ 4 * p.k →
    ∀ j, d.Has (d.ι (x j)) (p.seedDep i)
public structure ProbePropagation : Prop where
  base {q : ℕ} [Fact q.Prime] {p : Params q} {E : Type} {V : View Plane E} {n : ℕ}
      (s : Setup p V n (ZMod q)) {d : Depth q E} :
    d.Supports V → ∀ {X : ℝ → ℝ}, (∀ t u, X t - X u ≤ p.B ^ 4 * |t - u|) →
    (∀ j, d.Has (d.ι (s.Y j)) (fun P => p.c * X (P 0))) →
    ∀ j, d.Has (d.ι (s.b j)) (fun P => p.c * p.k * X (P 0 / p.k))
  seed {q : ℕ} {p : Params q} {E : Type} {V : View Plane E} {n : ℕ}
      (s : Setup p V n (ZMod q)) {d : Depth q E} :
    d.Supports V → (∀ j, d.Has (d.ι (s.Y j)) p.seedBase) → s.Seeded d
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Probe ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open OAI.NumberTheory.Transcendence.Tensor Probes Set Propagate
variable {q : ℕ} (p : Params q) {E : Type} {V : View Plane E} {d : Depth q E}
private def probing (hs : d.Supports V) : Propagator (depthWindow p) V (ZMod q) where
  Good i x U := d.Has (d.ι x) (U.indicator (potential p i))
  subset hx hsub := by
    refine hx.nonneg.mono fun P => indicator_apply_le' (fun hp => ?_)
      (fun _ => le_max_right ..)
    rw [indicator_of_mem (hsub hp)]
    exact le_max_left ..
  union hx hy := (hx.sup hy).mono indicator_union_le
  zero := by rw [map_zero]; exact d.zero _
  sub hx hy := by rw [map_sub]; exact hx.sub_same hy
  wall hx hi := (hs hx).mono (indicator_wall (fun _ => potential_le p hi))
  mul {A B _ _ _ _ _} ha hb hx hy hi hik hgeom := by
    rw [map_mul]
    refine (hx.sup (hs ha)).mul (hy.sup (hs hb)) fun X Y => ?_
    refine via_small p (fun hp => potential_le p hik hp.1)
      (le_max_of_le_right (A.support_nonneg X))
      (le_max_of_le_right (B.support_nonneg Y)) ?_
    intro hp hX hY
    obtain ⟨hXb, hYb⟩ := hgeom X Y hp (max_le_iff.mp hX).2 (max_le_iff.mp hY).2
    rw [indicator_of_mem hXb, indicator_of_mem hYb]
    exact (potential_succ p X Y hi).trans (add_le_add (le_max_left ..) (le_max_left ..))
  bit {K _ _ _ _} hz hw _ hx hi hik := by
    rw [map_mul]
    refine (hs hz).mul hx.nonneg fun X Y => ?_
    refine via_small p (potential_le p hik) (K.support_nonneg X) (le_max_right ..) ?_
    intro hp hX _
    rw [indicator_of_mem (hw.step hi hp hX)]
    exact (potential_shift p hw X Y hi).trans (add_le_add le_rfl (le_max_left ..))
private theorem seedBase_eq :
    p.seedBase = ((depthWindow p).band 1 0).indicator (potential p 1) := by
  funext P
  simp [Params.seedBase, indicator, Window.band, potential, depthWindow]
theorem probePropagation : ProbePropagation where
  seed {q p E V n} s {d} hs hY := by
    rw [seedBase_eq] at hY
    intro i h x dx hi hh j
    have hx := (probing p hs).propagate dx hi hY j
    change d.Has _ _ at hx
    refine hx.nonneg.mono fun P => ?_
    unfold Params.seedDep
    split
    · rename_i hgood
      have hb : P ∈ (depthWindow p).band i h := depthWindow_trims p hh hgood
      rw [indicator_of_mem hb]
      exact le_max_left ..
    · exact le_max_right ..
  base {q _ p E V n} s {d} hs X hX hY j := by
    have hb : d.Has (d.ι (s.b j)) (fun P => p.c * X (P 0)) := by
      rw [Setup.b, scramble_apply_eq_sum, map_sum]
      refine Depth.sum fun l _ => ?_
      have hp : V.center.HoldsOn p.S (permEntry (ZMod q) s.ctrl j l) :=
        s.hctrl.map (fun π => if l = π.symm j then 1 else 0)
      rw [map_mul]
      refine (hs hp).mul (hY l) fun U W => ?_
      simpa only [mul_one, div_one] using lipschitz_shift p hX p.S_horizontal U W zero_lt_one
    obtain ⟨a, hk⟩ := p.k_pow
    have hpow : (s.b j) ^ (q ^ a) = s.b j := by
      funext e
      exact ZMod.pow_card_pow _
    have hb' := hb.pow a
    rw [← map_pow, hpow] at hb'
    refine hb'.mono fun P => ?_
    rw [hk, Nat.cast_pow]
    change _ ≤ _ * (_ * X (((q : ℝ) ^ a)⁻¹ * P 0))
    rw [div_eq_inv_mul]
    exact le_of_eq (by ring)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Supports ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
variable {q : ℕ} {E : Type} {V : View Plane E}
theorem Tariff.supports (D : Tariff q V) (X : Batch q E) :
    (D.depth X).Supports V := by
  intro K x hx
  refine Depth.cover_finset (s := K.vertices) (g := fun a P ↦ ⟪a, P⟫)
    (fun _ ha ↦ D.holds X (hx _ (K.vertices_subset ha))) ?_
  intro P _
  rw [K.support_eq]
  obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup' K.vertices_nonempty (fun z ↦ ⟪z, P⟫)
  exact ⟨a, ha, he.le⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant.Spec ===
section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
public def Setup.MirrorBudget {q n : ℕ} [Fact q.Prime] {p : Params q} {E : Type} [Finite E]
    {V : View Plane E} (s : Setup p V n (ZMod q)) (J : ColdPrice (ZMod q)) : Prop :=
  n * (Real.log q * coneIntegral - (p.B ^ 110)⁻¹) ≤
    J.center (V ⊔ View.copy !₂[-1, 1] (Function.swap s.b)) - J.center V
public def PulseSaturation : Prop :=
  ∀ {q : ℕ} [Fact q.Prime] {p : Params q}, 1000 * (q : ℝ) ^ 2 ≤ p.B →
  ∀ {τ : ℝ}, p.B⁻¹ ≤ τ → τ ≤ 1 →
  ∀ {n : ℕ} {E : Type} [Finite E] [Nonempty E] {V : View Plane E}
    {s : Setup p V n (ZMod q)} {o}, Pulse s o →
  ∀ {J}, s.MirrorBudget J →
  ∀ {F : Profile}, ApertureProfile F →
    n * (τ * apertureMass * Real.log q - p.B⁻¹) ≤
      J.readCost V (Function.swap o) (F.scale τ)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Bank ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open NumberField OAI.NumberTheory.Transcendence.Tensor
public structure SeedBank (K : Type) [Field K] [NumberField K] (n : ℕ) (E : Type) where
  M : ℝ
  X : Type
  W : Type
  [fintypeX : Fintype X]
  [fintypeW : Fintype W]
  key : W → X
  Ix : X → ClockSector
  Iy : W → ClockSector
  Iw : W → ClockSector
  Ux : X → Cell
  Uy : W → Cell
  x : X → Sig n E (𝓞 K)
  y : W → Sig n E (𝓞 K)
  w : W → Sig n E (𝓞 K)
  perm : W → E → Equiv.Perm (Fin n)
namespace SeedBank
public noncomputable instance _inst_sb_fX {K : Type} [Field K] [NumberField K] {n : ℕ} {E : Type} (s : SeedBank K n E) : Fintype s.X := s.fintypeX
public noncomputable instance _inst_sb_fW {K : Type} [Field K] [NumberField K] {n : ℕ} {E : Type} (s : SeedBank K n E) : Fintype s.W := s.fintypeW
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {E : Type} (S : SeedBank K n E)
public structure ValidAt (q m C : ℕ) (Z : ℝ) (V : View Plane E) (o : Sig n E (𝓞 K)) :
    Prop where
  M_lower : 1000 * (q : ℝ) ≤ S.M
  M_upper : S.M ≤ (m : ℝ) ^ C
  card_X : Fintype.card S.X ≤ m ^ C
  card_W : Fintype.card S.W ≤ m ^ C
  sectors (i : S.W) : ClockTriple q S.M (S.Ix (S.key i)) (S.Iy i) (S.Iw i)
  ix_bound (i : S.X) : (S.Ix i).MBound S.M
  overlap (P : Plane) : Nat.card {i : S.X // (S.Ix i).interior P} ≤ 2
  width_x (i : S.X) (j : Fin n) (e : E) : WidthLE (S.x i j e) (Real.log m ^ C)
  width_y (i : S.W) (j : Fin n) (e : E) : WidthLE (S.y i j e) (Real.log m ^ C)
  holds_x (i : S.X) (j : Fin n) : V.center.HoldsOn (S.Ux i) (S.x i j)
  holds_y (i : S.W) (j : Fin n) : V.center.HoldsOn (S.Uy i) (S.y i j)
  x_wall (i : S.X) (P : Plane) :
    ¬ (S.Ix i).interior P → Z * ‖P‖ ≤ (S.Ux i).support P
  y_wall (i : S.W) (P : Plane) :
    ¬ (S.Iy i).interior P → S.M ^ 10 * ‖P‖ ≤ (S.Uy i).support P
  perm_pos (i : S.W) : V.center.Holds ((1000 : ℝ) • axis) (S.perm i)
  perm_neg (i : S.W) : V.center.Holds ((-1000 : ℝ) • axis) (S.perm i)
  eq : o = ∑ i, scramble (S.perm i) (S.w i)
  agree {k : Type} [Field k] {A : SpectralAlgebra k m} (t : CoreTest K A E) (ht : t.Available V)
      (i : S.W) (j : Fin n) (P : Momentum) (hp : (S.Iw i).Endpoint P) :
    A.Pass m (t.eval (S.w i j - S.x (S.key i) j * S.y i j)) P
  localize {k : Type} [Field k] {A : SpectralAlgebra k m} (t : CoreTest K A E) (ht : t.Available V)
      (i : S.W) (j : Fin n) (P : Momentum) (hh : P.ClockHoriz)
      (hp : ¬ (S.Iw i).Endpoint P) :
    A.Pass m (t.eval (S.w i j)) P
public abbrev rawZ (_m : ℕ) (M : ℝ) := M ^ 10
public abbrev splitZ (m : ℕ) (M : ℝ) := ((m : ℝ) * M) ^ 60
public abbrev Raw (q m C : ℕ) :=
  S.ValidAt q m C (rawZ m S.M)
public abbrev Valid (q m C : ℕ) :=
  S.ValidAt q m C (splitZ m S.M)
public def pull {E' : Type} (f : E' → E) : SeedBank K n E' :=
  { S with
    x i j := S.x i j ∘ f
    y i j := S.y i j ∘ f
    w i j := S.w i j ∘ f
    perm i := S.perm i ∘ f }
end SeedBank
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Packet ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
open Birth Resonance Primes NumberField OAI.NumberTheory.Transcendence.Tensor
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
public structure Correct (Q : DigitPrime K) {s : Scale Q.q sa} (d : Digit s) (B : ℕ)
    {E : Type} (V : View Plane E) {ι : Type} [Finite ι]
    (lows : ι → Low Q E) (w z : E → 𝓞 K) : Prop where
  width (e : E) : WidthLE (z e) (d.j * Q.c - B)
  peel : (V.withLows lows).Knows Q.q (Q.red s.N ∘ z) (fun P => max (P 0) 0)
  tag {k : Type} [Field k] {A : SpectralAlgebra k s.m}
      (t : TagTest Q s A E) (good : t.Good V lows)
      (P : Momentum) (h : P.ClockHoriz) :
    A.Pass s.m (t.eval (Q.β d.j • w - z)) P
public structure Batch (Q : DigitPrime K) (s : Scale Q.q sa) (C n : ℕ) where
  sz : Size Q s C
  base : State
  bank : SeedBank K n base.E
  o : Sig n base.E (𝓞 K)
  valid : bank.Valid Q.q s.m C base.view o
  bits : Bits Q (sz.params valid.M_lower valid.M_upper) C s.b base.view n bank.x bank.Ux
lemma coord_axis (P : Momentum) : P.coord axis = P.s := by
  rw [Momentum.s, show axis = EuclideanSpace.single 0 1 by ext i; fin_cases i <;> simp]
variable {Q : DigitPrime K} {s : Scale Q.q sa} {C n : ℕ}
private lemma beta_tag_ne {k E : Type} [Field k] {A : SpectralAlgebra k s.m} (t : TagTest Q s A E)
    (r : ℕ) : t.red (Q.β r) ≠ 0 := by
  apply ne_zero_of_dvd_ne_zero (pow_ne_zero r t.q_ne)
  rw [← Nat.cast_pow, ← map_natCast t.red]
  exact map_dvd _ (Q.red_eq_zero.mp (by rw [map_natCast, ZMod.natCast_self]))
namespace Batch
variable (b : Batch Q s C n)
public abbrev p : Params := b.sz.params b.valid.M_lower b.valid.M_upper
public abbrev start : State where
  E := b.base.E × b.bits.Fresh
  view := b.base.view.prod b.bits.fresh
public abbrev η : ℝ := b.p.r * Q.c
public def job (a : b.bank.W) (j : Fin n) (k : b.bits.Bit) :
    Job b.p (Q.β b.p.r) b.start.E where
  Ix := b.bank.Ix (b.bank.key a)
  Iy := b.bank.Iy a
  Iw := b.bank.Iw a
  triple := b.valid.sectors a
  Ux := b.bank.Ux (b.bank.key a)
  Uy := b.bank.Uy a
  wx := b.valid.x_wall _
  wy := b.valid.y_wall _
  y := b.bank.y a j ∘ Prod.fst
  bit := b.bits.bit (b.bank.key a) j k
  pad := b.bits.pad (b.bank.key a) j k
  bit_idem e := by
    rcases b.bits.bit_idem (b.bank.key a) j k e with h | h <;> simp [h]
section
variable (a : b.bank.W) (j : Fin n) (k : b.bits.Bit)
private lemma job_low (i : Fin b.p.B) :
    (b.job a j k).low i = (b.bits.low (b.bank.key a, j, k, i)).x :=
  funext fun _ => (b.bits.low_x ..).symm
lemma held : (b.job a j k).Held b.start.view := by
  refine ⟨(b.valid.holds_y a j).pull_center (f := Prod.fst) (fun _ _ _ h => h.1.1), ?_⟩
  have hb := b.bits.bit_held (b.bank.key a) j k
  have hp := b.bits.pad_held (b.bank.key a) j k
  intro l
  cases l with
  | bit => exact hb
  | pad i => exact hp i
  | low i => exact hb.map₂ (hp i) (fun x y => _ * x + y)
lemma small : (b.job a j k).Small b.η := by
  have le : (b.p.B : ℝ) ^ 2 ≤ (b.p.B : ℝ) ^ 3 := by
    apply pow_le_pow_right₀ _ (by decide)
    exact_mod_cast (le_trans (by decide) b.p.q_lower).trans b.p.B_lower
  refine ⟨fun e => (b.valid.width_y a j _).mono b.sz.width_le, fun l e => ?_⟩
  cases l with
  | bit =>
    simp only [Job.letter, Letter.cost, Nat.cast_zero, zero_mul, add_zero]
    change WidthLE (b.bits.bit (b.bank.key a) j k e) _
    rcases b.bits.bit_idem (b.bank.key a) j k e with h | h <;> rw [h]
    · exact .zero
    · exact WidthLE.one.mono (by positivity)
  | pad i =>
    simp only [Job.letter, Letter.cost, Nat.cast_zero, zero_mul, add_zero]
    exact (b.bits.pad_width (b.bank.key a) j k i e).mono le
  | low i =>
    simp only [Job.letter, Letter.cost, Nat.cast_one, one_mul]
    rw [job_low]
    exact (b.bits.low_width _ _).mono (add_le_add le le_rfl)
end
variable {T : State}
public abbrev lows (f : Hom b.start T) (k : Bits.Idx b.bank.X n b.bits.Bit b.p) : Low Q T.E :=
  (b.bits.low k).comap f
public def back (f : Hom b.start T) : T.E → b.base.E :=
  Prod.fst ∘ f
lemma base_le (f : Hom b.start T) : b.base.view.comap (b.back f) ≤ T.center :=
  fun _ _ _ h => (f.map h).1.1
private lemma chunk (a : b.bank.W) (j : Fin n) (k : b.bits.Bit)
    (f : Hom b.start T)
    {k' : Type} [Field k'] {A : SpectralAlgebra k' s.m}
    (t : TagTest Q s A T.E) (ht : t.Good T.view (b.lows f)) :
    ∃ i : Fin b.p.B, ∀ P : Momentum,
      ↑(b.p.a / 4 : ℝ) ≤ P.s → P.s ≤ ↑(4 * b.p.b : ℝ) →
      A.Pass 1 (t.eval (((b.job a j k).comap f).low i)) P := by
  have hl := s.regL.subset (s.regL.core_subset t.mem)
  obtain ⟨i, hi⟩ := b.bits.cover t.l hl.1 hl.2
  refine ⟨i, fun P h₁ h₂ => ?_⟩
  have eq : (P.s.toReal : EReal) = P.s := EReal.coe_toReal
    (ne_top_of_le_ne_top (EReal.coe_ne_top _) h₂)
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h₁)
  have h₄ : 4 * b.p.b ≤ 8 * b.p.b :=
    mul_le_mul_of_nonneg_right (by norm_num) (by unfold Params.b; positivity)
  rw [← eq, EReal.coe_le_coe_iff] at h₁ h₂
  obtain ⟨mem, gap⟩ := hi _ h₁ (h₂.trans h₄)
  change A.Pass 1 (t.eval ((b.job a j k).low i ∘ f)) P
  rw [job_low]
  apply ht.low (b.bank.key a, j, k, i) eq.symm (interior_subset (mem _ _ _))
  rw [Low.dest, lows, Low.v_comap, b.bits.low_v,
    Momentum.coord_smul, coord_axis, ← eq, ← EReal.coe_mul, EReal.coe_lt_coe_iff]
  exact lt_trans (by norm_num) gap
private lemma pads (a : b.bank.W) (j : Fin n) (k : b.bits.Bit)
    (f : Hom b.start T) (i : Fin b.p.B) :
    (T.view.withLows (b.lows f)).center.Holds
      !₂[b.p.V, 0] (((b.job a j k).comap f).pad i) := by
  have at_pad := b.bits.pad_at (b.bank.key a) j k i
  rw [← b.bits.withLows_eq] at at_pad
  rw [show !₂[b.p.V, 0] = b.p.V • axis by ext i; fin_cases i <;> simp]
  exact at_pad.holds.pull (f := f) (by
    simp only [View.center_withLows, View.comap_withLows]
    exact View.withLows_mono _ f.map)
public abbrev u (d : Digit s) : 𝓞 K := Q.quotPow d.j b.p.r b.p.d
public def combine (d : Digit s) (r : b.bits.Bit → 𝓞 K) : 𝓞 K :=
  b.u d * ∑ k, b.bits.c k * r k
private lemma endpoint_identity
    (d : Digit s) (hd : ¬ d.low) (a : b.bank.W) (j : Fin n)
    (f : Hom b.start T) (r : T.E → b.bits.Bit → 𝓞 K) :
    Q.β d.j • (b.bank.w a j ∘ b.back f) - (b.combine d ∘ r) =
      Q.β d.j •
        ((b.bank.w a j - b.bank.x (b.bank.key a) j * b.bank.y a j) ∘ b.back f) +
      b.u d • ∑ k, b.bits.c k •
        (fun e => Q.β b.p.r ^ b.p.d *
          ((b.job a j k).bit (f e) * b.bank.y a j (b.back f e)) - r e k) := by
  have hu : b.u d * Q.β b.p.r ^ b.p.d = Q.β d.j :=
    Q.quotPow_mul (b.sz.depth_le _ _ d hd)
  funext e
  have rep : (∑ k, b.bits.c k * (b.job a j k).bit (f e)) =
      b.bank.x (b.bank.key a) j (b.back f e) :=
    b.bits.rep _ _ _
  simp only [combine, Pi.sub_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
    Pi.add_apply, Pi.mul_apply, Finset.sum_apply]
  have rearr (c g x y z : 𝓞 K) : c * (g * (x * y) - z) = g * ((c * x) * y) - c * z := by
    ring
  simp_rw [rearr]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, rep, ← hu]
  ring
lemma correct
    (d : Digit s) (hd : ¬ d.low) (a : b.bank.W) (j : Fin n)
    (f : Hom b.start T) (r : T.E → b.bits.Bit → 𝓞 K)
    (hr : ∀ k, ((b.job a j k).comap f).Success T.view b.η (fun e => r e k)) :
    Correct Q d b.sz.B T.view (b.lows f) (b.bank.w a j ∘ b.back f) (b.combine d ∘ r) where
  width e := by
    refine WidthLE.mono ?_ (b.sz.width_packet b.valid.M_lower b.valid.M_upper d.j)
    refine (Q.width_quotPow _ _ _).mul (WidthLE.sum_of_card ?_ ?_)
    · exact fun k _ => (b.bits.c_width k).mul ((hr k).width e)
    · rw [Finset.card_univ]
      refine le_trans ?_ b.sz.bits_le_exp
      exact_mod_cast b.bits.card_le
  peel := by
    have each (k : b.bits.Bit) :
        (T.view.withLows (b.lows f)).Knows Q.q (fun e => Q.red s.N (r e k))
          (fun P => max (P 0) 0) := by
      let : Fact (Nat.Prime b.p.q) := ⟨Q.prime_q⟩
      exact (hr k).peel s.N (Q.red s.N) _
        (View.center_mono (View.le_withLows ..)) (b.pads a j k f)
    have := View.Knows.sum_apply (s := Finset.univ) (fun k _ =>
      (each k).const_mul (Q.red s.N (b.bits.c k)))
    exact (this.const_mul (Q.red s.N (b.u d))).congr fun e => by simp [combine]
  tag {k'} _ {A} t ht P h := by
    have avail := ht.available.project (b.base_le f)
    choose i hi using (fun k => b.chunk a j k f t ht)
    have jobPass := fun k => (hr k).tag k' A t.toCoreTest ht.available
      (beta_tag_ne t _) (i k) (hi k)
    by_cases hp : (b.bank.Iw a).Endpoint P
    ·
      rw [b.endpoint_identity d hd]
      simp only [map_add, CoreTest.eval_smul, map_sum]
      exact ((b.valid.agree _ avail a j P hp).smul _).add
        ((A.pass_sum fun k _ => ((jobPass k).1 P hp).smul _).smul _)
    ·
      rw [show b.combine d ∘ r = b.u d • ∑ k, b.bits.c k • (fun e => r e k)
          from funext fun e => by simp [combine]]
      simp only [map_sub, CoreTest.eval_smul, map_sum]
      exact ((b.valid.localize _ avail a j P h hp).smul _).sub
        ((A.pass_sum fun k _ => ((jobPass k).2 P h hp).smul _).smul _)
end Batch
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Merge ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
open Resonance Primes NumberField OAI.NumberTheory.Transcendence.Tensor
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {E : Type} {V : View Plane E}
section
variable {π : E → Equiv.Perm (Fin n)}
private lemma trichotomy_aux {X Y Z : Momentum} (h : X.SumsTo Y Z) :
    (↑(1 : ℝ) ≤ X.coord ((1000 : ℝ) • axis) ∨ ↑(1 : ℝ) ≤ X.coord ((-1000 : ℝ) • axis)) ∨ Y.ClockHoriz ∨
      (Z.s ≤ ↑(0.99 : ℝ) ∨ ↑(1.01 : ℝ) ≤ Z.s) := by
  unfold Momentum.ClockHoriz
  refine h.induction (p := fun X Y Z =>
    (↑(1 : ℝ) ≤ X.coord ((1000 : ℝ) • axis) ∨ ↑(1 : ℝ) ≤ X.coord ((-1000 : ℝ) • axis)) ∨
    (↑(0.9 : ℝ) ≤ Y.s ∧ Y.s ≤ ↑(1.1 : ℝ)) ∨
    (Z.s ≤ ↑(0.99 : ℝ) ∨ ↑(1.01 : ℝ) ≤ Z.s)) ?_ ?_
  · simp only [Set.ofPred_or, Set.ofPred_and]
    have hc1 : Continuous fun v : Momentum × Momentum × Momentum => v.1.coord ((1000 : ℝ) • axis) :=
      (Momentum.continuous_coord _).comp continuous_fst
    have hc2 : Continuous fun v : Momentum × Momentum × Momentum => v.1.coord ((-1000 : ℝ) • axis) :=
      (Momentum.continuous_coord _).comp continuous_fst
    have hys : Continuous fun v : Momentum × Momentum × Momentum => v.2.1.s :=
      Momentum.continuous_s.comp (continuous_fst.comp continuous_snd)
    have hzs : Continuous fun v : Momentum × Momentum × Momentum => v.2.2.s :=
      Momentum.continuous_s.comp (continuous_snd.comp continuous_snd)
    exact ((isClosed_le continuous_const hc1).union (isClosed_le continuous_const hc2)).union
      (((isClosed_le continuous_const hys).inter (isClosed_le hys continuous_const)).union
        ((isClosed_le hzs continuous_const).union (isClosed_le continuous_const hzs)))
  · intro x y
    rw [Momentum.of_s, Momentum.of_s]
    simp only [Momentum.of_coord, real_inner_smul_left, axis_inner,
      PiLp.add_apply, EReal.coe_le_coe_iff]
    refine or_iff_not_imp_left.mpr fun hX => or_iff_not_imp_right.mpr fun hZ => ?_
    push Not at hX hZ
    constructor <;> linarith
private lemma pass_scramble {m : ℕ} {k : Type} [Field k] {A : SpectralAlgebra k m}
    {t : CoreTest K A E} (ht : t.Available V)
    (hpos : V.center.Holds ((1000 : ℝ) • axis) π) (hneg : V.center.Holds ((-1000 : ℝ) • axis) π)
    (x : Sig n E (𝓞 K))
    (hx : ∀ j (P : Momentum), P.ClockHoriz → A.Pass m (t.eval (x j)) P)
    (i : Fin n) {Z : Momentum} (hz : Z.s = 1) :
    A.Pass m (t.eval (scramble π x i)) Z := by
  rw [scramble_apply_eq_sum, map_sum]
  refine A.pass_sum fun j _ => ?_
  rw [map_mul]
  intro hfail
  obtain ⟨X, hX, Y, hY, h, _⟩ := A.spec_mul hfail
  have not_high (u : Plane) (hπ : V.center.Holds u π) (hu : ↑(1 : ℝ) ≤ X.coord u) :
      False :=
    have he : V.center.Holds u (permEntry (𝓞 K) π i j) :=
      hπ.map (fun σ => if j = σ.symm i then 1 else 0)
    ht.pass he (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by norm_num)) hu) hX
  rcases trichotomy_aux h with (high | high) | hY' | bad
  · exact not_high _ hpos high
  · exact not_high _ hneg high
  · exact hx _ _ hY' hY
  · rw [hz, ← EReal.coe_one] at bad
    simp only [EReal.coe_le_coe_iff] at bad
    norm_num at bad
private lemma knows_scramble {q : ℕ} {R : Type} [CommRing R] [Finite R]
    (hpos : V.center.Holds ((1000 : ℝ) • axis) π) {x : Sig n E R}
    (hx : ∀ j, V.Knows q (x j) (fun P => max (P 0) 0)) (i : Fin n) :
    V.Knows q (scramble π x i) (fun P => max (P 0) 0) := by
  rw [scramble_apply_eq_sum]
  refine View.Knows.sum (fun j _ => ?_)
  have he : V.center.Holds ((1000 : ℝ) • axis) (permEntry R π i j) :=
    hpos.map (fun σ => if j = σ.symm i then 1 else 0)
  refine (View.Knows.of_holds_single he).mul (hx j) ?_
  intro P Q
  rw [real_inner_smul_left, axis_inner, PiLp.add_apply]
  grind
end
variable {sa : ScaleParams} {Q : DigitPrime K} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
  {s : Scale Q.q sa} {C : ℕ} {F : Profile}
theorem merge [Finite E] {ι : Type} [Fintype ι] {lows : ι → Low Q E}
    {o : Sig n E (𝓞 K)}
    (sz : Size Q s C)
    (d : Digit s) (hd : ¬ d.low)
    (hF : ApertureProfile F)
    (height : ∀ i e, WidthLE (o i e) ((Real.log d.R) ^ C))
    (bank : SeedBank K n E)
    (valid : bank.Valid Q.q s.m C V o)
    (corr : bank.W → Sig n E (𝓞 K))
    (hc : ∀ a j, Correct Q d sz.B V lows (bank.w a j) (corr a j))
    (low : LowOK V n lows ((s.m : ℝ) * (s.b : ℝ) ^ 10) ((s.m : ℝ) ^ (D C)))
    (birth : H.center V + charge lows ≤
      J.center (V.withLows lows) + n * ((D C : ℝ) / d.R))
    (sat : Saturation Q J (D C) d F (V.withLows lows) o) :
    ∃ z, FullDigit Q H J (D C) d F V lows o z := by
  let total (i : Fin n) := ∑ a, scramble (bank.perm a) (corr a) i
  let z (i : Fin n) := Q.β d.j • o i - total i
  refine ⟨z, low, ?_, ?_, birth, ?_, sat⟩
  · intro i e
    rw [if_neg hd, one_mul]
    have wt : WidthLE (total i e) (d.j * Q.c) := by
      rw [← sub_add_cancel (d.j * Q.c) (sz.B : ℝ)]
      simp only [total, Finset.sum_apply]
      refine WidthLE.sum_of_card (fun a _ => (hc a _).width _) ?_
      rw [Finset.card_univ]
      refine le_trans ?_ sz.poly_le
      exact_mod_cast valid.card_W
    refine (((Q.width_β d.j).mul (height i e)).sub wt).mono ?_
    have nonneg := pow_nonneg (zero_le_one.trans d.one_le_log_R) C
    rw [max_eq_left (by linarith only [nonneg, Q.C_pos])]
    linarith only [sz.margin d]
  · intro k _ A t ht i P _ hs
    have hz : z i = ∑ a, scramble (bank.perm a) (Q.β d.j • bank.w a - corr a) i := by
      dsimp only [z, total]
      rw [valid.eq, Finset.sum_apply, Finset.smul_sum, ← Finset.sum_sub_distrib]
      rfl
    rw [hz, map_sum]
    exact A.pass_sum fun a _ =>
      pass_scramble ht.available (valid.perm_pos a) (valid.perm_neg a) _
        (fun j => (hc a j).tag t ht) i (by rw [Momentum.of_s, hs, EReal.coe_one])
  · intro i
    have perm (a : bank.W) :
        (V.withLows lows).Knows Q.q (Q.red s.N ∘ scramble (bank.perm a) (corr a) i)
          (fun P => max (P 0) 0) :=
      knows_scramble
        ((valid.perm_pos a).mono (View.center_mono (V.le_withLows lows)))
        (fun j => (hc a j).peel) i
    have known := View.Knows.sum (s := Finset.univ) (fun a _ => perm a)
    refine (known.neg.weaken hF.le).congr fun e => ?_
    simp only [z, total, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_sub_cancel_left,
      Pi.neg_apply, Finset.sum_apply, Function.comp_apply, map_neg, map_sum]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Basic ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank
open NumberField OAI.NumberTheory.Transcendence.Tensor
variable {K : Type} [Field K] [NumberField K] {q m n C : ℕ} {Z : ℝ}
variable {E : Type} {V : View Plane E} {o : Sig n E (𝓞 K)} {S : SeedBank K n E}
theorem ValidAt.mono (h : S.ValidAt q m C Z V o) {C' : ℕ}
    (hm : 1 ≤ m) (hl : 1 ≤ Real.log m) (hc : C ≤ C') :
    S.ValidAt q m C' Z V o :=
  { h with
    M_upper := h.M_upper.trans (pow_le_pow_right₀ (by exact_mod_cast hm) hc)
    card_X := h.card_X.trans (pow_le_pow_right₀ hm hc)
    card_W := h.card_W.trans (pow_le_pow_right₀ hm hc)
    width_x i j e := (h.width_x i j e).mono (pow_le_pow_right₀ hl hc)
    width_y i j e := (h.width_y i j e).mono (pow_le_pow_right₀ hl hc) }
theorem ValidAt.pull (h : S.ValidAt q m C Z V o)
    {E' : Type} {V' : View Plane E'} {f : E' → E} (hf : V.center.comap f ≤ V'.center) :
    (S.pull f).ValidAt q m C Z V' (fun i ↦ o i ∘ f) :=
  let hf' : V.comap f ≤ V'.center := fun _ _ _ h ↦ (hf h).1
  { h with
    width_x i j e := h.width_x i j _
    width_y i j e := h.width_y i j _
    holds_x i j := (h.holds_x i j).pull hf
    holds_y i j := (h.holds_y i j).pull hf
    perm_pos i := (h.perm_pos i).pull hf
    perm_neg i := (h.perm_neg i).pull hf
    eq := by
      rw [h.eq]
      funext j e
      simp only [Function.comp_apply, Finset.sum_apply]
      rfl
    agree t ht i j P hp := h.agree _ (ht.project hf') i j P hp
    localize t ht i j P hh hp := h.localize _ (ht.project hf') i j P hh hp }
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open NumberField OAI.NumberTheory.Transcendence.Tensor Primes
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
public structure IsSeedAt (Z : ℕ → ℝ → ℝ)
    (Q : DigitPrime K) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (C : ℕ) {s : Scale Q.q sa} (d : Digit s) (F : Profile)
    {E : Type} [Finite E] (V : View Plane E)
    {n : ℕ} (o : Sig n E (𝓞 K)) : Prop where
  birth : H.center V ≤ J.center V + n * (C / d.R)
  standalone : Saturation Q J C d F V o
  height (i : Fin n) (e : E) : WidthLE (o i e) (Real.log d.R ^ C)
  bank : ∃ S : SeedBank K n E, S.ValidAt Q.q s.m C (Z s.m S.M) V o
public abbrev IsRawSeed (Q : DigitPrime K) :=
  IsSeedAt (sa := sa) SeedBank.rawZ Q
public abbrev IsSeed (Q : DigitPrime K) :=
  IsSeedAt (sa := sa) SeedBank.splitZ Q
public def CanSeedAt (Z : ℕ → ℝ → ℝ) (Q : DigitPrime K) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) : Prop :=
  ∃ C : ℕ, ∀ᶠ s in Scale.large Q.q sa,
    ∀ d : Digit s, ¬ d.low →
      ∀ F : Profile, ApertureProfile F →
        ∀ᶠ n in Filter.atTop,
          ∃ (E : Type) (_ : Finite E) (_ : Nonempty E)
            (V : View Plane E) (o : Sig n E (𝓞 K)),
            IsSeedAt Z Q H J C d F V o
public abbrev CanRawSeed (Q : DigitPrime K) :=
  CanSeedAt SeedBank.rawZ Q
public abbrev CanSeed (Q : DigitPrime K) :=
  CanSeedAt SeedBank.splitZ Q
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Contract ===
section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open NumberField
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open Primes
public def CanLowDigit {K : Type} [Field K] [NumberField K] (Q : DigitPrime K)
    (sa : ScaleParams) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) : Prop :=
  ∃ C : ℕ, ∀ᶠ s in Scale.large Q.q sa,
    ∀ (d : Digit s) (F : Profile), d.low → ApertureProfile F →
      ∀ᶠ n in Filter.atTop,
        ∃ (E : Type) (_ : Finite E) (_ : Nonempty E)
          (ι : Type) (_ : Fintype ι)
          (V : View Plane E) (lows : ι → Low Q E) (o z : Fin n → E → 𝓞 K),
          FullDigit Q H J C d F V lows o z
public def PulseTheorem : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (Q : DigitPrime K), 10^6 ≤ Q.q →
    ∀ (sa : ScaleParams) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)),
      CanLowDigit Q sa H J ∧ CanSeed Q sa H J
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.RigidSupport ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.CoreTest
open Filter NumberField OAI.NumberTheory.Transcendence.Tensor
variable {K k : Type} [Field K] [NumberField K] [Field k] {m : ℕ} {A : SpectralAlgebra k m}
variable {E : Type} {V : View Plane E} {t : CoreTest K A E}
theorem Available.eventually_support_le (ht : t.Available V)
    {U : Cell} {x : E → 𝓞 K} (hx : V.center.HoldsOn U x)
    {i : ℕ} {P : Momentum} (hp : P ∈ A.spec i (t.eval x)) :
    ∀ᶠ p in P.rigid, U.support p ≤ 3 / 4 := by
  have small (u : ↥U.vertices) : P.coord u ≤ ((3 / 4 : ℝ) : EReal) :=
    le_of_not_gt fun h ↦
      ht.pass (hx u (U.vertices_subset u.prop)) h (A.spec_subset_last i hp)
  filter_upwards [eventually_all.mpr fun u : ↥U.vertices ↦
    ((Momentum.stableObs_coord u).le _).eventually (small u)] with p h
  rw [Cell.support_eq, Finset.sup'_le_iff]
  intro u hu
  exact EReal.coe_le_coe_iff.mp (h ⟨u, hu⟩)
end OAI.NumberTheory.ExtendedRiemannHypothesis.CoreTest
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag.Job ===
section
section
open NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
open Tag
open Fan (Bin)
variable {K : Type} [Field K] [NumberField K] {p : Params} {γ : 𝓞 K} {E : Type}
theorem Job.tag (j : Job p γ E)
    {n : ℕ} {fan : Fan n} {time : Bin n → ℝ} {ends : Finset (Bin n)} {walls : Bin n → Cell}
    {f : Expr (Bin n) (Letter p.B)} {T : View Plane E} {r : E → 𝓞 K}
    (w : Speed p (j.toPitch.scene fan time ends walls))
    (hf : IsCorrection p time f) (held : j.Held T)
    (trace : Trace (fun i ↦ T.center.HoldsOn (walls i)) j.letter j.y f ends r) :
    j.Tag T r := by
  intro k _ A t havail hγ i hlow
  let s := j.toPitch.scene fan time ends walls
  obtain ⟨proj, hsum, hspec⟩ := fan.decompose A
  let D : Cuts A s.cone := ⟨proj, hsum, hspec⟩
  have h : LetterConditions p s (t.red γ) (fun l ↦ t.eval (j.letter l)) := {
    letter_spec := fun l _ hp ↦ havail.eventually_support_le (held.2 l) hp
    bit_mul := by
      change t.eval j.bit * t.eval j.bit = t.eval j.bit
      rw [← map_mul, show j.bit * j.bit = j.bit from funext j.bit_idem]
    low_sub_pad := fun c ↦ by
      change t.eval (γ • j.bit + j.pad c) - t.eval (j.pad c) = t.red γ • t.eval j.bit
      rw [map_add, add_sub_cancel_right, t.eval_smul]
    low_pass := ⟨i, hlow⟩
  }
  have hy : A.spec p.m (t.eval j.y) ⊆ s.anchor :=
    fun _ hp ↦ havail.eventually_support_le held.1 hp
  obtain ⟨hagrees, hrest⟩ := w.trace_tag D hγ h hy hf
    (trace.map t.eval fun _ _ hx _ hp ↦ havail.eventually_support_le hx hp)
  constructor
  · intro P hP
    change A.Pass p.m (t.eval (γ ^ p.d • (j.bit * j.y) - r)) P
    rw [map_sub, t.eval_smul, map_pow, map_mul]
    exact fun hp ↦ hagrees hp hP
  · exact fun _ hh he hp ↦ hrest hp ⟨hh, he⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.JobTheorem ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
theorem jobThm (split : Fan.SplittingThm) : JobThm := by
  intro K _ _
  obtain ⟨b, h⟩ := realization split K
  refine ⟨b, ?_⟩
  intro p hb γ η pos le S j held small
  obtain ⟨n, fan, time, ends, card, span, ⟨_, peel⟩, speed⟩ := j.toPitch.exists_geometry
  obtain ⟨e, he⟩ := formulaThm p time card span
  obtain ⟨walls, hw, run⟩ := h p hb fan card he ends pos le S j.letter j.y small.2 small.1
  obtain ⟨speed⟩ := speed walls hw
  refine run.weaken fun T f r hr => ?_
  have held' := held.comap f f.map
  have tr := hr.2
  rw [← show (j.comap f).letter = (fun l => j.letter l ∘ f) from funext (j.comap_letter f)] at tr
  exact ⟨hr.1, (j.comap f).tag speed he held' tr,
    (j.comap f).peel (fun _ i _ h h' => fan.unique h (fan.inside_subset_cover i h'))
      peel hw he held' tr⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Low ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open OAI.NumberTheory.Transcendence.Tensor NumberField Propagate Set Filter
variable {K : Type} [Field K] [NumberField K] {E : Type} {V : View Plane E}
  {q : ℕ} {p : Params q}
private lemma threshold (p : Params q) : 1 ≤ p.B ^ 4 :=
  one_le_pow₀ ((show (1 : ℝ) ≤ 10 ^ 4 by norm_num).trans p.B_ge)
section Tag
private lemma band_ne (w : Window p) {i h : ℕ} (hi : 0 < i) :
    (0 : Plane) ∉ w.band i h :=
  fun hb => p.eta_pos.not_ge (w.eta_le hi hb)
private lemma tracks_thin (p : Params q) (U : Cell) :
    Tracks (thin p U) (fun P => ∀ u ∈ U.vertices, P.coord u ≤ ((p.B ^ 4 : ℝ) : EReal)) := by
  apply Tracks.of_stable
  · exact .ball _ (fun _ _ => (Momentum.stableObs_coord _).le _)
  · intro z
    change U.support z ≤ p.B ^ 4 ↔ _
    simp only [U.support_eq, Finset.sup'_le_iff, Momentum.of_coord, EReal.coe_le_coe_iff]
variable {k : Type} [Field k] {m : ℕ} {A : SpectralAlgebra k m} {t : CoreTest K A E}
private def test (t : CoreTest K A E) : (E → 𝓞 K × 𝓞 K) →+* A :=
  t.eval.comp ((RingHom.snd _ _).compLeft E)
private lemma tagged_wall (p : Params q) (hav : t.Available V) {U : Cell} {x} {i : ℕ}
    (hx : V.center.HoldsOn U x) :
    Tagged A i (test t x) (thin p U)ᶜ := by
  intro P
  by_cases hp : P ∈ A.spec i (test t x)
  · filter_upwards [hav.eventually_support_le (hx.map Prod.snd) hp] with _ h hz
    exact (hz (h.trans (le_trans (by norm_num) (threshold p)))).elim
  · exact .of_forall (fun _ _ => hp)
private def tagging (w : Window p) (hav : t.Available V) :
    Propagator w V (𝓞 K × 𝓞 K) where
  Good i x := Tagged A i (test t x)
  subset := Tagged.subset
  union := Tagged.union
  zero := by
    rw [map_zero]
    exact fun _ => .of_forall fun _ _ => A.pass_zero _ _
  sub hx hy := by
    rw [map_sub]
    intro P
    filter_upwards [hx P, hy P] with _ hp hq h using (hp h).sub (hq h)
  wall hx _ := (tagged_wall p hav hx).subset inter_subset_right
  mul {_ _ U _ _ i _} ha hb hx hy _ _ hgeom := by
    rw [map_mul]
    simpa only [Nat.add_comm 1 i] using
      hx.mul hy (tagged_wall p hav ha) (tagged_wall p hav hb)
        ((w.tracks_band (Nat.succ_pos i) _).inter (tracks_thin p U))
        (fun hz => band_ne w (Nat.succ_pos _) hz.1) hgeom
  bit {_ z _ i h} hz hw _ hx hi _ := by
    rw [map_mul]
    have hbot : Tagged A 0 (test t z) univ := fun _ => .of_forall fun _ _ => A.pass_bot _ _
    simpa only [Nat.zero_add] using
      hbot.mul (Y := univ) hx (tagged_wall p hav hz)
        (fun _ => .of_forall fun _ hh => (hh trivial).elim)
        (w.tracks_band hi (h + 1)) (band_ne w hi)
        (fun _ _ hp hpz _ => ⟨trivial, hw.step hi hp hpz⟩)
end Tag
section Peel
private lemma knows_product (p : Params q) [NeZero q] {N : ℕ}
    {A B : Cell} {U S : Set Plane} {x y : E → ZMod (q ^ N)}
    (ha : V.Knows q x A.support)
    (hb : V.Knows q y B.support) (hy : V.Knows q y (S.indicator 1))
    (hgeom : ∀ X Y, X + Y ∈ U → X ∈ thin p A → Y ∈ thin p B → Y ∈ S) :
    V.Knows q (x * y) (U.indicator 1) := by
  refine ha.mul (hy.sup hb) fun X Y => ?_
  refine via_small p (fun _ => threshold p) (A.support_nonneg X)
    (le_max_of_le_right (B.support_nonneg Y)) ?_
  intro hp hX hY
  refine le_add_of_nonneg_of_le (A.support_nonneg X) (le_max_of_le_left ?_)
  rw [indicator_of_mem (hgeom X Y hp hX (max_le_iff.mp hY).2)]
  exact le_rfl
variable (Q : DigitPrime K) (N : ℕ)
private def resid (i : ℕ) (x : 𝓞 K × 𝓞 K) : ZMod (Q.q ^ N) :=
  Q.red N (x.2 - Q.α ^ i * x.1)
private def peeling {p : Params Q.q} (w : Window p) {W : View Plane E} (hw : V ≤ W) :
    Propagator w V (𝓞 K × 𝓞 K) where
  Good i x U := W.Knows Q.q (fun e => resid Q N i (x e)) (U.indicator 1)
  subset hx hsub := hx.weaken (indicator_le_indicator_of_subset hsub (fun _ => zero_le_one))
  union hx hy := (hx.sup hy).weaken indicator_union_le
  zero := View.Knows.zero.congr (fun _ => by simp [resid])
  sub hx hy := (hx.sub hy).congr fun e => by simp [resid]; ring
  wall {_ _ i _} hx _ :=
    ((hx.map (resid Q N i)).knows.mono hw).weaken (indicator_wall (fun _ _ => threshold p))
  mul {_ _ _ x y i _} ha hb hx hy _ _ hgeom := by
    refine (View.Knows.add
      (knows_product p ((ha.map (fun z => Q.red N z.2)).knows.mono hw)
        ((hb.map (resid Q N i)).knows.mono hw) hy
        (fun X Y hp hX hY => (hgeom X Y hp hX hY).2))
      (knows_product p ((hb.map (fun z => Q.red N (Q.α ^ i * z.1))).knows.mono hw)
        ((ha.map (resid Q N 1)).knows.mono hw) hx
        (fun Y X hp hY hX => (hgeom X Y (add_comm Y X ▸ hp) hX hY).1))).congr ?_
    intro e
    simp [resid, pow_succ]
    ring
  bit hz hwide hbit hx hi _ := by
    refine (knows_product p ((hz.map (fun z => Q.red N z.2)).knows.mono hw)
      (B := 0) ?_ hx (fun _ _ hp hX _ => hwide.step hi hp hX)).congr ?_
    · rw [Cell.support_zero]
      exact .at_zero
    · intro e
      rcases hbit e with h | h <;> simp [resid, h]
end Peel
private lemma coord_axis (P : Momentum) : P.coord axis = P.s := by
  have : axis = EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i <;> simp
  exact congrArg P.coord this
theorem lowPropagation : LowPropagation where
  tag {K _ _ Q _ s p E V n setup o} ho hk hB lows hx hv hS k _ A t ht γ i P hP := by
    let T := tagging (lowWindow p) ht.available
    have hY (l : Fin n) : T.Good 1 (setup.Y l) ((lowWindow p).band 1 0) := by
      change Tagged A 1 (t.eval (full setup.Y l)) _
      rw [← hx, ((lowWindow p).tracks_band Nat.zero_lt_one 0).tagged_iff]
      rintro P' ⟨f, hs, hf⟩
      rw [Nat.cast_one, div_one] at hf
      apply ht.low l hs
      · exact hS l _ (lowWindow_low p s hB t.mem hf)
      · rw [Low.dest, P'.coord_smul, coord_axis, hs, hv, ← EReal.coe_mul]
        exact EReal.coe_lt_coe_iff.mpr (lt_of_lt_of_le (by norm_num) (lowWindow_dest p hf))
    have h := T.propagate ho.derived le_rfl hY i
    change Tagged A p.k (t.eval (full o i)) _ at h
    rw [((lowWindow p).tracks_band p.k_pos _).tagged_iff] at h
    change A.Pass _ (t.eval (γ • full o i)) P
    rw [t.eval_smul]
    have hp := h P ⟨1, by simpa, lowWindow_out p (by omega)⟩
    rw [hk] at hp
    exact hp.smul _
  peel {K _ _ Q p E V n setup o} ho lows hv hf γ j hγ N i := by
    let T := peeling Q N (lowWindow p) (V.le_withLows lows)
    have hY (l : Fin n) : T.Good 1 (setup.Y l) ((lowWindow p).band 1 0) := by
      obtain ⟨f, hf⟩ := hf l
      have hd : (V.withLows lows).center.Holds (lows l).dest
          (fun e => resid Q N 1 (setup.Y l e)) := by
        refine (((V.has_withLows lows l).holds.map (Q.red N ∘ f)).mono le_sup_left).congr ?_
        intro e
        rw [Function.comp_apply, hf, resid, pow_one]
        rfl
      refine (View.Knows.of_holds_single hd).weaken fun P =>
        indicator_apply_le' (fun hb => le_max_of_le_left ?_) (fun _ => le_max_right ..)
      rw [Low.dest, real_inner_smul_left, axis_inner, hv]
      exact lowWindow_dest p (by simpa [Window.band] using hb)
    have h := T.propagate ho.derived le_rfl hY i
    change (V.withLows lows).Knows Q.q _ _ at h
    refine ((h.const_mul (Q.red N γ)).congr ?_).weaken_homogeneous ?_
    · intro e
      rw [← hγ, resid, ← map_mul, mul_sub, ← mul_assoc]
      rfl
    · intro P
      rcases le_or_gt (P 0) 0 with hp | hp
      · exact .inl (max_le hp le_rfl)
      refine .inr ⟨(P 0)⁻¹, inv_pos.mpr hp, ?_⟩
      have hb : (P 0)⁻¹ • P ∈ (lowWindow p).band p.k (3 * p.k) := by
        change (P 0)⁻¹ * P 0 / p.k ∈ (lowWindow p).trims _
        rw [inv_mul_cancel₀ hp.ne']
        exact lowWindow_out p (by omega)
      rw [indicator_of_mem hb, max_eq_left hp.le, inv_mul_cancel₀ hp.ne']
      exact le_rfl
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Extract ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
open OAI.NumberTheory.Transcendence.Tensor
variable {q : ℕ} (p : Params q)
public def seedM := p.B ^ 210
theorem seedM_lower : 1000 * (q : ℝ) ≤ p.seedM := by
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  calc 1000 * (q : ℝ) = 10 * (100 * q) := by ring
    _ ≤ 10 * p.B := by linarith [p.q_bound]
    _ ≤ p.B * p.B := mul_le_mul_of_nonneg_right (by linarith [p.B_ge]) p.B_pos.le
    _ = p.B ^ 2 := by ring
    _ ≤ p.B ^ 210 := pow_le_pow_right₀ hB1 (by decide)
theorem seedM_le : p.seedM ≤ p.B ^ 2000 :=
  pow_le_pow_right₀ (by linarith [p.B_ge]) (by decide)
theorem seedM_pow_le : p.seedM ^ 10 ≤ p.W := by
  rw [seedM, W, ← pow_mul]
  exact pow_le_pow_right₀ (by linarith [p.B_ge]) (by decide)
theorem ratio {u v a : ℝ} (hg : p.g ≤ v - u)
    (h : |(v - a) / (v - u) - 1 / q| ≤ 2 * p.chi) :
    (a - u) / (v - u) ∈ Set.Icc (1 - 2 / (q : ℝ)) (1 - 1 / (2 * q)) := by
  have hsum : (a - u) / (v - u) = 1 - (v - a) / (v - u) := by
    field_simp [(p.g_pos.trans_le hg).ne']
    ring
  rw [hsum]
  rw [abs_le] at h
  rw [Set.mem_Icc]
  have hq : 0 < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide) p.q_ge : 0 < q)
  have hchi : 2 * p.chi ≤ 1 / (2 * (q : ℝ)) := by
    have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
    rw [Params.chi, ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos p.B_pos _) (by positivity), one_mul]
    calc 2 * (2 * (q : ℝ)) = 4 * q := by ring
      _ ≤ p.B := by linarith [p.q_bound]
      _ ≤ p.B ^ 12 := le_self_pow₀ hB1 (by decide)
  have hhalf : 1 / (2 * (q : ℝ)) + 1 / (2 * (q : ℝ)) = 1 / q := by field_simp; ring
  have htwo : 1 / (q : ℝ) + 1 / (q : ℝ) = 2 / q := by ring
  constructor <;> linarith [h.1, h.2, div_pos one_pos hq]
variable {p}
namespace Bin
public def reg.clockSector {i : p.Bin} (hi : i.reg) : ClockSector where
  lo := i.lo
  hi := i.hi
  sep := hi.lo_lt_hi
theorem reg.clockSector_iff {i : p.Bin} (hi : i.reg) {P : Plane} :
    hi.clockSector.interior P ↔ P ∈ i.sector :=
  hi.sector_iff.symm
theorem reg.seedBound {i : p.Bin} (hi : i.reg) :
    hi.clockSector.MBound p.seedM := by
  have hU : p.U ≤ p.seedM := pow_le_pow_right₀ (by linarith [p.B_ge]) (by decide)
  exact ⟨(neg_le_neg hU).trans hi.neg_U_le_lo, hi.hi_le_U.trans hU⟩
theorem Retain.toClock {x y w : p.Bin} (h : x.Retain y w p.k) (hk : p.k = q) :
    ClockTriple q p.seedM h.regX.clockSector h.regY.clockSector h.regW.clockSector := by
  have hx : x.hi ∈ x.I := ⟨h.regX.lo_lt_hi.le, le_rfl⟩
  have hy : y.lo ∈ y.I := ⟨le_rfl, h.regY.lo_lt_hi.le⟩
  have hg : p.g ≤ y.lo - x.hi := gap h.1 h.2.1 hx hy
  have hlen : p.mesh ≤ (y.lo - x.hi) / (q : ℝ) ^ 2 := by
    have hq : 0 < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide) p.q_ge : 0 < q)
    have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
    refine p.mesh_le.trans (le_trans ?_ (div_le_div_of_nonneg_right hg (by positivity)))
    rw [Params.wf, Params.g, inv_eq_one_div, inv_eq_one_div, div_div,
      div_le_div_iff₀ (pow_pos p.B_pos _) (by positivity), one_mul, one_mul]
    calc p.B ^ 200 * (q : ℝ) ^ 2 ≤ p.B ^ 200 * p.B ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) p.q_le 2) (by positivity)
      _ = p.B ^ 202 := by rw [← pow_add]
      _ ≤ p.B ^ 250 := pow_le_pow_right₀ hB1 (by decide)
  refine ⟨h.regX.seedBound, h.regY.seedBound, h.regW.seedBound, ?_,
    h.regX.length.le.trans hlen, h.regY.length.le.trans hlen, fun a ha ↦ ?_⟩
  · apply le_trans _ hg
    rw [one_div, Params.seedM, Params.g]
    exact inv_anti₀ (pow_pos p.B_pos _) (pow_le_pow_right₀ (by linarith [p.B_ge]) (by decide))
  · have hr := h.stable hx hy ha
    rw [hk] at hr
    exact ratio p hg hr
end Bin
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open NumberField OAI.NumberTheory.Transcendence.Tensor
variable {K : Type} [Field K] [NumberField K] {q m n C : ℕ} {p : Params q}
variable {E : Type} {V : View Plane E}
namespace Extract
public abbrev Keys (p : Params q) := Bool × {i : p.Bin // i.reg}
public noncomputable def sector (a : Keys p) : ClockSector :=
  a.2.2.clockSector
theorem overlap (P : Plane) :
    Nat.card {a : Keys p // (sector a).interior P} ≤ 2 := by
  let f (a : {a : Keys p // (sector a).interior P}) := a.val.1
  have inj : Function.Injective f := by
    rintro ⟨⟨b, i, hi⟩, hiP⟩ ⟨⟨c, j, hj⟩, hjP⟩ h
    refine Subtype.ext (Prod.ext h (Subtype.ext ?_))
    exact Params.Bin.eq_of_sector (hi.clockSector_iff.mp hiP) (hj.clockSector_iff.mp hjP)
  simpa using Nat.card_le_card_of_injective f inj
public abbrev Triples (p : Params q) :=
  {t : p.Bin × p.Bin × p.Bin // t.1.Retain t.2.1 t.2.2 p.k}
open scoped Classical in
theorem card_le (hsize : p.B ^ 2000 ≤ (m : ℝ) ^ C) :
    Fintype.card (Keys p) ≤ m ^ C ∧ Fintype.card (Bool × Triples p) ≤ m ^ C := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool]
  constructor
  · apply le_trans (Nat.mul_le_mul_left _ (Fintype.card_subtype_le _))
    rw [← @Nat.cast_le ℝ]
    push_cast
    have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
    calc 2 * (Fintype.card p.Bin : ℝ) ≤ 2 * p.B ^ 381 := by linarith [p.card_bin_le]
      _ ≤ p.B * p.B ^ 381 := mul_le_mul_of_nonneg_right (by linarith [p.B_ge]) (by positivity)
      _ = p.B ^ 382 := by ring
      _ ≤ p.B ^ 2000 := pow_le_pow_right₀ hB1 (by decide)
      _ ≤ (m : ℝ) ^ C := hsize
  · apply le_trans (Nat.mul_le_mul_left _ (Fintype.card_subtype_le _))
    rw [Fintype.card_prod, Fintype.card_prod, ← @Nat.cast_le ℝ]
    push_cast
    have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
    have hc3 : (Fintype.card p.Bin : ℝ) ^ 3 ≤ (p.B ^ 381) ^ 3 :=
      pow_le_pow_left₀ (by positivity) p.card_bin_le 3
    calc 2 * ((Fintype.card p.Bin : ℝ) * ((Fintype.card p.Bin : ℝ) * (Fintype.card p.Bin : ℝ)))
        = 2 * (Fintype.card p.Bin : ℝ) ^ 3 := by ring
      _ ≤ 2 * (p.B ^ 381) ^ 3 := by linarith
      _ ≤ p.B * p.B ^ 1143 := by
          rw [← pow_mul]
          exact mul_le_mul_of_nonneg_right (by linarith [p.B_ge]) (by positivity)
      _ = p.B ^ 1144 := by ring
      _ ≤ p.B ^ 2000 := pow_le_pow_right₀ hB1 (by decide)
      _ ≤ (m : ℝ) ^ C := hsize
variable {walls : Walls p}
theorem wall (walls : Walls p) {i : p.Bin} (hi : i.reg)
    (P : Plane) (hp : ¬ hi.clockSector.interior P) :
    p.seedM ^ 10 * ‖P‖ ≤ (walls.poly i).support P :=
  (mul_le_mul_of_nonneg_right p.seedM_pow_le (norm_nonneg _)).trans
    (walls.wall i P (hp <| hi.clockSector_iff.mpr ·))
section Projection
open Filter
variable {k : Type} [Field k] {A : SpectralAlgebra k m} {t : CoreTest K A E} {P : Momentum}
theorem pass (ht : t.Available V)
    {i : p.Bin} {z : E → 𝓞 K} (hz : V.center.HoldsOn (walls.poly i) z)
    (hh : P.ClockHoriz)
    (hout : ∀ᶠ r in P.rigid, r ∉ i.sector) :
    A.Pass m (t.eval z) P := by
  intro hp
  obtain ⟨r, hsup, hr, hr'⟩ :=
    ((ht.eventually_support_le hz hp).and
      ((Momentum.stable_clockHoriz.eventually hh).and hout)).exists
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  have heta : p.eta ≤ 0.9 := by
    have h2 : (2 : ℝ) ≤ p.B ^ 2 := le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))
    rw [Params.eta, inv_le_iff_one_le_mul₀ (pow_pos p.B_pos 2)]
    linarith
  exact hr' <| (walls.wall i).sector
    (heta.trans (Momentum.clockHoriz_of.mp hr).1)
    (hsup.trans (le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))))
theorem localize (ht : t.Available V)
    {i : p.Bin} {z : E → 𝓞 K} (hz : V.center.HoldsOn (walls.poly i) z)
    (hi : i.reg) (hh : P.ClockHoriz)
    (hp : ¬ hi.clockSector.Endpoint P) :
    A.Pass m (t.eval z) P := by
  apply pass ht hz hh
  filter_upwards [Momentum.stable_clockHoriz.eventually hh,
    hi.clockSector.stable_endpoint.not.eventually hp] with r hr hr' hr''
  exact hr' (ClockSector.endpoint_of.mpr
    ⟨Momentum.clockHoriz_of.mp hr, hi.clockSector_iff.mpr hr''⟩)
theorem agree (ht : t.Available V)
    {z : p.Bin → Sig n E (𝓞 K)} {x y : Sig n E (𝓞 K)}
    (hs : ∑ i, z i = x * y) (hz : ∀ i, Held V (walls.poly i) (z i))
    {i : p.Bin} (hi : i.reg)
    (j : Fin n) (hp : hi.clockSector.Endpoint P) :
    A.Pass m (t.eval (z i j - x j * y j)) P := by
  classical
  have he : z i j - x j * y j = -(∑ l ∈ Finset.univ.erase i, z l j) := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), neg_sub, ← Finset.sum_apply, hs]
    rfl
  rw [he, map_neg, map_sum]
  refine SpectralAlgebra.Pass.neg (A.pass_sum (fun l hl ↦ pass ht (hz l j) hp.1 ?_))
  filter_upwards [hi.clockSector.stable_endpoint.eventually hp] with r hr hr'
  exact (Finset.mem_erase.mp hl).1 (Params.Bin.eq_of_sector hr'
    (hi.clockSector_iff.mp (ClockSector.endpoint_of.mp hr).2))
end Projection
open scoped Classical in
theorem out_eq {R : Type} [CommRing R] (g : Branch p n E R) :
    g.out p.k = ∑ a : Triples p, g.w a.val.1 a.val.2.1 a.val.2.2 := by
  let s : Finset (p.Bin × p.Bin × p.Bin) := {a | a.1.Retain a.2.1 a.2.2 p.k}
  refine Eq.trans ?_ (Finset.sum_subtype s (by simp [s]) (fun a ↦ g.w a.1 a.2.1 a.2.2))
  simp only [s, Branch.out, retained, Finset.sum_filter, Fintype.sum_prod_type]
theorem of_packets
    (hk : p.k = q) (hsize : p.B ^ 2000 ≤ (m : ℝ) ^ C)
    (walls : Walls p)
    (g : Bool → Branch p n E (𝓞 K))
    (π : Bool → E → Equiv.Perm (Fin n))
    (hx : ∀ b i, Held V (walls.poly i) ((g b).x i))
    (hy : ∀ b i, Held V (walls.poly i) ((g b).y i))
    (hw : ∀ b i i' i'', Held V (walls.poly i'') ((g b).w i i' i''))
    (hπ : ∀ b, V.center.HoldsOn p.S (π b))
    (hs : ∀ b i i', ∑ i'', (g b).w i i' i'' = (g b).x i * (g b).y i')
    (width_x : ∀ b i j e, WidthLE ((g b).x i j e) (Real.log m ^ C))
    (width_y : ∀ b i j e, WidthLE ((g b).y i j e) (Real.log m ^ C))
    {o : Sig n E (𝓞 K)}
    (heq : o = ∑ b, scramble (π b) ((g b).out p.k)) :
    ∃ bank : SeedBank K n E, bank.Raw q m C V o := by
  classical
  let bank : SeedBank K n E := {
    M := p.seedM
    X := Keys p
    W := Bool × Triples p
    key a := (a.1, ⟨a.2.val.1, a.2.prop.regX⟩)
    Ix := sector
    Iy a := a.2.prop.regY.clockSector
    Iw a := a.2.prop.regW.clockSector
    Ux a := walls.poly a.2.val
    Uy a := walls.poly a.2.val.2.1
    x a := (g a.1).x a.2.val
    y a := (g a.1).y a.2.val.2.1
    w a := (g a.1).w a.2.val.1 a.2.val.2.1 a.2.val.2.2
    perm a := π a.1 }
  refine ⟨bank, {
    M_lower := p.seedM_lower
    M_upper := p.seedM_le.trans hsize
    card_X := (card_le hsize).1
    card_W := (card_le hsize).2
    sectors a := a.2.prop.toClock hk
    ix_bound a := a.2.prop.seedBound
    overlap := overlap
    width_x a := width_x _ _
    width_y a := width_y _ _
    holds_x a := hx _ _
    holds_y a := hy _ _
    x_wall a := wall walls a.2.prop
    y_wall a := wall walls a.2.prop.regY
    perm_pos a := hπ _ _ p.smul_axis_mem_S
    perm_neg a := hπ _ _ p.neg_smul_axis_mem_S
    eq := ?_
    agree t ht a j P hp :=
      agree ht (hs _ _ _) (hw _ _ _) a.2.prop.regW j hp
    localize t ht a j P hh hp :=
      localize ht (hw _ _ _ _ j) a.2.prop.regW hh hp }⟩
  rw [heq]
  dsimp only [bank]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun b _ ↦ ?_)
  rw [out_eq]
  funext j e
  simp only [scramble_apply, Finset.sum_apply]
variable {R : Type} [CommRing R]
public def flipY (g : Branch p n E R) : Branch p n E R where
  x := g.x
  y i := -g.y i
  w i j l := -g.w i j l
theorem flipY_out (g : Branch p n E R) :
    (flipY g).out p.k = -g.out p.k := by
  simp [flipY, Branch.out, Finset.sum_neg_distrib]
end Extract
open Extract
theorem Fork.Final.seed
    {s : Setup p V n (𝓞 K × 𝓞 K)} {f : Fork p n E (𝓞 K × 𝓞 K)} (hf : f.Final s)
    {H : ℝ} (hfst : BranchNarrow f.fst H) (hsnd : BranchNarrow f.snd H)
    (hwidth : H ≤ Real.log m ^ C) (hk : p.k = q) (hsize : p.B ^ 2000 ≤ (m : ℝ) ^ C) :
    ∃ bank : SeedBank K n E, bank.Raw q m C V (lead (f.raw s.ctrl p.k)) := by
  let φ := RingHom.fst (𝓞 K) (𝓞 K)
  let F := f.map φ
  rw [show lead = sigMap φ from rfl, ← Fork.map_raw]
  obtain ⟨_, _, _, _, hv⟩ := hf.map φ (V' := V) le_rfl
  let g : Bool → Branch p n E (𝓞 K) := fun b ↦ cond b F.fst (flipY F.snd)
  refine of_packets hk hsize s.walls g (fun b ↦ cond b s.ctrl 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (_|_) i
    · exact (hv.snd.held_x i).mono le_sup_right
    · exact (hv.fst.held_x i).mono le_sup_right
  · rintro (_|_) i
    · exact ((hv.snd.held_y i).mono le_sup_right).postcomp (-·)
    · exact (hv.fst.held_y i).mono le_sup_right
  · rintro (_|_) i j l
    · exact ((hv.snd.held_w i j l).mono le_sup_right).postcomp (-·)
    · exact (hv.fst.held_w i j l).mono le_sup_right
  · rintro (_|_)
    · exact fun z _ ↦ V.center.holds_const z 1
    · exact s.hctrl
  · rintro (_|_) i j
    · change ∑ l, -(f.map φ).snd.w i j l = _ * -_
      rw [Finset.sum_neg_distrib, hv.snd.sum_w, mul_neg]
      rfl
    · exact hv.fst.sum_w _ _
  · rintro (_|_) i j e
    · exact (hsnd.1 i j e).1.mono hwidth
    · exact (hfst.1 i j e).1.mono hwidth
  · rintro (_|_) i j e
    · exact (hsnd.2 i j e).1.neg.mono hwidth
    · exact (hfst.2 i j e).1.mono hwidth
  · rw [Fintype.sum_bool, Fork.raw, sub_eq_add_neg]
    exact congrArg (_ + ·) (flipY_out F.snd).symm
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Saturation ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Saturation
open Birth NumberField Primes
variable [FiniteRead] {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
variable {J : ColdPrice (ZMod Q.q)} {C C' n : ℕ}
variable {sa : ScaleParams} {s : Scale Q.q sa} {d : Digit s} {F : Profile}
theorem pull {S T : State} {f : Hom S T} {ε : ℝ} {o : Fin n → S.E → 𝓞 K}
    (hf : Born f ε) (h : Saturation Q J C d F S.view o)
    (he : ε + n * (C / d.R) ≤ n * (C' / d.R)) :
    Saturation Q J C' d F T.view (fun i ↦ o i ∘ f) := by
  let x (e : S.E) (i : Fin n) := Q.res (o i e)
  change _ ≤ J.readCost S.view x _ at h
  change _ ≤ J.readCost T.view (x ∘ f) _
  linarith only [h, he, (abs_le.mp (hf.read J x (F.scale d.τ))).1]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Saturation
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Finish ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
open Birth Resonance Primes NumberField OAI.NumberTheory.Transcendence.Tensor
variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {sa : ScaleParams}
  {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {F : Profile} {C n : ℕ}
public def HasDigit (Q : DigitPrime K) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (C : ℕ) {s : Scale Q.q sa} (d : Digit s) (F : Profile) (n : ℕ) : Prop :=
  ∃ (E : Type) (_ : Finite E) (_ : Nonempty E)
    (ι : Type) (_ : Fintype ι)
    (V : View Plane E) (lows : ι → Low Q E) (o z : Fin n → E → 𝓞 K),
    FullDigit Q H J C d F V lows o z
variable {s : Scale Q.q sa}
namespace Batch
variable (b : Batch Q s C n)
lemma can (jobs : JobConclusion K b.p)
    (d : Digit s) (hd : ¬ d.low) :
    Can b.start (n * (1 / d.R)) fun T f (x : T.E → b.bank.W → Fin n → 𝓞 K) =>
      ∀ a j, Correct Q d b.sz.B T.view (b.lows f)
        (b.bank.w a j ∘ b.back f) (fun e => x e a j) := by
  have lane (a : b.bank.W) (j : Fin n) :
      Can b.start (∑ _k : b.bits.Bit, b.p.tol) fun T f =>
        Correct Q d b.sz.B T.view (b.lows f) (b.bank.w a j ∘ b.back f) := by
    have hη : 0 ≤ b.η := mul_nonneg (Nat.cast_nonneg _) Q.c_pos.le
    have hbits := Can.pi fun k => jobs _ b.η hη b.bits.eta_le b.start
      (b.job a j k) (b.held a j k) (b.small a j k)
    exact hbits.map (fun _ => b.combine d) (fun _ => b.correct d hd a j)
  refine (Can.pi fun a => Can.pi (lane a)).mono ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact b.sz.total_error _ _ d n _ _ b.valid.card_W b.bits.card_le
lemma budget (C : ℕ) (d : Digit s) (n : ℕ) :
    n * (1 / d.R) + n * (C / d.R) ≤ n * (D C / d.R) := by
  rw [← mul_add, ← add_div]
  have := d.R_pos
  gcongr
  exact_mod_cast show 1 + C ≤ D C by unfold D; omega
public noncomputable def reads : View Plane b.start.E :=
  View.join (fun i => View.copy (b.bits.low i).dest (b.bits.low i).res)
lemma birth
    (d : Digit s)
    (birth₀ : H.center b.base.view ≤ J.center b.base.view + n * (C / d.R))
    {T : State} {f : Hom b.start T} (hf : Born f (n * (1 / d.R))) :
    H.center T.view + charge (b.lows f) ≤
      J.center (T.view.withLows (b.lows f)) + n * (D C / d.R) := by
  have start : H.center b.start.view + charge (b.lows f) ≤
      J.center (b.start.view.withLows b.bits.low) + n * (C / d.R) := by
    change H.center (b.base.view.prod b.bits.fresh) + charge b.bits.low ≤ _
    rw [b.bits.withLows_eq, H.center_prod, J.center_prod, b.bits.price H J]
    linarith only [birth₀]
  obtain ⟨c, hc⟩ := hf.nominal
  have more :
      c ≤ J.center (T.view.withLows (b.lows f)) -
        J.center (b.start.view.withLows b.bits.low) :=
    (hc.interval_more b.reads J).1
  linarith only [start, more, (hc.interval H).2, budget C d n]
lemma finish [FiniteRead] (jobs : JobConclusion K b.p)
    (d : Digit s) (hd : ¬ d.low) (hF : ApertureProfile F)
    (height : ∀ i e, WidthLE (b.o i e) ((Real.log d.R) ^ C))
    (birth₀ : H.center b.base.view ≤ J.center b.base.view + n * (C / d.R))
    (sat₀ : Saturation Q J C d F b.base.view b.o) :
    HasDigit Q H J (D C) d F n := by
  obtain ⟨T, f, hf, x, hx⟩ := b.can jobs d hd
  refine ⟨T.E, inferInstance, inferInstance, _, inferInstance, T.view, b.lows f,
    fun i => b.o i ∘ b.back f, ?_⟩
  have base_le : b.base.center.comap (b.back f) ≤ T.center :=
    fun _ _ _ h => ⟨b.base_le f h, fun hs => congrArg (b.back f) (h.2 hs)⟩
  refine merge b.sz d hd hF (fun i e => height i _) _
    (b.valid.pull base_le)
    (fun a j e => x e a j)
    (hx T (.id T))
    (b.bits.lowOK.pull (f := f) (fun _ _ _ h => (f.map h).1))
    (b.birth d birth₀ hf) ?_
  have sat : Saturation Q J C d F (b.start.view.withLows b.bits.low)
      (fun i => b.o i ∘ Prod.fst) := by
    rw [b.bits.withLows_eq]
    exact le_trans sat₀ (J.readCost_prod_fst b.base.view b.bits.freshPlus _ _).ge
  have := Saturation.pull (f := f.more b.reads) (hf.more b.reads) sat (budget C d n)
  exact this
end Batch
lemma HasDigit.mono {C' : ℕ} {d : Digit s}
    (h : HasDigit Q H J C d F n) (le : C ≤ C') : HasDigit Q H J C' d F n := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hd⟩ := h
  exact ⟨_, inferInstance, inferInstance, _, inferInstance, _, _, _, _, hd.mono le⟩
lemma walls {E : Type} {bank : SeedBank K n E} {V : View Plane E} {o : Sig n E (𝓞 K)}
    {q m : ℕ} {Z : ℝ}
    (h : bank.ValidAt q m C Z V o) (P : Plane) :
    ∃ t : Finset bank.X, t.card ≤ 2 ∧ ∀ a ∉ t, Z * ‖P‖ ≤ (bank.Ux a).support P := by
  classical
  refine ⟨Finset.univ.filter (fun a => (bank.Ix a).interior P), ?_, ?_⟩
  · simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using h.overlap P
  · exact fun a ha => h.x_wall a P (by simpa using ha)
theorem digit [FiniteRead] (bits : BitsThm) (jobs : JobThm)
    (hq : 1000000 ≤ Q.q)
    (lo : CanLowDigit Q sa H J) (seeds : CanSeed Q sa H J) :
    HasDigitCircuits Q sa H J := by
  obtain ⟨B₁, bit⟩ := bits K Q
  obtain ⟨B₂, job⟩ := jobs K
  obtain ⟨L, hL⟩ := lo
  obtain ⟨C, hC⟩ := seeds
  refine ⟨max L (D C), ?_⟩
  filter_upwards [hL, hC, eventually_size Q hq sa C (max B₁ B₂)]
    with s lows highs sz0
  obtain ⟨sz, large⟩ := sz0
  obtain ⟨lb₁, lb₂⟩ := max_le_iff.mp large
  intro d F hF
  change ∀ᶠ n in Filter.atTop, HasDigit Q H J (max L (D C)) d F n
  by_cases hd : d.low
  · exact (lows d F hd hF).mono fun _ h => HasDigit.mono h (le_max_left _ _)
  refine (highs d hd F hF).mono fun n seed => HasDigit.mono ?_ (le_max_right _ _)
  obtain ⟨E, _, _, V, o, seed⟩ := seed
  obtain ⟨bank, valid⟩ := seed.bank
  let p := sz.params valid.M_lower valid.M_upper
  have small : p.B ^ 500 ≤ s.b := by
    rw [show p.B = sz.B from rfl]
    exact sz.B_small
  obtain ⟨bits⟩ := bit p lb₁ rfl C s.b small s.b_le_m valid.M_upper
    E V n bank.X valid.card_X bank.x bank.Ux
    (fun a j e => (valid.width_x a j e).mono sz.width_le)
    valid.holds_x (walls valid)
  let b : Batch Q s C n := ⟨sz, State.mk E V, bank, o, valid, bits⟩
  exact b.finish (job p lb₂) d hd hF seed.height seed.birth seed.standalone
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Localize ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector
open OAI.NumberTheory.Transcendence.Tensor (Plane)
public def fan (I : ClockSector) : Fan 1 where
  x := EuclideanSpace.single 0 1
  y := EuclideanSpace.single 1 1
  x_ne_zero := by
    intro h
    simpa using congrArg (fun p : Plane ↦ p 0) h
  diff_ne r := by
    intro h
    simpa using congrArg (fun p : Plane ↦ p 1) h
  cut := ![I.lo, I.hi]
  mono i j h := by
    fin_cases i <;> fin_cases j <;> simp_all [I.sep.le]
theorem mem_inside_fan_mid {I : ClockSector} {p : Plane} :
    p ∈ I.fan.inside (.mid 0) ↔ I.interior p := by
  by_cases h : 0 < p 0
  · simp [fan, Fan.inside, EuclideanSpace.inner_single_left, interior, h,
      lt_div_iff₀ h, div_lt_iff₀ h]
  · simp [fan, Fan.inside, EuclideanSpace.inner_single_left, interior, h]
end OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple
open OAI.NumberTheory.Transcendence.Tensor
variable {q M : ℝ} {Ix Iy Iw : ClockSector}
theorem gap (t : ClockTriple q M Ix Iy Iw)
    (hq : 1 ≤ q) (hM : 1000 * q ≤ M)
    {a : ℝ} (ha : a ∈ Set.Icc Iw.lo Iw.hi) :
    500 ≤ M ^ 2 * (Iy.lo - a) := by
  have mp : 0 < M := by linarith
  have gp : 0 < Iy.lo - Ix.hi := lt_of_lt_of_le (by positivity) t.mg
  have h : (1 / (2 * q)) * (Iy.lo - Ix.hi) ≤ Iy.lo - a := by
    linarith [(div_le_iff₀ gp).mp (t.fw a ha).2]
  have hq0 : 0 < q := by linarith
  calc (500 : ℝ) = 1000 * q / (2 * q) := by field_simp; ring
    _ ≤ M / (2 * q) := div_le_div_of_nonneg_right hM (by positivity)
    _ = M ^ 2 * (1 / (2 * q) * (1 / M)) := by field_simp
    _ ≤ M ^ 2 * (1 / (2 * q) * (Iy.lo - Ix.hi)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t.mg (by positivity)) (by positivity)
    _ ≤ M ^ 2 * (Iy.lo - a) := mul_le_mul_of_nonneg_left h (by positivity)
theorem small (h : Iy.MBound M) (hm : 1000 ≤ M) (A : Plane) :
    M ^ 2 * (Iy.lo * A 0 - A 1) ≤ 2 * (M ^ 10 * ‖A‖) := by
  have ha (i : Fin 2) : |A i| ≤ ‖A‖ := by
    simpa using PiLp.norm_apply_le A i
  have hy : |Iy.lo| ≤ M := abs_le.mpr ⟨h.1, Iy.sep.le.trans h.2⟩
  have hM1 : 1 ≤ M := by linarith
  have h0 : Iy.lo * A 0 ≤ M * ‖A‖ := calc
    Iy.lo * A 0 ≤ |Iy.lo * A 0| := le_abs_self _
    _ = |Iy.lo| * |A 0| := abs_mul _ _
    _ ≤ M * ‖A‖ := mul_le_mul hy (ha 0) (abs_nonneg _) (by linarith)
  have h1 : -A 1 ≤ M * ‖A‖ := calc
    -A 1 ≤ |A 1| := neg_le_abs _
    _ ≤ ‖A‖ := ha 1
    _ ≤ M * ‖A‖ := le_mul_of_one_le_left (norm_nonneg A) hM1
  calc M ^ 2 * (Iy.lo * A 0 - A 1)
      ≤ M ^ 2 * (2 * (M * ‖A‖)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 * (M ^ 3 * ‖A‖) := by ring
    _ ≤ 2 * (M ^ 10 * ‖A‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM1 (by decide)) (norm_nonneg A))
        (by norm_num)
theorem separate (t : ClockTriple q M Ix Iy Iw)
    (hq : 1 ≤ q) (hM : 1000 * q ≤ M)
    {A B : Plane} (hA : M ^ 10 * ‖A‖ ≤ 1)
    (hB : ¬ Iy.interior B → M ^ 10 * ‖B‖ ≤ 1)
    (hs : 0.9 ≤ (A + B) 0) :
    ¬ Iw.interior (A + B) := by
  intro hi
  have m1 : 1000 ≤ M := by linarith
  have ha : M ^ 2 * (Iy.lo * A 0 - A 1) ≤ 2 := by
    linarith only [small t.My m1 A, hA]
  have hb : M ^ 2 * (Iy.lo * B 0 - B 1) ≤ 2 := by
    by_cases hy : Iy.interior B
    · have : Iy.lo * B 0 - B 1 ≤ 0 := sub_nonpos.mpr ((lt_div_iff₀ hy.1).mp hy.2.1).le
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) this).trans (by norm_num)
    · linarith only [small t.My m1 B, hB hy]
  have gap := t.gap hq hM (Set.Ioo_subset_Icc_self hi.2)
  have : 450 ≤ M ^ 2 * (Iy.lo * (A + B) 0 - (A + B) 1) := calc
    450 = 500 * (0.9 : ℝ) := by norm_num
    _ ≤ _ * _ := mul_le_mul gap hs (by norm_num) ((by norm_num : (0 : ℝ) ≤ 500).trans gap)
    _ = _ := by rw [mul_assoc, sub_mul, div_mul_cancel₀ _ hi.1.ne']
  simp only [PiLp.add_apply] at this
  linarith only [ha, hb, this]
end OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank
open NumberField OAI.NumberTheory.Transcendence.Tensor
variable {K : Type} [Field K] [NumberField K] {q m n C : ℕ}
variable {E : Type} {V : View Plane E} {o : Sig n E (𝓞 K)} {S : SeedBank K n E}
theorem pass_mul_y
    (h : S.Raw q m C V o) (hq : 1 ≤ (q : ℝ)) {x : E → 𝓞 K}
    {U : Cell} (hx : V.center.HoldsOn U x)
    (hw : ∀ p : Plane, S.M ^ 10 * ‖p‖ ≤ U.support p)
    {k : Type} [Field k] {A : SpectralAlgebra k m} {t : CoreTest K A E} (ht : t.Available V)
    (i : S.W) (j : Fin n) {P : Momentum} (hp : (S.Iw i).Endpoint P) :
    A.Pass m (t.eval (x * S.y i j)) P := by
  rw [map_mul]
  intro hprod
  obtain ⟨X, Y, _, _, hs, hx', hy, _⟩ := A.product hprod
  obtain ⟨p, r, hu, hv, hi⟩ := hs.realize
    (ht.eventually_support_le hx hx')
    (ht.eventually_support_le (h.holds_y i j) hy)
    ((S.Iw i).stable_endpoint.eventually hp)
  obtain ⟨⟨h₀, _⟩, hinter⟩ := ClockSector.endpoint_of.mp hi
  have h₁ : (3 : ℝ) / 4 ≤ 1 := by norm_num
  exact (h.sectors i).separate hq h.M_lower
    ((hw p).trans (hu.trans h₁))
    (fun no ↦ (h.y_wall i r no).trans (hv.trans h₁)) h₀ hinter
theorem raw_le_split (hM : 1 ≤ S.M) (hm : 1 ≤ (m : ℝ)) :
    S.M ^ 10 ≤ splitZ m S.M := by
  calc
    S.M ^ 10 ≤ S.M ^ 60 := pow_le_pow_right₀ hM (by decide)
    _ ≤ _ := pow_le_pow_left₀ (by linarith)
      (le_mul_of_one_le_left (by linarith) hm) _
theorem resplit (h : S.Raw q m C V o) (hq : 1 ≤ (q : ℝ)) (hm : 1 ≤ (m : ℝ))
    (U : S.X → Fan.Bin 1 → Cell)
    (hU : ∀ i b (p : Plane), p ∉ (S.Ix i).fan.inside b →
      splitZ m S.M * ‖p‖ ≤ (U i b).support p)
    (z : S.X → Fin n → Fan.Bin 1 → E → 𝓞 K)
    (sum : ∀ i j, ∑ b, z i j b = S.x i j)
    (holds : ∀ i j b, V.center.HoldsOn (S.Ux i ⊔ U i b : Cell) (z i j b))
    (width : ∀ i j b e, WidthLE (z i j b e) (Real.log m ^ C)) :
    ∃ S' : SeedBank K n E, S'.Valid q m C V o := by
  classical
  let c : Fan.Bin 1 := .mid 0
  have large (i : S.X) (b) (hb : b ≠ c) (p : Plane) :
      S.M ^ 10 * ‖p‖ ≤ (S.Ux i ⊔ U i b : Cell).support p := by
    by_cases hi : (S.Ix i).interior p
    · have hc : p ∈ (S.Ix i).fan.inside c := ClockSector.mem_inside_fan_mid.mpr hi
      have hZ := raw_le_split (show 1 ≤ S.M by linarith [h.M_lower]) hm
      apply (mul_le_mul_of_nonneg_right hZ (norm_nonneg p)).trans
      apply (hU i b p ?_).trans (Cell.support_mono le_sup_right p)
      exact fun h' ↦ hb (Fan.unique _ h' (Fan.inside_subset_cover _ _ hc))
    · exact (h.x_wall i p hi).trans (Cell.support_mono le_sup_left p)
  let S' : SeedBank K n E :=
    { S with
      x i j := z i j c
      Ux i := S.Ux i ⊔ U i c }
  refine ⟨S', { h with
    width_x i j := width i j c
    holds_x i j := holds i j c
    x_wall i p hp := ?_
    agree := ?_ }⟩
  · exact (hU i c p (hp <| ClockSector.mem_inside_fan_mid.mp ·)).trans
      (Cell.support_mono le_sup_right p)
  · intro k _ A t ht i j P hp
    have hd : ∑ b ∈ Finset.univ.erase c, z (S.key i) j b = S.x (S.key i) j - z (S.key i) j c := by
      rw [← sum]
      exact Finset.sum_erase_eq_sub (Finset.mem_univ _)
    have hw :
        S'.w i j - S'.x (S'.key i) j * S'.y i j =
        (S.w i j - S.x (S.key i) j * S.y i j) +
          ∑ b ∈ Finset.univ.erase c, z (S.key i) j b * S.y i j := by
      rw [← Finset.sum_mul, hd, sub_mul, ← add_sub_assoc, sub_add_cancel]
    rw [hw, map_add, map_sum]
    refine (h.agree t ht i j P hp).add (A.pass_sum (fun b hb ↦ ?_))
    exact pass_mul_y h hq (holds _ j b) (large _ b (Finset.mem_erase.mp hb).1) ht i j hp
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank
open Filter
theorem eventually_settings (C : ℕ) (threshold : ℝ) :
    ∀ᶠ m : ℕ in atTop,
      1 ≤ m ∧ 1 ≤ Real.log m ∧
      ∃ B : ℝ,
        1 ≤ B ∧ threshold ≤ B ∧
        ((m : ℝ) * (m : ℝ) ^ C) ^ 60 ≤ B ∧
        Real.log m ^ C ≤ B ∧
        Real.log m ^ C + 10000 * Real.log B ^ 2 ≤ Real.log m ^ (C + 5) ∧
        (m : ℝ) ^ C * (1 / B) ≤ 1 / (m : ℝ) ^ 100 := by
  have h1 : ∀ᶠ m : ℕ in atTop, 1 ≤ m := eventually_ge_atTop 1
  have h2 : ∀ᶠ m : ℕ in atTop, Real.exp 1 ≤ (m : ℝ) :=
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Real.exp 1)))
  have h3 : ∀ᶠ m : ℕ in atTop, max 1 threshold ≤ (m : ℝ) ^ 100 := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (max 1 threshold))] with m hm
    have hm1 : (1 : ℝ) ≤ m := le_trans (le_max_left _ _) hm
    exact le_trans hm (le_self_pow₀ hm1 (by norm_num))
  have h4 : ∀ᶠ m : ℕ in atTop, (Real.log (m : ℝ)) ^ C ≤ (m : ℝ) ^ 100 := by
    by_cases hC0 : C = 0
    · subst hC0
      filter_upwards [eventually_ge_atTop 1] with m hm
      simpa using one_le_pow₀ (show (1 : ℝ) ≤ m by exact_mod_cast hm)
    · have hCpos : 0 < C := Nat.pos_of_ne_zero hC0
      have hpow :=
        (isLittleO_log_rpow_atTop (show (0 : ℝ) < (100 : ℝ) / C by positivity)).pow hCpos
      have hev := tendsto_natCast_atTop_atTop.eventually (hpow.bound zero_lt_one)
      filter_upwards [hev, eventually_ge_atTop 1] with m hm hm1
      have hlog : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
      have hmpos : (0 : ℝ) ≤ m := by positivity
      have hr : ((m : ℝ) ^ ((100 : ℝ) / C)) ^ C = (m : ℝ) ^ 100 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hmpos,
          div_mul_cancel₀ _ (by positivity : (C : ℝ) ≠ 0),
          show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      simpa [Real.norm_of_nonneg (pow_nonneg hlog C),
        Real.norm_of_nonneg (pow_nonneg (Real.rpow_nonneg hmpos _) C), hr] using hm
  have h5 : ∀ᶠ m : ℕ in atTop,
      (10000 : ℝ) * (((160 + 60 * C : ℕ) : ℝ) * Real.log (m : ℝ)) ^ 2 + 1 ≤
        (Real.log (m : ℝ)) ^ 5 := by
    have hlim : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    let K : ℝ := 10000 * ((160 + 60 * C : ℕ) : ℝ) ^ 2 + 1
    filter_upwards [hlim.eventually (eventually_ge_atTop (max 2 K))] with m hm
    have hm2 : 2 ≤ Real.log (m : ℝ) := le_trans (le_max_left _ _) hm
    have hmK : K ≤ Real.log (m : ℝ) := le_trans (le_max_right _ _) hm
    have h1l : (1 : ℝ) ≤ Real.log (m : ℝ) ^ 2 := by nlinarith
    have h2l : (Real.log (m : ℝ)) ^ 2 * K ≤ (Real.log (m : ℝ)) ^ 5 := by
      have : (Real.log (m : ℝ)) ^ 2 * K ≤ (Real.log (m : ℝ)) ^ 2 * (Real.log (m : ℝ)) ^ 3 := by
        gcongr
        calc K ≤ Real.log (m : ℝ) := hmK
          _ ≤ Real.log (m : ℝ) ^ 3 := by nlinarith
      linarith [show (Real.log (m : ℝ)) ^ 2 * (Real.log (m : ℝ)) ^ 3 = (Real.log (m : ℝ)) ^ 5 by ring]
    dsimp only [K] at h2l
    nlinarith [sq_nonneg (Real.log (m : ℝ))]
  filter_upwards [h1, h2, h3, h4, h5] with m hm1 hm2 hm3 hm4 hm5
  have hlog1 : 1 ≤ Real.log (m : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hm2
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm_pos : (0 : ℝ) < m := by linarith
  let B : ℝ := (m : ℝ) ^ 100 * ((m : ℝ) * (m : ℝ) ^ C) ^ 60
  have hpow60 : (1 : ℝ) ≤ ((m : ℝ) * (m : ℝ) ^ C) ^ 60 := by
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le hm_ge1 (one_le_pow₀ hm_ge1))
  have hpow100 : (1 : ℝ) ≤ (m : ℝ) ^ 100 := one_le_pow₀ hm_ge1
  have hB_eq : B = (m : ℝ) ^ (160 + 60 * C) := by
    dsimp only [B]
    rw [mul_pow, ← pow_mul, ← pow_add, ← pow_add]
    congr 1; ring
  have hB_ge_m100 : (m : ℝ) ^ 100 ≤ B := le_mul_of_one_le_right (by positivity) hpow60
  have hB_ge_60 : ((m : ℝ) * (m : ℝ) ^ C) ^ 60 ≤ B := le_mul_of_one_le_left (by positivity) hpow100
  refine ⟨hm1, hlog1, B, le_trans hpow100 hB_ge_m100, le_trans (le_trans (le_max_right 1 threshold) hm3) hB_ge_m100,
    hB_ge_60, le_trans hm4 hB_ge_m100, ?_, ?_⟩
  · have hlogB : Real.log B = ((160 + 60 * C : ℕ) : ℝ) * Real.log (m : ℝ) := by
      rw [hB_eq, Real.log_pow]
    rw [hlogB]
    have hlogC : (1 : ℝ) ≤ Real.log (m : ℝ) ^ C := one_le_pow₀ hlog1
    have hpowC5 : Real.log (m : ℝ) ^ (C + 5) = Real.log (m : ℝ) ^ C * Real.log (m : ℝ) ^ 5 := pow_add _ _ _
    rw [hpowC5]
    nlinarith [sq_nonneg (((160 + 60 * C : ℕ) : ℝ) * Real.log (m : ℝ))]
  · have hBpos : 0 < B := by positivity
    rw [mul_one_div, div_le_div_iff₀ hBpos (by positivity), one_mul]
    have : (m : ℝ) ^ C * (m : ℝ) ^ 100 ≤ (m : ℝ) ^ 100 * ((m : ℝ) * (m : ℝ) ^ C) ^ 60 := by
      rw [mul_comm ((m : ℝ) ^ C)]
      gcongr
      calc (m : ℝ) ^ C ≤ (m : ℝ) * (m : ℝ) ^ C := le_mul_of_one_le_left (by positivity) hm_ge1
        _ ≤ ((m : ℝ) * (m : ℝ) ^ C) ^ 60 := le_self_pow₀ (one_le_mul_of_one_le_of_one_le hm_ge1 (one_le_pow₀ hm_ge1)) (by norm_num)
    exact this
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open Birth NumberField Primes
variable {K : Type} [Field K] [NumberField K] {n C : ℕ}
namespace SeedBank
theorem exists_split {S : State} {q m : ℕ}
    {o : Sig n S.E (𝓞 K)} {bank : SeedBank K n S.E}
    (h : bank.Raw q m C S.view o)
    (hq : 1 ≤ (q : ℝ)) (hm : 1 ≤ m) (hl : 1 ≤ Real.log m)
    {B : ℝ} (sp : Fan.Splitting K B) (hB : 1 ≤ B)
    (hz : ((m : ℝ) * (m : ℝ) ^ C) ^ 60 ≤ B) (hw : Real.log m ^ C ≤ B)
    (hc : Real.log m ^ C + 10000 * Real.log B ^ 2 ≤ Real.log m ^ (C + 5)) :
    ∃ (T : State) (f : Hom S T), Born f (n * ((m : ℝ) ^ C * (1 / B))) ∧
      ∃ b : SeedBank K n T.E, b.Valid q m (C + 5) T.view (fun i ↦ o i ∘ f) := by
  have hl0 : 0 ≤ Real.log m ^ C := pow_nonneg (by linarith) _
  choose U wall split using
    fun i : bank.X ↦ sp.split (bank.Ix i).fan (by simpa using hB)
  obtain ⟨T, f, hf, z, hsplit⟩ := Can.pi fun k : bank.X × Fin n ↦
    split k.1 S _ _ hl0 hw (h.width_x k.1 k.2) (h.holds_x k.1 k.2)
  specialize hsplit T (.id T)
  refine ⟨T, f, hf.mono ?_, ?_⟩
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    rw [mul_comm _ (n : ℝ), mul_assoc]
    have hb : 0 < B := by linarith
    gcongr
    exact_mod_cast h.card_X
  have hr : (bank.pull f).Raw q m (C + 5) T.view (fun i ↦ o i ∘ f) :=
    (h.mono hm hl (Nat.le_add_right ..)).pull f.map
  apply resplit hr hq (by exact_mod_cast hm) U _ (fun i j b e ↦ z e (i, j) b)
  · intro i j
    funext e
    rw [Finset.sum_apply]
    exact (hsplit (i, j)).1 e
  · exact fun i j ↦ (hsplit (i, j)).2.1
  · exact fun i j b e ↦ ((hsplit (i, j)).2.2 e b).mono hc
  · intro i b p hp
    apply le_trans _ (wall i b p hp)
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hz) (norm_nonneg _)
    change ((m : ℝ) * bank.M) ^ 60 ≤ _
    have : 0 ≤ bank.M := by linarith [h.M_lower]
    gcongr
    exact h.M_upper
end SeedBank
variable {Q : DigitPrime K} {sa : ScaleParams}
variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
theorem CanRawSeed.toCanSeed [FiniteRead]
    (h : CanRawSeed Q sa H J) (split : Fan.SplittingThm) :
    CanSeed Q sa H J := by
  obtain ⟨C, h⟩ := h
  obtain ⟨threshold, hsp⟩ := split K
  refine ⟨C + 5, ?_⟩
  filter_upwards [h, Scale.tendsto_m.eventually (SeedBank.eventually_settings C threshold)]
    with s hs hsettings
  obtain ⟨hm, hl, B, hB, hB', hz, hw, hc, herr⟩ := hsettings
  intro d hd F hF
  filter_upwards [hs d hd F hF] with n hn
  obtain ⟨E, _, _, V, o, ho⟩ := hn
  let S : State := ⟨E, V⟩
  obtain ⟨bank, hb⟩ := ho.bank
  have hq : 1 ≤ (Q.q : ℝ) := by exact_mod_cast Q.prime_q.one_lt.le
  obtain ⟨T, f, hf, bank', hb'⟩ := SeedBank.exists_split (S := S) hb hq hm hl
    (hsp B hB') hB hz hw hc
  have he : n * ((s.m : ℝ) ^ C * (1 / B)) + n * (C / d.R) ≤ n * (↑(C + 5 : ℕ) / d.R) := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc
      _ ≤ 1 / d.R + C / d.R := by
        gcongr
        exact herr.trans (one_div_le_one_div_of_le d.R_pos d.R_upper)
      _ ≤ _ := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ d.R_pos.le
        push_cast
        linarith only
  refine ⟨T.E, inferInstance, inferInstance, T.view, (fun i ↦ o i ∘ f), ?_⟩
  refine ⟨?_, ho.standalone.pull hf he, ?_, bank', hb'⟩
  · obtain ⟨b, hb⟩ := hf.nominal
    linarith only [he, ho.birth, (hb.interval H).2, (hb.interval J).1]
  · intro i e
    exact (ho.height i (f e)).mono (pow_le_pow_right₀ d.one_le_log_R (Nat.le_add_right ..))
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.API ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Probes (Depth)
public def DepthTransfer : Prop :=
  ∀ {q : ℕ} [Fact q.Prime] {p : Params q} {E : Type} {V : View Plane E} {n : ℕ}
    {s : Setup p V n (ZMod q)} {D : Depth q E} {o : Sig n E (ZMod q)},
    Pulse s o → D.Supports V → s.Seeded D →
      ∀ j, D.Has (D.ι ((o - s.b) j)) p.boostDep
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Power ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Probes (Depth)
variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ} {V : View Plane E} {s : Setup p V n (ZMod q)}
public structure Context (s : Setup p V n (ZMod q)) (D : Depth q E) : Prop where
  cell : ∀ {U : Cell} {x : Sig n E (ZMod q)}, Held V U x → Deep p (lift D x) U.support
  ready : ∀ {i h : ℕ} {x}, Derived s i h x → i ≤ p.k → h ≤ 4 * p.k → Ready p D i x
variable {i h : ℕ} {x y : Sig n E (ZMod q)} {U : Cell}
namespace Context
variable (t : Context s D)
include t
theorem permWall : PermWall p D s.ctrl := by
  intro j
  let z := fun a => permEntry (ZMod q) s.ctrl a j
  have hz : Held V p.S z := fun a =>
    s.hctrl.map fun π => if j = π.symm a then 1 else 0
  exact (t.cell hz).mono p.S_lower
theorem wall_off {b : p.Bin} (hx : Held V (U ⊔ s.walls.poly b) x) :
    High p (lift D x) (off b) :=
  (t.cell (hx.mono le_sup_right)).high fun P h => h.2.trans (s.walls.wall b P h.1)
private theorem slope_tight (l : Tangent p p.psi) (hx : Ready p D i x)
    (hw : Held V U x) {S : Set Plane}
    (h : ∀ {P : Plane}, p.eta ≤ P 0 → U.support P ≤ p.B ^ 4 → P ∈ S) :
    l.Tight i (l.rep D i x) S := by
  refine (hx.tighten l ?_).enlarge Set.inter_subset_right
  refine (t.cell hw).high fun P hp => le_of_not_ge fun hs => hp.2 (h ?_ hs)
  exact le_trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [p.B_ge])))
    (zone_one hx.pos hp.1)
theorem slope_up (l : Tangent p p.psi) (hx : Ready p D i x) (hw : Held V p.Kup x) :
    l.Tight i (l.rep D i x) (up p) :=
  t.slope_tight l hx hw fun h hs => (p.Kup_slope h hs).le
theorem slope_down (l : Tangent p p.psi) (hx : Ready p D i x) (hU : U = p.Kin ∨ U = p.Kdown)
    (hw : Held V U x) : l.Tight i (l.rep D i x) (down p) := by
  refine t.slope_tight l hx hw ?_
  rcases hU with rfl | rfl
  · exact fun h hs => (p.Kin_slope h hs).le
  · exact fun h hs => (p.Kdown_slope h hs).le
theorem upper (l : Tangent p p.psi) (hx : Ready p D i x) (hw : Held V p.Kup x) :
    l.Tight i (l.rep D i x) {P | 0 ≤ P 1} := by
  refine ((hx.tight l).inter (t.slope_up l hx hw)).enlarge ?_
  rintro P ⟨hz, hs⟩
  have := (le_div_iff₀ (zone_pos hx.pos hz)).mp
    (show 0 ≤ slope P from le_trans (by linarith [p.g_pos]) hs)
  rwa [zero_mul] at this
theorem lower (l : Tangent p p.psi) (hx : Ready p D i x) (hw : Held V p.Kdown x) :
    l.Tight i (l.rep D i x) {P | P 1 < 0} := by
  refine ((hx.tight l).inter (t.slope_down l hx (.inr rfl) hw)).enlarge ?_
  rintro P ⟨hz, hs⟩
  have hn : slope P < 0 := lt_of_le_of_lt hs (by linarith [p.g_pos])
  have := (div_lt_iff₀ (zone_pos hx.pos hz)).mp hn
  rwa [zero_mul] at this
theorem branch (l : Tangent p p.psi) (hik : i + 1 ≤ p.k) (hh : h + 1 ≤ 4 * p.k)
    (hU : U = p.Kin ∨ U = p.Kdown) {g : Branch p n E (ZMod q)}
    (hg : g.Valid V s.walls U x y) (dx : Derived s 1 h x) (dy : Derived s i h y) :
    l.Cong (i + 1) (l.rep D (i + 1) (g.out (i + 1))) (l.rep D 1 x * l.rep D i y) := by
  have hcom : p.Kcom ≤ U := by
    rcases hU with rfl | rfl
    · exact p.Kcom_le_Kin
    · exact p.Kcom_le_Kdown
  have rx := t.ready dx (by omega) (by omega)
  have ry := t.ready dy (by omega) (by omega)
  have rout := t.ready (hg.derived_out hcom dx dy) hik hh
  have rb b := t.ready (hg.derived_x hcom dx b) rx.le (by omega)
  have rc c := t.ready (hg.derived_y dy c) ry.le (by omega)
  have rw' b c w (hw : w ∈ retained (i + 1) b c) :=
    t.ready (hg.derived_w hcom dx dy (mem_retained.mp hw)) hik hh
  have mx : l.Cong 1 (l.rep D 1 x) (∑ b, l.rep D 1 (g.x b)) := by
    apply rx.cong
    rw [← hg.sum_x]
    exact Models.sum fun b _ => (rb b).models l
  have my : l.Cong i (l.rep D i y) (∑ c, l.rep D i (g.y c)) := by
    apply ry.cong
    rw [← hg.sum_y]
    exact Models.sum fun c _ => (rc c).models l
  refine (rout.cong (Models.sum fun b _ =>
    Models.sum fun c _ => Models.sum fun w hw => (rw' b c w hw).models l)).trans ?_
  have hm := mx.mul my
  rw [add_comm 1 i] at hm
  simp_rw [Finset.sum_mul, Finset.mul_sum] at hm
  refine (Cong.sum fun b _ => Cong.sum fun c _ => ?_).trans hm.symm
  exact multiply hik (rb b) (rc c)
    (t.wall_off (hg.held_x b)) (t.wall_off (hg.held_y c))
    (t.slope_down l (rb b) hU ((hg.held_x b).mono le_sup_left))
    (t.slope_up l (rc c) ((hg.held_y c).mono le_sup_left))
    (fun _ => mem_retained) (rw' b c)
    (fun w => t.wall_off (hg.held_w b c w)) (hg.sum_w b c)
variable {u a v : Sig n E (ZMod q)} {f : Fork p n E (ZMod q)}
theorem ready_u (hr : Run s u a i v) : Ready p D 1 u :=
  t.ready hr.derived_u p.k_pos (by have := p.k_pos; omega)
theorem ready_v (hr : Run s u a i v) (hik : i ≤ p.k) : Ready p D i v :=
  t.ready hr.derived hik (by omega)
theorem fork (l : Tangent p p.psi) (hr : Run s u a i v)
    (hf : f.Valid s a v) (hik : i + 1 ≤ p.k) :
    l.Cong (i + 1) (l.rep D (i + 1) (f.raw s.ctrl (i + 1))) (l.rep D 1 u * l.rep D i v) := by
  have dY : Derived s 1 (3 * i + 1) s.Y := Derived.input.mono (by omega)
  have dinv := hr.derived.perm s.hctrl_inv
  have da := hr.derived_a.mono (show 1 ≤ 3 * i + 1 by omega)
  have dv := hr.derived.mono (Nat.le_succ _)
  have rY := t.ready dY p.k_pos (by omega)
  have rb := t.ready s.derived_b p.k_pos (by omega)
  have ra := t.ready da p.k_pos (by omega)
  have rv := t.ready_v hr (by omega)
  have rinv := t.ready dinv rv.le (by omega)
  have df := hf.fst.derived_out p.Kcom_le_Kin dY dinv
  have rf := t.ready df hik (by omega)
  have rp := t.ready (df.perm s.hctrl) hik (by omega)
  have first : l.Cong (i + 1) (l.rep D (i + 1) (scramble s.ctrl (f.fst.out (i + 1))))
      (l.rep D 1 s.b * l.rep D i v) := by
    refine (rf.action l rp t.permWall).trans ?_
    have br := t.branch l hik (by omega) (.inl rfl) hf.fst dY dinv
    refine (br.action t.permWall).trans ?_
    rw [map_mul, add_comm i 1]
    refine (rY.action l rb t.permWall).symm.mul ?_
    simpa only [act_inv, RingEquiv.apply_symm_apply] using
      (rv.action l rinv t.permWall.inv).action t.permWall
  have rs := t.ready (hf.snd.derived_out p.Kcom_le_Kdown da dv) hik (by omega)
  have second := t.branch l hik (by omega) (.inr rfl) hf.snd da dv
  have rr := t.ready (hr.derived_raw hf) hik (by omega)
  refine (rr.cong ((rp.models l).sub (rs.models l))).trans ((first.sub second).trans ?_)
  rw [← sub_mul, add_comm i 1]
  refine Cong.mul ?_ (rv.tight l).reflCong
  apply Cong.symm
  apply (t.ready_u hr).cong
  rw [← show s.b - a = u by rw [← hr.initial.add_eq, add_sub_cancel_right]]
  exact (rb.models l).sub (ra.models l)
theorem gap {z : Sig n E (ZMod q)}
    (hz : Ready p D i z) (hx : Ready p D i x) (hy : Ready p D i y)
    (sp : Gap p V z x y) (h : l.Tight i (l.rep D i z) {P | 0 ≤ P 1}) :
    l.Cong i (l.rep D i x) (l.rep D i z) := by
  have hc : l.Cong i (l.rep D i y) (l.rep D i z - l.rep D i x) := by
    apply hy.cong
    rw [← show z - x = y by rw [← sp.add_eq, add_sub_cancel_left]]
    exact (hz.models l).sub (hx.models l)
  apply Cong.symm
  refine ⟨h.univ, ?_⟩
  exact ((hc.tight (t.lower l hy sp.held_down)).inter (h.sub (t.upper l hx sp.held_up))).enlarge
    (fun P hp => not_lt_of_ge (show 0 ≤ P 1 from hp.2) hp.1)
theorem step (l : Tangent p p.psi) (hr : Run s u a i v)
    (hf : f.Valid s a v) (hik : i + 1 ≤ p.k)
    (sp : Gap p V (f.raw s.ctrl (i + 1)) x y) :
    l.Cong (i + 1) (l.rep D (i + 1) x) (l.rep D 1 u * l.rep D i v) := by
  have dz := hr.derived_raw hf
  have rz := t.ready dz hik (by omega)
  have rx := t.ready (dz.gap sp) hik (by omega)
  have ry := t.ready (dz.gap_down sp) hik (by omega)
  have hf' := t.fork l hr hf hik
  refine (t.gap rz rx ry sp (hf'.symm.tight ?_)).trans hf'
  rw [add_comm i 1]
  exact (t.upper l (t.ready_u hr) hr.initial.held_up).mul
    (t.upper l (t.ready_v hr (by omega)) hr.held) fun P hp Q hq =>
      show 0 ≤ P 1 + Q 1 from add_nonneg hp hq
theorem run (l : Tangent p p.psi) (hr : Run s u a i v) (hik : i ≤ p.k) :
    l.Cong i (l.rep D i v) ((l.rep D 1 u) ^ i) := by
  induction hr with
  | start sp =>
    rw [pow_one]
    exact ((t.ready_u (.start sp)).tight l).reflCong
  | step prev hf sp ih =>
    refine (t.step l prev hf hik sp).trans ?_
    rw [pow_succ', Nat.add_comm _ 1]
    exact ((t.ready_u prev).tight l).reflCong.mul (ih (by omega))
theorem raw (l : Tangent p p.psi) (hr : Run s u a i v)
    (hf : f.Valid s a v) (hik : i + 1 ≤ p.k) :
    l.Cong (i + 1) (l.rep D (i + 1) (f.raw s.ctrl (i + 1))) ((l.rep D 1 u) ^ (i + 1)) := by
  refine (t.fork l hr hf hik).trans ?_
  rw [pow_succ', Nat.add_comm i 1]
  exact ((t.ready_u hr).tight l).reflCong.mul (t.run l hr (by omega))
theorem power (l : Tangent p p.psi) {o : Sig n E (ZMod q)} (ho : Pulse s o) :
    Ready p D p.k o ∧ ∃ u a, Gap p V s.b u a ∧ Ready p D 1 u ∧
      l.Cong p.k (l.rep D p.k o) ((l.rep D 1 u) ^ p.k) := by
  refine ⟨t.ready ho.derived le_rfl (by omega), ?_⟩
  rcases ho with ⟨_, ⟨u, a, _, hr, hf⟩, rfl⟩
  refine ⟨u, a, hr.initial, t.ready_u hr, ?_⟩
  have e := Nat.sub_add_cancel p.k_pos
  simpa only [e] using t.raw l hr hf e.le
end Context
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Boost ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Probes (Depth)
variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ} {V : View Plane E} {s : Setup p V n (ZMod q)}
variable {o u a : Sig n E (ZMod q)}
theorem Deep.pow_k {x : Vec D n} {f : Plane → ℝ} (hx : Deep p x f) :
    Deep p (x ^ p.k) (fun P => p.k * f ((p.k : ℝ)⁻¹ • P)) := by
  obtain ⟨j, hj⟩ := p.k_pow
  intro a
  simp only [hj, Pi.pow_apply, Nat.cast_pow]
  exact ((hx a).pow j).mono fun _ => (mul_left_comm ..).le
private theorem high_unit (l : Tangent p p.psi) (hu : Ready p D 1 u) :
    High p ((l.rem D 1 u) ^ p.k) l.contact := by
  refine (hu.rem_high l).pow_k.high fun _ hp => ?_
  rw [cap_on (contact_strip_unit hp)]
  exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast p.k_pos)
private theorem high_lower (l : Tangent p p.psi) (t : Context s D)
    (ha : Held V p.Kdown a) : High p (lift D a) l.contact := by
  refine (t.cell ha).high fun P hp => ?_
  have hz := contact_zone hp
  have h1 := zone_one p.k_pos hz
  refine le_trans ?_ (p.Kdown_lower (zone_pos p.k_pos hz)
    (le_trans (by linarith [p.g_pos]) hp.1.2.1))
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  calc p.B ^ 4 ≤ p.B ^ 10 := pow_le_pow_right₀ hB1 (by decide)
    _ ≤ p.B ^ 10 * P 0 := le_mul_of_one_le_right (by positivity) h1
variable [Fact q.Prime]
theorem pow_fix (p : Params q) (D : Depth q E) (u : Sig n E (ZMod q)) :
    (lift D u) ^ p.k = lift D u := by
  obtain ⟨j, hj⟩ := p.k_pow
  rw [← map_pow, hj]
  congr 1
  funext i e
  exact ZMod.pow_card_pow _
private theorem rem_pow :
    (l.rem D 1 u) ^ p.k = lift D u - (l.rep D 1 u) ^ p.k := by
  have hh (x y : Vec D n) : (x - y) ^ p.k = x ^ p.k - y ^ p.k := by
    obtain ⟨j, hj⟩ := p.k_pow
    rw [hj]
    funext i
    simp only [Pi.pow_apply, Pi.sub_apply]
    exact sub_pow_char_pow ..
  rw [rem, hh, pow_fix]
theorem Context.local_boost (t : Context s D) (l : Tangent p p.psi) (ho : Pulse s o) :
    Deep p (lift D (o - s.b)) (l.contact.indicator (goal p)) := by
  obtain ⟨ro, u, a, sp, ru, hc⟩ := t.power l ho
  have h :
      lift D (o - s.b) = (l.rep D p.k o - (l.rep D 1 u) ^ p.k) +
        (l.rem D p.k o - (l.rem D 1 u) ^ p.k - lift D a) := by
    rw [rem_pow, rem, ← sp.add_eq, map_sub, map_add]
    abel
  rw [h]
  apply Deep.add
  · refine (hc.err.sup Deep.bot).mono fun P => ?_
    by_cases hp : P ∈ l.contact
    · rw [Set.indicator_of_mem hp, ask_off (Set.notMem_empty _)]
      exact le_max_of_le_left (goal_bound hp)
    · rw [Set.indicator_of_notMem hp]
      exact le_max_right _ _
  · have hout : High p (l.rem D p.k o) l.contact :=
      (ro.rem_high l).restrict (contact_zone.trans zone_strip)
    refine ((hout.sub (high_unit l ru)).sub (high_lower l t sp.held_down)).mono fun P => ?_
    by_cases hp : P ∈ l.contact
    · rw [Set.indicator_of_mem hp, cap_on hp]
      exact goal_small hp
    · rw [Set.indicator_of_notMem hp]
      exact cap_nonneg
theorem Context.boost (t : Context s D) (ho : Pulse s o) (j : Fin n) :
    D.Has (D.ι ((o - s.b) j)) p.boostDep := by
  obtain ⟨S, hS⟩ := cover p
  refine Depth.cover_finset (fun l (_ : l ∈ S) => t.local_boost l ho j) fun P h => ?_
  have hp : P ∈ p.boostRegion := by
    by_contra hn
    rw [Params.boostDep, Set.indicator_of_notMem hn] at h
    exact lt_irrefl _ h
  obtain ⟨l, hl, hm⟩ := hS P hp
  refine ⟨l, hl, ?_⟩
  rw [Params.boostDep, Set.indicator_of_mem hp, Set.indicator_of_mem hm]
  simp only [goal, mul_assoc, le_refl]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Transfer ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Probes (Depth)
namespace Tangent
variable {q : ℕ} {p : Params q} {E : Type} {V : View Plane E} {D : Depth q E}
  {n : ℕ} {s : Setup p V n (ZMod q)}
private theorem cell_depth (hsup : D.Supports V) {U : Cell} {x : Sig n E (ZMod q)}
    (hx : Held V U x) : Deep p (lift D x) U.support :=
  fun j => (hsup (hx j)).mono fun P =>
    mul_le_of_le_one_left (U.support_nonneg P)
      (inv_le_one_of_one_le₀ (one_le_pow₀ (le_trans (by norm_num) p.B_ge)))
private theorem context (hsup : D.Supports V) (hseed : s.Seeded D) : Context s D := by
  refine ⟨fun hx => cell_depth hsup hx, ?_⟩
  intro i h x hx hi hh
  have hband : Deep p (lift D x) (fun P => p.seedDep i P / p.c) :=
    fun j => (hseed hx hi hh j).mono fun _ => (mul_div_cancel₀ _ p.c_pos.ne').le
  refine ⟨hx.pos, hi, _, (cell_depth hsup hx.held).sup hband, ?_, ?_⟩
  · intro P
    apply le_max_of_le_left
    rw [mul_max_of_nonneg _ _ p.W_pos.le, mul_zero]
    exact max_le (p.Kcom.support_nonneg P) (p.Kcom_lower P)
  · intro P hp
    apply le_max_of_le_right
    rw [Params.seedDep, if_pos ⟨hp.1, hp.2⟩, mul_assoc, mul_div_cancel_left₀ _ p.c_pos.ne']
end Tangent
theorem depthTransfer : DepthTransfer := by
  intro q hq p E V n s D o ho hsup hseed
  exact (Tangent.context hsup hseed).boost ho
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Flat
open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace Classical
namespace Cap
public abbrev μ := stdGaussian Plane
lemma integ (x : Plane) : Integrable (fun g => ⟪x, g⟫) μ :=
  IsGaussian.integrable_dual μ (InnerProductSpace.toDual ℝ _ x)
lemma marginal (x : Plane) :
    μ.map (fun g => ⟪x, g⟫) = gaussianReal 0 (‖x‖^2).toNNReal := by
  simpa only [LinearIsometryEquiv.norm_map, variance_dual_stdGaussian, integral_strongDual_stdGaussian] using!
    (IsGaussian.map_eq_gaussianReal (μ := stdGaussian Plane)
      (InnerProductSpace.toDual ℝ _ x))
lemma abs_projection (x : Plane) :
    √(2 * Real.pi) * (∫ g, |⟪x, g⟫| ∂μ) = 2 * ‖x‖ := by
  have h : μ.map (fun g => ⟪x, g⟫) = (gaussianReal 0 1).map (fun t => ‖x‖ * t) := by
    rw [marginal, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    exact Real.coe_toNNReal _ (by positivity)
  rw [← integral_map (φ := fun g => ⟪x, g⟫) (f := fun t => |t|) (by fun_prop) (by fun_prop), h,
    integral_map (by fun_prop) (by fun_prop)]
  simp only [abs_mul, abs_norm, integral_const_mul]
  rw [mul_left_comm, normalized_integral_abs_gaussianReal, mul_comm]
lemma projection_ae {x : Plane} (hx : x ≠ 0) : ∀ᵐ g ∂μ, ⟪x, g⟫ ≠ 0 := by
  have h : (‖x‖^2).toNNReal ≠ 0 := by positivity
  have := nullSingletonClass_gaussianReal (μ := 0) h
  refine (ae_map_iff (f := fun g => ⟪x, g⟫) (p := (· ≠ 0))
    (by fun_prop) (measurableSet_singleton _).compl).mp ?_
  rw [marginal, ae_iff]
  simp
variable {s : Finset Plane}
public def support (s : Finset Plane) (g : Plane) :=
  if h : s.Nonempty then s.sup' h (fun x => ⟪x, g⟫) else 0
lemma width_eq (s : Finset Plane) :
    width s = √(2 * Real.pi) * ∫ g, support s g ∂μ := by
  by_cases h : s.Nonempty
  · simp only [width, support, dif_pos h]
    exact congrArg (_ * ·) (integral_congr_ae (.of_forall fun g =>
      congrArg _ (funext (fun x => real_inner_comm ..))))
  · simp [width, support, h]
lemma support_one (x g : Plane) : support {x} g = ⟪x, g⟫ := by simp [support]
lemma ins (hs : s.Nonempty) (x g : Plane) :
    support (insert x s) g = max ⟪x, g⟫ (support s g) := by
  rw [support, dif_pos (Finset.insert_nonempty ..), Finset.sup'_insert hs,
    support, dif_pos hs]
lemma le_support {x : Plane} (hx : x ∈ s) (g : Plane) : ⟪x, g⟫ ≤ support s g := by
  rw [support, dif_pos ⟨x, hx⟩]
  exact Finset.le_sup' (fun x => ⟪x, g⟫) hx
lemma integrable (s : Finset Plane) : Integrable (support s) μ := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [show support ∅ = (fun _ => 0) from funext (fun _ => by simp [support])]
    exact integrable_zero ..
  induction hs using Finset.Nonempty.cons_induction with
  | singleton x => simp_rw [show support {x} = _ from funext (support_one x)]; exact integ x
  | cons x s h hs ih =>
    rw [Finset.cons_eq_insert, funext (ins hs x)]
    exact (integ x).sup ih
lemma range_three (a b c : ℝ) :
    max a (max b c) + max (-a) (max (-b) (-c)) =
      (|a-b|+|b-c|+|c-a|) / 2 := by
  grind [abs_eq_max_neg]
lemma width_triangle (a b c : Plane) :
    width {a, b, c} = perim3 a b c := by
  let s : Finset Plane := {a, b, c}
  have eq (g : Plane) : support s g + support s (-g) =
      (|⟪a-b, g⟫| + |⟪b-c, g⟫| + |⟪c-a, g⟫|) / 2 := by
    simp [s, ins (Finset.insert_nonempty ..), ins (Finset.singleton_nonempty _),
      support_one, inner_sub_left, range_three]
  have hμ : MeasurePreserving (fun g => -g) μ μ :=
    ⟨by fun_prop, stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩
  have hi := (integrable s).aestronglyMeasurable
  have hn : Integrable (fun g => support s (-g)) μ :=
    (hμ.integrable_comp hi).mpr (integrable s)
  have hm : (∫ g, support s (-g) ∂μ) = ∫ g, support s g ∂μ := by
    rw [← integral_map hμ.measurable.aemeasurable (f := support s)
      (by rwa [hμ.map_eq]), hμ.map_eq]
  have heq := integral_congr_ae (μ := μ) (.of_forall eq)
  have hab : Integrable (fun g => |⟪a-b, g⟫| + |⟪b-c, g⟫|) μ :=
    (integ _).abs.add (integ _).abs
  rw [integral_add (integrable _) hn, hm, integral_div,
    integral_add hab (integ _).abs,
    integral_add (integ _).abs (integ _).abs] at heq
  have hlin := congrArg (√(2 * Real.pi) * ·) heq
  change width s = _
  rw [width_eq, perim3, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  linarith only [hlin, abs_projection (a-b), abs_projection (b-c), abs_projection (c-a)]
lemma width_pair (a b : Plane) : width {a, b} = dist a b := by
  simpa [perim3, dist_comm b a] using width_triangle a b b
lemma far (hs : s.Nonempty) {ε : ℝ} (he : 0 < ε) :
    ∃ z : Plane, (∀ x ∈ s, ‖x‖ < ‖z‖) ∧
      width (insert (-z) (insert z s)) ≤ dist (-z) z + ε := by
  obtain ⟨u, hu⟩ := exists_ne (0 : Plane)
  let z (r : ℝ) := r • u
  let D (r : ℝ) (g : Plane) :=
    support (insert (-(z r)) (insert (z r) s)) g - support {-(z r), z r} g
  have hd (r : ℝ) (g : Plane) :
      D r g = max 0 (support s g - |r * ⟪u, g⟫|) := by
    unfold D
    rw [ins (Finset.insert_nonempty ..), ins hs, ins (Finset.singleton_nonempty _),
      support_one, inner_neg_left, real_inner_smul_left]
    grind [abs_eq_max_neg]
  have lim : Tendsto (fun r => ∫ g, D r g ∂μ) atTop (𝓝 0) := by
    rw [← show (∫ _g : Plane, (0:ℝ) ∂μ) = 0 from integral_zero ..]
    refine tendsto_integral_filter_of_dominated_convergence (fun g => |support s g|) ?_ ?_
      (integrable s).abs ?_
    · exact .of_forall (fun _ => ((integrable _).sub (integrable _)).aestronglyMeasurable)
    · refine .of_forall fun r => .of_forall fun g => ?_
      rw [hd, Real.norm_eq_abs, abs_of_nonneg (le_max_left ..)]
      exact max_le (abs_nonneg _) ((sub_le_self _ (abs_nonneg _)).trans (le_abs_self _))
    · filter_upwards [projection_ae hu] with g hg
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (support s g / |⟪u, g⟫|)] with r hr
      rw [hd, abs_mul, max_eq_left]
      exact sub_nonpos.mpr ((div_le_iff₀ (abs_pos.mpr hg)).mp (hr.trans (le_abs_self _)))
  have ev := lim.const_mul (√(2 * Real.pi))
  rw [mul_zero] at ev
  obtain ⟨r, hsmall, hr⟩ := ((ev.eventually (ge_mem_nhds he)).and
    (eventually_gt_atTop (s.sup' hs norm / ‖u‖))).exists
  refine ⟨z r, fun x hx => (Finset.le_sup' norm hx).trans_lt ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs]
    exact (div_lt_iff₀ (norm_pos_iff.mpr hu)).mp (hr.trans_le (le_abs_self _))
  rw [← width_pair, width_eq, width_eq, ← sub_le_iff_le_add', ← mul_sub,
    ← integral_sub (integrable _) (integrable _)]
  exact hsmall
public structure Frame (s : Finset Plane) where
  h : Plane → ℝ
  y : Plane → ℝ
  repr (g : Plane) : ∃ r q k : ℝ, ∀ v : Plane, ⟪v, g⟫ = r * h v + q * y v + k
  x : ℝ → Plane
  hx (t) : h (x t) = t
  yx (t) : y (x t) = 0
  start : ℝ
  contact : x start ∈ s
  above (v) : v ∈ s → 0 ≤ y v
  nearest (v) : v ∈ s → y v = 0 → h v ≤ start
public def orth (z : Plane) : Plane := !₂[-(z 1), z 0]
lemma projection (v g z : Plane) :
    ⟪v, g⟫ * ‖z‖^2 = ⟪z, g⟫ * ⟪v, z⟫ + ⟪orth z, g⟫ * ⟪v, orth z⟫ := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, orth, Fin.sum_univ_two, Real.inner_apply]
  simp
  ring
lemma frame {z : Plane} (hs : s.Nonempty) (hz : z ∉ s)
    (hm : ∀ v ∈ s, ‖v‖ ≤ ‖z‖) : ∃ k : Frame s, k.start < 0 ∧ k.x 0 = z := by
  let h (v : Plane) := ⟪v-z, z⟫
  let j (v : Plane) := ⟪v-z, orth z⟫
  have hn (v) (hv : v ∈ s) : h v < 0 := by
    have hne : v-z ≠ 0 := fun g => hz (sub_eq_zero.mp g ▸ hv)
    have hpos : 0 < ‖v-z‖^2 := by positivity
    unfold h
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    rw [norm_sub_sq_real] at hpos
    linarith only [hpos, pow_le_pow_left₀ (norm_nonneg v) (hm _ hv) 2]
  obtain ⟨u, hu, hslope⟩ := Finset.exists_min_image s (fun v => j v / -h v) hs
  let m := j u / -h u
  let y (v) := j v - m * (-h v)
  have hu0 : y u = 0 :=
    sub_eq_zero.mpr (div_mul_cancel₀ _ (neg_ne_zero.mpr (hn u hu).ne)).symm
  obtain ⟨a, ha, ha'⟩ := Finset.exists_max_image (s.filter (fun v => y v = 0)) h
    ⟨u, Finset.mem_filter.mpr ⟨hu, hu0⟩⟩
  obtain ⟨has, hya⟩ := Finset.mem_filter.mp ha
  have nz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr (by intro e; simpa [h, e] using hn a has)
  let x (t : ℝ) := (t / h a) • (a-z) + z
  have hx (t) : h (x t) = t := by
    unfold h x
    rw [add_sub_cancel_right, real_inner_smul_left]
    exact div_mul_cancel₀ _ (hn a has).ne
  have x0 : x 0 = z := by simp [x]
  refine ⟨⟨h, y, ?_, x, hx, ?_, h a, ?_, ?_, ?_⟩, hn a has, x0⟩
  · intro g
    refine ⟨(⟪z, g⟫ - m * ⟪orth z, g⟫) / ‖z‖^2, ⟪orth z, g⟫ / ‖z‖^2, ⟪z, g⟫, fun v => ?_⟩
    unfold y j h
    have e := projection (v-z) g z
    rw [inner_sub_left] at e
    field_simp
    linarith only [e]
  · intro t
    have eq : y (x t) = t / h a * y a := by
      unfold y j h x
      rw [add_sub_cancel_right, real_inner_smul_left, real_inner_smul_left]
      ring
    rw [eq, hya, mul_zero]
  · simpa [x, (hn a has).ne]
  · exact fun v hv => sub_nonneg.mpr ((le_div_iff₀ (neg_pos.mpr (hn _ hv))).mp (hslope _ hv))
  · exact fun v hv e => ha' v (Finset.mem_filter.mpr ⟨hv, e⟩)
namespace Frame
variable (k : Frame s)
public def slope (b : Plane) (t : ℝ) := (k.h b - t) / k.y b
public def win (b : Plane) : Set ℝ :=
  {t | ∀ c ∈ s, 0 < k.y c → 0 < k.y b ∧ k.slope c t ≤ k.slope b t}
lemma closed_win (b : Plane) : IsClosed (k.win b) := by
  unfold win
  simp only [Set.ofPred_forall]
  refine isClosed_iInter (fun c => isClosed_iInter (fun _ => isClosed_iInter (fun _ => ?_)))
  by_cases h : 0 < k.y b
  · simp only [h, true_and]
    unfold slope
    exact isClosed_le (by fun_prop) (by fun_prop)
  · simp [h]
lemma cover (t : ℝ) : ∃ b ∈ s, t ∈ k.win b := by
  by_cases h : (s.filter (fun b => 0 < k.y b)).Nonempty
  · obtain ⟨b, hb, hw⟩ := Finset.exists_max_image _ (fun b => k.slope b t) h
    obtain ⟨hs, hp⟩ := Finset.mem_filter.mp hb
    exact ⟨b, hs, fun c hc hg => ⟨hp, hw _ (Finset.mem_filter.mpr ⟨hc, hg⟩)⟩⟩
  · exact ⟨_, k.contact, fun c hc hg => (h ⟨c, Finset.mem_filter.mpr ⟨hc, hg⟩⟩).elim⟩
lemma max_diff {a b c m : ℝ} (hm : b ≤ m) (hc : a ≤ max c m)
    (h : a < c → b < c → m ≤ max a b) :
    max c m - max a m = max a (max b c) - max a b := by grind
lemma increment {t u : ℝ} (ht : k.start ≤ t) (hu : t < u)
    {b : Plane} (hb : b ∈ s) (htb : t ∈ k.win b) (hub : u ∈ k.win b) (g : Plane) :
    support (insert (k.x u) s) g - support (insert (k.x t) s) g =
      support {k.x t, b, k.x u} g - support {k.x t, b} g := by
  have hs : s.Nonempty := ⟨_, hb⟩
  obtain ⟨r, q, p, hg⟩ := k.repr g
  have he (z) : ⟪k.x z, g⟫ = r * z + p := by rw [hg, k.hx, k.yx, mul_zero, add_zero]
  simp only [ins hs, ins (Finset.insert_nonempty ..), ins (Finset.singleton_nonempty _),
    support_one]
  refine max_diff (le_support hb g) ?_ ?_
  · rcases le_total 0 r with hr|hr
    · rw [he, he]
      exact le_max_of_le_left (by gcongr)
    · refine le_max_of_le_right (le_trans ?_ (le_support k.contact g))
      rw [he, he]
      linarith only [mul_le_mul_of_nonpos_left ht hr]
  intro htu hbu
  have hr : 0 ≤ r := by
    rw [he, he] at htu
    by_contra! hr
    linarith only [htu, mul_le_mul_of_nonpos_left hu.le hr.le]
  rw [support, dif_pos hs]
  refine Finset.sup'_le _ _ (fun c hc => ?_)
  rcases (k.above c hc).eq_or_lt with hz|hp
  · refine le_max_of_le_left ?_
    rw [he, hg, ← hz]
    linarith only [mul_le_mul_of_nonneg_left ((k.nearest _ hc hz.symm).trans ht) hr]
  have hb' := (htb _ hc hp).1
  have proj {z : ℝ} (hz : z ∈ k.win b) :
      (⟪c, g⟫ - ⟪k.x z, g⟫) * k.y b ≤ (⟪b, g⟫ - ⟪k.x z, g⟫) * k.y c := by
    rw [he, hg, hg]
    linarith only [mul_le_mul_of_nonneg_left
      ((div_le_div_iff₀ hp hb').mp (hz _ hc hp).2) hr]
  rcases le_total ⟪b, g⟫ ⟪k.x t, g⟫ with h|h
  · refine le_max_of_le_left ((mul_le_mul_iff_left₀ hb').mp ?_)
    linarith only [proj htb, mul_le_mul_of_nonneg_right h hp.le]
  · refine le_max_of_le_right ((mul_le_mul_iff_left₀ hb').mp ?_)
    rcases le_total (k.y b) (k.y c) with h'|h'
    · linarith only [proj hub, mul_le_mul_of_nonpos_left h' (sub_nonpos.mpr hbu.le)]
    · linarith only [proj htb, mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr h)]
end Frame
public structure Step (s t : Finset Plane) (a b c : Plane) : Prop where
  left : a ∈ s
  right : b ∈ s
  fresh : c ∉ s
  ne : t.Nonempty
  sub : t ⊆ insert c s
  exact_gain : width t - width s = perim3 a b c - dist a b
public inductive Chain : Finset Plane → Finset Plane → ℕ → Prop where
  | refl (s n) : Chain s s n
  | cons {s t u a b c n} : Step s t a b c → Chain t u n → Chain s u (n + 1)
namespace Frame
variable (k : Frame s)
public def stage (t : ℝ) := insert (k.x t) s
lemma step {t u : ℝ} (ht : k.start ≤ t) (hu : t < u)
    {b : Plane} (hb : b ∈ s) (htb : t ∈ k.win b) (hub : u ∈ k.win b) :
    Step (k.stage t) (k.stage u) (k.x t) b (k.x u) where
  left := Finset.mem_insert_self ..
  right := Finset.mem_insert_of_mem hb
  fresh := by
    intro h
    rcases Finset.mem_insert.mp h with he|hm
    · exact hu.ne' (by simpa only [k.hx] using congrArg k.h he)
    · have hn := k.nearest _ hm (k.yx _)
      rw [k.hx] at hn
      exact hu.not_ge (hn.trans ht)
  ne := Finset.insert_nonempty ..
  sub := Finset.insert_subset_insert _ (Finset.subset_insert ..)
  exact_gain := by
    rw [← width_triangle, ← width_pair]
    simp only [width_eq, ← mul_sub, ← integral_sub (integrable _) (integrable _)]
    exact congrArg _ (integral_congr_ae (.of_forall (k.increment ht hu hb htb hub)))
lemma chain {t r : ℝ} (ht : k.start ≤ t) (hr : t ≤ r)
    {F : Finset Plane} (hf : F ⊆ s)
    (hc : ∀ z ∈ Set.Ioc t r, ∃ b ∈ F, z ∈ k.win b) :
    Chain (k.stage t) (k.stage r) F.card := by
  induction F using Finset.strongInductionOn generalizing t with
  | _ F ih =>
    rcases hr.eq_or_lt with rfl|hlt
    · exact .refl ..
    have hfreq : ∃ᶠ z in 𝓝[>] t, ∃ b : F, z ∈ k.win b :=
      (eventually_mem_set.mpr (Ioc_mem_nhdsGT hlt)).frequently.mono fun z hz => by
        obtain ⟨b, hb, hz⟩ := hc z hz
        exact ⟨⟨b, hb⟩, hz⟩
    obtain ⟨⟨b, hb⟩, hfreq'⟩ := frequently_exists.mp hfreq
    have htb : t ∈ k.win b :=
      (k.closed_win b).mem_of_frequently_of_tendsto (f := id) hfreq'
        (tendsto_id.mono_left nhdsWithin_le_nhds)
    obtain ⟨u, ⟨hu, hub⟩, hmax⟩ := (isCompact_Icc.inter_right (k.closed_win b)).exists_isGreatest
      ⟨t, ⟨le_rfl, hr⟩, htb⟩
    obtain ⟨z, hz, hzr⟩ := (hfreq'.and_eventually
      (eventually_mem_set.mpr (Ioc_mem_nhdsGT hlt))).exists
    have htu := hzr.1.trans_le (hmax ⟨⟨hzr.1.le, hzr.2⟩, hz⟩)
    rw [← Finset.card_erase_add_one hb]
    refine .cons (k.step ht htu (hf hb) htb hub)
      (ih _ (Finset.erase_ssubset hb) (ht.trans hu.1) hu.2
        ((Finset.erase_subset ..).trans hf) ?_)
    rintro y ⟨hy, hy'⟩
    obtain ⟨c, hc, hcy⟩ := hc y ⟨htu.trans hy, hy'⟩
    refine ⟨c, Finset.mem_erase.mpr ⟨?_, hc⟩, hcy⟩
    rintro rfl
    exact hy.not_ge (hmax ⟨⟨(htu.trans hy).le, hy'⟩, hcy⟩)
end Frame
theorem chain {z : Plane} (hs : s.Nonempty) (hm : ∀ v ∈ s, ‖v‖ ≤ ‖z‖) :
    Chain s (insert z s) s.card := by
  by_cases hz : z ∈ s
  · rw [Finset.insert_eq_of_mem hz]
    exact .refl ..
  obtain ⟨k, hk, e⟩ := frame hs hz hm
  simpa only [Frame.stage, Finset.insert_eq_of_mem k.contact, e] using
    k.chain le_rfl hk.le (F := s) (by rfl) (fun u _ => k.cover u)
end Cap
end OAI.NumberTheory.Transcendence.Tensor.Flat
end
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
public structure Lane (R L : Type) [CommRing R] where
  S : Sensors R L
  b : Box R
  w : L → b.W
  s : Plane
  d : ℝ
namespace Lane
variable (r : Lane R L)
variable (P : Pricing R K) (t : ℝ)
section
public abbrev Relevant :=
  {i : r.S.I // r.S.z i = (fun l => (r.w l : R)) ∧ (r.S.tent i).Small r.d}
public def catalyst (i : r.Relevant) := (r.S.tent i).catalyst r.s
theorem catalyst_neg (i : r.Relevant) : (r.catalyst i).profile 0 < 0 :=
  (r.S.tent i).catalyst_neg r.s
public def catalystPrice :=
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

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.ApertureMass ===
section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open MeasureTheory
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
lemma measurableSet_aperture : MeasurableSet aperture := by
  unfold aperture
  simp only [Set.ofPred_and]
  refine (measurableSet_lt ?_ ?_).inter
    ((measurableSet_le ?_ ?_).inter (measurableSet_le ?_ ?_)) <;> fun_prop
lemma apertureMass_pos : 0 < apertureMass := by
  have hc : Integrable (fun P : Plane => P 0) angular :=
    Continuous.integrable_angular (by fun_prop)
  unfold apertureMass
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hc.integrableOn]
  · let s := {P : Plane | 0 < P 0 ∧ 2 * P 0 < P 1 ∧ P 1 < 3 * P 0}
    have ho : IsOpen s := by
      simp only [s, Set.ofPred_and]
      refine (isOpen_lt ?_ ?_).inter ((isOpen_lt ?_ ?_).inter (isOpen_lt ?_ ?_)) <;> fun_prop
    let P : Plane := !₂[5 / 13, 12 / 13]
    have hP : P ∈ s := by norm_num [P, s]
    have hn : ‖P‖ = 1 := by
      have : ‖P‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        norm_num [P]
      nlinarith [norm_nonneg P]
    refine (angular_pos ho hP hn).trans_le (measure_mono ?_)
    exact fun _ h => ⟨h.1.ne', h.1, h.2.1.le, h.2.2.le⟩
  · filter_upwards [ae_restrict_mem measurableSet_aperture] with P hP
    exact hP.1.le
lemma mul_apertureMass_le (c : ℝ) {f : Plane → ℝ} (hf : Integrable f angular)
    (hn : ∀ P, 0 ≤ f P) (h : ∀ P ∈ aperture, c * P 0 ≤ f P) :
    c * apertureMass ≤ ∫ P, f P ∂angular := by
  have hc : Integrable (fun P : Plane => c * P 0) angular :=
    Continuous.integrable_angular (by fun_prop)
  rw [apertureMass, ← integral_const_mul]
  exact (setIntegral_mono_on hc.integrableOn hf.integrableOn measurableSet_aperture h).trans
    (setIntegral_le_integral hf (.of_forall hn))
private lemma horizontal_mass : ∫ x : Plane, max (x 0) 0 ∂angular = 1 := by
  simpa only [axis_inner, norm_axis] using integral_posPart_inner_angular axis
lemma ApertureProfile.integral_le_one {F : Plane → ℝ}
    (h : ApertureProfile F) (hF : Integrable F angular) :
    ∫ P, F P ∂angular ≤ 1 := by
  rw [← horizontal_mass]
  exact integral_mono hF (Continuous.integrable_angular (by fun_prop)) h.le
lemma apertureMass_le_one : apertureMass ≤ 1 := by
  calc
    apertureMass = 1 * apertureMass := (one_mul _).symm
    _ ≤ ∫ x : Plane, max (x 0) 0 ∂angular := by
      apply mul_apertureMass_le
      · exact Continuous.integrable_angular (by fun_prop)
      · exact fun _ => le_max_right ..
      · simp
    _ = 1 := horizontal_mass
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.LowBudget ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Low
open NumberField OAI.NumberTheory.Transcendence.Tensor MeasureTheory
variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {E : Type}
private def integrand (a : Low Q E) (P : Plane) : ℝ :=
  (1 + a.h) / a.s * (max (2 * a.v * P 0 - a.cell.support P) 0 / a.v)
private lemma budget_eq (a : Low Q E) : a.budget = ∫ P, integrand a P ∂angular := by
  rw [budget]
  unfold integrand
  rw [integral_const_mul, integral_div]
private lemma integrand_le (a : Low Q E) (P : Plane) {C : ℝ} (hC : 0 ≤ C)
    (ha : (1 + a.h) / a.s ≤ C) :
    integrand a P ≤ C * (2 * (P 0)⁺) := by
  refine mul_le_mul ha ?_ (div_nonneg (le_max_right ..) a.v_pos.le) hC
  rw [div_le_iff₀ a.v_pos, mul_right_comm _ _ a.v]
  exact max_le
    ((sub_le_self _ (a.cell.support_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_posPart _) (mul_nonneg zero_le_two a.v_pos.le)))
    (mul_nonneg (mul_nonneg zero_le_two a.v_pos.le) (posPart_nonneg _))
private lemma integrand_zero (a : Low Q E) (P : Plane)
    (h : 2 * a.v * ‖P‖ ≤ a.cell.support P) :
    integrand a P = 0 := by
  have hs : P 0 ≤ ‖P‖ := by simpa using real_inner_le_norm axis P
  have hs' := mul_le_mul_of_nonneg_left hs (mul_nonneg zero_le_two a.v_pos.le)
  rw [integrand, max_eq_right (sub_nonpos.mpr <| hs'.trans h), zero_div, mul_zero]
lemma sum_budget_le {ι : Type} [Fintype ι] (L : ι → Low Q E)
    {n : ℕ} {C : ℝ}
    (hwall : ∀ P : Plane, ∃ t : Finset ι, t.card ≤ n ∧
      ∀ i ∉ t, 2 * (L i).v * ‖P‖ ≤ (L i).cell.support P)
    (hC : 0 ≤ C)
    (hle : ∀ i, (1 + (L i).h) / (L i).s ≤ C) :
    ∑ i, (L i).budget ≤ n * (C * 2) := by
  have hsum (P : Plane) :
      ∑ i, integrand (L i) P ≤ n * (C * (2 * (P 0)⁺)) := by
    obtain ⟨t, ht, hw⟩ := hwall P
    rw [← Finset.sum_subset (Finset.subset_univ t)
      (fun i _ hi => integrand_zero _ P (hw i hi))]
    refine (Finset.sum_le_card_nsmul _ _ _
      (fun i _ => integrand_le (L i) P hC (hle i))).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht)
      (mul_nonneg hC (mul_nonneg zero_le_two <| posPart_nonneg _))
  have hi (i : ι) : Integrable (integrand (L i)) angular :=
    Continuous.integrable_angular (by unfold integrand; fun_prop)
  simp_rw [budget_eq]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  refine (integral_mono (integrable_finsetSum _ (fun i _ => hi i))
    (Continuous.integrable_angular (by fun_prop)) hsum).trans ?_
  have h : ∫ P : Plane, (P 0)⁺ ∂angular = 1 := by
    simpa [posPart_def] using integral_posPart_inner_angular axis
  rw [integral_const_mul, integral_const_mul, integral_const_mul, h, mul_one]
lemma budget_le (a : Low Q E) :
    a.budget ≤ (1 + a.h) / a.s * 2 := by
  have hc : 0 ≤ (1 + a.h) / a.s :=
    div_nonneg (add_nonneg zero_le_one a.h_nonneg) a.s_pos.le
  simpa using sum_budget_le (n := 1) (fun _ : Unit => a)
    (fun _ => ⟨Finset.univ, by simp⟩) hc (fun _ => le_rfl)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Low
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.Successor ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
open NumberField Primes Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
variable {sa : ScaleParams} {s : Scale Q.q sa}
variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
variable {D : ℕ} {d : Digit s} {r : ReadFrame}
private noncomputable def due (Q : DigitPrime K) (D : ℕ)
    {s : Scale Q.q sa} (d : Digit s) : ℝ :=
  apertureMass * log Q.q - d.τ * (D + log Q.q)
private lemma on_schedule (Q : DigitPrime K) (D : ℕ) {s : Scale Q.q sa} (d : Digit s) :
    quota Q s D (d.j + 1) + D / d.R ≤ quota Q s D d.j + due Q D d := by
  have hloss : D / d.R ≤ d.τ * D := by
    rw [div_eq_mul_inv, ← d.τ_sq, mul_comm d.τ]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_of_le_one d.τ_pos.le d.τ_le_one (by decide)
  have hcredit := mul_le_mul_of_nonneg_right (credit_step_τ d) (penalty_nonneg Q D)
  unfold penalty at hcredit
  unfold quota penalty due
  push_cast
  linear_combination hcredit + hloss
variable {E F : Type} {n : ℕ}
section read_step
variable [ReadKnowledge] [Finite E] [Nonempty E] [Finite F] [Nonempty F]
variable {W : View Plane F}
variable {o z : Fin n → F → 𝓞 K}
private lemma collect (hr : r.Good) (hs : Saturation Q J D d r.F W o)
    (V : View Plane E) (u : E → Fin n → ZMod Q.q) :
    n * due Q D d ≤
      J.readCost (V.prod W) (fun t => u t.1 + fun i => Q.res (o i t.2)) r.F := by
  have h := readCost_add_lower_bound J V W u (fun t i => Q.res (o i t)) r.F d.τ_pos.le d.τ_le_one
  rw [log_card_fin_fun, Nat.card_zmod] at h
  have hm : r.F.mass ≤ 1 := hr.aperture_profile.integral_le_one r.F.integrable
  have h₁ := le_trans hs h
  rw [div_eq_mul_inv, ← d.τ_sq] at h₁
  unfold due
  have := log_q_pos Q
  apply le_of_mul_le_mul_left _ d.τ_pos
  linear_combination h₁ + n * log Q.q * d.τ ^ 2 * hm
private lemma collect_layer (hr : r.Good) (hs : Saturation Q J D d r.F W o)
    (V : View Plane E) (w : Fin n → E → 𝓞 K) :
    J.readCost V (residue Q d.j w) r.F + n * due Q D d ≤
      J.readCost (V.prod W)
        (residue Q (d.j + 1) (fun i t => w i t.1 + Q.β d.j * o i t.2)) r.F := by
  let f := (Q.layer d.j).compLeft (Fin n)
  let g := (Q.trunc (Nat.le_succ d.j)).toAddMonoidHom.compLeft (Fin n)
  have hf : Function.Injective f := (Q.layer_injective _).comp_left
  have hg : Function.Surjective g := (Q.trunc_surjective (Nat.le_succ d.j)).comp_left
  have hex : Function.Exact f g := by
    intro x
    constructor
    · intro hx
      choose a ha using fun i => (Q.layer_exact d.j (x i)).mp (congrFun hx i)
      exact ⟨a, funext ha⟩
    · rintro ⟨a, rfl⟩
      exact funext fun i => (Q.layer_exact d.j).apply_apply_eq_zero (a i)
  let x := residue Q (d.j + 1) w
  let y t i := Q.res (o i t)
  have shallow : residue Q d.j w = g ∘ x :=
    funext fun _ => funext fun _ => (Q.trunc_red (Nat.le_succ d.j) _).symm
  have deep : residue Q (d.j + 1) (fun i (t : E × F) => w i t.1 + Q.β d.j * o i t.2) =
      fun t => x t.1 + f (y t.2) := by
    funext t i
    rw [residue, map_add, ← Q.layer_res]
    rfl
  rw [shallow, deep]
  obtain ⟨u, hu⟩ := exists_carry_readCost_le hf hg hex V W x y r.shares J
  exact le_trans (add_le_add le_rfl (collect hr hs _ u)) hu
private lemma read_step (hr : r.Good) (hs : Saturation Q J D d r.F W o)
    (hp : ∀ i, W.Knows Q.q (fun t => Q.red s.N (z i t - Q.β d.j * o i t)) r.F)
    (V : View Plane E) (w : Fin n → E → 𝓞 K) :
    J.readCost V (residue Q d.j w) r.F + n * due Q D d ≤
      J.readCost (V.prod W)
        (residue Q (d.j + 1) (fun i t => w i t.1 + z i t.2)) r.F := by
  refine (collect_layer hr hs V w).trans (J.readCost_eq_of_sub_valid ?_).ge
  apply View.Knows.valid (q := Q.q)
  apply View.Knows.pi
  intro i
  have hi := (hp i).map (Q.trunc (show d.j + 1 ≤ s.N from d.lt)).toAddMonoidHom
  have hprod : W.comap Prod.snd ≤ (V.prod W).center :=
    le_sup_right.trans le_sup_left
  apply (hi.comap_of_le _ hprod).congr
  intro t
  simp only [Function.comp_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
    Q.trunc_red, Pi.sub_apply, residue, ← map_sub, add_sub_add_left_eq_sub]
end read_step
section sum
variable {ι κ : Type} [Fintype ι] [Fintype κ]
private lemma charge_sum (a : ι → Low Q E) (b : κ → Low Q E) :
    charge (Sum.elim a b) = charge a + charge b :=
  Fintype.sum_sum_type _
variable {a : ι → Low Q E} {b : κ → Low Q E}
private lemma low_sum {V : View Plane E} {M B M' B' : ℝ}
    (ha : LowOK V n a M B) (hb : LowOK V n b M' B')
    (hB : 0 ≤ B) (hB' : 0 ≤ B') :
    LowOK V n (Sum.elim a b) (M + M') (B + B') := by
  have ha' := ha.mono le_rfl (le_add_of_nonneg_right hB')
  have hb' := hb.mono le_rfl (le_add_of_nonneg_left hB)
  exact {
    holds := Sum.forall.mpr ⟨ha.holds, hb.holds⟩
    budget := by rw [Fintype.sum_sum_type, mul_add]; exact add_le_add ha.budget hb.budget
    card := by rw [Fintype.card_sum, Nat.cast_add, mul_add]; exact add_le_add ha.card hb.card
    v_le := Sum.forall.mpr ⟨ha'.v_le, hb'.v_le⟩
    inv_s_le := Sum.forall.mpr ⟨ha'.inv_s_le, hb'.inv_s_le⟩
    card_S_le := Sum.forall.mpr ⟨ha'.card_S_le, hb'.card_S_le⟩
  }
end sum
lemma Attainable.step [ReadKnowledge]
    [Finite F] [Nonempty F] {W : View Plane F}
    {κ : Type} [Fintype κ] {b : κ → Low Q F} {o z : Fin n → F → 𝓞 K}
    (reach : Attainable Q s H J D r n d.j)
    (fit : Fits Q D s) (hr : r.Good)
    (digit : FullDigit Q H J D d r.F W b o z) :
    Attainable Q s H J D r n (d.j + 1) := by
  obtain ⟨E, _, _, ι, _, V, a, y, w, prog⟩ := reach
  let lows : ι ⊕ κ → Low Q (E × F) :=
    Sum.elim (fun i => (a i).comap Prod.fst) (fun j => (b j).comap Prod.snd)
  have hfst : V.comap Prod.fst ≤ (V.prod W).center := le_sup_left.trans le_sup_left
  have hsnd : W.comap Prod.snd ≤ (V.prod W).center := le_sup_right.trans le_sup_left
  refine ⟨E × F, inferInstance, inferInstance, ι ⊕ κ, inferInstance,
    V.prod W, lows, fun i => y i ∘ Prod.fst, fun i t => w i t.1 + z i t.2, {
      low := ?_
      has i u hu := fun _ _ h => prog.has i u hu h.1
      output i t := prog.output i t.1
      width i t := (prog.width i t.1).add_of_le (digit.height i t.2) (fit.step d)
      tag := ?_
      price := ?_
    }⟩
  · rw [Nat.cast_add, Nat.cast_one, add_mul, add_mul, one_mul, one_mul]
    exact low_sum (prog.low.pull hfst) (digit.low.pull hsnd) (by positivity) (by positivity)
  ·
    intro k _ A t ht i P hP hs
    change A.Pass _ (t.eval (w i ∘ Prod.fst + z i ∘ Prod.snd - _)) _
    rw [add_sub_right_comm, map_add]
    apply SpectralAlgebra.Pass.add
    · exact prog.tag (t.project _) (ht.project_of_mem hfst fun j => ⟨.inl j, rfl⟩) i P hP hs
    · exact digit.tag (t.project _) (ht.project_of_mem hsnd fun j => ⟨.inr j, rfl⟩) i P hP hs
  ·
    have hp :
        (V.prod W).withFinal lows (fun i => y i ∘ Prod.fst) =
        (V.withFinal a y).prod (W.withLows b) := by
      apply View.ext; intro _ _ _
      constructor
      · rintro ⟨⟨⟨hv, hw⟩, hab⟩, hy⟩
        exact ⟨⟨⟨hv, fun i => hab (.inl i)⟩, hy⟩, hw, fun j => hab (.inr j)⟩
      · rintro ⟨⟨⟨hv, ha⟩, hy⟩, hw, hb⟩
        exact ⟨⟨⟨hv, hw⟩, Sum.forall.mpr ⟨ha, hb⟩⟩, hy⟩
    rw [hp, J.center_prod, H.center_prod]
    unfold lows
    rw [charge_sum, charge_comap, charge_comap]
    have hrw := read_step hr digit.standalone digit.peel (V.withFinal a y) w
    linear_combination prog.price + digit.birth + hrw + (n : ℝ) * on_schedule Q D d
end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Wire ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
open OAI.NumberTheory.Transcendence.Tensor
variable {K L X I : Type} [Field K] {v : AbsoluteValue K ℝ} (p : PlanePrice v)
    (a : Graded K L X I) (x : X) (i : I)
private noncomputable def diag : ℕ →+ Deg X I :=
  (Finsupp.singleAddHom x).prod (Finsupp.singleAddHom i)
private theorem diag_fst (k : ℕ) : (diag x i k).1 x = k := Finsupp.single_eq_same
private theorem diag_snd (k : ℕ) : (diag x i k).2 i = k := Finsupp.single_eq_same
variable [Subsingleton X] [Subsingleton I] [Subsingleton L] [Nonempty L]
    (hcoeff : ∀ l d, a.coeff l d = if d.1 x = d.2 i then 1 else 0)
include hcoeff
omit [Subsingleton L] [Nonempty L] in
private theorem on_diag {n : ℕ} {d : Deg X I} {z}
    (h : a.sector n d z ≠ 0) :
    (∀ j, diag x i ((z.2 j).1 x) = z.2 j) ∧
    diag x i (∑ j, (z.2 j).1 x) = d := by
  have hd (j) : diag x i ((z.2 j).1 x) = z.2 j := by
    have ne := Finset.prod_ne_zero_iff.mp h _ (Finset.mem_univ j)
    rw [hcoeff] at ne
    refine Prod.ext (Finsupp.ext (fun y => ?_)) (Finsupp.ext (fun l => ?_))
    · rw [Subsingleton.elim y x, diag_fst]
    · rw [Subsingleton.elim l i, diag_snd]
      exact by_contra fun h => ne (if_neg h)
  exact ⟨hd, by simp [map_sum, hd]⟩
private theorem cost_wire {n : ℕ} (hn : 0 < n) (k : ℕ) :
    a.cost p n (diag x i k) = ↑(‖a.tap i - a.row x‖ * Real.log (Nat.card (Word n k))) := by
  classical
  let F (u : Word n k) : (Fin n → L) × Word n (diag x i k) :=
    (fun _ => Classical.ofNonempty, ⟨fun j => diag x i (u j), by rw [← map_sum, u.sum_eq]⟩)
  have fx (u) (j) : ((F u).2 j).1 x = u j := diag_fst x i _
  have fi (u) (j) : ((F u).2 j).2 i = u j := diag_snd x i _
  have inj : Function.Injective F :=
    fun u w h => Word.ext (fun j => by rw [← fx u, ← fx w, h])
  have he : a.sector n (diag x i k) = View.push F 1 := by
    funext z
    by_cases hr : z ∈ Set.range F
    · obtain ⟨u, rfl⟩ := hr
      rw [View.push_injective _ inj]
      simp [sector, hcoeff, fx, fi]
    · rw [View.push_of_notMem _ _ hr]
      by_contra hz
      obtain ⟨hd, ht⟩ := on_diag a x i hcoeff hz
      have hk : ∑ j, (z.2 j).1 x = k := by rw [← diag_fst x i (∑ j, (z.2 j).1 x), ht, diag_fst]
      exact hr ⟨⟨_, hk⟩, Prod.ext (Subsingleton.elim ..) (Word.ext hd)⟩
  have hv : (a.sectorView n (diag x i k)).comap F = View.copies {a.tap i, a.row x} id := by
    apply View.ext; intro s u w
    rw [View.rel_copies, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h hmem
      apply Word.ext
      intro j
      rcases hmem with ht | hr
      · exact (fi _ _).symm.trans (((h.2 j).2 i ht).trans (fi _ _))
      · exact (fx _ _).symm.trans (((h.2 j).1 x hr).trans (fx _ _))
    · intro h
      change (_ → u = w) at h
      refine ⟨fun _ => View.refl .., fun _ => ⟨fun y he => ?_, fun l he => ?_⟩⟩
      · rw [Subsingleton.elim y x] at he
        rw [h (.inr he)]
      · rw [Subsingleton.elim l i] at he
        rw [h (.inl he)]
  have : Nonempty (Word n k) := (Nat.card_pos_iff.mp (Word.card_pos hn k)).1
  rw [cost, he, ← p.cost_comap, hv, p.cost_copies (by simp), Flat.Cap.width_pair, dist_eq_norm]
theorem pressure_wire {b : ℝ} (hb : b < 0)
    (hscore : ∀ d : Deg X I, d.1 x = d.2 i → a.score d = b * d.1 x) :
    a.pressure p =
      (‖a.tap i - a.row x‖ * Real.log (1 / (1 - Real.exp (b / ‖a.tap i - a.row x‖))) : ℝ) := by
  let r := ‖a.tap i - a.row x‖
  have hr : 0 ≤ r := norm_nonneg _
  have rate_eq {n : ℕ} (hn : 0 < n) (k : ℕ) :
      a.rate p n (diag x i k) = (r * Real.log (Nat.card (Word n k)) + b * k) / n := by
    rw [rate, cost_wire p a x i hcoeff hn, WithBot.unbotD_coe,
      hscore _ (by rw [diag_fst, diag_snd]), diag_fst]
  apply le_antisymm
  · refine pressure_le _ (fun n hn d hs => ?_)
    obtain ⟨z, hz⟩ := Function.ne_iff.mp hs
    rw [← (on_diag a x i hcoeff hz).2, rate_eq hn]
    exact EReal.coe_le_coe ((Word.wire_le_iff hr hb).mp le_rfl n hn _)
  · by_contra! h
    obtain ⟨z, hz, hz'⟩ := EReal.exists_between_coe_real h
    refine hz'.not_ge (EReal.coe_le_coe ((Word.wire_le_iff hr hb).mpr (fun n hn k => ?_)))
    rw [← rate_eq hn, ← EReal.coe_le_coe_iff]
    refine (a.rate_le_pressure p hn ?_).trans hz.le
    rw [ne_eq, ← a.cost_eq_bot p, cost_wire p a x i hcoeff hn]
    exact WithBot.coe_ne_bot
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Width ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Cell
open OAI.NumberTheory.Transcendence.Tensor MeasureTheory Filter
open scoped Real Classical RealInnerProductSpace
variable (K L : Cell)
lemma width_eq_angular : K.width = ∫ P, K.support P ∂angular := by
  rw [width, OAI.NumberTheory.ExtendedRiemannHypothesis.width_eq_angular K.vertices_nonempty]
  simp_rw [support_eq]
lemma width_of_convexHull (s : Finset Plane) (h : convexHull ℝ (s : Set Plane) = K) :
    K.width = Flat.width s := by
  have hs : s.Nonempty := by
    rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ), h]
    exact K.nonempty
  rw [width_eq_angular, OAI.NumberTheory.ExtendedRiemannHypothesis.width_eq_angular hs]
  simp_rw [support_of_convexHull _ s hs h]
lemma width_hull (s : Finset Plane) : (hull s).width = Flat.width (insert 0 s) :=
  width_of_convexHull _ _ (by rw [coe_hull, Finset.coe_insert])
lemma width_hull_of_zero_mem {s : Finset Plane} (hs : 0 ∈ s) :
    (hull s).width = Flat.width s := by
  rw [width_hull, Finset.insert_eq_of_mem hs]
lemma integrable_support : Integrable K.support angular :=
  K.support.continuous.integrable_angular
@[simp] lemma width_zero : width 0 = 0 := by simp [width_eq_angular]
lemma width_mono : Monotone width := by
  intro K L h
  simp only [width_eq_angular]
  exact integral_mono K.integrable_support L.integrable_support (support_mono h)
lemma width_nonneg : 0 ≤ K.width := width_zero ▸ width_mono K.zero_le
@[simp] lemma width_add : (K + L).width = K.width + L.width := by
  simp only [width_eq_angular, support_add, PL.add_apply]
  exact integral_add K.integrable_support L.integrable_support
lemma width_smul {a : ℝ} (ha : 0 ≤ a) : (a • K).width = a * K.width := by
  simp only [width_eq_angular, support_smul _ ha, PL.smul_apply, integral_const_mul]
lemma width_sup_le : (K ⊔ L).width ≤ K.width + L.width := by
  rw [← width_add]
  exact width_mono (sup_le (le_add_of_nonneg_right L.zero_le) (le_add_of_nonneg_left K.zero_le))
@[simp] lemma width_seg (x : Plane) : (seg x).width = ‖x‖ := by
  simp only [width_eq_angular, support_seg]
  exact integral_posPart_inner_angular x
lemma radius_le_width : K.radius ≤ K.width :=
  K.radius_le.mpr fun x hx => by
    rw [← width_seg]
    exact width_mono (seg_le.mpr hx)
lemma width_le : K.width ≤ π * K.radius := by
  rw [width_eq_angular]
  calc
    _ ≤ ∫ _P : Plane, K.radius ∂angular := by
      refine integral_mono_ae K.integrable_support (integrable_const _) ?_
      filter_upwards [ae_norm_angular] with P hP
      simpa [hP] using K.support_le_radius P
    _ = _ := by simp [angular_real_univ]
lemma width_sup_sub :
    (K ⊔ L).width - K.width = ∫ P, max (L.support P - K.support P) 0 ∂angular := by
  rw [width_eq_angular, width_eq_angular,
    ← integral_sub (integrable_support _) K.integrable_support]
  congr 1
  funext P
  rw [support_sup, PL.sup_apply, ← max_sub_sub_right, sub_self, max_comm]
lemma width_sup_seg_sub (x : Plane) :
    (K ⊔ seg x).width - K.width = ∫ P, max (⟪x, P⟫ - K.support P) 0 ∂angular := by
  rw [width_sup_sub]
  congr 1
  funext P
  rw [support_seg, ← max_sub_sub_right, max_assoc,
    max_eq_right (sub_nonpos.mpr (K.support_nonneg_apply _))]
end Cell
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.Charge ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Low
variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {E : Type}
lemma charge_eq (a : Low Q E) :
    a.charge = Real.log Q.q * ((a.cell ⊔ Cell.seg a.dest).width - a.cell.width) := by
  rw [Cell.width_sup_seg_sub]
  simp only [charge, dest, real_inner_smul_left, axis_inner]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Low
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Result ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
open NumberField Filter OAI.NumberTheory.Transcendence.Tensor Primes
open scoped Classical
namespace Bits.Build
private lemma lowOK {X Bit K E : Type} [Fintype X] [Fintype Bit] [Field K] [NumberField K]
    {Q : DigitPrime K} {V : View Plane E} {p : Params} {C u n : ℕ}
    (hu : p.B ^ 500 ≤ u) (hu' : u ≤ p.m)
    (hM : p.M ≤ (p.m : ℝ) ^ C)
    (hX : Fintype.card X ≤ p.m ^ C) (hBit : Fintype.card Bit ≤ p.B ^ 3)
    {U : X → Cell}
    (hwall : ∀ P : Plane, ∃ t : Finset X, t.card ≤ 2 ∧
      ∀ a ∉ t, p.Z * ‖P‖ ≤ (U a).support P)
    (L : Idx X n Bit p → Low Q E)
    (hh : ∀ k, (L k).h ≤ (p.B : ℝ) ^ 403)
    (hv : ∀ k, (L k).v = p.V)
    (hc : ∀ k, (L k).cell = U k.1)
    (hs : ∀ k, (L k).s⁻¹ ≤ p.m * (p.B : ℝ) ^ 3 * u)
    (hS : ∀ k, (L k).S.card = 1)
    (hholds : ∀ k, V.center.HoldsOn (L k).cell (L k).x) :
    LowOK V n L (p.m * (u : ℝ) ^ 10) ((p.m : ℝ) ^ (100 * (C + 1))) where
  holds := hholds
  budget := by
    have hq : (1000000 : ℝ) ≤ p.q := by exact_mod_cast p.q_lower
    have hB0 : 0 < p.B := lt_of_lt_of_le (by decide) (p.q_lower.trans p.B_lower)
    have hB : (1000000 : ℝ) ≤ p.B := by exact_mod_cast p.q_lower.trans p.B_lower
    have hm_nat : 1 ≤ p.m := (pow_pos hB0 500).trans_le p.m_lower
    have hm : (1 : ℝ) ≤ p.m := by exact_mod_cast hm_nat
    have hM1 : (1000000 : ℝ) ≤ p.M := by linarith [p.M_lower]
    have hz : 2 * p.V ≤ p.Z := by
      unfold Params.V Params.Z
      have hmM : (2 : ℝ) ≤ p.m * p.M := by nlinarith
      calc 2 * ((p.m : ℝ) * p.M) ^ 40
          ≤ ((p.m : ℝ) * p.M) ^ 20 * ((p.m : ℝ) * p.M) ^ 40 :=
            mul_le_mul_of_nonneg_right (hmM.trans (le_self_pow₀ (by linarith) (by decide))) (by positivity)
        _ = ((p.m : ℝ) * p.M) ^ 60 := by ring
    have bound (j) : ∑ a, (L (a, j)).budget ≤ (2 : ℕ) * ((p.m * (u : ℝ) ^ 2) * 2) := by
      refine Low.sum_budget_le _ ?_ (by positivity) (fun a => ?_)
      · intro P
        obtain ⟨t, ht, hw⟩ := hwall P
        refine ⟨t, ht, fun a ha => ?_⟩
        rw [hv, hc]
        exact (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans (hw a ha)
      · have hhu : (1 + (p.B : ℝ) ^ 403) * (p.B : ℝ) ^ 3 ≤ u := by
          have h1 : (1 : ℝ) ≤ (p.B : ℝ) ^ 403 := one_le_pow₀ (by linarith)
          have h2 : (1 + (p.B : ℝ) ^ 403) * (p.B : ℝ) ^ 3 ≤ (p.B : ℝ) ^ 407 := by
            calc (1 + (p.B : ℝ) ^ 403) * (p.B : ℝ) ^ 3
                ≤ (p.B * (p.B : ℝ) ^ 403) * (p.B : ℝ) ^ 3 :=
                  mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
              _ = (p.B : ℝ) ^ 407 := by ring
          have hu' : (p.B : ℝ) ^ 500 ≤ u := by exact_mod_cast hu
          exact h2.trans ((pow_le_pow_right₀ (by linarith) (by decide)).trans hu')
        rw [div_eq_mul_inv]
        calc (1 + (L (a, j)).h) * (L (a, j)).s⁻¹
            ≤ (1 + (p.B : ℝ) ^ 403) * (p.m * (p.B : ℝ) ^ 3 * u) :=
              mul_le_mul (by linarith [hh (a, j)]) (hs (a, j))
                (inv_nonneg.mpr (L (a, j)).s_pos.le) (by positivity)
          _ = p.m * ((1 + (p.B : ℝ) ^ 403) * (p.B : ℝ) ^ 3) * u := by ring
          _ ≤ p.m * u * u := by gcongr
          _ = p.m * (u : ℝ) ^ 2 := by ring
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine (Finset.sum_le_sum (fun j _ => bound j)).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_prod, Fintype.card_fin]
    have h4 : 4 * (Fintype.card Bit : ℝ) * p.B ≤ (u : ℝ) ^ 8 := by
      have hBitR : (Fintype.card Bit : ℝ) ≤ (p.B : ℝ) ^ 3 := by exact_mod_cast hBit
      have huR : (p.B : ℝ) ^ 500 ≤ u := by exact_mod_cast hu
      have hu1 : (1 : ℝ) ≤ u := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ p.B)).trans huR
      calc 4 * (Fintype.card Bit : ℝ) * p.B
          ≤ p.B * (p.B : ℝ) ^ 3 * p.B := by gcongr; linarith
        _ = (p.B : ℝ) ^ 5 := by ring
        _ ≤ (p.B : ℝ) ^ 500 := pow_le_pow_right₀ (by linarith) (by decide)
        _ ≤ u := huR
        _ ≤ (u : ℝ) ^ 8 := le_self_pow₀ hu1 (by decide)
    calc ((n * (Fintype.card Bit * p.B) : ℕ) : ℝ) * ((2 : ℕ) * (p.m * (u : ℝ) ^ 2 * 2))
        = (n : ℝ) * p.m * (u : ℝ) ^ 2 * (4 * (Fintype.card Bit : ℝ) * p.B) := by push_cast; ring
      _ ≤ (n : ℝ) * p.m * (u : ℝ) ^ 2 * (u : ℝ) ^ 8 := by gcongr
      _ = (n : ℝ) * (p.m * (u : ℝ) ^ 10) := by ring
  card := by
    simp only [Idx, Fintype.card_prod, Fintype.card_fin]
    have hB0 : 0 < p.B := lt_of_lt_of_le (by decide) (p.q_lower.trans p.B_lower)
    have hB1 : 1 ≤ p.B := hB0
    have hm1 : 1 ≤ p.m := (pow_pos hB0 500).trans_le p.m_lower
    have hnat : Fintype.card X * (n * (Fintype.card Bit * p.B)) ≤
        n * p.m ^ (100 * (C + 1)) := by
      have h1 : Fintype.card X * (Fintype.card Bit * p.B) ≤ p.m ^ (100 * (C + 1)) := by
        calc Fintype.card X * (Fintype.card Bit * p.B)
            ≤ p.m ^ C * (p.B ^ 3 * p.B) :=
              Nat.mul_le_mul hX (Nat.mul_le_mul_right _ hBit)
          _ = p.m ^ C * p.B ^ 4 := by ring
          _ ≤ p.m ^ C * p.B ^ 500 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB1 (by decide))
          _ ≤ p.m ^ C * p.m := Nat.mul_le_mul_left _ p.m_lower
          _ = p.m ^ (C + 1) := by ring
          _ ≤ p.m ^ (100 * (C + 1)) := Nat.pow_le_pow_right hm1 (by omega)
      calc Fintype.card X * (n * (Fintype.card Bit * p.B))
          = n * (Fintype.card X * (Fintype.card Bit * p.B)) := by ring
        _ ≤ n * p.m ^ (100 * (C + 1)) := Nat.mul_le_mul_left _ h1
    exact_mod_cast hnat
  v_le k := by
    rw [hv]
    have hm1 : (1 : ℝ) ≤ p.m := by
      have hB0 : 0 < p.B := lt_of_lt_of_le (by decide) (p.q_lower.trans p.B_lower)
      exact_mod_cast (pow_pos hB0 500).trans_le p.m_lower
    have hM0 : 0 ≤ p.M := le_trans (by positivity) p.M_lower
    unfold Params.V
    calc ((p.m : ℝ) * p.M) ^ 40
        ≤ ((p.m : ℝ) * (p.m : ℝ) ^ C) ^ 40 := by gcongr
      _ = (p.m : ℝ) ^ (40 * (C + 1)) := by rw [← pow_succ', ← pow_mul]; ring_nf
      _ ≤ (p.m : ℝ) ^ (100 * (C + 1)) := pow_le_pow_right₀ hm1 (by omega)
  inv_s_le k := by
    have hB0 : 0 < p.B := lt_of_lt_of_le (by decide) (p.q_lower.trans p.B_lower)
    have hB1 : 1 ≤ p.B := hB0
    have hm1 : (1 : ℝ) ≤ p.m := by exact_mod_cast (pow_pos hB0 500).trans_le p.m_lower
    have hB3 : (p.B : ℝ) ^ 3 ≤ p.m := by
      exact_mod_cast (Nat.pow_le_pow_right hB1 (by decide : 3 ≤ 500)).trans p.m_lower
    have huR : (u : ℝ) ≤ p.m := by exact_mod_cast hu'
    calc (L k).s⁻¹ ≤ p.m * (p.B : ℝ) ^ 3 * u := hs k
      _ ≤ p.m * p.m * p.m := by gcongr
      _ = (p.m : ℝ) ^ 3 := by ring
      _ ≤ (p.m : ℝ) ^ (100 * (C + 1)) := pow_le_pow_right₀ hm1 (by omega)
  card_S_le k := by
    rw [hS]
    have hB0 : 0 < p.B := lt_of_lt_of_le (by decide) (p.q_lower.trans p.B_lower)
    have hm1 : (1 : ℝ) ≤ p.m := by exact_mod_cast (pow_pos hB0 500).trans_le p.m_lower
    simpa using one_le_pow₀ hm1
variable {K : Type} [Field K] [NumberField K]
private def pads (Q : DigitPrime K) {I : Type} [Finite I] (sites : I → Finset Plane) :
    View Plane (I → ZMod Q.q) :=
  View.pi (fun i => View.copies (sites i) id)
private lemma pads_withLows {I E : Type} [Finite I] {Q : DigitPrime K} (V : View Plane E)
    (L : I → Low Q (E × (I → ZMod Q.q)))
    (hr : ∀ k e, (L k).res e = e.2 k) :
    (V.prod (pads Q (fun k => (L k).cell.vertices))).withLows L =
      V.prod (pads Q (fun k => insert (L k).dest (L k).cell.vertices)) := by
  apply View.ext; intro _ _ _
  simp only [pads, View.rel_withLows, View.rel_prod, View.rel_pi,
    View.rel_copies, id_eq, hr, Finset.mem_insert,
    or_imp, forall_and, and_assoc]
  exact and_congr_right fun _ => and_comm
private lemma price {I E : Type} [Fintype I]
    {Q : DigitPrime K} (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) (L : I → Low Q E) :
    J.center (pads Q (fun k => insert (L k).dest (L k).cell.vertices)) =
      H.center (pads Q (fun k => (L k).cell.vertices)) + charge L := by
  unfold pads charge
  rw [Price.center_pi, Price.center_pi, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Price.center_copies, Price.center_copies, Nat.card_zmod,
    ← Cell.width_hull, ← Cell.width_hull, Cell.hull_insert,
    Cell.hull_vertices, Low.charge_eq, sup_comm]
  ring
variable {p : Params} {Q : DigitPrime K}
private def height (Q : DigitPrime K) (p : Params) : ℝ := (p.B : ℝ) ^ 2 + p.r * Q.c
private lemma low_width (hq : Q.C ≤ p.B ∧ Q.c ≤ p.B)
    {b : 𝓞 K} (hb : b = 0 ∨ b = 1) (x : ZMod Q.q) :
    WidthLE (Q.β p.r * b + Q.repOne x) (height Q p) := by
  have wb : WidthLE b 0 := by
    rcases hb with rfl | rfl
    · exact .zero
    · exact .one
  refine ((Q.width_β p.r).mul wb).add_of_le (Q.width_repOne x) ?_
  have hB : (1000000 : ℝ) ≤ p.B := by exact_mod_cast p.q_lower.trans p.B_lower
  have hrc : 0 ≤ (p.r : ℝ) * Q.c := mul_nonneg (Nat.cast_nonneg _) Q.c_pos.le
  have h1 : Real.exp ((p.r : ℝ) * Q.c + Q.C + 0) ≤ Real.exp ((p.r : ℝ) * Q.c + 2 * p.B) :=
    Real.exp_le_exp.mpr (by linarith [hq.1])
  have h2 : Real.exp (Q.c + Q.C) ≤ Real.exp ((p.r : ℝ) * Q.c + 2 * p.B) :=
    Real.exp_le_exp.mpr (by linarith [hq.1, hq.2])
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  unfold height
  calc Real.exp ((p.r : ℝ) * Q.c + Q.C + 0) + Real.exp (Q.c + Q.C)
      ≤ 2 * Real.exp ((p.r : ℝ) * Q.c + 2 * p.B) := by linarith
    _ ≤ Real.exp 1 * Real.exp ((p.r : ℝ) * Q.c + 2 * p.B) :=
        mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
    _ = Real.exp (1 + ((p.r : ℝ) * Q.c + 2 * p.B)) := (Real.exp_add ..).symm
    _ ≤ Real.exp ((p.B : ℝ) ^ 2 + (p.r : ℝ) * Q.c) := Real.exp_le_exp.mpr (by nlinarith)
private lemma pad_width (hq : Q.C ≤ p.B ∧ Q.c ≤ p.B) (x : ZMod Q.q) :
    WidthLE (Q.repOne x) ((p.B : ℝ) ^ 2) :=
  (Q.width_repOne x).mono <| by
    have hB : (1000000 : ℝ) ≤ p.B := by exact_mod_cast p.q_lower.trans p.B_lower
    nlinarith [hq.1, hq.2]
private lemma basic_bounds (hq : Q.C ≤ p.B ∧ Q.c ≤ p.B) {u : ℕ} (hu : p.B ^ 500 ≤ u) :
    0 < p.V ∧ 0 < (u : ℝ) ∧ 0 < p.r ∧
    p.r * Q.c ≤ (p.B : ℝ) ^ 402 ∧ 0 ≤ height Q p ∧ height Q p ≤ (p.B : ℝ) ^ 403 := by
  have hB_nat : 1000000 ≤ p.B := p.q_lower.trans p.B_lower
  have hB : (1000000 : ℝ) ≤ p.B := by exact_mod_cast hB_nat
  have hq0 : (0 : ℝ) < p.q := by exact_mod_cast lt_of_lt_of_le (by decide) p.q_lower
  have hm0 : 0 < p.m := (pow_pos (by omega : 0 < p.B) 500).trans_le p.m_lower
  have hM0 : 0 < p.M := by linarith [p.M_lower]
  have hu0 : 0 < u := (pow_pos (by omega : 0 < p.B) 500).trans_le hu
  have hr_pos : 0 < p.r := pow_pos (by omega : 0 < p.B) 400
  have heta : (p.r : ℝ) * Q.c ≤ (p.B : ℝ) ^ 402 := by
    unfold Params.r
    calc ((p.B ^ 400 : ℕ) : ℝ) * Q.c = (p.B : ℝ) ^ 400 * Q.c := by push_cast; rfl
      _ ≤ (p.B : ℝ) ^ 400 * p.B := mul_le_mul_of_nonneg_left hq.2 (by positivity)
      _ = (p.B : ℝ) ^ 401 := by ring
      _ ≤ (p.B : ℝ) ^ 402 := pow_le_pow_right₀ (by linarith) (by decide)
  have hh0 : 0 ≤ height Q p := by
    unfold height
    exact add_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) Q.c_pos.le)
  have hh : height Q p ≤ (p.B : ℝ) ^ 403 := by
    unfold height
    have hB2 : (p.B : ℝ) ^ 2 ≤ (p.B : ℝ) ^ 402 := pow_le_pow_right₀ (by linarith) (by decide)
    calc (p.B : ℝ) ^ 2 + (p.r : ℝ) * Q.c
        ≤ 2 * (p.B : ℝ) ^ 402 := by linarith
      _ ≤ p.B * (p.B : ℝ) ^ 402 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (p.B : ℝ) ^ 403 := by ring
  exact ⟨by unfold Params.V; positivity, by exact_mod_cast hu0, hr_pos, heta, hh0, hh⟩
end Bits.Build
open Bits Build in
theorem bits_thm : BitsThm := by
  intro K _ _ Q
  have hlarge : ∀ᶠ B : ℕ in atTop, Q.C ≤ B ∧ Q.c ≤ B :=
    (eventually_ge_atTop ⌈max Q.C Q.c⌉₊).mono fun B hB => by
      have h : max Q.C Q.c ≤ B := (Nat.le_ceil _).trans (by exact_mod_cast hB)
      exact ⟨(le_max_left ..).trans h, (le_max_right ..).trans h⟩
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp (hlarge.and (expansion K))
  refine ⟨B₀, ?_⟩
  intro p hp heq C u hu hu' hM E _ V n X _ hX x U wx hx hwall
  obtain ⟨hq, ⟨d⟩⟩ := hB₀ p.B hp
  obtain ⟨hv, hu₀, hr, heta, hh₀, hh⟩ := basic_bounds hq hu
  have hq₁ : (1 : ℝ) < Q.q := by exact_mod_cast Q.prime_q.one_lt
  let I := Idx X n d.Idx p
  let Fresh := I → ZMod Q.q
  let fresh : View Plane Fresh := pads Q (fun k : I => (U k.1).vertices)
  let bit a j b (e : E × Fresh) := d.bit b (x a j e.1)
  let pad (k : I) (e : E × Fresh) := Q.repOne (e.2 k)
  have bit_held a j b : (V.prod fresh).center.HoldsOn (U a) (bit a j b) :=
    ((hx a j).map (d.bit b)).pull_center (f := Prod.fst) (fun _ _ _ h => h.1.1)
  have pad_held k : (V.prod fresh).center.HoldsOn (U k.1) (pad k) := by
    rw [← (U k.1).convexHull_vertices]
    exact View.HoldsOn.convexHull fun _ hvtx =>
      .actual fun _ _ h => congrArg Q.repOne (h.1.2 k hvtx)
  have F (i) := freq_pos p hu₀ i
  have F' (i) := lt_mul_of_one_lt_left (F i) hq₁
  let band (i) := Band.single (F i) (F' i)
  let L (k : I) : Low Q (E × Fresh) :=
    { x := fun e => Q.β p.r * bit k.1 k.2.1 k.2.2.1 e + pad k e
      h := height Q p
      cell := U k.1
      S := band k.2.2.2
      s := freq p u k.2.2.2
      v := p.V
      h_nonneg := hh₀
      width := fun _ => Build.low_width hq (d.bits _ _) _
      fundamental := Band.fundamental_single (F _) (F' _) hq₁ rfl
      s_pos := F _
      s_le := by simp only [band, Band.carrier_single]; exact fun {_} h => h.1
      v_pos := hv }
  have res (k e) : (L k).res e = e.2 k := by
    simp only [Low.res, L, pad, Function.comp_apply, map_add, map_mul,
      Q.res_eq_zero.mpr (Q.α_dvd_β hr), zero_mul, zero_add, Q.res_repOne]
  refine ⟨{
    Fresh := Fresh
    fresh := fresh
    freshPlus := pads Q (fun k => insert (L k).dest (L k).cell.vertices)
    Bit := d.Idx
    bit := bit
    c := d.c
    card_le := d.card_le
    rep := fun _ _ _ => d.rep _ (wx _ _ _)
    c_width := d.width
    bit_idem := fun _ _ _ _ => d.bits _ _
    bit_held := bit_held
    pad := fun a j b i => pad (a, j, b, i)
    pad_width := fun _ _ _ _ _ => Build.pad_width hq _
    pad_held := fun a j b i => pad_held (a, j, b, i)
    pad_at := ?_
    low := L
    lowOK := ?_
    low_x := fun _ _ _ _ _ => rfl
    low_width := fun k => (L k).width
    eta_le := heta
    low_cell := fun _ => rfl
    low_v := fun _ => rfl
    cover := ?_
    withLows_eq := pads_withLows V L res
    price := fun H J => Build.price H J L }⟩
  · intro a j b i e e' h
    exact congrArg Q.repOne (h.1.2 (a, j, b, i) (Finset.mem_insert_self ..))
  · exact Build.lowOK hu hu' hM hX d.card_le hwall L (fun _ => hh)
      (fun _ => rfl) (fun _ => rfl) (fun _ => inv_freq_le p hu₀ _)
      (fun _ => Band.card_single (F _) (F' _))
      (fun k => (bit_held k.1 k.2.1 k.2.2.1).map₂ (pad_held k)
        (fun b a => Q.β p.r * b + a))
  · intro l hl hl'
    obtain ⟨i, hi⟩ := exists_good_freq p hu₀ (by exact_mod_cast hu') hl hl'
    refine ⟨i, fun s hs hs' => ?_⟩
    obtain ⟨hlo, hhi, h⟩ := hi s hs hs'
    refine ⟨fun _ _ _ => ?_, h⟩
    change l * s ∈ interior (band i).carrier
    unfold band
    rw [Band.carrier_single, interior_Icc, heq]
    exact ⟨hlo, hhi⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Digit ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
open Primes
theorem digit [FiniteRead] (split : Fan.SplittingThm) (pulse : Resonance.PulseTheorem)
    {K : Type} [Field K] [NumberField K] (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (sa : ScaleParams) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    HasDigitCircuits Q sa H J := by
  obtain ⟨lo, seeds⟩ := pulse Q hq sa H J
  exact Upgrade.digit bits_thm (jobThm split) hq lo seeds
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.FrameExistence ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open MeasureTheory Filter
open scoped RealInnerProductSpace Classical Topology
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ReadFrame
variable (L : ℝ) (x : Plane)
private def a : Plane := L • !₂[2, -1]
private def b : Plane := L • !₂[-3, 1]
private def tip : Fin 3 → Plane :=
  ![axis, (2 : ℝ) • axis - a L, (2 : ℝ) • axis - b L]
private def frame : ReadFrame where
  anchors := {a L, b L}
  shares i := {tip L i}
private lemma dot_a : ⟪a L, x⟫ = L * (2 * x 0 - x 1) := by
  rw [a, real_inner_smul_left, plane_inner]
  simp [sub_eq_add_neg]
private lemma dot_b : ⟪b L, x⟫ = L * (x 1 - 3 * x 0) := by
  rw [b, real_inner_smul_left, plane_inner]
  simp [sub_eq_add_neg, add_comm]
private lemma profile :
    (frame L).F x = min (max (x 0) 0)
      (min (max (2 * x 0 - ⟪a L, x⟫) 0) (max (2 * x 0 - ⟪b L, x⟫) 0)) := by
  apply eq_of_forall_le_iff
  intro t
  simp [F, Profile.le_mask_apply, Profile.span, Cell.profile_apply, frame, tip,
    Fin.forall_fin_succ, inner_sub_left, real_inner_smul_left]
private lemma profile_le : (frame L).F x ≤ max (x 0) 0 := by
  rw [profile]
  exact min_le_left ..
private lemma profile_pos :
    0 < (frame L).F x ↔ 0 < x 0 ∧ ⟪a L, x⟫ < 2 * x 0 ∧ ⟪b L, x⟫ < 2 * x 0 := by
  simp [profile]
variable {L x}
private lemma in_plus (hL : 20 ≤ L) (hx : 0 < x 0)
    (ha : ⟪a L, x⟫ < 2 * x 0) (hb : ⟪b L, x⟫ < 2 * x 0) :
    x ∈ aperturePlus := by
  rw [dot_a] at ha
  rw [dot_b] at hb
  have h : 0 < L := by linarith
  have hLx := mul_le_mul_of_nonneg_right hL hx.le
  refine ⟨hx, (mul_le_mul_iff_right₀ h).mp ?_, (mul_le_mul_iff_right₀ h).mp ?_⟩ <;>
    linarith
private lemma in_aperture (hL : 20 ≤ L) (h : x ∈ aperture) :
    (frame L).cell.support x ≤ 0 ∧ (frame L).F x = x 0 := by
  have hL' : 0 ≤ L := by linarith
  have ha : ⟪a L, x⟫ ≤ 0 := by
    rw [dot_a]
    exact mul_nonpos_of_nonneg_of_nonpos hL' (sub_nonpos.mpr h.2.1)
  have hb : ⟪b L, x⟫ ≤ 0 := by
    rw [dot_b]
    exact mul_nonpos_of_nonneg_of_nonpos hL' (sub_nonpos.mpr h.2.2)
  constructor
  · simp [cell, frame, ha, hb]
  · rw [profile, max_eq_left h.1.le]
    refine min_eq_left (le_min (le_max_of_le_left ?_) (le_max_of_le_left ?_)) <;>
      linarith [h.1]
private lemma frame_profile (hL : 20 ≤ L) : ApertureProfile (frame L).F where
  le := profile_le L
  eqOn h := (in_aperture hL h).2
  outside {x} h := by
    apply le_antisymm _ ((frame L).F.apply_nonneg x)
    by_contra! hp
    obtain ⟨hx, ha, hb⟩ := (profile_pos ..).mp hp
    exact h (in_plus hL hx ha hb)
private lemma eventual_profile (x : Plane) :
    ∀ᶠ L in atTop, (frame L).F x = aperture.indicator (fun x => x 0) x := by
  have h (c : ℝ) : ∀ᶠ L in atTop, L * c < 2 * x 0 → c ≤ 0 := by
    rcases le_or_gt c 0 with hc | hc
    · exact .of_forall (fun _ _ => hc)
    · filter_upwards [eventually_ge_atTop (2 * x 0 / c)] with L hL h
      exact (h.not_ge ((div_le_iff₀ hc).mp hL)).elim
  filter_upwards [eventually_ge_atTop (20 : ℝ), h (2 * x 0 - x 1), h (x 1 - 3 * x 0)]
    with L hL hlo hhi
  by_cases hx : x ∈ aperture
  · rw [Set.indicator_of_mem hx]
    exact (frame_profile hL).eqOn hx
  rw [Set.indicator_of_notMem hx]
  apply le_antisymm _ ((frame L).F.apply_nonneg x)
  by_contra! hp
  rw [profile_pos, dot_a, dot_b] at hp
  exact hx ⟨hp.1, sub_nonpos.mp (hlo hp.2.1), sub_nonpos.mp (hhi hp.2.2)⟩
private lemma tendsto_mass :
    Tendsto (fun L => ∫ x, (frame L).F x ∂angular) atTop (𝓝 apertureMass) := by
  rw [apertureMass, ← integral_indicator measurableSet_aperture]
  apply tendsto_integral_filter_of_dominated_convergence (fun x : Plane => max (x 0) 0)
  · exact .of_forall (fun L => (frame L).F.continuous.aestronglyMeasurable)
  · refine .of_forall (fun L => .of_forall (fun x => ?_))
    rw [Real.norm_of_nonneg ((frame L).F.apply_nonneg x)]
    exact profile_le ..
  · exact Continuous.integrable_angular (by fun_prop)
  · exact .of_forall (fun x => tendsto_const_nhds.congr' (EventuallyEq.symm (eventual_profile x)))
private lemma no_escape {P : Momentum} (hL : 20 ≤ L) (hs : P.s = 1)
    (ha : P.coord (a L) ≤ ((3 / 4 : ℝ) : EReal))
    (hb : P.coord (b L) ≤ ((3 / 4 : ℝ) : EReal)) :
    P ∈ Set.range Momentum.of := by
  suffices P ∈ Momentum.of '' Metric.closedBall 0 5 from Set.image_subset_range _ _ this
  apply ((isCompact_closedBall ..).image Momentum.continuous_of).isClosed.mem_of_tendsto
    P.tendsto_rigid_of
  filter_upwards [
      (Momentum.stableObs_s.eq 1).eventually (P := P) (by rw [hs, EReal.coe_one]),
      ((Momentum.stableObs_coord _).le _).eventually ha,
      ((Momentum.stableObs_coord _).le _).eventually hb]
    with x hx ax bx
  rw [Momentum.of_s, EReal.coe_eq_coe_iff] at hx
  rw [Momentum.of_coord, EReal.coe_le_coe_iff] at ax bx
  refine ⟨x, mem_closedBall_zero_iff.mpr ?_, rfl⟩
  obtain ⟨_, hlo, hhi⟩ :=
    in_plus (x := x) hL (by linarith) (by linarith) (by linarith)
  have : 0 ≤ x 1 := by linarith
  have : x 1 ≤ 4 := by linarith
  nlinarith [plane_norm_sq x]
private lemma frame_good (hL : 20 ≤ L) : (frame L).Good where
  aperture_profile := frame_profile hL
  width := by
    rw [add_comm, ← le_sub_iff_add_le, Cell.width_sup_seg_sub, div_eq_inv_mul]
    apply mul_apertureMass_le
    · exact Continuous.integrable_angular (by fun_prop)
    · exact fun _ => le_max_right ..
    · intro x hx
      apply le_max_of_le_left
      rw [finalSite, real_inner_smul_left, axis_inner, one_div]
      exact (le_sub_self_iff _).mpr (in_aperture hL hx).1
  integral := by
    let g := Profile.span (frame L).anchors
    let f := (frame L).F ⊔ g
    have hf := f.continuous.integrable_angular
    have hg := g.continuous.integrable_angular
    change apertureMass ≤ f.mass - g.mass
    rw [Profile.mass, Profile.mass, ← integral_sub hf hg, ← one_mul apertureMass]
    refine mul_apertureMass_le _ (hf.sub hg) (fun _ => sub_nonneg.mpr (le_max_right ..)) ?_
    intro x hx
    rw [one_mul]
    obtain ⟨h, he⟩ := in_aperture hL hx
    have : g x ≤ 0 := h
    exact (he.ge.trans (le_max_left _ (g x))).trans ((le_sub_self_iff _).mpr this)
  placement P hs := by
    refine or_iff_not_imp_left.mpr ?_
    intro h
    push Not at h
    have ha := h (a L) (by simp [frame])
    have hb := h (b L) (by simp [frame])
    obtain ⟨x, rfl⟩ := no_escape hL hs ha hb
    rw [Momentum.of_s, ← EReal.coe_one, EReal.coe_eq_coe_iff] at hs
    rw [Momentum.of_coord, EReal.coe_le_coe_iff] at ha hb
    refine ⟨x, in_plus hL (by linarith) (by linarith) (by linarith), rfl, hs, ?_⟩
    intro i
    refine ⟨tip L i, Finset.mem_singleton_self _, ?_⟩
    rw [Momentum.of_coord, EReal.coe_lt_coe_iff]
    fin_cases i <;> simp [tip, inner_sub_left, real_inner_smul_left] <;> linarith
theorem exists_good {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ReadFrame, r.Good ∧ r.F.mass ≤ apertureMass + ε := by
  obtain ⟨L, hL, h⟩ := ((eventually_ge_atTop 20).and
    (tendsto_mass.eventually (ge_mem_nhds (lt_add_of_pos_right apertureMass hε)))).exists
  exact ⟨frame L, frame_good hL, h⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.ReadFrame
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.Carry ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
open NumberField Primes Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
variable {sa : ScaleParams} {s : Scale Q.q sa}
variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
variable {D n : ℕ} {r : ReadFrame}
variable {E ι : Type}
noncomputable section
private def carryOverhead (Q : DigitPrime K) : ℝ :=
  2 + 2 * Q.C + log 3 + log 2
private def carryWidth (Q : DigitPrime K) (m : ℕ) : ℝ :=
  slack m + carryOverhead Q
private lemma carryWidth_nonneg (Q : DigitPrime K) (m : ℕ) :
    0 ≤ carryWidth Q m := by
  apply add_nonneg (slack_nonneg m)
  unfold carryOverhead
  have := Q.C_pos
  positivity
private abbrev Extended (Q : DigitPrime K) (s : Scale Q.q sa) (w : Fin n → E → 𝓞 K) :=
  Shares (Fin 3) (residue Q s.N w)
private abbrev Box (Q : DigitPrime K) (s : Scale Q.q sa) :=
  WidthBox K (carryWidth Q s.m)
variable {y w : Fin n → E → 𝓞 K}
private def liftPart (i : Fin n) (j : Fin 3) (z : Extended Q s w) : 𝓞 K :=
  Q.rep s.N (z.part j i)
private def Decomposition (c : Extended Q s w → Fin n → Box Q s) : Prop :=
  ∀ i, w i ∘ Shares.base =
    (∑ j : Fin 3, liftPart i j) + fun z => Q.β s.N * (c z i).val
private def close (V : View Plane E) (r : ReadFrame) (c : Extended Q s w → Fin n → Box Q s) :
    View Plane (Extended Q s w) :=
  V.read (residue Q s.N w) r.shares ⊔ View.copy axis c
private lemma exists_carry (hw : ∀ i t, WidthLE (w i t) (accWidth Q s s.N)) :
    ∃ c : Extended Q s w → Fin n → Box Q s, Decomposition c := by
  suffices hc : ∀ (z : Extended Q s w) (i), ∃ b : Box Q s,
      w i z.base = (∑ j, liftPart i j z) + Q.β s.N * b.val by
    choose c hc using hc
    refine ⟨c, fun i => funext fun z => ?_⟩
    rw [Pi.add_apply, Finset.sum_apply]
    exact hc z i
  intro z i
  let x := w i z.base - ∑ j, liftPart i j z
  have hd : Q.β s.N ∣ x := by
    rw [← Q.red_eq_zero]
    unfold x
    rw [map_sub, map_sum]
    simp_rw [liftPart, Q.red_rep]
    rw [← Finset.sum_apply, ← finsum_eq_sum_of_fintype, z.sum_part, residue, sub_self]
  have hu : WidthLE (∑ j, liftPart i j z) (s.N * Q.c + Q.C + log 3) := by
    simpa using WidthLE.sum (f := fun j => liftPart i j z) (s := Finset.univ)
      (fun _ _ => Q.width_rep _ _)
  have ht : WidthLE (Q.div s.N x) (carryWidth Q s.m) := by
    apply (Q.width_div s.N ((hw i z.base).sub hu)).mono
    rw [accWidth, credit_end, carryWidth, carryOverhead]
    rcases max_choice (s.N * Q.c + slack s.m + 2)
      (s.N * Q.c + Q.C + log 3) with h | h <;>
      rw [h] <;> linarith [Q.C_pos, slack_nonneg s.m,
        log_nonneg (by norm_num : (1 : ℝ) ≤ 3)]
  refine ⟨⟨Q.div s.N x, ht⟩, ?_⟩
  change _ = _ + Q.β s.N * Q.div s.N x
  rw [Q.mul_div hd]
  exact (add_sub_cancel ..).symm
section
variable [Finite E] [Fintype ι] {V : View Plane E} {a : ι → Low Q E}
variable {c : Extended Q s w → Fin n → Box Q s}
private lemma admissible (prog : Progress s H J D r s.N V a y w)
    (hr : r.Good) (hc : Decomposition c)
    (C : ℕ) (hC : D + 3 ≤ C)
    (hy : outputWidth Q s.m ≤ s.m * Q.c + C * √(log s.m)) :
    Admissible Q s C (close V r c) (fun i => (a i).comap Shares.base)
      (fun i => y i ∘ Shares.base) := by
  have hclose : V.comap Shares.base ≤ (close V r c).center :=
    (V.comap_le_read _ _).trans (le_sup_left.trans le_sup_left)
  refine ⟨(prog.low.pull hclose).mono ?_ ?_, fun i z => (prog.output i z.base).mono hy, ?_⟩
  · rw [Scale.N, Nat.cast_mul, Nat.cast_pow, mul_mul_mul_comm, ← pow_two, ← pow_add]
    have : (1 : ℝ) ≤ s.b := by exact_mod_cast s.b_pos
    gcongr
    norm_num
  · calc
      _ ≤ (s.m : ℝ) ^ 3 * (s.m : ℝ) ^ D := by gcongr; exact s.N_le
      _ ≤ _ := by
        rw [mul_comm, ← pow_add]
        exact pow_le_pow_right₀ (by exact_mod_cast s.m_pos) hC
  intro k _ A t ht i P hP
  rcases hr.placement P hP with ⟨u, hu, hg⟩ | ⟨x, hx, rfl, hs, hj⟩
  ·
    exact ht.available.pass (View.Has.holds fun _ _ h => prog.has i u hu (hclose h)) hg
  have hdiff : A.Pass s.m (t.eval ((w i - y i) ∘ Shares.base)) (.of x) :=
    prog.tag (t.project _) (ht.project hclose) i x hx hs
  suffices hw : A.Pass s.m (t.eval (w i ∘ Shares.base)) (.of x) by
    have h := hw.sub hdiff
    rw [← map_sub] at h
    convert h using 2
    exact funext fun _ => (sub_sub_cancel ..).symm
  rw [hc i, map_add, map_sum]
  apply SpectralAlgebra.Pass.add
  · refine A.pass_sum fun j _ => ?_
    obtain ⟨u, hu, hg⟩ := hj j
    refine ht.available.pass (View.Has.holds fun z z' h => ?_) hg
    have ez : z.part j = z'.part j := V.has_read_part _ _ j u hu h.1.1
    rw [liftPart, liftPart, ez]
  · have haxis : ((3 / 4 : ℝ) : EReal) < (Momentum.of x).coord axis := by
      rw [Momentum.of_coord, axis_inner, hs, EReal.coe_lt_coe_iff]
      norm_num
    refine ht.available.pass (View.Has.holds fun z z' h => ?_) haxis
    rw [h.1.2 rfl]
private lemma gain_bound [Nonempty E] [NeZero n] [FiniteRead]
    (prog : Progress s H J D r s.N V a y w) (c : Extended Q s w → Fin n → Box Q s) :
    quota Q s D s.N - s.N * log Q.q * r.F.mass - log (Nat.card (Box Q s)) ≤
      gain H J (close V r c) (fun i => (a i).comap Shares.base) (fun i => y i ∘ Shares.base) := by
  have hH := (H.center_sup_le (V.read (residue Q s.N w) r.shares) _).trans
    (add_le_add le_rfl (H.center_copy_le axis c))
  rw [OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.width_pair, dist_zero_left, norm_axis, one_mul,
    log_card_fin_fun] at hH
  have hread := H.readCost_le V (residue Q s.N w) r.F
  rw [log_card_vec] at hread
  have hJ :
      J.center ((V.withFinal a y).read (residue Q s.N w) r.shares) ≤
        J.center ((close V r c).withFinal (fun i => (a i).comap Shares.base)
          (fun i => y i ∘ Shares.base)) := by
    apply J.center_mono
    rintro _ _ _ ⟨⟨⟨⟨hV, hshare⟩, _⟩, hl⟩, hy⟩
    exact ⟨⟨⟨hV, hl⟩, hy⟩, hshare⟩
  have base : ∀ G : Type, [AddCommGroup G] → [Finite G] →
      H.baseline G r.shares = J.baseline G r.shares := by
    intro G _ _
    rw [H.baseline_eq, J.baseline_eq]
  have hp := prog.price
  rw [ReadFrame.F, H.readCost_mask, Price.maskCost, base] at hread
  rw [ReadFrame.F, J.readCost_mask, Price.maskCost] at hp
  rw [gain, le_div_iff₀ (by exact_mod_cast NeZero.pos n), charge_comap, ReadFrame.F]
  unfold close at hJ ⊢
  linear_combination hH + hread + hJ + hp
end
private lemma eventually_margin (Q : DigitPrime K) (D : ℕ) (R : ℝ) :
    ∀ᶠ s in Scale.large Q.q sa, ∃ r : ReadFrame, r.Good ∧
      R ≤ quota Q s D s.N - s.N * log Q.q * r.F.mass - log (Nat.card (Box Q s)) := by
  have hq := log_q_pos Q
  have hv : 0 < apertureMass * log Q.q / 100 := by
    have := apertureMass_pos
    positivity
  filter_upwards [Scale.tendsto_m.eventually (eventually_extra_dominates
    (R + 2 * penalty Q D + log Q.q + Module.finrank ℚ K * (carryOverhead Q + log 3))
    (Module.finrank ℚ K) hv)] with s hs
  have hN : (0 : ℝ) < s.N := by exact_mod_cast s.m_pos.trans_le s.m_le_N
  obtain ⟨r, hr, h⟩ := ReadFrame.exists_good (one_div_pos.mpr hN)
  refine ⟨r, hr, ?_⟩
  rw [← sub_le_iff_le_add', le_div_iff₀ hN] at h
  have hcard : log (Nat.card (Box Q s)) ≤
      Module.finrank ℚ K * (slack s.m + carryOverhead Q + log 3) :=
    log_card_widthBox_le K (carryWidth_nonneg _ _)
  rw [quota, credit_end]
  linear_combination hs + log Q.q * h + hcard
lemma unboundedGain_of_full_precision [FiniteRead] (D : ℕ)
    (h : ∀ᶠ s in Scale.large Q.q sa, ∀ r : ReadFrame, r.Good →
      ∃ (n : ℕ) (_ : NeZero n), Attainable Q s H J D r n s.N) :
    UnboundedGain Q sa H J := by
  obtain ⟨C, hC⟩ := exists_nat_gt (max Q.c (D + 3 : ℝ))
  rw [max_lt_iff] at hC
  refine ⟨C, fun R => ?_⟩
  filter_upwards [h, eventually_margin Q D R,
    Scale.tendsto_m.eventually (eventually_outputWidth_le Q hC.1)]
    with s hs ⟨r, hr, hm⟩ hy
  obtain ⟨n, _, E, _, _, ι, _, V, a, y, w, prog⟩ := hs r hr
  obtain ⟨c, hc⟩ := exists_carry prog.width
  exact ⟨_, inferInstance, inferInstance, ι, inferInstance, n, inferInstance,
    close V r c, _, _, admissible prog hr hc C (by exact_mod_cast hC.2.le) hy,
    hm.trans (gain_bound prog c)⟩
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.Diagonal ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
open NumberField Primes Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {K : Type} [Field K] [NumberField K] (Q : DigitPrime K)
section label
variable (m n : ℕ)
private abbrev Label : Type :=
  (Fin n → ZMod (Q.q ^ m)) × (Fin n → ZMod (Q.q ^ extra m))
variable {n}
private noncomputable def output (i : Fin n) (t : Label Q m n) : 𝓞 K :=
  Q.rep m (t.1 i) + Q.β m * Q.rep (extra m) (t.2 i)
private lemma red_output (t : Label Q m n) (i : Fin n) :
    Q.red m (output Q m i t) = t.1 i := by
  rw [output, map_add, Q.red_rep, map_mul, Q.red_β, zero_mul, add_zero]
private lemma output_injective : Function.Injective
    (fun t : Label Q m n => fun i => output Q m i t) := by
  intro t u h
  have h₀ : t.1 = u.1 := by
    funext i
    rw [← red_output, ← red_output, show output Q m i t = output Q m i u from congrFun h i]
  refine Prod.ext h₀ ?_
  funext i
  have e : output Q m i t = output Q m i u := congrFun h i
  rw [output, output, h₀] at e
  have h₁ := mul_left_cancel₀ (Q.β_ne_zero m) (add_left_cancel e)
  simpa using congrArg (Q.red (extra m)) h₁
private lemma output_width (i : Fin n) (t : Label Q m n) :
    WidthLE (output Q m i t) (outputWidth Q m) := by
  apply (WidthLE.add (Q.width_rep _ _) ((Q.width_β m).mul (Q.width_rep _ _))).mono
  have h := mul_nonneg (Nat.cast_nonneg (extra m)) Q.c_pos.le
  rw [outputWidth, add_le_add_iff_right]
  exact max_le (by linarith [Q.C_pos]) (by linarith)
variable (n)
private def diagonal (a : Finset Plane) : View Plane (Label Q m n) :=
  (View.copies a id).prod (View.copies a id)
private def emptyLows : Empty → Low Q (Label Q m n) := Empty.elim
variable (a : Finset Plane)
private lemma rel_diagonal (u : Plane) (x y : Label Q m n) :
    (diagonal Q m n a).rel u x y ↔ (u ∈ a → x = y) := by
  simp only [diagonal, View.rel_prod, View.rel_copies, id_eq, Prod.ext_iff, imp_and]
private lemma final_diagonal :
    (diagonal Q m n a).withFinal (emptyLows Q m n) (output Q m) =
      diagonal Q m n (insert finalSite a) := by
  apply View.ext; intro _ _ _
  simp only [View.withFinal, View.rel_sup, View.rel_withLows, rel_diagonal,
    IsEmpty.forall_iff, and_true, View.rel_copy, (output_injective Q m).eq_iff,
    Finset.mem_insert, or_imp]
  exact and_comm
private lemma price_diagonal {k : Type} [Field k] (p : ColdPrice k) :
    p.center (diagonal Q m n a) =
      (Cell.hull a).width * (n * (m * log Q.q)) +
        (Cell.hull a).width * (n * (extra m * log Q.q)) := by
  rw [diagonal, p.center_prod, p.center_copies, p.center_copies, Cell.width_hull,
    log_card_vec, log_card_vec]
private lemma price_read {k : Type} [Field k] (p : ColdPrice k) [FiniteRead] (f : Profile) :
    p.readCost (diagonal Q m n a) (residue Q m (output Q m)) f =
      n * (m * log Q.q) * ((f ⊔ Profile.span a).mass - (Profile.span a).mass) := by
  have e : residue (n := n) Q m (output Q m) = id ∘ Prod.fst :=
    funext fun _ => funext fun _ => red_output ..
  rw [e, diagonal, p.readCost_prod_fst, p.readCost_diag, log_card_vec]
end label
private lemma span_mass (a : Finset Plane) :
    (Profile.span a).mass = (Cell.hull a).width :=
  (Cell.width_eq_angular _).symm
variable {Q} {sa : ScaleParams} {s : Scale Q.q sa}
variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {D n : ℕ} {r : ReadFrame}
lemma attainable_initial [FiniteRead] (fit : Fits Q D s) (hr : r.Good) :
    Attainable Q s H J D r n s.m := by
  refine ⟨Label Q s.m n, inferInstance, inferInstance, Empty, inferInstance,
    diagonal Q s.m n r.anchors, emptyLows Q s.m n, output Q s.m, output Q s.m, {
      low := ?_
      has i u hu := fun _ _ h => congrArg _ ((rel_diagonal ..).mp h hu)
      output := output_width Q s.m
      width i e := (output_width Q s.m i e).mono fit.initial
      tag _ _ _ _ _ _ := by simp
      price := ?_
    }⟩
  · constructor
    · exact fun i => i.elim
    · rw [Fintype.sum_empty]; positivity
    · rw [Fintype.card_empty, Nat.cast_zero]; positivity
    all_goals exact fun i => i.elim
  rw [final_diagonal, price_diagonal, price_diagonal, price_read, span_mass, charge,
    Fintype.sum_empty, sub_zero]
  have block :
      apertureMass ≤
        (r.F ⊔ Profile.span (insert finalSite r.anchors)).mass - (Cell.hull r.anchors).width := by
    rw [← span_mass]
    exact hr.integral.trans <| sub_le_sub (Profile.mass_mono
      (sup_le_sup le_rfl (Profile.span_mono (Finset.subset_insert _ _)))) le_rfl
  have extraBlock :
      (Cell.hull r.anchors).width + apertureMass / 100 ≤
        (Cell.hull (insert finalSite r.anchors)).width := by
    rw [Cell.hull_insert, sup_comm]
    exact hr.width
  unfold quota
  have := log_q_pos Q
  have loss := mul_nonneg (credit_nonneg s.m_le_N) (penalty_nonneg Q D)
  linear_combination (n : ℝ) * s.m * log Q.q * block +
    (n : ℝ) * extra s.m * log Q.q * extraBlock + (n : ℝ) * loss
end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.UnboundedGain ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
open Filter Primes
theorem unboundedGain_of_digitCircuits [ReadKnowledge]
    {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
    {sa : ScaleParams} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
    (hdigit : HasDigitCircuits Q sa H J) :
    UnboundedGain Q sa H J := by
  obtain ⟨D, hd⟩ := hdigit
  apply unboundedGain_of_full_precision D
  filter_upwards [hd, eventually_fits Q D] with s hs fit r hr
  obtain ⟨n, hn, h⟩ := ((eventually_gt_atTop 0).and
    (eventually_all.mpr fun d => hs d _ hr.aperture_profile)).exists
  refine ⟨n, ⟨hn.ne'⟩, ?_⟩
  suffices ∀ j, s.m ≤ j → j ≤ s.N → Attainable Q s H J D r n j from this _ s.m_le_N le_rfl
  intro j hlo
  induction j, hlo using Nat.le_induction with
  | base => exact fun _ => attainable_initial fit hr
  | succ j hlo ih =>
    intro hj
    obtain ⟨_, _, _, _, _, _, _, _, _, digit⟩ := h ⟨j, hlo, hj⟩
    exact (ih (Nat.le_of_lt hj)).step fit hr digit
end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Movement ===
section
section
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
lemma exists_split {S X : Type} [Finite X] [Nonempty X] (L : Layout S X) (i : S) :
    ∃ (A Y : Type) (_ : Finite A) (_ : Finite Y) (_ : Nonempty A)
      (R : Layout S Y) (e : X ≃ A × Y), Nat.card (L.Leg i) = Nat.card A ∧ i ∉ R.supp ∧
      L = ((atom i A).prod R).comap e := by
  classical
  let R := pi fun j : {j // j ≠ i} => atom j.val (L.Leg j)
  let e := L.legEquiv.trans (Equiv.piSplitAt i _)
  refine ⟨_, _, inferInstance, ?_, inferInstance, R, e, rfl, ?_, ?_⟩
  · exact Finite.of_surjective (Prod.snd ∘ e) (Prod.snd_surjective.comp e.surjective)
  · rintro ⟨x,y,h⟩
    exact h fun j hij => (j.property hij.symm).elim
  · apply (local_equiv_iff _).mp
    exact Local.prod (L.at_coord i).local_atom (local_pi fun j => (L.at_coord j).local_atom)
lemma sum_log_card_leg {S X : Type} [Finite X] (L : Layout S X) :
    ∑ i ∈ L.finite_supp.toFinset, Real.log (Nat.card (L.Leg i)) = Real.log (Nat.card X) := by
  cases isEmpty_or_nonempty X with
  | inl h =>
    have : L.finite_supp.toFinset = ∅ := Finset.eq_empty_of_forall_notMem fun i hi =>
      let ⟨x, _⟩ := L.finite_supp.mem_toFinset.mp hi; isEmptyElim x
    simp [this]
  | inr h =>
    let e := L.legEquivOn L.finite_supp.toFinset (by simp)
    rw [← Finset.sum_attach, Finset.attach_eq_univ, Nat.card_congr e,
      Nat.card_pi, Nat.cast_prod, Real.log_prod]
    · rfl
    intro i _
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
lemma map_const {S I X : Type} (L : Layout S X) (a : I) :
    L.map (fun _ => a) = atom a X := by
  apply Layout.ext; intro b x y
  exact ⟨fun h e => L.separate fun s => h s e.symm,
    fun h _ e => by rw [h e.symm]; exact L.refl ..⟩
end OAI.NumberTheory.Transcendence.Tensor.Layout
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence.Tensor
open Layout (atom)
variable {S I K X Y : Type} [Field K] [Finite X] [Finite Y]
  {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} (p : Price W v)
private lemma via_wire (L : Layout S Y) (T : X × Y → K) (a b : S) :
    p.val ((atom b X).prod L) T ≤
      p.val ((atom a X).prod L) T + p.val (Layout.wire a b X) (wire X K) := by
  classical
  cases nonempty_fintype X
  rw [← p.val_tmul]
  exact p.val_le_of_pull_contract (atom a X)
    (fun q => ((q.2,q.1.2),(q.2,q.1.1))) (fun _ => 1)
    (fun _ _ _ h => ⟨⟨h.2,h.1.2⟩,h.2,h.1.1⟩) (Layout.pure_const ..) (by simp)
    (fun _ => by simp [wire])
lemma real_on_comap (L : Layout S X) (e : Y ≃ X) (T : Y → K) :
    p.real (L.comap e) T = p.real L (T ∘ e.symm) := by
  simpa [Function.comp_def] using p.real_comap L (T ∘ e.symm) e
private lemma log_card_nonneg (X : Type) : 0 ≤ Real.log (Nat.card X) := by
  by_cases h : Nat.card X = 0
  · simp [h]
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
section general
variable [DecidableEq S]
lemma move_leg_left (L : Layout S Y) (T : X × Y → K) (a b : S) :
    |p.real ((atom a X).prod L) T - p.real ((atom b X).prod L) T| ≤
      W {a,b} * Real.log (Nat.card X) := by
  by_cases hT : T = 0
  · rw [hT, p.real_zero, p.real_zero, sub_self, abs_zero]
    exact mul_nonneg (p.width_nonneg _ (by simp)) (log_card_nonneg _)
  have : Nonempty X := ⟨(Function.ne_iff.mp hT).choose.1⟩
  have h (c d : S) :
      p.real ((atom d X).prod L) T - p.real ((atom c X).prod L) T ≤
      W {c,d} * Real.log (Nat.card X) := by
    rw [sub_le_iff_le_add', ← WithBot.coe_le_coe, WithBot.coe_add, ← p.val_eq_real _ hT,
      ← p.val_eq_real _ hT, ← p.val_wire]
    exact p.via_wire L T c d
  exact abs_sub_le_iff.mpr ⟨by rw [Finset.pair_comm]; exact h .., h ..⟩
lemma move_leg (L : Layout S X) (T : X × Y → K) (a b : S) :
    |p.real (L.prod (atom a Y)) T - p.real (L.prod (atom b Y)) T| ≤
      W {a,b} * Real.log (Nat.card Y) := by
  have h c : L.prod (atom c Y) = ((atom c Y).prod L).comap (Equiv.prodComm ..) := by
    apply Layout.ext; intro _ _ _; exact and_comm
  rw [h, p.real_on_comap, h, p.real_on_comap]
  exact p.move_leg_left ..
lemma move_one (L : Layout I X) (T : X → K) (f g : I → S) (i : I)
    (h : ∀ j ≠ i, f j = g j) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤
      W {f i,g i} * Real.log (Nat.card (L.Leg i)) := by
  cases isEmpty_or_nonempty X with
  | inl hX =>
    rw [show T = 0 from funext fun x => isEmptyElim x, p.real_zero, p.real_zero, sub_self, abs_zero]
    exact mul_nonneg (p.width_nonneg _ (by simp)) (log_card_nonneg _)
  | inr hX =>
    obtain ⟨A,Y,_,_,_,R,e,hA,hR,hL⟩ := L.exists_split i
    rw [hA, hL]
    have hfg : R.map f = R.map g :=
      R.map_congr fun j hj => h j (ne_of_mem_of_not_mem hj hR)
    simp only [Layout.map_comap, Layout.map_prod, Layout.map_atom, p.real_on_comap, hfg]
    exact p.move_leg_left ..
lemma move_on (L : Layout I X) (T : X → K) (f g : I → S) (s : Finset I)
    (h : ∀ i ∈ L.supp, i ∉ s → f i = g i) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤
      ∑ i ∈ s, W {f i,g i} * Real.log (Nat.card (L.Leg i)) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    rw [L.map_congr (fun i hi => h i hi (by simp)), sub_self, abs_zero, Finset.sum_empty]
  | @insert i s hi ih =>
    let k := Function.update f i (g i)
    have ki : k i = g i := Function.update_self ..
    have ko : ∀ j ≠ i, f j = k j := fun _ h => (Function.update_of_ne h ..).symm
    have h' : ∀ j ∈ L.supp, j ∉ s → k j = g j := by
      intro j hj hn
      obtain rfl|hne := eq_or_ne j i
      · exact ki
      rw [← ko _ hne]
      exact h _ hj (by simpa [hne])
    rw [Finset.sum_insert hi]
    refine (abs_sub_le _ (p.real (L.map k) T) _).trans (add_le_add ?_ ?_)
    · rw [← ki]; exact p.move_one L T f k i ko
    · exact (ih k h').trans_eq (Finset.sum_congr rfl fun j hj =>
        by rw [← ko _ (ne_of_mem_of_not_mem hj hi)])
lemma move (L : Layout I X) (T : X → K) (f g : I → S) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤
      ∑ i ∈ L.finite_supp.toFinset, W {f i,g i} * Real.log (Nat.card (L.Leg i)) :=
  p.move_on L T f g _ fun _ hi hn =>
    (hn (L.finite_supp.mem_toFinset.mpr hi)).elim
lemma move_le (L : Layout I X) (T : X → K) (f g : I → S)
    {d : ℝ} (hd : ∀ i ∈ L.supp, W {f i,g i} ≤ d) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤ d * Real.log (Nat.card X) := by
  rw [← L.sum_log_card_leg, Finset.mul_sum]
  exact (p.move ..).trans <| Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (hd i (by simpa using hi)) (log_card_nonneg _)
end general
lemma continuous_real_map (p : PlanePrice v) (L : Layout I X) (T : X → K) :
    Continuous fun f => p.real (L.map f) T := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro g
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  refine squeeze_zero (fun _ => abs_nonneg _) (fun f => p.move L T f g) ?_
  simp only [Flat.Cap.width_pair]
  have h : Continuous fun f : I → Plane =>
      ∑ i ∈ L.finite_supp.toFinset, dist (f i) (g i) * Real.log (Nat.card (L.Leg i)) := by
    fun_prop
  simpa using h.tendsto g
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Split ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
open OAI.NumberTheory.Transcendence.Tensor Real
open Layout (atom)
open scoped Classical
variable {S K A B R Y : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
  (p : Price W v)
variable [Fintype A] [Fintype B] [Finite R] [Finite Y]
  {T : A × Y → K} {U : (A × Y) × (R × R) → K}
lemma diagram (L : Layout S Y) (x z : S) {f g : A → R → B → K}
    (hf : ∀ i s k, v (f i s k) ≤ 1) (hg : ∀ j t k, v (g j t k) ≤ 1)
    (h : ∀ i y s t, U ((i,y),s,t) = ∑ j, T (j,y) * (∑ k, f i s k * g j t k)) :
    p.val (((atom x A).prod L).prod (Layout.wire x z R)) U ≤
      p.val ((atom z A).prod L) T + p.val (Layout.wire x z B) (wire B K) := by
  rw [← p.val_tmul]
  refine p.val_le_of_pull_contract ((atom z A).prod (Layout.wire x z B))
    (fun q => ((q.2.1,q.1.1.2),q.2.2))
    (fun q => f q.1.1.1 q.1.2.1 q.2.2.1 * g q.2.1 q.1.2.2 q.2.2.2)
    (fun _ _ _ h => ⟨⟨h.2.1,h.1.1.2⟩,h.2.2⟩)
    (Layout.Pure.mul (Layout.At.pure (s := x) ?_) (Layout.At.pure (s := z) ?_)) ?_ ?_
  · intro q q' e; dsimp only
    rw [e.1.1.1 rfl, e.1.2.1 rfl, e.2.2.1 rfl]
  · intro q q' e; dsimp only
    rw [e.2.1 rfl, e.1.2.2 rfl, e.2.2.2 rfl]
  · intro q
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.nonneg _) (hf ..)).trans (hg ..)
  · rintro ⟨⟨i,y⟩,s,t⟩
    simp [h, Fintype.sum_prod_type, wire, Finset.mul_sum]
variable {X : Type} [Finite X]
lemma val_flipWire (L : Layout S X) (a b : S) (V : X × R × R → K) :
    p.val (L.prod (Layout.wire a b R)) (flipWire V) =
      p.val (L.prod (Layout.wire b a R)) V :=
  p.val_equiv (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm ..))
    (fun _ _ _ h => ⟨h.1,h.2.2,h.2.1⟩) (fun _ => rfl)
lemma real_flipWire (L : Layout S X) (a b : S) (V : X × R × R → K) :
    p.real (L.prod (Layout.wire a b R)) (flipWire V) =
      p.real (L.prod (Layout.wire b a R)) V := by
  simp only [FlexPrice.real, val_flipWire]
variable [DecidableEq S]
include p in
private lemma self (a : S) : W {a,a} = 0 := by simpa using p.width_singleton a
lemma move_wire (L : Layout S X) (V : X × R × R → K) (a b x z : S) :
    p.real (L.prod (Layout.wire a b R)) V ≤
      p.real (L.prod (Layout.wire x z R)) V + (W {a,x} + W {z,b}) * log (Nat.card R) := by
  have h (x z b : S) (V : X × R × R → K) :
      p.real (L.prod (Layout.wire x b R)) V - p.real (L.prod (Layout.wire x z R)) V
      ≤ W {b,z} * log (Nat.card R) := by
    have ha c : L.prod (Layout.wire x c R) =
        ((L.prod (atom x R)).prod (atom c R)).comap (Equiv.prodAssoc ..).symm := by
      apply Layout.ext; intro _ _ _; exact and_assoc.symm
    rw [ha, ha, p.real_on_comap, p.real_on_comap]
    exact (le_abs_self _).trans (p.move_leg ..)
  have h' := h b x a (flipWire V)
  rw [real_flipWire, real_flipWire] at h'
  rw [Finset.pair_comm z b]
  linarith only [h', h x z b V]
variable {a b : S} {c : ℝ}
lemma HasCut.pull (L : Layout S Y) (hT : T ≠ 0) (hU : U ≠ 0)
    (hc : HasCut v T U (W {a,b}) c) {x : S} {t : ℝ} (ht : t ≤ 1)
    (hx : Between (fun a b => W {a,b}) a b x t) :
    let bill := p.real (((atom x A).prod L).prod (Layout.wire a b R)) U
      - W {a,b} * log (Nat.card R)
    bill ≤ p.real ((atom x A).prod L) T ∧
      bill ≤ p.real ((atom b A).prod L) T + (1-t) * c := by
  obtain ⟨B,_,_,f,g,hf,hg,hB,h⟩ := hc
  have key (z : S) :
      p.real (((atom x A).prod L).prod (Layout.wire a b R)) U ≤
        p.real ((atom z A).prod L) T + W {x,z} * log (Nat.card B)
          + (W {a,x} + W {z,b}) * log (Nat.card R) := by
    refine (move_wire p _ U a b x z).trans (add_le_add ?_ le_rfl)
    rw [← WithBot.coe_le_coe, WithBot.coe_add, ← p.val_eq_real _ hU,
      ← p.val_eq_real _ hT, ← p.val_wire]
    exact diagram p _ _ _ hf hg h
  dsimp only
  dsimp [Between] at hx
  constructor
  · have := key x
    rw [self p, hx.1, hx.2] at this
    linarith only [this]
  · have := key b
    rw [hx.1, hx.2, self p] at this
    linarith only [this, mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr ht)]
variable {M : Type}
open Function
public noncomputable def placed (L : Layout (S ⊕ M) X) (z : M → S) :=
  L.map (Sum.elim id z)
public def Billable (f : (M → S) → ℝ) : Prop :=
  ∃ (X : Type) (_ : Finite X) (L : Layout (S ⊕ M) X) (T : X → K) (k r : ℝ),
    0 < k ∧ ∀ z, p.val (placed L z) T = ↑(k * f z + r)
variable {f : (M → S) → ℝ} {i : M} {L : Layout (S ⊕ M) Y}
  {k r ε : ℝ} {z₀ : M → S}
omit [DecidableEq S] [Finite Y] in
lemma placed_update (hi : Sum.inr i ∉ L.supp) (z : M → S) (b : S) :
    placed L (update z i b) = placed L z := by
  refine L.map_congr ?_
  rintro (x|j) hj
  · rfl
  · exact update_of_ne (fun (h : j = i) => hi (h ▸ hj)) ..
lemma HasCut.expensive (hk : 0 < k) (hT : T ≠ 0) (hi : Sum.inr i ∉ L.supp)
    (hf : ∀ z, p.real ((atom (z i) A).prod (placed L z)) T = k * f z + r)
    (hc : HasCut v T U (W {a,b}) (k*c))
    (he : ↑(k * (f z₀ - ε) + r + W {a,b} * log (Nat.card R)) ≤
      p.val (((atom (z₀ i) A).prod (placed L z₀)).prod (Layout.wire a b R)) U) :
    ∃ g, Billable p g ∧ f z₀ ≤ g z₀ + ε ∧ Pull (fun x y => W {x,y}) i a b c f g := by
  have hU : U ≠ 0 := fun h => (WithBot.bot_lt_coe _).not_ge
    (he.trans_eq (p.val_eq_bot.mpr h))
  let L' (z : M → S) := ((atom (z i) A).prod (placed L z)).prod (Layout.wire a b R)
  let r' := r + W {a,b} * log (Nat.card R)
  let g z := (p.real (L' z) U - r') / k
  have hg z : p.real (L' z) U = k * g z + r' :=
    (sub_eq_iff_eq_add).mp (mul_div_cancel₀ _ hk.ne').symm
  refine ⟨g, ?_, ?_, ?_⟩
  · refine ⟨_, inferInstance,
      ((atom (.inr i) A).prod L).prod (Layout.wire (.inl a) (.inl b) R),
      U, k, r', hk, fun z => ?_⟩
    simp only [placed, Layout.wire, Layout.map_prod, Layout.map_atom]
    change p.val (L' z) U = _
    rw [p.val_eq_real _ hU, hg]
  · rw [p.val_eq_real _ hU, WithBot.coe_le_coe] at he
    apply (mul_le_mul_iff_right₀ hk).mp
    have := hg z₀
    unfold L' r' at this
    linarith only [he, this]
  · intro z t ht hbt
    have h₁ := hc.pull p (placed L z) hT hU ht.2 hbt
    have h₂ := hf (update z i b)
    rw [placed_update hi, update_self] at h₂
    dsimp only at h₁
    rw [hf, h₂] at h₁
    have := hg z
    unfold L' r' at this
    constructor <;> apply (mul_le_mul_iff_right₀ hk).mp <;> linarith only [h₁.1,h₁.2,this]
lemma pull_self (hk : 0 < k) (hi : Sum.inr i ∉ L.supp)
    (hf : ∀ z, p.real ((atom (z i) A).prod (placed L z)) T = k * f z + r)
    (hc : W {a,b} * log (Nat.card A) ≤ k*c) :
    Pull (fun x y => W {x,y}) i a b c f f := by
  intro z t ht hx
  dsimp [Between] at hx
  refine ⟨le_rfl, (mul_le_mul_iff_right₀ hk).mp ?_⟩
  have h₁ := (abs_sub_le_iff.mp (p.move_leg_left (placed L z) T (z i) b)).1
  have h₂ := hf (update z i b)
  rw [placed_update hi, update_self] at h₂
  rw [hf, h₂, hx.2] at h₁
  linarith only [h₁, mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ht.2)]
lemma split_step [Nonempty A]
    (hb : Billable p f) (hε : 0 < ε)
    (hk : 0 < k) (hi : Sum.inr i ∉ L.supp)
    (hf : ∀ z, p.val ((atom (z i) A).prod (placed L z)) T = ↑(k * f z + r))
    (s : Finset S) (ha : a ∈ s) (hb' : b ∈ s)
    (hs : ((atom (z₀ i) A).prod (placed L z₀)).supp ⊆ s)
    (hl : W s * log 2 ≤ k * ε) (c : ℝ) :
    ∃ g, Billable p g ∧ f z₀ ≤ g z₀ + ε ∧
      (Pull (fun x y => W {x,y}) i a b c f g ∨ Pull (fun x y => W {x,y}) i b a (-c) f g) := by
  have hT : T ≠ 0 := fun h => WithBot.coe_ne_bot ((hf z₀).symm.trans (p.val_eq_bot.mpr h))
  have hr z : p.real ((atom (z i) A).prod (placed L z)) T = k * f z + r := by
    rw [← WithBot.coe_eq_coe, ← p.val_eq_real _ hT, hf]
  rcases le_or_gt (W {a,b} * log (Nat.card A)) (k*c) with hc | hc
  · exact ⟨f, hb, le_add_of_nonneg_right hε.le, Or.inl (pull_self p hk hi hr hc)⟩
  rcases le_or_gt (W {b,a} * log (Nat.card A)) (k*(-c)) with hc' | hc'
  · exact ⟨f, hb, le_add_of_nonneg_right hε.le, Or.inr (pull_self p hk hi hr hc')⟩
  rw [Finset.pair_comm, mul_neg, neg_lt] at hc'
  obtain ⟨R,_,_,U,V,he,hU,hV⟩ := cut v T (abs_lt.mpr ⟨hc',hc⟩)
  have hw : (Layout.wire a b R).supp ⊆ s :=
    (Layout.supp_prod ..).trans (Set.union_subset
      ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ha))
      ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hb')))
  have h₁ := p.val_add_le ⟨a,ha⟩ ((Layout.supp_prod ..).trans (Set.union_subset hs hw))
      U (flipWire V)
  rw [he, p.val_tmul, hf, p.val_wire, ← WithBot.coe_add, val_flipWire] at h₁
  have h₂ := WithBot.coe_le_coe.mpr (show
      (k * (f z₀ - ε) + r + W {a,b} * log (Nat.card R)) + W s * log 2 ≤
      k * f z₀ + r + W {a,b} * log (Nat.card R) from by linarith only [hl])
  rw [WithBot.coe_add] at h₂
  rcases le_max_iff.mp (WithBot.le_of_add_le_add_right WithBot.coe_ne_bot (h₂.trans h₁))
    with h₃ | h₃
  · obtain ⟨g,hg,he,hp⟩ := hU.expensive p hk hT hi hr h₃
    exact ⟨_,hg,he,Or.inl hp⟩
  · rw [Finset.pair_comm a b] at h₃ hV
    rw [← mul_neg] at hV
    obtain ⟨g,hg,he,hp⟩ := hV.expensive p hk hT hi hr h₃
    exact ⟨_,hg,he,Or.inr hp⟩
theorem splits : Splits (fun a b => W {a,b}) (Billable (M := M) p) := by
  intro f hb i a b z₀ c ε hε
  obtain ⟨X,_,L,T,k,r,hk,hf⟩ := id hb
  have : Nonempty X := by
    have hT : T ≠ 0 := fun h => WithBot.coe_ne_bot ((hf z₀).symm.trans (p.val_eq_bot.mpr h))
    exact ⟨(Function.ne_iff.mp hT).choose⟩
  let s := insert a (insert b (placed L z₀).finite_supp.toFinset)
  have ha : a ∈ s := by simp [s]
  have hs := p.width_nonneg s ⟨a,ha⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (W s * log 2 / (k * ε))
  have hn₀ : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hl : W s * log 2 ≤ (n * k) * ε := by
    rw [mul_assoc]
    exact ((div_lt_iff₀ (by positivity)).mp hn).le
  obtain ⟨A,Y,_,_,_,L',e,_,hi,hL⟩ := (L.pow n).exists_split (.inr i)
  have he z : (placed L z).pow n =
      ((atom (z i) A).prod (placed L' z)).comap e := by
    calc
      _ = placed (L.pow n) z := (Layout.map_pi ..).symm
      _ = _ := by rw [hL]; simp [placed]
  cases nonempty_fintype A
  apply split_step p (T := tpow T n ∘ e.symm) (r := n*r) hb hε (mul_pos hn₀ hk) hi
    _ s ha (by simp [s]) _ hl
  · intro z
    rw [← p.val_comap _ _ e, ← he, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id, p.val_tpow, hf, ← WithBot.coe_nsmul, nsmul_eq_mul, mul_add, ← mul_assoc]
  · rw [← Layout.supp_comap _ e, ← he]
    intro x hx
    have := (placed L z₀).supp_pow n hx
    simp [s, this]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence.Tensor Joint
variable {S M K X : Type} [DecidableEq S] [Field K] [Finite X] {W : Finset S → ℝ}
  {v : AbsoluteValue K ℝ} (p : Price W v)
theorem real_between (L : Layout M X) (T : X → K) (a b z : M → S)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ i ∈ L.supp, W {a i,z i} = t * W {a i,b i} ∧ W {z i,b i} = (1-t) * W {a i,b i}) :
    p.real (L.map z) T ≤ (1-t) * p.real (L.map a) T + t * p.real (L.map b) T := by
  classical
  by_cases hT : T = 0
  · simp [hT]
  have hb : Billable p (fun x => p.real (L.map x) T) := by
    refine ⟨X, inferInstance, L.map Sum.inr, T, 1, 0, one_pos, fun x => ?_⟩
    rw [one_mul, add_zero, placed, ← Layout.map_comp]
    exact p.val_eq_real _ hT
  let modify (x : M → S) (i : M) := if i ∈ L.supp then x i else z i
  have he x : L.map (modify x) = L.map x := L.map_congr (fun i hi => if_pos hi)
  rw [← he a, ← he b]
  refine (splits p).joint (self p) (fun _ _ => congrArg W (Finset.pair_comm ..))
    L.finite_supp.toFinset ht ?_ ?_ hb
  · intro i
    by_cases hi : i ∈ L.supp
    · simpa [Between, modify, hi] using h i hi
    · simp [Between, modify, hi, p.width_singleton]
  · intro i hi
    simp only [Set.Finite.mem_toFinset] at hi
    simp [modify, hi]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Convex ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence.Tensor Filter Topology
variable {K M X : Type} [Field K] [Finite X] {v : AbsoluteValue K ℝ}
  (p : PlanePrice v)
theorem convexOn_real (L : Layout M X) (T : X → K) :
    ConvexOn ℝ Set.univ (fun z => p.real (L.map z) T) := by
  classical
  refine ⟨convex_univ, ?_⟩
  rintro h - k - a b ha hb hab
  obtain rfl : a = 1 - b := by linarith
  refine p.real_between L T h k _ ⟨hb, by linarith⟩ ?_
  intro i _
  simp only [Flat.Cap.width_pair, dist_eq_norm, Pi.add_apply, Pi.smul_apply]
  rw [show h i - ((1 - b) • h i + b • k i) = b • (h i - k i) by module,
    show (1 - b) • h i + b • k i - k i = (1 - b) • (h i - k i) by module,
    norm_smul, Real.norm_of_nonneg hb, norm_smul, Real.norm_of_nonneg ha]
  exact ⟨rfl,rfl⟩
lemma translation_le (L : Layout Plane X) (T : X → K) (z : Plane) :
    p.real (L.map (· + z)) T ≤ p.real L T := by
  by_cases hT : T = 0
  · simp [hT]
  have : Nonempty X := ⟨(Function.ne_iff.mp hT).choose⟩
  obtain ⟨x,hx⟩ := Finite.exists_max (v ∘ T)
  let f (t : ℝ) (i : Plane) := (1 - t) • i + z
  have hf : Continuous f := by unfold f; fun_prop
  have h := ((p.continuous_real_map L T).comp hf).tendsto 0
  simp only [Function.comp_def, show f 0 = (· + z) by ext; simp [f]] at h
  refine le_of_tendsto (h.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  have h₁ := (p.convexOn_real L T).2 (Set.mem_univ id) (Set.mem_univ (fun _ => t⁻¹ • z))
    (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel ..)
  dsimp only at h₁
  rw [show (1 - t) • id + t • (fun _ => t⁻¹ • z) = f t by ext; simp [f, ht.1.ne'],
    Layout.map_id, Layout.map_const, smul_eq_mul, smul_eq_mul] at h₁
  have h₂ : p.real (Layout.atom (t⁻¹ • z) X) T ≤ p.real L T := by
    rw [← WithBot.coe_le_coe, ← p.val_eq_real _ hT, ← p.val_eq_real _ hT, p.val_atom _ T x hx]
    exact p.entry_le_val ..
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ ht.1.le]
theorem translation (L : Layout Plane X) (T : X → K) (z : Plane) :
    p.real (L.map (· + z)) T = p.real L T := by
  apply le_antisymm (p.translation_le L T z)
  have := p.translation_le (L.map (· + z)) T (-z)
  rwa [← Layout.map_comp, show (· + -z) ∘ (· + z) = id by ext; simp, Layout.map_id] at this
theorem val_translation (L : Layout Plane X) (T : X → K) (z : Plane) :
    p.val (L.map (· + z)) T = p.val L T := by
  by_cases h : T = 0
  · simp [h]
  rw [p.val_eq_real _ h, p.val_eq_real _ h, p.translation]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Tangent ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor Filter Topology
open scoped Classical
variable {R K F : Type} [CommRing R] [Field K] [Field F]
public structure Residue (R K F : Type) [CommRing R] [Field K] [Field F] where
  v : AbsoluteValue K ℝ
  p : PlanePrice v
  i : R →+* K
  j : R →+* F
  surj : Function.Surjective j
  integral (r : R) : v (i r) ≤ 1
  vanish (r : R) : v (i r) < 1 ↔ j r = 0
namespace Residue
variable (D : Residue R K F)
  {X Y : Type} [Finite X] [Finite Y] (L : Layout Plane X) (T : X → R)
lemma unit {r : R} (hr : D.j r ≠ 0) : D.v (D.i r) = 1 :=
  le_antisymm (D.integral r) (not_lt.mp ((D.vanish r).not.mpr hr))
public def rate (a : ℝ) :=
  scaleBot a⁻¹ (D.p.val (L.map (a • ·)) (D.i ∘ T))
lemma collapse : D.p.val (L.map (0 : Plane → Plane)) (D.i ∘ T) ≤ 0 := by
  change D.p.val (L.map (fun _ => 0)) _ ≤ _
  rw [L.map_const]
  exact D.p.val_pure_le_zero (Layout.at_atom _ _).pure (fun _ => D.integral _)
lemma rate_mono : MonotoneOn (D.rate L T) (Set.Ioi 0) := by
  intro a ha b hb hab
  by_cases hT : D.i ∘ T = 0
  · simp [rate, hT]
  change 0 < a at ha
  change 0 < b at hb
  have h₁ : 0 ≤ 1 - a / b := sub_nonneg.mpr ((div_le_one hb).mpr hab)
  have h₂ := (D.p.convexOn_real L (D.i ∘ T)).2 (Set.mem_univ (0 : Plane → Plane))
    (Set.mem_univ (b • ·)) h₁ (div_nonneg ha.le hb.le) (sub_add_cancel ..)
  dsimp only at h₂
  rw [smul_zero, zero_add,
    show (a / b) • (b • ·) = (a • · : Plane → Plane) from funext fun _ => by
      rw [Pi.smul_apply, smul_smul, div_mul_cancel₀ a hb.ne'],
    smul_eq_mul, smul_eq_mul] at h₂
  have hc := D.collapse L T
  rw [D.p.val_eq_real _ hT, ← WithBot.coe_zero, WithBot.coe_le_coe] at hc
  rw [rate, rate, D.p.val_eq_real _ hT, D.p.val_eq_real _ hT,
      scaleBot_coe, scaleBot_coe, WithBot.coe_le_coe, inv_mul_le_iff₀ ha]
  exact h₂.trans ((add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos h₁ hc)).trans_eq
    (by rw [div_eq_mul_inv, mul_assoc]))
public def tangent : WithBot ℝ :=
  sInf (D.rate L T '' Set.Ioi 0)
lemma tangent_le_rate {a : ℝ} (ha : 0 < a) : D.tangent L T ≤ D.rate L T a :=
  csInf_le ⟨⊥, fun _ _ => bot_le⟩ ⟨a,ha,rfl⟩
lemma tangent_le : D.tangent L T ≤ D.p.val L (D.i ∘ T) := by
  simpa only [rate, show ((1 : ℝ) • ·) = id (α := Plane) by ext; simp,
    Layout.map_id, inv_one, scaleBot_one] using D.tangent_le_rate L T zero_lt_one
lemma tendsto : Tendsto (D.rate L T) (𝓝[>] 0) (𝓝 (D.tangent L T)) := by
  apply tendsto_order.mpr
  constructor
  · exact fun r hr => eventually_mem_nhdsWithin.mono fun _ ha =>
      hr.trans_le (D.tangent_le_rate L T ha)
  · intro r hr
    unfold tangent at hr
    obtain ⟨_,⟨b,hb,rfl⟩,h⟩ :=
      (csInf_lt_iff ⟨⊥, fun _ _ => bot_le⟩ (Set.nonempty_Ioi.image _)).mp hr
    filter_upwards [Ioc_mem_nhdsGT (show 0 < b from hb)] with a ha
    exact (D.rate_mono L T ha.1 hb ha.2).trans_lt h
lemma tangent_nonneg (hT : D.j ∘ T ≠ 0) : 0 ≤ D.tangent L T := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hT
  apply ge_of_tendsto (D.tendsto L T)
  filter_upwards [self_mem_nhdsWithin] with a ha
  have h := D.p.entry_le_val (L.map (a • ·)) (D.i ∘ T) x
  rw [Function.comp_apply, D.unit hx, logBot_one] at h
  exact (scaleBot_zero _).symm.trans_le (scaleBot_mono (inv_pos.mpr ha).le h)
lemma tangent_eq_bot : D.tangent L T = ⊥ ↔ D.j ∘ T = 0 := by
  constructor
  · exact fun h => by_contradiction fun hT =>
      (WithBot.bot_lt_coe 0).not_ge ((D.tangent_nonneg L T hT).trans_eq h)
  intro hT
  cases he : D.tangent L T with
  | bot => rfl
  | coe r =>
    have hi : D.i ∘ T ≠ 0 := fun h => (WithBot.bot_lt_coe r).not_ge
      (he.symm.trans_le ((D.tangent_le L T).trans_eq (D.p.val_eq_bot.mpr h)))
    let g (a : ℝ) := D.p.real (L.map (a • ·)) (D.i ∘ T)
    have hg : Continuous g := (D.p.continuous_real_map L _).comp (by fun_prop)
    have hl : 0 ≤ g 0 := by
      have hl : Tendsto (fun a => a * r) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_nhdsWithin_of_tendsto_nhds
          (s := Set.Ioi 0) (continuous_id.tendsto (0 : ℝ))).mul_const r
      refine le_of_tendsto_of_tendsto hl ((hg.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with a ha
      have := D.tangent_le_rate L T ha
      rwa [he, rate, D.p.val_eq_real _ hi, scaleBot_coe, WithBot.coe_le_coe,
        le_inv_mul_iff₀ ha] at this
    have : Nonempty X := ⟨(Function.ne_iff.mp hi).choose⟩
    obtain ⟨x,hx⟩ := Finite.exists_max (D.v ∘ D.i ∘ T)
    have hc := WithBot.coe_le_coe.mpr hl
    simp only [g, zero_smul, Layout.map_const] at hc
    rw [← D.p.val_eq_real _ hi, D.p.val_atom _ _ x hx, WithBot.coe_zero, ← logBot_one,
        logBot_le_logBot zero_le_one (D.v.nonneg _)] at hc
    exact False.elim (((D.vanish _).mpr (congrFun hT x)).not_ge hc)
variable {I : Type} [Fintype I]
lemma tangent_sum {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (T : I → X → R) :
    let rhs := soft (Flat.width s) (fun i => D.tangent L (T i))
    D.tangent L (∑ i, T i) ≤ rhs ∧
    (IsBlock s L (fun i => D.i ∘ T i) → D.tangent L (∑ i, T i) = rhs) := by
  have step : ∀ a : ℝ, 0 < a →
      let rhs := soft (Flat.width s) (fun i => D.rate L (T i) a)
      D.rate L (∑ i, T i) a ≤ rhs ∧
      (IsBlock s L (fun i => D.i ∘ T i) → D.rate L (∑ i, T i) a = rhs) := by
    intro a ha
    have haL : (L.map (a • ·)).supp ⊆ (s.image (a • ·) : Finset Plane) := by
      simpa using Set.image_mono (f := (a • ·)) hL
    have hi : (D.i ∘ ∑ i, T i) = ∑ i, D.i ∘ T i := by ext; simp
    dsimp only [rate]
    have haW : Flat.width s = a⁻¹ * Flat.width (s.image (a • ·)) := by
      rw [Flat.width_image_smul s ha.le, inv_mul_cancel_left₀ ha.ne']
    rw [haW, ← scaleBot_soft (inv_pos.mpr ha), hi]
    constructor
    · exact scaleBot_mono (inv_pos.mpr ha).le (D.p.val_sum_le_soft (hs.image _) haL _)
    · intro h
      apply congrArg
      refine D.p.direct (hs.image _) haL ?_
      intro z hz i j x y he
      obtain ⟨z,hz',rfl⟩ := Finset.mem_image.mp hz
      exact h z hz' i j x y (he z rfl)
  intro rhs
  have hr : Tendsto (fun a => soft (Flat.width s) (fun i => D.rate L (T i) a))
      (𝓝[>] 0) (𝓝 rhs) :=
    ((continuous_soft (D.p.width_nonneg s hs)).tendsto _).comp
      (tendsto_pi_nhds.mpr (fun i => D.tendsto L (T i)))
  constructor
  · refine le_of_tendsto_of_tendsto (D.tendsto L _) hr ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact (step a ha).1
  · intro h
    refine tendsto_nhds_unique_of_eventuallyEq (D.tendsto L _) hr ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact (step a ha).2 h
private lemma soft_pair_bot (w : ℝ) (f : Fin 2 → WithBot ℝ) (hf : f 1 = ⊥) :
    soft w f = f 0 := by
  by_cases hw : w = 0
  · rw [hw, soft_zero, show Finset.univ = ({0,1} : Finset (Fin 2)) by decide]
    simp [hf]
  apply scaleBot_injective (inv_ne_zero hw)
  apply expBot_injective
  simp [expBot_soft hw, Fin.sum_univ_two, hf]
variable {T} in
lemma tangent_congr {T' : X → R} (h : D.j ∘ T = D.j ∘ T') :
    D.tangent L T = D.tangent L T' := by
  have step {T T' : X → R} (h : D.j ∘ T = D.j ∘ T') : D.tangent L T ≤ D.tangent L T' := by
    have hs := Finset.insert_nonempty 0 L.finite_supp.toFinset
    have hbot : D.tangent L (T - T') = ⊥ := (D.tangent_eq_bot ..).mpr (by
      funext x
      rw [Function.comp_apply, Pi.sub_apply, map_sub]
      exact sub_eq_zero.mpr (congrFun h x))
    have hl := (D.tangent_sum L hs (by simp) ![T', T - T']).1
    rw [Fin.sum_univ_two, soft_pair_bot _ _ hbot] at hl
    simpa using hl
  exact le_antisymm (step h) (step h.symm)
lemma tangent_scale {a : ℝ} (ha : 0 < a) :
    D.tangent (L.map (a • ·)) T = scaleBot a (D.tangent L T) := by
  have hm : Tendsto (fun b => b * a) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Set.Ioi 0) (continuous_id.tendsto (0 : ℝ))).mul_const a
    · filter_upwards [self_mem_nhdsWithin] with b hb
      exact mul_pos hb ha
  apply tendsto_nhds_unique_of_eventuallyEq (D.tendsto _ _)
    (((continuous_scaleBot ha).tendsto _).comp ((D.tendsto L T).comp hm))
  refine Eventually.of_forall fun b => ?_
  simp only [Function.comp_apply, rate, scaleBot_scaleBot, mul_inv_rev,
    mul_inv_cancel_left₀ ha.ne', ← Layout.map_comp, Function.comp_def, smul_smul]
public def lift (x : F) := if x = 0 then 0 else (D.surj x).choose
@[simp] lemma j_lift (x : F) : D.j (D.lift x) = x := by
  unfold lift
  split
  · simp_all
  · exact (D.surj x).choose_spec
omit [Finite X] in
lemma lift_pure {f : X → F} (hf : L.Pure f) :
    ∃ g : X → R, L.Pure g ∧ D.j ∘ g = f := by
  obtain ⟨s,c,h,hat,hf⟩ := hf
  refine ⟨fun x => D.lift c * ∏ i ∈ s, D.lift (h i x),
    ⟨s, D.lift c, (fun i x => D.lift (h i x)), (fun i => (hat i).then_apply _), (fun _ => rfl)⟩,
    by ext; simp [hf]⟩
public def val (f : X → F) := D.tangent L (D.lift ∘ f)
lemma val_of_lift {f : X → F} (h : D.j ∘ T = f) : D.val L f = D.tangent L T :=
  D.tangent_congr L (by ext; simp [← h])
lemma val_eq_bot {f : X → F} : D.val L f = ⊥ ↔ f = 0 := by
  simp [val, tangent_eq_bot, Function.comp_def]
lemma val_zero : D.val L 0 = ⊥ := D.val_eq_bot L |>.mpr rfl
lemma val_tmul (M : Layout Plane Y) (U V) :
    D.val (L.prod M) (tmul U V) = D.val L U + D.val M V := by
  rw [D.val_of_lift _ (tmul (D.lift ∘ U) (D.lift ∘ V)) (by ext; simp), val, val]
  apply tendsto_nhds_unique_of_eventuallyEq (D.tendsto _ _) ((D.tendsto L _).add (D.tendsto M _))
  refine Eventually.of_forall fun a => ?_
  have hi (T : X → R) (S : Y → R) : D.i ∘ tmul T S = tmul (D.i ∘ T) (D.i ∘ S) := by
    ext; simp
  simp only [rate, Layout.map_prod, hi, D.p.val_tmul, scaleBot_add]
lemma val_smul (c : F) (U) :
    D.val L (c • U) = logBot (trivAV F c) + D.val L U := by
  obtain rfl|hc := eq_or_ne c 0
  · simp [val_zero]
  rw [D.val_of_lift _ (D.lift c • (D.lift ∘ U)) (by ext; simp), trivAV_eq_one hc,
    logBot_one, zero_add, val]
  apply tendsto_nhds_unique_of_eventuallyEq (D.tendsto _ _) (D.tendsto _ _)
  refine Eventually.of_forall fun a => ?_
  have hi : D.i ∘ (D.lift c • (D.lift ∘ U)) = D.i (D.lift c) • (D.i ∘ (D.lift ∘ U)) := by
    ext; simp
  rw [rate, rate, hi, D.p.val_smul, D.unit (by simpa), logBot_one, zero_add]
lemma val_mono {X : Type} [Fintype X] {L : Layout Plane X} {M : Layout Plane Y} {U V}
    {f : X × Y → F} (hf : (L.prod M).Pure f)
    (h : ∀ y, V y = ∑ x, U x * f (x,y)) :
    D.val M V ≤ D.val L U := by
  obtain ⟨g,hg,rfl⟩ := D.lift_pure _ hf
  rw [D.val_of_lift _ (fun y => ∑ x, D.lift (U x) * g (x,y)) (by ext; simp [h]), val]
  apply le_of_tendsto_of_tendsto (D.tendsto _ _) (D.tendsto _ _)
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [rate, rate]
  have hp := (hg.map (a • ·)).hom D.i
  rw [Layout.map_prod] at hp
  exact scaleBot_mono (inv_pos.mpr ha).le (D.p.mono_kernel hp (fun _ => D.integral _) (by simp))
lemma val_direct {s : Finset Plane} {U : I → X → F}
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (hU : IsBlock s L U) :
    D.val L (∑ i, U i) = soft (Flat.width s) (fun i => D.val L (U i)) := by
  rw [D.val_of_lift _ (∑ i, D.lift ∘ U i) (by ext; simp)]
  refine (D.tangent_sum L hs hL _).2 ?_
  intro z hz i j x y he hx hy
  refine hU z hz i j x y he (fun h => hx ?_) (fun h => hy ?_) <;> simp [h, lift]
public def coldPrice : ColdPrice F where
  val L T := D.val L T
  ultra := trivAV_ultra F
  val_eq_bot := D.val_eq_bot _
  val_tmul L M T U := D.val_tmul L M T U
  val_smul L c T := D.val_smul L c T
  mono_kernel hf _ h := D.val_mono hf h
  width_nonneg := D.p.width_nonneg
  width_singleton := D.p.width_singleton
  direct hs hL hU := D.val_direct _ hs hL hU
  hom _ _ _ ha := D.tangent_scale _ _ ha
end Residue
theorem exists_residue {v : AbsoluteValue K ℝ} (p : PlanePrice v)
    (i : R →+* K) (j : R →+* F) (hj : Function.Surjective j)
    (hi : ∀ r, v (i r) ≤ 1) (h : ∀ r, v (i r) < 1 ↔ j r = 0) :
    ∃ J : ColdPrice F, ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → R),
      J.val L (j ∘ T) ≤ p.val L (i ∘ T) := by
  let D : Residue R K F := ⟨v,p,i,j,hj,hi,h⟩
  exact ⟨D.coldPrice, fun L T => (D.val_of_lift L T rfl).trans_le (D.tangent_le L T)⟩
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Residue ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
variable {A K F : Type} [Field A] [Field K] [NumberField K] [Field F]
theorem ProductFormulaAt.exists_reduction {H : ColdPrice A} {i : K →+* A} (h : H.ProductFormulaAt i)
    (ρ : 𝓞 K →+* F) (hρ : Function.Surjective ρ) :
    ∃ J : ColdPrice F, ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → 𝓞 K),
      J.val L (ρ ∘ T) ≤ H.val L (fun x => i (T x)) := by
  have hmax := RingHom.ker_isMaximal_of_surjective ρ hρ
  let v : FinPlace K :=
    ⟨RingHom.ker ρ, hmax.isPrime,
      Ring.ne_bot_of_isMaximal_of_not_isField hmax (RingOfIntegers.not_isField K)⟩
  obtain ⟨P⟩ := h.sample_nonempty zero_lt_one v
  let j := i.comp (algebraMap (𝓞 K) K)
  have hj r : P.av (j r) = v.abv r := (P.av_map r).trans (Real.rpow_one _)
  have hi r : P.av (j r) ≤ 1 := (hj r).trans_le (v.abv_le_one r)
  have hv r : P.av (j r) < 1 ↔ ρ r = 0 := by
    rw [hj, v.abv_lt_one_iff]; rfl
  obtain ⟨J,hJ⟩ := P.price.exists_residue j ρ hρ hi hv
  exact ⟨J, fun L T => (hJ L T).trans (P.upper L (fun _ => hi _))⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Move ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor View
variable {S K X Y : Type} [Field K] [Finite X]
  {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
namespace Price
theorem cost_move_copy [DecidableEq S] [Finite Y] (p : Price W v)
    (V : View S X) (T : X → K) (f : X → Y) (s t : S) :
    p.cost (V ⊔ copy t f) T ≤
      p.cost (V ⊔ copy s f) T + ↑(W {s,t} * Real.log (Nat.card Y)) := by
  let g (x : X) := (V.encode x, f x)
  have hv (i : S) :
      (V.layout.prod (Layout.atom i Y)).view.comap g = V ⊔ copy i f := by
    apply View.ext; intro _ _ _; simp [g]
  rw [p.cost_realize _ _ (hv _), p.cost_realize _ _ (hv _)]
  by_cases h : push g T = 0
  · simp [h]
  rw [p.val_eq_real _ h, p.val_eq_real _ h, ← WithBot.coe_add, WithBot.coe_le_coe,
    ← sub_le_iff_le_add']
  exact (abs_sub_le_iff.mp (p.move_leg ..)).2
theorem cost_add_copy [DecidableEq S] [Finite Y] (p : Price W v)
    (V : View S X) (T : X → K) (f : X → Y) (s t : S) (hf : V.Has s f) :
    p.cost (V ⊔ copy t f) T ≤
      p.cost V T + ↑(W {s,t} * Real.log (Nat.card Y)) := by
  simpa only [sup_eq_left.mpr hf.copy_le] using p.cost_move_copy V T f s t
theorem continuous_cost_map_real (p : PlanePrice v) (V : View S X) (T : X → K) :
    Continuous fun f => (p.cost (V.map f) T).unbotD 0 := by
  simp only [cost_map]
  exact p.continuous_real_map ..
theorem continuous_cost_map (p : PlanePrice v) (V : View S X) (T : X → K) :
    Continuous fun f => p.cost (V.map f) T := by
  simp only [cost_map]
  by_cases h : V.expand T = 0
  · simp [h, continuous_const]
  simp only [p.val_eq_real _ h]
  exact WithBot.continuous_coe.comp (p.continuous_real_map ..)
end Price
theorem ColdPrice.cost_hom (p : ColdPrice K) (V : View Plane X) (T : X → K)
    {a : ℝ} (ha : 0 < a) :
    p.cost (V.map (a • ·)) T = scaleBot a (p.cost V T) := by
  rw [Price.cost_map, p.hom _ _ ha]
  rfl
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Convex ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
variable {S K X : Type} [Field K] [Finite X] {v : AbsoluteValue K ℝ}
namespace Price
theorem convexOn_cost (p : PlanePrice v) (V : View S X) (T : X → K) :
    ConvexOn ℝ Set.univ (fun f => (p.cost (V.map f) T).unbotD 0) := by
  simp only [cost_map]
  exact p.convexOn_real ..
theorem cost_translation (p : PlanePrice v) (V : View Plane X) (T : X → K) (z : Plane) :
    p.cost (V.map (· + z)) T = p.cost V T := by
  rw [cost_map, p.val_translation]
  rfl
theorem cost_convex (p : PlanePrice v) (V : View S X) (T : X → K)
    (f g : S → Plane) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    p.cost (V.map (a • f + b • g)) T ≤
      scaleBot a (p.cost (V.map f) T) + scaleBot b (p.cost (V.map g) T) := by
  simp only [cost_map]
  by_cases h : V.expand T = 0
  · simp [h]
  simp only [p.val_eq_real _ h, scaleBot_coe, ← WithBot.coe_add, WithBot.coe_le_coe]
  exact (p.convexOn_real ..).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
end Price
theorem ColdPrice.cost_map_add_le (p : ColdPrice K) (V : View S X) (T : X → K)
    (f g : S → Plane) :
    p.cost (V.map (f + g)) T ≤ p.cost (V.map f) T + p.cost (V.map g) T := by
  have h : (0 : ℝ) < 1 / 2 := by norm_num
  rw [← scaleBot_le_scaleBot h, ← p.cost_hom _ T h, scaleBot_add, View.map_map]
  simpa only [← smul_add] using! p.cost_convex V T f g h.le h.le (by norm_num)
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Convexity ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
variable {S E K : Type} [Field K] {v : AbsoluteValue K ℝ} [Finite E]
namespace Price
variable (p : PlanePrice v)
omit [Finite E] in
private lemma sup_map (V : View Plane E) (W : View S E) (f : S → Plane) :
    V ⊔ W.map f = (V.map Sum.inl ⊔ W.map Sum.inr).map (Sum.elim id f) := by
  rw [View.map_sup, View.map_map, View.map_map,
    show Sum.elim id f ∘ Sum.inl = id from rfl, View.map_id]; rfl
lemma cost_sup_map_eq_bot (V : View Plane E) (W : View S E)
    (T : E → K) (f g : S → Plane) :
    p.cost (V ⊔ W.map f) T = ⊥ ↔ p.cost (V ⊔ W.map g) T = ⊥ := by
  rw [sup_map V W f, cost_map_eq_bot, sup_map V W g, cost_map_eq_bot]
lemma convexOn_cost_sup_map (V : View Plane E) (W : View S E) (T : E → K) :
    ConvexOn ℝ Set.univ (fun f => (p.cost (V ⊔ W.map f) T).unbotD 0) := by
  refine ⟨convex_univ, ?_⟩
  intro f _ g _ a b ha hb hab
  have h : Sum.elim id (a • f + b • g) = a • Sum.elim id f + b • Sum.elim id g := by
    funext i; cases i <;> simp [← add_smul, hab]
  dsimp only
  rw [sup_map, h, sup_map V W f, sup_map V W g]
  exact (p.convexOn_cost _ T).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
lemma convexOn_cost_sup_scale (V W : View Plane E) (T : E → K) :
    ConvexOn ℝ Set.univ
      (fun r : ℝ => (p.cost (V ⊔ W.map (r • ·)) T).unbotD 0) := by
  refine ⟨convex_univ, ?_⟩
  intro r _ s _ a b ha hb hab
  have h : (fun x : Plane => (a • r + b • s) • x) =
      a • (fun x : Plane => r • x) + b • (fun x : Plane => s • x) := by
    funext x; simp only [smul_eq_mul, add_smul, mul_smul]; rfl
  dsimp only
  rw [h]
  exact (p.convexOn_cost_sup_map ..).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
lemma convex_free (V : View Plane E) (W : View S E) (T : E → K) :
    Convex ℝ {f | p.cost (V ⊔ W.map f) T = p.cost V T} := by
  intro f hf g hg a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hf hg ⊢
  refine le_antisymm ?_ (p.cost_mono le_sup_left _)
  rcases eq_or_ne (p.cost V T) ⊥ with he | he
  · exact ((p.cost_sup_map_eq_bot V W T _ f).mpr (hf.trans he)).le.trans bot_le
  have h := (p.convexOn_cost_sup_map V W T).2 (Set.mem_univ f) (Set.mem_univ g) ha hb hab
  dsimp only at h
  rw [hf, hg, ← add_smul, hab, one_smul] at h
  exact (WithBot.le_coe_unbotD _ _).trans ((WithBot.coe_le_coe.mpr h).trans (lift_unbotD he).le)
lemma convex_free_copy (V : View Plane E) {X : Type} (x : E → X) (T : E → K) :
    Convex ℝ {s | p.cost (V ⊔ View.copy s x) T = p.cost V T} := by
  have h := p.convex_free V (View.copy () x) T
  simp only [View.map_copy] at h
  intro s hs t ht
  exact h (show (fun _ => s) ∈ _ from hs) (show (fun _ => t) ∈ _ from ht)
variable {V : View Plane E} {X : Type}
private lemma cost_sup_copy_aux (T : E → K)
    {s : Plane} {x : E → X} (h : V.Holds s x) :
    ∀ W : View Plane E, V ≤ W → p.cost (W ⊔ View.copy s x) T = p.cost W T := by
  induction h with
  | actual hx =>
    intro W h
    rw [sup_eq_left.mpr (hx.copy_le.trans h)]
  | @combine s _ _ _ x y z _ _ h ihx ihy =>
    intro W hw
    refine le_antisymm ?_ (p.cost_mono le_sup_left _)
    calc
      _ ≤ p.cost (W ⊔ View.copy s x ⊔ View.copy s y) T := by
        apply p.cost_mono
        exact fun _ _ _ ⟨⟨hw', hx⟩, hy⟩ => ⟨hw', fun e => h _ _ (hx e) (hy e)⟩
      _ = p.cost W T := by rw [ihy _ (hw.trans le_sup_left), ihx _ hw]
  | segment _ _ ha hb hab ihs iht =>
    intro W hw
    exact p.convex_free_copy W _ T (ihs W hw) (iht W hw) ha hb hab
lemma cost_sup_copy (T : E → K) {s : Plane} {x : E → X} (h : V.Holds s x) :
    p.cost (V ⊔ View.copy s x) T = p.cost V T :=
  p.cost_sup_copy_aux T h V le_rfl
private lemma cost_sup_eq (T : E → K)
    {ι : Type*} (t : Finset ι) (U : ι → View Plane E)
    (h : ∀ i ∈ t, ∀ W : View Plane E, V ≤ W → p.cost (W ⊔ U i) T = p.cost W T) :
    p.cost (V ⊔ t.sup U) T = p.cost V T := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t _ ih =>
    rw [Finset.sup_insert, sup_comm (U i), ← sup_assoc,
      h i (Finset.mem_insert_self ..) _ le_sup_left]
    exact ih fun j hj => h j (Finset.mem_insert_of_mem hj)
lemma cost_sup_copies (T : E → K) {s : Finset Plane} {x : E → X} (h : V.HoldsOn s x) :
    p.cost (V ⊔ View.copies s x) T = p.cost V T := by
  rw [View.copies_eq_sup]
  exact p.cost_sup_eq T _ _ (fun i hi => p.cost_sup_copy_aux T (h i hi))
lemma cost_sup_join_copies (T : E → K) {ι : Type*} [Finite ι] {X : ι → Type}
    (s : ι → Finset Plane) (x : ∀ i, E → X i)
    (h : ∀ i, V.HoldsOn (s i) (x i)) :
    p.cost (V ⊔ View.join fun i => View.copies (s i) (x i)) T = p.cost V T := by
  cases nonempty_fintype ι
  rw [View.join_eq_sup]
  exact p.cost_sup_eq T _ _ (fun i _ _ hw => p.cost_sup_copies T ((h i).mono hw))
lemma center_sup_copy {s : Plane} {x : E → X} (h : V.center.Holds s x) :
    p.center (V ⊔ View.copy s x) = p.center V := by
  rw [center, center, View.center_sup_left, p.cost_sup_copy 1 h]
lemma center_sup_copies {s : Finset Plane} {x : E → X} (h : V.center.HoldsOn s x) :
    p.center (V ⊔ View.copies s x) = p.center V := by
  rw [center, center, View.center_sup_left, p.cost_sup_copies 1 h]
lemma center_sup_join_copies {ι : Type*} [Finite ι] {X : ι → Type}
    (s : ι → Finset Plane) (x : ∀ i, E → X i)
    (h : ∀ i, V.center.HoldsOn (s i) (x i)) :
    p.center (V ⊔ View.join fun i => View.copies (s i) (x i)) = p.center V := by
  rw [center, center, View.center_sup_left, p.cost_sup_join_copies 1 s x h]
lemma convexOn_center (U : View S E) :
    ConvexOn ℝ Set.univ (fun f => p.center (U.map f)) := by
  simp only [center, View.center, sup_comm _ (View.atom _ _)]
  exact p.convexOn_cost_sup_map ..
lemma center_map_zero (V : View S E) :
    p.center (V.map (fun _ => 0)) = 0 := by
  have h : (V.map (fun _ => (0 : Plane))).center = (⊥ : View Plane E).center := by
    refine View.center_ext fun s hs a b => ?_
    simp [hs.symm]
  rw [← p.center_center, h, p.center_center, center_bot]
end Price
namespace ColdPrice
lemma center_hom (p : ColdPrice K) (V : View Plane E) {a : ℝ} (ha : 0 ≤ a) :
    p.center (V.map (a • ·)) = a * p.center V := by
  rcases ha.eq_or_lt with rfl | h
  · simp [Price.center_map_zero]
  rw [Price.center, Price.center, ← V.map_center _ (smul_zero a),
    p.cost_hom _ _ h]
  cases p.cost V.center 1
  · exact (mul_zero _).symm
  · rfl
lemma center_map_add_le (p : ColdPrice K) (V : View S E) (f g : S → Plane) :
    p.center (V.map (f + g)) ≤ p.center (V.map f) + p.center (V.map g) := by
  have hm : (0 : ℝ) ≤ 1/2 := by norm_num
  have h := (p.convexOn_center V).2 (Set.mem_univ f) (Set.mem_univ g) hm hm (by norm_num)
  dsimp only at h
  rw [← smul_add, show (1/2 : ℝ) • (f + g) = ((1/2 : ℝ) • ·) ∘ (f + g) from rfl,
    ← View.map_map, p.center_hom _ hm, smul_eq_mul, smul_eq_mul] at h
  linarith
end ColdPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Label.MaskConvexity ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
variable {ι E G K : Type} [Finite ι] [AddCommGroup G] [Field K]
  {v : AbsoluteValue K ℝ}
lemma View.sup_read (V W : View Plane E) (x : E → G) (s : ι → Finset Plane) :
    (V ⊔ W).read x s = V.read x s ⊔ W.comap Shares.base :=
  sup_right_comm (V.comap _) (W.comap _) _
namespace Price
variable [Finite E] [Finite G] (p : PlanePrice v)
lemma maskCost_eq_zero [Nonempty E] [Nonempty ι]
    {V : View Plane E} {x : E → G} {s : ι → Finset Plane} (h : V.Shared x s) :
    p.maskCost V x s = 0 := by
  obtain ⟨u, hu, h⟩ := h
  let U := View.join fun i => View.copies (s i) (u i)
  have h₁ : p.center (V ⊔ U) = p.center V := p.center_sup_join_copies _ _ h
  have h₂ : p.center ((V ⊔ U).read x s) = p.center (V.read x s) := by
    rw [View.sup_read]
    exact p.center_sup_join_copies s (fun i => u i ∘ Shares.base) fun i =>
      (h i).pull_center ((V.comap_le_read x s).trans (V.read x s).le_center)
  have hh : p.maskCost (V ⊔ U) x s = 0 := by
    apply p.maskCost_eq_zero_of_has _ _ _ u hu
    exact fun i t ht _ _ e => e.1.2 i ht
  simpa only [maskCost, h₁, h₂] using hh
end Price
open scoped Classical
public def scaleSites (s : ι → Finset Plane) (r : ℝ) : ι → Finset Plane :=
  fun i => (s i).image (r • ·)
omit [Finite ι] in
@[simp] lemma scaleSites_one (s : ι → Finset Plane) : scaleSites s 1 = s := by
  funext i
  simp [scaleSites]
omit [Finite ι] in
lemma eq_zero_of_mem_scale {s : ι → Finset Plane} {i : ι} {t : Plane}
    (h : t ∈ scaleSites s 0 i) : t = 0 := by
  obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h
  exact zero_smul _ _
lemma View.read_scaleSites_bot (x : E → G) (s : ι → Finset Plane) (r : ℝ) :
    (⊥ : View Plane E).read x (scaleSites s r) =
      ((⊥ : View Plane E).read x s).map (r • ·) := by
  simp [View.read, View.map_sup, View.map_copy, View.map_join, View.map_copies, scaleSites]
lemma View.read_scaleSites (V : View Plane E) (x : E → G) (s : ι → Finset Plane) (r : ℝ) :
    V.read x (scaleSites s r) =
      V.comap Shares.base ⊔ ((⊥ : View Plane E).read x s).map (r • ·) := by
  rw [← View.read_scaleSites_bot]
  simp [View.read]
variable [Finite E] [Finite G]
lemma Price.convexOn_cost_read (p : PlanePrice v)
    (V : View Plane E) (T : E → K) (x : E → G) (s : ι → Finset Plane) :
    ConvexOn ℝ Set.univ (fun r =>
      (p.cost (V.read x (scaleSites s r)) (T ∘ Shares.base)).unbotD 0) := by
  simp only [V.read_scaleSites]
  exact p.convexOn_cost_sup_scale ..
lemma Price.convexOn_center_read (p : PlanePrice v)
    (V : View Plane E) (x : E → G) (s : ι → Finset Plane) :
    ConvexOn ℝ Set.univ (fun r => p.center (V.read x (scaleSites s r))) := by
  simp only [Price.center, V.center_read]
  exact p.convexOn_cost_read V.center 1 x s
namespace ColdPrice
variable (p : ColdPrice K)
lemma baseline_image_smul (G : Type) [AddCommGroup G] [Finite G]
    (s : ι → Finset Plane) {r : ℝ} (hr : 0 ≤ r) :
    p.baseline G (scaleSites s r) = r * p.baseline G s := by
  rw [Price.baseline, Price.baseline, View.read_scaleSites_bot, p.center_hom _ hr]
lemma convexOn_maskCost (V : View Plane E) (x : E → G) (s : ι → Finset Plane) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun r => p.maskCost V x (scaleSites s r)) := by
  refine ⟨convex_Ici _, ?_⟩
  intro r hr t ht a b ha hb hab
  have h := (p.convexOn_center_read V x s).2 (Set.mem_univ r) (Set.mem_univ t) ha hb hab
  have hmix : 0 ≤ a • r + b • t := (convex_Ici 0) hr ht ha hb hab
  simp only [Price.maskCost, p.baseline_image_smul G s hr, p.baseline_image_smul G s ht,
    p.baseline_image_smul G s hmix]
  simp only [smul_eq_mul] at h ⊢
  linarith only [h, congrArg (· * p.center V) hab]
variable [Nonempty ι]
private lemma at_zero (V : View Plane E) (T : E → K) (x : E → G)
    (s : ι → Finset Plane) (hx : V.Has 0 x) :
    p.cost (V.read x (scaleSites s 0)) (T ∘ Shares.base) = p.cost V T := by
  rw [p.cost_read_of_has_single V T x _ Classical.ofNonempty hx
      (fun t ht => (eq_zero_of_mem_scale ht).symm ▸ hx),
    baseline_image_smul _ _ _ le_rfl, zero_mul, WithBot.coe_zero, add_zero]
private lemma read_ne_bot (V : View Plane E) (T : E → K) (x : E → G)
    (s : ι → Finset Plane) (hx : V.Has 0 x) (h : p.cost V T ≠ ⊥) :
    p.cost (V.read x s) (T ∘ Shares.base) ≠ ⊥ := by
  rw [← p.at_zero V T x s hx, V.read_scaleSites] at h
  rw [← scaleSites_one s, V.read_scaleSites]
  exact (p.cost_sup_map_eq_bot ..).not.mpr h
private lemma secant (V : View Plane E) (T : E → K) (x : E → G)
    (s : ι → Finset Plane) (hx : V.Has 0 x) (h : p.cost V T ≠ ⊥)
    (i : ι) (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hsmall : ∀ z ∈ scaleSites s t i, V.Has z x) :
    (p.cost V T).unbotD 0 + p.baseline G s ≤
      (p.cost (V.read x s) (T ∘ Shares.base)).unbotD 0 := by
  have hc := (p.convexOn_cost_read V T x s).2 (Set.mem_univ 0) (Set.mem_univ 1)
    (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel ..)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, scaleSites_one] at hc
  rw [p.at_zero V T x s hx, p.cost_read_of_has_single V T x _ i hx hsmall,
      p.baseline_image_smul G s ht.1.le, ← lift_unbotD h,
      ← WithBot.coe_add, WithBot.unbotD_coe, WithBot.unbotD_coe] at hc
  exact le_of_mul_le_mul_left (by linarith only [hc]) ht.1
open Filter Topology
private lemma shrink (V : View Plane E) (T : E → K) (x : E → G)
    (s : ι → Finset Plane) (hx : V.Has 0 x) (h : p.cost V T ≠ ⊥) :
    (p.cost V T).unbotD 0 + p.baseline G s ≤
      (p.cost (V.read x s) (T ∘ Shares.base)).unbotD 0 := by
  let i : ι := Classical.ofNonempty
  let Vt (t : ℝ) := V ⊔ View.copies (scaleSites s t i) x
  have h₀ : Vt 0 = V := sup_eq_left.mpr <| View.copies_le_iff.mpr fun _ hz =>
    (eq_zero_of_mem_scale hz).symm ▸ hx
  let F (t : ℝ) := (p.cost ((Vt t).read x s) (T ∘ Shares.base)).unbotD 0
  have hF : Continuous F := by
    have hC : ConvexOn ℝ Set.univ F := by
      simp only [F, Vt, View.sup_read, View.comap_map, scaleSites, ← View.map_copies]
      exact p.convexOn_cost_sup_scale ..
    exact continuousOn_univ.mp (hC.continuousOn isOpen_univ)
  have hl : Tendsto F (𝓝[>] 0) (𝓝 ((p.cost (V.read x s) (T ∘ Shares.base)).unbotD 0)) := by
    simpa only [F, h₀] using (hF.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  apply ge_of_tendsto hl
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  have hm : p.cost V T ≤ p.cost (Vt t) T := p.cost_mono le_sup_left T
  refine le_trans ?_ (p.secant (Vt t) T x s (hx.mono le_sup_left)
    (ne_bot_of_le_ne_bot h hm) i t ht
    (fun z hz => (View.has_copies hz x).mono le_sup_right))
  exact add_le_add_left (WithBot.unbotD_mono h hm) _
lemma le_cost_read_aux (V : View Plane E) (T : E → K) (x : E → G) (s : ι → Finset Plane) :
    p.cost V T + ↑(p.baseline G s) ≤ p.cost (V.read x s) (T ∘ Shares.base) := by
  let W := V ⊔ View.copy 0 x
  have hw : W.Has 0 x := (View.has_copy _ _).mono le_sup_right
  have e : W.read x s = V.read x s := by
    rw [View.sup_read, View.comap_copy]
    apply sup_eq_left.mpr
    apply View.copy_le_iff.mpr
    intro a b h
    exact a.sum_part.symm.trans ((congrArg (fun p => ∑ᶠ i, p i) (h.2.1 rfl)).trans b.sum_part)
  rw [← e]
  refine le_trans (add_le_add_left (p.cost_mono (show V ≤ W from le_sup_left) T) _) ?_
  rcases eq_or_ne (p.cost W T) ⊥ with hc | hc
  · simp [hc]
  rw [← lift_unbotD hc, ← WithBot.coe_add, ← lift_unbotD (p.read_ne_bot W T x s hw hc),
    WithBot.coe_le_coe]
  exact p.shrink W T x s hw hc
lemma maskCost_nonneg [Nonempty E] (V : View Plane E) (x : E → G)
    (s : ι → Finset Plane) :
    0 ≤ p.maskCost V x s := by
  rw [Price.maskCost, sub_nonneg, le_sub_iff_add_le', ← WithBot.coe_le_coe,
    WithBot.coe_add, Price.coe_center, Price.coe_center, View.center_read]
  exact p.le_cost_read_aux V.center 1 x s
end ColdPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Placement ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
open OAI.NumberTheory.Transcendence.Tensor
variable {K S L X I : Type} [Finite X] [Finite I]
private def placed (V : View S L) (r : X → S) (t : I → S) (n : ℕ) (d : Deg X I) :
    View S ((Fin n → L) × Word n d) :=
  let loc (J : Type) [Finite J] (a : J → S) : View S (J →₀ ℕ) :=
    (View.pi (fun j => View.atom (a j) ℕ)).comap (fun f => f)
  (V.pow n).prod ((((loc X r).prod (loc I t)).pow n).comap Word.val)
private theorem placed_map (V : View S L) (r : X → S) (t : I → S) (n : ℕ) (d : Deg X I)
    (a : Graded K L X I) (f : S → Plane) (hV : V.map f = a.label.center)
    (hr : ∀ x, f (r x) = a.row x) (ht : ∀ i, f (t i) = a.tap i) :
    (placed V r t n d).map f = a.sectorView n d := by
  simp only [placed, sectorView, degreeView, View.map_prod, View.map_pow, ← View.comap_map,
    View.map_pi, View.map_atom, hr, ht, hV]
variable [Finite L] [Field K] {v : AbsoluteValue K ℝ} (p : PlanePrice v)
theorem pressure_translate [Subsingleton L] (a : Graded K L X I) (c : Plane) :
    ({ a with row := fun x => a.row x + c, tap := fun i => a.tap i + c }).pressure p =
      a.pressure p := by
  refine pressure_eq_of_cost_eq p _ _ (.refl _) (fun n d => ?_) (fun _ => rfl)
  rw [cost, ← placed_map a.label.center a.row a.tap _ _ _ (· + c), p.cost_translation]
  · rfl
  · apply View.ext; intro s x y
    rw [Subsingleton.elim x y]
    exact iff_of_true (View.refl ..) (View.refl ..)
  · exact fun _ => rfl
  · exact fun _ => rfl
theorem pressure_convex (a b c : Graded K L X I)
    (hc₁ : c.coeff = a.coeff)
    (hc₂ : c.coeff = b.coeff)
    (hl₁ : c.label = a.label)
    (hl₂ : c.label = b.label)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (hr : ∀ x, c.row x = s • a.row x + t • b.row x)
    (ha : ∀ i, c.tap i = s • a.tap i + t • b.tap i)
    (hscore : ∀ d, c.score d ≤ s * a.score d + t * b.score d) :
    c.pressure p ≤ s * a.pressure p + t * b.pressure p := by
  refine pressure_le _ (fun n hn d h => ?_)
  have he₁ : c.sector n d = a.sector n d := by funext _; simp only [sector, hc₁]
  have he₂ : c.sector n d = b.sector n d := by funext _; simp only [sector, hc₂]
  let V := placed (c.label.center.map (fun z => (z, z))) (fun x => (a.row x, b.row x))
    (fun i => (a.tap i, b.tap i)) n d
  have hV₁ : V.map Prod.fst = a.sectorView n d :=
    placed_map _ _ _ _ _ _ _ (by rw [View.map_map, hl₁]; exact View.map_id _)
      (fun _ => rfl) (fun _ => rfl)
  have hV₂ : V.map Prod.snd = b.sectorView n d :=
    placed_map _ _ _ _ _ _ _ (by rw [View.map_map, hl₂]; exact View.map_id _)
      (fun _ => rfl) (fun _ => rfl)
  have hV : V.map (s • Prod.fst + t • Prod.snd) = c.sectorView n d := by
    refine placed_map _ _ _ _ _ _ _ ?_ (fun x => (hr x).symm) (fun i => (ha i).symm)
    rw [View.map_map]
    simp only [Function.comp_def, Pi.add_apply, Pi.smul_apply, ← add_smul, hst, one_smul]
    exact View.map_id _
  have hrate : c.rate p n d ≤ s * a.rate p n d + t * b.rate p n d := by
    rw [rate, rate, rate, cost, cost, cost, ← he₁, ← he₂, ← hV₁, ← hV₂, ← hV,
      ← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_add, mul_add,
      add_add_add_comm (s * _)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact add_le_add ((p.convexOn_cost V _).2 (Set.mem_univ _) (Set.mem_univ _) hs ht hst)
      (hscore d)
  refine (EReal.coe_le_coe hrate).trans ?_
  rw [EReal.coe_add, EReal.coe_mul, EReal.coe_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (a.rate_le_pressure p hn (he₁ ▸ h)) (by exact_mod_cast hs))
    (mul_le_mul_of_nonneg_left (b.rate_le_pressure p hn (he₂ ▸ h)) (by exact_mod_cast ht))
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Proof ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
private theorem laws {K : Type} [Field K] {v : AbsoluteValue K ℝ} (p : PlanePrice v) :
    Laws p where
  prod := pressure_prod p
  finite := fun a h => pressure_finite p a h
  reindex := pressure_reindex p
  label := pressure_label p
  face := pressure_face p
  diagonal := pressure_diagonal p
  kernel := by
    intro L X I Y J _ _ _ _ _ a b R _ φ hv U hl hp hfin hcoeff η hscore
    exact pressure_kernel p a b φ hv U hl hp hfin hcoeff hscore
  kernel_copy := by
    intro L X I L' Y J _ _ _ _ _ _ a b R _ φ hv f B hf Q s g hl U hp hfin hcoeff η hscore
    exact Transform.pressure ⟨φ, hv, f, B, hf, s, g, hl, U, hp, hfin, hcoeff, hscore⟩ p
  convex := pressure_convex p
  translate := pressure_translate p
  wire := fun a x i h => pressure_wire p a x i h
theorem law : Law := ⟨laws⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Proof ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
local instance _inst_graded_law : Graded.Law := Graded.law
private theorem laws {R K : Type} [CommRing R] [Field K]
    (P : Pricing R K) {t : ℝ} (ht : 0 < t) : LawAt P t where
  press_empty := press_empty P t
  press_comap := press_comap P t
  press_prod T U w u := press_prod P t T U w u
  press_addRows T r w := press_addRows P t T r w ht
  press_mono := press_mono P ht
  press_convex := press_convex P t
  shift_le := shift_le P ht
  model_translate r a A s := model_translate P t r a A s
  affine_lower := affine_lower P t
  increment := increment P ht
  wire := wire P ht
theorem law : Law where
  at_scale := laws
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Theorem ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Mask
theorem law : Law := @law_of_bose Bose.law
end OAI.NumberTheory.ExtendedRiemannHypothesis.Mask
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Theorem ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
theorem phaseLaw : PhaseLaw :=
  @phaseLaw_of_paired Mask.law (@pairedLaw Mask.law)
theorem envelope : EnvelopeLaw :=
  @envelopeLaw Mask.law phaseLaw
end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Read.FreshCost ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
lemma Shares.part_unit {E G : Type} [AddCommGroup G]
    {x : E → G} (a : Shares Unit x) (i : Unit) :
    a.part i = x a.base := by
  cases i
  simpa [finsum_eq_sum_of_fintype] using a.sum_part
lemma View.center_read_single {E G : Type} [AddCommGroup G]
    (V : View Plane E) (x : E → G) (s : Finset Plane) :
    (V.read x (fun _ : Unit => s)).center =
      ((V ⊔ View.copies s x).comap Shares.base).center := by
  apply View.center_ext
  intro t ht a b
  simp [ht, Shares.part_unit]
namespace Price
variable {K E G : Type} [Field K] {v : AbsoluteValue K ℝ} (p : PlanePrice v)
variable [Finite E] [AddCommGroup G] [Finite G]
lemma center_read_single (V : View Plane E) (x : E → G) (s : Finset Plane) :
    p.center (V.read x (fun _ : Unit => s)) = p.center (V ⊔ View.copies s x) :=
  p.center_congr _ Shares.base_surjective (V.center_read_single x s).symm
lemma baseline_single (G : Type) [AddCommGroup G] [Finite G] (s : Finset Plane) :
    p.baseline G (fun _ : Unit => s) = 0 := by
  rw [baseline, center_read_single]
  rw [bot_sup_eq, show View.copies s (fun _ : Unit => (0 : G)) = ⊥ from
      View.ext fun _ _ _ => by simp, p.center_bot]
lemma maskCost_single (V : View Plane E) (x : E → G) (s : Finset Plane) :
    p.maskCost V x (fun _ : Unit => s) = p.center (V ⊔ View.copies s x) - p.center V := by
  rw [maskCost, center_read_single, baseline_single, sub_zero]
end Price
namespace Read
open Profile
public def value (G : Type) (f : Profile) : ℝ := Real.log (Nat.card G) * f.mass
lemma value_add (G : Type) (f g : Profile) :
    value G (f + g) = value G f + value G g := by
  simp [value, mass_add, mul_add]
lemma value_modular (G : Type) (f g : Profile) :
    value G (f ⊔ g) + value G (f ⊓ g) = value G f + value G g := by
  simp [value, ← mul_add, mass_sup_add_mass_inf]
lemma value_span (G : Type) (s : Finset Plane) :
    value G (span s) = (Cell.hull s).width * Real.log (Nat.card G) := by
  rw [mul_comm, Cell.width_eq_angular]
  rfl
variable {ι κ : Type}
public def total (G : Type) (s : ι → Finset Plane) : ℝ := ∑ᶠ i, value G (span (s i))
lemma total_sumElim [Finite ι] [Finite κ]
    (G : Type) (s : ι → Finset Plane) (t : κ → Finset Plane) :
    total G (Sum.elim s t) = total G s + total G t := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  simp [total, finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
end Read
section
variable {ι κ G : Type} [Fintype ι] [Fintype κ] [AddCommGroup G]
private def concat
    (a : Shares κ (Shares.base : Shares ι (id : G → G) → G)) :
    Shares (ι ⊕ κ) (fun _ : Unit => (0 : G)) where
  base := ()
  part := Sum.elim a.base.part (fun j => -a.part j)
  sum_part := by
    rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
    simp [← finsum_eq_sum_of_fintype, Shares.sum_part]
private lemma concat_surjective :
    Function.Surjective (concat (ι := ι) (κ := κ) (G := G)) := by
  intro b
  let u (i : ι) := b.part (.inl i)
  let v (j : κ) := b.part (.inr j)
  have eq : (∑ᶠ i, u i) + (∑ᶠ j, v j) = 0 := by
    simpa [finsum_eq_sum_of_fintype, Fintype.sum_sum_type] using b.sum_part
  refine ⟨⟨⟨_, u, rfl⟩, fun j => -v j, ?_⟩, Shares.ext (Subsingleton.elim ..) ?_⟩
  · exact (finsum_neg_distrib v).trans (eq_neg_of_add_eq_zero_left eq).symm
  · funext i
    cases i <;> simp [concat, u, v]
end
namespace ColdPrice
open Read Profile
variable {K : Type} [Field K] (p : ColdPrice K)
variable (G : Type) [AddCommGroup G] [Finite G]
variable {ι κ : Type} [Finite ι] [Finite κ]
private lemma center_read_read_fresh (s : ι → Finset Plane) (t : κ → Finset Plane) :
    p.center ((View.read ⊥ (id : G → G) s).read Shares.base t) =
      p.baseline G (Sum.elim s t) := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  unfold Price.baseline
  apply p.center_congr concat concat_surjective
  apply View.center_ext
  intro r hr a b
  simp [hr, concat]
public def freshCost (s : ι → Finset Plane) : ℝ := p.maskCost ⊥ (id : G → G) s
omit [AddCommGroup G] in
lemma center_copies_value (s : Finset Plane) :
    p.center (View.copies s (id : G → G)) = value G (span s) := by
  rw [p.center_copies, value_span, Cell.width_hull]
private lemma center_read_fresh (s : ι → Finset Plane) :
    p.center (View.read ⊥ (id : G → G) s) = total G s := by
  cases nonempty_fintype ι
  calc
    _ = p.center (View.pi fun i => View.copies (s i) (id : G → G)) := by
      refine p.center_congr Shares.part (fun x => ⟨⟨_, x, rfl⟩, rfl⟩) ?_
      exact View.center_ext fun r hr a b => by simp [hr]
    _ = _ := by simp only [p.center_pi, center_copies_value, total, finsum_eq_sum_of_fintype]
lemma freshCost_eq (s : ι → Finset Plane) :
    p.freshCost G s = total G s - p.baseline G s := by
  rw [freshCost, Price.maskCost, center_read_fresh, p.center_bot, sub_zero]
lemma freshCost_single (s : Finset Plane) :
    p.freshCost G (fun _ : Unit => s) = value G (span s) := by
  rw [freshCost, p.maskCost_single, bot_sup_eq, center_copies_value, p.center_bot, sub_zero]
lemma maskCost_fresh (s : ι → Finset Plane) (t : κ → Finset Plane) :
    p.maskCost (View.read ⊥ (id : G → G) s) Shares.base t =
      p.freshCost G t - p.freshCost G (Sum.elim s t) := by
  rw [Price.maskCost, center_read_read_fresh, center_read_fresh,
      freshCost_eq, freshCost_eq, total_sumElim]
  abel
lemma maskCost_copies (x : Finset Plane) (t : κ → Finset Plane) :
    p.maskCost (View.copies x (id : G → G)) id t =
      p.freshCost G t - p.freshCost G (Sum.elim (fun _ : Unit => x) t) := by
  rw [← maskCost_fresh,
      ← p.maskCost_center (View.read ..), View.center_read_single, bot_sup_eq,
      p.maskCost_center]
  exact (p.maskCost_comap _ _ t _ Shares.base_surjective).symm
end ColdPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Read.Baseline ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open Profile Read
open scoped Pointwise
variable {K E ι κ : Type} [Field K] [Finite ι] [Finite κ]
lemma View.Shared.group {G : Type} [AddCommGroup G]
    {V : View Plane E} {x : E → G} {s : ι → Finset Plane} {t : κ → Finset Plane}
    (ht : V.Shared x t) (h : ∀ j, ∃ i, span (s i) ≤ span (t j)) :
    V.Shared x s := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  obtain ⟨u, hsum, hu⟩ := ht
  choose k hk using h
  replace hk : ∀ j, V.center.HoldsOn (s (k j)) (u j) := fun j =>
    (View.holdsOn_hull_iff.mpr (hu j)).subset fun _ ha =>
      span_le_span.mp (hk j) (Cell.mem_hull ha)
  refine ⟨fun i e => ∑ j : {j // k j = i}, u j e, ?_, fun i => ?_⟩
  · intro e
    simpa only [finsum_eq_sum_of_fintype] using
      (Fintype.sum_fiberwise k (fun j => u j e)).trans
        (by simpa [finsum_eq_sum_of_fintype] using hsum e)
  · have holds (j : {j // k j = i}) : V.center.HoldsOn (s i) (u j) := by
      simpa only [j.property] using hk j
    exact (View.HoldsOn.pi holds).map (fun f => ∑ j, f j)
namespace ColdPrice
variable (p : ColdPrice K) [Nonempty ι] [Nonempty κ]
section
variable {G : Type} [AddCommGroup G] [Finite G] [Finite E] [Nonempty E]
variable (V : View Plane E) (x : E → G)
lemma maskCost_group {s : ι → Finset Plane} {t : κ → Finset Plane}
    (h : ∀ j, ∃ i, span (s i) ≤ span (t j)) :
    p.maskCost V x s ≤ p.maskCost V x t := by
  have e := p.maskCost_swap V x s x t
  rw [p.maskCost_eq_zero ((V.shared_read x t).group h), add_zero] at e
  rw [← e]
  exact le_add_of_nonneg_right (p.maskCost_nonneg ..)
lemma maskCost_comp (s : ι → Finset Plane) (f : κ → ι) (hf : Function.Surjective f) :
    p.maskCost V x (s ∘ f) = p.maskCost V x s := by
  refine le_antisymm (p.maskCost_group _ _ ?_) (p.maskCost_group _ _ fun j => ⟨f j, le_rfl⟩)
  intro i
  obtain ⟨j, rfl⟩ := hf i
  exact ⟨j, le_rfl⟩
end
variable (G : Type) [AddCommGroup G] [Finite G]
private lemma freshCost_eq_of_min (s : ι → Finset Plane) (i : ι)
    (h : ∀ j, span (s i) ≤ span (s j)) :
    p.freshCost G s = value G (span (s i)) := by
  rw [← p.freshCost_single]
  exact le_antisymm (p.maskCost_group _ _ fun _ => ⟨i, le_rfl⟩)
    (p.maskCost_group _ _ fun j => ⟨(), h j⟩)
private def shift (z x : Finset Plane) : Finset Plane := insert 0 x + insert 0 z
private lemma span_shift (z x : Finset Plane) :
    span (shift z x) = span x + span z := by
  simp [shift, span_add]
private lemma mask_shift (s : ι → Finset Plane) (z : Finset Plane) :
    mask (shift z ∘ s) = mask s + span z := by
  apply Profile.ext; intro a
  exact mask_transform_apply s _ a (· + span z a) (fun _ _ h => add_le_add_left h _)
    (by simp [span_shift])
omit [Nonempty ι] in
private lemma baseline_shift_le (s : ι → Finset Plane) (z : Finset Plane) :
    p.baseline G (shift z ∘ s) ≤
      p.baseline G s + p.baseline G (fun _ : ι => z) := by
  let pairs (i : ι) := insert 0 (s i) ×ˢ insert 0 z
  let V : View (Plane × Plane) (Shares ι (fun _ : Unit => (0 : G))) :=
    View.join (fun i => View.copies (pairs i) (fun a => a.part i))
  have move (f : Plane × Plane → Plane) (t : ι → Finset Plane)
      (h : ∀ r : Plane, r ≠ 0 → ∀ i, r ∈ (pairs i).image f ↔ r ∈ t i) :
      p.baseline G t = p.center (V.map f) := by
    apply p.center_congr id Function.surjective_id
    apply View.center_ext
    intro r hr a b
    simp [V, View.map_join, View.map_copies, h r hr, hr]
  rw [move Prod.fst s (by simp +contextual [pairs, Finset.product_image_fst]),
    move Prod.snd (fun _ => z) (by simp +contextual [pairs, Finset.product_image_snd]),
    move (fun x => x.1 + x.2) _ (by simp [pairs, Finset.image_add_product, shift])]
  exact p.center_map_add_le V Prod.fst Prod.snd
private lemma freshCost_shift_ge (s : ι → Finset Plane) (z : Finset Plane) :
    p.freshCost G s + value G (span z) ≤ p.freshCost G (shift z ∘ s) := by
  cases nonempty_fintype ι
  let t : ι → Finset Plane := fun _ => z
  have totals : total G (shift z ∘ s) = total G s + total G t := by
    simp [total, t, span_shift, value_add, finsum_eq_sum_of_fintype, Finset.sum_add_distrib]
  have ez : p.freshCost G t = value G (span z) :=
    p.freshCost_eq_of_min G t (Classical.arbitrary ι) (fun _ => le_rfl)
  rw [← ez, freshCost_eq, freshCost_eq, freshCost_eq, totals, sub_add_sub_comm]
  exact sub_le_sub_left (p.baseline_shift_le G s z) _
private def cons (x : Finset Plane) (t : ι → Finset Plane) :
    Unit ⊕ ι → Finset Plane := Sum.elim (fun _ => x) t
private lemma mask_cons (x : Finset Plane) (t : ι → Finset Plane) :
    mask (cons x t) = span x ⊓ mask t := by
  rw [cons, mask_sumElim, mask_const]
section
variable (ih : ∀ t : ι → Finset Plane, p.freshCost G t = value G (mask t))
include ih
private lemma le_freshCost_cons (x : Finset Plane) (t : ι → Finset Plane) :
    value G (mask (cons x t)) ≤ p.freshCost G (cons x t) := by
  let u (i : ι) := t i ∪ x
  have he : p.freshCost G (cons x u) = value G (span x) := by
    refine p.freshCost_eq_of_min G (cons x u) (.inl ()) ?_
    rintro (_ | i)
    · exact le_rfl
    exact span_mono Finset.subset_union_right
  have h : value G (mask t) - p.freshCost G (cons x t) ≤
      value G (span x ⊔ mask t) - value G (span x) := by
    rw [sup_comm, ← mask_union_span, ← ih t, ← ih u, ← he,
      cons, cons, ← maskCost_copies, ← maskCost_copies]
    exact p.maskCost_group _ _ (fun i => ⟨i, span_mono Finset.subset_union_left⟩)
  rw [mask_cons]
  linarith only [h, value_modular G (span x) (mask t)]
private lemma freshCost_cons_le_convex (x : Finset Plane) (t : ι → Finset Plane)
    (y : Finset Plane) (hy : mask t = span y) :
    p.freshCost G (cons x t) ≤ value G (mask (cons x t)) := by
  have h : value G (span x ⊔ mask t) - value G (span x) ≤
      value G (mask t) - p.freshCost G (cons x t) := by
    rw [← ih, cons, ← maskCost_copies, hy, ← span_union,
      ← p.center_copies_value, ← p.center_copies_value, View.copies_union,
      ← p.maskCost_single]
    exact p.maskCost_group _ _ (fun i => ⟨(), hy ▸ mask_le t i⟩)
  rw [mask_cons]
  linarith only [h, value_modular G (span x) (mask t)]
private lemma freshCost_cons (x : Finset Plane) (t : ι → Finset Plane) :
    p.freshCost G (cons x t) = value G (mask (cons x t)) := by
  refine le_antisymm ?_ (p.le_freshCost_cons G ih x t)
  obtain ⟨z, y, eq⟩ := (mask t).exists_add_span
  apply (add_le_add_iff_right (value G (span z))).mp
  refine (p.freshCost_shift_ge G (cons x t) z).trans ?_
  have ec : shift z ∘ cons x t = cons (shift z x) (shift z ∘ t) := by
    funext i
    cases i <;> rfl
  rw [← value_add, ← mask_shift, ec]
  exact p.freshCost_cons_le_convex G ih _ _ y ((mask_shift t z).trans eq)
end
theorem freshCost_eq_value (s : ι → Finset Plane) :
    p.freshCost G s = value G (mask s) := by
  cases nonempty_fintype ι
  refine Fintype.induction_subsingleton_or_nontrivial
    (P := fun α _ => ∀ [Nonempty α] (s : α → Finset Plane),
      p.freshCost G s = value G (mask s))
    ι ?_ ?_ s
  · intro α _ _ _ t
    let i := Classical.arbitrary α
    rw [show t = fun _ => t i from funext fun _ => congrArg t (Subsingleton.elim ..),
      mask_const]
    exact p.freshCost_eq_of_min G _ i (fun _ => le_rfl)
  · intro α _ _ ih _ t
    classical
    let i := Classical.arbitrary α
    have : Nonempty {j // j ≠ i} :=
      (exists_ne i).elim fun j hj => ⟨⟨j, hj⟩⟩
    specialize ih {j // j ≠ i} (Fintype.card_subtype_lt (x := i) (not_not.mpr rfl))
    let f : Unit ⊕ {j // j ≠ i} → α := Sum.elim (fun _ => i) Subtype.val
    have hf : Function.Surjective f := by
      intro j
      by_cases hj : j = i
      · exact ⟨.inl (), hj.symm⟩
      · exact ⟨.inr ⟨j, hj⟩, rfl⟩
    have et : t ∘ f = cons (t i) (t ∘ Subtype.val) := by funext j; cases j <;> rfl
    rw [← mask_comp t f hf, freshCost, ← p.maskCost_comp _ _ t f hf, et]
    exact p.freshCost_cons G ih _ _
end ColdPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Wall ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
open Cell
private def triangle (a b : Plane) : Cell :=
  seg (a + b) ⊔ seg (a - b)
private def perp (v : Plane) : Plane :=
  !₂[v 1, -v 0]
private def axial (Q : ℝ) (v : Plane) : Plane :=
  Q ^ 210 • -NormedSpace.normalize v
private def transverse (Q : ℝ) (v : Plane) : Plane :=
  (3 * Q ^ 10) • perp (NormedSpace.normalize v)
public def wall (Q : ℝ) (v : Plane) : Cell :=
  triangle (axial Q v) (transverse Q v)
private lemma perp_neg (v : Plane) : perp (-v) = -perp v := by
  ext i; fin_cases i <;> simp [perp]
private lemma perp_norm (v : Plane) : ‖perp v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [plane_norm_sq, plane_norm_sq]
  simp [perp, add_comm]
private lemma wall_neg (Q : ℝ) (v : Plane) :
    wall Q (-v) = triangle (-axial Q v) (-transverse Q v) := by
  simp [wall, axial, transverse, perp_neg]
lemma gap_tips (Q : ℝ) :
    ∃ v : Plane, v ≠ 0 ∧
      seg !₂[3 * Q ^ 10, -(Q ^ 210)] ≤ wall Q v ∧
      seg !₂[3 * Q ^ 10,   Q ^ 210] ≤ wall Q (-v) := by
  let v : Plane := !₂[0, 1]
  have hv : ‖v‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, plane_norm_sq]
    simp [v]
  have hn := NormedSpace.normalize_eq_self_of_norm_eq_one hv
  refine ⟨v, norm_pos_iff.mp (hv ▸ zero_lt_one), ?_, ?_⟩
  · have : axial Q v + transverse Q v = !₂[3 * Q ^ 10, -(Q ^ 210)] := by
      rw [axial, transverse, hn]
      ext i; fin_cases i <;> simp [v, perp]
    rw [← this, wall, triangle]
    exact le_sup_left
  · have : -axial Q v - -transverse Q v = !₂[3 * Q ^ 10, Q ^ 210] := by
      rw [axial, transverse, hn]
      ext i; fin_cases i <;> simp [v, perp]
    rw [← this, wall_neg, triangle]
    exact le_sup_right
private lemma norm_le_components (P : Plane) {n : Plane} (hn : ‖n‖ = 1) :
    ‖P‖ ≤ |⟪n, P⟫| + |⟪perp n, P⟫| := by
  apply le_of_sq_le_sq _ (by positivity)
  calc
    ‖P‖ ^ 2 = ‖n‖ ^ 2 * ‖P‖ ^ 2 := by rw [hn, one_pow, one_mul]
    _ = ⟪n, P⟫ ^ 2 + ⟪perp n, P⟫ ^ 2 := by
      rw [plane_norm_sq, plane_norm_sq, plane_inner, plane_inner]
      simp [perp]; ring
    _ ≤ _ := by
      rw [add_sq, sq_abs, sq_abs]
      gcongr
      exact le_add_of_nonneg_right (by positivity)
private lemma triangle_support (a b P : Plane) :
    ⟪a, P⟫ + |⟪b, P⟫| ≤ (triangle a b).support P := by
  simp only [triangle, support_sup, PL.sup_apply, support_seg, inner_add_left, inner_sub_left]
  rw [abs_eq_max_neg, add_max]
  exact max_le_max (le_max_left ..) (le_max_left ..)
variable {Q : ℝ} {v : Plane}
lemma wall_support (hQ : 1 ≤ Q) (hv : v ≠ 0)
    {P : Plane} (hp : ⟪v, P⟫ ≤ 0) :
    Q * ‖P‖ ≤ (wall Q v).support P := by
  have q := zero_le_one.trans hQ
  have hn : ⟪NormedSpace.normalize v, P⟫ ≤ 0 := by
    rw [NormedSpace.normalize, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hp
  apply (mul_le_mul_of_nonneg_left
    (norm_le_components P (NormedSpace.norm_normalize hv)) q).trans
  unfold wall
  apply le_trans _ (triangle_support ..)
  rw [mul_add, axial, transverse, real_inner_smul_left, inner_neg_left,
    ← abs_of_nonpos hn, real_inner_smul_left, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 3 * Q ^ 10)]
  gcongr
  · exact le_self_pow₀ hQ (by decide)
  · exact (le_self_pow₀ (n := 10) hQ (by decide)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
private lemma overlap_bound (u x y a : ℝ) (hu : 0 ≤ u) (e : x + y = a + a) :
    let h := max u (max (max x 0) (max y 0))
    let k := max u (max (max (-x) 0) (max (-y) 0))
    h + k + (max a 0 + max a 0) ≤ u + max h k + (max x 0 + max y 0) := by
  intro h k
  have aux (x y : ℝ) :
      max u (max (max x 0) (max y 0)) ≤ u + (max x 0 + max y 0) := by
    have hx := le_max_right x 0
    have hy := le_max_right y 0
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  rcases le_total a 0 with ha | ha
  · rw [max_eq_right ha]
    have : h ≤ u + (max x 0 + max y 0) := aux x y
    linarith [le_max_right h k]
  · rw [max_eq_left ha]
    have rel (z : ℝ) : max (-z) 0 = max z 0 - z := by
      rw [← max_sub_sub_right, sub_self, zero_sub, max_comm]
    have : k ≤ u + (max (-x) 0 + max (-y) 0) := aux (-x) (-y)
    rw [rel, rel] at this
    linarith [le_max_left h k]
private lemma defect_set (U : Cell) (a b : Plane) :
    let A := U ⊔ triangle a b
    let B := U ⊔ triangle (-a) (-b)
    A + B + (seg a + seg a) ≤
      U + (A ⊔ B) + (seg (a + b) + seg (a - b)) := by
  dsimp only
  rw [← support_le_support]
  intro P
  simp only [triangle, ← neg_add, ← neg_sub', support_add, support_sup,
    PL.add_apply, PL.sup_apply, support_seg, inner_neg_left]
  apply overlap_bound _ _ _ _ (U.support_nonneg_apply P)
  rw [inner_add_left, inner_sub_left]
  ring
private lemma defect_norm (a b : Plane) :
    (‖a + b‖ + ‖a - b‖ - (‖a‖ + ‖a‖)) * ‖a‖ ≤ ‖b‖ ^ 2 := by
  linarith [parallelogram_law_with_norm ℝ a b,
    sq_nonneg (‖a + b‖ - ‖a‖), sq_nonneg (‖a - b‖ - ‖a‖)]
private lemma axial_norm (Q : ℝ) (hv : v ≠ 0) :
    ‖axial Q v‖ = Q ^ 210 := by
  rw [axial, norm_smul, norm_neg, NormedSpace.norm_normalize hv,
    Real.norm_of_nonneg (by positivity), mul_one]
private lemma transverse_norm (Q : ℝ) (hv : v ≠ 0) :
    ‖transverse Q v‖ = 3 * Q ^ 10 := by
  rw [transverse, norm_smul, perp_norm, NormedSpace.norm_normalize hv,
    Real.norm_of_nonneg (by positivity), mul_one]
lemma wall_defect (hQ : 0 < Q) (hv : v ≠ 0) (U : Cell) :
    let A := U ⊔ wall Q v
    let B := U ⊔ wall Q (-v)
    A.width + B.width - U.width - (A ⊔ B).width ≤ 9 / Q ^ 190 := by
  let a := axial Q v
  let b := transverse Q v
  rw [wall_neg]
  have h := width_mono (defect_set U a b)
  simp only [width_add, width_seg] at h
  calc
    _ ≤ ‖a + b‖ + ‖a - b‖ - (‖a‖ + ‖a‖) := by
      unfold wall
      linarith only [h]
    _ ≤ ‖b‖ ^ 2 / ‖a‖ :=
      (le_div_iff₀ (by rw [show ‖a‖ = _ from axial_norm Q hv]; positivity)).mpr
        (defect_norm ..)
    _ = _ := by
      rw [transverse_norm Q hv, axial_norm Q hv]
      field_simp
      ring
lemma wall_width (hQ : 1 ≤ Q) (hv : v ≠ 0) (U : Cell) :
    (U ⊔ wall Q v).width - U.width ≤ 8 * Q ^ 210 := by
  let a := axial Q v
  let b := transverse Q v
  apply (sub_le_iff_le_add'.mpr (U.width_sup_le _)).trans
  apply ((seg (a + b)).width_sup_le (seg (a - b))).trans
  rw [width_seg, width_seg]
  have h10 : Q ^ 10 ≤ Q ^ 210 := pow_le_pow_right₀ hQ (by decide)
  linarith [norm_add_le a b, norm_sub_le a b, axial_norm Q hv, transverse_norm Q hv]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Compose ===
section
noncomputable section
open NumberField Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
open Birth
private def loss (Q : ℝ) (d : ℕ) : ℝ := (2 ^ d - 1) / Q ^ 160
private def growth (Q : ℝ) (d : ℕ) : ℝ := d * (1001 * log Q)
variable {n : ℕ} {Q : ℝ}
private lemma depth (f : Fan n) (q : 10000 ≤ Q) (hn : n ≤ Q) :
    ∃ d, f.Search ∅ d ∧ loss Q d ≤ 1 / Q ∧
      growth Q d ≤ 10000 * log Q ^ 2 ∧ Q + growth Q d ≤ Q ^ 4 := by
  have q1 : 1 ≤ Q := by linarith
  have q0 : 0 < Q := zero_lt_one.trans_le q1
  obtain ⟨k, lo, hi⟩ := exists_nat_pow_near (show 1 ≤ n + 2 by omega)
    (show (1 : ℕ) < 2 by decide)
  let d := k + 1 + 1
  refine ⟨d, f.search _ hi.le, ?_⟩
  have pow_bd : (2 : ℝ) ^ d ≤ Q ^ 2 := by
    have : (2 : ℝ) ^ k ≤ n + 2 := by exact_mod_cast lo
    rw [pow_succ, pow_succ]
    nlinarith
  constructor
  · unfold loss
    rw [div_le_div_iff₀ (by positivity) q0, one_mul]
    calc
      _ ≤ Q ^ 2 * Q := by gcongr; linarith
      _ = Q ^ 3 := (pow_succ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ q1 (by decide)
  have depth_bd : d ≤ 4 * log Q := by
    have l := log_le_log (by positivity) pow_bd
    rw [log_pow, log_pow] at l
    have : (d : ℝ) * (1 - (2 : ℝ)⁻¹) ≤ _ :=
      mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (by norm_num))
        (by positivity)
    push_cast at l
    linarith
  have lp := log_nonneg q1
  have growth_bd : growth Q d ≤ 10000 * log Q ^ 2 := by
    calc
      _ ≤ 4 * log Q * (1001 * log Q) := by unfold growth; gcongr
      _ ≤ _ := by nlinarith
  refine ⟨growth_bd, ?_⟩
  calc
    _ ≤ Q + 10000 * log Q ^ 2 := by gcongr
    _ ≤ Q ^ 3 + Q * Q ^ 2 := by
      have q3 : Q ≤ Q ^ 3 := le_self_pow₀ q1 (by decide)
      have := log_le_self q0.le
      gcongr
    _ = 2 * Q ^ 3 := by ring
    _ ≤ Q ^ 4 := by rw [pow_succ' Q 3]; gcongr; linarith
private def place (Q : ℝ) (U : Cell) (path : Finset Plane) : Cell :=
  U ⊔ path.sup (wall Q)
private lemma place_insert (Q : ℝ) (U : Cell) (path : Finset Plane) (v : Plane) :
    place Q U (insert v path) = place Q U path ⊔ wall Q v := by
  rw [place, place, Finset.sup_insert, sup_assoc, sup_comm (wall Q v)]
variable {K : Type} [Field K]
private lemma recursive (q : 10000 ≤ Q)
    (split : ∀ v : Plane, v ≠ 0 → Binary K Q (wall Q v) (wall Q (-v)))
    (U : Cell) (f : Fan n) {path : Finset Plane} {d : ℕ} (tree : f.Search path d)
    (S : State) (x : S.E → 𝓞 K) {h : ℝ} (h0 : 0 ≤ h)
    (cap : h + growth Q d ≤ Q ^ 4)
    (wx : ∀ e, WidthLE (x e) h)
    (hx : S.center.HoldsOn (place Q U path) x) :
    Can S (loss Q d) fun T g (y : T.E → Bin n → 𝓞 K) =>
      (∀ e, ∑ i, y e i = x (g e)) ∧
      (∀ i, T.center.HoldsOn (place Q U (f.sides i)) (fun e => y e i)) ∧
      ∀ e i, WidthLE (y e i) (h + growth Q d) := by
  have q0 : 0 < Q := by linarith
  have lp : 0 ≤ log Q := log_nonneg (by linarith)
  have gp (d : ℕ) : 0 ≤ growth Q d := by unfold growth; positivity
  induction tree generalizing S h with
  | @leaf path d i hi =>
    refine Can.pure (fun e j => if j = i then x e else 0) ?_ ?_
    · unfold loss
      exact div_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (by positivity)
    intro T g
    dsimp only [Function.comp_def]
    refine ⟨by simp, ?_, ?_⟩
    · intro j
      by_cases eq : j = i
      · subst j
        simp only [↓reduceIte]
        exact (hx.pull g.map).subset
          (show place Q U (f.sides i) ≤ place Q U path from
            sup_le_sup le_rfl (Finset.sup_mono hi))
      · simp only [if_neg eq]
        exact fun _ _ => View.holds_const ..
    · intro e j
      split
      · exact (wx _).mono (le_add_of_nonneg_right (gp _))
      · exact WidthLE.zero
  | @branch path d v hv _ _ plus minus =>
    have cur : h ≤ Q ^ 4 := (le_add_of_nonneg_right (gp _)).trans cap
    refine Can.bind (split v hv S _ x h0 cur wx hx) (loss Q d + loss Q d) ?_ ?_
    · exact le_of_eq (by unfold loss; rw [pow_succ]; ring)
    intro T a y hy
    have next0 : 0 ≤ h + 1000 * log Q := by positivity
    have step : h + 1000 * log Q + growth Q d + log 2 ≤ h + growth Q (d + 1) := by
      unfold growth
      push_cast
      linarith only [log_le_log (by norm_num : (0 : ℝ) < 2) (show 2 ≤ Q by linarith)]
    have nextcap : h + 1000 * log Q + growth Q d ≤ Q ^ 4 :=
      (le_add_of_nonneg_right (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))).trans (step.trans cap)
    obtain ⟨-, hh, hh', hw, hw'⟩ := hy T (.id T)
    have pair := (plus T (fun e => (y e).1) next0 nextcap hw (by
      rw [place_insert]; exact hh)).prod
      (minus T (fun e => (y e).2) next0 nextcap hw' (by
        rw [place_insert]; exact hh'))
    refine pair.map (fun _ z i => z.1 i + z.2 i) ?_
    rintro N g z ⟨⟨sp, hp, wp⟩, ⟨sm, hm, wm⟩⟩
    refine ⟨?_, fun i => (hp i).map₂ (hm i) (· + ·), ?_⟩
    · intro e
      rw [Finset.sum_add_distrib, sp e, sm e]
      exact (hy N g).1 e
    · exact fun e i => ((wp e i).add_same (wm e i)).mono step
theorem splitting_of_binary [NumberField K] (q : 10000 ≤ Q)
    (split : ∀ v : Plane, v ≠ 0 → Binary K Q (wall Q v) (wall Q (-v))) :
    Splitting K Q where
  split f hn := by
    refine ⟨fun i => (f.sides i).sup (wall Q), ?_, ?_⟩
    · intro i P h
      rw [mem_inside_iff] at h
      push Not at h
      obtain ⟨v, hv, hp⟩ := h
      exact (wall_support (by linarith : 1 ≤ Q) (f.side_ne_zero hv) hp).trans
        (Cell.support_mono (Finset.le_sup (f := wall Q) hv) P)
    · intro S U x h h0 hn' wx hx
      obtain ⟨d, tree, loss_bd, growth_bd, cap⟩ := depth f q hn
      refine ((recursive q split U f tree S x h0 (by linarith) wx (by
          simpa only [place, Finset.sup_empty, sup_bot_eq] using hx)).mono loss_bd).weaken ?_
      rintro T a y ⟨s, h, w⟩
      exact ⟨s, h, fun e i => (w e i).mono (by linarith)⟩
  gap := by
    intro S U x h h0 hn wx hx
    obtain ⟨v, hv, lo, hi⟩ := gap_tips Q
    refine (split v hv S U x h0 hn wx hx).weaken ?_
    rintro T g y ⟨s, ha, hb, w⟩
    exact ⟨s, ha.subset (sup_le_sup le_rfl lo), hb.subset (sup_le_sup le_rfl hi), w⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Integration.Realization ===
section
noncomputable section
open NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open Primes Birth Filter
variable {K : Type} [Field K]
section
variable [NumberField K] (Q : DigitPrime K)
public structure Realization (p : Params Q.q) (n : ℕ) where
  T : State
  f : Hom (Initial.start p n) T
  born : Born f (n / p.B ^ 120)
  setup : Setup p T.view n (𝓞 K × 𝓞 K)
  ctrl : setup.ctrl = Initial.ctrl ∘ f
  input : setup.Y = fun l ↦ Initial.input Q l ∘ f
  fork : Fork p n T.E (𝓞 K × 𝓞 K)
  final : fork.Final setup
  narrow : Narrow (fork.raw setup.ctrl p.k) (p.k * Real.log p.B ^ 4)
  narrow_fst : BranchNarrow fork.fst (p.k * Real.log p.B ^ 4)
  narrow_snd : BranchNarrow fork.snd (p.k * Real.log p.B ^ 4)
namespace Realization
variable {Q} {n : ℕ} {p : Params Q.q} (r : Realization Q p n)
public def out : Sig n r.T.E (𝓞 K × 𝓞 K) :=
  r.fork.raw r.setup.ctrl p.k
lemma pulse : Pulse r.setup r.out :=
  ⟨_, r.final, rfl⟩
public def o : Sig n r.T.E (𝓞 K) :=
  lead r.out
public def star (D : Finset Plane) : View Plane r.T.E :=
  r.T.view ⊔ (Initial.extra D).comap r.f
lemma star_empty : r.star ∅ = r.T.view := by
  rw [star, Initial.extra_empty]
  change r.T.view ⊔ ⊥ = _
  rw [sup_bot_eq]
variable (D : Finset Plane)
lemma le_star : r.T.center ≤ (r.star D).center :=
  sup_le_sup le_sup_left le_rfl
public def reduced : Setup p (r.star D) n (ZMod Q.q) :=
  r.setup.map (Q.res.comp (RingHom.fst _ _)) (r.le_star D)
lemma reduced_pulse : Pulse (r.reduced D) (sigMap Q.res r.o) := by
  have hp := Pulse.map (V' := r.star D)
    (Q.res.comp (RingHom.fst (𝓞 K) (𝓞 K))) (r.le_star D) r.pulse
  exact hp
lemma copy_b :
    View.copy !₂[-1, 1] (Function.swap (r.reduced D).b) = Initial.reveal.comap r.f := by
  have hb : Function.swap (r.reduced D).b =
      (Reflection.Mirror.permuted ∘ Prod.fst) ∘ r.f := by
    funext e l
    change Q.res (r.setup.Y ((r.setup.ctrl e).symm l) e).1 = _
    rw [r.ctrl, r.input]
    exact Initial.res_fst _ _ _
  rw [hb]
  rfl
variable {sa : ScaleParams} {s : Scale Q.q sa}
public structure Priced (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) (d : Digit s) : Prop where
  birth (D : Finset Plane) :
    H.center r.T.view + n * Initial.toll p D ≤
      J.center (r.star D) + n * (exponent / d.R)
  saturation (D : Finset Plane) {F : Profile} :
    ApertureProfile F → Saturation Q J exponent d F (r.star D) r.o
end Realization
theorem realize (hc : Construction) (hq : 10 ^ 6 ≤ Q.q) (sa : ScaleParams) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ d : Digit s,
      ∃ p : Params Q.q, Tuned Q p d ∧ ∀ n, Nonempty (Realization Q p n) := by
  obtain ⟨b, hb⟩ := hc K
  filter_upwards [exists_tuned Q sa hq b] with s hs d
  obtain ⟨p, hp, hpb⟩ := hs d
  refine ⟨p, hp, fun n ↦ ?_⟩
  have hn : Narrow (Initial.input (n := n) Q) (Real.log p.B) :=
    fun l e ↦ ⟨(Initial.width_fst Q l e).mono hp.input, (Initial.width_snd Q l e).mono hp.input⟩
  obtain ⟨T, f, born, setup, ctrl, input, fork, final, narrow, h₁, h₂⟩ :=
    hb p hpb (Initial.start p n) Initial.ctrl (Initial.input Q)
      (Initial.holds_ctrl p n) (Initial.held_input n Q p) hn
  exact ⟨⟨T, f, born, setup, ctrl, input, fork, final, narrow, h₁, h₂⟩⟩
end
open Reflection.Mirror
namespace Initial
variable {q : ℕ} [Fact q.Prime] (p : Params q) (n : ℕ)
variable (J : ColdPrice (ZMod q))
open scoped Classical
private lemma copies {F : Type} [Field F] (P : ColdPrice F)
    {X : Type} [Finite X] (s : Finset Plane) :
    P.center (View.copies s (id : X → X)) = (Cell.hull s).width * Real.log (Nat.card X) := by
  rw [Price.center_copies, Cell.width_hull]
private lemma base_eq (H : ColdPrice K) :
    H.center (baseView q n p.Ssites p.Kinsites) = J.center (baseView q n p.Ssites p.Kinsites) := by
  change H.center ((View.copies _ id).prod (View.copies _ id)) =
    J.center ((View.copies _ id).prod (View.copies _ id))
  rw [Price.center_prod, Price.center_prod, copies, copies, copies, copies]
private lemma cost_extra (H : ColdPrice K) (D : Finset Plane) :
    J.center ((start p n).view ⊔ extra D) = H.center (start p n).view + n * toll p D := by
  have hx : Cell.hull (p.Kinsites ∪ D) = p.Kin ⊔ Cell.hull D := by
    simp [Params.Kin, Cell.hull_eq_sup, Finset.sup_union]
  have hn : Real.log (Nat.card (Fin n → ZMod q)) = n * Real.log q := by
    simp [Nat.card_eq_fintype_card, ZMod.card, Real.log_pow]
  rw [start_extra]
  unfold start
  rw [Price.center_prod, Price.center_prod, copies, copies, hn, hx, base_eq p n J H]
  unfold toll Params.Kin
  ring
private lemma cost_reveal (D : Finset Plane) :
    J.center ((start p n).view ⊔ extra D ⊔ reveal) - J.center ((start p n).view ⊔ extra D) =
    J.center (baseView q n p.Ssites p.Kinsites ⊔ View.copy !₂[-1, 1] permuted) -
      J.center (baseView q n p.Ssites p.Kinsites) := by
  rw [start_extra_reveal, start_extra, Price.center_prod, Price.center_prod,
    add_sub_add_right_eq_sub]
end Initial
namespace Realization
open Initial
variable [NumberField K] {Q : DigitPrime K} {n : ℕ} {p : Params Q.q}
variable (r : Realization Q p n)
variable (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
variable (D : Finset Plane)
private lemma birth :
    H.center r.T.view + n * Initial.toll p D ≤ J.center (r.star D) + n / p.B ^ 120 := by
  obtain ⟨_, hb⟩ := r.born.nominal
  have h := (hb.interval_more (extra D) J).1
  rw [cost_extra p n J H] at h
  unfold star
  linarith only [h, (hb.interval H).2]
private lemma reveal_lb :
    J.center (baseView Q.q n p.Ssites p.Kinsites ⊔ View.copy !₂[-1, 1] permuted) -
      J.center (baseView Q.q n p.Ssites p.Kinsites) - n / p.B ^ 120 ≤
    J.center (r.star D ⊔ View.copy !₂[-1, 1] (Function.swap (r.reduced D).b)) -
      J.center (r.star D) := by
  rw [← cost_reveal p n J D, r.copy_b]
  obtain ⟨b, hb⟩ := r.born.nominal
  have h₁ : b ≤ J.center (r.star D ⊔ reveal.comap r.f) -
      J.center ((start p n).view ⊔ extra D ⊔ reveal) := by
    rw [star, sup_assoc, sup_assoc]
    exact (hb.interval_more (extra D ⊔ reveal) J).1
  have h₂ : J.center (r.star D) - J.center ((start p n).view ⊔ extra D) ≤ b + n / p.B ^ 120 :=
    (hb.interval_more (extra D) J).2
  linarith only [h₁, h₂]
private lemma mirror_error (p : Params Q.q) (n : ℕ) (I : ℝ) :
    n * (Real.log Q.q * I - (p.B ^ 110)⁻¹) ≤
      n * (Real.log Q.q * (I - 5 / p.T)) - n / p.B ^ 120 := by
  have hb : 1 ≤ p.B := by linarith [p.B_ge]
  have hq := Real.log_le_sub_one_of_pos (by exact_mod_cast Q.q_pos : (0 : ℝ) < Q.q)
  have h : (Real.log Q.q * 5 + 1) / p.T ≤ (p.B ^ 110)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ p.T_pos (pow_pos p.B_pos _), one_mul,
      Params.T, show 120 = 10 + 110 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_right
      (le_trans (by linarith [p.q_bound]) (le_self_pow₀ hb (by decide)))
      (pow_nonneg p.B_pos.le _)
  calc
    _ ≤ n * (Real.log Q.q * I - (Real.log Q.q * 5 + 1) / p.T) := by gcongr
    _ = _ := by unfold Params.T; ring
variable {sa : ScaleParams} {s : Scale Q.q sa} {d : Digit s}
theorem priced (hm : MirrorBound) (hs : PulseSaturation)
    (h : Tuned Q p d) :
    ∀ᶠ n in atTop, ∀ r : Realization Q p n, r.Priced H J d := by
  filter_upwards [hm J.toPrice p.mirrorData] with n hn r
  constructor
  · intro D
    apply (r.birth H J D).trans
    rw [div_eq_mul_inv]
    have h₁ : 1 ≤ p.B := by linarith [p.B_ge]
    have h₂ : (p.B ^ 120)⁻¹ ≤ p.B⁻¹ :=
      inv_anti₀ p.B_pos (le_self_pow₀ h₁ (by decide))
    gcongr
    exact h₂.trans h.accuracy
  · intro D F hf
    have hb : (r.reduced D).MirrorBudget J :=
      (mirror_error p n _).trans ((sub_le_sub hn le_rfl).trans (r.reveal_lb J D))
    have hsat := hs h.secant h.τ d.τ_le_one (r.reduced_pulse D) hb hf
    unfold Saturation
    exact le_trans (by gcongr; exact h.accuracy) hsat
end Realization
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Integration.Digits ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open Primes
variable {K : Type} [Field K] [NumberField K]
section
variable (Q : DigitPrime K) (p : Params Q.q)
variable {sa : ScaleParams} (s : Scale Q.q sa) {n : ℕ}
namespace Initial
public def lows (l : Fin n) : Low Q (Labels Q.q n) where
  x := full (input Q) l
  h := height Q
  cell := p.Kin
  S := s.L.div (by exact_mod_cast p.k_pos : (0 : ℝ) < p.k)
  s := 1 / s.b / p.k
  v := 10 * p.k
  h_nonneg := (height_pos Q).le
  width := width_snd Q l
  fundamental := s.regL.fundamental.div _
  s_pos := by have := s.b_pos; have := p.k_pos; positivity
  s_le := by
    intro f hf
    rw [Band.mem_carrier_div] at hf
    exact (div_le_iff₀' (by exact_mod_cast p.k_pos)).mpr (s.regL.subset hf).1
  v_pos := by have := p.k_pos; positivity
lemma lows_res (l : Fin n) (e : Labels Q.q n) :
    (lows Q p s l).res e = e.2 l :=
  res_snd Q l e
public def destinations {q : ℕ} (p : Params q) : Finset Plane :=
  {(10 * p.k : ℝ) • axis}
lemma lows_view {E : Type} (V : View Plane E) (f : E → Labels Q.q n) :
    V.withLows (fun l ↦ (lows Q p s l).comap f) = V ⊔ (extra (destinations p)).comap f := by
  apply View.ext; intro r e e'
  simp only [View.rel_withLows, Low.dest_comap, Low.res_comap, Function.comp_apply, lows_res,
    View.rel_sup, View.rel_comap, extra, destinations, View.rel_copies, Finset.mem_singleton]
  exact and_congr_right fun _ ↦
    ⟨fun h hr ↦ funext fun l ↦ h l hr, fun h l hr ↦ congrFun (h hr) l⟩
variable {Q p s} {d : Digit s}
private lemma budget_bound (h : Tuned Q p d) (hl : d.low) (l : Fin n) :
    (lows Q p s l).budget ≤ s.m * (s.b : ℝ) ^ 10 := by
  have hb : (2 : ℝ) ≤ s.b := by exact_mod_cast s.b_ge
  have h₁ : 1 + height Q ≤ (s.b : ℝ) ^ 2 := by nlinarith [h.input_le]
  refine (lows Q p s l).budget_le.trans ?_
  change (1 + height Q) / (1 / s.b / p.k) * 2 ≤ _
  rw [h.k_low hl, div_div_eq_mul_div, div_div_eq_mul_div, div_one]
  calc
    _ ≤ (s.b : ℝ) ^ 2 * s.m * s.b * s.b := by gcongr
    _ = s.m * (s.b : ℝ) ^ 4 := by ring
    _ ≤ _ := by gcongr <;> linarith
variable (n)
lemma lowsOK (h : Tuned Q p d) (hl : d.low) :
    LowOK (start p n).view n (lows Q p s)
      (s.m * (s.b : ℝ) ^ 10) ((s.m : ℝ) ^ exponent) := by
  have hm : (2 : ℝ) ≤ s.m := by exact_mod_cast s.m_ge
  have bound (i : ℕ) (hi : i ≤ exponent) : (s.m : ℝ) ^ i ≤ (s.m : ℝ) ^ exponent :=
    pow_le_pow_right₀ (by linarith) hi
  constructor
  · exact fun l ↦ (held_input n Q p l).map Prod.snd
  · simpa [nsmul_eq_mul] using!
      Finset.sum_le_sum (s := Finset.univ) fun l _ ↦ budget_bound h hl l
  · rw [Fintype.card_fin]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (by linarith))
  · intro _
    change 10 * (p.k : ℝ) ≤ _
    rw [h.k_low hl]
    refine le_trans ?_ (bound 5 (by decide))
    rw [pow_succ]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact (by norm_num : (10 : ℝ) ≤ 2 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hm _)
  · intro _
    change (1 / s.b / (p.k : ℝ))⁻¹ ≤ _
    rw [h.k_low hl, div_div, one_div, inv_inv]
    refine le_trans ?_ (bound 2 (by decide))
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast s.b_le_m) (Nat.cast_nonneg _)
  · intro l
    refine le_trans ?_ (bound 100 (by decide))
    simp only [lows, Band.card_div]
    exact_mod_cast s.regL.card_le
end Initial
namespace Realization
open NumberField
variable {Q p} (r : Realization Q p n)
public def lows (l : Fin n) : Low Q r.T.E :=
  (Initial.lows Q p s l).comap r.f
lemma lows_view :
    r.T.view.withLows (r.lows s) = r.star (Initial.destinations p) :=
  Initial.lows_view Q p s r.T.view r.f
lemma lows_charge :
    charge (r.lows s) = n * Initial.toll p (Initial.destinations p) := by
  have per (l : Fin n) : (r.lows s l).charge = Initial.toll p (Initial.destinations p) :=
    (r.lows s l).charge_eq
  simp only [charge, per, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
lemma lows_copy (l : Fin n) :
    (r.lows s l).x = full r.setup.Y l := by
  rw [r.input]
  rfl
lemma lows_residual (l : Fin n) (e : r.T.E) :
    Q.repOne ((r.lows s l).res e) = full r.setup.Y l e - Q.α * lead r.setup.Y l e := by
  rw [r.input]
  exact (Initial.residual Q l _).symm
variable {s}
public def z (d : Digit s) : Sig n r.T.E (𝓞 K) :=
  fun l e ↦ Q.quotPow d.j 1 p.k * full r.out l e
variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {d : Digit s} {F : Profile}
theorem fullDigit (lowProp : LowPropagation) (h : Tuned Q p d)
    (hl : d.low) (hf : ApertureProfile F) (hp : r.Priced H J d) :
    FullDigit Q H J exponent d F r.T.view (r.lows s) r.o (r.z d) where
  low := by
    refine (Initial.lowsOK n h hl).pull (f := r.f) ?_
    exact fun _ _ _ hx ↦ (r.f.map hx).1
  height l e := by
    rw [if_pos hl]
    exact h.low_width hl (r.narrow l e).2
  tag t ht l P _ hs := by
    refine lowProp.tag r.pulse (h.k_low hl) (h.B_low hl).ge (r.lows_copy s)
      (fun _ ↦ rfl) ?_ t ht _ l (Momentum.of P) ?_
    · intro _ f hf'
      exact (Band.mem_carrier_div _ (by exact_mod_cast p.k_pos)).mpr (by rw [mul_comm]; exact hf')
    · simp [EuclideanSpace.inner_single_left, hs]
  birth := by rw [r.lows_charge, r.lows_view]; exact hp.birth _
  peel l := by
    have hq : Q.quotPow d.j 1 p.k * Q.α ^ p.k = Q.β d.j :=
      Q.quotPow_mul (by rw [one_mul, h.k_low hl]; exact d.ge)
    exact (lowProp.peel r.pulse (lows := r.lows s)
      (fun _ ↦ rfl) (fun i ↦ ⟨_, r.lows_residual s i⟩) hq s.N l).weaken hf.le
  standalone := by rw [r.lows_view]; exact hp.saturation _ hf
end Realization
end
namespace Realization
variable {Q : DigitPrime K} {n : ℕ} {p : Params Q.q}
variable {sa : ScaleParams} {s : Scale Q.q sa} {d : Digit s} {F : Profile}
variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
theorem rawSeed (r : Realization Q p n) (h : Tuned Q p d)
    (hl : ¬ d.low) (hf : ApertureProfile F) (hp : r.Priced H J d) :
    IsRawSeed Q H J exponent d F r.T.view r.o where
  birth := by
    simpa only [star_empty, Initial.toll_empty, mul_zero, add_zero] using hp.birth ∅
  standalone := by simpa only [star_empty] using hp.saturation ∅ hf
  height l e := (r.narrow l e).1.mono (h.raw_width hl)
  bank :=
    r.final.seed r.narrow_fst r.narrow_snd (h.raw_bank_width hl) (h.k_high hl) h.raw_size
end Realization
open Reflection.Mirror
theorem digits (hm : MirrorBound) (hc : Construction)
    (lowProp : LowPropagation) (hs : PulseSaturation)
    (Q : DigitPrime K) (hq : 10 ^ 6 ≤ Q.q) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    CanLowDigit Q sa H J ∧ CanRawSeed Q sa H J := by
  constructor
  · refine ⟨exponent, ?_⟩
    filter_upwards [realize Q hc hq sa] with s h₀ d F hl hf
    obtain ⟨p, h, hp⟩ := h₀ d
    filter_upwards [Realization.priced H J hm hs h] with n hn
    obtain ⟨r⟩ := hp n
    exact ⟨r.T.E, inferInstance, inferInstance, Fin n, inferInstance, _, _, _, _,
      r.fullDigit lowProp h hl hf (hn r)⟩
  · refine ⟨exponent, ?_⟩
    filter_upwards [realize Q hc hq sa] with s h₀ d hl F hf
    obtain ⟨p, h, hp⟩ := h₀ d
    filter_upwards [Realization.priced H J hm hs h] with n hn
    obtain ⟨r⟩ := hp n
    exact ⟨r.T.E, inferInstance, inferInstance, _, _, r.rawSeed h hl hf (hn r)⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Flat.Profile ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Flat
open Filter Topology
open scoped Classical
public abbrev sh (s : Finset Plane) (I : Type) := Layout.shared (fun x : s => x.val) I
public structure Profile where
  ρ {X : Type} (L : Layout Plane X) (T : X → ℂ) : ℝ
  nonneg {X} [Finite X] [Nonempty X] (L : Layout Plane X) (T) : 0 ≤ ρ L T
  zero {X} [Finite X] [Nonempty X] (L : Layout Plane X) : ρ L 0 = 0
  mono {X Y} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {L : Layout Plane X} {M : Layout Plane Y} {T U} :
    L.Res T M U → ρ M U ≤ ρ L T
  prod {I} [Fintype I] {X : I → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (L : ∀ i, Layout Plane (X i)) (T) :
    ρ (Layout.pi L) (tpi T) = ∏ i, ρ (L i) (T i)
  weak (s : Finset Plane) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X), L.supp ⊆ s →
    ∀ {I} [Fintype I] [Nonempty I] (T : I → X → ℂ), ∃ i,
      ρ L (∑ i, T i) ≤ ρ L (T i) * 2 ^ (c * bits I)
namespace Profile
variable (v : Profile) {s : Finset Plane}
variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  {L : Layout Plane X} {M : Layout Plane Y} {T : X → ℂ} {U : Y → ℂ}
lemma pull {f : Y → X} (hf : M.Local L f) (h : ∀ y, U y = T (f y)) : v.ρ M U ≤ v.ρ L T := by
  rw [funext h]
  exact v.mono (Layout.res_pull _ hf)
lemma equiv (e : Y ≃ X) (hf : M.Local L e) (h : ∀ y, U y = T (e y)) : v.ρ M U = v.ρ L T :=
  le_antisymm (v.pull hf h) (v.pull hf.symm (fun x => by rw [h, e.apply_symm_apply]))
lemma mul (L : Layout Plane X) (M : Layout Plane Y) (T U) :
    v.ρ (L.prod M) (tmul T U) = v.ρ L T * v.ρ M U := by
  let A (i : Bool) := cond i X Y
  have fa (i) : Finite (A i) := by cases i <;> simp only [A, cond] <;> infer_instance
  have ne (i) : Nonempty (A i) := by cases i <;> simp only [A, cond] <;> infer_instance
  let l (i : Bool) : Layout Plane (A i) := Bool.rec M L i
  let t (i : Bool) : A i → ℂ := Bool.rec U T i
  let e : (∀ i, A i) ≃ X × Y :=
    ⟨fun a => (a true, a false), fun p i => Bool.rec p.2 p.1 i,
      fun _ => funext (by rintro (_|_) <;> rfl), fun _ => rfl⟩
  rw [← v.equiv e (M := Layout.pi l) (U := tpi t), v.prod]
  · rw [Fintype.prod_bool]
  · exact fun _ _ _ h => ⟨h true, h false⟩
  · intro; rw [tpi_apply, Fintype.prod_bool]; rfl
lemma pow (L : Layout Plane X) (T) (n : ℕ) :
    v.ρ (L.pow n) (tpow T n) = v.ρ L T ^ n :=
  (v.prod _ _).trans (by simp)
lemma pure_le (h : M.Pure U) (hne : T ≠ 0) : v.ρ M U ≤ v.ρ L T := by
  obtain ⟨x, hx⟩ : ∃ x, T x ≠ 0 := not_forall.mp (fun h => hne (funext h))
  simpa only [← mul_assoc, mul_inv_cancel₀ hx, one_mul] using
    v.mono (Layout.res_pull_mul T (M.local_const L x) ((M.pure_const (T x)⁻¹).mul h))
lemma one_le (L : Layout Plane X) (h : T ≠ 0) : 1 ≤ v.ρ L T := by
  rw [← pow_zero (v.ρ L T), ← v.pow]
  exact v.pure_le (((L.pow 0).pure_const 1).congr (fun x => by simp)) h
lemma le_one (h : L.Pure T) : v.ρ L T ≤ 1 := by
  rw [← pow_zero (v.ρ L T), ← v.pow]
  apply v.pure_le h
  intro hz
  simpa using congrFun hz (Classical.arbitrary _)
lemma smul_le (L : Layout Plane X) (T) (c : ℂ) : v.ρ L (c • T) ≤ v.ρ L T := by
  rw [show c • T = fun x => T x * c from funext (fun x => mul_comm ..)]
  exact v.mono (Layout.res_mul T (L.pure_const c))
public def log (L : Layout Plane X) (T : X → ℂ) := Real.logb 2 (v.ρ L T)
lemma log_nn (L : Layout Plane X) (T : X → ℂ) : 0 ≤ v.log L T := by
  by_cases h : T = 0
  · simp [log, h, v.zero]
  exact Real.logb_nonneg (by norm_num) (v.one_le L h)
lemma rpow_log (L : Layout Plane X) (h : T ≠ 0) : (2:ℝ) ^ v.log L T = v.ρ L T :=
  Real.rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans_le (v.one_le L h))
public def shPrice (s : Finset Plane) (I : Type) := v.log (sh s I) (shared _ _ ℂ)
public def overhead (s : Finset Plane) := v.shPrice s Bool
lemma overhead_nn (s : Finset Plane) : 0 ≤ v.overhead s := v.log_nn ..
lemma shared_ne (J I : Type) [Nonempty I] : shared J I ℂ ≠ 0 := fun h => by
  simpa [shared] using congrFun h (fun _ => Classical.arbitrary I)
lemma sh_pow (s : Finset Plane) (I : Type) [Finite I] [Nonempty I] (n : ℕ) :
    v.shPrice s (Fin n → I) = n * v.shPrice s I := by
  unfold shPrice log
  rw [← Real.logb_pow, ← v.pow]
  refine congrArg _ (v.equiv (Equiv.piComm _) (fun _ _ _ h i j t => congrFun (h j t) i) ?_)
  intro y
  simp [shared, Finset.prod_boole, funext_iff]
  exact if_congr ⟨fun h i a b c d => h a b c d i, fun h a b c d i => h i a b c d⟩ rfl rfl
lemma sh_mono (s : Finset Plane) (h : bits X ≤ bits Y) :
    v.shPrice s X ≤ v.shPrice s Y := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [bits_le_iff, rpow_bits, Nat.cast_le] at h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  refine Real.logb_le_logb_of_le (by norm_num)
    (zero_lt_one.trans_le (v.one_le _ (shared_ne _ _)))
    (v.pull (f := fun a i => e (a i)) (fun _ _ _ h i t => congrArg e (h i t)) ?_)
  simp [shared]
lemma sh_eq (s : Finset Plane) (I : Type) [Finite I] [Nonempty I] :
    v.shPrice s I = v.overhead s * bits I := by
  by_contra hx
  have hp := abs_pos.mpr (sub_ne_zero.mpr hx)
  obtain ⟨n, hn⟩ := exists_nat_gt (v.overhead s / |v.shPrice s I - v.overhead s * bits I|)
  rw [div_lt_iff₀ hp, ← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul] at hn
  let m := ⌊n * bits I⌋₊
  have lo : (m:ℝ) ≤ n * bits I :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _))
  have hi : n * bits I ≤ m + 1 := (Nat.lt_floor_add_one _).le
  have h1 : m * v.overhead s ≤ n * v.shPrice s I := by
    rw [overhead, ← v.sh_pow, ← v.sh_pow]
    apply v.sh_mono
    simpa [bits_fun]
  have h2 : n * v.shPrice s I ≤ ↑(m + 1 : ℕ) * v.overhead s := by
    rw [overhead, ← v.sh_pow, ← v.sh_pow]
    apply v.sh_mono
    simpa [bits_fun]
  push_cast at h2
  apply hn.not_ge
  rw [abs_le]
  constructor <;> linarith only [h1, h2, mul_le_mul_of_nonneg_right lo (v.overhead_nn s),
    mul_le_mul_of_nonneg_right hi (v.overhead_nn s)]
lemma sh_eq_exp (s : Finset Plane) (I : Type) [Finite I] [Nonempty I] :
    v.ρ (sh s I) (shared _ _ ℂ) = 2 ^ (v.overhead s * bits I) := by
  rw [← v.sh_eq]
  exact (v.rpow_log _ (shared_ne _ _)).symm
lemma le_of_slow (I : Type) [Finite I] {x y c : ℝ} (hy : 0 ≤ y) (hc : 0 ≤ c)
    (h : ∀ n : ℕ, x ^ n ≤ y ^ n * 2 ^ (c * bits (I → Fin (n + 1)))) : x ≤ y := by
  have lim : Tendsto (fun ε : ℝ => y * (2:ℝ) ^ (c * ε)) (𝓝[>] 0)
      (𝓝 (y * (2:ℝ) ^ (c * (0:ℝ)))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.rpow
      (tendsto_const_nhds.mul nhdsWithin_le_nhds) (.inl (by norm_num)))
  rw [mul_zero, Real.rpow_zero, mul_one] at lim
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨n, hn, he⟩ := ((eventually_gt_atTop 0).and
    (eventually_bits_types I (show 0 < ε from hε))).exists
  refine le_of_pow_le_pow_left₀ hn.ne' (by positivity) ((h n).trans ?_)
  rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), mul_assoc]
  gcongr
  norm_num
variable {I : Type} [Fintype I] {n : ℕ}
public abbrev fiber (f : Fin n → I) := {g // wordType g = wordType f}
public abbrev word (t : I → X → ℂ) (f : Fin n → I) := tpi (fun j => t (f j))
public def weight (s : Finset Plane) (L : Layout Plane X) (t : I → X → ℂ) (f : Fin n → I) :=
  v.ρ (L.pow n) (word t f) * 2 ^ (v.overhead s * bits (fiber f))
omit [Finite X] [Nonempty X] in
lemma pow_words (t : I → X → ℂ) (n : ℕ) :
    tpow (∑ i, t i) n = ∑ f, word t f := by
  funext x
  simp [word, Fintype.prod_sum]
lemma le_of_weight (hL : L.supp ⊆ s) (t : I → X → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ n (f : Fin n → I), v.weight s L t f ≤ B ^ n) :
    v.ρ L (∑ i, t i) ≤ B := by
  obtain ⟨c, hc, weak⟩ := v.weak s
  refine le_of_slow I hB hc fun n => ?_
  rw [← v.pow, pow_words, ← Fintype.sum_fiberwise wordType]
  have hL' := (L.supp_pow n).trans hL
  obtain ⟨a, ha⟩ := weak _ hL' (fun a => ∑ f : {f // wordType f = a}, word t f.val)
  refine ha.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rcases isEmpty_or_nonempty {f // wordType f = a} with he|hne
  · simpa only [Fintype.sum_empty, v.zero] using pow_nonneg hB n
  obtain ⟨⟨f, rfl⟩⟩ := hne
  have : Nonempty (fiber f) := ⟨⟨f, rfl⟩⟩
  refine le_trans ?_ (h n f)
  rw [weight, ← v.sh_eq_exp, ← v.mul]
  apply v.mono
  simpa only [← Finset.sum_apply] using Layout.res_sum_shared s hL' hL'
    (fun g : fiber f => res_of_wordType_eq g.property.symm L t)
lemma sum [Nonempty I] (hL : L.supp ⊆ s) (t : I → X → ℂ) :
    ∃ i, v.ρ L (∑ i, t i) ≤ v.ρ L (t i) * 2 ^ (v.overhead s * bits I) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => v.ρ L (t i))
    Finset.univ_nonempty
  refine ⟨i, v.le_of_weight hL t (mul_nonneg (v.nonneg ..) (by positivity)) (fun n f => ?_)⟩
  rw [weight, mul_pow]
  refine mul_le_mul ?_ ?_ (by positivity) (pow_nonneg (v.nonneg ..) _)
  · refine (v.prod _ _).trans_le ((Finset.prod_le_prod
      (fun _ _ => v.nonneg ..) (fun j _ => hi (f j) (Finset.mem_univ _))).trans_eq ?_)
    simp
  · rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), mul_assoc]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    refine mul_le_mul_of_nonneg_left ?_ (v.overhead_nn s)
    have : Nonempty (fiber f) := ⟨⟨f, rfl⟩⟩
    have h : bits (fiber f) ≤ bits (Fin n → I) := by
      rw [bits_le_iff, rpow_bits, Nat.cast_le]
      exact Fintype.card_subtype_le _
    simpa [bits_fun, mul_comm] using h
public def group (L : Layout Plane X) (t : I → X → ℂ) (p : ℝ) (a : I → Fin (n + 1)) : ℝ :=
  ∑ f : {f // wordType f = a}, v.ρ (L.pow n) (word t f) ^ p
lemma group_nn (t : I → X → ℂ) (p : ℝ) (a : I → Fin (n + 1)) : 0 ≤ v.group L t p a :=
  Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (v.nonneg ..) _)
lemma group_eq (t : I → X → ℂ) (f : Fin n → I) (hd : 0 < v.overhead s) :
    v.group L t (v.overhead s)⁻¹ (wordType f) = v.weight s L t f ^ (v.overhead s)⁻¹ := by
  have : Nonempty (fiber f) := ⟨⟨f, rfl⟩⟩
  rw [weight, Real.mul_rpow (v.nonneg ..) (by positivity),
    mul_comm (v.overhead s), Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_rpow_inv (by positivity) hd.ne', rpow_bits, mul_comm, ← nsmul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_congr rfl (fun g _ => congrArg (· ^ (v.overhead s)⁻¹)
    (le_antisymm (v.mono (res_of_wordType_eq g.property.symm L t))
      (v.mono (res_of_wordType_eq g.property L t))))
lemma pow_sum (t : I → X → ℂ) (p : ℝ) (n : ℕ) :
    (∑ i, v.ρ L (t i) ^ p) ^ n = ∑ a : I → Fin (n + 1), v.group L t p a := by
  unfold group
  rw [Fintype.sum_fiberwise wordType (fun f => v.ρ (L.pow n) (word t f) ^ p)]
  have h (f : Fin n → I) : ∏ j, v.ρ L (t (f j)) ^ p = v.ρ (L.pow n) (word t f) ^ p :=
    (Real.finsetProd_rpow _ _ (fun _ _ => v.nonneg ..) p).trans
      (congrArg (· ^ p) (v.prod _ _).symm)
  rw [Finset.sum_congr rfl (fun f _ => (h f).symm), ← Fintype.prod_sum (fun (_ : Fin n) i => v.ρ L (t i) ^ p)]
  simp
lemma pow_rpow_comm {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (p : ℝ) :
    (x ^ p) ^ n = (x ^ n) ^ p := by
  rw [← Real.rpow_mul_natCast hx, mul_comm, Real.rpow_natCast_mul hx]
lemma sum_le (hL : L.supp ⊆ s) (t : I → X → ℂ) (hd : 0 < v.overhead s) :
    v.ρ L (∑ i, t i) ^ (v.overhead s)⁻¹ ≤ ∑ i, v.ρ L (t i) ^ (v.overhead s)⁻¹ := by
  have hh : 0 ≤ ∑ i, v.ρ L (t i) ^ (v.overhead s)⁻¹ :=
    Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (v.nonneg ..) _)
  rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg (v.nonneg ..) _) hh hd,
    Real.rpow_inv_rpow (v.nonneg ..) hd.ne']
  refine v.le_of_weight hL t (by positivity) (fun n f => ?_)
  have hw : 0 ≤ v.weight s L t f := mul_nonneg (v.nonneg ..) (by positivity)
  rw [pow_rpow_comm hh, ← Real.rpow_inv_rpow hw hd.ne', ← v.group_eq _ f hd, v.pow_sum]
  exact Real.rpow_le_rpow (v.group_nn ..) (Finset.single_le_sum
    (fun a _ => v.group_nn (L := L) t (v.overhead s)⁻¹ a) (Finset.mem_univ _)) hd.le
public def Block (s : Finset Plane) (L : Layout Plane X) (t : I → X → ℂ) : Prop :=
  ∀ a ∈ s, ∀ i j x y, L.rel a x y → t i x ≠ 0 → t j y ≠ 0 → i = j
omit [Nonempty X] [Finite Y] [Nonempty Y] in
lemma Block.extract {t : I → X → ℂ} (ht : Block s L t) (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (hM : M.supp ⊆ s)
    {J : Type} (e : J → I) (he : Function.Injective e) (h : ∀ j, L.Res (t (e j)) M U) :
    L.Res (∑ i, t i) (M.prod (sh s J)) (tmul U (shared _ _ ℂ)) := by
  let := Fintype.ofFinite X
  simp only [Layout.res_iff] at h ⊢
  choose F hF hU using h
  choose g hg hprod using fun j => (hF j).factor_nonempty s hs
    ((L.supp_prod M).trans (Set.union_subset hL hM))
  let P (a : s) (x : X) (j : J) := ∃ z, L.rel a x z ∧ t (e j) z ≠ 0
  let k (a : s) (p : X × Y × (s → J)) :=
    if P a p.1 (p.2.2 a) then g (p.2.2 a) a (p.1, p.2.1) else 0
  refine ⟨fun p => ∏ a, k a p, Layout.pure_prod (fun a _ => Layout.At.pure (s := a.val) ?_), ?_⟩
  · intro p q r
    dsimp only [k]
    rw [r.2.2 a rfl]
    exact if_congr (exists_congr (fun z => and_congr_left (fun _ =>
      ⟨L.trans (L.symm r.1), L.trans r.1⟩))) (hg _ _ _ _ ⟨r.1, r.2.1⟩) rfl
  rintro ⟨y, f⟩
  let b : s := ⟨hs.choose, hs.choose_spec⟩
  rw [tmul_apply, hU (f b) y, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  have zero (i) (a : s) (hi : i ≠ e (f a)) : t i x * ∏ c, k c (x, y, f) = 0 := by
    refine mul_eq_zero.mpr (or_iff_not_imp_left.mpr fun hx => ?_)
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    refine if_neg ?_
    rintro ⟨z, r, hz⟩
    exact hi (ht _ a.property _ _ _ _ r hx hz)
  rw [Finset.sum_apply, Finset.sum_mul, Finset.sum_eq_single (e (f b))
    (fun i _ hi => zero i b hi) (by simp)]
  unfold shared
  split
  · rename_i hf
    rw [mul_one]
    by_cases hx : t (e (f b)) x = 0
    · simp [hx]
    rw [hprod, Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]
    refine congrArg _ (Finset.prod_congr rfl fun a _ => ?_)
    dsimp only [k]
    have heq : f a = f b := hf a b
    rw [if_pos (show P a x (f a) from heq.symm ▸ (show P a x (f b) from ⟨x, L.refl _ _, hx⟩)), heq]
  · rename_i hf
    obtain ⟨a, ha⟩ : ∃ a, f b ≠ f a := not_forall.mp (fun h => hf (fun i j => (h i).symm.trans (h j)))
    rw [mul_zero, zero _ a (he.ne ha)]
lemma weight_le {t : I → X → ℂ} (ht : Block s L t) (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (f : Fin n → I) :
    v.weight s L t f ≤ v.ρ L (∑ i, t i) ^ n := by
  have : Nonempty (fiber f) := ⟨⟨f, rfl⟩⟩
  rw [← v.pow, pow_words, weight, ← v.sh_eq_exp, ← v.mul]
  have hL' := (L.supp_pow n).trans hL
  refine v.mono (Block.extract ?_ hs hL' hL' Subtype.val Subtype.val_injective
    (fun g => res_of_wordType_eq g.property L t))
  intro a ha i j x y r hx hy
  simp only [word, tpi_apply, Ne, Finset.prod_eq_zero_iff, not_exists, Finset.mem_univ,
    true_and] at hx hy
  exact funext (fun k => ht a ha _ _ _ _ (r k) (hx k) (hy k))
lemma direct {t : I → X → ℂ} (ht : Block s L t) (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (hd : 0 < v.overhead s) :
    v.ρ L (∑ i, t i) ^ (v.overhead s)⁻¹ = ∑ i, v.ρ L (t i) ^ (v.overhead s)⁻¹ := by
  have hy : 0 ≤ v.ρ L (∑ i, t i) ^ (v.overhead s)⁻¹ :=
    Real.rpow_nonneg (v.nonneg ..) _
  refine le_antisymm (v.sum_le hL t hd) (le_of_slow I hy zero_le_one (fun n => ?_))
  rw [v.pow_sum, one_mul, rpow_bits, mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum (fun a _ => ?_)
  rcases isEmpty_or_nonempty {f // wordType f = a} with he|⟨⟨f, rfl⟩⟩
  · rw [group, Fintype.sum_empty]
    positivity
  rw [v.group_eq _ _ hd, pow_rpow_comm (v.nonneg ..)]
  exact Real.rpow_le_rpow (mul_nonneg (v.nonneg ..) (by positivity)) (v.weight_le ht hs hL f)
    (by positivity)
end Profile
lemma sh_supp (s : Finset Plane) (I : Type) : (sh s I).supp ⊆ s :=
  (Layout.supp_pi _).trans (Set.iUnion_subset fun i =>
    (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr i.property))
section
variable {K : Type} [CommSemiring K] {s t : Finset Plane} {I : Type} [Fintype I]
  {a b : Plane}
public def Push {X Y : Type} [Fintype X] [Fintype Y]
    (L : Layout Plane X) (T : X → K) (M : Layout Plane Y) (U : Y → K) : Prop :=
  ∃ f, L.Local M f ∧ ∀ g : Y → K, ∑ x, T x * g (f x) = ∑ y, U y * g y
namespace Push
variable {X Y : Type} [Fintype X] [Fintype Y] {L : Layout Plane X} {M : Layout Plane Y}
  {T : X → K} {U : Y → K}
lemma formula (h : Push L T M U) [DecidableEq Y] :
    ∃ f, L.Local M f ∧ ∀ y, U y = ∑ x, T x * (if f x = y then 1 else 0) := by
  obtain ⟨f, hf, e⟩ := h
  exact ⟨f, hf, fun y => by simpa using (e (fun z => if z = y then 1 else 0)).symm⟩
lemma res (h : Push L T M U) : L.Res T M U := by
  obtain ⟨_, hf, e⟩ := h.formula
  rw [Layout.res_iff]
  exact ⟨_, Layout.pure_eq (hf.comp (L.local_fst M)) (L.local_snd M), e⟩
lemma sh_drop (h : t ⊆ s) (ht : t.Nonempty) :
    Push (sh s I) (shared _ _ K) (sh t I) (shared _ _ K) := by
  have := ht.to_subtype
  have := (ht.mono h).to_subtype
  refine ⟨fun x i => x ⟨_, h i.property⟩, fun _ _ _ r i e => r _ e, fun g => ?_⟩
  rw [Layout.sum_shared_mul (fun x : s → I => g (fun i => x ⟨_, h i.property⟩)), Layout.sum_shared_mul]
lemma wire_mul (g : I × I → K) : ∑ x, wire I K x * g x = ∑ i, g (i, i) := by
  simp [Fintype.sum_prod_type, wire]
lemma sh_wire (ha : a ∈ s) (hb : b ∈ s) :
    Push (sh s I) (shared _ _ K) (Layout.wire a b I) (wire I K) := by
  have : Nonempty (↥s) := ⟨⟨a, ha⟩⟩
  refine ⟨fun x => (x ⟨_, ha⟩, x ⟨_, hb⟩), fun _ _ _ r => ⟨r ⟨_, ha⟩, r ⟨_, hb⟩⟩, fun g => ?_⟩
  rw [Layout.sum_shared_mul (fun x : s → I => g (x ⟨_, ha⟩, x ⟨_, hb⟩)), wire_mul]
lemma wire_sh (a b : Plane) :
    Push (Layout.wire a b I) (wire I K) (sh {a, b} I) (shared _ _ K) := by
  refine ⟨fun x i => if i.val = a then x.1 else x.2, ?_, fun g => ?_⟩
  · intro z x y r i e
    have h : i.val = a ∨ i.val = b := by simpa only [Finset.mem_insert, Finset.mem_singleton] using i.property
    dsimp only
    split
    · exact r.1 (e.trans ‹_›)
    · exact r.2 (e.trans (h.resolve_left ‹_›))
  · have : Nonempty (↥({a, b} : Finset Plane)) := ⟨⟨a, by simp⟩⟩
    rw [wire_mul (fun x => g (fun i => if i.val = a then x.1 else x.2)), Layout.sum_shared_mul]
    simp
end Push
end
namespace Profile
variable (v : Profile) {s t : Finset Plane}
lemma overhead_subsingleton (hs : s.card ≤ 1) : v.overhead s = 0 := by
  have : Subsingleton (↥s) := Fintype.card_le_one_iff_subsingleton.mp (by simpa)
  have hp : (sh s Bool).Pure (shared _ _ ℂ) :=
    ((sh s Bool).pure_const 1).congr (fun x => (if_pos
      (show ∀ i j, x i = x j from fun i j => congrArg x (Subsingleton.elim _ _))).symm)
  unfold overhead shPrice log
  rw [le_antisymm (v.le_one hp) (v.one_le _ (shared_ne _ _)), Real.logb_one]
lemma overhead_mono (h : s ⊆ t) : v.overhead s ≤ v.overhead t := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [v.overhead_subsingleton (by simp)]
    exact v.overhead_nn _
  exact Real.logb_le_logb_of_le (by norm_num)
    (zero_lt_one.trans_le (v.one_le _ (shared_ne _ _))) (v.mono (Push.sh_drop h hs).res)
lemma wire_eq (a b : Plane) (I : Type) [Finite I] [Nonempty I] :
    v.ρ (Layout.wire a b I) (wire I ℂ) = 2 ^ (v.overhead {a, b} * bits I) := by
  let := Fintype.ofFinite I
  rw [← v.sh_eq_exp]
  exact le_antisymm (v.mono (Push.sh_wire (by simp) (by simp)).res) (v.mono (Push.wire_sh _ _).res)
public def Good : Prop := ∀ a b, v.overhead {a, b} ≤ dist a b
public def Tight : Prop := ∀ a b, v.overhead {a, b} = dist a b
lemma bound_sum {X I : Type} [Finite X] [Nonempty X] {L : Layout Plane X}
    (hL : L.supp ⊆ s) [Fintype I] {T : I → X → ℂ} {p : ℝ} (h : ∀ i, v.ρ L (T i) ≤ 2 ^ p) :
    v.ρ L (∑ i, T i) ≤ 2 ^ (p + v.overhead s * bits I) := by
  rcases isEmpty_or_nonempty I with he|hne
  · rw [Fintype.sum_empty, v.zero]
    positivity
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
  obtain ⟨i, hi⟩ := v.sum hL T
  exact hi.trans (mul_le_mul_of_nonneg_right (h i) (by positivity))
variable {v} {X : Type} [Finite X] [Nonempty X] {L : Layout Plane X} {T : X → ℂ} {p : ℝ}
lemma Tight.good (h : v.Tight) : v.Good := fun a b => (h a b).le
lemma Good.supply (hv : v.Good) (h : Supply L T p) : v.ρ L T ≤ 2 ^ p := by
  obtain ⟨W, hc, hr⟩ := h
  refine (v.mono hr).trans (le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num) hc))
  rw [Wires.layout, Wires.tensor, Wires.cost, v.prod, Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]
  refine Finset.prod_le_prod (fun _ _ => v.nonneg ..) fun i _ => ?_
  rw [v.wire_eq]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right (hv _ _) (bits_nonneg _))
lemma le_exp_of_forall {x : ℝ} (h : ∀ ε : ℝ, 0 < ε → x ≤ 2 ^ (p+ε)) : x ≤ 2 ^ p := by
  rcases le_or_gt x 0 with hx|hx
  · exact hx.trans (by positivity)
  simp only [← Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) hx] at h ⊢
  exact le_of_forall_pos_le_add h
lemma Good.tp (hv : v.Good) (h : TP L T p) : v.ρ L T ≤ 2 ^ p := by
  let s := L.finite_supp.toFinset
  have sub : L.supp ⊆ s := by simp [s]
  have hnn := v.overhead_nn s
  refine le_exp_of_forall fun ε hε => ?_
  obtain ⟨n, hn, I, _, U, hc, hU, he⟩ := ((eventually_gt_atTop 0).and
    (h (ε / (1 + v.overhead s)) (by positivity))).exists
  apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
  rw [← v.pow, he]
  rcases isEmpty_or_nonempty I with he|hne
  · rw [Fintype.sum_empty, v.zero]
    positivity
  refine (v.bound_sum ((L.supp_pow n).trans sub) (fun i => hv.supply (hU i))).trans ?_
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ((add_le_add_right
    (mul_le_mul_of_nonneg_left ((bits_le_iff _ _).mpr hc) hnn) _).trans_eq ?_)
  field_simp
  ring
open SensorTwo
lemma Tight.pos (hv : v.Tight) (hs : 2 ≤ s.card) : 0 < v.overhead s := by
  obtain ⟨a, ha, b, hb, h⟩ := Finset.one_lt_card.mp hs
  have h' : ({a, b} : Finset Plane) ⊆ s := Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  exact (show 0 < v.overhead {a, b} from (hv _ _).symm ▸ dist_pos.mpr h).trans_le
    (v.overhead_mono h')
lemma directSum (hs : s.Nonempty) (hL : L.supp ⊆ s) (hd : 0 < v.overhead s)
    {I : Type} [Fintype I] [Nonempty I] (t : I → X → ℂ) :
    v.ρ (L.prod (sh s I)) (blockTensor s t) ^ (v.overhead s)⁻¹ =
      ∑ i, v.ρ L (t i) ^ (v.overhead s)⁻¹ := by
  let d (i : I) (z : s → I) := if z = (fun _ => i) then (1:ℂ) else 0
  have he : blockTensor s t = ∑ i, tmul (t i) (d i) := by funext; simp [blockTensor, d]
  have hb : Block s (L.prod (sh s I)) (fun i => tmul (t i) (d i)) := by
    intro a ha i j x y r hx hy
    simp [d] at hx hy
    have hr := r.2 ⟨a, ha⟩ rfl
    rwa [hx.1, hy.1] at hr
  rw [he, v.direct hb hs ((L.supp_prod _).trans
    (Set.union_subset hL (sh_supp _ _))) hd]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : (sh s I).Pure (d i) :=
    Layout.pure_eq (Layout.local_id _) (Layout.local_const _ _ (fun _ => i))
  have hn : d i ≠ 0 := fun h => by simpa [d] using congrFun h (fun _ => i)
  rw [v.mul, le_antisymm (v.le_one hp) (v.one_le _ hn), mul_one]
public def Tight.test (hv : v.Tight) : FlatTest where
  ρ := v.ρ
  nonneg := v.nonneg
  zero := v.zero
  mono := v.mono
  prod := v.prod
  directSum _ hs := ⟨_, hv.pos hs, fun _ hL =>
    directSum (Finset.card_pos.mp (by omega)) hL (hv.pos hs)⟩
  bit a b := by rw [v.wire_eq, hv, bits_bool, mul_one]
omit [Nonempty X] in
lemma block_res {I : Type} [Fintype I] (t : I → X → ℂ) :
    (L.prod (sh s I)).Res (blockTensor s t) L (∑ i, t i) := by
  have eq : ∑ i, t i = fun x => ∑ y, blockTensor s t (x, y) := by
    funext
    unfold blockTensor
    rw [Finset.sum_comm]
    simp
  rw [eq]
  exact Layout.res_contract ..
public def ofTest (w : FlatTest) : Profile where
  ρ := w.ρ
  nonneg := w.nonneg
  zero := w.zero
  mono := w.mono
  prod := w.prod
  weak s := by
    obtain ⟨a, b, h⟩ := exists_pair_ne Plane
    let s' := insert a (insert b s)
    obtain ⟨c, hc, he⟩ := w.directSum s' (Finset.one_lt_card.mpr
      ⟨a, by simp [s'], b, by simp [s'], h⟩)
    refine ⟨c, hc.le, ?_⟩
    intro X _ _ L hL I _ _ T
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
      (fun i => w.ρ L (T i)) Finset.univ_nonempty
    refine ⟨i, (w.mono (block_res (s := s') T)).trans ?_⟩
    have sub : L.supp ⊆ s' := fun x hx => Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (hL hx))
    unfold sh
    rw [← Real.rpow_le_rpow_iff (w.nonneg ..) (mul_nonneg (w.nonneg ..) (by positivity))
        (inv_pos.mpr hc), he L sub,
      Real.mul_rpow (w.nonneg ..) (by positivity), mul_comm c,
      Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_rpow_inv (by positivity) hc.ne',
      rpow_bits, mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun j hj => Real.rpow_le_rpow (w.nonneg ..) (hi j hj) (by positivity))
lemma tight_ofTest (w : FlatTest) : (ofTest w).Tight := by
  intro a b
  have h := (ofTest w).wire_eq a b Bool
  rw [bits_bool, mul_one] at h
  exact (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1:ℝ)<2)).injective (h.symm.trans (w.bit ..))
omit [Finite X] [Nonempty X] in
lemma ftp_iff : FTP L T p ↔ ∀ v : Profile, v.Tight → v.ρ L T ≤ 2 ^ p :=
  ⟨fun h _ hv => h hv.test, fun h w => h _ (tight_ofTest w)⟩
end Profile
end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Direct ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
open OAI.NumberTheory.Transcendence.Tensor
variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} (p : FlexPrice S v)
public def Crude (s : Finset S) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧
    ∀ {X I : Type} [Finite X] [Fintype I] {L : Layout S X},
      L.supp ⊆ s →
      ∀ (T : I → X → K) {b : WithBot ℝ}, (∀ i, p.val L (T i) ≤ b) →
        p.val L (∑ i, T i) ≤ b + ↑(c * Real.log (Fintype.card I))
public def Fold (s : Finset S) (w : ℝ) : Prop :=
  ∀ {X I : Type} [Finite X] [Fintype I] {L : Layout S X},
    L.supp ⊆ s →
    ∀ T : I → X → K, p.val L (∑ i, T i) ≤ soft w (fun i => p.val L (T i))
lemma Fold.crude {p : FlexPrice S v} {s : Finset S} {w : ℝ}
    (h : p.Fold s w) (hw : 0 ≤ w) : p.Crude s :=
  ⟨w, hw, fun hL T _ hub => (h hL T).trans (soft_le_add_log_card hw hub)⟩
variable {s : Finset S} {w : ℝ} {X I : Type} [Finite X] [Fintype I]
  {n : ℕ}
private lemma expBot_nsmul (x) (n : ℕ) : expBot (n • x) = expBot x ^ n := by
  simpa using expBot_sum (Finset.range n) (fun _ => x)
open scoped Classical in
private lemma le_of_log_types (I : Type) [Fintype I] {x y : WithBot ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ n : ℕ, n • x ≤ n • y + ↑(c * Real.log (Fintype.card (I → Fin (n + 1))))) :
    x ≤ y := by
  rw [← expBot_le_expBot]
  apply Flat.Profile.le_of_slow I (expBot_nonneg y) hc
  intro n
  rw [mul_comm c, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), rpow_bits,
    Real.rpow_def_of_pos (by positivity)]
  rw [mul_comm (Real.log _) c, ← expBot_coe, ← expBot_nsmul, ← expBot_nsmul,
    ← expBot_add, expBot_le_expBot]
  exact h n
private abbrev word (T : I → X → K) (f : Fin n → I) := tpi (fun j => T (f j))
omit [Finite X] in
private lemma pow_expand (T : I → X → K) (n : ℕ) :
    tpow (∑ i, T i) n = ∑ f, word T f := by
  funext x
  simp [word, Fintype.prod_sum]
omit [Fintype I] in
private lemma word_ires (R : Subring K) (L : Layout S X) (T : I → X → K)
    {f g : Fin n → I} (h : wordType f = wordType g) :
    (L.pow n).IRes R (word T f) (L.pow n) (word T g) := by
  obtain ⟨e, he⟩ := perm_of_wordType_eq h
  have hf : (L.pow n).Local (L.pow n) (fun x j => x (e j)) :=
    fun _ _ _ h j => h _
  have eq : (fun x => word T f (fun j => x (e j))) = word T g := by
    funext x
    exact Fintype.prod_equiv e _ _ (fun j => by simp only [he])
  rw [← eq]
  exact Layout.IRes.pull _ _ hf
private abbrev Fiber (a : I → Fin (n + 1)) := {f // wordType f = a}
private def pot (w : ℝ) (L : Layout S X) (T : I → X → K) (a : I → Fin (n + 1)) :=
  soft w fun f : Fiber a => p.val (L.pow n) (word T f.val)
open scoped Classical in
private lemma soft_expand (w : ℝ) (L : Layout S X) (T : I → X → K) (n : ℕ) :
    n • soft w (fun i => p.val L (T i)) =
      soft w (fun a : I → Fin (n + 1) => pot p w L T a) := by
  rw [nsmul_soft]
  simp only [pot, word, Layout.pow, p.val_tpi]
  exact soft_fiberwise w wordType _
private lemma pot_eq (w : ℝ) (L : Layout S X) (T : I → X → K)
    {a : I → Fin (n + 1)} (f : Fiber a) :
    pot p w L T a = p.val (L.pow n) (word T f.val) +
      ↑(w * Real.log (Fintype.card (Fiber a))) := by
  have : Nonempty (Fiber a) := ⟨f⟩
  rw [pot, ← soft_const]
  refine congrArg _ (funext fun g => ?_)
  have h := f.property.trans g.property.symm
  exact le_antisymm (p.val_le_of_ires p.integral_bot (word_ires _ L T h))
    (p.val_le_of_ires p.integral_bot (word_ires _ L T h.symm))
lemma Crude.fold_of_shared {p : FlexPrice S v} (h : p.Crude s)
    (hs : s.Nonempty) (hw : 0 ≤ w)
    (hsh : ∀ (J : Type) [Fintype J] [Nonempty J],
      p.val (Layout.shared (Subtype.val : s → S) J) (shared s J K) ≤
        ↑(w * Real.log (Fintype.card J))) :
    p.Fold s w := by
  classical
  obtain ⟨c, hc, h⟩ := h
  intro X I _ _ L hL T
  refine le_of_log_types I hc fun n => ?_
  rw [← p.val_tpow, pow_expand, ← Fintype.sum_fiberwise wordType, soft_expand]
  have hLn := (L.supp_pow n).trans hL
  refine h hLn _ fun a => le_trans ?_ (le_soft hw _ a)
  rcases isEmpty_or_nonempty (Fiber a) with he | hn
  · rw [Fintype.sum_empty, p.val_zero]
    exact bot_le
  let f := Classical.choice hn
  rw [pot_eq _ _ _ _ f]
  refine le_trans ?_ (add_le_add le_rfl (hsh (Fiber a)))
  rw [← p.val_tmul]
  exact p.val_le_of_ires p.integral_bot (Layout.IRes.sum_shared hs hLn hLn fun g =>
    word_ires _ L T (f.property.trans g.property.symm))
omit [Finite X] [Fintype I] in
private lemma word_block {L : Layout S X} {T : I → X → K}
    (hb : IsBlock s L T) (n : ℕ) : IsBlock s (L.pow n) (word T) := by
  intro a ha i j x y r hx hy
  simp only [word, tpi_apply, Ne, Finset.prod_eq_zero_iff, not_exists, Finset.mem_univ,
    true_and] at hx hy
  exact funext (fun k => hb a ha _ _ _ _ (r k) (hx k) (hy k))
lemma le_block_of_shared (hs : s.Nonempty) (hw : 0 ≤ w)
    (hsh : ∀ (J : Type) [Fintype J] [Nonempty J],
      ↑(w * Real.log (Fintype.card J)) ≤
        p.val (Layout.shared (Subtype.val : s → S) J) (shared s J K))
    {L : Layout S X} (hL : L.supp ⊆ s) {T : I → X → K} (hb : IsBlock s L T) :
    soft w (fun i => p.val L (T i)) ≤ p.val L (∑ i, T i) := by
  classical
  refine le_of_log_types I hw fun n => ?_
  rw [soft_expand, ← p.val_tpow, pow_expand]
  refine soft_le_add_log_card hw fun a => ?_
  rcases isEmpty_or_nonempty (Fiber a) with he | hn
  · rw [pot, soft_empty]
    exact bot_le
  let f := Classical.choice hn
  rw [pot_eq _ _ _ _ f]
  refine le_trans (add_le_add le_rfl (hsh (Fiber a))) ?_
  rw [← p.val_tmul]
  have hLn := (L.supp_pow n).trans hL
  exact p.val_le_of_ires p.integral_bot ((word_block hb n).extract hs hLn hLn
    Subtype.val Subtype.val_injective fun g =>
      word_ires _ L T (g.property.trans f.property.symm))
end OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Admissible ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
open OAI.NumberTheory.Transcendence.Tensor Flat Filter
variable {K : Type} [Field K] (H : ColdPrice K) {v : AbsoluteValue K ℝ}
public def BelowCost (p : FlexPrice Plane v) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → K),
    p.val L T ≤ H.val L T + logSup v T
public def Admissible (p : FlexPrice Plane v) : Prop :=
  BelowCost H p ∧ ∀ s : Finset Plane, s.Nonempty → p.Fold s (width s)
public abbrev Points (v : AbsoluteValue K ℝ) := {p : FlexPrice Plane v // Admissible H p}
public instance : CompactSpace (Points H v) := by
  refine isCompact_iff_compactSpace.mp <| FlexPrice.isCompact_of_bddAbove ?_
    (fun L T => ⟨_, fun p hp => hp.1 L T⟩)
  change IsClosed {p : FlexPrice Plane v | Admissible H p}
  simp only [Admissible, BelowCost, FlexPrice.Fold, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ (isClosed_iInter fun s => isClosed_iInter fun hs => ?_)
  · repeat' refine isClosed_iInter fun _ => ?_
    exact isClosed_le (FlexPrice.continuous_val ..) continuous_const
  · repeat' refine isClosed_iInter fun _ => ?_
    exact isClosed_le (FlexPrice.continuous_val ..)
      ((continuous_soft (H.width_nonneg s hs)).comp (continuous_pi fun _ =>
        FlexPrice.continuous_val ..))
variable {p : FlexPrice Plane v} {s : Finset Plane} {w : ℝ}
  {X : Type} [Finite X]
lemma upper {H : ColdPrice K} (hp : BelowCost H p)
    (L : Layout Plane X) {T : X → K} (h : ∀ x, v (T x) ≤ 1) :
    p.val L T ≤ H.val L T :=
  (hp L T).trans (add_le_of_nonpos_right (logSup_nonpos v h))
lemma cold_shared (hs : s.Nonempty) (I : Type) [Fintype I] [Nonempty I] :
    H.val (Layout.shared (Subtype.val : s → Plane) I) (shared s I K) =
      ↑(width s * Real.log (Fintype.card I)) := by
  have := hs.to_subtype
  rw [H.val_shared, Nat.card_eq_fintype_card]
  simp
lemma admissible_of_crude {H : ColdPrice K} (hp : BelowCost H p)
    (hc : ∀ s : Finset Plane, s.Nonempty → p.Crude s) :
    Admissible H p := by
  refine ⟨hp, fun s hs => (hc s hs).fold_of_shared hs (H.width_nonneg _ hs) ?_⟩
  intro I _ _
  rw [← cold_shared H hs I]
  exact upper hp _ (fun _ => by unfold shared; split <;> simp)
private lemma cold_fold (hs : s.Nonempty) (hw : width s ≤ w) :
    H.Fold s w := by
  have h : H.Fold s (width s) := fun hL T => H.val_sum_le_soft hs hL T
  have hn := H.width_nonneg s hs
  apply (h.crude hn).fold_of_shared hs (hn.trans hw)
  intro I _ _
  rw [cold_shared H hs I]
  exact WithBot.coe_le_coe.mpr <| mul_le_mul_of_nonneg_right hw
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I)))
lemma split (hv : IsNonarchimedean v) (hs : s.Nonempty)
    {L : Layout Plane X} (hL : L.supp ⊆ s) (hw : width s ≤ w)
    {I : Type} [Fintype I] (U : I → X → K) {a b : ℝ}
    (h : soft w (fun i => H.val L (U i) + logSup v (U i)) ≤ ↑(a + b)) :
    ∃ Z, H.val L Z ≤ ↑a ∧ logSup v ((∑ i, U i) - Z) ≤ ↑b := by
  let C : I → X → K := fun i => if ↑b ≤ logSup v (U i) then U i else 0
  refine ⟨∑ i, C i, ?_, ?_⟩
  · rw [WithBot.coe_add] at h
    apply WithBot.le_of_add_le_add_right (WithBot.coe_ne_bot (a := b))
    refine le_trans (add_le_add (cold_fold H hs hw hL C) le_rfl) ?_
    rw [← soft_add_const]
    refine le_trans (soft_mono ((H.width_nonneg _ hs).trans hw) ?_) h
    intro i
    dsimp only [C]
    split
    · exact add_le_add le_rfl ‹_›
    · simp
  · rw [← Finset.sum_sub_distrib]
    refine logSup_sum_le hv fun i => ?_
    dsimp only [C]
    split
    · rw [sub_self, (logSup_eq_bot ..).mpr rfl]; exact bot_le
    · rw [sub_zero]; exact le_of_not_ge ‹_›
theorem exists_approx (hv : IsNonarchimedean v) (L : Layout Plane X)
    {T : X → K} (hT : T ≠ 0) :
    ∃ p : Points H v, ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      ∃ Z, H.val (L.pow n) Z ≤ ↑(n * (H.real L T - δ)) ∧
        logSup v (tpow T n - Z) ≤ ↑(n * (p.val.real L T - H.real L T + 2 * δ)) := by
  let s := insert 0 L.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  have hL : L.supp ⊆ s := fun _ hx =>
    Finset.mem_insert_of_mem (L.finite_supp.mem_toFinset.mpr hx)
  obtain ⟨w, hw⟩ := exists_gt (width s)
  have hpos := (H.width_nonneg _ hs).trans_lt hw
  obtain ⟨p, hp, hf, hg⟩ := exists_minorant (cost hv H.toFlexPrice) hpos L T
  have hadm : Admissible H p := by
    refine admissible_of_crude hp fun s' _ => ?_
    have hfold : p.Fold s' w := fun _ U => hf _ U
    exact hfold.crude hpos.le
  refine ⟨⟨p, hadm⟩, fun δ hδ => ?_⟩
  have hb : p.val L T < ↑(p.real L T + δ) := by
    rw [p.val_eq_real L hT, WithBot.coe_lt_coe]
    exact lt_add_of_pos_right _ hδ
  filter_upwards [hg _ hb] with n hn
  obtain ⟨I, _, U, he, hU⟩ := hn
  rw [← he]
  apply split H hv hs ((L.supp_pow n).trans hL) hw.le
  refine hU.le.trans_eq ?_
  rw [← WithBot.coe_nsmul, nsmul_eq_mul]
  congr 1
  ring
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Score ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
open OAI.NumberTheory.Transcendence Tensor Arith
open Filter Topology
public structure Setting (K : Type) [Field K] [NumberField K] where
  H : ColdPrice K
  height : H.height
  s : Finset (FinPlace K)
  t : ℝ
  pos : 0 < t
variable {K : Type} [Field K] [NumberField K]
namespace Setting
variable (C : Setting K)
section
variable (v : C.s)
lemma ultra_aux : IsNonarchimedean (fun x => v.val.abv x ^ C.t) := by
  intro x y
  rcases le_max_iff.mp (v.val.isNonarchimedean x y) with h | h
  · exact le_max_of_le_left (Real.rpow_le_rpow (v.val.abv.nonneg _) h C.pos.le)
  · exact le_max_of_le_right (Real.rpow_le_rpow (v.val.abv.nonneg _) h C.pos.le)
public def av : AbsoluteValue K ℝ where
  toFun x := v.val.abv x ^ C.t
  map_mul' x y := by rw [map_mul, Real.mul_rpow (v.val.abv.nonneg _) (v.val.abv.nonneg _)]
  nonneg' x := Real.rpow_nonneg (v.val.abv.nonneg _) _
  eq_zero' x := by simp [Real.rpow_eq_zero_iff_of_nonneg (v.val.abv.nonneg _), C.pos.ne']
  add_le' _ _ := (C.ultra_aux v).add_le (fun _ => Real.rpow_nonneg (v.val.abv.nonneg _) _)
lemma av_apply (x : K) : C.av v x = v.val.abv x ^ C.t := rfl
lemma ultra : IsNonarchimedean (C.av v) := C.ultra_aux v
private lemma av_bound {x : K} {b : ℝ} (h : logBot (C.av v x) ≤ ↑b) :
    v.val.abv x ≤ Real.exp (b / C.t) := by
  rw [← Real.rpow_le_rpow_iff (v.val.abv.nonneg _) (Real.exp_pos _).le C.pos,
    ← Real.exp_mul, div_mul_cancel₀ _ C.pos.ne', ← C.av_apply]
  rwa [← logBot_le_logBot ((C.av v).nonneg _) (Real.exp_pos _).le, logBot_exp]
end
public abbrev Space := (v : C.s) → Points C.H (C.av v)
variable {X Y : Type} [Finite X] [Finite Y]
public def gap (L : Layout Plane X) (T : X → K) (v : C.s) (p : C.Space) :=
  (p v).val.real L T - C.H.real L T
public def balance (L : Layout Plane X) (T : X → K) (p : C.Space) :=
  ∑ v : C.s, v.val.place.weight * C.gap L T v p
public def score (L : Layout Plane X) (T : X → K) (p : C.Space) :=
  C.balance L T p + C.t * Price.arch T
lemma continuous_balance (L : Layout Plane X) (T) : Continuous (C.balance L T) := by
  unfold balance gap
  exact continuous_finsetSum _ fun v _ => continuous_const.mul
    (((FlexPrice.continuous_real L T).comp (continuous_subtype_val.comp (continuous_apply v))).sub continuous_const)
lemma continuous_score (L : Layout Plane X) (T) : Continuous (C.score L T) :=
  (C.continuous_balance ..).add continuous_const
lemma score_tmul (L : Layout Plane X) (M : Layout Plane Y)
    {T : X → K} {U : Y → K} (hT : T ≠ 0) (hU : U ≠ 0) :
    C.score (L.prod M) (tmul T U) = C.score L T + C.score M U := by
  funext p
  have add (v) : C.gap (L.prod M) (tmul T U) v p = C.gap L T v p + C.gap M U v p := by
    unfold gap
    rw [(p v).val.real_tmul L M hT hU, C.H.real_tmul L M hT hU, add_sub_add_comm]
  simp only [Pi.add_apply, score, balance, add, Price.arch_tmul hT hU,
    mul_add, Finset.sum_add_distrib]
  exact add_add_add_comm ..
public def scores : AddSubmonoid (C.Space → ℝ) where
  carrier := {f | ∃ (X : Type) (_ : Finite X) (L : Layout Plane X) (T : X → K),
    T ≠ 0 ∧ (∀ x, IsIntegral ℤ (T x)) ∧ C.score L T = f}
  add_mem' := by
    rintro _ _ ⟨X, _, L, T, hT, ht, rfl⟩ ⟨Y, _, M, U, hU, hu, rfl⟩
    exact ⟨_, inferInstance, L.prod M, tmul T U, tmul_ne_zero hT hU,
      fun _ => (ht _).mul (hu _), C.score_tmul L M hT hU⟩
  zero_mem' := by
    refine ⟨Unit, inferInstance, .subsingle _ _, 1, one_ne_zero, fun _ => isIntegral_one, ?_⟩
    funext p
    rw [score, Price.arch_unit, mul_zero, add_zero]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [gap, FlexPrice.real, FlexPrice.real, show (1 : Unit → K) = fun _ => 1 from rfl,
      (p v).val.val_one, C.H.val_one, sub_self, mul_zero]
lemma score_mem (L : Layout Plane X) {T : X → K} (hT : T ≠ 0)
    (ht : ∀ x, IsIntegral ℤ (T x)) :
    C.score L T ∈ C.scores := ⟨_, inferInstance, L, T, hT, ht, rfl⟩
theorem win {f : C.Space → ℝ} (hf : f ∈ C.scores) : ∃ p, 0 ≤ f p := by
  obtain ⟨X, _, L, T, hT, ht, rfl⟩ := hf
  choose p hp using fun v => exists_approx C.H (C.ultra v) L hT
  refine ⟨p, ?_⟩
  let g := C.gap L T
  let a (δ : ℝ) (v : C.s) := (g v p + 2 * δ) / C.t
  let b (δ : ℝ) := (∑ v : C.s, v.val.place.weight * a δ v) + Price.arch T
  have eq : C.score L T p = C.t * b 0 := by
    unfold score balance b
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [a, g]
    rw [mul_zero, add_zero, mul_left_comm, mul_div_cancel₀ _ C.pos.ne']
  rw [eq]
  have cb : Continuous b := by unfold b a; fun_prop
  refine mul_nonneg C.pos.le (ge_of_tendsto (cb.continuousWithinAt (s := Set.Ioi 0)) ?_)
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  apply C.height L hT ht C.s (a δ) hδ
  refine Eventually.frequently (eventually_all.mpr fun v => ?_)
  filter_upwards [hp v δ hδ] with n hn
  obtain ⟨Z, hZ, he⟩ := hn
  refine ⟨Z, hZ, fun x => ?_⟩
  dsimp only [a]
  rw [← mul_div_assoc]
  exact C.av_bound v ((entry_le_logSup ..).trans he)
end Setting
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Wire ===
section
noncomputable section
open OAI.NumberTheory.Transcendence Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {K : Type} [Field K]
lemma wire_ne_zero (X : Type) [Finite X] [Nonempty X] :
    wire X K ≠ 0 :=
  Schanuel.TensorPrice.Raw.obj_ne.mp (Schanuel.TensorPrice.Raw.edge_ne K () () X)
namespace FlexPrice
variable {S R : Type} {v : AbsoluteValue K ℝ} (p : FlexPrice S v)
public def onSites (f : R → S) : FlexPrice R v where
  val L T := p.val (L.map f) T
  ultra := p.ultra
  val_eq_bot := p.val_eq_bot
  val_tmul L M T U := by rw [Layout.map_prod, p.val_tmul]
  val_smul L c T := p.val_smul ..
  mono_kernel hk hi he := p.mono_kernel (by rw [← Layout.map_prod]; exact hk.map f) hi he
lemma wire_triangle (a b c : S) (X : Type) [Finite X] [Nonempty X] :
    p.real (Layout.wire a c X) (wire X K) ≤
      p.real (Layout.wire a b X) (wire X K) + p.real (Layout.wire b c X) (wire X K) := by
  classical
  let := Fintype.ofFinite X
  rw [← WithBot.coe_le_coe, WithBot.coe_add]
  simp only [← p.val_eq_real _ (wire_ne_zero X), ← p.val_tmul]
  exact p.val_le_of_pull_contract (Layout.atom b X)
    (fun ((x, z), y) => ((x, y), (y, z))) (fun _ => 1)
    (fun _ _ _ h => ⟨⟨h.1.1, h.2⟩, h.2, h.1.2⟩) (Layout.pure_const ..)
    (by simp) (by simp [wire])
end FlexPrice
namespace Envelope
variable {v : AbsoluteValue K ℝ} {H : ColdPrice K}
private lemma admissible_shift {p : FlexPrice Plane v} (hp : Admissible H p)
    (z : Plane) : Admissible H (p.onSites (· + z)) := by
  apply admissible_of_crude
  · intro X _ L T
    rw [← H.val_translation L T z]
    exact hp.1 (L.map _) T
  · intro s hs
    let t := s.image (· + z)
    have ht : t.Nonempty := hs.image _
    apply FlexPrice.Fold.crude _ (H.width_nonneg t ht)
    intro X I _ _ L hL T
    have hl : (L.map (· + z)).supp ⊆ t := by
      rw [Layout.supp_map]
      exact fun _ ⟨_, hx, he⟩ => Finset.mem_image.mpr ⟨_, hL hx, he⟩
    exact hp.2 t ht hl T
public def WireTight (H : ColdPrice K) (p : FlexPrice Plane v) : Prop :=
  ∀ (a b : Plane) (X : Type) [Finite X] [Nonempty X],
    p.val (Layout.wire a b X) (wire X K) = H.val (Layout.wire a b X) (wire X K)
lemma val_wire (H : ColdPrice K) (a b : Plane) (X : Type) [Finite X] [Nonempty X] :
    H.val (Layout.wire a b X) (wire X K) = ↑(dist a b * Real.log (Nat.card X)) := by
  rw [H.val_wire, Flat.Cap.width_pair]
namespace Setting
open Schanuel.ThermalPrice
variable [NumberField K] (C : Setting K) {X : Type} [Finite X]
private def shift (z : Plane) (p : C.Space) : C.Space :=
  fun v => ⟨(p v).val.onSites (· + z), admissible_shift (p v).property z⟩
private lemma balance_shift (L : Layout Plane X) (T : X → K) (p : C.Space) (z : Plane) :
    C.balance L T (C.shift z p) = C.balance (L.map (· + z)) T p := by
  unfold balance gap
  rw [C.H.translation]
  rfl
private def scoreSystem : ScoreSystem Plane C.Space where
  shift := C.shift
  base p := by
    funext v
    apply Subtype.ext
    apply FlexPrice.isEmbedding_pointwise.injective
    funext T
    simp [shift, FlexPrice.pointwise, FlexPrice.onSites, show (fun x : Plane => x) = id from rfl,
      Layout.map_id]
  compose a b p := by
    funext v
    apply Subtype.ext
    apply FlexPrice.isEmbedding_pointwise.injective
    funext T
    simp [shift, FlexPrice.pointwise, FlexPrice.onSites, ← Layout.map_comp,
      Function.comp_def, add_assoc]
  score := C.scores
  stable hf z := by
    obtain ⟨X, _, L, T, hT, ht, rfl⟩ := hf
    refine ⟨X, inferInstance, L.map (· + z), T, hT, ht, ?_⟩
    funext p
    rw [Function.comp_apply, score, score, C.balance_shift]
  win := C.win
variable (X) [Nonempty X]
private lemma wire_nonpos (a b : Plane) (p : C.Space) (v : C.s) :
    C.gap (Layout.wire a b X) (wire X K) v p ≤ 0 := by
  unfold gap
  rw [sub_nonpos, ← WithBot.coe_le_coe, ← (p v).val.val_eq_real _ (wire_ne_zero X),
    ← C.H.val_eq_real _ (wire_ne_zero X)]
  exact upper (p v).property.1 _ fun _ => by unfold wire; split <;> simp
private abbrev wireBal (a b : Plane) := C.balance (Layout.wire a b X) (wire X K)
private lemma wireBal_nonpos (a b : Plane) (p : C.Space) : C.wireBal X a b p ≤ 0 :=
  Finset.sum_nonpos fun _ _ => mul_nonpos_of_nonneg_of_nonpos
    (Arith.Place.weight_pos _).le (C.wire_nonpos ..)
private lemma wire_triangle {a b c : Plane} (h : dist a c = dist a b + dist b c)
    (p : C.Space) :
    C.wireBal X a c p ≤ C.wireBal X a b p + C.wireBal X b c p := by
  have he (x y : Plane) : C.H.real (Layout.wire x y X) (wire X K) =
      dist x y * Real.log (Nat.card X) := by rw [FlexPrice.real, val_wire]; rfl
  unfold wireBal balance
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ v.val.place.weight_pos.le
  unfold gap
  rw [he, he, he, h, add_mul, ← add_sub_add_comm]
  exact sub_le_sub ((p v).val.wire_triangle ..) le_rfl
private lemma wire_chain (a d : Plane) (p : C.Space) (n : ℕ) :
    C.wireBal X a (a + n • d) p ≤
      ∑ i : Fin n, C.wireBal X a (a + d) (C.shift (i.val • d) p) := by
  induction n with
  | zero => rw [Fintype.sum_empty]; exact C.wireBal_nonpos ..
  | succ n ih =>
    have he : a + d + n • d = a + (n + 1) • d := by rw [succ_nsmul']; abel
    have h : dist a (a + (n + 1) • d) =
        dist a (a + n • d) + dist (a + n • d) (a + (n + 1) • d) := by
      have hnorm (m : ℕ) : ‖m • d‖ = m * ‖d‖ := by
        simpa only [Nat.cast_smul_eq_nsmul] using norm_smul_of_nonneg (Nat.cast_nonneg m) d
      rw [dist_self_add_right, dist_self_add_right, ← he, dist_add_right, dist_self_add_right,
        hnorm, hnorm]
      push_cast
      rw [add_mul, one_mul]
    rw [Fin.sum_univ_castSucc]
    refine (C.wire_triangle X h p).trans (add_le_add ih (le_of_eq ?_))
    unfold wireBal
    rw [C.balance_shift]
    simp [Layout.wire, he]
private lemma wire_penalty (a b : Plane) :
    C.wireBal X a b ∈ C.scoreSystem.penalties := by
  refine ⟨?_, C.continuous_balance .., C.wireBal_nonpos X a b⟩
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨_, (add_sub_cancel a b).symm⟩
  intro ε hε
  obtain ⟨n, hn, h⟩ := exists_nat_gt (max 0 (C.t * Price.arch (wire X K) / ε))
    |>.imp (fun _ hn => max_lt_iff.mp hn)
  have : NeZero n := ⟨(show 0 < n from by exact_mod_cast hn).ne'⟩
  refine ⟨Fin n, inferInstance, inferInstance, (fun i => i.val • d), _,
    C.score_mem (Layout.wire a (a + n • d) X) (wire_ne_zero X) ?_, fun p => ?_⟩
  · intro x
    unfold wire
    split
    · exact isIntegral_one
    · exact isIntegral_zero
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact add_le_add (C.wire_chain X a d p n) ((div_lt_iff₀ hε).mp h).le
theorem exists_wire_tight {Y : Type} [Finite Y] (L : Layout Plane Y)
    {T : Y → K} (hT : T ≠ 0) (ht : ∀ y, IsIntegral ℤ (T y)) :
    ∃ p : C.Space, 0 ≤ C.score L T p ∧ ∀ v, WireTight C.H (p v).val := by
  obtain ⟨p, hp, sat⟩ := C.scoreSystem.saturate (C.continuous_score L T)
    (C.scoreSystem.score_approx (C.score_mem L hT ht))
  refine ⟨p, hp, fun v a b J _ _ => ?_⟩
  rw [(p v).val.val_eq_real _ (wire_ne_zero J), C.H.val_eq_real _ (wire_ne_zero J),
    WithBot.coe_eq_coe]
  have h := sat _ (C.wire_penalty J a b)
  unfold wireBal balance at h
  rw [Finset.sum_eq_zero_iff_of_nonpos (fun w _ =>
    mul_nonpos_of_nonneg_of_nonpos w.val.place.weight_pos.le (C.wire_nonpos ..))] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp (h v (Finset.mem_univ _))).resolve_left
    v.val.place.weight_pos.ne')
end Setting
end Envelope
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

namespace OAI.ERH
public def _m11 : Prop := ∀ (q n : ℕ) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (E : Type) (V : OAI.NumberTheory.ExtendedRiemannHypothesis.View OAI.NumberTheory.Transcendence.Tensor.Plane E) (R : Type) [CommRing R] (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Setup p V n R) (d h : ℕ) (x : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Sig n E R), OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Derived s d h x → 0 < d
end OAI.ERH

namespace OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.ERH._m11
def H2 : Prop := OAI.ERH._m1 → OAI.ERH._m2 → OAI.ERH._m3 → OAI.ERH._m4 → OAI.ERH._m5 → OAI.ERH._m6 → OAI.ERH._m7 → OAI.ERH._m8 → OAI.ERH._m9 → OAI.ERH._m10 → OAI.ERH._m11 → ∀ (K : Type) [Field K] [NumberField K], ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧ (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧ (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)

theorem main : H1 → H2 → OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hm10 => h2 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hm10 h1

end OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
