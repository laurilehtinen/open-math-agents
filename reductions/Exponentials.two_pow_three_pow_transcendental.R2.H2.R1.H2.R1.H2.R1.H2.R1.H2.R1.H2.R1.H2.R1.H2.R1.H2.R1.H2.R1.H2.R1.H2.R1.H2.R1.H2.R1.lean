import OMAReductions.R_Exponentials_two_pow_three_pow_transcendental_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/Transcendence, license Apache-2.0).
This closed atomic reduction tree partitions the 649-module (~6.72 MB stripped)
proof into 15 reductions and 16 leaf proofs, each <= 460 KB and <= 60 local
definitions per reduction. The `scl` tactic / `Arith.Scl.*` and `generic_point`
modules were replaced with direct Mathlib proofs, and all disallowed `set_option`,
`attribute`, `notation`, and `@[...]` directives were replaced with plain Lean 4.33.1.
-/

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.ArithmeticBridge ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge
open Set Function Topology
open scoped TensorProduct
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
section Descent
variable [Algebra k ℂ]
private def twist (σ : Gal(ℂ/k)) : ℂ ⊗[k] A →ₐ[k] ℂ ⊗[k] A :=
  Algebra.TensorProduct.map σ.toAlgHom (.id k A)
private lemma twist_mul (σ τ : Gal(ℂ/k)) (z : ℂ ⊗[k] A) :
    twist σ (twist τ z) = twist (σ*τ) z := by
  induction z with
  | zero => simp
  | add x y h g => rw [map_add, map_add, map_add, h, g]
  | tmul => simp [twist]
private lemma twist_one (z : ℂ ⊗[k] A) : twist 1 z = z := by
  induction z with
  | zero => simp
  | add x y h g => rw [map_add, h, g]
  | tmul => simp [twist]
private lemma descend (z : ℂ ⊗[k] A) (h : ∀ σ, twist σ z = z) :
    ∃ a : A, (1:ℂ) ⊗ₜ[k] a = z := by
  have := (algebraMap k ℂ).charZero
  let b := Module.Free.chooseBasis k A
  let d := b.baseChange ℂ
  have hb (i) (σ : Gal(ℂ/k)) (w : ℂ ⊗[k] A) :
      σ (d.repr w i) = d.repr (twist σ w) i := by
    induction w with
    | zero => simp
    | add _ _ e g => simp only [map_add, Finsupp.add_apply, e, g]
    | tmul => simp [d, twist]; rw [Algebra.smul_def, map_mul, AlgEquiv.commutes, Algebra.smul_def]
  change z ∈ (Algebra.TensorProduct.includeRight : A →ₐ[k] ℂ ⊗[k] A).range
  rw [← d.linearCombination_repr z]
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  apply sum_mem
  intro i _
  obtain ⟨r, e⟩ := IntermediateField.mem_bot.mp ((Fields.fixed_iff k (d.repr z i)).mp
    (fun σ => by rw [hb, h]))
  rw [← e, algebraMap_smul]
  rw [show d i = (1:ℂ) ⊗ₜ[k] b i by simp [d]]
  refine ⟨r • b i, ?_⟩
  simp
private def satIdeal (e : ℂ ⊗[k] A) : Ideal (ℂ ⊗[k] A) :=
  Ideal.span (range fun σ => twist σ e)
private lemma saturated [Algebra.FiniteType k A] (e : ℂ ⊗[k] A) (he : IsIdempotentElem e) :
    ∃ a : A, IsIdempotentElem a ∧ 1 ⊗ₜ a ∈ satIdeal e ∧ (1 ⊗ₜ a) * e = e := by
  have mem (σ) : twist σ e ∈ satIdeal e := Ideal.subset_span ⟨_, rfl⟩
  have h : satIdeal e ≤ satIdeal e * satIdeal e := by
    apply Ideal.span_le.mpr
    rintro _ ⟨σ, rfl⟩
    change twist σ e ∈ satIdeal e * satIdeal e
    exact (he.map (twist σ)).eq ▸ Ideal.mul_mem_mul (mem σ) (mem σ)
  have := Algebra.FiniteType.isNoetherianRing ℂ (ℂ ⊗[k] A)
  obtain ⟨r, hr, g⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul _ _
    (IsNoetherian.noetherian _) h
  simp only [smul_eq_mul] at g
  have t (σ) : twist σ r ∈ satIdeal e := by
    have : satIdeal e ≤ Ideal.comap (twist σ) (satIdeal e) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨τ, rfl⟩
      change twist σ (twist τ e) ∈ satIdeal e
      rw [twist_mul]
      exact mem _
    exact this hr
  obtain ⟨a, rfl⟩ := descend r (fun σ => by
    have := congrArg (twist σ) (g _ (t σ⁻¹))
    rwa [map_mul, twist_mul, mul_inv_cancel, twist_one, mul_comm, g _ (t σ)] at this)
  refine ⟨a, ?_, hr, g _ (by simpa only [twist_one] using mem 1)⟩
  apply Algebra.TensorProduct.includeRight_injective (algebraMap k ℂ).injective
  rw [map_mul]
  exact g _ hr
end Descent
variable {ι : k →+* ℂ}
lemma conjugate_joined [SmoothCurve k A] [CurveComponents]
    (x y : Sol ι A)
    (h : ∀ a, IsIdempotentElem a → x a = y a) :
    ∃ (σ : Gal(ℂ/ℚ)) (z : Sol ι A), Sol.Conj σ x z ∧ Joined z y := by
  let := ι.toAlgebra
  let f : Sol (RingHom.id ℂ) (ℂ ⊗[k] A) ≃ₜ Sol ι A := Sol.tensorHomeomorph
  have tm (w) (c : ℂ) (a : A) : f.symm w (c ⊗ₜ a) = c * w a :=
    w.extendTensor_tmul (σ:=RingHom.id ℂ) c a
  obtain ⟨e, he, cut⟩ := CurveComponents.cut (f.symm y)
  obtain ⟨a, ha, ma, g⟩ := saturated e he
  have h₁ : f.symm y e ≠ 0 := (cut _).mpr (.refl _)
  have h₂ : f.symm x (1 ⊗ₜ a) ≠ 0 := by
    rw [tm, h a ha, ← tm]
    exact left_ne_zero_of_mul (by rw [← map_mul, g]; exact h₁)
  obtain ⟨τ, hτ⟩ : ∃ τ : Gal(ℂ/k), f.symm x (twist τ e) ≠ 0 := by
    by_contra! k
    have : satIdeal e ≤ RingHom.ker (f.symm x).toRingHom :=
      Ideal.span_le.mpr (by rintro _ ⟨τ, rfl⟩; exact k τ)
    exact h₂ (this ma)
  have := ι.charZero
  let σ : Gal(ℂ/ℚ) := τ.symm.restrictScalars ℚ
  let z := Sol.conj σ (fun a => τ.symm.commutes a : ∀ a, σ (ι a) = ι a) x
  have tw (b) : f.symm x (twist τ b) = τ (f.symm z b) := by
    induction b with
    | zero => simp
    | add _ _ h g => simp only [map_add, h, g]
    | tmul c d =>
      have : τ (z d) = x d := τ.apply_symm_apply _
      simp [twist, tm, this]
  rw [tw, map_ne_zero_iff _ τ.injective] at hτ
  refine ⟨σ, z, fun _ => rfl, ?_⟩
  have j : Joined (f (f.symm z)) (f (f.symm y)) :=
    ⟨((cut _).mp hτ).symm.somePath.map f.continuous⟩
  simpa using j
variable (x : Sol ι A)
public structure Actions (G : Type*) [TopologicalSpace G] where
  act (B : FinEt k A) : G → Equiv.Perm (B.Fiber x)
  lc (B) (u) : IsLocallyConstant (fun g => act B g u)
  natural {B D} (f : D.carrier →ₐ[A] B.carrier) (g : G) (u : B.Fiber x) :
    act D g (u.comp f) = (act B g u).comp f
namespace Actions
variable {x} {G H : Type*} [TopologicalSpace G] [TopologicalSpace H]
    (r : Actions x G)
set_option maxHeartbeats 800000 in
lemma preserves_idempotent (B : FinEt k A) (g : G) (u : B.Fiber x)
    (a : B) (ha : IsIdempotentElem a) :
    u a = r.act B g u a := by
  have nz (a : B) (ha : IsIdempotentElem a) (h : u a ≠ 0) :
      r.act B g u a ≠ 0 := by
    have hu : IsUnit (u.toRingHom a) := isUnit_iff_ne_zero.mpr h
    let D : FinEt k A :=
      { carrier := Localization.Away a
        etale := Algebra.Etale.comp A B _
        finite := .of_surjective (IsScalarTower.toAlgHom A B _).toLinearMap
          (IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem a ha) }
    let i : B →ₐ[A] D := IsScalarTower.toAlgHom ..
    let v : D.Fiber x := ⟨IsLocalization.Away.lift a hu,
      fun b => by rw [← i.commutes]; exact (IsLocalization.Away.lift_eq ..).trans (u.commutes b)⟩
    rw [show u = v.comp i from Sol.ext fun b => (IsLocalization.Away.lift_eq a hu b).symm,
      r.natural]
    exact ((IsLocalization.Away.algebraMap_isUnit a).map (r.act D g v)).ne_zero
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (ha.map u) with h|h
  · have n := nz _ ha.one_sub (by simp [h])
    rw [map_sub, map_one, sub_ne_zero] at n
    exact h.trans ((IsIdempotentElem.iff_eq_zero_or_one.mp (ha.map _)).resolve_right (Ne.symm n)).symm
  · exact h.trans ((IsIdempotentElem.iff_eq_zero_or_one.mp (ha.map _)).resolve_left
      (nz a ha (by simp [h]))).symm
public def Complete : Prop :=
  ∀ (B : FinEt k A) (u v : B.Fiber x),
    (∀ a, IsIdempotentElem a → u a = v a) → ∃ g : G, r.act B g u = v
lemma exists_match [CompactSpace G] (c : r.Complete)
    (s : Actions x H) (h : H) : ∃ g : G, ∀ B, r.act B g = s.act B h := by
  let I := (B : FinEt k A) × B.Fiber x
  have : Nonempty I := ⟨FinEt.trivial k A, x.toRingHom, fun _ => rfl⟩
  let t (i : I) := {g | r.act i.1 g i.2 = s.act i.1 h i.2}
  have cn i : (t i).Nonempty := c _ _ _ (s.preserves_idempotent _ h _)
  have cl i : IsClosed (t i) := ((r.lc _ _).isClopen_fiber _).isClosed
  have d : Directed (· ⊇ ·) t := by
    have sub {B D : FinEt k A} (f : D →ₐ[A] B) (u : B.Fiber x) (v : D.Fiber x)
        (e : u.comp f = v) : t ⟨B, u⟩ ⊆ t ⟨D, v⟩ := by
      intro g (m : r.act B g u = s.act B h u)
      change r.act D g v = s.act D h v
      rw [← e, r.natural, s.natural, m]
    rintro ⟨B, u⟩ ⟨D, v⟩
    exact ⟨⟨B.tensor D, u.tensorLift v⟩,
      sub _ _ _ (Sol.tensorLift_comp_left u v),
      sub _ _ _ (Sol.tensorLift_comp_right u v)⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    t d cn (fun i => (cl i).isCompact) cl
  exact ⟨g, fun B => Equiv.ext fun u => mem_iInter.mp hg ⟨B, u⟩⟩
end Actions
section Et
public abbrev point := OverPoint.ofRing x.toRingHom
public abbrev Γ := EtPath (point x) (point x)
public def cmp (B : FinEt k A) : Sol (point x).rv B ≃ B.Fiber x :=
  EtSite.solCast (OverPoint.rv_ofRing _)
variable [ConnectedSpace (PrimeSpectrum A)]
open Site.FPath
public def perm (B : FinEt k A) : Γ x →* Equiv.Perm (B.Fiber x) :=
  MonoidHom.mk' (fun g => (cmp x B).symm.trans (g.trSol.trans (cmp x B))) (by
    intro g h
    change (cmp x B).symm.trans ((h.trans g).trSol.trans _) = _
    rw [trSol_trans]
    ext; rfl)
lemma lc_perm (B : FinEt k A) : IsLocallyConstant (perm x B) :=
  locallyConstant_trSol.comp
    (fun e => (cmp x B).symm.trans (e.trans (cmp x B)))
public def et : Actions x (Γ x) where
  act B := perm x B
  lc B u := (lc_perm x B).comp (fun e => e u)
  natural {B D} f g u := congrArg (cmp x D) (trSol_comp g ((cmp x B).symm u) f)
lemma et_complete : (et x).Complete := by
  intro B u v h
  let P w := ∃ g, perm x B g u = w
  have inv (g) (w) : P w → P (perm x B g w) := by
    rintro ⟨k, rfl⟩
    exact ⟨g*k, by rw [map_mul]; rfl⟩
  have iff (g) (w) : P (perm x B g w) ↔ P w :=
    ⟨fun a => by simpa using inv g⁻¹ _ a, inv g w⟩
  obtain ⟨a, ha, d⟩ := EtSite.invariant_idem (x:=point x) (fun s => P (cmp x B s))
    (fun g s => iff g (cmp x B s))
  have k (w) : P w ↔ w a = 1 := by
    have e := d _ (.refl _) ((cmp x B).symm w)
    rw [trSol_refl, Equiv.refl_apply, Equiv.apply_symm_apply] at e
    change w a = _ at e
    rw [e]
    simp
  change P v
  rw [k, ← h a ha, ← k]
  exact ⟨1, by simp⟩
lemma full (B D : FinEt k A) (f : B.Fiber x → D.Fiber x)
    (hf : ∀ g u, perm x D g (f u) = f (perm x B g u)) :
    ∃ φ : D →ₐ[A] B, ∀ u : B.Fiber x, u.comp φ = f u := by
  obtain ⟨φ, h⟩ := EtSite.full (x:=point x)
    (fun s => (cmp x D).symm (f (cmp x B s)))
    (fun g s => congrArg (cmp x D).symm (hf g (cmp x B s)))
  exact ⟨φ, fun u => congrArg (cmp x D) (h ((cmp x B).symm u))⟩
lemma realize {I : Type} [Finite I] (r : Γ x →* Equiv.Perm I) (hc : IsLocallyConstant r) :
    ∃ (B : FinEt k A) (e : B.Fiber x ≃ I), ∀ g u, e (perm x B g u) = r g (e u) := by
  obtain ⟨E, _, _, _, _, e, h⟩ := EtSite.realize (x:=point x) r hc
  let : Algebra k E := Algebra.compHom E (algebraMap k A)
  let : IsScalarTower k A E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let B := FinEt.of k A E
  refine ⟨B, (e.trans (cmp x B)).symm, fun g u => ?_⟩
  change e.symm (g.trSol _) = r g (e.symm ((cmp x B).symm u))
  erw [Equiv.symm_apply_eq, ← h, Equiv.apply_symm_apply]
end Et
section Pairs
public structure Pair where
  σ : Gal(ℂ/ℚ)
  fix : Sol.Conj σ x x
  p : ProPath x x
namespace Pair
variable {x}
public def key (g : Pair x) : GQ × ProPath x x := (galRes g.σ, g.p)
public instance : TopologicalSpace (Pair x) := .induced key inferInstance
lemma inducing : IsInducing (key (x:=x)) := ⟨rfl⟩
lemma continuous_p : Continuous (p (x:=x)) := inducing.continuous.snd
lemma continuous_σ : Continuous (galRes ∘ σ (x:=x)) := inducing.continuous.fst
lemma compact (hx : x.Algebraic) : CompactSpace (Pair x) := by
  let q (a : A) : qbar := ⟨x a, hx a⟩
  have e : range (key (x:=x)) = ⋂ a, {z | z.1 (q a) = q a} := by
    ext ⟨s, p⟩
    obtain ⟨σ, rfl⟩ := galRes_surjective s
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨g, m⟩ a
      rw [← show galRes g.σ = galRes σ from congrArg Prod.fst m]
      exact Subtype.ext ((coe_galRes ..).trans (g.fix a))
    · intro h
      exact ⟨⟨σ, fun a => (coe_galRes σ (q a)).symm.trans (congrArg Subtype.val (h a)), p⟩, rfl⟩
  constructor
  rw [inducing.isCompact_iff, image_univ, e]
  refine (isClosed_iInter fun a => ?_).isCompact
  have lc : IsLocallyConstant (fun s : GQ => s (q a)) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr
      (eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic _))
  exact ((lc.isClopen_fiber _).isClosed.preimage continuous_fst)
public def move (g : Pair x) (B : FinEt k A) : Equiv.Perm (B.Fiber x) :=
  (Sol.conj g.σ g.fix).trans (B.tr g.p)
public def family (hx : x.Algebraic) : Actions x (Pair x) where
  act B g := g.move B
  lc B u := by
    have c := (B.algebraic hx u).continuous_conj σ continuous_σ (fun g => g.fix)
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have j : ∀ᶠ g' in 𝓝 g, Sol.conj g'.σ g'.fix u = Sol.conj g.σ g.fix u :=
      c.tendsto g ((isOpen_discrete {Sol.conj g.σ g.fix u}).mem_nhds rfl)
    filter_upwards [j,
      (continuous_p.tendsto g).eventually ((IsLocallyConstant.iff_eventually_eq _).mp
        (B.lc _ _ (Sol.conj g.σ g.fix u)) g.p)]
      with g' h h'
    change B.tr g'.p (Sol.conj g'.σ g'.fix u) = _
    rw [h]
    exact h'
  natural f g u := FinEt.tr_comp f g.p (Sol.conj g.σ g.fix u)
lemma complete [SmoothCurve k A] [CurveComponents]
    (a : Sol (RingHom.id k) A) (hx : (a.extend ι).Algebraic) : (family hx).Complete := by
  intro B u v h
  obtain ⟨σ, z, c, j⟩ := conjugate_joined (B.point u) (B.point v) h
  have ha := a.conj_extend c.base
  rw [show z = B.point (Sol.conj σ ha u) from Sol.ext (fun b => (c b).symm)] at j
  obtain ⟨p, hp⟩ := (B.exists_tr_iff _ _).mpr j
  exact ⟨⟨σ, ha, p⟩, hp⟩
lemma sigma_eq (g h : Pair x) (e : ∀ B, g.move B = h.move B) : galRes g.σ = galRes h.σ := by
  have := ι.charZero
  let := ι.toAlgebra
  refine AlgEquiv.ext (fun z => Subtype.ext ?_)
  rw [coe_galRes, coe_galRes]
  have hz : IsIntegral k (z:ℂ) :=
    ((mem_algebraicClosure_iff.mp z.property).isIntegral.tower_top)
  let L := IntermediateField.adjoin k ({(z:ℂ)} : Set ℂ)
  have : Module.Finite k L := IntermediateField.adjoin.finiteDimensional hz
  have : Algebra.Etale k L :=
    .mk ((Algebra.FormallyEtale.iff_isSeparable ..).mpr inferInstance)
      (Algebra.FinitePresentation.of_finiteType.mp inferInstance)
  let B : FinEt k A := { carrier := A ⊗[k] L }
  let w : Sol ι (A ⊗[k] L) := x.tensorLift (Sol.equivAlgHom.symm L.val)
  let u : B.Fiber x := ⟨w.toRingHom, fun b => by
    change w (b ⊗ₜ 1) = x b
    simp [w]⟩
  let z' : L := ⟨_, IntermediateField.subset_adjoin k _ rfl⟩
  let r : L →ₐ[k] B := Algebra.TensorProduct.includeRight
  let f : Sol ι B → Sol ι L := fun s => s.comp r
  have fc : Continuous f := (Sol.continuous_iff _).mpr fun _ => Sol.continuous_apply _
  have : Finite (Sol ι L) := Finite.of_equiv (L →ₐ[k] ℂ) Sol.equivAlgHom.symm
  have mv (d : Pair x) : d.move B u (r z') = d.σ z := by
    have j : Joined (B.point (Sol.conj d.σ d.fix u)) (B.point (d.move B u)) :=
      (B.exists_tr_iff ..).mp ⟨d.p, rfl⟩
    have eq := (isPreconnected_range (j.somePath.map fc).continuous).subsingleton
      ⟨0, (j.somePath.map fc).source⟩ ⟨1, (j.somePath.map fc).target⟩
    have : w (r z') = z := by
      change w (1 ⊗ₜ z') = _
      rw [show w = _ from rfl, Sol.tensorLift_tmul, map_one, one_mul]
      rfl
    exact (DFunLike.congr_fun eq.symm z').trans (congrArg d.σ this)
  rw [← mv, ← mv, e]
variable [ProGalois] [SmoothCurve k A]
lemma p_eq (hx : x.Algebraic) (g h : Pair x) (e : ∀ B, g.move B = h.move B) : g.p = h.p := by
  apply ProPath.finite_ext
  intro B v
  obtain ⟨u, rfl⟩ := (Sol.conj g.σ g.fix).surjective v
  change g.move B u = _
  rw [e, (show Sol.conj g.σ g.fix u = Sol.conj h.σ h.fix u from
    (Sol.Conj.of_galRes_eq (B.algebraic hx _) (.conj h.σ h.fix u) (sigma_eq g h e)).conj_eq)]
  rfl
public def mul (g h : Pair x) : Pair x :=
  ⟨g.σ*h.σ, h.fix.trans g.fix, (ProPath.gal g.σ g.fix g.fix h.p).trans g.p⟩
lemma move_mul (g h : Pair x) (B) : (g.mul h).move B = g.move B * h.move B := by
  ext1 u
  change B.tr ((ProPath.gal g.σ g.fix g.fix h.p).trans g.p)
      (Sol.conj g.σ g.fix (Sol.conj h.σ h.fix u)) =
    B.tr g.p (Sol.conj g.σ g.fix (B.tr h.p _))
  rw [B.tr_trans, (ProPath.galRel ..).tr_conj]
end Pair
variable [ConnectedSpace (PrimeSpectrum A)] {x}
public def Match (g : Pair x) (γ : Γ x) : Prop := ∀ B, g.move B = perm x B γ
lemma Pair.exists_match (hx : x.Algebraic) (g : Pair x) : ∃ γ, Match g γ := by
  obtain ⟨γ, e⟩ := (et x).exists_match (et_complete x) (Pair.family hx) g
  exact ⟨γ, fun B => (e B).symm⟩
variable [SmoothCurve k A] [CurveComponents] [NumberField k]
  (a : Sol (RingHom.id k) A)
lemma exists_match (γ : Γ (a.extend ι)) : ∃ g, Match g γ := by
  have hx := a.algebraic_extend ι
  have := Pair.compact hx
  exact (Pair.family hx).exists_match (Pair.complete a hx) (et _) γ
variable [ProGalois]
lemma descend_pair {H : Type} [Group H]
    (f : Pair (a.extend ι) → H) (c : IsLocallyConstant f)
    (mul : ∀ g h, f (g.mul h) = f g * f h)
    (ext : ∀ g h, galRes g.σ = galRes h.σ → g.p = h.p → f g = f h) :
    ∃ r : Γ (a.extend ι) →* H, IsLocallyConstant r ∧ ∀ g γ, Match g γ → f g = r γ := by
  have hx := a.algebraic_extend ι
  have := Pair.compact hx
  choose p hp using exists_match (ι:=ι) a
  have eq g γ (m : Match g γ) : f g = f (p γ) :=
    have e B := (m B).trans (hp γ B).symm
    ext _ _ (Pair.sigma_eq _ _ e) (Pair.p_eq hx _ _ e)
  refine ⟨MonoidHom.mk' (f ∘ p) ?_, ?_, eq⟩
  · intro γ δ
    simp only [comp_apply]
    rw [← mul, eq ((p γ).mul (p δ)) (γ*δ) (by intro B; rw [Pair.move_mul, hp γ B, hp δ B, map_mul])]
  · change IsLocallyConstant (f ∘ p)
    have cl : IsClosed {z : Pair (a.extend ι) × Γ (a.extend ι) | Match z.1 z.2} := by
      simp only [Match, Equiv.ext_iff, ofPred_forall]
      refine isClosed_iInter fun B => isClosed_iInter fun u => isClosed_eq ?_ ?_
      · exact ((Pair.family hx).lc B u).continuous.comp continuous_fst
      · exact ((lc_perm _ B).comp (fun e => e u)).continuous.comp continuous_snd
    intro s
    rw [← isClosed_compl_iff, ← preimage_compl]
    have e : (f ∘ p) ⁻¹' sᶜ = Prod.snd '' ({z | Match z.1 z.2} ∩ Prod.fst ⁻¹' (f ⁻¹' sᶜ)) :=
      Subset.antisymm (fun γ h => ⟨(p γ, γ), ⟨hp γ, h⟩, rfl⟩) (by
        rintro _ ⟨⟨g, γ⟩, ⟨m, n⟩, rfl⟩
        change f (p γ) ∈ sᶜ
        rw [← eq g γ m]
        exact n)
    rw [e]
    have k : IsClosed (f ⁻¹' sᶜ) := (c s).isClosed_compl
    exact ((cl.inter (k.preimage continuous_fst)).isCompact.image continuous_snd).isClosed
end Pairs
lemma perm_as_tr [CurveComponents] [IsAlgClosed k] [SmoothCurve k A]
    [ConnectedSpace (PrimeSpectrum A)] (γ : Γ x) :
    ∃ p : ProPath x x, ∀ B, perm x B γ = B.tr p := by
  obtain ⟨p, h⟩ := ProPath.exists_tr_of_natural (x:=x) (y:=x)
    (fun B => perm x B γ) (fun _ _ f u => (et x).natural f γ u)
  exact ⟨p, fun B => Equiv.ext (fun u => (h B u).symm)⟩
end OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Kummer.Numerical ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential
open Kummer Groups Arith IntermediateField Matrix Complex Set
section Finite
variable {ι : Type} [Fintype ι] [DecidableEq ι] {x : Option ι → ℂ}
private def entries (i : ι) (g : GL (Rows ι) ℂ) (j : Option ι) : ℂ :=
  j.elim (g.val ⟨i, 0⟩ ⟨i, 0⟩) (fun k => g.val ⟨k, 0⟩ ⟨k, 1⟩)
private theorem entries_point (i : ι) (a : ℂˣ) (b : ι → ℂ) (j : Option ι) :
    entries i (point a b) j = j.elim a.val b := by
  simp [entries]
private theorem entries_image (i : ι) :
    zClosure (entries i '' (group ι : Set (GL (Rows ι) ℂ))) = univ := by
  have h : ∀ _ : Option ι, Set.Infinite ({0}ᶜ : Set ℂ) := fun _ => (finite_singleton _).infinite_compl
  refine eq_univ_of_univ_subset ?_
  rw [← zClosure_pi_grid h]
  apply zClosure_mono
  intro y hy
  refine ⟨point (Units.mk0 (y none) (hy none)) (y ∘ some), point_mem .., funext fun j => ?_⟩
  rw [entries_point]
  cases j <;> rfl
variable [Nonempty ι]
private theorem finite_core (h : Obstruction)
    (ht : x none = tatePeriod) (hm : ∀ i, x i ∈ logSpace)
    (hi : LinearIndependent ℚ x) (σ : Scale) :
    AlgebraicIndependent σ.S (σ.ι ∘ x) ∧
    (BasicExclusion → ∀ β : qbar, β ≠ 0 →
      Transcendental ↥(σ.S.adjoinSet (range (σ.ι ∘ x))) (σ.ι (exp β))) := by
  let i : ι := Classical.ofNonempty
  have hl : (fun k : Option ι => k.elim tatePeriod (x ∘ some)) = x :=
    funext (by rintro (_ | _); exact ht.symm; rfl)
  have ho := h ι (x ∘ some) (fun k => hm _) (hl.symm ▸ hi) σ σ.S le_rfl
  let g := point tatePeriodUnit (x ∘ some)
  have he : entries i g = x := (funext (entries_point i tatePeriodUnit (x ∘ some))).trans hl
  constructor
  · have he' : entries i (GeneralLinearGroup.map σ.ι.toRingHom g) = σ.ι ∘ x := by
      rw [← he]
      exact funext (by rintro (_ | _) <;> rfl)
    have hr : Regular (entries i) := regular_pi (by
      rintro (_ | k)
      · simp only [entries, Option.elim_none]
        exact (regular_apply (⟨i, 0⟩ : Rows ι)).comp ((regular_apply (⟨i, 0⟩ : Rows ι)).comp (regular_units_val (Y := Matrix (Rows ι) (Rows ι) ℂ)))
      · simp only [entries, Option.elim_some]
        exact (regular_apply (⟨k, 1⟩ : Rows ι)).comp ((regular_apply (⟨k, 0⟩ : Rows ι)).comp (regular_units_val (Y := Matrix (Rows ι) (Rows ι) ℂ))))
    have heq : EquivariantOver σ.S (entries i) := by
      intro τ _ g'
      exact funext (by rintro (_ | _) <;> rfl)
    rw [ai_iff_zClosureOver, ← he']
    exact (hr.zClosureOver_eq_image heq ho.generic).trans (entries_image i)
  · intro hexc β hβ halg
    have hmle : σ.S.adjoinSet (range (σ.ι ∘ x)) ≤ σ.S ⊔ (matrixField qbar g).map σ.ι := by
      rw [adjoinSet_eq]
      refine sup_le_sup_left (adjoin_le_iff.mpr ?_) _
      rintro _ ⟨k, rfl⟩
      refine ⟨x k, ?_, rfl⟩
      rw [← he]
      cases k with
      | none => exact matrixField_mem qbar g ⟨i, 0⟩ ⟨i, 0⟩
      | some k => exact matrixField_mem qbar g ⟨k, 0⟩ ⟨k, 1⟩
    obtain ⟨a, ha, χ, hc, _, he⟩ := ho.obstruction β (halg.mono_base hmle)
    obtain ⟨m, hm⟩ := char_eq χ hc
    rw [hm] at he
    apply hexc σ (a*β) (mul_ne_zero (by exact_mod_cast ha.ne') hβ) m
    simpa [exp_nat_mul] using he
end Finite
private theorem full_core (h : Obstruction)
    {ι : Type} [Nonempty ι] {x : Option ι → ℂ}
    (ht : x none = tatePeriod) (hi : LinearIndependent ℚ x)
    (hs : Submodule.span ℚ (range x) = logSpace) (σ : Scale) :
    AlgebraicIndependent σ.S (σ.ι ∘ x) ∧
    (BasicExclusion → ∀ β : qbar, β ≠ 0 →
      Transcendental ↥(σ.S ⊔ logField.map σ.ι) (σ.ι (exp β))) := by
  classical
  let y := σ.ι ∘ x
  have hm (i) : x i ∈ logSpace :=
    hs ▸ Submodule.subset_span (mem_range_self _)
  have fin (t : Set (Option ι)) (hf : t.Finite) :
      AlgebraicIndependent σ.S (y ∘ (Subtype.val : t → _)) ∧
      (BasicExclusion → ∀ β : qbar, β ≠ 0 →
        Transcendental ↥(σ.S.adjoinSet (y '' t)) (σ.ι (exp β))) := by
    let a : ι := Classical.ofNonempty
    let s := insert a (some ⁻¹' t)
    let : Fintype s :=
      ((hf.preimage (Option.some_injective _).injOn).insert a).fintype
    have : Nonempty s := ⟨a, mem_insert _ _⟩
    let g : Option s → Option ι := Option.map Subtype.val
    have hg : t ⊆ range g := by
      rintro (_ | i) hi'
      · exact ⟨none, rfl⟩
      · exact ⟨some ⟨i, mem_insert_of_mem _ hi'⟩, rfl⟩
    obtain ⟨hi', he⟩ := finite_core h (x := x ∘ g) ht (fun i => hm _)
      (hi.comp g (Option.map_injective Subtype.val_injective)) σ
    constructor
    · choose f hf using fun i : t => hg i.prop
      have eq : g ∘ f = Subtype.val := funext hf
      rw [← eq]
      exact hi'.comp f (Function.Injective.of_comp (f := g)
        (eq.symm ▸ Subtype.val_injective))
    · intro be β hβ halg
      refine he be β hβ (halg.mono_base (adjoinSet_mono le_rfl ?_))
      change y '' t ⊆ range (y ∘ g)
      exact (range_comp y g).symm ▸ image_mono hg
  refine ⟨algebraicIndependent_of_finite_type (fun t hf => (fin t hf).1), ?_⟩
  rw [logField_eq_adjoin hs, adjoin_map, ← adjoinSet_eq, ← range_comp]
  intro be β hβ halg
  obtain ⟨t, ht'⟩ := mem_acl_adjoinSet_range.mp (mem_acl.mpr halg)
  exact (fin t t.finite_toSet).2 be β hβ (mem_acl.mp ht')
theorem LogAIScaled.assemblyStep.{u} : Obstruction → LogAIScaled.{u} := by
  intro h ι ℓ hm hi σ
  obtain ⟨_, _, x, ht, hi', hs⟩ := exists_logBasis
  let g := σ.ι.toLinearMap.restrictScalars ℚ
  exact ((full_core h ht hi' hs σ).1.of_linearIndependent
    (hi.map' g (LinearMap.ker_eq_bot.mpr σ.ι.injective)) (by
      intro i
      change g (ℓ i) ∈ Submodule.span ℚ (range (g ∘ x))
      rw [range_comp, ← Submodule.map_span, hs]
      exact ⟨_, hm i, rfl⟩))
theorem ExpOverLogScaled.assemblyStep :
    Obstruction → BasicExclusion → ExpOverLogScaled := by
  intro h be β hβ σ
  obtain ⟨_, _, _, ht, hi, hs⟩ := exists_logBasis
  exact (full_core h ht hi hs σ).2 be β hβ
end OAI.NumberTheory.Transcendence.Exponential
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RSys.Subquotient ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups.RSys
open Matrix
open scoped Kronecker
open Function (Injective Surjective Bijective Exact)
variable {K L : IntermediateField ℚ ℂ} {I J : Type*}
variable {n m l p : Type}
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable [DecidableEq l] [Fintype l] [DecidableEq p] [Fintype p]
variable (X : RSys K I n) (Y : RSys K I m) (Z : RSys K I l) (W : RSys K I p)
variable {X Y Z W}
lemma exists_roof_of_epi_mono {f : Matrix l n ℂ} {g : Matrix l m ℂ}
    (hf : X.IsHom Z f) (hs : Surjective f.mulVec)
    (hg : Y.IsHom Z g) (hi : Injective g.mulVec) :
    ∃ (u : FI) (V : RSys K I u) (i : Matrix n u ℂ) (q : Matrix m u ℂ),
      V.IsHom X i ∧ Injective i.mulVec ∧ V.IsHom Y q ∧ Surjective q.mulVec ∧
        f * i = g * q ∧ i.mulVecLin.range = g.mulVecLin.range.comap f.mulVecLin := by
  obtain ⟨u, V, i, hiV, hii, he⟩ := (hg.range.comap hf).exists_mono
  have hr : (f * i).mulVecLin.range = g.mulVecLin.range := by
    rw [mat_range_mul, he, Submodule.map_comap_eq_of_surjective (f := f.mulVecLin) hs]
  obtain ⟨q, hq, heq⟩ := hg.lift hi (hf.comp hiV) hr.le
  refine ⟨u, V, i, q, hiV, hii, hq, ?_, heq.symm, he⟩
  rw [← heq] at hr
  intro v
  obtain ⟨w, hw⟩ := hr.ge (show g *ᵥ v ∈ g.mulVecLin.range from ⟨v, rfl⟩)
  exact ⟨w, hi ((mulVec_mulVec ..).trans hw)⟩
namespace Subquotient
lemma of_epi_mono {f : Matrix l n ℂ} {g : Matrix l m ℂ}
    (hf : X.IsHom Z f) (hs : Surjective f.mulVec)
    (hg : Y.IsHom Z g) (hi : Injective g.mulVec) :
    Y.Subquotient X := by
  obtain ⟨_, _, _, _, hi, hi', hq, hq', _⟩ := exists_roof_of_epi_mono hf hs hg hi
  exact .of_mono_epi hi hi' hq hq'
lemma trans (h : X.Subquotient Y) (h' : Y.Subquotient Z) :
    X.Subquotient Z := by
  obtain ⟨_, _, _, _, hi, hi', hq, hq'⟩ := h
  obtain ⟨_, _, _, _, hj, hj', hr, hr'⟩ := h'
  obtain ⟨_, _, _, _, ha, ha', hb, hb'⟩ := of_epi_mono hr hr' hi hi'
  exact .of_mono_epi (hj.comp ha) (minj_mul hj' ha') (hq.comp hb) (msurj_mul hq' hb')
lemma sum (h : X.Subquotient Y) (h' : Z.Subquotient W) :
    (X.sum Z).Subquotient (Y.sum W) := by
  obtain ⟨_, _, _, _, hi, hi', hq, hq'⟩ := h
  obtain ⟨_, _, _, _, hj, hj', hr, hr'⟩ := h'
  exact .of_mono_epi (hi.sum hj) (minj_sum hi' hj')
    (hq.sum hr) (msurj_sum hq' hr')
lemma tens (h : X.Subquotient Y) (h' : Z.Subquotient W) :
    (X.tens Z).Subquotient (Y.tens W) := by
  obtain ⟨_, _, _, _, hi, hi', hq, hq'⟩ := h
  obtain ⟨_, _, _, _, hj, hj', hr, hr'⟩ := h'
  exact .of_mono_epi (hi.tens hj) (minj_kronecker hi' hj')
    (hq.tens hr) (msurj_kronecker hq' hr')
lemma dual (h : X.Subquotient Y) :
    X.dual.Subquotient Y.dual := by
  obtain ⟨_, _, _, _, hi, hi', hq, hq'⟩ := h
  exact .of_epi_mono hi.dual (msurj_transpose.mpr hi') hq.dual (minj_transpose.mpr hq')
lemma eval (h : X.Subquotient Y) (e : TensorExpr) :
    (X.eval e).Subquotient (Y.eval e) := by
  induction e with
  | x => exact h
  | one => exact .refl _
  | plus _ _ ih jh => exact ih.sum jh
  | tens _ _ ih jh => exact ih.tens jh
  | dual _ ih => exact ih.dual
end Subquotient
lemma subquotient_dual_iff : X.dual.Subquotient Y.dual ↔ X.Subquotient Y :=
  ⟨fun h => h.dual, fun h => h.dual⟩
lemma subquotient_iff_epi_mono :
    X.Subquotient Y ↔
      ∃ (u : FI) (V : RSys K I u) (f : Matrix u m ℂ) (g : Matrix u n ℂ),
        Y.IsHom V f ∧ Surjective f.mulVec ∧ X.IsHom V g ∧ Injective g.mulVec := by
  constructor
  · intro h
    obtain ⟨u, V, i, q, hi, hi', hq, hq'⟩ := h.dual
    exact ⟨u, V.dual, iᵀ, qᵀ, hi.dual, msurj_transpose.mpr hi', hq.dual,
      minj_transpose.mpr hq'⟩
  · rintro ⟨_, _, _, _, hf, hf', hg, hg'⟩
    exact .of_epi_mono hf hf' hg hg'
lemma isomorphic_reindex (X : RSys K I n) (e : n ≃ m) :
    X.Isomorphic (X.reindex e) :=
  (X.isHom_reindex e).isomorphic (mbij_basisMap e)
lemma Isomorphic.subquotient_iff (h : X.Isomorphic Y) (h' : Z.Isomorphic W) :
    X.Subquotient Z ↔ Y.Subquotient W :=
  ⟨fun hx => (h.symm.subquotient.trans hx).trans h'.subquotient,
    fun hy => (h.subquotient.trans hy).trans h'.symm.subquotient⟩
lemma subquotient_reindex_iff (e : n ≃ l) (d : m ≃ p) :
    (X.reindex e).Subquotient (Y.reindex d) ↔ X.Subquotient Y :=
  ((X.isomorphic_reindex e).subquotient_iff (Y.isomorphic_reindex d)).symm
lemma subquotient_iff_relation :
    X.Subquotient Y ↔
      ∃ S, (Y.sum X).IsSub S ∧
        (SetLike.coe S).InjOn (matFst m n ℂ).mulVec ∧
        S.map (matSnd m n ℂ).mulVecLin = ⊤ := by
  constructor
  · rintro ⟨_, _, i, q, hi, hi', hq, hq'⟩
    refine ⟨_, (hi.fromRows hq).range, ?_, ?_⟩
    · rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ he
      rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec,
        matFst_mul_rows] at he
      rw [hi' he]
    · rw [← mat_range_mul, matSnd_mul_rows, mat_range_eq_top]
      exact hq'
  · rintro ⟨S, h, h₁, h₂⟩
    obtain ⟨_, _, i, hi, hi', rfl⟩ := h.exists_mono
    rw [← mat_range_mul, mat_range_eq_top] at h₂
    refine .of_mono_epi ((Y.isHom_matFst X).comp hi) ?_ ((Y.isHom_matSnd X).comp hi) h₂
    intro v w he
    rw [← mulVec_mulVec, ← mulVec_mulVec] at he
    exact hi' (h₁ ⟨v, rfl⟩ ⟨w, rfl⟩ he)
namespace Subquotient
variable {U : RSys L J n} {V : RSys L J m}
lemma transfer (h : U.Subquotient V)
    (h' : ∀ S, (V.sum U).IsSub S → (Y.sum X).IsSub S) :
    X.Subquotient Y := by
  obtain ⟨S, hS, h₁, h₂⟩ := subquotient_iff_relation.mp h
  exact subquotient_iff_relation.mpr ⟨S, h' S hS, h₁, h₂⟩
lemma of_gen (h : U.Subquotient V)
    (h' : ∀ i, ∃ j, X.gen i = U.gen j ∧ Y.gen i = V.gen j) :
    X.Subquotient Y := by
  refine h.transfer fun S hS => hS.of_gen fun i => ?_
  obtain ⟨j, hx, hy⟩ := h' i
  exact ⟨j, by rw [sum_gen, sum_gen, hx, hy]⟩
lemma of_reads (h : U.Subquotient V)
    {r : Gen K I → J} (hX : Reads r U X) (hY : Reads r V Y) :
    X.Subquotient Y :=
  h.transfer fun _ hS => hS.of_reads (hY.sum hX)
end Subquotient
lemma exists_homs_iff {i : Matrix m l ℂ} {q : Matrix n l ℂ}
    (hi : Injective (fromRows i q).mulVec) :
    (∃ Z : RSys K I l, Z.IsHom Y i ∧ Z.IsHom X q) ↔
      IsRationalPoint ℚ i ∧ IsRationalPoint ℚ q ∧
        (Y.sum X).IsSub (fromRows i q).mulVecLin.range := by
  constructor
  · rintro ⟨_, hi, hq⟩
    exact ⟨hi.rat, hq.rat, (hi.fromRows hq).range⟩
  · rintro ⟨ri, rq, h⟩
    obtain ⟨Z, hZ⟩ := h.exists_domain (ri.fromRows rq) hi
    exact ⟨Z, isHom_fromRows_iff.mp hZ⟩
lemma transfer_roof {i : Matrix m l ℂ} {q : Matrix n l ℂ}
    {U : RSys L J n} {V : RSys L J m} {R : RSys L J l}
    (hi : R.IsHom V i) (hi' : Injective i.mulVec) (hq : R.IsHom U q)
    (h : ∀ S, (V.sum U).IsSub S → (Y.sum X).IsSub S) :
    ∃ Z : RSys K I l, Z.IsHom Y i ∧ Z.IsHom X q := by
  have hm : Injective (fromRows i q).mulVec :=
    minj_of_mul (A := matFst m n ℂ) (by rwa [matFst_mul_rows])
  exact (exists_homs_iff hm).mpr ⟨hi.rat, hq.rat, h _ (hi.fromRows hq).range⟩
lemma isHom_iff_graph {f : Matrix m n ℂ} :
    X.IsHom Y f ↔ (X.sum Y).IsSub (fromRows (1 : Matrix n n ℂ) f).mulVecLin.range := by
  refine ⟨fun h => (X.isHom_id.fromRows h).range, fun h => ?_⟩
  obtain ⟨_, R, i, hi, _, he⟩ := h.exists_mono
  let g := matFst n m ℂ * i
  have hg : R.IsHom X g := (X.isHom_matFst Y).comp hi
  have hs : Surjective g.mulVec := by
    dsimp only [g]
    rw [← mat_range_eq_top, mat_range_mul, he,
      ← mat_range_mul, matFst_mul_rows, mat_range_eq_top]
    exact msurj_one
  have hf : f * g = matSnd n m ℂ * i := by
    dsimp only [g]
    obtain ⟨j, rfl⟩ := mat_range_lift he.le
    rw [← Matrix.mul_assoc (matFst n m ℂ), ← Matrix.mul_assoc (matSnd n m ℂ),
      matFst_mul_rows, matSnd_mul_rows, Matrix.one_mul]
  apply hg.cancel_right hs
  rw [hf]
  exact (X.isHom_matSnd Y).comp hi
end OAI.NumberTheory.Transcendence.Groups.RSys
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Lift.Config ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift
open Probe Drive PolyAction Layout
open Matrix
public structure Config where
  B : Board
  valid : B.Valid
  large : Real.exp 1000 ≤ B.b
  s : Seed B
  κ : (ZMod B.n)ˣ
  activates : s.Activates κ
  pad : B.Pad
  refPad : B.Reference pad
  saves : s.Saves pad
  A : ℕ
  Aeq : A = B.b ^ 5000
  A2 : 2 ≤ A
  cost : ℕ
  cost_le : cost ≤ B.b
  deck : Deck s.F s.ι B.n
  works : deck.Works s.V False 1 cost A
  degree : ℕ
  degree_eq : degree = B.n ^ Fintype.card B.W * B.b ^ 50000
namespace Config
variable (P : Config)
lemma Apos : 0 < P.A := Nat.zero_lt_of_lt P.A2
public def pages : ℕ := P.B.n ^ Fintype.card P.B.W
public instance : NeZero P.pages := ⟨pow_ne_zero _ (NeZero.ne _)⟩
public abbrev V := Mon P.s.ι P.s.d
public abbrev Key := (i : P.B.Island) × P.B.Slot × P.B.I i
public abbrev T := P.Key × P.V
public abbrev Pad := P.B.M → ZMod P.B.n
public abbrev L : Layout where
  n := P.B.n
  V := P.V
  T := P.T
  Row := P.B.Row
  Col := P.B.Col
  Pad := P.Pad
  d := P.degree
  m := P.pages
public abbrev Zn := ZMod P.B.n
public abbrev H := P.deck.H
public abbrev Spine (m : ℕ) := P.H × Fin m
public abbrev Aux := P.L.book.Lower × P.L.XY
public abbrev State (m : ℕ) := P.L.State (P.Spine m)
public abbrev Shell (m : ℕ) := P.L.Shell (P.Spine m)
public abbrev Model := P.L.Model P.B.Label
public abbrev Labels (m : ℕ) := P.B.Sig × P.Aux × P.Spine m
public def relabel (m : ℕ) : P.Model × P.Shell m ≃ P.Labels m where
  toFun := fun ((j,s),(xy,h)) => (s ∘ Prod.swap,(j,xy),h)
  invFun := fun (s,(j,xy),h) => ((j,s ∘ Prod.swap),(xy,h))
  left_inv _ := rfl
  right_inv _ := rfl
public def wt {m} (t : P.State m) := P.L.book.weight t.1.1
public def wtMax := Fintype.card P.L.Cell * P.pages
lemma wt_le {m} (t : P.State m) : P.wt t ≤ P.wtMax := by
  rw [wt, Book.weight]
  split_ifs
  · exact P.L.book.wt_le _
  · exact Nat.zero_le _
public def dust := ((P.B.b : ℝ) ^ 30000)⁻¹
public def rate := (P.A : ℝ)⁻¹
lemma dust_pos : 0 < P.dust := by
  have := NeZero.pos P.B.b
  unfold dust; positivity
lemma rate_pos : 0 < P.rate := by
  have := P.Apos
  unfold rate; positivity
public def window := min P.B.n ⌈Real.exp ((P.B.b : ℝ) ^ 20)⌉₊
section Carrier
public abbrev Gal := GK P.s.F
public def C : GL P.V ℂ :=
  AGL.sym P.s.d (AGL.linear P.s.V.P)
lemma C_val : P.C.val = affMat P.s.d P.s.V.P.val 0 := rfl
public def gale : P.Gal →* GL P.V P.Zn :=
  (AGL.sym P.s.d).comp (AGL.linear.comp (P.s.V.galMod P.B.n))
lemma gale_inv_val (σ : P.Gal) :
    (P.gale σ)⁻¹.val = affMat P.s.d (P.s.V.galMod P.B.n σ)⁻¹.val 0 := by
  unfold gale
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_inv, ← map_inv]
  rfl
public def e : P.V → ℤ := evalVec P.s.d 0
public def w : P.V → ℤ := evalVec P.s.d P.s.x
lemma w_mod :
    (Int.castRingHom P.Zn) ∘ P.w = evalVec P.s.d (fun i => (P.s.x i : P.Zn)) :=
  funext fun _ => map_evalVec (Int.castRingHom P.Zn) _ _
lemma linear_e {R : Type*} [CommRing R] (g : GL P.s.ι R) :
    (AGL.sym P.s.d (AGL.linear g)).val *ᵥ (Int.castRingHom R ∘ P.e) = Int.castRingHom R ∘ P.e := by
  have h : (Int.castRingHom R ∘ P.e) = evalVec P.s.d 0 := by
    ext j
    rw [Function.comp_apply, e, map_evalVec]
    simp; rfl
  rw [h, AGL.sym_mulVec_evalVec]
  simp [AGL.act]
public def signed {α : Type*} [Neg α] (b : Bool) (x : α) :=
  if b then -x else x
@[simp] lemma signed_false {α : Type*} [Neg α] (x : α) : signed false x = x := rfl
@[simp] lemma signed_true {α : Type*} [Neg α] (x : α) : signed true x = -x := rfl
public def pulse (b : Bool) : Cube P.s.ι P.A :=
  ⟨signed b P.s.x, fun i => by
    have ha : P.B.b ≤ P.A :=
      (show ∀ x k : ℕ, k ≠ 0 → P.A = x ^ k → x ≤ P.A from
        fun x k hk h => (Nat.le_self_pow hk x).trans h.ge) _ 5000 (by decide) P.Aeq
    cases b <;> simpa using (P.s.x_le i).trans ha⟩
public def move (b : Bool) : GL P.V ℤ :=
  AGL.sym P.s.d (AGL.shift (P.pulse b).1)
lemma move_true : P.move true = (P.move false)⁻¹ := by
  simp [move, pulse, AGL.shift_neg]
lemma move_e : (P.move false).val *ᵥ P.e = P.w := by
  simp [move, pulse, e, AGL.sym_mulVec_evalVec, AGL.act, w]
public def jump (m : ℕ) (b : Bool) : Equiv.Perm (P.Spine m) :=
  Equiv.prodCongr (P.deck.move (P.pulse b).1) (.refl _)
lemma jump_true (m : ℕ) : P.jump m true = (P.jump m false)⁻¹ := by
  have hz : P.deck.move 0 = 1 :=
    mul_left_cancel (by rw [← P.works.move_add 0 0, add_zero, mul_one])
  have hn : P.deck.move (-P.s.x) = (P.deck.move P.s.x)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← P.works.move_add, neg_add_cancel, hz])
  simp only [jump, pulse, signed_true, signed_false, hn]
  rfl
public def frame (h : P.H) := AGL.sym P.s.d (P.deck.frame h)
public def tile (h : P.H) := AGL.sym P.s.d (P.deck.tile P.A h)
lemma frame_gal (σ : P.Gal) (h : P.H) :
    P.frame (P.deck.gal σ h) = P.gale σ * P.frame h := by
  rw [frame, P.works.frame_gal, _root_.map_mul]
  rfl
lemma frame_move (b : Bool) (h : P.H) :
    P.frame (P.deck.move (P.pulse b).1 h) =
      GeneralLinearGroup.map (Int.castRingHom P.Zn) (P.move b) * P.frame h := by
  rw [frame, P.works.frame_move, _root_.map_mul, move, AGL.map_sym, AGL.map_shift]
  rfl
public def baseChart : P.L.Chart P.H where
  tile := P.tile
  F := P.frame
  q := fun _ => P.window
  positive := fun _ => lt_min (NeZero.pos _) (by positivity)
  upper := fun _ => min_le_left ..
public def chart (m : ℕ) (σ : P.Gal) : P.L.Chart (P.Spine m) where
  tile j := P.tile (P.deck.gal σ j.1)
  F j := P.frame (P.deck.gal σ j.1)
  q := P.baseChart.q
  positive := P.baseChart.positive
  upper := P.baseChart.upper
public def F (m : ℕ) (σ : P.Gal) := (P.chart m σ).F
variable (σ : P.Gal) {m : ℕ} (j : P.Spine m)
lemma F_eq :
    P.F m σ j = P.gale σ * P.frame j.1 := P.frame_gal ..
lemma F_one :
    P.F m 1 j = P.frame j.1 := by simp [F_eq]
lemma F_jump (b : Bool) :
    (P.F m 1 (P.jump m b j)).val = (Matrix.map (P.move b).val (Int.castRingHom P.Zn)) * (P.F m 1 j).val := by
  rw [F_one, F_one]
  change (P.frame (P.deck.move _ j.1)).val = _
  rw [frame_move]
  rfl
lemma chart_center :
    (P.chart m σ).center j =
      AGL.sym P.s.d (P.deck.center P.A (P.deck.gal σ j.1)) := by
  simp only [chart, Chart.center, tile, frame, Deck.center, _root_.map_mul, map_inv, AGL.map_sym]
end Carrier
end Config
end OAI.NumberTheory.Transcendence.Exponential.Lift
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
theorem CrossingImpliesPatch.assemblyStep : CrossingImpliesPatch := by
  classical
  intro cross K
  let M := 12000*K + 3
  refine ⟨M, by omega, fun L H _ _ => ?_⟩
  filter_upwards [Polygon.straighten cross (4*K) K (L+H), eventually_ge_atTop 1,
    eventually_exp (2*M) 2 1 (by decide)] with w straighten hw grow
  intro V _ hK G r hr s hs leg hinj _
  have hsK := leg_bound hK hinj
  have hm : 12000*K*w+w+2 ≤ M*w := by
    unfold M
    rw [add_mul]
    omega
  obtain ⟨P,hp,pe⟩ := initial hK G r hr leg hinj
  obtain ⟨J,_,u,hc,hu,eq⟩ := (straighten s hs hsK P hp).exact_expansion hp hs hsK hm
  let σ := (Fintype.equivFin J).symm
  refine ⟨_, fun i => (u (σ i)).masked w, hc.trans ?_, fun i => (hu _).masked w, fun x => ?_⟩
  · rw [Nat.div_one, mul_assoc] at grow
    calc
      _ ≤ 2^w + 2^w := by omega
      _ = 2^(w+1) := by rw [pow_succ, mul_two]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  · simp only [Expands]
    conv => lhs; rw [← mask_id w r leg hr]
    simp only [Piece.masked, Piece.eval, partition_mask]
    by_cases hx : Legal w x
    · simp only [if_pos hx]
      obtain ⟨y,rfl⟩ := to_bdy w x hx
      rw [← pe, eq]
      exact (σ.sum_comp (fun i => (u i).term y)).symm
    · simp [hx]
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Braid.Product ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid
open Shape MatrixApprox
open scoped Classical
public structure Program (P : Shape) (s n : ℕ) where
  I : Type
  M : Type
  Z : Type
  K : Type
  A : Type
  B : Type
  [finI : Fintype I]
  [finM : Fintype M]
  [finZ : Fintype Z]
  [finA : Fintype A]
  [finB : Fintype B]
  [neI : Nonempty I]
  [neM : Nonempty M]
  [neZ : Nonempty Z]
  [neA : Nonempty A]
  [neB : Nonempty B]
  slot : M → K
  mask : Mask n I K
  dim : logCard P.Msg = logCard (I × M × Z)
  label : logCard I ≤ P.N * (1 + eps s)
  work : logCard M ≤ P.N / (s : ℝ)^30
  valid : mask.Valid s (logCard P.A) P.N
  portA : logCard A ≤ √P.N / (s : ℝ)^30
  portB : logCard B ≤ √P.N / (s : ℝ)^30
variable {P : Shape} {s n : ℕ} {g : Scene}
namespace Program
public noncomputable instance _inst_ddcc_finI_1 : {P : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape} → {s n : ℕ} → (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Program P s n) → Fintype.{0} self.I := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Program.finI
public noncomputable instance _inst_ddcc_finM_2 : {P : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape} → {s n : ℕ} → (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Program P s n) → Fintype.{0} self.M := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Program.finM
public noncomputable instance _inst_ddcc_finZ_3 : {P : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape} → {s n : ℕ} → (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Program P s n) → Fintype.{0} self.Z := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Program.finZ
public noncomputable instance _inst_ddcc_finA_4 : {P : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape} → {s n : ℕ} → (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Program P s n) → Fintype.{0} self.A := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Program.finA
public noncomputable instance _inst_ddcc_finB_5 : {P : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape} → {s n : ℕ} → (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Program P s n) → Fintype.{0} self.B := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Program.finB
public noncomputable instance _inst_ddcc_neI_6 : ∀ {P : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape} {s n : ℕ} (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Program P s n), Nonempty.{1} self.I := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Program.neI
public noncomputable instance _inst_ddcc_neM_7 : ∀ {P : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape} {s n : ℕ} (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Program P s n), Nonempty.{1} self.M := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Program.neM
public noncomputable instance _inst_ddcc_neZ_8 : ∀ {P : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape} {s n : ℕ} (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Program P s n), Nonempty.{1} self.Z := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Program.neZ
public noncomputable instance _inst_ddcc_neA_9 : ∀ {P : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape} {s n : ℕ} (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Program P s n), Nonempty.{1} self.A := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Program.neA
public noncomputable instance _inst_ddcc_neB_10 : ∀ {P : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape} {s n : ℕ} (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Program P s n), Nonempty.{1} self.B := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Program.neB
variable (D : Program P s n)
public abbrev Row := D.M × D.Z
public abbrev State := D.I × D.Row
public abbrev Path := D.State × D.Row × D.Row × D.B × D.A
namespace Path
variable {D} (p : D.Path)
public def start : D.State := p.1
public def i : D.I := p.1.1
public def m₀ : D.M := p.1.2.1
public def z₀ : D.Z := p.1.2.2
public def m₁ : D.M := p.2.1.1
public def z₁ : D.Z := p.2.1.2
public def m₂ : D.M := p.2.2.1.1
public def z₂ : D.Z := p.2.2.1.2
public def b : D.B := p.2.2.2.1
public def a : D.A := p.2.2.2.2
end Path
public abbrev Front := Digs n D.mask.e × Digs n D.mask.f
public abbrev Back := D.mask.C × Digs n D.mask.e
public inductive Key where
  | enter : D.State → P.Msg → Key
  | exit : P.Msg → D.State → Key
  | front : D.A → P.X → D.Front → D.M → D.M → Key
  | back : D.B → P.Y → D.Back → D.M → D.M → Key
  | spineA : D.A → D.Z → D.Z → Key
  | spineB : D.B → D.Z → D.Z → Key
section Gate
variable {k k' : Type} [CommSemiring k] [CommSemiring k'] (q : D.Key → k)
public def spine (p : D.Path) :=
  q (.spineA p.a p.z₁ p.z₀) * q (.spineB p.b p.z₂ p.z₁)
public def office (w : P.Rail) (t : P.Msg) (p : D.Path) :=
  (if D.slot p.m₁ = D.slot p.m₀ then 1 else 0) *
  (q (.front p.a w.1 (D.mask.front (D.slot p.m₀) p.i) p.m₁ p.m₀) *
   q (.back p.b w.2 (D.mask.back p.i) p.m₂ p.m₁) *
   q (.exit t (p.i, p.m₂, p.z₂)))
public def term (w : P.Rail) (t o : P.Msg) (p : D.Path) :=
  D.office q w t p * D.spine q p * q (.enter p.start o)
public def gate : P.Gate k := fun w =>
  Matrix.of fun t o => ∑ p, D.term q w t o p
theorem gate_map (f : k →+* k') (w : P.Rail) :
    (D.gate q w).map f = D.gate (f ∘ q) w := by
  ext t o
  simp [gate, term, office, spine, apply_ite f]
end Gate
theorem size : logCard P.Msg = logCard D.I + (logCard D.M + logCard D.Z) := by
  rw [D.dim, logCard_prod, logCard_prod]
variable (R : P.Regime g s n)
include R
theorem paths : logCard D.Path ≤ 5 * logCard P.Msg := by
  have hs : (1 : ℝ) ≤ (s : ℝ)^30 := one_le_pow₀ R.one_le
  have hv : √P.N / (s : ℝ)^30 ≤ logCard P.Msg := calc
    _ ≤ √P.N := div_le_self (by positivity) hs
    _ ≤ P.N := Real.sqrt_le_left R.N_pos.le |>.mpr (le_self_pow₀ (hs.trans R.size) (by decide))
    _ ≤ _ := P.N_le_msg
  conv_lhs => simp only [Path, State, Row, logCard_prod]
  linarith only [D.size, logCard_nonneg D.I, D.portA.trans hv, D.portB.trans hv]
open Tensor
private theorem vertical {x y : Plane} (hd : dist x y ≤ 10 * P.h) {T : Type}
    (hw : logCard T ≤ √P.N / (s : ℝ)^30) :
    dist x y * logCard T ≤ 10 * eps s := calc
  _ ≤ 10 * P.h * (√P.N / (s : ℝ)^30) :=
    mul_le_mul hd hw (logCard_nonneg _) (dist_nonneg.trans hd)
  _ = _ := by rw [eps_eq, mul_assoc, ← mul_div_assoc, R.h_mul, one_div]
variable (q : D.Key → ℂ)
section
variable {X : Type} {V : View X} {p : X → D.Path}
private theorem spine_bill
    (ha : V.Has g.a (fun x => (p x).a))
    (hb : V.Has g.b (fun x => (p x).b))
    (h₀ : V.Has g.o (fun x => (p x).z₀))
    (h₁ : V.Has g.u (fun x => (p x).z₁))
    (h₂ : V.Has g.t (fun x => (p x).z₂)) :
    Bill V (fun x => D.spine q (p x)) (dist g.o g.t * logCard D.Z + 20 * eps s) := by
  apply Bill.mono
  · apply Bill.send hb g.v
    intro _ u hb'
    exact (Bill.duo (ha.more u) (h₀.more u) (h₁.more u)
      (fun z a y => q (.spineA a z y))).mul
      (Bill.duo (h₂.more u) (h₁.more u) hb' (fun b y z => q (.spineB b y z)))
  · rw [dist_comm g.t g.v, ← R.spine]
    linarith only [vertical R R.port_a D.portA, vertical R R.port_b D.portB]
private theorem office_bill [NeZero n] {w : X → P.Rail} {t : X → P.Msg}
    (hx : V.Has g.a (fun x => (w x).1))
    (hy : V.Has g.b (fun x => (w x).2))
    (ht : V.Has g.t t)
    (ha : V.Has g.a (fun x => (p x).a))
    (hb : V.Has g.b (fun x => (p x).b))
    (hi : V.Has g.o (fun x => (p x).i))
    (h₀ : V.Has g.o (fun x => (p x).m₀))
    (h₁ : V.Has g.a (fun x => (p x).m₁))
    (h₂ : V.Has g.t (fun x => (p x).m₂))
    (hz : V.Has g.t (fun x => (p x).z₂)) :
    Bill V (fun x => D.office q (w x) (t x) (p x))
      ((dist g.o g.t + 100 * P.h^2) * logCard D.M + P.channel g s D.mask) := by
  apply Bill.mono
  · apply Bill.send h₀ g.a
    intro _ i a₀
    apply Bill.send (h₁.more i) g.r
    intro _ j r₁
    apply Bill.send r₁ g.b
    intro _ k b₁
    have kji := k.trans (j.trans i)
    apply Bill.send (h₂.more kji) g.b
    intro _ l b₂
    have af := (((h₁.more i).pair a₀).more ((l.trans k).trans j))
    unfold office
    apply Bill.check (af.map fun z => D.slot z.1 = D.slot z.2)
    intro _ m he
    have ml := m.trans l
    have all := ml.trans kji
    apply R.transmit D.mask (hi.more all) ((h₀.more all).map D.slot)
      (((r₁.more (ml.trans k)).map D.slot).congr he)
      (((b₁.more ml).map D.slot).congr he)
    intro _ u ha' hb' ht'
    have last := u.trans all
    have fa := (((ha.pair hx).more last).pair (ha'.pair (af.more (u.trans m)))).map
      fun z => q (.front z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2)
    have bf := (b₂.pair (b₁.more l)).more (u.trans m)
    have fb := (((hb.pair hy).more last).pair (hb'.pair bf)).map
      fun z => q (.back z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2)
    have ft := ((ht.more last).pair (ht'.pair ((h₂.pair hz).more last))).map
      fun z => q (.exit z.1 z.2)
    exact ((Bill.of_has fa).mul_has fb).mul_has ft
  · rw [dist_comm g.t g.b]
    linarith only [mul_le_mul_of_nonneg_right R.work (logCard_nonneg D.M)]
end
theorem price [NeZero n] (f : P.Frame ℂ) :
    Bill (P.view g) (P.run f (D.gate q)) (P.aim g - (s : ℝ)^(-7 : ℤ)) := by
  have hcore : ∀ V : View P.Panel, V.Has g.o (fun z => z.o) → V.Has g.t (fun z => z.t) →
      V.Has g.a (fun z => z.w.1) → V.Has g.b (fun z => z.w.2) →
      Bill V (fun z => D.gate q z.w z.t z.o)
        (((dist g.o g.t + 100 * P.h^2) * logCard D.M + P.channel g s D.mask) +
          (dist g.o g.t * logCard D.Z + 20 * eps s)) := by
    intro V ho ht hx hy
    let aux : Layout Plane D.Path :=
      (Layout.atom g.o _).prod <|
      ((Layout.atom g.a _).prod (Layout.atom g.u _)).prod <|
      (Layout.atom g.t _).prod <|
      (Layout.atom g.b _).prod (Layout.atom g.a _)
    change Bill V (fun z => ∑ p : D.Path,
      D.office q z.w z.t p * D.spine q p * q (.enter p.start z.o)) _
    refine Bill.sum aux ?_
    let W := V.add aux
    have h₀ : W.Has g.o (fun z => z.2.start) := fun _ _ _ _ h => h.2.1 rfl
    have hm : W.Has g.a (fun z => z.2.m₁) := fun _ _ _ _ h => h.2.2.1.1 rfl
    have hz : W.Has g.u (fun z => z.2.z₁) := fun _ _ _ _ h => h.2.2.1.2 rfl
    have h₂ : W.Has g.t (fun z => (z.2.m₂, z.2.z₂)) := fun _ _ _ _ h => h.2.2.2.1 rfl
    have hb : W.Has g.b (fun z => z.2.b) := fun _ _ _ _ h => h.2.2.2.2.1 rfl
    have ha : W.Has g.a (fun z => z.2.a) := fun _ _ _ _ h => h.2.2.2.2.2 rfl
    have h1 := D.office_bill R q (p := Prod.snd) (w := fun z => z.1.w)
      hx.up hy.up ht.up ha hb h₀.fst h₀.snd.fst hm h₂.fst h₂.snd
    have h2 := D.spine_bill R q ha hb h₀.snd.snd hz h₂.snd
    exact (h1.mul h2).mul_has ((h₀.pair ho.up).map fun z => q (.enter z.1 z.2))
  exact Bill.mono (R.direct f (D.gate q) hcore) (R.channel_budget D.valid D.label D.work D.size)
omit R
private theorem collapse (F : D.State → ℂ) (i : D.I) (h : ∀ i' r, i' ≠ i → F (i', r) = 0) :
    ∑ c, F c = ∑ r, F (i, r) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · exact fun _ _ hi => Finset.sum_eq_zero fun _ _ => h _ _ hi
  · simp
private theorem expand (w : P.Rail)
    {A B : Matrix D.State D.State ℂ}
    (ha : ∀ i' m' z' i m z, A (i', m', z') (i, m, z) =
      if i' = i ∧ D.slot m' = D.slot m then
        ∑ p, q (.front p w.1 (D.mask.front (D.slot m) i) m' m) * q (.spineA p z' z)
      else 0)
    (hb : ∀ i' m' z' i m z, B (i', m', z') (i, m, z) =
      if i' = i then
        ∑ p, q (.back p w.2 (D.mask.back i) m' m) * q (.spineB p z' z)
      else 0)
    {i : Matrix D.State P.Msg ℂ} {j : Matrix P.Msg D.State ℂ}
    (hi : ∀ c o, i c o = q (.enter c o)) (hj : ∀ t c, j t c = q (.exit t c)) :
    j * B * A * i = D.gate q w := by
  ext t o
  simp only [gate, Matrix.of_apply, Matrix.mul_apply, Finset.sum_mul]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  rintro ⟨k, m, z⟩ _
  rw [D.collapse _ k]
  swap
  · rintro _ ⟨_, _⟩ h
    simp [ha, h]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  rintro ⟨m', z'⟩ _
  rw [D.collapse _ k]
  swap
  · rintro _ ⟨_, _⟩ h
    simp [hb, h]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  rintro ⟨m'', z''⟩ _
  rw [hi, hj, hb, if_pos rfl, ha, Fintype.sum_prod_type]
  simp only [term, office, spine, Path.a, Path.b, Path.i, Path.start, Path.m₀, Path.m₁, Path.m₂,
    Path.z₀, Path.z₁, Path.z₂, true_and]
  by_cases hslot : D.slot m' = D.slot m
  · simp only [hslot, ↓reduceIte, one_mul]
    rw [Finset.mul_sum (a := q _), Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp [hslot]
end Program
variable {S : Type} [Fintype S]
theorem CleanNear.fit {a : P.X → Matrix S S ℂ} {b : P.Y → Matrix S S ℂ}
    {r err cap : ℝ}
    (h : CleanNear s n (logCard P.A) P.N r err a b)
    (dim : Nat.card S = Nat.card P.Msg) (lo : err ≤ cap)
    (ha : ∀ x, MatSmall cap (a x)) (hb : ∀ y, MatSmall cap (b y))
    {i : Matrix S P.Msg ℂ} {j : Matrix P.Msg S ℂ}
    (hi : MatSmall 0 i) (hj : MatSmall 0 j) :
    ∃ (D : Program P s n) (q : D.Key → ℂ), ∀ w : P.Rail,
      Near (2*r) (err + cap + 3 * logCard S + 2)
        (j * b w.2 * a w.1 * i) (D.gate q w) := by
  obtain ⟨I, M, Z, K, _, _, _, slot, mask, label, work, valid, A, B, g₀, g₁, g₂,
    ⟨Pa, _, _, portA, u, v, hu⟩, ⟨Pb, _, _, portB, u', v', hu'⟩, ea, eb⟩ := h
  have hd : Nat.card P.Msg = Nat.card (I × M × Z) := by
    rw [← dim, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, g₀.card]
  obtain ⟨e⟩ := Finite.card_eq.mp hd
  let c := e (Classical.ofNonempty)
  let D : Program P s n := {
    I, M, Z, K, A := Pa, B := Pb, slot, mask
    neI := ⟨c.1⟩, neM := ⟨c.2.1⟩, neZ := ⟨c.2.2⟩
    dim := logCard_congr e
    label, work, valid, portA, portB }
  let q : D.Key → ℂ
    | .enter l o => (g₀.mat * i) l o
    | .exit t l => (j * g₂.inv) t l
    | .front p x h m' m => u p x h m' m
    | .back p y h m' m => u' p y h m' m
    | .spineA p z' z => v p z' z
    | .spineB p z' z => v' p z' z
  refine ⟨D, q, fun w => ?_⟩
  have prod := ((((eb w.2).mul (ea w.1) (hb _) (ha _)).mul_left hj).mul_right hi)
  have eq :
      j * ((g₂.inv * B w.2 * g₁.mat) * (g₁.inv * A w.1 * g₀.mat)) * i =
        (j * g₂.inv) * B w.2 * A w.1 * (g₀.mat * i) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc g₁.mat, g₁.mat_inv, Matrix.one_mul]
  simp only [and_true] at hu'
  rw [eq, D.expand q w (hu w.1) (hu' w.2) (fun _ _ => rfl) (fun _ _ => rfl)] at prod
  rw [Matrix.mul_assoc j, two_mul]
  refine prod.mono le_rfl ?_
  rw [max_eq_left (max_le (add_comm cap err).le (add_le_add le_rfl lo)),
    logCard, Nat.card_eq_fintype_card]
  exact le_of_eq (by ring)
end OAI.NumberTheory.Transcendence.Exponential.Braid
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Dual.Transfer ===
section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual
open Real (exp)
open Arith Arith.Emb
variable {X : Type} {L : Layout Plane X} {B : ℝ} {n : ℕ}
    {f : (Fin n → X) → ℤ} {θ : ℝ}
lemma pow_le_exp {r : ℝ} (hr : 0 ≤ r) : (2 : ℝ)^r ≤ exp r := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), Real.exp_le_exp]
  have : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  simpa using mul_le_mul_of_nonneg_right this hr
lemma pow_neg_le_exp {r : ℝ} (hr : 0 ≤ r) : (2 : ℝ)^(-r) ≤ exp (-(r/2)) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), Real.exp_le_exp]
  have : 1/2 ≤ Real.log 2 := by linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)]
  linarith [mul_le_mul_of_nonneg_right this hr]
lemma saving_vanish [Fintype X] {Y : X → ℤ}
    (hy : ∀ x, |(Y x : ℝ)| ≤ 1)
    {p q H δ Q D F : ℝ}
    (hyp : TP L (fun x => Y x) p)
    (hwidth : Width L.supp 100)
    (hn : 0 < n) (hB : 0 ≤ B)
    (hD : (Fintype.card X : ℝ) ≤ exp D)
    (hf : ∀ i, |(f i : ℝ)| ≤ exp (F*n))
    (hsep : ∀ a b, Atom (TP L) (B+1) q a → Atom (TP L) (B+1) (p+100) b →
      PairVanishes f θ a b)
    (hθ : 0 ≤ θ) (hQ : 0 ≤ Q)
    (hcost : D + F + 4 + H < (θ/2)*(Q/2*δ))
    {T : X → qbar} (hT : Saving L B p q H δ Q T) :
    PairVanishes f (θ/2) (fun x => (T x : ℂ)) (fun x => Y x) := by
  have packetY : (fun x => (Y x : ℂ)) ∈ packet L B p := by
    have h : Atom (TP L) B p (fun x => (Y x : qbar)) :=
      ⟨fun _ => isIntegral_algebraMap,
       fun σ i => by
         rw [map_intCast, Complex.norm_intCast]
         exact (hy i).trans (Real.one_le_rpow (by norm_num) hB),
       fun σ => by simpa [Function.comp_def]⟩
    simpa using h.mem_packet
  obtain ⟨P, hP, hm, hP₀, hact⟩ :=
    hT.close.alloc none qbar.val.toRingHom (div_nonneg hQ (show (0:ℝ) ≤ 2 by norm_num))
  suffices PairVanishes f (θ/2) T (fun x => Y x) by
    simpa [Function.comp_def] using this.map qbar.val.toRingHom
  have ft := Set.finite_range T
  apply PairVanishes.step (θ' := θ) hn hD hf (light_logsAff ft) hP hP₀
  · intro v i
    rw [norm_cHom]
    exact v.abv_le_exp_logsAff ft i
  · intro v i
    rw [norm_cHom]
    refine (v.abv_intCast_le (a := 0) (by simpa using hy i)).trans (Real.exp_le_exp.mpr ?_)
    simpa [arch] using v.logsAff_nonneg ft
  · rw [mean_logsAff ft, show θ-θ/2 = θ/2 by ring]
    exact (add_le_add le_rfl hT.height).trans_lt
      (hcost.trans_le <| mul_le_mul_of_nonneg_left hm (div_nonneg hθ (show (0:ℝ) ≤ 2 by norm_num)))
  intro v hv
  have hnlogs := v.logsAff_nonneg ft
  obtain ⟨eq, σ, ⟨U, hU, herr⟩, rfl⟩ := hact v hv
  rw [eq, cHom_galois]
  let V (x) := (σ (T x) : ℂ)
  refine ⟨V - U, fun x => ?_, ?_⟩
  · exact (herr x).trans <| (pow_neg_le_exp hQ).trans <| Real.exp_le_exp.mpr
      (by simpa using sub_le_sub hnlogs (show Q/2 ≤ Q/2 from le_rfl))
  let φ : qbar →+* ℂ := qbar.val.toRingHom.comp (σ : qbar →+* qbar)
  change ∀ t : ℂ, PairVanishes f θ (V - (V - U)) ((φ ∘ fun x => ↑(Y x)) + t • (V - U))
  rw [sub_sub_cancel, show (φ ∘ fun x => ↑(Y x)) = _ from funext fun _ => map_intCast φ _]
  intro t
  rw [smul_sub, ← add_sub_assoc, sub_eq_add_neg, ← neg_smul]
  apply PairVanishes.add_base
  have hV : V ∈ packet L B p := galois_mem_packet hT.packet_mem σ
  have hd := add_mem_packet packetY (smul_mem_packet hV t) hwidth
  rw [max_self] at hd
  apply PairVanishes.of_zcl_left hU
  rintro _ ⟨a, ha, rfl⟩
  apply PairVanishes.of_zcl_right hd
  rintro _ ⟨b, hb, rfl⟩
  exact (hsep a b (ha.mono (by linarith only) le_rfl) hb).map qbar.val.toRingHom
lemma transfer_rate {d g : ℝ} (hd : 1000 ≤ d) (hθ : 0 < θ) (hθ' : θ ≤ 1/4)
    (hrate : 10^4 * √θ * d ≤ g) :
    2 * (d+100) * θ + 400 * √θ ≤ g/2 := by
  have h : θ ≤ √θ := Real.le_sqrt_of_sq_le (by nlinarith)
  linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ d by linarith),
    mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg θ)]
lemma transfer_cost {h g : ℝ} (hB : 1000 ≤ B) (hh : 1000 ≤ h) (hg : 0 < g) (hg' : g ≤ 1) :
    B + 10^6 * (B+1) * (h+100)/g + 4 < 10^10 * B * h/g / 4 := by
  field_simp
  linarith [mul_le_mul_of_nonneg_right hB (show 0 ≤ h by linarith),
    mul_le_mul_of_nonneg_left hh (show 0 ≤ B by linarith),
    mul_le_mul_of_nonneg_left hg' (show 0 ≤ B by linarith)]
lemma target_int {Y : X → ℂ} {w : ℝ} (hY : IsTarget L Y w) :
    ∃ y : X → ℤ, (∀ x, |(y x : ℝ)| ≤ 1) ∧ (fun x => (y x : ℂ)) = Y := by
  classical
  refine ⟨fun x => if Y x = 0 then 0 else 1, fun x => ?_, funext fun x => ?_⟩
  all_goals rcases hY.zero_or_one x with h|h <;> simp [h]
theorem Transfer.assemblyStep [Multiplicity] : Transfer where
  obstruction {X L Y w} hY hwidth {B h g d θ} hB hX hg hg' hd hdh hexpensive hθ hθ' hrate
      {H δ Q P} hH _ hQ hP hsaving href {U} hU hclose := by
    obtain ⟨y, hy, rfl⟩ := target_int hY
    have := hY.finite
    let := Fintype.ofFinite X
    have hB₀ : 0 ≤ B := by linarith only [hB]
    have hh : 1000 ≤ h := hd.trans hdh
    have hh₀ : 0 ≤ h := by linarith only [hh]
    have hev := Multiplicity.exists_sep hY hwidth (B := B+1) (h := h+100)
      (by linarith only [hB])
      (hX.trans <| Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only))
      hg (d := d+100) (by linarith only [hd, hg']) (by linarith only [hd])
      (by linarith only [hdh]) (fun T => (hexpensive T).mono (by linarith only))
      hθ.le (by linarith only [hθ']) (transfer_rate hd hθ hθ' hrate)
    obtain ⟨n, hn, f, hf, hne, hsep⟩ :=
      ((Filter.eventually_gt_atTop (0 : ℕ)).and hev).exists
    rw [← add_assoc] at hsep
    have hdCard : (Fintype.card X : ℝ) ≤ exp B := by
      rw [← Nat.card_eq_fintype_card]
      exact hX.trans (pow_le_exp hB₀)
    have hf' (i) := (hf i).trans (pow_le_exp (by positivity))
    have hc := transfer_cost hB hh hg hg'
    have hv : PairVanishes f (θ/2) U (fun x => (y x : ℂ)) := by
      apply PairVanishes.of_zcl_left hU
      rintro _ ⟨T, hT, rfl⟩
      exact saving_vanish hy (hY.tp.mono (by linarith only [hd])) hwidth hn hB₀ hdCard hf'
        hsep hθ.le hQ (by linarith only [hc, hsaving, hH]) hT
    have hv' := hv.add_base (-1)
    rw [neg_one_smul, ← sub_eq_add_neg] at hv'
    exact hv'.far (H := 0) (P := P/2) hn hdCard hf'
      (by simpa using hy) (by simpa [splitDot_zero] using hne) (by positivity)
      (by linarith only [hc, href])
      (fun x => by rw [zero_sub]; exact (hclose x).trans <| pow_neg_le_exp hP)
end OAI.NumberTheory.Transcendence.Tensor.Dual
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Robust.Final ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
namespace Robust.Label
open Grid
variable (t : Label) {R : ℕ}
theorem perim :
    perim3 t.x t.y t.z = (‖t.u‖ + ‖t.v‖ + ‖t.u + t.v‖) / 2 := by
  rw [show t.u + t.v = t.z - t.x by unfold u v; abel,
    perim3, dist_comm t.x, dist_comm t.y t.z]
  simp only [dist_eq_norm, u, v]
theorem cost_nn : 0 ≤ t.cost := by
  rw [cost, perim]
  have := bits_nonneg t.A
  positivity
public def dir : Side → Plane
  | .h => t.u
  | .v => t.v
  | .d => t.u + t.v
public def corner : Leg → Plane
  | .a => t.x
  | .b => t.y
  | .c => t.z
public def site (R : ℕ) (o : Plane) (p : Point) : Plane :=
  t.offset R p.1 p.2 + o + (R : ℝ)⁻¹ • (t.x - t.v)
variable (o : Plane)
theorem site_up (c : Cell R) (l : Leg) :
    t.site R o (up c l) = t.place o c (t.corner l) := by
  cases l <;> simp only [site, up, place, offset, corner, u, v] <;>
    push_cast <;> module
public def downSite (d : Down R) (l : Leg) : Plane :=
  t.site R o (down d l)
theorem perim_down (d : Down R) :
    perim3 (t.downSite o d .a) (t.downSite o d .b) (t.downSite o d .c) =
      (R : ℝ)⁻¹ * perim3 t.x t.y t.z := by
  let p := t.downSite o d
  have e₁ : p .b - p .a = (R : ℝ)⁻¹ • t.v := by
    simp only [p, downSite, down, site, offset]
    push_cast
    module
  have e₂ : p .c - p .b = (R : ℝ)⁻¹ • t.u := by
    simp only [p, downSite, down, site, offset]
    push_cast
    module
  have e₃ : p .c - p .a = (R : ℝ)⁻¹ • (t.u + t.v) := by
    rw [smul_add, ← e₁, ← e₂]
    abel
  change perim3 (p .a) (p .b) (p .c) = _
  rw [perim, perim3, dist_comm (p .a), dist_comm (p .b) (p .c)]
  have hn : 0 ≤ (R : ℝ)⁻¹ := by positivity
  simp only [dist_eq_norm, e₁, e₂, e₃, norm_smul, Real.norm_of_nonneg hn]
  ring
public def track (p : Line R) (i : ℕ) : Plane :=
  t.site R o (shift (p.coord i))
theorem site_shift (R : ℕ) (p : Point) :
    t.site R o (shift p) = t.offset R p.1 p.2 + o + (R : ℝ)⁻¹ • t.x := by
  simp only [site, shift, offset]
  push_cast
  module
theorem displacement (p : Line R) (i : ℕ) :
    t.track o p i - t.track o p 0 =
      ((R : ℝ)⁻¹ * i) • t.dir p.side := by
  simp only [track, site_shift, add_sub_add_right_eq_sub]
  rcases p with ⟨k, _|_|_|_⟩ <;>
    simp only [Line.coord, offset, Line.side, Tag.side, dir] <;>
    push_cast <;> module
public def bound (C : ℝ) : ℝ := ‖t.u‖ + ‖t.v‖ + C + ‖t.x‖
theorem track_le {C : ℝ} (ho : ‖o‖ ≤ C) (hR : 0 < R) (p : Line R)
    {i : ℕ} (hi : i ≤ p.len) :
    ‖t.track o p i‖ ≤ t.bound C := by
  obtain ⟨h₁, h₂⟩ := p.bounds hi
  rw [track, site_shift, bound]
  apply (norm_add_le ..).trans
  refine add_le_add ((norm_add_le ..).trans
    (add_le_add (t.norm_offset_le hR h₁ h₂) ho)) ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by exact_mod_cast hR))
public def wires (f : Side → Plane) : Wires Plane where
  E := Tag
  src k := -f k.side
  dst k := f k.side
  alphabet _ := t.A
public abbrev Board (t : Label) (R : ℕ) := (Input R t.A × Output R t.A) × Aux R t.A
public def inLayout (R : ℕ) (o : Plane) : Layout Plane (Input R t.A) :=
  Layout.pi fun c => t.layout.map (t.place o c)
public def outLayout (R : ℕ) (f : Side → Plane) : Layout Plane (Output R t.A) :=
  Layout.pi fun _ => (t.wires f).layout
public def downLayout (d : Down R) : Layout Plane (Tri t.A) :=
  Layout.triple (t.downSite o d .a) (t.downSite o d .b) (t.downSite o d .c) t.A
public def auxLayout (R : ℕ) (o : Plane) : Layout Plane (Aux R t.A) :=
  (Layout.pi (t.downLayout o)).prod
    (Layout.pi fun p => Layout.pi fun i => Layout.atom (t.track o p i) t.A)
public def protocol (R : ℕ) (o : Plane) (f : Side → Plane) : Layout Plane (Board t R) :=
  ((t.inLayout R o).prod (t.outLayout R f)).prod (t.auxLayout R o)
theorem diag_support (x : Tri t.A) : t.tensor x ≠ 0 ↔ Diagonal x := by
  simp [tensor, triple, Diagonal]
theorem in_good (x : Input R t.A) :
    (∀ c, t.tensor (x c) ≠ 0) ↔ Ideal x :=
  forall_congr' fun _ => t.diag_support _
variable (f : Side → Plane)
theorem out_good (z : Output R t.A) :
    (∀ k, (t.wires f).tensor ℂ (z k) ≠ 0) ↔ Paired z := by
  constructor
  · intro h k i
    have hi := tpi_ne_zero.mp (h k) i
    change wire t.A ℂ (z k i) ≠ 0 at hi
    simpa [wire] using hi
  · intro h k
    apply tpi_ne_zero.mpr
    intro i
    change wire t.A ℂ (z k i) ≠ 0
    simpa [wire] using h k i
theorem at_signal (p : Line R) (j : Fin (p.len + 1)) :
    (t.protocol R o f).At (t.track o p j) (fun x => x.2.2 p j) :=
  fun _ _ h => h.2.2 p j rfl
theorem at_up (c : Cell R) (l : Leg) :
    (t.protocol R o f).At (t.site R o (up c l))
      (fun x => l.read (x.1.1 c)) := by
  rw [site_up]
  intro _ _ h
  have he := h.1.1 c _ rfl
  cases l
  · exact he.1 rfl
  · exact he.2.1 rfl
  · exact he.2.2 rfl
theorem at_down (d : Down R) (l : Leg) :
    (t.protocol R o f).At (t.site R o (down d l))
      (fun x => l.read (x.2.1 d)) := by
  intro _ _ h
  have he := h.2.1 d
  cases l
  · exact he.1 rfl
  · exact he.2.1 rfl
  · exact he.2.2 rfl
theorem pays_match (p : Line R) (i : Fin p.len) (b : Bool) :
    Pays (t.protocol R o f) (fun x => Match x.1.1 x.2 p i b) 0 := by
  apply Pays.site (t.track o p (Line.endpoint i b))
  intro x y h
  have hs := t.at_signal o f p _ x y h
  rw [track, p.step] at h
  have hu := t.at_up o f _ _ x y h
  rw [edge] at h
  have hd := t.at_down o f _ _ x y h
  simp only [Match, hs, hu, hd]
theorem pays_down (d : Down R) :
    Pays (t.protocol R o f) (fun x => Diagonal (x.2.1 d)) ((R : ℝ)⁻¹ * t.cost) := by
  have h : Pays (t.downLayout o d) Diagonal ((R : ℝ)⁻¹ * t.cost) := by
    rw [cost, ← mul_assoc, ← t.perim_down o d]
    unfold Pays downLayout
    apply (tp_triple _ _ _ t.A).congr
    intro x
    unfold triple ind
    by_cases hx : Diagonal x
    · exact (if_pos hx).trans (if_pos hx).symm
    · exact (if_neg hx).trans (if_neg hx).symm
  exact h.pull fun _ _ _ he => he.2.1 d
public def connector (p : Line R) : ℝ :=
  dist (-f p.side) (t.track o p 0) + dist (f p.side) (t.track o p p.len)
theorem pays_connect (p : Line R) :
    Pays (t.protocol R o f) (fun x =>
      (x.1.2 p.1 p.2).1 = x.2.2 p 0 ∧
      (x.1.2 p.1 p.2).2 = x.2.2 p (Fin.last _)) (t.connector o f p * bits t.A) := by
  rw [connector, add_mul]
  apply Pays.both
  · exact Pays.eq (fun _ _ h => (h.1.2 p.1 p.2).1 rfl) (t.at_signal o f p 0)
  · exact Pays.eq (fun _ _ h => (h.1.2 p.1 p.2).2 rfl) (t.at_signal o f p (Fin.last _))
public def auxCost (R : ℕ) : ℝ := ((R : ℝ) + 1)^2 * ((R : ℝ)⁻¹ * t.cost)
theorem pays_all_down :
    Pays (t.protocol R o f) (fun x => ∀ d, Diagonal (x.2.1 d)) (t.auxCost R) := by
  classical
  refine (Pays.all (t.pays_down o f)).mono ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, auxCost]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) t.cost_nn)
  have hd : Fintype.card (Down R) ≤ Fintype.card (Cell (R + 1)) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  simp only [Cell, Fintype.card_prod, Fintype.card_fin] at hd
  rw [sq]
  exact_mod_cast hd
public def totalCost (R : ℕ) (o : Plane) (f : Side → Plane) : ℝ :=
  t.auxCost R + ∑ p : Line R, t.connector o f p * bits t.A
theorem pays_protocol [NeZero R] :
    Pays (t.protocol R o f) (fun x => Valid x.1.1 x.1.2 x.2) (t.totalCost R o f) := by
  rw [totalCost, ← zero_add (t.auxCost R + _)]
  apply Pays.both
  · apply Pays.both_zero
    · apply Pays.site
      exact (t.at_up o f (R := R) origin .a).then_apply (· = 0)
    · exact Pays.all_zero fun p => Pays.all_zero fun i =>
        Pays.all_zero fun b => t.pays_match o f p i b
  · exact (t.pays_all_down o f).both (Pays.all (t.pays_connect o f))
theorem extract [NeZero R] {δ : ℝ}
    (hc : t.totalCost R o f ≤ ((t.wires f).cost - t.cost + δ) * R) :
    t.Extract (t.wires f) δ (t.place (R := R) o) (Fin R) := by
  unfold Extract
  rw [Fintype.card_fin]
  refine CanRoute.mono ?_ hc
  change CanRoute (t.inLayout R o) (fun x => ∀ c, t.tensor (x c) ≠ 0)
    (fun x y => ∀ c, t.tensor ((x - y) c) ≠ 0)
    (t.outLayout R f) (fun z => ∀ k, (t.wires f).tensor ℂ (z k) ≠ 0) _
  simp only [in_good, out_good]
  refine CanRoute.additive (N := t.auxLayout R o)
    (fun x => Valid x.1.1 x.1.2 x.2) (t.pays_protocol o f)
    (fun _ _ => Valid.sub)
    (fun _ _ _ hx h => h.sound hx)
    (fun _ => Valid.complete)
    (fun _ _ hx h => h.ker hx)
    (fun _ => ⟨rfl, rfl⟩)
    (fun _ _ => id)
theorem extend_far (d : Plane) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Plane, ∀ (x y : Plane) (s : ℝ),
      ‖x‖ ≤ B → ‖y‖ ≤ B → y - x = s • d →
      dist (-p) x + dist p y ≤ dist (-p) p - s * ‖d‖ + ε := by
  obtain ⟨M, hM, hB⟩ : ∃ M : ℝ, 0 < M ∧ B^2 ≤ M * ε :=
    ⟨_, show 0 < B^2 / ε + 1 by positivity, (div_le_iff₀ hε).mp (by linarith)⟩
  obtain ⟨p, hp, hpd⟩ : ∃ p : Plane, ‖p‖ = M ∧ inner ℝ p d = M * ‖d‖ := by
    by_cases hd : d = 0
    · simpa [hd] using exists_norm_eq Plane hM.le
    refine ⟨(M / ‖d‖) • d, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hd)]
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hd)]
  refine ⟨p, ?_⟩
  intro x y s hx hy he
  have len : dist (-p) p = 2 * M := by
    rw [dist_comm, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, hp]
    norm_num
  have proj : inner ℝ p y - inner ℝ p x = s * (M * ‖d‖) := by
    rw [← inner_sub_right, he, real_inner_smul_right, hpd]
  rw [len, dist_comm (-p) x, dist_eq_norm, dist_eq_norm, sub_neg_eq_add, add_comm x p]
  apply le_of_mul_le_mul_left _ hM
  have add := norm_add_sq_real p x
  have sub := norm_sub_sq_real p y
  rw [hp] at add sub
  linarith only [add, sub, proj, hB,
    pow_le_pow_left₀ (norm_nonneg _) hx 2,
    pow_le_pow_left₀ (norm_nonneg _) hy 2,
    sq_nonneg (M - ‖p + x‖), sq_nonneg (M - ‖p - y‖)]
private theorem sum_tag (g : Tag → ℝ) :
    ∑ i, g i = g .h + g .v + g .upper + g .lower := by
  rw [show (Finset.univ : Finset Tag) = {.h, .v, .upper, .lower} by
    ext i; cases i <;> simp]
  simp [add_assoc]
public def run (p : Line R) : ℝ :=
  ((R : ℝ)⁻¹ * p.len) * ‖t.dir p.side‖
theorem sum_run (k : Fin R) :
    ∑ i, t.run (k, i) = 2 * perim3 t.x t.y t.z := by
  have hR : 0 < (R : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt k.isLt
  rw [sum_tag, perim]
  simp only [run, Line.len, Line.side, Tag.side, dir]
  rw [Nat.cast_sub k.isLt.le]
  field_simp
  ring
public def length (f : Side → Plane) (i : Tag) : ℝ :=
  dist (-f i.side) (f i.side)
theorem connector_budget {ε : ℝ}
    (h : ∀ p : Line R, t.connector o f p ≤ length f p.2 - t.run p + ε) :
    ∑ p : Line R, t.connector o f p * bits t.A ≤
      ((t.wires f).cost - 2 * t.cost + 4 * ε * bits t.A) * R := by
  have he : ∑ _ : Tag, ε = 4 * ε := by rw [sum_tag]; ring
  have hw : (∑ i, length f i) * bits t.A = (t.wires f).cost := by
    rw [Finset.sum_mul]
    rfl
  rw [Fintype.sum_prod_type, mul_comm _ (R : ℝ)]
  conv_rhs =>
    rw [← Fintype.card_fin R, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun k _ => ?_
  apply (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (h (k, i)) (bits_nonneg _)).trans
  dsimp only
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_run, he, ← hw, cost]
  exact le_of_eq (by ring)
open Filter
theorem aux_budget {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R in atTop, t.auxCost R ≤ (t.cost + δ) * R := by
  obtain ⟨k, hk⟩ := exists_nat_gt (3 * t.cost / δ)
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop 1] with R hR h1
  have h : 3 * t.cost ≤ R * δ := (div_le_iff₀ hδ).mp
    (hk.le.trans (by exact_mod_cast hR))
  have h1' : 1 ≤ (R : ℝ) := by exact_mod_cast h1
  have hpos : 0 < (R : ℝ) := zero_lt_one.trans_le h1'
  rw [auxCost]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h hpos.le,
    mul_le_mul_of_nonneg_right h1' t.cost_nn]
theorem hasGrid : t.HasGrid := by
  intro δ hδ C _
  let ε := (δ / 2) / (4 * bits t.A + 1)
  have hn := bits_nonneg t.A
  have hε : 0 < ε := by unfold ε; positivity
  have he : 4 * ε * bits t.A ≤ δ / 2 := by
    have e : ε * (4 * bits t.A + 1) = δ / 2 := div_mul_cancel₀ _ (by positivity)
    linarith only [e, hε]
  choose f hf using fun s => extend_far (t.dir s) (t.bound C) hε
  refine ⟨t.wires f, ?_⟩
  filter_upwards [t.aux_budget (half_pos hδ), eventually_gt_atTop 0] with R haux hR
  intro o ho
  have : NeZero R := ⟨hR.ne'⟩
  apply extract
  have hconn (p : Line R) : t.connector o f p ≤ length f p.2 - t.run p + ε :=
    hf p.side _ _ _
      (t.track_le o ho hR p (Nat.zero_le _))
      (t.track_le o ho hR p le_rfl)
      (t.displacement o p p.len)
  apply (add_le_add haux (t.connector_budget o f hconn)).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [he]) (by positivity)
end Robust.Label
open Robust
theorem Robust.Book.amplifies (b : Book) :
    Amplifies b.layout b.tensor b.Similar b.cost :=
  b.amplifies_of_hasGrid Label.hasGrid
theorem hasAmplifiers : HasAmplifiers :=
  Book.sufficient Book.amplifies
theorem RobustPrice.assemblyStep [BlockObstruction] : RobustPrice := by
  exact Robust.robustPrice hasAmplifiers IsTarget.tp
end OAI.NumberTheory.Transcendence.Tensor
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Taylor.TransferProof ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover.TransferProof
open Arith Real PowerSeries
open scoped Classical
variable {k : Type} [Field k] {L : Line k} {A : Cover L}
public abbrev Frames (A : Cover L) := A.Frame (Fin A.deg)
public def mk (F : Frames A) : A.Transfer where
  u b i := if b then A.traceDual F.toBasis i else F i
  dual ι _ hx b i j := by
    cases b
    · exact (A.isSplitting hx).coord F.toBasis i j
    · simpa [mul_comm, eq_comm] using (A.isSplitting hx).coord F.toBasis j i
variable {ρ : k →+* qbar} {c : qbar}
public abbrev degree (M : Line qbar) := M.d.natDegree + 1
public def factor (M : Line qbar) (c : qbar) : PowerSeries qbar := Polynomial.taylor c M.d
public def core (T : A.Transfer) (b : Bool) (p q : A.Fiber ρ c) : PowerSeries qbar :=
  factor (L.map ρ) c ^ b.toNat * T.series b p.val q.val
public def seed (T : A.Transfer) (ρ : k →+* qbar) (c : qbar) :
    Bool × A.Fiber ρ c × A.Fiber ρ c × Fin (degree (L.map ρ)+1) → qbar :=
  fun (b,p,q,i) => coeff i (core T b p q)
theorem inverse (F : Frames A) (hc : L.d.eval₂ ρ c ≠ 0) (p r : A.Fiber ρ c) :
    (∑ q, core (mk F) false p q * core (mk F) true r q) =
      if p = r then factor (L.map ρ) c else 0 := by
  simp only [core, Bool.toNat_false, pow_zero, one_mul, Bool.toNat_true, pow_one,
    show ∀ x y, x * (factor (L.map ρ) c * y) = _ from fun x y => mul_left_comm .., ← Finset.mul_sum]
  let X (b) := Matrix.of fun (s : A.Fiber ρ c) i => A.taylor s.val ((mk F).u b i)
  let E (b) := (mk F).evalMat b ρ c
  let Y b := (E b).map C
  have e : (E true).transpose * E false = 1 := (mk F).transpose_mul_evalMat true hc
  have y : (Y true).transpose * Y false = 1 := by
    change (E true).transpose.map C * (E false).map C = 1
    rw [← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _)]
  have x : X false * (X true).transpose = 1 :=
    (A.isSplitting hc).taylor.matrix_mul F.toBasis
  change _ * ((X false * (Y true).transpose) *
    (X true * (Y false).transpose).transpose) p r = _
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ (Y false), y, Matrix.one_mul, x, Matrix.one_apply]
  simp
theorem recurrence (F : Frames A) (hc : L.d.eval₂ ρ c ≠ 0)
    (v : Emb qbar) {a : ℝ} (ha : 0 ≤ a) (D : ℕ)
    (hf : ∀ i, i ≤ D → v.abv (coeff i (factor (L.map ρ) c)) ≤ exp a)
    (h : ∀ p q : A.Fiber ρ c, ∀ i, i ≤ D →
      v.abv (coeff i (core (mk F) false p q)) ≤ exp a)
    (b : Bool) (r p : A.Fiber ρ c) (i : ℕ) (hi : i ≤ D) :
    v.abv (coeff i (core (mk F) b r p)) ≤
      Real.exp ((D+1) * (v.arch (log 2 + ((D+1) + A.deg)) + a)) := by
  let s := v.arch (log 2 + ((D+1) + A.deg)) + a
  have has : a ≤ s :=
    le_add_of_nonneg_left (v.arch_nonneg (add_nonneg (log_nonneg (by norm_num)) (by positivity)))
  have hs := ha.trans has
  refine le_trans ?_ (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (add_le_add_left (Nat.cast_le.mpr hi) 1) hs))
  cases b
  · exact (h r p i hi).trans (exp_le_exp.mpr
      (has.trans (le_mul_of_one_le_left hs (by simp))))
  induction i using Nat.strong_induction_on generalizing p with
  | h i ih =>
    have e := congrArg (coeff i) (inverse F hc p r)
    simp_rw [map_sum, coeff_mul] at e
    rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (a := (0,i)) (by simp)] at e
    have lead (q : A.Fiber ρ c) :
        coeff 0 (core (mk F) false p q) = if p=q then 1 else 0 := by
      simp [core, Transfer.K_same]
    simp only [lead, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at e
    rw [eq_sub_of_add_eq e, show (i+1:ℝ)*s =
      v.arch (log 2) + (v.arch (D+1) + (v.arch A.deg + (a + i * s))) by
        rw [add_mul, one_mul]; dsimp only [s]; rw [Emb.arch_add, Emb.arch_add]; ring]
    refine v.abv_sub_le ?_ (v.abv_sum_le_of_card ?_ ?_)
    · split
      · refine (hf i hi).trans (exp_le_exp.mpr ?_)
        linarith only [v.arch_nonneg (show 0 ≤ (D:ℝ)+1 by positivity),
          v.arch_nonneg (Nat.cast_nonneg A.deg),
          mul_nonneg (Nat.cast_nonneg i) hs]
      · rw [map_zero, map_zero]; positivity
    · simp; linarith only [show (i:ℝ) ≤ D by exact_mod_cast hi, add_one_le_exp ((D:ℝ)+1)]
    · rintro ⟨j,k⟩ hjk
      obtain ⟨ne,sum⟩ := Finset.mem_erase.mp hjk
      simp at sum ne
      have hk : k < i := by omega
      refine v.abv_sum_le_of_card (by rw [Finset.card_univ, A.card_fiber hc]
                                      linarith [add_one_le_exp A.deg]) fun q _ =>
        v.abv_mul_le (h _ _ _ (by omega)) ((ih k hk q (by omega)).trans
          (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hs)))
public def col (T : A.Transfer) (b : Bool) (q : A.Pt ρ) : A.map ρ :=
  ∑ i, q (T.u (!b) i) • A.change ρ (T.u b i)
public def cleared (T : A.Transfer) (b : Bool) (q : A.Pt ρ) : A.map ρ :=
  (L.map ρ).d ^ b.toNat • col T b q
theorem series_eq (T : A.Transfer) (b : Bool) (q : A.Pt ρ)
    (p : (A.map ρ).Pt (.id qbar)) :
    (A.map ρ).taylor p (col T b q) =
      T.series b ((A.change ρ).pt (.id _) p) q := by
  simp [col, Transfer.series, taylor_smul, smul_eq_C_mul, mul_comm]
theorem core_eq (T : A.Transfer) (b : Bool) (q : A.Fiber ρ c)
    (p : (A.map ρ).Fiber (.id qbar) c) :
    (A.map ρ).taylor p.val (cleared T b q.val) =
      core T b ((A.change ρ).fiber (.id _) c p) q := by
  rw [cleared, Algebra.smul_def, map_pow, map_mul, map_pow,
    fiber_taylor_poly, series_eq]; rfl
theorem membership [CharZero k] (F : Frames A) (b : Bool) (q : A.Pt ρ) :
    cleared (mk F) b q ∈ (A.map ρ).W (degree (L.map ρ)) := by
  let u := A.change ρ
  rw [cleared, col, Finset.smul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [smul_comm]
  refine Submodule.smul_mem _ _ ?_
  cases b
  · simp only [Bool.toNat_false, pow_zero, one_smul]
    change u (F i) ∈ _
    rw [← u.frame_apply]
    refine (A.map ρ).W_mono ?_ ((u.frame F).mem_W i)
    have := (u.frame F).wt_le i
    unfold degree; omega
  · have h := (u.frame F).d_traceDual_W i
    rw [u.frame_toBasis, u.traceDual, u.basis_apply] at h
    rw [Bool.toNat_true, pow_one]
    exact (A.map ρ).W_mono (by unfold degree; omega) h
public def fk (M : Line qbar) (c : qbar) (i : Fin (degree M+1)) :=
  coeff i.val (factor M c)
public def primary (M : Line qbar) (c : qbar) (N : ℝ) : ℝ :=
  let d : ℝ := degree M + 1
  d * (log 2 + (d + N) +
    (d * (Echelon.expense N + 2 * log 2) + affineHeight (fk M c)))
theorem cheap_seed [CharZero k] {T : Cover L} (hs : A.SplitBy T) (hT : T.Regular)
    (a : k) (ha : L.d.eval₂ ρ (ρ a) ≠ 0)
    {N : ℝ}
    (cost : RCost.jetCost (A.map ρ) (ρ a) (degree (L.map ρ)) (2*degree (L.map ρ)+1) ≤ N)
    (dim : (Module.finrank qbar ((A.map ρ).W (degree (L.map ρ))) : ℝ) ≤ N)
    (da : (A.deg : ℝ) ≤ N) (dt : (T.deg : ℝ) ≤ N) :
    ∃ F : Frames A, affineHeight (seed (mk F) ρ (ρ a)) ≤ primary (L.map ρ) (ρ a) N := by
  let M := L.map ρ
  let c := ρ a
  let d := degree M
  have hc : M.d.eval c ≠ 0 := (Polynomial.eval_map _ _).trans_ne ha
  obtain ⟨F,l,bl,hl⟩ := Economy.economical (A.change ρ) a hs hT hc (Nat.le_succ _) cost dim dt
  have fin := Set.finite_range (fk M c)
  have arch := Emb.budget_arch (K := qbar)
    (show 0 ≤ log 2 + (((d : ℝ)+1) + A.deg) from
      add_nonneg (log_nonneg (by norm_num)) (by positivity))
  refine ⟨F, ((arch.add (bl.add (Emb.budget_logsAff fin))).mul
    (by positivity : 0 ≤ (d : ℝ)+1)).mono ?_ |>.aff ?_⟩
  · dsimp [primary]; gcongr
  rintro v ⟨b,r,p,i⟩
  have nl := bl.nonneg v
  have na := v.logsAff_nonneg fin
  refine recurrence F ha v (add_nonneg nl na) d ?_ ?_ b r p _ (Nat.le_of_lt_succ i.isLt)
  · exact fun n hn => (v.abv_le_exp_logsAff fin ⟨n, Nat.lt_succ_of_le hn⟩).trans
      (exp_le_exp.mpr (le_add_of_nonneg_left nl))
  · intro p q n hn
    obtain ⟨p,rfl⟩ := ((A.change ρ).fiber (.id _) c).surjective p
    rw [← core_eq, cleared, Bool.toNat_false, pow_zero, one_smul]
    refine le_trans ?_ (exp_le_exp.mpr (le_add_of_nonneg_right na))
    refine hl v _ ?_ (p, ⟨n,Nat.lt_succ_of_le hn⟩)
    intro s
    change v.abv (s.val (col (mk F) false q.val)) ≤ 1
    rw [← (A.map ρ).constantCoeff_taylor, series_eq, Transfer.constantCoeff_series]
    change v.abv ((mk F).K false ((A.change ρ).fiber (.id _) c s).val q.val) ≤ _
    rw [Transfer.K_same]
    split <;> simp
variable [NumberField k]
public def bill (F : Frames A) (ρ : k →+* qbar) (a : k) :=
  affineHeight (seed (mk F) ρ (ρ a))
theorem orbit (F : Frames A) (a : k) (v : Emb qbar) (i) :
    v.abv (seed (mk F) ρ (ρ a) i) ≤ exp ((Module.finrank ℚ k : ℝ) * bill F ρ a) := by
  let E := ρ.toRatAlgHom.fieldRange
  have he : Module.finrank ℚ k = E.fixingSubgroup.index :=
    ρ.toRatAlgHom.equivFieldRange.toLinearEquiv.finrank_eq.trans
      E.finrank_eq_fixingSubgroup_index
  have : E.fixingSubgroup.FiniteIndex := ⟨by rw [← he]; exact Module.finrank_pos.ne'⟩
  rw [he]
  refine v.abv_le_index (Set.finite_range _) _ ?_ i
  rintro g hg ⟨b,p,q,j⟩
  let σ := g.toAlgHom.toRingHom
  have fix (x) : σ (ρ x) = ρ x :=
    (IntermediateField.mem_fixingSubgroup_iff ..).mp hg _ ⟨x,rfl⟩
  have comp : σ.comp ρ = ρ := RingHom.ext fix
  let e := A.mapFiberOf σ comp (fix a)
  refine ⟨⟨b,e p,e q,j⟩,?_⟩
  dsimp only [seed]
  change _ = σ _
  have fm : PowerSeries.map σ (factor (L.map ρ) (ρ a)) = factor (L.map ρ) (ρ a) := by
    ext n : 1
    simp only [factor, coeff_map, Polynomial.coeff_coe]
    change σ ((Polynomial.taylor _ (L.d.map ρ)).coeff _) = _
    rw [← Polynomial.coeff_map, Polynomial.map_taylor, fix, Polynomial.map_map, comp]
    rfl
  rw [← coeff_map]
  unfold core
  rw [map_mul (PowerSeries.map σ), map_pow (PowerSeries.map σ), fm,
    Transfer.map_series_of _ σ b _ _ (e p).val (e q).val]
    <;> exact fun _ => (mapFiberOf_apply ..).symm
variable (F : Frames A) (ρ) (a : k)
theorem norm_bound {v : Emb qbar} {l : ℝ} (wa : (A.map ρ).Window (ρ a) v l)
    {m : ℝ} (h : ∀ i, v.abv (seed (mk F) ρ (ρ a) i) ≤ exp m)
    (b : Bool) (q : A.Fiber ρ (ρ a)) :
    (A.map ρ).spectral v.hom (cleared (mk F) b q.val) ≤
      Real.exp ((degree (L.map ρ)+1) * l + m) := by
  rw [exp_add]
  refine wa.bound (membership F b _) (exp_nonneg _) ?_
  rintro ⟨p,j⟩
  rw [jets_apply, core_eq]
  exact h ⟨b,_,q,j⟩
theorem height_bound (Z : Finset qbar) {l : Emb qbar → ℝ} {H : ℝ}
    (bud : Emb.Budget l H)
    (wa : ∀ v, (A.map ρ).Window (ρ a) v (l v))
    (w : ∀ x ∈ Z, (L.map ρ).d.eval x ≠ 0 → ∀ v, (A.map ρ).Window x v (l v))
    (m : ℕ) :
    affineHeight ((mk F).coeffs ρ a Z m) ≤
      (2*degree (L.map ρ)+3+m)*H + bill F ρ a := by
  have fin := Set.finite_range (seed (mk F) ρ (ρ a))
  refine ((bud.mul (by positivity : 0 ≤ 2*(degree (L.map ρ) : ℝ)+3+m)).add
    (Emb.budget_logsAff fin)).aff ?_
  rintro v ⟨⟨x,p⟩,q,b,i⟩
  obtain ⟨p,rfl⟩ := ((A.change ρ).fiber (.id _) x.val).surjective p
  have ord := ((A.map ρ).eval_isUnit p.val).ne_zero
  rw [p.property] at ord
  change v.abv (coeff _ ((mk F).series b ((A.change ρ).pt _ p.val) q.val)) ≤ _
  rw [← series_eq]
  refine ((w _ x.property ord v).clearing (membership F b q.val) p i).trans ?_
  refine (mul_le_mul_of_nonneg_left (norm_bound ρ F a (wa v)
    (v.abv_le_exp_logsAff fin) b q) (exp_nonneg _)).trans ?_
  rw [← exp_add, exp_le_exp, ← add_assoc, ← add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (bud.nonneg v)) le_rfl
  have hi : (i.val : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  cases b <;> simp <;> linarith
public def front (L : Line k) : ℝ :=
  let x := L.d.leadingCoeff⁻¹
  (minpoly ℚ x).natDegree * height x
lemma front_nonneg : 0 ≤ front L :=
  mul_nonneg (Nat.cast_nonneg _) (height_nonneg _)
theorem arch_bound {l : Emb qbar → ℝ} {C : ℝ}
    (wa : ∀ v, (A.map ρ).Window (ρ a) v (l v))
    (wl : ∀ v, v.base = none → l v ≤ C)
    (ι : k →+* ℂ) (b : Bool) (p : A.Pt ι) (q : A.Fiber ι (ι a))
    {R : ℝ} (hR : 0 ≤ R)
    (hp : ‖A.z p‖ ≤ exp R)
    (hd : ∀ z ∈ L.poles ι, exp (-R) ≤ ‖A.z p - z‖) :
    ‖(mk F).K b p q.val‖ ≤
      exp (front L + (degree (L.map ρ)+1)*C + Module.finrank ℚ k * bill F ρ a +
        (degree (L.map ρ)+(L.d.natDegree : ℝ)) * R) := by
  have den : (‖L.d.eval₂ ι (A.z p)‖^b.toNat)⁻¹ ≤ exp (front L + L.d.natDegree * R) := by
    cases b
    · simp only [Bool.toNat_false, pow_zero, inv_one]
      exact one_le_exp (add_nonneg front_nonneg (by positivity))
    · rw [Bool.toNat_true, pow_one, exp_add, exp_nat_mul]
      refine (L.inv_norm_eval_d_le ι (exp_pos R) _
        (by simpa [dist_eq_norm, exp_neg] using hd)).trans ?_
      rw [← norm_inv, ← map_inv₀]
      exact mul_le_mul_of_nonneg_right (norm_map_le ..) (by positivity)
  have ne := norm_ne_zero_iff.mpr (A.eval_isUnit p).ne_zero
  rw [← inv_mul_cancel_left₀ (pow_ne_zero b.toNat ne) ‖(mk F).K b p q.val‖]
  obtain ⟨σ,rfl⟩ := Emb.exists_comp_eq ρ ι
  obtain ⟨q,rfl⟩ := (A.mapFiber (ι := ρ) (x := ρ a) σ).surjective q
  obtain ⟨p,rfl⟩ := ((A.change ρ).pt σ).surjective p
  have eq : (mk F).K b ((A.change ρ).pt σ p) (A.mapFiber σ q).val =
      p (col (mk F) b q.val) := by
    simp [Transfer.K,col,Sol.map_smul,mul_comm]
  refine (mul_le_mul_of_nonneg_right den (by positivity)).trans ?_
  rw [eq, Change.z_pt, ← (A.change ρ).line.eval₂_d, ← norm_pow_poly_smul]
  let v : Emb qbar := ⟨none,σ⟩
  have y := ((A.map ρ).spectralBounds_complex σ).growth (membership F b q.val) p
  rw [Change.z_pt] at hp
  have z := y.trans (mul_le_mul (norm_bound ρ F a (wa v) (orbit F a v) b q)
    (pow_le_pow_left₀ (by positivity) (max_le (one_le_exp hR) hp) _) (by positivity)
    (exp_nonneg _))
  refine (mul_le_mul_of_nonneg_left z (exp_nonneg _)).trans ?_
  rw [← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (wl v rfl)
    (show 0 ≤ (degree (L.map ρ):ℝ) + 1 by positivity)]
public def Poly (f : ℝ → ℝ) := ∃ n : ℕ, ∀ x, 2 ≤ x → |f x| ≤ x^n
namespace Poly
variable {f g : ℝ → ℝ}
theorem const (a : ℝ) : Poly (fun _ => a) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt |a| (by norm_num : (1:ℝ) < 2)
  exact ⟨n, fun _ h => hn.le.trans (pow_le_pow_left₀ (by norm_num) h _)⟩
theorem id : Poly (fun x => x) :=
  ⟨1, fun x hx => by rw [pow_one, abs_of_pos (by linarith)]⟩
theorem add (hf : Poly f) (hg : Poly g) : Poly (fun x => f x + g x) := by
  obtain ⟨m,hm⟩ := hf
  obtain ⟨n,hn⟩ := hg
  refine ⟨m+n+1, fun x hx => ?_⟩
  have h : 1 ≤ x := by linarith
  rw [pow_succ']
  refine (abs_add_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hx
    (pow_nonneg (zero_le_one.trans h) (m+n))))
  rw [two_mul]
  exact add_le_add ((hm x hx).trans (pow_le_pow_right₀ h (by omega)))
    ((hn x hx).trans (pow_le_pow_right₀ h (by omega)))
theorem mul (hf : Poly f) (hg : Poly g) : Poly (fun x => f x * g x) := by
  obtain ⟨m,hm⟩ := hf
  obtain ⟨n,hn⟩ := hg
  refine ⟨m+n, fun x hx => ?_⟩
  rw [abs_mul, pow_add]
  exact mul_le_mul (hm x hx) (hn x hx) (abs_nonneg _) (pow_nonneg (by linarith) _)
end Poly
public def size (A T : Cover L) := A.deg + (T.deg : ℝ) + 2
lemma seed_poly [RCost.DetCost] (ha : L.d.eval₂ ρ (ρ a) ≠ 0) :
    ∃ f, Poly f ∧ ∀ A T : Cover L, A.SplitBy T → T.Regular →
      ∃ F : Frames A, bill F ρ a ≤ f (size A T) := by
  obtain ⟨C,hC,h⟩ := RCost.DetCost.spec (L.map ρ) (ρ a)
    ((Polynomial.eval_map _ _).trans_ne ha)
  let D := degree (L.map ρ)
  let N (x : ℝ) := C * x * x + x * (D+1)
  have pn : Poly N := ((Poly.const C).mul Poly.id |>.mul Poly.id).add
    (Poly.id.mul (Poly.const _))
  refine ⟨fun x => primary (L.map ρ) (ρ a) (N x), ?_, ?_⟩
  · dsimp only [primary, Echelon.expense]
    repeat' first | exact pn | exact Poly.const _ | apply Poly.add | apply Poly.mul
  intro A T hs hT
  specialize h _ _ (hs.map ρ) (hT.map ρ) D le_rfl (by unfold D degree; omega)
    (2*D+1) (by omega) (by unfold D degree; omega)
  rw [(A.change ρ).deg, (T.change ρ).deg] at h
  have hd := (A.map ρ).frame.finrank_W_le D
  rw [(A.change ρ).deg, show ((D : ℤ)+1).toNat = D+1 by omega] at hd
  let x := size A T
  have da : (A.deg : ℝ) ≤ x := by unfold x size; linarith
  have dt : (T.deg : ℝ) ≤ x := by unfold x size; linarith
  have hx : 1 ≤ x := by unfold x size; linarith
  have x0 := zero_le_one.trans hx
  have C0 := zero_le_one.trans hC
  have dim : x * (D+1) ≤ N x := le_add_of_nonneg_left (by positivity)
  have xn : x ≤ N x := (le_mul_of_one_le_right x0 (by simp : (1:ℝ) ≤ D+1)).trans dim
  refine cheap_seed hs hT a ha ?_ ?_ (da.trans xn) (dt.trans xn)
  · exact h.trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left da C0) (log_le_self x0) (log_nonneg hx)
      (mul_nonneg C0 x0)).trans (le_add_of_nonneg_right (by positivity)))
  · exact le_trans (by exact_mod_cast hd)
      ((mul_le_mul_of_nonneg_right da (by positivity : (0:ℝ) ≤ D+1)).trans dim)
end OAI.NumberTheory.Transcendence.Curves.Cover.TransferProof
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open TransferProof Arith Real
theorem HasTransferQuant.assemblyStep [WindowKit] [RCost.DetCost] :
    HasTransferQuant := by
  classical
  intro k _ _ L ρ a ha Z
  have ha' : L.d.eval₂ ρ (ρ a) ≠ 0 := by simpa using ha
  obtain ⟨f,pf,cheap⟩ := seed_poly ρ a ha'
  obtain ⟨C,hC,w⟩ := WindowKit.family (L.map ρ) (insert (ρ a) Z)
  let D : ℝ := degree (L.map ρ)
  let arch (x) := front L + (D+1)*C + Module.finrank ℚ k * f x
  let fee (x) := (2*D+3) * (C*x) + f x
  let H x := 1 + arch x + fee x
  have poly : TransferProof.Poly H :=
    TransferProof.Poly.add (TransferProof.Poly.add (TransferProof.Poly.const 1) (TransferProof.Poly.add (TransferProof.Poly.const (front L + (D+1)*C)) (TransferProof.Poly.mul (TransferProof.Poly.const (Module.finrank ℚ k : ℝ)) pf))) (TransferProof.Poly.add (TransferProof.Poly.mul (TransferProof.Poly.const (2*D+3)) (TransferProof.Poly.mul (TransferProof.Poly.const C) TransferProof.Poly.id)) pf)
  obtain ⟨n,p⟩ := poly
  obtain ⟨t,ht⟩ := exists_nat_gt (max C (D+L.d.natDegree))
  let b := n+t
  have hb : max C (D+L.d.natDegree) ≤ b := ht.le.trans (Nat.cast_le.mpr (Nat.le_add_left ..))
  obtain ⟨cb,db⟩ := max_le_iff.mp hb
  refine ⟨b, by exact_mod_cast hC.trans cb, ?_⟩
  intro A T hs hT
  let x := size A T
  have x2 : 2 ≤ x := by unfold x size; linarith
  have x1 : 1 ≤ x := by linarith
  have x0 := zero_le_one.trans x1
  obtain ⟨F,hF⟩ := cheap _ _ hs hT
  have f0 : 0 ≤ f x := (affineHeight_nonneg _).trans hF
  have budget := (hs.map ρ).budget (hT.map ρ)
  rw [(T.change ρ).deg] at budget
  obtain ⟨l,cost,loss,win⟩ := w T.deg
  have C0 := zero_le_one.trans hC
  have cost' := cost.mono (mul_le_mul_of_nonneg_left (show log (T.deg+2) ≤ log x by
    apply log_le_log (by positivity); unfold x size; linarith) C0)
  have wa := win (ρ a) (Finset.mem_insert_self ..)
    ((Polynomial.eval_map _ _).trans_ne ha') budget
  have D0 : 0 ≤ D := Nat.cast_nonneg _
  have fL : 0 ≤ front L := front_nonneg
  have h1 : 0 ≤ arch x := by unfold arch; positivity
  have h2 : 0 ≤ fee x := by unfold fee; positivity
  refine ⟨H x, by unfold H; linarith,
    fun _ => (le_abs_self _).trans ((p _ x2).trans (pow_le_pow_right₀ x1 (Nat.le_add_right ..))),
    TransferProof.mk F, ?_, ?_⟩
  · intro m
    refine (height_bound ρ F a Z cost' wa (fun y hy hz =>
      win y (Finset.mem_insert_of_mem hy) hz budget) m).trans ?_
    rw [add_mul, add_right_comm]
    refine add_le_add ?_ ?_
    · refine (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (log_le_self x0) C0) (by positivity)) hF).trans ?_
      exact le_add_of_nonneg_left (add_nonneg zero_le_one h1)
    · rw [← mul_assoc, mul_comm _ C]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cb (Nat.cast_nonneg _))
        (log_nonneg x1)
  · intro ι side p q R hR hp hd
    refine (arch_bound ρ F a wa loss ι side p q hR hp hd).trans (exp_le_exp.mpr
      (add_le_add ?_ (mul_le_mul_of_nonneg_right db hR)))
    refine (add_le_add_right (mul_le_mul_of_nonneg_left hF (by positivity)) _).trans ?_
    change arch x ≤ 1 + arch x + fee x
    linarith only [h2]
theorem HasTransferQual.assemblyStep (h : HasTransferQuant) : HasTransferQual :=
  HasTransfer.mono h (fun _ => trivial)
end OAI.NumberTheory.Transcendence.Curves.Cover
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Transport.LoopDress ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Transport.Loop
open Curves Continuation MatrixApprox
open scoped Kronecker
variable {α β γ Y : Type*} {m n k : ℕ} {R R' : Type*}
public abbrev Wire (α Y : Type*) (m : ℕ) := (α × Y) × Fin m
public def swap : Wire α Y m ≃ (α × Fin m) × Y where
  toFun i := ((i.1.1,i.2),i.1.2)
  invFun i := ((i.1.1,i.2),i.1.2)
section
variable [CommRing R]
public def acts (α : Type*) [DecidableEq α] (m : ℕ) (C : Matrix Y Y R) :
    Matrix (Wire α Y m) (Wire α Y m) R :=
  (1 ⊗ₖ C) ⊗ₖ 1
section
variable [DecidableEq α]
lemma acts_swap (C : Matrix Y Y R) :
    acts α m C = ((1 : Matrix (α × Fin m) (α × Fin m) R) ⊗ₖ C).submatrix swap swap := by
  ext ⟨⟨i,i'⟩,k⟩ ⟨⟨j,j'⟩,l⟩
  by_cases h : i = j <;> by_cases g : k = l <;>
    simp [acts, swap, h, g]
lemma acts_mul [Fintype α] [Fintype Y] (C D : Matrix Y Y R) :
    acts α m (C * D) = acts α m C * acts α m D := by
  unfold acts
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp
lemma acts_one [DecidableEq Y] :
    acts α m (1 : Matrix Y Y R) = 1 := by
  simp [acts]
lemma map_acts [CommRing R'] (φ : R →+* R') (C : Matrix Y Y R) :
    (acts α m C).map φ = acts α m (C.map φ) := by
  simp [acts, map_kronecker]
end
open scoped PowerSeries
public def widen (Y : Type*) [DecidableEq Y]
    (S : Matrix (β × Fin m) (α × Fin n) R) :
    Matrix (Wire β Y m) (Wire α Y n) R :=
  (S ⊗ₖ (1 : Matrix Y Y R)).submatrix swap swap
section
variable [DecidableEq Y]
lemma widen_sub (S S' : Matrix (β × Fin m) (α × Fin n) R) :
    widen Y (S-S') = widen Y S - widen Y S' := by
  unfold widen
  rw [sub_kronecker]
  rfl
lemma widen_mul [Fintype β] [Fintype Y]
    (S : Matrix (γ × Fin k) (β × Fin m) R) (T : Matrix (β × Fin m) (α × Fin n) R) :
    widen Y (S * T) = widen Y S * widen Y T := by
  unfold widen
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, one_mul]
lemma widen_kron (P : Matrix β α R) (T : Matrix (Fin m) (Fin n) R) :
    widen Y (P ⊗ₖ T) = (P ⊗ₖ (1 : Matrix Y Y R)) ⊗ₖ T := by
  ext ⟨⟨_,_⟩,_⟩ ⟨⟨_,_⟩,_⟩
  exact mul_right_comm ..
lemma widen_jet (A : Matrix β α R⟦X⟧) :
    widen Y (jetMat m A) = jetMat m (A ⊗ₖ (1 : Matrix Y Y R⟦X⟧)) := by
  ext ⟨⟨i,i'⟩,k⟩ ⟨⟨j,j'⟩,l⟩
  by_cases h : i' = j' <;>
    simp [widen, swap, jetMat_apply', h]
lemma map_widen [CommRing R'] (φ : R →+* R')
    (S : Matrix (β × Fin m) (α × Fin n) R) :
    (widen Y S).map φ = widen Y (S.map φ) := by
  simp [widen, ← Matrix.submatrix_map, map_kronecker]
lemma acts_widen [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] [Fintype Y]
    (S : Matrix (β × Fin m) (α × Fin n) R) (C : Matrix Y Y R) :
    acts β m C * widen Y S = widen Y S * acts α n C := by
  rw [acts_swap, acts_swap, widen, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp
end
public def band (α : Type*) [DecidableEq α] (m : ℕ) (H : Matrix Y Y R⟦X⟧) :
    Matrix (Wire α Y m) (Wire α Y m) R :=
  jetMat m ((1 : Matrix α α _) ⊗ₖ H)
section
variable [DecidableEq α]
lemma map_band [CommRing R'] (φ : R →+* R') (H : Matrix Y Y R⟦X⟧) :
    (band α m H).map φ = band α m (H.map (PowerSeries.map φ)) := by
  simp [band, ← jetMat_map, map_kronecker]
lemma band_const (C : Matrix Y Y R) :
    band α m (C.map PowerSeries.C) = acts α m C := by
  rw [acts, ← jetMat_C]
  simp [band, map_kronecker]
lemma band_mul [Fintype α] [Fintype Y] (H K : Matrix Y Y R⟦X⟧) :
    band α m (H * K) = band α m H * band α m K := by
  simp [band, ← jetMat_mul, ← Matrix.mul_kronecker_mul]
end
variable [Fintype α] [Fintype β] [Fintype Y] [DecidableEq Y]
omit [Fintype α] in
lemma band_mul_jet [DecidableEq β]
    (J : Matrix β α R⟦X⟧) (H : Matrix Y Y R⟦X⟧) :
    band β m H * widen Y (jetMat m J) = jetMat m (J ⊗ₖ H) := by
  simp [band, widen_jet, ← jetMat_mul, ← Matrix.mul_kronecker_mul]
omit [Fintype β] in
lemma jet_mul_band [DecidableEq α]
    (J : Matrix β α R⟦X⟧) (H : Matrix Y Y R⟦X⟧) :
    widen Y (jetMat m J) * band α m H = jetMat m (J ⊗ₖ H) := by
  simp [band, widen_jet, ← jetMat_mul, ← Matrix.mul_kronecker_mul]
lemma band_mul_sheet [DecidableEq α] [DecidableEq β]
    (P : Matrix β α R) (H : Matrix Y Y R⟦X⟧) :
    band β m H * widen Y (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) R)) =
    widen Y (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) R)) * band α m H := by
  rw [← jetMat_C, band_mul_jet, jet_mul_band]
variable [DecidableEq α] [DecidableEq β]
public def enrich (H K : Matrix Y Y R⟦X⟧) (S : Matrix (β × Fin m) (α × Fin n) R) :=
  band β m K * widen Y S * band α n H
lemma map_enrich [CommRing R'] (φ : R →+* R')
    (H K : Matrix Y Y R⟦X⟧) (S : Matrix (β × Fin m) (α × Fin n) R) :
    (enrich H K S).map φ =
      enrich (H.map (PowerSeries.map φ)) (K.map (PowerSeries.map φ)) (S.map φ) := by
  simp [enrich, Matrix.map_mul, map_band, map_widen]
omit [DecidableEq Y] in
lemma acts_band {C : Matrix Y Y R} {H : Matrix Y Y R⟦X⟧}
    (h : Commute (C.map PowerSeries.C) H) :
    acts α m C * band α m H = band α m H * acts α m C := by
  rw [← band_const, ← band_mul, h.eq, band_mul]
lemma acts_enrich {H K : Matrix Y Y R⟦X⟧} {C : Matrix Y Y R}
    (h : Commute (C.map PowerSeries.C) H)
    (g : Commute (C.map PowerSeries.C) K)
    (S : Matrix (β × Fin m) (α × Fin n) R) :
    acts β m C * enrich H K S = enrich H K S * acts α n C := by
  rw [enrich, ← Matrix.mul_assoc, ← Matrix.mul_assoc, acts_band g,
    Matrix.mul_assoc (band β m K), acts_widen,
    ← Matrix.mul_assoc (band β m K), Matrix.mul_assoc, acts_band h, ← Matrix.mul_assoc]
end
section crop
public def crop (h : k ≤ m) (A : Matrix (β × Fin m) (α × Fin m) R) :
    Matrix (β × Fin k) (α × Fin k) R :=
  A.submatrix (Prod.map id (Fin.castLE h)) (Prod.map id (Fin.castLE h))
lemma crop_kron [CommRing R] (h : k ≤ m)
    (P : Matrix β α R) (T : Matrix (Fin m) (Fin m) R) :
    crop h (P ⊗ₖ T) = P ⊗ₖ (T.submatrix (Fin.castLE h) (Fin.castLE h)) :=
  rfl
lemma crop_wire [CommRing R] (h : k ≤ m) (P : Matrix β α R) :
    crop h (P ⊗ₖ 1) = P ⊗ₖ 1 := by
  rw [crop_kron, Matrix.submatrix_one _ (Fin.castLE_injective h)]
lemma through_crop [CommRing R] [Fintype α] [Fintype β]
    (h : k ≤ m) {A : Matrix (β × Fin m) (α × Fin m) R}
    {P : Matrix β β R} {Q : Matrix α α R}
    (hc : (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) R)) * A = A * (Q ⊗ₖ (1 : Matrix (Fin m) (Fin m) R))) :
    (P ⊗ₖ (1 : Matrix (Fin k) (Fin k) R)) * crop h A = crop h A * (Q ⊗ₖ (1 : Matrix (Fin k) (Fin k) R)) := by
  ext ⟨u,i⟩ ⟨v,j⟩
  simpa [crop, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_ite, ite_mul]
    using congrFun (congrFun hc (u, Fin.castLE h i)) (v, Fin.castLE h j)
end crop
section
open scoped PowerSeries
variable [CommRing R]
variable [Fintype α] [Fintype β] [Fintype Y]
variable [DecidableEq α] [DecidableEq β] [DecidableEq Y]
public def run (h : k ≤ m) (d : R)
    (H K : Matrix Y Y R⟦X⟧) (S : Matrix (β × Fin m) (α × Fin n) R) :
    Matrix (Wire β Y k) (Wire α Y k) R :=
  crop h (cut d (enrich H K S))
lemma map_run [CommRing R'] (φ : R →+* R') (h : k ≤ m) (d : R)
    (H K : Matrix Y Y R⟦X⟧) (S : Matrix (β × Fin m) (α × Fin n) R) :
    (run h d H K S).map φ =
      run h (φ d) (H.map (PowerSeries.map φ)) (K.map (PowerSeries.map φ)) (S.map φ) := by
  simp [run, crop, ← Matrix.submatrix_map, cut_map, map_enrich]
lemma acts_run (h : k ≤ m) (d : R)
    {H K : Matrix Y Y R⟦X⟧} {C : Matrix Y Y R}
    (h₁ : Commute (C.map PowerSeries.C) H)
    (h₂ : Commute (C.map PowerSeries.C) K)
    (S : Matrix (β × Fin m) (α × Fin n) R) :
    acts β k C * run h d H K S = run h d H K S * acts α k C := by
  apply through_crop
  rw [← acts]
  rw [cut, ← Matrix.mul_assoc, acts_enrich h₁ h₂, Matrix.mul_assoc, Matrix.mul_assoc]
  congr 1
  simp [acts, ← Matrix.mul_kronecker_mul]
end
section
variable [Fintype α] [Fintype β] [Fintype γ] [Fintype Y]
variable [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq Y]
variable {A : Finset ℂ} (s : System A γ) (t : System A Y)
public def tensorSystem : System A (γ × Y) where
  T p := s.T p ⊗ₖ t.T p
  refl x := by simp [s.refl, t.refl]
  trans p q := by rw [s.trans, t.trans, Matrix.mul_kronecker_mul]
  analytic x i j := (s.analytic x _ _).mul (t.analytic x _ _)
  analytic_rev x i j := (s.analytic_rev x _ _).mul (t.analytic_rev x _ _)
lemma H_tensorSystem (x) :
    (tensorSystem s t).H x = s.H x ⊗ₖ t.H x := by
  ext i j : 1
  exact taylorSeries_fun_mul (s.analytic x i.1 j.1) (t.analytic x i.2 j.2)
lemma I_tensorSystem (x) :
    (tensorSystem s t).I x = s.I x ⊗ₖ t.I x := by
  ext i j : 1
  exact taylorSeries_fun_mul (s.analytic_rev x i.1 j.1) (t.analytic_rev x i.2 j.2)
lemma enrich_full (m r : ℕ) (z : ℕ → U A) :
    enrich (t.H (z 0)) (t.I (z r)) (s.full m r z) = (tensorSystem s t).full m r z := by
  rw [enrich, System.full, System.full, H_tensorSystem, I_tensorSystem, widen_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc _ (widen Y (jetMat _ _)), jet_mul_band]
  rw [widen_mul, ← Matrix.mul_assoc, band_mul_jet, widen_kron, Matrix.one_kronecker_one]
lemma enrich_fullG (m r : ℕ) (z : ℕ → U A)
    (a : Matrix γ α ℂ) (b : Matrix β γ ℂ) :
    enrich (t.H (z 0)) (t.I (z r)) (s.fullG m r z a b) =
      (tensorSystem s t).fullG m r z (a ⊗ₖ 1) (b ⊗ₖ 1) := by
  rw [System.fullG, System.fullG, ← enrich_full]
  unfold enrich
  rw [widen_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (widen Y (a ⊗ₖ 1)), ← band_mul_sheet,
    widen_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, band_mul_sheet, widen_kron, widen_kron]
  simp only [Matrix.mul_assoc]
end
lemma lowRank_enrich
    [Field R] [Fintype α] [Fintype β] [Fintype Y]
    [DecidableEq α] [DecidableEq β] [DecidableEq Y]
    (H K : Matrix Y Y (PowerSeries R))
    {S S' : Matrix (β × Fin m) (α × Fin n) R}
    {w : ℝ} (h : LowRank w (S - S')) :
    LowRank (w * Fintype.card Y) (enrich H K S - enrich H K S') := by
  rw [enrich, enrich, ← Matrix.sub_mul, ← Matrix.mul_sub, ← widen_sub]
  apply LowRank.mul_right
  apply LowRank.mul_left
  exact (h.kronecker (LowRank.width (1 : Matrix Y Y R))).submatrix _ _
section span
lemma kron_mem {D : Set (Matrix β α ℂ)} {P : Matrix β α ℂ}
    (h : P ∈ D) (B : Matrix (Fin m) (Fin n) ℂ) :
    P ⊗ₖ B ∈ allowed m n D :=
  Submodule.subset_span ⟨P,h,B,rfl⟩
lemma allowed_mono {D D' : Set (Matrix β α ℂ)} (h : D ⊆ D') :
    allowed m n D ≤ allowed m n D' :=
  Submodule.span_mono (by rintro _ ⟨_,h₁,_,rfl⟩; exact ⟨_,h h₁,_,rfl⟩)
lemma allowed_mul [Fintype β]
    {D : Set (Matrix β α ℂ)} {D' : Set (Matrix γ β ℂ)} {D'' : Set (Matrix γ α ℂ)}
    (h : ∀ P ∈ D', ∀ Q ∈ D, P * Q ∈ D'')
    {A : Matrix (γ × Fin k) (β × Fin m) ℂ} {B : Matrix (β × Fin m) (α × Fin n) ℂ}
    (hA : A ∈ allowed k m D') (hB : B ∈ allowed m n D) :
    A * B ∈ allowed k n D'' := by
  induction hA using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ ih jh => rw [Matrix.add_mul]; exact add_mem ih jh
  | smul _ _ _ ih => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ ih
  | mem _ hp =>
    induction hB using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ ih jh => rw [Matrix.mul_add]; exact add_mem ih jh
    | smul _ _ _ ih => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ ih
    | mem _ hq =>
      obtain ⟨_,hp,_,rfl⟩ := hp
      obtain ⟨_,hq,_,rfl⟩ := hq
      rw [← Matrix.mul_kronecker_mul]
      exact kron_mem (h _ hp _ hq) _
lemma crop_allowed {D : Set (Matrix β α ℂ)} {A : Matrix (β × Fin m) (α × Fin m) ℂ}
    (hA : A ∈ allowed m m D) (h : k ≤ m) : crop h A ∈ allowed k k D := by
  induction hA using Submodule.span_induction with
  | zero => exact (allowed k k D).zero_mem
  | add _ _ _ _ ih jh => exact (allowed k k D).add_mem ih jh
  | smul c _ _ ih => exact (allowed k k D).smul_mem c ih
  | mem _ hp =>
    obtain ⟨_,hp,_,rfl⟩ := hp
    rw [crop_kron]
    exact kron_mem hp _
end span
section
lemma low_model [Fintype α] [DecidableEq α] (hk : k ≤ m)
    {F G : Matrix (β × Fin m) (α × Fin n) ℂ}
    {a e w w' j : ℝ} {D : Set (Matrix β α ℂ)} {P : Matrix β α ℂ} {d : ℂ}
    (h : HasModel a e w j D d P F) (hG : LowRank w' (G-F))
    {b : ℝ} (hb : 0 ≤ b) (hd : ‖d‖ ≤ Real.exp b) :
    ∃ M ∈ allowed k k D, MatSmall j (M - P ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) ∧
      Near (w+w') (e + (1+b)*m + Real.log (Fintype.card (α × Fin n))) (crop hk (cut d G)) M := by
  obtain ⟨_,_,M,hM,_,hJ,hF⟩ := h
  refine ⟨_, crop_allowed (cut_allowed hM d) hk, ?_, ?_⟩
  · rw [← crop_wire hk]; exact hJ.submatrix _ _
  have hN := (hF.symm.trans_lowRank (by simpa using hG.neg)).symm
  exact (cut_near hN hb hd).submatrix _ _
end
section padic
open PowerSeries
open Real (exp)
variable [NormedField R] [IsUltrametricDist R]
lemma disk_translateMat {d : R} (hd : ‖d‖ ≤ 1) : MatSmall 0 (translateMat m n d) := by
  intro i j
  rw [translateMat_apply, Real.exp_zero, norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_natCast_le_one ..)).trans (pow_le_one₀ (norm_nonneg _) hd)
variable {r : ℝ} [Fact (0 < r)]
private lemma small_copies (α : Type*) [DecidableEq α]
    {a : ℝ} {H : Matrix Y Y (Tate R r)} (h : MatSmall a H) :
    MatSmall a ((1 : Matrix α α _) ⊗ₖ H) := by
  intro i j
  rw [Matrix.kroneckerMap_apply, Matrix.one_apply]
  split
  · rw [one_mul]; exact h _ _
  rw [zero_mul, norm_zero]; exact Real.exp_nonneg _
private lemma small_band (α : Type*) [DecidableEq α]
    {a t : ℝ} (ht : 0 ≤ t) (hr : Real.exp (-(t/10)) ≤ r)
    {H : Matrix Y Y (Tate R r)} (h : MatSmall a H) (m : ℕ) :
    MatSmall (a + m * (t/10)) (band α m (H.map Tate.forget)) := by
  simpa [band, map_kronecker] using TateJet.small hr (by positivity) (small_copies α h) m
variable [Fintype α] [Fintype β] [Fintype Y] [DecidableEq α] [DecidableEq β] [DecidableEq Y]
variable {a t : ℝ} {P : Matrix β α R} {d : R}
variable [CompleteSpace R]
private lemma shift_sheet
    (ht : 0 ≤ t) (hr : Real.exp (-(t/10)) ≤ r) (hr₁ : r ≤ 1)
    (hd : ‖d‖ ≤ r) (hdt : ‖d‖ ≤ Real.exp (-t)) (hP : MatSmall 0 P)
    {H : Matrix Y Y (Tate R r)} (h : MatSmall a H) (hn : n = 2*m) :
    Near 0 (a + (t/10)*n - t*(n-m))
      (widen Y (P ⊗ₖ translateMat m n d) * band α n (H.map Tate.forget))
      (band β m ((H.map (Tate.translate hd)).map Tate.forget) *
       widen Y (P ⊗ₖ translateMat m n d)) := by
  have hw : widen Y (P ⊗ₖ translateMat m n d) =
      widen Y (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) R)) *
      ((1 : Matrix (α × Y) (α × Y) R) ⊗ₖ translateMat m n d) := by
    simp [widen_kron, ← Matrix.mul_kronecker_mul]
  rw [hw, Matrix.mul_assoc, ← Matrix.mul_assoc (band β m _), band_mul_sheet,
    Matrix.mul_assoc, ← zero_add (a + _ - _)]
  refine Near.mul_left_ultra ?_ ?_
  · simpa [band, map_kronecker] using
      (TateJet.move hr hr₁ (by linarith) hd hdt (small_copies α h) (show m ≤ n by omega)).near
  · rw [widen_kron]
    exact ((hP.kronecker MatSmall.one).kronecker MatSmall.one).mono (by simp)
omit [Fact (0 < r)] [DecidableEq Y] [CompleteSpace R] in
private lemma compose_frame
    (K H : Matrix Y Y (Tate R r)) (D : Matrix Y Y R)
    (h : K * H = D.map (algebraMap R _)) :
    band β m (K.map Tate.forget) * band β m (H.map Tate.forget) =
      acts β m D := by
  rw [← band_mul, ← Matrix.map_mul, h, ← band_const]
  congr 1
omit [IsUltrametricDist R] [CompleteSpace R] in
private lemma exact_cut (P : Matrix β α R) (D : Matrix Y Y R) (d : R) (hmn : m ≤ n) :
    cut (-d) (acts β m D * widen Y (P ⊗ₖ translateMat m n d)) =
      (P ⊗ₖ D) ⊗ₖ 1 := by
  simp [cut, acts, widen_kron, ← Matrix.mul_kronecker_mul, translateMat_mul hmn]
lemma disk_run
    (ht : 0 ≤ t) (hr : Real.exp (-(t/10)) ≤ r) (hr₁ : r ≤ 1)
    (hd : ‖d‖ ≤ r) (hdt : ‖d‖ ≤ Real.exp (-t))
    (hn : n = 2*m) (hk : k ≤ m)
    (hP : MatSmall 0 P)
    {H K : Matrix Y Y (Tate R r)} (hH : MatSmall a H) (hK : MatSmall a K)
    {D : Matrix Y Y R} (hD : K * H.map (Tate.translate hd) = D.map (algebraMap R _))
    {w : ℝ} {S : Matrix (β × Fin m) (α × Fin n) R}
    (hS : Near w (-t*m) S (P ⊗ₖ translateMat m n d)) :
    Near (w * Fintype.card Y) (2*a - t/2*m)
      (run hk (-d) (H.map Tate.forget) (K.map Tate.forget) S)
      ((P ⊗ₖ D) ⊗ₖ 1) := by
  have hw : Near (w * Fintype.card Y) (-t*m)
      (widen Y S) (widen Y (P ⊗ₖ translateMat m n d)) := by
    rw [← add_zero (-t * _)]
    exact (hS.kronecker_right MatSmall.one).submatrix _ _
  have hw := hw.mul_right_ultra (small_band α ht hr hH n)
  have hm := shift_sheet ht hr hr₁ hd hdt hP hH hn
  rw [show a + t/10*n - t*(n-m) = -t*m + (a+n*(t/10))
      by rw [hn, Nat.cast_mul, Nat.cast_ofNat]; ring] at hm
  have he := (hw.trans_ultra hm).mul_left_ultra (small_band β ht hr hK m)
  rw [add_zero, ← Matrix.mul_assoc, ← Matrix.mul_assoc, compose_frame _ _ _ hD] at he
  rw [run, ← crop_wire hk, ← exact_cut P D d (show m ≤ n by omega)]
  have hb : ‖-d‖ ≤ 1 := by rw [norm_neg]; exact hd.trans hr₁
  unfold crop
  apply Near.submatrix
  refine (he.mul_right_ultra (MatSmall.one.kronecker (disk_translateMat hb))).mono le_rfl ?_
  rw [hn, Nat.cast_mul, Nat.cast_ofNat]
  nlinarith
end padic
section height
open Arith
open Real (log)
open scoped PowerSeries
variable [Field R] [CharZero R] [Algebra.IsAlgebraic ℚ R]
lemma height_widen (Y : Type*) [DecidableEq Y] {S : Matrix (β × Fin m) (α × Fin n) R}
    {a : ℝ} (h : SmallHeight a S) : SmallHeight a (widen Y S) := by
  rw [← add_zero a]
  exact (h.kronecker SmallHeight.one).submatrix _ _
lemma height_band (α : Type*) [DecidableEq α] [Finite Y] {H : Matrix Y Y R⟦X⟧} {a : ℝ}
    (h : affineHeight (fun t : (Y × Y) × Fin (m+1) =>
      PowerSeries.coeff t.2 (H t.1.1 t.1.2)) ≤ a) :
    SmallHeight a (band α m H) := by
  refine ⟨_, (Emb.budget_logsAff (Set.finite_range _)).mono h, fun v _ i j => ?_⟩
  simp only [band, jetMat_apply]
  split
  · rw [Matrix.kroneckerMap_apply, Matrix.one_apply]
    split
    · rw [one_mul]
      exact v.abv_le_exp_logsAff (Set.finite_range (fun t : (Y × Y) × Fin (m+1) =>
        PowerSeries.coeff t.2 (H t.1.1 t.1.2)))
        ((i.1.2,j.1.2),⟨i.2.val-j.2.val,by omega⟩)
    · rw [zero_mul, map_zero, map_zero]; exact Real.exp_nonneg _
  rw [map_zero]; exact Real.exp_nonneg _
lemma height_run
    [Fintype α] [Fintype β] [Fintype Y] [DecidableEq α] [DecidableEq β] [DecidableEq Y]
    (hk : k ≤ m)
    {d : R} {H K : Matrix Y Y R⟦X⟧}
    {S : Matrix (β × Fin m) (α × Fin n) R} {a : ℝ}
    (hd : (1 + height d)*m ≤ a)
    (hH : SmallHeight a (band α n H))
    (hK : SmallHeight a (band β m K))
    (hS : SmallHeight a S)
    (ha : log (Fintype.card (Wire α Y n)) ≤ a)
    (hb : log (Fintype.card (Wire β Y m)) ≤ a) :
    SmallHeight (7*a) (run hk d H K S) := by
  refine SmallHeight.submatrix
    ((cut_height ((hK.mul (height_widen Y hS)).mul hH) d).mono ?_) _ _
  unfold Wire at *
  linarith
end height
end OAI.NumberTheory.Transcendence.Exponential.Transport.Loop
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Drive.Scale ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Drive
open Matrix MatrixApprox
variable {n d A c m : ℕ}
public structure Scale (n d A c m : ℕ) : Prop where
  n_ge : 2 ≤ n
  d_ge : 2 ≤ d
  a_ge : 2 ≤ A
  c_ge : 2 ≤ c
  m_ge : (n * d * A)^c ≤ m
public def budget (n d A c m : ℕ) : ℝ := c * m * Real.log ((n : ℝ) * d * A)
lemma two_pow_expand (p : ℕ) {x : ℕ} (hx : 2 ≤ x) : p * x ≤ x^(p+1) := by
  rw [pow_succ]
  gcongr
  exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hx _)
lemma exp_expand {x y p c C : ℕ} (hx : 1 ≤ x) (hy : y ≤ x^p) (hc : p * c ≤ C) :
    y^c ≤ x^C := calc
  _ ≤ (x^p)^c := Nat.pow_le_pow_left hy _
  _ = x^(p*c) := (pow_mul ..).symm
  _ ≤ x^C := Nat.pow_le_pow_right hx hc
namespace Scale
variable (s : Scale n d A c m)
include s
lemma base : 8 ≤ n * d * A :=
  Nat.mul_le_mul (Nat.mul_le_mul s.n_ge s.d_ge) s.a_ge
lemma two : 2 ≤ n * d * A := le_trans (by decide) s.base
lemma one : 1 ≤ n * d * A := le_trans (by decide) s.two
lemma log : 1 ≤ Real.log ((n : ℝ) * d * A) := by
  have h : (8 : ℝ) ≤ n * d * A := by exact_mod_cast s.base
  exact (Real.le_log_iff_exp_le (by positivity)).2 ((le_of_lt Real.exp_one_lt_three).trans
    (le_trans (by norm_num) h))
lemma cost : m ≤ budget n d A c m := by
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) s.c_ge)
  simpa [budget] using mul_le_mul (mul_le_mul_of_nonneg_right hc (show 0 ≤ (m : ℝ) by positivity))
    s.log zero_le_one (by positivity)
lemma sixtyfour : 64 ≤ m := by
  rw [show 64 = 8^2 by rfl]
  refine le_trans ?_ s.m_ge
  exact (Nat.pow_le_pow_left s.base _).trans (Nat.pow_le_pow_right s.one s.c_ge)
lemma room {t : ℕ} (ht : t + 1 ≤ c) : t * (n * d * A) ≤ m :=
  ((two_pow_expand t s.two).trans (Nat.pow_le_pow_right s.one ht)).trans s.m_ge
lemma shift_room {f : ℝ} {t : ℕ} (hf : f ≤ t) (ht : t + 2 ≤ c) :
    (d : ℝ) * (1 + f * A) ≤ m - 1 := by
  rw [le_sub_iff_add_le]
  calc
    _ ≤ (d : ℝ) * (1 + (t:ℝ) * A) + 1 := by gcongr
    _ ≤ _ := by
      norm_cast
      refine le_trans ?_ (s.room (t := t+1) ht)
      have h₁ : 1 ≤ d := le_trans (by decide) s.d_ge
      have h₂ : 1 ≤ n := le_trans (by decide) s.n_ge
      calc
        _ = d + 1 + t * (d*A) := by ring
        _ ≤ d * A + t * (d*A) := by
          gcongr 1
          exact (show d + 1 ≤ d * 2 by omega).trans (Nat.mul_le_mul_left _ s.a_ge)
        _ = (t+1) * (1*d*A) := by ring
        _ ≤ _ := by gcongr
lemma degree : 4 * d ≤ m := calc
  _ = 1 * (2*d*2) := by ring
  _ ≤ 1 * (n*d*A) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ s.n_ge) s.a_ge)
  _ ≤ m := s.room s.c_ge
lemma expand {y p C : ℕ} (hy : y ≤ (n*d*A)^p) (hc : p*C ≤ c) : y^C ≤ m :=
  (exp_expand s.one hy hc).trans s.m_ge
lemma pay {y : ℝ} {p C : ℕ} (hy0 : 0 < y)
    (hy : y ≤ ((n:ℝ)*d*A)^p) (hc : p*C ≤ c) :
    C * m * Real.log y ≤ budget n d A c m := calc
  _ ≤ C * m * (p * Real.log ((n:ℝ)*d*A)) :=
    mul_le_mul_of_nonneg_left (by simpa [Real.log_pow] using Real.log_le_log hy0 hy) (by positivity)
  _ = ((p:ℝ)*C) * m * Real.log ((n:ℝ)*d*A) := by ring
  _ ≤ _ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))
      (zero_le_one.trans s.log)
lemma dim {h j : ℕ} (hh : h ≤ (n*A)^c) (hj : (j : ℝ) ≤ Real.exp d) :
    Real.log (↑(h*m*j : ℕ)) + 2 ≤ m := by
  have hm : (64 : ℝ) ≤ m := by exact_mod_cast s.sixtyfour
  have he : (m : ℝ) ≤ Real.exp ((m:ℝ)/4) := by
    rw [show (m:ℝ)/4 = m/8 + m/8 by ring, Real.exp_add]
    have h : (m:ℝ)/8 ≤ Real.exp ((m:ℝ)/8) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    exact le_trans (by nlinarith only [hm]) (mul_self_le_mul_self (by positivity) h)
  have hd : (d : ℝ) ≤ (m:ℝ)/4 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<4), mul_comm]
    exact_mod_cast s.degree
  have hh' : h ≤ m :=
    hh.trans ((Nat.pow_le_pow_left (Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide) s.d_ge))) _).trans s.m_ge)
  rcases Nat.eq_zero_or_pos (h*m*j) with hz|hz
  · rw [hz, Nat.cast_zero, Real.log_zero]
    linarith only [hm]
  rw [← le_sub_iff_add_le, Real.log_le_iff_le_exp (by positivity)]
  push_cast
  calc
    _ ≤ Real.exp ((m:ℝ)/4) * Real.exp ((m:ℝ)/4) * Real.exp d :=
      mul_le_mul (mul_le_mul ((Nat.cast_le.mpr hh').trans he) he (by positivity) (by positivity))
        hj (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith only [hd, hm]
end Scale
variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
    {V : Vertex K ι} {D : Deck K ι n}
lemma Deck.Good.mono_cost [NeZero n] (h : D.Good V c A)
    (hA : 2 ≤ A) {c' : ℕ} (h' : c ≤ c') : D.Good V c' A := by
  have hn := NeZero.pos n
  exact { h with
    card := h.card.trans (Nat.pow_le_pow_right (by positivity) h')
    small := fun hB hBA i z => (h.small hB hBA i z).trans (Nat.pow_le_pow_right (by omega) h') }
lemma ready_of_runs {Q : Prop} (l : ℕ)
    (h : ∀ p : ℕ, 1 ≤ p → ∃ c : ℕ, 2 ≤ c ∧
     ∀ {n A : ℕ} [NeZero n], 2 ≤ n → 2 ≤ A → ∃ D : Deck K ι n,
       D.Good V c A ∧ (Q → D.threshold = 0) ∧
       ∀ {J : Type} [DecidableEq J] [Fintype J] {ρ : AGL ι ℂ →* Matrix J J ℂ}
         {d m : ℕ}, Scale n d A c m → D.threshold ≤ m → SmallRep d ρ →
         ∀ e : Engine V D ρ p A m (budget n d A c m),
           e.Shifts l (fun a => a.1)) :
    V.Ready Q := by
  intro k
  let p := l + k + 1
  have hp : 1 ≤ p := Nat.zero_lt_succ _
  obtain ⟨c, hc, h⟩ := h p hp
  have hc' : c ≤ (l+1) * c := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨_, hc.trans hc', ?_⟩
  intro n A _ hn hA
  obtain ⟨D, hg, ht, hr⟩ := h hn hA
  refine ⟨D, hg.mono_cost hA hc', ht, ?_⟩
  intro J _ _ d m ρ hd hm ht' hρ
  have s : Scale n d A c m :=
    ⟨hn, hd, hA, hc, (Nat.pow_le_pow_right (by positivity) hc').trans hm⟩
  have e : Engine V D ρ p A m (budget n d A c m) := by
    refine ⟨hp, le_trans (by decide) s.sixtyfour, s.cost, ?_, hg.move_add⟩
    simpa only [Deck.State, Fintype.card_prod, Fintype.card_fin] using s.dim hg.card hρ.card
  refine Engine.gate (hr s ht' hρ e) le_rfl ?_
  push_cast
  rw [mul_assoc ((l:ℝ)+1), mul_assoc ((l:ℝ)+1)]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    ((Nat.cast_nonneg' m).trans s.cost)
end OAI.NumberTheory.Transcendence.Drive
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Instructions.Scales ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Instructions
open Probe MatrixApprox
open Real (exp log)
public def delta (B : Board) : ℝ := ((B.b : ℝ)^500)⁻¹
public def cap (B : Board) : ℝ := (B.s : ℝ)^2
public def rate (B : Board) : ℝ := (B.s : ℝ)^3000000
public def bandwidth (B : Board) : ℝ := (B.b : ℝ)^3000
public def fee (D : ℝ) : ℝ := D ^ (0.0001 : ℝ)
public def prec (D : ℝ) : ℝ := D ^ (0.99 : ℝ)
public def share (B : Board) (D : ℝ) : ℝ := prec D / (2 * cap B)
public def tiny (B : Board) (D : ℝ) : ℝ := D / (B.b : ℝ)^600
public def anchor (B : Board) (k : B.Slot) : ℕ := k.val * B.stride
public structure Large (B : Board) : Prop extends B.Valid where
  s_large : (10000 : ℝ) ≤ B.s
public structure Ready (B : Board) (β : qbar) (w : ℕ) (D : ℝ) (P : ℕ) : Prop extends Large B where
  D_one : 1 ≤ D
  P_two : 2 ≤ P
  prec_P : 2 * prec D ≤ P
  prec_lower : 2 * D ^ (0.9 : ℝ) ≤ prec D
  fee_lower : D ^ (0.00001 : ℝ) + log P + log B.L + 5 ≤ fee D
  fee_share : fee D ≤ delta B * share B D
  fee_tiny : fee D ≤ tiny B D
  flat_bound (k) (n : ℕ) : n ≤ B.ib →
    ‖(β : ℂ)‖ * ((anchor B k + n : ℕ) : ℝ) * w ≤ tiny B D
  kernel_height : MatHeight (10 * D)
    (fun a : Fin (w+1) => Kernel.raw (anchor B) P (β * a.val))
  kernel_approx {a : ℕ} : a ≤ w →
    let z := (β : ℂ) * a
    let κ := Kernel.raw (anchor B) P z
    MatSmall D κ ∧
    Near (10 * rate B * P) (-(4 * rate B * D))
      (Kernel.twist (anchor B) P z κ) (Kernel.raw (anchor B) P 0)
variable {B : Board}
theorem bs_one : (1 : ℝ) ≤ B.s := by exact_mod_cast (NeZero.one_le : 1 ≤ B.s)
theorem bb_one : (1 : ℝ) ≤ B.b := by exact_mod_cast (NeZero.one_le : 1 ≤ B.b)
theorem bs_pos : 0 < (B.s : ℝ) := one_pos.trans_le bs_one
theorem bb_pos : 0 < (B.b : ℝ) := one_pos.trans_le bb_one
theorem rate_one : 1 ≤ rate B := one_le_pow₀ bs_one
theorem rate_pos : 0 < rate B := lt_of_lt_of_le one_pos rate_one
theorem cap_one : 1 ≤ cap B := one_le_pow₀ bs_one
theorem cap_pos : 0 < cap B := lt_of_lt_of_le one_pos cap_one
theorem delta_pos : 0 < delta B := inv_pos.mpr (pow_pos bb_pos _)
theorem bandwidth_pos : 0 < bandwidth B := pow_pos bb_pos _
theorem delta_le : delta B ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ bb_one)
namespace Large
variable (h : Large B)
include h
theorem L_b : (B.L : ℝ) ≤ B.b := by
  exact_mod_cast h.L_eq.le.trans h.b_low
theorem rate_sq : rate B ^ 2 ≤ B.L := by
  rw [rate, ← pow_mul, h.L_eq, Nat.cast_pow]
  exact pow_le_pow_right₀ bs_one (by decide)
theorem rate_b : rate B ≤ B.b :=
  (le_self_pow₀ rate_one (by decide : 2 ≠ 0)).trans (h.rate_sq.trans h.L_b)
theorem s_b : (B.s : ℝ) ≤ B.b :=
  (le_self_pow₀ bs_one (by decide : 3000000 ≠ 0)).trans h.rate_b
theorem b_large : (10000 : ℝ) ≤ B.b := h.s_large.trans h.s_b
theorem far : Kernel.Far (anchor B) := by
  have he : exp 20 ≤ (3 : ℝ)^20 := by
    rw [← mul_one (20 : ℝ), ← Nat.cast_ofNat, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have hb : exp 20 + 1 ≤ B.stride :=
    (add_le_add_left he 1).trans (by
      exact_mod_cast (show 3^20 + 1 ≤ 10^1000 by calc 3^20 + 1 ≤ 10^20 := by norm_num
        _ ≤ 10^1000 := Nat.pow_le_pow_right (by norm_num) (by norm_num)).trans h.stride_low)
  have step (k l : B.Slot) (hk : k < l) :
      (anchor B k : ℝ) + B.stride ≤ anchor B l := by
    unfold anchor
    exact_mod_cast (Nat.succ_mul k.val B.stride).symm.le.trans
      (Nat.mul_le_mul_right B.stride (Fin.mk_lt_mk.mp hk))
  intro k l hkl
  unfold Kernel.shift
  push_cast
  rcases lt_or_gt_of_ne hkl with hk | hk
  · exact le_trans (by linarith [step _ _ hk]) (neg_le_abs _)
  · exact le_trans (by linarith [step _ _ hk]) (le_abs_self _)
end Large
open Filter
private def jetOrder (D : ℝ) : ℕ := ⌈D / log D⌉₊
private theorem log_small {r : ℝ} (hr : 0 < r) (c : ℝ) :
    ∀ᶠ D : ℝ in atTop, c * log D ≤ D ^ r := by
  filter_upwards [eventually_ge_atTop 0,
    ((isLittleO_log_rpow_atTop hr).const_mul_left c).eventuallyLE] with D hD h
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hD r), Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h
private theorem pow_small {r s : ℝ} (h : r < s) (c : ℝ) :
    ∀ᶠ D : ℝ in atTop, c * D ^ r ≤ D ^ s := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_rpow_atTop (sub_pos.mpr h)).eventually (eventually_ge_atTop c)]
      with D hD h
  rw [Real.rpow_sub hD] at h
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hD r)).mp h
private theorem jetOrder_bound (c : ℝ) :
    ∀ᶠ D : ℝ in atTop,
      let P := jetOrder D
      2 ≤ P ∧ 2 * prec D ≤ P ∧ (P : ℝ) ≤ D ∧ c * P ≤ D ∧
        D ≤ 2 * P * log P ∧ P * log P ≤ 2 * D := by
  filter_upwards [eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2*c)),
    log_small (show (0:ℝ) < 1 - 0.99 by norm_num) 2]
    with D hD hL hc hlog
  have dp : 0 < D := one_pos.trans_le hD
  have lp : 0 < log D := by linarith
  let P := jetOrder D
  have h1 : 1 ≤ prec D := Real.one_le_rpow hD (by norm_num)
  have h2 : D ≤ P * log D := (div_le_iff₀ lp).mp (Nat.le_ceil _)
  have hp : 2 * prec D ≤ P := by
    rw [Real.rpow_sub dp, Real.rpow_one, ← prec, le_div_iff₀ (by linarith)] at hlog
    exact le_of_mul_le_mul_right (by linarith) lp
  have hP : (2:ℝ) ≤ P := by linarith
  have pp : 0 < (P:ℝ) := by linarith
  have hu : P * log D ≤ 2 * D := by
    have : (P:ℝ) - 1 ≤ D / log D :=
      sub_le_iff_le_add.mpr (Nat.ceil_lt_add_one (div_nonneg dp.le lp.le)).le
    rw [le_div_iff₀ lp] at this
    linarith [Real.log_le_self dp.le]
  have hPD : (P:ℝ) ≤ D := by linarith [mul_le_mul_of_nonneg_left hL pp.le]
  refine ⟨by exact_mod_cast hP, hp, hPD, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hc pp.le]
  · have hh : prec D ≤ P := by linarith
    have hl := Real.log_le_log (by linarith) hh
    rw [prec, Real.log_rpow dp] at hl
    have : log D ≤ 2 * log P := by linarith
    linarith [mul_le_mul_of_nonneg_left this pp.le]
  · exact (mul_le_mul_of_nonneg_left (Real.log_le_log pp hPD) pp.le).trans hu
private theorem approx_ev (h : Large B) (z : ℂ) :
    ∀ᶠ D : ℝ in atTop,
      let P := jetOrder D
      let κ := Kernel.raw (anchor B) P z
      MatSmall D κ ∧
      Near (10 * rate B * P) (-(4 * rate B * D))
        (Kernel.twist (anchor B) P z κ) (Kernel.raw (anchor B) P 0) := by
  obtain ⟨c, hc⟩ := Kernel.analytic_bounds h.far z
  filter_upwards [eventually_ge_atTop 0, jetOrder_bound c] with D hD hP
  obtain ⟨hp, _, _, hcp, hl, -⟩ := hP
  let N : ℕ := 10 * B.s^3000000 * jetOrder D
  have he : (N : ℝ) = 10 * rate B * jetOrder D := by simp [N, rate]
  refine ⟨(hc _ hp).1.mono hcp, ((hc _ hp).2 N).mono he.le ?_⟩
  rw [he]
  linarith [mul_le_mul_of_nonneg_right (rate_one (B := B)) hD,
    mul_le_mul_of_nonneg_left hl (rate_pos (B := B)).le]
private theorem fee_ev (B : Board) :
    ∀ᶠ D : ℝ in atTop,
      D ^ (0.00001 : ℝ) + log D + log B.L + 5 ≤ fee D ∧
      fee D ≤ delta B * share B D ∧
      fee D ≤ tiny B D := by
  filter_upwards [
    pow_small (show (0.00001 : ℝ) < 0.0001 by norm_num) 3,
    log_small (show 0 < (0.0001 : ℝ) by norm_num) 3,
    (tendsto_rpow_atTop (show 0 < (0.0001 : ℝ) by norm_num)).eventually
      (eventually_ge_atTop (3 * (log B.L + 5))),
    pow_small (show (0.0001 : ℝ) < 0.99 by norm_num) (2 * cap B / delta B),
    pow_small (show (0.0001 : ℝ) < 1 by norm_num) ((B.b : ℝ)^600)]
    with D h1 h2 h3 h4 h5
  unfold fee share prec tiny
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · rw [← mul_div_assoc, le_div_iff₀ (mul_pos (by norm_num) cap_pos)]
    rw [div_mul_eq_mul_div, div_le_iff₀ delta_pos] at h4
    linarith
  · rw [le_div_iff₀ (pow_pos bb_pos _), mul_comm]
    rwa [Real.rpow_one] at h5
theorem Large.ready (h : Large B) (β : qbar) (w : ℕ) :
    ∀ᶠ D in atTop, ∃ P, Ready B β w D P := by
  obtain ⟨c, hc⟩ := Kernel.height_bound (anchor B) (fun a : Fin (w+1) => β * a.val)
  have hf : ∀ᶠ D in atTop, ∀ k n, n ≤ B.ib →
      ‖(β : ℂ)‖ * ((anchor B k + n : ℕ) : ℝ) * w ≤ tiny B D :=
    eventually_all.mpr fun k =>
      (eventually_all_finite (Set.finite_Iic B.ib)).mpr fun n _ =>
        (tendsto_id.atTop_div_const (pow_pos bb_pos 600)).eventually (eventually_ge_atTop _)
  have ha := eventually_all.mpr fun a : Fin (w+1) => approx_ev h ((β : ℂ) * a.val)
  filter_upwards [eventually_ge_atTop 1, jetOrder_bound c,
    pow_small (show (0.9 : ℝ) < 0.99 by norm_num) 2, fee_ev B, hf, ha]
    with D hD hj he hfee hflat happ
  obtain ⟨hp, hP, hPD, hcp, _, hu⟩ := hj
  refine ⟨jetOrder D, h, hD, hp, hP, he, ?_, hfee.2.1, hfee.2.2, hflat,
    (hc _ hp).mono ?_, fun {a} ha => happ ⟨a, Nat.lt_succ_of_le ha⟩⟩
  · have hl := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hPD
    linarith only [hl, hfee.1]
  · linarith
namespace Large
variable (h : Large B)
include h
theorem log_slot : logCard B.Slot ≤ B.b := by
  rw [logCard, Nat.card_fin]
  exact (Real.log_le_self (Nat.cast_nonneg _)).trans h.L_b
theorem delta_col : delta B * B.c = 1 := by
  rw [delta, h.c_eq, Nat.cast_pow, inv_mul_cancel₀ (pow_pos bb_pos _).ne']
theorem port_col :
    logCard B.Slot + (B.b : ℝ)^2000 ≤ delta B * bandwidth B := by
  have h₁ := h.log_slot.trans (le_self_pow₀ bb_one (by decide : 2000 ≠ 0))
  calc
    _ ≤ (B.b : ℝ) ^ 2000 * B.b := by nlinarith [h.b_large, pow_pos (bb_pos (B := B)) 2000]
    _ ≤ (B.b : ℝ) ^ 2500 := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ bb_one (by decide)
    _ = _ := by
      rw [delta, bandwidth, eq_inv_mul_iff_mul_eq₀ (pow_pos bb_pos _).ne', ← pow_add]
theorem rank_col : rate B / (B.b : ℝ)^600 ≤ delta B := by
  rw [delta, ← one_div, div_le_div_iff₀ (pow_pos bb_pos _) (pow_pos bb_pos _), one_mul]
  calc
    _ ≤ (B.b : ℝ) * B.b^500 :=
      mul_le_mul_of_nonneg_right h.rate_b (pow_pos bb_pos _).le
    _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ bb_one (by decide)
theorem Nlower : 2 * (B.b : ℝ)^10599 ≤ B.N := by
  have hN := h.N_low
  rw [h.c_eq, h.r_eq] at hN
  push_cast at hN
  rwa [mul_assoc 2, ← pow_add, mul_assoc 2, ← pow_add] at hN
theorem port_last :
    cap B * bandwidth B ≤ √B.N / (B.s : ℝ)^30 := by
  rw [le_div_iff₀ (pow_pos bs_pos _)]
  apply Real.le_sqrt_of_sq_le
  calc
    _ ≤ ((B.b : ℝ)^2 * B.b^3000 * B.b^30)^2 := by
      unfold cap bandwidth
      gcongr <;> exact_mod_cast h.s_b
    _ ≤ (B.b : ℝ)^10599 := by
      rw [← pow_add, ← pow_add, ← pow_mul]
      exact pow_le_pow_right₀ bb_one (by decide)
    _ ≤ _ := (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans h.Nlower
theorem memory_last :
    logCard B.Slot + B.r * (B.b : ℝ)^200 ≤ B.N / (B.s : ℝ)^30 := by
  rw [h.r_eq, le_div_iff₀ (pow_pos bs_pos _)]
  push_cast
  rw [mul_assoc 2, ← pow_add]
  calc
    _ ≤ (B.b : ℝ)^10201 * B.b^30 := by
      gcongr
      · have hb := h.log_slot.trans (le_self_pow₀ bb_one (by decide : 10200 ≠ 0))
        rw [show 10000 + 200 = 10200 by rfl]
        linarith [mul_le_mul_of_nonneg_left (show (3:ℝ) ≤ B.b by linarith [h.b_large])
          (pow_pos (bb_pos (B := B)) 10200).le]
      · exact_mod_cast h.s_b
    _ ≤ (B.b : ℝ)^10599 := by rw [← pow_add]; exact pow_le_pow_right₀ bb_one (by decide)
    _ ≤ _ := (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans h.Nlower
theorem margin : cap B + 20 + (B.s : ℝ)^2000000 ≤ rate B := by
  have h₁ := le_self_pow₀ (bs_one (B := B)) (by decide : 2000000 ≠ 0)
  have h₂ : cap B ≤ (B.s : ℝ)^2000000 := pow_le_pow_right₀ bs_one (by decide)
  have h₃ := mul_le_mul_of_nonneg_left h.s_large (pow_pos (bs_pos (B := B)) 2000000).le
  apply le_trans _ (show (B.s : ℝ)^2000001 ≤ rate B from pow_le_pow_right₀ bs_one (by decide))
  linarith [h.s_large]
theorem cap_extra : cap B + 20 ≤ (B.s : ℝ)^200 := by
  have h₁ := mul_le_mul_of_nonneg_left h.s_large (cap_pos (B := B)).le
  apply le_trans _ (show (B.s : ℝ)^3 ≤ (B.s : ℝ)^200 from pow_le_pow_right₀ bs_one (by decide))
  rw [pow_succ, ← cap]
  linarith [cap_one (B := B)]
end Large
namespace Ready
variable {β : qbar} {w P : ℕ} {D : ℝ} (h : Ready B β w D P)
include h
theorem Dpos : 0 < D := one_pos.trans_le h.D_one
theorem rate_mul : D ≤ rate B * D := le_mul_of_one_le_left h.Dpos.le rate_one
theorem tiny_pos : 0 < tiny B D := div_pos h.Dpos (pow_pos bb_pos _)
theorem tiny_D : tiny B D ≤ D := div_le_self h.Dpos.le (one_le_pow₀ bb_one)
theorem fee_D : fee D ≤ D := h.fee_tiny.trans h.tiny_D
theorem fee_one : 1 ≤ fee D := Real.one_le_rpow h.D_one (by norm_num)
theorem prec_one : 1 ≤ prec D := Real.one_le_rpow h.D_one (by norm_num)
theorem prec_D : prec D ≤ D := by
  nth_rw 2 [← Real.rpow_one D]
  exact Real.rpow_le_rpow_of_exponent_le h.D_one (by norm_num)
theorem share_pos : 0 < share B D :=
  div_pos (one_pos.trans_le h.prec_one) (mul_pos (by norm_num) cap_pos)
theorem share_ge : fee D ≤ share B D :=
  h.fee_share.trans (mul_le_of_le_one_left h.share_pos.le delta_le)
theorem room :
    (B.b + 1000) * tiny B D ≤ delta B * D := by
  calc
    _ ≤ (B.b : ℝ)^100 * tiny B D := by
      refine mul_le_mul_of_nonneg_right ?_ h.tiny_pos.le
      exact le_trans (by nlinarith [h.b_large])
        (pow_le_pow_right₀ bb_one (by decide : 2 ≤ 100))
    _ = _ := by
      rw [tiny, delta, show 600 = 100 + 500 by rfl, pow_add,
          mul_comm (_ ^ 100) (_ ^ 500), ← div_div, mul_div_cancel₀ _ (pow_pos bb_pos _).ne',
          inv_mul_eq_div]
theorem room' : 1000 * tiny B D ≤ delta B * D :=
  (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left bb_pos.le) h.tiny_pos.le).trans h.room
theorem tiny_D' : 1000 * tiny B D ≤ D :=
  h.room'.trans (mul_le_of_le_one_left h.Dpos.le delta_le)
end Ready
end OAI.NumberTheory.Transcendence.Exponential.Instructions
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arc.Arithmetic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arc
open Matrix Groups MatrixApprox Arith Curves.Continuation
open scoped Kronecker MvPolynomialNorm
variable {ι J : Type} [DecidableEq ι] [Fintype ι]
    [DecidableEq J] [Fintype J]
    {k c n a m d : ℕ} [NeZero n]
    {t : Transition ι} {h h' : Hol ι} {p : Poly ι J}
public abbrev Index (ι : Type) [DecidableEq ι] [Fintype ι] (n : ℕ) (J : Type) (m : ℕ) :=
  (Sheet ι n × J) × Fin m
variable (R : Realization t h h' k c n a m)
public def Realization.square (p : Poly ι J) : Matrix (Index ι n J m) (Index ι n J m) qbar :=
  cut t.delta (sandwich p h h' R.F)
lemma Light.map (hh : Light t c h) (σ : GK t.K) :
    GeneralLinearGroup.map (PowerSeries.map ((σ : GQ).toAlgHom.toRingHom)) h = h := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply PowerSeries.ext
  intro l
  change PowerSeries.coeff l (PowerSeries.map (σ : GQ).toAlgHom.toRingHom (h.val i j)) = _
  rw [PowerSeries.coeff_map]
  exact (mem_GK _).mp σ.property _ (hh.inField (false,i,j) l)
section
variable {S I I' J₀ J' H : Type*} [CommSemiring S]
lemma onLast_perm [DecidableEq H] (e : Equiv.Perm H) (M : Matrix (I × J₀) (I' × J') S) :
    (onLast H M).submatrix (Equiv.prodCongr (Equiv.prodCongr e (.refl _)) (.refl _))
      (Equiv.prodCongr (Equiv.prodCongr e (.refl _)) (.refl _)) = onLast H M := by
  ext
  simp [onLast_apply]
lemma onSides_perm [DecidableEq H] (e : Equiv.Perm I) (f : Equiv.Perm I')
    (M : Matrix (I × J₀) (I' × J') S) :
    (onSides H M).submatrix (Equiv.prodCongr (Equiv.prodCongr e (.refl _)) (.refl _))
      (Equiv.prodCongr (Equiv.prodCongr f (.refl _)) (.refl _)) =
        onSides H (M.submatrix (Equiv.prodCongr e (.refl _)) (Equiv.prodCongr f (.refl _))) := by
  ext
  rw [submatrix_apply, onSides_apply, onSides_apply]
  rfl
lemma cut_perm [DecidableEq I'] [Fintype I'] {l : ℕ} (z : S)
    (M : Matrix (I × Fin m) (I' × Fin l) S) (e : Equiv.Perm I) (f : Equiv.Perm I') :
    (cut z M).submatrix (Equiv.prodCongr e (.refl _)) (Equiv.prodCongr f (.refl _)) =
      cut z (M.submatrix (Equiv.prodCongr e (.refl _)) (Equiv.prodCongr f (.refl _))) := by
  rw [cut, cut, ← submatrix_mul_equiv _ _ _ (Equiv.prodCongr f (.refl _))]
  congr 1
  ext
  simp [one_apply]
end
public def Endpoint.perm (x : Endpoint ι) (σ : GQ) : Equiv.Perm (Index ι n J m) :=
  Equiv.prodCongr (Equiv.prodCongr (Equiv.mulLeft (x.orient σ n)) (.refl _)) (.refl _)
lemma Realization.sandwich_invariant (hh : Light t c h) (hh' : Light t c h')
    (σ : GK t.K) :
    (sandwich p h h' R.F).map (σ : GQ).toAlgHom.toRingHom =
      (sandwich p h h' R.F).submatrix (t.dst.perm σ) (t.src.perm σ) := by
  rw [map_sandwich, hh.map, hh'.map, sandwich,
    ← submatrix_mul_equiv _ _ _ (t.src.perm σ),
    ← submatrix_mul_equiv _ _ _ (t.dst.perm σ)]
  unfold Endpoint.perm
  rw [onLast_perm, onLast_perm, onSides_perm]
  congr 3
  exact Matrix.ext fun _ _ => R.invariant σ _ _ _ _
lemma Realization.square_invariant (hh : Light t c h) (hh' : Light t c h')
    (hd : (t.delta : ℂ) ∈ t.K) (σ : GK t.K) :
    (R.square p).map (σ : GQ) =
      (R.square p).submatrix (t.dst.perm σ) (t.src.perm σ) := by
  have hz : (σ : GQ).toAlgHom.toRingHom t.delta = t.delta :=
    (mem_GK _).mp σ.property _ hd
  change (R.square p).map (σ : GQ).toAlgHom.toRingHom = _
  rw [square, cut_map, sandwich_invariant R hh hh', hz]
  exact (cut_perm ..).symm
section
variable {S I I' J₀ J' : Type*} [Field S] [CharZero S] [Algebra.IsAlgebraic ℚ S]
    (H : Type*) [DecidableEq H]
    {M : Matrix (I × J₀) (I' × J') S} {c : ℝ}
lemma height_onLast (h : SmallHeight c M) : SmallHeight c (onLast H M) := by
  apply h.restrict
  intro i j
  rw [onLast_apply]
  split
  · exact fun _ => ⟨_, _, rfl⟩
  · simp
lemma height_onSides (h : SmallHeight c M) : SmallHeight c (onSides H M) := by
  exact (height_onLast H h).reindex ..
end
public def jetCost (c d m : ℕ) : ℝ :=
  (d : ℝ) + d + m + ((d : ℝ)*c + c * m * (1 + Real.log d))
private lemma jetMat_coeffs_height {S I I' : Type*} [Field S] [CharZero S]
    [Algebra.IsAlgebraic ℚ S] [Finite I] [Finite I']
    (f : Matrix I I' (PowerSeries S)) (m : ℕ) :
    SmallHeight (affineHeight (jetCoeffs m (fun ij : I × I' => f ij.1 ij.2))) (jetMat m f) := by
  apply jetMat_height (Set.finite_range _)
  exact fun i j l hl => ⟨((i,j), ⟨l, by omega⟩), rfl⟩
omit [DecidableEq J] [Fintype J] in
lemma run_apply {S : Type} [CommRing S] [alg : Algebra ℤ S] (p : Poly ι J) (g : GL ι S) (i j) :
    run p g i j = MvPolynomial.aeval (glEntries g) (p i j) := by
  have h : alg = Ring.toIntAlgebra S := Subsingleton.elim _ _
  subst alg
  rfl
lemma Light.jet_height (hh : Light t c h) (hp : Test t.grade d p) (m : ℕ) :
    SmallHeight (jetCost c d m) (jetMat m (run p h)) := by
  let x := glEntries h
  have hx (l : ℕ) (_ : l ≤ m) : affineHeight (jetCoeffs l x) ≤ c + (c : ℝ) * l := by
    exact (hh.height (l+1)).trans (by push_cast; exact le_of_eq (by ring))
  have he := affineHeight_jetCoeffs_aeval_linear m (by positivity) hx
    (p := fun ij : J × J => p ij.1 ij.2)
    (fun _ => hp.degree _ _) (by positivity) (fun _ => hp.norm _ _)
  apply (jetMat_coeffs_height _ _).mono
  simp_rw [run_apply p h]
  exact he
public def logIndex (ι : Type) [DecidableEq ι] [Fintype ι] (n : ℕ) [NeZero n]
    (J : Type) [Fintype J] (m : ℕ) : ℝ :=
  Real.log (Fintype.card (Index ι n J m))
lemma Realization.sandwich_height (hh : Light t c h) (hh' : Light t c h')
    (hp : Test t.grade d p) :
    SmallHeight (jetCost c d m + c * m * Real.log n + logIndex ι n J m +
      jetCost c d R.l + logIndex ι n J R.l) (sandwich p h h' R.F) :=
  ((height_onLast _ (hh'.jet_height hp m)).mul
    (height_onSides _ (smallHeight_iff.mpr R.height))).mul
    (height_onLast _ (hh.jet_height hp R.l))
lemma Realization.square_height (hh : Light t c h) (hh' : Light t c h')
    (hp : Test t.grade d p) :
    SmallHeight (jetCost c d m + c * m * Real.log n + logIndex ι n J m +
      jetCost c d R.l + logIndex ι n J R.l +
      (1 + Arith.height t.delta) * m + logIndex ι n J R.l) (R.square p) :=
  cut_height (R.sandwich_height hh hh' hp) _
lemma Realization.square_ref (hp : Test t.grade d p)
    (hd : 1 ≤ d) (hm : (n*a)^c * d ≤ m) (ht : t.valid 1) (ha : 2 ≤ a) :
    MatSmall (-((k : ℝ)*m))
      ((R.square p).map qbar.val -
        (simultaneous t 1 n p t.target ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))) := by
  obtain ⟨T, he, h⟩ := R.model 1 hd hm hp ht ha le_rfl
  change MatSmall _ ((R.square p).map (emb 1) - _)
  rw [square, cut_map, ← he rfl]
  exact h.2.1
lemma Realization.square_loc (hp : Test t.grade d p)
    (hd : 1 ≤ d) (hm : (n*a)^c * d ≤ m) (σ : GQ) (ht : t.valid σ)
    {b : ℕ} (hb : 2 ≤ b) (hba : b ≤ a)
    {u : ℝ} (hu : 0 ≤ u) (hu' : ‖emb σ t.delta‖ ≤ Real.exp u) :
    ∃ L ∈ allowed m m
        (simultaneous t σ n p '' {g | g ∈ t.moves σ ∧ IsSmall (b^c) g}),
      Near ((Fintype.card (Index ι n J m) : ℝ) / b)
        (-((b : ℝ)*m) + (1+u)*m + logIndex ι n J R.l)
        ((R.square p).map (emb σ)) L := by
  obtain ⟨_, _, _, _, M, hs, _, _, h⟩ := R.model σ hd hm hp ht hb hba
  rw [square, cut_map]
  refine ⟨_, cut_allowed hs (emb σ t.delta), ?_⟩
  have hn := cut_near h hu hu'
  simpa only [logIndex, Index, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using hn
omit [DecidableEq J] [Fintype J] in
lemma allowed_register {σ : GQ} {s : Set (GL ι ℤ)} {l : ℕ}
    {M : Matrix (Index ι n J m) (Index ι n J l) ℂ}
    (h : M ∈ allowed m l (simultaneous t σ n p '' s))
    (u' u : Sheet ι n) (b' : Fin m) (b : Fin l) :
    M.submatrix (fun j => ((u', j), b')) (fun j => ((u, j), b)) ∈
      Submodule.span ℂ
        ((fun g => run p (t.dR σ g)) '' {g | g ∈ s ∧ u' = t.step σ n g * u}) := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨_, ⟨g, hg, rfl⟩, L, rfl⟩ := h
    by_cases hu : u' = t.step σ n g * u
    · have hm : run p (t.dR σ g) ∈ Submodule.span ℂ
          ((fun g => run p (t.dR σ g)) '' {g | g ∈ s ∧ u' = t.step σ n g * u}) :=
        Submodule.subset_span ⟨g, ⟨hg, hu⟩, rfl⟩
      convert Submodule.smul_mem _ (L b' b) hm using 1
      ext
      simp [simultaneous, hu, mul_comm]
    · convert (Submodule.zero_mem _) using 1
      ext
      simp [simultaneous, hu]
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ h h' => exact Submodule.add_mem _ h h'
  | smul _ _ _ h => exact Submodule.smul_mem _ _ h
end OAI.NumberTheory.Transcendence.Arc
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Scale.Quotient ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Deep Polynomial
private lemma aic_of_spec {ι R K : Type*} [CommRing R] [Field K] [IsAlgClosed K]
    (f : ι → R →+* K) (hext : ∀ x y, (∀ i, f i x = f i y) → x = y)
    (hlift : ∀ (p : Polynomial R), p.Monic → ∀ x : ι → K,
      (∀ i, (p.map (f i)).IsRoot (x i)) → ∃ a, ∀ i, f i a = x i) :
    IsAIC R := by
  intro p hp hd
  choose x hx using fun i ↦ (IsAIC.iff_isAlgClosed K).mpr inferInstance _
    (hp.map (f i)) ((hp.natDegree_map _).trans_ne hd)
  obtain ⟨a, ha⟩ := hlift p hp x hx
  exact ⟨a, hext _ _ (fun i ↦ by rw [map_zero, ← eval_map_apply, ha]; exact hx i)⟩
namespace ExpScale
variable {ι : Type*} (s : ExpScale ι)
private lemma portableAIC : IsAIC s.portableAlg :=
  aic_of_spec (fun i ↦ (s.portableSpec i).toRingHom)
    (fun _ _ h ↦ s.portableSpec_ext h)
    (fun _ hp x hx ↦ ⟨⟨x, s.portable_root hp hx⟩, fun _ ↦ rfl⟩)
end ExpScale
public instance (σ : Arith.Scale) : IsAlgClosed σ.S' :=
  (IsAIC.iff_isAlgClosed _).mp
    (σ.s.portableAIC.of_surjective σ.portableResidue.toRingHom σ.portable_surjective)
namespace ExpScale
variable {ι : Type*} (s : ExpScale ι)
lemma mild_root {p : Polynomial s.mildRing} (hp : p.Monic) {x : ι → ℂ}
    (h : ∀ i, (p.map (s.mildSpec i).toRingHom).IsRoot (x i)) :
    s.Mild x := by
  have := p.finite_range_coeff.to_subtype
  let := Fintype.ofFinite (Set.range p.coeff)
  let c (i) (a : Set.range p.coeff) := s.mildSpec i a
  have hc : s.Mild c := mild_pi.mpr fun _ ↦ s.mildSpec_mild _
  refine hc.mono (.of_bound 2 (.of_forall fun i ↦ ?_))
  refine Arith.norm_root_le (hp.map _ |>.ne_zero) (h i) (fun j ↦ ?_)
  rw [coeff_map, (hp.map _).leadingCoeff, norm_one, mul_one]
  exact norm_le_pi_norm (c i) ⟨_, Set.mem_range_self j⟩
private lemma mildAIC : IsAIC s.mildRing :=
  aic_of_spec (fun i ↦ (s.mildSpec i).toRingHom) (fun _ _ h ↦ s.mildSpec_ext h)
    (fun _ hp x hx ↦ ⟨⟨x, s.mild_root hp hx⟩, fun _ ↦ rfl⟩)
private def tinyIdeal : Ideal s.mildRing where
  carrier := {x | s.Tiny x.val}
  zero_mem' := s.tiny_zero
  add_mem' := Tiny.add
  smul_mem' x _ hy := (s.mildSpec_mild x).mul_tiny hy
private lemma tinyIdeal_maximal : s.tinyIdeal.IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨mt (s.tiny_const (1 : ℂ)).mp one_ne_zero, ?_⟩
  intro J x h hx hx'
  obtain ⟨hne, hmi⟩ := s.not_tiny_iff_inv.mp (show ¬s.Tiny x.val from hx)
  let y : s.mildRing := ⟨_, hmi⟩
  have hxy : 1 - y * x ∈ s.tinyIdeal :=
    s.tiny_zero.congr' (hne.mono fun i hi ↦ by
      change 0 = 1 - (x.val i)⁻¹ * x.val i
      simp [hi])
  exact (J.sub_mem_iff_left (J.mul_mem_left _ hx')).mp (h hxy)
open Cardinal
private lemma trdeg {K : Type} [Field K] [IsAlgClosed K] [Algebra qbar K]
    (hc : #K = 𝔠) : Algebra.trdeg qbar K = 𝔠 := by
  have hq : #↥qbar ≤ ℵ₀ := by
    simpa only [Cardinal.mkRat, max_self] using Algebra.IsAlgebraic.cardinalMk_le_max ℚ qbar
  obtain ⟨_, h⟩ := exists_isTranscendenceBasis qbar K
  rw [← h.cardinalMk_eq_trdeg,
    ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ h hq
      (hc.symm ▸ aleph0_lt_continuum), hc]
private lemma exists_residue (s : ExpScale ℕ) :
    ∃ f : s.mildRing →ₐ[qbar] ℂ, Function.Surjective f ∧
      ∀ x, f x = 0 ↔ s.Tiny x.val := by
  have := s.tinyIdeal_maximal
  let K := ↥s.mildRing ⧸ s.tinyIdeal
  let : Field K := Ideal.Quotient.field _
  let q : s.mildRing →ₐ[qbar] K := Ideal.Quotient.mkₐ _ _
  have hq : Function.Surjective q := Ideal.Quotient.mkₐ_surjective _ _
  have : IsAlgClosed K :=
    (IsAIC.iff_isAlgClosed _).mp (s.mildAIC.of_surjective q.toRingHom hq)
  have hc : #K = 𝔠 := by
    apply le_antisymm
    · calc
        _ ≤ #↥s.mildRing := mk_le_of_surjective hq
        _ ≤ #(ℕ → ℂ) := mk_le_of_injective Subtype.val_injective
        _ = 𝔠 := by rw [mk_arrow, lift_id, lift_id, mk_complex, mk_nat, continuum_power_aleph0]
    · rw [← mk_complex]
      exact mk_le_of_injective (q.comp s.mildConst).injective
  obtain ⟨e⟩ : Nonempty (K ≃ₐ[qbar] ℂ) :=
    Fields.equiv_trdeg (by rw [trdeg hc, trdeg mk_complex])
  exact ⟨e.toAlgHom.comp q, e.surjective.comp hq,
    fun x ↦ (show e (q x) = 0 ↔ _ from map_eq_zero e).trans Ideal.Quotient.eq_zero_iff_mem⟩
private def conjMild : s.mildRing →+* s.mildRing where
  toFun x := ⟨_, (s.mildSpec_mild x).star⟩
  map_zero' := s.mildSpec_ext (fun _ ↦ star_zero _)
  map_one' := s.mildSpec_ext (fun _ ↦ star_one _)
  map_add' x y := s.mildSpec_ext (fun i ↦ star_add (s.mildSpec i x) (s.mildSpec i y))
  map_mul' x y := s.mildSpec_ext (fun i ↦ star_mul' (s.mildSpec i x) (s.mildSpec i y))
private lemma conjResidue (f : s.mildRing →+* ℂ) (hf : Function.Surjective f)
    (h : ∀ x, f x = 0 ↔ s.Tiny x.val) :
    ∃ g : ℂ ≃+* ℂ, ∀ x, g (f x) = f (s.conjMild x) := by
  have hk : RingHom.ker f ≤ RingHom.ker (f.comp s.conjMild) := by
    intro x hx
    exact RingHom.mem_ker.mpr ((h (s.conjMild x)).mpr ((h x).mp hx).star)
  let g := f.liftOfSurjective hf ⟨_, hk⟩
  have hg (x) : g (f x) = f (s.conjMild x) :=
    f.liftOfSurjective_comp_apply hf ⟨_, hk⟩ _
  have hb : Function.Involutive g := by
    intro y
    obtain ⟨x, rfl⟩ := hf y
    rw [hg, hg]
    exact congrArg f (s.mildSpec_ext (fun i ↦ star_star (s.mildSpec i x)))
  exact ⟨RingEquiv.ofBijective g hb.bijective, hg⟩
private lemma imageField (f : s.mildRing →ₐ[qbar] ℂ) (p : (ι → ℂ) → Prop)
    (c : ∀ a : qbar, p (fun _ ↦ a))
    (add : ∀ {x y}, p x → p y → p (fun i ↦ x i + y i))
    (mul : ∀ {x y}, p x → p y → p (fun i ↦ x i * y i))
    (inv : ∀ {x}, p x → p (fun i ↦ (x i)⁻¹))
    (mild : ∀ {x}, p x → s.Mild x) :
    ∃ K : IntermediateField qbar ℂ, ∀ a, a ∈ K ↔ ∃ x : s.mildRing, p x ∧ f x = a := by
  exact ⟨{
    carrier := {a | ∃ x : s.mildRing, p x ∧ f x = a}
    algebraMap_mem' a := ⟨algebraMap _ _ a, c a, f.commutes a⟩
    add_mem' := by
      rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      exact ⟨x+y, add hx hy, map_add f x y⟩
    mul_mem' := by
      rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      exact ⟨x*y, mul hx hy, map_mul f x y⟩
    inv_mem' := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨_, mild (inv hx)⟩, inv hx, mild_map_inv (fun _ ↦ rfl) f.toRingHom⟩
    }, fun _ ↦ Iff.rfl⟩
end ExpScale
namespace Arith
open Filter ExpScale
theorem scaleExistence : ScaleExistence := by
  classical
  intro h hpos ht u hu
  let t := ht.mono_left hu
  let s := natScale u t
  obtain ⟨f, hf, hf0⟩ := s.exists_residue
  obtain ⟨g, hg⟩ := s.conjResidue f.toRingHom hf hf0
  obtain ⟨S, hS⟩ := s.imageField f s.Moored s.moored_const
    Moored.add Moored.mul Moored.inv (fun hx ↦ hx.floating.mild)
  obtain ⟨S', hS'⟩ := s.imageField f s.Floating (fun a ↦ (s.moored_const a).floating)
    Floating.add Floating.mul Floating.inv Floating.mild
  let val (x : ℕ → ℂ) := if hx : s.Mild x then f ⟨x, hx⟩ else 0
  have e (x : s.mildRing) : val x.val = f x := dif_pos x.2
  have hm (x : s.mildRing) : ScaleModerate h u x := (mild_natScale u t).mp x.2
  have lift {x} (hx : ScaleModerate h u x) : ∃ y : s.mildRing, y.val = x :=
    ⟨⟨x, (mild_natScale u t).mpr hx⟩, rfl⟩
  have transfer (p q : (ℕ → ℂ) → Prop) (hp : ∀ x, p x ↔ q x) (a) :
      (∃ x : s.mildRing, p x ∧ f x = a) ↔
        ∃ x, q x ∧ ScaleModerate h u x ∧ val x = a := by
    refine ⟨fun ⟨x, hx, h⟩ ↦ ⟨_, (hp _).mp hx, hm x, (e x).trans h⟩, ?_⟩
    rintro ⟨x, hx, hm, h⟩
    obtain ⟨x, rfl⟩ := lift hm
    exact ⟨x, (hp _).mpr hx, (e x).symm.trans h⟩
  exact ⟨{
    h := h, pos := hpos, tends := ht, ultra := u, ultra_free := hu
    valSeq := val
    valSeq_add hx hy := by
      obtain ⟨x, rfl⟩ := lift hx
      obtain ⟨y, rfl⟩ := lift hy
      rw [e, e]
      exact (e (x + y)).trans (map_add f x y)
    valSeq_mul hx hy := by
      obtain ⟨x, rfl⟩ := lift hx
      obtain ⟨y, rfl⟩ := lift hy
      rw [e, e]
      exact (e (x * y)).trans (map_mul f x y)
    valSeq_surj a := by
      obtain ⟨x, rfl⟩ := hf a
      exact ⟨_, hm x, e x⟩
    valSeq_eq_zero hx := by
      obtain ⟨x, rfl⟩ := lift hx
      rw [e, hf0]
      exact tiny_natScale u t
    ι := f.comp s.mildConst
    valSeq_const a := e (s.mildConst a)
    conj := g
    conj_spec hx := by
      obtain ⟨x, rfl⟩ := lift hx
      rw [e]
      exact (hg x).trans (e (s.conjMild x)).symm
    S := S
    S' := S'
    S_spec a := (hS a).trans (transfer s.Moored (ScaleLight h u)
      (fun _ ↦ moored_natScale u t) a)
    S'_spec a := (hS' a).trans (transfer s.Floating (ScaleLight' h u)
      (fun _ ↦ floating_natScale u t) a)
    }, rfl, rfl⟩
theorem assemblyStepScaleExistence : ScaleExistence := scaleExistence
public instance : Nonempty Scale :=
  (scaleExistence Nat.succ Nat.succ_pos (tendsto_atTop_mono Nat.le_succ tendsto_id)
    _ (Ultrafilter.of_le _)).nonempty
end Arith
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs ===
section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement
open Groups
private theorem inputs (ι : Type) [Fintype ι] [DecidableEq ι] : CharacterGroupInputs ι where
  equations _ _ _ := mem_zClosureOver_iff_GLRelations.mpr
  powers G hg hc hd n hn := by
    have reg : Regular (fun x : Matrix.GeneralLinearGroup ι ℂ => x ^ n) := regular_id.pow n
    apply (hc.subset_zClosure_image_pow hn.ne').trans
    rw [← reg.zClosure_image_zClosure (s := {x | x ∈ G ∧ IsRationalPoint qbar x})]
    exact zClosure_mono (Set.image_mono (hg.zClosure_isRationalPoint hd).ge)
  closure_subgroup H := ⟨_,coe_zSubgroupClosure H⟩
  fst_closed _ h := h.map regular_monoidHom_fst
  descend H G f g hh hG hf hg hs hk := by
    have := hh.affine_subgroup
    have := hG.affine_subgroup
    obtain ⟨k,hreg,rfl⟩ := hf.exists_factor hs hg hk
    exact ⟨k,hreg,fun _ => rfl⟩
theorem CharacterInputs.assemblyStep : CharacterInputs where
  groups := inputs
  uncountable σ := show ¬ Countable σ.S from not_countable
end OAI.NumberTheory.Transcendence.Exponential.Displacement
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.GM.Basic ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.GM
open Polynomial
variable (k : Type) [Field k]
public def puncture : Unit ↪ k := ⟨fun _ => 0, Function.injective_of_subsingleton _⟩
@[simp] theorem puncture_apply (i) : puncture k i = 0 := rfl
public abbrev line := poleLine (puncture k)
public abbrev R := (line k).R
public abbrev t : R k := (line k).t
@[simp] theorem d_eq : (line k).d = X := by
  have h : (Set.finite_range (puncture k)).toFinset = {0} := by ext; simp [eq_comm]
  simp only [line, poleLine, h, Line.punctured, Finset.prod_singleton, map_zero, sub_zero]
theorem isUnit_t : IsUnit (t k) := by
  have h := (line k).d_unit
  rwa [d_eq] at h
public abbrev ω : KaehlerDifferential k (R k) := poleDlog (puncture k) ()
@[simp] theorem coe_poleUnit (i) : (poleUnit (puncture k) i).val = t k := by
  simp [poleUnit_val]
theorem ω_eq : ω k = (Ring.inverse (t k)) • KaehlerDifferential.D k (R k) (t k) := by
  unfold ω
  rw [poleDlog_eq, ← coe_poleUnit k (), Ring.inverse_unit]
local instance : IsLocalization (Submonoid.powers (X : k[X])) (R k) := by
  rw [← d_eq]
  infer_instance
local instance : IsScalarTower k k[X] (LaurentPolynomial k) :=
  .of_algebraMap_eq fun x => by
    rw [Polynomial.algebraMap_eq, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.toLaurent_C, LaurentPolynomial.C_eq_algebraMap]
public def laurentEquiv : R k ≃ₐ[k] LaurentPolynomial k :=
  (IsLocalization.algEquiv (Submonoid.powers (X : k[X])) _ _).restrictScalars k
@[simp] theorem laurentEquiv_t : laurentEquiv k (t k) = LaurentPolynomial.T 1 := by
  rw [laurentEquiv, AlgEquiv.restrictScalars_apply, t, Line.t, AlgEquiv.commutes,
    LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_X]
@[simp] theorem laurentEquiv_symm_T :
    (laurentEquiv k).symm (LaurentPolynomial.T 1) = t k :=
  (laurentEquiv k).symm_apply_eq.mpr (laurentEquiv_t k).symm
variable {k}
section
variable {M : Type*} [CommRing M] (ι : k →+* M)
public def pt (z : M) (hz : IsUnit z) : Sol ι (R k) :=
  polePt (puncture k) ι z (by simpa using hz)
@[simp] theorem pt_t (z : M) (hz) : pt ι z hz (t k) = z := polePt_t ..
theorem ext {x y : Sol ι (R k)} (h : x (t k) = y (t k)) : x = y :=
  (line k).sol_ext h
end
@[simp] theorem val_ne_zero {ι : k →+* ℂ} (x : Sol ι (R k)) : x (t k) ≠ 0 :=
  ((isUnit_t k).map x).ne_zero
public def base (k : Type) [Field k] : Sol (RingHom.id k) (R k) :=
  pt (RingHom.id k) 1 isUnit_one
@[simp] theorem base_t : (base k) (t k) = 1 := pt_t ..
variable {ι : k →+* ℂ} {x y : Sol ι (R k)}
open Complex
public def expPath (ℓ : ℂ) (h : exp ℓ = y (t k) / x (t k)) : Path x y where
  toFun s := pt ι (exp (ℓ * (s : ℝ)) * x (t k)) (by simp)
  continuous_toFun := by
    rw [(poleEquiv (puncture k) ι).isInducing.continuous_iff, continuous_induced_rng]
    simp only [Function.comp_def, poleEquiv_apply, pt_t]
    fun_prop
  source' := ext ι (by simp)
  target' := ext ι (by simp [h])
@[simp] theorem expPath_val (ℓ : ℂ) (h : exp ℓ = y (t k) / x (t k)) (s) :
    expPath ℓ h s (t k) = exp (ℓ * (s : ℝ)) * x (t k) :=
  pt_t _ _ (by simp)
theorem single_expPath (ℓ : ℂ) (h : exp ℓ = y (t k) / x (t k)) :
    iteratedIntegral ((Path.Homotopic.Quotient.mk (expPath ℓ h)).map (poleEquiv (puncture k) ι))
      [poleForm (poleMap (puncture k) ι) ()] = ℓ := by
  have H := single_pole_log (poleMap (puncture k) ι) ()
    ((expPath ℓ h).map (poleEquiv (puncture k) ι).continuous)
    (fun s => ℓ * (s : ℝ)) (by fun_prop) (by simp [poleEquiv_apply])
  simpa using! H
section
variable [CurveTopo]
noncomputable local instance _linst_3d55_analyticCurve_1 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] {ι : RingHom.{0, 0} k ℂ} [OAI.NumberTheory.Transcendence.Curves.CurveTopo] [OAI.NumberTheory.Transcendence.Curves.SmoothCurve.{0, 0} k A], OAI.NumberTheory.Transcendence.Curves.IsAnalyticCurve.{0} (OAI.NumberTheory.Transcendence.Sol.{0, 0, 0} ι A) := @_root_.OAI.NumberTheory.Transcendence.Curves.analyticCurve
theorem regularWord_ω (γ : πpath x y) :
    regularWord γ [ω k] =
      iteratedIntegral (γ.map (poleEquiv (puncture k) ι))
        [poleForm (poleMap (puncture k) ι) ()] := by
  rw [iteratedIntegral_map _ _ (hol_poleEquiv (puncture k) ι)]
  simp only [regularWord, ω, List.map_cons, List.map_nil, oneForm_poleDlog]
  rfl
theorem regularWord_expPath (ℓ : ℂ) (h : exp ℓ = y (t k) / x (t k)) :
    regularWord (.mk (expPath ℓ h)) [ω k] = ℓ := by
  rw [regularWord_ω, single_expPath]
theorem exp_regularWord (γ : πpath x y) :
    exp (regularWord γ [ω k]) = y (t k) / x (t k) := by
  rw [regularWord_ω, exp_single_pole]
  simp [poleEquiv_apply]
end
end OAI.NumberTheory.Transcendence.Curves.GM
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arc.Cyclic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arc
open Curves Matrix Curves.Series
variable (α : Type) [Finite α] [DecidableEq α]
public def nilVec (n : ℕ) : Word α n → ℤ :=
  (1 : TWords ℤ α n).coeff
omit [Finite α] [DecidableEq α] in
lemma nilVec_cast (n : ℕ) (R : Type) [CommRing R] :
    (fun i => (nilVec α n i : R)) = (1 : TWords R α n).coeff := by
  ext i
  simp [nilVec]
namespace Family
variable {α} {k V : Type} [Field k] {L : Line k} {A : Cover L}
variable (F : Family A α V) (n : ℕ) (v : V)
lemma span (x y : A.Pt (F.ι v)) :
    Submodule.span ℤ (Set.range fun q : πpath x y =>
      (F.transport n v q).val *ᵥ nilVec α n) = ⊤ := by
  simp only [transport, PathBasis.transportGL_same, nilVec, leftMatrix_mulVec, mul_one]
  exact (F.b v).span_betti_coeff ..
lemma o_fixed [ProGalois] (v' : V) (τ : GQ)
    (h : ∀ r, liftGQ τ (F.ι v r) = F.ι v' r) (m : ℕ) [NeZero m] :
    (F.o n v v' τ F.a m).val *ᵥ (fun i => (nilVec α n i : ZMod m)) =
      fun i => (nilVec α n i : ZMod m) := by
  rw [nilVec_cast, o]
  simpa using (F.b v).mod_galMatrix_proBetti n (F.b v') m (.refl (F.a.conj_extend h))
lemma p_fixed [Curves.Perfect] [CurveTopo] :
    (F.p n v F.a).val *ᵥ (fun i => (nilVec α n i : ℂ)) =
      fun i => (nilVec α n i : ℂ) := by
  rw [nilVec_cast, p]
  let : IsAnalyticCurve (A.Pt (F.ι v)) := analyticCurve
  simpa [regularHolonomy] using (F.b v).compGL_betti F.basis n (.refl (F.a.extend (F.ι v)))
end Family
end OAI.NumberTheory.Transcendence.Arc
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arc.RouteHol ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Curves Matrix Arith Groups
lemma Groups.glEntries_inv {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (g : GL ι R) (v) :
    glEntries g⁻¹ v = glEntries g (!v.1, v.2) := by
  rcases v with ⟨_ | _, _⟩ <;> rfl
namespace Arc
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
lemma Light.inv {t : Transition ι} {c : ℕ} {h : Hol ι}
    (hh : Light t c h) : Light t c h⁻¹ where
  upper := hh.upper.left_inverse (Units.inv_mul h)
  constant := by rw [map_inv, hh.constant, inv_one]
  inField v j := by rw [glEntries_inv]; exact hh.inField ..
  height N := by
    refine le_trans (affineHeight_mono (Set.finite_range _) ?_) (hh.height N)
    rintro _ ⟨⟨v,i⟩, rfl⟩
    simp only [glEntries_inv]
    exact ⟨(_, i), rfl⟩
lemma taylorSeries_glEntries {x : ℂ} {g : ℂ → GL ι ℂ}
    {G : GL ι (PowerSeries ℂ)}
    (ha : ∀ i j, AnalyticAt ℂ (fun z => (g z).val i j) x)
    (ht : ∀ i j, taylorSeries x (fun z => (g z).val i j) = G.val i j)
    (v) : taylorSeries x (fun z => glEntries (g z) v) = glEntries G v := by
  rcases v with ⟨_ | _, i, j⟩
  · exact ht i j
  let M := Matrix.of fun i j => taylorSeries x (fun z => ((g z)⁻¹).val i j)
  change M i j = _
  suffices G.val * M = 1 by
    rw [← Units.inv_eq_of_mul_eq_one_right this]
    rfl
  have hb := analyticAt_GL_inv g ha
  ext a b : 1
  simp only [mul_apply, ← ht, M, of_apply]
  simp_rw [← taylorSeries_fun_mul (ha _ _) (hb _ _)]
  rw [← taylorSeries_fun_sum (fun _ _ => (ha _ _).fun_mul (hb _ _))]
  simp only [← mul_apply, Units.mul_inv, taylorSeries_const]
  simp [one_apply, apply_ite PowerSeries.C]
end
variable {k α V : Type} [Field k] [Finite α] [DecidableEq α] {L : Line k}
variable {A : Cover L} {n : ℕ}
open Curves.Series
omit [Finite α] [DecidableEq α] in
lemma revLen_lt {u v : Word α n} : revLen u < revLen v ↔ v.val.length < u.val.length := by
  have := u.length_le
  have := v.length_le
  unfold revLen
  omega
lemma tri_leftMatrix {R : Type} [CommRing R] (f : TWords R α n) (h : aug f = 1) :
    (leftMatrix f).BlockUnitriangular revLen :=
  (blockUnitriangular_leftMatrix f h).mono (fun _ _ hv => revLen_lt.mpr hv)
namespace Family
variable (F : Family A α V)
lemma p_tri [Curves.Perfect] [CurveTopo] (n) (v) (z) : (F.p n v z).val.BlockTriangular revLen := by
  intro i j h
  exact (F.b v).compGL_triangular F.basis n _ _ i j (revLen_lt.mp h)
variable {v : V} {x y : A.Pt (F.ι v)} (q : πpath x y)
lemma transport_tri (n) : (F.transport n v q).val.BlockUnitriangular revLen := by
  rw [transport, PathBasis.transportGL_same]
  exact tri_leftMatrix _ (by simp)
lemma holMat_tri (n) : (holMat F.ω n q).val.BlockUnitriangular revLen := by
  rw [holMat_val]
  exact tri_leftMatrix _ (by simp [regularHolonomy])
@[simp] lemma transport_symm (n) : F.transport n v q.symm = (F.transport n v q)⁻¹ :=
  PathBasis.transportGL_symm ..
namespace Route
variable {F} {t : Transition (Word α n)} (R : F.Route t) {τ : GQ}
lemma dR_transport [Curves.Perfect] [CurveTopo] (h : t.valid τ)
    (q : πpath (R.x.extend (F.ι (R.low τ))) (R.y.extend _)) :
    t.dR τ (F.transport n _ q) = holMat F.ω n q := by
  rw [Transition.dR, (R.dst h).period, (R.src h).period, transport, PathBasis.map_transportGL,
    mul_inv_eq_iff_eq_mul]
  apply Units.ext
  exact (F.b _).compGL_transport _ F.basis n _ q
variable (z : Sol (RingHom.id k) A)
public def hol : Hol (Word α n) := A.holMatSeries F.ω n (z.extend R.ρ)
lemma map_hol {B : Type} [Field B] (g : qbar →+* B) {j : k →+* B}
    (hj : ∀ e, g (R.ρ e) = j e) :
    GeneralLinearGroup.map (PowerSeries.map g) (R.hol z) =
      A.holMatSeries F.ω n (z.extend j) := by
  obtain rfl : g.comp R.ρ = j := RingHom.ext hj
  exact A.map_holMatSeries ..
lemma hol_inField (v) (l : ℕ) :
    qbar.val (PowerSeries.coeff l (glEntries (R.hol z) v)) ∈ t.K := by
  have : R.hol z =
      GeneralLinearGroup.map (PowerSeries.map R.ρ) (A.holMatSeries F.ω n z) :=
    (A.map_holMatSeries ..).symm
  rw [this, glEntries_map, Function.comp_apply, PowerSeries.coeff_map]
  exact R.ρ_mem _
lemma eventually_light [Cover.WindowKit] :
    ∀ᶠ c : ℕ in Filter.atTop, Light t c (R.hol z) := by
  obtain ⟨C,hC,h⟩ := LinearJetHeight.family (F := glEntries (R.hol z)) (by
    rintro ⟨_ | _, i, j⟩
    · exact A.holMatSeries_height ..
    · exact A.holMatSeries_inv_height ..)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop C)]
    with c (hc : C ≤ (c : ℝ))
  refine ⟨?_, A.constant_holMatSeries .., R.hol_inField z, ?_⟩
  · rw [R.grade, hol, A.holMatSeries_val]
    exact tri_leftMatrix _ (by rw [Cover.holSeries, FormalHol.aug_frame])
  · rintro (_ | N)
    · refine le_trans (congrArg affineHeight (Subsingleton.elim _ 0)).le ?_
      simp
    · push_cast
      exact (h N).trans (mul_le_mul_of_nonneg_right hc (by positivity))
end Route
public def mark (v : V) (z : Sol (RingHom.id k) A) : U (L.poles (F.ι v)) :=
  A.proj (F.ι v) (z.extend _)
public def pin (v : V) (z : Sol (RingHom.id k) A) : A.Fiber (F.ι v) (F.mark v z) :=
  ⟨z.extend _, rfl⟩
variable {F} {t : Transition (Word α n)} (R : F.Route t) {τ : GQ}
lemma Route.taylor_forward (h : t.valid τ) (z : Sol (RingHom.id k) A) (u) :
    taylorSeries (F.mark (R.low τ) z)
      (fun w => glEntries (A.forward F.ω n _ (F.pin (R.low τ) z) w) u) =
      PowerSeries.map (emb τ) (glEntries (R.hol z) u) := by
  have hm := R.map_hol z (emb τ) (R.commute_low h)
  rw [taylorSeries_glEntries (A.analytic_forward _ _ _ _ (by simp)) (A.taylor_forward _ _ _ _)]
  rw [pin, ← hm, glEntries_map]
  rfl
end Family
end Arc
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.PathCharacterObstruction ===
section
section
namespace OAI.NumberTheory.Transcendence.Exponential
open Matrix Groups Curves
public def PathCharacterObstruction : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (S : Set Nat.Primes)
    {ι : Type} [DecidableEq ι] [Fintype ι] (X : RSys qbar (↥S × ↥(GK K)) ι),
    PathGenerated X → Sᶜ.Finite →
    ∀ G : Subgroup (GL ι ℂ), Motion G S X.T →
      ZClosed (G : Set (GL ι ℂ)) → ZConnected (G : Set (GL ι ℂ)) →
      DefinedOver qbar (G : Set (GL ι ℂ)) →
      TorsorCharObstruction G X.P
end OAI.NumberTheory.Transcendence.Exponential
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.Affine ===
section
section
noncomputable section
open Set Function Topology
namespace OAI.NumberTheory.Transcendence.Curves
open Bipartite
theorem FreeCover.assemblyStep : FreeCover where
  basis_card {k} _ {L} A ι _ := by
    have m x := (A.proj ι x).property
    have op := (L.poles ι).finite_toSet.isClosed.isOpen_compl
    refine rank_cover (f:=A.z) _ ((A.isLocalHomeomorph_z ι).continuous) m
      (.of_isCoveringMap_subtype op m (A.isCoveringMap ι))
      (fun z _ => A.finite_fiber ι z) _ ?_
    intro z hz
    change Nat.card (A.Fiber ι z) = _
    rw [Nat.card_eq_fintype_card]
    exact A.card_fiber (mt (L.mem_poles ..).mpr hz)
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
theorem Projection.covering_over (P : Projection k A) (σ : k →+* ℂ) :
    IsCoveringMapOn (P.z (ι:=σ)) (U (P.L.poles σ)) := by
  let e := (Sol.isOpenEmbedding_restrict_away P.B P.s).toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (P.range_restrict σ))
  have op : IsOpen (U (P.L.poles σ)) := (P.L.poles σ).finite_toSet.isClosed.isOpen_compl
  refine .of_isCoveringMap_restrictPreimage _ op (op.preimage (P.isProperMap σ).continuous)
    ((IsCoveringMap.comp_homeomorph_iff e).mp ?_)
  convert P.B.isCoveringMap σ using 1
  funext y
  exact Subtype.ext (P.z_restrict y)
open Analytic in
theorem Bipartite.smooth_split [SmoothCurve k A] [CurveTopo] [Shrinking] (σ : k →+* ℂ) :
    ∃ (U V : Set (Sol σ A)) (L R E : Type), Finite L ∧ Finite R ∧ Finite E ∧
      Nonempty (Split U V L R E) := by
  have : CManifold (Sol σ A) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨e, he⟩ := CurveTopo.chart x
    exact ⟨_, (e.hasDim_iff he).mp (hasDim_cdim _)⟩
  have := CManifold.slc (Sol σ A)
  have := σ.charZero
  obtain ⟨P, -⟩ := Shrinking.projection k A ∅
  have pr := P.isProperMap σ
  exact split_ramified (P.L.poles σ) pr.continuous pr.isClosedMap P.finite_fiber (P.covering_over σ)
theorem FreeCurve.assemblyStep [CurveTopo] [Shrinking] : FreeCurve where
  exists_basis A _ _ _ _ σ _ := by
    obtain ⟨_, _, _, _, _, _, _, _, ⟨D⟩⟩ := smooth_split (A:=A) σ
    obtain ⟨α, h, b, -⟩ := D.rank
    exact ⟨α, h, b⟩
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.FiniteLabels ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.FiniteLabels
open Set Function Topology Matrix
open ArithmeticBridge Series
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
    {ι ι' ι'' : k →+* ℂ}
public structure Arrow (x : Sol ι A) (y : Sol ι' A) where
  σ : Gal(ℂ/ℚ)
  mid : Sol ι' A
  conj : Sol.Conj σ x mid
  p : ProPath mid y
variable {x : Sol ι A} {y : Sol ι' A} {z : Sol ι'' A}
public def Arrow.act (f : Arrow x y) (B : FinEt k A) : B.Fiber x ≃ B.Fiber y :=
  (Sol.conj f.σ f.conj).trans (B.tr f.p)
variable {α : Type} [Finite α] [DecidableEq α]
public abbrev GroupMat (α : Type) [Finite α] [DecidableEq α] (n m : ℕ) :=
  GL (Word α n) (ZMod m)
variable (a : Sol (RingHom.id k) A) (n m : ℕ) [NeZero m]
    (b : PathBasis (Sol ι A) α) (b' : PathBasis (Sol ι' A) α)
    (b'' : PathBasis (Sol ι'' A) α)
public def mat (f : Arrow x y) : GroupMat α n m :=
  labelGL (b'.proLabel (ZMod m) n f.p) *
    GeneralLinearGroup.map (ZHat.mod m)
      (b.galMatrix n b' (a.extend ι) x (a.extend ι') f.mid f.σ)
variable [SmoothCurve k A] [ProGalois]
public def thenArrow (f : Arrow x y) (g : Arrow y z)
    (w : Sol ι'' A) (hw : Sol.Conj g.σ f.mid w) : Arrow x z :=
  ⟨_, w, f.conj.trans hw, (ProPath.gal g.σ hw g.conj f.p).trans g.p⟩
lemma act_thenArrow (f : Arrow x y) (g : Arrow y z)
    (w : Sol ι'' A) (hw : Sol.Conj g.σ f.mid w) (B) (u : B.Fiber x) :
    (thenArrow f g w hw).act B u = g.act B (f.act B u) := by
  change B.tr ((ProPath.gal g.σ hw g.conj f.p).trans g.p)
      (Sol.conj g.σ hw (Sol.conj f.σ f.conj u)) = _
  rw [B.tr_trans, (ProPath.galRel ..).tr_conj]
  rfl
lemma mat_thenArrow (f : Arrow x y) (g : Arrow y z)
    (w : Sol ι'' A) (hw : Sol.Conj g.σ f.mid w) :
    mat a n m b b'' (thenArrow f g w hw) = mat a n m b' b'' g * mat a n m b b' f := by
  have e := a.conj_extend g.conj.base
  have tr := b'.mod_galMatrix_transport n b'' m e (ProPath.galRel g.σ hw g.conj f.p)
  simp only [mat, thenArrow, PathBasis.proLabel_trans]
  rw [b.galMatrix_mul n b' b'' (a.conj_extend f.conj.base) f.conj e hw,
    map_mul, map_mul, mul_assoc, ← mul_assoc _ _ (GeneralLinearGroup.map _ (b.galMatrix ..)), ← tr]
  simp only [mul_assoc]
variable [NumberField k]
omit [ProGalois] in
lemma conjugate (ι ι' : k →+* ℂ) : ∃ σ : Gal(ℂ/ℚ), ∀ t, σ (ι t) = ι' t := by
  let i : k →ₐ[ℚ] ℂ := ⟨ι, by simp⟩
  let j : k →ₐ[ℚ] ℂ := ⟨ι', by simp⟩
  let e : k ≃ₐ[ℚ] i.fieldRange := AlgEquiv.ofInjectiveField i
  obtain ⟨σ, h⟩ := Fields.exists_extend (j.comp e.symm.toAlgHom)
    (.inl (by erw [← e.trdeg_eq, trdeg_eq_zero]; exact Cardinal.aleph0_pos))
  exact ⟨σ, fun t => (h (e t)).trans (congrArg j (e.symm_apply_apply _))⟩
omit [ProGalois] [Finite α] [DecidableEq α] [SmoothCurve k A] in
include b' in
lemma arrow_nonempty : Nonempty (Arrow x y) := by
  obtain ⟨σ, h⟩ := conjugate ι ι'
  exact ⟨σ, Sol.conj σ h x, Sol.Conj.conj σ h x, .of (b'.refPath _ _)⟩
public def loop (g : Pair x) : Arrow x x := ⟨g.σ, x, g.fix, g.p⟩
variable [ConnectedSpace (PrimeSpectrum A)] [CurveComponents]
lemma etRep :
    ∃ r : Γ (a.extend ι) →* GroupMat α n m, IsLocallyConstant r ∧
      ∀ g γ, Match g γ → mat a n m b b (loop g) = r γ := by
  apply descend_pair
  · unfold mat loop
    have hx := a.algebraic_extend ι
    have gp := b.continuous_galMatrix n b hx hx (fun g => g.fix) (fun g => g.fix) Pair.continuous_σ
    intro s
    apply IsOpen.preimage _ (isOpen_discrete s)
    apply Continuous.mul
    · exact continuous_of_discreteTopology.comp (b.continuous_proLabel.comp Pair.continuous_p)
    · apply PathBasis.embedding_units.continuous_iff.mpr
      exact (Units.continuous_val.comp gp).matrix_map (ZHat.continuous_mod m)
  · intro g h
    exact mat_thenArrow a n m b b b (loop h) (loop g) _ g.fix
  · intro g h e hp
    have hx := a.algebraic_extend ι
    simp only [mat, loop, b.galMatrix_ext n b hx hx g.fix g.fix e, hp]
variable {X J : Type}
omit [NumberField k] [SmoothCurve k A] [CurveComponents] [ProGalois]
  [ConnectedSpace (PrimeSpectrum A)] in
lemma restrict_perm [Finite J] (i : J ↪ X) (p : Equiv.Perm X)
    (h : ∀ j, p (i j) ∈ range i) :
    ∃ e : Equiv.Perm J, ∀ j, i (e j) = p (i j) := by
  choose f hf using h
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp (by
    intro a b he; apply i.injective; apply p.injective; rw [← hf, ← hf, he])), hf⟩
omit [NumberField k] [SmoothCurve k A] [CurveComponents] [ProGalois] in
lemma realize_sub [Finite J] (i : J ↪ X) (r : Γ x →* Equiv.Perm X)
    (hc : IsLocallyConstant r) (h : ∀ γ j, r γ (i j) ∈ range i) :
    ∃ (B : FinEt k A) (e : B.Fiber x ≃ J),
      ∀ γ u, i (e (perm x B γ u)) = r γ (i (e u)) := by
  choose p hp using fun γ => restrict_perm i (r γ) (h γ)
  let d : Γ x →* Equiv.Perm J := MonoidHom.mk' p (by
    intro γ δ
    exact Equiv.ext fun j => i.injective (by rw [hp, Equiv.Perm.mul_apply, hp, hp, map_mul]; rfl))
  have lc : IsLocallyConstant p := by
    rw [IsLocallyConstant.iff_eventually_eq] at *
    intro γ
    filter_upwards [hc γ] with δ h
    exact Equiv.ext fun j => i.injective (by rw [hp, hp, h])
  obtain ⟨B, e, m⟩ := realize x d lc
  exact ⟨B, e, fun γ u => by rw [m]; exact hp γ _⟩
public def Stable (i : J ↪ X) (r : GroupMat α n m →* Equiv.Perm X) : Prop :=
  ∀ {ι ι'} (b : PathBasis (Sol ι A) α) (b' : PathBasis (Sol ι' A) α)
    {x : Sol ι A} {y : Sol ι' A} (f : Arrow x y) (j : J),
    r (mat a n m b b' f) (i j) ∈ range i
lemma label_base [Finite J] (i : J ↪ X) (r : GroupMat α n m →* Equiv.Perm X)
    (h : Stable a n m i r) :
    ∃ (B : FinEt k A) (e : B.Fiber (a.extend ι) ≃ J),
      ∀ f : Arrow (a.extend ι) (a.extend ι), ∀ u,
        i (e (f.act B u)) = r (mat a n m b b f) (i (e u)) := by
  obtain ⟨d, lc, hd⟩ := etRep a n m b
  obtain ⟨B, e, g⟩ := realize_sub i (r.comp d) (lc.comp r) (by
    intro γ j
    obtain ⟨p, hp⟩ := exists_match a γ
    rw [MonoidHom.comp_apply, ← hd p γ hp]
    exact h b b _ j)
  refine ⟨B, e, ?_⟩
  rintro ⟨σ, w, t, p⟩ u
  have e' : w = a.extend ι := Sol.ext (fun z => (t z).symm.trans (a.conj_extend t.base z))
  subst w
  let q : Pair (a.extend ι) := ⟨σ, t, p⟩
  obtain ⟨γ, hm⟩ := Pair.exists_match (a.algebraic_extend ι) q
  change i (e (q.move B u)) = r (mat a n m b b (loop q)) _
  rw [hd q γ hm, hm B]
  exact g _ _
lemma labels [Finite J] (i : J ↪ X) (r : GroupMat α n m →* Equiv.Perm X)
    (h : Stable a n m i r)
    (b₀ : PathBasis (Sol ι A) α) :
    ∃ (B : FinEt k A) (e : ∀ {s} (_ : PathBasis (Sol s A) α) (x : Sol s A), B.Fiber x ≃ J),
      ∀ {s t} (b : PathBasis (Sol s A) α) (b' : PathBasis (Sol t A) α)
        {x : Sol s A} {y : Sol t A} (f : Arrow x y) (u),
        i (e b' y (f.act B u)) = r (mat a n m b b' f) (i (e b x u)) := by
  obtain ⟨B, d, hd⟩ := label_base a n m b₀ i r h
  have step {s} (b : PathBasis (Sol s A) α) (x : Sol s A) :
      ∃ e : B.Fiber x ≃ J, ∀ f : Arrow (a.extend ι) x, ∀ u,
        i (e (f.act B u)) = r (mat a n m b₀ b f) (i (d u)) := by
    obtain ⟨g⟩ : Nonempty (Arrow x (a.extend ι)) := arrow_nonempty b₀
    obtain ⟨p, hp⟩ := restrict_perm i _ (h b b₀ g)
    refine ⟨(g.act B).trans (d.trans p.symm), fun f u => ?_⟩
    apply (r (mat a n m b b₀ g)).injective
    have k := hd (thenArrow f g _ (Sol.Conj.conj _ g.conj.base _)) u
    rw [mat_thenArrow a n m b₀ b b₀, act_thenArrow, map_mul] at k
    rwa [← hp, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  choose e he using fun {s} => @step s
  refine ⟨B, e, ?_⟩
  intro s t b b' x y f u
  obtain ⟨g⟩ : Nonempty (Arrow (a.extend ι) x) := arrow_nonempty b
  obtain ⟨u, rfl⟩ := (g.act B).surjective u
  have k := he b' y (thenArrow g f _ (Sol.Conj.conj _ f.conj.base _)) u
  rw [act_thenArrow, mat_thenArrow a n m b₀ b b', map_mul] at k
  rw [he b x]
  exact k
public structure FrameTag (a : Sol (RingHom.id k) A)
    (α : Type) [Finite α] [DecidableEq α] (n m : ℕ) [NeZero m] (B : FinEt k A) where
  label {s} (c : PathBasis (Sol s A) α) (x : Sol s A) : B.Fiber x ≃ GroupMat α n m
  rule {s t} (b : PathBasis (Sol s A) α) (b' : PathBasis (Sol t A) α)
      {x : Sol s A} {y : Sol t A} (f : Arrow x y) (u) :
    label b' y (f.act B u) = mat a n m b b' f * label b x u
include b in
lemma exists_frameTag : ∃ B, Nonempty (FrameTag a α n m B) := by
  let r := MulAction.toPermHom (GroupMat α n m) (GroupMat α n m)
  obtain ⟨B, e, h⟩ := labels a n m (Embedding.refl _) r
    (by intro _ _ _ _ _ _ _ _; exact ⟨_, rfl⟩) b
  exact ⟨B, ⟨e, @h⟩⟩
public structure PathTag (a : Sol (RingHom.id k) A)
    (α : Type) [Finite α] [DecidableEq α] (n m : ℕ) [NeZero m] (B : FinEt k A) where
  label {s} (c : PathBasis (Sol s A) α) (x : Sol s A) : B.Fiber x ≃ magnusImage (ZMod m) α n
  rule {s t} (b : PathBasis (Sol s A) α) (b' : PathBasis (Sol t A) α)
      {x : Sol s A} {y : Sol t A} (f : Arrow x y) (u) :
    (label b' y (f.act B u)).val.coeff = (mat a n m b b' f).val *ᵥ (label b x u).val.coeff
include b in
lemma exists_pathTag : ∃ B, Nonempty (PathTag a α n m B) := by
  let r := MulAction.toPermHom (GroupMat α n m) (Word α n → ZMod m)
  let i : magnusImage (ZMod m) α n ↪ (Word α n → ZMod m) :=
    ⟨fun j => j.val.coeff, fun _ _ h => Subtype.ext (coeff_injective h)⟩
  have st : Stable a n m i r := by
    intro s t d d' x y f j
    obtain ⟨p, rfl⟩ := d.proLabel_surjective (x:=a.extend s) (y:=x) j
    have c := a.conj_extend f.conj.base
    refine ⟨d'.proLabel _ _ ((ProPath.gal _ c f.conj p).trans f.p), ?_⟩
    change (d'.proBetti (ZMod m) n _).coeff = (mat a n m d d' f).val *ᵥ (d.proBetti _ _ p).coeff
    rw [d'.proBetti_trans, mat, Units.val_mul, ← mulVec_mulVec,
      d.mod_galMatrix_proBetti n d' m (ProPath.galRel _ c f.conj p), labelGL_val, leftMatrix_mulVec]
    rfl
  obtain ⟨B, e, h⟩ := labels a n m i r st b
  exact ⟨B, ⟨e, @h⟩⟩
omit [NumberField k] [ConnectedSpace (PrimeSpectrum A)] [CurveComponents]
namespace PathTag
variable {a n m} {B : FinEt k A}
    (T : PathTag a α n m B)
lemma tr {z : Sol ι A} (p : ProPath x z) (u) :
    T.label b z (B.tr p u) = b.proLabel (ZMod m) n p * T.label b x u := by
  have h := T.rule b b ⟨1, x, .one _, p⟩ u
  simp only [mat, PathBasis.galMatrix_one, map_one, mul_one, labelGL_val, leftMatrix_mulVec] at h
  exact Subtype.ext (coeff_injective h)
omit [SmoothCurve k A] [ProGalois] in
lemma conj {σ : Gal(ℂ/ℚ)} {u : B.Fiber x} {v : B.Fiber y} (c : Sol.Conj σ u v) :
    (T.label b' y v).val.coeff =
      (GeneralLinearGroup.map (ZHat.mod m)
        (b.galMatrix n b' (a.extend ι) x (a.extend ι') y σ)).val *ᵥ
          (T.label b x u).val.coeff := by
  have h := T.rule b b' ⟨σ, y, c.base, .refl y⟩ u
  simp only [Arrow.act, Equiv.trans_apply, B.tr_refl, Equiv.refl_apply,
    mat, b'.proLabel_refl, map_one, one_mul] at h
  rwa [c.conj_eq] at h
end PathTag
namespace FrameTag
variable {a n m} {B : FinEt k A}
    (T : FrameTag a α n m B)
public def tag (u : Sol ι B) : GroupMat α n m :=
  T.label b (B.proj ι u) (B.fiberEquiv _ ⟨u, rfl⟩)
omit [SmoothCurve k A] [ProGalois] in
lemma bijective : Bijective fun u => (B.proj ι u, T.tag b u) := by
  have aux (x) (u) (h : B.proj ι u = x) :
      T.tag b u = T.label b x (B.fiberEquiv _ ⟨u, h⟩) := by
    subst x
    rfl
  constructor
  · intro u v h
    have hu : B.proj ι u = B.proj ι v := congrArg Prod.fst h
    have k : T.tag b u = T.tag b v := congrArg Prod.snd h
    rw [aux _ u hu, aux _ v rfl] at k
    exact congrArg Subtype.val ((B.fiberEquiv _).injective ((T.label b _).injective k))
  · rintro ⟨x, g⟩
    obtain ⟨u, rfl⟩ := (T.label b x).surjective g
    obtain ⟨⟨w, h⟩, rfl⟩ := (B.fiberEquiv _).surjective u
    exact ⟨w, Prod.ext h (aux _ _ h)⟩
lemma tag_tr {u v : Sol ι B} (p : ProPath u v) :
    T.tag b v = labelGL (b.proLabel (ZMod m) n (p.map (B.proj ι))) * T.tag b u := by
  have h := T.rule b b ⟨1, _, .one _, p.map (B.proj ι)⟩ (B.fiberEquiv _ ⟨u, rfl⟩)
  simp only [mat, b.galMatrix_one, map_one, mul_one] at h
  have e : (Arrow.mk 1 _ (.one (B.proj ι u)) (p.map (B.proj ι))).act B
      (B.fiberEquiv _ ⟨u, rfl⟩) = B.fiberEquiv _ ⟨v, rfl⟩ :=
    (B.tr_eq_iff _ (B.fiberEquiv _ ⟨u, rfl⟩) _).mpr ⟨p, rfl⟩
  rw [e] at h
  exact h
omit [SmoothCurve k A] [ProGalois] in
lemma tag_conj {σ : Gal(ℂ/ℚ)} {u : Sol ι B} {v : Sol ι' B}
    (c : Sol.Conj σ u v) :
    T.tag b' v = GeneralLinearGroup.map (ZHat.mod m)
      (b.galMatrix n b' (a.extend ι) (B.proj ι u) (a.extend ι') (B.proj ι' v) σ) * T.tag b u := by
  have c' : Sol.Conj σ (B.fiberEquiv _ ⟨u, rfl⟩) (B.fiberEquiv _ ⟨v, rfl⟩) := c
  have h := T.rule b b' ⟨_, _, c'.base, .refl _⟩ (B.fiberEquiv _ ⟨u, rfl⟩)
  simp only [Arrow.act, Equiv.trans_apply, B.tr_refl, Equiv.refl_apply,
    mat, b'.proLabel_refl, map_one, one_mul] at h
  rw [c'.conj_eq] at h
  exact h
end FrameTag
end OAI.NumberTheory.Transcendence.Curves.FiniteLabels
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RSys.Generated ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups.RSys
open Matrix
open scoped Kronecker
open Function (Injective Surjective Bijective Exact)
variable {K L : IntermediateField ℚ ℂ} {I J : Type*}
variable {n m l p : Type}
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable [DecidableEq l] [Fintype l] [DecidableEq p] [Fintype p]
variable (X : RSys K I n) (Y : RSys K I m) (Z : RSys K I l) (W : RSys K I p)
namespace GeneratedBy
lemma unit : (RSys.unit K I).GeneratedBy X :=
  ⟨.one, .refl _⟩
variable {X Y Z}
lemma sum (h : X.GeneratedBy Z) (h' : Y.GeneratedBy Z) :
    (X.sum Y).GeneratedBy Z :=
  let ⟨e, he⟩ := h
  let ⟨f, hf⟩ := h'
  ⟨.plus e f, he.sum hf⟩
lemma tens (h : X.GeneratedBy Z) (h' : Y.GeneratedBy Z) :
    (X.tens Y).GeneratedBy Z :=
  let ⟨e, he⟩ := h
  let ⟨f, hf⟩ := h'
  ⟨.tens e f, he.tens hf⟩
lemma dual (h : X.GeneratedBy Y) :
    X.dual.GeneratedBy Y :=
  let ⟨e, he⟩ := h
  ⟨.dual e, he.dual⟩
lemma subquotient (h : Y.GeneratedBy Z) (h' : X.Subquotient Y) :
    X.GeneratedBy Z :=
  let ⟨e, he⟩ := h
  ⟨e, h'.trans he⟩
end GeneratedBy
lemma tensorClosed_principal : X.Principal.TensorClosed where
  unit := GeneratedBy.unit X
  sum _ _ _ _ _ _ _ _ := GeneratedBy.sum
  tens _ _ _ _ _ _ _ _ := GeneratedBy.tens
  dual _ _ _ _ := GeneratedBy.dual
  subquotient _ _ _ _ _ _ _ _ := GeneratedBy.subquotient
lemma principal_apply : Y.Principal X ↔ X.GeneratedBy Y := Iff.rfl
lemma principal_self : X.Principal X := GeneratedBy.refl X
lemma eval_generatedBy (e : TensorExpr) : (X.eval e).GeneratedBy X :=
  ⟨e, .refl _⟩
lemma sum_generatedBy_iff :
    (X.sum Y).GeneratedBy Z ↔ X.GeneratedBy Z ∧ Y.GeneratedBy Z :=
  ⟨fun h => ⟨h.subquotient (X.subquotient_sum_left Y),
    h.subquotient (X.subquotient_sum_right Y)⟩,
    fun h => h.1.sum h.2⟩
variable {X Y Z W} {P Q : Pred K I}
lemma GeneratedBy.trans (h : X.GeneratedBy Y) (h' : Y.GeneratedBy Z) :
    X.GeneratedBy Z :=
  Z.tensorClosed_principal.generatedBy h' h
lemma GeneratedBy.eval (h : X.GeneratedBy Y) (e : TensorExpr) :
    (X.eval e).GeneratedBy Y :=
  (X.eval_generatedBy e).trans h
lemma Pred.TensorClosed.principal_le (h : P.TensorClosed) (hX : P X) :
    X.Principal ≤ P :=
  fun _ _ _ _ hY => h.generatedBy hX hY
lemma Pred.TensorClosed.principal_le_iff (h : P.TensorClosed) :
    X.Principal ≤ P ↔ P X :=
  ⟨fun h' => h' _ _ _ X X.principal_self, h.principal_le⟩
lemma GeneratedBy.principal_le (h : X.GeneratedBy Y) :
    X.Principal ≤ Y.Principal :=
  Y.tensorClosed_principal.principal_le h
lemma principal_le_principal :
    X.Principal ≤ Y.Principal ↔ X.GeneratedBy Y :=
  Y.tensorClosed_principal.principal_le_iff
lemma principal_eq_principal :
    X.Principal = Y.Principal ↔ X.GeneratedBy Y ∧ Y.GeneratedBy X :=
  le_antisymm_iff.trans (and_congr principal_le_principal principal_le_principal)
lemma Isomorphic.generatedBy (h : X.Isomorphic Y) :
    X.GeneratedBy Y :=
  h.subquotient.generatedBy
lemma Isomorphic.principal_eq (h : X.Isomorphic Y) : X.Principal = Y.Principal :=
  principal_eq_principal.mpr ⟨h.generatedBy, h.symm.generatedBy⟩
lemma Isomorphic.generatedBy_iff (h : X.Isomorphic Y) (h' : Z.Isomorphic W) :
    X.GeneratedBy Z ↔ Y.GeneratedBy W := by
  simp only [← principal_le_principal, h.principal_eq, h'.principal_eq]
lemma principal_dual (X : RSys K I n) : X.dual.Principal = X.Principal :=
  principal_eq_principal.mpr
    ⟨(GeneratedBy.refl X).dual, (GeneratedBy.refl X.dual).dual⟩
lemma dual_generatedBy_iff : X.dual.GeneratedBy Y ↔ X.GeneratedBy Y :=
  ⟨fun h => h.dual, GeneratedBy.dual⟩
lemma generatedBy_dual_iff : X.GeneratedBy Y.dual ↔ X.GeneratedBy Y := by
  simp only [← principal_apply, principal_dual]
lemma principal_reindex (X : RSys K I n) (e : n ≃ m) :
    (X.reindex e).Principal = X.Principal :=
  (X.isomorphic_reindex e).symm.principal_eq
lemma GeneratedBy.reindex (h : X.GeneratedBy Y) (e : n ≃ l) :
    (X.reindex e).GeneratedBy Y :=
  h.subquotient (X.reindex_subquotient e)
namespace Pred
lemma generate_mono : Monotone (Generate (K := K) (I := I)) :=
  fun _ Q le => generate_le (le.trans (le_generate Q)) Q.tensorClosed_generate
lemma TensorClosed.generate_le_iff (h : Q.TensorClosed) :
    P.Generate ≤ Q ↔ P ≤ Q :=
  ⟨(le_generate P).trans, fun le => Pred.generate_le le h⟩
lemma TensorClosed.generate_eq (h : P.TensorClosed) : P.Generate = P :=
  le_antisymm (h.generate_le_iff.mpr le_rfl) (le_generate P)
lemma generate_generate (P : Pred K I) : P.Generate.Generate = P.Generate :=
  P.tensorClosed_generate.generate_eq
lemma generate_bot : Generate (⊥ : Pred K I) = (unit K I).Principal :=
  le_antisymm (generate_le bot_le (tensorClosed_principal _))
    ((tensorClosed_generate _).principal_le Generate.unit)
lemma apply_le (h : P ≤ Q) (hX : P X) : Q X :=
  h _ _ _ _ hX
lemma inf_iff : (P ⊓ Q) X ↔ P X ∧ Q X := Iff.rfl
lemma sup_iff : (P ⊔ Q) X ↔ P X ∨ Q X := Iff.rfl
variable {α : Sort*} (p : α → Pred K I) (X)
lemma iInf_iff : (⨅ i, p i) X ↔ ∀ i, p i X := by
  simp only [iInf_apply, iInf_Prop_eq]
lemma iSup_iff : (⨆ i, p i) X ↔ ∃ i, p i X := by
  simp only [iSup_apply, iSup_Prop_eq]
variable {X p}
lemma tensorClosed_iff_generate_le : P.TensorClosed ↔ P.Generate ≤ P :=
  ⟨fun h => h.generate_eq.le, fun h =>
    (le_antisymm h (le_generate _)) ▸ P.tensorClosed_generate⟩
lemma TensorClosed.inf (h : P.TensorClosed) (h' : Q.TensorClosed) :
    (P ⊓ Q).TensorClosed :=
  tensorClosed_iff_generate_le.mpr
    (le_inf (generate_le inf_le_left h) (generate_le inf_le_right h'))
lemma tensorClosed_iInf (h : ∀ i, (p i).TensorClosed) :
    (⨅ i, p i).TensorClosed :=
  tensorClosed_iff_generate_le.mpr (le_iInf fun i => generate_le (iInf_le p i) (h i))
lemma tensorClosed_top : TensorClosed (⊤ : Pred K I) :=
  tensorClosed_iff_generate_le.mpr le_top
lemma exists_both_of_directed (h : Directed (· ≤ ·) p)
    (hx : (⨆ i, p i) X) (hy : (⨆ i, p i) Y) :
    ∃ i, p i X ∧ p i Y := by
  obtain ⟨i, hi⟩ := (iSup_iff _ _).mp hx
  obtain ⟨j, hj⟩ := (iSup_iff _ _).mp hy
  obtain ⟨k, hik, hjk⟩ := h i j
  exact ⟨k, apply_le hik hi, apply_le hjk hj⟩
lemma tensorClosed_iSup_of_directed [Nonempty α] (h : ∀ i, (p i).TensorClosed)
    (hd : Directed (· ≤ ·) p) :
    (⨆ i, p i).TensorClosed where
  unit := (iSup_iff _ _).mpr ⟨Classical.arbitrary α, (h _).unit⟩
  sum _ _ _ _ _ _ _ _ hx hy := by
    obtain ⟨i, hx', hy'⟩ := exists_both_of_directed hd hx hy
    exact apply_le (le_iSup p i) ((h i).sum hx' hy')
  tens _ _ _ _ _ _ _ _ hx hy := by
    obtain ⟨i, hx', hy'⟩ := exists_both_of_directed hd hx hy
    exact apply_le (le_iSup p i) ((h i).tens hx' hy')
  dual _ _ _ _ hx := by
    obtain ⟨i, hx'⟩ := (iSup_iff _ _).mp hx
    exact apply_le (le_iSup p i) ((h i).dual hx')
  subquotient _ _ _ _ _ _ _ _ hx he := by
    obtain ⟨i, hx'⟩ := (iSup_iff _ _).mp hx
    exact apply_le (le_iSup p i) ((h i).subquotient hx' he)
lemma generate_iSup_of_directed [Nonempty α] (hd : Directed (· ≤ ·) p) :
    (⨆ i, p i).Generate = ⨆ i, (p i).Generate := by
  apply le_antisymm _ (iSup_le (fun i => generate_mono (le_iSup p i)))
  apply generate_le (iSup_mono fun i => le_generate _)
  apply tensorClosed_iSup_of_directed (fun i => tensorClosed_generate _)
  intro i j
  obtain ⟨k, hik, hjk⟩ := hd i j
  exact ⟨k, generate_mono hik, generate_mono hjk⟩
namespace TensorClosed
lemma mono (h : P.TensorClosed) (hy : P Y) {f : Matrix m n ℂ}
    (hf : X.IsHom Y f) (hi : Injective f.mulVec) : P X :=
  h.subquotient hy (.of_mono hf hi)
lemma epi (h : P.TensorClosed) (hx : P X) {f : Matrix m n ℂ}
    (hf : X.IsHom Y f) (hs : Surjective f.mulVec) : P Y :=
  h.subquotient hx (.of_epi hf hs)
lemma iso (h : P.TensorClosed) (hx : P X) (e : X.Isomorphic Y) : P Y :=
  h.subquotient hx e.symm.subquotient
lemma iso_iff (h : P.TensorClosed) (e : X.Isomorphic Y) : P X ↔ P Y :=
  ⟨fun hx => h.iso hx e, fun hy => h.iso hy e.symm⟩
lemma dual_iff (h : P.TensorClosed) : P X.dual ↔ P X :=
  ⟨fun hx => h.dual hx, fun hx => h.dual hx⟩
lemma sum_iff (h : P.TensorClosed) : P (X.sum Y) ↔ P X ∧ P Y :=
  ⟨fun hxy => ⟨h.subquotient hxy (X.subquotient_sum_left Y),
    h.subquotient hxy (X.subquotient_sum_right Y)⟩,
    fun hxy => h.sum hxy.1 hxy.2⟩
end TensorClosed
lemma TensorClosed.of_epi (unit : P (RSys.unit K I))
    (sum : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄, P A → P B → P (A.sum B))
    (tens : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄, P A → P B → P (A.tens B))
    (dual : ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃A : RSys K I a⦄, P A → P A.dual)
    (epi : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ ⦃f : Matrix b a ℂ⦄,
      P A → A.IsHom B f → Surjective f.mulVec → P B) :
    P.TensorClosed where
  unit := unit
  sum := sum
  tens := tens
  dual := dual
  subquotient _ _ _ _ _ _ _ _ hy h := by
    obtain ⟨_, _, _, _, hi, hi', hq, hq'⟩ := h
    exact epi (dual (epi (dual hy) hi.dual (msurj_transpose.mpr hi'))) hq hq'
lemma TensorClosed.of_mono (unit : P (RSys.unit K I))
    (sum : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄, P A → P B → P (A.sum B))
    (tens : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄, P A → P B → P (A.tens B))
    (dual : ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃A : RSys K I a⦄, P A → P A.dual)
    (mono : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ ⦃f : Matrix b a ℂ⦄,
      P B → A.IsHom B f → Injective f.mulVec → P A) :
    P.TensorClosed :=
  .of_epi unit sum tens dual <| by
    intro _ _ _ _ _ _ _ _ _ hx hf hs
    exact dual (mono (dual hx) hf.dual (minj_transpose.mpr hs))
end Pred
namespace GeneratedBy
variable {motive : ∀ {a : Type} [DecidableEq a] [Fintype a] (A : RSys K I a),
  A.GeneratedBy Y → Prop}
variable
    (base : motive Y (.refl _))
    (unit : motive (RSys.unit K I) (.unit _))
    (sum : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄
      (h : A.GeneratedBy Y) (k : B.GeneratedBy Y),
      motive A h → motive B k → motive (A.sum B) (h.sum k))
    (tens : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄
      (h : A.GeneratedBy Y) (k : B.GeneratedBy Y),
      motive A h → motive B k → motive (A.tens B) (h.tens k))
    (dual : ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃A : RSys K I a⦄
      (h : A.GeneratedBy Y),
      motive A h → motive A.dual h.dual)
include base unit sum tens dual
lemma induction
    (subquotient : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄
      (h : B.GeneratedBy Y) (k : A.Subquotient B),
      motive B h → motive A (h.subquotient k))
    {a : Type} [DecidableEq a] [Fintype a] {A : RSys K I a}
    (h : A.GeneratedBy Y) :
    motive A h := by
  suffices aux : ∀ e : TensorExpr, motive (Y.eval e) (Y.eval_generatedBy e) by
    obtain ⟨e, he⟩ := h
    exact subquotient _ he (aux e)
  intro e
  induction e with
  | x => exact base
  | one => exact unit
  | plus _ _ ih jh => exact sum _ _ ih jh
  | tens _ _ ih jh => exact tens _ _ ih jh
  | dual _ ih => exact dual _ ih
lemma induction_epi
    (epi : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ ⦃f : Matrix b a ℂ⦄
      (h : A.GeneratedBy Y) (hf : A.IsHom B f) (hs : Surjective f.mulVec),
      motive A h → motive B (h.subquotient (.of_epi hf hs)))
    {a : Type} [DecidableEq a] [Fintype a] {A : RSys K I a}
    (h : A.GeneratedBy Y) :
    motive A h := by
  refine GeneratedBy.induction base unit sum tens dual ?_ h
  intro _ _ _ _ _ _ _ _ h k ih
  obtain ⟨_, _, _, _, hi, hi', hq, hq'⟩ := k
  exact epi _ hq hq' (dual _ (epi _ hi.dual (msurj_transpose.mpr hi') (dual h ih)))
lemma induction_mono
    (mono : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ ⦃f : Matrix b a ℂ⦄
      (h : B.GeneratedBy Y) (hf : A.IsHom B f) (hi : Injective f.mulVec),
      motive B h → motive A (h.subquotient (.of_mono hf hi)))
    {a : Type} [DecidableEq a] [Fintype a] {A : RSys K I a}
    (h : A.GeneratedBy Y) :
    motive A h := by
  refine induction_epi base unit sum tens dual ?_ h
  intro _ _ _ _ _ _ _ _ _ h hf hs ih
  exact dual _ (mono _ hf.dual (minj_transpose.mpr hs) (dual h ih))
end GeneratedBy
lemma principal_sum (X : RSys K I n) (Y : RSys K I m) :
    (X.sum Y).Principal = Pred.Generate (X.Principal ⊔ Y.Principal) :=
  le_antisymm
    ((Pred.tensorClosed_generate _).principal_le (.sum
      (.of (Or.inl X.principal_self)) (.of (Or.inr Y.principal_self))))
    (Pred.generate_le
      (sup_le (X.generatedBy_sum_left Y).principal_le (X.generatedBy_sum_right Y).principal_le)
      (tensorClosed_principal _))
lemma Pred.SinglyGenerated.tensorClosed (h : P.SinglyGenerated) : P.TensorClosed := by
  obtain ⟨_, _, rfl⟩ := h
  exact tensorClosed_principal _
lemma Pred.SinglyGenerated.generate_sup (h : P.SinglyGenerated) (h' : Q.SinglyGenerated) :
    (Pred.Generate (P ⊔ Q)).SinglyGenerated := by
  obtain ⟨_, X, rfl⟩ := h
  obtain ⟨_, Y, rfl⟩ := h'
  rw [← principal_sum]
  exact singlyGenerated_principal _
namespace GeneratedBy
variable {U : RSys L J n} {V : RSys L J m}
lemma transfer (h : U.GeneratedBy V)
    (h' : ∀ e S, ((V.eval e).sum U).IsSub S → ((Y.eval e).sum X).IsSub S) :
    X.GeneratedBy Y :=
  let ⟨e, he⟩ := h
  ⟨e, he.transfer (h' e)⟩
lemma of_gen (h : U.GeneratedBy V)
    (h' : ∀ i, ∃ j, X.gen i = U.gen j ∧ Y.gen i = V.gen j) :
    X.GeneratedBy Y := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, he.of_gen fun i => ?_⟩
  obtain ⟨j, hx, hy⟩ := h' i
  exact ⟨j, hx, by rw [eval_gen, eval_gen, hy]⟩
lemma of_reads (h : U.GeneratedBy V)
    {r : Gen K I → J} (hX : Reads r U X) (hY : Reads r V Y) :
    X.GeneratedBy Y :=
  h.transfer fun e _ hS => hS.of_reads ((hY.eval e).sum hX)
end GeneratedBy
end OAI.NumberTheory.Transcendence.Groups.RSys
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Lift.Signals ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix
open scoped Kronecker
variable (P : Config)
variable {R : Type*} [CommRing R]
variable (i : P.B.Island) (k : P.B.Slot)
public def key (j : P.B.I i) : P.Key := ⟨i,k,j⟩
public def atKey (R : Type*) [Zero R] [One R] (p : P.Key) : Matrix P.T P.V R :=
  .of fun t v => if t = (p,v) then 1 else 0
public def select (u : P.B.I i → ℤ) : Matrix P.T P.V ℤ :=
  ∑ j, u j • P.atKey ℤ (P.key i k j)
public def x (u : P.B.Row → P.B.I i → ℤ) : P.L.XDir ℤ :=
  .of fun (a,t) v => P.select i k (u a) t v
lemma cell_x (u) (y : P.L.YDir ℤ) (c) :
    P.L.cell (P.x i k u * y) c = P.select i k (u c.2) *ᵥ y.col c.1 := rfl
lemma vecMul_atKey (l : P.T → R) (p) :
    l ᵥ* P.atKey R p = fun v => l (p,v) := by
  ext v
  simp [vecMul, dotProduct, atKey]
lemma cast_select (u) :
    (Matrix.map (P.select i k u) (Int.castRingHom R)) =
      ∑ j, (u j : R) • P.atKey R (P.key i k j) := by
  ext t v
  simp only [select, Matrix.sum_apply, map_apply, Matrix.smul_apply]
  simp [atKey]
lemma vecMul_select (l : P.T → R) (u) :
    l ᵥ* (Matrix.map (P.select i k u) (Int.castRingHom R)) =
      ∑ j, (u j : R) • fun v => l (P.key i k j,v) := by
  rw [cast_select, vecMul_sum]
  simp_rw [vecMul_smul, vecMul_atKey]
lemma sense_x (l : P.T → R) (u) (a : P.B.Row) :
    (P.L.sense l * (Matrix.map (P.x i k u) (Int.castRingHom R))).row a =
      ∑ j, (u a j : R) • fun v => l (P.key i k j,v) := by
  rw [← vecMul_select]
  exact funext fun v => P.L.sense_mul _ _ a v
lemma x_neg (u) : P.x i k (-u) = -P.x i k u := by
  ext ⟨a,t⟩ v
  simp [x, select]
lemma copies_atKey (A : GL P.V R) (p) :
    (Groups.glCopies P.Key A).val * P.atKey R p = P.atKey R p * A.val := by
  ext ⟨q,v⟩ w
  simp [mul_apply, atKey, Groups.glCopies_val_apply]
  by_cases h : q = p <;> simp [h]
lemma copies_select (A : GL P.V R) (u) :
    (Groups.glCopies P.Key A).val * (Matrix.map (P.select i k u) (Int.castRingHom R)) =
      (Matrix.map (P.select i k u) (Int.castRingHom R)) * A.val := by
  rw [cast_select, Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [Matrix.mul_smul, Matrix.smul_mul, copies_atKey]
lemma copies_x (A : GL P.V R) (u) :
    (P.L.repeatRows (Groups.glCopies P.Key A)).val * (Matrix.map (P.x i k u) (Int.castRingHom R)) =
      (Matrix.map (P.x i k u) (Int.castRingHom R)) * A.val := by
  ext ⟨a,t⟩ v
  change _ = ((Matrix.map (P.select i k (u a)) (Int.castRingHom R)) * A.val) t v
  rw [← copies_select]
  simp only [repeatRows]
  rw [mul_apply, Fintype.sum_prod_type]
  simp [one_apply]
  rfl
public def arg (u : P.B.I i → ℤ) (v : P.V → ℤ) : P.B.I i → ℤ :=
  ∑ j, u j • (P.s.M i j *ᵥ v)
lemma cast_arg (u v) :
    (Int.castRingHom R ∘ (P.arg i u v)) =
      ∑ j, (u j : R) • ((Matrix.map (P.s.M i j) (Int.castRingHom R)) *ᵥ (Int.castRingHom R ∘ v)) := by
  ext a
  simp [arg, mulVec, dotProduct, Finset.sum_apply]
lemma cast_mulVec {a b : Type*} [Fintype a] (A : Matrix b a ℤ) (v : a → ℤ) :
    (Int.castRingHom R ∘ (A *ᵥ v)) = (Matrix.map A (Int.castRingHom R)) *ᵥ (Int.castRingHom R ∘ v) :=
  funext ((Int.castRingHom R).map_mulVec A v)
lemma detect (u v) (l : P.T → R) (r : P.B.I i → R)
    (h : ∀ j, (fun w => l (P.key i k j,w)) = r ᵥ* (Matrix.map (P.s.M i j) (Int.castRingHom R))) :
    l ⬝ᵥ (Int.castRingHom R ∘ (P.select i k u *ᵥ v)) = r ⬝ᵥ (Int.castRingHom R ∘ (P.arg i u v)) := by
  rw [cast_mulVec, dotProduct_mulVec, vecMul_select, sum_dotProduct,
    cast_arg, dotProduct_sum]
  simp_rw [h, smul_dotProduct, dotProduct_smul, dotProduct_mulVec]
lemma arg_w_mod (u) :
    (Int.castRingHom P.Zn ∘ (P.arg i u P.w)) = P.κ.val • (Int.castRingHom P.Zn ∘ u) := by
  rw [cast_arg, w_mod]
  simp_rw [P.activates i]
  ext j
  simp [Finset.sum_apply, Pi.single_apply, mul_comm]
lemma arg_zero (u) :
    P.arg i u 0 = 0 := by simp [arg]
public def offset (u : P.B.I i → ℤ) (v : P.V → ℤ) : P.B.W → ℤ :=
  P.B.T i k *ᵥ P.arg i u v
public def link (E : P.B.W → R) : P.T → R
  | (⟨i,k,j⟩,v) =>
    (E ᵥ* (Matrix.map (P.B.T i k) (Int.castRingHom R)) ᵥ* (Matrix.map (P.s.M i j) (Int.castRingHom R))) v
lemma link_select (u v) (E : P.B.W → R) :
    P.link E ⬝ᵥ (Int.castRingHom R ∘ (P.select i k u *ᵥ v)) =
      E ⬝ᵥ (Int.castRingHom R ∘ (P.offset i k u v)) := by
  rw [offset, cast_mulVec (P.B.T i k), dotProduct_mulVec E]
  apply detect
  exact fun _ => rfl
public def padLink (t : P.Pad) : P.T → P.Zn
  | (⟨i,_,j⟩,v) => (P.pad i t ᵥ* (Matrix.map (P.s.M i j) (Int.castRingHom P.Zn))) v
public def twist (σ : P.Gal) := Groups.glCopies P.Key (P.gale σ)⁻¹
public def padC (a : P.Znˣ) : P.L.PadRule ℂ :=
  fun z => diagonal (fun t => ZMod.stdAddChar (a.val * (P.padLink t ⬝ᵥ z)))
public def cyc (σ : P.Gal) := modCyc P.B.n σ.val
public def padQ : P.L.PadRule qbar :=
  fun z => diagonal (fun t => tateChar P.B.n (P.padLink t ⬝ᵥ z))
lemma padC_rep (a) : P.L.PadRep (P.padC a) where
  zero := by simp [padC]
  add := by
    intros
    rw [padC, padC, padC, diagonal_mul_diagonal]
    simp [dotProduct_add, mul_add, AddChar.map_add_eq_mul]
public def emb (σ : P.Gal) : qbar →+* ℂ :=
  qbar.val.toRingHom.comp σ.val.toAlgHom.toRingHom
lemma map_padQ (σ : P.Gal) (z) :
    (P.padQ z).map (P.emb σ) = P.padC (P.cyc σ) z := by
  ext s t
  by_cases h : s = t
  · rw [padQ, map_apply, padC, h, diagonal_apply_eq, diagonal_apply_eq]
    change (σ.val _ : ℂ) = _
    rw [gal_tateChar, coe_tateChar]
    rfl
  · simp [padQ, padC, h]
public structure Mode where
  σ : P.Gal
  fixed : σ.val ∈ GK P.s.K
  pad : P.B.Pad
  τ : P.Znˣ
  rel : ∀ i t, P.s.Rel σ τ i (P.pad i t) (pad i t)
public def home : P.Mode where
  σ := 1
  fixed := (GK _).one_mem
  pad := P.pad
  τ := 1
  rel := by simp [Seed.Rel]
public def freq (m : P.Mode) := P.cyc m.σ * m.τ
lemma freq_home : P.freq P.home = 1 := by simp [freq, cyc, home]
lemma pad_select (u v) (m : P.Mode) (t) :
    P.padLink t ⬝ᵥ
      ((P.twist m.σ).val *ᵥ (Int.castRingHom P.Zn ∘ (P.select i k u *ᵥ v))) =
        m.τ.val * (m.pad i t ⬝ᵥ (Int.castRingHom P.Zn ∘ (P.arg i u v))) := by
  rw [dotProduct_mulVec, ← smul_eq_mul, ← smul_dotProduct]
  refine P.detect i k u v _ _ (fun j => ?_)
  rw [smul_vecMul, ← m.rel i t j]
  have he :
      (P.padLink t ᵥ* (P.twist m.σ).val) ᵥ* P.atKey P.Zn (P.key i k j) =
      (P.pad i t ᵥ* (Matrix.map (P.s.M i j) (Int.castRingHom P.Zn))) ᵥ* (P.gale m.σ)⁻¹.val := by
    rw [twist, vecMul_vecMul, copies_atKey, ← vecMul_vecMul, vecMul_atKey]
    rfl
  rwa [vecMul_atKey, gale_inv_val] at he
variable (E : P.B.W → ℂ) (σ : P.Gal)
public def sys : P.L.System where
  C := P.C
  ℓ := P.link E
  twist := P.twist σ
  p := P.padC (P.cyc σ)
  padRep := P.padC_rep _
lemma sys_dx (u) {m : ℕ} (j : P.Spine m) :
    (P.sys E σ).dx (P.x i k u) (P.F m σ j) =
      (Matrix.map (P.x i k u) (Int.castRingHom P.Zn)) * (P.frame j.1).val := by
  simp only [System.dx, System.turn, sys, twist, F_eq, Units.val_mul]
  rw [copies_x, Matrix.mul_assoc]
  simp
end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Braid.Sample ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid
open Shape MatrixApprox Arith Tensor Tensor.Dual
namespace Sample
public abbrev Poly := MvPolynomial ℂ qbar
public abbrev free : ℂ → Poly := MvPolynomial.X
public abbrev coeff : qbar →+* Poly := MvPolynomial.C
public abbrev embed : qbar →+* ℂ := qbar.val.toRingHom
public def actual : Poly →+* ℂ := MvPolynomial.eval₂Hom embed id
theorem actual_free (z : ℂ) : actual (free z) = z :=
  MvPolynomial.eval₂Hom_X' ..
theorem actual_coeff (z : qbar) : actual (coeff z) = z :=
  MvPolynomial.eval₂Hom_C ..
public abbrev Grid (x : ℂ → qbar) := ∀ z, IsOfFinOrder (x z)
public abbrev eval (x : ℂ → qbar) := MvPolynomial.eval x
theorem eval_coeff (x : ℂ → qbar) (z : qbar) : eval x (coeff z) = z :=
  MvPolynomial.eval_C ..
public def Bound (v : Emb qbar) (p : Poly) (a : ℝ) :=
  ∀ ⦃x⦄, Grid x → v.abv (eval x p) ≤ Real.exp a
variable {v : Emb qbar} {p q : Poly} {a b : ℝ}
namespace Bound
theorem mono (h : Bound v p a) (e : a ≤ b) : Bound v p b :=
  fun _ hx => (h hx).trans (Real.exp_le_exp.mpr e)
theorem zero : Bound v 0 a := by
  intro x _
  rw [map_zero, map_zero]
  exact (Real.exp_pos _).le
theorem one : Bound v 1 0 := by
  intro x _
  simp
theorem mul (h : Bound v p a) (k : Bound v q b) : Bound v (p*q) (a+b) := by
  intro x hx
  rw [map_mul]
  exact v.abv_mul_le (h hx) (k hx)
theorem mul₀ (h : Bound v p 0) (k : Bound v q a) : Bound v (p*q) a :=
  (h.mul k).mono (zero_add _).le
theorem add (h : Bound v p a) (k : Bound v q a) :
    Bound v (p+q) (v.arch (Real.log 2) + a) := by
  intro x hx
  rw [map_add]
  exact v.abv_add_le (h hx) (k hx)
theorem sum {I : Type} [Fintype I] {p : I → Poly} (h : ∀ i, Bound v (p i) a) :
    Bound v (∑ i, p i) (v.arch (logCard I) + a) := by
  intro x hx
  rw [map_sum, logCard, Nat.card_eq_fintype_card]
  exact v.abv_sum_le (fun i _ => h i hx)
theorem matMul {I J K : Type} [Fintype J]
    {A : Matrix I J Poly} {B : Matrix J K Poly}
    (h : ∀ i j, Bound v (A i j) a) (k : ∀ j t, Bound v (B j t) b)
    (i : I) (t : K) :
    Bound v ((A * B) i t) (v.arch (logCard J) + (a+b)) :=
  sum (fun j => (h i j).mul (k j t))
theorem coeff {z : qbar} (h : v.abv z ≤ Real.exp a) : Bound v (coeff z) a := by
  intro x _
  rw [eval_coeff]
  exact h
theorem free (z : ℂ) : Bound v (free z) 0 := by
  intro x hx
  rw [show eval x (Sample.free z) = x z from MvPolynomial.eval_X .., Real.exp_zero,
    ← v.norm_hom]
  have h : IsOfFinOrder (v.hom (x z)) := v.hom.toMonoidHom.isOfFinOrder (hx z)
  exact h.norm_eq_one.le
end Bound
public def archAt (σ : qbar →+* ℂ) : Emb qbar := ⟨none, σ⟩
theorem archAt_arch (σ : qbar →+* ℂ) (a : ℝ) : (archAt σ).arch a = a :=
  if_pos rfl
theorem grid_free {x : ℂ → qbar} (hx : Grid x) (σ : qbar →+* ℂ) (z : ℂ) :
    ‖(σ.comp (eval x)) (free z)‖ ≤ Real.exp 0 :=
  Bound.free (v := archAt σ) z hx
theorem packet_of_poly {I : Type} {L : Layout Plane I} {price B : ℝ} (T : I → Poly)
    (ht : ∀ i v, Bound v (T i) (v.arch (Real.log 2 * B)))
    (hc : ∀ σ : Poly →+* ℂ, TP L (σ ∘ T) price) :
    actual ∘ T ∈ packet L B price := by
  refine mem_packet_of_grid T ?_ id
  intro x hx
  refine ⟨?_, ?_, fun σ => hc (σ.comp _)⟩
  · intro i
    refine (Emb.isIntegral_iff _).mpr fun v hv => ?_
    simpa only [Emb.arch, if_neg hv, Real.exp_zero] using! ht i v hx
  · intro σ i
    rw [Real.rpow_def_of_pos (by norm_num)]
    simpa only [archAt_arch] using! ht i (archAt σ) hx
variable {P : Shape}
public def sample (f : P.Frame ℂ) (G : P.Gate Poly) : P.Panel → Poly :=
  P.run (free ∘ f) G
theorem bound_sample (f : P.Frame ℂ) {G : P.Gate Poly}
    (h : ∀ w t o, Bound v (G w t o) a) (z : P.Panel) :
    Bound v (sample f G z) a := by
  rw [sample, run]
  split
  · exact (((Bound.free _).mul₀ (Bound.free _)).mul₀ (Bound.free _)).mul₀ (h ..)
  · exact Bound.zero
public def spec (G : P.Gate Poly) (σ : Poly →+* ℂ) : P.Gate ℂ :=
  fun w => (G w).map σ
theorem spec_add (G H : P.Gate Poly) (σ : Poly →+* ℂ) :
    spec (G+H) σ = spec G σ + spec H σ := by
  funext w
  exact Matrix.ext (fun i j => map_add σ _ _)
theorem map_sample (f : P.Frame ℂ) (G : P.Gate Poly) (σ : Poly →+* ℂ) :
    σ ∘ sample f G = P.run (σ ∘ free ∘ f) (spec G σ) :=
  funext (P.run_map σ _ G)
theorem actual_sample (f : P.Frame ℂ) (G : P.Gate Poly) :
    actual ∘ sample f G = P.run f (spec G actual) := by
  rw [map_sample, show actual ∘ free ∘ f = f from funext (fun _ => actual_free _)]
theorem height_sample (f : P.Frame ℂ) {G : P.Gate Poly} {d : Emb qbar → ℝ} {H : ℝ}
    (h : ∀ v w t o, Bound v (G w t o) (d v)) (budget : Emb.Budget d H)
    {x : ℂ → qbar} (hx : Grid x) :
    affineHeight (eval x ∘ sample f G) ≤ H :=
  budget.affineHeight_le (fun v z => bound_sample f (h v) z hx)
theorem packet_sample (f : P.Frame ℂ) {G : P.Gate Poly} {g : Scene} {B price : ℝ}
    (h : ∀ v w t o, Bound v (G w t o) (v.arch (Real.log 2 * B)))
    (hc : ∀ σ F, Bill (P.view g) (P.run F (spec G σ)) price) :
    P.run f (spec G actual) ∈ packet (P.layout g) B (price / Real.log 2) := by
  rw [← actual_sample]
  refine packet_of_poly _ (fun z v => bound_sample f (h v) z) ?_
  intro σ
  rw [map_sample]
  exact (hc σ _).tp
theorem actual_mat {I J : Type} (A : Matrix I J ℂ) :
    (A.map free).map actual = A :=
  Matrix.ext (fun _ _ => actual_free _)
theorem low {H : P.Gate ℂ} {r : ℝ} (h : ∀ w, LowRank r (H w)) :
    ∃ G : P.Gate Poly, spec G actual = H ∧
      (∀ σ w, LowRank r (spec G σ w)) ∧
      ∀ v w t o, Bound v (G w t o) (v.arch (logCard (Fin ⌊r⌋₊))) := by
  choose A B hmul using fun w => (h w).factor_fin
  refine ⟨fun w => (A w).map free * (B w).map free, ?_, ?_, ?_⟩
  · funext w
    rw [spec, Matrix.map_mul, actual_mat, actual_mat, hmul]
  · intro σ w
    rw [spec, Matrix.map_mul]
    refine (LowRank.mul ..).mono ?_
    rw [Fintype.card_fin]
    exact Nat.floor_le (h w).nonneg
  · intro v w t o
    exact (Bound.matMul (fun _ _ => Bound.free _) (fun _ _ => Bound.free _) t o).mono
      (by rw [add_zero, add_zero])
end Sample
open Sample
variable {P : Shape} {g : Scene} {s n : ℕ}
namespace Shape
public def cut (P : Shape) (s : ℕ) := (s : ℝ)^(-50000 : ℤ) * Nat.card P.Msg
namespace Regime
variable (R : P.Regime g s n)
include R
theorem packet_crude (f : P.Frame ℂ) (H : P.Gate ℂ) {B : ℝ} (hB : 0 ≤ B) :
    P.run f H ∈ packet (P.layout g) B ((P.aim g + 4000) / Real.log 2) := by
  let G : P.Gate Poly := fun w => (H w).map free
  have he : spec G actual = H := funext (fun _ => actual_mat _)
  rw [← he]
  exact packet_sample f (fun v _ _ _ => (Bound.free _).mono (v.arch_nonneg (by positivity)))
    (fun _ _ => R.crude ..)
variable {r : ℝ}
theorem fin_bound (hr : 0 ≤ r) (hc : r ≤ P.cut s) :
    logCard (Fin ⌊r⌋₊) ≤ logCard P.Msg := by
  linarith only [R.rank_tiny hr hc, Real.log_nonneg R.one_le]
theorem rough_rank (f : P.Frame ℂ) {H : P.Gate ℂ} (hc : r ≤ P.cut s)
    (h : ∀ w, LowRank r (H w)) :
    Bill (P.view g) (P.run f H) (P.aim g - 10000 * Real.log s) := by
  have hr := (h Classical.ofNonempty).nonneg
  choose A B e using fun w => (h w).factor_fin
  have : (fun w => A w * B w) = H := funext e
  rw [← this]
  exact R.rough_drop (R.rank_tiny hr hc) f A B
variable (D : Program P s n)
private theorem bound_clean (q : D.Key → ℂ) (v : Emb qbar) (w : P.Rail) (t o : P.Msg) :
    Bound v (D.gate (free ∘ q) w t o) (v.arch (5 * logCard P.Msg)) := by
  refine (Bound.sum (a := 0) ?_).mono (by rw [add_zero]; exact v.arch_mono (D.paths R))
  intro p
  rw [Program.term, Program.office, Program.spine]
  repeat' with_reducible apply Bound.mul₀
  · split
    · exact Bound.one
    · exact Bound.zero
  all_goals exact Bound.free _
theorem packet_clean [NeZero n] (q : D.Key → ℂ) (f : P.Frame ℂ) {H : P.Gate ℂ}
    (hc : r ≤ P.cut s) (h : ∀ w, LowRank r (H w))
    {B : ℝ} (hB : Real.log 2 + 5 * logCard P.Msg ≤ Real.log 2 * B) :
    P.run f (D.gate q + H) ∈
      packet (P.layout g) B ((P.aim g - (s : ℝ)^(-8 : ℤ)) / Real.log 2) := by
  obtain ⟨G, hG, lowG, bG⟩ := low h
  let T := D.gate (free ∘ q)
  have m (σ : Poly →+* ℂ) : spec T σ = D.gate (σ ∘ free ∘ q) :=
    funext (fun _ => D.gate_map ..)
  have e : spec (T + G) actual = D.gate q + H := by
    rw [spec_add, m, hG, show actual ∘ free ∘ q = q from funext (fun _ => actual_free _)]
  rw [← e]
  refine packet_sample f ?_ ?_
  · intro v w t o
    have hc' : logCard (Fin ⌊r⌋₊) ≤ 5 * logCard P.Msg := by
      linarith only [R.fin_bound (h w).nonneg hc, logCard_nonneg P.Msg]
    exact ((R.bound_clean D q v w t o).add ((bG v w t o).mono (v.arch_mono hc'))).mono
      (by rw [← v.arch_add]; exact v.arch_mono hB)
  · intro σ f
    rw [spec_add, m, P.run_add]
    exact R.merge R.width (D.price R _ f) (R.rough_rank f hc (lowG σ))
end Regime
public def benchmark (P : Shape) (g : Scene) := P.aim g / Real.log 2
public def discount (s : ℕ) := (s : ℝ)^(-8 : ℤ)
theorem discount_nonneg : 0 ≤ discount s := by unfold discount; positivity
theorem half_le_log : (1:ℝ)/2 ≤ Real.log 2 := by
  linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
theorem log_le_one : Real.log 2 ≤ 1 := by
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
theorem crude_price :
    (P.aim g + 4000) / Real.log 2 ≤ P.benchmark g + 10000 := by
  rw [benchmark, add_div, add_le_add_iff_left, div_le_iff₀ (by positivity)]
  linarith only [half_le_log]
theorem discount_price :
    (P.aim g - discount s) / Real.log 2 ≤ P.benchmark g - discount s := by
  rw [benchmark, sub_div]
  exact sub_le_sub_left (le_div_self discount_nonneg (by positivity) log_le_one) _
variable {S : Type} [Fintype S]
public def model (P : Shape) {K : Type} [CommSemiring K]
    (a : P.X → Matrix S S K) (b : P.Y → Matrix S S K)
    (i : Matrix S P.Msg K) (j : Matrix P.Msg S K) (J : P.Gate K) : P.Gate K :=
  fun w => j * b w.2 * a w.1 * i + J w
section Complex
variable {a : P.X → Matrix S S ℂ} {b : P.Y → Matrix S S ℂ}
theorem Reach.model_exists {r err : ℝ} (h : P.Reach r err a b) :
    ∃ (f : P.Frame ℂ) (i : Matrix S P.Msg ℂ) (j : Matrix P.Msg S ℂ) (J : P.Gate ℂ),
      (∀ w, LowRank (2*r) (J w)) ∧
      ∀ z, ‖P.goal z - P.run f (P.model a b i j J) z‖ ≤ Real.exp err := by
  classical
  obtain ⟨A, B, ha, hb, α, β, γ, i, j, h⟩ := h
  let J : P.Gate ℂ := fun w => j * (B w.2 * A w.1 - b w.2 * a w.1) * i
  let f : P.Frame ℂ := Sum.elim α (Sum.elim β (fun z => γ z.1 z.2.1 z.2.2))
  refine ⟨f, i, j, J, ?_, ?_⟩
  · intro w
    rw [two_mul]
    exact (((hb _).mul_sub_mul (ha _)).mul_left j).mul_right i
  · have e : P.model a b i j J = fun w => j * B w.2 * A w.1 * i := by
      funext w
      simp [model, J, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [e]
    intro z
    rw [z.goal_eq, norm_sub_rev, run]
    by_cases hp : z.Pass
    · rw [if_pos hp]
      specialize h z.o _ _ _ _ _ _ _ hp.1 hp.2
      unfold Panel.Right
      split
      · rename_i hr
        rw [if_pos hr] at h
        exact h
      · rename_i hr
        rw [if_neg hr] at h
        exact h
    · rw [if_neg hp, if_neg (fun hr => hp (z.pass hr)), sub_self, norm_zero]
      exact (Real.exp_pos _).le
theorem run_close {f : P.Frame ℂ} {H G : P.Gate ℂ} {e : ℝ}
    (hf : ∀ i, ‖f i‖ ≤ Real.exp 0) (hc : ∀ w, MatSmall e (H w - G w)) (z : P.Panel) :
    ‖P.run f H z - P.run f G z‖ ≤ Real.exp e := by
  rw [run, run]
  split
  · rw [← mul_sub, ← Matrix.sub_apply]
    exact (norm_mul_le_exp
      (norm_mul_le_exp (norm_mul_le_exp (hf _) (hf _)) (hf _)) (hc ..)).trans
      (by simp)
  · simpa using (Real.exp_pos e).le
theorem Regime.close_model [NeZero n] (R : P.Regime g s n)
    {i : Matrix S P.Msg ℂ} {j : Matrix P.Msg S ℂ} {J : P.Gate ℂ} {f : P.Frame ℂ}
    (dim : Nat.card S = Nat.card P.Msg)
    (hi : MatSmall 0 i) (hj : MatSmall 0 j) (hf : ∀ l, ‖f l‖ ≤ Real.exp 0)
    {r r' e cap : ℝ}
    (hJ : ∀ w, LowRank r (J w))
    (ha : ∀ x, MatSmall cap (a x)) (hb : ∀ y, MatSmall cap (b y))
    (cl : CleanNear s n (logCard P.A) P.N r' e a b) (he : e ≤ cap)
    (hc : r + 2*r' ≤ P.cut s)
    {B Q : ℝ} (hB : Real.log 2 + 5 * logCard P.Msg ≤ Real.log 2 * B)
    (hQ : e + cap + 3 * logCard S + 2 ≤ Real.log 2 * -Q) :
    ∃ U ∈ packet (P.layout g) B (P.benchmark g - discount s),
      ∀ z, ‖P.run f (P.model a b i j J) z - U z‖ ≤ (2:ℝ) ^ (-Q) := by
  obtain ⟨D, q, h⟩ := cl.fit dim he ha hb hi hj
  unfold Near at h
  choose X low small using h
  have hJX (w) : LowRank (r + 2*r') ((J+X) w) := (hJ w).add (low w)
  refine ⟨_, packet_mono le_rfl discount_price (R.packet_clean D q f hc hJX hB), ?_⟩
  intro z
  rw [Real.rpow_def_of_pos (by norm_num)]
  refine run_close hf (fun w => ?_) z
  rw [model, Pi.add_apply, Pi.add_apply, add_comm (J w) (X w), ← add_assoc,
    add_sub_add_right_eq_sub, ← sub_sub]
  exact (small w).mono hQ
end Complex
variable (a : P.X → Matrix S S qbar) (b : P.Y → Matrix S S qbar)
  (i : Matrix S P.Msg ℂ) (j : Matrix P.Msg S ℂ)
public def template (J : P.Gate Poly) : P.Gate Poly :=
  P.model (fun x => (a x).map coeff) (fun y => (b y).map coeff) (i.map free) (j.map free) J
theorem spec_template (J : P.Gate Poly)
    {σ : Poly →+* ℂ} {ι : qbar →+* ℂ} (h : ∀ z, σ (coeff z) = ι z) :
    spec (template a b i j J) σ =
      P.model (fun x => (a x).map ι) (fun y => (b y).map ι)
        ((i.map free).map σ) ((j.map free).map σ) (spec J σ) := by
  have m (A : Matrix S S qbar) : (A.map coeff).map σ = A.map ι :=
    Matrix.ext (fun _ _ => h _)
  funext w
  rw [spec, template, model, Matrix.map_add, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, m, m]
  · rfl
  · exact map_add σ
public abbrev stack {X : Type} (a : X → Matrix S S qbar) :=
  fun t : X × S × S => a t.1 t.2.1 t.2.2
theorem height_template {h : ℝ}
    (ha : affineHeight (stack a) ≤ h)
    (hb : affineHeight (stack b) ≤ h)
    {J : P.Gate Poly}
    (hJ : ∀ v w t o, Bound v (J w t o) (v.arch (logCard S)))
    (f : P.Frame ℂ) {x : ℂ → qbar} (hx : Grid x) :
    affineHeight (eval x ∘ sample f (template a b i j J)) ≤
      Real.log 2 + 3 * logCard S + 2 * h := by
  have a_fin := Set.finite_range (stack a)
  have b_fin := Set.finite_range (stack b)
  have ba := (Emb.Budget.logsAff a_fin).mono ha
  have bb := (Emb.Budget.logsAff b_fin).mono hb
  have bs := Emb.Budget.arch (K := qbar) (logCard_nonneg S)
  have tinc := bs.add ((bs.add ((bs.add (Emb.Budget.zero.add bb)).add ba)).add Emb.Budget.zero)
  have total := (Emb.Budget.arch (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))).add tinc
  refine height_sample _ ?_ (total.mono (le_of_eq (by ring))) hx
  intro v w t o
  rw [template, model, Matrix.add_apply]
  refine Bound.add (Bound.matMul (Bound.matMul (Bound.matMul ?_ ?_) ?_) ?_ _ _) ?_
  · exact fun _ _ => Bound.free _
  · exact fun k l => Bound.coeff (v.abv_le_exp_logsAff b_fin (w.2, k, l))
  · exact fun k l => Bound.coeff (v.abv_le_exp_logsAff a_fin (w.1, k, l))
  · exact fun _ _ => Bound.free _
  · exact (hJ v w t o).mono (by linarith only [ba.nonneg v, bb.nonneg v, bs.nonneg v])
theorem Regime.sample_witness [NeZero n]
    (R : P.Regime g s n)
    (dim : Nat.card S = Nat.card P.Msg)
    {r r' err e h cap B H δ Q : ℝ}
    (ha : affineHeight (stack a) ≤ h)
    (hb : affineHeight (stack b) ≤ h)
    (reach : P.Reach r err (fun x => (a x).map (↑)) (fun y => (b y).map (↑)))
    (save : Often δ (fun σ =>
      let a' x := (a x).map (fun z => (σ z : ℂ))
      let b' y := (b y).map (fun z => (σ z : ℂ))
      (∀ x, MatSmall cap (a' x)) ∧
      (∀ y, MatSmall cap (b' y)) ∧
      CleanNear s n (logCard P.A) P.N r' e a' b'))
    (he : e ≤ cap) (hr' : 0 ≤ r')
    (hc : 2*r + 2*r' ≤ P.cut s)
    (hB₀ : 0 ≤ B)
    (hB : Real.log 2 + 5 * logCard P.Msg ≤ Real.log 2 * B)
    (hH : Real.log 2 + 3 * logCard S + 2 * h ≤ H)
    (hQ : e + cap + 3 * logCard S + 2 ≤ Real.log 2 * -Q) :
    ∃ U ∈ zcl {V | ∃ T, Saving (P.layout g) B (P.benchmark g + 10000)
          (P.benchmark g - discount s) H δ Q T ∧ (fun z => (T z : ℂ)) = V},
      ∀ z, ‖P.goal z - U z‖ ≤ Real.exp err := by
  obtain ⟨f, i, j, M, hM, near⟩ := reach.model_exists
  obtain ⟨J, hJ, lowJ, boundJ⟩ := low hM
  let G := template a b i j J
  refine ⟨actual ∘ sample f G, mem_zcl_of_map_grid embed (sample f G) _
    (fun _ => infinite_roots qbar) ?_ id, ?_⟩
  swap
  · rw [actual_sample, spec_template (ι := embed) _ _ _ _ _ actual_coeff,
      actual_mat, actual_mat, hJ]
    exact near
  intro x hx
  refine ⟨eval x ∘ sample f G, ⟨?_, ?_, ?_⟩, rfl⟩
  · change (embed.comp (eval x)) ∘ sample f G ∈ _
    rw [map_sample]
    exact packet_mono le_rfl crude_price (R.packet_crude _ _ hB₀)
  · have hm := R.fin_bound (hM Classical.ofNonempty).nonneg (by linarith only [hc, hr'])
    rw [show logCard P.Msg = logCard S by rw [logCard, logCard, dim]] at hm
    exact (height_template _ _ _ _ ha hb
      (fun v w t o => (boundJ v w t o).mono (v.arch_mono hm)) f hx).trans hH
  · refine save.mono le_rfl ?_
    rintro σ ⟨ha', hb', cl⟩
    let ι := embed.comp σ.toAlgHom.toRingHom
    let φ := ι.comp (eval x)
    change ∃ U ∈ packet (P.layout g) _ _, ∀ z, ‖(φ ∘ sample f G) z - U z‖ ≤ _
    have maps (z) : φ (coeff z) = ι z := congrArg ι (eval_coeff x z)
    rw [map_sample, spec_template _ _ _ _ _ maps]
    exact R.close_model dim (fun _ _ => grid_free hx ι _) (fun _ _ => grid_free hx ι _)
      (fun _ => grid_free hx ι _) (lowJ φ) ha' hb' cl he hc hB hQ
end Shape
end OAI.NumberTheory.Transcendence.Exponential.Braid
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Theorems ===
section
section
theorem OAI.NumberTheory.Transcendence.Arith.TransferLaws.assembled :
    OAI.NumberTheory.Transcendence.Arith.TransferLaws :=
  @OAI.NumberTheory.Transcendence.Arith.TransferLaws.assemblyStep
theorem OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.assembled :
    OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry :=
  @OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.assemblyStep
theorem OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.assembled :
    OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults :=
  @OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.assemblyStep
theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostDiagonal.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostDiagonal :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.assemblyStep
theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch.assemblyStep
theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames.assemblyStep
theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames.assembled)
theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift.assemblyStep
theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assemblyStep
theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator.assemblyStep
theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator.assembled)
theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.assemblyStep
theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.assembled)
theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso.assembled)
theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseB.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseB :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.assemblyStep
theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostDiagonal.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseB.assembled)
theorem OAI.NumberTheory.Transcendence.Tensor.BlockObstruction.assembled :
    OAI.NumberTheory.Transcendence.Tensor.BlockObstruction :=
  @OAI.NumberTheory.Transcendence.Tensor.Tropical.assemblyStepBlock
    (@OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.assembled)
theorem OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assembled :
    OAI.NumberTheory.Transcendence.Tensor.RobustPrice :=
  @OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.BlockObstruction.assembled)
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arc.SlotGate ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arc
open Matrix MatrixApprox Curves.Continuation
open scoped Classical Kronecker
section
variable {S H R : Type*} [Fintype S] [CommRing R] {m l : ℕ}
public def wrap (w : Matrix S H (PowerSeries R)) (r : Matrix H S (PowerSeries R))
    (t : Matrix (Fin m) (Fin l) R) : Matrix (H × Fin m) (H × Fin l) R :=
  jetMat m r * ((1 : Matrix S S R) ⊗ₖ t) * jetMat l w
lemma wrap_def [DecidableEq S] (w : Matrix S H (PowerSeries R))
    (r : Matrix H S (PowerSeries R)) (t : Matrix (Fin m) (Fin l) R) :
    wrap w r t = jetMat m r * ((1 : Matrix S S R) ⊗ₖ t) * jetMat l w := by
  have he : ‹DecidableEq S› = Classical.typeDecidableEq S := Subsingleton.elim _ _
  rw [he]
  rfl
variable (w : Matrix S H (PowerSeries R)) (r : Matrix H S (PowerSeries R))
    (t : Matrix (Fin m) (Fin l) R)
lemma map_wrap {R' : Type*} [CommRing R'] (f : R →+* R') :
    (wrap w r t).map f =
      wrap (w.map (PowerSeries.map f)) (r.map (PowerSeries.map f)) (t.map f) := by
  simp [wrap, Matrix.map_mul, jetMat_map, MatrixApprox.map_kronecker]
lemma wrap_relabel {H' S' : Type*} [Fintype S'] (e : S' ≃ S) (i j : H' → H) :
    wrap (w.submatrix e i) (r.submatrix j e) t =
      (wrap w r t).submatrix (Prod.map j id) (Prod.map i id) := by
  rw [wrap, wrap, ← submatrix_mul_equiv _ _ _ (Equiv.prodCongr e (.refl _)),
    ← submatrix_mul_equiv _ _ _ (Equiv.prodCongr e (.refl _))]
  have he :
      ((1 : Matrix S S R) ⊗ₖ t).submatrix
        (Equiv.prodCongr e (.refl _)) (Equiv.prodCongr e (.refl _)) =
        (1 : Matrix S' S' R) ⊗ₖ t := by
    ext; simp [one_apply]
  rw [he]
  rfl
variable {J : Type*} [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]
open Exponential.Transport.Loop in
lemma wrap_tensor (M M' : Matrix J J (PowerSeries R)) :
    onLast H (jetMat m M') * onSides J (wrap w r t) * onLast H (jetMat l M) =
      wrap (w ⊗ₖ M) (r ⊗ₖ M') t := by
  have hl (m) (M : Matrix J J (PowerSeries R)) : onLast H (jetMat m M) = band H m M := by
    ext ⟨⟨i,_⟩,_⟩ ⟨⟨j,_⟩,_⟩
    by_cases h : i = j <;> simp [band, onLast_apply, jetMat_apply', h]
  have hs : onSides J (wrap w r t) = widen J (wrap w r t) := by
    ext
    simp [onSides_apply, widen, Exponential.Transport.Loop.swap, one_apply]
  rw [hl, hl, hs, wrap_def, wrap_def, widen_mul, widen_mul, widen_kron,
      one_kronecker_one, ← band_mul_jet, ← jet_mul_band]
  simp only [Matrix.mul_assoc]
end
variable {ι : Type} [DecidableEq ι] [Fintype ι] {n : ℕ} [NeZero n]
namespace Slot
public def gate (s : Slot ι n) (m l : ℕ) (w : ℕ → qbar) :=
  wrap s.write s.read (tau m l w)
variable {s : Slot ι n} {t : Transition ι} {w : ℕ → qbar} {C H : ℝ}
lemma Controlled.gate_invariant (h : s.Controlled t C H) (hw : ∀ i, (w i : ℂ) ∈ t.K)
    (m l : ℕ) (σ : GK t.K) (u' b' u b) :
    (σ : GQ) (s.gate m l w (u', b') (u, b)) =
      s.gate m l w (t.dst.orient σ n * u', b') (t.src.orient σ n * u, b) := by
  obtain ⟨e, ha, hb⟩ := h.invariant σ
  let f := (σ : GQ).toAlgHom.toRingHom
  have he : (fun i => f (w i)) = w :=
    funext fun i => (mem_GK _).mp σ.property _ (hw i)
  have hl : s.write.map (PowerSeries.map f) = s.write.submatrix e (t.src.orient σ n * ·) :=
    Matrix.ext ha
  have hr : s.read.map (PowerSeries.map f) = s.read.submatrix (t.dst.orient σ n * ·) e :=
    Matrix.ext hb
  change (s.gate m l w).map f (u', b') (u, b) = _
  rw [gate, map_wrap, hl, hr, map_tau, he, wrap_relabel]
  rfl
public def lifted (σ : GQ) (h : Hol ι) : GL ι (PowerSeries ℂ) :=
  GeneralLinearGroup.map (PowerSeries.map (emb σ)) h
lemma map_sandwich_gate {J : Type} [DecidableEq J] [Fintype J] (p : Poly ι J)
    (σ : GQ) (h h' : Hol ι) (m l : ℕ) :
    (sandwich p h h' (s.gate m l w)).map (emb σ) =
      wrap (s.write.map (PowerSeries.map (emb σ)) ⊗ₖ run p (lifted σ h))
        (s.read.map (PowerSeries.map (emb σ)) ⊗ₖ run p (lifted σ h'))
        (tau m l (fun i => emb σ (w i))) := by
  rw [map_sandwich, gate, map_wrap, map_tau, wrap_tensor]
  rfl
open Real (log exp)
lemma gate_height (t : Transition ι) (l : ℕ) (w : ℕ → qbar) (C : ℝ) :
    ∃ B : ℝ, ∀ n : ℕ, [NeZero n] → 2 ≤ n →
      ∀ (s : Slot ι n) (H : ℝ), s.Controlled t C H →
      ∀ m : ℕ, (Fintype.card s.S : ℝ) ≤ m → H ≤ m →
        SmallHeight (B * m * log n) (s.gate m l w) := by
  obtain ⟨c, hc, hτ⟩ := tau_height l w
  refine ⟨C * (1 + 2 ^ l) + (5 + c + 2 ^ l) / log 2,
      fun n _ hn s H h m hs hH => ?_⟩
  unfold gate wrap
  refine (((h.height_read m).mul (SmallHeight.one.kronecker (hτ m))).mul
    (h.height_write _)).mono ?_
  have hlog (k : ℕ) : log (Fintype.card (s.S × Fin k)) ≤ (m : ℝ) + k := by
    by_cases hz : Fintype.card (s.S × Fin k) = 0
    · rw [hz, Nat.cast_zero, Real.log_zero]
      positivity
    rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add,
      Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    have hexp (x : ℝ) : x ≤ exp x := by linarith only [Real.add_one_le_exp x]
    exact mul_le_mul (hs.trans (hexp _))
      (hexp _) (by positivity) (Real.exp_pos _).le
  have hd : 0 < log 2 := Real.log_pos (by norm_num)
  have hq : (1 : ℝ) ≤ log n / log 2 :=
    (one_le_div hd).mpr (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have he := hlog (len m l)
  have eq : (len m l : ℝ) = 2 ^ l * m := by rw [len_eq]; push_cast; rfl
  rw [eq] at he ⊢
  rw [div_eq_mul_inv] at hq ⊢
  linarith only [hH, hlog m, he,
    mul_le_mul_of_nonneg_left hq
      (show 0 ≤ (5 + c + 2 ^ l) * (m : ℝ) by positivity)]
end Slot
end OAI.NumberTheory.Transcendence.Arc
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Drive.Closure ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Drive
namespace Block
open Matrix MatrixApprox
variable {K : IntermediateField ℚ ℂ} {ι I : Type} {κ : I → Type}
variable [DecidableEq ι] [Fintype ι] [DecidableEq I] [Fintype I]
variable [∀ i, DecidableEq (κ i)] [∀ i, Fintype (κ i)]
variable {n A : ℕ}
variable (e : (Σ i, κ i) ≃ ι) (V : ∀ i, Vertex K (κ i))
    (p : ℕ) (D : ∀ i, Deck K (κ i) n)
public abbrev deck : Deck K ι n where
  H := ∀ i, (D i).H
  frame h := AGL.block e (fun i => (D i).frame (h i))
  gal :=
    { toFun := fun σ => Equiv.piCongrRight (fun i => (D i).gal σ)
      map_one' := by simp; rfl
      map_mul' := by intros; simp; rfl }
  move a := Equiv.piCongrRight (fun i => (D i).move (fun j => a (e ⟨i,j⟩)))
  threshold := Finset.univ.sup (fun i => (D i).threshold)
  tile B h := AGL.block e (fun i => (D i).tile (p*B) (h i))
lemma center (B : ℕ) (h : (deck e p D).H) :
    (deck e p D).center B h = AGL.block e (fun i => (D i).center (p*B) (h i)) := by
  unfold Deck.center
  simp only [deck, AGL.map_block]
  rw [← map_inv, ← map_mul]
  rfl
lemma widen {x : ℕ} (p : ℕ) (hx : 2 ≤ x*A) :
    x * (p*A) ≤ (x*A)^(p+1) := by
  rw [mul_left_comm]
  exact two_pow_expand p hx
lemma enlarged {p : ℕ} (hp : 1 ≤ p) (A : ℕ) : A ≤ p*A :=
  Nat.le_mul_of_pos_left _ hp
variable {V p D} {c : I → ℕ} {C : ℕ}
omit [DecidableEq I] in
lemma single_cost (h : (p+1) * (∑ i, c i) ≤ C) (i : I) :
    (p+1) * c i ≤ C := by
  apply le_trans _ h
  exact Nat.mul_le_mul_left _ (Finset.single_le_sum (f := c) (by simp) (Finset.mem_univ i))
lemma good [NeZero n] (hp : 1 ≤ p) (hA : 2 ≤ A)
    (h : ∀ i, (D i).Good (V i) (c i) (p*A))
    (hc : (p+1) * (∑ i, c i) ≤ C) :
    (deck e p D).Good (Vertex.block e V) C A where
  card := by
    have hbase := hA.trans (enlarged (NeZero.pos n) A)
    change Fintype.card (∀ i, (D i).H) ≤ _
    rw [Fintype.card_pi]
    calc
      _ ≤ ∏ i, (n*(p*A))^(c i) := Finset.prod_le_prod' (fun i _ => (h i).card)
      _ ≤ _ := by
        rw [Finset.prod_pow_eq_pow_sum]
        exact exp_expand (by omega) (widen p hbase) hc
  small := by
    intro B hB hBA k z
    change ((AGL.block e (fun i => (D i).tile (p*B) (k i))).coord z).natAbs ≤ _
    obtain hz|⟨i, y, hz⟩ := AGL.coord_block (R := ℤ) e z
    · rw [hz]; simp
    rw [hz]
    exact ((h i).small (hB.trans (enlarged hp B)) (Nat.mul_le_mul_left p hBA) _ _).trans
      (exp_expand (by omega) (two_pow_expand p hB) (single_cost hc i))
  frame_gal := by
    intro σ k
    rw [Vertex.block_galMod, ← AGL.block_linear]
    simp only [deck]
    rw [← map_mul]
    exact congrArg (AGL.block e) (funext fun i => (h i).frame_gal σ (k i))
  frame_move := by
    intro a k
    rw [AGL.shift_eq_block e]
    simp only [deck]
    rw [← map_mul]
    exact congrArg (AGL.block e)
      (funext fun i => (h i).frame_move (fun j => a (e ⟨i,j⟩)) (k i))
  move_add := by
    intro a b
    apply Equiv.ext
    intro k
    funext i
    exact DFunLike.congr_fun ((h i).move_add (fun j => a (e ⟨i,j⟩)) (fun j => b (e ⟨i,j⟩)))
      (k i)
lemma threshold_le {m : ℕ} :
    (deck e p D).threshold ≤ m ↔ ∀ i, (D i).threshold ≤ m := by
  simp [deck]
variable {J : Type} [DecidableEq J] [Fintype J] {d m : ℕ}
    {ρ : AGL ι ℂ →* Matrix J J ℂ}
variable (p D) (i : I)
public def split : (deck e p D).State m J ≃
    (D i).State m J × (∀ k : {k // k ≠ i}, (D k).H) :=
  (Equiv.prodCongr
    ((Equiv.prodCongr (Equiv.piSplitAt i (fun k => (D k).H)) (.refl _)).trans
      (prodRightComm ..)) (.refl _)).trans (prodRightComm ..)
omit [DecidableEq J] [Fintype J] in
lemma entry {R : Type*} [Zero R] (M : Matrix ((D i).State m J) ((D i).State m J) R)
    (h' : (deck e p D).H) (b' j') (h : (deck e p D).H) (b j) :
    withSpectator (split e p D i) M ((h', b'), j') ((h, b), j) =
      if ∀ k, k ≠ i → h' k = h k then M ((h' i, b'), j') ((h i, b), j) else 0 := by
  rw [withSpectator_apply]
  exact if_congr (Iff.intro
      (fun hy k hk => congrFun hy ⟨k,hk⟩)
      (fun hy => funext fun k => hy k k.property))
    rfl rfl
variable {e p D i}
omit [DecidableEq J] [Fintype J] in
lemma covariant {M : Matrix ((D i).State m J) ((D i).State m J) qbar}
    (hM : (D i).Invariant M) :
    Covariant (Deck.terminal (deck e p D) (Vertex.block e V)) (Deck.terminal (deck e p D) (Vertex.block e V)) (withSpectator (split e p D i) M) := by
  rintro σ ⟨⟨h', b'⟩, j'⟩ ⟨⟨h, b⟩, j⟩
  have aux (u v) (k) : ((deck e p D)).gal σ u k = ((deck e p D)).gal σ v k ↔ u k = v k :=
    ((D k).gal σ).injective.eq_iff
  change _ = withSpectator _ _ ((((deck e p D)).gal σ h', b'), j') ((((deck e p D)).gal σ h, b), j)
  rw [entry, entry]
  simp only [aux]
  split
  · exact hM σ (h' i) _ _ (h i) _ _
  · exact map_zero _
lemma localized {B : ℕ} {M : Matrix ((D i).State m J) ((D i).State m J) ℂ}
    (hM : (D i).Localizes (V i) (ρ.comp (AGL.onBlock e i)) (p*B) M) :
    Localized ρ (Deck.terminal (deck e p D) (Vertex.block e V)) (Deck.terminal (deck e p D) (Vertex.block e V)) B (withSpectator (split e p D i) M) := by
  rintro ⟨h', b'⟩ ⟨h, b⟩
  by_cases hs : ∀ k, k ≠ i → h' k = h k
  · obtain ⟨z, hz, hz'⟩ := hM (h' i) b' (h i) b
    refine ⟨z, fun hne => ?_, ?_⟩
    · rw [center, center]
      congr 1
      funext k
      rcases eq_or_ne k i with rfl|hki
      · exact hz hne
      · simp [hs k hki]
    · have ht : ((deck e p D)).tile B h' * (((deck e p D)).tile B h)⁻¹ =
          AGL.onBlock e i ((D i).tile (p*B) (h' i) * ((D i).tile (p*B) (h i))⁻¹) := by
        simp only [deck, AGL.onBlock_eq, ← map_inv, ← map_mul]
        congr 1
        funext k
        rcases eq_or_ne k i with rfl|hki
        · simp
        · simp [hs k hki, hki]
      rw [relative_terminal, ht, Vertex.onBlock_dR]
      ext j' j
      rw [Mobile.Layout.blk_apply, entry, if_pos hs]
      exact hz' _ _
  · refine ⟨0, by simp, ?_⟩
    ext
    rw [Mobile.Layout.blk_apply, entry, if_neg hs, zero_smul]
    rfl
lemma move_part (hm : ∀ k, (D k).move 0 = 1)
    (a : Cube ι A) (h' h : ((deck e p D)).H) :
    h' = ((deck e p D)).move (a.part e i) h ↔
      (∀ k, k ≠ i → h' k = h k) ∧ h' i = (D i).move (a.project e i).1 (h i) := by
  let g := ((deck e p D)).move (a.part e i) h
  have hg (k) : g k = (D k).move ((Pi.single i (a.project e i).1 : ∀ k, κ k → ℤ) k) (h k) := by
    change (D k).move (fun j => a.part e i (e ⟨k,j⟩)) (h k) = _
    simp only [Cube.part, AGL.vecBlock_apply]
  have hi : g i = (D i).move (a.project e i).1 (h i) := by simp [hg]
  have hk : ∀ k, k ≠ i → g k = h k := fun k hki => by simp [hg, hki, hm]
  change h' = g ↔ _
  constructor
  · rintro rfl; exact ⟨hk, hi⟩
  · rintro ⟨hs, hi'⟩
    funext k
    by_cases hki : k = i
    · rw [hki, hi, hi']
    · rw [hs k hki, hk k hki]
variable (e V p D ρ i)
lemma ideal (hm : ∀ k, (D k).move 0 = 1) (a : Cube ι A) :
    aimed ρ (Deck.terminal (deck e p D) (Vertex.block e V)) (Deck.terminal (deck e p D) (Vertex.block e V)) m (((deck e p D)).shift (a.part e i)) =
      withSpectator (split e p D i)
        ((D i).ideal (V i) (ρ.comp (AGL.onBlock e i)) m (a.project e i).1) := by
  rw [aimed_shift]
  ext ⟨⟨h', b'⟩, j'⟩ ⟨⟨h, b⟩, j⟩
  rw [entry]
  simp only [Deck.ideal, of_apply, move_part hm, and_assoc, Cube.shift_part,
    Vertex.onBlock_dR, MonoidHom.comp_apply, ite_and]
variable {e V p D ρ}
omit [DecidableEq ι] [Fintype ι] [Fintype I]
    [∀ i, DecidableEq (κ i)] [∀ i, Fintype (κ i)] in
lemma part_bound (a : Cube ι A) (x : ι) : (a.part e i x).natAbs ≤ A := by
  obtain ⟨⟨k,j⟩, rfl⟩ := e.surjective x
  rw [Cube.part, AGL.vecBlock_apply]
  rcases eq_or_ne k i with rfl|h
  · rw [Pi.single_eq_same]
    exact (a.project e k).2 j
  · simp [h]
lemma run_one {H : ℝ} {cost : ℕ} (eng : Engine (Vertex.block e V) (deck e p D) ρ p A m H)
    (hm : ∀ k, (D k).move 0 = 1)
    (hsize : ∀ a : Cube ι A, MatSmall ((m : ℝ)-1) (ρ (((Vertex.block e V)).dR (AGL.shift a.1))))
    (hcost : cost * m * Real.log ((n : ℝ) * d * ↑(p*A)) ≤ H)
    (g : Gate (V i) (D i) (ρ.comp (AGL.onBlock e i)) p cost (p*A) d m) :
    eng.Shifts 1 (fun a => a.part e i) := by
  let f (a : Cube ι A) : Cube (κ i) (p*A) :=
    ⟨(a.project e i).1, fun j => ((a.project e i).2 j).trans (enlarged eng.p_one A)⟩
  refine eng.atom (fun a => withSpectator (split e p D i) (g.mat (f a)))
    (fun _ => covariant (g.invariant _)) ?_ ?_ ?_ ?_
  · apply withSpectator_height
    exact ((matHeight_iff (A := g.mat)).mpr (g.height.trans hcost)).precomp f
  · intro a
    exact hsize ⟨_, part_bound i a⟩
  · intro a
    rw [ideal _ _ _ _ _ _ hm, withSpectator_map _ _ _ (map_zero _)]
    exact withSpectator_ref _ (g.ref (f a))
  · intro a B hB hBA ha
    have h := enlarged eng.p_one B
    obtain ⟨L, hL, hL'⟩ := g.loc (f a) (hB.trans h) (Nat.mul_le_mul_left p hBA)
      (fun j => (ha (e ⟨i,j⟩)).trans h)
    refine ⟨_, localized hL, ?_⟩
    rw [withSpectator_map _ _ _ (map_zero _)]
    apply withSpectator_loc
    simpa only [Nat.cast_mul] using hL'
lemma run_all {Q : Prop} [NeZero n]
    (s : Scale n d A C m) (hc : (p+1) * (∑ i, c i) ≤ C)
    (hsize : ∀ a : Cube ι A, MatSmall ((m : ℝ)-1) (ρ (((Vertex.block e V)).dR (AGL.shift a.1))))
    (works : ∀ i, (D i).Works (V i) Q p (c i) (p*A))
    (ht : ((deck e p D)).threshold ≤ m) (hρ : SmallRep d ρ)
    (eng : Engine (Vertex.block e V) (deck e p D) ρ p A m (budget n d A C m)) :
    eng.Shifts ((1+1) * Fintype.card I) (fun a => a.1) := by
  simp_rw [show (fun a : Cube ι A => a.1) = (fun a => ∑ i, a.part e i) from
    funext fun a => (a.sum_part e).symm]
  refine Engine.shifts_sum (u := fun i a => a.part e i) (fun i => ?_)
  have hy := widen p s.two
  have hi := single_cost hc i
  obtain ⟨g⟩ := (works i).gate s.d_ge (s.expand hy hi) ((threshold_le e).mp ht i)
    (hρ.onBlock e i)
  refine run_one i eng ?_ hsize ?_ g
  · intro k
    simpa using ((works k).move_add 0 0).symm
  · have hn := s.n_ge
    have hd := s.d_ge
    have ha := s.a_ge
    have hp := eng.p_one
    exact s.pay (by positivity) (by exact_mod_cast hy) hi
theorem ready (e : (Σ i, κ i) ≃ ι) (V : ∀ i, Vertex K (κ i)) {Q : Prop}
    (hv : ∀ i, (V i).Ready Q) :
    (Vertex.block e V).Ready Q := by
  apply ready_of_runs ((1+1) * Fintype.card I)
  intro p hp
  choose c _ hc using fun i => hv i p
  obtain ⟨f, _, hf⟩ := (Vertex.block e V).bound_shift
  obtain ⟨t, ht⟩ := exists_nat_gt f
  let C := max ((p+1) * (∑ i, c i)) (t+2)
  have hleft : (p+1) * (∑ i, c i) ≤ C := le_max_left _ _
  have hright : t+2 ≤ C := le_max_right _ _
  refine ⟨C, by omega, ?_⟩
  intro n A _ hn hA
  choose D hd using fun i => hc i hn (hA.trans (enlarged hp A))
  refine ⟨deck e p D, good e hp hA (fun i => (hd i).toGood) hleft, ?_, ?_⟩
  · intro hQ
    exact Nat.eq_zero_of_le_zero ((threshold_le e).mpr fun i => ((hd i).quant hQ).le)
  · intro J _ _ ρ d m s hm hρ eng
    exact run_all s hleft (fun a => (hf hρ a).mono (s.shift_room ht.le hright)) hd hm hρ eng
end Block
theorem assemblyStepClosure : Closure :=
  closure_of_block (fun e V => Block.ready e V)
end OAI.NumberTheory.Transcendence.Drive
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Drive.Deploy ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Drive
namespace Affine
open Matrix
variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
    {n N A p c d m : ℕ}
public structure Short (b : ι → ℕ) (L : ℕ) (g : AGL ι ℤ) : Prop where
  upper : g ∈ AGL.upper b ℤ
  lin (i j) : (g.lin.val i j).natAbs ≤ L
  offset (i) : (g.offset i).natAbs ≤ L
lemma Short.mono {b : ι → ℕ} {g : AGL ι ℤ} {L L' : ℕ}
    (h : Short b L g) (hle : L ≤ L') : Short b L' g :=
  ⟨h.upper, fun i j => (h.lin i j).trans hle, fun i => (h.offset i).trans hle⟩
public abbrev Tiles (ι : Type) [DecidableEq ι] [Fintype ι] (N : ℕ) :=
  ℕ → AGL ι (ZMod N) → AGL ι ℤ
public def step (N : ℕ) : AGL ι ℤ →* Equiv.Perm (AGL ι (ZMod N)) :=
  (MulAction.toPermHom _ _).comp (AGL.map (Int.castRingHom (ZMod N)))
public def gal (N : ℕ) [NeZero N] (x : Vertex K ι) :
    GK K →* Equiv.Perm (AGL ι (ZMod N)) :=
  (MulAction.toPermHom _ _).comp (AGL.linear.comp (x.galMod N))
public def StableTile (b : ι → ℕ) (L : ℕ) (t : AGL ι (ZMod N) → AGL ι ℤ)
    (h : AGL ι (ZMod N)) : Prop :=
  ∀ g, Short b L g → t (step N g h) = g * t h
public def Stable (b : ι → ℕ) (p A c : ℕ) (t : Tiles ι N) : Prop :=
  ∀ {B : ℕ}, 2 ≤ B → B ≤ A →
    Rare (2*p*B) fun h => ¬StableTile b (B^c) (t B) h
lemma Stable.mono [NeZero N] {b : ι → ℕ} {t : Tiles ι N} {c' : ℕ}
    (ht : Stable b p A c t) (hle : c' ≤ c) : Stable b p A c' t := by
  intro B hB hBA
  exact (ht hB hBA).mono fun _ hn hs => hn fun g hg =>
    hs g (hg.mono (Nat.pow_le_pow_right (by omega) hle))
open AGL.Tiling in
lemma stable_exists (b : ι → ℕ) (p c : ℕ) :
    ∃ r : ℕ, ∀ {n A : ℕ}, 2 ≤ n → 2 ≤ A →
      ∃ N : ℕ, 2 ≤ N ∧ n ∣ N ∧ N ≤ n * A^r ∧
      ∃ t : Tiles ι N, Stable b p A c t ∧
        ∀ {B : ℕ}, 2 ≤ B → B ≤ A → ∀ h z, ((t B h).coord z).natAbs ≤ B^r := by
  let C := max c (2*p+1)
  let e := exponent (Fintype.card ι) C
  let f := coordExponent (Fintype.card ι) C
  let r := max (2*e) (2*f)
  let power (Z : ℕ) := 2 ^ (Nat.log 2 Z + 1)
  have bound {Z : ℕ} (hZ : 2 ≤ Z) : power Z ≤ Z^2 := by
    unfold power
    rw [pow_succ, sq]
    exact Nat.mul_le_mul (Nat.pow_log_le_self _ (by omega)) hZ
  refine ⟨r, ?_⟩
  intro n A hn hA
  let N := n * (power A)^e
  have hN : 2 ≤ N := hn.trans (Nat.le_mul_of_pos_right _ (by unfold power; positivity))
  have : NeZero N := ⟨by omega⟩
  refine ⟨N, hN, dvd_mul_right .., Nat.mul_le_mul_left _
    (exp_expand (by omega) (bound hA) (le_max_left ..)), ?_⟩
  have build (B : ℕ) (hB : 2 ≤ B) (hBA : B ≤ A) :
      ∃ t : AGL ι (ZMod N) → AGL ι ℤ,
        Rare (2*p*B) (fun h => ¬StableTile b (B^c) t h) ∧
        ∀ h z, ((t h).coord z).natAbs ≤ B^r := by
    have hp : B ≤ power B := (Nat.lt_pow_succ_log_self (by decide) B).le
    have hd : (power B)^e ∣ N := by
      have he : power B ∣ power A := pow_dvd_pow _ (Nat.succ_le_succ (Nat.log_mono_right hBA))
      exact (pow_dvd_pow_of_dvd he e).trans (dvd_mul_left ..)
    obtain ⟨T, m, hm, ht⟩ := turnkey b C (hB.trans hp) hd
    refine ⟨T.tile, ?_, fun h z => (ht h z).trans
      (exp_expand (by omega) (bound hB) (le_max_right ..))⟩
    have hw (a : ℕ) (ha : a ≤ C) : B^a ≤ power B ^ C :=
      (Nat.pow_le_pow_right (by omega : 0 < B) ha).trans (Nat.pow_le_pow_left hp _)
    refine (hm.rare.weaken ((two_pow_expand (2*p) hB).trans (hw _ (le_max_right ..)))).mono ?_
    intro h hn hi
    refine hn fun g hg => ?_
    have hg' := hg.mono (hw _ (le_max_left ..))
    exact (T.step hg.upper (hm.cost_le g hg.upper hg'.lin (by simpa using hg'.offset))
      (T.interior_mono (Nat.one_le_pow _ _ (by omega)) hi)).1
  choose! t ht ht' using build
  exact ⟨t, fun {_} => ht _, fun {_} => ht' _⟩
public structure Plan (K : IntermediateField ℚ ℂ) (ι : Type) [DecidableEq ι] [Fintype ι]
    (n N : ℕ) where
  base : Vertex K ι
  dvd : n ∣ N
  tiles : Tiles ι N
  threshold : ℕ
namespace Plan
variable [NeZero N] (F : Plan K ι n N)
public abbrev deck : Deck K ι n where
  H := AGL ι (ZMod N)
  decEq := Classical.typeDecidableEq _
  frame := AGL.map (ZMod.castHom F.dvd (ZMod n))
  gal := gal N F.base
  move u := step N (AGL.shift u)
  threshold := F.threshold
  tile := F.tiles
public def station (x : Vertex K ι) : Station F.deck where
  P := x.P
  gal := gal N x
public def cmd : AGL ι ℤ →* Cmd F.deck :=
  (MonoidHom.id _).prod (step N)
lemma frame_step (g : AGL ι ℤ) (h : AGL ι (ZMod N)) :
    F.deck.frame (step N g h) = AGL.map (Int.castRingHom _) g * F.deck.frame h := by
  let φ := ZMod.castHom F.dvd (ZMod n)
  change AGL.map φ (AGL.map (Int.castRingHom (ZMod N)) g * h) = _
  rw [map_mul, AGL.map_map,
    show φ.comp _ = Int.castRingHom (ZMod n) from Subsingleton.elim _ _]
lemma good [NeZero n] (hcard : N ^ Fintype.card (AGL.Coord ι) ≤ (n*A)^c)
    (ht : ∀ {B : ℕ}, 2 ≤ B → B ≤ A → ∀ h z, ((F.tiles B h).coord z).natAbs ≤ B^c) :
    F.deck.Good F.base c A where
  card := AGL.card_le.trans (by rwa [ZMod.card])
  small := ht
  frame_gal := by
    intro σ h
    let φ := ZMod.castHom F.dvd (ZMod n)
    have hm : GeneralLinearGroup.map φ (F.base.galMod N σ) = F.base.galMod n σ := by
      change GeneralLinearGroup.map (φ.comp (ZHat.mod N)) (F.base.gal σ) = _
      rw [ZHat.eq_mod _ (φ.comp (ZHat.mod N))]
      rfl
    change AGL.map φ (AGL.linear (F.base.galMod N σ) * (show AGL ι (ZMod N) from h)) = _
    rw [map_mul, AGL.map_linear, hm]
  frame_move := by
    intro u h
    change F.deck.frame (step N (AGL.shift u) h) = _
    rw [frame_step, AGL.map_shift]
    rfl
  move_add := by
    intro u v
    change step N (AGL.shift (u + v)) = _
    rw [AGL.shift_add, map_mul]
end Plan
public abbrev Move (ι : Type) [DecidableEq ι] [Fintype ι] := (ι → ℤ) → AGL ι ℤ
public def Deploy (b : ι → ℕ) (Q : Prop) (y x : Vertex K ι) (w : Move ι) : Prop :=
  ∃ l : ℕ, ∀ p : ℕ, 1 ≤ p → ∃ c : ℕ, 2 ≤ c ∧
   ∀ {N A : ℕ} [NeZero N], 2 ≤ N → 2 ≤ A → ∃ t : ℕ, (Q → t = 0) ∧
    ∀ {J : Type} [DecidableEq J] [Fintype J] {ρ : AGL ι ℂ →* Matrix J J ℂ}
        {d m : ℕ} {H : ℝ},
      Scale N d A c m → t ≤ m → SmallRep d ρ → budget N d A c m ≤ H →
      ∀ {n : ℕ} (F : Plan K ι n N), Stable b p A c F.tiles →
      ∀ e : Engine F.base F.deck ρ p A m H,
        e.Run l (F.station y) (F.station x) (fun a => F.cmd (w a.1))
variable {b : ι → ℕ} {Q : Prop} {x y z : Vertex K ι}
lemma scale_mono (s : Scale N d A c m) {r : ℕ} (hr : 2 ≤ r) (hle : r ≤ c) :
    Scale N d A r m :=
  ⟨s.n_ge, s.d_ge, s.a_ge, hr, (Nat.pow_le_pow_right s.one hle).trans s.m_ge⟩
lemma budget_mono (s : Scale N d A c m) {r : ℕ} (hle : r ≤ c) :
    budget N d A r m ≤ budget N d A c m := by
  have := s.log
  unfold budget
  gcongr
lemma Deploy.one : Deploy b Q x x (fun _ => 1) := by
  refine ⟨0, fun p _ => ⟨2, le_rfl, ?_⟩⟩
  intro N A _ _ _
  refine ⟨0, fun _ => rfl, ?_⟩
  intro J _ _ ρ d m H _ _ _ _ n F _ e
  simpa only [map_one] using e.idle (F.station x)
lemma Deploy.mul {w v : Move ι}
    (hw : Deploy b Q z y w) (hv : Deploy b Q y x v) :
    Deploy b Q z x (fun a => w a * v a) := by
  obtain ⟨l, hl⟩ := hw
  obtain ⟨r, hr⟩ := hv
  refine ⟨l+r+1, fun p hp => ?_⟩
  obtain ⟨c, hc, h⟩ := hl p hp
  obtain ⟨c', hc', h'⟩ := hr p hp
  have he := le_max_left c c'
  have he' := le_max_right c c'
  refine ⟨_, hc.trans he, ?_⟩
  intro N A _ hN hA
  obtain ⟨t, ht, hw⟩ := h hN hA
  obtain ⟨t', ht', hv⟩ := h' hN hA
  refine ⟨max t t', (fun hQ => by rw [ht hQ, ht' hQ, max_self]), ?_⟩
  intro J _ _ ρ d m H s hm hρ hH n F hs e
  simp_rw [map_mul]
  exact Engine.Run.mul
    (hw (scale_mono s hc he) ((le_max_left ..).trans hm) hρ
      ((budget_mono s he).trans hH) F (hs.mono he) e)
    (hv (scale_mono s hc' he') ((le_max_right ..).trans hm) hρ
      ((budget_mono s he').trans hH) F (hs.mono he') e)
lemma Deploy.ready (h : Deploy b Q x x (fun a => AGL.shift a)) :
    x.Ready Q := by
  obtain ⟨l, hl⟩ := h
  apply ready_of_runs l
  intro p hp
  obtain ⟨c, hc, h⟩ := hl p hp
  obtain ⟨r, hr⟩ := stable_exists b p c
  let C := max ((r+1)*c) ((r+1)*Fintype.card (AGL.Coord ι))
  have hc' : (r+1)*c ≤ C := le_max_left ..
  have h2 : 2 ≤ C :=
    hc.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos r)).trans hc')
  have hr' : r ≤ C :=
    (Nat.le_succ r).trans ((Nat.le_mul_of_pos_right _ (by omega : 0 < c)).trans hc')
  refine ⟨C, h2, ?_⟩
  intro n A _ hn hA
  obtain ⟨N, hN, hd, hle, T, hT, htile⟩ := hr hn hA
  have : NeZero N := ⟨by omega⟩
  obtain ⟨t, ht, hw⟩ := h hN hA
  let F : Plan K ι n N := ⟨x, hd, T, t⟩
  have hb : A ≤ n*A := Nat.le_mul_of_pos_left _ (by omega)
  have hpow (d : ℕ) (hd : 1 ≤ d) : N*d*A ≤ (n*d*A)^(r+1) := calc
    _ ≤ n*A^r*d*A := by gcongr 2
    _ = n*d*A*A^r := by ring
    _ ≤ _ := by
      rw [pow_succ']
      gcongr
      exact Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨F.deck, F.good ?_ ?_, ht, ?_⟩
  · have h1 : N ≤ (n*A)^(r+1) := by
      have h' := hpow 1 le_rfl
      rw [mul_one, mul_one] at h'
      exact (Nat.le_mul_of_pos_right _ (by omega : 0 < A)).trans h'
    exact exp_expand (by omega) h1 (le_max_right ..)
  · intro B hB hBA h z
    exact (htile hB hBA h z).trans (Nat.pow_le_pow_right (by omega) hr')
  · intro J _ _ ρ d m s hm hρ e
    have hd := s.d_ge
    have hy := hpow d (by omega)
    have s' : Scale N d A c m :=
      ⟨hN, hd, hA, hc, s.expand hy hc'⟩
    exact hw s' hm hρ (s.pay (by positivity) (by exact_mod_cast hy) hc') F hT e
end Affine
end OAI.NumberTheory.Transcendence.Drive
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Instructions.Gates ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Instructions
open Probe MatrixApprox
open Real (exp log)
open Braid
public structure Model (B : Board) where
  β : qbar
  w : ℕ
  D : ℝ
  P : ℕ
  h : Ready B β w D P
  C : Columns B
  valid : C.Valid β w D
  pad : B.Pad
  κ : (ZMod B.n)ˣ
  basis : C.Basis
  uniform : B.Reference pad
  basis_small : basis.Small (tiny B D)
  col_ref : ∀ i k c x, Near C.rankBudget (-prec D)
    (C.express β basis i k ((C.raw i k c x).map (fun a => (a : ℂ))))
    (C.ideal pad κ i k c x)
namespace Model
variable {B : Board} (M : Model B)
public abbrev J := Kernel.Jet B.Slot M.P
public abbrev State := M.C.S × M.J
public abbrev Mark := M.C.Labels × M.J
public instance nz_P : NeZero M.P := ⟨ne_of_gt (lt_of_lt_of_le (by decide) M.h.P_two)⟩
public abbrev Aux := B.Slot × M.C.Aux
public abbrev Spine := Fin M.P × M.C.Spine
public abbrev PortMark := B.Sig × M.Aux × M.Spine
set_option synthInstance.maxSize 512 in
public instance _inst_dec_mark : DecidableEq M.Mark := inferInstance
set_option synthInstance.maxSize 512 in
public instance _inst_fin_mark : Fintype M.Mark := inferInstance
set_option synthInstance.maxSize 512 in
public instance _inst_dec_pmark : DecidableEq M.PortMark := inferInstance
set_option synthInstance.maxSize 512 in
public instance _inst_fin_pmark : Fintype M.PortMark := inferInstance
set_option synthInstance.maxSize 512 in
public instance _inst_dec_state : DecidableEq M.State := inferInstance
set_option synthInstance.maxSize 512 in
public instance _inst_fin_state : Fintype M.State := inferInstance
public def shuffle : M.Mark ≃ M.PortMark where
  toFun
    | ((s,a,z),j,k) => (s,(k,a),j,z)
  invFun
    | (s,(k,a),j,z) => ((s,a,z),j,k)
  left_inv _ := rfl
  right_inv _ := rfl
public def relabel (A : Matrix M.Mark M.Mark ℂ) : Matrix M.PortMark M.PortMark ℂ :=
  Matrix.reindex M.shuffle M.shuffle A
theorem relabel_mul (A C : Matrix M.Mark M.Mark ℂ) :
    M.relabel (A * C) = M.relabel A * M.relabel C := by
  exact MatrixApprox.reindex_mul M.shuffle M.shuffle M.shuffle A C
theorem relabel_one : M.relabel 1 = 1 := MatrixApprox.reindex_one _
public abbrev Register (B : Board) := (i : B.Island) → B.Reads i
public def visible (m : M.Mark) : Register B :=
  fun i => B.reads M.pad i m.2.2 m.1.1
public def gauge (G : M.C.Basis) (n : ℕ) : Coord M.Mark M.State ℂ :=
  Coord.blockDiagonal (fun j : M.J => M.C.gauge M.β G (anchor B j.2 + n))
public def refEmb : qbar →+* ℂ := qbar.val.toRingHom
public def transform (e : qbar →+* ℂ) (G : M.C.Basis) (m n : ℕ)
    (A : Matrix M.State M.State qbar) : Matrix M.Mark M.Mark ℂ :=
  (M.gauge G n).change (M.gauge G m) (A.map e)
theorem transform_mul (e : qbar →+* ℂ) (G : M.C.Basis) (m n p : ℕ)
    (A C : Matrix M.State M.State qbar) :
    M.transform e G m p (A * C) = M.transform e G n p A * M.transform e G m n C := by
  unfold transform
  rw [Matrix.map_mul]
  exact Coord.change_mul ..
theorem transform_one (e : qbar →+* ℂ) (G : M.C.Basis) (m : ℕ) :
    M.transform e G m m 1 = 1 := by
  rw [transform, Matrix.map_one, Coord.change_one] <;> simp
public structure Save where
  emb : qbar →+* ℂ
  basis : M.C.Basis
  pad : B.Pad
  fix : emb M.β = M.β
  small : basis.Small (tiny B M.D)
  raw_small : ∀ i k c x,
    MatSmall (tiny B M.D) ((M.C.raw i k c x).map emb)
  col : ∀ i k c, ∃ clean : B.Arg i → Matrix M.C.Labels M.C.Labels ℂ,
    Ported (fun _ => ()) (fun _ => B.reads pad i k) ((B.b : ℝ)^2000) clean ∧
    ∀ x, Near M.C.rankBudget (-((B.b : ℝ)^1000 * M.D))
      (M.C.express M.β basis i k ((M.C.raw i k c x).map emb))
      (clean x)
public inductive Mode
  | front | back
variable {X : Type}
public def allBack (pad : B.Pad) (z : B.Sig) (i : Fin B.ib) (k : B.Slot) :=
  B.reads pad (some i) k z
public def Ports (pad : B.Pad) (mode : Mode) (b : ℝ)
    (clean : X → Matrix M.Mark M.Mark ℂ) : Prop :=
  match mode with
  | .front => Ported Prod.fst (B.reads pad none) b (fun x => M.relabel (clean x))
  | .back => Ported (fun _ => ()) (fun _ => allBack pad) b (fun x => M.relabel (clean x))
public def rank : ℝ := Fintype.card M.State / rate B
public def mCost (c : ℝ) : ℝ := c * M.D - fee M.D
public def refCost (c : ℝ) : ℝ := c * share B M.D - fee M.D
public def diag (f : Register B → ℂ) : Matrix M.Mark M.Mark ℂ :=
  Matrix.diagonal (fun m => f (M.visible m))
public def Runs (mode : Mode) (m n : ℕ) (f : X → Register B → ℂ) (c : ℝ) : Prop :=
  (∀ x, MatSmall (M.refCost c) (M.diag (f x))) ∧
  ∃ A : X → Matrix M.State M.State qbar,
    MatHeight (M.mCost c) A ∧
    (∀ x, Near (c * M.rank) (M.refCost c - prec M.D)
      (M.transform refEmb M.basis m n (A x)) (M.diag (f x))) ∧
    ∀ s : M.Save,
      (∀ x, MatSmall (M.mCost c) (M.transform s.emb s.basis m n (A x))) ∧
      ∃ clean : X → Matrix M.Mark M.Mark ℂ,
        M.Ports s.pad mode (c * bandwidth B) clean ∧
        ∀ x, Near (c * M.rank) (M.mCost c - rate B * M.D)
          (M.transform s.emb s.basis m n (A x)) (clean x)
theorem rank_pos : 0 < M.rank :=
  div_pos (Nat.cast_pos.mpr Fintype.card_pos) rate_pos
theorem refCost_mono : Monotone M.refCost := fun _ _ h =>
  sub_le_sub_right (mul_le_mul_of_nonneg_right h M.h.share_pos.le) _
theorem mCost_mono : Monotone M.mCost := fun _ _ h =>
  sub_le_sub_right (mul_le_mul_of_nonneg_right h M.h.Dpos.le) _
theorem ref_delta : 0 ≤ M.refCost (delta B) :=
  sub_nonneg.mpr M.h.fee_share
theorem m_delta : 100 * tiny B M.D ≤ M.mCost (delta B) := by
  unfold mCost
  linarith [M.h.fee_tiny, M.h.room', M.h.tiny_pos]
theorem m_delta_nonneg : 0 ≤ M.mCost (delta B) :=
  (mul_nonneg (by norm_num) M.h.tiny_pos.le).trans M.m_delta
theorem log_state :
    log (Fintype.card M.State) + 5 ≤ fee M.D := by
  rw [← Nat.card_eq_fintype_card, ← logCard, logCard_prod, logCard_prod]
  have hs := M.valid.size
  unfold logCard at *
  rw [Nat.card_fin, Nat.card_fin]
  linarith [M.h.fee_lower]
theorem log_mark : log (Fintype.card M.Mark) + 5 ≤ fee M.D := by
  rw [(M.gauge M.basis 0).card]
  exact M.log_state
theorem log_S : log (Fintype.card M.C.S) ≤ fee M.D := by
  have he : (Fintype.card M.C.S : ℝ) ≤ Fintype.card M.State := by
    rw [Fintype.card_prod]
    exact_mod_cast Nat.le_mul_of_pos_right _ Fintype.card_pos
  exact (Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos) he).trans
    (by linarith [M.log_state])
theorem diag_mul (f g : Register B → ℂ) :
    M.diag (f * g) = M.diag f * M.diag g :=
  (Matrix.diagonal_mul_diagonal _ _).symm
theorem diag_one : M.diag 1 = 1 := Matrix.diagonal_one
variable {M} {mode : Mode}
namespace Ports
variable {pad : B.Pad} {a b : ℝ}
  {A C : X → Matrix M.Mark M.Mark ℂ}
theorem mono (h : M.Ports pad mode a A) (he : a ≤ b) : M.Ports pad mode b A := by
  cases mode <;> simp only [Model.Ports] at * <;> exact Ported.mono h he
theorem mul (h : M.Ports pad mode a A) (h' : M.Ports pad mode b C) :
    M.Ports pad mode (a + b) (fun x => A x * C x) := by
  cases mode <;> simp only [Model.Ports, relabel_mul] <;> exact Ported.mul h h'
set_option synthInstance.maxSize 512 in
theorem one : M.Ports pad mode 0 (fun _ : X => 1) := by
  cases mode <;> simp only [Model.Ports, relabel_one] <;> exact Ported.one
end Ports
namespace Runs
variable {m n p : ℕ} {a b : ℝ} {f g : X → Register B → ℂ}
theorem mono (h : M.Runs mode m n f a) (he : a ≤ b) : M.Runs mode m n f b := by
  have hr := mul_le_mul_of_nonneg_right he M.rank_pos.le
  have hs := M.mCost_mono he
  have ht := M.refCost_mono he
  obtain ⟨hd,A,ha,href,hsv⟩ := h
  refine ⟨fun x => (hd x).mono ht, A, ha.mono hs,
    fun x => (href x).mono hr (sub_le_sub_right ht _), fun s => ?_⟩
  obtain ⟨hc,C,hp,h⟩ := hsv s
  exact ⟨fun x => (hc x).mono hs, C,
    hp.mono (mul_le_mul_of_nonneg_right he bandwidth_pos.le),
    fun x => (h x).mono hr (sub_le_sub_right hs _)⟩
theorem mul (h : M.Runs mode n p f a) (h' : M.Runs mode m n g b) :
    M.Runs mode m p (f * g) (a + b) := by
  obtain ⟨hd,A,ha,hr,hs⟩ := h
  obtain ⟨hd',C,ha',hr',hs'⟩ := h'
  refine ⟨fun x => ?_, fun x => A x * C x, (ha.mul ha').mono ?_, fun x => ?_, fun s => ?_⟩
  · rw [Pi.mul_apply, diag_mul]
    exact ((hd x).mul (hd' x)).mono (by unfold refCost; linarith only [M.log_mark])
  · unfold mCost
    linarith only [M.log_state]
  · beta_reduce
    rw [add_mul, M.transform_mul _ _ _ n, Pi.mul_apply, diag_mul]
    refine ((hr x).symm.mul_precision (hr' x).symm (hd x) (hd' x)
      (zero_le_one.trans M.h.prec_one)).symm.mono le_rfl ?_
    unfold refCost
    linarith only [M.log_mark]
  · obtain ⟨hc,U,hp,h⟩ := hs s
    obtain ⟨hc',V,hp',h'⟩ := hs' s
    simp only [add_mul, M.transform_mul _ _ _ n]
    refine ⟨fun x => ((hc x).mul (hc' x)).mono ?_, _, hp.mul hp',
      fun x => ((h x).mul_precision (h' x) (hc x) (hc' x)
        (mul_nonneg rate_pos.le M.h.Dpos.le)).mono le_rfl ?_⟩
    all_goals unfold mCost; linarith only [M.log_mark]
theorem one : M.Runs mode m m (1 : X → Register B → ℂ) (delta B) := by
  have hr := mul_nonneg (delta_pos (B := B)).le M.rank_pos.le
  refine ⟨fun x => ?_, fun _ => 1, MatHeight.one.mono M.m_delta_nonneg,
    fun x => ?_, fun s => ?_⟩
  · rw [Pi.one_apply, diag_one]
    exact MatSmall.one.mono M.ref_delta
  · simp only [transform_one, Pi.one_apply, diag_one]
    exact (Near.refl ..).mono hr le_rfl
  · simp only [transform_one]
    exact ⟨fun _ => MatSmall.one.mono M.m_delta_nonneg,
      _, Ports.one.mono (mul_nonneg delta_pos.le bandwidth_pos.le),
      fun _ => (Near.refl ..).mono hr le_rfl⟩
theorem prod {ι : Type} {f : ι → X → Register B → ℂ}
    (h : ∀ i, M.Runs mode m m (f i) a) (t : Finset ι) :
    M.Runs mode m m (∏ i ∈ t, f i) (t.card * a + delta B) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul,
        zero_add] using (one (X := X) (M := M) (mode := mode) (m := m))
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add,
        Nat.cast_one, add_mul, one_mul, add_comm _ a, add_assoc]
    exact (h i).mul ih
theorem chain {f : Fin n → X → Register B → ℂ}
    (h : ∀ i, M.Runs mode i.val (i.val + 1) (f i) a) :
    M.Runs mode 0 n (∏ i, f i) (n * a + delta B) := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero, Nat.cast_zero, zero_mul, zero_add]
    exact one
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, mul_comm, Nat.cast_succ, add_mul, one_mul,
        add_comm _ a, add_assoc]
    exact (h (Fin.last n)).mul (ih fun i => h i.castSucc)
end Runs
variable (M)
theorem flat_small (k : B.Slot) {n : ℕ} (hn : n ≤ B.ib) :
    (flat M.β M.C.wt (anchor B k + n)).Small (tiny B M.D) := by
  let x := anchor B k + n
  let f (i : M.C.S) := (Complex.exp (M.β : ℂ) ^ x) ^ (M.C.wt i)
  have he (i : M.C.S) :
      ‖f i‖ = exp ((M.β : ℂ).re * x * M.C.wt i) := by
    rw [mul_comm _ (M.C.wt i : ℝ), mul_comm _ (x : ℝ), Real.exp_nat_mul, Real.exp_nat_mul]
    simp [f, Complex.norm_exp]
  have h (i : M.C.S) : |(M.β : ℂ).re * x * M.C.wt i| ≤ tiny B M.D := by
    rw [abs_mul, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ x by positivity),
        abs_of_nonneg (show (0:ℝ) ≤ M.C.wt i by positivity)]
    refine le_trans ?_ (M.h.flat_bound k n hn)
    gcongr
    · exact Complex.abs_re_le_norm _
    · exact M.valid.wt_le i
  constructor
  · exact MatSmall.diagonal (f := f) fun i => by
      rw [he]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (h i))
  · exact MatSmall.diagonal (f := fun i => (f i)⁻¹) fun i => by
      rw [norm_inv, he, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (h i))
theorem gauge_small {G : M.C.Basis} (h : G.Small (tiny B M.D)) {n : ℕ} (hn : n ≤ B.ib) :
    (M.gauge G n).Small (3 * tiny B M.D) :=
  Coord.blockDiagonal_small fun j => (h.comp (M.flat_small j.2 hn)).mono
    (by linarith [M.log_S, M.h.fee_tiny])
theorem transform_small {s : M.Save} {m n : ℕ} (hm : m ≤ B.ib) (hn : n ≤ B.ib)
    {A : Matrix M.State M.State qbar} {a : ℝ} (h : MatSmall a (A.map s.emb)) :
    MatSmall (a + 8 * tiny B M.D) (M.transform s.emb s.basis m n A) :=
  (h.change (M.gauge_small s.small hn) (M.gauge_small s.small hm)).mono
    (by linarith [M.log_state, M.h.fee_tiny])
public def depth (i : B.Island) : ℕ := i.elim 0 (fun j => j.val + 1)
public def route (i : B.Island) : Mode := i.elim .front (fun _ => .back)
theorem depth_le (i : B.Island) : depth i ≤ B.ib := by
  cases i with
  | none => exact Nat.zero_le _
  | some j => exact j.isLt
theorem ports_route {i : B.Island} {pad : B.Pad} {a : ℝ}
    {clean : X → Matrix M.Mark M.Mark ℂ}
    (h : Ported Prod.fst (B.reads pad i) a (fun x => M.relabel (clean x))) :
    M.Ports pad (route i) a clean := by
  cases i with
  | none => exact h
  | some j =>
    exact h.relax (slot' := fun _ => ()) (read' := fun _ => allBack pad)
      (fun _ _ _ => rfl) (fun _ _ _ he => congrFun (congrFun he j) _)
section Column
variable (i : B.Island) (c : B.Col)
public def readCol (y : B.Arg i) : Matrix M.State M.State qbar :=
  Matrix.blockDiagonal (fun j : M.J => M.C.raw i j.2 c y)
theorem readCol_height : MatHeight (M.mCost (delta B)) (M.readCol i c) := by
  have h k : MatHeight (tiny B M.D) (M.C.raw i k c) :=
    matHeight_iff.mpr (M.valid.height ..)
  refine (MatHeight.collect h ?_).mono ?_
  swap
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mCost]
    linarith only [M.h.room, M.h.fee_tiny, M.h.tiny_pos,
      mul_le_mul_of_nonneg_right M.h.L_b M.h.tiny_pos.le]
  · intro y u v
    rw [readCol, Matrix.blockDiagonal_apply]
    split
    · exact fun _ => ⟨_, _, _, _, rfl⟩
    · simp
theorem readCol_map (y : B.Arg i) (e : qbar →+* ℂ) :
    (M.readCol i c y).map e =
      Matrix.blockDiagonal (fun j : M.J => (M.C.raw i j.2 c y).map e) := by
  ext
  simp only [readCol, Matrix.map_apply, Matrix.blockDiagonal_apply]
  split <;> simp
theorem col_rank :
    ∑ _ : M.J, M.C.rankBudget ≤ delta B * M.rank := by
  rw [rank, Fintype.card_prod, Nat.cast_mul, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Columns.rankBudget, ← mul_div_assoc (delta B), le_div_iff₀ rate_pos]
  have e := mul_le_mul_of_nonneg_right M.h.rank_col
    (show (0:ℝ) ≤ Fintype.card M.C.S * Fintype.card M.J by positivity)
  convert e using 1
  ring
theorem readCol_near {y : B.Arg i} {e : qbar →+* ℂ} {G : M.C.Basis} {a : ℝ}
    {clean : B.Slot → Matrix M.C.Labels M.C.Labels ℂ}
    (h : ∀ k, Near M.C.rankBudget a
      (M.C.express M.β G i k ((M.C.raw i k c y).map e))
      (clean k)) :
    Near (delta B * M.rank) a
      (M.transform e G (depth i) (depth i) (M.readCol i c y))
      (Matrix.blockDiagonal fun j : M.J => clean j.2) := by
  rw [transform, readCol_map, gauge, Coord.blockDiagonal_change]
  exact (Near.blockDiagonal (fun j : M.J => h j.2)).mono M.col_rank le_rfl
theorem runCol (arg : X → B.Arg i) :
    M.Runs (route i) (depth i) (depth i)
      (fun x r => colPhase M.κ i c (arg x) (r i)) (delta B) := by
  refine ⟨fun x => MatSmall.diagonal (fun m => ?_), _,
    (M.readCol_height i c).precomp arg, fun x => ?_, fun s => ?_⟩
  · simpa [colPhase, AddChar.norm_apply] using Real.one_le_exp M.ref_delta
  · have H := M.readCol_near i c (e := refEmb) (fun k => M.col_ref i k c (arg x))
    unfold Columns.ideal at H
    rw [Matrix.blockDiagonal_diagonal] at H
    exact H.mono le_rfl (by linarith only [M.ref_delta])
  · choose clean hPort hNear using fun k => s.col i k c
    refine ⟨fun x => ?_,
      fun x => Matrix.blockDiagonal fun j => clean j.2 (arg x),
      M.ports_route ?_, fun x => ?_⟩
    · have ht : MatSmall (tiny B M.D) ((M.readCol i c (arg x)).map s.emb) := by
        rw [readCol_map]
        exact MatSmall.blockDiagonal (fun _ => s.raw_small _ _ _ _)
      exact (M.transform_small (depth_le i) (depth_le i) ht).mono
        (by linarith [M.m_delta, M.h.tiny_pos])
    · refine (Ported.mux (fun k => (hPort k).precomp arg) ?_).mono M.h.port_col
      intro x a' k' m' j' z' a k m j z
      change Matrix.blockDiagonal (fun j : M.J => clean j.2 (arg x))
        ((a',m',z'),j',k') ((a,m,z),j,k) = _
      by_cases hk : k' = k <;>
        simp [Matrix.blockDiagonal_apply, hk]
    · refine (M.readCol_near i c (fun k => hNear k (arg x))).mono le_rfl ?_
      have h : rate B ≤ (B.b : ℝ)^1000 := M.h.rate_b.trans (le_self_pow₀ bb_one (by decide))
      linarith only [mul_le_mul_of_nonneg_right h M.h.Dpos.le, M.m_delta_nonneg]
end Column
end Model
end OAI.NumberTheory.Transcendence.Exponential.Instructions
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Scale.Algebraic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Scale
open Polynomial Filter Real IntermediateField
variable (σ : Scale)
private lemma light_minpoly {x : ℕ → qbar} (hx : σ.s.Portable x) (j : ℕ) :
    σ.Light (fun i ↦ ((minpoly ℚ (x i)).coeff j : ℂ)) := by
  obtain ⟨d, hd⟩ := hx.degree
  refine σ.moored_iff.mp ⟨(σ.s.heightO_map (algebraMap ℚ ℂ)
    (fun i ↦ (minpoly ℚ (x i)).coeff j)).mpr ?_, ⊥, inferInstance,
    .of_forall fun _ ↦ (⊥ : IntermediateField ℚ ℂ).algebraMap_mem _⟩
  refine σ.s.isBigO_smaller (((σ.s.isBigO_const (log 2)).add hx.height.bound).const_mul_left
    (d : ℝ)) (fun _ ↦ height_nonneg _) fun i ↦ ?_
  exact ((height_le_affineHeight (minpoly ℚ (x i)).finite_range_coeff j).trans
    (affineHeight_minpoly_le _)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hd i)
      (add_nonneg (log_nonneg (by norm_num)) (height_nonneg _)))
lemma S'_le_acl : σ.S' ≤ σ.S.acl := by
  intro a ha
  obtain ⟨x', hx', hxa'⟩ := mem_S'.mp ha
  obtain ⟨x, hx, he⟩ := hx'.floating.portable
  have hxa := hxa'.congr' he.symm
  obtain ⟨d, hd⟩ := hx.degree
  let t := Finset.range (d + 1)
  let c (j i : ℕ) : ℂ := (minpoly ℚ (x i)).coeff j
  have hc (j) : σ.Light (c j) := σ.light_minpoly hx j
  let b (j) : σ.S := ⟨_, mem_S.mpr ⟨_, hc j, (hc j).moderate.rep⟩⟩
  have hb (j) : σ.Rep (c j) (b j) := (hc j).moderate.rep
  refine mem_acl.mpr ⟨∑ j ∈ t, monomial j (b j), ?_, ?_⟩
  · intro h
    have hall : ∀ᶠ i in σ.ultra, ∀ j ∈ t, c j i = 0 := by
      refine (eventually_all_finset t).mpr fun j hj ↦
        (hc j).light'.negligible_iff.mp ((hb j).eq_zero.mp ?_)
      have h' : b j = 0 := by
        simpa only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', hj,
          ite_true, coeff_zero] using congrArg (·.coeff j) h
      exact congrArg (fun a : σ.S ↦ (a : ℂ)) h'
    obtain ⟨i, hi⟩ := hall.exists
    have h1 := hi (minpoly ℚ (x i)).natDegree (Finset.mem_range.mpr (Nat.lt_succ_of_le (hd i)))
    have hm := minpoly.monic
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (x i)).isIntegral
    simp [c, hm.coeff_natDegree] at h1
  · rw [map_sum]
    simp only [aeval_monomial]
    have hr : σ.Rep (fun i ↦ ∑ j ∈ t, c j i * (x i : ℂ) ^ j)
        (∑ j ∈ t, (b j : ℂ) * a ^ j) :=
      rep_sum (fun j _ ↦ (hb j).mul (hxa.pow j))
    refine hr.eq_of_eq σ.rep_zero (.of_forall fun i ↦ ?_)
    have hp : aeval (x i : ℂ) (minpoly ℚ (x i)) = 0 := by
      have e : minpoly ℚ (x i : ℂ) = minpoly ℚ (x i) :=
        minpoly.algHom_eq qbar.val qbar.val.injective (x i)
      rw [← e]
      exact minpoly.aeval _ _
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (hd i))] at hp
    simp only [Algebra.smul_def] at hp
    exact hp
lemma acl_S : σ.S.acl = σ.S' :=
  le_antisymm ((acl_mono σ.S_le).trans_eq (acl_eq_self _)) σ.S'_le_acl
lemma transcendental_iff {a : ℂ} :
    Transcendental σ.S a ↔ a ∉ σ.S' := by
  rw [← acl_S, mem_acl]
  rfl
lemma transcendental_of_sep {z : ℂ}
    (hz : ∀ d : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ κ : qbar, (minpoly ℚ κ).natDegree ≤ d →
      exp (-C * (1 + height κ)) ≤ ‖z - κ‖) :
    Transcendental σ.S (σ.ι z) := by
  rw [transcendental_iff]
  intro h
  obtain ⟨x', hx', hxz'⟩ := mem_S'.mp h
  obtain ⟨x, hx, he⟩ := hx'.floating.portable
  have ht := ((σ.rep_const z).eq_iff_tiny (hxz'.congr' he.symm)).mp rfl
  obtain ⟨d, hd⟩ := hx.degree
  obtain ⟨C, hC, hz⟩ := hz d
  obtain ⟨D, hD, hh⟩ := σ.s.heightO_iff.mp hx.height
  refine σ.s.not_tiny_iff.mpr ⟨C * (1 + D), by positivity, ?_⟩ ht
  filter_upwards [hh, σ.s.tendsto.eventually (eventually_ge_atTop 1)] with i hi hi'
  refine le_trans (exp_le_exp.mpr ?_) (hz _ (hd i))
  rw [neg_mul, neg_mul, mul_assoc, add_mul, one_mul, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (add_le_add hi' hi) hC.le
end OAI.NumberTheory.Transcendence.Arith.Scale
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Numerical.Descend ===
section
section
namespace OAI.NumberTheory.Transcendence.Exponential
open Arith
open IntermediateField
theorem LogAI.assemblyStep.{u} (h : LogAIScaled.{u}) : LogAI.{u} := by
  intro ι ℓ hℓ li
  obtain ⟨σ⟩ := (inferInstance : Nonempty Scale)
  exact (ai_bot.mp ((h ι ℓ hℓ li σ).mono_base bot_le)).of_comp σ.ι
theorem ExpOverLog.assemblyStep (h : ExpOverLogScaled) : ExpOverLog := by
  intro β hβ hh
  obtain ⟨σ⟩ := (inferInstance : Nonempty Scale)
  rw [← mem_acl, ← map_mem_acl σ.ι, mem_acl] at hh
  exact h β hβ σ (hh.mono_base le_sup_right)
end OAI.NumberTheory.Transcendence.Exponential
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.GM.Cover ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.GM
variable {k : Type} [Field k]
variable (k) in
theorem exists_root_cover [CharZero k] (n : ℕ) [NeZero n] :
    ∃ (A : Cover (line k)) (r : A), r ^ n = A.t ∧
      ∃ q : Sol (RingHom.id k) A, q r = 1 := by
  have hn : IsUnit (n : R k) := by
    rw [← map_natCast (algebraMap k (R k))]
    exact (NeZero.ne (n : k)).isUnit.map _
  let p : EtRoot (R k) := ⟨n, NeZero.ne _, t k, isUnit_t k, hn⟩
  let A := Cover.ofRing (line k) p.Alg
  refine ⟨A, p.root, p.root_pow, ?_⟩
  have hu : (1 : k) ^ p.n = (base k).toRingHom p.t := by simp [p]
  let q := p.lift (base k).toRingHom 1 hu
  refine ⟨⟨q.toRingHom, ?_⟩, p.lift_root _ _ hu⟩
  intro a
  rw [IsScalarTower.algebraMap_apply k (R k) A]
  exact (q.commutes _).trans ((base k).commutes a)
open Complex
theorem root_transport [CurveTopo] {ι : k →+* ℂ} {x y : Sol ι (R k)}
    (γ : Path x y) (n : ℕ) [NeZero n] (f : unitInterval → ℂ)
    (hc : Continuous f) (hf : ∀ s, f s ^ n = γ s (t k)) :
    f 1 = f 0 * exp (regularWord (.mk γ) [ω k] / n) := by
  have h (s) : f s ≠ 0 := by
    intro e
    exact val_ne_zero _ ((hf s).symm.trans (by rw [e, zero_pow (NeZero.ne n)]))
  obtain ⟨g,hg,-⟩ := isCoveringMap_exp.exists_path_lifts
    ⟨_, hc.subtype_mk h⟩ (log (f 0)) (Subtype.ext (exp_log (h 0)).symm)
  have e (s) : exp (g s) = f s := congrArg Subtype.val (congrFun hg s)
  have L := single_pole_log _ () (γ.map (poleEquiv (puncture k) ι).continuous)
    (fun s => n * g s) (by fun_prop) (by
      intro s
      rw [exp_sub, exp_nat_mul, exp_nat_mul, e, e, hf, hf]
      simp [poleEquiv_apply])
  have w : regularWord (.mk γ) [ω k] = n * g 1 - n * g 0 := by
    rw [regularWord_ω]
    exact L
  rw [w, ← mul_sub, mul_div_cancel_left₀ _ (NeZero.ne _), exp_sub, e, e,
    mul_div_cancel₀ _ (h _)]
end OAI.NumberTheory.Transcendence.Curves.GM
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.GM.Matrix ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.GM
open Complex Matrix MixedTate
public def letter : Word Unit 1 := ⟨[()], le_rfl⟩
public def empty : Word Unit 1 := ⟨[], Nat.zero_le _⟩
@[simp] theorem val_letter : letter.val = [()] := rfl
@[simp] theorem val_empty : empty.val = [] := rfl
theorem casesWord {motive : Word Unit 1 → Prop}
    (h : motive letter) (g : motive empty) (w : Word Unit 1) : motive w := by
  rcases w with ⟨_ | ⟨⟨⟩, _ | _⟩, hw⟩
  · exact g
  · exact h
  · simp at hw
theorem extSeries {A : Type*} [Zero A] {x y : TWords A Unit 1}
    (h : x letter = y letter) (g : x empty = y empty) : x = y := by
  apply Series.coeff_injective
  funext i
  rw [Series.coeff_eq, Series.coeff_eq]
  cases i using casesWord
  · exact h
  · exact g
public def wordEquiv : Fin 2 ≃ Word Unit 1 where
  toFun := ![letter, empty]
  invFun w := if w = letter then 0 else 1
  left_inv i := by fin_cases i <;> simp [show empty ≠ letter by decide]
  right_inv w := by cases w using casesWord <;> simp [show empty ≠ letter by decide]
@[simp] theorem wordEquiv_zero : wordEquiv 0 = letter := rfl
@[simp] theorem wordEquiv_one : wordEquiv 1 = empty := rfl
@[simp] theorem wordEquiv_symm_letter : wordEquiv.symm letter = 0 := wordEquiv.symm_apply_apply 0
@[simp] theorem wordEquiv_symm_empty : wordEquiv.symm empty = 1 := wordEquiv.symm_apply_apply 1
variable (ℓ : ℂ)
public def matrix : TMatrix (Word Unit 1) :=
  (TMatrix.step 0 ℓ).reindex wordEquiv
theorem matrix_apply (i j) :
    (matrix ℓ).P i j =
      !![tatePeriod, ℓ; 0, 1] (wordEquiv.symm i) (wordEquiv.symm j) := by
  simp [matrix, TMatrix.reindex_apply, TMatrix.step_P]
theorem matrix_toSys : (matrix ℓ).toSys = (kummer ℓ).reindex wordEquiv :=
  TMatrix.reindex_toSys ..
theorem matrix_deg (i) : (matrix ℓ).deg i = (i.val.length : ℤ) := by
  cases i using casesWord <;> simp [matrix, TMatrix.step_deg]
variable {k : Type} [Field k] {ι : k →+* ℂ} {x y : Sol ι (R k)}
private theorem hol_eq
    (γ : πpath (poleEquiv (puncture k) ι x) (poleEquiv (puncture k) ι y)) (n : ℤ)
    (hn : iteratedIntegral γ [poleForm (poleMap (puncture k) ι) ()] = ℓ + n * tatePeriod) :
    poleHolonomy (poleMap (puncture k) ι) (.fin 1) γ =
      (n : ℚ) • wordColumn (matrix ℓ) letter + wordColumn (matrix ℓ) empty := by
  apply extSeries <;>
    rw [Series.add_apply, Series.smul_apply, wordColumn_coeff, wordColumn_coeff,
      poleHolonomy, holonomy_apply _ _ (BWord.allows_length _)] <;>
    simp [hn, matrix_apply, add_comm, Rat.smul_def]
theorem isPathMatrix (h : exp ℓ = y (t k) / x (t k)) :
    IsPathMatrix (poleMap (puncture k) ι) (poleEquiv (puncture k) ι x) (poleEquiv (puncture k) ι y) 1 (matrix ℓ) := by
  refine ⟨matrix_deg ℓ, le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)⟩
  · let V := ordinaryRat (poleMap (puncture k) ι) (poleEquiv (puncture k) ι x) (poleEquiv (puncture k) ι y) 1
    have hmem (n : ℤ) :
        (n : ℚ) • wordColumn (matrix ℓ) letter + wordColumn (matrix ℓ) empty ∈ V := by
      have hn : exp (ℓ + n * tatePeriod) = y (t k) / x (t k) := by
        rw [← h, exp_add, exp_int_mul, exp_tatePeriod, _root_.one_zpow, mul_one]
      rw [← hol_eq _ _ _ (single_expPath _ hn)]
      exact poleHolonomy_mem _ _ _
    have he : wordColumn (matrix ℓ) empty ∈ V := by simpa using hmem 0
    rintro _ ⟨w,rfl⟩
    cases w using casesWord
    · simpa using V.sub_mem (hmem 1) he
    · exact he
  · rintro _ ⟨γ,rfl⟩
    have he : exp (iteratedIntegral γ [poleForm (poleMap (puncture k) ι) ()]) = exp ℓ := by
      simp [exp_single_pole, h, poleEquiv_apply]
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp he
    dsimp only [SetLike.mem_coe]
    rw [hol_eq _ _ _ hn]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩))
      (Submodule.subset_span ⟨_,rfl⟩)
end OAI.NumberTheory.Transcendence.Curves.GM
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arc.RouteLabels ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arc.Family
open Curves Matrix Cover
variable {k α V : Type} [Field k] {L : Line k} {A : Cover L}
variable [Finite α] [DecidableEq α] {n m : ℕ} [NeZero m]
section
variable (F : Family A α V) (s : A.FrameSheet F.a α n m)
public def label (v : V) (z : Sol (RingHom.id k) A) (u : Sheet (Word α n) m) :
    s.E.Fiber (F.ι v) (F.mark v z) :=
  (s.label (F.b v) _).symm (F.pin v z, u)
@[simp] lemma pullFiber_label (v z u) :
    pullFiber s.proj (F.label s v z u) = F.pin v z :=
  s.pullFiber_label_symm ..
@[simp] lemma tag_label (v z u) :
    s.tag (F.b v) (F.label s v z u).val = u :=
  s.tag_label_symm ..
lemma pull_label (v z u) :
    pull s.proj (F.label s v z u).val = z.extend (F.ι v) :=
  congrArg Subtype.val (F.pullFiber_label ..)
end
namespace Route
variable {F : Family A α V} {t : Transition (Word α n)}
variable (R : F.Route t) (s : A.FrameSheet F.a α n m) {τ : GQ}
public abbrev Spot (z : Sol (RingHom.id k) A) :=
  s.E.Fiber R.ρ (R.ρ (A.z z))
public def view (h : t.valid τ) (z : Sol (RingHom.id k) A) :
    R.Spot s z ≃ s.E.Fiber (F.ι (R.low τ)) (F.mark (R.low τ) z) :=
  s.E.mapFiberOf (emb τ) (RingHom.ext (R.commute_low h)) (R.commute_low h _)
lemma view_apply (h : t.valid τ) (z q b) :
    (R.view s h z q).val b = emb τ (q.val b) :=
  s.E.mapFiberOf_apply ..
public def tag (z : Sol (RingHom.id k) A) (u : Sheet (Word α n) m) :
    R.Spot s z :=
  (s.E.mapFiberOf qbar.val.toRingHom (RingHom.ext R.commute_high) (R.commute_high _)).symm
    (F.label s R.high z u)
lemma tag_high (z u b) :
    ((R.tag s z u).val b : ℂ) = (F.label s R.high z u).val b :=
  s.E.mapFiberOf_symm_apply qbar.val.toRingHom
    (RingHom.ext R.commute_high) (R.commute_high (A.z z)) (F.label s R.high z u) b
lemma pull_tag (z u) : pull s.proj (R.tag s z u).val = z.extend R.ρ := by
  apply Sol.ext; intro a; apply Subtype.ext
  rw [pull_apply, tag_high, ← pull_apply, pull_label]
  exact (R.commute_high _).symm
lemma view_tag (h : t.valid τ) {z e} (he : F.Reads R.high (R.low τ) τ z e)
    (u : Sheet (Word α n) m) :
    R.view s h z (R.tag s z u) =
      F.label s (R.low τ) z (e.orient τ m * u) := by
  have hc : Sol.Conj (liftGQ τ) (F.label s R.high z u).val
      (R.view s h z (R.tag s z u)).val := by
    intro b
    rw [← R.tag_high, ← coe_galRes, galRes_liftGQ, R.view_apply, emb_apply]
  have hp : pull s.proj (R.view s h z (R.tag s z u)).val = z.extend _ := by
    apply Sol.ext; intro a
    rw [pull_apply, view_apply, ← pull_apply, pull_tag]
    exact R.commute_low h _
  apply Subtype.ext
  apply (s.bijective (F.b (R.low τ))).injective
  dsimp only
  rw [s.tag_conj (F.b R.high) _ hc, hp, pull_label, pull_label, tag_label, tag_label, he.orient]
  rfl
lemma tag_low (h : t.valid τ) {z e} (he : F.Reads R.high (R.low τ) τ z e) (u b) :
    emb τ ((R.tag s z u).val b) =
      (F.label s (R.low τ) z (e.orient τ m * u)).val b := by
  rw [← R.view_tag s h he, view_apply]
variable (g : GK t.K)
lemma ρ_fixed (a) : (g : GQ) (R.ρ a) = R.ρ a :=
  g.property ⟨_, R.ρ_mem a⟩
public def spotsPerm (z) : Equiv.Perm (R.Spot s z) :=
  s.E.mapFiberOf (g : GQ).toAlgHom.toRingHom (RingHom.ext (R.ρ_fixed g)) (R.ρ_fixed g _)
lemma spotsPerm_apply (z q b) : (R.spotsPerm s g z q).val b = (g : GQ) (q.val b) :=
  s.E.mapFiberOf_apply ..
lemma tag_gk {z e} (he : F.Reads R.high (R.low g) g z e) (u b) :
    (g : GQ) ((R.tag s z u).val b) = (R.tag s z (e.orient g m * u)).val b := by
  apply Subtype.val_injective
  rw [tag_high]
  rw [← R.low_gk g]
  exact R.tag_low s (R.valid g) he u b
end Route
end OAI.NumberTheory.Transcendence.Arc.Family
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.SheetBounds ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.FiniteLabels
open ArithmeticBridge Function Series
variable {k : Type} [Field k] {ι : k →+* ℂ} {L : Line k}
public def coverOf (B : FinEt k L.R) : Cover L := by
  letI := Algebra.compHom B (algebraMap (Polynomial k) L.R)
  exact { carrier := B, towerPoly := .of_algebraMap_eq fun _ => rfl }
section Split
variable (x : Sol ι L.R)
public abbrev F (E : Cover L) := E.asFinEt.Fiber x
local instance finiteF (E : Cover L) : Finite (F x E) :=
  Finite.of_equiv _ (E.fiberOfSol x).symm
public abbrev action (E : Cover L) : Γ x →* Equiv.Perm (F x E) :=
  perm x E.asFinEt
lemma splits (E T : Cover L) (f : F x T → Equiv.Perm (F x E))
    (h : ∀ γ u i, action x E γ (f u i) = f (action x T γ u) i) :
    E.SplitBy T := by
  let := Fintype.ofFinite (F x E)
  choose g hg using fun i =>
    full x T.asFinEt E.asFinEt (fun u => f u i) (fun γ u => h γ u i)
  apply Cover.SplitBy.of_fiber g _ (L.eval_isUnit x).ne_zero
  · intro t
    obtain ⟨u, rfl⟩ := (T.fiberOfSol x).surjective t
    intro i j e
    have : u.comp (g i) = u.comp (g j) := (E.fiberOfSol x).injective e
    rw [hg, hg] at this
    exact (f u).injective this
  · rw [← Nat.card_eq_fintype_card]
    exact E.card_asFinEt_fiber x
lemma regular {G : Type} [Group G] (T : Cover L) (e : F x T ≃ G)
    (h : ∀ γ, ∃ g : G, ∀ u, e (action x T γ u) = g * e u) :
    T.Regular := by
  constructor
  · refine splits x T T (fun u => e.trans ((Equiv.mulLeft (e u)).trans e.symm)) ?_
    intro γ u i
    obtain ⟨g, hg⟩ := h γ
    apply e.injective
    simp [hg]
  · have : Nonempty (F x T) := ⟨e.symm 1⟩
    exact (T.card_asFinEt_fiber x).symm.trans_ne (Nat.card_pos (α:=F x T)).ne'
lemma closure_exists (E : Cover L) :
    ∃ T : Cover L, T.Regular ∧ E.SplitBy T ∧ T.deg = Nat.card (action x E).range := by
  let G := (action x E).range
  let π := (action x E).rangeRestrict
  have lc : IsLocallyConstant π := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro γ
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
      (lc_perm x E.asFinEt) γ] with δ h
    exact Subtype.ext h
  let r := MulAction.toPermHom G G
  obtain ⟨B, e, h⟩ := realize x (r.comp π) (lc.comp r)
  let T := coverOf B
  change F x T ≃ G at e
  change ∀ γ u, e (action x T γ u) = π γ * e u at h
  refine ⟨T, regular x T e (fun γ => ⟨_, h γ⟩), splits x E T (fun u => (e u).val) ?_,
    (T.card_asFinEt_fiber x).symm.trans (Nat.card_congr e)⟩
  intro γ u i
  rw [h]
  rfl
end Split
noncomputable local instance _linst_43f3_finiteF_1 : ∀ {k : Type} [inst : Field.{0} k] {ι : RingHom.{0, 0} k ℂ} {L : OAI.NumberTheory.Transcendence.Curves.Line k} (x : OAI.NumberTheory.Transcendence.Sol.{0, 0, 0} ι L.R) (E : OAI.NumberTheory.Transcendence.Curves.Cover L), Finite.{1} (OAI.NumberTheory.Transcendence.Curves.FiniteLabels.F x E) := @_root_.OAI.NumberTheory.Transcendence.Curves.FiniteLabels.finiteF
section Wreath
variable (x : Sol ι L.R)
lemma wreath {G : Type} [Group G] [Finite G]
    (A E : Cover L) (π : A →ₐ[L.R] E) (tag : E.Pt ι → G)
    (bij : Bijective fun u => (Cover.pull π u, tag u))
    (act : ∀ g, ∃ φ : E →ₐ[L.R] E, ∀ u : E.Pt ι,
      Cover.pull π (Cover.pull φ u) = Cover.pull π u ∧ tag (Cover.pull φ u) = tag u * g) :
    Nat.card (action x E).range ≤ A.deg.factorial * Nat.card G ^ A.deg := by
  let p : F x E → F x A := fun u => u.comp π
  let t : F x E → G := fun u => tag (E.asFinEt.point u)
  have pt (T : Cover L) : Injective (T.asFinEt.point (x:=x)) := by
    intro u v e
    exact (T.asFinEt.fiberEquiv x).symm.injective (Subtype.ext e)
  have ext (u v : F x E) (h : p u = p v) (k : t u = t v) : u = v := by
    have eq : E.asFinEt.point u = E.asFinEt.point v :=
      bij.1 (Prod.ext (congrArg A.asFinEt.point h) k)
    exact pt _ eq
  have h₀ (i : F x A) : ∃ u, p u = i ∧ t u = 1 := by
    obtain ⟨w, hw⟩ := bij.2 (A.asFinEt.point i, 1)
    have e : Cover.pull π w = A.asFinEt.point i := congrArg Prod.fst hw
    refine ⟨⟨w.toRingHom, fun b => ?_⟩, pt _ e, congrArg Prod.snd hw⟩
    rw [← π.commutes]
    exact (DFunLike.congr_fun e _).trans (i.commutes b)
  choose u₀ pu tu using h₀
  choose γ hy using fun g : (action x E).range => g.property
  let r g := (action x A (γ g), fun i => t (g.val (u₀ i)))
  have inj : Injective r := by
    intro g h e
    have rr (i) : g.val (u₀ i) = h.val (u₀ i) := by
      refine ext _ _ ?_ (congrFun (congrArg Prod.snd e) i)
      rw [← hy, ← hy]
      change ((et x).act E.asFinEt _ _).comp π = ((et x).act E.asFinEt _ _).comp π
      rw [← (et x).natural (D:=A.asFinEt), ← (et x).natural (D:=A.asFinEt)]
      exact DFunLike.congr_fun (congrArg Prod.fst e) _
    apply Subtype.ext
    refine Equiv.ext fun v => ?_
    obtain ⟨φ, hφ⟩ := act (t v)
    let w := u₀ (p v)
    have hw : w.comp φ = v := by
      have f := hφ (E.asFinEt.point w)
      have wt : t w = 1 := tu _
      exact ext _ _ ((pt A (a₁:=p (w.comp φ)) (a₂:=p w) f.1).trans (pu _))
        (f.2.trans (show t w * t v = t v by rw [wt, one_mul]))
    rw [← hw, ← hy, ← hy]
    change (et x).act E.asFinEt _ _ = (et x).act E.asFinEt _ _
    rw [(et x).natural (B:=E.asFinEt), (et x).natural (B:=E.asFinEt)]
    change (action x E _ w).comp φ = (action x E _ w).comp φ
    rw [hy, hy, rr]
  have perm : Nat.card (Equiv.Perm (F x A)) = (Nat.card (F x A)).factorial := by
    classical
    let := Fintype.ofFinite (F x A)
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.card_eq_fintype_card]
  simpa [perm, Nat.card_prod, Nat.card_fun, A.card_asFinEt_fiber x] using
    Nat.card_le_card_of_injective r inj
end Wreath
variable {α : Type} [Finite α] [DecidableEq α] {n m : ℕ} [NeZero m]
lemma card_mat : Nat.card (GroupMat α n m) ≤ m ^ (Nat.card (Word α n) ^ 2) := by
  have h := Nat.card_le_card_of_injective (Units.val : GroupMat α n m → _)
    (fun _ _ => Units.ext)
  change _ ≤ Nat.card (Word α n → Word α n → ZMod m) at h
  simpa [Nat.card_fun, ← pow_mul, pow_two] using h
variable [NumberField k] [CurveComponents]
lemma PathTag.split {a : Sol (RingHom.id k) L.R} {B : FinEt k L.R}
    (s : PathTag a α n m B) (b : PathBasis (Sol ι L.R) α) :
    ∃ T : Cover L, T.Regular ∧ (coverOf B).SplitBy T ∧
      T.deg ≤ m ^ (Nat.card (Word α n) ^ 2) := by
  let x := a.extend ι
  obtain ⟨T, h, r, d⟩ := closure_exists x (coverOf B)
  refine ⟨T, h, r, d.trans_le (le_trans ?_ card_mat)⟩
  change Nat.card (perm x B).range ≤ _
  choose γ hy using fun g : (perm x B).range => g.property
  choose p hp using fun g => exists_match a (γ g)
  refine Nat.card_le_card_of_injective (fun g => mat a n m b b (loop (p g))) ?_
  intro g h e
  refine Subtype.ext (Equiv.ext fun u => (s.label b x).injective
    (Subtype.ext (coeff_injective ?_)))
  rw [← hy, ← hy, ← hp g B, ← hp h B]
  beta_reduce at e
  exact (s.rule b b (loop (p g)) u).trans (by rw [e]; exact (s.rule b b (loop (p h)) u).symm)
namespace FrameTag
variable {A : Type} [CommRing A] [Algebra k A] [SmoothCurve k A]
    [ConnectedSpace (PrimeSpectrum A)] {a : Sol (RingHom.id k) A}
    {B : FinEt k A}
lemma shift (s : FrameTag a α n m B) (b : PathBasis (Sol ι A) α)
    (g : GroupMat α n m) :
    ∃ φ : B →ₐ[A] B, ∀ y u, s.label b y (u.comp φ) = s.label b y u * g := by
  let x := a.extend ι
  let l := s.label b x
  let f := fun u => l.symm (l u * g)
  have hf u : s.label b x (f u) = l u * g := l.apply_symm_apply _
  obtain ⟨φ, hφ⟩ := full x B B f (by
    intro γ u
    obtain ⟨p, hp⟩ := exists_match a γ
    rw [← hp B]
    change (loop p).act B (f u) = f ((loop p).act B u)
    apply (s.label b x).injective
    rw [s.rule, hf, hf]
    unfold l
    rw [s.rule, mul_assoc])
  refine ⟨φ, fun y u => ?_⟩
  let p : ProPath x y := .of (b.refPath _ _)
  let q : Arrow x y := ⟨1, x, .one x, p⟩
  obtain ⟨u, rfl⟩ := (B.tr p).surjective u
  rw [← FinEt.tr_comp]
  change s.label b y (q.act B (u.comp φ)) = s.label b y (q.act B u) * g
  rw [s.rule, s.rule, hφ, hf, ← mul_assoc]
end FrameTag
omit [Finite α] [DecidableEq α] [NumberField k] [CurveComponents] in
private lemma connected_spectrum (A : Cover L) (b : PathBasis (A.Pt ι) α)
    (x : A.Pt ι) : ConnectedSpace (PrimeSpectrum A) := by
  refine { toNonempty := PrimeSpectrum.nonempty_iff_nontrivial.mpr
             x.toRingHom.domain_nontrivial
           toPreconnectedSpace := preconnectedSpace_iff_clopen.mpr (fun S hS => ?_) }
  obtain ⟨e, he, rfl⟩ := PrimeSpectrum.isClopen_iff.mp hS
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (he.map x) with h|h
  · have : e = 0 := A.pt_ext ι fun y => by rw [idempotent_eq_of_joined (b.joined y x) e he, h, map_zero]
    simp [this]
  · have : e = 1 := A.pt_ext ι fun y => by rw [idempotent_eq_of_joined (b.joined y x) e he, h, map_one]
    simp [this]
variable [ProGalois]
lemma frameSheet (A : Cover L) (b : PathBasis (A.Pt ι) α)
    (a : Sol (RingHom.id k) A) :
    Nonempty (A.FrameSheet a α n m) := by
  have := connected_spectrum A b (a.extend ι)
  obtain ⟨B, ⟨s⟩⟩ := exists_frameTag a n m b
  let := Algebra.compHom B (algebraMap L.R A)
  let : IsScalarTower L.R A B := .of_algebraMap_eq fun _ => rfl
  let : IsScalarTower k L.R B := .of_algebraMap_eq fun x =>
    (IsScalarTower.algebraMap_apply k A B x).trans (by
      rw [IsScalarTower.algebraMap_apply k L.R A x]; rfl)
  let D : FinEt k L.R := {
    carrier := B
    etale := .comp _ A _
    finite := .trans A _
  }
  let E := coverOf D
  let π : A →ₐ[L.R] E := IsScalarTower.toAlgHom L.R A B
  refine ⟨{
    E := E
    proj := π
    tag c := s.tag c
    bijective c := s.bijective c
    tag_tr c := fun p => s.tag_tr c p
    tag_conj c d := fun h => s.tag_conj c d h
    split := ?_
  }⟩
  let x := A.res (a.extend ι)
  obtain ⟨T, r, h, d⟩ := closure_exists x E
  refine ⟨T, r, h, d.trans_le ((wreath x A E π (s.tag b) (s.bijective b) ?_).trans ?_)⟩
  · intro g
    obtain ⟨φ, hφ⟩ := s.shift b g
    refine ⟨(φ.restrictScalars L.R : B →ₐ[L.R] B), fun u => ?_⟩
    let u : Sol ι B := u
    let v := u.comp (φ.restrictScalars k)
    have e : B.proj ι v = B.proj ι u := Sol.ext fun a => congrArg _ (φ.commutes a)
    refine ⟨e, ?_⟩
    have aux (y) (hy : B.proj ι v = y) :
        s.tag b v = s.label b y (B.fiberEquiv _ ⟨v, hy⟩) := by
      subst y
      rfl
    exact (aux _ e).trans (hφ _ (B.fiberEquiv _ ⟨u, rfl⟩))
  · rw [pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left card_mat _)
namespace PathTag
variable {a : Sol (RingHom.id k) L.R} {B : FinEt k L.R}
    (s : PathTag a α n m B)
include s
omit [NumberField k] in
lemma regular_at {K : Type} [Field K] [IsAlgClosed K]
    (σ : k →+* K) (τ : K →+* ℂ)
    (b : PathBasis (Sol (τ.comp σ) L.R) α) :
    ((coverOf B).map σ).Regular := by
  let M := L.map σ
  let E : Cover M := (coverOf B).map σ
  let d := (coverOf B).change σ
  let φ := d.line.hom
  let f : C(Sol τ M.R, Sol (τ.comp σ) L.R) :=
    ⟨d.line.isChange.sol τ, (Sol.continuous_iff _).mpr (fun t => Sol.continuous_apply (φ t))⟩
  let x : Sol τ M.R := (d.line.isChange.sol τ).symm (a.extend _)
  let e : F x E ≃ B.Fiber (f x) := d.isChangeR.sol x.toRingHom
  refine regular x E (e.trans (s.label b (f x))) ?_
  intro γ
  obtain ⟨p, h⟩ := perm_as_tr x γ
  refine ⟨b.proLabel (ZMod m) n (p.map f), fun u => ?_⟩
  rw [action, h E.asFinEt, Equiv.trans_apply, Equiv.trans_apply, ← s.tr]
  exact congrArg _ (Sol.ext fun z => (E.asFinEt.tr_natural B f φ (fun _ _ => rfl)
    d.toRingHom d.map_L p u (e u) (fun _ => rfl) z).symm)
omit [NumberField k] in
lemma regular_all (b : PathBasis (Sol ι L.R) α)
    {K : Type} [Field K] [IsAlgClosed K] (σ : k →+* K) :
    ((coverOf B).map σ).Regular := by
  let σ₀ := algebraMap k (AlgebraicClosure k)
  have r : ((coverOf B).map σ₀).Regular := by
    let := ι.toAlgebra
    let τ : AlgebraicClosure k →ₐ[k] ℂ := IsAlgClosed.lift
    exact s.regular_at σ₀ τ.toRingHom
      ((show ι = τ.toRingHom.comp σ₀ from RingHom.ext (fun z => (τ.commutes z).symm)) ▸ b)
  let := σ.toAlgebra
  let τ : AlgebraicClosure k →ₐ[k] K := IsAlgClosed.lift
  have c : σ = τ.toRingHom.comp σ₀ := RingHom.ext (fun z => (τ.commutes z).symm)
  let d : Line.Change τ.toRingHom (L.map σ₀) (L.map σ) := by
    rw [c, ← L.map_map]
    exact Line.change ..
  let f := ((coverOf B).map σ₀).changeTo d
  let g := (f.comp ((coverOf B).change σ₀)).ofEq c.symm
  exact (r.change f).change (.ofEquiv (g.compare ((coverOf B).change σ)))
end PathTag
lemma pathSheet (b : PathBasis (Sol ι L.R) α) (a : Sol (RingHom.id k) L.R) :
    Nonempty (L.PathSheet a α n m) := by
  obtain ⟨B, ⟨s⟩⟩ := exists_pathTag a n m b
  exact ⟨{
    E := coverOf B
    label c := s.label c
    label_tr c := fun p u => s.tr c p u
    label_conj c d := fun h => s.conj c d h
    regular σ := s.regular_all b σ
    split := s.split b
  }⟩
end OAI.NumberTheory.Transcendence.Curves.FiniteLabels
namespace OAI.NumberTheory.Transcendence.Curves
theorem Cover.FrameSheets.assemblyStep [CurveComponents] [ProGalois] :
    Cover.FrameSheets where
  nonempty b a _ _ := FiniteLabels.frameSheet _ b a
theorem Line.PathSheets.assemblyStep [CurveComponents] [ProGalois] :
    Line.PathSheets where
  nonempty b a _ _ := FiniteLabels.pathSheet b a
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.Systems ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Matrix Groups Drive
variable {K L : IntermediateField ℚ ℂ} {S T : Set Nat.Primes}
  {ι : Type} [DecidableEq ι] [Fintype ι] {A : Type} [CommRing A] [Algebra K A] {α : Type}
namespace PathFrame
theorem connected (F : PathFrame K A α) : ConnectedSpace (Sol (algebraMap K ℂ) A) :=
  F.b.connectedOfPt F.xc
theorem exists_frame [SmoothCurve K A] [ConnectedSpace (Sol (algebraMap K ℂ) A)]
    [FreeCurve] [Perfect] (x y : Sol (RingHom.id K) A) :
    ∃ α : Type, Finite α ∧ ∃ F : PathFrame K A α, F.x = x ∧ F.y = y := by
  obtain ⟨α, _, ⟨b⟩⟩ := FreeCurve.exists_basis A (algebraMap K ℂ)
  obtain ⟨ω, hω⟩ := b.exists_isFormBasis
  exact ⟨α, inferInstance, ⟨x, y, b, ω, hω⟩, rfl, rfl⟩
open scoped TensorProduct
open KaehlerDifferential
public def baseChange (F : PathFrame K A α) (h : K ≤ L) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    PathFrame L (L ⊗[K] A) α :=
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  { x := Sol.extendTensor (σ := .id L) (F.x.extend (algebraMap K L))
    y := Sol.extendTensor (σ := .id L) (F.y.extend (algebraMap K L))
    b := F.b.comapHomeo (Sol.tensorHomeomorph (σ := algebraMap L ℂ) (R := K) (A := A))
    ω := _
    basis := F.basis.tensor L }
private theorem point_eq (h : K ≤ L) (x : Sol (RingHom.id K) A) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    let y : Sol (RingHom.id L) (L ⊗[K] A) :=
      Sol.extendTensor (σ := .id L) (x.extend (algebraMap K L))
    Sol.tensorHomeomorph (y.extend (algebraMap L ℂ)) =
      x.extend ((algebraMap L ℂ).comp (algebraMap K L)) := by
  let := (IntermediateField.inclusion h).toRingHom.toAlgebra
  dsimp only
  apply Sol.ext; intro a
  change algebraMap L ℂ (Sol.extendTensor (R := K) (A := A) (σ := .id L)
    (x.extend (algebraMap K L)) (1 ⊗ₜ[K] a)) = _
  rw [Sol.extendTensor_tmul, map_one, one_mul]
  rfl
variable [Finite α] [DecidableEq α] (F : PathFrame K A α)
variable [NumberField K] [SmoothCurve K A]
theorem continuous_gal [ProGalois] (j : ℕ) : Continuous (F.vertex j).gal :=
  F.b.continuous_gal ..
open Series
private theorem vertex_eq [Perfect] [CurveTopo] [ProGalois]
    [NumberField L] [Algebra K L] {B : Type} [CommRing B]
    [Algebra K B] [Algebra L B] [IsScalarTower K L B] [SmoothCurve L B]
    (h : K ≤ L) (G : PathFrame L B α)
    (f : A →ₐ[K] B) (e : Sol (algebraMap L ℂ) B ≃ₜ Sol (algebraMap K ℂ) A)
    (he : ∀ x a, e x a = x (f a))
    (hb : G.b = F.b.comapHomeo e) (hw : G.ω = fun i => omegaMapTo L f (F.ω i))
    (hx : e G.xc = F.xc) (hy : e G.yc = F.yc)
    (j : ℕ) :
    G.vertex j = (F.vertex j).baseChange h := by
  apply Vertex.ext
  · rw [vertex_P, hb, hw, F.b.compGL_comapHomeo F.basis f e he, hx, hy]
    rfl
  · apply MonoidHom.ext; intro τ
    let τ' := Subgroup.inclusion (GK_antitone h) τ
    have hp : G.b.push ZHat j F.b e G.xc G.yc = LinearMap.id := by
      rw [hb, F.b.comapHomeo_push]
    have := G.b.gal_natural j G.x G.y F.b F.x F.y f.toRingHom
      (f := (e : C(_, _))) he hx hy τ τ' rfl
    rw [hp, toMatrix_id, one_mul, mul_one] at this
    exact Units.ext this.symm
theorem vertex_baseChange [Perfect] [CurveTopo] [ProGalois]
    [NumberField L] (h : K ≤ L) (j : ℕ) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    (F.baseChange h).vertex j = (F.vertex j).baseChange h := by
  let := (IntermediateField.inclusion h).toRingHom.toAlgebra
  let G : PathFrame L (L ⊗[K] A) α := F.baseChange h
  let e : Sol (algebraMap L ℂ) (L ⊗[K] A) ≃ₜ Sol (algebraMap K ℂ) A :=
    Sol.tensorHomeomorph
  let f : A →ₐ[K] (L ⊗[K] A) := Algebra.TensorProduct.includeRight
  refine F.vertex_eq h G f e (fun _ _ => rfl) rfl ?_
    (point_eq h F.x) (point_eq h F.y) j
  dsimp only [G, baseChange, f]
variable {B β : Type} [Finite β] [DecidableEq β] [CommRing B] [Algebra K B]
  [SmoothCurve K B] (G : PathFrame K B β)
theorem isHom_push [CurveTopo] [Perfect] [ProGalois]
    (f : B →ₐ[K] A)
    (g : C(Sol (algebraMap K ℂ) A, Sol (algebraMap K ℂ) B))
    (hg : ∀ x b, g x b = x (f b))
    (hx : g F.xc = G.xc) (hy : g F.yc = G.yc)
    (j : ℕ) (S : Set Nat.Primes) :
    (F.sys j S).IsHom (G.sys j S) (toMatrix (F.b.push ℂ j G.b g F.xc F.yc)) := by
  have P {R : Type} [CommRing R] (φ : R →+* ℂ) :
      (toMatrix (F.b.push R j G.b g F.xc F.yc)).map φ =
        toMatrix (F.b.push ℂ j G.b g F.xc F.yc) := by
    rw [toMatrix_map_iff]
    exact F.b.map_push G.b g φ _ _
  constructor
  · exact isRationalPoint_matrix_iff_range.mpr ⟨_, P (algebraMap ℚ ℂ)⟩
  · obtain ⟨D, hD⟩ := F.b.compGL_push (x := F.xc) (y := F.yc) G.b F.basis G.basis j f g hg
      (fun a => ⟨F.x a, rfl⟩) (fun a => ⟨F.y a, rfl⟩)
    rw [hx, hy] at hD
    rw [RSys.dR, sys, sys, Vertex.sys_P, Vertex.sys_P,
      vertex_P, vertex_P, ← hD, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    exact (isRationalPoint_matrix_iff_range.mpr ⟨D, rfl⟩).weaken (nf_le_qbar K)
  · intro i
    let p : Nat.Primes := i.1
    letI : Fact (Nat.Prime p.val) := ⟨p.prop⟩
    let σ := (Arith.Local.stdEmbInt p.val).comp (ZHat.proj p)
    have := congrArg (fun M => M.map σ) (F.b.gal_natural j F.x F.y G.b G.x G.y f.toRingHom
      (f := g) hg hx hy i.2 i.2 rfl)
    rw [Matrix.map_mul, Matrix.map_mul, P] at this
    exact this.symm
end PathFrame
variable {X : RSys qbar (↥S × ↥(GK K)) ι}
variable [NumberField K] [CurveTopo] [Perfect]
theorem PathGenerated.matrixField_le [IteratedComparison] (h : PathGenerated X) :
    matrixField qbar X.P ≤ periodField :=
  RSys.Pred.generate_le (by
    rintro _ _ _ _ ⟨F, j⟩
    rw [matrixField_le_iff]
    exact F.b.compGL_period F.basis j (F.x.algebraic_extend _) (F.y.algebraic_extend _))
    (RSys.tensorClosed_matrixField_le periodField) _ _ _ X h
variable [ProGalois]
theorem PathGenerated.restrict [NumberField L] (p : PathGenerated X)
    (h : K ≤ L) (t : T ⊆ S) :
    PathGenerated (sysRestrict h t X) := by
  refine RSys.Pred.Generate.restrict p le_rfl _ ?_
  rintro _ _ _ _ ⟨F, j⟩
  rw [PathFrame.sys, ← Vertex.baseChange_sys, ← PathFrame.vertex_baseChange]
  let := (IntermediateField.inclusion h).toRingHom.toAlgebra
  exact (F.baseChange h).pathGenerated _ _
theorem PathGenerated.base [NumberField L] (p : PathGenerated X) (h : K ≤ L) :
    PathGenerated (sysBase h X) :=
  p.restrict _ _
section
variable [Shrinking] [FreeCurve]
theorem PathFrame.subquotient_cover [SmoothCurve K A] [Finite α] [DecidableEq α]
    (F : PathFrame K A α) :
    ∃ (D : Line K) (B : Cover D) (β : Type) (_ : Finite β) (_ : DecidableEq β)
      (G : PathFrame K B β), ∀ j S, (F.sys j S).Subquotient (G.sys j S) := by
  classical
  obtain ⟨P, hP⟩ := Shrinking.rational {F.x, F.y}
  have hx : IsUnit (F.x P.s) := (P.ne_zero_of_z (hP _ (by simp))).isUnit
  have hy : IsUnit (F.y P.s) := (P.ne_zero_of_z (hP _ (by simp))).isUnit
  have := (P.connected_iff _).mpr F.connected
  obtain ⟨β, _, G, hGx, hGy⟩ := exists_frame
    (F.x.liftAway P.B P.s hx) (F.y.liftAway P.B P.s hy)
  refine ⟨P.L, P.B, β, inferInstance, inferInstance, G, fun j S => ?_⟩
  refine .of_epi (G.isHom_push F (IsScalarTower.toAlgHom K A P.B)
    (Sol.restrictC A) (fun _ _ => rfl) ?_ ?_ j S) ?_
  · change ((G.x.restrict A).extend (algebraMap K ℂ)) = _
    rw [hGx, Sol.restrict_liftAway]
  · change ((G.y.restrict A).extend (algebraMap K ℂ)) = _
    rw [hGy, Sol.restrict_liftAway]
  · rintro v
    obtain ⟨w, rfl⟩ := Series.coeffEquiv.surjective v
    obtain ⟨u, rfl⟩ := G.b.push_surjective F.b _ G.xc G.yc (P.surjective_path _ _ _) w
    exact ⟨u.coeff, Series.toMatrix_mulVec ..⟩
theorem pathGenerated_le (p : RSys.Pred qbar (↥S × ↥(GK K))) (hp : p.TensorClosed)
    (hcov : ∀ (D : Line K) (B : Cover D) (β : Type) [Finite β] [DecidableEq β]
      (G : PathFrame K B β) j, p (G.sys j S)) :
    PathGenerated ≤ p := by
  apply RSys.Pred.generate_le _ hp
  rintro _ _ _ _ ⟨F, j⟩
  obtain ⟨D, B, β, _, _, G, h⟩ := F.subquotient_cover
  exact hp.subquotient (hcov ..) (h j S)
theorem PathGenerated.exists_vertex (h : PathGenerated X)
    (W : ∀ {n : Type} [DecidableEq n] [Fintype n], Vertex K n → Prop)
    (h0 : ∃ (n : FI) (V : Vertex K n), W V)
    (hs : ∀ {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
      {V : Vertex K n} {U : Vertex K m}, W V → W U → W (V.sum U))
    (hcov : ∀ (D : Line K) (B : Cover D) (β : Type) [Finite β] [DecidableEq β]
      (G : PathFrame K B β) j, W (G.vertex j)) :
    ∃ (n : FI) (V : Vertex K n), W V ∧ X.GeneratedBy (V.sys S) := by
  let I := Σ n : FI, {V : Vertex K n // W V}
  let u (i : I) := (i.2.val.sys S).Principal
  have : Nonempty I := by obtain ⟨n, V, hV⟩ := h0; exact ⟨⟨n, V, hV⟩⟩
  have cl : (⨆ i, u i).TensorClosed := by
    apply RSys.Pred.tensorClosed_iSup_of_directed (fun _ => RSys.tensorClosed_principal _)
    rintro ⟨n, V, hV⟩ ⟨m, U, hU⟩
    use ⟨⟨_⟩, V.sum U, hs hV hU⟩
    change (V.sys S).Principal ≤ ((V.sum U).sys S).Principal ∧
      (U.sys S).Principal ≤ ((V.sum U).sys S).Principal
    rw [Vertex.sum_sys]
    obtain ⟨a, b⟩ := (RSys.sum_generatedBy_iff (V.sys S) (U.sys S) _).mp (.refl _)
    exact ⟨a.principal_le, b.principal_le⟩
  have cov : PathGenerated ≤ ⨆ i, u i := by
    refine pathGenerated_le _ cl ?_
    intro D B β _ _ G j
    rw [RSys.Pred.iSup_iff]
    exact ⟨⟨⟨_⟩, G.vertex j, hcov ..⟩, RSys.GeneratedBy.refl _⟩
  obtain ⟨⟨n, V, hV⟩, e⟩ := (RSys.Pred.iSup_iff _ _).mp (cov _ _ _ X h)
  exact ⟨n, V, hV, e⟩
theorem PathGenerated.exists_ready (h : PathGenerated X)
    (Q : Prop) [CoverReady Q] [Closure] (hK : Dense (K : Set ℂ)) :
    ∃ (n : FI) (V : Vertex K n),
      Continuous V.gal ∧ V.Ready Q ∧ X.GeneratedBy (V.sys S) := by
  simp only [← and_assoc]
  refine h.exists_vertex (fun V => Continuous V.gal ∧ V.Ready Q) ?_ ?_ ?_
  · exact ⟨⟨Empty⟩, Vertex.unit K _, continuous_const, Closure.empty _⟩
  · rintro n m _ _ _ _ _ _ ⟨hV, h⟩ ⟨hU, g⟩
    exact ⟨Vertex.continuous_gal_sum hV hU, h.sum g⟩
  · intro D B β _ _ G j
    exact ⟨G.continuous_gal _, CoverReady.ready hK B G _⟩
end
theorem tensorClosed_potentialPathGenerated :
    RSys.Pred.TensorClosed (PotentialPathGenerated (K := K) (S := S)) where
  unit := PathGenerated.potential .unit
  sum := by
    rintro _ _ _ _ _ _ X Y ⟨L, _, h, p⟩ ⟨L', _, g, q⟩
    exact ⟨L ⊔ L', inferInstance, h.trans le_sup_left,
      (p.base le_sup_left).sum (q.base le_sup_right)⟩
  tens := by
    rintro _ _ _ _ _ _ X Y ⟨L, _, h, p⟩ ⟨L', _, g, q⟩
    exact ⟨L ⊔ L', inferInstance, h.trans le_sup_left,
      (p.base le_sup_left).tens (q.base le_sup_right)⟩
  dual := by
    rintro _ _ _ _ ⟨L, _, h, p⟩
    exact ⟨L, inferInstance, h, p.dual⟩
  subquotient := by
    rintro _ _ _ _ _ _ X Y ⟨L, _, h, p⟩ g
    exact ⟨L, inferInstance, h, p.subquotient (g.restrict le_rfl _)⟩
omit [NumberField K] in
theorem PotentialPathGenerated.restrict [NumberField L] (p : PotentialPathGenerated X)
    (h : K ≤ L) (t : T ⊆ S) :
    PotentialPathGenerated (sysRestrict h t X) := by
  obtain ⟨M, _, g, p⟩ := p
  exact ⟨L ⊔ M, inferInstance, le_sup_left, PathGenerated.restrict p le_sup_right t⟩
theorem PotentialPathGenerated.of_span (h : ∀ W : Submodule ℂ (ι → ℂ), W ≠ ⊤ →
    ∃ (M : IntermediateField ℚ ℂ) (_ : NumberField M) (h : K ≤ M) (n : FI)
      (Y : RSys qbar (↥S × ↥(GK M)) n) (f : Matrix ι n ℂ),
        PathGenerated Y ∧ Y.IsHom (sysBase h X) f ∧ ¬ f.mulVecLin.range ≤ W) :
    PotentialPathGenerated X := by
  suffices hh : ∀ W : Submodule ℂ (ι → ℂ),
      ∀ (M : IntermediateField ℚ ℂ) (_ : NumberField M) (h : K ≤ M) (n : FI)
        (Y : RSys qbar (↥S × ↥(GK M)) n) (f : Matrix ι n ℂ),
        PathGenerated Y → Y.IsHom (sysBase h X) f → f.mulVecLin.range = W →
        PotentialPathGenerated X from
    hh _ K inferInstance le_rfl ⟨_⟩ _ 0 .unit (RSys.isHom_zero ..) rfl
  intro W
  induction W using (show WellFounded (fun a b : Submodule ℂ (ι → ℂ) => b < a) from wellFounded_gt).induction with
  | h W ih =>
    rintro M _ p n Y f hY hf rfl
    by_cases e : f.mulVecLin.range = ⊤
    · exact ⟨M, inferInstance, p, hY.subquotient (.of_epi hf (LinearMap.range_eq_top.mp e))⟩
    obtain ⟨N, _, q, m, Z, g, hZ, hg, hg'⟩ := h _ e
    let a : M ≤ M ⊔ N := le_sup_left
    let b : N ≤ M ⊔ N := le_sup_right
    have hf' : (sysBase a Y).IsHom (sysBase (p.trans a) X) f :=
      hf.restrict le_rfl _
    have hg'' : (sysBase b Z).IsHom (sysBase (p.trans a) X) g :=
      hg.restrict le_rfl _
    refine ih _ ?_ (M ⊔ N) inferInstance (p.trans a) ⟨n ⊕ m⟩
      ((sysBase a Y).sum (sysBase b Z)) (fromCols f g)
      ((hY.base a).sum (hZ.base b)) (hf'.fromCols hg'') rfl
    change f.mulVecLin.range < (fromCols f g).mulVecLin.range
    rw [lt_iff_le_not_ge]
    constructor
    · rintro _ ⟨x, rfl⟩
      exact ⟨Sum.elim x 0, by simp⟩
    · intro e
      refine hg' (le_trans ?_ e)
      rintro _ ⟨x, rfl⟩
      exact ⟨Sum.elim 0 x, by simp⟩
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RSys.ISum ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix MatrixApprox
open Function (Injective Surjective Bijective)
variable {ι : Type} [DecidableEq ι] [Fintype ι] {m n : ι → Type}
variable [∀ i, DecidableEq (m i)] [∀ i, Fintype (m i)]
variable [∀ i, DecidableEq (n i)] [∀ i, Fintype (n i)]
lemma twist_glBlock (σ : GalC) (x : ∀ i, GL (m i) ℂ) :
    twist σ (glBlock x) = glBlock (fun i => twist σ (x i)) :=
  map_glBlock σ.toRingHom x
namespace RSys
variable {K L : IntermediateField ℚ ℂ} {I J : Type*}
variable (X : ∀ i, RSys K I (m i)) (Y : ∀ i, RSys K I (n i))
variable {q : Type} [DecidableEq q] [Fintype q] (Z : RSys K I q)
public def iSum : RSys K I (Σ i, m i) where
  P := glBlock (fun i => (X i).P)
  T j := glBlock (fun i => (X i).T j)
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.iSum_T.{_su0} : ∀ {ι : Type} [inst : DecidableEq.{1} ι] [inst_1 : Fintype.{0} ι] {m : ι → Type} [inst_2 : (i : ι) → DecidableEq.{1} (m i)] [inst_3 : (i : ι) → Fintype.{0} (m i)] {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} (X : (i : ι) → OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I (m i)) (j : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.iSum.{_su0} X) j) (OAI.NumberTheory.Transcendence.Groups.glBlock.{0, 0, 0} fun i => OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} (X i) j) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.iSum_P.{_su0} : ∀ {ι : Type} [inst : DecidableEq.{1} ι] [inst_1 : Fintype.{0} ι] {m : ι → Type} [inst_2 : (i : ι) → DecidableEq.{1} (m i)] [inst_3 : (i : ι) → Fintype.{0} (m i)] {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} (X : (i : ι) → OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I (m i)), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.iSum.{_su0} X)) (OAI.NumberTheory.Transcendence.Groups.glBlock.{0, 0, 0} fun i => OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} (X i)) := by intros; rfl
lemma iSum_jump (σ : GalC) :
    (iSum X).jump σ = glBlock (fun i => (X i).jump σ) := by
  rw [jump, iSum_P, twist_glBlock, ← map_inv, ← map_mul]
  rfl
lemma iSum_gen (j : Gen K I) :
    (iSum X).gen j = glBlock (fun i => (X i).gen j) :=
  match j with
  | .inl _ => rfl
  | .inr σ => iSum_jump X σ.val
lemma restrict_iSum (s : J → I) :
    (iSum X).restrict L s = iSum (fun i => (X i).restrict L s) := rfl
lemma Reads.iSum {X : ∀ i, RSys K I (m i)} {U : ∀ i, RSys L J (m i)} {r : Gen K I → J}
    (h : ∀ i, Reads r (U i) (X i)) :
    Reads r (iSum U) (iSum X) where
  read j := by
    rw [iSum_T, iSum_gen]
    exact congrArg _ (funext fun i => (h i).read j)
lemma isHom_blockIn (i : ι) : (X i).IsHom (iSum X) (blockIn m ℂ i) := by
  refine isHom_iff_gen.mpr ⟨isRationalPoint_basisMap _, fun _ => ?_⟩
  rw [iSum_gen, glBlock_val, blockDiagonal'_blockIn]
lemma isHom_blockOut (i : ι) : (iSum X).IsHom (X i) (blockOut m ℂ i) := by
  refine isHom_iff_gen.mpr ⟨(isRationalPoint_basisMap _).transpose, fun _ => ?_⟩
  rw [iSum_gen, glBlock_val, blockOut_blockDiagonal']
@[simp]
lemma dR_blockIn (i : ι) : (X i).dR (iSum X) (blockIn m ℂ i) = blockIn m ℂ i := by
  rw [dR_eq_iff, iSum_P, glBlock_val, blockDiagonal'_blockIn]
@[simp]
lemma dR_blockOut (i : ι) : (iSum X).dR (X i) (blockOut m ℂ i) = blockOut m ℂ i := by
  rw [dR_eq_iff, iSum_P, glBlock_val, blockOut_blockDiagonal']
lemma dR_mul_blockIn (f : Matrix q (Σ i, m i) ℂ) (i : ι) :
    (iSum X).dR Z f * blockIn m ℂ i = (X i).dR Z (f * blockIn m ℂ i) := by
  rw [dR_mul _ (iSum X), dR_blockIn]
lemma blockOut_mul_dR (f : Matrix (Σ i, m i) q ℂ) (i : ι) :
    blockOut m ℂ i * Z.dR (iSum X) f = Z.dR (X i) (blockOut m ℂ i * f) := by
  rw [dR_mul _ (iSum X), dR_blockOut]
lemma dR_blockRows (f : ∀ i, Matrix (m i) q ℂ) :
    Z.dR (iSum X) (blockRows f) = blockRows (fun i => Z.dR (X i) (f i)) :=
  blockOut_ext fun i => by rw [blockOut_mul_dR, blockOut_blockRows, blockOut_blockRows]
lemma dR_blockCols (f : ∀ i, Matrix q (m i) ℂ) :
    (iSum X).dR Z (blockCols f) = blockCols (fun i => (X i).dR Z (f i)) :=
  blockIn_ext fun i => by rw [dR_mul_blockIn, blockCols_blockIn, blockCols_blockIn]
lemma dR_blockDiagonal' (f : ∀ i, Matrix (n i) (m i) ℂ) :
    (iSum X).dR (iSum Y) (blockDiagonal' f) =
      blockDiagonal' (fun i => (X i).dR (Y i) (f i)) :=
  blockIn_ext fun i => by
    rw [dR_mul_blockIn, blockDiagonal'_blockIn, blockDiagonal'_blockIn,
      dR_mul _ (Y i), dR_blockIn]
variable {X Y Z}
lemma isHom_from_iSum_iff {f : Matrix q (Σ i, m i) ℂ} :
    (iSum X).IsHom Z f ↔ ∀ i, (X i).IsHom Z (f * blockIn m ℂ i) := by
  refine ⟨fun h i => h.comp (isHom_blockIn X i), fun h => ?_⟩
  rw [← sum_mul_blockOut f]
  exact .finsetSum fun i _ => (h i).comp (isHom_blockOut X i)
lemma isHom_to_iSum_iff {f : Matrix (Σ i, m i) q ℂ} :
    Z.IsHom (iSum X) f ↔ ∀ i, Z.IsHom (X i) (blockOut m ℂ i * f) := by
  refine ⟨fun h i => (isHom_blockOut X i).comp h, fun h => ?_⟩
  rw [← sum_blockIn_mul f]
  exact .finsetSum fun i _ => (isHom_blockIn X i).comp (h i)
lemma isHom_blockRows_iff {f : ∀ i, Matrix (m i) q ℂ} :
    Z.IsHom (iSum X) (blockRows f) ↔ ∀ i, Z.IsHom (X i) (f i) := by
  simp only [isHom_to_iSum_iff, blockOut_blockRows]
lemma isHom_blockCols_iff {f : ∀ i, Matrix q (m i) ℂ} :
    (iSum X).IsHom Z (blockCols f) ↔ ∀ i, (X i).IsHom Z (f i) := by
  simp only [isHom_from_iSum_iff, blockCols_blockIn]
lemma IsHom.iSum {f : ∀ i, Matrix (n i) (m i) ℂ}
    (h : ∀ i, (X i).IsHom (Y i) (f i)) :
    (iSum X).IsHom (iSum Y) (blockDiagonal' f) := by
  refine isHom_from_iSum_iff.mpr fun i => ?_
  rw [blockDiagonal'_blockIn]
  exact (isHom_blockIn Y i).comp (h i)
lemma Isomorphic.iSum (h : ∀ i, (X i).Isomorphic (Y i)) :
    (iSum X).Isomorphic (iSum Y) := by
  choose f hf hfb using h
  exact (IsHom.iSum hf).isomorphic (mbij_blockDiagonal' hfb)
lemma Subquotient.iSum (h : ∀ i, (X i).Subquotient (Y i)) :
    (iSum X).Subquotient (iSum Y) := by
  choose _ _ _ _ hi hi' hp hp' using h
  exact .of_mono_epi (.iSum hi) (minj_blockDiagonal' hi') (.iSum hp) (msurj_blockDiagonal' hp')
variable (X)
lemma subquotient_iSum (i : ι) :
    (X i).Subquotient (iSum X) :=
  .of_mono (isHom_blockIn X i) (minj_blockIn _ _ _)
lemma generatedBy_iSum (i : ι) :
    (X i).GeneratedBy (iSum X) :=
  (subquotient_iSum X i).generatedBy
lemma iSum_split (i : ι) :
    (iSum X).reindex (blockSplit m i) =
      (X i).sum (iSum (fun j : {j // j ≠ i} => X j)) :=
  RSys.ext (glBlock_split _ _) (funext fun _ => glBlock_split _ _)
variable {P : Pred K I} {X}
lemma Pred.iSum_of_sum
    (empty : ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a] [IsEmpty a]
      (A : RSys K I a), P A)
    (sum : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄, P A → P B → P (A.sum B))
    (reindex : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ (e : a ≃ b), P A → P (A.reindex e))
    (h : ∀ i, P (X i)) : P (iSum X) := by
  induction hk : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | h k ih =>
    cases isEmpty_or_nonempty ι with
    | inl _ => exact empty _
    | inr ne =>
      obtain ⟨i⟩ := ne
      rw [← reindex_reindex_symm (iSum X) (blockSplit m i)]
      apply reindex
      rw [iSum_split]
      refine sum (h i) (ih _ ?_ (fun j => h j) rfl)
      rw [← hk]
      exact Fintype.card_subtype_lt (x := i) (not_not.mpr rfl)
lemma Subquotient.of_isEmpty [IsEmpty q] (Z : RSys K I q)
    {p : Type} [DecidableEq p] [Fintype p] (W : RSys K I p) :
    Z.Subquotient W :=
  .of_mono (Z.isHom_zero W) (fun _ _ _ => Subsingleton.elim _ _)
lemma Pred.TensorClosed.empty [IsEmpty q] (h : P.TensorClosed) (Z : RSys K I q) : P Z :=
  h.subquotient h.unit (.of_isEmpty _ _)
lemma Pred.TensorClosed.iSum (h : P.TensorClosed) (hX : ∀ i, P (X i)) :
    P (iSum X) :=
  Pred.iSum_of_sum (fun _ _ _ _ => h.empty) h.sum
    (fun _ _ _ _ _ _ _ e ha => h.reindex ha e) hX
lemma Pred.TensorClosed.iSum_iff (h : P.TensorClosed) :
    P (RSys.iSum X) ↔ ∀ i, P (X i) :=
  ⟨fun hX i => h.subquotient hX (subquotient_iSum X i), h.iSum⟩
lemma GeneratedBy.iSum (h : ∀ i, (X i).GeneratedBy Z) :
    (iSum X).GeneratedBy Z :=
  Z.tensorClosed_principal.iSum h
lemma iSum_generatedBy_iff :
    (iSum X).GeneratedBy Z ↔ ∀ i, (X i).GeneratedBy Z :=
  Z.tensorClosed_principal.iSum_iff
lemma principal_iSum (X : ∀ i, RSys K I (m i)) :
    (iSum X).Principal = Pred.Generate (⨆ i, (X i).Principal) :=
  le_antisymm ((Pred.tensorClosed_generate _).principal_le
      ((Pred.tensorClosed_generate _).iSum
        (fun i => .of ((Pred.iSup_iff _ _).mpr ⟨i, (X i).principal_self⟩))))
    (Pred.generate_le (iSup_le fun i => (generatedBy_iSum X i).principal_le)
      (tensorClosed_principal _))
variable (K I m) in
lemma iSum_trivialSys :
    iSum (fun i => trivialSys K I (m i)) = trivialSys K I (Σ i, m i) :=
  RSys.ext (map_one glBlock) (funext fun _ => map_one glBlock)
lemma Pred.TensorClosed.trivialSys (h : P.TensorClosed)
    (q : Type) [DecidableEq q] [Fintype q] :
    P (trivialSys K I q) := by
  let e : (Σ _ : q, Unit) ≃ q := (Equiv.sigmaEquivProd _ _).trans (Equiv.prodPUnit _)
  rw [← reindex_trivialSys e, ← iSum_trivialSys]
  exact h.reindex (h.iSum (fun _ => h.unit)) e
lemma GeneratedBy.trivialSys (Z : RSys K I q)
    (p : Type) [DecidableEq p] [Fintype p] :
    (trivialSys K I p).GeneratedBy Z :=
  Z.tensorClosed_principal.trivialSys p
lemma generate_principals_iff {α : Type*} {d : α → Type}
    [∀ i, DecidableEq (d i)] [∀ i, Fintype (d i)] (A : ∀ i, RSys K I (d i)) :
    Pred.Generate (⨆ i, (A i).Principal) Z ↔
      ∃ (t : FI) (f : t → α), Z.GeneratedBy (iSum fun i => A (f i)) := by
  constructor
  · intro h
    let R := Σ t : FI, t → α
    have : Nonempty R := ⟨.of Empty, Empty.elim⟩
    let p : R → Pred K I := fun x => (iSum fun i => A (x.2 i)).Principal
    have hd : Directed (· ≤ ·) p := by
      intro x y
      let B := fun i => A (Sum.elim x.2 y.2 i)
      exact ⟨⟨.of _, Sum.elim x.2 y.2⟩,
        principal_le_principal.mpr (.iSum (fun i => generatedBy_iSum B (.inl i))),
        principal_le_principal.mpr (.iSum (fun i => generatedBy_iSum B (.inr i)))⟩
    have le0 : (⨆ i, (A i).Principal) ≤ ⨆ x, p x :=
      iSup_le fun i => le_iSup_of_le ⟨.of Unit, fun _ => i⟩
        (generatedBy_iSum (fun _ : Unit => A i) ()).principal_le
    obtain ⟨x, hx⟩ := (Pred.iSup_iff _ p).mp
      (Pred.apply_le (Pred.generate_le le0
        (Pred.tensorClosed_iSup_of_directed (fun _ => tensorClosed_principal _) hd)) h)
    exact ⟨x.1, x.2, hx⟩
  · rintro ⟨t, f, h⟩
    exact (Pred.tensorClosed_generate _).generatedBy
      ((Pred.tensorClosed_generate _).iSum
        (fun i => .of ((Pred.iSup_iff _ _).mpr ⟨f i, principal_self _⟩))) h
lemma Pred.generate_iff_iSum :
    P.Generate Z ↔
      ∃ (t : FI) (d : t → FI) (B : ∀ i, RSys K I (d i)), (∀ i, P (B i)) ∧
        Z.GeneratedBy (iSum B) := by
  constructor
  · intro h
    let α := Σ a : FI, {A : RSys K I a // P A}
    let A := fun i : α => i.2.val
    have le0 : P ≤ (⨆ i, (A i).Principal) :=
      fun _ _ _ Y hy => (Pred.iSup_iff _ _).mpr ⟨⟨.of _, Y, hy⟩, Y.principal_self⟩
    obtain ⟨t, f, hf⟩ := (generate_principals_iff A).mp (apply_le (generate_mono le0) h)
    exact ⟨t, fun i => (f i).1, fun i => A (f i), fun i => (f i).2.property, hf⟩
  · rintro ⟨t, d, B, hB, h⟩
    exact P.tensorClosed_generate.generatedBy
      (P.tensorClosed_generate.iSum (fun i => .of (hB i))) h
end RSys
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Lift.Sense ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix
open scoped Kronecker
variable (P : Config)
open Fintype
public abbrev Nodes := P.B.W → P.Zn
public def char (a : P.Znˣ) (x : P.Nodes) : AddChar P.Nodes ℂ where
  toFun y := ZMod.stdAddChar (a.val * (x ⬝ᵥ y))
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by simp [dotProduct_add, mul_add, AddChar.map_add_eq_mul]
lemma char_injective (a : P.Znˣ) : Function.Injective (P.char a) := by
  intro x y h
  ext i
  have hx : P.char a x (Pi.single i 1) = P.char a y (Pi.single i 1) := h ▸ rfl
  change ZMod.stdAddChar _ = ZMod.stdAddChar _ at hx
  simpa using a.mul_right_inj.mp (ZMod.injective_stdAddChar hx)
public def charEquiv (a : P.Znˣ) : P.Nodes ≃ AddChar P.Nodes ℂ :=
  .ofBijective _ ((bijective_iff_injective_and_card _).mpr
    ⟨P.char_injective a, (dft P.Nodes).card.symm⟩)
public def fourier (a : P.Znˣ) : Coord P.B.Label P.B.Label ℂ :=
  ((dft P.Nodes).kronecker (.refl ℂ P.Pad)).reindex
    (.prodCongr (P.charEquiv a).symm (.refl _)) (.refl _)
lemma fourier_small (a : P.Znˣ) : (P.fourier a).Small 0 := by
  apply Coord.Small.reindex
  simpa using (dft_small P.Nodes).kronecker (Coord.refl_small (m := P.Pad))
public def shiftLabel (u : P.Nodes) : Equiv.Perm P.B.Label :=
  .prodCongr (Equiv.addRight u) (.refl _)
lemma fourier_change (a : P.Znˣ) (u : P.Nodes) (w : P.Pad → ℂ) :
    (P.fourier a).change (P.fourier a)
        (basisMap ℂ (P.shiftLabel u) * diagonal (fun x => w x.2)) =
      diagonal (fun x => ZMod.stdAddChar (a.val * (x.1 ⬝ᵥ u)) * w x.2) := by
  classical
  rw [fourier, ← reindex_refl_refl (_ * _), Coord.reindex_change]
  rw [show (P.shiftLabel u : P.B.Label → _) = fun x => (x.1 + u,x.2) from rfl]
  rw [dft_change_idle_weight]
  ext x y
  simp only [reindex_apply, submatrix_apply, diagonal_apply, EmbeddingLike.apply_eq_iff_eq]
  rfl
public def node (E : P.B.W → ℂ) (x : P.Nodes) : ℂ := E ⬝ᵥ fun i => (x i).val
public abbrev Sep (E : P.B.W → ℂ) := Function.Injective (P.node E)
variable {E : P.B.W → ℂ} (hE : P.Sep E)
public def disk (hE : P.Sep E) : Grid.Disk P.pages P.Pad P.B.Label where
  tag := Prod.snd
  val x := P.node E x.1
  card t := by
    let e : {x : P.B.Label // x.2 = t} ≃ P.Nodes :=
      ⟨fun x => x.1.1, fun x => ⟨(x,t),rfl⟩, fun x => by simp [← x.2], fun _ => rfl⟩
    rw [card_congr e, card_fun, ZMod.card, pages]
  separates h e := Prod.ext (hE e) h
public def wave (hE : P.Sep E) (a : P.Znˣ) : Coord P.L.Line P.B.Label ℂ :=
  (P.disk hE).coord.comp (P.fourier a).symm
lemma wave_small {h : ℝ} (ht : Grid.Tame h (P.node E)) (a : P.Znˣ) :
    (P.wave hE a).Small (P.pages * (2 * h + 1) + Real.log (card P.B.Label)) := by
  rw [wave, ← add_zero (_ * _)]
  refine ((P.disk hE).small (fun t => ?_)).comp (P.fourier_small a).symm
  refine ⟨ht.nonneg, fun x => ht.norm_le _, fun x y hxy => ht.sep _ _ (fun he => hxy ?_)⟩
  exact Subtype.ext (Prod.ext he (x.2.trans y.2.symm))
public abbrev Short (o : P.B.W → ℤ) :=
  ∀ i, 3 * |(o i : ℝ)| ≤ P.dust * P.B.n
lemma wave_decode (a : P.Znˣ) (o : P.B.W → ℤ) (ho : P.Short o) (w : P.Pad → ℂ) :
    RankErr (card P.B.W * P.dust)
      ((P.wave hE a).symm.change (P.wave hE a).symm
        (Grid.shift P.pages (E ⬝ᵥ (Int.castRingHom ℂ ∘ o)) ⊗ₖ diagonal w))
      (diagonal (fun x => ZMod.stdAddChar (a.val * (x.1 ⬝ᵥ (Int.castRingHom P.Zn ∘ o))) * w x.2)) := by
  classical
  rw [← P.fourier_change, wave, Coord.comp_symm_eq, Coord.comp_change, Coord.symm_symm]
  apply RankErr.change
  let move := P.shiftLabel ((Int.castRingHom P.Zn ∘ o))
  let good (x : P.B.Label) :=
    P.node E (move x).1 = P.node E x.1 + E ⬝ᵥ (Int.castRingHom ℂ ∘ o)
  rw [← Matrix.one_mul (diagonal w), ← basisMap_id]
  refine (P.disk hE).rankErr_weight _ id w move good (fun _ _ => rfl) (fun _ h => h) ?_
  refine Carry.many_full move Prod.fst (fun _ => o) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ => ho) (fun x hx => ?_)
  unfold good
  rw [node, node, ← dotProduct_add]
  refine congrArg _ (funext fun i => ?_)
  simp only [Pi.add_apply, Function.comp_apply, Int.coe_castRingHom]
  exact_mod_cast hx i
variable (m : P.Mode) (i : P.B.Island) (k : P.B.Slot)
public def echo (u : P.B.I i → ℤ) (v : P.V → ℤ) (r : P.B.I i → P.Zn) :=
  ZMod.stdAddChar ((P.freq m).val * (r ⬝ᵥ (Int.castRingHom P.Zn ∘ (P.arg i u v))))
lemma sense_cell (u v) (h : P.Short (P.offset i k u v)) :
    RankErr (card P.B.W * P.dust)
      ((P.wave hE (P.freq m)).symm.change (P.wave hE (P.freq m)).symm
        ((P.sys E m.σ).step (P.select i k u *ᵥ v)))
      (diagonal (fun x => P.echo m i u v (P.B.probe m.pad i k x))) := by
  let w (t : P.Pad) := P.echo m i u v (m.pad i t)
  have padshift :
      P.padC (P.cyc m.σ)
        ((P.twist m.σ).val *ᵥ (Int.castRingHom P.Zn ∘ (P.select i k u *ᵥ v))) = diagonal w := by
    rw [padC]
    simp_rw [P.pad_select i k u v m, ← mul_assoc]
    rfl
  have eq (x : P.B.Label) :
      P.echo m i u v (P.B.probe m.pad i k x) =
        ZMod.stdAddChar ((P.freq m).val * (x.1 ⬝ᵥ (Int.castRingHom P.Zn ∘ (P.offset i k u v)))) * w x.2 := by
    rw [echo, Board.probe, add_dotProduct, mul_add, AddChar.map_add_eq_mul,
      offset, cast_mulVec, dotProduct_mulVec]
    rfl
  have hs :
      (P.sys E m.σ).step (P.select i k u *ᵥ v) =
        Grid.shift P.pages (E ⬝ᵥ (Int.castRingHom ℂ ∘ (P.offset i k u v))) ⊗ₖ diagonal w := by
    rw [← padshift, ← link_select]
    rfl
  rw [hs]
  simp_rw [eq]
  exact P.wave_decode hE _ _ h w
public def fee := P.L.book.waste + card P.L.Cell * (card P.B.W * P.dust)
lemma fee_nonneg : 0 ≤ P.fee := by
  have := P.L.book.waste_nonneg
  have := P.dust_pos
  unfold fee; positivity
public abbrev Hits (u : P.B.Row → P.B.I i → ℤ) (y : P.L.YDir ℤ) :=
  ∀ a c, P.Short (P.offset i k (u a) (y.col c))
public def response (u : P.B.Row → P.B.I i → ℤ) (y : P.L.YDir ℤ) (r : P.B.Reads i) :=
  ∏ c : P.L.Cell, P.echo m i (u c.2) (y.col c.1) (r c.swap)
set_option synthInstance.maxSize 1024 in
public def diagResponse (u : P.B.Row → P.B.I i → ℤ) (y : P.L.YDir ℤ) :
    Matrix P.Model P.Model ℂ :=
  diagonal fun z => P.response m i u y (P.B.reads m.pad i k (z.2 ∘ Prod.swap))
public def sonde (hE : P.Sep E) (m : P.Mode) :=
  P.L.grid (P.wave hE (P.freq m))
lemma sense (u y) (h : P.Hits i k u y) :
    RankErr P.fee
      ((P.sonde hE m).symm.change (P.sonde hE m).symm ((P.sys E m.σ).ZB (P.x i k u * y)))
      (P.diagResponse m i k u y) := by
  have hc (c : P.L.Cell) := P.sense_cell hE m i k (u c.2) (y.col c.1) (h _ _)
  have hh := (P.sys E m.σ).decode_ZB _ (P.x i k u * y) _ hc
  rw [onCells_diagonal] at hh
  exact hh
end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Braid.Obstruction ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid
open Shape Tensor Tensor.Dual Filter
public def L (D : ℝ) := D ^ (0.0001 : ℝ)
public def precision (D : ℝ) := D ^ (0.1 : ℝ)
public def θ (s : ℕ) := ((s : ℝ)^20)⁻¹
public def B (D : ℝ) := (L D)^2
public def H (s : ℕ) (D : ℝ) := (s : ℝ)^101 * D
public def Q (s : ℕ) (D : ℝ) := (s : ℝ)^300 * D
public structure Scales (s : ℕ) (D : ℝ) : Prop where
  big : 10^10 ≤ (s : ℝ)
  lo : 1 ≤ D
  wide : (s : ℝ) ≤ L D
theorem eventually_scales :
    ∀ᶠ s : ℕ in atTop, ∀ᶠ D : ℝ in atTop, Scales s D := by
  filter_upwards [eventually_ge_atTop (10^10)] with s hs
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.0001)).eventually
      (eventually_ge_atTop (s : ℝ))] with D lo w
  exact ⟨by exact_mod_cast hs, lo, w⟩
variable {s : ℕ} {D : ℝ} (h : Scales s D)
include h
namespace Scales
theorem one_le : 1 ≤ (s : ℝ) := by linarith only [h.big]
theorem pos : 0 < (s : ℝ) := zero_lt_one.trans_le h.one_le
theorem Dpos : 0 < D := zero_lt_one.trans_le h.lo
theorem Lone : 1 ≤ L D := h.one_le.trans h.wide
theorem Lpos : 0 < L D := h.pos.trans_le h.wide
theorem precision_le : precision D ≤ D :=
  (Real.rpow_le_rpow_of_exponent_le h.lo (by norm_num : (0.1:ℝ) ≤ 1)).trans_eq
    (Real.rpow_one D)
theorem L_le : L D ≤ D :=
  (Real.rpow_le_rpow_of_exponent_le h.lo (by norm_num : (0.0001:ℝ) ≤ 1)).trans_eq
    (Real.rpow_one D)
theorem precision_pos : 0 < precision D := Real.rpow_pos_of_pos h.Dpos _
theorem B_big : 10000 ≤ B D :=
  le_trans (by linarith only [h.big, h.wide]) (le_self_pow₀ h.Lone (by decide))
theorem B_room : 23 * L D ≤ Real.log 2 * B D := by
  have hl : 46 ≤ L D := by linarith only [h.big, h.wide]
  rw [B]
  linarith only [mul_le_mul_of_nonneg_right hl h.Lpos.le,
    mul_le_mul_of_nonneg_right half_le_log (sq_nonneg (L D))]
theorem discount_pos : 0 < discount s := zpow_pos h.pos _
theorem discount_le : discount s ≤ 1 :=
  (zpow_le_zpow_right₀ h.one_le (by decide : (-8:ℤ) ≤ 0)).trans_eq (zpow_zero _)
theorem θpos : 0 < θ s := inv_pos.mpr (pow_pos h.pos _)
theorem θle : θ s ≤ 1/4 := by
  rw [θ, ← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  exact le_trans (by linarith only [h.big]) (le_self_pow₀ h.one_le (by decide))
theorem rate : 10^4 * √(θ s) * 10000 ≤ discount s := by
  have hs := h.pos
  rw [θ, Real.sqrt_inv, show (20:ℕ) = 10*2 from rfl, pow_mul,
    Real.sqrt_sq (by positivity), discount, zpow_neg, zpow_ofNat]
  field_simp
  have hsq : (s : ℝ) ≤ (s : ℝ)^2 := le_self_pow₀ h.one_le (by decide)
  linarith only [hsq, h.big]
theorem ref_room :
    10^10 * B D * B D / discount s ≤ precision D * θ s := by
  have hl := h.Lpos
  have hs := h.pos
  rw [θ, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hs _),
    discount, zpow_neg, zpow_ofNat, div_inv_eq_mul, B]
  calc
    _ ≤ L D * (L D)^2 * (L D)^2 * (L D)^8 * (L D)^20 := by
        gcongr
        · exact h.big.trans h.wide
        · exact h.wide
        · exact h.wide
    _ = (L D)^33 := by ring
    _ ≤ _ := by
      rw [L, precision, ← Real.rpow_mul_natCast h.Dpos.le]
      exact Real.rpow_le_rpow_of_exponent_le h.lo (by norm_num)
theorem H_lower : D ≤ H s D :=
  le_mul_of_one_le_left h.Dpos.le (one_le_pow₀ h.one_le)
theorem Hpos : 0 < H s D := h.Dpos.trans_le h.H_lower
theorem Qpos : 0 < Q s D := mul_pos (pow_pos h.pos _) h.Dpos
theorem save_room :
    10^10 * B D * B D / discount s + 10^4 * H s D ≤ (1/s) * Q s D * θ s := by
  have c := h.ref_room.trans ((mul_le_of_le_one_right h.precision_pos.le
    (h.θle.trans (by norm_num))).trans (h.precision_le.trans h.H_lower))
  have hs := h.pos
  calc
    _ ≤ (1 + 10^4) * H s D := by rw [add_mul, one_mul]; gcongr
    _ ≤ (s : ℝ) * H s D := mul_le_mul_of_nonneg_right (by linarith only [h.big]) h.Hpos.le
    _ = (s : ℝ)^102 * D := by rw [H]; ring
    _ ≤ (s : ℝ)^279 * D :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one_le (by decide)) h.Dpos.le
    _ = _ := by rw [Q, θ]; field_simp
theorem height {l : ℝ} (hl : l ≤ L D) :
    Real.log 2 + 3*l + 2 * ((s : ℝ)^100 * D) ≤ H s D := by
  have b : D ≤ (s : ℝ)^100 * D :=
    le_mul_of_one_le_left h.Dpos.le (one_le_pow₀ h.one_le)
  have k : (6:ℝ) ≤ s := by linarith only [h.big]
  rw [H]
  linarith only [b, mul_le_mul_of_nonneg_right k (h.Dpos.le.trans b),
    log_le_one, hl.trans h.L_le, h.lo]
theorem save_precision {l : ℝ} (hl : l ≤ L D) :
    - ((s : ℝ)^2000000 * D) + (s : ℝ)^200 * D + 3*l + 2 ≤ Real.log 2 * -Q s D := by
  have a : D ≤ Q s D :=
    le_mul_of_one_le_left h.Dpos.le (one_le_pow₀ h.one_le)
  have b : (s : ℝ)^200 * D ≤ Q s D :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one_le (by decide)) h.Dpos.le
  have k : 7 * Q s D ≤ (s : ℝ)^2000000 * D := calc
    _ ≤ (s : ℝ) * Q s D := mul_le_mul_of_nonneg_right (by linarith only [h.big]) h.Qpos.le
    _ = (s : ℝ)^301 * D := by rw [Q]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one_le (by decide)) h.Dpos.le
  linarith only [a, b, k, hl.trans h.L_le, h.lo, mul_le_mul_of_nonneg_right log_le_one h.Qpos.le]
theorem ref_precision :
    Real.exp (-(D ^ (0.1 : ℝ))) ≤ (2 : ℝ) ^ (-precision D) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), mul_neg, Real.exp_le_exp, neg_le_neg_iff]
  exact mul_le_of_le_one_left h.precision_pos.le log_le_one
end Scales
variable {P : Shape} {g : Scene} {n : ℕ} (R : P.Regime g s n)
include R
omit h in
theorem cut_room :
    2 * ((s : ℝ)^(-1000000 : ℤ) * Nat.card P.Msg) +
      2 * ((s : ℝ)^(-2000000 : ℤ) * Nat.card P.Msg) ≤ P.cut s := by
  rw [cut, ← mul_assoc, ← mul_assoc, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [R.absorb (c := 4) (by norm_num) (by decide : (-1000000:ℤ) < -50000),
    R.absorb (c := 4) (by norm_num) (by decide : (-2000000:ℤ) < -50000)]
variable (small : logCard P.Msg ≤ L D)
include small
theorem format_room : (Nat.card P.Panel : ℝ) ≤ (2:ℝ) ^ B D := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  exact logCard_le_iff_le_exp.mp
    (R.panel_bound.trans ((mul_le_mul_of_nonneg_left small (by norm_num)).trans h.B_room))
theorem cost_room (T : P.Panel → ℂ) :
    TP (P.layout g) T (P.benchmark g + B D) := by
  refine (R.expensive T).tp.mono ?_
  rw [benchmark, add_div, add_le_add_iff_left, div_le_iff₀ (by positivity)]
  linarith only [P.N_le_msg, small, h.B_room, h.Lone]
omit h R small
theorem NoBraid.assemblyStep [Transfer] : NoBraid := by
  filter_upwards [eventually_scales] with s hs
  filter_upwards [hs] with D h
  intro n _ P valid S _ _ dim small A C ha hc reach save
  obtain ⟨g, R⟩ := P.exists_regime valid (by linarith only [h.big])
  have msg : logCard P.Msg ≤ L D := by
    rw [show logCard P.Msg = logCard S by rw [logCard, logCard, dim]]
    exact small
  have hD := h.Dpos
  obtain ⟨U, hU, near⟩ := R.sample_witness (B := B D) (H := H s D) (Q := Q s D)
    A C dim ha hc reach save
    (le_trans (neg_nonpos.mpr (mul_nonneg (pow_nonneg h.pos.le _) hD.le))
      (mul_nonneg (pow_nonneg h.pos.le _) hD.le))
    (mul_nonneg (zpow_nonneg h.pos.le _) (Nat.cast_nonneg _))
    (by rw [dim]; exact cut_room R)
    (by linarith only [h.B_big])
    (by linarith only [h.B_room, msg, log_le_one, h.Lone])
    (h.height small) (h.save_precision small)
  exact Transfer.obstruction (P.isTarget g) R.width
    (by linarith only [h.B_big]) (format_room h R msg)
    h.discount_pos h.discount_le (by norm_num) h.B_big (cost_room h R msg)
    h.θpos h.θle h.rate h.Hpos.le (by positivity) h.Qpos.le h.precision_pos.le
    h.save_room h.ref_room hU (fun z => (near z).trans h.ref_precision)
end OAI.NumberTheory.Transcendence.Exponential.Braid
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arc.Scene ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arc
open Matrix MatrixApprox Curves Kernel Continuation Groups
open Real (exp log)
open scoped Classical Kronecker MvPolynomialNorm
variable {ι J : Type} [DecidableEq ι] [Fintype ι]
variable {gr : ι → ℕ} {C H : ℝ}
lemma analytic_entries {f : ℂ → GL ι ℂ} {x : ℂ}
    (hf : ∀ i j, AnalyticAt ℂ (fun z => (f z).val i j) x)
    (v) : AnalyticAt ℂ (fun z => glEntries (f z) v) x := by
  rcases v with ⟨_|_,i,j⟩
  · exact hf i j
  · exact analyticAt_GL_inv f hf i j
lemma analytic_run {f : ℂ → GL ι ℂ} {x : ℂ}
    (hf : ∀ i j, AnalyticAt ℂ (fun z => (f z).val i j) x)
    (p : Poly ι J) (i j) :
    AnalyticAt ℂ (fun z => run p (f z) i j) x := by
  simp_rw [run_apply]
  exact .aeval_mvPolynomial (analytic_entries hf) _
lemma taylorSeries_run {f : ℂ → GL ι ℂ} {x : ℂ}
    (hf : ∀ i j, AnalyticAt ℂ (fun z => (f z).val i j) x)
    {F : GL ι (PowerSeries ℂ)}
    (he : ∀ v, taylorSeries x (fun z => glEntries (f z) v) = glEntries F v)
    (p : Poly ι J) (i j) :
    taylorSeries x (fun z => run p (f z) i j) = run p F i j := by
  simp_rw [run_apply]
  rw [taylorSeries_aeval_mvPolynomial (analytic_entries hf), funext he]
variable {d : ℕ} [Fintype J] [DecidableEq J] {p : Poly ι J}
lemma Test.small_run (hp : Test gr d p)
    {g : GL ι ℂ} {u : ℝ} (hu : 0 ≤ u) (hg : MatSmall u g.val) (hg' : MatSmall u g⁻¹.val) :
    MatSmall (d + d * u) (run p g) := by
  have he : ∀ v, ‖glEntries g v‖ ≤ exp u := by
    rintro ⟨_|_,i,j⟩
    · exact hg i j
    · exact hg' i j
  have hb := Real.one_le_exp hu
  intro i j
  rw [run_apply, MvPolynomial.aeval_def, Real.exp_add, Real.exp_nat_mul]
  refine (MvPolynomial.norm_eval₂Hom_le_pow ?_ hb he _).trans
    (mul_le_mul (hp.norm i j) (pow_le_pow_right₀ hb (hp.degree i j))
      (by positivity) (Real.exp_pos _).le)
  intro a; simp [Int.norm_eq_abs]
namespace Terrain
variable {A : Finset ℂ} {S : Type} [Fintype S] {T : Terrain ι S A}
variable {x y : U A}
public def test (T : Terrain ι S A) (p : Poly ι J) : Wreath T.F S J where
  chart := T.chart
  act := T.act
  block q i := run p (T.tr q i)
namespace Moderate
variable (h : T.Moderate gr C H)
include h
lemma tr_inv (q : πpath x y) (i) :
    T.tr q.symm (T.act q i) = (T.tr q i)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← h.trans_tr, Path.Homotopic.Quotient.trans_symm, h.refl_tr]
lemma analytic_inv (x u i j) :
    AnalyticAt ℂ (fun z => (T.localMat x u z)⁻¹.val i j) (x : ℂ) :=
  analyticAt_GL_inv _ (h.analytic x u) i j
lemma test_sound (hp : Test gr d p) : (T.test p).Sound where
  refl := h.refl
  trans := h.trans
  refl_block x i := by simp [test, h.refl_tr, hp.one]
  trans_block q q' i := by
    simp only [test]
    rw [h.trans_tr, hp.mul _ _ (h.upper _ _) (h.upper _ _)]
  analytic_chart x s i := h.analytic_write x i s
  analytic_block x i := analytic_run (h.analytic x i) p
  analytic_chart_rev := h.analytic_read
  analytic_block_rev x i a b := by
    simp only [test, h.tr_inv]
    exact analytic_run (h.analytic_inv x i) p a b
lemma block_small (hp : Test gr d p) {r : ℝ} (hr : 1 ≤ r) (hC : 0 ≤ C)
    (he : Edge (exp r) x y) (i) :
    MatSmall (d + d * (C * r)) ((T.test p).block (direct x y) i) := by
  apply hp.small_run (by positivity) (h.tr_small i hr he)
  rw [← h.tr_inv, direct_symm]
  exact h.tr_small _ hr he.symm
end Moderate
end Terrain
namespace Slot.Scene
variable {n : ℕ} [NeZero n] {t : Transition ι} {s : Slot ι n} {h h' : Hol ι}
    {σ : GQ} {R δ : ℝ} {l : ℕ} {w : ℕ → qbar}
variable (P : s.Scene t h h' σ R δ l w C H)
public def D (p : Poly ι J) := (P.T.test p).display
lemma sound (hp : Test t.grade d p) : (P.D p).Sound :=
  (P.moderate.test_sound hp).display
public def ins (p : Poly ι J) : Matrix (s.S × J) (Sheet ι n × J) ℂ :=
  (P.D p).ins (Prod.map P.a id)
public def out (p : Poly ι J) : Matrix (Sheet ι n × J) (s.S × J) ℂ :=
  (P.D p).out (Prod.map P.b id)
lemma page (hp : Test t.grade d p) :
    (P.D p).page (Prod.map P.a id) =
      s.write.map (PowerSeries.map (emb σ)) ⊗ₖ run p (lifted σ h) := by
  refine (P.moderate.test_sound hp).page_eq _ _ _ P.write ?_
  intro u
  exact taylorSeries_run (P.moderate.analytic P.x (P.a u))
    (fun v => by rw [lifted, glEntries_map]; exact P.hol u v) p
lemma scan (hp : Test t.grade d p) :
    (P.D p).scan (Prod.map P.b id) =
      s.read.map (PowerSeries.map (emb σ)) ⊗ₖ run p (lifted σ h') := by
  refine (P.moderate.test_sound hp).scan_eq _ _ _ P.read ?_
  intro u
  simp only [Terrain.test, P.moderate.tr_inv]
  exact taylorSeries_run (P.moderate.analytic_inv P.y (P.b u))
    (fun v => by rw [lifted, glEntries_map]; exact P.hol' u v) p
lemma full_gate (hp : Test t.grade d p) (m : ℕ) :
    (P.sound hp).system.fullG m l P.z (P.ins p) (P.out p) =
      (sandwich p h h' (s.gate m l w)).map (emb σ) := by
  rw [ins, out, (P.sound hp).fullG _ _ _ _ _ P.traces.source P.traces.target,
    P.scan hp, P.page hp, map_sandwich_gate, wrap_def, funext P.base]
public def thru (p : Poly ι J) (q : πpath P.x P.y) : Matrix (Sheet ι n × J) (Sheet ι n × J) ℂ :=
  ((P.D p).move q).submatrix (Prod.map P.b id) (Prod.map P.a id)
lemma out_transfer_ins (hp : Test t.grade d p) (q : πpath (P.z 0) (P.z l)) :
    P.out p * (P.sound hp).system.T q * P.ins p =
      P.thru p (q.cast P.traces.source.symm P.traces.target.symm) :=
  (P.sound hp).out_transfer_ins _ _ _ P.traces.source P.traces.target
section
omit [DecidableEq J]
variable (p) in
lemma thru_apply (q : πpath P.x P.y) (i j) :
    P.thru p q i j = if P.b i.1 = P.T.act q (P.a j.1)
      then run p (P.T.tr q (P.a j.1)) i.2 j.2 else 0 :=
  rfl
lemma thru_of_match (p : Poly ι J) {q : πpath P.x P.y} {g : GL ι ℤ}
    (hm : P.T.Match P.a P.b t σ q g) :
    P.thru p q = simultaneous t σ n p g := by
  ext i j
  simp only [thru_apply, hm.update, hm.matrix]
  rfl
lemma thru_moves (p : Poly ι J) (q : πpath P.x P.y) :
    P.thru p q = 0 ∨
      ∃ g ∈ t.moves σ, P.T.Match P.a P.b t σ q g ∧ P.thru p q = simultaneous t σ n p g := by
  rcases P.moves q with e | ⟨g,hg,hm⟩
  · left
    ext i j
    rw [thru_apply, if_neg (e _ _)]
    rfl
  · exact Or.inr ⟨_, hg, hm, P.thru_of_match p hm⟩
end
lemma thru_target (hp : Test t.grade d p) (hσ : σ = 1) :
    P.out p * (P.sound hp).system.T (Continuation.path l P.z) * P.ins p =
      simultaneous t σ n p t.target := by
  rw [P.out_transfer_ins hp, P.traces.path_eq]
  simpa using P.thru_of_match p (P.target hσ)
section
omit [DecidableEq J]
lemma ins_small (p : Poly ι J) : MatSmall (H + C * R) (P.ins p) := by
  have hx : InCore R P.x := P.traces.source ▸ P.chain.inCore (Nat.zero_le _)
  have hx' := hx.mono P.geom.pos (show R ≤ exp R by linarith only [Real.add_one_le_exp R])
  exact ((P.T.test p).chart_small (P.moderate.chart_small P.geom.one_le hx')).1.submatrix _ _
lemma out_small (p : Poly ι J) : MatSmall (H + C * R) (P.out p) := by
  have hy : InCore R P.y := P.traces.target ▸ P.chain.inCore le_rfl
  have hy' := hy.mono P.geom.pos (show R ≤ exp R by linarith only [Real.add_one_le_exp R])
  exact ((P.T.test p).chart_small (P.moderate.chart_small P.geom.one_le hy')).2.submatrix _ _
end
lemma growth (hp : Test t.grade d p) {r b : ℝ}
    (hr : R ≤ r) (hC : 1 ≤ C) (hH : 0 ≤ H) (hd : 1 ≤ (d : ℝ))
    (hb : 8 * (H + Fintype.card s.S + d * (C * r)) ≤ b) :
    (Fintype.card (s.S × J) : ℝ) ≤ exp b ∧
    (∀ {x y}, Edge (exp r) x y → MatSmall b ((P.sound hp).system.T (direct x y))) ∧
    MatSmall b (P.ins p) ∧ MatSmall b (P.out p) := by
  have hs := Nat.cast_nonneg (α := ℝ) (Fintype.card s.S)
  have hr' := P.geom.one_le.trans hr
  have hcr := one_le_mul_of_one_le_of_one_le hC hr'
  have h₁ := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ d) hcr
  have h₂ := le_mul_of_one_le_left (by positivity : 0 ≤ C * r) hd
  have hcard : (Fintype.card (s.S × J) : ℝ) ≤ exp (Fintype.card s.S + d) := by
    rw [Fintype.card_prod, Nat.cast_mul, Real.exp_add]
    exact mul_le_mul (le_trans (le_add_of_nonneg_right zero_le_one)
      (Real.add_one_le_exp _)) hp.card (by positivity) (Real.exp_pos _).le
  have hlog : log (Fintype.card (s.S × J)) ≤ Fintype.card s.S + d := by
    by_cases hz : Fintype.card (s.S × J) = 0
    · rw [hz, Nat.cast_zero, Real.log_zero]; positivity
    exact (Real.log_le_iff_le_exp (by positivity)).mpr hcard
  have hio : H + C * R ≤ b := by
    linarith only [hb, hs, hH, hcr, h₂, mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ C)]
  refine ⟨hcard.trans (Real.exp_le_exp.mpr (by linarith only [hb, hs, hH, hd, h₁])), ?_,
    (P.ins_small p).mono hio, (P.out_small p).mono hio⟩
  intro x y he
  refine ((P.T.test p).paint_small (P.moderate.block_small hp hr' (by positivity) he)
    (P.moderate.chart_small hr' he.source) (P.moderate.chart_small hr' he.target)).mono ?_
  rw [← ((P.D p).chart y).card, ← ((P.D p).chart x).card]
  linarith only [hlog, hb, hH, hs, hd, h₁, h₂]
end Slot.Scene
end OAI.NumberTheory.Transcendence.Arc
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Drive.Erase ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Drive.Affine
open Matrix MatrixApprox Mobile.Layout
section
variable {I J : Type*} {den : ℕ}
lemma lowRank_rare_cols {k : Type*} [Field k] [Fintype J]
    (hd : 0 < den) {P : J → Prop} (h : Rare den P) {M : Matrix I J k}
    (hm : ∀ i j, ¬P j → M i j = 0) :
    LowRank ((Fintype.card J : ℝ) / den) M := by
  classical
  refine (LowRank.of_cols P hm).mono ?_
  rw [le_div_iff₀ (by positivity : (0:ℝ)<den), mul_comm,
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact_mod_cast h
end
namespace Plan
variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
    {n N A p c m : ℕ} [NeZero N] {J : Type} [DecidableEq J] [Fintype J]
    (F : Plan K ι n N)
public def Supported (ρ : AGL ι ℂ →* Matrix J J ℂ) (b : ι → ℕ)
    (y x : Vertex K ι) (L : ℕ)
    (M : Matrix (F.deck.State m J) (F.deck.State m J) ℂ) : Prop :=
  ∀ a' a, blk M a' a ∈ Submodule.span ℂ
    ((fun g => ρ (relative (F.station y) (F.station x) g)) ''
      {g | Short b L g ∧ a'.1 = step N g a.1})
variable {F} {ρ : AGL ι ℂ →* Matrix J J ℂ} {b : ι → ℕ} {y x : Vertex K ι}
    {L B : ℕ} {M M₀ : Matrix (F.deck.State m J) (F.deck.State m J) ℂ}
lemma Supported.localizedBlock (h : F.Supported ρ b y x L M)
    (a' a : F.deck.H × Fin m)
    (hs : StableTile b L (F.tiles B) a.1) :
    ∃ t : ℂ, (t ≠ 0 → F.deck.center B a'.1 = F.deck.center B a.1) ∧
      blk M a' a = t • ρ (relative (F.station y) (F.station x)
        (F.tiles B a'.1 * (F.tiles B a.1)⁻¹)) := by
  let s := {g | Short b L g ∧ a'.1 = step N g a.1}
  have hm := h a' a
  rcases s.eq_empty_or_nonempty with hem|hne
  · unfold s at hem
    rw [hem, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hm
    exact ⟨0, by simp [hm]⟩
  have ht (g) (hg : g ∈ s) : F.tiles B a'.1 = g * F.tiles B a.1 :=
    hg.2.symm ▸ hs g hg.1
  have hcenter : F.deck.center B a'.1 = F.deck.center B a.1 := by
    obtain ⟨g, hg⟩ := hne
    let r := AGL.map (ι := ι) (Int.castRingHom (ZMod n))
    change (r (F.tiles B a'.1))⁻¹ * F.deck.frame a'.1 =
      (r (F.tiles B a.1))⁻¹ * F.deck.frame a.1
    rw [ht g hg, hg.2, frame_step, map_mul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  let T := F.tiles B a'.1 * (F.tiles B a.1)⁻¹
  have hz : blk M a' a ∈ ℂ ∙ ρ (relative (F.station y) (F.station x) T) := by
    refine Submodule.span_mono ?_ hm
    rintro _ ⟨g, hg, rfl⟩
    have hg' : T = g := by unfold T; rw [ht g hg, mul_inv_cancel_right]
    exact Set.mem_singleton_iff.mpr (by rw [hg'])
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hz
  exact ⟨t, fun _ => hcenter, ht.symm⟩
lemma Supported.erase (h : F.Supported ρ b y x (B^c) M)
    (hp : 1 ≤ p) (hB : 2 ≤ B) (hBA : B ≤ A) (hs : Stable b p A c F.tiles)
    {z : ℝ}
    (hn : Near ((Fintype.card (F.deck.State m J) : ℝ) / (2*p*B)) z M₀ M) :
    ∃ N, Localized ρ (F.station y) (F.station x) B N ∧
      Near ((Fintype.card (F.deck.State m J) : ℝ) / ((p:ℝ)*B)) z M₀ N := by
  classical
  let good := StableTile b (B^c) (F.tiles B)
  let L := Matrix.of fun i j => if good j.1.1 then M i j else 0
  refine ⟨L, ?_, ?_⟩
  · intro a' a
    by_cases hg : good a.1
    · rw [show blk L a' a = blk M a' a by ext; simp [blk_apply, L, hg]]
      exact h.localizedBlock _ _ hg
    · refine ⟨0, by simp, ?_⟩
      ext
      simp [blk_apply, L, hg]
  · have hl : LowRank ((Fintype.card (F.deck.State m J) : ℝ) / ↑(2*p*B)) (M - L) := by
      apply lowRank_rare_cols (by positivity) (((hs hB hBA).fst (Fin m)).fst J)
      intro i j hj
      have : good j.1.1 := not_not.mp hj
      simp [L, this]
    push_cast at hl
    refine (hn.trans_lowRank hl).mono ?_ le_rfl
    rw [mul_assoc, ← add_div, ← two_mul,
      mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
lemma supported_aimed {g : AGL ι ℤ} (hg : Short b L g) :
    F.Supported ρ b y x L (aimed ρ (F.station y) (F.station x) m (F.cmd g)) := by
  classical
  intro a' a
  rw [aimed, blk_routed]
  split
  · subst a'
    exact Submodule.subset_span ⟨g, ⟨hg, rfl⟩, rfl⟩
  · exact Submodule.zero_mem _
end Plan
end OAI.NumberTheory.Transcendence.Drive.Affine
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Instructions.Stitch ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Instructions
open Probe MatrixApprox
open Real (exp log)
open Braid
open scoped Kronecker
namespace Model
variable {B : Board} (M : Model B)
section multiplex
variable {S J K : Type} [DecidableEq S] [Zero K]
public def mux (f : S → Matrix J J K) : Matrix (S × J) (S × J) K :=
  Matrix.reindex (Equiv.prodComm J S) (Equiv.prodComm J S) (Matrix.blockDiagonal f)
theorem mux_apply (f : S → Matrix J J K) (i j : S × J) :
    mux f i j = if i.1 = j.1 then f i.1 i.2 j.2 else 0 :=
  Matrix.blockDiagonal_apply f i.swap j.swap
end multiplex
public def step : Matrix M.State M.State qbar :=
  mux (fun i => Kernel.raw (anchor B) M.P (M.β * M.C.wt i))
public def jump : Matrix M.Mark M.Mark ℂ :=
  (1 : Matrix M.C.Labels M.C.Labels ℂ) ⊗ₖ (Kernel.raw (anchor B) M.P 0)
theorem step_height : SmallHeight (10 * M.D) M.step := by
  change MatHeight _ _
  refine M.h.kernel_height.restrict ?_
  intro _ i j
  rw [step, mux_apply]
  split
  · exact fun _ => ⟨⟨_, Nat.lt_succ_of_le (M.valid.wt_le i.1)⟩, _, _, rfl⟩
  · simp
public def freq (i : M.C.S) : ℂ := (M.β : ℂ) * M.C.wt i
public def radial (n : ℕ) : Coord M.State M.State ℂ :=
  Coord.diagonal (fun i => Complex.exp ((anchor B i.2.2 + n) * M.freq i.1))
    (fun _ => Complex.exp_ne_zero _)
public def level (G : M.C.Basis) : Coord M.Mark M.State ℂ :=
  G.kronecker (Coord.refl ℂ M.J)
theorem gauge_factor (G : M.C.Basis) (n : ℕ) :
    M.gauge G n = (M.level G).comp (M.radial n) := by
  have he (j : M.J) : flat (M.β : ℂ) M.C.wt (anchor B j.2 + n) =
      Coord.diagonal (fun i => Complex.exp ((anchor B j.2 + n) * M.freq i))
      (fun _ => Complex.exp_ne_zero _) := by
    apply Coord.ext
    dsimp [flat, Coord.diagonal]
    congr 1
    funext i
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Nat.cast_add, freq]
    congr 1
    ring
  unfold gauge Columns.gauge level radial
  simp_rw [he]
  rw [Coord.kronecker_refl, Coord.blockDiagonal_comp, Coord.blockDiagonal_diagonal]
variable {e : qbar →+* ℂ}
theorem step_map (he : e M.β = M.β) :
    M.step.map e = mux (fun i => Kernel.raw (anchor B) M.P (M.freq i)) := by
  ext i j
  rw [Matrix.map_apply, step, mux_apply, mux_apply]
  split
  · rw [← Matrix.map_apply (f := e), Kernel.raw_map, map_mul, map_natCast, he, freq]
  · exact map_zero e
theorem step_small (he : e M.β = M.β) : MatSmall M.D (M.step.map e) := by
  rw [M.step_map he]
  exact (MatSmall.blockDiagonal
    (fun i => (M.h.kernel_approx (M.valid.wt_le i)).1)).reindex _ _
public def twisted (i : M.C.S) : Matrix M.J M.J ℂ :=
  Kernel.twist (anchor B) M.P (M.freq i)
    (Kernel.raw (anchor B) M.P (M.freq i))
theorem radial_step (n : ℕ) (he : e M.β = M.β) :
    (M.radial (n+1)).change (M.radial n) (M.step.map e) = mux M.twisted := by
  rw [M.step_map he]
  ext ⟨i,j⟩ ⟨i',j'⟩
  unfold radial
  rw [Coord.diagonal_change_apply, mux_apply, mux_apply]
  dsimp only
  split
  next h =>
    subst i'
    rw [mul_right_comm, ← Complex.exp_neg, ← Complex.exp_add, twisted,
        Kernel.twist, Matrix.of_apply, Kernel.shift]
    push_cast
    congr 2
    ring
  · simp
theorem step_rank :
    ∑ _ : M.C.S, (10 * rate B * M.P) ≤ 10 * M.rank := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, rank,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_mul, ← mul_div_assoc 10, le_div_iff₀ rate_pos]
  convert mul_le_mul_of_nonneg_left M.h.rate_sq
    (show 0 ≤ (Fintype.card M.C.S : ℝ) * 10 * M.P by positivity) using 1 <;> ring
theorem twisted_near :
    Near (10 * M.rank) (-(4 * rate B * M.D)) (mux M.twisted)
      ((1 : Matrix M.C.S M.C.S ℂ) ⊗ₖ (Kernel.raw (anchor B) M.P 0)) := by
  have he : ((1 : Matrix M.C.S M.C.S ℂ) ⊗ₖ (Kernel.raw (anchor B) M.P 0)) =
      mux (fun _ => Kernel.raw (anchor B) M.P 0) := by
    ext i j
    simp [mux_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [he]
  have h (i : M.C.S) :
      Near (10 * rate B * M.P) (-(4 * rate B * M.D))
        (M.twisted i) (Kernel.raw (anchor B) M.P 0) :=
    (M.h.kernel_approx (M.valid.wt_le i)).2
  exact ((Near.blockDiagonal h).reindex _ _).mono M.step_rank le_rfl
theorem step_near (n : ℕ) (he : e M.β = M.β) {G : M.C.Basis} (hG : G.Small (tiny B M.D)) :
    Near (100 * M.rank) (-(2 * rate B * M.D))
      (M.transform e G n (n+1) M.step) M.jump := by
  have hL : (M.level G).Small (tiny B M.D) := by
    rw [level, Coord.kronecker_refl]
    exact Coord.blockDiagonal_small fun _ => hG
  have h := M.twisted_near.change hL hL
  rw [level, Coord.kronecker_change, Coord.change_one, Coord.refl_change] at h
  rw [transform, M.gauge_factor, M.gauge_factor, Coord.comp_change, M.radial_step _ he]
  exact h.mono (by linarith [M.rank_pos]) (by
    linarith only [M.log_state, M.h.fee_tiny, M.h.tiny_D', M.h.rate_mul, M.h.D_one])
theorem jump_near : Near 0 (-(M.P : ℝ)) M.jump 1 := by
  apply MatSmall.near
  intro i j
  rw [Matrix.sub_apply, jump, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.one_apply]
  have h := Kernel.pure_small M.P M.h.far i.2 j.2
  rw [Matrix.sub_apply, Matrix.one_apply] at h
  by_cases hij : i.1 = j.1
  · simpa [Prod.ext_iff, hij] using h
  · simp [Prod.ext_iff, hij, (Real.exp_pos _).le]
theorem step_reference (n : ℕ) :
    Near (100 * M.rank) (-prec M.D)
      (M.transform refEmb M.basis n (n+1) M.step) 1 := by
  have h := (M.step_near n (e := refEmb) rfl M.basis_small).trans M.jump_near
  rw [add_zero] at h
  refine h.mono le_rfl ?_
  rw [← le_sub_iff_add_le]
  apply max_le
  · linarith only [M.h.rate_mul, M.h.prec_D, M.h.D_one]
  · linarith only [M.h.prec_P, M.h.prec_one]
variable {X : Type}
theorem jump_ports (pad : B.Pad) :
    M.Ports pad .back (100 * bandwidth B) (fun _ : X => M.jump) := by
  let v : Matrix (B.Slot × M.Spine) (B.Slot × M.Spine) ℂ :=
    Matrix.of fun i j => if i.2.2 = j.2.2 then
      Kernel.raw (anchor B) M.P 0 (i.2.1,i.1) (j.2.1,j.1) else 0
  simp only [Ports]
  refine (Ported.shift v ?_).mono ?_
  · rintro _ s' k' a' ⟨j',z'⟩ s k a ⟨j,z⟩
    change M.jump ((s',a',z'),j',k') ((s,a,z),j,k) = _
    rw [jump, Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases hz : z' = z <;> simp [hz,v]
  · have hb : (B.b : ℝ) ≤ bandwidth B := le_self_pow₀ bb_one (by decide)
    linarith [M.h.log_slot, M.h.b_large]
theorem runStep {n : ℕ} (hn : n < B.ib) :
    M.Runs .back n (n+1) (1 : X → Register B → ℂ) 100 := by
  have href : 0 ≤ M.refCost 100 := M.ref_delta.trans (M.refCost_mono
    (delta_le.trans (by norm_num)))
  have hmacro : 10 * M.D ≤ M.mCost 100 := by
    unfold mCost
    linarith [M.h.fee_D, M.h.D_one]
  refine ⟨fun _ => ?_, fun _ => M.step, M.step_height.const.mono hmacro,
    fun _ => ?_, fun s => ?_⟩
  · rw [Pi.one_apply, M.diag_one]
    exact MatSmall.one.mono href
  · rw [Pi.one_apply, M.diag_one]
    exact (M.step_reference n).mono le_rfl (by linarith)
  · refine ⟨fun _ => (M.transform_small hn.le hn (M.step_small s.fix)).mono ?_,
      _, M.jump_ports _, fun _ => (M.step_near n s.fix s.small).mono le_rfl ?_⟩
    · linarith [M.h.tiny_D, M.h.D_one]
    · linarith [M.h.rate_mul, M.h.D_one]
public def rootPhase {n : ℕ} [NeZero n] (κ : (ZMod n)ˣ) (x : ZMod n) : ℂ :=
  ZMod.stdAddChar (κ.val * x)
theorem rootPhase_norm {n : ℕ} [NeZero n] (κ : (ZMod n)ˣ) (x : ZMod n) :
    ‖rootPhase κ x‖ = 1 := AddChar.norm_apply _ _
public def query (i : B.Island) (x : B.Cell × B.I i → Fin B.U) (r : Register B) : ℂ :=
  ∏ j, rootPhase M.κ (r i j.1 j.2) ^ (x j).val
theorem query_eq (i : B.Island) (x : B.Cell × B.I i → Fin B.U) (r : Register B) :
    M.query i x r = ∏ c, colPhase M.κ i c (Function.curry x) (r i) := by
  rw [query, Fintype.prod_prod_type, Fintype.prod_prod_type, Finset.prod_comm]
  have h {T : Type} (s : Finset T) (f : T → ZMod B.n) :
      ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.stdAddChar (f i) := by
    classical
    induction s using Finset.induction_on <;> simp_all [AddChar.map_add_eq_mul]
  simp only [colPhase, Finset.mul_sum, Function.curry, rootPhase, h,
    ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_left_comm]
theorem rootPhase_inj {n : ℕ} [NeZero n] (κ : (ZMod n)ˣ) : Function.Injective (rootPhase κ) :=
  fun _ _ h => κ.isUnit.mul_right_inj.mp (ZMod.injective_stdAddChar h)
theorem runQuery (i : B.Island) (f : X → B.Cell × B.I i → Fin B.U) :
    M.Runs (route i) (depth i) (depth i) (fun x => M.query i (f x)) 2 := by
  let arg x := Function.curry (f x)
  let inst c x (r : Register B) := colPhase M.κ i c (arg x) (r i)
  have e : (fun x => M.query i (f x)) = ∏ c, inst c := by
    funext x r
    simp [Finset.prod_apply, query_eq, inst, arg]
  rw [e]
  refine (Runs.prod (fun c => M.runCol i c arg) Finset.univ).mono ?_
  rw [Finset.card_univ, Fintype.card_fin, mul_comm, M.h.delta_col]
  linarith [delta_le (B := B)]
public def valsA (r : Register B) (j : B.Ia) := r none j.1 j.2
public def valsB (r : Register B) (j : B.Ib) := r (some j.1) j.2.1 j.2.2
public def phaseA (x : B.RailA) (r : Register B) : ℂ :=
  ∏ j, rootPhase M.κ (valsA r j) ^ (x j).val
public def phaseB (x : B.RailB) (r : Register B) : ℂ :=
  ∏ j, rootPhase M.κ (valsB r j) ^ (x j).val
theorem runA : M.Runs .front 0 0 M.phaseA (cap B) :=
  (M.runQuery none (fun x => x)).mono (by unfold cap; nlinarith [M.h.s_large])
theorem runB : M.Runs .back 0 B.ib M.phaseB (cap B) := by
  let arg (i : Fin B.ib) (x : B.RailB) := fun j => x ⟨i,j⟩
  let inst i x := M.query (some i) (arg i x)
  have e : M.phaseB = ∏ i, inst i := by
    funext x r
    rw [phaseB, Fintype.prod_sigma, Finset.prod_apply, Finset.prod_apply]
    rfl
  have h (i : Fin B.ib) : M.Runs .back i.val (i.val+1) (inst i) (2+100) := by
    rw [← mul_one (inst i)]
    exact Runs.mul (M.runQuery (some i) (arg i)) (M.runStep i.isLt)
  rw [e]
  apply (Runs.chain h).mono
  have hib : (B.ib : ℝ) ≤ B.s := by exact_mod_cast M.h.ib_le
  unfold cap
  nlinarith [M.h.s_large, delta_le (B := B)]
end Model
end OAI.NumberTheory.Transcendence.Exponential.Instructions
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Exclude ===
section
section
namespace OAI.NumberTheory.Transcendence.Exponential
open Complex Arith ME
theorem _root_.Transcendental.zpow {K L : Type*} [Field K] [Field L] [Algebra K L] {x : L}
    (hx : Transcendental K x) {m : ℤ} (hm : m ≠ 0) : Transcendental K (x ^ m) := by
  obtain (m|m) := m
  · change (m : ℤ) ≠ 0 at hm
    change Transcendental K (x ^ (m : ℤ))
    rw [zpow_natCast]
    apply hx.pow
    omega
  intro h
  apply hx.pow (Nat.succ_pos m)
  rw [zpow_negSucc] at h
  simpa only [inv_inv] using h.inv
lemma excludes_mixed {x : ℂ} (hx : ∀ α : qbar, Separated (x * exp α)) (σ : Scale) (β : qbar)
    {m : ℤ} (hm : m ≠ 0) : Transcendental σ.S (σ.ι (x ^ m * exp β)) := by
  have eq : exp β = exp (β / m : qbar) ^ m := by
    rw [← exp_int_mul]
    congr 1
    push_cast
    field_simp
  rw [eq, ← mul_zpow, map_zpow₀]
  exact (σ.transcendental_of_sep (hx _)).zpow hm
theorem BasicExclusion.assemblyStep (te : TateSeparation) (ex : ExpSeparation) :
    BasicExclusion := by
  intro σ β hβ m
  by_cases hm : m = 0
  · rw [hm, zpow_zero, div_one]
    exact σ.transcendental_of_sep (ex β hβ)
  rw [div_eq_mul_inv, mul_comm, ← zpow_neg]
  exact excludes_mixed te σ β (neg_ne_zero.mpr hm)
end OAI.NumberTheory.Transcendence.Exponential
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.GM.Basis ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace PathBasis
theorem exists_adjusted {C α : Type*} [TopologicalSpace C] (b : PathBasis C α)
    {x y : C} (hne : x ≠ y) (γ : πpath x y) :
    ∃ c : PathBasis C α, (∀ i, c.gen x i = b.gen x i) ∧ c.refPath x y = γ := by
  classical
  let f := Function.update (b.refPath x) y γ
  have h : f x = .refl x := by simp [f, hne]
  refine ⟨.ofFundamentalGroup f (b.loops x), ?_, ?_⟩
  · intro i
    rw [ofFundamentalGroup_gen _ _ h]
    rfl
  · rw [ofFundamentalGroup_refPath, h]
    simp [f]
end PathBasis
namespace GM
open Matrix Complex
theorem sumWord {M : Type*} [AddCommMonoid M] (f : Word Unit 1 → M) :
    ∑ i, f i = f letter + f empty := by
  rw [← wordEquiv.sum_comp, Fin.sum_univ_two, wordEquiv_zero, wordEquiv_one]
variable {k : Type} [Field k] {ι : k →+* ℂ} {x y : Sol ι (R k)}
public abbrev forms (k : Type) [Field k] := poleDlog (puncture k)
public def Aligned (b : PathBasis (Sol ι (R k)) Unit) (x y : Sol ι (R k)) (ℓ : ℂ) : Prop :=
  b.compGL (forms k) 1 x y = (matrix ℓ).P
variable [CurveTopo] [Perfect] [FreeLine] {b : PathBasis (Sol ι (R k)) Unit} {ℓ : ℂ}
theorem aligned_of
    (h : regularWord (b.gen x ()) [ω k] = tatePeriod)
    (g : regularWord (b.refPath x y) [ω k] = ℓ) :
    Aligned b x y ℓ := by
  have B := poleDlog_basis (puncture k) ι
  apply Units.ext
  ext i j
  rw [matrix_apply]
  cases i using casesWord <;> cases j using casesWord
  · rw [b.compGL_leading B _ _ _ _ _ rfl, wordEquiv_symm_letter]
    change (b.firstPeriod (poleDlog (puncture k)) x () ()) * 1 = tatePeriod
    rw [mul_one]
    exact h
  · have H := congrFun (b.compGL_betti B _ (b.refPath x y)) letter
    rw [regularHolonomy_coeff, b.betti_refPath, Matrix.mulVec, dotProduct, sumWord] at H
    simp [Series.coeff_eq] at H
    simp
    exact H.trans g
  · rw [b.compGL_triangular B _ _ _ _ _ (by decide)]
    simp
  · rw [b.compGL_leading B _ _ _ _ _ rfl]
    rfl
theorem exists_aligned (h : exp ℓ = y (t k) / x (t k)) (he : x = y → ℓ = 0) :
    ∃ b, Aligned b x y ℓ := by
  obtain ⟨b, hb⟩ := poleLine_normal (puncture k) ι
  have hg : regularWord (b.gen x ()) [ω k] = tatePeriod :=
    (hb x () ()).trans (if_pos rfl)
  by_cases hne : x = y
  · subst y
    have : IsAnalyticCurve (Sol ι (R k)) := analyticCurve
    exact ⟨b, aligned_of hg (by simp [regularWord, he rfl])⟩
  · obtain ⟨c, hc, hr⟩ := b.exists_adjusted hne (.mk (expPath ℓ h))
    exact ⟨c, aligned_of (by rw [hc, hg]) (by rw [hr, regularWord_expPath])⟩
theorem Aligned.log_eq (h : Aligned b x y ℓ) (γ : πpath x y) :
    regularWord γ [ω k] = tatePeriod * (b.betti ℤ 1 γ [()] : ℂ) + ℓ := by
  have H := congrFun (b.compGL_betti (poleDlog_basis (puncture k) ι) _ γ) letter
  rw [h, regularHolonomy_coeff, Matrix.mulVec, dotProduct, sumWord, Series.coeff_eq,
    Series.coeff_eq] at H
  simp [matrix_apply] at H
  rw [← b.map_betti (Int.castRingHom ℂ)] at H
  simpa [-PathBasis.map_betti] using H.symm
end GM
end OAI.NumberTheory.Transcendence.Curves
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arc.RouteScene ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arc.Family
open Curves Matrix Cover
variable {k α V : Type} [Field k] {L : Line k} {A : Cover L}
variable [Finite α] [DecidableEq α] {n m : ℕ} [NeZero m]
open Filter MatrixApprox Kernel Continuation Groups
open Real (exp)
public def EdgeBound (F : Family A α V) (n : ℕ) (v : V) (C : ℝ) : Prop :=
  ∀ {x y : U (L.poles (F.ι v))} {r} (u : A.Fiber (F.ι v) x),
    1 ≤ r → Edge (exp r) x y →
      MatSmall (C * r) (holMat F.ω n (A.lift (direct x y) u)).val
lemma eventually_edgeBound (F : Family A α V) (n) (v) :
    ∀ᶠ C : ℕ in atTop, F.EdgeBound n v C := by
  obtain ⟨c,hc⟩ := A.holMat_growth F.ω n (F.ι v)
  filter_upwards [eventually_ge_atTop c] with C hC x y r u hr e i j
  have h : 2 ≤ exp r := by linarith [Real.add_one_le_exp r]
  rw [Real.exp_nat_mul]
  exact (hc _ h _ _ e u i j).trans (pow_le_pow_right₀ (by linarith) hC)
namespace Route
variable {F : Family A α V} {t : Transition (Word α n)}
variable (R : F.Route t) (s : A.FrameSheet F.a α n m) {τ : GQ}
public def centers : Finset qbar := {R.ρ (A.z R.x), R.ρ (A.z R.y)}
lemma source_ne : L.d.eval (A.z R.x) ≠ 0 := (A.eval_isUnit R.x).ne_zero
variable (T : s.E.Transfer) {C H : ℝ}
public abbrev Tame (C H : ℝ) :=
  T.Bound R.ρ (A.z R.x) R.centers m C H
public def slot : Slot (Word α n) m where
  S := R.Spot s R.x
  write := Matrix.of fun i u => T.series true (R.tag s R.x u).val i.val
  read := Matrix.of fun u i => T.series false (R.tag s R.y u).val i.val
lemma slot_card : Fintype.card (R.slot s T).S = A.deg * Fintype.card (Sheet (Word α n) m) := by
  have hs := s.E.card_fiber
    (show L.d.eval₂ R.ρ (R.ρ (A.z R.x)) ≠ 0 from
      (A.eval_isUnit (R.x.extend R.ρ)).ne_zero)
  rw [s.deg_eq (F.b R.high), Nat.card_eq_fintype_card] at hs
  exact hs
lemma slot_controlled (hc : (A.deg : ℝ) ≤ C) (ht : R.Tame s T C H) :
    (R.slot s T).Controlled t C H where
  card := by rw [slot_card, Nat.cast_mul]; gcongr
  height_write l := by
    refine (jetMat_height (Set.finite_range _) ?_).mono (ht.height l)
    intro i u j hj
    exact T.coeff_mem _ _ _ _ true (R.tag s R.x u).val
      (by rw [(R.tag s R.x u).property]; simp [centers]) i _ hj.le
  height_read l := by
    refine (jetMat_height (Set.finite_range _) ?_).mono (ht.height l)
    intro u i j hj
    exact T.coeff_mem _ _ _ _ false (R.tag s R.y u).val
      (by rw [(R.tag s R.y u).property]; simp [centers]) i _ hj.le
  invariant g :=
    ⟨R.spotsPerm s g _, fun i u => T.map_series_of _ _ _ _ _ _
      (R.tag_gk s g (R.src (R.valid g)) u)
      (fun b => (R.spotsPerm_apply s g _ i b).symm),
      fun u i => T.map_series_of _ _ _ _ _ _
        (R.tag_gk s g (R.dst (R.valid g)) u)
        (fun b => (R.spotsPerm_apply s g _ i b).symm)⟩
variable (h : t.valid τ)
public def terrain (h : t.valid τ) :
    Terrain (Word α n) (R.slot s T).S (L.poles (F.ι (R.low τ))) where
  F x := s.E.Fiber (F.ι (R.low τ)) x
  chart := T.chart (R.view s h R.x)
  act p := s.E.monodromy p
  tr p u := holMat F.ω n (A.lift p (pullFiber s.proj u))
lemma moderate (ht : R.Tame s T C H) (he : F.EdgeBound n (R.low τ) C) :
    (R.terrain s T h).Moderate t.grade C H where
  refl := s.E.monodromy_refl
  trans p q := Equiv.ext (s.E.monodromy_trans p q)
  refl_tr x u := by
    simp only [terrain, lift_refl, holMat_cast, holMat_refl]
  trans_tr p q u := by
    change holMat F.ω n (A.lift _ (pullFiber s.proj u)) =
      holMat F.ω n (A.lift q (pullFiber s.proj (s.E.monodromy p u))) * holMat F.ω n (A.lift p _)
    erw [lift_trans, holMat_cast, holMat_trans, ← monodromy_pull]
  upper p u := by rw [R.grade]; exact F.holMat_tri _ _
  analytic_write x u i := T.analytic_K_direct true x u (R.view s h _ i).val
  analytic_read x u i := T.analytic_K_direct false x u (R.view s h _ i).val
  analytic x u := A.analytic_forward F.ω n x (pullFiber s.proj u) (by simp)
  chart_small hr hx := ht.chart_small rfl (R.view s h _) (zero_le_one.trans hr) hx
  tr_small u := he (pullFiber s.proj u)
omit [NeZero m] in
lemma transportGL_cast {v : V} {x y x' y' : A.Pt (F.ι v)}
    (p : πpath x y) (hx : x' = x) (hy : y' = y) (a) :
    (F.b v).transportGL (ZMod m) n (F.b v) a (p.cast hx hy) =
    (F.b v).transportGL (ZMod m) n (F.b v) a p := by
  subst x' y'; simp
public def entrance (τ : GQ) (z : Sol (RingHom.id k) A) (e : Endpoint (Word α n))
    (u : Sheet (Word α n) m) :=
  F.label s (R.low τ) z (e.orient τ m * u)
variable (p : πpath (F.mark (R.low τ) R.x) (F.mark (R.low τ) R.y))
section
variable [Curves.Perfect] [CurveTopo]
lemma matches_projection
    (q : πpath (R.x.extend (F.ι (R.low τ))) (R.y.extend _))
    (hq : q.map (A.projC _) = p) :
    (R.terrain s T h).Match (R.entrance s τ R.x t.src) (R.entrance s τ R.y t.dst) t τ p
      (F.transport n _ q) := by
  have hs : q.map (A.projC _) = p.cast rfl rfl := by simpa using hq
  have hl := A.lift_unique p (F.pin _ _) (F.pin _ _) q hs
  have hm := A.monodromy_eq p (F.pin _ _) (F.pin _ _) q hs
  constructor
  · intro u
    change holMat F.ω n (A.lift p (pullFiber s.proj (F.label s _ R.x _))) = _
    erw [pullFiber_label, hl, holMat_cast]
    exact (R.dR_transport h q).symm
  · intro u' u
    change F.label s _ R.y _ = s.E.monodromy p (F.label s _ R.x _) ↔ _
    rw [← (s.label (F.b (R.low τ)) _).injective.eq_iff,
      FrameSheet.label_apply, FrameSheet.label_apply,
      ← monodromy_pull, FrameSheet.tag_monodromy_same, pullFiber_label, pullFiber_label,
      tag_label, tag_label, hl, Prod.mk.injEq, and_iff_right hm.symm]
    erw [transportGL_cast (F := F) (n := n) (m := m) q _ _ _]
    rw [Transition.step, transport, PathBasis.map_transportGL, mul_assoc, mul_assoc,
      eq_inv_mul_iff_mul_eq]
lemma matches_or :
     (∀ u' u, R.entrance s τ R.y t.dst u' ≠
        (R.terrain s T h).act p (R.entrance s τ R.x t.src u)) ∨
      ∃ g ∈ t.moves τ, (R.terrain s T h).Match
        (R.entrance s τ R.x t.src) (R.entrance s τ R.y t.dst) t τ p g := by
  by_cases he : A.monodromy p (F.pin _ R.x) = F.pin _ R.y
  · let q := (A.lift p (F.pin _ R.x)).cast rfl (congrArg Subtype.val he.symm)
    right
    refine ⟨_, R.moves h q, R.matches_projection s T h p q ?_⟩
    change q.map _ = _
    dsimp only [q]
    rw [Path.Homotopic.Quotient.map_cast, proj_lift, Path.Homotopic.Quotient.cast_cast]
    change p.cast rfl rfl = p
    simp
  · left
    intro u' u e
    change F.label s _ R.y _ = s.E.monodromy p (F.label s _ R.x _) at e
    have := congrArg (pullFiber s.proj) e.symm
    rw [← monodromy_pull, pullFiber_label, pullFiber_label] at this
    exact he this
end
lemma taylor_local (z e u v) :
    taylorSeries (F.mark (R.low τ) z)
      (fun w => glEntries ((R.terrain s T h).localMat _ (R.entrance s τ z e u) w) v) =
      PowerSeries.map (emb τ) (glEntries (R.hol z) v) := by
  change taylorSeries _
    (fun w => glEntries (A.forward F.ω n _ (pullFiber s.proj (F.label s _ z _)) w) v) = _
  rw [pullFiber_label]
  exact R.taylor_forward h z v
lemma taylor_write (i u) :
    taylorSeries (F.mark (R.low τ) R.x)
      ((R.terrain s T h).localWrite _ (R.entrance s τ R.x t.src u) i) =
      PowerSeries.map (emb τ) ((R.slot s T).write i u) :=
  (T.taylor_K_direct true _ _ _).trans (T.map_series_of (emb τ) true _ _ _ _
    (R.tag_low s h (R.src h) u) (fun b => (R.view_apply s h _ i b).symm)).symm
lemma taylor_read (u i) :
    taylorSeries (F.mark (R.low τ) R.y)
      ((R.terrain s T h).localRead _ (R.entrance s τ R.y t.dst u) i) =
      PowerSeries.map (emb τ) ((R.slot s T).read u i) :=
  (T.taylor_K_direct false _ _ _).trans (T.map_series_of (emb τ) false _ _ _ _
    (R.tag_low s h (R.dst h) u) (fun b => (R.view_apply s h _ i b).symm)).symm
public def linePath (v) : πpath (F.mark v R.x) (F.mark v R.y) :=
  (R.γ v).map (A.projC _)
public def scene [Curves.Perfect] [CurveTopo] (h : t.valid τ)
    (ht : R.Tame s T C H) (he : F.EdgeBound n (R.low τ) C)
    {B δ : ℝ} (hg : Geometry (L.poles (F.ι (R.low τ))) B)
    {l : ℕ} {w : ℕ → qbar} {z : ℕ → U (L.poles (F.ι (R.low τ)))}
    (hw : ∀ i, emb τ (w i) = z i) (hc : Chain B δ l z)
    (hz : Traces (R.linePath (R.low τ)) l z) :
    (R.slot s T).Scene t (R.hol R.x) (R.hol R.y)⁻¹ τ B δ l w C H where
  A := _
  geom := hg
  T := R.terrain s T h
  moderate := R.moderate s T h ht he
  x := _
  y := _
  a := R.entrance s τ R.x t.src
  b := R.entrance s τ R.y t.dst
  z := z
  chain := hc
  base := hw
  path := _
  traces := hz
  target e := by
    have hg' : t.target = F.transport n (R.low τ) (R.γ _) := by rw [R.target, e, low_one]
    rw [hg']
    exact R.matches_projection s T h _ _ rfl
  moves p := R.matches_or s T h p
  write := R.taylor_write s T h
  read := R.taylor_read s T h
  hol := R.taylor_local s T h R.x t.src
  hol' u v := by
    simp only [glEntries_inv]
    exact R.taylor_local s T h R.y t.dst u _
end Route
end OAI.NumberTheory.Transcendence.Arc.Family
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations ===
section
section
theorem OAI.NumberTheory.Transcendence.Curves.FreeLine.assembled :
    OAI.NumberTheory.Transcendence.Curves.FreeLine :=
  @OAI.NumberTheory.Transcendence.Curves.Bipartite.assemblyStepFreeLine
theorem OAI.NumberTheory.Transcendence.Curves.Kernel.SeparatorClaim.assembled.{«u»} :
    OAI.NumberTheory.Transcendence.Curves.Kernel.SeparatorClaim.{«u»} :=
  @OAI.NumberTheory.Transcendence.Curves.Kernel.SeparatorClaim.assemblyStep.{«u»}
theorem OAI.NumberTheory.Transcendence.Curves.Cover.RET.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.RET :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.RET.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.FreeLine.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Kernel.SeparatorClaim.assembled.{0})
theorem OAI.NumberTheory.Transcendence.Curves.CurveCoord.assembled :
    OAI.NumberTheory.Transcendence.Curves.CurveCoord :=
  @OAI.NumberTheory.Transcendence.Curves.CurveCoord.assemblyStep
theorem OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled :
    OAI.NumberTheory.Transcendence.Curves.CurveTopo :=
  @OAI.NumberTheory.Transcendence.Curves.CurveTopo.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveCoord.assembled)
theorem OAI.NumberTheory.Transcendence.Curves.Kernel.CarrierClaim.assembled :
    OAI.NumberTheory.Transcendence.Curves.Kernel.CarrierClaim :=
  @OAI.NumberTheory.Transcendence.Curves.Kernel.CarrierClaim.assemblyStep
theorem OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assemblyStep
theorem OAI.NumberTheory.Transcendence.Curves.Kernel.KernelClaim.assembled :
    OAI.NumberTheory.Transcendence.Curves.Kernel.KernelClaim :=
  @OAI.NumberTheory.Transcendence.Curves.Kernel.KernelClaim.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Kernel.CarrierClaim.assembled)
theorem OAI.NumberTheory.Transcendence.Curves.Cover.Clopen.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.Clopen :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.Clopen.assemblyStep
theorem OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assembled)
theorem OAI.NumberTheory.Transcendence.Curves.RCost.DetCost.assembled :
    OAI.NumberTheory.Transcendence.Curves.RCost.DetCost :=
  @OAI.NumberTheory.Transcendence.Curves.RCost.Short.assemblyStepHeight
    (@OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled)
theorem OAI.NumberTheory.Transcendence.Curves.FreeCover.assembled :
    OAI.NumberTheory.Transcendence.Curves.FreeCover :=
  @OAI.NumberTheory.Transcendence.Curves.FreeCover.assemblyStep
theorem OAI.NumberTheory.Transcendence.Curves.PerfectCover.assembled :
    OAI.NumberTheory.Transcendence.Curves.PerfectCover :=
  @OAI.NumberTheory.Transcendence.Curves.PerfectCover.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.FreeCover.assembled)
theorem OAI.NumberTheory.Transcendence.Curves.Perfect.assembled :
    OAI.NumberTheory.Transcendence.Curves.Perfect :=
  @OAI.NumberTheory.Transcendence.Curves.Perfect.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.PerfectCover.assembled)
theorem OAI.NumberTheory.Transcendence.Curves.CurveComponents.assembled :
    OAI.NumberTheory.Transcendence.Curves.CurveComponents :=
  @OAI.NumberTheory.Transcendence.Curves.CurveComponents.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.Clopen.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
theorem OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled :
    OAI.NumberTheory.Transcendence.Curves.ProGalois :=
  @OAI.NumberTheory.Transcendence.Curves.ProGalois.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.RET.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveComponents.assembled)
theorem OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveComponents.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)
theorem OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQuant.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQuant :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQuant.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.RCost.DetCost.assembled)
theorem OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQual.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQual :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQual.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQuant.assembled)
theorem OAI.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim.assembled :
    OAI.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim :=
  @OAI.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Kernel.KernelClaim.assembled)
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Displacement.Path ===
section
namespace OAI.NumberTheory.Transcendence
open Groups Matrix Curves Drive Arith Filter
variable {K : IntermediateField ℚ ℂ} {S : Set Nat.Primes}
variable {ι : Type} [DecidableEq ι] [Fintype ι]
lemma Curves.PathGenerated.T_mul {X : RSys qbar (↥S × ↥(GK K)) ι}
    (h : PathGenerated X) (p : S) (g g' : GK K) :
    X.T (p, g*g') = X.T (p,g) * X.T (p,g') := by
  induction h with
  | of h =>
    cases h with
    | sys F j => exact map_mul ((F.vertex j).galC p) g g'
  | unit => exact (one_mul _).symm
  | sum _ _ ih ij =>
    rw [RSys.sum_T, ih, ij]
    exact map_mul glSum (_,_) (_,_)
  | tens _ _ ih ij =>
    rw [RSys.tens_T, ih, ij]
    exact map_mul glTens (_,_) (_,_)
  | dual _ ih =>
    rw [RSys.dual_T, ih]
    exact map_mul glDual _ _
  | subquotient _ e ih => exact e.T_mul ih
namespace Exponential
open Lens Displacement
open IntermediateField in
private lemma extend (K : IntermediateField ℚ ℂ) [NumberField K] (β : qbar) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ K ≤ L ∧ (β : ℂ) ∈ L := by
  have : FiniteDimensional ℚ ℚ⟮(β:ℂ)⟯ := adjoin.finiteDimensional β.property
  have : NumberField ℚ⟮(β:ℂ)⟯ := NumberField.of_module_finite ℚ _
  exact ⟨K ⊔ ℚ⟮(β:ℂ)⟯, inferInstance, le_sup_left,
    (show ℚ⟮(β:ℂ)⟯ ≤ _ from le_sup_right) (mem_adjoin_simple_self ℚ _)⟩
private lemma dense_extension (K : IntermediateField ℚ ℂ) [NumberField K] :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ K ≤ L ∧ Dense (L : Set ℂ) := by
  obtain ⟨L,hL,h,hi⟩ := extend K ⟨Complex.I, Complex.isIntegral_rat_I⟩
  refine ⟨L,hL,h,fun z => ?_⟩
  let C := L.toSubfield.topologicalClosure
  have hr (x : ℝ) : (x:ℂ) ∈ C := by
    refine Rat.denseRange_cast.induction_on x ?_ ?_
    · exact L.toSubfield.isClosed_topologicalClosure.preimage Complex.continuous_ofReal
    · intro q
      rw [Complex.ofReal_ratCast]
      exact L.toSubfield.le_topologicalClosure (L.algebraMap_mem q)
  change z ∈ C
  rw [← Complex.re_add_im z]
  exact C.add_mem (hr _) (C.mul_mem (hr _) (L.toSubfield.le_topologicalClosure hi))
private lemma coordination : Witness.LightCoordination := by
  intro σ β T hf ht
  obtain ⟨K,hK,h⟩ := Scale.finite_over hf ht
  obtain ⟨L,hL,ge,hb⟩ := extend K β
  refine ⟨L,σ.Sover L,hL,hb, ?_, fun t hm => σ.Sover_mono ge (h t hm),
    fun _ he => Scale.mem_Sover.mp he⟩
  exact not_countable (α := σ.Sover L)
theorem PathCharacterObstruction.assemblyStep
    [CurveTopo] [Perfect] [ProGalois] [Shrinking] [FreeCurve]
    [Closure] [CoverReadyQual]
    (ct : CancelToChar) (np : Probe.NoPacket) :
    PathCharacterObstruction := by
  intro K _ S ι _ _ X hx hs G hm hz hc hd
  refine ct _ _ hz hc hd ?_
  obtain ⟨L,hL,e,hl⟩ := dense_extension K
  have he : Extracted L S False (sysBase e X) := by
    refine pathGenerated_le _ (extracted_tensorClosed ..) ?_ _ _ _ _ (hx.base e)
    intro D B β _ _ F j
    exact extracted_sys (CoverReady.ready hl B F j) (F.continuous_gal j) _
  change Cancels G (sysBase e X).P
  refine cancels_of_extracted np coordination he ⟨K, inferInstance, ?_⟩ ?_
  · exact (eventually_cofinite.mpr hs).mono fun _ h _ => h
  · intro F _ ef
    have : (Subgroup.inclusion (GK_antitone (e.trans ef))).range.FiniteIndex := by
      rw [Subgroup.inclusion_range]
      infer_instance
    exact hm.restrict_finiteIndex hc hx.T_mul
      (Subgroup.inclusion (GK_antitone (e.trans ef)))
end Exponential
end OAI.NumberTheory.Transcendence
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Lift.Letters ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix
open scoped Kronecker
variable (P : Config)
set_option synthInstance.maxSize 1024 in
public instance _inst_fin_labels (m : ℕ) : Fintype (P.Labels m) := inferInstance
set_option synthInstance.maxSize 1024 in
public instance _inst_dec_labels (m : ℕ) : DecidableEq (P.Labels m) := inferInstance
set_option synthInstance.maxSize 1024 in
public instance _inst_fin_state (m : ℕ) : Fintype (P.State m) := inferInstance
set_option synthInstance.maxSize 1024 in
public instance _inst_dec_state (m : ℕ) : DecidableEq (P.State m) := inferInstance
set_option synthInstance.maxSize 1024 in
public instance _inst_fin_shell (m : ℕ) : Fintype (P.Shell m) := inferInstance
set_option synthInstance.maxSize 1024 in
public instance _inst_dec_shell (m : ℕ) : DecidableEq (P.Shell m) := inferInstance
set_option synthInstance.maxSize 1024 in
public instance _inst_fin_model : Fintype P.Model := inferInstance
set_option synthInstance.maxSize 1024 in
public instance _inst_dec_model : DecidableEq P.Model := inferInstance
public structure Addr where
  i : P.B.Island
  k : P.B.Slot
  c : P.B.Col
public instance : Finite P.Addr :=
  Finite.of_injective (fun d => (d.i, d.k, d.c)) (by rintro ⟨⟩ ⟨⟩; simp)
public abbrev Addr.Arg {P : Config} (d : P.Addr) := P.B.Arg d.i
variable (m : ℕ) (E : P.B.W → ℂ) (σ : P.Gal)
variable (d : P.Addr) (a : d.Arg) (b : Bool)
public def pos := P.B.pos d.i d.k
public def coeff : P.B.Row → P.B.I d.i → ℤ :=
  signed b (fun r j => (a (r,d.c) j).val)
public def dirX := P.x d.i d.k (P.coeff d a b)
public def insertY {R : Type*} [Zero R] (v : P.V → R) : P.L.YDir R :=
  .of fun j c => if c = d.c then v j else 0
public def dirY := signed b (P.insertY d P.e)
public def aim := P.insertY d P.w
lemma coeff_lt (r j) : (P.coeff d a b r j).natAbs < P.B.U := by
  cases b <;> simp [coeff]
lemma dirX_true : P.dirX d a true = -P.dirX d a false := P.x_neg _ _ _
lemma dirY_true : P.dirY d true = -P.dirY d false := rfl
section
variable {R : Type*} [CommRing R]
lemma cast_insertY (v) :
    (Matrix.map (P.insertY d v) (Int.castRingHom R)) = P.insertY d ((Int.castRingHom R ∘ v)) := by
  ext
  simp [insertY]
lemma mul_insertY (A : Matrix P.V P.V R) (v) :
    A * P.insertY d v = P.insertY d (A *ᵥ v) := by
  ext j c
  by_cases h : c = d.c
  · simp [mul_apply, insertY, h, mulVec, dotProduct]
  · simp [mul_apply, insertY, h]
lemma linear_dirY (g : GL P.s.ι R) :
    (AGL.sym P.s.d (AGL.linear g)).val * (Matrix.map (P.dirY d b) (Int.castRingHom R)) =
      (Matrix.map (P.dirY d b) (Int.castRingHom R)) := by
  cases b
  · rw [dirY, signed_false, cast_insertY, mul_insertY, linear_e]
  · rw [dirY, signed_true, Matrix.map_neg, Matrix.mul_neg, cast_insertY,
      mul_insertY, linear_e]
    simp
end
lemma move_dirY :
    (P.move false).val * P.dirY d b = signed b (P.aim d) := by
  cases b <;> simp [dirY, aim] <;> rw [mul_insertY, move_e]
lemma response_aim (r : P.B.Reads d.i) :
    P.response P.home d.i (P.coeff d a false) (P.aim d) r =
      Instructions.colPhase P.κ d.i d.c a r := by
  rw [response, Fintype.prod_prod_type, Fintype.prod_eq_single d.c]
  swap
  · intro c hc
    have hz : (P.aim d).col c = 0 := by ext; simp [aim, insertY, hc]
    simp [echo, hz, arg_zero, Function.comp_def]
  have hw : (P.aim d).col d.c = P.w := by ext; simp [aim, insertY]
  simp only [echo, hw, arg_w_mod, freq_home, Units.val_one, one_mul]
  have map_sum (s : Finset P.B.Row) (f : P.B.Row → P.Zn) :
      ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.stdAddChar (f i) := by
    induction s using Finset.induction_on <;> simp [*, AddChar.map_add_eq_mul]
  rw [Instructions.colPhase, Finset.mul_sum, map_sum]
  refine Finset.prod_congr rfl fun i _ => congrArg _ ?_
  rw [dotProduct_smul]
  simp [dotProduct, coeff, mul_comm]
public inductive Letter
  | X : Bool → Letter
  | Y : Bool → Letter
  | H : Bool → Letter
public instance : Finite Letter :=
  Finite.of_surjective (Sum.elim Letter.X (Sum.elim Letter.Y Letter.H)) (by
    rintro (_|_|_)
    · exact ⟨.inl _, rfl⟩
    · exact ⟨.inr (.inl _), rfl⟩
    · exact ⟨.inr (.inr _), rfl⟩)
public def word : List Letter :=
  [.X true, .H false, .Y true, .H true,
   .X false, .H false, .Y false, .H true]
lemma word_length : word.length = 8 := rfl
public def play {M : Type*} [Monoid M] (g : Letter → M) := (word.map g).prod
lemma play_eq {M : Type*} [Monoid M] (g : Letter → M) :
    play g = g (.X true) * (g (.H false) * g (.Y true) * g (.H true)) *
      (g (.X false) * (g (.H false) * g (.Y false) * g (.H true))) := by
  simp [play, word, mul_assoc]
lemma play_count (r : ℝ) : (word.map (fun _ => r)).sum = 8 * r := by
  rw [List.map_const', word_length, List.sum_replicate]; simp
public abbrev GateMat (m : ℕ) (R : Type*) := Matrix (P.State m) (P.State m) R
public abbrev ModelMat (m : ℕ) := Matrix (P.Labels m) (P.Labels m) ℂ
public abbrev Decoder (m : ℕ) := Coord (P.Labels m) (P.State m) ℂ
public def cmd (motion : Bool → P.GateMat m ℂ) : Letter → P.GateMat m ℂ
  | .X b => (P.sys E σ).X (P.F m σ) (P.dirX d a b)
  | .Y b => (P.sys E σ).Y (P.F m σ) (P.dirY d b)
  | .H b => motion b
public def refMotion := (P.sys E 1).refH (P.move b) (P.jump m b)
lemma excited :
    P.refMotion m E false * (P.sys E 1).Y (P.F m 1) (P.dirY d b) * P.refMotion m E true =
      (P.sys E 1).Y (P.F m 1) (signed b (P.aim d)) := by
  rw [refMotion, refMotion, move_true, jump_true,
    System.refH_Y_inv _ _ _ _ _ (fun j => P.F_jump j false), move_dirY]
lemma ref_exact :
    play (P.cmd m E 1 d a (P.refMotion m E)) =
      (P.sys E 1).Z (P.Spine m) (P.dirX d a false * P.aim d) := by
  rw [play_eq]
  simp only [cmd]
  rw [excited, excited, signed_true, signed_false, dirX_true, System.commutator]
public abbrev parade := reindex (P.relabel m) (P.relabel m) (α := ℂ)
public abbrev decoder
    (g : Coord (P.State m) (P.Model × P.Shell m) ℂ) : P.Decoder m :=
  g.symm.reindex (P.relabel m) (.refl _)
lemma decode
    (g : Coord (P.State m) (P.Model × P.Shell m) ℂ) (A : P.GateMat m ℂ) :
    (P.decoder m g).change (P.decoder m g) A = P.parade m (g.symm.change g.symm A) :=
  g.symm.reindex_change g.symm (P.relabel m) (.refl _) (P.relabel m) (.refl _) A
public def refPlan : P.ModelMat m :=
  diagonal fun z => Instructions.colPhase P.κ d.i d.c a (P.B.reads P.pad d.i d.k z.1)
lemma refPlan_eq :
    P.refPlan m d a =
      P.parade m (blockDiagonal fun _ =>
        P.diagResponse P.home d.i d.k (P.coeff d a false) (P.aim d)) := by
  ext x y
  obtain ⟨⟨u,s⟩, rfl⟩ := (P.relabel m).surjective x
  obtain ⟨⟨v,t⟩, rfl⟩ := (P.relabel m).surjective y
  simp only [refPlan, diagonal_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, parade,
    reindex_apply, submatrix_apply, Equiv.symm_apply_apply, blockDiagonal_apply, diagResponse,
    response_aim]
  simp only [and_comm (a := u = v), ite_and]
  rfl
variable {E}
public def refDecoder (hE : P.Sep E) : P.Decoder m :=
  P.decoder m (Coord.blockDiagonal fun _ => P.sonde hE P.home)
lemma ref_decodes (hE : P.Sep E) (h : P.Hits d.i d.k (P.coeff d a false) (P.aim d)) :
    RankErr P.fee
      ((P.refDecoder m hE).change (P.refDecoder m hE)
        (play (P.cmd m E 1 d a (P.refMotion m E))))
      (P.refPlan m d a) := by
  rw [ref_exact, refDecoder, decode, refPlan_eq]
  apply RankErr.reindex
  rw [blockDiagonal_symm, System.Z, Coord.blockDiagonal_change]
  exact RankErr.blockDiagonal fun _ => P.sense hE P.home _ _ _ _ h
end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arc.Short ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arc
open Matrix MatrixApprox Curves Kernel Groups Filter
open Real (exp)
open scoped Matrix.Norms.Operator
variable {ι : Type} [DecidableEq ι] [Fintype ι]
namespace Terrain.Moderate
variable {gr : ι → ℕ} {C H R : ℝ}
variable {A : Finset ℂ} {S : Type} [Fintype S] {T : Terrain ι S A}
variable {x y : U A} {q : πpath x y} {N : ℕ}
private lemma tr_list (h : T.Moderate gr C H) (hR : 1 ≤ R)
    (hq : Short R N q) (u : T.F x) :
    ∃ l : List (Matrix ι ι ℂ), l.length = N ∧
      l.prod = (T.tr q u).val ∧
      ∀ M ∈ l, M.BlockUnitriangular gr ∧ MatSmall (C * R) M := by
  induction hq with
  | refl =>
    exact ⟨[], rfl, by rw [h.refl_tr]; rfl, by simp⟩
  | @step _ y z q _ he ih =>
    rw [h.trans_tr]
    obtain ⟨l, hl, hq, hb⟩ := ih
    refine ⟨(T.tr (direct y z) (T.act q u)).val :: l, by simp [hl], by simp [hq], ?_⟩
    intro M hM
    rcases List.mem_cons.mp hM with rfl | hM
    · exact ⟨h.upper .., h.tr_small _ hR (he.mono (by positivity)
        (by linarith only [Real.add_one_le_exp R]))⟩
    · exact hb M hM
private def trBound (ι : Type) [Fintype ι] (C R : ℝ) (N : ℕ) : ℝ :=
  Fintype.card ι * (1 + N * (Fintype.card ι * exp (C * R))) ^ Fintype.card ι
private lemma tr_le (h : T.Moderate gr C H) (hR : 1 ≤ R)
    (hq : Short R N q) (u : T.F x) :
    ‖(T.tr q u).val‖ ≤ trBound ι C R N := by
  obtain ⟨l, hl, e, hb⟩ := h.tr_list hR hq u
  rw [← e, trBound]
  apply opNorm_le_card (by positivity)
  simpa [hl] using entry_norm_prod_le l (Real.exp_pos _).le (fun _ h => (hb _ h).1)
    (fun _ h => (hb _ h).2)
end Terrain.Moderate
open Terrain.Moderate
private lemma isSmall_of_le {g : GL ι ℤ} {b : ℕ}
    (h : ‖(GeneralLinearGroup.map (Int.castRingHom ℂ) g).val‖ ≤ b)
    (h' : ‖(GeneralLinearGroup.map (Int.castRingHom ℂ) g)⁻¹.val‖ ≤ b) :
    IsSmall b g := by
  intro v
  have e : ‖glEntries (GeneralLinearGroup.map (Int.castRingHom ℂ) g) v‖ ≤ b := by
    rcases v with ⟨_|_,i,j⟩
    · exact (entry_le_opNorm _ i j).trans h
    · exact (entry_le_opNorm _ i j).trans h'
  rw [← Nat.cast_le (α := ℝ)]
  simpa [glEntries_map] using e
private lemma norm_three {B M : ℝ} {L R T : GL ι ℂ}
    (hL : ‖L.val‖ ≤ B) (hR : ‖R.val‖ ≤ B) (hT : ‖T.val‖ ≤ M) :
    ‖(L * T * R).val‖ ≤ B * M * B := by
  have hB := (norm_nonneg _).trans hL
  have hM := (norm_nonneg _).trans hT
  rw [Units.val_mul, Units.val_mul]
  exact (norm_mul_le ..).trans <| mul_le_mul
    ((norm_mul_le ..).trans <| mul_le_mul hL hT (norm_nonneg _) hB)
    hR (norm_nonneg _) (by positivity)
lemma eventually_matches_small {t : Transition ι}
    (ht : {g | ∃ σ, t.valid σ ∧ (g = t.src.period σ ∨ g = t.dst.period σ)}.Finite)
    (C R D : ℝ) (hR : 1 ≤ R) :
    ∀ᶠ c : ℕ in atTop, ∀ b : ℕ, 2 ≤ b →
      ∀ {S : Type} [Fintype S] {A H} {T : Terrain ι S A} (_ : T.Moderate t.grade C H)
        {x y} {n : ℕ} [NeZero n] {a : Sheet ι n → T.F x} {a' : Sheet ι n → T.F y}
        {p : πpath x y} {σ} (_ : t.valid σ) {g},
          Short R ⌈(D*b)^20⌉₊ p → T.Match a a' t σ p g → IsSmall (b^c) g := by
  obtain ⟨B,hB⟩ := (ht.image (fun g => max ‖g.val‖ ‖g⁻¹.val‖)).bddAbove
  have hpow : PowBound (fun x => B * trBound ι C R ⌈(D*x)^20⌉₊ * B) (fun x => x) := by
    unfold trBound
    exact ((PowBound.const B).mul ((PowBound.const _).mul
      (((PowBound.const 1).add (((((PowBound.const D).mul PowBound.arg).pow 20).ceil).mul
        (PowBound.const _))).pow _))).mul (PowBound.const B)
  filter_upwards [hpow.bound] with c hc b hb
  intro S _ A H T h x y n _ a a' p σ hσ g hp hm
  obtain ⟨hs, hs'⟩ := max_le_iff.mp (hB ⟨_, ⟨σ,hσ,.inl rfl⟩, rfl⟩)
  obtain ⟨hd, hd'⟩ := max_le_iff.mp (hB ⟨_, ⟨σ,hσ,.inr rfl⟩, rfl⟩)
  specialize hc (b : ℝ) (by exact_mod_cast hb)
  rw [← Nat.cast_pow] at hc
  have eq : GeneralLinearGroup.map (Int.castRingHom ℂ) g =
      (t.dst.period σ)⁻¹ * T.tr p (a 1) * t.src.period σ := by
    rw [hm.matrix, Transition.dR]
    simp [mul_assoc]
  apply isSmall_of_le
  · rw [eq]
    exact (norm_three hd' hs (h.tr_le hR hp _)).trans hc
  · rw [eq, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, ← h.tr_inv, ← _root_.mul_assoc]
    exact (norm_three hs' hd (h.tr_le hR hp.symm _)).trans hc
end OAI.NumberTheory.Transcendence.Arc
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Drive.Fixed ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Drive.Affine
open Matrix MatrixApprox
variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
    {n N A p c m : ℕ} [NeZero N] {J : Type} [DecidableEq J] [Fintype J]
    {b : ι → ℕ} {Q : Prop} {x y : Vertex K ι}
public structure Fixed (x : Vertex K ι) (v : ι → ℤ) : Prop where
  dR : x.P.val *ᵥ (fun i => (v i : ℂ)) = fun i => (v i : ℂ)
  gal (N : ℕ) [NeZero N] (σ : GK K) :
    (x.galMod N σ).val *ᵥ (fun i => (v i : ZMod N)) = fun i => (v i : ZMod N)
variable {v : ι → ℤ}
lemma Fixed.smul (h : Fixed x v) (z : ℤ) : Fixed x (z • v) := by
  have e (R : Type) [CommRing R] : (fun i => ((z • v) i : R)) = z • (fun i => (v i : R)) := by
    ext
    simp
  exact ⟨by rw [e, mulVec_smul, h.dR], fun N _ σ => by rw [e, mulVec_smul, h.gal]⟩
lemma Fixed.shift_dR (h : Fixed x v) :
    x.dR (AGL.shift v) = AGL.map (Int.castRingHom _) (AGL.shift v) := by
  rw [Vertex.dR_shift, h.dR, AGL.map_shift]
  rfl
lemma Fixed.shift_step (h : Fixed x v) (σ : GK K) (u : AGL ι (ZMod N)) :
    step N (AGL.shift v) (Affine.gal N x σ u) = Affine.gal N x σ (step N (AGL.shift v) u) := by
  let g := AGL.linear (x.galMod N σ)
  let f := AGL.map (Int.castRingHom (ZMod N)) (AGL.shift v)
  change f * (g * u) = g * (f * u)
  have he : g * f * g⁻¹ = f := by
    unfold f g
    rw [AGL.map_shift, AGL.conj_shift, AGL.lin_linear]
    exact congrArg AGL.shift (h.gal N σ)
  rw [← mul_assoc, ← mul_assoc, (mul_inv_eq_iff_eq_mul.mp he)]
variable {d : ℕ} {ρ : AGL ι ℂ →* Matrix J J ℂ}
lemma Fixed.exact_gate (h : Fixed x v)
    (F : Plan K ι n N)
    (hρ : SmallRep d ρ) {H : ℝ}
    (hs : MatSmall H (ρ (x.dR (AGL.shift v)))) :
    ∃ M : Matrix (F.deck.State m J) (F.deck.State m J) qbar,
      M.map qbar.val = aimed ρ (F.station x) (F.station x) m (F.cmd (AGL.shift v)) ∧
      Covariant (F.station x) (F.station x) M ∧
      ∀ (w : Arith.Emb qbar) i j, w.abv (M i j) ≤ Real.exp (w.arch H) := by
  classical
  let g := AGL.shift v
  obtain ⟨r, hr⟩ := hρ.integral g
  rw [← h.shift_dR] at hr
  let M : Matrix (F.deck.State m J) (F.deck.State m J) qbar :=
    Matrix.of fun ((h', b'), j') ((h, b), j) =>
      if h' = (F.cmd g).2 h ∧ b' = b then (r j' j : qbar) else 0
  refine ⟨M, ?_, ?_, ?_⟩
  · apply Matrix.ext
    rintro ⟨⟨_, _⟩, j'⟩ ⟨⟨_, _⟩, j⟩
    rw [aimed_apply]
    simp only [M, of_apply, map_apply]
    split
    · rw [map_intCast]
      exact congrFun (congrFun hr j') j
    · exact map_zero _
  · rintro σ ⟨⟨u', b'⟩, j'⟩ ⟨⟨u, b⟩, j⟩
    let G : Equiv.Perm F.deck.H := Affine.gal N x σ
    change _ = M ((G u', b'), j') ((G u, b), j)
    simp only [M, of_apply, apply_ite (σ : GQ), map_intCast, map_zero]
    refine if_congr (and_congr ?_ Iff.rfl) rfl rfl
    have he : (F.cmd g).2 (G u) = G ((F.cmd g).2 u) := h.shift_step σ u
    rw [he]
    exact G.injective.eq_iff.symm
  · rintro w ⟨⟨_, _⟩, j'⟩ ⟨⟨_, _⟩, j⟩
    simp only [M, of_apply]
    split
    · apply w.abv_intCast_le
      rw [← Complex.norm_intCast]
      rw [← hr] at hs
      exact hs j' j
    · rw [map_zero]; positivity
lemma short_shift (b : ι → ℕ) {L : ℕ} (hL : 1 ≤ L) (hv : ∀ i, (v i).natAbs ≤ L) :
    Short b L (AGL.shift v) := by
  refine ⟨AGL.shift_mem_upper .., ?_, hv⟩
  intro i j
  by_cases h : i = j <;> simp [one_apply, h, hL]
lemma Fixed.deploy (hv : Fixed x v) (i : ι) :
    Deploy b Q x x (fun a => AGL.shift (a i • v)) := by
  obtain ⟨t, ht⟩ := (Set.finite_range (fun i => (v i).natAbs)).bddAbove
  have bound {B : ℕ} {z : ℤ} (hz : z.natAbs ≤ B) (j : ι) :
      ((z • v) j).natAbs ≤ t * B := by
    rw [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul, Nat.mul_comm]
    exact Nat.mul_le_mul (ht (Set.mem_range_self j)) hz
  refine ⟨1, fun p hp => ⟨t+2, by omega, ?_⟩⟩
  intro N A _ _ _
  refine ⟨0, fun _ => rfl, ?_⟩
  intro J _ _ ρ d m H s _ hρ _ n F stable e
  have size (a : Cube ι A) : MatSmall ((m:ℝ)-1) (ρ (x.dR (AGL.shift (a.1 i • v)))) := by
    rw [(hv.smul _).shift_dR, AGL.map_shift]
    refine (hρ.bound_shift (by positivity) ?_).mono (s.shift_room le_rfl le_rfl)
    intro j
    rw [Function.comp_apply, Int.coe_castRingHom, Complex.norm_intCast,
      ← Int.cast_abs, ← Nat.cast_natAbs]
    apply le_trans _ (Real.add_one_le_exp _)
    apply le_trans _ (le_add_of_nonneg_right zero_le_one)
    exact_mod_cast bound (a.2 i) j
  choose M mapM cov htM using (fun a => (hv.smul _).exact_gate (m := m) F hρ (size a))
  refine e.atom M cov ?_ size ?_ ?_
  · have hm : (1 : ℝ) ≤ m := by exact_mod_cast e.m_one
    exact ⟨_, (Arith.Emb.Budget.arch (sub_nonneg.mpr hm)).mono
      ((sub_le_self _ zero_le_one).trans e.cost), fun w a => htM a w⟩
  · intro a
    rw [mapM, sub_self]
    exact MatSmall.zero
  · intro a B hB hBA ha
    rw [mapM]
    have hs : Short b (B^(t+2)) (AGL.shift (a.1 i • v)) := by
      refine short_shift _ (Nat.one_le_pow _ _ (by omega)) fun j => ?_
      exact (bound (ha i) j).trans ((two_pow_expand t hB).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))
    exact (Plan.supported_aimed hs).erase hp hB hBA stable
      ((Near.refl _ _).mono (by positivity) le_rfl)
lemma Deploy.shift_add {w u : (ι → ℤ) → ι → ℤ}
    (hw : Deploy b Q x x (fun a => AGL.shift (w a)))
    (hu : Deploy b Q x x (fun a => AGL.shift (u a))) :
    Deploy b Q x x (fun a => AGL.shift (w a + u a)) := by
  simp_rw [AGL.shift_add]
  exact hw.mul hu
public def directions (b : ι → ℕ) (Q : Prop) (x : Vertex K ι) : Submodule ℤ (ι → ℤ) where
  carrier := {v | ∀ (i : ι) (z : ℤ), Deploy b Q x x (fun a => AGL.shift (a i • z • v))}
  zero_mem' := by
    intro i z
    simp only [smul_zero, AGL.shift_zero]
    exact Deploy.one
  add_mem' := by
    intro v w hv hw i z
    simp_rw [smul_add]
    exact Deploy.shift_add (hv i z) (hw i z)
  smul_mem' := by
    intro c v hv i z
    simpa only [mul_smul] using hv i (z*c)
lemma Fixed.direction (hv : Fixed x v) :
    v ∈ directions b Q x :=
  fun i z => (hv.smul z).deploy i
lemma direction_transport {g : GL ι ℤ}
    (hf : Deploy b Q y x (fun _ => AGL.linear g))
    (hr : Deploy b Q x y (fun _ => AGL.linear g⁻¹))
    (hv : v ∈ directions b Q x) :
    g.val *ᵥ v ∈ directions b Q y := by
  intro i z
  simpa only [map_inv, AGL.conj_shift, AGL.lin_linear, mulVec_smul] using
    (hf.mul (hv i z)).mul hr
lemma ready_of_directions (h : directions b Q x = ⊤) : x.Ready Q := by
  apply Deploy.ready (b := b)
  have aux (s : Finset ι) :
      Deploy b Q x x (fun a => AGL.shift (∑ i ∈ s, Pi.single i (a i))) := by
    induction s using Finset.induction_on with
    | empty =>
      simp_rw [Finset.sum_empty, AGL.shift_zero]
      exact Deploy.one
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      refine Deploy.shift_add (w := fun a => Pi.single i (a i)) ?_ ih
      have he : Pi.single i 1 ∈ directions b Q x := by rw [h]; trivial
      simpa only [one_smul, ← Pi.single_smul, smul_eq_mul, mul_one] using he i 1
  simpa only [Finset.univ_sum_single] using aux Finset.univ
end OAI.NumberTheory.Transcendence.Drive.Affine
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Drive.Step ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Matrix Groups MatrixApprox Arc Curves.Continuation
open scoped Kronecker
variable {ι : Type} [DecidableEq ι] [Fintype ι]
namespace AGL
variable {S : Type} [CommRing S]
public def spectator (g : AGL ι S) : ι → S := g⁻¹.offset
lemma spectator_left (f : GL ι S) (g : AGL ι S) :
    (linear f * g).spectator = g.spectator := by
  simp [spectator, ← map_inv]
public def splitLeft : AGL ι S ≃ GL ι S × (ι → S) where
  toFun g := (g.lin, g.spectator)
  invFun p := (⟨p.1⁻¹, p.2⟩ : AGL ι S)⁻¹
  left_inv g := by
    apply inv_injective
    simp only [inv_inv]
    rfl
  right_inv p := by simp [spectator]
lemma eq_left_mul (f : GL ι S) (h g : AGL ι S) :
    h = linear f * g ↔ h.lin = f * g.lin ∧ h.spectator = g.spectator := by
  rw [← splitLeft.injective.eq_iff, Prod.ext_iff]
  simp [splitLeft, spectator_left]
end AGL
namespace Drive
variable {K : IntermediateField ℚ ℂ} {J : Type} [DecidableEq J] [Fintype J]
    {d : ℕ} {ρ : AGL ι ℂ →* Matrix J J ℂ}
lemma SmallRep.exists_test (h : SmallRep d ρ) (grade : ι → ℕ) :
    ∃ p, Test grade d p ∧ ∀ g, run p g = ρ (AGL.linear g) := by
  have hp (i j) : Representable glEntries d (fun g => ρ (AGL.linear g) i j) := by
    apply ((smallRep_iff.mp h).2 i j).restrict AGL.linear
    rintro (x|x|x|x)
    · exact .inr (.inr ⟨(false, _, _), fun _ => rfl⟩)
    · exact .inr (.inr ⟨(true, _, _), fun _ => rfl⟩)
    · exact .inl fun _ => rfl
    · exact .inl (fun _ => by rw [AGL.coord, ← map_inv]; rfl)
  choose P hdeg hnorm hP using hp
  let p := Matrix.of P
  have hr (g) : run p g = ρ (AGL.linear g) := by
    ext i j
    rw [run_apply]
    exact hP i j g
  exact ⟨p, ⟨hdeg, hnorm, h.card, by simp [hr], fun _ _ _ _ => by simp [hr]⟩, hr⟩
namespace Affine
public structure EndpointMatch (x : Vertex K ι) (src : Arc.Endpoint ι) : Prop where
  period : src.period 1 = x.P
  orient (σ : GK K) (N : ℕ) [NeZero N] : src.orient σ N = x.galMod N σ
public structure Fits (b : ι → ℕ) (y x : Vertex K ι) (t : Transition ι) : Prop where
  field : t.K ≤ K
  valid : t.valid 1
  src : EndpointMatch x t.src
  dst : EndpointMatch y t.dst
  delta : (t.delta : ℂ) ∈ t.K
  upper : ∀ g ∈ t.moves 1, g.val.BlockUnitriangular b
variable {n N m : ℕ} [NeZero N]
    {x y : Vertex K ι} {t : Transition ι} {b : ι → ℕ}
    (F : Plan K ι n N)
lemma EndpointMatch.orient_one {src : Arc.Endpoint ι} (h : EndpointMatch x src) :
    src.orient 1 N = 1 := by simpa using h.orient 1 N
lemma Fits.step_iff (ht : Fits b y x t) (g : GL ι ℤ) (u' u : AGL ι (ZMod N)) :
    u' = step N (AGL.linear g) u ↔
      u'.lin = t.step 1 N g * u.lin ∧ u'.spectator = u.spectator := by
  change u' = AGL.map (Int.castRingHom _) (AGL.linear g) * u ↔ _
  rw [AGL.map_linear, AGL.eq_left_mul]
  simp [Transition.step, ht.src.orient_one, ht.dst.orient_one]
lemma Fits.relative_eq (ht : Fits b y x t) (g : GL ι ℤ) :
    relative (F.station y) (F.station x) (AGL.linear g) = AGL.linear (t.dR 1 g) := by
  rw [relative, AGL.map_linear, Transition.dR, ht.src.period, ht.dst.period,
    map_mul, map_mul, map_inv]
  rfl
public def Plan.split :
    F.deck.State m J ≃ Index ι N J m × (ι → ZMod N) :=
  (prodRightComm ..).trans <|
  (Equiv.prodCongr
    ((Equiv.prodCongr AGL.splitLeft (.refl _)).trans (prodRightComm ..))
    (.refl _)).trans (prodRightComm ..)
public def Plan.lift {S : Type} [Zero S] (M : Matrix (Index ι N J m) (Index ι N J m) S) :
    Matrix (F.deck.State m J) (F.deck.State m J) S :=
  withSpectator F.split M
omit [DecidableEq J] [Fintype J] in
lemma Plan.lift_apply {S : Type} [Zero S] (M : Matrix (Index ι N J m) (Index ι N J m) S)
    (u' : AGL ι (ZMod N)) (b' j') (u : AGL ι (ZMod N)) (b j) :
    F.lift M ((u', b'), j') ((u, b), j) =
      if u'.spectator = u.spectator then M ((u'.lin, j'), b') ((u.lin, j), b) else 0 :=
  withSpectator_apply ..
namespace Fits
variable {p : Poly ι J}
lemma lift_simultaneous (ht : Fits b y x t) (hp : ∀ g, run p g = ρ (AGL.linear g))
    (g : GL ι ℤ) :
    F.lift (simultaneous t 1 N p g ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) =
      aimed ρ (F.station y) (F.station x) m (F.cmd (AGL.linear g)) := by
  classical
  apply Matrix.ext
  rintro ⟨⟨u', r'⟩, j'⟩ ⟨⟨u, r⟩, j⟩
  rw [Plan.lift_apply, aimed_apply]
  change _ = if u' = step N (AGL.linear g) u ∧ r' = r then
    ρ (relative (F.station y) (F.station x) (AGL.linear g)) j' j else 0
  rw [ht.relative_eq]
  simp only [kroneckerMap_apply, simultaneous, of_apply, one_apply, ht.step_iff, hp]
  split_ifs <;> simp_all
lemma lift_support (ht : Fits b y x t) (hp : ∀ g, run p g = ρ (AGL.linear g))
    {s S : ℕ} (hs : s ≤ S) {M : Matrix (Index ι N J m) (Index ι N J m) ℂ}
    (h : M ∈ allowed m m
      (simultaneous t 1 N p '' {g | g ∈ t.moves 1 ∧ IsSmall s g})) :
    F.Supported ρ b y x S (F.lift M) := by
  rintro ⟨(u' : AGL ι _), r'⟩ ⟨(u : AGL ι _), r⟩
  by_cases hu : u'.spectator = u.spectator
  · have he : Mobile.Layout.blk (F.lift M) (u', r') (u, r) =
        M.submatrix (fun j => ((u'.lin, j), r')) (fun j => ((u.lin, j), r)) := by
      ext
      rw [Mobile.Layout.blk_apply, Plan.lift_apply, if_pos hu]
      rfl
    rw [he]
    refine Submodule.span_mono ?_ (allowed_register h _ _ _ _)
    rintro _ ⟨g, ⟨⟨hg, hg'⟩, he⟩, rfl⟩
    refine ⟨AGL.linear g, ⟨⟨?_, ?_, ?_⟩, (ht.step_iff ..).mpr ⟨he, hu⟩⟩, ?_⟩
    · exact ht.upper g hg
    · exact fun i j => (hg' (false,i,j)).trans hs
    · simp
    · simp only [hp, ht.relative_eq]
  · rw [show Mobile.Layout.blk (F.lift M) (u', r') (u, r) = 0 by
      ext
      rw [Mobile.Layout.blk_apply, Plan.lift_apply, if_neg hu]
      rfl]
    exact Submodule.zero_mem _
variable {k c a : ℕ} {h h' : Hol ι}
lemma lift_square_covariant (ht : Fits b y x t)
    (R : Realization t h h' k c N a m) (hh : Light t c h) (hh' : Light t c h') :
    Covariant (F.station y) (F.station x) (F.lift (R.square p)) := by
  rintro σ ⟨⟨(u' : AGL ι _), r'⟩, j'⟩ ⟨⟨(u : AGL ι _), r⟩, j⟩
  change _ = F.lift (R.square p) ((AGL.linear (y.galMod N σ) * u', r'), j')
    ((AGL.linear (x.galMod N σ) * u, r), j)
  rw [Plan.lift_apply, Plan.lift_apply, AGL.spectator_left, AGL.spectator_left]
  split
  · rw [AGL.lin_mul, AGL.lin_mul, AGL.lin_linear, AGL.lin_linear,
      ← ht.src.orient, ← ht.dst.orient]
    exact congrFun (congrFun
      (R.square_invariant (p := p) hh hh' ht.delta ⟨σ, GK_antitone ht.field σ.property⟩)
      ((u'.lin, j'), r')) ((u.lin, j), r)
  · exact map_zero _
end Fits
end Affine
end Drive
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Instructions.Obstruction ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Instructions
open Probe Braid Readout MatrixApprox
namespace Model
variable {B : Board} (M : Model B)
public abbrev Raw := Matrix M.State M.State qbar
public abbrev Gate := Matrix M.Mark M.Mark ℂ
theorem rank_le :
    cap B * M.rank ≤ (B.s : ℝ)^(-2000000 : ℤ) * Nat.card M.State := by
  rw [rank, ← mul_div_assoc, Nat.card_eq_fintype_card, zpow_neg,
      zpow_ofNat, inv_mul_eq_div, div_le_div_iff₀ rate_pos (pow_pos bs_pos _),
      mul_comm (cap B), mul_assoc, cap, ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ bs_one (by decide)) (Nat.cast_nonneg _)
theorem refCost_le :
    M.refCost (cap B) - prec M.D ≤ -(M.D ^ (0.9 : ℝ)) := by
  rw [refCost, share, ← div_div, mul_div_cancel₀ _ cap_pos.ne']
  linarith [M.h.prec_lower, M.h.fee_one]
theorem mCost_le :
    M.mCost (cap B) ≤ (B.s : ℝ)^100 * M.D :=
  sub_le_self _ (zero_le_one.trans M.h.fee_one) |>.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ bs_one (by decide)) M.h.Dpos.le)
public def glue (a : B.Ia → ZMod B.n) (b : B.Ib → ZMod B.n) : Register B
  | none, c, i => a (c,i)
  | some j, c, i => b ⟨j,c,i⟩
theorem glue_vals (r : Register B) : glue (valsA r) (valsB r) = r := by
  funext i
  cases i <;> rfl
public def group {t : ℕ} (e : B.Slot → B.Sig ≃ Register B × Fin t) :
    M.Mark ≃ Slots B (M.C.Aux × M.C.Spine × M.J × Fin t) where
  toFun
    | ((s,a,z),j) =>
      let r := e j.2 s
      (valsA r.1, valsB r.1, a, z, j, r.2)
  invFun
    | (x,y,a,z,j,u) => (((e j.2).symm (glue x y, u), a, z), j)
  left_inv := by
    rintro ⟨⟨s,a,z⟩, j⟩
    simp [glue_vals]
  right_inv := by
    rintro ⟨x,y,a,z,j,u⟩
    simp
    exact ⟨rfl,rfl⟩
public def rename {T : Type} [Fintype T] (e : M.Mark ≃ T) (G : M.C.Basis) (n : ℕ) :
    Coord T M.State ℂ := (Coord.perm ℂ e).comp (M.gauge G n)
public def refNear (n : ℕ) (A : M.Raw) (f : Register B → ℂ) : Prop :=
  Near (cap B * M.rank) (M.refCost (cap B) - prec M.D)
    (M.transform refEmb M.basis 0 n A) (M.diag f)
theorem ref_rename {T : Type} [Fintype T] [DecidableEq T] (e : M.Mark ≃ T)
    {n : ℕ} {A : M.Raw} {f : Register B → ℂ} (h : M.refNear n A f)
    {d : T → ℂ} (hd : ∀ m, f (M.visible m) = d (e m)) :
    Near ((B.s : ℝ)^(-2000000 : ℤ) * Nat.card M.State) (-(M.D ^ (0.9 : ℝ)))
      ((M.rename e M.basis n).change (M.rename e M.basis 0) (A.map refEmb))
      (Matrix.diagonal d) := by
  have he : Matrix.reindex e e (M.diag f) = Matrix.diagonal d := by
    ext
    simp [diag, Matrix.diagonal_apply, hd]
  rw [← he, rename, rename, Coord.comp_change, Coord.perm_change]
  exact (Near.reindex h e e).mono M.rank_le M.refCost_le
set_option synthInstance.maxSize 512 in
theorem reference {A : B.RailA → M.Raw} {C : B.RailB → M.Raw}
    (ha : ∀ x, M.refNear 0 (A x) (M.phaseA x))
    (hc : ∀ y, M.refNear B.ib (C y) (M.phaseB y)) :
    Reference B (rootPhase M.κ) M.D
      (fun x => (A x).map refEmb) (fun y => (C y).map refEmb) := by
  obtain ⟨t, _, he⟩ := M.uniform
  choose e he using he
  have hr (m : M.Mark) : M.visible m = (e m.2.2 m.1.1).1 :=
    funext fun i => (he _ _ i).symm
  let g := M.rename (M.group e) M.basis
  refine ⟨_, inferInstance, inferInstance, g 0, g 0, g B.ib,
    fun x => M.ref_rename _ (ha x) ?_, fun y => M.ref_rename _ (hc y) ?_⟩
  all_goals intro m; rw [hr]; rfl
public def saving (s : M.Save) {X : Type} (mode : Mode) (n : ℕ)
    (A : X → M.Raw) : Prop :=
  (∀ x, MatSmall (M.mCost (cap B)) (M.transform s.emb s.basis 0 n (A x))) ∧
  ∃ clean : X → M.Gate,
    M.Ports s.pad mode (cap B * bandwidth B) clean ∧
    ∀ x, Near (cap B * M.rank) (M.mCost (cap B) - rate B * M.D)
      (M.transform s.emb s.basis 0 n (A x)) (clean x)
theorem untransform_small (s : M.Save) {n : ℕ} (hn : n ≤ B.ib)
    {A : M.Raw}
    (h : MatSmall (M.mCost (cap B)) (M.transform s.emb s.basis 0 n A)) :
    MatSmall ((B.s : ℝ)^200 * M.D) (A.map s.emb) := by
  have h' := h.change (M.gauge_small s.small hn).symm
    (M.gauge_small s.small (Nat.zero_le _)).symm
  rw [transform, Coord.symm_change_change] at h'
  refine h'.mono ?_
  unfold mCost
  linarith only [M.log_mark, M.h.tiny_D, M.h.fee_D, M.h.D_one,
    mul_le_mul_of_nonneg_right M.h.cap_extra M.h.Dpos.le]
public def renamed (s : M.Save) := M.rename M.shuffle s.basis
theorem untransform_near (s : M.Save) {n : ℕ} (hn : n ≤ B.ib)
    {A : M.Raw} {C : M.Gate}
    (h : Near (cap B * M.rank) (M.mCost (cap B) - rate B * M.D)
      (M.transform s.emb s.basis 0 n A) C) :
    Near ((B.s : ℝ)^(-2000000 : ℤ) * Nat.card M.State)
      (-((B.s : ℝ)^2000000 * M.D))
      (A.map s.emb)
      ((M.renamed s n).inv * M.relabel C * (M.renamed s 0).mat) := by
  have h' := h.change (M.gauge_small s.small hn).symm
    (M.gauge_small s.small (Nat.zero_le _)).symm
  rw [transform, Coord.symm_change_change] at h'
  have eq : (M.gauge s.basis n).symm.change (M.gauge s.basis 0).symm C =
      (M.renamed s n).symm.change (M.renamed s 0).symm (M.relabel C) := by
    rw [← Coord.change_eq_iff]
    unfold renamed rename
    rw [Coord.comp_change, Coord.change_symm_change, Coord.perm_change]
    rfl
  rw [eq] at h'
  refine h'.mono M.rank_le ?_
  unfold mCost
  linarith only [M.log_mark, M.h.tiny_D, M.h.fee_D, M.h.D_one,
    mul_le_mul_of_nonneg_right M.h.margin M.h.Dpos.le]
theorem save (s : M.Save) (hs : B.Masked s.pad)
    {A : B.RailA → M.Raw} {C : B.RailB → M.Raw}
    (ha : M.saving s .front 0 A)
    (hc : M.saving s .back B.ib C) :
    Readout.Save B M.D
      (fun x => (A x).map s.emb) (fun y => (C y).map s.emb) := by
  obtain ⟨mask, hv, hf, hb⟩ := hs
  obtain ⟨ha, a, pa, ra⟩ := ha
  obtain ⟨hc, c, pc, rc⟩ := hc
  have hz := Nat.zero_le B.ib
  refine ⟨fun x => M.untransform_small s hz (ha x),
    fun y => M.untransform_small s le_rfl (hc y),
    B.Sig, M.Aux, M.Spine, B.Slot, inferInstance, inferInstance, inferInstance,
    Prod.fst, mask, M.h.logCard_sig, ?_, hv,
    fun x => M.relabel (a x), fun y => M.relabel (c y),
    M.renamed s 0, M.renamed s 0, M.renamed s B.ib, ?_, ?_,
    fun x => M.untransform_near s hz (ra x),
    fun y => M.untransform_near s le_rfl (rc y)⟩
  · rw [logCard_prod]
    exact (add_le_add le_rfl M.valid.aux_size).trans M.h.memory_last
  · simp only [Ports] at pa
    exact (pa.mono M.h.port_last).relax (fun _ _ h => h)
      (fun _ _ _ h => hf _ _ _ h)
  · simp only [Ports] at pc
    exact (pc.mono M.h.port_last).relax (fun _ _ h => h)
      (fun _ _ _ h => funext fun i => funext fun k => hb i k _ _ h)
theorem save_often {A : B.RailA → M.Raw} {C : B.RailB → M.Raw}
    (ha : ∀ s, M.saving s .front 0 A) (hc : ∀ s, M.saving s .back B.ib C) :
    Arith.Often (1 / B.s) (fun σ => Readout.Save B M.D
      (fun x => (A x).map (fun z => (σ z : ℂ))) (fun y => (C y).map (fun z => (σ z : ℂ)))) := by
  refine M.valid.saving.mono le_rfl ?_
  rintro σ ⟨hfix, hraw, pad, G, hp, hg, hcol⟩
  let s : M.Save :=
    ⟨refEmb.comp σ.toRingEquiv.toRingHom, G, pad,
      congrArg (fun z : qbar => (z : ℂ)) hfix, hg, hraw, hcol⟩
  exact M.save s hp (ha s) (hc s)
theorem size : logCard M.State ≤ M.D ^ (0.0001 : ℝ) := by
  rw [logCard, Nat.card_eq_fintype_card, ← fee]
  linarith [M.log_state]
end Model
open Filter Model
theorem NoColumn.assemblyStep (stop : Readout.NoApprox) : NoColumn := by
  unfold Readout.NoApprox at stop
  unfold NoColumn
  filter_upwards [stop, eventually_ge_atTop 10000] with s hs hsize
  rintro B rfl hB β w
  have large : Large B := ⟨hB, by exact_mod_cast hsize⟩
  have hu := eventually_all.mpr (fun κ : (ZMod B.n)ˣ =>
    hs B rfl hB _ (rootPhase_inj κ) (rootPhase_norm κ))
  filter_upwards [hu, large.ready β w] with D hd hr
  intro C hv
  obtain ⟨P,hp⟩ := hr
  obtain ⟨pad,κ,G,h1,h2,h3⟩ := hv.reference
  let M : Model B := ⟨β,w,D,P,hp,C,hv,pad,κ,G,h1,h2,h3⟩
  obtain ⟨_,a,ha,ra,sa⟩ := M.runA
  obtain ⟨_,b,hb,rb,sb⟩ := M.runB
  have : NeZero P := M.nz_P
  exact hd M.κ M.State M.size a b
    (ha.mono M.mCost_le).affineHeight_le
    (hb.mono M.mCost_le).affineHeight_le
    (M.reference ra rb)
    (M.save_often sa sb)
end OAI.NumberTheory.Transcendence.Exponential.Instructions
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.GM.Galois ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.GM
open Matrix Complex PadicLogarithms
variable [CurveTopo] [Perfect] [FreeLine]
section
variable {k : Type} [Field k] {ι : k →+* ℂ}
  {b : PathBasis (Sol ι (R k)) Unit} {ℓ : ℂ}
theorem transport_map
    (B : FinEt k (R k)) (n : ℕ) [NeZero n] (r : B)
    (hr : r ^ n = algebraMap (R k) B (t k))
    {x y : Sol ι B} (h : Aligned b (B.proj ι x) (B.proj ι y) ℓ)
    (p : ProPath x y) :
    y r = x r * (exp (ℓ / n) *
      (tateChar n (b.proBetti (ZMod n) 1 (p.map (B.proj ι)) [()]) : ℂ)) := by
  induction p using ProPath.induction with
  | closed =>
    refine isClosed_eq continuous_const <| continuous_const.mul (continuous_const.mul ?_)
    exact (continuous_of_discreteTopology
      (f := fun a => (tateChar n a : ℂ))).comp ((Series.continuous_get [()]).comp (b.continuous_proBetti.comp (ProPath.continuous_map (B.proj ι))))
  | of p =>
    induction p using Path.Homotopic.Quotient.ind with
    | mk γ =>
      have H := root_transport (γ.map (B.proj ι).continuous) n
        (fun s => γ s r) ((Sol.continuous_apply _).comp γ.continuous) (fun s => by
          rw [← map_pow, hr]; rfl)
      rw [γ.target, γ.source, h.log_eq] at H
      rw [H, ProPath.map_of, b.proBetti_of,
        ← b.map_betti (Int.castRingHom (ZMod n)), Series.map_apply,
        Int.coe_castRingHom, coe_tateChar_intCast, ← exp_add]
      rw [add_div, add_comm]
      rfl
theorem Aligned.transport {x y : Sol ι (R k)} (h : Aligned b x y ℓ)
    (B : FinEt k (R k)) (n : ℕ) [NeZero n] (r : B)
    (hr : r ^ n = algebraMap (R k) B (t k))
    (p : ProPath x y) (u : B.Fiber x) :
    B.tr p u r = u r * (exp (ℓ / n) *
      (tateChar n (b.proBetti (ZMod n) 1 p [()]) : ℂ)) := by
  obtain ⟨q, hq⟩ := (B.tr_eq_iff p u _).mp rfl
  have hu : Aligned b (B.proj ι (B.point u)) (B.proj ι (B.point (B.tr p u))) ℓ := by
    simpa [B.proj_point]
  have e := transport_map B n r hr hu q
  rw [hq, b.proBetti_cast] at e
  exact e
omit [CurveTopo] [Perfect] [FreeLine] in
theorem exists_finEt [CharZero k] (ι : k →+* ℂ) (n : ℕ) [NeZero n] :
    ∃ (B : FinEt k (R k)) (r : B), r ^ n = algebraMap (R k) B (t k) ∧
      ∃ u : B.Fiber ((base k).extend ι), u r = 1 := by
  obtain ⟨A, r, hr, q, hq⟩ := exists_root_cover k n
  let B : FinEt k (R k) := {carrier := A}
  refine ⟨B, r, hr, B.fiberEquiv _ ⟨q.extend ι, ?_⟩, ?_⟩
  · apply ext ι
    change ι (q A.t) = _
    simp [← hr, hq]
  · change ι (q r) = 1
    simp [hq]
theorem Aligned.conj_transport [CharZero k] {y : Sol ι (R k)}
    (h : Aligned b ((base k).extend ι) y ℓ)
    {p p' : ProPath ((base k).extend ι) y} {σ : Gal(ℂ/ℚ)} (hp : ProPath.GalRel σ p p')
    (n : ℕ) [NeZero n] :
    σ (exp (ℓ / n) * (tateChar n (b.proBetti (ZMod n) 1 p [()]) : ℂ)) =
      exp (ℓ / n) * (tateChar n (b.proBetti (ZMod n) 1 p' [()]) : ℂ) := by
  obtain ⟨B, r, hr, u, hu⟩ := exists_finEt ι n
  have e := hp.tr B (Sol.Conj.conj σ hp.source u) r
  erw [h.transport B n r hr, h.transport B n r hr, Sol.conj_apply, hu, map_one,
    one_mul, one_mul] at e
  exact e
end
variable [ProGalois] {K : IntermediateField ℚ ℂ} [NumberField K] {ι : Type*}
    (L : LogData K ι) (i : ι)
variable {y : Sol (RingHom.id K) (R K)}
    {b : PathBasis (Sol (algebraMap K ℂ) (R K)) Unit}
    (h : Aligned b ((base K).extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ)) (L.ell i))
include h in
theorem proBetti_gal (n : ℕ) [NeZero n] (σ : GK K)
    (p : ProPath ((base K).extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ))) :
    b.proBetti (ZMod n) 1 (ProPath.galK (base K) y σ p) [()] =
      (modCyc n σ).val * b.proBetti (ZMod n) 1 p [()] + L.kum n σ i := by
  have e := h.conj_transport (ProPath.galK_rel (base K) y σ p (galRes_liftGQ _)) n
  rw [← L.coe_root, map_mul, liftGQ_apply, liftGQ_apply, L.gal_root,
    gal_tateChar] at e
  apply injective_tateChar
  refine mul_left_cancel₀ (L.root_ne_zero n i) ?_
  rw [add_comm, AddChar.map_add_eq_mul, ← mul_assoc]
  exact Subtype.ext e.symm
include h in
theorem gal_matrix (n : ℕ) [NeZero n] (σ : GK K) :
    (GeneralLinearGroup.map (ZHat.mod n) (b.gal 1 (base K) y σ)).val =
      Matrix.reindex wordEquiv wordEquiv !![(modCyc n σ).val, L.kum n σ i; 0, 1] := by
  apply b.matrix_ext_pro ((base K).extend _) (y.extend _)
  intro p
  rw [b.map_gal_proBetti _ _ _ (ZHat.continuous_mod _)]
  funext w
  rw [mulVec, dotProduct, sumWord]
  have H (q : ProPath ((base K).extend _) (y.extend _)) : b.proBetti (ZMod n) 1 q [] = 1 :=
    b.aug_proBetti (R := ZMod n) (n := 1) q
  cases w using casesWord <;> simp [Series.coeff_eq, proBetti_gal L i h, H]
theorem exists_frame (h : L.alpha i = 1 → L.ell i = 0) :
    ∃ F : PathFrame K (R K) Unit,
      F.x = base K ∧ F.yc (t K) = L.alpha i ∧ F.ω = forms K ∧
      (F.vertex 1).P = (matrix (L.ell i)).P ∧
      ∀ (n : ℕ) [NeZero n] (σ : GK K),
        (GeneralLinearGroup.map (ZHat.mod n) ((F.vertex 1).gal σ)).val =
          Matrix.reindex wordEquiv wordEquiv !![(modCyc n σ).val, L.kum n σ i; 0, 1] := by
  let j := algebraMap K ℂ
  let x := base K
  let z : K := ⟨_, L.mem i⟩
  have hz : z ≠ 0 :=
    fun e => L.alpha_ne_zero i (Subtype.ext (congrArg j e))
  let y := pt (RingHom.id K) z hz.isUnit
  have hx : x.extend j (t K) = 1 := by simp [x]
  have hy : y.extend j (t K) = L.alpha i := by simp [y, j, z]
  obtain ⟨b, hb⟩ := exists_aligned (x := x.extend j) (y := y.extend j)
    (ℓ := L.ell i) (by rw [L.exp_ell, hx, hy, div_one])
    (fun e => h (Subtype.ext (by rw [← hy, ← e, hx]; rfl)))
  exact ⟨⟨x, y, b, forms K, poleDlog_basis (puncture K) j⟩, rfl, hy, rfl, hb, gal_matrix L i hb⟩
end OAI.NumberTheory.Transcendence.Curves.GM
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Proofs.LogarithmIndependence ===
section
section
theorem OAI.NumberTheory.Transcendence.Curves.Shrinking.assembled :
    OAI.NumberTheory.Transcendence.Curves.Shrinking :=
  @OAI.NumberTheory.Transcendence.Curves.Shrinking.assemblyStep
theorem OAI.NumberTheory.Transcendence.Curves.FreeCurve.assembled :
    OAI.NumberTheory.Transcendence.Curves.FreeCurve :=
  @OAI.NumberTheory.Transcendence.Curves.FreeCurve.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Shrinking.assembled)
theorem OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity :=
  @OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity.assemblyStep
    (@OAI.NumberTheory.Transcendence.Arith.TransferLaws.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assembled)
theorem OAI.NumberTheory.Transcendence.Exponential.ME.HeightInput.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ME.HeightInput :=
  @OAI.NumberTheory.Transcendence.Exponential.ME.HeightInput.assemblyStep
theorem OAI.NumberTheory.Transcendence.Exponential.ME.LWEstimates.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ME.LWEstimates :=
  @OAI.NumberTheory.Transcendence.Exponential.ME.LWEstimates.assemblyStep
theorem OAI.NumberTheory.Transcendence.Exponential.ME.LWSeparation.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ME.LWSeparation :=
  @OAI.NumberTheory.Transcendence.Exponential.ME.LWSeparation.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.ME.HeightInput.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.ME.LWEstimates.assembled)
end
end

namespace OAI.Exp
public def _m15 : Prop := OAI.NumberTheory.Transcendence.Exponential.ME.LWSeparation ∧ OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity
end OAI.Exp

namespace OMA.R_Exponentials_two_pow_three_pow_transcendental_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.Exp._m15
def H2 : Prop := OAI.Exp._m1 → OAI.Exp._m2 → OAI.Exp._m3 → OAI.Exp._m4 → OAI.Exp._m5 → OAI.Exp._m6 → OAI.Exp._m7 → OAI.Exp._m8 → OAI.Exp._m9 → OAI.Exp._m10 → OAI.Exp._m11 → OAI.Exp._m12 → OAI.Exp._m13 → OAI.Exp._m14 → OAI.Exp._m15 → ∀ (ι : Type) (ℓ : ι → ℂ), (∀ i, Complex.exp (ℓ i) ∈ algebraicClosure ℚ ℂ) → LinearIndependent ℚ ℓ → AlgebraicIndependent (algebraicClosure ℚ ℂ) ℓ

theorem main : H1 → H2 → OMA.R_Exponentials_two_pow_three_pow_transcendental_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hm10 hm11 hm12 hm13 hm14 => h2 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hm10 hm11 hm12 hm13 hm14 h1

end OMA.R_Exponentials_two_pow_three_pow_transcendental_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
