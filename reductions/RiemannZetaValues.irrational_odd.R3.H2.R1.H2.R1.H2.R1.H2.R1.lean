import OMAReductions.R_RiemannZetaValues_irrational_odd_R3_H2_R1_H2_R1_H2_R1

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

-- === MOD: OAI.NumberTheory.Transcendence.Deep.Lisse.Affine ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open CategoryTheory AlgebraicGeometry TensorProduct
variable {X : Scheme.{0}}
variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
namespace OverPoint
public abbrev ofRing {K : Type} [Field K] [IsAlgClosed K] (t : R →+* K) :
    (Sp R).GeomPt := .of (Sp.map t)
public def rv (x : (Sp R).GeomPt) : R →+* x.Ω := Sp.pre x.hom
variable (x : (Sp R).GeomPt)
@[simp] theorem map_rv : Sp.map x.rv = x.hom := Sp.map_pre _
@[simp] theorem rv_ofRing {K : Type} [Field K] [IsAlgClosed K] (t : R →+* K) :
    (ofRing t).rv = t := Sp.pre_map t
theorem rv_push (f : S →+* R) :
    (x.push (Sp.map f)).rv = x.rv.comp f := by
  apply Function.LeftInverse.injective Sp.pre_map
  simp [Sp.map_comp]
public def ps : PrimeSpectrum R := x.center
theorem ps_mem_basicOpen (r : R) :
    x.ps ∈ PrimeSpectrum.basicOpen r ↔ x.rv r ≠ 0 := by
  rw [PrimeSpectrum.mem_basicOpen, ps, center, ← map_rv]
  generalize (default : Sp x.Ω) = p
  let q : PrimeSpectrum x.Ω := p
  change x.rv r ∉ q.asIdeal ↔ _
  have h : q = ⟨⊥, inferInstance⟩ := Subsingleton.elim ..
  rw [h]; rfl
theorem ps_surjective : Function.Surjective (ps (R := R)) := center_surjective
end OverPoint
open OverPoint
theorem rv_ext_idem {s t : R} (hs : IsIdempotentElem s) (ht : IsIdempotentElem t)
    (h : ∀ x : (Sp R).GeomPt, x.rv s = x.rv t) : s = t := by
  suffices e : (⟨s, hs⟩ : {s : R // IsIdempotentElem s}) = ⟨t, ht⟩ from congrArg Subtype.val e
  apply PrimeSpectrum.isIdempotentElemEquivClopens.injective
  ext p
  obtain ⟨x, rfl⟩ := ps_surjective p
  exact (x.ps_mem_basicOpen s).trans (by rw [h]; exact (x.ps_mem_basicOpen t).symm)
namespace EtSite
theorem of_clopen {P : X.GeomPt → Prop} (h : (EtSite X).Clopen P) :
    ∃ s : Set X, IsClopen s ∧ ∀ x, P x ↔ x.center ∈ s := by
  let s : Set X := {x | P (ofPoint x)}
  have key (x : X.GeomPt) : ∀ᶠ y in nhds x.center, P x ↔ y ∈ s := by
    obtain ⟨U, t, ht⟩ := h x
    filter_upwards [U.hom.isOpenMap.isOpen_range.mem_nhds ⟨_, t.apply_center_up⟩] with y hy
    exact ht (ofPoint y) (((ofPoint y).nonempty_lift_iff U.hom).mpr (by simpa)).some
  refine ⟨s, And.symm ⟨isOpen_iff_mem_nhds.mpr ?_, isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_)⟩,
    fun x => (key x).self_of_nhds⟩
  · intro x hx
    simpa using (key (ofPoint x)).mono (fun _ e => e.mp hx)
  · intro x hx
    change ∀ᶠ y in nhds x, y ∉ s
    change ¬P (ofPoint x) at hx
    simpa using (key (ofPoint x)).mono (fun _ e => mt e.mpr hx)
theorem preconnected (X : Scheme.{0}) [PreconnectedSpace X] :
    (EtSite X).Preconnected := by
  intro P h
  obtain ⟨s, hs, h⟩ := of_clopen h
  suffices ∀ x y, P x → P y from fun x y => ⟨this x y, this y x⟩
  rintro x y
  rw [h, h]
  intro hx
  rw [hs.eq_univ ⟨_, hx⟩]
  trivial
open scoped Classical in
theorem of_clopen_affine {P : (Sp R).GeomPt → Prop} (h : (EtSite (Sp R)).Clopen P) :
    ∃ e : R, IsIdempotentElem e ∧ ∀ x, x.rv e = if P x then 1 else 0 := by
  obtain ⟨s, hs, h⟩ := of_clopen h
  obtain ⟨e, he, hs⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen (R := R) hs
  refine ⟨e, he, fun x => ?_⟩
  have hh : P x ↔ x.rv e ≠ 0 := (h x).trans <| by
    change x.ps ∈ (s : Set (PrimeSpectrum R)) ↔ _
    rw [hs]
    exact x.ps_mem_basicOpen e
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (he.map x.rv) with H|H <;> simp [hh, H]
end EtSite
namespace Sheets
theorem IsLocal.clopen_eq {S : Site} {M : S.pt → Type*} {a : Sheets M}
    (ha : a.IsLocal) {s t : ∀ x, M x} (hs : a.Global s) (ht : a.Global t) :
    S.Clopen (fun x => s x = t x) := by
  intro x
  obtain ⟨U, y, e, he⟩ := ha.frame x
  have h := ((hs U).near_eq (e.good (s x)) (x := y) (by simp [he])).and
    ((ht U).near_eq (e.good (t x)) (x := y) (by simp [he]))
  obtain ⟨V, z, f, -, h⟩ := h
  exact ⟨V, z, fun p w => by dsimp; rw [(h p w).1, (h p w).2, Equiv.apply_eq_iff_eq]⟩
end Sheets
namespace OverPoint
variable [Algebra R S]
public def liftSol (x : (Sp R).GeomPt) :
    x.Lift (Sp.map (algebraMap R S)) ≃ Sol x.rv S where
  toFun t := ⟨t.up.rv, fun r => by
    have h : t.up.rv.comp (algebraMap R S) = x.rv := by
      apply Function.LeftInverse.injective Sp.pre_map
      rw [Sp.map_comp, map_rv, map_rv]
      exact t.fac
    exact DFunLike.congr_fun h r⟩
  invFun u := ⟨Sp.map u.toRingHom, by
    have h : u.toRingHom.comp (algebraMap R S) = x.rv := RingHom.ext u.commutes
    rw [← Sp.map_comp, h, map_rv]⟩
  left_inv t := Lift.ext t.up.map_rv
  right_inv u := Sol.ext (by have := DFunLike.congr_fun (Sp.pre_map u.toRingHom); exact this)
end OverPoint
variable {I : Type} [Finite I] {D : I → Type} [∀ i, CommRing (D i)] [∀ i, Algebra R (D i)]
namespace Sol
variable {K : Type*} [CommRing K] [IsDomain K] {σ : R →+* K}
theorem pi_bijective : Function.Bijective
    (fun p : (i : I) × Sol σ (D i) => p.2.comp (Pi.evalAlgHom R D p.1)) := by
  classical
  constructor
  · rintro ⟨i, u⟩ ⟨j, v⟩ h
    have h' (a : ∀ i, D i) : u (a i) = v (a j) := by
      have := DFunLike.congr_fun h a; exact this
    obtain rfl : i = j := by
      by_contra! ne
      simpa [ne.symm] using h' (Pi.single i 1)
    congr
    apply Sol.ext; intro a
    simpa using h' (Pi.single i a)
  · intro u
    obtain ⟨i, q, h⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq ⟨RingHom.ker u.toRingHom,
      RingHom.ker_isPrime _⟩
    let f := Pi.evalRingHom D i
    have ker : RingHom.ker f ≤ RingHom.ker u.toRingHom := by
      rw [← show q.asIdeal.comap f = RingHom.ker u.toRingHom from congrArg PrimeSpectrum.asIdeal h]
      apply Ideal.ker_le_comap
    let g := f.liftOfSurjective (Function.surjective_eval _) ⟨_, ker⟩
    have hg (a : ∀ i, D i) : g (a i) = u a := by
      have hh : g.comp f = u.toRingHom := RingHom.liftOfSurjective_comp ..
      have := DFunLike.congr_fun hh a; exact this
    exact ⟨⟨i, g, fun r => (hg (algebraMap R _ r)).trans (u.commutes r)⟩, Sol.ext hg⟩
public def ofPi : (Σ i, Sol σ (D i)) ≃ Sol σ (∀ i, D i) :=
  Equiv.ofBijective _ pi_bijective
@[simp]
theorem ofPi_symm_eval (i : I) (u : Sol σ (D i)) :
    ofPi.symm (u.comp (Pi.evalAlgHom R D i)) = ⟨i, u⟩ :=
  ofPi.symm_apply_apply ⟨i, u⟩
end Sol
namespace EtSite
variable [Algebra R S]
theorem etale_iff : Etale (Sp.map (algebraMap R S)) ↔ Algebra.Etale R S :=
  HasRingHomProperty.Spec_iff.trans RingHom.etale_algebraMap
variable [Algebra.Etale R S]
public abbrev affine (R S : Type) [CommRing R] [CommRing S] [Algebra R S] [Algebra.Etale R S] :
    (Sp R).EtChart :=
  ⟨Sp S, Sp.map (algebraMap R S), etale_iff.mpr inferInstance⟩
variable [Algebra R A] [Algebra R B] [Algebra.Etale R A] [Algebra.Etale R B]
public def affineMap (f : A →ₐ[R] B) : affine R B ⟶ affine R A :=
  ⟨Sp.map f.toRingHom, by
    change Sp.map f.toRingHom ≫ Sp.map (algebraMap R A) = Sp.map (algebraMap R B)
    rw [← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext f.commutes)⟩
theorem liftSol_res {x : (Sp R).GeomPt} (u : x.Lift (affine R B).hom) (f : A →ₐ[R] B) :
    x.liftSol (u.res (affineMap f)) = (x.liftSol u).comp f := by
  have := DFunLike.congr_fun (u.up.rv_push f.toRingHom)
  exact Sol.ext this
theorem sp_etale : Etale (Sp.map (algebraMap R S)) := (affine R S).prop
local instance _mtInst_67 : ∀ {R S : Type} [inst : CommRing.{0} R] [inst_1 : CommRing.{0} S] [inst_2 : Algebra.{0, 0} R S] [Algebra.Etale.{0, 0} R S], AlgebraicGeometry.Etale.{0} (AlgebraicGeometry.Sp.map.{0} (Algebra.algebraMap.{0, 0} R S)) := @_root_.OAI.NumberTheory.Transcendence.EtSite.sp_etale
theorem hasSol [Module.FaithfullyFlat R S] (x : (Sp R).GeomPt) : Nonempty (Sol x.rv S) :=
  ((x.nonempty_lift_iff (affine R S).hom).mpr
    (PrimeSpectrum.comap_surjective_of_faithfullyFlat (B := S) x.ps)).map x.liftSol
end EtSite
namespace Sheets
open EtSite
local instance _mtInst_68 : ∀ {R S : Type} [inst : CommRing.{0} R] [inst_1 : CommRing.{0} S] [inst_2 : Algebra.{0, 0} R S] [Algebra.Etale.{0, 0} R S], AlgebraicGeometry.Etale.{0} (AlgebraicGeometry.Sp.map.{0} (Algebra.algebraMap.{0, 0} R S)) := @_root_.OAI.NumberTheory.Transcendence.EtSite.sp_etale
variable {M : (EtSite (Sp R)).pt → Type*} {a : Sheets M}
variable [Algebra R S] [Algebra.Etale R S] [Algebra R A] [Algebra.Etale R A]
public def AffGood (a : Sheets M) (s : ∀ x : (Sp R).GeomPt, Sol x.rv S → M x) : Prop :=
  a.Good (U := affine R S) (fun x t => s x (x.liftSol t))
variable {s t : ∀ x : (Sp R).GeomPt, Sol x.rv S → M x}
theorem AffGood.res (hs : a.AffGood s) (f : S →ₐ[R] A) :
    a.AffGood (fun x u => s x (u.comp f)) :=
  (Good.res hs (affineMap f)).congr fun _ _ => congrArg _ (liftSol_res _ _)
open scoped Classical in
theorem AffGood.equalizer (hs : a.AffGood s) (ht : a.AffGood t) (ha : a.IsLocal) :
    ∃ e : S, IsIdempotentElem e ∧
      ∀ (x : (Sp R).GeomPt) (u : Sol x.rv S), u e = if s x u = t x u then 1 else 0 := by
  let V := affine R S
  let f := OverSite.map (@Etale) EtField.sp V.hom
  have h {v : ∀ x : (Sp R).GeomPt, Sol x.rv S → M x} (hv : a.AffGood v) :
      (f.pullSheets a).Global (fun y => v _ ((f y).liftSol (y.taut V.hom))) :=
    fun U => f.pull_good (OverSite.taut_global V U) hv
  obtain ⟨e, he, H⟩ := of_clopen_affine ((ha.pull f).clopen_eq (h hs) (h ht))
  refine ⟨e, he, fun x u => ?_⟩
  obtain ⟨u, rfl⟩ := x.liftSol.surjective u
  induction x, u using Lift.induction with
  | taut y => exact H y
variable [∀ i, Algebra.Etale R (D i)]
theorem AffGood.pi {v : ∀ x : (Sp R).GeomPt, Sol x.rv (∀ i, D i) → M x}
    (h : ∀ i, a.AffGood (fun x u => v x (u.comp (Pi.evalAlgHom R D i)))) :
    a.AffGood v := by
  apply a.locality
  intro x w
  obtain ⟨⟨i, u⟩, eq⟩ := Sol.pi_bijective.surjective (x.liftSol w)
  obtain ⟨y, rfl⟩ := x.liftSol.surjective u
  refine ⟨_, y, affineMap (Pi.evalAlgHom R D i), x.liftSol.injective
    ((liftSol_res _ _).trans eq), ?_⟩
  exact Good.congr (h i) fun p z => congrArg (v p) (liftSol_res _ _).symm
theorem AffGood.glue (v : ∀ (i : I) (x : (Sp R).GeomPt), Sol x.rv (D i) → M x)
    (h : ∀ i, a.AffGood (v i)) :
    ∃ w : ∀ x : (Sp R).GeomPt, Sol x.rv (∀ i, D i) → M x, a.AffGood w ∧
      ∀ i x u, w x (u.comp (Pi.evalAlgHom R D i)) = v i x u := by
  refine ⟨fun x u => (fun p : Σ i, Sol x.rv (D i) => v p.1 x p.2)
    (Sol.ofPi.symm u), ?_, ?_⟩
  · apply pi
    intro i
    exact Good.congr (h i) fun x t => by dsimp; rw [Sol.ofPi_symm_eval]
  · intro i x u; dsimp; rw [Sol.ofPi_symm_eval]
public structure AffFrame (a : Sheets M) (S : Type) [CommRing S] [Algebra R S] [Algebra.Etale R S]
    (J : Type*) where
  equiv (x : (Sp R).GeomPt) (u : Sol x.rv S) : J ≃ M x
  good (i : J) : a.AffGood (fun x u => equiv x u i)
variable {J : Type*}
public instance : CoeFun (a.AffFrame S J) (fun _ => ∀ x, Sol x.rv S → (J ≃ M x)) :=
  ⟨AffFrame.equiv⟩
public def Frame.affine (f : a.Frame (EtSite.affine R S) J) : a.AffFrame S J where
  equiv x u := f x (x.liftSol.symm u)
  good i := (f.good i).congr (fun _ _ => by simp)
public def AffFrame.frame (f : a.AffFrame S J) : a.Frame (affine R S) J :=
  ⟨fun x u => f x (x.liftSol u), f.good⟩
public def AffFrame.pi (f : ∀ i, a.AffFrame (D i) J) : a.AffFrame (∀ i, D i) J where
  equiv x u := (f (Sol.ofPi.symm u).1) x (Sol.ofPi.symm u).2
  good j := AffGood.pi (fun i => Good.congr ((f i).good j) fun x t => by
    dsimp; rw [Sol.ofPi_symm_eval])
private theorem affine_refinement (U : (Sp R).EtChart) (p : U.left) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C) (_ : Algebra.Etale R C)
      (g : affine R C ⟶ U), p ∈ Set.range g.left := by
  suffices h : ∃ (C : CommRingCat) (f : Spec C ⟶ U.left), Etale f ∧ p ∈ Set.range f by
    obtain ⟨C, f, hf, hp⟩ := h
    let i : Sp C ⟶ U.left := f
    have : Etale i := hf
    let := (Sp.pre (i ≫ U.hom)).toAlgebra
    have w : i ≫ U.hom = Sp.map (algebraMap R C) := (Sp.map_pre _).symm
    have : Algebra.Etale R C := etale_iff.mp (w ▸ inferInstanceAs (Etale (i ≫ U.hom)))
    exact ⟨C, _, _, this, ⟨i, w⟩, hp⟩
  obtain ⟨i, hi⟩ := U.left.affineCover.exists_eq p
  have : Etale (U.left.affineCover.f i) := by infer_instance
  exact ⟨_, U.left.affineCover.f i, this, hi⟩
theorem IsLocal.affine_frame (ha : a.IsLocal)
    (e : ∀ x, Nonempty (J ≃ M x)) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S) (_ : Algebra.Etale R S)
      (_ : Module.FaithfullyFlat R S), Nonempty (a.AffFrame S J) := by
  have h (p : Sp R) :
      ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C) (_ : Algebra.Etale R C),
        p ∈ Set.range (affine R C).hom ∧ Nonempty (a.AffFrame C J) := by
    obtain ⟨x, rfl⟩ := center_surjective p
    obtain ⟨U, u, f, -⟩ := ha.frame x
    obtain ⟨C, _, _, _, g, y, hy⟩ := affine_refinement U u.up.center
    exact ⟨C, _, _, inferInstance, ⟨y, by rw [← g.w, Scheme.Hom.comp_apply, hy,
      Lift.apply_center_up]⟩, ⟨((f.res g).relabel (e x).some).affine⟩⟩
  choose C _ _ _ hp f using h
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover
    (fun p => Set.range (affine R (C p)).hom)
    (fun p _ => (affine R (C p)).hom.isOpenMap.isOpen_range.mem_nhds (hp p))
  refine ⟨∀ i : t, C i, inferInstance, inferInstance, inferInstance, ?_,
    ⟨.pi (fun i => (f i).some)⟩⟩
  apply Module.FaithfullyFlat.of_comap_surjective
  change Function.Surjective (affine R (∀ i : t, C i)).hom
  intro p
  obtain ⟨i, hi, y, hy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ p))
  let g := affineMap (Pi.evalAlgHom R (fun i : t => C i) ⟨i, hi⟩)
  exact ⟨g.left y, by rw [← Scheme.Hom.comp_apply, g.w]; exact hy⟩
theorem Lisse.affine_frame (ha : a.Lisse) [ConnectedSpace (PrimeSpectrum R)] :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S) (_ : Algebra.Etale R S)
      (_ : Module.FaithfullyFlat R S) (n : ℕ), Nonempty (a.AffFrame S (Fin n)) := by
  have : ConnectedSpace (Sp R) := inferInstanceAs (ConnectedSpace (PrimeSpectrum R))
  obtain ⟨p⟩ := (inferInstance : Nonempty (Sp R))
  let x := ofPoint p
  have := ha.finite x
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (M x)
  obtain ⟨S, _, _, _, _, h⟩ := ha.isLocal.affine_frame (fun y =>
    (Site.FPath.nonempty (preconnected _) x y).map fun g => e.symm.trans (g.tr ha))
  exact ⟨S, _, _, _, inferInstance, n, h⟩
variable [Module.FaithfullyFlat R S]
theorem AffFrame.lisse [Finite J] (f : a.AffFrame S J) : a.Lisse where
  isLocal := .of_frames (fun x => ⟨_, x.liftSol.symm (hasSol x).some, _, ⟨f.frame⟩⟩)
  finite x := Finite.of_equiv J (f x (hasSol x).some)
theorem AffFrame.compare {N : (EtSite (Sp R)).pt → Type*} {b : Sheets N}
    (f : a.AffFrame S J) (g : b.AffFrame S J)
    (h : ∀ x u v i j, f x u i = f x v j → g x u i = g x v j) :
    ∃ m : ∀ x, M x ≃ N x, a.Map b (fun x => m x) := by
  let u (x : (Sp R).GeomPt) : Sol x.rv S := (hasSol x).some
  refine ⟨fun x => (f x (u x)).symm.trans (g x (u x)), map_of_enough_germs fun x w => ?_⟩
  obtain ⟨i, rfl⟩ := (f x (u x)).surjective w
  exact ⟨_, x.liftSol.symm (u x), _, by simp, f.good i,
    Good.congr (g.good i) fun y _ => h _ _ _ _ _ (Equiv.apply_symm_apply _ _).symm⟩
end Sheets
namespace EtSite
public def sol (R A : Type) [CommRing R] [CommRing A] [Algebra R A] [Algebra.Etale R A] :
    Sheets (S := EtSite (Sp R)) (fun x => Sol x.rv A) :=
  ((EtSite (Sp R)).chart (affine R A)).reindex (fun x => x.liftSol)
variable [Algebra R A] [Algebra.Etale R A] [Algebra R S] [Algebra.Etale R S]
theorem affGood_sol : (sol R A).AffGood (fun _ u => u) :=
  (Sheets.map_reindex ..).good
theorem map_sol_iff {M : (EtSite (Sp R)).pt → Type*} {a : Sheets M}
    {f : ∀ x : (Sp R).GeomPt, Sol x.rv A → M x} :
    (sol R A).Map a f ↔ a.AffGood f := by
  refine ⟨fun h => h affGood_sol, fun h => ?_⟩
  exact Sheets.map_of_enough_germs fun x u => ⟨_, x.liftSol.symm u, _, by simp, affGood_sol, h⟩
theorem map_sol_comp (f : A →ₐ[R] S) :
    (sol R S).Map (sol R A) (fun _ u => u.comp f) :=
  map_sol_iff.mpr (affGood_sol.res f)
end EtSite
namespace EtSite
variable [Algebra R A] [Algebra R S]
variable {K : Type*} [CommRing K] {σ τ : R →+* K}
public def solCast (h : σ = τ) : Sol σ A ≃ Sol τ A where
  toFun x := x.ofEq h
  invFun x := x.ofEq h.symm
  left_inv _ := rfl
  right_inv _ := rfl
public def solEquiv (e : A ≃ₐ[R] S) : Sol σ S ≃ Sol σ A where
  toFun x := x.comp e.toAlgHom
  invFun x := x.comp e.symm.toAlgHom
  left_inv _ := Sol.ext (by simp)
  right_inv _ := Sol.ext (by simp)
public def solPi [IsDomain K] : I ≃ Sol σ (I → R) :=
  Equiv.trans (β := Σ _i : I, Sol σ R)
    { toFun i := ⟨i, σ, fun _ => rfl⟩
      invFun := Sigma.fst
      left_inv _ := rfl
      right_inv := by rintro ⟨i, u⟩; exact congrArg (Sigma.mk i) (Sol.ext fun r => (u.commutes r).symm) }
    Sol.ofPi
public def ofSplit [IsDomain K] (e : (S ⊗[R] A) ≃ₐ[S] (I → S)) (u : Sol σ S) :
    I ≃ Sol σ A :=
  ((solPi (σ := u.toRingHom)).trans (solEquiv e)).trans
    (Sol.tensorEquiv.trans (solCast (RingHom.ext u.commutes)))
theorem ofSplit_apply [IsDomain K] (e : (S ⊗[R] A) ≃ₐ[S] (I → S))
    (u : Sol σ S) (i : I) (a) :
    ofSplit e u i a = u (e (1 ⊗ₜ a) i) := rfl
variable [Algebra.Etale R A] [Algebra.Etale R S]
public def splitFrame (e : (S ⊗[R] A) ≃ₐ[S] (I → S)) :
    (sol R A).AffFrame S I where
  equiv _ u := ofSplit e u
  good i :=
    affGood_sol.res <|
      (Pi.evalAlgHom R (fun _ => S) i).comp <|
        (e.toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight
theorem lisse_sol [Module.Finite R A] [ConnectedSpace (PrimeSpectrum R)] :
    (sol R A).Lisse := by
  have := Module.FinitePresentation.of_finite_of_finitePresentation R A
  obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
  have h : Module.rankAtStalk (R := R) A = (Module.rankAtStalk A p : ℕ) := by
    ext q; simp only [Pi.natCast_apply, Nat.cast_id]
    exact Module.isLocallyConstant_rankAtStalk.apply_eq_of_preconnectedSpace q p
  obtain ⟨S, _, _, _, _, _, h⟩ := Algebra.IsFiniteSplit.exists_tensorProduct_of_etale h
  obtain ⟨_, ⟨e⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun S (S ⊗[R] A)
  exact (splitFrame e).lisse
end EtSite
namespace EtSite
variable [Algebra R S]
theorem idem_ext {a b : S} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (h : ∀ (x : (Sp R).GeomPt) (u : Sol x.rv S), u a = u b) : a = b :=
  rv_ext_idem ha hb fun y => h _ (_root_.OAI.NumberTheory.Transcendence.OverPoint.liftSol _ (y.taut _))
private theorem zero_cover {J : Type*} (e : J → S)
    (h : ∀ (x : (Sp R).GeomPt) (u : Sol x.rv S), ∃ i, u (e i) ≠ 0)
    (z : S) (hz : ∀ i, e i * z = 0) : z = 0 := by
  let K := LinearMap.ker (LinearMap.mulRight S z)
  have top : K = ⊤ := by
    by_contra hK
    obtain ⟨P, hp, le⟩ := Ideal.exists_le_maximal K hK
    obtain ⟨y, hy⟩ := ps_surjective ⟨P, inferInstance⟩
    have : ∃ i, y.rv (e i) ≠ 0 := h _ (liftSol _ (y.taut _))
    obtain ⟨i, hi⟩ := this
    rw [← y.ps_mem_basicOpen, hy, PrimeSpectrum.mem_basicOpen] at hi
    exact hi (le (hz i))
  have : (1 : S) ∈ K := top ▸ trivial
  simpa using (show 1 * z = 0 from this)
end EtSite
end OAI.NumberTheory.Transcendence
end
end
noncomputable section
namespace OAI.NumberTheory.Transcendence.Sheets
open AlgebraicGeometry TensorProduct EtSite
open scoped Classical
variable {R S D : Type} [CommRing R] [CommRing S] [CommRing D]
variable [Algebra R S] [Algebra R D]
variable {M : (EtSite (Sp R)).pt → Type*} {a : Sheets M}
namespace Descend
open Algebra.TensorProduct (includeLeft includeRight)
public structure Witness (τ : ∀ x : (Sp R).GeomPt, Sol x.rv D → M x) where
  E : D ⊗[R] D
  idem : IsIdempotentElem E
  detect (x : (Sp R).GeomPt) (u : Sol x.rv (D ⊗[R] D)) :
    u E = if τ x (u.comp ((includeLeft : D →ₐ[R] D ⊗[R] D))) = τ x (u.comp ((includeRight : D →ₐ[R] D ⊗[R] D))) then 1 else 0
  O : Type
  [ring : CommRing O]
  [algebra : Algebra R O]
  p : D →ₐ[R] O
  q : D →ₐ[R] O
  related (x : (Sp R).GeomPt) (u : Sol x.rv O) : τ x (u.comp p) = τ x (u.comp q)
  comm (z : D) (hz : p z = q z) : E * ((includeLeft : D →ₐ[R] D ⊗[R] D)) z = E * ((includeRight : D →ₐ[R] D ⊗[R] D)) z
variable {τ : ∀ x : (Sp R).GeomPt, Sol x.rv D → M x}
theorem witness [Algebra.Etale R D] (ha : a.IsLocal) (hτ : a.AffGood τ) :
    Nonempty (Witness τ) := by
  have : Algebra.Etale R (D ⊗[R] D) := .comp _ D _
  obtain ⟨E, he, detect⟩ := (hτ.res ((includeLeft : D →ₐ[R] D ⊗[R] D))).equalizer (hτ.res ((includeRight : D →ₐ[R] D ⊗[R] D))) ha
  let g := IsScalarTower.toAlgHom R (D ⊗[R] D) (Localization.Away E)
  refine ⟨⟨E, he, detect, Localization.Away E, g.comp ((includeLeft : D →ₐ[R] D ⊗[R] D)), g.comp ((includeRight : D →ₐ[R] D ⊗[R] D)), ?_, ?_⟩⟩
  · intro x u
    have h : IsUnit (g E) := IsLocalization.Away.algebraMap_isUnit E
    have h' : (u.comp g) E ≠ 0 := (h.map u).ne_zero
    rw [detect] at h'
    exact of_not_not fun h => h' (if_neg h)
  · intro z hz
    change algebraMap _ (Localization.Away E) (((includeLeft : D →ₐ[R] D ⊗[R] D)) z) = algebraMap _ _ (((includeRight : D →ₐ[R] D ⊗[R] D)) z) at hz
    obtain ⟨n, h⟩ := IsLocalization.Away.exists_of_eq E hz
    rw [← he.pow_succ_eq n, pow_succ', mul_assoc, mul_assoc, h]
namespace Witness
public instance _mtInst_69.{_w0} : {R D : Type} → [inst : CommRing.{0} R] → [inst_1 : CommRing.{0} D] → [inst_2 : Algebra.{0, 0} R D] → {M : OAI.NumberTheory.Transcendence.Site.pt.{1} (OAI.NumberTheory.Transcendence.EtSite (AlgebraicGeometry.Sp.{0} R)) → Type _w0} → {τ : (x : (AlgebraicGeometry.Sp.{0} R).GeomPt) → OAI.NumberTheory.Transcendence.Sol.{0, 0, 0} (OAI.NumberTheory.Transcendence.OverPoint.rv x) D → M x} → (self : OAI.NumberTheory.Transcendence.Sheets.Descend.Witness.{_w0} τ) → CommRing.{0} (OAI.NumberTheory.Transcendence.Sheets.Descend.Witness.O.{_w0} self) := @_root_.OAI.NumberTheory.Transcendence.Sheets.Descend.Witness.ring.{_w0}
public instance _mtInst_70.{_w0} : {R D : Type} → [inst : CommRing.{0} R] → [inst_1 : CommRing.{0} D] → [inst_2 : Algebra.{0, 0} R D] → {M : OAI.NumberTheory.Transcendence.Site.pt.{1} (OAI.NumberTheory.Transcendence.EtSite (AlgebraicGeometry.Sp.{0} R)) → Type _w0} → {τ : (x : (AlgebraicGeometry.Sp.{0} R).GeomPt) → OAI.NumberTheory.Transcendence.Sol.{0, 0, 0} (OAI.NumberTheory.Transcendence.OverPoint.rv x) D → M x} → (self : OAI.NumberTheory.Transcendence.Sheets.Descend.Witness.{_w0} τ) → Algebra.{0, 0} R (OAI.NumberTheory.Transcendence.Sheets.Descend.Witness.O.{_w0} self) := @_root_.OAI.NumberTheory.Transcendence.Sheets.Descend.Witness.algebra.{_w0}
variable (W : Witness τ)
public abbrev B := W.p.equalizer W.q
public def diag (d : D →ₐ[R] S) : S ⊗[R] D :=
  Algebra.TensorProduct.map d (AlgHom.id R D) W.E
theorem idem_diag (d : D →ₐ[R] S) : IsIdempotentElem (W.diag d) := W.idem.map _
theorem diag_detect (d : D →ₐ[R] S) (x : (Sp R).GeomPt) (u : Sol x.rv (S ⊗[R] D)) :
    u (W.diag d) =
      if τ x ((u.comp includeLeft).comp d) = τ x (u.comp includeRight) then 1 else 0 := by
  let v := u.comp (Algebra.TensorProduct.map d (AlgHom.id R D))
  have h₁ : v.comp ((includeLeft : D →ₐ[R] D ⊗[R] D)) = (u.comp includeLeft).comp d := by apply Sol.ext; intro a; simp [v]
  have h₂ : v.comp ((includeRight : D →ₐ[R] D ⊗[R] D)) = u.comp includeRight := by apply Sol.ext; intro a; simp [v]
  change v W.E = _
  simpa only [h₁, h₂] using W.detect x v
public def inc : S ⊗[R] W.B →ₐ[R] S ⊗[R] D :=
  Algebra.TensorProduct.map (AlgHom.id R S) W.B.val
theorem inc_injective [Module.Flat R S] :
    Function.Injective (W.inc (S := S)) :=
  Module.Flat.lTensor_preserves_injective_linearMap (M := S) W.B.val.toLinearMap
    Subtype.val_injective
theorem exists_inc_diag [Module.Flat R S] (d : D →ₐ[R] S) :
    ∃ z, W.inc z = W.diag d := by
  suffices h : Algebra.TensorProduct.map (AlgHom.id R S) W.p (W.diag d) =
      Algebra.TensorProduct.map (AlgHom.id R S) W.q (W.diag d) by
    obtain ⟨z, hz⟩ := (AlgHom.tensorEqualizerEquiv R S W.p W.q).surjective ⟨_, h⟩
    rw [AlgHom.tensorEqualizerEquiv_apply] at hz
    exact ⟨z, by have hh := congrArg Subtype.val hz; rwa [AlgHom.coe_tensorEqualizer] at hh⟩
  apply idem_ext (R := R) ((W.idem_diag d).map _) ((W.idem_diag d).map _)
  intro x u
  have H (f : D →ₐ[R] W.O) :
      u (Algebra.TensorProduct.map (AlgHom.id R S) f (W.diag d)) =
      if τ x ((u.comp includeLeft).comp d) = τ x ((u.comp includeRight).comp f)
      then 1 else 0 := by
    let v := u.comp (Algebra.TensorProduct.map (AlgHom.id R S) f)
    have h₁ : v.comp includeLeft = u.comp includeLeft := by apply Sol.ext; intro a; simp [v]
    have h₂ : v.comp includeRight = (u.comp includeRight).comp f := by apply Sol.ext; intro a; simp [v]
    rw [← h₁, ← h₂]
    exact W.diag_detect d x v
  rw [H, H, W.related]
public def eval (d : D →ₐ[R] S) : S ⊗[R] D →ₐ[S] S :=
  Algebra.TensorProduct.lift (AlgHom.id S S) d fun _ _ => Commute.all ..
theorem diag_eval (d : D →ₐ[R] S) (z : S ⊗[R] W.B) :
    W.diag d * includeLeft (S := R) (eval d (W.inc z)) = W.diag d * W.inc z := by
  induction z with
  | zero => simp
  | add _ _ h k => simp only [map_add, mul_add, h, k]
  | tmul s b =>
    have h := congrArg (Algebra.TensorProduct.map d (AlgHom.id R D)) (W.comm b b.property)
    rw [map_mul, map_mul, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, map_one, map_one] at h
    change W.diag d * (d b ⊗ₜ 1) = W.diag d * (1 ⊗ₜ (b : D)) at h
    have h' := congrArg (· * (s ⊗ₜ 1)) h
    simpa [eval, inc, mul_assoc, mul_comm (d b) s] using h'
variable {I : Type} [Finite I]
public def splitMap (d : I → D →ₐ[R] S) : S ⊗[R] W.B →ₐ[S] (I → S) :=
  AlgHom.pi (fun i => (eval (d i)).comp (Algebra.TensorProduct.map (AlgHom.id S S) W.B.val))
omit [Finite I] in
theorem splitMap_apply (d : I → D →ₐ[R] S) (z) (i) :
    W.splitMap d z i = eval (d i) (W.inc z) := rfl
variable (d : I → D →ₐ[R] S)
  (hd : ∀ x (u : Sol x.rv S), Function.Bijective (fun i => τ x (u.comp (d i))))
include hd
omit [Finite I] in
theorem splitMap_injective [Module.Flat R S] : Function.Injective (W.splitMap d) := by
  rw [injective_iff_map_eq_zero]
  intro z h
  apply W.inc_injective
  rw [map_zero]
  refine zero_cover (R := R) (fun i => W.diag (d i)) ?_ _ ?_
  · intro x u
    obtain ⟨i, hi⟩ := (hd x (u.comp includeLeft)).surjective (τ x (u.comp includeRight))
    exact ⟨i, by rw [diag_detect, if_pos hi]; exact one_ne_zero⟩
  · intro i
    rw [← W.diag_eval, ← splitMap_apply, h]
    simp
omit [Finite I] in
theorem eval_diag (i j : I) : eval (d j) (W.diag (d i)) = if i = j then 1 else 0 := by
  apply idem_ext (R := R) ((W.idem_diag _).map _) (by split; exact .one; exact .zero)
  intro x u
  let v := u.comp ((eval (d j)).restrictScalars R)
  change v (W.diag _) = _
  have h₁ : v.comp includeLeft = u := by apply Sol.ext; intro a; simp [v, eval]
  have h₂ : v.comp includeRight = u.comp (d j) := by apply Sol.ext; intro a; simp [v, eval]
  rw [diag_detect, h₁, h₂]
  have eq : τ x (u.comp (d i)) = τ x (u.comp (d j)) ↔ i = j :=
    (hd x u).injective.eq_iff
  simp only [eq, apply_ite u, map_one, map_zero]
theorem splitMap_surjective [Module.Flat R S] : Function.Surjective (W.splitMap d) := by
  cases nonempty_fintype I
  choose z h using fun i => W.exists_inc_diag (d i)
  intro t
  refine ⟨∑ i, t i • z i, funext fun j => ?_⟩
  simp only [map_sum, map_smul]
  simp [splitMap_apply, h, W.eval_diag d hd]
omit hd
theorem _root_.OAI.NumberTheory.Transcendence.Sol.exists_tensor_pair {K : Type*} [CommRing K] {σ : R →+* K} (u : Sol σ S) (v : Sol σ D) :
    ∃ z : Sol σ (S ⊗[R] D), z.comp includeLeft = u ∧ z.comp includeRight = v := by
  let := σ.toAlgebra
  change Sol (algebraMap R K) _ at u v
  let w := Algebra.TensorProduct.lift (Sol.equivAlgHom u) (Sol.equivAlgHom v)
    (fun _ _ => Commute.all ..)
  change ∃ z : Sol (algebraMap R K) (S ⊗[R] D), z.comp includeLeft = u ∧ z.comp includeRight = v
  exact ⟨Sol.equivAlgHom.symm w, by apply Sol.ext; intro a; simp [w], by apply Sol.ext; intro a; simp [w]⟩
theorem desc {x : (Sp R).GeomPt} {u v : Sol x.rv D} (h : τ x u = τ x v) (b : W.B) :
    u b = v b := by
  obtain ⟨z, rfl, rfl⟩ := Sol.exists_tensor_pair u v
  have he : z W.E = 1 := by rw [W.detect, if_pos h]
  have := congrArg z (W.comm b b.property)
  rw [map_mul, map_mul, he, one_mul, one_mul] at this
  exact this
end Witness
variable [Algebra.Etale R S] [Module.FaithfullyFlat R S] [Algebra.Etale R D]
theorem represent {I : Type} [Finite I] (f : a.AffFrame S I)
    (hτ : a.AffGood τ) (d : I → D →ₐ[R] S)
    (hd : ∀ x u i, τ x (u.comp (d i)) = f x u i) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra.Etale R B)
      (_ : Module.Finite R B) (m : ∀ x, M x ≃ Sol x.rv B),
      a.Map (sol R B) (fun x => m x) := by
  obtain ⟨W⟩ := witness f.lisse.isLocal hτ
  have h (x) (u : Sol x.rv S) : Function.Bijective (fun i => τ x (u.comp (d i))) := by
    simp_rw [hd]; exact (f x u).bijective
  let e := AlgEquiv.ofBijective (W.splitMap d) ⟨W.splitMap_injective d h,
    W.splitMap_surjective d h⟩
  have : Algebra.IsFiniteSplit S (S ⊗[R] W.B) := .of_algEquiv e.symm
  have : Module.Finite R W.B := .of_finite_tensorProduct_of_faithfullyFlat S
  have : Algebra.Etale R W.B := .of_etale_tensorProduct_of_faithfullyFlat S
  have eval (x) (u) (i) (b : W.B) : splitFrame e x u i b = u (d i b) := by
    change u (W.splitMap d (1 ⊗ₜ b) i) = _
    simp [W.splitMap_apply, Witness.inc, Witness.eval]
  refine ⟨W.B, _, _, _, inferInstance, f.compare (splitFrame e) ?_⟩
  intro x u v i j eq
  apply Sol.ext; intro b
  rw [eval, eval]
  rw [← hd, ← hd] at eq
  exact W.desc eq b
end Descend
end OAI.NumberTheory.Transcendence.Sheets
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Cx.Basic ===
section
section
open CategoryTheory
universe u v w u'
namespace OAI.NumberTheory.Transcendence
public structure Cx where
  E : ℤ → AddCommGrpCat.{u}
  d {i j} (h : i + 1 = j) : E i →+ E j
  d_d {i j k} (h : i + 1 = j) (g : j + 1 = k) (x : E i) : d g (d h x) = 0
@[simp] theorem _mtSimp_80.{_w0} : ∀ (self : OAI.NumberTheory.Transcendence.Cx.{_w0}) {i j k : ℤ} (h : Eq.{1} (HAdd.hAdd.{0, 0, 0} i 1) j) (g : Eq.{1} (HAdd.hAdd.{0, 0, 0} j 1) k) (x : ↑(OAI.NumberTheory.Transcendence.Cx.E.{_w0} self i)), Eq.{_w0 + 1} ((OAI.NumberTheory.Transcendence.Cx.d.{_w0} self g) ((OAI.NumberTheory.Transcendence.Cx.d.{_w0} self h) x)) 0 := @_root_.OAI.NumberTheory.Transcendence.Cx.d_d.{_w0}
public structure Cx.Hom (X : Cx.{u}) (Y : Cx.{v}) where
  f (i : ℤ) : X.E i →+ Y.E i
  comm {i j} (h : i + 1 = j) (x : X.E i) : Y.d h (f i x) = f j (X.d h x)
@[simp] theorem _mtSimp_81.{_w0,_w1} : ∀ {X : OAI.NumberTheory.Transcendence.Cx.{_w0}} {Y : OAI.NumberTheory.Transcendence.Cx.{_w1}} (self : OAI.NumberTheory.Transcendence.Cx.Hom.{_w0, _w1} X Y) {i j : ℤ} (h : Eq.{1} (HAdd.hAdd.{0, 0, 0} i 1) j) (x : ↑(OAI.NumberTheory.Transcendence.Cx.E.{_w0} X i)), Eq.{_w1 + 1} ((OAI.NumberTheory.Transcendence.Cx.d.{_w1} Y h) ((OAI.NumberTheory.Transcendence.Cx.Hom.f.{_w0, _w1} self i) x)) ((OAI.NumberTheory.Transcendence.Cx.Hom.f.{_w0, _w1} self j) ((OAI.NumberTheory.Transcendence.Cx.d.{_w0} X h) x)) := @_root_.OAI.NumberTheory.Transcendence.Cx.Hom.comm.{_w0,_w1}
namespace Cx
variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}} {W : Cx.{u'}}
namespace Hom
lemma f_injective : Function.Injective (f : (_root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl
lemma ext {f g : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)} (h : ∀ i x, f.f i x = g.f i x) : f = g :=
  f_injective (funext fun i => AddMonoidHom.ext (h i))
public def id (X : Cx) : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (X) where
  f _ := AddMonoidHom.id _
  comm _ _ := rfl
public def comp (g : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (Y) (Z)) (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Z) where
  f i := (g.f i).comp (f.f i)
  comm _ _ := by simp
@[simp] lemma id_f (i : ℤ) : (id X).f i = AddMonoidHom.id _ := rfl
@[simp] lemma comp_f (g : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (Y) (Z)) (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) (i : ℤ) :
    (g.comp f).f i = (g.f i).comp (f.f i) := rfl
@[simp] lemma id_comp (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) : (id Y).comp f = f := rfl
@[simp] lemma comp_id (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) : f.comp (id X) = f := rfl
lemma comp_assoc (h : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (Z) (W)) (g : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (Y) (Z)) (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl
public instance : Zero (_root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) := ⟨⟨0, by simp⟩⟩
public instance : Add (_root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) := ⟨fun f g => ⟨f.f + g.f, by simp⟩⟩
public instance : Neg (_root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) := ⟨fun f => ⟨-f.f, by simp⟩⟩
public instance : Sub (_root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) := ⟨fun f g => ⟨f.f - g.f, by simp⟩⟩
public instance : SMul ℕ (_root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) := ⟨fun n f => ⟨n • f.f, by simp⟩⟩
public instance : SMul ℤ (_root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) := ⟨fun n f => ⟨n • f.f, by simp⟩⟩
public instance : AddCommGroup (_root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) :=
  Function.Injective.addCommGroup f f_injective
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)
@[simp] lemma zero_f (i : ℤ) : (0 : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)).f i = 0 := rfl
@[simp] lemma add_f (f g : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) (i : ℤ) : (f + g).f i = f.f i + g.f i := rfl
@[simp] lemma neg_f (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) (i : ℤ) : (-f).f i = -f.f i := rfl
@[simp] lemma sub_f (f g : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) (i : ℤ) : (f - g).f i = f.f i - g.f i := rfl
@[simp] lemma nsmul_f (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) (i : ℤ) (n : ℕ) : (n • f).f i = n • f.f i := rfl
@[simp] lemma zsmul_f (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) (i : ℤ) (n : ℤ) : (n • f).f i = n • f.f i := rfl
@[simp] lemma comp_zero (g : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (Y) (Z)) : g.comp (0 : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) = 0 := by apply Hom.ext; intro i x; simp
@[simp] lemma zero_comp (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) : (0 : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (Y) (Z)).comp f = 0 := by apply Hom.ext; intro i x; simp
lemma add_comp (g h : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (Y) (Z)) (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) :
    (g + h).comp f = g.comp f + h.comp f := by apply Hom.ext; intro i x; simp
lemma comp_add (g : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (Y) (Z)) (f h : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) :
    g.comp (f + h) = g.comp f + g.comp h := by apply Hom.ext; intro i x; simp
end Hom
public instance : Category.{u} Cx.{u} where
  Hom := Hom
  id := Hom.id
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
public instance : Preadditive Cx where
  homGroup _ _ := Hom.instAddCommGroup
  add_comp _ _ _ f g h := h.comp_add f g
  comp_add _ _ _ f g h := g.add_comp h f
@[simp] lemma id_f (i : ℤ) : Hom.f (𝟙 X) i = AddMonoidHom.id _ := rfl
@[simp] lemma comp_f {Y Z : Cx.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℤ) :
    (f ≫ g).f i = (g.f i).comp (f.f i) := rfl
lemma comp_eq {Y Z : Cx.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) : f ≫ g = g.comp f := rfl
section
variable {Y : Cx.{u}}
lemma cat_ext {f g : X ⟶ Y} (h : ∀ i x, f.f i x = g.f i x) : f = g :=
  Hom.ext h
@[simp] lemma zero_f (i : ℤ) : (0 : X ⟶ Y).f i = 0 := rfl
@[simp] lemma add_f (f g : X ⟶ Y) (i : ℤ) : (f + g).f i = f.f i + g.f i := rfl
@[simp] lemma neg_f (f : X ⟶ Y) (i : ℤ) : (-f).f i = -f.f i := rfl
@[simp] lemma sub_f (f g : X ⟶ Y) (i : ℤ) : (f - g).f i = f.f i - g.f i := rfl
@[simp] lemma nsmul_f (f : X ⟶ Y) (i : ℤ) (n : ℕ) : (n • f).f i = n • f.f i := rfl
@[simp] lemma zsmul_f (f : X ⟶ Y) (i : ℤ) (n : ℤ) : (n • f).f i = n • f.f i := rfl
end
variable {i j k : ℤ}
public def Cycle (X : Cx) (x : X.E i) : Prop := X.d rfl x = 0
public def Bdry (X : Cx) (x : X.E i) : Prop :=
  ∃ y, X.d (sub_add_cancel i 1) y = x
lemma cycle_iff (h : i + 1 = j) (x : X.E i) : X.Cycle x ↔ X.d h x = 0 := by subst j; rfl
lemma bdry_iff (h : i + 1 = j) (x : X.E j) : X.Bdry x ↔ ∃ y, X.d h y = x := by
  obtain rfl : i = j - 1 := by omega
  rfl
lemma Cycle.d_zero {x : X.E i} (hx : X.Cycle x) (h : i + 1 = j) : X.d h x = 0 :=
  (cycle_iff h x).mp hx
lemma Bdry.exists_d_eq {x : X.E j} (hx : X.Bdry x) (h : i + 1 = j) : ∃ y, X.d h y = x :=
  (bdry_iff h x).mp hx
lemma Bdry.cycle {x : X.E i} (hx : X.Bdry x) : X.Cycle x := by
  rcases hx with ⟨y, rfl⟩; exact d_d ..
@[simp] lemma bdry_d (h : i + 1 = j) (x : X.E i) : X.Bdry (X.d h x) :=
  (bdry_iff h _).mpr ⟨_, rfl⟩
@[simp] lemma cycle_d (h : i + 1 = j) (x : X.E i) : X.Cycle (X.d h x) :=
  d_d ..
public def cycles (X : Cx) (i : ℤ) : AddSubgroup (X.E i) := (X.d rfl).ker
public def boundaries (X : Cx) (i : ℤ) : AddSubgroup (X.E i) :=
  (X.d (sub_add_cancel i 1)).range
@[simp] lemma mem_cycles (x : X.E i) : x ∈ X.cycles i ↔ X.Cycle x := Iff.rfl
@[simp] lemma mem_boundaries (x : X.E i) : x ∈ X.boundaries i ↔ X.Bdry x := Iff.rfl
section
variable {x y : X.E i}
@[simp] lemma cycle_zero : X.Cycle (0 : X.E i) := (X.cycles i).zero_mem
lemma Cycle.add (hx : X.Cycle x) (hy : X.Cycle y) : X.Cycle (x + y) := (X.cycles i).add_mem hx hy
lemma Cycle.sub (hx : X.Cycle x) (hy : X.Cycle y) : X.Cycle (x - y) := (X.cycles i).sub_mem hx hy
lemma Cycle.neg (hx : X.Cycle x) : X.Cycle (-x) := (X.cycles i).neg_mem hx
lemma Cycle.zsmul (hx : X.Cycle x) (n : ℤ) : X.Cycle (n • x) := (X.cycles i).zsmul_mem hx n
@[simp] lemma bdry_zero : X.Bdry (0 : X.E i) := (X.boundaries i).zero_mem
lemma Bdry.add (hx : X.Bdry x) (hy : X.Bdry y) : X.Bdry (x + y) := (X.boundaries i).add_mem hx hy
lemma Bdry.sub (hx : X.Bdry x) (hy : X.Bdry y) : X.Bdry (x - y) := (X.boundaries i).sub_mem hx hy
lemma Bdry.neg (hx : X.Bdry x) : X.Bdry (-x) := (X.boundaries i).neg_mem hx
lemma Bdry.zsmul (hx : X.Bdry x) (n : ℤ) : X.Bdry (n • x) := (X.boundaries i).zsmul_mem hx n
lemma Cycle.map (hx : X.Cycle x) (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) : Y.Cycle (f.f i x) := by
  unfold Cycle; rw [f.comm, hx.d_zero, map_zero]
lemma Bdry.map (hx : X.Bdry x) (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) : Y.Bdry (f.f i x) := by
  obtain ⟨z, rfl⟩ := hx
  rw [← f.comm]
  exact bdry_d ..
end
end Cx
end OAI.NumberTheory.Transcendence
end
section
noncomputable section
open CategoryTheory
universe u v w u'
namespace OAI.NumberTheory.Transcendence.Cx
variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}} {W : Cx.{u'}}
  {i j k : ℤ}
namespace HCore
public def Ty (X : Cx) (i : ℤ) : Type _ :=
  X.cycles i ⧸ ((X.boundaries i).comap (X.cycles i).subtype)
public def grp (X : Cx) (i : ℤ) : AddCommGroup (Ty X i) := by
  unfold Ty
  infer_instance
local instance _mtInst_82.{_w0} : (X : OAI.NumberTheory.Transcendence.Cx.{_w0}) → (i : ℤ) → AddCommGroup.{_w0} (OAI.NumberTheory.Transcendence.Cx.HCore.Ty.{_w0} X i) := @_root_.OAI.NumberTheory.Transcendence.Cx.HCore.grp.{_w0}
public def map (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) (i : ℤ) : Ty X i →+ Ty Y i :=
  QuotientAddGroup.map _ _
    (((f.f i).comp (X.cycles i).subtype).codRestrict (Y.cycles i)
      (fun x => Cycle.map x.2 f))
    (fun _ hx => Bdry.map hx f)
lemma compat (n : ℤ) (a : Ty X i) : map (n • Hom.id X) i a = n • a := by rfl
public def reset {A : Type*} [g : AddCommGroup A]
    (f : ℤ → A → A) (eq : ∀ n a, f n a = n • a) : AddCommGroup A :=
  { g with
    zsmul := f
    zsmul_zero' := by
      intro a
      change f 0 a = 0
      rw [eq]
      exact SubNegMonoid.zsmul_zero' a
    zsmul_succ' := by
      intro n a
      change f n.succ a = f n a + a
      rw [eq, eq]
      exact SubNegMonoid.zsmul_succ' n a
    zsmul_neg' := by
      intro n a
      change f (Int.negSucc n) a = -f n.succ a
      rw [eq, eq]
      exact SubNegMonoid.zsmul_neg' n a }
public def group (X : Cx) (i : ℤ) : AddCommGroup (Ty X i) :=
  reset (fun n a => map (n • Hom.id X) i a) compat
end HCore
public def H (X : Cx) (i : ℤ) : AddCommGrpCat :=
  @AddCommGrpCat.of (HCore.Ty X i) (HCore.group X i)
public def cyclesCl (X : Cx) (i : ℤ) : X.cycles i →+ X.H i :=
  QuotientAddGroup.mk' _
public def cl (X : Cx) (x : X.E i) : X.H i := by
  classical exact if hx : X.Cycle x then X.cyclesCl i ⟨x, hx⟩ else 0
lemma cl_def {x : X.E i} (hx : X.Cycle x) : X.cl x = X.cyclesCl i ⟨x, hx⟩ := by
  unfold cl; rw [dif_pos hx]
@[simp] lemma cyclesCl_apply (x : X.cycles i) : X.cyclesCl i x = X.cl x.1 := by
  rw [cl_def x.2]
lemma cl_surj (a : X.H i) : ∃ x, X.Cycle x ∧ X.cl x = a := by
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective _ a
  exact ⟨x.1, x.2, (cl_def x.2).trans hx⟩
lemma cl_eq_zero {x : X.E i} (hx : X.Cycle x) : X.cl x = 0 ↔ X.Bdry x := by
  rw [cl_def hx]
  exact QuotientAddGroup.eq_zero_iff _
@[simp] lemma cl_zero : X.cl (0 : X.E i) = 0 :=
  (cl_eq_zero cycle_zero).mpr bdry_zero
@[simp] lemma cl_d (h : i + 1 = j) (x : X.E i) :
    X.cl (X.d h x) = 0 := (cl_eq_zero (cycle_d _ _)).mpr (bdry_d _ _)
section
variable {x y : X.E i}
@[simp] lemma cl_add (hx : X.Cycle x) (hy : X.Cycle y) :
    X.cl (x + y) = X.cl x + X.cl y := by
  rw [cl_def hx, cl_def hy, cl_def (hx.add hy)]
  exact map_add (X.cyclesCl i) ⟨x, hx⟩ ⟨y, hy⟩
@[simp] lemma cl_sub (hx : X.Cycle x) (hy : X.Cycle y) :
    X.cl (x - y) = X.cl x - X.cl y := by
  rw [cl_def hx, cl_def hy, cl_def (hx.sub hy)]
  exact map_sub (X.cyclesCl i) ⟨x, hx⟩ ⟨y, hy⟩
@[simp] lemma cl_neg (hx : X.Cycle x) : X.cl (-x) = -X.cl x := by
  rw [cl_def hx, cl_def hx.neg]
  exact map_neg (X.cyclesCl i) ⟨x, hx⟩
@[simp] lemma cl_zsmul (n : ℤ) (hx : X.Cycle x) : X.cl (n • x) = n • X.cl x := by
  rw [cl_def hx, cl_def (hx.zsmul n)]
  exact map_zsmul (X.cyclesCl i) n ⟨x, hx⟩
lemma cl_eq_cl (hx : X.Cycle x) (hy : X.Cycle y) :
    X.cl x = X.cl y ↔ X.Bdry (x - y) := by
  rw [← sub_eq_zero, ← cl_sub hx hy, cl_eq_zero (hx.sub hy)]
end
section
variable {A : Type*} [AddCommGroup A]
public def desc (X : Cx) (f : X.E i → A)
    (add : ∀ x y, X.Cycle x → X.Cycle y → f (x + y) = f x + f y)
    (bd : ∀ x, X.Bdry x → f x = 0) :
    X.H i →+ A :=
  QuotientAddGroup.lift _
    { toFun := fun x => f x.val
      map_zero' := bd _ bdry_zero
      map_add' := fun x y => add _ _ x.prop y.prop }
    (fun _ hx => bd _ hx)
@[simp] lemma desc_cl (f : X.E i → A) (add bd) {x : X.E i} (hx : X.Cycle x) :
    X.desc f add bd (X.cl x) = f x := by
  rw [cl_def hx]; rfl
lemma H_ext {f g : X.H i →+ A} (h : ∀ x, X.Cycle x → f (X.cl x) = g (X.cl x)) :
    f = g := by
  ext a
  obtain ⟨x, hx, rfl⟩ := cl_surj a
  exact h x hx
end
@[simp] theorem _mtSimp_83.{_w0,_w1} : ∀ {X : OAI.NumberTheory.Transcendence.Cx.{_w0}} {Y : OAI.NumberTheory.Transcendence.Cx.{_w1}} {i : ℤ} {x : ↑(OAI.NumberTheory.Transcendence.Cx.E.{_w0} X i)}, OAI.NumberTheory.Transcendence.Cx.Cycle.{_w0} X x → ∀ (f : OAI.NumberTheory.Transcendence.Cx.Hom.{_w0, _w1} X Y), OAI.NumberTheory.Transcendence.Cx.Cycle.{_w1} Y ((OAI.NumberTheory.Transcendence.Cx.Hom.f.{_w0, _w1} f i) x) := @_root_.OAI.NumberTheory.Transcendence.Cx.Cycle.map.{_w0,_w1}
@[simp] theorem _mtSimp_84.{_w0} : ∀ {X : OAI.NumberTheory.Transcendence.Cx.{_w0}} {i : ℤ} {x y : ↑(OAI.NumberTheory.Transcendence.Cx.E.{_w0} X i)}, OAI.NumberTheory.Transcendence.Cx.Cycle.{_w0} X x → OAI.NumberTheory.Transcendence.Cx.Cycle.{_w0} X y → OAI.NumberTheory.Transcendence.Cx.Cycle.{_w0} X (HAdd.hAdd.{_w0, _w0, _w0} x y) := @_root_.OAI.NumberTheory.Transcendence.Cx.Cycle.add.{_w0}
@[simp] theorem _mtSimp_85.{_w0} : ∀ {X : OAI.NumberTheory.Transcendence.Cx.{_w0}} {i : ℤ} {x y : ↑(OAI.NumberTheory.Transcendence.Cx.E.{_w0} X i)}, OAI.NumberTheory.Transcendence.Cx.Cycle.{_w0} X x → OAI.NumberTheory.Transcendence.Cx.Cycle.{_w0} X y → OAI.NumberTheory.Transcendence.Cx.Cycle.{_w0} X (HSub.hSub.{_w0, _w0, _w0} x y) := @_root_.OAI.NumberTheory.Transcendence.Cx.Cycle.sub.{_w0}
@[simp] theorem _mtSimp_86.{_w0} : ∀ {X : OAI.NumberTheory.Transcendence.Cx.{_w0}} {i : ℤ} {x : ↑(OAI.NumberTheory.Transcendence.Cx.E.{_w0} X i)}, OAI.NumberTheory.Transcendence.Cx.Cycle.{_w0} X x → OAI.NumberTheory.Transcendence.Cx.Cycle.{_w0} X (Neg.neg.{_w0} x) := @_root_.OAI.NumberTheory.Transcendence.Cx.Cycle.neg.{_w0}
@[simp] theorem _mtSimp_87.{_w0} : ∀ {X : OAI.NumberTheory.Transcendence.Cx.{_w0}} {i : ℤ} {x : ↑(OAI.NumberTheory.Transcendence.Cx.E.{_w0} X i)}, OAI.NumberTheory.Transcendence.Cx.Cycle.{_w0} X x → ∀ (n : ℤ), OAI.NumberTheory.Transcendence.Cx.Cycle.{_w0} X (HSMul.hSMul.{0, _w0, _w0} n x) := @_root_.OAI.NumberTheory.Transcendence.Cx.Cycle.zsmul.{_w0}
namespace Hom
public def H (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) (i : ℤ) : X.H i →+ Y.H i :=
  HCore.map f i
@[simp] lemma H_cl (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) {x : X.E i} (hx : X.Cycle x) :
    f.H i (X.cl x) = Y.cl (f.f i x) := by
  rw [cl_def hx, cl_def (hx.map f)]
  rfl
@[simp] lemma id_H (i : ℤ) : (id X).H i = AddMonoidHom.id _ := by
  apply H_ext; intro x hx; simp [hx]
@[simp] lemma comp_H (g : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (Y) (Z)) (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) (i : ℤ) :
    (g.comp f).H i = (g.H i).comp (f.H i) := by
  apply H_ext; intro x hx; simp [hx]
@[simp] lemma zero_H (i : ℤ) : (0 : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)).H i = 0 := by
  apply H_ext; intro x hx; simp [hx]
@[simp] lemma add_H (f g : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) (i : ℤ) : (f + g).H i = f.H i + g.H i := by
  apply H_ext; intro x hx; simp [hx]
public def HAdd (X : Cx) (Y : Cx) (i : ℤ) : (_root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) →+ (X.H i →+ Y.H i) where
  toFun f := f.H i
  map_zero' := zero_H i
  map_add' f g := add_H f g i
@[simp] lemma HAdd_apply (i : ℤ) (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) : HAdd X Y i f = f.H i := by
  unfold HAdd; rfl
@[simp] lemma sub_H (f g : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) (i : ℤ) : (f - g).H i = f.H i - g.H i :=
  map_sub (HAdd X Y i) f g
@[simp] lemma neg_H (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) (i : ℤ) : (-f).H i = -f.H i :=
  map_neg (HAdd X Y i) f
end Hom
section
variable {Y Z : Cx.{u}}
@[simp] lemma id_H (i : ℤ) : Hom.H (𝟙 X) i = AddMonoidHom.id _ := Hom.id_H i
@[simp] lemma comp_H (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℤ) :
    (f ≫ g).H i = (g.H i).comp (f.H i) := Hom.comp_H g f i
@[simp] lemma zero_H (i : ℤ) : (0 : X ⟶ Y).H i = 0 := Hom.zero_H i
@[simp] lemma add_H (f g : X ⟶ Y) (i : ℤ) : (f + g).H i = f.H i + g.H i := Hom.add_H f g i
@[simp] lemma sub_H (f g : X ⟶ Y) (i : ℤ) : (f - g).H i = f.H i - g.H i := Hom.sub_H f g i
@[simp] lemma neg_H (f : X ⟶ Y) (i : ℤ) : (-f).H i = -f.H i := Hom.neg_H f i
end
public def IsGE (X : Cx) (b : ℤ) : Prop := ∀ i, i < b → Subsingleton (X.E i)
public def IsLE (X : Cx) (b : ℤ) : Prop := ∀ i, b < i → Subsingleton (X.E i)
public def BoundedBelow (X : Cx) : Prop := ∃ b, X.IsGE b
public def Acyclic (X : Cx) : Prop := ∀ i, Subsingleton (X.H i)
lemma exact_iff : Subsingleton (X.H i) ↔ ∀ x : X.E i, X.Cycle x → X.Bdry x := by
  constructor
  · intro _ x hx
    exact (cl_eq_zero hx).mp (Subsingleton.elim _ _)
  · intro h
    suffices hz : ∀ a : X.H i, a = 0 from
      ⟨fun a b => (hz a).trans (hz b).symm⟩
    intro a
    obtain ⟨x, hx, rfl⟩ := cl_surj a
    exact (cl_eq_zero hx).mpr (h x hx)
public instance [Subsingleton (X.E i)] : Subsingleton (X.H i) := by
  rw [exact_iff]
  intro x _
  rw [Subsingleton.elim x 0]
  exact bdry_zero
namespace Hom
public def Qiso (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) : Prop := ∀ i, Function.Bijective (f.H i)
@[simp] lemma qiso_id : (id X).Qiso := by
  intro i; rw [id_H]; exact Function.bijective_id
lemma Qiso.comp {f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)} {g : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (Y) (Z)} (hg : g.Qiso) (hf : f.Qiso) :
    (g.comp f).Qiso := by
  intro i; rw [comp_H]; exact (hg i).comp (hf i)
lemma Qiso.cancel_left {f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)} {g : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (Y) (Z)} (hg : g.Qiso)
    (hc : (g.comp f).Qiso) : f.Qiso := by
  intro i; specialize hc i; rw [comp_H] at hc
  exact (Function.Bijective.of_comp_iff' (hg i) _).mp hc
lemma Qiso.cancel_right {f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)} {g : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (Y) (Z)} (hf : f.Qiso)
    (hc : (g.comp f).Qiso) : g.Qiso := by
  intro i; specialize hc i; rw [comp_H] at hc
  exact (Function.Bijective.of_comp_iff _ (hf i)).mp hc
lemma H_inj_iff (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) (i : ℤ) :
    Function.Injective (f.H i) ↔
    ∀ x, X.Cycle x → Y.Bdry (f.f i x) → X.Bdry x := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h x hx hfx
    rw [← cl_eq_zero hx]
    apply h
    rw [H_cl _ hx]
    exact (cl_eq_zero (hx.map _)).mpr hfx
  · intro h a
    obtain ⟨x, hx, rfl⟩ := cl_surj a
    rw [H_cl _ hx, cl_eq_zero hx, cl_eq_zero (hx.map _)]
    exact h x hx
lemma H_surj_iff (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) (i : ℤ) :
    Function.Surjective (f.H i) ↔
    ∀ y, Y.Cycle y → ∃ x, X.Cycle x ∧ Y.Bdry (f.f i x - y) := by
  constructor
  · intro h y hy
    obtain ⟨a, ha⟩ := h (Y.cl y)
    obtain ⟨x, hx, rfl⟩ := cl_surj a
    rw [H_cl _ hx, cl_eq_cl (hx.map _) hy] at ha
    exact ⟨x, hx, ha⟩
  · intro h b
    obtain ⟨y, hy, rfl⟩ := cl_surj b
    obtain ⟨x, hx, he⟩ := h y hy
    refine ⟨X.cl x, ?_⟩
    rw [H_cl _ hx, cl_eq_cl (hx.map _) hy]
    exact he
lemma qiso_of_bijective (f : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) (h : ∀ i, Function.Bijective (f.f i)) : f.Qiso := by
  intro i
  constructor
  · rw [H_inj_iff]
    rintro x _ ⟨z, hz⟩
    obtain ⟨w, rfl⟩ := (h _).2 z
    exact ⟨w, (h _).1 ((f.comm _ w).symm.trans hz)⟩
  · rw [H_surj_iff]
    intro y hy
    obtain ⟨x, rfl⟩ := (h _).2 y
    refine ⟨x, ?_, by simp⟩
    exact (h _).1 (by rw [← f.comm, hy.d_zero, map_zero])
end Hom
end OAI.NumberTheory.Transcendence.Cx
theorem _root_.OAI.NumberTheory.Transcendence.Cx.Hom.ext_iff.{_w0,_w1} : ∀ {X : OAI.NumberTheory.Transcendence.Cx.{_w0}} {Y : OAI.NumberTheory.Transcendence.Cx.{_w1}} {f g : OAI.NumberTheory.Transcendence.Cx.Hom.{_w0, _w1} X Y}, Eq.{max (_w0 + 1) (_w1 + 1)} f g ↔ ∀ (i : ℤ) (x : ↑(OAI.NumberTheory.Transcendence.Cx.E.{_w0} X i)), Eq.{_w1 + 1} ((OAI.NumberTheory.Transcendence.Cx.Hom.f.{_w0, _w1} f i) x) ((OAI.NumberTheory.Transcendence.Cx.Hom.f.{_w0, _w1} g i) x) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.ext; exact _h⟩
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Topos.CxSh ===
section
section
namespace OAI.NumberTheory.Transcendence
open CategoryTheory
universe u v
variable {S : Site} {T : Site} {R : Site} {Q : Site}
public structure CxSh (S : Site.{u}) where
  stalk : S.pt → Cx.{v}
  sheets (i : ℤ) : Sheets (fun p => (stalk p).E i)
  additive (i : ℤ) : (sheets i).Additive
  d_map {i j} (h : i+1=j) : (sheets i).Map (sheets j) (fun p => (stalk p).d h)
public instance _mtInst_94.{_w0,_w1} : ∀ {S : OAI.NumberTheory.Transcendence.Site.{_w0}} (self : OAI.NumberTheory.Transcendence.CxSh.{_w0, _w1} S) (i : ℤ), OAI.NumberTheory.Transcendence.Sheets.Additive.{_w1, _w0} (OAI.NumberTheory.Transcendence.CxSh.sheets.{_w0, _w1} self i) := @_root_.OAI.NumberTheory.Transcendence.CxSh.additive.{_w0,_w1}
namespace CxSh
public def term (A : CxSh S) (i : ℤ) : AbSh S :=
  ⟨_, A.sheets i, A.additive i⟩
public def d (A : CxSh S) {i j} (h : i+1=j) : (A.term i).Hom (A.term j) :=
  ⟨_, A.d_map h⟩
public structure Hom (A : CxSh S) (B : CxSh S) where
  app (p : S.pt) : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (A.stalk p) (B.stalk p)
  map (i : ℤ) : (A.sheets i).Map (B.sheets i) (fun p => (app p).f i)
namespace Hom
variable {A : CxSh S} {B : CxSh S} {C : CxSh S} {D : CxSh S}
public def term (f : A.Hom B) (i : ℤ) : (A.term i).Hom (B.term i) :=
  ⟨_, f.map i⟩
lemma app_injective : Function.Injective (app : A.Hom B → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl
lemma ext {f g : A.Hom B} (h : ∀ p, f.app p = g.app p) : f = g :=
  app_injective (funext h)
public def id (A : CxSh S) : A.Hom A :=
  ⟨fun _ => .id _, fun _ => .id _⟩
public def comp (g : B.Hom C) (f : A.Hom B) : A.Hom C :=
  ⟨fun p => (g.app p).comp (f.app p), fun i => (g.map i).comp (f.map i)⟩
@[simp] lemma id_app (p : S.pt) : (id A).app p = .id _ := rfl
@[simp] lemma comp_app (g : B.Hom C) (f : A.Hom B) (p : S.pt) :
    (g.comp f).app p = (g.app p).comp (f.app p) := rfl
@[simp] lemma id_comp (f : A.Hom B) : (id B).comp f = f := rfl
@[simp] lemma comp_id (f : A.Hom B) : f.comp (id A) = f := rfl
lemma comp_assoc (h : C.Hom D) (g : B.Hom C) (f : A.Hom B) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl
public instance : Zero (A.Hom B) :=
  ⟨⟨0, fun _ _ _ _ => Sheets.good_zero _ _⟩⟩
public instance : Add (A.Hom B) :=
  ⟨fun f g => ⟨f.app + g.app, fun i _ _ hs => (f.map i hs).add (g.map i hs)⟩⟩
public instance : Neg (A.Hom B) :=
  ⟨fun f => ⟨-f.app, fun i _ _ hs => (f.map i hs).neg⟩⟩
public instance : Sub (A.Hom B) :=
  ⟨fun f g => ⟨f.app - g.app, fun i _ _ hs => (f.map i hs).sub (g.map i hs)⟩⟩
public instance : SMul ℕ (A.Hom B) :=
  ⟨fun n f => ⟨n • f.app, fun i _ _ hs => (f.map i hs).nsmul n⟩⟩
public instance : SMul ℤ (A.Hom B) :=
  ⟨fun z f => ⟨z • f.app, fun i _ _ hs => (f.map i hs).zsmul z⟩⟩
public instance : AddCommGroup (A.Hom B) :=
  Function.Injective.addCommGroup app app_injective
    rfl (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
@[simp] lemma zero_app : (0 : A.Hom B).app = 0 := rfl
@[simp] lemma add_app (f g : A.Hom B) : (f+g).app = f.app + g.app := rfl
@[simp] lemma neg_app (f : A.Hom B) : (-f).app = -f.app := rfl
@[simp] lemma sub_app (f g : A.Hom B) : (f-g).app = f.app - g.app := rfl
@[simp] lemma nsmul_app (n : ℕ) (f : A.Hom B) : (n • f).app = n • f.app := rfl
@[simp] lemma zsmul_app (z : ℤ) (f : A.Hom B) : (z • f).app = z • f.app := rfl
public def Qiso (f : A.Hom B) : Prop := ∀ p, (f.app p).Qiso
end Hom
end CxSh
public def Geom.pullCx (f : Geom S T) (A : CxSh T) : CxSh S where
  stalk p := A.stalk (f p)
  sheets i := f.pullSheets (A.sheets i)
  additive i := f.pull_additive (A.sheets i)
  d_map h := f.pull_map (A.d_map h)
public def Geom.pullCxHom (f : Geom S T) {A : CxSh T} {B : CxSh T} (u : A.Hom B) :
    (f.pullCx A).Hom (f.pullCx B) where
  app p := u.app (f p)
  map i := f.pull_map (u.map i)
namespace CxSh
public structure Arrow (A : CxSh T) (B : CxSh S) where
  base : Geom S T
  app (p : S.pt) : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (A.stalk (base p)) (B.stalk p)
  map (i : ℤ) : (base.pullSheets (A.sheets i)).Map (B.sheets i)
    (fun p => (app p).f i)
public def Hom.arrow {A : CxSh S} {B : CxSh S} (u : A.Hom B) : A.Arrow B where
  base := .id _
  app := u.app
  map i := by rw [Geom.pull_id]; exact u.map i
namespace Arrow
variable {A : CxSh T} {B : CxSh S} {C : CxSh R} {D : CxSh Q}
lemma ext {f g : A.Arrow B} (hb : f.base = g.base)
    (ha : ∀ p, HEq (f.app p) (g.app p)) : f = g := by
  rcases f with ⟨b, f, hf⟩
  rcases g with ⟨b', g, hg⟩
  obtain rfl : b = b' := hb
  obtain rfl : f = g := funext fun p => eq_of_heq (ha p)
  rfl
lemma ext_apply {f g : A.Arrow B} (hb : f.base = g.base)
    (ha : ∀ p (h : f.base p = g.base p) i x,
      (f.app p).f i x = (g.app p).f i (h ▸ x)) : f = g := by
  rcases f with ⟨b, f, hf⟩
  rcases g with ⟨b', g, hg⟩
  obtain rfl : b = b' := hb
  obtain rfl : f = g := funext fun p => Cx.Hom.ext (ha p rfl)
  rfl
public def ofHom (f : Geom S T) (u : (f.pullCx A).Hom B) : A.Arrow B :=
  ⟨f, u.app, u.map⟩
public def hom (u : A.Arrow B) : (u.base.pullCx A).Hom B :=
  ⟨u.app, u.map⟩
public def id (A : CxSh T) : A.Arrow A := (Hom.id A).arrow
public def comp (v : B.Arrow C) (u : A.Arrow B) : A.Arrow C where
  base := u.base.comp v.base
  app p := (v.app p).comp (u.app (v.base p))
  map i := (u.map i).pull_trans (v.map i)
lemma comp_base (v : B.Arrow C) (u : A.Arrow B) :
    (v.comp u).base = u.base.comp v.base := rfl
lemma comp_app (v : B.Arrow C) (u : A.Arrow B) (p : R.pt) :
    (v.comp u).app p = (v.app p).comp (u.app (v.base p)) := rfl
@[simp] lemma id_comp (u : A.Arrow B) : (id B).comp u = u :=
  ext (Geom.comp_id _) fun _ => .refl _
@[simp] lemma comp_id (u : A.Arrow B) : u.comp (id A) = u :=
  ext (Geom.id_comp _) fun _ => .refl _
lemma comp_assoc (w : C.Arrow D) (v : B.Arrow C) (u : A.Arrow B) :
    (w.comp v).comp u = w.comp (v.comp u) :=
  ext (Geom.comp_assoc ..).symm fun _ => .refl _
end Arrow
lemma Hom.comp_arrow {A : CxSh S} {B : CxSh S} {C : CxSh S}
    (g : B.Hom C) (f : A.Hom B) :
    (g.comp f).arrow = g.arrow.comp f.arrow :=
  Arrow.ext (Geom.comp_id _).symm fun _ => .refl _
public def sectionCx (A : CxSh S) (U : Sh S) : Cx where
  E i := AddCommGrpCat.of (U.sheets.Hom (A.sheets i))
  d h := {
    toFun := fun x => ⟨fun p y => (A.stalk p).d h (x p y), (A.d_map h).comp x.map⟩
    map_zero' := Sheets.Hom.ext (funext fun _ => funext fun _ => map_zero _)
    map_add' := fun _ _ => Sheets.Hom.ext (funext fun _ => funext fun _ => map_add _ _ _) }
  d_d _ _ _ := Sheets.Hom.ext (funext fun _ => funext fun _ => Cx.d_d ..)
end CxSh
namespace Sh
public structure Piece (f : Geom S T) (U : Sh T) (V : Sh S) where
  app (p : S.pt) : V p → U (f p)
  map : V.sheets.Map (f.pullSheets U.sheets) app
namespace Piece
variable {f : Geom S T} {g : Geom R S}
variable {U : Sh T} {V : Sh S} {W : Sh R}
public def ofHom {U : Sh T} {V : Sh T} (i : V.Hom U) : Piece (.id T) U V :=
  ⟨i.app, by rw [Geom.pull_id]; exact i.map⟩
public def id (U : Sh T) : Piece (.id T) U U :=
  ofHom (Sheets.id _)
public def ofMap (i : V.Hom (f.pullSh U)) : Piece f U V :=
  ⟨i.app, i.map⟩
public def hom (i : Piece f U V) : V.Hom (f.pullSh U) :=
  ⟨i.app, i.map⟩
public def canonical (f : Geom S T) (U : Sh T) : Piece f U (f.pullSh U) :=
  ofMap (Sheets.id _)
public def chart {U : T.Obj} (i : V.sheets.Hom (f.over U)) : Piece f (T.yon U) V :=
  ⟨i.app, by change V.sheets.Map (f.pullSheets (T.chart U)) _; rw [f.pull_chart]; exact i.map⟩
public def trans (i : Piece f U V) (j : Piece g V W) : Piece (f.comp g) U W :=
  ⟨fun p x => i.app _ (j.app p x), by rw [Geom.pull_comp]; exact (g.pull_map i.map).comp j.map⟩
public def pre (i : Piece f U V) {V' : Sh S} (k : V'.Hom V) : Piece f U V' :=
  ofMap (i.hom.comp k)
public def post (i : Piece f U V) {U' : Sh T} (k : U.Hom U') : Piece f U' V :=
  ofMap ((f.pullHom k).comp i.hom)
public def unit (f : Geom S T) (V : Sh S) : Piece f (Sh.const T Unit) V :=
  ⟨fun _ _ => (), by
    change V.sheets.Map (f.pullSheets (Sheets.const T Unit)) _
    rw [f.pull_const]
    exact fun _ _ _ => Sheets.global_const S () _⟩
lemma ext {i j : Piece f U V} (h : ∀ p x, i.app p x = j.app p x) : i = j := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  obtain rfl : i = j := funext fun p => funext (h p)
  rfl
end Piece
end Sh
namespace CxSh
variable {U : Sh T} {V : Sh S}
variable {A : CxSh T} {B : CxSh S}
public def sectionEval (A : CxSh T) (U : Sh T) (p : T.pt) (x : U p) :
_root_.OAI.NumberTheory.Transcendence.Cx.Hom (A.sectionCx U) (A.stalk p) where
  f i := Sheets.evalAdd _ (A.sheets i) p x
  comm _ _ := rfl
lemma section_ext {i : ℤ} {s t : (A.sectionCx U).E i}
    (h : ∀ p x, (A.sectionEval U p x).f i s = (A.sectionEval U p x).f i t) : s = t :=
  Sheets.Hom.ext (funext fun p => funext (h p))
lemma map_sectionEval {i : ℤ} (s : (A.sectionCx U).E i) :
    U.sheets.Map (A.sheets i) (fun p x => (A.sectionEval U p x).f i s) :=
  Sheets.Hom.map s
public def mkSection (A : CxSh T) {i : ℤ} (s : ∀ p, U p → (A.stalk p).E i)
    (hs : U.sheets.Map (A.sheets i) s) : (A.sectionCx U).E i :=
  ⟨s, hs⟩
namespace Arrow
public def onSection (u : A.Arrow B) (k : Sh.Piece u.base U V) :
_root_.OAI.NumberTheory.Transcendence.Cx.Hom (A.sectionCx U) (B.sectionCx V) where
  f i := {
    toFun := fun s =>
      B.mkSection
        (fun p x => (u.app p).f i ((A.sectionEval U _ (k.app p x)).f i s))
        (((u.map i).comp (u.base.pull_map (A.map_sectionEval s))).comp k.map)
    map_zero' := by
      apply section_ext
      intro p x
      change (u.app p).f i ((A.sectionEval U _ (k.app p x)).f i 0) = _
      rw [map_zero, map_zero, map_zero]
    map_add' := by
      intro s t
      apply section_ext
      intro p x
      rw [map_add]
      change (u.app p).f i ((A.sectionEval U _ (k.app p x)).f i (s+t)) = _
      rw [map_add, map_add]
      rfl }
  comm h s :=
    section_ext fun p x => (u.app p).comm h _
lemma eval_onSection (u : A.Arrow B) (k : Sh.Piece u.base U V) (p : S.pt) (x : V p) :
    (B.sectionEval V p x).comp (u.onSection k) =
    (u.app p).comp (A.sectionEval U _ (k.app p x)) :=
  Cx.Hom.ext fun _ _ => rfl
lemma eval_onSection_f (u : A.Arrow B) (k : Sh.Piece u.base U V) (p : S.pt) (x : V p) (i s) :
    (B.sectionEval V p x).f i ((u.onSection k).f i s) =
    (u.app p).f i ((A.sectionEval U _ (k.app p x)).f i s) := rfl
lemma id_onSection :
    (id A).onSection (.id U) = .id _ := rfl
lemma comp_onSection {W : Sh R} {C : CxSh R}
    (v : B.Arrow C) (u : A.Arrow B) (k : Sh.Piece u.base U V) (l : Sh.Piece v.base V W) :
    (v.comp u).onSection (k.trans l) = (v.onSection l).comp (u.onSection k) := rfl
lemma onSection_congr {u u' : A.Arrow B} {k : Sh.Piece u.base U V}
    {k' : Sh.Piece u'.base U V} (h : u = u')
    (h' : ∀ p (e : u.base p = u'.base p) x, (e ▸ k.app p x) = k'.app p x) :
    u.onSection k = u'.onSection k' := by
  subst u'
  obtain rfl : k = k' := Sh.Piece.ext fun p x => h' p rfl x
  rfl
end Arrow
public def res (A : CxSh T) {U : Sh T} {V : Sh T} (i : V.Hom U) :
_root_.OAI.NumberTheory.Transcendence.Cx.Hom (A.sectionCx U) (A.sectionCx V):=
  (Arrow.id A).onSection (.ofHom i)
lemma res_comp (A : CxSh T) {U : Sh T} {V : Sh T} {W : Sh T}
    (i : V.Hom U) (j : W.Hom V) :
    A.res (i.comp j) = (A.res j).comp (A.res i) := rfl
lemma eval_res (A : CxSh T) {U : Sh T} {V : Sh T} (i : V.Hom U) (p : T.pt) (x : V p) (j s) :
    (A.sectionEval V p x).f j ((A.res i).f j s) =
    (A.sectionEval U p (i p x)).f j s := rfl
namespace Hom
variable {C : CxSh T}
public def onSection (f : A.Hom C) (U : Sh T) : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (A.sectionCx U) (C.sectionCx U):=
  f.arrow.onSection (.id _)
lemma id_onSection (U : Sh T) : (id A).onSection U = .id _ := rfl
lemma comp_onSection {D : CxSh T} (g : C.Hom D) (f : A.Hom C) (U : Sh T) :
    (g.comp f).onSection U = (g.onSection U).comp (f.onSection U) := rfl
lemma eval_onSection (f : A.Hom C) (U : Sh T) (p : T.pt) (x : U p) (j s) :
    (C.sectionEval U p x).f j ((f.onSection U).f j s) =
    (f.app p).f j ((A.sectionEval U p x).f j s) := rfl
end Hom
public abbrev globalCx (A : CxSh S) := A.sectionCx (Sh.const S Unit)
public def presheaf (A : CxSh S) : S.Objᵒᵖ ⥤ Cx where
  obj U := A.sectionCx (S.yon U.unop)
  map i := A.res (S.yonMap i.unop)
  map_id U := Cx.Hom.ext fun j s => section_ext fun p x => by
    change (A.sectionEval (S.yon U.unop) p (S.map (𝟙 _) p x)).f j s = _
    erw [S.map_id]
    rfl
  map_comp {U _ _} i k := Cx.Hom.ext fun j s => section_ext fun p x => by
    change (A.sectionEval (S.yon U.unop) p (S.map (k.unop ≫ i.unop) p x)).f j s = _
    erw [S.map_comp]
    rfl
public def const (S : Site) (X : Cx) : CxSh S where
  stalk _ := X
  sheets i := Sheets.const S (X.E i)
  additive _ := Sheets.const_additive S _
  d_map _ := Sheets.map_const S _
public def Arrow.const (f : Geom S T) {X : Cx} {Y : Cx} (u : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) :
    (CxSh.const T X).Arrow (CxSh.const S Y) where
  base := f
  app _ := u
  map i := by
    change (f.pullSheets (Sheets.const _ _)).Map (Sheets.const _ _) _
    rw [f.pull_const]
    exact Sheets.map_const S (u.f i)
end CxSh
end OAI.NumberTheory.Transcendence
theorem _root_.OAI.NumberTheory.Transcendence.Sh.Piece.ext_iff.{_w0,_w1,_w2,_w3} : ∀ {S : OAI.NumberTheory.Transcendence.Site.{_w0}} {T : OAI.NumberTheory.Transcendence.Site.{_w1}} {f : OAI.NumberTheory.Transcendence.Geom.{_w0, _w1} S T} {U : OAI.NumberTheory.Transcendence.Sh.{_w1, _w2} T} {V : OAI.NumberTheory.Transcendence.Sh.{_w0, _w3} S} {i j : OAI.NumberTheory.Transcendence.Sh.Piece.{_w0, _w1, _w2, _w3} f U V}, Eq.{max (max (_w0 + 1) (_w2 + 1)) (_w3 + 1)} i j ↔ ∀ (p : OAI.NumberTheory.Transcendence.Site.pt.{_w0} S) (x : OAI.NumberTheory.Transcendence.Sh.carrier.{_w0, _w3} V p), Eq.{_w2 + 1} (OAI.NumberTheory.Transcendence.Sh.Piece.app.{_w0, _w1, _w2, _w3} i p x) (OAI.NumberTheory.Transcendence.Sh.Piece.app.{_w0, _w1, _w2, _w3} j p x) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.Sh.Piece.ext; exact _h⟩
theorem _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.ext_iff.{_w0,_w1,_w2} : ∀ {S : OAI.NumberTheory.Transcendence.Site.{_w0}} {A : OAI.NumberTheory.Transcendence.CxSh.{_w0, _w1} S} {B : OAI.NumberTheory.Transcendence.CxSh.{_w0, _w2} S} {f g : OAI.NumberTheory.Transcendence.CxSh.Hom.{_w0, _w1, _w2} A B}, Eq.{max (max (_w0 + 1) (_w2 + 1)) (_w1 + 1)} f g ↔ ∀ (p : OAI.NumberTheory.Transcendence.Site.pt.{_w0} S), Eq.{max (_w2 + 1) (_w1 + 1)} (OAI.NumberTheory.Transcendence.CxSh.Hom.app.{_w0, _w1, _w2} f p) (OAI.NumberTheory.Transcendence.CxSh.Hom.app.{_w0, _w1, _w2} g p) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.ext; exact _h⟩
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Topos.Diagram ===
section
section
open CategoryTheory
namespace OAI.NumberTheory.Transcendence
universe u v
public structure Sites (J : Type*) [Category* J] where
  obj : J → Site.{u}
  map {i j : J} (f : i ⟶ j) : Geom (obj i) (obj j)
  map_id (i) : map (𝟙 i) = .id _
  map_comp {i j k} (f : i ⟶ j) (g : j ⟶ k) :
    map (f ≫ g) = (map g).comp (map f)
variable {J I : Type*} [Category* J] [Category* I]
namespace Sites
@[simp] theorem _mtSimp_99.{_w0,_w1,_w2} : ∀ {J : Type _w2} [inst : CategoryTheory.Category.{_w1, _w2} J] (self : OAI.NumberTheory.Transcendence.Sites.{_w0, _w1, _w2} J) (i : J), Eq.{_w0 + 1} (OAI.NumberTheory.Transcendence.Sites.map.{_w0, _w1, _w2} self (CategoryTheory.CategoryStruct.id.{_w1, _w2} i)) (OAI.NumberTheory.Transcendence.Geom.id.{_w0} (OAI.NumberTheory.Transcendence.Sites.obj.{_w0, _w1, _w2} self i)) := @_root_.OAI.NumberTheory.Transcendence.Sites.map_id.{_w0,_w1,_w2}
public structure Map (S : Sites J) (T : Sites J) where
  app (i) : Geom (S.obj i) (T.obj i)
  naturality {i j} (f : i ⟶ j) :
    (T.map f).comp (app i) = (app j).comp (S.map f)
theorem _root_.OAI.NumberTheory.Transcendence.Sites.Map.ext.{_w0,_w1,_w2,_w3} : ∀ {J : Type _w1} {inst : CategoryTheory.Category.{_w0, _w1} J} {S : OAI.NumberTheory.Transcendence.Sites.{_w2, _w0, _w1} J} {T : OAI.NumberTheory.Transcendence.Sites.{_w3, _w0, _w1} J} {x y : OAI.NumberTheory.Transcendence.Sites.Map.{_w0, _w1, _w2, _w3} S T}, Eq.{max (max (_w1 + 1) (_w2 + 1)) (_w3 + 1)} (OAI.NumberTheory.Transcendence.Sites.Map.app.{_w0, _w1, _w2, _w3} x) (OAI.NumberTheory.Transcendence.Sites.Map.app.{_w0, _w1, _w2, _w3} y) → Eq.{max (max (_w1 + 1) (_w2 + 1)) (_w3 + 1)} x y := by intros; rename_i _x _y _h1; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.Sites.Map.ext_iff.{_w0,_w1,_w2,_w3} : ∀ {J : Type _w1} {inst : CategoryTheory.Category.{_w0, _w1} J} {S : OAI.NumberTheory.Transcendence.Sites.{_w2, _w0, _w1} J} {T : OAI.NumberTheory.Transcendence.Sites.{_w3, _w0, _w1} J} {x y : OAI.NumberTheory.Transcendence.Sites.Map.{_w0, _w1, _w2, _w3} S T}, Eq.{max (max (_w1 + 1) (_w2 + 1)) (_w3 + 1)} x y ↔ Eq.{max (max (_w1 + 1) (_w2 + 1)) (_w3 + 1)} (OAI.NumberTheory.Transcendence.Sites.Map.app.{_w0, _w1, _w2, _w3} x) (OAI.NumberTheory.Transcendence.Sites.Map.app.{_w0, _w1, _w2, _w3} y) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.Sites.Map.ext; exact _h⟩
variable {S : Sites J} {T : Sites J} {R : Sites J} {Q : Sites J}
namespace Map
public def id (S : Sites J) : S.Map S where
  app _ := .id _
  naturality _ := by simp
public def comp (β : T.Map R) (α : S.Map T) : S.Map R where
  app i := (β.app i).comp (α.app i)
  naturality f := by
    rw [← Geom.comp_assoc, β.naturality, Geom.comp_assoc, α.naturality, ← Geom.comp_assoc]
@[simp] lemma id_app (i) : (id S).app i = .id _ := rfl
@[simp] lemma comp_app (β : T.Map R) (α : S.Map T) (i) :
    (β.comp α).app i = (β.app i).comp (α.app i) := rfl
@[simp] lemma id_comp (α : S.Map T) : (id T).comp α = α := by apply ext; funext i; simp
@[simp] lemma comp_id (α : S.Map T) : α.comp (id S) = α := by apply ext; funext i; simp
lemma comp_assoc (γ : R.Map Q) (β : T.Map R) (α : S.Map T) :
    (γ.comp β).comp α = γ.comp (β.comp α) := by
  apply ext; funext i; exact Geom.comp_assoc ..
end Map
public abbrev pre (S : Sites J) (F : I ⥤ J) : Sites I where
  obj i := S.obj (F.obj i)
  map f := S.map (F.map f)
  map_id _ := by rw [F.map_id, S.map_id]
  map_comp _ _ := by rw [F.map_comp, S.map_comp]
lemma pre_obj (S : Sites J) (F : I ⥤ J) (i) : (S.pre F).obj i = S.obj (F.obj i) := rfl
lemma pre_map (S : Sites J) (F : I ⥤ J) {i j} (f : i ⟶ j) :
    (S.pre F).map f = S.map (F.map f) := rfl
public abbrev Map.pre (α : S.Map T) (F : I ⥤ J) : (S.pre F).Map (T.pre F) where
  app i := α.app (F.obj i)
  naturality f := α.naturality (F.map f)
lemma Map.pre_app (α : S.Map T) (F : I ⥤ J) (i) :
    (α.pre F).app i = α.app (F.obj i) := rfl
public def preMap (S : Sites J) {F G : I ⥤ J} (η : F ⟶ G) : (S.pre F).Map (S.pre G) where
  app i := S.map (η.app i)
  naturality f := by rw [pre_map, pre_map, ← S.map_comp, ← η.naturality, S.map_comp]
lemma preMap_app (S : Sites J) {F G : I ⥤ J} (η : F ⟶ G) (i) :
    (S.preMap η).app i = S.map (η.app i) := rfl
@[simp] lemma preMap_id (S : Sites J) (F : I ⥤ J) :
    S.preMap (𝟙 F) = .id _ := by apply Map.ext; funext i; exact S.map_id _
lemma preMap_comp (S : Sites J) {F G H : I ⥤ J} (η : F ⟶ G) (θ : G ⟶ H) :
    S.preMap (η ≫ θ) = (S.preMap θ).comp (S.preMap η) := by apply Map.ext; funext i; exact S.map_comp _ _
end Sites
open CxSh.Arrow (ofHom)
public structure Coeffs (S : Sites.{u} J) where
  obj (i : J) : CxSh.{u,v} (S.obj i)
  move {i j : J} (f : i ⟶ j) : ((S.map f).pullCx (obj j)).Hom (obj i)
  move_id (i : J) : ofHom _ (move (𝟙 i)) = .id _
  move_comp {i j k} (f : i ⟶ j) (g : j ⟶ k) :
    ofHom _ (move (f ≫ g)) = (ofHom _ (move f)).comp (ofHom _ (move g))
namespace Coeffs
variable {S : Sites J} {T : Sites J} {R : Sites J} {Q : Sites J}
public abbrev atPt (A : Coeffs S) {i j} (f : i ⟶ j) (p) :
_root_.OAI.NumberTheory.Transcendence.Cx.Hom ((A.obj j).stalk (S.map f p)) ((A.obj i).stalk p):=
  (A.move f).app p
public abbrev map (A : Coeffs S) {i j} (f : i ⟶ j) : (A.obj j).Arrow (A.obj i) where
  base := S.map f
  app := A.atPt f
  map := (A.move f).map
lemma map_base (A : Coeffs S) {i j} (f : i ⟶ j) :
    (A.map f).base = S.map f := rfl
lemma map_app (A : Coeffs S) {i j} (f : i ⟶ j) (p) :
    (A.map f).app p = A.atPt f p := rfl
@[simp] lemma map_id (A : Coeffs S) (i) : A.map (𝟙 i) = .id _ := A.move_id i
lemma map_comp (A : Coeffs S) {i j k} (f : i ⟶ j) (g : j ⟶ k) :
    A.map (f ≫ g) = (A.map f).comp (A.map g) :=
  A.move_comp ..
public structure Arrow (A : Coeffs S) (B : Coeffs T) where
  app (i : J) : (A.obj i).Arrow (B.obj i)
  naturality {i j : J} (f : i ⟶ j) :
    (B.map f).comp (app j) = (app i).comp (A.map f)
theorem _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.ext.{_w0,_w1,_w2,_w3,_w4,_w5} : ∀ {J : Type _w1} {inst : CategoryTheory.Category.{_w0, _w1} J} {S : OAI.NumberTheory.Transcendence.Sites.{_w2, _w0, _w1} J} {T : OAI.NumberTheory.Transcendence.Sites.{_w3, _w0, _w1} J} {A : OAI.NumberTheory.Transcendence.Coeffs.{_w2, _w4, _w0, _w1} S} {B : OAI.NumberTheory.Transcendence.Coeffs.{_w3, _w5, _w0, _w1} T} {x y : OAI.NumberTheory.Transcendence.Coeffs.Arrow.{_w0, _w1, _w2, _w3, _w4, _w5} A B}, Eq.{max (max (max (max (_w1 + 1) (_w2 + 1)) (_w3 + 1)) (_w4 + 1)) (_w5 + 1)} (OAI.NumberTheory.Transcendence.Coeffs.Arrow.app.{_w0, _w1, _w2, _w3, _w4, _w5} x) (OAI.NumberTheory.Transcendence.Coeffs.Arrow.app.{_w0, _w1, _w2, _w3, _w4, _w5} y) → Eq.{max (max (max (max (_w1 + 1) (_w2 + 1)) (_w3 + 1)) (_w4 + 1)) (_w5 + 1)} x y := by intros; rename_i _x _y _h1; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.ext_iff.{_w0,_w1,_w2,_w3,_w4,_w5} : ∀ {J : Type _w1} {inst : CategoryTheory.Category.{_w0, _w1} J} {S : OAI.NumberTheory.Transcendence.Sites.{_w2, _w0, _w1} J} {T : OAI.NumberTheory.Transcendence.Sites.{_w3, _w0, _w1} J} {A : OAI.NumberTheory.Transcendence.Coeffs.{_w2, _w4, _w0, _w1} S} {B : OAI.NumberTheory.Transcendence.Coeffs.{_w3, _w5, _w0, _w1} T} {x y : OAI.NumberTheory.Transcendence.Coeffs.Arrow.{_w0, _w1, _w2, _w3, _w4, _w5} A B}, Eq.{max (max (max (max (_w1 + 1) (_w2 + 1)) (_w3 + 1)) (_w4 + 1)) (_w5 + 1)} x y ↔ Eq.{max (max (max (max (_w1 + 1) (_w2 + 1)) (_w3 + 1)) (_w4 + 1)) (_w5 + 1)} (OAI.NumberTheory.Transcendence.Coeffs.Arrow.app.{_w0, _w1, _w2, _w3, _w4, _w5} x) (OAI.NumberTheory.Transcendence.Coeffs.Arrow.app.{_w0, _w1, _w2, _w3, _w4, _w5} y) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.ext; exact _h⟩
namespace Arrow
variable {A : Coeffs S} {B : Coeffs T} {C : Coeffs R} {D : Coeffs Q}
public def base (α : A.Arrow B) : T.Map S where
  app i := (α.app i).base
  naturality f := congrArg CxSh.Arrow.base (α.naturality f).symm
lemma base_app (α : A.Arrow B) (i) : α.base.app i = (α.app i).base := rfl
public def id (A : Coeffs S) : A.Arrow A where
  app i := .id _
  naturality _ := by simp
public def comp (β : B.Arrow C) (α : A.Arrow B) : A.Arrow C where
  app i := (β.app i).comp (α.app i)
  naturality f := by
    rw [← CxSh.Arrow.comp_assoc, β.naturality, CxSh.Arrow.comp_assoc, α.naturality,
      ← CxSh.Arrow.comp_assoc]
@[simp] lemma id_app (i) : (id A).app i = .id _ := rfl
@[simp] lemma comp_app (β : B.Arrow C) (α : A.Arrow B) (i) :
    (β.comp α).app i = (β.app i).comp (α.app i) := rfl
@[simp] lemma id_base : (id A).base = .id _ := rfl
@[simp] lemma comp_base (β : B.Arrow C) (α : A.Arrow B) :
    (β.comp α).base = α.base.comp β.base := rfl
@[simp] lemma id_comp (α : A.Arrow B) : (id B).comp α = α := by apply ext; funext i; simp
@[simp] lemma comp_id (α : A.Arrow B) : α.comp (id A) = α := by apply ext; funext i; simp
lemma comp_assoc (γ : C.Arrow D) (β : B.Arrow C) (α : A.Arrow B) :
    (γ.comp β).comp α = γ.comp (β.comp α) := by apply ext; funext i; exact CxSh.Arrow.comp_assoc ..
end Arrow
public structure Hom (A : Coeffs S) (B : Coeffs S) where
  app (i : J) : (A.obj i).Hom (B.obj i)
  commute {i j : J} (f : i ⟶ j) (p : (S.obj i).pt) :
    (B.atPt f p).comp ((app j).app (S.map f p)) =
      ((app i).app p).comp (A.atPt f p)
namespace Hom
variable {A : Coeffs S} {B : Coeffs S} {C : Coeffs S} {D : Coeffs S}
lemma app_injective : Function.Injective (app : A.Hom B → _) := by
  rintro ⟨⟩ ⟨⟩ e; cases e; rfl
lemma ext {α β : A.Hom B} (h : ∀ i, α.app i = β.app i) : α = β :=
  app_injective (funext h)
lemma naturality (α : A.Hom B) {i j : J} (f : i ⟶ j) :
    (B.map f).comp (α.app j).arrow = (α.app i).arrow.comp (A.map f) :=
  CxSh.Arrow.ext ((Geom.id_comp (S.map f)).trans (Geom.comp_id _).symm) fun p =>
    heq_of_eq (α.commute f p)
public def arrow (α : A.Hom B) : A.Arrow B where
  app i := (α.app i).arrow
  naturality f := α.naturality f
@[simp] lemma arrow_app (α : A.Hom B) (i) : α.arrow.app i = (α.app i).arrow := rfl
@[simp] lemma arrow_base (α : A.Hom B) : α.arrow.base = .id _ := rfl
public def id (A : Coeffs S) : A.Hom A where
  app _ := .id _
  commute _ _ := rfl
public def comp (β : B.Hom C) (α : A.Hom B) : A.Hom C where
  app i := (β.app i).comp (α.app i)
  commute f p := by
    rw [CxSh.Hom.comp_app, ← Cx.Hom.comp_assoc, β.commute,
      Cx.Hom.comp_assoc, α.commute]
    rfl
@[simp] lemma id_app (i) : (id A).app i = .id _ := rfl
@[simp] lemma comp_app (β : B.Hom C) (α : A.Hom B) (i) :
    (β.comp α).app i = (β.app i).comp (α.app i) := rfl
@[simp] lemma id_arrow : (id A).arrow = .id _ := rfl
@[simp] lemma comp_arrow (β : B.Hom C) (α : A.Hom B) :
    (β.comp α).arrow = β.arrow.comp α.arrow := by apply Arrow.ext; funext i; exact CxSh.Hom.comp_arrow ..
@[simp] lemma id_comp (α : A.Hom B) : (id B).comp α = α := rfl
@[simp] lemma comp_id (α : A.Hom B) : α.comp (id A) = α := rfl
lemma comp_assoc (γ : C.Hom D) (β : B.Hom C) (α : A.Hom B) :
    (γ.comp β).comp α = γ.comp (β.comp α) := rfl
lemma commute_apply (α : A.Hom B) {i j : J} (f : i ⟶ j) (p) (k : ℤ) (x) :
    (B.atPt f p).f k (((α.app j).app (S.map f p)).f k x) =
      ((α.app i).app p).f k ((A.atPt f p).f k x) :=
  congrArg (fun g => g.f k x) (α.commute f p)
public instance : Zero (A.Hom B) :=
  ⟨⟨0, fun _ _ => by simp⟩⟩
public instance : Add (A.Hom B) :=
  ⟨fun f g => ⟨f.app + g.app, fun _ _ => by apply Cx.Hom.ext; intro j x; simp [commute_apply]⟩⟩
public instance : Neg (A.Hom B) :=
  ⟨fun f => ⟨-f.app, fun _ _ => by apply Cx.Hom.ext; intro j x; simp [commute_apply]⟩⟩
public instance : Sub (A.Hom B) :=
  ⟨fun f g => ⟨f.app - g.app, fun _ _ => by apply Cx.Hom.ext; intro j x; simp [commute_apply]⟩⟩
public instance : SMul ℕ (A.Hom B) :=
  ⟨fun n f => ⟨n • f.app, fun _ _ => by apply Cx.Hom.ext; intro j x; simp [commute_apply]⟩⟩
public instance : SMul ℤ (A.Hom B) :=
  ⟨fun n f => ⟨n • f.app, fun _ _ => by apply Cx.Hom.ext; intro j x; simp [commute_apply]⟩⟩
public instance : AddCommGroup (A.Hom B) :=
  Function.Injective.addCommGroup app app_injective
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)
@[simp] lemma zero_app (i) : (0 : A.Hom B).app i = 0 := rfl
@[simp] lemma add_app (α β : A.Hom B) (i) : (α + β).app i = α.app i + β.app i := rfl
@[simp] lemma neg_app (α : A.Hom B) (i) : (-α).app i = -α.app i := rfl
@[simp] lemma sub_app (α β : A.Hom B) (i) : (α - β).app i = α.app i - β.app i := rfl
@[simp] lemma nsmul_app (n : ℕ) (α : A.Hom B) (i) : (n • α).app i = n • α.app i := rfl
@[simp] lemma zsmul_app (n : ℤ) (α : A.Hom B) (i) : (n • α).app i = n • α.app i := rfl
public def Qiso (α : A.Hom B) : Prop := ∀ i, (α.app i).Qiso
end Hom
public abbrev pre (A : Coeffs S) (F : I ⥤ J) : Coeffs (S.pre F) where
  obj i := A.obj (F.obj i)
  move f := A.move (F.map f)
  move_id i := by
    change A.map (F.map (𝟙 i)) = .id _
    rw [F.map_id, A.map_id]
  move_comp f g := by
    change A.map (F.map (f ≫ g)) = _
    rw [F.map_comp]; exact A.map_comp ..
lemma pre_obj (A : Coeffs S) (F : I ⥤ J) (i) : (A.pre F).obj i = A.obj (F.obj i) := rfl
lemma pre_map (A : Coeffs S) (F : I ⥤ J) {i j} (f : i ⟶ j) :
    (A.pre F).map f = A.map (F.map f) := rfl
public abbrev Arrow.pre {A : Coeffs S} {B : Coeffs T} (α : A.Arrow B) (F : I ⥤ J) :
    (A.pre F).Arrow (B.pre F) where
  app i := α.app (F.obj i)
  naturality f := α.naturality (F.map f)
lemma Arrow.pre_app {A : Coeffs S} {B : Coeffs T} (α : A.Arrow B) (F : I ⥤ J) (i) :
    (α.pre F).app i = α.app (F.obj i) := rfl
@[simp] lemma Arrow.pre_base {A : Coeffs S} {B : Coeffs T} (α : A.Arrow B) (F : I ⥤ J) :
    (α.pre F).base = α.base.pre F := rfl
public abbrev Hom.pre {A : Coeffs S} {B : Coeffs S} (α : A.Hom B) (F : I ⥤ J) :
    (A.pre F).Hom (B.pre F) where
  app i := α.app (F.obj i)
  commute f := α.commute (F.map f)
lemma Hom.pre_app {A : Coeffs S} {B : Coeffs S} (α : A.Hom B) (F : I ⥤ J) (i) :
    (α.pre F).app i = α.app (F.obj i) := rfl
@[simp] lemma Hom.pre_arrow {A : Coeffs S} {B : Coeffs S} (α : A.Hom B) (F : I ⥤ J) :
    (α.pre F).arrow = α.arrow.pre F := rfl
public def preMap (A : Coeffs S) {F G : I ⥤ J} (η : F ⟶ G) :
    (A.pre G).Arrow (A.pre F) where
  app i := A.map (η.app i)
  naturality f := by rw [pre_map, pre_map, ← A.map_comp, η.naturality, A.map_comp]
lemma preMap_app (A : Coeffs S) {F G : I ⥤ J} (η : F ⟶ G) (i) :
    (A.preMap η).app i = A.map (η.app i) := rfl
@[simp] lemma preMap_base (A : Coeffs S) {F G : I ⥤ J} (η : F ⟶ G) :
    (A.preMap η).base = S.preMap η := rfl
@[simp] lemma preMap_id (A : Coeffs S) (F : I ⥤ J) :
    A.preMap (𝟙 F) = .id _ := by apply Arrow.ext; funext i; exact A.map_id _
lemma preMap_comp (A : Coeffs S) {F G H : I ⥤ J} (η : F ⟶ G) (θ : G ⟶ H) :
    A.preMap (η ≫ θ) = (A.preMap η).comp (A.preMap θ) := by apply Arrow.ext; funext i; exact A.map_comp _ _
lemma Arrow.pre_naturality {A : Coeffs S} {B : Coeffs T} (α : A.Arrow B)
    {F G : I ⥤ J} (η : F ⟶ G) :
    (B.preMap η).comp (α.pre G) = (α.pre F).comp (A.preMap η) := by
  apply Arrow.ext; funext i; exact α.naturality _
public abbrev const (S : Sites J) (X : Cx) : Coeffs S where
  obj i := .const (S.obj i) X
  move f := (CxSh.Arrow.const (S.map f) (.id X)).hom
  move_id i := CxSh.Arrow.ext (S.map_id i) fun _ => .refl _
  move_comp f g := CxSh.Arrow.ext (S.map_comp f g) fun _ => .refl _
lemma const_obj (S : Sites J) (X : Cx) (i) :
    (const S X).obj i = .const (S.obj i) X := rfl
lemma const_map (S : Sites J) (X : Cx) {i j} (f : i ⟶ j) :
    (const S X).map f = .const (S.map f) (.id _) := rfl
public def Arrow.const (g : T.Map S) {X : Cx} {Y : Cx} (u : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) :
    (const S X).Arrow (const T Y) where
  app i := .const (g.app i) u
  naturality f := CxSh.Arrow.ext (g.naturality f).symm fun _ => .refl _
@[simp] lemma Arrow.const_base (g : T.Map S) {X : Cx} {Y : Cx} (u : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) :
    (Arrow.const g u).base = g := rfl
lemma Arrow.const_app (g : T.Map S) {X : Cx} {Y : Cx} (u : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) (i) :
    (Arrow.const g u).app i = .const (g.app i) u := rfl
@[simp] lemma Arrow.const_id (S : Sites J) (X : Cx) :
    Arrow.const (.id S) (.id X) = Arrow.id _ := rfl
lemma Arrow.const_comp (g : T.Map S) (h : R.Map T)
    {X : Cx} {Y : Cx} {Z : Cx} (u : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) (v : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (Y) (Z)) :
    Arrow.const (g.comp h) (v.comp u) = (Arrow.const h v).comp (Arrow.const g u) := rfl
public def Hom.const (S : Sites J) {X : Cx} {Y : Cx} (u : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) :
    (const S X).Hom (const S Y) where
  app _ := ⟨fun _ => u, fun k => Sheets.map_const _ (u.f k)⟩
  commute _ _ := rfl
@[simp] lemma Hom.const_arrow (S : Sites J) {X : Cx} {Y : Cx} (u : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) :
    (Hom.const S u).arrow = Arrow.const (.id S) u := rfl
@[simp] lemma Hom.const_id (S : Sites J) (X : Cx) :
    Hom.const S (.id X) = Hom.id _ := rfl
lemma Hom.const_comp (S : Sites J) {X : Cx} {Y : Cx} {Z : Cx}
    (v : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (Y) (Z)) (u : _root_.OAI.NumberTheory.Transcendence.Cx.Hom (X) (Y)) :
    Hom.const S (v.comp u) = (Hom.const S v).comp (Hom.const S u) := rfl
end Coeffs
end OAI.NumberTheory.Transcendence
theorem _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.ext_iff.{_w0,_w1,_w2,_w3,_w4} : ∀ {J : Type _w1} [inst : CategoryTheory.Category.{_w0, _w1} J] {S : OAI.NumberTheory.Transcendence.Sites.{_w2, _w0, _w1} J} {A : OAI.NumberTheory.Transcendence.Coeffs.{_w2, _w3, _w0, _w1} S} {B : OAI.NumberTheory.Transcendence.Coeffs.{_w2, _w4, _w0, _w1} S} {α β : OAI.NumberTheory.Transcendence.Coeffs.Hom.{_w0, _w1, _w2, _w3, _w4} A B}, Eq.{max (max (max (_w1 + 1) (_w2 + 1)) (_w4 + 1)) (_w3 + 1)} α β ↔ ∀ (i : J), Eq.{max (max (_w2 + 1) (_w4 + 1)) (_w3 + 1)} (OAI.NumberTheory.Transcendence.Coeffs.Hom.app.{_w0, _w1, _w2, _w3, _w4} α i) (OAI.NumberTheory.Transcendence.Coeffs.Hom.app.{_w0, _w1, _w2, _w3, _w4} β i) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.ext; exact _h⟩
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.Et.Map ===
section
section
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace OAI.NumberTheory.Transcendence
variable {X Y Z : Scheme.{0}}
public abbrev etSites : Sites Scheme.{0} where
  obj := EtSite
  map := OverSite.map _ _
  map_id _ := OverSite.map_id ..
  map_comp := OverSite.map_comp _ _
namespace EtSite
public abbrev map (f : X ⟶ Y) : Geom (EtSite X) (EtSite Y) := OverSite.map _ _ f
@[simp]
lemma map_id : map (𝟙 X) = Geom.id (EtSite X) :=
  etSites.map_id X
lemma map_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    map (f ≫ g) = (map g).comp (map f) :=
  etSites.map_comp f g
@[simp] lemma map_pt (f : X ⟶ Y) (x : X.GeomPt) : map f x = x.push f := rfl
end EtSite
lemma etSites_map (f : X ⟶ Y) : etSites.map f = EtSite.map f := rfl
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.Et.Hensel ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open IsLocalRing
public class StrictHenselian (R : Type*) [CommRing R] : Prop extends HenselianLocalRing R where
  sepClosed : IsSepClosed (ResidueField R)
public instance _mtInst_64.{_w0} : ∀ {R : Type _w0} {inst : CommRing.{_w0} R} [self : OAI.NumberTheory.Transcendence.StrictHenselian.{_w0} R], IsSepClosed.{_w0} (IsLocalRing.ResidueField.{_w0} R) := @_root_.OAI.NumberTheory.Transcendence.StrictHenselian.sepClosed.{_w0}
lemma isSepClosed_transfer {K L : Type*} [Field K] [Field L] [IsSepClosed L]
    (e : K ≃+* L) : IsSepClosed K := by
  refine IsSepClosed.of_exists_root K fun p _ hp hs => ?_
  obtain ⟨x, hx⟩ := IsSepClosed.exists_eval₂_eq_zero e.toRingHom p hp.degree_pos.ne' hs
  obtain ⟨y, rfl⟩ := (show Function.Surjective e.toRingHom from e.surjective) x
  rw [Polynomial.eval₂_at_apply, map_eq_zero] at hx
  exact ⟨y, hx⟩
public instance (priority := 100) (K : Type*) [Field K] [IsSepClosed K] : StrictHenselian K where
  sepClosed := isSepClosed_transfer
    (RingEquiv.ofBijective (residue K) ⟨(residue K).injective, residue_surjective⟩).symm
namespace Hensel
open Polynomial
variable {R : Type*} [CommRing R] [HenselianLocalRing R]
variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]
section
variable [Algebra A R]
private theorem stdEtale_pair_lift (P : StandardEtalePair A)
    (f : P.Ring →ₐ[A] ResidueField R) :
    ∃ g : P.Ring →ₐ[A] R, (IsScalarTower.toAlgHom A R (ResidueField R)).comp g = f := by
  have h := P.hasMap_X.map f
  obtain ⟨a, ha, ha'⟩ := ((HenselianLocalRing.TFAE R).out 0 1 rfl rfl).mp (show HenselianLocalRing R from ‹_›)
    (P.f.map (algebraMap A R)) (P.monic_f.map _) (f P.X)
    (by rw [aeval_map_algebraMap]; exact h.1)
    (by rw [derivative_map, aeval_map_algebraMap]; exact h.isUnit_derivative_f.ne_zero)
  have ha'' : algebraMap R (ResidueField R) a = f P.X := ha'
  have hmap : P.HasMap a := by
    rw [Polynomial.IsRoot, eval_map_algebraMap] at ha
    refine ⟨ha, IsUnit.of_map (residue R) _ ?_⟩
    rw [← ResidueField.algebraMap_eq, ← aeval_algebraMap_apply, ha'']
    exact h.2
  refine ⟨P.lift a hmap, P.hom_ext ?_⟩
  rw [AlgHom.comp_apply, StandardEtalePair.lift_X]
  exact ha''
private theorem stdEtale_lift [Algebra.IsStandardEtale A S]
    (f : S →ₐ[A] ResidueField R) : ∃ g : S →ₐ[A] R, ∀ s, residue R (g s) = f s := by
  obtain ⟨P⟩ : Nonempty (StandardEtalePresentation A S) := inferInstance
  obtain ⟨g, hg⟩ := stdEtale_pair_lift P.P (f.comp P.equivRing.symm.toAlgHom)
  refine ⟨g.comp P.equivRing.toAlgHom, fun s => ?_⟩
  simpa using DFunLike.congr_fun hg (P.equivRing s)
private theorem changeBase {B : Type*} [CommRing B] [Algebra A B] [Algebra B S]
    [IsScalarTower A B S] [Algebra.IsStandardEtale B S]
    (f : S →ₐ[A] ResidueField R) (g : B →ₐ[A] R)
    (hw : ∀ b, residue R (g b) = f (algebraMap B S b)) :
    ∃ g : S →ₐ[A] R, ∀ s, residue R (g s) = f s := by
  let := g.toAlgebra
  have : IsScalarTower A B R := .of_algebraMap_eq fun a => (g.commutes a).symm
  let F : S →ₐ[B] ResidueField R :=
    { f with
      commutes' := by
        intro b
        rw [IsScalarTower.algebraMap_apply B R (ResidueField R)]
        exact (hw b).symm }
  obtain ⟨g', hg'⟩ := stdEtale_lift F
  exact ⟨g'.restrictScalars A, hg'⟩
private theorem mv_surjective {ι : Type*} (f : MvPolynomial ι A →ₐ[A] ResidueField R) :
    ∃ g : MvPolynomial ι A →ₐ[A] R, ∀ p, residue R (g p) = f p := by
  choose r hr using fun i => residue_surjective (f (MvPolynomial.X i))
  have h : (IsScalarTower.toAlgHom A R (ResidueField R)).comp (MvPolynomial.aeval r) = f := by
    ext i
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
    exact hr i
  exact ⟨MvPolynomial.aeval r, DFunLike.congr_fun h⟩
theorem smooth_lift [Algebra.Smooth A S] (f : S →ₐ[A] ResidueField R) :
    ∃ g : S →ₐ[A] R, ∀ s, residue R (g s) = f s := by
  have := RingHom.ker_isPrime f.toRingHom
  obtain ⟨x, hx, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := A) (p := RingHom.ker f.toRingHom)
  have hx : IsUnit (f x) := isUnit_iff_ne_zero.mpr hx
  let f' : Localization.Away x →ₐ[A] ResidueField R := IsLocalization.Away.liftAlgHom x hx
  obtain ⟨g, hg⟩ := mv_surjective
    (f'.comp (IsScalarTower.toAlgHom A (MvPolynomial (Fin n) A) _))
  obtain ⟨g', hg'⟩ := changeBase f' g hg
  refine ⟨g'.comp (IsScalarTower.toAlgHom ..), fun s => ?_⟩
  rw [AlgHom.comp_apply, hg']
  simp [f']
end
variable {ι σ : Type*}
lemma standardSmooth_away_jacobian [Finite ι] [Finite σ]
    (P : Algebra.PreSubmersivePresentation A S ι σ) :
    Algebra.IsStandardSmooth A (Localization.Away P.jacobian) := by
  let Q := Algebra.PreSubmersivePresentation.localizationAway
    (Localization.Away P.jacobian) P.jacobian
  refine Algebra.SubmersivePresentation.isStandardSmooth
    ⟨Q.comp P, ?_⟩
  rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
    Algebra.smul_def, IsUnit.mul_iff]
  have : IsUnit (algebraMap S (Localization.Away P.jacobian) P.jacobian) :=
    IsLocalization.Away.algebraMap_isUnit _
  dsimp only [Q]
  rw [Algebra.PreSubmersivePresentation.localizationAway_jacobian]
  exact ⟨this, this⟩
lemma jacobian_lift [Finite ι] [Finite σ] [Algebra A R]
    (P : Algebra.PreSubmersivePresentation A S ι σ)
    (f : S →ₐ[A] ResidueField R) (h : IsUnit (f P.jacobian)) :
    ∃ g : S →ₐ[A] R, ∀ s, residue R (g s) = f s := by
  have := standardSmooth_away_jacobian P
  obtain ⟨g, hg⟩ := smooth_lift
    (IsLocalization.Away.liftAlgHom (S := Localization.Away P.jacobian) _ h)
  refine ⟨g.comp (IsScalarTower.toAlgHom ..), fun s => ?_⟩
  rw [AlgHom.comp_apply, hg]
  simp
lemma exists_mv_root [Fintype ι] [DecidableEq ι]
    (P : ι → MvPolynomial ι R) (b : ι → R)
    (hb : ∀ i, (P i).eval b ∈ maximalIdeal R)
    (hj : IsUnit (Matrix.of fun i j => (MvPolynomial.pderiv j (P i)).eval b).det) :
    ∃ a : ι → R, (∀ i, (P i).eval a = 0) ∧ ∀ i, a i - b i ∈ maximalIdeal R := by
  let I := Ideal.span (Set.range P)
  let Q : Algebra.PreSubmersivePresentation R (MvPolynomial ι R ⧸ I) ι ι :=
    ⟨Algebra.Presentation.naive, id, Function.injective_id⟩
  let f₀ : MvPolynomial ι R →ₐ[R] ResidueField R :=
    (Algebra.ofId _ _).comp (MvPolynomial.aeval b)
  have hI : I ≤ RingHom.ker f₀ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change residue R (MvPolynomial.aeval b (P i)) = 0
    rw [MvPolynomial.aeval_eq_eval, residue_eq_zero_iff]
    exact hb i
  let f := Ideal.Quotient.liftₐ I f₀ (fun _ h => hI h)
  have hu : IsUnit (f Q.jacobian) := by
    rw [Q.jacobian_eq_jacobiMatrix_det]
    change IsUnit (residue R (MvPolynomial.aeval b Q.jacobiMatrix.det))
    apply IsUnit.map
    rw [MvPolynomial.aeval_eq_eval, RingHom.map_det, ← Matrix.det_transpose]
    convert hj using 3
    ext i j
    simp [Algebra.PreSubmersivePresentation.jacobiMatrix_apply, Q]
  obtain ⟨g, hg⟩ := jacobian_lift Q f hu
  let a := fun i => g (Q.val i)
  have he : MvPolynomial.aeval a = g.comp (MvPolynomial.aeval Q.val) := by
    ext; simp [a]
  refine ⟨a, fun i => ?_, fun i => ?_⟩
  · change MvPolynomial.eval a (Q.relation i) = 0
    rw [← MvPolynomial.aeval_eq_eval, he, AlgHom.comp_apply, Q.aeval_val_relation, map_zero]
  · dsimp only [a]
    rw [← residue_eq_zero_iff, map_sub, hg, sub_eq_zero]
    change residue R (MvPolynomial.aeval b (MvPolynomial.X i)) = _
    rw [MvPolynomial.aeval_X]
end Hensel
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.Et.Strict ===
section
section
open CategoryTheory Limits AlgebraicGeometry
open IsLocalRing
noncomputable section
namespace OAI.NumberTheory.Transcendence
variable {X Y Z : Scheme.{0}} {R : Type} [CommRing R]
lemma spMap_inj {S : Type} [CommRing S] : Function.Injective (Sp.map (A := R) (B := S)) :=
  Function.LeftInverse.injective (g := Sp.pre) Sp.pre_map
lemma isOpenImmersion_of_section (f : Y ⟶ X)
    [IsOpenImmersion (pullback.diagonal f)] (s : X ⟶ Y) (hs : s ≫ f = 𝟙 _) :
    IsOpenImmersion s := by
  let P : MorphismProperty Scheme.{0} := @IsOpenImmersion
  have : P.HasOfPostcompProperty P.diagonal :=
    (MorphismProperty.hasOfPostcompProperty_iff_le_diagonal ..).mpr le_rfl
  exact P.of_postcomp (W' := P.diagonal) s f (by rw [MorphismProperty.diagonal_iff]; unfold P; infer_instance)
    (by rw [hs]; exact P.id_mem _)
lemma section_rigidity (f : Y ⟶ X) (s : X ⟶ Y) [IsOpenImmersion s]
    (hs : s ≫ f = 𝟙 _) (g : Z ⟶ Y) (h : Set.range g ⊆ Set.range s) :
    (g ≫ f) ≫ s = g := by
  rw [← IsOpenImmersion.lift_fac s g h, Category.assoc _ _ f, hs, Category.comp_id]
public structure IsStrictCenter (a : X) : Prop where
  section_through : ∀ {Y : Scheme.{0}} (f : Y ⟶ X) [Etale f] (y : Y), f y = a →
    ∃ s : X ⟶ Y, s ≫ f = 𝟙 _ ∧ s a = y
namespace IsStrictCenter
variable {a : X} (ha : IsStrictCenter a)
include ha
lemma isIso (f : Y ⟶ X) [IsOpenImmersion f] (h : a ∈ Set.range f) : IsIso f := by
  obtain ⟨y, h⟩ := h
  obtain ⟨s, hs, -⟩ := ha.section_through f y h
  exact ⟨s, (cancel_mono f).mp (by simp [hs]), hs⟩
lemma eq_top (U : X.Opens) (h : a ∈ U) : U = ⊤ := by
  have := ha.isIso U.ι ⟨⟨a, h⟩, rfl⟩
  apply top_unique
  intro x _
  obtain ⟨t, rfl⟩ := U.ι.surjective x
  exact t.property
lemma specializes (x : X) : x ⤳ a := by
  rw [specializes_iff_forall_open]
  intro s hs h
  change x ∈ (⟨s, hs⟩ : X.Opens)
  rw [ha.eq_top ⟨s, hs⟩ h]
  trivial
lemma isClosed : IsClosed ({a} : Set X) := by
  apply isClosed_of_closure_subset
  intro x hx
  exact ((ha.specializes x).antisymm (specializes_iff_mem_closure.mpr hx)).eq
lemma hom_ext {u v : X ⟶ Y} (f : Y ⟶ Z) [IsOpenImmersion (pullback.diagonal f)]
    (h : u ≫ f = v ≫ f) {T : Scheme.{0}} (p : T ⟶ X)
    (hp : a ∈ Set.range p) (h' : p ≫ u = p ≫ v) :
    u = v := by
  obtain ⟨t, ht⟩ := hp
  have := OverPoint.isOpenImmersion_equalizer f h
  have := ha.isIso (equalizer.ι u v)
    ⟨equalizer.lift p h' t, by rw [← Scheme.Hom.comp_apply, equalizer.lift_ι, ht]⟩
  exact (cancel_epi _).mp (equalizer.condition u v)
lemma eq_of_center {u v : X ⟶ Y} (f : Y ⟶ X) [IsOpenImmersion (pullback.diagonal f)]
    (hu : u ≫ f = 𝟙 _) (hv : v ≫ f = 𝟙 _) (h : u a = v a) :
    u = v := by
  have := isOpenImmersion_of_section f v hv
  have H := ha.eq_top (u ⁻¹ᵁ v.opensRange) ⟨a, h.symm⟩
  have w : Set.range u ⊆ Set.range v := by
    rintro _ ⟨x, rfl⟩
    change x ∈ u ⁻¹ᵁ v.opensRange
    rw [H]
    trivial
  simpa [hu] using (section_rigidity f v hv u w).symm
variable {K : Type} [Field K]
lemma section_with (f : Y ⟶ X) [Etale f] (p : Sp K ⟶ Y) (hp : f (p default) = a) :
    ∃ s : X ⟶ Y, s ≫ f = 𝟙 _ ∧ (p ≫ f) ≫ s = p := by
  obtain ⟨s, h₁, h₂⟩ := ha.section_through f _ hp
  have := isOpenImmersion_of_section f s h₁
  refine ⟨s, h₁, section_rigidity f s h₁ p ?_⟩
  rintro _ ⟨t, rfl⟩
  rw [Subsingleton.elim t default]
  exact ⟨a, h₂⟩
lemma exists_lift (f : Y ⟶ Z) [Etale f] (g : X ⟶ Z)
    (p : Sp K ⟶ Y) (q : Sp K ⟶ X) (hq : q default = a)
    (h : p ≫ f = q ≫ g) :
    ∃ l : X ⟶ Y, l ≫ f = g ∧ q ≫ l = p := by
  let t := pullback.lift p q h
  have ht : t ≫ pullback.snd f g = q := pullback.lift_snd ..
  obtain ⟨s, h₁, h₂⟩ := ha.section_with (pullback.snd f g) t
    (by rw [← Scheme.Hom.comp_apply, ht, hq])
  refine ⟨s ≫ pullback.fst _ _, ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, h₁, Category.id_comp]
  · rw [← Category.assoc, ← ht, h₂]
    exact pullback.lift_fst ..
lemma of_iso (e : X ⟶ Y) [IsIso e] : IsStrictCenter (e a) := by
  constructor
  intro Z f _ z hz
  obtain ⟨s, h₁, h₂⟩ := ha.section_through (f ≫ inv e) z
    (by rw [Scheme.Hom.comp_apply, hz, ← Scheme.Hom.comp_apply, IsIso.hom_inv_id]; rfl)
  refine ⟨inv e ≫ s, ?_, ?_⟩
  · apply (cancel_mono (inv e)).mp
    simp [h₁]
  · rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id_assoc, h₂]
end IsStrictCenter
namespace Hensel
variable [HenselianLocalRing R]
open IsLocalRing
lemma affine_smooth_section {A : Type} [CommRing A]
    (f : Sp A ⟶ Sp R) [Smooth f]
    (p : Sp (ResidueField R) ⟶ Sp A) (h : p ≫ f = Sp.map (residue R)) :
    ∃ s : Sp R ⟶ Sp A, s ≫ f = 𝟙 _ ∧ Sp.map (residue R) ≫ s = p := by
  obtain ⟨f, rfl⟩ : ∃ f', Sp.map f' = f := ⟨_, Sp.map_pre _⟩
  obtain ⟨p, rfl⟩ : ∃ p', Sp.map p' = p := ⟨_, Sp.map_pre _⟩
  let := f.toAlgebra
  have : Algebra.Smooth R A :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mp (show Smooth (Sp.map f) from inferInstance)
  rw [← Sp.map_comp] at h
  obtain ⟨g, hg⟩ := smooth_lift (R := R) (A := R)
    { p with commutes' := DFunLike.congr_fun (spMap_inj h) }
  refine ⟨Sp.map g.toRingHom, ?_, ?_⟩
  · rw [← Sp.map_comp, ← Sp.map_id]
    exact congrArg _ (RingHom.ext g.commutes)
  · rw [← Sp.map_comp]
    exact congrArg _ (RingHom.ext hg)
lemma smooth_section (f : X ⟶ Sp R) [Smooth f]
    (p : Sp (ResidueField R) ⟶ X) (h : p ≫ f = Sp.map (residue R)) :
    ∃ s : Sp R ⟶ X, s ≫ f = 𝟙 _ ∧ Sp.map (residue R) ≫ s = p := by
  obtain ⟨A, j, _, hj, -⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (x := p default) (U := ⊤) trivial
  have w : Set.range p ⊆ Set.range j := by
    rintro _ ⟨t, rfl⟩
    rwa [Subsingleton.elim t default]
  obtain ⟨s, hs₁, hs₂⟩ := affine_smooth_section (j ≫ f) (IsOpenImmersion.lift j p w)
    (by rw [IsOpenImmersion.lift_fac_assoc, h])
  exact ⟨s ≫ j, by rw [Category.assoc, hs₁], by
    rw [← Category.assoc, hs₂, IsOpenImmersion.lift_fac]⟩
lemma exists_lift (f : X ⟶ Y) [Smooth f] (g : Sp R ⟶ Y)
    (p : Sp (ResidueField R) ⟶ X)
    (h : p ≫ f = Sp.map (residue R) ≫ g) :
    ∃ l : Sp R ⟶ X, l ≫ f = g ∧ Sp.map (residue R) ≫ l = p := by
  obtain ⟨s, h₁, h₂⟩ := smooth_section (pullback.snd f g) (pullback.lift _ _ h)
    (pullback.lift_snd ..)
  exact ⟨s ≫ pullback.fst _ _, by
    rw [Category.assoc, pullback.condition, ← Category.assoc, h₁, Category.id_comp], by
    rw [← Category.assoc, h₂, pullback.lift_fst]⟩
end Hensel
lemma spMap_field_closed [IsLocalRing R] {K : Type} [Field K] (f : R →+* K)
    [IsLocalHom f] (x : Sp K) :
    Sp.map f x = closedPoint R := by
  rw [Subsingleton.elim x (closedPoint K)]
  exact comap_closedPoint f
lemma isStrictCenter_closedPoint (R : Type) [CommRing R] [StrictHenselian R] :
    IsStrictCenter (X := Sp R) (closedPoint R) where
  section_through f _ y hy := by
    obtain ⟨p, hp₁, hp₂⟩ := Scheme.exists_fac_of_etale_of_isSepClosed f (Sp.map (residue R)) y
      (hy.trans (spMap_field_closed ..).symm)
    obtain ⟨s, h₁, h₂⟩ := Hensel.smooth_section f p hp₁
    exact ⟨s, h₁, by rw [← h₂, Scheme.Hom.comp_apply, spMap_field_closed] at hp₂; exact hp₂⟩
lemma isStrictCenter_field {K : Type} [Field K] [IsSepClosed K] (a : Sp K) :
    IsStrictCenter a := by
  rw [Subsingleton.elim a (closedPoint K)]
  exact isStrictCenter_closedPoint _
open Polynomial
open scoped Polynomial
namespace StrictHenselian
lemma of_lift_simple [IsLocalRing R] {K : Type*} [Field K] [IsSepClosed K]
    (v : R →+* K) [IsLocalHom v]
    (h : ∀ p : R[X], p.Monic → ∀ a : K, p.eval₂ v a = 0 →
      p.derivative.eval₂ v a ≠ 0 → ∃ r : R, p.IsRoot r ∧ v r = a) :
    StrictHenselian R := by
  let f := ResidueField.lift v
  have he : f.comp (residue R) = v := by ext; simp [f]
  have he₁ (p : R[X]) (a : ResidueField R) : p.eval₂ v (f a) = f (aeval a p) := by
    rw [← he, aeval_def, ResidueField.algebraMap_eq]
    rw [← eval₂_map, eval₂_at_apply, Polynomial.eval_map]
  have : HenselianLocalRing R := by
    apply ((HenselianLocalRing.TFAE R).out 0 1 rfl rfl).mpr
    intro p hp a ha ha'
    obtain ⟨r, hr, hr'⟩ := h p hp (f a) (by rw [he₁, ha, map_zero])
      (by rw [he₁, _root_.map_ne_zero]; exact ha')
    exact ⟨r, hr, f.injective ((DFunLike.congr_fun he r).trans hr')⟩
  refine ⟨IsSepClosed.of_exists_root _ fun p hm hi hs => ?_⟩
  obtain ⟨a, ha⟩ := IsSepClosed.exists_eval₂_eq_zero f p hi.degree_pos.ne' hs
  have ha' : p.derivative.eval₂ f a ≠ 0 := by
    have := IsCoprime.map hs (eval₂RingHom f a)
    change IsCoprime (p.eval₂ f a) (p.derivative.eval₂ f a) at this
    intro h0; simp [ha, h0] at this
  obtain ⟨q, rfl, -, hq⟩ := lifts_and_natDegree_eq_and_monic
    (f := residue R) (p.lifts_iff_coeff_lifts.mpr (fun _ => residue_surjective _)) hm
  rw [derivative_map] at ha'
  rw [eval₂_map, he] at ha ha'
  obtain ⟨r, hr, -⟩ := h q hq a ha ha'
  exact ⟨residue R r, by rw [Polynomial.eval_map, eval₂_at_apply, hr, map_zero]⟩
end StrictHenselian
namespace Hensel
variable {A : Type} [CommRing A] {K : Type} [Field K]
public def EtaleLifting (i : A →+* R) (v : R →+* K) : Prop :=
  ∀ {B : Type} [CommRing B] (f : A →+* B), RingHom.Etale f →
    ∀ g : B →+* K, g.comp f = v.comp i →
      ∃ u : B →+* R, u.comp f = i ∧ v.comp u = g
namespace EtaleLifting
variable {i : A →+* R} {v : R →+* K} (h : EtaleLifting i v)
lemma of_scheme
    (h : ∀ {Y : Scheme.{0}} (f : Y ⟶ Sp A) [Etale f]
      (g : Sp K ⟶ Y), g ≫ f = Sp.map v ≫ Sp.map i →
        ∃ u : Sp R ⟶ Y, u ≫ f = Sp.map i ∧ Sp.map v ≫ u = g) :
    EtaleLifting i v := by
  intro B _ f hf g he
  have : Etale (Sp.map f) := HasRingHomProperty.Spec_iff.mpr hf
  obtain ⟨u, h₁, h₂⟩ := h (Sp.map f) (Sp.map g)
    (by rw [← Sp.map_comp, he, Sp.map_comp])
  exact ⟨Sp.pre u, spMap_inj (by rw [Sp.map_comp, Sp.map_pre, h₁]),
    spMap_inj (by rw [Sp.map_comp, Sp.map_pre, h₂])⟩
include h
lemma isUnit (a : A) (ha : IsUnit (v (i a))) : IsUnit (i a) := by
  obtain ⟨u, hu, -⟩ := h (algebraMap A (Localization.Away a))
    (RingHom.etale_algebraMap.mpr inferInstance)
    (IsLocalization.Away.lift a (g := v.comp i) ha) (by ext; simp)
  rw [← hu]
  exact (IsLocalization.Away.algebraMap_isUnit a).map u
lemma lift_simple (p : A[X]) (hp : p.Monic) (a : K)
    (ha : p.eval₂ (v.comp i) a = 0)
    (ha' : p.derivative.eval₂ (v.comp i) a ≠ 0) :
    ∃ r : R, (p.map i).IsRoot r ∧ v r = a := by
  let P : StandardEtalePair A := ⟨p, hp, derivative p, 1, 0, 1, by simp⟩
  let := (v.comp i).toAlgebra
  let g := P.lift a ⟨ha, isUnit_iff_ne_zero.mpr ha'⟩
  obtain ⟨u, h₁, h₂⟩ := h (algebraMap A P.Ring)
    (RingHom.etale_algebraMap.mpr inferInstance) g.toRingHom
    (RingHom.ext g.commutes)
  refine ⟨u P.X, ?_, (DFunLike.congr_fun h₂ _).trans (P.lift_X ..)⟩
  let := i.toAlgebra
  let f : P.Ring →ₐ[A] R := { u with commutes' := DFunLike.congr_fun h₁ }
  rw [Polynomial.IsRoot, Polynomial.eval_map]
  exact (P.hasMap_X.map f).1
end EtaleLifting
end Hensel
lemma isLocalRing_of_local {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing S]
    (f : R →+* S) [IsLocalHom f] : IsLocalRing R := by
  have := f.domain_nontrivial
  apply of_isUnit_or_isUnit_of_isUnit_add
  intro x y h
  rw [← isUnit_map_iff f, ← isUnit_map_iff f y]
  exact isUnit_or_isUnit_of_isUnit_add (by rw [← map_add]; exact h.map f)
lemma StrictHenselian.of_approx {K : Type} [Field K] [IsSepClosed K]
    (v : R →+* K)
    (h : ∀ s : Set R, s.Finite →
      ∃ (A : Type) (_ : CommRing A) (i : A →+* R),
        Hensel.EtaleLifting i v ∧ s ⊆ Set.range i) :
    IsLocalHom v ∧ StrictHenselian R := by
  have : IsLocalHom v := by
    constructor
    intro x
    obtain ⟨A, _, i, hi, hx⟩ := h _ (Set.finite_singleton x)
    obtain ⟨a, rfl⟩ := hx (Set.mem_singleton x)
    exact hi.isUnit a
  have := isLocalRing_of_local v
  refine ⟨inferInstance, of_lift_simple v ?_⟩
  intro p hp a ha ha'
  obtain ⟨A, _, i, hi, hr⟩ := h _ (p.support.finite_toSet.image p.coeff)
  have hl : p ∈ lifts i := by
    apply p.lifts_iff_coeff_lifts.mpr
    intro n
    by_cases hn : p.coeff n = 0
    · exact ⟨0, (map_zero i).trans hn.symm⟩
    · exact hr ⟨n, mem_support_iff.mpr hn, rfl⟩
  obtain ⟨q, rfl, -, hq⟩ := lifts_and_natDegree_eq_and_monic hl hp
  rw [derivative_map] at ha'
  rw [eval₂_map] at ha ha'
  exact hi.lift_simple q hq a ha ha'
lemma strict_of_center {a : Sp R} (ha : IsStrictCenter a) :
    StrictHenselian R := by
  obtain ⟨x, rfl⟩ := OverPoint.center_surjective a
  apply (StrictHenselian.of_approx (Sp.pre x.hom) ?_).2
  intro s _
  refine ⟨R, inferInstance, RingHom.id _, Hensel.EtaleLifting.of_scheme ?_, fun r _ => ⟨r, rfl⟩⟩
  intro Y f _ g hg
  exact ha.exists_lift _ _ _ _ (by rw [Sp.map_pre]; rfl) hg
lemma IsStrictCenter.unique {a b : X} (ha : IsStrictCenter a) (hb : IsStrictCenter b) :
    a = b :=
  ((hb.specializes a).antisymm (ha.specializes b)).eq
theorem isStrictCenter_iff (a : X) :
    IsStrictCenter a ↔ ∃ (R : Type) (_ : CommRing R) (_ : StrictHenselian R)
      (e : Sp R ≅ X), e.hom (closedPoint R) = a := by
  constructor
  · intro ha
    obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
      (x := a) (U := ⊤) trivial
    have := ha.isIso j hj
    have := strict_of_center (ha.of_iso (inv j))
    exact ⟨R, _, this, asIso j,
      ((isStrictCenter_closedPoint R).of_iso j).unique ha⟩
  · rintro ⟨R, _, _, e, rfl⟩
    exact (isStrictCenter_closedPoint R).of_iso e.hom
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.Et.Basis ===
section
section
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace OAI.NumberTheory.Transcendence.OverPoint
variable {X Y : Scheme.{0}}
public structure AffineBasis (x : X.GeomPt) where
  Idx : Type
  [order : Preorder Idx]
  [directed : IsDirectedOrder Idx]
  [nonempty : Nonempty Idx]
  ring : Idx → Type
  [cr : ∀ i, CommRing (ring i)]
  map (i : Idx) : Sp (ring i) ⟶ X
  [et : ∀ i, Etale (map i)]
  pt (i : Idx) : x.Lift (map i)
  trans {i j : Idx} (h : i ≤ j) : Sp (ring j) ⟶ Sp (ring i)
  trans_id (i : Idx) : trans (le_refl i) = 𝟙 _
  trans_comp {i j k : Idx} (h₁ : i ≤ j) (h₂ : j ≤ k) :
    trans h₂ ≫ trans h₁ = trans (h₁.trans h₂)
  trans_map {i j : Idx} (h : i ≤ j) : trans h ≫ map i = map j
  pt_trans {i j : Idx} (h : i ≤ j) : (pt j).hom ≫ trans h = (pt i).hom
  dominates (i : Idx) {Y : Scheme.{0}} (f : Y ⟶ Sp (ring i)) [Etale f]
    (t : (pt i).up.Lift f) :
    ∃ j, ∃ h : i ≤ j, ∃ g : Sp (ring j) ⟶ Y, g ≫ f = trans h ∧ (pt j).hom ≫ g = t.hom
namespace AffineBasis
variable {x : X.GeomPt}
public instance (B : AffineBasis x) : Preorder B.Idx := B.order
public instance (B : AffineBasis x) : IsDirectedOrder B.Idx := B.directed
public instance (B : AffineBasis x) : Nonempty B.Idx := B.nonempty
public instance (B : AffineBasis x) (i : B.Idx) : CommRing (B.ring i) := B.cr i
public instance (B : AffineBasis x) (i : B.Idx) : Etale (B.map i) := B.et i
@[simp] theorem trans_id_simp (B : AffineBasis x) (i : B.Idx) : B.trans (le_refl i) = 𝟙 (Sp (B.ring i)) := B.trans_id i
@[simp] theorem trans_comp_simp (B : AffineBasis x) {i j k : B.Idx} (h₁ : i ≤ j) (h₂ : j ≤ k) :
    B.trans h₂ ≫ B.trans h₁ = B.trans (h₁.trans h₂) := B.trans_comp h₁ h₂
@[simp] theorem trans_comp_assoc (B : AffineBasis x) {i j k : B.Idx} (h₁ : i ≤ j) (h₂ : j ≤ k) {Z : Scheme.{0}} (h : Sp (B.ring i) ⟶ Z) :
    B.trans h₂ ≫ B.trans h₁ ≫ h = B.trans (h₁.trans h₂) ≫ h := by rw [← Category.assoc, B.trans_comp]
@[simp] theorem trans_map_simp (B : AffineBasis x) {i j : B.Idx} (h : i ≤ j) : B.trans h ≫ B.map i = B.map j := B.trans_map h
@[simp] theorem trans_map_assoc (B : AffineBasis x) {i j : B.Idx} (h : i ≤ j) {Z : Scheme.{0}} (f : X ⟶ Z) :
    B.trans h ≫ B.map i ≫ f = B.map j ≫ f := by rw [← Category.assoc, B.trans_map]
@[simp] theorem pt_trans_simp (B : AffineBasis x) {i j : B.Idx} (h : i ≤ j) : (B.pt j).hom ≫ B.trans h = (B.pt i).hom := B.pt_trans h
@[simp] theorem pt_trans_assoc (B : AffineBasis x) {i j : B.Idx} (h : i ≤ j) {Z : Scheme.{0}} (f : Sp (B.ring i) ⟶ Z) :
    (B.pt j).hom ≫ B.trans h ≫ f = (B.pt i).hom ≫ f := by rw [← Category.assoc, B.pt_trans]
variable {x : X.GeomPt} (B : x.AffineBasis)
lemma exists_factor {f : Y ⟶ X} [Etale f] (t : x.Lift f) :
    ∃ i, ∃ g : Sp (B.ring i) ⟶ Y, g ≫ f = B.map i ∧ (B.pt i).hom ≫ g = t.hom := by
  obtain ⟨i⟩ := B.nonempty
  let p := pullback.lift (B.pt i).hom t.hom ((B.pt i).fac.trans t.fac.symm)
  obtain ⟨j, h, g, hg₁, hg₂⟩ := B.dominates i (pullback.fst (B.map i) f)
    ⟨p, pullback.lift_fst ..⟩
  change _ = p at hg₂
  refine ⟨j, g ≫ pullback.snd _ _, ?_, ?_⟩
  · rw [Category.assoc, ← pullback.condition, ← Category.assoc, hg₁, trans_map]
  · rw [← Category.assoc, hg₂]; exact pullback.lift_snd ..
end AffineBasis
public structure SmallAtlas (X : Scheme.{0}) where
  Idx : Type
  ring : Idx → Type
  [cr : ∀ i, CommRing (ring i)]
  map (i : Idx) : Sp (ring i) ⟶ X
  [et : ∀ i, Etale (map i)]
  covers {Y : Scheme.{0}} (f : Y ⟶ X) [Etale f] (y : Y) :
    ∃ i, ∃ g : Sp (ring i) ⟶ Y, IsOpenImmersion g ∧ g ≫ f = map i ∧ y ∈ Set.range g
public instance _mtInst_60 : {X : AlgebraicGeometry.Scheme.{0}} → (self : OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas X) → (i : self.Idx) → CommRing.{0} (self.ring i) := @_root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.cr
public instance _mtInst_61 : ∀ {X : AlgebraicGeometry.Scheme.{0}} (self : OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas X) (i : self.Idx), AlgebraicGeometry.Etale.{0} (self.map i) := @_root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.et
public instance : Nonempty (SmallAtlas X) := by
  let e := equivSmallModel.{0} X.AffineEtale
  let R (i) := (e.inverse.obj i).left.unop
  refine ⟨{
    Idx := SmallModel.{0} X.AffineEtale
    ring := fun i => R i
    map := fun i => (e.inverse.obj i).hom
    et := fun i => (e.inverse.obj i).prop
    covers := ?_
  }⟩
  intro Y f _ y
  obtain ⟨A, g, hg, ⟨a, ha⟩, -⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (x := y) (U := ⊤) trivial
  let U := Scheme.AffineEtale.mk (g ≫ f)
  let i := e.functor.obj U
  let h := (Scheme.AffineEtale.Spec X ⋙ Scheme.Etale.forget X).mapIso (e.unitIso.app U).symm
  let l : Sp (R i) ⟶ Spec A := h.hom.left
  have : IsIso l := ((CategoryTheory.Over.forget X).mapIso h).isIso_hom
  refine ⟨i, l ≫ g, inferInstance, ?_, ?_⟩
  · rw [Category.assoc]
    exact Over.w h.hom
  · obtain ⟨b, hb⟩ := l.surjective a
    exact ⟨b, show g (l b) = _ by rw [hb, ha]⟩
namespace SmallAtlas
variable (A : SmallAtlas X) (x : X.GeomPt)
public structure Nbhd where
  i : A.Idx
  pt : x.Lift (A.map i)
namespace Nbhd
variable {A x}
public abbrev sp (N : A.Nbhd x) := Sp (A.ring N.i)
public abbrev map (N : A.Nbhd x) : N.sp ⟶ X := A.map N.i
public structure Hom (M N : A.Nbhd x) where
  left : M.sp ⟶ N.sp
  w : left ≫ N.map = M.map
  fac : M.pt.hom ≫ left = N.pt.hom
theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.Nbhd.Hom.ext : ∀ {X : AlgebraicGeometry.Scheme.{0}} {A : OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas X} {x : X.GeomPt} {M N : A.Nbhd x} {x_1 y : M.Hom N}, Eq.{1} x_1.left y.left → Eq.{1} x_1 y := by intros; rename_i _x _y _h1; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.Nbhd.Hom.ext_iff : ∀ {X : AlgebraicGeometry.Scheme.{0}} {A : OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas X} {x : X.GeomPt} {M N : A.Nbhd x} {x_1 y : M.Hom N}, Eq.{1} x_1 y ↔ Eq.{1} x_1.left y.left := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.Nbhd.Hom.ext; exact _h⟩
@[simp] theorem _mtSimp_62 : ∀ {X : AlgebraicGeometry.Scheme.{0}} {A : OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas X} {x : X.GeomPt} {M N : A.Nbhd x} (self : M.Hom N), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} self.left N.map) M.map := @_root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.Nbhd.Hom.w
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.Nbhd.Hom.w_assoc : ∀ {X : AlgebraicGeometry.Scheme.{0}} {A : OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas X} {x : X.GeomPt} {M N : A.Nbhd x} (self : M.Hom N) {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} X Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} self.left (CategoryTheory.CategoryStruct.comp.{0, 1} N.map h)) (CategoryTheory.CategoryStruct.comp.{0, 1} M.map h) := by intros; simp only [← CategoryTheory.Category.assoc, _root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.Nbhd.Hom.w, CategoryTheory.Category.id_comp]
@[simp] theorem _mtSimp_63 : ∀ {X : AlgebraicGeometry.Scheme.{0}} {A : OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas X} {x : X.GeomPt} {M N : A.Nbhd x} (self : M.Hom N), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{1} M.pt) self.left) (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{1} N.pt) := @_root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.Nbhd.Hom.fac
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.Nbhd.Hom.fac_assoc : ∀ {X : AlgebraicGeometry.Scheme.{0}} {A : OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas X} {x : X.GeomPt} {M N : A.Nbhd x} (self : M.Hom N) {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} N.sp Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{1} M.pt) (CategoryTheory.CategoryStruct.comp.{0, 1} self.left h)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{1} N.pt) h) := by intros; simp only [← CategoryTheory.Category.assoc, _root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.Nbhd.Hom.fac, CategoryTheory.Category.id_comp]
public instance : SmallCategory (A.Nbhd x) where
  Hom := Hom
  id M := ⟨𝟙 _, Category.id_comp _, Category.comp_id _⟩
  comp f g := ⟨f.left ≫ g.left, by simp, by simp⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc ..)
variable (A)
private lemma factor {f : Y ⟶ X} [Etale f] (t : x.Lift f) :
    ∃ N : A.Nbhd x, ∃ g : N.sp ⟶ Y, g ≫ f = N.map ∧ N.pt.hom ≫ g = t.hom := by
  obtain ⟨i, g, hg, h, ht⟩ := A.covers f t.up.center
  obtain ⟨s⟩ := (t.up.nonempty_lift_iff g).mpr ht
  exact ⟨⟨i, s.hom, by rw [← h, s.fac_assoc]; exact t.fac⟩, g, h, s.fac⟩
variable {A}
private lemma factor' (N : A.Nbhd x) {f : Y ⟶ N.sp} [Etale f] (t : N.pt.up.Lift f) :
    ∃ M : A.Nbhd x, ∃ u : M ⟶ N, ∃ g : M.sp ⟶ Y,
      g ≫ f = u.left ∧ M.pt.hom ≫ g = t.hom := by
  obtain ⟨M, g, h₁, h₂⟩ := factor A (x := x) (f := f ≫ N.map)
    ⟨t.hom, by rw [t.fac_assoc]; exact N.pt.fac⟩
  change _ = t.hom at h₂
  refine ⟨M, ⟨g ≫ f, by rwa [Category.assoc], ?_⟩, g, rfl, h₂⟩
  rw [← Category.assoc, h₂]; exact t.fac
public instance : IsCofiltered (A.Nbhd x) where
  nonempty := by
    obtain ⟨N, -⟩ := factor A (x := x) (f := 𝟙 X) ⟨x.hom, Category.comp_id _⟩
    exact ⟨N⟩
  cone_objs M N := by
    let p := pullback.lift M.pt.hom N.pt.hom (M.pt.fac.trans N.pt.fac.symm)
    obtain ⟨T, u, g, h₁, h₂⟩ := factor' M (f := pullback.fst M.map N.map)
      ⟨p, pullback.lift_fst ..⟩
    change _ = p at h₂
    refine ⟨T, u, ⟨g ≫ pullback.snd _ _, ?_, ?_⟩, trivial⟩
    · rw [Category.assoc, ← pullback.condition, ← Category.assoc, h₁, u.w]
    · rw [← Category.assoc, h₂]; exact pullback.lift_snd ..
  cone_maps {M N} u v := by
    have := isOpenImmersion_equalizer N.map (u.w.trans v.w.symm)
    obtain ⟨t⟩ := (M.pt.up.nonempty_lift_equalizer u.left v.left).mpr
      ((push_eq_iff ..).mpr (u.fac.trans v.fac.symm))
    obtain ⟨T, a, g, h, -⟩ := factor' M t
    refine ⟨T, a, Hom.ext ?_⟩
    change a.left ≫ u.left = a.left ≫ v.left
    rw [← h, Category.assoc, Category.assoc, equalizer.condition]
private lemma factors_initial {C D : Type} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) [IsCofiltered C] [F.Initial] {d : D} {c : C} (f : d ⟶ F.obj c) :
    ∃ k, ∃ u : k ⟶ c, ∃ v : F.obj k ⟶ d, v ≫ f = F.map u := by
  obtain ⟨a, ⟨g⟩⟩ := (F.initial_iff_of_isCofiltered.mp inferInstance).1 d
  obtain ⟨b, p, q, -⟩ := IsCofilteredOrEmpty.cone_objs a c
  obtain ⟨k, t, ht⟩ := Functor.Initial.exists_eq F (F.map p ≫ g ≫ f) (F.map q)
  exact ⟨k, t ≫ q, F.map t ≫ F.map p ≫ g, by rw [Category.assoc, Category.assoc, ht, F.map_comp]⟩
open Opposite
variable (A x) in
include A in
private theorem basis_exists : Nonempty (AffineBasis x) := by
  obtain ⟨I, _, _, _, G, _⟩ := IsFiltered.exists_directed (A.Nbhd x)ᵒᵖ
  let F := G.leftOp
  have : F.Initial := by unfold F; infer_instance
  refine ⟨{
    Idx := I
    ring := fun i => A.ring (F.obj (op i)).i
    map := fun i => (F.obj (op i)).map
    pt := fun i => (F.obj (op i)).pt
    trans := fun h => (F.map (homOfLE h).op).left
    trans_id := fun i => congrArg Hom.left (F.map_id _)
    trans_comp := ?_
    trans_map := fun _ => Hom.w _
    pt_trans := fun _ => Hom.fac _
    dominates := ?_
  }⟩
  · intro i j k h₁ h₂
    exact congrArg Hom.left (F.map_comp (homOfLE h₂).op (homOfLE h₁).op).symm
  · intro i Y f _ t
    obtain ⟨M, u, g, h₁, h₂⟩ := factor' (F.obj (op i)) t
    obtain ⟨k, p, q, h⟩ := factors_initial F u
    refine ⟨k.unop, leOfHom p.unop, q.left ≫ g, ?_, ?_⟩
    · rw [Category.assoc, h₁]
      exact congrArg Hom.left h
    · rw [q.fac_assoc, h₂]
end Nbhd
end SmallAtlas
public instance (x : X.GeomPt) : Nonempty (AffineBasis x) :=
  SmallAtlas.Nbhd.basis_exists (Classical.ofNonempty : SmallAtlas X) x
public def basis (x : X.GeomPt) : AffineBasis x := Classical.ofNonempty
end OAI.NumberTheory.Transcendence.OverPoint
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Scheme.Stalk ===
section
section
noncomputable section
namespace AlgebraicGeometry.Scheme
universe u
open CategoryTheory Filter Topology
variable (X : Scheme.{u})
public def Os (x : X) : Type u := X.presheaf.stalk x
public instance (x : X) : CommRing (X.Os x) :=
  inferInstanceAs <| CommRing (X.presheaf.stalk x)
public instance (x : X) : IsLocalRing (X.Os x) := by
  exact inferInstanceAs <| IsLocalRing (X.presheaf.stalk x)
public def germOs (U : X.Opens) (x : X) (hx : x ∈ U) : Γ(X, U) →+* X.Os x :=
  (X.presheaf.germ U x hx).hom
public abbrev Raw : Type u := (x : X) → X.Os x
public def RegAt (x : X) (s : X.Raw) : Prop :=
  ∃ (U : X.Opens) (_ : x ∈ U) (t : Γ(X, U)), ∀ y hy, s y = X.germOs U y hy t
public def RegOn (U : Set X) (s : X.Raw) : Prop :=
  ∀ x ∈ U, X.RegAt x s
open Classical in
public def rawOf (U : X.Opens) (t : Γ(X, U)) : X.Raw :=
  fun x ↦ if h : x ∈ U then X.germOs U x h t else 0
variable {X} {Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
public def Hom.mapOs (x : X) : Y.Os (f x) →+* X.Os x :=
  (f.stalkMap x).hom
public def Hom.mapOs' (x : X) (y : Y) (h : f x = y) : Y.Os y →+* X.Os x :=
  h ▸ f.mapOs x
public def Hom.rawMap : Y.Raw →+* X.Raw where
  toFun s x := f.mapOs x (s (f x))
  map_zero' := funext fun _ ↦ map_zero _
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_one' := funext fun _ ↦ map_one _
  map_mul' _ _ := funext fun _ ↦ map_mul _ _ _
namespace Hom
public instance (x : X) : IsLocalHom (f.mapOs x) :=
  inferInstanceAs <| IsLocalHom (f.stalkMap x).hom
public instance (x : X) (y : Y) (h : f x = y) : IsLocalHom (f.mapOs' x y h) := by
  subst y
  exact inferInstanceAs <| IsLocalHom (f.mapOs x)
lemma mapOs'_rfl (x : X) : f.mapOs' x _ rfl = f.mapOs x := rfl
lemma mapOs_germOs (U : Y.Opens) (x : X) (hx : f x ∈ U) (s : Γ(Y, U)) :
    f.mapOs x (Y.germOs U _ hx s) = X.germOs (f ⁻¹ᵁ U) x hx (f.app U s) :=
  f.germ_stalkMap_apply U x hx s
lemma mapOs'_germOs (U : Y.Opens) (x : X) (y : Y) (h : f x = y) (hy : y ∈ U) (s : Γ(Y, U)) :
    f.mapOs' x y h (Y.germOs U y hy s) =
      X.germOs (f ⁻¹ᵁ U) x (show f x ∈ U by exact h.symm ▸ hy) (f.app U s) := by
  subst y; exact f.mapOs_germOs U x hy s
lemma rawMap_apply (s : Y.Raw) (x : X) :
    f.rawMap s x = f.mapOs x (s (f x)) := rfl
lemma rawMap_apply' (s : Y.Raw) (x : X) (y : Y) (h : f x = y) :
    f.rawMap s x = f.mapOs' x y h (s y) := by
  subst y; rfl
lemma id_mapOs (x : X) : (𝟙 X : X ⟶ X).mapOs x = RingHom.id (X.Os x) :=
  CommRingCat.hom_ext_iff.mp (stalkMap_id X x)
lemma comp_mapOs (x : X) :
    (f ≫ g).mapOs x = (f.mapOs x).comp (g.mapOs (f x)) :=
  CommRingCat.hom_ext_iff.mp (f.stalkMap_comp g x)
@[simp] lemma id_rawMap (X : Scheme.{u}) : (𝟙 X : X ⟶ X).rawMap = RingHom.id X.Raw := by
  apply RingHom.ext
  intro s
  funext x
  exact DFunLike.congr_fun (id_mapOs x) _
@[simp] lemma comp_rawMap : (f ≫ g).rawMap = f.rawMap.comp g.rawMap := by
  apply RingHom.ext
  intro s
  funext x
  exact DFunLike.congr_fun (f.comp_mapOs g x) _
lemma id_mapOs' (x : X) : (𝟙 X : X ⟶ X).mapOs' x x rfl = RingHom.id (X.Os x) :=
  id_mapOs x
lemma comp_mapOs' (x : X) (y : Y) (z : Z) (h : f x = y) (i : g y = z) :
    (f ≫ g).mapOs' x z ((congrArg g h).trans i) =
      (f.mapOs' x y h).comp (g.mapOs' y z i) := by
  subst y z; exact f.comp_mapOs g x
end Hom
variable (X)
lemma germOs_res {U V : X.Opens} (i : U ⟶ V) (x : X) (hx : x ∈ U) (s : Γ(X, V)) :
    X.germOs U x hx (X.presheaf.map i.op s) =
      X.germOs V x (i.le hx) s :=
  X.presheaf.germ_res_apply i x hx s
lemma exists_germOs_eq {x : X} (a : X.Os x) :
    ∃ (U : X.Opens) (hx : x ∈ U) (s : Γ(X, U)), X.germOs U x hx s = a :=
  X.presheaf.exists_germ_eq a
lemma rawOf_apply {U : X.Opens} (t : Γ(X, U)) {x : X} (hx : x ∈ U) :
    X.rawOf U t x = X.germOs U x hx t := dif_pos hx
lemma regOn_rawOf (U : X.Opens) (t : Γ(X, U)) : X.RegOn U (X.rawOf U t) :=
  fun _ hx ↦ ⟨U, hx, t, fun _ hy ↦ X.rawOf_apply t hy⟩
lemma germOs_ext {U : X.Opens} {s t : Γ(X, U)}
    (h : ∀ y hy, X.germOs U y hy s = X.germOs U y hy t) : s = t :=
  TopCat.Presheaf.section_ext X.sheaf U s t h
lemma exists_regAt {x : X} (a : X.Os x) : ∃ s : X.Raw, X.RegAt x s ∧ s x = a := by
  obtain ⟨U, hx, t, rfl⟩ := X.exists_germOs_eq a
  exact ⟨_, X.regOn_rawOf U t x hx, X.rawOf_apply t hx⟩
variable {X} {x : X} {s t : X.Raw}
lemma RegAt.eventually (h : X.RegAt x s) : ∀ᶠ y in 𝓝 x, X.RegAt y s := by
  obtain ⟨U, hx, a, ha⟩ := h
  exact mem_of_superset (U.isOpen.mem_nhds hx) fun _ hy ↦ ⟨U, hy, a, ha⟩
lemma RegAt.exists_mem (h : X.RegAt x s) {P : X → Prop} (hP : ∀ᶠ y in 𝓝 x, P y) :
    ∃ (U : X.Opens) (_ : x ∈ U) (_ : ∀ y ∈ U, P y) (a : Γ(X, U)),
      ∀ y hy, s y = X.germOs U y hy a := by
  obtain ⟨V, hx, a, ha⟩ := h
  obtain ⟨U, hU, op, hx⟩ := mem_nhds_iff.mp (inter_mem (V.isOpen.mem_nhds hx) hP)
  let i : (⟨U, op⟩ : X.Opens) ⟶ V := homOfLE fun _ hy ↦ (hU hy).1
  exact ⟨⟨U, op⟩, hx, fun _ hy ↦ (hU hy).2, X.presheaf.map i.op a, fun y hy ↦
    (ha y (i.le hy)).trans (X.germOs_res i y hy a).symm⟩
lemma RegAt.congr (h : X.RegAt x s) (e : ∀ᶠ y in 𝓝 x, s y = t y) : X.RegAt x t := by
  obtain ⟨U, hx, hU, a, ha⟩ := h.exists_mem e
  exact ⟨U, hx, a, fun y hy ↦ (hU y hy).symm.trans (ha y hy)⟩
lemma RegAt.eventuallyEq (hs : X.RegAt x s) (ht : X.RegAt x t) (h : s x = t x) :
    ∀ᶠ y in 𝓝 x, s y = t y := by
  obtain ⟨U, hxU, a, ha⟩ := hs
  obtain ⟨V, hxV, b, hb⟩ := ht
  rw [ha x hxU, hb x hxV] at h
  obtain ⟨W, hx, i, j, h'⟩ := X.presheaf.germ_eq x hxU hxV a b h
  filter_upwards [W.isOpen.mem_nhds hx] with y hy
  rw [ha y (i.le hy), hb y (j.le hy), ← X.germOs_res i y hy, ← X.germOs_res j y hy, h']
lemma RegOn.exists_section {U : X.Opens} (h : X.RegOn U s) :
    ∃ a : Γ(X, U), ∀ y hy, X.germOs U y hy a = s y := by
  choose V hx hV b hb using fun x : U ↦
    (h x x.2).exists_mem (P := (· ∈ U)) (U.isOpen.mem_nhds x.2)
  let i (x : U) : V x ⟶ U := homOfLE fun _ hy ↦ hV x _ hy
  have cov : U ≤ ⨆ x, V x := fun y hy ↦
    le_iSup V (⟨y,hy⟩ : U) (hx ⟨y,hy⟩)
  obtain ⟨a, ha, -⟩ := X.sheaf.existsUnique_gluing' V U i cov b (by
    intro x y
    apply X.germOs_ext
    intro z hz
    refine (X.germOs_res (homOfLE inf_le_left) z hz (b x)).trans
      (Eq.trans ?_ (X.germOs_res (homOfLE inf_le_right) z hz (b y)).symm)
    exact (hb x z hz.1).symm.trans (hb y z hz.2))
  refine ⟨a, fun y hy ↦ ?_⟩
  let x : U := ⟨y,hy⟩
  erw [← X.germOs_res (i x) y (hx x)]
  exact (congrArg _ (ha x)).trans (hb x y _).symm
public def RegOn.sectionOf {U : X.Opens} (h : X.RegOn U s) : Γ(X, U) :=
  h.exists_section.choose
@[simp]
lemma RegOn.germOs_sectionOf {U : X.Opens} (h : X.RegOn U s) (y : X) (hy : y ∈ U) :
    X.germOs U y hy h.sectionOf = s y :=
  h.exists_section.choose_spec y hy
lemma RegAt.map (x : X) {s : Y.Raw} (h : Y.RegAt (f x) s) : X.RegAt x (f.rawMap s) := by
  obtain ⟨U, hx, a, ha⟩ := h
  exact ⟨f ⁻¹ᵁ U, hx, f.app U a, fun y hy ↦ by
    rw [f.rawMap_apply, ha (f y) hy]
    erw [f.mapOs_germOs]⟩
lemma RegOn.map {U : Set Y} {s : Y.Raw} (h : Y.RegOn U s) :
    X.RegOn (f ⁻¹' U) (f.rawMap s) :=
  fun x hx ↦ (h (f x) hx).map f x
lemma RegOn.mono {U V : Set X} (h : X.RegOn U s) (le : V ⊆ U) : X.RegOn V s :=
  fun y hy ↦ h y (le hy)
lemma RegAt.exists_regOn (h : X.RegAt x s) : ∃ U : X.Opens, x ∈ U ∧ X.RegOn U s := by
  obtain ⟨U, hx, a, ha⟩ := h
  exact ⟨U, hx, fun _ hy ↦ ⟨U, hy, a, ha⟩⟩
lemma RegAt.exists₂ (hs : X.RegAt x s) (ht : X.RegAt x t) :
    ∃ (U : X.Opens) (_ : x ∈ U) (a b : Γ(X, U)),
      (∀ y hy, s y = X.germOs U y hy a) ∧ ∀ y hy, t y = X.germOs U y hy b := by
  obtain ⟨U, hx, h, a, ha⟩ := hs.exists_mem ht.eventually
  have h : X.RegOn U t := h
  exact ⟨U, hx, a, h.sectionOf, ha, fun y hy ↦ (h.germOs_sectionOf y hy).symm⟩
variable {U : Set X}
lemma RegAt.neg (hs : X.RegAt x s) : X.RegAt x (-s) := by
  obtain ⟨U, hx, a, ha⟩ := hs
  exact ⟨U, hx, -a, fun y hy ↦ by rw [Pi.neg_apply, ha y hy, map_neg]⟩
lemma RegOn.neg (hs : X.RegOn U s) : X.RegOn U (-s) := fun y hy ↦ (hs y hy).neg
lemma RegAt.add (hs : X.RegAt x s) (ht : X.RegAt x t) : X.RegAt x (s + t) := by
  obtain ⟨V, hx, a, b, ha, hb⟩ := hs.exists₂ ht
  exact ⟨V, hx, a + b, fun y hy ↦ by rw [Pi.add_apply, ha y hy, hb y hy, map_add]⟩
lemma RegOn.add (hs : X.RegOn U s) (ht : X.RegOn U t) : X.RegOn U (s + t) :=
  fun y hy ↦ (hs y hy).add (ht y hy)
lemma RegAt.sub (hs : X.RegAt x s) (ht : X.RegAt x t) : X.RegAt x (s - t) := by
  obtain ⟨V, hx, a, b, ha, hb⟩ := hs.exists₂ ht
  exact ⟨V, hx, a - b, fun y hy ↦ by rw [Pi.sub_apply, ha y hy, hb y hy, map_sub]⟩
lemma RegOn.sub (hs : X.RegOn U s) (ht : X.RegOn U t) : X.RegOn U (s - t) :=
  fun y hy ↦ (hs y hy).sub (ht y hy)
lemma RegAt.mul (hs : X.RegAt x s) (ht : X.RegAt x t) : X.RegAt x (s * t) := by
  obtain ⟨V, hx, a, b, ha, hb⟩ := hs.exists₂ ht
  exact ⟨V, hx, a * b, fun y hy ↦ by rw [Pi.mul_apply, ha y hy, hb y hy, map_mul]⟩
lemma RegOn.mul (hs : X.RegOn U s) (ht : X.RegOn U t) : X.RegOn U (s * t) :=
  fun y hy ↦ (hs y hy).mul (ht y hy)
variable (X)
@[simp] lemma regAt_zero (x : X) : X.RegAt x 0 :=
  ⟨⊤, trivial, 0, fun _ _ ↦ (map_zero _).symm⟩
@[simp] lemma regAt_one (x : X) : X.RegAt x 1 :=
  ⟨⊤, trivial, 1, fun _ _ ↦ (map_one _).symm⟩
@[simp] lemma regOn_zero (U : Set X) : X.RegOn U 0 := fun y _ ↦ X.regAt_zero y
@[simp] lemma regOn_one (U : Set X) : X.RegOn U 1 := fun y _ ↦ X.regAt_one y
public def regAtSubring (x : X) : Subring X.Raw where
  carrier := {s | X.RegAt x s}
  zero_mem' := X.regAt_zero x
  one_mem' := X.regAt_one x
  add_mem' := RegAt.add
  mul_mem' := RegAt.mul
  neg_mem' := RegAt.neg
public def regOnSubring (U : Set X) : Subring X.Raw where
  carrier := {s | X.RegOn U s}
  zero_mem' := X.regOn_zero U
  one_mem' := X.regOn_one U
  add_mem' := RegOn.add
  mul_mem' := RegOn.mul
  neg_mem' := RegOn.neg
variable {X}
lemma mem_regAtSubring : s ∈ X.regAtSubring x ↔ X.RegAt x s := .rfl
lemma mem_regOnSubring : s ∈ X.regOnSubring U ↔ X.RegOn U s := .rfl
lemma RegAt.exists_inv (h : X.RegAt x s) (u : IsUnit (s x)) :
    ∃ t, X.RegAt x t ∧ ∀ᶠ y in 𝓝 x, s y * t y = 1 := by
  obtain ⟨a, ha⟩ := isUnit_iff_exists_inv.mp u
  obtain ⟨t, ht, rfl⟩ := X.exists_regAt a
  exact ⟨t, ht, (h.mul ht).eventuallyEq (X.regAt_one x) ha⟩
lemma RegAt.eventually_isUnit (h : X.RegAt x s) (u : IsUnit (s x)) :
    ∀ᶠ y in 𝓝 x, IsUnit (s y) := by
  obtain ⟨t, _, ht⟩ := h.exists_inv u
  exact ht.mono fun _ e ↦ isUnit_iff_exists_inv.mpr ⟨_, e⟩
lemma RegAt.of_mul (h : X.RegAt x (s * t)) (hs : X.RegAt x s) (u : IsUnit (s x)) :
    X.RegAt x t := by
  obtain ⟨a, ha, e⟩ := hs.exists_inv u
  refine (ha.mul h).congr (e.mono fun y hy ↦ ?_)
  change a y * (s y * t y) = _
  rw [← mul_assoc, mul_comm _ (s y), hy, one_mul]
lemma RegAt.units_inv {s : X.Rawˣ} (h : X.RegAt x ↑s) : X.RegAt x ↑(s⁻¹) :=
  RegAt.of_mul (by rw [Units.mul_inv]; apply regAt_one) h
    (s.isUnit.map (Pi.evalRingHom X.Os x))
lemma RegOn.units_inv {s : X.Rawˣ} (h : X.RegOn U ↑s) : X.RegOn U ↑(s⁻¹) :=
  fun y hy ↦ (h y hy).units_inv
end AlgebraicGeometry.Scheme
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Point.Local ===
section
section
noncomputable section
open CategoryTheory
namespace AlgebraicGeometry
universe u
variable {X Y Z : Scheme.{u}}
variable {A B R : Type u} [CommRing A] [CommRing B] [CommRing R]
namespace Scheme
lemma Hom.pt_injective (f : X ⟶ Y) [Mono f] : Function.Injective (f.pt : X.pt A → _) :=
  fun _ _ h => pt.ext <| (cancel_mono f).mp (congrArg pt.hom h)
public def ptOs (X : Scheme.{u}) (y : X) : X.pt (X.Os y) := ⟨X.fromSpecStalk y⟩
public instance (y : X) : Mono (X.ptOs y).hom :=
  inferInstanceAs (Mono (X.fromSpecStalk y))
lemma ptOs_map_injective (y : X) :
    Function.Injective ((X.ptOs y).map : (X.Os y →+* A) → _) := by
  intro f g h
  have : Sp.map f = Sp.map g := (cancel_mono (X.ptOs y).hom).mp (congrArg pt.hom h)
  simpa only [Sp.pre_map] using congrArg Sp.pre this
lemma pt_ptOs (f : X ⟶ Y) (x : X) :
    f.pt (X.ptOs x) = (Y.ptOs (f x)).map (f.mapOs x) :=
  pt.ext (SpecMap_stalkMap_fromSpecStalk f).symm
namespace pt
variable [IsLocalRing A] [IsLocalRing B]
public def support (x : X.pt A) : X := x.hom (IsLocalRing.closedPoint A)
@[simp] lemma support_pt (f : X ⟶ Y) (x : X.pt A) :
    (f.pt x).support = f x.support := rfl
@[simp] lemma support_ptOs (y : X) : (X.ptOs y).support = y :=
  fromSpecStalk_closedPoint
lemma support_map (x : X.pt A) (f : A →+* B) [IsLocalHom f] :
    (x.map f).support = x.support :=
  congrArg x.hom (Spec_closedPoint (f := CommRingCat.ofHom f))
lemma specializes_support (x : X.pt A) (i : Sp A) :
    x.hom i ⤳ x.support :=
  (IsLocalRing.specializes_closedPoint i).map x.hom.continuous
lemma specializes_support_map (x : X.pt A) (f : A →+* B) :
    (x.map f).support ⤳ x.support :=
  x.specializes_support _
public def evalOs (x : X.pt A) : X.Os x.support →+* A :=
  (stalkClosedPointTo x.hom).hom
public instance (x : X.pt A) : IsLocalHom x.evalOs :=
  isLocalHom_stalkClosedPointTo' x.hom
public def evalOs' (x : X.pt A) (y : X) (h : x.support = y) : X.Os y →+* A :=
  h ▸ x.evalOs
lemma evalOs'_rfl (x : X.pt A) : x.evalOs' _ rfl = x.evalOs := rfl
public instance (x : X.pt A) (y : X) (h : x.support = y) : IsLocalHom (x.evalOs' y h) := by
  subst y; rw [evalOs'_rfl]; infer_instance
@[simp] lemma ptOs_map_evalOs (x : X.pt A) :
    (X.ptOs x.support).map x.evalOs = x :=
  pt.ext (Spec_stalkClosedPointTo_fromSpecStalk x.hom)
@[simp] lemma ptOs_map_evalOs' (x : X.pt A) (y : X) (h : x.support = y) :
    (X.ptOs y).map (x.evalOs' y h) = x := by
  subst y
  exact ptOs_map_evalOs x
lemma eq_of_evalOs' (x x' : X.pt A) (y : X) (h : x.support = y) (h' : x'.support = y)
    (e : x.evalOs' y h = x'.evalOs' y h') : x = x' := by
  exact (x.ptOs_map_evalOs' y h).symm.trans ((congrArg _ e).trans (x'.ptOs_map_evalOs' y h'))
@[simp] lemma evalOs'_ptOs_map (y : X) (f : X.Os y →+* A)
    (h : ((X.ptOs y).map f).support = y) :
    ((X.ptOs y).map f).evalOs' y h = f :=
  ptOs_map_injective y (ptOs_map_evalOs' _ _ h)
@[simp] lemma evalOs'_ptOs (y : X) :
    (X.ptOs y).evalOs' y (support_ptOs _) = RingHom.id _ :=
  ptOs_map_injective y ((ptOs_map_evalOs' ..).trans (map_id _).symm)
lemma evalOs'_pt (f : X ⟶ Y) (x : X.pt A) (y : X) (z : Y)
    (h : x.support = y) (k : f y = z) :
    (f.pt x).evalOs' z ((congrArg f h).trans k) =
      (x.evalOs' y h).comp (f.mapOs' y z k) := by
  subst y z
  change (f.pt x).evalOs = x.evalOs.comp (f.mapOs x.support)
  apply ptOs_map_injective
  calc
    _ = f.pt x := ptOs_map_evalOs _
    _ = f.pt ((X.ptOs x.support).map x.evalOs) := congrArg f.pt (ptOs_map_evalOs x).symm
    _ = (f.pt (X.ptOs x.support)).map x.evalOs := pt_map _ _ _
    _ = ((Y.ptOs (f x.support)).map (f.mapOs x.support)).map x.evalOs :=
      congrArg (fun a => a.map x.evalOs) (pt_ptOs f x.support)
    _ = _ := map_map _ _ _
lemma evalOs_pt (f : X ⟶ Y) (x : X.pt A) :
    (f.pt x).evalOs = x.evalOs.comp (f.mapOs x.support) :=
  evalOs'_pt f x _ _ rfl rfl
lemma evalOs'_map (x : X.pt A) (f : A →+* B) (y : X)
    (h : x.support = y) (k : (x.map f).support = y) :
    (x.map f).evalOs' y k = f.comp (x.evalOs' y h) := by
  apply ptOs_map_injective
  rw [ptOs_map_evalOs', ← map_map, ptOs_map_evalOs']
public def eval (x : X.pt A) : X.Raw →+* A :=
  x.evalOs.comp (Pi.evalRingHom X.Os x.support)
lemma eval_def (x : X.pt A) (s : X.Raw) : x.eval s = x.evalOs (s x.support) := rfl
lemma eval_def' (x : X.pt A) (y : X) (h : x.support = y) (s : X.Raw) :
    x.eval s = x.evalOs' y h (s y) := by
  subst y
  rfl
lemma eval_congr (x : X.pt A) {s t : X.Raw} (h : s x.support = t x.support) :
    x.eval s = x.eval t :=
  congrArg x.evalOs h
lemma eval_pt (f : X ⟶ Y) (x : X.pt A) (s : Y.Raw) :
    (f.pt x).eval s = x.eval (f.rawMap s) := by
  rw [eval_def' (f.pt x) (f x.support) rfl, evalOs'_pt f x _ _ rfl rfl]
  rfl
lemma eval_map_of_support_eq (x : X.pt A) (f : A →+* B) (s : X.Raw)
    (k : (x.map f).support = x.support) :
    (x.map f).eval s = f (x.eval s) := by
  rw [eval_def' _ _ k, x.evalOs'_map f _ rfl]
  rfl
lemma eval_map (x : X.pt A) (f : A →+* B) [IsLocalHom f] (s : X.Raw) :
    (x.map f).eval s = f (x.eval s) :=
  x.eval_map_of_support_eq f s (x.support_map f)
@[simp] lemma eval_ptOs (y : X) (s : X.Raw) : (X.ptOs y).eval s = s y := by
  rw [eval_def' _ _ (support_ptOs y), evalOs'_ptOs, RingHom.id_apply]
lemma eq_of_eval_reg (x x' : X.pt A) (h : x.support = x'.support)
    (e : ∀ s : X.Raw, X.RegAt x.support s → x.eval s = x'.eval s) : x = x' := by
  apply eq_of_evalOs' _ _ _ rfl h.symm
  apply RingHom.ext
  intro a
  obtain ⟨s, hs, rfl⟩ := X.exists_regAt a
  simpa only [x.eval_def' _ rfl, x'.eval_def' _ h.symm] using e s hs
lemma eq_of_eval (x x' : X.pt A) (h : x.support = x'.support)
    (e : ∀ s : X.Raw, x.eval s = x'.eval s) : x = x' :=
  eq_of_eval_reg x x' h (fun s _ => e s)
public def lift (x : X.pt A) (f : Y ⟶ X) [IsOpenImmersion f]
    (h : x.support ∈ Set.range f) : Y.pt A :=
  ⟨IsOpenImmersion.lift f x.hom (by
    rintro _ ⟨i, rfl⟩
    exact (x.specializes_support i).mem_open f.isOpenEmbedding.isOpen_range h)⟩
@[simp] lemma pt_lift (x : X.pt A) (f : Y ⟶ X) [IsOpenImmersion f]
    (h : x.support ∈ Set.range f) : f.pt (x.lift f h) = x :=
  pt.ext (IsOpenImmersion.lift_fac ..)
lemma mem_range_pt_iff (f : Y ⟶ X) [IsOpenImmersion f] (x : X.pt A) :
    x ∈ Set.range f.pt ↔ x.support ∈ Set.range f := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.support, rfl⟩
  · exact fun h => ⟨_, x.pt_lift f h⟩
public def restrict (x : X.pt A) (U : X.Opens) (h : x.support ∈ U) : U.toScheme.pt A :=
  x.lift U.ι (by rwa [U.range_ι])
@[simp] lemma pt_restrict (x : X.pt A) (U : X.Opens) (h : x.support ∈ U) :
    U.ι.pt (x.restrict U h) = x :=
  x.pt_lift _ _
end pt
lemma Hom.ext_ptOs (f g : X ⟶ Y) (h : ∀ x : X, f.pt (X.ptOs x) = g.pt (X.ptOs x)) :
    f = g := by
  have hb (x : X) : f x = g x := by
    simpa using congrArg Scheme.pt.support (h x)
  refine Hom.ext (by ext x; exact hb x) fun U => ?_
  ext s
  apply X.germOs_ext
  intro x hx
  rw [ConcreteCategory.comp_apply, X.germOs_res]
  have h' : f x ∈ U := by rw [hb]; exact hx
  let t := Y.rawOf U s
  have H : (f.pt (X.ptOs x)).eval t = (g.pt (X.ptOs x)).eval t := by rw [h]
  change g x ∈ U at hx
  dsimp only [t] at H
  rw [pt.eval_pt, pt.eval_pt, pt.eval_ptOs, pt.eval_ptOs, Hom.rawMap_apply,
    Hom.rawMap_apply, Y.rawOf_apply s h', Y.rawOf_apply s hx,
    Hom.mapOs_germOs, Hom.mapOs_germOs] at H
  exact H
lemma Hom.ext_local_pt (f g : X ⟶ Y)
    (h : ∀ {A : Type u} [CommRing A] [IsLocalRing A] (x : X.pt A), f.pt x = g.pt x) :
    f = g :=
  f.ext_ptOs g (fun _ => h _)
lemma Hom.ext_pt (f g : X ⟶ Y)
    (h : ∀ {A : Type u} [CommRing A] (x : X.pt A), f.pt x = g.pt x) : f = g :=
  f.ext_local_pt g h
end Scheme
namespace Sp
public def raw : R →+* (Sp R).Raw :=
  RingHom.pi fun x => ((Sp R).ptOs x).toRingHom
lemma raw_apply (r : R) (x : Sp R) :
    raw r x = ((Sp R).ptOs x).toRingHom r := rfl
public def global : R ≃+* Γ(Sp R, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv
lemma raw_eq_germ (r : R) (x : Sp R) :
    raw r x = (Sp R).germOs ⊤ x trivial (global r) := by
  let φ := ((Sp R).germOs ⊤ x trivial).comp global.toRingHom
  have h : (Sp R).ptOs x = pt φ :=
    Scheme.pt.ext (Spec.fromSpecStalk_eq _ x)
  rw [raw_apply, h, toRingHom_pt]
  rfl
lemma raw_injective : Function.Injective (raw : R → _) := by
  intro r s h
  apply global.injective
  apply (Sp R).germOs_ext
  intro x hx
  rw [← raw_eq_germ, ← raw_eq_germ, h]
lemma exists_raw (s : (Sp R).Raw) (hs : (Sp R).RegOn Set.univ s) : ∃ r, raw r = s := by
  obtain ⟨t, ht⟩ := Scheme.RegOn.exists_section (U := ⊤) hs
  obtain ⟨r, rfl⟩ := global.surjective t
  exact ⟨r, funext fun x => (raw_eq_germ r x).trans (ht x trivial)⟩
lemma regAt_raw (r : R) (x : Sp R) : (Sp R).RegAt x (raw r) :=
  ⟨⊤, trivial, global r, fun y _ => raw_eq_germ r y⟩
@[simp] lemma eval_raw [IsLocalRing A] (x : (Sp R).pt A) (r : R) :
    x.eval (raw r) = x.toRingHom r := by
  symm
  calc
    _ = (((Sp R).ptOs x.support).map x.evalOs).toRingHom r := by rw [x.ptOs_map_evalOs]
    _ = _ := by rw [toRingHom_map]; rfl
end Sp
namespace Scheme.Hom
public def spCoord (f : X ⟶ Sp R) : R →+* X.Raw :=
  f.rawMap.comp Sp.raw
lemma spCoord_def (f : X ⟶ Sp R) (r : R) :
    f.spCoord r = f.rawMap (Sp.raw r) := rfl
lemma regAt_spCoord (f : X ⟶ Sp R) (r : R) (x : X) : X.RegAt x (f.spCoord r) :=
  (Sp.regAt_raw r (f x)).map f x
@[simp] lemma eval_spCoord [IsLocalRing A] (f : X ⟶ Sp R) (r : R) (x : X.pt A) :
    x.eval (f.spCoord r) = (f.pt x).toRingHom r :=
  (pt.eval_pt f x _).symm.trans (Sp.eval_raw _ r)
lemma spCoord_apply (f : X ⟶ Sp R) (r : R) (x : X) :
    f.spCoord r x = (f.pt (X.ptOs x)).toRingHom r :=
  (pt.eval_ptOs _ _).symm.trans (eval_spCoord ..)
lemma comp_spCoord (f : X ⟶ Y) (g : Y ⟶ Sp R) (r : R) :
    (f ≫ g).spCoord r = f.rawMap (g.spCoord r) := by
  rw [spCoord_def, comp_rawMap]; rfl
lemma spCoord_comp_map (f : X ⟶ Sp R) (g : A →+* R) (a : A) :
    (f ≫ Sp.map g).spCoord a = f.spCoord (g a) := by
  funext x
  rw [spCoord_apply, spCoord_apply, pt.pt_comp, Sp.map_pt, Sp.toRingHom_pt,
    RingHom.comp_apply]
lemma ext_spCoord (f g : X ⟶ Sp R) (h : ∀ r, f.spCoord r = g.spCoord r) : f = g := by
  apply ext_local_pt
  intro A _ _ x
  refine Sp.ptEquiv.injective (RingHom.ext fun r => ?_)
  change (f.pt x).toRingHom r = _
  rw [← eval_spCoord, h, eval_spCoord]; rfl
lemma spCoord_toSpecΓ (s : Γ(X, ⊤)) (x : X) :
    X.toSpecΓ.spCoord s x = X.germOs ⊤ x trivial s := by
  have h : X.toSpecΓ.pt (X.ptOs x) = Sp.pt (X.germOs ⊤ x trivial) :=
    Scheme.pt.ext (X.fromSpecStalk_toSpecΓ x)
  rw [spCoord_apply, h, Sp.toRingHom_pt]
lemma exists_spCoord (r : R →+* X.Raw) (h : ∀ a, X.RegOn Set.univ (r a)) :
    ∃ f : X ⟶ Sp R, f.spCoord = r := by
  have h' (a : R) : ∃ s, X.toSpecΓ.spCoord s = r a := by
    obtain ⟨s, hs⟩ := RegOn.exists_section (U := ⊤) (h a)
    exact ⟨s, funext fun x => (spCoord_toSpecΓ s x).trans (hs x trivial)⟩
  have hi : Function.Injective X.toSpecΓ.spCoord := by
    intro s t e
    apply X.germOs_ext
    intro x _
    rw [← spCoord_toSpecΓ, ← spCoord_toSpecΓ, e]
  choose s hs using h'
  let g : R →+* Γ(X, ⊤) :=
    { toFun := s
      map_zero' := hi (by simp only [hs, map_zero])
      map_add' := fun a b => hi (by simp only [map_add, hs])
      map_one' := hi (by simp only [hs, map_one])
      map_mul' := fun a b => hi (by simp only [map_mul, hs]) }
  exact ⟨X.toSpecΓ ≫ Sp.map g,
    RingHom.ext fun a => (spCoord_comp_map _ _ a).trans (hs a)⟩
public def ofSpCoord (r : R →+* X.Raw) (h : ∀ a, X.RegOn Set.univ (r a)) : X ⟶ Sp R :=
  (exists_spCoord r h).choose
@[simp] lemma spCoord_ofSpCoord (r : R →+* X.Raw) (h : ∀ a, X.RegOn Set.univ (r a)) :
    (ofSpCoord r h).spCoord = r :=
  (exists_spCoord r h).choose_spec
end Scheme.Hom
namespace Scheme.pt
lemma pt_hom (x : X.pt A) (f : A →+* B) : x.hom.pt (Sp.pt f) = x.map f := rfl
lemma pt_hom_id (x : X.pt A) : x.hom.pt (Sp.pt (RingHom.id A)) = x :=
  x.map_id
variable [IsLocalRing A] [IsLocalRing B]
lemma eval_map_of_reg (x : X.pt A) (f : A →+* B)
    (s : X.Raw) (hs : X.RegAt x.support s) :
    (x.map f).eval s = f (x.eval s) := by
  have hs' : (Sp A).RegOn Set.univ (x.hom.rawMap s) := by
    obtain ⟨U, hU, h⟩ := hs.exists_regOn
    exact fun i _ => (h _ ((x.specializes_support i).mem_open U.isOpen hU)).map x.hom i
  obtain ⟨a, ha⟩ := Sp.exists_raw _ hs'
  have hx : x.eval s = a := calc
    _ = (x.hom.pt (Sp.pt (RingHom.id A))).eval s := by rw [pt_hom_id]
    _ = _ := by rw [eval_pt, ← ha, Sp.eval_raw, Sp.toRingHom_pt]; rfl
  rw [hx, ← pt_hom, eval_pt, ← ha, Sp.eval_raw, Sp.toRingHom_pt]
end Scheme.pt
end AlgebraicGeometry
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Global ===
section
section
noncomputable section
open CategoryTheory
namespace AlgebraicGeometry
universe u
variable {X Y Z : Scheme.{u}}
variable {A B R S : Type u} [CommRing A] [CommRing B] [CommRing R] [CommRing S]
lemma Scheme.Hom.comp_appTop_apply (f : X ⟶ Y) (g : Y ⟶ Z) (z : Γ(Z, ⊤)) :
    (f ≫ g).appTop z = f.appTop (g.appTop z) := rfl
lemma Scheme.Hom.id_appTop_apply (x : Γ(X, ⊤)) :
    (𝟙 X :).appTop x = x := rfl
namespace Sp
@[simp] lemma appTop_map_global (f : R →+* S) (r : R) :
    (map f).appTop (global r) = global (f r) :=
  ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)).symm r
@[simp] lemma global_symm_appTop_map (f : R →+* S) (x : Γ(Sp R, ⊤)) :
    global.symm ((map f).appTop x) = f (global.symm x) :=
  ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f)) x
public def adj : (X ⟶ Sp R) ≃ (R →+* Γ(X, ⊤)) :=
  (ΓSpec.adjunction.homEquiv X (.op (.of R))).symm.trans <|
    (opEquiv _ (.op (CommRingCat.of R))).trans <|
      ConcreteCategory.homEquiv (X := CommRingCat.of R) (Y := Γ(X, ⊤))
lemma adj_apply (f : X ⟶ Sp R) (r : R) : adj f r = f.appTop (global r) := rfl
lemma adj_symm_eq (f : R →+* Γ(X, ⊤)) :
    adj.symm f = X.toSpecΓ ≫ map f := rfl
@[simp] lemma adj_id (r : R) : adj (𝟙 (Sp R)) r = global r := rfl
@[simp] lemma adj_symm_appTop (f : R →+* Γ(X, ⊤)) (r : R) :
    (adj.symm f).appTop (global r) = f r := by
  rw [← adj_apply, Equiv.apply_symm_apply]
@[simp] lemma adj_map (f : R →+* S) (r : R) :
    adj (map f) r = global (f r) := by
  rw [adj_apply, appTop_map_global]
lemma adj_comp (f : X ⟶ Y) (g : Y ⟶ Sp R) (r : R) :
    adj (f ≫ g) r = f.appTop (adj g r) := rfl
@[simp] lemma adj_comp_map (f : X ⟶ Sp S) (g : R →+* S) (r : R) :
    adj (f ≫ map g) r = adj f (g r) := by
  rw [adj_comp, adj_map, adj_apply]
@[simp] lemma adj_toSpecΓ :
    adj (R := Γ(X, ⊤)) X.toSpecΓ = RingHom.id _ := by
  apply adj.symm.injective
  rw [Equiv.symm_apply_apply, adj_symm_eq, map_id]
  exact (Category.comp_id X.toSpecΓ).symm
lemma adj_pre (f : Sp S ⟶ Sp R) (r : R) :
    adj f r = global (pre f r) := by
  rw [← adj_map, map_pre]
end Sp
namespace Scheme.pt
public def evalΓ (x : X.pt A) : Γ(X, ⊤) →+* A :=
  Sp.global.symm.toRingHom.comp x.hom.appTop.hom
lemma evalΓ_def (x : X.pt A) (s : Γ(X, ⊤)) :
    x.evalΓ s = Sp.global.symm (x.hom.appTop s) := rfl
lemma global_evalΓ (x : X.pt A) (s : Γ(X, ⊤)) :
    Sp.global (x.evalΓ s) = x.hom.appTop s :=
  Sp.global.apply_symm_apply _
@[simp] lemma evalΓ_map (x : X.pt A) (f : A →+* B) (s : Γ(X, ⊤)) :
    (x.map f).evalΓ s = f (x.evalΓ s) :=
  Sp.global_symm_appTop_map f (x.hom.appTop s)
lemma evalΓ_pt (f : X ⟶ Y) (x : X.pt A) (s : Γ(Y, ⊤)) :
    (f.pt x).evalΓ s = x.evalΓ (f.appTop s) := rfl
@[simp] lemma evalΓ_global (x : (Sp R).pt A) (r : R) :
    x.evalΓ (Sp.global r) = x.toRingHom r := by
  rw [evalΓ_def, ← Sp.adj_apply, Sp.adj_pre, RingEquiv.symm_apply_apply]
  rfl
@[simp] lemma evalΓ_adj (x : X.pt A) (f : X ⟶ Sp R) (r : R) :
    x.evalΓ (Sp.adj f r) = (f.pt x).toRingHom r := by
  rw [Sp.adj_apply, ← evalΓ_pt, evalΓ_global]
@[simp] lemma toRingHom_pt_toSpecΓ (x : X.pt A) :
    toRingHom (R := Γ(X, ⊤)) (X.toSpecΓ.pt x) = x.evalΓ := by
  ext s
  rw [← evalΓ_adj, Sp.adj_toSpecΓ, RingHom.id_apply]
variable [IsLocalRing A]
@[simp] lemma evalΓ_ptOs (x : X) (s : Γ(X, ⊤)) :
    (X.ptOs x).evalΓ s = X.germOs ⊤ x trivial s := by
  rw [← toRingHom_pt_toSpecΓ]
  exact (Hom.spCoord_apply (R := Γ(X, ⊤)) X.toSpecΓ s x).symm.trans
    (Hom.spCoord_toSpecΓ s x)
lemma evalOs'_germOs_top (x : X.pt A) (y : X) (h : x.support = y) (s : Γ(X, ⊤)) :
    x.evalOs' y h (X.germOs ⊤ y trivial s) = x.evalΓ s := by
  rw [← evalΓ_ptOs, ← evalΓ_map, ptOs_map_evalOs']
lemma evalOs_germOs_top (x : X.pt A) (s : Γ(X, ⊤)) :
    x.evalOs (X.germOs ⊤ _ trivial s) = x.evalΓ s :=
  x.evalOs'_germOs_top _ rfl _
lemma eval_rawOf_top (x : X.pt A) (s : Γ(X, ⊤)) :
    x.eval (X.rawOf ⊤ s) = x.evalΓ s := by
  rw [eval_def, X.rawOf_apply s trivial, evalOs_germOs_top]
lemma support_basicOpen_iff_evalΓ (x : X.pt A) (s : Γ(X, ⊤)) :
    x.support ∈ X.basicOpen s ↔ IsUnit (x.evalΓ s) := by
  rw [← x.evalOs_germOs_top, isUnit_map_iff]
  exact X.mem_basicOpen_top _ _
end Scheme.pt
lemma Scheme.Hom.germOs_adj (f : X ⟶ Sp R) (r : R) (x : X) :
    X.germOs ⊤ x trivial (Sp.adj f r) = f.spCoord r x := by
  rw [← pt.evalΓ_ptOs, pt.evalΓ_adj, spCoord_apply]
lemma Scheme.Hom.rawOf_adj (f : X ⟶ Sp R) (r : R) :
    X.rawOf ⊤ (Sp.adj f r) = f.spCoord r := by
  funext x
  rw [X.rawOf_apply (Sp.adj f r) trivial, germOs_adj]
lemma Scheme.ext_evalΓ_local {s t : Γ(X, ⊤)}
    (h : ∀ {A : Type u} [CommRing A] [IsLocalRing A] (x : X.pt A),
      x.evalΓ s = x.evalΓ t) : s = t := by
  apply X.germOs_ext
  intro x _
  rw [← Scheme.pt.evalΓ_ptOs, h, Scheme.pt.evalΓ_ptOs]
namespace Scheme.Hom
public def unitMap (f : X ⟶ Y) : (Γ(Y, ⊤))ˣ →* (Γ(X, ⊤))ˣ :=
  Units.map f.appTop.hom.toMonoidHom
@[simp] lemma val_unitMap (f : X ⟶ Y) (u : (Γ(Y, ⊤))ˣ) :
    ↑(f.unitMap u) = f.appTop ↑u := rfl
@[simp] lemma id_unitMap (u : (Γ(X, ⊤))ˣ) :
    (𝟙 X :).unitMap u = u := rfl
@[simp] lemma comp_unitMap (f : X ⟶ Y) (g : Y ⟶ Z) (u : (Γ(Z, ⊤))ˣ) :
    (f ≫ g).unitMap u = f.unitMap (g.unitMap u) := rfl
end Scheme.Hom
namespace Scheme.pt
public def evalUnit (x : X.pt A) : (Γ(X, ⊤))ˣ →* Aˣ :=
  Units.map x.evalΓ.toMonoidHom
@[simp] lemma val_evalUnit (x : X.pt A) (u : (Γ(X, ⊤))ˣ) :
    (x.evalUnit u : A) = x.evalΓ ↑u := rfl
@[simp] lemma evalUnit_map (x : X.pt A) (f : A →+* B) (u : (Γ(X, ⊤))ˣ) :
    (x.map f).evalUnit u = Units.map f.toMonoidHom (x.evalUnit u) :=
  Units.ext (evalΓ_map x f ↑u)
lemma evalUnit_pt (f : X ⟶ Y) (x : X.pt A) (u : (Γ(Y, ⊤))ˣ) :
    (f.pt x).evalUnit u = x.evalUnit (f.unitMap u) := rfl
end Scheme.pt
end AlgebraicGeometry
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.Et.Loc ===
section
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
namespace OAI.NumberTheory.Transcendence.OverPoint
variable {X Y Z : Scheme.{0}} (x : X.GeomPt)
section
public abbrev Idx := x.basis.Idx
public abbrev stage (i : x.Idx) : X.EtChart := .of (x.basis.map i)
public def stageMap (i j : x.Idx) (h : i ≤ j) : x.basis.ring i →+* x.basis.ring j :=
  Sp.pre (x.basis.trans h)
@[simp] lemma spMap_stageMap {i j : x.Idx} (h : i ≤ j) :
    Sp.map (x.stageMap i j h) = x.basis.trans h := Sp.map_pre _
lemma stageMap_id (i : x.Idx) :
    x.stageMap i i le_rfl = RingHom.id _ :=
  spMap_inj (by simp)
lemma stageMap_comp {i j k : x.Idx} (h₁ : i ≤ j) (h₂ : j ≤ k) :
    (x.stageMap _ _ h₂).comp (x.stageMap _ _ h₁) = x.stageMap _ _ (h₁.trans h₂) :=
  spMap_inj (by simp [Sp.map_comp])
end
private instance : DirectedSystem x.basis.ring (fun _ _ h => x.stageMap _ _ h) where
  map_self := fun _ => DFunLike.congr_fun (x.stageMap_id _)
  map_map _ _ _ h₁ h₂ := DFunLike.congr_fun (x.stageMap_comp h₁ h₂)
public def locRing : CommRingCat.{0} := CommRingCat.of (DirectLimit x.basis.ring x.stageMap)
section
public def O : Type := x.locRing
public instance : CommRing x.O := inferInstanceAs (CommRing x.locRing)
public abbrev loc := Sp x.O
end
public def ofStage (i : x.Idx) : x.basis.ring i →+* x.O :=
  DirectLimit.Ring.of _ x.stageMap i
section
@[simp] lemma ofStage_stageMap {i j : x.Idx} (h : i ≤ j) (a : x.basis.ring i) :
    x.ofStage j (x.stageMap _ _ h a) = x.ofStage i a :=
  (DirectLimit.eq_of_le (f := x.stageMap) ⟨i, a⟩ j h).symm
lemma exists_ofStage (a : x.O) : ∃ i, ∃ b, x.ofStage i b = a := by
  refine DirectLimit.induction x.stageMap ?_ a
  exact fun i b => ⟨i, b, rfl⟩
lemma ofStage_eq {i : x.Idx} {a b : x.basis.ring i}
    (h : x.ofStage i a = x.ofStage i b) :
    ∃ j, ∃ e : i ≤ j, x.stageMap _ _ e a = x.stageMap _ _ e b := by
  obtain ⟨j, e, _, h⟩ := Quotient.exact h
  exact ⟨j, e, h⟩
lemma desc_exists {R : Type*} [CommRing R]
    (f : ∀ i, x.basis.ring i →+* R)
    (h : ∀ i j (e : i ≤ j) a, f j (x.stageMap _ _ e a) = f i a) :
    ∃ g : x.O →+* R, ∀ i a, g (x.ofStage i a) = f i a :=
  ⟨DirectLimit.Ring.lift _ _ _ f h, DirectLimit.Ring.lift_of _ f h⟩
public def proj (i : x.Idx) : x.loc ⟶ Sp (x.basis.ring i) :=
  Sp.map (x.ofStage i)
@[simp]
lemma proj_trans {i j : x.Idx} (h : i ≤ j) :
    x.proj j ≫ x.basis.trans h = x.proj i := by
  rw [← x.spMap_stageMap]
  unfold proj
  rw [← Sp.map_comp]
  exact congrArg _ (RingHom.ext (x.ofStage_stageMap h))
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.proj_trans_assoc : ∀ {X : AlgebraicGeometry.Scheme.{0}} (x : X.GeomPt) {i j : OAI.NumberTheory.Transcendence.OverPoint.Idx x} (h : LE.le.{0} i j) {Z : AlgebraicGeometry.Scheme.{0}} (h_1 : Quiver.Hom.{0, 1} (AlgebraicGeometry.Sp.{0} ((OAI.NumberTheory.Transcendence.OverPoint.basis x).ring i)) Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.proj x j) (CategoryTheory.CategoryStruct.comp.{0, 1} ((OAI.NumberTheory.Transcendence.OverPoint.basis x).trans h) h_1)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.proj x i) h_1) := by intros; simp only [← CategoryTheory.Category.assoc, _root_.OAI.NumberTheory.Transcendence.OverPoint.proj_trans, CategoryTheory.Category.id_comp]
lemma cone_exists (p : ∀ i, Y ⟶ Sp (x.basis.ring i))
    (h : ∀ i j (e : i ≤ j), p j ≫ x.basis.trans e = p i) :
    ∃ f : Y ⟶ x.loc, ∀ i, f ≫ x.proj i = p i := by
  obtain ⟨f, hf⟩ := x.desc_exists (fun i => Sp.adj (p i)) (by
    intro i j e a
    rw [← Sp.adj_comp_map, x.spMap_stageMap, h])
  refine ⟨Sp.adj.symm f, fun i => Sp.adj.injective (RingHom.ext fun a => ?_)⟩
  rw [proj, Sp.adj_comp_map, Equiv.apply_symm_apply, hf]
lemma proj_ext {f g : Y ⟶ x.loc} (h : ∀ i, f ≫ x.proj i = g ≫ x.proj i) : f = g := by
  refine Sp.adj.injective (RingHom.ext fun a => ?_)
  obtain ⟨i, b, rfl⟩ := x.exists_ofStage a
  unfold proj at h
  rw [← Sp.adj_comp_map, h, Sp.adj_comp_map]
public def locMap : x.loc ⟶ X :=
  let i : x.Idx := Classical.ofNonempty
  x.proj i ≫ x.basis.map i
@[simp]
lemma proj_map (i : x.Idx) :
    x.proj i ≫ x.basis.map i = x.locMap := by
  let j : x.Idx := Classical.ofNonempty
  obtain ⟨k, e, e'⟩ := exists_ge_ge i j
  change _ = x.proj j ≫ x.basis.map j
  rw [← x.proj_trans e, Category.assoc, x.basis.trans_map,
    ← x.proj_trans e', Category.assoc, x.basis.trans_map]
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.proj_map_assoc : ∀ {X : AlgebraicGeometry.Scheme.{0}} (x : X.GeomPt) (i : OAI.NumberTheory.Transcendence.OverPoint.Idx x) {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} X Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.proj x i) (CategoryTheory.CategoryStruct.comp.{0, 1} ((OAI.NumberTheory.Transcendence.OverPoint.basis x).map i) h)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.locMap x) h) := by intros; simp only [← CategoryTheory.Category.assoc, _root_.OAI.NumberTheory.Transcendence.OverPoint.proj_map, CategoryTheory.Category.id_comp]
lemma val_exists :
    ∃ v : x.O →+* x.Ω, ∀ i, Sp.map v ≫ x.proj i = (x.basis.pt i).hom := by
  obtain ⟨p, hp⟩ := x.cone_exists (fun i => (x.basis.pt i).hom)
    (fun _ _ e => x.basis.pt_trans e)
  exact ⟨Sp.pre p, by simpa⟩
public def val : x.O →+* x.Ω := x.val_exists.choose
lemma val_proj (i : x.Idx) : Sp.map x.val ≫ x.proj i = (x.basis.pt i).hom :=
  x.val_exists.choose_spec i
lemma val_locMap : Sp.map x.val ≫ x.locMap = x.hom := by
  rw [← x.proj_map Classical.ofNonempty, ← Category.assoc, x.val_proj, Lift.fac]
public def locLift : x.Lift x.locMap := ⟨Sp.map x.val, x.val_locMap⟩
public abbrev locPt : x.loc.GeomPt := x.locLift.up
lemma locPt_hom : x.locPt.hom = Sp.map x.val := rfl
@[simp] lemma push_locPt : x.locPt.push x.locMap = x := x.locLift.push_up
@[simp]
lemma locPt_locMap : x.locPt.hom ≫ x.locMap = x.hom := x.val_locMap
@[simp]
lemma locPt_locMap_assoc {Z : Scheme.{0}} (h : X ⟶ Z) : x.locPt.hom ≫ x.locMap ≫ h = x.hom ≫ h := by rw [← Category.assoc, x.locPt_locMap]
@[simp]
lemma locPt_proj (i : x.Idx) : x.locPt.hom ≫ x.proj i = (x.basis.pt i).hom := x.val_proj i
@[simp]
lemma locPt_proj_assoc (i : x.Idx) {Z : Scheme.{0}} (h : Sp (x.basis.ring i) ⟶ Z) : x.locPt.hom ≫ x.proj i ≫ h = (x.basis.pt i).hom ≫ h := by rw [← Category.assoc, x.locPt_proj]
lemma ofStage_lifting (i : x.Idx) :
    Hensel.EtaleLifting (x.ofStage i) x.val := by
  apply Hensel.EtaleLifting.of_scheme
  intro Y f _ p hp
  change _ = Sp.map x.val ≫ x.proj i at hp
  rw [x.val_proj] at hp
  obtain ⟨j, e, g, h₁, h₂⟩ := x.basis.dominates i f ⟨p, hp⟩
  exact ⟨x.proj j ≫ g, by rw [Category.assoc, h₁, x.proj_trans]; rfl, by
    rw [← Category.assoc, x.val_proj]; exact h₂⟩
private lemma strict_aux : IsLocalHom x.val ∧ StrictHenselian x.O := by
  apply StrictHenselian.of_approx
  intro s hs
  choose i b h using x.exists_ofStage
  obtain ⟨j, hj⟩ := (hs.image i).bddAbove
  refine ⟨_, _, x.ofStage j, x.ofStage_lifting j, fun a ha => ?_⟩
  exact ⟨_, (x.ofStage_stageMap (hj (Set.mem_image_of_mem i ha)) (b a)).trans (h a)⟩
public instance : StrictHenselian x.O := x.strict_aux.2
public instance : IsLocalHom x.val := x.strict_aux.1
@[simp] lemma center_locPt : x.locPt.center = IsLocalRing.closedPoint x.O :=
  spMap_field_closed x.val _
lemma strict_loc : IsStrictCenter x.locPt.center := by
  rw [x.center_locPt]
  exact isStrictCenter_closedPoint _
end
end OAI.NumberTheory.Transcendence.OverPoint
section
namespace OAI.NumberTheory.Transcendence
variable {X Y Z T : Scheme.{0}} {K : Type} [Field K]
public class StrictUniqueLift (f : X ⟶ Y) : Prop where
  existsLift {K : Type} [Field K] {T : Scheme.{0}} (p : Sp K ⟶ T)
    (h : IsStrictCenter (p default)) (g : T ⟶ Y) (a : Sp K ⟶ X)
    (w : a ≫ f = p ≫ g) :
    ∃ l : T ⟶ X, l ≫ f = g ∧ p ≫ l = a
  homExt {K : Type} [Field K] {T : Scheme.{0}} (p : Sp K ⟶ T)
    (h : IsStrictCenter (p default)) {u v : T ⟶ X}
    (w : u ≫ f = v ≫ f) (e : p ≫ u = p ≫ v) : u = v
namespace StrictUniqueLift
lemma exists_lift (f : X ⟶ Y) [StrictUniqueLift f] (p : Sp K ⟶ T)
    (h : IsStrictCenter (p default)) (g : T ⟶ Y) (a : Sp K ⟶ X)
    (w : a ≫ f = p ≫ g) :
    ∃ l : T ⟶ X, l ≫ f = g ∧ p ≫ l = a := existsLift p h g a w
lemma ext (f : X ⟶ Y) [StrictUniqueLift f] (p : Sp K ⟶ T)
    (h : IsStrictCenter (p default)) {u v : T ⟶ X}
    (w : u ≫ f = v ≫ f) (e : p ≫ u = p ≫ v) : u = v := homExt p h w e
public instance (f : X ⟶ Y) [Etale f] : StrictUniqueLift f where
  existsLift p h g a w := h.exists_lift f g a p rfl w
  homExt p h _ _ w e := h.hom_ext _ w p ⟨_, rfl⟩ e
public instance comp (f : X ⟶ Y) (g : Y ⟶ Z) [StrictUniqueLift f] [StrictUniqueLift g] :
    StrictUniqueLift (f ≫ g) where
  existsLift p h k a w := by
    obtain ⟨b, hb, h'⟩ := exists_lift g p h k (a ≫ f) (by rwa [Category.assoc])
    obtain ⟨l, hl, h''⟩ := exists_lift f p h b a h'.symm
    exact ⟨l, by rw [← Category.assoc, hl, hb], h''⟩
  homExt p h u v w e := by
    apply ext f p h _ e
    apply ext g p h
    · simpa
    · rw [← Category.assoc, ← Category.assoc, e]
lemma of_comp (f : X ⟶ Y) (g : Y ⟶ Z) [StrictUniqueLift g]
    [StrictUniqueLift (f ≫ g)] : StrictUniqueLift f where
  existsLift p h k a w := by
    obtain ⟨l, hl, e⟩ := exists_lift (f ≫ g) p h (k ≫ g) a
      (by rw [← Category.assoc, w, Category.assoc])
    exact ⟨l, ext g p h (by rwa [Category.assoc])
      (by rw [← Category.assoc, e, w]), e⟩
  homExt p h _ _ w e := ext (f ≫ g) p h
    (by rw [← Category.assoc, ← Category.assoc, w]) e
lemma base_change {S : Scheme.{0}} {i : X ⟶ Y} {j : X ⟶ Z}
    {f : Y ⟶ S} {g : Z ⟶ S} (H : IsPullback i j f g) [StrictUniqueLift f] :
    StrictUniqueLift j where
  existsLift p h k a w := by
    obtain ⟨b, hb, e⟩ := exists_lift f p h (k ≫ g) (a ≫ i)
      (by rw [Category.assoc, H.w, ← Category.assoc, w, Category.assoc])
    obtain ⟨l, h₁, h₂⟩ := H.exists_lift b k hb
    exact ⟨l, h₂, H.hom_ext (by rw [Category.assoc, h₁, e])
      (by rw [Category.assoc, h₂, w])⟩
  homExt p h _ _ w e := H.hom_ext (ext f p h
    (by rw [Category.assoc, Category.assoc, H.w, ← Category.assoc, w, Category.assoc])
    (by rw [← Category.assoc, ← Category.assoc, e])) w
end StrictUniqueLift
namespace OverPoint
variable (x : X.GeomPt)
public instance : StrictUniqueLift x.locMap where
  existsLift p h g a w := by
    choose u h₁ h₂ using fun i =>
      StrictUniqueLift.exists_lift (x.basis.map i) p h g (a ≫ x.proj i) (by simp [w])
    obtain ⟨l, hl⟩ := x.cone_exists u (by
      intro i j e
      apply StrictUniqueLift.ext (x.basis.map i) p h
      · simp [h₁]
      · rw [← Category.assoc, h₂, Category.assoc, x.proj_trans, h₂])
    exact ⟨l, by rw [← x.proj_map Classical.ofNonempty, ← Category.assoc, hl, h₁],
      x.proj_ext (by simp [hl, h₂])⟩
  homExt p h _ _ w e := x.proj_ext fun i =>
    StrictUniqueLift.ext (x.basis.map i) p h (by simp [w])
      (by rw [← Category.assoc, ← Category.assoc, e])
lemma factor_loc (p : Sp K ⟶ T) (h : IsStrictCenter (p default))
    (g : T ⟶ X) (m : Sp K ⟶ Sp x.Ω) (w : m ≫ x.hom = p ≫ g) :
    ∃ l : T ⟶ x.loc, l ≫ x.locMap = g ∧ p ≫ l = m ≫ x.locPt.hom :=
  StrictUniqueLift.exists_lift _ p h g _ (by simp [w])
lemma loc_ext (p : Sp K ⟶ T) (h : IsStrictCenter (p default))
    {u v : T ⟶ x.loc} (w : u ≫ x.locMap = v ≫ x.locMap) (e : p ≫ u = p ≫ v) :
    u = v := StrictUniqueLift.ext _ p h w e
lemma locMap_isIso (h : IsStrictCenter x.center) : IsIso x.locMap := by
  obtain ⟨s, h₁, h₂⟩ := StrictUniqueLift.exists_lift x.locMap x.hom h (𝟙 X)
    x.locPt.hom (by simp)
  refine ⟨s, x.loc_ext x.locPt.hom x.strict_loc (by simp [h₁]) ?_, h₁⟩
  rw [← Category.assoc, x.locPt_locMap, h₂, Category.comp_id]
lemma ext_loc (f : Y ⟶ Z) [StrictUniqueLift f] {u v : x.loc ⟶ Y}
    (w : u ≫ f = v ≫ f) (e : x.locPt.hom ≫ u = x.locPt.hom ≫ v) :
    u = v := StrictUniqueLift.ext _ x.locPt.hom x.strict_loc w e
namespace Lift
variable {x} {f : Y ⟶ X} [StrictUniqueLift f] (t : x.Lift f)
lemma span_exists : ∃ l : x.loc ⟶ Y, l ≫ f = x.locMap ∧ x.locPt.hom ≫ l = t.hom :=
  StrictUniqueLift.exists_lift _ _ x.strict_loc _ _ (by simp)
public def span : x.loc ⟶ Y := t.span_exists.choose
@[simp] lemma span_fac : t.span ≫ f = x.locMap :=
  t.span_exists.choose_spec.1
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.span_fac_assoc : ∀ {X Y : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} {f : Quiver.Hom.{0, 1} Y X} [inst : OAI.NumberTheory.Transcendence.StrictUniqueLift f] (t : OAI.NumberTheory.Transcendence.OverPoint.Lift.{1} x f) {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} X Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} t.span (CategoryTheory.CategoryStruct.comp.{0, 1} f h)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.locMap x) h) := by intros; simp only [← CategoryTheory.Category.assoc, _root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.span_fac, CategoryTheory.Category.id_comp]
@[simp] lemma locPt_span : x.locPt.hom ≫ t.span = t.hom :=
  t.span_exists.choose_spec.2
@[simp] lemma locPt_span_assoc {Z : Scheme.{0}} (h : Y ⟶ Z) : x.locPt.hom ≫ t.span ≫ h = t.hom ≫ h := by rw [← Category.assoc, t.locPt_span]
lemma eq_span (u : x.loc ⟶ Y) (w : u ≫ f = x.locMap)
    (e : x.locPt.hom ≫ u = t.hom) : u = t.span :=
  x.ext_loc f (by rw [w, span_fac]) (by rw [e, locPt_span])
lemma span_post (g : Y ⟶ Z) {f' : Z ⟶ X} [StrictUniqueLift f'] (w : g ≫ f' = f) :
    (t.post g w).span = t.span ≫ g := by
  symm
  exact eq_span _ _ (by simp [w]) (by rw [← Category.assoc, t.locPt_span]; rfl)
theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.span_post_assoc : ∀ {X Y Z : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} {f : Quiver.Hom.{0, 1} Y X} [inst : OAI.NumberTheory.Transcendence.StrictUniqueLift f] (t : OAI.NumberTheory.Transcendence.OverPoint.Lift.{1} x f) (g : Quiver.Hom.{0, 1} Y Z) {f' : Quiver.Hom.{0, 1} Z X} [inst_1 : OAI.NumberTheory.Transcendence.StrictUniqueLift f'] (w : Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} g f') f) {Z_1 : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} Z Z_1), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.post.{1} t g w).span h) (CategoryTheory.CategoryStruct.comp.{0, 1} t.span (CategoryTheory.CategoryStruct.comp.{0, 1} g h)) := by intros; simp only [← CategoryTheory.Category.assoc, _root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.span_post, CategoryTheory.Category.id_comp]
lemma span_eq_span {t' : x.Lift f} : t.span = t'.span ↔ t = t' :=
  ⟨fun h => Lift.ext (by rw [← t.locPt_span, h, t'.locPt_span]), congrArg _⟩
public instance : StrictUniqueLift t.span := by
  have : StrictUniqueLift (t.span ≫ f) := by rw [span_fac]; infer_instance
  exact StrictUniqueLift.of_comp t.span f
end Lift
@[simp]
lemma span_res {U V : X.EtChart} (t : x.Lift U.hom) (i : U ⟶ V) :
    (t.res i).span = t.span ≫ i.left := t.span_post i.left i.w
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.span_res_assoc : ∀ {X : AlgebraicGeometry.Scheme.{0}} (x : X.GeomPt) {U V : X.EtChart} (t : OAI.NumberTheory.Transcendence.OverPoint.Lift.{1} x (OAI.NumberTheory.Transcendence.OverChart.hom.{1} U)) (i : Quiver.Hom.{0, 1} U V) {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} (OAI.NumberTheory.Transcendence.OverChart.left.{1} V) Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.res.{1} t i).span h) (CategoryTheory.CategoryStruct.comp.{0, 1} t.span (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverChart.Hom.left.{1} i) h)) := by intros; simp only [← CategoryTheory.Category.assoc, _root_.OAI.NumberTheory.Transcendence.OverPoint.span_res, CategoryTheory.Category.id_comp]
@[simp] lemma span_proj (i : x.Idx) : (x.basis.pt i).span = x.proj i :=
  (Lift.eq_span _ _ (x.proj_map _) (x.locPt_proj _)).symm
@[simp] lemma span_locLift : x.locLift.span = 𝟙 _ :=
  (Lift.eq_span _ _ (Category.id_comp _) (Category.comp_id _)).symm
variable (f : X ⟶ Y)
lemma mapLoc_exists : ∃ l : x.loc ⟶ (x.push f).loc,
    l ≫ (x.push f).locMap = x.locMap ≫ f ∧
    x.locPt.hom ≫ l = (x.push f).locPt.hom :=
  StrictUniqueLift.exists_lift _ _ x.strict_loc _ _ (by simp)
public def mapLoc : x.loc ⟶ (x.push f).loc := (x.mapLoc_exists f).choose
@[simp]
lemma mapLoc_locMap :
    x.mapLoc f ≫ (x.push f).locMap = x.locMap ≫ f :=
  (x.mapLoc_exists f).choose_spec.1
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.mapLoc_locMap_assoc : ∀ {X Y : AlgebraicGeometry.Scheme.{0}} (x : X.GeomPt) (f : Quiver.Hom.{0, 1} X Y) {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} Y Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.mapLoc x f) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.push.{1} x f).locMap h)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.locMap x) (CategoryTheory.CategoryStruct.comp.{0, 1} f h)) := by intros; simp only [← CategoryTheory.Category.assoc, _root_.OAI.NumberTheory.Transcendence.OverPoint.mapLoc_locMap, CategoryTheory.Category.id_comp]
@[simp]
lemma locPt_mapLoc :
    x.locPt.hom ≫ x.mapLoc f = (x.push f).locPt.hom :=
  (x.mapLoc_exists f).choose_spec.2
@[simp]
lemma locPt_mapLoc_assoc {Z : Scheme.{0}} (h : (x.push f).loc ⟶ Z) :
    x.locPt.hom ≫ x.mapLoc f ≫ h = (x.push f).locPt.hom ≫ h := by rw [← Category.assoc, x.locPt_mapLoc]
@[simp] lemma push_mapLoc :
    x.locPt.push (x.mapLoc f) = (x.push f).locPt :=
  congrArg (OverPoint.mk _) (x.locPt_mapLoc f)
public def mapLocTo (y : Y.GeomPt) (h : x.push f = y) : x.loc ⟶ y.loc :=
  h ▸ x.mapLoc f
@[simp]
lemma mapLocTo_locMap (y : Y.GeomPt) (h : x.push f = y) :
    x.mapLocTo f y h ≫ y.locMap = x.locMap ≫ f := by
  subst y; exact mapLoc_locMap ..
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.mapLocTo_locMap_assoc : ∀ {X Y : AlgebraicGeometry.Scheme.{0}} (x : X.GeomPt) (f : Quiver.Hom.{0, 1} X Y) (y : Y.GeomPt) (h : Eq.{2} (OAI.NumberTheory.Transcendence.OverPoint.push.{1} x f) y) {Z : AlgebraicGeometry.Scheme.{0}} (h_1 : Quiver.Hom.{0, 1} Y Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.mapLocTo x f y h) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.locMap y) h_1)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.locMap x) (CategoryTheory.CategoryStruct.comp.{0, 1} f h_1)) := by intros; simp only [← CategoryTheory.Category.assoc, _root_.OAI.NumberTheory.Transcendence.OverPoint.mapLocTo_locMap, CategoryTheory.Category.id_comp]
@[simp] lemma push_mapLocTo (y : Y.GeomPt) (h : x.push f = y) :
    x.locPt.push (x.mapLocTo f y h) = y.locPt := by
  subst y; exact push_mapLoc ..
lemma mapLocTo_rfl : x.mapLocTo f _ rfl = x.mapLoc f := rfl
@[simp] lemma mapLocTo_id :
    x.mapLocTo (𝟙 _) _ x.push_id = 𝟙 _ :=
  x.ext_loc x.locMap (by simp) ((push_eq_iff ..).mp (by simp))
lemma mapLocTo_comp (g : Y ⟶ Z) (y : Y.GeomPt) (z : Z.GeomPt)
    (h : x.push f = y) (k : y.push g = z) :
    x.mapLocTo f y h ≫ y.mapLocTo g z k =
      x.mapLocTo (f ≫ g) z (by rw [push_comp, h, k]) :=
  x.ext_loc z.locMap (by simp)
    ((push_eq_iff ..).mp (by rw [push_comp, push_mapLocTo, push_mapLocTo, push_mapLocTo]))
lemma mapLocTo_comp_assoc (g : Y ⟶ Z) (y : Y.GeomPt) (z : Z.GeomPt)
    (h : x.push f = y) (k : y.push g = z) {Z₁ : Scheme.{0}} (h₁ : z.loc ⟶ Z₁) :
    x.mapLocTo f y h ≫ y.mapLocTo g z k ≫ h₁ =
      x.mapLocTo (f ≫ g) z (by rw [push_comp, h, k]) ≫ h₁ := by
  rw [← Category.assoc, x.mapLocTo_comp]
lemma mapLoc_comp (g : Y ⟶ Z) :
    x.mapLoc (f ≫ g) = x.mapLoc f ≫ (x.push f).mapLoc g :=
  (x.mapLocTo_comp f g _ _ rfl rfl).symm
lemma mapLoc_id : x.mapLoc (𝟙 _) = 𝟙 x.loc := x.mapLocTo_id
lemma span_map {i : Z ⟶ T} {u : Z ⟶ X} {v : T ⟶ Y}
    [StrictUniqueLift u] [StrictUniqueLift v]
    (w : CommSq i u v f) (t : x.Lift u) :
    x.mapLoc f ≫ (t.map w).span = t.span ≫ i := by
  apply x.ext_loc v
  · rw [Category.assoc, Lift.span_fac, mapLoc_locMap, Category.assoc, w.w,
      Lift.span_fac_assoc]
  · rw [locPt_mapLoc_assoc, Lift.locPt_span, Lift.locPt_span_assoc, Lift.hom_map]
theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.span_map_assoc : ∀ {X Y Z T : AlgebraicGeometry.Scheme.{0}} (x : X.GeomPt) (f : Quiver.Hom.{0, 1} X Y) {i : Quiver.Hom.{0, 1} Z T} {u : Quiver.Hom.{0, 1} Z X} {v : Quiver.Hom.{0, 1} T Y} [inst : OAI.NumberTheory.Transcendence.StrictUniqueLift u] [inst_1 : OAI.NumberTheory.Transcendence.StrictUniqueLift v] (w : CategoryTheory.CommSq.{0, 1} i u v f) (t : OAI.NumberTheory.Transcendence.OverPoint.Lift.{1} x u) {Z_1 : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} T Z_1), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.mapLoc x f) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.map.{1} t w).span h)) (CategoryTheory.CategoryStruct.comp.{0, 1} t.span (CategoryTheory.CategoryStruct.comp.{0, 1} i h)) := by intros; simp only [← CategoryTheory.Category.assoc, _root_.OAI.NumberTheory.Transcendence.OverPoint.span_map, CategoryTheory.Category.id_comp]
section
variable [StrictUniqueLift f]
@[simp]
lemma mapLoc_span : x.mapLoc f ≫ (x.taut f).span = x.locMap :=
  x.ext_loc f (by simp) (by rw [locPt_mapLoc_assoc, Lift.locPt_span]; exact x.locPt_locMap.symm)
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.mapLoc_span_assoc : ∀ {X Y : AlgebraicGeometry.Scheme.{0}} (x : X.GeomPt) (f : Quiver.Hom.{0, 1} X Y) [inst : OAI.NumberTheory.Transcendence.StrictUniqueLift f] {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} X Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.mapLoc x f) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.taut.{1} x f).span h)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.locMap x) h) := by intros; simp only [← CategoryTheory.Category.assoc, _root_.OAI.NumberTheory.Transcendence.OverPoint.mapLoc_span, CategoryTheory.Category.id_comp]
public instance : IsIso (x.mapLoc f) := by
  obtain ⟨g, h₁, h₂⟩ := StrictUniqueLift.exists_lift x.locMap
    (x.push f).locPt.hom (x.push f).strict_loc (x.taut f).span x.locPt.hom (by rw [Lift.locPt_span]; exact x.locPt_locMap)
  exact ⟨g,
    x.ext_loc x.locMap (by rw [Category.assoc, h₁, mapLoc_span, Category.id_comp]) (by rw [locPt_mapLoc_assoc, h₂, Category.comp_id]),
    (x.push f).ext_loc (x.push f).locMap (by
      rw [Category.assoc, mapLoc_locMap, ← Category.assoc, h₁, Lift.span_fac,
        Category.id_comp]) (by rw [← Category.assoc, h₂, x.locPt_mapLoc, Category.comp_id])⟩
public instance (y : Y.GeomPt) (h : x.push f = y) : IsIso (x.mapLocTo f y h) := by
  subst y
  rw [mapLocTo_rfl]
  infer_instance
end
variable {x f}
namespace Lift
variable {f : Y ⟶ X} [StrictUniqueLift f] (t : x.Lift f)
public abbrev down : t.up.loc ⟶ x.loc := t.up.mapLocTo f x t.push_up
@[simp]
lemma down_span : t.down ≫ t.span = t.up.locMap := by
  induction x, t using Lift.induction with
  | taut y => exact y.mapLoc_span f
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.down_span_assoc : ∀ {X Y : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} {f : Quiver.Hom.{0, 1} Y X} [inst : OAI.NumberTheory.Transcendence.StrictUniqueLift f] (t : OAI.NumberTheory.Transcendence.OverPoint.Lift.{1} x f) {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} Y Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} t.down (CategoryTheory.CategoryStruct.comp.{0, 1} t.span h)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.up.{1} t).locMap h) := by intros; simp only [← CategoryTheory.Category.assoc, _root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.down_span, CategoryTheory.Category.id_comp]
omit [StrictUniqueLift f] in
@[simp]
lemma locPt_down : t.up.locPt.hom ≫ t.down = x.locPt.hom := by
  induction x, t using Lift.induction with
  | taut y => exact y.locPt_mapLoc f
@[simp]
lemma locPt_down_assoc {Z : Scheme.{0}} (h : x.loc ⟶ Z) :
    t.up.locPt.hom ≫ t.down ≫ h = x.locPt.hom ≫ h := by rw [← Category.assoc, t.locPt_down]
end Lift
variable (x f)
public def mapO : (x.push f).O →+* x.O := Sp.pre (x.mapLoc f)
@[simp] lemma spMap_mapO : Sp.map (x.mapO f) = x.mapLoc f := Sp.map_pre _
@[simp] lemma val_mapO (a : (x.push f).O) :
    x.val (x.mapO f a) = (x.push f).val a :=
  DFunLike.congr_fun (show x.val.comp (x.mapO f) = (x.push f).val from
    spMap_inj (by rw [Sp.map_comp, spMap_mapO]; exact x.locPt_mapLoc f)) a
public instance : IsLocalHom (x.mapO f) where
  map_nonunit a h := IsUnit.of_map (x.push f).val _ (by rw [← x.val_mapO]; exact h.map _)
lemma mapO_id : x.mapO (𝟙 X) = RingHom.id x.O :=
  spMap_inj ((x.spMap_mapO _).trans ((x.mapLoc_id).trans Sp.map_id.symm))
lemma mapO_comp (g : Y ⟶ Z) :
    x.mapO (f ≫ g) = (x.mapO f).comp ((x.push f).mapO g) := by
  have h : Sp.map ((x.mapO f).comp ((x.push f).mapO g)) =
      x.mapLoc f ≫ (x.push f).mapLoc g := by
    rw [Sp.map_comp, spMap_mapO, spMap_mapO]
  exact spMap_inj ((x.spMap_mapO (f ≫ g)).trans ((x.mapLoc_comp f g).trans h.symm))
lemma bijective_pre {A B : Type} [CommRing A] [CommRing B] (g : Sp B ⟶ Sp A)
    [IsIso g] : Function.Bijective (Sp.pre g) := by
  have l : (Sp.pre (inv g)).comp (Sp.pre g) = RingHom.id _ :=
    spMap_inj (by simp [Sp.map_comp])
  have r : (Sp.pre g).comp (Sp.pre (inv g)) = RingHom.id _ :=
    spMap_inj (by simp [Sp.map_comp])
  exact ⟨Function.LeftInverse.injective (g := Sp.pre (inv g)) (DFunLike.congr_fun l),
    fun b => ⟨_, DFunLike.congr_fun r b⟩⟩
lemma bijective_mapO [StrictUniqueLift f] : Function.Bijective (x.mapO f) :=
  bijective_pre _
public def locPoint : X.pt x.O := ⟨x.locMap⟩
@[simp]
lemma support_locPoint : x.locPoint.support = x.center := by
  change x.locMap (IsLocalRing.closedPoint x.O) = _
  rw [← x.center_locPt]
  exact congrArg center x.push_locPt
lemma locPoint_mapO :
    (x.push f).locPoint.map (x.mapO f) = f.pt x.locPoint :=
  Scheme.pt.ext (by rw [Scheme.pt.hom_map, spMap_mapO]; exact x.mapLoc_locMap f)
public def ofOs : X.Os x.center →+* x.O :=
  x.locPoint.evalOs' _ x.support_locPoint
public instance : IsLocalHom x.ofOs := by unfold ofOs; infer_instance
lemma ptOs_ofOs : (X.ptOs x.center).map x.ofOs = x.locPoint :=
  Scheme.pt.ptOs_map_evalOs' ..
lemma ofOs_naturality :
    (x.mapO f).comp (x.push f).ofOs = x.ofOs.comp (f.mapOs' x.center (x.push f).center rfl) := by
  apply Scheme.ptOs_map_injective (x.push f).center
  rw [← Scheme.pt.map_map, ptOs_ofOs, locPoint_mapO]
  rw [← x.ptOs_ofOs, Scheme.pt.pt_map, Scheme.pt_ptOs, Scheme.pt.map_map]
  rfl
public def germ : Γ(X, ⊤) →+* x.O := x.locPoint.evalΓ
lemma germ_def (s : Γ(X, ⊤)) : x.germ s = Sp.global.symm (x.locMap.appTop s) := rfl
lemma ofOs_germOs_top (s : Γ(X, ⊤)) :
    x.ofOs (X.germOs ⊤ _ trivial s) = x.germ s :=
  Scheme.pt.evalOs'_germOs_top ..
lemma germ_naturality (s : Γ(Y, ⊤)) :
    x.mapO f ((x.push f).germ s) = x.germ (f.appTop s) := by
  rw [germ, ← Scheme.pt.evalΓ_map, locPoint_mapO]
  rfl
lemma val_locPoint : x.locPoint.map x.val = x.pt := Scheme.pt.ext x.val_locMap
lemma val_germ (s : Γ(X, ⊤)) : x.val (x.germ s) = x.pt.evalΓ s := by
  rw [germ, ← Scheme.pt.evalΓ_map, val_locPoint]
lemma germ_isUnit (s : Γ(X, ⊤)) :
    IsUnit (x.germ s) ↔ x.center ∈ X.basicOpen s := by
  rw [← x.support_locPoint, Scheme.pt.support_basicOpen_iff_evalΓ, germ]
end OverPoint
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.Et.LocFlat ===
section
section
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace OAI.NumberTheory.Transcendence.OverPoint
variable {X Y : Scheme.{0}} (x : X.GeomPt)
public instance {i j : x.Idx} (h : i ≤ j) : Etale (x.basis.trans h) := by
  have : Etale (x.basis.trans h ≫ x.basis.map i) := by
    rw [x.basis.trans_map]
    infer_instance
  exact Etale.of_comp _ (x.basis.map i)
lemma flat_stageMap {i j : x.Idx} (h : i ≤ j) : (x.stageMap i j h).Flat := by
  have : Flat (Sp.map (x.stageMap i j h)) := by
    rw [spMap_stageMap]
    infer_instance
  exact Flat.SpecMap_iff.mp this
private lemma spread_rel (i : x.Idx) {ι : Type} [Fintype ι]
    (f : ι → x.basis.ring i) (v : ι → x.O)
    (h : ∑ n, x.ofStage i (f n) * v n = 0) :
    ∃ k, ∃ e : i ≤ k, ∃ w : ι → x.basis.ring k,
      (∀ n, x.ofStage k (w n) = v n) ∧
      ∑ n, x.stageMap i k e (f n) * w n = 0 := by
  choose l a ha using fun n => x.exists_ofStage (v n)
  obtain ⟨j, hj⟩ := ((Set.finite_range l).insert i).bddAbove
  have e : i ≤ j := hj (Set.mem_insert _ _)
  have e' (n) : l n ≤ j := hj (Set.mem_insert_of_mem _ ⟨n, rfl⟩)
  let b (n) := x.stageMap _ _ (e' n) (a n)
  have hv (n) : x.ofStage j (b n) = v n := by simpa [b] using ha n
  have h' : x.ofStage j (∑ n, x.stageMap _ _ e (f n) * b n) = x.ofStage j 0 := by
    simpa [hv]
  obtain ⟨k, d, hk⟩ := x.ofStage_eq h'
  refine ⟨k, e.trans d, fun n => x.stageMap _ _ d (b n), by simp [hv], ?_⟩
  rw [← x.stageMap_comp]
  simpa using hk
lemma flat_ofStage (i : x.Idx) : (x.ofStage i).Flat := by
  let := (x.ofStage i).toAlgebra
  apply Module.Flat.of_forall_isTrivialRelation
  intro n f v h
  obtain ⟨k, e, w, hv, hw⟩ := x.spread_rel i f v h
  let := (x.stageMap _ _ e).toAlgebra
  obtain ⟨m, a, u, h₁, h₂⟩ :=
    (Module.Flat.iff_forall_isTrivialRelation
      (R := x.basis.ring i) (M := x.basis.ring k)).mp
      (x.flat_stageMap e) (f := f) (x := w) hw
  refine ⟨m, a, fun j => x.ofStage k (u j), fun n => ?_, h₂⟩
  rw [← hv n, h₁, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change x.ofStage k (x.stageMap i k e _ * _) = x.ofStage i (a n j) * _
  rw [map_mul, ofStage_stageMap]
public instance (i : x.Idx) : Flat (x.proj i) := Flat.SpecMap_iff.mpr (x.flat_ofStage i)
public instance : Flat x.locMap := by
  rw [← x.proj_map Classical.ofNonempty]
  infer_instance
lemma isPullback_ofOs :
    IsPullback (𝟙 _) (Sp.map x.ofOs) x.locMap (X.ptOs x.center).hom := by
  have w : Sp.map x.ofOs ≫ (X.ptOs x.center).hom = x.locMap :=
    congrArg Scheme.pt.hom x.ptOs_ofOs
  exact IsPullback.mk' (by simp [w]) (fun _ _ _ h _ => by simpa using h)
    (fun _ a b e => ⟨a, Category.comp_id _, (cancel_mono (X.ptOs x.center).hom).mp
      (by rw [Category.assoc, w, e])⟩)
lemma faithfullyFlat_ofOs : x.ofOs.FaithfullyFlat := by
  have h : Flat (Sp.map x.ofOs) :=
    MorphismProperty.of_isPullback x.isPullback_ofOs inferInstance
  let := x.ofOs.toAlgebra
  have : Module.Flat (X.Os x.center) x.O := Flat.SpecMap_iff.mp h
  have : IsLocalHom (algebraMap (X.Os x.center) x.O) :=
    inferInstanceAs (IsLocalHom x.ofOs)
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom
lemma ofOs_injective : Function.Injective x.ofOs := x.faithfullyFlat_ofOs.injective
lemma germ_eq_iff (s t : Γ(X, ⊤)) :
    x.germ s = x.germ t ↔ X.germOs ⊤ x.center trivial s = X.germOs ⊤ x.center trivial t := by
  rw [← x.ofOs_injective.eq_iff, x.ofOs_germOs_top, x.ofOs_germOs_top]
lemma ext_germ {s t : Γ(X, ⊤)} (h : ∀ x : X.GeomPt, x.germ s = x.germ t) : s = t := by
  apply X.germOs_ext
  intro y _
  obtain ⟨x, rfl⟩ := center_surjective y
  exact (x.germ_eq_iff ..).mp (h x)
lemma fpqc_ofOs : Flat (Sp.map x.ofOs) ∧ Surjective (Sp.map x.ofOs) :=
  (flat_and_surjective_SpecMap_iff _).mpr x.faithfullyFlat_ofOs
lemma ext_locMap {f g : X ⟶ Y}
    (h : ∀ x : X.GeomPt, x.locMap ≫ f = x.locMap ≫ g) : f = g := by
  apply Scheme.Hom.ext_ptOs
  intro y
  obtain ⟨x, rfl⟩ := center_surjective y
  obtain ⟨_, _⟩ := x.fpqc_ofOs
  have := Flat.epi_of_flat_of_surjective (Sp.map x.ofOs)
  apply Scheme.pt.ext
  have e : Sp.map x.ofOs ≫ (X.ptOs x.center).hom = x.locMap :=
    congrArg Scheme.pt.hom x.ptOs_ofOs
  rw [← cancel_epi (Sp.map x.ofOs), Scheme.pt.hom_pt, Scheme.pt.hom_pt,
    ← Category.assoc, ← Category.assoc, e]
  exact h x
lemma range_locMap :
    Set.range x.locMap = {a | a ⤳ x.center} := by
  have w : Sp.map x.ofOs ≫ (X.ptOs x.center).hom = x.locMap :=
    congrArg Scheme.pt.hom x.ptOs_ofOs
  have := x.fpqc_ofOs.2
  rw [← w]
  change Set.range ((X.ptOs x.center).hom ∘ Sp.map x.ofOs) = _
  rw [Set.range_comp, (Sp.map x.ofOs).surjective.range_eq, Set.image_univ]
  exact Scheme.range_fromSpecStalk
section
variable (f : Y ⟶ X) [StrictUniqueLift f]
lemma exists_lift_strict (y : Y) (h : f y = x.center) :
    ∃ t : x.Lift f, t.up.center = y := by
  obtain ⟨p, hp, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := x.hom) y default h
  obtain ⟨p, rfl⟩ := center_surjective p
  let a := p.hom ≫ pullback.fst f x.hom
  let b := p.hom ≫ pullback.snd f x.hom
  obtain ⟨l, w, e⟩ := StrictUniqueLift.exists_lift f b (isStrictCenter_field _)
    x.hom a (by simp [a, b, pullback.condition])
  refine ⟨⟨l, w⟩, ?_⟩
  change l default = _
  rw [Subsingleton.elim (default : Sp x.Ω) (b default), ← Scheme.Hom.comp_apply, e]
  exact hp
lemma nonempty_lift_strict : Nonempty (x.Lift f) ↔ x.center ∈ Set.range f :=
  ⟨fun ⟨t⟩ => ⟨_, t.apply_center_up⟩, fun ⟨y, hy⟩ =>
    ⟨(x.exists_lift_strict f y hy).choose⟩⟩
end
lemma nonempty_lift_locMap (y : X.GeomPt) :
    Nonempty (y.Lift x.locMap) ↔ y.center ⤳ x.center := by
  rw [nonempty_lift_strict, range_locMap]
  rfl
end OAI.NumberTheory.Transcendence.OverPoint
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.ModSh.Defs ===
section
section
namespace OAI.NumberTheory.Transcendence
universe u v w
variable {S : Site}
public structure RingSh (S : Site.{u}) where
  stalk : S.pt → Type v
  [instCommRing (p : S.pt) : CommRing (stalk p)]
  sheets : Sheets stalk
  good_zero {U : S.Obj} : sheets.Good (0 : S.Fam stalk U)
  good_add {U : S.Obj} {s t : S.Fam stalk U} :
    sheets.Good s → sheets.Good t → sheets.Good (s + t)
  good_neg {U : S.Obj} {s : S.Fam stalk U} :
    sheets.Good s → sheets.Good (-s)
  good_one {U : S.Obj} : sheets.Good (1 : S.Fam stalk U)
  good_mul {U : S.Obj} {s t : S.Fam stalk U} :
    sheets.Good s → sheets.Good t → sheets.Good (s * t)
public instance _mtInst_89.{_w0,_w1} : {S : OAI.NumberTheory.Transcendence.Site.{_w0}} → (self : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w1} S) → (p : OAI.NumberTheory.Transcendence.Site.pt.{_w0} S) → CommRing.{_w1} (OAI.NumberTheory.Transcendence.RingSh.stalk.{_w0, _w1} self p) := @_root_.OAI.NumberTheory.Transcendence.RingSh.instCommRing.{_w0,_w1}
public instance {S : Site.{u}} : CoeFun (RingSh.{u,v} S) (fun _ ↦ S.pt → Type v) :=
  ⟨RingSh.stalk⟩
public structure ModSh {S : Site.{u}} (R : RingSh.{u,v} S) where
  stalk : S.pt → Type w
  [instAddCommGroup (p : S.pt) : AddCommGroup (stalk p)]
  [instModule (p : S.pt) : Module (R p) (stalk p)]
  sheets : Sheets stalk
  good_zero {U : S.Obj} : sheets.Good (0 : S.Fam stalk U)
  good_add {U : S.Obj} {s t : S.Fam stalk U} :
    sheets.Good s → sheets.Good t → sheets.Good (s + t)
  good_neg {U : S.Obj} {s : S.Fam stalk U} :
    sheets.Good s → sheets.Good (-s)
  good_smul {U : S.Obj} {a : S.Fam R U} {s : S.Fam stalk U} :
    R.sheets.Good a → sheets.Good s → sheets.Good (a • s)
public instance _mtInst_90.{_w0,_w1,_w2} : {S : OAI.NumberTheory.Transcendence.Site.{_w0}} → {R : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w1} S} → (self : OAI.NumberTheory.Transcendence.ModSh.{_w0, _w1, _w2} R) → (p : OAI.NumberTheory.Transcendence.Site.pt.{_w0} S) → AddCommGroup.{_w2} (OAI.NumberTheory.Transcendence.ModSh.stalk.{_w0, _w1, _w2} self p) := @_root_.OAI.NumberTheory.Transcendence.ModSh.instAddCommGroup.{_w0,_w1,_w2}
public instance _mtInst_91.{_w0,_w1,_w2} : {S : OAI.NumberTheory.Transcendence.Site.{_w0}} → {R : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w1} S} → (self : OAI.NumberTheory.Transcendence.ModSh.{_w0, _w1, _w2} R) → (p : OAI.NumberTheory.Transcendence.Site.pt.{_w0} S) → _root_.Module.{_w1, _w2} (OAI.NumberTheory.Transcendence.RingSh.stalk.{_w0, _w1} R p) (OAI.NumberTheory.Transcendence.ModSh.stalk.{_w0, _w1, _w2} self p) := @_root_.OAI.NumberTheory.Transcendence.ModSh.instModule.{_w0,_w1,_w2}
public instance {S : Site.{u}} {R : RingSh.{u,v} S} :
    CoeFun (ModSh.{u,v,w} R) (fun _ ↦ S.pt → Type w) :=
  ⟨ModSh.stalk⟩
namespace RingSh
variable (R : RingSh S)
public abbrev Fam := S.Fam R
public abbrev Raw := ∀ p, R p
public abbrev Good {U : S.Obj} := R.sheets.Good (U := U)
public instance : R.sheets.Additive where
  zero _ := R.good_zero
  add _ _ _ := R.good_add
  neg _ _ := R.good_neg
public abbrev self : ModSh R where
  stalk := R
  sheets := R.sheets
  good_zero := R.good_zero
  good_add := R.good_add
  good_neg := R.good_neg
  good_smul := R.good_mul
end RingSh
variable {R : RingSh S}
namespace ModSh
variable (M : ModSh R)
public abbrev Fam := S.Fam M
public abbrev Raw := ∀ p, M p
public abbrev Good {U : S.Obj} := M.sheets.Good (U := U)
public instance : M.sheets.Additive where
  zero _ := M.good_zero
  add _ _ _ := M.good_add
  neg _ _ := M.good_neg
public abbrev toAbSh : AbSh S where
  stalk p := AddCommGrpCat.of (M p)
  sheets := M.sheets
  additive := by infer_instance
public abbrev toSh : Sh S := ⟨_, M.sheets⟩
end ModSh
public abbrev RingSh.toAbSh (R : RingSh S) := R.self.toAbSh
public abbrev RingSh.toSh (R : RingSh S) := R.self.toSh
public structure RingSh.Hom (R : RingSh S) (T : RingSh S) where
  stalk (p : S.pt) : R p →+* T p
  good : R.sheets.Map T.sheets (fun p ↦ stalk p)
theorem _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.ext.{_w0,_w1,_w2} : ∀ {S : OAI.NumberTheory.Transcendence.Site.{_w0}} {R : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w1} S} {T : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w2} S} {x y : OAI.NumberTheory.Transcendence.RingSh.Hom.{_w0, _w1, _w2} R T}, Eq.{max (max (_w0 + 1) (_w1 + 1)) (_w2 + 1)} (OAI.NumberTheory.Transcendence.RingSh.Hom.stalk.{_w0, _w1, _w2} x) (OAI.NumberTheory.Transcendence.RingSh.Hom.stalk.{_w0, _w1, _w2} y) → Eq.{max (max (_w0 + 1) (_w1 + 1)) (_w2 + 1)} x y := by intros; rename_i _x _y _h1; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.ext_iff.{_w0,_w1,_w2} : ∀ {S : OAI.NumberTheory.Transcendence.Site.{_w0}} {R : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w1} S} {T : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w2} S} {x y : OAI.NumberTheory.Transcendence.RingSh.Hom.{_w0, _w1, _w2} R T}, Eq.{max (max (_w0 + 1) (_w1 + 1)) (_w2 + 1)} x y ↔ Eq.{max (max (_w0 + 1) (_w1 + 1)) (_w2 + 1)} (OAI.NumberTheory.Transcendence.RingSh.Hom.stalk.{_w0, _w1, _w2} x) (OAI.NumberTheory.Transcendence.RingSh.Hom.stalk.{_w0, _w1, _w2} y) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.ext; exact _h⟩
public structure ModSh.Hom (M : ModSh R) (N : ModSh R) where
  stalk (p : S.pt) : M p →ₗ[R p] N p
  good : M.sheets.Map N.sheets (fun p ↦ stalk p)
theorem _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ext.{_w0,_w1,_w2,_w3} : ∀ {S : OAI.NumberTheory.Transcendence.Site.{_w0}} {R : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w1} S} {M : OAI.NumberTheory.Transcendence.ModSh.{_w0, _w1, _w2} R} {N : OAI.NumberTheory.Transcendence.ModSh.{_w0, _w1, _w3} R} {x y : OAI.NumberTheory.Transcendence.ModSh.Hom.{_w0, _w1, _w2, _w3} M N}, Eq.{max (max (_w0 + 1) (_w2 + 1)) (_w3 + 1)} (OAI.NumberTheory.Transcendence.ModSh.Hom.stalk.{_w0, _w1, _w2, _w3} x) (OAI.NumberTheory.Transcendence.ModSh.Hom.stalk.{_w0, _w1, _w2, _w3} y) → Eq.{max (max (_w0 + 1) (_w2 + 1)) (_w3 + 1)} x y := by intros; rename_i _x _y _h1; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ext_iff.{_w0,_w1,_w2,_w3} : ∀ {S : OAI.NumberTheory.Transcendence.Site.{_w0}} {R : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w1} S} {M : OAI.NumberTheory.Transcendence.ModSh.{_w0, _w1, _w2} R} {N : OAI.NumberTheory.Transcendence.ModSh.{_w0, _w1, _w3} R} {x y : OAI.NumberTheory.Transcendence.ModSh.Hom.{_w0, _w1, _w2, _w3} M N}, Eq.{max (max (_w0 + 1) (_w2 + 1)) (_w3 + 1)} x y ↔ Eq.{max (max (_w0 + 1) (_w2 + 1)) (_w3 + 1)} (OAI.NumberTheory.Transcendence.ModSh.Hom.stalk.{_w0, _w1, _w2, _w3} x) (OAI.NumberTheory.Transcendence.ModSh.Hom.stalk.{_w0, _w1, _w2, _w3} y) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ext; exact _h⟩
namespace RingSh.Hom
variable {M : RingSh S} {N : RingSh S} {P : RingSh S} {Q : RingSh S}
public instance : CoeFun (M.Hom N) (fun _ ↦ ∀ p, M p →+* N p) := ⟨stalk⟩
public def id (M : RingSh S) : M.Hom M where
  stalk _ := RingHom.id _
  good _ _ h := h
@[simp] theorem id_stalk (p : S.pt) :
    id M p = RingHom.id _ := rfl
public def comp (g : N.Hom P) (f : M.Hom N) : M.Hom P where
  stalk p := (g p).comp (f p)
  good _ _ h := g.good (f.good h)
@[simp] theorem comp_stalk (g : N.Hom P) (f : M.Hom N) (p : S.pt) :
    g.comp f p = (g p).comp (f p) := rfl
@[simp] theorem id_comp (f : M.Hom N) : (id N).comp f = f := by apply Hom.ext; rfl
@[simp] theorem comp_id (f : M.Hom N) : f.comp (id M) = f := by apply Hom.ext; rfl
theorem comp_assoc (f : P.Hom Q) (g : N.Hom P) (h : M.Hom N) :
    (f.comp g).comp h = f.comp (g.comp h) := by apply Hom.ext; rfl
public abbrev toAbSh (f : M.Hom N) : M.toAbSh.Hom N.toAbSh where
  app p := (f p).toAddMonoidHom
  map := f.good
public abbrev toSheets (f : M.Hom N) : M.sheets.Hom N.sheets where
  app p := f p
  map := f.good
public def rawMap (f : M.Hom N) : M.Raw →+* N.Raw where
  toFun x p := f p (x p)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_zero' := funext fun _ ↦ map_zero _
  map_mul' _ _ := funext fun _ ↦ map_mul _ _ _
  map_one' := funext fun _ ↦ map_one _
@[simp] theorem rawMap_apply (f : M.Hom N) (x : M.Raw) (p : S.pt) :
    f.rawMap x p = f p (x p) := rfl
end RingSh.Hom
namespace ModSh.Hom
variable {M : ModSh R} {N : ModSh R} {P : ModSh R} {Q : ModSh R}
public instance : CoeFun (M.Hom N) (fun _ ↦ ∀ p, M p →ₗ[R p] N p) := ⟨stalk⟩
public def id (M : ModSh R) : M.Hom M where
  stalk _ := LinearMap.id
  good _ _ h := h
@[simp] theorem id_stalk (p : S.pt) :
    id M p = LinearMap.id := rfl
public def comp (g : N.Hom P) (f : M.Hom N) : M.Hom P where
  stalk p := (g p).comp (f p)
  good _ _ h := g.good (f.good h)
@[simp] theorem comp_stalk (g : N.Hom P) (f : M.Hom N) (p : S.pt) :
    g.comp f p = (g p).comp (f p) := rfl
@[simp] theorem id_comp (f : M.Hom N) : (id N).comp f = f := by apply Hom.ext; rfl
@[simp] theorem comp_id (f : M.Hom N) : f.comp (id M) = f := by apply Hom.ext; rfl
theorem comp_assoc (f : P.Hom Q) (g : N.Hom P) (h : M.Hom N) :
    (f.comp g).comp h = f.comp (g.comp h) := by apply Hom.ext; rfl
public abbrev toAbSh (f : M.Hom N) : M.toAbSh.Hom N.toAbSh where
  app p := (f p).toAddMonoidHom
  map := f.good
public abbrev toSheets (f : M.Hom N) : M.sheets.Hom N.sheets where
  app p := f p
  map := f.good
public def rawMap (f : M.Hom N) : M.Raw →ₗ[R.Raw] N.Raw where
  toFun x p := f p (x p)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' _ _ := funext fun _ ↦ map_smul _ _ _
@[simp] theorem rawMap_apply (f : M.Hom N) (x : M.Raw) (p : S.pt) :
    f.rawMap x p = f p (x p) := rfl
end ModSh.Hom
namespace ModSh.Hom
variable {M : ModSh R} {N : ModSh R}
public def subgroup (M : ModSh R) (N : ModSh R) :
    AddSubgroup (∀ p, M p →ₗ[R p] N p) where
  carrier := {f | M.sheets.Map N.sheets (fun p ↦ f p)}
  zero_mem' := fun _ _ _ ↦ N.good_zero
  add_mem' hf hg := fun _ _ h ↦ N.good_add (hf h) (hg h)
  neg_mem' hf := fun _ _ h ↦ N.good_neg (hf h)
public instance : Zero (M.Hom N) := ⟨⟨0, fun _ _ _ ↦ N.good_zero⟩⟩
public instance : Add (M.Hom N) :=
  ⟨fun f g ↦ ⟨f.stalk + g.stalk, (subgroup M N).add_mem f.good g.good⟩⟩
public instance : Neg (M.Hom N) :=
  ⟨fun f ↦ ⟨-f.stalk, (subgroup M N).neg_mem f.good⟩⟩
public instance : Sub (M.Hom N) :=
  ⟨fun f g ↦ ⟨f.stalk - g.stalk, (subgroup M N).sub_mem f.good g.good⟩⟩
public instance : SMul ℕ (M.Hom N) :=
  ⟨fun n f ↦ ⟨n • f.stalk, (subgroup M N).nsmul_mem f.good n⟩⟩
public instance : SMul ℤ (M.Hom N) :=
  ⟨fun n f ↦ ⟨n • f.stalk, (subgroup M N).zsmul_mem f.good n⟩⟩
public instance : AddCommGroup (M.Hom N) :=
  Function.Injective.addCommGroup stalk (fun _ _ ↦ Hom.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
@[simp] theorem zero_stalk (p : S.pt) : (0 : M.Hom N) p = 0 := rfl
@[simp] theorem add_stalk (f g : M.Hom N) (p : S.pt) : (f+g) p = f p + g p := rfl
@[simp] theorem neg_stalk (f : M.Hom N) (p : S.pt) : (-f) p = -f p := rfl
@[simp] theorem sub_stalk (f g : M.Hom N) (p : S.pt) : (f-g) p = f p - g p := rfl
public def stalkAddHom (p : S.pt) : M.Hom N →+ (M p →ₗ[R p] N p) where
  toFun f := f p
  map_zero' := rfl
  map_add' _ _ := rfl
end ModSh.Hom
public structure RingSh.Equiv (R : RingSh S) (T : RingSh S) where
  stalk (p : S.pt) : R p ≃+* T p
  good : R.sheets.Map T.sheets (fun p ↦ stalk p)
theorem _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.ext.{_w0,_w1,_w2} : ∀ {S : OAI.NumberTheory.Transcendence.Site.{_w0}} {R : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w1} S} {T : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w2} S} {x y : OAI.NumberTheory.Transcendence.RingSh.Equiv.{_w0, _w1, _w2} R T}, Eq.{max (max (_w0 + 1) (_w1 + 1)) (_w2 + 1)} (OAI.NumberTheory.Transcendence.RingSh.Equiv.stalk.{_w0, _w1, _w2} x) (OAI.NumberTheory.Transcendence.RingSh.Equiv.stalk.{_w0, _w1, _w2} y) → Eq.{max (max (_w0 + 1) (_w1 + 1)) (_w2 + 1)} x y := by intros; rename_i _x _y _h1; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.ext_iff.{_w0,_w1,_w2} : ∀ {S : OAI.NumberTheory.Transcendence.Site.{_w0}} {R : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w1} S} {T : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w2} S} {x y : OAI.NumberTheory.Transcendence.RingSh.Equiv.{_w0, _w1, _w2} R T}, Eq.{max (max (_w0 + 1) (_w1 + 1)) (_w2 + 1)} x y ↔ Eq.{max (max (_w0 + 1) (_w1 + 1)) (_w2 + 1)} (OAI.NumberTheory.Transcendence.RingSh.Equiv.stalk.{_w0, _w1, _w2} x) (OAI.NumberTheory.Transcendence.RingSh.Equiv.stalk.{_w0, _w1, _w2} y) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.ext; exact _h⟩
public structure ModSh.Equiv (M : ModSh R) (N : ModSh R) where
  stalk (p : S.pt) : M p ≃ₗ[R p] N p
  good : M.sheets.Map N.sheets (fun p ↦ stalk p)
theorem _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.ext.{_w0,_w1,_w2,_w3} : ∀ {S : OAI.NumberTheory.Transcendence.Site.{_w0}} {R : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w1} S} {M : OAI.NumberTheory.Transcendence.ModSh.{_w0, _w1, _w2} R} {N : OAI.NumberTheory.Transcendence.ModSh.{_w0, _w1, _w3} R} {x y : OAI.NumberTheory.Transcendence.ModSh.Equiv.{_w0, _w1, _w2, _w3} M N}, Eq.{max (max (_w0 + 1) (_w2 + 1)) (_w3 + 1)} (OAI.NumberTheory.Transcendence.ModSh.Equiv.stalk.{_w0, _w1, _w2, _w3} x) (OAI.NumberTheory.Transcendence.ModSh.Equiv.stalk.{_w0, _w1, _w2, _w3} y) → Eq.{max (max (_w0 + 1) (_w2 + 1)) (_w3 + 1)} x y := by intros; rename_i _x _y _h1; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.ext_iff.{_w0,_w1,_w2,_w3} : ∀ {S : OAI.NumberTheory.Transcendence.Site.{_w0}} {R : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w1} S} {M : OAI.NumberTheory.Transcendence.ModSh.{_w0, _w1, _w2} R} {N : OAI.NumberTheory.Transcendence.ModSh.{_w0, _w1, _w3} R} {x y : OAI.NumberTheory.Transcendence.ModSh.Equiv.{_w0, _w1, _w2, _w3} M N}, Eq.{max (max (_w0 + 1) (_w2 + 1)) (_w3 + 1)} x y ↔ Eq.{max (max (_w0 + 1) (_w2 + 1)) (_w3 + 1)} (OAI.NumberTheory.Transcendence.ModSh.Equiv.stalk.{_w0, _w1, _w2, _w3} x) (OAI.NumberTheory.Transcendence.ModSh.Equiv.stalk.{_w0, _w1, _w2, _w3} y) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.ext; exact _h⟩
public structure ModSh.Pairing (M : ModSh R) (N : ModSh R) (P : ModSh R) where
  stalk (p : S.pt) : M p →ₗ[R p] N p →ₗ[R p] P p
  good : M.sheets.Map₂ N.sheets P.sheets (fun p s t ↦ stalk p s t)
theorem _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.ext.{_w0,_w1,_w2,_w3,_w4} : ∀ {S : OAI.NumberTheory.Transcendence.Site.{_w0}} {R : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w1} S} {M : OAI.NumberTheory.Transcendence.ModSh.{_w0, _w1, _w2} R} {N : OAI.NumberTheory.Transcendence.ModSh.{_w0, _w1, _w3} R} {P : OAI.NumberTheory.Transcendence.ModSh.{_w0, _w1, _w4} R} {x y : OAI.NumberTheory.Transcendence.ModSh.Pairing.{_w0, _w1, _w2, _w3, _w4} M N P}, Eq.{max (max (max (_w0 + 1) (_w2 + 1)) (_w3 + 1)) (_w4 + 1)} (OAI.NumberTheory.Transcendence.ModSh.Pairing.stalk.{_w0, _w1, _w2, _w3, _w4} x) (OAI.NumberTheory.Transcendence.ModSh.Pairing.stalk.{_w0, _w1, _w2, _w3, _w4} y) → Eq.{max (max (max (_w0 + 1) (_w2 + 1)) (_w3 + 1)) (_w4 + 1)} x y := by intros; rename_i _x _y _h1; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.ext_iff.{_w0,_w1,_w2,_w3,_w4} : ∀ {S : OAI.NumberTheory.Transcendence.Site.{_w0}} {R : OAI.NumberTheory.Transcendence.RingSh.{_w0, _w1} S} {M : OAI.NumberTheory.Transcendence.ModSh.{_w0, _w1, _w2} R} {N : OAI.NumberTheory.Transcendence.ModSh.{_w0, _w1, _w3} R} {P : OAI.NumberTheory.Transcendence.ModSh.{_w0, _w1, _w4} R} {x y : OAI.NumberTheory.Transcendence.ModSh.Pairing.{_w0, _w1, _w2, _w3, _w4} M N P}, Eq.{max (max (max (_w0 + 1) (_w2 + 1)) (_w3 + 1)) (_w4 + 1)} x y ↔ Eq.{max (max (max (_w0 + 1) (_w2 + 1)) (_w3 + 1)) (_w4 + 1)} (OAI.NumberTheory.Transcendence.ModSh.Pairing.stalk.{_w0, _w1, _w2, _w3, _w4} x) (OAI.NumberTheory.Transcendence.ModSh.Pairing.stalk.{_w0, _w1, _w2, _w3, _w4} y) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.ext; exact _h⟩
public instance {T : RingSh S} : CoeFun (R.Equiv T) (fun _ ↦ ∀ p, R p ≃+* T p) :=
  ⟨RingSh.Equiv.stalk⟩
public instance {M : ModSh R} {N : ModSh R} :
    CoeFun (M.Equiv N) (fun _ ↦ ∀ p, M p ≃ₗ[R p] N p) :=
  ⟨ModSh.Equiv.stalk⟩
public instance {M : ModSh R} {N : ModSh R} {P : ModSh R} :
    CoeFun (M.Pairing N P) (fun _ ↦ ∀ p, M p →ₗ[R p] N p →ₗ[R p] P p) :=
  ⟨ModSh.Pairing.stalk⟩
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.ModSh.Sections ===
section
section
namespace OAI.NumberTheory.Transcendence
variable {S : Site}
variable {D : S.pt → Type*} {d : Sheets D}
namespace Sheets
variable {A : S.pt → Type*} {B : S.pt → Type*}
public class HasMul [∀ p, One (A p)] [∀ p, Mul (A p)] (a : Sheets A) : Prop where
  one : a.Global 1
  mul : a.Map₂ a a (fun _ ↦ (· * ·))
public class HasSMul [∀ p, SMul (A p) (B p)] (a : Sheets A) (b : Sheets B) : Prop where
  smul : a.Map₂ b b (fun _ ↦ (· • ·))
public instance [∀ p, MulOneClass (A p)] {a : Sheets A} [h : a.HasMul] : a.HasSMul a :=
  ⟨h.mul⟩
variable {a : Sheets A} {b : Sheets B} {U : S.Obj}
section
variable [∀ p, SMul (A p) (B p)] [hs : a.HasSMul b]
lemma Good.smul {s : S.Fam A U} {t : S.Fam B U}
    (h : a.Good s) (h' : b.Good t) : b.Good (s • t) :=
  hs.smul h h'
lemma Global.smul {s : ∀ p, A p} {t : ∀ p, B p}
    (h : a.Global s) (h' : b.Global t) : b.Global (s • t) :=
  fun V ↦ hs.smul (h V) (h' V)
public instance : SMul (d.Hom a) (d.Hom b) :=
  ⟨fun f g ↦ ⟨f.app • g.app, fun _ _ h ↦ hs.smul (f.map h) (g.map h)⟩⟩
@[simp] lemma Hom.smul_app (f : d.Hom a) (g : d.Hom b) :
    (f • g).app = f.app • g.app := rfl
end
section
variable [∀ p, One (A p)] [∀ p, Mul (A p)]
lemma global_one (a : Sheets A) [hm : a.HasMul] : a.Global 1 := hm.one
lemma good_one (a : Sheets A) [a.HasMul] (U : S.Obj) : a.Good (U := U) 1 :=
  a.global_one U
variable [hm : a.HasMul]
lemma Good.mul {s t : S.Fam A U} (h : a.Good s) (h' : a.Good t) : a.Good (s * t) :=
  hm.mul h h'
lemma Global.mul {s t} (h : a.Global s) (h' : a.Global t) : a.Global (s * t) :=
  fun V ↦ hm.mul (h V) (h' V)
public instance : One (d.Hom a) := ⟨⟨1, fun _ _ _ ↦ a.good_one _⟩⟩
public instance : Mul (d.Hom a) :=
  ⟨fun f g ↦ ⟨f.app * g.app, fun _ _ h ↦ (f.map h).mul (g.map h)⟩⟩
@[simp] lemma Hom.one_app : (1 : d.Hom a).app = 1 := rfl
@[simp] lemma Hom.mul_app (f g : d.Hom a) : (f * g).app = f.app * g.app := rfl
end
section
variable [∀ p, CommRing (A p)]
lemma Good.pow [a.HasMul] {s : S.Fam A U} (h : a.Good s) (n : ℕ) : a.Good (s ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact a.good_one _
  | succ _ ih => rw [pow_succ]; exact ih.mul h
public instance [a.HasMul] : Pow (d.Hom a) ℕ :=
  ⟨fun f n ↦ ⟨f.app ^ n, fun _ _ h ↦ (f.map h).pow n⟩⟩
lemma good_natCast (a : Sheets A) [a.Additive] [a.HasMul] (U : S.Obj) (n : ℕ) :
    a.Good (U := U) n := by
  simpa only [nsmul_eq_mul, mul_one] using (a.good_one U).nsmul n
lemma good_intCast (a : Sheets A) [a.Additive] [a.HasMul] (U : S.Obj) (n : ℤ) :
    a.Good (U := U) n := by
  simpa only [zsmul_eq_mul, mul_one] using (a.good_one U).zsmul n
@[simp] lemma Hom.pow_app [a.HasMul] (f : d.Hom a) (n : ℕ) : (f^n).app = f.app ^ n := rfl
variable [a.Additive] [a.HasMul]
public instance : NatCast (d.Hom a) := ⟨fun n ↦ ⟨n, fun _ _ _ ↦ a.good_natCast _ n⟩⟩
public instance : IntCast (d.Hom a) := ⟨fun n ↦ ⟨n, fun _ _ _ ↦ a.good_intCast _ n⟩⟩
public instance : CommRing (d.Hom a) := by
  apply Function.Injective.commRing Hom.app Hom.app_injective <;> intros <;> rfl
@[simp] lemma Hom.natCast_app (n : ℕ) : (n : d.Hom a).app = n := rfl
@[simp] lemma Hom.intCast_app (n : ℤ) : (n : d.Hom a).app = n := rfl
variable [∀ p, AddCommGroup (B p)] [∀ p, Module (A p) (B p)] [b.Additive] [a.HasSMul b]
public instance : Module (d.Hom a) (d.Hom b) where
  one_smul f := Hom.ext (one_smul (∀ p, D p → A p) f.app)
  mul_smul f g h := Hom.ext (mul_smul f.app g.app h.app)
  smul_zero f := Hom.ext (smul_zero f.app)
  smul_add f g h := Hom.ext (smul_add f.app g.app h.app)
  add_smul f g h := Hom.ext (add_smul f.app g.app h.app)
  zero_smul f := Hom.ext (zero_smul (∀ p, D p → A p) f.app)
end
end Sheets
variable {R : RingSh S}
public instance (R : RingSh S) : R.sheets.HasMul where
  one _ := R.good_one
  mul _ _ _ := R.good_mul
public instance (M : ModSh R) : R.sheets.HasSMul M.sheets where
  smul _ _ _ := M.good_smul
public abbrev RingSh.Over (R : RingSh S) (d : Sheets D) := d.Hom R.sheets
public abbrev RingSh.Sec (R : RingSh S) := R.sheets.Sec
public abbrev RingSh.Sections (R : RingSh S) := R.sheets.Sections
public abbrev ModSh.Over (M : ModSh R) (d : Sheets D) := d.Hom M.sheets
public abbrev ModSh.Sec (M : ModSh R) := M.sheets.Sec
public abbrev ModSh.Sections (M : ModSh R) := M.sheets.Sections
variable {U V : S.Obj} {E : S.pt → Type*} {e : Sheets E}
open CategoryTheory
namespace RingSh
variable (R)
public def eval (d : Sheets D) (p : S.pt) (x : D p) : R.Over d →+* R p where
  toFun s := s p x
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
public abbrev germ (U : S.Obj) (p : S.pt) (x : S.ptOver U p) : R.Sec U →+* R p :=
  R.eval _ p x
public def pre (f : e.Hom d) : R.Over d →+* R.Over e where
  toFun s := s.comp f
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
public def res (i : V ⟶ U) : R.Sec U →+* R.Sec V :=
  R.pre (S.yonMap i)
variable {R} {T : RingSh S}
public def Hom.over (f : R.Hom T) (d : Sheets D) : R.Over d →+* T.Over d where
  toFun s := f.toSheets.comp s
  map_one' := by apply Sheets.Hom.ext; funext p x; exact map_one (f _)
  map_zero' := by apply Sheets.Hom.ext; funext p x; exact map_zero (f _)
  map_add' _ _ := by apply Sheets.Hom.ext; funext p x; exact map_add (f _) _ _
  map_mul' _ _ := by apply Sheets.Hom.ext; funext p x; exact map_mul (f _) _ _
public def Hom.sec (f : R.Hom T) (U : S.Obj) : R.Sec U →+* T.Sec U := f.over _
public def Hom.sections (f : R.Hom T) : R.Sections →+* T.Sections := f.over _
end RingSh
namespace ModSh
variable (M : ModSh R)
public def eval (d : Sheets D) (p : S.pt) (x : D p) :
    M.Over d →ₛₗ[R.eval d p x] M p where
  toFun s := s p x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
public abbrev germ (U : S.Obj) (p : S.pt) (x : S.ptOver U p) :
    M.Sec U →ₛₗ[R.germ U p x] M p :=
  M.eval _ p x
public def pre (f : e.Hom d) : M.Over d →ₛₗ[R.pre f] M.Over e where
  toFun s := s.comp f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
public def res (i : V ⟶ U) : M.Sec U →ₛₗ[R.res i] M.Sec V :=
  M.pre (S.yonMap i)
variable {M} {N : ModSh R}
public def Hom.over (f : M.Hom N) (d : Sheets D) : M.Over d →ₗ[R.Over d] N.Over d where
  toFun s := f.toSheets.comp s
  map_add' _ _ := by apply Sheets.Hom.ext; funext p x; exact map_add (f _) _ _
  map_smul' _ _ := by apply Sheets.Hom.ext; funext p x; exact map_smul (f _) _ _
public def Hom.sec (f : M.Hom N) (U : S.Obj) : M.Sec U →ₗ[R.Sec U] N.Sec U :=
  f.over _
public def Hom.sections (f : M.Hom N) : M.Sections →ₗ[R.Sections] N.Sections :=
  f.over _
end ModSh
namespace RingSh
variable (M : RingSh S)
@[simp] lemma eval_apply (p : S.pt) (x : D p) (s : M.Over d) :
    M.eval d p x s = s p x := rfl
lemma germ_apply (p : S.pt) (x : S.ptOver U p) (s : M.Sec U) :
    M.germ U p x s = s p x := rfl
@[simp] lemma pre_apply (f : e.Hom d) (s : M.Over d) (p : S.pt) (x : E p) :
    M.pre f s p x = s p (f p x) := rfl
@[simp] lemma res_apply (i : V ⟶ U) (s : M.Sec U) (p : S.pt) (x : S.ptOver V p) :
    M.res i s p x = s p (S.map i p x) := rfl
variable {M} {N : RingSh S}
@[simp] lemma Hom.over_apply (f : M.Hom N) (s : M.Over d) (p : S.pt) (x : D p) :
    f.over d s p x = f p (s p x) := rfl
@[simp] lemma Hom.sec_apply (f : M.Hom N) (s : M.Sec U) (p : S.pt) (x : S.ptOver U p) :
    f.sec U s p x = f p (s p x) := rfl
@[simp] lemma Hom.sections_apply (f : M.Hom N) (s : M.Sections) (p : S.pt) (x : Unit) :
    f.sections s p x = f p (s p x) := rfl
end RingSh
namespace ModSh
variable (M : ModSh R)
@[simp] lemma eval_apply (p : S.pt) (x : D p) (s : M.Over d) :
    M.eval d p x s = s p x := rfl
lemma germ_apply (p : S.pt) (x : S.ptOver U p) (s : M.Sec U) :
    M.germ U p x s = s p x := rfl
@[simp] lemma pre_apply (f : e.Hom d) (s : M.Over d) (p : S.pt) (x : E p) :
    M.pre f s p x = s p (f p x) := rfl
@[simp] lemma res_apply (i : V ⟶ U) (s : M.Sec U) (p : S.pt) (x : S.ptOver V p) :
    M.res i s p x = s p (S.map i p x) := rfl
variable {M} {N : ModSh R}
@[simp] lemma Hom.over_apply (f : M.Hom N) (s : M.Over d) (p : S.pt) (x : D p) :
    f.over d s p x = f p (s p x) := rfl
@[simp] lemma Hom.sec_apply (f : M.Hom N) (s : M.Sec U) (p : S.pt) (x : S.ptOver U p) :
    f.sec U s p x = f p (s p x) := rfl
@[simp] lemma Hom.sections_apply (f : M.Hom N) (s : M.Sections) (p : S.pt) (x : Unit) :
    f.sections s p x = f p (s p x) := rfl
end ModSh
public instance (S : Site) (K : Type*) [CommRing K] : (Sheets.const S K).HasMul where
  one := Sheets.global_const S 1
  mul := Sheets.map₂_const S _
public instance (S : Site) (K : Type*) (L : Type*) [SMul K L] :
    (Sheets.const S K).HasSMul (Sheets.const S L) where
  smul := Sheets.map₂_const S _
public def RingSh.const (S : Site) (K : Type*) [CommRing K] : RingSh S where
  stalk _ := K
  sheets := Sheets.const S K
  good_zero := Sheets.good_zero _ _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_one := Sheets.good_one _ _
  good_mul := Sheets.Good.mul
public def ModSh.const (S : Site) (K : Type*) [CommRing K]
    (L : Type*) [AddCommGroup L] [Module K L] :
    ModSh (RingSh.const S K) where
  stalk _ := L
  instModule _ := ‹Module K L›
  sheets := Sheets.const S L
  good_zero := Sheets.good_zero _ _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_smul := fun h h' ↦ Sheets.map₂_const S (fun (x : K) (y : L) ↦ x • y) h h'
namespace RingSh.Equiv
variable {M : RingSh S} {N : RingSh S} {P : RingSh S}
public def toHom (f : M.Equiv N) : M.Hom N where
  stalk p := (f p).toRingHom
  good := f.good
@[simp] lemma toHom_stalk (f : M.Equiv N) (p : S.pt) : f.toHom p = (f p).toRingHom := rfl
public def refl (M : RingSh S) : M.Equiv M where
  stalk _ := RingEquiv.refl _
  good _ _ h := h
@[simp] lemma refl_stalk (p : S.pt) : refl M p = RingEquiv.refl _ := rfl
public def trans (f : M.Equiv N) (g : N.Equiv P) : M.Equiv P where
  stalk p := (f p).trans (g p)
  good _ _ h := g.good (f.good h)
@[simp] lemma trans_stalk (f : M.Equiv N) (g : N.Equiv P) (p : S.pt) :
    f.trans g p = (f p).trans (g p) := rfl
public def symm (f : M.Equiv N) : N.Equiv M where
  stalk p := (f p).symm
  good _ _ h := f.good.reflect (fun p ↦ (f p).injective)
    (h.congr fun p _ ↦ ((f p).apply_symm_apply _).symm)
@[simp] lemma symm_stalk (f : M.Equiv N) (p : S.pt) : f.symm p = (f p).symm := rfl
@[simp] lemma symm_symm (f : M.Equiv N) : f.symm.symm = f := rfl
public noncomputable def ofBijective (f : M.Hom N) (h : ∀ p, Function.Bijective (f p)) :
    M.Equiv N where
  stalk p := RingEquiv.ofBijective (f p) (h p)
  good := f.good
public def «over» (f : M.Equiv N) (d : Sheets D) : M.Over d ≃+* N.Over d where
  __ := f.toHom.over d
  invFun := f.symm.toHom.over d
  left_inv _ := Sheets.Hom.ext (funext fun p ↦ funext fun _ ↦ (f p).symm_apply_apply _)
  right_inv _ := Sheets.Hom.ext (funext fun p ↦ funext fun _ ↦ (f p).apply_symm_apply _)
public abbrev sec (f : M.Equiv N) (U : S.Obj) : M.Sec U ≃+* N.Sec U :=
  f.over _
@[simp] lemma over_apply (f : M.Equiv N) (s : M.Over d) (p : S.pt) (x : D p) :
    f.over d s p x = f p (s p x) := rfl
@[simp] lemma over_symm_apply (f : M.Equiv N) (s : N.Over d) (p : S.pt) (x : D p) :
    (f.over d).symm s p x = (f p).symm (s p x) := rfl
end RingSh.Equiv
namespace ModSh.Equiv
variable {M : ModSh R} {N : ModSh R} {P : ModSh R}
public def toHom (f : M.Equiv N) : M.Hom N where
  stalk p := (f p).toLinearMap
  good := f.good
@[simp] lemma toHom_stalk (f : M.Equiv N) (p : S.pt) : f.toHom p = (f p).toLinearMap := rfl
public def refl (M : ModSh R) : M.Equiv M where
  stalk _ := LinearEquiv.refl _ _
  good _ _ h := h
@[simp] lemma refl_stalk (p : S.pt) : refl M p = LinearEquiv.refl _ _ := rfl
public def trans (f : M.Equiv N) (g : N.Equiv P) : M.Equiv P where
  stalk p := (f p).trans (g p)
  good _ _ h := g.good (f.good h)
@[simp] lemma trans_stalk (f : M.Equiv N) (g : N.Equiv P) (p : S.pt) :
    f.trans g p = (f p).trans (g p) := rfl
public def symm (f : M.Equiv N) : N.Equiv M where
  stalk p := (f p).symm
  good _ _ h := f.good.reflect (fun p ↦ (f p).injective)
    (h.congr fun p _ ↦ ((f p).apply_symm_apply _).symm)
@[simp] lemma symm_stalk (f : M.Equiv N) (p : S.pt) : f.symm p = (f p).symm := rfl
@[simp] lemma symm_symm (f : M.Equiv N) : f.symm.symm = f := rfl
public noncomputable def ofBijective (f : M.Hom N) (h : ∀ p, Function.Bijective (f p)) :
    M.Equiv N where
  stalk p := LinearEquiv.ofBijective (f p) (h p)
  good := f.good
public def «over» (f : M.Equiv N) (d : Sheets D) : M.Over d ≃ₗ[R.Over d] N.Over d where
  __ := f.toHom.over d
  invFun := f.symm.toHom.over d
  left_inv _ := Sheets.Hom.ext (funext fun p ↦ funext fun _ ↦ (f p).symm_apply_apply _)
  right_inv _ := Sheets.Hom.ext (funext fun p ↦ funext fun _ ↦ (f p).apply_symm_apply _)
public abbrev sec (f : M.Equiv N) (U : S.Obj) : M.Sec U ≃ₗ[R.Sec U] N.Sec U :=
  f.over _
@[simp] lemma over_apply (f : M.Equiv N) (s : M.Over d) (p : S.pt) (x : D p) :
    f.over d s p x = f p (s p x) := rfl
@[simp] lemma over_symm_apply (f : M.Equiv N) (s : N.Over d) (p : S.pt) (x : D p) :
    (f.over d).symm s p x = (f p).symm (s p x) := rfl
end ModSh.Equiv
end OAI.NumberTheory.Transcendence
end
end

namespace OAI.MT
public def M5 : Prop := ∀ {R : Type} [CommRing R] [ConnectedSpace (PrimeSpectrum R)] {M : (OAI.NumberTheory.Transcendence.EtSite (AlgebraicGeometry.Sp R)).pt → Type} {a : OAI.NumberTheory.Transcendence.Sheets M}, a.Lisse → ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra.Etale R B) (_ : Module.Finite R B) (m : ∀ x, M x ≃ OAI.NumberTheory.Transcendence.Sol x.rv B), a.Map (OAI.NumberTheory.Transcendence.EtSite.sol R B) (fun x => m x)
end OAI.MT
namespace OMA.R_RiemannZetaValues_irrational_odd_R3_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.MT.M5
def H2 : Prop := OAI.MT.M1 → OAI.MT.M2 → OAI.MT.M3 → OAI.MT.M4 → OAI.MT.M5 → ∀ (n : ℕ), 0 < n → ∃ x : ℝ, Irrational x ∧ riemannZeta (2 * (n : ℂ) + 1) = (x : ℂ)
theorem main : H1 → H2 → OMA.R_RiemannZetaValues_irrational_odd_R3_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hm1 hm2 hm3 hm4 => h2 hm1 hm2 hm3 hm4 h1
end OMA.R_RiemannZetaValues_irrational_odd_R3_H2_R1_H2_R1_H2_R1_H2_R1
