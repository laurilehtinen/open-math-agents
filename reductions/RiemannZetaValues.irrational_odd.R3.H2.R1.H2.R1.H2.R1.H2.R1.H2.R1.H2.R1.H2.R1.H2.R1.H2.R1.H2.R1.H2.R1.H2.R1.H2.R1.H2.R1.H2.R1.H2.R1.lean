import OMAReductions.R_RiemannZetaValues_irrational_odd_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Gauge.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
public class System (P : Type*) (K : outParam (Type*)) [outParam (Field K)] where
  abv : P → AbsoluteValue K ℝ
  IsArch : P → Prop
  nonarch (v : P) : ¬ IsArch v → IsNonarchimedean (abv v)
  mean : (P → ℝ) → ℝ
  light : (P → ℝ) → Prop
export System (abv IsArch mean)
variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
public abbrev Light (f : P → ℝ) : Prop := System.light f
public def arch (v : P) (c : ℝ) : ℝ := if IsArch v then c else 0
public class Laws (P : Type*) {K : outParam (Type*)} [outParam (Field K)] [outParam (System P K)] : Prop where
  light_arch (c : ℝ) : Light fun v : P => arch v c
  light_log (x : K) : Light fun v : P => log (abv v x)
  light_of_le {f g : P → ℝ} (hg : Light g)
    (h : ∀ v, |f v| ≤ |g v|) : Light f
  light_add {f g : P → ℝ} (hf : Light f) (hg : Light g) :
    Light fun v => f v + g v
  light_mul (c : ℝ) {f : P → ℝ} (hf : Light f) :
    Light fun v => c * f v
  mean_arch (c : ℝ) : mean (fun v : P => arch v c) = c
  product_formula (x : K) : mean (fun v : P => log (abv v x)) = 0
  mean_mono {f g : P → ℝ} (hf : Light f) (hg : Light g)
    (h : ∀ v, f v ≤ g v) : mean f ≤ mean g
  mean_add {f g : P → ℝ} (hf : Light f) (hg : Light g) :
    mean (fun v => f v + g v) = mean f + mean g
  mean_mul (c : ℝ) {f : P → ℝ} (hf : Light f) :
    mean (fun v => c * f v) = c * mean f
public structure IsSeminorm (v : P) (g : V → ℝ) : Prop where
  nonneg (x) : 0 ≤ g x
  add_le (x y) : g (x + y) ≤ g x + g y
  smul (a : K) (x) : g (a • x) = abv v a * g x
  nonarch : ¬ IsArch v → IsNonarchimedean g
public structure IsGauge (v : P) (g : V → ℝ) : Prop extends IsSeminorm v g where
  bound (f : V →ₗ[K] K) : ∃ C : ℝ, ∀ x, abv v (f x) ≤ C * g x
public structure Good (g : P → V → ℝ) : Prop where
  seminorm (v) : IsSeminorm v (g v)
  upper (x) : ∃ E, Light E ∧ ∀ v, g v x ≤ exp (E v)
  lower (f : V →ₗ[K] K) :
    ∃ E, Light E ∧ ∀ v x, abv v (f x) ≤ exp (E v) * g v x
public def height (g : P → V → ℝ) (x : V) : ℝ := mean fun v => log (g v x)
variable {ι : Type*}
public def frameCost [Fintype ι] [DecidableEq ι] (v : P) (g : V → ℝ)
    (b a : Basis ι K V) : ℝ :=
  (∑ i, log (g (a i))) - log (abv v (b.det a))
public def logDet [Fintype ι] [DecidableEq ι] (v : P) (g : V → ℝ)
    (b : Basis ι K V) : ℝ :=
  ⨅ a, frameCost v g b a
public def cost (g : P → V → ℝ) : ℝ :=
  if _ : FiniteDimensional K V then mean fun v => logDet v (g v) (Module.finBasis K V)
  else 0
public def sup (v : P) (x : ι → K) : ℝ := ⨆ i, abv v (x i)
public def test (v : P) (f : V →ₗ[K] (ι → K)) (x : V) : ℝ := sup v (f x)
public def quotient (g : V → ℝ) (p : V →ₗ[K] W) (y : W) : ℝ :=
  sInf (g '' {x | p x = y})
public def copies (g : V → ℝ) (x : ι → V) : ℝ := ⨆ i, g (x i)
public def tensor (v : P) (g : V → ℝ) (h : W → ℝ) (z : V ⊗[K] W) : ℝ :=
  sSup { a | ∃ r, IsSeminorm v r ∧ (∀ x y, r (x ⊗ₜ y) ≤ g x * h y) ∧ r z = a }
public def dual (v : P) (g : V → ℝ) (f : V →ₗ[K] K) : ℝ :=
  ⨆ x, abv v (f x) / g x
public def Detect (g : P → V → ℝ) (E : P → ℝ) : Prop :=
  ∀ S : Submodule K V, S ≠ ⊥ →
    ∃ f : V →ₗ[K] K, (∃ x ∈ S, f x ≠ 0) ∧
      ∀ v, ∀ x ∈ S, abv v (f x) ≤ exp (E v) * g v x
end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Gauge.Absolute ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
public instance : System (Emb K) K where
  abv := Emb.abv
  IsArch v := v.base = none
  nonarch := Emb.isNonarchimedean
  mean := Emb.mean K
  light := Emb.light
@[simp] theorem abv_emb (v : Emb K) : abv v = v.abv := rfl
@[simp] theorem isArch_emb (v : Emb K) : IsArch v ↔ v.base = none := Iff.rfl
@[simp] theorem arch_emb (v : Emb K) (c : ℝ) : arch v c = v.arch c := by
  simp [arch, Emb.arch]
theorem mean_emb (f : Emb K → ℝ) : mean f = Emb.mean K f := rfl
theorem light_emb (f : Emb K → ℝ) : Light f ↔ Emb.light f := Iff.rfl
end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Taylor.Lift ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Taylor
open PowerSeries
variable {R A S : Type*} [CommRing R] [CommRing A] [CommRing S] [Algebra R A]
private theorem mk_iff {f g : S⟦X⟧} :
    Ideal.Quotient.mk (.span {X}) f = Ideal.Quotient.mk (.span {X}) g ↔
    constantCoeff f = constantCoeff g := by
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton, X_dvd_iff,
    map_sub, sub_eq_zero]
section
variable [Algebra.FormallySmooth R A]
    (base : R →+* S⟦X⟧) (init : A →+* S)
    (h : ∀ r : R, constantCoeff (base r) = init (algebraMap R A r))
include h in
theorem exists_lift :
    ∃ f : A →+* S⟦X⟧,
    (∀ r, f (algebraMap R A r) = base r) ∧ ∀ a, constantCoeff (f a) = init a := by
  let := base.toAlgebra
  let I : Ideal S⟦X⟧ := .span {X}
  let q : A →ₐ[R] S⟦X⟧ ⧸ I :=
    { ((Ideal.Quotient.mk I).comp C).comp init with
        commutes' := by
          intro r
          apply mk_iff.mpr
          exact (constantCoeff_C _).trans (h r).symm }
  obtain ⟨f, hf⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete q
  exact ⟨f.toRingHom, f.commutes,
    fun a => (mk_iff.mp (AlgHom.congr_fun hf a)).trans (constantCoeff_C _)⟩
public def lift : A →+* S⟦X⟧ :=
  (exists_lift base init h).choose
@[simp] theorem lift_algebraMap (r : R) : lift base init h (algebraMap R A r) = base r :=
  (exists_lift base init h).choose_spec.1 r
@[simp] theorem constantCoeff_lift (a : A) : constantCoeff (lift base init h a) = init a :=
  (exists_lift base init h).choose_spec.2 a
end
variable (R) in
theorem ext [Algebra.FormallyUnramified R A] {f g : A →+* S⟦X⟧}
    (h : ∀ r : R, f (algebraMap R A r) = g (algebraMap R A r))
    (h0 : ∀ a, constantCoeff (f a) = constantCoeff (g a)) : f = g := by
  let := (g.comp (algebraMap R A)).toAlgebra
  let f' : A →ₐ[R] S⟦X⟧ := { f with commutes' := h }
  let g' : A →ₐ[R] S⟦X⟧ := { g with commutes' := fun _ => rfl }
  suffices f' = g' from congrArg AlgHom.toRingHom this
  let I : Ideal S⟦X⟧ := .span {X}
  apply Algebra.FormallyUnramified.ext_of_iInf I _ (fun a => mk_iff.mpr (h0 a))
  simpa using (inferInstance : IsHausdorff I S⟦X⟧).iInf_pow_smul
end OAI.NumberTheory.Transcendence.Curves.Taylor
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Taylor.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open scoped Polynomial
open PowerSeries
variable {k : Type} [Field k] {L : Line k} (A : Cover L)
variable {M : Type*} [CommRing M] {ι : k →+* M}
theorem etale_poly : Algebra.Etale k[X] A := by
  have := Algebra.Etale.of_isLocalizationAway (A := L.R) L.d
  exact Algebra.Etale.comp _ L.R _
local instance _mtInst_58 : ∀ {k : Type} [inst : Field.{0} k] {L : OAI.NumberTheory.Transcendence.Curves.Line k} (A : OAI.NumberTheory.Transcendence.Curves.Cover L), Algebra.Etale.{0, 0} (Polynomial.{0} k) A.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.Cover.etale_poly
section Taylor
variable (p : A.Pt ι)
private theorem taylor_exists :
    ∃ g : A.Pt (C.comp ι),
      (∀ f : k[X], g (algebraMap _ _ f) =
        (Polynomial.taylor (A.z p) (f.map ι) : M⟦X⟧)) ∧
      ∀ x, constantCoeff (g x) = p x := by
  let base := Polynomial.coeToPowerSeries.ringHom.comp
    ((Polynomial.taylorAlgHom (A.z p)).toRingHom.comp (Polynomial.mapRingHom ι))
  have hb (f : k[X]) : base f = Polynomial.taylor (A.z p) (f.map ι) := rfl
  have hc (f : k[X]) : constantCoeff (base f) = p.toRingHom (algebraMap _ _ f) := by
    rw [hb, ← coeff_zero_eq_constantCoeff, Polynomial.coeff_coe,
        Polynomial.taylor_coeff_zero, Polynomial.eval_map,
        IsScalarTower.algebraMap_apply _ L.R]
    exact (L.sol_poly (A.res p) f).symm
  obtain ⟨g, hg, hg0⟩ := Taylor.exists_lift _ _ hc
  have hm (c : k) : g (algebraMap k A c) = (C.comp ι) c := by
    rw [IsScalarTower.algebraMap_apply k k[X], hg, hb]
    simp
  exact ⟨⟨g, hm⟩, hg, hg0⟩
public def taylor : A.Pt (C.comp ι) := (taylor_exists A p).choose
theorem taylor_poly (f : k[X]) :
    A.taylor p (algebraMap _ _ f) = Polynomial.taylor (A.z p) (f.map ι) :=
  (taylor_exists A p).choose_spec.1 f
@[simp] theorem constantCoeff_taylor (x : A) :
    constantCoeff (A.taylor p x) = p x :=
  (taylor_exists A p).choose_spec.2 x
theorem coeff_zero_taylor (x : A) :
    coeff 0 (A.taylor p x) = p x := by simp
@[simp] theorem taylor_t : A.taylor p A.t = C (A.z p) + X := by
  rw [A.t_eq, taylor_poly, add_comm]
  simp
theorem taylor_algebraMap (c : k) :
    A.taylor p (algebraMap k A c) = C (ι c) :=
  Sol.commutes _ _
theorem taylor_smul (c : k) (x : A) :
    A.taylor p (c • x) = ι c • A.taylor p x := by
  rw [Algebra.smul_def, map_mul, taylor_algebraMap, smul_eq_C_mul]
theorem taylor_eq (f : A →+* M⟦X⟧)
    (hk : ∀ c : k, f (algebraMap k A c) = C (ι c))
    (ht : f A.t = C (A.z p) + X)
    (h0 : ∀ x, constantCoeff (f x) = p x)
    (x : A) : A.taylor p x = f x := by
  suffices (A.taylor p).toRingHom = f from DFunLike.congr_fun this x
  apply Taylor.ext k[X] _ (fun x => (constantCoeff_taylor ..).trans (h0 x).symm)
  suffices (A.taylor p).toRingHom.comp (algebraMap k[X] A) =
      f.comp (algebraMap k[X] A) from DFunLike.congr_fun this
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply, hk]
    exact taylor_algebraMap ..
  · simp only [RingHom.comp_apply, ← t_eq, ht, Sol.coe_toRingHom, taylor_t]
@[simp] theorem taylor_map {N : Type*} [CommRing N] (σ : M →+* N) (x : A) :
    A.taylor (p.map σ) x = PowerSeries.map σ (A.taylor p x) := by
  apply taylor_eq _ _ ((PowerSeries.map σ).comp (A.taylor p).toRingHom) _ _ _ x <;>
    simp [z]
  intro y
  rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_taylor]
@[simp] theorem taylor_ofEq {ι' : k →+* M} (e : ι = ι') (x : A) :
    A.taylor (p.ofEq e) x = A.taylor p x := by
  subst e; rfl
variable {A}
@[simp] theorem taylor_pull {B : Cover L} (f : A →ₐ[L.R] B) (q : B.Pt ι) (x : A) :
    A.taylor (pull f q) x = B.taylor q (f x) := by
  apply taylor_eq _ _ ((B.taylor q).toRingHom.comp f.toRingHom) _ _ _ x
  · intro c
    rw [RingHom.comp_apply,
        show f.toRingHom (algebraMap _ _ c) = _ from (f.restrictScalars k).commutes c]
    exact taylor_algebraMap ..
  · rw [RingHom.comp_apply,
        show f.toRingHom A.t = B.t from f.commutes _, z_pull]
    exact taylor_t ..
  · simp
end Taylor
section Hasse
public def τ : A.Pt (C.comp (algebraMap k A)) :=
  A.taylor ⟨RingHom.id A, fun _ => rfl⟩
@[simp] theorem τ_t : A.τ A.t = C A.t + X := taylor_t _ _
theorem τ_poly (f : k[X]) :
    A.τ (algebraMap _ _ f) = Polynomial.taylor A.t (f.map (algebraMap _ _)) :=
  taylor_poly _ _ _
@[simp] theorem constantCoeff_τ (x : A) : constantCoeff (A.τ x) = x :=
  constantCoeff_taylor _ _ _
theorem taylor_eq_map_τ (p : A.Pt ι) (x : A) :
    A.taylor p x = PowerSeries.map p.toRingHom (A.τ x) := by
  let gen : A.Pt (algebraMap k A) := ⟨RingHom.id _, fun _ => rfl⟩
  have e : p.toRingHom.comp (algebraMap k A) = ι := RingHom.ext p.commutes
  calc
    _ = A.taylor ((gen.map p.toRingHom).ofEq e) x := rfl
    _ = _ := (taylor_ofEq ..).trans (taylor_map ..)
public def hasse (n : ℕ) : A →ₗ[k] A where
  toFun x := coeff n (A.τ x)
  map_add' _ _ := by simp
  map_smul' c x := by
    simp [Algebra.smul_def]
theorem coeff_τ (n : ℕ) (x : A) : coeff n (A.τ x) = A.hasse n x := by rfl
theorem coeff_taylor (n : ℕ) (p : A.Pt ι) (x : A) :
    coeff n (A.taylor p x) = p (A.hasse n x) := by
  rw [taylor_eq_map_τ, coeff_map]; rfl
@[simp] theorem hasse_zero (x : A) : A.hasse 0 x = x := by
  rw [← coeff_τ, coeff_zero_eq_constantCoeff, constantCoeff_τ]
theorem hasse_mul (n : ℕ) (x y : A) :
    A.hasse n (x * y) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, A.hasse ij.1 x * A.hasse ij.2 y := by
  simp only [← coeff_τ, map_mul, coeff_mul]
theorem aeval_t (f : k[X]) : Polynomial.aeval A.t f = algebraMap _ _ f := by
  have : Polynomial.aeval A.t = IsScalarTower.toAlgHom k k[X] A :=
    Polynomial.algHom_ext (by simp [A.t_eq])
  rw [this]; rfl
theorem hasse_poly (n : ℕ) (f : k[X]) :
    A.hasse n (algebraMap _ _ f) = algebraMap _ _ (Polynomial.hasseDeriv n f) := by
  have e : Polynomial.hasseDeriv n (f.map (algebraMap k A)) =
      (Polynomial.hasseDeriv n f).map (algebraMap k A) := by
    ext i
    simp [Polynomial.hasseDeriv_coeff]
  rw [← coeff_τ, τ_poly, Polynomial.coeff_coe, Polynomial.taylor_coeff, e,
      Polynomial.eval_map, ← Polynomial.aeval_def, aeval_t]
theorem hasse_naturality {k' : Type} [Field k'] {L' : Line k'} (B : Cover L')
    (σ : k →+* k') (f : A →+* B)
    (hk : ∀ c, f (algebraMap k A c) = algebraMap k' B (σ c)) (ht : f A.t = B.t)
    (n : ℕ) (x : A) : B.hasse n (f x) = f (A.hasse n x) := by
  let p : A.Pt ((algebraMap k' B).comp σ) := ⟨f, hk⟩
  have : A.taylor p x = B.τ (f x) := by
    apply taylor_eq _ _ (B.τ.toRingHom.comp f) _ _ _ x
    · simp [hk]
    · simp [z, p, ht]
    · simp [p]
  rw [← coeff_τ, ← this, coeff_taylor]; rfl
theorem hasse_hom {B : Cover L} (f : A →ₐ[L.R] B) (n : ℕ) (x : A) :
    B.hasse n (f x) = f (A.hasse n x) :=
  hasse_naturality _ _ (.id k) f.toRingHom (f.restrictScalars k).commutes (f.commutes _) _ _
end Hasse
section Derivation
public def δ : Derivation k A A :=
  Derivation.mk' (A.hasse 1) fun x y => by
    rw [← coeff_τ, map_mul, coeff_one_mul, constantCoeff_τ, constantCoeff_τ,
        coeff_τ, coeff_τ, smul_eq_mul, smul_eq_mul, add_comm]
    exact congrArg₂ _ (mul_comm ..) (mul_comm ..)
theorem hasse_one (x : A) : A.hasse 1 x = A.δ x := by rfl
theorem δ_poly (f : k[X]) :
    A.δ (algebraMap _ _ f) = algebraMap _ _ (Polynomial.derivative f) := by
  rw [← hasse_one, hasse_poly, Polynomial.hasseDeriv_one]
@[simp] theorem δ_t : A.δ A.t = 1 := by
  rw [A.t_eq, δ_poly, Polynomial.derivative_X, map_one]
theorem δ_hom {B : Cover L} (f : A →ₐ[L.R] B) (x : A) : B.δ (f x) = f (A.δ x) :=
  hasse_hom _ _ _ _
open KaehlerDifferential
variable {N : Type*} [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
omit [IsScalarTower k A N] in
private theorem derivation_zero (d : Derivation k A N) (ht : d A.t = 0)
    (x : A) : d x = 0 := by
  let := Module.compHom N (algebraMap k[X] A)
  let : IsScalarTower k[X] A N := .of_algebraMap_smul fun _ _ => rfl
  let d' : Derivation k[X] A N := {
    toFun := d
    map_add' := map_add d
    map_smul' := by
      intro f a
      have : d (algebraMap k[X] A f) = 0 := by
        rw [← aeval_t, Derivation.map_aeval, ht, smul_zero]
      rw [Algebra.smul_def, d.leibniz, this, smul_zero, add_zero]
      rfl
    leibniz' := d.leibniz
    map_one_eq_zero' := d.map_one_eq_zero }
  change d' x = 0
  rw [← Derivation.liftKaehlerDifferential_comp_D]
  rw [Subsingleton.elim (D _ _ x) 0, map_zero]
theorem derivation_apply (d : Derivation k A N) (x : A) :
    d x = A.δ x • d A.t := by
  let d' := (LinearMap.toSpanSingleton A N (d A.t)).compDer A.δ
  have ht : (d - d') A.t = 0 := by
    change d A.t - A.δ A.t • d A.t = 0
    rw [δ_t, one_smul, sub_self]
  exact sub_eq_zero.mp (derivation_zero A _ ht x)
public def ω : A ≃ₗ[A] Ω[A⁄k] := by
  refine LinearEquiv.ofLinearMap (LinearMap.toSpanSingleton A _ (D k A A.t))
    A.δ.liftKaehlerDifferential ?_ ?_
  · ext x
    change A.δ.liftKaehlerDifferential (D k A x) • D k A A.t = _
    rw [Derivation.liftKaehlerDifferential_comp_D]
    exact (derivation_apply A (D k A) x).symm
  · apply LinearMap.ext
    intro x
    change A.δ.liftKaehlerDifferential (x • D k A A.t) = x
    rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, δ_t, smul_eq_mul, mul_one]
theorem ω_apply (x : A) : A.ω x = x • D k A A.t := by rfl
@[simp] theorem ω_δ (x : A) : A.ω (A.δ x) = D k A x := by
  rw [ω_apply]; exact (derivation_apply ..).symm
@[simp] theorem ω_symm_D (x : A) : A.ω.symm (D k A x) = A.δ x := by
  rw [← ω_δ, LinearEquiv.symm_apply_apply]
end Derivation
theorem derivation_at (p : A.Pt ι) (d : A → M)
    (hadd : ∀ x y, d (x + y) = d x + d y)
    (hmul : ∀ x y, d (x * y) = p x * d y + p y * d x)
    (hk : ∀ c : k, d (algebraMap k A c) = 0)
    (x : A) : d x = p (A.δ x) * d A.t := by
  let := ι.toAlgebra
  let := p.toRingHom.toAlgebra
  let : IsScalarTower k A M := .of_algebraMap_eq fun c => (p.commutes c).symm
  let d' : Derivation k A M := {
    toFun := d
    map_add' := hadd
    map_smul' := by
      intro c y
      rw [Algebra.smul_def, hmul, hk, mul_zero, add_zero, Sol.commutes]
      rfl
    leibniz' := hmul
    map_one_eq_zero' := by simpa using hk 1 }
  exact derivation_apply A d' x
theorem derivative_taylor (p : A.Pt ι) (x : A) :
    PowerSeries.derivative M (A.taylor p x) = A.taylor p (A.δ x) := by
  let d (a : A) := PowerSeries.derivative M (A.taylor p a)
  have := derivation_at A (A.taylor p) d
    (by simp [d]) (by simp [d]) (by simp [d]) x
  simpa [d] using this
theorem derivative_τ (x : A) : PowerSeries.derivative A (A.τ x) = A.τ (A.δ x) :=
  derivative_taylor ..
theorem hasse_δ (n : ℕ) (x : A) :
    A.hasse n (A.δ x) = A.hasse (n+1) x * (n+1 : A) := by
  rw [← coeff_τ, ← derivative_τ, coeff_derivative, coeff_τ]
theorem iterate_δ (n : ℕ) (x : A) :
    (A.δ : A → A)^[n] x = (n.factorial : A) * A.hasse n x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, hasse_δ, Nat.factorial_succ]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ac_rfl
section Jets
variable (a : k) (l : ℕ)
public def jets : A →ₗ[k] (A.Fiber (.id k) a × Fin l → k) where
  toFun x i := coeff (i.2 : ℕ) (A.taylor i.1.1 x)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp [taylor_smul]
theorem jets_apply (x : A) (i) :
    A.jets a l x i = coeff (i.2 : ℕ) (A.taylor i.1.1 x) := rfl
theorem jets_zero_iff (x : A) :
    A.jets a l x = 0 ↔
      ∀ (p : A.Fiber (.id k) a) (n : ℕ), n < l → coeff n (A.taylor p.1 x) = 0 := by
  constructor
  · intro h p n hn
    exact congrFun h (p, ⟨n, hn⟩)
  · intro h
    ext i
    exact h _ _ i.2.2
theorem fiber_taylor_poly (p : A.Fiber (.id k) a) (f : k[X]) :
    A.taylor p.1 (algebraMap _ _ f) = Polynomial.taylor a f := by
  rw [taylor_poly, Polynomial.map_id, p.2]
theorem fiber_taylor_sub (p : A.Fiber (.id k) a) :
    A.taylor p.1 (A.t - algebraMap k A a) = X := by
  rw [map_sub, taylor_t, taylor_algebraMap, p.2, RingHom.id_apply, add_sub_cancel_left]
theorem jets_shift (x : A) (m : ℕ) (i) :
    A.jets a l ((A.t - algebraMap k A a)^m * x) i =
      if m ≤ i.2 then
        A.jets a l x (i.1, ⟨i.2 - m, lt_of_le_of_lt (Nat.sub_le ..) i.2.2⟩)
      else 0 := by
  simp only [jets_apply, map_mul, map_pow, fiber_taylor_sub, coeff_X_pow_mul']
end Jets
end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Cover.FrameDefs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Polynomial Module
variable {k : Type} [Field k]
namespace Line
variable (L : Line k)
public abbrev emb : k[X] →ₐ[k] L.R := IsScalarTower.toAlgHom _ _ _
public def Bdd (n : ℤ) : Submodule k L.R :=
  (degreeLT k (n+1).toNat).map L.emb.toLinearMap
theorem mem_Bdd {n : ℤ} {a : L.R} :
    a ∈ L.Bdd n ↔
      ∃ p : k[X], (p ≠ 0 → (p.natDegree : ℤ) ≤ n) ∧ algebraMap k[X] L.R p = a := by
  apply exists_congr
  intro p
  apply and_congr_left'
  by_cases hp : p = 0
  · simp [hp]
  rw [SetLike.mem_coe, mem_degreeLT, degree_eq_natDegree hp, Nat.cast_lt, imp_iff_right hp]
  omega
@[simp] theorem algebraMap_mem_Bdd {n : ℤ} {p : k[X]} :
    algebraMap k[X] L.R p ∈ L.Bdd n ↔ (p ≠ 0 → (p.natDegree : ℤ) ≤ n) := by
  simp [L.mem_Bdd, L.injective.eq_iff]
theorem Bdd_mono : Monotone L.Bdd := fun _ _ h _ ha => by
  obtain ⟨p, hp, rfl⟩ := L.mem_Bdd.mp ha
  exact L.algebraMap_mem_Bdd.mpr fun e => (hp e).trans h
theorem Bdd_neg {n : ℤ} (hn : n < 0) : L.Bdd n = ⊥ := by
  refine le_bot_iff.mp fun a ha => ?_
  obtain ⟨p, hp, rfl⟩ := L.mem_Bdd.mp ha
  have : p = 0 := by_contra fun h => by specialize hp h; omega
  simp [this]
theorem mul_mem_Bdd {m n : ℤ} {a b : L.R} (ha : a ∈ L.Bdd m) (hb : b ∈ L.Bdd n) :
    a * b ∈ L.Bdd (m+n) := by
  obtain ⟨p, hp, rfl⟩ := L.mem_Bdd.mp ha
  obtain ⟨q, hq, rfl⟩ := L.mem_Bdd.mp hb
  rw [← map_mul, L.algebraMap_mem_Bdd]
  intro h
  specialize hp (left_ne_zero_of_mul h)
  specialize hq (right_ne_zero_of_mul h)
  have := natDegree_mul_le (p := p) (q := q)
  omega
theorem exists_poly :
    ∃ g, g ∘ₗ L.emb.toLinearMap = LinearMap.id :=
  L.emb.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr L.injective)
public def poly : L.R →ₗ[k] k[X] := L.exists_poly.choose
@[simp] theorem poly_algebraMap (p : k[X]) :
    L.poly (algebraMap k[X] L.R p) = p :=
  DFunLike.congr_fun L.exists_poly.choose_spec p
theorem mem_Bdd_poly {n : ℤ} {a : L.R} :
    a ∈ L.Bdd n ↔ algebraMap k[X] L.R (L.poly a) = a ∧ L.poly a ∈ degreeLT k (n+1).toNat := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    rw [show L.emb.toLinearMap p = algebraMap k[X] L.R p from rfl, L.poly_algebraMap]
    exact ⟨rfl,hp⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨_,h₂,h₁⟩
theorem algebraMap_poly {n : ℤ} {a : L.R} (h : a ∈ L.Bdd n) :
    algebraMap k[X] L.R (L.poly a) = a := (L.mem_Bdd_poly.mp h).1
theorem poly_degree {n : ℤ} {a : L.R} (h : a ∈ L.Bdd n) (ha : L.poly a ≠ 0) :
    ((L.poly a).natDegree : ℤ) ≤ n :=
  L.algebraMap_mem_Bdd.mp (by rw [L.algebraMap_poly h]; exact h) ha
end Line
namespace Cover
variable {L : Line k} (A : Cover L)
public def reg : Subalgebra k[X] A := integralClosure k[X] A
theorem mem_reg {a : A} : a ∈ A.reg ↔ IsIntegral k[X] a := Iff.rfl
open HahnSeries
open scoped LaurentSeries
public def W (n : ℤ) : Submodule k A where
  carrier := {a | a ∈ A.reg ∧ ∀ (K : Type) [Field K] (ι : k →+* K) (e : ℕ+)
    (p : A.Pt ((HahnSeries.C : K →+* K⸨X⸩).comp ι)),
    A.z p = single (-(e : ℤ)) 1 → ((-n * e : ℤ) : WithTop ℤ) ≤ (p a).orderTop}
  zero_mem' := ⟨A.reg.zero_mem, by intros; rw [map_zero, orderTop_zero]; exact le_top⟩
  add_mem' := fun ha hb => ⟨A.reg.add_mem ha.1 hb.1, fun K _ ι e p hp => by
    rw [map_add]
    exact le_trans (le_min (ha.2 K ι e p hp) (hb.2 K ι e p hp)) min_orderTop_le_orderTop_add⟩
  smul_mem' := fun c _ ha =>
    ⟨(A.reg.restrictScalars k).smul_mem ha.1 c, fun K _ ι e p hp => by
      rw [Sol.map_smul, orderTop_mul]
      exact (ha.2 K ι e p hp).trans (le_add_of_nonneg_left orderTop_single_le)⟩
theorem W_mono : Monotone A.W := fun _ _ h _ ha =>
  ⟨ha.1, fun K _ ι e p hp => le_trans (WithTop.coe_le_coe.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg h) (by positivity))) (ha.2 K ι e p hp)⟩
variable {A} {m n : ℤ} {a b : A}
theorem mem_reg_of_mem_W (ha : a ∈ A.W n) : a ∈ A.reg := ha.1
theorem mul_mem_W (ha : a ∈ A.W m) (hb : b ∈ A.W n) : a*b ∈ A.W (m+n) :=
  ⟨A.reg.mul_mem ha.1 hb.1, fun K _ ι e p hp => by
    rw [map_mul, orderTop_mul, neg_add, add_mul, WithTop.coe_add]
    exact add_le_add (ha.2 K ι e p hp) (hb.2 K ι e p hp)⟩
variable (A)
theorem one_mem_W : (1 : A) ∈ A.W 0 :=
  ⟨A.reg.one_mem, by intros; simp⟩
theorem t_mem_W : A.t ∈ A.W 1 :=
  ⟨by rw [t_eq]; exact A.reg.algebraMap_mem _, fun K _ ι e p hp => by
    rw [← z, hp, orderTop_single one_ne_zero]
    simp⟩
theorem t_pow_mem_W (i : ℕ) : A.t^i ∈ A.W i := by
  induction i with
  | zero => simpa using A.one_mem_W
  | succ i ih => simpa [pow_succ] using mul_mem_W ih A.t_mem_W
theorem polynomial_mem_W {f : k[X]} (h : f ≠ 0 → (f.natDegree : ℤ) ≤ n) :
    algebraMap k[X] A f ∈ A.W n := by
  by_cases hf : f = 0
  · simp [hf]
  specialize h hf
  rw [f.as_sum_range_C_mul_X_pow, map_sum]
  refine (A.W n).sum_mem fun i hi => ?_
  rw [map_mul, map_pow, ← A.t_eq, ← Polynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]
  exact (A.W n).smul_mem _ (A.W_mono
    (show (i : ℤ) ≤ n by rw [Finset.mem_range] at hi; omega) (A.t_pow_mem_W i))
theorem algebraMap_mem_W {r : L.R} (hr : r ∈ L.Bdd n) :
    algebraMap L.R A r ∈ A.W n := by
  obtain ⟨f,h,rfl⟩ := L.mem_Bdd.mp hr
  rw [← IsScalarTower.algebraMap_apply]
  exact A.polynomial_mem_W h
variable {A}
theorem smul_mem_W {r : L.R} (hr : r ∈ L.Bdd m) (ha : a ∈ A.W n) :
    r • a ∈ A.W (m+n) := by
  rw [Algebra.smul_def]
  exact mul_mem_W (A.algebraMap_mem_W hr) ha
theorem map_mem_reg {B : Cover L} (f : A →ₐ[L.R] B) (ha : a ∈ A.reg) :
    f a ∈ B.reg := IsIntegral.map f ha
theorem map_mem_W {B : Cover L} (f : A →ₐ[L.R] B) (ha : a ∈ A.W n) :
    f a ∈ B.W n :=
  ⟨map_mem_reg f ha.1, fun K _ ι e p hp =>
    ha.2 K ι e (pull f p) (by simpa only [z_pull])⟩
variable (A)
public structure Frame (ι : Type) extends Basis ι L.R A where
  wt : ι → ℕ
  mem_reg_iff {a : A} :
    a ∈ A.reg ↔ ∀ i, ∃ p : k[X], algebraMap k[X] L.R p = toBasis.repr a i
  mem_W_iff {a : A} {n : ℤ} :
    a ∈ A.W n ↔ ∀ i, toBasis.repr a i ∈ L.Bdd (n - wt i)
namespace Frame
variable {A} {ι : Type} (F : A.Frame ι)
public instance : CoeFun (A.Frame ι) (fun _ => ι → A) := ⟨fun F => F.toBasis⟩
@[simp] theorem coe_toBasis : ⇑F.toBasis = F := rfl
@[simp] theorem repr_self (i : ι) : F.repr (F i) = Finsupp.single i 1 := F.toBasis.repr_self _
theorem mem_W (i : ι) : F i ∈ A.W (F.wt i) := by
  refine F.mem_W_iff.mpr fun j => ?_
  by_cases hij : i = j
  · simp [hij, L.mem_Bdd]
    exact ⟨1, by simp⟩
  · simp [hij]
theorem mem_reg (i : ι) : F i ∈ A.reg := (F.mem_W i).1
public def coordPoly (i : ι) : A →ₗ[k] k[X] :=
  L.poly ∘ₗ (F.coord i).restrictScalars k
theorem algebraMap_coordPoly (ha : a ∈ A.reg) (i : ι) :
    algebraMap k[X] L.R (F.coordPoly i a) = F.repr a i := by
  obtain ⟨p,h⟩ := F.mem_reg_iff.mp ha i
  change algebraMap k[X] L.R (L.poly (F.repr a i)) = _
  rw [← h, L.poly_algebraMap]
theorem coordPoly_mem (ha : a ∈ A.W n) (i : ι) :
    F.coordPoly i a ∈ degreeLT k (n - F.wt i + 1).toNat :=
  (L.mem_Bdd_poly.mp (F.mem_W_iff.mp ha i)).2
include F in
theorem W_neg (hn : n < 0) : A.W n = ⊥ := by
  refine le_bot_iff.mp fun a ha => ?_
  change a = 0
  apply F.repr.injective
  ext i
  rw [map_zero, Finsupp.zero_apply]
  have := F.mem_W_iff.mp ha i
  rwa [L.Bdd_neg (by omega), Submodule.mem_bot] at this
theorem sum_coordPoly [Fintype ι] (ha : a ∈ A.reg) :
    ∑ i, F.coordPoly i a • F i = a := by
  simp_rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, F.algebraMap_coordPoly ha]
  exact F.toBasis.sum_repr _
theorem coordPoly_smul_self [DecidableEq ι] (p : k[X]) (i j : ι) :
    F.coordPoly i (p • F j) = if j = i then p else 0 := by
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R]
  change L.poly (F.repr _ i) = _
  simp only [map_smul, repr_self, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
  split <;> simp
namespace BuildBasis
section
open scoped Classical
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [Finite ι] (b : ι → M) (c : M →ₗ[R] (ι → R))
  (hc : Function.Injective c) (h : ∀ i, c (b i) = Pi.single i 1)
include hc h
public def basis : Basis ι R M :=
  Basis.ofEquivFun <| .ofBijective c ⟨hc, by
    let := Fintype.ofFinite ι
    intro v
    refine ⟨∑ i, v i • b i, ?_⟩
    simp only [map_sum, map_smul, h]
    ext j
    simp [Finset.sum_apply, Pi.single_apply]⟩
theorem basis_repr (x : M) (i : ι) : (basis b c hc h).repr x i = c x i := by
  rw [← Basis.equivFun_apply, basis, Basis.equivFun_ofEquivFun]
  rfl
theorem basis_apply (i : ι) : basis b c hc h i = b i := by
  apply (basis b c hc h).repr.injective
  ext j
  rw [Basis.repr_self, Finsupp.single_apply, basis_repr, h, Pi.single_apply]
  rw [eq_comm (a := i)]
end
end BuildBasis
include F in theorem finiteIndex : Finite ι := Module.Finite.finite_basis F.toBasis
theorem coordPoly_injective {a b : A} (ha : a ∈ A.reg) (hb : b ∈ A.reg)
    (h : ∀ i, F.coordPoly i a = F.coordPoly i b) : a = b := by
  let := F.finiteIndex
  let := Fintype.ofFinite ι
  rw [← F.sum_coordPoly ha, ← F.sum_coordPoly hb]
  simp_rw [h]
public def regCoord : A.reg →ₗ[k[X]] (ι → k[X]) where
  toFun x i := F.coordPoly i x
  map_add' x y := funext fun i => map_add (F.coordPoly i) x.val y.val
  map_smul' p x := by
    ext i : 1
    change F.coordPoly i (p • (x:A)) = p * F.coordPoly i x
    apply L.injective
    rw [map_mul, F.algebraMap_coordPoly x.2, F.algebraMap_coordPoly (A.reg.smul_mem x.2 p)]
    rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R p (x:A), map_smul]
    rfl
public def regBasis : Basis ι k[X] A.reg :=
  letI := F.finiteIndex
  BuildBasis.basis (fun i => ⟨F i, F.mem_reg i⟩) F.regCoord
    (fun x y h => Subtype.ext <| F.coordPoly_injective x.2 y.2 (congrFun h))
    (by
      classical
      intro i
      funext j
      change F.coordPoly j (F i) = _
      simpa [Pi.single_apply, eq_comm] using F.coordPoly_smul_self 1 j i)
@[simp] theorem regBasis_apply (i : ι) : (F.regBasis i : A) = F i := by
  let := F.finiteIndex
  erw [regBasis, BuildBasis.basis_apply]
theorem regBasis_repr (x : A.reg) (i : ι) :
    F.regBasis.repr x i = F.coordPoly i x := by
  let := F.finiteIndex
  erw [regBasis, BuildBasis.basis_repr]
variable (n)
public abbrev WIdx := Σ i : ι, Fin (n - F.wt i + 1).toNat
public def WVec (s : F.WIdx n) : A.W n :=
  ⟨A.t ^ (s.2 : ℕ) * F s.1, by
    have h := s.2.isLt
    exact A.W_mono (show (s.2.val : ℤ) + F.wt s.1 ≤ n by omega)
      (mul_mem_W (A.t_pow_mem_W _) (F.mem_W _))⟩
public def WCoord : A.W n →ₗ[k] (F.WIdx n → k) :=
  LinearMap.pi fun s =>
    (Polynomial.lcoeff k s.2 ∘ₗ F.coordPoly s.1) ∘ₗ (A.W n).subtype
theorem WCoord_injective : Function.Injective (F.WCoord n) := by
  intro a b h
  refine Subtype.ext (F.coordPoly_injective a.property.1 b.property.1 fun i => ?_)
  ext j
  by_cases hj : j < (n - F.wt i + 1).toNat
  · exact congrFun h ⟨i,j,hj⟩
  have hzero (a : A.W n) : (F.coordPoly i a).coeff j = 0 :=
    coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (mem_degreeLT.mp (F.coordPoly_mem a.2 i))
      (Nat.cast_le.mpr (not_lt.mp hj)))
  rw [hzero, hzero]
open scoped Classical in
theorem WCoord_WVec (s : F.WIdx n) :
    F.WCoord n (F.WVec n s) = Pi.single s 1 := by
  rcases s with ⟨i,j⟩
  funext ⟨i',j'⟩
  change (F.coordPoly i' (A.t ^ (j : ℕ) * F i)).coeff j' = _
  rw [A.t_eq, ← map_pow, ← Algebra.smul_def, F.coordPoly_smul_self]
  by_cases h : i = i'
  · subst i'
    simp [coeff_X_pow, Pi.single_apply, Fin.ext_iff]
  · simp [h, Ne.symm h]
public def WBasis : Basis (F.WIdx n) k (A.W n) :=
  letI := F.finiteIndex
  BuildBasis.basis (F.WVec n) _ (F.WCoord_injective n) fun s => by
    rw [F.WCoord_WVec]
    funext i
    simp only [Pi.single_apply]
    congr
@[simp] theorem WBasis_apply (s : F.WIdx n) :
    (F.WBasis n s : A) = A.t ^ (s.2 : ℕ) * F s.1 := by
  let := F.finiteIndex
  rw [WBasis, BuildBasis.basis_apply]
  rfl
theorem WBasis_repr (a : A.W n) (s : F.WIdx n) :
    (F.WBasis n).repr a s = (F.coordPoly s.1 a).coeff s.2 := by
  let := F.finiteIndex
  rw [WBasis, BuildBasis.basis_repr]
  rfl
include F in theorem finite_W : Module.Finite k (A.W n) :=
  letI := F.finiteIndex
  Module.Finite.of_basis (F.WBasis n)
theorem finrank_W [Fintype ι] :
    finrank k (A.W n) = ∑ i, (n - F.wt i + 1).toNat := by
  rw [finrank_eq_card_basis (F.WBasis n)]
  simp [WIdx]
variable {κ : Type}
public def reindex (e : ι ≃ κ) : A.Frame κ where
  toBasis := F.toBasis.reindex e
  wt i := F.wt (e.symm i)
  mem_reg_iff := by
    intro a
    rw [F.mem_reg_iff, ← e.forall_congr_right]
    simp
  mem_W_iff := by
    intro a n
    rw [F.mem_W_iff, ← e.forall_congr_right]
    simp
@[simp] theorem reindex_toBasis (e : ι ≃ κ) :
    (F.reindex e).toBasis = F.toBasis.reindex e := rfl
@[simp] theorem reindex_apply (e : ι ≃ κ) (j : κ) : F.reindex e j = F (e.symm j) :=
  F.toBasis.reindex_apply e j
@[simp] theorem reindex_wt (e : ι ≃ κ) (j : κ) :
    (F.reindex e).wt j = F.wt (e.symm j) := rfl
variable {n}
include F in
theorem mul_mem_W_iff {p : k[X]} (hp : p ≠ 0) (ha : a ∈ A.reg) :
    algebraMap k[X] A p * a ∈ A.W n ↔ a ∈ A.W (n - p.natDegree) := by
  rw [F.mem_W_iff, F.mem_W_iff]
  apply forall_congr'
  intro i
  obtain ⟨f,hf⟩ := F.mem_reg_iff.mp ha i
  rw [IsScalarTower.algebraMap_apply k[X] L.R A, ← Algebra.smul_def,
    map_smul, Finsupp.smul_apply, smul_eq_mul, ← hf, ← map_mul,
    L.algebraMap_mem_Bdd, L.algebraMap_mem_Bdd]
  by_cases h : f = 0
  · simp [h]
  rw [imp_iff_right (mul_ne_zero hp h), imp_iff_right h, natDegree_mul hp h]
  omega
include F in
theorem mem_reg_iff_exists_mem_W : a ∈ A.reg ↔ ∃ n, a ∈ A.W n := by
  constructor
  · intro ha
    let := F.finiteIndex
    choose p hp using F.mem_reg_iff.mp ha
    obtain ⟨n, hn⟩ := (Set.finite_range (fun i => (p i).natDegree + F.wt i)).bddAbove
    refine ⟨n, F.mem_W_iff.mpr fun i => ?_⟩
    have : (p i).natDegree + F.wt i ≤ n := hn ⟨i,rfl⟩
    rw [← hp i, L.algebraMap_mem_Bdd]
    omega
  · rintro ⟨n,h⟩
    exact h.1
theorem ext {F G : A.Frame ι} (h : ∀ i, F i = G i) (hw : ∀ i, F.wt i = G.wt i) : F = G := by
  have hb : F.toBasis = G.toBasis := DFunLike.ext _ _ h
  have ht := funext hw
  cases F
  cases G
  cases hb
  cases ht
  rfl
end Frame
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.RCost.DetCost ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace RCost
open Arith
public def jetCost {L : Line qbar} (A : Cover L) (c : qbar) (n l : ℕ) : ℝ :=
  Gauge.cost (P := Emb qbar) (fun v (x : A.W n) => Gauge.sup v (A.jets c l x))
public class DetCost : Prop where
  spec (L : Line qbar) (c : qbar) (hc : L.d.eval c ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ A T : Cover L, A.SplitBy T → T.Regular →
    ∀ n : ℕ, L.d.natDegree + 1 ≤ n → n ≤ 4 * (L.d.natDegree + 1) →
    ∀ l : ℕ, n + 1 ≤ l → l ≤ 4 * (L.d.natDegree + 1) + 2 →
    jetCost A c n l ≤ C * A.deg * Real.log (A.deg + T.deg + 2)
end RCost
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Scheme.ComponentSpec ===
section
section
namespace OAI.NumberTheory.Transcendence.Curves
public class CurveComponents : Prop where
  cut {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {A : Type} [CommRing A] [Algebra k A] [SmoothCurve k A]
    {ι : k →+* ℂ} (x : Sol ι A) :
    ∃ r : A, IsIdempotentElem r ∧ ∀ y : Sol ι A, y r ≠ 0 ↔ Joined x y
end OAI.NumberTheory.Transcendence.Curves
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Taylor.Spectral ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open Polynomial
open scoped NNReal
variable {k : Type} [Field k] {L : Line k} (A : Cover L)
variable {Ω : Type*} [NormedField Ω] (ι : k →+* Ω) (c : Ω) (r : ℝ)
public def spectralAt (x : A) : ℝ :=
  max 0 (⨆ p : {p : A.Pt ι // ‖A.z p - c‖ ≤ r}, ‖p.1 x‖)
public def spectral : A → ℝ := A.spectralAt ι 0 1
theorem spectralAt_nonneg (x : A) : 0 ≤ A.spectralAt ι c r x := le_max_left ..
theorem spectral_nonneg (x : A) : 0 ≤ A.spectral ι x := spectralAt_nonneg ..
private theorem poly_bdd (f : k[X]) :
    ∃ M : ℝ≥0, ∀ p : A.Pt ι, ‖A.z p - c‖ ≤ r → ‖p (algebraMap _ _ f)‖ ≤ M := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨M,hM⟩ := hf; obtain ⟨N,hN⟩ := hg
    refine ⟨M+N, fun p hp => ?_⟩
    rw [_root_.map_add, _root_.map_add]
    exact (norm_add_le ..).trans (add_le_add (hM p hp) (hN p hp))
  | monomial n a =>
    refine ⟨‖ι a‖₊ * (r.toNNReal + ‖c‖₊)^n, fun p hp => ?_⟩
    rw [← C_mul_X_pow_eq_monomial, _root_.map_mul, _root_.map_pow, ← A.t_eq,
        ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, _root_.map_mul,
        _root_.map_pow, Sol.commutes, norm_mul, norm_pow]
    simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_add, coe_nnnorm]
    gcongr
    calc
      ‖A.z p‖ = ‖(A.z p - c) + c‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le ..).trans (add_le_add (hp.trans (le_max_left ..)) le_rfl)
private theorem pt_bdd {x : A} (hx : x ∈ A.reg) :
    ∃ M : ℝ, ∀ p : A.Pt ι, ‖A.z p - c‖ ≤ r → ‖p x‖ ≤ M := by
  obtain ⟨f,hf,hx⟩ := hx
  choose M hM using poly_bdd A ι c r
  let m := (Finset.range f.natDegree).sup fun i => M (f.coeff i)
  refine ⟨(m : ℝ) + 1, fun p hp => ?_⟩
  let g := p.toRingHom.comp (algebraMap k[X] A)
  have hz : (f.map g).IsRoot (p.toRingHom x) := by
    rw [IsRoot, eval_map, ← hom_eval₂, hx, map_zero]
  have h : (f.map g).cauchyBound ≤ m + 1 := by
    rw [cauchyBound, (hf.map g).leadingCoeff, nnnorm_one, div_one, hf.natDegree_map]
    refine add_le_add (Finset.sup_le fun i hi => ?_) le_rfl
    rw [coeff_map]
    exact le_trans (show ‖g (f.coeff i)‖₊ ≤ M (f.coeff i) from hM _ p hp)
      (Finset.le_sup (f := fun i => M (f.coeff i)) hi)
  exact NNReal.coe_le_coe.mpr ((hz.norm_lt_cauchyBound (hf.map g).ne_zero).le.trans h)
variable {A ι c r}
theorem spectralAt_le {x : A} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ p : A.Pt ι, ‖A.z p - c‖ ≤ r → ‖p x‖ ≤ M) :
    A.spectralAt ι c r x ≤ M :=
  max_le hM (Real.iSup_le (fun p => h p.1 p.2) hM)
theorem le_spectralAt {x : A} (hx : x ∈ A.reg)
    (p : A.Pt ι) (hp : ‖A.z p - c‖ ≤ r) : ‖p x‖ ≤ A.spectralAt ι c r x := by
  refine le_max_of_le_right (le_ciSup
    (f := fun p : {p : A.Pt ι // ‖A.z p - c‖ ≤ r} => ‖p.1 x‖) ?_ ⟨p,hp⟩)
  obtain ⟨M,hM⟩ := pt_bdd A ι c r hx
  exact ⟨M, by rintro _ ⟨q,rfl⟩; exact hM q.1 q.2⟩
theorem spectral_le {x : A} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ p : A.Pt ι, ‖A.z p‖ ≤ 1 → ‖p x‖ ≤ M) :
    A.spectral ι x ≤ M :=
  spectralAt_le hM (by simpa)
theorem le_spectral {x : A} (hx : x ∈ A.reg)
    (p : A.Pt ι) (hp : ‖A.z p‖ ≤ 1) : ‖p x‖ ≤ A.spectral ι x :=
  le_spectralAt hx p (by simpa)
theorem spectralAt_mono {x : A} (hx : x ∈ A.reg) {r' : ℝ} (h : r ≤ r') :
    A.spectralAt ι c r x ≤ A.spectralAt ι c r' x :=
  spectralAt_le (spectralAt_nonneg ..) fun p hp => le_spectralAt hx p (hp.trans h)
section
variable (A ι c r)
@[simp] theorem spectralAt_zero : A.spectralAt ι c r 0 = 0 :=
  le_antisymm (spectralAt_le le_rfl fun _ _ => by simp) (spectralAt_nonneg ..)
@[simp] theorem spectral_zero : A.spectral ι 0 = 0 :=
  spectralAt_zero ..
@[simp] theorem spectralAt_neg (x : A) : A.spectralAt ι c r (-x) = A.spectralAt ι c r x := by
  simp [spectralAt]
@[simp] theorem spectral_neg (x : A) : A.spectral ι (-x) = A.spectral ι x :=
  spectralAt_neg ..
theorem spectralAt_one_le : A.spectralAt ι c r 1 ≤ 1 :=
  spectralAt_le zero_le_one fun _ _ => by simp
theorem spectral_one_le : A.spectral ι 1 ≤ 1 :=
  spectralAt_one_le ..
theorem spectral_t_le : A.spectral ι A.t ≤ 1 :=
  spectral_le zero_le_one fun _ h => h
end
section
variable (ι c r) {x y : A} (hx : x ∈ A.reg) (hy : y ∈ A.reg)
include hx hy
theorem spectralAt_add_le :
    A.spectralAt ι c r (x+y) ≤ A.spectralAt ι c r x + A.spectralAt ι c r y := by
  refine spectralAt_le (add_nonneg (spectralAt_nonneg ..) (spectralAt_nonneg ..))
    fun p hp => ?_
  rw [_root_.map_add]
  exact (norm_add_le ..).trans (add_le_add (le_spectralAt hx p hp) (le_spectralAt hy p hp))
theorem spectral_add_le :
    A.spectral ι (x+y) ≤ A.spectral ι x + A.spectral ι y :=
  spectralAt_add_le ι _ _ hx hy
theorem spectralAt_add_le_max [IsUltrametricDist Ω] :
    A.spectralAt ι c r (x+y) ≤ max (A.spectralAt ι c r x) (A.spectralAt ι c r y) := by
  refine spectralAt_le (le_max_of_le_left (spectralAt_nonneg ..)) fun p hp => ?_
  rw [_root_.map_add]
  exact (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le_max (le_spectralAt hx p hp) (le_spectralAt hy p hp))
theorem spectral_add_le_max [IsUltrametricDist Ω] :
    A.spectral ι (x+y) ≤ max (A.spectral ι x) (A.spectral ι y) :=
  spectralAt_add_le_max ι _ _ hx hy
theorem spectralAt_mul_le :
    A.spectralAt ι c r (x*y) ≤ A.spectralAt ι c r x * A.spectralAt ι c r y := by
  refine spectralAt_le (mul_nonneg (spectralAt_nonneg ..) (spectralAt_nonneg ..))
    fun p hp => ?_
  rw [_root_.map_mul, norm_mul]
  exact mul_le_mul (le_spectralAt hx p hp) (le_spectralAt hy p hp)
    (norm_nonneg _) (spectralAt_nonneg ..)
theorem spectral_mul_le :
    A.spectral ι (x*y) ≤ A.spectral ι x * A.spectral ι y :=
  spectralAt_mul_le ι _ _ hx hy
omit hy
theorem spectralAt_smul (a : k) :
    A.spectralAt ι c r (a • x) = ‖ι a‖ * A.spectralAt ι c r x := by
  refine le_antisymm (spectralAt_le (mul_nonneg (norm_nonneg _) (spectralAt_nonneg ..))
    (fun p hp => ?_)) ?_
  · rw [Sol.map_smul, norm_mul]
    exact mul_le_mul_of_nonneg_left (le_spectralAt hx p hp) (norm_nonneg _)
  · by_cases ha : a = 0
    · simp [ha]
    have h : 0 < ‖ι a‖ := norm_pos_iff.mpr (by simpa)
    rw [← le_div_iff₀' h]
    refine spectralAt_le (div_nonneg (spectralAt_nonneg ..) h.le) fun p hp => ?_
    rw [le_div_iff₀' h, ← norm_mul, ← p.map_smul]
    exact le_spectralAt ((A.reg.restrictScalars k).smul_mem hx a) p hp
theorem spectral_smul (a : k) :
    A.spectral ι (a • x) = ‖ι a‖ * A.spectral ι x :=
  spectralAt_smul ι _ _ hx _
theorem spectral_t_pow_mul_le (n : ℕ) : A.spectral ι (A.t^n * x) ≤ A.spectral ι x := by
  refine spectral_le (spectral_nonneg ..) fun p hp => ?_
  rw [_root_.map_mul, _root_.map_pow, norm_mul, norm_pow]
  exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hp))
    (le_spectral hx p hp)
theorem spectralAt_hom_le {B : Cover L} (f : A →ₐ[L.R] B) :
    B.spectralAt ι c r (f x) ≤ A.spectralAt ι c r x :=
  spectralAt_le (spectralAt_nonneg ..) fun p hp =>
    le_spectralAt hx (pull f p) (by simpa)
theorem spectral_hom_le {B : Cover L} (f : A →ₐ[L.R] B) :
    B.spectral ι (f x) ≤ A.spectral ι x :=
  spectralAt_hom_le ι _ _ hx _
end
end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.Gauss.Core ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Polynomial
namespace Gauss
open scoped NNReal
section Fractions
variable {A : Type*} [CommRing A] [Nontrivial A]
variable (v : AbsoluteValue A ℝ) (hv : IsNonarchimedean v)
include hv in
public def toValuation : Valuation A ℝ≥0 where
  toFun a := ⟨v a, v.nonneg a⟩
  map_zero' := NNReal.eq (map_zero v)
  map_one' := NNReal.eq (map_one v)
  map_mul' a b := NNReal.eq (map_mul v a b)
  map_add_le_max' a b := hv a b
@[simp] theorem coe_toValuation (a : A) : (toValuation v hv a : ℝ) = v a := rfl
theorem toValuation_avoids : nonZeroDivisors A ≤ (toValuation v hv).supp.primeCompl :=
  fun _ ha he ↦ nonZeroDivisors.ne_zero ha ((v.eq_zero).mp (congrArg NNReal.toReal he))
variable {L : Type*} [Field L]
public def ofValuation (w : Valuation L ℝ≥0) : AbsoluteValue L ℝ where
  toFun x := w x
  map_mul' _ _ := congrArg NNReal.toReal (w.map_mul _ _)
  nonneg' _ := NNReal.coe_nonneg _
  eq_zero' _ := NNReal.coe_eq_zero.trans w.zero_iff
  add_le' x y := NNReal.coe_le_coe.mpr ((w.map_add x y).trans (max_le le_self_add le_add_self))
theorem nonarch_ofValuation (w : Valuation L ℝ≥0) : IsNonarchimedean (ofValuation w) :=
  fun x y ↦ NNReal.coe_le_coe.mpr (w.map_add x y)
variable (L) [Algebra A L] [IsFractionRing A L]
public def fracAbs : AbsoluteValue L ℝ :=
  ofValuation ((toValuation v hv).extendToLocalization (toValuation_avoids v hv) L)
theorem nonarch_fracAbs : IsNonarchimedean (fracAbs v hv L) := nonarch_ofValuation _
@[simp] theorem fracAbs_algebraMap (a : A) :
    fracAbs v hv L (algebraMap A L a) = v a :=
  congrArg NNReal.toReal
    ((toValuation v hv).extendToLocalization_apply_map_apply (toValuation_avoids v hv) L a)
end Fractions
section Polynomial
variable {A : Type*} [CommRing A]
variable (v : AbsoluteValue A ℝ)
theorem gaussNorm_le_iff {f : A[X]} {r : ℝ} :
    f.gaussNorm v 1 ≤ r ↔ ∀ n, v (f.coeff n) ≤ r := by
  constructor
  · intro h n
    simpa only [one_pow, mul_one] using (f.le_gaussNorm v zero_le_one n).trans h
  · intro h
    obtain ⟨i, hi⟩ := f.exists_eq_gaussNorm v 1
    rw [hi, one_pow, mul_one]
    exact h i
variable (hv : IsNonarchimedean v)
public def polyAbs : AbsoluteValue A[X] ℝ :=
  letI := gaussNorm_isAbsoluteValue hv zero_lt_one
  IsAbsoluteValue.toAbsoluteValue (gaussNorm v 1)
theorem nonarch_polyAbs : IsNonarchimedean (polyAbs v hv) :=
  isNonarchimedean_gaussNorm v hv zero_le_one
end Polynomial
end Gauss
variable {k : Type*} [Field k]
section
variable (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)
public def gaussAbs : AbsoluteValue (RatFunc k) ℝ :=
  Gauss.fracAbs (Gauss.polyAbs v hv) (Gauss.nonarch_polyAbs v hv) (RatFunc k)
theorem nonarch_gaussAbs : IsNonarchimedean (gaussAbs v hv) :=
  Gauss.nonarch_fracAbs _ _ _
@[simp] theorem gaussAbs_polynomial (f : k[X]) :
    gaussAbs v hv (algebraMap k[X] (RatFunc k) f) = f.gaussNorm v 1 :=
  Gauss.fracAbs_algebraMap _ _ _ _
@[simp] theorem gaussAbs_C (a : k) : gaussAbs v hv (RatFunc.C a) = v a := by
  rw [← RatFunc.algebraMap_C, gaussAbs_polynomial, gaussNorm_C]
@[simp] theorem gaussAbs_algebraMap (a : k) :
    gaussAbs v hv (algebraMap k (RatFunc k) a) = v a :=
  gaussAbs_C v hv a
@[simp] theorem gaussAbs_X : gaussAbs v hv RatFunc.X = 1 := by
  rw [← RatFunc.algebraMap_X, gaussAbs_polynomial, ← monomial_one_one_eq_X, gaussNorm_monomial]
  simp
@[simp] theorem gaussAbs_coe (f : k[X]) : gaussAbs v hv f = f.gaussNorm v 1 :=
  gaussAbs_polynomial v hv f
end
variable {Ω : Type*} [NormedField Ω]
public structure IsGauss (ι : k →+* Ω) (x : Ω) : Prop where
  norm_eq_one : ‖x‖ = 1
  norm_coeff_le (f : k[X]) (i : ℕ) : ‖ι (f.coeff i)‖ ≤ ‖f.eval₂ ι x‖
namespace Gauss
variable {ι : k →+* Ω} {x : Ω}
public def pullAbs (ι : k →+* Ω) : AbsoluteValue k ℝ where
  toFun a := ‖ι a‖
  map_mul' a b := by simp
  nonneg' _ := norm_nonneg _
  eq_zero' a := by simp
  add_le' a b := by simpa using norm_add_le (ι a) (ι b)
@[simp] theorem pullAbs_apply (a : k) : pullAbs ι a = ‖ι a‖ := rfl
variable [IsUltrametricDist Ω]
theorem nonarch_pullAbs : IsNonarchimedean (pullAbs ι) := by
  intro a b
  simpa only [pullAbs_apply, map_add] using IsUltrametricDist.norm_add_le_max (ι a) (ι b)
theorem norm_eval_le (hx : ‖x‖ ≤ 1) (f : k[X]) {r : ℝ}
    (h : ∀ i, ‖ι (f.coeff i)‖ ≤ r) : ‖f.eval₂ ι x‖ ≤ r := by
  rw [eval₂_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    ((norm_nonneg _).trans (h 0)) fun i _ ↦ ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans (h i)
end Gauss
namespace IsGauss
variable {ι : k →+* Ω} {x : Ω} (hx : IsGauss ι x)
include hx
theorem eval_injective : Function.Injective (eval₂RingHom ι x) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf ↦ ?_
  change f.eval₂ ι x = 0 at hf
  ext i
  have := hx.norm_coeff_le f i
  simpa [hf] using this
omit hx in
theorem transcendental [Algebra k Ω] (hx : IsGauss (algebraMap k Ω) x) :
    Transcendental k x :=
  transcendental_iff_injective.2 hx.eval_injective
theorem ne_zero : x ≠ 0 := norm_pos_iff.mp (hx.norm_eq_one.symm ▸ zero_lt_one)
public def evalRat : RatFunc k →+* Ω := IsFractionRing.lift hx.eval_injective
@[simp] theorem evalRat_polynomial (f : k[X]) :
    hx.evalRat (algebraMap k[X] (RatFunc k) f) = f.eval₂ ι x :=
  IsFractionRing.lift_algebraMap _ _
@[simp] theorem evalRat_C (a : k) : hx.evalRat (RatFunc.C a) = ι a := by
  rw [← RatFunc.algebraMap_C, evalRat_polynomial, eval₂_C]
@[simp] theorem evalRat_X : hx.evalRat RatFunc.X = x := by
  rw [← RatFunc.algebraMap_X, evalRat_polynomial, eval₂_X]
@[simp] theorem evalRat_algebraMap (a : k) :
    hx.evalRat (algebraMap k (RatFunc k) a) = ι a :=
  hx.evalRat_C a
variable {k' : Type*} [Field k'] {Ω' : Type*} [NormedField Ω']
theorem restrict (j : k' →+* k) : IsGauss (ι.comp j) x := by
  refine ⟨hx.norm_eq_one, fun f i ↦ ?_⟩
  simpa only [coeff_map, eval₂_map, RingHom.comp_apply] using hx.norm_coeff_le (f.map j) i
omit hx in
theorem map_iff (φ : Ω →+* Ω') (h : ∀ a, ‖φ a‖ = ‖a‖) :
    IsGauss (φ.comp ι) (φ x) ↔ IsGauss ι x := by
  constructor <;> rintro ⟨h1, h2⟩ <;> exact
    ⟨by simpa only [h] using h1,
      fun f i ↦ by simpa only [RingHom.comp_apply, ← hom_eval₂, h] using h2 f i⟩
theorem map (φ : Ω →+* Ω') (h : ∀ a, ‖φ a‖ = ‖a‖) :
    IsGauss (φ.comp ι) (φ x) :=
  (map_iff φ h).2 hx
variable [IsUltrametricDist Ω]
theorem norm_eval_le_iff (f : k[X]) {r : ℝ} :
    ‖f.eval₂ ι x‖ ≤ r ↔ ∀ i, ‖ι (f.coeff i)‖ ≤ r :=
  ⟨fun h i ↦ (hx.norm_coeff_le f i).trans h, Gauss.norm_eval_le hx.norm_eq_one.le f⟩
theorem norm_eval (f : k[X]) (v : AbsoluteValue k ℝ) (he : ∀ a, ‖ι a‖ = v a) :
    ‖f.eval₂ ι x‖ = f.gaussNorm v 1 :=
  eq_of_forall_ge_iff fun _ ↦ by simp only [hx.norm_eval_le_iff, Gauss.gaussNorm_le_iff, he]
theorem norm_evalRat (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)
    (he : ∀ a, ‖ι a‖ = v a) (f : RatFunc k) : ‖hx.evalRat f‖ = gaussAbs v hv f := by
  rw [← f.num_div_denom]
  simp only [map_div₀, evalRat_polynomial, gaussAbs_polynomial, norm_div, hx.norm_eval _ v he]
omit hx in
theorem of_multiples (h : ‖x‖ = 1)
    (hgood : ∀ f : k[X], f ≠ 0 → ∃ g : k[X], g ≠ 0 ∧ f ∣ g ∧
      ∀ i, ‖ι (g.coeff i)‖ ≤ ‖g.eval₂ ι x‖) :
    IsGauss ι x := by
  refine ⟨h, fun f i ↦ ?_⟩
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨_, hne, ⟨g, rfl⟩, hfg⟩ := hgood f hf
  let v := Gauss.polyAbs (Gauss.pullAbs ι) Gauss.nonarch_pullAbs
  have hv (p : k[X]) := (Gauss.gaussNorm_le_iff (Gauss.pullAbs ι) (f := p)).mp le_rfl
  apply le_trans (hv f i)
  apply le_of_mul_le_mul_right _ (v.pos (right_ne_zero_of_mul hne))
  change v f * v g ≤ _
  rw [← map_mul]
  apply le_trans ((Gauss.gaussNorm_le_iff (Gauss.pullAbs ι)).mpr hfg)
  rw [eval₂_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (Gauss.norm_eval_le h.le g (hv g)) (norm_nonneg _)
theorem extend [Algebra k k'] [Algebra.IsAlgebraic k k']
    (j : k' →+* Ω) (hj : j.comp (algebraMap k k') = ι) : IsGauss j x := by
  subst ι
  apply of_multiples hx.norm_eq_one
  intro f hf
  obtain ⟨g, hg, h⟩ := exists_dvd_map_of_isAlgebraic (R := k) hf
  refine ⟨_, ?_, h, fun i ↦ ?_⟩
  · exact Polynomial.map_ne_zero hg
  · rw [coeff_map, eval₂_map]
    exact hx.norm_coeff_le g i
omit [IsUltrametricDist Ω] in
theorem pow {n : ℕ} (hn : 0 < n) : IsGauss ι (x ^ n) := by
  refine ⟨by simp [norm_pow, hx.norm_eq_one], fun f i ↦ ?_⟩
  have h := hx.norm_coeff_le (expand k n f) (i * n)
  rw [coeff_expand hn, if_pos (dvd_mul_left _ _), Nat.mul_div_cancel _ hn] at h
  change ‖ι _‖ ≤ ‖(f.comp (X ^ n)).eval₂ ι x‖ at h
  rwa [eval₂_comp, eval₂_pow, eval₂_X] at h
omit hx in
theorem of_pow {n : ℕ} (hx : IsGauss ι (x ^ n)) (hn : 0 < n) : IsGauss ι x := by
  have h := hx.norm_eq_one
  rw [norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne'] at h
  apply of_multiples h
  intro f hf
  have ha : IsAlgebraic k (AdjoinRoot.root f) :=
    ⟨f, hf, (AdjoinRoot.aeval_eq f).trans AdjoinRoot.mk_self⟩
  obtain ⟨g, hg, hĝ⟩ := ha.pow n
  refine ⟨expand k n g, (expand_ne_zero hn).2 hg, ?_, fun i ↦ ?_⟩
  · rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq]
    change (aeval (AdjoinRoot.root f)) (g.comp (X ^ n)) = 0
    rwa [aeval_comp, map_pow, aeval_X]
  · rw [coeff_expand hn]
    split
    · change ‖ι _‖ ≤ ‖(g.comp (X ^ n)).eval₂ ι x‖
      rw [eval₂_comp, eval₂_pow, eval₂_X]
      exact hx.norm_coeff_le _ _
    · simp
omit [IsUltrametricDist Ω] in
theorem inv : IsGauss ι x⁻¹ := by
  refine ⟨by simp [hx.norm_eq_one], fun f i ↦ ?_⟩
  let := invertibleOfNonzero (inv_ne_zero hx.ne_zero)
  rw [← eval₂_reverse_mul_pow, invOf_eq_inv, inv_inv, norm_mul, norm_pow, norm_inv,
    hx.norm_eq_one, inv_one, one_pow, mul_one]
  simpa only [coeff_reverse, revAt_invol] using
    hx.norm_coeff_le f.reverse (revAt f.natDegree i)
end IsGauss
theorem IsGauss.of_evalRat
    (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v) (j : RatFunc k →+* Ω)
    (hj : ∀ a, ‖j a‖ = gaussAbs v hv a) :
    IsGauss (j.comp RatFunc.C) (j RatFunc.X) := by
  refine ⟨by simp [hj], fun f i ↦ ?_⟩
  have he : eval₂RingHom (j.comp RatFunc.C) (j RatFunc.X) =
      j.comp (algebraMap k[X] (RatFunc k)) := by
    apply ringHom_ext
    · intro a
      simp
    · simp
  change ‖j (RatFunc.C _)‖ ≤ ‖eval₂RingHom _ _ f‖
  rw [he, RingHom.comp_apply, hj, hj, gaussAbs_C, gaussAbs_polynomial]
  exact (Gauss.gaussNorm_le_iff v).mp le_rfl i
namespace Gauss
theorem coeff_interleave {A : Type*} [CommSemiring A] {n : ℕ} (f : Fin n → A[X])
    (i : Fin n) (m : ℕ) :
    (∑ j, expand A n (f j) * X ^ (j : ℕ)).coeff (m * n + i) = (f i).coeff m := by
  have hn : 0 < n := i.pos
  rw [finsetSum_coeff, Finset.sum_eq_single i]
  · rw [coeff_mul_X_pow, coeff_expand hn, if_pos (dvd_mul_left _ _), Nat.mul_div_cancel _ hn]
  · intro j _ h
    rw [coeff_mul_X_pow']
    split
    case isTrue hj =>
      rw [coeff_expand hn, if_neg]
      rintro ⟨q, hq⟩
      have h' : m * n + (i : ℕ) = q * n + j := by
        rw [Nat.mul_comm q, ← hq, Nat.sub_add_cancel hj]
      have := congrArg (· % n) h'
      simp [Nat.mod_eq_of_lt] at this
      exact h (Fin.ext this.symm)
    case isFalse => rfl
  · simp
end Gauss
namespace IsGauss
variable [IsUltrametricDist Ω] {ι : k →+* Ω} {x : Ω} {n : ℕ}
theorem norm_component_polynomial_le
    (hx : IsGauss ι x) (g : Fin n → k[X]) (i : Fin n) :
    ‖(g i).eval₂ ι (x ^ n)‖ ≤ ‖∑ j, (g j).eval₂ ι (x ^ n) * x ^ (j : ℕ)‖ := by
  rw [(hx.pow i.pos).norm_eval_le_iff]
  intro m
  rw [← Gauss.coeff_interleave g]
  refine le_trans (hx.norm_coeff_le _ _) (le_of_eq (congrArg norm ?_))
  rw [eval₂_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eval₂_mul, eval₂_pow, eval₂_X]
  congr 1
  change ((g j).comp (X ^ n)).eval₂ ι x = _
  rw [eval₂_comp, eval₂_pow, eval₂_X]
theorem norm_component_rat_le
    (hx : IsGauss ι x) (hn : 0 < n) (g : Fin n → RatFunc k) (i : Fin n) :
    ‖(hx.pow hn).evalRat (g i)‖ ≤
      ‖∑ j, (hx.pow hn).evalRat (g j) * x ^ (j : ℕ)‖ := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors k[X]) g
  choose f hf using hb
  have hmul (j : Fin n) :
      b.1.eval₂ ι (x ^ n) * (hx.pow hn).evalRat (g j) = (f j).eval₂ ι (x ^ n) := by
    rw [← (hx.pow hn).evalRat_polynomial, ← (hx.pow hn).evalRat_polynomial,
      hf, Algebra.smul_def, map_mul]
  have hpos : 0 < ‖b.1.eval₂ ι (x ^ n)‖ :=
    norm_pos_iff.mpr ((map_ne_zero_iff _ (hx.pow hn).eval_injective).mpr
      (nonZeroDivisors.ne_zero b.property))
  apply le_of_mul_le_mul_left _ hpos
  rw [← norm_mul, ← norm_mul, hmul, Finset.mul_sum]
  simp_rw [← mul_assoc, hmul]
  exact hx.norm_component_polynomial_le f i
theorem norm_component_le (hx : IsGauss ι x) (hn : 0 < n) (g : Fin n → Ω)
    (hg : ∀ j, g j ∈ closure (Set.range (hx.pow hn).evalRat)) (i : Fin n) :
    ‖g i‖ ≤ ‖∑ j, g j * x ^ (j : ℕ)‖ := by
  have h : g ∈ closure (Set.univ.pi fun _ ↦ Set.range (hx.pow hn).evalRat) := by
    rw [closure_pi_set]
    exact fun j _ ↦ hg j
  refine closure_minimal
    (t := {g : Fin n → Ω | ‖g i‖ ≤ ‖∑ j, g j * x ^ (j : ℕ)‖})
    ?_ (isClosed_le (continuous_apply i).norm
      (continuous_finsetSum _ fun j _ ↦ (continuous_apply j).mul continuous_const).norm) h
  rintro c hc
  choose u hu using fun j ↦ hc j trivial
  show ‖c i‖ ≤ _
  simp_rw [← hu]
  exact hx.norm_component_rat_le hn u i
end IsGauss
theorem Gauss.rat_ext {R : Type*} [Semiring R] {j j' : RatFunc k →+* R}
    (h : ∀ a, j (RatFunc.C a) = j' (RatFunc.C a)) (hX : j RatFunc.X = j' RatFunc.X) :
    j = j' := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors k[X])
  apply ringHom_ext
  · simpa using h
  · simpa using hX
theorem IsGauss.evalRat_eq (j : RatFunc k →+* Ω)
    (h : IsGauss (j.comp RatFunc.C) (j RatFunc.X)) :
    h.evalRat = j :=
  Gauss.rat_ext h.evalRat_C h.evalRat_X
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.RCost.TracePoly ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace Cover
open Polynomial Module
variable {k : Type} [Field k] {L : Line k} (A : Cover L)
public def tracePoly : A →ₗ[k] k[X] :=
  L.poly ∘ₗ (Algebra.trace L.R A).restrictScalars k
namespace Frame
variable {A} {ι : Type} (F : A.Frame ι)
include F
theorem trace_mem {u : A} {n : ℤ} (hu : u ∈ A.W n) : Algebra.trace L.R A u ∈ L.Bdd n := by
  classical
  have := F.finiteIndex
  let := Fintype.ofFinite ι
  rw [Algebra.trace_eq_matrix_trace F.toBasis]
  apply (L.Bdd n).sum_mem
  intro i _
  simpa [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply] using F.mem_W_iff.mp (mul_mem_W hu (F.mem_W i)) i
theorem algebraMap_tracePoly {u : A} (hu : u ∈ A.reg) :
    algebraMap k[X] L.R (A.tracePoly u) = Algebra.trace L.R A u := by
  obtain ⟨_, hn⟩ := F.mem_reg_iff_exists_mem_W.mp hu
  exact L.algebraMap_poly (F.trace_mem hn)
theorem tracePoly_degree {u : A} {n : ℤ} (hu : u ∈ A.W n) (h : A.tracePoly u ≠ 0) :
    ((A.tracePoly u).natDegree : ℤ) ≤ n :=
  L.poly_degree (F.trace_mem hu) h
theorem tracePoly_mem {u : A} {n : ℤ} (hu : u ∈ A.W n) :
    A.tracePoly u ∈ degreeLT k (n+1).toNat :=
  (L.mem_Bdd_poly.mp (F.trace_mem hu)).2
theorem tracePoly_smul {u : A} (hu : u ∈ A.reg) (p : k[X]) :
    A.tracePoly (p • u) = p * A.tracePoly u := by
  apply L.injective
  rw [F.algebraMap_tracePoly (A.reg.smul_mem hu p), map_mul, F.algebraMap_tracePoly hu,
    ← IsScalarTower.algebraMap_smul (R := k[X]) L.R, map_smul, smul_eq_mul]
theorem tracePoly_mul [Fintype ι] {u v : A} (hv : v ∈ A.reg) (hu : u ∈ A.reg) :
    A.tracePoly (v*u) = ∑ i, A.tracePoly (v * F i) * F.coordPoly i u :=
  calc
    _ = A.tracePoly (v * ∑ i, F.coordPoly i u • F i) := by rw [F.sum_coordPoly hu]
    _ = _ := by
      simp_rw [Finset.mul_sum, mul_smul_comm, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [F.tracePoly_smul (A.reg.mul_mem hv (F.mem_reg i)), mul_comm]
variable {R : Type*} [CommRing R] {σ : k →+* R}
theorem eval₂_tracePoly (p : Sol σ L.R) {u : A} (hu : u ∈ A.reg) :
    (A.tracePoly u).eval₂ σ (p L.t) = p (Algebra.trace L.R A u) := by
  rw [← L.sol_poly, F.algebraMap_tracePoly hu]
theorem eval₂_coordPoly (p : Sol σ L.R) {u : A} (hu : u ∈ A.reg) (i : ι) :
    (F.coordPoly i u).eval₂ σ (p L.t) = p (F.repr u i) := by
  rw [← L.sol_poly, F.algebraMap_coordPoly hu]
theorem point_eval₂ [Fintype ι] (q : A.Pt σ) {u : A} (hu : u ∈ A.reg) :
    q u = ∑ i, (F.coordPoly i u).eval₂ σ (A.z q) * q (F i) := by
  calc
    _ = q (∑ i, F.coordPoly i u • F i) := by rw [F.sum_coordPoly hu]
    _ = _ := by
      simp_rw [map_sum, Algebra.smul_def, map_mul,
        IsScalarTower.algebraMap_apply k[X] L.R A]
      refine Finset.sum_congr rfl fun i _ => congrArg (· * _) ?_
      exact L.sol_poly (A.res q) _
end Frame
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Taylor.SpectralKit ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover
variable {k : Type} [Field k] {L : Line k} (A : Cover L)
variable {Ω : Type} [NormedField Ω] (ι : k →+* Ω)
public structure SpectralBounds (traceLoss : ℝ) : Prop where
  posAt {x : A} (hx : x ∈ A.reg) (hne : x ≠ 0) (c : Ω) {r : ℝ} (hr : 0 < r) :
    0 < A.spectralAt ι c r x
  testAt {x : A} (hx : x ∈ A.reg) {c : Ω} {r : ℝ} (hr : 0 < r)
      {M : ℝ} (hM : 0 ≤ M) :
    A.spectralAt ι c r x ≤ M ↔
      ∀ m i : ℕ, ‖(Polynomial.taylor c
        ((A.tracePoly (x^m)).map ι)).coeff i‖ * r^i ≤ traceLoss * M^m
  growthAt {n : ℕ} {x : A} (hx : x ∈ A.W n)
      (c : Ω) {r : ℝ} (hr : 0 < r) (p : A.Pt ι) :
    ‖p x‖ ≤ A.spectralAt ι c r x * (max 1 (‖A.z p - c‖ / r)) ^ n
namespace SpectralBounds
variable {A ι} {loss : ℝ} (h : SpectralBounds A ι loss)
include h
theorem pos {x : A} (hx : x ∈ A.reg) (hne : x ≠ 0) :
    0 < A.spectral ι x :=
  h.posAt hx hne 0 zero_lt_one
theorem test {x : A} (hx : x ∈ A.reg) {M : ℝ} (hM : 0 ≤ M) :
    A.spectral ι x ≤ M ↔
      ∀ m i : ℕ, ‖ι ((A.tracePoly (x^m)).coeff i)‖ ≤ loss * M^m := by
  rw [spectral, h.testAt hx zero_lt_one hM]
  simp
theorem trace {x : A} (hx : x ∈ A.reg) (i : ℕ) :
    ‖ι ((A.tracePoly x).coeff i)‖ ≤ loss * A.spectral ι x := by
  simpa only [pow_one] using (h.test hx (spectral_nonneg ..)).mp le_rfl 1 i
theorem congr {Ω' : Type} [NormedField Ω'] {ι' : k →+* Ω'}
    (h' : SpectralBounds A ι' loss) (he : ∀ a, ‖ι a‖ = ‖ι' a‖)
    {x : A} (hx : x ∈ A.reg) :
    A.spectral ι x = A.spectral ι' x := by
  refine le_antisymm ((h.test hx (spectral_nonneg ..)).mpr ?_)
    ((h'.test hx (spectral_nonneg ..)).mpr ?_)
  · simp_rw [he]; exact (h'.test hx (spectral_nonneg ..)).mp le_rfl
  · simp_rw [← he]; exact (h.test hx (spectral_nonneg ..)).mp le_rfl
theorem growth {n : ℕ} {x : A} (hx : x ∈ A.W n) (p : A.Pt ι) :
    ‖p x‖ ≤ A.spectral ι x * (max 1 ‖A.z p‖) ^ n := by
  simpa [spectral] using h.growthAt hx 0 zero_lt_one p
theorem compare {n : ℕ} {x : A} (hx : x ∈ A.W n)
    {c c' : Ω} {r r' s : ℝ} (hr : 0 < r) (hs : 1 ≤ s)
    (hsub : ∀ z, ‖z - c'‖ ≤ r' → ‖z - c‖ ≤ s * r) :
    A.spectralAt ι c' r' x ≤ A.spectralAt ι c r x * s ^ n := by
  refine spectralAt_le (mul_nonneg (spectralAt_nonneg ..) (pow_nonneg (by linarith) _))
    fun p hp => (h.growthAt hx c hr p).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (max_le hs ((div_le_iff₀ hr).mpr (hsub _ hp))) _) (spectralAt_nonneg ..)
theorem radial {n : ℕ} {x : A} (hx : x ∈ A.W n)
    (c : Ω) {r r' : ℝ} (hr : 0 < r) (hr' : r ≤ r') :
    A.spectralAt ι c r' x ≤ A.spectralAt ι c r x * (r'/r) ^ n := by
  refine h.compare hx hr ((one_le_div hr).mpr hr') ?_
  rw [div_mul_cancel₀ _ hr.ne']
  exact fun _ => id
end SpectralBounds
open PowerSeries
public def SplittingBudget (g : ℕ) : Prop :=
  (∃ T : Cover L, A.SplitBy T ∧ T.Regular ∧ T.deg = g) ∨ g = A.deg.factorial
theorem SplitBy.budget {A T : Cover L} (h : A.SplitBy T) (hT : T.Regular) :
    A.SplittingBudget T.deg :=
  Or.inl ⟨T,h,hT,rfl⟩
theorem SplittingBudget.ne_zero {A : Cover L} {g : ℕ} (h : A.SplittingBudget g) :
    g ≠ 0 := by
  rcases h with ⟨T,_,hT,rfl⟩|rfl
  · exact hT.2
  · exact Nat.factorial_ne_zero _
public structure DiskBounds (c : Ω) (R S W : ℝ) (loss : ℕ → ℝ) : Prop where
  cauchy {x : A} {M : ℝ} (hM : 0 ≤ M)
      (h : ∀ p : A.Pt ι, ‖A.z p - c‖ < R → ‖p x‖ ≤ M)
      (p : A.Fiber ι c) (i : ℕ) :
    ‖coeff i (A.taylor p.1 x)‖ * S ^ i ≤ M
  coeff_le {x : A} (hx : x ∈ A.reg) (p : A.Fiber ι c) (i : ℕ) :
    ‖coeff i (A.taylor p.1 x)‖ * S ^ i ≤ A.spectralAt ι c S x
  window {n : ℕ} {x : A} (hx : x ∈ A.W n) {M : ℝ} (hM : 0 ≤ M)
      (h : ∀ (p : A.Fiber ι c) (i : ℕ), i ≤ n → ‖coeff i (A.taylor p.1 x)‖ * W ^ i ≤ M) :
    A.spectralAt ι c W x ≤ loss n * M
public class SpectralKit : Prop where
  complex {k : Type} [Field k] [CharZero k] {L : Line k}
      (A : Cover L) (ι : k →+* ℂ) :
    A.SpectralBounds ι A.deg
  finite {k : Type} [Field k] [CharZero k] {L : Line k}
      {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
      (A : Cover L) (ι : k →+* Ω) :
    A.SpectralBounds ι 1
  gauss {k : Type} [Field k] [CharZero k] {L : Line k}
      {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
      {A : Cover L} {ι : k →+* Ω} {z : Ω} (hz : IsGauss ι z)
      {x : A} (hx : x ∈ A.reg) {M : ℝ} (hM : 0 ≤ M) :
    A.spectral ι x ≤ M ↔ ∀ p : A.Fiber ι z, ‖p.1 x‖ ≤ M
  diskComplex {k : Type} [Field k] [CharZero k] {L : Line k}
      (A : Cover L) (ι : k →+* ℂ) {c : ℂ} {R : ℝ} (hR : 0 < R)
      (hd : ∀ z, ‖z - c‖ < R → L.d.eval₂ ι z ≠ 0) :
    A.DiskBounds ι c R R (R / 4) (fun n ↦ 2 * (n+1 : ℝ))
  diskFinite {k : Type} [Field k] [CharZero k] {L : Line k}
      {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
      (A : Cover L) (ι : k →+* Ω) {g : ℕ} (hg : A.SplittingBudget g)
      {c : Ω} {R : ℝ} (hR : 0 < R) (hd : ∀ z, ‖z - c‖ < R → L.d.eval₂ ι z ≠ 0) :
    A.DiskBounds ι c R (R * ‖(g : Ω)‖ ^ 2) (R * ‖(g : Ω)‖ ^ 2) (fun _ ↦ 1)
end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Taylor.Analytic ===
section
section
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open Filter PowerSeries
open scoped Topology
variable {k : Type} [Field k] {L : Line k} (A : Cover L) {ι : k →+* ℂ}
variable {z₀ : ℂ} {p : ℂ → A.Pt ι}
    (hz : ∀ᶠ z in 𝓝 z₀, A.z (p z) = z)
    (h : ∀ a, AnalyticAt ℂ (fun z => p z a) z₀)
include hz h
theorem taylorSeries_eq_taylor (a : A) :
    taylorSeries z₀ (fun z => p z a) = A.taylor (p z₀) a := by
  let T : A →+* PowerSeries ℂ := {
    toFun a := taylorSeries z₀ fun z => p z a
    map_zero' := by simp
    map_one' := by simp
    map_add' := by
      intro a b
      simp only [map_add]
      exact taylorSeries_fun_add (h a) (h b)
    map_mul' := by
      intro a b
      simp only [map_mul]
      exact taylorSeries_fun_mul (h a) (h b) }
  refine (A.taylor_eq (p z₀) T ?_ ?_ ?_ a).symm
  · simp [T]
  · rw [hz.self_of_nhds, add_comm, ← taylorSeries_id]
    exact taylorSeries_congr hz
  · exact fun _ => constantCoeff_taylorSeries ..
theorem hasDerivAt_δ (a : A) :
    HasDerivAt (fun z => p z a) (p z₀ (A.δ a)) z₀ := by
  rw [← hasse_one, ← coeff_taylor, ← taylorSeries_eq_taylor A hz h,
      coeff_one_taylorSeries]
  exact (h a).differentiableAt.hasDerivAt
end OAI.NumberTheory.Transcendence.Curves.Cover
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Taylor.FiberMap ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover
variable {k : Type} [Field k] {L : Line k} (A : Cover L)
variable {K K' : Type} [Field K] [Field K']
variable {ι : k →+* K} {x : K}
public def pushFiber (σ : K →+* K') (p : A.Fiber ι x) : A.Fiber (σ.comp ι) (σ x) :=
  ⟨p.val.map σ, congrArg σ p.property⟩
@[simp]
theorem pushFiber_val (σ : K →+* K') (p : A.Fiber ι x) :
    (A.pushFiber σ p).val = p.val.map σ := rfl
theorem injective_pushFiber (σ : K →+* K') :
    Function.Injective (A.pushFiber σ (ι := ι) (x := x)) := by
  intro p q h
  exact Subtype.ext (Sol.ext fun a => σ.injective <|
    congrArg (fun p' : A.Fiber _ _ => p'.val a) h)
section
variable [IsAlgClosed K]
theorem bijective_pushFiber (σ : K →+* K') :
    Function.Bijective (A.pushFiber σ (ι := ι) (x := x)) := by
  apply (A.injective_pushFiber σ).bijective_of_nat_card_le
  cases isEmpty_or_nonempty (A.Fiber (σ.comp ι) (σ x))
  · simp
  next h =>
    obtain ⟨p⟩ := h
    have hp := (A.eval_isUnit p.val).ne_zero
    rw [p.property, ← Polynomial.hom_eval₂] at hp
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      A.card_fiber ((map_ne_zero_iff σ σ.injective).mp hp)]
    exact A.card_fiber_le _ _
public def mapFiber (σ : K →+* K') :
    A.Fiber ι x ≃ A.Fiber (σ.comp ι) (σ x) :=
  Equiv.ofBijective _ (A.bijective_pushFiber σ)
@[simp]
theorem mapFiber_val (σ : K →+* K') (p : A.Fiber ι x) :
    (A.mapFiber σ p).val = p.val.map σ := rfl
theorem mapFiber_symm_apply (σ : K →+* K')
    (p : A.Fiber (σ.comp ι) (σ x)) (a : A) :
    σ (((A.mapFiber σ).symm p).val a) = p.val a :=
  congrArg (fun p' => p'.val a) ((A.mapFiber σ).apply_symm_apply p)
variable {ι' : k →+* K'} {x' : K'}
public def mapFiberOf (σ : K →+* K') (h : σ.comp ι = ι') (hx : σ x = x') :
    A.Fiber ι x ≃ A.Fiber ι' x' := h ▸ hx ▸ A.mapFiber σ
@[simp]
theorem mapFiberOf_apply (σ : K →+* K') (h : σ.comp ι = ι') (hx : σ x = x')
    (p : A.Fiber ι x) (a : A) :
    (A.mapFiberOf σ h hx p).val a = σ (p.val a) := by
  subst ι' x'
  rfl
theorem mapFiberOf_symm_apply (σ : K →+* K') (h : σ.comp ι = ι') (hx : σ x = x')
    (p : A.Fiber ι' x') (a : A) :
    σ (((A.mapFiberOf σ h hx).symm p).val a) = p.val a := by
  subst ι' x'
  exact A.mapFiber_symm_apply σ p a
end
end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Taylor.Transfer ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover
variable {k : Type} [Field k] {L : Line k}
open PowerSeries Arith Filter
open scoped Classical Topology
public structure Transfer (A : Cover L) where
  u : Bool → Fin A.deg → A
  dual {E : Type} [Field E] [IsAlgClosed E] (ι : k →+* E) {x : E}
      (hx : L.d.eval₂ ι x ≠ 0) (b : Bool) (i j : Fin A.deg) :
    ∑ p : A.Fiber ι x, p.val (u b i) * p.val (u (!b) j) = if i = j then 1 else 0
namespace Transfer
variable {A : Cover L} (T : A.Transfer)
section Ring
variable {R : Type} [CommRing R] {ι : k →+* R}
public def K (b : Bool) (p q : A.Pt ι) : R :=
  ∑ i, p (T.u b i) * q (T.u (!b) i)
theorem K_swap (b : Bool) (p q : A.Pt ι) :
    T.K b p q = T.K (!b) q p := by
  simp [K, mul_comm]
public def series (b : Bool) (p q : A.Pt ι) : PowerSeries R :=
  ∑ i, A.taylor p (T.u b i) * C (q (T.u (!b) i))
theorem coeff_series (b : Bool) (p q : A.Pt ι) (n : ℕ) :
    coeff n (T.series b p q) =
      ∑ i, p (A.hasse n (T.u b i)) * q (T.u (!b) i) := by
  simp [series, coeff_taylor]
@[simp]
theorem constantCoeff_series (b : Bool) (p q : A.Pt ι) :
    constantCoeff (T.series b p q) = T.K b p q := by
  simpa [K] using T.coeff_series b p q 0
variable {R' : Type} [CommRing R'] (σ : R →+* R') {ι' : k →+* R'}
theorem map_K_of (b : Bool) (p q : A.Pt ι) (p' q' : A.Pt ι')
    (hp : ∀ a, σ (p a) = p' a) (hq : ∀ a, σ (q a) = q' a) :
    σ (T.K b p q) = T.K b p' q' := by
  simp [K, hp, hq]
theorem map_K (b : Bool) (p q : A.Pt ι) :
    σ (T.K b p q) = T.K b (p.map σ) (q.map σ) :=
  T.map_K_of σ b p q _ _ (fun _ => rfl) (fun _ => rfl)
theorem map_series_of (b : Bool) (p q : A.Pt ι) (p' q' : A.Pt ι')
    (hp : ∀ a, σ (p a) = p' a) (hq : ∀ a, σ (q a) = q' a) :
    PowerSeries.map σ (T.series b p q) = T.series b p' q' := by
  ext
  simp [coeff_series, hp, hq]
theorem map_series (b : Bool) (p q : A.Pt ι) :
    PowerSeries.map σ (T.series b p q) = T.series b (p.map σ) (q.map σ) :=
  T.map_series_of σ b p q _ _ (fun _ => rfl) (fun _ => rfl)
end Ring
section Point
variable {E : Type} [Field E] [IsAlgClosed E] {ι : k →+* E} {x : E}
public def evalMat (b : Bool) (ι : k →+* E) (x : E) : Matrix (A.Fiber ι x) (Fin A.deg) E :=
  Matrix.of fun p i => p.val (T.u b i)
theorem transpose_mul_evalMat (b : Bool) (hx : L.d.eval₂ ι x ≠ 0) :
    (T.evalMat b ι x).transpose * T.evalMat (!b) ι x = 1 := by
  ext i j
  rw [Matrix.one_apply]
  exact T.dual _ hx b i j
theorem evalMat_mul_transpose (b : Bool) (hx : L.d.eval₂ ι x ≠ 0) :
    T.evalMat b ι x * (T.evalMat (!b) ι x).transpose = 1 := by
  rw [Matrix.mul_eq_one_comm_of_equiv (Fintype.equivFinOfCardEq (A.card_fiber hx))]
  simpa using T.transpose_mul_evalMat (!b) hx
theorem K_same (b : Bool) (p q : A.Fiber ι x) :
    T.K b p.val q.val = if p = q then 1 else 0 := by
  have hx := (A.eval_isUnit p.val).ne_zero
  rw [p.property] at hx
  change (T.evalMat b ι x * (T.evalMat (!b) ι x).transpose) p q = _
  rw [T.evalMat_mul_transpose b hx, Matrix.one_apply]
theorem sum_K_K (b : Bool) (hx : L.d.eval₂ ι x ≠ 0) (p r : A.Pt ι) :
    ∑ q : A.Fiber ι x, T.K b p q.val * T.K b q.val r = T.K b p r := by
  let l : Matrix Unit (Fin A.deg) E := Matrix.of fun _ i => p (T.u b i)
  let m : Matrix (Fin A.deg) Unit E := Matrix.of fun i _ => r (T.u (!b) i)
  have hinv := T.transpose_mul_evalMat (!b) hx
  rw [Bool.not_not] at hinv
  change ((l * (T.evalMat (!b) ι x).transpose) * (T.evalMat b ι x * m)) () () =
    (l * m) () ()
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ m, hinv, Matrix.one_mul]
theorem sum_slot (b : Bool) (hx : L.d.eval₂ ι x ≠ 0) {y : E} (p r : A.Fiber ι y) :
    ∑ q : A.Fiber ι x, T.K b p.val q.val * T.K (!b) r.val q.val =
      if p = r then 1 else 0 := by
  simp_rw [K_swap T (!b) r.val, Bool.not_not]
  rw [T.sum_K_K b hx, K_same]
theorem sum_sheet (b : Bool) (hx : L.d.eval₂ ι x ≠ 0) {y : E} (p r : A.Fiber ι y) :
    ∑ q : A.Fiber ι x, T.K b q.val p.val * T.K (!b) q.val r.val =
      if p = r then 1 else 0 := by
  simp_rw [K_swap T b _ p.val]
  rw [T.sum_K_K (!b) hx, K_same]
end Point
section Complex
variable {ι : k →+* ℂ} {p : ℂ → A.Pt ι} {x : ℂ}
theorem analyticAt_K (hp : ∀ a, AnalyticAt ℂ (fun z => p z a) x)
    (b : Bool) (q : A.Pt ι) :
    AnalyticAt ℂ (fun z => T.K b (p z) q) x := by
  unfold K
  fun_prop
theorem taylorSeries_K (hz : ∀ᶠ z in 𝓝 x, A.z (p z) = z)
    (hp : ∀ a, AnalyticAt ℂ (fun z => p z a) x) (b : Bool) (q : A.Pt ι) :
    taylorSeries x (fun z => T.K b (p z) q) = T.series b (p x) q := by
  unfold K series
  rw [taylorSeries_fun_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [taylorSeries_fun_mul (hp _) analyticAt_const, taylorSeries_const,
      A.taylorSeries_eq_taylor hz hp]
  · exact fun i _ => (hp _).mul analyticAt_const
end Complex
public abbrev Idx (A : Cover L) (ρ : k →+* qbar) (a : k) (Z : Finset qbar) (m : ℕ) :=
  (Σ x : Z, A.Fiber ρ x.val) × A.Fiber ρ (ρ a) × Bool × Fin (m+1)
public def coeffs (ρ : k →+* qbar) (a : k) (Z : Finset qbar) (m : ℕ) :
    Idx A ρ a Z m → qbar
  | (⟨_,p⟩,q,b,i) => coeff i.val (T.series b p.val q.val)
theorem coeff_mem (ρ : k →+* qbar) (a : k) (Z : Finset qbar) (m : ℕ)
    (b : Bool) (p : A.Pt ρ) (hp : A.z p ∈ Z) (q : A.Fiber ρ (ρ a))
    (i : ℕ) (hi : i ≤ m) :
    coeff i (T.series b p q.val) ∈ Set.range (T.coeffs ρ a Z m) :=
  ⟨(⟨⟨_,hp⟩, ⟨p,rfl⟩⟩, q, b, ⟨i, Nat.lt_succ_iff.mpr hi⟩), rfl⟩
public structure Controlled (ρ : k →+* qbar) (a : k) (Z : Finset qbar) (c g : ℕ) (H : ℝ) : Prop where
  height (m : ℕ) :
    affineHeight (T.coeffs ρ a Z m) ≤ H + (c : ℝ) * m * Real.log (A.deg + g + 2)
  arch (ι : k →+* ℂ) (b : Bool) (p : A.Pt ι) (q : A.Fiber ι (ι a))
      {R : ℝ} (hR : 0 ≤ R)
      (hp : ‖A.z p‖ ≤ Real.exp R)
      (hd : ∀ z ∈ L.poles ι, Real.exp (-R) ≤ ‖A.z p - z‖) :
    ‖T.K b p q.val‖ ≤ Real.exp (H + (c : ℝ) * R)
end Transfer
public def HasTransfer (Q : Prop) : Prop :=
  ∀ {k : Type} [Field k] [NumberField k]
    (L : Line k) (ρ : k →+* qbar) (a : k) (_ : L.d.eval a ≠ 0) (Z : Finset qbar),
  ∃ c : ℕ, 1 ≤ c ∧ ∀ {A T : Cover L}, A.SplitBy T → T.Regular →
    ∃ H : ℝ, 1 ≤ H ∧ (Q → H ≤ (A.deg + T.deg + 2 : ℝ) ^ c) ∧
      ∃ K : A.Transfer, K.Controlled ρ a Z c T.deg H
theorem HasTransfer.mono {Q Q' : Prop} (h : HasTransfer Q) (imp : Q' → Q) :
    HasTransfer Q' := by
  intro k _ _ L ρ a ha Z
  obtain ⟨c,hc,h⟩ := h L ρ a ha Z
  refine ⟨c,hc,fun hs hT => ?_⟩
  obtain ⟨H,hH,hb,k⟩ := h hs hT
  exact ⟨H,hH,hb ∘ imp,k⟩
public abbrev HasTransferQual : Prop := HasTransfer False
public abbrev HasTransferQuant : Prop := HasTransfer True
end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Basic ===
section
section
noncomputable section
namespace LaurentSeries
scoped instance (priority := high) _mtInst_hahnAlg {Γ R S : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ] [CommSemiring R] [CommSemiring S] [Algebra S R] : Algebra S (HahnSeries Γ R) := HahnSeries.instAlgebra
end LaurentSeries
namespace LaurentSeries
open scoped PowerSeries
open HahnSeries
variable {R S T K : Type*} [CommRing R] [CommRing S] [CommRing T] [Field K]
section Algebra
open scoped Polynomial RatFunc
scoped instance [Algebra S R] : IsScalarTower S R⟦X⟧ R⸨X⸩ :=
  .of_algebraMap_eq fun s => ((ofPowerSeriesAlg ℤ S).commutes s).symm
scoped instance : IsScalarTower R[X] R⟦X⟧ R⸨X⸩ :=
  .of_algebraMap_eq fun _ => rfl
scoped instance [Algebra S R] : IsScalarTower S R[X] R⸨X⸩ :=
  .of_algebraMap_eq fun s =>
    show C (algebraMap S R s) =
      (ofPowerSeries ℤ R) (Polynomial.C (algebraMap S R s) : R[X]) from by
        rw [Polynomial.coe_C, ofPowerSeries_C]
scoped instance [Algebra S K] : IsScalarTower S K⟮X⟯ K⸨X⸩ :=
  .to₁₃₄ S K[X] K⟮X⟯ K⸨X⸩
scoped instance : FaithfulSMul R R⸨X⸩ :=
  (faithfulSMul_iff_algebraMap_injective ..).mpr C_injective
scoped instance [CharZero R] : CharZero R⸨X⸩ :=
  charZero_of_injective_ringHom (C_injective (R := R))
scoped instance (p : ℕ) [CharP R p] : CharP R⸨X⸩ p :=
  charP_of_injective_ringHom (C_injective (R := R)) _
end Algebra
public def HasOrder (x : R⸨X⸩) (n : ℤ) : Prop := (n : WithTop ℤ) ≤ x.orderTop
variable {x y : R⸨X⸩} {m n : ℤ}
lemma hasOrder_iff : HasOrder x n ↔ ∀ i, i < n → x.coeff i = 0 := by
  simp only [HasOrder, le_orderTop_iff_forall, WithTop.coe_lt_coe]
lemma HasOrder.coeff_eq_zero (hx : HasOrder x n) {i : ℤ} (h : i < n) :
    x.coeff i = 0 := hasOrder_iff.mp hx i h
lemma HasOrder.le (hx : HasOrder x n) {i : ℤ} (hi : x.coeff i ≠ 0) :
    n ≤ i := le_of_not_gt fun h => hi (hx.coeff_eq_zero h)
lemma HasOrder.mono (hx : HasOrder x n) (h : m ≤ n) :
    HasOrder x m := (WithTop.coe_le_coe.mpr h).trans hx
lemma hasOrder_iff_of_ne_zero (hx : x ≠ 0) :
    HasOrder x n ↔ n ≤ x.order := by
  rw [HasOrder, ← order_eq_orderTop_of_ne_zero hx, WithTop.coe_le_coe]
lemma hasOrder_order (x : R⸨X⸩) : HasOrder x x.order :=
  hasOrder_iff.mpr fun _ => coeff_eq_zero_of_lt_order
lemma exists_forall_hasOrder {ι : Type*} [Finite ι] (f : ι → R⸨X⸩) :
    ∃ n, ∀ i, HasOrder (f i) n := by
  obtain ⟨n, h⟩ := (Set.finite_range fun i => (f i).order).bddBelow
  exact ⟨n, fun i => (hasOrder_order _).mono (h (Set.mem_range_self i))⟩
lemma eq_zero_of_forall_hasOrder (h : ∀ n, HasOrder x n) : x = 0 := by
  ext i; exact (h (i+1)).coeff_eq_zero (by omega)
@[simp]
lemma hasOrder_zero (n : ℤ) : HasOrder (0 : R⸨X⸩) n := by
  simp [HasOrder]
lemma hasOrder_single (n : ℤ) (r : R) : HasOrder (single n r) n :=
  orderTop_single_le
lemma hasOrder_C (r : R) : HasOrder (C r) 0 :=
  hasOrder_single 0 r
lemma hasOrder_one : HasOrder (1 : R⸨X⸩) 0 :=
  hasOrder_C 1
lemma HasOrder.add (hx : HasOrder x n) (hy : HasOrder y n) :
    HasOrder (x+y) n :=
  le_trans (le_min hx hy) min_orderTop_le_orderTop_add
lemma HasOrder.neg (hx : HasOrder x n) : HasOrder (-x) n := by
  rwa [HasOrder, orderTop_neg]
lemma HasOrder.sub (hx : HasOrder x n) (hy : HasOrder y n) :
    HasOrder (x-y) n := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg
lemma HasOrder.mul (hx : HasOrder x m) (hy : HasOrder y n) :
    HasOrder (x*y) (m+n) := by
  rw [HasOrder, WithTop.coe_add]
  exact (add_le_add hx hy).trans orderTop_add_le_mul
lemma HasOrder.pow (hx : HasOrder x n) (k : ℕ) :
    HasOrder (x ^ k) (k * n) := by
  induction k with
  | zero => simpa using (hasOrder_one (R := R))
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hx
lemma HasOrder.smul {α : Type*} [SMulZeroClass α R]
    (hx : HasOrder x n) (r : α) : HasOrder (r • x) n :=
  le_trans hx (orderTop_le_orderTop_smul ..)
lemma hasOrder_sum {ι : Type*} {s : Finset ι} {f : ι → R⸨X⸩}
    (h : ∀ i ∈ s, HasOrder (f i) n) : HasOrder (∑ i ∈ s, f i) n :=
  Finset.sum_induction f (HasOrder · n) (fun _ _ hx hy => hx.add hy) (hasOrder_zero _) h
lemma hasOrder_prod {ι : Type*} {s : Finset ι} {f : ι → R⸨X⸩} {g : ι → ℤ}
    (h : ∀ i ∈ s, HasOrder (f i) (g i)) :
    HasOrder (∏ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (hasOrder_one (R := R))
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    simp only [Finset.forall_mem_insert] at h
    exact h.1.mul (ih h.2)
lemma HasOrder.coeff_mul (hx : HasOrder x m) (hy : HasOrder y n) (i : ℤ) :
    (x*y).coeff i = ∑ j ∈ Finset.Icc m (i-n), x.coeff j * y.coeff (i-j) := by
  let e : ℤ ↪ (ℤ × ℤ) := ⟨fun j => (j,i-j), fun _ _ h => congrArg Prod.fst h⟩
  rw [HahnSeries.coeff_mul, Finset.sum_subset (s₂ := (Finset.Icc m (i-n)).map e), Finset.sum_map]
  · rfl
  · rintro ⟨j,k⟩ h
    obtain ⟨hj,hk,he⟩ := Finset.mem_antidiagonal.mp h
    have hk' := hy.le hk
    exact Finset.mem_map.mpr ⟨j, Finset.mem_Icc.mpr ⟨hx.le hj, by omega⟩,
      Prod.ext rfl (show i-j = k by omega)⟩
  · intro p hp h
    obtain ⟨j,-,rfl⟩ := Finset.mem_map.mp hp
    by_contra hn
    exact h (Finset.mem_antidiagonal.mpr
      ⟨left_ne_zero_of_mul hn, right_ne_zero_of_mul hn, add_sub_cancel ..⟩)
lemma HasOrder.coeff_mul_add (hx : HasOrder x m) (hy : HasOrder y n) :
    (x*y).coeff (m+n) = x.coeff m * y.coeff n := by
  simp [hx.coeff_mul hy]
@[simp]
lemma hasOrder_coe (f : R⟦X⟧) : HasOrder (f : R⸨X⸩) 0 :=
  hasOrder_iff.mpr fun i hi => by rw [PowerSeries.coeff_coe, if_pos hi]
public def regularPart (x : R⸨X⸩) : R⟦X⟧ :=
  PowerSeries.mk fun n => x.coeff n
@[simp]
lemma coeff_regularPart (x : R⸨X⸩) (n : ℕ) :
    PowerSeries.coeff n (regularPart x) = x.coeff n :=
  PowerSeries.coeff_mk ..
@[simp]
lemma constantCoeff_regularPart (x : R⸨X⸩) :
    PowerSeries.constantCoeff (regularPart x) = x.coeff 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_regularPart, Nat.cast_zero]
@[simp]
lemma regularPart_coe (f : R⟦X⟧) : regularPart (f : R⸨X⸩) = f := by
  ext i; rw [coeff_regularPart, coeff_coe_powerSeries]
lemma HasOrder.coe_regularPart (hx : HasOrder x 0) :
    (regularPart x : R⸨X⸩) = x := by
  ext i; rw [PowerSeries.coeff_coe]; split
  · exact (hx.coeff_eq_zero ‹_›).symm
  · rw [coeff_regularPart, Int.natAbs_of_nonneg (by omega)]
lemma hasOrder_zero_iff :
    HasOrder x 0 ↔ ∃ f : R⟦X⟧, (f : R⸨X⸩) = x :=
  ⟨fun h => ⟨_, h.coe_regularPart⟩, by rintro ⟨f,rfl⟩; exact hasOrder_coe _⟩
lemma HasOrder.exists_coe_eq (hx : HasOrder x 0) :
    ∃ f : R⟦X⟧, (f : R⸨X⸩) = x :=
  hasOrder_zero_iff.mp hx
lemma hasOrder_single_one_mul_iff :
    HasOrder (single m 1 * x) n ↔ HasOrder x (n-m) := by
  constructor
  · intro h
    have := (hasOrder_single (-m) 1).mul h
    rw [← mul_assoc, single_mul_single, neg_add_cancel, one_mul,
        show single (0:ℤ) (1:R) = 1 from rfl, one_mul] at this
    exact this.mono (by omega)
  · intro h
    exact ((hasOrder_single _ _).mul h).mono (by omega)
lemma HasOrder.exists_single_mul_eq (hx : HasOrder x m) :
    ∃ f : R⟦X⟧, single m 1 * (f : R⸨X⸩) = x := by
  obtain ⟨f,h⟩ := (((hasOrder_single (-m) 1).mul hx).mono (m := 0) (by omega)).exists_coe_eq
  exact ⟨f, by rw [h, ← mul_assoc]; simp⟩
lemma isUnit_single_one (m : ℤ) : IsUnit (single m (1:R)) :=
  IsUnit.of_mul_eq_one (single (-m) 1) (by simp)
lemma HasOrder.isUnit (hx : HasOrder x m) (hu : IsUnit (x.coeff m)) :
    IsUnit x := by
  obtain ⟨f,rfl⟩ := hx.exists_single_mul_eq
  rw [coeff_single_mul, one_mul, sub_self, ← Nat.cast_zero, coeff_coe_powerSeries,
      PowerSeries.coeff_zero_eq_constantCoeff] at hu
  exact (isUnit_single_one m).mul ((PowerSeries.isUnit_iff_constantCoeff.mpr hu).map _)
public def mkOfBound (a : ℤ → R) (n : ℤ) (h : ∀ i < n, a i = 0) : R⸨X⸩ :=
  ofSuppBddBelow a ⟨n, fun _ hi => le_of_not_gt fun h' => hi (h _ h')⟩
@[simp]
lemma coeff_mkOfBound (a : ℤ → R) (n : ℤ) (h) (i : ℤ) :
    (mkOfBound a n h).coeff i = a i := rfl
lemma hasOrder_mkOfBound (a : ℤ → R) (n : ℤ) (h) :
    HasOrder (mkOfBound a n h) n := hasOrder_iff.mpr h
variable (f : R →+* S)
private lemma hasOrder_map (hx : HasOrder x m) : HasOrder (x.map f) m :=
  hasOrder_iff.mpr fun i hi =>
    show f (x.coeff i) = 0 by rw [hx.coeff_eq_zero hi, map_zero]
public def mapHom (f : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun x := x.map f
  map_zero' := by ext; exact map_zero f
  map_add' x y := by ext; exact map_add f _ _
  map_one' := by
    ext i
    change f ((1 : R⸨X⸩).coeff i) = _
    simp [coeff_one, apply_ite f]
  map_mul' x y := by
    have hx := hasOrder_order x
    have hy := hasOrder_order y
    ext i
    change f ((x*y).coeff i) = _
    rw [hx.coeff_mul hy, map_sum, (hasOrder_map f hx).coeff_mul (hasOrder_map f hy)]
    exact Finset.sum_congr rfl fun _ _ => map_mul f _ _
@[simp]
lemma coeff_mapHom (x : R⸨X⸩) (i : ℤ) :
    (mapHom f x).coeff i = f (x.coeff i) := rfl
@[simp]
lemma mapHom_single (i : ℤ) (r : R) :
    mapHom f (single i r) = single i (f r) := by
  ext; rw [coeff_mapHom, coeff_single, coeff_single]; split <;> simp
lemma mapHom_C (r : R) : mapHom f (C r) = C (f r) :=
  mapHom_single ..
lemma mapHom_algebraMap (r : R) :
    mapHom f (algebraMap R R⸨X⸩ r) = algebraMap S S⸨X⸩ (f r) :=
  mapHom_C ..
lemma mapHom_coe (g : R⟦X⟧) :
    mapHom f (g : R⸨X⸩) = PowerSeries.map f g := by
  ext; rw [coeff_mapHom, PowerSeries.coeff_coe, PowerSeries.coeff_coe]; split
  · exact map_zero _
  · exact (PowerSeries.coeff_map ..).symm
lemma mapHom_comp (g : S →+* T) (x : R⸨X⸩) :
    mapHom (g.comp f) x = mapHom g (mapHom f x) := rfl
@[simp]
lemma mapHom_id (x : R⸨X⸩) : mapHom (RingHom.id R) x = x := rfl
lemma HasOrder.mapHom (hx : HasOrder x n) : HasOrder (mapHom f x) n :=
  hasOrder_map f hx
variable {f}
lemma mapHom_injective (hf : Function.Injective f) :
    Function.Injective (mapHom f) := by
  intro x y h; ext
  apply hf
  rw [← coeff_mapHom, ← coeff_mapHom, h]
lemma hasOrder_mapHom_iff (hf : Function.Injective f) :
    HasOrder (mapHom f x) n ↔ HasOrder x n := by
  simp [hasOrder_iff, map_eq_zero_iff f hf]
lemma HasOrder.exists_mapHom {y : S⸨X⸩} (hy : HasOrder y n)
    (h : ∀ i, y.coeff i ∈ Set.range f) :
    ∃ x, HasOrder x n ∧ LaurentSeries.mapHom f x = y := by
  choose a ha using h
  refine ⟨mkOfBound (fun i => if i < n then 0 else a i) n (fun _ h => if_pos h),
    hasOrder_mkOfBound .., ?_⟩
  ext i
  rw [coeff_mapHom, coeff_mkOfBound]; split
  · rw [map_zero, hy.coeff_eq_zero ‹_›]
  · exact ha i
lemma mem_range_mapHom {y : S⸨X⸩} :
    y ∈ Set.range (mapHom f) ↔ ∀ i, y.coeff i ∈ Set.range f := by
  constructor
  · rintro ⟨x,rfl⟩ i; exact ⟨x.coeff i, rfl⟩
  · intro h
    obtain ⟨x, -, hx⟩ := (hasOrder_order y).exists_mapHom h
    exact ⟨x,hx⟩
lemma mapHom_surjective (hf : Function.Surjective f) :
    Function.Surjective (mapHom f) :=
  fun _ => mem_range_mapHom.mpr fun _ => hf _
public def mapAlgHom [Algebra T R] [Algebra T S] (φ : R →ₐ[T] S) :
    R⸨X⸩ →ₐ[T] S⸨X⸩ where
  __ := mapHom φ.toRingHom
  commutes' r := (mapHom_C _ (algebraMap T R r)).trans (congrArg C (φ.commutes r))
@[simp]
lemma mapAlgHom_apply [Algebra T R] [Algebra T S] (φ : R →ₐ[T] S) (x : R⸨X⸩) :
    mapAlgHom φ x = mapHom φ.toRingHom x := rfl
public def expand (e : ℕ+) : R⸨X⸩ →ₐ[R] R⸨X⸩ :=
  embDomainAlgHom (.mulLeft (e : ℤ))
    (mul_right_injective₀ (by positivity : (e : ℤ) ≠ 0))
    (fun _ _ => mul_le_mul_iff_right₀ (by positivity : 0 < (e : ℤ)))
variable (e d : ℕ+)
@[simp]
lemma coeff_expand_mul (x : R⸨X⸩) (i : ℤ) :
    (expand e x).coeff ((e : ℤ) * i) = x.coeff i := by
  unfold expand; exact embDomain_coeff
lemma coeff_expand_of_not_dvd (x : R⸨X⸩) {i : ℤ} (hi : ¬ (e : ℤ) ∣ i) :
    (expand e x).coeff i = 0 := by
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨j,h⟩
  exact hi ⟨j,h.symm⟩
lemma coeff_expand (x : R⸨X⸩) (i : ℤ) :
    (expand e x).coeff i = if (e : ℤ) ∣ i then x.coeff (i / (e : ℤ)) else 0 := by
  split
  · rename_i h; obtain ⟨j,rfl⟩ := h
    rw [coeff_expand_mul, Int.mul_ediv_cancel_left _ (by positivity)]
  · exact coeff_expand_of_not_dvd e x ‹_›
@[simp]
lemma expand_single (i : ℤ) (r : R) :
    expand e (single i r) = single ((e : ℤ)*i) r :=
  embDomain_single
lemma expand_C (r : R) : expand e (C r) = C r :=
  (expand e).commutes r
lemma expand_injective : Function.Injective (expand (R := R) e) :=
  embDomain_injective
lemma orderTop_expand (x : R⸨X⸩) :
    (expand e x).orderTop = WithTop.map ((e : ℤ) * ·) x.orderTop :=
  orderTop_embDomain
lemma order_expand (x : R⸨X⸩) :
    (expand e x).order = (e : ℤ) * x.order := by
  by_cases hx : x = 0
  · simp [hx]
  have hx' := (map_ne_zero_iff _ (expand_injective e)).mpr hx
  apply WithTop.coe_injective
  rw [order_eq_orderTop_of_ne_zero hx', orderTop_expand, ← order_eq_orderTop_of_ne_zero hx,
      WithTop.map_coe]
lemma hasOrder_expand_iff :
    HasOrder (expand e x) ((e : ℤ)*n) ↔ HasOrder x n := by
  by_cases hx : x = 0
  · simp [hx]
  have hx' := (map_ne_zero_iff _ (expand_injective e)).mpr hx
  rw [hasOrder_iff_of_ne_zero hx', hasOrder_iff_of_ne_zero hx, order_expand,
    mul_le_mul_iff_right₀ (by positivity : 0 < (e : ℤ))]
lemma HasOrder.expand (hx : HasOrder x n) :
    HasOrder (expand e x) ((e : ℤ)*n) :=
  (hasOrder_expand_iff _).mpr hx
@[simp]
lemma expand_one (x : R⸨X⸩) : expand 1 x = x := by
  ext; simp [coeff_expand]
lemma expand_mul (x : R⸨X⸩) : expand (e*d) x = expand e (expand d x) := by
  have h : ((e*d:ℕ+) : ℤ) = (e:ℤ)*(d:ℤ) := by simp
  ext i
  by_cases hi : ((e*d:ℕ+) : ℤ) ∣ i
  · obtain ⟨j,rfl⟩ := hi
    rw [coeff_expand_mul, h, mul_assoc, coeff_expand_mul, coeff_expand_mul]
  rw [coeff_expand_of_not_dvd _ _ hi]
  by_cases hi' : (e:ℤ) ∣ i
  · obtain ⟨j,rfl⟩ := hi'
    rw [coeff_expand_mul, coeff_expand_of_not_dvd]
    rw [h] at hi
    exact fun hj => hi (mul_dvd_mul_left _ hj)
  · rw [coeff_expand_of_not_dvd _ _ hi']
lemma mapHom_expand (f : R →+* S) (x : R⸨X⸩) :
    mapHom f (expand e x) = expand e (mapHom f x) := by
  ext; rw [coeff_mapHom, coeff_expand, coeff_expand]
  split <;> simp
lemma expand_coe (g : R⟦X⟧) :
    expand e (g : R⸨X⸩) = PowerSeries.expand e e.pos.ne' g := by
  ext i
  by_cases hi : i < 0
  · rw [PowerSeries.coeff_coe, if_pos hi]
    exact ((hasOrder_coe g).expand e).coeff_eq_zero (by simpa)
  obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hi)
  rw [coeff_expand, ← Int.natCast_ediv, coeff_coe_powerSeries, coeff_coe_powerSeries,
      PowerSeries.coeff_expand]
  simp only [Int.natCast_dvd_natCast]
public def contract (e : ℕ+) (x : R⸨X⸩) : R⸨X⸩ :=
  mkOfBound (fun i => x.coeff ((e : ℤ)*i)) (min 0 x.order) (by
    intro i hi
    obtain ⟨hi0,hix⟩ := lt_min_iff.mp hi
    apply coeff_eq_zero_of_lt_order
    have he : 1 ≤ (e : ℤ) := by have := e.pos; omega
    exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonpos_right he hi0.le) hix)
@[simp]
lemma coeff_contract (x : R⸨X⸩) (i : ℤ) :
    (contract e x).coeff i = x.coeff ((e : ℤ)*i) := rfl
@[simp]
lemma contract_expand (x : R⸨X⸩) : contract e (expand e x) = x := by
  ext; rw [coeff_contract, coeff_expand_mul]
lemma mem_range_expand :
    x ∈ Set.range (expand e) ↔ ∀ i, ¬ (e : ℤ) ∣ i → x.coeff i = 0 := by
  constructor
  · rintro ⟨x,rfl⟩ i; exact coeff_expand_of_not_dvd e x
  · intro h
    refine ⟨contract e x, ?_⟩
    ext i; rw [coeff_expand]
    split
    · rw [coeff_contract, Int.mul_ediv_cancel' ‹_›]
    · exact (h i ‹_›).symm
namespace RescaleAux
public def aux (u : Rˣ) (x : R⸨X⸩) : R⸨X⸩ :=
  mkOfBound (fun i => ↑(u ^ i) * x.coeff i) x.order
    (fun _ h => by rw [coeff_eq_zero_of_lt_order h, mul_zero])
lemma coeff_aux (u : Rˣ) (x : R⸨X⸩) (i : ℤ) :
    (aux u x).coeff i = ↑(u ^ i) * x.coeff i := rfl
lemma hasOrder_aux (u : Rˣ) (hx : HasOrder x n) :
    HasOrder (aux u x) n :=
  hasOrder_iff.mpr fun _ h => by rw [coeff_aux, hx.coeff_eq_zero h, mul_zero]
lemma aux_C (u : Rˣ) (r : R) : aux u (C r) = C r := by
  ext i; rw [coeff_aux, C_apply, coeff_single]
  split <;> simp [*]
end RescaleAux
open RescaleAux in
public def rescale (u : Rˣ) : R⸨X⸩ →ₐ[R] R⸨X⸩ where
  toFun := aux u
  map_zero' := by ext; rw [coeff_aux, coeff_zero, mul_zero]
  map_one' := aux_C u 1
  map_add' _ _ := by ext; simp only [coeff_add, coeff_aux, mul_add]
  commutes' := aux_C u
  map_mul' x y := by
    have hx := hasOrder_order x
    have hy := hasOrder_order y
    ext i
    rw [coeff_aux, hx.coeff_mul hy, (hasOrder_aux u hx).coeff_mul (hasOrder_aux u hy),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_aux, coeff_aux, mul_mul_mul_comm _ (x.coeff j), ← Units.val_mul,
      ← zpow_add, add_sub_cancel]
variable (u v : Rˣ)
@[simp]
lemma coeff_rescale (x : R⸨X⸩) (i : ℤ) :
    (rescale u x).coeff i = ↑(u ^ i) * x.coeff i := rfl
@[simp]
lemma rescale_single (i : ℤ) (r : R) :
    rescale u (single i r) = single i (↑(u ^ i) * r) := by
  ext; rw [coeff_rescale, coeff_single, coeff_single]
  split <;> simp [*]
lemma rescale_C (r : R) : rescale u (C r) = C r :=
  (rescale u).commutes r
@[simp]
lemma hasOrder_rescale_iff : HasOrder (rescale u x) n ↔ HasOrder x n := by
  simp only [hasOrder_iff, coeff_rescale, Units.mul_right_eq_zero]
lemma HasOrder.rescale (hx : HasOrder x n) : HasOrder (rescale u x) n :=
  RescaleAux.hasOrder_aux u hx
@[simp]
lemma rescale_one (x : R⸨X⸩) : rescale 1 x = x := by
  ext; simp
lemma rescale_mul (x : R⸨X⸩) :
    rescale (u*v) x = rescale u (rescale v x) := by
  ext; simp [mul_zpow, mul_assoc]
public def rescaleEquiv (u : Rˣ) : R⸨X⸩ ≃ₐ[R] R⸨X⸩ where
  __ := rescale u
  invFun := rescale u⁻¹
  left_inv x := by change rescale u⁻¹ (rescale u x) = x; simp [← rescale_mul]
  right_inv x := by change rescale u (rescale u⁻¹ x) = x; simp [← rescale_mul]
@[simp]
lemma rescaleEquiv_apply (x : R⸨X⸩) :
    rescaleEquiv u x = rescale u x := rfl
@[simp]
lemma rescaleEquiv_symm : (rescaleEquiv u).symm = rescaleEquiv u⁻¹ :=
  AlgEquiv.ext fun _ => rfl
lemma rescale_injective : Function.Injective (rescale u) :=
  (rescaleEquiv u).injective
lemma rescale_coe (g : R⟦X⟧) :
    rescale u (g : R⸨X⸩) = PowerSeries.rescale (u : R) g := by
  ext i
  rw [coeff_rescale, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split
  · rw [mul_zero]
  · rw [PowerSeries.coeff_rescale, ← Units.val_pow_eq_pow_val, ← zpow_natCast,
        Int.natAbs_of_nonneg (by omega)]
lemma rescale_expand (x : R⸨X⸩) :
    rescale u (expand e x) = expand e (rescale (u ^ (e : ℕ)) x) := by
  ext i
  rw [coeff_rescale, coeff_expand, coeff_expand]
  split
  · rw [coeff_rescale, ← zpow_natCast, ← zpow_mul, Int.mul_ediv_cancel' ‹_›]
  · rw [mul_zero]
lemma mapHom_rescale (f : R →+* S) (x : R⸨X⸩) :
    mapHom f (rescale u x) = rescale (Units.map (f : R →* S) u) (mapHom f x) := by
  ext; rw [coeff_mapHom, coeff_rescale, map_mul, coeff_rescale, ← map_zpow]
  rfl
end LaurentSeries
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Puiseux ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.Puiseux
open PowerSeries Function
open scoped LaurentSeries
private lemma mulAux {S : Type*} [CommRing S] (a x b y s : S) :
    (a+s*x)*(b+s*y) = a*b + s*(a*y + x*(b+s*y)) := by ring
theorem exists_expansion {k R : Type*} [CommRing k] [CommRing R] (i : k →+* R)
    (r : R →+* k) (hri : ∀ a, r (i a) = a)
    {t : R} (ht : IsLeftRegular t) (hr : ∀ x, r x = 0 ↔ t ∣ x) :
    ∃ f : R →+* k⟦X⟧, (∀ a, f (i a) = C a) ∧ (∀ x, constantCoeff (f x) = r x) ∧ f t = X := by
  have h (x : R) : ∃ y, x = i (r x) + t * y := by
    obtain ⟨y, hy⟩ := (hr (x - i (r x))).mp (by rw [map_sub, hri, sub_self])
    exact ⟨y, by rw [← hy, add_sub_cancel]⟩
  have decomp (x : R) : ∃ a y, x = i a + t * y := ⟨r x, h x⟩
  choose D hD using h
  let f (x : R) := mk fun n => r (D^[n] x)
  have cc (x : R) : constantCoeff (f x) = r x :=
    by rw [← coeff_zero_eq_constantCoeff, coeff_mk, iterate_zero_apply]
  have step (a : k) (x : R) : f (i a + t * x) = C a + X * f x := by
    have rt : r (i a + t * x) = a :=
      by rw [map_add, hri, (hr _).mpr (dvd_mul_right t x), add_zero]
    have d : x = D (i a + t * x) := by
      have := hD (i a + t * x)
      rw [rt] at this
      exact ht (add_left_cancel this)
    ext (_ | n)
    · simp [coeff_zero_eq_constantCoeff, cc, rt]
    · rw [coeff_mk, iterate_succ_apply, ← d, map_add, coeff_succ_X_mul, coeff_mk, coeff_C,
          if_neg (Nat.succ_ne_zero n), zero_add]
  have add (x y : R) : f (x+y) = f x + f y := by
    ext n; rw [map_add]
    induction n generalizing x y with
    | zero => rw [coeff_zero_eq_constantCoeff, cc, cc, cc, map_add]
    | succ n ih =>
      obtain ⟨a, x, rfl⟩ := decomp x
      obtain ⟨b, y, rfl⟩ := decomp y
      rw [add_add_add_comm, ← map_add, ← mul_add, step, step, step]
      simpa only [map_add, coeff_succ_X_mul, coeff_C, if_neg (Nat.succ_ne_zero n), zero_add]
        using ih x y
  have zero : f 0 = 0 := by simpa using add 0 0
  have const (a : k) : f (i a) = C a := by simpa [zero] using step a 0
  have one : f 1 = 1 := by simpa using const 1
  have mul (x y : R) : f (x*y) = f x * f y := by
    ext n
    induction n generalizing x y with
    | zero => rw [coeff_zero_eq_constantCoeff, map_mul, cc, cc, cc, map_mul]
    | succ n ih =>
      obtain ⟨a, x, rfl⟩ := decomp x
      obtain ⟨b, y, rfl⟩ := decomp y
      rw [step, step, mulAux, mulAux (C a), ← map_mul, step, map_mul]
      rw [map_add, map_add, coeff_succ_X_mul, coeff_succ_X_mul, add, map_add, map_add,
          ih, ih, const, step]
  refine ⟨{ toFun := f, map_zero' := zero, map_one' := one, map_add' := add,
            map_mul' := mul }, const, cc, ?_⟩
  change f t = X
  simpa [one] using step 0 1
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
theorem exists_root_unit {u : K⟦X⟧} (hu : IsUnit u) {n : ℕ} (hn : 0 < n) :
    ∃ v, IsUnit v ∧ v ^ n = u := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (constantCoeff u) hn
  have ha' : a ≠ 0 := by
    rintro rfl
    exact (hu.map constantCoeff).ne_zero (ha.symm.trans (zero_pow hn.ne'))
  obtain ⟨v, hv, h'⟩ := HenselianRing.is_henselian (I := Ideal.span {X})
    _ (Polynomial.monic_X_pow_sub_C u hn.ne') (C a)
    (by simp [Ideal.mem_span_singleton, X_dvd_iff, ha])
    (by
      apply IsUnit.map
      rw [isUnit_iff_constantCoeff, map_sub, Polynomial.derivative_X_pow]
      simp [ha', hn.ne'])
  rw [Ideal.mem_span_singleton, X_dvd_iff, map_sub, sub_eq_zero, constantCoeff_C] at h'
  exact ⟨v, by rw [isUnit_iff_constantCoeff, h']; exact ha'.isUnit,
    by simpa [Polynomial.IsRoot, sub_eq_zero] using hv⟩
open IsDiscreteValuationRing IsLocalRing in
theorem exists_expansion_dvr {D : Type*} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    (i : K →+* D) (r : D →+* K) (hri : ∀ a, r (i a) = a)
    {x : D} (hx0 : x ≠ 0) (hx : r x = 0) :
    ∃ (e : ℕ+) (g : D →+* K⟦X⟧), Injective g ∧ (∀ a, g (i a) = C a) ∧ g x = X ^ (e : ℕ) := by
  have hk := ker_eq_maximalIdeal r (fun a => ⟨_, hri a⟩)
  obtain ⟨t, ht⟩ := exists_irreducible D
  obtain ⟨f, hf, -, hft⟩ := exists_expansion i r hri (t := t)
    (mul_right_injective₀ ht.ne_zero)
    (fun _ => by rw [← RingHom.mem_ker, hk, ht.maximalIdeal_eq, Ideal.mem_span_singleton])
  obtain ⟨e, u, he⟩ := eq_unit_mul_pow_irreducible hx0 ht
  have he0 : 0 < e := Nat.pos_of_ne_zero (by
    rintro rfl; rw [he, pow_zero, mul_one] at hx
    exact (u.isUnit.map r).ne_zero hx)
  obtain ⟨v, hv, hve⟩ := exists_root_unit (u.isUnit.map f) he0
  obtain ⟨g, hg, -, hgX⟩ := exists_expansion C constantCoeff constantCoeff_C (t := v * X)
    (mul_right_injective₀ (mul_ne_zero hv.ne_zero X_ne_zero))
    (fun _ => by rw [← Ideal.mem_span_singleton, Ideal.span_singleton_mul_left_unit hv,
      Ideal.mem_span_singleton, X_dvd_iff])
  have h : g.comp f x = X ^ e := by
    rw [he, RingHom.comp_apply, map_mul f, map_pow, hft, ← hve, ← mul_pow, map_pow, hgX]
  refine ⟨⟨e, he0⟩, g.comp f, ?_, fun a => by rw [RingHom.comp_apply, hf, hg], h⟩
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra hn
  have hkm := eq_maximalIdeal (Ideal.IsPrime.isMaximal (RingHom.ker_isPrime _) hn)
  rw [← RingHom.mem_ker, hk, ← hkm, RingHom.mem_ker, h] at hx
  exact pow_ne_zero e X_ne_zero hx
omit [CharZero K] in
theorem extends_point {R : Type*} [CommRing R] (B : Type*) [CommRing B] [Algebra R B]
    [Algebra.IsIntegral R B] (h : Injective (algebraMap R B)) (f : R →+* K) :
    ∃ g : B →+* K, ∀ x, g (algebraMap R B x) = f x := by
  let P := RingHom.ker f
  have : P.IsPrime := RingHom.ker_isPrime f
  obtain ⟨Q, -, hQ, hQP⟩ := P.exists_ideal_over_prime_of_isIntegral (⊥ : Ideal B) (by
    change RingHom.ker _ ≤ _
    rw [(RingHom.injective_iff_ker_eq_bot _).mp h]
    exact bot_le)
  have : Q.LiesOver P := ⟨hQP.symm⟩
  let : Algebra (R ⧸ P) K := f.kerLift.toAlgebra
  have : Module.IsTorsionFree (R ⧸ P) K :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr f.kerLift_injective
  have : Module.IsTorsionFree (R ⧸ P) (B ⧸ Q) := Module.isTorsionFree_iff_algebraMap_injective.mpr (by intro a b hab; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a; obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b; change Ideal.Quotient.mk Q (algebraMap R B a) = Ideal.Quotient.mk Q (algebraMap R B b) at hab; rw [Ideal.Quotient.eq] at hab ⊢; exact hQP ▸ (show a - b ∈ Ideal.comap (algebraMap R B) Q by simpa [Ideal.mem_comap, map_sub] using hab))
  let g : (B ⧸ Q) →ₐ[R ⧸ P] K := IsAlgClosed.lift
  exact ⟨g.toRingHom.comp (Ideal.Quotient.mk Q), fun x => g.commutes (Ideal.Quotient.mk P x)⟩
theorem series_ext {R S : Type*} [CommRing R] [CommRing S] (f g : R⟦X⟧ →+* S⟦X⟧)
    (hC : ∀ a, f (C a) = g (C a)) (hX : f X = g X) (hg : X ∣ g X)
    (x : R⟦X⟧) : f x = g x := by
  have h (n : ℕ) : X ^ n ∣ f x - g x := by
    induction n generalizing x with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ n ih =>
      let a := constantCoeff x
      obtain ⟨y, hy⟩ : X ∣ x - C a := X_dvd_iff.mpr (by simp [a])
      rw [pow_succ', sub_eq_iff_eq_add.mp hy, map_add, map_add, hC, add_sub_add_right_eq_sub,
          map_mul, map_mul, hX, ← mul_sub]
      exact mul_dvd_mul hg (ih y)
  ext n
  have := X_pow_dvd_iff.mp (h (n+1)) n (Nat.lt_succ_self _)
  rwa [map_sub, sub_eq_zero] at this
theorem exists_expansion_integral (B : Type*) [CommRing B] [IsDedekindDomain B]
    [Algebra K⟦X⟧ B] [Algebra.IsIntegral K⟦X⟧ B] (hi : Injective (algebraMap K⟦X⟧ B)) :
    ∃ (e : ℕ+) (f : B →+* K⟦X⟧), Injective f ∧
      ∀ x, f (algebraMap K⟦X⟧ B x) = expand e e.pos.ne' x := by
  let i := algebraMap K⟦X⟧ B
  obtain ⟨r, hr⟩ := extends_point B hi constantCoeff
  let P := RingHom.ker r
  have : P.IsPrime := RingHom.ker_isPrime _
  have hx0 : i X ≠ 0 := (map_ne_zero_iff i hi).mpr X_ne_zero
  have hx : r (i X) = 0 := (hr X).trans constantCoeff_X
  have hp : P ≠ ⊥ := by
    intro h
    have : i X ∈ P := hx
    rw [h] at this; exact hx0 this
  let D := Localization.AtPrime P
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hp D
  let j := algebraMap B D
  have hj : Injective j := IsLocalization.injective D P.primeCompl_le_nonZeroDivisors
  let s : D →+* K := IsLocalization.lift (g := r)
    (fun y : P.primeCompl => isUnit_iff_ne_zero.mpr y.2)
  have hs (y) : s (j y) = r y := IsLocalization.lift_eq _ _
  obtain ⟨e, g, hg, hC, hX⟩ := exists_expansion_dvr (j.comp (i.comp C)) s
    (fun a => (hs _).trans ((hr _).trans (constantCoeff_C a)))
    ((map_ne_zero_iff j hj).mpr hx0) ((hs _).trans hx)
  refine ⟨e, g.comp j, hg.comp hj, series_ext ((g.comp j).comp i)
    (expand e e.pos.ne').toRingHom (fun a => (hC a).trans (expand_C ..).symm)
    (hX.trans (expand_X ..).symm) ?_⟩
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, expand_X]
  exact dvd_pow_self _ e.pos.ne'
theorem exists_expand_lift (K L : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    [Field L] [Algebra K⸨X⸩ L] [FiniteDimensional K⸨X⸩ L] :
    ∃ (e : ℕ+) (φ : L →+* K⸨X⸩), φ.comp (algebraMap K⸨X⸩ L) =
      (LaurentSeries.expand e).toRingHom := by
  let i := algebraMap K⟦X⟧ K⸨X⸩
  let j := algebraMap K⸨X⸩ L
  let : Algebra K⟦X⟧ L := (j.comp i).toAlgebra
  have : IsScalarTower K⟦X⟧ K⸨X⸩ L := .of_algebraMap_eq fun _ => rfl
  have hi : Injective i := IsFractionRing.injective ..
  let B := integralClosure K⟦X⟧ L
  have := IsIntegralClosure.isDedekindDomain K⟦X⟧ K⸨X⸩ L B
  have := IsIntegralClosure.isFractionRing_of_finite_extension K⟦X⟧ K⸨X⸩ L B
  have hb : Injective (algebraMap K⟦X⟧ B) :=
    fun _ _ h => hi (j.injective (congrArg (algebraMap B L) h))
  obtain ⟨e, g, hg, h⟩ := exists_expansion_integral B hb
  have hg' : Injective (i.comp g) := hi.comp hg
  refine ⟨e, IsFractionRing.lift hg', IsLocalization.ringHom_ext
    (nonZeroDivisors K⟦X⟧) (RingHom.ext fun x => ?_)⟩
  change (IsFractionRing.lift hg') (algebraMap B L (algebraMap K⟦X⟧ B x)) = _
  rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply, h]
  exact (LaurentSeries.expand_coe e x).symm
theorem splits (P : Polynomial K⸨X⸩) :
    ∃ e : ℕ+, (P.map (LaurentSeries.expand e).toRingHom).Splits := by
  obtain ⟨e, φ, h⟩ := exists_expand_lift K P.SplittingField
  exact ⟨e, by rw [← h, ← Polynomial.map_map]; exact (Polynomial.SplittingField.splits P).map φ⟩
open Polynomial
open scoped TensorProduct
private theorem equiv_pi {k B : Type*} [Field k] [CommRing B] [Algebra k B]
    [Module.Finite k B] [Algebra.FormallyUnramified k B]
    {s : Set B} (hs : Algebra.adjoin k s = ⊤) {P : Polynomial k}
    (hp : P ≠ 0) (hsplit : P.Splits) (h : ∀ x ∈ s, aeval x P = 0) :
    ∃ n : ℕ, Nonempty (B ≃ₐ[k] (Fin n → k)) := by
  have := Algebra.FormallyUnramified.isReduced_of_field k B
  have : IsArtinianRing B := isArtinian_of_tower k inferInstance
  have surj (i : MaximalSpectrum B) : Surjective (algebraMap k (B ⧸ i.asIdeal)) := by
    let q := Ideal.Quotient.mkₐ k i.asIdeal
    have hc : Algebra.adjoin k s ≤ (⊥ : Subalgebra k (B ⧸ i.asIdeal)).comap q := by
      rw [Algebra.adjoin_le_iff]
      intro x hx
      change q x ∈ (algebraMap k _).range
      apply hsplit.mem_range_of_isRoot hp
      rw [IsRoot, eval_map_algebraMap, aeval_algHom_apply, h x hx, map_zero]
    rw [hs] at hc
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact hc (Algebra.mem_top (x := x))
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (MaximalSpectrum B)
  let g (i : MaximalSpectrum B) :=
    (AlgEquiv.ofBijective (Algebra.ofId k (B ⧸ i.asIdeal))
      ⟨(algebraMap k _).injective, surj i⟩).symm
  exact ⟨n, ⟨((IsArtinianRing.equivPi B).restrictScalars k).trans <|
    (AlgEquiv.piCongrRight g).trans (AlgEquiv.piCongrLeft' k (fun _ => k) e)⟩⟩
theorem splits_tensor {R : Type*} [CommRing R] (A : Type*) [CommRing A] [Algebra R A]
    [Module.Finite R A] [Algebra.FormallyUnramified R A] (f : R →+* K⸨X⸩) :
    ∃ e : ℕ+,
      letI := ((LaurentSeries.expand e).toRingHom.comp f).toAlgebra
      ∃ n : ℕ, Nonempty ((K⸨X⸩ ⊗[R] A) ≃ₐ[K⸨X⸩] (Fin n → K⸨X⸩)) := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := A)
  have : Nontrivial R := f.domain_nontrivial
  choose p hp hr using fun x : A => Algebra.IsIntegral.isIntegral (R := R) x
  let P := ∏ x ∈ s, p x
  have hm : P.Monic := monic_prod_of_monic _ _ (fun x _ => hp x)
  obtain ⟨e, he⟩ := splits (P.map f)
  refine ⟨e, ?_⟩
  let := ((LaurentSeries.expand e).toRingHom.comp f).toAlgebra
  rw [map_map] at he
  change (P.map (algebraMap R K⸨X⸩)).Splits at he
  refine equiv_pi (Algebra.TensorProduct.adjoin_one_tmul_image_eq_top _ hs)
    (hm.map _).ne_zero he ?_
  rintro _ ⟨x, hx, rfl⟩
  change aeval (Algebra.TensorProduct.includeRight (A := K⸨X⸩) (R := R) x) _ = 0
  rw [aeval_map_algebraMap, aeval_algHom_apply]
  have h : aeval x P = 0 := by
    unfold P; rw [map_prod]
    exact Finset.prod_eq_zero hx (hr x)
  rw [h, map_zero]
end OAI.NumberTheory.Transcendence.MumfordTate.Puiseux
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Cover.Branch ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open LaurentSeries HahnSeries
open Polynomial hiding C expand
variable {k K F : Type} [Field k] [Field K] [Field F]
namespace Line
public def coord (x : Option K) (e : ℕ+) : K⸨X⸩ :=
  match x with
  | none => single (-(e : ℤ)) 1
  | some y => C y + single (e : ℤ) 1
variable (x : Option K) (e : ℕ+)
@[simp] theorem coord_none :
    coord (none : Option K) e = single (-(e : ℤ)) 1 := rfl
@[simp] theorem coord_some (y : K) :
    coord (some y) e = C y + single (e : ℤ) 1 := rfl
theorem expand_coord (d : ℕ+) :
    expand d (coord x e) = coord x (d*e) := by
  cases x <;> simp
theorem mapHom_coord (f : K →+* F) :
    mapHom f (coord x e) = coord (x.map f) e := by
  cases x <;> simp
theorem rescale_coord (u : Kˣ) (hu : u ^ (e : ℕ) = 1) :
    rescale u (coord x e) = coord x e := by
  cases x <;> simp [hu]
theorem eval₂_single_eq (f : K[X]) (n : ℤ) :
    f.eval₂ C (single n 1) =
      ∑ i ∈ Finset.range (f.natDegree + 1), single ((i : ℤ)*n) (f.coeff i) := by
  simp [eval₂_eq_sum_range, single_pow, C_apply, single_mul_single]
theorem coeff_eval₂_single (f : K[X]) {n : ℤ} (hn : n ≠ 0) (m : ℕ) :
    (f.eval₂ C (single n 1)).coeff ((m : ℤ)*n) = f.coeff m := by
  rw [eval₂_single_eq]
  simp [coeff_single, mul_left_inj' hn]
  exact fun h => (coeff_eq_zero_of_natDegree_lt h).symm
theorem coeff_eval₂_single_ne (f : K[X]) {n j : ℤ} (h : ∀ m : ℕ, j ≠ (m : ℤ)*n) :
    (f.eval₂ C (single n 1)).coeff j = 0 := by
  simp [eval₂_single_eq, h]
theorem ne_zero_eval₂_single {f : K[X]} (hf : f ≠ 0) {n : ℤ} (hn : n ≠ 0) :
    f.eval₂ C (single n 1) ≠ 0 := by
  intro h
  exact hf (Polynomial.ext fun m => by rw [← coeff_eval₂_single f hn m, h]; simp)
variable (ι : k →+* K)
theorem eval₂_coord_some (f : k[X]) (y : K) :
    f.eval₂ (C.comp ι) (coord (some y) e) =
      (taylor y (f.map ι)).eval₂ C (single (e : ℤ) 1) := by
  rw [← eval₂_map, taylor_apply, eval₂_comp]
  simp [add_comm]
theorem eval₂_coord_ne {f : k[X]} (hf : f ≠ 0) :
    f.eval₂ (C.comp ι) (coord x e) ≠ 0 := by
  have hf' := Polynomial.map_ne_zero (f := ι) hf
  cases x with
  | none => rw [← eval₂_map]; exact ne_zero_eval₂_single hf' (neg_ne_zero.mpr (by positivity))
  | some y =>
    rw [eval₂_coord_some]
    exact ne_zero_eval₂_single (mt (taylor_eq_zero _ _).mp hf') (by positivity)
end Line
namespace Line
variable (L : Line k) (ι : k →+* K) (x : Option K) (e : ℕ+)
public def subst : Sol ((C : K →+* K⸨X⸩).comp ι) L.R :=
  L.eval _ _ (eval₂_coord_ne x e ι L.ne).isUnit
@[simp] theorem subst_t : L.subst ι x e L.t = coord x e := L.eval_t ..
theorem subst_poly (f : k[X]) :
    L.subst ι x e (algebraMap k[X] L.R f) =
      f.eval₂ (C.comp ι) (coord x e) := by
  rw [L.sol_poly, subst_t]
theorem injective_subst : Function.Injective (L.subst ι x e) := by
  change Function.Injective (L.subst ι x e).toRingHom
  rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers L.d)]
  intro f g
  constructor
  · exact congrArg _
  · contrapose!
    intro h
    rw [← sub_ne_zero, ← map_sub, ← map_sub, Sol.coe_toRingHom, subst_poly]
    exact eval₂_coord_ne _ _ _ (sub_ne_zero.mpr fun he => h (congrArg _ he))
theorem expand_subst (d : ℕ+) (r : L.R) :
    expand d (L.subst ι x e r) = L.subst ι x (d*e) r := by
  have h : (expand d).toRingHom.comp (L.subst ι x e).toRingHom =
      (L.subst ι x (d*e)).toRingHom :=
    L.hom_ext (by simp) (by simp [expand_coord])
  exact DFunLike.congr_fun h r
theorem mapHom_subst (f : K →+* F) (r : L.R) :
    mapHom f (L.subst ι x e r) = L.subst (f.comp ι) (x.map f) e r := by
  have h : (mapHom f).comp (L.subst ι x e).toRingHom =
      (L.subst (f.comp ι) (x.map f) e).toRingHom :=
    L.hom_ext (by simp) (by simp [mapHom_coord])
  exact DFunLike.congr_fun h r
theorem rescale_subst (u : Kˣ) (hu : u ^ (e : ℕ) = 1) (r : L.R) :
    rescale u (L.subst ι x e r) = L.subst ι x e r := by
  have h : (rescale u).toRingHom.comp (L.subst ι x e).toRingHom =
      (L.subst ι x e).toRingHom :=
    L.hom_ext (by simp) (by simp [rescale_coord _ _ _ hu])
  exact DFunLike.congr_fun h r
variable {L} in
theorem Change.subst_hom {σ : k →+* F} {M : Line F} (h : Change σ L M)
    (f : F →+* K) (r : L.R) :
    M.subst f x e (h.hom r) = L.subst (f.comp σ) x e r := by
  have h : (M.subst f x e).toRingHom.comp h.hom =
      (L.subst (f.comp σ) x e).toRingHom :=
    L.hom_ext (by simp) (by simp)
  exact DFunLike.congr_fun h r
variable (f : k[X])
theorem coeff_subst_some (y : K) (n : ℕ) :
    (L.subst ι (some y) e (algebraMap k[X] L.R f)).coeff ((n : ℤ) * e) =
      (taylor y (f.map ι)).coeff n := by
  rw [subst_poly, eval₂_coord_some, coeff_eval₂_single _ (by positivity)]
theorem coeff_subst_some_ne (y : K) {i : ℤ} (hi : ∀ n : ℕ, i ≠ (n : ℤ) * e) :
    (L.subst ι (some y) e (algebraMap k[X] L.R f)).coeff i = 0 := by
  rw [subst_poly, eval₂_coord_some, coeff_eval₂_single_ne _ hi]
theorem coeff_subst_none (n : ℕ) :
    (L.subst ι none e (algebraMap k[X] L.R f)).coeff (-(n : ℤ) * e) = ι (f.coeff n) := by
  rw [subst_poly, coord_none, ← eval₂_map, neg_mul, ← mul_neg,
    coeff_eval₂_single _ (neg_ne_zero.mpr (by positivity)), coeff_map]
theorem coeff_subst_none_ne {i : ℤ} (hi : ∀ n : ℕ, i ≠ -(n : ℤ) * e) :
    (L.subst ι none e (algebraMap k[X] L.R f)).coeff i = 0 := by
  rw [subst_poly, coord_none, ← eval₂_map]
  exact coeff_eval₂_single_ne _ (by simpa only [mul_neg, neg_mul] using hi)
theorem subst_poly_eq_zero :
    L.subst ι x e (algebraMap k[X] L.R f) = 0 ↔ f = 0 := by
  simp [(L.injective_subst ι x e).eq_iff' (map_zero _), L.injective.eq_iff' (map_zero _)]
theorem coeff_subst_zero (y : K) :
    (L.subst ι (some y) e (algebraMap k[X] L.R f)).coeff 0 = f.eval₂ ι y := by
  simpa [taylor_coeff_zero, eval_map] using L.coeff_subst_some ι e f y 0
theorem order_of_coeff {s : K⸨X⸩} {j : ℤ} (h : s.coeff j ≠ 0)
    (h' : ∀ i < j, s.coeff i = 0) :
    s.order = j :=
  le_antisymm ((hasOrder_order s).le h) <|
    (hasOrder_iff_of_ne_zero (by rintro rfl; simp at h)).mp (hasOrder_iff.mpr h')
theorem order_subst_some (y : K) :
    (L.subst ι (some y) e (algebraMap k[X] L.R f)).order =
      (rootMultiplicity y (f.map ι) : ℤ) * e := by
  by_cases hf : f = 0
  · simp [hf]
  rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply]
  apply order_of_coeff
  · rw [coeff_subst_some]
    exact trailingCoeff_nonzero_iff_nonzero.mpr
      (mt (taylor_eq_zero _ _).mp (Polynomial.map_ne_zero hf))
  · intro i hi
    by_cases he : ∃ n : ℕ, i = (n : ℤ) * e
    · obtain ⟨n,rfl⟩ := he
      rw [coeff_subst_some]
      exact coeff_eq_zero_of_lt_natTrailingDegree <|
        Int.ofNat_lt.mp ((mul_lt_mul_iff_left₀ (by positivity)).mp hi)
    · exact L.coeff_subst_some_ne ι e f y (not_exists.mp he)
theorem order_subst_none :
    (L.subst ι none e (algebraMap k[X] L.R f)).order =
      -(f.natDegree : ℤ) * e := by
  by_cases hf : f = 0
  · simp [hf]
  apply order_of_coeff
  · rw [coeff_subst_none]
    exact (_root_.map_ne_zero ι).mpr (leadingCoeff_ne_zero.mpr hf)
  · intro i hi
    by_cases he : ∃ n : ℕ, i = -(n : ℤ) * e
    · obtain ⟨n,rfl⟩ := he
      rw [coeff_subst_none, coeff_eq_zero_of_natDegree_lt, map_zero]
      exact Int.ofNat_lt.mp <| neg_lt_neg_iff.mp ((mul_lt_mul_iff_left₀ (by positivity)).mp hi)
    · exact L.coeff_subst_none_ne ι e f (not_exists.mp he)
theorem hasOrder_subst_some (y : K) :
    HasOrder (L.subst ι (some y) e (algebraMap k[X] L.R f)) 0 :=
  (hasOrder_order _).mono (by rw [order_subst_some]; positivity)
theorem hasOrder_subst_none_iff (n : ℤ) :
    HasOrder (L.subst ι none e (algebraMap k[X] L.R f)) (-n * e) ↔
      algebraMap k[X] L.R f ∈ L.Bdd n := by
  by_cases hf : f = 0
  · simp [hf, hasOrder_zero]
  rw [hasOrder_iff_of_ne_zero (mt (L.subst_poly_eq_zero ι none e f).mp hf),
    order_subst_none, algebraMap_mem_Bdd, imp_iff_right hf,
    mul_le_mul_iff_left₀ (by positivity), neg_le_neg_iff]
theorem hasOrder_subst_none {r : L.R} {n : ℤ} (h : r ∈ L.Bdd n) :
    HasOrder (L.subst ι none e r) (-n * e) := by
  obtain ⟨_,_,rfl⟩ := L.mem_Bdd.mp h
  exact (L.hasOrder_subst_none_iff ..).mpr h
theorem polynomial_of_subst {r : L.R} (hd : (L.d.map ι).Splits)
    (h : ∀ y : K, L.d.eval₂ ι y = 0 → ∃ e : ℕ+, HasOrder (L.subst ι (some y) e r) 0) :
    ∃ f : k[X], algebraMap k[X] L.R f = r := by
  classical
  by_cases hr : r = 0
  · exact ⟨0, by simp [hr]⟩
  obtain ⟨n,f,hf⟩ := IsLocalization.Away.surj L.d r
  rw [← _root_.map_pow] at hf
  suffices L.d^n ∣ f by
    obtain ⟨g, rfl⟩ := this
    rw [_root_.map_mul, _root_.map_pow, mul_comm] at hf
    exact ⟨g, (mul_left_cancel₀ (pow_ne_zero _ L.d_unit.ne_zero) hf).symm⟩
  have hn := pow_ne_zero n L.ne
  have hn' := Polynomial.map_ne_zero (f := ι) hn
  rw [← Polynomial.map_dvd_map' ι]
  apply Splits.dvd_of_roots_le_roots (by rw [Polynomial.map_pow]; exact hd.pow _) hn'
  rw [Multiset.le_iff_count]
  intro y
  rw [count_roots,count_roots]
  by_cases hy : L.d.eval₂ ι y = 0
  · obtain ⟨e,he⟩ := h y hy
    rw [← Int.ofNat_le, ← mul_le_mul_iff_left₀ (show 0 < (e : ℤ) by positivity),
      ← L.order_subst_some, ← L.order_subst_some, ← hf, _root_.map_mul]
    have hr' : L.subst ι (some y) e r ≠ 0 := by
      rw [← map_zero (L.subst ..)]
      exact (L.injective_subst ..).ne hr
    rw [order_mul hr' (mt (L.subst_poly_eq_zero ..).mp hn)]
    exact le_add_of_nonneg_left ((hasOrder_iff_of_ne_zero hr').mp he)
  · refine le_trans (not_lt.mp (mt (rootMultiplicity_pos hn').mp ?_)) (Nat.zero_le _)
    rw [IsRoot, eval_map, eval₂_pow]
    exact pow_ne_zero _ hy
end Line
namespace Cover
variable {L : Line k} (A : Cover L)
  (ι : k →+* K) (x : Option K) (e : ℕ+)
public def chi (a : A) (i : ℕ) : k[X] :=
  L.poly ((A.charpoly a).coeff (A.deg - i))
public abbrev Branch :=
  A.Fiber (C.comp ι) (Line.coord x e)
public def Unwinds : Prop :=
  Fintype.card (A.Branch ι x e) = A.deg
public def branchEquiv :
    A.Branch ι x e ≃ Sol (L.subst ι x e).toRingHom A :=
  A.fiberEquiv _ (Line.eval₂_coord_ne x e ι L.ne).isUnit
open scoped TensorProduct in
theorem exists_unwinds [CharZero K] [IsAlgClosed K] :
    ∃ e, A.Unwinds ι x e := by
  obtain ⟨e,h⟩ := MumfordTate.Puiseux.splits_tensor A (L.subst ι x 1).toRingHom
  have E : (expand e).toRingHom.comp (L.subst ι x 1).toRingHom =
      (L.subst ι x e).toRingHom :=
    DFunLike.ext _ _ fun r => (L.expand_subst _ _ _ _ _).trans (by simp)
  rw [E] at h
  refine ⟨e, ?_⟩
  let := (L.subst ι x e).toRingHom.toAlgebra
  have : Algebra.IsFiniteSplit K⸨X⸩ (K⸨X⸩ ⊗[L.R] A) := ⟨h⟩
  let := Fintype.ofEquiv _ (A.branchEquiv ι x e)
  rw [Unwinds, Fintype.card_congr (A.branchEquiv ι x e)]
  exact Sol.card_of_finiteSplit
variable {A ι x e}
theorem Unwinds.card (h : A.Unwinds ι x e) :
    Fintype.card (A.Branch ι x e) = A.deg := h
theorem Unwinds.isSplitting (h : A.Unwinds ι x e) :
    A.IsSplitting (fun p : A.Branch ι x e => p) :=
  isSplitting_of_card (Line.eval₂_coord_ne x e ι L.ne) h
theorem IsSplitting.unwinds {I : Type} [Fintype I] {b : I → A.Branch ι x e}
    (h : A.IsSplitting b) : A.Unwinds ι x e := by
  rw [Unwinds, ← Fintype.card_congr (Equiv.ofBijective b h.bijective)]
  exact h.card
theorem Unwinds.charpoly (h : A.Unwinds ι x e) (a : A) :
    (A.charpoly a).map (L.subst ι x e).toRingHom =
      ∏ p : A.Branch ι x e, (X - Polynomial.C (p.val a)) :=
  h.isSplitting.charpoly a
namespace Branch
variable (p : A.Branch ι x e)
theorem t : p.val A.t = Line.coord x e := p.property
theorem algebraMap_apply (r : L.R) :
    p.val (algebraMap L.R A r) = L.subst ι x e r :=
  A.fiber_algebraMap p _ r
theorem poly (f : k[X]) :
    p.val (algebraMap k[X] A f) = f.eval₂ (C.comp ι) (Line.coord x e) := by
  rw [IsScalarTower.algebraMap_apply k[X] L.R A, p.algebraMap_apply, Line.subst_poly]
theorem smul (r : L.R) (a : A) :
    p.val (r • a) = L.subst ι x e r * p.val a := by
  rw [Algebra.smul_def, map_mul, algebraMap_apply]
theorem ext {p q : A.Branch ι x e} (h : ∀ a, p.val a = q.val a) : p = q :=
  Subtype.ext (DFunLike.ext _ _ h)
public def map (f : K →+* F) : A.Branch (f.comp ι) (x.map f) e :=
  ⟨⟨(mapHom f).comp p.val.toRingHom, by simp⟩,
    show mapHom f (p.val A.t) = _ by rw [p.t, Line.mapHom_coord]⟩
@[simp] theorem map_apply (f : K →+* F) (a : A) :
    (p.map f).val a = mapHom f (p.val a) := rfl
theorem map_injective (f : K →+* F) :
    Function.Injective (fun p : A.Branch ι x e => p.map f) := fun _ _ h =>
  ext fun a => (mapHom f).injective (DFunLike.congr_fun (congrArg Subtype.val h) a)
public def expand (d : ℕ+) : A.Branch ι x (d*e) :=
  ⟨⟨(LaurentSeries.expand d).toRingHom.comp p.val.toRingHom, by simp⟩,
    show LaurentSeries.expand d (p.val A.t) = _ by rw [p.t, Line.expand_coord]⟩
@[simp] theorem expand_apply (d : ℕ+) (a : A) :
    (p.expand d).val a = LaurentSeries.expand d (p.val a) := rfl
theorem expand_injective (d : ℕ+) :
    Function.Injective (fun p : A.Branch ι x e => p.expand d) := fun _ _ h =>
  ext fun a => LaurentSeries.expand_injective d
    (DFunLike.congr_fun (congrArg Subtype.val h) a)
public def rescale (u : Kˣ) (hu : u ^ (e : ℕ) = 1) : A.Branch ι x e :=
  ⟨⟨(LaurentSeries.rescale u).toRingHom.comp p.val.toRingHom, by simp⟩,
    show LaurentSeries.rescale u (p.val A.t) = _ by rw [p.t, Line.rescale_coord _ _ u hu]⟩
@[simp] theorem rescale_apply (u : Kˣ) (hu) (a : A) :
    (p.rescale u hu).val a = LaurentSeries.rescale u (p.val a) := rfl
theorem rescale_bijective (u : Kˣ) (hu) :
    Function.Bijective (fun p : A.Branch ι x e => p.rescale u hu) :=
  (Finite.injective_iff_bijective).mp fun _ _ h =>
    ext fun a => LaurentSeries.rescale_injective u
      (DFunLike.congr_fun (congrArg Subtype.val h) a)
end Branch
theorem splitting_branches_of_injective {I : Type} [Fintype I]
    {b : I → A.Branch ι x e} (hb : Function.Injective b)
    (h : Fintype.card I = A.deg) : A.IsSplitting b :=
  .of_injective (Line.eval₂_coord_ne x e ι L.ne) hb h
namespace Unwinds
variable (h : A.Unwinds ι x e)
include h
theorem splitting_map (f : K →+* F) :
    A.IsSplitting (fun p : A.Branch ι x e => p.map f) :=
  splitting_branches_of_injective (Branch.map_injective f) h
theorem splitting_expand (d : ℕ+) :
    A.IsSplitting (fun p : A.Branch ι x e => p.expand d) :=
  splitting_branches_of_injective (Branch.expand_injective d) h
theorem map (f : K →+* F) :
    A.Unwinds (f.comp ι) (x.map f) e :=
  (h.splitting_map f).unwinds
theorem expand (d : ℕ+) : A.Unwinds ι x (d*e) :=
  (h.splitting_expand d).unwinds
theorem of_dvd {d : ℕ+} (hd : e ∣ d) : A.Unwinds ι x d := by
  obtain ⟨c,rfl⟩ := hd
  rw [mul_comm]
  exact h.expand c
theorem bijective_map (f : K →+* F) :
    Function.Bijective (fun p : A.Branch ι x e => p.map f) :=
  (h.splitting_map f).bijective
theorem bijective_expand (d : ℕ+) :
    Function.Bijective (fun p : A.Branch ι x e => p.expand d) :=
  (h.splitting_expand d).bijective
theorem expand_eq {d : ℕ+} (q : A.Branch ι x d) :
    ∃ p : A.Branch ι x e, ∀ a, LaurentSeries.expand d (p.val a) =
      LaurentSeries.expand e (q.val a) := by
  let q' : A.Branch ι x (d*e) := ⟨(q.expand e).val, by
    rw [(q.expand e).property, mul_comm]⟩
  obtain ⟨p,hp⟩ := (h.bijective_expand d).surjective q'
  exact ⟨p,fun a => DFunLike.congr_fun (congrArg Subtype.val hp) a⟩
theorem ext {a b : A} (hab : ∀ p : A.Branch ι x e, p.val a = p.val b) : a = b :=
  h.isSplitting.sol.isChange.injective (L.injective_subst ι x e) (funext hab)
end Unwinds
theorem exists_unwinds_of_finite [CharZero K] [IsAlgClosed K]
    (A : Cover L) (ι : k →+* K) {S : Set (Option K)} (hS : S.Finite) :
    ∃ e, ∀ x ∈ S, A.Unwinds ι x e := by
  choose e he using A.exists_unwinds ι
  exact ⟨∏ x ∈ hS.toFinset, e x, fun x hx =>
    (he x).of_dvd (Finset.dvd_prod_of_mem _ (hS.mem_toFinset.mpr hx))⟩
namespace Change
variable {M : Line F} {B : Cover M}
  {σ : k →+* F} (u : Change σ A B)
  (τ : F →+* K)
public def branch (x : Option K) (e : ℕ+) :
    B.Branch τ x e ≃ A.Branch (τ.comp σ) x e :=
  u.fiber (C.comp τ) (Line.coord x e)
@[simp] theorem branch_apply (p : B.Branch τ x e) (a : A) :
    (u.branch τ x e p).val a = p.val (u a) := rfl
@[simp] theorem branch_symm_apply (p : A.Branch (τ.comp σ) x e) (a : A) :
    ((u.branch τ x e).symm p).val (u a) = p.val a := by
  rw [← branch_apply, Equiv.apply_symm_apply]
include u in
theorem unwinds_iff :
    B.Unwinds τ x e ↔ A.Unwinds (τ.comp σ) x e := by
  rw [Unwinds, Unwinds, Fintype.card_congr (u.branch τ x e), u.deg]
end Change
theorem mem_W_iff {a : A} {n : ℤ} :
    a ∈ A.W n ↔ a ∈ A.reg ∧
      ∀ (K : Type) [Field K] (ι : k →+* K) (e : ℕ+) (p : A.Branch ι none e),
      HasOrder (p.val a) (-n * e) :=
  ⟨fun h => ⟨h.1, fun K _ ι e p => h.2 K ι e p.val p.property⟩,
   fun h => ⟨h.1, fun K _ ι e p hp => h.2 K ι e ⟨p,hp⟩⟩⟩
end Cover
namespace Initial
variable {I : Type*}
theorem prod_aux (s : Finset I) {r : I → K⸨X⸩} {n : ℤ}
    (hr : ∀ i ∈ s, HasOrder (r i) n) (j : ℕ) :
    let a := (∏ i ∈ s, (X - Polynomial.C (r i))).coeff j
    let d := ((s.card : ℤ)-j)*n
    HasOrder a d ∧ a.coeff d =
      (∏ i ∈ s, (X - Polynomial.C ((r i).coeff n))).coeff j := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty =>
    cases j <;> simp [Polynomial.coeff_one,hasOrder_zero,hasOrder_one]
  | @insert i s hi ih =>
    dsimp only
    have h := hr i (Finset.mem_insert_self ..)
    specialize ih (fun k hk => hr k (Finset.mem_insert_of_mem hk))
    rw [Finset.prod_insert hi, Finset.prod_insert hi, sub_mul, sub_mul (a := (X : K[X])),
      Polynomial.coeff_sub, Polynomial.coeff_sub (R := K), coeff_C_mul, coeff_C_mul,
      Finset.card_insert_of_notMem hi]
    rw [show (((s.card + 1 : ℕ) : ℤ) - j) * n = n + ((s.card : ℤ)-j)*n by push_cast; ring]
    rw [HahnSeries.coeff_sub, h.coeff_mul_add (ih j).1, (ih j).2, sub_left_inj]
    constructor
    · refine HasOrder.sub ?_ (h.mul (ih j).1)
      cases j with
      | zero => simp [hasOrder_zero]
      | succ j =>
        rw [coeff_X_mul]; push_cast
        rw [show n + ((s.card : ℤ)- (j+1))*n = ((s.card : ℤ)-j)*n by ring]
        exact (ih j).1
    · cases j with
      | zero => simp
      | succ j =>
        rw [coeff_X_mul, coeff_X_mul]; push_cast
        rw [show n + ((s.card : ℤ)- (j+1))*n = ((s.card : ℤ)-j)*n by ring]
        exact (ih j).2
theorem bound_root {P : K⸨X⸩[X]} (hP : P.Monic) {d : ℕ} (hd : P.natDegree = d)
    {n : ℤ} (hc : ∀ i ≤ d, HasOrder (P.coeff (d-i)) ((i : ℤ) * n))
    {r : K⸨X⸩} (hr : P.eval r = 0) :
    HasOrder r n := by
  by_cases hz : r = 0
  · exact hz.symm ▸ hasOrder_zero n
  rw [hasOrder_iff_of_ne_zero hz]
  by_contra! hl
  rw [eval_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, one_mul, hd] at hr
  have h : HasOrder (r ^ d) ((d : ℤ)*r.order+1) := by
    rw [eq_neg_of_add_eq_zero_right hr]
    refine HasOrder.neg (hasOrder_sum fun j hj => ?_)
    rw [Finset.mem_range] at hj
    have h := hc (d-j) (by omega)
    rw [Nat.sub_sub_self hj.le, Int.ofNat_sub hj.le] at h
    refine (h.mul ((hasOrder_order _).pow _)).mono ?_
    have := mul_lt_mul_of_pos_left hl (show 0 < (d : ℤ)-j by omega)
    rw [sub_mul] at this
    omega
  rw [hasOrder_iff_of_ne_zero (pow_ne_zero _ hz), order_pow, nsmul_eq_mul] at h
  omega
end Initial
namespace Cover
variable {L : Line k} {A : Cover L} {ι : k →+* K} {x : Option K} {e : ℕ+}
  {a : A} {n : ℤ}
theorem Unwinds.initial (h : A.Unwinds ι x e)
    (ha : ∀ p : A.Branch ι x e, HasOrder (p.val a) n)
    (i : ℕ) (hi : i ≤ A.deg) :
    let c := L.subst ι x e ((A.charpoly a).coeff (A.deg-i))
    HasOrder c ((i : ℤ) * n) ∧ c.coeff ((i : ℤ) * n) =
      (∏ p : A.Branch ι x e, (X - Polynomial.C ((p.val a).coeff n))).coeff (A.deg-i) := by
  have hf := Initial.prod_aux Finset.univ (fun p _ => ha p) (A.deg-i)
  rw [← h.charpoly, coeff_map, Finset.card_univ, h.card,
    Int.ofNat_sub hi, sub_sub_cancel] at hf
  exact hf
theorem Branch.hasOrder_of_charpoly (p : A.Branch ι x e)
    (hc : ∀ i ≤ A.deg,
      HasOrder (L.subst ι x e ((A.charpoly a).coeff (A.deg-i))) ((i : ℤ) * n)) :
    HasOrder (p.val a) n := by
  refine Initial.bound_root ((A.monic_charpoly a).map (L.subst ι x e).toRingHom)
    (d := A.deg) ?_ ?_ ?_
  · rw [(A.monic_charpoly a).natDegree_map, natDegree_charpoly]
  · simpa only [coeff_map, Sol.coe_toRingHom] using hc
  · rw [eval_map, ← show (A.res p.val) = L.subst ι x e from
      L.sol_ext (p.t.trans (L.subst_t ..).symm)]
    exact A.eval₂_charpoly p.val a
theorem Unwinds.hasOrder_iff (h : A.Unwinds ι x e) :
    (∀ p : A.Branch ι x e, HasOrder (p.val a) n) ↔
      ∀ i ≤ A.deg,
        HasOrder (L.subst ι x e ((A.charpoly a).coeff (A.deg-i))) ((i : ℤ) * n) :=
  ⟨fun ha i hi => (h.initial ha i hi).1,
   fun hc p => p.hasOrder_of_charpoly hc⟩
theorem Branch.hasOrder_none (p : A.Branch ι none e) (ha : a ∈ A.W n) :
    HasOrder (p.val a) (-n * e) :=
  ((mem_W_iff).mp ha).2 K ι e p
theorem Branch.hasOrder_some {x : K} (p : A.Branch ι (some x) e) (ha : a ∈ A.reg) :
    HasOrder (p.val a) 0 := by
  obtain ⟨f,hf,h⟩ := ha
  let g := (L.subst ι (some x) e).toRingHom.comp (algebraMap k[X] L.R)
  refine Initial.bound_root (hf.map g) rfl ?_ ?_
  · intro i hi
    rw [mul_zero, coeff_map]
    exact L.hasOrder_subst_some ..
  · have hg : g = p.val.toRingHom.comp (algebraMap k[X] A) :=
      DFunLike.ext _ _ fun r => by
        simp [g, p.poly, Line.subst_poly]
    rw [eval_map, hg, ← Sol.coe_toRingHom, ← hom_eval₂, h, map_zero]
theorem reg_of_charpoly
    (hc : ∀ i ≤ A.deg, (A.charpoly a).coeff (A.deg-i) ∈ (algebraMap k[X] L.R).range) :
    a ∈ A.reg := by
  have : A.charpoly a ∈ lifts (algebraMap k[X] L.R) := by
    rw [lifts_iff_coeff_lifts]
    intro j
    by_cases hj : j ≤ A.deg
    · rw [← Nat.sub_sub_self hj]
      exact hc _ (Nat.sub_le ..)
    · rw [coeff_eq_zero_of_natDegree_lt (by simpa using hj)]
      exact ⟨0,map_zero _⟩
  obtain ⟨f,hf⟩ := this
  change f.map _ = _ at hf
  refine ⟨f, L.injective.monic_map_iff.mpr ?_, ?_⟩
  · rw [hf]
    exact A.monic_charpoly a
  · rw [← aeval_def, ← aeval_map_algebraMap L.R, hf]
    exact A.aeval_charpoly a
theorem mem_W_of_charpoly
    (hc : ∀ i ≤ A.deg, (A.charpoly a).coeff (A.deg-i) ∈ L.Bdd (i*n)) :
    a ∈ A.W n := by
  refine mem_W_iff.mpr ⟨reg_of_charpoly (fun i hi => ⟨_,L.algebraMap_poly (hc i hi)⟩), ?_⟩
  intro K _ ι e p
  refine p.hasOrder_of_charpoly fun i hi => ?_
  rw [← mul_assoc, mul_neg]
  exact L.hasOrder_subst_none _ _ (hc i hi)
theorem charpoly_reg_of_branch
    (hd : (L.d.map ι).Splits)
    (h : ∀ y, L.d.eval₂ ι y = 0 → ∃ e, A.Unwinds ι (some y) e ∧
      ∀ p : A.Branch ι (some y) e, HasOrder (p.val a) 0) :
    ∀ i ≤ A.deg, (A.charpoly a).coeff (A.deg-i) ∈ (algebraMap k[X] L.R).range := by
  intro i hi
  refine L.polynomial_of_subst ι hd fun y hy => ?_
  obtain ⟨e,he,h⟩ := h y hy
  exact ⟨e, by simpa using he.hasOrder_iff.mp h i hi⟩
theorem reg_of_branch
    (hd : (L.d.map ι).Splits)
    (h : ∀ y, L.d.eval₂ ι y = 0 → ∃ e, A.Unwinds ι (some y) e ∧
      ∀ p : A.Branch ι (some y) e, HasOrder (p.val a) 0) :
    a ∈ A.reg :=
  reg_of_charpoly (charpoly_reg_of_branch hd h)
variable [CharZero k]
theorem reg_iff_charpoly :
    a ∈ A.reg ↔
      ∀ i ≤ A.deg, (A.charpoly a).coeff (A.deg-i) ∈ (algebraMap k[X] L.R).range := by
  refine ⟨fun ha => ?_, reg_of_charpoly⟩
  let ι := algebraMap k (AlgebraicClosure k)
  refine charpoly_reg_of_branch (ι := ι) (IsAlgClosed.splits _) fun y _ => ?_
  obtain ⟨e,he⟩ := A.exists_unwinds ι (some y)
  exact ⟨e,he,fun p => p.hasOrder_some ha⟩
theorem algebraMap_chi (ha : a ∈ A.reg) (i : ℕ) :
    algebraMap k[X] L.R (A.chi a i) = (A.charpoly a).coeff (A.deg-i) := by
  obtain ⟨f,hf⟩ := reg_iff_charpoly.mp ha (min i A.deg) (min_le_right ..)
  rw [show A.deg - min i A.deg = A.deg - i by omega] at hf
  rw [chi, ← hf, Line.poly_algebraMap]
theorem Unwinds.bdd (h : A.Unwinds ι none e) (ha : a ∈ A.reg)
    (hp : ∀ p : A.Branch ι none e, HasOrder (p.val a) (-n * e)) :
    ∀ i ≤ A.deg, (A.charpoly a).coeff (A.deg-i) ∈ L.Bdd (i*n) := by
  intro i hi
  rw [← algebraMap_chi ha, ← L.hasOrder_subst_none_iff ι e, algebraMap_chi ha]
  rw [← mul_neg, mul_assoc]
  exact h.hasOrder_iff.mp hp i hi
theorem mem_W_iff_charpoly :
    a ∈ A.W n ↔
      ∀ i ≤ A.deg, (A.charpoly a).coeff (A.deg-i) ∈ L.Bdd (i*n) := by
  obtain ⟨e,h⟩ := A.exists_unwinds (algebraMap k (AlgebraicClosure k)) none
  exact ⟨fun ha => h.bdd ha.1 (fun p => p.hasOrder_none ha), mem_W_of_charpoly⟩
theorem Unwinds.mem_W_iff (h : A.Unwinds ι none e) :
    a ∈ A.W n ↔ a ∈ A.reg ∧
      ∀ p : A.Branch ι none e, HasOrder (p.val a) (-n * e) :=
  ⟨fun ha => ⟨ha.1, fun p => p.hasOrder_none ha⟩,
   fun ha => mem_W_of_charpoly <| h.bdd ha.1 ha.2⟩
theorem natDegree_chi (ha : a ∈ A.W n) (i : ℕ) (hi : i ≤ A.deg)
    (h : A.chi a i ≠ 0) :
    ((A.chi a i).natDegree : ℤ) ≤ i*n :=
  L.poly_degree (mem_W_iff_charpoly.mp ha i hi) h
omit [CharZero k] in
@[simp] theorem chi_zero_index (a : A) : A.chi a 0 = 1 := by
  rw [chi, Nat.sub_zero, ← natDegree_charpoly A a, (A.monic_charpoly a).coeff_natDegree]
  simpa using L.poly_algebraMap 1
theorem Unwinds.zero (h : A.Unwinds ι none e) (ha : a ∈ A.reg)
    (hp : ∀ p : A.Branch ι none e, HasOrder (p.val a) 1) :
    a = 0 := by
  refine h.ext fun p => ?_
  rw [map_zero]
  refine eq_zero_of_forall_hasOrder fun n => p.hasOrder_of_charpoly fun i hi => ?_
  have h' := h.hasOrder_iff.mp hp i hi
  rcases i.eq_zero_or_pos with rfl | hi'
  · simpa using h'
  rw [← algebraMap_chi ha] at h' ⊢
  by_cases h₀ : A.chi a i = 0
  · simp [h₀, hasOrder_zero]
  rw [hasOrder_iff_of_ne_zero (mt (L.subst_poly_eq_zero ..).mp h₀),
    Line.order_subst_none, neg_mul] at h'
  have := show 0 ≤ ((A.chi a i).natDegree : ℤ)*e by positivity
  omega
theorem W_neg (A : Cover L) (hn : n < 0) :
    A.W n = ⊥ := by
  obtain ⟨e,h⟩ := A.exists_unwinds (algebraMap k (AlgebraicClosure k)) none
  exact le_bot_iff.mp fun a ha =>
    h.zero ha.1 fun p => (p.hasOrder_none ha).mono
      (Int.add_one_le_iff.mpr (mul_pos (by omega) (by positivity)))
theorem reg_iff_exists_W :
    a ∈ A.reg ↔ ∃ n : ℕ, a ∈ A.W n := by
  refine ⟨fun ha => ?_, by rintro ⟨n,hn⟩; exact hn.1⟩
  let ι := algebraMap k (AlgebraicClosure k)
  obtain ⟨e,h⟩ := A.exists_unwinds ι none
  obtain ⟨n,hn⟩ := exists_forall_hasOrder (fun p : A.Branch ι none e => p.val a)
  exact ⟨(-n).toNat, h.mem_W_iff.mpr ⟨ha, fun p => (hn p).mono (by
    rw [neg_mul, neg_le]
    exact le_trans (Int.self_le_toNat _)
      (le_mul_of_one_le_right (by positivity) (by have := e.pos; omega)))⟩⟩
omit [CharZero k] in
theorem exists_d_pow_smul_reg (a : A) :
    ∃ n : ℕ, L.d^n • a ∈ A.reg := by
  have h := Algebra.IsIntegral.isIntegral (R := L.R) a
  obtain ⟨⟨_,n,rfl⟩,ha⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (Submonoid.powers L.d) a h
  exact ⟨n,ha⟩
namespace Change
variable {M : Line K} {B : Cover M}
  (u : Change ι A B)
theorem reg_iff :
    u a ∈ B.reg ↔ a ∈ A.reg := by
  have : CharZero K := charZero_of_injective_ringHom ι.injective
  let τ := algebraMap K (AlgebraicClosure K)
  constructor
  · intro ha
    refine reg_of_branch (ι := τ.comp ι) (IsAlgClosed.splits _) fun y _ => ?_
    obtain ⟨e,h⟩ := A.exists_unwinds (τ.comp ι) (some y)
    refine ⟨e,h,fun p => ?_⟩
    rw [← u.branch_symm_apply]
    exact Branch.hasOrder_some _ ha
  · intro ha
    refine reg_of_branch (ι := τ) (IsAlgClosed.splits _) fun y _ => ?_
    obtain ⟨e,h⟩ := B.exists_unwinds τ (some y)
    exact ⟨e,h,fun p => (u.branch τ _ _ p).hasOrder_some ha⟩
theorem W_iff :
    u a ∈ B.W n ↔ a ∈ A.W n := by
  have : CharZero K := charZero_of_injective_ringHom ι.injective
  let τ := algebraMap K (AlgebraicClosure K)
  obtain ⟨e,h⟩ := B.exists_unwinds τ none
  rw [h.mem_W_iff, ((u.unwinds_iff τ).mp h).mem_W_iff, u.reg_iff,
    ← (u.branch τ none e).forall_congr_right]
  rfl
theorem chi (ha : a ∈ A.reg) (i : ℕ) :
    B.chi (u a) i = (A.chi a i).map ι := by
  have : CharZero K := charZero_of_injective_ringHom ι.injective
  apply M.injective
  rw [algebraMap_chi (u.reg_iff.mpr ha), ← u.line.hom_poly,
    algebraMap_chi ha, u.charpoly, coeff_map, u.deg]
end Change
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Taylor.WindowKit ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open PowerSeries LaurentSeries Arith Real
variable {L : Line qbar}
public structure Window (A : Cover L) (c : qbar) (v : Emb qbar) (loss : ℝ) : Prop where
  nonneg : 0 ≤ loss
  clearing {n r : ℕ} {x : A} (hx : L.d ^ r • x ∈ A.W n)
      (p : A.Fiber (.id _) c) (i : ℕ) :
    v.abv (coeff i (A.taylor p.val x)) ≤
      exp (((n : ℝ) + i + r + 1) * loss) * A.spectral v.hom (L.d ^ r • x)
  bound {n : ℕ} {x : A} (hx : x ∈ A.W n)
      {M : ℝ} (hM : 0 ≤ M) (hj : ∀ i, v.abv (A.jets c (n+1) x i) ≤ M) :
    A.spectral v.hom x ≤ exp (((n : ℝ) + 1) * loss) * M
  puncture {n : ℕ} {x : A} (hx : x ∈ A.W n)
      {z : Option qbar} (hz : ∀ w ∈ z, L.d.eval w = 0)
      {e : ℕ+} (he : A.Unwinds (.id _) z e) {j : ℤ}
      (hj : ∀ p : A.Branch (.id _) z e, HasOrder (p.val x) j)
      (p : A.Branch (.id _) z e) :
    v.abv ((p.val x).coeff j) ≤ exp (((n : ℝ) + 1) * loss) * A.spectral v.hom x
namespace Window
variable {A : Cover L} {c : qbar} {v : Emb qbar} {loss : ℝ}
variable (h : A.Window c v loss) {n : ℕ} {x : A}
include h
theorem coeff_le (hx : x ∈ A.W n) (p : A.Fiber (.id _) c) (i : ℕ) :
    v.abv (coeff i (A.taylor p.val x)) ≤
      exp (((n : ℝ) + i + 1) * loss) * A.spectral v.hom x := by
  simpa using h.clearing (r := 0) (x := x) (n := n) (by simpa) p i
theorem jets_le (hx : x ∈ A.W n) (m : ℕ) (i) :
    v.abv (A.jets c m x i) ≤ exp (((n : ℝ) + m) * loss) * A.spectral v.hom x := by
  refine (h.coeff_le hx i.1 i.2.val).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ h.nonneg)) (spectral_nonneg ..))
  exact_mod_cast (show n + i.2.val + 1 ≤ n + m by omega)
theorem mono {l : ℝ} (hl : loss ≤ l) : A.Window c v l where
  nonneg := h.nonneg.trans hl
  clearing hx p i := (h.clearing hx p i).trans <| mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl (by positivity))) (spectral_nonneg ..)
  bound hx _ hM hj := (h.bound hx hM hj).trans <| mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl (by positivity))) hM
  puncture hx _ hz _ he _ hj p := (h.puncture hx hz he hj p).trans <| mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl (by positivity))) (spectral_nonneg ..)
theorem extend (hx : x ∈ A.W n) {M : ℝ} (hM : 0 ≤ M)
    (hj : ∀ i, v.abv (A.jets c (n+1) x i) ≤ M)
    (m : ℕ) (i) :
    v.abv (A.jets c m x i) ≤ exp ((2 * (n : ℝ) + m + 1) * loss) * M := by
  rw [show _ * loss = ((n : ℝ) + m) * loss + ((n : ℝ) + 1) * loss by ring,
    exp_add, mul_assoc]
  exact (h.jets_le hx m i).trans (mul_le_mul_of_nonneg_left (h.bound hx hM hj) (exp_nonneg _))
theorem leading (hx : x ∈ A.W n) {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ i, v.abv (A.jets c (n+1) x i) ≤ M)
    {z : Option qbar} (hz : ∀ w ∈ z, L.d.eval w = 0)
    {e : ℕ+} (he : A.Unwinds (.id _) z e) {j : ℤ}
    (hj : ∀ p : A.Branch (.id _) z e, HasOrder (p.val x) j)
    (p : A.Branch (.id _) z e) :
    v.abv ((p.val x).coeff j) ≤ exp ((2 * (n : ℝ) + 2) * loss) * M := by
  rw [show _ * loss = ((n : ℝ) + 1) * loss + ((n : ℝ) + 1) * loss by ring,
    exp_add, mul_assoc]
  exact (h.puncture hx hz he hj p).trans
    (mul_le_mul_of_nonneg_left (h.bound hx hM hm) (exp_nonneg _))
end Window
public class WindowKit : Prop where
  family (L : Line qbar) (Z : Finset qbar) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ g : ℕ, ∃ loss : Emb qbar → ℝ,
      Emb.Budget loss (C * log (g + 2)) ∧
      (∀ v, v.base = none → loss v ≤ C) ∧
      ∀ c ∈ Z, L.d.eval c ≠ 0 → ∀ {A : Cover L}, A.SplittingBudget g →
        ∀ v, A.Window c v (loss v)
theorem WindowKit.bound [WindowKit] (L : Line qbar) (c : qbar)
    (hc : L.d.eval c ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ g : ℕ, ∃ loss : Emb qbar → ℝ,
      Emb.Budget loss (C * log (g + 2)) ∧
      (∀ v, v.base = none → loss v ≤ C) ∧
      ∀ {A : Cover L}, A.SplittingBudget g → ∀ v, A.Window c v (loss v) := by
  obtain ⟨C,hC,h⟩ := WindowKit.family L {c}
  refine ⟨C,hC,fun g => ?_⟩
  obtain ⟨l,b,a,e⟩ := h g
  exact ⟨l,b,a,e c (by simp) hc⟩
end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.FieldDerivation ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.FieldDerivation
section
variable {F K E : Type*} [Field F] [Field K] [Field E]
public def prolong [Algebra F K] [Algebra K E] (D : Derivation F K K) :
    K →+* TrivSqZeroExt E E where
  toFun x := (algebraMap K E x, algebraMap K E (D x))
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by
    simp only [map_add]
    rfl
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul (algebraMap K E) x y
    · change algebraMap K E (D (x * y)) =
        algebraMap K E x * algebraMap K E (D y) + algebraMap K E (D x) * algebraMap K E y
      simp [Derivation.leibniz, smul_eq_mul, mul_comm]
public def extract [Algebra F E] (f : E →+* TrivSqZeroExt E E) (fst : ∀ x, (f x).fst = x)
    (zero : ∀ a : F, (f (algebraMap F E a)).snd = 0) : Derivation F E E where
  toFun x := (f x).snd
  map_add' x y := by simp
  map_smul' c x := by simp [Algebra.smul_def, TrivSqZeroExt.snd_mul, fst, zero]
  map_one_eq_zero' := by change (f 1).snd = 0; simp
  leibniz' x y := by
    change (f (x * y)).snd = x • (f y).snd + y • (f x).snd
    simp [TrivSqZeroExt.snd_mul, fst, smul_eq_mul, mul_comm]
end
private theorem smooth (K E : Type*) [Field K] [Field E] [Algebra K E] [CharZero E] :
    Algebra.FormallySmooth K E := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' K E
  have := hx.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hx.1
private theorem section_of_smooth {A E : Type*} [CommRing A] [Field E] [Algebra A E]
    [Algebra.FormallySmooth A E] (q : A →+* TrivSqZeroExt E E)
    (hq : ∀ a, (q a).fst = algebraMap A E a) :
    ∃ f : E →+* TrivSqZeroExt E E, (∀ a, (f a).fst = a) ∧
      ∀ a : A, f (algebraMap A E a) = q a := by
  let : Algebra A (TrivSqZeroExt E E) := q.toAlgebra
  let π : TrivSqZeroExt E E →ₐ[A] E :=
    { (TrivSqZeroExt.fstHom E E E).toRingHom with commutes' := hq }
  have ep : Function.Surjective π := fun x => ⟨(x, 0), rfl⟩
  have hn : IsNilpotent (RingHom.ker π) := ⟨2, TrivSqZeroExt.kerIdeal_sq E E⟩
  let f := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A E) π ep hn
  exact ⟨f.toRingHom, Algebra.FormallySmooth.liftOfSurjective_apply _ π ep hn, f.commutes⟩
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem lift_independent {K E : Type*} [Field K] [Field E] [Algebra K E] [CharZero E]
    {ι : Type*} {x : ι → E} (hx : AlgebraicIndependent K x) (v : ι → E)
    (d : K →+* TrivSqZeroExt E E) (hd : ∀ a, (d a).fst = algebraMap K E a) :
    ∃ f : E →+* TrivSqZeroExt E E, (∀ a, (f a).fst = a) ∧
      (∀ a : K, f (algebraMap K E a) = d a) ∧ ∀ i, (f (x i)).snd = v i := by
  let A := Algebra.adjoin K (Set.range x)
  let L := IntermediateField.adjoin K (Set.range x)
  have : Algebra.FormallySmooth A L := .of_isLocalization (nonZeroDivisors A)
  have : Algebra.FormallySmooth L E := smooth L E
  have : Algebra.FormallySmooth A E := .comp A L E
  let y : ι → TrivSqZeroExt E E := fun i => (x i, v i)
  let φ := MvPolynomial.eval₂Hom d y
  have hC (r : K) : φ (MvPolynomial.C r) = d r := MvPolynomial.eval₂Hom_C d y r
  have hX (i : ι) : φ (MvPolynomial.X i) = y i := MvPolynomial.eval₂Hom_X' d y i
  let π := (TrivSqZeroExt.fstHom E E E).toRingHom
  have hh : π.comp φ = (MvPolynomial.aeval x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simpa [hC, π] using hd a
    · intro i
      simp [hX, π, y]
      rfl
  let q : A →+* TrivSqZeroExt E E := φ.comp hx.aevalEquiv.symm.toRingHom
  have eval (p : MvPolynomial ι K) : q (hx.aevalEquiv p) = φ p := by
    change φ (hx.aevalEquiv.symm (hx.aevalEquiv p)) = _
    rw [AlgEquiv.symm_apply_apply]
  have hq (a : A) : (q a).fst = algebraMap A E a := by
    obtain ⟨p, rfl⟩ := hx.aevalEquiv.surjective a
    rw [eval, hx.algebraMap_aevalEquiv]
    exact DFunLike.congr_fun hh p
  obtain ⟨f, hf, hf'⟩ := section_of_smooth q hq
  have hp (p : MvPolynomial ι K) : f (MvPolynomial.aeval x p) = φ p := by
    rw [← hx.algebraMap_aevalEquiv, hf', eval]
  refine ⟨f, hf, ?_, ?_⟩
  · intro a
    simpa [hC] using hp (MvPolynomial.C a)
  · intro i
    simpa [hX, y] using congrArg TrivSqZeroExt.snd (hp (MvPolynomial.X i))
section
variable {F K E : Type*} [Field F] [Field K] [Field E] [Algebra K E] [CharZero E]
theorem extend_derivation [Algebra F K] [Algebra F E] [IsScalarTower F K E]
    {ι : Type*} {x : ι → E} (h : AlgebraicIndependent K x) (D : Derivation F K K) (v : ι → E) :
    ∃ D' : Derivation F E E, (∀ a, D' (algebraMap K E a) = algebraMap K E (D a)) ∧
      ∀ i, D' (x i) = v i := by
  obtain ⟨f, hf, hc, hi⟩ := lift_independent h v (prolong D) (fun _ => rfl)
  have extend (x : K) : (f (algebraMap K E x)).snd = algebraMap K E (D x) := by rw [hc]; rfl
  have hz (a : F) : (f (algebraMap F E a)).snd = 0 := by
    rw [IsScalarTower.algebraMap_apply F K E, extend, D.map_algebraMap, map_zero]
  exact ⟨extract f hf hz, extend, hi⟩
theorem derivation_of_independent {ι : Type*} {x : ι → E}
    (hx : AlgebraicIndependent K x) (v : ι → E) :
    ∃ D : Derivation K E E, ∀ i, D (x i) = v i := by
  obtain ⟨D, _, h⟩ := extend_derivation hx (0 : Derivation K K K) v
  exact ⟨D, h⟩
variable {y : E}
theorem deriv_zero_of_isAlgebraic (D : Derivation K E E) (h : IsAlgebraic K y) :
    D y = 0 := by
  have : CharZero K := CharZero.of_module E
  have hsep := (minpoly.irreducible h.isIntegral).separable
  have hp := D.map_aeval (minpoly K y) y
  rw [minpoly.aeval, map_zero, smul_eq_mul] at hp
  exact (mul_eq_zero.mp hp.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval ..))
theorem isAlgebraic_iff_deriv_zero : IsAlgebraic K y ↔ ∀ D : Derivation K E E, D y = 0 := by
  refine ⟨fun h D => deriv_zero_of_isAlgebraic D h, fun h => ?_⟩
  by_contra hy
  have hyt : AlgebraicIndependent K (fun _ : Unit => y) :=
    algebraicIndependent_unique_type_iff.mpr hy
  obtain ⟨D, hD⟩ := derivation_of_independent hyt (fun _ => 1)
  exact zero_ne_one ((h D).symm.trans (hD ()))
open IntermediateField
variable {s : Set E} {D D' : Derivation K E E}
omit [CharZero E] in
private theorem deriv_zero_adjoin (h : ∀ x ∈ s, D x = 0) (hy : y ∈ adjoin K s) :
    D y = 0 := by
  induction hy using adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => exact D.map_algebraMap x
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | mul x y _ _ hx hy => rw [D.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  | inv x _ hx => rw [D.leibniz_inv, hx, smul_zero]
theorem deriv_zero_of_isAlgebraic_adjoin
    (hy : IsAlgebraic (adjoin K s) y) (h : ∀ x ∈ s, D x = 0) : D y = 0 := by
  let d : Derivation (adjoin K s) E E := {
    toFun := D
    map_add' := map_add D
    map_smul' := by
      intro a x
      change D (a.val * x) = a.val * D x
      rw [D.leibniz, deriv_zero_adjoin h a.property, smul_zero, add_zero, smul_eq_mul]
    map_one_eq_zero' := D.map_one_eq_zero
    leibniz' := D.leibniz }
  exact deriv_zero_of_isAlgebraic d hy
theorem deriv_eq_of_isAlgebraic_adjoin
    (hy : IsAlgebraic (adjoin K s) y) (h : ∀ x ∈ s, D x = D' x) : D y = D' y := by
  rw [← sub_eq_zero, ← Derivation.sub_apply]
  exact deriv_zero_of_isAlgebraic_adjoin hy fun x hx =>
    by rw [Derivation.sub_apply, sub_eq_zero, h x hx]
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem algebraicIndependent_iff_deriv {ι : Type*} {x : ι → E} :
    AlgebraicIndependent K x ↔
      ∀ v : ι → E, ∃ D : Derivation K E E, ∀ i, D (x i) = v i := by
  refine ⟨derivation_of_independent, fun h => ?_⟩
  classical
  apply algebraicIndependent_of_finite_type' (algebraMap K E).injective
  intro t _ _ i hi halg
  obtain ⟨D, hD⟩ := h fun j => if j ∈ t then 0 else 1
  have hne : D (x i) ≠ 0 := by rw [hD, if_neg hi]; exact one_ne_zero
  let s := x '' t
  have his : IsAlgebraic (adjoin K s) (x i) :=
    halg.extendScalars (IsFractionRing.injective (Algebra.adjoin K s) (adjoin K s))
  apply hne
  apply deriv_zero_of_isAlgebraic_adjoin his
  rintro _ ⟨j, hj, rfl⟩
  rw [hD, if_pos hj]
theorem deriv_intertwine_of_isAlgebraic_adjoin
    {L : Type*} [Field L] [Algebra K L] {D₂ : Derivation K L L}
    (e : E ≃ₐ[K] L)
    (hy : IsAlgebraic (adjoin K s) y)
    (h : ∀ x ∈ s, e (D x) = D₂ (e x)) : e (D y) = D₂ (e y) := by
  let d : Derivation K E E := {
    toFun x := e.symm (D₂ (e x))
    map_add' := by intros; simp
    map_smul' := by intros; simp
    map_one_eq_zero' := by change e.symm (D₂ (e 1)) = 0; simp
    leibniz' := by
      intro a b
      change e.symm (D₂ (e _)) = a * e.symm (D₂ (e b)) + b * e.symm (D₂ (e a))
      simp [D₂.leibniz, smul_eq_mul] }
  apply e.symm.injective
  rw [e.symm_apply_apply]
  exact deriv_eq_of_isAlgebraic_adjoin (D' := d) hy fun x hx =>
    show D x = e.symm (D₂ (e x)) by rw [← h x hx, e.symm_apply_apply]
end
end OAI.NumberTheory.Transcendence.FieldDerivation
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Shrink ===
section
open KaehlerDifferential TensorProduct Polynomial
namespace OAI.NumberTheory.Transcendence.Curves
namespace ProjectionProof
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
section
variable {R : Type} [CommRing R]
lemma exists_residue_injective [IsDomain R] [Algebra k R] (f : R →ₐ[k] A)
    (hf : Function.Injective f) :
    ∃ (p : Ideal A) (_ : p.IsPrime),
      Function.Injective ((IsScalarTower.toAlgHom k A p.ResidueField).comp f) := by
  obtain ⟨p, -, hp, h⟩ := Ideal.exists_ideal_comap_le_prime (f := f) ⊥ ⊥
    ((RingHom.injective_iff_ker_eq_bot f).mp hf).le
  refine ⟨p, hp, (RingHom.injective_iff_ker_eq_bot _).mpr
    (le_bot_iff.mp fun x hx => h (show f x ∈ p from Ideal.algebraMap_residueField_eq_zero.mp hx))⟩
lemma algebraic_of_D_zero [CharZero k] {x : A} (h : D k A x = 0) :
    IsAlgebraic k x := by
  by_contra hx
  obtain ⟨p, hp, hi⟩ := exists_residue_injective (aeval (R := k) x)
    (transcendental_iff_injective.mp hx)
  let K := p.ResidueField
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let y := (IsScalarTower.toAlgHom k A K) x
  have hd : D k K y = 0 := by
    rw [show y = algebraMap A K x from rfl, ← map_D k k, h, map_zero]
  have ht : Transcendental k y := by
    rwa [transcendental_iff_injective, aeval_algHom]
  refine ht (FieldDerivation.isAlgebraic_iff_deriv_zero.mpr fun d => ?_)
  simpa using congrArg d.liftKaehlerDifferential hd
end
variable (k A) in
lemma rank_one [SmoothCurve k A] (R : Type) [CommRing R] [Nontrivial R]
    [Algebra A R] [Module.Free R (R ⊗[A] Ω[A⁄k])] :
    Module.finrank R (R ⊗[A] Ω[A⁄k]) = 1 := by
  obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
  simpa [Module.rankAtStalk_eq_finrank_of_free, SmoothCurve.rankAtStalk]
    using Module.rankAtStalk_baseChange (R := A) (M := Ω[A⁄k]) p
section
variable [SmoothCurve k A] [CharZero k]
lemma dim_bound {n : ℕ} (f : MvPolynomial (Fin n) k →ₐ[k] A)
    (hf : Function.Injective f) : n ≤ 1 := by
  obtain ⟨p, hp, h⟩ := exists_residue_injective f hf
  let K := p.ResidueField
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let x i := f (MvPolynomial.X i)
  have hi : AlgebraicIndependent k (fun i => algebraMap A K (x i)) := by
    have e : MvPolynomial.aeval (fun i => algebraMap A K (x i)) =
        (IsScalarTower.toAlgHom k A K).comp f := by ext i; rw [MvPolynomial.aeval_X]; rfl
    rwa [AlgebraicIndependent, e]
  have hi' : LinearIndependent K (fun i => (1:K) ⊗ₜ[A] D k A (x i)) := by
    apply LinearIndependent.of_comp (mapBaseChange k A K)
    refine linearIndependent_iff'.mpr fun s g eq i his => ?_
    obtain ⟨d, hd⟩ := FieldDerivation.derivation_of_independent hi
      (fun j => if j = i then 1 else 0)
    simpa [hd, mapBaseChange_tmul, his] using congrArg d.liftKaehlerDifferential eq
  simpa [rank_one k A K] using hi'.fintype_card_le_finrank
variable (k A) in
lemma normalization : ∃ t : A, (aeval (R := k) t).Finite := by
  cases subsingleton_or_nontrivial A
  · exact ⟨0, .of_surjective _ fun _ => ⟨0, Subsingleton.elim ..⟩⟩
  obtain ⟨n, f, hf, h⟩ := exists_finite_inj_algHom_of_fg k A
  have hn := dim_bound f hf
  obtain ⟨g, hg⟩ : ∃ g : k[X] →ₐ[k] MvPolynomial (Fin n) k, Function.Surjective g := by
    clear f hf h
    rcases show n = 0 ∨ n = 1 by omega with rfl|rfl
    · refine ⟨aeval 0, fun p => ⟨C (p.coeff 0), ?_⟩⟩
      rw [aeval_C]
      exact (MvPolynomial.eq_C_of_isEmpty p).symm
    · exact ⟨(MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm.toAlgHom,
        (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm.surjective⟩
  refine ⟨f.comp g X, ?_⟩
  rw [aeval_algHom, aeval_X_left, AlgHom.comp_id]
  exact h.comp (.of_surjective _ hg)
end
section
open Submodule Set
lemma generators {t : A} (ht : (aeval (R := k) t).Finite) :
    ∃ B : Finset A, ∀ M : Submodule k A, (B : Set A) ⊆ M →
      (∀ x ∈ M, t * x ∈ M) → M = ⊤ := by
  let := (aeval (R := k) t).toRingHom.toAlgebra
  have : Module.Finite k[X] A := ht
  obtain ⟨B, hB⟩ := (Module.Finite.fg_top (R := k[X]) (M := A))
  refine ⟨B, fun M h hm => eq_top_iff.mpr fun x h0 => ?_⟩
  clear h0
  have hx : x ∈ span k[X] (B : Set A) := hB.symm ▸ mem_top
  induction hx using span_induction with
  | mem x hx => exact h hx
  | zero => exact zero_mem M
  | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
  | smul p x _ hx =>
    rw [Algebra.smul_def]
    change aeval t p * x ∈ M
    induction p using Polynomial.induction_on' with
    | add _ _ h₁ h₂ => rw [map_add, add_mul]; exact add_mem h₁ h₂
    | monomial n a =>
      rw [aeval_monomial, mul_assoc, ← Algebra.smul_def]
      apply M.smul_mem
      induction n with
      | zero => simpa
      | succ n ih => rw [pow_succ', mul_assoc]; exact hm _ ih
lemma power_finite {t : A} (ht : (aeval (R := k) t).Finite)
    {W : Submodule k A} (hW : W.FG) :
    ∃ N > 1, ∀ a ∈ W, (aeval (R := k) (t ^ N + a)).Finite := by
  obtain ⟨B, hB⟩ := generators ht
  let r (n : ℕ) := (fun p : ℕ × A => t ^ p.1 * p.2) '' (Iio n ×ˢ (B : Set A))
  let F n := span k (r n)
  have mem {i n : ℕ} {b} (hi : i < n) (hb : b ∈ B) : t ^ i * b ∈ r n :=
    ⟨(i, b), ⟨hi, hb⟩, rfl⟩
  have sub {n} (hn : 0 < n) : (B : Set A) ⊆ r n :=
    fun _ hb => by simpa using mem hn hb
  have mo : Monotone F := fun _ _ h => span_mono (image_mono
    (prod_mono (Iio_subset_Iio h) Subset.rfl))
  have top : ⨆ n, F n = ⊤ := by
    apply hB
    · exact fun _ hb => (le_iSup F 1) (subset_span (sub zero_lt_one hb))
    · change (⨆ n, F n) ≤ comap (LinearMap.mul k A t) (⨆ n, F n)
      refine iSup_le fun n => span_le.mpr ?_
      rintro _ ⟨⟨i, b⟩, ⟨-, hb⟩, rfl⟩
      change t * (t ^ i * b) ∈ (⨆ n, F n)
      rw [← mul_assoc, ← pow_succ']
      exact (le_iSup F _) (subset_span (mem (lt_add_one _) hb))
  have compact := hW.mul (fg_span B.finite_toSet)
  rw [fg_iff_compact, CompleteLattice.isCompactElement_iff_le_of_directed_sSup_le] at compact
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := compact (range F) (range_nonempty _)
    mo.directed_le.directedOn_range (show _ ≤ ⨆ n, F n by rw [top]; exact le_top)
  let N := n+2
  have hN : 1 < N := by omega
  refine ⟨N, hN, fun a ha => ?_⟩
  let z := t ^ N + a
  let := (aeval (R := k) z).toRingHom.toAlgebra
  have : IsScalarTower k k[X] A := .of_algebraMap_eq fun x => ((aeval z).commutes x).symm
  let M := span k[X] (r N)
  have Bsub : (B : Set A) ⊆ M := (sub (by omega)).trans subset_span
  have Fsub : F n ≤ M.restrictScalars k :=
    (mo (show n ≤ N by omega)).trans (span_le.mpr subset_span)
  have stable : M ≤ comap (LinearMap.mul k[X] A t) M := by
    apply span_le.mpr
    rintro _ ⟨⟨i, b⟩, ⟨(hi : i < N), hb⟩, rfl⟩
    change t * (t ^ i * b) ∈ M
    rw [← mul_assoc, ← pow_succ']
    rcases lt_or_eq_of_le (show i+1 ≤ N by omega) with h|h
    · exact subset_span (mem h hb)
    rw [h, show t ^ N = z - a from (add_sub_cancel_right _ _).symm, sub_mul]
    refine sub_mem ?_ (Fsub (hn (mul_mem_mul ha (subset_span hb))))
    rw [← aeval_X (R := k) z]
    change algebraMap k[X] A X * b ∈ M
    rw [← Algebra.smul_def]
    exact M.smul_mem X (Bsub hb)
  have hm : M = ⊤ := by
    apply restrictScalars_injective k
    exact hB (M.restrictScalars k) Bsub fun _ hx => stable hx
  change Module.Finite k[X] A
  constructor
  rw [← hm]
  exact fg_span (((finite_Iio N).prod B.finite_toSet).image _)
variable (k) [SmoothCurve k A]
noncomputable local instance _mtInst_53.{_w0} : {R : Type _w0} → [inst : CommRing.{_w0} R] → (I : Ideal.{_w0} R) → [Ideal.IsMaximal.{_w0} I] → Field.{_w0} (HasQuotient.Quotient.{_w0, _w0} R I) := @_root_.Ideal.Quotient.field.{_w0}
lemma finite_quotient (m : Ideal A) [m.IsMaximal] : Module.Finite k (A ⧸ m) :=
  finite_of_finite_type_of_isJacobsonRing k _
lemma normalization_zero [CharZero k] (S : Finset (MaximalSpectrum A)) :
    ∃ t : A, (aeval (R := k) t).Finite ∧ ∀ m ∈ S, t ∈ m.asIdeal := by
  let f : A →ₗ[k] ((m : S) → A ⧸ m.val.asIdeal) :=
    .pi fun _ => (Ideal.Quotient.mkₐ k _).toLinearMap
  have (m : S) : Module.Finite k (A ⧸ m.val.asIdeal) := finite_quotient ..
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨t, ht⟩ := normalization k A
  obtain ⟨N, -, h⟩ := power_finite ht (Module.Finite.fg_top.map g)
  let y := f.rangeRestrict (t^N)
  refine ⟨_, h (-g y) (neg_mem (mem_map_of_mem mem_top)), ?_⟩
  have hz : f (t^N + -g y) = 0 := by
    rw [map_add, map_neg, ← sub_eq_add_neg, sub_eq_zero]
    exact congrArg Subtype.val (DFunLike.congr_fun hg y).symm
  exact fun m hm => Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hz ⟨m, hm⟩)
end
variable (k) in
public def Good (x : A) (m : Ideal A) : Prop :=
  ∃ d : Derivation k A A, d x ∉ m
noncomputable local instance _mtInst_54.{_w0} : {R : Type _w0} → [inst : CommRing.{_w0} R] → (I : Ideal.{_w0} R) → [Ideal.IsMaximal.{_w0} I] → Field.{_w0} (HasQuotient.Quotient.{_w0, _w0} R I) := @_root_.Ideal.Quotient.field.{_w0}
section
variable (k) [SmoothCurve k A]
variable (A) in
lemma dual_family :
    ∃ (n : ℕ) (w : Fin n → Ω[A⁄k]) (d : Fin n → Derivation k A A),
      ∀ x, D k A x = ∑ i, d i x • w i := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' A Ω[A⁄k]
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f LinearMap.id hf
  refine ⟨n, fun i => f (Pi.single i 1),
    fun i => ((LinearMap.proj i).comp g).compDer (D k A), fun x => ?_⟩
  change _ = ∑ i, g (D k A x) i • f (Pi.single i 1)
  conv => lhs; rw [← LinearMap.id_apply (R := A) (D k A x), ← hg]
  simp_rw [← map_smul, ← map_sum, LinearMap.comp_apply]
  congr 1
  ext j
  simp [Pi.single_apply]
lemma exists_good (m : Ideal A) [m.IsMaximal] : ∃ x, Good k x m := by
  obtain ⟨n, w, d, h⟩ := dual_family k A
  by_contra! hh
  let K := A ⧸ m
  have := Module.nontrivial_of_finrank_pos
    (show 0 < Module.finrank K (K ⊗[A] Ω[A⁄k]) by rw [rank_one k A]; exact Nat.zero_lt_one)
  obtain ⟨y, hy⟩ := exists_ne (0 : K ⊗[A] Ω[A⁄k])
  apply hy
  clear hy
  induction y with
  | zero => rfl
  | add y z hy hz => rw [hy, hz, add_zero]
  | tmul a v =>
    induction v using omega_induction with
    | add v v' hv hv' => rw [tmul_add, hv, hv', add_zero]
    | term b x =>
      rw [← smul_tmul, h x, tmul_sum]
      apply Finset.sum_eq_zero
      intro i _
      have hz : algebraMap A K (d i x) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (not_not.mp fun hn => hh x ⟨d i, hn⟩)
      rw [← smul_tmul, Algebra.smul_def (d i x), hz, zero_mul, zero_tmul]
variable [CharZero k]
lemma exists_good_zero (m : Ideal A) [m.IsMaximal] :
    ∃ x ∈ m, Good k x m := by
  obtain ⟨x, d, hd⟩ := exists_good k m
  let q := Ideal.Quotient.mkₐ k m
  let p := minpoly k (q x)
  have := finite_quotient k m
  have h : aeval (q x) p = 0 := minpoly.aeval ..
  refine ⟨aeval x p, Ideal.Quotient.eq_zero_iff_mem.mp
    (show q _ = 0 by rw [← aeval_algHom_apply]; exact h), d, ?_⟩
  suffices q (d (aeval x p)) ≠ 0 from fun h => this (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  rw [d.map_aeval, smul_eq_mul, map_mul, ← aeval_algHom_apply]
  exact mul_ne_zero ((minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := k) (q x))).separable
    |>.aeval_derivative_ne_zero h)
    (fun h => hd (Ideal.Quotient.eq_zero_iff_mem.mp h))
lemma simultaneous (S : Set (Ideal A)) [Finite S]
    (hm : ∀ m ∈ S, m.IsMaximal) :
    ∃ x : A, ∀ m ∈ S, x ∈ m ∧ Good k x m := by
  have (m : S) : m.val.IsMaximal := hm _ m.property
  have pair : Pairwise (Function.onFun IsCoprime fun m : S => m.val ^ 2) :=
    fun _ _ h => (Ideal.isCoprime_of_isMaximal (Subtype.val_injective.ne h)).pow
  choose y hy using fun m : S => exists_good_zero k m.val
  obtain ⟨x, hx⟩ := (Ideal.quotientInfRingEquivPiQuotient _ pair).surjective
    (fun m => Ideal.Quotient.mk _ (y m))
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨x, fun m hm => ?_⟩
  let i : S := ⟨m, hm⟩
  have eq : x - y i ∈ m ^ 2 := Ideal.Quotient.eq.mp (congrFun hx i)
  obtain ⟨h, d, hd⟩ := hy i
  refine ⟨?_, d, fun hx => hd ?_⟩
  · exact sub_add_cancel x (y i) ▸ m.add_mem (Ideal.pow_le_self (by decide) eq) h
  suffices d (x - y i) ∈ m by
    simpa only [map_sub, sub_sub_cancel] using m.sub_mem hx this
  rw [pow_two] at eq
  exact Submodule.mul_induction_on (C := fun z => d z ∈ m) eq
    (fun a ha b hb => d.leibniz a b ▸ m.add_mem (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_right _ _ hb))
    (fun a b ha hb => map_add d a b ▸ m.add_mem ha hb)
end
lemma fiber_zero {t : A} (ht : (aeval (R := k) t).Finite) :
    {m : Ideal A | m.IsPrime ∧ t ∈ m}.Finite ∧
    ∀ m : Ideal A, m.IsPrime → t ∈ m → m.IsMaximal := by
  let := (aeval (R := k) t).toRingHom.toAlgebra
  have : Module.Finite k[X] A := ht
  let I := RingHom.ker (evalRingHom (0:k))
  have hI : I.IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun x => ⟨C x, eval_C⟩
  have eq (m : Ideal A) (hm : m.IsPrime) (h : t ∈ m) :
      I = m.comap (algebraMap k[X] A) := by
    apply hI.eq_of_le (Ideal.IsPrime.ne_top inferInstance)
    unfold I
    rw [ker_evalRingHom, map_zero, sub_zero, Ideal.span_singleton_le_iff_mem]
    show aeval t (X : k[X]) ∈ m
    rwa [aeval_X]
  refine ⟨(Algebra.QuasiFinite.finite_primesOver (S := A) I).subset ?_, fun m hm h =>
    Ideal.isMaximal_of_isIntegral_of_isMaximal_comap m (eq m hm h ▸ hI)⟩
  exact fun m h => ⟨h.1, ⟨eq m h.1 h.2⟩⟩
section
variable (k) [SmoothCurve k A] [CharZero k]
lemma pencil (r g : A) :
    ∃ c : k, c ≠ 0 ∧ ∀ m : Ideal A, m.IsMaximal → r + c • g ∈ m →
      g ∉ m → Good k (r + c • g) m := by
  by_contra! H
  let S := ({0}ᶜ : Set k)
  choose m hm hr hg bad using fun c : S => H c.val c.property
  let R := (c : S) → A ⧸ m c
  let f : A →ₐ[k] R := AlgHom.pi (fun c => Ideal.Quotient.mkₐ k _)
  let z : R := fun c => algebraMap _ _ c.val
  have rel (a b : A) (h : ∀ c : S, a + c.val • b ∈ m c) : f a + z * f b = 0 := by
    funext c
    have := Ideal.Quotient.eq_zero_iff_mem.mpr (h c)
    change Ideal.Quotient.mkₐ k _ (_ + _ • _) = 0 at this
    rw [map_add, map_smul, Algebra.smul_def] at this
    exact this
  obtain ⟨n, w, d, hd⟩ := dual_family k A
  have lin : D k R (f r) + z • D k R (f g) = 0 := by
    rw [← omegaMap_D, ← omegaMap_D, hd r, hd g, map_sum, map_sum,
      Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [omegaMap_smul, omegaMap_smul, ← mul_smul, ← add_smul, rel, zero_smul]
    intro c
    rw [← Derivation.map_smul, ← map_add]
    exact not_not.mp fun hn => bad c ⟨d i, hn⟩
  have add := congrArg (D k R) (rel _ _ hr)
  rw [map_add, Derivation.leibniz, ← add_assoc, lin, zero_add, map_zero] at add
  let inv : R := fun c => (f g c)⁻¹
  have inv_mul : inv * f g = 1 :=
    funext fun c => inv_mul_cancel₀ (show f g c ≠ 0 from
      fun h => hg c (Ideal.Quotient.eq_zero_iff_mem.mp h))
  have dz : D k R z = 0 := by rw [← one_smul R (D k R z), ← inv_mul, mul_smul, add, smul_zero]
  obtain ⟨p, hp, hp'⟩ := algebraic_of_D_zero dz
  have : Infinite k := Infinite.of_injective _ (Nat.cast_injective (R := k))
  refine hp (p.eq_zero_of_infinite_isRoot ((show S.Infinite from
    (Set.finite_singleton _).infinite_compl).mono ?_))
  intro x hx
  let c : S := ⟨x, hx⟩
  have hz := congrArg (Pi.evalAlgHom k _ c) hp'
  rw [map_zero, ← aeval_algHom_apply, show Pi.evalAlgHom k _ c z = algebraMap _ _ x from rfl,
    aeval_algebraMap_apply] at hz
  exact (map_eq_zero _).mp hz
lemma finite_simple (S : Finset (MaximalSpectrum A)) :
    ∃ z : A, (aeval (R := k) z).Finite ∧ (∀ m ∈ S, z ∈ m.asIdeal) ∧
      ∀ m : Ideal A, m.IsPrime → z ∈ m → Good k z m := by
  obtain ⟨t, ht, hS⟩ := normalization_zero k S
  obtain ⟨hf, hm⟩ := fiber_zero ht
  have := hf.to_subtype
  obtain ⟨g, hg⟩ := simultaneous k {m : Ideal A | m.IsPrime ∧ t ∈ m}
    (fun m h => hm m h.1 h.2)
  obtain ⟨N, hN, h⟩ := power_finite ht (Submodule.fg_span_singleton g)
  obtain ⟨c, hc, hgen⟩ := pencil k (t^N) g
  have fin := h (c • g) (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  refine ⟨_, fin, fun m hM => ?_, fun m hp hz => ?_⟩
  · have ht := hS m hM
    exact add_mem (Ideal.pow_mem_of_mem _ ht _ (by omega))
      (Submodule.smul_of_tower_mem _ _ (hg _ ⟨inferInstance, ht⟩).1)
  · by_cases hmg : g ∈ m
    · have hmt : t ∈ m := hp.mem_of_pow_mem N (by
        simpa using m.sub_mem hz (m.smul_of_tower_mem c hmg))
      obtain ⟨d, hd⟩ := (hg m ⟨hp, hmt⟩).2
      refine ⟨d, fun hz' => hd ?_⟩
      have hdt : d (t^N) ∈ m := by
        rw [d.leibniz_pow, smul_eq_mul]
        exact nsmul_mem (m.mul_mem_right _ (m.pow_mem_of_mem hmt _ (by omega))) N
      rw [map_add, d.map_smul] at hz'
      simpa only [add_sub_cancel_left, inv_smul_smul₀ hc] using
        m.smul_of_tower_mem (c⁻¹) (m.sub_mem hz' hdt)
    · exact hgen m ((fiber_zero fin).2 m hp hz) hz hmg
end
lemma etale_of_mapBaseChange (R S T : Type*) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [Algebra.FormallySmooth R T] (h : Function.Bijective (mapBaseChange R S T)) :
    Algebra.FormallyEtale S T := by
  constructor
  · suffices h0 : ∀ x : Ω[T⁄S], x = 0 from ⟨fun x y => (h0 x).trans (h0 y).symm⟩
    intro x
    obtain ⟨y, rfl⟩ := map_surjective R S T x
    exact (exact_mapBaseChange_map R S T y).mpr (h.2 y)
  · suffices h0 : ∀ x : Algebra.H1Cotangent S T, x = 0 from ⟨fun x y => (h0 x).trans (h0 y).symm⟩
    intro x
    have hz : Algebra.H1Cotangent.δ R S T x = 0 := h.1 (by
      rw [map_zero]
      exact (Algebra.H1Cotangent.exact_δ_mapBaseChange ..).mpr ⟨x, rfl⟩)
    obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_map_δ ..).mp hz
    rw [Subsingleton.elim y 0, map_zero]
lemma unit_bijective {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (e : M ≃ₗ[R] R) (f : M →ₗ[R] R) (x : M) (h : IsUnit (f x)) : Function.Bijective f := by
  refine ⟨(injective_iff_map_eq_zero f).mpr fun y hy => ?_, fun r => ?_⟩
  · have eq := congrArg f (show e y • x = e x • y by
      apply e.injective; rw [map_smul, map_smul]; exact mul_comm ..)
    rw [map_smul, map_smul, hy, smul_zero, smul_eq_mul] at eq
    apply e.injective
    rw [map_zero]
    exact h.mul_left_eq_zero.mp eq
  · obtain ⟨c, rfl⟩ := h.dvd (a := r)
    exact ⟨c • x, by rw [map_smul]; exact mul_comm ..⟩
section
variable [SmoothCurve k A] [Algebra k[X] A] [IsScalarTower k k[X] A]
lemma mem_etale (p : PrimeSpectrum A) (h : Good k (algebraMap k[X] A X) p.asIdeal) :
    p ∈ Algebra.etaleLocus k[X] A := by
  obtain ⟨d, hd⟩ := h
  let R := Localization.AtPrime p.asIdeal
  have : Algebra.FormallyEtale A R := .of_isLocalization p.asIdeal.primeCompl
  have : Algebra.FormallySmooth k R := .comp k A R
  change Algebra.FormallyEtale k[X] R
  apply etale_of_mapBaseChange k k[X] R
  let e := tensorKaehlerEquivOfFormallyEtale k A R
  let φ₀ := ((Algebra.linearMap A R).comp d.liftKaehlerDifferential).liftBaseChange R
  let φ := φ₀.comp e.symm.toLinearMap
  let f := mapBaseChange k k[X] R
  let x := (1:R) ⊗ₜ[k[X]] D k k[X] X
  have hu : IsUnit (φ (f x)) := by
    unfold φ φ₀ e f x
    rw [mapBaseChange_tmul, map_D, one_smul, IsScalarTower.algebraMap_apply k[X] A R,
      LinearMap.comp_apply, LinearEquiv.coe_coe,
      tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
      LinearMap.liftBaseChange_tmul, one_smul, LinearMap.comp_apply,
      Derivation.liftKaehlerDifferential_comp_D]
    exact IsLocalization.map_units R (⟨_, hd⟩ : p.asIdeal.primeCompl)
  have hφ : Function.Bijective φ := by
    have : Module.Free R (R ⊗[A] Ω[A⁄k]) := Module.free_of_flat_of_isLocalRing
    refine unit_bijective (e.symm.trans (LinearEquiv.ofFinrankEq _ _ ?_)) φ (f x) hu
    rw [rank_one k A R, Module.finrank_self]
  have hf := unit_bijective ((LinearEquiv.baseChange _ R _ _ (polynomialEquiv k)).trans
    (AlgebraTensorModule.rid _ _ _)) (φ.comp f) x hu
  exact ⟨fun _ _ h => hf.1 (congrArg φ h), fun y =>
    (hf.2 (φ y)).imp fun _ h => hφ.1 h⟩
end
section
variable [SmoothCurve k A] [Algebra k[X] A] [IsScalarTower k k[X] A]
  [Module.Finite k[X] A]
lemma open_etale (h : ∀ m : Ideal A, m.IsPrime → algebraMap k[X] A X ∈ m →
    Good k (algebraMap k[X] A X) m) :
    ∃ L : Line k, L.d.eval 0 ≠ 0 ∧ L.d.eval 1 = 0 ∧ L.d.eval (-1) = 0 ∧
      Algebra.Etale k[X] (Localization.Away (algebraMap k[X] A L.d)) := by
  have : Algebra.FinitePresentation k[X] A :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let bad := PrimeSpectrum.comap (algebraMap k[X] A) '' (Algebra.etaleLocus k[X] A)ᶜ
  have hb : IsClosed bad := PrimeSpectrum.isClosedMap_comap_of_isIntegral _
    (Algebra.isIntegral_def.mp inferInstance) _ Algebra.isOpen_etaleLocus.isClosed_compl
  let zero : PrimeSpectrum k[X] := ⟨RingHom.ker (evalRingHom 0), RingHom.ker_isPrime _⟩
  have hz : zero ∈ badᶜ := by
    rintro ⟨p, hp, e⟩
    refine hp (mem_etale p (h p.asIdeal p.isPrime ?_))
    change X ∈ (PrimeSpectrum.comap (algebraMap k[X] A) p).asIdeal
    rw [e]
    exact eval_X
  obtain ⟨_, ⟨p, rfl⟩, hp, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hz hb.isOpen_compl
  let d := p * (X ^ 2 - 1)
  have hd : d.eval 0 ≠ 0 := by simpa [d] using (show p.eval 0 ≠ 0 from hp)
  suffices he : Algebra.Etale k[X] (Localization.Away (algebraMap k[X] A d)) from
    ⟨⟨d, fun e => hd (by rw [e, eval_zero])⟩, hd, by show d.eval _ = _; simp [d],
      by show d.eval _ = _; simp [d], he⟩
  refine Algebra.basicOpen_subset_etaleLocus_iff_etale.mp fun q hq => ?_
  by_contra hn
  have hd' : d ∉ (PrimeSpectrum.comap (algebraMap k[X] A) q).asIdeal := hq
  have hp' : p ∉ (PrimeSpectrum.comap (algebraMap k[X] A) q).asIdeal :=
    fun hm => hd' (Ideal.mul_mem_right _ _ hm)
  exact hsub hp' ⟨q, hn, rfl⟩
end
local instance _mtInst_55.{_w0,_w1,_w2} : {R : Type _w0} → {A : Type _w1} → {B : Type _w2} → [inst : CommSemiring.{_w0} R] → [inst_1 : Semiring.{_w1} A] → [inst_2 : Algebra.{_w0, _w1} R A] → [inst_3 : CommSemiring.{_w2} B] → [inst_4 : Algebra.{_w0, _w2} R B] → Algebra.{_w2, max _w2 _w1} B (TensorProduct.{_w0, _w1, _w2} R A B) := @_root_.Algebra.TensorProduct.rightAlgebra.{_w0,_w1,_w2}
lemma projection [SmoothCurve k A] [CharZero k] (S : Finset (MaximalSpectrum A)) :
    ∃ P : Projection k A, ∀ m ∈ S, P.t ∈ m.asIdeal := by
  obtain ⟨z, hfin, hS, h⟩ := finite_simple k S
  let := (aeval (R := k) z).toRingHom.toAlgebra
  have : IsScalarTower k k[X] A := .of_algebraMap_eq fun r => ((aeval z).commutes r).symm
  have : Module.Finite k[X] A := hfin
  have hz : algebraMap k[X] A X = z := aeval_X ..
  obtain ⟨L, h0, h1, h2, het⟩ := open_etale (by simpa only [hz] using h)
    (k := k) (A := A)
  let B := L.R ⊗[k[X]] A
  let s := algebraMap k[X] A L.d
  have : IsLocalization.Away s B := by
    simpa only [Algebra.algebraMapSubmonoid_powers] using
      IsLocalization.tensorRight (S := A) L.R (Submonoid.powers L.d)
  have : Algebra.Etale k[X] B := .of_equiv
    ((IsLocalization.algEquiv (Submonoid.powers s) (Localization.Away s) B).restrictScalars k[X])
  have : Algebra.Etale k[X] L.R := .of_isLocalizationAway L.d
  have : Algebra.Etale L.R B := .of_restrictScalars k[X] _ _
  have : IsScalarTower k A B := IsScalarTower.to₁₃₄ k k[X] A B
  let C : Cover L := { carrier := B }
  refine ⟨{ t := z
            finite := hfin
            L := L
            B := C
            alg := inferInstanceAs (Algebra A B)
            tower := inferInstanceAs (IsScalarTower k A B)
            t_map := ?_
            away := inferInstanceAs (IsLocalization.Away s B)
            good := h0
            one := h1
            neg_one := h2 }, hS⟩
  rw [C.t_eq]
  change algebraMap A B z = algebraMap k[X] B X
  exact (congrArg _ hz.symm).trans (IsScalarTower.algebraMap_apply k[X] A B X).symm
end ProjectionProof
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
lemma Projection.notMem (P : Projection k A) {m : Ideal A} [m.IsPrime]
    (h : P.t ∈ m) : P.s ∉ m := by
  let K := m.ResidueField
  let x : Sol (algebraMap k K) A :=
    ⟨algebraMap A K, fun a => (IsScalarTower.algebraMap_apply k A K a).symm⟩
  have hz : P.z x = 0 := Ideal.algebraMap_residueField_eq_zero.mpr h
  exact fun hs => P.ne_zero_of_z hz (Ideal.algebraMap_residueField_eq_zero.mpr hs)
variable (k) [CharZero k] [SmoothCurve k A]
theorem projection_at (S : Finset (PrimeSpectrum A)) :
    ∃ P : Projection k A, ∀ p ∈ S, P.s ∉ p.asIdeal := by
  classical
  have h (p : PrimeSpectrum A) : ∃ m : MaximalSpectrum A, p.asIdeal ≤ m.asIdeal := by
    obtain ⟨m, hm, h⟩ := p.asIdeal.exists_le_maximal p.isPrime.ne_top
    exact ⟨⟨m, hm⟩, h⟩
  choose m hm using h
  obtain ⟨P, hP⟩ := ProjectionProof.projection (k := k) (S.image m)
  exact ⟨P, fun p hp hs =>
    P.notMem (hP (m p) (Finset.mem_image_of_mem _ hp)) (hm p hs)⟩
theorem Shrinking.assemblyStep : Shrinking where
  projection _ _ _ _ _ _ _ := ProjectionProof.projection
  inside k A _ _ _ _ _ p hp x hx := by
    let R := Localization.Away x
    let q := p.map (algebraMap A R)
    have hq : q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint
      (Submonoid.powers x) _ _ hp (by
        rw [Set.disjoint_left]
        rintro _ ⟨n, rfl⟩ hn
        exact hx (hp.mem_of_pow_mem n hn))
    obtain ⟨P, hP⟩ := projection_at k ({⟨q, hq⟩} : Finset (PrimeSpectrum R))
    let : Algebra A P.B := Algebra.compHom P.B (algebraMap A R)
    have : IsScalarTower A R P.B := .of_algebraMap_eq fun _ => rfl
    obtain ⟨n, z, hz⟩ := IsLocalization.Away.surj x P.s
    have hass : Associated P.s (algebraMap A R z) :=
      ⟨((IsLocalization.Away.algebraMap_isUnit (S := R) x).pow n).unit, hz⟩
    refine ⟨_, P.B, inferInstance, x*z, IsScalarTower.to₁₂₄ k A R P.B,
      IsLocalization.Away.mul_of_associated x z _ hass.symm, dvd_mul_right ..,
      hp.mul_notMem hx ?_⟩
    exact fun h => hP ⟨q, hq⟩ (Finset.mem_singleton_self _) (q.mem_of_dvd
      hass.symm.dvd (Ideal.mem_map_of_mem _ h))
end OAI.NumberTheory.Transcendence.Curves
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Patching ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
section Points
variable {k A K : Type*} [Field k] [Field K] [IsAlgClosed K]
  [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
theorem Sol.exists_over_maximal (ι : k →+* K) (m : Ideal A) [m.IsMaximal] :
    ∃ x : Sol ι A, RingHom.ker x = m := by
  let := ι.toAlgebra
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  let f : A ⧸ m →ₐ[k] K := IsAlgClosed.lift
  refine ⟨Sol.equivAlgHom.symm (f.comp (Ideal.Quotient.mkₐ k m)), ?_⟩
  ext x
  change f (Ideal.Quotient.mk m x) = 0 ↔ _
  rw [map_eq_zero, Ideal.Quotient.eq_zero_iff_mem]
theorem Sol.eq_of_forall [IsReduced A] (ι : k →+* K) {a b : A}
    (h : ∀ x : Sol ι A, x a = x b) : a = b := by
  have hj : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  suffices a - b ∈ (⊥ : Ideal A) from sub_eq_zero.mp this
  rw [← isJacobsonRing_iff.mp hj ⊥ Ideal.isRadical_bot]
  refine Ideal.mem_sInf.mpr fun m hm => ?_
  have : m.IsMaximal := hm.2
  obtain ⟨x, rfl⟩ := Sol.exists_over_maximal ι m
  exact RingHom.mem_ker.mpr (by rw [map_sub, h x, sub_self])
theorem Sol.coprime_of_forall (ι : k →+* K) {a b : A}
    (h : ∀ x : Sol ι A, x a = 0 → x b ≠ 0) : IsCoprime a b := by
  suffices Ideal.span {a, b} = ⊤ from Ideal.mem_span_pair.mp
    ((Ideal.eq_top_iff_one _).mp this)
  by_contra hn
  obtain ⟨m, hm, hsub⟩ := Ideal.exists_le_maximal _ hn
  obtain ⟨x, rfl⟩ := Sol.exists_over_maximal ι m
  exact h x (hsub (Ideal.subset_span (by simp))) (hsub (Ideal.subset_span (by simp)))
end Points
namespace Curves
section ModuleMV
variable {R M N P Q : Type*} [CommRing R]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [AddCommGroup Q]
  [Module R M] [Module R N] [Module R P] [Module R Q]
open Submonoid
theorem mv_inj {s t : R} (h : IsCoprime s t)
    (f : M →ₗ[R] N) (g : M →ₗ[R] P)
    [IsLocalizedModule (powers s) f] [IsLocalizedModule (powers t) g]
    {x y} (hf : f x = f y) (hg : g x = g y) : x = y := by
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalizedModule.exists_of_eq (S := powers s) hf
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := IsLocalizedModule.exists_of_eq (S := powers t) hg
  change s^n • x = s^n • y at hn
  change t^m • x = t^m • y at hm
  obtain ⟨a, b, e⟩ := h.pow (m := n) (n := m)
  rw [← one_smul R x, ← one_smul R y, ← e]
  simp only [add_smul, mul_smul, hn, hm]
theorem mv_surj {s t : R} (h : IsCoprime s t)
    (f : N →ₗ[R] Q) (g : P →ₗ[R] Q)
    [IsLocalizedModule (powers t) f] [IsLocalizedModule (powers s) g]
    (x : Q) : ∃ y z, x = f y + g z := by
  obtain ⟨⟨y, _, m, rfl⟩, hm⟩ := IsLocalizedModule.surj (powers t) f x
  obtain ⟨⟨z, _, n, rfl⟩, hn⟩ := IsLocalizedModule.surj (powers s) g x
  change t^m • x = f y at hm
  change s^n • x = g z at hn
  obtain ⟨a, b, e⟩ := h.symm.pow (m := m) (n := n)
  refine ⟨a • y, b • z, ?_⟩
  rw [map_smul, map_smul, ← hm, ← hn, ← mul_smul, ← mul_smul, ← add_smul, e, one_smul]
private theorem mv_half (s : R)
    (f : M →ₗ[R] N) (g : M →ₗ[R] P) (f' : N →ₗ[R] Q) (g' : P →ₗ[R] Q)
    [IsLocalizedModule (powers s) f] [IsLocalizedModule (powers s) g']
    (comm : ∀ z, f' (f z) = g' (g z)) {x y} (eq : f' x = g' y) :
    ∃ (k : ℕ) (z : M), f z = s^k • x ∧ g z = s^k • y := by
  obtain ⟨⟨z, _, n, rfl⟩, hz⟩ := IsLocalizedModule.surj (powers s) f x
  change s^n • x = f z at hz
  have hg : g' (g z) = g' (s^n • y) := by rw [← comm, ← hz, map_smul, map_smul, eq]
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := IsLocalizedModule.exists_of_eq (S := powers s) hg
  refine ⟨m+n, s^m • z, ?_, ?_⟩
  · rw [map_smul, pow_add, mul_smul, hz]
  · rw [map_smul, pow_add, mul_smul]; exact hm
theorem mv_glue {s t : R} (h : IsCoprime s t)
    (f : M →ₗ[R] N) (g : M →ₗ[R] P) (f' : N →ₗ[R] Q) (g' : P →ₗ[R] Q)
    [IsLocalizedModule (powers s) f] [IsLocalizedModule (powers t) g]
    [IsLocalizedModule (powers t) f'] [IsLocalizedModule (powers s) g']
    (comm : ∀ z, f' (f z) = g' (g z)) {x y} (eq : f' x = g' y) :
    ∃ z, f z = x ∧ g z = y := by
  obtain ⟨n, z, hx, hy⟩ := mv_half s f g f' g' comm eq
  obtain ⟨m, w, hy', hx'⟩ := mv_half t g f g' f' (fun a => (comm a).symm) eq.symm
  obtain ⟨a, b, e⟩ := h.pow (m := n) (n := m)
  refine ⟨a • z + b • w, ?_, ?_⟩ <;>
    simp only [map_add, map_smul, hx, hx', hy, hy', ← mul_smul, ← add_smul, e, one_smul]
end ModuleMV
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
namespace Projection
public structure Pair (k A : Type) [Field k] [CommRing A] [Algebra k A] where
  P : Projection k A
  Q : Projection k A
  coprime : IsCoprime P.s Q.s
  R : Type
  [ring : CommRing R]
  [base : Algebra k R]
  [alg : Algebra A R]
  [left : Algebra P.B R]
  [right : Algebra Q.B R]
  [tower : IsScalarTower k A R]
  [towerLeft : IsScalarTower A P.B R]
  [towerRight : IsScalarTower A Q.B R]
  [locLeft : IsLocalization.Away (algebraMap A P.B Q.s) R]
  [locRight : IsLocalization.Away (algebraMap A Q.B P.s) R]
open TensorProduct
section
local instance _mtInst_27.{_w0,_w1,_w2} : {R : Type _w0} → {A : Type _w1} → {B : Type _w2} → [inst : CommSemiring.{_w0} R] → [inst_1 : Semiring.{_w1} A] → [inst_2 : Algebra.{_w0, _w1} R A] → [inst_3 : CommSemiring.{_w2} B] → [inst_4 : Algebra.{_w0, _w2} R B] → Algebra.{_w2, max _w2 _w1} B (TensorProduct.{_w0, _w1, _w2} R A B) := @_root_.Algebra.TensorProduct.rightAlgebra.{_w0,_w1,_w2}
lemma exists_pair (P Q : Projection k A) (h : IsCoprime P.s Q.s) :
    ∃ T : Pair k A, T.P = P ∧ T.Q = Q :=
  ⟨{ P := P
     Q := Q
     coprime := h
     R := P.B ⊗[A] Q.B
     tower := IsScalarTower.to₁₂₄ k A P.B _
     locLeft := by
       simpa only [Algebra.algebraMapSubmonoid_powers] using
         IsLocalization.tensor (S := P.B) Q.B (Submonoid.powers Q.s)
     locRight := by
       simpa only [Algebra.algebraMapSubmonoid_powers] using
         IsLocalization.tensorRight (S := Q.B) P.B (Submonoid.powers P.s) },
    rfl, rfl⟩
end
namespace Pair
public instance _mtInst_28 : {k A : Type} → [inst : Field.{0} k] → [inst_1 : CommRing.{0} A] → [inst_2 : Algebra.{0, 0} k A] → (self : OAI.NumberTheory.Transcendence.Curves.Projection.Pair k A) → CommRing.{0} self.R := @_root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.ring
public instance _mtInst_29 : {k A : Type} → [inst : Field.{0} k] → [inst_1 : CommRing.{0} A] → [inst_2 : Algebra.{0, 0} k A] → (self : OAI.NumberTheory.Transcendence.Curves.Projection.Pair k A) → Algebra.{0, 0} k self.R := @_root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.base
public instance _mtInst_30 : {k A : Type} → [inst : Field.{0} k] → [inst_1 : CommRing.{0} A] → [inst_2 : Algebra.{0, 0} k A] → (self : OAI.NumberTheory.Transcendence.Curves.Projection.Pair k A) → Algebra.{0, 0} A self.R := @_root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.alg
public instance _mtInst_31 : {k A : Type} → [inst : Field.{0} k] → [inst_1 : CommRing.{0} A] → [inst_2 : Algebra.{0, 0} k A] → (self : OAI.NumberTheory.Transcendence.Curves.Projection.Pair k A) → Algebra.{0, 0} self.P.B.carrier self.R := @_root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.left
public instance _mtInst_32 : {k A : Type} → [inst : Field.{0} k] → [inst_1 : CommRing.{0} A] → [inst_2 : Algebra.{0, 0} k A] → (self : OAI.NumberTheory.Transcendence.Curves.Projection.Pair k A) → Algebra.{0, 0} self.Q.B.carrier self.R := @_root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.right
public instance _mtInst_33 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] (self : OAI.NumberTheory.Transcendence.Curves.Projection.Pair k A), IsScalarTower.{0, 0, 0} k A self.R := @_root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.tower
public instance _mtInst_34 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] (self : OAI.NumberTheory.Transcendence.Curves.Projection.Pair k A), IsScalarTower.{0, 0, 0} A self.P.B.carrier self.R := @_root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.towerLeft
public instance _mtInst_35 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] (self : OAI.NumberTheory.Transcendence.Curves.Projection.Pair k A), IsScalarTower.{0, 0, 0} A self.Q.B.carrier self.R := @_root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.towerRight
public instance _mtInst_36 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] (self : OAI.NumberTheory.Transcendence.Curves.Projection.Pair k A), IsLocalization.Away.{0, 0} ((Algebra.algebraMap.{0, 0} A self.P.B.carrier) self.Q.s) self.R := @_root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.locLeft
public instance _mtInst_37 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] (self : OAI.NumberTheory.Transcendence.Curves.Projection.Pair k A), IsLocalization.Away.{0, 0} ((Algebra.algebraMap.{0, 0} A self.Q.B.carrier) self.P.s) self.R := @_root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.locRight
variable (T : Pair k A)
public instance : IsScalarTower k T.P.B T.R := IsScalarTower.to₁₃₄ k A _ _
public instance : IsScalarTower k T.Q.B T.R := IsScalarTower.to₁₃₄ k A _ _
public instance : SmoothCurve k T.R := by
  have : Algebra.Etale T.P.B T.R :=
    .of_isLocalizationAway (algebraMap A T.P.B T.Q.s)
  exact SmoothCurve.of_etale k T.P.B _
public instance : IsLocalization.Away (T.Q.s * T.P.s) T.R :=
  IsLocalization.Away.mul T.P.B _ _ _
lemma ext_funcs {a b : A}
    (h : algebraMap A T.P.B a = algebraMap A T.P.B b)
    (h' : algebraMap A T.Q.B a = algebraMap A T.Q.B b) :
    a = b :=
  mv_inj T.coprime (Algebra.linearMap A T.P.B) (Algebra.linearMap A T.Q.B) h h'
open Submonoid
local instance locFunc {B R : Type} [CommRing B] [CommRing R]
    [Algebra A B] [Algebra A R] [Algebra B R] [IsScalarTower A B R]
    (s : A) [IsLocalization.Away (algebraMap A B s) R] :
    IsLocalizedModule (powers s) ((Algebra.linearMap B R).restrictScalars A) :=
  IsLocalizedModule.restrictScalars_powers s _
lemma glue_funcs {p : T.P.B} {q : T.Q.B}
    (h : algebraMap T.P.B T.R p = algebraMap T.Q.B T.R q) :
    ∃ a : A, algebraMap A T.P.B a = p ∧ algebraMap A T.Q.B a = q :=
  mv_glue T.coprime (Algebra.linearMap A T.P.B) (Algebra.linearMap A T.Q.B)
    ((Algebra.linearMap T.P.B T.R).restrictScalars A)
    ((Algebra.linearMap T.Q.B T.R).restrictScalars A)
    (fun a => (IsScalarTower.algebraMap_apply A T.P.B T.R a).symm.trans
      (IsScalarTower.algebraMap_apply A T.Q.B T.R a)) h
lemma split_funcs (x : T.R) :
    ∃ p q, x = algebraMap T.P.B T.R p + algebraMap T.Q.B T.R q :=
  mv_surj T.coprime ((Algebra.linearMap T.P.B T.R).restrictScalars A)
    ((Algebra.linearMap T.Q.B T.R).restrictScalars A) x
end Pair
end Projection
section Pull
variable (k A B R : Type) [Field k] [CommRing A] [CommRing B] [CommRing R]
  [Algebra k A] [Algebra k B] [Algebra k R] [Algebra A B] [Algebra B R] [Algebra A R]
  [IsScalarTower k A B] [IsScalarTower k B R] [IsScalarTower k A R] [IsScalarTower A B R]
local instance _mtInst_38.{_w0,_w1,_w2} : ∀ (A : Type _w0) (B : Type _w1) (G : Type _w2) [inst : CommMonoid.{_w2} G] [inst_1 : SMul.{_w0, _w2} A G] [inst_2 : SMul.{_w1, _w2} B G] [IsScalarTower.{_w0, _w2, _w2} A G G] [IsScalarTower.{_w1, _w2, _w2} B G G], SMulCommClass.{_w0, _w1, _w2} A B G := @_root_.SMulCommClass.of_commMonoid.{_w0,_w1,_w2}
open KaehlerDifferential
public abbrev omegaPull : Ω[A⁄k] →ₗ[A] Ω[B⁄k] := KaehlerDifferential.map k k A B
lemma omegaMap_eq_pull (w) : omegaMap (IsScalarTower.toAlgHom k A B) w = omegaPull k A B w := by
  rw [omegaMap, omegaMapTo_toAlgHom]
  rfl
lemma omegaPull_D (a : A) :
    omegaPull k A B (D k A a) = D k B (algebraMap A B a) :=
  map_D k k A B a
lemma omegaPull_tower (w) :
    omegaPull k B R (omegaPull k A B w) = omegaPull k A R w := by
  rw [← omegaMap_eq_pull, ← omegaMap_eq_pull, ← omegaMap_eq_pull, ← omegaMap_comp]
  apply congrArg (fun f => omegaMap f w)
  exact AlgHom.ext fun a => (IsScalarTower.algebraMap_apply A B R a).symm
omit [Algebra k A] [IsScalarTower k A B] [IsScalarTower k A R] in
public instance locForm (s : A) [IsLocalization.Away (algebraMap A B s) R] :
    IsLocalizedModule (Submonoid.powers s) ((omegaPull k B R).restrictScalars A) :=
  IsLocalizedModule.restrictScalars_powers s _
end Pull
namespace Projection.Pair
variable (T : Projection.Pair k A)
open KaehlerDifferential
lemma ext_forms {a b : Ω[A⁄k]}
    (h : omegaPull k A T.P.B a = omegaPull k A T.P.B b)
    (h' : omegaPull k A T.Q.B a = omegaPull k A T.Q.B b) :
    a = b :=
  mv_inj T.coprime (omegaPull k A T.P.B) (omegaPull k A T.Q.B) h h'
lemma glue_forms {p : Ω[T.P.B⁄k]} {q : Ω[T.Q.B⁄k]}
    (h : omegaPull k T.P.B T.R p = omegaPull k T.Q.B T.R q) :
    ∃ a : Ω[A⁄k], omegaPull k A T.P.B a = p ∧ omegaPull k A T.Q.B a = q :=
  mv_glue T.coprime (omegaPull k A T.P.B) (omegaPull k A T.Q.B)
    ((omegaPull k T.P.B T.R).restrictScalars A) ((omegaPull k T.Q.B T.R).restrictScalars A)
    (fun a => (omegaPull_tower k A T.P.B T.R a).trans
      (omegaPull_tower k A T.Q.B T.R a).symm) h
variable [SmoothCurve k A] (ι : k →+* ℂ)
lemma connected_iff [CurveTopo] :
    ConnectedSpace (Sol ι T.R) ↔ ConnectedSpace (Sol ι A) := by
  refine (CurveTopo.finite (Sol.restrictC A)
    (Sol.isOpenEmbedding_restrict_away T.R (T.Q.s*T.P.s)) ?_).2.1
  have hp := T.P.finite_compl ι
  have hq := T.Q.finite_compl ι
  rw [Sol.range_restrict_away T.P.s] at hp
  rw [Sol.range_restrict_away T.Q.s] at hq
  rw [Sol.coe_restrictC, Sol.range_restrict_away (T.Q.s*T.P.s)]
  refine (hq.union hp).subset ?_
  rw [← Set.compl_inter]
  exact Set.compl_subset_compl.mpr fun x h =>
    show IsUnit (x (T.Q.s*T.P.s)) from map_mul x _ _ ▸ IsUnit.mul h.1 h.2
lemma exists_through (S : Finset (Sol ι A)) :
    ∃ T : Pair k A, ∀ x ∈ S, ∃ y : Sol ι T.R, y.restrict A = x := by
  classical
  have : CharZero k := ι.charZero
  let pt (x : Sol ι A) : PrimeSpectrum A := ⟨RingHom.ker x, RingHom.ker_isPrime _⟩
  obtain ⟨P, hP⟩ := projection_at k (S.image pt)
  have hf := P.finite_compl ι
  rw [Sol.range_restrict_away P.s] at hf
  obtain ⟨Q, hQ⟩ := projection_at k ((S ∪ hf.toFinset).image pt)
  have cop : IsCoprime P.s Q.s := by
    refine Sol.coprime_of_forall ι fun x hx =>
      hQ (pt x) (Finset.mem_image_of_mem pt (Finset.mem_union_right _ (hf.mem_toFinset.mpr ?_)))
    exact fun h => (show IsUnit (x P.s) from h).ne_zero hx
  obtain ⟨T, hp, hq⟩ := exists_pair P Q cop
  refine ⟨T, fun x hx => ?_⟩
  change x ∈ Set.range (Sol.restrict A (B := T.R))
  rw [Sol.range_restrict_away (T.Q.s * T.P.s), hp, hq]
  rw [Set.mem_ofPred, map_mul]
  exact IsUnit.mul
    (isUnit_iff_ne_zero.mpr (hQ (pt x) (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hx))))
    (isUnit_iff_ne_zero.mpr (hP (pt x) (Finset.mem_image_of_mem _ hx)))
end Projection.Pair
open TensorProduct
lemma Cover.reduced {L : Line k} (B : Cover L) : IsReduced B := by
  let K := FractionRing L.R
  have := Algebra.FormallyUnramified.isReduced_of_field K (K ⊗[L.R] B)
  exact isReduced_of_injective
    (Algebra.TensorProduct.includeRight : B →ₐ[L.R] K ⊗[L.R] B)
    (Module.Flat.tensorProduct_mk_injective ..)
lemma reduced_curve (ι : k →+* ℂ) [SmoothCurve k A] : IsReduced A := by
  obtain ⟨T, -⟩ := Projection.Pair.exists_through ι (A := A) ∅
  have := T.P.B.reduced
  have := T.Q.B.reduced
  refine ⟨fun x hx => T.ext_funcs ?_ ?_⟩
  · rw [map_zero]; exact (hx.map _).eq_zero
  · rw [map_zero]; exact (hx.map _).eq_zero
lemma ext_points [SmoothCurve k A] (ι : k →+* ℂ) {a b : A}
    (h : ∀ x : Sol ι A, x a = x b) : a = b :=
  have := reduced_curve ι (A := A)
  Sol.eq_of_forall ι h
end Curves
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.PathTopology ===
section
section
noncomputable section
open Filter Set Topology
namespace OAI.NumberTheory.Transcendence.Curves
open Path.Homotopic.Quotient
section Path
open scoped unitInterval
variable {X Y : Type*} [TopologicalSpace Y]
private theorem small_subpath {x y : Y} (p : Path x y) (t : I) {s : Set Y} (hs : s ∈ 𝓝 (p t)) :
    ∀ᶠ z : I × I in 𝓝 (t,t), range (p.subpath z.1 z.2) ⊆ s := by
  have hc : Continuous (fun z : (I × I) × I => p.subpath z.1.1 z.1.2 z.2) :=
    p.subpath_continuous_family.comp
      (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have h : ∀ᶠ z : I × I in 𝓝 (t,t), ∀ u ∈ (univ : Set I), p.subpath z.1 z.2 u ∈ s :=
    isCompact_univ.eventually_forall_of_forall_eventually fun u _ =>
      (hc.tendsto ((t,t),u)).eventually (by simpa [Path.subpath_self] using hs)
  simpa only [mem_univ, forall_const, range_subset_iff] using h
theorem path_induction (P : ∀ x y : Y, πpath x y → Prop)
    (trans : ∀ x y z γ δ, P x y γ → P y z δ → P x z (γ.trans δ))
    (loc : ∀ x, ∃ s ∈ 𝓝 x, ∀ y z (p : Path y z), range p ⊆ s → P y z (.mk p)) :
    ∀ x y γ, P x y γ := by
  rintro x y ⟨p⟩
  let R (a b) := P _ _ (.mk (p.subpath a b))
  have tr (a b c) : R a b → R b c → R a c := by
    intro h h'
    have := trans _ _ _ _ _ h h'
    rwa [← mk_trans, eq.mpr ⟨Path.Homotopy.subpathTransSubpath ..⟩] at this
  have near (t) : ∀ᶠ z in 𝓝 t, R t z ∧ R z t := by
    obtain ⟨s,hs,h⟩ := loc (p t)
    have h₀ := small_subpath p t hs
    filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h₀,
      (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually h₀] with z h₁ h₂
    exact ⟨h _ _ _ h₁,h _ _ _ h₂⟩
  have lc : IsLocallyConstant (R 0) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun t => (near t).mono fun z hz =>
      propext ⟨fun h => tr _ _ _ h hz.2, fun h => tr _ _ _ h hz.1⟩
  have h : R 0 1 := (lc.apply_eq_of_preconnectedSpace 0 1).mp (near 0).self_of_nhds.1
  simp only [R, Path.subpath_zero_one] at h
  have step : ∀ {a b} (hx : a = x) (hy : b = y),
      P a b (.mk (p.cast hx hy)) → P x y (.mk p) := by
    rintro _ _ rfl rfl; exact id
  exact step _ _ h
theorem path_induction_dense [LocallyPathConnectedSpace Y] {f : X → Y} (hf : DenseRange f)
    (P : ∀ x y : X, πpath (f x) (f y) → Prop)
    (trans : ∀ x y z γ δ, P x y γ → P y z δ → P x z (γ.trans δ))
    (loc : ∀ a, ∃ s ∈ 𝓝 a, ∀ x y (p : Path (f x) (f y)), range p ⊆ s → P x y (.mk p)) :
    ∀ x y γ, P x y γ := by
  let R (a b : Y) (γ : πpath a b) :=
    ∃ s ∈ 𝓝 a, ∃ t ∈ 𝓝 b, ∀ x y (p : Path (f x) a) (q : Path b (f y)),
      range p ⊆ s → range q ⊆ t → P x y ((mk p).trans (γ.trans (mk q)))
  have all : ∀ a b γ, R a b γ := by
    apply path_induction
    · rintro a b c γ δ ⟨s,hs,u,hu,hγ⟩ ⟨v,hv,t,ht,hδ⟩
      refine ⟨s,hs,t,ht,fun x z p q hp hq => ?_⟩
      obtain ⟨w,⟨hw,hwc⟩,hsub⟩ :=
        (LocallyPathConnectedSpace.path_connected_basis b).mem_iff.mp (inter_mem hu hv)
      obtain ⟨y,hy⟩ := hf.mem_nhds hw
      obtain ⟨r,hr⟩ := hwc.joinedIn _ (mem_of_mem_nhds hw) _ hy
      have h := trans _ y _ _ _
        (hγ _ _ _ r hp (range_subset_iff.mpr fun i => (hsub (hr i)).1))
        (hδ _ _ r.symm _ (range_subset_iff.mpr fun i => (hsub (hr (unitInterval.symm i))).2) hq)
      simp only [mk_symm, trans_assoc] at h
      rw [← trans_assoc (mk r)] at h
      simpa [trans_assoc γ δ] using h
    · intro x
      obtain ⟨s,hs,h⟩ := loc x
      refine ⟨interior s,interior_mem_nhds.mpr hs,fun a b r hr =>
        ⟨s,mem_interior_iff_mem_nhds.mp (hr r.source_mem_range),
          s,mem_interior_iff_mem_nhds.mp (hr r.target_mem_range),
          fun y z p q hp hq => ?_⟩⟩
      rw [← mk_trans, ← mk_trans]
      apply h
      rw [Path.trans_range, Path.trans_range]
      exact union_subset hp (union_subset (hr.trans interior_subset) hq)
  intro x y γ
  obtain ⟨s,hs,t,ht,h⟩ := all _ _ γ
  simpa using h x y (.refl _) (.refl _)
    (range_subset_iff.mpr fun _ => mem_of_mem_nhds hs)
    (range_subset_iff.mpr fun _ => mem_of_mem_nhds ht)
theorem path_class_eq {s : Set Y} (hs : IsSimplyConnected s)
    {x y : Y} {p q : Path x y} (hp : range p ⊆ s) (hq : range q ⊆ s) :
    mk p = mk q := by
  have := hs.simplyConnectedSpace
  lift x to s using hp p.source_mem_range
  lift y to s using hp p.target_mem_range
  let lift (r : Path (x : Y) (y : Y)) (hr : range r ⊆ s) : Path x y :=
    ⟨⟨fun t => ⟨r t,hr (mem_range_self _)⟩,r.continuous.subtype_mk _⟩,
      Subtype.ext r.source, Subtype.ext r.target⟩
  exact eq.mpr ((SimplyConnectedSpace.paths_homotopic (lift p hp) (lift q hq)).map
    ⟨_,continuous_subtype_val⟩)
variable [LocallyPathConnectedSpace Y] [TopologicalSpace X]
theorem paths_surjective_locus (f : C(X,Y)) (hf : DenseRange f)
    (loc : ∀ a, ∃ s ∈ 𝓝 a, IsSimplyConnected s ∧ IsPathConnected (f ⁻¹' s)) :
    ∀ x y, Function.Surjective (fun γ : πpath x y => γ.map f) := by
  apply path_induction_dense hf (fun x y δ => ∃ γ : πpath x y, γ.map f = δ)
  · rintro x y z _ _ ⟨⟨p⟩,rfl⟩ ⟨⟨q⟩,rfl⟩
    exact ⟨mk (p.trans q),congrArg mk (p.map_trans q f.continuous)⟩
  · intro a
    obtain ⟨s,hs,hY,hX⟩ := loc a
    refine ⟨s,hs,fun x y p hp => ?_⟩
    obtain ⟨q,hq⟩ := hX.joinedIn x (hp p.source_mem_range) y (hp p.target_mem_range)
    refine ⟨mk q, ?_⟩
    rw [← mk_map]
    exact path_class_eq hY (range_subset_iff.mpr hq) hp
theorem connected_iff_paths (f : C(X,Y)) (hf : DenseRange f)
    (hp : ∀ x y, Function.Surjective (fun γ : πpath x y => γ.map f)) :
    ConnectedSpace X ↔ ConnectedSpace Y := by
  constructor
  · intro h
    rw [connectedSpace_iff_univ, ← hf.closure_range]
    exact (isConnected_range f.continuous).closure
  · intro h
    have := pathConnectedSpace_iff_connectedSpace.mpr h
    have : PathConnectedSpace X := by
      refine ⟨hf.nonempty,fun x y => ?_⟩
      obtain ⟨⟨p⟩,-⟩ := hp x y (.mk (PathConnectedSpace.somePath ..))
      exact ⟨p⟩
    infer_instance
end Path
end OAI.NumberTheory.Transcendence.Curves
namespace OAI.NumberTheory.Transcendence.Analytic
variable {X : Type*} [TopologicalSpace X] [Plots X]
section Disk
variable {k : Reg} {E : Type*} [NormedAddCommGroup E] [Plots E] {x : X}
theorem RegChart.exists_disk (e : RegChart k X E) (hx : x ∈ e.source)
    {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ d : RegChart k X E, x ∈ d.source ∧ d.source ⊆ e.source ∩ s ∧
      ⇑d = e ∧ ⇑d.symm = e.symm ∧ ∃ r > 0, d.target = Metric.ball (e x) r := by
  have ht := e.map_source hx
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (show e.target ∩ e.symm ⁻¹' s ∈ 𝓝 (e x) from
    inter_mem (e.open_target.mem_nhds ht) ((e.symm.continuousAt ht) (by rwa [e.left_inv hx])))
  refine ⟨(e.symm.restr (Metric.ball (e x) r)).symm,?_,?_,rfl,rfl,r,hr,?_⟩
  · simp [hx, Metric.mem_ball_self hr, Metric.isOpen_ball.interior_eq]
  · simp only [symm_source, restr_target, symm_target, symm_symm, Metric.isOpen_ball.interior_eq]
    rintro y ⟨hy,hy'⟩
    exact ⟨hy,e.left_inv hy ▸ mem_preimage.mp (h hy').2⟩
  · rw [symm_target, restr_source, Metric.isOpen_ball.interior_eq, symm_source]
    exact inter_eq_self_of_subset_right (h.trans inter_subset_left)
variable [NormedSpace ℝ E]
theorem RegChart.disk_homeo (d : RegChart k X E) {c : E} {r : ℝ} (hr : 0 < r)
    (h : d.target = Metric.ball c r) : Nonempty (d.source ≃ₜ E) := by
  let u : OpenPartialHomeomorph E E := .univBall c r
  exact ⟨d.toOpenPartialHomeomorph.toHomeomorphSourceTarget.trans <|
    (Homeomorph.setCongr (h.trans (OpenPartialHomeomorph.univBall_target c hr).symm)).trans <|
    u.toHomeomorphSourceTarget.symm.trans <|
    (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source c r)).trans <|
    Homeomorph.Set.univ _⟩
end Disk
variable {x : X} {n : ℕ}
theorem HasDim.disk (hx : HasDim x n) {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ u : Set X, x ∈ u ∧ IsOpen u ∧ u ⊆ s ∧ Nonempty (u ≃ₜ Cn n) := by
  obtain ⟨e,hx⟩ := hx
  obtain ⟨d,hx,hsub,-,-,r,hr,h⟩ := e.exists_disk hx hs
  exact ⟨_,hx,d.open_source,hsub.trans inter_subset_right,d.disk_homeo hr h⟩
variable [CManifold X]
theorem basis_contractible (x : X) :
    (𝓝 x).HasBasis
      (fun u : Set X => x ∈ u ∧ IsOpen u ∧ ContractibleSpace u) id := by
  constructor
  intro s
  constructor
  · intro hs
    obtain ⟨u,xu,ho,hsub,⟨e⟩⟩ := (hasDim_cdim x).disk hs
    exact ⟨u,⟨xu,ho,e.contractibleSpace⟩,hsub⟩
  · rintro ⟨u,⟨xu,ho,-⟩,hsub⟩
    exact mem_of_superset (ho.mem_nhds xu) hsub
variable (X) in
theorem CManifold.lpc : LocallyPathConnectedSpace X := by
  apply LocallyPathConnectedSpace.of_bases basis_contractible
  rintro x s ⟨-,-,hs⟩
  change IsPathConnected s
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance
theorem exists_good_disk (hx : 0 < cdim x) {s t : Set X}
    (hs : s ∈ 𝓝 x) (ht : tᶜ.Countable) :
    ∃ u : Set X, u ∈ 𝓝 x ∧ u ⊆ s ∧ IsSimplyConnected u ∧ IsPathConnected (u ∩ t) := by
  obtain ⟨u,xu,ho,hsub,⟨e⟩⟩ := (hasDim_cdim x).disk hs
  have := e.contractibleSpace
  refine ⟨u,ho.mem_nhds xu,hsub,inferInstanceAs (SimplyConnectedSpace u),?_⟩
  rw [← Subtype.image_preimage_val]
  apply IsPathConnected.image _ continuous_subtype_val
  rw [← e.symm.isPathConnected_preimage, ← compl_compl t, preimage_compl, preimage_compl]
  refine Set.Countable.isPathConnected_compl_of_one_lt_rank ?_
    ((ht.preimage Subtype.val_injective).preimage e.symm.injective)
  apply Module.one_lt_rank_of_one_lt_finrank
  rw [← Module.finrank_mul_finrank ℝ ℂ]
  simp [Cn]
  omega
open Curves
variable {Y : Type*} [TopologicalSpace Y]
theorem paths_removal (hdim : ∀ x : X, 0 < cdim x)
    (f : C(Y,X)) (hf : IsInducing f) (h : (range f)ᶜ.Countable) :
    DenseRange f ∧ (ConnectedSpace Y ↔ ConnectedSpace X) ∧
    ∀ x y, Function.Surjective (fun p : πpath x y => p.map f) := by
  have := CManifold.lpc X
  have hd : DenseRange f := by
    intro x
    refine mem_closure_iff_nhds.mpr fun s hs => ?_
    obtain ⟨u,-,hsub,-,hu⟩ := exists_good_disk (hdim x) hs h
    exact hu.nonempty.mono (inter_subset_inter_left _ hsub)
  have hp := paths_surjective_locus f hd (by
    intro x
    obtain ⟨u,hn,-,hs,hu⟩ := exists_good_disk (hdim x) univ_mem h
    refine ⟨u,hn,hs,?_⟩
    rwa [hf.isPathConnected_iff, image_preimage_eq_inter_range])
  exact ⟨hd,connected_iff_paths f hd hp,hp⟩
end OAI.NumberTheory.Transcendence.Analytic
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Connectivity ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Analytic
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
private lemma twice (A B : Type) {C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra k A] [Algebra k B] [Algebra k C] [Algebra A B] [Algebra A C] [Algebra B C]
    [IsScalarTower k A B] [IsScalarTower k A C] [IsScalarTower k B C] [IsScalarTower A B C]
    {ι : k →+* ℂ} (y : Sol ι C) :
    (y.restrict B).restrict A = y.restrict A :=
  Sol.ext fun a => congrArg _ (IsScalarTower.algebraMap_apply A B C a).symm
lemma exists_projection_through [SmoothCurve k A] (ι : k →+* ℂ)
    (S : Finset (Sol ι A)) :
    ∃ P : Projection k A, ∀ x ∈ S, ∃ y : Sol ι P.B, y.restrict A = x := by
  obtain ⟨T,hT⟩ := Projection.Pair.exists_through ι S
  refine ⟨T.P, fun x hx => ?_⟩
  obtain ⟨y,rfl⟩ := hT x hx
  exact ⟨y.restrict T.P.B, twice ..⟩
theorem CurveTopo.assemblyStep [CurveCoord] : CurveTopo where
  chart x := (CurveCoord.curve).charts x
  loc A _ _ _ _ ι := by
    have : CManifold (Sol ι A) := (isAnalyticCurve_iff.mp CurveCoord.curve).cManifold
    exact CManifold.lpc _
  finite {_ A} _ _ _ _ {ι _} _ f hf hfin := by
    have h : PureDim (Sol ι A) 1 := isAnalyticCurve_iff.mp CurveCoord.curve
    have := h.cManifold
    exact paths_removal (fun x => by rw [(h x).cdim_eq]; decide) f hf.isInducing hfin.countable
section Clopen
variable {ι : k →+* ℂ}
private lemma pair_cover (T : Projection.Pair k A) (x : Sol ι A) :
    x ∈ Set.range (Sol.restrict A (B := T.P.B)) ∨ x ∈ Set.range (Sol.restrict A (B := T.Q.B)) := by
  rw [Sol.range_restrict_away T.P.s, Sol.range_restrict_away T.Q.s]
  have h : IsCoprime (x T.P.s) (x T.Q.s) := T.coprime.map x.toRingHom
  by_cases e : x T.Q.s = 0
  · rw [e] at h
    exact .inl (isCoprime_zero_right.mp h)
  · exact .inr (isUnit_iff_ne_zero.mpr e)
lemma clopen_algebraic [Cover.Clopen] [IsAlgClosed k] [SmoothCurve k A]
    {S : Set (Sol ι A)} (h : IsClopen S) :
    ∃ e : A, IsIdempotentElem e ∧ ∀ x : Sol ι A, x e ≠ 0 ↔ x ∈ S := by
  classical
  let f (x : Sol ι A) : ℂ := if x ∈ S then 1 else 0
  have localE (P : Projection k A) : ∃ e : P.B, ∀ y : Sol ι P.B, y e = f (y.restrict A) := by
    obtain ⟨e,he,hf⟩ := Cover.Clopen.exists_idempotent P.B ι _ (h.preimage (Sol.continuous_restrict A))
    refine ⟨e, fun y => ?_⟩
    unfold f
    split
    · exact (hf y).mpr ‹_›
    · by_contra hn
      exact ‹y.restrict A ∉ S› ((hf y).mp ((mul_eq_left₀ hn).mp (he.map y)))
  obtain ⟨T,-⟩ := Projection.Pair.exists_through (A := A) ι ∅
  obtain ⟨p,hp⟩ := localE T.P
  obtain ⟨q,hq⟩ := localE T.Q
  have eq : algebraMap T.P.B T.R p = algebraMap T.Q.B T.R q := by
    refine ext_points ι fun y => ?_
    rw [← Sol.restrict_apply, ← Sol.restrict_apply, hp, hq, twice, twice]
  obtain ⟨e,hep,heq⟩ := T.glue_funcs eq
  have he (x : Sol ι A) : x e = f x := by
    rcases pair_cover T x with ⟨y,rfl⟩ | ⟨y,rfl⟩
    · rw [Sol.restrict_apply, hep, hp]
    · rw [Sol.restrict_apply, heq, hq]
  refine ⟨e, ext_points ι fun x => ?_, fun x => ?_⟩ <;>
    by_cases hx : x ∈ S <;> simp [he, f, hx]
theorem CurveComponents.assemblyStep [Cover.Clopen] [CurveTopo] : CurveComponents where
  cut {_} _ _ _ {A} _ _ _ {ι} x := by
    have := CurveTopo.loc A ι
    exact clopen_algebraic (S := pathComponent x)
      (by rw [pathComponent_eq_connectedComponent]; exact isClopen_connectedComponent)
end Clopen
open PrimeSpectrum in
lemma connectedSpectrum_iff (R : Type*) [CommRing R] :
    ConnectedSpace (PrimeSpectrum R) ↔
      Nontrivial R ∧ ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1 := by
  constructor
  · intro h
    refine ⟨nonempty_iff_nontrivial.mp h.toNonempty, fun e he => ?_⟩
    rcases preconnectedSpace_iff_clopen.mp h.toPreconnectedSpace (basicOpen e)
        (PrimeSpectrum.isClopen_iff.mpr ⟨e, he, rfl⟩) with h'|h'
    · refine .inl (basicOpen_injOn_isIdempotentElem he IsIdempotentElem.zero (SetLike.ext' ?_))
      simpa using h'
    · refine .inr (basicOpen_injOn_isIdempotentElem he IsIdempotentElem.one (SetLike.ext' ?_))
      simpa using h'
  · rintro ⟨hn,h⟩
    refine { toNonempty := nonempty_iff_nontrivial.mpr hn,
             toPreconnectedSpace := preconnectedSpace_iff_clopen.mpr (fun S hS => ?_) }
    obtain ⟨e,he,rfl⟩ := PrimeSpectrum.isClopen_iff.mp hS
    rcases h e he with rfl|rfl <;> simp
lemma connected_spectrum_iff_sol [Cover.Clopen] [IsAlgClosed k] [SmoothCurve k A]
    (ι : k →+* ℂ) :
    ConnectedSpace (PrimeSpectrum A) ↔ ConnectedSpace (Sol ι A) := by
  rw [connectedSpectrum_iff]
  constructor
  · rintro ⟨hn,h⟩
    obtain ⟨m,hm⟩ := Ideal.exists_maximal A
    obtain ⟨x,_⟩ := Sol.exists_over_maximal ι m
    refine { toNonempty := ⟨x⟩
             toPreconnectedSpace := preconnectedSpace_iff_clopen.mpr (fun S hS => ?_) }
    obtain ⟨e,he,he'⟩ := clopen_algebraic hS
    rcases h e he with rfl|rfl
    · left; ext y; simp [← he' y]
    · right; ext y; simp [← he' y]
  · intro hc
    obtain ⟨x⟩ := hc.toNonempty
    refine ⟨⟨0,1,fun h => by simpa using congrArg x h⟩, fun e he => ?_⟩
    have hi (y : Sol ι A) (hy : y e ≠ 0) : y e = 1 := (mul_eq_left₀ hy).mp (he.map y)
    have cl : IsClopen {y : Sol ι A | y e ≠ 0} := by
      refine ⟨?_, isOpen_ne_fun (Sol.continuous_apply e) continuous_const⟩
      have eq (y : Sol ι A) : y e ≠ 0 ↔ y e = 1 := ⟨hi y,fun h => h.symm ▸ one_ne_zero⟩
      simp_rw [eq]
      exact isClosed_eq (Sol.continuous_apply e) continuous_const
    rcases isClopen_iff.mp cl with h|h
    · refine .inl (ext_points ι fun y => ?_)
      rw [map_zero]
      simpa using Set.ext_iff.mp h y
    · refine .inr (ext_points ι fun y => ?_)
      rw [map_one]
      exact hi y ((Set.ext_iff.mp h y).mpr trivial)
open TensorProduct
lemma specialize_tensor_ne {B : Type} [CommRing B] [IsDomain B] [Algebra k B]
    [Algebra.FiniteType k B] (K : Type) [Field K] [Algebra k K] [IsAlgClosed K]
    {x y : B ⊗[k] A} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ f : B →ₐ[k] K, Algebra.TensorProduct.map f (AlgHom.id k A) x ≠ 0 ∧
      Algebra.TensorProduct.map f (AlgHom.id k A) y ≠ 0 := by
  let b := Module.Free.chooseBasis k A
  let β := (b.baseChange B).repr
  have detect {z} (hz : z ≠ 0) : ∃ i, β z i ≠ 0 := by
    by_contra! h
    exact hz (β.injective (by rw [map_zero]; exact Finsupp.ext h))
  obtain ⟨i, hi⟩ := detect hx
  obtain ⟨j, hj⟩ := detect hy
  have : ∃ p : Sol (algebraMap k K) B, p (β x i * β y j) ≠ 0 := by
    by_contra! h
    exact (mul_ne_zero hi hj) (Sol.eq_of_forall (algebraMap k K) (fun p => by rw [map_zero, h]))
  obtain ⟨p,hp⟩ := this
  let f := Sol.equivAlgHom p
  have eq (z : B ⊗[k] A) (l) :
      f (β z l) =
        (b.baseChange K).repr (Algebra.TensorProduct.map f (AlgHom.id k A) z) l := by
    induction z with
    | zero => simp
    | tmul => simp [β, Module.Basis.baseChange_repr_tmul]
    | add _ _ h g => simp [h,g]
  change f _ ≠ 0 at hp
  rw [map_mul, eq, eq] at hp
  exact ⟨f, fun h => hp (by simp [h]), fun h => hp (by simp [h])⟩
lemma geoConn_iff_of_isAlgClosed (K : Type) [Field K] [Algebra k K] [IsAlgClosed K] :
    GeoConn k A ↔ ConnectedSpace (PrimeSpectrum (K ⊗[k] A)) := by
  refine ⟨fun h => h K, ?_⟩
  rw [connectedSpectrum_iff]
  rintro ⟨hn,h⟩ L _ _
  rw [connectedSpectrum_iff]
  have : Nontrivial A := (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A).toRingHom.domain_nontrivial
  refine ⟨inferInstance, ?_⟩
  intro t ht
  obtain ⟨B,hB,z,hz⟩ := TensorProduct.Algebra.exists_of_fg t
  have := B.fg_iff_finiteType.mp hB
  let j := Algebra.TensorProduct.map B.val (AlgHom.id k A)
  have inj : Function.Injective j :=
    Module.Flat.rTensor_preserves_injective_linearMap B.val.toLinearMap Subtype.val_injective
  change j z = t at hz
  subst t
  have hz : IsIdempotentElem z := inj (by rw [map_mul]; exact ht)
  by_contra! bad
  have h0 : z ≠ 0 := fun e => bad.1 (by rw [e,map_zero])
  have h1 : z - 1 ≠ 0 := sub_ne_zero.mpr fun e => bad.2 (by rw [e,map_one])
  obtain ⟨f,hf,hf'⟩ := specialize_tensor_ne K h0 h1
  rw [map_sub,map_one] at hf'
  exact (h _ (hz.map (Algebra.TensorProduct.map f (AlgHom.id k A)))).elim hf (sub_ne_zero.mp hf')
lemma GeoConn.iff_connectedSpace [IsAlgClosed k] :
    GeoConn k A ↔ ConnectedSpace (PrimeSpectrum A) :=
  (geoConn_iff_of_isAlgClosed k).trans (PrimeSpectrum.homeomorphOfRingEquiv
    (Algebra.TensorProduct.lid k A).toRingEquiv).connectedSpace_iff
theorem CurveConn.assemblyStep [Cover.Clopen] : CurveConn where
  iff_connected A _ _ _ _ σ := by
    let := σ.toAlgebra
    rw [geoConn_iff_of_isAlgClosed ℂ, connected_spectrum_iff_sol (RingHom.id ℂ)]
    exact Sol.tensorHomeomorph.connectedSpace_iff
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.MatOp ===
section
section
noncomputable section
open scoped Matrix Matrix.Norms.Operator Kronecker
open Finset
namespace Matrix
variable {m n p q r s R S : Type*}
section Block
public def prodBlock (A : Matrix (m × p) (n × q) R) : Matrix m n (Matrix p q R) :=
  (comp ..).symm A
variable (A B : Matrix (m × p) (n × q) R) (i : m) (j : n)
theorem prodBlock_injective :
    Function.Injective (prodBlock (m := m) (n := n) (p := p) (q := q) (R := R)) :=
  (comp ..).symm.injective
theorem prodBlock_ext {A B : Matrix (m × p) (n × q) R}
    (h : ∀ i j, A.prodBlock i j = B.prodBlock i j) : A = B :=
  prodBlock_injective (Matrix.ext h)
@[simp]
theorem prodBlock_apply (k l) : A.prodBlock i j k l = A (i, k) (j, l) := rfl
theorem prodBlock_zero [Zero R] : (0 : Matrix (m × p) (n × q) R).prodBlock i j = 0 := rfl
theorem prodBlock_add [Add R] :
    (A + B).prodBlock i j = A.prodBlock i j + B.prodBlock i j := rfl
theorem prodBlock_sub [Sub R] :
    (A - B).prodBlock i j = A.prodBlock i j - B.prodBlock i j := rfl
theorem prodBlock_smul [SMul S R] (a : S) :
    (a • A).prodBlock i j = a • A.prodBlock i j := rfl
theorem prodBlock_sum {ι : Type*} [AddCommMonoid R]
    (t : Finset ι) (F : ι → Matrix (m × p) (n × q) R) (i : m) (j : n) :
    (∑ k ∈ t, F k).prodBlock i j = ∑ k ∈ t, (F k).prodBlock i j := by
  ext; simp only [prodBlock_apply, Matrix.sum_apply]
theorem prodBlock_one [DecidableEq m] [DecidableEq p] [Zero R] [One R] (i' : m) :
    (1 : Matrix (m × p) (m × p) R).prodBlock i i' = if i = i' then 1 else 0 := by
  ext
  by_cases h : i = i' <;> simp [h, Matrix.one_apply]
theorem prodBlock_mul [Fintype n] [Fintype q] [AddCommMonoid R] [Mul R]
    (B : Matrix (n × q) (r × s) R) (i : m) (j : r) :
    (A * B).prodBlock i j = ∑ k, A.prodBlock i k * B.prodBlock k j := by
  ext; simp only [prodBlock_apply, Matrix.mul_apply, Matrix.sum_apply,
    Fintype.sum_prod_type]
theorem prodBlock_kronecker [Semiring R]
    (A : Matrix m n R) (B : Matrix p q R) (i : m) (j : n) :
    (A ⊗ₖ B).prodBlock i j = A i j • B := rfl
end Block
variable [Fintype m] [Fintype n] [Fintype p] [Fintype q] {c : ℝ}
section Basic
variable [SeminormedAddCommGroup R] [SeminormedAddCommGroup S]
theorem opNorm_le_iff {A : Matrix m n R} (hc : 0 ≤ c) :
    ‖A‖ ≤ c ↔ ∀ i, ∑ j, ‖A i j‖ ≤ c := by
  change ‖A‖₊ ≤ ⟨c, hc⟩ ↔ _
  erw [linfty_opNNNorm_def, Finset.sup_le_iff]
  simp only [mem_univ, forall_const]
  refine forall_congr' fun i => ?_
  constructor
  · intro h
    have h' : (↑(∑ j, ‖A i j‖₊) : ℝ) ≤ c := NNReal.coe_le_coe.mpr h
    rw [NNReal.coe_sum] at h'
    exact h'
  · intro h
    have h' : (↑(∑ j, ‖A i j‖₊) : ℝ) ≤ c := by
      rw [NNReal.coe_sum]
      exact h
    exact NNReal.coe_le_coe.mp h'
theorem row_le_opNorm (A : Matrix m n R) (i : m) :
    ∑ j, ‖A i j‖ ≤ ‖A‖ :=
  (opNorm_le_iff (norm_nonneg _)).mp le_rfl i
theorem entry_le_opNorm (A : Matrix m n R) (i : m) (j : n) : ‖A i j‖ ≤ ‖A‖ :=
  le_trans (single_le_sum (fun k _ => norm_nonneg (A i k)) (mem_univ j)) (A.row_le_opNorm i)
theorem opNorm_le_card {A : Matrix m n R} (hc : 0 ≤ c) (h : ∀ i j, ‖A i j‖ ≤ c) :
    ‖A‖ ≤ Fintype.card n * c := by
  refine (opNorm_le_iff (by positivity)).mpr (fun i => ?_)
  simpa [nsmul_eq_mul] using sum_le_card_nsmul univ _ c (fun j _ => h i j)
theorem opNorm_mono {A : Matrix m n R} {B : Matrix m n S}
    (h : ∀ i j, ‖A i j‖ ≤ ‖B i j‖) : ‖A‖ ≤ ‖B‖ :=
  (opNorm_le_iff (norm_nonneg _)).mpr fun i =>
    (sum_le_sum fun j _ => h i j).trans (B.row_le_opNorm i)
theorem opNorm_map_le (A : Matrix m n R) (f : R → S) (hf : ∀ x, ‖f x‖ ≤ ‖x‖) :
    ‖A.map f‖ ≤ ‖A‖ :=
  opNorm_mono fun _ _ => hf _
theorem opNorm_one_le [One R] [NormOneClass R] [DecidableEq m] :
    ‖(1 : Matrix m m R)‖ ≤ 1 := by
  change ‖diagonal (fun _ : m => (1 : R))‖ ≤ 1
  rw [linfty_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => norm_one.le
theorem opNorm_transpose_le (A : Matrix m n R) :
    ‖Aᵀ‖ ≤ Fintype.card m * ‖A‖ :=
  opNorm_le_card (norm_nonneg _) fun _ _ => A.entry_le_opNorm _ _
theorem opNorm_submatrix_le (A : Matrix m n R) (u : p → m) {v : q → n} (hv : Function.Injective v) :
    ‖A.submatrix u v‖ ≤ ‖A‖ := by
  refine (opNorm_le_iff (norm_nonneg _)).mpr fun i => le_trans ?_ (A.row_le_opNorm (u i))
  classical
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (image v univ))
    (fun _ _ _ => norm_nonneg _))
  rw [sum_image hv.injOn]
  exact le_rfl
theorem opNorm_submatrix_equiv (A : Matrix m n R) (u : p ≃ m) (v : q ≃ n) :
    ‖A.submatrix u v‖ = ‖A‖ := by
  refine le_antisymm (A.opNorm_submatrix_le _ v.injective) ?_
  simpa using (A.submatrix u v).opNorm_submatrix_le u.symm v.symm.injective
theorem opNorm_reindex (A : Matrix m n R) (u : m ≃ p) (v : n ≃ q) :
    ‖reindex u v A‖ = ‖A‖ :=
  A.opNorm_submatrix_equiv u.symm v.symm
theorem opNorm_comp_le (A : Matrix m n (Matrix p q R)) :
    ‖comp _ _ _ _ _ A‖ ≤ ‖A‖ := by
  refine (opNorm_le_iff (norm_nonneg _)).mpr fun i => le_trans ?_ (A.row_le_opNorm i.1)
  rw [Fintype.sum_prod_type]
  exact sum_le_sum (fun j _ => (A i.1 j).row_le_opNorm i.2)
theorem opNorm_le_prodBlock (A : Matrix (m × p) (n × q) R) :
    ‖A‖ ≤ ‖A.prodBlock‖ :=
  A.prodBlock.opNorm_comp_le
theorem opNorm_le_card_block {A : Matrix (m × p) (n × q) R} (hc : 0 ≤ c)
    (h : ∀ i j, ‖A.prodBlock i j‖ ≤ c) :
    ‖A‖ ≤ Fintype.card n * c :=
  A.opNorm_le_prodBlock.trans (opNorm_le_card hc h)
theorem opNorm_block_le (A : Matrix (m × p) (n × q) R) (i j) :
    ‖A.prodBlock i j‖ ≤ ‖A‖ :=
  A.opNorm_submatrix_le (Prod.mk i) (v := Prod.mk j) (fun _ _ => congrArg Prod.snd)
theorem opNorm_fromRows_le (A : Matrix m n R) (B : Matrix p n R) :
    ‖fromRows A B‖ ≤ max ‖A‖ ‖B‖ := by
  rw [opNorm_le_iff (by positivity)]
  rintro (i | i)
  · exact (A.row_le_opNorm i).trans (le_max_left _ _)
  · exact (B.row_le_opNorm i).trans (le_max_right _ _)
theorem opNorm_fromCols_le (A : Matrix m n R) (B : Matrix m q R) :
    ‖fromCols A B‖ ≤ ‖A‖ + ‖B‖ := by
  rw [opNorm_le_iff (by positivity)]
  intro i
  rw [Fintype.sum_sum_type]
  exact add_le_add (A.row_le_opNorm i) (B.row_le_opNorm i)
theorem opNorm_fromBlocks_le (A : Matrix m n R) (B : Matrix m q R)
    (C : Matrix p n R) (D : Matrix p q R) :
    ‖fromBlocks A B C D‖ ≤ max (‖A‖ + ‖B‖) (‖C‖ + ‖D‖) := by
  rw [← fromRows_fromCols_eq_fromBlocks]
  exact (opNorm_fromRows_le ..).trans
    (max_le_max (opNorm_fromCols_le A B) (opNorm_fromCols_le C D))
theorem opNorm_blockDiagonal_le [DecidableEq p] {A : p → Matrix m n R}
    (hc : 0 ≤ c) (h : ∀ i, ‖A i‖ ≤ c) :
    ‖blockDiagonal A‖ ≤ c := by
  rw [opNorm_le_iff hc]
  rintro ⟨i, k⟩
  rw [Fintype.sum_prod_type]
  refine le_trans ?_ (((A k).row_le_opNorm i).trans (h k))
  simp [blockDiagonal_apply, apply_ite (‖·‖)]
theorem opNorm_blockDiagonal'_le [DecidableEq p] {ι κ : p → Type*}
    [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]
    {A : ∀ i, Matrix (ι i) (κ i) R}
    (hc : 0 ≤ c) (h : ∀ i, ‖A i‖ ≤ c) :
    ‖blockDiagonal' A‖ ≤ c := by
  rw [opNorm_le_iff hc]
  rintro ⟨k, i⟩
  rw [Fintype.sum_sigma, sum_eq_single_of_mem k (mem_univ _)]
  · simp only [blockDiagonal'_apply_eq]
    exact ((A k).row_le_opNorm i).trans (h k)
  intro k' _ hk
  simp only [blockDiagonal'_apply_ne _ _ _ hk.symm, norm_zero, sum_const_zero]
end Basic
theorem opNorm_kronecker_le [NonUnitalSeminormedRing R]
    (A : Matrix m n R) (B : Matrix p q R) :
    ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
  refine (opNorm_le_iff (by positivity)).mpr fun i =>
    le_trans ?_ (mul_le_mul (A.row_le_opNorm i.1) (B.row_le_opNorm i.2)
      (sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _))
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => norm_mul_le _ _
namespace Norms.Operator
scoped instance opCompleteSpace [SeminormedAddCommGroup R] [CompleteSpace R] :
    @CompleteSpace (Matrix m n R) Matrix.linftyOpSeminormedAddCommGroup.toUniformSpace :=
  (inferInstance : CompleteSpace (m → n → R))
end Norms.Operator
section Analytic
variable {K E : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup E] [NormedSpace K E] {x : E}
theorem analyticAt_op_iff [NormedAddCommGroup R] [NormedSpace K R] {f : E → Matrix m n R} :
    AnalyticAt K f x ↔ ∀ i j, AnalyticAt K (fun z => f z i j) x := by
  have ha : AnalyticAt K f x ↔ AnalyticAt K (fun z i j => f z i j) x := by
    let e : Matrix m n R ≃L[K] (m → n → R) := ContinuousLinearEquiv.refl K _
    constructor
    · exact fun h => (e.analyticAt _).comp h
    · exact fun h => (e.symm.analyticAt _).comp (f := fun z i j => f z i j) h
  rw [ha, analyticAt_pi_iff (f := fun i z j => f z i j)]
  exact forall_congr' fun i => analyticAt_pi_iff (f := fun j z => f z i j)
theorem _root_.AnalyticAt.op_apply [NormedAddCommGroup R] [NormedSpace K R]
    {f : E → Matrix m n R} (h : AnalyticAt K f x) (i j) :
    AnalyticAt K (fun z => f z i j) x :=
  analyticAt_op_iff.mp h i j
theorem _root_.AnalyticAt.op_mul [NormedRing R] [NormedAlgebra K R]
    {f : E → Matrix m n R} {g : E → Matrix n p R}
    (h : AnalyticAt K f x) (k : AnalyticAt K g x) :
    AnalyticAt K (fun z => f z * g z) x :=
  analyticAt_op_iff.mpr fun i j =>
    Finset.analyticAt_fun_sum _ fun t _ => (h.op_apply i t).fun_mul (k.op_apply t j)
theorem _root_.AnalyticAt.op_inv [NormedCommRing R] [NormedAlgebra K R] [CompleteSpace R]
    [DecidableEq m] {f : E → Matrix m m R} (h : AnalyticAt K f x) (k : IsUnit (f x)) :
    AnalyticAt K (fun z => (f z)⁻¹) x := by
  simp only [nonsing_inv_eq_ringInverse]
  exact (analyticAt_inverse k.unit).comp (f := f) (x := x) h
end Analytic
end Matrix
namespace OAI.NumberTheory.Transcendence.MatrixApprox
variable {m n R : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup R]
  {A : Matrix m n R} {c : ℝ}
theorem MatSmall.of_op (h : ‖A‖ ≤ Real.exp c) : MatSmall c A :=
  fun i j => (A.entry_le_opNorm i j).trans h
theorem MatSmall.op (h : MatSmall c A) :
    ‖A‖ ≤ Fintype.card n * Real.exp c :=
  Matrix.opNorm_le_card (Real.exp_pos c).le h
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.ProdSwap ===
section
section
open scoped Kronecker
variable {m n k p q r R : Type*}
namespace Matrix
public def prodSwap (A : Matrix (m × p) (n × q) R) :
    Matrix (p × m) (q × n) R :=
  A.submatrix Prod.swap Prod.swap
variable (A B : Matrix (m × p) (n × q) R)
@[simp] theorem prodSwap_apply (i j) :
    A.prodSwap i j = A i.swap j.swap := rfl
@[simp] theorem prodSwap_prodSwap : A.prodSwap.prodSwap = A := rfl
theorem prodSwap_injective :
    Function.Injective (prodSwap (m := m) (n := n) (p := p) (q := q) (R := R)) :=
  Function.LeftInverse.injective (g := prodSwap) prodSwap_prodSwap
theorem prodSwap_zero [Zero R] :
    (0 : Matrix (m × p) (n × q) R).prodSwap = 0 := rfl
theorem prodSwap_add [Add R] :
    (A + B).prodSwap = A.prodSwap + B.prodSwap := rfl
theorem prodSwap_sub [Sub R] :
    (A - B).prodSwap = A.prodSwap - B.prodSwap := rfl
theorem prodSwap_smul {S : Type*} [SMul S R] (x : S) :
    (x • A).prodSwap = x • A.prodSwap := rfl
theorem prodSwap_sum {ι : Type*} [AddCommMonoid R] (s : Finset ι)
    (f : ι → Matrix (m × p) (n × q) R) :
    (∑ i ∈ s, f i).prodSwap = ∑ i ∈ s, (f i).prodSwap := by
  ext
  simp only [prodSwap_apply, Matrix.sum_apply]
theorem prodSwap_mul [Fintype n] [Fintype q] [AddCommMonoid R] [Mul R]
    (C : Matrix (n × q) (k × r) R) :
    (A * C).prodSwap = A.prodSwap * C.prodSwap :=
  (submatrix_mul_equiv A C _ (Equiv.prodComm ..) _).symm
theorem prodSwap_one [DecidableEq m] [DecidableEq p] [Zero R] [One R] :
    (1 : Matrix (m × p) (m × p) R).prodSwap = 1 := by
  ext
  simp [Matrix.one_apply]
theorem prodSwap_kron [CommMonoid R] (a : Matrix m n R) (b : Matrix p q R) :
    (a ⊗ₖ b).prodSwap = b ⊗ₖ a :=
  Matrix.ext fun _ _ => mul_comm _ _
variable [Semiring R]
theorem prodBlock_one_kron [DecidableEq m] (b : Matrix p q R) (i j : m) :
    ((1 : Matrix m m R) ⊗ₖ b).prodBlock i j = if i = j then b else 0 := by
  rw [prodBlock_kronecker, one_apply]
  split <;> simp
theorem prodBlock_mul_one_kron [Fintype n] [Fintype q] [DecidableEq n]
    (b : Matrix q r R) (i : m) (j : n) :
    (A * ((1 : Matrix n n R) ⊗ₖ b)).prodBlock i j = A.prodBlock i j * b := by
  rw [prodBlock_mul, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [prodBlock_one_kron]
  · intro _ _ h
    rw [prodBlock_one_kron, if_neg h, Matrix.mul_zero]
theorem prodBlock_one_kron_mul [Fintype m] [Fintype p] [DecidableEq m]
    (b : Matrix r p R) (i : m) (j : n) :
    (((1 : Matrix m m R) ⊗ₖ b) * A).prodBlock i j = b * A.prodBlock i j := by
  rw [prodBlock_mul, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [prodBlock_one_kron]
  · intro _ _ h
    rw [prodBlock_one_kron, if_neg h.symm, Matrix.zero_mul]
theorem sum_kron_prodBlock [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] :
    ∑ i, ∑ j, single i j 1 ⊗ₖ A.prodBlock i j = A := by
  ext
  simp [Matrix.sum_apply, single_apply, ite_mul, ite_and, Finset.sum_ite_irrel]
end Matrix
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open Real (log)
variable [NormedField R] {A B : Matrix (m × p) (n × q) R} {a b : ℝ}
theorem Near.prodSwap [Fintype n] [Fintype q] (h : Near a b A B) :
    Near a b A.prodSwap B.prodSwap :=
  h.submatrix _ _
namespace MatSmall
theorem prodSwap (h : MatSmall a A) : MatSmall a A.prodSwap :=
  h.submatrix _ _
theorem prodSwap_iff : MatSmall a A.prodSwap ↔ MatSmall a A :=
  ⟨fun h => h.prodSwap, prodSwap⟩
theorem prodBlock (h : MatSmall a A) (i j) : MatSmall a (A.prodBlock i j) :=
  h.submatrix _ _
theorem prodBlock_iff : MatSmall a A ↔ ∀ i j, MatSmall a (A.prodBlock i j) :=
  ⟨prodBlock, fun h i j => h i.1 j.1 i.2 j.2⟩
theorem mul_one_kron [Fintype n] [Fintype q] [DecidableEq n]
    {c : Matrix q r R} (h : MatSmall a A) (hc : MatSmall b c) :
    MatSmall (a+b + log (Fintype.card q)) (A * ((1 : Matrix n n R) ⊗ₖ c)) := by
  refine prodBlock_iff.mpr fun i j => ?_
  rw [prodBlock_mul_one_kron]
  exact (h.prodBlock i j).mul hc
theorem one_kron_mul [Fintype m] [Fintype p] [DecidableEq m]
    {c : Matrix r p R} (hc : MatSmall b c) (h : MatSmall a A) :
    MatSmall (b+a + log (Fintype.card p)) (((1 : Matrix m m R) ⊗ₖ c) * A) := by
  refine prodBlock_iff.mpr fun i j => ?_
  rw [prodBlock_one_kron_mul]
  exact hc.mul (h.prodBlock i j)
theorem mul_kron_one [Fintype n] [Fintype q] [DecidableEq q]
    {c : Matrix n k R} (h : MatSmall a A) (hc : MatSmall b c) :
    MatSmall (a+b + log (Fintype.card n)) (A * (c ⊗ₖ (1 : Matrix q q R))) := by
  rw [← prodSwap_iff, prodSwap_mul, prodSwap_kron]
  exact h.prodSwap.mul_one_kron hc
theorem kron_one_mul [Fintype m] [Fintype p] [DecidableEq p]
    {c : Matrix k m R} (hc : MatSmall b c) (h : MatSmall a A) :
    MatSmall (b+a + log (Fintype.card m)) ((c ⊗ₖ (1 : Matrix p p R)) * A) := by
  rw [← prodSwap_iff, prodSwap_mul, prodSwap_kron]
  exact hc.one_kron_mul h.prodSwap
end MatSmall
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Continuation.Model ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Continuation
open Matrix MatrixApprox
open Real (log)
open scoped Kronecker
variable {X Y X' Y' : Type*} {m n : ℕ}
  {S : Set (Matrix X Y ℂ)} {F M : Matrix (X × Fin m) (Y × Fin n) ℂ}
  {h p r j : ℝ} {d : ℂ} {g : Matrix X Y ℂ}
theorem kron_mem_allowed {a : Matrix X Y ℂ} (ha : a ∈ S)
    (c : Matrix (Fin m) (Fin n) ℂ) :
    a ⊗ₖ c ∈ allowed m n S :=
  Submodule.subset_span ⟨a, ha, c, rfl⟩
theorem kron_mem_allowed_of_mem_span {a : Matrix X Y ℂ}
    (ha : a ∈ Submodule.span ℂ S) (c : Matrix (Fin m) (Fin n) ℂ) :
    a ⊗ₖ c ∈ allowed m n S := by
  induction ha using Submodule.span_induction with
  | mem _ ha => exact kron_mem_allowed ha _
  | zero => rw [zero_kronecker]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [add_kronecker]; exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => rw [smul_kronecker]; exact Submodule.smul_mem _ _ hx
theorem mem_allowed_iff :
    F ∈ allowed m n S ↔ ∀ i k, F.prodSwap.prodBlock i k ∈ Submodule.span ℂ S := by
  constructor
  · intro hf i k
    unfold allowed at hf
    induction hf using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨a, ha, c, rfl⟩ := hx
      rw [prodSwap_kron, prodBlock_kronecker]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ha)
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul _ _ _ hx => exact Submodule.smul_mem _ _ hx
  · intro hf
    rw [← prodSwap_prodSwap F, ← sum_kron_prodBlock F.prodSwap]
    simp only [prodSwap_sum, prodSwap_kron]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ =>
      kron_mem_allowed_of_mem_span (hf i k) _
theorem allowed_mono {S' : Set (Matrix X Y ℂ)} (h : S ⊆ S') :
    allowed m n S ≤ allowed m n S' :=
  fun _ hf => mem_allowed_iff.mpr fun i k =>
    Submodule.span_mono h (mem_allowed_iff.mp hf i k)
theorem HasModel.mono [Fintype Y] [DecidableEq Y] (hf : HasModel h p r j S d g F)
    {h' p' r' j' : ℝ} (hh : h ≤ h') (hp : p ≤ p') (hr : r ≤ r') (hj : j ≤ j') :
    HasModel h' p' r' j' S d g F := by
  obtain ⟨h1, h2, M, h3, h4, h5, h6⟩ := hf
  exact ⟨h1.mono hh, h2.mono hj, M, h3, h4.mono hh, h5.mono hj, h6.mono hr hp⟩
theorem HasModel.widen [Fintype Y] [DecidableEq Y] (hf : HasModel h p r j S d g F)
    {S' : Set (Matrix X Y ℂ)} (hs : S ⊆ S') :
    HasModel h p r j S' d g F := by
  obtain ⟨h1, h2, M, h3, h4⟩ := hf
  exact ⟨h1, h2, M, allowed_mono hs h3, h4⟩
variable [Fintype X] [Fintype Y] (a : Matrix Y Y' ℂ) (b : Matrix X' X ℂ)
  {S' : Set (Matrix X' Y' ℂ)} {u v c : ℝ}
public def gauge :
    Matrix (X × Fin m) (Y × Fin n) ℂ →ₗ[ℂ] Matrix (X' × Fin m) (Y' × Fin n) ℂ where
  toFun F :=
    (b ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * F *
      (a ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))
  map_add' := by intros; rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' := by intros; rw [Matrix.mul_smul, Matrix.smul_mul]; rfl
theorem gauge_kron (g : Matrix X Y ℂ) (D : Matrix (Fin m) (Fin n) ℂ) :
    gauge a b (g ⊗ₖ D) = (b * g * a) ⊗ₖ D := by
  simp only [gauge, LinearMap.coe_mk, AddHom.coe_mk,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
theorem gauge_allowed (hf : F ∈ allowed m n S) (hs : ∀ g ∈ S, b * g * a ∈ S') :
    gauge a b F ∈ allowed m n S' := by
  suffices allowed m n S ≤ (allowed m n S').comap (gauge a b) from this hf
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, D, rfl⟩
  change gauge a b _ ∈ allowed m n S'
  rw [gauge_kron]
  exact kron_mem_allowed (hs x hx) D
theorem cut_gauge [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] (d : ℂ)
    (F : Matrix (X × Fin m) (Y × Fin n) ℂ) :
    cut d (gauge a b F) = gauge a b (cut d F) := by
  simp only [gauge, LinearMap.coe_mk, AddHom.coe_mk, cut, Matrix.mul_assoc,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
variable {a b}
theorem small_gauge (hf : MatSmall h F) (ha : MatSmall u a) (hb : MatSmall v b)
    (hc : u + v + log (Fintype.card X) + log (Fintype.card Y) ≤ c) :
    MatSmall (h+c) (gauge a b F) :=
  ((hb.kron_one_mul hf).mul_kron_one ha).mono (by linarith only [hc])
variable [Fintype Y'] [DecidableEq Y] [DecidableEq Y']
theorem HasModel.transform (hf : HasModel h p r j S d g F)
    (ha : MatSmall u a) (hb : MatSmall v b)
    (hc : u + v + log (Fintype.card X) + log (Fintype.card Y) ≤ c)
    (hs : ∀ x ∈ S, b * x * a ∈ S') :
    HasModel (h+c) (p+c) r (j+c) S' d (b * g * a) (gauge a b F) := by
  obtain ⟨h1, h2, M, h3, h4, h5, L, hl, he⟩ := hf
  refine ⟨small_gauge h1 ha hb hc, ?_, _, gauge_allowed a b h3 hs,
    small_gauge h4 ha hb hc, ?_, gauge a b L, ?_, ?_⟩
  · rw [cut_gauge, ← gauge_kron, ← map_sub]
    exact small_gauge h2 ha hb hc
  · rw [cut_gauge, ← gauge_kron, ← map_sub]
    exact small_gauge h5 ha hb hc
  · exact (hl.mul_left _).mul_right _
  · rw [← map_sub, ← map_sub]
    exact small_gauge he ha hb hc
end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Continuation.System ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Continuation
open Kernel Matrix Metric Filter
open Real (exp)
open scoped Matrix.Norms.Operator Topology Kronecker
variable {A : Finset ℂ} {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace System
open Path.Homotopic.Quotient
variable (s : System A ι) {x y z : U A} {R : ℝ}
theorem mul_symm (p : πpath x y) : s.T p * s.T p.symm = 1 := by
  rw [← s.trans, symm_trans, s.refl]
theorem symm_mul (p : πpath x y) : s.T p.symm * s.T p = 1 := by
  rw [← s.trans, trans_symm, s.refl]
theorem symm (p : πpath x y) : s.T p.symm = (s.T p)⁻¹ :=
  (inv_eq_right_inv (s.mul_symm p)).symm
public def iso (p : πpath x y) : (Matrix ι ι ℂ)ˣ :=
  ⟨s.T p, s.T p.symm, s.mul_symm p, s.symm_mul p⟩
public def forward (x : U A) (w : ℂ) : Matrix ι ι ℂ :=
  s.T (direct x (toU A w))
public def backward (x : U A) (w : ℂ) : Matrix ι ι ℂ :=
  s.T (direct (toU A w) x)
theorem forward_mul_backward (x : U A) (w : ℂ) :
    s.forward x w * s.backward x w = 1 := by
  simpa [forward, backward, direct_symm] using s.mul_symm (direct x (toU A w))
theorem backward_mul_forward (x : U A) (w : ℂ) :
    s.backward x w * s.forward x w = 1 := by
  simpa [forward, backward, direct_symm] using s.symm_mul (direct x (toU A w))
@[simp] theorem forward_coe (x y : U A) : s.forward x y = s.T (direct x y) := by
  rw [forward, toU_coe]
@[simp] theorem backward_coe (x y : U A) : s.backward x y = s.T (direct y x) := by
  rw [backward, toU_coe]
theorem forward_center (x : U A) : AnalyticAt ℂ (s.forward x) (x : ℂ) :=
  analyticAt_op_iff.mpr (s.analytic x)
theorem backward_center (x : U A) : AnalyticAt ℂ (s.backward x) (x : ℂ) :=
  analyticAt_op_iff.mpr (s.analytic_rev x)
theorem analytic_direct (h : segment ℝ (x : ℂ) y ⊆ U A) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => s.T (direct (toU A p.1) (toU A p.2))) (x,y) := by
  have ha : AnalyticAt ℂ (fun p : ℂ × ℂ =>
      s.forward y p.2 * s.T (direct x y) * s.backward x p.1) (x,y) :=
    (((s.forward_center y).comp_of_eq analyticAt_snd rfl).op_mul analyticAt_const).op_mul
      ((s.backward_center x).comp_of_eq analyticAt_fst rfl)
  refine ha.congr ?_
  have ht : Tendsto (fun p : ℂ × ℂ => (toU A p.1, toU A p.2)) (𝓝 (x,y)) (𝓝 (x,y)) :=
    ((tendsto_toU x).comp (continuous_fst.continuousAt (x := ((x:ℂ),(y:ℂ))))).prodMk_nhds
      ((tendsto_toU y).comp (continuous_snd.continuousAt (x := ((x:ℂ),(y:ℂ)))))
  filter_upwards [ht.eventually (eventually_direct_square h)] with p hp
  rw [forward, ← s.trans, hp, s.trans, Matrix.mul_assoc,
    show s.T (direct x (toU A p.1)) * _ = 1 from s.forward_mul_backward x p.1, Matrix.mul_one]
theorem continuous_direct (h : segment ℝ (x : ℂ) y ⊆ U A) :
    ContinuousAt (fun p : U A × U A => s.T (direct p.1 p.2)) (x,y) := by
  have ht : ContinuousAt (fun p : U A × U A => ((p.1 : ℂ), (p.2 : ℂ))) (x,y) :=
    (continuous_fst.subtype_val.prodMk continuous_snd.subtype_val).continuousAt
  refine ((s.analytic_direct h).continuousAt.comp_of_eq ht rfl).congr ?_
  exact .of_forall fun p => by simp only [Function.comp_apply]; rw [toU_coe, toU_coe]
theorem forward_germ (h : segment ℝ (x : ℂ) y ⊆ U A) :
    s.forward x =ᶠ[𝓝 (y : ℂ)] (fun w => s.forward y w * s.T (direct x y)) := by
  filter_upwards [(tendsto_toU y).eventually (eventually_direct_trans h)] with w hw
  rw [forward, forward, ← s.trans, hw]
theorem backward_germ (h : segment ℝ (x : ℂ) y ⊆ U A) :
    s.backward x =ᶠ[𝓝 (y : ℂ)] (fun w => s.T (direct y x) * s.backward y w) := by
  rw [segment_symm] at h
  filter_upwards [(tendsto_toU y).eventually (eventually_direct_trans_left h)] with w hw
  rw [backward, backward, ← s.trans, hw]
theorem analytic_forward {w : ℂ} (h : segment ℝ (x : ℂ) w ⊆ U A) :
    AnalyticAt ℂ (s.forward x) w := by
  let y : U A := ⟨w, h (right_mem_segment ..)⟩
  exact ((s.forward_center y).op_mul analyticAt_const).congr (s.forward_germ (y := y) h).symm
theorem analytic_backward {w : ℂ} (h : segment ℝ (x : ℂ) w ⊆ U A) :
    AnalyticAt ℂ (s.backward x) w := by
  let y : U A := ⟨w, h (right_mem_segment ..)⟩
  exact (analyticAt_const.op_mul (s.backward_center y)).congr (s.backward_germ (y := y) h).symm
public def Control (R b : ℝ) : Prop :=
  ∀ ⦃x y : U A⦄, Edge R x y → ‖s.T (direct x y)‖ ≤ exp b
theorem exists_control (hR : 0 < R) : ∃ b : ℝ, 1 ≤ b ∧ s.Control R b := by
  have hc : ContinuousOn (fun p : U A × U A => s.T (direct p.1 p.2))
      {p | Edge R p.1 p.2} := by
    rintro ⟨x,y⟩ hp
    exact (s.continuous_direct (Edge.segment_subset hp)).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_edges A hR).bddAbove_image hc.norm
  refine ⟨max C 1, le_max_right .., fun x y h => ?_⟩
  exact (hC ⟨(x,y),h,rfl⟩).trans
    ((le_max_left ..).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
variable {s} {b : ℝ}
theorem Control.short (h : s.Control R b) {p : πpath x y} {n : ℕ}
    (hp : Short R n p) : ‖s.T p‖ ≤ exp (n * b) := by
  induction hp with
  | refl => simpa [s.refl] using opNorm_one_le
  | step _ he ih =>
    rw [s.trans, Nat.cast_add, add_mul, Nat.cast_one, one_mul,
      add_comm, Real.exp_add]
    exact (norm_mul_le ..).trans (mul_le_mul (h he) ih (norm_nonneg _) (Real.exp_nonneg _))
theorem Control.weaken (h : s.Control R b) {b' : ℝ} (hb : b ≤ b') :
    s.Control R b' :=
  fun _ _ he => (h he).trans (Real.exp_le_exp.mpr hb)
theorem Control.restrict (h : s.Control R b) {S : ℝ} (hS : 0 < S) (hle : S ≤ R) :
    s.Control S b :=
  fun _ _ he => h (he.mono hS hle)
end System
variable {z : ℕ → U A} {R δ : ℝ} {t i : ℕ}
open Path.Homotopic.Quotient
theorem path_step (z : ℕ → U A) (i : ℕ) :
    path (i+1) z = (path i z).trans (direct (z i) (z (i+1))) := by
  induction i generalizing z with
  | zero => simp [path]
  | succ i ih =>
    rw [path, ih, ← trans_assoc]
    rfl
theorem Chain.edge (hz : Chain R δ t z) (hδ : δ ≤ 1 / R / 2) (hi : i < t) :
    Edge R (z i) (z (i+1)) :=
  .of_dist (hz.inCore hi.le) (hz.inCore hi) ((hz.dist_le hi).trans hδ)
theorem Chain.short (hz : Chain R δ t z) (hδ : δ ≤ 1 / R / 2) (hi : i ≤ t) :
    Short R i (path i z) := by
  induction i with
  | zero => exact Short.refl (hz.inCore hi)
  | succ i ih =>
    rw [path_step]
    exact (ih (Nat.le_of_succ_le hi)).step (hz.edge hδ hi)
namespace System
variable (s : System A ι)
public def along (z : ℕ → U A) (i : ℕ) (w : ℂ) : Matrix ι ι ℂ :=
  s.forward (z i) w * s.T (path i z)
theorem along_zero : s.along z 0 = s.forward (z 0) := by
  ext w
  simp [along, path, s.refl]
theorem along_germ (hz : Chain R δ t z) (hδ : δ ≤ 1 / R / 2) (hi : i < t) :
    s.along z i =ᶠ[𝓝 (z (i+1) : ℂ)] s.along z (i+1) := by
  filter_upwards [s.forward_germ (hz.edge hδ hi).segment_subset] with w hw
  rw [along, along, hw, path_step, s.trans, Matrix.mul_assoc]
theorem analytic_along {w : ℂ} (h : segment ℝ (z i : ℂ) w ⊆ U A) :
    AnalyticAt ℂ (s.along z i) w :=
  (s.analytic_forward h).op_mul analyticAt_const
end System
end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Continuation.Parameters ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Continuation
public def pathLen (D Y : ℝ) (t : ℕ) : ℕ :=
  t + 1 + ⌈D * Y^2⌉₊
public structure Room (D X Y : ℝ) (t m h : ℕ) : Prop where
  one_le_D : 1 ≤ D
  one_le_X : 1 ≤ X
  Ylarge : 100 * D ≤ Y
  hlarge : 4 ≤ h
  cost : 4 * D * h ≤ m
  prec : 4 * X * m ≤ Y * h / 4
  degree : (t : ℝ) * ⌈D * h⌉₊ ≤ m / X
  testing : D * Y ≤ X^20
  charge : pathLen D Y t * (2 * (m / X^20)) ≤ h / 100
  length : pathLen D Y t + ⌈Y⌉₊ * pathLen D Y t ≤ ⌈X^20⌉₊
namespace Room
variable {D X Y : ℝ} {t m h : ℕ} (r : Room D X Y t m h)
section
include r
lemma one_le_Y : 1 ≤ Y := by linarith [r.one_le_D, r.Ylarge]
lemma Ypos : 0 < Y := one_pos.trans_le r.one_le_Y
lemma Dpos : 0 < D := one_pos.trans_le r.one_le_D
lemma Xpos : 0 < X := one_pos.trans_le r.one_le_X
lemma h_le_m : (h : ℝ) ≤ m :=
  (le_mul_of_one_le_left (Nat.cast_nonneg _) (show 1 ≤ 4 * D by linarith [r.one_le_D])).trans r.cost
lemma slope : 2 * (m / X^20) ≤ h / (D * Y) := by
  rw [le_div_iff₀' (mul_pos r.Dpos r.Ypos)]
  have hX := r.Xpos
  have hl : D * Y ≤ pathLen D Y t := calc
    _ ≤ D * Y^2 :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ r.one_le_Y (by decide)) r.Dpos.le
    _ ≤ ⌈D * Y^2⌉₊ := Nat.le_ceil _
    _ ≤ _ := by unfold pathLen; exact_mod_cast Nat.le_add_left ..
  exact (mul_le_mul_of_nonneg_right hl (by positivity)).trans
    (r.charge.trans (div_le_self (by positivity) (by norm_num)))
end
private lemma ceil2 {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
  exact (Nat.ceil_lt_add_one (zero_le_one.trans hx)).le.trans (by linarith)
lemma exists_room (hd : 1 ≤ D)
    (hx : 1000 * D * (t + 1) ≤ X) (hm : X^20 ≤ m) :
    ∃ Y h, Room D X Y t m h := by
  have hd' := zero_le_one.trans hd
  have hdx : 1000 * D ≤ X :=
    (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_left (by positivity))).trans hx
  have ht : (t : ℝ) + 1 ≤ X :=
    (le_mul_of_one_le_left (by positivity)
      (show 1 ≤ 1000 * D by linarith only [hd])).trans hx
  have hx' : 1000 ≤ X := by linarith only [hdx, hd]
  have hx1 : 1 ≤ X := by linarith only [hx']
  have hx0 : 0 < X := one_pos.trans_le hx1
  have hxs : X ≤ m / X^2 := by
    rw [le_div_iff₀ (by positivity), ← pow_succ']
    exact (pow_le_pow_right₀ hx1 (by decide : 3 ≤ 20)).trans hm
  let h := ⌈m / X^2⌉₊
  have hl : m / X^2 ≤ h := Nat.le_ceil _
  have hh : 1000 ≤ (h : ℝ) := hx'.trans (hxs.trans hl)
  have maxcost : (t+1) * (4 * D * h) ≤ m / X := calc
    _ = (8 * D * (t+1)) * (h / 2) := by ring
    _ ≤ X * (m / X^2) := by
      have hh' : (h : ℝ) / 2 ≤ m / X^2 :=
        (div_le_iff₀' (by norm_num)).mpr (ceil2 (hx1.trans hxs))
      gcongr
      refine le_trans ?_ hx
      gcongr; norm_num
    _ = _ := by field_simp
  have hpow (k : ℕ) (hk : k ≠ 0) : 1000 ≤ X^k :=
    hx'.trans (le_self_pow₀ hx1 hk)
  have hdX : D ≤ X := by linarith only [hdx, hd]
  have hlen : (pathLen D (X^4) t : ℝ) ≤ X^10 := by
    rw [pathLen, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ X + (D * (X^4)^2 + 1) :=
        add_le_add ht (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ X^9 + (X * (X^4)^2 + X^9) := by
        exact add_le_add (le_self_pow₀ hx1 (by decide))
          (add_le_add (mul_le_mul_of_nonneg_right hdX (by positivity)) (one_le_pow₀ hx1))
      _ = 3 * X^9 := by ring
      _ ≤ X * X^9 := by gcongr; linarith only [hx']
      _ = X^10 := (pow_succ' ..).symm
  refine ⟨X^4, h, hd, hx1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (show 100 * D ≤ X by linarith only [hdx, hd]).trans
      (le_self_pow₀ hx1 (by decide))
  · exact_mod_cast (by linarith only [hh] : 4 ≤ (h : ℝ))
  · exact (le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans
        (maxcost.trans (div_le_self (by positivity) hx1))
  · calc
      _ ≤ (X / 4) * X * m := by gcongr; linarith only [hx']
      _ = X^4 * (m / X^2) / 4 := by field_simp
      _ ≤ _ := by gcongr
  · have : (⌈D * h⌉₊ : ℝ) ≤ 4 * D * h :=
      (ceil2 (one_le_mul_of_one_le_of_one_le hd (by linarith only [hh]))).trans
        (by rw [mul_assoc]; gcongr; norm_num)
    refine le_trans ?_ maxcost
    gcongr; exact le_add_of_nonneg_right zero_le_one
  · calc
      _ ≤ X * X^4 := by gcongr
      _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ hx1 (by decide)
  · calc
      _ ≤ X^10 * ((X^8 / 100) * (m / X^20)) := by
        gcongr
        linarith only [hpow 8 (by decide)]
      _ = (m / X^2) / 100 := by field_simp
      _ ≤ _ := by gcongr
  · rw [← Nat.cast_le (α := ℝ), Nat.cast_add, Nat.cast_mul, ← one_add_mul]
    calc
      _ ≤ (1 + 2 * X^4) * X^10 := by
        gcongr
        exact ceil2 (one_le_pow₀ hx1)
      _ ≤ (X^6 * X^4) * X^10 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : 3 * X^4 ≤ X^6 * X^4 := by
          gcongr; linarith only [hpow 6 (by decide)]
        linarith only [this, hpow 4 (by decide)]
      _ = X^20 := by ring
      _ ≤ _ := Nat.le_ceil _
end Room
end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Localization.Poly ===
section
noncomputable section
open Set
namespace OAI.NumberTheory.Transcendence.Curves.Kernel
variable {M N T ι : Type*} {n m : ℕ}
namespace Poly
section
variable [AddCommGroup M] [Module ℂ M] {P Q : ℂ → M}
variable [AddCommGroup N] [Module ℂ N]
variable [AddCommGroup T] [Module ℂ T]
lemma congr (hP : Poly n P) (h : ∀ z, P z = Q z) : Poly n Q :=
  funext h ▸ hP
lemma zero : Poly n (fun _ => (0 : M)) :=
  ⟨fun _ => 0, by simp⟩
lemma add (hP : Poly n P) (hQ : Poly n Q) :
    Poly n (fun z => P z + Q z) := by
  obtain ⟨f, hf⟩ := hP
  obtain ⟨g, hg⟩ := hQ
  exact ⟨fun i => f i + g i, by simp_rw [hf, hg, smul_add, Finset.sum_add_distrib]; simp⟩
lemma map (hP : Poly n P) (f : M →ₗ[ℂ] N) :
    Poly n (fun z => f (P z)) := by
  obtain ⟨g, hg⟩ := hP
  exact ⟨fun i => f (g i), by simp [hg]⟩
lemma neg (hP : Poly n P) : Poly n (fun z => -P z) :=
  hP.map (-LinearMap.id)
lemma sub (hP : Poly n P) (hQ : Poly n Q) :
    Poly n (fun z => P z - Q z) := by
  simpa only [sub_eq_add_neg] using hP.add hQ.neg
lemma const_smul (a : ℂ) (hP : Poly n P) : Poly n (fun z => a • P z) :=
  hP.map (a • LinearMap.id)
lemma smul_const {p : ℂ → ℂ} (hp : Poly n p) (x : M) :
    Poly n (fun z => p z • x) :=
  hp.map (LinearMap.id.smulRight x)
lemma sum (s : Finset ι) {P : ι → ℂ → M}
    (h : ∀ i ∈ s, Poly n (P i)) : Poly n (fun z => ∑ i ∈ s, P i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (n := n) (M := M))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (h _ (Finset.mem_insert_self ..)) (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj)))
lemma monomial {i : ℕ} (hi : i ≤ n) (x : M) :
    Poly n (fun z => z ^ i • x) :=
  ⟨fun j => if j = i then x else 0, by simp [smul_ite, hi]⟩
lemma const (x : M) : Poly n (fun _ => x) := by
  simpa using monomial (Nat.zero_le n) x
lemma zero_iff (P : ℂ → M) : Poly 0 P ↔ ∃ x, P = fun _ => x := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f 0, funext (by simpa using hf)⟩
  · rintro ⟨x, rfl⟩; exact const x
lemma pow_id (n : ℕ) : Poly n (fun z => z ^ n) := by
  simpa using monomial (le_refl n) (1 : ℂ)
protected lemma id : Poly 1 (fun z => z) := by simpa using pow_id 1
lemma mono (hP : Poly n P) (hn : n ≤ m) : Poly m P := by
  obtain ⟨f, hf⟩ := hP
  exact (sum _ (fun i hi =>
    monomial ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hn) (f i))).congr
    (fun z => (hf z).symm)
lemma bilinear {Q : ℂ → N} (hP : Poly n P) (hQ : Poly m Q)
    (b : M →ₗ[ℂ] N →ₗ[ℂ] T) :
    Poly (n + m) (fun z => b (P z) (Q z)) := by
  obtain ⟨f, hf⟩ := hP
  obtain ⟨g, hg⟩ := hQ
  simp only [hf, hg, map_sum, LinearMap.sum_apply]
  refine sum _ fun j hj => sum _ fun i hi => ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hi hj
  exact (monomial (Nat.add_le_add hi hj) (b (f i) (g j))).congr (by
    intro z; simp [pow_add, mul_smul]; exact smul_comm _ _ _)
lemma smul {p : ℂ → ℂ} (hp : Poly n p) (hP : Poly m P) :
    Poly (n + m) (fun z => p z • P z) :=
  hp.bilinear hP (LinearMap.lsmul ℂ M)
end
section
variable [Ring M] [Algebra ℂ M] {P Q : ℂ → M}
lemma mul (hP : Poly n P) (hQ : Poly m Q) :
    Poly (n + m) (fun z => P z * Q z) :=
  hP.bilinear hQ (LinearMap.mul ℂ M)
lemma const_mul (a : M) (hP : Poly n P) :
    Poly n (fun z => a * P z) :=
  hP.map (LinearMap.mul ℂ M a)
lemma mul_const (hP : Poly n P) (a : M) :
    Poly n (fun z => P z * a) :=
  hP.map ((LinearMap.mul ℂ M).flip a)
lemma pow (hP : Poly n P) (k : ℕ) :
    Poly (n * k) (fun z => P z ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact const _
  | succ k ih => simp only [pow_succ, Nat.mul_succ]; exact ih.mul hP
end
section
variable [AddCommGroup M] [Module ℂ M] {P : ℂ → M}
lemma comp {p : ℂ → ℂ} (hP : Poly n P) (hp : Poly m p) :
    Poly (n * m) (fun z => P (p z)) := by
  obtain ⟨f, hf⟩ := hP
  simp only [hf]
  refine sum _ fun i hi => ((hp.pow i).smul_const (f i)).mono ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hi
  rw [Nat.mul_comm n]
  gcongr
lemma comp_linear {p : ℂ → ℂ} (hP : Poly n P) (hp : Poly 1 p) :
    Poly n (fun z => P (p z)) := by
  simpa using hP.comp hp
lemma split (hP : Poly (n + 1) P) :
    ∃ Q, Poly n Q ∧ ∀ z : ℂ, z • Q z = P z - P 0 := by
  obtain ⟨f, hf⟩ := hP
  let Q (z : ℂ) := ∑ i ∈ Finset.range (n + 1), z ^ i • f (i + 1)
  have hd (z) : P z = z • Q z + f 0 := by
    rw [hf, Finset.sum_range_succ']
    simp [Q, pow_succ', Finset.smul_sum, mul_smul]
  exact ⟨Q, ⟨_, fun _ => rfl⟩, by simp [hd]⟩
lemma divide (hP : Poly n P) (a : ℂ) :
    ∃ Q, Poly (n - 1) Q ∧ ∀ z, (z - a) • Q z = P z - P a := by
  obtain ⟨Q, hQ, h⟩ := ((hP.comp_linear (Poly.id.add (const a))).mono
    (show n ≤ n - 1 + 1 by omega)).split
  exact ⟨_, hQ.comp_linear (Poly.id.sub (const a)), fun z => by simpa using h (z - a)⟩
end
open Polynomial
section
variable [Ring M] [Algebra ℂ M]
lemma eval_alg (p : M[X]) (hp : p.natDegree ≤ n) :
    Poly n (fun z => p.eval (algebraMap ℂ M z)) := by
  refine ⟨p.coeff, fun z => ?_⟩
  dsimp only
  rw [eval_eq_sum_range' (Nat.lt_succ_iff.mpr hp)]
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, Algebra.commutes, map_pow]
lemma iff_eval_alg {P : ℂ → M} :
    Poly n P ↔ ∃ p : M[X], p.natDegree ≤ n ∧ ∀ z, P z = p.eval (algebraMap ℂ M z) := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (f i),
      natDegree_sum_le_of_forall_le _ _ ?_, ?_⟩
    · exact fun i hi =>
        (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    · intro z
      rw [hf, eval_finsetSum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [eval_monomial, Algebra.smul_def, Algebra.commutes, map_pow]
  · rintro ⟨p, hp, h⟩
    exact (eval_alg p hp).congr (fun z => (h z).symm)
end
lemma eval (p : ℂ[X]) (hp : p.natDegree ≤ n) : Poly n (fun z => p.eval z) :=
  eval_alg p hp
lemma iff_eval {P : ℂ → ℂ} :
    Poly n P ↔ ∃ p : ℂ[X], p.natDegree ≤ n ∧ ∀ z, P z = p.eval z :=
  iff_eval_alg
section
variable [AddCommGroup M] [Module ℂ M]
variable [AddCommGroup N] [Module ℂ N]
variable {F : ι → Type*} [∀ i, AddCommGroup (F i)] [∀ i, Module ℂ (F i)]
lemma map_iff (f : M →ₗ[ℂ] N) (hf : Function.Injective f) (P : ℂ → M) :
    Poly n (fun z => f (P z)) ↔ Poly n P := by
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  exact ⟨fun h => (h.map g).congr (fun z => DFunLike.congr_fun hg (P z)), fun h => h.map f⟩
lemma pi_iff {P : ℂ → ∀ i, F i} :
    Poly n P ↔ ∀ i, Poly n (fun z => P z i) := by
  refine ⟨fun h i => h.map (LinearMap.proj i), fun h => ?_⟩
  choose f hf using h
  refine ⟨fun k i => f i k, fun z => funext fun i => ?_⟩
  simpa using hf i z
lemma separating_iff (f : ∀ i, M →ₗ[ℂ] F i)
    (hf : ∀ x y, (∀ i, f i x = f i y) → x = y) {P : ℂ → M} :
    Poly n P ↔ ∀ i, Poly n (fun z => f i (P z)) := by
  rw [← map_iff (LinearMap.pi f) (fun x y h => hf x y (congrFun h)), pi_iff]
  rfl
lemma basis_iff (b : Module.Basis ι ℂ M) {P : ℂ → M} :
    Poly n P ↔ ∀ i, ∃ p : ℂ[X], p.natDegree ≤ n ∧
      ∀ z, b.repr (P z) i = p.eval z := by
  rw [separating_iff b.coord (fun _ _ h => b.repr.injective (Finsupp.ext h))]
  exact forall_congr' fun _ => iff_eval
lemma matrix_iff {κ : Type*} {P : ℂ → Matrix ι κ M} :
    Poly n P ↔ ∀ i j, Poly n (fun z => P z i j) := by
  refine (separating_iff
    (fun a : ι × κ => Matrix.entryLinearMap ℂ M a.1 a.2)
    (fun _ _ h => Matrix.ext fun i j => h (i,j))).trans ?_
  exact Prod.forall
lemma entry {κ : Type*} {P : ℂ → Matrix ι κ M}
    (hp : Poly n P) (i j) : Poly n (fun z => P z i j) :=
  matrix_iff.mp hp i j
end
section
variable [NormedAddCommGroup M] [NormedSpace ℂ M] {P : ℂ → M}
lemma mapCLM [NormedAddCommGroup N] [NormedSpace ℂ N] (hP : Poly n P)
    (f : M →L[ℂ] N) : Poly n (fun z => f (P z)) :=
  hP.map f.toLinearMap
lemma analyticAt (hP : Poly n P) (z : ℂ) : AnalyticAt ℂ P z := by
  obtain ⟨f, hf⟩ := hP
  rw [funext hf]
  exact Finset.analyticAt_fun_sum _ (fun _ _ => (analyticAt_id.pow _).smul analyticAt_const)
lemma analyticOnNhd (hP : Poly n P) (s : Set ℂ) :
    AnalyticOnNhd ℂ P s :=
  fun z _ => hP.analyticAt z
lemma differentiable (hP : Poly n P) : Differentiable ℂ P :=
  fun z => (hP.analyticAt z).differentiableAt
lemma continuous (hP : Poly n P) : Continuous P :=
  hP.differentiable.continuous
protected lemma deriv (hP : Poly n P) : Poly (n - 1) (deriv P) := by
  obtain ⟨f, hf⟩ := hP
  have h (z) : deriv P z =
      ∑ i ∈ Finset.range (n + 1), (↑i * z ^ (i - 1)) • f i := by
    rw [funext hf]
    exact (HasDerivAt.fun_sum (fun i _ => (hasDerivAt_pow i z).smul_const (f i))).deriv
  rw [funext h]
  refine sum _ fun i hi => ?_
  exact (((pow_id _).mono (Nat.sub_le_sub_right
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) 1)).const_mul _).smul_const _
protected lemma iteratedDeriv (hP : Poly n P) (m : ℕ) :
    Poly (n - m) (iteratedDeriv m P) := by
  induction m with
  | zero => simpa
  | succ m ih => simpa only [iteratedDeriv_succ, Nat.sub_sub] using ih.deriv
lemma iteratedDeriv_eq_zero (hP : Poly n P) (hm : n < m) :
    iteratedDeriv m P = 0 := by
  cases m with
  | zero => omega
  | succ m =>
    have h := hP.iteratedDeriv m
    rw [Nat.sub_eq_zero_of_le (by omega), zero_iff] at h
    obtain ⟨x, hx⟩ := h
    rw [iteratedDeriv_succ, hx]
    ext z; simp
open Metric
lemma of_growth_exterior [CompleteSpace M] (hP : Differentiable ℂ P)
    {R C : ℝ} (h : ∀ z, R ≤ ‖z‖ → ‖P z‖ ≤ C * ‖z‖ ^ n) :
    Poly n P := by
  induction n generalizing P R C with
  | zero =>
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R).bddAbove_image hP.continuous.norm.continuousOn
    have hb (z) : ‖P z‖ ≤ max C B := by
      rcases le_total R ‖z‖ with hz | hz
      · exact le_max_of_le_left (by simpa using h z hz)
      · exact le_max_of_le_right (hB ⟨z, mem_closedBall_zero_iff.mpr hz, rfl⟩)
    rw [zero_iff]
    exact hP.exists_eq_const_of_bounded
      ((isBounded_closedBall (x := (0 : M))).subset
        (range_subset_iff.mpr fun z => mem_closedBall_zero_iff.mpr (hb z)))
  | succ n ih =>
    let Q := dslope P 0
    have hQ : Differentiable ℂ Q :=
      differentiableOn_univ.mp
        ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hP.differentiableOn)
    have he (z) : z • Q z = P z - P 0 := by simpa using sub_smul_dslope P 0 z
    have hp : Poly n Q := by
      refine ih hQ (R := max R 1) (C := C + ‖P 0‖) ?_
      intro z hz
      obtain ⟨hz, hz'⟩ := max_le_iff.mp hz
      apply le_of_mul_le_mul_left _ (one_pos.trans_le hz')
      rw [← norm_smul, he, mul_left_comm, ← pow_succ', add_mul]
      exact (norm_sub_le ..).trans (add_le_add (h z hz)
        (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hz')))
    rw [Nat.add_comm]
    exact ((Poly.id.smul hp).add (const (P 0))).congr fun z => by rw [he, sub_add_cancel]
lemma of_growth [CompleteSpace M] (hP : Differentiable ℂ P)
    {C : ℝ} (h : ∀ z, ‖P z‖ ≤ C * (1 + ‖z‖) ^ n) :
    Poly n P :=
  let hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 0)
  of_growth_exterior hP (R := 1) (C := C * 2 ^ n) fun z hz =>
    (h z).trans (by rw [mul_assoc, ← mul_pow]; gcongr; linarith)
lemma growth (hP : Poly n P) :
    ∃ C : ℝ, ∀ z, ‖P z‖ ≤ C * (1 + ‖z‖) ^ n := by
  obtain ⟨f, hf⟩ := hP
  refine ⟨∑ i ∈ Finset.range (n + 1), ‖f i‖, fun z => ?_⟩
  rw [hf, Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_smul, norm_pow, mul_comm]
  gcongr
  exact (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _))
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
end
section
variable [AddCommGroup M] [Module ℂ M]
lemma iff_fin {P : ℂ → M} :
    Poly n P ↔ ∃ f : Fin (n + 1) → M, ∀ z, P z = ∑ i, z ^ i.val • f i := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨fun i => f i, fun z => (hf z).trans
      (Fin.sum_univ_eq_sum_range (fun i => z ^ i • f i) (n + 1)).symm⟩
  · rintro ⟨f, hf⟩
    rw [funext hf]
    exact sum _ fun i _ => monomial (Nat.lt_succ_iff.mp i.isLt) (f i)
private def synth (n : ℕ) (g : ι → ℂ) : (Fin (n + 1) → M) →ₗ[ℂ] (ι → M) where
  toFun f i := ∑ j, (g i) ^ j.val • f j
  map_add' f f' := by ext; simp [smul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext i
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
variable (M) in
public def space (n : ℕ) (g : ι → ℂ) : Submodule ℂ (ι → M) :=
  (synth n g).range
public instance [FiniteDimensional ℂ M] (n : ℕ) (g : ι → ℂ) :
    FiniteDimensional ℂ (space M n g) := by
  unfold space; infer_instance
lemma mem_space {g : ι → ℂ} {q : ι → M} :
    q ∈ space M n g ↔ ∃ P, Poly n P ∧ ∀ i, P (g i) = q i := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨fun z => ∑ j, z ^ j.val • f j, iff_fin.mpr ⟨f, fun _ => rfl⟩, fun _ => rfl⟩
  · rintro ⟨P, hp, h⟩
    obtain ⟨f, hf⟩ := iff_fin.mp hp
    exact ⟨f, funext fun i => (hf (g i)).symm.trans (h i)⟩
end
section
variable [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
lemma closed_space (n : ℕ) (g : ι → ℂ) :
    IsClosed (space M n g : Set (ι → M)) :=
  (space M n g).closed_of_finiteDimensional
lemma continuous_eval_space [TopologicalSpace ι] (n : ℕ) {g : ι → ℂ} (hg : Continuous g) :
    Continuous (fun p : space M n g × ι => p.1.val p.2) := by
  let L : (Fin (n + 1) → M) →ₗ[ℂ] space M n g := (synth n g).rangeRestrict
  obtain ⟨F, hF⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  have he (q : space M n g) (i) :
      q.val i = ∑ j, g i ^ j.val • F q j :=
    congrArg (fun p : space M n g => p.val i) (DFunLike.congr_fun hF q).symm
  simp_rw [he]
  exact continuous_finsetSum _ (fun j _ =>
    ((hg.comp continuous_snd).pow _).smul
      ((continuous_apply j).comp (F.continuous_of_finiteDimensional.comp continuous_fst)))
end
end Poly
lemma seminorm_sum_le [AddCommGroup M] [Module ℂ M] (p : Seminorm ℂ M)
    (s : Finset ι) (f : ι → M) :
    p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert _ _ hi hs =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (map_add_le_add p _ _).trans (by gcongr)
section
variable [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
lemma continuous_seminorm (p : Seminorm ℂ M) : Continuous p := by
  let b := Module.finBasis ℂ M
  let g x := ∑ i, ‖b.coord i x‖ * p (b i)
  have hg : Continuous g := continuous_finsetSum _ fun i _ =>
    ((b.coord i).continuous_of_finiteDimensional.norm).mul continuous_const
  have he : g 0 = 0 := by simp [g]
  refine Seminorm.continuous_of_continuousAt_zero ?_
  rw [ContinuousAt, map_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (he ▸ hg.tendsto 0) (apply_nonneg p) (fun x => calc
      p x = p (∑ i, b.repr x i • b i) := congrArg p (b.sum_repr x).symm
      _ ≤ _ := (seminorm_sum_le p _ _).trans_eq
        (Finset.sum_congr rfl fun _ _ => map_smul_eq_mul ..))
lemma lower_seminorm {p : Seminorm ℂ M} (hp : ∀ x, p x = 0 → x = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ p x := by
  let := FiniteDimensional.proper ℂ M
  have hpos (x : M) (hx : x ∈ Metric.sphere 0 1) : 0 < p x :=
    (apply_nonneg p x).lt_of_ne' (fun h => by simp [hp x h] at hx)
  obtain ⟨c, hc, h⟩ := (isCompact_sphere _ _).exists_forall_le'
    (continuous_seminorm p).continuousOn hpos
  refine ⟨c, hc, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hx' := norm_pos_iff.mpr hx
  have h' := h ((‖x‖ : ℂ)⁻¹ • x) (by simp [norm_smul, hx'.ne'])
  rw [map_smul_eq_mul, norm_inv, Complex.norm_of_nonneg hx'.le] at h'
  exact (le_inv_mul_iff₀' hx').mp h'
lemma compact_seminorm {p : Seminorm ℂ M} (hp : ∀ x, p x = 0 → x = 0) (B : ℝ) :
    IsCompact {x | p x ≤ B} := by
  let := FiniteDimensional.proper ℂ M
  obtain ⟨c, hc, h⟩ := lower_seminorm hp
  exact (isCompact_closedBall 0 (B / c)).of_isClosed_subset
    (isClosed_le (continuous_seminorm p) continuous_const) fun x hx =>
      mem_closedBall_zero_iff.mpr ((le_div_iff₀' hc).mpr ((h x).trans hx))
end
namespace Extends
variable {A : Finset ℂ} {K K' : Set (U A)} {B B' : ℝ}
section
variable [AddCommGroup M] [Module ℂ M]
lemma mono {p : U A → Seminorm ℂ M} (h : Extends K p n B)
    (hK : K' ⊆ K) (hn : n ≤ m) (hB : B ≤ B') :
    Extends K' p m B' where
  sep hy := h.sep (hK hy)
  poly hy x :=
    let ⟨P, hp, he, hz⟩ := h.poly (hK hy) x
    ⟨P, hp.mono hn, he, fun z hz' =>
      (hz z (hK hz')).trans (mul_le_mul_of_nonneg_right hB (apply_nonneg _ _))⟩
lemma of_direct_bound {p : U A → Seminorm ℂ M}
    (hsep : ∀ y ∈ K, ∀ x, p y x = 0 → x = 0)
    (h : ∀ y ∈ K, ∀ z ∈ K, ∀ x, p z x ≤ B * p y x) :
    Extends K p n B where
  sep := hsep _
  poly hy x := ⟨_, Poly.const x, rfl, fun z hz => h _ hy z hz x⟩
lemma const {p : Seminorm ℂ M} (hp : ∀ x, p x = 0 → x = 0) (hB : 1 ≤ B) :
    Extends K (fun _ => p) n B :=
  of_direct_bound (fun _ _ => hp) fun _ _ _ _ x =>
    le_mul_of_one_le_left (apply_nonneg p x) hB
end
variable [NormedAddCommGroup M] [NormedSpace ℂ M]
lemma norm (hB : 1 ≤ B) :
    Extends K (fun _ => normSeminorm ℂ M) n B :=
  const (fun x (hx : ‖x‖ = 0) => norm_eq_zero.mp hx) hB
lemma uniform [FiniteDimensional ℂ M] {p : U A → Seminorm ℂ M}
    (h : Extends K p n B) (hK : IsCompact K) :
    ∃ D : ℝ, 0 < D ∧ ∀ y ∈ K, ∀ x, ‖x‖ ≤ D * p y x := by
  let := isCompact_iff_compactSpace.mp hK
  let g : K → ℂ := fun y => y.val
  have hg : Continuous g := continuous_subtype_val.comp continuous_subtype_val
  let S := Poly.space M n g
  let T := {q : K → M | ∀ y, p y.val (q y) ≤ B}
  have hT : IsCompact T :=
    isCompact_pi_infinite fun y => compact_seminorm (h.sep y.prop) B
  have hST : IsCompact ((Subtype.val : S → K → M) ⁻¹' T) :=
    (Poly.closed_space _ _).isClosedEmbedding_subtypeVal.isCompact_preimage hT
  obtain ⟨D, hD⟩ := (hST.prod isCompact_univ).bddAbove_image
    (Poly.continuous_eval_space n hg).norm.continuousOn
  have hu (y) (hy : y ∈ K) (x : M) (hx : p y x = 1) : ‖x‖ ≤ D := by
    obtain ⟨P, hp, he, hP⟩ := h.poly hy x
    let q : S := ⟨_, Poly.mem_space.mpr ⟨P, hp, fun _ => rfl⟩⟩
    have hq : q.val ∈ T := fun z => (hP z z.prop).trans_eq (by rw [hx, mul_one])
    exact hD ⟨(q, ⟨y, hy⟩), ⟨hq, trivial⟩, congrArg (‖·‖) he⟩
  refine ⟨max D 1, lt_max_of_lt_right one_pos, fun y hy x => ?_⟩
  rcases (apply_nonneg (p y) x).eq_or_lt with hx | hx
  · simp [h.sep hy x hx.symm]
  have h' := hu y hy ((p y x : ℂ)⁻¹ • x) (by
    rw [map_smul_eq_mul, norm_inv, Complex.norm_of_nonneg hx.le, inv_mul_cancel₀ hx.ne'])
  rw [norm_smul, norm_inv, Complex.norm_of_nonneg hx.le] at h'
  exact (inv_mul_le_iff₀' hx).mp (h'.trans (le_max_left ..))
end Extends
public def PolyApprox [AddCommGroup M] [Module ℂ M]
    (n : ℕ) (g : ι → ℂ) (p : ι → Seminorm ℂ M) (d : ι → ℝ) (q : ι → M) : Prop :=
  ∃ P, Poly n P ∧ ∀ i, p i (q i - P (g i)) ≤ d i
namespace PolyApprox
section
variable [AddCommGroup M] [Module ℂ M]
variable {g : ι → ℂ} {p : ι → Seminorm ℂ M}
variable {d d' : ι → ℝ} {q q' : ι → M}
lemma mono (h : PolyApprox n g p d q) (hn : n ≤ m) (hd : d ≤ d') :
    PolyApprox m g p d' q :=
  let ⟨P, hp, hq⟩ := h
  ⟨P, hp.mono hn, fun i => (hq i).trans (hd i)⟩
lemma zero : PolyApprox n g p (fun _ => 0) (fun _ => 0) :=
  ⟨_, Poly.zero, fun _ => by simp⟩
lemma neg (h : PolyApprox n g p d q) :
    PolyApprox n g p d (fun i => -q i) := by
  obtain ⟨P, hp, hq⟩ := h
  refine ⟨_, hp.neg, fun i => ?_⟩
  dsimp only
  rw [← neg_sub', map_neg_eq_map]
  exact hq i
lemma add (h : PolyApprox n g p d q) (h' : PolyApprox n g p d' q') :
    PolyApprox n g p (fun i => d i + d' i) (fun i => q i + q' i) := by
  obtain ⟨P, hp, hq⟩ := h
  obtain ⟨P', hp', hq'⟩ := h'
  refine ⟨_, hp.add hp', fun i => ?_⟩
  dsimp only
  rw [add_sub_add_comm]
  exact (map_add_le_add ..).trans (add_le_add (hq i) (hq' i))
lemma sub (h : PolyApprox n g p d q) (h' : PolyApprox n g p d' q') :
    PolyApprox n g p (fun i => d i + d' i) (fun i => q i - q' i) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg
lemma smul (c : ℂ) (h : PolyApprox n g p d q) :
    PolyApprox n g p (fun i => ‖c‖ * d i) (fun i => c • q i) := by
  obtain ⟨P, hp, hq⟩ := h
  refine ⟨_, hp.const_smul c, fun i => ?_⟩
  dsimp only
  rw [← smul_sub, map_smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hq i) (norm_nonneg _)
lemma sum {κ : Type*} (s : Finset κ) {d : κ → ι → ℝ} {q : κ → ι → M}
    (h : ∀ k ∈ s, PolyApprox n g p (d k) (q k)) :
    PolyApprox n g p (fun i => ∑ k ∈ s, d k i) (fun i => ∑ k ∈ s, q k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self ..)).add
      (ih fun _ hi => h _ (Finset.mem_insert_of_mem hi))
lemma convex [Module ℝ M] [IsScalarTower ℝ ℂ M]
    (n) (g : ι → ℂ) (p : ι → Seminorm ℂ M) (d) :
    Convex ℝ {q | PolyApprox n g p d q} := by
  intro q hq q' hq' a b ha hb hab
  have h := (smul (a : ℂ) (show PolyApprox n g p d q from hq)).add (smul (b : ℂ) hq')
  have he (r : ℝ) (x : M) : (r : ℂ) • x = r • x := IsScalarTower.algebraMap_smul ℂ r x
  simp only [Complex.norm_of_nonneg ha, Complex.norm_of_nonneg hb, he,
    ← add_mul, hab, one_mul] at h
  exact h
end
open scoped Pointwise in
lemma isClosed [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
    (n) (g : ι → ℂ) {p : ι → Seminorm ℂ M}
    (hp : ∀ i x, p i x = 0 → x = 0) (d) :
    IsClosed {q | PolyApprox n g p d q} := by
  let T := {q : ι → M | ∀ i, p i (q i) ≤ d i}
  have hT : IsCompact T := isCompact_pi_infinite fun i => compact_seminorm (hp i) _
  have he : {q | PolyApprox n g p d q} = T + (Poly.space M n g : Set (ι → M)) := by
    ext q
    constructor
    · rintro ⟨P, hP, h⟩
      let f (i) := P (g i)
      exact ⟨q - f, h, f, Poly.mem_space.mpr ⟨P, hP, fun _ => rfl⟩, sub_add_cancel ..⟩
    · rintro ⟨e, he, f, hf, rfl⟩
      obtain ⟨P, hP, h⟩ := Poly.mem_space.mp hf
      exact ⟨P, hP, fun i => by simpa [h] using he i⟩
  rw [he]
  exact (Poly.closed_space n g).add_left_of_isCompact hT
end PolyApprox
end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.InHull ===
section
section
namespace OAI.NumberTheory.Transcendence
variable {E F G : Type*}
section
variable [AddCommGroup E] [Module ℂ E]
public inductive InHull (S : Set E) : ℝ → E → Prop where
| zero : InHull S 0 0
| atom {x : E} (hx : x ∈ S) (a : ℂ) : InHull S ‖a‖ (a • x)
| add {x y : E} {s t : ℝ} :
    InHull S s x → InHull S t y → InHull S (s+t) (x+y)
| mono {x : E} {s t : ℝ} :
    InHull S s x → s ≤ t → InHull S t x
namespace InHull
variable {S S' : Set E} {s t : ℝ} {x : E}
theorem of_mem (hx : x ∈ S) : InHull S 1 x := by simpa using atom hx 1
theorem nonneg (h : InHull S s x) : 0 ≤ s := by
  induction h with
  | zero => exact le_rfl
  | atom => exact norm_nonneg _
  | add _ _ ih jh => exact add_nonneg ih jh
  | mono _ le ih => exact ih.trans le
theorem widen (h : InHull S s x) (hS : S ⊆ S') : InHull S' s x := by
  induction h with
  | zero => exact zero
  | atom hx a => exact atom (hS hx) a
  | add _ _ ih jh => exact ih.add jh
  | mono _ le ih => exact ih.mono le
theorem smul (h : InHull S s x) (a : ℂ) : InHull S (‖a‖ * s) (a • x) := by
  induction h with
  | zero => rw [mul_zero, smul_zero]; exact zero
  | atom hx b => rw [← norm_mul, smul_smul]; exact atom hx _
  | add _ _ ih jh => rw [mul_add, smul_add]; exact ih.add jh
  | mono _ le ih => exact ih.mono (mul_le_mul_of_nonneg_left le (norm_nonneg _))
theorem neg (h : InHull S s x) : InHull S s (-x) := by simpa using h.smul (-1)
theorem smul_real [SMul ℝ E] [IsScalarTower ℝ ℂ E]
    (h : InHull S s x) (ht : 0 ≤ t) : InHull S (t * s) (t • x) := by
  rw [← IsScalarTower.algebraMap_smul ℂ t x]
  have := h.smul (t : ℂ)
  rw [Complex.norm_real, Real.norm_of_nonneg ht] at this
  exact this
theorem convex [SMul ℝ E] [IsScalarTower ℝ ℂ E] (S : Set E) (s : ℝ) :
    Convex ℝ {x | InHull S s x} := by
  intro x hx y hy a b ha hb hab
  have := (smul_real hx ha).add (smul_real hy hb)
  rw [← add_mul, hab, one_mul] at this
  exact this
theorem sum {ι : Type*} {w : Finset ι} {r : ι → ℝ} {f : ι → E}
    (h : ∀ i ∈ w, InHull S (r i) (f i)) :
    InHull S (∑ i ∈ w, r i) (∑ i ∈ w, f i) := by
  classical
  induction w using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero
  | insert i w hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem mem_span (h : InHull S s x) : x ∈ Submodule.span ℂ S := by
  induction h with
  | zero => exact Submodule.zero_mem _
  | atom hx a => exact Submodule.smul_mem _ _ (Submodule.subset_span hx)
  | add _ _ ih jh => exact Submodule.add_mem _ ih jh
  | mono _ _ ih => exact ih
variable [AddCommGroup F] [Module ℂ F] [AddCommGroup G] [Module ℂ G]
  {T : Set F} {U : Set G}
theorem map_mul (h : InHull S s x) (f : E →ₗ[ℂ] F) (ht : 0 ≤ t)
    (hf : ∀ z ∈ S, InHull T t (f z)) :
    InHull T (s * t) (f x) := by
  induction h with
  | zero => rw [zero_mul, map_zero]; exact zero
  | atom hx a => rw [map_smul]; exact (hf _ hx).smul _
  | add _ _ ih jh => rw [map_add, add_mul]; exact ih.add jh
  | mono _ le ih => exact ih.mono (mul_le_mul_of_nonneg_right le ht)
theorem map (h : InHull S s x) (f : E →ₗ[ℂ] F)
    (hf : ∀ z ∈ S, f z ∈ T) : InHull T s (f x) := by
  simpa only [mul_one] using h.map_mul f zero_le_one (fun z hz => of_mem (hf z hz))
theorem map₂ {y : F} (h : InHull S s x) (k : InHull T t y) (f : E →ₗ[ℂ] F →ₗ[ℂ] G)
    (hf : ∀ z ∈ S, ∀ w ∈ T, f z w ∈ U) : InHull U (s * t) (f x y) :=
  h.map_mul (f.flip y) k.nonneg (fun z hz => k.map (f z) (hf z hz))
theorem coefficients {ι : Type*} [Fintype ι] (h : InHull S s x)
    (v : ι → E) (hv : S ⊆ Set.range v) :
    ∃ c : ι → ℂ, ∑ i, ‖c i‖ ≤ s ∧ ∑ i, c i • v i = x := by
  classical
  induction h with
  | zero => exact ⟨fun _ => 0, by simp, by simp⟩
  | atom hx a =>
    obtain ⟨i, rfl⟩ := hv hx
    exact ⟨fun j => if j = i then a else 0, by simp [apply_ite], by simp [ite_smul]⟩
  | add _ _ ih jh =>
    obtain ⟨c, hc, he⟩ := ih
    obtain ⟨d, hd, hf⟩ := jh
    refine ⟨fun i => c i + d i, ?_, by simp only [add_smul, Finset.sum_add_distrib, he, hf]⟩
    exact (Finset.sum_le_sum fun i _ => norm_add_le (c i) (d i)).trans
      (by rw [Finset.sum_add_distrib]; exact add_le_add hc hd)
  | mono _ le ih =>
    obtain ⟨c, hc, he⟩ := ih
    exact ⟨c, hc.trans le, he⟩
end InHull
end
theorem InHull.norm_le [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {S : Set E} {s t : ℝ} {x : E} (h : InHull S s x) (ht : 0 ≤ t)
    (hS : ∀ z ∈ S, ‖z‖ ≤ t) : ‖x‖ ≤ s * t := by
  induction h with
  | zero => simp
  | atom hx a =>
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hS _ hx) (norm_nonneg _)
  | add _ _ ih jh =>
    rw [add_mul]
    exact (norm_add_le ..).trans (add_le_add ih jh)
  | mono _ le ih => exact ih.trans (mul_le_mul_of_nonneg_right le ht)
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.HullApprox ===
section
section
namespace OAI.NumberTheory.Transcendence
open Real (exp log)
variable {E F G : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
public def HullApprox (S : Set E) (h p : ℝ) (x : E) : Prop :=
  ‖x‖ ≤ exp h ∧ ∃ y, InHull S (exp h) y ∧ ‖y‖ ≤ exp h ∧ ‖x - y‖ ≤ exp (h - p)
namespace HullApprox
variable {S : Set E} {h p : ℝ} {x : E}
theorem norm_le (hx : HullApprox S h p x) : ‖x‖ ≤ exp h := hx.1
theorem mono (hx : HullApprox S h p x) {g q : ℝ} (hg : h ≤ g) (hq : q ≤ p) :
    HullApprox S g q x := by
  obtain ⟨hn, y, hy, hb, he⟩ := hx
  have hg' := Real.exp_le_exp.mpr hg
  exact ⟨hn.trans hg', y, hy.mono hg', hb.trans hg',
    he.trans (Real.exp_le_exp.mpr (sub_le_sub hg hq))⟩
theorem weaken (hx : HullApprox S h p x) {g : ℝ} (hg : h ≤ g) : HullApprox S g p x :=
  hx.mono hg le_rfl
theorem widen (hx : HullApprox S h p x) {T : Set E} (hst : S ⊆ T) :
    HullApprox T h p x := by
  obtain ⟨hn, y, hy, hb, he⟩ := hx
  exact ⟨hn, y, hy.widen hst, hb, he⟩
theorem of_hull (hx : InHull S (exp h) x) (hb : ‖x‖ ≤ exp h) :
    HullApprox S h p x :=
  ⟨hb, x, hx, hb, by rw [sub_self, norm_zero]; exact (Real.exp_pos _).le⟩
theorem zero : HullApprox S h p 0 :=
  of_hull (.mono .zero (Real.exp_pos _).le) (by rw [norm_zero]; exact (Real.exp_pos _).le)
theorem of_mem (hx : x ∈ S) (hh : 0 ≤ h) (hb : ‖x‖ ≤ exp h) :
    HullApprox S h p x :=
  of_hull ((InHull.of_mem hx).mono (Real.one_le_exp_iff.mpr hh)) hb
theorem sum_smul {ι : Type*} {s : Finset ι} {g : ι → ℝ} {f : ι → E} {c : ι → ℂ}
    (hf : ∀ i ∈ s, HullApprox S (g i) p (f i))
    (hc : ∑ i ∈ s, ‖c i‖ * exp (g i) ≤ exp h) :
    HullApprox S h p (∑ i ∈ s, c i • f i) := by
  choose! y hy hyb hye using fun i hi => (hf i hi).2
  have bd (z : ι → E) (b : ι → ℝ) (hz : ∀ i ∈ s, ‖z i‖ ≤ b i) :
      ‖∑ i ∈ s, c i • z i‖ ≤ ∑ i ∈ s, ‖c i‖ * b i := by
    exact norm_sum_le_of_le s fun i hi =>
      (norm_smul_le ..).trans (mul_le_mul_of_nonneg_left (hz i hi) (norm_nonneg _))
  refine ⟨(bd _ _ fun i hi => (hf i hi).1).trans hc, ∑ i ∈ s, c i • y i,
    (InHull.sum fun i hi => (hy i hi).smul _).mono hc, (bd _ _ hyb).trans hc, ?_⟩
  simp only [← Finset.sum_sub_distrib, ← smul_sub]
  refine (bd _ _ hye).trans ?_
  simp only [sub_eq_add_neg, Real.exp_add, ← mul_assoc, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
theorem smul (hx : HullApprox S h p x) {a : ℂ} {g : ℝ} (ha : ‖a‖ ≤ exp g) :
    HullApprox S (g + h) p (a • x) := by
  have hd : ∑ _ : Unit, ‖a‖ * exp h ≤ exp (g + h) := by
    rw [Real.exp_add]
    simpa using mul_le_mul_of_nonneg_right ha (Real.exp_pos h).le
  simpa using sum_smul (fun (_ : Unit) _ => hx) hd
theorem sum {ι : Type*} {s : Finset ι} {f : ι → E}
    (hf : ∀ i ∈ s, HullApprox S h p (f i)) :
    HullApprox S (h + log s.card) p (∑ i ∈ s, f i) := by
  have hd : ∑ _ ∈ s, ‖(1 : ℂ)‖ * exp h ≤ exp (h + log s.card) := by
    rw [Real.exp_add, mul_comm (exp h)]
    simpa using mul_le_mul_of_nonneg_right (Real.le_exp_log s.card) (Real.exp_pos h).le
  simpa using sum_smul hf hd
theorem convex [SMul ℝ E] [IsScalarTower ℝ ℂ E] (S : Set E) (h p : ℝ) :
    Convex ℝ {x | HullApprox S h p x} := by
  intro x hx y hy a b ha hb hab
  have hz : ∀ i ∈ Finset.univ, HullApprox S h p (cond i x y) := by
    rintro (_|_) <;> intro <;> assumption
  have hd : ∑ i, ‖cond i (a : ℂ) (b : ℂ)‖ * exp h ≤ exp h := by
    rw [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, ← add_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, hab, one_mul]
  have := sum_smul hz hd
  rw [Fintype.sum_bool] at this
  rw [← IsScalarTower.algebraMap_smul ℂ a x, ← IsScalarTower.algebraMap_smul ℂ b y]
  exact this
variable [SeminormedAddCommGroup F] [NormedSpace ℂ F] [SeminormedAddCommGroup G]
  [NormedSpace ℂ G] {T : Set F} {U : Set G}
theorem map (hx : HullApprox S h p x) (f : E →ₗ[ℂ] F)
    (hle : ∀ z, ‖f z‖ ≤ ‖z‖) (hf : ∀ z ∈ S, f z ∈ T) :
    HullApprox T h p (f x) := by
  obtain ⟨hn, y, hy, hb, he⟩ := hx
  exact ⟨(hle _).trans hn, _, hy.map f hf, (hle _).trans hb,
    by rw [← map_sub]; exact (hle _).trans he⟩
theorem map₂ (hx : HullApprox S h p x) {g : ℝ} {y : F}
    (hy : HullApprox T g p y) (f : E →ₗ[ℂ] F →ₗ[ℂ] G)
    (hle : ∀ z w, ‖f z w‖ ≤ ‖z‖ * ‖w‖)
    (hf : ∀ z ∈ S, ∀ w ∈ T, f z w ∈ U) :
    HullApprox U (h + g + 1) p (f x y) := by
  obtain ⟨hn, a, ha, ha', he⟩ := hx
  obtain ⟨hm, b, hb, hb', hd⟩ := hy
  have hle' := Real.exp_le_exp.mpr (le_add_of_nonneg_right (a := h + g) zero_le_one)
  have bound {z w r t} (hz : ‖z‖ ≤ exp r) (hw : ‖w‖ ≤ exp t) :
      ‖f z w‖ ≤ exp (r + t) := by
    rw [Real.exp_add]
    exact (hle ..).trans (mul_le_mul hz hw (norm_nonneg _) (Real.exp_pos _).le)
  refine ⟨(bound hn hm).trans hle', _, (ha.map₂ hb f hf).mono
    (by rw [← Real.exp_add]; exact hle'), (bound ha' hb').trans hle', ?_⟩
  rw [← sub_add_sub_cancel (f x y) (f x b), ← map_sub, ← LinearMap.sub_apply, ← map_sub]
  refine (norm_add_le ..).trans ((add_le_add (bound hn hd) (bound he hb')).trans ?_)
  rw [← add_sub_assoc, sub_add_eq_add_sub, add_sub_right_comm _ 1, Real.exp_add _ 1]
  simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp 1) (Real.exp_pos (h + g - p)).le
end HullApprox
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.HullInverse ===
section
section
namespace OAI.NumberTheory.Transcendence
open Real (exp)
open scoped Pointwise
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {S : Set A} {x : A} {δ p : ℝ}
theorem HullApprox.inverse_one_sub [CompleteSpace A] (hx : HullApprox S (-δ) p x)
    (hδ : 1 ≤ δ) (hone : ‖(1 : A)‖ ≤ 1) (hS : 1 ∈ S)
    {N : ℕ} (hN : p ≤ N * δ) :
    IsUnit (1 - x) ∧ HullApprox (S ^ N) 4 p (Ring.inverse (1 - x)) := by
  have he : exp (-δ) ≤ 1/2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num)
      ((show (2 : ℝ) ≤ δ + 1 by linarith).trans (Real.add_one_le_exp _))
  obtain ⟨hx, y, hy, hn, hxy⟩ := hx
  have hu : IsUnit (1 - x) :=
    isUnit_one_sub_of_norm_lt_one ((hx.trans he).trans_lt (by norm_num))
  let a := Ring.inverse (1 - x)
  have ha : a = 1 + x * a := by
    rw [← sub_eq_iff_eq_add, ← one_sub_mul]
    exact Ring.mul_inverse_cancel _ hu
  have hna : ‖a‖ ≤ 2 := by
    have hh : ‖a‖ ≤ 1 + 1/2 * ‖a‖ :=
      (congrArg norm ha).le.trans ((norm_add_le ..).trans (add_le_add hone
        ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (hx.trans he) (norm_nonneg _)))))
    linarith
  have aux (n : ℕ) :
      ∃ z, InHull (S ^ n) 2 z ∧ ‖z‖ ≤ 2 ∧
        ‖a - z‖ ≤ 2 * exp (-p) + 2 * exp (n * -δ) := by
    induction n with
    | zero =>
      refine ⟨0, .mono .zero (by norm_num), by simp, ?_⟩
      simpa using hna.trans (le_add_of_nonneg_left (show 0 ≤ 2 * exp (-p) by positivity))
    | succ n ih =>
      obtain ⟨z, hz, hb, herr⟩ := ih
      have hyz : InHull (S ^ (n + 1)) (exp (-δ) * 2) (y * z) := by
        rw [pow_succ']
        exact hy.map₂ hz (LinearMap.mul ℂ A) (fun _ h _ k => Set.mul_mem_mul h k)
      have m1 : 1 + exp (-δ) * 2 ≤ 2 := by linarith only [he]
      refine ⟨1 + y * z,
        ((InHull.of_mem (Set.one_mem_pow hS)).add hyz).mono m1,
        (norm_add_le ..).trans ((add_le_add hone ((norm_mul_le ..).trans
          (mul_le_mul hn hb (norm_nonneg _) (Real.exp_pos _).le))).trans m1), ?_⟩
      rw [ha, add_sub_add_left_eq_sub, ← sub_add_sub_cancel (x * a) (y * a),
        ← sub_mul, ← mul_sub]
      have herr1 : ‖(x - y) * a‖ ≤ exp (-δ - p) * 2 :=
        (norm_mul_le ..).trans (mul_le_mul hxy hna (norm_nonneg _) (Real.exp_pos _).le)
      refine (norm_add_le ..).trans ((add_le_add herr1 ((norm_mul_le ..).trans
        (mul_le_mul hn herr (norm_nonneg _) (Real.exp_pos _).le))).trans ?_)
      rw [Nat.cast_succ, add_mul, one_mul, sub_eq_add_neg, Real.exp_add, Real.exp_add]
      linarith only [mul_le_mul_of_nonneg_right he (Real.exp_pos (-p)).le]
  obtain ⟨z, hz, hb, hez⟩ := aux N
  have big : 2 ≤ exp 4 := by linarith only [Real.add_one_le_exp 4]
  refine ⟨hu, hna.trans big, z, hz.mono big, hb.trans big, hez.trans ?_⟩
  rw [sub_eq_add_neg, Real.exp_add, mul_neg]
  linarith only [mul_le_mul_of_nonneg_right (Real.add_one_le_exp 4) (Real.exp_pos (-p)).le,
    Real.exp_le_exp.mpr (neg_le_neg hN), Real.exp_pos (-p)]
theorem HullApprox.inverse_of_scaled [CompleteSpace A] {c : ℂ} (hc : c ≠ 0)
    {g : ℝ} (hb : ‖c‖ ≤ exp g) (hx : HullApprox S (-δ) p (1 - c • x))
    (hδ : 1 ≤ δ) (hone : ‖(1 : A)‖ ≤ 1) (hS : 1 ∈ S)
    {N : ℕ} (hN : p ≤ N * δ) :
    IsUnit x ∧ HullApprox (S ^ N) (g + 4) p (Ring.inverse x) := by
  have hh := hx.inverse_one_sub hδ hone hS hN
  rw [sub_sub_cancel] at hh
  have hu : IsUnit x := by
    have hc' := isUnit_iff_ne_zero.mpr hc
    rw [← inv_smul_smul₀ hc x, Algebra.smul_def]
    exact (hc'.inv.map _).mul hh.1
  have he : Ring.inverse x = c • Ring.inverse (c • x) := by
    apply hu.mul_left_cancel
    rw [Ring.mul_inverse_cancel _ hu, mul_smul_comm, ← smul_mul_assoc,
      Ring.mul_inverse_cancel _ hh.1]
  exact ⟨hu, he.symm ▸ hh.2.smul hb⟩
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Continuation.Dominance ===
section
section
namespace OAI.NumberTheory.Transcendence.Curves.Kernel.Packet
open Real (exp)
open scoped Pointwise
variable {A : Finset ℂ} {R X : ℝ} {h : ℕ} (P : Packet A R X h)
  {x y : U A}
public structure Matches {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : πpath x y → E) (z : E) : Prop where
  bound : ∀ p ∈ (P.w x y).support, ‖F p‖ ≤ exp (h / 100)
  error : ‖z - ∑ p ∈ (P.w x y).support, P.w x y p • F p‖ ≤ exp (-X * h / 2)
private theorem approx_of_sum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Set E}
    {ι : Type*} {s : Finset ι} {f : ι → E} {c : ι → ℂ} {z : E} {a b d p : ℝ}
    (hf : ∀ i ∈ s, ‖f i‖ ≤ exp a)
    (hS : ∀ i ∈ s, f i ∈ S)
    (hc : ∑ i ∈ s, ‖c i‖ ≤ exp b)
    (hz : ‖z - ∑ i ∈ s, c i • f i‖ ≤ exp (d - p))
    (hp : 1 ≤ p) (hb : b ≤ d) (hd : b + a ≤ d - 1) :
    HullApprox S d p z := by
  have hnorm : ‖∑ i ∈ s, c i • f i‖ ≤ exp (d - 1) := by
    refine (norm_sum_le_of_le s (fun i hi =>
      (norm_smul_le ..).trans (mul_le_mul_of_nonneg_left (hf i hi) (norm_nonneg _)))).trans ?_
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hd
  refine ⟨?_, _, (InHull.sum fun i hi => InHull.atom (hS i hi) (c i)).mono
    (hc.trans (Real.exp_le_exp.mpr hb)), hnorm.trans (Real.exp_le_exp.mpr (by linarith)), hz⟩
  have diff := hz.trans (Real.exp_le_exp.mpr (sub_le_sub_left hp d))
  rw [← sub_add_cancel z (∑ i ∈ s, c i • f i)]
  refine (norm_add_le ..).trans ((add_le_add diff hnorm).trans ?_)
  calc
    _ ≤ exp (d - 1) * exp 1 := by
      simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left
        (Real.add_one_le_exp 1) (Real.exp_pos (d - 1)).le
    _ = _ := by rw [← Real.exp_add, sub_add_cancel]
variable {P}
theorem Matches.approx
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : πpath x y → E} {z : E} (hz : P.Matches F z)
    (hR : 1 ≤ overhead R) (hX : 100 * overhead R ≤ X) (hh : 4 ≤ h)
    {S : Set E} (hS : ∀ p ∈ (P.w x y).support, F p ∈ S) :
    HullApprox S (4 * overhead R * h) (X * h / 4) z := by
  have h4 : (4 : ℝ) ≤ h := by exact_mod_cast hh
  have hcost := mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg' (α := ℝ) h)
  have hprec := mul_le_mul_of_nonneg_right hX (Nat.cast_nonneg' (α := ℝ) h)
  apply approx_of_sum hz.bound hS (P.mass x y)
  · exact hz.error.trans (Real.exp_le_exp.mpr (by linarith))
  all_goals linarith
theorem Matches.approx_off
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : πpath x y → E} {z : E} (hz : P.Matches F z)
    (hR : 1 ≤ overhead R) (hX : 100 * overhead R ≤ X) (hh : 4 ≤ h)
    {S : Set E} (hS : ∀ p ∈ (P.w x y).support, F p ∈ S)
    (hx : InCore R x) (hy : InCore R y) (hxy : dist x y ≤ 1 / overhead R) :
    HullApprox S (-(h / 2 : ℝ)) (X * h / 4)
      (F (direct x y) - (P.w x y (direct x y))⁻¹ • z) := by
  classical
  let d := direct x y
  let w := P.w x y
  let c := (w d)⁻¹
  let s := w.support.erase d
  have hwd : exp (-overhead R * h) ≤ ‖w d‖ := P.direct_lower hx hy hxy
  have hp := (Real.exp_pos _).trans_le hwd
  have hne : w d ≠ 0 := norm_pos_iff.mp hp
  have hc : ‖c‖ ≤ exp (overhead R * h) := by
    have := inv_anti₀ (Real.exp_pos _) hwd
    rwa [← norm_inv, neg_mul, Real.exp_neg, inv_inv] at this
  have h4 : (4 : ℝ) ≤ h := by exact_mod_cast hh
  have hcost := mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg' (α := ℝ) h)
  have hprec := mul_le_mul_of_nonneg_right hX (Nat.cast_nonneg' (α := ℝ) h)
  refine approx_of_sum (s := s) (c := fun p => -(c * w p)) (b := -(h : ℝ))
    (fun p hp => hz.bound p (Finset.mem_of_mem_erase hp))
    (fun p hp => hS p (Finset.mem_of_mem_erase hp)) ?_ ?_ (by linarith) (by linarith) (by linarith)
  · simp only [norm_neg, norm_mul, ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left
      (P.off_direct hx hy hxy s (Finset.notMem_erase _ _)) (norm_nonneg _)).trans ?_
    apply le_of_eq
    rw [mul_comm, mul_assoc, ← norm_mul]
    change _ * ‖w d * (w d)⁻¹‖ = _
    rw [mul_inv_cancel₀ hne, norm_one, mul_one]
  · have hd : d ∈ w.support := Finsupp.mem_support_iff.mpr hne
    have e :
        c • (∑ p ∈ w.support, w p • F p) =
          F d + c • (∑ p ∈ s, w p • F p) := by
      rw [← Finset.add_sum_erase _ _ hd, smul_add, smul_smul]
      dsimp only [c]
      rw [inv_mul_cancel₀ hne, one_smul]
    change ‖F d - c • z - _‖ ≤ _
    simp only [neg_smul, Finset.sum_neg_distrib, mul_smul, ← Finset.smul_sum]
    rw [sub_neg_eq_add, sub_add_eq_add_sub, ← e, ← smul_sub]
    refine (norm_smul_le ..).trans ?_
    rw [norm_sub_rev]
    exact (mul_le_mul hc hz.error (norm_nonneg _) (Real.exp_pos _).le).trans
      (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith))
theorem Matches.approx_inv
    {E : Type*} [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E]
    {F : πpath x y → E} {z : E} (hz : P.Matches F z)
    (hR : 1 ≤ overhead R) (hX : 100 * overhead R ≤ X) (hh : 4 ≤ h)
    {S : Set E} (hS : ∀ p ∈ (P.w x y).support, F p ∈ S)
    (hx : InCore R x) (hy : InCore R y) (hxy : dist x y ≤ 1 / overhead R)
    (hone : ‖(1 : E)‖ ≤ 1) (hd : F (direct x y) = 1) :
    IsUnit z ∧ HullApprox (S ^ ⌈X⌉₊) (4 * overhead R * h) (X * h / 4)
      (Ring.inverse z) := by
  have hwd := P.direct_lower hx hy hxy
  have hne := norm_pos_iff.mp ((Real.exp_pos _).trans_le hwd)
  have h1 : 1 ∈ S := hd ▸ hS _ (Finsupp.mem_support_iff.mpr hne)
  have hc : ‖(P.w x y (direct x y))⁻¹‖ ≤ exp (overhead R * h) := by
    have := inv_anti₀ (Real.exp_pos _) hwd
    rwa [← norm_inv, neg_mul, Real.exp_neg, inv_inv] at this
  have h4 : (4 : ℝ) ≤ h := by exact_mod_cast hh
  have hn : X * h / 4 ≤ ⌈X⌉₊ * (h / 2 : ℝ) := by
    have hx : 0 ≤ X := by linarith
    have := mul_le_mul_of_nonneg_right (Nat.le_ceil X) (Nat.cast_nonneg' (α := ℝ) h)
    linarith [mul_nonneg hx (Nat.cast_nonneg' (α := ℝ) h)]
  have off := hz.approx_off hR hX hh hS hx hy hxy
  rw [hd] at off
  obtain ⟨hu, hm⟩ := off.inverse_of_scaled (inv_ne_zero hne) hc (by linarith) hone h1 hn
  have hcost := mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg' (α := ℝ) h)
  exact ⟨hu, hm.weaken (by linarith)⟩
end OAI.NumberTheory.Transcendence.Curves.Kernel.Packet
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Continuation.Localization ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Continuation
open Kernel Matrix Metric Filter
open Real (exp)
open scoped Matrix.Norms.Operator Topology Kronecker
open scoped Pointwise
variable {A : Finset ℂ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {x y z w : U A} {R X Y : ℝ} {t m h : ℕ}
namespace System
variable (s : System A ι)
public def atoms (R : ℝ) (n : ℕ) (x y : U A) : Set (Matrix ι ι ℂ) :=
  {g | ∃ p : πpath x y, Short R n p ∧ g = s.T p}
lemma mul_atoms {i j k : ℕ} (hk : i + j ≤ k) :
    ∀ a ∈ s.atoms R j y z, ∀ b ∈ s.atoms R i x y, a * b ∈ s.atoms R k x z := by
  rintro _ ⟨q, hq, rfl⟩ _ ⟨p, hp, rfl⟩
  exact ⟨_, (hp.trans hq).mono_length hk, (s.trans ..).symm⟩
lemma atoms_pow (hx : InCore R x) (i k : ℕ) :
    s.atoms R i x x ^ k ⊆ s.atoms R (k*i) x x := by
  induction k with
  | zero =>
    rw [pow_zero, zero_mul]
    exact fun a ha => ⟨_, .refl hx, (show a = 1 from ha).trans (s.refl _).symm⟩
  | succ k ih =>
    rw [pow_succ', Nat.succ_mul]
    exact Set.mul_subset_iff.mpr fun a ha b hb => s.mul_atoms le_rfl a ha b (ih hb)
lemma backward_test (x : U A) (hY : 0 ≤ Y)
    (hs : s.Control (testRadius R Y) (h / (overhead R * Y))) :
    Test R Y h (fun _ => normSeminorm ℂ _) (fun y (p : πpath x y) => s.T p.symm) where
  extn := .norm (Real.one_le_exp (by positivity))
  analytic {y} p := by
    simp only [πpath.symm_of_trans, direct_symm, s.trans]
    exact analyticAt_const.op_mul (s.backward_center y)
  growth hp := (hs.short hp.symm).trans <| Real.exp_le_exp.mpr (by
    rw [← mul_div_assoc]; exact le_add_of_nonneg_left (by positivity))
public structure BackwardGauge (R X : ℝ) (t m : ℕ) (x : U A) where
  P : ℂ → Matrix ι ι ℂ
  d : ℕ
  poly : Poly d P
  degree : (t : ℝ) * d ≤ m / X
  L : ℕ
  J : ℕ
  length : L + J ≤ ⌈X^20⌉₊
  raw {y w : U A} {p : πpath y w} :
    Short R (t+1) p → ‖s.T p‖ ≤ exp m
  localize {y w : U A} {p : πpath y w} :
    Short R (t+1) p →
      HullApprox (s.atoms R L y x) m (4 * X * m) (P w * s.T p)
  invert {w : U A} :
    Edge R x w → dist x w ≤ 1 / overhead R →
      IsUnit (P w * s.forward x w) ∧
      HullApprox (s.atoms R J x x) m (4 * X * m) (P w * s.forward x w)⁻¹
lemma exists_backwardGauge [KernelClaim]
    (hg : Geometry A R)
    (hx : InCore R x)
    (hl : 1000 * overhead R * (t + 1) ≤ X)
    (hm : X^20 ≤ m)
    (hs : s.Control (exp (X^20)) (2 * (m / X^20))) :
    Nonempty (s.BackwardGauge R X t m x) := by
  obtain ⟨Y,h,r⟩ := Room.exists_room (hg.one_le.trans (overhead_ge hg.one_le)) hl hm
  obtain ⟨K⟩ := KernelClaim.packet hg r.one_le_Y r.hlarge
  have ht := hs.restrict (testRadius_pos R Y) (Real.exp_le_exp.mpr r.testing)
  obtain ⟨P,hp,_,herr⟩ :=
    K.localize hx (s.backward_test x r.Ypos.le (ht.weaken r.slope))
  let L := pathLen (overhead R) Y t
  have bound {y w : U A} {p : πpath y w} (hshort : Short R L p) :
      ‖s.T p‖ ≤ exp (h / 100) :=
    ((ht.restrict hg.pos (testRadius_ge hg.one_le r.one_le_Y)).short hshort).trans
      (Real.exp_le_exp.mpr r.charge)
  have lite {y w : U A} {p : πpath y w} (hshort : Short R (t+1) p) :
      ‖s.T p‖ ≤ exp (h / 100) :=
    bound (hshort.mono_length (Nat.le_add_right ..))
  have short {y w : U A} {p : πpath y w} (hshort : Short R (t+1) p)
      (q : πpath x w) (hq : q ∈ (K.w x w).support) :
      Short R L (p.trans q.symm) :=
    hshort.trans (K.short hq).symm
  have atom {y w : U A} {p : πpath y w} (hshort : Short R (t+1) p)
      (q : πpath x w) (hq : q ∈ (K.w x w).support) :
      s.T (p.trans q.symm) ∈ s.atoms R L y x :=
    ⟨_, short hshort q hq, rfl⟩
  have packet {y w : U A} {p : πpath y w} (hshort : Short R (t+1) p) :
      K.Matches (fun q : πpath x w => s.T (p.trans q.symm)) (P w * s.T p) := by
    refine ⟨fun q hq => bound (short hshort q hq), ?_⟩
    simp only [s.trans, ← Matrix.smul_mul, ← Matrix.sum_mul, ← Matrix.sub_mul]
    refine (norm_mul_le ..).trans ((mul_le_mul (herr w hshort.target)
      (lite hshort) (norm_nonneg _) (Real.exp_nonneg _)).trans ?_)
    rw [← Real.exp_add, Real.exp_le_exp]
    have hh : 0 ≤ (h : ℝ) := Nat.cast_nonneg _
    linarith only [hh, mul_le_mul_of_nonneg_right r.one_le_Y hh]
  refine ⟨P, _, hp, r.degree, L, _, r.length, ?_, ?_, ?_⟩
  · exact fun hshort => (lite hshort).trans (Real.exp_le_exp.mpr
      ((div_le_self (by positivity) (by norm_num)).trans r.h_le_m))
  · exact fun hshort => ((packet hshort).approx r.one_le_D r.Ylarge r.hlarge
      (atom hshort)).mono r.cost r.prec
  · intro w hw hd
    have hshort := hw.short.mono_length (Nat.le_add_left _ t)
    obtain ⟨hu, ha⟩ := (packet hshort).approx_inv r.one_le_D r.Ylarge r.hlarge
      (atom hshort) hx hw.target hd opNorm_one_le
      (by rw [Path.Homotopic.Quotient.trans_symm, s.refl])
    rw [s.forward_coe, nonsing_inv_eq_ringInverse]
    exact ⟨hu, (ha.widen (s.atoms_pow hx L _)).mono r.cost r.prec⟩
end System
end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Continuation.Tau ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Real (exp log)
open MatrixApprox
theorem norm_natCast_choose_le {R : Type*} [NormedField R] (j i : ℕ) :
    ‖(j.choose i : R)‖ ≤ exp j := by
  calc
    _ ≤ (j.choose i : ℝ) := by simpa using (norm_nsmul_le (a := (1 : R)) (n := j.choose i))
    _ ≤ 2 ^ j := by exact_mod_cast Nat.choose_le_two_pow ..
    _ ≤ exp j := by
      rw [← mul_one (j : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1]) _
theorem translateMat_small {R : Type*} [NormedField R] {a : R} {h : ℝ}
    (m n : ℕ) (hh : 0 ≤ h) (ha : ‖a‖ ≤ exp h) :
    MatSmall ((1 + h) * n) (translateMat m n a) := by
  intro i j
  rw [translateMat_apply, norm_mul, norm_pow]
  have hj := j.isLt.le
  refine (mul_le_mul (norm_natCast_choose_le ..) (pow_le_pow_left₀ (norm_nonneg _) ha _)
    (by positivity) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, add_mul, one_mul, mul_comm h]
  exact add_le_add (Nat.cast_le.mpr hj)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Nat.sub_le ..).trans hj)) hh)
namespace Curves.Continuation
theorem le_len (m t : ℕ) : m ≤ len m t := by
  rw [len_eq]; exact Nat.le_mul_of_pos_left _ (by positivity)
theorem tau_zero {R : Type*} [CommRing R] (m : ℕ) (z : ℕ → R) :
    tau m 0 z = (1 : Matrix (Fin m) (Fin m) R) := rfl
theorem tau_succ {R : Type*} [CommRing R] (m t : ℕ) (z : ℕ → R) :
    tau m (t+1) z = tau m t (fun i => z (i+1)) *
      translateMat (len m t) (len m (t+1)) (z 1 - z 0) := rfl
theorem map_tau {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (m t : ℕ) (z : ℕ → R) :
    (tau m t z).map f = tau m t (fun i => f (z i)) := by
  induction t generalizing z with
  | zero => rw [tau_zero, tau_zero]; exact Matrix.map_one _ (map_zero f) (map_one f)
  | succ t ih =>
    rw [tau_succ, tau_succ, Matrix.map_mul, ih, ← translateMat_map, map_sub]
theorem tau_small {R : Type*} [NormedField R] (m t : ℕ) (z : ℕ → R)
    {h : ℝ} (hh : 0 ≤ h) (hz : ∀ i < t, ‖z (i+1) - z i‖ ≤ exp h) :
    MatSmall ((4 + 2*h) * len m t) (tau m t z) := by
  induction t generalizing z with
  | zero =>
    rw [tau_zero]
    exact MatSmall.one.mono (by positivity)
  | succ t ih =>
    rw [tau_succ]
    refine ((ih (fun i => z (i+1)) (fun i hi => hz _ (Nat.succ_lt_succ hi))).mul
      (translateMat_small _ _ hh (hz 0 (Nat.zero_lt_succ _)))).mono ?_
    rw [Fintype.card_fin, len, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [Real.log_le_self (Nat.cast_nonneg (len m t))]
end Curves.Continuation
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.TaylorShift ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : ℂ → E} {x y : ℂ} {r : ℝ}
public def tcoeff (f : ℂ → E) (x : ℂ) (n : ℕ) :=
  (n.factorial : ℂ)⁻¹ • iteratedDeriv n f x
open Filter Topology
theorem tcoeff_congr {g : ℂ → E} (h : f =ᶠ[𝓝 x] g) (n : ℕ) :
    tcoeff f x n = tcoeff g x n := by
  rw [tcoeff, tcoeff, h.iteratedDeriv_eq]
variable [CompleteSpace E]
theorem hasSum_tcoeff_shift (hf : DifferentiableOn ℂ f (ball x r))
    (hy : y ∈ ball x r) (i : ℕ) :
    HasSum (fun j => ((j.choose i : ℂ) * (y - x) ^ (j - i)) • tcoeff f x j)
      (tcoeff f y i) := by
  have hd : DifferentiableOn ℂ (iteratedDeriv i f) (ball x r) := by
    intro z hz
    refine AnalyticAt.differentiableAt ?_ |>.differentiableWithinAt
    induction i with
    | zero =>
      rw [iteratedDeriv_zero]
      exact hf.analyticAt (isOpen_ball.mem_nhds hz)
    | succ i ih => rw [iteratedDeriv_succ]; exact ih.deriv
  refine (hasSum_nat_add_iff' i).mp ?_
  rw [Finset.sum_eq_zero (by
    intro j hj; rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj), Nat.cast_zero,
      zero_mul, zero_smul]), sub_zero]
  refine ((Complex.hasSum_taylorSeries_on_ball hd hy).const_smul (i.factorial : ℂ)⁻¹).congr_fun ?_
  intro j
  simp only [Nat.add_sub_cancel, tcoeff, iteratedDeriv_eq_iterate, smul_smul,
    Function.iterate_add_apply]
  congr 1
  have hn (m : ℕ) : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  field_simp [hn]
  rw [← Nat.add_choose_mul_factorial_mul_factorial]
  simp only [Nat.cast_mul]
  ring
theorem norm_tcoeff_le (hr : 0 < r) (hf : DiffContOnCl ℂ f (ball x r))
    {C : ℝ} (hb : ∀ z ∈ sphere x r, ‖f z‖ ≤ C) (n : ℕ) :
    ‖tcoeff f x n‖ ≤ C / r ^ n := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hb
  rw [tcoeff, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀]
  · rwa [← mul_div_assoc]
  exact_mod_cast n.factorial_pos
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Continuation.Accuracy ===
section
section
namespace OAI.NumberTheory.Transcendence.Curves.Continuation
open Real (exp)
open Metric Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {x y : ℂ} {n : ℕ} {k : ℝ}
public structure OnDisk (k h : ℝ) (x : ℂ) (f : ℂ → E) : Prop where
  diff : DiffContOnCl ℂ f (ball x (exp (-k)))
  bound : ∀ z ∈ sphere x (exp (-k)), ‖f z‖ ≤ exp h
theorem OnDisk.tcoeff {f : ℂ → E} {h : ℝ}
    (hf : OnDisk k h x f) (i : ℕ) :
    ‖tcoeff f x i‖ ≤ exp (h + i*k) := by
  have := norm_tcoeff_le (Real.exp_pos _) hf.diff hf.bound i
  rwa [← Real.exp_nat_mul, mul_neg, ← Real.exp_sub, sub_neg_eq_add] at this
private theorem shift_error (hk : 1 ≤ k) {f : ℂ → E} {h : ℝ}
    (hf : OnDisk k h x f)
    (hd : ‖y-x‖ ≤ exp (-1000*k)) (i : Fin n) :
    ‖tcoeff f y i - ∑ j, translateMat n (2*n) (y-x) i j • tcoeff f x j‖ ≤
      exp (h - 500*k*n) * 2 := by
  have hy : y ∈ ball x (exp (-k)) := by
    rw [mem_ball, dist_eq_norm]
    exact hd.trans_lt (Real.exp_lt_exp.mpr (by linarith))
  have hs := (hasSum_nat_add_iff' (2*n)).mpr
    (hasSum_tcoeff_shift hf.diff.differentiableOn hy i)
  rw [← Fin.sum_univ_eq_sum_range] at hs
  simp only [translateMat_apply]
  have hneg : exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1])
  have hg := hasSum_geometric_of_lt_one (Real.exp_pos (-1)).le
    (hneg.trans_lt (by norm_num))
  have hg' : (1 - exp (-1))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  refine le_trans (hs.norm_le_of_bounded (hg.mul_left (exp (h - 500*k*n))) ?_)
    (mul_le_mul_of_nonneg_left hg' (Real.exp_pos _).le)
  intro j
  have hi := i.isLt
  have hw : ‖y - x‖ ^ (j + 2*n - i) ≤ exp (-1000*k) ^ (j+n) :=
    (pow_le_pow_left₀ (norm_nonneg _) hd _).trans
      (pow_le_pow_of_le_one (Real.exp_pos _).le
        (Real.exp_le_one_iff.mpr (by linarith)) (by omega))
  rw [norm_smul, norm_mul, norm_pow]
  refine le_trans (mul_le_mul
    (mul_le_mul (norm_natCast_choose_le ..) hw (by positivity) (Real.exp_pos _).le)
    (hf.tcoeff _) (norm_nonneg _) (by positivity)) ?_
  simp only [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat]
  have hj := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) j)
  have hn := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) n)
  linarith
private theorem shift_step (hk : 1 ≤ k) {f : ℂ → E} {h : ℝ}
    (hf : OnDisk k h x f)
    (hd : ‖y-x‖ ≤ exp (-1000*k)) {v : Fin (2*n) → E}
    (hv : ∀ j, ‖tcoeff f x j.val - v j‖ ≤ exp (h - 100*k*(2*n : ℕ)))
    (i : Fin n) :
    ‖tcoeff f y i - ∑ j, translateMat n (2*n) (y-x) i j • v j‖ ≤
      exp (h - 100*k*n) := by
  have hmat := translateMat_small n (2*n) le_rfl
    (hd.trans (Real.exp_le_exp.mpr (show -1000*k ≤ 0 by linarith)))
  rw [add_zero, one_mul] at hmat
  let f₀ := fun j : Fin (2*n) => translateMat n (2*n) (y-x) i j • tcoeff f x j
  let f₁ := fun j : Fin (2*n) => translateMat n (2*n) (y-x) i j • v j
  have hh :
      ‖∑ j, f₀ j - ∑ j, f₁ j‖ ≤
        (2*n : ℕ) * (exp (2*n : ℕ) * exp (h - 100*k*(2*n : ℕ))) := by
    have hj (j) : ‖f₀ j - f₁ j‖ ≤ exp (2*n : ℕ) * exp (h - 100*k*(2*n : ℕ)) := by
      dsimp only [f₀, f₁]
      rw [← smul_sub, norm_smul]
      exact mul_le_mul (hmat i j) (hv j) (norm_nonneg _) (Real.exp_pos _).le
    rw [← Finset.sum_sub_distrib]
    simpa using norm_sum_le_of_le Finset.univ (fun j _ => hj j)
  rw [← sub_add_sub_cancel (tcoeff f y i) (∑ j, f₀ j)]
  refine (norm_add_le ..).trans ((add_le_add (shift_error hk hf hd i) hh).trans ?_)
  push_cast
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast ((Nat.zero_le _).trans_lt i.isLt)
  have hkn := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) n)
  have ht : 2 ≤ exp 1 := by linarith only [Real.add_one_le_exp 1]
  calc
    _ ≤ exp (h - 100*k*n - 1) + exp (h - 100*k*n - 1) := by
      apply add_le_add
      · refine (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith only [hn, hkn]
      · have hn' : (2 * n : ℝ) ≤ exp (2 * n) := by
          linarith only [Real.add_one_le_exp (2 * n)]
        refine (mul_le_mul_of_nonneg_right hn' (by positivity)).trans ?_
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        linarith only [hn, hkn]
    _ ≤ _ := by
      rw [← mul_two]
      refine (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, sub_add_cancel]
public structure Trail (k h : ℝ) (t : ℕ) (z : ℕ → ℂ) (f : ℕ → ℂ → E) : Prop where
  disk : ∀ i ≤ t, OnDisk k h (z i) (f i)
  step : ∀ i < t, ‖z (i+1) - z i‖ ≤ exp (-1000*k)
  germ : ∀ i < t, f i =ᶠ[𝓝 (z (i+1))] f (i+1)
variable {h : ℝ} {t : ℕ} {z : ℕ → ℂ} {f : ℕ → ℂ → E}
theorem Trail.acc_of_input (hf : Trail k h t z f) (hk : 1 ≤ k)
    (m : ℕ) {v : Fin (len m t) → E}
    (hv : ∀ j, ‖tcoeff (f 0) (z 0) j.val - v j‖ ≤ exp (h - 100*k*len m t))
    (i : Fin m) :
    ‖tcoeff (f t) (z t) i - ∑ j, tau m t z i j • v j‖ ≤
      exp (h - 100*k*m) := by
  induction t generalizing z f with
  | zero =>
    change ‖tcoeff (f 0) (z 0) i -
      ∑ j : Fin m, (1 : Matrix (Fin m) (Fin m) ℂ) i j • v j‖ ≤ _
    have hsum : (∑ j : Fin m, (1 : Matrix (Fin m) (Fin m) ℂ) i j • v j) = v i := by rw [Finset.sum_eq_single i (fun j _ hj => by simp [Matrix.one_apply, Ne.symm hj]) (by simp)]; simp [Matrix.one_apply]
    rw [hsum]; simpa [len] using hv i
  | succ t ih =>
    have hF : Trail k h t (fun j => z (j+1)) (fun j => f (j+1)) :=
      ⟨fun j hj => hf.disk _ (by omega), fun j hj => hf.step _ (by omega),
        fun j hj => hf.germ _ (by omega)⟩
    let w := fun j => ∑ l, translateMat (len m t) (len m (t+1)) (z 1-z 0) j l • v l
    have hw (j) : ‖tcoeff (f 1) (z 1) j.val - w j‖ ≤ exp (h - 100*k*len m t) := by
      rw [← tcoeff_congr (hf.germ 0 (by omega))]
      exact shift_step hk (hf.disk 0 (by omega)) (hf.step 0 (by omega)) hv j
    simp only [tau_succ, Matrix.mul_apply, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.smul_sum]
    exact ih hF hw
theorem Trail.acc (hf : Trail k h t z f) (hk : 1 ≤ k)
    (m : ℕ) (i : Fin m) :
    ‖tcoeff (f t) (z t) i - ∑ j, tau m t z i j • tcoeff (f 0) (z 0) j‖ ≤
      exp (h - 100*k*m) :=
  hf.acc_of_input hk m (fun _ => by rw [sub_self, norm_zero]; exact (Real.exp_pos _).le) _
omit [CompleteSpace E] in
theorem Trail.monomial (hf : Trail k h t z f) (hk : 1 ≤ k)
    (a : ℂ) (ha : ∀ i ≤ t, ‖z i - a‖ ≤ exp k) (j : ℕ) :
    Trail k (j * (k+1) + h) t z (fun i w => (w-a)^j • f i w) := by
  refine ⟨fun i hi => ⟨?_, ?_⟩, hf.step,
    fun i hi => (hf.germ i hi).mono fun _ he => congrArg (_ • ·) he⟩
  · exact ((differentiable_id.sub_const a).pow j).diffContOnCl.smul (hf.disk i hi).diff
  intro w hw
  have hwa : ‖w - a‖ ≤ exp (k+1) := by
    rw [← sub_add_sub_cancel w (z i) a]
    rw [mem_sphere, dist_eq_norm] at hw
    refine (norm_add_le ..).trans ((add_le_add
      (hw.le.trans (Real.exp_le_exp.mpr (show -k ≤ k by linarith))) (ha i hi)).trans ?_)
    rw [Real.exp_add, ← mul_two]
    exact mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp 1]) (Real.exp_pos _).le
  rw [norm_smul, norm_pow, Real.exp_add, Real.exp_nat_mul]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hwa _) ((hf.disk i hi).bound w hw)
    (norm_nonneg _) (by positivity)
end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MumfordTate.L.Payload ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.L
open Curves Curves.Kernel MatrixApprox
open Matrix
open scoped Kronecker Matrix.Norms.Operator
variable {K X X' Y Y' : Type}
public def warped [Semiring K]
    [Fintype Y] [Fintype X]
    {T U : Type} [Fintype T] [Fintype U] [DecidableEq T] [DecidableEq U]
    (C : Matrix Y' Y K) (A : Matrix (Y × T) (X × U) K) (D : Matrix X X' K) :
    Matrix (Y' × T) (X' × U) K :=
  (C ⊗ₖ (1 : Matrix T T K)) * A * (D ⊗ₖ (1 : Matrix U U K))
public def matSeries (x : ℂ) (f : ℂ → Matrix Y X ℂ) :
    Matrix Y X (PowerSeries ℂ) :=
  of fun i j => taylorSeries x (fun z => f z i j)
variable {B : Base}
public def intoJet [Fintype X] [DecidableEq X] (m : ℕ)
    (g : B.plane → GL X ℂ) : Matrix (Fin m × X) (Fin m × X) ℂ :=
  conv m m (matSeries B.a (fun z => (g (toU B.poles z)).val)) *
    (shiftMatrix m m (B.a : ℂ) ⊗ₖ 1)
public def fromJet [Fintype X] [DecidableEq X] (m : ℕ)
    (g : B.plane → GL X ℂ) : Matrix (Fin m × X) (Fin m × X) ℂ :=
  (shiftMatrix m m (-(B.a : ℂ)) ⊗ₖ 1) *
    conv m m (matSeries B.a (fun z => (g (toU B.poles z))⁻¹.val))
public abbrev GateMat (S M : ℕ → Type) (K : Type) (m q : ℕ) :=
  Matrix ((Fin m × S q) × M q) ((Fin m × S 0) × M 0) K
public abbrev Meters (B : Base) (S : ℕ → Type)
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] :=
  ∀ i, B.plane → GL (S i) ℂ
variable {S M : ℕ → Type}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
public def Tape.view (t : Tape ℂ) (m q : ℕ) (H : Meters B S)
    (F : Steps S M (PowerSeries ℂ)) :
    GateMat S M ℂ m q :=
  warped (intoJet m (H q)) (t.gate m q F) (fromJet m (H 0))
open Path.Homotopic.Quotient
public structure Stage (B : Base) (X : Type) [Fintype X] [DecidableEq X] where
  mon : B.Loop → GL X ℂ
  chart : {x : B.plane} → πpath B.anchor x → GL X ℂ
public structure Stage.Valid [Fintype X] [DecidableEq X] (s : Stage B X) : Prop where
  trans (p : B.Loop) {x : B.plane} (q : πpath B.anchor x) :
    s.chart (p.trans q) = s.chart q * s.mon p
  analytic {x} (p : πpath B.anchor x) (i j) :
    AnalyticAt ℂ (fun y => (s.chart (p.trans (direct x (toU _ y)))).val i j) (x : ℂ)
public structure Payload (B : Base) (S M : ℕ → Type)
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] where
  stage : ∀ i, Stage B (S i)
  model : Steps S M ℂ
  station : Steps S M (PowerSeries ℂ)
namespace Payload
variable (P : Payload B S M)
public def along (i : ℕ) {x : B.plane} (p : πpath B.anchor x) :=
  warped ((P.stage (i+1)).chart p).val (P.model i) ((P.stage i).chart p)⁻¹.val
public structure Valid (q : ℕ) : Prop where
  stage (i) : i ≤ q → (P.stage i).Valid
  cusp (i) : i < q → ∃ δ : ℝ, 0 < δ ∧ ∀ (x : B.plane), ‖(x:ℂ)‖ < δ →
    ∀ p : Path B.anchor x, B.InCusp p → ∀ j k,
      HasSum (fun n => PowerSeries.coeff n (P.station i j k) * (x:ℂ)^n)
        (P.along i (Path.Homotopic.Quotient.mk p) j k)
public abbrev flat : Meters B S := fun i x => ((P.stage i).chart (direct B.anchor x))⁻¹
public def flatGate (t : Tape ℂ) (m q : ℕ) : GateMat S M ℂ m q :=
  t.view m q P.flat P.station
end Payload
public def BothLE [Fintype X] [DecidableEq X] (r : ℝ) (g : GL X ℂ) : Prop :=
  ‖g.val‖ ≤ r ∧ ‖g⁻¹.val‖ ≤ r
public def Moderate [Fintype X] [DecidableEq X] (g : B.plane → GL X ℂ) (d : ℕ) : Prop :=
  (∃ C : ℝ, ∀ x : B.plane, BothLE
    (C * (max 1 ‖(x:ℂ)‖)^d / ‖B.line.d.eval₂ (algebraMap ℚ ℂ) x‖)
    (g x)) ∧
  (∃ v : (x : B.plane) → πpath B.anchor x → GL X ℂ,
    (∀ x p, BothLE 1 (v x p * (g x)⁻¹)) ∧
    ∀ x (p : πpath B.anchor x) (i j),
      AnalyticAt ℂ (fun y => (v _ (p.trans (direct x (toU _ y)))).val i j) (x : ℂ))
public def Around [Fintype X] [DecidableEq X] (g : B.plane → GL X ℂ) (R : ℝ) : Prop :=
  ∀ i j, AnalyticOnNhd ℂ (fun z => (g (toU _ z)).val i j) (Metric.ball B.a (1/R))
public structure Payload.Mild (P : Payload B S M) (q m d : ℕ) (R L : ℝ) (g : Meters B S) :
    Prop extends P.Valid q where
  regular : g = 1 ∨ ∀ i, i ≤ q → Moderate (g i) d ∧ Around (g i) R
  growth (i) : i ≤ q → ∀ x (p : πpath B.anchor x),
    Short L ⌈L⌉₊ p → BothLE (Real.exp (m / L)) (g i x * (P.stage i).chart p)
  size (i) : i < q → ‖P.model i‖ ≤ Real.exp (m / L)
public def Cap (S M : ℕ → Type)
    [∀ i, Fintype (S i)] [∀ i, Fintype (M i)] (q : ℕ) (D : ℝ) : Prop :=
  ∀ i, i ≤ q → (Fintype.card (S i × M i) : ℝ) ≤ D
namespace Payload
variable (P : Payload B S M)
public def letter (i : ℕ) (u v : B.Loop) :=
  warped ((P.stage (i+1)).mon u).val (P.model i) ((P.stage i).mon v)⁻¹.val
public def word (q : ℕ) (u v : ℕ → B.Loop) :=
  msteps (V := fun i => S i × M i)
    (fun i => P.letter i (u i) (v i)) q
public def ideal (m q : ℕ) (u : ℕ → B.Loop) : GateMat S M ℂ m q :=
  layout (1 ⊗ₖ P.word q u u)
end Payload
public structure Alphabet (B : Base) where
  Tag : Type
  [finite : Fintype Tag]
  out : Tag → ℕ → B.Loop
  inp : Tag → ℕ → B.Loop
public instance _mtInst_123 : {B : OAI.NumberTheory.Transcendence.MumfordTate.L.Base} → (self : OAI.NumberTheory.Transcendence.MumfordTate.L.Alphabet B) → Fintype.{0} self.Tag := @_root_.OAI.NumberTheory.Transcendence.MumfordTate.L.Alphabet.finite
public def Payload.expansion (P : Payload B S M) (m q : ℕ) (A : Alphabet B)
    (f : A.Tag → Matrix (Fin m) (Fin m) ℂ) :
    GateMat S M ℂ m q :=
  layout (∑ a, f a ⊗ₖ P.word q (A.out a) (A.inp a))
public def Quick (N : ℝ) (p : B.Loop) : Prop :=
  Short N ⌈N⌉₊ p
namespace Payload
public def via (P P' : Payload B S M) (W : ∀ i, GL (S i) ℂ) (i : ℕ) (p : B.Loop) :=
  (P'.stage i).mon p * W i * ((P.stage i).mon p)⁻¹
public def defect (P P' : Payload B S M) (W : ∀ i, GL (S i) ℂ)
    (i : ℕ) (p : B.Loop) :
    Matrix (S (i+1) × M (i+1)) (S i × M i) ℂ :=
  ((via P P' W (i+1) p).val ⊗ₖ 1) * P.model i -
  P'.model i * ((via P P' W i p).val ⊗ₖ 1)
public def Linked (P P' : Payload B S M) (q : ℕ) (D N h : ℝ) : Prop :=
  ∃ W : ∀ i, GL (S i) ℂ,
    (∀ i, i ≤ q → BothLE (Real.exp h) (W i)) ∧
    ∀ i, i < q → ∃ E : Matrix (S i × M i) (S i × M i) ℂ,
      LowRank (D / N) E ∧
      ∀ p, Quick N p → P.defect P' W i p * E = P.defect P' W i p
end Payload
public structure JetGeometry (B : Base) (R : ℝ) : Prop extends Geometry B.poles R where
  clear : 10 ≤ R * (B.a:ℝ)
  denom : (B.a.den:ℝ) ≤ R
public structure Tape.Special (t : Tape qbar) (a : ℚ) (H : ℝ) : Prop where
  depth_pos : 0 < t.depth
  depth_le : (t.depth:ℝ) ≤ H
  size_pos (j) : 0 < t.size j
  size_le (j) : (t.size j:ℝ) ≤ H
  size_mono : Monotone t.size
  start (i) : t.center i 0 = a
  arch (σ : qbar →+* ℂ) (i j) : ‖σ (t.center i j)‖ ≤ H
  cleared : ∃ n : ℕ, 0 < n ∧ (n:ℝ) ≤ H ∧ ∀ i j, ∃ s t' : ℤ,
    (n:ℂ) * (t.center i j:ℂ) = s + t' * Complex.I
public def reach (H K ρ : ℝ) : ℝ := (H * K / ρ) ^ 100
public def StateFrom {X Y U V : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] (h : ℝ)
    (A B : Matrix (Y × V) (X × U) ℂ) : Prop :=
  ∃ (C : Matrix Y Y ℂ) (D : Matrix X X ℂ),
    MatSmall h C ∧ MatSmall h D ∧ A = warped C B D
public abbrev Tape.here (t : Tape qbar) : Tape ℂ := t.map (algebraMap qbar ℂ)
public structure Guarantees (q : ℕ) (u : ℕ → B.Loop) (t : Tape qbar)
    (d : ℕ) (R H K ρ N L : ℝ) (A : Alphabet B)
    (P : Payload B S M) (g : Meters B S) (m : ℕ) (D : ℝ) : Prop where
  good :
    Near (ρ * m * D) (-(R*m)) (P.flatGate t.here m q) (P.ideal m q u)
  ideal : MatSmall m (P.ideal m q u)
  terminal (σ : qbar →+* ℂ) :
    ∃ f, (∀ a, MatSmall (H*m) (f a)) ∧ MatSmall (H*m) (P.expansion m q A f) ∧
      Near (ρ * m * D) (-(K*m)) (P.flatGate (t.map σ) m q) (P.expansion m q A f)
  physical (t' : Tape ℂ) :
    StateFrom (H*m) (P.flatGate t' m q) (t'.view m q g P.station) ∧
    StateFrom (H*m) (t'.view m q g P.station) (P.flatGate t' m q)
  ordinary (hg : g = 1) (t' : Tape ℂ) :
    StateFrom (H*m) (P.flatGate t' m q) (t'.gate m q P.station) ∧
    StateFrom (H*m) (t'.gate m q P.station) (P.flatGate t' m q)
  ordinary_small (hg : g = 1) (σ : qbar →+* ℂ) :
    MatSmall (H*m) ((t.map σ).gate m q P.station)
  bridge (hg : g = 1) (P' : Payload B S M)
      (h' : P'.Mild q m d R L 1)
      (h : P.Linked P' q D N (m / L))
      (σ : qbar →+* ℂ) :
    ∃ C F, MatSmall (H*m) C ∧ MatSmall (H*m) F ∧
      Near (ρ * m * D) (-(K*m)) ((t.map σ).gate m q P.station)
        (warped C ((t.map σ).gate m q P'.station) F)
public structure GuaranteesAll (q : ℕ) (u : ℕ → B.Loop) (t : Tape qbar)
    (d : ℕ) (R H K ρ N L : ℝ) (A : Alphabet B) : Prop where
  le : N ≤ L
  count : (Fintype.card A.Tag:ℝ) ≤ Real.exp N
  quick (a i) : Quick N (A.out a i) ∧ Quick N (A.inp a i)
  run {S M : ℕ → Type}
      [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
      [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
      {P : Payload B S M} {g : Meters B S} {m : ℕ} {D : ℝ} :
    L ≤ m → Cap S M q D → P.Mild q m d R L g →
    Guarantees q u t d R H K ρ N L A P g m D
public structure Runs (R H : ℝ) (q : ℕ) (u : ℕ → B.Loop) (t : Tape qbar) :
    Prop extends t.Special B.a H where
  guarantees (d : ℕ) {K ρ : ℝ} : 1 ≤ K → 0 < ρ → ρ ≤ 1 →
    ∃ L A, GuaranteesAll q u t d R H K ρ (reach H K ρ) L A
public def jetCost (R : ℝ) : ℝ := Real.exp^[100] R
public class JetTheorem : Prop where
  program {B : Base} {R : ℝ} (geom : JetGeometry B R)
      (q : ℕ) (u : ℕ → B.Loop) (hq : q ≤ R) (hu : ∀ i, i < q → Quick R (u i)) :
    ∃ t, Runs R (jetCost R) q u t
end OAI.NumberTheory.Transcendence.MumfordTate.L
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MumfordTate.L.TapeBounds ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.L
open Matrix MatrixApprox
open Real (exp)
open scoped Matrix.Norms.Operator Kronecker
variable {K U V W X Y : Type} [NormedField K]
  [Fintype U] [Fintype V] [Fintype W] [Fintype X] [Fintype Y]
  {a b : ℝ} {A B : Matrix U V K}
open Classical in
public def fee (K : Type) [NormedField K] : ℝ :=
  if IsUltrametricDist K then 0 else 1
theorem fee_free (K : Type) [NormedField K] [IsUltrametricDist K] : fee K = 0 :=
  if_pos ‹_›
theorem fee_nonneg : 0 ≤ fee K := by unfold fee; split <;> norm_num
theorem fee_le : fee K ≤ 1 := by unfold fee; split <;> norm_num
open Classical in
public def Paid (b : ℝ) (A : Matrix U V K) : Prop :=
  if IsUltrametricDist K then MatSmall b A else ‖A‖ ≤ exp b
namespace Paid
theorem ultra [h : IsUltrametricDist K] : Paid a A ↔ MatSmall a A := by
  rw [Paid, if_pos h]
theorem arch (h : ¬ IsUltrametricDist K) : Paid a A ↔ ‖A‖ ≤ exp a := by
  rw [Paid, if_neg h]
theorem mono (h : Paid a A) (hab : a ≤ b) : Paid b A := by
  unfold Paid at *
  split_ifs at h ⊢
  · exact h.mono hab
  · exact h.trans (Real.exp_le_exp.mpr hab)
theorem of_op (h : ‖A‖ ≤ exp a) : Paid a A := by
  unfold Paid
  split
  · exact MatSmall.of_op h
  · exact h
theorem small (h : Paid a A) : MatSmall a A := by
  unfold Paid at h
  split at h
  · exact h
  · exact MatSmall.of_op h
theorem op {A : Matrix U V ℂ} (h : Paid a A) : ‖A‖ ≤ exp a := by
  have hc : ¬ IsUltrametricDist ℂ := by
    intro
    have := IsUltrametricDist.norm_natCast_le_one ℂ 2
    norm_num at this
  exact (arch hc).mp h
theorem zero : Paid a (0 : Matrix U V K) :=
  of_op (by rw [norm_zero]; exact Real.exp_nonneg _)
theorem one [DecidableEq U] : Paid 0 (1 : Matrix U U K) :=
  of_op (by rw [Real.exp_zero]; exact opNorm_one_le)
theorem neg (h : Paid a A) : Paid a (-A) := by
  unfold Paid at *
  split_ifs at h ⊢
  · exact h.neg
  · rwa [norm_neg]
private theorem two_le_exp : 2 ≤ exp 1 := by
  simpa [one_add_one_eq_two] using Real.add_one_le_exp 1
theorem add (h : Paid a A) (k : Paid a B) : Paid (a + fee K) (A + B) := by
  unfold Paid fee at *
  split_ifs at h k ⊢
  · rw [add_zero]
    exact fun i j => (IsUltrametricDist.norm_add_le_max (A i j) (B i j)).trans
      (max_le (h i j) (k i j))
  · refine (norm_add_le ..).trans ((add_le_add h k).trans ?_)
    rw [Real.exp_add, ← mul_two]
    exact mul_le_mul_of_nonneg_left two_le_exp (Real.exp_nonneg _)
theorem sub (h : Paid a A) (k : Paid a B) : Paid (a + fee K) (A - B) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg
theorem mul (h : Paid a A) {B : Matrix V W K} (k : Paid b B) : Paid (a + b) (A * B) := by
  unfold Paid at *
  split_ifs at h k ⊢
  · intro i j
    rw [Matrix.mul_apply]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_nonneg _)
      fun _ _ => norm_mul_le_exp (h ..) (k ..)
  · rw [Real.exp_add]
    exact (linfty_opNorm_mul ..).trans (mul_le_mul h k (norm_nonneg _) (Real.exp_nonneg _))
theorem kron (h : Paid a A) {B : Matrix X Y K} (k : Paid b B) :
    Paid (a + b) (A ⊗ₖ B) := by
  unfold Paid at *
  split_ifs at h k ⊢
  · exact fun _ _ => norm_mul_le_exp (h ..) (k ..)
  · rw [Real.exp_add]
    exact (opNorm_kronecker_le ..).trans (mul_le_mul h k (norm_nonneg _) (Real.exp_nonneg _))
theorem kron_one (h : Paid a A) (X : Type) [Fintype X] [DecidableEq X] :
    Paid a (A ⊗ₖ (1 : Matrix X X K)) := by
  simpa only [add_zero] using h.kron (one (U := X))
theorem submatrix (h : Paid a A) (u : X → U) {v : Y → V} (hv : Function.Injective v) :
    Paid a (A.submatrix u v) := by
  unfold Paid at *
  split_ifs at h ⊢
  · exact h.submatrix _ _
  · exact (opNorm_submatrix_le A u hv).trans h
theorem layout {U' : Type} [Fintype U']
    {A : Matrix (U' × U × V) (W × X × Y) K} (h : Paid a A) :
    Paid a (layout A) :=
  h.submatrix _ (Equiv.prodAssoc ..).injective
private theorem blocks_exp (n : ℕ) (a : ℝ) : n * exp a ≤ exp (a + n) := by
  rw [Real.exp_add, mul_comm]
  exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _)) (Real.exp_nonneg _)
theorem blocks {A : Matrix (U × X) (V × Y) K} (h : ∀ i j, Paid a (A.prodBlock i j)) :
    Paid (a + Fintype.card V * fee K) A := by
  unfold Paid fee at *
  split_ifs with hu
  · rw [mul_zero, add_zero]
    simp only [hu, ite_true] at h
    exact fun i j => h i.1 j.1 i.2 j.2
  · rw [mul_one]
    simp only [hu, ite_false] at h
    exact (opNorm_le_card_block (Real.exp_nonneg _) h).trans (blocks_exp ..)
theorem entries (h : MatSmall a A) : Paid (a + Fintype.card V * fee K) A := by
  unfold Paid fee
  split_ifs
  · rwa [mul_zero, add_zero]
  · rw [mul_one]
    exact h.op.trans (blocks_exp ..)
theorem steps {X : ℕ → Type} [∀ i, Fintype (X i)] [DecidableEq (X 0)]
    {A : ∀ i, Matrix (X (i + 1)) (X i) K} {n : ℕ}
    (h : ∀ i < n, Paid a (A i)) :
    Paid (a * n) (msteps A n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, mul_zero, L.msteps]
    exact one
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one, add_comm _ a, L.msteps]
    exact (h n (by omega)).mul (ih (fun i hi => h i (by omega)))
theorem conv (p q : ℕ) {F : Matrix Y X (PowerSeries K)}
    (h : ∀ i < p, Paid a (F.map (PowerSeries.coeff i))) :
    Paid (a + q * fee K) (conv p q F) := by
  rw [show (q : ℝ) = Fintype.card (Fin q) by rw [Fintype.card_fin]]
  refine blocks (fun i j => ?_)
  by_cases e : j.val ≤ i.val
  · rw [show (L.conv p q F).prodBlock i j = F.map (PowerSeries.coeff (i.val - j.val)) by
      ext; simp [L.conv, e]]
    exact h _ (by omega)
  · rw [show (L.conv p q F).prodBlock i j = 0 by ext; simp [L.conv, e]]
    exact zero
private theorem norm_choose (n k : ℕ) : ‖(n.choose k : K)‖ ≤ exp (n * fee K) := by
  unfold fee
  split
  · rw [mul_zero, Real.exp_zero]
    exact IsUltrametricDist.norm_natCast_le_one ..
  rw [Real.exp_nat_mul]
  have h := Nat.norm_cast_le (α := K) (n.choose k)
  rw [norm_one, mul_one] at h
  exact h.trans <|
    (show (n.choose k : ℝ) ≤ 2 ^ n by exact_mod_cast Nat.choose_le_two_pow ..).trans <|
      pow_le_pow_left₀ (by norm_num) two_le_exp n
theorem shiftMatrix (p q : ℕ) {x : K} (ha : 0 ≤ a) (hx : ‖x‖ ≤ exp a) :
    Paid (q * (2 * fee K + a)) (shiftMatrix p q x) := by
  rw [show (q : ℝ) * (2 * fee K + a) =
      q * fee K + q * a + Fintype.card (Fin q) * fee K by rw [Fintype.card_fin]; ring]
  refine entries (fun i j => norm_mul_le_exp ?_ ?_)
  · exact (norm_choose ..).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr j.isLt.le) fee_nonneg))
  rw [norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) hx _).trans (by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) ha))
theorem trim (p q : ℕ) {x : K} (ha : 0 ≤ a) (hx : ‖x‖ ≤ exp a) :
    Paid ((p + (q : ℝ)) * (2 * fee K + a)) (trim p q x) := by
  rw [add_mul]
  exact (shiftMatrix p p ha (x := -x) (by rwa [norm_neg])).mul (shiftMatrix p q ha hx)
end Paid
namespace Tape
variable {H : ℝ}
theorem shifts_paid (t : Tape K) (m i j : ℕ)
    (h : ∀ k < j, Paid a
      (trim (t.len m k) (t.len m (k + 1)) (t.center i k))) :
    Paid (j * a) (t.shifts m i j) := by
  induction j with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact Paid.one
  | succ j ih =>
    rw [Nat.cast_succ, add_mul, one_mul, shifts]
    exact (ih (fun k hk => h k (by omega))).mul (h _ (by omega))
theorem sandwich_paid [DecidableEq Y] (t : Tape K) (m i : ℕ)
    (F : Matrix Y X (PowerSeries K))
    (h : Paid a (t.shifts m i t.depth))
    (k : ∀ j < t.len m t.depth, Paid b (F.map (PowerSeries.coeff j))) :
    Paid (a + (b + m * fee K)) (t.sandwich m i F) :=
  (h.kron_one Y).mul (Paid.conv _ _ k)
public structure Budget (t : Tape K) (q : ℕ) (H a : ℝ) : Prop where
  min : 1 ≤ H
  depth_le : t.depth ≤ H
  size_le : ∀ j < t.depth, t.size j ≤ H
  nonneg : 0 ≤ a
  centers : ∀ i < q, ∀ j < t.depth, ‖t.center i j‖ ≤ exp a
namespace Budget
variable {t : Tape K} {q : ℕ} (h : t.Budget q H a)
include h
theorem len (m : ℕ) {j : ℕ} (hj : j ≤ t.depth) : t.len m j ≤ H * m := by
  cases j with
  | zero => simpa using mul_le_mul_of_nonneg_right h.min (Nat.cast_nonneg m)
  | succ j =>
    rw [len_succ, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (h.size_le j hj) (Nat.cast_nonneg _)
theorem trim (m : ℕ) {i j : ℕ} (hi : i < q) (hj : j < t.depth) :
    Paid (2 * (H * m) * (2 * fee K + a))
      (trim (t.len m j) (t.len m (j + 1)) (t.center i j)) := by
  refine (Paid.trim _ _ h.nonneg (h.centers i hi j hj)).mono ?_
  rw [two_mul (H * _)]
  exact mul_le_mul_of_nonneg_right
    (add_le_add (h.len _ hj.le) (h.len _ hj))
    (add_nonneg (mul_nonneg (by norm_num) fee_nonneg) h.nonneg)
theorem shifts (m : ℕ) {i j : ℕ} (hi : i < q) (hj : j ≤ t.depth) :
    Paid (2 * H ^ 2 * m * (2 * fee K + a))
      (t.shifts m i j) := by
  refine (t.shifts_paid m i j (fun k hk => h.trim m hi (hk.trans_le hj))).mono ?_
  rw [show 2 * H ^ 2 * m * (2 * fee K + a) =
      H * (2 * (H * m) * (2 * fee K + a)) by ring]
  apply mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hj).trans h.depth_le)
  have hH := zero_le_one.trans h.min
  exact mul_nonneg (by positivity)
    (add_nonneg (mul_nonneg (by norm_num) fee_nonneg) h.nonneg)
theorem sandwich [DecidableEq Y] (m : ℕ) {i : ℕ} (hi : i < q)
    (F : Matrix Y X (PowerSeries K))
    (k : ∀ j < t.len m t.depth, Paid b (F.map (PowerSeries.coeff j))) :
    Paid (2 * H ^ 2 * m * (2 * fee K + a) + (b + m * fee K)) (t.sandwich m i F) :=
  t.sandwich_paid _ _ F (h.shifts m hi le_rfl) k
variable {S M : ℕ → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (M i)]
  [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (M i)]
theorem gate (m : ℕ) (F : Steps S M (PowerSeries K))
    (k : ∀ i < q, ∀ j < t.len m t.depth, Paid b ((F i).map (PowerSeries.coeff j))) :
    Paid ((2 * H ^ 2 * m * (2 * fee K + a) + (b + m * fee K)) * q)
      (t.gate m q F) :=
  Paid.layout (A := t.exec m q (V := fun i => S i × M i) F)
    (Paid.steps (X := fun i => Fin m × S i × M i)
      (fun i hi => h.sandwich m hi (F i) (k i hi)))
theorem finite_gate [IsUltrametricDist K]
    (m : ℕ) (F : Steps S M (PowerSeries K))
    (k : ∀ i < q, ∀ a b' j, ‖PowerSeries.coeff j (F i a b')‖ ≤ exp b) :
    MatSmall ((2 * H ^ 2 * m * a + b) * q) (t.gate m q F) := by
  simpa [fee_free] using
    (h.gate m F (b := b)
      (fun i hi j _ => Paid.ultra.mpr (fun a b => k i hi a b j))).small
end Budget
end Tape
end OAI.NumberTheory.Transcendence.MumfordTate.L
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MumfordTate.L.MatSeries ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.L
open Curves Matrix
open scoped Kronecker Matrix.Norms.Operator Polynomial PowerSeries Topology
open Filter Metric
section
variable {I J S T : Type} {f f' : ℂ → Matrix I J ℂ} {g : ℂ → Matrix J S ℂ}
  {x : ℂ} {r : ℝ}
theorem matSeries_apply (x : ℂ) (f : ℂ → Matrix I J ℂ) (i j) :
    matSeries x f i j = taylorSeries x (fun z => f z i j) := rfl
theorem matSeries_congr (h : f =ᶠ[𝓝 x] f') :
    matSeries x f = matSeries x f' := by
  refine Matrix.ext fun i j => taylorSeries_congr ?_
  filter_upwards [h] with z hz using congrArg (· i j) hz
theorem matSeries_const (x : ℂ) (C : Matrix I J ℂ) :
    matSeries x (fun _ => C) = C.map PowerSeries.C :=
  Matrix.ext fun _ _ => taylorSeries_const ..
@[simp] theorem matSeries_zero (x : ℂ) : matSeries x (fun _ => (0 : Matrix I J ℂ)) = 0 := by
  rw [matSeries_const]; simp
@[simp] theorem matSeries_one [DecidableEq I] (x : ℂ) :
    matSeries x (fun _ => (1 : Matrix I I ℂ)) = 1 := by
  rw [matSeries_const]; simp
theorem matSeries_kronecker_one [DecidableEq S] (x : ℂ) (f : ℂ → Matrix I J ℂ) :
    matSeries x (fun z => f z ⊗ₖ (1 : Matrix S S ℂ)) = matSeries x f ⊗ₖ 1 := by
  refine Matrix.ext fun i j => ?_
  by_cases h : i.2 = j.2 <;>
    simp [matSeries_apply, Matrix.one_apply, h]
@[simp] theorem matSeries_constantCoeff (x : ℂ) (f : ℂ → Matrix I J ℂ) :
    (matSeries x f).map PowerSeries.constantCoeff = f x :=
  Matrix.ext fun _ _ => constantCoeff_taylorSeries ..
theorem matSeries_poly (x : ℂ) (A : Matrix I J ℂ[X]) :
    matSeries x (fun z => A.map (Polynomial.eval z)) = asSeries (move x A) :=
  Matrix.ext fun _ _ => taylorSeries_polynomial ..
theorem matSeries_poly_zero (A : Matrix I J ℂ[X]) :
    matSeries 0 (fun z => A.map (Polynomial.eval z)) = asSeries A := by
  rw [matSeries_poly, move_zero]
variable [Fintype I] [Fintype J] [Fintype S] [Fintype T]
theorem analyticAt_op_poly (x : ℂ) (A : Matrix I J ℂ[X]) :
    AnalyticAt ℂ (fun z => A.map (Polynomial.eval z)) x :=
  analyticAt_op_iff.mpr fun i j => AnalyticOnNhd.eval_polynomial (A i j) _ trivial
theorem matSeries_add (h : AnalyticAt ℂ f x) (h' : AnalyticAt ℂ f' x) :
    matSeries x (fun z => f z + f' z) = matSeries x f + matSeries x f' :=
  Matrix.ext fun i j => taylorSeries_add (h.op_apply i j) (h'.op_apply i j)
theorem matSeries_sub (h : AnalyticAt ℂ f x) (h' : AnalyticAt ℂ f' x) :
    matSeries x (fun z => f z - f' z) = matSeries x f - matSeries x f' :=
  Matrix.ext fun i j => taylorSeries_sub (h.op_apply i j) (h'.op_apply i j)
theorem matSeries_mul (h : AnalyticAt ℂ f x) (k : AnalyticAt ℂ g x) :
    matSeries x (fun z => f z * g z) = matSeries x f * matSeries x g := by
  refine Matrix.ext fun i j => ?_
  simp only [matSeries_apply, Matrix.mul_apply]
  rw [taylorSeries_fun_sum (f := fun a z => f z i a * g z a j)
    (fun a _ => (h.op_apply i a).mul (k.op_apply a j))]
  exact Finset.sum_congr rfl fun a _ => taylorSeries_mul (h.op_apply i a) (k.op_apply a j)
theorem _root_.AnalyticAt.op_kron {k : ℂ → Matrix S T ℂ}
    (h : AnalyticAt ℂ f x) (h' : AnalyticAt ℂ k x) :
    AnalyticAt ℂ (fun z => f z ⊗ₖ k z) x :=
  analyticAt_op_iff.mpr fun i j => (h.op_apply i.1 j.1).mul (h'.op_apply i.2 j.2)
theorem _root_.Matrix.hasSum_iff_entry {I J R α : Type*} [AddCommMonoid R]
    [TopologicalSpace R] {f : α → Matrix I J R} {A : Matrix I J R} {L : SummationFilter α} :
    HasSum f A L ↔ ∀ i j, HasSum (fun n => f n i j) (A i j) L := by
  unfold HasSum
  change Tendsto (fun s i j => (∑ n ∈ s, f n) i j) _ (𝓝 (fun i j => A i j)) ↔ _
  simp only [Matrix.sum_apply]
  exact tendsto_pi_nhds.trans (forall_congr' fun _ => tendsto_pi_nhds)
theorem matSeries_coeff (h : AnalyticAt ℂ f x) (n : ℕ) :
    (matSeries x f).map (PowerSeries.coeff n) = tcoeff f x n := by
  obtain ⟨r, hr, hb⟩ := eventually_nhds_iff_ball.mp h.eventually_analyticAt
  have hd : DifferentiableOn ℂ f (ball x r) := AnalyticOnNhd.differentiableOn hb
  refine Matrix.ext fun i j => coeff_taylorSeries_of_eventually_hasSum
    (a := fun n => tcoeff f x n i j) ?_ n
  filter_upwards [ball_mem_nhds x hr] with z hz
  refine (Matrix.hasSum_iff_entry.mp
    (Complex.hasSum_taylorSeries_on_ball hd hz) i j).congr_fun ?_
  intro k
  simp only [tcoeff, Matrix.smul_apply, smul_eq_mul]
  ring
theorem hasSum_matSeries (hf : DifferentiableOn ℂ f (ball x r)) {z} (hz : z ∈ ball x r) :
    HasSum (fun n => (z-x)^n • (matSeries x f).map (PowerSeries.coeff n)) (f z) := by
  have ha := hf.analyticAt (ball_mem_nhds x (pos_of_mem_ball hz))
  refine (Complex.hasSum_taylorSeries_on_ball hf hz).congr_fun ?_
  intro n
  rw [matSeries_coeff ha, tcoeff, smul_comm]
theorem norm_matSeries_coeff_le (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall x r)) {C : ℝ}
    (hb : ∀ z ∈ sphere x r, ‖f z‖ ≤ C) (n : ℕ) :
    ‖(matSeries x f).map (PowerSeries.coeff n)‖ ≤ C / r ^ n := by
  rw [matSeries_coeff (hf x (mem_closedBall_self hr.le))]
  exact norm_tcoeff_le hr (hf.differentiableOn.diffContOnCl_ball Set.Subset.rfl) hb n
open Real
theorem paid_matSeries_coeff {a b : ℝ} (hr : exp (-a) ≤ r)
    (hf : AnalyticOnNhd ℂ f (closedBall x r))
    (hb : ∀ z ∈ sphere x r, ‖f z‖ ≤ exp b) (n : ℕ) :
    Paid (b + n * a) ((matSeries x f).map (PowerSeries.coeff n)) := by
  refine Paid.of_op ((norm_matSeries_coeff_le ((exp_pos _).trans_le hr) hf hb n).trans ?_)
  rw [exp_add, ← div_inv_eq_mul, ← exp_neg, ← mul_neg, exp_nat_mul]
  exact div_le_div_of_nonneg_left (exp_pos _).le (by positivity)
    (pow_le_pow_left₀ (exp_pos _).le hr n)
theorem paid_conv_matSeries (p q : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hr : exp (-a) ≤ r)
    (hf : AnalyticOnNhd ℂ f (closedBall x r))
    (hb : ∀ z ∈ sphere x r, ‖f z‖ ≤ exp b) :
    Paid (b + p * a + q) (conv p q (matSeries x f)) := by
  refine (Paid.conv (a := b + p * a) p q (fun i hi => (paid_matSeries_coeff hr hf hb i).mono
      (by gcongr))).mono ?_
  exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) fee_le)
public abbrev germJet (m : ℕ) (x : ℂ) (f : ℂ → Matrix I J ℂ) :=
  conv m m (matSeries x f)
variable (m : ℕ)
section
omit [Fintype I] [Fintype J]
theorem germJet_congr (h : f =ᶠ[𝓝 x] f') :
    germJet m x f = germJet m x f' := by rw [germJet, matSeries_congr h]
theorem germJet_const (x : ℂ) (A : Matrix I J ℂ) :
    germJet m x (fun _ => A) = 1 ⊗ₖ A := by rw [germJet, matSeries_const, conv_map_C]
@[simp] theorem germJet_one [DecidableEq I] (x : ℂ) :
    germJet m x (fun _ => (1 : Matrix I I ℂ)) = 1 := by
  rw [germJet_const, one_kronecker_one]
omit [Fintype S] in
theorem layout_germJet_kron_one [DecidableEq S] (x : ℂ) (f : ℂ → Matrix I J ℂ) :
    layout (germJet m x (fun z => f z ⊗ₖ (1 : Matrix S S ℂ))) =
      germJet m x f ⊗ₖ 1 := by rw [germJet, matSeries_kronecker_one, layout_conv_tensor_one]
end
theorem germJet_mul (h : AnalyticAt ℂ f x) (k : AnalyticAt ℂ g x) :
    germJet m x (fun z => f z * g z) = germJet m x f * germJet m x g := by
  unfold germJet
  rw [matSeries_mul h k, conv_mul_conv le_rfl]
variable [DecidableEq I]
theorem _root_.AnalyticAt.op_unit_inv {u : ℂ → GL I ℂ}
    (h : AnalyticAt ℂ (fun z => (u z).val) x) :
    AnalyticAt ℂ (fun z => (u z)⁻¹.val) x := by
  simp only [GeneralLinearGroup.coe_inv]
  exact h.op_inv (u x).isUnit
theorem germJet_mul_inv {u : ℂ → GL I ℂ} (h : AnalyticAt ℂ (fun z => (u z).val) x) :
    germJet m x (fun z => (u z).val) * germJet m x (fun z => (u z)⁻¹.val) = 1 := by
  rw [← germJet_mul m h h.op_unit_inv]
  simp only [Units.mul_inv, germJet_one]
variable {B : Base} {u v : B.plane → GL I ℂ}
public abbrev localMat (u : B.plane → GL I ℂ) (z : ℂ) :=
  (u (toU B.poles z)).val
theorem intoJet_mul_fromJet_aux (u v : B.plane → GL I ℂ) :
    intoJet m u * fromJet m v =
      germJet m B.a (localMat u) * germJet m B.a (localMat v⁻¹) := by
  rw [intoJet, fromJet, Matrix.mul_assoc, ← Matrix.mul_assoc (_ ⊗ₖ _),
    ← mul_kronecker_mul, shiftMatrix_mul_neg, Matrix.one_mul, one_kronecker_one, Matrix.one_mul]
  rfl
theorem intoJet_mul_fromJet_self (h : AnalyticAt ℂ (localMat u) B.a) :
    intoJet m u * fromJet m u = 1 :=
  (intoJet_mul_fromJet_aux m u u).trans (germJet_mul_inv m
    (u := fun z => u (toU _ z)) h)
theorem fromJet_mul_intoJet_self (h : AnalyticAt ℂ (localMat u) B.a) :
    fromJet m u * intoJet m u = 1 :=
  _root_.mul_eq_one_comm.mp (intoJet_mul_fromJet_self m h)
theorem _root_.AnalyticAt.localMat_inv (h : AnalyticAt ℂ (localMat u) x) :
    AnalyticAt ℂ (localMat u⁻¹) x :=
  AnalyticAt.op_unit_inv (u := fun z => u (toU _ z)) h
theorem intoJet_mul_fromJet (h : AnalyticAt ℂ (localMat u) B.a)
    (k : AnalyticAt ℂ (localMat v) B.a) :
    intoJet m u * fromJet m v = germJet m B.a (localMat (u * v⁻¹)) :=
  (intoJet_mul_fromJet_aux m u v).trans (germJet_mul m h k.localMat_inv).symm
theorem intoJet_one :
    intoJet m (1 : B.plane → GL I ℂ) = shiftMatrix m m (B.a:ℂ) ⊗ₖ 1 := by
  unfold intoJet
  change germJet m B.a (fun _ => 1) * _ = _
  rw [germJet_one, Matrix.one_mul]
theorem fromJet_one :
    fromJet m (1 : B.plane → GL I ℂ) = shiftMatrix m m (-(B.a:ℂ)) ⊗ₖ 1 := by
  unfold fromJet
  change _ * germJet m B.a (fun _ => 1) = _
  rw [germJet_one, Matrix.mul_one]
end
variable {K X X' X'' Y Y' Y'' U V : Type}
  [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Fintype U] [Fintype V]
  [DecidableEq U] [DecidableEq V]
theorem warped_id [Semiring K] [DecidableEq X] [DecidableEq Y]
    (A : Matrix (Y × V) (X × U) K) :
    warped 1 A 1 = A := by
  rw [warped, one_kronecker_one, one_kronecker_one, Matrix.one_mul, Matrix.mul_one]
theorem warped_warped [CommSemiring K] (D : Matrix Y'' Y' K) (C : Matrix Y' Y K)
    (A : Matrix (Y × V) (X × U) K) (E : Matrix X X' K) (F : Matrix X' X'' K) :
    warped D (warped C A E) F = warped (D * C) A (E * F) := by
  unfold warped
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
theorem Paid.warped [NormedField K] {a b c : ℝ} {C : Matrix Y' Y K}
    {A : Matrix (Y × V) (X × U) K} {E : Matrix X X' K}
    (ha : Paid a C) (hb : Paid b A) (hc : Paid c E) :
    Paid (a + b + c) (warped C A E) :=
  ((ha.kron_one V).mul hb).mul (hc.kron_one U)
theorem warped_mul [CommSemiring K] {Z W : Type} [Fintype Z] [Fintype W]
    [DecidableEq X] [DecidableEq W]
    (C : Matrix Y'' Y K) (A : Matrix (Y × V) (X × U) K)
    {E : Matrix X X' K} {F : Matrix X' X K} (h : E * F = 1)
    (B : Matrix (X × U) (Z × W) K) (G : Matrix Z X'' K) :
    warped C A E * warped F B G = warped C (A * B) G := by
  unfold warped
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (E ⊗ₖ _), ← Matrix.mul_assoc (E ⊗ₖ _),
    ← mul_kronecker_mul, h, Matrix.one_mul, one_kronecker_one, Matrix.one_mul]
  simp only [Matrix.mul_assoc]
variable {B : Base} {S M : ℕ → Type}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
namespace Tape
variable (t : Tape ℂ) (m q : ℕ) (H : Meters B S) (F : Steps S M (PowerSeries ℂ))
theorem gate_eq_warped_view
    (h : AnalyticAt ℂ (localMat (H 0)) B.a)
    (k : AnalyticAt ℂ (localMat (H q)) B.a) :
    t.gate m q F =
      warped (fromJet m (H q)) (t.view m q H F) (intoJet m (H 0)) := by
  rw [view, warped_warped, fromJet_mul_intoJet_self m h, fromJet_mul_intoJet_self m k,
    warped_id]
theorem view_eq_warped (H' : Meters B S)
    (h : AnalyticAt ℂ (localMat (H 0)) B.a)
    (k : AnalyticAt ℂ (localMat (H q)) B.a)
    (h' : AnalyticAt ℂ (localMat (H' 0)) B.a)
    (k' : AnalyticAt ℂ (localMat (H' q)) B.a) :
    t.view m q H F =
      warped (germJet m B.a (localMat (H q * (H' q)⁻¹))) (t.view m q H' F)
        (germJet m B.a (localMat (H' 0 * (H 0)⁻¹))) := by
  rw [view, gate_eq_warped_view t m q H' F h' k', warped_warped,
    intoJet_mul_fromJet m k k', intoJet_mul_fromJet m h' h]
theorem view_zero (h : AnalyticAt ℂ (localMat (H 0)) B.a) : t.view m 0 H F = 1 := by
  rw [view, warped, gate_zero, Matrix.mul_one, ← mul_kronecker_mul,
    intoJet_mul_fromJet_self m h, Matrix.one_mul, one_kronecker_one]
theorem view_succ (h : AnalyticAt ℂ (localMat (H q)) B.a) :
    t.view m (q+1) H F =
      warped (intoJet m (H (q+1))) (layout (t.sandwich m q (F q))) (fromJet m (H q))
        * t.view m q H F := by
  rw [view, gate_succ, view, warped_mul _ _ (fromJet_mul_intoJet_self m h)]
end Tape
end OAI.NumberTheory.Transcendence.MumfordTate.L
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.BlockHull ===
section
section
namespace OAI.NumberTheory.Transcendence
open Real (exp log)
open Matrix
open scoped Matrix.Norms.Operator Kronecker
variable {m n k X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
public def BlockHull (S : Set (Matrix X Y ℂ)) (h p : ℝ)
    (A : Matrix (m × X) (n × Y) ℂ) : Prop :=
  ∀ i j, HullApprox S h p (A.prodBlock i j)
namespace BlockHull
variable {S : Set (Matrix X Y ℂ)} {A : Matrix (m × X) (n × Y) ℂ}
  {h p : ℝ}
theorem mono (ha : BlockHull S h p A) {g q : ℝ}
    (hg : h ≤ g) (hq : q ≤ p) : BlockHull S g q A :=
  fun i j => (ha i j).mono hg hq
theorem weaken (ha : BlockHull S h p A) {g : ℝ}
    (hg : h ≤ g) : BlockHull S g p A :=
  ha.mono hg le_rfl
theorem widen (ha : BlockHull S h p A) {S' : Set (Matrix X Y ℂ)}
    (hle : S ⊆ S') : BlockHull S' h p A :=
  fun i j => (ha i j).widen hle
theorem zero : BlockHull S h p (0 : Matrix (m × X) (n × Y) ℂ) :=
  fun _ _ => HullApprox.zero
theorem kron_of_small {a : Matrix m n ℂ} {b : Matrix X Y ℂ} {g : ℝ}
    (ha : MatrixApprox.MatSmall h a)
    (hb : HullApprox S g p b) :
    BlockHull S (h + g) p (a ⊗ₖ b) := by
  intro i j
  rw [prodBlock_kronecker]
  exact hb.smul (ha i j)
theorem kron [Fintype m] [Fintype n] {a : Matrix m n ℂ}
    {b : Matrix X Y ℂ} {g : ℝ}
    (ha : ‖a‖ ≤ exp h)
    (hb : HullApprox S g p b) :
    BlockHull S (h + g) p (a ⊗ₖ b) :=
  kron_of_small (.of_op ha) hb
theorem one [DecidableEq m] [DecidableEq X] {S : Set (Matrix X X ℂ)}
    (hS : 1 ∈ S) : BlockHull S 0 p (1 : Matrix (m × X) (m × X) ℂ) := by
  intro i j
  rw [prodBlock_one]
  split
  · exact .of_mem hS le_rfl (by rw [Real.exp_zero]; exact opNorm_one_le)
  · exact .zero
variable [Fintype n]
theorem mul (ha : BlockHull S h p A) {T : Set (Matrix Y Z ℂ)}
    {U : Set (Matrix X Z ℂ)} {B : Matrix (n × Y) (k × Z) ℂ} {g : ℝ}
    (hb : BlockHull T g p B)
    (hle : ∀ a ∈ S, ∀ b ∈ T, a * b ∈ U) :
    BlockHull U (h + g + 1 + log (Fintype.card n)) p (A * B) := by
  intro i j
  rw [prodBlock_mul, ← Finset.card_univ]
  apply HullApprox.sum
  intro t _
  exact (ha i t).map₂ (hb t j) (mulLinearMap ℂ) linfty_opNorm_mul hle
theorem right [DecidableEq Y] (ha : BlockHull S h p A)
    {b : Matrix n k ℂ} {g : ℝ} (hb : MatrixApprox.MatSmall g b) :
    BlockHull S (g + h + log (Fintype.card n)) p (A * (b ⊗ₖ (1 : Matrix Y Y ℂ))) := by
  intro i j
  rw [prodBlock_mul, ← Finset.card_univ]
  apply HullApprox.sum
  intro t _
  rw [prodBlock_kronecker, Matrix.mul_smul, Matrix.mul_one]
  exact (ha i t).smul (hb t j)
omit [Fintype n] in
theorem left [DecidableEq X] [Fintype m] [Fintype k]
    (ha : BlockHull S h p A)
    {b : Matrix k m ℂ} {g : ℝ} (hb : ‖b‖ ≤ exp g) :
    BlockHull S (g + h) p ((b ⊗ₖ (1 : Matrix X X ℂ)) * A) := by
  intro i j
  rw [prodBlock_mul]
  simp only [prodBlock_kronecker, Matrix.smul_mul, Matrix.one_mul]
  refine HullApprox.sum_smul (fun t _ => ha t j) ?_
  rw [Real.exp_add, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right ((b.row_le_opNorm i).trans hb) (Real.exp_nonneg _)
variable [Fintype m]
private theorem bound
    (hb : ∀ i j, ‖A.prodBlock i j‖ ≤ exp h) :
    ‖A‖ ≤ exp (h + log (Fintype.card n)) := by
  rw [Real.exp_add, mul_comm]
  exact (opNorm_le_card_block (Real.exp_nonneg _) hb).trans
    (mul_le_mul_of_nonneg_right (Real.le_exp_log _) (Real.exp_nonneg _))
theorem norm_le (ha : BlockHull S h p A) :
    ‖A‖ ≤ exp (h + log (Fintype.card n)) :=
  bound fun i j => (ha i j).1
theorem approx (ha : BlockHull S h p A) :
    ∃ B : Matrix (m × X) (n × Y) ℂ,
      (∀ i j, InHull S (exp h) (B.prodBlock i j)) ∧
      ‖B‖ ≤ exp (h + log (Fintype.card n)) ∧
      ‖A - B‖ ≤ exp (h + log (Fintype.card n) - p) := by
  choose b hb hn he using fun i j => (ha i j).2
  refine ⟨comp m n X Y ℂ (Matrix.of b), hb, bound hn, ?_⟩
  rw [add_sub_right_comm]
  exact bound he
theorem extract {ι : Type*} [Fintype ι]
    (ha : BlockHull S h p A) (v : ι → Matrix X Y ℂ)
    (hv : S ⊆ Set.range v) :
    ∃ c : ι → Matrix m n ℂ,
      (∀ a, MatrixApprox.MatSmall h (c a)) ∧
      ‖∑ a, c a ⊗ₖ v a‖ ≤ exp (h + log (Fintype.card n)) ∧
      ‖A - ∑ a, c a ⊗ₖ v a‖ ≤ exp (h + log (Fintype.card n) - p) := by
  obtain ⟨B, hb, hB⟩ := ha.approx
  choose d hd he using fun i j => (hb i j).coefficients v hv
  let c (a) := Matrix.of (fun i j => d i j a)
  have eqn : ∑ a, c a ⊗ₖ v a = B := by
    refine prodBlock_ext fun i j => ?_
    simp only [prodBlock_sum, prodBlock_kronecker]
    exact he i j
  exact ⟨c, fun a i j => (Finset.single_le_sum
    (fun k _ => norm_nonneg (d i j k)) (Finset.mem_univ a)).trans (hd i j), eqn.symm ▸ hB⟩
end BlockHull
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.HullCauchy ===
section
section
namespace OAI.NumberTheory.Transcendence
open Real (exp)
open Metric MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] {r : ℝ} {z : ℂ} {f : ℂ → E}
theorem circleAverage_mem_closure [NormedSpace ℝ E] [CompleteSpace E]
    {s : Set E} (hs : Convex ℝ s) (hr : 0 ≤ r)
    (hf : ContinuousOn f (sphere z r)) (hm : ∀ w ∈ sphere z r, f w ∈ s) :
    Real.circleAverage f z r ∈ closure s := by
  rw [Real.circleAverage_eq_intervalAverage]
  apply hs.set_average_mem_closure
  · rw [Set.uIoc_of_le Real.two_pi_pos.le, Real.volume_Ioc, sub_zero]
    exact (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  · rw [Set.uIoc_of_le Real.two_pi_pos.le, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  · exact .of_forall fun θ => hm _ (circleMap_mem_sphere _ hr θ)
  · rw [Set.uIoc_of_le Real.two_pi_pos.le]
    exact (hf.circleIntegrable hr).1
variable [NormedSpace ℂ E]
  {S : Set E} {h p : ℝ}
theorem HullApprox.of_mem_closure {x : E}
    (hx : x ∈ closure {z | HullApprox S h p z}) {h' : ℝ} (hh : h < h') :
    HullApprox S h' p x := by
  have hb := Real.exp_lt_exp.mpr hh
  have he := Real.exp_lt_exp.mpr (sub_lt_sub_right hh p)
  obtain ⟨z, ⟨hz, y, hy, hy', herr⟩, hdist⟩ := Metric.mem_closure_iff.mp hx _
    (lt_min (sub_pos.mpr hb) (sub_pos.mpr he))
  rw [dist_eq_norm, lt_min_iff, lt_sub_iff_add_lt, lt_sub_iff_add_lt] at hdist
  exact ⟨by
    rw [← sub_add_cancel x z]
    exact (norm_add_le ..).trans ((add_le_add le_rfl hz).trans hdist.1.le),
    y, hy.mono hb.le, hy'.trans hb.le, by
      rw [← sub_add_sub_cancel x z y]
      exact (norm_add_le ..).trans ((add_le_add le_rfl herr).trans hdist.2.le)⟩
variable [CompleteSpace E]
theorem iteratedDeriv_coeff_eq_circleAverage (hr : 0 < r) (n : ℕ)
    (hf : DiffContOnCl ℂ f (ball z r)) :
    (n.factorial : ℂ)⁻¹ • iteratedDeriv n f z =
      Real.circleAverage (fun w => ((w-z)^n)⁻¹ • f w) z r := by
  rw [Real.circleAverage_eq_circleIntegral hr.ne']
  have hh := hf.circleIntegral_one_div_sub_center_pow_smul hr n
  simp only [one_div, pow_succ, mul_inv_rev] at hh
  simp only [smul_smul]
  rw [hh, smul_smul, div_eq_mul_inv, inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero]
theorem hullApprox_iteratedDeriv (n : ℕ) {k : ℝ} (hr : exp (-k) ≤ r)
    (hf : DiffContOnCl ℂ f (ball z r))
    (hb : ∀ w ∈ sphere z r, HullApprox S h p (f w)) :
    HullApprox S (n * k + h + 1) p ((n.factorial : ℂ)⁻¹ • iteratedDeriv n f z) := by
  have hr' := (Real.exp_pos _).trans_le hr
  have hw {w} (h : w ∈ sphere z r) : ‖w - z‖ = r := by
    rw [← dist_eq_norm]; exact h
  rw [iteratedDeriv_coeff_eq_circleAverage hr' _ hf]
  refine HullApprox.of_mem_closure ?_ (lt_add_of_pos_right _ zero_lt_one)
  refine circleAverage_mem_closure (HullApprox.convex S _ _) hr'.le ?_ ?_
  · exact ContinuousOn.smul
      (((continuousOn_id.sub continuousOn_const).pow n).inv₀ fun _ h =>
        pow_ne_zero _ (norm_pos_iff.mp (hr'.trans_eq (hw h).symm)))
      (hf.continuousOn_ball.mono sphere_subset_closedBall)
  · intro w hm
    refine (hb w hm).smul ?_
    rw [norm_inv, norm_pow, hw hm, ← inv_pow, Real.exp_nat_mul]
    refine pow_le_pow_left₀ (inv_nonneg.mpr hr'.le) ?_ n
    simpa only [Real.exp_neg, inv_inv] using inv_anti₀ (Real.exp_pos _) hr
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Continuation.Matrix ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Continuation
open Kernel Matrix Metric Filter
open Real (exp)
open scoped Matrix.Norms.Operator Topology Kronecker
open MumfordTate.L
variable {Y X : Type} {n m : ℕ} {k h p : ℝ} {z : ℂ}
variable [Fintype X] [Fintype Y]
theorem translateMat_taylor (a z : ℂ) (i : Fin n) (j : Fin m) :
    translateMat n m (z-a) i j =
      PowerSeries.coeff i.val (taylorSeries z (fun w => (w-a)^j.val)) := by
  have hid : AnalyticAt ℂ (fun w => w) z := analyticAt_id
  have hc : AnalyticAt ℂ (fun _ => a) z := analyticAt_const
  rw [taylorSeries_fun_pow (hid.fun_sub hc), taylorSeries_fun_sub hid hc,
    taylorSeries_const, translateMat, of_apply, Polynomial.taylor_pow,
    Polynomial.taylor_X, ← Polynomial.coeff_coe]
  simp [add_sub_assoc]
variable {f : ℂ → Matrix Y X ℂ} {S : Set (Matrix Y X ℂ)}
theorem blockHull_conv {r : ℝ}
    (hk : 0 ≤ k) (hr : exp (-k) ≤ r)
    (hf : AnalyticOnNhd ℂ f (closedBall z r))
    (hb : ∀ w ∈ sphere z r, HullApprox S h p (f w)) (m n : ℕ) :
    BlockHull S (m * k + h + 1) p (conv m n (matSeries z f)) := by
  have ha := hf z (mem_closedBall_self ((Real.exp_nonneg _).trans hr))
  intro i j
  by_cases hl : j.val ≤ i.val
  · have eqn : (conv m n (matSeries z f)).prodBlock i j =
        (matSeries z f).map (PowerSeries.coeff (i.val - j.val)) := by
      ext; simp [conv, hl]
    rw [eqn, matSeries_coeff ha, tcoeff]
    exact (hullApprox_iteratedDeriv _ hr
      (hf.differentiableOn.diffContOnCl_ball Set.Subset.rfl) hb).weaken
        (by gcongr; omega)
  · have eqn : (conv m n (matSeries z f)).prodBlock i j = 0 := by
      ext; simp [conv, hl]
    rw [eqn]
    exact .zero
variable [DecidableEq X]
theorem germJet_translate_block (hf : AnalyticAt ℂ f z) (a : ℂ)
    (i : Fin n) (j : Fin m) :
    (germJet n z f *
        (translateMat n m (z-a) ⊗ₖ (1 : Matrix X X ℂ))).prodBlock i j =
      tcoeff (fun w => (w-a)^j.val • f w) z i := by
  have hu : AnalyticAt ℂ (fun w => (w-a)^j.val) z :=
    (analyticAt_id.fun_sub analyticAt_const).fun_pow _
  rw [← matSeries_coeff (hu.fun_smul hf), prodBlock_mul]
  simp only [prodBlock_kronecker, Matrix.mul_smul, Matrix.mul_one]
  ext l x
  simp only [Matrix.sum_apply, Matrix.smul_apply, prodBlock_apply, germJet, conv,
    of_apply, translateMat_taylor, smul_eq_mul, map_apply, matSeries_apply]
  rw [taylorSeries_fun_mul hu (hf.op_apply l x), mul_comm,
    ← coeff_mul_range i n _ _ (by intros; omega)]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
theorem OnDisk.analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} (hf : OnDisk k h z f) : AnalyticAt ℂ f z :=
  hf.diff.differentiableOn.analyticAt (ball_mem_nhds _ (Real.exp_pos _))
variable [DecidableEq Y] {t : ℕ}
theorem Trail.matrix {z : ℕ → ℂ} {f : ℕ → ℂ → Matrix Y X ℂ}
    (hf : Trail k h t z f) (hk : 1 ≤ k) (a : ℂ)
    (ha : ∀ i ≤ t, ‖z i - a‖ ≤ exp k) (m : ℕ) :
    Paid (h - 90*k*m)
      ((tau m t z ⊗ₖ (1 : Matrix Y Y ℂ)) * germJet (len m t) (z 0) (f 0) *
          (translateMat (len m t) m (z 0 - a) ⊗ₖ (1 : Matrix X X ℂ)) -
        germJet m (z t) (f t) * (translateMat m m (z t - a) ⊗ₖ (1 : Matrix X X ℂ))) := by
  have hk0 := zero_le_one.trans hk
  rw [Matrix.mul_assoc]
  refine (Paid.blocks (a := h - 91*k*m) ?_).mono ?_
  · intro i j
    rw [prodBlock_sub, prodBlock_mul]
    simp only [prodBlock_kronecker, Matrix.smul_mul, Matrix.one_mul,
      germJet_translate_block (hf.disk 0 (Nat.zero_le _)).analytic,
      germJet_translate_block (hf.disk _ le_rfl).analytic]
    refine Paid.of_op ?_
    rw [norm_sub_rev]
    refine ((hf.monomial hk a ha j).acc hk m i).trans ?_
    have hj : (j.val : ℝ) ≤ m := by exact_mod_cast j.isLt.le
    rw [Real.exp_le_exp]
    nlinarith
  · rw [Fintype.card_fin]
    nlinarith [fee_le (K := ℂ)]
theorem paid_tau {K : Type} [NormedField K] (m t : ℕ) (z : ℕ → K)
    (hh : 0 ≤ h) (hz : ∀ i < t, ‖z (i+1) - z i‖ ≤ exp h) :
    Paid ((5 + 2*h) * len m t) (tau m t z) := by
  refine (Paid.entries (tau_small m t z hh hz)).mono ?_
  rw [Fintype.card_fin]
  nlinarith [fee_le (K := K)]
theorem paid_translate {K : Type} [NormedField K] (m n : ℕ)
    {a : K} (hh : 0 ≤ h) (ha : ‖a‖ ≤ exp h) :
    Paid ((2 + h) * n) (translateMat m n a) := by
  refine (Paid.entries (translateMat_small m n hh ha)).mono ?_
  rw [Fintype.card_fin]
  nlinarith [fee_le (K := K)]
end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MumfordTate.L.TapeRank ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Matrix
open scoped Kronecker Polynomial PowerSeries
namespace MatrixApprox.LowRank
variable {K S T U X Y Z : Type*} [Field K] {a b : ℝ}
section
variable [Fintype T] {A B C : Matrix S T K}
theorem sub_symm (h : LowRank a (A - B)) : LowRank a (B - A) := by
  simpa using h.neg
theorem sub_trans (h : LowRank a (A - B)) (k : LowRank b (B - C)) :
    LowRank (a + b) (A - C) := by simpa only [sub_add_sub_cancel] using h.add k
theorem sub_right [Fintype U] (h : LowRank a (A - B)) (C : Matrix T U K) :
    LowRank a (A * C - B * C) := by rw [← Matrix.sub_mul]; exact h.mul_right C
theorem sub_left [Fintype S] (h : LowRank a (A - B)) (C : Matrix X S K) :
    LowRank a (C * A - C * B) := by rw [← Matrix.mul_sub]; exact h.mul_left C
end
theorem squares [Fintype T] [Fintype U] [Fintype X] [Fintype Y] [Fintype Z]
    {A : Matrix S T K} {B : Matrix T U K}
    {A' : Matrix X Y K} {B' : Matrix Y Z K}
    {P : Matrix S X K} {Q : Matrix T Y K} {R : Matrix U Z K}
    (h : LowRank a (A * Q - P * A')) (k : LowRank b (B * R - Q * B')) :
    LowRank (a + b) ((A * B) * R - P * (A' * B')) := by
  rw [add_comm a, Matrix.mul_assoc]
  refine (k.sub_left A).sub_trans ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact h.sub_right B'
variable [Fintype T] {n d : ℕ}
theorem high_cols {A : Matrix S (Fin n × T) K}
    (h : ∀ i j, j.1.val + d < n → A i j = 0) :
    LowRank (d * Fintype.card T) A := by
  let P := fun j : Fin n × T => ¬(j.1.val + d < n)
  refine (of_cols P (fun i j hj => h i j (not_not.mp hj))).mono ?_
  let f : {j // P j} → Fin d × T := fun j => (⟨j.val.1.rev.val, by
    have := j.property
    dsimp only [P] at this
    rw [Fin.val_rev]
    omega⟩, j.val.2)
  have hf : Function.Injective f := fun _ _ e => Subtype.ext (Prod.ext
    (Fin.rev_injective (Fin.ext (congrArg (fun x => x.1.val) e))) (by have := congrArg Prod.snd e; exact this))
  have := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Fintype.card_fin] at this
  exact_mod_cast this
theorem high_rows [Fintype S] {A : Matrix (Fin n × T) S K}
    (h : ∀ i j, i.1.val + d < n → A i j = 0) :
    LowRank (d * Fintype.card T) A :=
  (high_cols (A := Aᵀ) (fun i j => h j i)).transpose
end MatrixApprox.LowRank
namespace MumfordTate.L
open MatrixApprox
theorem translateMat_eq_shiftMatrix {K : Type} [CommSemiring K] (m n : ℕ) (x : K) :
    translateMat m n x = shiftMatrix m n x :=
  Matrix.ext fun _ _ => translateMat_apply ..
variable {K I J S T : Type} [Field K] [Fintype J] {d : ℕ}
open Polynomial in
theorem lowRank_testPoly {n : ℕ} (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) {M N : Matrix S (Fin n × J) K}
    (h : ∀ U : Matrix J Unit K[X], (∀ i j, (U i j).degree < n) →
      (∀ i j, ((A * U) i j).degree < n) →
      M * packPoly n U = N * packPoly n U) :
    LowRank (d * Fintype.card J) (M - N) := by
  classical
  refine LowRank.high_cols fun i j hj => ?_
  let U : Matrix J Unit K[X] := of fun k _ => if k = j.2 then X^j.1.val else 0
  have col (L : Matrix S (Fin n × J) K) : (L * packPoly n U) i () = L i j := by
    have hw (k : Fin n × J) : packPoly n U k () = if k = j then 1 else 0 := by
      by_cases e : k.2 = j.2 <;>
        simp [packPoly_apply, U, e, Prod.ext_iff, coeff_X_pow, Fin.ext_iff]
    simp [Matrix.mul_apply, hw]
  rw [Matrix.sub_apply, ← col M, ← col N, sub_eq_zero, h U]
  · intro k t
    simp only [U, of_apply]
    split
    · rw [degree_X_pow]; exact Nat.cast_lt.mpr j.1.isLt
    · simp
  intro k t
  simp only [Matrix.mul_apply, U, of_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  refine degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (natDegree_mul_le.trans_lt ?_))
  rw [natDegree_X_pow, add_comm]
  exact (Nat.add_le_add_left (ha k _) _).trans_lt hj
variable [Fintype I]
theorem lowRank_conv_poly (m n : ℕ) (B : Matrix S I K⟦X⟧) (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) :
    LowRank (d * Fintype.card J)
      (conv m n B * conv n n (asSeries A) - conv m n (B * asSeries A)) := by
  refine lowRank_testPoly A ha fun U hu hau => ?_
  rw [Matrix.mul_assoc, conv_mul_packPoly _ _ hu, conv_mul_packPoly _ _ hu,
    Matrix.mul_assoc, ← asSeries_mul]
  exact conv_mul_packPoly B _ hau
variable [DecidableEq I] [DecidableEq J]
theorem lowRank_shift_poly (m n : ℕ) (x : K) (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) :
    LowRank (d * Fintype.card J)
      ((shiftMatrix m n x ⊗ₖ (1 : Matrix I I K)) * conv n n (asSeries A) -
        conv m m (asSeries (move x A)) * (shiftMatrix m n x ⊗ₖ (1 : Matrix J J K))) := by
  refine lowRank_testPoly A ha fun U hu hau => ?_
  rw [Matrix.mul_assoc, Matrix.mul_assoc, conv_mul_packPoly _ _ hu, ← asSeries_mul,
    ← packPoly, shiftMatrix_mul_packPoly _ _ _ hau, shiftMatrix_mul_packPoly _ _ _ hu,
    move_mul, packPoly, packPoly, asSeries_mul, conv_mul_pack le_rfl]
theorem lowRank_shift_poly' (m n : ℕ) (x y : K) (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) :
    LowRank (d * Fintype.card J)
      ((shiftMatrix m n (y - x) ⊗ₖ (1 : Matrix I I K)) * conv n n (asSeries (move x A)) -
        conv m m (asSeries (move y A)) * (shiftMatrix m n (y - x) ⊗ₖ (1 : Matrix J J K))) := by
  simpa only [move_move, sub_add_cancel] using lowRank_shift_poly (d := d) m n (y - x)
    (move x A) (fun i j => by rw [move_apply, Polynomial.natDegree_taylor]; exact ha i j)
open Curves.Continuation
private theorem lowRank_zeroSteps (m : ℕ) (C : Matrix (Fin m × I) (Fin m × J) K) :
    LowRank 0 (((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ (1 : Matrix I I K)) * C -
      C * ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ (1 : Matrix J J K))) := by
  simp [LowRank.zero]
theorem kronMulOne {R α β γ δ : Type*} [CommSemiring R] [Fintype β]
    [Fintype δ] [DecidableEq δ]
    (A : Matrix α β R) (B : Matrix β γ R) :
    (A * B) ⊗ₖ (1 : Matrix δ δ R) =
      (A ⊗ₖ (1 : Matrix δ δ R)) * (B ⊗ₖ (1 : Matrix δ δ R)) := by
  rw [← mul_kronecker_mul, Matrix.one_mul]
theorem lowRank_tau_poly (m t : ℕ) (z : ℕ → K) (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) :
    LowRank (t * d * (Fintype.card J : ℝ))
      ((tau m t z ⊗ₖ 1) * conv (len m t) (len m t) (asSeries (move (z 0) A)) -
        conv m m (asSeries (move (z t) A)) * (tau m t z ⊗ₖ 1)) := by
  induction t generalizing z with
  | zero =>
    rw [tau, Nat.cast_zero, zero_mul, zero_mul]
    exact lowRank_zeroSteps m _
  | succ t ih =>
    rw [tau, translateMat_eq_shiftMatrix, kronMulOne, kronMulOne, Nat.cast_succ, add_mul,
      one_mul, add_mul]
    exact (ih (fun i => z (i+1))).squares (lowRank_shift_poly' _ _ _ _ _ ha)
theorem lowRank_trim_poly (m n : ℕ) (x : K) (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) :
    LowRank (2 * (d * (Fintype.card J : ℝ)))
      ((trim m n x ⊗ₖ 1) * conv n n (asSeries A) -
        conv m m (asSeries A) * (trim m n x ⊗ₖ 1)) := by
  have h := lowRank_shift_poly' m m x 0 A ha
  rw [zero_sub, move_zero] at h
  rw [trim, kronMulOne, kronMulOne, two_mul]
  exact h.squares (lowRank_shift_poly m n x A ha)
namespace Tape
variable (t : Tape K) (m i : ℕ)
theorem lowRank_shifts_poly (j : ℕ) (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) :
    LowRank (j * (2 * (d * (Fintype.card J : ℝ))))
      ((t.shifts m i j ⊗ₖ 1) * conv (t.len m j) (t.len m j) (asSeries A) -
        conv m m (asSeries A) * (t.shifts m i j ⊗ₖ 1)) := by
  induction j with
  | zero =>
    rw [shifts, Nat.cast_zero, zero_mul]
    exact lowRank_zeroSteps m _
  | succ j ih =>
    rw [shifts, kronMulOne, kronMulOne, Nat.cast_succ, add_mul, one_mul]
    exact ih.squares (lowRank_trim_poly _ _ _ _ ha)
variable [Fintype S]
theorem lowRank_sandwich_left (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) (F : Matrix J S K⟦X⟧) :
    LowRank (t.depth * (2 * (d * (Fintype.card J : ℝ))))
      (conv m m (asSeries A) * t.sandwich m i F - t.sandwich m i (asSeries A * F)) := by
  unfold sandwich
  rw [← conv_mul_conv le_rfl, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact (t.lowRank_shifts_poly m i _ A ha).sub_symm.sub_right _
omit [DecidableEq I] [DecidableEq J] in
theorem lowRank_sandwich_right [DecidableEq S] (F : Matrix S I K⟦X⟧)
    (A : Matrix I J K[X]) (ha : ∀ i j, (A i j).natDegree ≤ d) :
    LowRank (d * (Fintype.card J : ℝ))
      (t.sandwich m i F * conv m m (asSeries A) - t.sandwich m i (F * asSeries A)) := by
  unfold sandwich
  rw [Matrix.mul_assoc]
  exact (lowRank_conv_poly _ _ F A ha).sub_left _
public def sandwichAt (x : K) (F : Matrix I J K⟦X⟧) : Matrix (Fin m × I) (Fin m × J) K :=
  (shiftMatrix m m x ⊗ₖ (1 : Matrix I I K)) * t.sandwich m i F * (shiftMatrix m m (-x) ⊗ₖ (1 : Matrix J J K))
variable [DecidableEq S] (x : K)
theorem lowRank_sandwichAt_left (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) (F : Matrix J S K⟦X⟧) :
    LowRank ((1 + t.depth * 2) * (d * (Fintype.card J : ℝ)))
      (conv m m (asSeries (move x A)) * t.sandwichAt m i x F -
        t.sandwichAt m i x (asSeries A * F)) := by
  unfold sandwichAt
  rw [add_mul, one_mul, mul_assoc (t.depth : ℝ), ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  apply LowRank.sub_right
  refine ((lowRank_shift_poly m m x A ha).sub_symm.sub_right _).sub_trans ?_
  rw [Matrix.mul_assoc]
  exact (t.lowRank_sandwich_left m i A ha F).sub_left _
theorem lowRank_sandwichAt_right (F : Matrix S I K⟦X⟧)
    (A : Matrix I J K[X]) (ha : ∀ i j, (A i j).natDegree ≤ d) :
    LowRank (2 * (d * (Fintype.card J : ℝ)))
      (t.sandwichAt m i x F * conv m m (asSeries (move x A)) -
        t.sandwichAt m i x (F * asSeries A)) := by
  have h := lowRank_shift_poly' m m x 0 A ha
  rw [zero_sub, move_zero] at h
  simp only [sandwichAt, Matrix.mul_assoc]
  rw [two_mul]
  apply LowRank.sub_left
  refine (h.sub_left _).sub_trans ?_
  rw [← Matrix.mul_assoc]
  exact (t.lowRank_sandwich_right m i F A ha).sub_right _
theorem shifts_eq_tau (j : ℕ) (z : ℕ → K)
    (hlen : ∀ k ≤ j, t.len m k = Curves.Continuation.len m k)
    (hz : ∀ k < j, t.center i k = z (j - k)) :
    shiftMatrix m m (z j) * t.shifts m i j =
      tau m j z * shiftMatrix (Curves.Continuation.len m j) (t.len m j) (z 0) := by
  induction j generalizing z with
  | zero =>
    rw [shifts, tau]
    change shiftMatrix m m (z 0) * (1 : Matrix (Fin m) (Fin m) K) =
      (1 : Matrix (Fin m) (Fin m) K) * shiftMatrix m m (z 0)
    rw [Matrix.mul_one, Matrix.one_mul]
  | succ j ih =>
    have e := ih (fun k => z (k+1)) (fun k hk => hlen k (by omega))
      (fun k hk => by rw [hz k (by omega), show j+1-k = j-k+1 by omega])
    rw [shifts, ← Matrix.mul_assoc, e, tau, translateMat_eq_shiftMatrix, hz j (by omega),
      Nat.add_sub_cancel_left, Matrix.mul_assoc, Matrix.mul_assoc,
      shiftMatrix_mul_shiftMatrix _ (hlen (j+1) le_rfl).le, sub_add_cancel,
      hlen j (by omega), shiftMatrix_mul_trim]
end Tape
theorem conv_const_shift_zero {R I J : Type} [CommSemiring R] (m n : ℕ)
    (A : Matrix I J R) :
    conv m n (A.map PowerSeries.C) = shiftMatrix m n (0 : R) ⊗ₖ A := by
  ext i j
  simp only [conv, of_apply, map_apply, kroneckerMap_apply, PowerSeries.coeff_C,
    shiftMatrix_zero_apply]
  split_ifs <;> first | omega | simp
theorem conv_one_shift_zero {R I : Type} [CommSemiring R] [DecidableEq I] (m n : ℕ) :
    conv m n (1 : Matrix I I R⟦X⟧) = shiftMatrix m n (0 : R) ⊗ₖ 1 := by
  simpa using conv_const_shift_zero m n (1 : Matrix I I R)
omit [Fintype I] [DecidableEq I] in
theorem conv_mul_shiftMatrix (m n : ℕ) (x : K) (F : Matrix I J K⟦X⟧) :
    conv m m F * (shiftMatrix m n x ⊗ₖ (1 : Matrix J J K)) =
      conv m n F * (shiftMatrix n n x ⊗ₖ (1 : Matrix J J K)) := by
  have hs : shiftMatrix m n x = shiftMatrix m n (0 : K) * shiftMatrix n n x := by
    rw [shiftMatrix_mul_shiftMatrix _ le_rfl, zero_add]
  rw [hs, kronMulOne, ← conv_one_shift_zero, ← Matrix.mul_assoc, conv_mul_conv le_rfl,
    Matrix.mul_one]
open Curves in
theorem Tape.sandwichAt_eq_tau (t : Tape K) (m i : ℕ) (z : ℕ → K)
    (hlen : ∀ k ≤ t.depth, t.len m k = Continuation.len m k)
    (hz : ∀ k < t.depth, t.center i k = z (t.depth - k))
    (h0 : z 0 = 0) (F : Matrix I J K⟦X⟧) :
    t.sandwichAt m i (z t.depth) F =
      (tau m t.depth z ⊗ₖ (1 : Matrix I I K)) * conv (Continuation.len m t.depth) (Continuation.len m t.depth) F *
        (shiftMatrix (Continuation.len m t.depth) m (-z t.depth) ⊗ₖ (1 : Matrix J J K)) := by
  rw [sandwichAt, sandwich, ← Matrix.mul_assoc, ← kronMulOne,
    t.shifts_eq_tau m i _ z hlen hz, h0, hlen _ le_rfl, shiftMatrix_zero, Matrix.mul_one]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, conv_mul_shiftMatrix (Continuation.len m t.depth) m]
end MumfordTate.L
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Continuation.Passage ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Continuation
open Kernel Matrix Metric Filter
open Real (exp)
open scoped Matrix.Norms.Operator Topology Kronecker
open MumfordTate.L MatrixApprox
open Real (log)
variable {ι : Type} [Fintype ι] {k p : ℝ} {t m : ℕ}
public def disk (k : ℝ) (z : ℂ) : Set ℂ := closedBall z (exp (-k))
lemma mem_disk (z : ℂ) : z ∈ disk k z := mem_closedBall_self (Real.exp_nonneg _)
lemma disk_mem (z : ℂ) : disk k z ∈ 𝓝 z := closedBall_mem_nhds _ (Real.exp_pos _)
public def DiskHull (k : ℝ) (m : ℕ) (p : ℝ) (S : Set (Matrix ι ι ℂ))
    (z : ℂ) (f : ℂ → Matrix ι ι ℂ) : Prop :=
  ∀ w ∈ disk k z, AnalyticAt ℂ f w ∧ HullApprox S m p (f w)
public structure Journey (k : ℝ) (t : ℕ) (z : ℕ → ℂ) : Prop where
  large : 1 ≤ k
  step : ∀ i < t, ‖z (i+1) - z i‖ ≤ exp (-1000*k)
  size : ∀ i ≤ t, ‖z i - z t‖ ≤ exp k
public structure Passage (k : ℝ) (t m : ℕ) (p : ℝ) (z : ℕ → ℂ)
    (S : Set (Matrix ι ι ℂ)) (T : Matrix ι ι ℂ) where
  f : ℕ → ℂ → Matrix ι ι ℂ
  g : ℂ → Matrix ι ι ℂ
  germ : ∀ i < t, f i =ᶠ[𝓝 (z (i+1))] f (i+1)
  last : ∀ᶠ w in 𝓝 (z t), g w * f t w = T
  Sf : Set (Matrix ι ι ℂ)
  Sg : Set (Matrix ι ι ℂ)
  mul : ∀ a ∈ Sg, ∀ b ∈ Sf, a * b ∈ S
  disk_f : ∀ i ≤ t, DiskHull k m p Sf (z i) (f i)
  disk_g : DiskHull k m p Sg (z t) g
variable {S S' : Set (Matrix ι ι ℂ)}
namespace DiskHull
variable {z : ℂ} {f : ℂ → Matrix ι ι ℂ} (hf : DiskHull k m p S z f)
include hf
lemma analytic : AnalyticAt ℂ f z := (hf z (mem_disk _)).1
lemma analyticOnNhd : AnalyticOnNhd ℂ f (closedBall z (exp (-k))) :=
  fun w hw => (hf w hw).1
lemma onDisk : OnDisk k m z f where
  diff := hf.analyticOnNhd.differentiableOn.diffContOnCl_ball Set.Subset.rfl
  bound w hw := (hf w (sphere_subset_closedBall hw)).2.norm_le
lemma paid (hk : 0 ≤ k) (n : ℕ) :
    Paid (m + n*k + n) (germJet n z f) :=
  paid_conv_matSeries n n hk le_rfl hf.analyticOnNhd hf.onDisk.bound
lemma hull (hk : 0 ≤ k) (n : ℕ) :
    BlockHull S (n*k + m + 1) p (germJet n z f) :=
  blockHull_conv hk le_rfl hf.analyticOnNhd (fun w hw =>
    (hf w (sphere_subset_closedBall hw)).2) n n
end DiskHull
variable {z : ℕ → ℂ}
lemma Journey.nonneg (j : Journey k t z) : 0 ≤ k := zero_le_one.trans j.large
lemma Journey.toll (j : Journey k t z) (m : ℕ) :
    Paid (5 * len m t) (tau m t z) := by
  simpa only [mul_zero, add_zero] using paid_tau m t z le_rfl
    (fun i hi => (j.step i hi).trans (Real.exp_le_exp.mpr (by linarith only [j.large])))
namespace Passage
variable {T : Matrix ι ι ℂ} (a : Passage k t m p z S T)
lemma trail (j : Journey k t z) : Trail k m t z a.f where
  disk i hi := (a.disk_f i hi).onDisk
  step := j.step
  germ := a.germ
lemma finish :
    germJet m (z t) a.g * germJet m (z t) (a.f t) =
      (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ T := by
  rw [← germJet_mul m a.disk_g.analytic (a.disk_f t le_rfl).analytic,
    germJet_congr m (f' := fun _ => T) a.last, germJet_const]
variable [DecidableEq ι]
public def eval : Matrix (Fin m × ι) (Fin (len m t) × ι) ℂ :=
  germJet m (z t) a.g *
    (tau m t z ⊗ₖ (1 : Matrix ι ι ℂ)) *
    germJet (len m t) (z 0) (a.f 0)
lemma low (j : Journey k t z) :
    Paid (-80*k*m)
      (a.eval * (translateMat (len m t) m (z 0 - z t) ⊗ₖ (1 : Matrix ι ι ℂ)) -
        (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ T) := by
  have h := (a.trail j).matrix j.large (z t) j.size m
  rw [sub_self, translateMat_zero, one_kronecker_one, Matrix.mul_one] at h
  have h' := (a.disk_g.paid j.nonneg m).mul h
  rw [Matrix.mul_sub, a.finish, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at h'
  exact h'.mono (by nlinarith [j.large])
lemma hull (j : Journey k t z) (hm : 1 ≤ (m : ℝ)) :
    BlockHull S (16*k*len m t) p a.eval := by
  rw [eval, Matrix.mul_assoc]
  refine ((a.disk_g.hull j.nonneg m).mul
    (((a.disk_f 0 (Nat.zero_le _)).hull j.nonneg _).left (j.toll m).op)
    a.mul).weaken ?_
  have hl : (m : ℝ) ≤ len m t := Nat.cast_le.mpr (le_len ..)
  rw [Fintype.card_fin]
  nlinarith [j.large, Real.log_le_self (Nat.cast_nonneg m)]
lemma lowRank {p' : ℝ} (b : Passage k t m p' z S' T)
    {P : ℂ → Matrix ι ι ℂ} {d : ℕ} (hp : Poly d P)
    (hf : b.f 0 =ᶠ[𝓝 (z 0)] fun w => P w * a.f 0 w)
    (hg : a.g =ᶠ[𝓝 (z t)] fun w => b.g w * P w) :
    LowRank (t * (d : ℝ) * Fintype.card ι) (a.eval - b.eval) := by
  have commute :
      LowRank (t * (d : ℝ) * Fintype.card ι)
        ((tau m t z ⊗ₖ (1 : Matrix ι ι ℂ)) * germJet (len m t) (z 0) P -
          germJet m (z t) P * (tau m t z ⊗ₖ (1 : Matrix ι ι ℂ))) := by
    choose c hc heq using fun i j => Poly.iff_eval.mp (hp.entry i j)
    have he : P = fun w => (Matrix.of c).map (Polynomial.eval w) :=
      funext fun w => Matrix.ext fun i j => heq i j w
    rw [he, germJet, germJet, matSeries_poly, matSeries_poly]
    exact lowRank_tau_poly m t z (Matrix.of c) hc
  rw [eval, eval, germJet_congr m hg, germJet_congr _ hf,
    germJet_mul m b.disk_g.analytic (hp.analyticAt _),
    germJet_mul _ (hp.analyticAt _) (a.disk_f 0 (Nat.zero_le _)).analytic]
  simpa only [Matrix.mul_assoc] using
    (commute.sub_symm.sub_left (germJet m (z t) b.g)).sub_right
      (germJet (len m t) (z 0) (a.f 0))
end Passage
end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Continuation.Course ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Continuation
open Kernel Matrix Metric Filter
open Real (exp)
open scoped Matrix.Norms.Operator Topology Kronecker
open MatrixApprox
variable {A : Finset ℂ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {R k X : ℝ} {t m : ℕ} {z : ℕ → U A}
public structure Course (R k : ℝ) (t : ℕ) (z : ℕ → U A) : Prop where
  radius : 1 ≤ R
  large : overhead (4 * R) ≤ k
  chain : Chain R (exp (-1000*k)) t z
namespace Course
variable (c : Course R k t z) {i : ℕ}
include c
lemma pos : 0 < R := one_pos.trans_le c.radius
lemma four : 4 * R ≤ overhead (4 * R) := overhead_ge (by linarith [c.radius])
lemma large' : 1 ≤ k := by linarith [c.radius, c.four, c.large]
lemma small : exp (-k) ≤ 1 / overhead (4 * R) := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by linarith [c.four, c.pos]) (by linarith [Real.add_one_le_exp k, c.large])
lemma close : exp (-k) ≤ 1 / R / 4 :=
  c.small.trans (by
    rw [div_div, mul_comm R]
    exact one_div_le_one_div_of_le (mul_pos (by norm_num) c.pos) c.four)
lemma spacing : exp (-1000*k) ≤ 1 / R / 2 :=
  (Real.exp_le_exp.mpr (show -1000*k ≤ -k by linarith [c.large'])).trans
    (c.close.trans (by linarith [Real.exp_pos (-k), c.close]))
lemma journey : Journey k t (fun i => (z i : ℂ)) where
  large := c.large'
  step i hi := by
    rw [← dist_eq_norm, dist_comm]
    exact c.chain.dist_le hi
  size i hi :=
    (norm_sub_le ..).trans ((add_le_add (c.chain.inCore hi).norm_le
      (c.chain.inCore le_rfl).norm_le).trans
        (by linarith [Real.add_one_le_exp k, c.large, c.four, c.pos]))
lemma disk_edge (hi : i ≤ t) {w : ℂ} (hw : w ∈ disk k (z i)) :
    ∃ y : U A, w = y ∧ Edge (4 * R) (z i) y ∧ dist (z i) y ≤ 1 / overhead (4 * R) := by
  have hz := c.chain.inCore hi
  have hd := mem_closedBall.mp hw
  let y : U A := ⟨w, hz.ball_subset (mem_ball.mpr (by
    linarith [Real.exp_pos (-k), c.close]))⟩
  have h : dist (z i) y ≤ exp (-k) := dist_comm y (z i) ▸ hd
  exact ⟨y, rfl, (Edge.of_close hz c.radius (h.trans c.close)).mono
    (by linarith [c.pos]) (by linarith [c.pos]), h.trans c.small⟩
variable {s : System A ι}
lemma short_along (hi : i ≤ t) {w : U A} (hw : Edge (4 * R) (z i) w) :
    ∃ p : πpath (z 0) w, Short (4 * R) (t+1) p ∧ s.along z i w = s.T p :=
  ⟨_, ((c.chain.short c.spacing hi).mono c.pos (by linarith [c.pos]) hi).step hw,
    by rw [System.along, s.forward_coe, s.trans]⟩
public def raw (g : s.BackwardGauge (4 * R) X t m (z t)) :
    Passage k t m (4 * X * m) (fun i => (z i : ℂ)) Set.univ (s.T (path t z)) where
  f := s.along z
  g := s.backward (z t)
  germ _ hi := s.along_germ c.chain c.spacing hi
  last := .of_forall fun w => by
    rw [System.along, ← Matrix.mul_assoc, s.backward_mul_forward, Matrix.one_mul]
  Sf := Set.univ
  Sg := Set.univ
  mul _ _ _ _ := Set.mem_univ _
  disk_f i hi w hw := by
    obtain ⟨y, rfl, he, -⟩ := c.disk_edge hi hw
    obtain ⟨p, hp, eqn⟩ := c.short_along (s := s) hi he
    exact ⟨s.analytic_along he.segment_subset, eqn.symm ▸
      HullApprox.of_mem (Set.mem_univ _) (Nat.cast_nonneg _) (g.raw hp)⟩
  disk_g w hw := by
    obtain ⟨y, rfl, he, -⟩ := c.disk_edge le_rfl hw
    refine ⟨s.analytic_backward he.segment_subset, ?_⟩
    rw [s.backward_coe]
    exact .of_mem (Set.mem_univ _) (Nat.cast_nonneg _)
      (g.raw (he.symm.short.mono_length (Nat.le_add_left ..)))
lemma gauge_end (g : s.BackwardGauge (4 * R) X t m (z t)) :
    s.backward (z t) =ᶠ[𝓝 (z t : ℂ)] fun w =>
      (g.P w * s.forward (z t) w)⁻¹ * g.P w := by
  filter_upwards [disk_mem (k := k) (z t)] with w hw
  obtain ⟨y, rfl, he, hd⟩ := c.disk_edge le_rfl hw
  have hu := (isUnit_iff_isUnit_det _).mp (g.invert he hd).1
  rw [← Matrix.one_mul (s.backward (z t) y), ← nonsing_inv_mul _ hu,
    Matrix.mul_assoc, Matrix.mul_assoc, s.forward_mul_backward, Matrix.mul_one]
public def localized (g : s.BackwardGauge (4 * R) X t m (z t)) :
    Passage k t m (4 * X * m) (fun i => (z i : ℂ))
      (s.atoms (4 * R) ⌈X^20⌉₊ (z 0) (z t)) (s.T (path t z)) where
  f i w := g.P w * s.along z i w
  g w := (g.P w * s.forward (z t) w)⁻¹
  germ i hi := by
    filter_upwards [s.along_germ c.chain c.spacing hi] with w hw
    rw [hw]
  last := by
    filter_upwards [c.gauge_end g] with w hw
    rw [← Matrix.mul_assoc, ← hw, System.along, ← Matrix.mul_assoc,
      s.backward_mul_forward, Matrix.one_mul]
  Sf := s.atoms (4 * R) g.L (z 0) (z t)
  Sg := s.atoms (4 * R) g.J (z t) (z t)
  mul := s.mul_atoms g.length
  disk_f i hi w hw := by
    obtain ⟨y, rfl, he, -⟩ := c.disk_edge hi hw
    refine ⟨(g.poly.analyticAt _).op_mul (s.analytic_along he.segment_subset), ?_⟩
    obtain ⟨p, hp, eqn⟩ := c.short_along (s := s) hi he
    dsimp only
    rw [eqn]
    exact g.localize hp
  disk_g w hw := by
    obtain ⟨y, rfl, he, hd⟩ := c.disk_edge le_rfl hw
    obtain ⟨hu, ha⟩ := g.invert he hd
    exact ⟨((g.poly.analyticAt _).op_mul (s.analytic_forward he.segment_subset)).op_inv hu, ha⟩
lemma rank (g : s.BackwardGauge (4 * R) X t m (z t)) :
    LowRank (Fintype.card ι * (m : ℝ) / X) ((c.raw g).eval - (c.localized g).eval) := by
  refine ((c.raw g).lowRank (c.localized g) g.poly .rfl (c.gauge_end g)).mono ?_
  rw [mul_comm, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left g.degree (Nat.cast_nonneg _)
end Course
end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Continuation.Conclusion ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Continuation
open Kernel Matrix Metric Filter
open Real (exp)
open scoped Matrix.Norms.Operator Topology Kronecker
open MatrixApprox MumfordTate.L
open Real (log)
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m t n : ℕ}
theorem cut_small {d : ℂ} {F : Matrix (Fin m × ι) (Fin n × ι) ℂ}
    {T : Matrix ι ι ℂ} {j : ℝ}
    (h : Paid j (F * (translateMat n m d ⊗ₖ (1 : Matrix ι ι ℂ)) -
      (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ T)) :
    MatSmall j (cut d F.prodSwap - T ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) := by
  rw [← MatSmall.prodSwap_iff, cut, prodSwap_sub, prodSwap_mul,
    prodSwap_prodSwap, prodSwap_kron, prodSwap_kron]
  exact h.small
variable {R k X : ℝ}
theorem Passage.model {z : ℕ → ℂ} {S S' : Set (Matrix ι ι ℂ)}
    {T : Matrix ι ι ℂ} {r : ℝ}
    (a : Passage k t m (4*X*m) z S' T)
    (b : Passage k t m (4*X*m) z S T)
    (j : Journey k t z) (hm : 1 ≤ (m : ℝ))
    (hx : 1000*k*len m t ≤ X*m)
    (hr : LowRank r (a.eval - b.eval)) :
    HasModel (20*k*len m t) (-2*X*m) r (-40*k*m) S (z 0 - z t) T a.eval.prodSwap := by
  have h1 : (m : ℝ) ≤ k*m := le_mul_of_one_le_left (by positivity) j.large
  have h2 : k*m ≤ k*len m t := by
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_len ..)) j.nonneg
  have bound :
      16*k*len m t + log (Fintype.card (Fin (len m t))) ≤ 20*k*len m t := by
    rw [Fintype.card_fin]
    nlinarith only [j.large, Real.log_le_self (Nat.cast_nonneg (len m t))]
  obtain ⟨M, hb, hn, he⟩ := (b.hull j hm).approx
  have err : Paid (-2*X*m) (M - b.eval) := by
    rw [norm_sub_rev] at he
    exact (Paid.of_op he).mono (by linarith only [bound, hx, h2, h1, hm])
  have hr' : LowRank r (b.eval - a.eval) := neg_sub a.eval b.eval ▸ hr.neg
  refine ⟨((MatSmall.of_op (a.hull j hm).norm_le).mono bound).prodSwap,
    (cut_small (a.low j)).mono (by linarith only [h1, hm]),
    M.prodSwap, mem_allowed_iff.mpr (fun i l => (hb i l).mem_span),
    ((MatSmall.of_op hn).mono bound).prodSwap, ?_,
    (Near.of_corrected err.small hr').symm.prodSwap⟩
  have test := paid_translate (len m t) m j.nonneg (j.size _ (Nat.zero_le _))
  have htest : -2*X*m + (2+k)*m ≤ -80*k*m := by linarith only [hx, h2, h1, hm]
  have acc := ((err.mul (test.kron_one ι)).mono htest).add (b.low j)
  rw [Matrix.sub_mul, sub_add_sub_cancel] at acc
  exact (cut_small acc).mono (by linarith only [h1, hm, fee_le (K := ℂ)])
theorem prodSwap_conv {K I J : Type} [Semiring K] (m : ℕ) (F : Matrix I J (PowerSeries K)) :
    (conv m m F).prodSwap = jetMat m F :=
  Matrix.ext fun i j => (jetMat_apply m F i j).symm
variable {A : Finset ℂ} {s : System A ι} {z : ℕ → U A}
theorem Course.raw_eval (c : Course R k t z)
    (g : s.BackwardGauge (4 * R) X t m (z t)) :
    (c.raw g).eval.prodSwap = s.full m t z := by
  simp only [Passage.eval, raw, s.along_zero, germJet, prodSwap_mul, prodSwap_kron, prodSwap_conv]
  rfl
end
theorem ContinuationClaim.assemblyStep [KernelClaim] : ContinuationClaim := by
  intro R k0 hR hk0
  let k := max k0 (overhead (4 * R))
  have hk : 1 ≤ k := hk0.trans (le_max_left ..)
  refine ⟨exp (-1000*k), Real.exp_pos _, fun t => ?_⟩
  have ht : 1 ≤ (2 : ℝ)^t := one_le_pow₀ (by norm_num)
  refine ⟨20*k*2^t + 4, by nlinarith, ?_⟩
  filter_upwards [eventually_ge_atTop (1000 * overhead (4 * R) * (t + 1)),
    eventually_ge_atTop (1000*k*2^t), eventually_ge_atTop (4 : ℝ)]
      with X hlarge hprec hx
  intro m hm A hg ι ι' ι'' _ _ _ _ s z hz a b hd hs ha hb
  have huge : 1 ≤ X^20 := one_le_pow₀ (by linarith only [hx])
  have control : s.Control (exp (X^20)) (2 * (m / X^20)) := by
    intro x y h
    rw [two_mul, Real.exp_add]
    exact (hs h).op.trans (mul_le_mul_of_nonneg_right hd (Real.exp_nonneg _))
  have hle : R ≤ 4 * R := by linarith only [hR]
  obtain ⟨g⟩ := s.exists_backwardGauge (hg.mono hle)
    ((hz.inCore le_rfl).mono hg.pos hle) hlarge hm control
  have c : Course R k t z := ⟨hg.one_le, le_max_right .., hz⟩
  have hl : (len m t : ℝ) = 2^t * m := by rw [len_eq]; push_cast; rfl
  have modeled := (c.raw g).model (c.localized g) c.journey (huge.trans hm)
    (by rw [hl, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hprec (by positivity))
    (c.rank g)
  rw [c.raw_eval] at modeled
  have overhead_le :
      m / X^20 + m / X^20 + log (Fintype.card ι) + log (Fintype.card ι) ≤ 4 * m := by
    have hf : m / X^20 ≤ m := div_le_self (by positivity) huge
    have hlog : log (Fintype.card ι) ≤ m := by
      rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)).eq_or_lt with h|h
      · rw [← h, Real.log_zero]; exact Nat.cast_nonneg _
      exact ((Real.log_le_iff_le_exp h).mpr hd).trans hf
    linarith only [hf, hlog]
  refine (modeled.transform ha hb overhead_le ?_).mono ?_ ?_ le_rfl ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, hp, rfl⟩
  · rw [hl, add_mul, ← mul_assoc]
  · linarith only [mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg m)]
  · rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [hk, show k0 ≤ k from le_max_left ..]
end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Cover.Existence ===
section
section
noncomputable section
open Filter Topology Module
namespace OAI.NumberTheory.Transcendence.Curves.Cover
variable {k : Type} [Field k] [IsAlgClosed k] {L : Line k}
variable (A : Cover L) {ι : k →+* ℂ}
lemma pt_mem_range (p : A.Pt ι) (h : A.z p ∈ Set.range ι) (a : A) :
    p a ∈ Set.range ι := by
  obtain ⟨x,hx⟩ := h
  have hne : L.d.eval₂ (RingHom.id k) x ≠ 0 := by
    apply mt (congrArg ι)
    rw [Polynomial.hom_eval₂, hx, map_zero]
    exact (A.eval_isUnit p).ne_zero
  let g : A.Fiber (RingHom.id k) x → A.Fiber ι (A.z p) :=
    fun q => ⟨q.val.map ι,(congrArg ι q.property).trans hx⟩
  have hg : Function.Injective g := fun _ _ h =>
    Subtype.ext (Sol.ext fun b => ι.injective (congrArg (fun q => q.val b) h))
  have hc := (A.card_fiber hne).trans (A.card_fiber (A.eval_isUnit p).ne_zero).symm
  obtain ⟨q,hq⟩ := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg,hc⟩).2 ⟨p,rfl⟩
  exact ⟨_,congrArg (fun r => r.val a) hq⟩
lemma algebraize_ground {f : A.Pt ι → ℂ} (h : TameFn A.z f)
    (hf : ∀ p, A.z p ∈ Set.range ι → f p ∈ Set.range ι) :
    ∃ a : A, ∀ p : A.Pt ι, p a = f p := by
  let B := A.map ι
  let e : Change ι A B := A.change ι
  let g : B.Pt (RingHom.id ℂ) ≃ₜ A.Pt ι := e.homeo rfl
  have hz p : A.z (g p) = B.z p := e.z_homeo rfl p
  obtain ⟨b,hb⟩ := B.algebraize (h.comp g.continuous hz)
  have ge p a : g p a = p (e a) := e.homeo_apply rfl p a
  let := ι.toAlgebra
  obtain ⟨r,hr⟩ := (Algebra.linearMap k ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ι.injective)
  have proj (x : ℂ) (hx : x ∈ Set.range ι) : ι (r x) = x := by
    obtain ⟨y,rfl⟩ := hx
    exact congrArg ι (DFunLike.congr_fun hr y)
  have aux (t : B) : ∃ a : A, ∀ p, A.z (g p) ∈ Set.range ι → g p a = ι (r (p t)) := by
    induction t using e.induction with
    | add t u ih ik =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨c,hc⟩ := ik
      exact ⟨a+c, fun p hp => by simp [ha _ hp,hc _ hp]⟩
    | smul x a =>
      refine ⟨r x • a,fun p hp => ?_⟩
      obtain ⟨y,hy⟩ := A.pt_mem_range (g p) hp a
      rw [Algebra.smul_def, map_mul, Sol.commutes, Algebra.smul_def, map_mul, Sol.commutes,
        ← ge, ← hy, RingHom.id_apply, mul_comm x]
      change _ = ι (r (y • x))
      rw [map_smul, smul_eq_mul, map_mul, mul_comm]
  obtain ⟨a, ha⟩ := aux b
  have he : e a = b := by
    refine B.eq_of_eval (RingHom.id ℂ) (Set.infinite_range_of_injective ι.injective)
      fun p hp => ?_
    rw [← hz] at hp
    rw [← ge, ha p hp, hb p]
    exact proj _ (hf _ hp)
  refine ⟨a, fun q => ?_⟩
  obtain ⟨p,rfl⟩ := g.surjective q
  rw [ge, he]
  exact hb p
theorem existsUnique_pull {A B : Cover L} (f : B.Pt ι → A.Pt ι)
    (hf : Continuous f) (hz : ∀ p, A.z (f p) = B.z p) :
    ∃! g : A →ₐ[L.R] B, pull g = f := by
  choose g hg using fun a => B.algebraize_ground ((A.tame_eval ι a).comp hf hz)
    (fun p hp => A.pt_mem_range (f p) ((hz p).symm ▸ hp) a)
  change ∀ a p, p (g a) = f p a at hg
  let G : A →ₐ[L.R] B := {
    toFun := g
    map_one' := B.pt_ext ι fun p => by simp [hg]
    map_mul' := fun _ _ => B.pt_ext ι fun p => by simp [hg]
    map_zero' := B.pt_ext ι fun p => by simp [hg]
    map_add' := fun _ _ => B.pt_ext ι fun p => by simp [hg]
    commutes' := fun r => B.pt_ext ι fun p => by
      have e : A.res (f p) = B.res p := L.sol_ext (hz p)
      rw [hg]; exact DFunLike.congr_fun e r }
  have h : pull G = f := funext fun p => Sol.ext fun a => hg a p
  exact ⟨G,h,fun _ e => pull_injective ι (Eq.trans e h.symm)⟩
open MumfordTate.M.RH in
theorem Clopen.assemblyStep : Clopen where
  exists_idempotent A ι S h := by
    classical
    let f (p : A.Pt ι) : ℂ := if p ∈ S then 1 else 0
    have hf : TameFn A.z f := by
      constructor
      · intro s x hs _
        by_cases hx : s x ∈ S
        · exact analyticAt_const.congr ((hs.eventually (h.2.eventually_mem hx)).mono
            fun _ h => (if_pos h).symm)
        · exact analyticAt_const.congr ((hs.eventually (h.1.isOpen_compl.eventually_mem hx)).mono
            fun _ h => (if_neg h).symm)
      · intro s x _
        refine (Moderate.const (1 : ℂ)).of_isBigO (.of_bound 1 (.of_forall fun y => ?_))
        by_cases hy : s y ∈ S <;> simp [f,hy]
    have hr (p : A.Pt ι) : f p ∈ Set.range ι := by
      by_cases hp : p ∈ S
      · exact ⟨1,by simp [f,hp]⟩
      · exact ⟨0,by simp [f,hp]⟩
    obtain ⟨a,ha⟩ := A.algebraize_ground hf (fun p _ => hr p)
    exact ⟨a,A.pt_ext ι fun p => by by_cases hp : p ∈ S <;> simp [ha,f,hp],
      fun p => by simp [ha,f]⟩
end OAI.NumberTheory.Transcendence.Curves.Cover
namespace OAI.NumberTheory.Transcendence.Curves
namespace Line
lemma baseEval_ext {L : Line ℂ} {r s : L.R}
    (h : ∀ z, L.baseEval z r = L.baseEval z s) : r = s := by
  refine sub_eq_zero.mp (L.zero_of_eval (RingHom.id ℂ) Set.infinite_univ
    (fun z _ hz => ?_))
  rw [map_sub]
  exact sub_eq_zero.mpr (h ⟨z, mt (L.mem_poles ..).mp hz.ne_zero⟩)
open MumfordTate.M.RH in
lemma unit_of_eval_ne {L : Line ℂ} {r : L.R} (h : ∀ z, L.baseEval z r ≠ 0) :
    IsUnit r := by
  have ht : TameFn Subtype.val (fun z => (L.baseEval z r)⁻¹) := by
    constructor
    · intro s a hs ha
      exact ((L.tame_baseEval r).hol hs ha).inv (h _)
    · intro s a ha
      refine .of_meromorphicAt (L.meromorphicAt_eval (s := L.baseEval ∘ s) ?_ r).inv
      simpa using! ha
  obtain ⟨t,e⟩ := L.rational ht
  exact isUnit_iff_exists_inv.mpr ⟨t,baseEval_ext (fun z => by simp [e,h])⟩
end Line
namespace Realization
variable (L : Line ℂ) {X : Type} [TopologicalSpace X]
public structure Model where
  proj : X → L.Base
  fin : FinCovering proj
  sep : Kernel.SeparatorClaim.{0}
namespace Model
variable {L} (m : Model L (X := X))
public def A : Type := ↥(tameAlgebra (Subtype.val ∘ m.proj))
public instance : CommRing m.A := by unfold A; infer_instance
public def ev (x : X) : m.A →+* ℂ where
  toFun a := a.val x
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
lemma ext {a b : m.A} (h : ∀ x, m.ev x a = m.ev x b) : a = b :=
  Subtype.ext (funext h)
public instance : Algebra L.R m.A := RingHom.toAlgebra {
  toFun r := ⟨_, (L.tame_baseEval r).comp m.fin.covering.continuous (fun _ => rfl)⟩
  map_one' := m.ext fun x => map_one (L.baseEval (m.proj x))
  map_zero' := m.ext fun x => map_zero (L.baseEval (m.proj x))
  map_add' a b := m.ext fun x => map_add (L.baseEval (m.proj x)) a b
  map_mul' a b := m.ext fun x => map_mul (L.baseEval (m.proj x)) a b }
lemma ev_algebraMap (x : X) (r : L.R) :
    m.ev x (algebraMap L.R m.A r) = L.baseEval (m.proj x) r := rfl
public instance (y : L.Base) : Fintype (Pfiber m.proj y) :=
  letI := m.fin.finite y
  Fintype.ofFinite _
open MumfordTate.M.RH in
lemma separates (y : L.Base) [DecidableEq (Pfiber m.proj y)] (i : Pfiber m.proj y) :
    ∃ a : m.A, ∀ j : Pfiber m.proj y, m.ev j.val a = if j = i then 1 else 0 := by
  have hp := m.fin.covering
  let T := Covering.action hp
  obtain ⟨F,hi,hj,hF,d,B,-,hB⟩ := m.sep T.act T.act_refl (fun p q => Equiv.ext (T.act_trans p q)) y i
  let f (x : X) := F (m.proj x) ⟨x,rfl⟩
  have e z (j : Pfiber m.proj z) : f j.val = F z j := by
    obtain ⟨j,hj⟩ := j
    change m.proj j = z at hj
    subst z
    rfl
  have hf : TameFn (Subtype.val ∘ m.proj) f := by
    constructor
    · intro s a hs h
      refine ((hF (m.proj (s a)) ⟨s a,rfl⟩).comp (x := a) (f := (Subtype.val ∘ m.proj) ∘ s) h).congr ?_
      filter_upwards [hs.eventually (hp.eventually_monodromy_direct (s a))] with z hz
      refine (congrArg (fun b => F b ((T.act (direct (m.proj (s a)) b)) ⟨s a,rfl⟩))
        (toU_coe (m.proj (s z)))).trans ?_
      exact (e _ _).symm.trans (congrArg (fun q => f q.val) hz)
    · intro s a h
      refine ((Moderate.const B).mul (((Moderate.const 1).add
        (Moderate.of_meromorphicAt h).norm).pow d)).of_isBigO
        (.of_bound 1 (.of_forall fun z => ?_))
      rw [one_mul]
      exact (hB _ _).trans (le_abs_self _)
  refine ⟨⟨f,hf⟩, fun j => (e _ j).trans ?_⟩
  split_ifs with h
  · rw [h,hi]
  · exact hj _ h
lemma trace_exists :
    ∃ t : m.A →ₗ[L.R] L.R, ∀ a y,
      L.baseEval y (t a) = ∑ x : Pfiber m.proj y, m.ev x.val a := by
  have aux (a : m.A) : ∃ r, ∀ y, L.baseEval y r = ∑ x : Pfiber m.proj y, m.ev x.val a := by
    simpa only [finsum_eq_sum_of_fintype] using!
      L.rational ((show TameFn _ (fun x => m.ev x a) from a.property).trace m.fin)
  choose t ht using aux
  refine ⟨⟨⟨t,?_⟩,?_⟩, ht⟩
  · intro a b
    exact Line.baseEval_ext fun y => by simp [ht, Finset.sum_add_distrib]
  · intro r a
    refine Line.baseEval_ext fun y => ?_
    rw [smul_eq_mul,map_mul,ht,ht, Algebra.smul_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, ev_algebraMap, show m.proj x.val = y from x.property]
    rfl
lemma injection (y : L.Base) :
    ∃ t : m.A →ₗ[L.R] (Pfiber m.proj y → L.R), Function.Injective t := by
  classical
  obtain ⟨t,ht⟩ := m.trace_exists
  choose b hb using m.separates y
  let G := Matrix.of fun i j => t (b i * b j)
  have hG : G.det ≠ 0 := by
    have h : (L.baseEval y).toRingHom.mapMatrix G = 1 := by
      ext i j
      simp [G,ht,hb,Matrix.one_apply]
      simp [eq_comm]
    apply mt (congrArg (L.baseEval y).toRingHom)
    rw [RingHom.map_det, h, Matrix.det_one, map_zero]
    exact one_ne_zero
  let mul (a : m.A) : m.A →ₗ[L.R] m.A :=
    { toFun := fun z => a * z
      map_add' := mul_add a
      map_smul' := fun r z => mul_smul_comm r a z }
  refine ⟨LinearMap.pi (fun i => t.comp (mul (b i))),
    (injective_iff_map_eq_zero _).mpr fun a ha => ?_⟩
  have hk i : t (b i * a) = 0 := congrFun ha i
  have aux (z : L.Base) (hz : L.baseEval z G.det ≠ 0) (x : Pfiber m.proj z) :
      m.ev x.val a = 0 := by
    let e := (Covering.action m.fin.covering).act (direct y z)
    let M := Matrix.of fun i j => m.ev (e j).val (b i)
    have hg : (L.baseEval z).toRingHom.mapMatrix G = M * M.transpose := by
      ext i j
      simp [G,ht, Matrix.mul_apply, M]
      rw [← e.sum_comp]
    change (L.baseEval z).toRingHom G.det ≠ 0 at hz
    rw [RingHom.map_det,hg,Matrix.det_mul] at hz
    obtain ⟨j,rfl⟩ := e.surjective x
    by_contra h
    apply (left_ne_zero_of_mul hz)
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun k => m.ev (e k).val a,
      mt (congrFun · j) h, ?_⟩
    funext i
    have h := ht (b i * a) z
    rw [hk, map_zero, ← e.sum_comp] at h
    simp only [map_mul] at h
    exact h.symm
  apply m.ext
  intro x
  obtain ⟨u,hu⟩ := m.separates (m.proj x) ⟨x,rfl⟩
  have h : t (u * a) = 0 := by
    suffices G.det * t (u * a) = 0 from (mul_eq_zero.mp this).resolve_left hG
    refine Line.baseEval_ext fun z => ?_
    rw [map_zero, map_mul, mul_eq_zero, ht]
    refine or_iff_not_imp_left.mpr fun hz => Finset.sum_eq_zero fun i _ => ?_
    rw [map_mul, aux z hz i, mul_zero]
  simpa [h,hu] using (ht (u * a) (m.proj x)).symm
public instance : Module.Finite L.R m.A :=
  let ⟨t, ht⟩ := m.injection (toU _ 0)
  .of_injective t ht
public instance : Module.Free L.R m.A :=
  let ⟨t,ht⟩ := m.injection (toU _ 0)
  Free.of_equiv (LinearEquiv.ofInjective t ht).symm
public def pt (y : L.Base) (x : Pfiber m.proj y) :
    Sol (L.baseEval y).toRingHom m.A where
  toRingHom := m.ev x.val
  commutes' r := (m.ev_algebraMap _ _).trans
    (congrArg (fun z => L.baseEval z r) x.property)
lemma splitting (y : L.Base) : Sol.IsSplitting (m.pt y) := by
  classical
  have hi : Function.Injective (m.pt y) := by
    intro x x' h
    obtain ⟨a,ha⟩ := m.separates y x'
    by_contra hne
    have e : m.ev x.val a = m.ev x'.val a := DFunLike.congr_fun h a
    rw [ha,ha,if_neg hne,if_pos rfl] at e
    exact zero_ne_one e
  have := Sol.finite (A := m.A) (L.baseEval y).toRingHom
  let := Fintype.ofFinite (Sol (L.baseEval y).toRingHom m.A)
  refine .of_injective hi (le_antisymm
    ((Fintype.card_le_of_injective _ hi).trans (Sol.card_le _)) ?_)
  obtain ⟨_,ht⟩ := m.injection y
  simpa using LinearMap.finrank_le_finrank_of_injective ht
public instance : Algebra.Etale L.R m.A := by
  let b := Module.finBasis L.R m.A
  rw [EtaleTrace.etale_iff_discr b]
  refine Line.unit_of_eval_ne fun y => ?_
  have hs := m.splitting y
  have h := hs.reindex (Fintype.equivFinOfCardEq hs.card).symm
  change (L.baseEval y).toRingHom _ ≠ 0
  rw [h.discr b]
  exact pow_ne_zero _ ((Sol.IsSplitting.iff_isUnit_det b).mp h).ne_zero
lemma realizes :
    ∃ C : Cover L, ∃ e : X ≃ₜ C.Pt (RingHom.id ℂ), ∀ x, C.z (e x) = m.proj x := by
  let C := Cover.ofRing L m.A
  let f (x : X) : C.Pt (RingHom.id ℂ) := {
    toRingHom := m.ev x
    commutes' r := by
      rw [IsScalarTower.algebraMap_apply ℂ L.R C]
      exact (m.ev_algebraMap x _).trans ((L.baseEval _).commutes _) }
  have hz x : C.z (f x) = m.proj x :=
    (m.ev_algebraMap x _).trans (L.baseEval_t _)
  have hz' : IsLocalHomeomorph (Subtype.val ∘ m.proj) :=
    ((isOpen_U _).isOpenEmbedding_subtypeVal.isLocalHomeomorph).comp
      m.fin.covering.isLocalHomeomorph
  have hc : Continuous f :=
    (Sol.continuous_iff f).mpr fun a => (show TameFn (Subtype.val ∘ m.proj)
      (fun x => f x a) from (a : m.A).property).continuous hz'
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      have e : m.proj x = m.proj y := Subtype.ext (by rw [← hz, ← hz,h])
      have : (⟨x,e⟩ : Pfiber m.proj (m.proj y)) = ⟨y,rfl⟩ :=
        (m.splitting _).injective (Sol.ext fun a => DFunLike.congr_fun h a)
      exact congrArg Subtype.val this
    · intro q
      let y : L.Base := C.proj _ q
      have r : C.res q = L.baseEval y := L.sol_ext (L.baseEval_t y).symm
      let q' : Sol (L.baseEval y).toRingHom m.A :=
        ⟨q.toRingHom, fun r₀ => DFunLike.congr_fun r r₀⟩
      obtain ⟨x,hx⟩ := (m.splitting y).bijective.2 q'
      exact ⟨x.val, Sol.ext fun a => DFunLike.congr_fun hx a⟩
  rw [← show C.z ∘ f = Subtype.val ∘ m.proj from funext hz] at hz'
  have ho := (hz'.of_comp (C.isLocalHomeomorph_z _) hc).isOpenMap
  exact ⟨C,IsHomeomorph.homeomorph f ⟨hc,ho,hf⟩,hz⟩
end Model
theorem exists_cover_complex (hs : Kernel.SeparatorClaim.{0}) (p : X → L.Base) (hp : FinCovering p) :
    ∃ C : Cover L, ∃ e : X ≃ₜ C.Pt (RingHom.id ℂ), ∀ x, C.z (e x) = p x :=
  Model.realizes ⟨p,hp,hs⟩
end Realization
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.QC.BaseChange ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open TensorProduct
universe u v w
variable {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S N]
public structure IsBC (σ : R →+* S) (f : M → N) : Prop where
  exists_equiv : ∀ [Algebra R S], algebraMap R S = σ →
    ∃ e : S ⊗[R] M ≃ₗ[S] N, ∀ x, e (1 ⊗ₜ[R] x) = f x
namespace IsBC
variable {σ : R →+* S} {f : M → N}
section Algebra
variable [alg : Algebra R S]
theorem of_equiv (e : S ⊗[R] M ≃ₗ[S] N) (he : ∀ x, e (1 ⊗ₜ[R] x) = f x) :
    IsBC (algebraMap R S) f where
  exists_equiv := by
    intro alg' ha
    have : alg' = alg := Algebra.algebra_ext _ _ (DFunLike.congr_fun ha)
    subst alg'
    exact ⟨e, he⟩
public def equiv (h : IsBC (algebraMap R S) f) : S ⊗[R] M ≃ₗ[S] N :=
  (h.exists_equiv rfl).choose
theorem equiv_apply (h : IsBC (algebraMap R S) f) (x : M) :
    h.equiv (1 ⊗ₜ[R] x) = f x :=
  (h.exists_equiv rfl).choose_spec x
@[simp] theorem equiv_tmul (h : IsBC (algebraMap R S) f) (s : S) (x : M) :
    h.equiv (s ⊗ₜ[R] x) = s • f x := by
  rw [← h.equiv_apply, ← map_smul, smul_tmul', smul_eq_mul, mul_one]
theorem equiv_symm_apply (h : IsBC (algebraMap R S) f) (x : M) :
    h.equiv.symm (f x) = 1 ⊗ₜ[R] x := by
  rw [← h.equiv_apply, LinearEquiv.symm_apply_apply]
variable [Module R N] [IsScalarTower R S N]
theorem isBaseChange {f : M →ₗ[R] N} (h : IsBC (algebraMap R S) f) :
    IsBaseChange S f :=
  IsBaseChange.of_equiv _ h.equiv_apply
theorem _root_.IsBaseChange.isBC {f : M →ₗ[R] N} (h : IsBaseChange S f) :
    IsBC (algebraMap R S) f :=
  of_equiv h.equiv (fun x => (h.equiv_tmul _ _).trans (one_smul S (f x)))
theorem iff_isBaseChange (f : M →ₗ[R] N) :
    IsBC (algebraMap R S) f ↔ IsBaseChange S f :=
  ⟨isBaseChange, IsBaseChange.isBC⟩
end Algebra
protected theorem map_add (h : IsBC σ f) (x y : M) : f (x + y) = f x + f y := by
  let := σ.toAlgebra
  obtain ⟨e, he⟩ := h.exists_equiv rfl
  rw [← he, ← he x, ← he y, tmul_add, map_add]
protected theorem map_smul (h : IsBC σ f) (r : R) (x : M) :
    f (r • x) = σ r • f x := by
  let := σ.toAlgebra
  obtain ⟨e, he⟩ := h.exists_equiv rfl
  rw [← he, ← he x, tmul_smul, ← IsScalarTower.algebraMap_smul S r, map_smul]
  rfl
public def linearMap (h : IsBC σ f) : M →ₛₗ[σ] N where
  toFun := f
  map_add' := h.map_add
  map_smul' := h.map_smul
@[simp] theorem linearMap_apply (h : IsBC σ f) (x : M) : h.linearMap x = f x := rfl
protected theorem map_zero (h : IsBC σ f) : f 0 = 0 := map_zero h.linearMap
theorem induction (h : IsBC σ f) (motive : N → Prop)
    (smul : ∀ (s : S) x, motive (s • f x))
    (add : ∀ x y, motive x → motive y → motive (x + y)) (y : N) : motive y := by
  let := σ.toAlgebra
  have h' : IsBC (algebraMap R S) f := h
  obtain ⟨z, rfl⟩ := h'.equiv.surjective y
  induction z with
  | zero => rw [map_zero]; simpa using smul 0 0
  | tmul s x => rw [equiv_tmul]; exact smul s x
  | add _ _ ih jh => rw [map_add]; exact add _ _ ih jh
theorem span_range (h : IsBC σ f) :
    Submodule.span S (Set.range f) = ⊤ := by
  refine top_unique (fun y hy => ?_)
  clear hy
  induction y using h.induction with
  | smul s x => exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  | add _ _ hu hv => exact Submodule.add_mem _ hu hv
theorem ext {P : Type*} [AddCommMonoid P] [Module T P]
    {τ : S →+* T} (h : IsBC σ f) {u v : N →ₛₗ[τ] P}
    (hEq : ∀ x, u (f x) = v (f x)) : u = v := by
  ext y
  induction y using h.induction with
  | smul => rw [u.map_smulₛₗ, v.map_smulₛₗ, hEq]
  | add _ _ ih jh => rw [map_add, map_add, ih, jh]
section Lift
variable {P : Type*} [AddCommMonoid P] [Module S P]
theorem exists_lift (h : IsBC σ f) (g : M →ₛₗ[σ] P) :
    ∃ u : N →ₗ[S] P, ∀ x, u (f x) = g x := by
  let := σ.toAlgebra
  let := Module.compHom N σ
  let := Module.compHom P σ
  have : IsScalarTower R S N := IsScalarTower.of_compHom R S N
  have : IsScalarTower R S P := IsScalarTower.of_compHom R S P
  let f' : M →ₗ[R] N := ⟨⟨f, h.map_add⟩, h.map_smul⟩
  let g' : M →ₗ[R] P := ⟨⟨g, map_add g⟩, g.map_smulₛₗ⟩
  have bc : IsBaseChange S f' := isBaseChange (f := f') h
  exact ⟨bc.lift g', bc.lift_eq g'⟩
public def lift (h : IsBC σ f) (g : M →ₛₗ[σ] P) : N →ₗ[S] P :=
  (h.exists_lift g).choose
@[simp] theorem lift_apply (h : IsBC σ f) (g : M →ₛₗ[σ] P) (x : M) :
    h.lift g (f x) = g x :=
  (h.exists_lift g).choose_spec x
end Lift
section LiftSemi
variable {P : Type*} [AddCommMonoid P] [Module T P]
theorem exists_liftₛₗ (h : IsBC σ f) (τ : S →+* T) (g : M →ₛₗ[τ.comp σ] P) :
    ∃ u : N →ₛₗ[τ] P, ∀ x, u (f x) = g x := by
  let := Module.compHom P τ
  let g' : M →ₛₗ[σ] P := ⟨⟨g, map_add g⟩, g.map_smulₛₗ⟩
  obtain ⟨u, hu⟩ := h.exists_lift g'
  exact ⟨⟨⟨u, map_add u⟩, u.map_smulₛₗ⟩, hu⟩
public def liftₛₗ (h : IsBC σ f) (τ : S →+* T) (g : M →ₛₗ[τ.comp σ] P) : N →ₛₗ[τ] P :=
  (h.exists_liftₛₗ τ g).choose
@[simp] theorem liftₛₗ_apply (h : IsBC σ f) (τ : S →+* T) (g : M →ₛₗ[τ.comp σ] P) (x : M) :
    h.liftₛₗ τ g (f x) = g x :=
  (h.exists_liftₛₗ τ g).choose_spec x
end LiftSemi
theorem of_lift_unique {S : Type u} [CommSemiring S] {σ : R →+* S}
    {M : Type v} [AddCommMonoid M] [Module R M]
    {N : Type w} [AddCommMonoid N] [Module S N] (f : M →ₛₗ[σ] N)
    (h : ∀ (P : Type (max u v w)) [AddCommMonoid P] [Module S P] (g : M →ₛₗ[σ] P),
      ∃! u : N →ₗ[S] P, ∀ x, u (f x) = g x) :
    IsBC σ f := by
  let := σ.toAlgebra
  let := Module.compHom N σ
  have : IsScalarTower R S N := IsScalarTower.of_compHom R S N
  let f' : M →ₗ[R] N := ⟨⟨f, map_add f⟩, f.map_smulₛₗ⟩
  change IsBC (algebraMap R S) f'
  apply IsBaseChange.isBC
  apply IsBaseChange.of_lift_unique
  intro P _ _ _ _ g
  let g' : M →ₛₗ[σ] P := ⟨⟨g, map_add g⟩, fun r x =>
    (g.map_smul r x).trans (IsScalarTower.algebraMap_smul S _ _).symm⟩
  obtain ⟨u, hu, huniq⟩ := h P g'
  exact ⟨u, LinearMap.ext hu, fun _ e => huniq _ (DFunLike.congr_fun e)⟩
theorem congr {g : M → N} {τ : R →+* S} (h : IsBC σ f) (e : σ = τ)
    (he : ∀ x, f x = g x) : IsBC τ g := by
  rw [← e, ← funext he]
  exact h
section Comp
variable {P : Type*} [AddCommMonoid P] [Module T P]
variable {τ : S →+* T}
theorem comp {g : N → P} (hg : IsBC τ g) (hf : IsBC σ f) :
    IsBC (τ.comp σ) (fun x => g (f x)) := by
  have : RingHomCompTriple σ τ (τ.comp σ) := ⟨rfl⟩
  let F : M →ₛₗ[τ.comp σ] P := hg.linearMap.comp hf.linearMap
  apply of_lift_unique F
  intro Q _ _ k
  obtain ⟨a, ha⟩ := hf.exists_liftₛₗ τ k
  obtain ⟨b, hb⟩ := hg.exists_lift a
  refine ⟨b, fun x => (hb (f x)).trans (ha x), fun c hc => ?_⟩
  refine hg.ext fun y => ?_
  have eq : c.comp hg.linearMap = a := hf.ext fun x => (hc x).trans (ha x).symm
  exact (DFunLike.congr_fun eq y).trans (hb y).symm
theorem of_comp (hf : IsBC σ f) (g : N →ₛₗ[τ] P)
    (h : IsBC (τ.comp σ) (fun x => g (f x))) : IsBC τ g := by
  have : RingHomCompTriple σ τ (τ.comp σ) := ⟨rfl⟩
  apply of_lift_unique
  intro Q _ _ k
  obtain ⟨a, ha⟩ := h.exists_lift (k.comp hf.linearMap)
  have e : a.comp g = k := hf.ext ha
  refine ⟨a, DFunLike.congr_fun e, fun b hb => ?_⟩
  exact h.ext fun x => (hb (f x)).trans (ha x).symm
theorem comp_iff (hf : IsBC σ f) (g : N →ₛₗ[τ] P) :
    IsBC (τ.comp σ) (fun x => g (f x)) ↔ IsBC τ g :=
  ⟨of_comp hf g, fun h => h.comp hf⟩
end Comp
theorem ringHom (σ : R →+* S) : IsBC σ σ := by
  let := σ.toAlgebra
  exact (IsBaseChange.linearMap R S).isBC
theorem tensor (R S M : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]
    [AddCommMonoid M] [Module R M] :
    IsBC (algebraMap R S) (TensorProduct.mk R S M 1) :=
  (TensorProduct.isBaseChange R M S).isBC
theorem surjective (h : IsBC σ f) (hσ : Function.Surjective σ) :
    Function.Surjective f := by
  intro y
  induction y using h.induction with
  | smul s x => obtain ⟨r, rfl⟩ := hσ s; exact ⟨_, h.map_smul r x⟩
  | add _ _ ih jh =>
    obtain ⟨x, rfl⟩ := ih
    obtain ⟨y, rfl⟩ := jh
    exact ⟨_, h.map_add x y⟩
theorem bijective (h : IsBC σ f) (hσ : Function.Bijective σ) :
    Function.Bijective f := by
  let e := RingEquiv.ofBijective σ hσ
  let τ := e.symm.toRingHom
  let g : M →ₛₗ[τ.comp σ] M := ⟨⟨id, fun _ _ => rfl⟩, fun r x =>
    congrArg (· • x) (e.symm_apply_apply r).symm⟩
  obtain ⟨u, hu⟩ := h.exists_liftₛₗ τ g
  have hu' : Function.LeftInverse u f := hu
  exact ⟨hu'.injective, h.surjective hσ.2⟩
theorem of_bijective (f : M →ₛₗ[σ] N) (hσ : Function.Surjective σ)
    (hf : Function.Bijective f) : IsBC σ f := by
  apply of_lift_unique
  intro P _ _ g
  let e := Equiv.ofBijective f hf
  let u : N → P := fun y => g (e.symm y)
  have hu (x : M) : u (f x) = g x := congrArg g (e.symm_apply_apply x)
  let U : N →ₗ[S] P := {
    toFun := u
    map_add' := by
      rintro x y
      obtain ⟨x, rfl⟩ := hf.2 x
      obtain ⟨y, rfl⟩ := hf.2 y
      rw [← map_add, hu, hu, hu, map_add]
    map_smul' := by
      intro s y
      obtain ⟨r, rfl⟩ := hσ s
      obtain ⟨x, rfl⟩ := hf.2 y
      change u (σ r • f x) = σ r • u (f x)
      rw [← f.map_smulₛₗ, hu, hu, g.map_smulₛₗ]
  }
  refine ⟨U, hu, fun v hv => LinearMap.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hf.2 y
  exact (hv x).trans (hu x).symm
theorem iff_bijective (f : M →ₛₗ[σ] N) (hσ : Function.Bijective σ) :
    IsBC σ f ↔ Function.Bijective f :=
  ⟨fun h => h.bijective hσ, of_bijective f hσ.2⟩
theorem iff_bijective_id {P : Type*} [AddCommMonoid P] [Module R P] (f : M →ₗ[R] P) :
    IsBC (RingHom.id R) f ↔ Function.Bijective f :=
  iff_bijective _ Function.bijective_id
protected theorem id :
    IsBC (RingHom.id R) (fun x : M => x) :=
  (iff_bijective_id LinearMap.id).mpr Function.bijective_id
theorem of_linearEquiv {P : Type*} [AddCommMonoid P] [Module R P] (e : M ≃ₗ[R] P) :
    IsBC (RingHom.id R) e :=
  (iff_bijective_id e.toLinearMap).mpr e.bijective
theorem iff_lift_bijective {P : Type*} [AddCommMonoid P] [Module S P]
    (h : IsBC σ f) (g : M →ₛₗ[σ] P) :
    IsBC σ g ↔ Function.Bijective (h.lift g) := by
  rw [← iff_bijective_id, ← h.comp_iff]
  simp
section LiftEquiv
variable {P : Type*} [AddCommMonoid P] [Module S P] {g : M → P}
public def liftEquiv (h : IsBC σ f) (h' : IsBC σ g) : N ≃ₗ[S] P :=
  LinearEquiv.ofBijective _ ((h.iff_lift_bijective h'.linearMap).mp h')
@[simp] theorem liftEquiv_apply (h : IsBC σ f) (h' : IsBC σ g) (x : M) :
    h.liftEquiv h' (f x) = g x :=
  h.lift_apply _ _
@[simp] theorem liftEquiv_symm_apply (h : IsBC σ f) (h' : IsBC σ g) (x : M) :
    (h.liftEquiv h').symm (g x) = f x := by
  rw [← h.liftEquiv_apply h' x, LinearEquiv.symm_apply_apply]
end LiftEquiv
end IsBC
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeExact ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.IsBC
open Function TensorProduct
variable {R S : Type*} [CommRing R] [CommRing S]
variable {M₁ M₂ M₃ M₄ M₅ : Type*} {N₁ N₂ N₃ N₄ N₅ : Type*}
variable [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃] [AddCommGroup M₄] [AddCommGroup M₅]
variable [AddCommGroup N₁] [AddCommGroup N₂] [AddCommGroup N₃] [AddCommGroup N₄] [AddCommGroup N₅]
variable [Module R M₁] [Module R M₂] [Module R M₃] [Module R M₄] [Module R M₅]
variable [Module S N₁] [Module S N₂] [Module S N₃] [Module S N₄] [Module S N₅]
section Algebra
variable [Algebra R S]
private def extend (f : M₁ →ₛₗ[algebraMap R S] N₁) : S ⊗[R] M₁ →ₗ[S] N₁ :=
  (tensor R S M₁).lift f
private theorem iff_extend (f : M₁ →ₛₗ[algebraMap R S] N₁) :
    IsBC (algebraMap R S) f ↔ Bijective (extend f) :=
  (tensor R S M₁).iff_lift_bijective f
private theorem extend_square {i₁ : M₁ →ₛₗ[algebraMap R S] N₁}
    {i₂ : M₂ →ₛₗ[algebraMap R S] N₂}
    {f₁ : M₁ →ₗ[R] M₂} {g₁ : N₁ →ₗ[S] N₂} (comm : ∀ x, g₁ (i₁ x) = i₂ (f₁ x)) :
    g₁.comp (extend i₁) = (extend i₂).comp (f₁.baseChange S) := by
  apply (tensor R S M₁).ext
  intro x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mk_apply, LinearMap.baseChange_tmul]
  simpa only [extend, ← mk_apply, lift_apply] using comm x
end Algebra
variable {σ : R →+* S}
section
variable (f₁ : M₁ →ₗ[R] M₂) (f₂ : M₂ →ₗ[R] M₃) (f₃ : M₃ →ₗ[R] M₄) (f₄ : M₄ →ₗ[R] M₅)
variable (g₁ : N₁ →ₗ[S] N₂) (g₂ : N₂ →ₗ[S] N₃) (g₃ : N₃ →ₗ[S] N₄) (g₄ : N₄ →ₗ[S] N₅)
variable (i₁ : M₁ →ₛₗ[σ] N₁) (i₂ : M₂ →ₛₗ[σ] N₂) (i₃ : M₃ →ₛₗ[σ] N₃)
variable (i₄ : M₄ →ₛₗ[σ] N₄) (i₅ : M₅ →ₛₗ[σ] N₅)
theorem five (hσ : σ.Flat)
    (sq₁ : ∀ x, g₁ (i₁ x) = i₂ (f₁ x)) (sq₂ : ∀ x, g₂ (i₂ x) = i₃ (f₂ x))
    (sq₃ : ∀ x, g₃ (i₃ x) = i₄ (f₃ x)) (sq₄ : ∀ x, g₄ (i₄ x) = i₅ (f₄ x))
    (u₁ : Exact f₁ f₂) (u₂ : Exact f₂ f₃) (u₃ : Exact f₃ f₄)
    (v₁ : Exact g₁ g₂) (v₂ : Exact g₂ g₃) (v₃ : Exact g₃ g₄)
    (bc₁ : IsBC σ i₁) (bc₂ : IsBC σ i₂) (bc₄ : IsBC σ i₄) (bc₅ : IsBC σ i₅) :
    IsBC σ i₃ := by
  let := σ.toAlgebra
  have : Module.Flat R S := hσ
  apply (iff_extend i₃).mpr
  exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (f₁.baseChange S) (f₂.baseChange S) (f₃.baseChange S) (f₄.baseChange S) g₁ g₂ g₃ g₄
    (extend i₁) (extend i₂) (extend i₃) (extend i₄) (extend i₅)
    (extend_square sq₁) (extend_square sq₂) (extend_square sq₃) (extend_square sq₄)
    (Module.Flat.lTensor_exact S u₁)
    (Module.Flat.lTensor_exact S u₂)
    (Module.Flat.lTensor_exact S u₃) v₁ v₂ v₃
    ((iff_extend i₁).mp bc₁).2 ((iff_extend i₂).mp bc₂) ((iff_extend i₄).mp bc₄)
    ((iff_extend i₅).mp bc₅).1
theorem of_right_exact
    (sq₁ : ∀ x, g₁ (i₁ x) = i₂ (f₁ x)) (sq₂ : ∀ x, g₂ (i₂ x) = i₃ (f₂ x))
    (u : Exact f₁ f₂) (su : Surjective f₂) (v : Exact g₁ g₂) (sv : Surjective g₂)
    (bc₁ : IsBC σ i₁) (bc₂ : IsBC σ i₂) :
    IsBC σ i₃ := by
  let := σ.toAlgebra
  apply (iff_extend i₃).mpr
  exact LinearMap.bijective_of_surjective_of_bijective_of_right_exact
    (f₁.baseChange S) (f₂.baseChange S) g₁ g₂
    (extend i₁) (extend i₂) (extend i₃)
    (extend_square sq₁) (extend_square sq₂) (lTensor_exact S u su) v
    ((iff_extend i₁).mp bc₁).2 ((iff_extend i₂).mp bc₂)
    (LinearMap.baseChange_surjective S su) sv
theorem of_left_exact (hσ : σ.Flat)
    (sq₁ : ∀ x, g₁ (i₁ x) = i₂ (f₁ x)) (sq₂ : ∀ x, g₂ (i₂ x) = i₃ (f₂ x))
    (u : Exact f₁ f₂) (iu : Injective f₁) (v : Exact g₁ g₂) (iv : Injective g₁)
    (bc₂ : IsBC σ i₂) (bc₃ : IsBC σ i₃) :
    IsBC σ i₁ := by
  let := σ.toAlgebra
  have : Module.Flat R S := hσ
  apply (iff_extend i₁).mpr
  exact LinearMap.bijective_of_bijective_of_injective_of_left_exact
    (f₁.baseChange S) (f₂.baseChange S) g₁ g₂
    (extend i₁) (extend i₂) (extend i₃)
    (extend_square sq₁) (extend_square sq₂) (Module.Flat.lTensor_exact S u) v
    ((iff_extend i₂).mp bc₂) ((iff_extend i₃).mp bc₃).1
    (Module.Flat.lTensor_preserves_injective_linearMap f₁ iu) iv
end
section
variable (f₁ : M₁ →ₗ[R] M₂) (f₂ : M₂ →ₗ[R] M₃)
variable (g₁ : N₁ →ₗ[S] N₂) (g₂ : N₂ →ₗ[S] N₃)
variable {i₁ : M₁ → N₁} {i₂ : M₂ → N₂} {i₃ : M₃ → N₃}
theorem map_exact_or
    (bc₁ : IsBC σ i₁) (bc₂ : IsBC σ i₂) (bc₃ : IsBC σ i₃)
    (sq₁ : ∀ x, g₁ (i₁ x) = i₂ (f₁ x)) (sq₂ : ∀ x, g₂ (i₂ x) = i₃ (f₂ x))
    (u : Exact f₁ f₂) (h : Surjective f₂ ∨ σ.Flat) :
    Exact g₁ g₂ := by
  let := σ.toAlgebra
  apply (LinearMap.exact_iff_of_surjective_of_bijective_of_injective
    (f₁.baseChange S) (f₂.baseChange S) g₁ g₂
    (extend bc₁.linearMap) (extend bc₂.linearMap) (extend bc₃.linearMap)
    (extend_square sq₁) (extend_square sq₂)
    ((iff_extend bc₁.linearMap).mp bc₁).2
    ((iff_extend bc₂.linearMap).mp bc₂)
    ((iff_extend bc₃.linearMap).mp bc₃).1).mp
  rcases h with hs | hσ
  · exact lTensor_exact S u hs
  · have : Module.Flat R S := hσ
    exact Module.Flat.lTensor_exact S u
theorem map_surjective (bc₂ : IsBC σ i₂)
    (sq : ∀ x, g₁ (i₁ x) = i₂ (f₁ x)) (h : Surjective f₁) :
    Surjective g₁ := by
  intro y
  induction y using bc₂.induction with
  | smul s x =>
    obtain ⟨x, rfl⟩ := h x
    exact ⟨s • i₁ x, by rw [map_smul, sq]⟩
  | add _ _ ih jh =>
    obtain ⟨a, rfl⟩ := ih
    obtain ⟨b, rfl⟩ := jh
    exact ⟨_, map_add g₁ a b⟩
theorem map_injective (bc₁ : IsBC σ i₁) (bc₂ : IsBC σ i₂)
    (sq : ∀ x, g₁ (i₁ x) = i₂ (f₁ x)) (h : Injective f₁) (hσ : σ.Flat) :
    Injective g₁ := by
  let := σ.toAlgebra
  have : Module.Flat R S := hσ
  have sq' := extend_square (i₁ := bc₁.linearMap) (i₂ := bc₂.linearMap) (f₁ := f₁)
    (g₁ := g₁) sq
  intro x y hxy
  obtain ⟨x, rfl⟩ := ((iff_extend bc₁.linearMap).mp bc₁).2 x
  obtain ⟨y, rfl⟩ := ((iff_extend bc₁.linearMap).mp bc₁).2 y
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, sq'] at hxy
  apply congrArg
  exact Module.Flat.lTensor_preserves_injective_linearMap f₁ h
    (((iff_extend bc₂.linearMap).mp bc₂).1 hxy)
end
section Basis
variable {ι : Type*} {i : M₁ → N₁}
public def basis (h : IsBC σ i) (b : Module.Basis ι R M₁) : Module.Basis ι S N₁ :=
  letI := σ.toAlgebra
  (b.baseChange S).map (equiv (show IsBC (algebraMap R S) i from h))
@[simp] theorem basis_apply (h : IsBC σ i) (b : Module.Basis ι R M₁) (j : ι) :
    h.basis b j = i (b j) := by
  let := σ.toAlgebra
  have H : IsBC (algebraMap R S) i := h
  change (b.baseChange S).map H.equiv j = _
  simp
theorem of_basis (b : Module.Basis ι R M₁) (c : Module.Basis ι S N₁)
    (i : M₁ →ₛₗ[σ] N₁) (h : ∀ j, i (b j) = c j) : IsBC σ i := by
  let := σ.toAlgebra
  let e := (b.baseChange S).equiv c (Equiv.refl ι)
  have heq : extend i = e.toLinearMap := by
    apply (b.baseChange S).ext
    intro j
    have he : e.toLinearMap (b.baseChange S j) = c j := Module.Basis.equiv_apply _ _ _ _
    rw [he, Module.Basis.baseChange_apply, ← h]
    exact (tensor R S M₁).lift_apply i _
  apply (iff_extend i).mpr
  rw [heq]
  exact e.bijective
theorem finsupp (σ : R →+* S) (ι : Type*) :
    IsBC σ (Finsupp.mapRange (α := ι) σ (map_zero σ)) := by
  let f : R →ₛₗ[σ] S := (ringHom σ).linearMap
  apply of_basis Finsupp.basisSingleOne Finsupp.basisSingleOne (Finsupp.mapRange.linearMap f)
  intro j
  simp [f]
theorem span (h : IsBC σ i) (b : ι → M₁)
    (hb : Submodule.span R (Set.range b) = ⊤) :
    Submodule.span S (Set.range (fun j => i (b j))) = ⊤ := by
  let L := Submodule.span S (Set.range (fun j => i (b j)))
  have : (⊤ : Submodule R M₁) ≤ L.comap h.linearMap := by
    rw [← hb]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact Submodule.mem_comap.mpr (Submodule.subset_span ⟨j, rfl⟩)
  apply top_unique
  rw [← h.span_range]
  apply Submodule.span_le.mpr
  rintro _ ⟨x, rfl⟩
  exact this (show x ∈ (⊤ : Submodule R M₁) from trivial)
theorem finite [Module.Finite R M₁] (h : IsBC σ i) : Module.Finite S N₁ := by
  let := σ.toAlgebra
  have H : IsBC (algebraMap R S) i := h
  exact Module.Finite.equiv H.equiv
theorem flat [Module.Flat R M₁] (h : IsBC σ i) : Module.Flat S N₁ := by
  let := σ.toAlgebra
  have H : IsBC (algebraMap R S) i := h
  exact Module.Flat.of_linearEquiv H.equiv.symm
theorem pi [Finite ι] {M N : ι → Type*}
    [∀ j, AddCommGroup (M j)] [∀ j, Module R (M j)]
    [∀ j, AddCommGroup (N j)] [∀ j, Module S (N j)]
    {f : ∀ j, M j → N j} (h : ∀ j, IsBC σ (f j)) :
    IsBC σ (fun (x : ∀ j, M j) j => f j (x j)) := by
  classical
  let := Fintype.ofFinite ι
  let := σ.toAlgebra
  have H : ∀ j, IsBC (algebraMap R S) (f j) := h
  apply of_equiv ((piRight R S S M).trans (LinearEquiv.piCongrRight (fun j => (H j).equiv)))
  intro x
  ext j
  simp [piRight_apply]
theorem prod {i' : M₂ → N₂} (h : IsBC σ i) (h' : IsBC σ i') :
    IsBC σ (fun x : M₁ × M₂ => (i x.1, i' x.2)) := by
  let := σ.toAlgebra
  have H : IsBC (algebraMap R S) i := h
  have H' : IsBC (algebraMap R S) i' := h'
  apply of_equiv ((prodRight R S S M₁ M₂).trans (H.equiv.prodCongr H'.equiv))
  intro x
  simp
theorem of_subsingleton [Subsingleton M₁] [Subsingleton N₁] (σ : R →+* S) (i : M₁ → N₁) :
    IsBC σ i := by
  let := σ.toAlgebra
  exact of_equiv (LinearEquiv.ofBijective 0
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩)
    (fun _ => Subsingleton.elim _ _)
end Basis
end OAI.NumberTheory.Transcendence.IsBC
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.LinearAlgebra.SpanMap ===
section
section
noncomputable section
namespace Submodule
variable {R S T : Type*} [Semiring R] [Semiring S] [Semiring T]
variable {M : Type*} [AddCommMonoid M] [Module R M]
variable {N : Type*} [AddCommMonoid N] [Module S N]
variable {P : Type*} [AddCommMonoid P] [Module T P]
variable {σ : R →+* S} {τ : S →+* T}
public def spanMap (f : M →ₛₗ[σ] N) (p : Submodule R M) : Submodule S N :=
  span S (f '' p)
lemma mem_spanMap_of_mem (f : M →ₛₗ[σ] N) {p : Submodule R M} {x} (hx : x ∈ p) :
    f x ∈ p.spanMap f :=
  subset_span ⟨x, hx, rfl⟩
lemma spanMap_le_iff_le_comap {f : M →ₛₗ[σ] N} {p : Submodule R M} {q : Submodule S N} :
    p.spanMap f ≤ q ↔ p ≤ q.comap f :=
  span_le.trans Set.image_subset_iff
lemma gc_spanMap_comap (f : M →ₛₗ[σ] N) :
    GaloisConnection (spanMap f) (comap f) :=
  fun _ _ => spanMap_le_iff_le_comap
variable (f : M →ₛₗ[σ] N)
lemma spanMap_eq_map [RingHomSurjective σ] (p : Submodule R M) :
    p.spanMap f = p.map f :=
  eq_of_forall_ge_iff fun _ => by rw [spanMap_le_iff_le_comap, map_le_iff_le_comap]
lemma spanMap_id (p : Submodule R M) : p.spanMap LinearMap.id = p := by
  rw [spanMap_eq_map, map_id]
lemma spanMap_mono : Monotone (spanMap f) :=
  (gc_spanMap_comap f).monotone_l
@[simp]
lemma spanMap_bot : spanMap f ⊥ = ⊥ :=
  (gc_spanMap_comap f).l_bot
lemma spanMap_sup (p q : Submodule R M) :
    (p ⊔ q).spanMap f = p.spanMap f ⊔ q.spanMap f :=
  (gc_spanMap_comap f).l_sup
lemma spanMap_iSup {ι : Sort*} (p : ι → Submodule R M) :
    (⨆ i, p i).spanMap f = ⨆ i, (p i).spanMap f :=
  (gc_spanMap_comap f).l_iSup
lemma spanMap_top :
    spanMap f ⊤ = span S (Set.range f) := by
  exact congrArg (span S) (Set.image_univ (f := f))
lemma spanMap_span (s : Set M) :
    (span R s).spanMap f = span S (f '' s) :=
  eq_of_forall_ge_iff fun _ => by
    rw [spanMap_le_iff_le_comap, span_le, span_le, Set.image_subset_iff]; rfl
lemma spanMap_span_range {ι : Sort*} (v : ι → M) :
    (span R (Set.range v)).spanMap f = span S (Set.range (f ∘ v)) := by
  rw [spanMap_span, Set.range_comp]
lemma spanMap_spanMap {ρ : R →+* T} [RingHomCompTriple σ τ ρ] (g : N →ₛₗ[τ] P)
    (p : Submodule R M) :
    (p.spanMap f).spanMap g = p.spanMap (g.comp f) :=
  eq_of_forall_ge_iff fun _ => by
    rw [spanMap_le_iff_le_comap, spanMap_le_iff_le_comap, spanMap_le_iff_le_comap]
    rfl
variable {f}
lemma spanMap_map
    {M' : Type*} [AddCommMonoid M'] [Module R M']
    {N' : Type*} [AddCommMonoid N'] [Module S N']
    {g : M' →ₛₗ[σ] N'} {a : M →ₗ[R] M'} {a' : N →ₗ[S] N'}
    (hs : ∀ x, a' (f x) = g (a x)) (p : Submodule R M) :
    (p.map a).spanMap g = (p.spanMap f).map a' := by
  rw [← spanMap_eq_map, ← spanMap_eq_map a', spanMap_spanMap, spanMap_spanMap]
  rw [show a'.comp f = g.comp a from LinearMap.ext hs]
end Submodule
namespace OAI.NumberTheory.Transcendence.IsBC
open Function Submodule
open scoped TensorProduct
section
variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable {M : Type*} [AddCommMonoid M] [Module R M]
variable {N : Type*} [AddCommMonoid N] [Module S N]
variable {σ : R →+* S} {f : M →ₛₗ[σ] N}
lemma spanMap_top (h : IsBC σ f) :
    Submodule.spanMap f ⊤ = ⊤ := by
  rw [Submodule.spanMap_top, h.span_range]
variable [Algebra R S] {f : M → N}
lemma _root_.Submodule.baseChange_eq_spanMap (p : Submodule R M) :
    p.baseChange S = p.spanMap (IsBC.tensor R S M).linearMap :=
  baseChange_eq_span S p
lemma map_baseChange (h : IsBC (algebraMap R S) f) (p : Submodule R M) :
    (p.baseChange S).map h.equiv.toLinearMap = p.spanMap h.linearMap := by
  rw [baseChange_eq_spanMap, ← spanMap_eq_map, spanMap_spanMap]
  congr 1
  exact LinearMap.ext h.equiv_apply
public def extract (h : IsBC (algebraMap R S) f) (l : S →ₗ[R] R) : N →+ M :=
  let g := (TensorProduct.lid R M).toLinearMap.comp (l.rTensor M)
  g.toAddMonoidHom.comp h.equiv.symm.toLinearMap.toAddMonoidHom
lemma extract_smul_apply (h : IsBC (algebraMap R S) f) (l : S →ₗ[R] R) (s : S) (x : M) :
    h.extract l (s • f x) = l s • x := by
  change (TensorProduct.lid R M) ((l.rTensor M) (h.equiv.symm (s • f x))) = _
  rw [← h.equiv_tmul, LinearEquiv.symm_apply_apply]
  rfl
lemma extract_apply_apply (h : IsBC (algebraMap R S) f) (l : S →ₗ[R] R) (x : M) :
    h.extract l (f x) = l 1 • x := by
  simpa only [one_smul] using h.extract_smul_apply l 1 x
lemma sum_extract (h : IsBC (algebraMap R S) f)
    {ι : Type*} (b : Module.Basis ι R S) (y : N) :
    ∃ t : Finset ι, ∀ u : Finset ι, t ⊆ u →
      (∑ i ∈ u, b i • f (h.extract (b.coord i) y)) = y := by
  classical
  induction y using h.induction with
  | smul s x =>
    refine ⟨(b.repr s).support, fun u hu => ?_⟩
    simp only [extract_smul_apply, h.map_smul, smul_smul, ← Algebra.commutes,
      ← Algebra.smul_def,
      ← Finset.sum_smul]
    have hs : (∑ i ∈ (b.repr s).support, (b.coord i s) • b i) = s :=
      b.linearCombination_repr s
    rw [← Finset.sum_subset hu, hs]
    intro i _ hi
    change (b.repr s i) • b i = 0
    rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
  | add y z ih jh =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨t', ht'⟩ := jh
    refine ⟨t ∪ t', fun u hu => ?_⟩
    obtain ⟨h₁, h₂⟩ := Finset.union_subset_iff.mp hu
    simp only [_root_.map_add, h.map_add, smul_add, Finset.sum_add_distrib, ht u h₁, ht' u h₂]
lemma extract_natural (h : IsBC (algebraMap R S) f)
    {M' : Type*} [AddCommMonoid M'] [Module R M']
    {N' : Type*} [AddCommMonoid N'] [Module S N']
    {g : M' → N'} (h' : IsBC (algebraMap R S) g)
    {a : M →ₗ[R] M'} {a' : N →ₗ[S] N'} (hs : ∀ x, a' (f x) = g (a x))
    (l : S →ₗ[R] R) (y : N) :
    h'.extract l (a' y) = a (h.extract l y) := by
  induction y using h.induction with
  | smul s x => rw [_root_.map_smul, hs, extract_smul_apply, extract_smul_apply,
      _root_.map_smul]
  | add _ _ ih jh => simp only [_root_.map_add, ih, jh]
variable {f : M →ₛₗ[algebraMap R S] N}
lemma extract_mem (h : IsBC (algebraMap R S) f)
    {p : Submodule R M} {y : N} (hy : y ∈ p.spanMap f)
    (l : S →ₗ[R] R) :
    h.extract l y ∈ p := by
  suffices ∀ s : S, h.extract l (s • y) ∈ p from (one_smul S y ▸ this 1)
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    intro s
    rw [extract_smul_apply]
    exact p.smul_mem _ hx
  | zero => simp
  | add _ _ _ _ ih jh =>
    intro s
    rw [smul_add, _root_.map_add]
    exact p.add_mem (ih s) (jh s)
  | smul _ _ _ ih =>
    intro s
    rw [smul_smul]
    exact ih _
lemma mem_spanMap_iff [Module.Free R S] (h : IsBC (algebraMap R S) f)
    {p : Submodule R M} {y : N} :
    y ∈ p.spanMap f ↔ ∀ l : S →ₗ[R] R, h.extract l y ∈ p := by
  refine ⟨fun hy => h.extract_mem hy, fun hx => ?_⟩
  obtain ⟨t, ht⟩ := h.sum_extract (Module.Free.chooseBasis R S) y
  rw [← ht t le_rfl]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (mem_spanMap_of_mem _ (hx _))
end
section
variable {K L : Type*} [Field K] [Field L]
variable {M : Type*} [AddCommGroup M] [Module K M]
variable {N : Type*} [AddCommGroup N] [Module L N]
variable {σ : K →+* L} {f : M →ₛₗ[σ] N}
lemma apply_mem_spanMap_iff (h : IsBC σ f) {p : Submodule K M} {x : M} :
    f x ∈ p.spanMap f ↔ x ∈ p := by
  refine ⟨fun hx => ?_, mem_spanMap_of_mem f⟩
  let := σ.toAlgebra
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  have ex := h.extract_mem hx l
  rwa [extract_apply_apply, hl, one_smul] at ex
lemma comap_spanMap (h : IsBC σ f) (p : Submodule K M) :
    (p.spanMap f).comap f = p := by
  ext; rw [mem_comap, h.apply_mem_spanMap_iff]
lemma spanMap_injective (h : IsBC σ f) : Injective (spanMap f) :=
  LeftInverse.injective h.comap_spanMap
lemma spanMap_le_spanMap_iff (h : IsBC σ f) {p q : Submodule K M} :
    p.spanMap f ≤ q.spanMap f ↔ p ≤ q := by
  rw [spanMap_le_iff_le_comap, h.comap_spanMap]
lemma field_injective {f : M → N} (h : IsBC σ f) : Injective f := by
  have h' : IsBC σ h.linearMap := h
  rw [show f = (h.linearMap : M → N) from rfl, injective_iff_map_eq_zero]
  intro x hx
  rw [← mem_bot K, ← h'.apply_mem_spanMap_iff, hx]
  exact Submodule.zero_mem _
lemma spanMap_inf (h : IsBC σ f) (p q : Submodule K M) :
    (p ⊓ q).spanMap f = p.spanMap f ⊓ q.spanMap f := by
  let := σ.toAlgebra
  ext
  simp only [h.mem_spanMap_iff, mem_inf, forall_and]
lemma spanMap_iInf (h : IsBC σ f) {ι : Sort*} (p : ι → Submodule K M) :
    (⨅ i, p i).spanMap f = ⨅ i, (p i).spanMap f := by
  let := σ.toAlgebra
  ext
  simp only [h.mem_spanMap_iff, mem_iInf]
  exact forall_comm
variable {M' : Type*} [AddCommGroup M'] [Module K M']
variable {N' : Type*} [AddCommGroup N'] [Module L N']
variable {g : M' →ₛₗ[σ] N'}
variable {a : M →ₗ[K] M'} {a' : N →ₗ[L] N'}
lemma spanMap_comap (h : IsBC σ f) (h' : IsBC σ g)
    (hs : ∀ x, a' (f x) = g (a x)) (p : Submodule K M') :
    (p.comap a).spanMap f = (p.spanMap g).comap a' := by
  let := σ.toAlgebra
  ext
  simp only [h.mem_spanMap_iff, h'.mem_spanMap_iff, mem_comap,
    h.extract_natural h' hs]
lemma spanMap_range (h : IsBC σ f)
    (hs : ∀ x, a' (f x) = g (a x)) :
    (LinearMap.range a).spanMap g = LinearMap.range a' := by
  rw [← Submodule.map_top, spanMap_map hs, h.spanMap_top, Submodule.map_top]
lemma spanMap_ker (h : IsBC σ f) (h' : IsBC σ g)
    (hs : ∀ x, a' (f x) = g (a x)) :
    (LinearMap.ker a).spanMap f = LinearMap.ker a' := by
  rw [← comap_bot, h.spanMap_comap h' hs, spanMap_bot, comap_bot]
lemma restrict_iff_spanMap (h : IsBC σ f) {p : Submodule K M} {q : Submodule L N}
    (hf : ∀ x ∈ p, f x ∈ q) :
    IsBC σ (f.restrict hf) ↔ p.spanMap f = q := by
  constructor
  · intro h'
    simpa only [range_subtype] using
      h'.spanMap_range (g := f) (a := p.subtype) (a' := q.subtype) (fun _ => rfl)
  rintro rfl
  obtain ⟨r, hr⟩ := LinearMap.exists_extend (LinearMap.id (R := K) (M := p))
  apply of_lift_unique
  intro P _ _ g
  let u := (h.lift (g.comp r)).comp (p.spanMap f).subtype
  have hu (x : p) : u (f.restrict hf x) = g x := by
    change h.lift (g.comp r) (f x) = _
    rw [lift_apply]
    change g ((r.comp p.subtype) x) = _
    rw [hr]
    rfl
  refine ⟨u, hu, fun v hv => ?_⟩
  ext ⟨x, hx⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    exact (hv ⟨x, hx⟩).trans (hu ⟨x, hx⟩).symm
  | zero => exact (_root_.map_zero v).trans (_root_.map_zero u).symm
  | add x y hx hy ih jh =>
    change v (⟨x, hx⟩ + ⟨y, hy⟩) = u (⟨x, hx⟩ + ⟨y, hy⟩)
    simp [ih, jh]
  | smul s x hx ih =>
    change v (s • ⟨x, hx⟩) = u (s • ⟨x, hx⟩)
    simp [ih]
lemma restrict_spanMap (h : IsBC σ f) (p : Submodule K M) :
    IsBC σ (f.restrict (p := p) (fun _ => mem_spanMap_of_mem f)) :=
  (h.restrict_iff_spanMap _).mpr rfl
lemma apply_mem_span_image_iff {f : M → N} (h : IsBC σ f) {x} {s : Set M} :
    f x ∈ Submodule.span L (f '' s) ↔ x ∈ Submodule.span K s := by
  rw [show f = (h.linearMap : M → N) from rfl, ← spanMap_span]
  exact (show IsBC σ h.linearMap from h).apply_mem_spanMap_iff
lemma linearIndependent_comp_iff {f : M → N} (h : IsBC σ f)
    {ι : Type*} (v : ι → M) :
    LinearIndependent L (f ∘ v) ↔ LinearIndependent K v := by
  rw [linearIndependent_iff_notMem_span, linearIndependent_iff_notMem_span]
  refine forall_congr' fun i => not_congr ?_
  rw [Set.image_comp, comp_apply, h.apply_mem_span_image_iff]
lemma map_injective_iff (h : IsBC σ f) (h' : IsBC σ g)
    (hs : ∀ x, a' (f x) = g (a x)) :
    Injective a' ↔ Injective a := by
  rw [← LinearMap.ker_eq_bot, ← LinearMap.ker_eq_bot, ← h.spanMap_injective.eq_iff,
    h.spanMap_ker h' hs, spanMap_bot]
lemma map_surjective_iff (h : IsBC σ f) (h' : IsBC σ g)
    (hs : ∀ x, a' (f x) = g (a x)) :
    Surjective a' ↔ Surjective a := by
  rw [← LinearMap.range_eq_top, ← LinearMap.range_eq_top, ← h'.spanMap_injective.eq_iff,
    h.spanMap_range hs, h'.spanMap_top]
end
end OAI.NumberTheory.Transcendence.IsBC
end
end
end

namespace OAI.MT
public def M17 : Prop := OAI.NumberTheory.Transcendence.Curves.CurveCoord
end OAI.MT
namespace OMA.R_RiemannZetaValues_irrational_odd_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.MT.M17
def H2 : Prop := OAI.MT.M1 → OAI.MT.M2 → OAI.MT.M3 → OAI.MT.M4 → OAI.MT.M5 → OAI.MT.M6 → OAI.MT.M7 → OAI.MT.M8 → OAI.MT.M9 → OAI.MT.M10 → OAI.MT.M11 → OAI.MT.M12 → OAI.MT.M13 → OAI.MT.M14 → OAI.MT.M15 → OAI.MT.M16 → OAI.MT.M17 → ∀ (n : ℕ), 0 < n → ∃ x : ℝ, Irrational x ∧ riemannZeta (2 * (n : ℂ) + 1) = (x : ℂ)
theorem main : H1 → H2 → OMA.R_RiemannZetaValues_irrational_odd_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hm10 hm11 hm12 hm13 hm14 hm15 hm16 => h2 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hm10 hm11 hm12 hm13 hm14 hm15 hm16 h1
end OMA.R_RiemannZetaValues_irrational_odd_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
