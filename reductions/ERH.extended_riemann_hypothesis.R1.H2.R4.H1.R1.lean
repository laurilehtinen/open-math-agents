import OMAReductions.R_ERH_extended_riemann_hypothesis_R1_H2_R4

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, license Apache-2.0).
Shallow <=4-hypothesis reduction / proof file for site submission via POST /api/submit.
-/

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.DedekindZeta ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology NumberField
noncomputable section
public structure IsContinuation (K : Type) [Field K] [NumberField K] (g : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ g
  one_ne_zero : g 1 ≠ 0
  eqOn : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s
public def meromorphicZeta (g : ℂ → ℂ) (s : ℂ) : ℂ := g s / (s - 1)
theorem meromorphicZeta_zero_iff {g : ℂ → ℂ} {s : ℂ} (hs : s ≠ 1) :
    meromorphicZeta g s = 0 ↔ g s = 0 := by
  simp [meromorphicZeta, sub_ne_zero.mpr hs]
lemma eventually_one_lt_re : ∀ᶠ s : ℂ in 𝓝 2, 1 < s.re :=
  Complex.continuous_re.continuousAt.eventually (eventually_gt_nhds (by norm_num))
namespace IsContinuation
variable {K : Type} [Field K] [NumberField K] {f g : ℂ → ℂ} {s : ℂ}
variable (hg : IsContinuation K g)
include hg
theorem eq_of_agrees (hf : Differentiable ℂ f)
    (hf' : ∀ s : ℂ, 1 < s.re → f s = (s - 1) * dedekindZeta K s) : g = f := by
  apply AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (fun z _ ↦ hg.entire.analyticAt z)
    (fun z _ ↦ hf.analyticAt z) (z₀ := 2)
  filter_upwards [eventually_one_lt_re] with z hz
  rw [hg.eqOn z hz, hf' z hz]
theorem unique (hf : IsContinuation K f) : g = f :=
  hg.eq_of_agrees hf.entire hf.eqOn
theorem meromorphicZeta_eq (hs : 1 < s.re) :
    meromorphicZeta g s = dedekindZeta K s := by
  have hne : s ≠ 1 := by rintro rfl; simp at hs
  rw [meromorphicZeta, hg.eqOn s hs, mul_comm, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hne)]
theorem analyticAt (hs : s ≠ 1) : AnalyticAt ℂ (meromorphicZeta g) s :=
  (hg.entire.analyticAt s).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hs)
theorem meromorphicNFAt (s : ℂ) : MeromorphicNFAt (meromorphicZeta g) s := by
  rcases eq_or_ne s 1 with rfl | hs
  · exact MeromorphicNFOn.div (hg.entire.analyticAt 1)
      (analyticAt_id.sub analyticAt_const).meromorphicNFAt (Or.inr hg.one_ne_zero)
  · exact (hg.analyticAt hs).meromorphicNFAt
theorem meromorphicOn : MeromorphicOn (meromorphicZeta g) Set.univ :=
  fun s _ ↦ (hg.meromorphicNFAt s).meromorphicAt
theorem order_one : meromorphicOrderAt (meromorphicZeta g) 1 = ↑(-1 : ℤ) := by
  rw [meromorphicOrderAt_eq_int_iff (hg.meromorphicOn 1 (Set.mem_univ _))]
  refine ⟨g, hg.entire.analyticAt 1, hg.one_ne_zero, Eventually.of_forall fun z ↦ ?_⟩
  rw [meromorphicZeta, div_eq_mul_inv, mul_comm, smul_eq_mul, zpow_neg, zpow_one]
theorem order_ne_top (s : ℂ) : meromorphicOrderAt (meromorphicZeta g) s ≠ ⊤ :=
  hg.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ 1) (Set.mem_univ s) (by simp [hg.order_one])
theorem order_pos_iff : 0 < meromorphicOrderAt (meromorphicZeta g) s ↔ g s = 0 := by
  rcases eq_or_ne s 1 with rfl | hs
  · rw [hg.order_one, iff_false_intro hg.one_ne_zero]
    simp
  · rw [lt_iff_le_and_ne, and_iff_right (hg.analyticAt hs).meromorphicOrderAt_nonneg,
      ne_comm, Ne, (hg.meromorphicNFAt s).meromorphicOrderAt_eq_zero_iff,
      not_ne_iff, meromorphicZeta_zero_iff hs]
end IsContinuation
theorem dedekindZeta_meromorphicContinuation :
  ∀ (K : Type) [Field K] [NumberField K] (g : ℂ → ℂ), IsContinuation K g →
    (∀ h, IsContinuation K h → g = h) ∧
    let f := fun s : ℂ => g s / (s - 1)
    MeromorphicNFOn f Set.univ ∧
    (∀ s : ℂ, 1 < s.re → f s = dedekindZeta K s) ∧
    meromorphicOrderAt f 1 = ↑(-1 : ℤ) ∧
    (∀ s, s ≠ 1 → AnalyticAt ℂ f s) ∧
    (∀ s, 0 < meromorphicOrderAt f s ↔ g s = 0) :=
  fun _ _ _ _ hg =>
    ⟨fun _ => hg.unique, fun s _ => hg.meromorphicNFAt s, fun _ => hg.meromorphicZeta_eq,
      hg.order_one, fun _ => hg.analyticAt, fun _ => hg.order_pos_iff⟩
end
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Symmetry ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
public def ReflectsZeros (g : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → g (1 - s) = 0
public def ExistsContinuation : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ g, IsContinuation K g ∧ ReflectsZeros g
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Adelic.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
section
lemma primes_fact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩
noncomputable local instance _linst_92ea_primes_fact_1 : ∀ (p : Nat.Primes), Fact (Nat.Prime ↑p) := @_root_.OAI.NumberTheory.Transcendence.Arith.primes_fact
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

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Local.Basic ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open IsLocalRing
public def integers (K : Type*) [NormedField K] [IsUltrametricDist K] : ValuationSubring K :=
  NormedField.valuation.valuationSubring
public abbrev res (K : Type*) [NormedField K] [IsUltrametricDist K] :=
  ResidueField (integers K)
variable (p : ℕ) [Fact p.Prime]
public abbrev Qpbar := PadicAlgCl p
section IntermediateField
variable {K L M : Type*} [Field K] [NormedField L]
  [Algebra K L] [NormedField M] [NormedAlgebra L M]
  (F : IntermediateField K L)
scoped instance : NormedAlgebra F M where
  norm_smul_le x y := norm_smul_le (x : L) y
end IntermediateField
scoped instance {k K L : Type*} [NormedField k] [Field K] [NormedField L] [Algebra K L]
    [SMul k K] [NormedAlgebra k L] [IsScalarTower k K L]
    (F : IntermediateField K L) : NormedAlgebra k F where
  norm_smul_le x y := norm_smul_le x (y : L)
section IntermediateField
variable {K L : Type*} [NontriviallyNormedField K] [NormedField L] [NormedAlgebra K L]
  (F : IntermediateField K L)
scoped instance : NontriviallyNormedField F where
  non_trivial := by
    obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm K
    exact ⟨algebraMap K F x, by rwa [norm_algebraMap']⟩
scoped instance [ProperSpace K] [FiniteDimensional K F] : ProperSpace F :=
  FiniteDimensional.proper K F
end IntermediateField
section Padic
variable (K L M : Type*) [NormedField K] [NormedField L] [NormedField M]
  [NormedAlgebra ℚ_[p] K] [NormedAlgebra ℚ_[p] L] [NormedAlgebra ℚ_[p] M]
scoped instance (priority := 100) [ProperSpace K] : FiniteDimensional ℚ_[p] K :=
  FiniteDimensional.of_locallyCompactSpace ℚ_[p]
include p in
theorem charZero : CharZero K :=
  (RingHom.charZero_iff (algebraMap ℚ_[p] K).injective).mp inferInstance
theorem norm_p : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', Padic.norm_p]
theorem norm_p_lt_one : ‖(p : K)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
  exact Padic.norm_p_lt_one
scoped instance (priority := 100) [NormedAlgebra K L] : IsScalarTower ℚ_[p] K L :=
  IsScalarTower.of_algebraMap_eq <| by
    let := charZero p K
    let := charZero p L
    exact fun x => congrFun ((Padic.denseRange_ratCast p).equalizer
      (continuous_algebraMap ℚ_[p] L)
      ((continuous_algebraMap K L).comp (continuous_algebraMap ℚ_[p] K))
      (funext fun y => by simp)) x
section Zp
variable [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K]
theorem norm_algebraMap_zp (x : ℤ_[p]) : ‖algebraMap ℤ_[p] K x‖ = ‖x‖ := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] K, norm_algebraMap']
  rfl
scoped instance (priority := 100) : IsBoundedSMul ℤ_[p] K :=
  IsBoundedSMul.of_norm_smul_le fun x y => by rw [Algebra.smul_def, norm_mul, norm_algebraMap_zp]
scoped instance (priority := 100) [Algebra ℤ_[p] L] [IsScalarTower ℤ_[p] ℚ_[p] L]
    [NormedAlgebra K L] : IsScalarTower ℤ_[p] K L :=
  IsScalarTower.to₁₃₄ ℤ_[p] ℚ_[p] K L
end Zp
scoped instance : UniformContinuousConstSMul ℤ_[p] (Qpbar p) :=
  uniformContinuousConstSMul_of_continuousConstSMul _ _
scoped instance : IsScalarTower ℤ_[p] ℚ_[p] ℂ_[p] :=
  IsScalarTower.of_algebraMap_eq fun x =>
    congrArg (algebraMap (Qpbar p) ℂ_[p])
      (IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qpbar p) x)
end Padic
section Inclusion
variable {k L : Type*} [Field k] [NormedField L] [Algebra k L]
  {E F : IntermediateField k L}
public abbrev inclusionAlgebra (h : E ≤ F) : NormedAlgebra E F :=
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  { norm_smul_le := fun x y => (norm_mul (x : L) (y : L)).le }
theorem coe_inclusionAlgebra (h : E ≤ F) (x : E) :
    letI := inclusionAlgebra h
    (algebraMap E F x : L) = x := rfl
theorem inclusionAlgebra_tower (h : E ≤ F) :
    letI := inclusionAlgebra h
    IsScalarTower E F L :=
  letI := inclusionAlgebra h
  IsScalarTower.of_algebraMap_eq fun _ => rfl
end Inclusion
variable {K L M : Type*} [NormedField K] [IsUltrametricDist K] [NormedField L]
  [IsUltrametricDist L] [NormedField M] [IsUltrametricDist M]
@[simp] theorem mem_integers {x : K} : x ∈ integers K ↔ ‖x‖ ≤ 1 := Iff.rfl
theorem norm_le_one (x : integers K) : ‖x‖ ≤ 1 := x.prop
theorem norm_coe_le_one (x : integers K) : ‖(x : K)‖ ≤ 1 := x.prop
theorem valuation_integers : Valuation.Integers (R := K) NormedField.valuation (integers K) :=
  Valuation.integer.integers _
theorem dvd_iff_norm_le {x y : integers K} : x ∣ y ↔ ‖y‖ ≤ ‖x‖ :=
  valuation_integers.dvd_iff_le
theorem mem_span_iff_norm_le {x y : integers K} : x ∈ Ideal.span {y} ↔ ‖x‖ ≤ ‖y‖ := by
  rw [Ideal.mem_span_singleton, dvd_iff_norm_le]
theorem isUnit_iff_norm {x : integers K} : IsUnit x ↔ ‖x‖ = 1 :=
  valuation_integers.isUnit_iff_valuation_eq_one.trans NNReal.coe_inj.symm
theorem norm_coe_unit (x : (integers K)ˣ) : ‖((x : integers K) : K)‖ = 1 :=
  isUnit_iff_norm.mp x.isUnit
theorem mem_maximalIdeal_iff_norm {x : integers K} :
    x ∈ maximalIdeal (integers K) ↔ ‖x‖ < 1 :=
  (not_congr isUnit_iff_norm).trans ⟨lt_of_le_of_ne (norm_le_one x), ne_of_lt⟩
theorem residue_eq_zero_iff_norm {x : integers K} :
    residue (integers K) x = 0 ↔ ‖x‖ < 1 :=
  (IsLocalRing.residue_eq_zero_iff _).trans mem_maximalIdeal_iff_norm
theorem residue_eq_iff_norm {x y : integers K} :
    residue (integers K) x = residue (integers K) y ↔ ‖x - y‖ < 1 := by
  rw [← residue_eq_zero_iff_norm, map_sub, sub_eq_zero]
variable (K) in
theorem coe_integers : (integers K : Set K) = Metric.closedBall 0 1 := by
  ext; simp
variable (K) in
theorem isOpen_integers : IsOpen (integers K : Set K) := by
  rw [coe_integers]
  exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero
variable (K) in
theorem isClosed_integers : IsClosed (integers K : Set K) := by
  rw [coe_integers]
  exact Metric.isClosed_closedBall
public instance [CompleteSpace K] : CompleteSpace (integers K) :=
  letI := isClosed_integers K
  IsClosed.completeSpace_coe
public instance [ProperSpace K] : CompactSpace (integers K) :=
  isCompact_iff_compactSpace.mp (show IsCompact (integers K : Set K) from by
    rw [coe_integers]
    exact isCompact_closedBall ..)
section Proper
open scoped NormedField
variable (F : Type*) [NontriviallyNormedField F] [IsUltrametricDist F] [ProperSpace F]
private theorem proper_arithmetic :
    IsDiscreteValuationRing (integers F) ∧ Finite (res F) := by
  let : Valuation.RankOne (Valued.v (R := F)) :=
    inferInstanceAs (Valuation.RankOne (NormedField.valuation (K := F)))
  exact ((Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField
      (K := F)).mp (inferInstanceAs (CompactSpace (integers F)))).2
public instance : IsDiscreteValuationRing (integers F) := (proper_arithmetic F).1
public instance : Finite (res F) := (proper_arithmetic F).2
end Proper
section Algebras
variable [NormedAlgebra K L]
theorem algebraMap_mem_integers {x : K} :
    algebraMap K L x ∈ integers L ↔ x ∈ integers K := by
  rw [mem_integers, mem_integers, norm_algebraMap']
public instance algebraIntegers : Algebra (integers K) (integers L) where
  smul x y := ⟨x.val • y.val, by
    rw [Algebra.smul_def]
    exact mul_mem (algebraMap_mem_integers.mpr x.prop) y.prop⟩
  algebraMap :=
    { toFun := fun x => ⟨algebraMap K L x, algebraMap_mem_integers.mpr x.prop⟩
      map_zero' := Subtype.ext <| map_zero (algebraMap K L)
      map_one' := Subtype.ext <| map_one (algebraMap K L)
      map_add' x y := Subtype.ext <| map_add (algebraMap K L) x.val y.val
      map_mul' x y := Subtype.ext <| map_mul (algebraMap K L) x.val y.val }
  commutes' _ _ := mul_comm ..
  smul_def' x y := Subtype.ext <| Algebra.smul_def (x : K) (y : L)
@[simp]
theorem coe_algebraMap_integers (x : integers K) :
    (algebraMap (integers K) (integers L) x : L) = algebraMap K L x := rfl
@[simp]
theorem coe_smul_integers (x : integers K) (y : integers L) :
    (↑(x • y) : L) = (x : K) • (y : L) := rfl
theorem norm_algebraMap_integers (x : integers K) :
    ‖algebraMap (integers K) (integers L) x‖ = ‖x‖ := norm_algebraMap' L (x : K)
public instance : IsLocalHom (algebraMap (integers K) (integers L)) :=
  ⟨fun _ h => isUnit_iff_norm.mpr
    ((norm_algebraMap_integers _).symm.trans (isUnit_iff_norm.mp h))⟩
public instance : IsBoundedSMul (integers K) (integers L) :=
  IsBoundedSMul.of_norm_smul_le fun x y => norm_smul_le (x : K) (y : L)
public instance : IsBoundedSMul (integers K) L :=
  IsBoundedSMul.of_norm_smul_le fun x y => norm_smul_le (x : K) y
public instance : Module.IsTorsionFree (integers K) (integers L) :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr fun _ _ h =>
    Subtype.ext ((algebraMap K L).injective (congrArg Subtype.val h))
theorem algebraMap_integers_apply {A : Type*} [Semiring A] [Algebra K A]
    (x : integers K) : algebraMap (integers K) A x = algebraMap K A x := rfl
theorem smul_integers_apply {A : Type*} [SMul K A] (x : integers K) (y : A) :
    x • y = (x : K) • y := rfl
variable [NormedAlgebra K M] [NormedAlgebra L M] [IsScalarTower K L M]
public instance : IsScalarTower (integers K) (integers L) M :=
  IsScalarTower.of_algebraMap_eq fun x =>
    IsScalarTower.algebraMap_apply K L M (x : K)
public instance : IsScalarTower (integers K) (integers L) (integers M) :=
  IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply K L M (x : K))
end Algebras
section Padic
variable [NormedAlgebra ℚ_[p] K]
public def equivZp : ℤ_[p] ≃+* integers ℚ_[p] :=
  RingEquiv.refl ℤ_[p]
@[simp] theorem coe_equivZp (x : ℤ_[p]) :
    (equivZp p x : ℚ_[p]) = x := rfl
@[simp] theorem coe_equivZp_symm (x : integers ℚ_[p]) :
    ((equivZp p).symm x : ℚ_[p]) = x := rfl
public instance : Algebra ℤ_[p] (integers K) :=
  Algebra.compHom (integers K) (equivZp p).toRingHom
theorem algebraMap_zp_integers (x : ℤ_[p]) :
    algebraMap ℤ_[p] (integers K) x =
      algebraMap (integers ℚ_[p]) (integers K) (equivZp p x) := rfl
@[simp] theorem coe_algebraMap_zp_integers (x : ℤ_[p]) :
    (algebraMap ℤ_[p] (integers K) x : K) = algebraMap ℚ_[p] K x := rfl
@[simp] theorem coe_smul_zp_integers (x : ℤ_[p]) (y : integers K) :
    (↑(x • y) : K) = (x : ℚ_[p]) • (y : K) := rfl
theorem norm_algebraMap_zp_integers (x : ℤ_[p]) :
    ‖algebraMap ℤ_[p] (integers K) x‖ = ‖x‖ := norm_algebraMap' K (x : ℚ_[p])
public instance : IsLocalHom (algebraMap ℤ_[p] (integers K)) :=
  ⟨fun _ h => PadicInt.isUnit_iff.mpr
    ((norm_algebraMap_zp_integers _ _).symm.trans (isUnit_iff_norm.mp h))⟩
public instance : IsBoundedSMul ℤ_[p] (integers K) :=
  IsBoundedSMul.of_norm_smul_le fun x y => norm_smul_le (x : ℚ_[p]) (y : K)
public instance : Module.IsTorsionFree ℤ_[p] (integers K) :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr fun _ _ h =>
    Subtype.ext ((algebraMap ℚ_[p] K).injective (congrArg Subtype.val h))
variable [NormedAlgebra ℚ_[p] L] [NormedAlgebra K L]
public instance : IsScalarTower ℤ_[p] (integers K) (integers L) :=
  IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply ℚ_[p] K L (x : ℚ_[p]))
public instance [Algebra ℤ_[p] L] [IsScalarTower ℤ_[p] ℚ_[p] L] :
    IsScalarTower ℤ_[p] (integers K) L :=
  IsScalarTower.of_algebraMap_eq fun x =>
    (IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] L x).trans
      (IsScalarTower.algebraMap_apply ℚ_[p] K L (x : ℚ_[p]))
public def resQpEquiv : res ℚ_[p] ≃+* ZMod p :=
  (ResidueField.mapEquiv (equivZp p).symm).trans PadicInt.residueField
@[simp]
theorem card_res_qp : Nat.card (res ℚ_[p]) = p := by
  rw [Nat.card_congr (resQpEquiv p).toEquiv, Nat.card_eq_fintype_card, ZMod.card]
scoped instance : CharP (ResidueField ℤ_[p]) p :=
  CharP.of_ringHom_of_ne_zero PadicInt.residueField.symm.toRingHom p
    (Fact.out : p.Prime).ne_zero
variable (K) in
theorem norm_p_integers : ‖(p : integers K)‖ = (p : ℝ)⁻¹ := norm_p p K
variable (K) in
theorem norm_p_integers_lt_one : ‖(p : integers K)‖ < 1 := norm_p_lt_one p K
variable (K) in
theorem p_mem_maximalIdeal : (p : integers K) ∈ maximalIdeal (integers K) :=
  mem_maximalIdeal_iff_norm.mpr (norm_p_integers_lt_one p K)
variable (K) in
theorem charP_res : CharP (res K) p := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime),
    ← map_natCast (residue (integers K)), residue_eq_zero_iff]
  exact p_mem_maximalIdeal p K
public instance : CharP (res ℚ_[p]) p := charP_res p _
public instance : CharP (res (Qpbar p)) p := charP_res p _
public instance : CharP (res ℂ_[p]) p := charP_res p _
public instance (F : IntermediateField ℚ_[p] K) : CharP (res F) p := charP_res p _
end Padic
theorem cp_norm_eq_valuation (x : ℂ_[p]) : ‖x‖ = ((Valued.v x : NNReal) : ℝ) := by
  rw [PadicComplex.norm_eq_norm, Valuation.norm_def, PadicComplex.RankOne.hom_eq_embedding,
    Valuation.embedding_restrict]
theorem integers_cp : integers ℂ_[p] = 𝓞_ℂ_[p] := by
  ext x
  rw [mem_integers, cp_norm_eq_valuation]
  rfl
public def mapInt (f : K →+* L) (hf : Isometry f) : integers K →+* integers L :=
  (f.comp (algebraMap (integers K) K)).codRestrict _ fun x =>
    (hf.norm_map_of_map_zero (map_zero f) (x : K)).le.trans (norm_coe_le_one x)
@[simp]
theorem coe_mapInt (f : K →+* L) (hf : Isometry f) (x : integers K) :
    (mapInt f hf x : L) = f x := rfl
public instance (f : K →+* L) (hf : Isometry f) : IsLocalHom (mapInt f hf) := by
  refine ⟨fun x hx => isUnit_iff_norm.mpr ?_⟩
  exact (hf.norm_map_of_map_zero (map_zero f) (x : K)).symm.trans (isUnit_iff_norm.mp hx)
theorem mapInt_isometry (f : K →+* L) (hf : Isometry f) :
    Isometry (mapInt f hf) :=
  fun _ _ => hf _ _
public def mapRes (f : K →+* L) (hf : Isometry f) : res K →+* res L :=
  ResidueField.map (mapInt f hf)
@[simp]
theorem mapRes_residue (f : K →+* L) (hf : Isometry f) (x : integers K) :
    mapRes f hf (residue _ x) = residue _ (mapInt f hf x) := rfl
@[simp]
theorem mapRes_id :
    mapRes (RingHom.id K) isometry_id = RingHom.id (res K) :=
  ResidueField.map_id
theorem mapRes_comp (f : K →+* L) (hf : Isometry f) (g : L →+* M) (hg : Isometry g) :
    mapRes (g.comp f) (hg.comp hf) = (mapRes g hg).comp (mapRes f hf) :=
  ResidueField.map_comp (mapInt f hf) (mapInt g hg)
section
variable (K L) [NormedAlgebra K L]
theorem mapInt_algebraMap :
    mapInt (algebraMap K L) (algebraMap_isometry K L) =
      algebraMap (integers K) (integers L) := rfl
theorem mapRes_algebraMap :
    mapRes (algebraMap K L) (algebraMap_isometry K L) =
      algebraMap (res K) (res L) := by
  refine RingHom.ext fun x => ?_
  obtain ⟨x, rfl⟩ := residue_surjective x
  rw [mapRes_residue, ResidueField.algebraMap_residue, mapInt_algebraMap]
end
scoped instance (priority := 2000) : SMul ℚ ℂ_[p] :=
  DivisionRing.toRatAlgebra.toSMul
open scoped NNRat in
scoped instance (priority := 2000) : SMul ℚ≥0 ℂ_[p] :=
  DivisionSemiring.toNNRatAlgebra.toSMul
end OAI.NumberTheory.Transcendence.Arith.Local
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Defs ===
section
section
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable (K : Type*) [Field K] [NumberField K]
public abbrev FinPlace := HeightOneSpectrum (𝓞 K)
public inductive Place where
| inf (v : InfinitePlace K)
| fin (v : FinPlace K)
variable {K}
variable {L : Type*} [Field L] [NumberField L]
namespace FinPlace
variable (v : FinPlace K)
public def resPrime : Nat.Primes :=
  ⟨Ideal.absNorm (v.asIdeal.under ℤ), Nat.absNorm_under_prime _⟩
lemma resPrime_mem : (v.resPrime.val : 𝓞 K) ∈ v.asIdeal := Int.absNorm_under_mem _
lemma intCast_mem (n : ℤ) : (n : 𝓞 K) ∈ v.asIdeal ↔ (v.resPrime.val : ℤ) ∣ n :=
  Int.cast_mem_ideal_iff
lemma natCast_mem (n : ℕ) : (n : 𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val ∣ n := by
  rw [← Int.cast_natCast, v.intCast_mem, Int.natCast_dvd_natCast]
lemma prime_mem_iff (n : ℕ) (hn : n.Prime) :
    (n : 𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val = n := by
  rw [natCast_mem, Nat.prime_dvd_prime_iff_eq v.resPrime.property hn]
lemma under_int : v.asIdeal.under ℤ = Ideal.span {(v.resPrime.val : ℤ)} :=
  (Int.ideal_span_absNorm_eq_self _).symm
public abbrev place : Place K := .fin v
public def e : ℕ := v.asIdeal.ramificationIdx ℤ
public def f : ℕ := v.asIdeal.inertiaDeg ℤ
public def deg : ℕ := v.e * v.f
lemma e_pos : 0 < v.e := by
  let : AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  exact Ideal.ramificationIdx_pos ..
lemma f_pos : 0 < v.f := by
  let : AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  exact Ideal.inertiaDeg_pos ..
lemma deg_pos : 0 < v.deg := Nat.mul_pos v.e_pos v.f_pos
public def mathlib : FinitePlace K := FinitePlace.equivHeightOneSpectrum.symm v
lemma absNorm_eq : Ideal.absNorm v.asIdeal = v.resPrime.val ^ v.f :=
  (Ideal.absNorm_pow_inertiaDeg (v.asIdeal.under ℤ) v.asIdeal).symm
lemma isNonarchimedean' :
    IsNonarchimedean (fun x => v.mathlib.val x ^ (v.deg : ℝ)⁻¹) := by
  intro x y
  rcases le_max_iff.mp (v.mathlib.add_le x y) with h | h
  · exact le_max_of_le_left (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
  · exact le_max_of_le_right (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
public def abv : AbsoluteValue K ℝ where
  toFun x := v.mathlib.val x ^ (v.deg : ℝ)⁻¹
  map_mul' x y :=
    (congrArg (fun r : ℝ => r ^ (v.deg : ℝ)⁻¹) (map_mul v.mathlib.val x y)).trans
      (Real.mul_rpow (v.mathlib.val.nonneg x) (v.mathlib.val.nonneg y))
  nonneg' x := Real.rpow_nonneg (v.mathlib.val.nonneg x) _
  eq_zero' x :=
    (Real.rpow_eq_zero_iff_of_nonneg (v.mathlib.val.nonneg x)).trans
      ⟨fun h => v.mathlib.val.eq_zero.mp h.1,
        fun h => ⟨v.mathlib.val.eq_zero.mpr h, inv_ne_zero (Nat.cast_ne_zero.mpr v.deg_pos.ne')⟩⟩
  add_le' _ _ := v.isNonarchimedean'.add_le
    (fun x => Real.rpow_nonneg (v.mathlib.val.nonneg x) _)
lemma isNonarchimedean : IsNonarchimedean v.abv := v.isNonarchimedean'
lemma abv_pow_deg (x : K) : v.abv x ^ v.deg = v.mathlib x :=
  Real.rpow_inv_natCast_pow (v.mathlib.val.nonneg _) v.deg_pos.ne'
public def comap (g : K →+* L) (w : FinPlace L) : FinPlace K :=
  letI := g.toAlgebra
  HeightOneSpectrum.under _ w
omit [NumberField K] [NumberField L] in
lemma comap_asIdeal (g : K →+* L) (w : FinPlace L) :
    (w.comap g).asIdeal = w.asIdeal.comap (RingOfIntegers.mapRingHom g) := rfl
omit [NumberField K] [NumberField L] in
@[simp] lemma mem_comap_asIdeal (g : K →+* L) (w : FinPlace L) (x : 𝓞 K) :
    x ∈ (w.comap g).asIdeal ↔ RingOfIntegers.mapRingHom g x ∈ w.asIdeal := Iff.rfl
@[simp] lemma resPrime_comap (g : K →+* L) (w : FinPlace L) :
    (w.comap g).resPrime = w.resPrime := by
  apply Subtype.ext
  have h := (w.comap g).resPrime_mem
  rw [mem_comap_asIdeal, map_natCast,
    prime_mem_iff _ _ (w.comap g).resPrime.property] at h
  exact h.symm
end FinPlace
public abbrev PPlace (K : Type*) [Field K] [NumberField K] (p : ℕ) :=
  {v : FinPlace K // v.resPrime.val = p}
variable {p : ℕ}
namespace PPlace
public def place (v : PPlace K p) : Place K := .fin v.val
public def comap (g : K →+* L) (w : PPlace L p) : PPlace K p :=
  ⟨w.val.comap g, by simpa using w.property⟩
end PPlace
namespace Place
variable (v : Place K)
public def abv : AbsoluteValue K ℝ := match v with
  | .inf w => w.val
  | .fin w => w.abv
public def deg : ℕ := match v with
  | .inf w => w.mult
  | .fin w => w.deg
public def base : Option Nat.Primes := match v with
  | .inf _ => none
  | .fin w => some w.resPrime
public def IsInf : Prop := v.base = none
public def weight : ℝ := v.deg / (Module.finrank ℚ K : ℝ)
section
variable (w : InfinitePlace K) (z : FinPlace K)
@[simp] lemma abv_inf : (inf w).abv = w.val := rfl
@[simp] lemma abv_fin : (fin z).abv = z.abv := rfl
omit [NumberField K] in
@[simp] lemma deg_inf : (inf w).deg = w.mult := rfl
omit [NumberField K] in
@[simp] lemma deg_fin : (fin z).deg = z.deg := rfl
@[simp] lemma base_inf : (inf w).base = none := rfl
@[simp] lemma base_fin : (fin z).base = some z.resPrime := rfl
@[simp] lemma isInf_inf : (inf w).IsInf := rfl
@[simp] lemma not_isInf_fin : ¬(fin z).IsInf := Option.some_ne_none _
omit [NumberField K] in
@[simp] lemma _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.place_eq : z.place = fin z := rfl
end
lemma deg_pos : 0 < v.deg := by
  cases v with
  | inf _ => exact InfinitePlace.mult_pos
  | fin w => exact w.deg_pos
lemma weight_pos : 0 < v.weight := by
  rw [weight]
  have := v.deg_pos
  have : 0 < Module.finrank ℚ K := Module.finrank_pos
  positivity
lemma isNonarchimedean (h : ¬v.IsInf) : IsNonarchimedean v.abv := by
  cases v with
  | inf _ => simp at h
  | fin w => exact w.isNonarchimedean
public def comap (f : K →+* L) (w : Place L) : Place K := match w with
  | .inf z => .inf (z.comap f)
  | .fin z => .fin (z.comap f)
omit [NumberField K] [NumberField L] in
lemma comap_inf (f : K →+* L) (z : InfinitePlace L) :
    (inf z).comap f = inf (z.comap f) := rfl
omit [NumberField K] [NumberField L] in
lemma comap_fin (f : K →+* L) (z : FinPlace L) :
    (fin z).comap f = fin (z.comap f) := rfl
@[simp] lemma base_comap (f : K →+* L) (w : Place L) :
    (w.comap f).base = w.base := by
  cases w <;> simp [comap]
@[simp] lemma isInf_comap (f : K →+* L) (w : Place L) :
    (w.comap f).IsInf ↔ w.IsInf := by
  simp [IsInf]
end Place
lemma FinPlace.abv_lt_one_iff (v : FinPlace K) (x : 𝓞 K) :
    v.abv (x:K) < 1 ↔ x ∈ v.asIdeal := by
  rw [←pow_lt_one_iff_of_nonneg (v.abv.nonneg _) v.deg_pos.ne', v.abv_pow_deg, mathlib,
    FinitePlace.equivHeightOneSpectrum_symm_apply]
  exact FinitePlace.norm_lt_one_iff_mem K v x
namespace Place
variable (v : Place K)
lemma exists_one_lt_abv : ∃ x, 1 < v.abv x := by
  cases v with
  | inf w =>
    refine ⟨((2:ℕ):K), ?_⟩
    change 1 < w _
    rw [InfinitePlace.map_natCast]
    norm_num
  | fin w =>
    refine ⟨(w.resPrime.val : K)⁻¹, ?_⟩
    have h := (w.abv_lt_one_iff _).mpr w.resPrime_mem
    have h0 := w.resPrime.property.ne_zero
    rw [map_inv₀, one_lt_inv₀]
    · simpa using h
    · exact w.abv.pos (by exact_mod_cast h0)
public structure Completion where
  toRaw : AbsoluteValue.Completion v.abv
public def completionEquivRaw : v.Completion ≃ v.abv.Completion where
  toFun := Completion.toRaw
  invFun := Completion.mk
  left_inv _ := rfl
  right_inv _ := rfl
public instance : NormedField v.Completion :=
  letI : NormedField v.Completion := fast_instance% v.completionEquivRaw.normedField
  let e : v.Completion ≃+* v.abv.Completion :=
    { toEquiv := v.completionEquivRaw
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let f := e.symm.toRingHom.comp (algebraMap K v.abv.Completion)
  { (inferInstance : NormedField v.Completion) with
    ratCast := fun q => ⟨algebraMap K v.abv.Completion q⟩
    ratCast_def := fun q => (map_ratCast f q).trans (Rat.cast_def q)
    qsmul := fun q y => (⟨algebraMap K v.abv.Completion q⟩ : v.Completion) * y
    qsmul_def := fun _ _ => rfl }
public def completionEquiv : v.Completion ≃+* v.abv.Completion :=
  { toEquiv := v.completionEquivRaw
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl }
public instance : Algebra K v.Completion :=
  { (v.completionEquiv.symm.toRingHom.comp (algebraMap K v.abv.Completion)).toAlgebra with
    smul := fun x y => (⟨algebraMap K v.abv.Completion x⟩ : v.Completion) * y }
public instance : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K v.Completion).injective
lemma completionEquiv_isometry : Isometry v.completionEquiv :=
  Isometry.of_dist_eq fun _ _ => rfl
public instance : CompleteSpace v.Completion :=
  (v.completionEquiv_isometry.isUniformInducing.completeSpace_congr
    v.completionEquiv.surjective).mpr inferInstance
@[simp] lemma norm_algebraMap (x : K) :
    ‖algebraMap K v.Completion x‖ = v.abv x :=
  UniformSpace.Completion.norm_coe (WithAbs.toAbs v.abv x)
lemma denseRange_algebraMap : DenseRange (algebraMap K v.Completion) := by
  let e : v.abv.Completion ≃ᵢ v.Completion :=
    ⟨v.completionEquiv.symm.toEquiv, Isometry.of_dist_eq fun _ _ => rfl⟩
  have h := e.surjective.denseRange.comp UniformSpace.Completion.denseRange_coe e.continuous
  intro x
  apply closure_mono _ (h x)
  rintro _ ⟨y, rfl⟩
  exact ⟨y.ofAbs, rfl⟩
public instance : NontriviallyNormedField v.Completion :=
  ⟨by
    obtain ⟨x, hx⟩ := v.exists_one_lt_abv
    exact ⟨algebraMap K v.Completion x, by simpa⟩⟩
lemma isUltrametricDist (h : ¬v.IsInf) : IsUltrametricDist v.Completion := by
  apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
  change ∀ x y : v.Completion, ‖x+y‖ ≤ _
  intro x y
  refine v.denseRange_algebraMap.induction_on₂ ?_ ?_ x y
  · apply isClosed_le <;> fun_prop
  · intro a b
    simpa only [← map_add, norm_algebraMap] using v.isNonarchimedean h a b
public instance (z : FinPlace K) : IsUltrametricDist (fin z).Completion :=
  (fin z).isUltrametricDist (by simp)
public instance (z : PPlace K p) : IsUltrametricDist z.place.Completion :=
  inferInstanceAs (IsUltrametricDist (fin z.val).Completion)
section
variable {F : Type*} [NormedField F] [CompleteSpace F] (f : K →+* F)
    (hf : ∀ x, ‖f x‖ = v.abv x)
include hf
omit [CompleteSpace F] in
lemma isometry_comp_withAbs :
    Isometry (f.comp (WithAbs.equiv v.abv).toRingHom) :=
  AddMonoidHomClass.isometry_of_norm _ (fun x => hf x.ofAbs)
public def extend : v.Completion →+* F :=
  (UniformSpace.Completion.extensionHom (f.comp (WithAbs.equiv v.abv).toRingHom)
    (v.isometry_comp_withAbs f hf).continuous).comp v.completionEquiv.toRingHom
lemma extend_isometry : Isometry (v.extend f hf) :=
  (v.isometry_comp_withAbs f hf).completion_extension.comp v.completionEquiv_isometry
@[simp] lemma extend_apply (x : K) :
    v.extend f hf (algebraMap K v.Completion x) = f x :=
  UniformSpace.Completion.extensionHom_coe (f.comp (WithAbs.equiv v.abv).toRingHom)
    (v.isometry_comp_withAbs f hf).continuous (WithAbs.toAbs v.abv x)
@[simp] lemma norm_extend (x : v.Completion) :
    ‖v.extend f hf x‖ = ‖x‖ := by
  simpa using (v.extend_isometry f hf).dist_eq x 0
end
end Place
namespace PPlace
variable (v : PPlace K p)
@[simp] lemma abv_place : v.place.abv = v.val.abv := rfl
@[simp] lemma deg_place : v.place.deg = v.val.deg := rfl
@[simp] lemma base_place : v.place.base = some v.val.resPrime := rfl
@[simp] lemma not_isInf : ¬v.place.IsInf := Option.some_ne_none _
end PPlace
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Artin.AnalyticDedekind ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open NumberField Arith Filter
open scoped Topology
namespace Artin.Dedekind
variable (K : Type) [Field K] [NumberField K]
public def weight (s : ℂ) (I : Ideal (𝓞 K)) : ℂ := (I.absNorm : ℂ) ^ (-s)
public abbrev count (n : ℕ) := Nat.card {I : Ideal (𝓞 K) // I.absNorm = n}
variable {s : ℂ}
lemma lsum (hs : 1 < s.re) : LSeriesSummable (fun n => count K n) s := by
  obtain ⟨x,hx,hx'⟩ := (((tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
    (Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K))).and (eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds hs))).exists
  have h : LSeriesSummable (fun n => count K n) x := by
    by_contra hn
    exact right_ne_zero_of_mul hx (LSeries.eq_zero_of_not_LSeriesSummable _ _ hn)
  exact LSeriesSummable_of_abscissaOfAbsConv_lt_re
    (h.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_coe_iff.mpr hx'))
lemma weight_sum (hs : 1 < s.re) : HasSum (weight K s) (dedekindZeta K s) := by
  let T (n : ℕ) := {I : Ideal (𝓞 K) // I.absNorm = n}
  let e : (Σ n, T n) ≃ Ideal (𝓞 K) := Equiv.sigmaFiberEquiv (fun I : Ideal (𝓞 K) => I.absNorm)
  have hfin (n) : Finite (T n) := (Ideal.finite_setOfPred_absNorm_eq n).to_subtype
  let ft (n) := Fintype.ofFinite (T n)
  have hz : s ≠ 0 := by rintro rfl; norm_num at hs
  apply e.hasSum_iff.mp
  have hw : weight K s ∘ e = (fun i => (i.1 : ℂ)^(-s)) := by
    funext ⟨n,I⟩; change ((I.val.absNorm : ℕ) : ℂ)^_ = _
    rw [I.prop]
  let f (n : ℕ) := LSeries.term (fun n => count K n) s n
  have hf (n) : f n = (Nat.card (T n) : ℂ) * (n : ℂ)^(-s) := by
    rw [Complex.cpow_neg, ← div_eq_mul_inv]
    unfold f LSeries.term; split
    · subst n; simp [Complex.zero_cpow hz]
    rfl
  have hsum : Summable f := lsum K hs
  rw [hw]
  let g (i : Σ n, T n) := (i.1 : ℂ)^(-s)
  have hg : Summable g := by
    refine (summable_sigma_of_nonneg (fun i => norm_nonneg (g i)) |>.mpr
      ⟨fun _ => (hasSum_fintype _).summable, hsum.norm.congr (fun n => ?_)⟩).of_norm
    rw [hf]; simp [g]
  apply hg.hasSum_iff.mpr
  rw [hg.tsum_sigma]
  change _ = ∑' n, f n
  exact tsum_congr fun n => by rw [hf]; simp [g]
open scoped Classical
variable {K}
public def omitWeight (S : Finset (FinPlace K)) (s : ℂ) (I : Ideal (𝓞 K)) : ℂ :=
  if ∀ v ∈ S, ¬ v.asIdeal ∣ I then weight K s I else 0
lemma omitWeight_le (S : Finset (FinPlace K)) (I) :
    ‖omitWeight S s I‖ ≤ ‖weight K s I‖ := by unfold omitWeight; split <;> simp
lemma weight_insert (S : Finset (FinPlace K)) {v} (hv : v ∉ S) (I) :
    omitWeight S s (v.asIdeal * I) = weight K s v.asIdeal * omitWeight S s I := by
  have he : (∀ w ∈ S, ¬ w.asIdeal ∣ v.asIdeal * I) ↔ (∀ w ∈ S, ¬ w.asIdeal ∣ I) := by
    refine forall_congr' fun w => forall_congr' fun hw => ?_
    have h : ¬ w.asIdeal ∣ v.asIdeal := fun hd =>
      hv ((IsDedekindDomain.HeightOneSpectrum.ext
        (v.isMaximal.eq_of_le (w.isPrime.ne_top) (Ideal.dvd_iff_le.mp hd))).symm ▸ hw)
    simp only [w.prime.dvd_mul,h,false_or]
  rw [omitWeight, omitWeight]
  simp only [he]; split
  · simp [weight,Complex.natCast_mul_natCast_cpow]
  · rw [mul_zero]
lemma excise (S : Finset (FinPlace K)) (hs : 1 < s.re) :
    ∑' I, omitWeight S s I =
      (∏ v ∈ S, (1 - weight K s v.asIdeal)) * dedekindZeta K s := by
  have hw (T) : Summable (omitWeight T s) :=
    (weight_sum K hs).summable.norm.of_norm_bounded (omitWeight_le T)
  induction S using Finset.induction_on with
  | empty => simpa [omitWeight] using (weight_sum K hs).tsum_eq
  | @insert v S hv ih =>
    rw [Finset.prod_insert hv,mul_assoc,← ih,sub_mul,one_mul]
    rw [eq_sub_iff_add_eq,add_comm,← eq_sub_iff_add_eq,← (hw S).tsum_sub (hw _)]
    have hj := mul_right_injective₀ v.prime.ne_zero
    rw [← hj.tsum_eq (f := fun I => omitWeight S s I - omitWeight (insert v S) s I)]
    · rw [← tsum_mul_left]
      refine tsum_congr fun I => ?_
      rw [weight_insert S hv, show omitWeight (insert v S) s (v.asIdeal * I) = 0 from
        if_neg (fun h => h v (by simp) (dvd_mul_right ..)),sub_zero]
    · intro I hI
      by_cases hd : v.asIdeal ∣ I
      · obtain ⟨J,rfl⟩ := hd
        exact ⟨J,rfl⟩
      · simp [omitWeight,hd] at hI
variable (K)
lemma excise_tendsto (hs : 1 < s.re) :
    Tendsto (fun S : Finset (FinPlace K) =>
      (∏ v ∈ S, (1 - weight K s v.asIdeal)) * dedekindZeta K s) atTop (𝓝 1) := by
  simp_rw [← fun S => excise S hs]
  rw [show (1 : ℂ) = ∑' I : Ideal (𝓞 K), if I = 1 then (1 : ℂ) else 0 from by simp]
  refine tendsto_tsum_of_dominated_convergence (weight_sum K hs).summable.norm
    (fun I => ?_) (Eventually.of_forall omitWeight_le)
  refine tendsto_nhds_of_eventually_eq ?_
  split
  · next h =>
    subst I
    exact Eventually.of_forall fun S => by
      rw [omitWeight,if_pos (fun v _ => v.prime.not_dvd_one)]; simp [weight]
  next hi =>
    by_cases hz : I = 0
    · have h : s ≠ 0 := by rintro rfl; norm_num at hs
      subst I
      exact Eventually.of_forall fun S => by simp [omitWeight,weight,h]
    obtain ⟨M,hM,hm⟩ := Ideal.exists_le_maximal I (by simpa using hi)
    let v : FinPlace K := ⟨M,hM.isPrime,ne_bot_of_le_ne_bot hz hm⟩
    filter_upwards [eventually_ge_atTop ({v} : Finset (FinPlace K))] with S hS
    exact if_neg (fun h => h v (hS (by simp)) (Ideal.dvd_iff_le.mpr hm))
theorem euler (hs : 1 < s.re) :
    HasProd (fun v : FinPlace K => (1 - weight K s v.asIdeal)⁻¹) (dedekindZeta K s) := by
  have h := excise_tendsto K hs
  rw [← div_one (dedekindZeta K s)]
  refine Tendsto.congr' ?_ (tendsto_const_nhds.div h one_ne_zero)
  filter_upwards [h.eventually_ne one_ne_zero] with S hS
  dsimp
  rw [Finset.prod_inv_distrib, mul_comm _ (dedekindZeta K s), ← div_div,
    div_self (right_ne_zero_of_mul hS), one_div]
variable {K}
theorem transport {F : Type} [Field F] [NumberField F] (e : F ≃+* K) :
    dedekindZeta F = dedekindZeta K := by
  let f := RingOfIntegers.mapRingEquiv e
  let r := f.symm.idealComapOrderIso.toEquiv
  have he (I) : I.absNorm = (r I).absNorm := by
    rw [Ideal.absNorm_apply,Ideal.absNorm_apply]
    exact Nat.card_congr (Ideal.quotientEquiv I (r I) f (Ideal.map_comap_of_equiv f).symm).toEquiv
  exact congrArg LSeries (funext fun n => congrArg Nat.cast
    (Nat.card_congr (r.subtypeEquiv (fun I => by rw [he]))))
end Artin.Dedekind
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Infinity ===
section
noncomputable section
open NumberField
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
namespace Place.Infinity
open NumberField.InfinitePlace
variable (v : InfinitePlace K)
public def equivMathlib :
    (Place.inf v).Completion ≃ₐ[K] v.Completion where
  __ := (Place.inf v).completionEquiv.trans (InfinitePlace.Completion.equiv v).symm
  commutes' _ := rfl
lemma isometry_equivMathlib : Isometry (equivMathlib v) :=
  Isometry.of_dist_eq fun _ _ => rfl
public def embedding : (Place.inf v).Completion →+* ℂ :=
  (InfinitePlace.Completion.extensionEmbedding v).comp (equivMathlib v).toRingEquiv.toRingHom
lemma isometry_embedding : Isometry (embedding v) :=
  (InfinitePlace.Completion.isometry_extensionEmbedding v).comp (isometry_equivMathlib v)
@[simp] lemma embedding_algebraMap (x : K) :
    embedding v (algebraMap K (Place.inf v).Completion x) = v.embedding x :=
  InfinitePlace.Completion.extensionEmbedding_coe v (WithAbs.toAbs v.val x)
@[simp] lemma norm_embedding (x) : ‖embedding v x‖ = ‖x‖ :=
  (isometry_embedding v).norm_map_of_map_zero (map_zero _) x
variable {v}
public def ringEquivReal (hv : v.IsReal) : (Place.inf v).Completion ≃+* ℝ :=
  (equivMathlib v).toRingEquiv.trans
    (InfinitePlace.Completion.ringEquivRealOfIsReal hv)
@[simp] lemma coe_ringEquivReal (hv : v.IsReal) (x) :
    (ringEquivReal hv x : ℂ) = embedding v x :=
  InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hv _
lemma isometry_ringEquivReal (hv : v.IsReal) : Isometry (ringEquivReal hv) :=
  (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hv).comp
    (isometry_equivMathlib v)
public def ringEquivComplex (hv : v.IsComplex) : (Place.inf v).Completion ≃+* ℂ :=
  (equivMathlib v).toRingEquiv.trans
    (InfinitePlace.Completion.ringEquivComplexOfIsComplex hv)
lemma ringEquivComplex_apply (hv : v.IsComplex) (x) :
    ringEquivComplex hv x = embedding v x := rfl
variable (v)
lemma exists_ofReal :
    ∃ f : ℝ →+* (Place.inf v).Completion, ∀ r, embedding v (f r) = r := by
  rcases v.isReal_or_isComplex with h | h
  · refine ⟨(ringEquivReal h).symm.toRingHom, fun r => ?_⟩
    rw [← coe_ringEquivReal h]
    exact congrArg (fun x : ℝ => (x:ℂ)) ((ringEquivReal h).apply_symm_apply r)
  · exact ⟨(ringEquivComplex h).symm.toRingHom.comp Complex.ofRealHom,
      fun r => (ringEquivComplex h).apply_symm_apply (r:ℂ)⟩
public instance : NormedAlgebra ℝ (Place.inf v).Completion where
  toAlgebra := (exists_ofReal v).choose.toAlgebra
  norm_smul_le r x := by
    change ‖(exists_ofReal v).choose r * x‖ ≤ _
    rw [norm_mul, ←norm_embedding, (exists_ofReal v).choose_spec, Complex.norm_real]
@[simp] lemma embedding_algebraMap_real (r : ℝ) :
    embedding v (algebraMap ℝ _ r) = r :=
  (exists_ofReal v).choose_spec r
variable {v}
public def equivReal (hv : v.IsReal) : (Place.inf v).Completion ≃ₐ[ℝ] ℝ where
  __ := ringEquivReal hv
  commutes' x := Complex.ofReal_injective
    ((coe_ringEquivReal hv _).trans (embedding_algebraMap_real v x))
@[simp] lemma coe_equivReal (hv : v.IsReal) (x) :
    (equivReal hv x : ℂ) = embedding v x :=
  coe_ringEquivReal hv x
lemma isometry_equivReal (hv : v.IsReal) : Isometry (equivReal hv) :=
  isometry_ringEquivReal hv
@[simp] lemma norm_equivReal (hv : v.IsReal) (x) : ‖equivReal hv x‖ = ‖x‖ :=
  (isometry_equivReal hv).norm_map_of_map_zero (map_zero _) x
@[simp] lemma equivReal_algebraMap (hv : v.IsReal) (x : K) :
    equivReal hv (algebraMap K _ x) = InfinitePlace.embedding_of_isReal hv x :=
  Complex.ofReal_injective (by simp)
public def equivComplex (hv : v.IsComplex) : (Place.inf v).Completion ≃ₐ[ℝ] ℂ where
  __ := ringEquivComplex hv
  commutes' := embedding_algebraMap_real v
lemma equivComplex_apply (hv : v.IsComplex) (x) :
    equivComplex hv x = embedding v x := rfl
lemma isometry_equivComplex (hv : v.IsComplex) : Isometry (equivComplex hv) :=
  isometry_embedding v
@[simp] lemma norm_equivComplex (hv : v.IsComplex) (x) :
    ‖equivComplex hv x‖ = ‖x‖ :=
  norm_embedding _ _
@[simp] lemma equivComplex_algebraMap (hv : v.IsComplex) (x : K) :
    equivComplex hv (algebraMap K _ x) = v.embedding x :=
  embedding_algebraMap _ _
variable (v)
lemma finrank : Module.finrank ℝ (Place.inf v).Completion = v.mult := by
  rw [InfinitePlace.mult]
  split
  · rename_i h; rw [(equivReal h).toLinearEquiv.finrank_eq, Module.finrank_self]
  · rename_i h
    rw [not_isReal_iff_isComplex] at h
    rw [(equivComplex h).toLinearEquiv.finrank_eq, Complex.finrank_real_complex]
public instance : FiniteDimensional ℝ (Place.inf v).Completion :=
  FiniteDimensional.of_finrank_pos (by rw [finrank]; exact InfinitePlace.mult_pos)
lemma proper : ProperSpace (Place.inf v).Completion := inferInstance
end Place.Infinity
public structure RootI (K : Type*) [Field K] where
  val : K
  sq : val ^ 2 = -1
namespace RootI
open NumberField.InfinitePlace
variable (i : RootI K) (v : InfinitePlace K)
include i
section
omit i
variable {A B : Type*} [Field A] [Field B]
public def map (f : A →+* B) (j : RootI A) : RootI B where
  val := f j.val
  sq := by rw [← map_pow, j.sq, map_neg, map_one]
@[simp] lemma val_map (f : A →+* B) (j : RootI A) :
    (j.map f).val = f j.val := rfl
end
omit [NumberField K] in
lemma isComplex : v.IsComplex := by
  rw [← not_isReal_iff_isComplex]
  intro h
  have hsq := (i.map (embedding_of_isReal h)).sq
  linarith [sq_nonneg (i.map (embedding_of_isReal h)).val]
omit [NumberField K] in
lemma mult_eq : v.mult = 2 := mult_isComplex ⟨v, i.isComplex v⟩
lemma exists_equiv : ∃ e : (Place.inf v).Completion ≃ₐ[ℝ] ℂ, Isometry e ∧
    e (algebraMap K _ i.val) = Complex.I := by
  let e := Place.Infinity.equivComplex (i.isComplex v)
  let z := algebraMap K (Place.inf v).Completion i.val
  have he : Isometry e := Place.Infinity.isometry_equivComplex _
  have h : e z ^ 2 = Complex.I ^ 2 := by rw [← map_pow]; simp [z, ← map_pow, i.sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · exact ⟨e, he, h⟩
  · refine ⟨e.trans Complex.conjAe, Complex.conjLIE.isometry.comp he, ?_⟩
    change (starRingEnd ℂ) (e z) = _
    simp [h]
public def algEquiv : (Place.inf v).Completion ≃ₐ[ℝ] ℂ :=
  (i.exists_equiv v).choose
public def equiv : (Place.inf v).Completion ≃+* ℂ :=
  (i.algEquiv v).toRingEquiv
public def embedding : K →+* ℂ :=
  (i.equiv v).toRingHom.comp (algebraMap K _)
lemma isometry_equiv : Isometry (i.equiv v) :=
  (i.exists_equiv v).choose_spec.1
@[simp] lemma embedding_val : i.embedding v i.val = Complex.I :=
  (i.exists_equiv v).choose_spec.2
@[simp] lemma equiv_algebraMap (x : K) :
    i.equiv v (algebraMap K _ x) = i.embedding v x := rfl
@[simp] lemma equiv_algebraMap_real (x : ℝ) :
    i.equiv v (algebraMap ℝ _ x) = x :=
  (i.algEquiv v).commutes x
lemma algEquiv_apply (x) :
    i.algEquiv v x = i.equiv v x := rfl
@[simp] lemma norm_equiv (x) : ‖i.equiv v x‖ = ‖x‖ :=
  (i.isometry_equiv v).norm_map_of_map_zero (map_zero _) x
@[simp] lemma norm_equiv_symm (x) : ‖(i.equiv v).symm x‖ = ‖x‖ := by
  rw [← i.norm_equiv v, RingEquiv.apply_symm_apply]
@[simp] lemma norm_embedding (x) : ‖i.embedding v x‖ = v x := by
  rw [← equiv_algebraMap, norm_equiv, Place.norm_algebraMap]
  rfl
@[simp] lemma mk_embedding : InfinitePlace.mk (i.embedding v) = v :=
  InfinitePlace.ext _ _ (i.norm_embedding v)
lemma embedding_injective : Function.Injective i.embedding :=
  Function.LeftInverse.injective (i.mk_embedding)
lemma embedding_eq_iff (σ : K →+* ℂ) :
    i.embedding v = σ ↔ InfinitePlace.mk σ = v ∧ σ i.val = Complex.I := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact ⟨i.mk_embedding _, i.embedding_val _⟩
  · rintro ⟨h, hs⟩
    rcases InfinitePlace.mk_eq_iff.mp ((i.mk_embedding v).trans h.symm) with e | e
    · exact e
    · rw [←e, ComplexEmbedding.conjugate_coe_eq, i.embedding_val, Complex.conj_I] at hs
      exfalso
      exact (neg_ne_self.mpr Complex.I_ne_zero) hs
lemma embedding_mk (σ : K →+* ℂ) (hσ : σ i.val = Complex.I) :
    i.embedding (.mk σ) = σ :=
  (i.embedding_eq_iff _ _).mpr ⟨rfl, hσ⟩
lemma embedding_comap (f : K →+* L) (w : InfinitePlace L) :
    i.embedding (w.comap f) = ((i.map f).embedding w).comp f := by
  rw [embedding_eq_iff, ← InfinitePlace.comap_mk, mk_embedding]
  exact ⟨rfl, (i.map f).embedding_val w⟩
lemma embedding_map_apply (f : K →+* L) (w : InfinitePlace L) (x : K) :
    (i.map f).embedding w (f x) = i.embedding (w.comap f) x :=
  RingHom.congr_fun (i.embedding_comap f w).symm x
lemma place_abv (w : Place K) : w.abv i.val = 1 := by
  apply (sq_eq_sq₀ (w.abv.nonneg _) zero_le_one).mp
  rw [← map_pow, i.sq]
  simp
lemma infinitePlace_apply : v i.val = 1 := i.place_abv (.inf v)
end RootI
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Value ===
section
section
noncomputable section
open NumberField
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
open IsDedekindDomain WithZero
open scoped NNReal
variable {p : ℕ}
namespace FinPlace
variable (v : FinPlace K)
public def step : ℝ := (v.resPrime.val : ℝ) ^ (v.e : ℝ)⁻¹
lemma one_lt_step : 1 < v.step :=
  Real.one_lt_rpow (by exact_mod_cast v.resPrime.property.one_lt)
    (inv_pos.mpr (by exact_mod_cast v.e_pos))
lemma step_pos : 0 < v.step := zero_lt_one.trans v.one_lt_step
lemma step_pow_e : v.step ^ v.e = v.resPrime.val :=
  Real.rpow_inv_natCast_pow (by positivity) v.e_pos.ne'
lemma step_pow_deg : v.step ^ v.deg = v.asIdeal.absNorm := by
  rw [deg, pow_mul, step_pow_e, absNorm_eq, Nat.cast_pow]
lemma one_lt_step_nn : (1 : ℝ≥0) < ⟨v.step, v.step_pos.le⟩ := v.one_lt_step
public def valToReal : ℤᵐ⁰ → ℝ :=
  fun z => (WithZeroMulInt.toNNReal v.one_lt_step_nn.ne_zero z : ℝ≥0)
lemma valToReal_nonneg (z) : 0 ≤ v.valToReal z := NNReal.coe_nonneg _
lemma valToReal_strictMono : StrictMono v.valToReal :=
  fun _ _ h => WithZeroMulInt.toNNReal_strictMono v.one_lt_step_nn h
private lemma toNNReal_exp {b : ℝ≥0} (hb : b ≠ 0) (n : ℤ) :
    (WithZeroMulInt.toNNReal hb (exp n) : ℝ) = (b : ℝ) ^ n := by
  rw [WithZeroMulInt.toNNReal_neg_apply _ (by simp), NNReal.coe_zpow]
  simp [WithZero.exp]
@[simp] lemma valToReal_zero : v.valToReal 0 = 0 := rfl
@[simp] lemma valToReal_one : v.valToReal 1 = 1 := by simp [valToReal]
@[simp] lemma valToReal_exp (n : ℤ) : v.valToReal (exp n) = v.step ^ n :=
  toNNReal_exp v.one_lt_step_nn.ne_zero n
lemma abv_eq_val (x : K) : v.abv x = v.valToReal (v.valuation K x) := by
  apply (pow_left_inj₀ (v.abv.nonneg _) (v.valToReal_nonneg _) v.deg_pos.ne').mp
  rw [abv_pow_deg, mathlib, FinitePlace.equivHeightOneSpectrum_symm_apply,
    FinitePlace.norm_embedding']
  generalize v.valuation K x = z
  by_cases hz : z = 0
  · simp [hz, zero_pow v.deg_pos.ne']
  rw [← exp_log hz, toNNReal_exp, valToReal_exp, ← zpow_natCast, ← zpow_mul, mul_comm,
    zpow_mul, zpow_natCast, step_pow_deg, NNReal.coe_natCast]
lemma abv_eq_step {x : K} (hx : x ≠ 0) :
    v.abv x = v.step ^ log (v.valuation K x) := by
  rw [abv_eq_val, ← valToReal_exp, exp_log (by simpa)]
lemma abv_eq_step_zpow_iff (x : K) (n : ℤ) :
    v.abv x = v.step ^ n ↔ v.valuation K x = exp n := by
  rw [abv_eq_val, ← valToReal_exp, v.valToReal_strictMono.injective.eq_iff]
lemma abv_le_step_zpow_iff (x : K) (n : ℤ) :
    v.abv x ≤ v.step ^ n ↔ v.valuation K x ≤ exp n := by
  rw [abv_eq_val, ← valToReal_exp, v.valToReal_strictMono.le_iff_le]
lemma exists_abv_eq_step_zpow (n : ℤ) : ∃ x, v.abv x = v.step ^ n := by
  simp_rw [abv_eq_step_zpow_iff]
  exact v.valuation_surjective K _
lemma abv_le_iff (x y : K) : v.abv x ≤ v.abv y ↔ v.valuation K x ≤ v.valuation K y := by
  rw [abv_eq_val, abv_eq_val, v.valToReal_strictMono.le_iff_le]
lemma abv_le_one_iff (x : K) : v.abv x ≤ 1 ↔ v.valuation K x ≤ 1 := by
  simpa using v.abv_le_iff x 1
lemma abv_le_one (x : 𝓞 K) : v.abv (x:K) ≤ 1 :=
  (v.abv_le_one_iff _).mpr (v.valuation_le_one x)
lemma abv_eq_one_iff (x : 𝓞 K) : v.abv (x:K) = 1 ↔ x ∉ v.asIdeal := by
  rw [← abv_lt_one_iff, not_lt, (v.abv_le_one x).ge_iff_eq]
lemma mem_pow_iff (x : 𝓞 K) (n : ℕ) :
    x ∈ v.asIdeal ^ n ↔ v.abv (x:K) ≤ v.step ^ (-(n:ℤ)) := by
  rw [abv_le_step_zpow_iff, RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_le_pow_iff_mem]
lemma isIntegral_iff (x : K) :
    IsIntegral ℤ x ↔ ∀ v : FinPlace K, v.abv x ≤ 1 := by
  refine ⟨fun h v => v.abv_le_one ⟨x,h⟩, ?_⟩
  intro h
  have hval : ∀ v : FinPlace K, v.valuation K x ≤ 1 := fun v => (v.abv_le_one_iff x).mp (h v)
  obtain ⟨y, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K x hval
  exact y.property
lemma valuation_resPrime :
    v.valuation K v.resPrime.val = exp (-(v.e : ℤ)) := by
  have hp := v.resPrime.property.ne_zero
  have he : v.e = multiplicity v.asIdeal (Ideal.span {(v.resPrime.val : 𝓞 K)}) := by
    rw [e, Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (v.asIdeal.under ℤ),
      under_int, Ideal.map_span, Set.image_singleton, map_natCast]
    apply Ideal.map_ne_bot_of_ne_bot
    rw [under_int]
    simpa
  rw [← map_natCast (algebraMap (𝓞 K) K), HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_eq_exp_neg_multiplicity (by exact_mod_cast hp), he]
lemma abv_resPrime :
    v.abv v.resPrime.val = (v.resPrime.val : ℝ)⁻¹ := by
  rw [abv_eq_val, valuation_resPrime, valToReal_exp, zpow_neg, zpow_natCast, step_pow_e]
lemma abv_resPrime_lt_one : v.abv v.resPrime.val < 1 := by
  rw [abv_resPrime]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v.resPrime.property.one_lt)
lemma isNontrivial : v.abv.IsNontrivial :=
  ⟨_, by exact_mod_cast v.resPrime.property.ne_zero, v.abv_resPrime_lt_one.ne⟩
end FinPlace
lemma abv_le_one_of_isIntegral {R : Type*} [CommRing R] [Nontrivial R]
    {w : AbsoluteValue R ℝ} (hw : IsNonarchimedean w)
    {x : R} (hx : IsIntegral ℤ x) : w x ≤ 1 := by
  let u : Valuation R ℝ≥0 :=
    { toFun := fun x => ⟨w x, w.nonneg x⟩
      map_zero' := Subtype.ext (map_zero w)
      map_one' := Subtype.ext (map_one w)
      map_mul' := fun x y => Subtype.ext (map_mul w x y)
      map_add_le_max' := fun x y => by
        rcases le_max_iff.mp (hw x y) with h | h
        · exact le_max_iff.mpr (Or.inl (NNReal.coe_le_coe.mp h))
        · exact le_max_iff.mpr (Or.inr (NNReal.coe_le_coe.mp h)) }
  exact (Valuation.integer.integers u).isIntegral_iff_v_le_one.mp hx.tower_top
namespace FinPlace
variable (v : FinPlace K)
lemma isEquiv_iff {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) :
    v.abv.IsEquiv w ↔ ∀ x : 𝓞 K, x ∈ v.asIdeal ↔ w x < 1 := by
  refine ⟨fun h x => (v.abv_lt_one_iff x).symm.trans h.lt_one_iff, ?_⟩
  intro h
  refine AbsoluteValue.isEquiv_of_lt_one_imp v.isNontrivial ?_
  intro x hx
  obtain ⟨a, b, e⟩ := v.exists_primeCompl_mul_eq_of_integer x ((v.abv_le_one_iff x).mp hx.le)
  change x * (b.val:K) = a at e
  have hb : b.val ∉ v.asIdeal := b.property
  have ha : a ∈ v.asIdeal := by
    rw [← abv_lt_one_iff, ← e, map_mul, (v.abv_eq_one_iff _).mpr hb, mul_one]
    exact hx
  have bw : w (b.val:K) = 1 :=
    (abv_le_one_of_isIntegral hw b.val.property).antisymm
      (not_lt.mp ((h _).not.mp hb))
  have aw := (h _).mp ha
  rw [← e, map_mul, bw, mul_one] at aw
  exact aw
lemma eq_of_equiv {v v' : FinPlace K} (h : v.abv.IsEquiv v'.abv) : v = v' := by
  apply HeightOneSpectrum.ext
  exact Ideal.ext fun x =>
    (v.abv_lt_one_iff x).symm.trans (h.lt_one_iff.trans (v'.abv_lt_one_iff x))
lemma abv_injective : Function.Injective (abv (K := K)) := fun _ _ h =>
  eq_of_equiv (h ▸ AbsoluteValue.IsEquiv.rfl)
lemma exists_equiv {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) (hn : w.IsNontrivial) :
    ∃ v : FinPlace K, v.abv.IsEquiv w := by
  have hle (x : 𝓞 K) := abv_le_one_of_isIntegral hw x.property
  let I : Ideal (𝓞 K) :=
    { carrier := {x | w x < 1}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change w _ < 1
        exact (hw x y).trans_lt (max_lt hx hy)
      smul_mem' := by
        intro a x hx
        change w (↑a * ↑x) < 1
        rw [map_mul]
        exact (mul_le_of_le_one_left (w.nonneg _) (hle a)).trans_lt hx }
  have prime : I.IsPrime := by
    constructor
    · exact ((Ideal.eq_top_iff_one I).not).mpr (show ¬w ((1:𝓞 K) : K) < 1 by simp)
    · intro x y h
      change w (↑x * ↑y) < 1 at h
      rw [map_mul] at h
      by_contra! e
      exact h.not_ge (one_le_mul_of_one_le_of_one_le (not_lt.mp e.1) (not_lt.mp e.2))
  have bot : I ≠ ⊥ := by
    intro he
    have aux (x : 𝓞 K) (hx : x ≠ 0) : w x = 1 := by
      refine (hle x).antisymm (not_lt.mp ?_)
      change x ∉ I
      rwa [he, Ideal.mem_bot]
    obtain ⟨z, hz, wz⟩ := hn
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (𝓞 K) z
    rw [map_div₀, ← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap,
      aux, aux, div_one] at wz
    · exact wz rfl
    · rintro rfl; simp at hz
    · rintro rfl; simp at hz
  let v : FinPlace K := ⟨I, prime, bot⟩
  exact ⟨v, (v.isEquiv_iff hw).mpr fun _ => Iff.rfl⟩
lemma abv_eq_of_equiv {w : AbsoluteValue K ℝ} (h : v.abv.IsEquiv w)
    (hp : w v.resPrime.val = (v.resPrime.val : ℝ)⁻¹) : v.abv = w := by
  obtain ⟨r, _, e⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp h
  have hr : r = 1 := by
    apply (Real.rpow_right_inj
      (v.abv.pos (by exact_mod_cast v.resPrime.property.ne_zero)) v.abv_resPrime_lt_one.ne).mp
    rw [Real.rpow_one]
    exact (congrFun e _).trans (hp.trans v.abv_resPrime.symm)
  subst r
  ext x
  simpa using congrFun e x
@[simp] lemma abv_comap (f : K →+* L) (w : FinPlace L) (x : K) :
    (w.comap f).abv x = w.abv (f x) := by
  let u := w.abv.comp f.injective
  have hu : IsNonarchimedean u := by
    intro x y
    change w.abv (f (x+y)) ≤ _
    rw [map_add]
    exact w.isNonarchimedean ..
  have e : (w.comap f).abv = u := by
    apply abv_eq_of_equiv
    · rw [isEquiv_iff _ hu]
      intro y
      rw [mem_comap_asIdeal, ← abv_lt_one_iff]
      rfl
    · rw [resPrime_comap]
      change w.abv (f _) = _
      rw [map_natCast, abv_resPrime]
  rw [e]
  rfl
end FinPlace
namespace PPlace
lemma abv_p (v : PPlace K p) : v.val.abv p = (p : ℝ)⁻¹ := by
  simpa only [v.property] using v.val.abv_resPrime
@[simp] lemma abv_comap (f : K →+* L) (w : PPlace L p) (x : K) :
    (w.comap f).val.abv x = w.val.abv (f x) :=
  FinPlace.abv_comap ..
lemma exists_abv_eq {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w)
    (h : p.Prime) (hp : w p = (p : ℝ)⁻¹) :
    ∃ v : PPlace K p, v.val.abv = w := by
  have hl : w p < 1 := by rw [hp]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast h.one_lt)
  obtain ⟨v, hv⟩ := FinPlace.exists_equiv hw ⟨p, by exact_mod_cast h.ne_zero, hl.ne⟩
  have e : v.resPrime.val = p := by
    rw [← v.prime_mem_iff p h, ← FinPlace.abv_lt_one_iff, hv.lt_one_iff]
    simpa
  exact ⟨⟨v, e⟩, v.abv_eq_of_equiv hv (by rwa [e])⟩
lemma abv_injective :
    Function.Injective (fun v : PPlace K p => v.val.abv) :=
  FinPlace.abv_injective.comp Subtype.val_injective
end PPlace
lemma FinPlace.rat_resPrime_injective : Function.Injective (resPrime (K := ℚ)) := by
  intro v w h
  apply HeightOneSpectrum.ext
  refine Ideal.ext fun x => ?_
  let n := Rat.ringOfIntegersEquiv x
  have e : x = (n : 𝓞 ℚ) := Rat.ringOfIntegersEquiv.injective (by rw [map_intCast]; rfl)
  rw [e, intCast_mem, intCast_mem, h]
public instance : Subsingleton (PPlace ℚ p) :=
  ⟨fun v w => Subtype.ext (FinPlace.rat_resPrime_injective
    (Subtype.ext (v.property.trans w.property.symm)))⟩
namespace Place
variable (v : Place K)
@[simp] lemma abv_comap (f : K →+* L) (w : Place L) (x : K) :
    (w.comap f).abv x = w.abv (f x) := by
  cases w with
  | inf _ => rfl
  | fin _ => exact FinPlace.abv_comap ..
lemma isNontrivial : v.abv.IsNontrivial := by
  obtain ⟨x, hx⟩ := v.exists_one_lt_abv
  exact ⟨x, v.abv.pos_iff.mp (zero_lt_one.trans hx), hx.ne'⟩
lemma not_isEquiv_fin_inf (w : FinPlace K) (z : InfinitePlace K) :
    ¬w.abv.IsEquiv z.val := by
  intro h
  have hp : z w.resPrime.val < 1 := h.lt_one_iff.mp w.abv_resPrime_lt_one
  rw [InfinitePlace.map_natCast] at hp
  exact hp.not_ge (by exact_mod_cast w.resPrime.property.one_lt.le)
lemma isEquiv_iff_eq (w : Place K) : v.abv.IsEquiv w.abv ↔ v = w := by
  refine ⟨fun h => ?_, by rintro rfl; exact AbsoluteValue.IsEquiv.rfl⟩
  cases v <;> cases w
  · exact congrArg inf (InfinitePlace.eq_iff_isEquiv.mpr h)
  · exact False.elim (not_isEquiv_fin_inf _ _ h.symm)
  · exact False.elim (not_isEquiv_fin_inf _ _ h)
  · exact congrArg fin (FinPlace.eq_of_equiv h)
lemma abv_injective : Function.Injective (abv (K := K)) :=
  fun v w h => (v.isEquiv_iff_eq w).mp (h ▸ AbsoluteValue.IsEquiv.rfl)
lemma ext {v w : Place K} (h : ∀ x, v.abv x = w.abv x) : v = w :=
  abv_injective (AbsoluteValue.ext h)
@[simp] lemma comap_id : v.comap (RingHom.id K) = v :=
  ext (by simp)
lemma comap_comp {M : Type*} [Field M] [NumberField M]
    (f : L →+* K) (g : M →+* L) : v.comap (f.comp g) = (v.comap f).comap g :=
  ext (by simp)
lemma rat_base_injective : Function.Injective (base (K := ℚ)) := by
  intro v w h
  cases v <;> cases w <;> simp at h
  · exact congrArg inf (Subsingleton.elim ..)
  · exact congrArg fin (FinPlace.rat_resPrime_injective h)
lemma finite_isInf : {v : Place K | v.IsInf}.Finite := by
  apply (Set.finite_range (inf (K := K))).subset
  intro v h
  cases v
  · exact ⟨_,rfl⟩
  · exact False.elim (not_isInf_fin _ h)
open Filter
lemma eventually_not_isInf : ∀ᶠ v : Place K in cofinite, ¬v.IsInf := by
  simpa [eventually_cofinite] using finite_isInf (K := K)
lemma eventually_iff_fin {P : Place K → Prop} :
    (∀ᶠ v in cofinite, P v) ↔ ∀ᶠ w in cofinite, P (fin w) := by
  rw [eventually_cofinite, eventually_cofinite]
  refine ⟨fun h => h.preimage (f := fin) (fun _ _ _ _ => fin.inj), fun h => ?_⟩
  apply (finite_isInf.union (h.image fin)).subset
  intro v hv
  cases v
  · exact Or.inl (isInf_inf _)
  · exact Or.inr ⟨_, hv, rfl⟩
lemma eventually_one {x : K} (hx : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.abv x = 1 := by
  rw [eventually_iff_fin]
  have h : ∀ᶠ w : FinPlace K in cofinite, w.mathlib x = 1 := by
    rw [eventually_cofinite]
    exact ((FinitePlace.hasFiniteMulSupport hx : {w : FinitePlace K | w x ≠ 1}.Finite).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn)
  filter_upwards [h] with w hw
  apply (pow_left_inj₀ ((fin w).abv.nonneg _) zero_le_one w.deg_pos.ne').mp
  rwa [abv_fin, w.abv_pow_deg, one_pow]
lemma hasFiniteMulSupport {x : K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport (fun v : Place K => v.abv x) :=
  eventually_cofinite.mp (eventually_one hx)
lemma eventually_le_one (x : K) :
    ∀ᶠ v : Place K in cofinite, v.abv x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  exact (eventually_one hx).mono fun _ h => h.le
lemma eventually_log (x : K) :
    ∀ᶠ v : Place K in cofinite, Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  filter_upwards [eventually_one hx] with v hv
  rw [hv, Real.log_one]
lemma hasFiniteSupport_log (x : K) :
    Function.HasFiniteSupport (fun v : Place K => Real.log (v.abv x)) :=
  eventually_cofinite.mp (eventually_log x)
end Place
lemma FinPlace.abv_lt_step_iff (v : FinPlace K) (x : K) :
    v.abv x < v.step ↔ v.abv x ≤ 1 := by
  refine ⟨?_, fun h => h.trans_lt v.one_lt_step⟩
  by_cases hx : x = 0
  · simp [hx]
  rw [v.abv_eq_step hx]
  generalize log (v.valuation K x) = n
  intro h
  rw [← zpow_zero v.step, zpow_le_zpow_iff_right₀ v.one_lt_step]
  exact Int.le_of_lt_add_one ((zpow_lt_zpow_iff_right₀ v.one_lt_step).mp (by simpa using h))
lemma FinPlace.finite_resPrime (K : Type*) [Field K] [NumberField K] (p : ℕ) :
    {v : FinPlace K | v.resPrime.val = p}.Finite := by
  by_cases h : p.Prime
  · have hf := Place.eventually_iff_fin.mp
      (Place.eventually_one (x := (p : K)) (by exact_mod_cast h.ne_zero))
    apply (Filter.eventually_cofinite.mp hf).subset
    rintro v rfl
    exact v.abv_resPrime_lt_one.ne
  · apply Set.finite_empty.subset
    rintro v rfl
    exact (h v.resPrime.property).elim
public instance : Fintype (PPlace K p) :=
  (FinPlace.finite_resPrime K p).fintype
lemma Place.finite_base (K : Type*) [Field K] [NumberField K] (b : Option Nat.Primes) :
    {v : Place K | v.base = b}.Finite := by
  cases b with
  | none => exact finite_isInf
  | some p =>
    apply ((FinPlace.finite_resPrime K p.val).image fin).subset
    rintro (_ | w) h
    · cases h
    · exact ⟨w, congrArg Subtype.val (Option.some.inj h), rfl⟩
public instance (b : Option Nat.Primes) : Finite {v : Place K // v.base = b} :=
  (Place.finite_base K b).to_subtype
lemma Place.finite_comap (f : K →+* L) (v : Place K) :
    {w : Place L | w.comap f = v}.Finite := by
  apply (finite_base L v.base).subset
  rintro w rfl
  exact (w.base_comap f).symm
public instance : Countable (Place K) :=
  Countable.of_equiv _ (Equiv.sigmaFiberEquiv Place.base)
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Padic ===
section
section
noncomputable section
open NumberField
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
namespace PPlace
variable (p : ℕ) [Fact p.Prime]
variable {F : Type*} [NormedField F] [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F]
lemma exists_place (σ : K →+* F) :
    ∃ v : PPlace K p, v.val.abv = NumberField.place σ := by
  refine exists_abv_eq ?_ Fact.out ?_
  · intro x y
    change ‖σ (x+y)‖ ≤ max ‖σ x‖ ‖σ y‖
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max ..
  · change ‖σ p‖ = _
    rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap', Padic.norm_p]
public def ofHom (σ : K →+* F) : PPlace K p :=
  (exists_place p σ).choose
@[simp] lemma abv_ofHom (σ : K →+* F) (x) :
    (ofHom p σ).val.abv x = ‖σ x‖ := by
  change _ = NumberField.place σ x
  rw [ofHom, (exists_place p σ).choose_spec]
variable {p}
lemma ofHom_eq_iff (σ : K →+* F) (v : PPlace K p) :
    ofHom p σ = v ↔ ∀ x, ‖σ x‖ = v.val.abv x := by
  refine ⟨?_, fun h => abv_injective (AbsoluteValue.ext (by simpa))⟩
  rintro rfl
  simp
@[simp] lemma comap_ofHom (σ : L →+* F) (f : K →+* L) :
    (ofHom p σ).comap f = ofHom p (σ.comp f) :=
  ((ofHom_eq_iff _ _).mpr (by simp)).symm
public abbrev ofEmb (σ : K →+* PadicAlgCl p) := ofHom p σ
public instance : Nonempty (PPlace K p) := ⟨ofEmb (Classical.arbitrary _)⟩
variable (v : PPlace K p)
lemma abv_ratCast (x : ℚ) : v.val.abv x = ‖(x : ℚ_[p])‖ := by
  have h : v.comap (Rat.castHom K) = ofHom p (Rat.castHom ℚ_[p]) := Subsingleton.elim ..
  simpa using ((ofHom_eq_iff _ _).mp h.symm x).symm
lemma exists_padicMap :
    ∃ f : ℚ_[p] →+* v.place.Completion, ∀ x, ‖f x‖ = ‖x‖ := by
  let w := v.comap (Rat.castHom K)
  let f := Rat.castHom ℚ_[p]
  let g := (algebraMap K v.place.Completion).comp (Rat.castHom K)
  have hf (x : ℚ) : ‖f x‖ = w.place.abv x := (v.abv_ratCast x).symm.trans
    (v.abv_comap (Rat.castHom K) x).symm
  have hg (x : ℚ) : ‖g x‖ = w.place.abv x := by simp only [w, g, RingHom.comp_apply,
    Place.norm_algebraMap, abv_place, abv_comap]
  have surj : Function.Surjective (w.place.extend f hf) := by
    intro x
    apply (w.place.extend_isometry f hf).isClosedEmbedding.isClosed_range.closure_subset
    apply closure_mono _ (Padic.denseRange_ratCast p x)
    rintro _ ⟨q, rfl⟩
    exact ⟨_, w.place.extend_apply f hf q⟩
  let e := RingEquiv.ofBijective _ ⟨(w.place.extend f hf).injective, surj⟩
  refine ⟨(w.place.extend g hg).comp e.symm.toRingHom, ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  change ‖w.place.extend g hg (e.symm (e y))‖ = _
  rw [RingEquiv.symm_apply_apply, Place.norm_extend]
  exact (w.place.norm_extend f hf y).symm
public instance : NormedAlgebra ℚ_[p] v.place.Completion where
  toAlgebra := v.exists_padicMap.choose.toAlgebra
  norm_smul_le x y := by
    change ‖v.exists_padicMap.choose x * y‖ ≤ _
    rw [norm_mul, v.exists_padicMap.choose_spec]
variable (p) in
open IntermediateField in
omit [IsUltrametricDist F] in
lemma exists_intermediate (σ : K →+* F) :
    ∃ E : IntermediateField ℚ_[p] F, FiniteDimensional ℚ_[p] E ∧ ∀ x, σ x ∈ E := by
  have : CharZero F := (RingHom.charZero_iff σ.injective).mp inferInstance
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  have h : IsIntegral ℚ_[p] (σ α) :=
    ((Algebra.IsIntegral.isIntegral (R := ℚ) α).map σ.toRatAlgHom).tower_top
  let E := ℚ_[p]⟮σ α⟯
  refine ⟨E, adjoin.finiteDimensional h, fun x => ?_⟩
  have he : ⊤ ≤ (E.restrictScalars ℚ).comap σ.toRatAlgHom := by
    rw [← hα, adjoin_le_iff, Set.singleton_subset_iff]
    exact mem_adjoin_simple_self _ _
  exact he (show x ∈ (⊤ : IntermediateField ℚ K) from mem_top)
public instance : FiniteDimensional ℚ_[p] v.place.Completion := by
  obtain ⟨E, fd, h⟩ := exists_intermediate p (algebraMap K v.place.Completion)
  let ι := E.val.toLinearMap
  apply FiniteDimensional.of_surjective ι
  intro x
  refine v.place.denseRange_algebraMap.induction_on (p := fun x => x ∈ ι.range) x ?_ ?_
  · exact ι.range.closed_of_finiteDimensional
  · intro y
    exact ⟨⟨_, h y⟩, rfl⟩
public instance proper : ProperSpace v.place.Completion :=
  FiniteDimensional.proper ℚ_[p] _
lemma continuous_algHom (τ : v.place.Completion →ₐ[ℚ_[p]] F) : Continuous τ :=
  τ.toLinearMap.continuous_of_finiteDimensional
lemma exists_extension (σ : K →+* F) (h : ofHom p σ = v) :
    ∃ τ : v.place.Completion →ₐ[ℚ_[p]] F, ∀ x, τ (algebraMap K _ x) = σ x := by
  obtain ⟨E, fd, hE⟩ := exists_intermediate p σ
  have : CompleteSpace E := FiniteDimensional.complete ℚ_[p] _
  let f := σ.codRestrict E hE
  have hf (x) : ‖f x‖ = v.place.abv x := ((ofHom_eq_iff σ v).mp h x)
  let g := E.val.toRingHom.comp (v.place.extend f hf)
  have hg : Continuous g :=
    continuous_subtype_val.comp (v.place.extend_isometry f hf).continuous
  have : CharZero F := (RingHom.charZero_iff σ.injective).mp inferInstance
  have comm (r : ℚ_[p]) : g (algebraMap ℚ_[p] _ r) = algebraMap ℚ_[p] F r := by
    refine (Padic.denseRange_ratCast p).induction_on r ?_ ?_
    · exact isClosed_eq (hg.comp (continuous_algebraMap ..)) (continuous_algebraMap ..)
    · intro q
      simp
  refine ⟨{ g with commutes' := comm }, fun x => ?_⟩
  exact congrArg Subtype.val (v.place.extend_apply f hf x)
lemma ofHom_restrict (τ : v.place.Completion →ₐ[ℚ_[p]] F) :
    ofHom p (τ.toRingHom.comp (algebraMap K _)) = v := by
  symm
  apply Subtype.ext
  apply FinPlace.eq_of_equiv
  apply AbsoluteValue.isEquiv_of_lt_one_imp v.val.isNontrivial
  intro x hx
  have hy : ‖algebraMap K v.place.Completion x‖ < 1 := by simpa
  rw [← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one] at hy
  rw [abv_ofHom, ← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one]
  simpa [Function.comp_def] using ((v.continuous_algHom τ).tendsto 0).comp hy
lemma norm_algHom (τ : v.place.Completion →ₐ[ℚ_[p]] F) (y) : ‖τ y‖ = ‖y‖ := by
  refine v.place.denseRange_algebraMap.induction_on y ?_ ?_
  · exact isClosed_eq (v.continuous_algHom τ).norm continuous_norm
  · intro x
    rw [Place.norm_algebraMap]
    exact (ofHom_eq_iff _ _).mp (v.ofHom_restrict τ) x
lemma algHom_ext {τ₁ τ₂ : v.place.Completion →ₐ[ℚ_[p]] F}
    (h : ∀ x : K, τ₁ (algebraMap K _ x) = τ₂ (algebraMap K _ x)) :
    τ₁ = τ₂ :=
  DFunLike.coe_injective <| v.place.denseRange_algebraMap.equalizer
    (v.continuous_algHom _) (v.continuous_algHom _) (funext h)
public def extension (σ : K →+* F) (h : ofHom p σ = v) :
    v.place.Completion →ₐ[ℚ_[p]] F :=
  (v.exists_extension σ h).choose
@[simp] lemma extension_apply (σ : K →+* F) (h : ofHom p σ = v) (x) :
    v.extension σ h (algebraMap K _ x) = σ x :=
  (v.exists_extension σ h).choose_spec x
variable (F) in
public def extensionEquiv :
    {σ : K →+* F // ofHom p σ = v} ≃ (v.place.Completion →ₐ[ℚ_[p]] F) where
  toFun σ := v.extension σ.val σ.property
  invFun τ := ⟨_, v.ofHom_restrict τ⟩
  left_inv _ := Subtype.ext (RingHom.ext (v.extension_apply _ _))
  right_inv _ := v.algHom_ext (v.extension_apply _ _)
public def embedding : K →+* PadicAlgCl p :=
  ((v.extensionEquiv _).symm IsAlgClosed.lift).val
@[simp] lemma ofHom_embedding : ofHom p v.embedding = v :=
  ((v.extensionEquiv _).symm IsAlgClosed.lift).property
@[simp] lemma ofEmb_embedding : ofEmb v.embedding = v := v.ofHom_embedding
@[simp] lemma norm_embedding (x : K) : ‖v.embedding x‖ = v.val.abv x :=
  (ofHom_eq_iff _ _).mp v.ofHom_embedding x
lemma ofHom_postcomp {F' : Type*} [NormedField F'] [NormedAlgebra ℚ_[p] F']
    [IsUltrametricDist F'] (σ : K →+* F) (f : F →ₐ[ℚ_[p]] F') :
    ofHom p (f.toRingHom.comp σ) = ofHom p σ := by
  let u := ofHom p σ
  let τ := f.comp (u.extension σ rfl)
  have : f.toRingHom.comp σ = τ.toRingHom.comp (algebraMap K _) := by
    ext x
    change f (σ x) = f (u.extension σ _ _)
    rw [extension_apply]
  rw [this]
  exact u.ofHom_restrict τ
lemma ofHom_eq_iff_exists_aut [Normal ℚ_[p] F] (σ τ : K →+* F) :
    ofHom p σ = ofHom p τ ↔ ∃ g : Gal(F/ℚ_[p]), ∀ x, g (σ x) = τ x := by
  refine ⟨fun h => ?_, ?_⟩
  · let u := ofHom p τ
    let a := u.extension σ h
    let b := u.extension τ rfl
    let : Algebra u.place.Completion F := a.toRingHom.toAlgebra
    let : IsScalarTower ℚ_[p] u.place.Completion F :=
      IsScalarTower.of_algebraMap_eq (fun x => (a.commutes x).symm)
    let f := b.liftNormal F
    refine ⟨AlgEquiv.ofBijective f (AlgHom.normal_bijective _ _ _ _), fun x => ?_⟩
    have e := b.liftNormal_commutes F (algebraMap K _ x)
    change f (a _) = b _ at e
    rw [show a _ = σ x from u.extension_apply .., show b _ = τ x from u.extension_apply ..] at e
    exact e
  · rintro ⟨g,h⟩
    rw [show τ = g.toAlgHom.toRingHom.comp σ from (RingHom.ext h).symm,
      ofHom_postcomp]
end PPlace
namespace FinPlace
open scoped nonZeroDivisors
theorem exists_common_principal_pow (K : Type*) [Field K] [NumberField K] :
    ∃ n : ℕ, 0 < n ∧ ∀ w : FinPlace K, ∃ x : 𝓞 K, Ideal.span {x} = w.asIdeal ^ n := by
  let : Fintype (ClassGroup (𝓞 K)) :=
    ClassGroup.fintypeOfAdmissibleOfFinite ℚ K AbsoluteValue.absIsAdmissible
  let n := Fintype.card (ClassGroup (𝓞 K))
  refine ⟨n, Fintype.card_pos, fun w => ?_⟩
  let I : (Ideal (𝓞 K))⁰ := ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩
  have : Submodule.IsPrincipal (w.asIdeal ^ n) := by
    apply (ClassGroup.mk0_eq_one_iff (I ^ n).property).mp
    change ClassGroup.mk0 (I ^ n) = 1
    rw [map_pow]
    exact pow_card_eq_one
  obtain ⟨x,h⟩ := Submodule.IsPrincipal.principal (w.asIdeal ^ n)
  exact ⟨x,h.symm⟩
open IsDedekindDomain
lemma abv_of_span_eq_pow (v : FinPlace K) {x : 𝓞 K} {n : ℕ}
    (h : Ideal.span {x} = v.asIdeal ^ n) :
    v.abv x = (v.step ^ n)⁻¹ := by
  have hx : x ≠ 0 :=
    mt Ideal.span_singleton_eq_bot.mpr (h.symm ▸ pow_ne_zero _ v.ne_bot)
  rw [← zpow_natCast, ← zpow_neg, abv_eq_step_zpow_iff, RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity hx,
    h, multiplicity_pow_self v.ne_bot v.irreducible.not_isUnit]
lemma abv_of_span_eq_pow_ne {v w : FinPlace K} {x : 𝓞 K} {n : ℕ}
    (h : Ideal.span {x} = v.asIdeal ^ n) (hw : w ≠ v) :
    w.abv x = 1 := by
  rw [abv_eq_one_iff, ← Ideal.span_singleton_le_iff_mem, h]
  exact fun hle => hw.symm (HeightOneSpectrum.ext
    (v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.IsPrime.le_of_pow_le hle)))
end FinPlace
namespace PPlace
variable {p : ℕ} [Fact p.Prime] (v : PPlace K p)
lemma card_fiber (F : Type*) [NormedField F] [NormedAlgebra ℚ_[p] F]
    [IsUltrametricDist F] [IsAlgClosed F] :
    Nat.card {σ : K →+* F // ofHom p σ = v} = v.val.deg := by
  have : CharZero F :=
    (RingHom.charZero_iff (algebraMap ℚ_[p] F).injective).mp inferInstance
  obtain ⟨n, hn, h⟩ := FinPlace.exists_common_principal_pow K
  obtain ⟨x, hx⟩ := h v.val
  have hp : ‖(p : F)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap', Padic.norm_p]
  have hq : ‖(v.val.asIdeal.absNorm : F)‖ = (v.val.asIdeal.absNorm : ℝ)⁻¹ := by
    rw [v.val.absNorm_eq, v.property, Nat.cast_pow, Nat.cast_pow, norm_pow, hp, inv_pow]
  have hz (z : ℤ) : ‖(z : F)‖ = ‖(z.natAbs : F)‖ := by
    rcases Int.natAbs_eq z with h | h
    · exact congrArg norm (by conv => lhs; rw [h, Int.cast_natCast])
    · calc ‖(z : F)‖ = ‖-(z.natAbs : F)‖ := congrArg norm (by
              conv => lhs; rw [h, Int.cast_neg, Int.cast_natCast])
           _ = _ := norm_neg _
  rw [Nat.card_eq_fintype_card]
  refine (pow_right_strictAnti₀ (a := v.val.abv x) ?_ ?_).injective ?_
  · rw [v.val.abv_of_span_eq_pow hx]
    exact inv_pos.mpr (pow_pos v.val.step_pos n)
  · rw [v.val.abv_of_span_eq_pow hx]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ v.val.one_lt_step hn.ne')
  calc
    _ = ∏ _ : {σ : K →+* F // ofHom p σ = v}, v.val.abv x := by simp
    _ = ∏ σ : K →+* F, ‖σ x‖ := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun σ => ofHom p σ = v)]
      have h1 (σ : {σ : K →+* F // ofHom p σ = v}) : ‖σ.val x‖ = v.val.abv x :=
        (ofHom_eq_iff _ _).mp σ.property x
      have h2 (σ : {σ : K →+* F // ¬ofHom p σ = v}) : ‖σ.val x‖ = 1 := by
        rw [← abv_ofHom p]
        exact FinPlace.abv_of_span_eq_pow_ne hx fun h => σ.property (Subtype.ext h)
      simp_rw [h1, h2, Finset.prod_const_one, mul_one]
    _ = ‖algebraMap ℚ F (Algebra.norm ℚ (x:K))‖ := by
      rw [Algebra.norm_eq_prod_embeddings, norm_prod,
        ← Equiv.prod_comp (RingHom.equivRatAlgHom K F)]
      rfl
    _ = _ := by
      rw [← Algebra.coe_norm_int, map_intCast, hz, ← Ideal.absNorm_span_singleton, hx, map_pow,
        Nat.cast_pow, norm_pow, hq, v.val.abv_of_span_eq_pow hx, inv_pow, inv_pow,
        ← v.val.step_pow_deg, ← pow_mul, ← pow_mul, mul_comm]
lemma finrank : Module.finrank ℚ_[p] v.place.Completion = v.val.deg := by
  rw [← v.card_fiber (PadicAlgCl p), Nat.card_congr (v.extensionEquiv _),
    Nat.card_eq_fintype_card, AlgHom.card]
end PPlace
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Approx ===
section
noncomputable section
open NumberField Function Filter
open IsDedekindDomain
open scoped Classical nonZeroDivisors
namespace OAI.NumberTheory.Transcendence.Arith
variable {K : Type*} [Field K] [NumberField K] {ι : Type*}
namespace Place
public instance (v : Place K) : ProperSpace v.Completion := by
  cases v with
  | inf w => exact Infinity.proper w
  | fin w =>
    have : Fact w.resPrime.val.Prime := ⟨w.resPrime.property⟩
    exact PPlace.proper (⟨w,rfl⟩ : PPlace K w.resPrime.val)
private lemma denseRange_finite [Finite ι] {v : ι → Place K} (hv : Injective v) :
    DenseRange (algebraMap K ((i : ι) → (v i).Completion)) := by
  have h := AbsoluteValue.denseRange_algebraMap_pi (fun i => (v i).isNontrivial)
    (fun _ _ hij he => hij (hv ((isEquiv_iff_eq _ _).mp he)))
  let f (i) := (algebraMap K (v i).Completion).comp (WithAbs.equiv (v i).abv).toRingHom
  have hc i : Continuous (f i) :=
    ((v i).isometry_comp_withAbs _ (v i).norm_algebraMap).continuous
  have hd i : DenseRange (f i) := by
    apply (v i).denseRange_algebraMap.mono
    rintro _ ⟨x,rfl⟩
    exact ⟨WithAbs.toAbs _ x, rfl⟩
  exact (DenseRange.piMap hd).comp h (.piMap hc)
lemma denseRange_algebraMap_pi {v : ι → Place K} (hv : Injective v) :
    DenseRange (algebraMap K ((i : ι) → (v i).Completion)) := by
  intro y
  rw [mem_closure_iff]
  intro s hs hy
  obtain ⟨I,u,h,hle⟩ := isOpen_pi_iff.mp hs y hy
  have ho : IsOpen (Set.univ.pi fun i : I => u i) :=
    isOpen_set_pi Set.finite_univ (fun i _ => (h i i.property).1)
  obtain ⟨x,hx⟩ := (denseRange_finite (v := fun i : I => v i)
    (hv.comp Subtype.val_injective)).exists_mem_open ho
    ⟨fun i => y i, fun i _ => (h i i.property).2⟩
  exact ⟨_, hle (fun i hi => hx (i := ⟨i,hi⟩) trivial), x, rfl⟩
lemma denseRange_diagonal (K : Type*) [Field K] [NumberField K] :
    DenseRange (algebraMap K ((v : Place K) → v.Completion)) :=
  denseRange_algebraMap_pi injective_id
lemma weak_approx {v : ι → Place K} (hv : Injective v) {s : Set ι} (hs : s.Finite)
    (a : (i : ι) → (v i).Completion) {ε : ι → ℝ} (hε : ∀ i ∈ s, 0 < ε i) :
    ∃ x : K, ∀ i ∈ s, ‖algebraMap K _ x - a i‖ < ε i := by
  have ho : IsOpen (s.pi fun i => Metric.ball (a i) (ε i)) :=
    isOpen_set_pi hs (fun _ _ => Metric.isOpen_ball)
  obtain ⟨x,hx⟩ := (denseRange_algebraMap_pi hv).exists_mem_open ho
    ⟨a, fun i hi => Metric.mem_ball_self (hε i hi)⟩
  refine ⟨x, fun i hi => ?_⟩
  rw [← dist_eq_norm]
  exact hx i hi
end Place
namespace FinPlace
lemma exists_small_step (v : FinPlace K) {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, v.step ^ (-(n:ℤ)) < r := by
  simp_rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact exists_pow_lt_of_lt_one hr (inv_lt_one_of_one_lt₀ v.one_lt_step)
lemma crt {s : Set (FinPlace K)} (hs : s.Finite)
    (a : FinPlace K → 𝓞 K) {ε : FinPlace K → ℝ} (hε : ∀ v ∈ s, 0 < ε v) :
    ∃ b : 𝓞 K, ∀ v ∈ s, v.abv ((b:K) - a v) < ε v := by
  choose! n hn using (fun v hv => exists_small_step v (hε v hv))
  obtain ⟨b,hb⟩ := exists_forall_sub_mem_ideal (s := hs.toFinset)
    (fun v => v.asIdeal) n (fun v _ => v.prime)
    (fun _ _ _ _ h e => h (HeightOneSpectrum.ext e)) (fun v => a v)
  refine ⟨b, fun v hv => ?_⟩
  exact ((v.mem_pow_iff _ _).mp (hb v (hs.mem_toFinset.mpr hv))).trans_lt (hn v hv)
lemma integral_cutoff {s : Set (FinPlace K)} (hs : s.Finite)
    {ε : FinPlace K → ℝ} (hε : ∀ v ∈ s, 0 < ε v)
    {R : FinPlace K → ℝ} (hR : ∀ v, 0 < R v) (hR' : ∀ᶠ v in cofinite, 1 ≤ R v) :
    ∃ b : 𝓞 K, (∀ v ∈ s, v.abv ((b:K) - 1) < ε v) ∧
      ∀ v ∉ s, v.abv (b:K) ≤ R v := by
  let e v := if v ∈ s then ε v else R v
  obtain ⟨b,hb⟩ := crt (hs.union (eventually_cofinite.mp hR'))
    (fun v => if v ∈ s then 1 else 0) (ε := e)
    (by intro v _; dsimp [e]; split; exact hε v ‹_›; exact hR v)
  refine ⟨b, fun v hv => ?_, fun v hv => ?_⟩
  · simpa [e, hv] using hb v (Or.inl hv)
  · by_cases h : 1 ≤ R v
    · exact (v.abv_le_one b).trans h
    simpa [e, hv] using (hb v (Or.inr h)).le
lemma strong_approx (a : (v : FinPlace K) → v.place.Completion)
    (ha : ∀ᶠ v in cofinite, ‖a v‖ ≤ 1)
    {R : FinPlace K → ℝ} (hR : ∀ v, 0 < R v) (hR' : ∀ᶠ v in cofinite, 1 ≤ R v) :
    ∃ x : K, ∀ v, ‖algebraMap K _ x - a v‖ ≤ R v := by
  let s := {v | ¬(‖a v‖ ≤ 1 ∧ 1 ≤ R v)}
  have hs : s.Finite := eventually_cofinite.mp (ha.and hR')
  obtain ⟨x,hx⟩ := Place.weak_approx (v := fun v => v.place)
    (fun _ _ => Place.fin.inj) hs a (ε := R) (fun v _ => hR v)
  let d v := R v / max 1 (v.abv x)
  have hd (v) : 0 < d v := div_pos (hR v) (zero_lt_one.trans_le (le_max_left _ _))
  have hd' : ∀ᶠ v in cofinite, 1 ≤ d v := by
    filter_upwards [Place.eventually_iff_fin.mp (Place.eventually_le_one x), hR'] with v hv hv'
    simpa [d, max_eq_left (show v.abv x ≤ 1 from hv)]
  obtain ⟨b,hb,hb'⟩ := integral_cutoff hs (ε := d) (fun v _ => hd v) hd hd'
  refine ⟨b * x, fun v => ?_⟩
  have h {y} (hy : v.abv y ≤ d v) :
      ‖algebraMap K v.place.Completion (y*x)‖ ≤ R v := by
    rw [Place.norm_algebraMap, map_mul]
    exact (mul_le_mul_of_nonneg_left (le_max_right 1 _) (v.abv.nonneg _)).trans
      ((le_div_iff₀ (zero_lt_one.trans_le (le_max_left _ _))).mp hy)
  by_cases hv : v ∈ s
  · rw [show (b:K)*x = ((b:K)-1)*x+x by ring, map_add, add_sub_assoc]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h (hb v hv).le) (hx v hv).le)
  · rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h (hb' v hv)) ?_)
    simp only [s, Set.mem_ofPred_eq, not_not] at hv
    rw [norm_neg]
    exact hv.1.trans hv.2
lemma approx_set {s : Set (FinPlace K)} (hs : s.Finite)
    (a : (v : FinPlace K) → v.place.Completion)
    {ε : FinPlace K → ℝ} (hε : ∀ v ∈ s, 0 < ε v) :
    ∃ x : K, (∀ v ∈ s, ‖algebraMap K _ x - a v‖ < ε v) ∧
      ∀ v ∉ s, v.abv x ≤ 1 := by
  let R v := if v ∈ s then ε v / 2 else 1
  have hs' : ∀ᶠ v in cofinite, v ∉ s := by simpa [eventually_cofinite]
  have hR v : 0 < R v := by
    by_cases hv : v ∈ s
    · simpa [R,hv] using hε v hv
    · simp [R,hv]
  obtain ⟨x,hx⟩ := strong_approx (fun v => if v ∈ s then a v else 0)
    (by filter_upwards [hs'] with v hv; simp [hv])
    hR (by filter_upwards [hs'] with v hv; simp [R,hv])
  refine ⟨x, fun v hv => ?_, fun v hv => ?_⟩
  · exact lt_of_le_of_lt (by simpa [R,hv] using hx v) (half_lt_self (hε v hv))
  · simpa [R,hv] using hx v
lemma approx_integer_set {s : Set (FinPlace K)} (hs : s.Finite)
    (a : (v : FinPlace K) → v.place.Completion) (ha : ∀ v ∈ s, ‖a v‖ ≤ 1)
    {ε : FinPlace K → ℝ} (hε : ∀ v ∈ s, 0 < ε v) :
    ∃ x : 𝓞 K, ∀ v ∈ s, ‖algebraMap K _ (x:K) - a v‖ < ε v := by
  obtain ⟨x,hx,hx'⟩ := approx_set hs a (ε := fun v => min 1 (ε v))
    (fun v hv => lt_min zero_lt_one (hε v hv))
  have hi : IsIntegral ℤ x := by
    rw [isIntegral_iff]
    intro v
    by_cases hv : v ∈ s
    · have h := IsUltrametricDist.norm_add_le_max
        (algebraMap K v.place.Completion x - a v) (a v)
      rw [sub_add_cancel, Place.norm_algebraMap] at h
      exact h.trans (max_le ((hx v hv).le.trans (min_le_left _ _)) (ha v hv))
    · exact hx' v hv
  exact ⟨⟨x,hi⟩, fun v hv => (hx v hv).trans_le (min_le_right _ _)⟩
variable (v : FinPlace K)
lemma approx_integer (a : v.place.Completion) (ha : ‖a‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x : 𝓞 K, ‖algebraMap K _ (x:K) - a‖ < ε := by
  obtain ⟨x,hx⟩ := approx_integer_set (Set.finite_singleton v) (Pi.single v a)
    (by simpa) (ε := fun _ => ε) (fun _ _ => hε)
  exact ⟨x, by simpa using hx v rfl⟩
lemma exists_abv_eq_norm (a : v.place.Completion) : ∃ x, v.abv x = ‖a‖ := by
  by_cases ha : a = 0
  · exact ⟨0, by simp [ha]⟩
  obtain ⟨x,hx⟩ := v.place.denseRange_algebraMap.exists_dist_lt a (norm_pos_iff.mpr ha)
  rw [dist_comm, dist_eq_norm] at hx
  have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hx.ne
  rw [sub_add_cancel, Place.norm_algebraMap, max_eq_right hx.le] at e
  exact ⟨x,e⟩
lemma norm_eq_step {a : v.place.Completion} (ha : a ≠ 0) :
    ∃ n : ℤ, ‖a‖ = v.step ^ n := by
  obtain ⟨x,hx⟩ := v.exists_abv_eq_norm a
  have hx0 : x ≠ 0 := v.abv.pos_iff.mp (by rw [hx]; exact norm_pos_iff.mpr ha)
  exact ⟨_, hx.symm.trans (v.abv_eq_step hx0)⟩
lemma norm_lt_step_iff (a : v.place.Completion) : ‖a‖ < v.step ↔ ‖a‖ ≤ 1 := by
  obtain ⟨x,hx⟩ := v.exists_abv_eq_norm a
  rw [← hx, abv_lt_step_iff]
lemma exists_norm_eq_step_zpow (n : ℤ) : ∃ a : v.place.Completion, ‖a‖ = v.step ^ n := by
  obtain ⟨x,hx⟩ := v.exists_abv_eq_step_zpow n
  exact ⟨algebraMap K _ x, by simpa⟩
end FinPlace
open FractionalIdeal
public abbrev FracIdeal (K : Type*) [Field K] [NumberField K] := FractionalIdeal (𝓞 K)⁰ K
variable {I J : FracIdeal K}
namespace FinPlace
variable (v : FinPlace K)
public def radius : FracIdeal K →*₀ ℝ where
  toFun I := if I = 0 then 0 else v.step ^ (- count K v I)
  map_zero' := if_pos rfl
  map_one' := by rw [if_neg one_ne_zero, count_one, neg_zero, zpow_zero]
  map_mul' I J := by
    rcases eq_or_ne I 0 with rfl | hI
    · simp
    rcases eq_or_ne J 0 with rfl | hJ
    · simp
    rw [if_neg (mul_ne_zero hI hJ), if_neg hI, if_neg hJ, count_mul K v hI hJ,
      neg_add, zpow_add₀ v.step_pos.ne']
lemma radius_eq (hI : I ≠ 0) : v.radius I = v.step ^ (- count K v I) :=
  if_neg hI
lemma radius_pos (hI : I ≠ 0) : 0 < v.radius I := by
  rw [radius_eq v hI]
  exact zpow_pos v.step_pos _
lemma radius_nonneg (I : FracIdeal K) : 0 ≤ v.radius I := by
  rcases eq_or_ne I 0 with rfl | h
  · simp
  exact (v.radius_pos h).le
lemma radius_mono : Monotone v.radius := by
  intro I J h
  rcases eq_or_ne I 0 with rfl | hI
  · rw [map_zero]
    exact v.radius_nonneg J
  have hJ : J ≠ 0 := by
    rintro rfl
    exact hI (h.antisymm I.zero_le)
  rw [radius_eq v hI, radius_eq v hJ, zpow_le_zpow_iff_right₀ v.one_lt_step, neg_le_neg_iff]
  exact count_mono K v hI h
lemma radius_span_algebraMap (z : 𝓞 K) :
    v.radius (spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K z)) = v.abv (algebraMap (𝓞 K) K z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hz' : algebraMap (𝓞 K) K z ≠ 0 := by simpa
  rw [radius_eq v (spanSingleton_ne_zero_iff.mpr hz'), ← coeIdeal_span_singleton,
    count_coe K v (by simpa), abv_eq_val, HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_if_neg hz, valToReal_exp]
@[simp] lemma radius_span (x : K) :
    v.radius (spanSingleton (𝓞 K)⁰ x) = v.abv x := by
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have hb' : algebraMap (𝓞 K) K b ≠ 0 := by simpa using hb
  rw [div_eq_iff hb'] at e
  apply mul_right_cancel₀ (v.abv.pos hb').ne'
  rw [← map_mul v.abv, ← radius_span_algebraMap v b, ← map_mul,
    spanSingleton_mul_spanSingleton, ← e, radius_span_algebraMap]
lemma eventually_radius (hI : I ≠ 0) :
    ∀ᶠ v : FinPlace K in cofinite, v.radius I = 1 := by
  filter_upwards [finite_factors I] with v hv
  rw [radius_eq _ hI, hv, neg_zero, zpow_zero]
lemma abv_le_radius {x : K} (hx : x ∈ I) : v.abv x ≤ v.radius I := by
  rw [← radius_span]
  exact v.radius_mono (spanSingleton_le_iff_mem.mpr hx)
lemma le_iff_radius_le : I ≤ J ↔ ∀ v : FinPlace K, v.radius I ≤ v.radius J := by
  refine ⟨fun h v => v.radius_mono h, fun h => ?_⟩
  rcases eq_or_ne I 0 with rfl | hI
  · exact J.zero_le
  have hJ : J ≠ 0 := by
    rintro rfl
    let w : FinPlace K := (Classical.ofNonempty : PPlace K 2).val
    exact (w.radius_pos hI).not_ge (by simpa using h w)
  suffices hle : I * J⁻¹ ≤ 1 by
    simpa [mul_assoc, inv_mul_cancel₀ hJ] using mul_le_mul_of_nonneg_right hle J.zero_le
  intro x hx
  have hi : IsIntegral ℤ x := (isIntegral_iff x).mpr (fun v => (v.abv_le_radius hx).trans (by
    rw [map_mul, map_inv₀, ← div_eq_mul_inv, div_le_one (v.radius_pos hJ)]
    exact h v))
  exact (mem_one_iff _).mpr ⟨⟨x,hi⟩,rfl⟩
lemma mem_iff_le_radius {x : K} : x ∈ I ↔ ∀ v : FinPlace K, v.abv x ≤ v.radius I := by
  rw [← spanSingleton_le_iff_mem, le_iff_radius_le]
  simp
lemma approx_fracIdeal (hI : I ≠ 0) (a : (v : FinPlace K) → v.place.Completion)
    (ha : ∀ v, ‖a v‖ ≤ v.radius I) {s : Set (FinPlace K)} (hs : s.Finite)
    {ε : FinPlace K → ℝ} (hε : ∀ v ∈ s, 0 < ε v) :
    ∃ x ∈ I, ∀ v ∈ s, ‖algebraMap K _ x - a v‖ < ε v := by
  let R v := if v ∈ s then min (ε v / 2) (v.radius I) else v.radius I
  have ha' : ∀ᶠ v in cofinite, ‖a v‖ ≤ 1 :=
    (eventually_radius hI).mono fun v hv => (ha v).trans hv.le
  have hR v : 0 < R v := by
    by_cases hv : v ∈ s
    · exact (lt_min (half_pos (hε v hv)) (v.radius_pos hI)).trans_le (if_pos hv).symm.le
    · exact (v.radius_pos hI).trans_le (if_neg hv).symm.le
  have hs' : ∀ᶠ v in cofinite, v ∉ s := by simpa [eventually_cofinite]
  obtain ⟨x,hx⟩ := strong_approx a ha' hR (by
    filter_upwards [hs', eventually_radius hI] with v hv e; simp [R,hv,e])
  refine ⟨x, mem_iff_le_radius.mpr fun v => ?_, fun v hv => ?_⟩
  · have h := IsUltrametricDist.norm_add_le_max (algebraMap K _ x - a v) (a v)
    rw [sub_add_cancel, Place.norm_algebraMap] at h
    exact h.trans (max_le ((hx v).trans (by unfold R; split <;> simp)) (ha v))
  · have h := hx v
    simp [R,hv] at h
    exact h.1.trans_lt (half_lt_self (hε v hv))
lemma exists_abv_eq_radius (I : FracIdeal K) : ∃ x ∈ I, v.abv x = v.radius I := by
  rcases eq_or_ne I 0 with rfl | hI
  · exact ⟨0, by simp, by simp⟩
  choose a ha using (fun w : FinPlace K =>
    show ∃ y : w.place.Completion, ‖y‖ = w.radius I by
      rw [radius_eq _ hI]
      exact w.exists_norm_eq_step_zpow _)
  obtain ⟨x,hx,h⟩ := approx_fracIdeal hI a (fun w => (ha w).le) (Set.finite_singleton v)
    (ε := fun w => w.radius I) (fun w _ => w.radius_pos hI)
  have hlt : ‖algebraMap K _ x - a v‖ < ‖a v‖ := (h v rfl).trans_le (ha v).ge
  have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne
  rw [sub_add_cancel, max_eq_right hlt.le, ha, Place.norm_algebraMap] at e
  exact ⟨x,hx,e⟩
lemma absNorm_eq_finprod (hI : I ≠ 0) :
    (absNorm I : ℝ) = ∏ᶠ w : FinPlace K, (w.radius I)⁻¹ ^ w.deg := by
  let f (w : FinPlace K) := (w.asIdeal : FracIdeal K) ^ count K w I
  have hf : HasFiniteMulSupport f := by
    apply (eventually_cofinite (p := fun w => f w = 1)).mp
    filter_upwards [finite_factors I] with w hw
    simp [f,hw]
  have h : ∏ᶠ w, f w = I := finprod_heightOneSpectrum_factorization' K hI
  let g : FracIdeal K →*₀ ℝ := (Rat.castHom ℝ).toMonoidWithZeroHom.comp absNorm
  change g I = _
  conv => lhs; rw [← h, map_finprod g hf]
  refine finprod_congr fun w => ?_
  change (absNorm ((w.asIdeal : FracIdeal K) ^ count K w I) : ℝ) = _
  rw [map_zpow₀, coeIdeal_absNorm, Rat.cast_zpow, Rat.cast_natCast, ← w.step_pow_deg,
    radius_eq w hI, zpow_neg, inv_inv, ← zpow_natCast, ← zpow_mul, mul_comm _ (count ..),
    zpow_mul, zpow_natCast]
lemma log_absNorm (hI : I ≠ 0) :
    Real.log (absNorm I) = ∑ᶠ w : FinPlace K, -(w.deg * Real.log (w.radius I)) := by
  rw [absNorm_eq_finprod hI,
    Real.log_finprod (fun w => pow_pos (inv_pos.mpr (w.radius_pos hI)) _)]
  exact finsum_congr (fun _ => by rw [Real.log_pow, Real.log_inv, mul_neg])
public def floorLog (r : ℝ) : ℤ := ⌊r / Real.log v.step⌋
@[simp] lemma floorLog_zero : v.floorLog 0 = 0 := by simp [floorLog]
lemma le_floorLog_iff (r : ℝ) (n : ℤ) :
    n ≤ v.floorLog r ↔ v.step ^ n ≤ Real.exp r := by
  rw [floorLog, Int.le_floor, le_div_iff₀ (Real.log_pos v.one_lt_step),
    ← Real.log_le_iff_le_exp (zpow_pos v.step_pos _), Real.log_zpow]
lemma step_floorLog_le (r : ℝ) : v.step ^ (v.floorLog r) ≤ Real.exp r :=
  (v.le_floorLog_iff ..).mp le_rfl
lemma exp_lt_step_floorLog_mul (r : ℝ) :
    Real.exp r < v.step ^ (v.floorLog r) * v.step := by
  rw [← zpow_add_one₀ v.step_pos.ne', ← not_le, ← le_floorLog_iff]
  exact not_le_of_gt (lt_add_one _)
lemma le_step_floorLog_iff (r : ℝ) (x : K) :
    v.abv x ≤ v.step ^ (v.floorLog r) ↔ v.abv x ≤ Real.exp r := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.exp_nonneg, (zpow_pos v.step_pos (v.floorLog r)).le]
  rw [v.abv_eq_step hx, zpow_le_zpow_iff_right₀ v.one_lt_step, le_floorLog_iff]
lemma step_floorLog_eq {r : ℝ} (h : ∃ x, v.abv x = Real.exp r) :
    v.step ^ (v.floorLog r) = Real.exp r := by
  obtain ⟨x,hx⟩ := h
  exact (v.step_floorLog_le r).antisymm (hx.ge.trans ((v.le_step_floorLog_iff r x).mpr hx.le))
public def idealOfBox (R : FinPlace K → ℝ) : FracIdeal K :=
  ∏ᶠ w : FinPlace K, (w.asIdeal : FracIdeal K) ^ (- w.floorLog (R w))
lemma idealOfBox_ne_zero (R : FinPlace K → ℝ) : idealOfBox R ≠ 0 :=
  finprod_ne_zero (fun w => zpow_ne_zero _ (coeIdeal_ne_zero.mpr w.ne_bot))
variable {R : FinPlace K → ℝ}
lemma count_idealOfBox (hR : HasFiniteSupport R) :
    count K v (idealOfBox R) = - v.floorLog (R v) := by
  refine count_finprod K v (fun w : FinPlace K => - w.floorLog (R w)) ?_
  have h : ∀ᶠ w in cofinite, R w = 0 := eventually_cofinite.mpr hR
  filter_upwards [h] with w hw using (by rw [hw, floorLog_zero, neg_zero])
lemma radius_idealOfBox (hR : HasFiniteSupport R) :
    v.radius (idealOfBox R) = v.step ^ v.floorLog (R v) := by
  rw [radius_eq v (idealOfBox_ne_zero R), count_idealOfBox v hR, neg_neg]
lemma mem_idealOfBox (hR : HasFiniteSupport R) (x : K) :
    x ∈ idealOfBox R ↔ ∀ v : FinPlace K, v.abv x ≤ Real.exp (R v) := by
  simp_rw [mem_iff_le_radius, radius_idealOfBox _ hR, le_step_floorLog_iff]
lemma exists_fracIdeal (hR : HasFiniteSupport R)
    (hex : ∀ w : FinPlace K, ∃ x, w.abv x = Real.exp (R w)) :
    ∃ I : (FracIdeal K)ˣ,
      (∀ x ∈ I.val, ∀ w : FinPlace K, w.abv x ≤ Real.exp (R w)) ∧
      Real.log (absNorm I.val) = ∑ᶠ w : FinPlace K, -(w.deg * R w) := by
  refine ⟨Units.mk0 (idealOfBox R) (idealOfBox_ne_zero R), fun x => (mem_idealOfBox hR x).mp, ?_⟩
  change Real.log (absNorm (idealOfBox R)) = _
  rw [log_absNorm (idealOfBox_ne_zero R)]
  refine finsum_congr fun w => ?_
  rw [radius_idealOfBox w hR, w.step_floorLog_eq (hex w), Real.log_exp]
end FinPlace
variable {L M : Type*} [Field L] [NumberField L] [Field M] [NumberField M]
namespace Place
variable {u : Place M} {v : Place K} {w : Place L}
lemma comap_comp_eq {i : K →+* L} {j : L →+* M}
    (h : w.comap i = v) (h' : u.comap j = w) : u.comap (j.comp i) = v := by
  rw [comap_comp, h', h]
lemma comap_symm_eq (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    v.comap e.symm.toRingHom = w := by
  subst v
  exact ext (by simp)
lemma continuous_ringHom_ext {E : Type*} [Semiring E] [TopologicalSpace E] [T2Space E]
    {f g : v.Completion →+* E} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x : K, f (algebraMap K _ x) = g (algebraMap K _ x)) : f = g :=
  DFunLike.coe_injective (v.denseRange_algebraMap.equalizer hf hg (funext h))
public def map (i : K →+* L) (h : w.comap i = v) : v.Completion →+* w.Completion :=
  v.extend ((algebraMap L _).comp i) (by subst v; simp)
@[simp] lemma map_algebraMap (i : K →+* L) (h : w.comap i = v) (x : K) :
    map i h (algebraMap K _ x) = algebraMap L _ (i x) :=
  v.extend_apply _ _ _
lemma map_isometry (i : K →+* L) (h : w.comap i = v) : Isometry (map i h) :=
  v.extend_isometry _ _
@[simp] lemma norm_map (i : K →+* L) (h : w.comap i = v) (x) :
    ‖map i h x‖ = ‖x‖ :=
  v.norm_extend ..
lemma continuous_map (i : K →+* L) (h : w.comap i = v) : Continuous (map i h) :=
  (map_isometry i h).continuous
@[simp] lemma map_id (v : Place K) :
    map (RingHom.id K) v.comap_id = RingHom.id _ :=
  continuous_ringHom_ext (continuous_map _ _) continuous_id (by simp)
lemma map_comp (i : K →+* L) (j : L →+* M) (h : w.comap i = v) (h' : u.comap j = w) :
    map (j.comp i) (comap_comp_eq h h') = (map j h').comp (map i h) :=
  continuous_ringHom_ext (continuous_map _ _)
    ((continuous_map j h').comp (continuous_map i h)) (by simp)
lemma map_comp_apply (i : K →+* L) (j : L →+* M) (h : w.comap i = v) (h' : u.comap j = w) (x) :
    map (j.comp i) (comap_comp_eq h h') x = map j h' (map i h x) :=
  RingHom.congr_fun (map_comp i j h h') _
lemma map_symm_apply_apply (e : K ≃+* L) (h : w.comap e.toRingHom = v) (x) :
    map e.symm.toRingHom (comap_symm_eq e h) (map e.toRingHom h x) = x := by
  refine v.denseRange_algebraMap.induction_on x ?_ ?_
  · exact isClosed_eq ((continuous_map _ _).comp (continuous_map _ _)) continuous_id
  · simp
public def mapEquiv (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    v.Completion ≃+* w.Completion where
  __ := map e.toRingHom h
  invFun := map e.symm.toRingHom (comap_symm_eq e h)
  left_inv := map_symm_apply_apply e h
  right_inv := map_symm_apply_apply e.symm (comap_symm_eq e h)
lemma mapEquiv_apply (e : K ≃+* L) (h : w.comap e.toRingHom = v) (x) :
    mapEquiv e h x = map e.toRingHom h x := rfl
@[simp] lemma mapEquiv_symm (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    (mapEquiv e h).symm = mapEquiv e.symm (comap_symm_eq e h) := rfl
public abbrev mapAlgebra (i : K →+* L) (h : w.comap i = v) :
    NormedAlgebra v.Completion w.Completion where
  toAlgebra := (map i h).toAlgebra
  norm_smul_le x y := by
    change ‖map i h x * y‖ ≤ _
    rw [norm_mul, norm_map]
lemma mapAlgebra_finite (i : K →+* L) (h : w.comap i = v) :
    letI := mapAlgebra i h
    FiniteDimensional v.Completion w.Completion := by
  let := mapAlgebra i h
  exact FiniteDimensional.of_locallyCompactSpace _
lemma map_commutes_of_dense {F : Type*} [NormedField F] [CharZero F]
    [NormedAlgebra F v.Completion] [NormedAlgebra F w.Completion]
    (hd : DenseRange ((↑) : ℚ → F))
    (i : K →+* L) (h : w.comap i = v) (y : F) :
    map i h (algebraMap F _ y) = algebraMap F _ y := by
  refine hd.induction_on y (isClosed_eq
    ((continuous_map _ _).comp (continuous_algebraMap ..)) (continuous_algebraMap ..)) ?_
  intro q
  rw [map_ratCast, map_ratCast, map_ratCast]
lemma map_commutes_real (i : K →+* L) {z : InfinitePlace K} {z' : InfinitePlace L}
    (h : (inf z').comap i = inf z) (y : ℝ) :
    map i h (algebraMap ℝ _ y) = algebraMap ℝ _ y :=
  map_commutes_of_dense Rat.denseRange_cast _ _ _
lemma deg_eq_mul_finrank (i : K →+* L) (h : w.comap i = v) :
    letI := mapAlgebra i h
    w.deg = v.deg * Module.finrank v.Completion w.Completion := by
  subst v
  cases w with
  | inf z =>
    let v := inf (z.comap i)
    let := mapAlgebra (v := v) (w := inf z) i rfl
    have : IsScalarTower ℝ v.Completion (inf z).Completion :=
      IsScalarTower.of_algebraMap_eq (fun y =>
        (map_commutes_real (z' := z) (z := z.comap i) i rfl y).symm)
    change z.mult = (z.comap i).mult * Module.finrank v.Completion (inf z).Completion
    simpa only [v, Infinity.finrank] using
      (Module.finrank_mul_finrank ℝ v.Completion (inf z).Completion).symm
  | fin z =>
    let p := z.resPrime.val
    have : Fact p.Prime := ⟨z.resPrime.property⟩
    let y : PPlace L p := ⟨z,rfl⟩
    let x := y.comap i
    let := mapAlgebra (v := x.place) (w := y.place) i rfl
    have : IsScalarTower ℚ_[p] x.place.Completion y.place.Completion :=
      IsScalarTower.of_algebraMap_eq (fun a =>
        (map_commutes_of_dense (v := x.place) (w := y.place)
          (Padic.denseRange_ratCast p) i rfl a).symm)
    change y.val.deg = x.val.deg * Module.finrank x.place.Completion y.place.Completion
    simpa only [PPlace.finrank] using
      (Module.finrank_mul_finrank ℚ_[p] x.place.Completion y.place.Completion).symm
section
variable (K) [Algebra K L]
public abbrev subAlgebra (w : Place L) : Algebra K w.Completion :=
  Algebra.compHom _ (algebraMap K L)
omit [NumberField K] in
lemma subAlgebra_tower (w : Place L) :
    letI := w.subAlgebra K
    IsScalarTower K L w.Completion := by
  let := w.subAlgebra K
  exact IsScalarTower.of_algebraMap_eq (fun _ => rfl)
end
lemma mapAlgebra_tower [Algebra K L] [Algebra K w.Completion]
    [IsScalarTower K L w.Completion] (h : w.comap (algebraMap K L) = v) :
    letI := mapAlgebra _ h
    IsScalarTower K v.Completion w.Completion := by
  let := mapAlgebra _ h
  exact IsScalarTower.of_algebraMap_eq (fun x =>
    (IsScalarTower.algebraMap_apply K L w.Completion x).trans (map_algebraMap _ h x).symm)
end Place
namespace PPlace
variable {p : ℕ}
variable {u : PPlace M p} {v : PPlace K p} {w : PPlace L p}
lemma place_injective : Injective (place (K := K) (p := p)) :=
  fun _ _ h => Subtype.ext (Place.fin.inj h)
lemma place_comap (i : K →+* L) (w : PPlace L p) :
    (w.comap i).place = w.place.comap i := rfl
lemma comap_eq_iff (i : K →+* L) :
    w.comap i = v ↔ w.place.comap i = v.place :=
  place_injective.eq_iff.symm
@[simp] lemma comap_id (v : PPlace K p) : v.comap (RingHom.id K) = v :=
  (comap_eq_iff _).mpr v.place.comap_id
lemma comap_comp (j : L →+* M) (i : K →+* L) (u : PPlace M p) :
    u.comap (j.comp i) = (u.comap j).comap i :=
  place_injective (u.place.comap_comp j i)
lemma comap_comp_eq {i : K →+* L} {j : L →+* M}
    (h : w.comap i = v) (h' : u.comap j = w) : u.comap (j.comp i) = v := by
  rw [comap_comp, h', h]
lemma comap_symm_eq (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    v.comap e.symm.toRingHom = w :=
  (comap_eq_iff _).mpr (Place.comap_symm_eq e ((comap_eq_iff _).mp h))
variable [Fact p.Prime]
public def map (i : K →+* L) (h : w.comap i = v) :
    v.place.Completion →ₐ[ℚ_[p]] w.place.Completion where
  __ := Place.map i ((comap_eq_iff i).mp h)
  commutes' := Place.map_commutes_of_dense (Padic.denseRange_ratCast p) _ _
lemma map_apply (i : K →+* L) (h : w.comap i = v) (x) :
    map i h x = Place.map i ((comap_eq_iff i).mp h) x := rfl
@[simp] lemma map_algebraMap (i : K →+* L) (h : w.comap i = v) (x : K) :
    map i h (algebraMap K _ x) = algebraMap L _ (i x) :=
  Place.map_algebraMap i ((comap_eq_iff i).mp h) x
@[simp] lemma norm_map (i : K →+* L) (h : w.comap i = v) (x) : ‖map i h x‖ = ‖x‖ :=
  Place.norm_map i ((comap_eq_iff i).mp h) x
@[simp] lemma map_id (v : PPlace K p) :
    map (RingHom.id K) v.comap_id = AlgHom.id _ _ :=
  v.algHom_ext (by simp)
lemma map_comp (i : K →+* L) (j : L →+* M) (h : w.comap i = v) (h' : u.comap j = w) :
    map (j.comp i) (comap_comp_eq h h') = (map j h').comp (map i h) :=
  v.algHom_ext (by simp)
public def mapEquiv (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    v.place.Completion ≃ₐ[ℚ_[p]] w.place.Completion where
  __ := Place.mapEquiv e ((comap_eq_iff _).mp h)
  commutes' := (map e.toRingHom h).commutes
lemma mapEquiv_apply (e : K ≃+* L) (h : w.comap e.toRingHom = v) (x) :
    mapEquiv e h x = map e.toRingHom h x := rfl
@[simp] lemma mapEquiv_symm (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    (mapEquiv e h).symm = mapEquiv e.symm (comap_symm_eq e h) := rfl
end PPlace
namespace RootI
open Place
variable (i : RootI K) (j : K →+* L) (w : InfinitePlace L)
lemma equiv_map (x : (inf (w.comap j)).Completion) :
    (i.map j).equiv w (Place.map j (w := inf w) (v := inf (w.comap j)) rfl x) =
      i.equiv (w.comap j) x := by
  refine (inf (w.comap j)).denseRange_algebraMap.induction_on x ?_ ?_
  · exact isClosed_eq ((isometry_equiv _ _).continuous.comp (continuous_map _ _))
      (isometry_equiv _ _).continuous
  · intro a
    erw [Place.map_algebraMap j (v := inf (w.comap j)) (w := inf w) rfl a]
    exact i.embedding_map_apply j w a
lemma map_equiv_symm (z : ℂ) :
    Place.map j (w := inf w) (v := inf (w.comap j)) rfl ((i.equiv (w.comap j)).symm z) =
      ((i.map j).equiv w).symm z :=
  ((i.map j).equiv w).injective (by rw [equiv_map]; simp)
end RootI
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Adele.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Filter Topology NumberField
open scoped RestrictedProduct Classical
variable {K : Type*} [Field K] [NumberField K]
namespace Place
variable (v : Place K)
public def subring : Subring v.Completion :=
  match v with
  | .fin w => (Local.integers (fin w).Completion).toSubring
  | .inf _ => ⊤
@[simp] lemma subring_inf (w : InfinitePlace K) : (inf w).subring = ⊤ := rfl
@[simp] lemma mem_subring_fin (w : FinPlace K) (x : (fin w).Completion) :
    x ∈ (fin w).subring ↔ ‖x‖ ≤ 1 := Iff.rfl
lemma mem_subring (x : v.Completion) :
    x ∈ v.subring ↔ (¬v.IsInf → ‖x‖ ≤ 1) := by cases v <;> simp
lemma isOpen_subring : IsOpen (v.subring : Set v.Completion) := by
  cases v with
  | inf => exact isOpen_univ
  | fin => exact Local.isOpen_integers _
public instance : Fact (∀ v : Place K, IsOpen (v.subring : Set v.Completion)) :=
  ⟨isOpen_subring⟩
lemma isCompact_subring (hv : ¬v.IsInf) : IsCompact (v.subring : Set v.Completion) := by
  cases v with
  | inf => simp at hv
  | fin w =>
    exact isCompact_iff_compactSpace.mpr
      (inferInstanceAs (CompactSpace (Local.integers (fin w).Completion)))
public def subgroup : Subgroup v.Completionˣ :=
  v.subring.toSubmonoid.units
lemma mem_subgroup_subring (x : v.Completionˣ) :
    x ∈ v.subgroup ↔ (x : v.Completion) ∈ v.subring ∧
      ((x⁻¹ : v.Completionˣ) : v.Completion) ∈ v.subring := Iff.rfl
@[simp] lemma subgroup_inf (w : InfinitePlace K) : (inf w).subgroup = ⊤ := by
  ext; simp [mem_subgroup_subring]
@[simp] lemma mem_subgroup_fin (w : FinPlace K) (x : (fin w).Completionˣ) :
    x ∈ (fin w).subgroup ↔ ‖(x : (fin w).Completion)‖ = 1 := by
  rw [mem_subgroup_subring, mem_subring_fin, mem_subring_fin, Units.val_inv_eq_inv_val,
    norm_inv, inv_le_one₀ (norm_pos_iff.mpr x.ne_zero), le_antisymm_iff]
lemma mem_subgroup (x : v.Completionˣ) :
    x ∈ v.subgroup ↔ (¬v.IsInf → ‖(x : v.Completion)‖ = 1) := by cases v <;> simp
lemma isOpen_subgroup : IsOpen (v.subgroup : Set v.Completionˣ) :=
  (v.isOpen_subring.preimage Units.continuous_val).inter
    (v.isOpen_subring.preimage (Units.continuous_val.comp continuous_inv))
public instance : Fact (∀ v : Place K, IsOpen (v.subgroup : Set v.Completionˣ)) :=
  ⟨isOpen_subgroup⟩
lemma isCompact_subgroup (hv : ¬v.IsInf) : IsCompact (v.subgroup : Set v.Completionˣ) := by
  have he : Units.val '' (v.subgroup : Set v.Completionˣ) = Metric.sphere 0 1 := by
    ext x
    rw [Metric.mem_sphere, dist_zero_right]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (v.mem_subgroup a).mp ha hv
    · intro hx
      have : x ≠ 0 := norm_pos_iff.mp (hx ▸ zero_lt_one)
      exact ⟨Units.mk0 x this, (v.mem_subgroup _).mpr fun _ => hx, rfl⟩
  rw [Units.isOpenEmbedding_val.isEmbedding.isCompact_iff, he]
  exact isCompact_sphere _ _
end Place
variable (K) in
public abbrev Adele := Πʳ v : Place K, [v.Completion, v.subring]
variable (K) in
public abbrev Idele := Πʳ v : Place K, [v.Completionˣ, v.subgroup]
namespace Adele
variable (v : Place K)
public instance : LocallyCompactSpace (Adele K) :=
  RestrictedProduct.locallyCompactSpace_of_addGroup _
    (Place.eventually_not_isInf.mono fun v hv => v.isCompact_subring hv)
lemma ext {x y : Adele K} (h : ∀ v, x v = y v) : x = y :=
  RestrictedProduct.ext _ _ h
public instance : Algebra K (Adele K) :=
  RingHom.toAlgebra
   { toFun := fun x => ⟨fun v => algebraMap _ _ x, by
       filter_upwards [Place.eventually_le_one x] with w hw
       exact (w.mem_subring _).mpr fun _ => by simpa using hw⟩
     map_zero' := ext fun v => map_zero (algebraMap K v.Completion)
     map_one' := ext fun v => map_one (algebraMap K v.Completion)
     map_mul' := fun x y => ext fun v => map_mul (algebraMap K v.Completion) x y
     map_add' := fun x y => ext fun v => map_add (algebraMap K v.Completion) x y }
@[simp] lemma algebraMap_apply (x : K) :
    algebraMap K (Adele K) x v = algebraMap K v.Completion x := rfl
public def eval : Adele K →ₐ[K] v.Completion :=
  { RestrictedProduct.evalRingHom _ v with commutes' := algebraMap_apply v }
@[simp] lemma eval_apply (x : Adele K) : eval v x = x v := rfl
@[simp] lemma smul_apply (a : K) (x : Adele K) (w : Place K) :
    (a • x) w = a • x w := map_smul (eval w) a x
lemma continuous_eval : Continuous (eval v) :=
  RestrictedProduct.continuous_eval v
public instance : Nontrivial (Adele K) :=
  let w : InfinitePlace K := Classical.ofNonempty
  (eval (.inf w)).toRingHom.domain_nontrivial
public def single : v.Completion →+ Adele K where
  toFun := RestrictedProduct.single Place.subring v
  map_zero' := RestrictedProduct.single_zero _ _
  map_add' := RestrictedProduct.single_add _ _
@[simp] lemma single_same (x : v.Completion) : single v x v = x :=
  RestrictedProduct.single_eq_same _ _ _
variable {v} in
@[simp] lemma single_ne {w : Place K} (h : w ≠ v) (x : v.Completion) :
    single v x w = 0 := RestrictedProduct.single_eq_of_ne _ _ h
lemma single_injective : Function.Injective (single v) :=
  Function.LeftInverse.injective (g := eval v) (single_same v)
lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → Adele K) (w : Place K) :
    (∑ i ∈ s, f i) w = ∑ i ∈ s, f i w :=
  map_sum (eval w) f s
lemma mul_single (x : Adele K) (y : v.Completion) :
    x * single v y = single v (x v * y) :=
  (RestrictedProduct.mul_single _ _ _ _).symm
lemma eventually_mem (x : Adele K) : ∀ᶠ v in cofinite, x v ∈ v.subring := x.2
end Adele
namespace Idele
variable (v : Place K)
public instance : LocallyCompactSpace (Idele K) :=
  RestrictedProduct.locallyCompactSpace_of_group _
    (Place.eventually_not_isInf.mono fun v hv => v.isCompact_subgroup hv)
lemma ext {x y : Idele K} (h : ∀ v, x v = y v) : x = y :=
  RestrictedProduct.ext _ _ h
public def unitsEquiv : Idele K ≃* (Adele K)ˣ :=
  (RestrictedProduct.unitsEquiv Place.Completion (B := Place.subring (K := K))
    (𝓕 := cofinite)).symm
public def toAdele : Idele K →* Adele K :=
  (Units.coeHom _).comp unitsEquiv.toMonoidHom
@[simp] lemma unitsEquiv_val (x : Idele K) : (unitsEquiv x : Adele K) = toAdele x := rfl
@[simp] lemma unitsEquiv_symm_apply (x : (Adele K)ˣ) :
    (unitsEquiv.symm x v : v.Completion) = (x : Adele K) v := rfl
@[simp] lemma toAdele_apply (x : Idele K) : toAdele x v = (x v : v.Completion) := rfl
lemma toAdele_injective : Function.Injective (toAdele (K := K)) :=
  Units.val_injective.comp unitsEquiv.injective
public def eval : Idele K →* v.Completionˣ :=
  RestrictedProduct.evalMonoidHom _ v
@[simp] lemma eval_apply (x : Idele K) : eval v x = x v := rfl
lemma continuous_eval : Continuous (eval v) := RestrictedProduct.continuous_eval v
public def diag : Kˣ →* Idele K :=
  unitsEquiv.symm.toMonoidHom.comp (Units.map (algebraMap _ _).toMonoidHom)
lemma diag_apply (x : Kˣ) :
    diag x v = Units.map (algebraMap K v.Completion).toMonoidHom x := rfl
@[simp] lemma diag_apply_val (x : Kˣ) :
    (diag x v : v.Completion) = algebraMap K v.Completion (x : K) := rfl
@[simp] lemma toAdele_diag (x : Kˣ) :
    toAdele (diag x) = algebraMap K (Adele K) (x : K) := rfl
lemma diag_injective : Function.Injective (diag (K := K)) :=
  fun _ _ h => Units.ext ((algebraMap K (Adele K)).injective
    (congrArg toAdele h))
public def single : v.Completionˣ →* Idele K where
  toFun := RestrictedProduct.mulSingle Place.subgroup v
  map_one' := RestrictedProduct.mulSingle_one _ _
  map_mul' := RestrictedProduct.mulSingle_mul Place.subgroup v
@[simp] lemma single_same (x : v.Completionˣ) : single v x v = x :=
  RestrictedProduct.mulSingle_eq_same (G := fun v : Place K => v.Completionˣ) Place.subgroup v x
variable {v} in
@[simp] lemma single_ne {w : Place K} (h : w ≠ v) (x : v.Completionˣ) :
    single v x w = 1 :=
  RestrictedProduct.mulSingle_eq_of_ne (G :=
  fun v : Place K => v.Completionˣ) Place.subgroup x h
lemma single_injective : Function.Injective (single v) :=
  Function.LeftInverse.injective (g := eval v) (single_same v)
lemma prod_apply {ι : Type*} (s : Finset ι) (f : ι → Idele K) (w : Place K) :
    (∏ i ∈ s, f i) w = ∏ i ∈ s, f i w :=
  map_prod (eval w) f s
@[simp] lemma pow_apply (x : Idele K) (n : ℕ) (w : Place K) : (x ^ n) w = x w ^ n := rfl
@[simp] lemma zpow_apply (x : Idele K) (n : ℤ) (w : Place K) : (x ^ n) w = x w ^ n := rfl
lemma eventually_mem (x : Idele K) : ∀ᶠ v in cofinite, x v ∈ v.subgroup := x.2
end Idele
namespace RProd
variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    {A : (i : ι) → Set (X i)}
open RestrictedProduct
lemma tendsto_iff (ha : ∀ i, IsOpen (A i))
    {α : Type*} {l : Filter α} {f : α → Πʳ i, [X i, A i]} {x : Πʳ i, [X i, A i]} :
    Tendsto f l (𝓝 x) ↔
      (∀ i, Tendsto (fun a => f a i) l (𝓝 (x i))) ∧
        ∃ S ∈ (cofinite : Filter ι), ∀ᶠ a in l, ∀ i ∈ S, f a i ∈ A i := by
  constructor
  · intro h
    refine ⟨fun i => ((continuous_eval i).tendsto x).comp h, {i | x i ∈ A i}, x.2, ?_⟩
    exact h ((isOpen_forall_imp_mem ha).mem_nhds (fun i h => h))
  · rintro ⟨hc, S, hs, hf⟩
    let T := S ∩ {i | x i ∈ A i}
    have ht : cofinite ≤ 𝓟 T := le_principal_iff.mpr (inter_mem hs x.2)
    let x' : Πʳ i, [X i, A i]_[𝓟 T] := ⟨x, fun _ hi => hi.2⟩
    let g (a : α) : Πʳ i, [X i, A i]_[𝓟 T] :=
      if h : ∀ i ∈ S, f a i ∈ A i then ⟨f a, fun i hi => h i hi.1⟩ else x'
    have he : inclusion X A ht ∘ g =ᶠ[l] f := by
      filter_upwards [hf] with a ha'
      dsimp only [Function.comp_apply, g]
      erw [dif_pos ha']
      rfl
    have hg : Tendsto g l (𝓝 x') := by
      rw [isEmbedding_coe_of_principal.isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
      intro i
      exact (hc i).congr' (he.mono fun a e => DFunLike.congr_fun e.symm i)
    exact (((continuous_inclusion ht).tendsto x').comp hg).congr' he
lemma secondCountable [Countable ι] [∀ i, SecondCountableTopology (X i)]
    (ha : ∀ i, IsOpen (A i)) : SecondCountableTopology (Πʳ i, [X i, A i]) := by
  have h (s : Finset ι) : cofinite ≤ 𝓟 (s : Set ι)ᶜ := by simp
  let U (s : Finset ι) := Set.range (inclusion X A (h s))
  have (s : Finset ι) : SecondCountableTopology (U s) :=
    letI : SecondCountableTopology (Πʳ i, [X i, A i]_[𝓟 (s : Set ι)ᶜ]) :=
      isEmbedding_coe_of_principal.isInducing.secondCountableTopology
    (isEmbedding_inclusion_principal (h s)).toHomeomorph.symm.secondCountableTopology
  apply TopologicalSpace.secondCountableTopology_of_countable_cover (U := U)
    (fun s => (isOpenEmbedding_inclusion_principal ha (h s)).isOpen_range)
  refine Set.eq_univ_of_forall fun x => ?_
  have hx : {i | x i ∉ A i}.Finite := x.2
  refine Set.mem_iUnion.mpr ⟨hx.toFinset, exists_inclusion_eq_of_eventually _ _ _ (fun i hi => ?_)⟩
  exact of_not_not (fun he => hi (hx.mem_toFinset.mpr he))
end RProd
public instance (v : Place K) : SecondCountableTopology v.Completionˣ :=
  Units.isOpenEmbedding_val.isEmbedding.isInducing.secondCountableTopology
namespace Adele
public instance : SecondCountableTopology (Adele K) :=
  RProd.secondCountable Place.isOpen_subring
lemma tendsto_iff {α : Type*} {l : Filter α} {f : α → Adele K} {x : Adele K} :
    Tendsto f l (𝓝 x) ↔
      (∀ v, Tendsto (fun a => f a v) l (𝓝 (x v))) ∧
        ∃ S ∈ (cofinite : Filter (Place K)), ∀ᶠ a in l, ∀ v ∈ S, f a v ∈ v.subring :=
  RProd.tendsto_iff Place.isOpen_subring
lemma continuous_of_eventually
    {X : Type*} [TopologicalSpace X] {f : X → Adele K}
    (hc : ∀ v, Continuous (fun x => f x v))
    (he : ∀ᶠ v in cofinite, ∀ x, f x v ∈ v.subring) :
    Continuous f :=
  continuous_iff_continuousAt.mpr fun x => tendsto_iff.mpr
    ⟨fun v => (hc v).tendsto x, _, he, .of_forall fun y _ hv => hv y⟩
lemma continuous_single (v : Place K) : Continuous (single v) := by
  refine continuous_of_eventually ?_ ?_
  · intro w
    rcases eq_or_ne w v with rfl | h
    · simp only [single_same]; exact continuous_id
    · simp only [single_ne h]; exact continuous_const
  · filter_upwards [eventually_cofinite_ne v] with w hw x
    simp [single_ne hw]
end Adele
namespace Idele
public instance : SecondCountableTopology (Idele K) :=
  RProd.secondCountable Place.isOpen_subgroup
lemma tendsto_iff {α : Type*} {l : Filter α} {f : α → Idele K} {x : Idele K} :
    Tendsto f l (𝓝 x) ↔
      (∀ v, Tendsto (fun a => f a v) l (𝓝 (x v))) ∧
        ∃ S ∈ (cofinite : Filter (Place K)), ∀ᶠ a in l, ∀ v ∈ S, f a v ∈ v.subgroup :=
  RProd.tendsto_iff Place.isOpen_subgroup
lemma continuous_of_eventually
    {X : Type*} [TopologicalSpace X] {f : X → Idele K}
    (hc : ∀ v, Continuous (fun x => f x v))
    (he : ∀ᶠ v in cofinite, ∀ x, f x v ∈ v.subgroup) :
    Continuous f :=
  continuous_iff_continuousAt.mpr fun x => tendsto_iff.mpr
    ⟨fun v => (hc v).tendsto x, _, he, .of_forall fun y _ hv => hv y⟩
lemma continuous_single (v : Place K) : Continuous (single v) := by
  refine continuous_of_eventually ?_ ?_
  · intro w
    rcases eq_or_ne w v with rfl | h
    · simp only [single_same]; exact continuous_id
    · simp only [single_ne h]; exact continuous_const
  · filter_upwards [eventually_cofinite_ne v] with w hw x
    simp [single_ne hw]
lemma continuous_toAdele : Continuous (toAdele (K := K)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨hc, S, hs, he⟩ := tendsto_iff.mp (tendsto_id (x := 𝓝 x))
  exact Adele.tendsto_iff.mpr
    ⟨fun v => (Units.continuous_val.tendsto _).comp (hc v),
      S, hs, he.mono fun y hy v hv => (hy v hv).1⟩
lemma continuous_unitsEquiv : Continuous (unitsEquiv (K := K)) := by
  apply Units.continuous_iff.mpr
  simp only [← map_inv, Function.comp_def, unitsEquiv_val]
  exact ⟨continuous_toAdele, continuous_toAdele.comp continuous_inv⟩
lemma continuous_unitsEquiv_symm : Continuous (unitsEquiv (K := K)).symm := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨-, S, hs, he⟩ := Adele.tendsto_iff.mp (Units.continuous_val.tendsto x)
  obtain ⟨-, T, ht, he'⟩ := Adele.tendsto_iff.mp ((Units.continuous_val.comp continuous_inv).tendsto x)
  apply tendsto_iff.mpr
  refine ⟨fun v => ?_, S ∩ T, inter_mem hs ht, ?_⟩
  · exact (Units.continuous_map (f := (Adele.eval v).toMonoidHom)
      (Adele.continuous_eval v)).tendsto x
  · filter_upwards [he, he'] with y hy hy' v hv
    exact ⟨hy v hv.1, hy' v hv.2⟩
end Idele
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Product ===
section
section
noncomputable section
open NumberField
open scoped Classical BigOperators
namespace OAI.NumberTheory.Transcendence.Arith
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
namespace Place
omit [NumberField K] in
lemma inf_injective : Function.Injective (inf (K := K)) := fun _ _ => inf.inj
omit [NumberField K] in
lemma fin_injective : Function.Injective (fin (K := K)) := fun _ _ => fin.inj
lemma finprod_split {M : Type*} [CommMonoid M] {f : Place K → M}
    (hf : Function.HasFiniteMulSupport f) :
    ∏ᶠ v, f v = (∏ w : InfinitePlace K, f (inf w)) * ∏ᶠ w : FinPlace K, f (fin w) := by
  have he : Set.range (inf (K := K)) ∪ Set.range fin = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro (_ | _)
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩
  have hd : Disjoint (Set.range (inf (K := K))) (Set.range fin) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w,rfl⟩ ⟨u,h⟩
    cases h
  rw [← finprod_mem_univ f, ← he, finprod_mem_union' hd (hf.inter_of_right _)
    (hf.inter_of_right _), finprod_mem_range inf_injective, finprod_mem_range fin_injective,
    finprod_eq_prod_of_fintype]
lemma finsum_split {M : Type*} [AddCommMonoid M] {f : Place K → M}
    (hf : Function.HasFiniteSupport f) :
    ∑ᶠ v, f v = (∑ w : InfinitePlace K, f (inf w)) + ∑ᶠ w : FinPlace K, f (fin w) := by
  have he : Set.range (inf (K := K)) ∪ Set.range fin = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro (_ | _)
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  have hd : Disjoint (Set.range (inf (K := K))) (Set.range fin) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, rfl⟩ ⟨u, h⟩
    cases h
  rw [← finsum_mem_univ f, ← he, finsum_mem_union' hd (hf.inter_of_right _)
    (hf.inter_of_right _), finsum_mem_range inf_injective, finsum_mem_range fin_injective,
    finsum_eq_sum_of_fintype]
lemma finprod_abv_pow_deg {x : K} (hx : x ≠ 0) :
    ∏ᶠ v : Place K, v.abv x ^ v.deg = 1 := by
  have h : Function.HasFiniteMulSupport (fun v : Place K => v.abv x ^ v.deg) := by
    refine (hasFiniteMulSupport hx).subset ?_
    exact fun v hv (e : v.abv x = 1) => hv (by change v.abv x ^ _ = _; rw [e, one_pow])
  have hf : (∏ᶠ v : FinPlace K, v.mathlib x) = ∏ᶠ v : FinitePlace K, v x :=
    finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun v => v x)
  rw [finprod_split h]
  simp_rw [abv_fin, deg_fin, FinPlace.abv_pow_deg]
  rw [hf]
  exact prod_abs_eq_one hx
lemma product_formula (x : K) :
    ∑ᶠ v : Place K, v.weight * Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  have h := congrArg Real.log (finprod_abv_pow_deg hx)
  rw [Real.log_one, Real.log_finprod (fun v => pow_pos (v.abv.pos hx) _)] at h
  calc
    _ = (∑ᶠ v : Place K, Real.log (v.abv x ^ v.deg)) *
        (Module.finrank ℚ K : ℝ)⁻¹ := by
          rw [finsum_mul]
          refine finsum_congr fun v => ?_
          rw [weight, Real.log_pow]
          ring
    _ = 0 := by rw [h, zero_mul]
end Place
open Function
section
variable {α β M : Type*} [DecidableEq β] [AddCommMonoid M]
variable (p : α → β) {f : α → M}
lemma finsum_fiber (hf : HasFiniteSupport f) :
    ∑ᶠ b, ∑ᶠ a, (if p a = b then f a else 0) = ∑ᶠ a, f a := by
  rw [finsum_eq_sum f hf, ← finsum_sum_filter p]
  refine finsum_congr fun b => ?_
  rw [Finset.sum_filter]
  apply finsum_eq_sum_of_support_subset
  intro a h
  change (if p a = b then f a else 0) ≠ 0 at h
  exact (Set.Finite.mem_toFinset hf).mpr (fun h0 => h (by simp [h0]))
lemma hasFiniteSupport_fiber (hf : HasFiniteSupport f) :
    HasFiniteSupport fun b => ∑ᶠ a, if p a = b then f a else 0 := by
  refine (hf.image p).subset ?_
  intro b h
  by_contra! hb
  apply h
  refine finsum_eq_zero_of_forall_eq_zero ?_
  intro a
  split
  · exact not_not.mp fun h0 => hb ⟨a,h0,by assumption⟩
  · rfl
lemma hasSum_finsum [TopologicalSpace M] (hf : HasFiniteSupport f) :
    HasSum f (∑ᶠ a, f a) := by
  rw [finsum_eq_sum f hf]
  apply hasSum_sum_of_ne_finset_zero
  intro b h
  exact notMem_support.mp (fun hb => h ((Set.Finite.mem_toFinset hf).mpr hb))
lemma hasSum_fiber [TopologicalSpace M] (hf : HasFiniteSupport f) :
    HasSum (fun b => ∑ᶠ a, if p a = b then f a else 0) (∑ᶠ a, f a) := by
  rw [← finsum_fiber p hf]
  exact hasSum_finsum (hasFiniteSupport_fiber p hf)
end
namespace Emb
noncomputable local instance _linst_56f5_primes_fact_1 : ∀ (p : Nat.Primes), Fact (Nat.Prime ↑p) := @_root_.OAI.NumberTheory.Transcendence.Arith.primes_fact
public def place : Emb K → Place K
  | ⟨none, σ⟩ => .inf (.mk σ)
  | ⟨some _, σ⟩ => (PPlace.ofEmb σ).place
lemma place_none (σ : K →+* ℂ) : place ⟨none, σ⟩ = .inf (.mk σ) := rfl
lemma place_some (p : Nat.Primes) (σ : K →+* PadicAlgCl p.val) :
    place ⟨some p, σ⟩ = (PPlace.ofEmb σ).place := rfl
@[simp] lemma base_place (σ : Emb K) : σ.place.base = σ.base := by
  rcases σ with ⟨(_ | p), σ⟩
  · rfl
  · exact congrArg some (Subtype.ext (PPlace.ofEmb σ).property)
@[simp] lemma place_abv (σ : Emb K) : σ.place.abv = σ.abv := by
  rcases σ with ⟨(_ | p), σ⟩
  · rfl
  · exact AbsoluteValue.ext (PPlace.abv_ofHom p.val σ)
lemma place_comap (f : K →+* L) (σ : Emb L) :
    (σ.comap f).place = σ.place.comap f :=
  Place.ext (by simp)
lemma card_place_fiber (v : Place K) :
    Nat.card {σ : K →+* closureAt v.base // place ⟨v.base,σ⟩ = v} = v.deg := by
  cases v with
  | inf w =>
    have h : Nat.card {σ : K →+* ℂ // InfinitePlace.mk σ = w} = w.mult := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact w.card_filter_mk_eq
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun σ => Place.inf.injEq _ _ |>.to_iff)).trans h
  | fin w =>
    let u : PPlace K w.resPrime.val := ⟨w,rfl⟩
    refine Eq.trans ?_ (u.card_fiber (PadicAlgCl w.resPrime.val))
    refine Nat.card_congr (Equiv.subtypeEquivRight fun σ => ?_)
    rw [Subtype.ext_iff]
    exact (Place.fin.injEq _ _).to_iff
lemma place_surjective : Surjective (place (K := K)) := by
  intro v
  have h := card_place_fiber v
  have : 0 < _ := h.symm ▸ v.deg_pos
  obtain ⟨σ⟩ := (Nat.card_pos_iff.mp this).1
  exact ⟨_, σ.property⟩
lemma expect_place (b : Option Nat.Primes) (f : Place K → ℝ) :
    (𝔼 σ : K →+* closureAt b, f (place ⟨b,σ⟩)) =
      ∑ᶠ v : Place K, if v.base = b then v.weight * f v else 0 := by
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card,
    div_eq_mul_inv, ← finsum_sum_filter (fun σ => place ⟨b,σ⟩), finsum_mul]
  refine finsum_congr fun v => ?_
  split
  · rename_i h
    subst b
    have h := card_place_fiber v
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    rw [Finset.sum_congr rfl (g := fun _ => f v), Finset.sum_const, h, nsmul_eq_mul,
      Place.weight]
    · ring
    · intro σ hσ
      rw [(Finset.mem_filter.mp hσ).2]
  · rename_i h
    rw [Finset.sum_eq_zero, zero_mul]
    intro σ hσ
    exact (h ((congrArg Place.base (Finset.mem_filter.mp hσ).2.symm).trans
      (base_place _))).elim
variable {E : Type*} [Field E]
lemma light_comp_place (i : K →+* E) (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    light fun σ : Emb E => f (σ.comap i).place := by
  have h : HasFiniteSupport fun v => |f v| :=
    hf.subset fun v hv h0 => hv (by simp [h0])
  refine ⟨_, (hasSum_fiber Place.base h).summable, fun σ => ?_⟩
  refine le_trans ?_ (single_le_finsum (σ.comap i).place ?_ ?_)
  · simp
  · exact hf.subset fun v hv h0 => hv (by simp [h0])
  · intro v
    split <;> simp
lemma light_place (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    light fun σ => f σ.place :=
  light_comp_place (RingHom.id K) f hf
variable [CharZero E] [Algebra.IsAlgebraic ℚ E]
lemma contribution_comp_place (i : K →+* E) (f : Place K → ℝ) (b) :
    contribution b (fun σ => f (σ.comap i).place) =
      ∑ᶠ v : Place K, if v.base = b then v.weight * f v else 0 :=
  (localMean_comp i (fun σ => f (place ⟨b,σ⟩))).trans (expect_place b f)
lemma mean_comp_place (i : K →+* E) (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    mean E (fun σ => f (σ.comap i).place) =
      ∑ᶠ v : Place K, v.weight * f v := by
  apply mean_eq_of_hasSum
  simp_rw [contribution_comp_place]
  exact hasSum_fiber Place.base (hf.mul_right Place.weight)
lemma mean_place (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    mean K (fun σ => f σ.place) = ∑ᶠ v, v.weight * f v :=
  mean_comp_place (RingHom.id K) f hf
end Emb
namespace Place
lemma hasFiniteSupport_comap (i : K →+* L) {M : Type*} [Zero M] {f : Place K → M}
    (hf : HasFiniteSupport f) : HasFiniteSupport (fun w : Place L => f (w.comap i)) :=
  hf.preimage' fun v _ => finite_comap i v
lemma weighted_comap (i : K →+* L) {f : Place K → ℝ} (hf : HasFiniteSupport f) :
    (∑ᶠ w : Place L, w.weight * f (w.comap i)) = ∑ᶠ v, v.weight * f v := by
  rw [← Emb.mean_comp_place i f hf]
  simp_rw [Emb.place_comap]
  exact (Emb.mean_place _ (hasFiniteSupport_comap i hf)).symm
lemma sum_weight_comap [DecidableEq (Place K)] (i : K →+* L) (v : Place K) :
    (∑ᶠ w : Place L, if w.comap i = v then w.weight else 0) = v.weight := by
  have hf : HasFiniteSupport (fun u => if u = v then (1 : ℝ) else 0) :=
    (Set.finite_singleton v).subset fun u hu =>
      of_not_not fun h => hu (if_neg (show u ≠ v from h))
  have hh := weighted_comap i hf
  rw [finsum_eq_single (fun v' : Place K => _) v (by intros; simp_all)] at hh
  simpa [mul_ite] using hh
lemma comap_surjective (i : K →+* L) : Surjective (comap i) := by
  intro v
  by_contra! hv
  exact v.weight_pos.ne' (by simpa [hv] using (sum_weight_comap i v).symm)
lemma sum_weight_base (K : Type*) [Field K] [NumberField K] (b : Option Nat.Primes) :
    (∑ᶠ v : Place K, if v.base = b then v.weight else 0) = 1 := by
  simpa [Finset.expect_const] using (Emb.expect_place b (fun _ : Place K => 1)).symm
lemma base_surjective : Surjective (base (K := K)) := by
  intro b
  by_contra! h
  simpa [h] using sum_weight_base K b
lemma hasFiniteSupport_base {M : Type*} [Zero M] {f : Option Nat.Primes → M}
    (hf : HasFiniteSupport f) : HasFiniteSupport (fun v : Place K => f v.base) :=
  hf.preimage' fun b _ => finite_base K b
lemma weighted_base (K : Type*) [Field K] [NumberField K]
    {f : Option Nat.Primes → ℝ} (hf : HasFiniteSupport f) :
    (∑ᶠ v : Place K, v.weight * f v.base) = ∑ᶠ b, f b := by
  rw [← finsum_fiber (f := fun v : Place K => v.weight * f v.base) base
    ((hasFiniteSupport_base (K := K) hf).mul_right weight)]
  refine finsum_congr fun b => ?_
  calc _ = (∑ᶠ v : Place K, if v.base = b then v.weight else 0) * f b := by
          rw [finsum_mul]
          refine finsum_congr fun v => ?_
          change (if _ then v.weight * _ else _) = _
          split <;> simp_all
       _ = _ := by rw [sum_weight_base, one_mul]
lemma weight_le_one (v : Place K) : v.weight ≤ 1 := by
  rw [← sum_weight_base K v.base]
  refine le_trans ?_ (single_le_finsum v ?_ ?_)
  · simp
  · exact (finite_base K v.base).subset fun u hu => of_not_not fun h => hu (if_neg h)
  · intro u
    split
    · exact u.weight_pos.le
    · exact le_rfl
lemma inv_finrank_le_weight (v : Place K) : (Module.finrank ℚ K : ℝ)⁻¹ ≤ v.weight := by
  rw [weight, ← one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast v.deg_pos) (by positivity)
lemma deg_le_finrank (v : Place K) : v.deg ≤ Module.finrank ℚ K := by
  have hd : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  exact_mod_cast (div_le_one hd).mp v.weight_le_one
@[simp] lemma rat_deg (v : Place ℚ) : v.deg = 1 :=
  Nat.le_antisymm (by simpa using v.deg_le_finrank) v.deg_pos
@[simp] lemma rat_weight (v : Place ℚ) : v.weight = 1 := by simp [weight]
lemma sum_weight_inf (K : Type*) [Field K] [NumberField K] :
    (∑ v : InfinitePlace K, (inf v).weight) = 1 := by
  have hf : HasFiniteSupport (fun w : Place K => if w.base = none then w.weight else 0) :=
    (finite_base K none).subset fun w hw => of_not_not fun h => hw (if_neg h)
  rw [← sum_weight_base K none, finsum_split hf]
  simp
end Place
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Relative ===
section
noncomputable section
open NumberField Function Filter
namespace OAI.NumberTheory.Transcendence.Arith
variable {F K L M : Type*} [Field F] [NumberField F]
  [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]
namespace Place
public instance [Algebra K L] : MulAction Gal(L/K) (Place L) where
  smul g := comap (g.symm : L →+* L)
  one_smul := comap_id
  mul_smul g k w := comap_comp w (k.symm : L →+* L) (g.symm : L →+* L)
omit [NumberField K] in
lemma smul_def [Algebra K L] (g : Gal(L/K)) (w : Place L) :
    g • w = w.comap (g.symm : L →+* L) := rfl
end Place
namespace FinPlace
public instance [Algebra K L] : MulAction Gal(L/K) (FinPlace L) where
  smul g := comap (g.symm : L →+* L)
  one_smul v := Place.fin.inj (one_smul Gal(L/K) (Place.fin v))
  mul_smul g k v := Place.fin.inj (mul_smul g k (Place.fin v))
omit [NumberField K] in
lemma smul_def [Algebra K L] (g : Gal(L/K)) (w : FinPlace L) :
    g • w = w.comap (g.symm : L →+* L) := rfl
public def relE (i : K →+* L) (w : FinPlace L) : ℕ :=
  letI := i.toAlgebra
  w.asIdeal.ramificationIdx (𝓞 K)
public def relF (i : K →+* L) (w : FinPlace L) : ℕ :=
  letI := i.toAlgebra
  w.asIdeal.inertiaDeg (𝓞 K)
end FinPlace
namespace Place
public def relDeg (i : K →+* L) (w : Place L) : ℕ := w.deg / (w.comap i).deg
public def algebraUnits (v : Place K) : Kˣ →* v.Completionˣ :=
  Units.map (algebraMap _ _).toMonoidHom
@[simp] lemma coe_algebraUnits (v : Place K) (x : Kˣ) :
    (v.algebraUnits x : v.Completion) = algebraMap K v.Completion x := rfl
variable {i : K →+* L} {v : Place K} {w : Place L}
public def mapUnits (h : w.comap i = v) : v.Completionˣ →* w.Completionˣ :=
  Units.map (map i h).toMonoidHom
public def normMap (h : w.comap i = v) : w.Completionˣ →* v.Completionˣ :=
  letI := mapAlgebra i h
  Units.map (Algebra.norm v.Completion)
end Place
namespace FinPlace
open Place
variable (v : FinPlace K)
public def ord (x : (fin v).Completionˣ) : ℤ := - (v.norm_eq_step x.ne_zero).choose
lemma norm_eq (x : (fin v).Completionˣ) : ‖(x : (fin v).Completion)‖ = v.step ^ (-v.ord x) :=
  neg_neg (v.norm_eq_step x.ne_zero).choose ▸ (v.norm_eq_step x.ne_zero).choose_spec
lemma ord_eq_iff (x : (fin v).Completionˣ) (n : ℤ) :
    v.ord x = n ↔ ‖(x : (fin v).Completion)‖ = v.step ^ (-n) := by
  rw [norm_eq, (zpow_right_strictMono₀ v.one_lt_step).injective.eq_iff, neg_inj]
@[simp] lemma ord_one : v.ord 1 = 0 := by simp [ord_eq_iff]
@[simp] lemma ord_mul (x y : (fin v).Completionˣ) : v.ord (x * y) = v.ord x + v.ord y := by
  rw [ord_eq_iff, Units.val_mul, norm_mul, norm_eq, norm_eq,
    ← zpow_add₀ v.step_pos.ne', neg_add]
public def ordHom : (fin v).Completionˣ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (v.ord x)
  map_one' := v.ord_one
  map_mul' := v.ord_mul
lemma ord_surjective : Surjective v.ord := by
  intro n
  obtain ⟨a, ha⟩ := v.exists_norm_eq_step_zpow (-n)
  have ha0 : a ≠ 0 := norm_pos_iff.mp (ha.symm ▸ zpow_pos v.step_pos _)
  exact ⟨Units.mk0 a ha0, (v.ord_eq_iff ..).mpr ha⟩
public def uniformizer : (fin v).Completionˣ := (v.ord_surjective 1).choose
@[simp] lemma ord_uniformizer : v.ord v.uniformizer = 1 := (v.ord_surjective 1).choose_spec
end FinPlace
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.RelativeLemmas ===
section
noncomputable section
open NumberField Function Filter Topology
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable {K L M : Type*} [Field K] [NumberField K]
  [Field L] [NumberField L] [Field M] [NumberField M]
namespace Place
variable {i : K →+* L} {j : L →+* M} {v : Place K} {w : Place L} {u : Place M}
public abbrev Above (i : K →+* L) (v : Place K) := {w // comap i w = v}
public instance (i : K →+* L) (v : Place K) : Fintype (Above i v) :=
  (finite_comap i v).fintype
public instance (i : K →+* L) (v : Place K) : Nonempty (Above i v) := by
  obtain ⟨w, hw⟩ := comap_surjective i v
  exact ⟨w, hw⟩
lemma finrank_eq (h : w.comap i = v) :
    letI := mapAlgebra i h
    Module.finrank v.Completion w.Completion = w.relDeg i := by
  rw [relDeg, deg_eq_mul_finrank i h, h, Nat.mul_div_cancel_left _ v.deg_pos]
lemma deg_eq (h : w.comap i = v) : w.deg = v.deg * w.relDeg i := by
  rw [deg_eq_mul_finrank i h, finrank_eq h]
lemma relDeg_pos (i : K →+* L) (w : Place L) : 0 < w.relDeg i :=
  Nat.pos_of_mul_pos_left ((deg_eq (i := i) rfl (w := w)) ▸ w.deg_pos)
@[simp] lemma relDeg_id (v : Place K) : v.relDeg (RingHom.id K) = 1 := by
  rw [relDeg, comap_id, Nat.div_self v.deg_pos]
lemma relDeg_comp (i : K →+* L) (j : L →+* M) (u : Place M) :
    u.relDeg (j.comp i) = (u.comap j).relDeg i * u.relDeg j := by
  apply Nat.eq_of_mul_eq_mul_left (u.comap (j.comp i)).deg_pos
  rw [← deg_eq (i := j.comp i) rfl, u.comap_comp, ← mul_assoc, ← deg_eq (i := i) rfl,
    ← deg_eq (i := j) rfl]
lemma relDeg_equiv (e : K ≃+* L) (w : Place L) : w.relDeg e.toRingHom = 1 := by
  have := relDeg_comp e.symm.toRingHom e.toRingHom w
  rw [show e.toRingHom.comp e.symm.toRingHom = RingHom.id L from
    RingHom.ext e.apply_symm_apply, relDeg_id] at this
  exact Nat.eq_one_of_mul_eq_one_left this.symm
lemma sum_weight_above (i : K →+* L) (v : Place K) :
    ∑ w : Above i v, w.val.weight = v.weight := by
  rw [← finsum_eq_sum_of_fintype, finsum_subtype_eq_finsum_cond]
  simp only [finsum_eq_if]
  exact sum_weight_comap i v
lemma mul_relDeg_weight [Algebra K L] (h : w.comap (algebraMap K L) = v) :
    w.relDeg (algebraMap K L) * v.weight = Module.finrank K L * w.weight := by
  have h1 : (Module.finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have h2 : (Module.finrank K L : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [weight, weight, deg_eq h, ← Module.finrank_mul_finrank ℚ K L]
  push_cast
  field_simp
lemma sum_relDeg (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (v : Place K) :
    ∑ w : Above (algebraMap K L) v, w.val.relDeg (algebraMap K L) = Module.finrank K L := by
  apply_fun (Nat.cast : ℕ → ℝ)
  · apply mul_right_cancel₀ v.weight_pos.ne'
    rw [Nat.cast_sum, Finset.sum_mul]
    refine (Finset.sum_congr rfl fun w _ => mul_relDeg_weight w.property).trans ?_
    rw [← Finset.mul_sum, sum_weight_above]
  · exact Nat.cast_injective
lemma denseRange_algebraUnits (v : Place K) : DenseRange v.algebraUnits := by
  intro x
  rw [mem_closure_iff]
  intro s hs hx
  obtain ⟨y, z, hz, he⟩ := v.denseRange_algebraMap.exists_mem_open
    (Units.isOpenMap_val _ hs) (Set.Nonempty.image _ ⟨x, hx⟩)
  have hy : y ≠ 0 := by
    rintro rfl
    exact z.ne_zero (he.trans (map_zero _))
  exact ⟨z, hz, Units.mk0 y hy, Units.ext he.symm⟩
lemma continuous_mapUnits (h : w.comap i = v) : Continuous (mapUnits h) :=
  Units.continuous_map (continuous_map i h)
@[simp] lemma coe_mapUnits (h : w.comap i = v) (x : v.Completionˣ) :
    (mapUnits h x : w.Completion) = map i h x := rfl
lemma norm_mapUnits (h : w.comap i = v) (x : v.Completionˣ) :
    ‖(mapUnits h x : w.Completion)‖ = ‖(x : v.Completion)‖ := norm_map i h x
lemma mapUnits_injective (h : w.comap i = v) : Injective (mapUnits h) :=
  fun _ _ he => Units.ext ((map i h).injective (congrArg Units.val he))
@[simp] lemma mapUnits_algebraUnits (h : w.comap i = v) (x : Kˣ) :
    mapUnits h (v.algebraUnits x) = w.algebraUnits (Units.map i.toMonoidHom x) :=
  Units.ext (map_algebraMap i h x)
lemma mapUnits_comp (h : w.comap i = v) (h' : u.comap j = w) (x : v.Completionˣ) :
    mapUnits (comap_comp_eq h h') x = mapUnits h' (mapUnits h x) :=
  Units.ext (map_comp_apply i j h h' x)
lemma mapUnits_congr {k : K →+* L} (hik : i = k) (h : w.comap i = v) (h' : w.comap k = v) :
    mapUnits h = mapUnits h' := by subst k; rfl
@[simp] lemma mapUnits_id (v : Place K) (x : v.Completionˣ) :
    mapUnits v.comap_id x = x := Units.ext (DFunLike.congr_fun (map_id v) x.val)
lemma mapUnits_symm (e : K ≃+* L) (h : w.comap e.toRingHom = v) (x : v.Completionˣ) :
    mapUnits (comap_symm_eq e h) (mapUnits h x) = x :=
  Units.ext (map_symm_apply_apply e h x)
lemma coe_normMap (h : w.comap i = v) (x : w.Completionˣ) :
    letI := mapAlgebra i h
    (normMap h x : v.Completion) = Algebra.norm v.Completion (x : w.Completion) := rfl
lemma normMap_mapUnits (h : w.comap i = v) (x : v.Completionˣ) :
    normMap h (mapUnits h x) = x ^ w.relDeg i := by
  let := mapAlgebra i h
  apply Units.ext
  rw [← finrank_eq h]
  exact Algebra.norm_algebraMap x.val
lemma mapAlgebra_comp_tower (h : w.comap i = v) (h' : u.comap j = w) :
    letI := mapAlgebra i h
    letI := mapAlgebra j h'
    letI := mapAlgebra (j.comp i) (comap_comp_eq h h')
    IsScalarTower v.Completion w.Completion u.Completion := by
  let := mapAlgebra i h
  let := mapAlgebra j h'
  let := mapAlgebra (j.comp i) (comap_comp_eq h h')
  exact IsScalarTower.of_algebraMap_eq (map_comp_apply i j h h')
lemma normMap_congr {k : K →+* L} (hik : i = k) (h : w.comap i = v) (h' : w.comap k = v) :
    normMap h = normMap h' := by subst k; rfl
lemma normMap_comp (h : w.comap i = v) (h' : u.comap j = w) (x : u.Completionˣ) :
    normMap (comap_comp_eq h h') x = normMap h (normMap h' x) := by
  let := mapAlgebra i h
  let := mapAlgebra j h'
  let := mapAlgebra (j.comp i) (comap_comp_eq h h')
  have := mapAlgebra_comp_tower h h'
  exact Units.ext Algebra.norm_norm.symm
@[simp] lemma normMap_id (v : Place K) (x : v.Completionˣ) :
    normMap v.comap_id x = x := by simpa using normMap_mapUnits v.comap_id x
lemma normMap_equiv (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    normMap h = mapUnits (comap_symm_eq e h) := by
  refine MonoidHom.ext fun x => ?_
  rw [← mapUnits_symm e.symm (comap_symm_eq e h) x]
  change normMap h (mapUnits h _) = mapUnits _ (mapUnits h _)
  rw [normMap_mapUnits, mapUnits_symm e, relDeg_equiv, pow_one]
lemma mapUnits_equiv (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    mapUnits h = normMap (comap_symm_eq e h) := (normMap_equiv e.symm _).symm
lemma normMap_mapEquiv {F : Type*} [Field F] [NumberField F]
    {k : M →+* F} {z : Place F} (e : K ≃+* M) (e' : L ≃+* F)
    (hi : w.comap i = v) (hk : z.comap k = u)
    (he : u.comap e.toRingHom = v) (he' : z.comap e'.toRingHom = w)
    (h : ∀ x, k (e x) = e' (i x)) (x : w.Completionˣ) :
    normMap hk (mapUnits he' x) = mapUnits he (normMap hi x) := by
  rw [mapUnits_equiv e', mapUnits_equiv e, ← normMap_comp, ← normMap_comp]
  refine DFunLike.congr_fun (normMap_congr (RingHom.ext fun y => ?_) _ _) x
  change e'.symm (k y) = i (e.symm y)
  apply e'.injective
  rw [← h, e'.apply_symm_apply, e.apply_symm_apply]
end Place
section norm
variable (F : Type*) [NontriviallyNormedField F] [CompleteSpace F]
    {E : Type*} [NormedField E] [NormedAlgebra F E] [FiniteDimensional F E]
omit [FiniteDimensional F E] in
lemma continuous_algebraNorm : Continuous (Algebra.norm F : E →* F) :=
  ContinuousLinearMap.continuous_det.comp (ContinuousLinearMap.mul F E).continuous
lemma norm_algebraNorm (x : E) : ‖Algebra.norm F x‖ = ‖x‖ ^ Module.finrank F E := by
  have lower (y : E) (h : Algebra.norm F y = 1) : 1 ≤ ‖y‖ := by
    by_contra! hy
    have t := ((continuous_algebraNorm F).tendsto _).comp
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hy)
    simp only [Function.comp_def, map_pow, h, one_pow, Algebra.norm_zero] at t
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds t)
  obtain rfl | hx := eq_or_ne x 0
  · rw [Algebra.norm_zero, norm_zero, norm_zero, zero_pow Module.finrank_pos.ne']
  let y := x ^ Module.finrank F E / algebraMap F E (Algebra.norm F x)
  have h0 : Algebra.norm F x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
  have hy : Algebra.norm F y = 1 := by
    dsimp only [y]
    rw [div_eq_mul_inv, map_mul, Algebra.norm_inv,
      Algebra.norm_algebraMap, map_pow, mul_inv_cancel₀ (pow_ne_zero _ h0)]
  have hy' := lower y⁻¹ (by rw [Algebra.norm_inv, hy, inv_one])
  rw [norm_inv, one_le_inv₀ (zero_lt_one.trans_le (lower y hy))] at hy'
  have hh := le_antisymm (lower y hy) hy'
  dsimp only [y] at hh
  rw [norm_div, norm_pow, norm_algebraMap', eq_div_iff (norm_ne_zero_iff.mpr h0), one_mul] at hh
  exact hh
end norm
namespace Place
variable {i : K →+* L} {v : Place K} {w : Place L}
lemma continuous_normMap (h : w.comap i = v) : Continuous (normMap h) := by
  let := mapAlgebra i h
  have := mapAlgebra_finite i h
  exact Units.continuous_map (continuous_algebraNorm _)
lemma norm_normMap (h : w.comap i = v) (x : w.Completionˣ) :
    ‖(normMap h x : v.Completion)‖ = ‖(x : w.Completion)‖ ^ w.relDeg i := by
  let := mapAlgebra i h
  have := mapAlgebra_finite i h
  rw [← finrank_eq h]
  exact norm_algebraNorm _ x.val
end Place
namespace FinPlace
open Place
variable (v : FinPlace K)
lemma ord_inv (x : (fin v).Completionˣ) : v.ord x⁻¹ = -v.ord x :=
  map_inv v.ordHom x
lemma ord_pow (x : (fin v).Completionˣ) (n : ℕ) : v.ord (x ^ n) = n * v.ord x :=
  map_pow v.ordHom x n
lemma ord_zpow (x : (fin v).Completionˣ) (n : ℤ) : v.ord (x ^ n) = n * v.ord x :=
  map_zpow v.ordHom x n
lemma ord_div (x y : (fin v).Completionˣ) : v.ord (x / y) = v.ord x - v.ord y :=
  map_div v.ordHom x y
lemma ord_eq_zero_iff (x : (fin v).Completionˣ) :
    v.ord x = 0 ↔ ‖(x : (fin v).Completion)‖ = 1 := by simp [ord_eq_iff]
lemma ord_nonneg_iff (x : (fin v).Completionˣ) :
    0 ≤ v.ord x ↔ ‖(x : (fin v).Completion)‖ ≤ 1 := by
  rw [norm_eq, ← zpow_zero v.step, (zpow_right_strictMono₀ v.one_lt_step).le_iff_le,
    neg_nonpos]
lemma ord_pos_iff (x : (fin v).Completionˣ) :
    0 < v.ord x ↔ ‖(x : (fin v).Completion)‖ < 1 := by
  rw [norm_eq, ← zpow_zero v.step, (zpow_right_strictMono₀ v.one_lt_step).lt_iff_lt,
    neg_neg_iff_pos]
lemma continuous_ord : Continuous v.ord := by
  rw [continuous_def]
  intro s _
  rw [show v.ord ⁻¹' s = ⋃ n ∈ s, v.ord ⁻¹' {n} by ext; simp]
  apply isOpen_biUnion
  intro n _
  rw [show v.ord ⁻¹' {n} = Units.val ⁻¹' Metric.sphere 0 (v.step ^ (-n)) by
    ext x; simp [ord_eq_iff]]
  exact (IsUltrametricDist.isOpen_sphere _ (zpow_ne_zero _ v.step_pos.ne')).preimage
    Units.continuous_val
lemma continuous_ordHom : Continuous v.ordHom := v.continuous_ord
open scoped nonZeroDivisors in
lemma ord_algebraUnits (x : Kˣ) :
    v.ord ((fin v).algebraUnits x) =
      FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ x.val) := by
  rw [ord_eq_iff, coe_algebraUnits, Place.norm_algebraMap, abv_fin, ← radius_span]
  exact radius_eq _ (FractionalIdeal.spanSingleton_ne_zero_iff.mpr x.ne_zero)
lemma norm_pow_deg (x : (fin v).Completionˣ) :
    ‖(x : (fin v).Completion)‖ ^ v.deg = (v.asIdeal.absNorm : ℝ) ^ (-v.ord x) := by
  rw [norm_eq, ← step_pow_deg]
  rw [← zpow_natCast, ← zpow_mul, zpow_mul', zpow_natCast]
@[simp] lemma comap_id : v.comap (RingHom.id K) = v :=
  Place.fin.inj (Place.comap_id (fin v))
variable {v} {w : FinPlace L} {i : K →+* L}
lemma comap_comp (i : K →+* L) (j : L →+* M) (u : FinPlace M) :
    u.comap (j.comp i) = (u.comap j).comap i :=
  Place.fin.inj ((fin u).comap_comp j i)
omit [NumberField K] [NumberField L] in
lemma over_ (h : w.comap i = v) : (fin w).comap i = fin v := congrArg fin h
omit [NumberField K] [NumberField L] in
lemma liesOver_iff [Algebra K L] :
    w.asIdeal.LiesOver v.asIdeal ↔ w.comap (algebraMap K L) = v :=
  ⟨fun h => IsDedekindDomain.HeightOneSpectrum.ext h.1.symm,
   fun h => ⟨congrArg _ h.symm⟩⟩
omit [NumberField L] in
lemma e_eq (h : w.comap i = v) : w.e = v.e * w.relE i := by
  let := i.toAlgebra
  have := liesOver_iff.mpr h
  exact Ideal.ramificationIdx_tower v.asIdeal w.asIdeal
lemma relE_pos (i : K →+* L) (w : FinPlace L) : 0 < w.relE i :=
  Nat.pos_of_mul_pos_left ((e_eq (i := i) (w := w) rfl) ▸ w.e_pos)
omit [NumberField K] [NumberField L] in
lemma f_eq (h : w.comap i = v) : w.f = v.f * w.relF i := by
  let := i.toAlgebra
  have := liesOver_iff.mpr h
  exact Ideal.inertiaDeg_tower v.asIdeal w.asIdeal
omit [NumberField K] in
lemma relF_pos (i : K →+* L) (w : FinPlace L) : 0 < w.relF i :=
  Nat.pos_of_mul_pos_left ((f_eq (i := i) (w := w) rfl) ▸ w.f_pos)
lemma relDeg_fin (i : K →+* L) (w : FinPlace L) :
    (fin w).relDeg i = w.relE i * w.relF i := by
  apply Nat.eq_of_mul_eq_mul_left (w.comap i).deg_pos
  rw [show (w.comap i).deg = (fin (w.comap i)).deg from rfl,
    ← Place.deg_eq (over_ (i := i) rfl), deg_fin, deg_fin, deg, deg,
    e_eq (i := i) rfl, f_eq (i := i) rfl]
  exact mul_mul_mul_comm ..
lemma step_pow_relE (h : w.comap i = v) : w.step ^ w.relE i = v.step := by
  apply pow_left_inj₀ (pow_nonneg w.step_pos.le _) v.step_pos.le v.e_pos.ne' |>.mp
  rw [← pow_mul', ← e_eq h, step_pow_e, step_pow_e, ← h, resPrime_comap]
lemma absNorm_relF (h : w.comap i = v) :
    w.asIdeal.absNorm = v.asIdeal.absNorm ^ w.relF i := by
  rw [absNorm_eq, absNorm_eq, ← pow_mul, ← f_eq h, ← h, resPrime_comap]
lemma ord_mapUnits (h : (fin w).comap i = fin v) (x : (fin v).Completionˣ) :
    w.ord (mapUnits h x) = w.relE i * v.ord x := by
  have he : w.comap i = v := Place.fin.inj h
  rw [ord_eq_iff, norm_mapUnits, norm_eq, ← mul_neg, zpow_mul, zpow_natCast,
    step_pow_relE he]
lemma ord_normMap (h : (fin w).comap i = fin v) (x : (fin w).Completionˣ) :
    v.ord (normMap h x) = w.relF i * w.ord x := by
  have he : w.comap i = v := Place.fin.inj h
  rw [ord_eq_iff, norm_normMap, norm_eq, relDeg_fin, ← zpow_natCast, ← zpow_mul',
    Nat.cast_mul, mul_assoc, zpow_mul, zpow_natCast, step_pow_relE he, mul_neg]
lemma relE_comp (i : K →+* L) (j : L →+* M) (u : FinPlace M) :
    u.relE (j.comp i) = (u.comap j).relE i * u.relE j := by
  apply Nat.eq_of_mul_eq_mul_left (u.comap (j.comp i)).e_pos
  rw [← e_eq (i := j.comp i) rfl, comap_comp, ← mul_assoc, ← e_eq (i := i) rfl, ← e_eq (i := j) rfl]
lemma relE_equiv (e : K ≃+* L) (w : FinPlace L) : w.relE e.toRingHom = 1 := by
  have := relDeg_equiv e (fin w)
  rw [relDeg_fin] at this
  exact Nat.eq_one_of_mul_eq_one_right this
@[simp] lemma relE_id (v : FinPlace K) : v.relE (RingHom.id K) = 1 :=
  relE_equiv (.refl _) v
lemma relF_comp (i : K →+* L) (j : L →+* M) (u : FinPlace M) :
    u.relF (j.comp i) = (u.comap j).relF i * u.relF j := by
  apply Nat.eq_of_mul_eq_mul_left (u.comap (j.comp i)).f_pos
  rw [← f_eq (i := j.comp i) rfl, comap_comp, ← mul_assoc, ← f_eq (i := i) rfl, ← f_eq (i := j) rfl]
lemma relF_equiv (e : K ≃+* L) (w : FinPlace L) : w.relF e.toRingHom = 1 := by
  have := relDeg_equiv e (fin w)
  rw [relDeg_fin] at this
  exact Nat.eq_one_of_mul_eq_one_left this
@[simp] lemma relF_id (v : FinPlace K) : v.relF (RingHom.id K) = 1 :=
  relF_equiv (.refl _) v
lemma eventually_relE (i : K →+* L) : ∀ᶠ w : FinPlace L in cofinite, w.relE i = 1 := by
  let := i.toAlgebra
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show differentIdeal (𝓞 K) (𝓞 L) ≠ ⊥ from differentIdeal_ne_bot)
  have hx' : (x : L) ≠ 0 := by exact_mod_cast hx0
  filter_upwards [eventually_iff_fin.mp (eventually_one hx')] with w hw
  have hunr : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal :=
    not_dvd_differentIdeal_iff.mp fun hd =>
      (w.abv_eq_one_iff x).mp hw ((Ideal.dvd_iff_le.mp hd) hx)
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
end FinPlace
namespace Place
lemma tendsto_comap (i : K →+* L) : Tendsto (comap i) cofinite cofinite :=
  fun _ h => Set.Finite.preimage' h (fun _ _ => finite_comap ..)
omit [NumberField K] [NumberField L] in
lemma eventually_above (i : K →+* L) {P : Place L → Prop} (h : ∀ᶠ w in cofinite, P w) :
    ∀ᶠ v : Place K in cofinite, ∀ w : Above i v, P w.val := by
  refine (Set.Finite.image (comap i) (show {w | ¬ P w}.Finite from h)).subset ?_
  intro v hv
  change ¬ ∀ w : Above i v, P w.val at hv
  obtain ⟨w, hw⟩ := not_forall.mp hv
  exact ⟨w.val, hw, w.property⟩
public def aboveComp (i : K →+* L) (j : L →+* M) (v : Place K) :
    Above (j.comp i) v ≃ Σ w : Above i v, Above j w.val where
  toFun u := ⟨⟨u.val.comap j, (comap_comp ..).symm.trans u.property⟩, u.val, rfl⟩
  invFun z := ⟨z.2.val, comap_comp_eq z.1.property z.2.property⟩
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨w, _⟩, u, (h : u.comap j = w)⟩; subst w; rfl
public instance (e : K ≃+* L) (v : Place K) : Subsingleton (Above e.toRingHom v) where
  allEq w z := Subtype.ext
    ((comap_symm_eq e w.property).symm.trans (comap_symm_eq e z.property))
public instance (v : Place K) : Subsingleton (Above (RingHom.id K) v) :=
  inferInstanceAs (Subsingleton (Above (RingEquiv.refl K).toRingHom v))
variable [Algebra K L] (g : Gal(L/K)) (w : Place L)
omit [NumberField K] in
lemma comap_smul_self : (g • w).comap (g : L →+* L) = w :=
  show (g⁻¹ • g • w) = w from inv_smul_smul ..
omit [NumberField K] in
lemma smul_eq_iff (z : Place L) :
    g • w = z ↔ z.comap (g : L →+* L) = w :=
  (eq_comm.trans (inv_smul_eq_iff ..).symm)
omit [NumberField K] in
@[simp] lemma base_smul : (g • w).base = w.base := base_comap ..
omit [NumberField K] in
@[simp] lemma deg_smul : (g • w).deg = w.deg := by
  rw [deg_eq (comap_smul_self g w)]
  exact (congrArg (w.deg * ·) (relDeg_equiv g.toRingEquiv _)).trans (mul_one _)
omit [NumberField K] in
@[simp] lemma weight_smul : (g • w).weight = w.weight := by simp [weight]
omit [NumberField K] in
lemma abv_smul (x : L) : (g • w).abv x = w.abv (g.symm x) := abv_comap ..
omit [NumberField K] in
@[simp] lemma abv_smul_apply (x : L) : (g • w).abv (g x) = w.abv x := by
  simp [abv_smul]
@[simp] lemma comap_smul :
    (g • w).comap (algebraMap K L) = w.comap (algebraMap K L) :=
  ext fun x => by simp [abv_smul]
@[simp] lemma relDeg_smul :
    (g • w).relDeg (algebraMap K L) = w.relDeg (algebraMap K L) := by simp [relDeg]
public instance (v : Place K) : MulAction Gal(L/K) (Above (algebraMap K L) v) where
  smul s z := ⟨s • z.val, (comap_smul _ _).trans z.property⟩
  one_smul _ := Subtype.ext (one_smul Gal(L/K) _)
  mul_smul s t _ := Subtype.ext (mul_smul s t _)
@[simp] lemma Above.val_smul {v : Place K} (z : Above (algebraMap K L) v) :
    (g • z).val = g • z.val := rfl
omit [NumberField K] in
lemma smul_fin (z : FinPlace L) : g • fin z = fin (g • z) := rfl
omit [NumberField K] in
lemma smul_inf (z : InfinitePlace L) : g • inf z = inf (g • z) := rfl
lemma normMap_gal {v : Place K} {y z : Place L}
    (hy : y.comap (algebraMap K L) = v) (hz : z.comap (algebraMap K L) = v)
    (h : z.comap (g : L →+* L) = y) (x : y.Completionˣ) :
    normMap hz (mapUnits h x) = normMap hy x :=
  (normMap_mapEquiv (.refl K) g.toRingEquiv hy hz (comap_id v) h
    (fun a => (g.commutes a).symm) x).trans (mapUnits_id ..)
lemma mapUnits_gal {v : Place K} {y z : Place L}
    (hy : y.comap (algebraMap K L) = v) (hz : z.comap (algebraMap K L) = v)
    (h : z.comap (g : L →+* L) = y) (x : v.Completionˣ) :
    mapUnits h (mapUnits hy x) = mapUnits hz x := by
  rw [← mapUnits_comp, mapUnits_congr (RingHom.ext g.commutes) _ hz]
end Place
namespace FinPlace
public abbrev Above (i : K →+* L) (v : FinPlace K) := {w // comap i w = v}
open Place
variable (i : K →+* L) (v : FinPlace K)
public def aboveEquiv : Above i v ≃ Place.Above i (fin v) :=
  Equiv.ofBijective (fun w => ⟨fin w.val, over_ w.property⟩)
    ⟨fun _ _ h => Subtype.ext (Place.fin.inj (congrArg Subtype.val h)), by
      rintro ⟨_ | z, h⟩
      · cases h
      · exact ⟨⟨z, Place.fin.inj h⟩, rfl⟩⟩
public instance : Fintype (Above i v) := Fintype.ofEquiv _ (aboveEquiv i v).symm
public instance : Nonempty (Above i v) := ⟨(aboveEquiv i v).symm (Classical.arbitrary _)⟩
lemma finite_comap : {w | comap i w = v}.Finite :=
  Set.finite_coe_iff.mp (inferInstanceAs (Finite (Above i v)))
lemma comap_surjective : Surjective (comap i) := fun _ =>
  ⟨_, (Classical.arbitrary (Above i _)).property⟩
lemma tendsto_comap : Tendsto (comap i) cofinite cofinite :=
  fun _ h => Set.Finite.preimage' h (fun _ _ => finite_comap ..)
omit [NumberField K] [NumberField L] in
lemma eventually_above {P : FinPlace L → Prop} (h : ∀ᶠ w in cofinite, P w) :
    ∀ᶠ a : FinPlace K in cofinite, ∀ w : Above i a, P w.val := by
  refine (Set.Finite.image (comap i) (show {w | ¬ P w}.Finite from h)).subset ?_
  intro a ha
  obtain ⟨w, hw⟩ := not_forall.mp ha
  exact ⟨w.val, hw, w.property⟩
variable [Algebra K L] (g : Gal(L/K)) (w : FinPlace L)
omit [NumberField K] in
lemma comap_smul_self : (g • w).comap (g : L →+* L) = w :=
  Place.fin.inj (Place.comap_smul_self g (fin w))
@[simp] lemma comap_smul :
    (g • w).comap (algebraMap K L) = w.comap (algebraMap K L) :=
  Place.fin.inj (Place.comap_smul g (fin w))
omit [NumberField K] in
@[simp] lemma resPrime_smul : (g • w).resPrime = w.resPrime := resPrime_comap ..
omit [NumberField K] in
@[simp] lemma e_smul : (g • w).e = w.e := by
  rw [e_eq (comap_smul_self g w)]
  exact (congrArg _ (relE_equiv g.toRingEquiv _)).trans (mul_one _)
@[simp] lemma relE_smul :
    (g • w).relE (algebraMap K L) = w.relE (algebraMap K L) := by
  apply Nat.eq_of_mul_eq_mul_left (w.comap (algebraMap K L)).e_pos
  rw [← e_eq (comap_smul g w), ← e_eq (i := algebraMap K L) rfl, e_smul]
omit [NumberField K] in
@[simp] lemma f_smul : (g • w).f = w.f := by
  rw [f_eq (comap_smul_self g w)]
  exact (congrArg _ (relF_equiv g.toRingEquiv _)).trans (mul_one _)
@[simp] lemma relF_smul :
    (g • w).relF (algebraMap K L) = w.relF (algebraMap K L) := by
  apply Nat.eq_of_mul_eq_mul_left (w.comap (algebraMap K L)).f_pos
  rw [← f_eq (comap_smul g w), ← f_eq (i := algebraMap K L) rfl, f_smul]
omit [NumberField K] in
@[simp] lemma absNorm_smul : (g • w).asIdeal.absNorm = w.asIdeal.absNorm := by
  simp [absNorm_eq]
omit [NumberField K] in
lemma abv_smul (x : L) : (g • w).abv x = w.abv (g.symm x) := Place.abv_smul g (fin w) x
open scoped Pointwise in
omit [NumberField K] in
lemma asIdeal_smul : (g • w).asIdeal = g • w.asIdeal :=
  Ideal.ext fun _ => by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    rfl
end FinPlace
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.LocalGlobal ===
section
noncomputable section
open NumberField Function
open scoped Classical TensorProduct
namespace OAI.NumberTheory.Transcendence.Arith.Place
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    {v : Place K}
section
variable [Algebra K L]
public abbrev Above.algebra (w : Above (algebraMap K L) v) :
    NormedAlgebra v.Completion w.val.Completion :=
  mapAlgebra _ w.property
local instance _inst_above_alg (w : Above (algebraMap K L) v) : NormedAlgebra v.Completion w.val.Completion := Above.algebra w
lemma Above.finite (w : Above (algebraMap K L) v) :
    FiniteDimensional v.Completion w.val.Completion := mapAlgebra_finite _ w.property
local instance _inst_above_fin (w : Above (algebraMap K L) v) : FiniteDimensional v.Completion w.val.Completion := Above.finite w
public def Above.tensorMap (w : Above (algebraMap K L) v) :
    v.Completion ⊗[K] L →ₐ[v.Completion] w.val.Completion :=
  letI := w.val.subAlgebra K
  haveI := w.val.subAlgebra_tower K
  haveI := mapAlgebra_tower w.property
  Algebra.TensorProduct.lift (Algebra.ofId ..) (IsScalarTower.toAlgHom ..)
    (fun _ _ => Commute.all ..)
variable (L v)
public def tensorMap : v.Completion ⊗[K] L →ₐ[v.Completion]
    ((w : Above (algebraMap K L) v) → w.val.Completion) :=
  AlgHom.pi <| fun w => w.tensorMap
lemma tensorMap_tmul (x : v.Completion) (y : L) (w : Above (algebraMap K L) v) :
    tensorMap L v (x ⊗ₜ[K] y) w =
      map _ w.property x * algebraMap L w.val.Completion y := by
  change w.tensorMap (x ⊗ₜ[K] y) = _
  let := w.val.subAlgebra K
  have := w.val.subAlgebra_tower K
  have := mapAlgebra_tower w.property
  unfold Above.tensorMap
  rw [Algebra.TensorProduct.lift_tmul]
  rfl
lemma span_diagonal (S : Submodule v.Completion
    ((w : Above (algebraMap K L) v) → w.val.Completion))
    (h : ∀ x : L, algebraMap L _ x ∈ S) (y) : y ∈ S :=
  (denseRange_algebraMap_pi Subtype.val_injective).induction_on y
    S.closed_of_finiteDimensional h
lemma tensorMap_bijective : Bijective (tensorMap L v) := by
  let f := (tensorMap L v).toLinearMap
  have surj : Surjective f := by
    apply span_diagonal L v (LinearMap.range f)
    intro x
    refine ⟨1 ⊗ₜ[K] x, funext fun w => ?_⟩
    exact (tensorMap_tmul ..).trans (by rw [map_one, one_mul]; rfl)
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f) ?_).mpr surj, surj⟩
  rw [Module.finrank_baseChange, Module.finrank_pi_fintype, ← sum_relDeg K L v]
  exact Finset.sum_congr rfl fun w _ => (finrank_eq w.property).symm
public def tensorEquiv : v.Completion ⊗[K] L ≃ₐ[v.Completion]
    ((w : Above (algebraMap K L) v) → w.val.Completion) :=
  AlgEquiv.ofBijective _ (tensorMap_bijective L v)
@[simp] lemma tensorEquiv_tmul (x : v.Completion) (y : L) (w : Above (algebraMap K L) v) :
    tensorEquiv L v (x ⊗ₜ[K] y) w =
      map _ w.property x * algebraMap L w.val.Completion y := tensorMap_tmul ..
variable (F : Type*) [Field F] [Algebra K F] [Algebra v.Completion F]
  [IsScalarTower K v.Completion F]
public def resEmb : (Σ w : Above (algebraMap K L) v, w.val.Completion →ₐ[v.Completion] F) →
    (L →ₐ[K] F)
  | ⟨w, σ⟩ =>
    letI := w.val.subAlgebra K
    haveI := w.val.subAlgebra_tower K
    haveI := mapAlgebra_tower w.property
    (σ.restrictScalars K).comp (IsScalarTower.toAlgHom ..)
@[simp] lemma resEmb_apply (w : Above (algebraMap K L) v)
    (σ : w.val.Completion →ₐ[v.Completion] F) (x : L) :
    resEmb L v F ⟨w,σ⟩ x = σ (algebraMap L w.val.Completion x) := rfl
lemma resEmb_injective : Injective (resEmb L v F) := by
  rintro ⟨w, σ⟩ ⟨z, τ⟩ h
  have he (y : (i : Above (algebraMap K L) v) → i.val.Completion) : σ (y w) = τ (y z) :=
    span_diagonal L v
      (LinearMap.eqLocus (σ.toLinearMap.comp (LinearMap.proj w))
        (τ.toLinearMap.comp (LinearMap.proj z))) (fun x => DFunLike.congr_fun h x) y
  have hw : z = w := by
    by_contra hne
    simpa [hne] using he (Pi.single w 1)
  subst z
  congr 1
  ext y
  simpa using he (Pi.single w y)
lemma resEmb_bijective [IsAlgClosed F] : Bijective (resEmb L v F) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨resEmb_injective .., ?_⟩
  rw [Fintype.card_sigma, AlgHom.card, ← sum_relDeg K L v]
  exact Finset.sum_congr rfl fun w _ => (AlgHom.card ..).trans (finrank_eq w.property)
variable {L}
lemma prod_norm (x : L) :
    ∏ w : Above (algebraMap K L) v,
      Algebra.norm v.Completion (algebraMap L w.val.Completion x) =
    algebraMap K v.Completion (Algebra.norm K x) := by
  let E := AlgebraicClosure v.Completion
  apply (algebraMap v.Completion E).injective
  rw [map_prod, ← IsScalarTower.algebraMap_apply, Algebra.norm_eq_prod_embeddings K]
  simp_rw [Algebra.norm_eq_prod_embeddings v.Completion E]
  rw [← Fintype.prod_sigma']
  exact Fintype.prod_bijective _ (resEmb_bijective ..) _ _ (by rintro ⟨w, σ⟩; rfl)
lemma sum_trace (x : L) :
    ∑ w : Above (algebraMap K L) v,
      Algebra.trace v.Completion _ (algebraMap L w.val.Completion x) =
    algebraMap K v.Completion (Algebra.trace K L x) := by
  let E := AlgebraicClosure v.Completion
  apply (algebraMap v.Completion E).injective
  rw [map_sum, ← IsScalarTower.algebraMap_apply, trace_eq_sum_embeddings E]
  simp_rw [trace_eq_sum_embeddings E]
  rw [← Fintype.sum_sigma']
  exact Fintype.sum_bijective _ (resEmb_bijective ..) _ _ (by rintro ⟨w, σ⟩; rfl)
lemma prod_normMap (x : Lˣ) :
    ∏ w : Above (algebraMap K L) v, normMap w.property (w.val.algebraUnits x) =
    v.algebraUnits (Units.map (Algebra.norm K) x) := by
  apply Units.ext
  rw [Units.coe_prod]
  exact prod_norm v x.val
end
variable [Algebra K L]
section
local instance _inst_above_alg2 (w : Above (algebraMap K L) v) : NormedAlgebra v.Completion w.val.Completion := Above.algebra w
local instance _inst_above_fin2 (w : Above (algebraMap K L) v) : FiniteDimensional v.Completion w.val.Completion := Above.finite w
variable [IsGalois K L]
lemma map_prod_norm (w : Above (algebraMap K L) v)
    (x : (z : Above (algebraMap K L) v) → z.val.Completion) :
    map _ w.property (∏ z, Algebra.norm v.Completion (x z)) =
      ∏ g : Gal(L/K), map (v := (g⁻¹ • w).val) (g : L →+* L) (w := w.val) rfl (x (g⁻¹ • w)) := by
  refine (denseRange_algebraMap_pi Subtype.val_injective).induction_on x (isClosed_eq ?_ ?_) ?_
  · exact (continuous_map _ _).comp (continuous_finsetProd _ fun z _ =>
      (continuous_algebraNorm _).comp (continuous_apply z))
  · exact continuous_finsetProd _ fun _ _ =>
      (continuous_map _ _).comp (continuous_apply _)
  · intro y
    simp only [Pi.algebraMap_apply, prod_norm, map_algebraMap, Algebra.norm_eq_prod_automorphisms,
      map_prod]
    refine Finset.prod_congr rfl fun g _ => ?_
    exact (map_algebraMap (g : L →+* L) (v := (g⁻¹ • w).val) (w := w.val) rfl y).symm
lemma mapUnits_prod_normMap (w : Above (algebraMap K L) v)
    (x : (z : Above (algebraMap K L) v) → z.val.Completionˣ) :
    mapUnits w.property (∏ z, normMap z.property (x z)) =
      ∏ g : Gal(L/K), mapUnits
        (show w.val.comap (g : L →+* L) = (g⁻¹ • w).val from rfl) (x (g⁻¹ • w)) := by
  apply Units.ext
  rw [coe_mapUnits, Units.coe_prod, Units.coe_prod]
  exact map_prod_norm w fun z => (x z).val
lemma card_smul (w z : Above (algebraMap K L) v) :
    Nat.card {g : Gal(L/K) // g • z.val = w.val} = z.val.relDeg (algebraMap K L) := by
  have H := map_prod_norm w (fun y => if y = z then ((2:ℕ):_) else 1)
  simp only [apply_ite (Algebra.norm v.Completion), Algebra.norm_natCast, map_one,
    Finset.prod_ite_eq', Finset.mem_univ, ite_true, finrank_eq z.property, map_pow, map_natCast] at H
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective
  apply (Nat.cast_injective (R := w.val.Completion))
  rw [Nat.cast_pow, Nat.cast_pow, H, ← Finset.prod_const, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro g _
  have he : g • z.val = w.val ↔ g⁻¹ • w = z :=
    (show (g • z).val = w.val ↔ _ from
      Subtype.val_injective.eq_iff.trans (eq_comm.trans inv_smul_eq_iff.symm))
  simp only [he]
  split <;> simp only [map_natCast, map_one]
public instance : MulAction.IsPretransitive Gal(L/K) (Above (algebraMap K L) v) where
  exists_smul_eq z w := by
    have hpos : 0 < Nat.card {g : Gal(L/K) // g • z.val = w.val} :=
      (card_smul w z).symm ▸ relDeg_pos ..
    obtain ⟨⟨g,hg⟩⟩ := (Nat.card_pos_iff.mp hpos).1
    exact ⟨g, Subtype.ext hg⟩
lemma exists_smul {y z : Place L}
    (h : y.comap (algebraMap K L) = z.comap (algebraMap K L)) :
    ∃ g : Gal(L/K), g • y = z := by
  let v := z.comap (algebraMap K L)
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq Gal(L/K)
    (⟨y,h⟩ : Above (algebraMap K L) v) ⟨z,rfl⟩
  exact ⟨g, congrArg Subtype.val hg⟩
lemma relDeg_eq {y z : Place L}
    (h : y.comap (algebraMap K L) = z.comap (algebraMap K L)) :
    y.relDeg (algebraMap K L) = z.relDeg (algebraMap K L) := by
  obtain ⟨g,rfl⟩ := exists_smul h
  simp
lemma card_above_mul_relDeg {z : Place L} (h : z.comap (algebraMap K L) = v) :
    Fintype.card (Above (algebraMap K L) v) * z.relDeg (algebraMap K L) =
    Module.finrank K L := by
  rw [← sum_relDeg K L v, ← Finset.card_univ, ← Finset.sum_const_nat]
  intro y _
  exact relDeg_eq (y.property.trans h.symm)
lemma range_normMap_eq {y z : Place L}
    (hy : y.comap (algebraMap K L) = v) (hz : z.comap (algebraMap K L) = v) :
    (normMap hy).range = (normMap hz).range := by
  suffices ∀ (u w : Place L) (hu : u.comap (algebraMap K L) = v)
      (hw : w.comap (algebraMap K L) = v), (normMap hu).range ≤ (normMap hw).range from
    le_antisymm (this ..) (this ..)
  intro u w hu hw
  obtain ⟨g,rfl⟩ := exists_smul (hu.trans hw.symm)
  rintro _ ⟨x,rfl⟩
  exact ⟨_, normMap_gal g hu hw (comap_smul_self ..) x⟩
end
open MulAction
variable {w : Place L} (h : w.comap (algebraMap K L) = v)
omit [NumberField K] in
lemma stabilizer_comap (g : stabilizer Gal(L/K) w) :
    w.comap (g.val : L →+* L) = w := (smul_eq_iff ..).mp g.property
public def stabilizerAlgEquiv (g : stabilizer Gal(L/K) w) :
    letI := mapAlgebra _ h
    Gal(w.Completion/v.Completion) :=
  letI := mapAlgebra _ h
  { mapEquiv g.val.toRingEquiv (stabilizer_comap g) with
    commutes' x := by
      change map _ (stabilizer_comap g) (map _ h x) = map _ h x
      rw [← map_comp_apply]
      have he : (g.val : L →+* L).comp (algebraMap K L) = algebraMap K L :=
        RingHom.ext g.val.commutes
      simp only [he] }
lemma stabilizerAlgEquiv_apply (g : stabilizer Gal(L/K) w) (x) :
    letI := mapAlgebra _ h
    stabilizerAlgEquiv h g x = map _ (stabilizer_comap g) x := rfl
public def stabilizerHom :
    letI := mapAlgebra _ h
    stabilizer Gal(L/K) w →* Gal(w.Completion/v.Completion) :=
  letI := mapAlgebra _ h
  { toFun := stabilizerAlgEquiv h
    map_one' := AlgEquiv.ext (fun x => by
      rw [stabilizerAlgEquiv_apply]
      change map _ w.comap_id x = x
      rw [map_id]; rfl)
    map_mul' g k := AlgEquiv.ext (map_comp_apply _ _ (stabilizer_comap k) (stabilizer_comap g)) }
lemma stabilizerHom_apply (g : stabilizer Gal(L/K) w) (x) :
    letI := mapAlgebra _ h
    stabilizerHom h g x = map _ (stabilizer_comap g) x := rfl
lemma stabilizerHom_injective :
    letI := mapAlgebra _ h
    Injective (stabilizerHom h) := by
  let := mapAlgebra _ h
  intro g k he
  refine Subtype.ext (AlgEquiv.ext fun x => ?_)
  have hx := DFunLike.congr_fun he (algebraMap L w.Completion x)
  rw [stabilizerHom_apply, stabilizerHom_apply, map_algebraMap, map_algebraMap] at hx
  exact (algebraMap L w.Completion).injective hx
variable [IsGalois K L]
lemma card_stabilizer (K : Type*) [Field K] [NumberField K]
    [Algebra K L] [IsGalois K L] (w : Place L) :
    Nat.card (stabilizer Gal(L/K) w) = w.relDeg (algebraMap K L) :=
  card_smul (K := K) ⟨w,rfl⟩ ⟨w,rfl⟩
lemma mapAlgebra_isGalois :
    letI := mapAlgebra _ h
    IsGalois v.Completion w.Completion := by
  let := mapAlgebra _ h
  have := mapAlgebra_finite _ h
  refine IsGalois.of_card_aut_eq_finrank _ _ (le_antisymm ?_ ?_)
  · rw [Nat.card_eq_fintype_card]
    exact AlgEquiv.card_le
  · rw [finrank_eq h, ← card_stabilizer]
    exact Nat.card_le_card_of_injective _ (stabilizerHom_injective h)
lemma stabilizerHom_bijective :
    letI := mapAlgebra _ h
    Bijective (stabilizerHom h) := by
  let := mapAlgebra _ h
  have := mapAlgebra_finite _ h
  have := mapAlgebra_isGalois h
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨stabilizerHom_injective h, ?_⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, card_stabilizer,
    IsGalois.card_aut_eq_finrank, finrank_eq h]
public def stabilizerEquiv :
    letI := mapAlgebra _ h
    stabilizer Gal(L/K) w ≃* Gal(w.Completion/v.Completion) :=
  letI := mapAlgebra _ h
  MulEquiv.ofBijective _ (stabilizerHom_bijective h)
lemma stabilizerEquiv_apply (g : stabilizer Gal(L/K) w) (x) :
    letI := mapAlgebra _ h
    stabilizerEquiv h g x = map _ (stabilizer_comap g) x := rfl
lemma mapUnits_normMap (x : w.Completionˣ) :
    mapUnits h (normMap h x) =
      ∏ g : stabilizer Gal(L/K) w, mapUnits (stabilizer_comap g) x := by
  let := mapAlgebra _ h
  have := mapAlgebra_finite _ h
  have := mapAlgebra_isGalois h
  apply Units.ext
  rw [Units.coe_prod]
  change algebraMap v.Completion w.Completion (Algebra.norm _ _) = _
  rw [Algebra.norm_eq_prod_automorphisms]
  exact (Fintype.prod_equiv (stabilizerEquiv h).toEquiv _ _ (fun _ => rfl)).symm
lemma mem_range_map (x : w.Completion) :
    x ∈ Set.range (map _ h) ↔ ∀ g : stabilizer Gal(L/K) w, map _ (stabilizer_comap g) x = x := by
  let := mapAlgebra _ h
  have := mapAlgebra_finite _ h
  have := mapAlgebra_isGalois h
  exact (IsGalois.mem_range_algebraMap_iff_fixed x).trans (stabilizerEquiv h).surjective.forall
lemma mem_range_mapUnits (x : w.Completionˣ) :
    x ∈ (mapUnits h).range ↔ ∀ g : stabilizer Gal(L/K) w,
      mapUnits (stabilizer_comap g) x = x := by
  simp only [Units.ext_iff, coe_mapUnits, ← mem_range_map h]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.val,rfl⟩
  · rintro ⟨y,hy⟩
    exact ⟨Units.mk0 y (fun h0 => x.ne_zero (by rw [← hy, h0, map_zero])), Units.ext hy⟩
end OAI.NumberTheory.Transcendence.Arith.Place
namespace OAI.NumberTheory.Transcendence.Arith.FinPlace
open Place
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]
lemma exists_smul {y z : FinPlace L}
    (h : y.comap (algebraMap K L) = z.comap (algebraMap K L)) :
    ∃ g : Gal(L/K), g • y = z := by
  have hp : (fin y).comap _ = (fin z).comap _ := over_ h
  obtain ⟨g,hg⟩ := Place.exists_smul hp
  exact ⟨g, Place.fin.inj hg⟩
lemma card_above_mul_relDeg {w : FinPlace L} {v : FinPlace K}
    (h : w.comap (algebraMap K L) = v) :
    Fintype.card (Above (algebraMap K L) v) * (fin w).relDeg (algebraMap K L) =
    Module.finrank K L := by
  rw [Fintype.card_congr (aboveEquiv ..), Place.card_above_mul_relDeg (over_ h)]
end OAI.NumberTheory.Transcendence.Arith.FinPlace
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.BaseField ===
section
noncomputable section
open NumberField Function
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
section dimOne
variable (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
lemma algebraMap_surjective_of_dimOne (h : Module.finrank F E = 1) :
    Surjective (algebraMap F E) := by
  have : FiniteDimensional F E := FiniteDimensional.of_finrank_pos (by simp [h])
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Algebra.linearMap F E)
    ((Module.finrank_self F).trans h.symm)).mp (algebraMap F E).injective
lemma algebraMap_equivSelf (e : E ≃ₐ[F] F) (x : E) :
    algebraMap F E (e x) = x :=
  e.injective (e.commutes (e x))
end dimOne
namespace PPlace
open Place
variable {p : ℕ} [Fact p.Prime]
lemma map_commutes {v : PPlace K p} {w : PPlace L p}
    (i : K →+* L) (h : w.place.comap i = v.place) (x : ℚ_[p]) :
    Place.map _ h (algebraMap ℚ_[p] _ x) = algebraMap ℚ_[p] _ x :=
  map_commutes_of_dense (Padic.denseRange_ratCast p) i h x
lemma map_tower {v : PPlace K p} {w : PPlace L p}
    (i : K →+* L) (h : w.place.comap i = v.place) :
    letI := mapAlgebra i h
    IsScalarTower ℚ_[p] v.place.Completion w.place.Completion :=
  letI := mapAlgebra i h
  IsScalarTower.of_algebraMap_eq (fun x => (map_commutes i h x).symm)
variable (v : PPlace ℚ p)
public def ratEquiv : v.place.Completion ≃ₐ[ℚ_[p]] ℚ_[p] :=
  (AlgEquiv.ofBijective (Algebra.ofId ..)
    ⟨(algebraMap ℚ_[p] v.place.Completion).injective, algebraMap_surjective_of_dimOne _
      (v.finrank.trans v.place.rat_deg)⟩).symm
lemma ratEquiv_symm (x : ℚ_[p]) :
    v.ratEquiv.symm x = algebraMap ℚ_[p] _ x := rfl
@[simp] lemma norm_ratEquiv (x : v.place.Completion) :
    ‖v.ratEquiv x‖ = ‖x‖ := by
  rw [← norm_algebraMap' v.place.Completion, algebraMap_equivSelf]
lemma isometry_ratEquiv : Isometry v.ratEquiv :=
  AddMonoidHomClass.isometry_of_norm _ (norm_ratEquiv v)
@[simp] lemma ratEquiv_algebraMap (q : ℚ) :
    v.ratEquiv (algebraMap ℚ _ q) = q := by
  exact map_ratCast v.ratEquiv q
omit [Fact p.Prime] in
lemma rat_comap (w : PPlace L p) : w.place.comap (algebraMap ℚ L) = v.place :=
  (comap_eq_iff _).mp (Subsingleton.elim ..)
variable {v} {i : ℚ →+* L} {w : PPlace L p}
lemma map_rat (h : w.place.comap i = v.place) (x : v.place.Completion) :
    Place.map _ h x = algebraMap ℚ_[p] _ (v.ratEquiv x) := by
  rw [← map_commutes i h, algebraMap_equivSelf]
lemma ratEquiv_norm (h : w.place.comap i = v.place) (x : w.place.Completion) :
    letI := mapAlgebra _ h
    v.ratEquiv (Algebra.norm v.place.Completion x) = Algebra.norm ℚ_[p] x :=
  letI := mapAlgebra _ h
  Algebra.norm_eq_of_ringEquiv v.ratEquiv.toRingEquiv
    (RingHom.ext fun y => (map_rat h y).symm) x
lemma ratEquiv_trace (h : w.place.comap i = v.place) (x : w.place.Completion) :
    letI := mapAlgebra _ h
    v.ratEquiv (Algebra.trace v.place.Completion _ x) =
      Algebra.trace ℚ_[p] _ x :=
  letI := mapAlgebra _ h
  Algebra.trace_eq_of_ringEquiv v.ratEquiv.toRingEquiv
    (RingHom.ext fun y => (map_rat h y).symm) x
lemma ratEquiv_normMap (h : w.place.comap i = v.place) (x : w.place.Completionˣ) :
    v.ratEquiv (normMap h x).val = Algebra.norm ℚ_[p] x.val := ratEquiv_norm h x.val
variable (L v)
omit [Fact p.Prime] in
public def aboveRatEquiv : PPlace L p ≃ Above (algebraMap ℚ L) v.place :=
  Equiv.ofBijective (fun w => ⟨w.place, rat_comap v w⟩)
    ⟨fun _ _ he => place_injective (congrArg Subtype.val he), by
      rintro ⟨_ | y, h⟩
      · cases h
      · have hy : y.comap (algebraMap ℚ L) = v.val := Place.fin.inj h
        have hz : y.resPrime.val = p := by rw [← y.resPrime_comap (algebraMap ℚ L), hy, v.property]
        exact ⟨⟨y, hz⟩, rfl⟩⟩
variable (p) {L}
lemma prod_norm (x : L) :
    ∏ w : PPlace L p, Algebra.norm ℚ_[p] (algebraMap L w.place.Completion x) =
      (Algebra.norm ℚ x : ℚ_[p]) := by
  let u : PPlace ℚ p := Classical.arbitrary _
  erw [← ratEquiv_algebraMap u, ← Place.prod_norm u.place x, map_prod]
  exact Fintype.prod_equiv (aboveRatEquiv L u) _ _
    fun w => (ratEquiv_norm (rat_comap u w) _).symm
lemma sum_trace (x : L) :
    ∑ w : PPlace L p, Algebra.trace ℚ_[p] _ (algebraMap L w.place.Completion x) =
      (Algebra.trace ℚ L x : ℚ_[p]) := by
  let u : PPlace ℚ p := Classical.arbitrary _
  erw [← ratEquiv_algebraMap u, ← Place.sum_trace u.place x, map_sum]
  exact Fintype.sum_equiv (aboveRatEquiv L u) _ _
    fun w => (ratEquiv_trace (rat_comap u w) _).symm
end PPlace
namespace Place.Infinity
variable {v : InfinitePlace K} {w : InfinitePlace L} {i : K →+* L}
lemma map_tower (h : (inf w).comap i = inf v) :
    letI := mapAlgebra i h
    IsScalarTower ℝ (inf v).Completion (inf w).Completion :=
  letI := mapAlgebra i h
  IsScalarTower.of_algebraMap_eq (fun x => (map_commutes_real i h x).symm)
lemma map_real (hv : v.IsReal) (h : (inf w).comap i = inf v) (x) :
    map i h x = algebraMap ℝ _ (equivReal hv x) := by
  rw [← map_commutes_real i h, algebraMap_equivSelf]
lemma equivReal_norm (hv : v.IsReal) (h : (inf w).comap i = inf v)
    (x : (inf w).Completion) :
    letI := mapAlgebra _ h
    equivReal hv (Algebra.norm (inf v).Completion x) = Algebra.norm ℝ x :=
  letI := mapAlgebra _ h
  Algebra.norm_eq_of_ringEquiv (equivReal hv).toRingEquiv
    (RingHom.ext fun y => (map_real hv h y).symm) x
lemma equivReal_trace (hv : v.IsReal) (h : (inf w).comap i = inf v)
    (x : (inf w).Completion) :
    letI := mapAlgebra _ h
    equivReal hv (Algebra.trace (inf v).Completion _ x) = Algebra.trace ℝ _ x :=
  letI := mapAlgebra _ h
  Algebra.trace_eq_of_ringEquiv (equivReal hv).toRingEquiv
    (RingHom.ext fun y => (map_real hv h y).symm) x
lemma norm_isReal (hv : v.IsReal) (x : (inf v).Completion) :
    Algebra.norm ℝ x = equivReal hv x := by
  rw [← Algebra.norm_eq_of_algEquiv (equivReal hv), Algebra.norm_self]
  rfl
variable (v)
lemma norm_unit_ne (x : (inf v).Completionˣ) : Algebra.norm ℝ x.val ≠ 0 :=
  (Units.map (Algebra.norm ℝ) x).ne_zero
public def sign : (inf v).Completionˣ →* ℤˣ where
  toFun x := if 0 < Algebra.norm ℝ x.val then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    simp only [Units.val_mul, map_mul, mul_pos_iff]
    rcases (norm_unit_ne v x).lt_or_gt with h | h <;>
      rcases (norm_unit_ne v y).lt_or_gt with g | g <;>
      simp [h,g, not_lt_of_ge h.le, not_lt_of_ge g.le]
lemma sign_eq_one (x : (inf v).Completionˣ) :
    sign v x = 1 ↔ 0 < Algebra.norm ℝ x.val := by
  simp [sign]
lemma sign_eq_neg_one (x : (inf v).Completionˣ) :
    sign v x = -1 ↔ Algebra.norm ℝ x.val < 0 := by
  simp [sign, le_iff_lt_or_eq]
lemma isOpen_ker_sign : IsOpen ((sign v).ker : Set (inf v).Completionˣ) := by
  rw [show ((sign v).ker : Set (inf v).Completionˣ) = {x | 0 < Algebra.norm ℝ x.val} from
    Set.ext (sign_eq_one v)]
  exact isOpen_lt continuous_const ((continuous_algebraNorm ℝ).comp Units.continuous_val)
lemma continuous_sign : Continuous (sign v) := by
  apply continuous_of_continuousAt_one
  refine continuousAt_const (y := 1) |>.congr ?_
  filter_upwards [(isOpen_ker_sign v).mem_nhds ((sign v).ker.one_mem)] with x hx
  exact Eq.symm hx
lemma sign_sq (x : (inf v).Completionˣ) : sign v (x ^ 2) = 1 := by
  rw [map_pow]
  rcases Int.units_eq_one_or (sign v x) with h|h <;> simp [h]
lemma exists_path (x : (inf v).Completionˣ)
    (hx : ∀ hv : v.IsReal, 0 < equivReal hv x.val) :
    ∃ f : ℝ → (inf v).Completionˣ, Continuous f ∧ f 0 = 1 ∧ f 1 = x ∧
      ∀ a b, f (a+b) = f a * f b := by
  rcases v.isReal_or_isComplex with h|h
  · let e := equivReal h
    let r := Real.log (e x.val)
    have hr : Real.exp r = e x.val :=
      Real.exp_log (hx h)
    refine ⟨fun a => Units.mk0 (e.symm (Real.exp (a * r)))
      ((map_ne_zero_iff _ e.symm.injective).mpr (Real.exp_ne_zero _)), ?_, ?_, ?_, ?_⟩
    · exact Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
        (e.symm.toLinearMap.continuous_of_finiteDimensional.comp
          (Real.continuous_exp.comp (continuous_id.mul continuous_const)))
    · ext; simp
    · ext; simp [hr]
    · intro a b; ext; simp [add_mul, Real.exp_add]
  · let e := equivComplex h
    let r := Complex.log (e x.val)
    have hr : Complex.exp r = e x.val :=
      Complex.exp_log ((map_ne_zero_iff e e.injective).mpr x.ne_zero)
    refine ⟨fun a => Units.mk0 (e.symm (Complex.exp ((a:ℂ) * r)))
      ((map_ne_zero_iff _ e.symm.injective).mpr (Complex.exp_ne_zero _)), ?_, ?_, ?_, ?_⟩
    · exact Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
        (e.symm.toLinearMap.continuous_of_finiteDimensional.comp
          (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))
    · ext; simp
    · ext; simp [hr]
    · intro a b; ext; simp [add_mul, Complex.exp_add]
lemma sign_eq_one_iff (x : (inf v).Completionˣ) :
    sign v x = 1 ↔ ∀ hv : v.IsReal, 0 < equivReal hv x.val := by
  constructor
  · intro hx hv
    rw [← norm_isReal]
    exact (sign_eq_one ..).mp hx
  · intro hx
    obtain ⟨f, _, _, h1, hadd⟩ := exists_path v x hx
    rw [← h1, show (1:ℝ) = 1/2 + 1/2 by norm_num, hadd, ← sq, sign_sq]
lemma exists_pow (x : (inf v).Completionˣ) (hx : sign v x = 1) {n : ℕ} (hn : n ≠ 0) :
    ∃ y, y ^ n = x := by
  obtain ⟨f, _, h0, h1, hadd⟩ := exists_path v x ((sign_eq_one_iff ..).mp hx)
  have hp (a : ℝ) (k : ℕ) : f a ^ k = f (k * a) := by
    induction k with
    | zero => simp [h0]
    | succ k ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, hadd]
  exact ⟨f (n : ℝ)⁻¹, by rw [hp, mul_inv_cancel₀ (by exact_mod_cast hn), h1]⟩
lemma sign_square_iff (x : (inf v).Completionˣ) :
    sign v x = 1 ↔ ∃ y, y ^ 2 = x :=
  ⟨fun hx => exists_pow v x hx (by decide), by rintro ⟨y,rfl⟩; exact sign_sq ..⟩
lemma sign_ker_le {H : Subgroup (inf v).Completionˣ} (hH : IsOpen (H : Set (inf v).Completionˣ)) :
    (sign v).ker ≤ H := by
  intro x hx
  obtain ⟨f, hc, h0, h1, _⟩ := exists_path v x ((sign_eq_one_iff ..).mp hx)
  exact (isPreconnected_range hc).subset_isClopen
    ⟨H.isClosed_of_isOpen hH, hH⟩ ⟨1, ⟨0,h0⟩, H.one_mem⟩ ⟨1, h1⟩
variable {v}
lemma sign_real (hv : v.IsReal) (x : (inf v).Completionˣ) :
    sign v x = 1 ↔ 0 < equivReal hv x.val := by rw [sign_eq_one, norm_isReal hv]
lemma sign_neg_one (hv : v.IsReal) : sign v (-1) = -1 := by
  rw [sign_eq_neg_one, norm_isReal hv]; simp
lemma sign_surjective (hv : v.IsReal) : Surjective (sign v) := by
  intro u
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1,map_one _⟩
  · exact ⟨-1, sign_neg_one hv⟩
lemma sign_complex (hv : v.IsComplex) (x : (inf v).Completionˣ) :
    sign v x = 1 :=
  (sign_eq_one_iff ..).mpr (fun h =>
    (InfinitePlace.not_isReal_iff_isComplex.mpr hv h).elim)
lemma sign_normMap (h : (inf w).comap i = inf v) (x : (inf w).Completionˣ) :
    sign v (normMap h x) = sign w x := by
  let := mapAlgebra i h
  have := map_tower h
  have he : Algebra.norm ℝ (normMap h x).val = Algebra.norm ℝ x.val :=
    Algebra.norm_norm (S := (inf v).Completion)
  simp [sign, he]
lemma sign_mapUnits (h : (inf w).comap i = inf v) (x : (inf v).Completionˣ) :
    sign w (mapUnits h x) = sign v x ^ (inf w).relDeg i := by
  rw [← sign_normMap h, normMap_mapUnits, map_pow]
lemma ker_sign_le_range (h : (inf w).comap i = inf v) :
    (sign v).ker ≤ (normMap h).range := by
  intro x hx
  obtain ⟨y, rfl⟩ := exists_pow v x hx ((inf w).relDeg_pos i).ne'
  exact ⟨_, normMap_mapUnits h y⟩
lemma range_normMap_complex (h : (inf w).comap i = inf v) (hw : w.IsComplex) :
    (normMap h).range = (sign v).ker := by
  refine le_antisymm ?_ (ker_sign_le_range h)
  rintro _ ⟨x,rfl⟩
  exact (sign_normMap h x).trans (sign_complex hw x)
omit [NumberField K] [NumberField L] in
lemma relDeg_inf (h : (inf w).comap i = inf v) :
    (inf w).relDeg i = if v.IsReal ∧ w.IsComplex then 2 else 1 := by
  rw [relDeg, h, deg_inf, deg_inf, InfinitePlace.mult, InfinitePlace.mult]
  by_cases hw : w.IsReal
  · have hv : v.IsReal := Place.inf.inj h ▸ hw.comap i
    simp [hw,hv,← InfinitePlace.not_isReal_iff_isComplex]
  · by_cases hv : v.IsReal <;> simp [hw,hv,← InfinitePlace.not_isReal_iff_isComplex]
lemma mem_range_normMap (h : (inf w).comap i = inf v) (x : (inf v).Completionˣ) :
    x ∈ (normMap h).range ↔ (w.IsComplex → sign v x = 1) := by
  by_cases hw : w.IsComplex
  · rw [range_normMap_complex h hw, imp_iff_right hw]; rfl
  · simp only [hw, false_implies, iff_true]
    exact ⟨mapUnits h x, by rw [normMap_mapUnits, relDeg_inf h, if_neg (by simp [hw]), pow_one]⟩
lemma exists_pow_iff {n : ℕ} (hn : n ≠ 0) (x : (inf v).Completionˣ) :
    (∃ y, y ^ n = x) ↔ (Even n → sign v x = 1) := by
  constructor
  · rintro ⟨y, rfl⟩ ⟨k,hk⟩
    rw [hk, ← mul_two, pow_mul, sign_sq]
  · intro hx
    rcases Nat.even_or_odd n with he | ho
    · exact exists_pow _ _ (hx he) hn
    · have hu : sign v (x / x ^ n) = 1 := by
        rw [map_div, map_pow]
        rcases Int.units_eq_one_or (sign v x) with h|h
        · rw [h, one_pow, div_self']
        · rw [h, ho.neg_one_pow, div_self']
      obtain ⟨y,hy⟩ := exists_pow _ _ hu hn
      exact ⟨y*x, by rw [mul_pow, hy, div_mul_cancel]⟩
lemma index_ker_sign (v : InfinitePlace K) :
    (sign v).ker.index = if v.IsReal then 2 else 1 := by
  split
  · rename_i hv
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (sign_surjective hv), Subgroup.card_top]
    simp
  · rename_i hv
    rw [show (sign v).ker = ⊤ from top_unique (fun x _ =>
      sign_complex (InfinitePlace.not_isReal_iff_isComplex.mp hv) x), Subgroup.index_top]
lemma index_range_normMap (h : (inf w).comap i = inf v) :
    (normMap h).range.index = (inf w).relDeg i := by
  rw [relDeg_inf h]
  by_cases hw : w.IsComplex
  · simp [hw, range_normMap_complex h hw, index_ker_sign]
  · have htop : (normMap h).range = ⊤ :=
      top_unique fun x _ => (mem_range_normMap h x).mpr (fun hc => (hw hc).elim)
    simp [htop, hw]
lemma isOpen_range_normMap (h : (inf w).comap i = inf v) :
    IsOpen ((normMap h).range : Set (inf v).Completionˣ) :=
  Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset
    ((isOpen_ker_sign v).mem_nhds (sign v).ker.one_mem)
    (ker_sign_le_range h))
end Place.Infinity
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Places ===
section
namespace OAI.NumberTheory.Transcendence.Arith
variable (K : Type*) [Field K] [NumberField K] {L : Type*} [Field L] [NumberField L]
public def places (S : Set Nat.Primes) : Set (Place K) :=
  {v | v.base.elim True (· ∈ S)}
variable {K} {S : Set Nat.Primes}
@[simp] lemma inf_mem_places (v : NumberField.InfinitePlace K) :
    Place.inf v ∈ places K S := trivial
@[simp] lemma fin_mem_places (v : FinPlace K) :
    Place.fin v ∈ places K S ↔ v.resPrime ∈ S := Iff.rfl
lemma Place.IsInf.mem_places {v : Place K} (hv : v.IsInf) : v ∈ places K S := by
  cases v <;> simp_all
@[simp] lemma comap_mem_places (f : K →+* L) (w : Place L) :
    w.comap f ∈ places K S ↔ w ∈ places L S := by simp [places]
lemma places_mono : Monotone (places K) := by
  rintro _ _ h (_|_) <;> simp
  exact fun hv ↦ h hv
lemma places_finite (h : S.Finite) : (places K S).Finite := by
  refine ((Place.finite_base K none).union
    (h.biUnion fun p _ ↦ Place.finite_base K (some p))).subset ?_
  rintro (_|v) hv
  · exact Or.inl rfl
  · exact Or.inr (Set.mem_biUnion hv rfl)
end OAI.NumberTheory.Transcendence.Arith
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.SUnit ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open NumberField
section
variable (K : Type*) [Field K] [NumberField K] (S : Set Nat.Primes)
public def SIntegers : Subalgebra (𝓞 K) K where
  carrier := {x | ∀ v : FinPlace K, v.resPrime ∉ S → v.abv x ≤ 1}
  add_mem' hx hy v h := (v.isNonarchimedean _ _).trans (max_le (hx v h) (hy v h))
  mul_mem' hx hy v h := by
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.abv.nonneg _) (hx v h)).trans (hy v h)
  algebraMap_mem' x v _ := v.abv_le_one x
variable {K S}
lemma mem_SIntegers {x : K} :
    x ∈ SIntegers K S ↔ ∀ v : FinPlace K, v.resPrime ∉ S → v.abv x ≤ 1 :=
  Iff.rfl
lemma SIntegers_mono {T : Set Nat.Primes} (h : S ⊆ T) :
    SIntegers K S ≤ SIntegers K T :=
  fun _ hx v hv => hx v (fun he => hv (h he))
lemma mem_SIntegers_empty {x : K} :
    x ∈ SIntegers K ∅ ↔ IsIntegral ℤ x := by
  simp [mem_SIntegers, FinPlace.isIntegral_iff]
lemma mem_SIntegers_of_integral {x : K} (h : IsIntegral ℤ x) : x ∈ SIntegers K S :=
  SIntegers_mono (Set.empty_subset _) (mem_SIntegers_empty.mpr h)
public def SDenoms (S : Set Nat.Primes) : Submonoid ℕ :=
  Submonoid.closure (Subtype.val '' S)
lemma prime_mem_SDenoms {p : Nat.Primes} (hp : p ∈ S) : p.val ∈ SDenoms S :=
  Submonoid.subset_closure ⟨_, hp, rfl⟩
lemma SDenoms_ne_zero {d : ℕ} (h : d ∈ SDenoms S) : d ≠ 0 := by
  induction h using Submonoid.closure_induction with
  | mem _ h => obtain ⟨p, _, rfl⟩ := h; exact p.property.ne_zero
  | one => exact one_ne_zero
  | mul _ _ _ _ h₁ h₂ => exact mul_ne_zero h₁ h₂
lemma FinPlace.abv_nat_le_one' (v : FinPlace K) (d : ℕ) :
    v.abv d ≤ 1 := by
  simpa using v.abv_le_one d
lemma abv_SDenoms {v : FinPlace K} (hv : v.resPrime ∉ S) {d : ℕ} (h : d ∈ SDenoms S) :
    v.abv d = 1 := by
  induction h using Submonoid.closure_induction with
  | mem _ h =>
    obtain ⟨p, hp, rfl⟩ := h
    have ne : v.resPrime.val ≠ p.val := fun e => hv ((Subtype.ext e).symm ▸ hp)
    simpa using (v.abv_eq_one_iff p.val).mpr ((v.prime_mem_iff _ p.property).not.mpr ne)
  | one => simp
  | mul _ _ _ _ h₁ h₂ => rw [Nat.cast_mul, map_mul, h₁, h₂, one_mul]
private lemma exists_SDenominator (x : K) (hx : x ∈ SIntegers K S)
    (t : Finset (FinPlace K)) :
    ∃ d ∈ SDenoms S, ∀ v ∈ t, v.abv (d * x) ≤ 1 := by
  classical
  induction t using Finset.induction with
  | empty => exact ⟨1, one_mem _, by simp⟩
  | insert v t _ ih =>
    obtain ⟨d, hd, hi⟩ := ih
    by_cases hle : v.abv (d * x) ≤ 1
    · exact ⟨d, hd, by simpa using And.intro hle hi⟩
    have hv : v.resPrime ∈ S := by
      by_contra h
      apply hle
      rw [map_mul, abv_SDenoms h hd, one_mul]
      exact hx v h
    have hpos := zero_lt_one.trans (not_le.mp hle)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hpos) v.abv_resPrime_lt_one
    refine ⟨_, mul_mem (pow_mem (prime_mem_SDenoms hv) n) hd, fun w hw => ?_⟩
    rw [Nat.cast_mul, mul_assoc, map_mul]
    rcases Finset.mem_insert.mp hw with he | he
    · rw [he, Nat.cast_pow, map_pow]
      exact ((lt_div_iff₀ hpos).mp hn).le
    · exact (mul_le_of_le_one_left (w.abv.nonneg _) (w.abv_nat_le_one' _)).trans (hi w he)
lemma mem_SIntegers_iff_exists {x : K} :
    x ∈ SIntegers K S ↔ ∃ d ∈ SDenoms S, IsIntegral ℤ (d * x) := by
  constructor
  · intro hx
    have hf : {v : FinPlace K | ¬v.abv x ≤ 1}.Finite :=
      Place.eventually_iff_fin.mp (Place.eventually_le_one x)
    obtain ⟨d, hd, hi⟩ := exists_SDenominator x hx hf.toFinset
    refine ⟨d, hd, (FinPlace.isIntegral_iff _).mpr fun v => ?_⟩
    by_cases h : v.abv x ≤ 1
    · rw [map_mul]
      exact (mul_le_of_le_one_left (v.abv.nonneg _) (v.abv_nat_le_one' _)).trans h
    · exact hi _ (hf.mem_toFinset.mpr h)
  · rintro ⟨d, hd, hi⟩ v hv
    simpa only [map_mul, abv_SDenoms hv hd, one_mul] using (FinPlace.isIntegral_iff _).mp hi v
lemma SIntegers_eq_adjoin (K : Type*) [Field K] [NumberField K] (S : Set Nat.Primes) :
    SIntegers K S = Algebra.adjoin (𝓞 K) ((fun p => (p.val : K)⁻¹) '' S) := by
  let A := Algebra.adjoin (𝓞 K) ((fun p => (p.val : K)⁻¹) '' S)
  apply le_antisymm
  · have hinv (d : ℕ) (hd : d ∈ SDenoms S) : (d : K)⁻¹ ∈ A := by
      induction hd using Submonoid.closure_induction with
      | mem _ h =>
        obtain ⟨p, hp, rfl⟩ := h
        exact Algebra.subset_adjoin ⟨p, hp, rfl⟩
      | one => simp
      | mul _ _ _ _ h₁ h₂ => rw [Nat.cast_mul, mul_inv]; exact mul_mem h₁ h₂
    intro x hx
    obtain ⟨d, hd, hi⟩ := mem_SIntegers_iff_exists.mp hx
    rw [← inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (SDenoms_ne_zero hd)) x]
    exact mul_mem (hinv d hd) (A.algebraMap_mem ⟨_, hi⟩)
  · apply Algebra.adjoin_le
    rintro _ ⟨p, hp, rfl⟩ v hv
    rw [map_inv₀, abv_SDenoms hv (prime_mem_SDenoms hp), inv_one]
variable {L : Type*} [Field L] [NumberField L]
lemma map_mem_SIntegers (i : K →+* L) (x : K) :
    i x ∈ SIntegers L S ↔ x ∈ SIntegers K S := by
  rw [mem_SIntegers_iff_exists, mem_SIntegers_iff_exists]
  refine exists_congr (fun d => and_congr Iff.rfl ?_)
  rw [← map_natCast i, ← map_mul]
  exact isIntegral_algHom_iff i.toIntAlgHom i.injective
lemma norm_mem_SIntegers (K : Type*) [Field K] [NumberField K]
    [Algebra K L] {x : L} (h : x ∈ SIntegers L S) :
    Algebra.norm K x ∈ SIntegers K S := by
  obtain ⟨d, hd, hi⟩ := mem_SIntegers_iff_exists.mp h
  refine mem_SIntegers_iff_exists.mpr ⟨_, pow_mem hd (Module.finrank K L), ?_⟩
  simpa only [map_mul, Algebra.norm_natCast, Nat.cast_pow] using Algebra.isIntegral_norm K hi
public def SUnits (K : Type*) [Field K] [NumberField K] (S : Set Nat.Primes) : Subgroup Kˣ where
  carrier := {x | ∀ v : FinPlace K, v.resPrime ∉ S → v.abv x = 1}
  one_mem' _ _ := map_one _
  mul_mem' hx hy v h := by rw [Units.val_mul, map_mul, hx v h, hy v h, one_mul]
  inv_mem' hx v h := by rw [Units.val_inv_eq_inv_val, map_inv₀, hx v h, inv_one]
lemma mem_SUnits {x : Kˣ} :
    x ∈ SUnits K S ↔ ∀ v : FinPlace K, v.resPrime ∉ S → v.abv x = 1 :=
  Iff.rfl
lemma SUnits_mono {T : Set Nat.Primes} (h : S ⊆ T) : SUnits K S ≤ SUnits K T :=
  fun _ hx v hv => hx v (fun he => hv (h he))
lemma mem_SUnits_iff {x : Kˣ} :
    x ∈ SUnits K S ↔ (x : K) ∈ SIntegers K S ∧ ((x⁻¹ : Kˣ) : K) ∈ SIntegers K S := by
  constructor
  · intro h
    have hi := (SUnits K S).inv_mem h
    exact ⟨fun v hv => (h v hv).le, fun v hv => (hi v hv).le⟩
  · rintro ⟨h,hi⟩ v hv
    refine le_antisymm (h v hv) ((inv_le_one₀ (v.abv.pos x.ne_zero)).mp ?_)
    simpa using hi v hv
lemma map_mem_SUnits (i : K →+* L) (x : Kˣ) :
    Units.map i.toMonoidHom x ∈ SUnits L S ↔ x ∈ SUnits K S := by
  rw [mem_SUnits_iff, mem_SUnits_iff]
  exact and_congr (map_mem_SIntegers i _) (map_mem_SIntegers i _)
lemma norm_mem_SUnits (K : Type*) [Field K] [NumberField K]
    [Algebra K L] {x : Lˣ} (h : x ∈ SUnits L S) :
    Units.map (Algebra.norm K) x ∈ SUnits K S :=
  mem_SUnits_iff.mpr ⟨norm_mem_SIntegers K (mem_SUnits_iff.mp h).1,
    norm_mem_SIntegers K (mem_SUnits_iff.mp h).2⟩
namespace SUnits
lemma subgroup_eq_units (A : Submonoid K) (h : ∀ x : K, x ∈ SIntegers K S ↔ x ∈ A) :
    SUnits K S = A.units :=
  Subgroup.ext fun _ => mem_SUnits_iff.trans (and_congr (h _) (h _))
public def equivUnitsOf (A : Submonoid K) (h : ∀ x : K, x ∈ SIntegers K S ↔ x ∈ A) :
    SUnits K S ≃* Aˣ :=
  (MulEquiv.subgroupCongr (subgroup_eq_units A h)).trans A.unitsEquivUnitsType
public def equivUnits : SUnits K S ≃* (SIntegers K S)ˣ :=
  equivUnitsOf (SIntegers K S).toSubmonoid (fun _ => Iff.rfl)
public def emptyEquiv : SUnits K ∅ ≃* (𝓞 K)ˣ :=
  equivUnitsOf (integralClosure ℤ K).toSubmonoid (fun _ => mem_SIntegers_empty)
public def map (i : K →+* L) : SUnits K S →* SUnits L S :=
  ((Units.map i.toMonoidHom).comp (SUnits K S).subtype).codRestrict _
    (fun x => (map_mem_SUnits i _).mpr x.property)
public def norm (K : Type*) [Field K] [NumberField K] [Algebra K L] :
    SUnits L S →* SUnits K S :=
  ((Units.map (Algebra.norm K)).comp (SUnits L S).subtype).codRestrict _
    (fun x => norm_mem_SUnits K x.property)
end SUnits
section P
public abbrev PUnits (K : Type*) [Field K] [NumberField K] (p : ℕ) [hp : Fact p.Prime] :=
  SUnits K {⟨p,hp.out⟩}
public abbrev puncturedIntegers (K : Type*) [Field K] (p : ℕ) : Subalgebra (𝓞 K) K :=
  Algebra.adjoin (𝓞 K) {(p : K)⁻¹}
variable {p : ℕ} [hp : Fact p.Prime]
lemma mem_PUnits {x : Kˣ} :
    x ∈ PUnits K p ↔ ∀ v : FinPlace K, v.resPrime.val ≠ p → v.abv x = 1 := by
  exact mem_SUnits.trans (forall_congr' fun _ => imp_congr (not_congr Subtype.ext_iff) Iff.rfl)
lemma puncturedIntegers_eq (K : Type*) [Field K] [NumberField K] (p : ℕ) [hp : Fact p.Prime] :
    puncturedIntegers K p = SIntegers K {⟨p,hp.out⟩} := by
  rw [SIntegers_eq_adjoin]
  exact congrArg (Algebra.adjoin (𝓞 K))
    (show (fun q : Nat.Primes => (q.val : K)⁻¹) '' {⟨p, hp.out⟩} =
      {(p : K)⁻¹} from Set.image_singleton).symm
public def PUnits.equivUnits : PUnits K p ≃* (puncturedIntegers K p)ˣ :=
  SUnits.equivUnitsOf (puncturedIntegers K p).toSubmonoid (by rw [puncturedIntegers_eq]; exact fun _ => Iff.rfl)
lemma mem_puncturedIntegers {x : K} :
    x ∈ puncturedIntegers K p ↔ ∃ n : ℕ, IsIntegral ℤ ((p : K)^n * x) := by
  rw [puncturedIntegers_eq, mem_SIntegers_iff_exists]
  erw [SDenoms, Set.image_singleton]
  simp [Submonoid.mem_closure_singleton]
lemma PUnits.rat {x : ℚˣ} (hx : x ∈ PUnits ℚ p) :
    ∃ z : ℤ, (x : ℚ) = (p : ℚ)^z ∨ (x : ℚ) = -(p : ℚ)^z := by
  have num (y : ℚ) (hy : y ∈ SIntegers ℚ {⟨p,hp.out⟩}) :
      ∃ (n : ℕ) (r : ℤ), (r : ℚ) = (p : ℚ)^n * y := by
    rw [← puncturedIntegers_eq, mem_puncturedIntegers] at hy
    obtain ⟨n, hi⟩ := hy
    exact ⟨n, (isIntegrallyClosed_iff ℚ).mp (by infer_instance) hi⟩
  obtain ⟨n,r,hr⟩ := num x (mem_SUnits_iff.mp hx).1
  obtain ⟨m,s,hs⟩ := num _ (mem_SUnits_iff.mp hx).2
  have he : r.natAbs ∣ p ^ (n+m) := by
    rw [← Int.natCast_dvd_natCast, Int.natAbs_dvd]
    use s
    apply_fun (fun t : ℤ => (t : ℚ))
    · push_cast
      rw [hr, hs, mul_mul_mul_comm, Units.mul_inv, mul_one, pow_add]
    · exact Int.cast_injective
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp.out).mp he
  have pne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  use (k:ℤ) - n
  rw [zpow_sub₀ pne, zpow_natCast, zpow_natCast, ← neg_div, eq_div_iff (pow_ne_zero n pne),
    eq_div_iff (pow_ne_zero n pne), mul_comm, ← hr]
  exact_mod_cast Int.natAbs_eq_iff.mp hk
lemma PUnits.norm_rat {x : Kˣ} (hx : x ∈ PUnits K p) :
    ∃ z : ℤ, Algebra.norm ℚ (x : K) = (p : ℚ)^z ∨ Algebra.norm ℚ (x : K) = -(p : ℚ)^z :=
  rat (norm_mem_SUnits ℚ hx)
end P
public def IsUniformizerPower (v : FinPlace K) (a : 𝓞 K) (n : ℕ) : Prop :=
  0 < n ∧ Ideal.span {a} = v.asIdeal ^ n
lemma FinPlace.exists_power_principal (v : FinPlace K) :
    ∃ a n, IsUniformizerPower v a n := by
  obtain ⟨n,hn,h⟩ := FinPlace.exists_common_principal_pow K
  obtain ⟨a,ha⟩ := h v
  exact ⟨a,n,hn,ha⟩
namespace IsUniformizerPower
variable {v : FinPlace K} {a : 𝓞 K} {n : ℕ} (ha : IsUniformizerPower v a n)
include ha
omit [NumberField K] in
lemma ne_zero : a ≠ 0 := by
  intro he
  have := pow_ne_zero n (show v.asIdeal ≠ 0 from v.ne_bot)
  rw [← ha.2, he, Ideal.span_singleton_eq_bot.mpr rfl] at this
  exact this rfl
omit [NumberField K] in
lemma coe_ne_zero : (a : K) ≠ 0 := by exact_mod_cast ha.ne_zero
lemma abv : v.abv a = (v.step ^ n)⁻¹ :=
  v.abv_of_span_eq_pow ha.2
lemma abv_lt : v.abv a < 1 := by
  rw [ha.abv]
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ v.one_lt_step ha.1.ne')
lemma abv_ne {w : FinPlace K} (hw : w ≠ v) : w.abv a = 1 :=
  FinPlace.abv_of_span_eq_pow_ne ha.2 hw
lemma mem_SUnits (h : v.resPrime ∈ S) : Units.mk0 _ ha.coe_ne_zero ∈ SUnits K S :=
  fun _ hw => ha.abv_ne (fun e => hw (e.symm ▸ h))
lemma mem_PUnits {p : ℕ} [Fact p.Prime] (h : v.resPrime.val = p) :
    Units.mk0 _ ha.coe_ne_zero ∈ PUnits K p :=
  ha.mem_SUnits (Set.mem_singleton_iff.mpr (Subtype.ext h))
end IsUniformizerPower
end
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Adele.Ray ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Filter Topology NumberField
open scoped RestrictedProduct Classical
variable {K : Type*} [Field K] [NumberField K]
namespace RProd
open RestrictedProduct
variable {ι : Type*} {X : ι → Type*} {A : (i : ι) → Set (X i)}
public def pi (U : (i : ι) → Set (X i)) : Set (Πʳ i, [X i, A i]) := {x | ∀ i, x i ∈ U i}
variable [∀ i, TopologicalSpace (X i)] {U : (i : ι) → Set (X i)}
    {x : Πʳ i, [X i, A i]}
lemma mem_nhds_pi (ha : ∀ i, IsOpen (A i))
    (hU : ∀ i, U i ∈ 𝓝 (x i)) (he : ∀ᶠ i in cofinite, A i ⊆ U i) :
    pi U ∈ 𝓝 x := by
  obtain ⟨hc, S, hs, hx⟩ := (tendsto_iff ha).mp (tendsto_id (x := 𝓝 x))
  let T := S ∩ {i | A i ⊆ U i}
  have ht : Tᶜ.Finite := inter_mem hs he
  have hu : ∀ᶠ y in 𝓝 x, ∀ i ∈ Tᶜ, y i ∈ U i :=
    (eventually_all_finite ht).mpr fun i _ => hc i (hU i)
  filter_upwards [hx, hu] with y hy hu' i
  by_cases hi : i ∈ T
  · exact hi.2 (hy i hi.1)
  exact hu' i hi
lemma isOpen_pi (ha : ∀ i, IsOpen (A i))
    (hU : ∀ i, IsOpen (U i)) (he : ∀ᶠ i in cofinite, A i ⊆ U i) :
    IsOpen (pi U : Set (Πʳ i, [X i, A i])) :=
  isOpen_iff_mem_nhds.mpr fun _ hx => mem_nhds_pi ha (fun i => (hU i).mem_nhds (hx i)) he
lemma exists_pi (ha : ∀ i, IsOpen (A i)) {s : Set (Πʳ i, [X i, A i])} (hs : s ∈ 𝓝 x) :
    ∃ U, (∀ i, U i ∈ 𝓝 (x i)) ∧ (∀ᶠ i in cofinite, U i = A i) ∧ pi U ⊆ s := by
  let S := {i | x i ∈ A i}
  let x' : Πʳ i, [X i, A i]_[𝓟 S] := ⟨x, fun _ hi => hi⟩
  have h : cofinite ≤ 𝓟 S := le_principal_iff.mpr x.2
  have h' : inclusion X A h ⁻¹' s ∈ 𝓝 x' := (continuous_inclusion h).tendsto x' hs
  rw [isEmbedding_coe_of_principal.isInducing.nhds_eq_comap, nhds_pi, mem_comap] at h'
  obtain ⟨t, ht, hts⟩ := h'
  obtain ⟨I, hI, u, hu, hut⟩ := Filter.mem_pi.mp ht
  let U i := {y | (i ∈ S → y ∈ A i) ∧ (i ∈ I → y ∈ u i)}
  refine ⟨U, fun i => ?_, ?_, fun y hy => ?_⟩
  · dsimp only [U]
    refine inter_mem ?_ (mem_of_superset (hu i) (fun _ h' _ => h'))
    by_cases hi : i ∈ S
    · exact mem_of_superset ((ha i).mem_nhds hi) (fun _ ha' _ => ha')
    exact mem_of_superset univ_mem (fun _ _ hi' => (hi hi').elim)
  · have : Iᶜ ∈ cofinite := by simpa
    filter_upwards [le_principal_iff.mp h, this] with i hi hi'
    ext
    simp [U, hi, show i ∉ I from hi']
  · let y' : Πʳ i, [X i, A i]_[𝓟 S] := ⟨y, fun i hi => (hy i).1 hi⟩
    exact @hts y' (hut fun i => (hy i).2)
lemma isCompact_pi (ha : ∀ i, IsOpen (A i)) (hU : ∀ i, IsCompact (U i))
    (he : ∀ᶠ i in cofinite, U i ⊆ A i) :
    IsCompact (pi U : Set (Πʳ i, [X i, A i])) := by
  have (i : ι) : CompactSpace (U i) := isCompact_iff_compactSpace.mp (hU i)
  let f (y : Π i, U i) : Πʳ i, [X i, A i] :=
    ⟨fun i => y i, he.mono fun i hi => hi (y i).2⟩
  have hc : Continuous f :=
    continuous_iff_continuousAt.mpr fun _ => (tendsto_iff ha).mpr
      ⟨fun i => (continuous_subtype_val.comp (continuous_apply i)).tendsto _,
        _, he, .of_forall fun y i hi => hi (y i).2⟩
  have hr : Set.range f = pi U := by
    apply Set.Subset.antisymm
    · rintro _ ⟨y, rfl⟩ i; exact (y i).2
    exact fun y hy => ⟨fun i => ⟨y i, hy i⟩, rfl⟩
  exact hr ▸ isCompact_range hc
end RProd
namespace Adele
public def pi (U : ∀ v : Place K, Set v.Completion) : Set (Adele K) := RProd.pi U
variable {U : ∀ v : Place K, Set v.Completion}
lemma mem_pi (x : Adele K) : x ∈ pi U ↔ ∀ v, x v ∈ U v := Iff.rfl
lemma pi_mem_nhds {x : Adele K}
    (h : ∀ v, U v ∈ 𝓝 (x v)) (he : ∀ᶠ v in cofinite, (v.subring : Set _) ⊆ U v) :
    pi U ∈ 𝓝 x :=
  RProd.mem_nhds_pi Place.isOpen_subring h he
lemma exists_pi {x : Adele K} {s : Set (Adele K)} (hs : s ∈ 𝓝 x) :
    ∃ U, (∀ v, U v ∈ 𝓝 (x v)) ∧
      (∀ᶠ v in cofinite, U v = (v.subring : Set _)) ∧ pi U ⊆ s :=
  RProd.exists_pi Place.isOpen_subring hs
lemma isOpen_pi (h : ∀ v, IsOpen (U v))
    (he : ∀ᶠ v in cofinite, (v.subring : Set _) ⊆ U v) :
    IsOpen (pi U) := RProd.isOpen_pi Place.isOpen_subring h he
lemma isCompact_pi (h : ∀ v, IsCompact (U v))
    (he : ∀ᶠ v in cofinite, U v ⊆ (v.subring : Set _)) :
    IsCompact (pi U) := RProd.isCompact_pi Place.isOpen_subring h he
end Adele
namespace Idele
public def pi (U : ∀ v : Place K, Set v.Completionˣ) : Set (Idele K) := RProd.pi U
variable {U : ∀ v : Place K, Set v.Completionˣ}
lemma mem_pi (x : Idele K) : x ∈ pi U ↔ ∀ v, x v ∈ U v := Iff.rfl
lemma pi_mem_nhds {x : Idele K}
    (h : ∀ v, U v ∈ 𝓝 (x v)) (he : ∀ᶠ v in cofinite, (v.subgroup : Set _) ⊆ U v) :
    pi U ∈ 𝓝 x :=
  RProd.mem_nhds_pi Place.isOpen_subgroup h he
lemma exists_pi {x : Idele K} {s : Set (Idele K)} (hs : s ∈ 𝓝 x) :
    ∃ U, (∀ v, U v ∈ 𝓝 (x v)) ∧
      (∀ᶠ v in cofinite, U v = (v.subgroup : Set _)) ∧ pi U ⊆ s :=
  RProd.exists_pi Place.isOpen_subgroup hs
lemma isOpen_pi (h : ∀ v, IsOpen (U v))
    (he : ∀ᶠ v in cofinite, (v.subgroup : Set _) ⊆ U v) :
    IsOpen (pi U) := RProd.isOpen_pi Place.isOpen_subgroup h he
lemma isCompact_pi (h : ∀ v, IsCompact (U v))
    (he : ∀ᶠ v in cofinite, U v ⊆ (v.subgroup : Set _)) :
    IsCompact (pi U) := RProd.isCompact_pi Place.isOpen_subgroup h he
end Idele
namespace Idele
variable {v : Place K} {x : Idele K} {U : ∀ v : Place K, Subgroup v.Completionˣ}
    {H : Subgroup (Idele K)}
public def box (V : ∀ v : Place K, Subgroup v.Completionˣ) : Subgroup (Idele K) where
  carrier := pi fun v => V v
  one_mem' := fun v => (V v).one_mem
  mul_mem' hx hy v := (V v).mul_mem (hx v) (hy v)
  inv_mem' hx v := (V v).inv_mem (hx v)
lemma mem_box : x ∈ box U ↔ ∀ v, x v ∈ U v := Iff.rfl
lemma box_mono : Monotone (box (K := K)) :=
  fun _ _ h _ hx v => h v (hx v)
lemma single_mem_box {y : v.Completionˣ} : single v y ∈ box U ↔ y ∈ U v := by
  constructor
  · intro h; simpa using h v
  intro h w
  rcases eq_or_ne w v with rfl | hne
  · simpa
  simp [single_ne hne]
lemma isOpen_box (h : ∀ w, IsOpen (U w : Set w.Completionˣ)) (he : ∀ᶠ w in cofinite, w.subgroup ≤ U w) :
    IsOpen (box U : Set (Idele K)) := isOpen_pi h he
lemma prod_single_apply (s : Finset (Place K)) (x : ∀ v : Place K, v.Completionˣ)
    (w : Place K) :
    (∏ v ∈ s, single v (x v)) w = if w ∈ s then x w else 1 := by
  rw [prod_apply]
  split
  · rw [Finset.prod_eq_single_of_mem w ‹_› (by intro a _ h; simp [single_ne h.symm]),
      single_same]
  · apply Finset.prod_eq_one
    exact fun a ha => single_ne (by rintro rfl; contradiction) _
lemma hasProd_single (x : Idele K) : HasProd (fun w => single w (x w)) x := by
  change Tendsto _ atTop (𝓝 x)
  refine tendsto_iff.mpr ⟨fun w => ?_, _, x.2, ?_⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({w} : Finset (Place K))] with s hs
    rw [prod_single_apply, if_pos (hs (by simp))]
  · exact .of_forall fun s w hw => by rw [prod_single_apply]; split; exact hw; simp
lemma mem_of_single (hH : IsClosed (H : Set (Idele K)))
    (hx : ∀ w, single w (x w) ∈ H) : x ∈ H :=
  hH.mem_of_tendsto (hasProd_single x) (.of_forall fun _ => H.prod_mem (fun w _ => hx w))
lemma box_le (hH : IsClosed (H : Set (Idele K)))
    (hx : ∀ w, U w ≤ H.comap (single w)) : box U ≤ H :=
  fun _ hy => mem_of_single hH (fun w => hx w (hy w))
lemma hom_ext {G : Type*} [CommMonoid G] [TopologicalSpace G] [T2Space G]
    {f g : Idele K →* G} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ w y, f (single w y) = g (single w y)) : f = g := by
  apply MonoidHom.ext
  intro x
  refine ((hasProd_single x).map f hf).unique ?_
  simpa only [Function.comp_def, h] using (hasProd_single x).map g hg
lemma eventually_single_le (hH : IsOpen (H : Set (Idele K))) :
    ∀ᶠ w in cofinite, w.subgroup ≤ H.comap (single w) := by
  obtain ⟨V, hV, he, hVH⟩ := exists_pi (hH.mem_nhds H.one_mem)
  filter_upwards [he] with w hw y hy
  apply hVH
  intro v
  rcases eq_or_ne v w with rfl | hne
  · rw [single_same, hw]
    exact hy
  rw [single_ne hne]
  exact mem_of_mem_nhds (hV v)
lemma isOpen_iff_single : IsOpen (H : Set (Idele K)) ↔
    IsClosed (H : Set (Idele K)) ∧
    (∀ w, IsOpen (H.comap (single w) : Set w.Completionˣ)) ∧
    (∀ᶠ w in cofinite, w.subgroup ≤ H.comap (single w)) := by
  constructor
  · exact fun h => ⟨H.isClosed_of_isOpen h,
      fun w => h.preimage (continuous_single w), eventually_single_le h⟩
  · rintro ⟨hc, ho, he⟩
    exact H.isOpen_of_mem_nhds (mem_of_superset
      ((isOpen_box ho he).mem_nhds (box _).one_mem)
      (box_le hc (fun _ => le_rfl)))
variable {S : Set (Place K)}
public def block (S : Set (Place K)) : Idele K →* ((v : S) → v.val.Completionˣ) where
  toFun y w := y w
  map_one' := rfl
  map_mul' _ _ := rfl
@[simp] lemma block_apply (y : Idele K) (w : S) : block S y w = y w := rfl
lemma continuous_block (S : Set (Place K)) : Continuous (block S) :=
  continuous_pi fun w => continuous_eval w.val
lemma denseRange_diag (hS : S.Finite) : DenseRange ((block S).comp diag) := by
  have := hS.fintype
  intro y
  rw [mem_closure_iff]
  intro s hs hy
  rcases isEmpty_or_nonempty S with h | ⟨⟨w⟩⟩
  · exact ⟨y, hy, 1, Subsingleton.elim _ _⟩
  let f (z : (w : S) → w.val.Completionˣ) (w : S) := (z w : w.val.Completion)
  have hf : IsOpenMap f := IsOpenMap.piMap (f := fun v : S => @Units.val v.val.Completion _)
    (fun _ => Units.isOpenEmbedding_val.isOpenMap) (by simp)
  obtain ⟨a, z, hz, he⟩ := (Place.denseRange_algebraMap_pi (v := fun v : S => v.val)
    Subtype.val_injective).exists_mem_open (hf s hs) ⟨f y, y, hy, rfl⟩
  have ha : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at he
    exact (z w).ne_zero (congrFun he w)
  exact ⟨z, hz, Units.mk0 a ha, funext fun v => Units.ext (congrFun he.symm v)⟩
public def packs (S : Set (Place K)) (hS : S.Finite) :
    ((v : S) → v.val.Completionˣ) →* Idele K where
  toFun y := ⟨fun w => if hw : w ∈ S then y ⟨w, hw⟩ else 1, by
    filter_upwards [show Sᶜ ∈ cofinite by simpa] with w hw
    simp [show w ∉ S from hw]⟩
  map_one' := ext fun w => by change (if _ : w ∈ S then (1 : w.Completionˣ) else 1) = 1; split <;> rfl
  map_mul' y z := ext fun w => by
    change (if h : w ∈ S then y ⟨w, h⟩ * z ⟨w, h⟩ else (1 : w.Completionˣ)) =
      (if h : w ∈ S then y ⟨w, h⟩ else (1 : w.Completionˣ)) *
        (if h : w ∈ S then z ⟨w, h⟩ else (1 : w.Completionˣ))
    split
    · rfl
    · simp
section
variable (hS : S.Finite) (y : (v : S) → v.val.Completionˣ)
lemma packs_of_mem (hv : v ∈ S) : packs S hS y v = y ⟨v, hv⟩ := dif_pos hv
lemma packs_of_notMem (hv : v ∉ S) : packs S hS y v = 1 := dif_neg hv
@[simp] lemma block_packs : block S (packs S hS y) = y := funext fun w => packs_of_mem hS y w.property
lemma block_surjective (hS : S.Finite) : Function.Surjective (block S) :=
  fun z => ⟨_, block_packs hS z⟩
lemma continuous_packs : Continuous (packs S hS) := by
  apply continuous_of_eventually
  · intro w
    by_cases hw : w ∈ S
    · simp only [packs_of_mem _ _ hw]; exact continuous_apply _
    · simp only [packs_of_notMem _ _ hw]; exact continuous_const
  · filter_upwards [show Sᶜ ∈ cofinite by simpa] with w hw z
    rw [packs_of_notMem _ _ hw]; exact w.subgroup.one_mem
include hS in
lemma isOpenMap_block : IsOpenMap (block S) := by
  rw [IsTopologicalGroup.isOpenMap_iff_nhds_one, Filter.le_map_iff]
  intro U hU
  have : (packs S hS) ⁻¹' U ∈ 𝓝 1 :=
    (continuous_packs hS).tendsto 1 (by simpa)
  exact mem_of_superset this (fun z hz => ⟨_, hz, block_packs hS z⟩)
end
lemma ker_block_le (hH : IsClosed (H : Set (Idele K)))
    (hs : ∀ w ∉ S, (single w).range ≤ H) : (block S).ker ≤ H := by
  intro y hy
  refine mem_of_single hH (fun w => ?_)
  by_cases hw : w ∈ S
  · have : y w = 1 := congrFun (show block S y = 1 from hy) ⟨w, hw⟩
    rw [this, map_one]
    exact H.one_mem
  exact hs w hw ⟨_, rfl⟩
lemma eq_top (hH : IsClosed (H : Set (Idele K))) (hd : diag.range ≤ H)
    (hs : ∀ᶠ w in cofinite, (single w).range ≤ H) : H = ⊤ := by
  let S : Set (Place K) := {w | ¬(single w).range ≤ H}
  have hS : S.Finite := hs
  have he : (H.map (block S)).comap (block S) = H :=
    Subgroup.comap_map_eq_self (ker_block_le hH (fun _ hw => not_not.mp hw))
  have hc : IsClosed (H.map (block S) : Set ((v : S) → v.val.Completionˣ)) := by
    apply ((isOpenMap_block hS).isQuotientMap (continuous_block S)
      (block_surjective hS)).isClosed_preimage.mp
    change IsClosed ((H.map (block S)).comap (block S) : Set (Idele K))
    rwa [he]
  rw [← he]
  apply top_unique
  intro y _
  apply closure_minimal _ hc (denseRange_diag hS (block S y))
  rintro _ ⟨a, rfl⟩
  exact ⟨diag a, hd ⟨a, rfl⟩, rfl⟩
lemma mem_subgroup_ord {v : FinPlace K} {y : (Place.fin v).Completionˣ} :
    v.ord y = 0 ↔ y ∈ (Place.fin v).subgroup := by
  simp [FinPlace.ord_eq_iff]
lemma single_range_le_of_ord {v : FinPlace K} {y : (Place.fin v).Completionˣ}
    (huge : (Place.fin v).subgroup ≤ H.comap (single (.fin v)))
    (ho : v.ord y = 1) (hy : single (.fin v) y ∈ H) :
    (single (.fin v)).range ≤ H := by
  rintro _ ⟨z, rfl⟩
  have hy' : single (.fin v) (y ^ v.ord z) ∈ H := by
    rw [map_zpow]; exact H.zpow_mem hy _
  rw [← div_mul_cancel (single (.fin v) z) (single (.fin v) (y ^ v.ord z))]
  refine H.mul_mem ?_ hy'
  rw [← map_div]
  apply huge
  rw [← mem_subgroup_ord]
  change v.ordHom (z / y ^ v.ord z) = 1
  rw [map_div, div_eq_one, map_zpow, show v.ordHom y = Multiplicative.ofAdd 1 from ho]
  apply Multiplicative.toAdd.injective
  simp
  rfl
lemma eq_top_of_uniformizers (hH : IsOpen (H : Set (Idele K))) (hd : diag.range ≤ H)
    (hs : ∀ᶠ w : FinPlace K in cofinite,
      ∃ y, w.ord y = 1 ∧ single (.fin w) y ∈ H) : H = ⊤ := by
  apply eq_top (H.isClosed_of_isOpen hH) hd
  rw [Place.eventually_iff_fin]
  filter_upwards [hs, Place.eventually_iff_fin.mp (eventually_single_le hH)]
    with w ⟨y, ho, hy⟩ huge
  exact single_range_le_of_ord huge ho hy
public def level (S : Set (Place K)) : Subgroup (Idele K) :=
  box fun w => if w ∈ S then ⊤ else w.subgroup
lemma mem_level : x ∈ level S ↔ ∀ v ∉ S, x v ∈ v.subgroup := by
  rw [level, mem_box]
  exact forall_congr' fun v => by split <;> simp [*]
lemma level_mono : Monotone (level (K := K)) :=
  fun _ _ h _ hx => mem_level.mpr fun v hv => (mem_level.mp hx) _ (mt (@h v) hv)
lemma isOpen_level (S : Set (Place K)) : IsOpen (level S : Set (Idele K)) := by
  apply isOpen_box
  · intro w
    split
    · exact isOpen_univ
    · exact w.isOpen_subgroup
  · exact .of_forall fun w => by split <;> simp
lemma single_mem_level (y : v.Completionˣ) :
    single v y ∈ level S ↔ (v ∉ S → y ∈ v.subgroup) := by
  rw [level, single_mem_box]
  split <;> simp [*]
lemma packs_mem_level (hS : S.Finite) (y : (v : S) → v.val.Completionˣ) :
    packs S hS y ∈ level S :=
  mem_level.mpr fun w hw => by rw [packs_of_notMem _ _ hw]; simp
public def tail (S : Set (Place K)) : Subgroup (Idele K) :=
  level S ⊓ (block S).ker
lemma mem_tail : x ∈ tail S ↔ x ∈ level S ∧ block S x = 1 := Iff.rfl
lemma mem_tail_iff : x ∈ tail S ↔ (∀ w, x w ∈ w.subgroup) ∧ ∀ w ∈ S, x w = 1 := by
  rw [mem_tail, mem_level, funext_iff]
  simp only [Subtype.forall, block_apply, Pi.one_apply]
  refine ⟨fun ⟨h, hh⟩ => ⟨fun w => ?_, hh⟩,
    fun ⟨h, hh⟩ => ⟨fun w _ => h w, hh⟩⟩
  by_cases hw : w ∈ S
  · rw [hh w hw]; simp
  exact h w hw
lemma tail_eq_box (S : Set (Place K)) :
    tail S = box (fun w => if w ∈ S then ⊥ else w.subgroup) := by
  apply Subgroup.ext
  intro x
  rw [mem_tail_iff, mem_box, ← forall_and]
  exact forall_congr' fun w => by
    by_cases hw : w ∈ S
    · simp [hw]
      intro h; simp [h]
    simp [hw]
lemma tail_anti : Antitone (tail (K := K)) := by
  intro s t h x hx
  rw [mem_tail_iff] at hx ⊢
  exact ⟨hx.1, fun w hw => hx.2 w (h hw)⟩
lemma tail_le_level (S T : Set (Place K)) : tail S ≤ level T :=
  fun _ hx => mem_level.mpr fun w _ => (mem_tail_iff.mp hx).1 w
lemma div_packs_block_mem_tail (hS : S.Finite) (hx : x ∈ level S) :
    x / packs S hS (block S x) ∈ tail S :=
  mem_tail.mpr ⟨(level S).div_mem hx (packs_mem_level _ _), by simp⟩
lemma isCompact_tail (hs : ∀ v : Place K, v.IsInf → v ∈ S) :
    IsCompact (tail S : Set (Idele K)) := by
  rw [tail_eq_box]
  apply isCompact_pi
  · intro w
    dsimp only
    split
    · exact isCompact_singleton
    · exact w.isCompact_subgroup (mt (hs w) ‹_›)
  · refine .of_forall fun w => ?_
    exact show (if w ∈ S then ⊥ else w.subgroup) ≤ w.subgroup from by split <;> simp
lemma tail_le_iff (hH : IsClosed (H : Set (Idele K))) :
    tail S ≤ H ↔ ∀ w ∉ S, w.subgroup ≤ H.comap (single w) := by
  rw [tail_eq_box]
  constructor
  · intro h w hw y hy
    apply h
    rw [single_mem_box, if_neg hw]; exact hy
  · intro h
    exact box_le hH (fun w => by split; exact bot_le; exact h w ‹_›)
lemma exists_places (hS : S.Finite) :
    ∃ s : Set Nat.Primes, s.Finite ∧ S ⊆ places K s :=
  ⟨_, (hS.image Place.base).preimage (Option.some_injective _).injOn, by
    rintro (_|v) hv
    · exact inf_mem_places _
    exact ⟨_, hv, rfl⟩⟩
lemma exists_tail_le (hH : IsOpen (H : Set (Idele K))) :
    ∃ s : Set Nat.Primes, s.Finite ∧ tail (places K s) ≤ H := by
  have h : {w | ¬w.subgroup ≤ H.comap (single w)}.Finite := eventually_single_le hH
  obtain ⟨s, hs, h⟩ := exists_places h
  exact ⟨s, hs, (tail_le_iff (H.isClosed_of_isOpen hH)).mpr fun _ hw => of_not_not (fun hx => hw (h hx))⟩
variable (K) in
public abbrev restricted (s : Set Nat.Primes) : Subgroup (Idele K) :=
  level (places K s)
lemma restricted_mono : Monotone (restricted K) :=
  level_mono.comp places_mono
lemma exists_restricted (x : Idele K) :
    ∃ s : Set Nat.Primes, s.Finite ∧ x ∈ restricted K s := by
  have h : {w | x w ∉ w.subgroup}.Finite := x.2
  obtain ⟨s, hs, h⟩ := exists_places h
  exact ⟨s, hs, mem_level.mpr fun w hw => of_not_not (fun hx => hw (h hx))⟩
@[simp] lemma diag_mem_restricted (s : Set Nat.Primes) (a : Kˣ) :
    diag a ∈ restricted K s ↔ a ∈ SUnits K s := by
  rw [mem_level, mem_SUnits]
  constructor
  · exact fun h v hv => by simpa using h (.fin v) hv
  · rintro h (_ | v) hv
    · exact (hv (inf_mem_places _)).elim
    · simpa using h v hv
variable (K) in
public def Clears (s : Set Nat.Primes) : Prop :=
  restricted K s ⊔ diag.range = ⊤
lemma Clears.mono {s t : Set Nat.Primes} (h : Clears K s) (hle : s ⊆ t) :
    Clears K t := by
  unfold Clears at *
  apply top_unique
  exact h.ge.trans (sup_le_sup (restricted_mono hle) le_rfl)
public def clearsPow (S : Set (Place K)) (m : ℕ) : Prop :=
  ∀ x : Idele K, x ^ m ∈ level S ⊔ diag.range
lemma Clears.clearsPow {s : Set Nat.Primes} (h : Clears K s) :
    Idele.clearsPow (places K s) 1 := fun _ => h.symm ▸ Subgroup.mem_top _
section Extend
variable {m : ℕ} (h : clearsPow S m) {G : Type*} [CommGroup G] (f : level S →* G)
    (hf : ∀ a (ha : diag a ∈ level S), f ⟨diag a, ha⟩ = 1)
public def represents (S : Set (Place K)) (m : ℕ) (x : Idele K) (y : level S) : Prop :=
  x ^ m / (y : Idele K) ∈ diag.range
lemma clearsPow.represents (h : clearsPow S m) (x : Idele K) :
    ∃ y, represents S m x y := by
  obtain ⟨y, hy, z, hz, e⟩ := Subgroup.mem_sup.mp (h x)
  refine ⟨⟨y, hy⟩, ?_⟩
  change x ^ m / y ∈ diag.range
  rwa [← e, mul_div_cancel_left]
public def extendFun (h : clearsPow S m) (f : level S →* G) (x : Idele K) : G :=
  f (h.represents x).choose
include hf
lemma extendFun_eq {x : Idele K} {y : level S} (hy : represents S m x y) :
    extendFun h f x = f y := by
  let z := (h.represents x).choose
  change f z = f y
  have hz : represents S m x z := (h.represents x).choose_spec
  have hh : (z : Idele K) / y ∈ diag.range := by
    have he := diag.range.div_mem hy hz
    rwa [div_div_div_cancel_left] at he
  obtain ⟨a, ha⟩ := hh
  have ha' : diag a ∈ level S := ha ▸ (level S).div_mem z.2 y.2
  rw [← div_eq_one, ← map_div, show z / y = ⟨diag a, ha'⟩ from Subtype.ext ha.symm, hf]
public def extend (h : clearsPow S m) (f : level S →* G)
    (hf : ∀ a (ha : diag a ∈ level S), f ⟨diag a, ha⟩ = 1) :
    Idele K →* G where
  toFun := extendFun h f
  map_one' := by
    have : represents S m 1 1 := by simp [represents]
    rw [extendFun_eq h f hf this, map_one]
  map_mul' x y := by
    obtain ⟨u, hu⟩ := h.represents x
    obtain ⟨v, hv⟩ := h.represents y
    rw [extendFun_eq h f hf hu, extendFun_eq h f hf hv, ← map_mul]
    apply extendFun_eq h f hf
    rw [represents, mul_pow, Subgroup.coe_mul, mul_div_mul_comm]
    exact diag.range.mul_mem hu hv
@[simp] lemma extend_apply (y : level S) : extend h f hf y = f y ^ m := by
  rw [← map_pow]
  exact extendFun_eq h f hf (by simp [represents])
@[simp] lemma extend_diag (a : Kˣ) : extend h f hf (diag a) = 1 := by
  rw [← map_one f]
  exact extendFun_eq h f hf (by
    simp only [represents, Subgroup.coe_one, div_one, ← map_pow]
    exact ⟨_, rfl⟩)
lemma continuous_extend [TopologicalSpace G] [IsTopologicalGroup G] (hc : Continuous f) :
    Continuous (extend h f hf) := by
  apply continuous_of_continuousAt_one
  refine ContinuousWithinAt.continuousAt ?_ ((isOpen_level S).mem_nhds (level S).one_mem)
  rw [continuousWithinAt_iff_continuousAt_domRestrict _ (level S).one_mem]
  exact ((hc.pow m).congr (fun y => (extend_apply h f hf y).symm)).continuousAt
lemma isOpen_ker_extend (hc : IsOpen (f.ker : Set (level S))) :
    IsOpen ((extend h f hf).ker : Set (Idele K)) := by
  have ho := ((isOpen_level S).isOpenMap_subtype_val _ hc)
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  refine mem_of_superset (ho.mem_nhds ⟨1, f.ker.one_mem, rfl⟩) ?_
  rintro _ ⟨x, hx, rfl⟩
  change extend h f hf x = 1
  rw [extend_apply, show f x = 1 from hx, one_pow]
end Extend
variable {s : Set Nat.Primes}
lemma Clears.factor (h : Clears K s) (x : Idele K) :
    ∃ y ∈ restricted K s, ∃ a, x = y * diag a := by
  obtain ⟨y, hy, _, ⟨a, rfl⟩, e⟩ := Subgroup.mem_sup.mp
    (show x ∈ restricted K s ⊔ diag.range from h.symm ▸ Subgroup.mem_top _)
  exact ⟨y, hy, a, e.symm⟩
lemma Clears.packs_surjective (h : Clears K s) (hs : s.Finite)
    (ht : tail (places K s) ≤ H) (hd : diag.range ≤ H) :
    Function.Surjective
      ((QuotientGroup.mk' H).comp (packs (places K s) (places_finite hs))) := by
  intro q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H q
  obtain ⟨y, hy, a, rfl⟩ := h.factor x
  use block (places K s) y
  rw [MonoidHom.comp_apply]
  symm
  apply QuotientGroup.eq_iff_div_mem.mpr
  rw [mul_comm y, mul_div_assoc]
  exact H.mul_mem (hd ⟨a, rfl⟩) (ht (div_packs_block_mem_tail _ hy))
lemma Clears.index_comap_packs (h : Clears K s) (hs : s.Finite)
    (ht : tail (places K s) ≤ H) (hd : diag.range ≤ H) :
    (H.comap (packs (places K s) (places_finite hs))).index = H.index := by
  let f := (QuotientGroup.mk' H).comp (packs (places K s) (places_finite hs))
  have : f.ker = H.comap (packs (places K s) (places_finite hs)) :=
    Subgroup.ext fun _ => QuotientGroup.eq_one_iff _
  rw [← this, Subgroup.index_ker, f.range_eq_top.mpr (h.packs_surjective hs ht hd)]
  simp [Subgroup.index]
lemma packs_block_mem (hS : S.Finite) (ht : tail S ≤ H) (hx : x ∈ level S) :
    packs S hS (block S x) ∈ H ↔ x ∈ H := by
  rw [← H.mul_mem_cancel_left (ht (div_packs_block_mem_tail hS hx)),
    div_mul_cancel]
lemma comap_packs_ray (hs : s.Finite)
    (h₁ : tail (places K s) ≤ H) (h₂ : H ≤ restricted K s) :
    (H ⊔ diag.range).comap (packs (places K s) (places_finite hs)) =
      H.comap (packs (places K s) (places_finite hs)) ⊔
        (SUnits K s).map ((block (places K s)).comp diag) := by
  let T := places K s
  have ht := places_finite (K := K) hs
  apply le_antisymm
  · intro y hy
    change packs T ht y ∈ H ⊔ diag.range at hy
    obtain ⟨x, hx, _, ⟨a, rfl⟩, e⟩ := Subgroup.mem_sup.mp hy
    have ha : a ∈ SUnits K s :=
      (diag_mem_restricted ..).mp (((restricted K s).mul_mem_cancel_left (h₂ hx)).mp
        (e.symm ▸ packs_mem_level ht y))
    refine Subgroup.mem_sup.mpr ⟨block T x, (packs_block_mem ht h₁ (h₂ hx)).mpr hx,
      block T (diag a), ⟨a, ha, rfl⟩, ?_⟩
    rw [← map_mul, e, block_packs]
  · refine sup_le (Subgroup.comap_mono le_sup_left) ?_
    rintro _ ⟨a, ha, rfl⟩
    exact (packs_block_mem ht (h₁.trans le_sup_left)
      ((diag_mem_restricted ..).mpr ha)).mpr (Subgroup.mem_sup_right ⟨a, rfl⟩)
lemma Clears.ray_index (h : Clears K s) (hs : s.Finite)
    (h₁ : tail (places K s) ≤ H) (h₂ : H ≤ restricted K s) :
    (H ⊔ diag.range).index =
      (H.comap (packs (places K s) (places_finite hs)) ⊔
        (SUnits K s).map ((block (places K s)).comp diag)).index := by
  rw [← comap_packs_ray hs h₁ h₂]
  exact (h.index_comap_packs hs (h₁.trans le_sup_left) le_sup_right).symm
end Idele
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Adele.Norm ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Filter Topology NumberField
open scoped RestrictedProduct Classical
variable {K : Type*} [Field K] [NumberField K]
variable {L M : Type*} [Field L] [NumberField L] [Field M] [NumberField M]
variable {v : Place K} {w : Place L}
namespace Place
variable {i : K →+* L}
lemma mapUnits_mem (h : w.comap i = v) (x : v.Completionˣ) :
    mapUnits h x ∈ w.subgroup ↔ x ∈ v.subgroup := by
  subst v
  rw [mem_subgroup, mem_subgroup, isInf_comap, norm_mapUnits]
lemma normMap_mem (h : w.comap i = v) (y : w.Completionˣ) :
    normMap h y ∈ v.subgroup ↔ y ∈ w.subgroup := by
  subst v
  rw [mem_subgroup, mem_subgroup, isInf_comap, norm_normMap,
    pow_eq_one_iff_of_nonneg (norm_nonneg _) (relDeg_pos _ _).ne']
end Place
namespace Idele
variable (i : K →+* L)
public def map : Idele K →* Idele L :=
  RestrictedProduct.mapAlongMonoidHom (fun v : Place K => v.Completionˣ)
    (fun w : Place L => w.Completionˣ) (Place.comap i) (Place.tendsto_comap i)
    (fun _ => Place.mapUnits rfl)
    (.of_forall fun _ _ => (Place.mapUnits_mem rfl _).mpr)
lemma map_apply (x : Idele K) (w : Place L) :
    map i x w = Place.mapUnits (i := i) rfl (x (w.comap i)) := rfl
variable {i} in
lemma map_apply_of (h : w.comap i = v) (x : Idele K) :
    map i x w = Place.mapUnits h (x v) := by subst v; rfl
lemma map_injective : Function.Injective (map i) := by
  intro x y he
  apply ext
  intro v
  let z := Classical.ofNonempty (α := Place.Above i v)
  apply Place.mapUnits_injective z.property
  rw [← map_apply_of, ← map_apply_of, he]
lemma continuous_map : Continuous (map i) :=
  RestrictedProduct.mapAlong_continuous
    (fun v : Place K => v.Completionˣ) (fun w : Place L => w.Completionˣ)
    (A₁ := fun v : Place K => v.subgroup) (A₂ := fun w : Place L => w.subgroup)
    (Place.comap i) (Place.tendsto_comap i)
    (fun _ => Place.mapUnits rfl)
    (.of_forall fun _ _ => (Place.mapUnits_mem rfl _).mpr)
    (fun _ => Place.continuous_mapUnits rfl)
@[simp] lemma map_diag (a : Kˣ) :
    map i (diag a) = diag (Units.map i.toMonoidHom a) :=
  ext fun w => Place.mapUnits_algebraUnits (i := i) (w := w) rfl a
@[simp] lemma map_id : map (RingHom.id K) = MonoidHom.id _ := by
  apply MonoidHom.ext
  intro x
  apply ext
  intro v
  rw [map_apply_of v.comap_id, Place.mapUnits_id]
  rfl
lemma map_comp (j : L →+* M) : map (j.comp i) = (map j).comp (map i) := by
  apply MonoidHom.ext
  intro x
  apply ext
  intro u
  rw [map_apply_of (Place.comap_comp ..), MonoidHom.comp_apply, map_apply, map_apply]
  exact Place.mapUnits_comp rfl rfl _
lemma map_single (v : Place K) (a : v.Completionˣ) :
    map i (single v a) = ∏ z : Place.Above i v, single z.val (Place.mapUnits z.property a) := by
  apply ext
  intro w
  rw [prod_apply]
  by_cases hw : w.comap i = v
  · rw [map_apply_of hw, single_same,
      Finset.prod_eq_single_of_mem (⟨w, hw⟩ : Place.Above i v) (Finset.mem_univ _)]
    · exact (single_same w _).symm
    intro z _ hne
    exact single_ne (fun e => hne (Subtype.ext e.symm)) _
  · rw [map_apply, single_ne hw, map_one]
    refine (Finset.prod_eq_one (fun z _ => single_ne ?_ _)).symm
    rintro rfl
    exact hw z.property
public def normMap : Idele L →* Idele K where
  toFun y := ⟨fun v => ∏ z : Place.Above i v, Place.normMap z.property (y z.val),
    (Place.eventually_above i y.2).mono fun v hv =>
      v.subgroup.prod_mem (fun z _ => (Place.normMap_mem _ _).mpr (hv z))⟩
  map_one' := ext fun _ => Finset.prod_eq_one (fun _ _ => map_one _)
  map_mul' y z := ext fun v => by
    change (∏ w : Place.Above i v, Place.normMap w.property ((y * z) w.val)) = _ * _
    simp only [RestrictedProduct.mul_apply, map_mul, Finset.prod_mul_distrib]
    rfl
lemma normMap_apply (y : Idele L) (v : Place K) :
    normMap i y v = ∏ z : Place.Above i v, Place.normMap z.property (y z.val) := rfl
lemma normMap_apply_fin (y : Idele L) (v : FinPlace K) :
    normMap i y (.fin v) =
      ∏ z : FinPlace.Above i v, Place.normMap (FinPlace.over_ z.property) (y (.fin z.val)) :=
  ((FinPlace.aboveEquiv i v).prod_comp (fun w => Place.normMap w.property (y w.val))).symm
variable {i} in
lemma normMap_apply_of (h : w.comap i = v) (uniq : ∀ z, z.comap i = v → z = w) (y : Idele L) :
    normMap i y v = Place.normMap h (y w) := by
  rw [normMap_apply, Finset.prod_eq_single_of_mem (⟨w, h⟩ : Place.Above i v)
    (Finset.mem_univ _)]
  exact fun z _ hne => (hne (Subtype.ext (uniq _ z.property))).elim
variable {i} in
lemma normMap_single (h : w.comap i = v) (y : w.Completionˣ) :
    normMap i (single w y) = single v (Place.normMap h y) := by
  apply ext
  intro u
  rw [normMap_apply]
  rcases eq_or_ne u v with rfl | hne
  · rw [Finset.prod_eq_single_of_mem (⟨w, h⟩ : Place.Above i u) (Finset.mem_univ _)]
    · simp
    intro z _ hne
    rw [single_ne (fun e => hne (Subtype.ext e)), map_one]
  rw [single_ne hne]
  refine Finset.prod_eq_one fun z _ => ?_
  have : z.val ≠ w := by rintro rfl; exact hne (z.property.symm.trans h)
  rw [single_ne this, map_one]
lemma normMap_apply_mem (y : Idele L) {v : Place K}
    (hy : ∀ w : Place.Above i v, y w.val ∈ w.val.subgroup) :
    normMap i y v ∈ v.subgroup :=
  v.subgroup.prod_mem (fun w _ => (Place.normMap_mem w.property _).mpr (hy w))
lemma continuous_normMap : Continuous (normMap i) := by
  refine continuous_iff_continuousAt.mpr fun y => tendsto_iff.mpr ⟨fun v => ?_, ?_⟩
  · simp only [normMap_apply]
    exact (continuous_finsetProd _ (fun w _ =>
      (Place.continuous_normMap _).comp (continuous_eval w.val))).tendsto y
  · obtain ⟨-, S, hs, he⟩ := tendsto_iff.mp (tendsto_id (x := 𝓝 y))
    exact ⟨_, Place.eventually_above i (show ∀ᶠ w in cofinite, w ∈ S from hs),
      he.mono fun z hz _ hv => normMap_apply_mem i z (fun w => hz _ (hv w))⟩
@[simp] lemma normMap_id : normMap (RingHom.id K) = MonoidHom.id _ := by
  refine hom_ext (continuous_normMap _) continuous_id ?_
  intro v x
  rw [normMap_single v.comap_id, Place.normMap_id]; rfl
lemma normMap_comp (j : L →+* M) :
    normMap (j.comp i) = (normMap i).comp (normMap j) := by
  refine hom_ext (continuous_normMap _) ((continuous_normMap _).comp (continuous_normMap _)) ?_
  intro v x
  rw [MonoidHom.comp_apply, normMap_single (Place.comap_comp ..), normMap_single rfl,
    normMap_single rfl, ← Place.normMap_comp]
lemma normMap_equiv (e : K ≃+* L) :
    normMap e.toRingHom = map e.symm.toRingHom := by
  apply MonoidHom.ext
  intro y
  apply ext
  intro v
  let w : Place.Above e.toRingHom v := Classical.ofNonempty
  have hu (z) (hz : Place.comap e.toRingHom z = v) : z = w.val :=
    congrArg Subtype.val (Subsingleton.elim (⟨z, hz⟩ : Place.Above e.toRingHom v) w)
  rw [normMap_apply_of w.property hu, Place.normMap_equiv e,
    map_apply_of (Place.comap_symm_eq e w.property)]
lemma map_equiv (e : K ≃+* L) :
    map e.toRingHom = normMap e.symm.toRingHom :=
  (normMap_equiv e.symm).symm
lemma normMap_mapEquiv {F : Type*} [Field F] [NumberField F]
    (j : M →+* F) (e : K ≃+* M) (e' : L ≃+* F)
    (h : ∀ x, j (e x) = e' (i x)) (y : Idele L) :
    normMap j (map e'.toRingHom y) = map e.toRingHom (normMap i y) := by
  have he : e'.symm.toRingHom.comp j = i.comp e.symm.toRingHom := by
    refine RingHom.ext fun z => e'.injective ?_
    change e' (e'.symm (j z)) = e' (i (e.symm z))
    rw [← h, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  rw [map_equiv, map_equiv e, ← MonoidHom.comp_apply, ← normMap_comp, he, normMap_comp]
  rfl
lemma normMap_map (L : Type*) [Field L] [NumberField L] [Algebra K L] (x : Idele K) :
    normMap (algebraMap K L) (map (algebraMap K L) x) =
      x ^ Module.finrank K L := by
  apply ext
  intro v
  rw [normMap_apply, pow_apply, ← Place.sum_relDeg K L v, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [map_apply_of w.property, Place.normMap_mapUnits]
lemma map_mem_level (S : Set (Place K)) (x : Idele K) :
    map i x ∈ level (Place.comap i ⁻¹' S) ↔ x ∈ level S := by
  simp only [mem_level, Set.mem_preimage, map_apply, Place.mapUnits_mem]
  symm
  exact (Place.comap_surjective i).forall
lemma normMap_mem_level {S : Set (Place K)} {y : Idele L}
    (hy : y ∈ level (Place.comap i ⁻¹' S)) : normMap i y ∈ level S :=
  mem_level.mpr fun _ hv => normMap_apply_mem i y
    (fun w => mem_level.mp hy w.val (fun h => hv (w.property ▸ h)))
lemma map_mem_tail (S : Set (Place K)) (x : Idele K) :
    map i x ∈ tail (Place.comap i ⁻¹' S) ↔ x ∈ tail S := by
  simp only [mem_tail_iff, Set.mem_preimage, map_apply, Place.mapUnits_mem,
    map_eq_one_iff _ (Place.mapUnits_injective _)]
  symm
  exact and_congr (Place.comap_surjective i).forall (Place.comap_surjective i).forall
lemma normMap_mem_tail {S : Set (Place K)} {y : Idele L}
    (hy : y ∈ tail (Place.comap i ⁻¹' S)) : normMap i y ∈ tail S := by
  rw [mem_tail_iff] at hy ⊢
  refine ⟨fun v => normMap_apply_mem i y (fun w => hy.1 _), fun v hv => ?_⟩
  rw [normMap_apply]
  refine Finset.prod_eq_one fun w _ => ?_
  rw [hy.2 w.val (show _ ∈ S by rw [w.property]; exact hv), map_one]
lemma preimage_places (s : Set Nat.Primes) :
    Place.comap i ⁻¹' (places K s) = places L s :=
  Set.ext fun w => comap_mem_places i w
lemma map_mem_restricted (s : Set Nat.Primes) (x : Idele K) :
    map i x ∈ restricted L s ↔ x ∈ restricted K s := by
  rw [restricted, ← preimage_places i s, map_mem_level]
lemma normMap_mem_restricted {s : Set Nat.Primes} {y : Idele L}
    (hy : y ∈ restricted L s) : normMap i y ∈ restricted K s :=
  normMap_mem_level i (preimage_places i s ▸ hy)
section Galois
variable [Algebra K L]
public instance : MulDistribMulAction Gal(L/K) (Idele L) where
  smul g := map (g : L →+* L)
  one_smul _ := DFunLike.congr_fun map_id _
  mul_smul g h y := DFunLike.congr_fun (map_comp (h : L →+* L) (g : L →+* L)) y
  smul_mul g := map_mul (map (g : L →+* L))
  smul_one g := map_one (map (g : L →+* L))
public instance : ContinuousConstSMul Gal(L/K) (Idele L) where
  continuous_const_smul g := continuous_map (g : L →+* L)
variable (g : Gal(L/K))
omit [NumberField K] in
lemma smul_def (y : Idele L) : g • y = map (g : L →+* L) y := rfl
omit [NumberField K] in
lemma smul_apply (y : Idele L) (w : Place L) :
    (g • y) (g • w) = Place.mapUnits (Place.comap_smul_self g w) (y w) :=
  map_apply_of _ _
omit [NumberField K] in
lemma smul_diag (a : Lˣ) : g • diag a = diag (g • a) :=
  map_diag (g : L →+* L) a
omit [NumberField K] in
lemma smul_mem_restricted (s : Set Nat.Primes) (y : Idele L) :
    g • y ∈ restricted L s ↔ y ∈ restricted L s :=
  map_mem_restricted (g : L →+* L) s y
lemma smul_map (x : Idele K) :
    g • map (algebraMap K L) x = map (algebraMap K L) x := by
  have he : (g : L →+* L).comp (algebraMap K L) = algebraMap K L := RingHom.ext g.commutes
  rw [smul_def, ← MonoidHom.comp_apply, ← map_comp, he]
lemma normMap_smul (y : Idele L) :
    normMap (algebraMap K L) (g • y) = normMap (algebraMap K L) y := by
  have he : g.toRingEquiv.symm.toRingHom.comp (algebraMap K L) = algebraMap K L :=
    RingHom.ext g.symm.commutes
  change normMap _ (map g.toRingEquiv.toRingHom y) = _
  rw [map_equiv, ← MonoidHom.comp_apply, ← normMap_comp, he]
end Galois
lemma map_single_equiv (e : K ≃+* L) (h : w.comap e.toRingHom = v)
    (a : v.Completionˣ) :
    map e.toRingHom (single v a) = single w (Place.mapUnits h a) := by
  rw [map_equiv, normMap_single (Place.comap_symm_eq e h), Place.mapUnits_equiv e h]
omit [NumberField K] in
lemma smul_single [Algebra K L] (g : Gal(L/K)) (w : Place L) (a : w.Completionˣ) :
    g • single w a = single (g • w) (Place.mapUnits (Place.comap_smul_self g w) a) :=
  map_single_equiv g.toRingEquiv _ _
end Idele
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Adele.Ideal ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Filter Topology NumberField
open scoped RestrictedProduct Classical
variable {K : Type*} [Field K] [NumberField K]
namespace Idele
open FractionalIdeal
open scoped nonZeroDivisors
lemma ideal_ext {I J : (FracIdeal K)ˣ} (h : ∀ v, count K v I.val = count K v J.val) :
    I = J := by
  apply Units.ext
  exact (finprod_heightOneSpectrum_factorization' K I.ne_zero).symm.trans
    (by simp_rw [h]; exact finprod_heightOneSpectrum_factorization' K J.ne_zero)
public def idealFn (x : Idele K) : (FracIdeal K)ˣ :=
  Units.mk0 (∏ᶠ v : FinPlace K, (v.asIdeal : FracIdeal K) ^ v.ord (x (.fin v))) (by
    apply finprod_ne_zero
    intro v
    exact zpow_ne_zero _ (coeIdeal_ne_zero.mpr v.ne_bot))
lemma count_idealFn (x : Idele K) (v : FinPlace K) :
    count K v (idealFn x).val = v.ord (x (.fin v)) :=
  count_finprod K v _ ((Place.eventually_iff_fin.mp x.2).mono fun _ hv => mem_subgroup_ord.mpr hv)
public def ideal : Idele K →* (FracIdeal K)ˣ where
  toFun := idealFn
  map_one' := ideal_ext (fun _ => by rw [count_idealFn, Units.val_one, count_one]; simp)
  map_mul' x y := ideal_ext (fun _ => by
    rw [count_idealFn, Units.val_mul,
      count_mul _ _ (idealFn x).ne_zero (idealFn y).ne_zero, count_idealFn, count_idealFn]; simp)
@[simp] lemma count_ideal (x : Idele K) (v : FinPlace K) :
    count K v (ideal x).val = v.ord (x (.fin v)) :=
  count_idealFn _ _
lemma ideal_surjective : Function.Surjective (ideal (K := K)) := by
  intro I
  choose u hu using fun v : FinPlace K => v.ord_surjective (count K v I.val)
  let y (w : Place K) : w.Completionˣ :=
    match w with
    | .fin v => u v
    | .inf _ => 1
  have he : ∀ᶠ w in cofinite, y w ∈ w.subgroup :=
    Place.eventually_iff_fin.mpr ((finite_factors I.val).mono fun v hv =>
      mem_subgroup_ord.mp ((hu v).trans hv))
  exact ⟨⟨y, he⟩, ideal_ext fun v => (count_ideal _ v).trans (hu v)⟩
@[simp] lemma ideal_diag (a : Kˣ) :
    ideal (diag a) = toPrincipalIdeal (𝓞 K) K a := by
  apply ideal_ext
  intro v
  rw [count_ideal, coe_toPrincipalIdeal]
  exact FinPlace.ord_algebraUnits _ _
lemma ideal_eq_one (x : Idele K) : ideal x = 1 ↔ x ∈ level ∅ := by
  rw [mem_level]
  constructor
  · intro h w _
    cases w with
    | fin v =>
      rw [← mem_subgroup_ord, ← count_ideal, h]
      exact count_one ..
    | inf => simp
  · intro h
    refine ideal_ext (fun v => ?_)
    rw [count_ideal, Units.val_one, count_one, mem_subgroup_ord]
    exact h _ (by simp)
lemma ker_ideal : (ideal (K := K)).ker = level ∅ := Subgroup.ext ideal_eq_one
lemma ideal_single (v : FinPlace K) (a : (Place.fin v).Completionˣ) :
    ideal (single (.fin v) a) =
      mk0 K ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ ^ v.ord a := by
  apply ideal_ext
  intro w
  rw [count_ideal, Units.val_zpow_eq_zpow_val, coe_mk0, count_zpow,
    count_maximal]
  split
  · subst w; simp
  next h => rw [single_ne (mt Place.fin.inj (Ne.symm h)), FinPlace.ord_one, mul_zero]
public def classMap : Idele K →* ClassGroup (𝓞 K) :=
  (ClassGroup.mk K).comp ideal
lemma classMap_surjective : Function.Surjective (classMap (K := K)) := by
  refine ClassGroup.induction K (fun I => ?_)
  obtain ⟨x, rfl⟩ := ideal_surjective I
  exact ⟨x, rfl⟩
lemma classMap_eq_one (x : Idele K) :
    classMap x = 1 ↔ ideal x ∈ (toPrincipalIdeal (𝓞 K) K).range := by
  rw [classMap, MonoidHom.comp_apply, ClassGroup.mk_eq_one_iff,
    FractionalIdeal.isPrincipal_iff, mem_principal_ideals_iff]
  exact exists_congr fun _ => eq_comm
@[simp] lemma classMap_diag (a : Kˣ) : classMap (diag a) = 1 :=
  (classMap_eq_one _).mpr ⟨a, (ideal_diag a).symm⟩
lemma classMap_single (v : FinPlace K) (a : (Place.fin v).Completionˣ) :
    classMap (single (.fin v) a) =
      ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ ^ v.ord a := by
  rw [classMap, MonoidHom.comp_apply, ideal_single, map_zpow, ClassGroup.mk_mk0]
lemma ker_classMap : (classMap (K := K)).ker = level ∅ ⊔ diag.range := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a, ha⟩ := (classMap_eq_one x).mp hx
    have : ideal (x / diag a) = 1 := by rw [map_div, ideal_diag, ha, div_self']
    exact Subgroup.mem_sup.mpr ⟨_, (ideal_eq_one _).mp this, _, ⟨a, rfl⟩, div_mul_cancel ..⟩
  · refine sup_le (fun x hx => ?_) ?_
    · change classMap x = 1
      rw [classMap, MonoidHom.comp_apply, (ideal_eq_one x).mpr hx, map_one]
    rintro _ ⟨a, rfl⟩
    exact classMap_diag a
lemma ker_classMap_le (S : Set (Place K)) :
    classMap.ker ≤ level S ⊔ diag.range := by
  rw [ker_classMap]
  exact sup_le_sup (level_mono (Set.empty_subset _)) le_rfl
lemma clearsPow_classNumber (S : Set (Place K)) :
    clearsPow S (classNumber K) := by
  intro x
  apply ker_classMap_le S
  change classMap (x ^ _) = 1
  rw [map_pow]
  exact pow_card_eq_one
variable (K) in
lemma exists_clears : ∃ s, s.Finite ∧ Clears K s := by
  choose x hx using (classMap_surjective (K := K))
  choose s hs hu using fun c => exists_restricted (x c)
  refine ⟨⋃ c, s c, Set.finite_iUnion hs, top_unique ?_⟩
  intro y _
  have he : y / x (classMap y) ∈ classMap.ker := by
    change classMap _ = 1
    rw [map_div, hx, div_self']
  rw [← div_mul_cancel y (x (classMap y))]
  exact mul_mem (ker_classMap_le _ he)
    (Subgroup.mem_sup_left (restricted_mono (Set.subset_iUnion _ _) (hu (classMap y))))
lemma eventually_clears :
    ∀ᶠ s : Finset Nat.Primes in atTop, Clears K s := by
  obtain ⟨s, hs, hc⟩ := exists_clears K
  filter_upwards [eventually_ge_atTop hs.toFinset] with t ht
  exact hc.mono (fun _ h => ht (hs.mem_toFinset.mpr h))
public def unitBall (K : Type*) [Field K] [NumberField K] : Set (Idele K) :=
  pi fun v => {y | ‖(y : v.Completion)‖ = 1}
variable (K) in
lemma isCompact_unitBall : IsCompact (unitBall K) := by
  apply isCompact_pi
  · intro v
    rw [Units.isOpenEmbedding_val.isEmbedding.isCompact_iff]
    have : Units.val '' {y : v.Completionˣ | ‖(y : v.Completion)‖ = 1}
        = Metric.sphere 0 1 := by
      ext a
      rw [Metric.mem_sphere, dist_zero_right]
      exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy,
        fun h => ⟨Units.mk0 a (norm_pos_iff.mp (by rw [h]; norm_num)), h, rfl⟩⟩
    rw [this]
    exact isCompact_sphere ..
  · exact .of_forall fun v y h => (v.mem_subgroup y).mpr fun _ => h
private def radial (x : Idele K) (t : ℝ) (v : Place K) : v.Completionˣ :=
  match v with
  | .inf w =>
    let u := Place.inf w
    Units.map (algebraMap ℝ u.Completion).toMonoidHom
      (Units.mk0 _ (Real.exp_ne_zero (t * Real.log ‖(x u : u.Completion)‖)))
  | .fin _ => 1
lemma exists_unitBall {x : Idele K} (hx : x ∈ level ∅) :
    ∃ y ∈ unitBall K, ∀ H : Subgroup (Idele K), IsOpen (H : Set (Idele K)) →
      x / y ∈ H := by
  have hm t v : radial x t v ∈ v.subgroup := by cases v <;> simp [radial]
  let f (t : ℝ) : Idele K := ⟨radial x t, .of_forall (hm t)⟩
  have hc : Continuous f := by
    refine continuous_of_eventually ?_ (.of_forall fun v t => hm t v)
    intro v
    change Continuous fun t => radial x t v
    cases v with
    | fin => exact continuous_const
    | inf w =>
      rw [Units.isOpenEmbedding_val.isEmbedding.isInducing.continuous_iff]
      simp only [Function.comp_def, radial, Units.coe_map, Units.val_mk0,
        RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
      fun_prop
  have h0 : f 0 = 1 := by
    apply ext; intro v
    change radial x 0 v = 1
    cases v with
    | fin => rfl
    | inf => ext; simp [radial]
  refine ⟨x / f 1, fun v => ?_, fun H hH => ?_⟩
  · change ‖(x v / radial x 1 v : v.Completionˣ).val‖ = 1
    cases v with
    | fin w =>
      simpa [radial] using (mem_level.mp hx (.fin w) (by simp))
    | inf w =>
      have hp := norm_pos_iff.mpr (x (.inf w)).ne_zero
      simp [radial, norm_algebraMap', Real.exp_log hp, hp.ne']
  · rw [div_div_cancel]
    have he : f ⁻¹' (H : Set (Idele K)) = Set.univ :=
      (IsClopen.preimage ⟨H.isClosed_of_isOpen hH, hH⟩ hc).eq_univ
        ⟨0, by simp [h0]⟩
    exact Set.eq_univ_iff_forall.mp he 1
open scoped Pointwise in
variable (K) in
lemma compact_reps :
    ∃ s, IsCompact s ∧ ∀ x : Idele K, ∃ y ∈ s, ∀ H : Subgroup (Idele K),
      IsOpen (H : Set (Idele K)) → diag.range ≤ H → x / y ∈ H := by
  choose g hg using (classMap_surjective (K := K))
  refine ⟨Set.range g * unitBall K, (Set.finite_range _).isCompact.mul (isCompact_unitBall K),
    fun x => ?_⟩
  have : x / g (classMap x) ∈ classMap.ker := by
    change classMap _ = 1
    rw [map_div, hg, div_self']
  rw [ker_classMap] at this
  obtain ⟨u, hu, a, ha, e⟩ := Subgroup.mem_sup.mp this
  obtain ⟨y, hy, h⟩ := exists_unitBall hu
  exact ⟨_, Set.mul_mem_mul (Set.mem_range_self (classMap x)) hy, fun H hH hd => by
    rw [← div_div, ← e, mul_div_right_comm]
    exact H.mul_mem (h H hH) (hd ha)⟩
lemma finiteIndex {H : Subgroup (Idele K)} (hH : IsOpen (H : Set (Idele K)))
    (hd : diag.range ≤ H) : H.FiniteIndex := by
  have : DiscreteTopology (Idele K ⧸ H) := QuotientGroup.discreteTopology_iff.mpr hH
  obtain ⟨s, hc, hs⟩ := compact_reps K
  have : CompactSpace (Idele K ⧸ H) := by
    have he : QuotientGroup.mk '' s = (Set.univ : Set (Idele K ⧸ H)) := by
      refine Set.eq_univ_of_forall fun q => ?_
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H q
      obtain ⟨y, hy, hy'⟩ := hs x
      exact ⟨y, hy, (QuotientGroup.eq_iff_div_mem.mpr (hy' H hH hd)).symm⟩
    exact ⟨he ▸ hc.image QuotientGroup.continuous_mk⟩
  have : Finite (Idele K ⧸ H) := finite_of_compact_of_discrete
  exact ⟨Nat.card_pos.ne'⟩
end Idele
namespace Adele
variable (K) in
public abbrev principal := (algebraMap K (Adele K)).range.toAddSubgroup
lemma trivial_of_small (a : K) (ha : ∀ v : Place K, v.abv a ≤ 1)
    (ha' : ∃ v : Place K, v.abv a < 1) : a = 0 := by
  by_contra hne
  obtain ⟨w, hw⟩ := ha'
  let f (v : Place K) := v.weight * Real.log (v.abv a)
  have hn v : f v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos v.weight_pos.le
    (Real.log_nonpos (v.abv.nonneg _) (ha v))
  have hw' : f w < 0 := mul_neg_of_pos_of_neg w.weight_pos (Real.log_neg (w.abv.pos hne) hw)
  have hf : (Function.support f).Finite :=
    (Place.hasFiniteSupport_log a).subset (fun v hv h => hv (by simp [f, h]))
  have : ∑ᶠ v, f v < 0 := by
    rw [finsum_eq_sum_of_support_subset _ (s := hf.toFinset) (by simp)]
    exact Finset.sum_neg' (fun v _ => hn v) ⟨w, hf.mem_toFinset.mpr hw'.ne, hw'⟩
  exact this.ne (Place.product_formula a)
public instance : DiscreteTopology (principal K) := by
  apply discreteTopology_of_isOpen_singleton_zero
  let U (v : Place K) := if v.IsInf then Metric.ball (0 : v.Completion) 1 else (v.subring : Set _)
  have ho : IsOpen (pi U) := by
    refine isOpen_pi (fun v => ?_) ?_
    · by_cases h : v.IsInf
      · simp [U, h]
      · simpa [U, h] using v.isOpen_subring
    · exact Place.eventually_not_isInf.mono fun v hv => by simp [U, hv]
  have he : Subtype.val ⁻¹' pi U = ({0} : Set (principal K)) := by
    apply Set.Subset.antisymm
    · rintro ⟨_, a, rfl⟩ hx
      have hv v : algebraMap K v.Completion a ∈ U v := hx v
      have : a = 0 := by
        apply trivial_of_small
        · intro v
          cases v with
          | fin w => simpa [U] using hv (.fin w)
          | inf w => exact le_of_lt (by simpa [U] using hv (.inf w))
        · let w : InfinitePlace K := Classical.ofNonempty
          exact ⟨.inf w, by simpa [U] using hv (.inf w)⟩
      exact Set.mem_singleton_iff.mpr (Subtype.ext (by simp [this]))
    · rw [Set.singleton_subset_iff]
      intro v
      change 0 ∈ U v
      cases v <;> simp [U]
  exact he ▸ ho.preimage continuous_subtype_val
end Adele
namespace Idele
public instance : DiscreteTopology (diag (K := K)).range := by
  let f (x : (diag (K := K)).range) : Adele.principal K :=
    ⟨toAdele x, by obtain ⟨_, a, rfl⟩ := x; exact ⟨_, (toAdele_diag a).symm⟩⟩
  have hc : Continuous f := (continuous_toAdele.comp continuous_subtype_val).subtype_mk _
  have hi : Function.Injective f := fun _ _ e => Subtype.ext (toAdele_injective (congrArg Subtype.val e))
  apply discreteTopology_of_isOpen_singleton_one
  rw [← Set.preimage_image_eq ({1} : Set (diag (K := K)).range) hi]
  exact (isOpen_discrete _).preimage hc
end Idele
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Local ===
section
noncomputable section
open Filter MeasureTheory Set NumberField
open scoped Classical Topology
namespace OAI.NumberTheory.Transcendence.Arith
variable {K : Type*} [Field K] [NumberField K]
namespace Thesis
public def phase : AddChar ℝ ℂ where
  toFun x := Real.fourierChar x
  map_zero_eq_one' := by simp
  map_add_eq_mul' _ _ := by rw [AddChar.map_add_eq_mul]; rfl
lemma phase_def (x : ℝ) : phase x = Complex.exp ((2 * Real.pi * x : ℝ) * (Complex.I : ℂ)) :=
  Real.fourierChar_apply x
lemma continuous_phase : Continuous phase := by
  simp_rw [show (phase : ℝ → ℂ) = _ from funext phase_def]
  fun_prop
@[simp] lemma norm_phase (x : ℝ) : ‖phase x‖ = 1 :=
  Circle.norm_coe _
lemma phase_eq_one (x : ℝ) : phase x = 1 ↔ ∃ n : ℤ, x = n := by
  rw [phase_def, Complex.exp_eq_one_iff]
  push_cast
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine exists_congr fun n => ?_
  rw [← mul_assoc _ _ Complex.I, mul_left_inj' Complex.I_ne_zero,
    mul_comm (n:ℂ), mul_right_inj' (mul_ne_zero (by norm_num) hπ)]
  exact_mod_cast Iff.rfl
@[simp] lemma phase_ne_zero (x : ℝ) : phase x ≠ 0 :=
  norm_ne_zero_iff.mp (by simp)
public def Congruent (y : K) (x : ∀ v : FinPlace K, (Place.fin v).Completion) : Prop :=
  ∀ w, ‖algebraMap K _ y - x w‖ ≤ 1
variable {y z : K} {x x' : ∀ v : FinPlace K, (Place.fin v).Completion}
lemma Congruent.add (h : Congruent y x) (h' : Congruent z x') :
    Congruent (y+z) (x+x') := fun w => by
  rw [Pi.add_apply, map_add, add_sub_add_comm]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h w) (h' w))
lemma Congruent.neg (h : Congruent y x) : Congruent (-y) (-x) := fun w => by
  rw [Pi.neg_apply, map_neg, ← neg_sub', norm_neg]
  exact h w
lemma Congruent.sub (h : Congruent y x) (h' : Congruent z x') :
    Congruent (y-z) (x-x') :=
  by rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add h'.neg
lemma Congruent.phase_eq (h : Congruent y x) (h' : Congruent z x) :
    phase (-(Algebra.trace ℚ K y:ℝ)) = phase (-(Algebra.trace ℚ K z:ℝ)) := by
  have d := h'.sub h
  rw [sub_self] at d
  have hd : IsIntegral ℤ (z-y) := (FinPlace.isIntegral_iff _).mpr fun v => by simpa [-map_sub] using d v
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (L := ℚ) hd)
  rw [← div_eq_one_iff_eq (phase_ne_zero _), ← AddChar.map_sub_eq_div, phase_eq_one]
  refine ⟨n, ?_⟩
  rw [neg_sub_neg, ← Rat.cast_sub, ← map_sub, ← hn]
  simp
lemma exists_congruent (x : ∀ v : FinPlace K, (Place.fin v).Completion)
    (h : ∀ᶠ v in cofinite, ‖x v‖ ≤ 1) :
    ∃ y, Congruent y x :=
  FinPlace.strong_approx _ h (R := fun _ => 1) (fun _ => zero_lt_one) (by simp)
variable (v : FinPlace K)
theorem exists_representative (x : (Place.fin v).Completion) :
    ∃ y : K, Congruent y (Pi.single v x) :=
  exists_congruent _
    (by filter_upwards [eventually_cofinite_ne v] with w hw; simp [hw])
public def psiFin (x : (Place.fin v).Completion) : ℂ :=
  phase (-(Algebra.trace ℚ K (exists_representative v x).choose : ℝ))
lemma psiFin_eq (x : (Place.fin v).Completion) (h : Congruent y (Pi.single v x)) :
    psiFin v x = phase (-(Algebra.trace ℚ K y : ℝ)) :=
  Congruent.phase_eq (exists_representative v x).choose_spec h
lemma psiFin_eq_one (x : (Place.fin v).Completion) (h : ‖x‖ ≤ 1) :
    psiFin v x = 1 := by
  rw [psiFin_eq v x (y := 0)]
  · simp
  intro w
  by_cases hw : w = v
  · subst w; simpa
  simp [hw]
lemma psiFin_add (x x' : (Place.fin v).Completion) :
    psiFin v (x+x') = psiFin v x * psiFin v x' := by
  obtain ⟨y, hy⟩ := exists_representative v x
  obtain ⟨z, hz⟩ := exists_representative v x'
  rw [psiFin_eq v x hy, psiFin_eq v x' hz, psiFin_eq (y := y+z)]
  · rw [map_add,Rat.cast_add,neg_add,phase.map_add_eq_mul]
  rw [Pi.single_add]; exact hy.add hz
end Thesis
open Thesis
namespace Place
variable (v : Place K)
public def Infinity.localTrace (w : InfinitePlace K) : (inf w).Completion →+ ℝ where
  toFun x := (w.mult : ℝ) * (Infinity.embedding w x).re
  map_zero' := by simp
  map_add' := by intros; simp [mul_add]
lemma Infinity.continuous_localTrace (w : InfinitePlace K) :
    Continuous (localTrace w) :=
  continuous_const.mul (Complex.continuous_re.comp (isometry_embedding w).continuous)
public def psi : AddChar v.Completion ℂ :=
  match v with
  | .inf w => phase.compAddMonoidHom (Infinity.localTrace w)
  | .fin w => ⟨psiFin w, psiFin_eq_one w 0 (by simp), psiFin_add w⟩
lemma psi_inf (w : InfinitePlace K) (x) :
    (inf w).psi x = phase (Infinity.localTrace w x) := rfl
lemma psi_inf_real {w : InfinitePlace K} (hw : w.IsReal) (x) :
    (inf w).psi x = phase (Infinity.equivReal hw x) := by
  rw [psi_inf]
  congr 1
  change _ * (Infinity.embedding w x).re = _
  rw [← Infinity.coe_equivReal hw, Complex.ofReal_re]
  simp [InfinitePlace.mult, hw]
lemma psi_fin_eq_one (w : FinPlace K) (x : (fin w).Completion) (hx : ‖x‖ ≤ 1) :
    (fin w).psi x = 1 :=
  psiFin_eq_one w x hx
@[simp] lemma norm_psi (x) : ‖v.psi x‖ = 1 := by
  cases v <;> exact norm_phase _
@[simp] lemma psi_ne_zero (x) : v.psi x ≠ 0 :=
  norm_ne_zero_iff.mp (by simp)
lemma locallyConstant_psi_fin (w : FinPlace K) : IsLocallyConstant (fin w).psi := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
  rw [← div_eq_one_iff_eq (psi_ne_zero _ _), ← AddChar.map_sub_eq_div]
  exact psi_fin_eq_one _ _ (le_of_lt (by rwa [← dist_eq_norm]))
lemma continuous_psi : Continuous v.psi := by
  cases v with
  | inf w => exact continuous_phase.comp (Infinity.continuous_localTrace w)
  | fin w => exact (locallyConstant_psi_fin w).continuous
public instance : MeasurableSpace v.Completion := borel _
public instance : BorelSpace v.Completion := ⟨rfl⟩
lemma unitsBorelSpace (F : Type*) [GroupWithZero F] [TopologicalSpace F] [ContinuousInv₀ F]
    [MeasurableSpace F] [BorelSpace F] : BorelSpace Fˣ := by
  constructor
  change MeasurableSpace.comap Units.val ‹MeasurableSpace F› = _
  rw [BorelSpace.measurable_eq (α := F), ← borel_comap, ← Units.isEmbedding_val₀.eq_induced]
public instance : BorelSpace v.Completionˣ := unitsBorelSpace _
public def moduleCharacter : v.Completion →*₀ ℝ where
  toFun x := ‖x‖ ^ v.deg
  map_mul' _ _ := by rw [norm_mul, mul_pow]
  map_one' := by simp
  map_zero' := by simp [v.deg_pos.ne']
lemma moduleCharacter_def (x) : v.moduleCharacter x = ‖x‖ ^ v.deg := rfl
lemma moduleCharacter_nonneg (x) : 0 ≤ v.moduleCharacter x := by
  rw [moduleCharacter_def]; positivity
lemma moduleCharacter_pos (x : v.Completionˣ) : 0 < v.moduleCharacter x := by
  rw [moduleCharacter_def]; exact pow_pos (norm_pos_iff.mpr x.ne_zero) _
lemma continuous_moduleCharacter : Continuous v.moduleCharacter :=
  continuous_norm.pow _
public def dualBall : Set v.Completion :=
  {x | ∀ y : v.Completion, ‖y‖ ≤ 1 → v.psi (x*y) = 1}
public def positiveOrOne (x : ℝ) : ℝ :=
  if 0 < x then x else 1
lemma positiveOrOne_pos (x : ℝ) : 0 < positiveOrOne x := by
  unfold positiveOrOne
  split <;> simp [*]
public def finDx : Measure v.Completion :=
  let μ : Measure v.Completion := Measure.addHaar
  let c := (Real.sqrt (μ.real (Metric.closedBall 0 1) * μ.real v.dualBall))⁻¹
  ENNReal.ofReal (positiveOrOne c) • μ
public def dx : Measure v.Completion :=
  match v with
  | .fin w => (fin w).finDx
  | .inf w =>
    if h : w.IsReal then
      Measure.map (Infinity.equivReal h).symm volume
    else
      Measure.map (Infinity.equivComplex (InfinitePlace.not_isReal_iff_isComplex.mp h)).symm
        ((2 : ENNReal) • volume)
lemma dx_real {w : InfinitePlace K} (h : w.IsReal) :
    (inf w).dx = Measure.map (Infinity.equivReal h).symm volume := by
  simp [dx, h]
lemma dx_complex {w : InfinitePlace K} (h : w.IsComplex) :
    (inf w).dx = Measure.map (Infinity.equivComplex h).symm ((2 : ENNReal) • volume) := by
  simp [dx, show ¬w.IsReal from InfinitePlace.not_isReal_iff_isComplex.mpr h]
public instance : Measure.IsAddHaarMeasure v.dx := by
  cases v with
  | fin w =>
    rw [dx]
    unfold finDx
    apply Measure.IsAddHaarMeasure.smul
    · exact (ENNReal.ofReal_pos.mpr (positiveOrOne_pos _)).ne'
    · exact ENNReal.ofReal_ne_top
  | inf w =>
    by_cases h : w.IsReal
    · rw [dx_real h]
      let e := (Infinity.equivReal h).symm.toLinearEquiv.toContinuousLinearEquiv
      exact Measure.isAddHaarMeasure_map volume e.toLinearMap.toAddMonoidHom
        e.continuous e.surjective e.toHomeomorph.map_cocompact.le
    · have h' := InfinitePlace.not_isReal_iff_isComplex.mp h
      rw [dx_complex h']
      let e := (Infinity.equivComplex h').symm.toLinearEquiv.toContinuousLinearEquiv
      have : Measure.IsAddHaarMeasure ((2 : ENNReal) • (volume : Measure ℂ)) :=
        Measure.IsAddHaarMeasure.smul _ (by norm_num) (by simp)
      exact Measure.isAddHaarMeasure_map ((2 : ENNReal) • volume) e.toLinearMap.toAddMonoidHom
        e.continuous e.surjective e.toHomeomorph.map_cocompact.le
public def densityDmul : Measure v.Completionˣ :=
  (Measure.comap Units.val v.dx).withDensity
    (fun x => ENNReal.ofReal ((v.moduleCharacter x)⁻¹))
public def dmul : Measure v.Completionˣ :=
  if v.IsInf then
    if Measure.IsHaarMeasure v.densityDmul then v.densityDmul else Measure.haar
  else
    let μ : Measure v.Completionˣ := Measure.haar
    let c := (μ.real {x : v.Completionˣ | ‖x.val‖ = 1})⁻¹
    ENNReal.ofReal (positiveOrOne c) • μ
public instance : Measure.IsHaarMeasure v.dmul := by
  unfold dmul
  split
  · split <;> infer_instance
  · apply Measure.IsHaarMeasure.smul
    · exact (ENNReal.ofReal_pos.mpr (positiveOrOne_pos _)).ne'
    · exact ENNReal.ofReal_ne_top
public def fourier (f : v.Completion → ℂ) (x : v.Completion) : ℂ :=
  ∫ y, f y * v.psi (-(x * y)) ∂v.dx
public def Test : (v.Completion → ℂ) → Prop :=
  match v with
  | .fin _ => fun f => IsLocallyConstant f ∧ HasCompactSupport f
  | .inf w => fun f => ∃ g : SchwartzMap (inf w).Completion ℂ, (g : _ → ℂ) = f
public def basic : v.Completion → ℂ :=
  {x | ‖x‖ ≤ 1}.indicator (fun _ => 1)
lemma test_zero : v.Test (fun _ => 0) := by
  cases v with
  | inf w => exact ⟨0,rfl⟩
  | fin w => exact ⟨.const 0, .zero⟩
variable {v} {f g : v.Completion → ℂ}
lemma Test.add (hf : v.Test f) (hg : v.Test g) : v.Test (fun x => f x + g x) := by
  cases v with
  | inf w =>
    obtain ⟨f,rfl⟩ := hf
    obtain ⟨g,rfl⟩ := hg
    exact ⟨f+g,rfl⟩
  | fin w => exact ⟨hf.1.add hg.1, hf.2.add hg.2⟩
lemma Test.const_mul (hf : v.Test f) (z : ℂ) : v.Test (fun x => z * f x) := by
  cases v with
  | inf w =>
    obtain ⟨f,rfl⟩ := hf
    exact ⟨z • f,rfl⟩
  | fin w =>
    exact ⟨hf.1.comp (z * ·), hf.2.mul_left (f := fun _ => z)⟩
lemma Test.continuous (hf : v.Test f) : Continuous f := by
  cases v with
  | inf w =>
    obtain ⟨f,rfl⟩ := hf
    exact f.continuous
  | fin w => exact hf.1.continuous
lemma Test.integrable (hf : v.Test f) : Integrable f v.dx := by
  cases v with
  | inf w =>
    obtain ⟨f,rfl⟩ := hf
    exact f.integrable
  | fin w => exact hf.continuous.integrable_of_hasCompactSupport hf.2
lemma Test.dilate (hf : v.Test f) (a : v.Completionˣ) :
    v.Test (fun x => f (a * x)) := by
  cases v with
  | inf w =>
    obtain ⟨f,rfl⟩ := hf
    let e := ((LinearEquiv.smulOfUnit (M := (inf w).Completion) a).restrictScalars ℝ).toContinuousLinearEquiv
    exact ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e f, rfl⟩
  | fin w =>
    let e := Homeomorph.mulLeft₀ _ a.ne_zero
    exact ⟨hf.1.comp_continuous e.continuous, hf.2.comp_homeomorph e⟩
lemma test_indicator {w : FinPlace K} {s : Set (fin w).Completion}
    (hc : IsCompact s) (ho : IsOpen s) (z : ℂ) :
    (fin w).Test (s.indicator (fun _ => z)) := by
  refine ⟨?_, .of_support_subset_isCompact hc support_indicator_subset⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases hx : x ∈ s
  · filter_upwards [ho.mem_nhds hx] with y hy
    simp [hx,hy]
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hx] with y hy
  simp [hx, show y ∉ s from hy]
lemma test_basic (w : FinPlace K) : (fin w).Test (fin w).basic := by
  rw [basic, show {x : (fin w).Completion | ‖x‖ ≤ 1} = Metric.closedBall 0 1 by
    ext; simp]
  exact test_indicator (isCompact_closedBall ..)
    (IsUltrametricDist.isClopen_closedBall _ one_ne_zero).isOpen _
lemma Test.norm_decay (hf : v.Test f) (n : ℕ) :
    ∃ C, ∀ x, ‖x‖ ^ n * ‖f x‖ ≤ C := by
  cases v with
  | inf w =>
    obtain ⟨f,rfl⟩ := hf
    simpa using! f.decay' n 0
  | fin w =>
    let g (x : (fin w).Completion) := ‖x‖ ^ n
    have h : HasCompactSupport (fun x => g x * ‖f x‖) :=
      hf.2.norm.mul_left (f := g)
    obtain ⟨C,hC⟩ := h.exists_bound_of_continuous
      ((continuous_norm.pow _).mul hf.continuous.norm)
    exact ⟨C, fun x => (le_abs_self _).trans (hC x)⟩
lemma Test.decay (hf : v.Test f) (n : ℕ) :
    ∃ C, 0 < C ∧ ∀ x, max 1 (v.moduleCharacter x) ^ n * ‖f x‖ ≤ C := by
  obtain ⟨C,hC⟩ := hf.norm_decay (v.deg*n)
  obtain ⟨D,hD⟩ := hf.norm_decay 0
  refine ⟨max 1 (max C D), lt_of_lt_of_le zero_lt_one (le_max_left ..), fun x => ?_⟩
  refine le_trans ?_ (le_max_right ..)
  rcases le_total 1 (v.moduleCharacter x) with h|h
  · rw [max_eq_right h, moduleCharacter_def, ← pow_mul]
    exact (hC x).trans (le_max_left ..)
  · rw [max_eq_left h]
    refine le_trans ?_ (le_max_right ..)
    simpa using hD x
lemma basic_eq_one (x : v.Completion) (hx : ‖x‖ ≤ 1) : v.basic x = 1 :=
  indicator_of_mem (s := {x : v.Completion | ‖x‖ ≤ 1}) hx _
lemma basic_dilate (a : v.Completion) (ha : ‖a‖ = 1) (x) :
    v.basic (a*x) = v.basic x := by
  simp only [basic, indicator, mem_ofPred, norm_mul, ha, one_mul]
lemma basic_decay (n : ℕ) (x : v.Completion) :
    max 1 (v.moduleCharacter x) ^ n * ‖v.basic x‖ ≤ 1 := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [moduleCharacter_def, max_eq_left (pow_le_one₀ (norm_nonneg x) hx), basic_eq_one x hx]
    simp
  simp [basic,hx]
end Place
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Mero ===
section
section
open Filter Set
open scoped Topology
namespace OAI.NumberTheory.Transcendence.Arith.Thesis
variable {f g : ℂ → ℂ} {x : ℂ}
lemma mero_eq_on {U : Set ℂ} (hc : IsPreconnected U) (hf : MeromorphicOn f U)
    (hg : MeromorphicOn g U) (hx : x ∈ U) (h : f =ᶠ[𝓝[≠] x] g)
    {y} (hy : y ∈ U) : f =ᶠ[𝓝[≠] y] g := by
  suffices e : meromorphicOrderAt (f-g) y = ⊤ by
    simpa only [Pi.sub_apply, sub_eq_zero, EventuallyEq] using meromorphicOrderAt_eq_top_iff.mp e
  by_contra n
  exact (hf.sub hg).meromorphicOrderAt_ne_top_of_isPreconnected hc hy hx n
    (meromorphicOrderAt_eq_top_iff.mpr (by simpa only [Pi.sub_apply, sub_eq_zero, EventuallyEq] using h))
lemma mero_eq (hf : MeromorphicOn f univ) (hg : MeromorphicOn g univ)
    (h : f =ᶠ[𝓝[≠] x] g) (y : ℂ) : f =ᶠ[𝓝[≠] y] g :=
  mero_eq_on isPreconnected_univ hf hg (mem_univ _) h (mem_univ _)
lemma mero_eval (hf : MeromorphicNFAt f x) (hg : MeromorphicNFAt g x)
    (h : f =ᶠ[𝓝[≠] x] g) : f x = g x :=
  ((hf.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hg).mp h).eq_of_nhds
lemma meroNF_ext (hf : MeromorphicNFOn f univ) (hg : MeromorphicNFOn g univ)
    (h : f =ᶠ[𝓝[≠] x] g) : f = g := by
  funext y
  exact mero_eval (hf (mem_univ y)) (hg (mem_univ y))
    (mero_eq hf.meromorphicOn hg.meromorphicOn h y)
lemma mero_analytic (hf : MeromorphicNFAt f x) (hg : AnalyticAt ℂ g x)
    (h : f =ᶠ[𝓝[≠] x] g) : AnalyticAt ℂ f x :=
  hf.meromorphicOrderAt_nonneg_iff_analyticAt.mp
    ((meromorphicOrderAt_congr h).symm ▸ hg.meromorphicOrderAt_nonneg)
lemma codiscrete_iff (p : ℂ → Prop) :
    (∀ᶠ z in codiscrete ℂ, p z) ↔ ∀ x, ∀ᶠ z in 𝓝[≠] x, p z := by
  change {z | p z} ∈ codiscreteWithin univ ↔ ∀ x, {z | p z} ∈ 𝓝[≠] x
  simp [mem_codiscreteWithin_iff_forall_mem_nhdsNE]
lemma mero_extend (hf : MeromorphicOn f univ) (hg : MeromorphicOn g univ)
    (h : f =ᶠ[𝓝[≠] x] g) : f =ᶠ[codiscrete ℂ] g :=
  (codiscrete_iff _).mpr (mero_eq hf hg h)
lemma mero_at (h : f =ᶠ[codiscrete ℂ] g) (x) : f =ᶠ[𝓝[≠] x] g :=
  (codiscrete_iff _).mp h x
lemma mero_nonzero (hf : MeromorphicOn f univ) (h : meromorphicOrderAt f x ≠ ⊤) :
    ∀ᶠ z in codiscrete ℂ, f z ≠ 0 :=
  (codiscrete_iff _).mpr fun y =>
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf _ (mem_univ y))).mp
      (hf.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
        (mem_univ x) (mem_univ y) h)
end OAI.NumberTheory.Transcendence.Arith.Thesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Uniqueness ===
section
section
open Filter Topology NumberField
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace IsContinuation
variable {K : Type} [Field K] [NumberField K] {f g : ℂ → ℂ} {s : ℂ}
variable (hg : IsContinuation K g)
include hg
theorem meromorphic_unique (hf : MeromorphicOn f Set.univ)
    (hf' : ∀ z : ℂ, 1 < z.re → f z = dedekindZeta K z) (s : ℂ) :
    meromorphicZeta g =ᶠ[𝓝[≠] s] f := by
  apply OAI.NumberTheory.Transcendence.Arith.Thesis.mero_eq hg.meromorphicOn hf (x := 2)
  refine EventuallyEq.filter_mono ?_ nhdsWithin_le_nhds
  filter_upwards [eventually_one_lt_re] with z hz
  rw [hg.meromorphicZeta_eq hz, hf' z hz]
end IsContinuation
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Basic ===
section
namespace OAI.NumberTheory.Transcendence
public noncomputable abbrev qbar : IntermediateField ℚ ℂ :=
  algebraicClosure ℚ ℂ
public instance : IsAlgClosure ℚ qbar := algebraicClosure.isAlgClosure ℚ ℂ
public instance : IsAlgClosed qbar := IsAlgClosure.isAlgClosed ℚ
end OAI.NumberTheory.Transcendence
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Galois ===
section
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
  simp only [mem_qPart, IntermediateField.mem_bot]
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
  have h : (qPart K ⊔ qPart L).map qbar.val = K ⊔ L :=
    (IntermediateField.map_sup (qPart K) (qPart L) qbar.val).trans
      (congrArg₂ (· ⊔ ·) (map_qPart K) (map_qPart L))
  exact (congrArg qPart h).symm.trans (qPart_map (qPart K ⊔ qPart L))
theorem GK_sup : GK (K ⊔ L) = GK K ⊓ GK L := by
  unfold GK
  rw [qPart_sup, IntermediateField.fixingSubgroup_sup]
end Finite
theorem exists_galois_GK_subset [NumberField K] {s : Set GQ} (hs : s ∈ 𝓝 (1 : GQ)) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ IsGalois ℚ L ∧ K ≤ L ∧
      (GK L : Set GQ) ⊆ s := by
  obtain ⟨L, hL, hLn, hLs⟩ := (krullTopology_mem_nhds_one_iff_of_normal ℚ qbar _).mp
    (inter_mem hs ((isOpen_GK K).mem_nhds (GK K).one_mem))
  haveI : FiniteDimensional ℚ L := hL
  haveI : Normal ℚ L := hLn
  haveI hnf : NumberField L := NumberField.of_module_finite ℚ _
  have hnf_map : NumberField (L.map qbar.val) :=
    NumberField.of_ringEquiv _ _ (L.equivMap qbar.val).toRingEquiv
  have hgal_map : IsGalois ℚ (L.map qbar.val) := by
    have : IsGalois ℚ L := { to_isSeparable := inferInstance, to_normal := hLn }
    exact @IsGalois.of_algEquiv ℚ _ _ _ _ _ _ _ this (L.equivMap qbar.val)
  have hex : (GK (L.map qbar.val) : Set GQ) ⊆ s ∩ (GK K : Set GQ) := by
    rw [GK_map]
    exact hLs
  exact ⟨L.map qbar.val, hnf_map, hgal_map,
    (GK_le_iff _ _).mp (hex.trans Set.inter_subset_right), hex.trans Set.inter_subset_left⟩
theorem exists_GK_eq (U : Subgroup GQ) (h : IsOpen (U : Set GQ)) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ GK L = U := by
  let L := fixedField U
  have he : L.fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U, U.isClosed_of_isOpen h⟩
  have hf : FiniteDimensional ℚ L :=
    (InfiniteGalois.isOpen_iff_finite L).mp (by rw [he]; exact h)
  haveI : NumberField L := NumberField.of_module_finite ℚ _
  exact ⟨L.map qbar.val, NumberField.of_ringEquiv _ _ (L.equivMap qbar.val).toRingEquiv,
    (GK_map L).trans he⟩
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
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.CFT.Char ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.CFT
open Filter Topology
public structure Char (G : Type*) [Group G] [TopologicalSpace G] extends G →* qbar where
  isOpen_ker : IsOpen (toMonoidHom.ker : Set G)
public abbrev GalChar (K : IntermediateField ℚ ℂ) := Char (GK K)
namespace Char
variable {G H : Type*} [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]
lemma injective_toMonoidHom : Function.Injective (toMonoidHom (G := G)) := by
  rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl
public instance : FunLike (Char G) G qbar where
  coe χ := χ.toMonoidHom
  coe_injective _ _ h := injective_toMonoidHom (DFunLike.coe_injective h)
public instance : MonoidHomClass (Char G) G qbar where
  map_one χ := map_one χ.toMonoidHom
  map_mul χ := map_mul χ.toMonoidHom
variable (χ : Char G)
@[simp] lemma coe_toMonoidHom : (χ.toMonoidHom : G → qbar) = χ := rfl
lemma ext {χ ψ : Char G} (h : ∀ g, χ g = ψ g) : χ = ψ :=
  DFunLike.ext _ _ h
public def toUnits : G →* (↥qbar)ˣ := χ.toMonoidHom.toHomUnits
@[simp] lemma coe_toUnits (g : G) : (χ.toUnits g : qbar) = χ g := rfl
@[simp] lemma ker_toUnits : χ.toUnits.ker = χ.ker := by
  ext; simp [Units.ext_iff]
@[simp] lemma ne_zero (g : G) : χ g ≠ 0 := (χ.toUnits g).ne_zero
lemma mem_ker {g : G} : g ∈ χ.ker ↔ χ g = 1 := Iff.rfl
public def comp (f : H →* G) (hf : Continuous f) : Char H where
  toMonoidHom := χ.toMonoidHom.comp f
  isOpen_ker := χ.isOpen_ker.preimage hf
@[simp] lemma comp_apply (f : H →* G) (hf : Continuous f) (g : H) :
    χ.comp f hf g = χ (f g) := rfl
variable [IsTopologicalGroup G]
lemma locallyConstant_aux {M : Type*} [MulOneClass M] (χ : G →* M)
    (h : IsOpen (χ.ker : Set G)) : IsLocallyConstant χ := by
  refine (IsLocallyConstant.iff_exists_open _).mpr fun x =>
    ⟨_, h.preimage (continuous_const (y := x⁻¹) |>.mul continuous_id), ?_, fun x' hx => ?_⟩
  · change x⁻¹ * x ∈ χ.ker
    simp
  · change χ (x⁻¹ * x') = 1 at hx
    calc χ x' = χ (x * (x⁻¹ * x')) := by simp
         _ = χ x := by rw [map_mul, hx, mul_one]
lemma locallyConstant : IsLocallyConstant χ :=
  locallyConstant_aux χ.toMonoidHom χ.isOpen_ker
lemma locallyConstant_toUnits : IsLocallyConstant χ.toUnits :=
  locallyConstant_aux _ (by rw [ker_toUnits]; exact χ.isOpen_ker)
lemma continuous : Continuous χ := χ.locallyConstant.continuous
lemma finite_range [CompactSpace G] : (Set.range χ).Finite := χ.locallyConstant.range_finite
public instance : One (Char G) := ⟨⟨1, by simp⟩⟩
public instance : Mul (Char G) :=
  ⟨fun χ ψ => ⟨χ.toMonoidHom * ψ.toMonoidHom, (χ.locallyConstant.mul ψ.locallyConstant) {1}⟩⟩
public instance : Inv (Char G) :=
  ⟨fun χ => ⟨(invMonoidHom : qbar →* qbar).comp χ.toMonoidHom, χ.locallyConstant.inv {1}⟩⟩
omit [IsTopologicalGroup G] in
@[simp] lemma one_apply (g : G) : (1 : Char G) g = 1 := rfl
@[simp] lemma mul_apply (ψ : Char G) (g : G) : (χ * ψ) g = χ g * ψ g := rfl
@[simp] lemma inv_apply (g : G) : (χ⁻¹) g = (χ g)⁻¹ := rfl
public instance : CommGroup (Char G) where
  mul_assoc _ _ _ := ext fun _ => mul_assoc ..
  one_mul _ := ext fun _ => one_mul _
  mul_one _ := ext fun _ => mul_one _
  inv_mul_cancel χ := ext fun g => inv_mul_cancel₀ (χ.ne_zero g)
  mul_comm _ _ := ext fun _ => mul_comm ..
public def eval (g : G) : Char G →* qbar where
  toFun χ := χ g
  map_one' := one_apply g
  map_mul' χ ψ := χ.mul_apply ψ g
@[simp] lemma eval_apply (g : G) : eval g χ = χ g := rfl
@[simp] lemma div_apply (ψ : Char G) (g : G) : (χ / ψ) g = χ g / ψ g := map_div (eval g) ..
@[simp] lemma pow_apply (n : ℕ) (g : G) : (χ ^ n) g = χ g ^ n := map_pow (eval g) ..
@[simp] lemma zpow_apply (n : ℤ) (g : G) : (χ ^ n) g = χ g ^ n := map_zpow (eval g) ..
@[simp] lemma prod_apply {ι : Type*} (s : Finset ι) (f : ι → Char G) (g : G) :
    (∏ i ∈ s, f i) g = ∏ i ∈ s, f i g := map_prod (eval g) ..
lemma finiteIndex_ker [CompactSpace G] : χ.ker.FiniteIndex := by
  let := QuotientGroup.discreteTopology_iff.mpr χ.isOpen_ker
  have : Finite (G ⧸ χ.ker) := finite_of_compact_of_discrete
  exact ⟨Nat.card_pos.ne'⟩
omit [IsTopologicalGroup G] in
lemma isCyclic_quotient (h : χ.ker.FiniteIndex) : IsCyclic (G ⧸ χ.ker) := by
  apply isCyclic_of_injective_ringHom (QuotientGroup.lift χ.ker χ.toMonoidHom le_rfl)
  rw [injective_iff_map_eq_one]
  rintro x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ x
  exact (QuotientGroup.eq_one_iff (N := χ.ker) g).mpr
lemma orderOf_eq (h : χ.ker.FiniteIndex) : orderOf χ = χ.ker.index := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    refine ext fun g => ?_
    rw [one_apply, pow_apply, ← map_pow]
    exact χ.ker.pow_index_mem g
  have := χ.isCyclic_quotient h
  obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G ⧸ χ.ker)
  rw [Subgroup.index, ← hx]
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ x
  apply orderOf_dvd_of_pow_eq_one
  rw [← map_pow]
  apply (QuotientGroup.eq_one_iff _).mpr
  rw [χ.mem_ker, map_pow, ← pow_apply, pow_orderOf_eq_one, one_apply]
lemma orderOf_pos [CompactSpace G] : 0 < orderOf χ :=
  (χ.orderOf_eq χ.finiteIndex_ker).symm ▸ Nat.pos_of_ne_zero χ.finiteIndex_ker.index_ne_zero
omit [IsTopologicalGroup G] in
public def twist (σ : GQ) : Char G where
  toMonoidHom := σ.toMonoidHom.comp χ.toMonoidHom
  isOpen_ker := by
    convert χ.isOpen_ker using 1
    ext g
    change σ (χ g) = 1 ↔ _
    rw [← map_one σ, σ.injective.eq_iff]
    rfl
omit [IsTopologicalGroup G] in
@[simp] lemma twist_apply (σ : GQ) (g : G) : χ.twist σ g = σ (χ g) := rfl
omit [IsTopologicalGroup G] in
@[simp] lemma ker_twist (σ : GQ) : (χ.twist σ).ker = χ.ker := by
  ext; simp
omit [IsTopologicalGroup G] in
public def restrict (S : Subgroup G) : Char S :=
  χ.comp S.subtype continuous_subtype_val
omit [IsTopologicalGroup G] in
@[simp] lemma restrict_apply (S : Subgroup G) (g : S) : χ.restrict S g = χ g := rfl
end Char
namespace GalChar
variable {K L : IntermediateField ℚ ℂ}
public def baseChange (χ : GalChar K) (h : K ≤ L) : GalChar L :=
  χ.comp (Subgroup.inclusion (GK_antitone h)) (continuous_subtype_val.subtype_mk _)
@[simp] lemma baseChange_apply (χ : GalChar K) (h : K ≤ L) (g : GK L) :
    χ.baseChange h g = χ (Subgroup.inclusion (GK_antitone h) g) := rfl
end GalChar
end OAI.NumberTheory.Transcendence.Arith.CFT
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.CFT.Hecke ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.CFT
open Filter Topology NumberField
open scoped Classical
variable (K : Type*) [Field K] [NumberField K]
public structure Hecke extends Char (Idele K) where
  principal : ∀ x, toChar (Idele.diag x) = 1
namespace Hecke
variable {K} (ψ : Hecke K)
lemma injective_toChar : Function.Injective (toChar (K := K)) := by
  rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl
public instance : FunLike (Hecke K) (Idele K) qbar where
  coe ψ := ψ.toChar
  coe_injective _ _ h := injective_toChar (DFunLike.coe_injective h)
public instance : MonoidHomClass (Hecke K) (Idele K) qbar where
  map_one ψ := map_one ψ.toChar
  map_mul ψ := map_mul ψ.toChar
@[simp] lemma coe_toChar : (ψ.toChar : Idele K → qbar) = ψ := rfl
lemma ext {ψ η : Hecke K} (h : ∀ x, ψ x = η x) : ψ = η := DFunLike.ext _ _ h
@[simp] lemma apply_diag (x : Kˣ) : ψ (Idele.diag x) = 1 := ψ.principal x
lemma mem_ker {x : Idele K} : x ∈ ψ.ker ↔ ψ x = 1 := Iff.rfl
@[simp] lemma ne_zero (x : Idele K) : ψ x ≠ 0 := ψ.toChar.ne_zero x
lemma locallyConstant : IsLocallyConstant ψ := ψ.toChar.locallyConstant
lemma continuous : Continuous ψ := ψ.locallyConstant.continuous
public instance : One (Hecke K) := ⟨⟨1, by simp⟩⟩
public instance : Mul (Hecke K) := ⟨fun ψ η => ⟨ψ.toChar * η.toChar, by simp⟩⟩
public instance : Inv (Hecke K) := ⟨fun ψ => ⟨ψ.toChar⁻¹, by simp⟩⟩
public instance : Div (Hecke K) := ⟨fun ψ η => ⟨ψ.toChar / η.toChar, by simp⟩⟩
public instance : Pow (Hecke K) ℕ := ⟨fun ψ n => ⟨ψ.toChar ^ n, by simp⟩⟩
public instance : Pow (Hecke K) ℤ := ⟨fun ψ n => ⟨ψ.toChar ^ n, by simp⟩⟩
public instance : CommGroup (Hecke K) :=
  injective_toChar.commGroup toChar rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
public def toCharHom : Hecke K →* Char (Idele K) where
  toFun := toChar
  map_one' := rfl
  map_mul' _ _ := rfl
@[simp] lemma orderOf_toChar : orderOf ψ.toChar = orderOf ψ :=
  orderOf_injective toCharHom injective_toChar _
@[simp] lemma one_apply (x : Idele K) : (1 : Hecke K) x = 1 := rfl
@[simp] lemma mul_apply (η : Hecke K) (x : Idele K) : (ψ * η) x = ψ x * η x := rfl
@[simp] lemma inv_apply (x : Idele K) : (ψ⁻¹) x = (ψ x)⁻¹ := rfl
@[simp] lemma div_apply (η : Hecke K) (x : Idele K) : (ψ / η) x = ψ x / η x :=
  ψ.toChar.div_apply η.toChar x
@[simp] lemma pow_apply (n : ℕ) (x : Idele K) : (ψ ^ n) x = ψ x ^ n :=
  ψ.toChar.pow_apply n x
@[simp] lemma zpow_apply (n : ℤ) (x : Idele K) : (ψ ^ n) x = ψ x ^ n :=
  ψ.toChar.zpow_apply n x
public def eval (x : Idele K) : Hecke K →* qbar := (Char.eval x).comp toCharHom
@[simp] lemma eval_apply (x : Idele K) : eval x ψ = ψ x := rfl
@[simp] lemma prod_apply {ι : Type*} (s : Finset ι) (f : ι → Hecke K) (x : Idele K) :
    (∏ i ∈ s, f i) x = ∏ i ∈ s, f i x := map_prod (eval x) ..
public def component (v : Place K) : Char v.Completionˣ :=
  ψ.toChar.comp (Idele.single v) (Idele.continuous_single v)
lemma component_apply (v : Place K) (x) : ψ.component v x = ψ (Idele.single v x) := rfl
public def componentHom (v : Place K) : Hecke K →* Char v.Completionˣ where
  toFun ψ := ψ.component v
  map_one' := Char.ext fun _ => rfl
  map_mul' _ _ := Char.ext fun _ => rfl
section
variable (η : Hecke K) (v : Place K)
@[simp] lemma component_one : (1 : Hecke K).component v = 1 := map_one (componentHom v)
@[simp] lemma component_mul :
    (ψ * η).component v = ψ.component v * η.component v := map_mul (componentHom v) ..
@[simp] lemma component_inv : (ψ⁻¹).component v = (ψ.component v)⁻¹ :=
  map_inv (componentHom v) ψ
@[simp] lemma component_div :
    (ψ / η).component v = ψ.component v / η.component v := map_div (componentHom v) ..
@[simp] lemma component_pow (n : ℕ) :
    (ψ ^ n).component v = ψ.component v ^ n := map_pow (componentHom v) ..
@[simp] lemma component_zpow (n : ℤ) :
    (ψ ^ n).component v = ψ.component v ^ n := map_zpow (componentHom v) ..
end
public def parity (v : InfinitePlace K) : qbar := ψ.component (.inf v) (-1)
lemma parity_eq_or (v : InfinitePlace K) :
    ψ.parity v = 1 ∨ ψ.parity v = -1 := by
  rw [parity, ← mul_self_eq_one_iff, ← map_mul]
  simp
open Place
public def Unramified (v : FinPlace K) : Prop :=
  ∀ x ∈ (fin v).subgroup, ψ.component (fin v) x = 1
public def euler (v : FinPlace K) : qbar :=
  if ψ.Unramified v then ψ.component (fin v) v.uniformizer else 0
section
variable {ψ} {v : FinPlace K}
lemma unramified_iff :
    ψ.Unramified v ↔ ∀ x, v.ord x = 0 → ψ.component (fin v) x = 1 := by
  simp [Unramified, FinPlace.ord_eq_iff]
lemma euler_ne_zero : ψ.euler v ≠ 0 ↔ ψ.Unramified v := by simp [euler]
lemma Unramified.euler_eq (h : ψ.Unramified v) :
    ψ.euler v = ψ.component (fin v) v.uniformizer := if_pos h
lemma Unramified.component_eq (h : ψ.Unramified v) (x) :
    ψ.component (fin v) x = ψ.euler v ^ v.ord x := by
  rw [h.euler_eq, ← map_zpow, ← div_eq_one_iff_eq ((ψ.component _).ne_zero _), ← map_div]
  apply unramified_iff.mp h
  change Multiplicative.toAdd (v.ordHom _) = 0
  rw [map_div, map_zpow, toAdd_div, toAdd_zpow]
  change v.ord x - _ • v.ord v.uniformizer = 0
  simp
@[simp] lemma unramified_one : (1 : Hecke K).Unramified v := by simp [Unramified]
@[simp] lemma euler_one : (1 : Hecke K).euler v = 1 := by simp [euler]
@[simp] lemma unramified_inv : (ψ⁻¹).Unramified v ↔ ψ.Unramified v := by simp [Unramified]
lemma Unramified.mul {η : Hecke K} (h : ψ.Unramified v) (k : η.Unramified v) :
    (ψ * η).Unramified v := by intro x hx; simp [h x hx, k x hx]
lemma Unramified.mul_iff (h : ψ.Unramified v) (η : Hecke K) :
    (ψ * η).Unramified v ↔ η.Unramified v :=
  ⟨fun h' => inv_mul_cancel_left ψ η ▸ (unramified_inv.mpr h).mul h', h.mul⟩
lemma Unramified.euler_mul (h : ψ.Unramified v) (η : Hecke K) :
    (ψ * η).euler v = ψ.euler v * η.euler v := by
  by_cases k : η.Unramified v <;> simp [euler, h.mul_iff, h, k]
@[simp] lemma euler_inv : (ψ⁻¹).euler v = (ψ.euler v)⁻¹ := by
  by_cases h : ψ.Unramified v <;> simp [euler, h]
lemma Unramified.pow (h : ψ.Unramified v) (n : ℕ) : (ψ ^ n).Unramified v := by
  intro x hx; simp [h x hx]
lemma Unramified.euler_pow (h : ψ.Unramified v) (n : ℕ) :
    (ψ ^ n).euler v = ψ.euler v ^ n := by simp [euler, h, h.pow]
end
public def twist (σ : GQ) : Hecke K where
  toChar := ψ.toChar.twist σ
  principal := by simp
@[simp] lemma twist_apply (σ : GQ) (x : Idele K) : ψ.twist σ x = σ (ψ x) := rfl
@[simp] lemma component_twist (σ : GQ) (v : Place K) :
    (ψ.twist σ).component v = (ψ.component v).twist σ := Char.ext fun _ => rfl
@[simp] lemma unramified_twist (σ : GQ) (v : FinPlace K) :
    (ψ.twist σ).Unramified v ↔ ψ.Unramified v := by simp [Unramified]
@[simp] lemma euler_twist (σ : GQ) (v : FinPlace K) :
    (ψ.twist σ).euler v = σ (ψ.euler v) := by
  by_cases h : ψ.Unramified v <;> simp [euler, h]
end Hecke
end OAI.NumberTheory.Transcendence.Arith.CFT
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.CFT.HeckeExt ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.CFT.Hecke
open Filter NumberField Place
variable {K : Type*} [Field K] [NumberField K] (ψ : Hecke K)
lemma le_ker_diag : Idele.diag.range ≤ ψ.ker := by
  rintro _ ⟨x, rfl⟩
  exact ψ.principal x
lemma eventually_unramified : ∀ᶠ v : FinPlace K in cofinite, ψ.Unramified v :=
  (Place.eventually_iff_fin.mp (Idele.eventually_single_le ψ.isOpen_ker)).mono
    (fun _ h _ hx => h hx)
lemma tail_le_ker_iff (S : Set (Place K)) (hs : ∀ v : InfinitePlace K, .inf v ∈ S) :
    Idele.tail S ≤ ψ.ker ↔ ∀ v : FinPlace K, .fin v ∉ S → ψ.Unramified v := by
  rw [Idele.tail_le_iff (ψ.ker.isClosed_of_isOpen ψ.isOpen_ker)]
  constructor
  · intro h v hv x hx
    exact h _ hv hx
  · rintro h (v|v) hv x hx
    · exact (hv (hs v)).elim
    · exact h v hv x hx
lemma hasProd_component (x : Idele K) :
    HasProd (fun v => ψ.component v (x v)) (ψ x) :=
  (Idele.hasProd_single x).map ψ ψ.continuous
lemma component_finsupp (x : Idele K) :
    Function.HasFiniteMulSupport (fun v => ψ.component v (x v)) := by
  change ∀ᶠ v in cofinite, ψ.component v (x v) = 1
  filter_upwards [Idele.eventually_single_le ψ.isOpen_ker, Idele.eventually_mem x]
    with v h hx using h hx
lemma finprod_component (x : Idele K) :
    ∏ᶠ v, ψ.component v (x v) = ψ x := by
  simpa only [tprod_eq_finprod (ψ.component_finsupp x)] using (ψ.hasProd_component x).tprod_eq
variable {ψ η : Hecke K}
lemma ext_uniformizer
    (h : ∀ᶠ v : FinPlace K in cofinite,
      ∃ x, v.ord x = 1 ∧ ψ.component (.fin v) x = η.component (.fin v) x) : ψ = η := by
  rw [← div_eq_one]
  suffices he : (ψ / η).ker = ⊤ from
    ext (fun _ => (ψ / η).mem_ker.mp <| he ▸ Subgroup.mem_top _)
  refine Idele.eq_top_of_uniformizers (ψ / η).isOpen_ker (ψ / η).le_ker_diag ?_
  filter_upwards [h] with v ⟨x,hx,h⟩
  refine ⟨x,hx, ?_⟩
  change (ψ/η).component _ x = 1
  simp [h]
lemma ext_euler (h : ∀ᶠ v in cofinite, ψ.euler v = η.euler v) : ψ = η := by
  apply ext_uniformizer
  filter_upwards [h, ψ.eventually_unramified, η.eventually_unramified] with v h hψ hη
  exact ⟨_, v.ord_uniformizer, (hψ.euler_eq.symm.trans h).trans hη.euler_eq⟩
end OAI.NumberTheory.Transcendence.Arith.CFT.Hecke
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.CFT.HeckeFinite ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.CFT.Hecke
open Place NumberField
variable {K : Type*} [Field K] [NumberField K] (ψ : Hecke K)
lemma finiteIndex_ker : ψ.ker.FiniteIndex :=
  Idele.finiteIndex ψ.isOpen_ker ψ.le_ker_diag
lemma orderOf_eq : orderOf ψ = ψ.ker.index :=
  (orderOf_toChar ψ).symm.trans (ψ.toChar.orderOf_eq ψ.finiteIndex_ker)
lemma orderOf_pos : 0 < orderOf ψ := by
  rw [orderOf_eq]
  exact Nat.pos_of_ne_zero ψ.finiteIndex_ker.index_ne_zero
lemma apply_pow_orderOf (x : Idele K) : ψ x ^ orderOf ψ = 1 := by
  rw [← pow_apply, pow_orderOf_eq_one, one_apply]
lemma norm_map_apply {k : Type*} [NormedField k] (i : qbar →+* k) (x : Idele K) :
    ‖i (ψ x)‖ = 1 := by
  apply pow_left_inj₀ (norm_nonneg _) zero_le_one ψ.orderOf_pos.ne' |>.mp
  rw [← norm_pow, ← map_pow, apply_pow_orderOf, map_one, norm_one, one_pow]
lemma norm_apply (x : Idele K) : ‖ψ x‖ = 1 :=
  ψ.norm_map_apply (RingHom.id _) x
@[simp] lemma norm_coe_apply (x : Idele K) : ‖(ψ x : ℂ)‖ = 1 :=
  ψ.norm_apply x
lemma norm_component (v : Place K) (x) : ‖ψ.component v x‖ = 1 :=
  ψ.norm_apply _
@[simp] lemma norm_coe_component (v : Place K) (x) : ‖(ψ.component v x : ℂ)‖ = 1 :=
  ψ.norm_component v x
lemma norm_euler_le (v : FinPlace K) : ‖ψ.euler v‖ ≤ 1 := by
  by_cases h : ψ.Unramified v <;> simp [euler, h]
open Infinity
lemma component_inf (v : InfinitePlace K) (x) :
    ψ.component (.inf v) x = if sign v x = 1 then 1 else ψ.parity v := by
  have h := sign_ker_le v (ψ.component (.inf v)).isOpen_ker
  rcases Int.units_eq_one_or (sign v x) with h' | h'
  · rw [if_pos h']; exact h h'
  have hr : v.IsReal := by
    by_contra hn
    have := sign_complex (InfinitePlace.not_isReal_iff_isComplex.mp hn) x
    simp [h'] at this
  rw [if_neg (by simp [h']), parity,
    ← div_eq_one_iff_eq ((ψ.component (.inf v)).ne_zero _), ← map_div]
  apply h
  rw [MonoidHom.mem_ker, map_div, sign_neg_one hr, h', div_self']
lemma parity_complex {v : InfinitePlace K} (h : v.IsComplex) : ψ.parity v = 1 := by
  rw [parity, component_inf, if_pos (sign_complex h _)]
end OAI.NumberTheory.Transcendence.Arith.CFT.Hecke
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Global ===
section
noncomputable section
open Filter MeasureTheory Set NumberField
open scoped Classical Topology
namespace OAI.NumberTheory.Transcendence.Arith
variable {K : Type*} [Field K] [NumberField K]
open Function
namespace RProd
open scoped RestrictedProduct
lemma continuous_tensor {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    {A : (i : ι) → Set (X i)} {M : Type*} [CommMonoid M] [TopologicalSpace M]
    [ContinuousMul M]
    (ha : ∀ i, IsOpen (A i)) (f : ∀ i, X i → M) (hc : ∀ i, Continuous (f i))
    (h : ∀ᶠ i in cofinite, ∀ x ∈ A i, f i x = 1) :
    Continuous (fun x : Πʳ i, [X i, A i] => ∏ᶠ i, f i (x i)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let S := {i | x i ∈ A i ∧ ∀ y ∈ A i, f i y = 1}
  have hs : Sᶜ.Finite := x.2.and h
  have nh : {y : Πʳ i, [X i, A i] | ∀ i ∈ S, y i ∈ A i} ∈ 𝓝 x :=
    (RestrictedProduct.isOpen_forall_imp_mem ha).mem_nhds fun i hi => hi.1
  have hf : Continuous (fun y : Πʳ i, [X i, A i] => ∏ i ∈ hs.toFinset, f i (y i)) :=
    continuous_finsetProd _ fun i _ => (hc i).comp (RestrictedProduct.continuous_eval i)
  refine hf.continuousAt.congr ?_
  filter_upwards [nh] with y hy
  refine (finprod_eq_prod_of_mulSupport_subset _ ?_).symm
  rw [hs.coe_toFinset]
  intro i hi his
  exact hi (his.2 _ (hy i his))
end RProd
namespace Adele
public instance : MeasurableSpace (Adele K) := borel _
public instance : BorelSpace (Adele K) := ⟨rfl⟩
lemma eventually_norm_le (x : Adele K) : ∀ᶠ v in cofinite, ‖x v‖ ≤ 1 := by
  filter_upwards [x.eventually_mem, Place.eventually_not_isInf] with v h hv
  exact (v.mem_subring _).mp h hv
public def height (x : Adele K) : ℝ := ∏ᶠ v, max 1 (Place.moduleCharacter v (x v))
lemma continuous_height : Continuous (height (K := K)) := by
  apply RProd.continuous_tensor Place.isOpen_subring (fun v x => max 1 (Place.moduleCharacter v x))
  · intro v; exact continuous_const.max v.continuous_moduleCharacter
  filter_upwards [Place.eventually_not_isInf] with v hv x hx
  exact max_eq_left (pow_le_one₀ (norm_nonneg x) ((v.mem_subring _).mp hx hv))
lemma finite_height (x : Adele K) :
    HasFiniteMulSupport (fun v => max 1 (Place.moduleCharacter v (x v))) :=
  show ∀ᶠ v in cofinite, max 1 (Place.moduleCharacter v (x v)) = 1 by
    filter_upwards [x.eventually_norm_le] with v hv
    exact max_eq_left (pow_le_one₀ (norm_nonneg _) hv)
lemma one_le_height (x : Adele K) : 1 ≤ x.height :=
  one_le_finprod (fun _ => le_max_left ..)
lemma height_pos (x : Adele K) : 0 < x.height :=
  zero_lt_one.trans_le x.one_le_height
end Adele
namespace Idele
public instance : MeasurableSpace (Idele K) := borel _
public instance : BorelSpace (Idele K) := ⟨rfl⟩
lemma eventually_norm_eq (t : Idele K) : ∀ᶠ v in cofinite, ‖(t v).val‖ = 1 := by
  filter_upwards [t.eventually_mem, Place.eventually_not_isInf] with v h hv
  exact (v.mem_subgroup _).mp h hv
lemma finite_moduleCharacter (t : Idele K) :
    HasFiniteMulSupport (fun v : Place K => v.moduleCharacter (t v)) :=
  show ∀ᶠ v : Place K in cofinite, v.moduleCharacter (t v) = 1 by
    filter_upwards [t.eventually_norm_eq] with v hv
    simp [Place.moduleCharacter_def, hv]
public def moduleCharacter : Idele K →* ℝ where
  toFun t := ∏ᶠ v : Place K, v.moduleCharacter (t v)
  map_one' := by
    change ∏ᶠ v : Place K, v.moduleCharacter 1 = 1
    simp
  map_mul' t u := by
    change ∏ᶠ v : Place K, v.moduleCharacter ((t v).val * (u v).val) = _
    simp_rw [map_mul]
    exact finprod_mul_distrib t.finite_moduleCharacter u.finite_moduleCharacter
lemma moduleCharacter_def (t : Idele K) :
    moduleCharacter t = ∏ᶠ v : Place K, v.moduleCharacter (t v) := rfl
lemma moduleCharacter_pos (t : Idele K) : 0 < moduleCharacter t :=
  lt_of_le_of_ne (finprod_nonneg fun _ => Place.moduleCharacter_nonneg ..)
    ((Group.isUnit t).map moduleCharacter).ne_zero.symm
lemma continuous_moduleCharacter : Continuous (moduleCharacter (K := K)) := by
  apply RProd.continuous_tensor Place.isOpen_subgroup
    (fun v x => v.moduleCharacter x)
  · intro v; exact v.continuous_moduleCharacter.comp Units.continuous_val
  filter_upwards [Place.eventually_not_isInf] with v hv x hx
  rw [Place.moduleCharacter_def, (v.mem_subgroup _).mp hx hv, one_pow]
@[simp] lemma moduleCharacter_diag (x : Kˣ) : moduleCharacter (diag x) = 1 := by
  simp_rw [moduleCharacter_def, diag_apply_val, Place.moduleCharacter_def, Place.norm_algebraMap]
  exact Place.finprod_abv_pow_deg x.ne_zero
@[simp] lemma moduleCharacter_single (v : Place K) (x : v.Completionˣ) :
    moduleCharacter (single v x) = v.moduleCharacter x := by
  rw [moduleCharacter_def, finprod_eq_single _ v, single_same]
  intro w h
  rw [single_ne h, Units.val_one, map_one]
public def CorrectVolume (μ : Measure (Idele K)) : Prop :=
  ∃ B : ∀ v : Place K, Set v.Completionˣ, (∀ v, IsCompact (B v)) ∧
    (∀ v, B v ∈ 𝓝 1) ∧ (∀ᶠ v in cofinite, B v = v.subgroup) ∧
    μ {x | ∀ v, x v ∈ B v} = ∏ᶠ v : Place K, v.dmul (B v)
public def dmul (K : Type*) [Field K] [NumberField K] : Measure (Idele K) :=
  if h : ∃ μ : Measure (Idele K), μ.IsHaarMeasure ∧ CorrectVolume μ
  then h.choose else Measure.haar
public instance : (dmul K).IsHaarMeasure := by
  unfold dmul
  split
  · next h => exact h.choose_spec.1
  · infer_instance
variable (K) in
public def fund : Set (Idele K) :=
  Classical.epsilon fun s => IsFundamentalDomain ((diag (K := K)).range) s (dmul K)
variable (K) in
public def classSlice : Measure (Idele K) :=
  (dmul K).restrict (fund K)
public instance : SigmaFinite (classSlice K) := by
  unfold classSlice
  infer_instance
public def periodize {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (f : Idele K → E) (t : Idele K) : E :=
  ∑' x : Kˣ, f (t * diag x)
end Idele
namespace Thesis
variable (K) in
public abbrev Tests := ∀ v : Place K, v.Completion → ℂ
public def tensor {M : Type*} [CommMonoid M]
    (f : ∀ v : Place K, v.Completion → M) (x : Adele K) : M :=
  ∏ᶠ v, f v (x v)
public def tensorMul {M : Type*} [CommMonoid M]
    (f : ∀ v : Place K, v.Completionˣ → M) (t : Idele K) : M :=
  ∏ᶠ v, f v (t v)
public structure Test (f : Tests K) : Prop where
  each : ∀ v : Place K, v.Test (f v)
  basic : ∀ᶠ v in cofinite, f v = v.basic
public def hat (f : Tests K) : Tests K :=
  fun v => v.fourier (f v)
public def dilate (f : Tests K) (t : Idele K) : Tests K :=
  fun v x => f v ((t v).val * x)
lemma tensor_dilate (f : Tests K) (t : Idele K) (x : Adele K) :
    tensor (dilate f t) x = tensor f (t.toAdele * x) := rfl
variable {f : Tests K}
lemma Test.eventually_one (hf : Test f) :
    ∀ᶠ v : Place K in cofinite, ∀ x ∈ v.subring, f v x = 1 := by
  filter_upwards [hf.basic, Place.eventually_not_isInf] with v hv hv' x hx
  rw [hv]
  exact Place.basic_eq_one _ ((v.mem_subring _).mp hx hv')
lemma Test.finite (hf : Test f) (x : Adele K) :
    HasFiniteMulSupport (fun v => f v (x v)) :=
  show ∀ᶠ v in cofinite, f v (x v) = 1 by
    filter_upwards [hf.eventually_one, x.eventually_mem] with v hv hx
    exact hv _ hx
lemma Test.continuous (hf : Test f) : Continuous (tensor f) :=
  RProd.continuous_tensor Place.isOpen_subring f (fun v => (hf.each v).continuous) hf.eventually_one
lemma Test.dilate (hf : Test f) (t : Idele K) : Test (Thesis.dilate f t) where
  each v := (hf.each v).dilate (t v)
  basic := by
    filter_upwards [hf.basic, t.eventually_norm_eq] with v hv ht
    funext x
    rw [Thesis.dilate, hv, Place.basic_dilate _ ht]
public def theta (f : Tests K) (t : Idele K) : ℂ :=
  ∑' x : K, tensor f (t.toAdele * algebraMap K (Adele K) x)
end Thesis
namespace Thesis
public def unitOf {F : Type*} [GroupWithZero F] (x : F) : Fˣ :=
  if h : x ≠ 0 then Units.mk0 x h else 1
@[simp] lemma unitOf_val {F : Type*} [GroupWithZero F] (x : Fˣ) :
    unitOf x.val = x := by
  rw [unitOf, dif_pos x.ne_zero]; exact Units.ext rfl
lemma val_unitOf {F : Type*} [GroupWithZero F] {x : F} (hx : x ≠ 0) :
    (unitOf x).val = x := by
  rw [unitOf, dif_pos hx]; rfl
lemma continuousAt_unitOf {F : Type*} [NormedField F] {x : F} (hx : x ≠ 0) :
    ContinuousAt unitOf x := by
  rw [Units.isEmbedding_val₀.isInducing.continuousAt_iff]
  exact continuousAt_id.congr (by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact (val_unitOf hy).symm)
end Thesis
open Thesis
namespace CFT
public def Char.unitTest (v : Place K) (χ : Char v.Completionˣ) (x : v.Completion) : ℂ :=
  if ‖x‖ = 1 then (χ (unitOf x) : ℂ) else 0
lemma Char.unitTest_val (v : Place K) (χ : Char v.Completionˣ) (x : v.Completionˣ) :
    χ.unitTest v x = if ‖x.val‖ = 1 then (χ x : ℂ) else 0 := by simp [unitTest]
lemma Char.test_unitTest (v : FinPlace K) (χ : Char (Place.fin v).Completionˣ) :
    (Place.fin v).Test (χ.unitTest (Place.fin v)) := by
  constructor
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases hx : ‖x‖ = 1
    · have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by simp [hx])
      have ho : IsOpen (Metric.sphere (0 : (Place.fin v).Completion) 1) :=
        IsUltrametricDist.isOpen_sphere _ one_ne_zero
      filter_upwards [ho.mem_nhds (x := x) (by simpa),
        (continuousAt_unitOf hx0).eventually
          (χ.locallyConstant.eventually_eq (unitOf x))] with y hy hχ
      simp [unitTest,hx,show ‖y‖ = 1 by simpa using hy,hχ]
    filter_upwards [continuous_norm.continuousAt.eventually (eventually_ne_nhds hx)]
      with y hy
    simp [unitTest,hx,hy]
  · refine .of_support_subset_isCompact (isCompact_sphere 0 1) ?_
    intro x hx
    by_contra hn
    exact hx (if_neg (by simpa using hn))
namespace Hecke
variable (ψ : Hecke K)
public def zetaTwist (s : ℂ) : Idele K →* ℂ where
  toFun t := (ψ t : ℂ) * (Idele.moduleCharacter t : ℂ)^s
  map_one' := by simp
  map_mul' t u := by
    rw [map_mul, map_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg
      (Idele.moduleCharacter_pos _).le (Idele.moduleCharacter_pos _).le]
    exact mul_mul_mul_comm (ψ t : ℂ) (ψ u : ℂ) _ _
lemma zetaTwist_apply (s : ℂ) (t) :
    ψ.zetaTwist s t = (ψ t : ℂ) * (Idele.moduleCharacter t : ℂ)^s := rfl
lemma continuous_zetaTwist (s : ℂ) : Continuous (ψ.zetaTwist s) :=
  (continuous_subtype_val.comp ψ.continuous).mul
    ((Complex.continuous_ofReal.comp Idele.continuous_moduleCharacter).cpow continuous_const
      (fun t => Complex.ofReal_mem_slitPlane.mpr (Idele.moduleCharacter_pos t)))
@[simp] lemma zetaTwist_diag (s) (x : Kˣ) : ψ.zetaTwist s (Idele.diag x) = 1 := by
  simp [zetaTwist_apply]
public def localTwist (v : Place K) (s : ℂ) : v.Completionˣ →* ℂ :=
  (ψ.zetaTwist s).comp (Idele.single v)
lemma localTwist_apply (v : Place K) (s) (x) :
    ψ.localTwist v s x = (ψ.component v x : ℂ) * (v.moduleCharacter x : ℂ)^s := by
  rw [localTwist, MonoidHom.comp_apply, zetaTwist_apply, Idele.moduleCharacter_single]
  rfl
lemma continuous_localTwist (v : Place K) (s : ℂ) :
    Continuous (ψ.localTwist v s) :=
  (ψ.continuous_zetaTwist s).comp (Idele.continuous_single v)
public def localZeta (v : Place K) (f : v.Completion → ℂ) (s : ℂ) : ℂ :=
  ∫ x : v.Completionˣ, f x * ψ.localTwist v s x ∂v.dmul
public def thetaZeta (f : Tests K) (s : ℂ) : ℂ :=
  ∫ t : Idele K, theta f t * ψ.zetaTwist s t ∂Idele.classSlice K
end Hecke
end CFT
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.L ===
section
noncomputable section
open Filter MeasureTheory Set NumberField
open scoped Classical Topology
namespace OAI.NumberTheory.Transcendence.Arith
universe u
variable {K : Type u} [Field K] [NumberField K]
namespace CFT.Hecke
variable (ψ : Hecke K) (S : Finset (FinPlace K))
public def eulerDen (v : FinPlace K) (s : ℂ) : ℂ :=
  1 - (ψ.euler v : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)
public structure IsL (f : ℂ → ℂ) : Prop where
  nf : MeromorphicNFOn f univ
  euler : ∀ s : ℂ, 1 < s.re →
    HasProd (fun v => if v ∈ S then 1 else (ψ.eulerDen v s)⁻¹) (f s)
public def L : ℂ → ℂ :=
  if h : ∃ f, ψ.IsL S f then h.choose else 0
public structure LProperties : Prop where
  isL (S : Finset (FinPlace K)) : ψ.IsL S (ψ.L S)
  excise (S : Finset (FinPlace K)) (s : ℂ) : ψ.L S s = ψ.L ∅ s * ∏ v ∈ S, ψ.eulerDen v s
  analytic (S : Finset (FinPlace K)) (s : ℂ) : (ψ = 1 → s ≠ 1) → AnalyticAt ℂ (ψ.L S) s
  ne (S : Finset (FinPlace K)) (s : ℂ) : 1 < s.re → ψ.L S s ≠ 0
  order (S : Finset (FinPlace K)) : meromorphicOrderAt (ψ.L S) 1 = if ψ = 1 then ((-1 : ℤ) : WithTop ℤ) else 0
  ne_special [IsTotallyReal K] (n : ℤ) :
    n ≤ 0 → (∀ v, ψ.parity v = (-1)^(1-n)) → ψ.L ∅ n ≠ 0
  den_ne (v : FinPlace K) (s : ℂ) : s.re ≠ 0 → ψ.eulerDen v s ≠ 0
lemma eulerDen_zero (v) : ψ.eulerDen v 0 = 1 - (ψ.euler v : ℂ) := by
  simp [eulerDen]
lemma analyticAt_eulerDen (v : FinPlace K) (s : ℂ) : AnalyticAt ℂ (ψ.eulerDen v) s := by
  have h : (v.asIdeal.absNorm : ℂ) ≠ 0 := by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
  unfold eulerDen
  simp_rw [Complex.cpow_def_of_ne_zero h]
  fun_prop
lemma eulerDen_order_zero (v : FinPlace K) :
    meromorphicOrderAt (ψ.eulerDen v) 0 = if ψ.euler v = 1 then 1 else 0 := by
  have ha := ψ.analyticAt_eulerDen v 0
  split
  · next h =>
    have h0 : ψ.eulerDen v 0 = 0 := by simp [eulerDen_zero, h]
    have hq : 1 < v.asIdeal.absNorm := HeightOneSpectrum.one_lt_absNorm v
    have hq0 : (v.asIdeal.absNorm : ℂ) ≠ 0 := by exact_mod_cast (ne_zero_of_lt hq)
    have hd : HasDerivAt (ψ.eulerDen v) (Complex.log v.asIdeal.absNorm) 0 := by
      unfold eulerDen
      simp_rw [Complex.cpow_def_of_ne_zero hq0, h]
      simpa using ((((hasDerivAt_id' (0:ℂ)).neg).const_mul
        (Complex.log v.asIdeal.absNorm)).cexp.const_sub 1)
    have hd' : deriv (ψ.eulerDen v) 0 ≠ 0 := by
      rw [hd.deriv, ← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity)]
      exact_mod_cast (Real.log_pos (show 1 < (v.asIdeal.absNorm:ℝ) by exact_mod_cast hq)).ne'
    rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h0 hd']
    simp
  · next h =>
    apply ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
    rw [eulerDen_zero]
    intro he
    exact h (Subtype.ext (sub_eq_zero.mp he).symm)
end CFT.Hecke
public class Thesis.LTheory : Prop where
  properties : ∀ {K : Type u} [Field K] [NumberField K] (ψ : CFT.Hecke K), ψ.LProperties
namespace CFT.Hecke
variable [Thesis.LTheory.{u}] (ψ : Hecke K) (S : Finset (FinPlace K))
lemma L_properties : ψ.LProperties := Thesis.LTheory.properties _
lemma isL_L : ψ.IsL S (ψ.L S) := ψ.L_properties.isL S
lemma L_meromorphicNFOn : MeromorphicNFOn (ψ.L S) univ :=
  (ψ.isL_L S).nf
lemma L_meromorphicNFAt (s) : MeromorphicNFAt (ψ.L S) s :=
  ψ.L_meromorphicNFOn S (mem_univ _)
lemma L_meromorphicAt (s) : MeromorphicAt (ψ.L S) s :=
  (ψ.L_meromorphicNFAt S s).meromorphicAt
lemma L_meromorphicOn : MeromorphicOn (ψ.L S) univ :=
  fun s _ => ψ.L_meromorphicAt S s
lemma L_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v => if v ∈ S then 1 else (ψ.eulerDen v s)⁻¹) (ψ.L S s) :=
  (ψ.isL_L S).euler s hs
lemma L_empty_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v => (ψ.eulerDen v s)⁻¹) (ψ.L ∅ s) := by
  simpa using ψ.L_hasProd ∅ hs
lemma L_excision (s) : ψ.L S s = ψ.L ∅ s * ∏ v ∈ S, ψ.eulerDen v s :=
  ψ.L_properties.excise S s
lemma L_excision_of_subset {S T : Finset (FinPlace K)} (h : S ⊆ T) (s) :
    ψ.L T s = ψ.L S s * ∏ v ∈ T \ S, ψ.eulerDen v s := by
  rw [L_excision ψ T, L_excision ψ S, mul_assoc, ← Finset.prod_sdiff h]
  ac_rfl
lemma L_analyticAt {s} (h : ψ = 1 → s ≠ 1) : AnalyticAt ℂ (ψ.L S) s :=
  ψ.L_properties.analytic S s h
lemma L_ne_zero {s : ℂ} (hs : 1 < s.re) : ψ.L S s ≠ 0 :=
  ψ.L_properties.ne S s hs
lemma L_order_one : meromorphicOrderAt (ψ.L S) 1 = if ψ = 1 then ((-1 : ℤ) : WithTop ℤ) else 0 :=
  ψ.L_properties.order S
lemma eulerDen_ne_zero (v) {s : ℂ} (hs : s.re ≠ 0) : ψ.eulerDen v s ≠ 0 :=
  ψ.L_properties.den_ne v s hs
lemma L_empty_ne_zero [IsTotallyReal K] {n : ℤ} (hn : n ≤ 0)
    (h : ∀ v, ψ.parity v = (-1)^(1-n)) : ψ.L ∅ n ≠ 0 :=
  ψ.L_properties.ne_special n hn h
lemma L_neg_ne_zero [IsTotallyReal K] {n : ℤ} (hn : n < 0)
    (h : ∀ v, ψ.parity v = (-1)^(1-n)) : ψ.L S n ≠ 0 := by
  rw [L_excision]
  refine mul_ne_zero (ψ.L_empty_ne_zero hn.le h) ?_
  refine Finset.prod_ne_zero_iff.mpr fun v _ => ψ.eulerDen_ne_zero v ?_
  simpa using hn.ne
lemma L_empty_zero_ne_zero [IsTotallyReal K] (h : ∀ v, ψ.parity v = -1) :
    ψ.L ∅ 0 ≠ 0 := by
  simpa using ψ.L_empty_ne_zero (n := 0) le_rfl (by simpa using h)
lemma L_order_zero [IsTotallyReal K] (h : ∀ v, ψ.parity v = -1) :
    meromorphicOrderAt (ψ.L S) 0 = ∑ v ∈ S, if ψ.euler v = 1 then 1 else 0 := by
  have ho := (ψ.L_meromorphicNFAt ∅ 0).meromorphicOrderAt_eq_zero_iff.mpr
    (ψ.L_empty_zero_ne_zero h)
  have eq : ψ.L S = ψ.L ∅ * ∏ v ∈ S, ψ.eulerDen v := by
    ext s
    rw [ψ.L_excision S, Pi.mul_apply, Finset.prod_apply]
  have hm : ∀ v ∈ S, MeromorphicAt (ψ.eulerDen v) 0 :=
    fun v _ => (ψ.analyticAt_eulerDen v 0).meromorphicAt
  rw [eq, meromorphicOrderAt_mul (ψ.L_meromorphicAt ∅ 0) (.prod hm), ho,
    zero_add, meromorphicOrderAt_prod hm]
  simp_rw [eulerDen_order_zero]
end CFT.Hecke
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Trivial ===
section
section
open NumberField
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.CFT
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable [Thesis.LTheory.{0}] (K : Type) [Field K] [NumberField K]
open OAI.NumberTheory.Transcendence.Artin in
theorem trivialL_eq_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    (1 : Hecke K).L ∅ s = dedekindZeta K s := by
  refine ((1 : Hecke K).L_empty_hasProd hs).unique ?_
  simpa [Hecke.eulerDen, Dedekind.weight] using Dedekind.euler K hs
theorem exists_of_trivialL : ∃ g, IsContinuation K g := by
  let ψ : Hecke K := 1
  let f := (· - 1) * ψ.L ∅
  let g := toMeromorphicNFOn f Set.univ
  have ha (s : ℂ) : AnalyticAt ℂ (· - 1) s := by fun_prop
  have hf : MeromorphicOn f Set.univ :=
    fun s _ => (ha s).meromorphicAt.mul (ψ.L_meromorphicAt ∅ s)
  have hf' (s : ℂ) (hs : s ≠ 1) : AnalyticAt ℂ f s :=
    (ha s).mul (ψ.L_analyticAt ∅ (fun _ => hs))
  have hg (s : ℂ) : MeromorphicNFAt g s :=
    meromorphicNFOn_toMeromorphicNFOn f _ (Set.mem_univ s)
  have ho : meromorphicOrderAt g 1 = 0 := by
    rw [meromorphicOrderAt_toMeromorphicNFOn hf (Set.mem_univ 1),
      meromorphicOrderAt_mul (ha 1).meromorphicAt (ψ.L_meromorphicAt ∅ 1),
      meromorphicOrderAt_id_sub_const, ψ.L_order_one, if_pos (show ψ = 1 from rfl)]
    norm_num
  refine ⟨g, ?_, (hg 1).meromorphicOrderAt_eq_zero_iff.mp ho, ?_⟩
  · intro s
    refine ((hg s).meromorphicOrderAt_nonneg_iff_analyticAt.mp ?_).differentiableAt
    by_cases hs : s = 1
    · rw [hs, ho]
    · rw [meromorphicOrderAt_toMeromorphicNFOn hf (Set.mem_univ s)]
      exact (hf' s hs).meromorphicOrderAt_nonneg
  · intro s hs
    have ne : s ≠ 1 := by rintro rfl; simp at hs
    rw [← trivialL_eq_dedekindZeta K hs]
    change toMeromorphicNFOn f Set.univ s = f s
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hf (Set.mem_univ s),
      toMeromorphicNFAt_eq_self.mpr (hf' s ne).meromorphicNFAt]
variable {K}
theorem IsContinuation.meromorphicZeta_eq_L {g : ℂ → ℂ} (hg : IsContinuation K g) :
    meromorphicZeta g = (1 : Hecke K).L ∅ := by
  let ψ : Hecke K := 1
  funext s
  exact Thesis.mero_eval (hg.meromorphicNFAt s) (ψ.L_meromorphicNFAt ∅ s)
    (hg.meromorphic_unique (ψ.L_meromorphicOn ∅)
      (fun _ hs => trivialL_eq_dedekindZeta K hs) s)
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.LocalHaar ===
section
noncomputable section
open Filter MeasureTheory Set NumberField
open scoped Classical Topology
namespace OAI.NumberTheory.Transcendence.Arith.Place
variable {K : Type*} [Field K] [NumberField K]
open scoped Pointwise NNReal ENNReal
open Metric Thesis
lemma dx_fin_closedBall_one (v : FinPlace K) :
    (fin v).dx (closedBall 0 1) =
      v.asIdeal.absNorm * (fin v).dx (ball 0 1) := by
  let : v.asIdeal.IsMaximal := v.isMaximal
  let : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
  choose r hr using (Ideal.Quotient.mk_surjective (I := v.asIdeal))
  let j (a : 𝓞 K) := algebraMap K (fin v).Completion (a : K)
  have hdist (a b : 𝓞 K) :
      dist (j a) (j b) < 1 ↔ Ideal.Quotient.mk v.asIdeal a = Ideal.Quotient.mk v.asIdeal b := by
    rw [Ideal.Quotient.eq, ← FinPlace.abv_lt_one_iff]
    simp [j, dist_eq_norm, ← map_sub]
  have d : Pairwise (Function.onFun Disjoint (fun i => ball (j (r i)) 1)) := by
    intro i k ne
    refine disjoint_left.mpr fun x h h' => ne ?_
    have e := (hdist (r i) (r k)).mp ((IsUltrametricDist.dist_triangle_max _ x _).trans_lt
      (max_lt (by rw [dist_comm]; exact h) h'))
    rwa [hr,hr] at e
  have cover : closedBall 0 1 = ⋃ i, ball (j (r i)) 1 := by
    ext x
    rw [mem_closedBall, mem_iUnion]
    constructor
    · intro hx
      rw [dist_zero_right] at hx
      obtain ⟨a,ha⟩ := v.approx_integer x hx zero_lt_one
      refine ⟨Ideal.Quotient.mk v.asIdeal a, (IsUltrametricDist.dist_triangle_max x (j a) _).trans_lt
        (max_lt (by rw [dist_comm, dist_eq_norm]; exact ha)
          ((hdist ..).mpr (hr _).symm))⟩
    · rintro ⟨i,hi⟩
      refine (IsUltrametricDist.dist_triangle_max x (j (r i)) _).trans (max_le (le_of_lt hi) ?_)
      simpa [j] using v.abv_le_one (r i)
  rw [cover, measure_iUnion d (fun i => measurableSet_ball)]
  have vol (x) : (fin v).dx (ball x 1) = (fin v).dx (ball 0 1) := by
    rw [← vadd_ball_zero 1 x, measure_vadd]
  simp_rw [show ∀ i, _ from fun i => vol (j (r i))]
  let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  rfl
variable (v : Place K)
lemma distrib_eq (a : v.Completionˣ) :
    (distribHaarChar v.Completion a : ℝ≥0∞) =
      v.dx (ball 0 ‖a.val‖) / v.dx (ball 0 1) := by
  rw [distribHaarChar_eq_div (measure_ball_pos v.dx 0 zero_lt_one).ne'
    measure_ball_lt_top.ne, Units.smul_def, smul_unitBall a.ne_zero]
private lemma distrib_real_of {a : v.Completionˣ} (r : ℝ) (hr : 0 ≤ r)
    (h : v.dx (ball 0 ‖a.val‖) = ENNReal.ofReal r * v.dx (ball 0 1)) :
    (distribHaarChar v.Completion a : ℝ) = r := by
  rw [← ENNReal.coe_toReal]
  rw [distrib_eq, h, ENNReal.mul_div_cancel_right (measure_ball_pos _ _ zero_lt_one).ne'
    measure_ball_lt_top.ne, ENNReal.toReal_ofReal hr]
private lemma distrib_step (w : FinPlace K) (a : (fin w).Completionˣ) (ha : ‖a.val‖ = w.step) :
    (distribHaarChar (fin w).Completion a : ℝ) = w.step ^ w.deg := by
  rw [w.step_pow_deg]
  apply distrib_real_of _ _ (by positivity)
  have heq : ball (0 : (fin w).Completion) w.step = closedBall 0 1 := by
    ext x; simpa using w.norm_lt_step_iff x
  rw [ha, heq, dx_fin_closedBall_one, ENNReal.ofReal_natCast]
lemma distribHaarChar_eq (a : v.Completionˣ) :
    (distribHaarChar v.Completion a : ℝ) = v.moduleCharacter a := by
  cases v with
  | inf w =>
    apply distrib_real_of _ _ ((inf w).moduleCharacter_nonneg _)
    rw [Measure.addHaar_ball _ _ (norm_nonneg _), Infinity.finrank]
    rfl
  | fin w =>
    obtain ⟨n,hn⟩ := w.norm_eq_step a.ne_zero
    obtain ⟨b,hb⟩ := w.ord_surjective (-1)
    have hb' : ‖b.val‖ = w.step := by rw [w.norm_eq, hb, neg_neg, zpow_one]
    have e : distribHaarChar (fin w).Completion a = distribHaarChar (fin w).Completion (b^n) := by
      apply ENNReal.coe_injective
      rw [distrib_eq, distrib_eq, Units.val_zpow_eq_zpow_val, norm_zpow, hb', hn]
    rw [e, map_zpow, NNReal.coe_zpow, distrib_step _ _ hb', moduleCharacter_def, hn, deg_fin,
      ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
lemma dx_smul (a : v.Completionˣ) (s : Set v.Completion) :
    v.dx (a • s) = ENNReal.ofReal (v.moduleCharacter a) * v.dx s := by
  rw [← distribHaarChar_mul, ← distribHaarChar_eq, ENNReal.ofReal_coe_nnreal]
lemma map_mul_dx (a : v.Completionˣ) :
    Measure.map (fun x => a.val * x) v.dx =
      ENNReal.ofReal ((v.moduleCharacter a)⁻¹) • v.dx := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs]
  change v.dx ((a • ·) ⁻¹' s) = _
  rw [preimage_smul, dx_smul, Units.val_inv_eq_inv_val, map_inv₀]
  rfl
lemma integral_mul_dx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : v.Completionˣ) (f : v.Completion → E) :
    ∫ x, f (a.val * x) ∂v.dx = (v.moduleCharacter a)⁻¹ • ∫ x, f x ∂v.dx := by
  have he : MeasurableEmbedding (a.val * ·) :=
    (Homeomorph.mulLeft₀ _ a.ne_zero).measurableEmbedding
  rw [← he.integral_map, map_mul_dx, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_pos.mpr (v.moduleCharacter_pos _)).le]
lemma fourier_dilate (f : v.Completion → ℂ) (a : v.Completionˣ) (x) :
    v.fourier (fun y => f (a.val * y)) x =
      ((v.moduleCharacter a : ℝ) : ℂ)⁻¹ * v.fourier f (a.val⁻¹ * x) := by
  unfold fourier
  rw [← Complex.ofReal_inv, ← Complex.real_smul, ← integral_mul_dx]
  congr 1
  funext y
  rw [mul_mul_mul_comm, inv_mul_cancel₀ a.ne_zero, one_mul]
lemma measurableEmbedding_val : MeasurableEmbedding (Units.val : v.Completionˣ → _) :=
  Units.isOpenEmbedding_val.measurableEmbedding
public def unitsDx : Measure v.Completionˣ := v.dx.comap Units.val
lemma map_unitsDx : v.unitsDx.map Units.val = v.dx := by
  rw [unitsDx, v.measurableEmbedding_val.map_comap]
  apply Measure.restrict_eq_self_of_ae_mem
  filter_upwards [show ∀ᵐ x ∂v.dx, x ≠ 0 by simp [ae_iff]] with x hx
  exact ⟨Units.mk0 x hx, rfl⟩
lemma map_mul_unitsDx (a : v.Completionˣ) :
    v.unitsDx.map (a * ·) = ENNReal.ofReal ((v.moduleCharacter a)⁻¹) • v.unitsDx := by
  have h := v.measurableEmbedding_val
  apply h.map_injective
  rw [Measure.map_smul, map_unitsDx, ← map_mul_dx]
  conv_rhs =>
    rw [← map_unitsDx, Measure.map_map (by fun_prop) h.measurable]
  rw [Measure.map_map h.measurable (by fun_prop)]
  rfl
public instance : v.unitsDx.IsOpenPosMeasure :=
  Measure.IsOpenPosMeasure.comap _ Units.isOpenEmbedding_val
public instance : IsFiniteMeasureOnCompacts v.unitsDx := by
  constructor
  intro s hs
  rw [unitsDx, v.measurableEmbedding_val.comap_apply]
  exact (hs.image Units.continuous_val).measure_lt_top
private def weightDmul (a : v.Completionˣ) : ℝ≥0∞ :=
  ENNReal.ofReal ((v.moduleCharacter a)⁻¹)
private lemma densityDmul_def :
    v.densityDmul = v.unitsDx.withDensity v.weightDmul := rfl
private lemma weightDmul_pos (a) : 0 < v.weightDmul a :=
  ENNReal.ofReal_pos.mpr (inv_pos.mpr (v.moduleCharacter_pos _))
private lemma weightDmul_fin (a) : v.weightDmul a < ∞ := ENNReal.ofReal_lt_top
private lemma weightDmul_mul (a b) :
    v.weightDmul (a*b) = v.weightDmul a * v.weightDmul b := by
  rw [weightDmul, Units.val_mul, map_mul, mul_inv,
    ENNReal.ofReal_mul (inv_pos.mpr (v.moduleCharacter_pos _)).le]
  rfl
lemma continuous_inv_moduleCharacter :
    Continuous (fun a : v.Completionˣ => (v.moduleCharacter a)⁻¹) :=
  Continuous.inv₀ (v.continuous_moduleCharacter.comp Units.continuous_val) (fun a => (v.moduleCharacter_pos a).ne')
private lemma weightDmul_measurable : Measurable v.weightDmul :=
  (ENNReal.continuous_ofReal.comp v.continuous_inv_moduleCharacter).measurable
public instance : v.densityDmul.IsHaarMeasure := by
  rw [densityDmul_def]
  have : IsLocallyFiniteMeasure (v.unitsDx.withDensity v.weightDmul) :=
    IsLocallyFiniteMeasure.withDensity_ofReal v.continuous_inv_moduleCharacter
  have : (v.unitsDx.withDensity v.weightDmul).IsOpenPosMeasure :=
    (withDensity_absolutelyContinuous' v.weightDmul_measurable.aemeasurable
      (Eventually.of_forall fun a => (v.weightDmul_pos a).ne')).isOpenPosMeasure
  refine { map_mul_left_eq_self := fun a => ?_ }
  ext s hs
  have hm : Measurable (a * ·) := by fun_prop
  rw [Measure.map_apply hm hs, withDensity_apply _ (hm hs), withDensity_apply _ hs]
  apply (ENNReal.mul_right_inj (v.weightDmul_pos a).ne' (v.weightDmul_fin a).ne).mp
  have h := setLIntegral_map (μ := v.unitsDx) hs v.weightDmul_measurable hm
  simp_rw [map_mul_unitsDx, Measure.restrict_smul, lintegral_smul_measure, weightDmul_mul] at h
  rw [lintegral_const_mul' _ _ (v.weightDmul_fin _).ne] at h
  exact h.symm
lemma dmul_of_isInf (hv : v.IsInf) : v.dmul = v.densityDmul := by
  rw [dmul, if_pos hv, if_pos (inferInstance : v.densityDmul.IsHaarMeasure)]
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma weightDmul_toReal (a) :
    (v.weightDmul a).toReal = (v.moduleCharacter a.val)⁻¹ :=
  ENNReal.toReal_ofReal (inv_pos.mpr (v.moduleCharacter_pos a)).le
lemma dmul_transfer (hv : v.IsInf)
    (f : v.Completionˣ → E) (g : v.Completion → E)
    (h : ∀ x : v.Completionˣ, (v.moduleCharacter x)⁻¹ • f x = g x) :
    (Integrable f v.dmul ↔ Integrable g v.dx) ∧
    ∫ x, f x ∂v.dmul = ∫ x, g x ∂v.dx := by
  rw [dmul_of_isInf v hv, densityDmul_def, ← map_unitsDx,
    v.measurableEmbedding_val.integral_map, v.measurableEmbedding_val.integrable_map_iff,
    integrable_withDensity_iff_integrable_smul' v.weightDmul_measurable
      (Eventually.of_forall v.weightDmul_fin),
    integral_withDensity_eq_integral_toReal_smul v.weightDmul_measurable
      (Eventually.of_forall v.weightDmul_fin)]
  simp [weightDmul_toReal,h,Function.comp_def]
end
lemma dmul_unitOf (hv : v.IsInf) (f : v.Completionˣ → ℂ) :
    (Integrable f v.dmul ↔ Integrable (fun x => f (unitOf x) / v.moduleCharacter x) v.dx) ∧
    ∫ x, f x ∂v.dmul = ∫ x, f (unitOf x) / v.moduleCharacter x ∂v.dx := by
  apply dmul_transfer v hv
  intro x
  rw [Complex.real_smul, Complex.ofReal_inv, unitOf_val, div_eq_inv_mul]
private lemma scaled_volume {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Set α) (h₀ : 0 < μ s) (h₁ : μ s < ∞) :
    (ENNReal.ofReal (positiveOrOne ((μ.real s)⁻¹)) • μ) s = 1 := by
  have hp := ENNReal.toReal_pos h₀.ne' h₁.ne
  rw [Measure.smul_apply, smul_eq_mul, measureReal_def, positiveOrOne, if_pos (inv_pos.mpr hp),
    ENNReal.ofReal_inv_of_pos hp, ENNReal.ofReal_toReal h₁.ne, ENNReal.inv_mul_cancel h₀.ne' h₁.ne]
lemma dmul_units (w : FinPlace K) :
    (fin w).dmul ((fin w).subgroup : Set _) = 1 := by
  have hv := not_isInf_fin w
  have e : {x : (fin w).Completionˣ | ‖x.val‖ = 1} = ((fin w).subgroup : Set _) := by
    ext; simp
  rw [dmul, if_neg hv, e]
  exact scaled_volume _ _
    ((fin w).isOpen_subgroup.measure_pos _ ⟨1, Subgroup.one_mem _⟩)
    (((fin w).isCompact_subgroup hv).measure_lt_top)
namespace Infinity
variable {w : InfinitePlace K}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
omit [NumberField K] in
lemma degReal (hw : w.IsReal) : (inf w).deg = 1 :=
  InfinitePlace.mult_isReal ⟨w,hw⟩
omit [NumberField K] in
lemma degComplex (hw : w.IsComplex) : (inf w).deg = 2 :=
  InfinitePlace.mult_isComplex ⟨w,hw⟩
lemma moduleReal (hw : w.IsReal) (x) :
    (inf w).moduleCharacter x = |equivReal hw x| := by
  rw [moduleCharacter_def, degReal hw, pow_one, ← Real.norm_eq_abs, norm_equivReal]
lemma moduleComplex (hw : w.IsComplex) (x) :
    (inf w).moduleCharacter x = ‖equivComplex hw x‖^2 := by
  rw [moduleCharacter_def, degComplex hw, norm_equivComplex]
lemma integral_dx_real (hw : w.IsReal) (f : (inf w).Completion → E) :
    ∫ x, f x ∂(inf w).dx = ∫ x, f ((equivReal hw).symm x) := by
  rw [dx_real hw]
  let e := (equivReal hw).symm.toLinearEquiv.toContinuousLinearEquiv.toHomeomorph
  exact e.measurableEmbedding.integral_map f
lemma integral_dx_complex (hw : w.IsComplex) (f : (inf w).Completion → E) :
    ∫ x, f x ∂(inf w).dx = (2 : ℝ) • ∫ x, f ((equivComplex hw).symm x) := by
  rw [dx_complex hw]
  have he : MeasurableEmbedding (equivComplex hw).symm :=
    (equivComplex hw).symm.toLinearEquiv.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  rw [he.integral_map, integral_smul_measure]
  simp
lemma dmul_real (hw : w.IsReal)
    (f : (inf w).Completionˣ → ℂ) (g : ℝ → ℂ)
    (h : ∀ x : (inf w).Completionˣ, f x / (|equivReal hw x| : ℝ) = g (equivReal hw x)) :
    (Integrable f (inf w).dmul ↔ Integrable g) ∧
    ∫ x, f x ∂(inf w).dmul = ∫ x, g x := by
  obtain ⟨hi,he⟩ := dmul_transfer (inf w) rfl f (fun x => g (equivReal hw x)) (by
    intro x
    rw [←h, moduleReal hw, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul])
  refine ⟨hi.trans ?_, he.trans ?_⟩
  · have emb : MeasurableEmbedding (equivReal hw).symm :=
      (equivReal hw).symm.toLinearEquiv.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    rw [dx_real hw, emb.integrable_map_iff]
    simp [Function.comp_def]
  · rw [integral_dx_real hw]; simp
lemma dmul_complex (hw : w.IsComplex)
    (f : (inf w).Completionˣ → ℂ) (g : ℂ → ℂ)
    (h : ∀ x : (inf w).Completionˣ,
      f x / (‖equivComplex hw x‖^2 : ℝ) = g (equivComplex hw x)) :
    (Integrable f (inf w).dmul ↔ Integrable g) ∧
    ∫ x, f x ∂(inf w).dmul = 2 * ∫ x, g x := by
  obtain ⟨hi,he⟩ := dmul_transfer (inf w) rfl f (fun x => g (equivComplex hw x)) (by
    intro x
    rw [←h, moduleComplex hw, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul])
  refine ⟨hi.trans ?_, he.trans ?_⟩
  · have emb : MeasurableEmbedding (equivComplex hw).symm :=
      (equivComplex hw).symm.toLinearEquiv.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    rw [dx_complex hw, emb.integrable_map_iff,
      integrable_smul_measure (by norm_num) (by simp)]
    simp [Function.comp_def]
  · rw [integral_dx_complex hw, Complex.real_smul]; simp
end Infinity
private lemma eLp_le_iff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hm : Measurable f) (hp : ∀ x, 0 ≤ f x) {C : ℝ} (hc : 0 ≤ C) :
    eLpNorm f 1 μ ≤ ENNReal.ofReal C ↔ Integrable f μ ∧ ∫ x, f x ∂μ ≤ C := by
  by_cases hi : Integrable f μ
  · rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hi,
      ENNReal.ofReal_le_ofReal_iff hc]
    simp [hi, abs_of_nonneg (hp _)]
  simp only [hi, false_and, iff_false]
  intro h
  have hf : MemLp f 1 μ := ⟨hm.aestronglyMeasurable, h.trans_lt ENNReal.ofReal_lt_top⟩
  exact hi (memLp_one_iff_integrable.mp hf)
private lemma contraction_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {T : α → α} (ht : MeasurableEmbedding T) {c d : ℝ} (hc : 0 ≤ c) (hc' : c < 1)
    (hd : 0 ≤ d) (hcd : c*d < 1) (hmap : μ.map T = ENNReal.ofReal d • μ)
    {s : Set α} (hs : MeasurableSet s) (hs' : μ s < ∞)
    {f : α → ℝ} (hm : Measurable f) (hp : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ 1)
    (h : ∀ x ∉ s, f x ≤ c * f (T x)) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ μ.real s / (1 - c*d) := by
  have hd' := sub_pos.mpr hcd
  have hc0 := div_nonneg (measureReal_nonneg (μ := μ) (s := s)) hd'.le
  let F (n : ℕ) (x) := max 0 (f x - c^n)
  have hfm (n) : Measurable (F n) := measurable_const.max (hm.sub_const _)
  have hfp (n x) : 0 ≤ F n x := le_max_left ..
  rw [← eLp_le_iff hm hp hc0]
  have htend (x) : Tendsto (fun n => F n x) atTop (𝓝 (f x)) := by
    simpa only [sub_zero,max_eq_right (hp x)] using
      (tendsto_const_nhds (x := (0:ℝ))).max
        ((tendsto_const_nhds (x := f x)).sub (tendsto_pow_atTop_nhds_zero_of_lt_one hc hc'))
  refine Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall fun n => ?_)
    (fun n => (hfm n).aestronglyMeasurable) (Eventually.of_forall htend)
  rw [eLp_le_iff (hfm n) (hfp n) hc0]
  induction n with
  | zero =>
    have he : F 0 = 0 := by funext x; simp [F,hb]
    simp [he,hc0]
  | succ n ih =>
    have step (x) : F (n+1) x ≤ s.indicator 1 x + c * F n (T x) := by
      have hmul := mul_nonneg hc (hfp n (T x))
      by_cases hx : x ∈ s
      · rw [indicator_of_mem hx, Pi.one_apply]
        exact (max_le zero_le_one ((sub_le_self _ (pow_nonneg hc _)).trans (hb _))).trans
          (le_add_of_nonneg_right hmul)
      rw [indicator_of_notMem hx, zero_add]
      refine max_le hmul (le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right ..) hc))
      rw [pow_succ', mul_sub]
      gcongr
      exact h x hx
    have hi : Integrable (s.indicator (1 : α → ℝ)) μ :=
      (integrable_indicator_iff hs).mpr (integrableOn_const hs'.ne)
    have hi' : Integrable (fun x => c * F n (T x)) μ := by
      apply Integrable.const_mul
      apply (ht.integrable_map_iff (g := F n)).mp
      rw [hmap]
      exact ih.1.smul_measure ENNReal.ofReal_ne_top
    have hi'' := (hi.add hi').mono_nonneg (hfm _).aestronglyMeasurable
      (Eventually.of_forall (hfp _)) (Eventually.of_forall step)
    refine ⟨hi'', (integral_mono hi'' (hi.add hi') step).trans ?_⟩
    rw [integral_add' hi hi', integral_indicator_one hs, integral_const_mul,
      ← ht.integral_map, hmap, integral_smul_measure, ENNReal.toReal_ofReal hd, smul_eq_mul,
      ← mul_assoc]
    have hmul := mul_le_mul_of_nonneg_left ih.2 (mul_nonneg hc hd)
    linarith [div_mul_cancel₀ (μ.real s) hd'.ne']
lemma exists_large_unit : ∃ a : v.Completionˣ, 1 < ‖a.val‖ := by
  obtain ⟨a,ha⟩ := NormedField.exists_one_lt_norm v.Completion
  exact ⟨Units.mk0 a (norm_pos_iff.mp (zero_lt_one.trans ha)), ha⟩
lemma one_lt_mc {x : v.Completion} (hx : 1 < ‖x‖) : 1 < v.moduleCharacter x :=
  one_lt_pow₀ hx v.deg_pos.ne'
lemma one_le_mc {x : v.Completion} (hx : 1 ≤ ‖x‖) : 1 ≤ v.moduleCharacter x :=
  one_le_pow₀ hx
lemma mc_le_one {x : v.Completion} (hx : ‖x‖ ≤ 1) : v.moduleCharacter x ≤ 1 :=
  pow_le_one₀ (norm_nonneg _) hx
public def invCube (x : v.Completion) : ℝ :=
  (max 1 (v.moduleCharacter x) ^ 3)⁻¹
lemma invCube_small (x : v.Completion) (hx : ‖x‖ ≤ 1) : v.invCube x = 1 := by
  simp [invCube, mc_le_one v hx]
lemma invCube_nonneg (x) : 0 ≤ v.invCube x := by
  unfold invCube; positivity
lemma invCube_le (x) : v.invCube x ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (le_max_left ..))
lemma continuous_invCube : Continuous v.invCube := by
  unfold invCube
  exact Continuous.inv₀ ((continuous_const.max v.continuous_moduleCharacter).pow 3) (fun x => by positivity)
lemma invCube_bound (a : v.Completionˣ) (ha : 1 < ‖a.val‖) :
    Integrable v.invCube v.dx ∧
    (∫ x, v.invCube x ∂v.dx) ≤ v.dx.real (ball 0 ‖a.val‖) / (1 - (v.moduleCharacter a ^ 2)⁻¹) := by
  have ha' := v.one_lt_mc ha
  have hp := zero_lt_one.trans ha'
  have he : (v.moduleCharacter a ^ 2)⁻¹ = (v.moduleCharacter a ^ 3)⁻¹ * v.moduleCharacter a := by
    field_simp
  rw [he]
  refine contraction_bound
    (T := fun x => (a⁻¹).val * x)
    (Homeomorph.mulLeft₀ _ (a⁻¹).ne_zero).measurableEmbedding (by positivity)
    (inv_lt_one_of_one_lt₀ (one_lt_pow₀ ha' (by decide))) hp.le
    (by rw [←he]; exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ ha' (by decide)))
    ?_ measurableSet_ball measure_ball_lt_top v.continuous_invCube.measurable v.invCube_nonneg
    v.invCube_le ?_
  · rw [map_mul_dx, Units.val_inv_eq_inv_val, map_inv₀, inv_inv]
  intro x hx
  have hx' : ‖a.val‖ ≤ ‖x‖ := by simpa using hx
  rw [Units.val_inv_eq_inv_val]
  have h : 1 ≤ ‖a.val⁻¹ * x‖ := by
    rw [norm_mul,norm_inv,le_inv_mul_iff₀ (zero_lt_one.trans ha),mul_one]
    exact hx'
  rw [invCube, invCube, max_eq_right (v.one_le_mc (ha.le.trans hx')),
    max_eq_right (v.one_le_mc h), map_mul, map_inv₀,
    ← mul_inv, ← mul_pow, mul_inv_cancel_left₀ hp.ne']
lemma integrable_invCube : Integrable v.invCube v.dx := by
  obtain ⟨a,ha⟩ := v.exists_large_unit
  exact (v.invCube_bound a ha).1
lemma invCube_bound_fin (w : FinPlace K)
    (hv : (fin w).dx ((fin w).subring : Set _) = 1) :
    (∫ x, (fin w).invCube x ∂(fin w).dx) ≤
      (1 - (w.asIdeal.absNorm : ℝ) ^ (-(2:ℝ)))⁻¹ := by
  obtain ⟨a,ha⟩ := w.ord_surjective (-1)
  have ha' : ‖a.val‖ = w.step := by rw [w.norm_eq,ha,neg_neg,zpow_one]
  have he : ball (0 : (fin w).Completion) w.step = ((fin w).subring : Set _) := by
    ext x; simpa using w.norm_lt_step_iff x
  refine ((fin w).invCube_bound a (ha'.symm ▸ w.one_lt_step)).2.trans_eq ?_
  rw [moduleCharacter_def, ha', deg_fin, w.step_pow_deg, he, measureReal_def, hv,
    ENNReal.toReal_one, one_div, Real.rpow_neg (by positivity)]
  norm_num
public def smallPower (s : ℝ) (x : v.Completionˣ) : ℝ :=
  if ‖x.val‖ ≤ 1 then (v.moduleCharacter x)^s else 0
lemma smallPower_nonneg (s) (x) : 0 ≤ v.smallPower s x := by
  unfold smallPower
  split
  · exact Real.rpow_nonneg (v.moduleCharacter_pos x).le _
  exact le_rfl
lemma isCompact_units_preimage {s : Set v.Completion}
    (hs : IsCompact s) (h0 : 0 ∉ s) : IsCompact (Units.val ⁻¹' s) := by
  have sub : s ⊆ range Units.val := fun x hx =>
    ⟨Units.mk0 x (by rintro rfl; contradiction), rfl⟩
  rwa [Units.isEmbedding_val₀.isInducing.isCompact_iff, image_preimage_eq_of_subset sub]
lemma isCompact_units_shell {r : ℝ} (hr : 0 < r) (R : ℝ) :
    IsCompact {x : v.Completionˣ | ‖x.val‖ ∈ Icc r R} := by
  apply v.isCompact_units_preimage (s := {x | ‖x‖ ∈ Icc r R})
  · apply (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_Icc.preimage continuous_norm)
    intro x hx
    simpa using hx.2
  simp [hr.not_ge]
lemma integrable_smallPower {s : ℝ} (hs : 0 < s) :
    Integrable (v.smallPower s) v.dmul := by
  obtain ⟨a,ha⟩ := v.exists_large_unit
  have hp := Real.one_lt_rpow (v.one_lt_mc ha) hs
  have hc := inv_lt_one_of_one_lt₀ hp
  have hc0 := inv_pos.mpr (zero_lt_one.trans hp)
  have ha' := zero_lt_one.trans ha
  have hcp := v.isCompact_units_shell (inv_pos.mpr ha') 1
  refine (contraction_bound (T := fun x => a*x) (Homeomorph.mulLeft a).measurableEmbedding hc0.le hc
    zero_le_one (by rwa [mul_one]) (by simpa using map_mul_left_eq_self v.dmul a)
    hcp.measurableSet hcp.measure_lt_top ?_ (v.smallPower_nonneg s) ?_ ?_).1
  · exact Measurable.ite (measurableSet_le (continuous_norm.comp Units.continuous_val).measurable measurable_const)
      ((v.continuous_moduleCharacter.comp Units.continuous_val).measurable.pow_const s) measurable_const
  · intro x
    unfold smallPower
    split
    · next hx => exact Real.rpow_le_one (v.moduleCharacter_pos x).le (v.mc_le_one hx) hs.le
    · exact zero_le_one
  · intro x hx
    rw [smallPower]
    split
    · next hx' =>
      have h : ‖x.val‖ ≤ ‖a.val‖⁻¹ := le_of_not_ge fun h => hx ⟨h,hx'⟩
      have h' : ‖(a*x).val‖ ≤ 1 := by rwa [Units.val_mul,norm_mul,← le_inv_mul_iff₀ ha',mul_one]
      rw [smallPower, if_pos h', Units.val_mul, map_mul,
        Real.mul_rpow (v.moduleCharacter_pos a).le (v.moduleCharacter_pos x).le,
        inv_mul_cancel_left₀ (zero_lt_one.trans hp).ne']
    · exact mul_nonneg hc0.le (v.smallPower_nonneg _ _)
lemma Test.integrable_mul_power {v : Place K} {f : v.Completion → ℂ}
    (hf : v.Test f) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : v.Completionˣ => ‖f x‖ * (v.moduleCharacter x)^s) v.dmul := by
  obtain ⟨n,hn⟩ := exists_nat_gt s
  obtain ⟨C,hc,hb⟩ := hf.decay n
  have hi := ((v.integrable_smallPower hs).add
    (v.integrable_smallPower (sub_pos.mpr hn)).comp_inv).const_mul C
  have hfc := hf.continuous
  apply hi.mono_nonneg
  · exact (((hfc.comp Units.continuous_val).norm).measurable.mul
      ((v.continuous_moduleCharacter.comp Units.continuous_val).measurable.pow_const s)).aestronglyMeasurable
  · exact Eventually.of_forall fun x =>
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (v.moduleCharacter_pos x).le _)
  refine Eventually.of_forall fun x => ?_
  rw [Pi.add_apply,mul_add]
  specialize hb x
  have hp := v.moduleCharacter_pos x
  rcases le_total ‖x.val‖ 1 with h|h
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg hc.le (v.smallPower_nonneg _ _))
    rw [max_eq_left (v.mc_le_one h), one_pow, one_mul] at hb
    rw [smallPower, if_pos h]
    exact mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hp.le _)
  · refine le_add_of_nonneg_of_le (mul_nonneg hc.le (v.smallPower_nonneg _ _)) ?_
    rw [max_eq_right (v.one_le_mc h)] at hb
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (v.smallPower_nonneg _ _))
    have h' : ‖(x⁻¹).val‖ ≤ 1 := by simpa using inv_le_one_of_one_le₀ h
    rw [smallPower, if_pos h', Units.val_inv_eq_inv_val, map_inv₀, Real.inv_rpow hp.le,
      ← Real.rpow_neg hp.le, mul_comm (_^n), mul_assoc, ← Real.rpow_natCast,
      ← Real.rpow_add hp, neg_sub, add_sub_cancel]
end OAI.NumberTheory.Transcendence.Arith.Place
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Mellin ===
section
noncomputable section
open Filter MeasureTheory Set NumberField
open scoped Classical Topology
namespace OAI.NumberTheory.Transcendence.Arith
variable {K : Type*} [Field K] [NumberField K]
namespace Thesis
lemma analyticAt_power_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (m : X → ℝ) (hm : Measurable m) (hp : ∀ x, 0 < m x)
    (f : X → ℂ) (hi : ∀ s : ℂ, Integrable (fun x => f x * (m x : ℂ)^s) μ)
    (s : ℂ) :
    AnalyticAt ℂ (fun s : ℂ => ∫ x, f x * (m x : ℂ)^s ∂μ) s := by
  let F (t : ℂ) x := f x * (m x : ℂ)^t
  let G (t : ℂ) x := F t x * Complex.log (m x)
  have hd (x) (t) : HasDerivAt (F · x) (G t x) t := by
    have hn : (m x : ℂ) ≠ 0 := by exact_mod_cast (hp x).ne'
    unfold G F
    simp_rw [Complex.cpow_def_of_ne_zero hn, mul_assoc]
    exact (by simpa using (((hasDerivAt_id' t).const_mul (Complex.log (m x))).cexp.const_mul (f x)))
  suffices h : Differentiable ℂ (fun t => ∫ x, F t x ∂μ) from h.analyticAt _
  intro t
  have hb (x u) (hu : u.re ∈ Ioo (t.re-1) (t.re+1)) :
      ‖G u x‖ ≤ ‖F (t-2) x‖ + ‖F (t+2) x‖ := by
    simp only [G,F,norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hp x),
      ← Complex.ofReal_log (hp x).le, Complex.norm_real, Real.norm_eq_abs,
      Complex.sub_re, Complex.add_re, Complex.re_ofNat]
    rw [mul_assoc, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rcases le_total 1 (m x) with h|h
    · refine le_add_of_nonneg_of_le (Real.rpow_nonneg (hp x).le _) ?_
      rw [abs_of_nonneg (Real.log_nonneg h)]
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_self (hp x).le)
          (Real.rpow_nonneg (hp x).le _)
        _ ≤ _ := by
          rw [← Real.rpow_add_one (hp x).ne']
          exact Real.rpow_le_rpow_of_exponent_le h (by linarith [hu.2])
    · refine le_add_of_le_of_nonneg ?_ (Real.rpow_nonneg (hp x).le _)
      rw [abs_of_nonpos (Real.log_nonpos (hp x).le h), ← Real.log_inv]
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_self (inv_nonneg.mpr (hp x).le))
          (Real.rpow_nonneg (hp x).le _)
        _ ≤ _ := by
          rw [← div_eq_mul_inv, ← Real.rpow_sub_one (hp x).ne']
          exact Real.rpow_le_rpow_of_exponent_ge (hp x) h (by linarith [hu.1])
  have hs : Complex.re ⁻¹' Ioo (t.re-1) (t.re+1) ∈ 𝓝 t :=
    Complex.continuous_re.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))
  have hm' : AEStronglyMeasurable (G t) μ :=
    (hi t).1.mul (Measurable.aestronglyMeasurable (by fun_prop))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) hs (Eventually.of_forall fun u => (hi u).1) (hi t)
    hm' (Eventually.of_forall hb)
    ((hi (t-2)).norm.add (hi (t+2)).norm)
    (Eventually.of_forall fun x u _ => hd x u)).2.differentiableAt
end Thesis
namespace CFT.Hecke
open Thesis Place
variable (ψ : Hecke K)
lemma norm_zetaTwist (s : ℂ) (t : Idele K) :
    ‖ψ.zetaTwist s t‖ = Idele.moduleCharacter t ^ s.re := by
  rw [zetaTwist_apply,norm_mul,norm_coe_apply,one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (Idele.moduleCharacter_pos t)]
lemma norm_localTwist (v : Place K) (s : ℂ) (x) :
    ‖ψ.localTwist v s x‖ = v.moduleCharacter x ^ s.re := by
  rw [localTwist_apply,norm_mul,norm_coe_component,one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (v.moduleCharacter_pos x)]
lemma localZeta_integrable {v : Place K} {f : v.Completion → ℂ} (hf : v.Test f)
    {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun x : v.Completionˣ => f x * ψ.localTwist v s x) v.dmul := by
  have hc := hf.continuous
  exact (hf.integrable_mul_power hs).mono'
    ((hc.comp Units.continuous_val).mul (ψ.continuous_localTwist v s)).aestronglyMeasurable
    (Eventually.of_forall fun x => by
    rw [norm_mul,norm_localTwist])
lemma localTwist_of_unit (w : FinPlace K) (h : ψ.Unramified w)
    (x : (fin w).Completionˣ) (hx : x ∈ (fin w).subgroup) (s) :
    ψ.localTwist (fin w) s x = 1 := by
  simp [localTwist_apply,h x hx,moduleCharacter_def,(mem_subgroup_fin ..).mp hx]
lemma eventually_localTwist :
    ∀ᶠ v : Place K in cofinite, ∀ x ∈ v.subgroup, ∀ s, ψ.localTwist v s x = 1 :=
  eventually_iff_fin.mpr (ψ.eventually_unramified.mono fun w h => ψ.localTwist_of_unit w h)
lemma finite_localTwist (s) (t : Idele K) :
    Function.HasFiniteMulSupport (fun v => ψ.localTwist v s (t v)) :=
  show ∀ᶠ v in cofinite, ψ.localTwist v s (t v) = 1 by
    filter_upwards [ψ.eventually_localTwist,t.eventually_mem] with v hv hx
    exact hv _ hx _
lemma prod_localTwist (s) (t : Idele K) :
    ψ.zetaTwist s t = ∏ᶠ v, ψ.localTwist v s (t v) := by
  have h : HasProd (fun v => ψ.localTwist v s (t v)) (ψ.zetaTwist s t) :=
    (Idele.hasProd_single t).map (ψ.zetaTwist s) (ψ.continuous_zetaTwist s)
  exact h.tprod_eq.symm.trans (tprod_eq_finprod (ψ.finite_localTwist ..))
lemma localZeta_dilate (v : Place K) (f : v.Completion → ℂ) (a : v.Completionˣ) (s) :
    ψ.localZeta v (fun x => f (a.val * x)) s =
      ψ.localTwist v s (a⁻¹) * ψ.localZeta v f s := by
  unfold localZeta
  rw [← integral_mul_left_eq_self _ a⁻¹, ← integral_const_mul]
  congr 1
  funext x
  dsimp only
  rw [Units.val_mul, Units.val_inv_eq_inv_val, mul_inv_cancel_left₀ a.ne_zero,
    map_mul,mul_left_comm]
lemma localZeta_mul (v : Place K) (f : v.Completion → ℂ) (c : ℂ) (s) :
    ψ.localZeta v (fun x => c * f x) s = c * ψ.localZeta v f s := by
  simp only [localZeta,mul_assoc,integral_const_mul]
lemma localZeta_sub {v : Place K} {f g : v.Completion → ℂ}
    (hf : v.Test f) (hg : v.Test g) {s : ℂ} (hs : 0 < s.re) :
    ψ.localZeta v (fun x => f x - g x) s = ψ.localZeta v f s - ψ.localZeta v g s := by
  simp only [localZeta,sub_mul]
  exact integral_sub (ψ.localZeta_integrable hf hs) (ψ.localZeta_integrable hg hs)
variable (w : FinPlace K)
lemma localTwist_uniformizer (h : ψ.Unramified w) (s) :
    ψ.localTwist (fin w) s w.uniformizer = (ψ.euler w : ℂ) * (w.asIdeal.absNorm : ℂ) ^ (-s) := by
  rw [localTwist_apply, h.euler_eq, moduleCharacter_def, deg_fin, w.norm_eq,
    w.ord_uniformizer, zpow_neg, zpow_one, inv_pow, w.step_pow_deg]
  rw [Complex.ofReal_inv, Complex.inv_cpow_eq_ite,
    Complex.arg_ofReal_of_nonneg (by positivity), if_neg Real.pi_ne_zero.symm,
    Complex.ofReal_natCast, Complex.cpow_neg]
private lemma basic_diff (x : (fin w).Completion) :
    (fin w).basic x - (fin w).basic ((w.uniformizer⁻¹).val * x) =
      if ‖x‖ = 1 then 1 else 0 := by
  have e : ‖(w.uniformizer⁻¹).val * x‖ ≤ 1 ↔ ‖x‖ < 1 := by
    rw [← w.norm_lt_step_iff, norm_mul, Units.val_inv_eq_inv_val, norm_inv,
      w.norm_eq, w.ord_uniformizer, zpow_neg_one, inv_inv,
      mul_lt_iff_lt_one_right w.step_pos]
  simp only [basic,indicator,mem_ofPred,e]
  rcases lt_trichotomy ‖x‖ 1 with h|h|h
  · simp [h,h.le,h.ne]
  · simp [h]
  · simp [h.not_ge,h.not_gt,h.ne']
lemma localZeta_unitTest (s) :
    ψ.localZeta (fin w)
      (CFT.Char.unitTest _ ((ψ.component (fin w))⁻¹)) s = 1 := by
  have e (x : (fin w).Completionˣ) :
      CFT.Char.unitTest _ ((ψ.component (fin w))⁻¹) x * ψ.localTwist (fin w) s x =
        ((fin w).subgroup : Set _).indicator (fun _ => (1 : ℂ)) x := by
    rw [Char.unitTest_val,localTwist_apply,moduleCharacter_def]
    have h : ((ψ.component (fin w) x) : ℂ) ≠ 0 := by
      apply norm_ne_zero_iff.mp; simp
    by_cases hx : ‖x.val‖ = 1 <;> simp [indicator,hx,h]
  simp_rw [localZeta,e]
  rw [integral_indicator (fin w).isOpen_subgroup.measurableSet, setIntegral_const,
    measureReal_def, dmul_units]
  simp
lemma localZeta_basic (h : ψ.Unramified w) {s : ℂ} (hs : 0 < s.re) :
    ψ.localZeta (fin w) (fin w).basic s = (ψ.eulerDen w s)⁻¹ := by
  have hv := test_basic w
  have e := ψ.localZeta_sub hv (hv.dilate w.uniformizer⁻¹) hs
  rw [localZeta_dilate, inv_inv, localTwist_uniformizer _ _ h] at e
  apply eq_inv_of_mul_eq_one_left
  rw [eulerDen, mul_comm, sub_mul, one_mul, ← e, ← ψ.localZeta_unitTest w s]
  unfold localZeta
  congr 1
  funext x
  dsimp only
  rw [basic_diff,Char.unitTest_val]
  split
  · next hx => simp [h x ((mem_subgroup_fin ..).mpr hx)]
  rfl
lemma localZeta_basic_ram (h : ¬ ψ.Unramified w) (s : ℂ) :
    ψ.localZeta (fin w) (fin w).basic s = 0 := by
  unfold Unramified at h
  push Not at h
  obtain ⟨a,ha,hn⟩ := h
  have e := ψ.localZeta_dilate (fin w) (fin w).basic a⁻¹ s
  have hx := (mem_subgroup_fin ..).mp ha
  rw [funext (basic_dilate (a⁻¹).val (by simp [hx])),
    inv_inv,localTwist_apply,moduleCharacter_def,hx,one_pow,
    Complex.ofReal_one,Complex.one_cpow,mul_one] at e
  by_contra h
  exact hn (Subtype.ext ((mul_eq_right₀ h).mp e.symm))
private lemma one_lt_q : 1 < (w.asIdeal.absNorm : ℝ) := by
  exact_mod_cast HeightOneSpectrum.one_lt_absNorm w
lemma integral_norm_basic {s : ℂ} (hs : 0 < s.re) :
    (∫ x : (fin w).Completionˣ, ‖(fin w).basic x * ψ.localTwist (fin w) s x‖ ∂(fin w).dmul)
      = (1 - (w.asIdeal.absNorm : ℝ)^(-s.re))⁻¹ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_inv,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_cpow (by positivity),Complex.ofReal_natCast,Complex.ofReal_neg,
    ← integral_complex_ofReal]
  have e := localZeta_basic (1 : Hecke K) w unramified_one (s := s.re) (by simpa)
  rw [eulerDen,euler_one] at e
  change _ = (1 - 1 * _)⁻¹ at e
  rw [one_mul] at e
  rw [←e,localZeta]
  congr 1
  funext x
  rw [norm_mul,norm_localTwist,Complex.ofReal_mul,
    Complex.ofReal_cpow ((fin w).moduleCharacter_pos x).le, localTwist_apply]
  by_cases h : ‖x.val‖ ≤ 1 <;> simp [basic,h]
lemma norm_euler_term (h : ψ.Unramified w) (s : ℂ) :
    ‖(ψ.euler w : ℂ) * (w.asIdeal.absNorm : ℂ) ^ (-s)‖ =
      (w.asIdeal.absNorm : ℝ) ^ (-s.re) := by
  rw [norm_mul,← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans (one_lt_q w)),
    Complex.neg_re,h.euler_eq,norm_coe_component,one_mul]
lemma norm_euler_term_le (s : ℂ) :
    ‖(ψ.euler w : ℂ) * (w.asIdeal.absNorm : ℂ) ^ (-s)‖ ≤
      (w.asIdeal.absNorm : ℝ) ^ (-s.re) := by
  by_cases h : ψ.Unramified w
  · exact (ψ.norm_euler_term w h s).le
  simp [euler,h, Real.rpow_nonneg]
lemma den_ne {s : ℂ} (hs : s.re ≠ 0) : ψ.eulerDen w s ≠ 0 := by
  by_cases h : ψ.Unramified w
  · intro he
    have eq := ψ.norm_euler_term w h s
    rw [←sub_eq_zero.mp he,norm_one] at eq
    have e : -s.re = 0 := (Real.strictMono_rpow_of_base_gt_one (one_lt_q w)).injective
      (eq.symm.trans (Real.rpow_zero _).symm)
    exact hs (by simpa using e)
  simp [eulerDen,euler,h]
variable {w} {f : (fin w).Completion → ℂ}
lemma localZeta_entire_of_vanish (hf : (fin w).Test f) (h0 : f 0 = 0) (s) :
    AnalyticAt ℂ (ψ.localZeta (fin w) f) s := by
  have hc : HasCompactSupport (fun x : (fin w).Completionˣ => f x) := by
    have h : 0 ∉ tsupport f := notMem_tsupport_iff_eventuallyEq.mpr (by
      filter_upwards [hf.1.eventually_eq 0] with x hx
      exact hx.trans h0)
    exact .of_support_subset_isCompact ((fin w).isCompact_units_preimage hf.2 h)
      (fun _ hx => subset_tsupport _ hx)
  unfold localZeta
  simp_rw [localTwist_apply, ← mul_assoc]
  apply analyticAt_power_integral (fun x : (fin w).Completionˣ => (fin w).moduleCharacter x)
    ((fin w).continuous_moduleCharacter.comp Units.continuous_val).measurable ((fin w).moduleCharacter_pos) (fun x => f x * (ψ.component (fin w) x : ℂ))
  intro t
  simp_rw [mul_assoc, ← localTwist_apply]
  have hfc := hf.continuous
  exact Continuous.integrable_of_hasCompactSupport ((hfc.comp Units.continuous_val).mul (ψ.continuous_localTwist (fin w) t)) hc.mul_right
lemma exists_localZeta_num (hf : (fin w).Test f) :
    ∃ F : ℂ → ℂ, (∀ s, AnalyticAt ℂ F s) ∧
      ∀ s : ℂ, 0 < s.re → ψ.localZeta (fin w) f s = F s * (ψ.eulerDen w s)⁻¹ := by
  let g (x) := f x - f 0 * (fin w).basic x
  have hg : (fin w).Test g := by
    unfold g
    simp_rw [sub_eq_add_neg, ← neg_mul]
    exact hf.add ((test_basic w).const_mul _)
  have h0 : g 0 = 0 := by simp [g,basic]
  refine ⟨fun s => ψ.localZeta (fin w) g s * ψ.eulerDen w s +
      (if ψ.Unramified w then f 0 else 0), fun s => ?_, fun s hs => ?_⟩
  · exact ((ψ.localZeta_entire_of_vanish hg h0 s).mul
      (ψ.analyticAt_eulerDen w s)).add analyticAt_const
  have e := ψ.localZeta_sub hf ((test_basic w).const_mul (f 0)) hs
  rw [localZeta_mul] at e
  rw [add_mul,mul_assoc,mul_inv_cancel₀ (ψ.den_ne w hs.ne'),mul_one,e]
  split
  · next h => rw [localZeta_basic _ _ h hs, sub_add_cancel]
  · next h => simp [localZeta_basic_ram _ _ h]
end CFT.Hecke
namespace CFT.Hecke
open Place Place.Infinity
variable (ψ : Hecke K) {w : InfinitePlace K}
lemma component_real_pow (hw : w.IsReal) (k : ℕ) (hk : ψ.parity w = (-1)^k)
    (x : (inf w).Completionˣ) :
    (ψ.component (inf w) x : ℂ) = (Real.sign (equivReal hw x) : ℂ)^k := by
  have hx : equivReal hw x ≠ 0 := (map_ne_zero_iff _ (equivReal hw).injective).mpr x.ne_zero
  simp only [component_inf, sign_real hw]
  split
  · next h => rw [Real.sign_of_pos h]; simp
  · next h =>
    rw [Real.sign_of_neg (lt_of_le_of_ne (not_lt.mp h) hx),hk]
    simp
lemma localZeta_real (hw : w.IsReal) (k : ℕ) (hk : ψ.parity w = (-1)^k)
    (f : ℝ → ℂ) (s : ℂ) :
    ψ.localZeta (inf w) (fun x => f (equivReal hw x)) s =
      ∫ x : ℝ, f x * (Real.sign x : ℂ)^k * (↑|x| : ℂ)^(s-1) := by
  apply (dmul_real hw _ _ _).2
  intro x
  rw [localTwist_apply, component_real_pow _ hw k hk, moduleReal hw]
  have hp := (inf w).moduleCharacter_pos x
  rw [moduleReal hw] at hp
  rw [Complex.cpow_sub _ _ (by exact_mod_cast hp.ne'), Complex.cpow_one,
    ← mul_assoc, mul_div_assoc]
lemma localZeta_complex (hw : w.IsComplex) (f : ℂ → ℂ) (s : ℂ) :
    ψ.localZeta (inf w) (fun x => f (equivComplex hw x)) s =
      2 * ∫ x : ℂ, f x * (‖x‖ : ℂ)^(2*(s-1)) := by
  apply (dmul_complex hw _ _ _).2
  intro x
  have hp := (inf w).moduleCharacter_pos x
  rw [moduleComplex hw] at hp
  have e (r : ℝ) (hr : 0 ≤ r) :
      (r : ℂ)^(2*(s-1)) = ((r^2 : ℝ) : ℂ)^(s-1) := by
    simpa using Complex.cpow_mul_ofReal_nonneg hr 2 (s-1)
  rw [localTwist_apply, component_inf, if_pos (sign_complex hw _), moduleComplex hw,
    e _ (norm_nonneg _), Complex.cpow_sub _ _ (by exact_mod_cast hp.ne'), Complex.cpow_one]
  have h1 : ((1:qbar) : ℂ) = 1 := rfl
  rw [h1,one_mul,mul_div_assoc]
end CFT.Hecke
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Psi ===
section
noncomputable section
open Filter MeasureTheory Set NumberField
open scoped Classical Topology
namespace OAI.NumberTheory.Transcendence.Arith
variable {K : Type*} [Field K] [NumberField K]
open Function
namespace Thesis
public abbrev ArchPart (K : Type*) [Field K] [NumberField K] :=
  ∀ w : InfinitePlace K, (Place.inf w).Completion
namespace ArchPart
open Place.Infinity
public def tr (x : ArchPart K) : ℝ :=
  ∑ w, localTrace w (x w)
lemma continuous_tr : Continuous (tr (K := K)) := by
  unfold tr
  exact continuous_finsetSum _ fun w _ => (Place.Infinity.continuous_localTrace w).comp (continuous_apply w)
lemma tr_diag (x : K) :
    tr (algebraMap K (ArchPart K) x) = Algebra.trace ℚ K x := by
  have emb : (Algebra.trace ℚ K x : ℝ) = ∑ σ : K →+* ℂ, (σ x).re := by
    have h := trace_eq_sum_embeddings (K := ℚ) (x := x) ℂ
    rw [← (RingHom.equivRatAlgHom K ℂ).sum_comp (fun σ => σ x)] at h
    simpa using congrArg Complex.re h
  rw [emb, tr, ← Finset.sum_fiberwise _ InfinitePlace.mk (fun σ => (σ x).re)]
  refine Finset.sum_congr rfl fun w _ => ?_
  change _ * (embedding w (algebraMap K _ x)).re = _
  rw [embedding_algebraMap, ← InfinitePlace.card_filter_mk_eq w, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun σ h => ?_
  rw [← (Finset.mem_filter.mp h).2]
  rcases InfinitePlace.embedding_mk_eq σ with h|h
  · rw [h]
  · rw [h]; rfl
lemma expand {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℚ K) (x : ArchPart K) :
    ∑ i, tr (x * algebraMap K _ (b i)) • algebraMap K _ (b.traceDual i) = x := by
  refine (Place.denseRange_algebraMap_pi Place.inf_injective).induction_on x
    (isClosed_eq (continuous_finsetSum _ fun i _ =>
      (continuous_tr.comp (continuous_id.mul continuous_const)).smul continuous_const) continuous_id) ?_
  intro y
  have e := congrArg (algebraMap K (ArchPart K)) (b.traceDual.sum_repr y)
  simpa only [← map_mul, tr_diag, map_sum, Module.Basis.traceDual_repr_apply,
    Algebra.traceForm_apply, map_rat_smul, Rat.cast_smul_eq_qsmul] using e
public def denomBound (v : FinPlace K) : ℝ :=
  max 1 (⨆ i, v.abv ((integralBasis K).traceDual i))
lemma one_le_denomBound (v : FinPlace K) : 1 ≤ denomBound v := le_max_left ..
lemma eventually_denomBound : ∀ᶠ v : FinPlace K in cofinite, denomBound v = 1 := by
  have h : ∀ᶠ v : FinPlace K in cofinite, ∀ i, v.abv ((integralBasis K).traceDual i) ≤ 1 :=
    eventually_all.mpr fun i =>
      Place.eventually_iff_fin.mp (Place.eventually_le_one ((integralBasis K).traceDual i))
  filter_upwards [h] with v hv
  exact max_eq_left (ciSup_le hv)
lemma of_integral_trace (x : ArchPart K)
    (h : ∀ a : 𝓞 K, phase (tr (x * algebraMap K _ (a : K))) = 1) :
    ∃ y : K, algebraMap K _ y = x ∧
      ∀ v : FinPlace K, ‖algebraMap K v.place.Completion y‖ ≤ denomBound v := by
  choose z hz using fun i => (phase_eq_one _).mp (h ((RingOfIntegers.basis K) i))
  refine ⟨∑ i, z i • (integralBasis K).traceDual i, ?_, fun v => ?_⟩
  · rw [map_sum]
    refine Eq.trans ?_ (expand (integralBasis K) x)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, integralBasis_apply, hz, Int.cast_smul_eq_zsmul]
  · rw [map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (zero_le_one.trans (one_le_denomBound v)) fun i _ => ?_
    rw [map_zsmul]
    refine (IsUltrametricDist.norm_zsmul_le ..).trans ?_
    rw [Place.norm_algebraMap]
    exact le_max_of_le_right (le_ciSup (finite_range (fun i => v.abv ((integralBasis K).traceDual i))).bddAbove i)
variable (K) in
lemma compact_reps :
    ∃ s : Set (ArchPart K), IsCompact s ∧
      ∀ x, ∃ a : 𝓞 K, x - algebraMap K _ (a : K) ∈ s := by
  let g (r : Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℝ) : ArchPart K :=
    ∑ i, r i • algebraMap K _ ((integralBasis K) i)
  refine ⟨g '' Icc 0 1, isCompact_Icc.image ?_, fun x => ?_⟩
  · unfold g; fun_prop
  let c := fun i => tr (x * algebraMap K _ ((integralBasis K).traceDual i))
  refine ⟨∑ i, ⌊c i⌋ • (RingOfIntegers.basis K) i, fun i => Int.fract (c i),
    ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩, ?_⟩
  have hc : g c = x := by
    simpa only [Module.Basis.traceDual_traceDual] using expand (integralBasis K).traceDual x
  unfold g
  simp_rw [Int.fract, sub_smul, Finset.sum_sub_distrib]
  refine congrArg₂ (· - ·) hc ?_
  simp only [integralBasis_apply, map_zsmul, map_sum,
    Int.cast_smul_eq_zsmul]
end ArchPart
lemma phase_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    phase (∑ i ∈ s, f i) = ∏ i ∈ s, phase (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, phase.map_add_eq_mul, ih]
lemma outside_finset {ι : Type*} {P : ι → Prop} (h : ∀ᶠ i in cofinite, P i) :
    ∃ s : Finset ι, ∀ i ∉ s, P i := by
  have hf : {i | ¬P i}.Finite := h
  exact ⟨hf.toFinset, by simp⟩
lemma prod_psiFin {x : ∀ v : FinPlace K, (Place.fin v).Completion} {y : K}
    (hx : ∀ᶠ v in cofinite, ‖x v‖ ≤ 1) (hy : Congruent y x) :
    ∏ᶠ v, psiFin v (x v) = phase (-(Algebra.trace ℚ K y : ℝ)) := by
  obtain ⟨s,hs⟩ := outside_finset hx
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := s)]
  swap
  · intro v hv
    by_contra hn
    exact hv (psiFin_eq_one _ _ (hs v hn))
  choose z hz using fun v => exists_representative v (x v)
  have hsum : Congruent (∑ v ∈ s, z v) x := by
    intro w
    have h : ‖algebraMap K _ (∑ v ∈ s, z v) - (if w ∈ s then x w else 0)‖ ≤ 1 := by
      rw [map_sum, ← Finset.sum_pi_single, ← Finset.sum_sub_distrib]
      exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
        (fun v _ => hz v w)
    by_cases hw : w ∈ s
    · rwa [if_pos hw] at h
    rw [if_neg hw, sub_zero] at h
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le h (by rw [norm_neg]; exact hs w hw))
  rw [hy.phase_eq hsum, map_sum, Rat.cast_sum, ← Finset.sum_neg_distrib, phase_sum]
  exact Finset.prod_congr rfl fun v _ => psiFin_eq _ _ (hz v)
end Thesis
open Thesis
namespace Adele
lemma eventually_norm_le_fin (x : Adele K) :
    ∀ᶠ v : FinPlace K in cofinite, ‖x (.fin v)‖ ≤ 1 :=
  Place.eventually_iff_fin.mp x.eventually_norm_le
lemma eventually_psi :
    ∀ᶠ v : Place K in cofinite, ∀ x ∈ v.subring, v.psi x = 1 :=
  Place.eventually_iff_fin.mpr (Eventually.of_forall fun w x hx =>
    Place.psi_fin_eq_one w x ((Place.mem_subring_fin ..).mp hx))
lemma finite_psi (x : Adele K) :
    HasFiniteMulSupport (fun v => Place.psi v (x v)) :=
  show ∀ᶠ v : Place K in cofinite, v.psi (x v) = 1 by
    filter_upwards [eventually_psi, x.eventually_mem] with v hv hx
    exact hv _ hx
public def psi : AddChar (Adele K) ℂ where
  toFun x := ∏ᶠ v, Place.psi v (x v)
  map_zero_eq_one' := by
    change ∏ᶠ v : Place K, v.psi 0 = 1
    simp
  map_add_eq_mul' x y := by
    change ∏ᶠ v, Place.psi v (x v + y v) = _
    simp_rw [AddChar.map_add_eq_mul]
    exact finprod_mul_distrib x.finite_psi y.finite_psi
lemma psi_def (x : Adele K) :
    psi x = ∏ᶠ v, Place.psi v (x v) := rfl
lemma continuous_psi : Continuous (psi (K := K)) :=
  RProd.continuous_tensor Place.isOpen_subring _ Place.continuous_psi eventually_psi
@[simp] lemma norm_psi (x : Adele K) : ‖psi x‖ = 1 := by
  change (normHom : ℂ →*₀ ℝ) (psi x) = _
  rw [psi_def, map_finprod _ x.finite_psi]
  simp
@[simp] lemma psi_single (v : Place K) (x) : psi (single v x) = v.psi x := by
  rw [psi_def, finprod_eq_single _ v, single_same]
  intro w hw
  rw [single_ne hw, AddChar.map_zero_eq_one]
public def archPart : Adele K →ₐ[K] ArchPart K where
  toFun x w := x (.inf w)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
lemma psi_of_congruent (x : Adele K) (y : K)
    (h : Congruent y (fun v => x (.fin v))) :
    psi x = phase (ArchPart.tr (archPart x) - Algebra.trace ℚ K y) := by
  rw [psi_def, Place.finprod_split x.finite_psi, sub_eq_add_neg,
    AddChar.map_add_eq_mul, ArchPart.tr, phase_sum, ← prod_psiFin x.eventually_norm_le_fin h]
  rfl
@[simp] lemma psi_diag (x : K) : psi (algebraMap K (Adele K) x) = 1 := by
  rw [psi_of_congruent _ x, AlgHom.commutes, ArchPart.tr_diag, sub_self, AddChar.map_zero_eq_one]
  intro v
  simp
public def FinIntegral (x : Adele K) : Prop :=
  ∀ v : FinPlace K, ‖x (.fin v)‖ ≤ 1
variable {x y : Adele K}
lemma exists_finIntegral (x : Adele K) :
    ∃ a : K, FinIntegral (x - algebraMap K _ a) := by
  obtain ⟨a,h⟩ := exists_congruent _ x.eventually_norm_le_fin
  exact ⟨a, fun v => (norm_sub_rev ..).trans_le (h v)⟩
lemma finIntegral_diag (a : 𝓞 K) :
    FinIntegral (algebraMap K (Adele K) (a : K)) := by
  intro v
  simpa using v.abv_le_one a
lemma FinIntegral.sub (hx : FinIntegral x) (hy : FinIntegral y) :
    FinIntegral (x-y) := by
  intro v
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ (- y (.fin v))).trans
    (max_le (hx v) ((norm_neg _).trans_le (hy v)))
lemma FinIntegral.mul (hx : FinIntegral x) (hy : FinIntegral y) :
    FinIntegral (x*y) := fun v =>
  (norm_mul ..).trans_le ((mul_le_of_le_one_left (norm_nonneg _) (hx v)).trans (hy v))
lemma FinIntegral.psi_eq (hx : FinIntegral x) : psi x = phase (ArchPart.tr (archPart x)) := by
  rw [psi_of_congruent _ 0]
  · simp
  intro v
  simpa using hx v
variable (K) in
lemma compact_reps :
    ∃ s : Set (Adele K), IsCompact s ∧ ∀ x, ∃ a, x - algebraMap K _ a ∈ s := by
  obtain ⟨s,hc,hs⟩ := ArchPart.compact_reps K
  let U : ∀ v : Place K, Set v.Completion
    | .fin w => (Place.fin w).subring
    | .inf w => (fun x : ArchPart K => x w) '' s
  refine ⟨pi U, isCompact_pi ?_ ?_, fun x => ?_⟩
  · rintro (w|w)
    · exact hc.image (continuous_apply w)
    · exact (Place.fin w).isCompact_subring (by simp)
  · exact Place.eventually_iff_fin.mpr (Eventually.of_forall fun _ => Subset.rfl)
  obtain ⟨a,ha⟩ := exists_finIntegral x
  obtain ⟨b,hb⟩ := hs (archPart (x - algebraMap K _ a))
  refine ⟨a + (b : K), ?_⟩
  rw [map_add, ← sub_sub]
  rintro (w|w)
  · exact ⟨_,hb,rfl⟩
  · exact (Place.mem_subring_fin ..).mpr (ha.sub (finIntegral_diag b) w)
lemma near_principal (x : Adele K)
    (h : ∀ a : 𝓞 K, psi (x * algebraMap K _ (a : K)) = 1) :
    ∃ z : K, archPart x = algebraMap K _ z ∧
      ∀ v : FinPlace K, ‖x (.fin v) - algebraMap K _ z‖ ≤ ArchPart.denomBound v := by
  obtain ⟨a,ha⟩ := exists_finIntegral x
  have tr (b : 𝓞 K) : phase (ArchPart.tr
      (archPart (x - algebraMap K _ a) * algebraMap K _ (b : K))) = 1 := by
    rw [← archPart.commutes (b : K), ← map_mul,
      ← (ha.mul (finIntegral_diag b)).psi_eq,
      sub_mul, AddChar.map_sub_eq_div, h b, ← map_mul, psi_diag, div_one]
  obtain ⟨y,hy,hv⟩ := ArchPart.of_integral_trace _ tr
  refine ⟨a+y, ?_, fun v => ?_⟩
  · rw [map_add,hy,map_sub,AlgHom.commutes,add_sub_cancel]
  rw [map_add, ←sub_sub, sub_eq_add_neg (_ - _)]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
  · exact (ha v).trans (ArchPart.one_le_denomBound v)
  · exact (norm_neg _).trans_le (hv v)
lemma norm_le_of_orthogonal (x : Adele K) (hx : archPart x = 0)
    (h : ∀ a : 𝓞 K, psi (x * algebraMap K _ (a : K)) = 1)
    (v : FinPlace K) :
    ‖x (.fin v)‖ ≤ ArchPart.denomBound v := by
  obtain ⟨z,hz,hv⟩ := near_principal x h
  have hz0 := (algebraMap K (ArchPart K)).injective (hz.symm.trans (hx.trans (map_zero _).symm))
  simpa [hz0] using hv v
lemma psi_separates (x : Adele K)
    (h : ∀ a : K, psi (x * algebraMap K _ a) = 1) :
    ∃ z : K, algebraMap K _ z = x := by
  obtain ⟨z,hz,-⟩ := near_principal x (fun a => h a)
  refine ⟨z, (sub_eq_zero.mp ?_).symm⟩
  let y := x - algebraMap K _ z
  have hy : archPart y = 0 := by rw [map_sub, hz, AlgHom.commutes, sub_self]
  change y = 0
  apply ext
  rintro (w|w)
  · exact congrFun hy w
  change y (.fin w) = 0
  have hb (a : K) : ‖y (.fin w)‖ * w.abv a ≤ ArchPart.denomBound w := by
    have hx : archPart (y * algebraMap K _ a) = 0 := by rw [map_mul,hy,zero_mul]
    have h' := norm_le_of_orthogonal _ hx (by
      intro b
      unfold y
      rw [mul_assoc, ← map_mul, sub_mul, AddChar.map_sub_eq_div, h, ← map_mul, psi_diag, div_one]) w
    simpa using h'
  by_contra hn
  obtain ⟨n,hn'⟩ := pow_unbounded_of_one_lt
    (ArchPart.denomBound w / ‖y (.fin w)‖) w.one_lt_step
  obtain ⟨a,ha⟩ := w.exists_abv_eq_step_zpow n
  rw [zpow_natCast] at ha
  rw [← ha, div_lt_iff₀' (norm_pos_iff.mpr hn)] at hn'
  exact hn'.not_ge (hb a)
end Adele
namespace Place
open Metric
variable (w : FinPlace K)
lemma norm_le_of_mem_dualBall (x : (fin w).Completion) (h : x ∈ (fin w).dualBall) :
    ‖x‖ ≤ ArchPart.denomBound w := by
  rw [← Adele.single_same (fin w) x]
  apply Adele.norm_le_of_orthogonal
  · funext v
    exact Adele.single_ne (by simp) x
  · intro a
    rw [mul_comm, Adele.mul_single, Adele.psi_single, mul_comm]
    exact h _ (Adele.finIntegral_diag a w)
lemma closedBall_subset_dualBall :
    closedBall 0 1 ⊆ (fin w).dualBall := by
  intro x hx y hy
  have hx' : ‖x‖ ≤ 1 := by simpa using hx
  exact psi_fin_eq_one w _ ((norm_mul ..).trans_le ((mul_le_of_le_one_left (norm_nonneg _) hx').trans hy))
lemma eventually_dualBall :
    ∀ᶠ w : FinPlace K in cofinite, (fin w).dualBall = closedBall 0 1 := by
  filter_upwards [ArchPart.eventually_denomBound] with w hw
  refine Subset.antisymm ?_ (closedBall_subset_dualBall w)
  intro x hx
  simpa [hw] using norm_le_of_mem_dualBall w x hx
lemma isCompact_dualBall : IsCompact (fin w).dualBall := by
  apply (isCompact_closedBall 0 (ArchPart.denomBound w)).of_isClosed_subset
  · unfold dualBall
    simp_rw [ofPred_forall]
    exact isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_eq ((Place.continuous_psi (fin w)).comp (continuous_id.mul continuous_const)) continuous_const
  · intro x hx
    simpa using norm_le_of_mem_dualBall w x hx
lemma exists_dual_radius :
    ∃ a : (fin w).Completionˣ, (fin w).dualBall = closedBall 0 ‖a.val‖ := by
  have h1 : 1 ∈ (fin w).dualBall := closedBall_subset_dualBall w (by simp)
  obtain ⟨x,hx,h⟩ := (isCompact_dualBall w).exists_isMaxOn ⟨1,h1⟩ continuous_norm.continuousOn
  have hx' : 1 ≤ ‖x‖ := by simpa using h h1
  have hx0 := zero_lt_one.trans_le hx'
  have hxne := norm_pos_iff.mp hx0
  refine ⟨Units.mk0 x hxne, Subset.antisymm ?_ ?_⟩
  · intro y hy; simpa using h hy
  · intro y hy z hz
    have hb : ‖y / x‖ ≤ 1 := by
      rw [norm_div, div_le_one hx0]; simpa using hy
    rw [show y*z = x*(y/x*z) by field_simp]
    exact hx _ ((norm_mul ..).trans_le ((mul_le_of_le_one_left (norm_nonneg _) hb).trans hz))
private lemma normalize_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let c := ENNReal.ofReal (positiveOrOne (Real.sqrt (a*b))⁻¹)
    c.toReal * a * (c.toReal * b) = 1 := by
  have hp : 0 < Real.sqrt (a*b) := by positivity
  dsimp
  rw [positiveOrOne, if_pos (inv_pos.mpr hp), ENNReal.toReal_ofReal (inv_pos.mpr hp).le,
    mul_mul_mul_comm, ← sq, inv_pow, Real.sq_sqrt (mul_pos ha hb).le,
    inv_mul_cancel₀ (mul_pos ha hb).ne']
lemma dx_dualBall :
    (fin w).dx.real (closedBall 0 1) * (fin w).dx.real (fin w).dualBall = 1 := by
  let μ : Measure (fin w).Completion := Measure.addHaar
  have hp := measure_closedBall_pos μ 0 zero_lt_one
  have hd := hp.trans_le (measure_mono (closedBall_subset_dualBall w))
  rw [dx, finDx]
  rw [measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply]
  apply normalize_eq
  · exact ENNReal.toReal_pos hp.ne' measure_closedBall_lt_top.ne
  · exact ENNReal.toReal_pos hd.ne' (isCompact_dualBall w).measure_lt_top.ne
lemma eventually_dx :
    ∀ᶠ w : FinPlace K in cofinite, (fin w).dx (closedBall 0 1) = 1 := by
  filter_upwards [eventually_dualBall] with w hw
  have h := dx_dualBall w
  rw [hw] at h
  rw [← ENNReal.toReal_eq_one_iff, ← measureReal_def]
  nlinarith [show 0 ≤ (fin w).dx.real (closedBall 0 1) from measureReal_nonneg]
lemma eventually_dx_subring :
    ∀ᶠ v : Place K in cofinite, v.dx (v.subring : Set _) = 1 := by
  apply eventually_iff_fin.mpr
  filter_upwards [eventually_dx] with w hw
  have e : ((fin w).subring : Set (fin w).Completion) = closedBall 0 1 := by ext; simp
  rwa [e]
end Place
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Fourier ===
section
noncomputable section
open Filter MeasureTheory Set NumberField
open scoped Classical Topology
namespace OAI.NumberTheory.Transcendence.Arith.Place
variable {K : Type*} [Field K] [NumberField K]
open Metric Function
section Finite
variable (w : FinPlace K)
lemma finite_induction {p : ((Completion (fin w)) → ℂ) → Prop} {f} (hf : (fin w).Test f)
    (zero : p 0)
    (add : ∀ g h, p g → p h → p (g + h))
    (ballCase : ∀ (x : (Completion (fin w))) (a : (Completion (fin w))ˣ) (z : ℂ),
      p ((closedBall x ‖a.val‖).indicator (fun _ => z))) :
    p f := by
  have hc : IsCompact (tsupport f) := hf.2
  obtain ⟨δ,hδ,h⟩ := lebesgue_number_lemma_of_metric hc hf.1.isOpen_fiber
    (fun x _ => mem_iUnion.mpr ⟨f x,rfl⟩)
  obtain ⟨a,ha,ha'⟩ := NormedField.exists_norm_lt (Completion (fin w)) hδ
  let I := {s : Set (Completion (fin w)) // ∃ x z, s = closedBall x ‖a‖ ∧ ∀ y ∈ s, f y = z}
  let U : I → Set (Completion (fin w)) := Subtype.val
  have op (i : I) : IsOpen (U i) := by
    obtain ⟨_,x,z,rfl,-⟩ := i
    exact (IsUltrametricDist.isClopen_closedBall x ha.ne').isOpen
  have cover : tsupport f ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨z,hz⟩ := h x hx
    exact mem_iUnion.mpr ⟨⟨_, x, z, rfl, fun y hy => hz (closedBall_subset_ball ha' hy)⟩,
      mem_closedBall_self ha.le⟩
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover U op cover
  have disj : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    rintro ⟨_,x,z,rfl,_⟩ ⟨_,y,z',rfl,_⟩ ne
    exact (IsUltrametricDist.closedBall_eq_or_disjoint x y ‖a‖).resolve_left
      (fun he => ne (Subtype.ext he))
  have he : ∑ i ∈ t, (U i).indicator f = f := by
    funext y
    rw [Finset.sum_apply]
    by_cases hy : f y = 0
    · simp [indicator,hy]
    obtain ⟨i,hi,hiy⟩ := mem_iUnion₂.mp (ht (subset_tsupport f hy))
    rw [Finset.sum_eq_single_of_mem i hi, indicator_of_mem hiy]
    intro j _ hji
    exact indicator_of_notMem (fun hj => disjoint_left.mp (disj hji) hj hiy) _
  rw [← he]
  apply Finset.sum_induction _ p add zero
  rintro ⟨_,x,z,rfl,hz⟩ _
  change p ((closedBall x ‖a‖).indicator f)
  rw [indicator_congr hz]
  exact ballCase x (Units.mk0 a (norm_pos_iff.mp ha)) z
end Finite
section
variable {v : Place K} {f g : v.Completion → ℂ}
lemma Test.integrable_psi (hf : v.Test f) (x) :
    Integrable (fun y => f y * v.psi (-(x*y))) v.dx := by
  have hc := hf.continuous
  exact hf.integrable.mono
    (hc.mul (v.continuous_psi.comp (continuous_const.mul continuous_id).neg)).aestronglyMeasurable
    (by simp)
lemma fourier_add (hf : v.Test f) (hg : v.Test g) :
    v.fourier (f+g) = v.fourier f + v.fourier g := by
  funext x
  simp only [fourier,Pi.add_apply,add_mul]
  exact integral_add (hf.integrable_psi x) (hg.integrable_psi x)
variable (v f)
lemma fourier_zero : v.fourier 0 = 0 := by ext; simp [fourier]
lemma fourier_apply_zero : v.fourier f 0 = ∫ y, f y ∂v.dx := by simp [fourier]
lemma fourier_mul (z : ℂ) :
    v.fourier (fun y => z * f y) = fun x => z * v.fourier f x := by
  funext x; simp only [fourier,mul_assoc,integral_const_mul]
lemma fourier_translate (b : v.Completion) :
    v.fourier (fun y => f (y-b)) = fun x => v.fourier f x * v.psi (-(x*b)) := by
  funext x
  unfold fourier
  rw [← integral_mul_const, ← integral_add_right_eq_self _ b]
  simp only [add_sub_cancel_right, mul_add, neg_add, AddChar.map_add_eq_mul, mul_assoc]
lemma fourier_modulate (b x : v.Completion) :
    v.fourier (fun y => f y * v.psi (-(y*b))) x = v.fourier f (b+x) := by
  simp only [fourier, add_mul, neg_add, AddChar.map_add_eq_mul, mul_assoc, mul_comm b]
lemma fourier_indicator (s t : Set v.Completion) (hs : MeasurableSet s)
    (h : ∀ b ∈ s, ∀ y, y-b ∈ s ↔ y ∈ s)
    (ht : ∀ x, x ∈ t ↔ ∀ y ∈ s, v.psi (x*y) = 1) (z : ℂ) :
    v.fourier (s.indicator (fun _ => z)) = t.indicator (fun _ => v.dx.real s * z) := by
  funext x
  by_cases hx : x ∈ t
  · rw [indicator_of_mem hx, fourier]
    have eq (y) :
        s.indicator (fun _ => z) y * v.psi (-(x*y)) = s.indicator (fun _ => z) y := by
      by_cases hy : y ∈ s
      · rw [AddChar.map_neg_eq_inv, (ht x).mp hx y hy, inv_one, mul_one]
      simp [hy]
    simp_rw [eq, integral_indicator hs, setIntegral_const, Complex.real_smul]
  rw [indicator_of_notMem hx]
  rw [ht] at hx
  push Not at hx
  obtain ⟨b,hb,hxb⟩ := hx
  have htr := congrFun (v.fourier_translate (s.indicator (fun _ => z)) b) x
  have eq : (fun y => s.indicator (fun _ => z) (y-b)) = s.indicator (fun _ => z) := by
    funext y
    simp only [indicator,h b hb]
  rw [eq, AddChar.map_neg_eq_inv] at htr
  by_contra hn
  exact hxb (by simpa using (mul_eq_left₀ hn).mp htr.symm)
end
section
variable (w : FinPlace K)
lemma dual_dual (x : (Completion (fin w))) :
    x ∈ closedBall (0:(Completion (fin w))) 1 ↔ ∀ y ∈ (fin w).dualBall, (fin w).psi (x*y) = 1 := by
  simp only [mem_closedBall,dist_zero_right]
  constructor
  · intro hx y hy
    rw [mul_comm]
    exact hy _ hx
  intro h
  obtain ⟨a,ha⟩ := exists_dual_radius w
  have hx : x * a.val ∈ (fin w).dualBall := by
    intro y hy
    rw [mul_assoc]
    apply h
    rw [ha,mem_closedBall,dist_zero_right,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hy
  rw [ha,mem_closedBall,dist_zero_right,norm_mul] at hx
  exact le_of_mul_le_mul_right (by rwa [one_mul]) (norm_pos_iff.mpr a.ne_zero)
private lemma stable (r : ℝ) (b : (Completion (fin w))) (hb : b ∈ closedBall (0:(Completion (fin w))) r) (y : (Completion (fin w))) :
    y-b ∈ closedBall (0:(Completion (fin w))) r ↔ y ∈ closedBall (0:(Completion (fin w))) r := by
  rw [mem_closedBall,dist_zero_right, IsUltrametricDist.closedBall_eq_of_mem hb,
    mem_closedBall,dist_eq_norm]
lemma basic_eq_closedBall :
    (fin w).basic = (closedBall (0:(Completion (fin w))) 1).indicator (fun _ => 1) := by
  funext x; simp [basic,indicator]
lemma fourier_basic_fin :
    (fin w).fourier (fin w).basic = (fin w).dualBall.indicator
      (fun _ => ((fin w).dx.real (closedBall 0 1) : ℂ)) := by
  rw [basic_eq_closedBall, fourier_indicator _ _ (fin w).dualBall measurableSet_closedBall
    (stable w 1), mul_one]
  intro x
  simp [dualBall]
lemma fourier_fourier_basic_fin :
    (fin w).fourier ((fin w).fourier (fin w).basic) = (fin w).basic := by
  rw [fourier_basic_fin, fourier_indicator _ _ _ (isCompact_dualBall w).measurableSet _
    (dual_dual w), basic_eq_closedBall, ← Complex.ofReal_mul,
    mul_comm, dx_dualBall, Complex.ofReal_one]
  obtain ⟨a,ha⟩ := exists_dual_radius w
  rw [ha]
  exact stable w _
lemma fourier_basic :
    ∀ᶠ v : Place K in cofinite, v.fourier v.basic = v.basic := by
  rw [eventually_iff_fin]
  filter_upwards [eventually_dualBall,eventually_dx] with w hw hv
  rw [fourier_basic_fin, basic_eq_closedBall, hw, measureReal_def, hv]
  simp
lemma basic_scaled (a : (Completion (fin w))ˣ) (x : (Completion (fin w))) :
    (fin w).basic (a.val⁻¹ * x) = if ‖x‖ ≤ ‖a.val‖ then 1 else 0 := by
  rw [basic,indicator]
  simp only [mem_ofPred, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr a.ne_zero), mul_one]
lemma exists_fourier_basic_scaled :
    ∃ (a : (Completion (fin w))ˣ) (z : ℂ), (fin w).fourier (fin w).basic =
      fun x => z * (fin w).basic (a.val * x) := by
  obtain ⟨a,ha⟩ := exists_dual_radius w
  refine ⟨a⁻¹, ((fin w).dx.real (closedBall 0 1) : ℂ), ?_⟩
  funext x
  rw [fourier_basic_fin, ha, Units.val_inv_eq_inv_val, basic_scaled]
  simp [indicator]
private structure Inverts (f : (Completion (fin w)) → ℂ) : Prop where
  test : (fin w).Test f
  test_hat : (fin w).Test ((fin w).fourier f)
  inversion : ∀ x, (fin w).fourier ((fin w).fourier f) x = f (-x)
private lemma basic_inverts : Inverts w (fin w).basic where
  test := test_basic _
  test_hat := by
    obtain ⟨a,z,he⟩ := exists_fourier_basic_scaled w
    rw [he]
    exact ((test_basic w).dilate a).const_mul z
  inversion x := by rw [fourier_fourier_basic_fin]; simp [basic,indicator]
private lemma zero_inverts : Inverts w 0 where
  test := test_zero _
  test_hat := by rw [fourier_zero]; exact test_zero _
  inversion _ := by rw [fourier_zero,fourier_zero]; rfl
variable {w} {f g : (fin w).Completion → ℂ}
private lemma Inverts.add (hf : Inverts w f) (hg : Inverts w g) : Inverts w (f+g) where
  test := hf.test.add hg.test
  test_hat := by rw [fourier_add hf.test hg.test]; exact hf.test_hat.add hg.test_hat
  inversion x := by
    rw [fourier_add hf.test hg.test, fourier_add hf.test_hat hg.test_hat, Pi.add_apply,
      hf.inversion,hg.inversion]
    rfl
private lemma Inverts.const_mul (hf : Inverts w f) (z : ℂ) :
    Inverts w (fun y => z * f y) where
  test := hf.test.const_mul z
  test_hat := by rw [fourier_mul]; exact hf.test_hat.const_mul z
  inversion x := by simp only [fourier_mul, hf.inversion]
private lemma Inverts.translate (hf : Inverts w f) (b : (Completion (fin w))) :
    Inverts w (fun y => f (y-b)) where
  test := by
    let e := Homeomorph.subRight b
    have h := hf.test.1.comp_continuous e.continuous
    exact ⟨h,hf.test.2.comp_homeomorph e⟩
  test_hat := by
    rw [fourier_translate]
    let g (x : (Completion (fin w))) := (fin w).psi (-(x*b))
    have hc : Continuous (fun x : (Completion (fin w)) => -(x*b)) := (continuous_id.mul continuous_const).neg
    have hg := (locallyConstant_psi_fin w).comp_continuous hc
    change IsLocallyConstant g at hg
    exact ⟨hf.test_hat.1.mul hg, hf.test_hat.2.mul_right (f' := g)⟩
  inversion x := by
    rw [fourier_translate, fourier_modulate, hf.inversion, neg_add_rev, ← sub_eq_add_neg]
private lemma Inverts.dilate (hf : Inverts w f) (a : (Completion (fin w))ˣ) :
    Inverts w (fun y => f (a.val * y)) := by
  have e := funext (fourier_dilate (fin w) f a)
  rw [← Units.val_inv_eq_inv_val] at e
  refine ⟨hf.test.dilate a, ?_, fun x => ?_⟩
  · rw [e]
    exact (hf.test_hat.dilate a⁻¹).const_mul _
  rw [e, fourier_mul]
  dsimp only
  rw [fourier_dilate, hf.inversion, Units.val_inv_eq_inv_val,
    inv_inv, map_inv₀, Complex.ofReal_inv, inv_inv, inv_mul_cancel_left₀, mul_neg]
  exact_mod_cast ((fin w).moduleCharacter_pos a).ne'
private lemma inverts_of_finite (hf : (fin w).Test f) : Inverts w f := by
  refine finite_induction w (p := Inverts w) hf (zero_inverts _) (fun _ _ => Inverts.add)
    (fun x a z => ?_)
  have he : (closedBall x ‖a.val‖).indicator (fun _ => z) =
      fun y => z * (fin w).basic ((a⁻¹).val * (y-x)) := by
    funext y
    rw [Units.val_inv_eq_inv_val,basic_scaled]
    simp [indicator,dist_eq_norm]
  rw [he]
  exact (((basic_inverts w).dilate a⁻¹).translate x).const_mul z
end
open scoped FourierTransform SchwartzMap ComplexConjugate
namespace Infinity
private lemma mathlib_inversion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (f : 𝓢(E, ℂ)) (x : E) :
    𝓕 (𝓕 (f : E → ℂ)) x = f (-x) := by
  have h := congrArg (fun g : 𝓢(E, ℂ) => g (-x)) (FourierPair.fourierInv_fourier_eq (F := 𝓢(E, ℂ)) f)
  simpa only [SchwartzMap.fourierInv_coe,SchwartzMap.fourier_coe,
    Real.fourierInv_eq_fourier_neg, neg_neg] using h
variable {w : InfinitePlace K}
lemma test_iff_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (inf w).Completion ≃L[ℝ] E) (f : (inf w).Completion → ℂ) :
    (inf w).Test f ↔ ∃ g : 𝓢(E, ℂ), f = (fun x => g (e x)) := by
  constructor
  · rintro ⟨g,rfl⟩
    refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e.symm g, ?_⟩
    funext x
    change g x = g (e.symm (e x))
    rw [e.symm_apply_apply]
  · rintro ⟨g,rfl⟩
    exact ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e g, rfl⟩
lemma test_iff_real (hw : w.IsReal) (f : (inf w).Completion → ℂ) :
    (inf w).Test f ↔ ∃ g : 𝓢(ℝ, ℂ), f = (fun x => g (equivReal hw x)) :=
  test_iff_comp (equivReal hw).toLinearEquiv.toContinuousLinearEquiv _
lemma test_iff_complex (hw : w.IsComplex) (f : (inf w).Completion → ℂ) :
    (inf w).Test f ↔ ∃ g : 𝓢(ℂ, ℂ), f = (fun x => g (equivComplex hw x)) :=
  test_iff_comp (equivComplex hw).toLinearEquiv.toContinuousLinearEquiv _
lemma fourier_real (hw : w.IsReal) (f : ℝ → ℂ) :
    (inf w).fourier (fun x => f (equivReal hw x)) = fun x => 𝓕 f (equivReal hw x) := by
  funext x
  rw [fourier, integral_dx_real hw, Real.fourier_real_eq]
  congr 1
  funext y
  rw [AlgEquiv.apply_symm_apply, psi_inf_real hw, map_neg, map_mul,
    AlgEquiv.apply_symm_apply, mul_comm _ y, mul_comm (f y)]
  rfl
private lemma inversion_real (hw : w.IsReal) (f) (hf : (inf w).Test f) :
    (inf w).Test ((inf w).fourier f) ∧
    ∀ x, (inf w).fourier ((inf w).fourier f) x = f (-x) := by
  obtain ⟨g,rfl⟩ := (test_iff_real hw _).mp hf
  rw [fourier_real, fourier_real, test_iff_real hw]
  exact ⟨⟨𝓕 g,rfl⟩, fun x => by simpa using mathlib_inversion g (equivReal hw x)⟩
lemma psi_inf_complex (hw : w.IsComplex) (x) :
    (inf w).psi x = Thesis.phase (2 * (equivComplex hw x).re) := by
  rw [psi_inf]
  change Thesis.phase (((inf w).deg : ℝ) * (embedding w x).re) = _
  rw [degComplex hw, equivComplex_apply, Nat.cast_ofNat]
lemma fourier_complex (hw : w.IsComplex) (f : ℂ → ℂ) :
    (inf w).fourier (fun x => f (equivComplex hw x)) =
      fun x => 2 * 𝓕 f (conj (equivComplex hw (2 * x))) := by
  funext x
  rw [fourier, integral_dx_complex hw, Complex.real_smul, Complex.ofReal_ofNat, Real.fourier_eq]
  congr 2
  funext y
  have h : inner ℝ y (conj (equivComplex hw (2*x))) = 2 * (equivComplex hw x * y).re := by
    rw [Complex.inner, ← map_mul, Complex.conj_re, map_mul, map_ofNat, mul_assoc]
    simp only [two_mul,Complex.add_re]
  rw [h, psi_inf_complex hw, AlgEquiv.apply_symm_apply, map_neg, map_mul (equivComplex hw),
    AlgEquiv.apply_symm_apply, Complex.neg_re, mul_neg, mul_comm (f y)]
  rfl
private lemma complex_dual (hw : w.IsComplex) (f : 𝓢(ℂ, ℂ)) :
    let g (x : (inf w).Completion) := 2 * f (conj (equivComplex hw (2*x)))
    (inf w).Test g ∧ ∀ x, (inf w).fourier g x = 𝓕 f (equivComplex hw x) := by
  let a : (inf w).Completionˣ := Units.mk0 2 two_ne_zero
  let h : ℂ → ℂ := f ∘ Complex.conjLIE
  let k (y) := h (equivComplex hw y)
  have hk : (inf w).Test k := (test_iff_complex hw _).mpr
    ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
      Complex.conjLIE.toContinuousLinearEquiv f, rfl⟩
  refine ⟨(hk.dilate a).const_mul 2, fun x => ?_⟩
  change (inf w).fourier (fun y => 2 * k (a.val*y)) x = _
  have hd : (inf w).moduleCharacter a = 4 := by
    rw [moduleComplex hw]
    change ‖equivComplex hw 2‖ ^ 2 = 4
    rw [map_ofNat]; norm_num
  have he : 2 * (a.val⁻¹ * x) = x := mul_inv_cancel_left₀ a.ne_zero _
  rw [fourier_mul]
  dsimp only
  rw [fourier_dilate, hd, fourier_complex hw h]
  dsimp only [h]
  rw [he, Real.fourier_comp_linearIsometry, Complex.conjLIE_apply, starRingEnd_self_apply,
    ← SchwartzMap.fourier_coe]
  push_cast
  ring
private lemma inversion_complex (hw : w.IsComplex) (f) (hf : (inf w).Test f) :
    (inf w).Test ((inf w).fourier f) ∧
    ∀ x, (inf w).fourier ((inf w).fourier f) x = f (-x) := by
  obtain ⟨g,rfl⟩ := (test_iff_complex hw _).mp hf
  obtain ⟨h,e⟩ := complex_dual hw (𝓕 g)
  rw [fourier_complex, ← SchwartzMap.fourier_coe]
  refine ⟨h, fun x => ?_⟩
  rw [e x, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
    mathlib_inversion]
  simp only [map_neg]
end Infinity
variable {v : Place K} {f : v.Completion → ℂ}
lemma Test.inversion (hf : v.Test f) :
    v.Test (v.fourier f) ∧ ∀ x, v.fourier (v.fourier f) x = f (-x) := by
  cases v with
  | fin w =>
    exact ⟨(inverts_of_finite hf).test_hat,(inverts_of_finite hf).inversion⟩
  | inf w =>
    rcases w.isReal_or_isComplex with h|h
    · exact Infinity.inversion_real h _ hf
    · exact Infinity.inversion_complex h _ hf
lemma Test.fourier (hf : v.Test f) : v.Test (v.fourier f) := hf.inversion.1
lemma Test.fourier_fourier (hf : v.Test f) (x) :
    v.fourier (v.fourier f) x = f (-x) := hf.inversion.2 x
end OAI.NumberTheory.Transcendence.Arith.Place
namespace OAI.NumberTheory.Transcendence.Arith.Thesis
variable {K : Type*} [Field K] [NumberField K] {f : Tests K}
lemma Test.hat (hf : Test f) : Test (hat f) where
  each v := (hf.each v).fourier
  basic := by
    filter_upwards [hf.basic, Place.fourier_basic] with v hv hb
    rw [Thesis.hat,hv,hb]
lemma tensor_hat_hat (hf : Test f) (x) :
    tensor (hat (hat f)) x = tensor f (-x) := by
  exact finprod_congr (fun v => (hf.each v).fourier_fourier (x v))
lemma tensor_hat_dilate (hf : Test f) (t : Idele K) (x) :
    tensor (hat (dilate f t)) x = (Idele.moduleCharacter t : ℂ)⁻¹ *
      tensor (hat f) (Idele.toAdele (t⁻¹) * x) := by
  unfold tensor
  rw [Idele.moduleCharacter_def]
  have ht := t.finite_moduleCharacter
  rw [show ((∏ᶠ v : Place K, v.moduleCharacter (t v) : ℝ) : ℂ) = _
        from map_finprod Complex.ofRealHom ht,
    ← finprod_inv_distrib, ← finprod_mul_distrib _ (hf.hat.finite _)]
  · refine finprod_congr fun v => ?_
    change _ = _ * v.fourier (f v) (((t v)⁻¹).val * x v)
    rw [Units.val_inv_eq_inv_val]
    exact v.fourier_dilate (f v) (t v) (x v)
  · exact (ht.fun_comp (map_one Complex.ofRealHom)).inv
end OAI.NumberTheory.Transcendence.Arith.Thesis
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Spec ===
section
noncomputable section
open Filter MeasureTheory Set NumberField
open scoped Classical Topology
namespace OAI.NumberTheory.Transcendence.Arith.Thesis
open CFT
universe u
public class Theory : Prop where
  dmul_inf {K : Type u} [Field K] [NumberField K] (w : InfinitePlace K) :
    (Place.inf w).dmul = (Place.inf w).densityDmul
  integrable_dmul {K : Type u} [Field K] [NumberField K] (v : Place K) (hv : v.IsInf) (f : v.Completionˣ → ℂ)
      (hm : Measurable f) :
    Integrable f v.dmul ↔
      Integrable (fun x => f (unitOf x) / v.moduleCharacter x) v.dx
  integral_dmul {K : Type u} [Field K] [NumberField K] (v : Place K) (hv : v.IsInf) (f : v.Completionˣ → ℂ)
      (hm : Measurable f) :
    ∫ t, f t ∂v.dmul =
      ∫ x, f (unitOf x) / v.moduleCharacter x ∂v.dx
  dmul_units {K : Type u} [Field K] [NumberField K] (v : FinPlace K) :
    (Place.fin v).dmul ((Place.fin v).subgroup : Set _) = 1
  map_mul_dx {K : Type u} [Field K] [NumberField K] (v : Place K) (a : v.Completionˣ) :
    Measure.map (fun x => a.val * x) v.dx =
      ENNReal.ofReal ((v.moduleCharacter a)⁻¹) • v.dx
  fourier_test {K : Type u} [Field K] [NumberField K] {v : Place K} {f : v.Completion → ℂ} (hf : v.Test f) :
    v.Test (v.fourier f)
  fourier_fourier {K : Type u} [Field K] [NumberField K] {v : Place K} {f : v.Completion → ℂ} (hf : v.Test f) (x) :
    v.fourier (v.fourier f) x = f (-x)
  fourier_dilate {K : Type u} [Field K] [NumberField K] (v : Place K) (f : v.Completion → ℂ)
      (a : v.Completionˣ) (x) :
    v.fourier (fun y => f (a.val * y)) x =
      ((v.moduleCharacter a : ℝ) : ℂ)⁻¹ * v.fourier f (a.val⁻¹ * x)
  fourier_basic {K : Type u} [Field K] [NumberField K] :
    ∀ᶠ v : Place K in cofinite, v.fourier v.basic = v.basic
  localZeta_integrable {K : Type u} [Field K] [NumberField K] (ψ : Hecke K)
      {v : Place K} {f : v.Completion → ℂ} (hf : v.Test f)
      {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun x : v.Completionˣ => f x * ψ.localTwist v s x) v.dmul
  localZeta_basic {K : Type u} [Field K] [NumberField K] (ψ : Hecke K) (w : FinPlace K)
      (h : ψ.Unramified w) {s : ℂ} (hs : 0 < s.re) :
    ψ.localZeta (Place.fin w) (Place.fin w).basic s =
      (ψ.eulerDen w s)⁻¹
  localZeta_unitTest {K : Type u} [Field K] [NumberField K] (ψ : Hecke K) (w : FinPlace K) (s) :
    ψ.localZeta (Place.fin w)
      (CFT.Char.unitTest _ ((ψ.component (Place.fin w))⁻¹)) s = 1
  integrable_periodize {K : Type u} [Field K] [NumberField K] {f : Idele K → ℂ} (hf : Integrable f (Idele.dmul K)) :
    Integrable (Idele.periodize f) (Idele.classSlice K)
  integral_periodize {K : Type u} [Field K] [NumberField K] {f : Idele K → ℂ} (hf : Integrable f (Idele.dmul K)) :
    ∫ t, Idele.periodize f t ∂Idele.classSlice K = ∫ t, f t ∂Idele.dmul K
  periodize_bound {K : Type u} [Field K] [NumberField K] {f : Idele K → ℂ} (hf : Integrable f (Idele.dmul K)) :
    ∫ t, ‖Idele.periodize f t‖ ∂Idele.classSlice K ≤ ∫ t, ‖f t‖ ∂Idele.dmul K
  tensorMul_integrals {K : Type u} [Field K] [NumberField K] (f : ∀ v : Place K, v.Completionˣ → ℂ)
      (hm : ∀ v, Measurable (f v)) (hi : ∀ v, Integrable (f v) v.dmul)
      (he : ∀ᶠ v in cofinite,
        f v = (v.subgroup : Set _).indicator (fun _ => 1)) :
    Integrable (tensorMul f) (Idele.dmul K) ∧
    (∫ t, tensorMul f t ∂Idele.dmul K) = (∏ᶠ v, ∫ x, f v x ∂v.dmul) ∧
    (∫ t, ‖tensorMul f t‖ ∂Idele.dmul K) = ∏ᶠ v, ∫ x, ‖f v x‖ ∂v.dmul
  summable_height {K : Type u} [Field K] [NumberField K] :
    Summable (fun x : K => ((Adele.height (algebraMap K (Adele K) x))^3)⁻¹)
  summable_test {K : Type u} [Field K] [NumberField K] {f : Tests K} (hf : Test f) :
    Summable (fun x : K => tensor f (algebraMap K (Adele K) x))
  hat_test {K : Type u} [Field K] [NumberField K] {f : Tests K} (hf : Test f) :
    Test (hat f)
  poisson {K : Type u} [Field K] [NumberField K] {f : Tests K} (hf : Test f) :
    ∑' x : K, tensor f (algebraMap K (Adele K) x) =
      ∑' x : K, tensor (hat f) (algebraMap K (Adele K) x)
  prod_psi {K : Type u} [Field K] [NumberField K] (x : K) :
    ∏ᶠ v : Place K, v.psi (algebraMap K v.Completion x) = 1
  prod_zetaTwist {K : Type u} [Field K] [NumberField K] (ψ : Hecke K) (s) (t : Idele K) :
    Function.HasFiniteMulSupport (fun v => ψ.localTwist v s (t v)) ∧
    ψ.zetaTwist s t = ∏ᶠ v, ψ.localTwist v s (t v)
  thetaZeta_integrable {K : Type u} [Field K] [NumberField K] (ψ : Hecke K)
      {f : Tests K} (hf : Test f) (h₀ : tensor f 0 = 0) (h₁ : tensor (hat f) 0 = 0) (s) :
    Integrable (fun t => theta f t * ψ.zetaTwist s t) (Idele.classSlice K)
  thetaZeta_analytic {K : Type u} [Field K] [NumberField K] (ψ : Hecke K)
      {f : Tests K} (hf : Test f) (h₀ : tensor f 0 = 0) (h₁ : tensor (hat f) 0 = 0) (s) :
    AnalyticAt ℂ (ψ.thetaZeta f) s
  thetaZeta_hasProd {K : Type u} [Field K] [NumberField K] (ψ : Hecke K)
      {f : Tests K} (hf : Test f) (h₀ : tensor f 0 = 0)
      {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v => ψ.localZeta v (f v) s) (ψ.thetaZeta f s)
variable {K : Type u} [Field K] [NumberField K]
lemma hasProd_places {M : Type*} [CommMonoid M] [TopologicalSpace M] [ContinuousMul M]
    (f : Place K → M) {p : M} (h : HasProd (fun v => f (.fin v)) p) :
    HasProd f ((∏ v, f (.inf v)) * p) := by
  let e : InfinitePlace K ⊕ FinPlace K ≃ Place K :=
    { toFun := Sum.elim Place.inf Place.fin
      invFun := fun v =>
        match v with
        | .inf w => .inl w
        | .fin w => .inr w
      left_inv := by intro x; cases x <;> rfl
      right_inv := by intro x; cases x <;> rfl }
  apply e.hasProd_iff.mp
  exact HasProd.sum (hasProd_fintype _) h
lemma hasProd_places_except {M : Type*} [CommMonoid M] [TopologicalSpace M] [ContinuousMul M]
    (f : Place K → M) (S : Finset (FinPlace K)) {p : M}
    (h : HasProd (fun v => if v ∈ S then 1 else f (.fin v)) p) :
    HasProd f ((∏ v, f (.inf v)) * ((∏ v ∈ S, f (.fin v)) * p)) := by
  apply hasProd_places
  have hS : HasProd (fun v => if v ∈ S then f (.fin v) else 1) (∏ v ∈ S, f (.fin v)) := by
    have eq : (∏ v ∈ S, if v ∈ S then f (.fin v) else 1) = ∏ v ∈ S, f (.fin v) :=
      Finset.prod_congr rfl fun _ hv => if_pos hv
    rw [←eq]
    exact hasProd_prod_of_ne_finset_one (fun _ hv => if_neg hv)
  convert! hS.mul h using 1
  funext v; by_cases hv : v ∈ S <;> simp [hv]
lemma Theory.thetaZeta_eq [Theory.{u}] [LTheory.{u}] (ψ : Hecke K)
    {f : Tests K} (hf : Test f) (h₀ : tensor f 0 = 0)
    (S : Finset (FinPlace K))
    (hu : ∀ v ∉ S, ψ.Unramified v)
    (hb : ∀ v ∉ S, f (.fin v) = (Place.fin v).basic)
    {s : ℂ} (hs : 1 < s.re) :
    ψ.thetaZeta f s =
      (∏ v, ψ.localZeta (.inf v) (f (.inf v)) s) *
      ((∏ v ∈ S, ψ.localZeta (.fin v) (f (.fin v)) s) * ψ.L S s) := by
  refine (Theory.thetaZeta_hasProd ψ hf h₀ hs).unique (hasProd_places_except _ S ?_)
  convert! ψ.L_hasProd S hs using 1
  funext v
  by_cases hv : v ∈ S
  · simp [hv]
  simpa only [if_neg hv, hb v hv] using
    Theory.localZeta_basic ψ v (hu v hv) (zero_lt_one.trans hs)
end OAI.NumberTheory.Transcendence.Arith.Thesis
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.Wave ===
section
noncomputable section
open Filter MeasureTheory
open scoped SchwartzMap ContDiff Real
namespace OAI.NumberTheory.Transcendence.Wave
theorem gaussian_decay {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r → (1 + r)^n * Real.exp (-a*r^2) ≤ C := by
  refine ⟨Real.exp ((n:ℝ)^2/(4*a)), (Real.exp_pos _).le, fun r hr => ?_⟩
  calc
    _ ≤ Real.exp r ^ n * Real.exp (-a*r^2) := by
      gcongr
      simpa [add_comm] using Real.add_one_le_exp r
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp,
        le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg ((n:ℝ)-2*a*r)]
section
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a : ℝ}
public def realSchwartz (ha : 0 < a) : 𝓢(E, ℝ) where
  toFun x := Real.exp (-a*‖x‖^2)
  smooth' := Real.contDiff_exp.comp
    (show Function.HasTemperateGrowth (fun x : E => -a*‖x‖^2) from by fun_prop).1
  decay' m n := by
    let f (x : E) := -a*‖x‖^2
    have ht : Function.HasTemperateGrowth f := by unfold f; fun_prop
    obtain ⟨k,D,hD,h⟩ := ht.norm_iteratedFDeriv_le_uniform n
    obtain ⟨C,hC,hc⟩ := gaussian_decay ha (m+k*n)
    refine ⟨C * n.factorial * (D+1)^n, fun x => ?_⟩
    calc
      _ ≤ (1+‖x‖)^m * (n.factorial * Real.exp (f x) * ((D+1)*(1+‖x‖)^k)^n) := by
        refine mul_le_mul (by gcongr; simp) ?_ (norm_nonneg _) (by positivity)
        refine norm_iteratedFDeriv_comp_le Real.contDiff_exp ht.1 (mod_cast le_top) x ?_ ?_
        · intro i hi
          rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
            Real.iter_deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le]
        · intro i hi hi'
          have h1 : 1 ≤ (D+1)*(1+‖x‖)^k :=
            one_le_mul_of_one_le_of_one_le (by simpa) (one_le_pow₀ (by simp))
          exact (h i hi' x).trans (le_trans (by gcongr; simp) (le_self_pow₀ h1 (by omega)))
      _ = ((1+‖x‖)^(m+k*n) * Real.exp (f x)) * n.factorial * (D+1)^n := by
        rw [pow_add, pow_mul, mul_pow (D+1)]
        ring
      _ ≤ _ := by gcongr; exact hc _ (norm_nonneg _)
public def schwartz (ha : 0 < a) : 𝓢(E, ℂ) :=
  SchwartzMap.postcompCLM Complex.ofRealCLM (realSchwartz E ha)
end
public def a : ℝ := (2*π)⁻¹
theorem a_positive : 0 < a := by unfold a; positivity
public def H : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | 1 => fun x => x
  | k+2 => fun x => x * H (k+1) x - (k+1 : ℝ)*a * H k x
variable (k : ℕ)
theorem H_zero (x : ℝ) : H 0 x = 1 := by rw [H]
theorem H_one (x : ℝ) : H 1 x = x := by rw [H]
theorem H_step (x : ℝ) :
    H (k+2) x = x * H (k+1) x - (k+1 : ℝ)*a * H k x := by rw [H]
theorem H_temperate : Function.HasTemperateGrowth (H k) := by
  induction k using Nat.twoStepInduction with
  | zero => rw [H]; fun_prop
  | one => rw [H]; fun_prop
  | more k ih ih' => rw [H]; fun_prop
theorem H_neg (x : ℝ) : H k (-x) = (-1)^k * H k x := by
  induction k using Nat.twoStepInduction with
  | zero => simp [H_zero]
  | one => simp [H_one]
  | more k ih ih' =>
    rw [H_step, H_step k x, ih, ih', pow_succ _ k, pow_add]
    ring
theorem H_deriv (x : ℝ) :
    HasDerivAt (H k) (2*π * (x * H k x - H (k+1) x)) x := by
  have ha : 2*π*a = 1 := by unfold a; field_simp
  induction k using Nat.twoStepInduction with
  | zero => simp [H]; exact hasDerivAt_const _ _
  | one =>
    rw [H_step]
    simp [H,ha]
    exact hasDerivAt_id' x
  | more k ih ih' =>
    rw [show k+2+1 = k+1+2 from rfl, H_step (k+1), H]
    convert! ((hasDerivAt_id' x).mul ih').sub (ih.const_mul _) using 1
    rw [H_step]
    push_cast
    linear_combination H (k+1) x * ha
public def gaussian (x : ℝ) := Real.exp (-π*x^2)
public def G (y x : ℝ) := H k (x+y) * (gaussian x * gaussian y)
theorem G_neg (y x : ℝ) : G k (-y) (-x) = (-1)^k * G k y x := by
  rw [G, G, ← neg_add, H_neg]
  simp [gaussian, mul_assoc]
theorem G_step (y x : ℝ) :
    G (k+2) y x = (x+y)*G (k+1) y x - (k+1 : ℝ)*a * G k y x := by
  rw [G, H_step, G, G]
  ring
theorem G_deriv {x y : ℝ → ℝ} {x' y' t : ℝ} (hx : HasDerivAt x x' t)
    (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s => G k (y s) (x s))
      (2*π*((x'*y t+y'*x t)*G k (y t) (x t) - (x'+y')*G (k+1) (y t) (x t))) t := by
  unfold G gaussian
  convert! ((H_deriv k _).comp t (hx.add hy)).mul
    ((((hx.pow 2).const_mul _).exp).mul (((hy.pow 2).const_mul _).exp)) using 1
  simp only [Function.comp_apply, Pi.pow_apply, Pi.add_apply, Pi.mul_apply]
  ring
theorem G_schwartz (y : ℝ) :
    ∃ f : 𝓢(ℝ, ℂ), ∀ x, f x = (G k y x : ℂ) := by
  have ht : Function.HasTemperateGrowth
      (fun x => (H k (x+y) : ℂ) * gaussian y) := by
    have : Function.HasTemperateGrowth (fun x => H k (x+y)) :=
      (H_temperate k).comp (by fun_prop)
    fun_prop
  refine ⟨(SchwartzMap.smulLeftCLM ℂ (fun x => (H k (x+y):ℂ) * gaussian y))
    (schwartz ℝ Real.pi_pos), fun x => ?_⟩
  rw [SchwartzMap.smulLeftCLM_apply_apply ht, smul_eq_mul]
  change _ * (Real.exp (-π*‖x‖^2) : ℂ) = _
  simp [G, gaussian]
  ring
theorem G_integrable (y : ℝ) :
    Integrable (fun x => (G k y x : ℂ)) := by
  obtain ⟨f,hf⟩ := G_schwartz k y
  simp_rw [← hf]
  exact f.integrable
section Fourier
open FourierTransform
private def twist (b x : ℝ) := Complex.exp (((-2*π*x*b:ℝ):ℂ) * Complex.I)
private def transform (k : ℕ) (y b : ℝ) := ∫ x : ℝ, twist b x * (G k y x:ℂ)
private theorem transform_step (y b : ℝ) :
    transform (k+1) y b = ((y:ℂ) - Complex.I * b) * transform k y b := by
  let f (x : ℝ) := (G k y x : ℂ)
  let g (x : ℝ) := (G (k+1) y x : ℂ)
  have d (x : ℝ) : HasDerivAt f (2 * (π:ℂ) * ((y:ℂ) * f x - g x)) x := by
    simpa using (G_deriv k (hasDerivAt_id' x) (hasDerivAt_const x y)).ofReal_comp
  have eq : deriv f = _ := funext fun x => (d x).deriv
  have hd : Integrable (deriv f) := by
    rw [eq]
    exact (((G_integrable k y).const_mul _).sub (G_integrable _ y)).const_mul _
  have h : 2 * (π:ℂ) * ((y:ℂ)*transform k y b - transform (k+1) y b)
      = 2 * π * Complex.I * b * transform k y b := by
    calc
      _ = 𝓕 (deriv f) b := by
        rw [Real.fourier_real_eq_integral_exp_smul, eq]
        have hi (l) : Integrable (fun x : ℝ => twist b x * (G l y x : ℂ)) :=
          (G_integrable l y).bdd_mul (c := 1) (by unfold twist; fun_prop)
            (Eventually.of_forall fun x => by simp only [twist, Complex.norm_exp_ofReal_mul_I, le_rfl])
        unfold transform
        rw [← integral_const_mul, ← integral_sub ((hi k).const_mul _) (hi (k+1)),
          ← integral_const_mul]
        apply integral_congr_ae
        refine Eventually.of_forall fun x => ?_
        simp only [smul_eq_mul, twist, f, g]
        ring
      _ = _ := by
        rw [Real.fourier_deriv (G_integrable k y) (fun x => (d x).differentiableAt) hd]
        beta_reduce
        rw [Real.fourier_real_eq_integral_exp_smul]
        rfl
  apply mul_left_cancel₀ (show 2*(π:ℂ) ≠ 0 by exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero)
  linear_combination -h
private theorem transform_eq (y b : ℝ) :
    transform k y b = ((y:ℂ) - Complex.I * b)^k * (gaussian b * gaussian y) := by
  induction k with
  | zero =>
    have hg := congrFun (fourier_gaussian_pi (b := 1) (by simp)) b
    have h : ∫ x : ℝ, twist b x * (gaussian x:ℂ) = gaussian b := by
      simpa [Real.fourier_real_eq_integral_exp_smul, twist, gaussian] using hg
    rw [pow_zero, one_mul, ← h, ← integral_mul_const]
    simp [transform, G, H_zero, mul_assoc]
  | succ k ih =>
    rw [transform_step, ih, pow_succ', mul_assoc]
theorem G_fourier (y b : ℝ) :
    ∫ x : ℝ, (G k y x:ℂ) * Complex.exp (-2 * π * Complex.I * x * b)
      = ((y:ℂ) - Complex.I * b)^k * (gaussian b * gaussian y) := by
  rw [← transform_eq]
  unfold transform
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [twist]
  push_cast
  ring_nf
end Fourier
open Set
theorem radial_gaussian_mellin {b : ℝ} (hb : 0 < b) {s : ℂ} (hs : 0 < s.re) :
    2 * ∫ x : ℝ in Ioi 0, (x:ℂ)^(s-1) * (Real.exp (-b*x^2):ℂ)
      = (b:ℂ)^(-(s/2)) * Complex.Gamma (s/2) := by
  have hp : 0 < (s/2).re := by simpa using hs
  have hb' := Complex.cpow_mul_ofReal_nonneg hb.le (-1) (s/2)
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul,
    Real.rpow_neg_one, ← one_div, Complex.ofReal_div] at hb'
  rw [hb', ← Complex.integral_cpow_mul_exp_neg_mul_Ioi hp hb]
  conv_rhs => rw [← integral_comp_rpow_Ioi_of_pos (p := 2) (by norm_num)]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast (mem_Ioi.mp hx).ne'
  rw [Complex.real_smul, ← Complex.cpow_mul_ofReal_nonneg (mem_Ioi.mp hx).le]
  rw [show s-1=1+2*(s/2-1) by ring, Complex.cpow_add _ _ hx', Complex.cpow_one]
  push_cast
  norm_num
  ring
theorem even_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a : E}
    (he : ∀ x, f (-x) = f x) (ha : ∫ x in Ioi 0, f x = a) (hne : a ≠ 0) :
    Integrable f ∧ ∫ x, f x = a + a := by
  have hb : ∫ x in Iic 0, f x = a := by
    simpa only [he, ha, neg_zero] using (integral_comp_neg_Ioi 0 f).symm
  have hi₁ : IntegrableOn f (Ioi 0) :=
    of_not_not (fun h => hne (ha.symm.trans (integral_undef h)))
  have hi₂ : IntegrableOn f (Iic 0) :=
    of_not_not (fun h => hne (hb.symm.trans (integral_undef h)))
  have hi : Integrable f := by simpa using hi₂.union hi₁
  exact ⟨hi, by simpa [ha,hb] using (integral_add_compl (s := Ioi 0) measurableSet_Ioi hi).symm⟩
public def J : ℕ → ℂ → ℂ
  | 0 => Complex.Gammaℝ
  | 1 => fun s => Complex.Gammaℝ (s+1)
  | k+2 => fun s => J (k+1) (s+1) - (k+1:ℂ)*a * J k s
theorem J_zero (s : ℂ) : J 0 s = Complex.Gammaℝ s := by rw [J]
theorem J_step (k : ℕ) (s : ℂ) :
    J (k+2) s = J (k+1) (s+1) - (k+1:ℂ)*a * J k s := by rw [J]
theorem J_one (s : ℂ) : J 1 s = Complex.Gammaℝ (s+1) := by rw [J]
private def mellin (k : ℕ) (s : ℂ) (x : ℝ) :=
  (G k 0 x:ℂ) * (Real.sign x:ℂ)^k * (↑|x|:ℂ)^(s-1)
private theorem mellin_zero {s : ℂ} (hs : 0 < s.re) :
    Integrable (mellin 0 s) ∧ ∫ x, mellin 0 s x = J 0 s := by
  have hi : ∫ x in Ioi 0, mellin 0 s x = Complex.Gammaℝ s / 2 := by
    rw [eq_div_iff (by simp), mul_comm, Complex.Gammaℝ_def,
      neg_div, ← radial_gaussian_mellin Real.pi_pos hs]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp [mellin, G, H_zero, gaussian, abs_of_pos (mem_Ioi.mp hx), mul_comm]
  simpa [J_zero] using even_integral (by simp [mellin, G, H_zero, gaussian]) hi
    (div_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hs) (by simp))
private theorem mellin_even (s : ℂ) :
    ∀ x, mellin k s (-x) = mellin k s x := by
  intro x
  have h := G_neg k 0 x
  rw [neg_zero] at h
  rw [mellin, h, Real.sign_neg, abs_neg, mellin]
  push_cast
  rw [mul_right_comm ((-1:ℂ)^k), ← mul_pow]
  simp [mul_comm]
private theorem mellin_one_step (s : ℂ) :
    mellin 1 s =ᵐ[volume] mellin 0 (s+1) := by
  filter_upwards [volume.ae_ne 0] with x hx
  wlog hp : 0 < x generalizing x
  · rw [← mellin_even, ← mellin_even 0 _ x]
    exact this (-x) (neg_ne_zero.mpr hx) (by grind)
  simp only [mellin, Real.sign_of_pos hp, abs_of_pos hp, G, H_zero, H_one]
  rw [show s+1-1=s-1+1 by ring, Complex.cpow_add _ _ (by exact_mod_cast hx),
    Complex.cpow_one]
  push_cast
  ring
private theorem mellin_step (s : ℂ) :
    mellin (k+2) s =ᵐ[volume]
      fun x => mellin (k+1) (s+1) x - (k+1:ℂ)*a * mellin k s x := by
  filter_upwards [volume.ae_ne 0] with x hx
  wlog hp : 0 < x generalizing x
  · simpa only [mellin_even] using this (-x) (neg_ne_zero.mpr hx) (by grind)
  simp only [mellin, Real.sign_of_pos hp, abs_of_pos hp, G_step]
  rw [show s+1-1=s-1+1 by ring, Complex.cpow_add _ _ (by exact_mod_cast hx),
    Complex.cpow_one]
  push_cast
  simp only [one_pow]
  ring
theorem G_mellin {s : ℂ} (hs : 0 < s.re) :
    let f (x : ℝ) :=
      (G k 0 x:ℂ) * (Real.sign x:ℂ)^k * (↑|x|:ℂ)^(s-1)
    Integrable f ∧ ∫ x, f x = J k s := by
  change Integrable (mellin k s) ∧ ∫ x, mellin k s x = _
  induction k using Nat.twoStepInduction generalizing s with
  | zero => exact mellin_zero hs
  | one =>
    rw [J_one, integral_congr_ae (mellin_one_step s)]
    exact ⟨(mellin_zero (by simpa using add_pos hs one_pos)).1.congr (mellin_one_step s).symm,
      (mellin_zero (by simpa using add_pos hs one_pos)).2.trans (J_zero _)⟩
  | more k ih ih' =>
    obtain ⟨hi,he⟩ := ih hs
    obtain ⟨hi',he'⟩ := ih' (s := s+1) (by simpa using add_pos hs one_pos)
    refine ⟨(hi'.sub (hi.const_mul _)).congr (mellin_step k s).symm, ?_⟩
    rw [integral_congr_ae (mellin_step k s), integral_sub hi' (hi.const_mul _),
      integral_const_mul, he', he]
    exact (by conv_rhs => rw [J])
theorem Gamma_meromorphic (s : ℂ) : MeromorphicAt Complex.Gammaℝ s := by
  rw [← inv_inv Complex.Gammaℝ]
  exact (Complex.differentiable_Gammaℝ_inv.analyticAt s).meromorphicAt.inv
theorem J_meromorphic (s : ℂ) : MeromorphicAt (J k) s := by
  induction k using Nat.twoStepInduction generalizing s with
  | zero => rw [J]; exact Gamma_meromorphic s
  | one =>
    rw [J]
    exact (Gamma_meromorphic _).comp_analyticAt (g := (·+1)) (by fun_prop)
  | more k ih ih' =>
    rw [J]
    exact ((ih' _).comp_analyticAt (g := (·+1)) (by fun_prop)).sub
      (MeromorphicAt.mul (by fun_prop) (ih _))
public def Par (k : ℕ) (s : ℂ) := ∃ t : ℤ, s + k = 2*t + 1
namespace Par
variable {k} {s : ℂ}
theorem step (h : Par (k+1) s) : Par k (s+1) := by
  obtain ⟨t,h⟩ := h
  exact ⟨t, by rw [← h]; push_cast; ring⟩
theorem drop (h : Par (k+2) s) : Par k s := by
  obtain ⟨t,h⟩ := h
  exact ⟨t-1, by push_cast at *; linear_combination h⟩
theorem not_even (h : Par 0 s) (n : ℕ) : s ≠ -(2*(n:ℂ)) := by
  rintro rfl
  obtain ⟨t,h⟩ := h
  have : -(2*(n:ℤ)) + 0 = 2*t + 1 := by exact_mod_cast h
  omega
theorem gamma (h : Par 0 s) : AnalyticAt ℂ Complex.Gammaℝ s := by
  have hne : Complex.Gammaℝ s ≠ 0 :=
    fun hg => (Complex.Gammaℝ_eq_zero_iff.mp hg).elim fun n => h.not_even n
  rw [← inv_inv Complex.Gammaℝ]
  exact (Complex.differentiable_Gammaℝ_inv.analyticAt s).inv (inv_ne_zero hne)
theorem analytic (h : Par k s) : AnalyticAt ℂ (J k) s := by
  induction k using Nat.twoStepInduction generalizing s with
  | zero => rw [J]; exact h.gamma
  | one =>
    rw [J]
    exact h.step.gamma.comp (f := (·+1)) (by fun_prop)
  | more k ih ih' =>
    rw [J]
    exact ((ih' h.step).comp (f := (·+1)) (by fun_prop)).fun_sub
      (analyticAt_const.mul (ih h.drop))
private theorem gamma_step (h : Par 0 s) :
    Complex.Gammaℝ (s+1+1) = s*a*Complex.Gammaℝ s := by
  have hs : s ≠ 0 := by simpa using h.not_even 0
  rw [show s+1+1=s+2 by ring, Complex.Gammaℝ_add_two hs]
  unfold a
  push_cast
  ring
theorem shift (h : Par k s) : J (k+1) (s+1) = s*a*J k s := by
  induction k using Nat.twoStepInduction generalizing s with
  | zero =>
    rw [J_one, J_zero]
    exact h.gamma_step
  | one =>
    rw [J_step 0, J_one, J_zero, J_one, h.step.gamma_step]
    push_cast
    ring
  | more k ih ih' =>
    rw [J_step (k+1), ih' h.step]
    conv_rhs => rw [J_step k]
    rw [ih h.drop]
    push_cast
    ring
end Par
theorem J_analytic : AnalyticAt ℂ (J k) (1-k) :=
  Par.analytic ⟨0, by simp⟩
theorem J_special (hk : 0 < k) : J k (1-k) = 2^k / 2 := by
  obtain _|k := k
  · omega
  clear hk
  induction k with
  | zero => norm_num [J_one, Complex.Gammaℝ_one]
  | succ k ih =>
    have h : Par k (1-(k+2:ℕ)) := ⟨-1, by push_cast; ring⟩
    have h' := h.shift
    have e : 1-(↑(k+2):ℂ)+1 = 1-↑(k+1) := by push_cast; ring
    rw [e, ih] at h'
    rw [J_step k, e, ih, pow_succ _ (k+1)]
    push_cast at *
    rw [show (k:ℂ)+1+1 = k+2 by ring]
    linear_combination -h'
theorem complex_mellin {s : ℂ} (hs : 0 < s.re) :
    2 * ∫ z : ℂ, (Real.exp (-(2*π)*‖z‖^2):ℂ) * (‖z‖:ℂ)^(2*(s-1))
      = π * Complex.Gammaℂ s := by
  rw [integral_fun_norm_addHaar (volume : Measure ℂ)
    (fun x => (Real.exp (-(2*π)*x^2):ℂ) * (x:ℂ)^(2*(s-1)))]
  have h : ∫ x : ℝ in Ioi 0, x • ((Real.exp (-(2*π)*x^2):ℂ) * (x:ℂ)^(2*(s-1)))
      = ∫ x : ℝ in Ioi 0, (x:ℂ)^(2*s-1) * (Real.exp (-(2*π)*x^2):ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast (mem_Ioi.mp hx).ne'
    rw [Complex.real_smul, show 2*s-1=2*(s-1)+1 by ring,
      Complex.cpow_add _ _ hx', Complex.cpow_one]
    ring
  have hm := radial_gaussian_mellin (b := 2*π) (by positivity) (s := 2*s) (by simpa)
  rw [show 2*s/2=s by ring, Complex.ofReal_mul, Complex.ofReal_ofNat] at hm
  have hv : volume.real (Metric.ball (0:ℂ) 1) = π := by
    simp [Measure.real, Complex.volume_ball]
  rw [show Module.finrank ℝ ℂ = 2 by simp, hv]
  simp only [Nat.reduceSub, pow_one]
  rw [h, Complex.real_smul, two_smul, Complex.Gammaℂ_def]
  linear_combination 2 * (π:ℂ) * hm
end OAI.NumberTheory.Transcendence.Wave
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Standard ===
section
noncomputable section
open Filter MeasureTheory Set NumberField
open scoped Classical Topology
namespace OAI.NumberTheory.Transcendence.Arith
variable {K : Type*} [Field K] [NumberField K]
namespace Place.Infinity
variable {w : InfinitePlace K}
public def wave (hw : w.IsReal) (k : ℕ) (y : ℝ) (x : (inf w).Completion) : ℂ :=
  Wave.G k y (equivReal hw x)
lemma test_wave (hw : w.IsReal) (k : ℕ) (y : ℝ) :
    (inf w).Test (wave hw k y) := by
  obtain ⟨g,hg⟩ := Wave.G_schwartz k y
  exact (test_iff_real hw _).mpr ⟨g,funext fun _ => (hg _).symm⟩
lemma fourier_wave (hw : w.IsReal) (k : ℕ) (y : ℝ) (x) :
    (inf w).fourier (wave hw k y) x =
      ((y : ℂ) - Complex.I * equivReal hw x)^k *
        ((Wave.gaussian (equivReal hw x) : ℂ) * (Wave.gaussian y : ℂ)) := by
  rw [show wave hw k y = (fun z => (Wave.G k y (equivReal hw z) : ℂ)) by rfl,
    fourier_real hw (fun z => (Wave.G k y z : ℂ))]
  dsimp only
  rw [Real.fourier_real_eq_integral_exp_smul, ← Wave.G_fourier]
  congr 1
  funext t
  rw [smul_eq_mul, mul_comm]
  congr 2
  push_cast; ring
lemma fourier_wave_small (hw : w.IsReal) {k : ℕ} (hk : k = 0 ∨ k = 1) :
    (inf w).fourier (wave hw k 0) = fun x => (-Complex.I)^k * wave hw k 0 x := by
  funext x
  rw [fourier_wave]
  rcases hk with rfl|rfl
  · simp [wave,Wave.G,Wave.H_zero]
  · simp [wave,Wave.G,Wave.H_one,mul_assoc]
end Place.Infinity
namespace CFT.Hecke
open Thesis Place Infinity
variable (ψ : Hecke K)
lemma localZeta_wave {w : InfinitePlace K} (hw : w.IsReal) (k : ℕ)
    (hk : ψ.parity w = (-1)^k) {s : ℂ} (hs : 0 < s.re) :
    ψ.localZeta (inf w) (wave hw k 0) s = Wave.J k s :=
  (ψ.localZeta_real hw k hk (fun x => Wave.G k 0 x) s).trans (Wave.G_mellin k hs).2
public def parityBit (w : InfinitePlace K) : ℕ :=
  if ψ.parity w = 1 then 0 else 1
lemma parityBit_small (w : InfinitePlace K) :
    ψ.parityBit w = 0 ∨ ψ.parityBit w = 1 := by
  unfold parityBit; split <;> simp
lemma parity_eq_bit (w : InfinitePlace K) : ψ.parity w = (-1)^(ψ.parityBit w) := by
  unfold parityBit; split
  · simpa
  · next h => simpa using (ψ.parity_eq_or w).resolve_left h
lemma parityBit_inv (w : InfinitePlace K) : ψ⁻¹.parityBit w = ψ.parityBit w := by
  simp [parityBit, parity]
  rfl
lemma parityBit_one (w : InfinitePlace K) : (1 : Hecke K).parityBit w = 0 := by
  simp [parityBit, parity]
public def standard : Tests K
  | .inf w =>
    if h : w.IsReal then wave h (ψ.parityBit w) 0
    else fun x => Real.exp (-(2*Real.pi) * ‖x‖^2)
  | .fin w =>
    if ψ.Unramified w then (fin w).basic
    else CFT.Char.unitTest (fin w) ((ψ.component (fin w))⁻¹)
lemma standard_real {w : InfinitePlace K} (hw : w.IsReal) :
    ψ.standard (inf w) = wave hw (ψ.parityBit w) 0 := by
  rw [standard,dif_pos hw]
lemma standard_complex {w : InfinitePlace K} (hw : w.IsComplex) :
    ψ.standard (inf w) =
      fun x => (Real.exp (-(2*Real.pi) * ‖equivComplex hw x‖^2) : ℂ) := by
  rw [standard,dif_neg (InfinitePlace.not_isReal_iff_isComplex.mpr hw)]
  simp
lemma test_standard : Thesis.Test ψ.standard where
  each v := by
    cases v with
    | inf w =>
      rcases w.isReal_or_isComplex with hw|hw
      · rw [standard_real _ hw]; exact test_wave ..
      · rw [standard_complex _ hw,test_iff_complex hw]
        exact ⟨Wave.schwartz ℂ (show 0 < 2*Real.pi by positivity),rfl⟩
    | fin w =>
      rw [standard]
      split
      · exact test_basic _
      · exact CFT.Char.test_unitTest ..
  basic := eventually_iff_fin.mpr (ψ.eventually_unramified.mono fun w h => by rw [standard,if_pos h])
lemma localZeta_standard_fin (w : FinPlace K) {s : ℂ} (hs : 0 < s.re) :
    ψ.localZeta (fin w) (ψ.standard (fin w)) s = (ψ.eulerDen w s)⁻¹ := by
  rw [standard]
  split
  · next h => exact ψ.localZeta_basic w h hs
  · next h => simp [localZeta_unitTest,eulerDen,euler,h]
public def gammaFactor (w : InfinitePlace K) (s : ℂ) : ℂ :=
  if w.IsReal then Complex.Gammaℝ (s + ψ.parityBit w)
  else Real.pi * Complex.Gammaℂ s
lemma localZeta_standard_inf (w : InfinitePlace K) {s : ℂ} (hs : 0 < s.re) :
    ψ.localZeta (inf w) (ψ.standard (inf w)) s = ψ.gammaFactor w s := by
  rw [gammaFactor]
  split
  · next hw =>
    rw [standard_real _ hw,localZeta_wave _ hw _ (ψ.parity_eq_bit w) hs]
    rcases ψ.parityBit_small w with h|h <;> simp [h,Wave.J_zero,Wave.J_one]
  · next hw =>
    have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [standard_complex _ hc]
    exact (ψ.localZeta_complex hc (fun z => Real.exp (-(2*Real.pi) * ‖z‖^2)) s).trans
      (Wave.complex_mellin hs)
lemma gammaFactor_ne (w : InfinitePlace K) {s : ℂ} (hs : 0 < s.re) :
    ψ.gammaFactor w s ≠ 0 := by
  unfold gammaFactor
  split
  · exact Complex.Gammaℝ_ne_zero_of_re_pos (by rw [Complex.add_re,Complex.natCast_re]; positivity)
  · rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
    exact mul_ne_zero (by exact_mod_cast Real.pi_ne_zero)
      (mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hs)
        (Complex.Gammaℝ_ne_zero_of_re_pos (by simpa using add_pos hs zero_lt_one)))
lemma differentiable_gammaFactor_inv (w : InfinitePlace K) :
    Differentiable ℂ (fun s => (ψ.gammaFactor w s)⁻¹) := by
  have h := Complex.differentiable_Gammaℝ_inv
  unfold gammaFactor
  split
  · exact h.comp (differentiable_id.add_const _)
  · simp_rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one, mul_inv]
    exact (differentiable_const _).mul (h.mul (h.comp (differentiable_id.add_const _)))
public def invArch (s : ℂ) : ℂ :=
  ∏ w, (ψ.gammaFactor w s)⁻¹
lemma analyticAt_invArch (s : ℂ) : AnalyticAt ℂ ψ.invArch s :=
  (Differentiable.fun_finsetProd (fun w _ => ψ.differentiable_gammaFactor_inv w)).analyticAt _
lemma invArch_ne {s : ℂ} (hs : 0 < s.re) : ψ.invArch s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun w _ => inv_ne_zero (ψ.gammaFactor_ne w hs)
lemma invArch_one_zero : (1 : Hecke K).invArch 0 = 0 := by
  have h : Complex.Gammaℝ 0 = 0 := Complex.Gammaℝ_eq_zero_iff.mpr ⟨0,by simp⟩
  let w := Classical.arbitrary (InfinitePlace K)
  unfold invArch
  apply Finset.prod_eq_zero (Finset.mem_univ w)
  unfold gammaFactor
  split
  · simp [parityBit_one,h]
  · simp [← Complex.Gammaℝ_mul_Gammaℝ_add_one,h]
lemma invArch_ne_int [IsTotallyReal K] (n : ℤ)
    (h : ∀ w, ψ.parity w = (-1)^(1-n)) : ψ.invArch n ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun w _ => inv_ne_zero ?_
  rw [gammaFactor, if_pos (IsTotallyReal.isReal w)]
  intro he
  obtain ⟨m,hm⟩ := Complex.Gammaℝ_eq_zero_iff.mp he
  have hm' : n + ψ.parityBit w = -(2*m : ℤ) := by exact_mod_cast hm
  specialize h w
  rw [ψ.parity_eq_bit w,
    show 1-n = 1 + (ψ.parityBit w : ℤ) + 2*m by omega,
    zpow_add₀ (by simp), zpow_mul, zpow_ofNat, neg_one_sq,
    one_zpow, mul_one, zpow_add₀ (by simp), zpow_one,zpow_natCast] at h
  exact (show (-1 : qbar) ≠ 1 by norm_num) ((mul_eq_right₀ (by simp)).mp h.symm)
lemma standard_product {s L Z : ℂ} (hs : 0 < s.re)
    (hL : HasProd (fun w => (ψ.eulerDen w s)⁻¹) L)
    (hZ : HasProd (fun v => ψ.localZeta v (ψ.standard v) s) Z) :
    ψ.invArch s * Z = L := by
  have hf : HasProd (fun w => ψ.localZeta (fin w) (ψ.standard (fin w)) s) L := by
    simpa only [localZeta_standard_fin _ _ hs]
  rw [hZ.unique (hasProd_places _ hf), ← mul_assoc, invArch]
  simp_rw [localZeta_standard_inf _ _ hs, ← Finset.prod_mul_distrib,
    inv_mul_cancel₀ (ψ.gammaFactor_ne _ hs)]
  simp
private lemma hat_ratio [IsTotallyReal K] (v : Place K) :
    ∃ F : ℂ → ℂ, (∀ s, AnalyticAt ℂ F s) ∧
      ∀ s : ℂ, 0 < s.re →
        ψ.localZeta v (hat ψ⁻¹.standard v) s =
          ψ.localZeta v (ψ.standard v) s * F s := by
  cases v with
  | fin w =>
    obtain ⟨F,ha,h⟩ := ψ.exists_localZeta_num (ψ⁻¹.test_standard.hat.each (fin w))
    refine ⟨F,ha,fun s hs => ?_⟩
    rw [localZeta_standard_fin _ _ hs,h s hs,mul_comm]
  | inf w =>
    refine ⟨fun _ => (-Complex.I)^(ψ.parityBit w), fun _ => analyticAt_const, fun s _ => ?_⟩
    have hw := IsTotallyReal.isReal w
    rw [hat, standard_real _ hw, standard_real _ hw, parityBit_inv,
      fourier_wave_small hw (ψ.parityBit_small w), localZeta_mul, mul_comm]
lemma dual_product [IsTotallyReal K] :
    ∃ F : ℂ → ℂ, (∀ s, AnalyticAt ℂ F s) ∧
      ∀ (s Z Z' : ℂ), 0 < s.re →
        HasProd (fun v => ψ.localZeta v (ψ.standard v) s) Z →
        HasProd (fun v => ψ.localZeta v (hat ψ⁻¹.standard v) s) Z' →
        Z' = Z * F s := by
  choose F ha h using ψ.hat_ratio
  have he : ∀ᶠ v in cofinite, hat ψ⁻¹.standard v = ψ.standard v := by
    filter_upwards [ψ⁻¹.test_standard.hat.basic, ψ.test_standard.basic] with v hv hv'
    exact hv.trans hv'.symm
  obtain ⟨S,hS⟩ := outside_finset he
  refine ⟨fun s => ∏ v ∈ S, F v s, ?_, fun s Z Z' hs hZ hZ' => ?_⟩
  · intro s
    exact Finset.analyticAt_fun_prod _ (fun v _ => ha v s)
  have hP : HasProd (fun v => if v ∈ S then F v s else 1) (∏ v ∈ S, F v s) := by
    have eq : (∏ v ∈ S, if v ∈ S then F v s else 1) = ∏ v ∈ S, F v s :=
      Finset.prod_congr rfl fun _ hv => if_pos hv
    rw [← eq]
    exact hasProd_prod_of_ne_finset_one (fun _ hv => if_neg hv)
  apply hZ'.unique
  convert! hZ.mul hP using 1
  funext v
  by_cases hv : v ∈ S
  · rw [if_pos hv, h v s hs]
  · rw [if_neg hv, mul_one, hS v hv]
end CFT.Hecke
end OAI.NumberTheory.Transcendence.Arith
end
end


namespace OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R4_H1_R1

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.CFT
open OAI.NumberTheory.Transcendence.Artin

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    (1 : Hecke K).IsL ∅ ((1 : Hecke K).L ∅)

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    (∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ ((1 : Hecke K).L ∅) s) ∧
    ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt ((1 : Hecke K).L ∅) 1

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R4.H1 := by
  intro h1 h2 K _ _
  let ψ : Hecke K := 1
  have hisL := h1 K
  obtain ⟨hAn, hOrd⟩ := h2 K
  let f := (· - 1) * ψ.L ∅
  let g := toMeromorphicNFOn f Set.univ
  have ha (s : ℂ) : AnalyticAt ℂ (· - 1) s := by fun_prop
  have hMero (s : ℂ) : MeromorphicAt (ψ.L ∅) s := (hisL.nf (Set.mem_univ s)).meromorphicAt
  have hf : MeromorphicOn f Set.univ := fun s _ => (ha s).meromorphicAt.mul (hMero s)
  have hf' (s : ℂ) (hs : s ≠ 1) : AnalyticAt ℂ f s := (ha s).mul (hAn s hs)
  have hg (s : ℂ) : MeromorphicNFAt g s := meromorphicNFOn_toMeromorphicNFOn f _ (Set.mem_univ s)
  have ho : (0 : WithTop ℤ) ≤ meromorphicOrderAt g 1 := by
    rw [meromorphicOrderAt_toMeromorphicNFOn hf (Set.mem_univ 1),
      meromorphicOrderAt_mul (ha 1).meromorphicAt (hMero 1),
      meromorphicOrderAt_id_sub_const]
    have h1' : (1 : WithTop ℤ) + ((-1 : ℤ) : WithTop ℤ) = (0 : WithTop ℤ) := by
      exact_mod_cast (show (1 : ℤ) + (-1 : ℤ) = 0 by omega)
    rw [← h1']
    exact add_le_add le_rfl hOrd
  refine ⟨g, ?_, ?_⟩
  · intro s
    refine ((hg s).meromorphicOrderAt_nonneg_iff_analyticAt.mp ?_).differentiableAt
    by_cases hs : s = 1
    · rw [hs]; exact ho
    · rw [meromorphicOrderAt_toMeromorphicNFOn hf (Set.mem_univ s)]
      exact (hf' s hs).meromorphicOrderAt_nonneg
  · intro s hs
    have ne : s ≠ 1 := by rintro rfl; simp at hs
    have hEq : ψ.L ∅ s = NumberField.dedekindZeta K s := by
      refine (hisL.euler s hs).unique ?_
      simpa [Hecke.eulerDen, Dedekind.weight] using Dedekind.euler K hs
    rw [← hEq]
    change toMeromorphicNFOn f Set.univ s = f s
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hf (Set.mem_univ s),
      toMeromorphicNFAt_eq_self.mpr (hf' s ne).meromorphicNFAt]

end OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R4_H1_R1
