import OMAReductions.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.TietzeExtension

-- Formalization of the Hilbert-Smith conjecture for p-adic actions on topological manifolds
-- Based on adbrw/HS_proof (commit b75523f0036bc857f31620ee18af970151036311, Apache-2.0 / MIT)


section -- HSFormal.AlgebraicReduction
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

namespace HSFormal

open Filter Polynomial

theorem prime_dvd_eval_one_of_primitive_root
    (p k : ℕ) (hp : p.Prime) (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))) (F : ℤ[X])
    (hzero : aeval ζ F = 0) : (p : ℤ) ∣ F.eval 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hpos : 0 < p ^ (k + 1) := pow_pos hp.pos _
  have hdiv : cyclotomic (p ^ (k + 1)) ℤ ∣ F := by
    rw [cyclotomic_eq_minpoly hζ hpos]
    exact minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hpos) hzero
  obtain ⟨Q, hQ⟩ := hdiv
  rw [hQ, eval_mul, eval_one_cyclotomic_prime_pow]
  exact dvd_mul_right _ _

private def cyclicSignaturePolynomial {n : ℕ} (multiplicity : Fin n → ℤ) : ℤ[X] :=
  ∑ j, C (multiplicity j) * X ^ (j : ℕ)

theorem cyclicSignaturePolynomial_eval_one {n : ℕ}
    (multiplicity : Fin n → ℤ) :
    (cyclicSignaturePolynomial multiplicity).eval 1 = ∑ j, multiplicity j := by
  simp [cyclicSignaturePolynomial, eval_finsetSum]

theorem cyclicSignaturePolynomial_aeval {n : ℕ}
    (multiplicity : Fin n → ℤ) (ζ : ℂ) :
    aeval ζ (cyclicSignaturePolynomial multiplicity) =
      ∑ j, (multiplicity j : ℂ) * ζ ^ (j : ℕ) := by
  simp [cyclicSignaturePolynomial]

theorem prime_dvd_sum_of_character_vanishes
    (p k : ℕ) (hp : p.Prime) (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ (p ^ (k + 1)))
    (multiplicity : Fin (p ^ (k + 1)) → ℤ)
    (hzero : (∑ j, (multiplicity j : ℂ) * ζ ^ (j : ℕ)) = 0) :
    (p : ℤ) ∣ ∑ j, multiplicity j := by
  have hpoly : aeval ζ (cyclicSignaturePolynomial multiplicity) = 0 := by
    simpa only [cyclicSignaturePolynomial_aeval] using hzero
  simpa only [cyclicSignaturePolynomial_eval_one] using
    prime_dvd_eval_one_of_primitive_root p k hp ζ hζ _ hpoly

theorem character_vanishes_of_prime_power_annihilation
    (p s : ℕ) (hp : p.Prime) (z : ℂ)
    (h : (p : ℂ) ^ s * z = 0) : z = 0 := by
  apply (mul_eq_zero.mp h).resolve_left
  exact pow_ne_zero s (Nat.cast_ne_zero.mpr hp.ne_zero)

theorem prime_dvd_sum_of_character_annihilation
    (p k s : ℕ) (hp : p.Prime) (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ (p ^ (k + 1)))
    (multiplicity : Fin (p ^ (k + 1)) → ℤ)
    (hzero : (p : ℂ) ^ s *
      (∑ j, (multiplicity j : ℂ) * ζ ^ (j : ℕ)) = 0) :
    (p : ℤ) ∣ ∑ j, multiplicity j := by
  exact prime_dvd_sum_of_character_vanishes p k hp ζ hζ multiplicity
    (character_vanishes_of_prime_power_annihilation p s hp _ hzero)

theorem primitive_root_vanishing_excludes_signature_one
    (p k : ℕ) (hp : p.Prime) (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))) (F : ℤ[X])
    (hzero : aeval ζ F = 0) (hone : F.eval 1 = 1) : False := by
  have h : (p : ℤ) ∣ 1 := by
    simpa only [hone] using prime_dvd_eval_one_of_primitive_root p k hp ζ hζ F hzero
  have hnat : p ∣ 1 := Int.natCast_dvd_natCast.mp h
  exact hp.ne_one (Nat.dvd_one.mp hnat)

theorem tail_divisibility_excludes_eventual_one
    (p : ℕ) (hp : p.Prime) (signature : ℕ → ℤ)
    (hdiv : ∀ᶠ i in atTop, (p : ℤ) ∣ signature i)
    (hone : ∀ᶠ i in atTop, signature i = 1) : False := by
  obtain ⟨i, hi⟩ := (hdiv.and hone).exists
  have h : (p : ℤ) ∣ 1 := by simpa only [hi.2] using hi.1
  have hnat : p ∣ 1 := Int.natCast_dvd_natCast.mp h
  exact hp.ne_one (Nat.dvd_one.mp hnat)

theorem tail_character_annihilation_excludes_eventual_signature_one
    (p s : ℕ) (hp : p.Prime) (exponent : ℕ → ℕ) (ζ : ℕ → ℂ)
    (multiplicity : ∀ i, Fin (p ^ (exponent i + 1)) → ℤ)
    (hζ : ∀ i, IsPrimitiveRoot (ζ i) (p ^ (exponent i + 1)))
    (hzero : ∀ᶠ i in atTop, (p : ℂ) ^ s *
      (∑ j, (multiplicity i j : ℂ) * ζ i ^ (j : ℕ)) = 0)
    (hone : ∀ᶠ i in atTop, (∑ j, multiplicity i j) = 1) : False := by
  apply tail_divisibility_excludes_eventual_one p hp (fun i ↦ ∑ j, multiplicity i j) _ hone
  filter_upwards [hzero] with i hi
  exact prime_dvd_sum_of_character_annihilation p (exponent i) s hp
    (ζ i) (hζ i) (multiplicity i) hi

end HSFormal
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.CharacterDetector
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

open Set Filter MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Topology

namespace HSFormal

section NormalizedHaar

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private def normalizedCompactHaar : Measure G :=
  Measure.haarMeasure (⊤ : PositiveCompacts G)

protected instance normalizedCompactHaar_isHaar : IsHaarMeasure (normalizedCompactHaar G) := by
  unfold normalizedCompactHaar
  infer_instance

protected instance normalizedCompactHaar_isProbability : IsProbabilityMeasure (normalizedCompactHaar G) := by
  constructor
  simpa only [normalizedCompactHaar, PositiveCompacts.coe_top] using
    (Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts G)))

end NormalizedHaar

section Average

variable {G X : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [MetricSpace X] [LocallyCompactSpace X] [MulAction G X] [ContinuousSMul G X]

private def characterAverage (χ : G →* Circle) (f : X → ℂ) (x : X) : ℂ :=
  ∫ g, (↑((χ g)⁻¹) : ℂ) * f (g • x) ∂normalizedCompactHaar G

omit [LocallyCompactSpace X] in

theorem characterAverage_integrable (χ : G →* Circle) (hχ : Continuous χ)
    (f : C(X, ℂ)) (x : X) :
    Integrable (fun g : G => (↑((χ g)⁻¹) : ℂ) * f (g • x)) (normalizedCompactHaar G) := by
  have hcont : Continuous (fun g : G => (↑((χ g)⁻¹) : ℂ) * f (g • x)) :=
    (continuous_subtype_val.comp hχ.inv).mul
      (f.continuous.comp (continuous_id.smul continuous_const))
  have hi := ContinuousOn.integrableOn_compact
    (μ := normalizedCompactHaar G) (isCompact_univ : IsCompact (univ : Set G))
    hcont.continuousOn
  simpa only [IntegrableOn, Measure.restrict_univ] using hi

omit [T2Space G] in
theorem characterAverage_continuous (χ : G →* Circle) (hχ : Continuous χ)
    (f : C(X, ℂ)) : Continuous (characterAverage χ f) := by
  have hcont : Continuous (fun z : X × G =>
      (↑((χ z.2)⁻¹) : ℂ) * f (z.2 • z.1)) :=
    (continuous_subtype_val.comp (hχ.comp continuous_snd).inv).mul
      (f.continuous.comp (continuous_snd.smul continuous_fst))
  have hint := continuous_parametric_integral_of_continuous
    (f := fun x : X => fun g : G => (↑((χ g)⁻¹) : ℂ) * f (g • x))
    (μ := normalizedCompactHaar G) hcont (isCompact_univ : IsCompact (univ : Set G))
  unfold characterAverage
  simpa only [Measure.restrict_univ] using hint

omit [T2Space G] [MetricSpace X] [LocallyCompactSpace X] [ContinuousSMul G X] in
theorem characterAverage_equivariant (χ : G →* Circle) (f : X → ℂ)
    (h : G) (x : X) :
    characterAverage χ f (h • x) = (χ h : ℂ) * characterAverage χ f x := by
  have hchar (g : G) :
      (χ h : ℂ) * (↑((χ (g * h))⁻¹) : ℂ) = (↑((χ g)⁻¹) : ℂ) := by
    rw [← Circle.coe_mul]
    congr 1
    simp only [map_mul, mul_inv_rev]
    rw [← mul_assoc, mul_inv_cancel, one_mul]
  calc
    characterAverage χ f (h • x) =
        ∫ g, (χ h : ℂ) *
          ((↑((χ (g * h))⁻¹) : ℂ) * f ((g * h) • x)) ∂normalizedCompactHaar G := by
      apply integral_congr_ae
      filter_upwards with g
      simp only [mul_smul]
      rw [← mul_assoc, hchar]
    _ = (χ h : ℂ) *
        (∫ g, (↑((χ (g * h))⁻¹) : ℂ) * f ((g * h) • x) ∂normalizedCompactHaar G) :=
      integral_const_mul _ _
    _ = (χ h : ℂ) * characterAverage χ f x := by
      exact congrArg (fun z : ℂ => (χ h : ℂ) * z)
        (integral_mul_right_eq_self (μ := normalizedCompactHaar G)
          (fun g : G => (↑((χ g)⁻¹) : ℂ) * f (g • x)) h)

omit [T2Space G] [MetricSpace X] [LocallyCompactSpace X] [ContinuousSMul G X] in

theorem characterAverage_eq_one_of_orbit_values (χ : G →* Circle) (f : X → ℂ) (x : X)
    (hf : ∀ g : G, f (g • x) = (χ g : ℂ)) :
    characterAverage χ f x = 1 := by
  have heq : (fun g : G => (↑((χ g)⁻¹) : ℂ) * f (g • x)) = fun _ => (1 : ℂ) := by
    funext g
    rw [hf g, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
  unfold characterAverage
  rw [heq]
  simp

private def characterAverageMap (χ : G →* Circle) (hχ : Continuous χ) (f : C(X, ℂ)) : C(X, ℂ) :=
  ⟨characterAverage χ f, characterAverage_continuous χ hχ f⟩

end Average

section OrbitExtension

variable {G X : Type*} [Group G] [MulAction G X]

theorem character_eq_of_smul_eq (χ : G →* Circle) (x : X)
    (hstab : ∀ g : G, g • x = x → χ g = 1)
    {a b : G} (hab : a • x = b • x) : χ a = χ b := by
  have hfixed : (a⁻¹ * b) • x = x := by
    rw [mul_smul, ← hab, inv_smul_smul]
  have hchar := hstab (a⁻¹ * b) hfixed
  simp only [map_mul, map_inv] at hchar
  exact eq_of_inv_mul_eq_one hchar

variable [TopologicalSpace G] [CompactSpace G] [MetricSpace X] [ContinuousSMul G X]

theorem exists_continuous_orbit_character_extension (χ : G →* Circle) (hχ : Continuous χ)
    (x : X) (hstab : ∀ g : G, g • x = x → χ g = 1) :
    ∃ f : C(X, ℂ), ∀ g : G, f (g • x) = (χ g : ℂ) := by
  let O : Set X := range (fun g : G => g • x)
  let q : G → O := fun g => ⟨g • x, ⟨g, rfl⟩⟩
  let phase : O → Circle := fun z => χ (Classical.choose z.2)
  have hphase (g : G) : phase (q g) = χ g := by
    exact character_eq_of_smul_eq χ x hstab (Classical.choose_spec (q g).2)
  have hq : Continuous q :=
    (continuous_id.smul continuous_const).subtype_mk _
  have hsurj : Function.Surjective q := by
    intro z
    obtain ⟨g, hg⟩ := z.2
    exact ⟨g, Subtype.ext hg⟩
  have hquot : Topology.IsQuotientMap q :=
    Topology.IsQuotientMap.of_surjective_continuous hsurj hq
  have hphaseCont : Continuous phase := by
    apply hquot.continuous_iff.mpr
    have heq : phase ∘ q = χ := funext hphase
    rw [heq]
    exact hχ
  have hO : IsClosed O := by
    have hxc : Continuous (fun g : G => g • x) := continuous_id.smul continuous_const
    have hc := (isCompact_univ : IsCompact (univ : Set G)).image hxc
    simpa only [O, image_univ] using hc.isClosed
  let p : C(O, ℂ) := ⟨fun z => (phase z : ℂ), continuous_subtype_val.comp hphaseCont⟩
  letI : TietzeExtension ℂ :=
    TietzeExtension.of_homeo Complex.equivRealProdCLM.toHomeomorph
  obtain ⟨f, hf⟩ := p.exists_restrict_eq hO
  refine ⟨f, fun g => ?_⟩
  have hh := congrArg (fun F : C(O, ℂ) => F (q g)) hf
  exact hh.trans (congrArg (fun z : Circle => (z : ℂ)) (hphase g))

end OrbitExtension

section PointDetector

variable {G X : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [MetricSpace X] [LocallyCompactSpace X] [MulAction G X] [ContinuousSMul G X]

omit [T2Space G] in

theorem exists_equivariant_character_function_at (χ : G →* Circle) (hχ : Continuous χ)
    (x : X) (hstab : ∀ g : G, g • x = x → χ g = 1) :
    ∃ F : C(X, ℂ), F x = 1 ∧
      ∀ g : G, ∀ y : X, F (g • y) = (χ g : ℂ) * F y := by
  obtain ⟨f, hf⟩ := exists_continuous_orbit_character_extension χ hχ x hstab
  exact ⟨characterAverageMap χ hχ f,
    characterAverage_eq_one_of_orbit_values χ f x hf,
    characterAverage_equivariant χ f⟩

omit [T2Space G] in

theorem exists_finite_character_detector (χ : G →* Circle) (hχ : Continuous χ)
    {K : Set X} (hK : IsCompact K)
    (hstab : ∀ x ∈ K, ∀ g : G, g • x = x → χ g = 1) :
    ∃ Fs : Finset C(X, ℂ),
      (∀ F ∈ Fs, ∀ g : G, ∀ y : X, F (g • y) = (χ g : ℂ) * F y) ∧
      ∀ x ∈ K, ∃ F ∈ Fs, F x ≠ 0 := by
  classical
  let E := {F : C(X, ℂ) // ∀ g : G, ∀ y : X, F (g • y) = (χ g : ℂ) * F y}
  let U : E → Set X := fun F => {y | F.1 y ≠ 0}
  have hopen : ∀ F : E, IsOpen (U F) := fun F =>
    isOpen_ne_fun F.1.continuous continuous_const
  have hcover : K ⊆ ⋃ F : E, U F := by
    intro x hx
    obtain ⟨F, hFx, hFeq⟩ := exists_equivariant_character_function_at χ hχ x (hstab x hx)
    refine Set.mem_iUnion.mpr ⟨⟨F, hFeq⟩, ?_⟩
    change F x ≠ 0
    rw [hFx]
    exact one_ne_zero
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hopen hcover
  refine ⟨s.image Subtype.val, ?_, ?_⟩
  · intro F hF
    obtain ⟨F', _, rfl⟩ := Finset.mem_image.mp hF
    exact F'.2
  · intro x hx
    obtain ⟨F, hFs, hFx⟩ := Set.mem_iUnion₂.mp (hs hx)
    exact ⟨F.1, Finset.mem_image.mpr ⟨F, hFs, rfl⟩, hFx⟩

end PointDetector

end HSFormal
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Cubical.Based
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.Cubical

open Matrix
open scoped Kronecker

protected structure BasedComplex where
  X : Type
  [fin : Fintype X]
  [dec : DecidableEq X]
  deg : X → ℕ
  d : Matrix X X ℚ
  d_deg : ∀ σ τ, d σ τ ≠ 0 → deg τ = deg σ + 1
  d_d : d * d = 0

protected instance inst_BasedComplex_fin : (self : HSFormal.Cubical.BasedComplex) → Fintype self.X := @HSFormal.Cubical.BasedComplex.fin
protected instance inst_BasedComplex_dec : (self : HSFormal.Cubical.BasedComplex) → DecidableEq self.X := @HSFormal.Cubical.BasedComplex.dec

theorem exists_mul_apply_ne_zero {l m n : Type*} [Fintype m] {v : Matrix l m ℚ}
    {u : Matrix m n ℚ} {a : l} {b : n} (h : (v * u) a b ≠ 0) : ∃ c, v a c ≠ 0 ∧ u c b ≠ 0 := by
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨c, left_ne_zero_of_mul hc, right_ne_zero_of_mul hc⟩

theorem exists_mulVec_ne_zero {m n : Type*} [Fintype n] {u : Matrix m n ℚ} {γ : n → ℚ} {a : m}
    (h : (u *ᵥ γ) a ≠ 0) : ∃ c, u a c ≠ 0 ∧ γ c ≠ 0 := by
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨c, left_ne_zero_of_mul hc, right_ne_zero_of_mul hc⟩

namespace BasedComplex

variable {A B C C' C'' D D' D'' : Cubical.BasedComplex}

protected def sgn (C : Cubical.BasedComplex) : Matrix C.X C.X ℚ := diagonal fun σ ↦ (-1) ^ C.deg σ

protected def HasDeg (C D : Cubical.BasedComplex) (k : ℤ) (u : Matrix D.X C.X ℚ) : Prop :=
  ∀ σ τ, u σ τ ≠ 0 → (D.deg σ : ℤ) = C.deg τ + k

namespace HasDeg

variable {k l : ℤ} {u v : Matrix D.X C.X ℚ}

theorem zero : BasedComplex.HasDeg C D k 0 := fun _ _ h ↦ (h rfl).elim

theorem one : BasedComplex.HasDeg C C 0 1 := fun σ τ h ↦ by
  rw [Matrix.one_apply] at h; split_ifs at h with hst
  · simp [hst]
  · exact (h rfl).elim

theorem add (hu : BasedComplex.HasDeg C D k u) (hv : BasedComplex.HasDeg C D k v) : BasedComplex.HasDeg C D k (u + v) := fun σ τ h ↦ by
  by_cases h' : u σ τ = 0
  · exact hv σ τ (by simpa [h'] using h)
  · exact hu σ τ h'

theorem smul (c : ℚ) (hu : BasedComplex.HasDeg C D k u) : BasedComplex.HasDeg C D k (c • u) :=
  fun σ τ h ↦ hu σ τ (right_ne_zero_of_mul h)

theorem neg (hu : BasedComplex.HasDeg C D k u) : BasedComplex.HasDeg C D k (-u) := by
  simpa using hu.smul (-1)

theorem sub (hu : BasedComplex.HasDeg C D k u) (hv : BasedComplex.HasDeg C D k v) : BasedComplex.HasDeg C D k (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

theorem mul {w : Matrix A.X D.X ℚ} (hw : BasedComplex.HasDeg D A l w) (hu : BasedComplex.HasDeg C D k u) :
    BasedComplex.HasDeg C A (k + l) (w * u) := fun σ τ h ↦ by
  obtain ⟨c, h₁, h₂⟩ := exists_mul_apply_ne_zero h
  rw [hw σ c h₁, hu c τ h₂]; ring

theorem of_eq {k' : ℤ} (hu : BasedComplex.HasDeg C D k u) (h : k = k') : BasedComplex.HasDeg C D k' u := h ▸ hu

theorem sgn_mul (hu : BasedComplex.HasDeg C D k u) : D.sgn * u = ((-1 : ℚ) ^ k) • (u * C.sgn) := by
  ext σ τ
  simp only [BasedComplex.sgn, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases h : u σ τ = 0
  · simp [h]
  · rw [← zpow_natCast, hu σ τ h, zpow_add₀ (by norm_num), zpow_natCast]; ring

end HasDeg

theorem d_hasDeg (C : Cubical.BasedComplex) : BasedComplex.HasDeg C C (-1) C.d := fun σ τ h ↦ by
  rw [C.d_deg σ τ h]; push_cast; ring

protected def aug (C : Cubical.BasedComplex) (σ : C.X) : ℚ := if C.deg σ = 0 then 1 else 0

private def augAt (C : Cubical.BasedComplex) (b : C.X) : Matrix C.X C.X ℚ :=
  Matrix.of fun σ τ ↦ if σ = b then C.aug τ else 0

theorem d_mul_augAt {b : C.X} (hb : C.deg b = 0) : C.d * C.augAt b = 0 := by
  ext σ τ
  simp only [mul_apply, augAt, of_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Matrix.zero_apply]
  by_cases h : C.d σ b = 0
  · simp [h]
  · have := C.d_deg σ b h; omega

theorem sgn_hasDeg (C : Cubical.BasedComplex) : BasedComplex.HasDeg C C 0 C.sgn := fun σ τ h ↦ by
  by_cases hs : σ = τ
  · simp [hs]
  · exact (h (diagonal_apply_ne _ hs)).elim

theorem sgn_mul_sgn (C : Cubical.BasedComplex) : C.sgn * C.sgn = 1 := by
  simp only [BasedComplex.sgn, diagonal_mul_diagonal, ← pow_add, ← two_mul, pow_mul]; simp

theorem HasDeg.sgn_comm {u : Matrix D.X C.X ℚ} (hu : BasedComplex.HasDeg C D 0 u) :
    D.sgn * u = u * C.sgn := by simpa using hu.sgn_mul

theorem HasDeg.sgn_anticomm {u : Matrix D.X C.X ℚ} (hu : BasedComplex.HasDeg C D 1 u) :
    D.sgn * u = -(u * C.sgn) := by simpa using hu.sgn_mul

theorem d_sgn (C : Cubical.BasedComplex) : C.d * C.sgn = -(C.sgn * C.d) := by
  rw [C.d_hasDeg.sgn_mul]; simp

theorem sgn_augAt {b : C.X} (hb : C.deg b = 0) : C.sgn * C.augAt b = C.augAt b := by
  ext σ τ; simp only [BasedComplex.sgn, diagonal_mul, augAt, of_apply]; split_ifs with h <;> simp [h, hb]

theorem augAt_sgn (b : C.X) : C.augAt b * C.sgn = C.augAt b := by
  ext σ τ; simp only [BasedComplex.sgn, mul_diagonal, augAt, BasedComplex.aug, of_apply]; split_ifs with h h' <;> simp_all

protected structure Hom (C D : Cubical.BasedComplex) where
  f : Matrix D.X C.X ℚ
  deg0 : BasedComplex.HasDeg C D 0 f
  comm : D.d * f = f * C.d

lemma Hom.ext : ∀ {C D : HSFormal.Cubical.BasedComplex} {x y : C.Hom D}, x.f = y.f → x = y := by
  intros; rename_i _x _y _h; cases _x; cases _y; simp_all
lemma Hom.ext_iff : ∀ {C D : HSFormal.Cubical.BasedComplex} {x y : C.Hom D}, x = y ↔ x.f = y.f :=
  ⟨fun h => h ▸ rfl, HSFormal.Cubical.BasedComplex.Hom.ext⟩
protected structure Htpy {C D : Cubical.BasedComplex} (f g : BasedComplex.Hom C D) where
  h : Matrix D.X C.X ℚ
  deg1 : BasedComplex.HasDeg C D 1 h
  eq : f.f - g.f = D.d * h + h * C.d

namespace Hom

protected def id (C : Cubical.BasedComplex) : BasedComplex.Hom C C := ⟨1, BasedComplex.HasDeg.one, by simp⟩

protected def comp (g : BasedComplex.Hom D D') (f : BasedComplex.Hom C D) : BasedComplex.Hom C D' :=
  ⟨g.f * f.f, by simpa using g.deg0.mul f.deg0, by
    rw [← Matrix.mul_assoc, g.comm, Matrix.mul_assoc, f.comm, Matrix.mul_assoc]⟩

@[simp] theorem id_f : (Hom.id C).f = 1 := rfl
@[simp] theorem comp_f (g : BasedComplex.Hom D D') (f : BasedComplex.Hom C D) : (g.comp f).f = g.f * f.f := rfl

theorem comp_id (f : BasedComplex.Hom C D) : f.comp (Hom.id C) = f := BasedComplex.Hom.ext (Matrix.mul_one _)
theorem id_comp (f : BasedComplex.Hom C D) : (Hom.id D).comp f = f := BasedComplex.Hom.ext (Matrix.one_mul _)
theorem comp_assoc (h : BasedComplex.Hom D' D'') (g : BasedComplex.Hom D D') (f : BasedComplex.Hom C D) :
    (h.comp g).comp f = h.comp (g.comp f) := BasedComplex.Hom.ext (Matrix.mul_assoc _ _ _)

protected def add (f g : BasedComplex.Hom C D) : BasedComplex.Hom C D :=
  ⟨f.f + g.f, f.deg0.add g.deg0, by rw [Matrix.mul_add, Matrix.add_mul, f.comm, g.comm]⟩

protected def smul (c : ℚ) (f : BasedComplex.Hom C D) : BasedComplex.Hom C D :=
  ⟨c • f.f, f.deg0.smul c, by rw [Matrix.mul_smul, Matrix.smul_mul, f.comm]⟩

end Hom

namespace Htpy

variable {f g k : BasedComplex.Hom C D}

protected def refl (f : BasedComplex.Hom C D) : BasedComplex.Htpy f f := ⟨0, BasedComplex.HasDeg.zero, by simp⟩

protected def ofEq (h : f = g) : BasedComplex.Htpy f g := h ▸ Htpy.refl f

protected def symm (H : BasedComplex.Htpy f g) : BasedComplex.Htpy g f :=
  ⟨-H.h, H.deg1.neg, by rw [Matrix.mul_neg, Matrix.neg_mul, ← neg_add, ← H.eq, neg_sub]⟩

protected def trans (H : BasedComplex.Htpy f g) (H' : BasedComplex.Htpy g k) : BasedComplex.Htpy f k :=
  ⟨H.h + H'.h, H.deg1.add H'.deg1, by
    rw [Matrix.mul_add, Matrix.add_mul, ← sub_add_sub_cancel f.f g.f k.f, H.eq, H'.eq]; abel⟩

protected def compLeft (p : BasedComplex.Hom D D') (H : BasedComplex.Htpy f g) : BasedComplex.Htpy (p.comp f) (p.comp g) :=
  ⟨p.f * H.h, by simpa using p.deg0.mul H.deg1, by
    simp only [BasedComplex.Hom.comp_f, ← Matrix.mul_sub, H.eq, Matrix.mul_add, ← Matrix.mul_assoc, p.comm]⟩

protected def compRight (H : BasedComplex.Htpy f g) (p : BasedComplex.Hom C' C) : BasedComplex.Htpy (f.comp p) (g.comp p) :=
  ⟨H.h * p.f, by simpa using H.deg1.mul p.deg0, by
    simp only [BasedComplex.Hom.comp_f, ← Matrix.sub_mul, H.eq, Matrix.add_mul, Matrix.mul_assoc, p.comm]⟩

protected def comp {f' g' : BasedComplex.Hom D D'} (H' : BasedComplex.Htpy f' g') (H : BasedComplex.Htpy f g) : BasedComplex.Htpy (f'.comp f) (g'.comp g) :=
  (H'.compRight f).trans (H.compLeft g')

protected def congr {f' g' : BasedComplex.Hom C D} (H : BasedComplex.Htpy f g) (hf : f = f') (hg : g = g') : BasedComplex.Htpy f' g' :=
  hf ▸ hg ▸ H

end Htpy

protected structure HtpyEquiv (C D : Cubical.BasedComplex) where
  hom : BasedComplex.Hom C D
  inv : BasedComplex.Hom D C
  homInv : BasedComplex.Htpy (inv.comp hom) (BasedComplex.Hom.id C)
  invHom : BasedComplex.Htpy (hom.comp inv) (BasedComplex.Hom.id D)

namespace HtpyEquiv

protected def refl (C : Cubical.BasedComplex) : BasedComplex.HtpyEquiv C C :=
  ⟨BasedComplex.Hom.id C, BasedComplex.Hom.id C, BasedComplex.Htpy.ofEq (BasedComplex.Hom.id_comp _), BasedComplex.Htpy.ofEq (BasedComplex.Hom.id_comp _)⟩

protected def symm (e : BasedComplex.HtpyEquiv C D) : BasedComplex.HtpyEquiv D C := ⟨e.inv, e.hom, e.invHom, e.homInv⟩

protected def trans (e : BasedComplex.HtpyEquiv C D) (e' : BasedComplex.HtpyEquiv D D') : BasedComplex.HtpyEquiv C D' where
  hom := e'.hom.comp e.hom
  inv := e.inv.comp e'.inv
  homInv := by
    refine (((e'.homInv.compRight e.hom).compLeft e.inv).congr ?_ ?_).trans e.homInv
    · simp only [BasedComplex.Hom.comp_assoc]
    · rw [BasedComplex.Hom.id_comp]
  invHom := by
    refine (((e.invHom.compRight e'.inv).compLeft e'.hom).congr ?_ ?_).trans e'.invHom
    · simp only [BasedComplex.Hom.comp_assoc]
    · rw [BasedComplex.Hom.id_comp]

end HtpyEquiv

protected abbrev point : Cubical.BasedComplex where
  X := Unit
  deg _ := 0
  d := 0
  d_deg _ _ h := (h rfl).elim
  d_d := by simp

protected abbrev tensor (C D : Cubical.BasedComplex) : Cubical.BasedComplex where
  X := C.X × D.X
  deg p := C.deg p.1 + D.deg p.2
  d := C.d ⊗ₖ (1 : Matrix D.X D.X ℚ) + C.sgn ⊗ₖ D.d
  d_deg := by
    rintro ⟨σ, σ'⟩ ⟨τ, τ'⟩ h
    rw [Matrix.add_apply, kronecker_apply, kronecker_apply] at h
    by_cases h₁ : C.d σ τ * (1 : Matrix D.X D.X ℚ) σ' τ' = 0
    · rw [h₁, zero_add] at h
      have hs : σ = τ := by
        by_contra hs; exact h (by simp [BasedComplex.sgn, diagonal_apply_ne _ hs])
      have := D.d_deg σ' τ' (right_ne_zero_of_mul h)
      simp only [hs, this]; omega
    · have hs : σ' = τ' := by
        by_contra hs; exact h₁ (by simp [one_apply_ne hs])
      have := C.d_deg σ τ (left_ne_zero_of_mul h₁)
      simp only [hs, this]; omega
  d_d := by
    have hS : C.sgn * C.d + C.d * C.sgn = 0 := by rw [d_sgn]; abel
    simp only [add_mul, mul_add, ← mul_kronecker_mul, C.d_d, D.d_d, Matrix.mul_one,
      Matrix.one_mul, zero_kronecker, kronecker_zero, zero_add, add_zero, sgn_mul_sgn]
    rw [← add_kronecker, hS, zero_kronecker]

theorem tensor_d : (C.tensor D).d = C.d ⊗ₖ (1 : Matrix D.X D.X ℚ) + C.sgn ⊗ₖ D.d := rfl

theorem tensor_sgn : (C.tensor D).sgn = C.sgn ⊗ₖ D.sgn := by
  simp [BasedComplex.sgn, diagonal_kronecker_diagonal, pow_add]

theorem tensor_aug (p : (C.tensor D).X) : (C.tensor D).aug p = C.aug p.1 * D.aug p.2 := by
  simp only [BasedComplex.aug, Nat.add_eq_zero_iff]; split_ifs <;> simp_all

theorem tensor_augAt (b : C.X) (b' : D.X) :
    (C.tensor D).augAt (b, b') = C.augAt b ⊗ₖ D.augAt b' := by
  ext ⟨σ, σ'⟩ ⟨τ, τ'⟩
  simp only [augAt, of_apply, kronecker_apply, tensor_aug, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem sub_kronecker {l m n p : Type*} (A A' : Matrix l m ℚ) (B : Matrix n p ℚ) :
    (A - A') ⊗ₖ B = A ⊗ₖ B - A' ⊗ₖ B := by ext; simp [sub_mul]

theorem neg_kronecker {l m n p : Type*} (A : Matrix l m ℚ) (B : Matrix n p ℚ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by ext; simp

theorem kronecker_sub {l m n p : Type*} (A : Matrix l m ℚ) (B B' : Matrix n p ℚ) :
    A ⊗ₖ (B - B') = A ⊗ₖ B - A ⊗ₖ B' := by ext; simp [mul_sub]

theorem HasDeg.kronecker {k l : ℤ} {u : Matrix C'.X C.X ℚ} {v : Matrix D'.X D.X ℚ}
    (hu : BasedComplex.HasDeg C C' k u) (hv : BasedComplex.HasDeg D D' l v) :
    BasedComplex.HasDeg (C.tensor D) (C'.tensor D') (k + l) (u ⊗ₖ v) := by
  rintro ⟨σ, σ'⟩ ⟨τ, τ'⟩ h
  rw [kronecker_apply] at h
  have h₁ := hu σ τ (left_ne_zero_of_mul h)
  have h₂ := hv σ' τ' (right_ne_zero_of_mul h)
  simp only [Nat.cast_add, h₁, h₂]; ring

protected def Hom.tensor (f : BasedComplex.Hom C C') (g : BasedComplex.Hom D D') : BasedComplex.Hom (C.tensor D) (C'.tensor D') where
  f := f.f ⊗ₖ g.f
  deg0 := (f.deg0.kronecker g.deg0).of_eq (by simp)
  comm := by
    simp only [Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, f.comm, g.comm, f.deg0.sgn_comm]

@[simp] theorem Hom.tensor_f (f : BasedComplex.Hom C C') (g : BasedComplex.Hom D D') : (f.tensor g).f = f.f ⊗ₖ g.f := rfl

theorem Hom.tensor_comp (f' : BasedComplex.Hom C' C'') (f : BasedComplex.Hom C C') (g' : BasedComplex.Hom D' D'') (g : BasedComplex.Hom D D') :
    (f'.comp f).tensor (g'.comp g) = (f'.tensor g').comp (f.tensor g) :=
  BasedComplex.Hom.ext (mul_kronecker_mul _ _ _ _)

theorem Hom.tensor_id : (BasedComplex.Hom.id C).tensor (BasedComplex.Hom.id D) = BasedComplex.Hom.id (C.tensor D) :=
  BasedComplex.Hom.ext one_kronecker_one

protected def Htpy.tensorRight {f f' : BasedComplex.Hom C C'} (H : BasedComplex.Htpy f f') (g : BasedComplex.Hom D D') :
    BasedComplex.Htpy (f.tensor g) (f'.tensor g) where
  h := H.h ⊗ₖ g.f
  deg1 := (H.deg1.kronecker g.deg0).of_eq (by simp)
  eq := by
    rw [BasedComplex.Hom.tensor_f, BasedComplex.Hom.tensor_f, ← sub_kronecker, H.eq, tensor_d, tensor_d, Matrix.add_mul,
      Matrix.mul_add,
      ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, g.comm,
      H.deg1.sgn_anticomm, Matrix.mul_one, Matrix.one_mul, neg_kronecker, add_kronecker]
    abel

protected def Htpy.tensorLeft (f : BasedComplex.Hom C C') {g g' : BasedComplex.Hom D D'} (H : BasedComplex.Htpy g g') :
    BasedComplex.Htpy (f.tensor g) (f.tensor g') where
  h := (f.f * C.sgn) ⊗ₖ H.h
  deg1 := by simpa using (f.deg0.mul C.sgn_hasDeg).kronecker H.deg1
  eq := by
    have e₁ : C'.d * (f.f * C.sgn) = -(f.f * C.sgn * C.d) := by
      rw [← Matrix.mul_assoc, f.comm, Matrix.mul_assoc, d_sgn, Matrix.mul_neg, Matrix.mul_assoc]
    have e₂ : C'.sgn * (f.f * C.sgn) = f.f := by
      rw [← Matrix.mul_assoc, f.deg0.sgn_comm, Matrix.mul_assoc, sgn_mul_sgn, Matrix.mul_one]
    have e₃ : f.f * C.sgn * C.sgn = f.f := by rw [Matrix.mul_assoc, sgn_mul_sgn, Matrix.mul_one]
    rw [BasedComplex.Hom.tensor_f, BasedComplex.Hom.tensor_f, ← kronecker_sub, H.eq, tensor_d, tensor_d, Matrix.add_mul,
      Matrix.mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
      ← mul_kronecker_mul, e₁, e₂, e₃, Matrix.mul_one, Matrix.one_mul, neg_kronecker,
      kronecker_add]
    abel

protected def HtpyEquiv.tensor (e : BasedComplex.HtpyEquiv C C') (e' : BasedComplex.HtpyEquiv D D') :
    BasedComplex.HtpyEquiv (C.tensor D) (C'.tensor D') where
  hom := e.hom.tensor e'.hom
  inv := e.inv.tensor e'.inv
  homInv := (((e.homInv.tensorRight _).trans (BasedComplex.Htpy.tensorLeft _ e'.homInv)).congr
    (BasedComplex.Hom.tensor_comp _ _ _ _) BasedComplex.Hom.tensor_id)
  invHom := (((e.invHom.tensorRight _).trans (BasedComplex.Htpy.tensorLeft _ e'.invHom)).congr
    (BasedComplex.Hom.tensor_comp _ _ _ _) BasedComplex.Hom.tensor_id)

theorem tensor_d_ne_zero {σ τ : C.X} {σ' τ' : D.X} (h : (C.tensor D).d (σ, σ') (τ, τ') ≠ 0) :
    (C.d σ τ ≠ 0 ∧ σ' = τ') ∨ (σ = τ ∧ D.d σ' τ' ≠ 0) := by
  rw [tensor_d, Matrix.add_apply, kronecker_apply, kronecker_apply] at h
  by_cases h₁ : C.d σ τ * (1 : Matrix D.X D.X ℚ) σ' τ' = 0
  · rw [h₁, zero_add] at h
    refine .inr ⟨by_contra fun hs ↦ h ?_, right_ne_zero_of_mul h⟩
    simp [BasedComplex.sgn, diagonal_apply_ne _ hs]
  · exact .inl ⟨left_ne_zero_of_mul h₁, by_contra fun hs ↦ h₁ (by simp [one_apply_ne hs])⟩

protected def IsSub (C : Cubical.BasedComplex) (P : C.X → Prop) : Prop := ∀ σ τ, C.d σ τ ≠ 0 → P τ → P σ

protected def IsLocallyClosed (C : Cubical.BasedComplex) (Q : C.X → Prop) : Prop :=
  ∀ ρ κ τ, Q ρ → Q τ → C.d ρ κ ≠ 0 → C.d κ τ ≠ 0 → Q κ

variable {P P' : C.X → Prop}

theorem IsSub.isLocallyClosed (h : C.IsSub P) : C.IsLocallyClosed P :=
  fun _ _ _ _ hτ _ h₂ ↦ h _ _ h₂ hτ

theorem IsSub.isLocallyClosed_diff (h : C.IsSub P) (h' : C.IsSub P') :
    C.IsLocallyClosed fun σ ↦ P σ ∧ ¬P' σ :=
  fun _ _ _ hρ hτ h₁ h₂ ↦ ⟨h _ _ h₂ hτ.1, fun hκ ↦ hρ.2 (h' _ _ h₁ hκ)⟩

theorem IsSub.isLocallyClosed_compl (h : C.IsSub P) : C.IsLocallyClosed fun σ ↦ ¬P σ :=
  fun _ _ _ hρ _ h₁ _ hκ ↦ hρ (h _ _ h₁ hκ)

protected abbrev restrict (C : Cubical.BasedComplex) (Q : C.X → Prop) [DecidablePred Q] (hQ : C.IsLocallyClosed Q) :
    Cubical.BasedComplex where
  X := {σ // Q σ}
  deg σ := C.deg σ
  d := C.d.submatrix Subtype.val Subtype.val
  d_deg σ τ h := C.d_deg _ _ h
  d_d := by
    ext ρ τ
    have h := congr_fun (congr_fun C.d_d ρ.1) τ.1
    rw [mul_apply, ← Fintype.sum_subtype_add_sum_subtype Q] at h
    have h₂ : ∑ κ : {κ // ¬Q κ}, C.d ρ κ * C.d κ τ = 0 := Finset.sum_eq_zero fun κ _ ↦ by
      by_contra hne
      exact κ.2 (hQ _ _ _ ρ.2 τ.2 (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne))
    rw [h₂, add_zero] at h
    simpa [mul_apply] using h

protected def inclHom [DecidablePred P] (hP : C.IsSub P) : BasedComplex.Hom (C.restrict P hP.isLocallyClosed) C where
  f := Matrix.of fun ρ σ ↦ if ρ = σ.1 then 1 else 0
  deg0 σ τ h := by
    simp only [of_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h
    simp [h]
  comm := by
    ext ρ σ
    simp only [mul_apply, of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, ite_mul, one_mul, zero_mul]
    by_cases hρ : P ρ
    · rw [Finset.sum_eq_single_of_mem (⟨ρ, hρ⟩ : {σ // P σ}) (Finset.mem_univ _)
        fun κ _ hκ ↦ if_neg fun (h : ρ = κ.1) ↦ hκ (Subtype.ext h.symm)]
      simp
    · rw [Finset.sum_eq_zero fun κ _ ↦ if_neg fun (h : ρ = κ.1) ↦ hρ (h ▸ κ.2)]
      by_contra h'; exact hρ (hP _ _ h' σ.2)

protected def projHom [DecidablePred P] (hP : C.IsSub P) :
    BasedComplex.Hom C (C.restrict (fun σ ↦ ¬P σ) hP.isLocallyClosed_compl) where
  f := Matrix.of fun σ ρ ↦ if σ.1 = ρ then 1 else 0
  deg0 σ τ h := by
    simp only [of_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h
    simp [h]
  comm := by
    ext σ ρ
    simp only [mul_apply, of_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    by_cases hρ : P ρ
    · rw [Finset.sum_eq_zero fun κ _ ↦ if_neg fun (h : κ.1 = ρ) ↦ κ.2 (h ▸ hρ)]
      by_contra h'; exact σ.2 (hP _ _ (Ne.symm h') hρ)
    · rw [Finset.sum_eq_single_of_mem (⟨ρ, hρ⟩ : {σ // ¬P σ}) (Finset.mem_univ _)
        fun κ _ hκ ↦ if_neg fun (h : κ.1 = ρ) ↦ hκ (Subtype.ext h)]
      simp

protected structure CellEmbedding (Y C : Cubical.BasedComplex) where
  toFun : Y.X → C.X
  inj : Function.Injective toFun
  deg_eq : ∀ σ, C.deg (toFun σ) = Y.deg σ
  d_eq : ∀ σ τ, C.d (toFun σ) (toFun τ) = Y.d σ τ
  closed : ∀ ρ τ, C.d ρ (toFun τ) ≠ 0 → ∃ σ, toFun σ = ρ

namespace CellEmbedding

variable {Y Y' : Cubical.BasedComplex} (e : BasedComplex.CellEmbedding Y C)

protected def range (ρ : C.X) : Prop := ∃ σ, e.toFun σ = ρ

theorem isSub_range : C.IsSub e.range := fun ρ _ h ⟨τ', hτ'⟩ ↦ e.closed ρ τ' (hτ' ▸ h)

protected def mat : Matrix C.X Y.X ℚ := Matrix.of fun ρ σ ↦ if ρ = e.toFun σ then 1 else 0

theorem mul_mat_apply {Z : Type*} (M : Matrix Z C.X ℚ) (z : Z) (σ : Y.X) :
    (M * e.mat) z σ = M z (e.toFun σ) := by
  simp [CellEmbedding.mat, mul_apply]

theorem transpose_mat_mul_mat : e.matᵀ * e.mat = 1 := by
  ext σ τ; rw [mul_mat_apply]; simp [CellEmbedding.mat, one_apply, e.inj.eq_iff, eq_comm]

theorem mat_hasDeg : BasedComplex.HasDeg Y C 0 e.mat := fun ρ σ h ↦ by
  simp only [CellEmbedding.mat, of_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h
  simp [h, e.deg_eq]

theorem transpose_mat_hasDeg : BasedComplex.HasDeg C Y 0 e.matᵀ := fun σ ρ h ↦ by
  simp only [CellEmbedding.mat, transpose_apply, of_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
    not_not] at h
  simp [h, e.deg_eq]

theorem transpose_mat_mul_d_mul_mat : e.matᵀ * C.d * e.mat = Y.d := by
  ext σ τ; rw [mul_mat_apply]; simp [CellEmbedding.mat, mul_apply, e.d_eq]

theorem d_mul_mat : C.d * e.mat = e.mat * Y.d := by
  ext ρ τ
  rw [mul_mat_apply]
  simp only [CellEmbedding.mat, mul_apply, of_apply, ite_mul, one_mul, zero_mul]
  by_cases h : ∃ σ, e.toFun σ = ρ
  · obtain ⟨σ, rfl⟩ := h
    rw [Finset.sum_eq_single σ (fun κ _ hκ ↦ if_neg (e.inj.ne (Ne.symm hκ))) (by simp)]
    simp [e.d_eq]
  · rw [Finset.sum_eq_zero fun σ _ ↦ if_neg fun h' ↦ h ⟨σ, h'.symm⟩]
    by_contra h'; exact h (e.closed _ _ h')

theorem mat_mul_augAt (b : Y.X) : e.mat * Y.augAt b = C.augAt (e.toFun b) * e.mat := by
  ext ρ τ
  rw [mul_mat_apply]
  simp only [CellEmbedding.mat, augAt, BasedComplex.aug, mul_apply, of_apply, ite_mul, one_mul, zero_mul, e.deg_eq]
  rw [Finset.sum_eq_single b (fun κ _ hκ ↦ by simp [hκ]) (by simp)]
  simp

protected def hom : BasedComplex.Hom Y C := ⟨e.mat, e.mat_hasDeg, e.d_mul_mat⟩

protected def tensor (e : BasedComplex.CellEmbedding Y C) (e' : BasedComplex.CellEmbedding Y' D) :
    BasedComplex.CellEmbedding (Y.tensor Y') (C.tensor D) where
  toFun := Prod.map e.toFun e'.toFun
  inj := e.inj.prodMap e'.inj
  deg_eq p := by simp [e.deg_eq, e'.deg_eq]
  d_eq p q := by
    simp [BasedComplex.sgn, diagonal_apply, one_apply, e.d_eq, e'.d_eq, e.inj.eq_iff,
      e'.inj.eq_iff, e.deg_eq]
  closed := by
    rintro ⟨ρ, ρ'⟩ ⟨τ, τ'⟩ h
    rcases tensor_d_ne_zero h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · obtain ⟨σ, rfl⟩ := e.closed _ _ h₁; exact ⟨(σ, τ'), by simp [h₂]⟩
    · obtain ⟨σ', rfl⟩ := e'.closed _ _ h₂; exact ⟨(τ, σ'), by simp [h₁]⟩

protected def comp (e' : BasedComplex.CellEmbedding C D) (e : BasedComplex.CellEmbedding Y C) : BasedComplex.CellEmbedding Y D where
  toFun := e'.toFun ∘ e.toFun
  inj := e'.inj.comp e.inj
  deg_eq σ := by simp [e'.deg_eq, e.deg_eq]
  d_eq σ τ := by simp [e'.d_eq, e.d_eq]
  closed ρ τ h := by
    obtain ⟨κ, rfl⟩ := e'.closed _ _ h
    obtain ⟨σ, rfl⟩ := e.closed κ τ (by rwa [← e'.d_eq])
    exact ⟨σ, rfl⟩

end CellEmbedding

end BasedComplex

end HSFormal.Cubical

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.MVNilpotence
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.MVNilpotence

universe u v

section LES

variable {A B C : ℤ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]
  [∀ n, AddCommGroup (C n)]

protected structure IsLES (i : ∀ n, A n →+ B n) (j : ∀ n, B n →+ C n) (δ : ∀ n, C (n + 1) →+ A n) :
    Prop where
  exact_ij : ∀ n, Function.Exact (i n) (j n)
  exact_jδ : ∀ n, Function.Exact (j (n + 1)) (δ n)
  exact_δi : ∀ n, Function.Exact (δ n) (i n)

end LES

section BarrattWhitehead

variable {A B C A' B' C' : ℤ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]
  [∀ n, AddCommGroup (C n)] [∀ n, AddCommGroup (A' n)] [∀ n, AddCommGroup (B' n)]
  [∀ n, AddCommGroup (C' n)]
  (i : ∀ n, A n →+ B n) (j : ∀ n, B n →+ C n) (δ : ∀ n, C (n + 1) →+ A n)
  (i' : ∀ n, A' n →+ B' n) (j' : ∀ n, B' n →+ C' n) (δ' : ∀ n, C' (n + 1) →+ A' n)
  (f : ∀ n, A n →+ A' n) (g : ∀ n, B n →+ B' n) (h : ∀ n, C n ≃+ C' n)

protected def mvIn (n : ℤ) : A n →+ B n × A' n := (i n).prod (f n)

protected def mvOut (n : ℤ) : B n × A' n →+ B' n := (g n).coprod (-i' n)

protected def mvBdry (n : ℤ) : B' (n + 1) →+ A n :=
  (δ n).comp ((h (n + 1)).symm.toAddMonoidHom.comp (j' (n + 1)))

@[simp] theorem mvIn_apply (n : ℤ) (a : A n) : MVNilpotence.mvIn i f n a = (i n a, f n a) := rfl

@[simp] theorem mvOut_apply (n : ℤ) (x : B n × A' n) : MVNilpotence.mvOut i' g n x = g n x.1 - i' n x.2 := by
  simp [MVNilpotence.mvOut, sub_eq_add_neg]

@[simp] theorem mvBdry_apply (n : ℤ) (x : B' (n + 1)) :
    MVNilpotence.mvBdry δ j' h n x = δ n ((h (n + 1)).symm (j' (n + 1) x)) := rfl

variable {i j δ i' j' δ' f g h}

theorem exact_mvIn_mvOut (n : ℤ) (hij : Function.Exact (i n) (j n))
    (hδi : Function.Exact (δ n) (i n)) (hδi' : Function.Exact (δ' n) (i' n))
    (hij' : Function.Exact (i' n) (j' n)) (sq₁ : (g n).comp (i n) = (i' n).comp (f n))
    (sq₂ : (j' n).comp (g n) = (h n).toAddMonoidHom.comp (j n))
    (sq₃ : (f n).comp (δ n) = (δ' n).comp (h (n + 1)).toAddMonoidHom) :
    Function.Exact (MVNilpotence.mvIn i f n) (MVNilpotence.mvOut i' g n) := by
  have e₁ := DFunLike.congr_fun sq₁
  have e₂ := DFunLike.congr_fun sq₂
  have e₃ := DFunLike.congr_fun sq₃
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom] at e₁ e₂ e₃
  rintro ⟨b, a'⟩
  simp only [mvOut_apply, sub_eq_zero, Set.mem_range, mvIn_apply, Prod.mk.injEq]
  constructor
  · intro hb
    obtain ⟨a₀, rfl⟩ := (hij b).1 <| (h n).injective <| by
      rw [← e₂, hb, hij'.apply_apply_eq_zero, map_zero]
    obtain ⟨c', hc'⟩ := (hδi' (a' - f n a₀)).1 <| by rw [map_sub, ← hb, e₁, sub_self]
    obtain ⟨c, rfl⟩ := (h (n + 1)).surjective c'
    refine ⟨a₀ + δ n c, ?_, ?_⟩
    · rw [map_add, hδi.apply_apply_eq_zero, add_zero]
    · rw [map_add, e₃, hc', add_sub_cancel]
  · rintro ⟨a, rfl, rfl⟩
    exact e₁ a

theorem exact_mvOut_mvBdry (n : ℤ) (hjδ : Function.Exact (j (n + 1)) (δ n))
    (hij' : Function.Exact (i' (n + 1)) (j' (n + 1)))
    (sq₂ : (j' (n + 1)).comp (g (n + 1)) = (h (n + 1)).toAddMonoidHom.comp (j (n + 1))) :
    Function.Exact (MVNilpotence.mvOut i' g (n + 1)) (MVNilpotence.mvBdry δ j' h n) := by
  have e₂ := DFunLike.congr_fun sq₂
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom] at e₂
  intro x
  simp only [mvBdry_apply, Set.mem_range, Prod.exists, mvOut_apply]
  constructor
  · intro hx
    obtain ⟨b, hb⟩ := (hjδ _).1 hx
    obtain ⟨a', ha'⟩ := (hij' (x - g (n + 1) b)).1 <| by
      rw [map_sub, e₂, hb, AddEquiv.apply_symm_apply, sub_self]
    exact ⟨b, -a', by rw [map_neg, sub_neg_eq_add, ha', add_sub_cancel]⟩
  · rintro ⟨b, a', rfl⟩
    rw [map_sub, hij'.apply_apply_eq_zero, sub_zero, e₂, AddEquiv.symm_apply_apply,
      hjδ.apply_apply_eq_zero]

theorem exact_mvBdry_mvIn (n : ℤ) (hδi : Function.Exact (δ n) (i n))
    (hjδ' : Function.Exact (j' (n + 1)) (δ' n))
    (sq₃ : (f n).comp (δ n) = (δ' n).comp (h (n + 1)).toAddMonoidHom) :
    Function.Exact (MVNilpotence.mvBdry δ j' h n) (MVNilpotence.mvIn i f n) := by
  have e₃ := DFunLike.congr_fun sq₃
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom] at e₃
  intro a
  simp only [mvIn_apply, Prod.mk_eq_zero, Set.mem_range, mvBdry_apply]
  constructor
  · rintro ⟨hi, hf⟩
    obtain ⟨c, rfl⟩ := (hδi a).1 hi
    obtain ⟨x, hx⟩ := (hjδ' (h (n + 1) c)).1 (by rw [← e₃, hf])
    exact ⟨x, by rw [hx, AddEquiv.symm_apply_apply]⟩
  · rintro ⟨x, rfl⟩
    refine ⟨hδi.apply_apply_eq_zero _, ?_⟩
    rw [e₃, AddEquiv.apply_symm_apply, hjδ'.apply_apply_eq_zero]

theorem IsLES.mayerVietoris (top : MVNilpotence.IsLES i j δ) (bot : MVNilpotence.IsLES i' j' δ')
    (sq₁ : ∀ n, (g n).comp (i n) = (i' n).comp (f n))
    (sq₂ : ∀ n, (j' n).comp (g n) = (h n).toAddMonoidHom.comp (j n))
    (sq₃ : ∀ n, (f n).comp (δ n) = (δ' n).comp (h (n + 1)).toAddMonoidHom) :
    MVNilpotence.IsLES (MVNilpotence.mvIn i f) (MVNilpotence.mvOut i' g) (MVNilpotence.mvBdry δ j' h) where
  exact_ij n := exact_mvIn_mvOut n (top.exact_ij n) (top.exact_δi n) (bot.exact_δi n)
    (bot.exact_ij n) (sq₁ n) (sq₂ n) (sq₃ n)
  exact_jδ n := exact_mvOut_mvBdry n (top.exact_jδ n) (bot.exact_ij (n + 1)) (sq₂ (n + 1))
  exact_δi n := exact_mvBdry_mvIn n (top.exact_δi n) (bot.exact_jδ n) (sq₃ n)

theorem mvIn_comm {n : ℤ} {νA : A n → A n} {νB : B n → B n} {νA' : A' n → A' n}
    (hi : ∀ a, i n (νA a) = νB (i n a)) (hf : ∀ a, f n (νA a) = νA' (f n a)) (a : A n) :
    MVNilpotence.mvIn i f n (νA a) = Prod.map νB νA' (MVNilpotence.mvIn i f n a) := by
  simp [hi, hf]

theorem mvOut_comm {n : ℤ} {νB : AddMonoid.End (B n)} {νA' : AddMonoid.End (A' n)}
    {νB' : AddMonoid.End (B' n)} (hg : ∀ b, g n (νB b) = νB' (g n b))
    (hi' : ∀ a, i' n (νA' a) = νB' (i' n a)) (x : B n × A' n) :
    MVNilpotence.mvOut i' g n (Prod.map νB νA' x) = νB' (MVNilpotence.mvOut i' g n x) := by
  simp [hg, hi']

theorem mvBdry_comm {n : ℤ} {νA : A n → A n} {νC : C (n + 1) → C (n + 1)}
    {νC' : C' (n + 1) → C' (n + 1)} {νB' : B' (n + 1) → B' (n + 1)}
    (hδ : ∀ c, δ n (νC c) = νA (δ n c)) (hh : ∀ c, h (n + 1) (νC c) = νC' (h (n + 1) c))
    (hj' : ∀ b, j' (n + 1) (νB' b) = νC' (j' (n + 1) b)) (x : B' (n + 1)) :
    MVNilpotence.mvBdry δ j' h n (νB' x) = νA (MVNilpotence.mvBdry δ j' h n x) := by
  have hs : ∀ c', (h (n + 1)).symm (νC' c') = νC ((h (n + 1)).symm c') := fun c' => by
    rw [AddEquiv.symm_apply_eq, hh, AddEquiv.apply_symm_apply]
  simp [hj', hs, hδ]

end BarrattWhitehead

section Step

variable {LA LB LX LY : Type*} [AddCommGroup LA] [AddCommGroup LB] [AddCommGroup LX]
  [AddCommGroup LY]

theorem pow_succ_eq_zero_of_exact {ψ : LA × LB →+ LX} {bd : LX →+ LY}
    (hex : Function.Exact ψ bd) {νA : AddMonoid.End LA} {νB : AddMonoid.End LB}
    {νX : AddMonoid.End LX} {νY : AddMonoid.End LY}
    (hψ : ∀ a b, ψ (νA a, νB b) = νX (ψ (a, b))) (hbd : ∀ x, bd (νX x) = νY (bd x))
    (hY : νY = 0) {k : ℕ} (hA : νA ^ k = 0) (hB : νB ^ k = 0) : νX ^ (k + 1) = 0 := by
  have hψk : ∀ m a b, ψ ((νA ^ m) a, (νB ^ m) b) = (νX ^ m) (ψ (a, b)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro a b
      simp only [AddMonoid.End.coe_pow, Function.iterate_succ_apply'] at ih ⊢
      rw [hψ, ih]
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨⟨a, b⟩, hab⟩ := (hex (νX x)).1 (by rw [hbd, hY]; rfl)
  have hk := hψk k a b
  rw [hA, hB, hab] at hk
  calc (νX ^ (k + 1)) x = (νX ^ k) (νX x) := by rw [pow_succ]; rfl
    _ = 0 := by rw [← hk]; exact ψ.map_zero

end Step

protected structure MVSystem (α : Type u) [Lattice α] where
  
  L : α → ℤ → Type v
  [grp : ∀ S n, AddCommGroup (L S n)]
  
  incl : ∀ {S T : α}, S ≤ T → ∀ n, L S n →+ L T n
  
  bdry : ∀ A B n, L (A ⊔ B) (n + 1) →+ L (A ⊓ B) n
  isLES : ∀ A B, MVNilpotence.IsLES (MVNilpotence.mvIn (fun n => incl (inf_le_left : A ⊓ B ≤ A) n)
    (fun n => incl (inf_le_right : A ⊓ B ≤ B) n))
    (MVNilpotence.mvOut (fun n => incl (le_sup_right : B ≤ A ⊔ B) n) (fun n => incl (le_sup_left : A ≤ A ⊔ B) n))
    (bdry A B)

namespace MVSystem

protected instance inst_grp.{_lu0, _lu1} : {α : Type _lu0} → [Lattice.{_lu0} α] → (self : HSFormal.MVNilpotence.MVSystem.{_lu0, _lu1} α) → (S : α) → (n : ℤ) → AddCommGroup.{_lu1} (HSFormal.MVNilpotence.MVSystem.L.{_lu0, _lu1} self S n) := @HSFormal.MVNilpotence.MVSystem.grp.{_lu0, _lu1}

variable {α : Type u} [Lattice α] {M : MVNilpotence.MVSystem.{u, v} α}

protected structure NatEnd (M : MVNilpotence.MVSystem.{u, v} α) where
  app : ∀ S n, AddMonoid.End (M.L S n)
  incl_comm : ∀ {S T : α} (h : S ≤ T) n x, M.incl h n (app S n x) = app T n (M.incl h n x)
  bdry_comm : ∀ A B n x, M.bdry A B n (app (A ⊔ B) (n + 1) x) = app (A ⊓ B) n (M.bdry A B n x)

namespace NatEnd

private def natSub (p : ℕ) (τ : M.NatEnd) : M.NatEnd where
  app S n := (p : AddMonoid.End (M.L S n)) - τ.app S n
  incl_comm h n x := by
    change M.incl h n (p • x - τ.app _ n x) = p • M.incl h n x - τ.app _ n (M.incl h n x)
    rw [map_sub, map_nsmul, τ.incl_comm]
  bdry_comm A B n x := by
    change M.bdry A B n (p • x - τ.app _ _ x) = p • M.bdry A B n x - τ.app _ n (M.bdry A B n x)
    rw [map_sub, map_nsmul, τ.bdry_comm]

@[simp] theorem natSub_app (p : ℕ) (τ : M.NatEnd) (S : α) (n : ℤ) :
    (natSub p τ).app S n = (p : AddMonoid.End (M.L S n)) - τ.app S n := rfl

variable (ν : M.NatEnd)

theorem pow_succ_eq_zero (A B : α) (n : ℤ) {k : ℕ} (hA : ν.app A (n + 1) ^ k = 0)
    (hB : ν.app B (n + 1) ^ k = 0) (hY : ν.app (A ⊓ B) n = 0) :
    ν.app (A ⊔ B) (n + 1) ^ (k + 1) = 0 :=
  pow_succ_eq_zero_of_exact ((M.isLES A B).exact_jδ n)
    (fun a b => by simp [ν.incl_comm]) (ν.bdry_comm A B n) hY hA hB

theorem pow_card_eq_zero {ι : Type*} (T : ι → α) {I : Finset ι} (hI : I.Nonempty) (n : ℤ)
    (htop : ∀ a ∈ I, ν.app (T a) (n + 1) = 0) (hsub : ∀ a ∈ I, ∀ S ≤ T a, ν.app S n = 0) :
    ν.app (I.sup' hI T) (n + 1) ^ I.card = 0 := by
  induction hI using Finset.Nonempty.cons_induction with
  | singleton a =>
    rw [Finset.sup'_singleton, Finset.card_singleton, pow_one]
    exact htop a (Finset.mem_singleton_self a)
  | cons a I ha hI ih =>
    rw [Finset.sup'_cons hI, sup_comm, Finset.card_cons]
    refine ν.pow_succ_eq_zero _ _ n
      (ih (fun b hb => htop b (Finset.mem_cons_of_mem hb))
        (fun b hb => hsub b (Finset.mem_cons_of_mem hb)))
      ?_ (hsub a (Finset.mem_cons_self a I) _ inf_le_right)
    rw [htop a (Finset.mem_cons_self a I), zero_pow (Finset.card_ne_zero.2 hI)]

theorem pow_card_eq_zero' {ι : Type*} (T : ι → α) {I : Finset ι} (hI : I.Nonempty)
    (hloc : ∀ a ∈ I, ∀ S ≤ T a, ∀ n, ν.app S n = 0) (n : ℤ) :
    ν.app (I.sup' hI T) n ^ I.card = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (sub_add_cancel n 1).symm⟩
  exact ν.pow_card_eq_zero T hI m (fun a ha => hloc a ha _ le_rfl _)
    fun a ha S hS => hloc a ha S hS m

theorem pow_eq_zero_of_isLUB {s : ℕ} (hs : 0 < s) (T : Fin s → α) {X : α}
    (hX : IsLUB (Set.range T) X) (hloc : ∀ a, ∀ S ≤ T a, ∀ n, ν.app S n = 0) (n : ℤ) :
    ν.app X n ^ s = 0 := by
  have hne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  obtain rfl : Finset.univ.sup' hne T = X :=
    le_antisymm (Finset.sup'_le _ _ fun a _ => hX.1 ⟨a, rfl⟩)
      (hX.2 (by rintro _ ⟨a, rfl⟩; exact Finset.le_sup' T (Finset.mem_univ a)))
  simpa using ν.pow_card_eq_zero' T hne (fun a _ => hloc a) n

theorem natSub_pow_eq_zero (τ : M.NatEnd) (p : ℕ) {s : ℕ} (hs : 0 < s) (T : Fin s → α) {X : α}
    (hX : IsLUB (Set.range T) X) (hloc : ∀ a, ∀ S ≤ T a, ∀ n, τ.app S n = p) (n : ℤ) :
    ((p : AddMonoid.End (M.L X n)) - τ.app X n) ^ s = 0 :=
  (natSub p τ).pow_eq_zero_of_isLUB hs T hX (fun a S hS n => by simp [hloc a S hS n]) n

end NatEnd

end MVSystem

end HSFormal.MVNilpotence

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.SpherePinch
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

open Set Filter Metric Module OnePoint
open Topology
open scoped unitInterval

namespace HSFormal

section DivOrInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

protected def divOrInfty (d : ℝ) (a : E) : OnePoint E :=
  if 0 < d then ((d⁻¹ • a : E) : OnePoint E) else ∞

theorem divOrInfty_of_pos {d : ℝ} (hd : 0 < d) (a : E) :
    HSFormal.divOrInfty d a = ((d⁻¹ • a : E) : OnePoint E) := if_pos hd

theorem divOrInfty_of_nonpos {d : ℝ} (hd : d ≤ 0) (a : E) : HSFormal.divOrInfty d a = ∞ :=
  if_neg hd.not_gt

theorem divOrInfty_eq_infty_iff {d : ℝ} {a : E} : HSFormal.divOrInfty d a = ∞ ↔ d ≤ 0 := by
  rcases lt_or_ge 0 d with hd | hd
  · simp [divOrInfty_of_pos hd, hd.not_ge]
  · simp [divOrInfty_of_nonpos hd, hd]

omit [NormedSpace ℝ E] in

theorem exists_forall_norm_gt_mem {s : Set (OnePoint E)} (hs : s ∈ 𝓝 (∞ : OnePoint E)) :
    ∃ R : ℝ, ∀ w : E, R < ‖w‖ → (w : OnePoint E) ∈ s := by
  obtain ⟨L, ⟨-, hL⟩, hLs⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.1 hs
  obtain ⟨R, hR⟩ := hL.isBounded.subset_closedBall 0
  refine ⟨R, fun w hw => hLs (Or.inl ⟨w, fun hwL => ?_, rfl⟩)⟩
  have := mem_closedBall_zero_iff.1 (hR hwL)
  linarith

theorem continuous_divOrInfty {X : Type*} [TopologicalSpace X] {d : X → ℝ} {a : X → E}
    (hd : Continuous d) (ha : Continuous a) (h : ∀ x, d x ≤ 0 → a x ≠ 0) :
    Continuous fun x => HSFormal.divOrInfty (d x) (a x) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases lt_or_ge 0 (d x) with hx | hx
  · have hev : (fun y => (((d y)⁻¹ • a y : E) : OnePoint E)) =ᶠ[𝓝 x]
        fun y => HSFormal.divOrInfty (d y) (a y) := by
      filter_upwards [hd.continuousAt.eventually (lt_mem_nhds hx)] with y hy
      rw [divOrInfty_of_pos hy]
    exact (OnePoint.continuous_coe.continuousAt.comp
      ((hd.continuousAt.inv₀ hx.ne').smul ha.continuousAt)).congr hev
  · have hax : 0 < ‖a x‖ := norm_pos_iff.2 (h x hx)
    show Tendsto _ (𝓝 x) (𝓝 (HSFormal.divOrInfty (d x) (a x)))
    rw [divOrInfty_of_nonpos hx]
    intro s hs
    rw [Filter.mem_map]
    obtain ⟨R, hR⟩ := exists_forall_norm_gt_mem hs
    set δ := ‖a x‖ / (2 * (|R| + 1)) with hδdef
    have hδ : 0 < δ := by positivity
    have hδR : (|R| + 1) * δ = ‖a x‖ / 2 := by
      rw [hδdef]
      field_simp
    have h1 : ∀ᶠ y in 𝓝 x, ‖a x‖ / 2 < ‖a y‖ :=
      (continuous_norm.comp ha).continuousAt.eventually (lt_mem_nhds (half_lt_self hax))
    have h2 : ∀ᶠ y in 𝓝 x, d y < δ := hd.continuousAt.eventually (gt_mem_nhds (by linarith))
    filter_upwards [h1, h2] with y hy1 hy2
    rcases le_or_gt (d y) 0 with hy | hy
    · rw [mem_preimage, divOrInfty_of_nonpos hy]
      exact mem_of_mem_nhds hs
    · rw [mem_preimage, divOrInfty_of_pos hy]
      apply hR
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hy.le, inv_mul_eq_div, lt_div_iff₀ hy]
      calc R * d y ≤ |R| * d y := mul_le_mul_of_nonneg_right (le_abs_self R) hy.le
        _ ≤ |R| * δ := mul_le_mul_of_nonneg_left hy2.le (abs_nonneg R)
        _ < (|R| + 1) * δ := by nlinarith
        _ < ‖a y‖ := by rw [hδR]; exact hy1

end DivOrInfty

section Extension

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem continuous_elim_prod {g : X × Y → OnePoint Z} (hg : Continuous g)
    (hinf : ∀ s ∈ 𝓝 (∞ : OnePoint Z), ∃ K : Set Y, IsClosed K ∧ IsCompact K ∧
      ∀ x, ∀ y ∉ K, g (x, y) ∈ s) :
    Continuous fun q : X × OnePoint Y => q.2.elim ∞ fun y => g (q.1, y) := by
  refine continuous_iff_continuousAt.2 fun ⟨x, z⟩ => ?_
  induction z using OnePoint.rec with
  | infty =>
    intro s hs
    obtain ⟨K, hKc, hKk, hK⟩ := hinf s hs
    have hU : (univ : Set X) ×ˢ (((↑) '' K)ᶜ : Set (OnePoint Y)) ∈ 𝓝 (x, (∞ : OnePoint Y)) :=
      prod_mem_nhds univ_mem
        ((isOpen_compl_image_coe.2 ⟨hKc, hKk⟩).mem_nhds infty_notMem_image_coe)
    rw [Filter.mem_map]
    filter_upwards [hU] with q hq
    obtain ⟨x', z'⟩ := q
    induction z' using OnePoint.rec with
    | infty => exact mem_preimage.2 (mem_of_mem_nhds hs)
    | coe y => exact hK x' y fun hy => hq.2 ⟨y, hy, rfl⟩
  | coe y =>
    have hι : IsOpenEmbedding (Prod.map (id : X → X) ((↑) : Y → OnePoint Y)) :=
      IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    exact (hι.continuousAt_iff (g := fun q : X × OnePoint Y => q.2.elim ∞ fun y => g (q.1, y))
      (x := (x, y))).1 hg.continuousAt

theorem continuous_elim {g : Y → OnePoint Z} (hg : Continuous g)
    (hinf : ∀ s ∈ 𝓝 (∞ : OnePoint Z), ∃ K : Set Y, IsClosed K ∧ IsCompact K ∧
      ∀ y ∉ K, g y ∈ s) :
    Continuous fun z : OnePoint Y => z.elim ∞ g :=
  (continuous_elim_prod (X := Unit) (g := fun q => g q.2) (hg.comp continuous_snd)
    fun s hs => (hinf s hs).imp fun _ hK => ⟨hK.1, hK.2.1, fun _ y hy => hK.2.2 y hy⟩).comp
    (continuous_const.prodMk continuous_id : Continuous fun z : OnePoint Y => ((), z))

end Extension

section Pinch

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

protected def pinch (ρ : ℝ) (v : E) : OnePoint E := HSFormal.divOrInfty (ρ - ‖v‖) v

theorem pinch_eq_infty_iff {ρ : ℝ} {v : E} : HSFormal.pinch ρ v = ∞ ↔ ρ ≤ ‖v‖ := by
  rw [HSFormal.pinch, divOrInfty_eq_infty_iff, sub_nonpos]

theorem pinch_of_le {ρ : ℝ} {v : E} (h : ρ ≤ ‖v‖) : HSFormal.pinch ρ v = ∞ := pinch_eq_infty_iff.2 h

theorem pinch_of_lt {ρ : ℝ} {v : E} (h : ‖v‖ < ρ) :
    HSFormal.pinch ρ v = (((ρ - ‖v‖)⁻¹ • v : E) : OnePoint E) :=
  divOrInfty_of_pos (sub_pos.2 h) v

theorem pinch_zero {ρ : ℝ} (hρ : 0 < ρ) : HSFormal.pinch ρ (0 : E) = ((0 : E) : OnePoint E) := by
  rw [pinch_of_lt (by simpa using hρ), smul_zero]

theorem continuous_pinch {ρ : ℝ} (hρ : 0 < ρ) : Continuous (HSFormal.pinch (E := E) ρ) :=
  continuous_divOrInfty (continuous_const.sub continuous_norm) continuous_id fun v hv h0 => by
    simp only [h0, norm_zero, sub_zero] at hv
    linarith

private def pinchBallInv {ρ : ℝ} (hρ : 0 < ρ) (w : E) : ball (0 : E) ρ :=
  ⟨(ρ / (1 + ‖w‖)) • w, by
    have h1 : 0 < 1 + ‖w‖ := by positivity
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (div_pos hρ h1).le, div_mul_eq_mul_div,
      div_lt_iff₀ h1]
    nlinarith [norm_nonneg w]⟩

theorem pinchBallInv_left {ρ : ℝ} (hρ : 0 < ρ) (v : ball (0 : E) ρ) :
    pinchBallInv hρ ((ρ - ‖(v : E)‖)⁻¹ • (v : E)) = v := by
  obtain ⟨v, hv⟩ := v
  have hpos : 0 < ρ - ‖v‖ := sub_pos.2 (mem_ball_zero_iff.1 hv)
  apply Subtype.ext
  simp only [pinchBallInv]
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, smul_smul]
  convert one_smul ℝ v using 2
  field_simp
  ring

theorem pinchBallInv_right {ρ : ℝ} (hρ : 0 < ρ) (w : E) :
    (ρ - ‖(pinchBallInv hρ w : E)‖)⁻¹ • (pinchBallInv hρ w : E) = w := by
  have hpos : 0 < 1 + ‖w‖ := by positivity
  simp only [pinchBallInv]
  rw [norm_smul, Real.norm_of_nonneg (div_pos hρ hpos).le, smul_smul]
  convert one_smul ℝ w using 2
  field_simp
  ring

private def pinchBallHomeomorph {ρ : ℝ} (hρ : 0 < ρ) : ball (0 : E) ρ ≃ₜ E where
  toFun v := (ρ - ‖(v : E)‖)⁻¹ • (v : E)
  invFun := pinchBallInv hρ
  left_inv := pinchBallInv_left hρ
  right_inv := pinchBallInv_right hρ
  continuous_toFun := by
    refine Continuous.smul ?_ continuous_subtype_val
    exact (continuous_const.sub (continuous_norm.comp continuous_subtype_val)).inv₀ fun v =>
      (sub_pos.2 (mem_ball_zero_iff.1 v.2)).ne'
  continuous_invFun :=
    ((continuous_const.div (continuous_const.add continuous_norm) fun w =>
      (add_pos_of_pos_of_nonneg one_pos (norm_nonneg w)).ne').smul continuous_id).subtype_mk _

theorem pinch_coe_ball {ρ : ℝ} (hρ : 0 < ρ) (v : ball (0 : E) ρ) :
    HSFormal.pinch ρ (v : E) = ((pinchBallHomeomorph hρ v : E) : OnePoint E) :=
  pinch_of_lt (mem_ball_zero_iff.1 v.2)

private def pinchHomotopyFun (ρ : ℝ) (q : I × E) : OnePoint E :=
  HSFormal.divOrInfty (1 - (q.1 : ℝ) * (1 - ρ + ‖q.2‖)) q.2

theorem continuous_pinchHomotopyFun {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    Continuous (pinchHomotopyFun (E := E) ρ) := by
  refine continuous_divOrInfty (continuous_const.sub ((continuous_subtype_val.comp
    continuous_fst).mul (continuous_const.add (continuous_norm.comp continuous_snd))))
    continuous_snd fun q hq h0 => ?_
  rw [h0, norm_zero, add_zero] at hq
  nlinarith [q.1.2.1, q.1.2.2]

variable [ProperSpace E]

protected def pinchMap {ρ : ℝ} (hρ : 0 < ρ) : C(OnePoint E, OnePoint E) where
  toFun z := z.elim ∞ (HSFormal.pinch ρ)
  continuous_toFun := continuous_elim (continuous_pinch hρ) fun s hs =>
    ⟨closedBall 0 ρ, isClosed_closedBall, isCompact_closedBall 0 ρ, fun y hy => by
      rw [pinch_of_le (by simpa using (not_le.1 fun h => hy (mem_closedBall_zero_iff.2 h)).le)]
      exact mem_of_mem_nhds hs⟩

@[simp]
theorem pinchMap_infty {ρ : ℝ} (hρ : 0 < ρ) : HSFormal.pinchMap (E := E) hρ ∞ = ∞ := rfl

@[simp]
theorem pinchMap_coe {ρ : ℝ} (hρ : 0 < ρ) (v : E) : HSFormal.pinchMap hρ (v : OnePoint E) = HSFormal.pinch ρ v :=
  rfl

protected def pinchHomotopy {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    (ContinuousMap.id (OnePoint E)).HomotopyRel (HSFormal.pinchMap hρ) {∞} where
  toFun q := q.2.elim ∞ fun v => pinchHomotopyFun ρ (q.1, v)
  continuous_toFun := by
    refine continuous_elim_prod (continuous_pinchHomotopyFun hρ hρ1) fun s hs => ?_
    obtain ⟨R, hR⟩ := exists_forall_norm_gt_mem hs
    refine ⟨closedBall 0 R, isClosed_closedBall, isCompact_closedBall 0 R, fun t v hv => ?_⟩
    have hvR : R < ‖v‖ := by simpa using hv
    rcases le_or_gt (1 - (t : ℝ) * (1 - ρ + ‖v‖)) 0 with hd | hd
    · rw [pinchHomotopyFun, divOrInfty_of_nonpos hd]
      exact mem_of_mem_nhds hs
    · rw [pinchHomotopyFun, divOrInfty_of_pos hd]
      apply hR
      have hd1 : 1 - (t : ℝ) * (1 - ρ + ‖v‖) ≤ 1 := by
        nlinarith [t.2.1, norm_nonneg v]
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hd.le, inv_mul_eq_div]
      exact hvR.trans_le (le_div_self (norm_nonneg v) hd hd1)
  map_zero_left z := by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe v => simp [pinchHomotopyFun, divOrInfty_of_pos one_pos]
  map_one_left z := by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe v =>
      show HSFormal.divOrInfty (1 - ((1 : I) : ℝ) * (1 - ρ + ‖v‖)) v = HSFormal.pinch ρ v
      rw [Set.Icc.coe_one, HSFormal.pinch]
      congr 1
      ring
  prop' t z hz := by
    rw [mem_singleton_iff] at hz
    subst hz
    rfl

theorem pinchMap_homotopicRel_id {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    (HSFormal.pinchMap (E := E) hρ).HomotopicRel (ContinuousMap.id _) {∞} :=
  ⟨(HSFormal.pinchHomotopy hρ hρ1).symm⟩

end Pinch

section RoundSphere

protected def northPole (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1

theorem norm_northPole (n : ℕ) : ‖HSFormal.northPole n‖ = 1 := by simp [HSFormal.northPole]

private def hyperplaneEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] (ℝ ∙ HSFormal.northPole n)ᗮ :=
  haveI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by
    rw [Submodule.finrank_orthogonal_span_singleton (n := n) (by
      intro h; have := norm_northPole n; rw [h, norm_zero] at this; exact zero_ne_one this)]
    simp)).some

protected def roundSphere (n : ℕ) :
    OnePoint (EuclideanSpace ℝ (Fin n)) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  (hyperplaneEquiv n).toHomeomorph.onePointCongr.trans
    (onePointHyperplaneHomeoUnitSphere (norm_northPole n))

theorem roundSphere_infty (n : ℕ) :
    (HSFormal.roundSphere n ∞ : EuclideanSpace ℝ (Fin (n + 1))) = HSFormal.northPole n := rfl

theorem roundSphere_zero (n : ℕ) :
    (HSFormal.roundSphere n ((0 : EuclideanSpace ℝ (Fin n)) : OnePoint (EuclideanSpace ℝ (Fin n))) :
      EuclideanSpace ℝ (Fin (n + 1))) = -HSFormal.northPole n := by
  have h1 : HSFormal.roundSphere n ((0 : EuclideanSpace ℝ (Fin n)) : OnePoint (EuclideanSpace ℝ (Fin n))) =
      stereoInvFun (norm_northPole n) (hyperplaneEquiv n 0) := rfl
  rw [h1, map_zero, stereoInvFun_apply]
  norm_num [smul_smul]

protected def roundDist {n : ℕ} (z z' : OnePoint (EuclideanSpace ℝ (Fin n))) : ℝ :=
  dist (HSFormal.roundSphere n z) (HSFormal.roundSphere n z')

theorem continuous_roundDist {n : ℕ} :
    Continuous fun q : OnePoint (EuclideanSpace ℝ (Fin n)) × OnePoint _ => HSFormal.roundDist q.1 q.2 :=
  ((HSFormal.roundSphere n).continuous.comp continuous_fst).dist
    ((HSFormal.roundSphere n).continuous.comp continuous_snd)

theorem continuous_roundDist_left {n : ℕ} (z₀ : OnePoint (EuclideanSpace ℝ (Fin n))) :
    Continuous fun z => HSFormal.roundDist z₀ z :=
  continuous_const.dist (HSFormal.roundSphere n).continuous

theorem roundDist_zero_infty (n : ℕ) :
    HSFormal.roundDist ((0 : EuclideanSpace ℝ (Fin n)) : OnePoint (EuclideanSpace ℝ (Fin n))) ∞ = 2 := by
  rw [HSFormal.roundDist, Subtype.dist_eq, roundSphere_zero, roundSphere_infty, dist_eq_norm,
    ← neg_add', norm_neg, ← two_smul ℝ, norm_smul, norm_northPole]
  norm_num

end RoundSphere

protected def SphereSelfMapSurjective : Prop :=
  ∀ (n : ℕ) (g : C(OnePoint (EuclideanSpace ℝ (Fin n)), OnePoint (EuclideanSpace ℝ (Fin n)))),
    g.Homotopic (ContinuousMap.id _) → Function.Surjective g

end HSFormal
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.EquivariantSignature
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

open Module
open LinearMap (BilinForm)

namespace HSFormal

section Sylvester

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private def PosDefOn (b : BilinForm ℝ V) (W : Submodule ℝ V) : Prop :=
  ∀ v ∈ W, v ≠ 0 → 0 < b v v

private def posIndex (b : BilinForm ℝ V) : ℕ :=
  sSup {k | ∃ W : Submodule ℝ V, PosDefOn b W ∧ finrank ℝ W = k}

private def signature (b : BilinForm ℝ V) : ℤ :=
  posIndex b - posIndex (-b)

theorem disjoint_of_posDefOn {b : BilinForm ℝ V} {W N : Submodule ℝ V} (hW : PosDefOn b W)
    (hN : PosDefOn (-b) N) : Disjoint W N := by
  rw [Submodule.disjoint_def]
  intro v hvW hvN
  by_contra hv
  have h₁ := hW v hvW hv
  have h₂ := hN v hvN hv
  simp only [LinearMap.neg_apply] at h₂
  linarith

variable [FiniteDimensional ℝ V]

theorem finrank_le_of_posDefOn {b : BilinForm ℝ V} {P N W : Submodule ℝ V} (h : IsCompl P N)
    (hN : PosDefOn (-b) N) (hW : PosDefOn b W) : finrank ℝ W ≤ finrank ℝ P := by
  have hWN := Submodule.finrank_sup_add_finrank_inf_eq W N
  rw [(disjoint_of_posDefOn hW hN).eq_bot, finrank_bot] at hWN
  have := Submodule.finrank_le (W ⊔ N)
  have := Submodule.finrank_add_eq_of_isCompl h
  omega

theorem posIndex_eq_finrank {b : BilinForm ℝ V} {P N : Submodule ℝ V} (h : IsCompl P N)
    (hP : PosDefOn b P) (hN : PosDefOn (-b) N) : posIndex b = finrank ℝ P := by
  apply le_antisymm
  · refine csSup_le ⟨_, P, hP, rfl⟩ ?_
    rintro _ ⟨W, hW, rfl⟩
    exact finrank_le_of_posDefOn h hN hW
  · refine le_csSup ⟨finrank ℝ V, ?_⟩ ⟨P, hP, rfl⟩
    rintro _ ⟨W, -, rfl⟩
    exact Submodule.finrank_le W

end Sylvester

section Decomposition

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℝ V]

private structure SignatureDecomposition (ρ : Representation ℝ G V) (b : BilinForm ℝ V) where
  
  pos : Submodule ℝ V
  
  neg : Submodule ℝ V
  isCompl : IsCompl pos neg
  pos_le_comap : ∀ g, pos ≤ pos.comap (ρ g)
  neg_le_comap : ∀ g, neg ≤ neg.comap (ρ g)
  posDefOn : PosDefOn b pos
  negDefOn : PosDefOn (-b) neg
  orthogonal : ∀ v ∈ pos, ∀ w ∈ neg, b v w = 0

namespace SignatureDecomposition

variable {ρ : Representation ℝ G V} {b : BilinForm ℝ V} (d : SignatureDecomposition ρ b)

private def posChar (g : G) : ℝ :=
  LinearMap.trace ℝ d.pos (ρ.subrepresentation d.pos d.pos_le_comap g)

private def negChar (g : G) : ℝ :=
  LinearMap.trace ℝ d.neg (ρ.subrepresentation d.neg d.neg_le_comap g)

private def character (g : G) : ℂ :=
  ((d.posChar g - d.negChar g : ℝ) : ℂ)

variable [FiniteDimensional ℝ V]

theorem finrank_pos : finrank ℝ d.pos = posIndex b :=
  (posIndex_eq_finrank d.isCompl d.posDefOn d.negDefOn).symm

theorem finrank_neg : finrank ℝ d.neg = posIndex (-b) :=
  (posIndex_eq_finrank d.isCompl.symm d.negDefOn fun v hv hne => by
    simpa using d.posDefOn v hv hne).symm

theorem character_one : d.character 1 = signature b := by
  simp only [character, posChar, negChar, map_one, LinearMap.trace_one, finrank_pos, finrank_neg,
    signature]
  push_cast
  rfl

end SignatureDecomposition

open Submodule in
theorem projection_map_of_le_comap {P N : Submodule ℝ V} (h : IsCompl P N) (f : V →ₗ[ℝ] V)
    (hP : P ≤ P.comap f) (hN : N ≤ N.comap f) (v : V) :
    P.projection N h (f v) = f (P.projection N h v) := by
  conv_lhs => rw [← projection_add_projection_eq_self h v, map_add, map_add]
  rw [(projection_eq_self_iff h _).mpr (hP (projection_apply_mem h v)),
    (projection_apply_eq_zero_iff h).mpr (hN (projection_apply_mem h.symm v)), add_zero]

variable [FiniteDimensional ℝ V] {ρ : Representation ℝ G V}

theorem trace_subrepresentation_eq {P P' N' : Submodule ℝ V} (hP : ∀ g, P ≤ P.comap (ρ g))
    (hP' : ∀ g, P' ≤ P'.comap (ρ g)) (hN' : ∀ g, N' ≤ N'.comap (ρ g)) (h' : IsCompl P' N')
    (hdisj : Disjoint P N') (hdim : finrank ℝ P = finrank ℝ P') (g : G) :
    LinearMap.trace ℝ P (ρ.subrepresentation P hP g) =
      LinearMap.trace ℝ P' (ρ.subrepresentation P' hP' g) := by
  set f : P →ₗ[ℝ] P' := P'.projectionOnto N' h' ∘ₗ P.subtype
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hxN : (x : V) ∈ N' := (Submodule.projectionOnto_apply_eq_zero_iff h').mp hx
    exact Subtype.ext ((Submodule.disjoint_def.mp hdisj) _ x.2 hxN)
  set e := f.linearEquivOfInjective hf hdim
  have hcomm : ∀ x : P, e (ρ.subrepresentation P hP g x) =
      ρ.subrepresentation P' hP' g (e x) := by
    intro x
    apply Subtype.ext
    simpa [e, f] using projection_map_of_le_comap h' (ρ g) (hP' g) (hN' g) x
  rw [← LinearMap.trace_conj' _ e]
  congr 1
  refine LinearMap.ext fun x => ?_
  simp only [LinearEquiv.conj_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearEquiv.coe_coe, hcomm, LinearEquiv.apply_symm_apply]

namespace SignatureDecomposition

variable {b : BilinForm ℝ V}

theorem character_eq (d d' : SignatureDecomposition ρ b) : d.character = d'.character := by
  funext g
  have hpos : d.posChar g = d'.posChar g :=
    trace_subrepresentation_eq d.pos_le_comap d'.pos_le_comap d'.neg_le_comap d'.isCompl
      (disjoint_of_posDefOn d.posDefOn d'.negDefOn) (by rw [d.finrank_pos, d'.finrank_pos]) g
  have hneg : d.negChar g = d'.negChar g :=
    trace_subrepresentation_eq d.neg_le_comap d'.neg_le_comap d'.pos_le_comap d'.isCompl.symm
      (disjoint_of_posDefOn d'.posDefOn d.negDefOn).symm
      (by rw [d.finrank_neg, d'.finrank_neg]) g
  simp only [character, hpos, hneg]

end SignatureDecomposition

end Decomposition

section Cyclic

theorem multiset_sum_eq_sum_count_pow {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (s : Multiset ℂ) (hs : ∀ r ∈ s, r ^ n = 1) :
    s.sum = ∑ j : Fin n, (s.count (ζ ^ (j : ℕ)) : ℂ) * ζ ^ (j : ℕ) ∧
      ∑ j : Fin n, s.count (ζ ^ (j : ℕ)) = Multiset.card s := by
  classical
  have hinj : Set.InjOn (fun j : Fin n => ζ ^ (j : ℕ)) (Finset.univ : Finset (Fin n)) :=
    fun i _ j _ hij => Fin.ext (hζ.pow_inj i.2 j.2 hij)
  have hmem : ∀ r ∈ s, r ∈ Finset.univ.image (fun j : Fin n => ζ ^ (j : ℕ)) := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one (hs r hr)
    exact Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_multiset_count_of_subset s _ fun r hr => hmem r (Multiset.mem_toFinset.mp hr),
      Finset.sum_image hinj]
    simp [nsmul_eq_mul]
  · rw [← Multiset.sum_count_eq_card hmem, Finset.sum_image hinj]

theorem exists_trace_eq_sum_pow {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    {A : W →ₗ[ℝ] W} (hA : A ^ n = 1) :
    ∃ m : Fin n → ℕ, ((LinearMap.trace ℝ W A : ℝ) : ℂ) = ∑ j, (m j : ℂ) * ζ ^ (j : ℕ) ∧
      ∑ j, m j = finrank ℝ W := by
  classical
  set B := Module.finBasis ℝ W
  set M := Complex.ofRealHom.mapMatrix (LinearMap.toMatrixAlgEquiv B A)
  have hM : M ^ n = 1 := by
    simp only [M, ← map_pow, hA, map_one]
  have hroots : ∀ r ∈ M.charpoly.roots, r ^ n = 1 := by
    intro r hr
    have hr' : r ∈ spectrum ℂ M := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
      ((Polynomial.mem_roots M.charpoly_monic.ne_zero).mp hr)
    have hpow := spectrum.pow_mem_pow M n hr'
    rw [hM, spectrum.mem_iff, ← map_one (algebraMap ℂ _), ← map_sub] at hpow
    by_contra hne
    exact hpow ((sub_ne_zero.mpr hne).isUnit.map _)
  obtain ⟨hsum, hcard⟩ := multiset_sum_eq_sum_count_pow hζ _ hroots
  refine ⟨fun j => M.charpoly.roots.count (ζ ^ (j : ℕ)), ?_, ?_⟩
  · rw [← hsum, ← Matrix.trace_eq_sum_roots_charpoly, LinearMap.trace_eq_matrix_trace ℝ B]
    simp [M, Matrix.trace, LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply]
  · rw [hcard, IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]

end Cyclic

namespace SignatureDecomposition

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {ρ : Representation ℝ G V} {b : BilinForm ℝ V}

theorem prime_dvd_signature (d : SignatureDecomposition ρ b) {p k : ℕ} (hp : p.Prime) {g : G}
    (hg : g ^ p ^ (k + 1) = 1) (h : d.character g = 0) : (p : ℤ) ∣ signature b := by
  haveI : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hζ := Complex.isPrimitiveRoot_exp (p ^ (k + 1)) (NeZero.ne _)
  obtain ⟨m₁, hm₁, hs₁⟩ := exists_trace_eq_sum_pow hζ
    (A := ρ.subrepresentation d.pos d.pos_le_comap g) (by rw [← map_pow, hg, map_one])
  obtain ⟨m₂, hm₂, hs₂⟩ := exists_trace_eq_sum_pow hζ
    (A := ρ.subrepresentation d.neg d.neg_le_comap g) (by rw [← map_pow, hg, map_one])
  have key := prime_dvd_sum_of_character_vanishes p k hp _ hζ (fun j => (m₁ j : ℤ) - m₂ j) ?_
  · rw [signature, ← d.finrank_pos, ← d.finrank_neg, ← hs₁, ← hs₂]
    push_cast
    simpa [Finset.sum_sub_distrib] using key
  · simp only [character, posChar, negChar, Complex.ofReal_sub, hm₁, hm₂] at h
    rw [← h, ← Finset.sum_sub_distrib]
    push_cast
    simp [sub_mul]

end SignatureDecomposition

section Existence

variable {G : Type*} [Group G]

theorem exists_signatureDecomposition_of_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (ρ : Representation ℝ G E)
    (hρ : ∀ g v w, inner ℝ (ρ g v) (ρ g w) = inner ℝ v w) {b : BilinForm ℝ E} (hb : b.IsSymm)
    (hnd : b.Nondegenerate) (hinv : ∀ g v w, b (ρ g v) (ρ g w) = b v w) :
    Nonempty (SignatureDecomposition ρ b) := by
  classical
  have hI : BilinForm.Nondegenerate (innerₗ E) :=
    ⟨fun v hv => inner_self_eq_zero.mp (hv v), fun v hv => inner_self_eq_zero.mp (hv v)⟩
  set T := b.symmCompOfNondegenerate (innerₗ E) hI
  have hT : ∀ v w, inner ℝ (T v) w = b v w := fun v w =>
    LinearMap.congr_fun (b.comp_symmCompOfNondegenerate_apply hI v) w
  have hTs : T.IsSymmetric := fun v w => by
    rw [hT, real_inner_comm, hT, hb.eq]
  have hcomm : ∀ g v, T (ρ g v) = ρ g (T v) := by
    intro g v
    refine ext_inner_right ℝ fun w => ?_
    rw [hT, ← ρ.self_inv_apply g w, hinv, hρ, hT]
  set e := hTs.eigenvectorBasis (rfl : finrank ℝ E = finrank ℝ E)
  set μ := hTs.eigenvalues (rfl : finrank ℝ E = finrank ℝ E)
  have hTe : ∀ v i, e.repr (T v) i = μ i * e.repr v i :=
    hTs.eigenvectorBasis_apply_self_apply rfl
  have hb_eq : ∀ v w, b v w = ∑ i, μ i * (e.repr v i * e.repr w i) := by
    intro v w
    rw [← hT, ← e.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm, ← e.repr_apply_apply, ← e.repr_apply_apply, hTe, mul_assoc]
  have hcoord : ∀ w (c : ℝ), T w = c • w → ∀ j, μ j ≠ c → e.repr w j = 0 := by
    intro w c hw j hj
    have h := hTe w j
    rw [hw, map_smul, PiLp.smul_apply, smul_eq_mul] at h
    exact (mul_eq_zero.mp (by linarith : (c - μ j) * e.repr w j = 0)).resolve_left
      (sub_ne_zero.mpr hj.symm)
  have hzero : ∀ v, (∀ i, e.repr v i = 0) → v = 0 := fun v hv => by
    rw [← e.sum_repr v]
    simp [hv]
  have hμ : ∀ i, μ i ≠ 0 := by
    intro i hi
    refine e.orthonormal.ne_zero i (hnd.1 _ fun w => ?_)
    rw [hb_eq]
    exact Finset.sum_eq_zero fun j _ => by
      by_cases hij : j = i
      · simp [hij, hi]
      · simp [e.repr_self, PiLp.single_apply, hij]
  
  let Q : (ℝ → Prop) → Submodule ℝ E := fun S =>
    ⨅ (i) (_ : S (μ i)), LinearMap.ker (e.toBasis.coord i)
  have hQ : ∀ S v, v ∈ Q S ↔ ∀ i, S (μ i) → e.repr v i = 0 := by
    intro S v
    simp [Q, Submodule.mem_iInf, Basis.coord_apply, OrthonormalBasis.coe_toBasis_repr_apply]
  have hQe : ∀ S i, ¬ S (μ i) → e i ∈ Q S := by
    intro S i hi
    rw [hQ]
    intro j hj
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    simp [e.repr_self, PiLp.single_apply, hji]
  have hQinv : ∀ S g, Q S ≤ (Q S).comap (ρ g) := by
    intro S g v hv
    rw [Submodule.mem_comap, hQ]
    intro i hi
    have hw : T (ρ g⁻¹ (e i)) = μ i • ρ g⁻¹ (e i) := by
      rw [hcomm, hTs.apply_eigenvectorBasis]
      simp
      rfl
    rw [e.repr_apply_apply, ← hρ g⁻¹, ρ.inv_self_apply, ← e.sum_inner_mul_inner]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : μ j = μ i
    · rw [← e.repr_apply_apply, (hQ S v).mp hv j (hj ▸ hi), mul_zero]
    · rw [real_inner_comm, ← e.repr_apply_apply, hcoord _ _ hw j hj, zero_mul]
  refine ⟨{
    pos := Q (· ≤ 0)
    neg := Q (0 ≤ ·)
    isCompl := ⟨?_, ?_⟩
    pos_le_comap := hQinv (· ≤ 0)
    neg_le_comap := hQinv (0 ≤ ·)
    posDefOn := ?_
    negDefOn := ?_
    orthogonal := ?_ }⟩
  · rw [Submodule.disjoint_def]
    intro v hP hN
    exact hzero v fun i => (le_total (μ i) 0).elim ((hQ (· ≤ 0) v).mp hP i) ((hQ (0 ≤ ·) v).mp hN i)
  · refine codisjoint_iff_le_sup.mpr fun v _ => ?_
    rw [← e.sum_repr v]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    rcases (hμ i).lt_or_gt with h | h
    · exact Submodule.mem_sup_right (hQe (0 ≤ ·) i h.not_ge)
    · exact Submodule.mem_sup_left (hQe (· ≤ 0) i h.not_ge)
  · intro v hv hv0
    rw [hQ (· ≤ 0)] at hv
    obtain ⟨i, hi⟩ : ∃ i, e.repr v i ≠ 0 := by
      by_contra! h
      exact hv0 (hzero v h)
    rw [hb_eq]
    refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
    · rcases le_or_gt (μ j) 0 with h | h
      · simp [hv j h]
      · exact mul_nonneg h.le (mul_self_nonneg _)
    · have h : 0 < μ i := lt_of_not_ge fun h => hi (hv i h)
      exact mul_pos h (mul_self_pos.mpr hi)
  · intro v hv hv0
    rw [hQ (0 ≤ ·)] at hv
    obtain ⟨i, hi⟩ : ∃ i, e.repr v i ≠ 0 := by
      by_contra! h
      exact hv0 (hzero v h)
    rw [LinearMap.neg_apply, LinearMap.neg_apply, hb_eq, ← Finset.sum_neg_distrib]
    refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
    · rcases le_or_gt 0 (μ j) with h | h
      · simp [hv j h]
      · nlinarith [mul_self_nonneg (e.repr v j)]
    · have h : μ i < 0 := lt_of_not_ge fun h => hi (hv i h)
      nlinarith [mul_self_pos.mpr hi]
  · intro v hv w hw
    rw [hQ (· ≤ 0)] at hv
    rw [hQ (0 ≤ ·)] at hw
    rw [hb_eq]
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases le_total (μ j) 0 with h | h
    · simp [hv j h]
    · simp [hw j h]

theorem exists_signatureDecomposition [Finite G] {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (ρ : Representation ℝ G V) {b : BilinForm ℝ V} (hb : b.IsSymm)
    (hnd : b.Nondegenerate) (hinv : ∀ g v w, b (ρ g v) (ρ g w) = b v w) :
    Nonempty (SignatureDecomposition ρ b) := by
  classical
  have := Fintype.ofFinite G
  set B := Module.finBasis ℝ V
  set q : V → V → ℝ := fun v w => ∑ g : G, ∑ i, B.repr (ρ g v) i * B.repr (ρ g w) i
  have hq_inv : ∀ h v w, q (ρ h v) (ρ h w) = q v w := by
    intro h v w
    simp only [q, ← Module.End.mul_apply, ← map_mul]
    exact Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => rfl
  have hq_nonneg : ∀ v, 0 ≤ q v v := fun v =>
    Finset.sum_nonneg fun g _ => Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hq_def : ∀ v, q v v = 0 → v = 0 := by
    intro v hv
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun g _ =>
      Finset.sum_nonneg fun i _ => mul_self_nonneg _).mp hv 1 (Finset.mem_univ _)
    have h2 : ∀ i, B.repr v i = 0 := fun i => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).mp h1 i
        (Finset.mem_univ _)
      simpa using this
    exact B.repr.injective (by ext i; simp [h2])
  letI core : InnerProductSpace.Core ℝ V :=
    { inner := q
      conj_inner_symm := fun v w => by simp [q, mul_comm]
      re_inner_nonneg := fun v => by simpa using hq_nonneg v
      add_left := fun u v w => by simp [q, add_mul, Finset.sum_add_distrib]
      smul_left := fun u v r => by simp [q, Finset.mul_sum, mul_assoc]
      definite := hq_def }
  letI : NormedAddCommGroup V := @InnerProductSpace.Core.toNormedAddCommGroup ℝ V _ _ _ core
  letI : InnerProductSpace ℝ V := InnerProductSpace.ofCore core.toCore
  exact exists_signatureDecomposition_of_inner ρ hq_inv hb hnd hinv

end Existence

section Sign

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℝ V]

open Classical in

private def equivariantSignature (ρ : Representation ℝ G V) (b : BilinForm ℝ V) : G → ℂ :=
  if h : Nonempty (SignatureDecomposition ρ b) then h.some.character else 0

variable [FiniteDimensional ℝ V] {ρ : Representation ℝ G V} {b : BilinForm ℝ V}

theorem equivariantSignature_eq (d : SignatureDecomposition ρ b) :
    equivariantSignature ρ b = d.character := by
  rw [equivariantSignature, dif_pos ⟨d⟩]
  exact SignatureDecomposition.character_eq _ _

theorem equivariantSignature_one [Finite G] (hb : b.IsSymm) (hnd : b.Nondegenerate)
    (hinv : ∀ g v w, b (ρ g v) (ρ g w) = b v w) : equivariantSignature ρ b 1 = signature b := by
  obtain ⟨d⟩ := exists_signatureDecomposition ρ hb hnd hinv
  rw [equivariantSignature_eq d, d.character_one]

theorem prime_dvd_signature_of_equivariantSignature_eq_zero [Fintype G] (hb : b.IsSymm)
    (hnd : b.Nondegenerate) (hinv : ∀ g v w, b (ρ g v) (ρ g w) = b v w) {p k : ℕ}
    (hp : p.Prime) (hG : Fintype.card G = p ^ (k + 1)) {g : G}
    (h : equivariantSignature ρ b g = 0) : (p : ℤ) ∣ signature b := by
  obtain ⟨d⟩ := exists_signatureDecomposition ρ hb hnd hinv
  rw [equivariantSignature_eq d] at h
  exact d.prime_dvd_signature hp (hG ▸ pow_card_eq_one) h

end Sign

section Rational

open TensorProduct

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℚ V]

private def realRep (ρ : Representation ℚ G V) : Representation ℝ G (ℝ ⊗[ℚ] V) where
  toFun g := (ρ g).baseChange ℝ
  map_one' := by rw [map_one, LinearMap.baseChange_one]
  map_mul' g h := by rw [map_mul, LinearMap.baseChange_mul]

@[simp] lemma realRep_apply.{_lu0, _lu1} : ∀ {G : Type _lu0} {V : Type _lu1} [Group.{_lu0} G] [AddCommGroup.{_lu1} V] [_root_.Module.{0, _lu1} ℚ V] (ρ : Representation.{0, _lu0, _lu1} ℚ G V) (g : G), Eq.{_lu1 + 1} ((HSFormal.realRep.{_lu0, _lu1} ρ) g) (LinearMap.baseChange.{0, 0, _lu1, _lu1} ℝ (ρ g)) := by intros; rfl
theorem baseChange_invariant {ρ : Representation ℚ G V} {b : BilinForm ℚ V}
    (hinv : ∀ g v w, b (ρ g v) (ρ g w) = b v w) (g : G) (x y : ℝ ⊗[ℚ] V) :
    BilinForm.baseChange ℝ b (realRep ρ g x) (realRep ρ g y) = BilinForm.baseChange ℝ b x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a' w => simp [hinv]
    | add y y' hy hy' => simp only [map_add, hy, hy']
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']

theorem isSymm_baseChange_real {b : BilinForm ℚ V} (hb : b.IsSymm) :
    LinearMap.BilinForm.IsSymm (BilinForm.baseChange ℝ b) :=
  LinearMap.BilinForm.isSymm_iff.mpr
    (LinearMap.BilinForm.IsSymm.baseChange ℝ (LinearMap.BilinForm.isSymm_iff.mp hb))

theorem nondegenerate_baseChange_real [FiniteDimensional ℚ V] {b : BilinForm ℚ V}
    (hnd : b.Nondegenerate) : (BilinForm.baseChange ℝ b).Nondegenerate := by
  classical
  set B := Module.finBasis ℚ V
  rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero B] at hnd
  rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (B.baseChange ℝ)]
  have hM : LinearMap.BilinForm.toMatrix (B.baseChange ℝ) (BilinForm.baseChange ℝ b) =
      (algebraMap ℚ ℝ).mapMatrix (LinearMap.BilinForm.toMatrix B b) := by
    ext i j
    simp [LinearMap.BilinForm.toMatrix_apply, Algebra.smul_def]
  rw [hM, ← RingHom.map_det]
  exact (map_ne_zero _).mpr hnd

protected def ratEquivariantSignature (ρ : Representation ℚ G V) (b : BilinForm ℚ V) : G → ℂ :=
  equivariantSignature (realRep ρ) (BilinForm.baseChange ℝ b)

protected def ratSignature (b : BilinForm ℚ V) : ℤ :=
  signature (BilinForm.baseChange ℝ b)

variable [FiniteDimensional ℚ V] {ρ : Representation ℚ G V} {b : BilinForm ℚ V}

theorem ratEquivariantSignature_one [Finite G] (hb : b.IsSymm) (hnd : b.Nondegenerate)
    (hinv : ∀ g v w, b (ρ g v) (ρ g w) = b v w) :
    HSFormal.ratEquivariantSignature ρ b 1 = HSFormal.ratSignature b :=
  equivariantSignature_one (isSymm_baseChange_real hb) (nondegenerate_baseChange_real hnd)
    (baseChange_invariant hinv)

theorem prime_dvd_ratSignature [Fintype G] (hb : b.IsSymm) (hnd : b.Nondegenerate)
    (hinv : ∀ g v w, b (ρ g v) (ρ g w) = b v w) {p k : ℕ} (hp : p.Prime)
    (hG : Fintype.card G = p ^ (k + 1)) {g : G} (h : HSFormal.ratEquivariantSignature ρ b g = 0) :
    (p : ℤ) ∣ HSFormal.ratSignature b :=
  prime_dvd_signature_of_equivariantSignature_eq_zero (isSymm_baseChange_real hb)
    (nondegenerate_baseChange_real hnd) (baseChange_invariant hinv) hp hG h

end Rational

end HSFormal
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Cubical.Contraction
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.Cubical

open Matrix
open scoped Kronecker

namespace BasedComplex

variable {C D Y : Cubical.BasedComplex}

theorem augAt_hasDeg {b : C.X} (hb : C.deg b = 0) : BasedComplex.HasDeg C C 0 (C.augAt b) := fun σ τ h ↦ by
  simp only [augAt, BasedComplex.aug, of_apply] at h
  split_ifs at h with h₁ h₂ <;> simp_all

theorem augAt_mulVec (b : C.X) (γ : C.X → ℚ) :
    C.augAt b *ᵥ γ = fun σ ↦ if σ = b then ∑ τ, C.aug τ * γ τ else 0 := by
  ext σ; simp only [mulVec, dotProduct, augAt, of_apply]; split_ifs <;> simp

theorem sum_aug_mul_eq_zero {γ : C.X → ℚ} (h : ∀ σ, γ σ ≠ 0 → C.deg σ ≠ 0) :
    ∑ σ, C.aug σ * γ σ = 0 :=
  Finset.sum_eq_zero fun σ _ ↦ by
    by_cases hσ : γ σ = 0
    · simp [hσ]
    · simp [BasedComplex.aug, h σ hσ]

private structure Contraction (C : Cubical.BasedComplex) where
  s : Matrix C.X C.X ℚ
  deg1 : BasedComplex.HasDeg C C 1 s
  base : C.X
  base_deg : C.deg base = 0
  eq : C.d * s + s * C.d = 1 - C.augAt base

namespace Contraction

variable (S : Contraction C)

theorem augAt_mul_d : C.augAt S.base * C.d = 0 := by
  have h : C.augAt S.base = 1 - (C.d * S.s + S.s * C.d) := by rw [S.eq]; abel
  calc C.augAt S.base * C.d = C.d - C.d * S.s * C.d := by
        rw [h, Matrix.sub_mul, Matrix.one_mul, Matrix.add_mul, Matrix.mul_assoc S.s, C.d_d,
          Matrix.mul_zero, add_zero]
    _ = C.d * C.augAt S.base := by
        rw [h, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_add, ← Matrix.mul_assoc C.d C.d, C.d_d,
          Matrix.zero_mul, zero_add, Matrix.mul_assoc]
    _ = 0 := d_mul_augAt S.base_deg

theorem sum_aug_mul_d (S : Contraction C) (τ : C.X) : ∑ σ, C.aug σ * C.d σ τ = 0 := by
  have := congr_fun (congr_fun S.augAt_mul_d S.base) τ
  simpa [augAt, mul_apply] using this

protected def point : Contraction Cubical.BasedComplex.point where
  s := 0
  deg1 := BasedComplex.HasDeg.zero
  base := ()
  base_deg := rfl
  eq := by ext ⟨⟩ ⟨⟩; simp [augAt, BasedComplex.aug, Cubical.BasedComplex.point]

protected def tensor (S : Contraction C) (T : Contraction D) : Contraction (C.tensor D) where
  s := S.s ⊗ₖ 1 + C.augAt S.base ⊗ₖ T.s
  deg1 := by
    simpa using (S.deg1.kronecker BasedComplex.HasDeg.one).add
      (by simpa using (augAt_hasDeg S.base_deg).kronecker T.deg1)
  base := (S.base, T.base)
  base_deg := by simp [S.base_deg, T.base_deg]
  eq := by
    have hs : C.sgn * S.s + S.s * C.sgn = 0 := by rw [S.deg1.sgn_anticomm]; abel
    rw [tensor_augAt, tensor_d]
    calc _ = (C.d * S.s + S.s * C.d) ⊗ₖ 1 + (C.sgn * S.s + S.s * C.sgn) ⊗ₖ D.d +
          (C.d * C.augAt S.base + C.augAt S.base * C.d) ⊗ₖ T.s +
          C.augAt S.base ⊗ₖ (D.d * T.s + T.s * D.d) := by
          simp only [Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul, add_kronecker,
            kronecker_add, Matrix.mul_one, Matrix.one_mul, sgn_augAt S.base_deg, augAt_sgn]
          abel
      _ = 1 - C.augAt S.base ⊗ₖ D.augAt T.base := by
          rw [S.eq, T.eq, hs, S.augAt_mul_d, d_mul_augAt S.base_deg, add_zero, zero_kronecker,
            zero_kronecker, add_zero, add_zero, sub_kronecker, kronecker_sub, one_kronecker_one]
          abel

end Contraction

protected structure SubContraction (C : Cubical.BasedComplex) (P : C.X → Prop) where
  s : Matrix C.X C.X ℚ
  deg1 : BasedComplex.HasDeg C C 1 s
  supp : ∀ σ τ, s σ τ ≠ 0 → P σ ∧ P τ
  base : C.X
  base_mem : P base
  base_deg : C.deg base = 0
  eq : ∀ σ τ, P τ → (C.d * s + s * C.d) σ τ = (1 - C.augAt base) σ τ

namespace SubContraction

variable {P : C.X → Prop} (S : BasedComplex.SubContraction C P)

theorem fill {γ : C.X → ℚ} (hsupp : ∀ σ, γ σ ≠ 0 → P σ) (hcyc : C.d *ᵥ γ = 0)
    (haug : ∑ σ, C.aug σ * γ σ = 0) : C.d *ᵥ (S.s *ᵥ γ) = γ := by
  have key : (C.d * S.s) *ᵥ γ = (1 - C.augAt S.base - S.s * C.d) *ᵥ γ := by
    ext σ
    simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    by_cases hγ : γ τ = 0
    · simp [hγ]
    have := S.eq σ τ (hsupp τ hγ)
    rw [Matrix.add_apply] at this
    rw [Matrix.sub_apply, ← this]; ring
  rw [mulVec_mulVec, key, sub_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, hcyc,
    mulVec_zero, sub_zero, augAt_mulVec]
  ext σ; simp [haug]

theorem mulVec_supp {γ : C.X → ℚ} {σ : C.X} (h : (S.s *ᵥ γ) σ ≠ 0) : P σ := by
  obtain ⟨κ, hκ, -⟩ := exists_mulVec_ne_zero h
  exact (S.supp σ κ hκ).1

theorem s_eq_zero {k : ℕ} (hdim : ∀ ρ, P ρ → C.deg ρ ≤ k) {σ τ : C.X} (hτ : k ≤ C.deg τ) :
    S.s σ τ = 0 := by
  by_contra h
  have := S.deg1 σ τ h
  have := hdim σ (S.supp σ τ h).1
  omega

end SubContraction

private def Contraction.toSub (S : Contraction Y) (e : BasedComplex.CellEmbedding Y C) : BasedComplex.SubContraction C e.range where
  s := e.mat * S.s * e.matᵀ
  deg1 := by simpa using (e.mat_hasDeg.mul S.deg1).mul e.transpose_mat_hasDeg
  supp σ τ h := by
    obtain ⟨κ, h₁, h₂⟩ := exists_mul_apply_ne_zero h
    obtain ⟨κ', h₃, -⟩ := exists_mul_apply_ne_zero h₁
    simp only [BasedComplex.CellEmbedding.mat, transpose_apply, of_apply, ne_eq, ite_eq_right_iff,
      one_ne_zero, imp_false, not_not] at h₂ h₃
    exact ⟨⟨κ', h₃.symm⟩, ⟨κ, h₂.symm⟩⟩
  base := e.toFun S.base
  base_mem := ⟨S.base, rfl⟩
  base_deg := by rw [e.deg_eq, S.base_deg]
  eq σ τ := by
    rintro ⟨τ, rfl⟩
    have h : (C.d * (e.mat * S.s * e.matᵀ) + e.mat * S.s * e.matᵀ * C.d) * e.mat =
        (1 - C.augAt (e.toFun S.base)) * e.mat := by
      have h₁ := e.transpose_mat_mul_mat
      have h₂ := e.transpose_mat_mul_d_mul_mat
      calc _ = C.d * e.mat * S.s * (e.matᵀ * e.mat) + e.mat * S.s * (e.matᵀ * C.d * e.mat) := by
            simp only [Matrix.add_mul, Matrix.mul_assoc]
        _ = e.mat * (Y.d * S.s + S.s * Y.d) := by
            rw [h₁, h₂, e.d_mul_mat]; simp only [Matrix.mul_one, Matrix.mul_add, Matrix.mul_assoc]
        _ = _ := by rw [S.eq, Matrix.mul_sub, Matrix.sub_mul, e.mat_mul_augAt]; simp
    simpa only [e.mul_mat_apply] using congr_fun (congr_fun h σ) τ

section OneDim

variable (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (src tgt : E → V)

protected abbrev oneDim : Cubical.BasedComplex where
  X := V ⊕ E
  deg := Sum.elim (fun _ ↦ 0) fun _ ↦ 1
  d := Matrix.of fun σ τ ↦ match σ, τ with
    | .inl v, .inr e => (if v = tgt e then 1 else 0) - if v = src e then 1 else 0
    | _, _ => 0
  d_deg := by rintro (v | e) (w | f) h <;> simp_all
  d_d := by ext (v | e) (w | f) <;> simp [mul_apply, Fintype.sum_sum_type]

variable {V E src tgt}

@[simp] theorem oneDim_d_inl_inr (v : V) (e : E) :
    (BasedComplex.oneDim V E src tgt).d (.inl v) (.inr e) =
      (if v = tgt e then 1 else 0) - if v = src e then 1 else 0 := rfl
@[simp] theorem oneDim_d_inr (e : E) (τ : V ⊕ E) : (BasedComplex.oneDim V E src tgt).d (.inr e) τ = 0 := by
  cases τ <;> rfl
@[simp] theorem oneDim_d_inl_inl (v w : V) : (BasedComplex.oneDim V E src tgt).d (.inl v) (.inl w) = 0 := rfl

variable {V' E' : Type} [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
  {src' tgt' : E' → V'}

protected def oneDimEmb (fV : V → V') (fE : E → E') (hV : Function.Injective fV)
    (hE : Function.Injective fE) (hs : ∀ e, src' (fE e) = fV (src e))
    (ht : ∀ e, tgt' (fE e) = fV (tgt e)) :
    BasedComplex.CellEmbedding (BasedComplex.oneDim V E src tgt) (BasedComplex.oneDim V' E' src' tgt') where
  toFun := Sum.map fV fE
  inj := hV.sumMap hE
  deg_eq := by rintro (v | e) <;> rfl
  d_eq := by rintro (v | e) (w | f) <;> simp [hs, ht, hV.eq_iff]
  closed := by
    rintro (v | e) (w | f) h
    · simp at h
    · by_cases h₁ : v = fV (tgt f)
      · exact ⟨.inl (tgt f), by simp [h₁]⟩
      · by_cases h₂ : v = fV (src f)
        · exact ⟨.inl (src f), by simp [h₂]⟩
        · simp [h₁, h₂, hs, ht] at h
    · simp at h
    · simp at h

end OneDim

protected abbrev interval (ℓ : ℕ) : Cubical.BasedComplex := BasedComplex.oneDim (Fin (ℓ + 1)) (Fin ℓ) Fin.castSucc Fin.succ

protected abbrev circle (m : ℕ) [NeZero m] : Cubical.BasedComplex := BasedComplex.oneDim (Fin m) (Fin m) id (· + 1)

private theorem telescope (f : ℕ → ℚ) {j ℓ : ℕ} (h : j ≤ ℓ) :
    ∑ i ∈ Finset.range ℓ, (if i < j then f (i + 1) - f i else 0) = f j - f 0 := by
  induction ℓ with
  | zero => obtain rfl : j = 0 := by omega
            simp
  | succ ℓ ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.lt_or_ge j (ℓ + 1) with hj | hj
    · rw [ih (by omega), if_neg (by omega), add_zero]
    · obtain rfl : j = ℓ + 1 := by omega
      rw [Finset.sum_congr rfl fun i hi ↦ if_pos (by simp at hi; omega), Finset.sum_range_sub,
        if_pos (by omega)]
      ring

private theorem interval_sum_vertex {ℓ : ℕ} (k j : Fin (ℓ + 1)) :
    ∑ x : Fin ℓ, ((if k = x.succ then (1 : ℚ) else 0) - if k = x.castSucc then 1 else 0) *
      (if (x : ℕ) < j then 1 else 0) = (if k = j then 1 else 0) - if k = 0 then 1 else 0 := by
  have h := telescope (fun n : ℕ ↦ if (k : ℕ) = n then (1 : ℚ) else 0) (Nat.lt_succ_iff.mp j.2)
  rw [← Fin.sum_univ_eq_sum_range] at h
  convert h using 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have e1 : k = i.succ ↔ (k : ℕ) = i + 1 := by rw [Fin.ext_iff, Fin.val_succ]
    have e2 : k = i.castSucc ↔ (k : ℕ) = i := by rw [Fin.ext_iff, Fin.val_castSucc]
    by_cases hi : (i : ℕ) < j
    · simp only [hi, ite_true, mul_one, e1, e2]
    · simp only [hi, ite_false, mul_zero]
  · simp only [Fin.ext_iff, Fin.val_zero]

private theorem interval_sum_edge {ℓ : ℕ} (k j : Fin ℓ) :
    ∑ x : Fin (ℓ + 1), (if (k : ℕ) < x then (1 : ℚ) else 0) *
      ((if x = j.succ then 1 else 0) - if x = j.castSucc then 1 else 0) =
      if k = j then 1 else 0 := by
  simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  simp only [Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]

  split_ifs <;> first | (exfalso; omega) | norm_num

private def interval.coneMat (ℓ : ℕ) : Matrix (BasedComplex.interval ℓ).X (BasedComplex.interval ℓ).X ℚ :=
  Matrix.of fun σ τ ↦ match σ, τ with
    | .inr i, .inl j => if (i : ℕ) < j then 1 else 0
    | _, _ => 0

@[simp] theorem interval.coneMat_inr_inl (ℓ : ℕ) (i : Fin ℓ) (j : Fin (ℓ + 1)) :
    BasedComplex.interval.coneMat ℓ (.inr i) (.inl j) = if (i : ℕ) < j then 1 else 0 := rfl
@[simp] theorem interval.coneMat_inl (ℓ : ℕ) (k : Fin (ℓ + 1)) (τ : (BasedComplex.interval ℓ).X) :
    BasedComplex.interval.coneMat ℓ (.inl k) τ = 0 := by cases τ <;> rfl
@[simp] theorem interval.coneMat_inr_inr (ℓ : ℕ) (i j : Fin ℓ) :
    BasedComplex.interval.coneMat ℓ (.inr i) (.inr j) = 0 := rfl

private def interval.contraction (ℓ : ℕ) : Contraction (BasedComplex.interval ℓ) where
  s := BasedComplex.interval.coneMat ℓ
  deg1 := by rintro (k | k) (j | j) h <;> simp_all
  base := .inl 0
  base_deg := rfl
  eq := by
    ext (k | k) (j | j) <;>
      simp only [Matrix.add_apply, mul_apply, Fintype.sum_sum_type, Matrix.sub_apply, one_apply, augAt, BasedComplex.aug,
        of_apply, BasedComplex.interval.coneMat_inl,
        BasedComplex.interval.coneMat_inr_inl, BasedComplex.interval.coneMat_inr_inr, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero, zero_add, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, ite_false, Sum.elim_inl, Sum.elim_inr, one_ne_zero, ite_true, sub_zero]
    all_goals first | exact interval_sum_vertex _ _ | exact interval_sum_edge _ _ | simp

private def interval.subpath (m a ℓ : ℕ) (h : a + ℓ ≤ m) : BasedComplex.CellEmbedding (BasedComplex.interval ℓ) (BasedComplex.interval m) :=
  BasedComplex.oneDimEmb (fun j ↦ ⟨a + j, by have := j.2; omega⟩) (fun i ↦ ⟨a + i, by have := i.2; omega⟩)
    (fun x y hxy ↦ by simpa [Fin.ext_iff] using hxy)
    (fun x y hxy ↦ by simpa [Fin.ext_iff] using hxy)
    (fun e ↦ by ext; simp) (fun e ↦ by ext; simp; omega)

protected def circle.arc (m : ℕ) [NeZero m] (a : Fin m) (ℓ : ℕ) (h : ℓ < m) :
    BasedComplex.CellEmbedding (BasedComplex.interval ℓ) (BasedComplex.circle m) :=
  BasedComplex.oneDimEmb (fun j ↦ a + Fin.castLE (by omega) j) (fun i ↦ a + Fin.castLE (by omega) i)
    (fun x y hxy ↦ Fin.castLE_injective _ (add_left_cancel hxy))
    (fun x y hxy ↦ Fin.castLE_injective _ (add_left_cancel hxy))
    (fun e ↦ by simp only [id]; congr 1)
    (fun e ↦ by
      rw [add_assoc]; congr 1
      ext; simp only [Fin.val_add, Fin.val_castLE, Fin.val_succ, Fin.val_one', Nat.add_mod_mod]
      exact Nat.mod_eq_of_lt (by have := e.2; omega))

protected abbrev prodComplex : (n : ℕ) → (Fin n → Cubical.BasedComplex) → Cubical.BasedComplex
  | 0, _ => BasedComplex.point
  | n + 1, C => (C 0).tensor (BasedComplex.prodComplex n fun i ↦ C i.succ)

protected def Contraction.prod : (n : ℕ) → {C : Fin n → Cubical.BasedComplex} → (∀ i, Contraction (C i)) →
    Contraction (BasedComplex.prodComplex n C)
  | 0, _, _ => Contraction.point
  | n + 1, _, S => (S 0).tensor (Contraction.prod n fun i ↦ S i.succ)

protected def CellEmbedding.id (C : Cubical.BasedComplex) : BasedComplex.CellEmbedding C C :=
  ⟨_root_.id, Function.injective_id, fun _ ↦ rfl, fun _ _ ↦ rfl, fun ρ _ _ ↦ ⟨ρ, rfl⟩⟩

protected def CellEmbedding.prod : (n : ℕ) → {Y C : Fin n → Cubical.BasedComplex} →
    (∀ i, BasedComplex.CellEmbedding (Y i) (C i)) → BasedComplex.CellEmbedding (BasedComplex.prodComplex n Y) (BasedComplex.prodComplex n C)
  | 0, _, _, _ => BasedComplex.CellEmbedding.id _
  | n + 1, _, _, e => (e 0).tensor (BasedComplex.CellEmbedding.prod n fun i ↦ e i.succ)

protected abbrev cube (m n : ℕ) : Cubical.BasedComplex := BasedComplex.prodComplex n fun _ ↦ BasedComplex.interval m

protected abbrev torus (m n : ℕ) [NeZero m] : Cubical.BasedComplex := BasedComplex.prodComplex n fun _ ↦ BasedComplex.circle m

protected abbrev box {n : ℕ} (ℓ : Fin n → ℕ) : Cubical.BasedComplex := BasedComplex.prodComplex n fun i ↦ BasedComplex.interval (ℓ i)

private def box.contraction {n : ℕ} (ℓ : Fin n → ℕ) : Contraction (BasedComplex.box ℓ) :=
  Contraction.prod n fun i ↦ BasedComplex.interval.contraction (ℓ i)

protected def cube.boxEmb (m : ℕ) {n : ℕ} (a ℓ : Fin n → ℕ) (h : ∀ i, a i + ℓ i ≤ m) :
    BasedComplex.CellEmbedding (BasedComplex.box ℓ) (BasedComplex.cube m n) :=
  BasedComplex.CellEmbedding.prod n fun i ↦ BasedComplex.interval.subpath m (a i) (ℓ i) (h i)

protected def torus.boxEmb (m : ℕ) [NeZero m] {n : ℕ} (a : Fin n → Fin m) (ℓ : Fin n → ℕ)
    (h : ∀ i, ℓ i < m) : BasedComplex.CellEmbedding (BasedComplex.box ℓ) (BasedComplex.torus m n) :=
  BasedComplex.CellEmbedding.prod n fun i ↦ BasedComplex.circle.arc m (a i) (ℓ i) (h i)

protected def cube.boxContraction (m : ℕ) {n : ℕ} (a ℓ : Fin n → ℕ) (h : ∀ i, a i + ℓ i ≤ m) :
    BasedComplex.SubContraction (BasedComplex.cube m n) (BasedComplex.cube.boxEmb m a ℓ h).range :=
  (BasedComplex.box.contraction ℓ).toSub _

protected def torus.boxContraction (m : ℕ) [NeZero m] {n : ℕ} (a : Fin n → Fin m) (ℓ : Fin n → ℕ)
    (h : ∀ i, ℓ i < m) : BasedComplex.SubContraction (BasedComplex.torus m n) (BasedComplex.torus.boxEmb m a ℓ h).range :=
  (BasedComplex.box.contraction ℓ).toSub _

protected def IsAugmented (C : Cubical.BasedComplex) : Prop := ∀ σ, ∑ τ, C.aug τ * C.d τ σ = 0

theorem Contraction.isAugmented (S : Contraction C) : C.IsAugmented := S.sum_aug_mul_d

theorem isAugmented_point : BasedComplex.point.IsAugmented := fun _ ↦ by simp [BasedComplex.point]

theorem isAugmented_oneDim (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (src tgt : E → V) : (BasedComplex.oneDim V E src tgt).IsAugmented := by
  rintro (v | e) <;> simp [Fintype.sum_sum_type, BasedComplex.aug]

theorem IsAugmented.tensor (hC : C.IsAugmented) (hD : D.IsAugmented) :
    (C.tensor D).IsAugmented := by
  rintro ⟨σ, σ'⟩
  simp only [tensor_aug, Matrix.add_apply, kronecker_apply, Fintype.sum_prod_type, mul_add,
    Finset.sum_add_distrib]
  have e₁ : ∀ τ : C.X, ∑ τ' : D.X, C.aug τ * D.aug τ' * (C.d τ σ * (1 : Matrix D.X D.X ℚ) τ' σ') =
      D.aug σ' * (C.aug τ * C.d τ σ) := fun τ ↦ by
    rw [Finset.sum_eq_single σ' (fun τ' _ h ↦ by simp [one_apply_ne h]) (by simp)]
    simp; ring
  have e₂ : ∀ τ : C.X, ∑ τ' : D.X, C.aug τ * D.aug τ' * (C.sgn τ σ * D.d τ' σ') =
      C.aug τ * C.sgn τ σ * ∑ τ', D.aug τ' * D.d τ' σ' := fun τ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [e₁, e₂, hD σ', ← Finset.mul_sum, hC σ, mul_zero, Finset.sum_const_zero, add_zero]

theorem IsAugmented.prod : (n : ℕ) → {C : Fin n → Cubical.BasedComplex} → (∀ i, (C i).IsAugmented) →
    (BasedComplex.prodComplex n C).IsAugmented
  | 0, _, _ => isAugmented_point
  | n + 1, _, h => (h 0).tensor (BasedComplex.IsAugmented.prod n fun i ↦ h i.succ)

private def augHom (hC : C.IsAugmented) : BasedComplex.Hom C BasedComplex.point where
  f := Matrix.of fun _ σ ↦ C.aug σ
  deg0 _ σ h := by
    simp only [of_apply, BasedComplex.aug, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h
    simp [h, BasedComplex.point]
  comm := by
    ext _ σ
    simp only [BasedComplex.point, Matrix.zero_apply, mul_apply, of_apply, zero_mul, Finset.sum_const_zero]
    exact (hC σ).symm

private def vertexHom {b : C.X} (hb : C.deg b = 0) : BasedComplex.Hom BasedComplex.point C where
  f := Matrix.of fun σ _ ↦ if σ = b then 1 else 0
  deg0 σ _ h := by
    simp only [of_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h
    simp [h, hb, BasedComplex.point]
  comm := by
    ext σ _
    simp only [BasedComplex.point, Matrix.zero_apply, mul_apply, of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero]
    by_contra h
    have := C.d_deg σ b h
    omega

private def Contraction.htpyEquivPoint (S : Contraction C) : BasedComplex.HtpyEquiv C Cubical.BasedComplex.point where
  hom := augHom S.isAugmented
  inv := vertexHom S.base_deg
  homInv :=
    { h := -S.s
      deg1 := S.deg1.neg
      eq := by
        have e : (vertexHom S.base_deg).f * (augHom S.isAugmented).f = C.augAt S.base := by
          ext σ τ; simp [vertexHom, augHom, augAt, mul_apply, Cubical.BasedComplex.point]
        rw [BasedComplex.Hom.comp_f, e, BasedComplex.Hom.id_f, Matrix.mul_neg, Matrix.neg_mul, ← neg_add, S.eq]; abel }
  invHom := BasedComplex.Htpy.ofEq <| BasedComplex.Hom.ext <| by
    ext ⟨⟩ ⟨⟩
    simp [vertexHom, augHom, mul_apply, BasedComplex.aug, S.base_deg, BasedComplex.Hom.id, Cubical.BasedComplex.point]

end BasedComplex

end HSFormal.Cubical

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.PadicDisplacement
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

open Set Filter
open scoped Topology

namespace HSFormal

section PadicDisplacement

theorem padic_power_subgroup_isOpen (p : ℕ) [Fact (Nat.Prime p)] (n : ℕ) :
    IsOpen (Ideal.span {(p : ℤ_[p]) ^ n} : Set ℤ_[p]) := by
  have hset : (Ideal.span {(p : ℤ_[p]) ^ n} : Set ℤ_[p]) =
      {g : ℤ_[p] | ‖g‖ < (p : ℝ) ^ (-(n : ℤ) + 1)} := by
    ext g
    exact (PadicInt.norm_le_pow_iff_mem_span_pow g n).symm.trans
      (PadicInt.norm_le_pow_iff_norm_lt_pow_add_one g (-(n : ℤ)))
  rw [hset]
  exact isOpen_lt continuous_norm continuous_const

theorem padic_power_subgroups_shrink (p : ℕ) [Fact (Nat.Prime p)]
    (V : Set ℤ_[p]) (hV : V ∈ 𝓝 (0 : ℤ_[p])) :
    ∀ᶠ n : ℕ in atTop, (Ideal.span {(p : ℤ_[p]) ^ n} : Set ℤ_[p]) ⊆ V := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨N, hN⟩ := PadicInt.exists_pow_neg_lt p hε
  refine eventually_atTop.2 ⟨N, fun n hn g hg => hball ?_⟩
  have hp : 1 ≤ (p : ℝ) := by
    exact_mod_cast (Nat.Prime.one_lt (Fact.out : Nat.Prime p)).le
  have hpow : (p : ℝ) ^ (-(n : ℤ)) ≤ (p : ℝ) ^ (-(N : ℤ)) :=
    zpow_le_zpow_right₀ hp (neg_le_neg (Int.ofNat_le.mpr hn))
  have hnorm : ‖g‖ ≤ (p : ℝ) ^ (-(n : ℤ)) :=
    (PadicInt.norm_le_pow_iff_mem_span_pow g n).mpr hg
  simpa only [Metric.mem_ball, dist_zero_right] using
    (hnorm.trans hpow).trans_lt hN

variable {p : ℕ} [Fact (Nat.Prime p)]
variable {X : Type*} [MetricSpace X] [AddAction ℤ_[p] X] [ContinuousVAdd ℤ_[p] X]

theorem eventually_padic_power_uniform_displacement {K : Set X} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ g ∈ (Ideal.span {(p : ℤ_[p]) ^ n} : Set ℤ_[p]),
      ∀ x ∈ K, dist (g +ᵥ x) x < ε := by
  exact eventually_uniform_vadd_displacement_of_shrinking
    (fun n => (Ideal.span {(p : ℤ_[p]) ^ n} : Set ℤ_[p]))
    (padic_power_subgroups_shrink p) hK hε

theorem eventually_padic_depth_uniform_displacement {I : Type*} {l : Filter I}
    (depth : I → ℕ) (hdepth : Tendsto depth l atTop)
    {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ g ∈ (Ideal.span {(p : ℤ_[p]) ^ depth i} : Set ℤ_[p]),
      ∀ x ∈ K, dist (g +ᵥ x) x < ε := by
  exact hdepth.eventually (eventually_padic_power_uniform_displacement (p := p) hK hε)

end PadicDisplacement

end HSFormal

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.SignatureRing
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

open Module Submodule TensorProduct
open LinearMap (BilinForm)

namespace HSFormal

section Involution

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℝ V]

private structure IsSignatureInvolution (ρ : Representation ℝ G V) (b : BilinForm ℝ V)
    (J : V →ₗ[ℝ] V) : Prop where
  apply_apply : ∀ v, J (J v) = v
  comm : ∀ g v, J (ρ g v) = ρ g (J v)
  selfAdjoint : ∀ v w, b (J v) w = b v (J w)
  posDef : ∀ v, v ≠ 0 → 0 < b (J v) v

theorem trace_restrict_eq [FiniteDimensional ℝ V] {P N : Submodule ℝ V} (h : IsCompl P N)
    (f : V →ₗ[ℝ] V) (hf : P ≤ P.comap f) :
    LinearMap.trace ℝ P (f.restrict hf) = LinearMap.trace ℝ V (f ∘ₗ P.projection N h) := by
  rw [Submodule.projection, ← LinearMap.comp_assoc, LinearMap.trace_comp_comm']
  congr 1
  ext x
  simp [Submodule.projectionOnto_apply_left h ⟨f x, hf x.2⟩]

namespace SignatureDecomposition

variable {ρ : Representation ℝ G V} {b : BilinForm ℝ V} (d : SignatureDecomposition ρ b)

protected def involution : V →ₗ[ℝ] V :=
  d.pos.projection d.neg d.isCompl - d.neg.projection d.pos d.isCompl.symm

theorem involution_apply (v : V) :
    d.involution v =
      d.pos.projection d.neg d.isCompl v - d.neg.projection d.pos d.isCompl.symm v :=
  rfl

theorem involution_of_mem_pos {v : V} (hv : v ∈ d.pos) : d.involution v = v := by
  rw [involution_apply, (projection_eq_self_iff d.isCompl _).mpr hv,
    (projection_apply_eq_zero_iff d.isCompl.symm).mpr hv, sub_zero]

theorem involution_of_mem_neg {v : V} (hv : v ∈ d.neg) : d.involution v = -v := by
  rw [involution_apply, (projection_eq_self_iff d.isCompl.symm _).mpr hv,
    (projection_apply_eq_zero_iff d.isCompl).mpr hv, zero_sub]

theorem exists_add (v : V) : ∃ a c, a ∈ d.pos ∧ c ∈ d.neg ∧ a + c = v :=
  ⟨_, _, projection_apply_mem d.isCompl v, projection_apply_mem d.isCompl.symm v,
    projection_add_projection_eq_self d.isCompl v⟩

theorem apply_involution_add (hb : b.IsSymm) {a c a' c' : V} (ha : a ∈ d.pos) (hc : c ∈ d.neg)
    (ha' : a' ∈ d.pos) (hc' : c' ∈ d.neg) :
    b (d.involution (a + c)) (a' + c') = b a a' - b c c' := by
  have h₁ := d.orthogonal a ha c' hc'
  have h₂ : b c a' = 0 := by rw [hb.eq]; exact d.orthogonal a' ha' c hc
  rw [map_add d.involution, d.involution_of_mem_pos ha, d.involution_of_mem_neg hc]
  simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, h₁, h₂]
  ring

theorem isSignatureInvolution (hb : b.IsSymm) : IsSignatureInvolution ρ b d.involution := by
  refine ⟨fun v => ?_, fun g v => ?_, fun v w => ?_, fun v hv => ?_⟩
  · obtain ⟨a, c, ha, hc, rfl⟩ := d.exists_add v
    rw [map_add, d.involution_of_mem_pos ha, d.involution_of_mem_neg hc, map_add, map_neg,
      d.involution_of_mem_pos ha, d.involution_of_mem_neg hc, neg_neg]
  · simp only [involution_apply, map_sub,
      projection_map_of_le_comap d.isCompl _ (d.pos_le_comap g) (d.neg_le_comap g),
      projection_map_of_le_comap d.isCompl.symm _ (d.neg_le_comap g) (d.pos_le_comap g)]
  · obtain ⟨a, c, ha, hc, rfl⟩ := d.exists_add v
    obtain ⟨a', c', ha', hc', rfl⟩ := d.exists_add w
    rw [d.apply_involution_add hb ha hc ha' hc', hb.eq (a + c),
      d.apply_involution_add hb ha' hc' ha hc,
      hb.eq a', hb.eq c']
  · obtain ⟨a, c, ha, hc, rfl⟩ := d.exists_add v
    rw [d.apply_involution_add hb ha hc ha hc]
    have hc' : ∀ h : c ≠ 0, 0 < -b c c := fun h => by simpa using d.negDefOn c hc h
    by_cases h : a = 0
    · subst h
      have := hc' fun h => hv (by simp [h])
      simp only [map_zero]
      linarith
    · have := d.posDefOn a ha h
      by_cases h' : c = 0
      · simp [h', this]
      · linarith [hc' h']

theorem character_eq_trace [FiniteDimensional ℝ V] (g : G) :
    d.character g = ((LinearMap.trace ℝ V (ρ g ∘ₗ d.involution) : ℝ) : ℂ) := by
  have h₁ := trace_restrict_eq d.isCompl (ρ g) (d.pos_le_comap g)
  have h₂ := trace_restrict_eq d.isCompl.symm (ρ g) (d.neg_le_comap g)
  rw [character, posChar, negChar]
  erw [h₁, h₂]
  rw [SignatureDecomposition.involution, LinearMap.comp_sub, map_sub]

end SignatureDecomposition

namespace IsSignatureInvolution

variable {ρ : Representation ℝ G V} {b : BilinForm ℝ V} {J : V →ₗ[ℝ] V}

theorem mem_ker_sub_id {v : V} : v ∈ LinearMap.ker (J - LinearMap.id) ↔ J v = v := by
  simp [sub_eq_zero]

theorem mem_ker_add_id {v : V} : v ∈ LinearMap.ker (J + LinearMap.id) ↔ J v = -v := by
  simp [add_eq_zero_iff_eq_neg]

private def decomposition (hJ : IsSignatureInvolution ρ b J) : SignatureDecomposition ρ b where
  pos := LinearMap.ker (J - LinearMap.id)
  neg := LinearMap.ker (J + LinearMap.id)
  isCompl := by
    refine ⟨Submodule.disjoint_def.mpr fun v h₁ h₂ => ?_, codisjoint_iff_le_sup.mpr fun v _ => ?_⟩
    · rw [mem_ker_sub_id] at h₁
      rw [mem_ker_add_id, h₁] at h₂
      have h : (2 : ℝ) • v = 0 := by rw [two_smul]; nth_rw 2 [h₂]; exact add_neg_cancel v
      exact (smul_eq_zero.mp h).resolve_left two_ne_zero
    · refine Submodule.mem_sup.mpr ⟨(1 / 2 : ℝ) • (v + J v), ?_, (1 / 2 : ℝ) • (v - J v), ?_, ?_⟩
      · rw [mem_ker_sub_id, map_smul, map_add, hJ.apply_apply, add_comm]
      · rw [mem_ker_add_id, map_smul, map_sub, hJ.apply_apply, ← smul_neg, neg_sub]
      · rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ, smul_smul]
        norm_num
  pos_le_comap g v hv := by
    rw [Submodule.mem_comap, mem_ker_sub_id, hJ.comm, mem_ker_sub_id.mp hv]
  neg_le_comap g v hv := by
    rw [Submodule.mem_comap, mem_ker_add_id, hJ.comm, mem_ker_add_id.mp hv, map_neg]
  posDefOn v hv h := by
    simpa [mem_ker_sub_id.mp hv] using hJ.posDef v h
  negDefOn v hv h := by
    simpa [mem_ker_add_id.mp hv] using hJ.posDef v h
  orthogonal v hv w hw := by
    have := hJ.selfAdjoint v w
    rw [mem_ker_sub_id.mp hv, mem_ker_add_id.mp hw, map_neg] at this
    linarith

theorem involution_decomposition (hJ : IsSignatureInvolution ρ b J) :
    hJ.decomposition.involution = J := by
  ext v
  obtain ⟨a, c, ha, hc, rfl⟩ := hJ.decomposition.exists_add v
  rw [map_add, map_add, hJ.decomposition.involution_of_mem_pos ha,
    hJ.decomposition.involution_of_mem_neg hc, mem_ker_sub_id.mp ha, mem_ker_add_id.mp hc]

theorem equivariantSignature_apply [FiniteDimensional ℝ V] (hJ : IsSignatureInvolution ρ b J)
    (g : G) : equivariantSignature ρ b g = ((LinearMap.trace ℝ V (ρ g ∘ₗ J) : ℝ) : ℂ) := by
  rw [equivariantSignature_eq hJ.decomposition, SignatureDecomposition.character_eq_trace,
    involution_decomposition]

theorem nondegenerate (hJ : IsSignatureInvolution ρ b J) : b.Nondegenerate := by
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · by_contra h
    have := hJ.posDef v h
    rw [hJ.selfAdjoint, hv] at this
    exact lt_irrefl _ this
  · by_contra h
    have := hJ.posDef v h
    rw [hv] at this
    exact lt_irrefl _ this

end IsSignatureInvolution

end Involution

section Laws

variable {G : Type*} [Group G]

protected structure IsInvariantForm {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (b : BilinForm k V) : Prop where
  isSymm : b.IsSymm
  nondegenerate : b.Nondegenerate
  map_map : ∀ g v w, b (ρ g v) (ρ g w) = b v w

protected def orthSum {k V₁ V₂ : Type*} [CommRing k] [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂]
    [Module k V₂] (b₁ : BilinForm k V₁) (b₂ : BilinForm k V₂) : BilinForm k (V₁ × V₂) :=
  b₁.compl₁₂ (LinearMap.fst k V₁ V₂) (LinearMap.fst k V₁ V₂) +
    b₂.compl₁₂ (LinearMap.snd k V₁ V₂) (LinearMap.snd k V₁ V₂)

@[simp]
theorem orthSum_apply {k V₁ V₂ : Type*} [CommRing k] [AddCommGroup V₁] [Module k V₁]
    [AddCommGroup V₂] [Module k V₂] (b₁ : BilinForm k V₁) (b₂ : BilinForm k V₂)
    (x y : V₁ × V₂) : HSFormal.orthSum b₁ b₂ x y = b₁ x.1 y.1 + b₂ x.2 y.2 :=
  rfl

namespace IsInvariantForm

variable {k V₁ V₂ : Type*} [CommRing k] [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂]
  [Module k V₂] {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
  {b₁ : BilinForm k V₁} {b₂ : BilinForm k V₂}

theorem neg (h : HSFormal.IsInvariantForm ρ₁ b₁) : HSFormal.IsInvariantForm ρ₁ (-b₁) where
  isSymm := ⟨fun x y => by simp [h.isSymm.eq x y]⟩
  nondegenerate := ⟨fun x hx => h.nondegenerate.1 x fun y => by simpa using hx y,
    fun x hx => h.nondegenerate.2 x fun y => by simpa using hx y⟩
  map_map g v w := by simp [h.map_map]

theorem orthSum (h₁ : HSFormal.IsInvariantForm ρ₁ b₁) (h₂ : HSFormal.IsInvariantForm ρ₂ b₂) :
    HSFormal.IsInvariantForm (ρ₁.prod ρ₂) (HSFormal.orthSum b₁ b₂) where
  isSymm := ⟨fun x y => by simp [h₁.isSymm.eq x.1, h₂.isSymm.eq x.2]⟩
  nondegenerate := ⟨fun x hx => Prod.ext
      (h₁.nondegenerate.1 x.1 fun y => by simpa using hx (y, 0))
      (h₂.nondegenerate.1 x.2 fun y => by simpa using hx (0, y)),
    fun x hx => Prod.ext
      (h₁.nondegenerate.2 x.1 fun y => by simpa using hx (y, 0))
      (h₂.nondegenerate.2 x.2 fun y => by simpa using hx (0, y))⟩
  map_map g v w := by simp [h₁.map_map, h₂.map_map]

end IsInvariantForm

variable {V V₁ V₂ : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V₁] [Module ℝ V₁]
  [AddCommGroup V₂] [Module ℝ V₂]
  {ρ : Representation ℝ G V} {ρ₁ : Representation ℝ G V₁} {ρ₂ : Representation ℝ G V₂}
  {b : BilinForm ℝ V} {b₁ : BilinForm ℝ V₁} {b₂ : BilinForm ℝ V₂} {J : V →ₗ[ℝ] V}

namespace IsSignatureInvolution

theorem nonneg (hJ : IsSignatureInvolution ρ b J) (v : V) : 0 ≤ b (J v) v := by
  by_cases h : v = 0
  · simp [h]
  · exact (hJ.posDef v h).le

theorem congr {J : V₁ →ₗ[ℝ] V₁} (hJ : IsSignatureInvolution ρ₁ b₁ J) (e : V₁ ≃ₗ[ℝ] V₂)
    (he : ∀ g v, e (ρ₁ g v) = ρ₂ g (e v)) (hbe : ∀ v w, b₂ (e v) (e w) = b₁ v w) :
    IsSignatureInvolution ρ₂ b₂ (e.conj J) := by
  have he' : ∀ g v, e.symm (ρ₂ g v) = ρ₁ g (e.symm v) := fun g v => by
    rw [LinearEquiv.symm_apply_eq, he, LinearEquiv.apply_symm_apply]
  refine ⟨fun v => ?_, fun g v => ?_, fun v w => ?_, fun v hv => ?_⟩
  · simp [hJ.apply_apply]
  · simp [he', hJ.comm, he]
  · rw [LinearEquiv.conj_apply_apply, LinearEquiv.conj_apply_apply, ← e.apply_symm_apply w, hbe,
      ← e.apply_symm_apply v, hbe, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
      hJ.selfAdjoint]
  · rw [LinearEquiv.conj_apply_apply, ← e.apply_symm_apply v, hbe, LinearEquiv.symm_apply_apply]
    exact hJ.posDef _ (by simpa using hv)

theorem neg (hJ : IsSignatureInvolution ρ b J) : IsSignatureInvolution ρ (-b) (-J) :=
  ⟨fun v => by simp [hJ.apply_apply], fun g v => by simp [hJ.comm],
    fun v w => by simp [hJ.selfAdjoint], fun v hv => by simpa using hJ.posDef v hv⟩

theorem smul (hJ : IsSignatureInvolution ρ b J) {c : ℝ} (hc : 0 < c) :
    IsSignatureInvolution ρ (c • b) J :=
  ⟨hJ.apply_apply, hJ.comm, fun v w => by simp [hJ.selfAdjoint],
    fun v hv => by simpa using mul_pos hc (hJ.posDef v hv)⟩

theorem prodMap {J₁ : V₁ →ₗ[ℝ] V₁} {J₂ : V₂ →ₗ[ℝ] V₂} (hJ₁ : IsSignatureInvolution ρ₁ b₁ J₁)
    (hJ₂ : IsSignatureInvolution ρ₂ b₂ J₂) :
    IsSignatureInvolution (ρ₁.prod ρ₂) (HSFormal.orthSum b₁ b₂) (J₁.prodMap J₂) := by
  refine ⟨fun v => ?_, fun g v => ?_, fun v w => ?_, fun v hv => ?_⟩
  · simp [hJ₁.apply_apply, hJ₂.apply_apply]
  · simp [hJ₁.comm, hJ₂.comm]
  · simp [hJ₁.selfAdjoint, hJ₂.selfAdjoint]
  · simp only [LinearMap.prodMap_apply, orthSum_apply]
    by_cases h : v.1 = 0
    · have h₂ : v.2 ≠ 0 := fun h₂ => hv (Prod.ext h h₂)
      linarith [hJ₁.nonneg v.1, hJ₂.posDef _ h₂]
    · linarith [hJ₁.posDef _ h, hJ₂.nonneg v.2]

end IsSignatureInvolution

theorem posDefOn_smul_iff {c : ℝ} (hc : 0 < c) {W : Submodule ℝ V} :
    PosDefOn (c • b) W ↔ PosDefOn b W := by
  simp only [PosDefOn, LinearMap.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left hc]

theorem signature_smul {c : ℝ} (hc : 0 < c) (b : BilinForm ℝ V) :
    signature (c • b) = signature b := by
  have h : -(c • b) = c • -b := by ext; simp
  rw [signature, signature, h]
  simp only [posIndex, posDefOn_smul_iff hc]

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂]

theorem IsInvariantForm.exists_isSignatureInvolution [Finite G] (hb : HSFormal.IsInvariantForm ρ b) :
    ∃ J, IsSignatureInvolution ρ b J :=
  let ⟨d⟩ := exists_signatureDecomposition ρ hb.isSymm hb.nondegenerate hb.map_map
  ⟨d.involution, d.isSignatureInvolution hb.isSymm⟩

theorem IsSignatureInvolution.equivariantSignature_congr {J : V₁ →ₗ[ℝ] V₁}
    (hJ : IsSignatureInvolution ρ₁ b₁ J) (e : V₁ ≃ₗ[ℝ] V₂)
    (he : ∀ g v, e (ρ₁ g v) = ρ₂ g (e v)) (hbe : ∀ v w, b₂ (e v) (e w) = b₁ v w) :
    equivariantSignature ρ₂ b₂ = equivariantSignature ρ₁ b₁ := by
  funext g
  rw [(hJ.congr e he hbe).equivariantSignature_apply, hJ.equivariantSignature_apply,
    ← LinearMap.trace_conj' _ e]
  congr 3
  ext v
  simp [he]

theorem equivariantSignature_congr [Finite G] (hb₁ : HSFormal.IsInvariantForm ρ₁ b₁) (e : V₁ ≃ₗ[ℝ] V₂)
    (he : ∀ g v, e (ρ₁ g v) = ρ₂ g (e v)) (hbe : ∀ v w, b₂ (e v) (e w) = b₁ v w) :
    equivariantSignature ρ₂ b₂ = equivariantSignature ρ₁ b₁ :=
  let ⟨_, hJ⟩ := hb₁.exists_isSignatureInvolution
  hJ.equivariantSignature_congr e he hbe

theorem equivariantSignature_neg [Finite G] (hb : HSFormal.IsInvariantForm ρ b) :
    equivariantSignature ρ (-b) = -equivariantSignature ρ b := by
  obtain ⟨J, hJ⟩ := hb.exists_isSignatureInvolution
  funext g
  rw [hJ.neg.equivariantSignature_apply, Pi.neg_apply, hJ.equivariantSignature_apply,
    LinearMap.comp_neg, map_neg, Complex.ofReal_neg]

theorem equivariantSignature_smul [Finite G] (hb : HSFormal.IsInvariantForm ρ b) {c : ℝ} (hc : 0 < c) :
    equivariantSignature ρ (c • b) = equivariantSignature ρ b := by
  obtain ⟨J, hJ⟩ := hb.exists_isSignatureInvolution
  funext g
  rw [(hJ.smul hc).equivariantSignature_apply, hJ.equivariantSignature_apply]

theorem equivariantSignature_orthSum [Finite G] (hb₁ : HSFormal.IsInvariantForm ρ₁ b₁)
    (hb₂ : HSFormal.IsInvariantForm ρ₂ b₂) :
    equivariantSignature (ρ₁.prod ρ₂) (HSFormal.orthSum b₁ b₂) =
      equivariantSignature ρ₁ b₁ + equivariantSignature ρ₂ b₂ := by
  obtain ⟨J₁, hJ₁⟩ := hb₁.exists_isSignatureInvolution
  obtain ⟨J₂, hJ₂⟩ := hb₂.exists_isSignatureInvolution
  funext g
  rw [(hJ₁.prodMap hJ₂).equivariantSignature_apply, Pi.add_apply, hJ₁.equivariantSignature_apply,
    hJ₂.equivariantSignature_apply, ← Complex.ofReal_add, ← LinearMap.trace_prodMap']
  rfl

theorem equivariantSignature_eq_zero_of_isotropic [Finite G] (hb : HSFormal.IsInvariantForm ρ b)
    {L : Submodule ℝ V} (hL : ∀ g, L ≤ L.comap (ρ g)) (hiso : ∀ v ∈ L, ∀ w ∈ L, b v w = 0)
    (hdim : 2 * finrank ℝ L = finrank ℝ V) : equivariantSignature ρ b = 0 := by
  obtain ⟨d⟩ := exists_signatureDecomposition ρ hb.isSymm hb.nondegenerate hb.map_map
  have hneg : Disjoint L d.neg := Submodule.disjoint_def.mpr fun v hvL hvN => by
    by_contra h
    simpa [hiso v hvL v hvL] using d.negDefOn v hvN h
  have hpos : Disjoint L d.pos := Submodule.disjoint_def.mpr fun v hvL hvP => by
    by_contra h
    simpa [hiso v hvL v hvL] using d.posDefOn v hvP h
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq L d.neg
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq L d.pos
  rw [hneg.eq_bot, finrank_bot] at h₁
  rw [hpos.eq_bot, finrank_bot] at h₂
  have := Submodule.finrank_le (L ⊔ d.neg)
  have := Submodule.finrank_le (L ⊔ d.pos)
  have := Submodule.finrank_add_eq_of_isCompl d.isCompl
  funext g
  rw [equivariantSignature_eq d]
  have hp := trace_subrepresentation_eq hL d.pos_le_comap d.neg_le_comap d.isCompl hneg
    (by omega) g
  have hn := trace_subrepresentation_eq hL d.neg_le_comap d.pos_le_comap d.isCompl.symm hpos
    (by omega) g
  simp only [SignatureDecomposition.character, SignatureDecomposition.posChar,
    SignatureDecomposition.negChar, ← hp, ← hn, sub_self, Complex.ofReal_zero, Pi.zero_apply]

theorem equivariantSignature_eq_zero_of_orthogonal_eq [Finite G] (hb : HSFormal.IsInvariantForm ρ b)
    {L : Submodule ℝ V} (hL : ∀ g, L ≤ L.comap (ρ g)) (hLL : b.orthogonal L = L) :
    equivariantSignature ρ b = 0 := by
  refine equivariantSignature_eq_zero_of_isotropic hb hL
    (fun v hv w hw => LinearMap.BilinForm.mem_orthogonal_iff.mp (by rw [hLL]; exact hw) v hv) ?_
  have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal hb.isSymm.isRefl L
  have htop : L ⊓ b.orthogonal ⊤ = ⊥ := by
    refine eq_bot_iff.mpr fun v hv => (Submodule.mem_bot ℝ).mpr (hb.nondegenerate.1 v fun w => ?_)
    rw [hb.isSymm.eq]
    exact (Submodule.mem_inf.mp hv).2 w Submodule.mem_top
  rw [htop, hLL, finrank_bot] at h
  omega

theorem equivariantSignature_eq_of_isotropic_orthSum_neg [Finite G]
    (hb₁ : HSFormal.IsInvariantForm ρ₁ b₁) (hb₂ : HSFormal.IsInvariantForm ρ₂ b₂) {L : Submodule ℝ (V₁ × V₂)}
    (hL : ∀ g, L ≤ L.comap (ρ₁.prod ρ₂ g))
    (hiso : ∀ v ∈ L, ∀ w ∈ L, HSFormal.orthSum b₁ (-b₂) v w = 0)
    (hdim : 2 * finrank ℝ L = finrank ℝ V₁ + finrank ℝ V₂) :
    equivariantSignature ρ₁ b₁ = equivariantSignature ρ₂ b₂ := by
  have h := equivariantSignature_eq_zero_of_isotropic (hb₁.orthSum hb₂.neg) hL hiso
    (by rw [Module.finrank_prod]; exact hdim)
  rw [equivariantSignature_orthSum hb₁ hb₂.neg, equivariantSignature_neg hb₂] at h
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h)

end Laws

section PosDef

variable {K V W : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] [AddCommGroup W] [Module K W]

theorem posDef_of_basis {ι : Type*} [Fintype ι] {B : BilinForm K V} (e : Basis ι K V)
    (ho : B.IsOrthoᵢ e) (hpos : ∀ i, 0 < B (e i) (e i)) (v : V) (hv : v ≠ 0) : 0 < B v v := by
  classical
  have hB : B v v = ∑ i, e.repr v i * e.repr v i * B (e i) (e i) := by
    have : B v v = B (∑ i, e.repr v i • e i) (∑ j, e.repr v j • e j) := by rw [e.sum_repr]
    rw [this]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [show B (e j) (e i) = 0 from ho hj])
      (by simp)]
    ring
  obtain ⟨i, hi⟩ : ∃ i, e.repr v i ≠ 0 := by
    by_contra! h
    exact hv (e.repr.injective (by ext i; simp [h]))
  rw [hB]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (mul_self_nonneg _) (hpos j).le)
    ⟨i, Finset.mem_univ _, mul_pos (mul_self_pos.mpr hi) (hpos i)⟩

theorem exists_basis_isOrthoᵢ_pos [FiniteDimensional K V] {B : BilinForm K V} (hB : B.IsSymm)
    (hpos : ∀ v, v ≠ 0 → 0 < B v v) :
    ∃ e : Basis (Fin (finrank K V)) K V, B.IsOrthoᵢ e ∧ ∀ i, 0 < B (e i) (e i) := by
  haveI : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨e, he⟩ :=
    LinearMap.BilinForm.exists_orthogonal_basis (LinearMap.BilinForm.isSymm_iff.mp hB)
  exact ⟨e, he, fun i => hpos _ (e.ne_zero i)⟩

theorem posDef_tmul [FiniteDimensional K V] [FiniteDimensional K W] {B₁ : BilinForm K V}
    {B₂ : BilinForm K W} (h₁ : B₁.IsSymm) (h₂ : B₂.IsSymm) (hp₁ : ∀ v, v ≠ 0 → 0 < B₁ v v)
    (hp₂ : ∀ w, w ≠ 0 → 0 < B₂ w w) (x : V ⊗[K] W) (hx : x ≠ 0) : 0 < B₁.tmul B₂ x x := by
  obtain ⟨e, he, hpe⟩ := exists_basis_isOrthoᵢ_pos h₁ hp₁
  obtain ⟨f, hf, hpf⟩ := exists_basis_isOrthoᵢ_pos h₂ hp₂
  refine posDef_of_basis (e.tensorProduct f) ?_ (fun ij => ?_) x hx
  · rintro ⟨i, j⟩ ⟨i', j'⟩ hne
    change B₁.tmul B₂ (e.tensorProduct f (i, j)) (e.tensorProduct f (i', j')) = 0
    simp only [Basis.tensorProduct_apply, LinearMap.BilinForm.tensorDistrib_tmul, smul_eq_mul]
    by_cases hi : i = i'
    · subst hi
      rw [show B₂ (f j) (f j') = 0 from hf fun h => hne (by rw [h]), zero_mul]
    · rw [show B₁ (e i) (e i') = 0 from he hi, mul_zero]
  · simp only [Basis.tensorProduct_apply', LinearMap.BilinForm.tensorDistrib_tmul, smul_eq_mul]
    exact mul_pos (hpf _) (hpe _)

end PosDef

section Tensor

variable {G V W : Type*} [Group G] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  {ρ : Representation ℝ G V} {σ : Representation ℝ G W} {b : BilinForm ℝ V}
  {c : BilinForm ℝ W} {J : V →ₗ[ℝ] V}

theorem tmul_compl₁₂_map (J : V →ₗ[ℝ] V) :
    (b.tmul c).compl₁₂ (TensorProduct.map J LinearMap.id) LinearMap.id =
      LinearMap.BilinForm.tmul (b.compl₁₂ J LinearMap.id) c :=
  TensorProduct.ext' fun _ _ => TensorProduct.ext' fun _ _ => by simp

theorem IsSignatureInvolution.map_id [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (hJ : IsSignatureInvolution ρ b J) (hb : b.IsSymm) (hc : c.IsSymm)
    (hcpos : ∀ w, w ≠ 0 → 0 < c w w) :
    IsSignatureInvolution (ρ.tprod σ) (b.tmul c) (TensorProduct.map J LinearMap.id) := by
  have hJJ : J ∘ₗ J = LinearMap.id := LinearMap.ext hJ.apply_apply
  have hJρ : ∀ g, J ∘ₗ ρ g = ρ g ∘ₗ J := fun g => LinearMap.ext (hJ.comm g)
  refine ⟨fun x => ?_, fun g x => ?_, fun x y => ?_, fun x hx => ?_⟩
  · rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, hJJ, LinearMap.id_comp,
      TensorProduct.map_id, LinearMap.id_apply]
  · rw [Representation.tprod_apply, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← TensorProduct.map_comp, ← TensorProduct.map_comp, hJρ, LinearMap.id_comp,
      LinearMap.comp_id]
  · have key : (b.tmul c).compl₁₂ (TensorProduct.map J LinearMap.id) LinearMap.id =
        (b.tmul c).compl₁₂ LinearMap.id (TensorProduct.map J LinearMap.id) :=
      TensorProduct.ext' fun v w => TensorProduct.ext' fun v' w' => by
        simp [hJ.selfAdjoint]
    exact LinearMap.congr_fun₂ key x y
  · have h : b.tmul c (TensorProduct.map J LinearMap.id x) x =
        LinearMap.BilinForm.tmul (b.compl₁₂ J LinearMap.id) c x x :=
      LinearMap.congr_fun₂ (tmul_compl₁₂_map J) x x
    rw [h]
    refine posDef_tmul ⟨fun v w => ?_⟩ hc hJ.posDef hcpos x hx
    simp only [LinearMap.compl₁₂_apply, LinearMap.id_apply]
    rw [hJ.selfAdjoint, hb.eq]

theorem equivariantSignature_tprod [Finite G] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (hb : HSFormal.IsInvariantForm ρ b) (hc : c.IsSymm) (hcpos : ∀ w, w ≠ 0 → 0 < c w w) (g : G) :
    equivariantSignature (ρ.tprod σ) (b.tmul c) g =
      equivariantSignature ρ b g * (LinearMap.trace ℝ W (σ g) : ℂ) := by
  obtain ⟨J, hJ⟩ := hb.exists_isSignatureInvolution
  rw [(hJ.map_id hb.isSymm hc hcpos).equivariantSignature_apply, hJ.equivariantSignature_apply,
    Representation.tprod_apply, ← TensorProduct.map_comp, LinearMap.comp_id,
    LinearMap.trace_tensorProduct', Complex.ofReal_mul]

theorem IsInvariantForm.tmul [Finite G] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (hb : HSFormal.IsInvariantForm ρ b) (hc : HSFormal.IsInvariantForm σ c) (hcpos : ∀ w, w ≠ 0 → 0 < c w w) :
    HSFormal.IsInvariantForm (ρ.tprod σ) (b.tmul c) where
  isSymm := LinearMap.BilinForm.isSymm_iff.mpr
    ((LinearMap.BilinForm.isSymm_iff.mp hb.isSymm).tmul
      (LinearMap.BilinForm.isSymm_iff.mp hc.isSymm))
  nondegenerate :=
    let ⟨_, hJ⟩ := hb.exists_isSignatureInvolution
    (hJ.map_id (σ := σ) hb.isSymm hc.isSymm hcpos).nondegenerate
  map_map g x y := by
    have key : (b.tmul c).compl₁₂ ((ρ.tprod σ) g) ((ρ.tprod σ) g) = b.tmul c :=
      TensorProduct.ext' fun v w => TensorProduct.ext' fun v' w' => by
        simp [hb.map_map, hc.map_map]
    exact LinearMap.congr_fun₂ key x y

end Tensor

section Permutation

open Representation

variable (k : Type*) {G : Type*} [Group G] (H : Type*) [MulAction G H] [Fintype H]

protected def permForm [CommRing k] : BilinForm k (MonoidAlgebra k H) :=
  ∑ x : H, (LinearMap.mul k k).compl₁₂ (Finsupp.lapply x ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
    (Finsupp.lapply x ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)

variable {k H}

@[simp]
theorem permForm_apply [CommRing k] (f f' : MonoidAlgebra k H) :
    HSFormal.permForm k H f f' = ∑ x, f.coeff x * f'.coeff x := by
  simp [HSFormal.permForm]

theorem permForm_isSymm [CommRing k] : (HSFormal.permForm k H).IsSymm :=
  ⟨fun f f' => by simp [mul_comm]⟩

theorem isInvariantForm_permForm [CommRing k] :
    HSFormal.IsInvariantForm (ofMulAction k G H) (HSFormal.permForm k H) where
  isSymm := permForm_isSymm
  nondegenerate := by
    classical
    refine ⟨fun f hf => ?_, fun f hf => ?_⟩
    · ext y
      simpa [Finsupp.single_apply] using hf (MonoidAlgebra.single y 1)
    · ext y
      simpa [Finsupp.single_apply] using hf (MonoidAlgebra.single y 1)
  map_map g f f' := by
    simp only [permForm_apply, coeff_ofMulAction]
    exact Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ fun x => rfl

theorem permForm_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (f : MonoidAlgebra K H) (hf : f ≠ 0) : 0 < HSFormal.permForm K H f f := by
  obtain ⟨x, hx⟩ : ∃ x, f.coeff x ≠ 0 := by
    by_contra! h
    exact hf (MonoidAlgebra.ext (Finsupp.ext h))
  rw [permForm_apply]
  exact Finset.sum_pos' (fun y _ => mul_self_nonneg _) ⟨x, Finset.mem_univ _, mul_self_pos.mpr hx⟩

theorem trace_ofMulAction [CommRing k] [DecidableEq H] (g : G) :
    LinearMap.trace k (MonoidAlgebra k H) (ofMulAction k G H g) =
      ∑ x : H, if g • x = x then 1 else 0 := by
  rw [LinearMap.trace_eq_matrix_trace k (MonoidAlgebra.basis H k)]
  simp [Matrix.trace, LinearMap.toMatrix_apply, MonoidAlgebra.basis, Finsupp.single_apply]

theorem smul_eq_self_iff_mem {K : Subgroup G} [K.Normal] (g : G) (x : G ⧸ K) :
    g • x = x ↔ g ∈ K := by
  induction x using QuotientGroup.induction_on with
  | H a =>
    rw [MulAction.Quotient.smul_mk, QuotientGroup.eq, smul_eq_mul, mul_inv_rev, mul_assoc,
      Subgroup.Normal.mem_comm_iff inferInstance, mul_inv_cancel_right, inv_mem_iff]

open Classical in

theorem trace_ofMulAction_quotient [CommRing k] (K : Subgroup G) [K.Normal] [Fintype (G ⧸ K)]
    (g : G) : LinearMap.trace k (MonoidAlgebra k (G ⧸ K)) (ofMulAction k G (G ⧸ K) g) =
      if g ∈ K then (K.index : k) else 0 := by
  rw [trace_ofMulAction]
  simp_rw [smul_eq_self_iff_mem]
  split_ifs
  · simp [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  · simp

end Permutation

section Annihilation

open Representation

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {ρ : Representation ℝ G V} {b : BilinForm ℝ V}

theorem map_nu_pow {A F : Type*} [AddCommGroup A] [CommRing F] (S : A →+ F)
    (T : AddMonoid.End A) (χ : F) (hT : ∀ x, S (T x) = χ * S x) (p s : ℕ) (x : A) :
    S ((((p : AddMonoid.End A) - T) ^ s) x) = ((p : F) - χ) ^ s * S x := by
  induction s with
  | zero => simp [Prod.zero_eq_mk]
  | succ s ih =>
    have hs : (((p : AddMonoid.End A) - T) ^ (s + 1)) x =
        ((p : AddMonoid.End A) - T) ((((p : AddMonoid.End A) - T) ^ s) x) := by
      rw [pow_succ']
      rfl
    have hsub : ∀ y, ((p : AddMonoid.End A) - T) y = p • y - T y := fun _ => rfl
    rw [hs, hsub, map_sub, map_nsmul, hT, ih, nsmul_eq_mul, pow_succ']
    ring

theorem prime_dvd_signature_of_annihilation [Fintype G] (hb : HSFormal.IsInvariantForm ρ b) {p k s : ℕ}
    (hp : p.Prime) (hG : Fintype.card G = p ^ (k + 1)) {K : Subgroup G} [K.Normal]
    [Fintype (G ⧸ K)] {g : G} (hg : g ∉ K)
    (h : ∀ x, ((p : ℂ) - (LinearMap.trace ℝ _ (ofMulAction ℝ G (G ⧸ K) x) : ℂ)) ^ s *
      equivariantSignature ρ b x = 0) :
    equivariantSignature ρ b g = 0 ∧ (p : ℤ) ∣ signature b := by
  have hg' := h g
  rw [trace_ofMulAction_quotient, if_neg hg, Complex.ofReal_zero, sub_zero] at hg'
  have h0 := character_vanishes_of_prime_power_annihilation p s hp _ hg'
  exact ⟨h0, prime_dvd_signature_of_equivariantSignature_eq_zero hb.isSymm hb.nondegenerate
    hb.map_map hp hG h0⟩

theorem prime_dvd_signature_of_nu_pow_eq_zero [Fintype G] (hb : HSFormal.IsInvariantForm ρ b)
    {p k s : ℕ} (hp : p.Prime) (hG : Fintype.card G = p ^ (k + 1)) {K : Subgroup G} [K.Normal]
    [Fintype (G ⧸ K)] {g : G} (hg : g ∉ K) {A : Type*} [AddCommGroup A] (S : A →+ G → ℂ)
    (T : AddMonoid.End A)
    (hT : ∀ y, S (T y) =
      (fun x => (LinearMap.trace ℝ _ (ofMulAction ℝ G (G ⧸ K) x) : ℂ)) * S y)
    {x : A} (hx : (((p : AddMonoid.End A) - T) ^ s) x = 0)
    (hSx : S x = equivariantSignature ρ b) : (p : ℤ) ∣ signature b := by
  have h := map_nu_pow S T _ hT p s x
  rw [hx, map_zero, hSx] at h
  refine (prime_dvd_signature_of_annihilation (s := s) hb hp hG hg fun y => ?_).2
  simpa using (congr_fun h y).symm

end Annihilation

section TraceCorrespondence

open MonoidAlgebra

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V}

private def trOne : MonoidAlgebra k G →ₗ[k] k :=
  Finsupp.lapply 1 ∘ₗ (coeffLinearEquiv k).toLinearMap

private def forgetForm (l : V →ₗ[k] V →ₗ[k] MonoidAlgebra k G) : BilinForm k V :=
  l.compr₂ trOne

@[simp]
theorem forgetForm_apply (l : V →ₗ[k] V →ₗ[k] MonoidAlgebra k G) (v w : V) :
    forgetForm l v w = (l v w).coeff 1 :=
  rfl

theorem forgetForm_invariant {l : V →ₗ[k] V →ₗ[k] MonoidAlgebra k G}
    (hl₁ : ∀ h v w, l (ρ h v) w = MonoidAlgebra.single h 1 * l v w)
    (hl₂ : ∀ h v w, l v (ρ h w) = l v w * MonoidAlgebra.single h⁻¹ 1) (g : G) (v w : V) :
    forgetForm l (ρ g v) (ρ g w) = forgetForm l v w := by
  rw [forgetForm_apply, forgetForm_apply, hl₁, hl₂]
  simp [coeff_single_mul_apply, coeff_mul_single_apply]

variable {ι : Type*}

protected def regMatrix (A : Matrix ι ι (MonoidAlgebra k G)) : Matrix (G × ι) (G × ι) k :=
  fun p q => (A p.2 q.2).coeff (p.1⁻¹ * q.1)

protected def groupAdjoint (A : Matrix ι ι (MonoidAlgebra k G)) : Matrix ι ι (MonoidAlgebra k G) :=
  fun i j => MonoidAlgebra.ofCoeff (Finsupp.equivMapDomain (Equiv.inv G) (A j i).coeff)

theorem regMatrix_transpose (A : Matrix ι ι (MonoidAlgebra k G)) :
    (HSFormal.regMatrix A).transpose = HSFormal.regMatrix (HSFormal.groupAdjoint A) := by
  ext ⟨g, i⟩ ⟨h, j⟩
  simp [HSFormal.regMatrix, HSFormal.groupAdjoint, Finsupp.equivMapDomain_apply]

variable [Fintype G] (ρ) (b : BilinForm k V)

private def hermForm : V →ₗ[k] V →ₗ[k] MonoidAlgebra k G :=
  ∑ g : G, (b.compl₂ (ρ g)).compr₂ (MonoidAlgebra.lsingle g)

theorem hermForm_apply (v w : V) :
    hermForm ρ b v w = ∑ g, MonoidAlgebra.single g (b v (ρ g w)) := by
  simp [hermForm]

@[simp]
theorem hermForm_apply_apply (v w : V) (x : G) : (hermForm ρ b v w).coeff x = b v (ρ x w) := by
  classical
  rw [hermForm_apply, coeff_sum, Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

theorem trOne_hermForm (v w : V) : trOne (hermForm ρ b v w) = b v w := by
  change (hermForm ρ b v w).coeff 1 = b v w
  simp

theorem forgetForm_hermForm : forgetForm (hermForm ρ b) = b := by
  ext v w
  simp

variable {ρ b}

theorem hermForm_left (hinv : ∀ g v w, b (ρ g v) (ρ g w) = b v w) (h : G) (v w : V) :
    hermForm ρ b (ρ h v) w = MonoidAlgebra.single h 1 * hermForm ρ b v w := by
  ext x
  rw [coeff_single_mul_apply, hermForm_apply_apply, hermForm_apply_apply, one_mul,
    ← hinv h⁻¹, ρ.inv_self_apply, ← Module.End.mul_apply, ← map_mul]

theorem hermForm_right (h : G) (v w : V) :
    hermForm ρ b v (ρ h w) = hermForm ρ b v w * MonoidAlgebra.single h⁻¹ 1 := by
  ext x
  rw [coeff_mul_single_apply, hermForm_apply_apply, hermForm_apply_apply, mul_one, inv_inv,
    map_mul, Module.End.mul_apply]

theorem hermForm_swap (hb : b.IsSymm) (hinv : ∀ g v w, b (ρ g v) (ρ g w) = b v w)
    (v w : V) (x : G) : (hermForm ρ b w v).coeff x = (hermForm ρ b v w).coeff x⁻¹ := by
  rw [hermForm_apply_apply, hermForm_apply_apply, hb.eq, ← hinv x⁻¹, ρ.inv_self_apply]

theorem hermForm_eq_zero_iff (v : V) : (∀ w, hermForm ρ b v w = 0) ↔ ∀ w, b v w = 0 := by
  refine ⟨fun h w => ?_, fun h w => ?_⟩
  · simpa using congr_arg (·.coeff 1) (h w)
  · ext x
    simp [h]

theorem hermForm_forgetForm {l : V →ₗ[k] V →ₗ[k] MonoidAlgebra k G}
    (hl : ∀ h v w, l v (ρ h w) = l v w * MonoidAlgebra.single h⁻¹ 1) :
    hermForm ρ (forgetForm l) = l := by
  ext v w x
  rw [hermForm_apply_apply, forgetForm_apply, hl, coeff_mul_single_apply, inv_inv, one_mul, mul_one]

theorem regMatrix_mul [Fintype ι] (A B : Matrix ι ι (MonoidAlgebra k G)) :
    HSFormal.regMatrix (A * B) = HSFormal.regMatrix A * HSFormal.regMatrix B := by
  ext ⟨g, i⟩ ⟨h, j⟩
  simp only [HSFormal.regMatrix, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [coeff_sum, Finsupp.finsetSum_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [coeff_mul_apply_left, Finsupp.sum_fintype _ _ (by simp)]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun x => by simp [mul_assoc]

theorem toMatrix_eq_regMatrix [DecidableEq G] [Fintype ι] [DecidableEq ι] (hinv : ∀ g v w, b (ρ g v) (ρ g w) = b v w) (e : ι → V)
    (f : Basis (G × ι) k V) (hf : ∀ g i, f (g, i) = ρ g (e i)) :
    LinearMap.BilinForm.toMatrix f b =
      HSFormal.regMatrix (Matrix.of fun i j => hermForm ρ b (e i) (e j)) := by
  ext ⟨g, i⟩ ⟨h, j⟩
  rw [LinearMap.BilinForm.toMatrix_apply, hf, hf, HSFormal.regMatrix, Matrix.of_apply,
    hermForm_apply_apply, ← hinv g⁻¹, ρ.inv_self_apply, ← Module.End.mul_apply, ← map_mul]

end TraceCorrespondence

section RationalTrace

variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℚ V]
  [FiniteDimensional ℚ V] {ρ : Representation ℚ G V} {b : BilinForm ℚ V}

theorem ratEquivariantSignature_one_eq_forgetForm (hb : b.IsSymm) (hnd : b.Nondegenerate)
    (hinv : ∀ g v w, b (ρ g v) (ρ g w) = b v w) :
    HSFormal.ratEquivariantSignature ρ b 1 = HSFormal.ratSignature (forgetForm (hermForm ρ b)) := by
  rw [forgetForm_hermForm, ratEquivariantSignature_one hb hnd hinv]

omit [FiniteDimensional ℚ V] in

theorem ratSignature_smul {c : ℚ} (hc : 0 < c) (b : BilinForm ℚ V) :
    HSFormal.ratSignature (c • b) = HSFormal.ratSignature b := by
  have h : BilinForm.baseChange ℝ (c • b) = (c : ℝ) • BilinForm.baseChange ℝ b := by
    ext x y
    simp [Algebra.smul_def]
  rw [HSFormal.ratSignature, HSFormal.ratSignature, h, signature_smul (by exact_mod_cast hc)]

end RationalTrace

section RationalLaws

open Representation

variable {G : Type*} [Group G]

open Classical in

theorem equivariantSignature_tprod_perm [Finite G] {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {ρ : Representation ℝ G V} {b : BilinForm ℝ V}
    (hb : HSFormal.IsInvariantForm ρ b) (K : Subgroup G) [K.Normal] [Fintype (G ⧸ K)] (g : G) :
    equivariantSignature (ρ.tprod (ofMulAction ℝ G (G ⧸ K))) (b.tmul (HSFormal.permForm ℝ (G ⧸ K))) g =
      equivariantSignature ρ b g * if g ∈ K then (K.index : ℂ) else 0 := by
  rw [equivariantSignature_tprod hb permForm_isSymm permForm_pos,
    trace_ofMulAction_quotient]
  split_ifs <;> simp

theorem bilin_baseChange_ext {M : Type*} [AddCommGroup M] [Module ℚ M]
    {B B' : BilinForm ℝ (ℝ ⊗[ℚ] M)}
    (h : ∀ v w, B (1 ⊗ₜ v) (1 ⊗ₜ w) = B' (1 ⊗ₜ v) (1 ⊗ₜ w)) : B = B' := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp [Prod.zero_eq_mk]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul a v =>
    induction y using TensorProduct.induction_on with
    | zero => simp [Prod.zero_eq_mk]
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul a' w =>
      rw [← mul_one a, ← smul_eq_mul, ← smul_tmul', ← mul_one a', ← smul_eq_mul, ← smul_tmul']
      simp only [map_smul, LinearMap.smul_apply, h]

theorem linearMap_baseChange_tmul_ext {M N P : Type*} [AddCommGroup M] [Module ℚ M]
    [AddCommGroup N] [Module ℚ N] [AddCommGroup P] [Module ℝ P]
    {f f' : (ℝ ⊗[ℚ] M) ⊗[ℝ] (ℝ ⊗[ℚ] N) →ₗ[ℝ] P}
    (h : ∀ m n, f ((1 ⊗ₜ m) ⊗ₜ (1 ⊗ₜ n)) = f' ((1 ⊗ₜ m) ⊗ₜ (1 ⊗ₜ n))) : f = f' := by
  refine TensorProduct.ext' fun x y => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp [Prod.zero_eq_mk]
  | add x x' hx hx' => simp only [add_tmul, map_add, hx, hx']
  | tmul a m =>
    induction y using TensorProduct.induction_on with
    | zero => simp [Prod.zero_eq_mk]
    | add y y' hy hy' => simp only [tmul_add, map_add, hy, hy']
    | tmul a' n =>
      have e₁ : (a ⊗ₜ[ℚ] m : ℝ ⊗[ℚ] M) = a • (1 ⊗ₜ m) := by rw [smul_tmul', smul_eq_mul, mul_one]
      have e₂ : (a' ⊗ₜ[ℚ] n : ℝ ⊗[ℚ] N) = a' • (1 ⊗ₜ n) := by
        rw [smul_tmul', smul_eq_mul, mul_one]
      rw [e₁, e₂, smul_tmul_smul, map_smul, map_smul, h]

theorem bilin_baseChange_tmul_ext {M N : Type*} [AddCommGroup M] [Module ℚ M]
    [AddCommGroup N] [Module ℚ N] {B B' : BilinForm ℝ ((ℝ ⊗[ℚ] M) ⊗[ℝ] (ℝ ⊗[ℚ] N))}
    (h : ∀ m n m' n', B ((1 ⊗ₜ m) ⊗ₜ (1 ⊗ₜ n)) ((1 ⊗ₜ m') ⊗ₜ (1 ⊗ₜ n')) =
      B' ((1 ⊗ₜ m) ⊗ₜ (1 ⊗ₜ n)) ((1 ⊗ₜ m') ⊗ₜ (1 ⊗ₜ n'))) : B = B' :=
  linearMap_baseChange_tmul_ext fun m n => linearMap_baseChange_tmul_ext fun m' n' => h m n m' n'

variable {V V₁ V₂ W : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup V₁] [Module ℚ V₁] [FiniteDimensional ℚ V₁]
  [AddCommGroup V₂] [Module ℚ V₂] [FiniteDimensional ℚ V₂]
  [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
  {ρ : Representation ℚ G V} {ρ₁ : Representation ℚ G V₁} {ρ₂ : Representation ℚ G V₂}
  {σ : Representation ℚ G W} {b : BilinForm ℚ V} {b₁ : BilinForm ℚ V₁} {b₂ : BilinForm ℚ V₂}
  {c : BilinForm ℚ W}

theorem IsInvariantForm.baseChange (hb : HSFormal.IsInvariantForm ρ b) :
    HSFormal.IsInvariantForm (realRep ρ) (BilinForm.baseChange ℝ b) :=
  ⟨isSymm_baseChange_real hb.isSymm, nondegenerate_baseChange_real hb.nondegenerate,
    baseChange_invariant hb.map_map⟩

omit [FiniteDimensional ℚ W] in
theorem baseChange_neg (c : BilinForm ℚ W) :
    BilinForm.baseChange ℝ (-c) = -BilinForm.baseChange ℝ c :=
  bilin_baseChange_ext fun v w => by simp

theorem posDef_baseChange (hc : c.IsSymm) (hpos : ∀ w, w ≠ 0 → 0 < c w w) (x : ℝ ⊗[ℚ] W)
    (hx : x ≠ 0) : 0 < BilinForm.baseChange ℝ c x x := by
  obtain ⟨e, he, hpe⟩ := exists_basis_isOrthoᵢ_pos hc hpos
  refine posDef_of_basis (Algebra.TensorProduct.basis ℝ e) (fun i j hij => ?_) (fun i => ?_) x hx
  · change BilinForm.baseChange ℝ c (Algebra.TensorProduct.basis ℝ e i)
      (Algebra.TensorProduct.basis ℝ e j) = 0
    simp [Algebra.TensorProduct.basis_apply, show c (e i) (e j) = 0 from he hij]
  · simpa [Algebra.TensorProduct.basis_apply] using hpe i

theorem ratEquivariantSignature_neg [Finite G] (hb : HSFormal.IsInvariantForm ρ b) :
    HSFormal.ratEquivariantSignature ρ (-b) = -HSFormal.ratEquivariantSignature ρ b := by
  rw [HSFormal.ratEquivariantSignature, baseChange_neg, equivariantSignature_neg hb.baseChange]
  rfl

theorem ratEquivariantSignature_orthSum [Finite G] (hb₁ : HSFormal.IsInvariantForm ρ₁ b₁)
    (hb₂ : HSFormal.IsInvariantForm ρ₂ b₂) :
    HSFormal.ratEquivariantSignature (ρ₁.prod ρ₂) (HSFormal.orthSum b₁ b₂) =
      HSFormal.ratEquivariantSignature ρ₁ b₁ + HSFormal.ratEquivariantSignature ρ₂ b₂ := by
  rw [HSFormal.ratEquivariantSignature, HSFormal.ratEquivariantSignature, HSFormal.ratEquivariantSignature,
    ← equivariantSignature_orthSum hb₁.baseChange hb₂.baseChange]
  refine (equivariantSignature_congr (hb₁.orthSum hb₂).baseChange
    (prodRight ℚ ℝ ℝ V₁ V₂) (fun g x => ?_) fun x y => ?_).symm
  · induction x using TensorProduct.induction_on with
  | zero => simp [Prod.zero_eq_mk]
    | add x x' hx hx' => simp only [map_add, hx, hx']
    | tmul a v => simp
  · have h : (HSFormal.orthSum (BilinForm.baseChange ℝ b₁) (BilinForm.baseChange ℝ b₂)).compl₁₂
        (prodRight ℚ ℝ ℝ V₁ V₂).toLinearMap (prodRight ℚ ℝ ℝ V₁ V₂).toLinearMap =
        BilinForm.baseChange ℝ (HSFormal.orthSum b₁ b₂) :=
      bilin_baseChange_ext fun v w => by simp [add_smul]
    exact LinearMap.congr_fun₂ h x y

theorem ratEquivariantSignature_eq_zero_of_isotropic [Finite G] (hb : HSFormal.IsInvariantForm ρ b)
    {L : Submodule ℚ V} (hL : ∀ g, L ≤ L.comap (ρ g)) (hiso : ∀ v ∈ L, ∀ w ∈ L, b v w = 0)
    (hdim : 2 * finrank ℚ L = finrank ℚ V) : HSFormal.ratEquivariantSignature ρ b = 0 := by
  let ι := L.subtype.baseChange ℝ
  have hι : Function.Injective ι := by
    have := Module.Flat.lTensor_preserves_injective_linearMap (M := ℝ) L.subtype
      L.injective_subtype
    rwa [← LinearMap.baseChange_eq_ltensor] at this
  have hinv : ∀ g, LinearMap.range ι ≤ (LinearMap.range ι).comap (realRep ρ g) := by
    rintro g _ ⟨x, rfl⟩
    refine ⟨((ρ g).restrict (hL g)).baseChange ℝ x, ?_⟩
    induction x using TensorProduct.induction_on with
    | zero => simp [Prod.zero_eq_mk]
    | add x x' hx hx' => simp only [map_add, hx, hx']
    | tmul a v => simp [ι]
  have hzero : (BilinForm.baseChange ℝ b).compl₁₂ ι ι = 0 :=
    bilin_baseChange_ext fun v w => by simp [ι, hiso _ v.2 _ w.2]
  refine equivariantSignature_eq_zero_of_isotropic hb.baseChange hinv ?_ ?_
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact LinearMap.congr_fun₂ hzero x y
  · rw [LinearMap.finrank_range_of_inj hι, Module.finrank_baseChange, Module.finrank_baseChange,
      hdim]

theorem ratEquivariantSignature_eq_of_isotropic_orthSum_neg [Finite G]
    (hb₁ : HSFormal.IsInvariantForm ρ₁ b₁) (hb₂ : HSFormal.IsInvariantForm ρ₂ b₂) {L : Submodule ℚ (V₁ × V₂)}
    (hL : ∀ g, L ≤ L.comap (ρ₁.prod ρ₂ g))
    (hiso : ∀ v ∈ L, ∀ w ∈ L, HSFormal.orthSum b₁ (-b₂) v w = 0)
    (hdim : 2 * finrank ℚ L = finrank ℚ V₁ + finrank ℚ V₂) :
    HSFormal.ratEquivariantSignature ρ₁ b₁ = HSFormal.ratEquivariantSignature ρ₂ b₂ := by
  have h := ratEquivariantSignature_eq_zero_of_isotropic (hb₁.orthSum hb₂.neg) hL hiso
    (by rw [Module.finrank_prod]; exact hdim)
  rw [ratEquivariantSignature_orthSum hb₁ hb₂.neg, ratEquivariantSignature_neg hb₂] at h
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h)

theorem ratEquivariantSignature_tprod [Finite G] (hb : HSFormal.IsInvariantForm ρ b) (hc : c.IsSymm)
    (hcpos : ∀ w, w ≠ 0 → 0 < c w w) (g : G) :
    HSFormal.ratEquivariantSignature (ρ.tprod σ) (b.tmul c) g =
      HSFormal.ratEquivariantSignature ρ b g * (LinearMap.trace ℚ W (σ g) : ℂ) := by
  obtain ⟨J, hJ⟩ := hb.baseChange.exists_isSignatureInvolution
  have hcℝ := isSymm_baseChange_real hc
  have hJ' := hJ.map_id (σ := realRep σ) hb.baseChange.isSymm hcℝ (posDef_baseChange hc hcpos)
  set e := (TensorProduct.AlgebraTensorModule.distribBaseChange ℚ ℝ V W).symm
  have he : ∀ a a' v w, e ((a ⊗ₜ v) ⊗ₜ (a' ⊗ₜ w)) = (a' * a) ⊗ₜ (v ⊗ₜ w) := fun a a' v w => by
    simp [e, TensorProduct.AlgebraTensorModule.distribBaseChange, smul_tmul', smul_eq_mul]
  rw [HSFormal.ratEquivariantSignature, hJ'.equivariantSignature_congr e (fun g x => ?_) fun x y => ?_,
    equivariantSignature_tprod hb.baseChange hcℝ (posDef_baseChange hc hcpos), realRep_apply,
    LinearMap.trace_baseChange, HSFormal.ratEquivariantSignature]
  · rfl
  · have h : e.toLinearMap ∘ₗ ((realRep ρ).tprod (realRep σ)) g =
        realRep (ρ.tprod σ) g ∘ₗ e.toLinearMap :=
      linearMap_baseChange_tmul_ext fun v w => by simp [he]
    exact LinearMap.congr_fun h x
  · have h : (BilinForm.baseChange ℝ (b.tmul c)).compl₁₂ e.toLinearMap e.toLinearMap =
        (BilinForm.baseChange ℝ b).tmul (BilinForm.baseChange ℝ c) :=
      bilin_baseChange_tmul_ext fun v w v' w' => by simp [he, mul_comm]
    exact LinearMap.congr_fun₂ h x y

open Classical in

theorem ratEquivariantSignature_tprod_perm [Finite G] (hb : HSFormal.IsInvariantForm ρ b) (K : Subgroup G)
    [K.Normal] [Fintype (G ⧸ K)] (g : G) :
    HSFormal.ratEquivariantSignature (ρ.tprod (ofMulAction ℚ G (G ⧸ K))) (b.tmul (HSFormal.permForm ℚ (G ⧸ K))) g =
      HSFormal.ratEquivariantSignature ρ b g * if g ∈ K then (K.index : ℂ) else 0 := by
  rw [ratEquivariantSignature_tprod hb permForm_isSymm permForm_pos,
    trace_ofMulAction_quotient]
  split_ifs <;> simp

theorem prime_dvd_ratSignature_of_annihilation [Fintype G] (hb : HSFormal.IsInvariantForm ρ b)
    {p k s : ℕ} (hp : p.Prime) (hG : Fintype.card G = p ^ (k + 1)) {K : Subgroup G} [K.Normal]
    [Fintype (G ⧸ K)] {g : G} (hg : g ∉ K)
    (h : ∀ x, ((p : ℂ) - (LinearMap.trace ℚ _ (ofMulAction ℚ G (G ⧸ K) x) : ℂ)) ^ s *
      HSFormal.ratEquivariantSignature ρ b x = 0) :
    HSFormal.ratEquivariantSignature ρ b g = 0 ∧ (p : ℤ) ∣ HSFormal.ratSignature b := by
  have hg' := h g
  rw [trace_ofMulAction_quotient, if_neg hg, Rat.cast_zero, sub_zero] at hg'
  have h0 := character_vanishes_of_prime_power_annihilation p s hp _ hg'
  exact ⟨h0, prime_dvd_ratSignature hb.isSymm hb.nondegenerate hb.map_map hp hG h0⟩

end RationalLaws

end HSFormal
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Cubical.Carrier
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.Cubical

open Matrix

namespace BasedComplex

variable {C D Y : Cubical.BasedComplex}

section Fill

variable {car : C.X → D.X → Prop} (S : ∀ σ, BasedComplex.SubContraction D (car σ))
  (fixed : C.X → Prop) [DecidablePred fixed] (pre R : Matrix D.X C.X ℚ) (c : ℚ)

private def fillCol (σ : C.X) : D.X → ℚ :=
  if fixed σ then fun ρ ↦ pre ρ σ else
    (S σ).s *ᵥ fun κ ↦ R κ σ + c * ∑ τ, if h : C.d τ σ = 0 then 0 else fillCol τ κ * C.d τ σ
termination_by C.deg σ
decreasing_by have := C.d_deg τ σ h; omega

private def fillMat : Matrix D.X C.X ℚ := Matrix.of fun ρ σ ↦ fillCol S fixed pre R c σ ρ

private def fillRes (σ : C.X) : D.X → ℚ := fun κ ↦ (R + c • (fillMat S fixed pre R c * C.d)) κ σ

theorem fillMat_apply (ρ : D.X) (σ : C.X) :
    fillMat S fixed pre R c ρ σ =
      if fixed σ then pre ρ σ else ((S σ).s *ᵥ fillRes S fixed pre R c σ) ρ := by
  simp only [fillMat, of_apply]
  rw [fillCol]
  split_ifs with hf
  · rfl
  · congr 2
    ext κ
    simp only [fillRes, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_apply, fillMat, of_apply]
    congr 2
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    split_ifs with h <;> simp [h]

variable {S fixed pre R c}

theorem fillMat_supp (hpre : ∀ ρ σ, fixed σ → pre ρ σ ≠ 0 → car σ ρ) {ρ : D.X} {σ : C.X}
    (h : fillMat S fixed pre R c ρ σ ≠ 0) : car σ ρ := by
  rw [fillMat_apply] at h
  split_ifs at h with hf
  · exact hpre ρ σ hf h
  · exact (S σ).mulVec_supp h

theorem fillMat_hasDeg {k : ℤ} (hpre : ∀ ρ σ, fixed σ → pre ρ σ ≠ 0 → (D.deg ρ : ℤ) = C.deg σ + k)
    (hR : ∀ ρ σ, ¬fixed σ → R ρ σ ≠ 0 → (D.deg ρ : ℤ) = C.deg σ + k - 1) :
    BasedComplex.HasDeg C D k (fillMat S fixed pre R c) := by
  suffices ∀ n σ, C.deg σ = n → ∀ ρ, fillMat S fixed pre R c ρ σ ≠ 0 →
      (D.deg ρ : ℤ) = C.deg σ + k from fun ρ σ ↦ this _ σ rfl ρ
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro σ rfl ρ h
    rw [fillMat_apply] at h
    split_ifs at h with hf
    · exact hpre ρ σ hf h
    obtain ⟨κ, h₁, h₂⟩ := exists_mulVec_ne_zero h
    have e₁ := (S σ).deg1 ρ κ h₁
    have e₂ : (D.deg κ : ℤ) = C.deg σ + k - 1 := by
      simp only [fillRes, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h₂
      by_cases hR0 : R κ σ = 0
      · rw [hR0, zero_add] at h₂
        obtain ⟨τ, h₃, h₄⟩ := exists_mul_apply_ne_zero (right_ne_zero_of_mul h₂)
        have := C.d_deg τ σ h₄
        rw [ih (C.deg τ) (by omega) τ rfl κ h₃, this]; push_cast; ring
      · exact hR κ σ hf hR0
    rw [e₁, e₂]; ring

theorem d_mul_fillMat (hnest : ∀ τ σ, C.d τ σ ≠ 0 → ∀ ρ, car τ ρ → car σ ρ)
    (hfix : ∀ τ σ, C.d τ σ ≠ 0 → fixed σ → fixed τ)
    (hpre_supp : ∀ ρ σ, fixed σ → pre ρ σ ≠ 0 → car σ ρ)
    (hpre : ∀ ρ σ, fixed σ → (D.d * pre) ρ σ = R ρ σ + c * (pre * C.d) ρ σ)
    (hR_supp : ∀ ρ σ, ¬fixed σ → R ρ σ ≠ 0 → car σ ρ) (hR : D.d * R + c • (R * C.d) = 0)
    (haug : ∀ σ, ¬fixed σ → ∑ ρ, D.aug ρ * fillRes S fixed pre R c σ ρ = 0) :
    D.d * fillMat S fixed pre R c = R + c • (fillMat S fixed pre R c * C.d) := by
  set u := fillMat S fixed pre R c with hu
  suffices ∀ n σ, C.deg σ = n → ∀ ρ, (D.d * u) ρ σ = (R + c • (u * C.d)) ρ σ by
    ext ρ σ; exact this _ σ rfl ρ
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro σ rfl ρ
    have face : ∀ τ, C.d τ σ ≠ 0 → ∀ ρ, (D.d * u) ρ τ = (R + c • (u * C.d)) ρ τ :=
      fun τ h ↦ ih _ (by have := C.d_deg τ σ h; omega) τ rfl
    by_cases hf : fixed σ
    · have hcol : ∀ κ, u κ σ = pre κ σ := fun κ ↦ by rw [hu, fillMat_apply, if_pos hf]
      have hud : ∀ κ, (u * C.d) κ σ = (pre * C.d) κ σ := fun κ ↦ by
        simp only [mul_apply]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        by_cases h : C.d τ σ = 0
        · simp [h]
        · rw [hu, fillMat_apply, if_pos (hfix τ σ h hf)]
      rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hud, ← hpre ρ σ hf]
      simp only [mul_apply, hcol]
    · have hcol : (fun κ ↦ u κ σ) = (S σ).s *ᵥ fillRes S fixed pre R c σ := by
        ext κ; rw [hu, fillMat_apply, if_neg hf]
      have hsupp : ∀ κ, fillRes S fixed pre R c σ κ ≠ 0 → car σ κ := fun κ h ↦ by
        simp only [fillRes, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h
        by_cases hR0 : R κ σ = 0
        · rw [hR0, zero_add] at h
          obtain ⟨τ, h₃, h₄⟩ := exists_mul_apply_ne_zero (right_ne_zero_of_mul h)
          exact hnest τ σ h₄ κ (fillMat_supp hpre_supp h₃)
        · exact hR_supp κ σ hf hR0
      have hcyc : D.d *ᵥ fillRes S fixed pre R c σ = 0 := by
        ext ρ'
        have h₁ : ((D.d * u) * C.d) ρ' σ = ((R + c • (u * C.d)) * C.d) ρ' σ := by
          simp only [mul_apply (M := D.d * u), mul_apply (M := R + c • (u * C.d))]
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          by_cases h : C.d τ σ = 0
          · simp [h]
          · rw [face τ h ρ']
        have h₂ : (R + c • (u * C.d)) * C.d = R * C.d := by
          rw [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, C.d_d, Matrix.mul_zero,
            smul_zero, add_zero]
        have h₃ := congr_fun (congr_fun hR ρ') σ
        change (D.d * (R + c • (u * C.d))) ρ' σ = 0
        rw [Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.add_apply, Matrix.smul_apply, h₁, h₂]
        simpa using h₃
      change (D.d *ᵥ fun κ ↦ u κ σ) ρ = _
      rw [hcol, (S σ).fill hsupp hcyc (haug σ hf)]
      rfl

theorem fillMat_eq_zero {Z : C.X → Prop} (hZ : ∀ τ σ, C.d τ σ ≠ 0 → Z σ → Z τ)
    (hZf : ∀ σ, Z σ → ¬fixed σ) (hZR : ∀ ρ σ, Z σ → R ρ σ = 0) :
    ∀ σ, Z σ → ∀ ρ, fillMat S fixed pre R c ρ σ = 0 := by
  suffices ∀ n σ, C.deg σ = n → Z σ → ∀ ρ, fillMat S fixed pre R c ρ σ = 0 from
    fun σ ↦ this _ σ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro σ rfl hσ ρ
    have hres : fillRes S fixed pre R c σ = 0 := by
      ext κ
      simp only [fillRes, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hZR κ σ hσ, zero_add, mul_apply,
        Pi.zero_apply]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun τ _ ↦ ?_)
      by_cases h : C.d τ σ = 0
      · simp [h]
      · rw [ih _ (by have := C.d_deg τ σ h; omega) τ rfl (hZ τ σ h hσ), zero_mul]
    rw [fillMat_apply, if_neg (hZf σ hσ), hres, mulVec_zero, Pi.zero_apply]

end Fill

section Builders

variable {car : C.X → D.X → Prop} (S : ∀ σ, BasedComplex.SubContraction D (car σ))

protected def carrierHtpy (F G : BasedComplex.Hom C D) (hnest : ∀ τ σ, C.d τ σ ≠ 0 → ∀ ρ, car τ ρ → car σ ρ)
    (hF : ∀ ρ σ, F.f ρ σ ≠ 0 → car σ ρ) (hG : ∀ ρ σ, G.f ρ σ ≠ 0 → car σ ρ)
    (haug : ∀ σ, C.deg σ = 0 → ∑ ρ, D.aug ρ * F.f ρ σ = ∑ ρ, D.aug ρ * G.f ρ σ) :
    BasedComplex.Htpy F G :=
  have hdeg : BasedComplex.HasDeg C D 1 (fillMat S (fun _ ↦ False) 0 (F.f - G.f) (-1)) :=
    fillMat_hasDeg (fun _ _ h ↦ h.elim) fun ρ σ _ h ↦ by
      simpa using (F.deg0.sub G.deg0) ρ σ h
  { h := fillMat S (fun _ ↦ False) 0 (F.f - G.f) (-1)
    deg1 := hdeg
    eq := by
      have := d_mul_fillMat (S := S) (fixed := fun _ ↦ False) (pre := 0) (R := F.f - G.f)
        (c := -1) hnest (fun _ _ _ h ↦ h) (fun _ _ h ↦ h.elim) (fun _ _ h ↦ h.elim)
        (fun ρ σ _ h ↦ by
          rw [Matrix.sub_apply] at h
          by_cases hF0 : F.f ρ σ = 0
          · exact hG ρ σ (by simpa [hF0] using h)
          · exact hF ρ σ hF0)
        (by rw [Matrix.sub_mul, Matrix.mul_sub, F.comm, G.comm]; simp)
        (fun σ _ ↦ by
          rcases Nat.eq_zero_or_pos (C.deg σ) with h0 | hpos
          · have : ∀ κ, (fillMat S (fun _ ↦ False) 0 (F.f - G.f) (-1) * C.d) κ σ = 0 :=
              fun κ ↦ Finset.sum_eq_zero fun τ _ ↦ by
                by_cases h : C.d τ σ = 0
                · simp [h]
                · have := C.d_deg τ σ h; omega
            simp only [fillRes, Matrix.add_apply, Matrix.smul_apply, this, smul_zero, add_zero, Matrix.sub_apply,
              mul_sub, Finset.sum_sub_distrib, haug σ h0, sub_self]
          · refine sum_aug_mul_eq_zero fun ρ h ↦ ?_
            simp only [fillRes, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h
            by_cases hR0 : (F.f - G.f) ρ σ = 0
            · rw [hR0, zero_add] at h
              obtain ⟨τ, h₃, h₄⟩ := exists_mul_apply_ne_zero (right_ne_zero_of_mul h)
              have := hdeg ρ τ h₃
              omega
            · have := (F.deg0.sub G.deg0) ρ σ hR0
              omega)
      rw [this]; simp only [neg_smul, one_smul]; abel }

theorem carrierHtpy_h (F G : BasedComplex.Hom C D) (hnest) (hF) (hG) (haug) :
    (BasedComplex.carrierHtpy S F G hnest hF hG haug).h = fillMat S (fun _ ↦ False) 0 (F.f - G.f) (-1) :=
  rfl

theorem carrierHtpy_supp (F G : BasedComplex.Hom C D) (hnest) (hF) (hG) (haug) {ρ : D.X} {σ : C.X}
    (h : (BasedComplex.carrierHtpy S F G hnest hF hG haug).h ρ σ ≠ 0) : car σ ρ :=
  fillMat_supp (fun _ _ h ↦ h.elim) h

theorem carrierHtpy_eq_zero (F G : BasedComplex.Hom C D) (hnest) (hF) (hG) (haug) {Z : C.X → Prop}
    (hZ : ∀ τ σ, C.d τ σ ≠ 0 → Z σ → Z τ) (hFG : ∀ ρ σ, Z σ → F.f ρ σ = G.f ρ σ) {σ : C.X}
    (hσ : Z σ) (ρ : D.X) : (BasedComplex.carrierHtpy S F G hnest hF hG haug).h ρ σ = 0 :=
  fillMat_eq_zero hZ (fun _ _ h ↦ h) (fun ρ σ h ↦ by simp [hFG ρ σ h]) σ hσ ρ

protected def carrierHom (fixed : C.X → Prop) [DecidablePred fixed] (pre : Matrix D.X C.X ℚ)
    (hnest : ∀ τ σ, C.d τ σ ≠ 0 → ∀ ρ, car τ ρ → car σ ρ)
    (hfix : ∀ τ σ, C.d τ σ ≠ 0 → fixed σ → fixed τ) (hvert : ∀ σ, C.deg σ = 0 → fixed σ)
    (hpre_deg : ∀ ρ σ, fixed σ → pre ρ σ ≠ 0 → D.deg ρ = C.deg σ)
    (hpre_supp : ∀ ρ σ, fixed σ → pre ρ σ ≠ 0 → car σ ρ)
    (hpre_comm : ∀ ρ σ, fixed σ → (D.d * pre) ρ σ = (pre * C.d) ρ σ)
    (hpre_aug : ∀ σ, C.deg σ = 0 → ∑ ρ, D.aug ρ * pre ρ σ = 1) (hC : C.IsAugmented) :
    BasedComplex.Hom C D :=
  have hdeg : BasedComplex.HasDeg C D 0 (fillMat S fixed pre 0 1) :=
    fillMat_hasDeg (fun ρ σ hf h ↦ by simp [hpre_deg ρ σ hf h]) fun _ _ _ h ↦ (h rfl).elim
  { f := fillMat S fixed pre 0 1
    deg0 := hdeg
    comm := by
      have := d_mul_fillMat (S := S) (R := 0) (c := 1) hnest hfix hpre_supp
        (fun ρ σ hf ↦ by simp [hpre_comm ρ σ hf]) (fun _ _ _ h ↦ (h rfl).elim) (by simp)
        (fun σ hf ↦ by
          have hres : fillRes S fixed pre 0 1 σ =
              fun ρ ↦ (fillMat S fixed pre 0 1 * C.d) ρ σ := by
            ext ρ; simp [fillRes]
          rw [hres]
          by_cases h1 : C.deg σ = 1
          · simp only [mul_apply, Finset.mul_sum]
            rw [Finset.sum_comm, ← hC σ]
            refine Finset.sum_congr rfl fun τ _ ↦ ?_
            by_cases h : C.d τ σ = 0
            · simp [h]
            have hτ : C.deg τ = 0 := by have := C.d_deg τ σ h; omega
            have e : ∑ ρ, D.aug ρ * fillMat S fixed pre 0 1 ρ τ = 1 := by
              simp only [fillMat_apply, if_pos (hvert τ hτ)]; exact hpre_aug τ hτ
            calc ∑ ρ, D.aug ρ * (fillMat S fixed pre 0 1 ρ τ * C.d τ σ)
                = (∑ ρ, D.aug ρ * fillMat S fixed pre 0 1 ρ τ) * C.d τ σ := by
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
              _ = C.aug τ * C.d τ σ := by rw [e]; simp [BasedComplex.aug, hτ]
          · have hpos : C.deg σ ≠ 0 := fun h ↦ hf (hvert σ h)
            refine sum_aug_mul_eq_zero fun ρ h ↦ ?_
            obtain ⟨τ, h₃, h₄⟩ := exists_mul_apply_ne_zero h
            have := hdeg ρ τ h₃
            have := C.d_deg τ σ h₄
            omega)
      simpa using this }

theorem carrierHom_f (fixed : C.X → Prop) [DecidablePred fixed] (pre) (hnest) (hfix) (hvert)
    (hpre_deg) (hpre_supp) (hpre_comm) (hpre_aug) (hC) :
    (BasedComplex.carrierHom S fixed pre hnest hfix hvert hpre_deg hpre_supp hpre_comm hpre_aug hC).f =
      fillMat S fixed pre 0 1 := rfl

theorem carrierHom_f_of_fixed (fixed : C.X → Prop) [DecidablePred fixed] (pre) (hnest) (hfix)
    (hvert) (hpre_deg) (hpre_supp) (hpre_comm) (hpre_aug) (hC) {σ : C.X} (hσ : fixed σ)
    (ρ : D.X) :
    (BasedComplex.carrierHom S fixed pre hnest hfix hvert hpre_deg hpre_supp hpre_comm hpre_aug hC).f ρ σ =
      pre ρ σ := by
  rw [carrierHom_f, fillMat_apply, if_pos hσ]

theorem carrierHom_supp (fixed : C.X → Prop) [DecidablePred fixed] (pre) (hnest) (hfix) (hvert)
    (hpre_deg) (hpre_supp) (hpre_comm) (hpre_aug) (hC) {ρ : D.X} {σ : C.X}
    (h : (BasedComplex.carrierHom S fixed pre hnest hfix hvert hpre_deg hpre_supp hpre_comm hpre_aug hC).f
      ρ σ ≠ 0) : car σ ρ :=
  fillMat_supp hpre_supp h

end Builders

protected structure Geometry (C : Cubical.BasedComplex) (E : Type*) where
  center : C.X → E
  carrier : C.X → Set E
  center_mem : ∀ σ, center σ ∈ carrier σ
  face_sub : ∀ σ τ, C.d σ τ ≠ 0 → carrier σ ⊆ carrier τ

namespace Geometry

variable {E F : Type*}

protected def tensor (g : BasedComplex.Geometry C E) (g' : BasedComplex.Geometry D F) : BasedComplex.Geometry (C.tensor D) (E × F) where
  center p := (g.center p.1, g'.center p.2)
  carrier p := g.carrier p.1 ×ˢ g'.carrier p.2
  center_mem p := ⟨g.center_mem p.1, g'.center_mem p.2⟩
  face_sub := by
    rintro ⟨σ, σ'⟩ ⟨τ, τ'⟩ h
    rcases tensor_d_ne_zero h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · simp only [h₂]; exact Set.prod_mono (g.face_sub _ _ h₁) le_rfl
    · simp only [h₁]; exact Set.prod_mono le_rfl (g'.face_sub _ _ h₂)

protected def pi : (n : ℕ) → {C : Fin n → Cubical.BasedComplex} → (∀ i, BasedComplex.Geometry (C i) E) →
    BasedComplex.Geometry (BasedComplex.prodComplex n C) (Fin n → E)
  | 0, _, _ => ⟨fun _ ↦ Fin.elim0, fun _ ↦ Set.univ, fun _ ↦ trivial, fun _ _ _ ↦ le_rfl⟩
  | n + 1, _, g =>
    let g' := Geometry.pi n fun i ↦ g i.succ
    { center := fun p ↦ Fin.cons ((g 0).center p.1) (g'.center p.2)
      carrier := fun p ↦ {x | x 0 ∈ (g 0).carrier p.1 ∧ Fin.tail x ∈ g'.carrier p.2}
      center_mem := fun p ↦ ⟨by simpa using (g 0).center_mem p.1,
        by simpa [Fin.tail] using g'.center_mem p.2⟩
      face_sub := by
        rintro ⟨σ, σ'⟩ ⟨τ, τ'⟩ h x ⟨hx₁, hx₂⟩
        rcases tensor_d_ne_zero h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact ⟨(g 0).face_sub _ _ h₁ hx₁, h₂ ▸ hx₂⟩
        · exact ⟨h₁ ▸ hx₁, g'.face_sub _ _ h₂ hx₂⟩ }

protected def comap (g : BasedComplex.Geometry C E) (e : BasedComplex.CellEmbedding Y C) : BasedComplex.Geometry Y E where
  center := g.center ∘ e.toFun
  carrier := g.carrier ∘ e.toFun
  center_mem _ := g.center_mem _
  face_sub σ τ h := g.face_sub _ _ (by rwa [e.d_eq])

private def hull (g : BasedComplex.Geometry C E) (P : C.X → Prop) : Set E := ⋃ (σ) (_ : P σ), g.carrier σ

theorem carrier_subset_hull (g : BasedComplex.Geometry C E) {P : C.X → Prop} {σ : C.X} (h : P σ) :
    g.carrier σ ⊆ g.hull P :=
  Set.subset_biUnion_of_mem (u := g.carrier) h

theorem hull_mono (g : BasedComplex.Geometry C E) {P Q : C.X → Prop} (h : ∀ σ, P σ → Q σ) :
    g.hull P ⊆ g.hull Q :=
  Set.biUnion_subset_biUnion_left h

end Geometry

end BasedComplex

end HSFormal.Cubical

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Cubical.Dual
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.Cubical

open Matrix
open scoped Kronecker

theorem neg_one_pow_eq_of_zmod {m n : ℕ} (h : (m : ZMod 2) = n) : (-1 : ℚ) ^ m = (-1) ^ n := by
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := n),
    (ZMod.natCast_eq_natCast_iff' m n 2).mp h]

theorem neg_one_pow_sub {N k : ℕ} (h : k ≤ N) : (-1 : ℚ) ^ (N - k) = (-1) ^ N * (-1) ^ k := by
  rw [← pow_add]
  refine neg_one_pow_eq_of_zmod ?_
  push_cast [Nat.cast_sub h]
  generalize (N : ZMod 2) = a
  generalize (k : ZMod 2) = b
  revert a b; decide

theorem sign_dual_tensor₁ (N M a b : ℕ) :
    (-1 : ℚ) ^ N * (-1) ^ a * (-1) ^ (a * (b + M)) =
      (-1) ^ ((a + 1) * (b + M)) * (-1) ^ (N + M) * (-1) ^ (a + b) := by
  simp only [← pow_add]
  refine neg_one_pow_eq_of_zmod ?_
  push_cast
  generalize (N : ZMod 2) = x₁; generalize (M : ZMod 2) = x₂
  generalize (a : ZMod 2) = x₃; generalize (b : ZMod 2) = x₄
  revert x₁ x₂ x₃ x₄; decide

theorem sign_dual_tensor₂ (N M a b : ℕ) :
    (-1 : ℚ) ^ N * (-1) ^ a * (-1) ^ M * (-1) ^ b * (-1) ^ (a * (b + M)) =
      (-1) ^ (a * (b + 1 + M)) * (-1) ^ (N + M) * (-1) ^ (a + b) * (-1) ^ a := by
  simp only [← pow_add]
  refine neg_one_pow_eq_of_zmod ?_
  push_cast
  generalize (N : ZMod 2) = x₁; generalize (M : ZMod 2) = x₂
  generalize (a : ZMod 2) = x₃; generalize (b : ZMod 2) = x₄
  revert x₁ x₂ x₃ x₄; decide

theorem sign_transpose_tensor {N M a a' b b' : ℕ} (hN : a + a' = N) (hM : b + b' = M) :
    ((-1 : ℚ) ^ (N + M + 1)) ^ (a + b) * (-1) ^ (a * (b + M)) =
      ((-1 : ℚ) ^ (N + 1)) ^ a * ((-1 : ℚ) ^ (M + 1)) ^ b * (-1) ^ (a' * (b' + M)) := by
  subst hN hM
  simp only [← pow_mul, ← pow_add]
  refine neg_one_pow_eq_of_zmod ?_
  push_cast
  generalize (a : ZMod 2) = x₁; generalize (a' : ZMod 2) = x₂
  generalize (b : ZMod 2) = x₃; generalize (b' : ZMod 2) = x₄
  revert x₁ x₂ x₃ x₄; decide

theorem neg_one_pow_mul_self (N : ℕ) : (-1 : ℚ) ^ N * (-1) ^ N = 1 := by
  rw [← mul_pow]; norm_num

namespace BasedComplex

variable {C D C' D' E : Cubical.BasedComplex} {N M : ℕ}

protected def DimLE (C : Cubical.BasedComplex) (N : ℕ) : Prop := ∀ σ, C.deg σ ≤ N

theorem sgn_transpose (C : Cubical.BasedComplex) : C.sgnᵀ = C.sgn := diagonal_transpose _

theorem sgn_mul_d_transpose (C : Cubical.BasedComplex) : C.sgn * C.dᵀ = -(C.dᵀ * C.sgn) := by
  have := congrArg transpose C.d_sgn
  rwa [transpose_mul, transpose_neg, transpose_mul, sgn_transpose] at this

protected abbrev dual (C : Cubical.BasedComplex) (N : ℕ) (hN : C.DimLE N) : Cubical.BasedComplex where
  X := C.X
  deg σ := N - C.deg σ
  d := (-1 : ℚ) ^ N • (C.dᵀ * C.sgn)
  d_deg σ τ h := by
    have h' : C.d τ σ ≠ 0 := fun h₀ ↦ h (by simp [BasedComplex.sgn, mul_diagonal, h₀])
    have := C.d_deg τ σ h'
    have := hN σ
    show N - C.deg τ = N - C.deg σ + 1
    omega
  d_d := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc, Matrix.mul_assoc _ C.sgn,
      sgn_mul_d_transpose, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc,
      ← transpose_mul, C.d_d, Matrix.mul_assoc, sgn_mul_sgn]
    simp

theorem dual_d (hN : C.DimLE N) : (C.dual N hN).d = (-1 : ℚ) ^ N • (C.dᵀ * C.sgn) := rfl

theorem dual_d_apply (hN : C.DimLE N) (σ τ : C.X) :
    (C.dual N hN).d σ τ = (-1) ^ N * ((-1) ^ C.deg τ * C.d τ σ) := by
  simp [BasedComplex.sgn, mul_diagonal, mul_comm]

theorem dimLE_dual (hN : C.DimLE N) : (C.dual N hN).DimLE N := fun _ ↦ Nat.sub_le _ _

theorem dual_sgn (hN : C.DimLE N) : (C.dual N hN).sgn = (-1 : ℚ) ^ N • C.sgn := by
  ext σ τ
  simp only [BasedComplex.sgn, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
  split_ifs with h
  · subst h; exact neg_one_pow_sub (hN σ)
  · simp

theorem dual_aug (hN : C.DimLE N) (σ : C.X) :
    (C.dual N hN).aug σ = if C.deg σ = N then 1 else 0 := by
  have := hN σ
  change (if N - C.deg σ = 0 then (1 : ℚ) else 0) = _
  by_cases h : C.deg σ = N
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

theorem hasDeg_diagonal (v : C.X → ℚ) : BasedComplex.HasDeg C C 0 (diagonal v) := fun σ τ h ↦ by
  by_cases hs : σ = τ
  · simp [hs]
  · exact (h (diagonal_apply_ne _ hs)).elim

theorem HasDeg.transpose {k : ℤ} {u : Matrix D.X C.X ℚ} (hC : C.DimLE N) (hD : D.DimLE N)
    (hu : BasedComplex.HasDeg C D k u) : BasedComplex.HasDeg (D.dual N hD) (C.dual N hC) k uᵀ := fun σ τ h ↦ by
  have := hu τ σ h
  have := hC σ
  have := hD τ
  change ((N - C.deg σ : ℕ) : ℤ) = ((N - D.deg τ : ℕ) : ℤ) + k
  omega

protected def Hom.dual (f : BasedComplex.Hom C D) (N : ℕ) (hC : C.DimLE N) (hD : D.DimLE N) :
    BasedComplex.Hom (D.dual N hD) (C.dual N hC) where
  f := f.fᵀ
  deg0 := f.deg0.transpose hC hD
  comm := by
    have h₁ : C.sgn * f.fᵀ = f.fᵀ * D.sgn := by
      have := congrArg Matrix.transpose f.deg0.sgn_comm
      rw [transpose_mul, transpose_mul, sgn_transpose, sgn_transpose] at this
      exact this.symm
    rw [dual_d, dual_d, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, h₁,
      ← Matrix.mul_assoc, ← transpose_mul, ← f.comm, transpose_mul, Matrix.mul_assoc]

@[simp] theorem Hom.dual_f (f : BasedComplex.Hom C D) (hC : C.DimLE N) (hD : D.DimLE N) :
    (f.dual N hC hD).f = f.fᵀ := rfl

theorem Hom.dual_comp (g : BasedComplex.Hom D E) (f : BasedComplex.Hom C D) (hC : C.DimLE N) (hD : D.DimLE N)
    (hE : E.DimLE N) : (g.comp f).dual N hC hE = (f.dual N hC hD).comp (g.dual N hD hE) :=
  BasedComplex.Hom.ext (transpose_mul _ _)

theorem Hom.dual_id (hC : C.DimLE N) : (BasedComplex.Hom.id C).dual N hC hC = BasedComplex.Hom.id (C.dual N hC) :=
  BasedComplex.Hom.ext transpose_one

protected def Htpy.dual {f g : BasedComplex.Hom C D} (H : BasedComplex.Htpy f g) (hC : C.DimLE N) (hD : D.DimLE N) :
    BasedComplex.Htpy (f.dual N hC hD) (g.dual N hC hD) where
  h := (-(-1 : ℚ) ^ N) • (H.hᵀ * D.sgn)
  deg1 := by
    have h₁ : BasedComplex.HasDeg (D.dual N hD) (D.dual N hD) 0 D.sgn := hasDeg_diagonal _
    simpa using ((H.deg1.transpose hC hD).mul h₁).smul (-(-1 : ℚ) ^ N)
  eq := by
    have h₁ : C.sgn * H.hᵀ = -(H.hᵀ * D.sgn) := by
      have := congrArg Matrix.transpose H.deg1.sgn_anticomm
      rw [transpose_mul, transpose_neg, transpose_mul, sgn_transpose, sgn_transpose] at this
      rw [this, neg_neg]
    have e₁ : C.dᵀ * C.sgn * (H.hᵀ * D.sgn) = -(C.dᵀ * H.hᵀ) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc C.sgn, h₁, Matrix.neg_mul, Matrix.mul_assoc,
        sgn_mul_sgn, Matrix.mul_one, Matrix.mul_neg]
    have e₂ : H.hᵀ * D.sgn * (D.dᵀ * D.sgn) = -(H.hᵀ * D.dᵀ) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc D.sgn, sgn_mul_d_transpose, Matrix.neg_mul,
        Matrix.mul_assoc, sgn_mul_sgn, Matrix.mul_one, Matrix.mul_neg]
    rw [BasedComplex.Hom.dual_f, BasedComplex.Hom.dual_f, ← transpose_sub, H.eq, transpose_add, transpose_mul,
      transpose_mul, dual_d, dual_d]
    have hs := neg_one_pow_mul_self N
    generalize (-1 : ℚ) ^ N = s at hs ⊢
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [e₁, e₂, show s * -s = -1 by rw [mul_neg, hs], show -s * s = -1 by rw [neg_mul, hs],
      neg_one_smul, neg_one_smul, neg_neg, neg_neg, add_comm]

protected def HtpyEquiv.dual (e : BasedComplex.HtpyEquiv C D) (hC : C.DimLE N) (hD : D.DimLE N) :
    BasedComplex.HtpyEquiv (D.dual N hD) (C.dual N hC) where
  hom := e.hom.dual N hC hD
  inv := e.inv.dual N hD hC
  homInv := (e.invHom.dual hD hD).congr (BasedComplex.Hom.dual_comp _ _ _ _ _) (BasedComplex.Hom.dual_id _)
  invHom := (e.homInv.dual hC hC).congr (BasedComplex.Hom.dual_comp _ _ _ _ _) (BasedComplex.Hom.dual_id _)

protected def Hom.ofInverse (f : BasedComplex.Hom C D) (g : Matrix C.X D.X ℚ) (hg : BasedComplex.HasDeg D C 0 g)
    (h₁ : g * f.f = 1) (h₂ : f.f * g = 1) : BasedComplex.Hom D C where
  f := g
  deg0 := hg
  comm := by
    calc C.d * g = g * f.f * C.d * g := by rw [h₁, Matrix.one_mul]
      _ = g * D.d * (f.f * g) := by rw [Matrix.mul_assoc g, ← f.comm]; simp only [Matrix.mul_assoc]
      _ = g * D.d := by rw [h₂, Matrix.mul_one]

protected def HtpyEquiv.ofIso (f : BasedComplex.Hom C D) (g : Matrix C.X D.X ℚ) (hg : BasedComplex.HasDeg D C 0 g)
    (h₁ : g * f.f = 1) (h₂ : f.f * g = 1) : BasedComplex.HtpyEquiv C D :=
  ⟨f, f.ofInverse g hg h₁ h₂, BasedComplex.Htpy.ofEq (BasedComplex.Hom.ext h₁), BasedComplex.Htpy.ofEq (BasedComplex.Hom.ext h₂)⟩

protected def eps (C : Cubical.BasedComplex) (N : ℕ) : Matrix C.X C.X ℚ :=
  diagonal fun σ ↦ ((-1 : ℚ) ^ (N + 1)) ^ C.deg σ

theorem eps_transpose (C : Cubical.BasedComplex) (N : ℕ) : (C.eps N)ᵀ = C.eps N := diagonal_transpose _

theorem eps_mul_eps (C : Cubical.BasedComplex) (N : ℕ) : C.eps N * C.eps N = 1 := by
  rw [BasedComplex.eps, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext σ
  rw [← mul_pow, ← mul_pow]
  norm_num

theorem eps_eq_neg_one_pow (C : Cubical.BasedComplex) {N : ℕ} (hN : C.DimLE N) (σ : C.X) :
    ((-1 : ℚ) ^ (N + 1)) ^ C.deg σ = (-1) ^ (C.deg σ * (N - C.deg σ)) := by
  rw [← pow_mul]
  refine neg_one_pow_eq_of_zmod ?_
  have := hN σ
  push_cast [Nat.cast_sub this]
  generalize (N : ZMod 2) = a
  generalize (C.deg σ : ZMod 2) = b
  revert a b; decide

theorem eps_pow_mul_eps_pow {a b : ℕ} (h : a + b = N) :
    ((-1 : ℚ) ^ (N + 1)) ^ a * ((-1 : ℚ) ^ (N + 1)) ^ b = 1 := by
  rw [← pow_add, h, ← pow_mul]
  rw [show (1 : ℚ) = (-1) ^ 0 by simp]
  refine neg_one_pow_eq_of_zmod ?_
  push_cast
  generalize (N : ZMod 2) = a
  revert a; decide

theorem dual_dual_d (hN : C.DimLE N) :
    ((C.dual N hN).dual N (dimLE_dual hN)).d = (-1 : ℚ) ^ (N + 1) • C.d := by
  have e : C.sgn * C.d * C.sgn = -C.d := by
    rw [Matrix.mul_assoc, C.d_sgn, Matrix.mul_neg, ← Matrix.mul_assoc, sgn_mul_sgn,
      Matrix.one_mul]
  rw [dual_d, dual_sgn, dual_d, transpose_smul, transpose_mul, transpose_transpose,
    sgn_transpose]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [e, smul_neg, ← neg_smul]
  congr 1
  have := neg_one_pow_mul_self N
  rw [pow_succ]
  linear_combination (-(-1 : ℚ) ^ N) * this

private def bidual (C : Cubical.BasedComplex) (N : ℕ) (hN : C.DimLE N) :
    BasedComplex.Hom ((C.dual N hN).dual N (dimLE_dual hN)) C where
  f := C.eps N
  deg0 σ τ h := by
    by_cases hs : σ = τ
    · subst hs; have := hN σ
      show (C.deg σ : ℤ) = ((N - (N - C.deg σ) : ℕ) : ℤ) + 0; omega
    · exact (h (diagonal_apply_ne _ hs)).elim
  comm := by
    rw [dual_dual_d, Matrix.mul_smul]
    ext σ τ
    simp only [BasedComplex.eps, mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    by_cases h : C.d σ τ = 0
    · simp [h]
    · rw [C.d_deg σ τ h, pow_succ]; ring

private def bidualInv (C : Cubical.BasedComplex) (N : ℕ) (hN : C.DimLE N) :
    BasedComplex.Hom C ((C.dual N hN).dual N (dimLE_dual hN)) where
  f := C.eps N
  deg0 σ τ h := by
    by_cases hs : σ = τ
    · subst hs; have := hN σ
      show ((N - (N - C.deg σ) : ℕ) : ℤ) = (C.deg σ : ℤ) + 0; omega
    · exact (h (diagonal_apply_ne _ hs)).elim
  comm := by
    rw [dual_dual_d, Matrix.smul_mul]
    ext σ τ
    simp only [BasedComplex.eps, mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    by_cases h : C.d σ τ = 0
    · simp [h]
    · have := neg_one_pow_mul_self (N + 1)
      rw [C.d_deg σ τ h, pow_succ ((-1 : ℚ) ^ (N + 1)) (C.deg σ)]
      linear_combination (C.d σ τ * ((-1 : ℚ) ^ (N + 1)) ^ C.deg σ) * this

protected def bidualEquiv (C : Cubical.BasedComplex) (N : ℕ) (hN : C.DimLE N) :
    BasedComplex.HtpyEquiv ((C.dual N hN).dual N (dimLE_dual hN)) C where
  hom := bidual C N hN
  inv := bidualInv C N hN
  homInv := BasedComplex.Htpy.ofEq (BasedComplex.Hom.ext (C.eps_mul_eps N))
  invHom := BasedComplex.Htpy.ofEq (BasedComplex.Hom.ext (C.eps_mul_eps N))

protected def transpose (hC : C.DimLE N) (hD : D.DimLE N) (φ : BasedComplex.Hom (C.dual N hC) D) :
    BasedComplex.Hom (D.dual N hD) C :=
  (bidual C N hC).comp (φ.dual N (dimLE_dual hC) hD)

theorem transpose_f (hC : C.DimLE N) (hD : D.DimLE N) (φ : BasedComplex.Hom (C.dual N hC) D) :
    (BasedComplex.transpose hC hD φ).f = C.eps N * φ.fᵀ := rfl

theorem transpose_f_apply (hC : C.DimLE N) (hD : D.DimLE N) (φ : BasedComplex.Hom (C.dual N hC) D)
    (σ : C.X) (τ : D.X) :
    (BasedComplex.transpose hC hD φ).f σ τ = ((-1 : ℚ) ^ (N + 1)) ^ C.deg σ * φ.f τ σ := by
  simp [transpose_f, BasedComplex.eps, diagonal_mul]

@[simp]
theorem transpose_transpose (hC : C.DimLE N) (hD : D.DimLE N) (φ : BasedComplex.Hom (C.dual N hC) D) :
    BasedComplex.transpose hD hC (BasedComplex.transpose hC hD φ) = φ := by
  apply BasedComplex.Hom.ext; ext σ τ
  rw [transpose_f_apply, transpose_f_apply, ← mul_assoc]
  by_cases h : φ.f σ τ = 0
  · simp [h]
  · have := φ.deg0 σ τ h
    have := hC τ
    rw [eps_pow_mul_eps_pow (a := D.deg σ) (b := C.deg τ) (by simp only [BasedComplex.dual] at *; omega),
      one_mul]

theorem transpose_add (hC : C.DimLE N) (hD : D.DimLE N) (φ ψ : BasedComplex.Hom (C.dual N hC) D) :
    BasedComplex.transpose hC hD (φ.add ψ) = (BasedComplex.transpose hC hD φ).add (BasedComplex.transpose hC hD ψ) :=
  BasedComplex.Hom.ext (by simp [transpose_f, BasedComplex.Hom.add, Matrix.mul_add])

theorem transpose_smul (hC : C.DimLE N) (hD : D.DimLE N) (c : ℚ) (φ : BasedComplex.Hom (C.dual N hC) D) :
    BasedComplex.transpose hC hD (φ.smul c) = (BasedComplex.transpose hC hD φ).smul c :=
  BasedComplex.Hom.ext (by simp [transpose_f, BasedComplex.Hom.smul])

theorem transpose_comp {C₁ D₁ : Cubical.BasedComplex} (hC : C.DimLE N) (hD : D.DimLE N)
    (hC₁ : C₁.DimLE N) (hD₁ : D₁.DimLE N) (a : BasedComplex.Hom C C₁) (φ : BasedComplex.Hom (C.dual N hC) D)
    (g : BasedComplex.Hom D D₁) :
    BasedComplex.transpose hC₁ hD₁ (g.comp (φ.comp (a.dual N hC hC₁))) =
      a.comp ((BasedComplex.transpose hC hD φ).comp (g.dual N hD hD₁)) := by
  have h : C₁.eps N * a.f = a.f * C.eps N := by
    ext σ τ
    simp only [BasedComplex.eps, diagonal_mul, mul_diagonal]
    by_cases h : a.f σ τ = 0
    · simp [h]
    · rw [show C₁.deg σ = C.deg τ by have := a.deg0 σ τ h; omega]; ring
  apply BasedComplex.Hom.ext
  simp only [transpose_f, BasedComplex.Hom.comp_f, BasedComplex.Hom.dual_f, transpose_mul, Matrix.transpose_transpose,
    ← Matrix.mul_assoc, h]

protected def Htpy.transpose (hC : C.DimLE N) (hD : D.DimLE N) {φ ψ : BasedComplex.Hom (C.dual N hC) D}
    (H : BasedComplex.Htpy φ ψ) : BasedComplex.Htpy (Cubical.BasedComplex.transpose hC hD φ) (Cubical.BasedComplex.transpose hC hD ψ) :=
  (H.dual (dimLE_dual hC) hD).compLeft (bidual C N hC)

protected def HtpyEquiv.transpose (hC : C.DimLE N) (hD : D.DimLE N) (e : BasedComplex.HtpyEquiv (C.dual N hC) D) :
    BasedComplex.HtpyEquiv (D.dual N hD) C :=
  (e.dual (dimLE_dual hC) hD).trans (BasedComplex.bidualEquiv C N hC)

theorem HtpyEquiv.transpose_hom (hC : C.DimLE N) (hD : D.DimLE N)
    (e : BasedComplex.HtpyEquiv (C.dual N hC) D) :
    (e.transpose hC hD).hom = Cubical.BasedComplex.transpose hC hD e.hom := rfl

variable (hN : C.DimLE N)

protected def IsSymm (φ : BasedComplex.Hom (C.dual N hN) C) : Prop := BasedComplex.transpose hN hN φ = φ

variable {hN}

theorem isSymm_iff (φ : BasedComplex.Hom (C.dual N hN) C) :
    BasedComplex.IsSymm hN φ ↔ ∀ σ τ, ((-1 : ℚ) ^ (N + 1)) ^ C.deg σ * φ.f τ σ = φ.f σ τ := by
  refine ⟨fun h σ τ ↦ ?_, fun h ↦ BasedComplex.Hom.ext (Matrix.ext fun σ τ ↦ ?_)⟩
  · rw [← transpose_f_apply hN hN]; exact congrFun (congrFun (congrArg BasedComplex.Hom.f h) σ) τ
  · rw [transpose_f_apply]; exact h σ τ

variable (hN) in

protected def sym (φ : BasedComplex.Hom (C.dual N hN) C) : BasedComplex.Hom (C.dual N hN) C :=
  (φ.add (BasedComplex.transpose hN hN φ)).smul (1 / 2)

theorem isSymm_sym (φ : BasedComplex.Hom (C.dual N hN) C) : BasedComplex.IsSymm hN (BasedComplex.sym hN φ) := by
  rw [BasedComplex.IsSymm, BasedComplex.sym, transpose_smul, transpose_add, transpose_transpose]
  exact BasedComplex.Hom.ext (by simp [BasedComplex.Hom.smul, BasedComplex.Hom.add, add_comm])

theorem IsSymm.sym_eq {φ : BasedComplex.Hom (C.dual N hN) C} (h : BasedComplex.IsSymm hN φ) : BasedComplex.sym hN φ = φ := by
  rw [BasedComplex.sym, h]
  exact BasedComplex.Hom.ext (by simp only [BasedComplex.Hom.smul, BasedComplex.Hom.add, ← two_smul ℚ φ.f, smul_smul]; norm_num)

protected def Htpy.toSym {φ : BasedComplex.Hom (C.dual N hN) C} (U : BasedComplex.Htpy φ (Cubical.BasedComplex.transpose hN hN φ)) :
    BasedComplex.Htpy φ (BasedComplex.sym hN φ) where
  h := (1 / 2 : ℚ) • U.h
  deg1 := U.deg1.smul _
  eq := by
    simp only [BasedComplex.sym, BasedComplex.Hom.smul, BasedComplex.Hom.add]
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, ← U.eq]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring

protected def HtpyEquiv.ofHtpy {A B : Cubical.BasedComplex} (e : BasedComplex.HtpyEquiv A B) {f : BasedComplex.Hom A B}
    (H : BasedComplex.Htpy e.hom f) : BasedComplex.HtpyEquiv A B where
  hom := f
  inv := e.inv
  homInv := (H.symm.compLeft e.inv).trans e.homInv
  invHom := (H.symm.compRight e.inv).trans e.invHom

variable (C N hN) in

protected structure SymDuality extends BasedComplex.HtpyEquiv (C.dual N hN) C where
  symm : BasedComplex.IsSymm hN hom

protected def SymDuality.ofFlip (e : BasedComplex.HtpyEquiv (C.dual N hN) C) (U : BasedComplex.Htpy e.hom (BasedComplex.transpose hN hN e.hom)) :
    BasedComplex.SymDuality C N hN where
  toHtpyEquiv := e.ofHtpy U.toSym
  symm := isSymm_sym _

theorem SymDuality.ofFlip_hom (e : BasedComplex.HtpyEquiv (C.dual N hN) C)
    (U : BasedComplex.Htpy e.hom (BasedComplex.transpose hN hN e.hom)) : (BasedComplex.SymDuality.ofFlip e U).hom = BasedComplex.sym hN e.hom := rfl

theorem SymDuality.ofFlip_inv (e : BasedComplex.HtpyEquiv (C.dual N hN) C)
    (U : BasedComplex.Htpy e.hom (BasedComplex.transpose hN hN e.hom)) : (BasedComplex.SymDuality.ofFlip e U).inv = e.inv := rfl

protected def middleForm (φ : Matrix C.X C.X ℚ) (m : ℕ) :
    Matrix {σ // C.deg σ = m} {σ // C.deg σ = m} ℚ :=
  φ.submatrix Subtype.val Subtype.val

variable (hN)

private def slant (t : C.X × C.X → ℚ) : Matrix C.X C.X ℚ := Matrix.of fun σ τ ↦ t (σ, τ)

@[simp] theorem slant_apply (t : C.X × C.X → ℚ) (σ τ : C.X) : slant t σ τ = t (σ, τ) := rfl

theorem slant_add (t t' : C.X × C.X → ℚ) : slant (t + t') = slant t + slant t' := rfl

theorem slant_kronecker_mulVec (A B : Matrix C.X C.X ℚ) (t : C.X × C.X → ℚ) :
    slant ((A ⊗ₖ B) *ᵥ t) = A * slant t * Bᵀ := by
  ext σ τ
  simp only [slant_apply, mulVec, dotProduct, kronecker_apply, Fintype.sum_prod_type, mul_apply,
    transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

variable (C N) in

private def IsHomog (t : C.X × C.X → ℚ) : Prop := ∀ σ τ, t (σ, τ) ≠ 0 → C.deg σ + C.deg τ = N

theorem sgn_mul_slant {t : C.X × C.X → ℚ} (ht : IsHomog C N t) :
    C.sgn * slant t = (-1 : ℚ) ^ N • (slant t * C.sgn) := by
  ext σ τ
  simp only [BasedComplex.sgn, diagonal_mul, mul_diagonal, slant_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : t (σ, τ) = 0
  · simp [h]
  · rw [← ht σ τ h, pow_add]
    have := neg_one_pow_mul_self (C.deg τ)
    linear_combination (-(-1 : ℚ) ^ C.deg σ * t (σ, τ)) * this

theorem d_mul_slant_sub {t : C.X × C.X → ℚ} (ht : IsHomog C N t) :
    C.d * slant t - slant t * (C.dual N hN).d = slant ((C.tensor C).d *ᵥ t) := by
  rw [tensor_d, add_mulVec, slant_add, slant_kronecker_mulVec, slant_kronecker_mulVec,
    transpose_one, Matrix.mul_one, sgn_mul_slant ht, Matrix.smul_mul, Matrix.mul_assoc,
    sgn_mul_d_transpose, dual_d, Matrix.mul_smul, Matrix.mul_neg, smul_neg, sub_eq_add_neg]

private def slantHom (t : C.X × C.X → ℚ) (ht : IsHomog C N t) (hc : (C.tensor C).d *ᵥ t = 0) :
    BasedComplex.Hom (C.dual N hN) C where
  f := slant t
  deg0 σ τ h := by
    have := ht σ τ h
    have := hN τ
    change (C.deg σ : ℤ) = ((N - C.deg τ : ℕ) : ℤ) + 0
    omega
  comm := by
    have h := d_mul_slant_sub hN ht
    rw [hc] at h
    exact sub_eq_zero.mp (h.trans (by ext; rfl))

@[simp] theorem slantHom_f (t : C.X × C.X → ℚ) (ht : IsHomog C N t)
    (hc : (C.tensor C).d *ᵥ t = 0) : (slantHom hN t ht hc).f = slant t := rfl

private def flipT (t : C.X × C.X → ℚ) : C.X × C.X → ℚ :=
  fun p ↦ (-1) ^ (C.deg p.1 * C.deg p.2) * t (p.2, p.1)

theorem transpose_slantHom (t : C.X × C.X → ℚ) (ht : IsHomog C N t)
    (hc : (C.tensor C).d *ᵥ t = 0) :
    (BasedComplex.transpose hN hN (slantHom hN t ht hc)).f = slant (flipT t) := by
  ext σ τ
  rw [transpose_f_apply, slant_apply, flipT, slantHom_f, slant_apply]
  by_cases h : t (τ, σ) = 0
  · simp [h]
  · congr 1
    rw [← pow_mul]
    refine neg_one_pow_eq_of_zmod ?_
    rw [← ht τ σ h]
    push_cast
    generalize (C.deg σ : ZMod 2) = x
    generalize (C.deg τ : ZMod 2) = y
    revert x y; decide

private abbrev Diagonal (C : Cubical.BasedComplex) := BasedComplex.Hom C (C.tensor C)

variable (C N) in

protected structure IsCycle (z : C.X → ℚ) : Prop where
  deg : ∀ σ, z σ ≠ 0 → C.deg σ = N
  cycle : C.d *ᵥ z = 0

protected def cap (Δ : Diagonal C) {z : C.X → ℚ} (hz : BasedComplex.IsCycle C N z) : BasedComplex.Hom (C.dual N hN) C :=
  slantHom hN (Δ.f *ᵥ z)
    (fun σ τ h ↦ by
      obtain ⟨ρ, h₁, h₂⟩ := exists_mulVec_ne_zero h
      have := Δ.deg0 (σ, τ) ρ h₁
      have := hz.deg ρ h₂
      simp only [BasedComplex.tensor] at *
      omega)
    (by rw [mulVec_mulVec, Δ.comm, ← mulVec_mulVec, hz.cycle, mulVec_zero])

theorem cap_f_apply (Δ : Diagonal C) {z : C.X → ℚ} (hz : BasedComplex.IsCycle C N z) (σ τ : C.X) :
    (BasedComplex.cap hN Δ hz).f σ τ = ∑ ρ, Δ.f (σ, τ) ρ * z ρ := rfl

private def IsLeftCounital (Δ : Diagonal C) : Prop :=
  ∀ τ ρ, ∑ σ, C.aug σ * Δ.f (σ, τ) ρ = if τ = ρ then 1 else 0

private def IsRightCounital (Δ : Diagonal C) : Prop :=
  ∀ σ ρ, ∑ τ, C.aug τ * Δ.f (σ, τ) ρ = if σ = ρ then 1 else 0

theorem sum_aug_mulVec {Δ : Diagonal C} (hΔ : IsLeftCounital Δ) (z : C.X → ℚ) (τ : C.X) :
    ∑ σ, C.aug σ * (Δ.f *ᵥ z) (σ, τ) = z τ := by
  simp_rw [mulVec, dotProduct, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hΔ τ]
  simp

theorem aug_cap {Δ : Diagonal C} (hΔ : IsLeftCounital Δ) {z : C.X → ℚ} (hz : BasedComplex.IsCycle C N z)
    (τ : C.X) : ∑ σ, C.aug σ * (BasedComplex.cap hN Δ hz).f σ τ = z τ :=
  sum_aug_mulVec hΔ z τ

theorem aug_transpose_cap {Δ : Diagonal C} (hΔ : IsRightCounital Δ) {z : C.X → ℚ}
    (hz : BasedComplex.IsCycle C N z) (τ : C.X) :
    ∑ σ, C.aug σ * (BasedComplex.transpose hN hN (BasedComplex.cap hN Δ hz)).f σ τ = z τ := by
  have h : ∀ σ, C.aug σ * (BasedComplex.transpose hN hN (BasedComplex.cap hN Δ hz)).f σ τ =
      C.aug σ * (BasedComplex.cap hN Δ hz).f τ σ := fun σ ↦ by
    rw [transpose_f_apply]
    by_cases h : C.deg σ = 0
    · rw [h, pow_zero, one_mul]
    · simp [BasedComplex.aug, h]
  simp_rw [h, cap_f_apply, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hΔ τ]
  simp

theorem aug_sym_cap {Δ : Diagonal C} (hΔ : IsLeftCounital Δ) (hΔ' : IsRightCounital Δ)
    {z : C.X → ℚ} (hz : BasedComplex.IsCycle C N z) (τ : C.X) :
    ∑ σ, C.aug σ * (BasedComplex.sym hN (BasedComplex.cap hN Δ hz)).f σ τ = z τ := by
  have h₁ := aug_cap hN hΔ hz τ
  have h₂ := aug_transpose_cap hN hΔ' hz τ
  have e : ∀ σ, C.aug σ * (BasedComplex.sym hN (BasedComplex.cap hN Δ hz)).f σ τ =
      1 / 2 * (C.aug σ * (BasedComplex.cap hN Δ hz).f σ τ) +
        1 / 2 * (C.aug σ * (BasedComplex.transpose hN hN (BasedComplex.cap hN Δ hz)).f σ τ) := fun σ ↦ by
    simp only [BasedComplex.sym, BasedComplex.Hom.smul, BasedComplex.Hom.add, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  rw [Finset.sum_congr rfl fun σ _ ↦ e σ, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, h₁, h₂]
  ring

theorem DimLE.tensor (hC : C.DimLE N) (hD : D.DimLE M) : (C.tensor D).DimLE (N + M) :=
  fun p ↦ Nat.add_le_add (hC p.1) (hD p.2)

variable (C D M) in

protected def koszul : Matrix (C.X × D.X) (C.X × D.X) ℚ :=
  diagonal fun p ↦ (-1) ^ (C.deg p.1 * (D.deg p.2 + M))

theorem koszul_mul_koszul : BasedComplex.koszul C D M * BasedComplex.koszul C D M = 1 := by
  rw [BasedComplex.koszul, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext p
  rw [← mul_pow]
  norm_num

theorem d_self (C : Cubical.BasedComplex) (σ : C.X) : C.d σ σ = 0 :=
  by_contra fun h ↦ by have := C.d_deg σ σ h; omega

variable (hC : C.DimLE N) (hD : D.DimLE M)

protected def dualTensor :
    BasedComplex.Hom ((C.tensor D).dual (N + M) (hC.tensor hD)) ((C.dual N hC).tensor (D.dual M hD)) where
  f := BasedComplex.koszul C D M
  deg0 x y h := by
    by_cases hxy : x = y
    · subst hxy; have := hC x.1; have := hD x.2
      change (((N - C.deg x.1) + (M - D.deg x.2) : ℕ) : ℤ) =
        ((N + M - (C.deg x.1 + D.deg x.2) : ℕ) : ℤ) + 0
      omega
    · exact (h (diagonal_apply_ne _ hxy)).elim
  comm := by
    ext ⟨c', d'⟩ ⟨c, d⟩
    rw [BasedComplex.koszul, mul_diagonal, diagonal_mul, tensor_d, dual_sgn]
    simp only [Matrix.add_apply, kronecker_apply, Matrix.smul_apply, smul_eq_mul, BasedComplex.sgn, diagonal_apply,
      one_apply, mul_diagonal, transpose_apply]
    by_cases hc : c' = c <;> by_cases hd : d' = d
    · subst hc hd; simp [d_self]
    · subst hc
      simp only [ite_true, if_neg hd, if_neg (Ne.symm hd), mul_zero, zero_add]
      by_cases h : D.d d d' = 0
      · simp [h]
      · rw [D.d_deg d d' h]
        linear_combination D.d d d' * sign_dual_tensor₂ N M (C.deg c') (D.deg d)
    · subst hd
      simp only [ite_true, if_neg hc, if_neg (Ne.symm hc), mul_zero, add_zero, mul_one, zero_mul]
      by_cases h : C.d c c' = 0
      · simp [h]
      · rw [C.d_deg c c' h]
        linear_combination C.d c c' * sign_dual_tensor₁ N M (C.deg c) (D.deg d')
    · simp [hc, hd, Ne.symm hc, Ne.symm hd]

protected def tensorDual :
    BasedComplex.Hom ((C.dual N hC).tensor (D.dual M hD)) ((C.tensor D).dual (N + M) (hC.tensor hD)) where
  f := BasedComplex.koszul C D M
  deg0 x y h := by
    have := (BasedComplex.dualTensor hC hD).deg0 x y h
    have hxy : x = y := by_contra fun hxy ↦ h (diagonal_apply_ne _ hxy)
    subst hxy; omega
  comm := by
    have h := (BasedComplex.dualTensor hC hD).comm
    have e := koszul_mul_koszul (C := C) (D := D) (M := M)
    change _ * BasedComplex.koszul C D M = BasedComplex.koszul C D M * _
    change _ * BasedComplex.koszul C D M = BasedComplex.koszul C D M * _ at h
    calc _ = BasedComplex.koszul C D M * (BasedComplex.koszul C D M * ((C.tensor D).dual (N + M) (hC.tensor hD)).d) *
          BasedComplex.koszul C D M := by rw [← Matrix.mul_assoc, e, Matrix.one_mul]
      _ = _ := by rw [← h, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (BasedComplex.koszul C D M), e,
          Matrix.mul_one]

protected def dualTensorEquiv :
    BasedComplex.HtpyEquiv ((C.tensor D).dual (N + M) (hC.tensor hD)) ((C.dual N hC).tensor (D.dual M hD)) where
  hom := BasedComplex.dualTensor hC hD
  inv := BasedComplex.tensorDual hC hD
  homInv := BasedComplex.Htpy.ofEq (BasedComplex.Hom.ext koszul_mul_koszul)
  invHom := BasedComplex.Htpy.ofEq (BasedComplex.Hom.ext koszul_mul_koszul)

theorem transpose_tensor (φ : BasedComplex.Hom (C.dual N hC) C) (ψ : BasedComplex.Hom (D.dual M hD) D) :
    BasedComplex.transpose (hC.tensor hD) (hC.tensor hD) ((φ.tensor ψ).comp (BasedComplex.dualTensor hC hD)) =
      ((BasedComplex.transpose hC hC φ).tensor (BasedComplex.transpose hD hD ψ)).comp (BasedComplex.dualTensor hC hD) := by
  apply BasedComplex.Hom.ext; ext ⟨c, d⟩ ⟨c', d'⟩
  rw [transpose_f_apply]
  simp only [BasedComplex.Hom.comp_f, BasedComplex.Hom.tensor_f, BasedComplex.dualTensor, BasedComplex.koszul, mul_diagonal, kronecker_apply,
    transpose_f_apply]
  by_cases h : φ.f c' c * ψ.f d' d = 0
  · rcases mul_eq_zero.mp h with h | h <;> simp [h]
  · have h₁ := φ.deg0 c' c (left_ne_zero_of_mul h)
    have h₂ := ψ.deg0 d' d (right_ne_zero_of_mul h)
    have := hC c; have := hD d
    change (C.deg c' : ℤ) = ((N - C.deg c : ℕ) : ℤ) + 0 at h₁
    change (D.deg d' : ℤ) = ((M - D.deg d : ℕ) : ℤ) + 0 at h₂
    have hN : C.deg c + C.deg c' = N := by omega
    have hM : D.deg d + D.deg d' = M := by omega
    linear_combination φ.f c' c * ψ.f d' d * sign_transpose_tensor hN hM

variable {hC hD}

protected def SymDuality.tensor (P : BasedComplex.SymDuality C N hC) (Q : BasedComplex.SymDuality D M hD) :
    BasedComplex.SymDuality (C.tensor D) (N + M) (hC.tensor hD) where
  toHtpyEquiv := (BasedComplex.dualTensorEquiv hC hD).trans (P.toHtpyEquiv.tensor Q.toHtpyEquiv)
  symm := by
    change BasedComplex.transpose _ _ ((P.hom.tensor Q.hom).comp (BasedComplex.dualTensor hC hD)) = _
    rw [transpose_tensor, show BasedComplex.transpose hC hC P.hom = P.hom from P.symm,
      show BasedComplex.transpose hD hD Q.hom = Q.hom from Q.symm]
    rfl

theorem SymDuality.tensor_hom_f (P : BasedComplex.SymDuality C N hC) (Q : BasedComplex.SymDuality D M hD) :
    (P.tensor Q).hom.f = (P.hom.f ⊗ₖ Q.hom.f) * BasedComplex.koszul C D M := rfl

theorem kronecker_mulVec_tmul {l m n p : Type*} [Fintype m] [Fintype p] (A : Matrix l m ℚ)
    (B : Matrix n p ℚ) (u : m → ℚ) (v : p → ℚ) :
    (A ⊗ₖ B) *ᵥ (fun q ↦ u q.1 * v q.2) = fun q ↦ (A *ᵥ u) q.1 * (B *ᵥ v) q.2 := by
  ext ⟨i, j⟩
  simp only [mulVec, dotProduct, kronecker_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem IsCycle.tensor {z : C.X → ℚ} {z' : D.X → ℚ} (hz : BasedComplex.IsCycle C N z)
    (hz' : BasedComplex.IsCycle D M z') : BasedComplex.IsCycle (C.tensor D) (N + M) fun p ↦ z p.1 * z' p.2 where
  deg p h := by
    change C.deg p.1 + D.deg p.2 = N + M
    rw [hz.deg _ (left_ne_zero_of_mul h), hz'.deg _ (right_ne_zero_of_mul h)]
  cycle := by
    rw [tensor_d, add_mulVec, kronecker_mulVec_tmul, kronecker_mulVec_tmul, hz.cycle, hz'.cycle]
    ext; simp

theorem SymDuality.aug_tensor (P : BasedComplex.SymDuality C N hC) (Q : BasedComplex.SymDuality D M hD) {z : C.X → ℚ}
    {z' : D.X → ℚ} (hz : BasedComplex.IsCycle C N z) (hz' : BasedComplex.IsCycle D M z')
    (hP : ∀ τ, ∑ σ, C.aug σ * P.hom.f σ τ = z τ) (hQ : ∀ τ, ∑ σ, D.aug σ * Q.hom.f σ τ = z' τ)
    (τ : C.X × D.X) :
    ∑ σ, (C.tensor D).aug σ * (P.tensor Q).hom.f σ τ = z τ.1 * z' τ.2 := by
  obtain ⟨c', d'⟩ := τ
  rw [BasedComplex.SymDuality.tensor_hom_f]
  simp only [BasedComplex.koszul, mul_diagonal, kronecker_apply, tensor_aug, Fintype.sum_prod_type]
  have e : ∀ c d, C.aug c * D.aug d * (P.hom.f c c' * Q.hom.f d d' *
      (-1) ^ (C.deg c' * (D.deg d' + M))) = (C.aug c * P.hom.f c c') * (D.aug d * Q.hom.f d d') *
      (-1) ^ (C.deg c' * (D.deg d' + M)) := fun _ _ ↦ by ring
  simp only [e, ← Finset.sum_mul, ← Finset.mul_sum, hP, hQ]
  by_cases h : z c' * z' d' = 0
  · simp [h]
  · rw [hz.deg _ (left_ne_zero_of_mul h), hz'.deg _ (right_ne_zero_of_mul h), ← two_mul,
      mul_left_comm, pow_mul]
    norm_num

private def shuffle (t : C.X × C.X → ℚ) (t' : D.X × D.X → ℚ) : (C.X × D.X) × (C.X × D.X) → ℚ :=
  fun p ↦ (-1) ^ (C.deg p.2.1 * D.deg p.1.2) * (t (p.1.1, p.2.1) * t' (p.1.2, p.2.2))

theorem slant_shuffle {t : C.X × C.X → ℚ} {t' : D.X × D.X → ℚ} (ht' : IsHomog D M t') :
    slant (C := C.tensor D) (shuffle t t') = (slant t ⊗ₖ slant t') * BasedComplex.koszul C D M := by
  ext ⟨c₁, d₁⟩ ⟨c₂, d₂⟩
  simp only [slant_apply, shuffle, BasedComplex.koszul, mul_diagonal, kronecker_apply]
  by_cases h : t' (d₁, d₂) = 0
  · simp [h]
  · rw [← ht' d₁ d₂ h, mul_comm]
    congr 1
    refine neg_one_pow_eq_of_zmod ?_
    push_cast
    generalize (C.deg c₂ : ZMod 2) = x₁; generalize (D.deg d₁ : ZMod 2) = x₂
    generalize (D.deg d₂ : ZMod 2) = x₃
    revert x₁ x₂ x₃; decide

end BasedComplex

end HSFormal.Cubical

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Cubical.DualLadder
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.Cubical

open Matrix
open scoped Kronecker

namespace BasedComplex

variable {C W : Cubical.BasedComplex} {N : ℕ}

theorem DimLE.restrict (hW : W.DimLE N) (Q : W.X → Prop) [DecidablePred Q]
    (hQ : W.IsLocallyClosed Q) : (W.restrict Q hQ).DimLE N := fun σ ↦ hW σ.1

theorem sum_subtype_eq {α : Type*} [Fintype α] {P : α → Prop} [DecidablePred P] (f : α → ℚ)
    (h : ∀ a, f a ≠ 0 → P a) : ∑ a : {a // P a}, f a = ∑ a, f a := by
  rw [← Fintype.sum_subtype_add_sum_subtype P f,
    Finset.sum_eq_zero (s := Finset.univ) (f := fun a : {a // ¬P a} ↦ f a)
      fun a _ ↦ by_contra fun ha ↦ a.2 (h _ ha), add_zero]

theorem mul_submatrix_apply {l m n l' n' : Type*} [Fintype m] {P : m → Prop} [DecidablePred P]
    (A : Matrix l m ℚ) (B : Matrix m n ℚ) (f : l' → l) (g : n' → n) (i : l') (j : n')
    (h : ∀ κ, A (f i) κ * B κ (g j) ≠ 0 → P κ) :
    (@HMul.hMul (Matrix l' {κ // P κ} ℚ) (Matrix {κ // P κ} n' ℚ) (Matrix l' n' ℚ)
      Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
      (A.submatrix f (Subtype.val : {κ // P κ} → m)) (B.submatrix Subtype.val g))
      i j = (A * B) (f i) (g j) := by
  change ∑ κ : {κ // P κ}, A (f i) κ.1 * B κ.1 (g j) = ∑ κ : m, A (f i) κ * B κ (g j)
  exact sum_subtype_eq (fun κ ↦ A (f i) κ * B κ (g j)) h

theorem restrict_dual_d (hW : W.DimLE N) (Q : W.X → Prop) [DecidablePred Q]
    (hQ : W.IsLocallyClosed Q) :
    ((W.restrict Q hQ).dual N (hW.restrict Q hQ)).d =
      (W.dual N hW).d.submatrix Subtype.val Subtype.val := by
  ext σ τ
  simp [BasedComplex.sgn, mul_diagonal]

variable (hW : W.DimLE N)

private def Hom.restrictDual (φ : BasedComplex.Hom (W.dual N hW) W) (P Q : W.X → Prop) [DecidablePred P]
    [DecidablePred Q] (hP : W.IsLocallyClosed P) (hQ : W.IsLocallyClosed Q)
    (hP' : ∀ σ κ τ, P σ → Q τ → W.d σ κ ≠ 0 → φ.f κ τ ≠ 0 → P κ)
    (hQ' : ∀ σ κ τ, P σ → Q τ → φ.f σ κ ≠ 0 → W.d τ κ ≠ 0 → Q κ) :
    BasedComplex.Hom ((W.restrict Q hQ).dual N (hW.restrict Q hQ)) (W.restrict P hP) where
  f := φ.f.submatrix Subtype.val Subtype.val
  deg0 σ τ h := φ.deg0 σ.1 τ.1 h
  comm := by
    ext σ τ
    change (W.d.submatrix Subtype.val Subtype.val * φ.f.submatrix Subtype.val Subtype.val :
        Matrix {σ // P σ} {σ // Q σ} ℚ) σ τ =
      (φ.f.submatrix Subtype.val Subtype.val * ((W.restrict Q hQ).dual N (hW.restrict Q hQ)).d :
        Matrix {σ // P σ} {σ // Q σ} ℚ) σ τ
    rw [restrict_dual_d hW, mul_submatrix_apply, mul_submatrix_apply, φ.comm]
    · intro κ hκ
      refine hQ' _ _ _ σ.2 τ.2 (left_ne_zero_of_mul hκ) fun h₀ ↦ right_ne_zero_of_mul hκ ?_
      rw [dual_d_apply, h₀]; ring
    · exact fun κ hκ ↦ hP' _ _ _ σ.2 τ.2 (left_ne_zero_of_mul hκ) (right_ne_zero_of_mul hκ)

@[simp] theorem Hom.restrictDual_f (φ : BasedComplex.Hom (W.dual N hW) W) (P Q : W.X → Prop)
    [DecidablePred P] [DecidablePred Q] (hP hQ hP' hQ') :
    (φ.restrictDual hW P Q hP hQ hP' hQ').f = φ.f.submatrix Subtype.val Subtype.val := rfl

protected def IsCellLocal (u : Matrix C.X C.X ℚ) : Prop :=
  ∀ σ τ, u σ τ ≠ 0 → ∃ ρ, ∀ Q : C.X → Prop, C.IsSub Q → Q ρ → Q σ ∧ Q τ

namespace IsCellLocal

variable {u v : Matrix C.X C.X ℚ}

theorem add (hu : BasedComplex.IsCellLocal u) (hv : BasedComplex.IsCellLocal v) : BasedComplex.IsCellLocal (u + v) := fun σ τ h ↦ by
  by_cases h' : u σ τ = 0
  · exact hv σ τ (by simpa [h'] using h)
  · exact hu σ τ h'

theorem smul (c : ℚ) (hu : BasedComplex.IsCellLocal u) : BasedComplex.IsCellLocal (c • u) :=
  fun σ τ h ↦ hu σ τ (right_ne_zero_of_mul h)

theorem transpose (hu : BasedComplex.IsCellLocal u) : BasedComplex.IsCellLocal uᵀ := fun σ τ h ↦ by
  obtain ⟨ρ, hρ⟩ := hu τ σ h
  exact ⟨ρ, fun Q hQ h ↦ (hρ Q hQ h).symm⟩

theorem diagonal_mul (v : C.X → ℚ) (hu : BasedComplex.IsCellLocal u) : BasedComplex.IsCellLocal (diagonal v * u) :=
  fun σ τ h ↦ hu σ τ (right_ne_zero_of_mul (by simpa [Matrix.diagonal_mul] using h))

theorem mul_diagonal (v : C.X → ℚ) (hu : BasedComplex.IsCellLocal u) : BasedComplex.IsCellLocal (u * diagonal v) :=
  fun σ τ h ↦ hu σ τ (left_ne_zero_of_mul (by simpa [Matrix.mul_diagonal] using h))

theorem kronecker {D : Cubical.BasedComplex} {v : Matrix D.X D.X ℚ} (hu : BasedComplex.IsCellLocal u)
    (hv : BasedComplex.IsCellLocal v) : BasedComplex.IsCellLocal (C := C.tensor D) (u ⊗ₖ v) := by
  rintro ⟨c, d⟩ ⟨c', d'⟩ h
  rw [kronecker_apply] at h
  obtain ⟨ρ₁, h₁⟩ := hu c c' (left_ne_zero_of_mul h)
  obtain ⟨ρ₂, h₂⟩ := hv d d' (right_ne_zero_of_mul h)
  refine ⟨(ρ₁, ρ₂), fun Q hQ hρ ↦ ?_⟩
  have hC : ∀ y, C.IsSub fun x ↦ Q (x, y) := fun y σ τ hd hτ ↦ by
    have hne : σ ≠ τ := fun h ↦ hd (by rw [h, d_self])
    exact hQ (σ, y) (τ, y) (by simpa [tensor_d, BasedComplex.sgn, d_self, diagonal_apply_ne _ hne] using hd) hτ
  have hD : ∀ x, D.IsSub fun y ↦ Q (x, y) := fun x σ τ hd hτ ↦ by
    have hne : σ ≠ τ := fun h ↦ hd (by rw [h, d_self])
    exact hQ (x, σ) (x, τ) (by simpa [tensor_d, BasedComplex.sgn, d_self, one_apply_ne hne] using hd) hτ
  obtain ⟨hc, hc'⟩ := h₁ _ (hC ρ₂) hρ
  exact ⟨(h₂ _ (hD c) hc).1, (h₂ _ (hD c') hc').2⟩

theorem «local» (hu : BasedComplex.IsCellLocal u) {A B : C.X → Prop} (hA : C.IsSub A) (hB : C.IsSub B)
    (hcov : ∀ σ, A σ ∨ B σ) : ∀ σ τ, u σ τ ≠ 0 → ¬B τ → A σ := fun σ τ h hτ ↦ by
  obtain ⟨ρ, hρ⟩ := hu σ τ h
  rcases hcov ρ with h' | h'
  · exact (hρ A hA h').1
  · exact (hτ (hρ B hB h').2).elim

end IsCellLocal

private def IsCellular (Δ : Diagonal C) : Prop :=
  ∀ Q : C.X → Prop, C.IsSub Q → ∀ σ τ ρ, Δ.f (σ, τ) ρ ≠ 0 → Q ρ → Q σ ∧ Q τ

variable {hW}

theorem isCellLocal_cap {Δ : Diagonal W} (hΔ : IsCellular Δ) {z : W.X → ℚ}
    (hz : BasedComplex.IsCycle W N z) : BasedComplex.IsCellLocal (BasedComplex.cap hW Δ hz).f := fun σ τ h ↦ by
  rw [cap_f_apply] at h
  obtain ⟨ρ, -, hρ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨ρ, fun Q hQ h' ↦ hΔ Q hQ σ τ ρ (left_ne_zero_of_mul hρ) h'⟩

theorem IsCellLocal.transpose_f {φ : BasedComplex.Hom (W.dual N hW) W} (h : BasedComplex.IsCellLocal φ.f) :
    BasedComplex.IsCellLocal (Cubical.BasedComplex.transpose hW hW φ).f :=
  h.transpose.diagonal_mul _

theorem IsCellLocal.sym_f {φ : BasedComplex.Hom (W.dual N hW) W} (h : BasedComplex.IsCellLocal φ.f) :
    BasedComplex.IsCellLocal (BasedComplex.sym hW φ).f :=
  (h.add h.transpose_f).smul _

variable (hW) in

private def relCap (Δ : Diagonal W) (hΔ : IsCellular Δ) {P : W.X → Prop} [DecidablePred P]
    (hP : W.IsSub P) {z : W.X → ℚ} (hz : ∀ σ, z σ ≠ 0 → W.deg σ = N)
    (hdz : ∀ σ, (W.d *ᵥ z) σ ≠ 0 → P σ) :
    BasedComplex.Hom ((W.restrict (fun σ ↦ ¬P σ) hP.isLocallyClosed_compl).dual N (hW.restrict _ _)) W where
  f := (slant (Δ.f *ᵥ z)).submatrix id Subtype.val
  deg0 σ τ h := by
    obtain ⟨ρ, h₁, h₂⟩ := exists_mulVec_ne_zero h
    have := Δ.deg0 (σ, τ.1) ρ h₁
    have := hz ρ h₂
    have := hW τ.1
    change (W.deg σ : ℤ) = ((N - W.deg τ.1 : ℕ) : ℤ) + 0
    change ((W.deg σ + W.deg τ.1 : ℕ) : ℤ) = _ + 0 at *
    omega
  comm := by
    have ht : IsHomog W N (Δ.f *ᵥ z) := fun σ τ h ↦ by
      obtain ⟨ρ, h₁, h₂⟩ := exists_mulVec_ne_zero h
      have := Δ.deg0 (σ, τ) ρ h₁
      have := hz ρ h₂
      change ((W.deg σ + W.deg τ : ℕ) : ℤ) = _ + 0 at *
      omega
    ext σ τ
    change (W.d * slant (Δ.f *ᵥ z)) σ τ.1 =
      ((slant (Δ.f *ᵥ z)).submatrix id Subtype.val *
        ((W.restrict (fun σ ↦ ¬P σ) _).dual N (hW.restrict _ _)).d : Matrix W.X _ ℚ) σ τ
    rw [restrict_dual_d hW, mul_submatrix_apply, ← sub_eq_zero, id, ← Matrix.sub_apply,
      d_mul_slant_sub hW ht,
      slant_apply, mulVec_mulVec, Δ.comm, ← mulVec_mulVec]
    · refine Finset.sum_eq_zero fun ρ _ ↦ by_contra fun h ↦ τ.2 ?_
      exact (hΔ P hP σ τ.1 ρ (left_ne_zero_of_mul h) (hdz ρ (right_ne_zero_of_mul h))).2
    · intro κ hκ hPκ
      refine τ.2 (hP _ _ (fun h₀ ↦ right_ne_zero_of_mul hκ ?_) hPκ)
      rw [dual_d_apply, h₀]; ring

theorem relCap_f_apply (Δ : Diagonal W) (hΔ : IsCellular Δ) {P : W.X → Prop} [DecidablePred P]
    (hP : W.IsSub P) {z : W.X → ℚ} (hz) (hdz) (σ : W.X) (τ : {σ // ¬P σ}) :
    (relCap hW Δ hΔ hP (z := z) hz hdz).f σ τ = (Δ.f *ᵥ z) (σ, τ.1) := rfl

theorem IsCellLocal.tensor_hom {D : Cubical.BasedComplex} {M : ℕ} {hD : D.DimLE M}
    {P : BasedComplex.SymDuality W N hW} {Q : BasedComplex.SymDuality D M hD} (hP : BasedComplex.IsCellLocal P.hom.f)
    (hQ : BasedComplex.IsCellLocal Q.hom.f) : BasedComplex.IsCellLocal (P.tensor Q).hom.f := by
  rw [BasedComplex.SymDuality.tensor_hom_f]
  exact (hP.kronecker hQ).mul_diagonal _

variable (hW) {A B : W.X → Prop} [DecidablePred A] [DecidablePred B]

protected def ladderLeft (φ : BasedComplex.Hom (W.dual N hW) W) (hA : W.IsSub A) (hB : W.IsSub B)
    (hloc : ∀ σ τ, φ.f σ τ ≠ 0 → ¬B τ → A σ) :
    BasedComplex.Hom ((W.restrict (fun σ ↦ ¬B σ) hB.isLocallyClosed_compl).dual N (hW.restrict _ _))
      (W.restrict A hA.isLocallyClosed) :=
  φ.restrictDual hW A (fun σ ↦ ¬B σ) _ _ (fun _ κ τ _ hτ _ h ↦ hloc κ τ h hτ)
    (fun _ _ _ _ hτ _ h hκ ↦ hτ (hB _ _ h hκ))

protected def ladderRight (φ : BasedComplex.Hom (W.dual N hW) W) (hA : W.IsSub A) (hB : W.IsSub B)
    (hloc : ∀ σ τ, φ.f σ τ ≠ 0 → ¬B τ → A σ) :
    BasedComplex.Hom ((W.restrict B hB.isLocallyClosed).dual N (hW.restrict _ _))
      (W.restrict (fun σ ↦ ¬A σ) hA.isLocallyClosed_compl) :=
  φ.restrictDual hW (fun σ ↦ ¬A σ) B _ _ (fun _ _ _ hσ _ h _ hκ ↦ hσ (hA _ _ h hκ))
    (fun σ κ _ hσ _ h _ ↦ by_contra fun hκ ↦ hσ (hloc σ κ h hκ))

private def relB (φ : BasedComplex.Hom (W.dual N hW) W) (hA : W.IsSub A) (hB : W.IsSub B)
    (hloc' : ∀ σ τ, φ.f σ τ ≠ 0 → ¬A τ → B σ) :
    BasedComplex.Hom ((W.restrict (fun σ ↦ ¬A σ) hA.isLocallyClosed_compl).dual N (hW.restrict _ _))
      (W.restrict B hB.isLocallyClosed) :=
  BasedComplex.ladderLeft hW φ hB hA hloc'

theorem inclHom_mul_apply {Z : Type*} {P : W.X → Prop} [DecidablePred P] (hP : W.IsSub P)
    (M : Matrix {σ // P σ} Z ℚ) (ρ : W.X) (z : Z) :
    ((BasedComplex.inclHom hP).f * M) ρ z = if h : P ρ then M ⟨ρ, h⟩ z else 0 := by
  simp only [BasedComplex.inclHom, mul_apply, of_apply, ite_mul, one_mul, zero_mul]
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem (⟨ρ, h⟩ : {σ // P σ}) (Finset.mem_univ _)
      fun κ _ hκ ↦ if_neg fun h' ↦ hκ (Subtype.ext h'.symm)]
    simp
  · exact Finset.sum_eq_zero fun κ _ ↦ if_neg fun (h' : ρ = κ.1) ↦ h (h' ▸ κ.2)

theorem mul_inclHom_transpose_apply {Z : Type*} {P : W.X → Prop} [DecidablePred P]
    (hP : W.IsSub P) (M : Matrix Z {σ // P σ} ℚ) (z : Z) (ρ : W.X) :
    (M * (BasedComplex.inclHom hP).fᵀ) z ρ = if h : P ρ then M z ⟨ρ, h⟩ else 0 := by
  rw [← Matrix.transpose_transpose (M * _), transpose_apply, transpose_mul,
    Matrix.transpose_transpose, inclHom_mul_apply]
  rfl

theorem projHom_mul_apply {Z : Type*} {P : W.X → Prop} [DecidablePred P] (hP : W.IsSub P)
    (M : Matrix W.X Z ℚ) (σ : {σ // ¬P σ}) (z : Z) : ((BasedComplex.projHom hP).f * M) σ z = M σ.1 z := by
  simp [BasedComplex.projHom, mul_apply]

theorem mul_projHom_transpose_apply {Z : Type*} {P : W.X → Prop} [DecidablePred P]
    (hP : W.IsSub P) (M : Matrix Z W.X ℚ) (z : Z) (σ : {σ // ¬P σ}) :
    (M * (BasedComplex.projHom hP).fᵀ) z σ = M z σ.1 := by
  simp [BasedComplex.projHom, mul_apply]

theorem ladderLeft_comm (φ : BasedComplex.Hom (W.dual N hW) W) (hA : W.IsSub A) (hB : W.IsSub B)
    (hloc : ∀ σ τ, φ.f σ τ ≠ 0 → ¬B τ → A σ) :
    (BasedComplex.inclHom hA).comp (BasedComplex.ladderLeft hW φ hA hB hloc) =
      φ.comp ((BasedComplex.projHom hB).dual N hW (hW.restrict _ _)) := by
  apply BasedComplex.Hom.ext; ext ρ τ
  rw [BasedComplex.Hom.comp_f, BasedComplex.Hom.comp_f, BasedComplex.Hom.dual_f, inclHom_mul_apply,
    show (φ.f * (BasedComplex.projHom hB).fᵀ) ρ τ = φ.f ρ τ.1 from mul_projHom_transpose_apply hB φ.f ρ τ]
  split_ifs with h
  · rfl
  · exact (by_contra fun h' ↦ h (hloc ρ τ.1 h' τ.2) : φ.f ρ τ.1 = 0).symm

theorem ladderRight_comm (φ : BasedComplex.Hom (W.dual N hW) W) (hA : W.IsSub A) (hB : W.IsSub B)
    (hloc : ∀ σ τ, φ.f σ τ ≠ 0 → ¬B τ → A σ) :
    (BasedComplex.projHom hA).comp φ =
      (BasedComplex.ladderRight hW φ hA hB hloc).comp ((BasedComplex.inclHom hB).dual N (hW.restrict _ _) hW) := by
  apply BasedComplex.Hom.ext; ext σ τ
  rw [BasedComplex.Hom.comp_f, BasedComplex.Hom.comp_f, BasedComplex.Hom.dual_f, projHom_mul_apply,
    show ((BasedComplex.ladderRight hW φ hA hB hloc).f * (BasedComplex.inclHom hB).fᵀ) σ τ = _ from
      mul_inclHom_transpose_apply hB (BasedComplex.ladderRight hW φ hA hB hloc).f σ τ]
  split_ifs with h
  · rfl
  · exact by_contra fun h' ↦ σ.2 (hloc σ.1 τ h' h)

theorem transpose_relB {φ : BasedComplex.Hom (W.dual N hW) W} (hφ : BasedComplex.IsSymm hW φ) (hA : W.IsSub A)
    (hB : W.IsSub B) (hloc : ∀ σ τ, φ.f σ τ ≠ 0 → ¬B τ → A σ)
    (hloc' : ∀ σ τ, φ.f σ τ ≠ 0 → ¬A τ → B σ) :
    Cubical.BasedComplex.transpose (hW.restrict _ _) (hW.restrict _ _) (relB hW φ hA hB hloc') =
      BasedComplex.ladderRight hW φ hA hB hloc := by
  apply BasedComplex.Hom.ext; ext σ τ
  rw [transpose_f_apply]
  exact (isSymm_iff φ).mp hφ σ.1 τ.1

theorem projHom_comp_inclHom (hA : W.IsSub A) : ((BasedComplex.projHom hA).comp (BasedComplex.inclHom hA)).f = 0 := by
  ext σ τ
  rw [BasedComplex.Hom.comp_f, projHom_mul_apply]
  exact if_neg fun (h : σ.1 = τ.1) ↦ σ.2 (h ▸ τ.2)

theorem projHom_transpose_mul_apply {Z : Type*} {P : W.X → Prop} [DecidablePred P]
    (hP : W.IsSub P) (M : Matrix {σ // ¬P σ} Z ℚ) (ρ : W.X) (z : Z) :
    ((BasedComplex.projHom hP).fᵀ * M) ρ z = if h : ¬P ρ then M ⟨ρ, h⟩ z else 0 := by
  simp only [BasedComplex.projHom, mul_apply, transpose_apply, of_apply, ite_mul, one_mul, zero_mul]
  by_cases h : P ρ
  · rw [dif_neg (not_not.mpr h)]
    exact Finset.sum_eq_zero fun κ _ ↦ if_neg fun (h' : κ.1 = ρ) ↦ κ.2 (h' ▸ h)
  · rw [dif_pos h, Finset.sum_eq_single_of_mem (⟨ρ, h⟩ : {σ // ¬P σ}) (Finset.mem_univ _)
      fun κ _ hκ ↦ if_neg fun h' ↦ hκ (Subtype.ext h')]
    simp

theorem inclHom_split (hA : W.IsSub A) :
    (BasedComplex.inclHom hA).f * (BasedComplex.inclHom hA).fᵀ + (BasedComplex.projHom hA).fᵀ * (BasedComplex.projHom hA).f = 1 := by
  ext ρ ρ'
  rw [Matrix.add_apply, inclHom_mul_apply, projHom_transpose_mul_apply]
  by_cases h : A ρ <;> simp [h, BasedComplex.inclHom, BasedComplex.projHom, one_apply, eq_comm]

end BasedComplex

end HSFormal.Cubical

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.ChartData
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

open Set Filter Metric MeasureTheory OnePoint Topology
open scoped unitInterval

namespace HSFormal

protected def PadicTail (p : ℕ) [Fact p.Prime] (j : ℕ) : Type :=
  Multiplicative (HSFormal.padicPowerSubgroup p j)

namespace PadicTail

variable {p : ℕ} [Fact p.Prime] {j : ℕ}

protected instance : CommGroup (HSFormal.PadicTail p j) := inferInstanceAs (CommGroup (Multiplicative _))

protected instance : TopologicalSpace (HSFormal.PadicTail p j) :=
  inferInstanceAs (TopologicalSpace (Multiplicative _))

protected instance : IsTopologicalGroup (HSFormal.PadicTail p j) :=
  inferInstanceAs (IsTopologicalGroup (Multiplicative (HSFormal.padicPowerSubgroup p j)))

protected instance : CompactSpace (HSFormal.PadicTail p j) :=
  haveI : CompactSpace (HSFormal.padicPowerSubgroup p j) :=
    isCompact_iff_compactSpace.1 (padicPowerSubgroup_isClosed j).isCompact
  inferInstanceAs (CompactSpace (Multiplicative (HSFormal.padicPowerSubgroup p j)))

protected instance : T2Space (HSFormal.PadicTail p j) :=
  inferInstanceAs (T2Space (Multiplicative (HSFormal.padicPowerSubgroup p j)))

protected instance : MeasurableSpace (HSFormal.PadicTail p j) := borel _

protected instance : BorelSpace (HSFormal.PadicTail p j) := ⟨rfl⟩

protected def val (g : HSFormal.PadicTail p j) : ℤ_[p] :=
  ((Multiplicative.toAdd g : HSFormal.padicPowerSubgroup p j) : ℤ_[p])

protected def mk (a : ℤ_[p]) (ha : a ∈ HSFormal.padicPowerSubgroup p j) : HSFormal.PadicTail p j :=
  Multiplicative.ofAdd ⟨a, ha⟩

@[simp]
theorem val_mk (a : ℤ_[p]) (ha : a ∈ HSFormal.padicPowerSubgroup p j) : (PadicTail.mk a ha).val = a := rfl

theorem val_mem (g : HSFormal.PadicTail p j) : g.val ∈ HSFormal.padicPowerSubgroup p j :=
  (Multiplicative.toAdd g).2

@[simp]
theorem val_mul (g h : HSFormal.PadicTail p j) : (g * h).val = g.val + h.val := rfl

@[simp]
theorem val_one : (1 : HSFormal.PadicTail p j).val = 0 := rfl

theorem continuous_val : Continuous (PadicTail.val : HSFormal.PadicTail p j → ℤ_[p]) := continuous_subtype_val

protected instance {X : Type*} [AddAction ℤ_[p] X] : MulAction (HSFormal.PadicTail p j) X where
  smul g x := g.val +ᵥ x
  one_smul := zero_vadd ℤ_[p]
  mul_smul g h x := add_vadd g.val h.val x

theorem smul_def {X : Type*} [AddAction ℤ_[p] X] (g : HSFormal.PadicTail p j) (x : X) :
    g • x = g.val +ᵥ x := rfl

protected instance {X : Type*} [TopologicalSpace X] [AddAction ℤ_[p] X] [ContinuousVAdd ℤ_[p] X] :
    ContinuousSMul (HSFormal.PadicTail p j) X :=
  ⟨(continuous_val.comp continuous_fst).vadd continuous_snd⟩

end PadicTail

section Character

variable {p : ℕ} [Fact p.Prime] {j : ℕ}

protected instance (p : ℕ) [Fact p.Prime] (k : ℕ) : NeZero (p ^ k) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

protected def padicChar (p : ℕ) [Fact p.Prime] (j : ℕ) : AddChar ℤ_[p] Circle :=
  ZMod.toCircle.compAddMonoidHom (PadicInt.toZModPow (j + 1)).toAddMonoidHom

theorem padicChar_eq_one_iff {a : ℤ_[p]} :
    HSFormal.padicChar p j a = 1 ↔ a ∈ HSFormal.padicPowerSubgroup p (j + 1) := by
  have h : HSFormal.padicChar p j a = ZMod.toCircle (PadicInt.toZModPow (j + 1) a) := rfl
  rw [h, ← AddChar.map_zero_eq_one (ZMod.toCircle (N := p ^ (j + 1))),
    (ZMod.injective_toCircle (N := p ^ (j + 1))).eq_iff,
    ← RingHom.mem_ker, PadicInt.ker_toZModPow]
  rfl

theorem padicChar_pow_eq_one {a : ℤ_[p]} (ha : a ∈ HSFormal.padicPowerSubgroup p j) :
    HSFormal.padicChar p j a ^ p = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, padicChar_eq_one_iff]
  change a ∈ Ideal.span _ at ha
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  change _ ∈ Ideal.span _
  refine Ideal.mem_span_singleton'.2 ⟨c, ?_⟩
  rw [nsmul_eq_mul]
  ring

theorem continuous_padicChar : Continuous (HSFormal.padicChar p j) := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  have hU : {b : ℤ_[p] | b - a ∈ HSFormal.padicPowerSubgroup p (j + 1)} ∈ 𝓝 a :=
    ((padicPowerSubgroup_isOpen (j + 1)).preimage (continuous_id.sub continuous_const)).mem_nhds
      (by simp [(HSFormal.padicPowerSubgroup p (j + 1)).zero_mem])
  refine (continuousAt_const (y := HSFormal.padicChar p j a)).congr
    (Filter.eventuallyEq_of_mem hU fun b hb => ?_)
  change HSFormal.padicChar p j a = HSFormal.padicChar p j b
  rw [show b = a + (b - a) by abel, AddChar.map_add_eq_mul, padicChar_eq_one_iff.2 hb, mul_one]

theorem mem_of_padicChar_smul_eq {m : ℕ} {a : ℤ_[p]} {v : EuclideanSpace ℂ (Fin m)}
    (hv : v ≠ 0) (h : (HSFormal.padicChar p j a : ℂ) • v = v) : a ∈ HSFormal.padicPowerSubgroup p (j + 1) := by
  rw [← padicChar_eq_one_iff]
  have h1 : ((HSFormal.padicChar p j a : ℂ) - 1) • v = 0 := by rw [sub_smul, h, one_smul, sub_self]
  rcases smul_eq_zero.1 h1 with h2 | h2
  · exact Circle.coe_injective (by rw [Circle.coe_one]; exact sub_eq_zero.1 h2)
  · exact absurd h2 hv

protected def tailChar (p : ℕ) [Fact p.Prime] (j : ℕ) : HSFormal.PadicTail p j →* Circle where
  toFun g := HSFormal.padicChar p j g.val
  map_one' := by rw [HSFormal.PadicTail.val_one, AddChar.map_zero_eq_one]
  map_mul' g h := by rw [HSFormal.PadicTail.val_mul, AddChar.map_add_eq_mul]

theorem continuous_tailChar : Continuous (HSFormal.tailChar p j) :=
  continuous_padicChar.comp HSFormal.PadicTail.continuous_val

end Character

section Chart

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {M : Type*} [TopologicalSpace M]

theorem exists_chart_ball [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (x₀ : M) :
    ∃ φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)),
      x₀ ∈ φ.source ∧ φ x₀ = 0 ∧ ball 0 4 ⊆ φ.target := by
  set φ₀ := chartAt (EuclideanSpace ℝ (Fin n)) x₀
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.1 φ₀.open_target (φ₀ x₀) (φ₀.map_source (mem_chart_source _ x₀))
  have hc : (4 / ε : ℝ) ≠ 0 := by positivity
  let A : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    (Homeomorph.addRight (-φ₀ x₀)).trans (Homeomorph.smulOfNeZero (4 / ε) hc)
  have hA : ∀ w, A w = (4 / ε) • (w - φ₀ x₀) := fun w => by
    simp [A, sub_eq_add_neg]
  refine ⟨φ₀.transHomeomorph A, mem_chart_source _ x₀, by simp [hA], fun v hv => ?_⟩
  change A.symm v ∈ φ₀.target
  apply hball
  have h1 := hA (A.symm v)
  rw [Homeomorph.apply_symm_apply] at h1
  have h2 := congrArg norm h1
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h2
  rw [mem_ball, dist_eq_norm]
  rw [mem_ball_zero_iff, h2] at hv
  have : 4 / ε * ‖A.symm v - φ₀ x₀‖ = 4 * (‖A.symm v - φ₀ x₀‖ / ε) := by ring
  rw [this] at hv
  have h3 : ‖A.symm v - φ₀ x₀‖ / ε < 1 := by linarith
  rwa [div_lt_one hε] at h3

theorem exists_nhds_chart_displacement [AddAction ℤ_[p] M] [ContinuousVAdd ℤ_[p] M]
    (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) {K : Set M} (hK : IsCompact K)
    (hKs : K ⊆ φ.source) {ε : ℝ} (hε : 0 < ε) :
    ∃ V ∈ 𝓝 (0 : ℤ_[p]), ∀ g ∈ V, ∀ x ∈ K,
      g +ᵥ x ∈ φ.source ∧ ‖φ (g +ᵥ x) - φ x‖ < ε := by
  set W : Set (ℤ_[p] × M) := {q | q.2 ∈ φ.source ∧ q.1 +ᵥ q.2 ∈ φ.source}
  have hW : IsOpen W :=
    (φ.open_source.preimage continuous_snd).inter (φ.open_source.preimage continuous_vadd)
  have hcont : ContinuousOn (fun q : ℤ_[p] × M => φ (q.1 +ᵥ q.2) - φ q.2) W :=
    (φ.continuousOn.comp continuous_vadd.continuousOn fun q hq => hq.2).sub
      (φ.continuousOn.comp continuous_snd.continuousOn fun q hq => hq.1)
  have hS := hcont.isOpen_inter_preimage hW (isOpen_ball (x := 0) (ε := ε))
  have hsub : ({0} : Set ℤ_[p]) ×ˢ K ⊆
      W ∩ (fun q : ℤ_[p] × M => φ (q.1 +ᵥ q.2) - φ q.2) ⁻¹' ball 0 ε := by
    rintro ⟨g, x⟩ ⟨hg, hx⟩
    rw [mem_singleton_iff] at hg
    subst hg
    simp [W, hKs hx, hε]
  obtain ⟨V, U, hV, -, hV0, hKU, hVU⟩ := generalized_tube_lemma isCompact_singleton hK hS hsub
  refine ⟨V, hV.mem_nhds (hV0 rfl), fun g hg x hx => ?_⟩
  have h := hVU (mk_mem_prod hg (hKU hx))
  exact ⟨h.1.2, by simpa using h.2⟩

end Chart

protected structure ChartData (p : ℕ) [Fact p.Prime] (n : ℕ) (M : Type*) [TopologicalSpace M]
    [AddAction ℤ_[p] M] where
  
  x₀ : M
  stabilizer_x₀ : AddAction.stabilizer ℤ_[p] x₀ = ⊥
  
  φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))
  x₀_mem_source : x₀ ∈ φ.source
  φ_x₀ : φ x₀ = 0
  ball_subset_target : ball 0 4 ⊆ φ.target
  
  j : ℕ
  D : ℝ
  D_nonneg : 0 ≤ D
  D_lt : D < 1 / 64
  vadd_mem_source : ∀ h ∈ HSFormal.padicPowerSubgroup p j, ∀ x ∈ φ.source, ‖φ x‖ ≤ 2 →
    h +ᵥ x ∈ φ.source
  displacement_le : ∀ h ∈ HSFormal.padicPowerSubgroup p j, ∀ x ∈ φ.source, ‖φ x‖ ≤ 2 →
    ‖φ (h +ᵥ x) - φ x‖ ≤ D

namespace ChartData

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {M : Type*} [TopologicalSpace M] [AddAction ℤ_[p] M]
  (c : HSFormal.ChartData p n M)

protected abbrev H : AddSubgroup ℤ_[p] := HSFormal.padicPowerSubgroup p c.j

protected abbrev H' : AddSubgroup ℤ_[p] := HSFormal.padicPowerSubgroup p (c.j + 1)

protected abbrev fixH : Set M := AddAction.fixedPoints (HSFormal.padicPowerSubgroup p c.j) M

protected def Ω : Set M := {x | ∃ h ∈ c.H, h +ᵥ x ∈ c.φ.source ∧ ‖c.φ (h +ᵥ x)‖ < 2}

protected def F₀ (x : M) : EuclideanSpace ℝ (Fin n) :=
  ∫ g, c.φ (g • x) ∂normalizedCompactHaar (HSFormal.PadicTail p c.j)

protected def Q : Set M :=
  (fun q : ℤ_[p] × M => q.1 +ᵥ q.2) '' ((c.H : Set ℤ_[p]) ×ˢ (c.φ.source ∩ c.φ ⁻¹' closedBall 0 2))

protected def carrier (ρplus : ℝ) : Set M := c.Ω ∩ c.F₀ ⁻¹' closedBall 0 ρplus

theorem mem_target_of_norm_lt {v : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hv : ‖v‖ ≤ r)
    (hr : r < 4) : v ∈ c.φ.target :=
  c.ball_subset_target (mem_ball_zero_iff.2 (hv.trans_lt hr))

theorem isCompact_chartBall {r : ℝ} (hr : r < 4) :
    IsCompact (c.φ.source ∩ c.φ ⁻¹' closedBall 0 r) := by
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆ c.φ.target := fun v hv =>
    c.mem_target_of_norm_lt (mem_closedBall_zero_iff.1 hv) hr
  rw [← c.φ.symm_image_eq_source_inter_preimage hsub]
  exact (isCompact_closedBall 0 r).image_of_continuousOn (c.φ.continuousOn_symm.mono hsub)

theorem exists_near {x : M} (hx : x ∈ c.Ω) :
    ∃ x₁ ∈ c.φ.source, ‖c.φ x₁‖ < 2 ∧
      ∀ h ∈ c.H, h +ᵥ x ∈ c.φ.source ∧ ‖c.φ (h +ᵥ x) - c.φ x₁‖ ≤ c.D := by
  obtain ⟨h₁, hh₁, hs, hlt⟩ := hx
  refine ⟨h₁ +ᵥ x, hs, hlt, fun h hh => ?_⟩
  have he : h +ᵥ x = (h - h₁) +ᵥ (h₁ +ᵥ x) := by rw [vadd_vadd, sub_add_cancel]
  have hmem : h - h₁ ∈ c.H := c.H.sub_mem hh hh₁
  rw [he]
  exact ⟨c.vadd_mem_source _ hmem _ hs hlt.le, c.displacement_le _ hmem _ hs hlt.le⟩

theorem vadd_mem_source_of_mem_Ω {x : M} (hx : x ∈ c.Ω) {h : ℤ_[p]} (hh : h ∈ c.H) :
    h +ᵥ x ∈ c.φ.source := by
  obtain ⟨x₁, -, -, hx₁⟩ := c.exists_near hx
  exact (hx₁ h hh).1

theorem Ω_subset_source : c.Ω ⊆ c.φ.source := fun x hx => by
  simpa using c.vadd_mem_source_of_mem_Ω hx c.H.zero_mem

theorem displacement_Ω {x : M} (hx : x ∈ c.Ω) {h : ℤ_[p]} (hh : h ∈ c.H) :
    ‖c.φ (h +ᵥ x) - c.φ x‖ ≤ 2 * c.D := by
  obtain ⟨x₁, -, -, hx₁⟩ := c.exists_near hx
  have h1 := (hx₁ h hh).2
  have h2 := (hx₁ 0 c.H.zero_mem).2
  rw [zero_vadd] at h2
  calc ‖c.φ (h +ᵥ x) - c.φ x‖ = ‖(c.φ (h +ᵥ x) - c.φ x₁) - (c.φ x - c.φ x₁)‖ := by
        congr 1; abel
    _ ≤ ‖c.φ (h +ᵥ x) - c.φ x₁‖ + ‖c.φ x - c.φ x₁‖ := norm_sub_le _ _
    _ ≤ 2 * c.D := by linarith

theorem norm_lt_of_mem_Ω {x : M} (hx : x ∈ c.Ω) : ‖c.φ x‖ < 2 + c.D := by
  obtain ⟨x₁, -, hx₁2, hx₁⟩ := c.exists_near hx
  have h2 := (hx₁ 0 c.H.zero_mem).2
  rw [zero_vadd] at h2
  calc ‖c.φ x‖ = ‖(c.φ x - c.φ x₁) + c.φ x₁‖ := by rw [sub_add_cancel]
    _ ≤ ‖c.φ x - c.φ x₁‖ + ‖c.φ x₁‖ := norm_add_le _ _
    _ < 2 + c.D := by linarith

theorem mem_Ω_of_norm_lt {x : M} (hx : x ∈ c.φ.source) (h2 : ‖c.φ x‖ < 2) : x ∈ c.Ω :=
  ⟨0, c.H.zero_mem, by rwa [zero_vadd], by rwa [zero_vadd]⟩

theorem vadd_mem_Ω_iff {h : ℤ_[p]} (hh : h ∈ c.H) {x : M} : h +ᵥ x ∈ c.Ω ↔ x ∈ c.Ω := by
  constructor
  · rintro ⟨h₁, hh₁, hs, hlt⟩
    refine ⟨h₁ + h, c.H.add_mem hh₁ hh, ?_, ?_⟩ <;> rwa [← vadd_vadd]
  · rintro ⟨h₁, hh₁, hs, hlt⟩
    refine ⟨h₁ - h, c.H.sub_mem hh₁ hh, ?_, ?_⟩ <;> rwa [vadd_vadd, sub_add_cancel]

theorem isOpen_Ω [ContinuousVAdd ℤ_[p] M] : IsOpen c.Ω := by
  have he : c.Ω = ⋃ h ∈ c.H, (h +ᵥ ·) ⁻¹' (c.φ.source ∩ c.φ ⁻¹' ball 0 2) := by
    ext x
    simp only [ChartData.Ω, mem_ofPred_eq, mem_iUnion, mem_preimage, mem_inter_iff, mem_ball_zero_iff,
      exists_prop]
  rw [he]
  exact isOpen_biUnion fun h _ =>
    (c.φ.isOpen_inter_preimage isOpen_ball).preimage (continuous_const_vadd h)

theorem Ω_subset_Q : c.Ω ⊆ c.Q := by
  rintro x ⟨h, hh, hs, hlt⟩
  exact ⟨(-h, h +ᵥ x), ⟨c.H.neg_mem hh, hs, mem_closedBall_zero_iff.2 hlt.le⟩,
    by simp [vadd_vadd]⟩

theorem Q_subset_source : c.Q ⊆ c.φ.source := by
  rintro _ ⟨⟨h, x⟩, ⟨hh, hs, hx⟩, rfl⟩
  exact c.vadd_mem_source h hh x hs (mem_closedBall_zero_iff.1 hx)

theorem isCompact_Q [ContinuousVAdd ℤ_[p] M] : IsCompact c.Q :=
  ((padicPowerSubgroup_isClosed c.j).isCompact.prod
    (c.isCompact_chartBall (by norm_num))).image continuous_vadd

theorem symm_mem_Ω {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ < 2) : c.φ.symm v ∈ c.Ω := by
  have ht := c.mem_target_of_norm_lt hv.le (by norm_num)
  exact c.mem_Ω_of_norm_lt (c.φ.map_target ht) (by rwa [c.φ.right_inv ht])

theorem x₀_notMem_fixH : c.x₀ ∉ c.fixH := by
  intro hfix
  have hp : ((p : ℤ_[p]) ^ c.j) ∈ c.H := Ideal.mem_span_singleton_self _
  have hmem : ((p : ℤ_[p]) ^ c.j) ∈ AddAction.stabilizer ℤ_[p] c.x₀ :=
    AddAction.mem_fixedPoints.1 hfix ⟨_, hp⟩
  rw [c.stabilizer_x₀, AddSubgroup.mem_bot] at hmem
  exact pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) hmem

theorem isClosed_fixH [T2Space M] [ContinuousVAdd ℤ_[p] M] : IsClosed c.fixH := by
  have he : c.fixH = ⋂ h : c.H, {x : M | (h : ℤ_[p]) +ᵥ x = x} := by
    ext x
    simp only [AddAction.mem_fixedPoints, mem_iInter, mem_ofPred_eq]
    rfl
  rw [he]
  exact isClosed_iInter fun h => isClosed_eq (continuous_const_vadd _) continuous_id

theorem continuous_φ_smul [ContinuousVAdd ℤ_[p] M] {x : M} (hx : x ∈ c.Ω) :
    Continuous fun g : HSFormal.PadicTail p c.j => c.φ (g • x) :=
  c.φ.continuousOn.comp_continuous (continuous_id.smul continuous_const) fun g =>
    c.vadd_mem_source_of_mem_Ω hx g.val_mem

theorem integrable_φ_smul [ContinuousVAdd ℤ_[p] M] {x : M} (hx : x ∈ c.Ω) :
    Integrable (fun g : HSFormal.PadicTail p c.j => c.φ (g • x)) (normalizedCompactHaar _) := by
  have hi := ContinuousOn.integrableOn_compact (μ := normalizedCompactHaar (HSFormal.PadicTail p c.j))
    isCompact_univ (c.continuous_φ_smul hx).continuousOn
  simpa only [IntegrableOn, Measure.restrict_univ] using hi

theorem F₀_vadd {h : ℤ_[p]} (hh : h ∈ c.H) (x : M) : c.F₀ (h +ᵥ x) = c.F₀ x := by
  have hx : h +ᵥ x = HSFormal.PadicTail.mk h hh • x := rfl
  simp only [ChartData.F₀, hx, smul_smul]
  exact integral_mul_right_eq_self (fun g => c.φ (g • x)) (HSFormal.PadicTail.mk h hh)

theorem F₀_of_mem_fixH {x : M} (hx : x ∈ c.fixH) : c.F₀ x = c.φ x := by
  have h : ∀ g : HSFormal.PadicTail p c.j, c.φ (g • x) = c.φ x := fun g =>
    congrArg c.φ (AddAction.mem_fixedPoints.1 hx (Multiplicative.toAdd g))
  simp [ChartData.F₀, h]

theorem norm_F₀_sub_le [ContinuousVAdd ℤ_[p] M] {x : M} (hx : x ∈ c.Ω) :
    ‖c.F₀ x - c.φ x‖ ≤ 2 * c.D := by
  have he : c.F₀ x - c.φ x =
      ∫ g, (c.φ (g • x) - c.φ x) ∂normalizedCompactHaar (HSFormal.PadicTail p c.j) := by
    rw [integral_sub (c.integrable_φ_smul hx) (integrable_const _)]
    simp [ChartData.F₀]
  rw [he]
  calc _ ≤ 2 * c.D * (normalizedCompactHaar (HSFormal.PadicTail p c.j)).real univ :=
        norm_integral_le_of_norm_le_const
          (Eventually.of_forall fun g => c.displacement_Ω hx g.val_mem)
    _ = 2 * c.D := by simp

theorem continuousOn_F₀ [ContinuousVAdd ℤ_[p] M] [LocallyCompactSpace M]
    [FirstCountableTopology M] : ContinuousOn c.F₀ c.Ω := by
  rw [continuousOn_iff_continuous_domRestrict]
  haveI : LocallyCompactSpace c.Ω := c.isOpen_Ω.locallyCompactSpace
  have hf : Continuous fun q : c.Ω × HSFormal.PadicTail p c.j => c.φ (q.2 • (q.1 : M)) :=
    c.φ.continuousOn.comp_continuous
      (continuous_snd.smul (continuous_subtype_val.comp continuous_fst)) fun q =>
        c.vadd_mem_source_of_mem_Ω q.1.2 q.2.val_mem
  have h := continuous_parametric_integral_of_continuous
    (μ := normalizedCompactHaar (HSFormal.PadicTail p c.j))
    (f := fun (x : c.Ω) (g : HSFormal.PadicTail p c.j) => c.φ (g • (x : M))) hf isCompact_univ
  exact (by simpa only [Measure.restrict_univ] using h :
    Continuous fun x : c.Ω => ∫ g, c.φ (g • (x : M)) ∂normalizedCompactHaar (HSFormal.PadicTail p c.j))

theorem norm_le_of_mem_carrier [ContinuousVAdd ℤ_[p] M] {ρplus : ℝ} {x : M}
    (hx : x ∈ c.carrier ρplus) : ‖c.φ x‖ ≤ ρplus + 2 * c.D := by
  have h1 := c.norm_F₀_sub_le hx.1
  have h2 := mem_closedBall_zero_iff.1 hx.2
  calc ‖c.φ x‖ = ‖c.F₀ x - (c.F₀ x - c.φ x)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖c.F₀ x‖ + ‖c.F₀ x - c.φ x‖ := norm_sub_le _ _
    _ ≤ ρplus + 2 * c.D := by linarith

theorem isCompact_carrier [T2Space M] [ContinuousVAdd ℤ_[p] M] [LocallyCompactSpace M]
    [FirstCountableTopology M] {ρplus : ℝ} (hρ : ρplus < 1 / 4) :
    IsCompact (c.carrier ρplus) := by
  have hD := c.D_lt
  have hD0 := c.D_nonneg
  set K := c.φ.source ∩ c.φ ⁻¹' closedBall 0 (ρplus + 2 * c.D)
  have hK : IsCompact K := c.isCompact_chartBall (by linarith)
  have hKΩ : K ⊆ c.Ω := fun x hx =>
    c.mem_Ω_of_norm_lt hx.1 ((mem_closedBall_zero_iff.1 hx.2).trans_lt (by linarith))
  have he : c.carrier ρplus = K ∩ c.F₀ ⁻¹' closedBall 0 ρplus := by
    ext x
    refine ⟨fun hx => ⟨⟨c.Ω_subset_source hx.1, mem_closedBall_zero_iff.2
      (c.norm_le_of_mem_carrier hx)⟩, hx.2⟩, fun hx => ⟨hKΩ hx.1, hx.2⟩⟩
  rw [he]
  exact hK.of_isClosed_subset ((c.continuousOn_F₀.mono hKΩ).preimage_isClosed_of_isClosed
    hK.isClosed isClosed_closedBall) inter_subset_left

theorem vadd_mem_carrier_iff {ρplus : ℝ} {h : ℤ_[p]} (hh : h ∈ c.H) {x : M} :
    h +ᵥ x ∈ c.carrier ρplus ↔ x ∈ c.carrier ρplus := by
  simp only [ChartData.carrier, mem_inter_iff, mem_preimage, c.vadd_mem_Ω_iff hh, c.F₀_vadd hh]

theorem notMem_fixH_of_mem_carrier {ρplus : ℝ}
    (hρ : ∀ x ∈ c.φ.source, ‖c.φ x‖ ≤ ρplus → x ∉ c.fixH) {x : M}
    (hx : x ∈ c.carrier ρplus) : x ∉ c.fixH := fun hfix =>
  hρ x (c.Ω_subset_source hx.1)
    (by rw [← c.F₀_of_mem_fixH hfix]; exact mem_closedBall_zero_iff.1 hx.2) hfix

theorem exists_ρplus [T2Space M] [ContinuousVAdd ℤ_[p] M] :
    ∃ ρplus : ℝ, 0 < ρplus ∧ ρplus < 1 / 4 ∧
      ∀ x ∈ c.φ.source, ‖c.φ x‖ ≤ ρplus → x ∉ c.fixH := by
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ c.φ.target :=
    c.mem_target_of_norm_lt (by simp) (by norm_num : (0 : ℝ) < 4)
  have hU : c.φ.symm ⁻¹' (c.fixH)ᶜ ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n)) := by
    apply (c.φ.continuousAt_symm h0).preimage_mem_nhds
    rw [← c.φ_x₀, c.φ.left_inv c.x₀_mem_source]
    exact c.isClosed_fixH.isOpen_compl.mem_nhds c.x₀_notMem_fixH
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨min (ε / 2) (1 / 8), by positivity,
    (min_le_right _ _).trans_lt (by norm_num), fun x hx hxρ hfix => ?_⟩
  have hxε : c.φ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ε :=
    mem_ball_zero_iff.2 (hxρ.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε)))
  have h := hball hxε
  rw [mem_preimage, c.φ.left_inv hx] at h
  exact h hfix

end ChartData

section SphereMap

variable {p : ℕ} [Fact p.Prime] {M : Type*} [TopologicalSpace M] [AddAction ℤ_[p] M]

theorem exists_equivariant_sphere_map [T2Space M] [SecondCountableTopology M]
    [LocallyCompactSpace M] [ContinuousVAdd ℤ_[p] M] (j : ℕ) {K : Set M} (hK : IsCompact K)
    (hfix : ∀ x ∈ K, x ∉ AddAction.fixedPoints (HSFormal.padicPowerSubgroup p j) M) :
    ∃ (m : ℕ) (ρt : M → EuclideanSpace ℂ (Fin m)),
      (∃ U, IsOpen U ∧ K ⊆ U ∧ ContinuousOn ρt U ∧ ∀ x ∈ U, ‖ρt x‖ = 1) ∧
      ∀ h ∈ HSFormal.padicPowerSubgroup p j, ∀ x, ρt (h +ᵥ x) = (HSFormal.padicChar p j h : ℂ) • ρt x := by
  classical
  letI : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  have hstab : ∀ x ∈ K, ∀ g : HSFormal.PadicTail p j, g • x = x → HSFormal.tailChar p j g = 1 := fun x hx g hg =>
    padicChar_eq_one_iff.2 (padicStabilizer_le_nextPower_of_not_fixed j x (hfix x hx)
      (show g.val +ᵥ x = x from hg))
  obtain ⟨Fs, hequiv, hnz⟩ :=
    exists_finite_character_detector (HSFormal.tailChar p j) continuous_tailChar hK hstab
  let e := Fs.equivFin
  let Fv : M → EuclideanSpace ℂ (Fin Fs.card) := fun x =>
    WithLp.toLp 2 fun i => ((e.symm i : Fs) : C(M, ℂ)) x
  have hFv : Continuous Fv := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => ((e.symm i : Fs) : C(M, ℂ)).continuous)
  have hFv_vadd : ∀ h ∈ HSFormal.padicPowerSubgroup p j, ∀ x, Fv (h +ᵥ x) = (HSFormal.padicChar p j h : ℂ) • Fv x := by
    intro h hh x
    ext i
    exact hequiv _ (e.symm i).2 (HSFormal.PadicTail.mk h hh) x
  have hnorm : ∀ h ∈ HSFormal.padicPowerSubgroup p j, ∀ x, ‖Fv (h +ᵥ x)‖ = ‖Fv x‖ := fun h hh x => by
    rw [hFv_vadd h hh x, norm_smul, Circle.norm_coe, one_mul]
  refine ⟨Fs.card, fun x => ((‖Fv x‖⁻¹ : ℝ) : ℂ) • Fv x,
    ⟨{x | Fv x ≠ 0}, isOpen_ne_fun hFv continuous_const, fun x hx => ?_, ?_, fun x hx => ?_⟩,
    fun h hh x => ?_⟩
  · obtain ⟨F, hF, hFx⟩ := hnz x hx
    intro h0
    apply hFx
    have := congrArg (fun w : EuclideanSpace ℂ (Fin Fs.card) => w (e ⟨F, hF⟩)) h0
    simpa [Fv] using this
  · exact (Complex.continuous_ofReal.comp_continuousOn
      (hFv.norm.continuousOn.inv₀ fun x hx => norm_ne_zero_iff.2 hx)).smul hFv.continuousOn
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  · beta_reduce
    rw [hnorm h hh x, hFv_vadd h hh x, smul_comm]

end SphereMap

end HSFormal
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Cubical.OneDim
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.Cubical

open Matrix
open scoped Kronecker

namespace BasedComplex

section Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {src tgt : E → V}

theorem dimLE_oneDim : (BasedComplex.oneDim V E src tgt).DimLE 1 := by
  rintro (v | e) <;> simp

private def oneDim.aw : Diagonal (BasedComplex.oneDim V E src tgt) where
  f := Matrix.of fun p ρ ↦ match ρ with
    | .inl v => if p.1 = .inl v then (if p.2 = .inl v then 1 else 0) else 0
    | .inr e => (if p.1 = .inl (src e) then (if p.2 = .inr e then 1 else 0) else 0) +
        if p.1 = .inr e then (if p.2 = .inl (tgt e) then 1 else 0) else 0
  deg0 := by
    rintro ⟨x, y⟩ (v | e) h
    · simp only [of_apply] at h
      split_ifs at h with h₁ h₂ <;> simp_all
    · simp only [of_apply] at h
      split_ifs at h with h₁ h₂ h₃ h₄ h₃ h₄ <;> simp_all
  comm := by
    ext ⟨x, y⟩ (v | e) <;> rcases x with a | a <;> rcases y with b | b <;>
      simp [mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type, mul_add, mul_ite,
        Finset.sum_add_distrib, BasedComplex.sgn, one_apply, diagonal_apply]
    all_goals split_ifs <;> simp_all

theorem oneDim.isLeftCounital_aw : IsLeftCounital (BasedComplex.oneDim.aw : Diagonal (BasedComplex.oneDim V E src tgt)) := by
  rintro (w | e) (v | e') <;> simp [BasedComplex.oneDim.aw, BasedComplex.aug, eq_comm]

theorem oneDim.isRightCounital_aw : IsRightCounital (BasedComplex.oneDim.aw : Diagonal (BasedComplex.oneDim V E src tgt)) := by
  rintro (w | e) (v | e') <;> simp [BasedComplex.oneDim.aw, BasedComplex.aug, eq_comm]

theorem oneDim.isCellular_aw (hloop : ∀ e, src e ≠ tgt e) :
    IsCellular (BasedComplex.oneDim.aw : Diagonal (BasedComplex.oneDim V E src tgt)) := by
  intro Q hQ σ τ ρ h hρ
  rcases ρ with v | e
  · simp only [BasedComplex.oneDim.aw, of_apply] at h
    split_ifs at h with h₁ h₂
    · exact ⟨h₁ ▸ hρ, h₂ ▸ hρ⟩
    all_goals simp at h
  · have hs : Q (.inl (src e)) := hQ _ _ (by simp [hloop e]) hρ
    have ht : Q (.inl (tgt e)) := hQ _ _ (by simp [(hloop e).symm]) hρ
    simp only [BasedComplex.oneDim.aw, of_apply] at h
    split_ifs at h with h₁ h₂ h₃ h₄ h₃ h₄ <;> simp_all

variable {z : (BasedComplex.oneDim V E src tgt).X → ℚ}

theorem oneDim.aw_mulVec (h₀ : ∀ v, z (.inl v) = 0) (σ τ : (BasedComplex.oneDim V E src tgt).X) :
    ((BasedComplex.oneDim.aw : Diagonal (BasedComplex.oneDim V E src tgt)).f *ᵥ z) (σ, τ) = match σ, τ with
      | .inl v, .inr e => if v = src e then z (.inr e) else 0
      | .inr e, .inl v => if v = tgt e then z (.inr e) else 0
      | _, _ => 0 := by
  rcases σ with a | a <;> rcases τ with b | b <;>
    simp [mulVec, dotProduct, BasedComplex.oneDim.aw, Fintype.sum_sum_type, h₀]
  rw [Finset.sum_eq_single b (fun x _ hx ↦ by simp [Ne.symm hx]) (by simp)]
  simp

theorem IsCycle.oneDim_inl {z : (BasedComplex.oneDim V E src tgt).X → ℚ} (hz : BasedComplex.IsCycle (BasedComplex.oneDim V E src tgt) 1 z) (v : V) :
    z (.inl v) = 0 :=
  by_contra fun h ↦ by simpa using hz.deg _ h

theorem oneDim.cap_f (hz : BasedComplex.IsCycle (BasedComplex.oneDim V E src tgt) 1 z) (σ τ : (BasedComplex.oneDim V E src tgt).X) :
    (BasedComplex.cap dimLE_oneDim BasedComplex.oneDim.aw hz).f σ τ = match σ, τ with
      | .inl v, .inr e => if v = src e then z (.inr e) else 0
      | .inr e, .inl v => if v = tgt e then z (.inr e) else 0
      | _, _ => 0 :=
  BasedComplex.oneDim.aw_mulVec hz.oneDim_inl σ τ

protected def oneDim.flip (hz : BasedComplex.IsCycle (BasedComplex.oneDim V E src tgt) 1 z) :
    BasedComplex.Htpy (BasedComplex.cap dimLE_oneDim BasedComplex.oneDim.aw hz)
      (BasedComplex.transpose dimLE_oneDim dimLE_oneDim (BasedComplex.cap dimLE_oneDim BasedComplex.oneDim.aw hz)) where
  h := Matrix.of fun σ τ ↦ match σ, τ with
    | .inr e, .inr e' => if e = e' then -z (.inr e) else 0
    | _, _ => 0
  deg1 := by
    rintro (a | a) (b | b) h <;> simp at h
    · obtain rfl := h.1; rfl
  eq := by
    ext σ τ
    rw [Matrix.sub_apply, transpose_f_apply, BasedComplex.oneDim.cap_f, BasedComplex.oneDim.cap_f]
    rcases σ with a | a <;> rcases τ with b | b <;>
      simp [mul_apply, Fintype.sum_sum_type, BasedComplex.sgn, diagonal_apply]
    all_goals split_ifs <;> simp_all

end Graph

section Circle

variable (m : ℕ) [NeZero m]

theorem sum_ite_eq_add_one (a : Fin m) (f : Fin m → ℚ) :
    ∑ x, (if a = x + 1 then f x else 0) = f (a - 1) := by
  rw [Finset.sum_eq_single (a - 1)
    (fun x _ hx ↦ if_neg fun h ↦ hx (by rw [h, add_sub_cancel_right])) (by simp)]
  simp

protected def circle.z : (BasedComplex.circle m).X → ℚ := Sum.elim 0 1

theorem circle.isCycle_z : BasedComplex.IsCycle (BasedComplex.circle m) 1 (BasedComplex.circle.z m) where
  deg := by rintro (v | e) h <;> simp_all [BasedComplex.circle.z]
  cycle := by
    ext (v | e)
    · have h : ∑ e : Fin m, (if v = e + 1 then (1 : ℚ) else 0) = 1 := by
        rw [Fintype.sum_equiv (Equiv.addRight 1) (fun e ↦ if v = e + 1 then (1 : ℚ) else 0)
          (fun e ↦ if v = e then 1 else 0) fun _ ↦ rfl]
        simp
      simp [mulVec, dotProduct, BasedComplex.circle.z, h]
    · simp [mulVec, dotProduct]

protected abbrev circle.cap : BasedComplex.Hom ((BasedComplex.circle m).dual 1 dimLE_oneDim) (BasedComplex.circle m) :=
  Cubical.BasedComplex.cap dimLE_oneDim BasedComplex.oneDim.aw (BasedComplex.circle.isCycle_z m)

protected def circle.bMat : Matrix (BasedComplex.circle m).X (BasedComplex.circle m).X ℚ := Matrix.of fun σ τ ↦ match σ, τ with
  | .inr e, .inl v => if e = v then 1 else 0
  | .inl v, .inr e => if v = e + 1 then 1 else 0
  | _, _ => 0

protected def circle.capEquiv : BasedComplex.HtpyEquiv ((BasedComplex.circle m).dual 1 dimLE_oneDim) (BasedComplex.circle m) :=
  BasedComplex.HtpyEquiv.ofIso (BasedComplex.circle.cap m) (BasedComplex.circle.bMat m)
    (by rintro (a | a) (b | b) h <;> simp [BasedComplex.circle.bMat] at h <;> rfl)
    (by
      ext (a | a) (b | b) <;>
        simp [mul_apply, Fintype.sum_sum_type, BasedComplex.oneDim.cap_f, BasedComplex.circle.bMat, BasedComplex.circle.z, one_apply,
          sum_ite_eq_add_one])
    (by
      ext (a | a) (b | b) <;>
        simp [mul_apply, Fintype.sum_sum_type, BasedComplex.oneDim.cap_f, BasedComplex.circle.bMat, BasedComplex.circle.z, one_apply]
      exact if_congr eq_comm rfl rfl)

protected def circle.duality : BasedComplex.SymDuality (BasedComplex.circle m) 1 dimLE_oneDim :=
  BasedComplex.SymDuality.ofFlip (BasedComplex.circle.capEquiv m) (BasedComplex.oneDim.flip (BasedComplex.circle.isCycle_z m))

theorem circle.duality_hom : (BasedComplex.circle.duality m).hom = BasedComplex.sym dimLE_oneDim (BasedComplex.circle.cap m) := rfl

theorem circle.duality_inv_f : (BasedComplex.circle.duality m).inv.f = BasedComplex.circle.bMat m := rfl

theorem circle.isCellLocal_duality (hm : 2 ≤ m) : BasedComplex.IsCellLocal (BasedComplex.circle.duality m).hom.f := by
  refine (isCellLocal_cap (BasedComplex.oneDim.isCellular_aw fun e h ↦ ?_) (BasedComplex.circle.isCycle_z m)).sym_f
  have h₁ : (0 : Fin m) = 1 := by simpa using congrArg (· - e) h
  have := congrArg Fin.val h₁
  rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega)] at this
  omega

theorem circle.aug_duality (τ : (BasedComplex.circle m).X) :
    ∑ σ, (BasedComplex.circle m).aug σ * (BasedComplex.circle.duality m).hom.f σ τ = BasedComplex.circle.z m τ :=
  aug_sym_cap dimLE_oneDim BasedComplex.oneDim.isLeftCounital_aw BasedComplex.oneDim.isRightCounital_aw
    (BasedComplex.circle.isCycle_z m) τ

end Circle

section Interval

theorem sum_ite_succ_eq {n : ℕ} (j : Fin (n + 1)) (f : Fin n → ℚ) :
    ∑ i : Fin n, (if j = i.succ then f i else 0) = if h : j = 0 then 0 else f (j.pred h) := by
  cases j using Fin.cases with
  | zero => simp [(Fin.succ_ne_zero _).symm]
  | succ a => simp [Fin.succ_inj]

theorem sum_ite_castSucc_eq {n : ℕ} (j : Fin (n + 1)) (f : Fin n → ℚ) :
    ∑ i : Fin n, (if j = i.castSucc then f i else 0) =
      if h : j = Fin.last n then 0 else f (j.castPred h) := by
  cases j using Fin.lastCases with
  | last => simp [(Fin.castSucc_ne_last _).symm]
  | cast a => simp [Fin.castSucc_inj, (Fin.castSucc_ne_last a)]

variable (m : ℕ)

protected def interval.IsEnd (σ : (BasedComplex.interval (m + 1)).X) : Prop :=
  σ = .inl 0 ∨ σ = .inl (Fin.last (m + 1))

protected instance : DecidablePred (BasedComplex.interval.IsEnd m) := fun _ ↦ instDecidableOr

theorem interval.isSub_isEnd : (BasedComplex.interval (m + 1)).IsSub (BasedComplex.interval.IsEnd m) := by
  intro σ τ h hτ
  rcases hτ with rfl | rfl <;> rcases σ with _ | _ <;> simp at h

protected abbrev interval.rel : Cubical.BasedComplex :=
  (BasedComplex.interval (m + 1)).restrict (fun σ ↦ ¬BasedComplex.interval.IsEnd m σ)
    (BasedComplex.interval.isSub_isEnd m).isLocallyClosed_compl

theorem interval.dimLE_rel : (BasedComplex.interval.rel m).DimLE 1 := dimLE_oneDim.restrict _ _

protected def interval.z : (BasedComplex.interval (m + 1)).X → ℚ := Sum.elim 0 1

theorem interval.d_z_supp (σ : (BasedComplex.interval (m + 1)).X)
    (h : ((BasedComplex.interval (m + 1)).d *ᵥ BasedComplex.interval.z m) σ ≠ 0) : BasedComplex.interval.IsEnd m σ := by
  rcases σ with v | e
  · by_contra hv
    simp only [BasedComplex.interval.IsEnd, not_or, Sum.inl.injEq] at hv
    apply h
    have h₁ := sum_ite_succ_eq v (fun _ ↦ (1 : ℚ))
    have h₂ := sum_ite_castSucc_eq v (fun _ ↦ (1 : ℚ))
    rw [dif_neg hv.1] at h₁
    rw [dif_neg hv.2] at h₂
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, BasedComplex.interval.z, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, Pi.one_apply, mul_zero, mul_one, Finset.sum_const_zero, zero_add, of_apply,
      Finset.sum_sub_distrib, h₁, h₂, sub_self]
  · simp [mulVec, dotProduct] at h

protected def interval.capRel : BasedComplex.Hom ((BasedComplex.interval.rel m).dual 1 (BasedComplex.interval.dimLE_rel m)) (BasedComplex.interval (m + 1)) :=
  relCap dimLE_oneDim BasedComplex.oneDim.aw (BasedComplex.oneDim.isCellular_aw fun _ ↦ Fin.castSucc_lt_succ.ne)
    (BasedComplex.interval.isSub_isEnd m) (z := BasedComplex.interval.z m)
    (by rintro (v | e) h <;> simp_all [BasedComplex.interval.z]) (BasedComplex.interval.d_z_supp m)

theorem interval.capRel_f (σ : (BasedComplex.interval (m + 1)).X) (τ : (BasedComplex.interval.rel m).X) :
    (BasedComplex.interval.capRel m).f σ τ = match σ, τ.1 with
      | .inl v, .inr e => if v = e.castSucc then 1 else 0
      | .inr e, .inl v => if v = e.succ then 1 else 0
      | _, _ => 0 := by
  rw [BasedComplex.interval.capRel, relCap_f_apply, BasedComplex.oneDim.aw_mulVec (fun _ ↦ rfl)]
  rcases σ with a | a <;> rcases τ with ⟨b | b, hb⟩ <;> rfl

protected def interval.g : BasedComplex.Hom (BasedComplex.interval (m + 1)) ((BasedComplex.interval.rel m).dual 1 (BasedComplex.interval.dimLE_rel m)) where
  f := Matrix.of fun τ σ ↦ if τ.1 = .inr 0 then (BasedComplex.interval (m + 1)).aug σ else 0
  deg0 τ σ h := by
    simp only [of_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at h
    obtain ⟨h₁, h₂⟩ := h
    have : (BasedComplex.interval (m + 1)).deg σ = 0 := by by_contra h₀; simp [BasedComplex.aug, h₀] at h₂
    change ((1 - (BasedComplex.interval (m + 1)).deg τ.1 : ℕ) : ℤ) = ((BasedComplex.interval (m + 1)).deg σ : ℤ) + 0
    rw [h₁, this]; rfl
  comm := by
    ext τ σ
    rw [mul_apply, mul_apply, Finset.sum_eq_zero]
    · by_cases h : (τ : (BasedComplex.interval (m + 1)).X) = .inr 0
      · simp only [of_apply, h, ite_true]
        exact (isAugmented_oneDim _ _ _ _ σ).symm
      · simp [h]
    · intro κ _
      rw [dual_d_apply]
      simp only [of_apply, mul_ite, mul_zero]
      split_ifs with h
      · simp [h]
      · rfl

theorem interval.capRel_mul_g :
    (BasedComplex.interval.capRel m).f * (BasedComplex.interval.g m).f = (BasedComplex.interval (m + 1)).augAt (.inl 0) := by
  ext σ σ'
  rw [mul_apply, Finset.sum_eq_single (⟨.inr 0, by simp [BasedComplex.interval.IsEnd]⟩ : (BasedComplex.interval.rel m).X)
    (fun κ _ hκ ↦ by
      simp only [BasedComplex.interval.g, of_apply, mul_ite, mul_zero]
      exact if_neg fun h ↦ hκ (Subtype.ext h)) (by simp)]
  rcases σ with a | a <;> by_cases ha : a = 0 <;> simp [BasedComplex.interval.capRel_f, BasedComplex.interval.g, augAt, ha]

private def interval.kFull : Matrix (BasedComplex.interval (m + 1)).X (BasedComplex.interval (m + 1)).X ℚ :=
  Matrix.of fun τ σ ↦ match τ, σ with
    | .inl j, .inr i => if 0 < (j : ℕ) ∧ (j : ℕ) ≤ i then -1 else 0
    | _, _ => 0

theorem interval.kFull_ne_zero {τ σ : (BasedComplex.interval (m + 1)).X} (h : BasedComplex.interval.kFull m τ σ ≠ 0) :
    ∃ j i, τ = .inl j ∧ σ = .inr i ∧ 0 < (j : ℕ) ∧ (j : ℕ) ≤ i := by
  rcases τ with j | j <;> rcases σ with i | i <;> simp [BasedComplex.interval.kFull] at h
  exact ⟨j, i, rfl, rfl, h⟩

theorem interval.not_isEnd_of_kFull {τ σ : (BasedComplex.interval (m + 1)).X}
    (h : BasedComplex.interval.kFull m τ σ ≠ 0) : ¬BasedComplex.interval.IsEnd m τ ∧ ¬BasedComplex.interval.IsEnd m σ := by
  obtain ⟨j, i, rfl, rfl, h₁, h₂⟩ := BasedComplex.interval.kFull_ne_zero m h
  refine ⟨?_, by simp [BasedComplex.interval.IsEnd]⟩
  rintro (h | h) <;> simp only [Sum.inl.injEq, Fin.ext_iff, Fin.val_zero, Fin.val_last] at h
  · omega
  · have := i.2; omega

protected def interval.relDuality :
    BasedComplex.HtpyEquiv ((BasedComplex.interval.rel m).dual 1 (BasedComplex.interval.dimLE_rel m)) (BasedComplex.interval (m + 1)) where
  hom := BasedComplex.interval.capRel m
  inv := BasedComplex.interval.g m
  homInv :=
    { h := (BasedComplex.interval.kFull m).submatrix Subtype.val Subtype.val
      deg1 := by
        intro τ σ h
        obtain ⟨j, i, h₁, h₂, -⟩ := BasedComplex.interval.kFull_ne_zero m h
        change ((1 - (BasedComplex.interval (m + 1)).deg τ.1 : ℕ) : ℤ) =
          ((1 - (BasedComplex.interval (m + 1)).deg σ.1 : ℕ) : ℤ) + 1
        rw [h₁, h₂]; rfl
      eq := by
        ext ⟨τ, hτ⟩ ⟨σ, hσ⟩
        have e₃ : ((BasedComplex.interval.g m).comp (BasedComplex.interval.capRel m)).f ⟨τ, hτ⟩ ⟨σ, hσ⟩ =
            if τ = .inr 0 then BasedComplex.interval.z m σ else 0 := by
          simp only [BasedComplex.Hom.comp_f, mul_apply, BasedComplex.interval.g, of_apply, ite_mul, zero_mul]
          split_ifs
          · exact sum_aug_mulVec BasedComplex.oneDim.isLeftCounital_aw (BasedComplex.interval.z m) σ
          · simp
        rw [Matrix.sub_apply, Matrix.add_apply, e₃, BasedComplex.Hom.id_f, restrict_dual_d dimLE_oneDim,
          mul_submatrix_apply, mul_submatrix_apply]
        rotate_left
        · exact fun κ h ↦ (BasedComplex.interval.not_isEnd_of_kFull m (left_ne_zero_of_mul h)).2
        · exact fun κ h ↦ (BasedComplex.interval.not_isEnd_of_kFull m (right_ne_zero_of_mul h)).1
        simp only [BasedComplex.interval.IsEnd, not_or] at hτ hσ
        simp only [mul_apply]
        rcases τ with j | e <;> rcases σ with j' | i <;>
          simp [Fintype.sum_sum_type, BasedComplex.interval.kFull, BasedComplex.interval.z, one_apply, BasedComplex.sgn, mul_diagonal]
        · simp only [Sum.inl.injEq] at hτ hσ
          have hsum : ∀ x : Fin (m + 1), (if 0 < j ∧ (j : ℕ) ≤ x then
              (if j' = x.castSucc then (1 : ℚ) else 0) - (if j' = x.succ then 1 else 0) else 0) =
              (if j' = x.castSucc then (if 0 < j ∧ (j : ℕ) ≤ x then 1 else 0) else 0) -
                (if j' = x.succ then (if 0 < j ∧ (j : ℕ) ≤ x then 1 else 0) else 0) :=
            fun x ↦ by split_ifs <;> simp
          rw [Finset.sum_congr rfl fun x _ ↦ hsum x, Finset.sum_sub_distrib, sum_ite_castSucc_eq,
            sum_ite_succ_eq, dif_neg hσ.2, dif_neg hσ.1]
          have h₁ : (j : ℕ) ≠ 0 := fun h ↦ hτ.1 (Fin.ext h)
          have h₂ : (j' : ℕ) ≠ 0 := fun h ↦ hσ.1 (Fin.ext h)
          simp only [Fin.coe_castPred, Fin.val_pred, Fin.lt_def, Fin.ext_iff, Fin.val_zero]
          split_ifs <;> first | (exfalso; omega) | norm_num
        · have hsum : ∀ x : Fin (m + 1 + 1), (if 0 < x ∧ (x : ℕ) ≤ i then
              (if x = e.castSucc then (1 : ℚ) else 0) - (if x = e.succ then 1 else 0) else 0) =
              (if x = e.castSucc then (if 0 < x ∧ (x : ℕ) ≤ i then 1 else 0) else 0) -
                (if x = e.succ then (if 0 < x ∧ (x : ℕ) ≤ i then 1 else 0) else 0) :=
            fun x ↦ by split_ifs <;> simp_all
          rw [Finset.sum_congr rfl fun x _ ↦ hsum x, Finset.sum_sub_distrib, Finset.sum_ite_eq',
            Finset.sum_ite_eq', if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]
          simp only [Fin.val_castSucc, Fin.val_succ, Fin.lt_def, Fin.ext_iff, Fin.val_zero]
          split_ifs <;> first | (exfalso; omega) | norm_num }
  invHom :=
    { h := -(BasedComplex.interval.contraction (m + 1)).s
      deg1 := (BasedComplex.interval.contraction (m + 1)).deg1.neg
      eq := by
        rw [BasedComplex.Hom.comp_f, BasedComplex.interval.capRel_mul_g, BasedComplex.Hom.id_f, Matrix.mul_neg, Matrix.neg_mul, ← neg_add,
          (BasedComplex.interval.contraction (m + 1)).eq, neg_sub]
        rfl }

theorem interval.relDuality_hom : (BasedComplex.interval.relDuality m).hom = BasedComplex.interval.capRel m := rfl

protected def interval.absDuality :
    BasedComplex.HtpyEquiv ((BasedComplex.interval (m + 1)).dual 1 dimLE_oneDim) (BasedComplex.interval.rel m) :=
  (BasedComplex.interval.relDuality m).transpose (BasedComplex.interval.dimLE_rel m) dimLE_oneDim

theorem interval.absDuality_hom_f (σ : (BasedComplex.interval.rel m).X) (τ : (BasedComplex.interval (m + 1)).X) :
    (BasedComplex.interval.absDuality m).hom.f σ τ = (BasedComplex.interval.capRel m).f τ σ := by
  rw [BasedComplex.interval.absDuality, BasedComplex.HtpyEquiv.transpose_hom, transpose_f_apply]
  norm_num
  rfl

end Interval

protected abbrev CPcell : Cubical.BasedComplex where
  X := Fin 3
  deg i := 2 * i
  d := 0
  d_deg _ _ h := (h rfl).elim
  d_d := by simp

theorem CPcell.dimLE : BasedComplex.CPcell.DimLE 4 := fun i ↦ by
  have := i.2; change 2 * (i : ℕ) ≤ 4; omega

private def CPcell.diag : Diagonal BasedComplex.CPcell where
  f := Matrix.of fun p k ↦ if (p.1 : ℕ) + p.2 = k then 1 else 0
  deg0 p k h := by
    simp only [of_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h
    change ((2 * (p.1 : ℕ) + 2 * (p.2 : ℕ) : ℕ) : ℤ) = ((2 * (k : ℕ) : ℕ) : ℤ) + 0
    omega
  comm := by
    rw [tensor_d]
    simp [BasedComplex.CPcell]

protected def CPcell.z : BasedComplex.CPcell.X → ℚ := fun k ↦ if k = 2 then 1 else 0

theorem CPcell.isCycle_z : BasedComplex.IsCycle BasedComplex.CPcell 4 BasedComplex.CPcell.z where
  deg k h := by
    have : k = 2 := by by_contra h'; simp [BasedComplex.CPcell.z, h'] at h
    subst this; rfl
  cycle := by simp [BasedComplex.CPcell]

protected def CPcell.φ : BasedComplex.Hom (BasedComplex.CPcell.dual 4 BasedComplex.CPcell.dimLE) BasedComplex.CPcell :=
  BasedComplex.cap BasedComplex.CPcell.dimLE BasedComplex.CPcell.diag BasedComplex.CPcell.isCycle_z

theorem CPcell.φ_f (i j : BasedComplex.CPcell.X) : BasedComplex.CPcell.φ.f i j = if (i : ℕ) + j = 2 then 1 else 0 := by
  rw [BasedComplex.CPcell.φ, cap_f_apply, Finset.sum_eq_single (2 : Fin 3) (fun k _ hk ↦ by simp [BasedComplex.CPcell.z, hk])
    (by simp)]
  simp [BasedComplex.CPcell.diag, BasedComplex.CPcell.z]

theorem CPcell.φ_mul_φ : BasedComplex.CPcell.φ.f * BasedComplex.CPcell.φ.f = 1 := by
  ext i j
  simp only [mul_apply, BasedComplex.CPcell.φ_f, Fin.sum_univ_three, one_apply]
  fin_cases i <;> fin_cases j <;> simp

theorem CPcell.isSymm_φ : BasedComplex.IsSymm BasedComplex.CPcell.dimLE BasedComplex.CPcell.φ := by
  rw [isSymm_iff]
  intro i j
  rw [BasedComplex.CPcell.φ_f, BasedComplex.CPcell.φ_f, show BasedComplex.CPcell.deg i = 2 * (i : ℕ) from rfl, pow_mul]
  norm_num [add_comm]

protected def CPcell.duality : BasedComplex.SymDuality BasedComplex.CPcell 4 BasedComplex.CPcell.dimLE where
  toHtpyEquiv := BasedComplex.HtpyEquiv.ofIso BasedComplex.CPcell.φ BasedComplex.CPcell.φ.f
    (fun i j h ↦ by
      have h' := BasedComplex.CPcell.φ.deg0 i j h
      change ((2 * (i : ℕ) : ℕ) : ℤ) = ((4 - 2 * (j : ℕ) : ℕ) : ℤ) + 0 at h'
      change ((4 - 2 * (i : ℕ) : ℕ) : ℤ) = ((2 * (j : ℕ) : ℕ) : ℤ) + 0
      have := i.2; have := j.2; omega)
    BasedComplex.CPcell.φ_mul_φ BasedComplex.CPcell.φ_mul_φ
  symm := BasedComplex.CPcell.isSymm_φ

theorem CPcell.duality_hom : BasedComplex.CPcell.duality.hom = BasedComplex.CPcell.φ := rfl

theorem CPcell.aug_φ (τ : BasedComplex.CPcell.X) : ∑ σ, BasedComplex.CPcell.aug σ * BasedComplex.CPcell.φ.f σ τ = BasedComplex.CPcell.z τ := by
  simp only [BasedComplex.CPcell.φ_f, Fin.sum_univ_three, BasedComplex.CPcell.z, BasedComplex.aug]
  fin_cases τ <;> simp

theorem CPcell.middleForm_eq : BasedComplex.middleForm BasedComplex.CPcell.φ.f 2 = 1 := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  change 2 * (i : ℕ) = 2 at hi
  change 2 * (j : ℕ) = 2 at hj
  have hi' : i = 1 := Fin.ext (by simp; omega)
  have hj' : j = 1 := Fin.ext (by simp; omega)
  subst hi' hj'
  simp [BasedComplex.middleForm, BasedComplex.CPcell.φ_f]

theorem ratSignature_toBilin'_one (ι : Type) [Fintype ι] [DecidableEq ι] :
    HSFormal.ratSignature (Matrix.toBilin' (1 : Matrix ι ι ℚ)) = Fintype.card ι := by
  set B := (Pi.basisFun ℚ ι).baseChange ℝ
  set bc := LinearMap.BilinForm.baseChange ℝ (Matrix.toBilin' (1 : Matrix ι ι ℚ))
  have hM : LinearMap.BilinForm.toMatrix B bc = 1 := by
    ext i j
    simp [LinearMap.BilinForm.toMatrix_apply, B, bc, one_apply, Matrix.toBilin'_apply',
      Algebra.smul_def]
  have hb : ∀ x, bc x x = ∑ i, B.repr x i * B.repr x i := fun x ↦ by
    rw [← Matrix.toBilin_toMatrix B bc, hM]
    simp [Matrix.toBilin_apply, one_apply]
  have hpos : PosDefOn bc ⊤ := fun x _ hx ↦ by
    rw [hb]
    obtain ⟨i, hi⟩ : ∃ i, B.repr x i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hx (B.repr.injective (Finsupp.ext fun i ↦ by simp [h i]))
    exact lt_of_lt_of_le (mul_self_pos.mpr hi)
      (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (B.repr x j)) (Finset.mem_univ i))
  have h₁ : posIndex bc = Fintype.card ι := by
    rw [posIndex_eq_finrank isCompl_top_bot hpos
      (fun x hx hx' ↦ (hx' ((Submodule.mem_bot ℝ).mp hx)).elim), finrank_top,
      Module.finrank_eq_card_basis B]
  have h₂ : posIndex (-bc) = 0 := by
    rw [posIndex_eq_finrank isCompl_bot_top
      (fun x hx hx' ↦ (hx' ((Submodule.mem_bot ℝ).mp hx)).elim)
      (fun v hv hv₀ ↦ by simpa using hpos v hv hv₀), finrank_bot]
  simp [HSFormal.ratSignature, signature, h₁, h₂, bc]

theorem CPcell.ratSignature_middleForm :
    HSFormal.ratSignature (Matrix.toBilin' (BasedComplex.middleForm BasedComplex.CPcell.φ.f 2)) = 1 := by
  rw [BasedComplex.CPcell.middleForm_eq, ratSignature_toBilin'_one]
  rfl

end BasedComplex

end HSFormal.Cubical

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.AsymptoticRelabel
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

namespace HSFormal

open Filter Matrix CategoryTheory CategoryTheory.Limits Metric
open scoped Classical ENNReal Topology

universe u v

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  {π : ∀ i, G i →* H} {X : Type u} [MulAction H X] [PseudoEMetricSpace X]
  {Y : Type v} [MulAction H Y] [PseudoEMetricSpace Y]

theorem prop_one_le {A Z : Type*} [DecidableEq A] [PseudoEMetricSpace Z] (ℓ ℓ' : A → Z)
    {r : ℝ≥0∞} (h : ∀ a, edist (ℓ' a) (ℓ a) ≤ r) : HSFormal.prop (1 : Matrix A A ℚ) ℓ ℓ' ≤ r :=
  prop_le_iff.mpr fun b a hba ↦ by
    obtain rfl : b = a := by
      by_contra hne
      exact hba (one_apply_ne hne)
    exact h b

namespace AsymptoticObject

variable (j : Y → X)

protected def push (M : HSFormal.AsymptoticObject π Y) : HSFormal.AsymptoticObject π X :=
  ⟨M.rank, fun i k ↦ j (M.label i k)⟩

variable {j} (hj : Isometry j) (hjeq : ∀ (h : H) (y : Y), j (h • y) = h • j y)
include hjeq

omit [∀ i, Fintype (G i)] [PseudoEMetricSpace X] [PseudoEMetricSpace Y] in
theorem fullLabel_push (M : HSFormal.AsymptoticObject π Y) (i : ℕ) (b : Fin ((M.push j).rank i) × G i) :
    (M.push j).fullLabel i b = j (M.fullLabel i b) := by
  simp [AsymptoticObject.fullLabel, AsymptoticObject.push, hjeq]

include hj in
omit [∀ i, Fintype (G i)] in
theorem propSeq_push {M N : HSFormal.AsymptoticObject π Y} (f : AsymptoticObject.Family M N) :
    AsymptoticObject.propSeq (M.push j) (N.push j) f = AsymptoticObject.propSeq M N f := by
  funext i
  simp only [AsymptoticObject.propSeq, HSFormal.prop, fullLabel_push hjeq, hj.edist_eq]
  rfl

theorem tendsto_propSeq_push (hj : UniformContinuous j) {M N : HSFormal.AsymptoticObject π Y}
    (f : M ⟶ N) : Tendsto (AsymptoticObject.propSeq (M.push j) (N.push j) f.1) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hjδ⟩ := EMetric.uniformContinuous_iff.mp hj ε hε
  filter_upwards [(tendsto_order.1 (tendsto_propSeq f)).2 δ hδ] with i hi
  refine prop_le_iff.mpr fun c a hca ↦ ?_
  rw [fullLabel_push hjeq, fullLabel_push hjeq]
  exact (hjδ ((edist_le_prop hca).trans_lt hi)).le

protected def pushFunctor (hj : UniformContinuous j) : HSFormal.AsymptoticObject π Y ⥤ HSFormal.AsymptoticObject π X where
  obj M := M.push j
  map {M N} f := show M.push j ⟶ N.push j from
    ⟨f.1, (⟨equivariant f, tendsto_propSeq_push hjeq hj f⟩ :
      AsymptoticObject.IsControlled (M.push j) (N.push j) f.1)⟩

omit [∀ i, Fintype (G i)] [PseudoEMetricSpace Y] in
theorem isSupported_push (M : HSFormal.AsymptoticObject π Y) : (M.push j).IsSupported (Set.range j) :=
  tendsto_zero_of_forall_eq_zero fun i ↦ le_antisymm (iSup_le fun b ↦ by
    rw [fullLabel_push hjeq]
    exact (infEDist_zero_of_mem (Set.mem_range_self _)).le) bot_le

end AsymptoticObject

open AsymptoticObject

namespace AsymptoticCategory

variable {j : Y → X} (hjeq : ∀ (h : H) (y : Y), j (h • y) = h • j y)

protected def pushTail (hj : UniformContinuous j) : HSFormal.AsymptoticCategory π Y ⥤ HSFormal.AsymptoticCategory π X :=
  CategoryTheory.Quotient.lift _ (AsymptoticObject.pushFunctor hjeq hj ⋙ AsymptoticCategory.functor) fun _ _ _ _ h ↦
    (functor_map_eq_iff _ _).mpr h

theorem pushTail_transpose (hj : UniformContinuous j) {A B : HSFormal.AsymptoticCategory π Y}
    (φ : A ⟶ B) : (AsymptoticCategory.pushTail hjeq hj).map (AsymptoticCategory.transpose φ) = AsymptoticCategory.transpose ((AsymptoticCategory.pushTail hjeq hj).map φ) := by
  obtain ⟨f, rfl⟩ := exists_rep φ
  rfl

variable (hj : Isometry j) {T : Set X} (hT : Set.range j = T)

protected def relabelFunctor : HSFormal.AsymptoticCategory π Y ⥤ AsymptoticCategory.SupportCategory π T :=
  ObjectProperty.lift _ (AsymptoticCategory.pushTail hjeq hj.uniformContinuous) fun A ↦ hT ▸ isSupported_push hjeq A.as

theorem relabelFunctor_isEquivalence [IsIsometricSMul H X] [CompactSpace Y] [Nonempty Y] :
    (AsymptoticCategory.relabelFunctor (π := π) hjeq hj hT).IsEquivalence := by
  subst hT
  exact { faithful := ⟨fun {A B} φ ψ h ↦ by
    obtain ⟨f, rfl⟩ := exists_rep φ
    obtain ⟨g, rfl⟩ := exists_rep ψ
    have h' := congrArg InducedCategory.Hom.hom h
    change AsymptoticCategory.functor.map ((AsymptoticObject.pushFunctor hjeq hj.uniformContinuous).map f) =
      AsymptoticCategory.functor.map ((AsymptoticObject.pushFunctor hjeq hj.uniformContinuous).map g) at h'
    rw [functor_map_eq_iff] at h' ⊢
    exact h'⟩
          full := ⟨fun {A B} φ ↦ by
    obtain ⟨f, hf⟩ := exists_rep φ.hom
    refine ⟨AsymptoticCategory.functor.map ⟨f.1, ⟨equivariant f, ?_⟩⟩, ?_⟩
    · exact (congrArg (fun s => Tendsto s atTop (𝓝 0))
        (propSeq_push hj hjeq (M := A.as) (N := B.as) f.1)).mp (tendsto_propSeq f)
    · ext1
      exact hf⟩
          essSurj := ⟨fun O ↦ by
    set N := O.obj.as
    have hK : IsCompact (Set.range j) := isCompact_range hj.continuous
    choose z hz hzeq using fun x : X ↦ hK.exists_infEDist_eq_edist (Set.range_nonempty j) x
    choose y hy using hz
    let M : HSFormal.AsymptoticObject π Y := ⟨N.rank, fun i k ↦ y (N.label i k)⟩
    have hbound : ∀ i (b : Fin (N.rank i) × G i),
        edist (N.fullLabel i b) ((M.push j).fullLabel i b) ≤ N.supportDist (Set.range j) i := by
      intro i b
      have : (M.push j).fullLabel i b = π i b.2 • j (y (N.label i b.1)) := rfl
      rw [this, AsymptoticObject.fullLabel, edist_smul_left, hy, ← hzeq, ← fullLabel_one N i b.1]
      exact infEDist_le_supportDist i _
    let u : M.push j ⟶ N := ⟨fun i ↦ (1 : Matrix (Fin (N.rank i) × G i) (Fin (N.rank i) × G i) ℚ),
      ⟨fun _ ↦ HSFormal.IsEquivariant.one, tendsto_zero_of_le O.property fun i ↦
        prop_one_le _ _ fun b ↦ hbound i b⟩⟩
    let w : N ⟶ M.push j := ⟨fun i ↦ (1 : Matrix (Fin (N.rank i) × G i) (Fin (N.rank i) × G i) ℚ),
      ⟨fun _ ↦ HSFormal.IsEquivariant.one, tendsto_zero_of_le O.property fun i ↦
        prop_one_le _ _ fun b ↦ (edist_comm _ _).trans_le (hbound i b)⟩⟩
    refine ⟨AsymptoticCategory.functor.obj M, ⟨ObjectProperty.isoMk _ (AsymptoticCategory.functor.mapIso
      { hom := u, inv := w, hom_inv_id := ?_, inv_hom_id := ?_ })⟩⟩ <;>
      exact hom_ext fun i ↦ Matrix.one_mul 1⟩ }

theorem relabelFunctor_subtype_isEquivalence [IsIsometricSMul H X] [CompactSpace X]
    (S : SubMulAction H X) (hS : IsClosed (S : Set X)) [Nonempty S] :
    (AsymptoticCategory.relabelFunctor (π := π) (j := ((↑) : S → X)) (fun h y ↦ SubMulAction.val_smul h y)
      (fun _ _ ↦ rfl) Subtype.range_coe).IsEquivalence := by
  haveI : CompactSpace S := isCompact_iff_compactSpace.mp hS.isCompact
  exact relabelFunctor_isEquivalence _ _ _

end AsymptoticCategory

end HSFormal
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H2_R1

def H1 : Prop := OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.NewmanPrimeOrder → OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.PointwisePeriodicIsPeriodic

def H2 : Prop := OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.PointwisePeriodicIsPeriodic → Nonempty OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.LowerLTheory → OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.PadicExclusion

theorem main : H1 → H2 → OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1.H2 := fun h1 h2 hL hNew ↦ h2 (h1 hNew) hL

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H2_R1
