import OMAReductions.R_RiemannZetaValues_irrational_nine_R2_H2_R1_H1_R1_H3_R1

/-!
-- Source: https://github.com/openai/math/tree/0a7d702/lean/OAI/NumberTheory/Transcendence
-- Credit: OpenAI (openai/math, commit 0a7d702, Apache License 2.0)
Adapted under Apache License 2.0 into a shallow 4-ary reduction tree (<= 4 levels below H1).
-/

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Diophantine.Defs ===
section
section
namespace OAI.NumberTheory.Transcendence.Arith
open MvPolynomial
section Fixed
variable {K : Type*} [NormedField K] [CharZero K]
public def HasFiniteMeasure {ι : Type*} (x : ι → K) : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ f : MvPolynomial ι (algebraicClosure ℚ K),
    f.totalDegree ≤ d → jointDegree f.coeff ≤ d → aeval x f ≠ 0 →
    (2:ℝ) ^ (-C * (1 + affineHeight f.coeff / Real.log 2)) ≤ ‖aeval x f‖
public def FiniteDiophantineType (s : Set K) : Prop :=
  ∀ (ι : Type) [Finite ι] (x : ι → K), (∀ i, x i ∈ s) → HasFiniteMeasure x
end Fixed
variable {ι : Type*}
public def HasQuasiMeasure (x : ι → ℂ) : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, 2 ≤ C ∧ ∀ f : MvPolynomial ι qbar,
    f.totalDegree ≤ d → aeval x f ≠ 0 →
    (2:ℝ) ^ (-((2:ℝ) ^ (C *
      Real.logb 2 (2 + (jointDegree f.coeff : ℝ) + affineHeight f.coeff / Real.log 2) ^ C))) ≤
      ‖aeval x f‖
public def QuasiDiophantineType (s : Set ℂ) : Prop :=
  ∀ (ι : Type) [Finite ι] (x : ι → ℂ), (∀ i, x i ∈ s) → HasQuasiMeasure x
public def HasGrowingMeasure (x : ι → ℂ) : Prop :=
  ∃ C : ℝ, ∀ J : ℝ, 2 ≤ J → ∀ f : MvPolynomial ι ℤ,
    (f.totalDegree : ℝ) ≤ J → (∀ i, ‖f.coeff i‖ ≤ (2:ℝ)^J) → aeval x f ≠ 0 →
    (2:ℝ) ^ (-((2:ℝ) ^ (J ^ C))) ≤ ‖aeval x f‖
public def GrowingDiophantineType (s : Set ℂ) : Prop :=
  ∀ (ι : Type) [Finite ι] (x : ι → ℂ), (∀ i, x i ∈ s) → HasGrowingMeasure x
public def HasHybridMeasure (x : ι → ℂ) : Prop :=
  ∃ C : ℝ, ∀ J : ℝ, 2 ≤ J → ∀ f : MvPolynomial ι qbar,
    (f.totalDegree : ℝ) ≤ J → (jointDegree f.coeff : ℝ) ≤ (2:ℝ)^J →
    affineHeight f.coeff ≤ (2:ℝ)^J → aeval x f ≠ 0 →
    (2:ℝ) ^ (-((2:ℝ) ^ (J ^ C))) ≤ ‖aeval x f‖
public def HybridDiophantineType (s : Set ℂ) : Prop :=
  ∀ (ι : Type) [Finite ι] (x : ι → ℂ), (∀ i, x i ∈ s) → HasHybridMeasure x
public def HasLinearHybridMeasure (x : ι → ℂ) : Prop :=
  ∃ C : ℝ, ∀ J : ℝ, 2 ≤ J → ∀ f : MvPolynomial ι qbar,
    (f.totalDegree : ℝ) ≤ J → (jointDegree f.coeff : ℝ) ≤ (2:ℝ)^J → aeval x f ≠ 0 →
    (2:ℝ) ^ (-((2:ℝ) ^ (J ^ C)) * (1 + affineHeight f.coeff)) ≤ ‖aeval x f‖
public def LinearHybridDiophantineType (s : Set ℂ) : Prop :=
  ∀ (ι : Type) [Finite ι] (x : ι → ℂ), (∀ i, x i ∈ s) → HasLinearHybridMeasure x
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Diophantine.Bounds ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open MvPolynomial
variable {ι : Type*}
public def evalLast (x : ι → ℂ) (f : MvPolynomial (Option ι) qbar) : Polynomial ℂ :=
  aeval (fun i ↦ Option.elim i Polynomial.X (fun j ↦ Polynomial.C (x j))) f
public def RootChoice (x : ι → ℂ) (f : MvPolynomial (Option ι) qbar) (y : ℂ) : Prop :=
  evalLast x f ≠ 0 ∧ (evalLast x f).IsRoot y
public def HasFiniteIntMeasure {K : Type*} [NormedField K] [Algebra ℤ K] (x : ι → K) : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, ((2 : ℕ) : ℝ) ≤ H → ∀ f : MvPolynomial ι ℤ,
    f.totalDegree ≤ d → (∀ i, ‖f.coeff i‖ ≤ H) → aeval x f ≠ 0 →
    H ^ (-C) ≤ ‖aeval x f‖
public def InBox (d e : ℕ) (B : ℝ) (f : MvPolynomial ι qbar) : Prop :=
  f.totalDegree ≤ d ∧
    ∀ i, (minpoly ℚ (f.coeff i)).natDegree ≤ e ∧ height (f.coeff i) ≤ B
public def BoxBound (x : ι → ℂ) (d e : ℕ) (B C : ℝ) : Prop :=
  ∀ f : MvPolynomial ι qbar, InBox d e B f → aeval x f ≠ 0 →
    Real.exp (-C * B) ≤ ‖aeval x f‖ ∧ ‖aeval x f‖ ≤ Real.exp (C * B)
public def HasFiniteBoxMeasure (x : ι → ℂ) : Prop :=
  ∀ d e : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B → BoxBound x d e B C
public def HasFiniteBranchMeasure (x : ι → ℂ) : Prop :=
  ∀ d e s : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B →
    ∀ y : Fin s → ℂ,
      (∀ i : Fin s, ∃ f : MvPolynomial (Option (ι ⊕ Fin i.val)) qbar, InBox d e B f ∧
        RootChoice (Sum.elim x (fun j : Fin i.val ↦ y (Fin.castLE i.isLt.le j))) f (y i)) →
      BoxBound (Sum.elim x y) d e B C
public def HasQuasiUnivariateMeasure (x : ℂ) : Prop :=
  ∃ C : ℝ, 2 ≤ C ∧ ∀ f : Polynomial qbar, Polynomial.aeval x f ≠ 0 →
    -Real.logb 2 ‖Polynomial.aeval x f‖ ≤
      (2 : ℝ) ^ (C * Real.logb 2
        (2 + (f.natDegree : ℝ) + (jointDegree f.coeff : ℝ) +
          affineHeight f.coeff / Real.log 2) ^ C)
public def HasBranchSize (B : ℝ) (f : MvPolynomial ι qbar) : Prop :=
  (f.totalDegree : ℝ) ≤ B ∧ (jointDegree f.coeff : ℝ) ≤ B ∧
    affineHeight f.coeff / Real.log 2 ≤ B
public def HasGrowingBranchMeasure (x : ι → ℂ) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ b : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ J : ℝ, 2 ≤ J →
    ∀ (f : MvPolynomial (ι ⊕ Fin b) qbar), HasBranchSize (J ^ a) f →
      ∀ u : Fin b → ℂ, (∀ i, ∃ g, HasBranchSize (J ^ a) g ∧ RootChoice x g (u i)) →
        aeval (Sum.elim x u) f ≠ 0 →
          (2 : ℝ) ^ (-((2 : ℝ) ^ (J ^ C))) ≤ ‖aeval (Sum.elim x u) f‖
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Diophantine.Transfer ===
section
section
namespace OAI.NumberTheory.Transcendence.Arith
open MvPolynomial
public class FiniteTransfer : Prop where
  hasFiniteMeasure_iff_int {K : Type} [NormedField K] [CharZero K] [Algebra ℤ K]
    {ι : Type} [Finite ι] (x : ι → K) : HasFiniteMeasure x ↔ HasFiniteIntMeasure x
  individual {K : Type} [NormedField K] [CharZero K] {ι : Type} [Finite ι] {x : ι → K}
    (hx : HasFiniteMeasure x) (d e : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 2 ≤ H → ∀ f : MvPolynomial ι (algebraicClosure ℚ K),
      f.totalDegree ≤ d →
      (∀ i, (minpoly ℚ (f.coeff i)).natDegree ≤ e ∧ Real.exp (height (f.coeff i)) ≤ H) →
      aeval x f ≠ 0 → H ^ (-C) ≤ ‖aeval x f‖
  boxes {ι : Type} [Finite ι] {x : ι → ℂ} :
    HasFiniteMeasure x → HasFiniteBoxMeasure x
  finiteBranches {ι : Type} [Finite ι] {x : ι → ℂ} :
    HasFiniteMeasure x → HasFiniteBranchMeasure x
  of_algebraic {K : Type} [NormedField K] [CharZero K]
    {ι κ : Type} [Finite ι] [Finite κ] {x : ι → K} {y : κ → K}
    (hx : HasFiniteMeasure x)
    (h : ∀ j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) (y j)) :
    HasFiniteMeasure y
  adjoin {K : Type} [NormedField K] [CharZero K] {s : Set K} :
    FiniteDiophantineType s → FiniteDiophantineType (IntermediateField.adjoin ℚ s : Set K)
  algebraicClosure {B K : Type} [Field B] [NormedField K] [CharZero K] [Algebra B K]
    {F : IntermediateField B K} :
    FiniteDiophantineType (F : Set K) →
    FiniteDiophantineType (algebraicClosure F K : Set K)
export FiniteTransfer (hasFiniteMeasure_iff_int)
section
variable {K : Type} [NormedField K] [CharZero K]
namespace HasFiniteMeasure
export FiniteTransfer (individual boxes finiteBranches of_algebraic)
lemma fdt_adjoin [FiniteTransfer] {ι : Type} [Finite ι] {x : ι → K}
    (hx : HasFiniteMeasure x) :
    FiniteDiophantineType (IntermediateField.adjoin ℚ (Set.range x) : Set K) := by
  intro κ _ y hy
  exact hx.of_algebraic fun j ↦ isAlgebraic_algebraMap (⟨y j, hy j⟩ : IntermediateField.adjoin ℚ _)
end HasFiniteMeasure
namespace FiniteDiophantineType
export FiniteTransfer (adjoin algebraicClosure)
lemma mono {s t : Set K} (hs : FiniteDiophantineType s) (h : t ⊆ s) :
    FiniteDiophantineType t :=
  fun ι _ x hx ↦ hs ι x (fun i ↦ h (hx i))
end FiniteDiophantineType
end
public class HybridTransfer : Prop where
  of_algebraic {ι κ : Type} [Finite ι] [Finite κ] {x : ι → ℂ} {y : κ → ℂ}
    (hx : HasLinearHybridMeasure x)
    (h : ∀ j, IsAlgebraic (IntermediateField.adjoin qbar (Set.range x)) (y j)) :
    HasLinearHybridMeasure y
  adjoin {s : Set ℂ} : LinearHybridDiophantineType s →
    LinearHybridDiophantineType (IntermediateField.adjoin qbar s : Set ℂ)
  algebraicClosure {F : IntermediateField qbar ℂ} : LinearHybridDiophantineType (F : Set ℂ) →
    LinearHybridDiophantineType (algebraicClosure F ℂ : Set ℂ)
  hasFiniteMeasure {ι : Type} [Finite ι] {x : ι → ℂ} :
    HasLinearHybridMeasure x → HasFiniteMeasure x
  hasHybridMeasure {ι : Type} [Finite ι] {x : ι → ℂ} :
    HasLinearHybridMeasure x → HasHybridMeasure x
  hasQuasiMeasure {ι : Type} [Finite ι] {x : ι → ℂ} :
    HasHybridMeasure x → HasQuasiMeasure x
  hasGrowingMeasure {ι : Type} [Finite ι] {x : ι → ℂ} :
    HasHybridMeasure x → HasGrowingMeasure x
  univariate {x : ℂ} : HasQuasiMeasure (fun _ : Unit ↦ x) → HasQuasiUnivariateMeasure x
namespace HasHybridMeasure
export HybridTransfer (hasQuasiMeasure hasGrowingMeasure)
end HasHybridMeasure
namespace HasQuasiMeasure
export HybridTransfer (univariate)
end HasQuasiMeasure
namespace HasLinearHybridMeasure
export HybridTransfer (of_algebraic hasFiniteMeasure hasHybridMeasure)
variable [HybridTransfer] {ι : Type} [Finite ι] {x : ι → ℂ}
lemma hasGrowingMeasure (hx : HasLinearHybridMeasure x) : HasGrowingMeasure x :=
  hx.hasHybridMeasure.hasGrowingMeasure
lemma hasQuasiMeasure (hx : HasLinearHybridMeasure x) : HasQuasiMeasure x :=
  hx.hasHybridMeasure.hasQuasiMeasure
lemma type_adjoin (hx : HasLinearHybridMeasure x) :
    LinearHybridDiophantineType (IntermediateField.adjoin qbar (Set.range x) : Set ℂ) := by
  intro κ _ y hy
  exact hx.of_algebraic fun j ↦
    isAlgebraic_algebraMap (⟨y j, hy j⟩ : IntermediateField.adjoin qbar _)
end HasLinearHybridMeasure
namespace LinearHybridDiophantineType
export HybridTransfer (adjoin algebraicClosure)
variable {s t : Set ℂ}
lemma mono (hs : LinearHybridDiophantineType s) (h : t ⊆ s) : LinearHybridDiophantineType t :=
  fun ι _ x hx ↦ hs ι x (fun i ↦ h (hx i))
variable [HybridTransfer]
lemma finite (hs : LinearHybridDiophantineType s) : FiniteDiophantineType s :=
  fun ι _ x hx ↦ (hs ι x hx).hasFiniteMeasure
lemma quasi (hs : LinearHybridDiophantineType s) : QuasiDiophantineType s :=
  fun ι _ x hx ↦ (hs ι x hx).hasQuasiMeasure
lemma growing (hs : LinearHybridDiophantineType s) : GrowingDiophantineType s :=
  fun ι _ x hx ↦ (hs ι x hx).hasGrowingMeasure
end LinearHybridDiophantineType
lemma hasGrowingMeasure_iff_pos {ι : Type*} (x : ι → ℂ) :
    HasGrowingMeasure x ↔
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℝ, 2 ≤ J → ∀ f : MvPolynomial ι ℤ,
      (f.totalDegree : ℝ) ≤ J → (∀ i, ‖f.coeff i‖ ≤ (2 : ℝ)^J) → aeval x f ≠ 0 →
      (2 : ℝ) ^ (-((2 : ℝ) ^ (J ^ C))) ≤ ‖aeval x f‖ := by
  refine ⟨?_, fun ⟨C, _, h⟩ ↦ ⟨C, h⟩⟩
  rintro ⟨C, h⟩
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right ..), fun J hJ f hd hb hf ↦
    le_trans ?_ (h J hJ f hd hb hf)⟩
  have : 1 ≤ J := le_trans (by norm_num) hJ
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (Real.rpow_le_rpow_of_exponent_le this (le_max_left ..))))
public def GrowingTransfer : Prop :=
  ∀ {ι : Type} [Finite ι] {x : ι → ℂ}, HasGrowingMeasure x → HasGrowingBranchMeasure x
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.PeriodDefs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] {ι : k →+* ℂ}
public def PiecewiseSmooth (c : ℝ → Sol ι A) : Prop :=
  ContinuousOn c (Set.Icc 0 1) ∧
    ∃ (n : ℕ) (t : ℕ → ℝ), t 0 = 0 ∧ t n = 1 ∧
      ∀ i, i < n → t i < t (i+1) ∧
        ∀ f : A, ContDiffOn ℝ 1 (fun s => c s f) (Set.Icc (t i) (t (i+1)))
public def pullCoeff (c : ℝ → Sol ι A) (e : List (A × A)) (t : ℝ) : ℂ :=
  (e.map fun p => c t p.1 * deriv (fun s => c s p.2) t).sum
public def wordIntegral {ι' : Type*} (w : ι' → ℝ → ℂ) : List ι' → ℝ → ℂ
  | [], _ => 1
  | a :: l, t => ∫ s in (0:ℝ)..t, w a s * wordIntegral w l s
public def periods : Set ℂ :=
  {z | ∃ (A : Type) (_ : CommRing A) (_ : Algebra qbar A) (_ : SmoothCurve qbar A)
    (c : ℝ → Sol (algebraMap qbar ℂ) A),
    PiecewiseSmooth c ∧ (∀ f, c 0 f ∈ qbar) ∧ (∀ f, c 1 f ∈ qbar) ∧
      ∃ l, z = wordIntegral (pullCoeff c) l 1}
public def periodField : IntermediateField qbar ℂ :=
  IntermediateField.adjoin qbar periods
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.MatrixField ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
variable (K : Type*) [Field K] {Ω : Type*} [Field Ω] [Algebra K Ω]
variable {n : Type*} [Fintype n] [DecidableEq n]
public def matrixField (p : GL n Ω) : IntermediateField K Ω :=
  IntermediateField.adjoin K (Set.range (fun ij : n × n => p ij.1 ij.2))
variable {K} {p q : GL n Ω} {F : IntermediateField K Ω}
theorem matrixField_le_iff : matrixField K p ≤ F ↔ ∀ i j, p i j ∈ F := by
  simp [matrixField, IntermediateField.adjoin_le_iff, Set.range_subset_iff]
theorem matrixField_mem (K : Type*) [Field K] [Algebra K Ω] (p : GL n Ω) (i j : n) :
    p i j ∈ matrixField K p :=
  matrixField_le_iff.mp le_rfl i j
theorem matrixField_le_iff_mem_range : matrixField K p ≤ F ↔
    p ∈ (GeneralLinearGroup.map F.val.toRingHom).range := by
  rw [matrixField_le_iff]
  constructor
  · intro hp
    let u : Matrix n n F := of (fun i j => ⟨p i j, hp i j⟩)
    have iu : IsUnit u := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      suffices F.val.toRingHom u.det ≠ 0 from ne_zero_of_map this
      rw [RingHom.map_det]
      exact ((Matrix.isUnit_iff_isUnit_det p.val).mp p.isUnit).ne_zero
    exact ⟨iu.unit, Units.ext rfl⟩
  · rintro ⟨u, rfl⟩ i j
    exact (u i j).prop
theorem matrixField_mul_le (hp : matrixField K p ≤ F) (hq : matrixField K q ≤ F) :
    matrixField K (p*q) ≤ F := by
  rw [matrixField_le_iff_mem_range] at hp hq ⊢
  exact mul_mem hp hq
@[simp] theorem matrixField_inv :
    matrixField K p⁻¹ = matrixField K p := by
  apply eq_of_forall_ge_iff
  intro F
  rw [matrixField_le_iff_mem_range, matrixField_le_iff_mem_range]
  exact Subgroup.inv_mem_iff _
theorem matrixField_map {Ω' : Type*} [Field Ω'] [Algebra K Ω']
    (f : Ω →ₐ[K] Ω') (p : GL n Ω) :
    matrixField K (GeneralLinearGroup.map f.toRingHom p) = (matrixField K p).map f := by
  unfold matrixField
  rw [IntermediateField.adjoin_map, ← Set.range_comp]
  rfl
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.CurveDrive ===
section
section
namespace OAI.NumberTheory.Transcendence.MixedTate
public def CurveDriveSpec : Prop :=
  ∀ (α : Type) [Finite α] (x : α → ℂ), (∀ i, x i ∈ Curves.periodField) →
  ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K)
    (ι : Type) (_ : DecidableEq ι) (_ : Fintype ι) (V : Drive.Vertex K ι),
    V.Ready True ∧ Continuous V.gal ∧ ∀ i, x i ∈ Groups.matrixField qbar V.P
end OAI.NumberTheory.Transcendence.MixedTate
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.CurveType ===
section
section
namespace OAI.NumberTheory.Transcendence.MixedTate
public def CurveType : Prop := Arith.LinearHybridDiophantineType Curves.periodField
end OAI.NumberTheory.Transcendence.MixedTate
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.Kalman.Exact ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Kalman
open Matrix Filter Arith
variable {ι : Type} [Fintype ι]
lemma short {q d : ℕ} [NeZero q] (hd : 0 < d) (a : ι → ZMod q) :
    ∃ m : ℕ, 0 < m ∧ m ≤ d ^ Fintype.card ι ∧
      ∃ v : ι → ℤ, (∀ i, ‖v i‖ * d ≤ (q:ℝ)) ∧ (fun i => (v i : ZMod q)) = m • a := by
  classical
  let color (z : ZMod q) : Fin d :=
    ⟨(d * z.val) / q, (Nat.div_lt_iff_lt_mul (NeZero.pos q)).mpr
      (Nat.mul_lt_mul_of_pos_left z.val_lt hd)⟩
  have close {x y} (h : color x = color y) :
      ‖(x.val : ℤ) - y.val‖ * d ≤ (q:ℝ) := by
    have hdiv : (d * x.val) / q = (d * y.val) / q := congrArg Fin.val h
    rw [Int.norm_eq_abs, mul_comm, ← abs_of_nonneg (a := (d:ℝ)) (by positivity),
      ← abs_mul]
    have h₁ := Nat.mod_add_div (d * x.val) q
    rw [hdiv] at h₁
    have h₂ := Nat.mod_add_div (d * y.val) q
    have hx := Nat.mod_lt (d * x.val) (NeZero.pos q)
    have hy := Nat.mod_lt (d * y.val) (NeZero.pos q)
    have : |(d:ℤ) * ((x.val : ℤ) - y.val)| ≤ q := by
      rw [mul_sub, ← Int.natCast_mul, ← Int.natCast_mul, abs_le]
      omega
    exact_mod_cast this
  let f (t : Fin (d ^ Fintype.card ι + 1)) (i : ι) := color (t.val • a i)
  obtain ⟨x, y, lt, eq⟩ : ∃ x y, x < y ∧ f x = f y := by
    obtain ⟨x, y, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    exact (lt_or_gt_of_ne ne).elim (fun h => ⟨x, y, h, eq⟩) (fun h => ⟨y, x, h, eq.symm⟩)
  refine ⟨y.val - x.val, by omega, by omega,
    fun i => (y.val • a i).val - ((x.val • a i).val:ℤ),
    fun i => close (congrFun eq.symm i), ?_⟩
  rw [sub_nsmul _ (show x.val ≤ y.val from lt.le)]
  ext
  simp [sub_eq_add_neg]
lemma vanishes {p : ℕ} [Fact p.Prime] [Module ℤ_[p] ℂ]
    (a : ι → ℤ_[p]) (t : (ι → ℤ_[p]) →ₗ[ℤ_[p]] ℂ)
    (h : ∀ k : ℕ, ∃ N ≥ k, ∃ m : ℕ, 0 < m ∧ m < p^(N-k) ∧ ∃ v,
      t v = 0 ∧ ∀ i, PadicInt.toZModPow N (v i) = m • PadicInt.toZModPow N (a i)) :
    t a = 0 := by
  let I := IsLocalRing.maximalIdeal ℤ_[p]
  have hp : (p : ℤ_[p]) ∈ I := by
    rw [show I = _ from PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self _
  suffices hmem : t.rangeRestrict a ∈ ⨅ k : ℕ, I ^ k • (⊤ : Submodule ℤ_[p] t.range) by
    rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing I (Ideal.IsPrime.ne_top inferInstance),
      Submodule.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  rw [Submodule.mem_iInf]
  intro k
  obtain ⟨N, hN, m, hm, hm', v, hv, eq⟩ := h k
  have hmdiv : (m : ℤ_[p]) ∣ (p : ℤ_[p]) ^ (N-k) := by
    apply (ValuationRing.dvd_total _ _).resolve_right
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      map_natCast, ZMod.natCast_eq_zero_iff]
    exact fun d => (Nat.le_of_dvd hm d).not_gt hm'
  obtain ⟨r, hr⟩ := hmdiv
  have hdiv (i) : (p : ℤ_[p]) ^ N ∣ (m • a - v) i := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      Pi.sub_apply, Pi.smul_apply, map_sub, map_nsmul, eq, sub_self]
  choose b hb using hdiv
  have hb' : t (m • a - v) = t (((p : ℤ_[p]) ^ N) • b) := congrArg t (funext hb)
  rw [map_sub, map_nsmul, hv, sub_zero, map_smul] at hb'
  have he : t.rangeRestrict a = ((p : ℤ_[p]) ^ k) • (r • t.rangeRestrict b) := by
    apply Subtype.ext
    change t a = _ • (_ • t b)
    apply (nsmul_right_inj hm.ne').mp
    rw [hb', ← Nat.cast_smul_eq_nsmul ℤ_[p], smul_smul, smul_smul, mul_right_comm,
      ← hr, ← pow_add, Nat.sub_add_cancel hN]
  rw [he]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hp _) Submodule.mem_top
variable [DecidableEq ι] (p : Nat.Primes) {K : IntermediateField ℚ ℂ} (P : GL ι ℂ)
    (gal : GK K →* GL ι ZHat)
variable (rigid : ∀ᶠ s : ℕ in atTop, ∀ᶠ B : ℝ in atTop,
      Rigid s p K P ((GeneralLinearGroup.map (ZHat.mod (level s p))).comp gal) B)
    (f : ι → qbar) (hf : ∀ i, (f i : ℂ) ∈ K) (e : ι → ℤ)
include rigid hf in
lemma kills_short (he : ((fun i => (f i : ℂ)) ⬝ᵥ (P.val *ᵥ (fun i => (e i : ℂ)))) = 0) :
    ∀ᶠ s in atTop, ∀ v : ι → ℤ,
      (∀ i, ‖v i‖ * (alphabet s : ℝ) ^ 100 ≤ level s p) →
      (fun i => (v i : ZMod (primary s p))) ∈ reachable s p K ((MonoidHom.comp (GeneralLinearGroup.map (ZHat.mod (level s p))) gal)) e →
      ((fun i => (f i : ℂ)) ⬝ᵥ (P.val *ᵥ (fun i => (v i : ℂ)))) = 0 := by
  have small : ∀ᶠ s in atTop, ∀ i, ‖e i‖ ≤ 2 ^ s := by
    exact eventually_all.mpr fun i =>
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2) |>.eventually
        (eventually_ge_atTop _)
  filter_upwards [rigid, small, eventually_ge_atTop p.val,
    eventually_ge_atTop (Fintype.card ι ^ 2), eventually_ge_atTop (Module.finrank ℚ K)]
    with s hr se sp si sk
  intro v hv reach
  by_contra nz
  let z := ((fun i => (f i : ℂ)) ⬝ᵥ (P.val *ᵥ (fun i => (v i : ℂ))))
  obtain ⟨B, rigidB, b1, b2, b3⟩ := (hr.and ((eventually_ge_atTop 1).and
    ((eventually_ge_atTop (affineHeight f)).and (eventually_ge_atTop (-Real.log ‖z‖))))).exists
  refine rigidB f e v ?_ reach
  refine ⟨si, sp, sk.trans (Nat.lt_two_pow_self.le), b1, hf, b2, se, ?_, hv, ?_⟩
  · rw [he, norm_zero]
    positivity
  · exact (Real.le_log_iff_exp_le (norm_pos_iff.mpr nz)).mp (neg_le.mp b3)
lemma room (k b : ℕ) :
    ∀ᶠ s in atTop, k ≤ digits s ∧
      (alphabet s ^ 100) ^ b < p.val ^ (digits s - k) := by
  filter_upwards [eventually_ge_atTop (k + 100*b + 2)] with s hs
  suffices h : k + s ^ 10000 * (100 * b) < digits s by
    refine ⟨(Nat.le_add_right ..).trans h.le, ?_⟩
    rw [alphabet_def, ← pow_mul, ← pow_mul]
    exact lt_of_lt_of_le
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_sub_iff_add_lt'.mpr h))
      (Nat.pow_le_pow_left p.2.two_le _)
  rw [digits_def]
  have h : 10000 + 1 ≤ (20000 : ℕ) := by decide
  generalize 10000 = a at h ⊢
  generalize 20000 = d at h ⊢
  have sp : 0 < s := by omega
  have sap : 0 < s ^ a := pow_pos sp _
  calc
    _ ≤ s ^ a * (k + 100*b) := by
      rw [mul_add]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ sap) _
    _ < s ^ a * s := Nat.mul_lt_mul_of_pos_left (by omega) sap
    _ ≤ _ := by rw [← pow_succ]; exact Nat.pow_le_pow_right sp h
lemma reduced_mem (s : ℕ) (σ : GK K) :
    (fun i => ZHat.mod (primary s p)
      (((gal σ).val *ᵥ (fun i => (e i : ZHat))) i)) ∈ reachable s p K ((MonoidHom.comp (GeneralLinearGroup.map (ZHat.mod (level s p))) gal)) e := by
  apply Submodule.subset_span
  refine ⟨σ, ?_⟩
  have hh :
      ((((MonoidHom.comp (GeneralLinearGroup.map (ZHat.mod (level s p))) gal)) σ).val.map (project s p)) =
      (gal σ).val.map (ZHat.mod (primary s p)) := by
    ext i j
    exact ZHat.cast_mod (primary_dvd_level s p) _
  funext i
  beta_reduce
  rw [hh]
  rw [RingHom.map_mulVec]
  simp [Function.comp_def]
include rigid hf in
theorem rigid_exact
    (he : (fun i => (f i : ℂ)) ⬝ᵥ (P.val *ᵥ (fun i => (e i : ℂ))) = 0)
    (φ : ℤ_[p.val] →+* ℂ) (σ : GK K) :
    (fun i => (f i : ℂ)) ⬝ᵥ
      ((P * GeneralLinearGroup.map (φ.comp (ZHat.proj p)) (gal σ)).val *ᵥ
        (fun i => (e i : ℂ))) = 0 := by
  let y := (gal σ).val *ᵥ (fun i => (e i : ZHat))
  let a (i) := y i p
  let := φ.toAlgebra
  let t : (ι → ℤ_[p.val]) →ₗ[ℤ_[p.val]] ℂ :=
    { toFun := fun x => ((fun i => (f i : ℂ)) ⬝ᵥ (P.val *ᵥ (fun i => φ (x i))))
      map_add' := by
        intro x y
        rw [show (fun i => φ ((x+y) i)) = (fun i => φ (x i)) + (fun i => φ (y i)) from
          funext fun _ => map_add _ _ _, mulVec_add, dotProduct_add]
      map_smul' := by
        intro c x
        rw [show (fun i => φ ((c • x) i)) = c • (fun i => φ (x i)) from
          funext fun _ => map_mul _ _ _, mulVec_smul, dotProduct_smul]
        rfl }
  have ha :
      (GeneralLinearGroup.map (φ.comp (ZHat.proj p)) (gal σ)).val *ᵥ
        (fun i => (e i : ℂ)) = fun i => φ (a i) := by
    funext i
    change _ = φ.comp (ZHat.proj p) (((gal σ).val *ᵥ _) i)
    rw [RingHom.map_mulVec]
    simp [Function.comp_def]
  rw [Units.val_mul, ← mulVec_mulVec, ha]
  change t a = 0
  apply vanishes
  intro k
  obtain ⟨s, kill, hN, big⟩ :=
    ((kills_short p P gal rigid f hf e he).and (room p k (Fintype.card ι))).exists
  obtain ⟨m, hm, hm', v, hv, eq⟩ :=
    short (pow_pos (NeZero.pos (alphabet s)) 100) (fun i => ZHat.mod (primary s p) (y i))
  refine ⟨digits s, hN, m, hm, hm'.trans_lt big, fun i => (v i : ℤ_[p.val]), ?_, ?_⟩
  · change ((fun i => (f i : ℂ)) ⬝ᵥ (P.val *ᵥ (fun i => φ (v i : ℤ_[p.val])))) = 0
    simp only [map_intCast]
    apply kill
    · intro i
      have h := hv i
      rw [Nat.cast_pow] at h
      exact h.trans (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos _) (primary_dvd_level s p)))
    · rw [eq]
      exact Submodule.smul_of_tower_mem _ _ (reduced_mem p gal e s σ)
  · intro i
    rw [map_intCast]
    change _ = m • PadicInt.toZModPow (digits s) (y i p)
    rw [← ZHat.mod_prime_pow]
    exact congrFun eq i
end OAI.NumberTheory.Transcendence.MixedTate.Kalman
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.LoopD.Transfer ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.LoopD
open Matrix Groups MvPolynomial PolyAction Arith
open Real (exp log)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
namespace Trace
public def weight {σ : Type} (m : Mon σ d) : ℕ := m.val.multinomial
public def seed (ι : Type) [DecidableEq ι] (d : ℕ) : Mon (ι × ι) d → ℤ :=
  fun m => weight m * evalVec d (fun i => if i.1 = i.2 then 1 else 0) m
public def test (d : ℕ) (p : MvPolynomial (ι × ι) qbar) (m : Mon (ι × ι) d) : qbar :=
  p.coeff m.val / weight m
variable {σ : Type}
lemma weight_dvd (m : Mon σ d) : weight m ∣ d.factorial := by
  refine dvd_trans ?_ (Nat.factorial_dvd_factorial m.le)
  rw [Finsupp.degree_apply, ← Nat.multinomial_spec, weight, Finsupp.multinomial_eq]
  exact dvd_mul_left ..
lemma weight_ne (m : Mon σ d) : weight m ≠ 0 :=
  ne_zero_of_dvd_ne_zero d.factorial_ne_zero (weight_dvd m)
section
variable [Fintype σ]
public def series (d : ℕ) (x : σ → ℂ) : MvPolynomial σ ℂ :=
  ∑ n ∈ Finset.range (d + 1), (∑ i, x i • X i)^n
lemma degree_series (d : ℕ) (x : σ → ℂ) : (series d x).totalDegree ≤ d := by
  refine totalDegree_finsetSum_le fun n hn => (totalDegree_pow ..).trans ?_
  exact (Nat.mul_le_mul (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
    (totalDegree_finsetSum_le fun i _ => (totalDegree_smul_le ..).trans (totalDegree_X ..).le)).trans
      (mul_one d).le
lemma coeffVec_series (x : σ → ℂ) (m : Mon σ d) :
    coeffVec d (series d x) m = weight m * evalVec d x m := by
  simp [series, coeffVec_apply, coeff_sum, coeff_linearCombination_X_pow_of_fintype,
    show m.val.sum (fun _ n => n) = m.val.degree from rfl, m.le, weight, evalVec]
end
lemma bind_series (g : GL ι ℂ) :
    bind₁ (affine (glCopies ι g).val 0)
      (series d (fun i => if i.1 = i.2 then 1 else 0)) =
    series d (fun i => g.val i.1 i.2) := by
  have tr : bind₁ (affine (glCopies ι g).val 0)
      (∑ i : ι × ι, (if i.1 = i.2 then (1:ℂ) else 0) • X i)
      = ∑ i : ι × ι, g.val i.1 i.2 • X i := by
    simp [Fintype.sum_prod_type, ite_smul]
    simp [affine, Fintype.sum_prod_type, glCopies_val_apply, smul_eq_C_mul, apply_ite C,
      ite_mul]
  simp_rw [series, map_sum, map_pow, tr]
lemma rho_seed (g : GL ι ℂ) (m : Mon (ι × ι) d) :
    ((rho d g).val *ᵥ (fun k => (seed ι d k : ℂ))) m =
      weight m * evalVec d (fun i => g⁻¹.val i.1 i.2) m := by
  have h : (fun k => (seed ι d k : ℂ)) =
      coeffVec d (series d (fun i => if i.1 = i.2 then 1 else 0)) := by
    funext k
    rw [coeffVec_series, seed, Int.cast_mul, Int.cast_natCast]
    change _ * Int.castRingHom ℂ (evalVec ..) = _
    rw [map_evalVec]
    simp
  rw [h, rho_mulVec_coeffVec _ _ (degree_series ..), bind_series, coeffVec_series]
lemma reading_seed (p : MvPolynomial (ι × ι) qbar) (hp : p.totalDegree ≤ d)
    (g : GL ι ℂ) :
    reading (rho d g) (test d p) (seed ι d) = aeval (fun i => g⁻¹.val i.1 i.2) p := by
  refine Eq.trans ?_ (map_coeffVec_dotProduct (algebraMap qbar ℂ) _ hp)
  apply Finset.sum_congr rfl
  intro m _
  change algebraMap qbar ℂ (test d p m) * _ = _
  rw [rho_seed, test, map_div₀, map_natCast, ← mul_assoc,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (weight_ne m))]
  rfl
omit [Fintype ι] [DecidableEq ι] in
lemma test_mem (K : IntermediateField ℚ ℂ) (p : MvPolynomial (ι × ι) qbar)
    (hp : ∀ m, (↑(p.coeff m : qbar) : ℂ) ∈ K) (m : Mon (ι × ι) d) :
    (test d p m : ℂ) ∈ K := by
  change algebraMap qbar ℂ (test d p m) ∈ K
  rw [test, map_div₀, map_natCast]
  exact K.div_mem (hp _) (K.natCast_mem _)
private lemma factorial_le (n : ℕ) : (n.factorial : ℝ) ≤ 2 ^ (n ^ 2) := by
  have : n.factorial ≤ (2 ^ n)^n :=
    n.factorial_le_pow.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n)
  rw [sq, pow_mul]
  exact_mod_cast this
lemma norm_seed (m : Mon (ι × ι) d) : ‖seed ι d m‖ ≤ 2 ^ (d ^ 2) := by
  rw [seed, norm_mul, evalVec_prod, norm_prod]
  have w : ‖(weight m : ℤ)‖ ≤ d.factorial := by
    rw [Int.norm_eq_abs, Int.cast_natCast, Nat.abs_cast]
    exact_mod_cast Nat.le_of_dvd d.factorial_pos (weight_dvd m)
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (w.trans (factorial_le _))
  apply Finset.prod_le_one (fun _ _ => norm_nonneg _)
  intro i _
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (by split <;> simp)
omit [DecidableEq ι] in
lemma height_test (d : ℕ) (p : MvPolynomial (ι × ι) qbar) :
    affineHeight (test d p) ≤ affineHeight p.coeff + d^2 := by
  have hp : (Set.range p.coeff).Finite := (AddMonoidAlgebra.coeff p).finite_range
  let N : qbar := d.factorial
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
  let charge (v : Emb qbar) :=
    v.logsAff p.coeff + v.arch (d^2) - log (v.abv N)
  have total : (Emb.mean qbar) charge = affineHeight p.coeff + d^2 := by
    unfold charge
    rw [Emb.mean_sub, Emb.mean_add, Emb.mean_logsAff hp, Emb.mean_arch,
      Emb.product_formula, sub_zero]
  have cast (v : Emb qbar) (n : ℕ) (hn : n ≤ d.factorial) :
      v.abv (n : qbar) ≤ exp (v.arch (d^2)) := by
    rw [← Int.cast_natCast]
    apply v.abv_intCast_le
    rw [Int.cast_natCast, Nat.abs_cast, ← Nat.cast_pow,
      ← mul_one (↑(d^2) : ℝ), Real.exp_nat_mul]
    exact (Nat.cast_le.mpr hn).trans ((factorial_le _).trans
      (pow_le_pow_left₀ (by norm_num) (by simpa [one_add_one_eq_two] using Real.add_one_le_exp 1) _))
  rw [← total]
  apply Emb.affineHeight_le (Set.finite_range _)
  · exact ((Emb.light_logsAff hp).add (Emb.light_arch _)).sub (Emb.light_log _)
  · intro v
    exact sub_nonneg.mpr (((Real.log_le_iff_le_exp (v.abv.pos hN)).mpr
      (cast v d.factorial le_rfl)).trans (le_add_of_nonneg_left (v.logsAff_nonneg hp)))
  · intro v m
    obtain ⟨n, hn⟩ := weight_dvd m
    have le : n ≤ d.factorial :=
      Nat.le_of_dvd d.factorial_pos (dvd_of_mul_left_eq _ hn.symm)
    have prod : N = weight m * (n : qbar) := by simp [N, hn]
    have rwtest : test d p m = p.coeff m.val * n / N := by
      rw [test, div_eq_div_iff (Nat.cast_ne_zero.mpr (weight_ne m)) hN, prod,
        mul_assoc, mul_comm (n : qbar)]
    rw [rwtest]
    exact v.abv_div_le
      (v.abv_mul_le (v.abv_le_exp_logsAff hp m.val) (cast v n le)) N
end Trace
variable {K : IntermediateField ℚ ℂ}
private abbrev ent (g : GL ι ℂ) : ι × ι → ℂ := fun i => g.val i.1 i.2
private lemma clear_inverse (p : MvPolynomial (ι × ι) K) :
    ∃ (n : ℕ) (q : MvPolynomial (ι × ι) K), ∀ g : GL ι ℂ,
      aeval (ent g) q = g.val.det ^ n * aeval (ent g⁻¹) p := by
  let Xmat : Matrix ι ι (MvPolynomial (ι × ι) K) := .of fun i j => X (i, j)
  have val (g : GL ι ℂ) : (aeval (ent g)).mapMatrix Xmat = g.val :=
    Matrix.ext fun i j => aeval_X (ent g) (i, j)
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, by simp⟩
  | add p p' hp hp' =>
    obtain ⟨n,q,h⟩ := hp
    obtain ⟨n',q',h'⟩ := hp'
    refine ⟨n+n', q * Xmat.det ^ n' + q' * Xmat.det ^ n, fun g => ?_⟩
    simp only [map_add, map_mul, map_pow, AlgHom.map_det, val, h, h', pow_add]
    ring
  | mul_X p i hp =>
    obtain ⟨n,q,h⟩ := hp
    refine ⟨n+1, q * Xmat.adjugate i.1 i.2, fun g => ?_⟩
    have adj : (aeval (ent g)).mapMatrix Xmat.adjugate = g.val.det • g⁻¹.val := by
      rw [AlgHom.map_adjugate, val]
      simpa [_root_.mul_assoc] using congrArg (· * g⁻¹.val) (adjugate_mul g.val)
    have adj' : aeval (ent g) (Xmat.adjugate i.1 i.2) = g.val.det * ent g⁻¹ i :=
      congrArg (fun M => M i.1 i.2) adj
    rw [map_mul, h, map_mul, adj', aeval_X, pow_succ]
    exact mul_mul_mul_comm ..
variable [NumberField K]
private lemma realize (p : MvPolynomial (ι × ι) K) :
    ∃ (d : ℕ) (f : Mon (ι × ι) d → qbar) (e : Mon (ι × ι) d → ℤ),
      (∀ m, (f m : ℂ) ∈ K) ∧ ∀ g : GL ι ℂ,
        (reading (rho d g) f e = 0 ↔ aeval (ent g) p = 0) := by
  obtain ⟨n, q, hq⟩ := clear_inverse p
  let ιK := (IntermediateField.inclusion (show K ≤ qbar from le_algebraicClosure _ _ _)).toRingHom
  let r := MvPolynomial.map ιK q
  refine ⟨_, Trace.test r.totalDegree r, Trace.seed ι r.totalDegree,
    Trace.test_mem K _ (fun m => ?_), fun g => ?_⟩
  · unfold r
    rw [coeff_map_apply]
    exact (q.coeff m).property
  · have val : aeval (ent g⁻¹) r = aeval (ent g⁻¹) q :=
      eval₂Hom_map_hom ιK _ (algebraMap qbar ℂ) _
    rw [Trace.reading_seed _ le_rfl, show (fun i => g⁻¹.val i.1 i.2) = ent g⁻¹ from rfl,
      val, hq, inv_inv, mul_eq_zero_iff_left (pow_ne_zero n (g⁻¹).det_ne_zero)]
open MixedTate.Kalman
theorem DQual.assemblyStep (h : DRigid) : DQual := by
  intro K _ ι _ _ V hv hc q hq p φ σ
  obtain ⟨d, f, e, hf, van⟩ := realize q
  have gal_eq (n : ℕ) [NeZero n] :
      (GeneralLinearGroup.map (ZHat.mod n)).comp ((rho d).comp V.gal)
      = (rho d).comp (V.galMod n) :=
    MonoidHom.ext fun _ => map_rho ..
  apply (van _).mp
  rw [map_mul, ← map_rho]
  exact rigid_exact p _ ((rho d).comp V.gal)
    (by simpa only [gal_eq] using h K ι V hv hc d p)
    f hf e ((van V.P).mpr hq) φ σ
omit [DecidableEq ι] [NumberField K] in
private lemma exponent (b c : ℕ) :
    ∃ a : ℕ, ∀ d : ℕ,
      let s := (d+2)^a
      (d+2)^c ≤ s ∧ Fintype.card (Mon (ι × ι) d) ^ 2 ≤ s ∧
      b * 2 ^ d ≤ 2 ^ s ∧ (d+2)^2 ≤ s := by
  refine ⟨c + Fintype.card (ι × ι) * 2 + b + 2, fun d => ?_⟩
  intro s
  refine ⟨Nat.pow_le_pow_right (by omega) (by omega), ?_, ?_,
    Nat.pow_le_pow_right (by omega) (by omega)⟩
  · refine (Nat.pow_le_pow_left (Mon.card_le ..) 2).trans ?_
    rw [← pow_mul]
    unfold s
    gcongr <;> omega
  · calc
      _ ≤ 2 ^ b * 2 ^ d := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ ≤ _ := by
        rw [← pow_add]
        apply Nat.pow_le_pow_right (by omega)
        calc
          _ ≤ (b+1) * (d+2) := by nlinarith
          _ ≤ (d+2)^b * (d+2) := Nat.mul_le_mul_right _
            (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by omega) b))
          _ ≤ s := by
            rw [← pow_succ]
            exact Nat.pow_le_pow_right (by omega) (by omega)
omit [Fintype ι] [DecidableEq ι] in
private lemma field_budget (p : MvPolynomial (ι × ι) qbar) :
    ∃ L : IntermediateField ℚ ℂ,
      NumberField L ∧ K ≤ L ∧
      Module.finrank ℚ L ≤ Module.finrank ℚ K * jointDegree p.coeff ∧
      (∀ m, algebraMap qbar ℂ (p.coeff m) ∈ L) := by
  let x m := algebraMap qbar ℂ (p.coeff m)
  have eq : jointDegree x = jointDegree p.coeff := jointDegree_map _ _
  have : NumberField (jointField x) :=
    jointDegree_pos_iff.mp (eq.symm ▸ jointDegree_pos (AddMonoidAlgebra.coeff p).finite_range)
  refine ⟨K ⊔ jointField x, ?_, le_sup_left, ?_,
    fun m => (le_sup_right (a := K)) (mem_jointField x m)⟩
  · exact @NumberField.mk _ _ _ inferInstance
  · rw [← eq]
    exact IntermediateField.finrank_sup_le _ _
private lemma precision_budget (a : ℕ) :
    ∃ C : ℝ, ∀ (J : ℝ), 2 ≤ J →
      let s := (⌈J⌉₊+2)^a
      precision s * s ≤ log 2 * 2 ^ (J ^ C) := by
  simp -zeta only [precision_def]
  have hn : 1 ≤ (30000 : ℕ) := by decide
  generalize 30000 = n at *
  refine ⟨↑(3 + 3*a*n : ℕ), fun J hJ => ?_⟩
  intro s
  rw [Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
  have j0 : 0 ≤ J := by linarith
  have u : 1 ≤ (s : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have bound : (s : ℝ) ≤ J ^ (3*a) := by
    rw [pow_mul]
    unfold s
    push_cast
    apply pow_le_pow_left₀ (by positivity)
    have : 2^2 ≤ J^2 := by gcongr
    nlinarith [Nat.ceil_lt_add_one j0]
  have l : (1/2:ℝ) ≤ log 2 :=
    (show (1/2:ℝ) = 1 - 2⁻¹ by norm_num).trans_le (Real.one_sub_inv_le_log_of_pos (by norm_num))
  have L : (s : ℝ) ≤ log 2 * exp (2*s) :=
    calc
      (s : ℝ) ≤ (1/2) * exp (2*s) := by linarith [Real.add_one_le_exp (2*s)]
      _ ≤ _ := mul_le_mul_of_nonneg_right l (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left L (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  apply Real.exp_le_exp.mpr
  rw [pow_add, pow_mul _ (3*a), ← mul_assoc]
  have w : (3:ℝ) ≤ log 2 * J^3 :=
    (show (3:ℝ) ≤ (1/2) * 2^3 by norm_num).trans (by gcongr)
  have v : (s : ℝ) ≤ (s : ℝ)^n := le_self_pow₀ u (by omega)
  calc
    _ ≤ 3 * (s : ℝ)^n := by linarith
    _ ≤ _ := mul_le_mul w (pow_le_pow_left₀ (by positivity) bound _) (by positivity)
      ((show (0:ℝ) ≤ 3 by norm_num).trans w)
theorem DAmp.measure (h : DAmp) (V : Drive.Vertex K ι)
    (hv : V.Ready True) (hc : Continuous V.gal) :
    HasLinearHybridMeasure (fun i : ι × ι => V.P⁻¹.val i.1 i.2) := by
  obtain ⟨c, hc⟩ := h K ι V True hv hc
  obtain ⟨a, ha⟩ := exponent (ι := ι) (Module.finrank ℚ K) c
  obtain ⟨C, hC⟩ := precision_budget a
  refine ⟨C, fun J hJ p hp hj hne => ?_⟩
  let d := ⌈J⌉₊
  let s := (d+2)^a
  have jd : J ≤ d := Nat.le_ceil _
  have hdeg : p.totalDegree ≤ d := Nat.cast_le.mp (hp.trans jd)
  have hfield : jointDegree p.coeff ≤ 2 ^ d := by
    have : (jointDegree p.coeff : ℝ) ≤ 2 ^ d := hj.trans (by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) jd)
    exact_mod_cast this
  obtain ⟨hcost, hdim, hcap, hs⟩ := ha d
  have hds : d^2 ≤ s := (Nat.pow_le_pow_left (Nat.le_add_right ..) _).trans hs
  obtain ⟨L, hL, kle, ldeg, mem⟩ := field_budget (K := K) p
  let H := 1 + affineHeight p.coeff
  have hH : 1 ≤ H := le_add_of_nonneg_right (affineHeight_nonneg _)
  have s1 : (1 : ℝ) ≤ s := by exact_mod_cast (Nat.one_le_pow _ _ (by omega)).trans hs
  have adm : Admissible s L (s * H) (Trace.test d p) (Trace.seed ι d) := by
    refine ⟨hdim, ldeg.trans ((Nat.mul_le_mul_left _ hfield).trans hcap),
      one_le_mul_of_one_le_of_one_le s1 hH, Trace.test_mem L p mem, ?_, fun m => ?_⟩
    · refine (Trace.height_test d p).trans ?_
      rw [add_comm, show H = 1 + _ from rfl, mul_add, mul_one]
      exact add_le_add (by exact_mod_cast hds) (le_mul_of_one_le_left (affineHeight_nonneg _) s1)
    · exact (Trace.norm_seed m).trans (pow_le_pow_right₀ (by norm_num) hds)
  obtain ⟨B, _, hB, lower⟩ := hc d s hcost
  rw [← Trace.reading_seed p hdeg] at hne ⊢
  refine le_trans ?_ (lower _ ((hB trivial).le.trans adm.height_ge) L kle _ _ adm hne).le
  rw [Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp, neg_mul, mul_neg,
    neg_le_neg_iff, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC J hJ) (zero_le_one.trans hH)
theorem DAmp.matrixField [HybridTransfer] (h : DAmp) (V : Drive.Vertex K ι)
    (hv : V.Ready True) (hc : Continuous V.gal) :
    LinearHybridDiophantineType (matrixField qbar V.P) := by
  rw [← matrixField_inv]
  exact (h.measure V hv hc).type_adjoin
end OAI.NumberTheory.Transcendence.LoopD
namespace OAI.NumberTheory.Transcendence.MixedTate
theorem CurveType.assemblyStep [Arith.HybridTransfer]
    (h : LoopD.DAmp) (hw : CurveDriveSpec) : CurveType := by
  intro α _ x hx
  obtain ⟨_, _, _, _, _, V, hv, hc, mem⟩ := hw α x hx
  exact h.matrixField V hv hc α x mem
end OAI.NumberTheory.Transcendence.MixedTate
end
end
end

noncomputable section
namespace OAI.NumberTheory.Transcendence.LoopD
open Matrix MatrixApprox Mobile Arith PolyAction Drive MixedTate.Kalman Filter
open Real (exp log)
open Fintype (card)
open Engine
theorem DRigid.assemblyStep [Closure] (sc : EngineScales)
    (law : WorldLaw) (control : ControlLaw) : DRigid := by
  intro K _ ι _ _ V hv hc d p
  obtain ⟨k, hk⟩ := supply_rho sc hv p 0
  unfold WorldLaw at law
  unfold ControlLaw at control
  filter_upwards [eventually_ge_atTop ((d+2)^k), law, control] with s hs hw hctrl
  obtain ⟨_, _, B₀, _, _, sup⟩ := hk d s hs
  filter_upwards [eventually_ge_atTop B₀] with B hB
  obtain ⟨J, _, _, _, w, e, input, u, good, _⟩ := sup B hB
  apply hctrl _ _ _ _ _ (continuous_rho hc d s p)
  rw [← e]
  apply hw _ _ _ _ _ _ _ input
  obtain ⟨T, π, h⟩ := good
  exact ⟨T, π, u, h⟩

end OAI.NumberTheory.Transcendence.LoopD
end

theorem OMA.solution : OMA.R_RiemannZetaValues_irrational_nine_R2_H2_R1_H1_R1_H3_R1.H3 := by
  intro hClos hSc hWS hMob hC
  let := hClos
  have hW : OAI.NumberTheory.Transcendence.LoopD.WorldLaw :=
    OAI.NumberTheory.Transcendence.LoopD.WorldLaw.assemblyStep hMob hWS
  have hD : OAI.NumberTheory.Transcendence.LoopD.DRigid :=
    OAI.NumberTheory.Transcendence.LoopD.DRigid.assemblyStep hSc hW hC
  intro K _ ι _ _
  exact OAI.NumberTheory.Transcendence.LoopD.DQual.assemblyStep (K := K) (ι := ι) hD
