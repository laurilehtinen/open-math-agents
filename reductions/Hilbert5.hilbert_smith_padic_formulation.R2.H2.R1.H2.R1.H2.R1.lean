import OMAReductions.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H2_R1
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Topology.MetricSpace.IsometricSMul

-- Formalization of the Hilbert-Smith conjecture for p-adic actions on topological manifolds
-- Based on adbrw/HS_proof (commit b75523f0036bc857f31620ee18af970151036311, Apache-2.0 / MIT)


section -- HSFormal.GraphType
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

namespace HSFormal

open Filter Matrix CategoryTheory CategoryTheory.Limits Metric
open scoped Classical ENNReal Topology Pointwise

universe u

section GraphProp

variable {H X A B C : Type*} [Group H] [MulAction H X] [PseudoEMetricSpace X]
  {u v : Matrix B A ℚ} {source : A → X} {target : B → X}

theorem prop_sum_le {ι : Type*} (s : Finset ι) (w : ι → Matrix B A ℚ) :
    HSFormal.prop (∑ j ∈ s, w j) source target ≤ ⨆ j ∈ s, HSFormal.prop (w j) source target := by
  refine prop_le_iff.mpr fun b a hba ↦ ?_
  rw [Matrix.sum_apply] at hba
  obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hba
  exact (edist_le_prop hne).trans (le_iSup₂_of_le j hj le_rfl)

protected def graphProp (h : H) (u : Matrix B A ℚ) (source : A → X) (target : B → X) : ℝ≥0∞ :=
  HSFormal.prop u (fun a ↦ h • source a) target

theorem graphProp_le_iff {h : H} {r : ℝ≥0∞} :
    HSFormal.graphProp h u source target ≤ r ↔ ∀ b a, u b a ≠ 0 → edist (target b) (h • source a) ≤ r :=
  prop_le_iff

theorem edist_le_graphProp {h : H} {b : B} {a : A} (hba : u b a ≠ 0) :
    edist (target b) (h • source a) ≤ HSFormal.graphProp h u source target :=
  edist_le_prop (u := u) (source := fun a ↦ h • source a) (target := target) hba

@[simp]
theorem graphProp_one : HSFormal.graphProp (1 : H) u source target = HSFormal.prop u source target := by
  simp [HSFormal.graphProp]

@[simp]
theorem graphProp_zero (h : H) : HSFormal.graphProp h (0 : Matrix B A ℚ) source target = 0 :=
  prop_zero

theorem graphProp_add_le (h : H) :
    HSFormal.graphProp h (u + v) source target ≤
      max (HSFormal.graphProp h u source target) (HSFormal.graphProp h v source target) :=
  prop_add_le

theorem graphProp_smul_le (h : H) (c : ℚ) :
    HSFormal.graphProp h (c • u) source target ≤ HSFormal.graphProp h u source target :=
  prop_smul_le c

@[simp]
theorem graphProp_neg (h : H) : HSFormal.graphProp h (-u) source target = HSFormal.graphProp h u source target :=
  prop_neg

theorem graphProp_sub_le (h : H) :
    HSFormal.graphProp h (u - v) source target ≤
      max (HSFormal.graphProp h u source target) (HSFormal.graphProp h v source target) := by
  simpa [sub_eq_add_neg] using graphProp_add_le (u := u) (v := -v) (source := source)
    (target := target) h

theorem graphProp_submatrix_le {A' B' : Type*} (f : A' → A) (g : B' → B) (h : H) :
    HSFormal.graphProp h (u.submatrix g f) (source ∘ f) (target ∘ g) ≤ HSFormal.graphProp h u source target :=
  prop_submatrix_le (source := fun a ↦ h • source a) f g

theorem prop_comp_le_graphProp {Y : Type*} [PseudoEMetricSpace Y] {φ : X → Y}
    (hφ : LipschitzWith 1 φ) (hinv : ∀ (h : H) x, φ (h • x) = φ x) (h : H) :
    HSFormal.prop u (φ ∘ source) (φ ∘ target) ≤ HSFormal.graphProp h u source target :=
  prop_le_iff.mpr fun b a hba ↦ by
    have := (hφ.edist_le_mul (target b) (h • source a)).trans
      (by simpa using edist_le_graphProp (h := h) hba)
    simpa [hinv] using this

theorem graphProp_prod_le_iff {T Y : Type*} [PseudoEMetricSpace T] [PseudoEMetricSpace Y]
    [MulAction H T] [MulAction H Y] (htriv : ∀ (h : H) (y : Y), h • y = y)
    {source : A → T × Y} {target : B → T × Y} {h : H} {r : ℝ≥0∞} :
    HSFormal.graphProp h u source target ≤ r ↔ ∀ b a, u b a ≠ 0 →
      edist (target b).1 (h • (source a).1) ≤ r ∧ edist (target b).2 (source a).2 ≤ r := by
  simp only [graphProp_le_iff, Prod.edist_eq, max_le_iff, Prod.smul_fst, Prod.smul_snd, htriv]

variable [IsIsometricSMul H X]

theorem graphProp_mul_le [Fintype B] (g h : H) (w : Matrix C B ℚ) (u : Matrix B A ℚ)
    (source : A → X) (middle : B → X) (target : C → X) :
    HSFormal.graphProp (g * h) (w * u) source target ≤
      HSFormal.graphProp h u source middle + HSFormal.graphProp g w middle target := by
  refine prop_le_iff.mpr fun c a hca ↦ ?_
  obtain ⟨b, hw, hu⟩ := matrix_mul_entry_nonzero_witness u w c a hca
  calc edist (target c) ((g * h) • source a)
      ≤ edist (target c) (g • middle b) + edist (g • middle b) ((g * h) • source a) :=
        edist_triangle _ _ _
    _ = edist (target c) (g • middle b) + edist (middle b) (h • source a) := by
        rw [← smul_smul, edist_smul_left]
    _ ≤ HSFormal.graphProp g w middle target + HSFormal.graphProp h u source middle :=
        add_le_add (edist_le_graphProp hw) (edist_le_graphProp hu)
    _ = _ := add_comm _ _

@[simp]
theorem graphProp_transpose (h : H) :
    HSFormal.graphProp h⁻¹ uᵀ target source = HSFormal.graphProp h u source target := by
  simp only [HSFormal.graphProp, HSFormal.prop, Matrix.transpose_apply]
  rw [iSup_comm]
  refine iSup_congr fun b ↦ iSup_congr fun a ↦ iSup_congr fun _ ↦ ?_
  rw [← edist_smul_left h, smul_inv_smul, edist_comm]

end GraphProp

section Sheet

variable {Γ : Type*} [Group Γ] {A B C : Type*}

protected def sheet (g : Γ) (u : Matrix B A ℚ) : Matrix (B × Γ) (A × Γ) ℚ :=
  Matrix.of fun p q ↦ if q.2 = p.2 * g then u p.1 q.1 else 0

@[simp]
theorem sheet_apply (g : Γ) (u : Matrix B A ℚ) (p : B × Γ) (q : A × Γ) :
    HSFormal.sheet g u p q = if q.2 = p.2 * g then u p.1 q.1 else 0 :=
  rfl

theorem sheet_apply_ne_zero {g : Γ} {u : Matrix B A ℚ} {p : B × Γ} {q : A × Γ}
    (h : HSFormal.sheet g u p q ≠ 0) : q.2 = p.2 * g ∧ u p.1 q.1 ≠ 0 := by
  by_cases hq : q.2 = p.2 * g <;> simp_all

@[simp]
theorem sheet_zero (g : Γ) : HSFormal.sheet g (0 : Matrix B A ℚ) = 0 := by
  ext; simp

theorem sheet_add (g : Γ) (u v : Matrix B A ℚ) : HSFormal.sheet g (u + v) = HSFormal.sheet g u + HSFormal.sheet g v := by
  ext p q; by_cases hq : q.2 = p.2 * g <;> simp [hq]

theorem sheet_smul (g : Γ) (c : ℚ) (u : Matrix B A ℚ) : HSFormal.sheet g (c • u) = c • HSFormal.sheet g u := by
  ext p q; by_cases hq : q.2 = p.2 * g <;> simp [hq]

theorem sheet_neg (g : Γ) (u : Matrix B A ℚ) : HSFormal.sheet g (-u) = -HSFormal.sheet g u := by
  ext p q; by_cases hq : q.2 = p.2 * g <;> simp [hq]

theorem sheet_sub (g : Γ) (u v : Matrix B A ℚ) : HSFormal.sheet g (u - v) = HSFormal.sheet g u - HSFormal.sheet g v := by
  ext p q; by_cases hq : q.2 = p.2 * g <;> simp [hq]

@[simp]
theorem sheet_one_one [DecidableEq A] : HSFormal.sheet (1 : Γ) (1 : Matrix A A ℚ) = 1 := by
  ext ⟨b, s'⟩ ⟨a, s⟩
  simp only [sheet_apply, mul_one, one_apply, Prod.mk.injEq]
  by_cases hs : s = s'
  · subst hs; simp
  · have : s' ≠ s := Ne.symm hs
    simp [hs, this]

theorem sheet_mul [Fintype B] [Fintype Γ] (g h : Γ) (w : Matrix C B ℚ) (u : Matrix B A ℚ) :
    HSFormal.sheet g w * HSFormal.sheet h u = HSFormal.sheet (g * h) (w * u) := by
  ext ⟨c, s''⟩ ⟨a, s⟩
  simp only [mul_apply, sheet_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_assoc]
  by_cases hs : s = s'' * (g * h) <;> simp [hs]

theorem sheet_transpose (g : Γ) (u : Matrix B A ℚ) : (HSFormal.sheet g u)ᵀ = HSFormal.sheet g⁻¹ uᵀ := by
  ext ⟨a, s⟩ ⟨b, s'⟩
  have : s = s' * g ↔ s' = s * g⁻¹ := by
    constructor <;> rintro rfl <;> simp
  simp only [transpose_apply, sheet_apply, this]

theorem isEquivariant_sheet {m n : ℕ} (g : Γ) (u : Matrix (Fin n) (Fin m) ℚ) :
    HSFormal.IsEquivariant (HSFormal.sheet g u) := by
  intro x b' b
  simp only [sheet_apply, mul_assoc, mul_right_inj]

theorem eq_sum_sheet [Fintype Γ] {m n : ℕ} {u : Matrix (Fin n × Γ) (Fin m × Γ) ℚ}
    (hu : HSFormal.IsEquivariant u) : u = ∑ g, HSFormal.sheet g (Matrix.of fun k' k ↦ u (k', 1) (k, g)) := by
  ext ⟨k', s'⟩ ⟨k, s⟩
  rw [Matrix.sum_apply, Finset.sum_eq_single (s'⁻¹ * s)]
  · have := hu s' (k', 1) (k, s'⁻¹ * s)
    simp only [mul_one, mul_inv_cancel_left] at this
    simp [this]
  · intro g _ hg
    rw [sheet_apply, if_neg]
    rintro rfl
    exact hg (by simp)
  · simp

variable {H X : Type*} [Group H] [MulAction H X] [PseudoEMetricSpace X]

protected def sheetLabel (ρ : Γ →* H) (ℓ : A → X) (q : A × Γ) : X :=
  ρ q.2 • ℓ q.1

theorem prop_sheet [IsIsometricSMul H X] (ρ : Γ →* H) (g : Γ) (u : Matrix B A ℚ)
    (source : A → X) (target : B → X) :
    HSFormal.prop (HSFormal.sheet g u) (HSFormal.sheetLabel ρ source) (HSFormal.sheetLabel ρ target) =
      HSFormal.graphProp (ρ g) u source target := by
  refine le_antisymm (prop_le_iff.mpr fun p q hpq ↦ ?_) (prop_le_iff.mpr fun b a hba ↦ ?_)
  · obtain ⟨hq, hu⟩ := sheet_apply_ne_zero hpq
    calc edist (HSFormal.sheetLabel ρ target p) (HSFormal.sheetLabel ρ source q)
        = edist (target p.1) (ρ g • source q.1) := by
          rw [HSFormal.sheetLabel, HSFormal.sheetLabel, hq, map_mul, ← smul_smul, edist_smul_left]
      _ ≤ _ := edist_le_graphProp hu
  · have : HSFormal.sheet g u (b, 1) (a, g) ≠ 0 := by simpa using hba
    simpa [HSFormal.sheetLabel] using edist_le_prop (source := HSFormal.sheetLabel ρ source)
      (target := HSFormal.sheetLabel ρ target) this

end Sheet

section Families

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)]
  {π : ∀ i, G i →* H} {X : Type u} [MulAction H X] [PseudoEMetricSpace X]

namespace AsymptoticObject

protected abbrev ScalarFamily (M N : HSFormal.AsymptoticObject π X) : Type :=
  ∀ i, Matrix (Fin (N.rank i)) (Fin (M.rank i)) ℚ

protected abbrev GraphFamily (J : ℕ → Type*) (M N : HSFormal.AsymptoticObject π X) :=
  ∀ i, J i → Matrix (Fin (N.rank i)) (Fin (M.rank i)) ℚ

omit [PseudoEMetricSpace X] in
theorem fullLabel_eq_sheetLabel (M : HSFormal.AsymptoticObject π X) (i : ℕ) :
    M.fullLabel i = HSFormal.sheetLabel (π i) (M.label i) :=
  rfl

variable {M N P : HSFormal.AsymptoticObject π X} {J J' : ℕ → Type*}

protected def IsGraphType (g : ∀ i, G i) (u : AsymptoticObject.ScalarFamily M N) : Prop :=
  Tendsto (fun i ↦ HSFormal.graphProp (π i (g i)) (u i) (M.label i) (N.label i)) atTop (𝓝 0)

private def sheetFamily (g : ∀ i, G i) (u : AsymptoticObject.ScalarFamily M N) : AsymptoticObject.Family M N :=
  fun i ↦ HSFormal.sheet (g i) (u i)

protected def graphPropSeq (τ : ∀ i, J i → G i) (a : AsymptoticObject.GraphFamily J M N) (i : ℕ) : ℝ≥0∞ :=
  ⨆ j, HSFormal.graphProp (π i (τ i j)) (a i j) (M.label i) (N.label i)

protected def HasGraphType (τ : ∀ i, J i → G i) (a : AsymptoticObject.GraphFamily J M N) : Prop :=
  Tendsto (AsymptoticObject.graphPropSeq τ a) atTop (𝓝 0)

theorem graphProp_le_graphPropSeq (τ : ∀ i, J i → G i) (a : AsymptoticObject.GraphFamily J M N) (i : ℕ)
    (j : J i) : HSFormal.graphProp (π i (τ i j)) (a i j) (M.label i) (N.label i) ≤ AsymptoticObject.graphPropSeq τ a i :=
  le_iSup (fun j ↦ HSFormal.graphProp (π i (τ i j)) (a i j) (M.label i) (N.label i)) j

namespace IsGraphType

variable {g : ∀ i, G i} {u u' : AsymptoticObject.ScalarFamily M N}

theorem add (hu : AsymptoticObject.IsGraphType g u) (hu' : AsymptoticObject.IsGraphType g u') : AsymptoticObject.IsGraphType g (u + u') :=
  tendsto_zero_of_le (by simpa using hu.max hu') fun _ ↦ graphProp_add_le _

theorem smul (c : ℚ) (hu : AsymptoticObject.IsGraphType g u) : AsymptoticObject.IsGraphType g (c • u) :=
  tendsto_zero_of_le hu fun _ ↦ graphProp_smul_le _ c

theorem neg (hu : AsymptoticObject.IsGraphType g u) : AsymptoticObject.IsGraphType g (-u) := by
  simpa [AsymptoticObject.IsGraphType] using hu

theorem sub (hu : AsymptoticObject.IsGraphType g u) (hu' : AsymptoticObject.IsGraphType g u') : AsymptoticObject.IsGraphType g (u - u') := by
  simpa [sub_eq_add_neg] using hu.add hu'.neg

end IsGraphType

theorem isGraphType_one (M : HSFormal.AsymptoticObject π X) :
    AsymptoticObject.IsGraphType (M := M) (N := M) 1 fun _ ↦ 1 :=
  tendsto_zero_of_forall_eq_zero fun i ↦ by simp [prop_one]

theorem isGraphType_one_iff {u : AsymptoticObject.ScalarFamily M N} :
    AsymptoticObject.IsGraphType 1 u ↔ Tendsto (fun i ↦ HSFormal.prop (u i) (M.label i) (N.label i)) atTop (𝓝 0) := by
  simp [AsymptoticObject.IsGraphType]

namespace HasGraphType

variable {τ : ∀ i, J i → G i} {a a' : AsymptoticObject.GraphFamily J M N}

theorem apply (ha : AsymptoticObject.HasGraphType τ a) (j : ∀ i, J i) :
    AsymptoticObject.IsGraphType (fun i ↦ τ i (j i)) (fun i ↦ a i (j i)) :=
  tendsto_zero_of_le ha fun i ↦ graphProp_le_graphPropSeq τ a i (j i)

theorem reindex (ha : AsymptoticObject.HasGraphType τ a) (e : ∀ i, J' i → J i) :
    AsymptoticObject.HasGraphType (fun i j ↦ τ i (e i j)) (fun i j ↦ a i (e i j)) :=
  tendsto_zero_of_le ha fun i ↦ iSup_le fun j ↦ graphProp_le_graphPropSeq τ a i (e i j)

theorem add (ha : AsymptoticObject.HasGraphType τ a) (ha' : AsymptoticObject.HasGraphType τ a') :
    AsymptoticObject.HasGraphType τ (fun i j ↦ a i j + a' i j) :=
  tendsto_zero_of_le (by simpa using ha.max ha') fun i ↦ iSup_le fun j ↦
    (graphProp_add_le _).trans (max_le_max (graphProp_le_graphPropSeq τ a i j)
      (graphProp_le_graphPropSeq τ a' i j))

theorem smul (c : ∀ i, J i → ℚ) (ha : AsymptoticObject.HasGraphType τ a) :
    AsymptoticObject.HasGraphType τ (fun i j ↦ c i j • a i j) :=
  tendsto_zero_of_le ha fun i ↦ iSup_le fun j ↦
    (graphProp_smul_le _ _).trans (graphProp_le_graphPropSeq τ a i j)

theorem neg (ha : AsymptoticObject.HasGraphType τ a) : AsymptoticObject.HasGraphType τ (fun i j ↦ -a i j) := by
  have : AsymptoticObject.graphPropSeq τ (fun i j ↦ -a i j) = AsymptoticObject.graphPropSeq τ a := funext fun i ↦ by
    simp [AsymptoticObject.graphPropSeq]
  rwa [AsymptoticObject.HasGraphType, this]

theorem sub (ha : AsymptoticObject.HasGraphType τ a) (ha' : AsymptoticObject.HasGraphType τ a') :
    AsymptoticObject.HasGraphType τ (fun i j ↦ a i j - a' i j) := by
  simpa [sub_eq_add_neg] using ha.add ha'.neg

end HasGraphType

theorem hasGraphType_one (M : HSFormal.AsymptoticObject π X) :
    AsymptoticObject.HasGraphType (J := J) (M := M) (N := M) (fun _ _ ↦ 1) fun _ _ ↦ 1 :=
  tendsto_zero_of_forall_eq_zero fun i ↦ le_antisymm (iSup_le fun _ ↦ by simp [prop_one]) bot_le

private def graphSumFamily [∀ i, Fintype (J i)] (τ : ∀ i, J i → G i) (a : AsymptoticObject.GraphFamily J M N) :
    AsymptoticObject.Family M N :=
  fun i ↦ ∑ j, HSFormal.sheet (τ i j) (a i j)

variable [IsIsometricSMul H X]

theorem propSeq_sheetFamily (g : ∀ i, G i) (u : AsymptoticObject.ScalarFamily M N) (i : ℕ) :
    AsymptoticObject.propSeq M N (sheetFamily g u) i = HSFormal.graphProp (π i (g i)) (u i) (M.label i) (N.label i) :=
  prop_sheet (π i) (g i) (u i) (M.label i) (N.label i)

theorem isControlled_sheetFamily_iff {g : ∀ i, G i} {u : AsymptoticObject.ScalarFamily M N} :
    AsymptoticObject.IsControlled M N (sheetFamily g u) ↔ AsymptoticObject.IsGraphType g u := by
  have : AsymptoticObject.propSeq M N (sheetFamily g u) =
      fun i ↦ HSFormal.graphProp (π i (g i)) (u i) (M.label i) (N.label i) :=
    funext (propSeq_sheetFamily g u)
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun i ↦ isEquivariant_sheet _ _, ?_⟩⟩
  · have h' := h.tendsto_prop
    rwa [this] at h'
  · rw [this]; exact h

namespace IsGraphType

variable {g h : ∀ i, G i} {u : AsymptoticObject.ScalarFamily M N}

theorem comp {v : AsymptoticObject.ScalarFamily N P} (hu : AsymptoticObject.IsGraphType g u) (hv : AsymptoticObject.IsGraphType h v) :
    AsymptoticObject.IsGraphType (fun i ↦ h i * g i) (fun i ↦ v i * u i) :=
  tendsto_zero_of_le (by simpa using Filter.Tendsto.add hu hv) fun i ↦ by
    rw [map_mul]; exact graphProp_mul_le _ _ _ _ _ _ _

theorem transpose (hu : AsymptoticObject.IsGraphType g u) :
    AsymptoticObject.IsGraphType (M := N) (N := M) (fun i ↦ (g i)⁻¹) (fun i ↦ (u i)ᵀ) := by
  simpa [AsymptoticObject.IsGraphType] using hu

end IsGraphType

namespace HasGraphType

variable {τ : ∀ i, J i → G i} {a : AsymptoticObject.GraphFamily J M N}

theorem comp {τ' : ∀ i, J i → G i} {b : AsymptoticObject.GraphFamily J N P} (ha : AsymptoticObject.HasGraphType τ a)
    (hb : AsymptoticObject.HasGraphType τ' b) :
    AsymptoticObject.HasGraphType (fun i j ↦ τ' i j * τ i j) (fun i j ↦ b i j * a i j) :=
  tendsto_zero_of_le (by simpa using Filter.Tendsto.add ha hb) fun i ↦ iSup_le fun j ↦ by
    rw [map_mul]
    exact (graphProp_mul_le _ _ _ _ _ _ _).trans (add_le_add
      (graphProp_le_graphPropSeq τ a i j) (graphProp_le_graphPropSeq τ' b i j))

theorem prodComp {τ' : ∀ i, J' i → G i} {b : AsymptoticObject.GraphFamily J' N P} (ha : AsymptoticObject.HasGraphType τ a)
    (hb : AsymptoticObject.HasGraphType τ' b) :
    AsymptoticObject.HasGraphType (J := fun i ↦ J i × J' i) (fun i p ↦ τ' i p.2 * τ i p.1)
      (fun i p ↦ b i p.2 * a i p.1) :=
  tendsto_zero_of_le (by simpa using Filter.Tendsto.add ha hb) fun i ↦ iSup_le fun p ↦ by
    rw [map_mul]
    exact (graphProp_mul_le _ _ _ _ _ _ _).trans (add_le_add
      (graphProp_le_graphPropSeq τ a i p.1) (graphProp_le_graphPropSeq τ' b i p.2))

theorem transpose (ha : AsymptoticObject.HasGraphType τ a) :
    AsymptoticObject.HasGraphType (M := N) (N := M) (fun i j ↦ (τ i j)⁻¹) (fun i j ↦ (a i j)ᵀ) := by
  have : AsymptoticObject.graphPropSeq (M := N) (N := M) (fun i j ↦ (τ i j)⁻¹) (fun i j ↦ (a i j)ᵀ) =
      AsymptoticObject.graphPropSeq τ a := funext fun i ↦ by simp [AsymptoticObject.graphPropSeq]
  rwa [AsymptoticObject.HasGraphType, this]

end HasGraphType

variable [∀ i, Fintype (G i)]

protected def sheetHom (g : ∀ i, G i) (u : AsymptoticObject.ScalarFamily M N) (hu : AsymptoticObject.IsGraphType g u) : M ⟶ N :=
  ⟨sheetFamily g u, isControlled_sheetFamily_iff.mpr hu⟩

@[simp]
theorem sheetHom_val (g : ∀ i, G i) (u : AsymptoticObject.ScalarFamily M N) (hu : AsymptoticObject.IsGraphType g u) (i : ℕ) :
    (AsymptoticObject.sheetHom g u hu).1 i = HSFormal.sheet (g i) (u i) :=
  rfl

theorem sheetHom_comp {g h : ∀ i, G i} {u : AsymptoticObject.ScalarFamily M N} {v : AsymptoticObject.ScalarFamily N P}
    (hu : AsymptoticObject.IsGraphType g u) (hv : AsymptoticObject.IsGraphType h v) :
    AsymptoticObject.sheetHom g u hu ≫ AsymptoticObject.sheetHom h v hv = AsymptoticObject.sheetHom _ _ (hu.comp hv) :=
  hom_ext fun _ ↦ sheet_mul _ _ _ _

@[simp]
theorem sheetHom_one (M : HSFormal.AsymptoticObject π X) : AsymptoticObject.sheetHom 1 _ (isGraphType_one M) = 𝟙 M :=
  hom_ext fun _ ↦ sheet_one_one

theorem sheetHom_add {g : ∀ i, G i} {u u' : AsymptoticObject.ScalarFamily M N} (hu : AsymptoticObject.IsGraphType g u)
    (hu' : AsymptoticObject.IsGraphType g u') : AsymptoticObject.sheetHom g u hu + AsymptoticObject.sheetHom g u' hu' = AsymptoticObject.sheetHom g _ (hu.add hu') :=
  hom_ext fun _ ↦ (sheet_add _ _ _).symm

theorem sheetHom_smul {g : ∀ i, G i} {u : AsymptoticObject.ScalarFamily M N} (hu : AsymptoticObject.IsGraphType g u) (c : ℚ) :
    c • AsymptoticObject.sheetHom g u hu = AsymptoticObject.sheetHom g _ (hu.smul c) :=
  hom_ext fun _ ↦ (sheet_smul _ _ _).symm

theorem sheetHom_sub {g : ∀ i, G i} {u u' : AsymptoticObject.ScalarFamily M N} (hu : AsymptoticObject.IsGraphType g u)
    (hu' : AsymptoticObject.IsGraphType g u') : AsymptoticObject.sheetHom g u hu - AsymptoticObject.sheetHom g u' hu' = AsymptoticObject.sheetHom g _ (hu.sub hu') :=
  hom_ext fun _ ↦ (sheet_sub _ _ _).symm

theorem transpose_sheetHom {g : ∀ i, G i} {u : AsymptoticObject.ScalarFamily M N} (hu : AsymptoticObject.IsGraphType g u) :
    HSFormal.AsymptoticObject.transpose (AsymptoticObject.sheetHom g u hu) = AsymptoticObject.sheetHom _ _ hu.transpose :=
  hom_ext fun _ ↦ sheet_transpose _ _

variable [∀ i, Fintype (J i)] [∀ i, Fintype (J' i)] {τ : ∀ i, J i → G i}

omit [∀ i, Fintype (G i)] in
theorem propSeq_graphSumFamily_le (a : AsymptoticObject.GraphFamily J M N) (i : ℕ) :
    AsymptoticObject.propSeq M N (graphSumFamily τ a) i ≤ AsymptoticObject.graphPropSeq τ a i :=
  (prop_sum_le _ _).trans <| iSup₂_le fun j _ ↦ by
    rw [fullLabel_eq_sheetLabel, fullLabel_eq_sheetLabel, prop_sheet]
    exact graphProp_le_graphPropSeq τ a i j

omit [∀ i, Fintype (G i)] in

theorem HasGraphType.isControlled_sum {a : AsymptoticObject.GraphFamily J M N} (ha : AsymptoticObject.HasGraphType τ a) :
    AsymptoticObject.IsControlled M N (graphSumFamily τ a) :=
  ⟨fun i ↦ Finset.sum_induction _ HSFormal.IsEquivariant (fun _ _ ↦ HSFormal.IsEquivariant.add)
      HSFormal.IsEquivariant.zero fun j _ ↦ isEquivariant_sheet (τ i j) (a i j),
    tendsto_zero_of_le ha (propSeq_graphSumFamily_le a)⟩

protected def graphSum (τ : ∀ i, J i → G i) (a : AsymptoticObject.GraphFamily J M N) (ha : AsymptoticObject.HasGraphType τ a) : M ⟶ N :=
  ⟨graphSumFamily τ a, ha.isControlled_sum⟩

@[simp]
theorem graphSum_val (a : AsymptoticObject.GraphFamily J M N) (ha : AsymptoticObject.HasGraphType τ a) (i : ℕ) :
    (AsymptoticObject.graphSum τ a ha).1 i = ∑ j, HSFormal.sheet (τ i j) (a i j) :=
  rfl

theorem graphSum_id_apply (a : AsymptoticObject.GraphFamily G M N) (ha : AsymptoticObject.HasGraphType (fun _ ↦ id) a) (i : ℕ)
    (p : Fin (N.rank i) × G i) (q : Fin (M.rank i) × G i) :
    (AsymptoticObject.graphSum _ a ha).1 i p q = a i (p.2⁻¹ * q.2) p.1 q.1 := by
  rw [graphSum_val, Matrix.sum_apply, Finset.sum_eq_single (p.2⁻¹ * q.2)]
  · simp
  · intro g _ hg
    rw [sheet_apply, if_neg]
    intro h
    exact hg (by simp [h])
  · simp

theorem graphSum_comp {τ' : ∀ i, J' i → G i} {a : AsymptoticObject.GraphFamily J M N} {b : AsymptoticObject.GraphFamily J' N P}
    (ha : AsymptoticObject.HasGraphType τ a) (hb : AsymptoticObject.HasGraphType τ' b) :
    AsymptoticObject.graphSum τ a ha ≫ AsymptoticObject.graphSum τ' b hb = AsymptoticObject.graphSum _ _ (ha.prodComp hb) := by
  refine hom_ext fun i ↦ ?_
  simp only [comp_val, graphSum_val, Matrix.sum_mul, Matrix.mul_sum, sheet_mul,
    Fintype.sum_prod_type]

theorem graphSum_add {a a' : AsymptoticObject.GraphFamily J M N} (ha : AsymptoticObject.HasGraphType τ a)
    (ha' : AsymptoticObject.HasGraphType τ a') : AsymptoticObject.graphSum τ a ha + AsymptoticObject.graphSum τ a' ha' = AsymptoticObject.graphSum τ _ (ha.add ha') :=
  hom_ext fun i ↦ by simp [sheet_add, Finset.sum_add_distrib]

theorem graphSum_smul {a : AsymptoticObject.GraphFamily J M N} (ha : AsymptoticObject.HasGraphType τ a) (c : ℚ) :
    c • AsymptoticObject.graphSum τ a ha = AsymptoticObject.graphSum τ _ (ha.smul fun _ _ ↦ c) :=
  hom_ext fun i ↦ by simp [sheet_smul, Finset.smul_sum]

theorem graphSum_sub {a a' : AsymptoticObject.GraphFamily J M N} (ha : AsymptoticObject.HasGraphType τ a)
    (ha' : AsymptoticObject.HasGraphType τ a') : AsymptoticObject.graphSum τ a ha - AsymptoticObject.graphSum τ a' ha' = AsymptoticObject.graphSum τ _ (ha.sub ha') :=
  hom_ext fun i ↦ by simp [sheet_sub, Finset.sum_sub_distrib]

theorem transpose_graphSum {a : AsymptoticObject.GraphFamily J M N} (ha : AsymptoticObject.HasGraphType τ a) :
    HSFormal.AsymptoticObject.transpose (AsymptoticObject.graphSum τ a ha) = AsymptoticObject.graphSum _ _ ha.transpose :=
  hom_ext fun i ↦ by simp [Matrix.transpose_sum, sheet_transpose]

protected def graphAverage (A : AsymptoticObject.GraphFamily G M M) (hA : AsymptoticObject.HasGraphType (fun _ ↦ id) A) : M ⟶ M :=
  AsymptoticObject.graphSum _ _ (hA.smul fun i _ ↦ (Fintype.card (G i) : ℚ)⁻¹)

end AsymptoticObject

end Families

section FreeSheet

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  {π : ∀ i, G i →* H} {X : Type u} [MulAction H X] [PseudoEMetricSpace X] [IsIsometricSMul H X]

variable (H) in

protected abbrev scalarHom : ∀ _ : ℕ, Unit →* H := fun _ ↦ 1

theorem infEDist_smul_of_invariant {Z : Set X} (hZ : ∀ h : H, h • Z = Z) (h : H) (x : X) :
    infEDist (h • x) Z = infEDist x Z := by
  conv_lhs => rw [← hZ h]
  exact infEDist_smul h x Z

namespace AsymptoticObject

omit [∀ i, Fintype (G i)] in

theorem supportDist_eq_iSup_label {Z : Set X} (hZ : ∀ h : H, h • Z = Z)
    (M : HSFormal.AsymptoticObject π X) (i : ℕ) :
    M.supportDist Z i = ⨆ k, infEDist (M.label i k) Z := by
  refine le_antisymm (iSup_le fun b ↦ ?_) (iSup_le fun k ↦ ?_)
  · rw [AsymptoticObject.fullLabel, infEDist_smul_of_invariant hZ]
    exact le_iSup (fun k ↦ infEDist (M.label i k) Z) b.1
  · simpa using infEDist_le_supportDist (S := Z) (M := M) i (k, 1)

variable (π) in

protected abbrev freeSheetObj (M : HSFormal.AsymptoticObject (HSFormal.scalarHom H) X) : HSFormal.AsymptoticObject π X :=
  ⟨M.rank, M.label⟩

variable {M N P : HSFormal.AsymptoticObject (HSFormal.scalarHom H) X}

omit [∀ i, Fintype (G i)] in
theorem isSupported_freeSheetObj_iff {Z : Set X} (hZ : ∀ h : H, h • Z = Z) :
    (AsymptoticObject.freeSheetObj π M).IsSupported Z ↔ M.IsSupported Z := by
  rw [AsymptoticObject.IsSupported, AsymptoticObject.IsSupported, funext (supportDist_eq_iSup_label hZ (AsymptoticObject.freeSheetObj π M)),
    funext (supportDist_eq_iSup_label hZ M)]

variable (π) in

protected def scalarMatrix (f : AsymptoticObject.Family M N) : AsymptoticObject.ScalarFamily (AsymptoticObject.freeSheetObj π M) (AsymptoticObject.freeSheetObj π N) :=
  fun i ↦ Matrix.of fun k' k ↦ f i (k', ()) (k, ())

omit [IsIsometricSMul H X] [∀ i, Fintype (G i)] in
theorem prop_scalarMatrix (f : AsymptoticObject.Family M N) (i : ℕ) :
    HSFormal.prop (AsymptoticObject.scalarMatrix π f i) (M.label i) (N.label i) = AsymptoticObject.propSeq M N f i := by
  refine le_antisymm (prop_le_iff.mpr fun k' k h ↦ ?_) (prop_le_iff.mpr fun b a h ↦ ?_)
  · simpa [AsymptoticObject.fullLabel, AsymptoticObject.propSeq] using
      edist_le_prop (source := M.fullLabel i) (target := N.fullLabel i) h
  · simpa [AsymptoticObject.fullLabel] using edist_le_prop (source := M.label i) (target := N.label i)
      (u := AsymptoticObject.scalarMatrix π f i) (b := b.1) (a := a.1) h

omit [IsIsometricSMul H X] [∀ i, Fintype (G i)] in
theorem isGraphType_scalarMatrix (f : M ⟶ N) : AsymptoticObject.IsGraphType 1 (AsymptoticObject.scalarMatrix π f.1) :=
  isGraphType_one_iff.mpr <| (tendsto_propSeq f).congr fun i ↦ (prop_scalarMatrix f.1 i).symm

omit [IsIsometricSMul H X] [∀ i, Fintype (G i)] in
theorem scalarMatrix_id (i : ℕ) : AsymptoticObject.scalarMatrix π (𝟙 M : M ⟶ M).1 i = 1 := by
  ext k' k
  by_cases h : k' = k
  · simp [AsymptoticObject.scalarMatrix, one_apply, h]
  · simp [AsymptoticObject.scalarMatrix, one_apply, h] <;> exact fun e ↦ h (congrArg Prod.fst e)

omit [IsIsometricSMul H X] [∀ i, Fintype (G i)] in
theorem scalarMatrix_comp (f : M ⟶ N) (g : N ⟶ P) (i : ℕ) :
    AsymptoticObject.scalarMatrix π (f ≫ g).1 i = AsymptoticObject.scalarMatrix π g.1 i * AsymptoticObject.scalarMatrix π f.1 i := by
  ext k'' k
  simp [AsymptoticObject.scalarMatrix, mul_apply, Fintype.sum_prod_type]

variable (π) in

protected abbrev freeSheet : HSFormal.AsymptoticObject (HSFormal.scalarHom H) X ⥤ HSFormal.AsymptoticObject π X where
  obj := AsymptoticObject.freeSheetObj π
  map f := AsymptoticObject.sheetHom 1 _ (isGraphType_scalarMatrix f)
  map_id M := hom_ext fun i ↦ by
    simp only [sheetHom_val, id_val, Pi.one_apply, scalarMatrix_id, sheet_one_one]
  map_comp f g := hom_ext fun i ↦ by
    simp only [sheetHom_val, comp_val, Pi.one_apply, scalarMatrix_comp, sheet_mul, mul_one]

theorem freeSheet_map (f : M ⟶ N) :
    (AsymptoticObject.freeSheet π).map f = AsymptoticObject.sheetHom 1 _ (isGraphType_scalarMatrix f) :=
  rfl

theorem freeSheet_map_transpose (f : M ⟶ N) :
    (AsymptoticObject.freeSheet π).map (HSFormal.AsymptoticObject.transpose f) =
      HSFormal.AsymptoticObject.transpose ((AsymptoticObject.freeSheet π).map f) :=
  hom_ext fun i ↦ by
    change HSFormal.sheet 1 (AsymptoticObject.scalarMatrix π (HSFormal.AsymptoticObject.transpose f).1 i) =
      (HSFormal.sheet 1 (AsymptoticObject.scalarMatrix π f.1 i))ᵀ
    rw [sheet_transpose, inv_one]
    rfl

end AsymptoticObject

open AsymptoticObject

namespace AsymptoticCategory

variable (π) in

protected def freeSheet : HSFormal.AsymptoticCategory (HSFormal.scalarHom H) X ⥤ HSFormal.AsymptoticCategory π X :=
  CategoryTheory.Quotient.lift _ (HSFormal.AsymptoticObject.freeSheet π ⋙ AsymptoticCategory.functor) fun _ _ f g h ↦
    (functor_map_eq_iff _ _).mpr <| h.mono fun i hi ↦ by
      simp only [HSFormal.AsymptoticObject.freeSheet_map, sheetHom_val]
      congr 1
      ext k' k
      simp [AsymptoticObject.scalarMatrix, hi]

theorem freeSheet_map_functor_map {M N : HSFormal.AsymptoticObject (HSFormal.scalarHom H) X} (f : M ⟶ N) :
    (AsymptoticCategory.freeSheet π).map (AsymptoticCategory.functor.map f) = AsymptoticCategory.functor.map ((HSFormal.AsymptoticObject.freeSheet π).map f) :=
  rfl

protected instance freeSheet_additive : (AsymptoticCategory.freeSheet (X := X) π).Additive where
  map_add {A B φ ψ} := by
    obtain ⟨f, rfl⟩ := exists_rep φ
    obtain ⟨g, rfl⟩ := exists_rep ψ
    rw [← Functor.map_add, freeSheet_map_functor_map, freeSheet_map_functor_map,
      freeSheet_map_functor_map]
    erw [← Functor.map_add]
    congr 1
    refine hom_ext fun i ↦ ?_
    change HSFormal.sheet (1 : G i) (AsymptoticObject.scalarMatrix π (f + g).1 i) =
      HSFormal.sheet (1 : G i) (AsymptoticObject.scalarMatrix π f.1 i) + HSFormal.sheet (1 : G i) (AsymptoticObject.scalarMatrix π g.1 i)
    rw [← sheet_add]
    congr 1

theorem freeSheet_map_transpose {A B : HSFormal.AsymptoticCategory (HSFormal.scalarHom H) X} (φ : A ⟶ B) :
    (AsymptoticCategory.freeSheet π).map (AsymptoticCategory.transpose φ) = AsymptoticCategory.transpose ((AsymptoticCategory.freeSheet π).map φ) := by
  obtain ⟨f, rfl⟩ := exists_rep φ
  rw [transpose_map, freeSheet_map_functor_map, freeSheet_map_functor_map,
    HSFormal.AsymptoticObject.freeSheet_map_transpose]
  erw [transpose_map]

variable {Z : Set X}

theorem InIdeal.freeSheet_map (hZ : ∀ h : H, h • Z = Z) {A B : HSFormal.AsymptoticCategory (HSFormal.scalarHom H) X}
    {φ : A ⟶ B} (h : AsymptoticCategory.InIdeal Z φ) : AsymptoticCategory.InIdeal Z ((AsymptoticCategory.freeSheet π).map φ) := by
  obtain ⟨W, hW, u, v, rfl⟩ := h
  exact ⟨(AsymptoticCategory.freeSheet π).obj W, (isSupported_freeSheetObj_iff hZ).mpr hW, (AsymptoticCategory.freeSheet π).map u,
    (AsymptoticCategory.freeSheet π).map v, by simp⟩

end AsymptoticCategory

variable (π) in

protected def ExteriorCategory.freeSheet {Z : Set X} (hZ : ∀ h : H, h • Z = Z) :
    HSFormal.ExteriorCategory (HSFormal.scalarHom H) Z ⥤ HSFormal.ExteriorCategory π Z :=
  CategoryTheory.Quotient.lift _ (HSFormal.AsymptoticCategory.freeSheet π ⋙ HSFormal.ExteriorCategory.functor)
    fun _ _ φ ψ h ↦ (HSFormal.ExteriorCategory.functor_map_eq_iff _ _).mpr <| by
      rw [← Functor.map_sub]
      exact h.freeSheet_map hZ

end FreeSheet

section Exterior

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  {π : ∀ i, G i →* H} {X : Type u} [MulAction H X] [PseudoEMetricSpace X] [IsIsometricSMul H X]
  {Z : Set X} {M N : HSFormal.AsymptoticObject π X} {J : ℕ → Type*} [∀ i, Fintype (J i)]
  {τ : ∀ i, J i → G i}

open AsymptoticObject AsymptoticCategory

theorem inIdeal_graphSum (hZ : ∀ h : H, h • Z = Z) {a : AsymptoticObject.GraphFamily J M N}
    (ha : AsymptoticObject.HasGraphType τ a) {r : ℕ → ℝ≥0∞} (hr : Tendsto r atTop (𝓝 0))
    (hend : ∀ i j c b, a i j c b ≠ 0 →
      infEDist (N.label i c) Z ≤ r i ∧ infEDist (M.label i b) Z ≤ r i) :
    AsymptoticCategory.InIdeal Z (AsymptoticCategory.functor.map (AsymptoticObject.graphSum τ a ha)) := by
  rw [inIdeal_map_iff]
  refine tendsto_zero_of_le hr fun i ↦ endpointDist_le_iff.mpr fun p q hpq ↦ ?_
  rw [graphSum_val, Matrix.sum_apply] at hpq
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpq
  simpa [AsymptoticObject.fullLabel, infEDist_smul_of_invariant hZ] using
    hend i j p.1 q.1 (sheet_apply_ne_zero hj).2

theorem exterior_graphSum_eq (hZ : ∀ h : H, h • Z = Z) {a a' : AsymptoticObject.GraphFamily J M N}
    (ha : AsymptoticObject.HasGraphType τ a) (ha' : AsymptoticObject.HasGraphType τ a') {r : ℕ → ℝ≥0∞}
    (hr : Tendsto r atTop (𝓝 0))
    (hend : ∀ i j c b, (a i j - a' i j) c b ≠ 0 →
      infEDist (N.label i c) Z ≤ r i ∧ infEDist (M.label i b) Z ≤ r i) :
    (HSFormal.ExteriorCategory.functor (Z := Z)).map (AsymptoticCategory.functor.map (AsymptoticObject.graphSum τ a ha)) =
      HSFormal.ExteriorCategory.functor.map (AsymptoticCategory.functor.map (AsymptoticObject.graphSum τ a' ha')) := by
  rw [HSFormal.ExteriorCategory.functor_map_eq_iff, ← Functor.map_sub, graphSum_sub]
  exact inIdeal_graphSum hZ _ hr hend

theorem inIdeal_sheetHom (hZ : ∀ h : H, h • Z = Z) {g : ∀ i, G i} {u : AsymptoticObject.ScalarFamily M N}
    (hu : AsymptoticObject.IsGraphType g u) {r : ℕ → ℝ≥0∞} (hr : Tendsto r atTop (𝓝 0))
    (hend : ∀ i c b, u i c b ≠ 0 →
      infEDist (N.label i c) Z ≤ r i ∧ infEDist (M.label i b) Z ≤ r i) :
    AsymptoticCategory.InIdeal Z (AsymptoticCategory.functor.map (AsymptoticObject.sheetHom g u hu)) := by
  rw [inIdeal_map_iff]
  refine tendsto_zero_of_le hr fun i ↦ endpointDist_le_iff.mpr fun p q hpq ↦ ?_
  simpa [AsymptoticObject.fullLabel, infEDist_smul_of_invariant hZ] using
    hend i p.1 q.1 (sheet_apply_ne_zero hpq).2

end Exterior

section Band

variable {Y : Type*} [PseudoMetricSpace Y] {A B C : Type*} [Fintype B]

protected def farProj (far : B → Prop) : Matrix B B ℚ :=
  diagonal fun b ↦ if far b then 1 else 0

omit [Fintype B] in

private def reachBand (far : B → Prop) (middle : B → Y) (y : Y) (t κ r : ℝ) : Set B :=
  {b | far b ∧ dist (middle b) y ≤ t + κ + r}

omit [Fintype B] in

theorem reachBand_bounds {far : B → Prop} {middle : B → Y} {y : Y} {t κ r : ℝ}
    (hfar : ∀ b, far b → t < dist (middle b) y) {b : B} (hb : b ∈ reachBand far middle y t κ r) :
    t < dist (middle b) y ∧ dist (middle b) y ≤ t + κ + r :=
  ⟨hfar b hb.1, hb.2⟩

theorem farProj_factors_through_reachBand (u : Matrix B A ℚ) (v : Matrix C B ℚ)
    (far : B → Prop) (source : A → Y) (middle : B → Y) (y : Y) (t κ r : ℝ)
    (hu : HSFormal.HasPropagationLE u source middle r) (hsource : ∀ a, dist (source a) y ≤ t + κ) :
    v * (HSFormal.farProj far * u) =
      v.submatrix id ((↑) : reachBand far middle y t κ r → B) * u.submatrix (↑) id := by
  have hsupp : HSFormal.MatrixSupportedBy (HSFormal.farProj far * u)
      (fun b _ ↦ b ∈ reachBand far middle y t κ r) := by
    intro b a hba
    have hfar : far b := by
      by_contra hn
      exact hba (by simp [HSFormal.farProj, diagonal_mul, hn])
    have hu0 : u b a ≠ 0 := fun h0 ↦ hba (by simp [HSFormal.farProj, diagonal_mul, h0])
    refine ⟨hfar, ?_⟩
    calc dist (middle b) y ≤ dist (middle b) (source a) + dist (source a) y := dist_triangle _ _ _
      _ ≤ r + (t + κ) := add_le_add (hu b a hu0) (hsource a)
      _ = t + κ + r := by ring
  rw [matrix_mul_factors_through_supported_rows _ v _ hsupp]
  congr 1
  ext b a
  simp [HSFormal.farProj, diagonal_mul, b.2.1]

theorem sheet_farProj_factors_through_reachBand {Γ : Type*} [Group Γ] [Fintype Γ] (g h : Γ)
    (u : Matrix B A ℚ) (v : Matrix C B ℚ) (far : B → Prop) (source : A → Y) (middle : B → Y)
    (y : Y) (t κ r : ℝ) (hu : HSFormal.HasPropagationLE u source middle r)
    (hsource : ∀ a, dist (source a) y ≤ t + κ) :
    HSFormal.sheet (g * h) (v * (HSFormal.farProj far * u)) =
      HSFormal.sheet g (v.submatrix id ((↑) : reachBand far middle y t κ r → B)) *
        HSFormal.sheet h (u.submatrix (↑) id) := by
  rw [farProj_factors_through_reachBand u v far source middle y t κ r hu hsource]
  exact (sheet_mul g h _ _).symm

variable {H X : Type*} [Group H] [MulAction H X] [PseudoEMetricSpace X] [IsIsometricSMul H X]

theorem farProj_word_bounds {Z : Set X} (hZ : ∀ h : H, h • Z = Z) (g h : H)
    (u : Matrix B A ℚ) (v : Matrix C B ℚ) (far : B → Prop) (fsource : A → Y) (middle : B → Y)
    (y : Y) (t κ r : ℝ) (hu : HSFormal.HasPropagationLE u fsource middle r)
    (hsource : ∀ a, dist (fsource a) y ≤ t + κ) (ℓ : B → X) (source : A → X) (target : C → X)
    (e : ℝ≥0∞) (hband : ∀ b ∈ reachBand far middle y t κ r, ℓ b ∈ Z)
    (hug : ∀ b ∈ reachBand far middle y t κ r, ∀ a, u b a ≠ 0 → edist (ℓ b) (h • source a) ≤ e)
    (hvg : ∀ b ∈ reachBand far middle y t κ r, ∀ c, v c b ≠ 0 →
      edist (target c) (g • ℓ b) ≤ e) :
    HSFormal.graphProp (g * h) (v * (HSFormal.farProj far * u)) source target ≤ e + e ∧
      ∀ c a, (v * (HSFormal.farProj far * u)) c a ≠ 0 →
        infEDist (target c) Z ≤ e ∧ infEDist (source a) Z ≤ e := by
  rw [farProj_factors_through_reachBand u v far fsource middle y t κ r hu hsource]
  set R := reachBand far middle y t κ r
  have hu' : HSFormal.graphProp h (u.submatrix ((↑) : R → B) id) source (ℓ ∘ (↑)) ≤ e :=
    graphProp_le_iff.mpr fun b a hba ↦ hug b b.2 a hba
  have hv' : HSFormal.graphProp g (v.submatrix id ((↑) : R → B)) (ℓ ∘ (↑)) target ≤ e :=
    graphProp_le_iff.mpr fun c b hcb ↦ hvg b b.2 c hcb
  refine ⟨(graphProp_mul_le _ _ _ _ _ _ _).trans (add_le_add hu' hv'), fun c a hca ↦ ?_⟩
  obtain ⟨b, hvb, hub⟩ := matrix_mul_entry_nonzero_witness _ _ c a hca
  have hb : infEDist (ℓ b) Z = 0 := infEDist_zero_of_mem (hband b b.2)
  constructor
  · calc infEDist (target c) Z ≤ infEDist (g • ℓ b) Z + edist (target c) (g • ℓ b) :=
          infEDist_le_infEDist_add_edist
      _ ≤ e := by rw [infEDist_smul_of_invariant hZ, hb, zero_add]; exact hvg b b.2 c hvb
  · calc infEDist (source a) Z = infEDist (h • source a) Z :=
          (infEDist_smul_of_invariant hZ h _).symm
      _ ≤ infEDist (ℓ b) Z + edist (h • source a) (ℓ b) := infEDist_le_infEDist_add_edist
      _ ≤ e := by rw [hb, zero_add, edist_comm]; exact hug b b.2 a hub

end Band

section BandCategory

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  {π : ∀ i, G i →* H} {X : Type u} [MulAction H X] [PseudoEMetricSpace X] [IsIsometricSMul H X]
  {Z : Set X} {M N : HSFormal.AsymptoticObject π X} {J : ℕ → Type*} [∀ i, Fintype (J i)]
  {Y : Type*} [PseudoMetricSpace Y]

open AsymptoticObject AsymptoticCategory

theorem exists_graphSum_farProj_inIdeal (hZ : ∀ h : H, h • Z = Z) {B : ℕ → Type*}
    [∀ i, Fintype (B i)] (far : ∀ i, B i → Prop) (mid : ∀ i, B i → Y) (ℓ : ∀ i, B i → X)
    (fsrc : ∀ i, Fin (M.rank i) → Y) (y : Y) (t : ℝ) (κ r : ℕ → ℝ) {e : ℕ → ℝ≥0∞}
    (he : Tendsto e atTop (𝓝 0)) {τ τ' : ∀ i, J i → G i}
    (u : ∀ i, J i → Matrix (B i) (Fin (M.rank i)) ℚ) (v : ∀ i, J i → Matrix (Fin (N.rank i)) (B i) ℚ)
    (hsrc : ∀ i k, dist (fsrc i k) y ≤ t + κ i)
    (hu : ∀ i j, HSFormal.HasPropagationLE (u i j) (fsrc i) (mid i) (r i))
    (hband : ∀ i, ∀ b ∈ reachBand (far i) (mid i) y t (κ i) (r i), ℓ i b ∈ Z)
    (hug : ∀ i j, ∀ b ∈ reachBand (far i) (mid i) y t (κ i) (r i), ∀ k, u i j b k ≠ 0 →
      edist (ℓ i b) (π i (τ i j) • M.label i k) ≤ e i)
    (hvg : ∀ i j, ∀ b ∈ reachBand (far i) (mid i) y t (κ i) (r i), ∀ c, v i j c b ≠ 0 →
      edist (N.label i c) (π i (τ' i j) • ℓ i b) ≤ e i) :
    ∃ hw : AsymptoticObject.HasGraphType (fun i j ↦ τ' i j * τ i j) (fun i j ↦ v i j * (HSFormal.farProj (far i) * u i j)),
      AsymptoticCategory.InIdeal Z (AsymptoticCategory.functor.map (AsymptoticObject.graphSum _ _ hw)) := by
  have key := fun i j ↦ farProj_word_bounds hZ (π i (τ' i j)) (π i (τ i j)) (u i j) (v i j)
    (far i) (fsrc i) (mid i) y t (κ i) (r i) (hu i j) (hsrc i) (ℓ i) (M.label i) (N.label i)
    (e i) (hband i) (hug i j) (hvg i j)
  refine ⟨tendsto_zero_of_le (by simpa using he.add he) fun i ↦ iSup_le fun j ↦ ?_,
    inIdeal_graphSum hZ _ he fun i j c k h ↦ (key i j).2 c k h⟩
  rw [map_mul]
  exact (key i j).1

namespace AsymptoticObject

variable (π) in

private def ofLabels (Q : ℕ → Type*) [∀ i, Fintype (Q i)] (ℓ : ∀ i, Q i → X) : HSFormal.AsymptoticObject π X :=
  ⟨fun i ↦ Fintype.card (Q i), fun i k ↦ ℓ i ((Fintype.equivFin (Q i)).symm k)⟩

private def blockIncl {R : ℕ → Type*} [∀ i, Fintype (R i)] (i : ℕ) (j : J i) :
    Matrix (Fin (Fintype.card (J i × R i))) (R i) ℚ :=
  Matrix.of fun k b ↦ if (Fintype.equivFin (J i × R i)).symm k = (j, b) then 1 else 0

theorem blockIncl_ne_zero {R : ℕ → Type*} [∀ i, Fintype (R i)] {i : ℕ}
    {j : J i} {k : Fin (Fintype.card (J i × R i))} {b : R i} (h : blockIncl i j k b ≠ 0) :
    (Fintype.equivFin (J i × R i)).symm k = (j, b) := by
  by_contra hne
  exact h (by simp [blockIncl, hne])

theorem blockIncl_transpose_mul {R : ℕ → Type*} [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
    (i : ℕ) (j j' : J i) :
    (blockIncl (R := R) i j')ᵀ * blockIncl (R := R) i j = if j' = j then 1 else 0 := by
  ext b' b
  simp only [mul_apply, transpose_apply, blockIncl, of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single ((Fintype.equivFin (J i × R i)) (j, b))]
  · by_cases hj : j' = j
    · subst hj
      by_cases hb : b' = b
      · subst hb; simp
      · have : b ≠ b' := Ne.symm hb
        simp [hb, this]
    · have : j ≠ j' := Ne.symm hj
      simp [hj, this]
  · intro x _ hx
    rw [if_neg]
    rintro h
    exact hx (by rw [← h, Equiv.apply_symm_apply])
  · simp

end AsymptoticObject

theorem exists_band_factorization (hZ : ∀ h : H, h • Z = Z) {B : ℕ → Type*}
    [∀ i, Fintype (B i)] (far : ∀ i, B i → Prop) (mid : ∀ i, B i → Y) (ℓ : ∀ i, B i → X)
    (fsrc : ∀ i, Fin (M.rank i) → Y) (y : Y) (t : ℝ) (κ r : ℕ → ℝ) {e : ℕ → ℝ≥0∞}
    (he : Tendsto e atTop (𝓝 0)) {τ τ' : ∀ i, J i → G i}
    (u : ∀ i, J i → Matrix (B i) (Fin (M.rank i)) ℚ) (v : ∀ i, J i → Matrix (Fin (N.rank i)) (B i) ℚ)
    (hsrc : ∀ i k, dist (fsrc i k) y ≤ t + κ i)
    (hu : ∀ i j, HSFormal.HasPropagationLE (u i j) (fsrc i) (mid i) (r i))
    (hband : ∀ i, ∀ b ∈ reachBand (far i) (mid i) y t (κ i) (r i), ℓ i b ∈ Z)
    (hug : ∀ i j, ∀ b ∈ reachBand (far i) (mid i) y t (κ i) (r i), ∀ k, u i j b k ≠ 0 →
      edist (ℓ i b) (π i (τ i j) • M.label i k) ≤ e i)
    (hvg : ∀ i j, ∀ b ∈ reachBand (far i) (mid i) y t (κ i) (r i), ∀ c, v i j c b ≠ 0 →
      edist (N.label i c) (π i (τ' i j) • ℓ i b) ≤ e i) :
    ∃ (W : HSFormal.AsymptoticObject π X) (p : M ⟶ W) (q : W ⟶ N)
      (hw : AsymptoticObject.HasGraphType (fun i j ↦ τ' i j * τ i j) (fun i j ↦ v i j * (HSFormal.farProj (far i) * u i j))),
      p ≫ q = AsymptoticObject.graphSum _ _ hw ∧ W.IsSupported Z ∧
      (∀ i k, ∃ b ∈ reachBand (far i) (mid i) y t (κ i) (r i), W.label i k = ℓ i b) ∧
      (∀ i, AsymptoticObject.propSeq M W p.1 i ≤ e i) ∧ ∀ i, AsymptoticObject.propSeq W N q.1 i ≤ e i := by
  let R : ℕ → Type _ := fun i ↦ ↥(reachBand (far i) (mid i) y t (κ i) (r i))
  letI : ∀ i, Fintype (R i) := fun i ↦ Fintype.ofFinite _
  let ι : ∀ i, R i → B i := fun _ b ↦ b.1
  let W : HSFormal.AsymptoticObject π X := ofLabels π (fun i ↦ J i × R i) fun i q ↦ ℓ i (ι i q.2)
  have hWlabel : ∀ i k, W.label i k = ℓ i (ι i ((Fintype.equivFin (J i × R i)).symm k).2) :=
    fun _ _ ↦ rfl
  let a : AsymptoticObject.GraphFamily J M W := fun i j ↦ blockIncl (R := R) i j * (u i j).submatrix (ι i) id
  let b : AsymptoticObject.GraphFamily J W N := fun i j ↦ (v i j).submatrix id (ι i) * (blockIncl (R := R) i j)ᵀ
  have ha : ∀ i, AsymptoticObject.graphPropSeq τ a i ≤ e i := fun i ↦ iSup_le fun j ↦
    graphProp_le_iff.mpr fun k m hkm ↦ by
      obtain ⟨c, hc, hcm⟩ := matrix_mul_entry_nonzero_witness _ _ k m hkm
      rw [hWlabel, blockIncl_ne_zero hc]
      exact hug i j c c.2 m hcm
  have hb : ∀ i, AsymptoticObject.graphPropSeq τ' b i ≤ e i := fun i ↦ iSup_le fun j ↦
    graphProp_le_iff.mpr fun n k hnk ↦ by
      obtain ⟨c, hnc, hck⟩ := matrix_mul_entry_nonzero_witness _ _ n k hnk
      rw [hWlabel, blockIncl_ne_zero hck]
      exact hvg i j c c.2 n hnc
  have ha' : AsymptoticObject.HasGraphType τ a := tendsto_zero_of_le he ha
  have hb' : AsymptoticObject.HasGraphType τ' b := tendsto_zero_of_le he hb
  obtain ⟨hw, -⟩ := exists_graphSum_farProj_inIdeal hZ far mid ℓ fsrc y t κ r he u v hsrc hu
    hband hug hvg
  refine ⟨W, AsymptoticObject.graphSum τ a ha', AsymptoticObject.graphSum τ' b hb', hw, ?_, ?_, fun i k ↦ ⟨_, Subtype.prop _, rfl⟩,
    fun i ↦ (propSeq_graphSumFamily_le a i).trans (ha i),
    fun i ↦ (propSeq_graphSumFamily_le b i).trans (hb i)⟩
  · rw [graphSum_comp]
    refine hom_ext fun i ↦ ?_
    simp only [graphSum_val, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp only [b, a]
      erw [Matrix.mul_assoc, ← Matrix.mul_assoc (blockIncl i j)ᵀ]
      rw [blockIncl_transpose_mul, if_pos rfl,
        Matrix.one_mul, farProj_factors_through_reachBand (u i j) (v i j) (far i) (fsrc i)
          (mid i) y t (κ i) (r i) (hu i j) (hsrc i)]
      congr 1
      ext _ _; exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
    · intro j' _ hj'
      simp only [b, a]
      erw [Matrix.mul_assoc, ← Matrix.mul_assoc (blockIncl i j')ᵀ]
      rw [blockIncl_transpose_mul, if_neg hj',
        Matrix.zero_mul, Matrix.mul_zero, sheet_zero]
    · simp
  · refine tendsto_zero_of_forall_eq_zero fun i ↦ ?_
    rw [supportDist_eq_iSup_label hZ]
    exact le_antisymm (iSup_le fun k ↦ (infEDist_zero_of_mem (hband i _ (Subtype.prop _))).le)
      bot_le

end BandCategory

end HSFormal
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.FixedData
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

open Set Filter Metric MeasureTheory OnePoint Topology
open scoped unitInterval

namespace HSFormal

protected structure FixedData (p : ℕ) [Fact p.Prime] (n : ℕ) (M : Type*) [TopologicalSpace M]
    [AddAction ℤ_[p] M] extends HSFormal.ChartData p n M where
  
  ρplus : ℝ
  ρplus_pos : 0 < ρplus
  ρplus_lt : ρplus < 1 / 4
  notMem_fixH : ∀ x ∈ φ.source, ‖φ x‖ ≤ ρplus → x ∉ toChartData.fixH
  
  ρ : ℝ
  ρ_pos : 0 < ρ
  ρ_lt : ρ < ρplus
  

  m : ℕ
  ρtilde : M → EuclideanSpace ℂ (Fin m)
  ρtilde_spec : ∃ U, IsOpen U ∧ toChartData.carrier ρplus ⊆ U ∧ ContinuousOn ρtilde U ∧
    ∀ x ∈ U, ‖ρtilde x‖ = 1
  ρtilde_vadd : ∀ h ∈ HSFormal.padicPowerSubgroup p j, ∀ x,
    ρtilde (h +ᵥ x) = (HSFormal.padicChar p j h : ℂ) • ρtilde x
  
  r : ℝ
  R : ℝ
  t : ℝ
  u : ℝ
  r_pos : 0 < r
  r_lt_R : r < R
  R_lt_t : R < t
  t_lt_u : t < u
  u_lt : u < HSFormal.roundDist (HSFormal.pinch ρ (0 : EuclideanSpace ℝ (Fin n))) ∞

namespace FixedData

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {M : Type*} [TopologicalSpace M] [AddAction ℤ_[p] M]
  (d : HSFormal.FixedData p n M)

protected abbrev Zplus : Set M := d.carrier d.ρplus

protected abbrev T : Set (EuclideanSpace ℂ (Fin d.m)) := sphere 0 1

protected abbrev y : OnePoint (EuclideanSpace ℝ (Fin n)) := HSFormal.pinch d.ρ 0

protected def Z₀ : Set (OnePoint (EuclideanSpace ℝ (Fin n))) := {z | d.R ≤ HSFormal.roundDist d.y z}

protected def Z : Set (EuclideanSpace ℂ (Fin d.m) × OnePoint (EuclideanSpace ℝ (Fin n))) := d.T ×ˢ d.Z₀

open scoped Classical in

protected def f (x : M) : OnePoint (EuclideanSpace ℝ (Fin n)) :=
  if x ∈ d.Ω then HSFormal.pinch d.ρ (d.F₀ x) else ∞

theorem ρ_add_two_D_lt : d.ρ + 2 * d.D < 1 / 2 := by
  linarith [d.ρ_lt, d.ρplus_lt, d.D_lt]

theorem ρ_add_two_D_lt_half_sub : d.ρ + 2 * d.D < 1 / 2 - 2 * d.D := by
  linarith [d.ρ_lt, d.ρplus_lt, d.D_lt]

theorem roundDist_y_infty : HSFormal.roundDist d.y ∞ = 2 := by
  rw [FixedData.y, pinch_zero d.ρ_pos, roundDist_zero_infty]

theorem f_ne_infty_iff {x : M} : d.f x ≠ ∞ ↔ x ∈ d.Ω ∧ ‖d.F₀ x‖ < d.ρ := by
  by_cases hx : x ∈ d.Ω <;> simp [FixedData.f, hx, pinch_eq_infty_iff]

theorem f_vadd {h : ℤ_[p]} (hh : h ∈ d.H) (x : M) : d.f (h +ᵥ x) = d.f x := by
  by_cases hx : x ∈ d.Ω
  · simp [FixedData.f, hx, (d.vadd_mem_Ω_iff hh).2 hx, d.F₀_vadd hh]
  · have hx' : h +ᵥ x ∉ d.Ω := fun h' => hx ((d.vadd_mem_Ω_iff hh).1 h')
    simp [FixedData.f, hx, hx']

theorem mem_Zplus_of_F₀_eq_zero {x : M} (hx : x ∈ d.Ω) (h0 : d.F₀ x = 0) : x ∈ d.Zplus :=
  ⟨hx, by simp [h0, d.ρplus_pos.le]⟩

theorem notMem_fixH_of_mem_Zplus {x : M} (hx : x ∈ d.Zplus) : x ∉ d.fixH :=
  d.notMem_fixH_of_mem_carrier d.notMem_fixH hx

theorem continuousOn_ρtilde : ContinuousOn d.ρtilde d.Zplus := by
  obtain ⟨U, -, hZU, hcont, -⟩ := d.ρtilde_spec
  exact hcont.mono hZU

theorem ρtilde_mem_T {x : M} (hx : x ∈ d.Zplus) : d.ρtilde x ∈ d.T := by
  obtain ⟨U, -, hZU, -, hnorm⟩ := d.ρtilde_spec
  exact mem_sphere_zero_iff_norm.2 (hnorm x (hZU hx))

theorem mem_H'_of_smul_eq {h : ℤ_[p]} {v : EuclideanSpace ℂ (Fin d.m)} (hv : v ∈ d.T)
    (heq : (HSFormal.padicChar p d.j h : ℂ) • v = v) : h ∈ d.H' :=
  mem_of_padicChar_smul_eq (ne_zero_of_mem_unit_sphere ⟨v, hv⟩) heq

theorem tail_le_H' {l : ℕ} (hl : d.j + 1 ≤ l) : HSFormal.padicPowerSubgroup p l ≤ d.H' :=
  (padicPowerSubgroup_le_iff l (d.j + 1)).2 hl

protected def chartHomotopyFun (q : I × EuclideanSpace ℝ (Fin n)) : OnePoint (EuclideanSpace ℝ (Fin n)) :=
  if ‖q.2‖ < 2 then
    HSFormal.pinch d.ρ ((1 - (q.1 : ℝ)) • d.F₀ (d.φ.symm q.2) + (q.1 : ℝ) • q.2)
  else ∞

section Action

variable [ContinuousVAdd ℤ_[p] M]

theorem mem_of_f_ne_infty {x : M} (hx : d.f x ≠ ∞) :
    x ∈ d.φ.source ∧ ‖d.φ x‖ < d.ρ + 2 * d.D := by
  obtain ⟨hΩ, hF⟩ := d.f_ne_infty_iff.1 hx
  refine ⟨d.Ω_subset_source hΩ, ?_⟩
  have h := d.norm_F₀_sub_le hΩ
  calc ‖d.φ x‖ = ‖d.F₀ x - (d.F₀ x - d.φ x)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖d.F₀ x‖ + ‖d.F₀ x - d.φ x‖ := norm_sub_le _ _
    _ < d.ρ + 2 * d.D := by linarith

theorem norm_F₀_symm_sub_le {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ < 2) :
    ‖d.F₀ (d.φ.symm v) - v‖ ≤ 2 * d.D := by
  have h := d.norm_F₀_sub_le (d.symm_mem_Ω hv)
  rwa [d.φ.right_inv (d.mem_target_of_norm_lt hv.le (by norm_num))] at h

theorem chartHomotopyFun_eq_infty {q : I × EuclideanSpace ℝ (Fin n)}
    (hq : d.ρ + 2 * d.D < ‖q.2‖) : d.chartHomotopyFun q = ∞ := by
  obtain ⟨t, v⟩ := q
  simp only at hq
  unfold FixedData.chartHomotopyFun
  split_ifs with h2
  · apply pinch_of_le
    set F := d.F₀ (d.φ.symm v)
    have hFv := d.norm_F₀_symm_sub_le h2
    have ht0 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
    have hw : v = ((1 - (t : ℝ)) • F + (t : ℝ) • v) - (1 - (t : ℝ)) • (F - v) := by
      simp only [smul_sub, sub_smul, one_smul]
      abel
    have h := norm_sub_le ((1 - (t : ℝ)) • F + (t : ℝ) • v) ((1 - (t : ℝ)) • (F - v))
    rw [← hw, norm_smul, Real.norm_of_nonneg ht0] at h
    nlinarith [mul_nonneg t.2.1 (norm_nonneg (F - v))]
  · rfl

theorem stabilizer_le_H' [T2Space M] {x : M} (hx : x ∈ d.Zplus) :
    AddAction.stabilizer ℤ_[p] x ≤ d.H' :=
  padicStabilizer_le_nextPower_of_not_fixed d.j x (d.notMem_fixH_of_mem_Zplus hx)

theorem eventually_displacement_lt {ℓ : ℕ → ℕ} (hℓ : Tendsto ℓ atTop atTop) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ k ∈ HSFormal.padicPowerSubgroup p (ℓ i), ∀ x ∈ d.Q,
      k +ᵥ x ∈ d.φ.source ∧ ‖d.φ (k +ᵥ x) - d.φ x‖ < ε := by
  obtain ⟨V, hV, hVQ⟩ :=
    exists_nhds_chart_displacement (p := p) d.φ d.isCompact_Q d.Q_subset_source hε
  exact (hℓ.eventually (padic_power_subgroups_shrink p V hV)).mono fun i hi k hk x hx =>
    hVQ k (hi hk) x hx

section Homotopy

variable [LocallyCompactSpace M] [FirstCountableTopology M]

theorem continuous_chartHomotopyFun : Continuous d.chartHomotopyFun := by
  set A : Set (I × EuclideanSpace ℝ (Fin n)) := {q | ‖q.2‖ < 2}
  have hA : IsOpen A := isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have hF : ContinuousOn (fun q : I × EuclideanSpace ℝ (Fin n) => d.F₀ (d.φ.symm q.2)) A :=
    d.continuousOn_F₀.comp (d.φ.continuousOn_symm.comp continuous_snd.continuousOn
      fun q hq => d.mem_target_of_norm_lt (le_of_lt hq) (by norm_num))
      fun q hq => d.symm_mem_Ω hq
  have hw : ContinuousOn (fun q : I × EuclideanSpace ℝ (Fin n) =>
      (1 - (q.1 : ℝ)) • d.F₀ (d.φ.symm q.2) + (q.1 : ℝ) • q.2) A :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).continuousOn.smul
      hF).add ((continuous_subtype_val.comp continuous_fst).smul continuous_snd).continuousOn
  have hlt := d.ρ_add_two_D_lt
  refine continuous_iff_continuousAt.2 fun q => ?_
  by_cases hq : ‖q.2‖ < 2
  · have hev : (fun q' : I × EuclideanSpace ℝ (Fin n) =>
        HSFormal.pinch d.ρ ((1 - (q'.1 : ℝ)) • d.F₀ (d.φ.symm q'.2) + (q'.1 : ℝ) • q'.2)) =ᶠ[𝓝 q]
        d.chartHomotopyFun := by
      filter_upwards [hA.mem_nhds hq] with q' hq'
      simp only [FixedData.chartHomotopyFun, if_pos (show ‖q'.2‖ < 2 from hq')]
    exact ((continuous_pinch d.ρ_pos).continuousAt.comp
      (hw.continuousAt (hA.mem_nhds hq))).congr hev
  · have hq' : d.ρ + 2 * d.D < ‖q.2‖ := by push Not at hq; linarith
    have hev : (fun _ => ∞) =ᶠ[𝓝 q] d.chartHomotopyFun := by
      filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp continuous_snd)).mem_nhds
        hq'] with q' hq'
      exact (d.chartHomotopyFun_eq_infty hq').symm
    exact continuousAt_const.congr hev

private def chartHomotopy : C(I × OnePoint (EuclideanSpace ℝ (Fin n)), OnePoint (EuclideanSpace ℝ (Fin n)))
    where
  toFun q := q.2.elim ∞ fun v => d.chartHomotopyFun (q.1, v)
  continuous_toFun := continuous_elim_prod d.continuous_chartHomotopyFun fun s hs =>
    ⟨closedBall 0 (d.ρ + 2 * d.D), isClosed_closedBall, isCompact_closedBall _ _, fun t v hv => by
      rw [d.chartHomotopyFun_eq_infty (by simpa using hv)]
      exact mem_of_mem_nhds hs⟩

protected def fhat : C(OnePoint (EuclideanSpace ℝ (Fin n)), OnePoint (EuclideanSpace ℝ (Fin n))) :=
  d.chartHomotopy.comp ⟨fun z => (0, z), by fun_prop⟩

@[simp]
theorem fhat_infty : d.fhat ∞ = ∞ := rfl

theorem fhat_coe (v : EuclideanSpace ℝ (Fin n)) :
    d.fhat v = if ‖v‖ < 2 then HSFormal.pinch d.ρ (d.F₀ (d.φ.symm v)) else ∞ := by
  simp [FixedData.fhat, chartHomotopy, FixedData.chartHomotopyFun]

theorem fhat_coe_of_mem_target {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ d.φ.target) :
    d.fhat v = d.f (d.φ.symm v) := by
  rw [fhat_coe]
  split_ifs with h2
  · simp [FixedData.f, d.symm_mem_Ω h2]
  · by_contra hne
    have h := (d.mem_of_f_ne_infty (Ne.symm hne)).2
    rw [d.φ.right_inv hv] at h
    linarith [d.ρ_add_two_D_lt]

private def homotopy76 : d.fhat.HomotopyRel (HSFormal.pinchMap d.ρ_pos) {∞} where
  toContinuousMap := d.chartHomotopy
  map_zero_left _ := rfl
  map_one_left z := by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe v =>
      change d.chartHomotopyFun (1, v) = HSFormal.pinch d.ρ v
      unfold FixedData.chartHomotopyFun
      split_ifs with h2
      · simp
      · have h2' : 2 ≤ ‖v‖ := not_lt.1 h2
        exact (pinch_of_le (by linarith [d.ρ_add_two_D_lt, d.D_nonneg])).symm
  prop' t z hz := by
    rw [mem_singleton_iff] at hz
    subst hz
    rfl

theorem fhat_homotopicRel_id : d.fhat.HomotopicRel (ContinuousMap.id _) {∞} :=
  ⟨d.homotopy76.trans (HSFormal.pinchHomotopy d.ρ_pos (by linarith [d.ρ_lt, d.ρplus_lt])).symm⟩

theorem exists_F₀_eq_zero (hB : HSFormal.SphereSelfMapSurjective) : ∃ x ∈ d.Ω, d.F₀ x = 0 := by
  obtain ⟨z, hz⟩ := hB n d.fhat d.fhat_homotopicRel_id.homotopic
    ((0 : EuclideanSpace ℝ (Fin n)) : OnePoint (EuclideanSpace ℝ (Fin n)))
  have hz' : z ≠ ∞ := by
    rintro rfl
    exact infty_ne_coe _ hz
  obtain ⟨v, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hz'
  rw [fhat_coe] at hz
  split_ifs at hz with h2
  · have hne : HSFormal.pinch d.ρ (d.F₀ (d.φ.symm v)) ≠ ∞ := by rw [hz]; exact coe_ne_infty _
    have hlt : ‖d.F₀ (d.φ.symm v)‖ < d.ρ := not_le.1 fun h => hne (pinch_of_le h)
    rw [pinch_of_lt hlt, OnePoint.coe_eq_coe, smul_eq_zero] at hz
    refine ⟨d.φ.symm v, d.symm_mem_Ω h2, hz.resolve_left ?_⟩
    exact inv_ne_zero (sub_pos.2 hlt).ne'
  · exact absurd hz (infty_ne_coe _)

theorem Zplus_nonempty (hB : HSFormal.SphereSelfMapSurjective) : d.Zplus.Nonempty := by
  obtain ⟨x, hx, h0⟩ := d.exists_F₀_eq_zero hB
  exact ⟨x, d.mem_Zplus_of_F₀_eq_zero hx h0⟩

variable [T2Space M]

theorem continuous_f : Continuous d.f := by
  set K := d.φ.source ∩ d.φ ⁻¹' closedBall 0 (d.ρ + 2 * d.D)
  have hlt := d.ρ_add_two_D_lt
  have hK : IsCompact K := d.isCompact_chartBall (by linarith)
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ d.Ω
  · have hev : (fun y => HSFormal.pinch d.ρ (d.F₀ y)) =ᶠ[𝓝 x] d.f := by
      filter_upwards [d.isOpen_Ω.mem_nhds hx] with y hy
      simp [FixedData.f, hy]
    exact ((continuous_pinch d.ρ_pos).continuousAt.comp
      (d.continuousOn_F₀.continuousAt (d.isOpen_Ω.mem_nhds hx))).congr hev
  · have hxK : x ∉ K := fun hxK => hx (d.mem_Ω_of_norm_lt hxK.1
      ((mem_closedBall_zero_iff.1 hxK.2).trans_lt (by linarith)))
    have hev : (fun _ => ∞) =ᶠ[𝓝 x] d.f := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
      by_contra hne
      obtain ⟨hs, hφ⟩ := d.mem_of_f_ne_infty (Ne.symm hne)
      exact hy ⟨hs, mem_closedBall_zero_iff.2 hφ.le⟩
    exact continuousAt_const.congr hev

theorem isCompact_Zplus : IsCompact d.Zplus := d.isCompact_carrier d.ρplus_lt

theorem preimage_subset_interior_Zplus {C : Set (OnePoint (EuclideanSpace ℝ (Fin n)))}
    (hC : IsClosed C) (hinf : ∞ ∉ C) :
    IsCompact (d.f ⁻¹' C) ∧ d.f ⁻¹' C ⊆ interior d.Zplus := by
  have hW : IsOpen (d.Ω ∩ d.F₀ ⁻¹' ball 0 d.ρplus) :=
    d.continuousOn_F₀.isOpen_inter_preimage d.isOpen_Ω isOpen_ball
  have hWZ : d.Ω ∩ d.F₀ ⁻¹' ball 0 d.ρplus ⊆ interior d.Zplus :=
    interior_maximal (inter_subset_inter_right _ (preimage_mono ball_subset_closedBall)) hW
  have hsub : d.f ⁻¹' C ⊆ interior d.Zplus := fun x hx => by
    obtain ⟨hΩ, hF⟩ := d.f_ne_infty_iff.1 fun h => hinf (h ▸ hx)
    exact hWZ ⟨hΩ, mem_ball_zero_iff.2 (hF.trans d.ρ_lt)⟩
  exact ⟨d.isCompact_Zplus.of_isClosed_subset (hC.preimage d.continuous_f)
    (hsub.trans interior_subset), hsub⟩

theorem label_preimage :
    IsCompact (d.f ⁻¹' {z | HSFormal.roundDist d.y z ≤ d.u}) ∧
      d.f ⁻¹' {z | HSFormal.roundDist d.y z ≤ d.u} ⊆ interior d.Zplus := by
  have hc : Continuous fun z : OnePoint (EuclideanSpace ℝ (Fin n)) => HSFormal.roundDist d.y z :=
    continuous_roundDist_left _
  have hu : d.u < 2 := d.u_lt.trans_eq d.roundDist_y_infty
  refine d.preimage_subset_interior_Zplus (isClosed_le hc continuous_const) fun h => ?_
  have h' : HSFormal.roundDist d.y ∞ ≤ d.u := h
  rw [d.roundDist_y_infty] at h'
  exact absurd (h'.trans_lt hu) (lt_irrefl 2)

end Homotopy

end Action

end FixedData

section Existence

variable (hMon : HSFormal.PointwisePeriodicIsPeriodic) {p : ℕ} [Fact p.Prime] {n : ℕ} {M : Type}
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ConnectedSpace M]
  [AddAction ℤ_[p] M] [ContinuousVAdd ℤ_[p] M] [FaithfulVAdd ℤ_[p] M]
include hMon

theorem exists_chartData : Nonempty (HSFormal.ChartData p n M) := by
  obtain ⟨x₀, hx₀⟩ := exists_stabilizer_eq_bot (p := p) hMon (n := n) (M := M)
  obtain ⟨φ, hx₀s, hφx₀, hball⟩ := exists_chart_ball (n := n) x₀
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin n)) 2 ⊆ φ.target := fun v hv =>
    hball (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hv).trans_lt (by norm_num)))
  have hK : IsCompact (φ.source ∩ φ ⁻¹' closedBall 0 2) := by
    rw [← φ.symm_image_eq_source_inter_preimage hsub]
    exact (isCompact_closedBall 0 2).image_of_continuousOn (φ.continuousOn_symm.mono hsub)
  obtain ⟨V, hV, hVK⟩ := exists_nhds_chart_displacement (p := p) φ hK inter_subset_left
    (by norm_num : (0 : ℝ) < 1 / 128)
  obtain ⟨j, hj⟩ := (padic_power_subgroups_shrink p V hV).exists
  exact ⟨{
    x₀ := x₀
    stabilizer_x₀ := hx₀
    φ := φ
    x₀_mem_source := hx₀s
    φ_x₀ := hφx₀
    ball_subset_target := hball
    j := j
    D := 1 / 128
    D_nonneg := by norm_num
    D_lt := by norm_num
    vadd_mem_source := fun h hh x hx hx2 =>
      (hVK h (hj hh) x ⟨hx, mem_closedBall_zero_iff.2 hx2⟩).1
    displacement_le := fun h hh x hx hx2 =>
      (hVK h (hj hh) x ⟨hx, mem_closedBall_zero_iff.2 hx2⟩).2.le }⟩

theorem exists_fixedData : Nonempty (HSFormal.FixedData p n M) := by
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨c⟩ := exists_chartData (p := p) (n := n) (M := M) hMon
  obtain ⟨ρplus, hρ0, hρ1, hfix⟩ := c.exists_ρplus
  obtain ⟨m, ρt, hU, hvadd⟩ := exists_equivariant_sphere_map c.j (c.isCompact_carrier hρ1)
    fun x hx => c.notMem_fixH_of_mem_carrier hfix hx
  have hd : HSFormal.roundDist (HSFormal.pinch (ρplus / 2) (0 : EuclideanSpace ℝ (Fin n))) ∞ = 2 := by
    rw [pinch_zero (by positivity), roundDist_zero_infty]
  exact ⟨{ c with
    ρplus := ρplus
    ρplus_pos := hρ0
    ρplus_lt := hρ1
    notMem_fixH := hfix
    ρ := ρplus / 2
    ρ_pos := by positivity
    ρ_lt := half_lt_self hρ0
    m := m
    ρtilde := ρt
    ρtilde_spec := hU
    ρtilde_vadd := hvadd
    r := 1 / 2
    R := 1
    t := 3 / 2
    u := 7 / 4
    r_pos := by norm_num
    r_lt_R := by norm_num
    R_lt_t := by norm_num
    t_lt_u := by norm_num
    u_lt := by rw [hd]; norm_num }⟩

end Existence

end HSFormal
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Cubical.Bridge
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

namespace HSFormal.Cubical

open Filter Matrix CategoryTheory
open scoped ENNReal Topology Kronecker

namespace BasedComplex

section Propagation

variable {E F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]

theorem prop_kronecker_le {l m n p : Type*} (A : Matrix l m ℚ) (B : Matrix n p ℚ) (a : m → E)
    (a' : l → E) (b : p → F) (b' : n → F) :
    HSFormal.prop (A ⊗ₖ B) (fun q ↦ (a q.1, b q.2)) (fun q ↦ (a' q.1, b' q.2)) ≤
      max (HSFormal.prop A a a') (HSFormal.prop B b b') := by
  refine prop_le_iff.mpr fun x y h ↦ ?_
  rw [kronecker_apply] at h
  rw [Prod.edist_eq]
  exact max_le_max (edist_le_prop (left_ne_zero_of_mul h)) (edist_le_prop (right_ne_zero_of_mul h))

theorem prop_le_of_carrier {A B : Type*} {u : Matrix B A ℚ} {a : A → E} {b : B → E}
    {car : A → B → Prop} {r : ℝ≥0∞} (hu : ∀ ρ σ, u ρ σ ≠ 0 → car σ ρ)
    (hr : ∀ σ ρ, car σ ρ → edist (b ρ) (a σ) ≤ r) : HSFormal.prop u a b ≤ r :=
  prop_le_iff.mpr fun ρ σ h ↦ hr σ ρ (hu ρ σ h)

theorem prop_tensor_d_le {C D : Cubical.BasedComplex} (a : C.X → E) (b : D.X → F) :
    HSFormal.prop (C.tensor D).d (fun q ↦ (a q.1, b q.2)) (fun q ↦ (a q.1, b q.2)) ≤
      max (HSFormal.prop C.d a a) (HSFormal.prop D.d b b) := by
  refine (prop_add_le).trans (max_le ?_ ?_)
  · refine (prop_kronecker_le _ _ _ _ _ _).trans ?_
    rw [prop_one]; simp
  · refine (prop_kronecker_le _ _ _ _ _ _).trans ?_
    rw [BasedComplex.sgn, prop_diagonal]; simp

theorem prop_hom_tensor_le {C C' D D' : Cubical.BasedComplex} (u : Matrix C'.X C.X ℚ)
    (v : Matrix D'.X D.X ℚ) (a : C.X → E) (a' : C'.X → E) (b : D.X → F) (b' : D'.X → F) :
    HSFormal.prop (u ⊗ₖ v) (fun q ↦ (a q.1, b q.2)) (fun q ↦ (a' q.1, b' q.2)) ≤
      max (HSFormal.prop u a a') (HSFormal.prop v b b') :=
  prop_kronecker_le u v a a' b b'

end Propagation

universe u

protected abbrev Cells (C : Cubical.BasedComplex) (r : ℤ) : Type := {σ : C.X // (C.deg σ : ℤ) = r}

protected def cellEquiv (C : Cubical.BasedComplex) (r : ℤ) : BasedComplex.Cells C r ≃ Fin (Fintype.card (BasedComplex.Cells C r)) :=
  Fintype.equivFin _

theorem sum_cells (C : Cubical.BasedComplex) (r : ℤ) (f : C.X → ℚ)
    (hf : ∀ κ, f κ ≠ 0 → (C.deg κ : ℤ) = r) : ∑ k, f ((BasedComplex.cellEquiv C r).symm k).1 = ∑ κ, f κ := by
  rw [Equiv.sum_comp (BasedComplex.cellEquiv C r).symm (fun κ ↦ f κ.1),
    ← Fintype.sum_subtype_add_sum_subtype (fun κ ↦ (C.deg κ : ℤ) = r) f]
  have h₀ : ∑ κ : {κ // ¬(C.deg κ : ℤ) = r}, f κ = 0 :=
    Finset.sum_eq_zero fun κ _ ↦ by_contra fun h ↦ κ.2 (hf _ h)
  rw [h₀, add_zero]

protected def PropTendsto {X : Type u} [PseudoEMetricSpace X] {C D : ℕ → Cubical.BasedComplex}
    (u : ∀ i, Matrix (D i).X (C i).X ℚ) (a : ∀ i, (C i).X → X) (b : ∀ i, (D i).X → X) :
    Prop :=
  Tendsto (fun i ↦ HSFormal.prop (u i) (a i) (b i)) atTop (𝓝 0)

namespace PropTendsto

variable {X : Type u} [PseudoEMetricSpace X] {C D D' : ℕ → Cubical.BasedComplex}
  {a : ∀ i, (C i).X → X} {b : ∀ i, (D i).X → X} {b' : ∀ i, (D' i).X → X}
  {u v : ∀ i, Matrix (D i).X (C i).X ℚ}

theorem add (hu : BasedComplex.PropTendsto u a b) (hv : BasedComplex.PropTendsto v a b) :
    BasedComplex.PropTendsto (fun i ↦ u i + v i) a b :=
  tendsto_zero_of_le (by simpa using hu.max hv) fun _ ↦ prop_add_le

theorem smul (c : ℚ) (hu : BasedComplex.PropTendsto u a b) : BasedComplex.PropTendsto (fun i ↦ c • u i) a b :=
  tendsto_zero_of_le hu fun _ ↦ prop_smul_le c

theorem neg (hu : BasedComplex.PropTendsto u a b) : BasedComplex.PropTendsto (fun i ↦ -u i) a b := by
  simpa [BasedComplex.PropTendsto] using hu

theorem sub (hu : BasedComplex.PropTendsto u a b) (hv : BasedComplex.PropTendsto v a b) :
    BasedComplex.PropTendsto (fun i ↦ u i - v i) a b := by
  simpa [sub_eq_add_neg] using hu.add hv.neg

theorem mul {w : ∀ i, Matrix (D' i).X (D i).X ℚ} (hw : BasedComplex.PropTendsto w b b')
    (hu : BasedComplex.PropTendsto u a b) : BasedComplex.PropTendsto (fun i ↦ w i * u i) a b' :=
  tendsto_zero_of_le (by simpa using Filter.Tendsto.add hu hw) fun _ ↦ prop_mul_le _ _ _ _

theorem one : BasedComplex.PropTendsto (fun i ↦ (1 : Matrix (C i).X (C i).X ℚ)) a a :=
  tendsto_zero_of_forall_eq_zero fun _ ↦ prop_one _

theorem zero : BasedComplex.PropTendsto (fun i ↦ (0 : Matrix (D i).X (C i).X ℚ)) a b :=
  tendsto_zero_of_forall_eq_zero fun _ ↦ prop_zero

end PropTendsto

protected structure ControlledSeq (X : Type u) [PseudoEMetricSpace X] where
  C : ℕ → Cubical.BasedComplex
  label : ∀ i, (C i).X → X
  tendsto_d : BasedComplex.PropTendsto (fun i ↦ (C i).d) label label

namespace ControlledSeq

variable {X : Type u} [PseudoEMetricSpace X] (A B B' : BasedComplex.ControlledSeq X)

protected structure Hom where
  f : ∀ i, Cubical.BasedComplex.Hom (A.C i) (B.C i)
  tendsto : BasedComplex.PropTendsto (fun i ↦ (f i).f) A.label B.label

protected structure Htpy {A B : BasedComplex.ControlledSeq X} (F G : ControlledSeq.Hom A B) where
  h : ∀ i, Cubical.BasedComplex.Htpy (F.f i) (G.f i)
  tendsto : BasedComplex.PropTendsto (fun i ↦ (h i).h) A.label B.label

variable {A B B'}

protected def Hom.id (A : BasedComplex.ControlledSeq X) : ControlledSeq.Hom A A := ⟨fun _ ↦ Cubical.BasedComplex.Hom.id _, BasedComplex.PropTendsto.one⟩

protected def Hom.comp (G : ControlledSeq.Hom B B') (F : ControlledSeq.Hom A B) : ControlledSeq.Hom A B' :=
  ⟨fun i ↦ (G.f i).comp (F.f i), G.tendsto.mul F.tendsto⟩

protected structure HtpyEquiv (A B : BasedComplex.ControlledSeq X) where
  hom : ControlledSeq.Hom A B
  inv : ControlledSeq.Hom B A
  homInv : ControlledSeq.Htpy (inv.comp hom) (ControlledSeq.Hom.id A)
  invHom : ControlledSeq.Htpy (hom.comp inv) (ControlledSeq.Hom.id B)

section Asymptotic

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] (π : ∀ i, G i →* H)
  [MulAction H X] [IsIsometricSMul H X] [∀ i, Fintype (G i)]

protected abbrev obj (A : BasedComplex.ControlledSeq X) (r : ℤ) : HSFormal.AsymptoticObject π X where
  rank i := Fintype.card (BasedComplex.Cells (A.C i) r)
  label i k := A.label i ((BasedComplex.cellEquiv (A.C i) r).symm k).1

protected def block (u : ∀ i, Matrix (B.C i).X (A.C i).X ℚ) (r r' : ℤ) :
    HSFormal.AsymptoticObject.ScalarFamily (A.obj π r) (B.obj π r') :=
  fun i ↦ (u i).submatrix (fun k ↦ ((BasedComplex.cellEquiv (B.C i) r').symm k).1)
    (fun k ↦ ((BasedComplex.cellEquiv (A.C i) r).symm k).1)

protected def hom (u : ∀ i, Matrix (B.C i).X (A.C i).X ℚ) (hu : BasedComplex.PropTendsto u A.label B.label)
    (r r' : ℤ) : A.obj π r ⟶ B.obj π r' :=
  ⟨HSFormal.AsymptoticObject.sheetFamily 1 (ControlledSeq.block π u r r'),
    HSFormal.AsymptoticObject.isControlled_sheetFamily_iff.mpr <| tendsto_zero_of_le hu fun i ↦ by
      simp only [Pi.one_apply, map_one, graphProp_one]; exact prop_submatrix_le _ _⟩

variable {π}

theorem hom_val (u : ∀ i, Matrix (B.C i).X (A.C i).X ℚ) (hu) (r r' : ℤ) (i : ℕ) :
    (ControlledSeq.hom π u hu r r').1 i = HSFormal.sheet 1 (ControlledSeq.block π u r r' i) := rfl

theorem hom_congr {u v : ∀ i, Matrix (B.C i).X (A.C i).X ℚ} (huv : u = v) (hu hv) (r r' : ℤ) :
    ControlledSeq.hom π u hu r r' = ControlledSeq.hom π v hv r r' := by subst huv; rfl

theorem hom_add (u v : ∀ i, Matrix (B.C i).X (A.C i).X ℚ) (hu hv) (r r' : ℤ) :
    ControlledSeq.hom π (fun i ↦ u i + v i) (hu.add hv) r r' = ControlledSeq.hom π u hu r r' + ControlledSeq.hom π v hv r r' :=
  HSFormal.AsymptoticObject.hom_ext fun i ↦ by
    simp only [hom_val, HSFormal.AsymptoticObject.add_val, ← sheet_add]; rfl

theorem hom_eq_zero (u : ∀ i, Matrix (B.C i).X (A.C i).X ℚ) (hu) {r r' : ℤ}
    (h : ∀ i κ σ, (A.C i).deg σ = r → (B.C i).deg κ = r' → u i κ σ = 0) :
    ControlledSeq.hom π u hu r r' = 0 :=
  HSFormal.AsymptoticObject.hom_ext fun i ↦ by
    rw [hom_val, HSFormal.AsymptoticObject.zero_val, ← sheet_zero (1 : G i)]
    congr 1
    ext k' k
    exact h i _ _ ((BasedComplex.cellEquiv (A.C i) r).symm k).2 ((BasedComplex.cellEquiv (B.C i) r').symm k').2

theorem hom_comp (u : ∀ i, Matrix (B.C i).X (A.C i).X ℚ) (v : ∀ i, Matrix (B'.C i).X (B.C i).X ℚ)
    (hu hv) {r r' r'' : ℤ}
    (h : ∀ i κ σ, u i κ σ ≠ 0 → (A.C i).deg σ = r → (B.C i).deg κ = r') :
    ControlledSeq.hom π u hu r r' ≫ ControlledSeq.hom π v hv r' r'' = ControlledSeq.hom π (fun i ↦ v i * u i) (hv.mul hu) r r'' :=
  HSFormal.AsymptoticObject.hom_ext fun i ↦ by
    simp only [HSFormal.AsymptoticObject.comp_val, hom_val, sheet_mul, mul_one]
    congr 1
    ext k'' k
    simp only [ControlledSeq.block, submatrix_apply, mul_apply]
    exact sum_cells _ _ (fun κ ↦ v i _ κ * u i κ _) fun κ hκ ↦
      h i κ _ (right_ne_zero_of_mul hκ) ((BasedComplex.cellEquiv (A.C i) r).symm k).2

theorem hom_one {r : ℤ} : ControlledSeq.hom π (fun i ↦ (1 : Matrix (A.C i).X (A.C i).X ℚ)) BasedComplex.PropTendsto.one r r =
    𝟙 (A.obj π r) :=
  HSFormal.AsymptoticObject.hom_ext fun i ↦ by
    ext ⟨k', g'⟩ ⟨k, g⟩
    simp only [hom_val, sheet_apply, ControlledSeq.block, submatrix_apply, HSFormal.AsymptoticObject.id_val, mul_one,
      one_apply, Subtype.val_inj, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
    split_ifs <;> simp_all

variable (π) in

protected abbrev toComplex (A : BasedComplex.ControlledSeq X) : ChainComplex (HSFormal.AsymptoticObject π X) ℤ where
  X r := A.obj π r
  d r r' := ControlledSeq.hom π (fun i ↦ (A.C i).d) A.tendsto_d r r'
  shape r r' h := hom_eq_zero _ _ fun i κ σ hσ hκ ↦ by_contra fun hne ↦ h (by
    have := (A.C i).d_deg κ σ hne; change r' + 1 = r; omega)
  d_comp_d' r r' r'' (h : r' + 1 = r) _ := by
    rw [hom_comp _ _ _ _ fun i κ σ hne hσ ↦ by have := (A.C i).d_deg κ σ hne; omega]
    exact hom_eq_zero _ _ fun i κ σ _ _ ↦ by rw [(A.C i).d_d]; rfl

variable (π) in

protected def Hom.toComplex (F : ControlledSeq.Hom A B) : A.toComplex π ⟶ B.toComplex π where
  f r := ControlledSeq.hom π (fun i ↦ (F.f i).f) F.tendsto r r
  comm' r r' (h : r' + 1 = r) := by
    change ControlledSeq.hom π _ F.tendsto r r ≫ ControlledSeq.hom π (fun i ↦ (B.C i).d) B.tendsto_d r r' =
      ControlledSeq.hom π (fun i ↦ (A.C i).d) A.tendsto_d r r' ≫ ControlledSeq.hom π _ F.tendsto r' r'
    rw [hom_comp _ _ _ _ fun i κ σ hne hσ ↦ by have := (F.f i).deg0 κ σ hne; omega,
      hom_comp _ _ _ _ fun i κ σ hne hσ ↦ by have := (A.C i).d_deg κ σ hne; omega]
    exact hom_congr (funext fun i ↦ (F.f i).comm) _ _ _ _

theorem Hom.toComplex_f (F : ControlledSeq.Hom A B) (r : ℤ) :
    (F.toComplex π).f r = ControlledSeq.hom π (fun i ↦ (F.f i).f) F.tendsto r r := rfl

theorem Hom.toComplex_id (A : BasedComplex.ControlledSeq X) : (ControlledSeq.Hom.id A).toComplex π = 𝟙 (A.toComplex π) := by
  ext r; exact hom_one

theorem Hom.toComplex_comp (G : ControlledSeq.Hom B B') (F : ControlledSeq.Hom A B) :
    (G.comp F).toComplex π = F.toComplex π ≫ G.toComplex π := by
  ext r
  exact (hom_comp _ _ F.tendsto G.tendsto fun i κ σ hne hσ ↦ by
    have := (F.f i).deg0 κ σ hne; omega).symm

variable (π) in

protected def Htpy.toHomotopy {F G : ControlledSeq.Hom A B} (H : ControlledSeq.Htpy F G) : Homotopy (F.toComplex π) (G.toComplex π) where
  hom r r' := ControlledSeq.hom π (fun i ↦ (H.h i).h) H.tendsto r r'
  zero r r' h := hom_eq_zero _ _ fun i κ σ hσ hκ ↦ by_contra fun hne ↦ h (by
    have := (H.h i).deg1 κ σ hne; change r + 1 = r'; omega)
  comm r := by
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel r (r - 1) by simp),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (r + 1) r by simp)]
    change ControlledSeq.hom π _ F.tendsto r r =
      ControlledSeq.hom π (fun i ↦ (A.C i).d) A.tendsto_d r (r - 1) ≫ ControlledSeq.hom π _ H.tendsto (r - 1) r +
        ControlledSeq.hom π _ H.tendsto r (r + 1) ≫ ControlledSeq.hom π (fun i ↦ (B.C i).d) B.tendsto_d (r + 1) r +
          ControlledSeq.hom π _ G.tendsto r r
    rw [hom_comp _ _ _ _ fun i κ σ hne hσ ↦ by have := (A.C i).d_deg κ σ hne; omega,
      hom_comp _ _ _ _ fun i κ σ hne hσ ↦ by have := (H.h i).deg1 κ σ hne; omega,
      ← hom_add, ← hom_add]
    refine hom_congr (funext fun i ↦ ?_) _ _ _ _
    have := (H.h i).eq
    rw [sub_eq_iff_eq_add] at this
    rw [this]; abel

variable (π) in

protected def HtpyEquiv.toHomotopyEquiv (e : ControlledSeq.HtpyEquiv A B) :
    HomotopyEquiv (A.toComplex π) (B.toComplex π) where
  hom := e.hom.toComplex π
  inv := e.inv.toComplex π
  homotopyHomInvId := (Homotopy.ofEq (ControlledSeq.Hom.toComplex_comp _ _).symm).trans
    ((e.homInv.toHomotopy π).trans (Homotopy.ofEq (ControlledSeq.Hom.toComplex_id A)))
  homotopyInvHomId := (Homotopy.ofEq (ControlledSeq.Hom.toComplex_comp _ _).symm).trans
    ((e.invHom.toHomotopy π).trans (Homotopy.ofEq (ControlledSeq.Hom.toComplex_id B)))

end Asymptotic

end ControlledSeq

end BasedComplex

end HSFormal.Cubical
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.IntegrationControl
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

open Set Metric OnePoint Topology Pointwise

namespace HSFormal

protected def RoundSphere (n : ℕ) : Type := OnePoint (EuclideanSpace ℝ (Fin n))

namespace RoundSphere

variable {n : ℕ}

protected instance : TopologicalSpace (HSFormal.RoundSphere n) := inferInstanceAs (TopologicalSpace (OnePoint _))

protected def toOnePoint : HSFormal.RoundSphere n ≃ₜ OnePoint (EuclideanSpace ℝ (Fin n)) := Homeomorph.refl _

protected instance : MetricSpace (HSFormal.RoundSphere n) :=
  ((HSFormal.roundSphere n).isEmbedding.comp RoundSphere.toOnePoint.isEmbedding).comapMetricSpace _

theorem dist_eq (z z' : HSFormal.RoundSphere n) : dist z z' = HSFormal.roundDist (RoundSphere.toOnePoint z) (RoundSphere.toOnePoint z') :=
  rfl

theorem topology_eq :
    (UniformSpace.toTopologicalSpace : TopologicalSpace (HSFormal.RoundSphere n)) =
      (inferInstance : TopologicalSpace (OnePoint (EuclideanSpace ℝ (Fin n)))) :=
  rfl

theorem isometry_roundSphere : Isometry fun z : HSFormal.RoundSphere n ↦ HSFormal.roundSphere n (RoundSphere.toOnePoint z) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

protected instance : CompactSpace (HSFormal.RoundSphere n) := inferInstanceAs (CompactSpace (OnePoint _))

protected def infty : HSFormal.RoundSphere n := RoundSphere.toOnePoint.symm ∞

theorem dist_zero_infty :
    dist (RoundSphere.toOnePoint.symm ((0 : EuclideanSpace ℝ (Fin n)) : OnePoint (EuclideanSpace ℝ (Fin n))))
      infty = 2 :=
  roundDist_zero_infty n

protected instance (priority := high) {G : Type*} [Monoid G] : SMul G (HSFormal.RoundSphere n) where
  smul _ z := z

protected instance {G : Type*} [Monoid G] : MulAction G (HSFormal.RoundSphere n) where
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp]
theorem smul_eq {G : Type*} [Monoid G] (g : G) (z : HSFormal.RoundSphere n) : g • z = z := rfl

protected instance {G : Type*} [Monoid G] : IsIsometricSMul G (HSFormal.RoundSphere n) :=
  ⟨fun _ ↦ isometry_id⟩

end RoundSphere

theorem exists_norm_lt_roundDist_lt {n : ℕ} {R : ℝ} (hR : 0 < R) :
    ∃ δ > 0, ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ < δ →
      HSFormal.roundDist ((0 : EuclideanSpace ℝ (Fin n)) : OnePoint (EuclideanSpace ℝ (Fin n)))
        (v : OnePoint (EuclideanSpace ℝ (Fin n))) < R := by
  have hc : Continuous fun v : EuclideanSpace ℝ (Fin n) ↦
      HSFormal.roundDist ((0 : EuclideanSpace ℝ (Fin n)) : OnePoint (EuclideanSpace ℝ (Fin n)))
        (v : OnePoint (EuclideanSpace ℝ (Fin n))) :=
    (continuous_roundDist_left _).comp OnePoint.continuous_coe
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hc.continuousAt R hR
  refine ⟨δ, hδ, fun v hv ↦ ?_⟩
  have := h (x := v) (by rwa [dist_zero_right])
  simpa [HSFormal.roundDist, Real.dist_eq] using (le_abs_self _).trans_lt this

section Circle

protected instance subgroup_isIsometricSMul {G X : Type*} [Group G] [PseudoEMetricSpace X] [MulAction G X]
    [IsIsometricSMul G X] (S : Subgroup G) : IsIsometricSMul S X :=
  ⟨fun c ↦ isometry_smul X (c : G)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

protected instance circle_isIsometricSMul : IsIsometricSMul Circle E :=
  ⟨fun z ↦ Isometry.of_dist_eq fun a b ↦ by rw [dist_eq_norm, ← smul_sub, Circle.norm_smul,
    dist_eq_norm]⟩

protected instance circleSphereAction : MulAction Circle (sphere (0 : E) 1) where
  smul z v := ⟨z • (v : E), by rw [mem_sphere_zero_iff_norm, Circle.norm_smul,
    norm_eq_of_mem_sphere]⟩
  one_smul v := Subtype.ext (one_smul Circle (v : E))
  mul_smul z w v := Subtype.ext (mul_smul z w (v : E))

@[simp]
theorem coe_circle_smul_sphere (z : Circle) (v : sphere (0 : E) 1) :
    ((z • v : sphere (0 : E) 1) : E) = z • (v : E) :=
  rfl

protected instance circle_isIsometricSMul_sphere : IsIsometricSMul Circle (sphere (0 : E) 1) :=
  ⟨fun z ↦ Isometry.of_dist_eq fun a b ↦ by
    rw [Subtype.dist_eq, Subtype.dist_eq, coe_circle_smul_sphere, coe_circle_smul_sphere,
      dist_smul]⟩

theorem circle_smul_eq_self_iff {z : Circle} {v : E} (hv : v ≠ 0) : z • v = v ↔ z = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ one_smul _ v⟩
  have h1 : ((z : ℂ) - 1) • v = 0 := by rw [sub_smul, one_smul, ← Circle.smul_def, h, sub_self]
  exact Circle.coe_injective (by
    rw [Circle.coe_one]; exact sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right hv))

theorem eq_one_of_smul_sphere_eq {z : Circle} {v : sphere (0 : E) 1} (h : z • v = v) : z = 1 :=
  (circle_smul_eq_self_iff (ne_zero_of_mem_unit_sphere v)).1 (congrArg Subtype.val h)

theorem circle_smul_sphere (z : Circle) : z • sphere (0 : E) 1 = sphere (0 : E) 1 := by
  ext v
  simp only [Set.mem_smul_set, mem_sphere_zero_iff_norm]
  refine ⟨?_, fun hv ↦ ⟨z⁻¹ • v, by rwa [mem_sphere_zero_iff_norm, Circle.norm_smul],
    smul_inv_smul z v⟩⟩
  rintro ⟨w, hw, rfl⟩
  rw [mem_sphere_zero_iff_norm] at hw
  exact (Circle.norm_smul z w).trans hw

end Circle

protected abbrev LabelSpace (m n : ℕ) := sphere (0 : EuclideanSpace ℂ (Fin m)) 1 × HSFormal.RoundSphere n

section Label

variable {m n : ℕ}

example : CompactSpace (HSFormal.LabelSpace m n) := inferInstance
example : IsIsometricSMul Circle (HSFormal.LabelSpace m n) := inferInstance

protected instance (S : Subgroup Circle) : MulAction S (HSFormal.RoundSphere n) := HSFormal.RoundSphere.instMulAction

protected instance isIsometricSMul_subgroup_roundSphere (S : Subgroup Circle) :
    @IsIsometricSMul S (HSFormal.RoundSphere n) _ (@SemigroupAction.toSMul _ _ _ MulAction.toSemigroupAction) :=
  ⟨fun _ ↦ isometry_id⟩

protected instance (S : Subgroup Circle) : MulAction S (HSFormal.LabelSpace m n) := inferInstance

protected instance (S : Subgroup Circle) : IsIsometricSMul S (HSFormal.LabelSpace m n) := inferInstance

protected instance isIsometricSMul_subgroup_labelSpace (S : Subgroup Circle) :
    @IsIsometricSMul S (HSFormal.LabelSpace m n) _ (@SemigroupAction.toSMul _ _ _ MulAction.toSemigroupAction) :=
  ⟨fun c ↦ isometry_smul (HSFormal.LabelSpace m n) (c : Circle)⟩

theorem smul_univ_prod {G T : Type*} [Group G] [MulAction G T] (g : G) (S : Set (HSFormal.RoundSphere n)) :
    g • ((univ : Set T) ×ˢ S) = univ ×ˢ S := by
  ext ⟨t, z⟩
  refine ⟨?_, fun h ↦ ⟨(g⁻¹ • t, z), ⟨mem_univ _, h.2⟩, by simp⟩⟩
  rintro ⟨⟨t', z'⟩, ⟨-, hz⟩, h⟩
  simp only [Prod.smul_mk, HSFormal.RoundSphere.smul_eq, Prod.mk.injEq] at h
  exact ⟨mem_univ _, h.2 ▸ hz⟩

theorem lipschitzWith_snd : LipschitzWith 1 (Prod.snd : HSFormal.LabelSpace m n → HSFormal.RoundSphere n) :=
  LipschitzWith.prod_snd

theorem snd_smul {G : Type*} [Monoid G] [MulAction G (sphere (0 : EuclideanSpace ℂ (Fin m)) 1)]
    (g : G) (x : HSFormal.LabelSpace m n) : (g • x).2 = x.2 :=
  rfl

end Label

namespace FixedData

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {M : Type*} [TopologicalSpace M] [AddAction ℤ_[p] M]
  (d : HSFormal.FixedData p n M)

protected def Cp : Subgroup Circle := (HSFormal.tailChar p d.j).range

protected def χ : HSFormal.PadicTail p d.j →* d.Cp := (HSFormal.tailChar p d.j).rangeRestrict

@[simp]
theorem coe_χ (g : HSFormal.PadicTail p d.j) : (d.χ g : Circle) = HSFormal.padicChar p d.j g.val := rfl

theorem χ_surjective : Function.Surjective d.χ := MonoidHom.rangeRestrict_surjective _

theorem χ_eq_one_iff {g : HSFormal.PadicTail p d.j} : d.χ g = 1 ↔ g.val ∈ d.H' := by
  rw [← padicChar_eq_one_iff, ← coe_χ, OneMemClass.coe_eq_one]

theorem pow_eq_one_of_mem_Cp {z : Circle} (hz : z ∈ d.Cp) : z ^ p = 1 := by
  obtain ⟨g, rfl⟩ := hz
  exact padicChar_pow_eq_one g.val_mem

theorem exists_χ_ne_one : ∃ g : HSFormal.PadicTail p d.j, d.χ g ≠ 1 := by
  by_contra! h
  have hle : HSFormal.padicPowerSubgroup p d.j ≤ d.H' := fun a ha ↦
    d.χ_eq_one_iff.1 (h (HSFormal.PadicTail.mk a ha))
  exact absurd ((padicPowerSubgroup_le_iff _ _).1 hle) (by omega)

protected instance : Finite d.Cp := by
  refine Set.finite_coe_iff.2 ((Set.finite_range fun a : ZMod (p ^ (d.j + 1)) ↦
    ZMod.toCircle a).subset ?_)
  rintro _ ⟨g, rfl⟩
  exact ⟨_, rfl⟩

theorem card_Cp : Nat.card d.Cp = p := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨g, hg⟩ := d.exists_χ_ne_one
  refine le_antisymm ?_ ?_
  · have hinj : Function.Injective fun z : d.Cp ↦ ((z : Circle) : ℂ) :=
      Circle.coe_injective.comp Subtype.val_injective
    calc Nat.card d.Cp ≤ Nat.card (Polynomial.nthRoots p (1 : ℂ)).toFinset := by
          refine Nat.card_le_card_of_injective (fun z ↦ ⟨((z : Circle) : ℂ), ?_⟩) fun a b h ↦
            hinj (by simpa using h)
          rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hp.pos, ← Circle.coe_one,
            ← d.pow_eq_one_of_mem_Cp z.2]
          exact (map_pow Circle.coeHom _ p).symm
      _ = (Polynomial.nthRoots p (1 : ℂ)).toFinset.card := Nat.card_eq_finsetCard _
      _ ≤ Multiset.card (Polynomial.nthRoots p (1 : ℂ)) := Multiset.toFinset_card_le _
      _ ≤ p := Polynomial.card_nthRoots p 1
  · have hpow : d.χ g ^ p = 1 := Subtype.ext (d.pow_eq_one_of_mem_Cp (d.χ g).2)
    calc p = orderOf (d.χ g) := (orderOf_eq_prime hpow hg).symm
      _ ≤ Nat.card d.Cp := orderOf_le_card

theorem Cp_smul_eq_iff {c : d.Cp} {v : sphere (0 : EuclideanSpace ℂ (Fin d.m)) 1} :
    c • v = v ↔ c = 1 :=
  ⟨fun h ↦ Subtype.ext (eq_one_of_smul_sphere_eq h), fun h ↦ h ▸ one_smul _ v⟩

protected def yS : HSFormal.RoundSphere n := HSFormal.RoundSphere.toOnePoint.symm d.y

theorem dist_yS_infty : dist d.yS HSFormal.RoundSphere.infty = 2 := d.roundDist_y_infty

protected def Z₀S : Set (HSFormal.RoundSphere n) := {z | d.R ≤ dist d.yS z}

theorem Z₀S_eq : d.Z₀S = HSFormal.RoundSphere.toOnePoint ⁻¹' d.Z₀ := rfl

theorem Z₀S_eq_compl_ball : d.Z₀S = (ball d.yS d.R)ᶜ := by
  ext z
  simp [FixedData.Z₀S, dist_comm]

theorem isClosed_Z₀S : IsClosed d.Z₀S := by
  rw [Z₀S_eq_compl_ball]
  exact isOpen_ball.isClosed_compl

theorem infty_mem_Z₀S : HSFormal.RoundSphere.infty ∈ d.Z₀S := by
  change d.R ≤ dist d.yS HSFormal.RoundSphere.infty
  rw [dist_yS_infty]
  linarith [d.R_lt_t, d.t_lt_u, d.u_lt.trans_eq d.roundDist_y_infty]

protected def ZS : Set (HSFormal.LabelSpace d.m n) := univ ×ˢ d.Z₀S

theorem isClosed_ZS : IsClosed d.ZS := isClosed_univ.prod d.isClosed_Z₀S

theorem smul_ZS {G : Type*} [Group G] [MulAction G (sphere (0 : EuclideanSpace ℂ (Fin d.m)) 1)]
    (g : G) : g • d.ZS = d.ZS :=
  smul_univ_prod g _

private def Zamb : Set (EuclideanSpace ℂ (Fin d.m) × HSFormal.RoundSphere n) := d.T ×ˢ d.Z₀S

theorem Zamb_eq : d.Zamb = Prod.map id HSFormal.RoundSphere.toOnePoint ⁻¹' d.Z := rfl

theorem isCompact_T : IsCompact d.T := isCompact_sphere 0 1

theorem isClosed_Zamb : IsClosed d.Zamb := isClosed_sphere.prod d.isClosed_Z₀S

theorem smul_Zamb (z : Circle) : z • d.Zamb = d.Zamb := by
  ext ⟨v, w⟩
  refine ⟨?_, fun h ↦ ⟨(z⁻¹ • v, w), ⟨?_, h.2⟩, Prod.ext (smul_inv_smul z v) rfl⟩⟩
  · rintro ⟨⟨v', w'⟩, ⟨hv, hw⟩, h⟩
    simp only [Prod.smul_mk, HSFormal.RoundSphere.smul_eq, Prod.mk.injEq] at h
    exact ⟨h.1 ▸ (circle_smul_sphere z).subset (smul_mem_smul_set hv), h.2 ▸ hw⟩
  · have := (circle_smul_sphere z⁻¹).subset (smul_mem_smul_set (a := z⁻¹) h.1)
    exact this

private def ZplusAction : SubMulAction (HSFormal.PadicTail p d.j) M where
  carrier := d.Zplus
  smul_mem' g _ hx := (d.vadd_mem_carrier_iff g.val_mem).2 hx

protected def fS (x : M) : HSFormal.RoundSphere n := HSFormal.RoundSphere.toOnePoint.symm (d.f x)

theorem fS_smul (g : HSFormal.PadicTail p d.j) (x : M) : d.fS (g • x) = d.fS x :=
  congrArg HSFormal.RoundSphere.toOnePoint.symm (d.f_vadd g.val_mem x)

private def ρS (x : d.ZplusAction) : sphere (0 : EuclideanSpace ℂ (Fin d.m)) 1 :=
  ⟨d.ρtilde x, d.ρtilde_mem_T x.2⟩

theorem continuous_ρS : Continuous d.ρS :=
  (continuousOn_iff_continuous_domRestrict.1 d.continuousOn_ρtilde).subtype_mk _

theorem ρS_smul (g : HSFormal.PadicTail p d.j) (x : d.ZplusAction) : d.ρS (g • x) = d.χ g • d.ρS x :=
  Subtype.ext (d.ρtilde_vadd _ g.val_mem x)

private def labelMap (x : d.ZplusAction) : HSFormal.LabelSpace d.m n := (d.ρS x, d.fS x)

theorem labelMap_smul (g : HSFormal.PadicTail p d.j) (x : d.ZplusAction) :
    d.labelMap (g • x) = d.χ g • d.labelMap x :=
  Prod.ext (d.ρS_smul g x) (d.fS_smul g x)

section Continuity

variable [ContinuousVAdd ℤ_[p] M] [LocallyCompactSpace M] [FirstCountableTopology M] [T2Space M]

theorem continuous_fS : Continuous d.fS :=
  HSFormal.RoundSphere.toOnePoint.symm.continuous.comp d.continuous_f

theorem continuous_labelMap : Continuous d.labelMap :=
  d.continuous_ρS.prodMk (d.continuous_fS.comp continuous_subtype_val)

theorem label_preimage_closedBall :
    IsCompact (d.fS ⁻¹' closedBall d.yS d.u) ∧ d.fS ⁻¹' closedBall d.yS d.u ⊆ interior d.Zplus := by
  have h : d.fS ⁻¹' closedBall d.yS d.u = d.f ⁻¹' {z | HSFormal.roundDist d.y z ≤ d.u} := by
    ext x
    change HSFormal.roundDist (d.f x) d.y ≤ d.u ↔ HSFormal.roundDist d.y (d.f x) ≤ d.u
    rw [HSFormal.roundDist, HSFormal.roundDist, dist_comm]
  rw [h]
  exact d.label_preimage

end Continuity

end FixedData

end HSFormal
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.TailGroups
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

open Filter

namespace HSFormal

variable {p : ℕ} [Fact p.Prime]

theorem pow_mem_padicPowerSubgroup_iff {l m : ℕ} :
    (p : ℤ_[p]) ^ m ∈ HSFormal.padicPowerSubgroup p l ↔ l ≤ m := by
  rw [← padicPowerSubgroup_le_iff (p := p)]
  exact ((Submodule.toAddSubgroup_le _ _).trans (Ideal.span_singleton_le_iff_mem _)).symm

namespace PadicTail

variable {j : ℕ}

@[simp]
theorem val_inv (g : HSFormal.PadicTail p j) : (g⁻¹).val = -g.val := rfl

@[simp]
theorem val_pow (g : HSFormal.PadicTail p j) (m : ℕ) : (g ^ m).val = m • g.val := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, val_mul, ih, succ_nsmul]

private def subgroup (A : AddSubgroup ℤ_[p]) : Subgroup (HSFormal.PadicTail p j) where
  carrier := {g | g.val ∈ A}
  one_mem' := A.zero_mem
  mul_mem' ha hb := A.add_mem ha hb
  inv_mem' ha := A.neg_mem ha

@[simp]
theorem mem_subgroup {A : AddSubgroup ℤ_[p]} {g : HSFormal.PadicTail p j} : g ∈ subgroup A ↔ g.val ∈ A :=
  Iff.rfl

theorem subgroup_mono {A B : AddSubgroup ℤ_[p]} (h : A ≤ B) :
    subgroup (j := j) A ≤ subgroup B := fun _ hg => h hg

protected def gen (p : ℕ) [Fact p.Prime] (j : ℕ) : HSFormal.PadicTail p j :=
  PadicTail.mk ((p : ℤ_[p]) ^ j) (Ideal.mem_span_singleton_self _)

@[simp]
theorem val_gen : (PadicTail.gen p j).val = (p : ℤ_[p]) ^ j := rfl

theorem val_gen_pow (m : ℕ) : (PadicTail.gen p j ^ m).val = (m : ℤ_[p]) * (p : ℤ_[p]) ^ j := by
  rw [val_pow, val_gen, nsmul_eq_mul]

theorem gen_pow_pow_mem_iff {l k : ℕ} :
    PadicTail.gen p j ^ (p ^ k) ∈ subgroup (HSFormal.padicPowerSubgroup p l) ↔ l ≤ j + k := by
  rw [mem_subgroup, val_gen_pow, Nat.cast_pow, ← pow_add, add_comm k,
    pow_mem_padicPowerSubgroup_iff]

theorem exists_gen_pow (a : ℕ) (g : HSFormal.PadicTail p j) :
    ∃ m < p ^ a, (g⁻¹ * PadicTail.gen p j ^ m) ∈ subgroup (HSFormal.padicPowerSubgroup p (j + a)) := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 g.val_mem
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec a c)
  refine ⟨c.appr a, PadicInt.appr_lt c a, ?_⟩
  rw [mem_subgroup, val_mul, val_inv, val_gen_pow, ← hc]
  refine Ideal.mem_span_singleton'.2 ⟨-e, ?_⟩
  rw [pow_add, show -(c * (p : ℤ_[p]) ^ j) + (c.appr a : ℤ_[p]) * (p : ℤ_[p]) ^ j =
    -((c - c.appr a) * (p : ℤ_[p]) ^ j) by ring, ← he]
  ring

end PadicTail

namespace FixedData

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [AddAction ℤ_[p] M] (d : HSFormal.FixedData p n M)

private def depth (i : ℕ) : ℕ := d.j + (i + 1)

theorem tendsto_depth : Tendsto d.depth atTop atTop :=
  tendsto_atTop_atTop.2 fun b => ⟨b, fun i hi => by simp only [depth]; omega⟩

protected def K (i : ℕ) : Subgroup (HSFormal.PadicTail p d.j) := HSFormal.PadicTail.subgroup (HSFormal.padicPowerSubgroup p (d.depth i))

theorem mem_K {i : ℕ} {g : HSFormal.PadicTail p d.j} :
    g ∈ d.K i ↔ g.val ∈ HSFormal.padicPowerSubgroup p (d.depth i) :=
  Iff.rfl

theorem K_le_H' (i : ℕ) : d.K i ≤ HSFormal.PadicTail.subgroup d.H' :=
  HSFormal.PadicTail.subgroup_mono (d.tail_le_H' (by simp [depth]))

theorem ker_χ : d.χ.ker = HSFormal.PadicTail.subgroup d.H' := by
  ext g
  exact d.χ_eq_one_iff

theorem K_le_ker_χ (i : ℕ) : d.K i ≤ d.χ.ker := d.ker_χ ▸ d.K_le_H' i

protected def G (i : ℕ) : Type := HSFormal.PadicTail p d.j ⧸ d.K i

protected instance (i : ℕ) : CommGroup (d.G i) := inferInstanceAs (CommGroup (HSFormal.PadicTail p d.j ⧸ d.K i))

private def toG (i : ℕ) : HSFormal.PadicTail p d.j →* d.G i := QuotientGroup.mk' (d.K i)

theorem toG_surjective (i : ℕ) : Function.Surjective (d.toG i) := QuotientGroup.mk'_surjective _

theorem toG_eq_one_iff {i : ℕ} {g : HSFormal.PadicTail p d.j} : d.toG i g = 1 ↔ g ∈ d.K i :=
  QuotientGroup.eq_one_iff g

theorem toG_eq_toG_iff {i : ℕ} {g h : HSFormal.PadicTail p d.j} :
    d.toG i g = d.toG i h ↔ g⁻¹ * h ∈ d.K i :=
  QuotientGroup.eq

protected def π (i : ℕ) : d.G i →* d.Cp := QuotientGroup.lift (d.K i) d.χ (d.K_le_ker_χ i)

@[simp]
theorem π_toG (i : ℕ) (g : HSFormal.PadicTail p d.j) : d.π i (d.toG i g) = d.χ g := rfl

theorem π_comp_toG (i : ℕ) : (d.π i).comp (d.toG i) = d.χ := rfl

theorem π_surjective (i : ℕ) : Function.Surjective (d.π i) := fun c => by
  obtain ⟨g, rfl⟩ := d.χ_surjective c
  exact ⟨d.toG i g, rfl⟩

protected def P (i : ℕ) : Subgroup (d.G i) := (d.π i).ker

protected instance (i : ℕ) : (d.P i).Normal := MonoidHom.normal_ker _

theorem mem_P {i : ℕ} {g : d.G i} : g ∈ d.P i ↔ d.π i g = 1 := Iff.rfl

theorem toG_mem_P {i : ℕ} {g : HSFormal.PadicTail p d.j} : d.toG i g ∈ d.P i ↔ g.val ∈ d.H' :=
  d.χ_eq_one_iff

theorem P_eq_map (i : ℕ) : d.P i = (HSFormal.PadicTail.subgroup d.H').map (d.toG i) := by
  have := QuotientGroup.ker_lift (d.K i) d.χ (d.K_le_ker_χ i)
  rw [ker_χ] at this
  exact this

protected def gen (i : ℕ) : d.G i := d.toG i (HSFormal.PadicTail.gen p d.j)

theorem exists_gen_pow (i : ℕ) (g : d.G i) : ∃ m < p ^ (i + 1), d.gen i ^ m = g := by
  obtain ⟨g, rfl⟩ := d.toG_surjective i g
  obtain ⟨m, hm, hK⟩ := HSFormal.PadicTail.exists_gen_pow (i + 1) g
  exact ⟨m, hm, (map_pow _ _ m).symm.trans (d.toG_eq_toG_iff.2 hK).symm⟩

theorem mem_zpowers_gen {i : ℕ} (g : d.G i) : g ∈ Subgroup.zpowers (d.gen i) := by
  obtain ⟨m, -, rfl⟩ := d.exists_gen_pow i g
  exact Subgroup.npow_mem_zpowers _ m

theorem zpowers_gen (i : ℕ) : Subgroup.zpowers (d.gen i) = ⊤ :=
  eq_top_iff.2 fun g _ => d.mem_zpowers_gen g

protected instance (i : ℕ) : IsCyclic (d.G i) := ⟨⟨d.gen i, fun g => d.mem_zpowers_gen g⟩⟩

theorem gen_pow_pow_eq_one_iff {i k : ℕ} : d.gen i ^ (p ^ k) = 1 ↔ i + 1 ≤ k := by
  rw [FixedData.gen, ← map_pow, toG_eq_one_iff, FixedData.K, HSFormal.PadicTail.gen_pow_pow_mem_iff, depth]
  omega

theorem orderOf_gen (i : ℕ) : orderOf (d.gen i) = p ^ (i + 1) :=
  orderOf_eq_prime_pow (by rw [gen_pow_pow_eq_one_iff]; omega) (by rw [gen_pow_pow_eq_one_iff])

theorem natCard_G (i : ℕ) : Nat.card (d.G i) = p ^ (i + 1) :=
  (orderOf_eq_card_of_forall_mem_zpowers d.mem_zpowers_gen).symm.trans (d.orderOf_gen i)

protected instance (i : ℕ) : Finite (d.G i) :=
  Nat.finite_of_card_ne_zero (by rw [natCard_G]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

protected instance (i : ℕ) : Fintype (d.G i) := Fintype.ofFinite _

protected instance (i : ℕ) : DecidableEq (d.G i) := Classical.decEq _

protected instance (i : ℕ) : Fintype (d.G i ⧸ d.P i) := Fintype.ofFinite _

theorem card_G (i : ℕ) : Fintype.card (d.G i) = p ^ (i + 1) := by
  rw [← Nat.card_eq_fintype_card, natCard_G]

private def mulEquivZMod (i : ℕ) : d.G i ≃* Multiplicative (ZMod (p ^ (i + 1))) :=
  mulEquivOfCyclicCardEq (by rw [natCard_G, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
    ZMod.card])

theorem gen_notMem_P (i : ℕ) : d.gen i ∉ d.P i := by
  rw [FixedData.gen, toG_mem_P, HSFormal.PadicTail.val_gen, pow_mem_padicPowerSubgroup_iff]
  omega

theorem π_gen_ne_one (i : ℕ) : d.π i (d.gen i) ≠ 1 := d.gen_notMem_P i

theorem index_P (i : ℕ) : (d.P i).index = p := by
  rw [FixedData.P, Subgroup.index_ker, MonoidHom.range_eq_top.2 (d.π_surjective i), Subgroup.card_top,
    card_Cp]

private def quotientPEquiv (i : ℕ) : d.G i ⧸ d.P i ≃* d.Cp :=
  QuotientGroup.quotientKerEquivOfSurjective _ (d.π_surjective i)

protected def q (i : ℕ) : ℚ := Fintype.card (d.G i)

theorem q_eq (i : ℕ) : d.q i = (p : ℚ) ^ (i + 1) := by
  rw [FixedData.q, card_G, Nat.cast_pow]

theorem q_pos (i : ℕ) : 0 < d.q i := by
  rw [q_eq]
  exact pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _

theorem q_ne_zero (i : ℕ) : d.q i ≠ 0 := (d.q_pos i).ne'

theorem isUnit_q : IsUnit d.q := Pi.isUnit_iff.2 fun i => (d.q_ne_zero i).isUnit

open Classical in

protected def rep (i : ℕ) (g : d.G i) : HSFormal.PadicTail p d.j :=
  if g = 1 then 1 else Function.surjInv (d.toG_surjective i) g

@[simp]
theorem toG_rep (i : ℕ) (g : d.G i) : d.toG i (d.rep i g) = g := by
  unfold FixedData.rep
  split_ifs with h
  · rw [h, map_one]
  · exact Function.surjInv_eq _ g

@[simp]
theorem rep_one (i : ℕ) : d.rep i 1 = 1 := if_pos rfl

@[simp]
theorem χ_rep (i : ℕ) (g : d.G i) : d.χ (d.rep i g) = d.π i g := by
  rw [← π_toG, toG_rep]

protected def cocycle (i : ℕ) (g h : d.G i) : HSFormal.PadicTail p d.j := (d.rep i (g * h))⁻¹ * (d.rep i g * d.rep i h)

theorem cocycle_mem_K (i : ℕ) (g h : d.G i) : d.cocycle i g h ∈ d.K i := by
  rw [FixedData.cocycle, ← toG_eq_toG_iff, map_mul, toG_rep, toG_rep, toG_rep]

theorem rep_mul_rep (i : ℕ) (g h : d.G i) :
    d.rep i g * d.rep i h = d.rep i (g * h) * d.cocycle i g h := by
  rw [FixedData.cocycle, mul_inv_cancel_left]

theorem val_rep_add_val_rep (i : ℕ) (g h : d.G i) :
    (d.rep i g).val + (d.rep i h).val = (d.rep i (g * h)).val + (d.cocycle i g h).val := by
  rw [← HSFormal.PadicTail.val_mul, ← HSFormal.PadicTail.val_mul, rep_mul_rep]

theorem rep_smul_rep_smul (i : ℕ) (g h : d.G i) (x : M) :
    d.rep i g • d.rep i h • x = d.rep i (g * h) • d.cocycle i g h • x := by
  rw [← mul_smul, ← mul_smul, rep_mul_rep]

theorem rep_eq_of_toG (i : ℕ) {g : d.G i} {h : HSFormal.PadicTail p d.j} (hg : d.toG i h = g) :
    (d.rep i g)⁻¹ * h ∈ d.K i := by
  rw [← toG_eq_toG_iff, toG_rep, hg]

theorem fS_rep_smul (i : ℕ) (g : d.G i) (x : M) : d.fS (d.rep i g • x) = d.fS x :=
  d.fS_smul _ x

theorem labelMap_rep_smul (i : ℕ) (g : d.G i) (x : d.ZplusAction) :
    d.labelMap (d.rep i g • x) = d.π i g • d.labelMap x := by
  rw [labelMap_smul, χ_rep]

section Displacement

variable [ContinuousVAdd ℤ_[p] M]

theorem eventually_K_displacement_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ k ∈ d.K i, ∀ x ∈ d.Q,
      k • x ∈ d.φ.source ∧ ‖d.φ (k • x) - d.φ x‖ < ε :=
  (d.eventually_displacement_lt d.tendsto_depth hε).mono fun _ hi k hk x hx => hi k.val hk x hx

theorem eventually_cocycle_displacement_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ g h : d.G i, ∀ x ∈ d.Q,
      d.cocycle i g h • x ∈ d.φ.source ∧ ‖d.φ (d.cocycle i g h • x) - d.φ x‖ < ε :=
  (d.eventually_K_displacement_lt hε).mono fun i hi g h => hi _ (d.cocycle_mem_K i g h)

end Displacement

end FixedData

end HSFormal
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Cubical.DualBridge
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.Cubical

open CategoryTheory Category Limits Preadditive Matrix HSFormal.Compression HSFormal.LTheory

universe v u

protected structure MatRealization {V : Type u} [Category.{v} V] [Preadditive V]
    (J : Compression.StrictInvolution V) where
  
  obj : (ι : Type) → [Fintype ι] → V
  
  mat : {ι κ : Type} → [Fintype ι] → [Fintype κ] → Matrix κ ι ℚ → (obj ι ⟶ obj κ)
  mat_add : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A B : Matrix κ ι ℚ),
    mat (A + B) = mat A + mat B
  mat_mul : ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (A : Matrix μ κ ℚ)
    (B : Matrix κ ι ℚ), mat (A * B) = mat B ≫ mat A
  mat_one : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], mat (1 : Matrix ι ι ℚ) = 𝟙 (obj ι)
  star_mat : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix κ ι ℚ), J.star (mat A) = mat Aᵀ

namespace MatRealization

variable {V : Type u} [Category.{v} V] [Preadditive V] {J : Compression.StrictInvolution V}
  (R : Cubical.MatRealization J)

private def matHom {ι κ : Type} [Fintype ι] [Fintype κ] : Matrix κ ι ℚ →+ (R.obj ι ⟶ R.obj κ) :=
  AddMonoidHom.mk' R.mat R.mat_add

theorem mat_zero {ι κ : Type} [Fintype ι] [Fintype κ] : R.mat (0 : Matrix κ ι ℚ) = 0 :=
  map_zero R.matHom

theorem mat_units_smul {ι κ : Type} [Fintype ι] [Fintype κ] (u : ℤˣ) (A : Matrix κ ι ℚ) :
    u • R.mat A = R.mat ((((u : ℤ) : ℚ)) • A) := by
  rw [Units.smul_def]
  change (u : ℤ) • R.matHom A = R.matHom _
  rw [← map_zsmul]
  congr 1

open BasedComplex

protected abbrev blk {X Y : Type} (u : Matrix Y X ℚ) (P : X → Prop) (Q : Y → Prop) :
    Matrix {y // Q y} {x // P x} ℚ :=
  u.submatrix Subtype.val Subtype.val

theorem blk_mul {X Y Z : Type} [Fintype Y] {P : X → Prop} {Q : Y → Prop} {S : Z → Prop}
    [DecidablePred Q] (u : Matrix Z Y ℚ) (w : Matrix Y X ℚ)
    (h : ∀ κ σ, w κ σ ≠ 0 → P σ → Q κ) : MatRealization.blk u Q S * MatRealization.blk w P Q = MatRealization.blk (u * w) P S := by
  ext σ τ
  simp only [mul_apply, submatrix_apply]
  exact sum_subtype_eq (fun κ ↦ u σ.1 κ * w κ τ.1) fun κ hκ ↦ h κ τ.1 (right_ne_zero_of_mul hκ) τ.2

theorem blk_mul' {X Y Z : Type} [Fintype Y] {P : X → Prop} {Q : Y → Prop} {S : Z → Prop}
    [DecidablePred Q] (u : Matrix Z Y ℚ) (w : Matrix Y X ℚ)
    (h : ∀ κ σ, u σ κ ≠ 0 → S σ → Q κ) : MatRealization.blk u Q S * MatRealization.blk w P Q = MatRealization.blk (u * w) P S := by
  ext σ τ
  simp only [mul_apply, submatrix_apply]
  exact sum_subtype_eq (fun κ ↦ u σ.1 κ * w κ τ.1) fun κ hκ ↦ h κ σ.1 (left_ne_zero_of_mul hκ) σ.2

theorem blk_eq_zero {X Y : Type} {P : X → Prop} {Q : Y → Prop} (u : Matrix Y X ℚ)
    (h : ∀ κ σ, u κ σ ≠ 0 → P σ → Q κ → False) : MatRealization.blk u P Q = 0 := by
  ext σ τ; exact by_contra fun h' ↦ h _ _ h' τ.2 σ.2

theorem blk_add {X Y : Type} (u w : Matrix Y X ℚ) (P : X → Prop) (Q : Y → Prop) :
    MatRealization.blk (u + w) P Q = MatRealization.blk u P Q + MatRealization.blk w P Q := rfl

theorem blk_transpose {X Y : Type} (u : Matrix Y X ℚ) (P : X → Prop) (Q : Y → Prop) :
    (MatRealization.blk u P Q)ᵀ = MatRealization.blk uᵀ Q P := rfl

theorem blk_one {X : Type} [DecidableEq X] (P : X → Prop) : MatRealization.blk (1 : Matrix X X ℚ) P P = 1 := by
  ext σ τ; simp [one_apply, Subtype.ext_iff]

private abbrev complex (C : Cubical.BasedComplex) : ChainComplex V ℤ where
  X r := R.obj (BasedComplex.Cells C r)
  d r r' := R.mat (MatRealization.blk C.d (fun σ ↦ (C.deg σ : ℤ) = r) fun σ ↦ (C.deg σ : ℤ) = r')
  shape r r' h := by
    rw [blk_eq_zero, R.mat_zero]
    intro κ σ h' hσ hκ
    have := C.d_deg κ σ h'
    exact h (by change r' + 1 = r; omega)
  d_comp_d' r r' r'' h _ := by
    rw [← R.mat_mul, blk_mul _ _ fun κ σ h' hσ ↦ by
      have := C.d_deg κ σ h'; change r' + 1 = r at h; omega, C.d_d]
    exact R.mat_zero

@[simp] lemma complex_X.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} (R : HSFormal.Cubical.MatRealization.{_lu0, _lu1} J) (C : HSFormal.Cubical.BasedComplex) (r : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.Cubical.MatRealization.complex.{_lu0, _lu1} R C) r) (HSFormal.Cubical.MatRealization.obj.{_lu0, _lu1} R (C.Cells r)) := by intros; rfl
@[simp] lemma complex_d.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} (R : HSFormal.Cubical.MatRealization.{_lu0, _lu1} J) (C : HSFormal.Cubical.BasedComplex) (r r' : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.d.{_lu0, _lu1, 0} (HSFormal.Cubical.MatRealization.complex.{_lu0, _lu1} R C) r r') (HSFormal.Cubical.MatRealization.mat.{_lu0, _lu1} R (HSFormal.Cubical.MatRealization.blk C.d (fun (σ : C.X) => Eq.{1} (↑(C.deg σ)) r) fun (σ : C.X) => Eq.{1} (↑(C.deg σ)) r')) := by intros; rfl
variable {C D E : Cubical.BasedComplex}

protected def hom (f : Cubical.BasedComplex.Hom C D) : R.complex C ⟶ R.complex D where
  f r := R.mat (MatRealization.blk f.f (fun σ ↦ (C.deg σ : ℤ) = r) fun σ ↦ (D.deg σ : ℤ) = r)
  comm' r r' h := by
    simp only [complex_d, complex_X]
    rw [← R.mat_mul, ← R.mat_mul, blk_mul _ _ fun κ σ h' hσ ↦ by
      have := f.deg0 κ σ h'; omega, blk_mul _ _ fun κ σ h' hσ ↦ by
      have := C.d_deg κ σ h'; change r' + 1 = r at h; omega, f.comm]

@[simp] lemma hom_f.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} (R : HSFormal.Cubical.MatRealization.{_lu0, _lu1} J) {C D : HSFormal.Cubical.BasedComplex} (f : C.Hom D) (r : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.Cubical.MatRealization.hom.{_lu0, _lu1} R f) r) (HSFormal.Cubical.MatRealization.mat.{_lu0, _lu1} R (HSFormal.Cubical.MatRealization.blk f.f (fun (σ : C.X) => Eq.{1} (↑(C.deg σ)) r) fun (σ : D.X) => Eq.{1} (↑(D.deg σ)) r)) := by intros; rfl
theorem hom_comp (g : Cubical.BasedComplex.Hom D E) (f : Cubical.BasedComplex.Hom C D) :
    R.hom (g.comp f) = R.hom f ≫ R.hom g := by
  ext r
  simp only [hom_f, HomologicalComplex.comp_f, ← R.mat_mul, Hom.comp_f]
  rw [blk_mul _ _ fun κ σ h' hσ ↦ by have := f.deg0 κ σ h'; omega]

theorem hom_id (C : Cubical.BasedComplex) : R.hom (Cubical.BasedComplex.Hom.id C) = 𝟙 (R.complex C) := by
  ext r
  rw [hom_f, Hom.id_f, blk_one, R.mat_one]
  rfl

private def htpy {f g : Cubical.BasedComplex.Hom C D} (H : BasedComplex.Htpy f g) : Homotopy (R.hom f) (R.hom g) where
  hom r r' := R.mat (MatRealization.blk H.h (fun σ ↦ (C.deg σ : ℤ) = r) fun σ ↦ (D.deg σ : ℤ) = r')
  zero r r' h := by
    rw [blk_eq_zero, R.mat_zero]
    intro κ σ h' hσ hκ
    have := H.deg1 κ σ h'
    exact h (by change r + 1 = r'; omega)
  comm r := by
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel r (r - 1) by simp),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (r + 1) r by simp)]
    simp only [complex_d, hom_f]
    rw [← R.mat_mul, ← R.mat_mul, blk_mul _ _ fun κ σ h' hσ ↦ by
        have := C.d_deg κ σ h'; omega,
      blk_mul _ _ fun κ σ h' hσ ↦ by have := H.deg1 κ σ h'; omega, ← R.mat_add, ← R.mat_add]
    congr 1
    rw [← blk_add, ← blk_add]
    congr 1
    have := H.eq
    rw [sub_eq_iff_eq_add] at this
    rw [this]
    abel

theorem negOnePow_cast_eq {N : ℕ} {r : ℤ} {k : ℕ} (hk : (k : ℤ) = N - r) :
    (((r.negOnePow : ℤˣ) : ℤ) : ℚ) = (-1) ^ N * (-1) ^ k := by
  obtain rfl : r = N - k := by omega
  rw [Int.negOnePow_sub, Units.val_mul, Int.cast_mul, Int.cast_negOnePow_natCast,
    Int.cast_negOnePow_natCast]

theorem eqToHom_complex_X (C : Cubical.BasedComplex) {a b : ℤ} (h : a = b) :
    eqToHom (congrArg (R.complex C).X h) =
      R.mat (MatRealization.blk 1 (fun σ ↦ (C.deg σ : ℤ) = a) fun σ ↦ (C.deg σ : ℤ) = b) := by
  subst h
  rw [eqToHom_refl, blk_one, R.mat_one]

variable (N : ℕ)

protected def dualIso (C : Cubical.BasedComplex) (hN : C.DimLE N) :
    Compression.dualComplex J N (R.complex C) ≅ R.complex (C.dual N hN) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun r ↦
      { hom := R.mat (MatRealization.blk 1 (fun σ ↦ (C.deg σ : ℤ) = N - r)
          fun σ ↦ ((C.dual N hN).deg σ : ℤ) = r)
        inv := R.mat (MatRealization.blk 1 (fun σ ↦ ((C.dual N hN).deg σ : ℤ) = r)
          fun σ ↦ (C.deg σ : ℤ) = N - r)
        hom_inv_id := by
          rw [← R.mat_mul, blk_mul _ _ fun κ σ h hσ ↦ by
            obtain rfl : κ = σ := by by_contra h'; exact h (one_apply_ne h')
            have := hN κ; change ((N - C.deg κ : ℕ) : ℤ) = r; omega, Matrix.one_mul, blk_one,
            R.mat_one]
        inv_hom_id := by
          rw [← R.mat_mul, blk_mul _ _ fun κ σ h hσ ↦ by
            obtain rfl : κ = σ := by by_contra h'; exact h (one_apply_ne h')
            have := hN κ; change ((N - C.deg κ : ℕ) : ℤ) = r at hσ; omega, Matrix.one_mul,
            blk_one, R.mat_one] })
    (fun r r' h ↦ by
      change r' + 1 = r at h
      simp only [complex_d, dualComplex_d, R.star_mat, R.mat_units_smul, ← R.mat_mul]
      rw [blk_mul _ _ fun κ σ h₁ hσ ↦ by
          obtain rfl : κ = σ := by by_contra h'; exact h₁ (one_apply_ne h')
          have := hN κ; change ((N - C.deg κ : ℕ) : ℤ) = r; omega, Matrix.mul_one]
      rw [show ((((r.negOnePow : ℤˣ) : ℤ) : ℚ) • (MatRealization.blk C.d (fun σ ↦ (C.deg σ : ℤ) = N - r')
          fun σ ↦ (C.deg σ : ℤ) = N - r)ᵀ) = MatRealization.blk ((((r.negOnePow : ℤˣ) : ℤ) : ℚ) • C.dᵀ)
          (fun σ ↦ (C.deg σ : ℤ) = N - r) (fun σ ↦ (C.deg σ : ℤ) = N - r') from rfl,
        blk_mul' _ _ fun κ σ h₁ hσ ↦ by
          obtain rfl : κ = σ := by by_contra h'; exact h₁ (one_apply_ne (Ne.symm h'))
          have := hN κ; change ((N - C.deg κ : ℕ) : ℤ) = r' at hσ; omega, Matrix.one_mul]
      congr 1
      ext σ τ
      have hτ : (C.deg τ.1 : ℤ) = N - r := τ.2
      simp only [submatrix_apply, Matrix.smul_apply, transpose_apply, smul_eq_mul, BasedComplex.sgn, mul_diagonal,
        negOnePow_cast_eq hτ]
      ring)

variable {N}

theorem dualIso_hom_f (C : Cubical.BasedComplex) (hN : C.DimLE N) (r : ℤ) :
    (R.dualIso N C hN).hom.f r = R.mat (MatRealization.blk 1 (fun σ ↦ (C.deg σ : ℤ) = N - r)
      fun σ ↦ ((C.dual N hN).deg σ : ℤ) = r) := rfl

variable {C : Cubical.BasedComplex} {hN : C.DimLE N}

protected def dualityMap (φ : Cubical.BasedComplex.Hom (C.dual N hN) C) :
    Compression.dualComplex J N (R.complex C) ⟶ R.complex C :=
  (R.dualIso N C hN).hom ≫ R.hom φ

theorem dualityMap_f (φ : Cubical.BasedComplex.Hom (C.dual N hN) C) (r : ℤ) :
    (R.dualityMap φ).f r = R.mat (MatRealization.blk φ.f (fun σ ↦ (C.deg σ : ℤ) = N - r)
      fun σ ↦ (C.deg σ : ℤ) = r) := by
  rw [MatRealization.dualityMap, HomologicalComplex.comp_f, dualIso_hom_f, hom_f, ← R.mat_mul,
    blk_mul _ _ fun κ σ h hσ ↦ by
      obtain rfl : κ = σ := by by_contra h'; exact h (one_apply_ne h')
      have := hN κ; change ((N - C.deg κ : ℕ) : ℤ) = r; omega, Matrix.mul_one]

theorem isStrictSymm_dualityMap {φ : Cubical.BasedComplex.Hom (C.dual N hN) C} (h : BasedComplex.IsSymm hN φ) :
    LTheory.IsStrictSymm J N (R.dualityMap φ) := by
  show LTheory.transposeHom J N (R.dualityMap φ) = R.dualityMap φ
  ext r
  rw [transposeHom_f, dualityMap_f, dualityMap_f, R.star_mat, eqToHom_complex_X,
    ← R.mat_mul, blk_transpose, blk_mul' _ _ fun κ σ h₁ hσ ↦ by
      obtain rfl : κ = σ := by by_contra h'; exact h₁ (one_apply_ne (Ne.symm h'))
      change (C.deg κ : ℤ) = r at hσ; omega, Matrix.one_mul, R.mat_units_smul]
  congr 1
  ext σ τ
  have hσ : (C.deg σ.1 : ℤ) = r := σ.2
  have hle := hN σ.1
  have hc : (((r * (N - r)).negOnePow : ℤˣ) : ℤ) =
      (((C.deg σ.1 * (N - C.deg σ.1) : ℕ) : ℤ).negOnePow : ℤˣ) := by
    congr 2; push_cast [Nat.cast_sub hle]; rw [hσ]
  simp only [Matrix.smul_apply, submatrix_apply, transpose_apply, smul_eq_mul, hc,
    Int.cast_negOnePow_natCast, ← eps_eq_neg_one_pow C hN]
  · exact (isSymm_iff φ).mp h σ.1 τ.1
  · omega

protected abbrev symPoincare (P : BasedComplex.SymDuality C N hN) : LTheory.SymPoincare J N where
  C := R.complex C
  p := 𝟙 _
  p_idem := by simp
  support r hr := by
    show 𝟙 (R.obj (BasedComplex.Cells C r)) = 0
    rw [← R.mat_one, show (1 : Matrix (BasedComplex.Cells C r) (BasedComplex.Cells C r) ℚ) = 0 from ?_, R.mat_zero]
    ext σ
    have := hN σ.1
    have : (C.deg σ.1 : ℤ) = r := σ.2
    omega
  φ := R.dualityMap P.hom
  φ_kar := by simp
  symm := R.isStrictSymm_dualityMap P.symm
  poincare := by
    refine ⟨R.hom P.inv ≫ (R.dualIso N C hN).inv, by simp, ⟨?_⟩, ⟨?_⟩⟩
    · refine LTheory.homotopyCongr (R.htpy P.invHom) ?_ (R.hom_id C)
      rw [R.hom_comp]; simp [MatRealization.dualityMap]
    · refine LTheory.homotopyCongr (((R.htpy P.homInv).compRight (R.dualIso N C hN).inv).compLeft
        (R.dualIso N C hN).hom) ?_ ?_
      · rw [R.hom_comp]; simp [MatRealization.dualityMap]
      · simp [R.hom_id]

theorem symPoincare_φ (P : BasedComplex.SymDuality C N hN) : (R.symPoincare P).φ = R.dualityMap P.hom := rfl

end MatRealization

namespace BasedComplex

variable {V : Type u} [Category.{v} V] [Preadditive V] {J : Compression.StrictInvolution V}
  (R : Cubical.MatRealization J)

protected def CPcell.symPoincare : LTheory.SymPoincare J 4 := R.symPoincare BasedComplex.CPcell.duality

theorem CPcell.symPoincare_φ_middle :
    (BasedComplex.CPcell.symPoincare R).φ.f 2 = R.mat (Cubical.MatRealization.blk 1
      (fun σ ↦ (BasedComplex.CPcell.deg σ : ℤ) = 4 - 2) fun σ ↦ (BasedComplex.CPcell.deg σ : ℤ) = 2) := by
  show (R.symPoincare BasedComplex.CPcell.duality).φ.f 2 = _
  rw [Cubical.MatRealization.symPoincare_φ, Cubical.MatRealization.dualityMap_f]
  congr 1
  ext ⟨i, hi⟩ ⟨j, hj⟩
  change ((2 * (i : ℕ) : ℕ) : ℤ) = 2 at hi
  change ((2 * (j : ℕ) : ℕ) : ℤ) = (4 : ℕ) - 2 at hj
  have hi' : i = 1 := Fin.ext (by simp; omega)
  have hj' : j = 1 := Fin.ext (by simp; omega)
  subst hi' hj'
  simp [BasedComplex.CPcell.duality_hom, BasedComplex.CPcell.φ_f]

end BasedComplex

end HSFormal.Cubical

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Cubical.Grid
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.Cubical

open Matrix
open scoped Kronecker

namespace BasedComplex

variable {C C' D D' E : Cubical.BasedComplex} {N N' M : ℕ}

@[simp] theorem Htpy.trans_h {f g k : BasedComplex.Hom C D} (H : BasedComplex.Htpy f g) (H' : BasedComplex.Htpy g k) :
    (H.trans H').h = H.h + H'.h := rfl

@[simp] theorem Htpy.symm_h {f g : BasedComplex.Hom C D} (H : BasedComplex.Htpy f g) : H.symm.h = -H.h := rfl

@[simp] theorem Htpy.compLeft_h {f g : BasedComplex.Hom C D} (p : BasedComplex.Hom D D') (H : BasedComplex.Htpy f g) :
    (H.compLeft p).h = p.f * H.h := rfl

@[simp] theorem Htpy.compRight_h {f g : BasedComplex.Hom C D} (H : BasedComplex.Htpy f g) (p : BasedComplex.Hom C' C) :
    (H.compRight p).h = H.h * p.f := rfl

@[simp] theorem Htpy.congr_h {f g f' g' : BasedComplex.Hom C D} (H : BasedComplex.Htpy f g) (hf : f = f') (hg : g = g') :
    (H.congr hf hg).h = H.h := by
  subst hf hg; rfl

@[simp] theorem Htpy.ofEq_h {f g : BasedComplex.Hom C D} (h : f = g) : (BasedComplex.Htpy.ofEq h).h = 0 := by
  subst h; rfl

@[simp] theorem Htpy.tensorRight_h {f f' : BasedComplex.Hom C C'} (H : BasedComplex.Htpy f f') (g : BasedComplex.Hom D D') :
    (H.tensorRight g).h = H.h ⊗ₖ g.f := rfl

@[simp] theorem Htpy.tensorLeft_h (f : BasedComplex.Hom C C') {g g' : BasedComplex.Hom D D'} (H : BasedComplex.Htpy g g') :
    (BasedComplex.Htpy.tensorLeft f H).h = (f.f * C.sgn) ⊗ₖ H.h := rfl

theorem HtpyEquiv.trans_homInv_h (e : BasedComplex.HtpyEquiv C D) (e' : BasedComplex.HtpyEquiv D D') :
    (e.trans e').homInv.h = e.inv.f * (e'.homInv.h * e.hom.f) + e.homInv.h := by
  simp [BasedComplex.HtpyEquiv.trans]

theorem HtpyEquiv.trans_invHom_h (e : BasedComplex.HtpyEquiv C D) (e' : BasedComplex.HtpyEquiv D D') :
    (e.trans e').invHom.h = e'.hom.f * (e.invHom.h * e'.inv.f) + e'.invHom.h := by
  simp [BasedComplex.HtpyEquiv.trans]

theorem HtpyEquiv.tensor_homInv_h (e : BasedComplex.HtpyEquiv C C') (e' : BasedComplex.HtpyEquiv D D') :
    (e.tensor e').homInv.h =
      e.homInv.h ⊗ₖ (e'.inv.f * e'.hom.f) + C.sgn ⊗ₖ e'.homInv.h := by
  simp [BasedComplex.HtpyEquiv.tensor]

theorem HtpyEquiv.tensor_invHom_h (e : BasedComplex.HtpyEquiv C C') (e' : BasedComplex.HtpyEquiv D D') :
    (e.tensor e').invHom.h =
      e.invHom.h ⊗ₖ (e'.hom.f * e'.inv.f) + C'.sgn ⊗ₖ e'.invHom.h := by
  simp [BasedComplex.HtpyEquiv.tensor]

theorem dimLE_point : BasedComplex.point.DimLE 0 := fun _ ↦ le_rfl

theorem DimLE.prod : (n : ℕ) → {C : Fin n → Cubical.BasedComplex} → (∀ i, (C i).DimLE 1) →
    (BasedComplex.prodComplex n C).DimLE n
  | 0, _, _ => dimLE_point
  | n + 1, _, h => fun p ↦ by
    have h₀ := h 0 p.1
    have h₁ := BasedComplex.DimLE.prod n (fun i ↦ h i.succ) p.2
    change _ + _ ≤ n + 1
    omega

protected def point.dualHom : BasedComplex.Hom (BasedComplex.point.dual 0 dimLE_point) BasedComplex.point where
  f := 1
  deg0 _ _ _ := rfl
  comm := by simp [BasedComplex.point]

protected def point.duality : BasedComplex.SymDuality BasedComplex.point 0 dimLE_point where
  toHtpyEquiv := BasedComplex.HtpyEquiv.ofIso BasedComplex.point.dualHom 1 (fun _ _ _ ↦ rfl) (by simp [BasedComplex.point.dualHom])
    (by simp [BasedComplex.point.dualHom])
  symm := by apply BasedComplex.Hom.ext; ext ⟨⟩ ⟨⟩; simp [transpose_f, BasedComplex.eps, BasedComplex.HtpyEquiv.ofIso, BasedComplex.point.dualHom, BasedComplex.point]

@[simp] theorem point.duality_hom_f : BasedComplex.point.duality.hom.f = 1 := rfl
@[simp] theorem point.duality_inv_f : BasedComplex.point.duality.inv.f = 1 := rfl
@[simp] theorem point.duality_homInv_h : BasedComplex.point.duality.homInv.h = 0 := BasedComplex.Htpy.ofEq_h _
@[simp] theorem point.duality_invHom_h : BasedComplex.point.duality.invHom.h = 0 := BasedComplex.Htpy.ofEq_h _

protected def HtpyEquiv.castDim {hN : C.DimLE N} (e : BasedComplex.HtpyEquiv (C.dual N hN) D) (h : N = N')
    (hN' : C.DimLE N') : BasedComplex.HtpyEquiv (C.dual N' hN') D := by
  subst h; exact e

section CastDim

variable {hN : C.DimLE N} (e : BasedComplex.HtpyEquiv (C.dual N hN) D) (h : N = N') (hN' : C.DimLE N')

@[simp] theorem HtpyEquiv.castDim_hom_f : (e.castDim h hN').hom.f = e.hom.f := by subst h; rfl
@[simp] theorem HtpyEquiv.castDim_inv_f : (e.castDim h hN').inv.f = e.inv.f := by subst h; rfl
@[simp] theorem HtpyEquiv.castDim_homInv_h : (e.castDim h hN').homInv.h = e.homInv.h := by
  subst h; rfl
@[simp] theorem HtpyEquiv.castDim_invHom_h : (e.castDim h hN').invHom.h = e.invHom.h := by
  subst h; rfl

end CastDim

protected def SymDuality.castDim {hN : C.DimLE N} (P : BasedComplex.SymDuality C N hN) (h : N = N')
    (hN' : C.DimLE N') : BasedComplex.SymDuality C N' hN' := by
  subst h; exact P

theorem SymDuality.castDim_toHtpyEquiv {hN : C.DimLE N} (P : BasedComplex.SymDuality C N hN) (h : N = N')
    (hN' : C.DimLE N') : (P.castDim h hN').toHtpyEquiv = P.toHtpyEquiv.castDim h hN' := by
  subst h; rfl

@[simp] theorem SymDuality.castDim_hom_f {hN : C.DimLE N} (P : BasedComplex.SymDuality C N hN) (h : N = N')
    (hN' : C.DimLE N') : (P.castDim h hN').hom.f = P.hom.f := by subst h; rfl

@[simp] theorem SymDuality.castDim_inv_f {hN : C.DimLE N} (P : BasedComplex.SymDuality C N hN) (h : N = N')
    (hN' : C.DimLE N') : (P.castDim h hN').inv.f = P.inv.f := by subst h; rfl

protected def HtpyEquiv.dualTensor {hC : C.DimLE N} {hC' : C'.DimLE M} (e : BasedComplex.HtpyEquiv (C.dual N hC) D)
    (e' : BasedComplex.HtpyEquiv (C'.dual M hC') D') :
    BasedComplex.HtpyEquiv ((C.tensor C').dual (N + M) (hC.tensor hC')) (D.tensor D') :=
  (BasedComplex.dualTensorEquiv hC hC').trans (e.tensor e')

section DualTensor

variable {hC : C.DimLE N} {hC' : C'.DimLE M} (e : BasedComplex.HtpyEquiv (C.dual N hC) D)
  (e' : BasedComplex.HtpyEquiv (C'.dual M hC') D')

theorem HtpyEquiv.dualTensor_hom_f :
    (e.dualTensor e').hom.f = (e.hom.f ⊗ₖ e'.hom.f) * BasedComplex.koszul C C' M := rfl

theorem HtpyEquiv.dualTensor_inv_f :
    (e.dualTensor e').inv.f = BasedComplex.koszul C C' M * (e.inv.f ⊗ₖ e'.inv.f) := rfl

theorem HtpyEquiv.dualTensor_homInv_h :
    (e.dualTensor e').homInv.h = BasedComplex.koszul C C' M *
      ((e.homInv.h ⊗ₖ (e'.inv.f * e'.hom.f) + (C.dual N hC).sgn ⊗ₖ e'.homInv.h) *
        BasedComplex.koszul C C' M) := by
  rw [BasedComplex.HtpyEquiv.dualTensor, BasedComplex.HtpyEquiv.trans_homInv_h, BasedComplex.HtpyEquiv.tensor_homInv_h]
  simp [BasedComplex.dualTensorEquiv, BasedComplex.tensorDual]
  erw [BasedComplex.Htpy.ofEq_h, add_zero]
  rfl

theorem HtpyEquiv.dualTensor_invHom_h :
    (e.dualTensor e').invHom.h =
      e.invHom.h ⊗ₖ (e'.hom.f * e'.inv.f) + D.sgn ⊗ₖ e'.invHom.h := by
  rw [BasedComplex.HtpyEquiv.dualTensor, BasedComplex.HtpyEquiv.trans_invHom_h, BasedComplex.HtpyEquiv.tensor_invHom_h]
  simp [BasedComplex.dualTensorEquiv]

theorem SymDuality.tensor_toHtpyEquiv {P : BasedComplex.SymDuality C N hC} {Q : BasedComplex.SymDuality C' M hC'} :
    (P.tensor Q).toHtpyEquiv = P.toHtpyEquiv.dualTensor Q.toHtpyEquiv := rfl

end DualTensor

protected def HtpyEquiv.dualProd : (n : ℕ) → {C D : Fin n → Cubical.BasedComplex} → (hC : ∀ i, (C i).DimLE 1) →
    (∀ i, BasedComplex.HtpyEquiv ((C i).dual 1 (hC i)) (D i)) →
    BasedComplex.HtpyEquiv ((BasedComplex.prodComplex n C).dual n (BasedComplex.DimLE.prod n hC)) (BasedComplex.prodComplex n D)
  | 0, _, _, _, _ => BasedComplex.point.duality.toHtpyEquiv
  | n + 1, _, _, hC, e => ((e 0).dualTensor (BasedComplex.HtpyEquiv.dualProd n (fun i ↦ hC i.succ)
      fun i ↦ e i.succ)).castDim (Nat.add_comm 1 n) _

protected def SymDuality.prod : (n : ℕ) → {C : Fin n → Cubical.BasedComplex} → (hC : ∀ i, (C i).DimLE 1) →
    (∀ i, BasedComplex.SymDuality (C i) 1 (hC i)) → BasedComplex.SymDuality (BasedComplex.prodComplex n C) n (BasedComplex.DimLE.prod n hC)
  | 0, _, _, _ => BasedComplex.point.duality
  | n + 1, _, hC, P => ((P 0).tensor (BasedComplex.SymDuality.prod n (fun i ↦ hC i.succ)
      fun i ↦ P i.succ)).castDim (Nat.add_comm 1 n) _

theorem SymDuality.prod_toHtpyEquiv : (n : ℕ) → {C : Fin n → Cubical.BasedComplex} →
    (hC : ∀ i, (C i).DimLE 1) → (P : ∀ i, BasedComplex.SymDuality (C i) 1 (hC i)) →
    (BasedComplex.SymDuality.prod n hC P).toHtpyEquiv = BasedComplex.HtpyEquiv.dualProd n hC fun i ↦ (P i).toHtpyEquiv
  | 0, _, _, _ => rfl
  | n + 1, _, hC, P => by
    rw [BasedComplex.SymDuality.prod, BasedComplex.SymDuality.castDim_toHtpyEquiv, BasedComplex.SymDuality.tensor_toHtpyEquiv,
      BasedComplex.SymDuality.prod_toHtpyEquiv n]
    rfl

theorem HtpyEquiv.dualProd_succ {n : ℕ} {C D : Fin (n + 1) → Cubical.BasedComplex}
    (hC : ∀ i, (C i).DimLE 1) (e : ∀ i, BasedComplex.HtpyEquiv ((C i).dual 1 (hC i)) (D i)) :
    BasedComplex.HtpyEquiv.dualProd (n + 1) hC e = ((e 0).dualTensor (BasedComplex.HtpyEquiv.dualProd n (fun i ↦ hC i.succ)
      fun i ↦ e i.succ)).castDim (Nat.add_comm 1 n) _ := rfl

protected def Hom.prod : (n : ℕ) → {C D : Fin n → Cubical.BasedComplex} → (∀ i, BasedComplex.Hom (C i) (D i)) →
    BasedComplex.Hom (BasedComplex.prodComplex n C) (BasedComplex.prodComplex n D)
  | 0, _, _, _ => BasedComplex.Hom.id BasedComplex.point
  | n + 1, _, _, f => (f 0).tensor (BasedComplex.Hom.prod n fun i ↦ f i.succ)

private def prodCycle : (n : ℕ) → {C : Fin n → Cubical.BasedComplex} → (∀ i, (C i).X → ℚ) →
    (BasedComplex.prodComplex n C).X → ℚ
  | 0, _, _ => fun _ ↦ 1
  | n + 1, _, z => fun p ↦ z 0 p.1 * prodCycle n (fun i ↦ z i.succ) p.2

theorem IsCycle.castDim {z : C.X → ℚ} (hz : BasedComplex.IsCycle C N z) (h : N = N') : BasedComplex.IsCycle C N' z :=
  h ▸ hz

theorem isCycle_point : BasedComplex.IsCycle BasedComplex.point 0 fun _ ↦ 1 := ⟨fun _ _ ↦ rfl, by simp [BasedComplex.point]⟩

theorem IsCycle.prod : (n : ℕ) → {C : Fin n → Cubical.BasedComplex} → {z : ∀ i, (C i).X → ℚ} →
    (∀ i, BasedComplex.IsCycle (C i) 1 (z i)) → BasedComplex.IsCycle (BasedComplex.prodComplex n C) n (prodCycle n z)
  | 0, _, _, _ => isCycle_point
  | n + 1, _, _, h => ((h 0).tensor (BasedComplex.IsCycle.prod n fun i ↦ h i.succ)).castDim (Nat.add_comm 1 n)

theorem SymDuality.aug_prod : (n : ℕ) → {C : Fin n → Cubical.BasedComplex} →
    {hC : ∀ i, (C i).DimLE 1} → {P : ∀ i, BasedComplex.SymDuality (C i) 1 (hC i)} →
    {z : ∀ i, (C i).X → ℚ} → (∀ i, BasedComplex.IsCycle (C i) 1 (z i)) →
    (∀ i τ, ∑ σ, (C i).aug σ * (P i).hom.f σ τ = z i τ) → ∀ τ,
    ∑ σ, (BasedComplex.prodComplex n C).aug σ * (BasedComplex.SymDuality.prod n hC P).hom.f σ τ = prodCycle n z τ
  | 0, _, _, _, _, _, _ => fun τ ↦ by
    change ∑ σ : Unit, (if (0 : ℕ) = 0 then (1 : ℚ) else 0) * (1 : Matrix Unit Unit ℚ) σ τ = 1
    cases τ
    simp
  | n + 1, _, _, P, _, hz, hP => fun τ ↦ by
    rw [BasedComplex.SymDuality.prod, BasedComplex.SymDuality.castDim_hom_f]
    exact BasedComplex.SymDuality.aug_tensor _ _ (hz 0) (BasedComplex.IsCycle.prod n fun i ↦ hz i.succ) (hP 0)
      (BasedComplex.SymDuality.aug_prod n (fun i ↦ hz i.succ) fun i ↦ hP i.succ) τ

theorem isCellLocal_one : BasedComplex.IsCellLocal (C := C) 1 := fun σ τ h ↦
  ⟨σ, fun _ _ hσ ↦ ⟨hσ, by rwa [← show σ = τ from by_contra fun h' ↦ h (one_apply_ne h')]⟩⟩

theorem isCellLocal_koszul_mul {u : Matrix (C.X × D.X) (C.X × D.X) ℚ}
    (hu : BasedComplex.IsCellLocal (C := C.tensor D) u) : BasedComplex.IsCellLocal (C := C.tensor D) (BasedComplex.koszul C D M * u) :=
  hu.diagonal_mul _

theorem SymDuality.isCellLocal_prod_hom : (n : ℕ) → {C : Fin n → Cubical.BasedComplex} →
    {hC : ∀ i, (C i).DimLE 1} → {P : ∀ i, BasedComplex.SymDuality (C i) 1 (hC i)} →
    (∀ i, BasedComplex.IsCellLocal (C := C i) (P i).hom.f) →
    BasedComplex.IsCellLocal (C := BasedComplex.prodComplex n C) (BasedComplex.SymDuality.prod n hC P).hom.f
  | 0, _, _, _, _ => isCellLocal_one
  | n + 1, _, _, _, h => by
    rw [BasedComplex.SymDuality.prod, BasedComplex.SymDuality.castDim_hom_f]
    exact BasedComplex.IsCellLocal.tensor_hom (h 0) (BasedComplex.SymDuality.isCellLocal_prod_hom n fun i ↦ h i.succ)

theorem SymDuality.isCellLocal_prod_inv : (n : ℕ) → {C : Fin n → Cubical.BasedComplex} →
    {hC : ∀ i, (C i).DimLE 1} → {P : ∀ i, BasedComplex.SymDuality (C i) 1 (hC i)} →
    (∀ i, BasedComplex.IsCellLocal (C := C i) (P i).inv.f) →
    BasedComplex.IsCellLocal (C := BasedComplex.prodComplex n C) (BasedComplex.SymDuality.prod n hC P).inv.f
  | 0, _, _, _, _ => isCellLocal_one
  | n + 1, _, _, _, h => by
    rw [BasedComplex.SymDuality.prod, BasedComplex.SymDuality.castDim_inv_f]
    exact isCellLocal_koszul_mul
      ((h 0).kronecker (BasedComplex.SymDuality.isCellLocal_prod_inv n fun i ↦ h i.succ))

section Circle

variable (m : ℕ) [NeZero m]

theorem circle.ne_add_one (hm : 2 ≤ m) (e : Fin m) : e ≠ e + 1 := fun h ↦ by
  have h₁ : (0 : Fin m) = 1 := by simpa using congrArg (· - e) h
  have := congrArg Fin.val h₁
  rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega)] at this
  omega

theorem circle.isCellLocal_inv (hm : 2 ≤ m) :
    BasedComplex.IsCellLocal (C := BasedComplex.circle m) (BasedComplex.circle.duality m).inv.f := by
  intro σ τ h
  rw [BasedComplex.circle.duality_inv_f] at h
  rcases σ with v | e <;> rcases τ with w | f <;> simp [BasedComplex.circle.bMat] at h
  · subst h
    refine ⟨.inr f, fun Q hQ hf ↦ ⟨hQ _ _ ?_ hf, hf⟩⟩
    simp [(BasedComplex.circle.ne_add_one m hm f).symm]
  · subst h
    refine ⟨.inr e, fun Q hQ he ↦ ⟨he, hQ _ _ ?_ he⟩⟩
    simp [BasedComplex.circle.ne_add_one m hm e]

theorem circle.duality_homInv_h :
    (BasedComplex.circle.duality m).homInv.h =
      BasedComplex.circle.bMat m * -((1 / 2 : ℚ) • (BasedComplex.oneDim.flip (BasedComplex.circle.isCycle_z m)).h) := by
  simp [BasedComplex.circle.duality, BasedComplex.SymDuality.ofFlip, BasedComplex.HtpyEquiv.ofHtpy, BasedComplex.Htpy.toSym, BasedComplex.circle.capEquiv,
    BasedComplex.HtpyEquiv.ofIso, BasedComplex.Hom.ofInverse]
  exact BasedComplex.Htpy.ofEq_h _

theorem circle.duality_invHom_h :
    (BasedComplex.circle.duality m).invHom.h =
      -((1 / 2 : ℚ) • (BasedComplex.oneDim.flip (BasedComplex.circle.isCycle_z m)).h) * BasedComplex.circle.bMat m := by
  simp [BasedComplex.circle.duality, BasedComplex.SymDuality.ofFlip, BasedComplex.HtpyEquiv.ofHtpy, BasedComplex.Htpy.toSym, BasedComplex.circle.capEquiv,
    BasedComplex.HtpyEquiv.ofIso, BasedComplex.Hom.ofInverse]
  exact BasedComplex.Htpy.ofEq_h _

end Circle

section Torus

variable (m n : ℕ) [NeZero m]

theorem torus.dimLE : (BasedComplex.torus m n).DimLE n := BasedComplex.DimLE.prod n fun _ ↦ dimLE_oneDim

protected def torus.duality : BasedComplex.SymDuality (BasedComplex.torus m n) n (BasedComplex.torus.dimLE m n) :=
  BasedComplex.SymDuality.prod n _ fun _ ↦ BasedComplex.circle.duality m

theorem torus.duality_succ_hom_f : (BasedComplex.torus.duality m (n + 1)).hom.f =
    ((BasedComplex.circle.duality m).hom.f ⊗ₖ (BasedComplex.torus.duality m n).hom.f) * BasedComplex.koszul (BasedComplex.circle m) (BasedComplex.torus m n) n := by
  rw [BasedComplex.torus.duality, BasedComplex.SymDuality.prod, BasedComplex.SymDuality.castDim_hom_f]; rfl

theorem torus.duality_succ_inv_f : (BasedComplex.torus.duality m (n + 1)).inv.f =
    BasedComplex.koszul (BasedComplex.circle m) (BasedComplex.torus m n) n * (BasedComplex.circle.bMat m ⊗ₖ (BasedComplex.torus.duality m n).inv.f) := by
  rw [BasedComplex.torus.duality, BasedComplex.SymDuality.prod, BasedComplex.SymDuality.castDim_inv_f]; rfl

theorem torus.duality_succ_homInv_h : (BasedComplex.torus.duality m (n + 1)).homInv.h =
    BasedComplex.koszul (BasedComplex.circle m) (BasedComplex.torus m n) n * (((BasedComplex.circle.duality m).homInv.h ⊗ₖ
      ((BasedComplex.torus.duality m n).inv.f * (BasedComplex.torus.duality m n).hom.f) +
        ((BasedComplex.circle m).dual 1 dimLE_oneDim).sgn ⊗ₖ (BasedComplex.torus.duality m n).homInv.h) *
          BasedComplex.koszul (BasedComplex.circle m) (BasedComplex.torus m n) n) := by
  rw [BasedComplex.torus.duality, BasedComplex.SymDuality.prod, BasedComplex.SymDuality.castDim_toHtpyEquiv,
    BasedComplex.HtpyEquiv.castDim_homInv_h, BasedComplex.SymDuality.tensor_toHtpyEquiv, BasedComplex.HtpyEquiv.dualTensor_homInv_h]
  rfl

theorem torus.duality_succ_invHom_h : (BasedComplex.torus.duality m (n + 1)).invHom.h =
    (BasedComplex.circle.duality m).invHom.h ⊗ₖ ((BasedComplex.torus.duality m n).hom.f * (BasedComplex.torus.duality m n).inv.f) +
      (BasedComplex.circle m).sgn ⊗ₖ (BasedComplex.torus.duality m n).invHom.h := by
  rw [BasedComplex.torus.duality, BasedComplex.SymDuality.prod, BasedComplex.SymDuality.castDim_toHtpyEquiv,
    BasedComplex.HtpyEquiv.castDim_invHom_h, BasedComplex.SymDuality.tensor_toHtpyEquiv, BasedComplex.HtpyEquiv.dualTensor_invHom_h]
  rfl

theorem torus.isCellLocal_duality (hm : 2 ≤ m) :
    BasedComplex.IsCellLocal (C := BasedComplex.torus m n) (BasedComplex.torus.duality m n).hom.f :=
  BasedComplex.SymDuality.isCellLocal_prod_hom n fun _ ↦ BasedComplex.circle.isCellLocal_duality m hm

theorem torus.isCellLocal_inv (hm : 2 ≤ m) :
    BasedComplex.IsCellLocal (C := BasedComplex.torus m n) (BasedComplex.torus.duality m n).inv.f :=
  BasedComplex.SymDuality.isCellLocal_prod_inv n fun _ ↦ BasedComplex.circle.isCellLocal_inv m hm

protected def torus.z : (BasedComplex.torus m n).X → ℚ := prodCycle n fun _ ↦ BasedComplex.circle.z m

theorem torus.isCycle_z : BasedComplex.IsCycle (BasedComplex.torus m n) n (BasedComplex.torus.z m n) :=
  BasedComplex.IsCycle.prod n fun _ ↦ BasedComplex.circle.isCycle_z m

theorem torus.aug_duality (τ : (BasedComplex.torus m n).X) :
    ∑ σ, (BasedComplex.torus m n).aug σ * (BasedComplex.torus.duality m n).hom.f σ τ = BasedComplex.torus.z m n τ :=
  BasedComplex.SymDuality.aug_prod n (fun _ ↦ BasedComplex.circle.isCycle_z m) (fun _ ↦ BasedComplex.circle.aug_duality m) τ

end Torus

section Cube

variable (m n : ℕ)

protected abbrev cubeRel : Cubical.BasedComplex := BasedComplex.prodComplex n fun _ ↦ BasedComplex.interval.rel m

theorem cube.dimLE (m : ℕ) : (BasedComplex.cube m n).DimLE n := BasedComplex.DimLE.prod n fun _ ↦ dimLE_oneDim

theorem cubeRel.dimLE : (BasedComplex.cubeRel m n).DimLE n := BasedComplex.DimLE.prod n fun _ ↦ BasedComplex.interval.dimLE_rel m

protected def cube.proj : BasedComplex.Hom (BasedComplex.cube (m + 1) n) (BasedComplex.cubeRel m n) :=
  BasedComplex.Hom.prod n fun _ ↦ BasedComplex.projHom (BasedComplex.interval.isSub_isEnd m)

protected def cube.relDuality : BasedComplex.HtpyEquiv ((BasedComplex.cubeRel m n).dual n (BasedComplex.cubeRel.dimLE m n)) (BasedComplex.cube (m + 1) n) :=
  BasedComplex.HtpyEquiv.dualProd n _ fun _ ↦ BasedComplex.interval.relDuality m

private def cube.absDuality : BasedComplex.HtpyEquiv ((BasedComplex.cube (m + 1) n).dual n (BasedComplex.cube.dimLE n (m + 1))) (BasedComplex.cubeRel m n) :=
  BasedComplex.HtpyEquiv.dualProd n _ fun _ ↦ BasedComplex.interval.absDuality m

end Cube

section TorusCP

variable (m n : ℕ) [NeZero m]

protected abbrev torusCP : Cubical.BasedComplex := (BasedComplex.torus m n).tensor BasedComplex.CPcell

theorem torusCP.dimLE : (BasedComplex.torusCP m n).DimLE (n + 4) := (BasedComplex.torus.dimLE m n).tensor BasedComplex.CPcell.dimLE

protected def torusCP.duality : BasedComplex.SymDuality (BasedComplex.torusCP m n) (n + 4) (BasedComplex.torusCP.dimLE m n) :=
  (BasedComplex.torus.duality m n).tensor BasedComplex.CPcell.duality

protected def torusCP.z : (BasedComplex.torusCP m n).X → ℚ := fun p ↦ BasedComplex.torus.z m n p.1 * BasedComplex.CPcell.z p.2

theorem torusCP.isCycle_z : BasedComplex.IsCycle (BasedComplex.torusCP m n) (n + 4) (BasedComplex.torusCP.z m n) :=
  (BasedComplex.torus.isCycle_z m n).tensor BasedComplex.CPcell.isCycle_z

theorem torusCP.aug_duality (τ : (BasedComplex.torusCP m n).X) :
    ∑ σ, (BasedComplex.torusCP m n).aug σ * (BasedComplex.torusCP.duality m n).hom.f σ τ = BasedComplex.torusCP.z m n τ :=
  BasedComplex.SymDuality.aug_tensor _ _ (BasedComplex.torus.isCycle_z m n) BasedComplex.CPcell.isCycle_z (BasedComplex.torus.aug_duality m n)
    BasedComplex.CPcell.aug_φ τ

theorem isSub_fst {A : C.X → Prop} (hA : C.IsSub A) : (C.tensor D).IsSub fun p ↦ A p.1 := by
  rintro ⟨σ, σ'⟩ ⟨τ, τ'⟩ h hτ
  rcases tensor_d_ne_zero h with ⟨h₁, -⟩ | ⟨rfl, -⟩
  · exact hA _ _ h₁ hτ
  · exact hτ

theorem torusCP.local (hm : 2 ≤ m) {A B : (BasedComplex.torus m n).X → Prop} (hA : (BasedComplex.torus m n).IsSub A)
    (hB : (BasedComplex.torus m n).IsSub B) (hcov : ∀ σ, A σ ∨ B σ) (σ τ : (BasedComplex.torusCP m n).X)
    (h : (BasedComplex.torusCP.duality m n).hom.f σ τ ≠ 0) (hτ : ¬B τ.1) : A σ.1 := by
  rw [BasedComplex.torusCP.duality, BasedComplex.SymDuality.tensor_hom_f, mul_apply, Finset.sum_eq_single τ
    (fun κ _ hκ ↦ by simp [BasedComplex.koszul, diagonal_apply_ne _ hκ]) (by simp), kronecker_apply] at h
  exact (BasedComplex.torus.isCellLocal_duality m n hm).local hA hB hcov _ _
    (left_ne_zero_of_mul (left_ne_zero_of_mul h)) hτ

variable {V : Type*} [CategoryTheory.Category V] [CategoryTheory.Preadditive V]
  {J : HSFormal.Compression.StrictInvolution V}

protected def torusCP.symPoincare (R : Cubical.MatRealization J) : HSFormal.LTheory.SymPoincare J (n + 4) :=
  R.symPoincare (BasedComplex.torusCP.duality m n)

end TorusCP

end BasedComplex

end HSFormal.Cubical

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.MiddleForm
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression
open LinearMap (BilinForm)
open scoped Matrix

noncomputable section

section RatSign

variable {G V₁ V₂ : Type*} [Group G] [AddCommGroup V₁] [Module ℚ V₁] [FiniteDimensional ℚ V₁]
  [AddCommGroup V₂] [Module ℚ V₂] [FiniteDimensional ℚ V₂] {ρ₁ : Representation ℚ G V₁}
  {ρ₂ : Representation ℚ G V₂} {b₁ : BilinForm ℚ V₁} {b₂ : BilinForm ℚ V₂}

theorem ratEquivariantSignature_congr [Finite G] (hb₁ : HSFormal.IsInvariantForm ρ₁ b₁) (e : V₁ ≃ₗ[ℚ] V₂)
    (he : ∀ g v, e (ρ₁ g v) = ρ₂ g (e v)) (hbe : ∀ v w, b₂ (e v) (e w) = b₁ v w) :
    HSFormal.ratEquivariantSignature ρ₂ b₂ = HSFormal.ratEquivariantSignature ρ₁ b₁ := by
  refine equivariantSignature_congr hb₁.baseChange (e.baseChange ℚ ℝ V₁ V₂) (fun g x ↦ ?_)
    fun x y ↦ ?_
  · induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, hx, hx']
    | tmul a v => simp [LinearEquiv.baseChange_tmul, he]
  · have h : (BilinForm.baseChange ℝ b₂).compl₁₂ (e.baseChange ℚ ℝ V₁ V₂).toLinearMap
        (e.baseChange ℚ ℝ V₁ V₂).toLinearMap = BilinForm.baseChange ℝ b₁ :=
      bilin_baseChange_ext fun v w ↦ by simp [hbe]
    exact LinearMap.congr_fun₂ h x y

omit [FiniteDimensional ℚ V₁] [FiniteDimensional ℚ V₂] in

lemma injective_of_isometry {f : V₁ →ₗ[ℚ] V₂} (hb₁ : LinearMap.SeparatingLeft b₁)
    (hf : ∀ x y, b₂ (f x) (f y) = b₁ x y) : Function.Injective f :=
  (injective_iff_map_eq_zero f).mpr fun x hx ↦ hb₁ x fun y ↦ by rw [← hf, hx, map_zero,
    LinearMap.zero_apply]

theorem ratEquivariantSignature_eq_of_isometries [Finite G] (hb₁ : HSFormal.IsInvariantForm ρ₁ b₁)
    (hb₂ : HSFormal.IsInvariantForm ρ₂ b₂) (f : V₁ →ₗ[ℚ] V₂) (g : V₂ →ₗ[ℚ] V₁)
    (hf : ∀ x y, b₂ (f x) (f y) = b₁ x y) (hg : ∀ x y, b₁ (g x) (g y) = b₂ x y)
    (hfρ : ∀ σ v, f (ρ₁ σ v) = ρ₂ σ (f v)) :
    HSFormal.ratEquivariantSignature ρ₂ b₂ = HSFormal.ratEquivariantSignature ρ₁ b₁ := by
  have hfi := injective_of_isometry hb₁.nondegenerate.1 hf
  have hd := le_antisymm (LinearMap.finrank_le_finrank_of_injective hfi)
    (LinearMap.finrank_le_finrank_of_injective (injective_of_isometry hb₂.nondegenerate.1 hg))
  exact ratEquivariantSignature_congr hb₁ (.ofBijective f
    ⟨hfi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hfi⟩) hfρ hf

end RatSign

private def liftQ₂ {V : Type*} [AddCommGroup V] [Module ℚ V] (B : BilinForm ℚ V) (W : Submodule ℚ V)
    (h₁ : ∀ x ∈ W, ∀ y, B x y = 0) (h₂ : ∀ x, ∀ y ∈ W, B x y = 0) : BilinForm ℚ (V ⧸ W) :=
  W.liftQ (W.liftQ B.flip fun y hy ↦ LinearMap.ext fun x ↦ h₂ x y hy).flip fun x hx ↦
    Submodule.linearMap_qext _ (LinearMap.ext fun y ↦ h₁ x hx y)

@[simp]
lemma liftQ₂_mk {V : Type*} [AddCommGroup V] [Module ℚ V] (B : BilinForm ℚ V) (W : Submodule ℚ V)
    (h₁ h₂) (x y : V) :
    liftQ₂ B W h₁ h₂ (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = B x y := rfl

lemma exists_transpose_mulVec_eq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (M : Matrix κ ι ℚ) {v : ι → ℚ} (h : ∀ u, M *ᵥ u = 0 → v ⬝ᵥ u = 0) :
    ∃ w, Mᵀ *ᵥ w = v := by
  have hv : dotProductEquiv ℚ ι v ∈ (LinearMap.ker M.mulVecLin).dualAnnihilator :=
    (Submodule.mem_dualAnnihilator _).mpr fun u hu ↦ h u hu
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hv
  obtain ⟨χ, hχ⟩ := hv
  obtain ⟨w, rfl⟩ := (dotProductEquiv ℚ κ).surjective χ
  refine ⟨w, (dotProductEquiv ℚ ι).injective (LinearMap.ext fun u ↦ ?_)⟩
  rw [← hχ]
  simp [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

lemma units_smul_mem {V : Type*} [AddCommGroup V] [Module ℚ V] {W : Submodule ℚ V} (u : ℤˣ)
    {x : V} (hx : x ∈ W) : u • x ∈ W := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [hx]

protected structure PermRep (G S : Type) where
  
  rank : ℕ

lemma PermRep.ext : ∀ {G S : Type} {x y : HSFormal.LTheory.PermRep G S}, x.rank = y.rank → x = y := by
  intros; rename_i _x _y _h; cases _x; cases _y; simp_all
lemma PermRep.ext_iff : ∀ {G S : Type} {x y : HSFormal.LTheory.PermRep G S}, x = y ↔ x.rank = y.rank :=
  ⟨fun h => h ▸ rfl, HSFormal.LTheory.PermRep.ext⟩
namespace PermRep

variable {G S : Type} [Group G] [MulAction G S]

protected abbrev Idx (X : LTheory.PermRep G S) : Type := Fin X.rank × S

protected abbrev Sp (X : LTheory.PermRep G S) : Type := X.Idx → ℚ

protected def act (X : LTheory.PermRep G S) : Representation ℚ G X.Sp where
  toFun g := LinearMap.funLeft ℚ ℚ fun x : X.Idx ↦ (x.1, g⁻¹ • x.2)
  map_one' := LinearMap.ext fun _ ↦ funext fun _ ↦ by simp
  map_mul' g h := LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [mul_smul]

@[simp]
lemma act_apply (X : LTheory.PermRep G S) (g : G) (v : X.Sp) (x : X.Idx) :
    X.act g v x = v (x.1, g⁻¹ • x.2) := rfl

variable [Fintype S]

lemma dotProduct_act (X : LTheory.PermRep G S) (g : G) (v w : X.Sp) :
    X.act g v ⬝ᵥ X.act g w = v ⬝ᵥ w :=
  Fintype.sum_equiv ((Equiv.refl _).prodCongr (MulAction.toPerm g⁻¹)) _ _ fun _ ↦ rfl

protected def homSubmodule (X Y : LTheory.PermRep G S) : Submodule ℚ (Matrix Y.Idx X.Idx ℚ) where
  carrier := {M | ∀ (g : G) i s j t, M (i, g • s) (j, g • t) = M (i, s) (j, t)}
  add_mem' ha hb g i s j t := by simp [ha g i s j t, hb g i s j t]
  zero_mem' := by simp
  smul_mem' c M h g i s j t := by simp [h g i s j t]

lemma mul_mem_homSubmodule {X Y Z : LTheory.PermRep G S} {A : Matrix Z.Idx Y.Idx ℚ}
    {B : Matrix Y.Idx X.Idx ℚ} (hA : A ∈ PermRep.homSubmodule Y Z) (hB : B ∈ PermRep.homSubmodule X Y) :
    A * B ∈ PermRep.homSubmodule X Z := fun g i s k u ↦
  (Fintype.sum_equiv ((Equiv.refl _).prodCongr (MulAction.toPerm g)) _ _ fun ⟨j, t⟩ ↦ by
    simp [hA g i s j t, hB g j t k u]).symm

variable [DecidableEq S]

protected instance : Category (LTheory.PermRep G S) where
  Hom X Y := PermRep.homSubmodule X Y
  id X := ⟨1, fun g i s j t ↦ by simp [Matrix.one_apply, Prod.ext_iff]⟩
  comp f g := ⟨g.1 * f.1, mul_mem_homSubmodule g.2 f.2⟩
  id_comp f := Subtype.ext (Matrix.mul_one _)
  comp_id f := Subtype.ext (Matrix.one_mul _)
  assoc f g h := Subtype.ext (Matrix.mul_assoc _ _ _).symm

variable {X Y Z : LTheory.PermRep G S}

lemma hom_ext {f g : X ⟶ Y} (h : f.1 = g.1) : f = g := Subtype.ext h

@[simp] lemma comp_val (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).1 = g.1 * f.1 := rfl

@[simp] lemma id_val (X : LTheory.PermRep G S) : (𝟙 X : X ⟶ X).1 = 1 := rfl

protected instance : Preadditive (LTheory.PermRep G S) where
  homGroup X Y := inferInstanceAs (AddCommGroup (PermRep.homSubmodule X Y))
  add_comp _ _ _ _ _ _ := Subtype.ext (Matrix.mul_add _ _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (Matrix.add_mul _ _ _)

protected instance : Linear ℚ (LTheory.PermRep G S) where
  homModule X Y := inferInstanceAs (Module ℚ (PermRep.homSubmodule X Y))
  smul_comp _ _ _ _ _ _ := Subtype.ext (Matrix.mul_smul _ _ _)
  comp_smul _ _ _ _ _ _ := Subtype.ext (Matrix.smul_mul _ _ _)

variable (G S) in

protected def inv : Compression.StrictInvolution (LTheory.PermRep G S) where
  star f := ⟨f.1ᵀ, fun g i s j t ↦ f.2 g j t i s⟩
  star_comp _ _ := Subtype.ext (Matrix.transpose_mul _ _)
  star_id _ := Subtype.ext Matrix.transpose_one
  star_add _ _ := Subtype.ext (Matrix.transpose_add _ _)
  star_star _ := Subtype.ext (Matrix.transpose_transpose _)

@[simp] lemma star_val (f : X ⟶ Y) : ((LTheory.PermRep.inv G S).star f).1 = f.1ᵀ := rfl

private def groupMatrix [Fintype G] [DecidableEq G] {X : LTheory.PermRep G G} (f : X ⟶ X) :
    Matrix (Fin X.rank) (Fin X.rank) (MonoidAlgebra ℚ G) :=
  Matrix.of fun i j ↦ MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun g ↦ f.1 (i, 1) (j, g))

lemma val_eq_regMatrix [Fintype G] [DecidableEq G] {X : LTheory.PermRep G G} (f : X ⟶ X) :
    f.1 = (HSFormal.regMatrix (groupMatrix f)).submatrix Prod.swap Prod.swap ∧
      ((PermRep.inv G G).star f).1 = (HSFormal.regMatrix (HSFormal.groupAdjoint (groupMatrix f))).submatrix Prod.swap
        Prod.swap := by
  have h : f.1 = (HSFormal.regMatrix (groupMatrix f)).submatrix Prod.swap Prod.swap := by
    ext ⟨i, s⟩ ⟨j, t⟩
    simpa [HSFormal.regMatrix, groupMatrix] using (f.2 s⁻¹ i s j t).symm
  refine ⟨h, ?_⟩
  rw [star_val, h, Matrix.transpose_submatrix, regMatrix_transpose]

protected def toLin (f : X ⟶ Y) : X.Sp →ₗ[ℚ] Y.Sp := Matrix.mulVecLin f.1

lemma toLin_apply (f : X ⟶ Y) (v : X.Sp) : PermRep.toLin f v = f.1 *ᵥ v := rfl

@[simp]
lemma toLin_comp (f : X ⟶ Y) (g : Y ⟶ Z) (v : X.Sp) : PermRep.toLin (f ≫ g) v = PermRep.toLin g (PermRep.toLin f v) :=
  (Matrix.mulVec_mulVec _ _ _).symm

@[simp] lemma toLin_id (v : X.Sp) : PermRep.toLin (𝟙 X) v = v := Matrix.one_mulVec v

@[simp]
lemma toLin_add (f g : X ⟶ Y) (v : X.Sp) : PermRep.toLin (f + g) v = PermRep.toLin f v + PermRep.toLin g v :=
  Matrix.add_mulVec _ _ _

@[simp] lemma toLin_zero (v : X.Sp) : PermRep.toLin (0 : X ⟶ Y) v = 0 := Matrix.zero_mulVec v

@[simp]
lemma toLin_neg (f : X ⟶ Y) (v : X.Sp) : PermRep.toLin (-f) v = -PermRep.toLin f v := Matrix.neg_mulVec _ _

@[simp]
lemma toLin_units_smul (u : ℤˣ) (f : X ⟶ Y) (v : X.Sp) : PermRep.toLin (u • f) v = u • PermRep.toLin f v := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

lemma toLin_eqToHom_trans {X' : LTheory.PermRep G S} (h : X = Y) (h' : Y = X') (v : X.Sp) :
    PermRep.toLin (eqToHom h') (PermRep.toLin (eqToHom h) v) = PermRep.toLin (eqToHom (h.trans h')) v := by
  rw [← toLin_comp, eqToHom_trans]

lemma toLin_comp_eq {Y' : LTheory.PermRep G S} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z}
    (h : f ≫ g = f' ≫ g') (v : X.Sp) : PermRep.toLin g (PermRep.toLin f v) = PermRep.toLin g' (PermRep.toLin f' v) := by
  rw [← toLin_comp, h, toLin_comp]

lemma toLin_star_dotProduct (f : X ⟶ Y) (x : Y.Sp) (y : X.Sp) :
    PermRep.toLin ((LTheory.PermRep.inv G S).star f) x ⬝ᵥ y = x ⬝ᵥ PermRep.toLin f y := by
  simp [toLin_apply, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

lemma dotProduct_toLin_star (f : X ⟶ Y) (x : X.Sp) (y : Y.Sp) :
    x ⬝ᵥ PermRep.toLin ((LTheory.PermRep.inv G S).star f) y = PermRep.toLin f x ⬝ᵥ y := by
  rw [dotProduct_comm, toLin_star_dotProduct, dotProduct_comm]

lemma toLin_act (f : X ⟶ Y) (g : G) (v : X.Sp) : PermRep.toLin f (X.act g v) = Y.act g (PermRep.toLin f v) := by
  funext ⟨i, s⟩
  simp only [toLin_apply, act_apply, Matrix.mulVec, dotProduct]
  exact Fintype.sum_equiv ((Equiv.refl _).prodCongr (MulAction.toPerm g⁻¹)) _ _ fun ⟨j, t⟩ ↦ by
    simp [f.2 g⁻¹ i s j t]

section KarHomology

variable (E : ChainComplex (LTheory.PermRep G S) ℤ) (e : E ⟶ E) (r : ℤ)

protected def cycles : Submodule ℚ (E.X r).Sp :=
  LinearMap.ker (PermRep.toLin (E.d r (r - 1)))

protected def karBoundaries : Submodule ℚ (E.X r).Sp :=
  LinearMap.range (PermRep.toLin (E.d (r + 1) r)) ⊔ LinearMap.ker (PermRep.toLin (e.f r))

protected abbrev karHomology : Type :=
  PermRep.cycles E r ⧸ (PermRep.karBoundaries E e r).comap (PermRep.cycles E r).subtype

lemma act_mem_cycles (g : G) {x : (E.X r).Sp} (hx : x ∈ PermRep.cycles E r) :
    (E.X r).act g x ∈ PermRep.cycles E r := by
  rw [PermRep.cycles, LinearMap.mem_ker] at hx ⊢
  rw [toLin_act, hx, map_zero]

lemma act_mem_karBoundaries (g : G) {x : (E.X r).Sp} (hx : x ∈ PermRep.karBoundaries E e r) :
    (E.X r).act g x ∈ PermRep.karBoundaries E e r := by
  obtain ⟨_, ⟨w, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add, ← toLin_act]
  refine Submodule.add_mem_sup ⟨_, rfl⟩ ?_
  rw [LinearMap.mem_ker] at hz ⊢
  rw [toLin_act, hz, map_zero]

protected def karRep : Representation ℚ G (PermRep.karHomology E e r) :=
  ((E.X r).act.subrepresentation _ fun g _ ↦ act_mem_cycles E r g).quotient _
    fun g _ hx ↦ act_mem_karBoundaries E e r g hx

variable {E e} {E' : ChainComplex (LTheory.PermRep G S) ℤ} {e' : E' ⟶ E'}

lemma toLin_mem_cycles (h : E ⟶ E') {x : (E.X r).Sp} (hx : x ∈ PermRep.cycles E r) :
    PermRep.toLin (h.f r) x ∈ PermRep.cycles E' r := by
  rw [PermRep.cycles, LinearMap.mem_ker] at hx ⊢
  rw [← toLin_comp, h.comm, toLin_comp, hx, map_zero]

lemma toLin_mem_karBoundaries (h : E ⟶ E') (hh : e ≫ h = h ≫ e') {x : (E.X r).Sp}
    (hx : x ∈ PermRep.karBoundaries E e r) : PermRep.toLin (h.f r) x ∈ PermRep.karBoundaries E' e' r := by
  obtain ⟨_, ⟨w, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add, ← toLin_comp, ← h.comm, toLin_comp]
  refine Submodule.add_mem_sup ⟨_, rfl⟩ ?_
  rw [LinearMap.mem_ker] at hz ⊢
  rw [← toLin_comp, ← comp_f, ← hh, comp_f, toLin_comp, hz, map_zero]

protected def karMap (h : E ⟶ E') (hh : e ≫ h = h ≫ e') : PermRep.karHomology E e r →ₗ[ℚ] PermRep.karHomology E' e' r :=
  Submodule.mapQ _ _ ((PermRep.toLin (h.f r)).restrict fun _ ↦ toLin_mem_cycles r h)
    fun _ hx ↦ toLin_mem_karBoundaries r h hh hx

@[simp]
lemma karMap_mk (h : E ⟶ E') (hh : e ≫ h = h ≫ e') (x : PermRep.cycles E r) :
    PermRep.karMap r h hh (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨PermRep.toLin (h.f r) x, toLin_mem_cycles r h x.2⟩ := rfl

lemma karMap_karRep (h : E ⟶ E') (hh : e ≫ h = h ≫ e') (g : G) (x : PermRep.karHomology E e r) :
    PermRep.karMap r h hh (PermRep.karRep E e r g x) = PermRep.karRep E' e' r g (PermRep.karMap r h hh x) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact congrArg Submodule.Quotient.mk (Subtype.ext (toLin_act (h.f r) g x.1))

end KarHomology

section Pairing

variable {N : ℤ} {C C' : ChainComplex (LTheory.PermRep G S) ℤ} (m : ℤ) (hm : m = N - m)

lemma star_d (r r' : ℤ) :
    (LTheory.PermRep.inv G S).star (C.d (N - r') (N - r)) = r.negOnePow • (Compression.dualComplex (LTheory.PermRep.inv G S) N C).d r r' := by
  rw [dualComplex_d, smul_smul, Int.units_mul_self, one_smul]

lemma dotProduct_d_eq_zero {x : (C.X (N - m)).Sp} (hx : x ∈ PermRep.cycles (Compression.dualComplex (LTheory.PermRep.inv G S) N C) m)
    (z : (C.X (N - (m - 1))).Sp) : x ⬝ᵥ PermRep.toLin (C.d (N - (m - 1)) (N - m)) z = 0 := by
  have h : PermRep.toLin ((LTheory.PermRep.inv G S).star (C.d (N - (m - 1)) (N - m))) x = 0 := by
    have h := LinearMap.mem_ker.mp hx
    rw [dualComplex_d] at h
    erw [toLin_units_smul, smul_eq_zero_iff_eq] at h
    exact h
  rw [← toLin_star_dotProduct, h, zero_dotProduct]

protected def pairing (φ : Compression.dualComplex (LTheory.PermRep.inv G S) N C ⟶ C) : BilinForm ℚ (C.X (N - m)).Sp :=
  LinearMap.mk₂ ℚ
    (fun x y ↦ x ⬝ᵥ
      PermRep.toLin (φ.f (N - m)) (PermRep.toLin (eqToHom (congrArg (Compression.dualComplex (LTheory.PermRep.inv G S) N C).X hm)) y))
    (fun _ _ _ ↦ add_dotProduct _ _ _) (fun _ _ _ ↦ smul_dotProduct _ _ _)
    (fun _ _ _ ↦ by simp [dotProduct_add]) (fun _ _ _ ↦ by simp [dotProduct_smul])

lemma pairing_apply (φ : Compression.dualComplex (LTheory.PermRep.inv G S) N C ⟶ C) (x y : (C.X (N - m)).Sp) :
    PermRep.pairing m hm φ x y =
      x ⬝ᵥ PermRep.toLin (φ.f (N - m)) (PermRep.toLin (eqToHom (congrArg (Compression.dualComplex (LTheory.PermRep.inv G S) N C).X hm)) y) :=
  rfl

lemma pairing_add (φ φ' : Compression.dualComplex (LTheory.PermRep.inv G S) N C ⟶ C) :
    PermRep.pairing m hm (φ + φ') = PermRep.pairing m hm φ + PermRep.pairing m hm φ' :=
  LinearMap.ext₂ fun x y ↦ by
    rw [LinearMap.add_apply, LinearMap.add_apply, pairing_apply, pairing_apply, pairing_apply,
      add_f_apply, toLin_add, dotProduct_add]

lemma pairing_neg (φ : Compression.dualComplex (LTheory.PermRep.inv G S) N C ⟶ C) : PermRep.pairing m hm (-φ) = -PermRep.pairing m hm φ :=
  LinearMap.ext₂ fun x y ↦ by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, pairing_apply, pairing_apply, neg_f_apply,
      toLin_neg, dotProduct_neg]

lemma pairing_act (φ : Compression.dualComplex (LTheory.PermRep.inv G S) N C ⟶ C) (g : G) (x y : (C.X (N - m)).Sp) :
    PermRep.pairing m hm φ ((C.X (N - m)).act g x) ((C.X (N - m)).act g y) = PermRep.pairing m hm φ x y := by
  rw [pairing_apply, pairing_apply]
  erw [toLin_act, toLin_act]
  exact dotProduct_act _ g _ _

lemma pairing_d (φ : Compression.dualComplex (LTheory.PermRep.inv G S) N C ⟶ C) {x}
    (hx : x ∈ PermRep.cycles (Compression.dualComplex (LTheory.PermRep.inv G S) N C) m) (z) :
    PermRep.pairing m hm φ x (PermRep.toLin ((Compression.dualComplex (LTheory.PermRep.inv G S) N C).d (m + 1) m) z) = 0 := by
  rw [pairing_apply, toLin_comp_eq (eqToHom_naturality₂ (Compression.dualComplex (LTheory.PermRep.inv G S) N C).d
    (show m + 1 = N - (m - 1) by omega) hm), toLin_comp_eq (φ.comm _ _).symm]
  exact dotProduct_d_eq_zero m hx _

lemma pairing_kar {p : C ⟶ C} (φ : Compression.dualComplex (LTheory.PermRep.inv G S) N C ⟶ C)
    (hφ : Compression.dualHom (LTheory.PermRep.inv G S) N p ≫ φ = φ) (x) {y}
    (hy : y ∈ LinearMap.ker (PermRep.toLin ((Compression.dualHom (LTheory.PermRep.inv G S) N p).f m))) : PermRep.pairing m hm φ x y = 0 := by
  have h : ∀ w, PermRep.toLin (φ.f (N - m)) w =
      PermRep.toLin (φ.f (N - m)) (PermRep.toLin ((Compression.dualHom (LTheory.PermRep.inv G S) N p).f (N - m)) w) := fun w ↦ by
    rw [← toLin_comp, ← comp_f, hφ]
  rw [pairing_apply, h, ← toLin_comp_eq (f_comp_eqToHom (Compression.dualHom (LTheory.PermRep.inv G S) N p) hm),
    LinearMap.mem_ker.mp hy, map_zero, map_zero, dotProduct_zero]

lemma pairing_swap (φ : Compression.dualComplex (LTheory.PermRep.inv G S) N C ⟶ C) (hφ : LTheory.IsStrictSymm (LTheory.PermRep.inv G S) N φ)
    (x y : (C.X (N - m)).Sp) :
    PermRep.pairing m hm φ x y = (m * (N - m)).negOnePow • PermRep.pairing m hm φ y x := by
  have hT : φ.f m = (m * (N - m)).negOnePow • ((LTheory.PermRep.inv G S).star (φ.f (N - m)) ≫
      eqToHom (congrArg C.X (sub_sub_cancel N m))) := by
    conv_lhs => rw [← hφ]
    exact transposeHom_f φ m
  rw [pairing_apply, ← toLin_comp_eq (f_comp_eqToHom φ hm), ← toLin_star_dotProduct,
    star_eqToHom, hT, toLin_units_smul, dotProduct_smul, toLin_comp, ← toLin_star_dotProduct]
  erw [star_eqToHom, toLin_eqToHom_trans, dotProduct_toLin_star, dotProduct_comm]
  rfl

lemma pairing_conj (f : C' ⟶ C) (φ : Compression.dualComplex (LTheory.PermRep.inv G S) N C' ⟶ C') (x y : (C.X (N - m)).Sp) :
    PermRep.pairing m hm (Compression.dualHom (LTheory.PermRep.inv G S) N f ≫ φ ≫ f) x y =
      PermRep.pairing m hm φ (PermRep.toLin ((Compression.dualHom (LTheory.PermRep.inv G S) N f).f m) x)
        (PermRep.toLin ((Compression.dualHom (LTheory.PermRep.inv G S) N f).f m) y) := by
  rw [pairing_apply, comp_f, comp_f, toLin_comp, toLin_comp,
    ← toLin_comp_eq (f_comp_eqToHom (Compression.dualHom (LTheory.PermRep.inv G S) N f) hm), ← toLin_star_dotProduct]
  rfl

lemma pairing_homotopy {φ φ' : Compression.dualComplex (LTheory.PermRep.inv G S) N C ⟶ C} (H : Homotopy φ φ') {x y}
    (hx : x ∈ PermRep.cycles (Compression.dualComplex (LTheory.PermRep.inv G S) N C) m)
    (hy : y ∈ PermRep.cycles (Compression.dualComplex (LTheory.PermRep.inv G S) N C) m) :
    PermRep.pairing m hm φ x y = PermRep.pairing m hm φ' x y := by
  have hc := H.comm (N - m)
  rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel (N - m) (N - (m + 1)) by simp; omega),
    prevD_eq _ (show (ComplexShape.down ℤ).Rel (N - (m - 1)) (N - m) by simp; omega)] at hc
  rw [pairing_apply, pairing_apply, hc, toLin_add, toLin_add, dotProduct_add, dotProduct_add,
    toLin_comp, toLin_comp, ← toLin_comp_eq (eqToHom_naturality₂ (Compression.dualComplex (LTheory.PermRep.inv G S) N C).d hm
      (show m - 1 = N - (m + 1) by omega)), LinearMap.mem_ker.mp hy, map_zero, map_zero,
    dotProduct_zero, zero_add, dotProduct_d_eq_zero m hx, zero_add]

end Pairing

end PermRep

open PermRep

namespace SymPoincare

variable {G S : Type} [Group G] [MulAction G S] [Fintype S] [DecidableEq S] {N : ℤ}
  (P Q : LTheory.SymPoincare (LTheory.PermRep.inv G S) N) (m : ℤ) (hm : m = N - m)

theorem mem_karBoundaries_of_pairing {x : ((Compression.dualComplex (LTheory.PermRep.inv G S) N P.C).X m).Sp}
    (hx : x ∈ LTheory.PermRep.cycles (Compression.dualComplex (LTheory.PermRep.inv G S) N P.C) m)
    (h : ∀ y ∈ LTheory.PermRep.cycles (Compression.dualComplex (LTheory.PermRep.inv G S) N P.C) m, PermRep.pairing m hm P.φ x y = 0) :
    x ∈ PermRep.karBoundaries (Compression.dualComplex (LTheory.PermRep.inv G S) N P.C) (Compression.dualHom (LTheory.PermRep.inv G S) N P.p) m := by
  obtain ⟨ψ, -, ⟨H⟩, -⟩ := P.poincare
  have hc := H.comm (N - m)
  rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel (N - m) (N - (m + 1)) by simp; omega),
    prevD_eq _ (show (ComplexShape.down ℤ).Rel (N - (m - 1)) (N - m) by simp; omega)] at hc
  have key : ∀ z, (P.C.d (N - m) (N - (m + 1))).1 *ᵥ z = 0 →
      PermRep.toLin ((Compression.dualHom (LTheory.PermRep.inv G S) N P.p).f m) x ⬝ᵥ z = 0 := by
    intro z hz
    replace hz : PermRep.toLin (P.C.d (N - m) (N - (m + 1))) z = 0 := hz
    have hy : PermRep.toLin (eqToHom (congrArg (Compression.dualComplex (LTheory.PermRep.inv G S) N P.C).X hm.symm))
        (PermRep.toLin (ψ.f (N - m)) z) ∈ LTheory.PermRep.cycles (Compression.dualComplex (LTheory.PermRep.inv G S) N P.C) m := by
      rw [LTheory.PermRep.cycles, LinearMap.mem_ker, toLin_comp_eq (eqToHom_naturality₂
        (Compression.dualComplex (LTheory.PermRep.inv G S) N P.C).d hm.symm (show N - (m + 1) = m - 1 by omega)).symm,
        toLin_comp_eq (ψ.comm _ _), hz, map_zero, map_zero]
    have := h _ hy
    rw [pairing_apply, toLin_eqToHom_trans, eqToHom_refl, toLin_id, ← toLin_comp, ← comp_f, hc,
      toLin_add, toLin_add, dotProduct_add, dotProduct_add, toLin_comp, hz, map_zero,
      dotProduct_zero, zero_add, toLin_comp, dotProduct_d_eq_zero m hx, zero_add] at this
    rw [dualHom_f]
    erw [toLin_star_dotProduct]
    exact this
  obtain ⟨w, hw⟩ := exists_transpose_mulVec_eq _ key
  have hq : PermRep.toLin ((Compression.dualHom (LTheory.PermRep.inv G S) N P.p).f m) x ∈
      LinearMap.range (PermRep.toLin ((Compression.dualComplex (LTheory.PermRep.inv G S) N P.C).d (m + 1) m)) := by
    rw [← hw, ← star_val, ← toLin_apply, star_d]
    erw [toLin_units_smul]
    exact units_smul_mem _ ⟨w, rfl⟩
  have hqq : PermRep.toLin ((Compression.dualHom (LTheory.PermRep.inv G S) N P.p).f m) (PermRep.toLin ((Compression.dualHom (LTheory.PermRep.inv G S) N P.p).f m) x) =
      PermRep.toLin ((Compression.dualHom (LTheory.PermRep.inv G S) N P.p).f m) x := by
    rw [← toLin_comp, ← comp_f, ← dualHom_comp, P.p_idem]
  have := Submodule.add_mem_sup hq (show x - PermRep.toLin ((Compression.dualHom (LTheory.PermRep.inv G S) N P.p).f m) x ∈
    LinearMap.ker (PermRep.toLin ((Compression.dualHom (LTheory.PermRep.inv G S) N P.p).f m)) by
      rw [LinearMap.mem_ker, map_sub, hqq, sub_self])
  rwa [add_sub_cancel] at this

protected abbrev middle : Type :=
  PermRep.karHomology (Compression.dualComplex (LTheory.PermRep.inv G S) N P.C) (Compression.dualHom (LTheory.PermRep.inv G S) N P.p) m

protected abbrev middleRep : Representation ℚ G (P.middle m) :=
  PermRep.karRep _ _ m

lemma pairing_karBoundaries {x y : (P.C.X (N - m)).Sp}
    (hx : x ∈ LTheory.PermRep.cycles (Compression.dualComplex (LTheory.PermRep.inv G S) N P.C) m)
    (hy : y ∈ PermRep.karBoundaries (Compression.dualComplex (LTheory.PermRep.inv G S) N P.C) (Compression.dualHom (LTheory.PermRep.inv G S) N P.p) m) :
    PermRep.pairing m hm P.φ x y = 0 := by
  obtain ⟨_, ⟨w, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.mp hy
  rw [map_add, pairing_d m hm _ hx, pairing_kar m hm _ P.dualHom_p_comp_φ _ hz, add_zero]

protected def middleForm : BilinForm ℚ (P.middle m) :=
  liftQ₂ ((PermRep.pairing m hm P.φ).compl₁₂ (LTheory.PermRep.cycles (Compression.dualComplex (LTheory.PermRep.inv G S) N P.C) m).subtype
    (LTheory.PermRep.cycles (Compression.dualComplex (LTheory.PermRep.inv G S) N P.C) m).subtype) _
    (fun x hx y ↦ by
      change PermRep.pairing m hm P.φ x.1 y.1 = 0
      rw [pairing_swap m hm _ P.symm, show PermRep.pairing m hm P.φ y.1 x.1 = 0 from
        P.pairing_karBoundaries m hm y.2 hx, smul_zero])
    (fun x y hy ↦ P.pairing_karBoundaries m hm x.2 hy)

lemma middleForm_mk (x y : LTheory.PermRep.cycles (Compression.dualComplex (LTheory.PermRep.inv G S) N P.C) m) :
    P.middleForm m hm (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      PermRep.pairing m hm P.φ x.1 y.1 := rfl

theorem middleForm_swap (u v : P.middle m) :
    P.middleForm m hm u v = m.negOnePow • P.middleForm m hm v u := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  have hε : (m * (N - m)).negOnePow = m.negOnePow := by rw [← hm, Int.negOnePow_mul_self]
  rw [middleForm_mk, middleForm_mk, pairing_swap m hm _ P.symm, hε]

theorem middleForm_nondegenerate : (P.middleForm m hm).Nondegenerate := by
  have hl : LinearMap.SeparatingLeft (P.middleForm m hm) := fun u hu ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    exact (Submodule.Quotient.mk_eq_zero _).mpr (P.mem_karBoundaries_of_pairing m hm x.2
      fun y hy ↦ hu (Submodule.Quotient.mk ⟨y, hy⟩))
  refine ⟨hl, fun v hv ↦ hl v fun u ↦ ?_⟩
  rw [P.middleForm_swap m hm, hv, smul_zero]

theorem isInvariantForm_middleForm (he : Even m) :
    HSFormal.IsInvariantForm (P.middleRep m) (P.middleForm m hm) where
  isSymm := ⟨fun u v ↦ by
    rw [P.middleForm_swap m hm, Int.negOnePow_even _ he, one_smul]⟩
  nondegenerate := P.middleForm_nondegenerate m hm
  map_map g u v := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    exact pairing_act m hm P.φ g x.1 y.1

protected def sign : G → ℂ :=
  HSFormal.ratEquivariantSignature (P.middleRep m) (P.middleForm m hm)

lemma neg_middleForm : P.neg.middleForm m hm = -P.middleForm m hm :=
  LinearMap.ext₂ fun u v ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    exact LinearMap.congr_fun₂ (pairing_neg m hm P.φ) x.1 y.1

variable {P Q} in

private def HomotopyIsometry.middleMap (e : SymPoincare.HomotopyIsometry P Q) : Q.middle m →ₗ[ℚ] P.middle m :=
  PermRep.karMap m (Compression.dualHom (LTheory.PermRep.inv G S) N e.f) (by
    rw [← dualHom_comp, ← dualHom_comp, e.f_comp_p, e.p_comp_f])

variable {P Q} in

lemma HomotopyIsometry.middleForm_middleMap (e : SymPoincare.HomotopyIsometry P Q) (u v : Q.middle m) :
    P.middleForm m hm (e.middleMap m u) (e.middleMap m v) = Q.middleForm m hm u v := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  exact (pairing_conj m hm e.f P.φ x.1 y.1).symm.trans (pairing_homotopy m hm e.conj x.2 y.2)

variable (b : ∀ r, BinaryBicone (P.C.X r) (Q.C.X r))

lemma sumInl_comp_p : LTheory.sumInl b ≫ (P.sum Q b).p = P.p ≫ LTheory.sumInl b := by simp
lemma sumInr_comp_p : LTheory.sumInr b ≫ (P.sum Q b).p = Q.p ≫ LTheory.sumInr b := by simp
lemma p_comp_sumFst : (P.sum Q b).p ≫ LTheory.sumFst b = LTheory.sumFst b ≫ P.p := by simp
lemma p_comp_sumSnd : (P.sum Q b).p ≫ LTheory.sumSnd b = LTheory.sumSnd b ≫ Q.p := by simp

private def sumToProd : (P.sum Q b).middle m →ₗ[ℚ] P.middle m × Q.middle m :=
  (PermRep.karMap m (Compression.dualHom (LTheory.PermRep.inv G S) N (LTheory.sumInl b))
      (by rw [← dualHom_comp, ← dualHom_comp, sumInl_comp_p])).prod
    (PermRep.karMap m (Compression.dualHom (LTheory.PermRep.inv G S) N (LTheory.sumInr b))
      (by rw [← dualHom_comp, ← dualHom_comp, sumInr_comp_p]))

private def prodToSum : P.middle m × Q.middle m →ₗ[ℚ] (P.sum Q b).middle m :=
  (PermRep.karMap m (Compression.dualHom (LTheory.PermRep.inv G S) N (LTheory.sumFst b))
      (by rw [← dualHom_comp, ← dualHom_comp, p_comp_sumFst])).coprod
    (PermRep.karMap m (Compression.dualHom (LTheory.PermRep.inv G S) N (LTheory.sumSnd b))
      (by rw [← dualHom_comp, ← dualHom_comp, p_comp_sumSnd]))

lemma pairing_sum (x y : ((P.sum Q b).C.X (N - m)).Sp) :
    PermRep.pairing m hm (P.sum Q b).φ x y =
      PermRep.pairing m hm P.φ (PermRep.toLin ((Compression.dualHom (LTheory.PermRep.inv G S) N (LTheory.sumInl b)).f m) x)
          (PermRep.toLin ((Compression.dualHom (LTheory.PermRep.inv G S) N (LTheory.sumInl b)).f m) y) +
        PermRep.pairing m hm Q.φ (PermRep.toLin ((Compression.dualHom (LTheory.PermRep.inv G S) N (LTheory.sumInr b)).f m) x)
          (PermRep.toLin ((Compression.dualHom (LTheory.PermRep.inv G S) N (LTheory.sumInr b)).f m) y) := by
  rw [sum_φ, pairing_add, LinearMap.add_apply, LinearMap.add_apply, pairing_conj, pairing_conj]

lemma middleForm_sumToProd (u v : (P.sum Q b).middle m) :
    HSFormal.orthSum (P.middleForm m hm) (Q.middleForm m hm) (P.sumToProd Q m b u) (P.sumToProd Q m b v) =
      (P.sum Q b).middleForm m hm u v := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  exact (P.pairing_sum Q m hm b x.1 y.1).symm

lemma middleForm_prodToSum (u v : P.middle m × Q.middle m) :
    (P.sum Q b).middleForm m hm (P.prodToSum Q m b u) (P.prodToSum Q m b v) =
      HSFormal.orthSum (P.middleForm m hm) (Q.middleForm m hm) u v := by
  obtain ⟨u₁, u₂⟩ := u
  obtain ⟨v₁, v₂⟩ := v
  obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ u₁
  obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective _ u₂
  obtain ⟨y₁, rfl⟩ := Submodule.Quotient.mk_surjective _ v₁
  obtain ⟨y₂, rfl⟩ := Submodule.Quotient.mk_surjective _ v₂
  have h₁₁ (w : (P.C.X (N - m)).Sp) : PermRep.toLin ((Compression.dualHom (LTheory.PermRep.inv G S) N (LTheory.sumInl b)).f m)
      (PermRep.toLin ((Compression.dualHom (LTheory.PermRep.inv G S) N (LTheory.sumFst b)).f m) w) = w := by
    rw [← toLin_comp, ← comp_f, dualHom_sumFst_dualHom_sumInl, id_f, toLin_id]
  have h₁₂ (w : (Q.C.X (N - m)).Sp) : PermRep.toLin ((Compression.dualHom (LTheory.PermRep.inv G S) N (LTheory.sumInl b)).f m)
      (PermRep.toLin ((Compression.dualHom (LTheory.PermRep.inv G S) N (LTheory.sumSnd b)).f m) w) = 0 := by
    rw [← toLin_comp, ← comp_f, dualHom_sumSnd_dualHom_sumInl, zero_f, toLin_zero]
  have h₂₁ (w : (P.C.X (N - m)).Sp) : PermRep.toLin ((Compression.dualHom (LTheory.PermRep.inv G S) N (LTheory.sumInr b)).f m)
      (PermRep.toLin ((Compression.dualHom (LTheory.PermRep.inv G S) N (LTheory.sumFst b)).f m) w) = 0 := by
    rw [← toLin_comp, ← comp_f, dualHom_sumFst_dualHom_sumInr, zero_f, toLin_zero]
  have h₂₂ (w : (Q.C.X (N - m)).Sp) : PermRep.toLin ((Compression.dualHom (LTheory.PermRep.inv G S) N (LTheory.sumInr b)).f m)
      (PermRep.toLin ((Compression.dualHom (LTheory.PermRep.inv G S) N (LTheory.sumSnd b)).f m) w) = w := by
    rw [← toLin_comp, ← comp_f, dualHom_sumSnd_dualHom_sumInr, id_f, toLin_id]
  change PermRep.pairing m hm (P.sum Q b).φ
      (PermRep.toLin ((Compression.dualHom (LTheory.PermRep.inv G S) N (LTheory.sumFst b)).f m) x₁.1 +
        PermRep.toLin ((Compression.dualHom (LTheory.PermRep.inv G S) N (LTheory.sumSnd b)).f m) x₂.1)
      (PermRep.toLin ((Compression.dualHom (LTheory.PermRep.inv G S) N (LTheory.sumFst b)).f m) y₁.1 +
        PermRep.toLin ((Compression.dualHom (LTheory.PermRep.inv G S) N (LTheory.sumSnd b)).f m) y₂.1) =
    PermRep.pairing m hm P.φ x₁.1 y₁.1 + PermRep.pairing m hm Q.φ x₂.1 y₂.1
  rw [pairing_sum]
  simp only [map_add, h₁₁, h₁₂, h₂₁, h₂₂, add_zero, zero_add]

lemma prodToSum_middleRep (g : G) (u : P.middle m × Q.middle m) :
    P.prodToSum Q m b (((P.middleRep m).prod (Q.middleRep m)) g u) =
      (P.sum Q b).middleRep m g (P.prodToSum Q m b u) := by
  obtain ⟨u₁, u₂⟩ := u
  rw [Representation.prod_apply_apply, prodToSum]
  erw [LinearMap.coprod_apply, LinearMap.coprod_apply]
  rw [map_add, karMap_karRep, karMap_karRep]

variable [Finite G]

theorem sign_eq_of_isometry {P Q : LTheory.SymPoincare (LTheory.PermRep.inv G S) N} (he : Even m)
    (e : SymPoincare.HomotopyIsometry P Q) : P.sign m hm = Q.sign m hm :=
  ratEquivariantSignature_eq_of_isometries (Q.isInvariantForm_middleForm m hm he)
    (P.isInvariantForm_middleForm m hm he) (e.middleMap m) (e.symm.middleMap m)
    (e.middleForm_middleMap m hm) (e.symm.middleForm_middleMap m hm) (karMap_karRep m _ _)

theorem sign_sum (he : Even m) : (P.sum Q b).sign m hm = P.sign m hm + Q.sign m hm := by
  have hP := P.isInvariantForm_middleForm m hm he
  have hQ := Q.isInvariantForm_middleForm m hm he
  rw [SymPoincare.sign, SymPoincare.sign, SymPoincare.sign, ← ratEquivariantSignature_orthSum hP hQ]
  exact ratEquivariantSignature_eq_of_isometries (hP.orthSum hQ)
    ((P.sum Q b).isInvariantForm_middleForm m hm he) (P.prodToSum Q m b) (P.sumToProd Q m b)
    (P.middleForm_prodToSum Q m hm b) (P.middleForm_sumToProd Q m hm b)
    (P.prodToSum_middleRep Q m b)

theorem sign_neg (he : Even m) : P.neg.sign m hm = -P.sign m hm := by
  rw [SymPoincare.sign, SymPoincare.sign, neg_middleForm]
  exact ratEquivariantSignature_neg (P.isInvariantForm_middleForm m hm he)

theorem sign_one (he : Even m) : P.sign m hm 1 = HSFormal.ratSignature (P.middleForm m hm) :=
  let hb := P.isInvariantForm_middleForm m hm he
  ratEquivariantSignature_one hb.isSymm hb.nondegenerate hb.map_map

section Four

variable (P Q : LTheory.SymPoincare (LTheory.PermRep.inv G S) 4)

protected abbrev sign₄ : G → ℂ := P.sign 2 (by norm_num)

theorem sign₄_eq_of_isometry {P Q : LTheory.SymPoincare (LTheory.PermRep.inv G S) 4} (e : SymPoincare.HomotopyIsometry P Q) :
    P.sign₄ = Q.sign₄ :=
  sign_eq_of_isometry 2 _ even_two e

theorem sign₄_sum (b : ∀ r, BinaryBicone (P.C.X r) (Q.C.X r)) :
    (P.sum Q b).sign₄ = P.sign₄ + Q.sign₄ :=
  P.sign_sum Q 2 _ b even_two

theorem sign₄_neg : P.neg.sign₄ = -P.sign₄ := P.sign_neg 2 _ even_two

theorem sign₄_one : P.sign₄ 1 = HSFormal.ratSignature (P.middleForm 2 (by norm_num)) :=
  P.sign_one 2 _ even_two

end Four

end SymPoincare

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.TensorTriviality
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

namespace HSFormal

open Filter Matrix CategoryTheory CategoryTheory.Limits Metric
open scoped Classical ENNReal Topology Kronecker Pointwise

universe u

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)]
  {π : ∀ i, G i →* H} {X : Type u} [MulAction H X] [PseudoEMetricSpace X]

variable (Q : Type*) [Fintype Q]

protected def tensorIdx (n : ℕ) : Fin n × Q ≃ Fin (n * Fintype.card Q) :=
  (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin Q)).trans finProdFinEquiv

namespace AsymptoticObject

protected abbrev tensorObj (M : HSFormal.AsymptoticObject π X) : HSFormal.AsymptoticObject π X where
  rank i := M.rank i * Fintype.card Q
  label i r := M.label i ((HSFormal.tensorIdx Q (M.rank i)).symm r).1

variable {Q} (ρ : H →* Equiv.Perm Q)

private def tensorCoord (M : HSFormal.AsymptoticObject π X) (i : ℕ) :
    Fin ((M.tensorObj Q).rank i) × G i ≃ Q × (Fin (M.rank i) × G i) where
  toFun b := (ρ (π i b.2) ((HSFormal.tensorIdx Q (M.rank i)).symm b.1).2,
    ((HSFormal.tensorIdx Q (M.rank i)).symm b.1).1, b.2)
  invFun a := (HSFormal.tensorIdx Q (M.rank i) (a.2.1, (ρ (π i a.2.2)).symm a.1), a.2.2)
  left_inv b := by simp
  right_inv a := by simp

omit [PseudoEMetricSpace X] in
theorem fullLabel_tensorObj (M : HSFormal.AsymptoticObject π X) (i : ℕ)
    (b : Fin ((M.tensorObj Q).rank i) × G i) :
    (M.tensorObj Q).fullLabel i b = M.fullLabel i (tensorCoord ρ M i b).2 := rfl

variable {M N P : HSFormal.AsymptoticObject π X}

private def tensorMatrix (u : AsymptoticObject.Family M N) : AsymptoticObject.Family (M.tensorObj Q) (N.tensorObj Q) :=
  fun i ↦ ((1 : Matrix Q Q ℚ) ⊗ₖ u i).submatrix (tensorCoord ρ N i) (tensorCoord ρ M i)

omit [MulAction H X] [PseudoEMetricSpace X] in
theorem tensorMatrix_apply (u : AsymptoticObject.Family M N) (i : ℕ) (b' b) :
    tensorMatrix ρ u i b' b = if (tensorCoord ρ N i b').1 = (tensorCoord ρ M i b).1 then
      u i (tensorCoord ρ N i b').2 (tensorCoord ρ M i b).2 else 0 := by
  simp [tensorMatrix, one_apply]

omit [MulAction H X] [PseudoEMetricSpace X] in
theorem isEquivariant_tensorMatrix {u : AsymptoticObject.Family M N} (hu : ∀ i, HSFormal.IsEquivariant (u i)) (i : ℕ) :
    HSFormal.IsEquivariant (tensorMatrix ρ u i) := by
  intro g b' b
  simp only [tensorMatrix_apply, tensorCoord, Equiv.coe_fn_mk, map_mul, Equiv.Perm.coe_mul,
    Function.comp_apply, (ρ (π i g)).injective.eq_iff]
  rw [hu i g (((HSFormal.tensorIdx Q (N.rank i)).symm b'.1).1, b'.2)
    (((HSFormal.tensorIdx Q (M.rank i)).symm b.1).1, b.2)]
  exact if_congr Iff.rfl rfl rfl

theorem propSeq_tensorMatrix_le (u : AsymptoticObject.Family M N) (i : ℕ) :
    AsymptoticObject.propSeq (M.tensorObj Q) (N.tensorObj Q) (tensorMatrix ρ u) i ≤ AsymptoticObject.propSeq M N u i := by
  refine prop_le_iff.mpr fun b' b h ↦ ?_
  rw [tensorMatrix_apply] at h
  split_ifs at h with h'
  · rw [fullLabel_tensorObj ρ, fullLabel_tensorObj ρ]
    exact edist_le_prop h
  · exact (h rfl).elim

variable [∀ i, Fintype (G i)]

omit [MulAction H X] [PseudoEMetricSpace X] in
theorem tensorMatrix_mul (u : AsymptoticObject.Family M N) (w : AsymptoticObject.Family N P) (i : ℕ) :
    tensorMatrix ρ (fun i ↦ w i * u i) i = tensorMatrix ρ w i * tensorMatrix ρ u i := by
  simp only [tensorMatrix, submatrix_mul_equiv, ← mul_kronecker_mul, one_mul]

omit [MulAction H X] [PseudoEMetricSpace X] [∀ i, Fintype (G i)] in
theorem tensorMatrix_one (i : ℕ) : tensorMatrix ρ (fun _ ↦ 1 : AsymptoticObject.Family M M) i = 1 := by
  simp only [tensorMatrix, one_kronecker_one, submatrix_one_equiv]

omit [MulAction H X] [PseudoEMetricSpace X] [∀ i, Fintype (G i)] in
theorem tensorMatrix_transpose (u : AsymptoticObject.Family M N) (i : ℕ) :
    (tensorMatrix ρ u i)ᵀ = tensorMatrix ρ (fun i ↦ (u i)ᵀ) i := by
  simp only [tensorMatrix, transpose_submatrix, ← kroneckerMap_transpose, transpose_one]

omit [MulAction H X] [PseudoEMetricSpace X] [∀ i, Fintype (G i)] in
theorem tensorMatrix_add (u v : AsymptoticObject.Family M N) (i : ℕ) :
    tensorMatrix ρ (u + v) i = tensorMatrix ρ u i + tensorMatrix ρ v i := by
  ext b' b
  simp only [tensorMatrix_apply, Pi.add_apply, Matrix.add_apply]
  split_ifs <;> simp

omit [MulAction H X] [PseudoEMetricSpace X] [∀ i, Fintype (G i)] in
theorem tensorMatrix_smul (c : ℚ) (u : AsymptoticObject.Family M N) (i : ℕ) :
    tensorMatrix ρ (c • u) i = c • tensorMatrix ρ u i := by
  ext b' b
  simp only [tensorMatrix_apply, Pi.smul_apply, Matrix.smul_apply]
  split_ifs <;> simp

protected def tensorHom (f : M ⟶ N) : M.tensorObj Q ⟶ N.tensorObj Q :=
  ⟨tensorMatrix ρ f.1, (⟨isEquivariant_tensorMatrix ρ (equivariant f),
    tendsto_zero_of_le (tendsto_propSeq f) (propSeq_tensorMatrix_le ρ f.1)⟩ :
      AsymptoticObject.IsControlled (M.tensorObj Q) (N.tensorObj Q) (tensorMatrix ρ f.1))⟩

@[simp]
theorem tensorHom_val (f : M ⟶ N) (i : ℕ) : (AsymptoticObject.tensorHom ρ f).1 i = tensorMatrix ρ f.1 i := rfl

variable (Q) in

private def tensorFunctor : HSFormal.AsymptoticObject π X ⥤ HSFormal.AsymptoticObject π X where
  obj := AsymptoticObject.tensorObj Q
  map := AsymptoticObject.tensorHom ρ
  map_id _ := hom_ext fun i ↦ tensorMatrix_one ρ i
  map_comp f g := hom_ext fun i ↦ tensorMatrix_mul ρ f.1 g.1 i

@[simp] lemma tensorFunctor_obj.{_lu0, _lu1, _lu2} : ∀ {H : Type _lu1} [Group.{_lu1} H] {G : ℕ → Type} [(i : ℕ) → Group.{0} (G i)] {π : (i : ℕ) → MonoidHom.{0, _lu1} (G i) H} {X : Type _lu0} [MulAction.{_lu1, _lu0} H X] [PseudoEMetricSpace.{_lu0} X] (Q : Type _lu2) [Fintype.{_lu2} Q] (ρ : MonoidHom.{_lu1, _lu2} H (Equiv.Perm.{_lu2 + 1} Q)) [(i : ℕ) → Fintype.{0} (G i)] (M : HSFormal.AsymptoticObject.{_lu0, _lu1} π X), Eq.{_lu0 + 1} (CategoryTheory.Functor.obj.{0, 0, _lu0, _lu0} (HSFormal.AsymptoticObject.tensorFunctor.{_lu0, _lu1, _lu2} Q ρ) M) (HSFormal.AsymptoticObject.tensorObj.{_lu0, _lu1, _lu2} Q M) := by intros; rfl
theorem tensorFunctor_map (f : M ⟶ N) : (tensorFunctor Q ρ).map f = AsymptoticObject.tensorHom ρ f := rfl

theorem tensorHom_transpose (f : M ⟶ N) :
    AsymptoticObject.tensorHom ρ (AsymptoticObject.transpose f) = AsymptoticObject.transpose (AsymptoticObject.tensorHom ρ f) :=
  hom_ext fun i ↦ (tensorMatrix_transpose ρ f.1 i).symm

theorem tensorHom_add (f g : M ⟶ N) : AsymptoticObject.tensorHom ρ (f + g) = AsymptoticObject.tensorHom ρ f + AsymptoticObject.tensorHom ρ g :=
  hom_ext fun i ↦ tensorMatrix_add ρ f.1 g.1 i

theorem tensorHom_smul (c : ℚ) (f : M ⟶ N) : AsymptoticObject.tensorHom ρ (c • f) = c • AsymptoticObject.tensorHom ρ f :=
  hom_ext fun i ↦ tensorMatrix_smul ρ c f.1 i

omit [∀ i, Fintype (G i)] in
theorem supportDist_tensorObj_le (S : Set X) (M : HSFormal.AsymptoticObject π X) (i : ℕ) :
    (M.tensorObj Q).supportDist S i ≤ M.supportDist S i :=
  iSup_le fun b ↦ by
    rw [fullLabel_tensorObj (1 : H →* Equiv.Perm Q)]
    exact infEDist_le_supportDist i _

omit [∀ i, Fintype (G i)] in
theorem IsSupported.tensorObj {S : Set X} (hM : M.IsSupported S) :
    (M.tensorObj Q).IsSupported S :=
  tendsto_zero_of_le hM (supportDist_tensorObj_le S M)

end AsymptoticObject

open AsymptoticObject Compression LTheory

variable [∀ i, Fintype (G i)] {Q} (ρ : H →* Equiv.Perm Q)

namespace AsymptoticCategory

variable (π X) in

protected def involution : Compression.StrictInvolution (HSFormal.AsymptoticCategory π X) where
  star := AsymptoticCategory.transpose
  star_comp := transpose_comp
  star_id := transpose_id
  star_add := transpose_add
  star_star := transpose_transpose

@[simp] theorem involution_star {A B : HSFormal.AsymptoticCategory π X} (φ : A ⟶ B) :
    (AsymptoticCategory.involution π X).star φ = AsymptoticCategory.transpose φ := rfl

protected def tensor : HSFormal.AsymptoticCategory π X ⥤ HSFormal.AsymptoticCategory π X :=
  CategoryTheory.Quotient.lift _ (tensorFunctor Q ρ ⋙ AsymptoticCategory.functor) fun _ _ f g h ↦
    (functor_map_eq_iff _ _).mpr <| h.mono fun i hi ↦ by
      change tensorMatrix ρ f.1 i = tensorMatrix ρ g.1 i
      simp only [tensorMatrix, hi]

theorem tensor_obj (A : HSFormal.AsymptoticCategory π X) :
    (AsymptoticCategory.tensor ρ).obj A = AsymptoticCategory.functor.obj (A.as.tensorObj Q) := rfl

theorem tensor_map_functor_map {M N : HSFormal.AsymptoticObject π X} (f : M ⟶ N) :
    (AsymptoticCategory.tensor ρ).map (AsymptoticCategory.functor.map f) = AsymptoticCategory.functor.map (AsymptoticObject.tensorHom ρ f) := rfl

theorem functor_comp_tensor :
    AsymptoticCategory.functor ⋙ AsymptoticCategory.tensor ρ = tensorFunctor Q ρ ⋙ AsymptoticCategory.functor (π := π) (X := X) :=
  CategoryTheory.Quotient.lift_spec _ _ _

protected instance tensor_additive : (AsymptoticCategory.tensor (π := π) (X := X) ρ).Additive where
  map_add {A B φ ψ} := by
    obtain ⟨f, rfl⟩ := exists_rep φ
    obtain ⟨g, rfl⟩ := exists_rep ψ
    rw [← Functor.map_add, tensor_map_functor_map, tensor_map_functor_map,
      tensor_map_functor_map, tensorHom_add, Functor.map_add]
    rfl

protected instance tensor_linear : (AsymptoticCategory.tensor (π := π) (X := X) ρ).Linear ℚ where
  map_smul {A B} φ c := by
    obtain ⟨f, rfl⟩ := exists_rep φ
    rw [← Functor.map_smul, tensor_map_functor_map, tensor_map_functor_map, tensorHom_smul,
      Functor.map_smul]
    rfl

theorem tensor_map_transpose {A B : HSFormal.AsymptoticCategory π X} (φ : A ⟶ B) :
    (AsymptoticCategory.tensor ρ).map (AsymptoticCategory.transpose φ) = AsymptoticCategory.transpose ((AsymptoticCategory.tensor ρ).map φ) := by
  obtain ⟨f, rfl⟩ := exists_rep φ
  rw [transpose_map, tensor_map_functor_map, tensor_map_functor_map]
  erw [transpose_map]
  rw [tensorHom_transpose]

protected def tensorInv : LTheory.InvFunctor (AsymptoticCategory.involution π X) (AsymptoticCategory.involution π X) where
  F := AsymptoticCategory.tensor ρ
  map_star := tensor_map_transpose ρ

variable (S : Set X)

variable (π) in

protected def supportInvolution : Compression.StrictInvolution (AsymptoticCategory.SupportCategory π S) where
  star f := ObjectProperty.homMk (AsymptoticCategory.transpose f.hom)
  star_comp _ _ := by ext1; exact transpose_comp _ _
  star_id _ := by ext1; exact transpose_id _
  star_add _ _ := by ext1; exact transpose_add _ _
  star_star _ := by ext1; exact transpose_transpose _

@[simp] theorem supportInvolution_star_hom {A B : AsymptoticCategory.SupportCategory π S} (f : A ⟶ B) :
    ((AsymptoticCategory.supportInvolution π S).star f).hom = AsymptoticCategory.transpose f.hom := rfl

private def supportTensor : AsymptoticCategory.SupportCategory π S ⥤ AsymptoticCategory.SupportCategory π S :=
  (AsymptoticCategory.supportProperty S).lift ((AsymptoticCategory.supportProperty S).ι ⋙ AsymptoticCategory.tensor ρ) fun A ↦
    AsymptoticObject.IsSupported.tensorObj A.property

@[simp] theorem supportTensor_map_hom {A B : AsymptoticCategory.SupportCategory π S} (f : A ⟶ B) :
    ((supportTensor ρ S).map f).hom = (AsymptoticCategory.tensor ρ).map f.hom := rfl

protected instance supportTensor_additive : (supportTensor (π := π) ρ S).Additive where
  map_add := by intros; ext1; exact (AsymptoticCategory.tensor ρ).map_add

protected instance supportTensor_linear : (supportTensor (π := π) ρ S).Linear ℚ where
  map_smul _ _ := by ext1; exact (AsymptoticCategory.tensor ρ).map_smul _ _

private def supportTensorInv : LTheory.InvFunctor (AsymptoticCategory.supportInvolution π S) (AsymptoticCategory.supportInvolution π S) where
  F := supportTensor ρ S
  map_star f := by ext1; exact tensor_map_transpose ρ f.hom

theorem supportTensor_comp_ι :
    supportTensor ρ S ⋙ (AsymptoticCategory.supportProperty (π := π) S).ι =
      (AsymptoticCategory.supportProperty S).ι ⋙ AsymptoticCategory.tensor ρ :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl

theorem transpose_sub {A B : HSFormal.AsymptoticCategory π X} (φ ψ : A ⟶ B) :
    AsymptoticCategory.transpose (φ - ψ) = AsymptoticCategory.transpose φ - AsymptoticCategory.transpose ψ :=
  (AsymptoticCategory.involution π X).star_sub φ ψ

variable {S}

theorem inIdeal_transpose {A B : HSFormal.AsymptoticCategory π X} {φ : A ⟶ B} (h : AsymptoticCategory.InIdeal S φ) :
    AsymptoticCategory.InIdeal S (AsymptoticCategory.transpose φ) := by
  obtain ⟨W, hW, u, v, rfl⟩ := h
  exact ⟨W, hW, AsymptoticCategory.transpose v, AsymptoticCategory.transpose u, transpose_comp u v⟩

theorem inIdeal_tensor_map {A B : HSFormal.AsymptoticCategory π X} {φ : A ⟶ B} (h : AsymptoticCategory.InIdeal S φ) :
    AsymptoticCategory.InIdeal S ((AsymptoticCategory.tensor ρ).map φ) := by
  obtain ⟨W, hW, u, v, rfl⟩ := h
  exact ⟨(AsymptoticCategory.tensor ρ).obj W, AsymptoticObject.IsSupported.tensorObj hW, (AsymptoticCategory.tensor ρ).map u, (AsymptoticCategory.tensor ρ).map v,
    (AsymptoticCategory.tensor ρ).map_comp u v⟩

end AsymptoticCategory

namespace ExteriorCategory

variable {Z : Set X}

protected def transpose {A B : HSFormal.ExteriorCategory π Z} (φ : A ⟶ B) : B ⟶ A :=
  Quot.liftOn φ (fun f ↦ ExteriorCategory.functor.map (HSFormal.AsymptoticCategory.transpose f)) fun f g h ↦ by
    rw [HomRel.compClosure_eq_self] at h
    exact (functor_map_eq_iff _ _).mpr (by
      simpa [HSFormal.AsymptoticCategory.transpose_sub] using HSFormal.AsymptoticCategory.inIdeal_transpose h)

@[simp]
theorem transpose_functor_map {A B : HSFormal.AsymptoticCategory π X} (φ : A ⟶ B) :
    ExteriorCategory.transpose ((ExteriorCategory.functor (Z := Z)).map φ) = ExteriorCategory.functor.map (HSFormal.AsymptoticCategory.transpose φ) :=
  rfl

variable (π Z) in

protected def involution : Compression.StrictInvolution (HSFormal.ExteriorCategory π Z) where
  star := ExteriorCategory.transpose
  star_comp φ ψ := by
    obtain ⟨f, rfl⟩ := ExteriorCategory.functor.map_surjective φ
    obtain ⟨g, rfl⟩ := ExteriorCategory.functor.map_surjective ψ
    rw [← Functor.map_comp, transpose_functor_map, transpose_functor_map,
      transpose_functor_map, HSFormal.AsymptoticCategory.transpose_comp, Functor.map_comp]
  star_id A := by
    change ExteriorCategory.transpose ((ExteriorCategory.functor (Z := Z)).map (𝟙 A.as)) = ExteriorCategory.functor.map (𝟙 A.as)
    rw [transpose_functor_map, HSFormal.AsymptoticCategory.transpose_id]
  star_add φ ψ := by
    obtain ⟨f, rfl⟩ := ExteriorCategory.functor.map_surjective φ
    obtain ⟨g, rfl⟩ := ExteriorCategory.functor.map_surjective ψ
    rw [← Functor.map_add, transpose_functor_map, transpose_functor_map,
      transpose_functor_map, HSFormal.AsymptoticCategory.transpose_add, Functor.map_add]
  star_star φ := by
    obtain ⟨f, rfl⟩ := ExteriorCategory.functor.map_surjective φ
    rw [transpose_functor_map, transpose_functor_map,
      HSFormal.AsymptoticCategory.transpose_transpose]

variable (Z) in

protected def tensor : HSFormal.ExteriorCategory π Z ⥤ HSFormal.ExteriorCategory π Z :=
  CategoryTheory.Quotient.lift _ (HSFormal.AsymptoticCategory.tensor ρ ⋙ ExteriorCategory.functor) fun _ _ _ _ h ↦
    (functor_map_eq_iff _ _).mpr (by
      rw [← Functor.map_sub]; exact HSFormal.AsymptoticCategory.inIdeal_tensor_map ρ h)

theorem tensor_map_functor_map {A B : HSFormal.AsymptoticCategory π X} (φ : A ⟶ B) :
    (ExteriorCategory.tensor ρ Z).map (ExteriorCategory.functor.map φ) = ExteriorCategory.functor.map ((HSFormal.AsymptoticCategory.tensor ρ).map φ) := rfl

theorem functor_comp_tensor :
    ExteriorCategory.functor ⋙ ExteriorCategory.tensor ρ Z = HSFormal.AsymptoticCategory.tensor (π := π) ρ ⋙ ExteriorCategory.functor :=
  CategoryTheory.Quotient.lift_spec _ _ _

protected instance tensor_additive : (ExteriorCategory.tensor (π := π) ρ Z).Additive where
  map_add {_ _ φ ψ} := by
    obtain ⟨f, rfl⟩ := ExteriorCategory.functor.map_surjective φ
    obtain ⟨g, rfl⟩ := ExteriorCategory.functor.map_surjective ψ
    rw [← Functor.map_add, tensor_map_functor_map, tensor_map_functor_map,
      tensor_map_functor_map, Functor.map_add, Functor.map_add]
    rfl

protected instance tensor_linear : (ExteriorCategory.tensor (π := π) ρ Z).Linear ℚ where
  map_smul φ c := by
    obtain ⟨f, rfl⟩ := ExteriorCategory.functor.map_surjective φ
    rw [← Functor.map_smul, tensor_map_functor_map, tensor_map_functor_map, Functor.map_smul,
      Functor.map_smul]
    rfl

theorem tensor_map_transpose {A B : HSFormal.ExteriorCategory π Z} (φ : A ⟶ B) :
    (ExteriorCategory.tensor ρ Z).map (ExteriorCategory.transpose φ) = ExteriorCategory.transpose ((ExteriorCategory.tensor ρ Z).map φ) := by
  obtain ⟨f, rfl⟩ := ExteriorCategory.functor.map_surjective φ
  rw [transpose_functor_map, tensor_map_functor_map, tensor_map_functor_map]
  erw [transpose_functor_map]
  rw [HSFormal.AsymptoticCategory.tensor_map_transpose]

protected def tensorInv : LTheory.InvFunctor (ExteriorCategory.involution π Z) (ExteriorCategory.involution π Z) where
  F := ExteriorCategory.tensor ρ Z
  map_star := tensor_map_transpose ρ

end ExteriorCategory

namespace AsymptoticCategory

variable {A Y : Set X}

theorem subIdealRel_add ⦃P R : AsymptoticCategory.SupportCategory π A⦄ (f₁ f₂ g₁ g₂ : P ⟶ R)
    (h : AsymptoticCategory.subIdealRel π A Y f₁ f₂) (h' : AsymptoticCategory.subIdealRel π A Y g₁ g₂) :
    AsymptoticCategory.subIdealRel π A Y (f₁ + g₁) (f₂ + g₂) := by
  change AsymptoticCategory.InIdeal Y ((f₁.hom + g₁.hom) - (f₂.hom + g₂.hom))
  rw [add_sub_add_comm]
  exact h.add h'

theorem subIdealRel_smul (c : ℚ) ⦃P R : AsymptoticCategory.SupportCategory π A⦄ (f₁ f₂ : P ⟶ R)
    (h : AsymptoticCategory.subIdealRel π A Y f₁ f₂) : AsymptoticCategory.subIdealRel π A Y (c • f₁) (c • f₂) := by
  change AsymptoticCategory.InIdeal Y (c • f₁.hom - c • f₂.hom)
  rw [← smul_sub]
  exact h.smul c

protected instance SupportQuotient.preadditive : Preadditive (AsymptoticCategory.SupportQuotient π A Y) :=
  Quotient.preadditive _ subIdealRel_add

protected abbrev SupportQuotient.functor : AsymptoticCategory.SupportCategory π A ⥤ AsymptoticCategory.SupportQuotient π A Y :=
  CategoryTheory.Quotient.functor _

protected instance SupportQuotient.functor_additive :
    (AsymptoticCategory.SupportQuotient.functor (π := π) (A := A) (Y := Y)).Additive :=
  Quotient.functor_additive _ subIdealRel_add

protected instance SupportQuotient.linear : Linear ℚ (AsymptoticCategory.SupportQuotient π A Y) :=
  Quotient.linear ℚ _ subIdealRel_smul

protected instance SupportQuotient.functor_linear :
    (AsymptoticCategory.SupportQuotient.functor (π := π) (A := A) (Y := Y)).Linear ℚ :=
  Quotient.linear_functor ℚ _ subIdealRel_smul

protected def SupportQuotient.transpose {P R : AsymptoticCategory.SupportQuotient π A Y} (φ : P ⟶ R) : R ⟶ P :=
  Quot.liftOn φ (fun f ↦ SupportQuotient.functor.map ((AsymptoticCategory.supportInvolution π A).star f)) fun f g h ↦ by
    rw [HomRel.compClosure_eq_self] at h
    refine CategoryTheory.Quotient.sound _ ?_
    change AsymptoticCategory.InIdeal Y (HSFormal.AsymptoticCategory.transpose f.hom - HSFormal.AsymptoticCategory.transpose g.hom)
    rw [← transpose_sub]
    exact inIdeal_transpose h

@[simp]
theorem SupportQuotient.transpose_functor_map {P R : AsymptoticCategory.SupportCategory π A} (f : P ⟶ R) :
    AsymptoticCategory.SupportQuotient.transpose ((AsymptoticCategory.SupportQuotient.functor (Y := Y)).map f) =
      AsymptoticCategory.SupportQuotient.functor.map ((AsymptoticCategory.supportInvolution π A).star f) := rfl

variable (π A Y) in

protected def SupportQuotient.involution : Compression.StrictInvolution (AsymptoticCategory.SupportQuotient π A Y) where
  star := AsymptoticCategory.SupportQuotient.transpose
  star_comp φ ψ := by
    obtain ⟨f, rfl⟩ := AsymptoticCategory.SupportQuotient.functor.map_surjective φ
    obtain ⟨g, rfl⟩ := AsymptoticCategory.SupportQuotient.functor.map_surjective ψ
    rw [← Functor.map_comp, AsymptoticCategory.SupportQuotient.transpose_functor_map,
      AsymptoticCategory.SupportQuotient.transpose_functor_map, AsymptoticCategory.SupportQuotient.transpose_functor_map,
      Compression.StrictInvolution.star_comp, Functor.map_comp]
  star_id P := by
    change AsymptoticCategory.SupportQuotient.transpose ((AsymptoticCategory.SupportQuotient.functor (Y := Y)).map (𝟙 P.as)) =
      AsymptoticCategory.SupportQuotient.functor.map (𝟙 P.as)
    rw [AsymptoticCategory.SupportQuotient.transpose_functor_map, Compression.StrictInvolution.star_id]
  star_add φ ψ := by
    obtain ⟨f, rfl⟩ := AsymptoticCategory.SupportQuotient.functor.map_surjective φ
    obtain ⟨g, rfl⟩ := AsymptoticCategory.SupportQuotient.functor.map_surjective ψ
    rw [← Functor.map_add, AsymptoticCategory.SupportQuotient.transpose_functor_map,
      AsymptoticCategory.SupportQuotient.transpose_functor_map, AsymptoticCategory.SupportQuotient.transpose_functor_map,
      Compression.StrictInvolution.star_add, Functor.map_add]
  star_star φ := by
    obtain ⟨f, rfl⟩ := AsymptoticCategory.SupportQuotient.functor.map_surjective φ
    rw [AsymptoticCategory.SupportQuotient.transpose_functor_map, AsymptoticCategory.SupportQuotient.transpose_functor_map,
      Compression.StrictInvolution.star_star]

variable (A Y) in

protected def SupportQuotient.tensor : AsymptoticCategory.SupportQuotient π A Y ⥤ AsymptoticCategory.SupportQuotient π A Y :=
  CategoryTheory.Quotient.lift _ (supportTensor ρ A ⋙ AsymptoticCategory.SupportQuotient.functor) fun _ _ f g h ↦
    CategoryTheory.Quotient.sound _ <| by
      change AsymptoticCategory.InIdeal Y ((HSFormal.AsymptoticCategory.tensor ρ).map f.hom -
        (HSFormal.AsymptoticCategory.tensor ρ).map g.hom)
      rw [← Functor.map_sub]
      exact inIdeal_tensor_map ρ h

theorem SupportQuotient.tensor_map_functor_map {P R : AsymptoticCategory.SupportCategory π A} (f : P ⟶ R) :
    (AsymptoticCategory.SupportQuotient.tensor ρ A Y).map (AsymptoticCategory.SupportQuotient.functor.map f) =
      AsymptoticCategory.SupportQuotient.functor.map ((supportTensor ρ A).map f) := rfl

theorem SupportQuotient.functor_comp_tensor :
    AsymptoticCategory.SupportQuotient.functor ⋙ AsymptoticCategory.SupportQuotient.tensor ρ A Y =
      supportTensor (π := π) ρ A ⋙ AsymptoticCategory.SupportQuotient.functor :=
  CategoryTheory.Quotient.lift_spec _ _ _

protected instance SupportQuotient.tensor_additive :
    (AsymptoticCategory.SupportQuotient.tensor (π := π) ρ A Y).Additive where
  map_add {_ _ φ ψ} := by
    obtain ⟨f, rfl⟩ := AsymptoticCategory.SupportQuotient.functor.map_surjective φ
    obtain ⟨g, rfl⟩ := AsymptoticCategory.SupportQuotient.functor.map_surjective ψ
    rw [← Functor.map_add, AsymptoticCategory.SupportQuotient.tensor_map_functor_map,
      AsymptoticCategory.SupportQuotient.tensor_map_functor_map, AsymptoticCategory.SupportQuotient.tensor_map_functor_map,
      Functor.map_add, Functor.map_add]
    rfl

protected instance SupportQuotient.tensor_linear :
    (AsymptoticCategory.SupportQuotient.tensor (π := π) ρ A Y).Linear ℚ where
  map_smul φ c := by
    obtain ⟨f, rfl⟩ := AsymptoticCategory.SupportQuotient.functor.map_surjective φ
    rw [← Functor.map_smul, AsymptoticCategory.SupportQuotient.tensor_map_functor_map,
      AsymptoticCategory.SupportQuotient.tensor_map_functor_map, Functor.map_smul, Functor.map_smul]
    rfl

protected def SupportQuotient.tensorInv :
    LTheory.InvFunctor (AsymptoticCategory.SupportQuotient.involution π A Y) (AsymptoticCategory.SupportQuotient.involution π A Y) where
  F := AsymptoticCategory.SupportQuotient.tensor ρ A Y
  map_star φ := by
    obtain ⟨f, rfl⟩ := AsymptoticCategory.SupportQuotient.functor.map_surjective φ
    change (AsymptoticCategory.SupportQuotient.tensor ρ A Y).map (AsymptoticCategory.SupportQuotient.transpose
      (AsymptoticCategory.SupportQuotient.functor.map f)) = AsymptoticCategory.SupportQuotient.transpose
        ((AsymptoticCategory.SupportQuotient.tensor ρ A Y).map (AsymptoticCategory.SupportQuotient.functor.map f))
    rw [AsymptoticCategory.SupportQuotient.transpose_functor_map, AsymptoticCategory.SupportQuotient.tensor_map_functor_map,
      AsymptoticCategory.SupportQuotient.tensor_map_functor_map]
    erw [AsymptoticCategory.SupportQuotient.transpose_functor_map]
    exact congrArg _ ((supportTensorInv ρ A).map_star f)

variable (A) {B : Set X}

theorem functor_comp_excisionFunctor :
    AsymptoticCategory.SupportQuotient.functor ⋙ AsymptoticCategory.excisionFunctor A B =
      (AsymptoticCategory.supportProperty (π := π) A).ι ⋙ HSFormal.ExteriorCategory.functor :=
  CategoryTheory.Quotient.lift_spec _ _ _

theorem excisionFunctor_comp_tensor :
    AsymptoticCategory.excisionFunctor A B ⋙ HSFormal.ExteriorCategory.tensor ρ B =
      AsymptoticCategory.SupportQuotient.tensor (π := π) ρ A (A ∩ B) ⋙ AsymptoticCategory.excisionFunctor A B := by
  refine CategoryTheory.Quotient.lift_unique' _ _ _ ?_
  rw [← Functor.assoc, ← Functor.assoc, functor_comp_excisionFunctor,
    AsymptoticCategory.SupportQuotient.functor_comp_tensor, Functor.assoc, Functor.assoc,
    HSFormal.ExteriorCategory.functor_comp_tensor, functor_comp_excisionFunctor, ← Functor.assoc,
    ← Functor.assoc, supportTensor_comp_ι]

end AsymptoticCategory

section Relabel

variable {Y : Type*} [MulAction H Y] [PseudoEMetricSpace Y] {j : Y → X}
  (hjeq : ∀ (h : H) (y : Y), j (h • y) = h • j y)

theorem AsymptoticObject.pushFunctor_comp_tensorFunctor (hj : UniformContinuous j) :
    AsymptoticObject.pushFunctor (π := π) hjeq hj ⋙ tensorFunctor Q ρ =
      tensorFunctor Q ρ ⋙ AsymptoticObject.pushFunctor hjeq hj :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl

namespace AsymptoticCategory

theorem pushTail_comp_tensor (hj : UniformContinuous j) :
    AsymptoticCategory.pushTail (π := π) hjeq hj ⋙ AsymptoticCategory.tensor ρ = AsymptoticCategory.tensor ρ ⋙ AsymptoticCategory.pushTail hjeq hj := by
  have h1 : AsymptoticCategory.functor ⋙ AsymptoticCategory.pushTail (π := π) hjeq hj = AsymptoticObject.pushFunctor hjeq hj ⋙ AsymptoticCategory.functor :=
    CategoryTheory.Quotient.lift_spec _ _ _
  refine CategoryTheory.Quotient.lift_unique' _ _ _ ?_
  rw [← Functor.assoc, h1, Functor.assoc, functor_comp_tensor, ← Functor.assoc,
    pushFunctor_comp_tensorFunctor, Functor.assoc, ← h1, ← Functor.assoc, ← Functor.assoc,
    functor_comp_tensor]

theorem relabelFunctor_comp_supportTensor (hj : Isometry j) {T : Set X}
    (hT : Set.range j = T) :
    AsymptoticCategory.relabelFunctor hjeq hj hT ⋙ supportTensor ρ T =
      AsymptoticCategory.tensor ρ ⋙ AsymptoticCategory.relabelFunctor (π := π) hjeq hj hT :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    ext1
    exact Functor.congr_hom (pushTail_comp_tensor ρ hjeq hj.uniformContinuous) _ |>.trans
      (by simp [AsymptoticCategory.relabelFunctor]; erw [eqToHom_refl, eqToHom_refl, Category.id_comp,
        Category.comp_id])

end AsymptoticCategory

end Relabel

namespace AsymptoticObject

variable {M N : HSFormal.AsymptoticObject π X}

private def sumEmb (M : HSFormal.AsymptoticObject π X) (q : Q) : AsymptoticObject.OrbitEmbedding M (M.tensorObj Q) where
  toFun i k := HSFormal.tensorIdx Q (M.rank i) (k, q)
  injective _ _ _ h := congrArg Prod.fst ((HSFormal.tensorIdx Q _).injective h)
  label_toFun _ _ := by simp [AsymptoticObject.tensorObj]

omit [MulAction H X] [PseudoEMetricSpace X] [∀ i, Fintype (G i)] in
theorem mem_range_sumEmb (M : HSFormal.AsymptoticObject π X) (q : Q) (i : ℕ)
    (r : Fin ((M.tensorObj Q).rank i)) :
    r ∈ Set.range ((M.sumEmb q).toFun i) ↔ ((HSFormal.tensorIdx Q (M.rank i)).symm r).2 = q := by
  constructor
  · rintro ⟨k, rfl⟩
    simp [sumEmb]
  · intro h
    exact ⟨((HSFormal.tensorIdx Q (M.rank i)).symm r).1, by simp [sumEmb, ← h]⟩

omit [MulAction H X] [PseudoEMetricSpace X] [∀ i, Fintype (G i)] in
theorem exists_sumEmb_eq_iff (M : HSFormal.AsymptoticObject π X) (q : Q) (i : ℕ)
    (r : Fin ((M.tensorObj Q).rank i)) :
    (∃ k, (M.sumEmb q).toFun i k = r) ↔ ((HSFormal.tensorIdx Q (M.rank i)).symm r).2 = q :=
  mem_range_sumEmb M q i r

theorem sumEmb_incl_proj (M : HSFormal.AsymptoticObject π X) (q q' : Q) :
    (M.sumEmb q).incl ≫ (M.sumEmb q').proj = if q = q' then 𝟙 M else 0 := by
  split_ifs with h
  · subst h
    exact AsymptoticObject.OrbitEmbedding.incl_proj _
  · refine AsymptoticObject.OrbitEmbedding.incl_proj_eq_zero _ _ fun i k k' hkk' ↦ h ?_
    simpa [sumEmb] using congrArg Prod.snd ((HSFormal.tensorIdx Q _).injective hkk')

theorem sum_val {ι : Type*} (s : Finset ι) (f : ι → (M ⟶ N)) (i : ℕ) :
    (∑ q ∈ s, f q).1 i = ∑ q ∈ s, (f q).1 i :=
  map_sum (AddMonoidHom.mk' (fun f : M ⟶ N ↦ f.1 i) fun f g ↦ add_val f g i) _ _

theorem sum_sumEmb_proj_incl (M : HSFormal.AsymptoticObject π X) :
    ∑ q : Q, (M.sumEmb q).proj ≫ (M.sumEmb q).incl = 𝟙 (M.tensorObj Q) := by
  refine hom_ext fun i ↦ ?_
  simp only [AsymptoticObject.OrbitEmbedding.proj_incl, sum_val]
  ext b' b
  simp [Matrix.sum_apply, diagonal_apply, one_apply, exists_sumEmb_eq_iff]

theorem sumEmb_incl_tensorHom_proj (f : M ⟶ N) (q q' : Q) :
    (M.sumEmb q).incl ≫ AsymptoticObject.tensorHom 1 f ≫ (N.sumEmb q').proj = if q = q' then f else 0 := by
  refine hom_ext fun i ↦ ?_
  rw [AsymptoticObject.OrbitEmbedding.incl_comp, AsymptoticObject.OrbitEmbedding.comp_proj, tensorHom_val, submatrix_submatrix,
    Function.comp_id, Function.id_comp]
  ext b' b
  split_ifs with h
  · subst h
    simp [tensorMatrix_apply, tensorCoord, AsymptoticObject.OrbitEmbedding.basisMap, sumEmb]
  · simp [tensorMatrix_apply, tensorCoord, AsymptoticObject.OrbitEmbedding.basisMap, sumEmb, Ne.symm h]

theorem tensorHom_comp_sumEmb_proj (f : M ⟶ N) (q : Q) :
    AsymptoticObject.tensorHom 1 f ≫ (N.sumEmb q).proj = (M.sumEmb q).proj ≫ f := by
  calc AsymptoticObject.tensorHom 1 f ≫ (N.sumEmb q).proj
      = (∑ q', (M.sumEmb q').proj ≫ (M.sumEmb q').incl) ≫ AsymptoticObject.tensorHom 1 f ≫
          (N.sumEmb q).proj := by
        rw [sum_sumEmb_proj_incl, Category.id_comp]
    _ = ∑ q', (M.sumEmb q').proj ≫
          ((M.sumEmb q').incl ≫ AsymptoticObject.tensorHom 1 f ≫ (N.sumEmb q).proj) := by
        simp only [Preadditive.sum_comp, Category.assoc]
    _ = (M.sumEmb q).proj ≫ f := by
        rw [Finset.sum_eq_single q (fun q' _ h ↦ by simp [sumEmb_incl_tensorHom_proj, h])
          (by simp)]
        simp [sumEmb_incl_tensorHom_proj]

theorem sumEmb_incl_comp_tensorHom (f : M ⟶ N) (q : Q) :
    (M.sumEmb q).incl ≫ AsymptoticObject.tensorHom 1 f = f ≫ (N.sumEmb q).incl := by
  calc (M.sumEmb q).incl ≫ AsymptoticObject.tensorHom 1 f
      = (M.sumEmb q).incl ≫ AsymptoticObject.tensorHom 1 f ≫
          ∑ q', (N.sumEmb q').proj ≫ (N.sumEmb q').incl := by
        rw [sum_sumEmb_proj_incl, Category.comp_id]
    _ = ∑ q', ((M.sumEmb q).incl ≫ AsymptoticObject.tensorHom 1 f ≫ (N.sumEmb q').proj) ≫
          (N.sumEmb q').incl := by
        simp only [Preadditive.comp_sum, Category.assoc]
    _ = f ≫ (N.sumEmb q).incl := by
        rw [Finset.sum_eq_single q (fun q' _ h ↦ by simp [sumEmb_incl_tensorHom_proj, Ne.symm h])
          (by simp)]
        simp [sumEmb_incl_tensorHom_proj]

end AsymptoticObject

namespace AsymptoticCategory

variable (S : Set X)

protected def sumIncl (q : Q) :
    𝟭 (AsymptoticCategory.SupportCategory π S) ⟶ supportTensor (1 : H →* Equiv.Perm Q) S where
  app A := ObjectProperty.homMk (AsymptoticCategory.functor.map (A.obj.as.sumEmb q).incl)
  naturality A B f := by
    ext1
    obtain ⟨u, hu⟩ := exists_rep f.hom
    change f.hom ≫ AsymptoticCategory.functor.map (B.obj.as.sumEmb q).incl =
      AsymptoticCategory.functor.map (A.obj.as.sumEmb q).incl ≫ (AsymptoticCategory.tensor _).map f.hom
    rw [← hu, tensor_map_functor_map]
    erw [← Functor.map_comp, ← Functor.map_comp]
    rw [sumEmb_incl_comp_tensorHom]

private def sumProj (q : Q) :
    supportTensor (1 : H →* Equiv.Perm Q) S ⟶ 𝟭 (AsymptoticCategory.SupportCategory π S) where
  app A := ObjectProperty.homMk (AsymptoticCategory.functor.map (A.obj.as.sumEmb q).proj)
  naturality A B f := by
    ext1
    obtain ⟨u, hu⟩ := exists_rep f.hom
    change (AsymptoticCategory.tensor _).map f.hom ≫ AsymptoticCategory.functor.map (B.obj.as.sumEmb q).proj =
      AsymptoticCategory.functor.map (A.obj.as.sumEmb q).proj ≫ f.hom
    rw [← hu, tensor_map_functor_map]
    erw [← Functor.map_comp, ← Functor.map_comp]
    rw [tensorHom_comp_sumEmb_proj]

theorem sumIncl_unitary (q : Q) (A : AsymptoticCategory.SupportCategory π S) :
    (AsymptoticCategory.supportInvolution π S).star ((AsymptoticCategory.sumIncl S q).app A) = (sumProj S q).app A := rfl

theorem sumIncl_sumProj (q q' : Q) (A : AsymptoticCategory.SupportCategory π S) :
    (AsymptoticCategory.sumIncl S q).app A ≫ (sumProj S q').app A = if q = q' then 𝟙 A else 0 := by
  ext1
  change AsymptoticCategory.functor.map ((A.obj.as.sumEmb q).incl ≫ (A.obj.as.sumEmb q').proj) = _
  rw [sumEmb_incl_proj]
  split_ifs <;> rfl

theorem sum_sumProj_sumIncl (A : AsymptoticCategory.SupportCategory π S) :
    ∑ q : Q, (sumProj S q).app A ≫ (AsymptoticCategory.sumIncl S q).app A = 𝟙 _ := by
  ext1
  rw [← (AsymptoticCategory.supportProperty S).ι_map, Functor.map_sum]
  change ∑ q : Q, AsymptoticCategory.functor.map (A.obj.as.sumEmb q).proj ≫ AsymptoticCategory.functor.map (A.obj.as.sumEmb q).incl =
    AsymptoticCategory.functor.map (𝟙 _)
  simp only [← Functor.map_comp, ← Functor.map_sum]
  exact congrArg _ (sum_sumEmb_proj_incl _)

private def sumBicone (A : AsymptoticCategory.SupportCategory π S) : Bicone fun _ : Q ↦ A where
  pt := (supportTensor (1 : H →* Equiv.Perm Q) S).obj A
  π q := (sumProj S q).app A
  ι q := (AsymptoticCategory.sumIncl S q).app A
  ι_π q q' := by
    rw [sumIncl_sumProj]
    split_ifs with h
    · subst h; rfl
    · rfl

private def sumBicone_isBilimit (A : AsymptoticCategory.SupportCategory π S) : (sumBicone (Q := Q) S A).IsBilimit :=
  isBilimitOfTotal _ (sum_sumProj_sumIncl S A)

end AsymptoticCategory

section Sheet

variable {S W K : Set X} {c : X → H}

private def IsUniformSheet (S : Set X) (c : X → H) : Prop :=
  ∃ δ > 0, ∀ x, infEDist x S < δ →
    (∀ y, edist x y < δ → c y = c x) ∧ ∀ h : H, c (h • x) = h * c x

theorem IsUniformSheet.mono {S' : Set X} (hSS' : S ⊆ S') (hc : IsUniformSheet S' c) :
    IsUniformSheet S c := by
  obtain ⟨δ, hδ, h⟩ := hc
  exact ⟨δ, hδ, fun x hx ↦ h x ((infEDist_anti hSS').trans_lt hx)⟩

private structure IsSheetFunction (W : Set X) (c : X → H) : Prop where
  isOpen : IsOpen W
  eventually_eq : ∀ x ∈ W, ∀ᶠ y in 𝓝 x, c y = c x
  map_smul : ∀ (h : H), ∀ x ∈ W, c (h • x) = h * c x

theorem IsSheetFunction.isUniformSheet (hc : IsSheetFunction W c) (hK : IsCompact K)
    (hKW : K ⊆ W) : IsUniformSheet K c := by
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ x ∈ K, ∃ y, eball x δ ⊆ {z | z ∈ W ∧ c z = c y} := by
    simpa only [eball, UniformSpace.ball, Set.preimage_ofPred_eq, edist_comm] using
      uniformity_basis_edist.lebesgue_number_lemma_nhds (U := fun x ↦ {y | y ∈ W ∧ c y = c x})
        hK fun x hx ↦
          Filter.Eventually.and (hc.isOpen.eventually_mem (hKW hx)) (hc.eventually_eq x (hKW hx))
  refine ⟨δ / 2, ENNReal.half_pos hδ.ne', fun x hx ↦ ?_⟩
  obtain ⟨s, hs, hxs⟩ := infEDist_lt_iff.mp hx
  obtain ⟨z, hz⟩ := hball s hs
  have hxz := hz (Metric.mem_eball.mpr (hxs.trans_le ENNReal.half_le_self))
  refine ⟨fun y hy ↦ ?_, fun h ↦ hc.map_smul h x hxz.1⟩
  have hys : edist y s < δ := by
    calc edist y s ≤ edist y x + edist x s := edist_triangle _ _ _
      _ < δ / 2 + δ / 2 := ENNReal.add_lt_add ((edist_comm x y) ▸ hy) hxs
      _ = δ := ENNReal.add_halves δ
  have hyz := hz (Metric.mem_eball.mpr hys)
  exact hyz.2.trans hxz.2.symm

omit [PseudoEMetricSpace X] in
theorem eq_of_mem_smul_of_disjoint {W₀ : Set X}
    (hdisj : ∀ h : H, h ≠ 1 → Disjoint (h • W₀) W₀) {x : X} {g g' : H} (hg : x ∈ g • W₀)
    (hg' : x ∈ g' • W₀) : g = g' := by
  by_contra hne
  have h1 : g'⁻¹ • x ∈ W₀ := Set.mem_smul_set_iff_inv_smul_mem.mp hg'
  have h2 : g'⁻¹ • x ∈ (g'⁻¹ * g) • W₀ := by
    rw [← smul_smul]
    exact Set.smul_mem_smul_set hg
  refine Set.disjoint_left.mp (hdisj (g'⁻¹ * g) ?_) h2 h1
  rw [Ne, inv_mul_eq_one]
  exact Ne.symm hne

theorem exists_isSheetFunction [ContinuousConstSMul H X] {W₀ : Set X} (hW₀ : IsOpen W₀)
    (hdisj : ∀ h : H, h ≠ 1 → Disjoint (h • W₀) W₀) :
    ∃ c : X → H, IsSheetFunction (⋃ h : H, h • W₀) c := by
  let c : X → H := fun x ↦ if hx : ∃ h : H, x ∈ h • W₀ then hx.choose else 1
  have hc : ∀ x g, x ∈ g • W₀ → c x = g := fun x g hx ↦ by
    have hex : ∃ h : H, x ∈ h • W₀ := ⟨g, hx⟩
    simp only [c, dif_pos hex]
    exact eq_of_mem_smul_of_disjoint hdisj hex.choose_spec hx
  refine ⟨c, isOpen_iUnion fun h ↦ hW₀.smul h, fun x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨g, hg⟩ := Set.mem_iUnion.mp hx
    filter_upwards [(hW₀.smul g).mem_nhds hg] with y hy
    rw [hc y g hy, hc x g hg]
  · obtain ⟨g, hg⟩ := Set.mem_iUnion.mp hx
    rw [hc x g hg, hc (h • x) (h * g) (by rw [← smul_smul]; exact Set.smul_mem_smul_set hg)]

theorem IsUniformSheet.comp {Y : Type*} [MulAction H Y] [PseudoEMetricSpace Y] {j : Y → X}
    (hj : Isometry j) (hjeq : ∀ (h : H) (y : Y), j (h • y) = h • j y)
    (hc : IsUniformSheet S c) : IsUniformSheet (j ⁻¹' S) (c ∘ j) := by
  obtain ⟨δ, hδ, h⟩ := hc
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  have hle : infEDist (j y) S ≤ infEDist y (j ⁻¹' S) := le_infEDist.mpr fun s' hs' ↦
    (infEDist_le_edist_of_mem (show j s' ∈ S from hs')).trans_eq (hj.edist_eq y s')
  have hjy : infEDist (j y) S < δ := hle.trans_lt hy
  refine ⟨fun y' hy' ↦ (h _ hjy).1 _ (by rwa [hj.edist_eq]), fun g ↦ ?_⟩
  simp only [Function.comp_apply, hjeq]
  exact (h _ hjy).2 g

theorem IsUniformSheet.eventually_sheet (hc : IsUniformSheet S c)
    {M N : HSFormal.AsymptoticObject π X} (hM : M.IsSupported S) (hN : N.IsSupported S) (f : M ⟶ N) :
    ∀ᶠ i in atTop, ∀ b' b, f.1 i b' b ≠ 0 →
      π i b'.2 * c (N.label i b'.1) = π i b.2 * c (M.label i b.1) := by
  obtain ⟨δ, hδ, h⟩ := hc
  filter_upwards [(tendsto_order.1 hM).2 δ hδ, (tendsto_order.1 hN).2 δ hδ,
    (tendsto_order.1 (tendsto_propSeq f)).2 δ hδ] with i hMi hNi hfi b' b hb
  have hx := (infEDist_le_supportDist (S := S) i b).trans_lt hMi
  have hxy : edist (M.fullLabel i b) (N.fullLabel i b') < δ := by
    rw [edist_comm]
    exact (edist_le_prop hb).trans_lt hfi
  have hM1 := (infEDist_le_supportDist (S := S) i (b.1, 1)).trans_lt hMi
  have hN1 := (infEDist_le_supportDist (S := S) i (b'.1, 1)).trans_lt hNi
  rw [fullLabel_one] at hM1 hN1
  rw [← (h _ hN1).2, ← (h _ hM1).2]
  exact ((h _ hx).1 _ hxy)

end Sheet

section LocalTriviality

variable [Fintype H]

variable (H) in

protected abbrev tauAction : H →* Equiv.Perm H := MulAction.toPermHom H H

omit [Fintype H] in
theorem sheet_iff {a a' c c' q q' : H} (h : a' * c' = a * c) :
    a' * q' = a * q ↔ c'⁻¹ * q' = c⁻¹ * q := by
  have h2 : a'⁻¹ * a = c' * c⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h, mul_inv_cancel_right]
  rw [← eq_inv_mul_iff_mul_eq, inv_mul_eq_iff_eq_mul, ← mul_assoc, h2, mul_assoc]

namespace AsymptoticObject

variable (c : X → H) (M : HSFormal.AsymptoticObject π X)

private def sheetPerm (i : ℕ) : Equiv.Perm (Fin ((M.tensorObj H).rank i)) where
  toFun r := HSFormal.tensorIdx H (M.rank i) (((HSFormal.tensorIdx H (M.rank i)).symm r).1,
    (c (M.label i ((HSFormal.tensorIdx H (M.rank i)).symm r).1))⁻¹ * ((HSFormal.tensorIdx H (M.rank i)).symm r).2)
  invFun r := HSFormal.tensorIdx H (M.rank i) (((HSFormal.tensorIdx H (M.rank i)).symm r).1,
    c (M.label i ((HSFormal.tensorIdx H (M.rank i)).symm r).1) * ((HSFormal.tensorIdx H (M.rank i)).symm r).2)
  left_inv r := by simp
  right_inv r := by simp

private def sheetEmb : AsymptoticObject.OrbitEmbedding (M.tensorObj H) (M.tensorObj H) where
  toFun i := M.sheetPerm c i
  injective i := (M.sheetPerm c i).injective
  label_toFun i r := by simp [AsymptoticObject.tensorObj, sheetPerm]

theorem sheetEmb_proj_incl : (M.sheetEmb c).proj ≫ (M.sheetEmb c).incl = 𝟙 _ := by
  rw [AsymptoticObject.OrbitEmbedding.proj_incl, ← diagProj_true]
  congr 1
  funext i r
  exact propext (iff_true_intro ((M.sheetPerm c i).surjective r))

private def sheetIso : M.tensorObj H ≅ M.tensorObj H where
  hom := (M.sheetEmb c).incl
  inv := (M.sheetEmb c).proj
  hom_inv_id := AsymptoticObject.OrbitEmbedding.incl_proj _
  inv_hom_id := M.sheetEmb_proj_incl c

variable {M} {N : HSFormal.AsymptoticObject π X}

omit [∀ i, Fintype (G i)] [MulAction H X] [PseudoEMetricSpace X] in
theorem tensorMatrix_tau_eq (f : AsymptoticObject.Family M N) (i : ℕ) (hf : ∀ b' b, f i b' b ≠ 0 →
    π i b'.2 * c (N.label i b'.1) = π i b.2 * c (M.label i b.1)) :
    tensorMatrix (HSFormal.tauAction H) f i = (tensorMatrix 1 f i).submatrix ((N.sheetEmb c).basisMap i)
      ((M.sheetEmb c).basisMap i) := by
  ext b' b
  simp only [submatrix_apply, tensorMatrix_apply, tensorCoord, AsymptoticObject.OrbitEmbedding.basisMap, sheetEmb,
    sheetPerm]
  simp only [Equiv.coe_fn_mk, MulAction.toPermHom_apply, MulAction.toPerm_apply, smul_eq_mul,
    MonoidHom.one_apply, Equiv.Perm.coe_one, id_eq, Equiv.symm_apply_apply]
  by_cases h0 : f i (((HSFormal.tensorIdx H (N.rank i)).symm b'.1).1, b'.2)
    (((HSFormal.tensorIdx H (M.rank i)).symm b.1).1, b.2) = 0
  · simp only [h0, ite_self]
  · rw [sheet_iff (hf _ _ h0)]

theorem functor_map_tensorHom_tau {S : Set X} (hc : IsUniformSheet S c) (hM : M.IsSupported S)
    (hN : N.IsSupported S) (f : M ⟶ N) :
    HSFormal.AsymptoticCategory.functor.map (AsymptoticObject.tensorHom (HSFormal.tauAction H) f) =
      HSFormal.AsymptoticCategory.functor.map
        ((M.sheetEmb c).incl ≫ AsymptoticObject.tensorHom 1 f ≫ (N.sheetEmb c).proj) := by
  rw [HSFormal.AsymptoticCategory.functor_map_eq_iff]
  filter_upwards [hc.eventually_sheet hM hN f] with i hi
  rw [tensorHom_val, AsymptoticObject.OrbitEmbedding.incl_comp, AsymptoticObject.OrbitEmbedding.comp_proj, tensorHom_val,
    submatrix_submatrix, Function.comp_id, Function.id_comp]
  exact tensorMatrix_tau_eq c f.1 i hi

end AsymptoticObject

namespace AsymptoticCategory

variable {S : Set X} {c : X → H}

private def localTriv (hc : IsUniformSheet S c) :
    supportTensor (π := π) (HSFormal.tauAction H) S ≅ supportTensor (1 : H →* Equiv.Perm H) S :=
  NatIso.ofComponents (fun A ↦ ObjectProperty.isoMk _ (AsymptoticCategory.functor.mapIso (A.obj.as.sheetIso c)))
    fun {A B} f ↦ by
      ext1
      obtain ⟨u, hu⟩ := exists_rep f.hom
      change (AsymptoticCategory.tensor _).map f.hom ≫ AsymptoticCategory.functor.map (B.obj.as.sheetEmb c).incl =
        AsymptoticCategory.functor.map (A.obj.as.sheetEmb c).incl ≫ (AsymptoticCategory.tensor _).map f.hom
      rw [← hu, tensor_map_functor_map, tensor_map_functor_map,
        functor_map_tensorHom_tau c hc A.property B.property u]
      erw [← Functor.map_comp, ← Functor.map_comp]
      simp only [Category.assoc, sheetEmb_proj_incl, Category.comp_id]
      rfl

@[simp]
theorem localTriv_hom_app_hom (hc : IsUniformSheet S c) (A : AsymptoticCategory.SupportCategory π S) :
    ((localTriv hc).hom.app A).hom = AsymptoticCategory.functor.map (A.obj.as.sheetEmb c).incl := rfl

@[simp]
theorem localTriv_inv_app_hom (hc : IsUniformSheet S c) (A : AsymptoticCategory.SupportCategory π S) :
    ((localTriv hc).inv.app A).hom = AsymptoticCategory.functor.map (A.obj.as.sheetEmb c).proj := rfl

theorem localTriv_unitary (hc : IsUniformSheet S c) (A : AsymptoticCategory.SupportCategory π S) :
    (AsymptoticCategory.supportInvolution π S).star ((localTriv hc).hom.app A) = (localTriv hc).inv.app A := rfl

theorem exists_unitary_localTriv [ContinuousConstSMul H X] {W₀ K : Set X} (hW₀ : IsOpen W₀)
    (hdisj : ∀ h : H, h ≠ 1 → Disjoint (h • W₀) W₀) (hK : IsCompact K)
    (hKW : K ⊆ ⋃ h : H, h • W₀) (hSK : S ⊆ K) :
    ∃ e : supportTensor (π := π) (HSFormal.tauAction H) S ≅ supportTensor (1 : H →* Equiv.Perm H) S,
      ∀ A, (AsymptoticCategory.supportInvolution π S).star (e.hom.app A) = e.inv.app A := by
  obtain ⟨c, hc⟩ := exists_isSheetFunction hW₀ hdisj
  have hcS := (hc.isUniformSheet hK hKW).mono hSK
  exact ⟨localTriv hcS, localTriv_unitary hcS⟩

end AsymptoticCategory

end LocalTriviality

end HSFormal
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Cubical.GridSeam
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

namespace HSFormal.Cubical

open Matrix Filter Topology
open scoped Kronecker ENNReal

universe u

section Labels

variable {E : Type*} [PseudoEMetricSpace E]

theorem edist_cons_le {n : ℕ} (x y : E) (f g : Fin n → E) :
    edist (Fin.cons x f : Fin (n + 1) → E) (Fin.cons y g) ≤ max (edist x y) (edist f g) := by
  refine edist_pi_le_iff.mpr fun i ↦ ?_
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp
  · simpa using (edist_le_pi_edist f g j).trans (le_max_right _ _)

theorem prop_kronecker_cons_le {n : ℕ} {l k p q : Type*} (A : Matrix l k ℚ) (B : Matrix p q ℚ)
    (a : k → E) (a' : l → E) (b : q → Fin n → E) (b' : p → Fin n → E) :
    HSFormal.prop (A ⊗ₖ B) (fun x ↦ (Fin.cons (a x.1) (b x.2) : Fin (n + 1) → E))
      (fun x ↦ (Fin.cons (a' x.1) (b' x.2) : Fin (n + 1) → E)) ≤
        max (HSFormal.prop A a a') (HSFormal.prop B b b') := by
  refine prop_le_iff.mpr fun x y h ↦ ?_
  rw [kronecker_apply] at h
  exact (edist_cons_le _ _ _ _).trans (max_le_max (edist_le_prop (left_ne_zero_of_mul h))
    (edist_le_prop (right_ne_zero_of_mul h)))

theorem prop_kronecker_fst_le {l k p q : Type*} (A : Matrix l k ℚ) (B : Matrix p q ℚ)
    (a : k → E) (a' : l → E) :
    HSFormal.prop (A ⊗ₖ B) (fun x : k × q ↦ a x.1) (fun x : l × p ↦ a' x.1) ≤ HSFormal.prop A a a' :=
  prop_le_iff.mpr fun _ _ h ↦ edist_le_prop (left_ne_zero_of_mul (by rwa [kronecker_apply] at h))

theorem prop_fin_zero {k l : Type*} (u : Matrix l k ℚ) (a : k → Fin 0 → E) (b : l → Fin 0 → E) :
    HSFormal.prop u a b = 0 :=
  le_antisymm (prop_le_iff.mpr fun x y _ ↦ by rw [Subsingleton.elim (b x) (a y), edist_self])
    bot_le

theorem prop_diagonal_le {k : Type*} [DecidableEq k] (v : k → ℚ) (a : k → E) {r : ℝ≥0∞} :
    HSFormal.prop (diagonal v) a a ≤ r := by
  rw [prop_diagonal]; exact zero_le

namespace BasedComplex

protected def prodLabel : (n : ℕ) → {C : Fin n → Cubical.BasedComplex} → (∀ i, (C i).X → E) →
    (BasedComplex.prodComplex n C).X → Fin n → E
  | 0, _, _ => fun _ ↦ Fin.elim0
  | n + 1, _, a => fun p ↦ Fin.cons (a 0 p.1) (BasedComplex.prodLabel n (fun i ↦ a i.succ) p.2)

omit [PseudoEMetricSpace E] in
theorem Geometry.pi_center : (n : ℕ) → {C : Fin n → Cubical.BasedComplex} → (g : ∀ i, BasedComplex.Geometry (C i) E) →
    (BasedComplex.Geometry.pi n g).center = BasedComplex.prodLabel n fun i ↦ (g i).center
  | 0, _, _ => rfl
  | n + 1, _, g => by
    funext p
    change (Fin.cons _ ((BasedComplex.Geometry.pi n fun i ↦ g i.succ).center p.2) : Fin (n + 1) → E) = _
    rw [BasedComplex.Geometry.pi_center n]
    rfl

theorem prop_tensor_d_cons_le {C D : Cubical.BasedComplex} {n : ℕ} (a : C.X → E) (b : D.X → Fin n → E) :
    HSFormal.prop (C.tensor D).d (fun q ↦ (Fin.cons (a q.1) (b q.2) : Fin (n + 1) → E))
      (fun q ↦ (Fin.cons (a q.1) (b q.2) : Fin (n + 1) → E)) ≤
        max (HSFormal.prop C.d a a) (HSFormal.prop D.d b b) := by
  refine (prop_add_le).trans (max_le ?_ ?_)
  · refine (prop_kronecker_cons_le _ _ _ _ _ _).trans ?_
    rw [prop_one]; simp
  · refine (prop_kronecker_cons_le _ _ _ _ _ _).trans ?_
    rw [BasedComplex.sgn, prop_diagonal]; simp

theorem prop_prod_d_le {r : ℝ≥0∞} : (n : ℕ) → {C : Fin n → Cubical.BasedComplex} → {a : ∀ i, (C i).X → E} →
    (∀ i, HSFormal.prop (C i).d (a i) (a i) ≤ r) →
    HSFormal.prop (BasedComplex.prodComplex n C).d (BasedComplex.prodLabel n a) (BasedComplex.prodLabel n a) ≤ r
  | 0, _, _, _ => by rw [prop_fin_zero]; exact zero_le
  | n + 1, _, _, h => (prop_tensor_d_cons_le _ _).trans
      (max_le (h 0) (prop_prod_d_le n fun i ↦ h i.succ))

protected structure HtpyEquiv.PropLE {A B : Cubical.BasedComplex} (e : BasedComplex.HtpyEquiv A B) (a : A.X → E) (b : B.X → E)
    (r s : ℝ≥0∞) : Prop where
  hom : HSFormal.prop e.hom.f a b ≤ r
  inv : HSFormal.prop e.inv.f b a ≤ r
  homInv : HSFormal.prop e.homInv.h a a ≤ s
  invHom : HSFormal.prop e.invHom.h b b ≤ s

variable {C C' D D' : Cubical.BasedComplex} {N N' M : ℕ} {r s : ℝ≥0∞}

theorem HtpyEquiv.PropLE.castDim {hN : C.DimLE N} {e : BasedComplex.HtpyEquiv (C.dual N hN) D} {a : C.X → E}
    {b : D.X → E} (he : e.PropLE a b r s) (h : N = N') (hN' : C.DimLE N') :
    (e.castDim h hN').PropLE a b r s :=
  ⟨by simpa using he.hom, by simpa using he.inv, by simpa using he.homInv,
    by simpa using he.invHom⟩

theorem prop_mul_le_of_le {A B C : Type*} [Fintype B] {u : Matrix B A ℚ} {w : Matrix C B ℚ}
    {a : A → E} {b : B → E} {c : C → E} {r r' t : ℝ≥0∞} (hu : HSFormal.prop u a b ≤ r)
    (hw : HSFormal.prop w b c ≤ r') (h : r + r' ≤ t) : HSFormal.prop (w * u) a c ≤ t :=
  (prop_mul_le w b c u).trans ((add_le_add hu hw).trans h)

theorem HtpyEquiv.PropLE.dualTensor {n : ℕ} {hC : C.DimLE N} {hC' : C'.DimLE M}
    {e : BasedComplex.HtpyEquiv (C.dual N hC) D} {e' : BasedComplex.HtpyEquiv (C'.dual M hC') D'} {a : C.X → E}
    {b : D.X → E} {a' : C'.X → Fin n → E} {b' : D'.X → Fin n → E} (he : e.PropLE a b r s)
    (he' : e'.PropLE a' b' r s) (hrs : r + r ≤ s) :
    (e.dualTensor e').PropLE (fun q ↦ (Fin.cons (a q.1) (a' q.2) : Fin (n + 1) → E))
      (fun q ↦ (Fin.cons (b q.1) (b' q.2) : Fin (n + 1) → E)) r s := by
  have hb : HSFormal.prop (e'.inv.f * e'.hom.f) a' a' ≤ s := prop_mul_le_of_le he'.hom he'.inv hrs
  have hb' : HSFormal.prop (e'.hom.f * e'.inv.f) b' b' ≤ s := prop_mul_le_of_le he'.inv he'.hom hrs
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [BasedComplex.HtpyEquiv.dualTensor_hom_f]
    exact prop_mul_le_of_le (prop_diagonal_le _ _) ((prop_kronecker_cons_le _ _ _ _ _ _).trans
      (max_le he.hom he'.hom)) (by rw [zero_add])
  · rw [BasedComplex.HtpyEquiv.dualTensor_inv_f]
    exact prop_mul_le_of_le ((prop_kronecker_cons_le _ _ _ _ _ _).trans (max_le he.inv he'.inv))
      (prop_diagonal_le _ _) (by rw [add_zero])
  · rw [BasedComplex.HtpyEquiv.dualTensor_homInv_h]
    refine prop_mul_le_of_le (prop_mul_le_of_le (prop_diagonal_le _ _) (prop_add_le.trans
      (max_le ((prop_kronecker_cons_le _ _ _ _ _ _).trans (max_le he.homInv hb))
        ((prop_kronecker_cons_le _ _ _ _ _ _).trans
          (max_le (prop_diagonal_le _ _) he'.homInv)))) (by rw [zero_add]))
      (prop_diagonal_le _ _) (by rw [add_zero])
  · rw [BasedComplex.HtpyEquiv.dualTensor_invHom_h]
    exact prop_add_le.trans (max_le ((prop_kronecker_cons_le _ _ _ _ _ _).trans
      (max_le he.invHom hb')) ((prop_kronecker_cons_le _ _ _ _ _ _).trans
        (max_le (prop_diagonal_le _ _) he'.invHom)))

theorem HtpyEquiv.PropLE.dualTensor_fst {hC : C.DimLE N} {hC' : C'.DimLE M}
    {e : BasedComplex.HtpyEquiv (C.dual N hC) D} {a : C.X → E} {b : D.X → E} (he : e.PropLE a b r s)
    (e' : BasedComplex.HtpyEquiv (C'.dual M hC') D') :
    (e.dualTensor e').PropLE (fun q ↦ a q.1) (fun q ↦ b q.1) r s := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [BasedComplex.HtpyEquiv.dualTensor_hom_f]
    exact prop_mul_le_of_le (prop_diagonal_le _ _)
      ((prop_kronecker_fst_le _ _ _ _).trans he.hom) (by rw [zero_add])
  · rw [BasedComplex.HtpyEquiv.dualTensor_inv_f]
    exact prop_mul_le_of_le ((prop_kronecker_fst_le _ _ _ _).trans he.inv)
      (prop_diagonal_le _ _) (by rw [add_zero])
  · rw [BasedComplex.HtpyEquiv.dualTensor_homInv_h]
    refine prop_mul_le_of_le (prop_mul_le_of_le (prop_diagonal_le _ _) (prop_add_le.trans
      (max_le ((prop_kronecker_fst_le _ _ _ _).trans he.homInv)
        ((prop_kronecker_fst_le _ _ _ _).trans (prop_diagonal_le _ _)))) (by rw [zero_add]))
      (prop_diagonal_le _ _) (by rw [add_zero])
  · rw [BasedComplex.HtpyEquiv.dualTensor_invHom_h]
    exact prop_add_le.trans (max_le ((prop_kronecker_fst_le _ _ _ _).trans he.invHom)
      ((prop_kronecker_fst_le _ _ _ _).trans (prop_diagonal_le _ _)))

theorem HtpyEquiv.PropLE.dualProd (hrs : r + r ≤ s) : (n : ℕ) → {C D : Fin n → Cubical.BasedComplex} →
    {hC : ∀ i, (C i).DimLE 1} → {e : ∀ i, BasedComplex.HtpyEquiv ((C i).dual 1 (hC i)) (D i)} →
    {a : ∀ i, (C i).X → E} → {b : ∀ i, (D i).X → E} → (∀ i, (e i).PropLE (a i) (b i) r s) →
    (BasedComplex.HtpyEquiv.dualProd n hC e).PropLE (BasedComplex.prodLabel n a) (BasedComplex.prodLabel n b) r s
  | 0, _, _, _, _, _, _, _ => ⟨by rw [prop_fin_zero]; exact zero_le,
      by rw [prop_fin_zero]; exact zero_le, by rw [prop_fin_zero]; exact zero_le,
      by rw [prop_fin_zero]; exact zero_le⟩
  | n + 1, _, _, _, _, _, _, h =>
    ((h 0).dualTensor (BasedComplex.HtpyEquiv.PropLE.dualProd hrs n fun i ↦ h i.succ) hrs).castDim _ _

end BasedComplex

end Labels

namespace BasedComplex

section Control

variable {X : Type u} [PseudoEMetricSpace X] {Y : Type*} [PseudoEMetricSpace Y]

theorem PropTendsto.of_uniformContinuous {lab : Y → X} (hlab : UniformContinuous lab)
    {C D : ℕ → Cubical.BasedComplex} {u : ∀ i, Matrix (D i).X (C i).X ℚ} {a : ∀ i, (C i).X → Y}
    {b : ∀ i, (D i).X → Y} (hu : Tendsto (fun i ↦ HSFormal.prop (u i) (a i) (b i)) atTop (𝓝 0)) :
    BasedComplex.PropTendsto u (fun i ↦ lab ∘ a i) (fun i ↦ lab ∘ b i) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hlabδ⟩ := EMetric.uniformContinuous_iff.1 hlab ε hε
  filter_upwards [(tendsto_order.1 hu).2 δ hδ] with i hi
  exact prop_le_iff.mpr fun ρ σ h ↦ (hlabδ ((edist_le_prop h).trans_lt hi)).le

theorem PropTendsto.congr_label {C D : ℕ → Cubical.BasedComplex} {u : ∀ i, Matrix (D i).X (C i).X ℚ}
    {a a' : ∀ i, (C i).X → X} {b b' : ∀ i, (D i).X → X} (h : BasedComplex.PropTendsto u a b) (ha : a = a')
    (hb : b = b') : BasedComplex.PropTendsto u a' b' := by
  subst ha hb; exact h

protected def ControlledSeq.HtpyEquiv.ofPropLE {A B : BasedComplex.ControlledSeq X}
    (e : ∀ i, Cubical.BasedComplex.HtpyEquiv (A.C i) (B.C i)) {lab : Y → X} (hlab : UniformContinuous lab)
    {a : ∀ i, (A.C i).X → Y} {b : ∀ i, (B.C i).X → Y} (ha : ∀ i, A.label i = lab ∘ a i)
    (hb : ∀ i, B.label i = lab ∘ b i) {r s : ℕ → ℝ≥0∞} (hr : Tendsto r atTop (𝓝 0))
    (hs : Tendsto s atTop (𝓝 0)) (he : ∀ i, (e i).PropLE (a i) (b i) (r i) (s i)) :
    BasedComplex.ControlledSeq.HtpyEquiv A B :=
  have ha' : A.label = fun i ↦ lab ∘ a i := funext ha
  have hb' : B.label = fun i ↦ lab ∘ b i := funext hb
  { hom := ⟨fun i ↦ (e i).hom, (BasedComplex.PropTendsto.of_uniformContinuous hlab
      (tendsto_zero_of_le hr fun i ↦ (he i).hom)).congr_label ha'.symm hb'.symm⟩
    inv := ⟨fun i ↦ (e i).inv, (BasedComplex.PropTendsto.of_uniformContinuous hlab
      (tendsto_zero_of_le hr fun i ↦ (he i).inv)).congr_label hb'.symm ha'.symm⟩
    homInv := ⟨fun i ↦ (e i).homInv, (BasedComplex.PropTendsto.of_uniformContinuous hlab
      (tendsto_zero_of_le hs fun i ↦ (he i).homInv)).congr_label ha'.symm ha'.symm⟩
    invHom := ⟨fun i ↦ (e i).invHom, (BasedComplex.PropTendsto.of_uniformContinuous hlab
      (tendsto_zero_of_le hs fun i ↦ (he i).invHom)).congr_label hb'.symm hb'.symm⟩ }

protected abbrev ControlledSeq.dual (A : BasedComplex.ControlledSeq X) (N : ℕ) (hN : ∀ i, (A.C i).DimLE N) :
    BasedComplex.ControlledSeq X where
  C i := (A.C i).dual N (hN i)
  label := A.label
  tendsto_d := tendsto_zero_of_le A.tendsto_d fun i ↦ by
    refine (prop_smul_le _).trans (prop_mul_le_of_le (prop_diagonal_le _ _) ?_ (zero_add _).le)
    rw [prop_transpose]

end Control

variable (L : ℝ) [Fact (0 < L)]

protected def mesh (m : ℕ) : ℝ := L / m

section Circle

variable (m : ℕ) [NeZero m]

theorem mesh_pos : 0 < BasedComplex.mesh L m :=
  div_pos Fact.out (Nat.cast_pos.mpr (NeZero.pos m))

omit [Fact (0 < L)] in
theorem mesh_mul : BasedComplex.mesh L m * m = L :=
  div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne m))

omit [Fact (0 < L)] in
theorem tendsto_mesh {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun i ↦ BasedComplex.mesh L (m i)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hm)

omit [Fact (0 < L)] in
theorem tendsto_ofReal_mesh {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun i ↦ ENNReal.ofReal (BasedComplex.mesh L (m i))) atTop (𝓝 0) := by
  simpa using ENNReal.tendsto_ofReal (tendsto_mesh L hm)

protected def circle.center : (BasedComplex.circle m).X → AddCircle L
  | .inl v => ((BasedComplex.mesh L m * v : ℝ) : AddCircle L)
  | .inr e => ((BasedComplex.mesh L m * (e + 1 / 2) : ℝ) : AddCircle L)

omit [Fact (0 < L)] in
theorem coe_mesh_mul_succ (e : Fin m) :
    ((BasedComplex.mesh L m * ((e + 1 : Fin m) : ℕ) : ℝ) : AddCircle L) = ((BasedComplex.mesh L m * (e + 1) : ℝ)) := by
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  rcases Nat.lt_or_ge ((e : ℕ) + 1) m with h | h
  · rw [Nat.mod_eq_of_lt h]; push_cast; rfl
  · have h' : (e : ℕ) + 1 = m := by have := e.2; omega
    rw [h', Nat.mod_self, show ((e : ℝ) + 1) = m by exact_mod_cast h', mesh_mul]
    simp [AddCircle.coe_period]

omit [Fact (0 < L)] in
theorem dist_coe_le (x y : ℝ) : dist (x : AddCircle L) (y : AddCircle L) ≤ |x - y| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, ← Real.norm_eq_abs]
  exact QuotientAddGroup.norm_mk_le_norm

protected def circle.Adj : (BasedComplex.circle m).X → (BasedComplex.circle m).X → Prop
  | .inl v, .inr e => v = e ∨ v = e + 1
  | .inr e, .inl v => v = e ∨ v = e + 1
  | _, _ => False

theorem circle.edist_center_le {σ τ : (BasedComplex.circle m).X} (h : BasedComplex.circle.Adj m σ τ) :
    edist (BasedComplex.circle.center L m σ) (BasedComplex.circle.center L m τ) ≤ ENNReal.ofReal (BasedComplex.mesh L m / 2) := by
  have hη := (mesh_pos L m).le
  have key : ∀ (v e : Fin m), v = e ∨ v = e + 1 →
      dist (BasedComplex.circle.center L m (.inl v)) (BasedComplex.circle.center L m (.inr e)) ≤ BasedComplex.mesh L m / 2 := by
    rintro v e (rfl | rfl)
    · refine (dist_coe_le L _ _).trans_eq ?_
      rw [show BasedComplex.mesh L m * v - BasedComplex.mesh L m * (v + 1 / 2) = -(BasedComplex.mesh L m / 2) by ring, abs_neg,
        abs_of_nonneg (by linarith)]
    · change dist ((BasedComplex.mesh L m * ((e + 1 : Fin m) : ℕ) : ℝ) : AddCircle L) _ ≤ _
      rw [coe_mesh_mul_succ]
      refine (dist_coe_le L _ _).trans_eq ?_
      rw [show BasedComplex.mesh L m * (e + 1) - BasedComplex.mesh L m * (e + 1 / 2) = BasedComplex.mesh L m / 2 by ring,
        abs_of_nonneg (by linarith)]
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases σ with v | e <;> rcases τ with w | f <;> simp only [BasedComplex.circle.Adj] at h
  · exact key v f h
  · rw [dist_comm]; exact key w e h

theorem circle.adj_symm {σ τ : (BasedComplex.circle m).X} (h : BasedComplex.circle.Adj m σ τ) : BasedComplex.circle.Adj m τ σ := by
  rcases σ with v | e <;> rcases τ with w | f <;> exact h

theorem circle.prop_le {u : Matrix (BasedComplex.circle m).X (BasedComplex.circle m).X ℚ}
    (h : ∀ σ τ, u σ τ ≠ 0 → BasedComplex.circle.Adj m σ τ) :
    HSFormal.prop u (BasedComplex.circle.center L m) (BasedComplex.circle.center L m) ≤ ENNReal.ofReal (BasedComplex.mesh L m / 2) :=
  prop_le_iff.mpr fun σ τ hu ↦ BasedComplex.circle.edist_center_le L m (h σ τ hu)

theorem circle.adj_of_d {σ τ : (BasedComplex.circle m).X} (h : (BasedComplex.circle m).d σ τ ≠ 0) : BasedComplex.circle.Adj m σ τ := by
  rcases σ with v | e <;> rcases τ with w | f <;> simp at h
  simp only [BasedComplex.circle.Adj]
  by_contra h'
  push_neg at h'
  exact h (by simp [h'.1, h'.2])

theorem circle.adj_of_cap {σ τ : (BasedComplex.circle m).X} (h : (BasedComplex.circle.cap m).f σ τ ≠ 0) :
    BasedComplex.circle.Adj m σ τ := by
  rw [BasedComplex.oneDim.cap_f] at h
  rcases σ with v | e <;> rcases τ with w | f <;> simp at h
  · exact .inl h.1
  · exact .inr h.1

theorem circle.adj_of_duality {σ τ : (BasedComplex.circle m).X} (h : (BasedComplex.circle.duality m).hom.f σ τ ≠ 0) :
    BasedComplex.circle.Adj m σ τ := by
  rw [BasedComplex.circle.duality_hom] at h
  simp only [BasedComplex.sym, BasedComplex.Hom.smul, BasedComplex.Hom.add, Matrix.smul_apply, Matrix.add_apply, transpose_f_apply, smul_eq_mul] at h
  by_cases h₁ : (BasedComplex.circle.cap m).f σ τ = 0
  · rw [h₁, zero_add] at h
    exact BasedComplex.circle.adj_symm m (BasedComplex.circle.adj_of_cap m (right_ne_zero_of_mul (right_ne_zero_of_mul h)))
  · exact BasedComplex.circle.adj_of_cap m h₁

theorem circle.adj_of_bMat {σ τ : (BasedComplex.circle m).X} (h : BasedComplex.circle.bMat m σ τ ≠ 0) :
    BasedComplex.circle.Adj m σ τ := by
  rcases σ with v | e <;> rcases τ with w | f <;> simp [BasedComplex.circle.bMat] at h
  · exact .inr h
  · exact .inl h.symm

omit [Fact (0 < L)] in
theorem circle.prop_flip :
    HSFormal.prop (BasedComplex.oneDim.flip (BasedComplex.circle.isCycle_z m)).h (BasedComplex.circle.center L m) (BasedComplex.circle.center L m) = 0 := by
  refine le_antisymm (prop_le_iff.mpr fun σ τ h ↦ ?_) bot_le
  rcases σ with v | e <;> rcases τ with w | f <;> simp [BasedComplex.oneDim.flip] at h
  rw [h.1, edist_self]

theorem circle.propLE : (BasedComplex.circle.duality m).toHtpyEquiv.PropLE (BasedComplex.circle.center L m)
    (BasedComplex.circle.center L m) (ENNReal.ofReal (BasedComplex.mesh L m / 2)) (ENNReal.ofReal (BasedComplex.mesh L m)) := by
  have hle : ENNReal.ofReal (BasedComplex.mesh L m / 2) ≤ ENNReal.ofReal (BasedComplex.mesh L m) :=
    ENNReal.ofReal_le_ofReal (by linarith [mesh_pos L m])
  have hU : HSFormal.prop (-((1 / 2 : ℚ) • (BasedComplex.oneDim.flip (BasedComplex.circle.isCycle_z m)).h)) (BasedComplex.circle.center L m)
      (BasedComplex.circle.center L m) ≤ 0 := by
    rw [prop_neg]; exact (prop_smul_le _).trans (BasedComplex.circle.prop_flip L m).le
  have hb : HSFormal.prop (BasedComplex.circle.bMat m) (BasedComplex.circle.center L m) (BasedComplex.circle.center L m) ≤
      ENNReal.ofReal (BasedComplex.mesh L m / 2) := BasedComplex.circle.prop_le L m fun _ _ ↦ BasedComplex.circle.adj_of_bMat m
  refine ⟨BasedComplex.circle.prop_le L m fun _ _ ↦ BasedComplex.circle.adj_of_duality m, hb, ?_, ?_⟩
  · change HSFormal.prop (BasedComplex.circle.duality m).homInv.h _ _ ≤ _
    rw [BasedComplex.circle.duality_homInv_h]
    exact prop_mul_le_of_le hU hb (by rw [zero_add]; exact hle)
  · change HSFormal.prop (BasedComplex.circle.duality m).invHom.h _ _ ≤ _
    rw [BasedComplex.circle.duality_invHom_h]
    exact prop_mul_le_of_le hb hU (by rw [add_zero]; exact hle)

protected def circle.carrier : (BasedComplex.circle m).X → Set (AddCircle L)
  | .inl v => {BasedComplex.circle.center L m (.inl v)}
  | .inr e => (fun t : ℝ ↦ (t : AddCircle L)) '' Set.Icc (BasedComplex.mesh L m * e) (BasedComplex.mesh L m * (e + 1))

protected def circle.geometry : BasedComplex.Geometry (BasedComplex.circle m) (AddCircle L) where
  center := BasedComplex.circle.center L m
  carrier := BasedComplex.circle.carrier L m
  center_mem := by
    have hη := (mesh_pos L m).le
    rintro (v | e)
    · rfl
    · exact ⟨BasedComplex.mesh L m * (e + 1 / 2), ⟨by nlinarith, by nlinarith⟩, rfl⟩
  face_sub := by
    have hη := (mesh_pos L m).le
    intro σ τ h
    have h' := BasedComplex.circle.adj_of_d m h
    rcases σ with v | e <;> rcases τ with w | f <;> simp only [BasedComplex.circle.Adj] at h'
    · rintro x rfl
      rcases h' with rfl | rfl
      · exact ⟨BasedComplex.mesh L m * v, ⟨le_rfl, by nlinarith⟩, rfl⟩
      · refine ⟨BasedComplex.mesh L m * (f + 1), ⟨by nlinarith, le_rfl⟩, ?_⟩
        exact (coe_mesh_mul_succ L m f).symm
    · simp at h

end Circle

section Torus

variable (m n : ℕ) [NeZero m]

protected def torus.center : (BasedComplex.torus m n).X → Fin n → AddCircle L := BasedComplex.prodLabel n fun _ ↦ BasedComplex.circle.center L m

protected def torus.geometry : BasedComplex.Geometry (BasedComplex.torus m n) (Fin n → AddCircle L) :=
  BasedComplex.Geometry.pi n fun _ ↦ BasedComplex.circle.geometry L m

theorem torus.geometry_center : (BasedComplex.torus.geometry L m n).center = BasedComplex.torus.center L m n :=
  BasedComplex.Geometry.pi_center n _

theorem torus.prop_d_le :
    HSFormal.prop (BasedComplex.torus m n).d (BasedComplex.torus.center L m n) (BasedComplex.torus.center L m n) ≤
      ENNReal.ofReal (BasedComplex.mesh L m / 2) :=
  prop_prod_d_le n fun _ ↦ BasedComplex.circle.prop_le L m fun _ _ ↦ BasedComplex.circle.adj_of_d m

theorem ofReal_half_add_half :
    ENNReal.ofReal (BasedComplex.mesh L m / 2) + ENNReal.ofReal (BasedComplex.mesh L m / 2) ≤ ENNReal.ofReal (BasedComplex.mesh L m) := by
  have := (mesh_pos L m).le
  rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]

theorem torus.propLE : (BasedComplex.torus.duality m n).toHtpyEquiv.PropLE (BasedComplex.torus.center L m n)
    (BasedComplex.torus.center L m n) (ENNReal.ofReal (BasedComplex.mesh L m / 2)) (ENNReal.ofReal (BasedComplex.mesh L m)) := by
  rw [BasedComplex.torus.duality, BasedComplex.SymDuality.prod_toHtpyEquiv]
  exact BasedComplex.HtpyEquiv.PropLE.dualProd (ofReal_half_add_half L m) n fun _ ↦ BasedComplex.circle.propLE L m

theorem torusCP.propLE : (BasedComplex.torusCP.duality m n).toHtpyEquiv.PropLE
    (fun q ↦ BasedComplex.torus.center L m n q.1) (fun q ↦ BasedComplex.torus.center L m n q.1)
    (ENNReal.ofReal (BasedComplex.mesh L m / 2)) (ENNReal.ofReal (BasedComplex.mesh L m)) :=
  (BasedComplex.torus.propLE L m n).dualTensor_fst _

theorem torusCP.prop_d_le :
    HSFormal.prop (BasedComplex.torusCP m n).d (fun q ↦ BasedComplex.torus.center L m n q.1) (fun q ↦ BasedComplex.torus.center L m n q.1) ≤
      ENNReal.ofReal (BasedComplex.mesh L m / 2) :=
  prop_add_le.trans (max_le ((prop_kronecker_fst_le _ _ _ _).trans (BasedComplex.torus.prop_d_le L m n))
    ((prop_kronecker_fst_le _ _ _ _).trans (prop_diagonal_le _ _)))

theorem circle.dist_center_le_of_mem {σ : (BasedComplex.circle m).X} {x : AddCircle L}
    (hx : x ∈ (BasedComplex.circle.geometry L m).carrier σ) : dist x (BasedComplex.circle.center L m σ) ≤ BasedComplex.mesh L m / 2 := by
  have hη := (mesh_pos L m).le
  rcases σ with v | e
  · rw [hx, dist_self]; linarith
  · obtain ⟨t, ⟨h₁, h₂⟩, rfl⟩ := hx
    refine (dist_coe_le L _ _).trans ?_
    rw [abs_le]; constructor <;> linarith

omit [Fact (0 < L)] in
theorem Geometry.pi_dist_le {E : Type*} [PseudoMetricSpace E] {r : ℝ} (hr : 0 ≤ r) :
    (n : ℕ) → {C : Fin n → Cubical.BasedComplex} → (g : ∀ i, BasedComplex.Geometry (C i) E) →
    (∀ i σ x, x ∈ (g i).carrier σ → dist x ((g i).center σ) ≤ r) →
    ∀ σ x, x ∈ (BasedComplex.Geometry.pi n g).carrier σ → dist x ((BasedComplex.Geometry.pi n g).center σ) ≤ r
  | 0, _, _, _, σ, x, _ => by
    rw [Subsingleton.elim x ((BasedComplex.Geometry.pi 0 _).center σ), dist_self]; exact hr
  | n + 1, _, g, h, σ, x, ⟨hx₀, hx⟩ => by
    refine (dist_pi_le_iff hr).mpr fun i ↦ ?_
    induction i using Fin.cases with
    | zero => exact h 0 _ _ hx₀
    | succ i =>
      exact (dist_le_pi_dist (Fin.tail x) _ i).trans
        (BasedComplex.Geometry.pi_dist_le hr n (fun i ↦ g i.succ) (fun i ↦ h i.succ) σ.2 _ hx)

theorem torus.dist_center_le_of_mem (n : ℕ) {σ : (BasedComplex.torus m n).X} {x : Fin n → AddCircle L}
    (hx : x ∈ (BasedComplex.torus.geometry L m n).carrier σ) : dist x (BasedComplex.torus.center L m n σ) ≤ BasedComplex.mesh L m / 2 := by
  rw [← BasedComplex.torus.geometry_center]
  exact BasedComplex.Geometry.pi_dist_le (by linarith [mesh_pos L m]) n _
    (fun _ _ _ h ↦ BasedComplex.circle.dist_center_le_of_mem L m h) σ x hx

protected def torus.vertex : (n : ℕ) → (Fin n → Fin m) → (BasedComplex.torus m n).X
  | 0, _ => ()
  | n + 1, v => (.inl (v 0), BasedComplex.torus.vertex n (Fin.tail v))

omit [Fact (0 < L)] in
theorem torus.deg_vertex : (n : ℕ) → (v : Fin n → Fin m) → (BasedComplex.torus m n).deg (BasedComplex.torus.vertex m n v) = 0
  | 0, _ => rfl
  | n + 1, v => by
    change 0 + (BasedComplex.torus m n).deg (BasedComplex.torus.vertex m n (Fin.tail v)) = 0
    rw [BasedComplex.torus.deg_vertex n]

omit [Fact (0 < L)] in
theorem torus.center_vertex : (n : ℕ) → (v : Fin n → Fin m) →
    BasedComplex.torus.center L m n (BasedComplex.torus.vertex m n v) = fun i ↦ BasedComplex.circle.center L m (.inl (v i))
  | 0, _ => funext fun i ↦ i.elim0
  | n + 1, v => by
    change (Fin.cons _ (BasedComplex.torus.center L m n (BasedComplex.torus.vertex m n (Fin.tail v))) :
      Fin (n + 1) → AddCircle L) = _
    rw [BasedComplex.torus.center_vertex n]
    exact Fin.cons_self_tail (fun i ↦ BasedComplex.circle.center L m (.inl (v i)))

omit [Fact (0 < L)] in
theorem coe_mesh_mul_mod {k : ℕ} (hk : k ≤ m) :
    ((BasedComplex.mesh L m * (Fin.ofNat m k : ℕ) : ℝ) : AddCircle L) = ((BasedComplex.mesh L m * k : ℝ)) := by
  rw [Fin.val_ofNat]
  rcases hk.lt_or_eq with h | rfl
  · rw [Nat.mod_eq_of_lt h]
  · rw [Nat.mod_self, mesh_mul]; simp [AddCircle.coe_period]

theorem circle.exists_near (y : AddCircle L) :
    ∃ v : Fin m, dist y (BasedComplex.circle.center L m (.inl v)) ≤ BasedComplex.mesh L m / 2 := by
  have hη := mesh_pos L m
  obtain ⟨t, ⟨ht₀, htL⟩, rfl⟩ : ∃ t : ℝ, t ∈ Set.Ico 0 L ∧ (t : AddCircle L) = y :=
    ⟨_, by simpa using (AddCircle.equivIco L 0 y).2, (AddCircle.equivIco L 0).symm_apply_apply y⟩
  set s := t / BasedComplex.mesh L m
  have hs : t = s * BasedComplex.mesh L m := (div_mul_cancel₀ t hη.ne').symm
  have hs₀ : 0 ≤ s + 1 / 2 := by positivity
  set k := ⌊s + 1 / 2⌋₊
  have hk₁ : (k : ℝ) ≤ s + 1 / 2 := Nat.floor_le hs₀
  have hk₂ : s + 1 / 2 < k + 1 := Nat.lt_floor_add_one _
  have hkm : k ≤ m := by
    have : s < m := by
      rw [show s = t / BasedComplex.mesh L m from rfl, div_lt_iff₀ hη, mul_comm, mesh_mul]; exact htL
    exact Nat.lt_succ_iff.mp ((Nat.floor_lt hs₀).mpr (by push_cast; linarith))
  refine ⟨Fin.ofNat m k, ?_⟩
  change dist _ ((BasedComplex.mesh L m * (Fin.ofNat m k : ℕ) : ℝ) : AddCircle L) ≤ _
  rw [coe_mesh_mul_mod L m hkm]
  refine (dist_coe_le L _ _).trans ?_
  rw [abs_le, hs]
  constructor <;> nlinarith

theorem torus.exists_vertex_near (n : ℕ) (y : Fin n → AddCircle L) :
    ∃ σ, (BasedComplex.torus m n).deg σ = 0 ∧ dist y (BasedComplex.torus.center L m n σ) ≤ BasedComplex.mesh L m / 2 := by
  choose v hv using fun i ↦ BasedComplex.circle.exists_near L m (y i)
  refine ⟨BasedComplex.torus.vertex m n v, BasedComplex.torus.deg_vertex m n v, ?_⟩
  rw [BasedComplex.torus.center_vertex]
  exact (dist_pi_le_iff (by linarith [mesh_pos L m])).mpr hv

end Torus

section Sequences

variable {X : Type u} [PseudoEMetricSpace X] (n : ℕ) (m : ℕ → ℕ) [∀ i, NeZero (m i)]

theorem torus.le_mesh (k : ℕ) [NeZero k] :
    ENNReal.ofReal (BasedComplex.mesh L k / 2) ≤ ENNReal.ofReal (BasedComplex.mesh L k) :=
  ENNReal.ofReal_le_ofReal (by linarith [mesh_pos L k])

protected def torus.controlledSeq (hm : Tendsto m atTop atTop) (lab : (Fin n → AddCircle L) → X)
    (hlab : Continuous lab) : BasedComplex.ControlledSeq X where
  C i := BasedComplex.torus (m i) n
  label i := lab ∘ BasedComplex.torus.center L (m i) n
  tendsto_d := .of_uniformContinuous (CompactSpace.uniformContinuous_of_continuous hlab)
    (tendsto_zero_of_le (tendsto_ofReal_mesh L hm) fun i ↦
      (BasedComplex.torus.prop_d_le L (m i) n).trans (BasedComplex.torus.le_mesh L (m i)))

protected def torusCP.controlledSeq (hm : Tendsto m atTop atTop) (lab : (Fin n → AddCircle L) → X)
    (hlab : Continuous lab) : BasedComplex.ControlledSeq X where
  C i := BasedComplex.torusCP (m i) n
  label i := fun q ↦ lab (BasedComplex.torus.center L (m i) n q.1)
  tendsto_d := .of_uniformContinuous (lab := lab)
    (CompactSpace.uniformContinuous_of_continuous hlab)
    (a := fun i (q : (BasedComplex.torusCP (m i) n).X) ↦ BasedComplex.torus.center L (m i) n q.1)
    (b := fun i (q : (BasedComplex.torusCP (m i) n).X) ↦ BasedComplex.torus.center L (m i) n q.1)
    (tendsto_zero_of_le (tendsto_ofReal_mesh L hm) fun i ↦
      (BasedComplex.torusCP.prop_d_le L (m i) n).trans (BasedComplex.torus.le_mesh L (m i)))

protected def torusCP.controlledDuality (hm : Tendsto m atTop atTop) (lab : (Fin n → AddCircle L) → X)
    (hlab : Continuous lab) :
    BasedComplex.ControlledSeq.HtpyEquiv ((BasedComplex.torusCP.controlledSeq L n m hm lab hlab).dual (n + 4)
      fun i ↦ BasedComplex.torusCP.dimLE (m i) n) (BasedComplex.torusCP.controlledSeq L n m hm lab hlab) :=
  BasedComplex.ControlledSeq.HtpyEquiv.ofPropLE (fun i ↦ (BasedComplex.torusCP.duality (m i) n).toHtpyEquiv)
    (CompactSpace.uniformContinuous_of_continuous hlab)
    (a := fun i (q : (BasedComplex.torusCP (m i) n).X) ↦ BasedComplex.torus.center L (m i) n q.1)
    (b := fun i (q : (BasedComplex.torusCP (m i) n).X) ↦ BasedComplex.torus.center L (m i) n q.1) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (tendsto_zero_of_le (tendsto_ofReal_mesh L hm) fun i ↦ BasedComplex.torus.le_mesh L (m i))
    (tendsto_ofReal_mesh L hm) fun i ↦ BasedComplex.torusCP.propLE L (m i) n

theorem torusCP.controlledDuality_hom (hm : Tendsto m atTop atTop)
    (lab : (Fin n → AddCircle L) → X) (hlab : Continuous lab) (i : ℕ) :
    (BasedComplex.torusCP.controlledDuality L n m hm lab hlab).hom.f i = (BasedComplex.torusCP.duality (m i) n).hom :=
  rfl

end Sequences

section Lift

protected def liftHalf (x : AddCircle L) : ℝ := (AddCircle.equivIco L (-(L / 2)) x : ℝ)

theorem coe_liftHalf (x : AddCircle L) : ((BasedComplex.liftHalf L x : ℝ) : AddCircle L) = x := by
  conv_rhs => rw [← (AddCircle.equivIco L (-(L / 2))).symm_apply_apply x]
  rfl

theorem abs_liftHalf (x : AddCircle L) : |BasedComplex.liftHalf L x| = ‖x‖ := by
  have hL : (0 : ℝ) < L := Fact.out
  have h : BasedComplex.liftHalf L x ∈ Set.Ico (-(L / 2)) (-(L / 2) + L) := (AddCircle.equivIco L _ x).2
  conv_rhs => rw [← coe_liftHalf L x]
  refine ((AddCircle.norm_coe_eq_abs_iff L hL.ne').mpr ?_).symm
  rw [abs_of_pos hL, abs_le]
  exact ⟨h.1, by linarith [h.2]⟩

variable {n : ℕ}

protected def liftVec (x : Fin n → AddCircle L) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ BasedComplex.liftHalf L (x i)

theorem continuous_comp_liftVec {Z : Type*} [TopologicalSpace Z]
    {F : OnePoint (EuclideanSpace ℝ (Fin n)) → Z} (hF : Continuous F) {r : ℝ} (hr : r < L / 2)
    (hconst : ∀ v : EuclideanSpace ℝ (Fin n), r ≤ ‖v‖ → F v = F OnePoint.infty) :
    Continuous fun x ↦ F (BasedComplex.liftVec L x : EuclideanSpace ℝ (Fin n)) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  by_cases hx : ∀ i, x i ≠ ((-(L / 2) : ℝ) : AddCircle L)
  · have h₁ : ∀ i, ContinuousAt (fun y : Fin n → AddCircle L ↦ BasedComplex.liftHalf L (y i)) x := fun i ↦
      (continuous_subtype_val.continuousAt.comp (AddCircle.continuousAt_equivIco L _ (hx i))).comp
        (f := fun y : Fin n → AddCircle L ↦ y i) (continuous_apply i).continuousAt
    have h : ContinuousAt (BasedComplex.liftVec L) x :=
      (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.mpr h₁)
    exact hF.continuousAt.comp (OnePoint.continuous_coe.continuousAt.comp h)
  · push_neg at hx
    obtain ⟨i, hi⟩ := hx
    have hL : (0 : ℝ) < L := Fact.out
    have hnorm : ‖x i‖ = L / 2 := by
      rw [hi, (AddCircle.norm_coe_eq_abs_iff L hL.ne').mpr (by
        rw [abs_neg, abs_of_pos hL, abs_of_pos (by linarith)]), abs_neg,
        abs_of_pos (by linarith)]
    have hev : ∀ᶠ y in 𝓝 x, F (BasedComplex.liftVec L y : EuclideanSpace ℝ (Fin n)) = F OnePoint.infty := by
      filter_upwards [((continuous_apply i).tendsto x).eventually
        (Metric.ball_mem_nhds (x i) (show 0 < L / 2 - r by linarith))] with y hy
      refine hconst _ ?_
      have h₁ : r < ‖y i‖ := by
        have := norm_sub_norm_le (x i) (y i)
        rw [← dist_eq_norm, dist_comm] at this
        have hy' : dist (y i) (x i) < L / 2 - r := hy
        linarith
      have h₂ : ‖y i‖ ≤ ‖BasedComplex.liftVec L y‖ := by
        rw [← abs_liftHalf, ← Real.norm_eq_abs]
        exact PiLp.norm_apply_le (BasedComplex.liftVec L y) i
      linarith
    exact (continuousAt_const (y := F OnePoint.infty)).congr (hev.mono fun _ h ↦ h.symm)

end Lift

end BasedComplex

end HSFormal.Cubical

namespace HSFormal.FixedData

open HSFormal.Cubical HSFormal.Cubical.BasedComplex

protected instance : Fact (0 < (16 : ℝ)) := ⟨by norm_num⟩

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {M : Type*} [TopologicalSpace M] [AddAction ℤ_[p] M]
  [ContinuousVAdd ℤ_[p] M] [LocallyCompactSpace M] [FirstCountableTopology M] (d : HSFormal.FixedData p n M)

protected def torusLabel (x : Fin n → AddCircle (16 : ℝ)) : HSFormal.RoundSphere n := d.fhat (HSFormal.Cubical.BasedComplex.liftVec 16 x)

theorem continuous_torusLabel : Continuous d.torusLabel :=
  continuous_comp_liftVec 16 d.fhat.continuous (r := 2) (by norm_num) fun v hv ↦ by
    rw [d.fhat_coe, if_neg (not_lt.mpr hv)]; rfl

end HSFormal.FixedData
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop := OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.SphereSelfMapSurjective

def H2 : Prop := OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.SphereSelfMapSurjective → OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.PointwisePeriodicIsPeriodic → Nonempty OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.LowerLTheory → OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.PadicExclusion

theorem main : H1 → H2 → OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H2_R1.H2 := fun h1 h2 hMon hL ↦ h2 h1 hMon hL

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H2_R1_H2_R1
