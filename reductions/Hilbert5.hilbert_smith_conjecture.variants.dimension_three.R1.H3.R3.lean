import OMAReductions.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Idempotents.Biproducts
import Mathlib.CategoryTheory.Idempotents.HomologicalComplex
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.Opposite
import Mathlib.CategoryTheory.Quotient.Linear
import Mathlib.CategoryTheory.Quotient.Preadditive
import Mathlib.CategoryTheory.Retract
import Mathlib.Combinatorics.Quiver.Symmetric
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Piecewise

-- Formalization of the Hilbert-Smith conjecture for p-adic actions on topological manifolds
-- Based on adbrw/HS_proof (commit b75523f0036bc857f31620ee18af970151036311, Apache-2.0 / MIT)
-- Low-dimensional n<=1 & Type 0 descent credit: @Cameron-Lyons


section -- HSFormal.BalmerSchlichting.SplitCone
namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3

namespace HSFormal.HomotopyIdempotent

open CategoryTheory Category Limits Preadditive

universe v u

variable {P : Type u} [Category.{v} P] [Preadditive P]

lemma comm_succ {K L : ChainComplex P ℤ} {f g : K ⟶ L} (h : Homotopy f g) (m : ℤ) :
    f.f (m + 1) = (CategoryTheory.CategoryStruct.comp (K.d (m + 1) m) (h.hom m (m + 1))) +
      (CategoryTheory.CategoryStruct.comp (h.hom (m + 1) (m + 1 + 1)) (L.d (m + 1 + 1) (m + 1))) + g.f (m + 1) := by
  rw [h.comm (m + 1), dNext_eq _ (show (ComplexShape.down ℤ).Rel (m + 1) m from rfl),
    prevD_eq _ (show (ComplexShape.down ℤ).Rel (m + 1 + 1) (m + 1) from rfl)]

lemma nullHomotopicMap_f_succ {K L : ChainComplex P ℤ} (H : ∀ i j, K.X i ⟶ L.X j) (m : ℤ) :
    (Homotopy.nullHomotopicMap H).f (m + 1) =
      (CategoryTheory.CategoryStruct.comp (K.d (m + 1) m) (H m (m + 1))) + (CategoryTheory.CategoryStruct.comp (H (m + 1) (m + 1 + 1)) (L.d (m + 1 + 1) (m + 1))) :=
  Homotopy.nullHomotopicMap_f (show (ComplexShape.down ℤ).Rel (m + 1 + 1) (m + 1) from rfl)
    (show (ComplexShape.down ℤ).Rel (m + 1) m from rfl) H

private def Homotopy.congrSub {K L : ChainComplex P ℤ} {f g f' g' : K ⟶ L} (H : Homotopy f g)
    (w : f - g = f' - g') : Homotopy f' g' where
  hom := H.hom
  zero := H.zero
  comm i := by
    have h₁ := H.comm i
    have h₂ := congrArg (fun φ ↦ φ.f i) w
    simp only [HomologicalComplex.sub_f_apply] at h₂
    rw [← sub_eq_iff_eq_add] at h₁ ⊢
    rw [← h₂, h₁]

@[simp] lemma Homotopy.congrSub_hom.{_lu0, _lu1} : ∀ {P : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} P] [CategoryTheory.Preadditive.{_lu0, _lu1} P] {K L : ChainComplex.{_lu0, _lu1, 0} P ℤ} {f g f' g' : Quiver.Hom.{_lu0, max _lu1 _lu0} K L} (H : Homotopy.{_lu0, _lu1, 0} f g) (w : Eq.{_lu0 + 1} (HSub.hSub.{_lu0, _lu0, _lu0} f g) (HSub.hSub.{_lu0, _lu0, _lu0} f' g')) (i j : ℤ), Eq.{_lu0 + 1} (Homotopy.hom.{_lu0, _lu1, 0} (HSFormal.HomotopyIdempotent.Homotopy.congrSub.{_lu0, _lu1} H w) i j) (Homotopy.hom.{_lu0, _lu1, 0} H i j) := by intros; rfl
variable [HasBinaryBiproducts P]

private noncomputable abbrev splitCone (X : ChainComplex P ℤ) : ChainComplex P ℤ where
  X j := X.X j ⊞ X.X (j + 1)
  d i j := if h : i = j + 1 then (CategoryTheory.CategoryStruct.comp biprod.fst (CategoryTheory.CategoryStruct.comp ((X.XIsoOfEq h).hom) biprod.inr)) else 0
  shape i j hij := dif_neg fun h ↦ hij h.symm
  d_comp_d' i j k hij hjk := by
    rw [dif_pos hij.symm, dif_pos hjk.symm]
    simp

variable (X : ChainComplex P ℤ)

lemma splitCone_d (j : ℤ) :
    (splitCone X).d (j + 1) j = ((CategoryTheory.CategoryStruct.comp biprod.fst biprod.inr) : X.X (j + 1) ⊞ _ ⟶ X.X j ⊞ _) := by
  simp [splitCone]

protected noncomputable def splitCone.contraction : Homotopy (𝟙 (splitCone X)) 0 where
  hom i j := if h : j = i + 1 then
    ((CategoryTheory.CategoryStruct.comp biprod.snd (CategoryTheory.CategoryStruct.comp ((X.XIsoOfEq h.symm).hom) biprod.inl)) : X.X i ⊞ X.X (i + 1) ⟶ X.X j ⊞ _) else 0
  zero i j hij := dif_neg fun h ↦ hij h.symm
  comm i := by
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel (m + 1) m from rfl),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (m + 1 + 1) (m + 1) from rfl)]
    simp only [splitCone_d, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, id_comp, dite_true,
      HomologicalComplex.id_f, HomologicalComplex.zero_f, add_zero, assoc, biprod.inr_snd_assoc,
      biprod.inl_fst_assoc]
    exact biprod.total.symm

end HSFormal.HomotopyIdempotent

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3
end

section -- HSFormal.BoundedKaroubi
namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3

namespace HSFormal

open CategoryTheory Category Limits Idempotents

universe v u

variable (P : Type u) [Category.{v} P] [Preadditive P]

private def IsBoundedComplex {P : Type u} [Category.{v} P] [Preadditive P] (K : ChainComplex P ℤ) : Prop :=
  ∃ n : ℕ, ∀ i : ℤ, (n : ℤ) < |i| → IsZero (K.X i)

private def boundedProperty : ObjectProperty (HomotopyCategory P (ComplexShape.down ℤ)) :=
  fun K ↦ IsBoundedComplex K.as

private abbrev BoundedHomotopyCategory := (boundedProperty P).FullSubcategory

protected def BalmerSchlichting : Prop :=
  ∀ (P : Type u) [Category.{v} P] [Preadditive P] [HasFiniteBiproducts P]
    [IsIdempotentComplete P], IsIdempotentComplete (BoundedHomotopyCategory P)

variable {P}

theorem BoundedHomotopyCategory.strictIdempotent_splits [IsIdempotentComplete P]
    (X : BoundedHomotopyCategory P) (e : X.obj.as ⟶ X.obj.as) (he : (CategoryTheory.CategoryStruct.comp e e) = e) :
    ∃ (Y : BoundedHomotopyCategory P) (i : Y ⟶ X) (p : X ⟶ Y),
      (CategoryTheory.CategoryStruct.comp i p) = 𝟙 Y ∧ (CategoryTheory.CategoryStruct.comp p i) = ObjectProperty.homMk ((HomotopyCategory.quotient _ _).map e) := by
  obtain ⟨Y, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split _ e he
  obtain ⟨n, hn⟩ := X.property
  have hY : IsBoundedComplex Y := ⟨n, fun k hk ↦ by
    rw [IsZero.iff_id_eq_zero, ← HomologicalComplex.id_f, ← hip, HomologicalComplex.comp_f,
      (hn k hk).eq_of_src (p.f k) 0, comp_zero]⟩
  refine ⟨⟨(HomotopyCategory.quotient _ _).obj Y, hY⟩,
    ObjectProperty.homMk ((HomotopyCategory.quotient _ _).map i),
    ObjectProperty.homMk ((HomotopyCategory.quotient _ _).map p), ?_, ?_⟩
  · ext
    change (CategoryTheory.CategoryStruct.comp ((HomotopyCategory.quotient _ _).map i) ((HomotopyCategory.quotient _ _).map p)) = 𝟙 _
    rw [← Functor.map_comp, hip, CategoryTheory.Functor.map_id]
  · ext
    change (CategoryTheory.CategoryStruct.comp ((HomotopyCategory.quotient _ _).map p) ((HomotopyCategory.quotient _ _).map i)) =
      (HomotopyCategory.quotient _ _).map e
    rw [← Functor.map_comp, hpi]

end HSFormal

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3
end

section -- HSFormal.FiniteMatrixSupport
namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3

noncomputable section

namespace HSFormal

open Matrix
open scoped Classical

universe u v w r u' v'

variable {A : Type u} {B : Type v} {C : Type w} {R : Type r}

protected def MatrixSupportedBy [Zero R] (u : Matrix B A R) (support : B → A → Prop) : Prop :=
  ∀ b a, u b a ≠ 0 → support b a

theorem matrixSupportedBy_submatrix [Zero R] {A' : Type u'} {B' : Type v'}
    (u : Matrix B A R) (support : B → A → Prop)
    (f : A' → A) (g : B' → B) (hu : HSFormal.MatrixSupportedBy u support) :
    HSFormal.MatrixSupportedBy (u.submatrix g f) (fun b a ↦ support (g b) (f a)) := by
  intro b a hba
  exact hu (g b) (f a) hba

section Semiring

variable [NonUnitalNonAssocSemiring R]

theorem matrix_mul_entry_nonzero_witness [Fintype B]
    (u : Matrix B A R) (v : Matrix C B R) (c : C) (a : A)
    (hca : (v * u) c a ≠ 0) :
    ∃ b, v c b ≠ 0 ∧ u b a ≠ 0 := by
  have hsum : (∑ b, v c b * u b a) ≠ 0 := by
    simpa only [Matrix.mul_apply] using hca
  obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  exact ⟨b, left_ne_zero_of_mul hb, right_ne_zero_of_mul hb⟩

theorem matrixSupportedBy_mul [Fintype B]
    (u : Matrix B A R) (v : Matrix C B R)
    (supportU : B → A → Prop) (supportV : C → B → Prop)
    (hu : HSFormal.MatrixSupportedBy u supportU) (hv : HSFormal.MatrixSupportedBy v supportV) :
    HSFormal.MatrixSupportedBy (v * u)
      (fun c a ↦ ∃ b, supportV c b ∧ supportU b a) := by
  intro c a hca
  obtain ⟨b, hvb, huba⟩ := matrix_mul_entry_nonzero_witness u v c a hca
  exact ⟨b, hv c b hvb, hu b a huba⟩

theorem matrixSupportedBy_add
    (u v : Matrix B A R) (supportU supportV : B → A → Prop)
    (hu : HSFormal.MatrixSupportedBy u supportU) (hv : HSFormal.MatrixSupportedBy v supportV) :
    HSFormal.MatrixSupportedBy (u + v) (fun b a ↦ supportU b a ∨ supportV b a) := by
  intro b a hba
  change u b a + v b a ≠ 0 at hba
  by_cases hu0 : u b a = 0
  · right
    apply hv b a
    intro hv0
    exact hba (by simp [hu0, hv0])
  · exact Or.inl (hu b a hu0)

theorem matrix_mul_factors_through_rows [Fintype B]
    (u : Matrix B A R) (v : Matrix C B R) (rows : Set B)
    (hzero : ∀ b, b ∉ rows → ∀ a, u b a = 0) :
    v * u =
      v.submatrix id (Subtype.val : rows → B) *
      u.submatrix (Subtype.val : rows → B) id := by
  ext c a
  change (∑ b, v c b * u b a) = ∑ b : rows, v c b * u b a
  apply Finset.sum_congr_set rows
  · intro b hb
    rfl
  · intro b hb
    simp [hzero b hb a]

theorem matrix_mul_factors_through_supported_rows [Fintype B]
    (u : Matrix B A R) (v : Matrix C B R) (rows : Set B)
    (hu : HSFormal.MatrixSupportedBy u (fun b _ ↦ b ∈ rows)) :
    v * u =
      v.submatrix id (Subtype.val : rows → B) *
      u.submatrix (Subtype.val : rows → B) id := by
  apply matrix_mul_factors_through_rows u v rows
  intro b hb a
  by_contra hba
  exact hb (hu b a hba)

end Semiring

end HSFormal
end

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3
end

section -- HSFormal.GraphCorner
namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3

namespace HSFormal.GraphCorner

open CategoryTheory Category Limits Preadditive Opposite

noncomputable section

variable {𝒦 : Type*} [Category 𝒦]

section Duality

variable (𝔻 : 𝒦ᵒᵖ ⥤ 𝒦)

protected def dualMap {X Y : 𝒦} (f : X ⟶ Y) : 𝔻.obj (op Y) ⟶ 𝔻.obj (op X) := 𝔻.map f.op

@[simp]
lemma dualMap_comp {X Y Z : 𝒦} (f : X ⟶ Y) (g : Y ⟶ Z) :
    GraphCorner.dualMap 𝔻 ((CategoryTheory.CategoryStruct.comp f g)) = (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 g) (GraphCorner.dualMap 𝔻 f)) := by
  simp [GraphCorner.dualMap]

@[simp] lemma dualMap_comp_assoc.{_lu0, _lu1} : ∀ {𝒦 : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} 𝒦] (𝔻 : CategoryTheory.Functor.{_lu1, _lu1, _lu0, _lu0} (Opposite.{_lu0 + 1} 𝒦) 𝒦) {X Y Z : 𝒦} (f : Quiver.Hom.{_lu1, _lu0} X Y) (g : Quiver.Hom.{_lu1, _lu0} Y Z) {Z_1 : 𝒦} (h : Quiver.Hom.{_lu1, _lu0} (CategoryTheory.Functor.obj.{_lu1, _lu1, _lu0, _lu0} 𝔻 (Opposite.op.{_lu0 + 1} X)) Z_1), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.GraphCorner.dualMap.{_lu0, _lu1} 𝔻 (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} f g)) h) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.GraphCorner.dualMap.{_lu0, _lu1} 𝔻 g) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.GraphCorner.dualMap.{_lu0, _lu1} 𝔻 f) h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.GraphCorner.dualMap_comp.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma dualMap_id (X : 𝒦) : GraphCorner.dualMap 𝔻 (𝟙 X) = 𝟙 _ := by simp [GraphCorner.dualMap]

variable (ε : 𝔻.rightOp ⋙ 𝔻 ⟶ 𝟭 𝒦)

protected def transpose {X : 𝒦} (φ : 𝔻.obj (op X) ⟶ X) : 𝔻.obj (op X) ⟶ X := (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 φ) (ε.app X))

variable {𝔻}

lemma transpose_conj {X Y : 𝒦} (φ : 𝔻.obj (op X) ⟶ X) (f : X ⟶ Y) :
    GraphCorner.transpose 𝔻 ε ((CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 f) (CategoryTheory.CategoryStruct.comp φ f))) = (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 f) (CategoryTheory.CategoryStruct.comp (GraphCorner.transpose 𝔻 ε φ) f)) := by
  have h : (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 (GraphCorner.dualMap 𝔻 f)) (ε.app Y)) = (CategoryTheory.CategoryStruct.comp (ε.app X) f) := ε.naturality f
  simp only [GraphCorner.transpose, dualMap_comp, assoc, h]

variable (𝔻) [Preadditive 𝒦] [𝔻.Additive]

private def dualMapHom (X Y : 𝒦) : (X ⟶ Y) →+ (𝔻.obj (op Y) ⟶ 𝔻.obj (op X)) :=
  AddMonoidHom.mk' (GraphCorner.dualMap 𝔻) fun f g ↦ by simp [GraphCorner.dualMap]

@[simp]
lemma dualMap_add {X Y : 𝒦} (f g : X ⟶ Y) : GraphCorner.dualMap 𝔻 (f + g) = GraphCorner.dualMap 𝔻 f + GraphCorner.dualMap 𝔻 g :=
  map_add (dualMapHom 𝔻 X Y) f g

@[simp]
lemma dualMap_zero {X Y : 𝒦} : GraphCorner.dualMap 𝔻 (0 : X ⟶ Y) = 0 := map_zero (dualMapHom 𝔻 X Y)

@[simp]
lemma dualMap_sum {X Y : 𝒦} {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    GraphCorner.dualMap 𝔻 (∑ i ∈ s, f i) = ∑ i ∈ s, GraphCorner.dualMap 𝔻 (f i) :=
  map_sum (dualMapHom 𝔻 X Y) f s

variable {𝔻}

lemma transpose_sum {X : 𝒦} {ι : Type*} (s : Finset ι) (φ : ι → (𝔻.obj (op X) ⟶ X)) :
    GraphCorner.transpose 𝔻 ε (∑ i ∈ s, φ i) = ∑ i ∈ s, GraphCorner.transpose 𝔻 ε (φ i) := by
  simp [GraphCorner.transpose, sum_comp]

variable [Linear ℚ 𝒦]

@[simp]
lemma dualMap_smul {X Y : 𝒦} (c : ℚ) (f : X ⟶ Y) : GraphCorner.dualMap 𝔻 (c • f) = c • GraphCorner.dualMap 𝔻 f :=
  map_rat_smul (dualMapHom 𝔻 X Y) c f

@[simp]
lemma transpose_smul {X : 𝒦} (c : ℚ) (φ : 𝔻.obj (op X) ⟶ X) :
    GraphCorner.transpose 𝔻 ε (c • φ) = c • GraphCorner.transpose 𝔻 ε φ := by
  simp [GraphCorner.transpose]

end Duality

section Action

variable {G : Type} [Group G] {X : 𝒦} (A : G →* End X)

lemma act_comp (g h : G) : (CategoryTheory.CategoryStruct.comp (A g) (A h)) = A (h * g) := by
  rw [map_mul, End.mul_def]

lemma act_one : A 1 = 𝟙 X := by rw [map_one, End.one_def]

@[simp]
lemma act_inv_comp (g : G) : (CategoryTheory.CategoryStruct.comp (A g⁻¹) (A g)) = 𝟙 X := by
  rw [act_comp, mul_inv_cancel, act_one]

@[simp]
lemma act_comp_inv (g : G) : (CategoryTheory.CategoryStruct.comp (A g) (A g⁻¹)) = 𝟙 X := by
  rw [act_comp, inv_mul_cancel, act_one]

private def IsIsometryAction (𝔻 : 𝒦ᵒᵖ ⥤ 𝒦) (A : G →* End X) (φ : 𝔻.obj (op X) ⟶ X) : Prop :=
  ∀ g, (CategoryTheory.CategoryStruct.comp φ (A g)) = (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 (A g⁻¹)) φ)

end Action

protected abbrev order (G : Type) [Fintype G] : ℚ := Fintype.card G

lemma order_ne_zero {G : Type} [Fintype G] [Nonempty G] : GraphCorner.order G ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

section Graph

variable [Preadditive 𝒦] {G : Type} {X : 𝒦} [HasBiproduct fun _ : G ↦ X]

variable (G X) in

protected abbrev graph : 𝒦 := ⨁ fun _ : G ↦ X

lemma ι_π_graph [DecidableEq G] (a b : G) :
    (CategoryTheory.CategoryStruct.comp (biproduct.ι (fun _ : G ↦ X) b) (biproduct.π _ a)) = if b = a then 𝟙 X else 0 := by
  rw [biproduct.ι_π]
  split_ifs <;> simp

lemma ι_π_graph_assoc.{_lu0, _lu1} : ∀ {𝒦 : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} 𝒦] [CategoryTheory.Preadditive.{_lu1, _lu0} 𝒦] {G : Type} {X : 𝒦} [CategoryTheory.Limits.HasBiproduct.{0, _lu1, _lu0} fun (x : G) => X] [DecidableEq.{1} G] (a b : G) {Z : 𝒦} (h : Quiver.Hom.{_lu1, _lu0} X Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (CategoryTheory.Limits.biproduct.ι.{0, _lu1, _lu0} (fun (x : G) => X) b) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (CategoryTheory.Limits.biproduct.π.{0, _lu1, _lu0} (fun (x : G) => X) a) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (ite.{_lu1 + 1} (Eq.{1} b a) (CategoryTheory.CategoryStruct.id.{_lu1, _lu0} X) 0) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.GraphCorner.ι_π_graph.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
protected def sheetwise (f : X ⟶ X) : GraphCorner.graph G X ⟶ GraphCorner.graph G X := biproduct.map fun _ ↦ f

section GraphForm

variable (𝔻 : 𝒦ᵒᵖ ⥤ 𝒦) (φ : 𝔻.obj (op X) ⟶ X) [Fintype G]

protected def graphForm : 𝔻.obj (op (GraphCorner.graph G X)) ⟶ GraphCorner.graph G X :=
  ∑ g, (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 (biproduct.ι (fun _ : G ↦ X) g)) (CategoryTheory.CategoryStruct.comp φ (biproduct.ι (fun _ : G ↦ X) g)))

@[simp]
lemma graphForm_π (a : G) :
    (CategoryTheory.CategoryStruct.comp (GraphCorner.graphForm 𝔻 φ) (biproduct.π (fun _ : G ↦ X) a)) =
      (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 (biproduct.ι (fun _ : G ↦ X) a)) φ) := by
  classical
  simp only [GraphCorner.graphForm, sum_comp, assoc, ι_π_graph, comp_ite, comp_id, comp_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

variable [𝔻.Additive]

lemma dual_graph_hom_ext {Z : 𝒦} {f f' : 𝔻.obj (op (GraphCorner.graph G X)) ⟶ Z}
    (h : ∀ b, (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 (biproduct.π (fun _ : G ↦ X) b)) f) =
      (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 (biproduct.π (fun _ : G ↦ X) b)) f')) : f = f' := by
  have hid : ∑ b, (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 (biproduct.ι (fun _ : G ↦ X) b)) (GraphCorner.dualMap 𝔻 (biproduct.π (fun _ : G ↦ X) b))) = 𝟙 _ := by
    simp_rw [← dualMap_comp]
    rw [← dualMap_sum, biproduct.total, dualMap_id]
  rw [← id_comp f, ← id_comp f', ← hid]
  simp only [sum_comp, assoc, h]

omit [Fintype G] in
lemma dualMap_π_comp_dualMap_ι [DecidableEq G] (a b : G) :
    (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 (biproduct.π (fun _ : G ↦ X) b)) (GraphCorner.dualMap 𝔻 (biproduct.ι (fun _ : G ↦ X) a))) =
      if a = b then 𝟙 _ else 0 := by
  rw [← dualMap_comp, ι_π_graph]
  split_ifs <;> simp

lemma dualMap_π_comp_dualMap_ι_assoc.{_lu0, _lu1} : ∀ {𝒦 : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} 𝒦] [CategoryTheory.Preadditive.{_lu1, _lu0} 𝒦] {G : Type} {X : 𝒦} [CategoryTheory.Limits.HasBiproduct.{0, _lu1, _lu0} fun (x : G) => X] (𝔻 : CategoryTheory.Functor.{_lu1, _lu1, _lu0, _lu0} (Opposite.{_lu0 + 1} 𝒦) 𝒦) [CategoryTheory.Functor.Additive.{_lu1, _lu0, _lu1, _lu0} 𝔻] [DecidableEq.{1} G] (a b : G) {Z : 𝒦} (h : Quiver.Hom.{_lu1, _lu0} (CategoryTheory.Functor.obj.{_lu1, _lu1, _lu0, _lu0} 𝔻 (Opposite.op.{_lu0 + 1} X)) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.GraphCorner.dualMap.{_lu0, _lu1} 𝔻 (CategoryTheory.Limits.biproduct.π.{0, _lu1, _lu0} (fun (x : G) => X) b)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.GraphCorner.dualMap.{_lu0, _lu1} 𝔻 (CategoryTheory.Limits.biproduct.ι.{0, _lu1, _lu0} (fun (x : G) => X) a)) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (ite.{_lu1 + 1} (Eq.{1} a b) (CategoryTheory.CategoryStruct.id.{_lu1, _lu0} (CategoryTheory.Functor.obj.{_lu1, _lu1, _lu0, _lu0} 𝔻 (Opposite.op.{_lu0 + 1} X))) 0) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.GraphCorner.dualMap_π_comp_dualMap_ι.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma dualMap_π_graphForm (b : G) :
    (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 (biproduct.π (fun _ : G ↦ X) b)) (GraphCorner.graphForm 𝔻 φ)) =
      (CategoryTheory.CategoryStruct.comp φ (biproduct.ι (fun _ : G ↦ X) b)) := by
  classical
  simp only [GraphCorner.graphForm, comp_sum, dualMap_π_comp_dualMap_ι_assoc, ite_comp, id_comp, zero_comp,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

@[simp] lemma dualMap_π_graphForm_assoc.{_lu0, _lu1} : ∀ {𝒦 : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} 𝒦] [CategoryTheory.Preadditive.{_lu1, _lu0} 𝒦] {G : Type} {X : 𝒦} [CategoryTheory.Limits.HasBiproduct.{0, _lu1, _lu0} fun (x : G) => X] (𝔻 : CategoryTheory.Functor.{_lu1, _lu1, _lu0, _lu0} (Opposite.{_lu0 + 1} 𝒦) 𝒦) (φ : Quiver.Hom.{_lu1, _lu0} (CategoryTheory.Functor.obj.{_lu1, _lu1, _lu0, _lu0} 𝔻 (Opposite.op.{_lu0 + 1} X)) X) [Fintype.{0} G] [CategoryTheory.Functor.Additive.{_lu1, _lu0, _lu1, _lu0} 𝔻] (b : G) {Z : 𝒦} (h : Quiver.Hom.{_lu1, _lu0} (HSFormal.GraphCorner.graph.{_lu0, _lu1} G X) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.GraphCorner.dualMap.{_lu0, _lu1} 𝔻 (CategoryTheory.Limits.biproduct.π.{0, _lu1, _lu0} (fun (x : G) => X) b)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.GraphCorner.graphForm.{_lu0, _lu1} 𝔻 φ) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} φ (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (CategoryTheory.Limits.biproduct.ι.{0, _lu1, _lu0} (fun (x : G) => X) b) h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.GraphCorner.dualMap_π_graphForm.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
protected instance [IsIso φ] : IsIso (GraphCorner.graphForm (G := G) 𝔻 φ) := by
  classical
  refine ⟨∑ g, (CategoryTheory.CategoryStruct.comp (biproduct.π (fun _ : G ↦ X) g) (CategoryTheory.CategoryStruct.comp (inv φ) (GraphCorner.dualMap 𝔻 (biproduct.π _ g)))), ?_, ?_⟩
  · apply dual_graph_hom_ext 𝔻
    intro b
    simp only [dualMap_π_graphForm_assoc, comp_sum, ι_π_graph_assoc, ite_comp, id_comp, zero_comp,
      comp_ite, comp_zero, IsIso.hom_inv_id_assoc, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      comp_id]
  · ext a b
    simp only [sum_comp, assoc, graphForm_π, comp_sum, dualMap_π_comp_dualMap_ι_assoc, ite_comp,
      id_comp, zero_comp, comp_ite, comp_zero, IsIso.inv_hom_id, comp_id, ι_π_graph]
    simp [Finset.sum_ite_eq, eq_comm]

theorem transpose_graphForm (ε : 𝔻.rightOp ⋙ 𝔻 ⟶ 𝟭 𝒦) :
    GraphCorner.transpose 𝔻 ε (GraphCorner.graphForm (G := G) 𝔻 φ) = GraphCorner.graphForm 𝔻 (GraphCorner.transpose 𝔻 ε φ) := by
  simp only [GraphCorner.graphForm, transpose_sum, transpose_conj]

end GraphForm

variable [Group G]

private def rightTranslation (g : G) : GraphCorner.graph G X ⟶ GraphCorner.graph G X :=
  biproduct.desc fun b ↦ biproduct.ι (fun _ : G ↦ X) (b * g)

private def leftTranslation (g : G) : GraphCorner.graph G X ⟶ GraphCorner.graph G X :=
  biproduct.desc fun b ↦ biproduct.ι (fun _ : G ↦ X) (g * b)

section Families

variable (A : G → End X)

protected def graphRow : GraphCorner.graph G X ⟶ X := biproduct.desc fun b ↦ A b

omit [Group G] in
@[simp]
lemma ι_graphRow (b : G) : (CategoryTheory.CategoryStruct.comp (biproduct.ι _ b) (GraphCorner.graphRow A)) = A b := by
  simp [GraphCorner.graphRow]

@[simp] lemma ι_graphRow_assoc.{_lu0, _lu1} : ∀ {𝒦 : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} 𝒦] [CategoryTheory.Preadditive.{_lu1, _lu0} 𝒦] {G : Type} {X : 𝒦} [CategoryTheory.Limits.HasBiproduct.{0, _lu1, _lu0} fun (x : G) => X] (A : G → CategoryTheory.End.{_lu1, _lu0} X) (b : G) {Z : 𝒦} (h : Quiver.Hom.{_lu1, _lu0} X Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (CategoryTheory.Limits.biproduct.ι.{0, _lu1, _lu0} (fun (x : G) => X) b) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.GraphCorner.graphRow.{_lu0, _lu1} A) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (A b) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.GraphCorner.ι_graphRow.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
variable [Fintype G] [Linear ℚ 𝒦]

protected def graphIdem : GraphCorner.graph G X ⟶ GraphCorner.graph G X :=
  (GraphCorner.order G)⁻¹ • ∑ g, (CategoryTheory.CategoryStruct.comp (GraphCorner.sheetwise (A g)) (rightTranslation g⁻¹))

protected def graphCol : X ⟶ GraphCorner.graph G X := (GraphCorner.order G)⁻¹ • biproduct.lift fun a ↦ A a⁻¹

@[simp]
lemma graphCol_π (a : G) : (CategoryTheory.CategoryStruct.comp (GraphCorner.graphCol A) (biproduct.π _ a)) = (GraphCorner.order G)⁻¹ • A a⁻¹ := by
  simp [GraphCorner.graphCol]

@[simp] lemma graphCol_π_assoc.{_lu0, _lu1} : ∀ {𝒦 : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} 𝒦] [CategoryTheory.Preadditive.{_lu1, _lu0} 𝒦] {G : Type} {X : 𝒦} [CategoryTheory.Limits.HasBiproduct.{0, _lu1, _lu0} fun (x : G) => X] [Group.{0} G] (A : G → CategoryTheory.End.{_lu1, _lu0} X) [Fintype.{0} G] [CategoryTheory.Linear.{0, _lu1, _lu0} ℚ 𝒦] (a : G) {Z : 𝒦} (h : Quiver.Hom.{_lu1, _lu0} X Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.GraphCorner.graphCol.{_lu0, _lu1} A) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (CategoryTheory.Limits.biproduct.π.{0, _lu1, _lu0} (fun (x : G) => X) a) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSMul.hSMul.{0, _lu1, _lu1} (Inv.inv.{0} (HSFormal.GraphCorner.order G)) (A (Inv.inv.{0} a))) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.GraphCorner.graphCol_π.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
theorem ι_graphIdem_π (a b : G) :
    (CategoryTheory.CategoryStruct.comp (biproduct.ι _ b) (CategoryTheory.CategoryStruct.comp (GraphCorner.graphIdem A) (biproduct.π _ a))) = (GraphCorner.order G)⁻¹ • A (a⁻¹ * b) := by
  classical
  simp only [GraphCorner.graphIdem, GraphCorner.sheetwise, rightTranslation, Linear.comp_smul, Linear.smul_comp,
    sum_comp, comp_sum, assoc, biproduct.ι_map_assoc, biproduct.ι_desc_assoc, ι_π_graph]
  rw [Finset.sum_eq_single (a⁻¹ * b)]
  · simp
  · intro g _ hg
    rw [if_neg, comp_zero]
    rintro rfl
    exact hg (by simp [mul_assoc])
  · simp

section Map

variable {𝒦' : Type*} [Category 𝒦'] [Preadditive 𝒦'] [Linear ℚ 𝒦'] (F : 𝒦 ⥤ 𝒦') [F.Additive]
  [HasBiproduct fun _ : G ↦ F.obj X]

private def graphMapIso : F.obj (GraphCorner.graph G X) ≅ GraphCorner.graph G (F.obj X) where
  hom := biproduct.lift fun g ↦ F.map (biproduct.π (fun _ : G ↦ X) g)
  inv := biproduct.desc fun g ↦ F.map (biproduct.ι (fun _ : G ↦ X) g)
  hom_inv_id := by
    rw [biproduct.lift_desc]
    simp_rw [← F.map_comp]
    rw [← F.map_sum, biproduct.total, F.map_id]
  inv_hom_id := by
    classical
    ext a b
    simp only [biproduct.ι_desc_assoc, assoc, biproduct.lift_π, ← F.map_comp, ι_π_graph, id_comp]
    split_ifs <;> simp

@[simp] lemma graphMapIso_hom.{_lu0, _lu1, _lu2, _lu3} : ∀ {𝒦 : Type _lu0} [CategoryTheory.Category.{_lu2, _lu0} 𝒦] [CategoryTheory.Preadditive.{_lu2, _lu0} 𝒦] {G : Type} {X : 𝒦} [CategoryTheory.Limits.HasBiproduct.{0, _lu2, _lu0} fun (x : G) => X] [Fintype.{0} G] {𝒦' : Type _lu1} [CategoryTheory.Category.{_lu3, _lu1} 𝒦'] [CategoryTheory.Preadditive.{_lu3, _lu1} 𝒦'] (F : CategoryTheory.Functor.{_lu2, _lu3, _lu0, _lu1} 𝒦 𝒦') [CategoryTheory.Functor.Additive.{_lu2, _lu0, _lu3, _lu1} F] [CategoryTheory.Limits.HasBiproduct.{0, _lu3, _lu1} fun (x : G) => CategoryTheory.Functor.obj.{_lu2, _lu3, _lu0, _lu1} F X], Eq.{_lu3 + 1} (CategoryTheory.Iso.hom.{_lu3, _lu1} (HSFormal.GraphCorner.graphMapIso.{_lu0, _lu1, _lu2, _lu3} F)) (CategoryTheory.Limits.biproduct.lift.{0, _lu3, _lu1} fun (g : G) => CategoryTheory.Functor.map.{_lu2, _lu3, _lu0, _lu1} F (CategoryTheory.Limits.biproduct.π.{0, _lu2, _lu0} (fun (x : G) => X) g)) := by intros; rfl
@[simp] lemma graphMapIso_inv.{_lu0, _lu1, _lu2, _lu3} : ∀ {𝒦 : Type _lu0} [CategoryTheory.Category.{_lu2, _lu0} 𝒦] [CategoryTheory.Preadditive.{_lu2, _lu0} 𝒦] {G : Type} {X : 𝒦} [CategoryTheory.Limits.HasBiproduct.{0, _lu2, _lu0} fun (x : G) => X] [Fintype.{0} G] {𝒦' : Type _lu1} [CategoryTheory.Category.{_lu3, _lu1} 𝒦'] [CategoryTheory.Preadditive.{_lu3, _lu1} 𝒦'] (F : CategoryTheory.Functor.{_lu2, _lu3, _lu0, _lu1} 𝒦 𝒦') [CategoryTheory.Functor.Additive.{_lu2, _lu0, _lu3, _lu1} F] [CategoryTheory.Limits.HasBiproduct.{0, _lu3, _lu1} fun (x : G) => CategoryTheory.Functor.obj.{_lu2, _lu3, _lu0, _lu1} F X], Eq.{_lu3 + 1} (CategoryTheory.Iso.inv.{_lu3, _lu1} (HSFormal.GraphCorner.graphMapIso.{_lu0, _lu1, _lu2, _lu3} F)) (CategoryTheory.Limits.biproduct.desc.{0, _lu3, _lu1} fun (g : G) => CategoryTheory.Functor.map.{_lu2, _lu3, _lu0, _lu1} F (CategoryTheory.Limits.biproduct.ι.{0, _lu2, _lu0} (fun (x : G) => X) g)) := by intros; rfl
theorem map_graphIdem [F.Linear ℚ] :
    F.map (GraphCorner.graphIdem A) =
      (CategoryTheory.CategoryStruct.comp ((graphMapIso F).hom) (CategoryTheory.CategoryStruct.comp (GraphCorner.graphIdem (fun g ↦ F.map (A g))) ((graphMapIso F).inv))) := by
  rw [← cancel_epi (graphMapIso F).inv, ← cancel_mono (graphMapIso F).hom]
  simp only [Iso.inv_hom_id_assoc, assoc, Iso.inv_hom_id, comp_id]
  ext b a
  simp only [graphMapIso_inv, graphMapIso_hom, biproduct.ι_desc_assoc, assoc, biproduct.lift_π,
    ← F.map_comp, ι_graphIdem_π, F.map_smul]

end Map

end Families

variable (A : G →* End X) [Fintype G] [Linear ℚ 𝒦]

theorem graphRow_comp_graphCol : (CategoryTheory.CategoryStruct.comp (GraphCorner.graphRow A) (GraphCorner.graphCol A)) = GraphCorner.graphIdem A := by
  ext b a
  rw [ι_graphIdem_π, assoc, ι_graphRow_assoc, graphCol_π, Linear.comp_smul, act_comp]

lemma graphRow_comp_graphCol_assoc.{_lu0, _lu1} : ∀ {𝒦 : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} 𝒦] [CategoryTheory.Preadditive.{_lu1, _lu0} 𝒦] {G : Type} {X : 𝒦} [CategoryTheory.Limits.HasBiproduct.{0, _lu1, _lu0} fun (x : G) => X] [Group.{0} G] (A : MonoidHom.{0, _lu1} G (CategoryTheory.End.{_lu1, _lu0} X)) [Fintype.{0} G] [CategoryTheory.Linear.{0, _lu1, _lu0} ℚ 𝒦] {Z : 𝒦} (h : Quiver.Hom.{_lu1, _lu0} (HSFormal.GraphCorner.graph.{_lu0, _lu1} G X) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.GraphCorner.graphRow.{_lu0, _lu1} ⇑A) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.GraphCorner.graphCol.{_lu0, _lu1} ⇑A) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.GraphCorner.graphIdem.{_lu0, _lu1} ⇑A) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.GraphCorner.graphRow_comp_graphCol.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
theorem graphCol_comp_graphRow : (CategoryTheory.CategoryStruct.comp (GraphCorner.graphCol A) (GraphCorner.graphRow A)) = 𝟙 X := by
  rw [GraphCorner.graphCol, GraphCorner.graphRow, Linear.smul_comp, biproduct.lift_desc]
  simp only [act_inv_comp, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℚ,
    smul_smul]
  rw [inv_mul_cancel₀ order_ne_zero, one_smul]

@[simp] lemma graphCol_comp_graphRow_assoc.{_lu0, _lu1} : ∀ {𝒦 : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} 𝒦] [CategoryTheory.Preadditive.{_lu1, _lu0} 𝒦] {G : Type} {X : 𝒦} [CategoryTheory.Limits.HasBiproduct.{0, _lu1, _lu0} fun (x : G) => X] [Group.{0} G] (A : MonoidHom.{0, _lu1} G (CategoryTheory.End.{_lu1, _lu0} X)) [Fintype.{0} G] [CategoryTheory.Linear.{0, _lu1, _lu0} ℚ 𝒦] {Z : 𝒦} (h : Quiver.Hom.{_lu1, _lu0} X Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.GraphCorner.graphCol.{_lu0, _lu1} ⇑A) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.GraphCorner.graphRow.{_lu0, _lu1} ⇑A) h)) h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.GraphCorner.graphCol_comp_graphRow.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
theorem graphIdem_comp_graphIdem : (CategoryTheory.CategoryStruct.comp (GraphCorner.graphIdem A) (GraphCorner.graphIdem A)) = GraphCorner.graphIdem A := by
  rw [← graphRow_comp_graphCol, assoc, graphCol_comp_graphRow_assoc]

@[simp] lemma graphIdem_comp_graphIdem_assoc.{_lu0, _lu1} : ∀ {𝒦 : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} 𝒦] [CategoryTheory.Preadditive.{_lu1, _lu0} 𝒦] {G : Type} {X : 𝒦} [CategoryTheory.Limits.HasBiproduct.{0, _lu1, _lu0} fun (x : G) => X] [Group.{0} G] (A : MonoidHom.{0, _lu1} G (CategoryTheory.End.{_lu1, _lu0} X)) [Fintype.{0} G] [CategoryTheory.Linear.{0, _lu1, _lu0} ℚ 𝒦] {Z : 𝒦} (h : Quiver.Hom.{_lu1, _lu0} (HSFormal.GraphCorner.graph.{_lu0, _lu1} G X) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.GraphCorner.graphIdem.{_lu0, _lu1} ⇑A) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.GraphCorner.graphIdem.{_lu0, _lu1} ⇑A) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.GraphCorner.graphIdem.{_lu0, _lu1} ⇑A) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.GraphCorner.graphIdem_comp_graphIdem.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
theorem graphIdem_comp_graphRow : (CategoryTheory.CategoryStruct.comp (GraphCorner.graphIdem A) (GraphCorner.graphRow A)) = GraphCorner.graphRow A := by
  rw [← graphRow_comp_graphCol, assoc, graphCol_comp_graphRow, comp_id]

@[simp]
theorem graphCol_comp_graphIdem : (CategoryTheory.CategoryStruct.comp (GraphCorner.graphCol A) (GraphCorner.graphIdem A)) = GraphCorner.graphCol A := by
  rw [← graphRow_comp_graphCol, graphCol_comp_graphRow_assoc]

@[simp] lemma graphCol_comp_graphIdem_assoc.{_lu0, _lu1} : ∀ {𝒦 : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} 𝒦] [CategoryTheory.Preadditive.{_lu1, _lu0} 𝒦] {G : Type} {X : 𝒦} [CategoryTheory.Limits.HasBiproduct.{0, _lu1, _lu0} fun (x : G) => X] [Group.{0} G] (A : MonoidHom.{0, _lu1} G (CategoryTheory.End.{_lu1, _lu0} X)) [Fintype.{0} G] [CategoryTheory.Linear.{0, _lu1, _lu0} ℚ 𝒦] {Z : 𝒦} (h : Quiver.Hom.{_lu1, _lu0} (HSFormal.GraphCorner.graph.{_lu0, _lu1} G X) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.GraphCorner.graphCol.{_lu0, _lu1} ⇑A) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.GraphCorner.graphIdem.{_lu0, _lu1} ⇑A) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.GraphCorner.graphCol.{_lu0, _lu1} ⇑A) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.GraphCorner.graphCol_comp_graphIdem.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
theorem ι_one_comp_graphIdem : (CategoryTheory.CategoryStruct.comp (biproduct.ι _ 1) (GraphCorner.graphIdem A)) = GraphCorner.graphCol A := by
  rw [← graphRow_comp_graphCol, ι_graphRow_assoc, act_one, id_comp]

theorem order_smul_graphIdem_comp_π_one :
    GraphCorner.order G • ((CategoryTheory.CategoryStruct.comp (GraphCorner.graphIdem A) (biproduct.π _ 1))) = GraphCorner.graphRow A := by
  rw [← graphRow_comp_graphCol, assoc, graphCol_π, inv_one, act_one, Linear.comp_smul, comp_id,
    smul_smul, mul_inv_cancel₀ order_ne_zero, one_smul]

private def graphRetract : Retract X (GraphCorner.graph G X) where
  i := GraphCorner.graphCol A
  r := GraphCorner.graphRow A

@[simp] lemma graphRetract_i.{_lu0, _lu1} : ∀ {𝒦 : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} 𝒦] [CategoryTheory.Preadditive.{_lu1, _lu0} 𝒦] {G : Type} {X : 𝒦} [CategoryTheory.Limits.HasBiproduct.{0, _lu1, _lu0} fun (x : G) => X] [Group.{0} G] (A : MonoidHom.{0, _lu1} G (CategoryTheory.End.{_lu1, _lu0} X)) [Fintype.{0} G] [CategoryTheory.Linear.{0, _lu1, _lu0} ℚ 𝒦], Eq.{_lu1 + 1} (CategoryTheory.Retract.i.{_lu1, _lu0} (HSFormal.GraphCorner.graphRetract.{_lu0, _lu1} A)) (HSFormal.GraphCorner.graphCol.{_lu0, _lu1} ⇑A) := by intros; rfl
@[simp] lemma graphRetract_r.{_lu0, _lu1} : ∀ {𝒦 : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} 𝒦] [CategoryTheory.Preadditive.{_lu1, _lu0} 𝒦] {G : Type} {X : 𝒦} [CategoryTheory.Limits.HasBiproduct.{0, _lu1, _lu0} fun (x : G) => X] [Group.{0} G] (A : MonoidHom.{0, _lu1} G (CategoryTheory.End.{_lu1, _lu0} X)) [Fintype.{0} G] [CategoryTheory.Linear.{0, _lu1, _lu0} ℚ 𝒦], Eq.{_lu1 + 1} (CategoryTheory.Retract.r.{_lu1, _lu0} (HSFormal.GraphCorner.graphRetract.{_lu0, _lu1} A)) (HSFormal.GraphCorner.graphRow.{_lu0, _lu1} ⇑A) := by intros; rfl
omit [Fintype G] [Linear ℚ 𝒦] in

theorem leftTranslation_comp_graphRow (g : G) :
    (CategoryTheory.CategoryStruct.comp (leftTranslation g) (GraphCorner.graphRow A)) = (CategoryTheory.CategoryStruct.comp (GraphCorner.graphRow A) (A g)) := by
  ext b
  simp only [leftTranslation, biproduct.ι_desc_assoc, ι_graphRow, ι_graphRow_assoc, act_comp]

lemma leftTranslation_comp_graphRow_assoc.{_lu0, _lu1} : ∀ {𝒦 : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} 𝒦] [CategoryTheory.Preadditive.{_lu1, _lu0} 𝒦] {G : Type} {X : 𝒦} [CategoryTheory.Limits.HasBiproduct.{0, _lu1, _lu0} fun (x : G) => X] [Group.{0} G] (A : MonoidHom.{0, _lu1} G (CategoryTheory.End.{_lu1, _lu0} X)) (g : G) {Z : 𝒦} (h : Quiver.Hom.{_lu1, _lu0} X Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.GraphCorner.leftTranslation.{_lu0, _lu1} g) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.GraphCorner.graphRow.{_lu0, _lu1} ⇑A) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.GraphCorner.graphRow.{_lu0, _lu1} ⇑A) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (A g) h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.GraphCorner.leftTranslation_comp_graphRow.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
theorem graphCol_comp_leftTranslation (g : G) :
    (CategoryTheory.CategoryStruct.comp (GraphCorner.graphCol A) (leftTranslation g)) = (CategoryTheory.CategoryStruct.comp (A g) (GraphCorner.graphCol A)) := by
  classical
  ext a
  simp only [GraphCorner.graphCol, leftTranslation, Linear.smul_comp, assoc, Linear.comp_smul,
    biproduct.lift_desc_assoc, sum_comp, biproduct.lift_π, ι_π_graph]
  rw [Finset.sum_eq_single (g⁻¹ * a), if_pos (by simp), comp_id, act_comp]
  · simp
  · intro b _ hb
    rw [if_neg, comp_zero]
    rintro rfl
    exact hb (by simp)
  · simp

theorem leftTranslation_comp_graphIdem (g : G) :
    (CategoryTheory.CategoryStruct.comp (leftTranslation g) (GraphCorner.graphIdem A)) = (CategoryTheory.CategoryStruct.comp (GraphCorner.graphIdem A) (leftTranslation g)) := by
  rw [← graphRow_comp_graphCol, leftTranslation_comp_graphRow_assoc, assoc,
    graphCol_comp_leftTranslation]

section Isometry

variable {𝔻 : 𝒦ᵒᵖ ⥤ 𝒦} {φ : 𝔻.obj (op X) ⟶ X} (hφ : IsIsometryAction 𝔻 A φ)
include hφ

theorem graphForm_comp_graphRow [𝔻.Additive] :
    (CategoryTheory.CategoryStruct.comp (GraphCorner.graphForm 𝔻 φ) (GraphCorner.graphRow A)) = GraphCorner.order G • ((CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 (GraphCorner.graphCol A)) φ)) := by
  apply dual_graph_hom_ext 𝔻
  intro b
  rw [dualMap_π_graphForm_assoc, ι_graphRow, Linear.comp_smul, ← dualMap_comp_assoc, graphCol_π,
    dualMap_smul, Linear.smul_comp, smul_smul, mul_inv_cancel₀ order_ne_zero, one_smul, hφ]

theorem dualMap_graphRow_comp_graphForm :
    (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 (GraphCorner.graphRow A)) (GraphCorner.graphForm 𝔻 φ)) = GraphCorner.order G • ((CategoryTheory.CategoryStruct.comp φ (GraphCorner.graphCol A))) := by
  ext a
  rw [assoc, graphForm_π, ← dualMap_comp_assoc, ι_graphRow, Linear.smul_comp, assoc, graphCol_π,
    Linear.comp_smul, smul_smul, mul_inv_cancel₀ order_ne_zero, one_smul, hφ, inv_inv]

theorem graphForm_comp_graphIdem [𝔻.Additive] :
    (CategoryTheory.CategoryStruct.comp (GraphCorner.graphForm 𝔻 φ) (GraphCorner.graphIdem A)) = (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 (GraphCorner.graphIdem A)) (GraphCorner.graphForm 𝔻 φ)) := by
  rw [← graphRow_comp_graphCol, dualMap_comp, assoc, dualMap_graphRow_comp_graphForm A hφ,
    ← assoc, graphForm_comp_graphRow A hφ, Linear.smul_comp, Linear.comp_smul, assoc]

theorem graphRow_isometry :
    (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 (GraphCorner.graphRow A)) (CategoryTheory.CategoryStruct.comp (GraphCorner.graphForm 𝔻 φ) (GraphCorner.graphRow A))) = GraphCorner.order G • φ := by
  rw [← assoc, dualMap_graphRow_comp_graphForm A hφ, Linear.smul_comp, assoc,
    graphCol_comp_graphRow, comp_id]

end Isometry

end Graph

theorem retract_comp_retract {C D D' : 𝒦} (R : Retract D C) (R' : Retract D' C)
    (h : (CategoryTheory.CategoryStruct.comp R.r R.i) = (CategoryTheory.CategoryStruct.comp R'.r R'.i)) : (CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp R.i R'.r)) ((CategoryTheory.CategoryStruct.comp R'.i R.r))) = 𝟙 D := by
  rw [assoc, ← assoc R'.r, ← h, assoc, R.retract_assoc, R.retract]

section Corner

variable [Preadditive 𝒦] [Linear ℚ 𝒦] (𝔻 : 𝒦ᵒᵖ ⥤ 𝒦) (q : ℚ) {C D : 𝒦}
  (Φ : 𝔻.obj (op C) ⟶ C) (R : Retract D C)

private def cornerForm : 𝔻.obj (op D) ⟶ D := q⁻¹ • ((CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 R.r) (CategoryTheory.CategoryStruct.comp Φ R.r)))

private def cornerInv [IsIso Φ] : D ⟶ 𝔻.obj (op D) := q • ((CategoryTheory.CategoryStruct.comp R.i (CategoryTheory.CategoryStruct.comp (inv Φ) (GraphCorner.dualMap 𝔻 R.i))))

variable {𝔻 q Φ R}

section Poincare

variable [IsIso Φ] (hq : q ≠ 0) (hΦ : (CategoryTheory.CategoryStruct.comp Φ ((CategoryTheory.CategoryStruct.comp R.r R.i))) = (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 ((CategoryTheory.CategoryStruct.comp R.r R.i))) Φ))
include hq hΦ

theorem cornerInv_comp_cornerForm : (CategoryTheory.CategoryStruct.comp (cornerInv 𝔻 q Φ R) (cornerForm 𝔻 q Φ R)) = 𝟙 D := by
  have h : (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 R.i) (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 R.r) (CategoryTheory.CategoryStruct.comp Φ R.r))) = (CategoryTheory.CategoryStruct.comp Φ R.r) := by
    rw [← dualMap_comp_assoc, ← reassoc_of% hΦ, R.retract, comp_id]
  simp only [cornerInv, cornerForm, Linear.smul_comp, Linear.comp_smul, smul_smul,
    inv_mul_cancel₀ hq, one_smul, assoc, h, IsIso.inv_hom_id_assoc, R.retract]

theorem cornerForm_comp_cornerInv : (CategoryTheory.CategoryStruct.comp (cornerForm 𝔻 q Φ R) (cornerInv 𝔻 q Φ R)) = 𝟙 _ := by
  have h : (CategoryTheory.CategoryStruct.comp Φ (CategoryTheory.CategoryStruct.comp R.r (CategoryTheory.CategoryStruct.comp R.i (inv Φ)))) = GraphCorner.dualMap 𝔻 ((CategoryTheory.CategoryStruct.comp R.r R.i)) := by
    rw [reassoc_of% hΦ, IsIso.hom_inv_id, comp_id]
  simp only [cornerInv, cornerForm, Linear.smul_comp, Linear.comp_smul, smul_smul,
    mul_inv_cancel₀ hq, one_smul, assoc, reassoc_of% h, ← dualMap_comp, R.retract_assoc,
    R.retract, dualMap_id]

theorem isIso_cornerForm : IsIso (cornerForm 𝔻 q Φ R) :=
  ⟨cornerInv 𝔻 q Φ R, cornerForm_comp_cornerInv hq hΦ, cornerInv_comp_cornerForm hq hΦ⟩

end Poincare

theorem cornerForm_isometry {D' : 𝒦} (R' : Retract D' C) (h : (CategoryTheory.CategoryStruct.comp R.r R.i) = (CategoryTheory.CategoryStruct.comp R'.r R'.i))
    (hΦ : (CategoryTheory.CategoryStruct.comp Φ ((CategoryTheory.CategoryStruct.comp R'.r R'.i))) = (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 ((CategoryTheory.CategoryStruct.comp R'.r R'.i))) Φ)) :
    (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 ((CategoryTheory.CategoryStruct.comp R.i R'.r))) (CategoryTheory.CategoryStruct.comp (cornerForm 𝔻 q Φ R) ((CategoryTheory.CategoryStruct.comp R.i R'.r)))) = cornerForm 𝔻 q Φ R' := by
  have hr : (CategoryTheory.CategoryStruct.comp R.r (CategoryTheory.CategoryStruct.comp R.i R'.r)) = R'.r := by
    rw [← assoc, h, assoc, R'.retract, comp_id]
  have hd : (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 R'.r) (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 R.i) (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 R.r) Φ))) =
      (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 R'.r) (CategoryTheory.CategoryStruct.comp Φ (CategoryTheory.CategoryStruct.comp R.r R.i))) := by
    rw [← dualMap_comp_assoc 𝔻 R.r R.i, h, ← hΦ]
  simp only [cornerForm, Linear.smul_comp, Linear.comp_smul, assoc, dualMap_comp]
  rw [reassoc_of% hd, hr, hr]

variable [𝔻.Additive] (ε : 𝔻.rightOp ⋙ 𝔻 ⟶ 𝟭 𝒦)

theorem transpose_cornerForm :
    GraphCorner.transpose 𝔻 ε (cornerForm 𝔻 q Φ R) = cornerForm 𝔻 q (GraphCorner.transpose 𝔻 ε Φ) R := by
  rw [cornerForm, transpose_smul, transpose_conj, cornerForm]

theorem lemma_5_1 [IsIdempotentComplete 𝒦] {E : C ⟶ C} (hE : (CategoryTheory.CategoryStruct.comp E E) = E)
    (Φ : 𝔻.obj (op C) ⟶ C) [IsIso Φ] (hΦ : (CategoryTheory.CategoryStruct.comp Φ E) = (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 E) Φ)) (hq : q ≠ 0) :
    ∃ (D : 𝒦) (R : Retract D C), (CategoryTheory.CategoryStruct.comp R.r R.i) = E ∧
      (CategoryTheory.CategoryStruct.comp (cornerInv 𝔻 q Φ R) (cornerForm 𝔻 q Φ R)) = 𝟙 D ∧
      (CategoryTheory.CategoryStruct.comp (cornerForm 𝔻 q Φ R) (cornerInv 𝔻 q Φ R)) = 𝟙 _ ∧
      (GraphCorner.transpose 𝔻 ε Φ = Φ → GraphCorner.transpose 𝔻 ε (cornerForm 𝔻 q Φ R) = cornerForm 𝔻 q Φ R) := by
  obtain ⟨D, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split C E hE
  let R : Retract D C := ⟨i, r, hir⟩
  have hΦ' : (CategoryTheory.CategoryStruct.comp Φ ((CategoryTheory.CategoryStruct.comp R.r R.i))) = (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 ((CategoryTheory.CategoryStruct.comp R.r R.i))) Φ) := hri ▸ hΦ
  exact ⟨D, R, hri, cornerInv_comp_cornerForm hq hΦ', cornerForm_comp_cornerInv hq hΦ',
    fun hsym ↦ by rw [transpose_cornerForm, hsym]⟩

end Corner

section Normalization

variable [Preadditive 𝒦] [Linear ℚ 𝒦] {G : Type} [Group G] [Fintype G] {X : 𝒦}
  [HasBiproduct fun _ : G ↦ X] (A : G →* End X) {D : 𝒦} (R : Retract D (GraphCorner.graph G X))

private def cornerToSheet : D ⟶ X := (CategoryTheory.CategoryStruct.comp R.i (GraphCorner.graphRow A))

private def sheetToCorner : X ⟶ D := (CategoryTheory.CategoryStruct.comp (GraphCorner.graphCol A) R.r)

variable {A R} (hR : (CategoryTheory.CategoryStruct.comp R.r R.i) = GraphCorner.graphIdem A)
include hR

theorem sheetToCorner_comp_cornerToSheet : (CategoryTheory.CategoryStruct.comp (sheetToCorner A R) (cornerToSheet A R)) = 𝟙 X := by
  rw [sheetToCorner, cornerToSheet, assoc, reassoc_of% hR, graphCol_comp_graphIdem_assoc,
    graphCol_comp_graphRow]

theorem cornerToSheet_comp_sheetToCorner : (CategoryTheory.CategoryStruct.comp (cornerToSheet A R) (sheetToCorner A R)) = 𝟙 D := by
  rw [sheetToCorner, cornerToSheet, assoc, graphRow_comp_graphCol_assoc, ← hR, assoc,
    R.retract_assoc, R.retract]

private def cornerIso : D ≅ X where
  hom := cornerToSheet A R
  inv := sheetToCorner A R
  hom_inv_id := cornerToSheet_comp_sheetToCorner hR
  inv_hom_id := sheetToCorner_comp_cornerToSheet hR

omit hR in
@[simp] lemma cornerIso_hom.{_lu0, _lu1} : ∀ {𝒦 : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} 𝒦] [CategoryTheory.Preadditive.{_lu1, _lu0} 𝒦] [CategoryTheory.Linear.{0, _lu1, _lu0} ℚ 𝒦] {G : Type} [Group.{0} G] [Fintype.{0} G] {X : 𝒦} [CategoryTheory.Limits.HasBiproduct.{0, _lu1, _lu0} fun (x : G) => X] {A : MonoidHom.{0, _lu1} G (CategoryTheory.End.{_lu1, _lu0} X)} {D : 𝒦} {R : CategoryTheory.Retract.{_lu1, _lu0} D (HSFormal.GraphCorner.graph.{_lu0, _lu1} G X)} (hR : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (CategoryTheory.Retract.r.{_lu1, _lu0} R) (CategoryTheory.Retract.i.{_lu1, _lu0} R)) (HSFormal.GraphCorner.graphIdem.{_lu0, _lu1} ⇑A)), Eq.{_lu1 + 1} (CategoryTheory.Iso.hom.{_lu1, _lu0} (HSFormal.GraphCorner.cornerIso.{_lu0, _lu1} hR)) (HSFormal.GraphCorner.cornerToSheet.{_lu0, _lu1} A R) := by intros; rfl
omit hR in
@[simp] lemma cornerIso_inv.{_lu0, _lu1} : ∀ {𝒦 : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} 𝒦] [CategoryTheory.Preadditive.{_lu1, _lu0} 𝒦] [CategoryTheory.Linear.{0, _lu1, _lu0} ℚ 𝒦] {G : Type} [Group.{0} G] [Fintype.{0} G] {X : 𝒦} [CategoryTheory.Limits.HasBiproduct.{0, _lu1, _lu0} fun (x : G) => X] {A : MonoidHom.{0, _lu1} G (CategoryTheory.End.{_lu1, _lu0} X)} {D : 𝒦} {R : CategoryTheory.Retract.{_lu1, _lu0} D (HSFormal.GraphCorner.graph.{_lu0, _lu1} G X)} (hR : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (CategoryTheory.Retract.r.{_lu1, _lu0} R) (CategoryTheory.Retract.i.{_lu1, _lu0} R)) (HSFormal.GraphCorner.graphIdem.{_lu0, _lu1} ⇑A)), Eq.{_lu1 + 1} (CategoryTheory.Iso.inv.{_lu1, _lu0} (HSFormal.GraphCorner.cornerIso.{_lu0, _lu1} hR)) (HSFormal.GraphCorner.sheetToCorner.{_lu0, _lu1} A R) := by intros; rfl
theorem cornerToSheet_equivariant (g : G) :
    (CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp R.i (CategoryTheory.CategoryStruct.comp (leftTranslation g) R.r))) (cornerToSheet A R)) = (CategoryTheory.CategoryStruct.comp (cornerToSheet A R) (A g)) := by
  rw [cornerToSheet, assoc, assoc, reassoc_of% hR, graphIdem_comp_graphRow,
    leftTranslation_comp_graphRow, assoc]

theorem lemma_5_2 {𝔻 : 𝒦ᵒᵖ ⥤ 𝒦} {φ : 𝔻.obj (op X) ⟶ X}
    (hφ : IsIsometryAction 𝔻 A φ) :
    (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 (cornerToSheet A R)) (CategoryTheory.CategoryStruct.comp (cornerForm 𝔻 (GraphCorner.order G) (GraphCorner.graphForm 𝔻 φ) R) (cornerToSheet A R))) = φ := by
  have hu : (CategoryTheory.CategoryStruct.comp R.r (CategoryTheory.CategoryStruct.comp R.i (GraphCorner.graphRow A))) = GraphCorner.graphRow A := by
    rw [reassoc_of% hR, graphIdem_comp_graphRow]
  have hu' : (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 (GraphCorner.graphRow A)) (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap 𝔻 R.i) (GraphCorner.dualMap 𝔻 R.r))) =
      GraphCorner.dualMap 𝔻 (GraphCorner.graphRow A) := by
    rw [← dualMap_comp, ← dualMap_comp, assoc, hu]
  simp only [cornerToSheet, cornerForm, dualMap_comp, Linear.smul_comp, Linear.comp_smul, assoc,
    hu, reassoc_of% hu', graphRow_isometry A hφ, smul_smul, inv_mul_cancel₀ order_ne_zero,
    one_smul]

omit hR in

theorem cornerForm_graphRetract {𝔻 : 𝒦ᵒᵖ ⥤ 𝒦} {φ : 𝔻.obj (op X) ⟶ X}
    (hφ : IsIsometryAction 𝔻 A φ) :
    cornerForm 𝔻 (GraphCorner.order G) (GraphCorner.graphForm 𝔻 φ) (graphRetract A) = φ := by
  rw [cornerForm, graphRetract_r, graphRow_isometry A hφ, smul_smul,
    inv_mul_cancel₀ order_ne_zero, one_smul]

end Normalization

end

end HSFormal.GraphCorner

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3
end

section -- HSFormal.PadicSubgroups
namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3

namespace HSFormal

open Topology

protected noncomputable def padicPowerSubgroup (p : ℕ) [Fact p.Prime] (n : ℕ) : AddSubgroup ℤ_[p] :=
  (Ideal.span {(p : ℤ_[p]) ^ n} : Ideal ℤ_[p]).toAddSubgroup

section ClosedSubgroups

variable {p : ℕ} [Fact p.Prime]

theorem padicClosedSubgroup_mul_mem (H : AddSubgroup ℤ_[p])
    (hH : IsClosed (H : Set ℤ_[p])) {x : ℤ_[p]} (hx : x ∈ H) (a : ℤ_[p]) : a * x ∈ H := by
  refine PadicInt.denseRange_intCast.induction_on a ?_ ?_
  · exact hH.preimage (continuous_id.mul continuous_const)
  · intro n
    simpa only [zsmul_eq_mul] using H.zsmul_mem hx n

private def padicClosedSubgroupIdeal (H : AddSubgroup ℤ_[p]) (hH : IsClosed (H : Set ℤ_[p])) :
    Ideal ℤ_[p] where
  carrier := H
  zero_mem' := H.zero_mem
  add_mem' := fun hx hy => H.add_mem hx hy
  smul_mem' := fun a _ hx => padicClosedSubgroup_mul_mem H hH hx a

@[simp]
theorem padicClosedSubgroupIdeal_toAddSubgroup (H : AddSubgroup ℤ_[p])
    (hH : IsClosed (H : Set ℤ_[p])) : (padicClosedSubgroupIdeal H hH).toAddSubgroup = H := rfl

theorem padicClosedSubgroup_eq_power (H : AddSubgroup ℤ_[p])
    (hH : IsClosed (H : Set ℤ_[p])) (hne : H ≠ ⊥) :
    ∃ n : ℕ, H = HSFormal.padicPowerSubgroup p n := by
  have hI : padicClosedSubgroupIdeal H hH ≠ ⊥ := by
    intro h
    apply hne
    exact (padicClosedSubgroupIdeal_toAddSubgroup H hH).symm.trans
      (congrArg (fun I : Ideal ℤ_[p] => I.toAddSubgroup) h)
  obtain ⟨n, hn⟩ := PadicInt.ideal_eq_span_pow_p hI
  refine ⟨n, ?_⟩
  change H = (Ideal.span {(p : ℤ_[p]) ^ n} : Ideal ℤ_[p]).toAddSubgroup
  rw [← hn, padicClosedSubgroupIdeal_toAddSubgroup]

theorem padicClosedSubgroup_eq_bot_or_power (H : AddSubgroup ℤ_[p])
    (hH : IsClosed (H : Set ℤ_[p])) : H = ⊥ ∨ ∃ n : ℕ, H = HSFormal.padicPowerSubgroup p n := by
  by_cases h : H = ⊥
  · exact Or.inl h
  · exact Or.inr (padicClosedSubgroup_eq_power H hH h)

theorem padicPowerSubgroup_eq_closedBall (n : ℕ) :
    (HSFormal.padicPowerSubgroup p n : Set ℤ_[p]) =
      Metric.closedBall (0 : ℤ_[p]) ((p : ℝ) ^ (-(n : ℤ))) := by
  ext x
  change x ∈ (Ideal.span {(p : ℤ_[p]) ^ n} : Ideal ℤ_[p]) ↔
    x ∈ Metric.closedBall (0 : ℤ_[p]) ((p : ℝ) ^ (-(n : ℤ)))
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (PadicInt.norm_le_pow_iff_mem_span_pow x n).symm

theorem padicPowerSubgroup_isOpen (n : ℕ) : IsOpen (HSFormal.padicPowerSubgroup p n : Set ℤ_[p]) := by
  rw [padicPowerSubgroup_eq_closedBall]
  exact IsUltrametricDist.isOpen_closedBall _
    (zpow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))

theorem padicPowerSubgroup_isClosed (n : ℕ) : IsClosed (HSFormal.padicPowerSubgroup p n : Set ℤ_[p]) := by
  rw [padicPowerSubgroup_eq_closedBall]
  exact Metric.isClosed_closedBall

theorem padicClosedSubgroup_isOpen (H : AddSubgroup ℤ_[p])
    (hH : IsClosed (H : Set ℤ_[p])) (hne : H ≠ ⊥) : IsOpen (H : Set ℤ_[p]) := by
  obtain ⟨n, rfl⟩ := padicClosedSubgroup_eq_power H hH hne
  exact padicPowerSubgroup_isOpen n

theorem padicClosedSubgroup_le_firstPower (H : AddSubgroup ℤ_[p])
    (hH : IsClosed (H : Set ℤ_[p])) (hproper : H ≠ ⊤) : H ≤ HSFormal.padicPowerSubgroup p 1 := by
  by_cases hzero : H = ⊥
  · rw [hzero]
    exact bot_le
  obtain ⟨n, hn⟩ := padicClosedSubgroup_eq_power H hH hzero
  cases n with
  | zero =>
    exfalso
    apply hproper
    rw [hn]
    ext x
    simp [HSFormal.padicPowerSubgroup]
  | succ n =>
    rw [hn]
    intro x hx
    have hI : (Ideal.span {(p : ℤ_[p]) ^ (n + 1)} : Ideal ℤ_[p]) ≤
        Ideal.span {(p : ℤ_[p])} :=
      Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self _ (Nat.succ_ne_zero n))
    have hxI : x ∈ (Ideal.span {(p : ℤ_[p]) ^ (n + 1)} : Ideal ℤ_[p]) := hx
    simpa only [HSFormal.padicPowerSubgroup, Submodule.mem_toAddSubgroup, pow_one] using hI hxI

end ClosedSubgroups

section ActionKernel

variable {p : ℕ} [Fact p.Prime] {X : Type*} [AddAction ℤ_[p] X]

private noncomputable def padicActionKernel : AddSubgroup ℤ_[p] := (AddAction.toPermHom ℤ_[p] X).ker

@[simp]
theorem mem_padicActionKernel (a : ℤ_[p]) :
    a ∈ padicActionKernel (p := p) (X := X) ↔ ∀ x : X, a +ᵥ x = x := by
  change AddAction.toPerm a = (1 : Equiv.Perm X) ↔ _
  exact Equiv.ext_iff

variable [TopologicalSpace X] [T2Space X] [ContinuousVAdd ℤ_[p] X]

theorem padicActionKernel_isClosed : IsClosed (padicActionKernel (p := p) (X := X) : Set ℤ_[p]) := by
  have hset : (padicActionKernel (p := p) (X := X) : Set ℤ_[p]) =
      ⋂ x : X, {a : ℤ_[p] | a +ᵥ x = x} := by
    ext a
    change (a ∈ padicActionKernel (p := p) (X := X)) ↔ _
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, mem_padicActionKernel]
  rw [hset]
  exact isClosed_iInter (fun x =>
    isClosed_eq (continuous_id.vadd continuous_const) continuous_const)

theorem padicActionKernel_eq_power (hne : padicActionKernel (p := p) (X := X) ≠ ⊥) :
    ∃ n : ℕ, padicActionKernel (p := p) (X := X) = HSFormal.padicPowerSubgroup p n :=
  padicClosedSubgroup_eq_power _ padicActionKernel_isClosed hne

theorem padicActionKernel_isOpen (hne : padicActionKernel (p := p) (X := X) ≠ ⊥) :
    IsOpen (padicActionKernel (p := p) (X := X) : Set ℤ_[p]) :=
  padicClosedSubgroup_isOpen _ padicActionKernel_isClosed hne

end ActionKernel

end HSFormal

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3
end

section -- HSFormal.Statement
namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3

open scoped Manifold ContDiff Topology

namespace HSFormal

private def IsLieGroup (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∃ (d : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) G),
    LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ G

private def NoSmallSubgroups (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∃ W ∈ 𝓝 (1 : G), ∀ S : Subgroup G, (S : Set G) ⊆ W → S = ⊥

protected def HilbertSmith : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ConnectedSpace M]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MulAction G M] [ContinuousSMul G M]
    [FaithfulSMul G M], IsLieGroup G

protected def HilbertSmithWithBoundary : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [ConnectedSpace M]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MulAction G M] [ContinuousSMul G M]
    [FaithfulSMul G M], IsLieGroup G

protected def PadicExclusion : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ConnectedSpace M]
    [AddAction ℤ_[p] M] [ContinuousVAdd ℤ_[p] M], ¬ FaithfulVAdd ℤ_[p] M

protected def PadicExclusionWithBoundary : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [ConnectedSpace M]
    [AddAction ℤ_[p] M] [ContinuousVAdd ℤ_[p] M], ¬ FaithfulVAdd ℤ_[p] M

protected def NSSIsLie : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G], NoSmallSubgroups G → IsLieGroup G

protected def CompactNonLieContainsPadic : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ConnectedSpace M]
    (C : Type) [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C]
    [T2Space C] [SecondCountableTopology C] [MulAction C M] [ContinuousSMul C M]
    [FaithfulSMul C M], ¬ IsLieGroup C →
    ∃ (p : ℕ) (_ : Fact p.Prime) (ι : Multiplicative ℤ_[p] →* C),
      Continuous ι ∧ Function.Injective ι

protected def UniformNewman : Prop :=
  ∀ (n : ℕ) (M : Type) [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ConnectedSpace M] (U : Set M),
    IsOpen U → U.Nonempty →
    ∃ ε > 0, ∀ (C : Type) [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
      [CompactSpace C] [T2Space C] [SecondCountableTopology C] [MulAction C M]
      [ContinuousSMul C M] [FaithfulSMul C M], IsLieGroup C →
      (∀ c : C, ∀ x ∈ U, dist (c • x) x < ε) → ∀ (c : C) (x : M), c • x = x

end HSFormal

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3
end

section -- HSFormal.TopologicalReduction
namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3

open Set Filter
open scoped Topology

namespace HSFormal

section CompactImage

variable {G X : Type*} [Monoid G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X]

theorem exists_open_uniform_smul_mem {K U : Set X} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧
      ∀ g ∈ V, ∀ x ∈ K, g • x ∈ U := by
  have hsub : ({1} : Set G) ×ˢ K ⊆
      (fun z : G × X => z.1 • z.2) ⁻¹' U := by
    rintro ⟨g, x⟩ ⟨hg, hx⟩
    rcases Set.mem_singleton_iff.mp hg with rfl
    simpa only [Set.mem_preimage, one_smul] using hKU hx
  obtain ⟨V, W, hV, _, hOne, hKW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton hK (hU.preimage continuous_smul) hsub
  exact ⟨V, hV, hOne (Set.mem_singleton 1),
    fun g hg x hx => hVW (show (g, x) ∈ V ×ˢ W from ⟨hg, hKW hx⟩)⟩

end CompactImage

section CompactDisplacement

variable {G X : Type*} [Monoid G] [TopologicalSpace G] [MetricSpace X]
  [MulAction G X] [ContinuousSMul G X]

theorem exists_open_uniform_displacement {K : Set X} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧
      ∀ g ∈ V, ∀ x ∈ K, dist (g • x) x < ε := by
  have hcont : Continuous (fun z : G × X => dist (z.1 • z.2) z.2) :=
    continuous_smul.dist continuous_snd
  have hopen : IsOpen {z : G × X | dist (z.1 • z.2) z.2 < ε} :=
    isOpen_lt hcont continuous_const
  have hsub : ({1} : Set G) ×ˢ K ⊆
      {z : G × X | dist (z.1 • z.2) z.2 < ε} := by
    rintro ⟨g, x⟩ ⟨hg, _⟩
    rcases Set.mem_singleton_iff.mp hg with rfl
    simpa only [one_smul, dist_self, Set.mem_ofPred_eq] using hε
  obtain ⟨V, U, hV, _, hOne, hKU, hVU⟩ :=
    generalized_tube_lemma isCompact_singleton hK hopen hsub
  exact ⟨V, hV, hOne (Set.mem_singleton 1),
    fun g hg x hx => hVU (show (g, x) ∈ V ×ˢ U from ⟨hg, hKU hx⟩)⟩

theorem exists_mem_nhds_uniform_displacement {K : Set X} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ V ∈ 𝓝 (1 : G), ∀ g ∈ V, ∀ x ∈ K, dist (g • x) x < ε := by
  obtain ⟨V, hV, hOne, hmove⟩ := exists_open_uniform_displacement (G := G) hK hε
  exact ⟨V, hV.mem_nhds hOne, hmove⟩

theorem eventually_uniform_displacement_of_shrinking {I : Type*} {l : Filter I}
    (A : I → Set G)
    (hA : ∀ V ∈ 𝓝 (1 : G), ∀ᶠ i in l, A i ⊆ V)
    {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ g ∈ A i, ∀ x ∈ K, dist (g • x) x < ε := by
  obtain ⟨V, hV, hmove⟩ := exists_mem_nhds_uniform_displacement (G := G) hK hε
  exact (hA V hV).mono fun _ hi g hg x hx => hmove g (hi hg) x hx

end CompactDisplacement

section CompactImageAdd
variable {G X : Type*} [AddMonoid G] [TopologicalSpace G] [TopologicalSpace X]
  [AddAction G X] [ContinuousVAdd G X]
theorem exists_open_uniform_vadd_mem {K U : Set X} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ V : Set G, IsOpen V ∧ (0 : G) ∈ V ∧ ∀ g ∈ V, ∀ x ∈ K, g +ᵥ x ∈ U := by
  have hsub : ({0} : Set G) ×ˢ K ⊆ (fun z : G × X => z.1 +ᵥ z.2) ⁻¹' U := by
    rintro ⟨g, x⟩ ⟨hg, hx⟩; rcases Set.mem_singleton_iff.mp hg with rfl
    simpa only [Set.mem_preimage, zero_vadd] using hKU hx
  obtain ⟨V, W, hV, _, hZero, hKW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton hK (hU.preimage continuous_vadd) hsub
  exact ⟨V, hV, hZero (Set.mem_singleton 0), fun g hg x hx => hVW (show (g, x) ∈ V ×ˢ W from ⟨hg, hKW hx⟩)⟩
end CompactImageAdd
section CompactDisplacementAdd
variable {G X : Type*} [AddMonoid G] [TopologicalSpace G] [MetricSpace X]
  [AddAction G X] [ContinuousVAdd G X]
theorem exists_open_uniform_vadd_displacement {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set G, IsOpen V ∧ (0 : G) ∈ V ∧ ∀ g ∈ V, ∀ x ∈ K, dist (g +ᵥ x) x < ε := by
  have hcont : Continuous (fun z : G × X => dist (z.1 +ᵥ z.2) z.2) := continuous_vadd.dist continuous_snd
  have hopen : IsOpen {z : G × X | dist (z.1 +ᵥ z.2) z.2 < ε} := isOpen_lt hcont continuous_const
  have hsub : ({0} : Set G) ×ˢ K ⊆ {z : G × X | dist (z.1 +ᵥ z.2) z.2 < ε} := by
    rintro ⟨g, x⟩ ⟨hg, _⟩; rcases Set.mem_singleton_iff.mp hg with rfl
    simpa only [zero_vadd, dist_self, Set.mem_ofPred_eq] using hε
  obtain ⟨V, U, hV, _, hZero, hKU, hVU⟩ := generalized_tube_lemma isCompact_singleton hK hopen hsub
  exact ⟨V, hV, hZero (Set.mem_singleton 0), fun g hg x hx => hVU (show (g, x) ∈ V ×ˢ U from ⟨hg, hKU hx⟩)⟩
theorem exists_mem_nhds_uniform_vadd_displacement {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ V ∈ 𝓝 (0 : G), ∀ g ∈ V, ∀ x ∈ K, dist (g +ᵥ x) x < ε := by
  obtain ⟨V, hV, hZero, hmove⟩ := exists_open_uniform_vadd_displacement (G := G) hK hε
  exact ⟨V, hV.mem_nhds hZero, hmove⟩
theorem eventually_uniform_vadd_displacement_of_shrinking {I : Type*} {l : Filter I}
    (A : I → Set G) (hA : ∀ V ∈ 𝓝 (0 : G), ∀ᶠ i in l, A i ⊆ V)
    {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ g ∈ A i, ∀ x ∈ K, dist (g +ᵥ x) x < ε := by
  obtain ⟨V, hV, hmove⟩ := exists_mem_nhds_uniform_vadd_displacement (G := G) hK hε
  exact (hA V hV).mono fun _ hi g hg x hx => hmove g (hi hg) x hx
end CompactDisplacementAdd
end HSFormal

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3
end

section -- HSFormal.BalmerSchlichting.Dilation
namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3

namespace HSFormal.HomotopyIdempotent

open CategoryTheory Category Limits Preadditive

universe v u

variable {P : Type u} [Category.{v} P] [Preadditive P] [HasBinaryBiproducts P]
  {X : ChainComplex P ℤ} {e : X ⟶ X} (h : Homotopy ((CategoryTheory.CategoryStruct.comp e e)) e) (l : ℤ)

private noncomputable def dilC : X ⟶ splitCone X where
  f j := biprod.lift (-((CategoryTheory.CategoryStruct.comp (X.d j (l + 1)) (h.hom (l + 1) j))))
    (if j = l + 1 then -h.hom j (j + 1) else 0)
  comm' i j hij := by
    obtain rfl : i = j + 1 := hij.symm
    rw [splitCone_d]
    apply biprod.hom_ext
    · simp
    · by_cases hj : j = l + 1
      · subst hj
        simp
      · rw [X.shape (j + 1) (l + 1) (fun h ↦ hj (by simp at h; omega))]
        simp [hj]

private noncomputable def dilB : splitCone X ⟶ X where
  f j := biprod.desc (if j = l + 1 + 1 then 𝟙 _ else 0) (if j = l + 1 then X.d (j + 1) j else 0)
  comm' i j hij := by
    obtain rfl : i = j + 1 := hij.symm
    rw [splitCone_d]
    apply biprod.hom_ext'
    · by_cases hj : j = l + 1
      · subst hj
        simp
      · simp [hj, show j + 1 ≠ l + 1 + 1 by omega]
    · split_ifs <;> simp

variable (e) in

private noncomputable def dilD : splitCone X ⟶ splitCone X where
  f j := biprod.map (if j = l + 1 + 1 then 𝟙 _ - e.f j else 0)
    (if j = l + 1 then 𝟙 _ - e.f (j + 1) else 0)
  comm' i j hij := by
    obtain rfl : i = j + 1 := hij.symm
    rw [splitCone_d]
    apply biprod.hom_ext'
    · apply biprod.hom_ext
      · simp
      · by_cases hj : j = l + 1
        · subst hj
          simp
        · simp [hj, show j + 1 ≠ l + 1 + 1 by omega]
    · simp

variable {h l}

section

variable (hh : ∀ i j, l + 1 < i → h.hom i j = 0)
include hh

omit [HasBinaryBiproducts P] in
lemma dil_key : (CategoryTheory.CategoryStruct.comp (X.d (l + 1 + 1) (l + 1)) (-h.hom (l + 1) (l + 1 + 1))) +
    (CategoryTheory.CategoryStruct.comp (𝟙 _ - e.f (l + 1 + 1)) (𝟙 _ - e.f (l + 1 + 1))) = 𝟙 _ - e.f (l + 1 + 1) := by
  have := comm_succ h (l + 1)
  rw [hh (l + 1 + 1) _ (by omega), zero_comp, add_zero, HomologicalComplex.comp_f] at this
  simp only [comp_sub, sub_comp, id_comp, comp_id, comp_neg, this]
  abel

lemma dilB_comp_dilC_add : (CategoryTheory.CategoryStruct.comp (dilB l) (dilC h l)) + (CategoryTheory.CategoryStruct.comp (dilD e l) (dilD e l)) = dilD e l := by
  ext n : 1
  simp only [HomologicalComplex.add_f_apply, HomologicalComplex.comp_f, dilB, dilC, dilD]
  apply biprod.hom_ext' <;> apply biprod.hom_ext
  · by_cases hn : n = l + 1 + 1
    · subst hn
      simpa using dil_key hh
    · simp [hn]
  · by_cases hn : n = l + 1 + 1
    · subst hn
      simp
    · simp [hn]
  · by_cases hn : n = l + 1
    · subst hn
      simp
    · simp [hn]
  · by_cases hn : n = l + 1
    · subst hn
      simpa using dil_key hh
    · simp [hn]

end

lemma dilB_comp_add : (CategoryTheory.CategoryStruct.comp (dilB l) e) + (CategoryTheory.CategoryStruct.comp (dilD e l) (dilB l)) = dilB l := by
  ext n : 1
  simp only [HomologicalComplex.add_f_apply, HomologicalComplex.comp_f, dilB, dilD]
  apply biprod.hom_ext'
  · by_cases hn : n = l + 1 + 1
    · subst hn
      simp
    · simp [hn]
  · by_cases hn : n = l + 1
    · subst hn
      simp [e.comm]
    · simp [hn]

private def dilH₁ : ∀ i j, X.X i ⟶ X.X j := fun i j ↦ if i = l + 1 then 0 else h.hom i j

lemma comp_add_dilC_comp : (CategoryTheory.CategoryStruct.comp e e) + (CategoryTheory.CategoryStruct.comp (dilC h l) (dilB l)) =
    e + Homotopy.nullHomotopicMap (dilH₁ (h := h) (l := l)) := by
  ext n : 1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [HomologicalComplex.add_f_apply, HomologicalComplex.comp_f, dilB, dilC,
    nullHomotopicMap_f_succ, dilH₁, biprod.lift_desc]
  rw [← HomologicalComplex.comp_f, comm_succ h m]
  by_cases hm : m = l
  · subst hm
    simp
    abel
  · by_cases hm' : m = l + 1
    · subst hm'
      simp
      abel
    · rw [X.shape (m + 1) (l + 1) (by simp; omega)]
      simp [hm, hm']
      abel

section

variable (Y : ∀ i j, X.X i ⟶ X.X (j + 1)) (hY : ∀ i j, (i ≠ l ∨ j ≠ l + 1) → Y i j = 0)
  (hKI : (CategoryTheory.CategoryStruct.comp (h.hom (l + 1) (l + 1 + 1)) (e.f (l + 1 + 1))) - (CategoryTheory.CategoryStruct.comp (e.f (l + 1)) (h.hom (l + 1) (l + 1 + 1))) =
    (CategoryTheory.CategoryStruct.comp (X.d (l + 1) l) (Y l (l + 1))))

private noncomputable def dilH₂ : ∀ i j, X.X i ⟶ (splitCone X).X j := fun i j ↦ (CategoryTheory.CategoryStruct.comp (Y i j) biprod.inr)

include hY hKI in
lemma comp_dilC_add : (CategoryTheory.CategoryStruct.comp e (dilC h l)) + (CategoryTheory.CategoryStruct.comp (dilC h l) (dilD e l)) =
    dilC h l + Homotopy.nullHomotopicMap (dilH₂ Y) := by
  ext n : 1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [HomologicalComplex.add_f_apply, HomologicalComplex.comp_f, dilC, dilD,
    nullHomotopicMap_f_succ, dilH₂, splitCone_d]
  apply biprod.hom_ext
  · by_cases hm : m = l + 1
    · subst hm
      have key := congrArg ((fun _x => CategoryTheory.CategoryStruct.comp (X.d (l + 1 + 1) (l + 1)) _x)) hKI
      simp only [comp_sub, HomologicalComplex.d_comp_d_assoc, zero_comp, sub_eq_zero] at key
      simp [key]
    · rw [X.shape (m + 1) (l + 1) (by simp; omega)]
      simp
  · by_cases hm : m = l
    · subst hm
      simp
      rw [← hKI]
      abel
    · rw [hY m (m + 1) (Or.inl hm)]
      simp [hm]

variable (h l) in

private noncomputable def dilε : X ⊞ splitCone X ⟶ X ⊞ splitCone X :=
  biprod.desc (biprod.lift e (dilC h l)) (biprod.lift (dilB l) (dilD e l))

variable (hh : ∀ i j, l + 1 < i → h.hom i j = 0)

include hh hY hKI in
lemma dilε_comp_dilε : (CategoryTheory.CategoryStruct.comp (dilε h l) (dilε h l)) = dilε h l + (CategoryTheory.CategoryStruct.comp biprod.fst ((CategoryTheory.CategoryStruct.comp (Homotopy.nullHomotopicMap (dilH₁ (h := h) (l := l))) biprod.inl) +
      (CategoryTheory.CategoryStruct.comp (Homotopy.nullHomotopicMap (dilH₂ Y)) biprod.inr))) := by
  apply biprod.hom_ext' <;> apply biprod.hom_ext
  · simpa [dilε] using comp_add_dilC_comp
  · simpa [dilε] using comp_dilC_add Y hY hKI
  · simpa [dilε] using dilB_comp_add
  · simpa [dilε] using dilB_comp_dilC_add hh

private noncomputable def dilHomotopy : Homotopy ((CategoryTheory.CategoryStruct.comp (dilε h l) (dilε h l))) (dilε h l) :=
  (Homotopy.ofEq (dilε_comp_dilε Y hY hKI hh)).trans
    (((Homotopy.refl _).add
      ((((Homotopy.nullHomotopy (dilH₁ (h := h) (l := l)) (fun i j hij ↦ by
          simp [dilH₁, h.zero i j hij])).compRight biprod.inl).add
        ((Homotopy.nullHomotopy (dilH₂ Y) (fun i j hij ↦ by
          rw [dilH₂, hY i j (by simp at hij; omega), zero_comp])).compRight
            biprod.inr)).compLeft biprod.fst)).trans (Homotopy.ofEq (by simp)))

lemma dilHomotopy_hom_eq_zero (i j : ℤ) (h₁ : dilH₁ (h := h) (l := l) i j = 0) (h₂ : Y i j = 0) :
    (dilHomotopy Y hY hKI hh).hom i j = 0 := by
  simp [dilHomotopy, h₁, dilH₂, h₂]

end

variable (X) in

private noncomputable def splitConeEquiv : HomotopyEquiv (X ⊞ splitCone X) X where
  hom := biprod.fst
  inv := biprod.inl
  homotopyHomInvId := (Homotopy.ofEq (by simp)).trans
    (((Homotopy.refl ((CategoryTheory.CategoryStruct.comp biprod.fst biprod.inl))).add
      (((splitCone.contraction X).compRight biprod.inr).compLeft biprod.snd).symm).trans
        (Homotopy.ofEq (by simp [biprod.total])))
  homotopyInvHomId := Homotopy.ofEq (by simp)

variable (h l) in

private noncomputable def dilεFstHomotopy : Homotopy ((CategoryTheory.CategoryStruct.comp (dilε h l) biprod.fst)) ((CategoryTheory.CategoryStruct.comp biprod.fst e)) :=
  (Homotopy.ofEq (by simp [dilε, biprod.desc_eq])).trans
    (((Homotopy.refl ((CategoryTheory.CategoryStruct.comp biprod.fst e))).add
      (((splitCone.contraction X).compRight (dilB l)).compLeft biprod.snd)).trans
        (Homotopy.ofEq (by simp)))

end HSFormal.HomotopyIdempotent

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3
end

section -- HSFormal.BalmerSchlichting.Improve
namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3

namespace HSFormal.HomotopyIdempotent

open CategoryTheory Category Limits Preadditive

universe v u

variable {P : Type u} [Category.{v} P] [Preadditive P]

private def qsum {A B : P} (a : A ⟶ A) (b : B ⟶ B) (φ : A ⟶ B) : A ⟶ B :=
  (CategoryTheory.CategoryStruct.comp a (CategoryTheory.CategoryStruct.comp a φ)) + (CategoryTheory.CategoryStruct.comp a (CategoryTheory.CategoryStruct.comp a φ)) + (CategoryTheory.CategoryStruct.comp a (CategoryTheory.CategoryStruct.comp φ b)) + (CategoryTheory.CategoryStruct.comp a (CategoryTheory.CategoryStruct.comp φ b)) + (CategoryTheory.CategoryStruct.comp a (CategoryTheory.CategoryStruct.comp φ b)) + (CategoryTheory.CategoryStruct.comp a (CategoryTheory.CategoryStruct.comp φ b)) + (CategoryTheory.CategoryStruct.comp φ (CategoryTheory.CategoryStruct.comp b b)) +
    (CategoryTheory.CategoryStruct.comp φ (CategoryTheory.CategoryStruct.comp b b)) + (CategoryTheory.CategoryStruct.comp a φ) + (CategoryTheory.CategoryStruct.comp φ b) - φ

lemma qsum_comp_left {A A' B : P} (a : A ⟶ A) (a' : A' ⟶ A') (b : B ⟶ B) (d : A ⟶ A')
    (ψ : A' ⟶ B) (hd : (CategoryTheory.CategoryStruct.comp a d) = (CategoryTheory.CategoryStruct.comp d a')) : qsum a b ((CategoryTheory.CategoryStruct.comp d ψ)) = (CategoryTheory.CategoryStruct.comp d (qsum a' b ψ)) := by
  simp only [qsum, comp_add, comp_sub, reassoc_of% hd, assoc]

lemma qsum_neg {A B : P} (a : A ⟶ A) (b : B ⟶ B) (φ : A ⟶ B) :
    qsum a b (-φ) = -qsum a b φ := by
  simp only [qsum, comp_neg, neg_comp]
  abel

@[simp]
lemma qsum_zero {A B : P} (a : A ⟶ A) (b : B ⟶ B) : qsum a b 0 = 0 := by
  simp [qsum]

variable {X : ChainComplex P ℤ} (e : X ⟶ X)

private def improve : X ⟶ X := (CategoryTheory.CategoryStruct.comp e e) + (CategoryTheory.CategoryStruct.comp e e) - e

lemma improve_f (n : ℤ) : (improve e).f n = (CategoryTheory.CategoryStruct.comp (e.f n) (e.f n)) + (CategoryTheory.CategoryStruct.comp (e.f n) (e.f n)) - e.f n := by
  simp [improve]

variable {e} (h : Homotopy ((CategoryTheory.CategoryStruct.comp e e)) e)

private def improveHomotopy : Homotopy ((CategoryTheory.CategoryStruct.comp (improve e) (improve e))) (improve e) :=
  Homotopy.congrSub ((h.compLeft ((CategoryTheory.CategoryStruct.comp e e))).add (((h.compLeft e).compRight e).add
    (((h.compLeft e).compRight e).add ((h.compRight ((CategoryTheory.CategoryStruct.comp e e))).add h.symm)))) (by
      simp only [improve, add_comp, comp_add, sub_comp, comp_sub, assoc]
      abel)

lemma improveHomotopy_hom (i j : ℤ) : (improveHomotopy h).hom i j =
    (CategoryTheory.CategoryStruct.comp (e.f i) (CategoryTheory.CategoryStruct.comp (e.f i) (h.hom i j))) + (CategoryTheory.CategoryStruct.comp (e.f i) (CategoryTheory.CategoryStruct.comp (h.hom i j) (e.f j))) + (CategoryTheory.CategoryStruct.comp (e.f i) (CategoryTheory.CategoryStruct.comp (h.hom i j) (e.f j))) +
      (CategoryTheory.CategoryStruct.comp (h.hom i j) (CategoryTheory.CategoryStruct.comp (e.f j) (e.f j))) - h.hom i j := by
  simp only [improveHomotopy, Homotopy.congrSub_hom, Homotopy.add_hom, Homotopy.compLeft_hom,
    Homotopy.compRight_hom, Homotopy.symm_hom, HomologicalComplex.comp_f, assoc]
  abel

lemma improveHomotopy_hom_eq_zero (i j : ℤ) (h0 : h.hom i j = 0) :
    (improveHomotopy h).hom i j = 0 := by
  simp [improveHomotopy_hom, h0]

include h in
lemma quotient_map_improve : (HomotopyCategory.quotient P _).map (improve e) =
    (HomotopyCategory.quotient P _).map e := by
  have := HomotopyCategory.eq_of_homotopy _ _ h
  simp only [improve, Functor.map_add, Functor.map_sub, this]
  abel

private def improveY (l : ℤ) : ∀ i j, X.X i ⟶ X.X (j + 1) := fun i j ↦
  -qsum (e.f i) (e.f (j + 1)) ((CategoryTheory.CategoryStruct.comp (h.hom i (l + 1)) (h.hom (l + 1) (j + 1))))

lemma improveY_eq_zero (l i j : ℤ) (hij : i ≠ l ∨ j ≠ l + 1) : improveY h l i j = 0 := by
  rcases hij with hi | hj
  · rw [improveY, h.zero i (l + 1) (by simp; omega)]
    simp
  · rw [improveY, h.zero (l + 1) (j + 1) (by simp; omega)]
    simp

lemma improveY_eq_zero_of_hom (l i j : ℤ) (h0 : h.hom i (l + 1) = 0) : improveY h l i j = 0 := by
  simp [improveY, h0]

lemma improve_comm (l : ℤ) (hh : h.hom (l + 1 + 1) (l + 1 + 1 + 1) = 0) :
    (CategoryTheory.CategoryStruct.comp ((improveHomotopy h).hom (l + 1) (l + 1 + 1)) ((improve e).f (l + 1 + 1))) -
      (CategoryTheory.CategoryStruct.comp ((improve e).f (l + 1)) ((improveHomotopy h).hom (l + 1) (l + 1 + 1))) =
        (CategoryTheory.CategoryStruct.comp (X.d (l + 1) l) (improveY h l l (l + 1))) := by
  have r₁ := comm_succ h l
  have r₂ := comm_succ h (l + 1)
  rw [hh, zero_comp, add_zero] at r₂
  simp only [HomologicalComplex.comp_f] at r₁ r₂
  have step₁ : (CategoryTheory.CategoryStruct.comp ((improveHomotopy h).hom (l + 1) (l + 1 + 1)) ((improve e).f (l + 1 + 1))) -
      (CategoryTheory.CategoryStruct.comp ((improve e).f (l + 1)) ((improveHomotopy h).hom (l + 1) (l + 1 + 1))) =
        qsum (e.f (l + 1)) (e.f (l + 1 + 1))
          ((CategoryTheory.CategoryStruct.comp (h.hom (l + 1) (l + 1 + 1)) ((CategoryTheory.CategoryStruct.comp (e.f (l + 1 + 1)) (e.f (l + 1 + 1))) - e.f (l + 1 + 1))) -
            (CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp (e.f (l + 1)) (e.f (l + 1))) - e.f (l + 1)) (h.hom (l + 1) (l + 1 + 1)))) := by
    simp only [improveHomotopy_hom, improve_f, qsum, add_comp, comp_add, sub_comp, comp_sub, assoc]
    abel
  have step₂ : (CategoryTheory.CategoryStruct.comp (h.hom (l + 1) (l + 1 + 1)) ((CategoryTheory.CategoryStruct.comp (e.f (l + 1 + 1)) (e.f (l + 1 + 1))) - e.f (l + 1 + 1))) -
      (CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp (e.f (l + 1)) (e.f (l + 1))) - e.f (l + 1)) (h.hom (l + 1) (l + 1 + 1))) =
        (CategoryTheory.CategoryStruct.comp (X.d (l + 1) l) (-((CategoryTheory.CategoryStruct.comp (h.hom l (l + 1)) (h.hom (l + 1) (l + 1 + 1)))))) := by
    rw [r₁, r₂]
    simp only [add_sub_cancel_right, add_comp, assoc, comp_neg]
    abel
  rw [step₁, step₂, qsum_comp_left _ (e.f l) _ _ _ (e.comm (l + 1) l), qsum_neg, improveY]

end HSFormal.HomotopyIdempotent

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3
end

section -- HSFormal.ControlledMatrices
namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3

noncomputable section

namespace HSFormal

open Filter Matrix
open scoped Classical

universe u v w x u' v'

variable {A : Type u} {B : Type v} {C : Type w} {X : Type x}
variable [PseudoMetricSpace X]

protected def HasPropagationLE (u : Matrix B A ℚ)
    (source : A → X) (target : B → X) (r : ℝ) : Prop :=
  HSFormal.MatrixSupportedBy u (fun b a ↦ dist (target b) (source a) ≤ r)

theorem hasPropagationLE_mono (u : Matrix B A ℚ)
    (source : A → X) (target : B → X) {r s : ℝ}
    (hu : HSFormal.HasPropagationLE u source target r) (hrs : r ≤ s) :
    HSFormal.HasPropagationLE u source target s := by
  intro b a hba
  exact (hu b a hba).trans hrs

theorem hasPropagationLE_mul [Fintype B]
    (u : Matrix B A ℚ) (v : Matrix C B ℚ)
    (source : A → X) (middle : B → X) (target : C → X)
    (r s : ℝ) (hu : HSFormal.HasPropagationLE u source middle r)
    (hv : HSFormal.HasPropagationLE v middle target s) :
    HSFormal.HasPropagationLE (v * u) source target (r + s) := by
  intro c a hca
  obtain ⟨b, hvb, huba⟩ := matrix_mul_entry_nonzero_witness u v c a hca
  calc
    dist (target c) (source a) ≤
        dist (target c) (middle b) + dist (middle b) (source a) :=
      dist_triangle _ _ _
    _ ≤ s + r := add_le_add (hv c b hvb) (hu b a huba)
    _ = r + s := add_comm _ _

theorem hasPropagationLE_add (u v : Matrix B A ℚ)
    (source : A → X) (target : B → X)
    (r s : ℝ) (hu : HSFormal.HasPropagationLE u source target r)
    (hv : HSFormal.HasPropagationLE v source target s) :
    HSFormal.HasPropagationLE (u + v) source target (max r s) := by
  have hsupport := matrixSupportedBy_add u v
    (fun b a ↦ dist (target b) (source a) ≤ r)
    (fun b a ↦ dist (target b) (source a) ≤ s) hu hv
  intro b a hba
  rcases hsupport b a hba with hr | hs
  · exact hr.trans (le_max_left r s)
  · exact hs.trans (le_max_right r s)

theorem hasPropagationLE_transpose (u : Matrix B A ℚ)
    (source : A → X) (target : B → X) (r : ℝ)
    (hu : HSFormal.HasPropagationLE u source target r) :
    HSFormal.HasPropagationLE u.transpose target source r := by
  intro a b hab
  change u b a ≠ 0 at hab
  rw [dist_comm]
  exact hu b a hab

theorem hasPropagationLE_submatrix {A' : Type u'} {B' : Type v'}
    (u : Matrix B A ℚ) (source : A → X) (target : B → X)
    (f : A' → A) (g : B' → B) (r : ℝ)
    (hu : HSFormal.HasPropagationLE u source target r) :
    HSFormal.HasPropagationLE (u.submatrix g f) (source ∘ f) (target ∘ g) r := by
  exact matrixSupportedBy_submatrix u (fun b a ↦ dist (target b) (source a) ≤ r) f g hu

theorem hasPropagationLE_one [Fintype A] (label : A → X) :
    HSFormal.HasPropagationLE (1 : Matrix A A ℚ) label label 0 := by
  intro b a hba
  by_cases h : b = a
  · subst a
    simp
  · exact (hba (by simp [h])).elim

theorem hasPropagationLE_diagonal_zero (d : A → ℚ) (label : A → X) :
    HSFormal.HasPropagationLE (Matrix.diagonal d) label label 0 := by
  intro b a hba
  by_cases h : b = a
  · subst a
    simp
  · exact (hba (Matrix.diagonal_apply_ne d h)).elim

theorem hasPropagationLE_word [Fintype A]
    (label : A → X) (word : List (Matrix A A ℚ)) (ε : ℝ)
    (hword : ∀ u ∈ word, HSFormal.HasPropagationLE u label label ε) :
    HSFormal.HasPropagationLE word.prod label label ((word.length : ℝ) * ε) := by
  revert hword
  induction word with
  | nil =>
      intro _
      simpa using hasPropagationLE_one label
  | cons u word ih =>
      intro hword
      have hu := hword u (by simp)
      have hw : ∀ v ∈ word, HSFormal.HasPropagationLE v label label ε := by
        intro v hv
        exact hword v (by simp [hv])
      have hmul := hasPropagationLE_mul word.prod u label label label
        ((word.length : ℝ) * ε) ε (ih hw) hu
      simpa only [List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul] using hmul

theorem hasPropagationLE_bounded_word [Fintype A]
    (label : A → X) (word : List (Matrix A A ℚ)) (L : ℕ) (ε : ℝ)
    (hε : 0 ≤ ε) (hlength : word.length ≤ L)
    (hword : ∀ u ∈ word, HSFormal.HasPropagationLE u label label ε) :
    HSFormal.HasPropagationLE word.prod label label ((L : ℝ) * ε) := by
  exact hasPropagationLE_mono _ _ _ (hasPropagationLE_word label word ε hword)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlength) hε)

theorem bounded_words_have_null_propagation
    (basis : ℕ → Type u) [∀ i, Fintype (basis i)]
    (label : ∀ i, basis i → X)
    (word : ∀ i, List (Matrix (basis i) (basis i) ℚ))
    (L : ℕ) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (nhds 0))
    (hεnonneg : ∀ i, 0 ≤ ε i) (hlength : ∀ i, (word i).length ≤ L)
    (hword : ∀ i, ∀ u ∈ word i, HSFormal.HasPropagationLE u (label i) (label i) (ε i)) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (nhds 0) ∧
      ∀ i, HSFormal.HasPropagationLE (word i).prod (label i) (label i) (δ i) := by
  refine ⟨fun i ↦ (L : ℝ) * ε i, ?_, ?_⟩
  · simpa only [mul_zero] using hε.const_mul (L : ℝ)
  · intro i
    exact hasPropagationLE_bounded_word (label i) (word i) L (ε i)
      (hεnonneg i) (hlength i) (hword i)

private def reachableFarBand (middle : B → X) (y : X) (t κ r : ℝ) : Set B :=
  {b | t < dist (middle b) y ∧ dist (middle b) y ≤ t + κ + r}

theorem nonzero_row_mem_reachable_far_band
    (u : Matrix B A ℚ) (source : A → X) (middle : B → X)
    (y : X) (t κ r : ℝ) (hu : HSFormal.HasPropagationLE u source middle r)
    (hsource : ∀ a, dist (source a) y ≤ t + κ)
    (b : B) (a : A) (hba : u b a ≠ 0) (hfar : t < dist (middle b) y) :
    b ∈ reachableFarBand middle y t κ r := by
  refine ⟨hfar, ?_⟩
  calc
    dist (middle b) y ≤ dist (middle b) (source a) + dist (source a) y :=
      dist_triangle _ _ _
    _ ≤ r + (t + κ) := add_le_add (hu b a hba) (hsource a)
    _ = t + κ + r := add_comm _ _

private def farProjection [Fintype B] (middle : B → X) (y : X) (t : ℝ) : Matrix B B ℚ :=
  Matrix.diagonal fun b ↦ if t < dist (middle b) y then 1 else 0

theorem farProjection_transpose [Fintype B]
    (middle : B → X) (y : X) (t : ℝ) :
    (farProjection middle y t).transpose = farProjection middle y t := by
  exact Matrix.diagonal_transpose _

theorem farProjection_idempotent [Fintype B]
    (middle : B → X) (y : X) (t : ℝ) :
    farProjection middle y t * farProjection middle y t = farProjection middle y t := by
  simp only [farProjection, Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext b
  by_cases h : t < dist (middle b) y
  · simp [h]
  · simp [h]

theorem hasPropagationLE_farProjection [Fintype B]
    (middle : B → X) (y : X) (t : ℝ) :
    HSFormal.HasPropagationLE (farProjection middle y t) middle middle 0 := by
  exact hasPropagationLE_diagonal_zero _ middle

theorem far_projection_factors_through_reachable_band [Fintype B]
    (u : Matrix B A ℚ) (v : Matrix C B ℚ)
    (source : A → X) (middle : B → X)
    (y : X) (t κ r : ℝ) (hu : HSFormal.HasPropagationLE u source middle r)
    (hsource : ∀ a, dist (source a) y ≤ t + κ) :
    v * (farProjection middle y t * u) =
      v.submatrix id (Subtype.val : reachableFarBand middle y t κ r → B) *
      u.submatrix (Subtype.val : reachableFarBand middle y t κ r → B) id := by
  have hsupport : HSFormal.MatrixSupportedBy (farProjection middle y t * u)
      (fun b _ ↦ b ∈ reachableFarBand middle y t κ r) := by
    intro b a hba
    have hfar : t < dist (middle b) y := by
      by_contra hn
      exact hba (by simp [farProjection, Matrix.diagonal_mul, hn])
    have huba : u b a ≠ 0 := by
      intro hu0
      exact hba (by simp [farProjection, Matrix.diagonal_mul, hu0])
    exact nonzero_row_mem_reachable_far_band u source middle y t κ r
      hu hsource b a huba hfar
  have hrestrict :
      (farProjection middle y t * u).submatrix
        (Subtype.val : reachableFarBand middle y t κ r → B) id =
      u.submatrix (Subtype.val : reachableFarBand middle y t κ r → B) id := by
    ext b a
    have hfar : t < dist (middle b) y := b.property.1
    simp only [Matrix.submatrix_apply, farProjection, Matrix.diagonal_mul, id_eq,
      if_pos hfar, one_mul]
  simpa only [hrestrict] using matrix_mul_factors_through_supported_rows
    (farProjection middle y t * u) v (reachableFarBand middle y t κ r) hsupport

end HSFormal
end

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3
end

section -- HSFormal.PadicStabilizers
namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3

namespace HSFormal

open Topology

section SubgroupOrder

variable {p : ℕ} [Fact p.Prime]

theorem padicPowerSubgroup_le_iff (m n : ℕ) :
    HSFormal.padicPowerSubgroup p m ≤ HSFormal.padicPowerSubgroup p n ↔ n ≤ m := by
  simp only [HSFormal.padicPowerSubgroup, Submodule.toAddSubgroup_le,
    Ideal.span_singleton_le_span_singleton]
  exact pow_dvd_pow_iff (NeZero.ne _) PadicInt.irreducible_p.not_isUnit

theorem padicClosedSubgroup_le_nextPower_of_not_power_le (H : AddSubgroup ℤ_[p])
    (hH : IsClosed (H : Set ℤ_[p])) (j : ℕ) (hnot : ¬ HSFormal.padicPowerSubgroup p j ≤ H) :
    H ≤ HSFormal.padicPowerSubgroup p (j + 1) := by
  by_cases hzero : H = ⊥
  · rw [hzero]
    exact bot_le
  obtain ⟨n, rfl⟩ := padicClosedSubgroup_eq_power H hH hzero
  have hn : j < n := lt_of_not_ge (fun hnj =>
    hnot ((padicPowerSubgroup_le_iff j n).mpr hnj))
  exact (padicPowerSubgroup_le_iff n (j + 1)).mpr (Nat.succ_le_of_lt hn)

end SubgroupOrder

section Stabilizers

variable {p : ℕ} [Fact p.Prime] {X : Type*} [TopologicalSpace X]
  [T2Space X] [AddAction ℤ_[p] X] [ContinuousVAdd ℤ_[p] X]

theorem padicStabilizer_isClosed (x : X) :
    IsClosed (AddAction.stabilizer ℤ_[p] x : Set ℤ_[p]) := by
  change IsClosed {a : ℤ_[p] | a +ᵥ x = x}
  exact isClosed_eq (continuous_id.vadd continuous_const) continuous_const

theorem padicStabilizer_le_nextPower_of_not_fixed (j : ℕ) (x : X)
    (hnot : x ∉ AddAction.fixedPoints (HSFormal.padicPowerSubgroup p j) X) :
    AddAction.stabilizer ℤ_[p] x ≤ HSFormal.padicPowerSubgroup p (j + 1) := by
  apply padicClosedSubgroup_le_nextPower_of_not_power_le _ (padicStabilizer_isClosed x) j
  intro hle
  apply hnot
  exact AddAction.mem_fixedPoints.mpr (fun a =>
    AddAction.mem_stabilizer_iff.mp (hle a.property))

end Stabilizers

end HSFormal

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3
end

section -- HSFormal.Reduction
namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3

open Set Filter
open scoped Topology

namespace HSFormal

section PadicPullback

variable {p : ℕ} [Fact p.Prime] {C M : Type*} [Monoid C] [MulAction C M]

private noncomputable abbrev padicActionOfHom (ι : Multiplicative ℤ_[p] →* C) : AddAction ℤ_[p] M where
  vadd a x := ι (Multiplicative.ofAdd a) • x
  zero_vadd x := show ι (Multiplicative.ofAdd 0) • x = x by
    rw [ofAdd_zero, map_one, one_smul]
  add_vadd a b x := show ι (Multiplicative.ofAdd (a + b)) • x =
      ι (Multiplicative.ofAdd a) • ι (Multiplicative.ofAdd b) • x by
    rw [ofAdd_add, map_mul, mul_smul]

end PadicPullback

theorem false_of_padic_hom (hP : HSFormal.PadicExclusion) {p : ℕ} [Fact p.Prime] {n : ℕ} {M : Type}
    [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [ConnectedSpace M] {C : Type} [Monoid C] [TopologicalSpace C] [MulAction C M]
    [ContinuousSMul C M] [FaithfulSMul C M] (ι : Multiplicative ℤ_[p] →* C)
    (hcont : Continuous ι) (hinj : Function.Injective ι) : False := by
  letI : AddAction ℤ_[p] M := padicActionOfHom ι
  haveI : ContinuousVAdd ℤ_[p] M :=
    ⟨(hcont.comp (continuous_ofAdd.comp continuous_fst)).smul continuous_snd⟩
  refine hP p n M ⟨fun {a b} h => ?_⟩
  exact Multiplicative.ofAdd.injective (hinj (eq_of_smul_eq_smul (α := M) h))

section Reduction

variable {n : ℕ} {M : Type} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [SecondCountableTopology G]

theorem isLieGroup_of_isCompact (hLee : HSFormal.CompactNonLieContainsPadic) (hP : HSFormal.PadicExclusion)
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ConnectedSpace M]
    [MulAction G M] [ContinuousSMul G M] [FaithfulSMul G M]
    (K : Subgroup G) (hK : IsCompact (K : Set G)) : IsLieGroup K := by
  by_contra hnot
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  haveI : SecondCountableTopology K := inferInstanceAs (SecondCountableTopology (K : Set G))
  obtain ⟨p, _, ι, hcont, hinj⟩ := hLee n M K hnot
  exact false_of_padic_hom hP (n := n) (M := M) ι hcont hinj

theorem noSmallSubgroups_of_metric (hLee : HSFormal.CompactNonLieContainsPadic)
    (hNewman : HSFormal.UniformNewman) (hP : HSFormal.PadicExclusion) [LocallyCompactSpace G]
    [MetricSpace M] [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [ConnectedSpace M] [MulAction G M] [ContinuousSMul G M] [FaithfulSMul G M] :
    NoSmallSubgroups G := by
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x₀
  obtain ⟨ε, hε, hN⟩ := hNewman n M (interior K) isOpen_interior
    ⟨x₀, mem_interior_iff_mem_nhds.2 hKx⟩
  obtain ⟨V, hV, hmove⟩ := exists_mem_nhds_uniform_displacement (G := G) hK hε
  obtain ⟨W, hW, hWV, hWc⟩ := local_compact_nhds hV
  refine ⟨W, hW, fun S hS => ?_⟩
  set T := S.topologicalClosure
  have hTW : (T : Set G) ⊆ W := by
    rw [Subgroup.topologicalClosure_coe]
    exact closure_minimal hS hWc.isClosed
  have hTc : IsCompact (T : Set G) := hWc.of_isClosed_subset S.isClosed_topologicalClosure hTW
  have hLie : IsLieGroup T := isLieGroup_of_isCompact hLee hP (n := n) (M := M) T hTc
  haveI : CompactSpace T := isCompact_iff_compactSpace.mp hTc
  haveI : SecondCountableTopology T := inferInstanceAs (SecondCountableTopology (T : Set G))
  have htriv : ∀ (c : T) (x : M), c • x = x :=
    hN T hLie fun c x hx => hmove c (hWV (hTW c.2)) x (interior_subset hx)
  refine (Subgroup.eq_bot_iff_forall S).2 fun g hg => ?_
  refine eq_of_smul_eq_smul (α := M) fun x => ?_
  rw [one_smul]
  exact htriv ⟨g, S.le_topologicalClosure hg⟩ x

end Reduction

theorem hilbertSmith_of_padicExclusion (hNSS : HSFormal.NSSIsLie) (hLee : HSFormal.CompactNonLieContainsPadic)
    (hNewman : HSFormal.UniformNewman) (hP : HSFormal.PadicExclusion) : HSFormal.HilbertSmith := by
  intro n M _ _ _ _ _ G _ _ _ _ _ _ _ _ _
  refine hNSS G ?_
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  letI : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  exact noSmallSubgroups_of_metric (n := n) (M := M) hLee hNewman hP

section Converse

variable (p : ℕ) [Fact p.Prime]

theorem padicInt_not_isOpen_singleton_zero : ¬ IsOpen ({0} : Set ℤ_[p]) := by
  intro h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 h 0 rfl
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp1)
  have hmem : (p : ℤ_[p]) ^ k ∈ Metric.ball (0 : ℤ_[p]) ε := by
    rw [mem_ball_zero_iff, PadicInt.norm_p_pow, zpow_neg, zpow_natCast, ← inv_pow]
    exact hk
  have h0 : (p : ℤ_[p]) ^ k = 0 := hball hmem
  exact pow_ne_zero k (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) h0

theorem padicInt_not_chartedSpace (d : ℕ)
    (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) (Multiplicative ℤ_[p])) : False := by
  haveI : TotallyDisconnectedSpace (Multiplicative ℤ_[p]) :=
    inferInstanceAs (TotallyDisconnectedSpace ℤ_[p])
  set e := chartAt (EuclideanSpace ℝ (Fin d)) (1 : Multiplicative ℤ_[p])
  have hx : (1 : Multiplicative ℤ_[p]) ∈ e.source := mem_chart_source _ _
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hsrc : e.source = {1} := Subset.antisymm
      (fun y hy => e.injOn hy hx (Subsingleton.elim _ _)) (singleton_subset_iff.2 hx)
    exact padicInt_not_isOpen_singleton_zero p (hsrc ▸ e.open_source)
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source hx)
    set v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (r / 2)
    have hv : ‖v‖ = r / 2 := by
      simp [v, PiLp.norm_single, abs_of_pos hr]
    have hy : e 1 + v ∈ Metric.ball (e 1) r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hv]
      linarith
    have hpc : IsPreconnected (e.symm '' Metric.ball (e 1) r) :=
      (convex_ball _ _).isPreconnected.image _ (e.continuousOn_symm.mono hball)
    have heq := hpc.subsingleton (mem_image_of_mem _ (Metric.mem_ball_self hr))
      (mem_image_of_mem _ hy)
    have hv0 : v = 0 := by
      have := e.symm.injOn (by rw [e.symm_source]; exact e.map_source hx)
        (by rw [e.symm_source]; exact hball hy) heq
      simpa using this
    have : r / 2 = 0 := by rw [← hv, hv0, norm_zero]
    linarith

theorem not_isLieGroup_padicInt : ¬ IsLieGroup (Multiplicative ℤ_[p]) :=
  fun ⟨d, cs, _⟩ => padicInt_not_chartedSpace p d cs

theorem padicExclusion_of_hilbertSmith (h : HSFormal.HilbertSmith) : HSFormal.PadicExclusion := by
  intro p _ n M _ _ _ _ _ _ _ hfaith
  haveI : ContinuousSMul (Multiplicative ℤ_[p]) M :=
    ⟨(continuous_toAdd.comp continuous_fst).vadd continuous_snd⟩
  haveI : FaithfulSMul (Multiplicative ℤ_[p]) M :=
    ⟨fun hg => Multiplicative.toAdd.injective (eq_of_vadd_eq_vadd hg)⟩
  exact not_isLieGroup_padicInt p (h n M (Multiplicative ℤ_[p]))

end Converse

theorem hilbertSmith_iff_padicExclusion (hNSS : HSFormal.NSSIsLie) (hLee : HSFormal.CompactNonLieContainsPadic)
    (hNewman : HSFormal.UniformNewman) : HSFormal.HilbertSmith ↔ HSFormal.PadicExclusion :=
  ⟨padicExclusion_of_hilbertSmith, hilbertSmith_of_padicExclusion hNSS hLee hNewman⟩

end HSFormal

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3
end

section -- HSFormal.BalmerSchlichting
namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3

namespace HSFormal

open CategoryTheory Category Limits Idempotents

universe v u

namespace HomotopyIdempotent

variable {P : Type u} [Category.{v} P] [Preadditive P] [HasBinaryBiproducts P]

private def Strictifiable {X : ChainComplex P ℤ} (e : X ⟶ X) : Prop :=
  ∃ (X' : ChainComplex P ℤ) (ε : X' ⟶ X'), (CategoryTheory.CategoryStruct.comp ε ε) = ε ∧
    (IsBoundedComplex X → IsBoundedComplex X') ∧
    ∃ φ : (HomotopyCategory.quotient P _).obj X' ≅ (HomotopyCategory.quotient P _).obj X,
      (CategoryTheory.CategoryStruct.comp ((HomotopyCategory.quotient P _).map ε) φ.hom) = (CategoryTheory.CategoryStruct.comp φ.hom ((HomotopyCategory.quotient P _).map e))

lemma isBoundedComplex_biprod_splitCone {X : ChainComplex P ℤ} (hX : IsBoundedComplex X) :
    IsBoundedComplex (X ⊞ splitCone X) := by
  obtain ⟨n, hn⟩ := hX
  refine ⟨n + 1, fun i hi ↦ ?_⟩
  rw [lt_abs] at hi
  refine IsZero.of_iso ?_ (HomologicalComplex.biprodXIso _ _ i)
  rw [biprod_isZero_iff]
  exact ⟨hn i (by rw [lt_abs]; omega), (biprod_isZero_iff _ _).2
    ⟨hn i (by rw [lt_abs]; omega), hn (i + 1) (by rw [lt_abs]; omega)⟩⟩

theorem strictifiable_of_support (m : ℕ) : ∀ (X : ChainComplex P ℤ) (e : X ⟶ X)
    (h : Homotopy ((CategoryTheory.CategoryStruct.comp e e)) e) (a : ℤ), (∀ i j, (i < a ∨ a + m ≤ i) → h.hom i j = 0) →
      Strictifiable e := by
  induction m with
  | zero =>
    intro X e h a ha
    refine ⟨X, e, ?_, id, Iso.refl _, by simp⟩
    ext n
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [HomologicalComplex.comp_f, ← HomologicalComplex.comp_f, comm_succ h k,
      ha _ _ (by omega), ha _ _ (by omega)]
    simp
  | succ m ih =>
    intro X e h a ha
    set l := a + m - 1 with hl
    have hh : h.hom (l + 1 + 1) (l + 1 + 1 + 1) = 0 := ha _ _ (by omega)
    have hh' : ∀ i j, l + 1 < i → (improveHomotopy h).hom i j = 0 :=
      fun i j hi ↦ improveHomotopy_hom_eq_zero h i j (ha i j (by omega))
    let H := dilHomotopy (improveY h l) (improveY_eq_zero h l) (improve_comm h l hh) hh'
    have hH : ∀ i j, (i < a ∨ a + m ≤ i) → H.hom i j = 0 := by
      intro i j hij
      apply dilHomotopy_hom_eq_zero
      · simp only [dilH₁]
        split_ifs with hi
        · rfl
        · exact improveHomotopy_hom_eq_zero h i j (ha i j (by omega))
      · rcases hij with hi | hi
        · exact improveY_eq_zero_of_hom h l i j (ha _ _ (Or.inl hi))
        · exact improveY_eq_zero h l i j (Or.inl (by omega))
    obtain ⟨X', ε, hε, hb, φ, hφ⟩ := ih _ _ H a hH
    refine ⟨X', ε, hε, fun hX ↦ hb (isBoundedComplex_biprod_splitCone hX),
      φ ≪≫ HomotopyCategory.isoOfHomotopyEquiv (splitConeEquiv X), ?_⟩
    simp only [Iso.trans_hom, HomotopyCategory.isoOfHomotopyEquiv_hom, splitConeEquiv]
    rw [reassoc_of% hφ, ← Functor.map_comp,
      HomotopyCategory.eq_of_homotopy _ _ (dilεFstHomotopy (improveHomotopy h) l),
      Functor.map_comp, quotient_map_improve h, assoc]

end HomotopyIdempotent

open HomotopyIdempotent in

theorem balmerSchlichting : HSFormal.BalmerSchlichting.{v, u} := by
  intro P _ _ _ _
  have : HasBinaryBiproducts P := hasBinaryBiproducts_of_finite_biproducts P
  refine ⟨fun X p hp ↦ ?_⟩
  obtain ⟨n, hn⟩ := X.property
  let e : X.obj.as ⟶ X.obj.as := Quot.out p.hom
  have he : (HomotopyCategory.quotient P _).map e = p.hom := HomotopyCategory.quotient_map_out _
  let h := HomotopyCategory.homotopyOfEq ((CategoryTheory.CategoryStruct.comp e e)) e (by
    rw [Functor.map_comp, he]
    exact congrArg InducedCategory.Hom.hom hp)
  have supp : ∀ i j, (i < -(n : ℤ) ∨ -(n : ℤ) + ((2 * n : ℕ) : ℤ) ≤ i) → h.hom i j = 0 := by
    intro i j hij
    rcases hij with hi | hi
    · exact (hn i (by rw [lt_abs]; omega)).eq_of_src _ _
    · by_cases hj : j = i + 1
      · subst hj
        exact (hn (i + 1) (by rw [lt_abs]; omega)).eq_of_tgt _ _
      · exact h.zero i j (by simp; omega)
  obtain ⟨X', ε, hε, hb, φ, hφ⟩ := strictifiable_of_support (2 * n) _ e h (-n) supp
  have hbX : boundedProperty P ((HomotopyCategory.quotient P _).obj X') := hb ⟨n, hn⟩
  obtain ⟨Y, i, q, hiq, hqi⟩ := BoundedHomotopyCategory.strictIdempotent_splits
    ⟨(HomotopyCategory.quotient P _).obj X', hbX⟩ ε hε
  let ψ : (⟨(HomotopyCategory.quotient P _).obj X', hbX⟩ : BoundedHomotopyCategory P) ≅ X :=
    ObjectProperty.isoMk _ φ
  refine ⟨Y, (CategoryTheory.CategoryStruct.comp i ψ.hom), (CategoryTheory.CategoryStruct.comp ψ.inv q), by simp [hiq], ?_⟩
  rw [assoc, reassoc_of% hqi]
  ext
  change (CategoryTheory.CategoryStruct.comp φ.inv (CategoryTheory.CategoryStruct.comp ((HomotopyCategory.quotient P _).map ε) φ.hom)) = p.hom
  rw [hφ, Iso.inv_hom_id_assoc, he]

end HSFormal

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3
end

section -- HSFormal.AsymptoticCategory
namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3

noncomputable section

namespace HSFormal

open Filter Matrix CategoryTheory CategoryTheory.Limits
open scoped Classical ENNReal Topology

universe u

section Propagation

variable {A B C X : Type*} [PseudoEMetricSpace X]

protected def prop (u : Matrix B A ℚ) (source : A → X) (target : B → X) : ℝ≥0∞ :=
  ⨆ (b) (a) (_ : u b a ≠ 0), edist (target b) (source a)

variable {u v : Matrix B A ℚ} {source : A → X} {target : B → X}

theorem prop_le_iff {r : ℝ≥0∞} :
    HSFormal.prop u source target ≤ r ↔ ∀ b a, u b a ≠ 0 → edist (target b) (source a) ≤ r := by
  simp only [HSFormal.prop, iSup_le_iff]

theorem edist_le_prop {b : B} {a : A} (h : u b a ≠ 0) :
    edist (target b) (source a) ≤ HSFormal.prop u source target :=
  prop_le_iff.mp le_rfl b a h

theorem prop_mul_le [Fintype B] (w : Matrix C B ℚ) (middle : B → X) (target' : C → X)
    (u : Matrix B A ℚ) :
    HSFormal.prop (w * u) source target' ≤ HSFormal.prop u source middle + HSFormal.prop w middle target' := by
  rw [prop_le_iff]
  intro c a h
  obtain ⟨b, hw, hu⟩ := matrix_mul_entry_nonzero_witness u w c a h
  calc edist (target' c) (source a)
      ≤ edist (target' c) (middle b) + edist (middle b) (source a) := edist_triangle _ _ _
    _ ≤ HSFormal.prop w middle target' + HSFormal.prop u source middle :=
        add_le_add (edist_le_prop hw) (edist_le_prop hu)
    _ = _ := add_comm _ _

theorem prop_add_le :
    HSFormal.prop (u + v) source target ≤ max (HSFormal.prop u source target) (HSFormal.prop v source target) := by
  rw [prop_le_iff]
  intro b a h
  by_cases hu : u b a = 0
  · have hv : v b a ≠ 0 := by simpa [hu] using h
    exact (edist_le_prop hv).trans (le_max_right _ _)
  · exact (edist_le_prop hu).trans (le_max_left _ _)

@[simp]
theorem prop_zero : HSFormal.prop (0 : Matrix B A ℚ) source target = 0 :=
  le_antisymm (prop_le_iff.mpr fun _ _ h ↦ (h rfl).elim) bot_le

theorem prop_smul_le (c : ℚ) : HSFormal.prop (c • u) source target ≤ HSFormal.prop u source target :=
  prop_le_iff.mpr fun _ _ h ↦ edist_le_prop (right_ne_zero_of_mul h)

@[simp]
theorem prop_neg : HSFormal.prop (-u) source target = HSFormal.prop u source target := by
  simp only [HSFormal.prop, Matrix.neg_apply, ne_eq, neg_eq_zero]

@[simp]
theorem prop_transpose : HSFormal.prop uᵀ target source = HSFormal.prop u source target := by
  simp only [HSFormal.prop, Matrix.transpose_apply]
  rw [iSup_comm]
  simp only [edist_comm]

theorem prop_submatrix_le {A' B' : Type*} (f : A' → A) (g : B' → B) :
    HSFormal.prop (u.submatrix g f) (source ∘ f) (target ∘ g) ≤ HSFormal.prop u source target :=
  prop_le_iff.mpr fun _ _ h ↦ edist_le_prop (u := u) h

theorem prop_diagonal [DecidableEq A] (d : A → ℚ) (label : A → X) : HSFormal.prop (diagonal d) label label = 0 := by
  refine le_antisymm (prop_le_iff.mpr fun b a h ↦ ?_) bot_le
  by_cases hba : b = a
  · simp [hba]
  · exact (h (diagonal_apply_ne d hba)).elim

theorem prop_one [DecidableEq A] (label : A → X) : HSFormal.prop (1 : Matrix A A ℚ) label label = 0 :=
  prop_diagonal _ label

theorem prop_le_ofReal_iff {Y : Type*} [PseudoMetricSpace Y] {u : Matrix B A ℚ}
    {source : A → Y} {target : B → Y} {r : ℝ} (hr : 0 ≤ r) :
    HSFormal.prop u source target ≤ ENNReal.ofReal r ↔ HSFormal.HasPropagationLE u source target r := by
  rw [prop_le_iff]
  refine forall₂_congr fun b a ↦ imp_congr_right fun _ ↦ ?_
  rw [edist_dist, ENNReal.ofReal_le_ofReal_iff hr]

end Propagation

section Equivariant

variable {Γ : Type*} [Group Γ] {l m n : ℕ}

protected def IsEquivariant (u : Matrix (Fin n × Γ) (Fin m × Γ) ℚ) : Prop :=
  ∀ (g : Γ) (b' : Fin n × Γ) (b : Fin m × Γ), u (b'.1, g * b'.2) (b.1, g * b.2) = u b' b

namespace IsEquivariant

variable {u v : Matrix (Fin n × Γ) (Fin m × Γ) ℚ}

theorem zero : HSFormal.IsEquivariant (0 : Matrix (Fin n × Γ) (Fin m × Γ) ℚ) := fun _ _ _ ↦ rfl

theorem add (hu : HSFormal.IsEquivariant u) (hv : HSFormal.IsEquivariant v) : HSFormal.IsEquivariant (u + v) :=
  fun g b' b ↦ by simp [hu g b' b, hv g b' b]

theorem neg (hu : HSFormal.IsEquivariant u) : HSFormal.IsEquivariant (-u) :=
  fun g b' b ↦ by simp [hu g b' b]

theorem smul (c : ℚ) (hu : HSFormal.IsEquivariant u) : HSFormal.IsEquivariant (c • u) :=
  fun g b' b ↦ by simp [hu g b' b]

theorem one : HSFormal.IsEquivariant (1 : Matrix (Fin n × Γ) (Fin n × Γ) ℚ) := by
  intro g b' b
  simp only [Matrix.one_apply, mul_right_inj, Prod.ext_iff]

theorem transpose (hu : HSFormal.IsEquivariant u) : HSFormal.IsEquivariant uᵀ :=
  fun g b' b ↦ hu g b b'

theorem diagonal (d : Fin n → ℚ) :
    HSFormal.IsEquivariant (Matrix.diagonal fun b : Fin n × Γ ↦ d b.1) := by
  intro g b' b
  by_cases h : b' = b
  · subst h; simp
  · have h' : ((b'.1, g * b'.2) : Fin n × Γ) ≠ (b.1, g * b.2) := by
      simpa [Prod.ext_iff] using fun h1 h2 ↦ h (Prod.ext h1 h2)
    rw [diagonal_apply_ne _ h, diagonal_apply_ne _ h']

theorem mul [Fintype Γ] {w : Matrix (Fin l × Γ) (Fin n × Γ) ℚ} (hw : HSFormal.IsEquivariant w)
    (hu : HSFormal.IsEquivariant u) : HSFormal.IsEquivariant (w * u) := by
  intro g c a
  simp only [Matrix.mul_apply]
  rw [← (Equiv.prodCongr (Equiv.refl (Fin n)) (Equiv.mulLeft g)).sum_comp]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  change w (c.1, g * c.2) (b.1, g * b.2) * u (b.1, g * b.2) (a.1, g * a.2) = _
  rw [hw g c b, hu g b a]

end IsEquivariant

end Equivariant

theorem tendsto_zero_of_le {a b : ℕ → ℝ≥0∞} (hb : Tendsto b atTop (𝓝 0)) (h : ∀ i, a i ≤ b i) :
    Tendsto a atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ ↦ zero_le) h

theorem tendsto_zero_of_forall_eq_zero {a : ℕ → ℝ≥0∞} (h : ∀ i, a i = 0) :
    Tendsto a atTop (𝓝 0) := by
  rw [show a = fun _ ↦ 0 from funext h]
  exact tendsto_const_nhds

theorem tendsto_zero_of_eventually_le {a b : ℕ → ℝ≥0∞} (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ᶠ i in atTop, a i ≤ b i) : Tendsto a atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ ↦ zero_le) h

theorem exists_equiv_fin_prod_of_free {H Γ B Z : Type*} [Group H] [Group Γ] [MulAction Γ B]
    [Finite B] [MulAction H Z] (hfree : ∀ (g : Γ) (b : B), g • b = b → g = 1) (ρ : Γ →* H)
    (ℓ : B → Z) (hℓ : ∀ (g : Γ) b, ℓ (g • b) = ρ g • ℓ b) :
    ∃ (n : ℕ) (e : Fin n × Γ ≃ B) (ℓ₀ : Fin n → Z),
      (∀ (g : Γ) (p : Fin n × Γ), e (p.1, g * p.2) = g • e p) ∧
        ∀ p, ℓ (e p) = ρ p.2 • ℓ₀ p.1 := by
  let Q := MulAction.orbitRel.Quotient Γ B
  let e₀ : Fin (Nat.card Q) ≃ Q := (Finite.equivFin Q).symm
  let f : Fin (Nat.card Q) × Γ → B := fun p ↦ p.2 • (e₀ p.1).out
  have hmk : ∀ p, (⟦f p⟧ : Q) = e₀ p.1 := fun p ↦
    (Quotient.sound (MulAction.mem_orbit _ p.2)).trans (Quotient.out_eq _)
  have hinj : Function.Injective f := by
    rintro ⟨k, g⟩ ⟨k', g'⟩ h
    have hk : k = k' := e₀.injective ((hmk (k, g)).symm.trans ((congrArg _ h).trans (hmk _)))
    subst hk
    have : (g'⁻¹ * g) • (e₀ k).out = (e₀ k).out := by
      rw [← smul_smul, show g • (e₀ k).out = g' • (e₀ k).out from h, inv_smul_smul]
    rw [inv_mul_eq_one.mp (hfree _ _ this)]
  have hsurj : Function.Surjective f := by
    intro b
    obtain ⟨g, hg⟩ := Quotient.mk_out (s := MulAction.orbitRel Γ B) b
    refine ⟨(e₀.symm ⟦b⟧, g⁻¹), ?_⟩
    simp only [f, Equiv.apply_symm_apply]
    rw [← hg, inv_smul_smul]
  refine ⟨_, Equiv.ofBijective f ⟨hinj, hsurj⟩, fun k ↦ ℓ (e₀ k).out, fun g p ↦ ?_, fun p ↦ ?_⟩
  · show f (p.1, g * p.2) = g • f p
    simp [f, smul_smul]
  · show ℓ (f p) = _
    simp [f, hℓ]

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)]

protected structure AsymptoticObject (π : ∀ i, G i →* H) (X : Type u) where
  rank : ℕ → ℕ
  label : ∀ i, Fin (rank i) → X

namespace AsymptoticObject

variable {π : ∀ i, G i →* H} {X : Type u}

protected abbrev Family (M N : HSFormal.AsymptoticObject π X) : Type :=
  ∀ i, Matrix (Fin (N.rank i) × G i) (Fin (M.rank i) × G i) ℚ

section Label

variable [MulAction H X]

protected def fullLabel (M : HSFormal.AsymptoticObject π X) (i : ℕ) (b : Fin (M.rank i) × G i) : X :=
  π i b.2 • M.label i b.1

theorem fullLabel_smul (M : HSFormal.AsymptoticObject π X) (i : ℕ) (g : G i)
    (b : Fin (M.rank i) × G i) : M.fullLabel i (b.1, g * b.2) = π i g • M.fullLabel i b := by
  simp [AsymptoticObject.fullLabel, smul_smul]

@[simp]
theorem fullLabel_one (M : HSFormal.AsymptoticObject π X) (i : ℕ) (k : Fin (M.rank i)) :
    M.fullLabel i (k, 1) = M.label i k := by
  simp [AsymptoticObject.fullLabel]

theorem exists_of_free (B : ℕ → Type*) [∀ i, MulAction (G i) (B i)] [∀ i, Finite (B i)]
    (hfree : ∀ i (g : G i) (b : B i), g • b = b → g = 1) (ℓ : ∀ i, B i → X)
    (hℓ : ∀ i (g : G i) b, ℓ i (g • b) = π i g • ℓ i b) :
    ∃ (M : HSFormal.AsymptoticObject π X) (e : ∀ i, Fin (M.rank i) × G i ≃ B i),
      ∀ i, (∀ (g : G i) p, e i (p.1, g * p.2) = g • e i p) ∧
        ∀ p, ℓ i (e i p) = M.fullLabel i p := by
  choose n e ℓ₀ he hℓ₀ using fun i ↦ exists_equiv_fin_prod_of_free (hfree i) (π i) (ℓ i) (hℓ i)
  exact ⟨⟨n, ℓ₀⟩, e, fun i ↦ ⟨he i, hℓ₀ i⟩⟩

end Label

variable [MulAction H X] [PseudoEMetricSpace X] [∀ i, Fintype (G i)]

protected def propSeq (M N : HSFormal.AsymptoticObject π X) (f : AsymptoticObject.Family M N) (i : ℕ) : ℝ≥0∞ :=
  HSFormal.prop (f i) (M.fullLabel i) (N.fullLabel i)

protected structure IsControlled (M N : HSFormal.AsymptoticObject π X) (f : AsymptoticObject.Family M N) : Prop where
  equivariant : ∀ i, HSFormal.IsEquivariant (f i)
  tendsto_prop : Tendsto (AsymptoticObject.propSeq M N f) atTop (𝓝 0)

section Control

variable {M N P : HSFormal.AsymptoticObject π X}

omit [∀ i, Fintype (G i)] in
theorem isControlled_zero : AsymptoticObject.IsControlled M N 0 :=
  ⟨fun _ ↦ HSFormal.IsEquivariant.zero, tendsto_zero_of_forall_eq_zero fun _ ↦ by simp [AsymptoticObject.propSeq]⟩

omit [∀ i, Fintype (G i)] in
theorem isControlled_add {f g : AsymptoticObject.Family M N} (hf : AsymptoticObject.IsControlled M N f)
    (hg : AsymptoticObject.IsControlled M N g) : AsymptoticObject.IsControlled M N (f + g) :=
  ⟨fun i ↦ (hf.equivariant i).add (hg.equivariant i),
    tendsto_zero_of_le (by simpa [AsymptoticObject.propSeq] using hf.tendsto_prop.max hg.tendsto_prop)
      fun _ ↦ prop_add_le⟩

omit [∀ i, Fintype (G i)] in
theorem isControlled_smul (c : ℚ) {f : AsymptoticObject.Family M N} (hf : AsymptoticObject.IsControlled M N f) :
    AsymptoticObject.IsControlled M N (c • f) :=
  ⟨fun i ↦ (hf.equivariant i).smul c, tendsto_zero_of_le hf.tendsto_prop
    fun _ ↦ prop_smul_le c⟩

omit [∀ i, Fintype (G i)] in
theorem isControlled_id (M : HSFormal.AsymptoticObject π X) : AsymptoticObject.IsControlled M M fun _ ↦ 1 :=
  ⟨fun _ ↦ HSFormal.IsEquivariant.one, tendsto_zero_of_forall_eq_zero fun i ↦ prop_one (M.fullLabel i)⟩

theorem isControlled_comp {f : AsymptoticObject.Family M N} {g : AsymptoticObject.Family N P} (hf : AsymptoticObject.IsControlled M N f)
    (hg : AsymptoticObject.IsControlled N P g) : AsymptoticObject.IsControlled M P fun i ↦ g i * f i :=
  ⟨fun i ↦ (hg.equivariant i).mul (hf.equivariant i),
    tendsto_zero_of_le (by simpa [AsymptoticObject.propSeq] using hf.tendsto_prop.add hg.tendsto_prop)
      fun i ↦ prop_mul_le _ _ _ _⟩

end Control

protected def homSubmodule (M N : HSFormal.AsymptoticObject π X) : Submodule ℚ (AsymptoticObject.Family M N) where
  carrier := {f | AsymptoticObject.IsControlled M N f}
  zero_mem' := isControlled_zero
  add_mem' hf hg := isControlled_add hf hg
  smul_mem' c _ hf := isControlled_smul c hf

protected instance category : Category.{0} (HSFormal.AsymptoticObject π X) where
  Hom M N := AsymptoticObject.homSubmodule M N
  id M := ⟨fun _ ↦ 1, isControlled_id M⟩
  comp f g := ⟨fun i ↦ g.1 i * f.1 i, isControlled_comp f.2 g.2⟩
  id_comp f := Subtype.ext <| funext fun i ↦ Matrix.mul_one (f.1 i)
  comp_id f := Subtype.ext <| funext fun i ↦ Matrix.one_mul (f.1 i)
  assoc f g h := Subtype.ext <| funext fun i ↦ (Matrix.mul_assoc (h.1 i) (g.1 i) (f.1 i)).symm

protected instance preadditive : Preadditive (HSFormal.AsymptoticObject π X) where
  homGroup M N := inferInstanceAs (AddCommGroup (AsymptoticObject.homSubmodule M N))
  add_comp _ _ _ f f' g := Subtype.ext <| funext fun i ↦ Matrix.mul_add (g.1 i) (f.1 i) (f'.1 i)
  comp_add _ _ _ f g g' := Subtype.ext <| funext fun i ↦ Matrix.add_mul (g.1 i) (g'.1 i) (f.1 i)

protected instance linear : Linear ℚ (HSFormal.AsymptoticObject π X) where
  homModule M N := inferInstanceAs (Module ℚ (AsymptoticObject.homSubmodule M N))
  smul_comp _ _ _ c f g := Subtype.ext <| funext fun i ↦ Matrix.mul_smul (g.1 i) c (f.1 i)
  comp_smul _ _ _ f c g := Subtype.ext <| funext fun i ↦ Matrix.smul_mul c (g.1 i) (f.1 i)

section Simp

variable {M N P : HSFormal.AsymptoticObject π X}

theorem hom_ext {f g : M ⟶ N} (h : ∀ i, f.1 i = g.1 i) : f = g :=
  Subtype.ext (funext h)

@[simp] theorem id_val (i : ℕ) : (𝟙 M : M ⟶ M).1 i = 1 := rfl
@[simp] theorem comp_val (f : M ⟶ N) (g : N ⟶ P) (i : ℕ) : ((CategoryTheory.CategoryStruct.comp f g)).1 i = g.1 i * f.1 i := rfl
@[simp] theorem zero_val (i : ℕ) : (0 : M ⟶ N).1 i = 0 := rfl
@[simp] theorem add_val (f g : M ⟶ N) (i : ℕ) : (f + g).1 i = f.1 i + g.1 i := rfl
@[simp] theorem neg_val (f : M ⟶ N) (i : ℕ) : (-f).1 i = -f.1 i := rfl
@[simp] theorem sub_val (f g : M ⟶ N) (i : ℕ) : (f - g).1 i = f.1 i - g.1 i := rfl
@[simp] theorem smul_val (c : ℚ) (f : M ⟶ N) (i : ℕ) : (c • f).1 i = c • f.1 i := rfl

theorem equivariant (f : M ⟶ N) (i : ℕ) : HSFormal.IsEquivariant (f.1 i) := f.2.equivariant i

theorem tendsto_propSeq (f : M ⟶ N) : Tendsto (AsymptoticObject.propSeq M N f.1) atTop (𝓝 0) :=
  f.2.tendsto_prop

end Simp

section Summands

protected structure OrbitEmbedding (M N : HSFormal.AsymptoticObject π X) where
  toFun : ∀ i, Fin (M.rank i) → Fin (N.rank i)
  injective : ∀ i, Function.Injective (toFun i)
  label_toFun : ∀ i k, N.label i (toFun i k) = M.label i k

protected def diagProj (M : HSFormal.AsymptoticObject π X) (P : ∀ i, Fin (M.rank i) → Prop) : M ⟶ M :=
  ⟨fun i ↦ diagonal fun b ↦ if P i b.1 then 1 else 0,
    ⟨fun i ↦ HSFormal.IsEquivariant.diagonal fun k ↦ if P i k then 1 else 0,
      tendsto_zero_of_forall_eq_zero fun i ↦ prop_diagonal _ (M.fullLabel i)⟩⟩

@[simp]
theorem diagProj_val (M : HSFormal.AsymptoticObject π X) (P : ∀ i, Fin (M.rank i) → Prop) (i : ℕ) :
    (M.diagProj P).1 i = diagonal fun b ↦ if P i b.1 then 1 else 0 := rfl

theorem diagProj_comp_diagProj (M : HSFormal.AsymptoticObject π X) (P Q : ∀ i, Fin (M.rank i) → Prop)
    (h : ∀ i k, P i k → Q i k) :
    (CategoryTheory.CategoryStruct.comp (M.diagProj P) (M.diagProj Q)) = M.diagProj P ∧ (CategoryTheory.CategoryStruct.comp (M.diagProj Q) (M.diagProj P)) = M.diagProj P := by
  constructor <;> refine hom_ext fun i ↦ ?_ <;>
    simp only [comp_val, diagProj_val, diagonal_mul_diagonal] <;>
    congr 1 <;> funext b <;> by_cases hP : P i b.1 <;> simp [hP, h i b.1]

theorem diagProj_true (M : HSFormal.AsymptoticObject π X) : M.diagProj (fun _ _ ↦ True) = 𝟙 M :=
  hom_ext fun i ↦ by simp [Matrix.diagonal_one]

theorem diagProj_add_compl (M : HSFormal.AsymptoticObject π X) (P : ∀ i, Fin (M.rank i) → Prop) :
    M.diagProj P + M.diagProj (fun i k ↦ ¬ P i k) = 𝟙 M := by
  refine hom_ext fun i ↦ ?_
  simp only [add_val, diagProj_val, diagonal_add, id_val]
  rw [← diagonal_one]
  congr 1; funext b; by_cases hP : P i b.1 <;> simp [hP]

namespace OrbitEmbedding

variable {M N P : HSFormal.AsymptoticObject π X} (e : AsymptoticObject.OrbitEmbedding M N)

protected def basisMap (i : ℕ) (b : Fin (M.rank i) × G i) : Fin (N.rank i) × G i :=
  (e.toFun i b.1, b.2)

omit [MulAction H X] [PseudoEMetricSpace X] [∀ i, Fintype (G i)] in
theorem basisMap_injective (i : ℕ) : Function.Injective (e.basisMap i) := by
  rintro ⟨k, g⟩ ⟨k', g'⟩ h
  simp only [OrbitEmbedding.basisMap, Prod.mk.injEq] at h
  rw [e.injective i h.1, h.2]

omit [PseudoEMetricSpace X] [∀ i, Fintype (G i)] in
theorem fullLabel_basisMap (i : ℕ) (b : Fin (M.rank i) × G i) :
    N.fullLabel i (e.basisMap i b) = M.fullLabel i b := by
  simp [AsymptoticObject.fullLabel, OrbitEmbedding.basisMap, e.label_toFun]

omit [MulAction H X] [PseudoEMetricSpace X] [∀ i, Fintype (G i)] in
theorem mem_range_basisMap (i : ℕ) (c : Fin (N.rank i) × G i) :
    c ∈ Set.range (e.basisMap i) ↔ c.1 ∈ Set.range (e.toFun i) := by
  constructor
  · rintro ⟨b, rfl⟩; exact ⟨b.1, rfl⟩
  · rintro ⟨k, hk⟩; exact ⟨(k, c.2), by simp [OrbitEmbedding.basisMap, hk]⟩

private def inclMatrix (i : ℕ) : Matrix (Fin (N.rank i) × G i) (Fin (M.rank i) × G i) ℚ :=
  (1 : Matrix (Fin (N.rank i) × G i) (Fin (N.rank i) × G i) ℚ).submatrix id (e.basisMap i)

omit [MulAction H X] [PseudoEMetricSpace X] [∀ i, Fintype (G i)] in
theorem inclMatrix_apply (i : ℕ) (c : Fin (N.rank i) × G i) (b : Fin (M.rank i) × G i) :
    e.inclMatrix i c b = if c = e.basisMap i b then 1 else 0 := by
  simp [inclMatrix, one_apply]

omit [MulAction H X] [PseudoEMetricSpace X] [∀ i, Fintype (G i)] in
theorem inclMatrix_equivariant (i : ℕ) : HSFormal.IsEquivariant (e.inclMatrix i) := by
  intro g c b
  simp only [inclMatrix_apply, OrbitEmbedding.basisMap, Prod.ext_iff, mul_right_inj]

omit [∀ i, Fintype (G i)] in
theorem prop_inclMatrix (i : ℕ) : HSFormal.prop (e.inclMatrix i) (M.fullLabel i) (N.fullLabel i) = 0 := by
  refine le_antisymm (prop_le_iff.mpr fun c b h ↦ ?_) bot_le
  have hc : c = e.basisMap i b := by
    by_contra hne
    exact h (by simp [inclMatrix_apply, hne])
  simp [hc, fullLabel_basisMap]

omit [MulAction H X] [PseudoEMetricSpace X] in
theorem mul_inclMatrix {A : Type*} (i : ℕ) (f : Matrix A (Fin (N.rank i) × G i) ℚ) :
    f * e.inclMatrix i = f.submatrix id (e.basisMap i) := by
  ext a b
  simp [mul_apply, inclMatrix_apply]

omit [MulAction H X] [PseudoEMetricSpace X] in
theorem inclMatrix_transpose_mul {A : Type*} (i : ℕ) (f : Matrix (Fin (N.rank i) × G i) A ℚ) :
    (e.inclMatrix i)ᵀ * f = f.submatrix (e.basisMap i) id := by
  ext b a
  simp [mul_apply, inclMatrix_apply]

protected def incl : M ⟶ N :=
  ⟨e.inclMatrix, ⟨e.inclMatrix_equivariant,
    tendsto_zero_of_forall_eq_zero fun i ↦ e.prop_inclMatrix i⟩⟩

protected def proj : N ⟶ M :=
  ⟨fun i ↦ (e.inclMatrix i)ᵀ, ⟨fun i ↦ (e.inclMatrix_equivariant i).transpose,
    tendsto_zero_of_forall_eq_zero fun i ↦ by simp [AsymptoticObject.propSeq, e.prop_inclMatrix i]⟩⟩

@[simp] theorem incl_val (i : ℕ) : e.incl.1 i = e.inclMatrix i := rfl
@[simp] theorem proj_val (i : ℕ) : e.proj.1 i = (e.inclMatrix i)ᵀ := rfl

@[simp]
theorem incl_proj : (CategoryTheory.CategoryStruct.comp e.incl e.proj) = 𝟙 M := by
  refine hom_ext fun i ↦ ?_
  simp only [comp_val, incl_val, proj_val, id_val, inclMatrix_transpose_mul]
  ext b b'
  simp [inclMatrix_apply, one_apply, (e.basisMap_injective i).eq_iff]

theorem proj_incl : (CategoryTheory.CategoryStruct.comp e.proj e.incl) = N.diagProj fun i k ↦ k ∈ Set.range (e.toFun i) := by
  refine hom_ext fun i ↦ ?_
  simp only [comp_val, incl_val, proj_val, diagProj_val]
  ext c c'
  simp only [mul_apply, transpose_apply, inclMatrix_apply, diagonal_apply,
    ← e.mem_range_basisMap]
  by_cases hc : c ∈ Set.range (e.basisMap i)
  · obtain ⟨b, rfl⟩ := hc
    rw [Finset.sum_eq_single b]
    · by_cases h : c' = e.basisMap i b
      · simp [h]
      · simp [h, Ne.symm h]
    · intro b' _ hb'
      simp [(e.basisMap_injective i).eq_iff, Ne.symm hb']
    · simp
  · rw [Finset.sum_eq_zero fun b _ ↦ by rw [if_neg fun h ↦ hc ⟨b, h.symm⟩, zero_mul]]
    simp [hc]

theorem incl_comp (f : N ⟶ P) (i : ℕ) : ((CategoryTheory.CategoryStruct.comp e.incl f)).1 i = (f.1 i).submatrix id (e.basisMap i) :=
  e.mul_inclMatrix i (f.1 i)

theorem comp_proj (f : P ⟶ N) (i : ℕ) : ((CategoryTheory.CategoryStruct.comp f e.proj)).1 i = (f.1 i).submatrix (e.basisMap i) id :=
  e.inclMatrix_transpose_mul i (f.1 i)

theorem incl_proj_eq_zero {M' : HSFormal.AsymptoticObject π X} (e' : AsymptoticObject.OrbitEmbedding M' N)
    (h : ∀ i k k', e.toFun i k ≠ e'.toFun i k') : (CategoryTheory.CategoryStruct.comp e.incl e'.proj) = 0 := by
  refine hom_ext fun i ↦ ?_
  ext b b'
  simp only [comp_val, incl_val, proj_val, inclMatrix_transpose_mul, submatrix_apply,
    inclMatrix_apply, zero_val, Matrix.zero_apply, id]
  rw [if_neg]
  simp only [OrbitEmbedding.basisMap, Prod.ext_iff, not_and]
  exact fun h' ↦ absurd h'.symm (h i b'.1 b.1)

end OrbitEmbedding

protected def restrict (M : HSFormal.AsymptoticObject π X) (P : ∀ i, Fin (M.rank i) → Prop) :
    HSFormal.AsymptoticObject π X where
  rank i := Fintype.card {k // P i k}
  label i k := M.label i ((Fintype.equivFin {k // P i k}).symm k)

protected def restrictEmb (M : HSFormal.AsymptoticObject π X) (P : ∀ i, Fin (M.rank i) → Prop) :
    AsymptoticObject.OrbitEmbedding (M.restrict P) M where
  toFun i k := ((Fintype.equivFin {k // P i k}).symm k).1
  injective _ := Subtype.val_injective.comp (Equiv.injective _)
  label_toFun _ _ := rfl

omit [MulAction H X] [PseudoEMetricSpace X] [∀ i, Fintype (G i)] in
theorem mem_range_restrictEmb (M : HSFormal.AsymptoticObject π X) (P : ∀ i, Fin (M.rank i) → Prop)
    (i : ℕ) (k : Fin (M.rank i)) : k ∈ Set.range ((M.restrictEmb P).toFun i) ↔ P i k := by
  constructor
  · rintro ⟨k', rfl⟩
    exact ((Fintype.equivFin {k // P i k}).symm k').2
  · intro hk
    exact ⟨Fintype.equivFin {k // P i k} ⟨k, hk⟩, by simp [AsymptoticObject.restrictEmb]⟩

theorem restrict_proj_incl (M : HSFormal.AsymptoticObject π X) (P : ∀ i, Fin (M.rank i) → Prop) :
    (CategoryTheory.CategoryStruct.comp ((M.restrictEmb P).proj) ((M.restrictEmb P).incl)) = M.diagProj P := by
  rw [AsymptoticObject.OrbitEmbedding.proj_incl]
  simp only [mem_range_restrictEmb]

omit [MulAction H X] [PseudoEMetricSpace X] [∀ i, Fintype (G i)] in
theorem restrictEmb_disjoint (M : HSFormal.AsymptoticObject π X) (P : ∀ i, Fin (M.rank i) → Prop)
    (i : ℕ) (k : Fin ((M.restrict P).rank i)) (k' : Fin ((M.restrict fun i k ↦ ¬ P i k).rank i)) :
    (M.restrictEmb P).toFun i k ≠ (M.restrictEmb fun i k ↦ ¬ P i k).toFun i k' := by
  intro h
  have h1 := (M.mem_range_restrictEmb P i _).mp ⟨k, rfl⟩
  have h2 := (M.mem_range_restrictEmb (fun i k ↦ ¬ P i k) i _).mp ⟨k', rfl⟩
  exact h2 (h ▸ h1)

private def restrictBicone (M : HSFormal.AsymptoticObject π X) (P : ∀ i, Fin (M.rank i) → Prop) :
    BinaryBicone (M.restrict P) (M.restrict fun i k ↦ ¬ P i k) where
  pt := M
  fst := (M.restrictEmb P).proj
  snd := (M.restrictEmb _).proj
  inl := (M.restrictEmb P).incl
  inr := (M.restrictEmb _).incl
  inl_fst := AsymptoticObject.OrbitEmbedding.incl_proj _
  inl_snd := AsymptoticObject.OrbitEmbedding.incl_proj_eq_zero _ _ (M.restrictEmb_disjoint P)
  inr_fst := AsymptoticObject.OrbitEmbedding.incl_proj_eq_zero _ _ fun i k k' h ↦
    M.restrictEmb_disjoint P i k' k h.symm
  inr_snd := AsymptoticObject.OrbitEmbedding.incl_proj _

theorem restrictBicone_total (M : HSFormal.AsymptoticObject π X) (P : ∀ i, Fin (M.rank i) → Prop) :
    (CategoryTheory.CategoryStruct.comp ((M.restrictBicone P).fst) ((M.restrictBicone P).inl)) +
      (CategoryTheory.CategoryStruct.comp ((M.restrictBicone P).snd) ((M.restrictBicone P).inr)) = 𝟙 M := by
  simp only [restrictBicone, restrict_proj_incl]
  exact diagProj_add_compl M P

protected def zeroObj : HSFormal.AsymptoticObject π X := ⟨fun _ ↦ 0, fun _ k ↦ k.elim0⟩

theorem isZero_zeroObj : IsZero (AsymptoticObject.zeroObj : HSFormal.AsymptoticObject π X) :=
  (IsZero.iff_id_eq_zero _).mpr <| hom_ext fun i ↦ by ext b; exact b.1.elim0

protected instance hasZeroObject : HasZeroObject (HSFormal.AsymptoticObject π X) := ⟨⟨_, isZero_zeroObj⟩⟩

private def biprodObj (M N : HSFormal.AsymptoticObject π X) : HSFormal.AsymptoticObject π X where
  rank i := M.rank i + N.rank i
  label i := Fin.append (M.label i) (N.label i)

private def inlEmb (M N : HSFormal.AsymptoticObject π X) : AsymptoticObject.OrbitEmbedding M (biprodObj M N) where
  toFun i := Fin.castAdd (N.rank i)
  injective _ := Fin.castAdd_injective _ _
  label_toFun _ k := Fin.append_left _ _ k

private def inrEmb (M N : HSFormal.AsymptoticObject π X) : AsymptoticObject.OrbitEmbedding N (biprodObj M N) where
  toFun i := Fin.natAdd (M.rank i)
  injective _ := Fin.natAdd_injective _ _
  label_toFun _ k := Fin.append_right _ _ k

omit [MulAction H X] [PseudoEMetricSpace X] [∀ i, Fintype (G i)] in
theorem inlEmb_ne_inrEmb (M N : HSFormal.AsymptoticObject π X) (i : ℕ) (k : Fin (M.rank i))
    (k' : Fin (N.rank i)) : (inlEmb M N).toFun i k ≠ (inrEmb M N).toFun i k' := by
  intro h
  have := congrArg Fin.val h
  simp only [inlEmb, inrEmb, Fin.val_castAdd, Fin.val_natAdd] at this
  omega

protected def biprodBicone (M N : HSFormal.AsymptoticObject π X) : BinaryBicone M N where
  pt := biprodObj M N
  fst := (inlEmb M N).proj
  snd := (inrEmb M N).proj
  inl := (inlEmb M N).incl
  inr := (inrEmb M N).incl
  inl_fst := AsymptoticObject.OrbitEmbedding.incl_proj _
  inl_snd := AsymptoticObject.OrbitEmbedding.incl_proj_eq_zero _ _ (inlEmb_ne_inrEmb M N)
  inr_fst := AsymptoticObject.OrbitEmbedding.incl_proj_eq_zero _ _ fun i k k' h ↦
    inlEmb_ne_inrEmb M N i k' k h.symm
  inr_snd := AsymptoticObject.OrbitEmbedding.incl_proj _

theorem biprodBicone_total (M N : HSFormal.AsymptoticObject π X) :
    (CategoryTheory.CategoryStruct.comp ((AsymptoticObject.biprodBicone M N).fst) ((AsymptoticObject.biprodBicone M N).inl)) +
      (CategoryTheory.CategoryStruct.comp ((AsymptoticObject.biprodBicone M N).snd) ((AsymptoticObject.biprodBicone M N).inr)) = 𝟙 (biprodObj M N) := by
  simp only [AsymptoticObject.biprodBicone, AsymptoticObject.OrbitEmbedding.proj_incl]
  refine hom_ext fun i ↦ ?_
  erw [add_val]
  simp only [diagProj_val, diagonal_add, id_val]
  rw [← diagonal_one]
  congr 1
  funext b
  have h1 : ∀ k, k ∈ Set.range ((inlEmb M N).toFun i) → k ∉ Set.range ((inrEmb M N).toFun i) := by
    rintro _ ⟨k, rfl⟩ ⟨k', hk'⟩
    exact inlEmb_ne_inrEmb M N i k k' hk'.symm
  have h2 : b.1 ∈ Set.range ((inlEmb M N).toFun i) ∨ b.1 ∈ Set.range ((inrEmb M N).toFun i) := by
    refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) b.1
    · exact Or.inl ⟨k, rfl⟩
    · exact Or.inr ⟨k, rfl⟩
  rcases h2 with h | h
  · simp [h, h1 _ h]
  · have : b.1 ∉ Set.range ((inlEmb M N).toFun i) := fun h' ↦ h1 _ h' h
    simp [h, this]

protected instance hasBinaryBiproducts : HasBinaryBiproducts (HSFormal.AsymptoticObject π X) :=
  ⟨fun M N ↦ HasBinaryBiproduct.mk
    ⟨AsymptoticObject.biprodBicone M N, isBinaryBilimitOfTotal _ (biprodBicone_total M N)⟩⟩

protected instance hasFiniteBiproducts : HasFiniteBiproducts (HSFormal.AsymptoticObject π X) := by
  haveI : HasFiniteProducts (HSFormal.AsymptoticObject π X) := hasFiniteProducts_of_has_binary_and_terminal
  exact HasFiniteBiproducts.of_hasFiniteProducts

end Summands

section Duality

variable {M N P : HSFormal.AsymptoticObject π X}

protected def transpose (f : M ⟶ N) : N ⟶ M :=
  ⟨fun i ↦ (f.1 i)ᵀ, ⟨fun i ↦ (equivariant f i).transpose,
    (tendsto_propSeq f).congr fun i ↦ (prop_transpose (u := f.1 i)).symm⟩⟩

@[simp] theorem transpose_val (f : M ⟶ N) (i : ℕ) : (AsymptoticObject.transpose f).1 i = (f.1 i)ᵀ := rfl

@[simp] theorem transpose_transpose (f : M ⟶ N) : AsymptoticObject.transpose (AsymptoticObject.transpose f) = f :=
  hom_ext fun _ ↦ Matrix.transpose_transpose _

@[simp] theorem transpose_id : AsymptoticObject.transpose (𝟙 M) = 𝟙 M := hom_ext fun _ ↦ Matrix.transpose_one

@[simp] theorem transpose_comp (f : M ⟶ N) (g : N ⟶ P) :
    AsymptoticObject.transpose ((CategoryTheory.CategoryStruct.comp f g)) = (CategoryTheory.CategoryStruct.comp (AsymptoticObject.transpose g) (AsymptoticObject.transpose f)) :=
  hom_ext fun _ ↦ Matrix.transpose_mul _ _

@[simp] theorem transpose_add (f g : M ⟶ N) : AsymptoticObject.transpose (f + g) = AsymptoticObject.transpose f + AsymptoticObject.transpose g :=
  hom_ext fun _ ↦ Matrix.transpose_add _ _

@[simp] theorem transpose_smul (c : ℚ) (f : M ⟶ N) : AsymptoticObject.transpose (c • f) = c • AsymptoticObject.transpose f :=
  hom_ext fun _ ↦ by simp

@[simp] theorem OrbitEmbedding.transpose_incl (e : AsymptoticObject.OrbitEmbedding M N) :
    AsymptoticObject.transpose e.incl = e.proj := rfl

@[simp] theorem OrbitEmbedding.transpose_proj (e : AsymptoticObject.OrbitEmbedding M N) :
    AsymptoticObject.transpose e.proj = e.incl :=
  hom_ext fun _ ↦ Matrix.transpose_transpose _

@[simp] theorem transpose_diagProj (Q : ∀ i, Fin (M.rank i) → Prop) :
    AsymptoticObject.transpose (M.diagProj Q) = M.diagProj Q :=
  hom_ext fun _ ↦ Matrix.diagonal_transpose _

end Duality

private def eventualEquality : HomRel (HSFormal.AsymptoticObject π X) :=
  fun _ _ f g ↦ ∀ᶠ i in atTop, f.1 i = g.1 i

protected instance eventualEquality_congruence : Congruence (eventualEquality (π := π) (X := X)) where
  equivalence := ⟨fun _ ↦ Eventually.of_forall fun _ ↦ rfl,
    fun h ↦ h.mono fun _ h ↦ h.symm, fun h h' ↦ (h.and h').mono fun _ h ↦ h.1.trans h.2⟩
  comp_left _ _ _ h := h.mono fun _ h ↦ by simp [h]
  comp_right _ h := h.mono fun _ h ↦ by simp [h]

theorem eventualEquality_add {M N : HSFormal.AsymptoticObject π X} (f₁ f₂ g₁ g₂ : M ⟶ N)
    (hf : eventualEquality f₁ f₂) (hg : eventualEquality g₁ g₂) :
    eventualEquality (f₁ + g₁) (f₂ + g₂) :=
  (hf.and hg).mono fun _ h ↦ by simp [h.1, h.2]

theorem eventualEquality_smul (c : ℚ) {M N : HSFormal.AsymptoticObject π X} (f g : M ⟶ N)
    (h : eventualEquality f g) : eventualEquality (c • f) (c • g) :=
  h.mono fun _ h ↦ by simp [h]

theorem eventualEquality_transpose {M N : HSFormal.AsymptoticObject π X} {f g : M ⟶ N}
    (h : eventualEquality f g) : eventualEquality (AsymptoticObject.transpose f) (AsymptoticObject.transpose g) :=
  h.mono fun _ h ↦ by simp [h]

end AsymptoticObject

open AsymptoticObject

variable {π : ∀ i, G i →* H} {X : Type u} [MulAction H X] [PseudoEMetricSpace X]
  [∀ i, Fintype (G i)]

variable (π X) in

protected abbrev AsymptoticCategory :=
  CategoryTheory.Quotient (eventualEquality (π := π) (X := X))

namespace AsymptoticCategory

protected instance preadditive : Preadditive (HSFormal.AsymptoticCategory π X) :=
  Quotient.preadditive _ fun _ _ ↦ eventualEquality_add

protected abbrev functor : HSFormal.AsymptoticObject π X ⥤ HSFormal.AsymptoticCategory π X :=
  Quotient.functor _

protected instance functor_additive : (AsymptoticCategory.functor (π := π) (X := X)).Additive :=
  Quotient.functor_additive _ fun _ _ ↦ eventualEquality_add

protected instance linear : Linear ℚ (HSFormal.AsymptoticCategory π X) :=
  Quotient.linear ℚ _ fun c _ _ ↦ eventualEquality_smul c

protected instance functor_linear : (AsymptoticCategory.functor (π := π) (X := X)).Linear ℚ :=
  Quotient.linear_functor ℚ _ fun c _ _ ↦ eventualEquality_smul c

theorem functor_map_eq_iff {M N : HSFormal.AsymptoticObject π X} (f g : M ⟶ N) :
    AsymptoticCategory.functor.map f = AsymptoticCategory.functor.map g ↔ ∀ᶠ i in atTop, f.1 i = g.1 i :=
  Quotient.functor_map_eq_iff _ f g

theorem functor_map_eq_zero_iff {M N : HSFormal.AsymptoticObject π X} (f : M ⟶ N) :
    AsymptoticCategory.functor.map f = 0 ↔ ∀ᶠ i in atTop, f.1 i = 0 := by
  rw [← AsymptoticCategory.functor.map_zero M N, functor_map_eq_iff]
  rfl

theorem exists_rep {A B : HSFormal.AsymptoticCategory π X} (φ : A ⟶ B) :
    ∃ f : A.as ⟶ B.as, AsymptoticCategory.functor.map f = φ :=
  AsymptoticCategory.functor.map_surjective φ

protected instance hasZeroObject : HasZeroObject (HSFormal.AsymptoticCategory π X) :=
  ⟨⟨_, AsymptoticCategory.functor.map_isZero isZero_zeroObj⟩⟩

protected def biprodBicone (A B : HSFormal.AsymptoticCategory π X) : BinaryBicone A B :=
  AsymptoticCategory.functor.mapBinaryBicone (HSFormal.AsymptoticObject.biprodBicone A.as B.as)

theorem biprodBicone_total (A B : HSFormal.AsymptoticCategory π X) :
    (CategoryTheory.CategoryStruct.comp ((AsymptoticCategory.biprodBicone A B).fst) ((AsymptoticCategory.biprodBicone A B).inl)) +
      (CategoryTheory.CategoryStruct.comp ((AsymptoticCategory.biprodBicone A B).snd) ((AsymptoticCategory.biprodBicone A B).inr)) = 𝟙 _ := by
  have := congrArg AsymptoticCategory.functor.map (HSFormal.AsymptoticObject.biprodBicone_total A.as B.as)
  simp only [Functor.map_add, Functor.map_comp] at this
  exact this

protected instance hasBinaryBiproducts : HasBinaryBiproducts (HSFormal.AsymptoticCategory π X) :=
  ⟨fun A B ↦ HasBinaryBiproduct.mk ⟨AsymptoticCategory.biprodBicone A B, isBinaryBilimitOfTotal _
    (biprodBicone_total A B)⟩⟩

protected instance hasFiniteBiproducts : HasFiniteBiproducts (HSFormal.AsymptoticCategory π X) := by
  haveI : HasFiniteProducts (HSFormal.AsymptoticCategory π X) :=
    hasFiniteProducts_of_has_binary_and_terminal
  exact HasFiniteBiproducts.of_hasFiniteProducts

protected def transpose {A B : HSFormal.AsymptoticCategory π X} (φ : A ⟶ B) : B ⟶ A :=
  Quot.liftOn φ (fun f ↦ AsymptoticCategory.functor.map (HSFormal.AsymptoticObject.transpose f)) fun f g h ↦ by
    rw [HomRel.compClosure_eq_self] at h
    exact (functor_map_eq_iff _ _).mpr (eventualEquality_transpose h)

@[simp]
theorem transpose_map {M N : HSFormal.AsymptoticObject π X} (f : M ⟶ N) :
    AsymptoticCategory.transpose (AsymptoticCategory.functor.map f) = AsymptoticCategory.functor.map (HSFormal.AsymptoticObject.transpose f) := rfl

@[simp]
theorem transpose_transpose {A B : HSFormal.AsymptoticCategory π X} (φ : A ⟶ B) :
    AsymptoticCategory.transpose (AsymptoticCategory.transpose φ) = φ := by
  obtain ⟨f, rfl⟩ := exists_rep φ
  simp

@[simp]
theorem transpose_id (A : HSFormal.AsymptoticCategory π X) : AsymptoticCategory.transpose (𝟙 A) = 𝟙 A := by
  change AsymptoticCategory.transpose (AsymptoticCategory.functor.map (𝟙 A.as)) = AsymptoticCategory.functor.map (𝟙 A.as)
  rw [transpose_map, HSFormal.AsymptoticObject.transpose_id]

@[simp]
theorem transpose_comp {A B C : HSFormal.AsymptoticCategory π X} (φ : A ⟶ B) (ψ : B ⟶ C) :
    AsymptoticCategory.transpose ((CategoryTheory.CategoryStruct.comp φ ψ)) = (CategoryTheory.CategoryStruct.comp (AsymptoticCategory.transpose ψ) (AsymptoticCategory.transpose φ)) := by
  obtain ⟨f, rfl⟩ := exists_rep φ
  obtain ⟨g, rfl⟩ := exists_rep ψ
  rw [← Functor.map_comp, transpose_map, transpose_map, transpose_map,
    HSFormal.AsymptoticObject.transpose_comp, Functor.map_comp]

@[simp]
theorem transpose_add {A B : HSFormal.AsymptoticCategory π X} (φ ψ : A ⟶ B) :
    AsymptoticCategory.transpose (φ + ψ) = AsymptoticCategory.transpose φ + AsymptoticCategory.transpose ψ := by
  obtain ⟨f, rfl⟩ := exists_rep φ
  obtain ⟨g, rfl⟩ := exists_rep ψ
  rw [← Functor.map_add, transpose_map, transpose_map, transpose_map,
    HSFormal.AsymptoticObject.transpose_add, Functor.map_add]

protected def duality : (HSFormal.AsymptoticCategory π X)ᵒᵖ ⥤ HSFormal.AsymptoticCategory π X where
  obj A := A.unop
  map φ := AsymptoticCategory.transpose φ.unop

protected instance duality_additive : (AsymptoticCategory.duality (π := π) (X := X)).Additive where
  map_add := transpose_add _ _

protected abbrev Kar (π : ∀ i, G i →* H) (X : Type u) [MulAction H X] [PseudoEMetricSpace X] :=
  Idempotents.Karoubi (HSFormal.AsymptoticCategory π X)

example : HasFiniteBiproducts (AsymptoticCategory.Kar π X) := inferInstance
example : IsIdempotentComplete (AsymptoticCategory.Kar π X) := inferInstance

end AsymptoticCategory

end HSFormal
end

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3
end

section -- HSFormal.ControlledCategory
namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3

noncomputable section

namespace HSFormal

open Filter Matrix CategoryTheory
open scoped Classical

universe u

private structure ControlledObject (X : Type u) where
  rank : ℕ → ℕ
  label : ∀ i, Fin (rank i) → X

namespace ControlledObject

variable {X : Type u} [PseudoMetricSpace X]

protected abbrev Family (A B : ControlledObject X) : Type :=
  ∀ i, Matrix (Fin (B.rank i)) (Fin (A.rank i)) ℚ

private def NullControlled (A B : ControlledObject X) (f : ControlledObject.Family A B) : Prop :=
  ∃ ε : ℕ → ℝ, (∀ i, 0 ≤ ε i) ∧ Tendsto ε atTop (nhds 0) ∧
    ∀ i, HSFormal.HasPropagationLE (f i) (A.label i) (B.label i) (ε i)

theorem nullControlled_zero (A B : ControlledObject X) :
    NullControlled A B 0 := by
  refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, tendsto_const_nhds, ?_⟩
  intro i b a hba
  exact (hba rfl).elim

theorem nullControlled_id (A : ControlledObject X) :
    NullControlled A A (fun i ↦ (1 : Matrix (Fin (A.rank i)) (Fin (A.rank i)) ℚ)) := by
  refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, tendsto_const_nhds, ?_⟩
  intro i
  simp [HSFormal.HasPropagationLE, HSFormal.MatrixSupportedBy, Matrix.one_apply]

theorem nullControlled_add (A B : ControlledObject X) (f g : ControlledObject.Family A B)
    (hf : NullControlled A B f) (hg : NullControlled A B g) :
    NullControlled A B (f + g) := by
  obtain ⟨ε, hεnonneg, hε, hfbound⟩ := hf
  obtain ⟨δ, hδnonneg, hδ, hgbound⟩ := hg
  refine ⟨fun i ↦ max (ε i) (δ i), ?_, ?_, ?_⟩
  · intro i
    exact (hεnonneg i).trans (le_max_left _ _)
  · simpa using hε.max hδ
  · intro i
    exact hasPropagationLE_add (f i) (g i) (A.label i) (B.label i)
      (ε i) (δ i) (hfbound i) (hgbound i)

theorem nullControlled_neg (A B : ControlledObject X) (f : ControlledObject.Family A B)
    (hf : NullControlled A B f) : NullControlled A B (-f) := by
  obtain ⟨ε, hεnonneg, hε, hfbound⟩ := hf
  refine ⟨ε, hεnonneg, hε, ?_⟩
  intro i b a hba
  change -(f i b a) ≠ 0 at hba
  exact hfbound i b a (neg_ne_zero.mp hba)

theorem nullControlled_scale (A B : ControlledObject X) (c : ℕ → ℚ) (f : ControlledObject.Family A B)
    (hf : NullControlled A B f) :
    NullControlled A B (fun i ↦ c i • f i) := by
  obtain ⟨ε, hεnonneg, hε, hfbound⟩ := hf
  refine ⟨ε, hεnonneg, hε, ?_⟩
  intro i b a hba
  change c i * f i b a ≠ 0 at hba
  exact hfbound i b a (right_ne_zero_of_mul hba)

theorem nullControlled_smul (A B : ControlledObject X) (c : ℚ) (f : ControlledObject.Family A B)
    (hf : NullControlled A B f) : NullControlled A B (c • f) := by
  exact nullControlled_scale A B (fun _ ↦ c) f hf

theorem nullControlled_comp (A B C : ControlledObject X)
    (f : ControlledObject.Family A B) (g : ControlledObject.Family B C)
    (hf : NullControlled A B f) (hg : NullControlled B C g) :
    NullControlled A C (fun i ↦ g i * f i) := by
  obtain ⟨ε, hεnonneg, hε, hfbound⟩ := hf
  obtain ⟨δ, hδnonneg, hδ, hgbound⟩ := hg
  refine ⟨fun i ↦ ε i + δ i, ?_, ?_, ?_⟩
  · intro i
    exact add_nonneg (hεnonneg i) (hδnonneg i)
  · simpa using hε.add hδ
  · intro i
    exact hasPropagationLE_mul (f i) (g i) (A.label i) (B.label i) (C.label i)
      (ε i) (δ i) (hfbound i) (hgbound i)

protected def homSubmodule (A B : ControlledObject X) : Submodule ℚ (ControlledObject.Family A B) where
  carrier := {f | NullControlled A B f}
  zero_mem' := nullControlled_zero A B
  add_mem' := by
    intro f g hf hg
    exact nullControlled_add A B f g hf hg
  smul_mem' := by
    intro c f hf
    exact nullControlled_smul A B c f hf

protected abbrev Hom (A B : ControlledObject X) : Type := ControlledObject.homSubmodule A B

private def controlledScale {A B : ControlledObject X} (c : ℕ → ℚ) (f : ControlledObject.Hom A B) : ControlledObject.Hom A B :=
  ⟨fun i ↦ c i • f.val i, nullControlled_scale A B c f.val f.property⟩

private def controlledId (A : ControlledObject X) : ControlledObject.Hom A A :=
  ⟨fun _ ↦ 1, nullControlled_id A⟩

private def controlledComp {A B C : ControlledObject X} (f : ControlledObject.Hom A B) (g : ControlledObject.Hom B C) : ControlledObject.Hom A C :=
  ⟨fun i ↦ g.val i * f.val i, nullControlled_comp A B C f.val g.val f.property g.property⟩

protected instance controlledObjectCategory : Category.{0} (ControlledObject X) where
  Hom := ControlledObject.Hom
  id := controlledId
  comp := controlledComp
  id_comp f := by
    apply Subtype.ext
    funext i
    exact Matrix.mul_one (f.val i)
  comp_id f := by
    apply Subtype.ext
    funext i
    exact Matrix.one_mul (f.val i)
  assoc f g h := by
    apply Subtype.ext
    funext i
    exact (Matrix.mul_assoc (h.val i) (g.val i) (f.val i)).symm

protected instance controlledObjectPreadditive : Preadditive (ControlledObject X) where
  homGroup A B := inferInstanceAs (AddCommGroup (ControlledObject.Hom A B))
  add_comp A B C f f' g := by
    apply Subtype.ext
    funext i
    exact Matrix.mul_add (g.val i) (f.val i) (f'.val i)
  comp_add A B C f g g' := by
    apply Subtype.ext
    funext i
    exact Matrix.add_mul (g.val i) (g'.val i) (f.val i)

protected instance controlledObjectHomModule (A B : ControlledObject X) : Module ℚ (A ⟶ B) :=
  inferInstanceAs (Module ℚ (ControlledObject.Hom A B))

@[simp]
theorem id_family (A : ControlledObject X) (i : ℕ) :
    (𝟙 A : A ⟶ A).val i = (1 : Matrix (Fin (A.rank i)) (Fin (A.rank i)) ℚ) := rfl

@[simp]
theorem comp_family {A B C : ControlledObject X} (f : A ⟶ B) (g : B ⟶ C) (i : ℕ) :
    ((CategoryTheory.CategoryStruct.comp f g)).val i = g.val i * f.val i := rfl

@[simp]
theorem add_family {A B : ControlledObject X} (f g : A ⟶ B) (i : ℕ) :
    (f + g).val i = f.val i + g.val i := rfl

@[simp]
theorem neg_family {A B : ControlledObject X} (f : A ⟶ B) (i : ℕ) :
    (-f).val i = -(f.val i) := rfl

@[simp]
theorem scale_family {A B : ControlledObject X} (c : ℕ → ℚ) (f : A ⟶ B) (i : ℕ) :
    (controlledScale c f).val i = c i • f.val i := rfl

private def eventualEquality : HomRel (ControlledObject X) :=
  fun _ _ f g ↦ ∀ᶠ i in atTop, f.val i = g.val i

theorem eventualEquality_refl {A B : ControlledObject X} (f : A ⟶ B) :
    eventualEquality f f := Eventually.of_forall fun _ ↦ rfl

theorem eventualEquality_symm {A B : ControlledObject X} {f g : A ⟶ B}
    (h : eventualEquality f g) : eventualEquality g f := by
  exact h.mono (fun _ hi ↦ hi.symm)

theorem eventualEquality_trans {A B : ControlledObject X} {f g h : A ⟶ B}
    (hfg : eventualEquality f g) (hgh : eventualEquality g h) :
    eventualEquality f h := by
  filter_upwards [hfg, hgh] with i hi hj
  exact hi.trans hj

theorem eventualEquality_comp_left {A B C : ControlledObject X}
    (f : A ⟶ B) {g g' : B ⟶ C} (h : eventualEquality g g') :
    eventualEquality ((CategoryTheory.CategoryStruct.comp f g)) ((CategoryTheory.CategoryStruct.comp f g')) := by
  filter_upwards [h] with i hi
  exact congrArg (fun M ↦ M * f.val i) hi

theorem eventualEquality_comp_right {A B C : ControlledObject X}
    {f f' : A ⟶ B} (g : B ⟶ C) (h : eventualEquality f f') :
    eventualEquality ((CategoryTheory.CategoryStruct.comp f g)) ((CategoryTheory.CategoryStruct.comp f' g)) := by
  filter_upwards [h] with i hi
  exact congrArg (fun M ↦ g.val i * M) hi

theorem eventualEquality_add {A B : ControlledObject X}
    (f₁ f₂ g₁ g₂ : A ⟶ B) (hf : eventualEquality f₁ f₂) (hg : eventualEquality g₁ g₂) :
    eventualEquality (f₁ + g₁) (f₂ + g₂) := by
  filter_upwards [hf, hg] with i hi hj
  exact congrArg₂ (fun M N ↦ M + N) hi hj

theorem eventualEquality_scale {A B : ControlledObject X}
    (c : ℕ → ℚ) {f g : A ⟶ B} (h : eventualEquality f g) :
    eventualEquality (controlledScale c f) (controlledScale c g) := by
  filter_upwards [h] with i hi
  exact congrArg (fun M ↦ c i • M) hi

protected instance eventualEqualityCongruence : Congruence (eventualEquality (X := X)) where
  equivalence :=
    ⟨eventualEquality_refl, eventualEquality_symm, eventualEquality_trans⟩
  comp_left := eventualEquality_comp_left
  comp_right := eventualEquality_comp_right

private abbrev TailCategory (X : Type u) [PseudoMetricSpace X] :=
  CategoryTheory.Quotient (eventualEquality (X := X))

protected instance tailCategoryPreadditive : Preadditive (TailCategory X) :=
  CategoryTheory.Quotient.preadditive (eventualEquality (X := X))
    (fun {_ _} f₁ f₂ g₁ g₂ hf hg ↦ eventualEquality_add f₁ f₂ g₁ g₂ hf hg)

private def tailFunctor : ControlledObject X ⥤ TailCategory X :=
  CategoryTheory.Quotient.functor (eventualEquality (X := X))

protected instance tailFunctor_additive : (tailFunctor (X := X)).Additive :=
  CategoryTheory.Quotient.functor_additive (eventualEquality (X := X))
    (fun {_ _} f₁ f₂ g₁ g₂ hf hg ↦ eventualEquality_add f₁ f₂ g₁ g₂ hf hg)

theorem tailFunctor_map_eq_iff {A B : ControlledObject X} (f g : A ⟶ B) :
    (tailFunctor (X := X)).map f = (tailFunctor (X := X)).map g ↔
      ∀ᶠ i in atTop, f.val i = g.val i := by
  exact CategoryTheory.Quotient.functor_map_eq_iff (eventualEquality (X := X)) f g

end ControlledObject

end HSFormal
end

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3
end

section -- HSFormal.FreePoint
namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3

namespace HSFormal

protected def PointwisePeriodicIsPeriodic : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ConnectedSpace M] (f : M ≃ₜ M),
    (∀ x, ∃ k, 0 < k ∧ f^[k] x = x) → ∃ m, 0 < m ∧ ∀ x, f^[m] x = x

variable {p : ℕ} [Fact p.Prime] {X : Type*} [AddAction ℤ_[p] X]

theorem iterate_vadd_one (k : ℕ) (x : X) :
    (fun y : X => (1 : ℤ_[p]) +ᵥ y)^[k] x = (k : ℤ_[p]) +ᵥ x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, vadd_vadd, Nat.cast_succ, add_comm]

theorem exists_pos_nat_mem_stabilizer [TopologicalSpace X] [T2Space X] [ContinuousVAdd ℤ_[p] X]
    (x : X) (hx : AddAction.stabilizer ℤ_[p] x ≠ ⊥) :
    ∃ k : ℕ, 0 < k ∧ (k : ℤ_[p]) ∈ AddAction.stabilizer ℤ_[p] x := by
  obtain ⟨j, hj⟩ := padicClosedSubgroup_eq_power _ (padicStabilizer_isClosed x) hx
  refine ⟨p ^ j, pow_pos (Fact.out : p.Prime).pos j, ?_⟩
  rw [hj]
  change ((p ^ j : ℕ) : ℤ_[p]) ∈ (Ideal.span {(p : ℤ_[p]) ^ j} : Ideal ℤ_[p])
  rw [Nat.cast_pow]
  exact Ideal.mem_span_singleton_self _

theorem exists_stabilizer_eq_bot (hMon : HSFormal.PointwisePeriodicIsPeriodic) {n : ℕ} {M : Type}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ConnectedSpace M]
    [AddAction ℤ_[p] M] [ContinuousVAdd ℤ_[p] M] [FaithfulVAdd ℤ_[p] M] :
    ∃ x : M, AddAction.stabilizer ℤ_[p] x = ⊥ := by
  by_contra hcon
  push Not at hcon
  have hper : ∀ x : M, ∃ k, 0 < k ∧ (Homeomorph.vadd (1 : ℤ_[p]) : M ≃ₜ M)^[k] x = x := by
    intro x
    obtain ⟨k, hk, hkx⟩ := exists_pos_nat_mem_stabilizer x (hcon x)
    exact ⟨k, hk, (iterate_vadd_one k x).trans hkx⟩
  obtain ⟨m, hm, hmx⟩ := hMon n M _ hper
  have hm0 : ((m : ℕ) : ℤ_[p]) = 0 := eq_of_vadd_eq_vadd (P := M) fun x =>
    ((iterate_vadd_one m x).symm.trans (hmx x)).trans (zero_vadd _ x).symm
  exact (Nat.cast_ne_zero.mpr hm.ne') hm0

end HSFormal

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3
end

section -- HSFormal.BoundaryReduction
namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3

open Set Filter Function
open Topology

namespace HSFormal

section TopInterior

variable (d : ℕ) (M : Type*) [TopologicalSpace M]

private def topInterior : Set M :=
  {x | ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d)), x ∈ e.source}

variable {d M}

theorem isOpen_topInterior : IsOpen (topInterior d M) :=
  isOpen_iff_forall_mem_open.2 fun _ ⟨e, hx⟩ => ⟨e.source, fun _ hy => ⟨e, hy⟩, e.open_source, hx⟩

theorem homeomorph_mem_topInterior (h : M ≃ₜ M) {x : M} (hx : x ∈ topInterior d M) :
    h x ∈ topInterior d M := by
  obtain ⟨e, he⟩ := hx
  exact ⟨h.symm.toOpenPartialHomeomorph.trans e, by simpa using he⟩

variable (d M)

private noncomputable def topInteriorChartedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin d)) (topInterior d M) where
  atlas := range fun x : topInterior d M =>
    (x.2.choose).subtypeRestr (s := ⟨topInterior d M, isOpen_topInterior⟩) ⟨x⟩
  chartAt x := (x.2.choose).subtypeRestr (s := ⟨topInterior d M, isOpen_topInterior⟩) ⟨x⟩
  mem_chart_source x := by
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact x.2.choose_spec
  chart_mem_atlas x := mem_range_self x

end TopInterior

section Action

variable {d : ℕ} {M : Type*} [TopologicalSpace M] {G : Type*} [Group G] [MulAction G M]
  [ContinuousConstSMul G M]

theorem smul_mem_topInterior (g : G) {x : M} (hx : x ∈ topInterior d M) :
    g • x ∈ topInterior d M :=
  homeomorph_mem_topInterior (Homeomorph.smul g) hx

variable (d M G) in

private def topInteriorMulAction : MulAction G (topInterior d M) where
  smul g x := ⟨g • x.1, smul_mem_topInterior g x.2⟩
  one_smul x := Subtype.ext (one_smul G x.1)
  mul_smul g h x := Subtype.ext (mul_smul g h x.1)

theorem topInterior_continuousSMul [TopologicalSpace G] [ContinuousSMul G M] :
    letI := topInteriorMulAction d M G
    ContinuousSMul G (topInterior d M) :=
  letI := topInteriorMulAction d M G
  ⟨((continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _)⟩

theorem topInterior_faithfulSMul [T2Space M] [FaithfulSMul G M]
    (hdense : Dense (topInterior d M)) :
    letI := topInteriorMulAction d M G
    FaithfulSMul G (topInterior d M) := by
  letI := topInteriorMulAction d M G
  refine ⟨fun {g₁ g₂} h => eq_of_smul_eq_smul (α := M) fun y => ?_⟩
  have := (continuous_const_smul g₁).ext_on hdense (continuous_const_smul g₂)
    fun x hx => congrArg Subtype.val (h ⟨x, hx⟩)
  exact congrFun this y

end Action

section ActionAdd
variable {d : ℕ} {M : Type*} [TopologicalSpace M] {G : Type*} [AddGroup G] [AddAction G M]
  [ContinuousConstVAdd G M]
theorem vadd_mem_topInterior (g : G) {x : M} (hx : x ∈ topInterior d M) :
    g +ᵥ x ∈ topInterior d M :=
  homeomorph_mem_topInterior (Homeomorph.vadd g) hx
variable (d M G) in
private def topInteriorAddAction : AddAction G (topInterior d M) where
  vadd g x := ⟨g +ᵥ x.1, vadd_mem_topInterior g x.2⟩
  zero_vadd x := Subtype.ext (zero_vadd G x.1)
  add_vadd g h x := Subtype.ext (add_vadd g h x.1)
theorem topInterior_continuousVAdd [TopologicalSpace G] [ContinuousVAdd G M] :
    letI := topInteriorAddAction d M G
    ContinuousVAdd G (topInterior d M) :=
  letI := topInteriorAddAction d M G
  ⟨((continuous_fst.vadd (continuous_subtype_val.comp continuous_snd)).subtype_mk _)⟩
theorem topInterior_faithfulVAdd [T2Space M] [FaithfulVAdd G M]
    (hdense : Dense (topInterior d M)) :
    letI := topInteriorAddAction d M G
    FaithfulVAdd G (topInterior d M) := by
  letI := topInteriorAddAction d M G
  refine ⟨fun {g₁ g₂} h => eq_of_vadd_eq_vadd fun (y : M) => ?_⟩
  have := (continuous_const_vadd g₁).ext_on hdense (continuous_const_vadd g₂)
    fun x hx => congrArg Subtype.val (h ⟨x, hx⟩)
  exact congrFun this y
end ActionAdd

section HalfSpace

variable {d : ℕ} [NeZero d]

protected def posHalf (d : ℕ) [NeZero d] : Set (EuclideanHalfSpace d) := {z | 0 < z.1 0}

theorem isOpen_posHalf : IsOpen (HSFormal.posHalf d) :=
  isOpen_lt continuous_const (by fun_prop)

theorem posHalf_isOpenEmbedding :
    IsOpenEmbedding (fun z : HSFormal.posHalf d => (z.1.1 : EuclideanSpace ℝ (Fin d))) := by
  refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
  have : range (fun z : HSFormal.posHalf d => (z.1.1 : EuclideanSpace ℝ (Fin d))) =
      {v | 0 < v 0} := by
    ext v
    refine ⟨?_, fun hv => ⟨⟨⟨v, hv.le⟩, hv⟩, rfl⟩⟩
    rintro ⟨z, rfl⟩
    exact z.2
  rw [this]
  exact isOpen_lt continuous_const (by fun_prop)

protected instance : Nonempty (HSFormal.posHalf d) :=
  ⟨⟨⟨EuclideanSpace.single 0 1, by simp⟩, by simp [HSFormal.posHalf]⟩⟩

private noncomputable def posHalfChart (d : ℕ) [NeZero d] :
    OpenPartialHomeomorph (EuclideanHalfSpace d) (EuclideanSpace ℝ (Fin d)) :=
  (posHalf_isOpenEmbedding.toOpenPartialHomeomorph _).lift_openEmbedding
    isOpen_posHalf.isOpenEmbedding_subtypeVal

theorem posHalf_subset_source : HSFormal.posHalf d ⊆ (posHalfChart d).source :=
  fun z hz => ⟨⟨z, hz⟩, mem_univ _, rfl⟩

theorem exists_path_posHalf (z : EuclideanHalfSpace d) :
    ∃ f : ℝ → EuclideanHalfSpace d, Continuous f ∧ f 0 = z ∧ ∀ t, 0 < t → f t ∈ HSFormal.posHalf d := by
  refine ⟨fun t => ⟨z.1 + max t 0 • EuclideanSpace.single 0 1, ?_⟩, ?_, ?_, ?_⟩
  · have := z.2
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ite_true,
      smul_eq_mul, mul_one]
    positivity
  · exact (continuous_const.add ((continuous_id.max continuous_const).smul
      continuous_const)).subtype_mk _
  · ext1; simp
  · intro t ht
    have := z.2
    simp only [HSFormal.posHalf, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply,
      PiLp.single_apply, ite_true, smul_eq_mul, mul_one, max_eq_left ht.le]
    linarith

theorem symm_image_subset_closure {M : Type*} [TopologicalSpace M]
    (c : OpenPartialHomeomorph M (EuclideanHalfSpace d)) {B : Set (EuclideanHalfSpace d)}
    (hB : IsOpen B) (hBt : B ⊆ c.target) :
    c.symm '' B ⊆ closure (c.symm '' (B ∩ HSFormal.posHalf d)) := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨f, hf, hf0, hpos⟩ := exists_path_posHalf z
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 z) := hf0 ▸ hf.continuousAt.continuousWithinAt.tendsto
  refine mem_closure_of_tendsto ((c.continuousAt_symm (hBt hz)).tendsto.comp hlim) ?_
  filter_upwards [hlim (hB.mem_nhds hz), self_mem_nhdsWithin] with t hB' ht
  exact ⟨f t, ⟨hB', hpos t ht⟩, rfl⟩

theorem symm_image_posHalf_subset_topInterior {M : Type*} [TopologicalSpace M]
    (c : OpenPartialHomeomorph M (EuclideanHalfSpace d)) :
    c.symm '' (c.target ∩ HSFormal.posHalf d) ⊆ topInterior d M := by
  rintro _ ⟨z, ⟨hzt, hzp⟩, rfl⟩
  refine ⟨c.trans (posHalfChart d), ?_⟩
  simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage]
  exact ⟨c.map_target hzt, by rw [c.right_inv hzt]; exact posHalf_subset_source hzp⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]

theorem dense_topInterior : Dense (topInterior d M) := by
  intro x
  set c := chartAt (EuclideanHalfSpace d) x
  have hx : x ∈ c.symm '' c.target := ⟨c x, c.map_source (mem_chart_source _ x), c.left_inv
    (mem_chart_source _ x)⟩
  exact closure_mono (symm_image_posHalf_subset_topInterior c)
    (symm_image_subset_closure c c.open_target subset_rfl hx)

theorem exists_isPreconnected_inter_topInterior (x : M) :
    ∃ N : Set M, IsOpen N ∧ x ∈ N ∧ IsPreconnected (N ∩ topInterior d M) := by
  set c := chartAt (EuclideanHalfSpace d) x
  have hxs : x ∈ c.source := mem_chart_source _ x
  obtain ⟨t, ht, htt⟩ : ∃ t ∈ 𝓝 (c x).1, Subtype.val ⁻¹' t ⊆ c.target := by
    have := c.open_target.mem_nhds (c.map_source hxs)
    erw [nhds_subtype, mem_comap] at this; exact this
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 ht
  set B : Set (EuclideanHalfSpace d) := Subtype.val ⁻¹' Metric.ball (c x).1 r
  have hB : IsOpen B := Metric.isOpen_ball.preimage continuous_subtype_val
  have hBt : B ⊆ c.target := (preimage_mono hrt).trans htt
  have hpc : IsPreconnected (B ∩ HSFormal.posHalf d) := by
    erw [← IsInducing.subtypeVal.isPreconnected_image]
    have : Subtype.val '' (B ∩ HSFormal.posHalf d) = Metric.ball (c x).1 r ∩ {v | 0 < v 0} := by
      ext v
      refine ⟨?_, fun hv => ⟨⟨v, hv.2.le⟩, ⟨hv.1, hv.2⟩, rfl⟩⟩
      rintro ⟨z, ⟨hzB, hzp⟩, rfl⟩
      exact ⟨hzB, hzp⟩
    have hconv : Convex ℝ {v : EuclideanSpace ℝ (Fin d) | 0 < v 0} :=
      convex_halfSpace_gt (f := fun v : EuclideanSpace ℝ (Fin d) => v 0)
        ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0
    have h2 : IsPreconnected
        (Metric.ball (c x).1 r ∩ {v : EuclideanSpace ℝ (Fin d) | 0 < v 0}) :=
      ((convex_ball _ _).inter hconv).isPreconnected
    convert h2 using 1
    exact this
  refine ⟨c.source ∩ c ⁻¹' B, c.isOpen_inter_preimage hB, ⟨hxs, ?_⟩, ?_⟩
  · simp [B, hr]
  rw [← c.symm_image_eq_source_inter_preimage hBt]
  refine (hpc.image _ (c.continuousOn_symm.mono (inter_subset_left.trans hBt))).subset_closure
    (subset_inter (image_mono inter_subset_left) ?_)
    (inter_subset_left.trans (symm_image_subset_closure c hB hBt))
  exact (image_mono (inter_subset_inter_left _ hBt)).trans
    (symm_image_posHalf_subset_topInterior c)

end HalfSpace

theorem isPreconnected_of_dense_of_local {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {I : Set X} (hI : Dense I) (hloc : ∀ x, ∃ N, IsOpen N ∧ x ∈ N ∧ IsPreconnected (N ∩ I)) :
    IsPreconnected I := by
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv hIuv hIuv'
  by_contra hcon
  rw [not_or, not_subset, not_subset] at hcon
  obtain ⟨⟨b, hbI, hbu⟩, ⟨a, haI, hav⟩⟩ := hcon
  let A := {x | ∃ N, IsOpen N ∧ x ∈ N ∧ N ∩ I ⊆ u}
  let B := {x | ∃ N, IsOpen N ∧ x ∈ N ∧ N ∩ I ⊆ v}
  have hA : IsOpen A := isOpen_iff_forall_mem_open.2 fun x ⟨N, hN, hxN, hNu⟩ =>
    ⟨N, fun y hy => ⟨N, hN, hy, hNu⟩, hN, hxN⟩
  have hB : IsOpen B := isOpen_iff_forall_mem_open.2 fun x ⟨N, hN, hxN, hNv⟩ =>
    ⟨N, fun y hy => ⟨N, hN, hy, hNv⟩, hN, hxN⟩
  have hcover : univ ⊆ A ∪ B := by
    intro x _
    obtain ⟨N, hN, hxN, hpc⟩ := hloc x
    rcases isPreconnected_iff_subset_of_disjoint.1 hpc u v hu hv
        (fun y hy => hIuv hy.2)
        (eq_empty_of_subset_empty fun y ⟨⟨_, hyI⟩, hyuv⟩ =>
          hIuv' ▸ (⟨hyI, hyuv⟩ : y ∈ I ∩ (u ∩ v))) with h | h
    · exact Or.inl ⟨N, hN, hxN, h⟩
    · exact Or.inr ⟨N, hN, hxN, h⟩
  have huA : (univ ∩ A).Nonempty := by
    have hau : a ∈ u := ((hIuv haI).resolve_right hav)
    exact ⟨a, mem_univ _, u, hu, hau, inter_subset_left⟩
  have hvB : (univ ∩ B).Nonempty := by
    have hbv : b ∈ v := ((hIuv hbI).resolve_left hbu)
    exact ⟨b, mem_univ _, v, hv, hbv, inter_subset_left⟩
  obtain ⟨x, -, ⟨N₁, hN₁, hx₁, h₁⟩, ⟨N₂, hN₂, hx₂, h₂⟩⟩ :=
    isPreconnected_univ A B hA hB hcover huA hvB
  obtain ⟨y, ⟨hy₁, hy₂⟩, hyI⟩ := hI.inter_open_nonempty (N₁ ∩ N₂) (hN₁.inter hN₂) ⟨x, hx₁, hx₂⟩
  have : y ∈ I ∩ (u ∩ v) := ⟨hyI, h₁ ⟨hy₁, hyI⟩, h₂ ⟨hy₂, hyI⟩⟩
  rw [hIuv'] at this
  exact this

section Assembly

variable {d : ℕ} [NeZero d] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace d) M] [ConnectedSpace M]

theorem connectedSpace_topInterior : ConnectedSpace (topInterior d M) := by
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  have hd := dense_topInterior (d := d) (M := M)
  obtain ⟨x, hx⟩ := hd.nonempty
  exact isConnected_iff_connectedSpace.mp
    ⟨⟨x, hx⟩, isPreconnected_of_dense_of_local hd exists_isPreconnected_inter_topInterior⟩

end Assembly

theorem hilbertSmithWithBoundary_of_hilbertSmith (h : HSFormal.HilbertSmith) :
    HSFormal.HilbertSmithWithBoundary := by
  intro n M _ _ _ _ _ G _ _ _ _ _ _ _ _ _
  letI := topInteriorChartedSpace (n + 1) M
  haveI := connectedSpace_topInterior (d := n + 1) (M := M)
  letI := topInteriorMulAction (n + 1) M G
  haveI := topInterior_continuousSMul (d := n + 1) (M := M) (G := G)
  haveI := topInterior_faithfulSMul (d := n + 1) (M := M) (G := G) dense_topInterior
  exact h (n + 1) (topInterior (n + 1) M) G

theorem padicExclusionWithBoundary_of_padicExclusion (h : HSFormal.PadicExclusion) :
    HSFormal.PadicExclusionWithBoundary := by
  intro p _ n M _ _ _ _ _ _ _ hfaith
  letI := topInteriorChartedSpace (n + 1) M
  haveI := connectedSpace_topInterior (d := n + 1) (M := M)
  letI := topInteriorAddAction (n + 1) M ℤ_[p]
  haveI := topInterior_continuousVAdd (d := n + 1) (M := M) (G := ℤ_[p])
  haveI := topInterior_faithfulVAdd (d := n + 1) (M := M) (G := ℤ_[p]) dense_topInterior
  exact h p (n + 1) (topInterior (n + 1) M) inferInstance

theorem hilbertSmith_all_of_padicExclusion (hNSS : HSFormal.NSSIsLie) (hLee : HSFormal.CompactNonLieContainsPadic)
    (hNewman : HSFormal.UniformNewman) (hP : HSFormal.PadicExclusion) :
    HSFormal.HilbertSmith ∧ HSFormal.HilbertSmithWithBoundary ∧ HSFormal.PadicExclusionWithBoundary :=
  have hHS := hilbertSmith_of_padicExclusion hNSS hLee hNewman hP
  ⟨hHS, hilbertSmithWithBoundary_of_hilbertSmith hHS,
    padicExclusionWithBoundary_of_padicExclusion hP⟩

end HSFormal

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3
end

section -- HSFormal.AsymptoticSupport
namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3

noncomputable section

namespace HSFormal

open Filter Matrix CategoryTheory CategoryTheory.Limits Metric
open scoped Classical ENNReal Topology Pointwise

universe u

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)]
  {π : ∀ i, G i →* H} {X : Type u} [MulAction H X] [PseudoEMetricSpace X]

namespace AsymptoticObject

variable (S : Set X) (M : HSFormal.AsymptoticObject π X)

protected def supportDist (i : ℕ) : ℝ≥0∞ :=
  ⨆ b, infEDist (M.fullLabel i b) S

private def orbitDist (i : ℕ) (k : Fin (M.rank i)) : ℝ≥0∞ :=
  ⨆ g, infEDist (M.fullLabel i (k, g)) S

protected def IsSupported : Prop :=
  Tendsto (M.supportDist S) atTop (𝓝 0)

protected def endpointDist (S : Set X) {M N : HSFormal.AsymptoticObject π X} (f : AsymptoticObject.Family M N) (i : ℕ) : ℝ≥0∞ :=
  ⨆ (c) (a) (_ : f i c a ≠ 0), max (infEDist (N.fullLabel i c) S) (infEDist (M.fullLabel i a) S)

variable {S M}

theorem infEDist_le_supportDist (i : ℕ) (b : Fin (M.rank i) × G i) :
    infEDist (M.fullLabel i b) S ≤ M.supportDist S i :=
  le_iSup (fun b ↦ infEDist (M.fullLabel i b) S) b

theorem infEDist_le_orbitDist (i : ℕ) (k : Fin (M.rank i)) (g : G i) :
    infEDist (M.fullLabel i (k, g)) S ≤ M.orbitDist S i k :=
  le_iSup (fun g ↦ infEDist (M.fullLabel i (k, g)) S) g

theorem orbitDist_le_supportDist (i : ℕ) (k : Fin (M.rank i)) :
    M.orbitDist S i k ≤ M.supportDist S i :=
  iSup_le fun g ↦ infEDist_le_supportDist i (k, g)

theorem IsSupported.mono {T : Set X} (hST : S ⊆ T) (hM : M.IsSupported S) : M.IsSupported T :=
  tendsto_zero_of_le hM fun _ ↦ iSup_mono fun _ ↦ infEDist_anti hST

theorem isSupported_zeroObj : (AsymptoticObject.zeroObj : HSFormal.AsymptoticObject π X).IsSupported S :=
  tendsto_zero_of_forall_eq_zero fun i ↦ by
    simp only [AsymptoticObject.supportDist]
    exact le_antisymm (iSup_le fun b ↦ b.1.elim0) bot_le

theorem supportDist_biprodObj_le (N : HSFormal.AsymptoticObject π X) (i : ℕ) :
    (biprodObj M N).supportDist S i ≤ max (M.supportDist S i) (N.supportDist S i) := by
  refine iSup_le fun b ↦ ?_
  obtain ⟨k, g⟩ := b
  refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) k
  · refine le_trans (le_of_eq ?_) ((infEDist_le_supportDist (M := M) i (k, g)).trans
      (le_max_left _ _))
    simp [AsymptoticObject.fullLabel, biprodObj]
  · refine le_trans (le_of_eq ?_) ((infEDist_le_supportDist (M := N) i (k, g)).trans
      (le_max_right _ _))
    simp [AsymptoticObject.fullLabel, biprodObj]

theorem IsSupported.biprodObj {N : HSFormal.AsymptoticObject π X} (hM : M.IsSupported S)
    (hN : N.IsSupported S) : (biprodObj M N).IsSupported S :=
  tendsto_zero_of_le (by simpa using hM.max hN) (supportDist_biprodObj_le N)

theorem endpointDist_le_iff {N : HSFormal.AsymptoticObject π X} {f : AsymptoticObject.Family M N} {i : ℕ} {r : ℝ≥0∞} :
    AsymptoticObject.endpointDist S f i ≤ r ↔ ∀ c a, f i c a ≠ 0 →
      infEDist (N.fullLabel i c) S ≤ r ∧ infEDist (M.fullLabel i a) S ≤ r := by
  simp only [AsymptoticObject.endpointDist, iSup_le_iff, max_le_iff]

theorem endpointDist_le_of_supported {N : HSFormal.AsymptoticObject π X} (f : AsymptoticObject.Family M N) (i : ℕ) :
    AsymptoticObject.endpointDist S f i ≤ max (N.supportDist S i) (M.supportDist S i) :=
  endpointDist_le_iff.mpr fun c a _ ↦
    ⟨(infEDist_le_supportDist i c).trans (le_max_left _ _),
      (infEDist_le_supportDist i a).trans (le_max_right _ _)⟩

variable [∀ i, Fintype (G i)]

theorem orbitDist_target_le {N : HSFormal.AsymptoticObject π X} (f : M ⟶ N) (i : ℕ)
    (c : Fin (N.rank i) × G i) (a : Fin (M.rank i) × G i) (h : f.1 i c a ≠ 0) :
    N.orbitDist S i c.1 ≤ M.orbitDist S i a.1 + AsymptoticObject.propSeq M N f.1 i := by
  refine iSup_le fun g ↦ ?_
  set x := g * c.2⁻¹
  have hc : ((c.1, x * c.2) : Fin (N.rank i) × G i) = (c.1, g) := by simp [x]
  have h' : f.1 i (c.1, x * c.2) (a.1, x * a.2) ≠ 0 := by rwa [equivariant f i x c a]
  rw [← hc]
  calc infEDist (N.fullLabel i (c.1, x * c.2)) S
      ≤ infEDist (M.fullLabel i (a.1, x * a.2)) S +
          edist (N.fullLabel i (c.1, x * c.2)) (M.fullLabel i (a.1, x * a.2)) :=
        infEDist_le_infEDist_add_edist
    _ ≤ M.orbitDist S i a.1 + AsymptoticObject.propSeq M N f.1 i :=
        add_le_add (infEDist_le_orbitDist i a.1 _) (edist_le_prop h')

theorem orbitDist_source_le {N : HSFormal.AsymptoticObject π X} (f : M ⟶ N) (i : ℕ)
    (c : Fin (N.rank i) × G i) (a : Fin (M.rank i) × G i) (h : f.1 i c a ≠ 0) :
    M.orbitDist S i a.1 ≤ N.orbitDist S i c.1 + AsymptoticObject.propSeq M N f.1 i := by
  have h' : (AsymptoticObject.transpose f).1 i a c ≠ 0 := h
  have := orbitDist_target_le (S := S) (AsymptoticObject.transpose f) i a c h'
  simpa [AsymptoticObject.propSeq, prop_transpose] using this

end AsymptoticObject

open AsymptoticObject

variable [∀ i, Fintype (G i)]

namespace AsymptoticCategory

variable (S : Set X)

protected def supportProperty : ObjectProperty (HSFormal.AsymptoticCategory π X) :=
  fun A ↦ A.as.IsSupported S

variable (π) in

protected abbrev SupportCategory :=
  (AsymptoticCategory.supportProperty (π := π) S).FullSubcategory

protected def InIdeal {A B : HSFormal.AsymptoticCategory π X} (φ : A ⟶ B) : Prop :=
  ∃ (W : HSFormal.AsymptoticCategory π X) (_ : AsymptoticCategory.supportProperty S W) (u : A ⟶ W) (v : W ⟶ B), φ = (CategoryTheory.CategoryStruct.comp u v)

variable {S}

theorem supportProperty_functor_obj {M : HSFormal.AsymptoticObject π X} :
    AsymptoticCategory.supportProperty S (AsymptoticCategory.functor.obj M) ↔ M.IsSupported S := Iff.rfl

theorem isZero_of_isSupported_empty {M : HSFormal.AsymptoticObject π X} (hM : M.IsSupported ∅) :
    IsZero (AsymptoticCategory.functor.obj M) := by
  refine (IsZero.iff_id_eq_zero _).mpr ?_
  rw [← CategoryTheory.Functor.map_id, ← AsymptoticCategory.functor.map_zero M M, functor_map_eq_iff]
  filter_upwards [(tendsto_order.1 hM).2 1 one_pos] with i hi
  ext b
  exfalso
  have := (infEDist_le_supportDist (S := ∅) i (b.1, 1)).trans_lt hi
  simp at this

theorem InIdeal.zero (A B : HSFormal.AsymptoticCategory π X) : AsymptoticCategory.InIdeal S (0 : A ⟶ B) :=
  ⟨AsymptoticCategory.functor.obj AsymptoticObject.zeroObj, isSupported_zeroObj, 0, 0, by simp⟩

theorem InIdeal.comp_left {A B C : HSFormal.AsymptoticCategory π X} (ψ : A ⟶ B) {φ : B ⟶ C}
    (h : AsymptoticCategory.InIdeal S φ) : AsymptoticCategory.InIdeal S ((CategoryTheory.CategoryStruct.comp ψ φ)) := by
  obtain ⟨W, hW, u, v, rfl⟩ := h
  exact ⟨W, hW, (CategoryTheory.CategoryStruct.comp ψ u), v, by simp⟩

theorem InIdeal.comp_right {A B C : HSFormal.AsymptoticCategory π X} {φ : A ⟶ B} (ψ : B ⟶ C)
    (h : AsymptoticCategory.InIdeal S φ) : AsymptoticCategory.InIdeal S ((CategoryTheory.CategoryStruct.comp φ ψ)) := by
  obtain ⟨W, hW, u, v, rfl⟩ := h
  exact ⟨W, hW, u, (CategoryTheory.CategoryStruct.comp v ψ), by simp⟩

theorem InIdeal.neg {A B : HSFormal.AsymptoticCategory π X} {φ : A ⟶ B} (h : AsymptoticCategory.InIdeal S φ) :
    AsymptoticCategory.InIdeal S (-φ) := by
  obtain ⟨W, hW, u, v, rfl⟩ := h
  exact ⟨W, hW, u, -v, by simp⟩

theorem InIdeal.smul (c : ℚ) {A B : HSFormal.AsymptoticCategory π X} {φ : A ⟶ B} (h : AsymptoticCategory.InIdeal S φ) :
    AsymptoticCategory.InIdeal S (c • φ) := by
  obtain ⟨W, hW, u, v, rfl⟩ := h
  exact ⟨W, hW, u, c • v, by simp⟩

theorem InIdeal.add {A B : HSFormal.AsymptoticCategory π X} {φ ψ : A ⟶ B} (hφ : AsymptoticCategory.InIdeal S φ)
    (hψ : AsymptoticCategory.InIdeal S ψ) : AsymptoticCategory.InIdeal S (φ + ψ) := by
  obtain ⟨W, hW, u, v, rfl⟩ := hφ
  obtain ⟨W', hW', u', v', rfl⟩ := hψ
  let b := AsymptoticCategory.biprodBicone W W'
  refine ⟨b.pt, AsymptoticObject.IsSupported.biprodObj hW hW', (CategoryTheory.CategoryStruct.comp u b.inl) + (CategoryTheory.CategoryStruct.comp u' b.inr),
    (CategoryTheory.CategoryStruct.comp b.fst v) + (CategoryTheory.CategoryStruct.comp b.snd v'), ?_⟩
  simp [b]

theorem InIdeal.sub {A B : HSFormal.AsymptoticCategory π X} {φ ψ : A ⟶ B} (hφ : AsymptoticCategory.InIdeal S φ)
    (hψ : AsymptoticCategory.InIdeal S ψ) : AsymptoticCategory.InIdeal S (φ - ψ) := by
  simpa [sub_eq_add_neg] using hφ.add hψ.neg

theorem InIdeal.mono {T : Set X} (hST : S ⊆ T) {A B : HSFormal.AsymptoticCategory π X} {φ : A ⟶ B}
    (h : AsymptoticCategory.InIdeal S φ) : AsymptoticCategory.InIdeal T φ := by
  obtain ⟨W, hW, u, v, rfl⟩ := h
  exact ⟨W, AsymptoticObject.IsSupported.mono hST hW, u, v, rfl⟩

theorem inIdeal_map_iff {M N : HSFormal.AsymptoticObject π X} (f : M ⟶ N) :
    AsymptoticCategory.InIdeal S (AsymptoticCategory.functor.map f) ↔ Tendsto (AsymptoticObject.endpointDist S f.1) atTop (𝓝 0) := by
  constructor
  · rintro ⟨W, hW, u, v, huv⟩
    obtain ⟨u, rfl⟩ := exists_rep u
    obtain ⟨v, rfl⟩ := exists_rep v
    rw [← Functor.map_comp, functor_map_eq_iff] at huv
    refine tendsto_zero_of_eventually_le
      (by simpa using (hW.add (tendsto_propSeq u)).add (tendsto_propSeq v)) ?_
    filter_upwards [huv] with i hi
    refine endpointDist_le_iff.mpr fun c a hca ↦ ?_
    rw [hi, comp_val] at hca
    obtain ⟨w, hvw, huw⟩ := matrix_mul_entry_nonzero_witness _ _ c a hca
    constructor
    · calc infEDist (N.fullLabel i c) S
          ≤ infEDist (W.as.fullLabel i w) S + edist (N.fullLabel i c) (W.as.fullLabel i w) :=
            infEDist_le_infEDist_add_edist
        _ ≤ W.as.supportDist S i + AsymptoticObject.propSeq W.as N v.1 i :=
            add_le_add (infEDist_le_supportDist i w) (edist_le_prop hvw)
        _ ≤ _ := by
            rw [add_assoc]
            exact add_le_add le_rfl le_add_self
    · calc infEDist (M.fullLabel i a) S
          ≤ infEDist (W.as.fullLabel i w) S + edist (M.fullLabel i a) (W.as.fullLabel i w) :=
            infEDist_le_infEDist_add_edist
        _ ≤ W.as.supportDist S i + AsymptoticObject.propSeq M W.as u.1 i := by
            rw [edist_comm]
            exact add_le_add (infEDist_le_supportDist i w) (edist_le_prop huw)
        _ ≤ _ := le_self_add
  · intro hf
    let P : ∀ i, Fin (M.rank i) → Prop := fun i k ↦ ∃ c g, f.1 i c (k, g) ≠ 0
    refine ⟨AsymptoticCategory.functor.obj (M.restrict P), ?_, AsymptoticCategory.functor.map (M.restrictEmb P).proj,
      AsymptoticCategory.functor.map ((CategoryTheory.CategoryStruct.comp ((M.restrictEmb P).incl) f)), ?_⟩
    · refine tendsto_zero_of_le hf fun i ↦ iSup_le fun b ↦ ?_
      obtain ⟨c, g, hcg⟩ := ((M.mem_range_restrictEmb P i _).mp ⟨b.1, rfl⟩)
      set k := (M.restrictEmb P).toFun i b.1
      set x := b.2 * g⁻¹
      have h' : f.1 i (c.1, x * c.2) (k, x * g) ≠ 0 := by rwa [equivariant f i x c (k, g)]
      have hb : (M.restrict P).fullLabel i b = M.fullLabel i (k, x * g) := by
        simp [x, k, AsymptoticObject.fullLabel, (M.restrictEmb P).label_toFun]
      change infEDist ((M.restrict P).fullLabel i b) S ≤ _
      rw [hb]
      exact ((endpointDist_le_iff.mp le_rfl) _ _ h').2
    · rw [← Functor.map_comp, ← Category.assoc, restrict_proj_incl]
      congr 1
      refine hom_ext fun i ↦ ?_
      ext c a
      simp only [comp_val, diagProj_val, mul_diagonal]
      by_cases ha : P i a.1
      · simp [ha]
      · have : f.1 i c a = 0 := by
          by_contra h
          exact ha ⟨c, a.2, h⟩
        simp [ha, this]

variable (S) in

protected def idealRel : HomRel (HSFormal.AsymptoticCategory π X) :=
  fun _ _ φ ψ ↦ AsymptoticCategory.InIdeal S (φ - ψ)

protected instance idealRel_congruence : Congruence (AsymptoticCategory.idealRel (π := π) S) where
  equivalence := ⟨fun _ ↦ by simpa [AsymptoticCategory.idealRel] using AsymptoticCategory.InIdeal.zero _ _,
    fun h ↦ by simpa [AsymptoticCategory.idealRel] using h.neg, fun h h' ↦ by simpa [AsymptoticCategory.idealRel] using h.add h'⟩
  comp_left φ _ _ h := by simpa [AsymptoticCategory.idealRel, Preadditive.comp_sub] using h.comp_left φ
  comp_right ψ h := by simpa [AsymptoticCategory.idealRel, Preadditive.sub_comp] using h.comp_right ψ

end AsymptoticCategory

open AsymptoticCategory

variable (π) in

protected abbrev ExteriorCategory (Z : Set X) :=
  CategoryTheory.Quotient (AsymptoticCategory.idealRel (π := π) Z)

namespace ExteriorCategory

variable {Z : Set X}

protected instance preadditive : Preadditive (HSFormal.ExteriorCategory π Z) :=
  Quotient.preadditive _ fun _ _ _ _ _ _ h h' ↦ by
    simpa [AsymptoticCategory.idealRel, add_sub_add_comm] using h.add h'

protected abbrev functor : HSFormal.AsymptoticCategory π X ⥤ HSFormal.ExteriorCategory π Z :=
  Quotient.functor _

protected instance functor_additive : (ExteriorCategory.functor (π := π) (Z := Z)).Additive :=
  Quotient.functor_additive _ _

protected instance linear : Linear ℚ (HSFormal.ExteriorCategory π Z) :=
  Quotient.linear ℚ _ fun c _ _ _ _ h ↦ by simpa [AsymptoticCategory.idealRel, ← smul_sub] using h.smul c

theorem functor_map_eq_iff {A B : HSFormal.AsymptoticCategory π X} (φ ψ : A ⟶ B) :
    (ExteriorCategory.functor (Z := Z)).map φ = ExteriorCategory.functor.map ψ ↔ AsymptoticCategory.InIdeal Z (φ - ψ) :=
  Quotient.functor_map_eq_iff _ φ ψ

end ExteriorCategory

namespace AsymptoticCategory

variable {S Z : Set X}

theorem eventually_eq_zero_of_separated (hSZ : 0 < ⨅ (s ∈ S) (z ∈ Z), edist s z)
    {M N : HSFormal.AsymptoticObject π X} (f : M ⟶ N) (hM : M.IsSupported S)
    (hf : Tendsto (AsymptoticObject.endpointDist Z f.1) atTop (𝓝 0)) : ∀ᶠ i in atTop, f.1 i = 0 := by
  set δ := ⨅ (s ∈ S) (z ∈ Z), edist s z
  have hε : 0 < δ / 2 := ENNReal.half_pos hSZ.ne'
  filter_upwards [(tendsto_order.1 hM).2 _ hε, (tendsto_order.1 hf).2 _ hε] with i hMi hfi
  ext c a
  by_contra hca
  obtain ⟨s, hs, hxs⟩ := infEDist_lt_iff.mp ((infEDist_le_supportDist i a).trans_lt hMi)
  obtain ⟨z, hz, hxz⟩ := infEDist_lt_iff.mp
    ((((endpointDist_le_iff.mp le_rfl) c a hca).2).trans_lt hfi)
  have hδ : δ ≤ edist s z := (iInf₂_le s hs).trans (iInf₂_le z hz)
  have : edist s z < δ := by
    calc edist s z ≤ edist s (M.fullLabel i a) + edist (M.fullLabel i a) z := edist_triangle _ _ _
      _ < δ / 2 + δ / 2 := by
          rw [edist_comm] at hxs
          exact ENNReal.add_lt_add hxs hxz
      _ = δ := ENNReal.add_halves δ
  exact (this.trans_le hδ).false

variable (S Z) in

private def separationFunctor : AsymptoticCategory.SupportCategory π S ⥤ HSFormal.ExteriorCategory π Z :=
  (AsymptoticCategory.supportProperty S).ι ⋙ HSFormal.ExteriorCategory.functor

protected instance separationFunctor_full : (separationFunctor (π := π) S Z).Full where
  map_surjective {_ _} φ := by
    obtain ⟨ψ, rfl⟩ := (HSFormal.ExteriorCategory.functor (Z := Z)).map_surjective φ
    exact ⟨ObjectProperty.homMk ψ, rfl⟩

theorem separationFunctor_faithful (hSZ : 0 < ⨅ (s ∈ S) (z ∈ Z), edist s z) :
    (separationFunctor (π := π) S Z).Faithful where
  map_injective {A B} φ ψ h := by
    ext1
    change HSFormal.ExteriorCategory.functor.map φ.hom = HSFormal.ExteriorCategory.functor.map ψ.hom at h
    rw [HSFormal.ExteriorCategory.functor_map_eq_iff] at h
    obtain ⟨f, hf⟩ := exists_rep (φ.hom - ψ.hom)
    rw [← hf, inIdeal_map_iff] at h
    rw [← sub_eq_zero, ← hf, functor_map_eq_zero_iff]
    exact eventually_eq_zero_of_separated hSZ f A.property h

theorem separationFunctor_fullyFaithful (hSZ : 0 < ⨅ (s ∈ S) (z ∈ Z), edist s z) :
    Nonempty (separationFunctor (π := π) S Z).FullyFaithful := by
  haveI := separationFunctor_faithful (π := π) hSZ
  exact ⟨Functor.FullyFaithful.ofFullyFaithful _⟩

end AsymptoticCategory

section Excision

variable [CompactSpace X] {A B : Set X}

theorem exists_pos_infEDist_inter (hA : IsClosed A) (hB : IsClosed B) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x, infEDist x A < δ → infEDist x B < δ → infEDist x (A ∩ B) < ε := by
  set K := {x | ε ≤ infEDist x (A ∩ B)}
  have hK : IsCompact K := (isClosed_le continuous_const continuous_infEDist).isCompact
  rcases K.eq_empty_or_nonempty with hK0 | hKne
  · refine ⟨1, one_pos, fun x _ _ ↦ not_le.mp fun hx ↦ ?_⟩
    have : x ∈ K := hx
    simp [hK0] at this
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hKne
    ((continuous_infEDist.max continuous_infEDist).continuousOn)
  refine ⟨max (infEDist x₀ A) (infEDist x₀ B), ?_, fun x hxA hxB ↦ not_le.mp fun hx ↦ ?_⟩
  · refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
    have hx : x₀ ∈ A ∩ B := ⟨(mem_iff_infEDist_zero_of_closed hA).mpr (le_antisymm
      ((le_max_left _ _).trans h0.le) bot_le), (mem_iff_infEDist_zero_of_closed hB).mpr
      (le_antisymm ((le_max_right _ _).trans h0.le) bot_le)⟩
    have hx₀' : ε ≤ infEDist x₀ (A ∩ B) := hx₀
    rw [infEDist_zero_of_mem hx] at hx₀'
    exact hε.ne' (le_antisymm hx₀' bot_le)
  · exact (isMinOn_iff.mp hmin x hx).not_gt (max_lt hxA hxB)

theorem eventually_infEDist_inter_lt (hA : IsClosed A) (hB : IsClosed B) {ε : ℝ≥0∞}
    (hε : 0 < ε) {a b : ℕ → ℝ≥0∞} (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) :
    ∀ᶠ i in atTop, ∀ x, infEDist x A ≤ a i → infEDist x B ≤ b i → infEDist x (A ∩ B) < ε := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_infEDist_inter hA hB hε
  filter_upwards [(tendsto_order.1 ha).2 δ hδ, (tendsto_order.1 hb).2 δ hδ] with i hai hbi x hxa hxb
  exact h x (hxa.trans_lt hai) (hxb.trans_lt hbi)

namespace AsymptoticObject

omit [∀ i, Fintype (G i)] in

theorem isSupported_inter_iff (hA : IsClosed A) (hB : IsClosed B) (M : HSFormal.AsymptoticObject π X) :
    M.IsSupported A ∧ M.IsSupported B ↔ M.IsSupported (A ∩ B) := by
  refine ⟨fun ⟨hMA, hMB⟩ ↦ ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_,
    fun h ↦ ⟨h.mono Set.inter_subset_left, h.mono Set.inter_subset_right⟩⟩
  filter_upwards [eventually_infEDist_inter_lt hA hB hε hMA hMB] with i hi
  exact iSup_le fun b ↦ (hi _ (infEDist_le_supportDist i b) (infEDist_le_supportDist i b)).le

omit [∀ i, Fintype (G i)] in
theorem tendsto_endpointDist_inter (hA : IsClosed A) (hB : IsClosed B)
    {M N : HSFormal.AsymptoticObject π X} (f : AsymptoticObject.Family M N) (hfA : Tendsto (AsymptoticObject.endpointDist A f) atTop (𝓝 0))
    (hfB : Tendsto (AsymptoticObject.endpointDist B f) atTop (𝓝 0)) :
    Tendsto (AsymptoticObject.endpointDist (A ∩ B) f) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
  filter_upwards [eventually_infEDist_inter_lt hA hB hε hfA hfB] with i hi
  refine endpointDist_le_iff.mpr fun c a hca ↦ ?_
  have hAi := (endpointDist_le_iff (S := A) (f := f)).mp le_rfl c a hca
  have hBi := (endpointDist_le_iff (S := B) (f := f)).mp le_rfl c a hca
  exact ⟨(hi _ hAi.1 hBi.1).le, (hi _ hAi.2 hBi.2).le⟩

end AsymptoticObject

namespace AsymptoticCategory

theorem supportProperty_inter (hA : IsClosed A) (hB : IsClosed B) :
    AsymptoticCategory.supportProperty (π := π) A ⊓ AsymptoticCategory.supportProperty B = AsymptoticCategory.supportProperty (A ∩ B) := by
  funext T
  exact propext (isSupported_inter_iff hA hB T.as)

variable (π) in

protected def subIdealRel (A Y : Set X) : HomRel (AsymptoticCategory.SupportCategory π A) :=
  fun _ _ φ ψ ↦ AsymptoticCategory.idealRel Y φ.hom ψ.hom

protected instance subIdealRel_congruence (A Y : Set X) : Congruence (AsymptoticCategory.subIdealRel π A Y) where
  equivalence := ⟨fun φ ↦ (Congruence.equivalence (r := AsymptoticCategory.idealRel (π := π) Y)).refl φ.hom,
    fun h ↦ (Congruence.equivalence (r := AsymptoticCategory.idealRel (π := π) Y)).symm h,
    fun h h' ↦ (Congruence.equivalence (r := AsymptoticCategory.idealRel (π := π) Y)).trans h h'⟩
  comp_left φ _ _ h := HomRel.comp_left (r := AsymptoticCategory.idealRel (π := π) Y) φ.hom h
  comp_right ψ h := HomRel.comp_right (r := AsymptoticCategory.idealRel (π := π) Y) ψ.hom h

variable (π) in

protected abbrev SupportQuotient (A Y : Set X) :=
  CategoryTheory.Quotient (AsymptoticCategory.subIdealRel π A Y)

variable (A B) in

protected def excisionFunctor : AsymptoticCategory.SupportQuotient π A (A ∩ B) ⥤ HSFormal.ExteriorCategory π B :=
  CategoryTheory.Quotient.lift _ ((AsymptoticCategory.supportProperty A).ι ⋙ HSFormal.ExteriorCategory.functor) fun _ _ _ _ h ↦
    (HSFormal.ExteriorCategory.functor_map_eq_iff _ _).mpr (AsymptoticCategory.InIdeal.mono Set.inter_subset_right h)

omit [PseudoEMetricSpace X] [CompactSpace X] in
theorem smul_mem_iff_of_invariant (hAinv : ∀ h : H, h • A = A) (h : H) (x : X) :
    h • x ∈ A ↔ x ∈ A := by
  conv_lhs => rw [← hAinv h]
  exact Set.smul_mem_smul_set_iff

theorem excisionFunctor_isEquivalence (hA : IsClosed A) (hB : IsClosed B)
    (hAinv : ∀ h : H, h • A = A) (hcover : A ∪ B = Set.univ) :
    (AsymptoticCategory.excisionFunctor (π := π) A B).IsEquivalence where
  faithful := ⟨fun {P Q} φ ψ h ↦ by
    obtain ⟨φ, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective φ
    obtain ⟨ψ, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective ψ
    change HSFormal.ExteriorCategory.functor.map φ.hom = HSFormal.ExteriorCategory.functor.map ψ.hom at h
    rw [HSFormal.ExteriorCategory.functor_map_eq_iff] at h
    apply CategoryTheory.Quotient.sound
    change AsymptoticCategory.InIdeal (A ∩ B) (φ.hom - ψ.hom)
    obtain ⟨f, hf⟩ := exists_rep (φ.hom - ψ.hom)
    rw [← hf, inIdeal_map_iff] at h ⊢
    refine tendsto_endpointDist_inter hA hB f.1 ?_ h
    exact tendsto_zero_of_le (by simpa using Q.as.property.max P.as.property)
      (endpointDist_le_of_supported f.1)⟩
  full := ⟨fun {_ _} φ ↦ by
    obtain ⟨ψ, rfl⟩ := (HSFormal.ExteriorCategory.functor (Z := B)).map_surjective φ
    exact ⟨(CategoryTheory.Quotient.functor _).map (ObjectProperty.homMk ψ), rfl⟩⟩
  essSurj := ⟨fun T ↦ by
    set N := T.as.as
    let P : ∀ i, Fin (N.rank i) → Prop := fun i k ↦ N.label i k ∈ A
    have hsupp : AsymptoticCategory.supportProperty A (AsymptoticCategory.functor.obj (N.restrict P)) :=
      tendsto_zero_of_forall_eq_zero fun i ↦
      le_antisymm (iSup_le fun b ↦ (infEDist_zero_of_mem ((smul_mem_iff_of_invariant hAinv _ _).mpr
        ((N.mem_range_restrictEmb P i _).mp ⟨b.1, rfl⟩))).le) bot_le
    let E := HSFormal.ExteriorCategory.functor (π := π) (Z := B)
    refine ⟨⟨⟨AsymptoticCategory.functor.obj (N.restrict P), hsupp⟩⟩, ⟨
      { hom := E.map (AsymptoticCategory.functor.map (N.restrictEmb P).incl)
        inv := E.map (AsymptoticCategory.functor.map (N.restrictEmb P).proj)
        hom_inv_id := by
          change (CategoryTheory.CategoryStruct.comp (E.map _) (E.map _)) = 𝟙 (E.obj (AsymptoticCategory.functor.obj (N.restrict P)))
          rw [← Functor.map_comp, ← Functor.map_comp, AsymptoticObject.OrbitEmbedding.incl_proj]
          rfl
        inv_hom_id := ?_ }⟩⟩
    change (CategoryTheory.CategoryStruct.comp (E.map (AsymptoticCategory.functor.map (N.restrictEmb P).proj)) (E.map (AsymptoticCategory.functor.map (N.restrictEmb P).incl)))
      = 𝟙 T
    rw [← Functor.map_comp, ← Functor.map_comp, restrict_proj_incl]
    change E.map _ = E.map (AsymptoticCategory.functor.map (𝟙 N))
    rw [HSFormal.ExteriorCategory.functor_map_eq_iff, ← Functor.map_sub, inIdeal_map_iff]
    refine tendsto_zero_of_forall_eq_zero fun i ↦
      le_antisymm (endpointDist_le_iff.mpr fun c a hca ↦ ?_) bot_le
    have hc : c = a ∧ ¬ P i a.1 := by
      by_cases hca' : c = a
      · subst hca'
        by_cases hP : P i c.1
        · simp [hP] at hca
        · exact ⟨rfl, hP⟩
      · simp [diagonal_apply_ne _ hca', one_apply_ne hca'] at hca
    obtain ⟨rfl, hP⟩ := hc
    have hB' : N.fullLabel i c ∈ B := by
      have hx : N.fullLabel i c ∈ A ∪ B := hcover ▸ Set.mem_univ _
      refine hx.resolve_left fun hxA ↦ hP ?_
      exact (smul_mem_iff_of_invariant hAinv _ _).mp hxA
    exact ⟨(infEDist_zero_of_mem hB').le, (infEDist_zero_of_mem hB').le⟩⟩

end AsymptoticCategory

end Excision

end HSFormal
end

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3
end

section -- HSFormal.ControlledLinear
namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3

noncomputable section

namespace HSFormal.ControlledObject

open Filter Matrix CategoryTheory

universe u

variable {X : Type u} [PseudoMetricSpace X]

protected instance controlledObjectLinear : CategoryTheory.Linear ℚ (ControlledObject X) where
  homModule A B := inferInstanceAs (Module ℚ (ControlledObject.Hom A B))
  smul_comp A B C c f g := by
    apply Subtype.ext
    funext i
    exact Matrix.mul_smul (g.val i) c (f.val i)
  comp_smul A B C f c g := by
    apply Subtype.ext
    funext i
    exact Matrix.smul_mul c (g.val i) (f.val i)

theorem eventualEquality_smul {A B : ControlledObject X}
    (c : ℚ) {f g : A ⟶ B} (h : eventualEquality f g) :
    eventualEquality (c • f) (c • g) := by
  filter_upwards [h] with i hi
  exact congrArg (fun M ↦ c • M) hi

protected instance tailCategoryLinear : CategoryTheory.Linear ℚ (TailCategory X) := by
  letI : (CategoryTheory.Quotient.functor (eventualEquality (X := X))).Additive :=
    ControlledObject.tailFunctor_additive (X := X)
  exact CategoryTheory.Quotient.linear ℚ (eventualEquality (X := X))
    (fun c {_ _} f g h ↦ eventualEquality_smul c h)

protected instance tailFunctor_linear : (tailFunctor (X := X)).Linear ℚ :=
  inferInstance

@[simp]
theorem tailFunctor_map_smul {A B : ControlledObject X} (c : ℚ) (f : A ⟶ B) :
    (tailFunctor (X := X)).map (c • f) = c • (tailFunctor (X := X)).map f := by
  exact (tailFunctor (X := X)).map_smul c f

end HSFormal.ControlledObject
end

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3
end

section -- HSFormal.Montgomery
namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3

open Set Filter Topology
open scoped Manifold ContDiff Topology

namespace HSFormal

theorem isLieGroup_of_discreteTopology (C : Type) [Group C] [TopologicalSpace C]
    [DiscreteTopology C] : IsLieGroup C := by
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 0)) C := ChartedSpace.ofDiscreteTopology
  refine ⟨0, this, ?_⟩
  haveI : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) ∞ C := IsManifold.of_discreteTopology _
  exact { contMDiff_mul := contMDiff_of_discreteTopology,
          contMDiff_inv := contMDiff_of_discreteTopology }

theorem newman_rigidity (hN : HSFormal.UniformNewman) {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {D U : Set M} (hD : IsOpen D) (hDc : IsConnected D) (hU : IsOpen U)
    (hUD : (U ∩ D).Nonempty) {h : M → M} (hmaps : MapsTo h D D) (hcont : ContinuousOn h D)
    {m : ℕ} (hper : ∀ x ∈ D, h^[m + 1] x = x) (hfix : ∀ x ∈ U ∩ D, h x = x) :
    ∀ x ∈ D, h x = x := by
  set D' : TopologicalSpace.Opens M := ⟨D, hD⟩
  haveI : ConnectedSpace D' := isConnected_iff_connectedSpace.mp hDc
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  letI : MetricSpace D' := TopologicalSpace.metrizableSpaceMetric D'
  let H : D' → D' := fun x => ⟨h x, hmaps x.2⟩
  have hHit : ∀ (k : ℕ) (x : D'), ((H^[k] x : D') : M) = h^[k] x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih => intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
  have hHper : ∀ x : D', H^[m + 1] x = x := fun x => Subtype.ext ((hHit _ x).trans (hper x x.2))
  have hHc : Continuous H := (hcont.domRestrict).subtype_mk _
  let σ : Equiv.Perm D' :=
    { toFun := H
      invFun := H^[m]
      left_inv := fun x => by
        rw [← Function.iterate_succ_apply H m x]; exact hHper x
      right_inv := fun x => by
        rw [← Function.iterate_succ_apply' H m x]; exact hHper x }
  have hσpow : ∀ k : ℕ, ⇑(σ ^ k) = H^[k] := fun k => Equiv.Perm.coe_pow σ k
  have hσfin : IsOfFinOrder σ := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨m + 1, Nat.succ_pos m, Equiv.ext fun x => by rw [hσpow]; exact hHper x⟩
  let C := Subgroup.zpowers σ
  letI : TopologicalSpace C := ⊥
  haveI : DiscreteTopology C := ⟨rfl⟩
  haveI : Finite C := finite_zpowers.2 hσfin
  have hCcont : ∀ c : C, Continuous fun x : D' => c • x := by
    intro c
    obtain ⟨k, hk⟩ := (hσfin.mem_powers_iff_mem_zpowers).2 c.2
    have : (fun x : D' => c • x) = H^[k] := by
      funext x
      rw [Subgroup.smul_def, ← hk, Equiv.Perm.smul_def, hσpow]
    rw [this]
    exact hHc.iterate k
  haveI : ContinuousSMul C D' :=
    ⟨continuous_prod_of_discrete_left.2 fun c => hCcont c⟩
  set U' : Set D' := Subtype.val ⁻¹' U
  have hU' : IsOpen U' := hU.preimage continuous_subtype_val
  have hU'ne : U'.Nonempty := by
    obtain ⟨x, hxU, hxD⟩ := hUD
    exact ⟨⟨x, hxD⟩, hxU⟩
  obtain ⟨ε, hε, hC⟩ := hN n D' U' hU' hU'ne
  have hstab : ∀ x ∈ U', ∀ c : C, c • x = x := by
    intro x hx c
    have hσx : σ ∈ MulAction.stabilizer (Equiv.Perm D') x :=
      Subtype.ext (hfix x ⟨hx, x.2⟩)
    have := (Subgroup.zpowers_le.2 hσx) c.2
    exact this
  have htriv := hC C (isLieGroup_of_discreteTopology C)
    (fun c x hx => by rw [hstab x hx c, dist_self]; exact hε)
  intro x hx
  have := htriv ⟨σ, Subgroup.mem_zpowers σ⟩ ⟨x, hx⟩
  exact congrArg Subtype.val this

section Montgomery

variable {M : Type} [TopologicalSpace M]

protected def perSet (f : M ≃ₜ M) (N : ℕ) : Set M := {x | f^[N] x = x}

theorem isClosed_perSet [T2Space M] (f : M ≃ₜ M) (N : ℕ) : IsClosed (HSFormal.perSet f N) :=
  isClosed_eq (f.continuous.iterate N) continuous_id

theorem mapsTo_perSet (f : M ≃ₜ M) (N : ℕ) : MapsTo f (HSFormal.perSet f N) (HSFormal.perSet f N) := by
  intro x hx
  change f^[N] (f x) = f x
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hx]

theorem mapsTo_interior_of_mapsTo (f : M ≃ₜ M) {S : Set M} (hS : MapsTo f S S) :
    MapsTo f (interior S) (interior S) := by
  intro x hx
  have : f '' interior S ⊆ interior S := by
    rw [f.image_interior]; exact interior_mono (image_subset_iff.2 hS)
  exact this (mem_image_of_mem f hx)

theorem iterate_mapsTo_interior_perSet (f : M ≃ₜ M) (N j : ℕ) :
    MapsTo f^[j] (interior (HSFormal.perSet f N)) (interior (HSFormal.perSet f N)) :=
  (mapsTo_interior_of_mapsTo f (mapsTo_perSet f N)).iterate j

theorem iterate_iterate_eq_of_mem_perSet (f : M ≃ₜ M) {N : ℕ} (j : ℕ) {x : M}
    (hx : x ∈ HSFormal.perSet f N) : (f^[j])^[N] x = x := by
  rw [← Function.iterate_mul, mul_comm]
  exact Function.IsPeriodicPt.mul_const hx j

protected def boundedSet (f : M ≃ₜ M) : Set M := ⋃ N : ℕ, interior (HSFormal.perSet f (N + 1))

theorem interior_perSet_subset_boundedSet (f : M ≃ₜ M) {N : ℕ} (hN : 0 < N) :
    interior (HSFormal.perSet f N) ⊆ HSFormal.boundedSet f := by
  intro x hx
  obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_lt hN
  exact mem_iUnion.2 ⟨N', by simpa [add_comm] using hx⟩

theorem mem_interior_perSet_of_mem_closure (hN : HSFormal.UniformNewman) {n : ℕ} [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (f : M ≃ₜ M) {K N : ℕ} {y : M}
    (hyK : y ∈ interior (HSFormal.perSet f (K + 1)))
    (hyN : y ∈ closure (interior (HSFormal.perSet f (N + 1)))) :
    y ∈ interior (HSFormal.perSet f (N + 1)) := by
  haveI : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  set C := connectedComponentIn (interior (HSFormal.perSet f (K + 1))) y
  have hCo : IsOpen C := isOpen_interior.connectedComponentIn
  have hCc : IsConnected C := isConnected_connectedComponentIn_iff.2 hyK
  have hyC : y ∈ C := mem_connectedComponentIn hyK
  have hCsub : C ⊆ interior (HSFormal.perSet f (K + 1)) := connectedComponentIn_subset _ _
  set g := f^[N + 1]
  have hgc : Continuous g := f.continuous.iterate _
  have hgy : g y = y :=
    (closure_minimal interior_subset (isClosed_perSet f (N + 1))) hyN
  have hgC : MapsTo g C C := by
    intro x hx
    have hsub : g '' C ⊆ C := by
      refine (hCc.isPreconnected.image g hgc.continuousOn).subset_connectedComponentIn
        ⟨y, hyC, hgy⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      exact iterate_mapsTo_interior_perSet f (K + 1) (N + 1) (hCsub hz)
    exact hsub (mem_image_of_mem g hx)
  have hfix := newman_rigidity hN (n := n) hCo hCc isOpen_interior
      (by
        obtain ⟨z, hz⟩ := mem_closure_iff.1 hyN C hCo hyC
        exact ⟨z, hz.2, hz.1⟩)
      hgC hgc.continuousOn (m := K)
      (fun x hx => iterate_iterate_eq_of_mem_perSet f (N + 1) (interior_subset (hCsub hx)))
      (fun x hx => by have := interior_subset hx.1; exact this)
  have hCN : C ⊆ interior (HSFormal.perSet f (N + 1)) := interior_maximal (fun x hx => hfix x hx) hCo
  exact hCN hyC

theorem mapsTo_boundedSet (f : M ≃ₜ M) : MapsTo f (HSFormal.boundedSet f) (HSFormal.boundedSet f) := by
  intro x hx
  obtain ⟨N, hN⟩ := mem_iUnion.1 hx
  exact mem_iUnion.2 ⟨N, mapsTo_interior_of_mapsTo f (mapsTo_perSet f (N + 1)) hN⟩

theorem boundedSet_eq_univ (hN : HSFormal.UniformNewman) {n : ℕ} [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (f : M ≃ₜ M) (hf : ∀ x, ∃ k, 0 < k ∧ f^[k] x = x) : HSFormal.boundedSet f = univ := by
  haveI : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  set O := HSFormal.boundedSet f
  by_contra hne
  obtain ⟨y₀, hy₀⟩ : (Oᶜ).Nonempty := by
    rw [nonempty_compl]; exact hne
  
  have hOo : IsOpen O := isOpen_iUnion fun _ => isOpen_interior
  set Z := Oᶜ
  have hZc : IsClosed Z := hOo.isClosed_compl
  haveI : LocallyCompactSpace Z := hZc.isClosedEmbedding_subtypeVal.locallyCompactSpace
  haveI : Nonempty Z := ⟨⟨y₀, hy₀⟩⟩
  obtain ⟨k, hk⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun k : ℕ => (Subtype.val ⁻¹' HSFormal.perSet f (k + 1) : Set Z))
    (fun k => (isClosed_perSet f (k + 1)).preimage continuous_subtype_val)
    (by
      refine eq_univ_of_forall fun z => mem_iUnion.2 ?_
      obtain ⟨j, hj, hjz⟩ := hf z.1
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hj
      exact ⟨k, by simpa [HSFormal.perSet] using hjz⟩)
  obtain ⟨z, hz⟩ := hk
  obtain ⟨V, hVo, hV⟩ := isOpen_induced_iff.1 (isOpen_interior (s := (Subtype.val ⁻¹'
    HSFormal.perSet f (k + 1) : Set Z)))
  have hzV : z.1 ∈ V := by
    have : z ∈ Subtype.val ⁻¹' V := hV.symm ▸ hz
    exact this
  have hVZ : ∀ x ∈ V, x ∉ O → x ∈ HSFormal.perSet f (k + 1) := by
    intro x hxV hxO
    have : (⟨x, hxO⟩ : Z) ∈ interior (Subtype.val ⁻¹' HSFormal.perSet f (k + 1) : Set Z) := by
      rw [← hV]; exact hxV
    exact (interior_subset this : (⟨x, hxO⟩ : Z) ∈ (Subtype.val ⁻¹' HSFormal.perSet f (k + 1) : Set Z))
  
  set y := z.1
  have hyO : y ∉ O := z.2
  set P := HSFormal.perSet f (k + 1)
  set V' := interior (O ∪ P)
  have hVV' : V ⊆ V' := interior_maximal (fun x hx => by
    by_cases hxO : x ∈ O
    · exact Or.inl hxO
    · exact Or.inr (hVZ x hx hxO)) hVo
  have hyV' : y ∈ V' := hVV' hzV
  set g := f^[k + 1]
  have hgc : Continuous g := f.continuous.iterate _
  have hgy : g y = y := hVZ y hzV hyO
  have hgV' : MapsTo g V' V' :=
    (mapsTo_interior_of_mapsTo f ((mapsTo_boundedSet f).union_union (mapsTo_perSet f _))).iterate _
  have hV'Z : ∀ x ∈ V', x ∉ O → g x = x := by
    intro x hx hxO
    rcases interior_subset hx with h | h
    · exact absurd h hxO
    · exact h
  set D := connectedComponentIn V' y
  have hDo : IsOpen D := isOpen_interior.connectedComponentIn
  have hDc : IsConnected D := isConnected_connectedComponentIn_iff.2 hyV'
  have hyD : y ∈ D := mem_connectedComponentIn hyV'
  have hDsub : D ⊆ V' := connectedComponentIn_subset _ _
  have hgD : MapsTo g D D := by
    intro x hx
    have hsub : g '' D ⊆ D :=
      (hDc.isPreconnected.image g hgc.continuousOn).subset_connectedComponentIn
        ⟨y, hyD, hgy⟩ (by rintro _ ⟨w, hw, rfl⟩; exact hgV' (hDsub hw))
    exact hsub (mem_image_of_mem g hx)
  
  obtain ⟨w, hwD, hwO, hgw⟩ : ∃ w ∈ D, w ∈ O ∧ g w ≠ w := by
    by_contra hcon
    push Not at hcon
    have hDP : D ⊆ interior P := interior_maximal (fun x hx => by
      by_cases hxO : x ∈ O
      · exact hcon x hx hxO
      · exact hV'Z x (hDsub hx) hxO) hDo
    exact hyO (interior_perSet_subset_boundedSet f (Nat.succ_pos k) (hDP hyD))
  obtain ⟨m, hwm⟩ := mem_iUnion.1 hwO
  set Ω := D ∩ interior (HSFormal.perSet f (m + 1))
  have hΩo : IsOpen Ω := hDo.inter isOpen_interior
  have hwΩ : w ∈ Ω := ⟨hwD, hwm⟩
  have hgΩ : MapsTo g Ω Ω := fun x hx =>
    ⟨hgD hx.1, iterate_mapsTo_interior_perSet f (m + 1) (k + 1) hx.2⟩
  have hΩper : ∀ x ∈ Ω, g^[m + 1] x = x := fun x hx =>
    iterate_iterate_eq_of_mem_perSet f (k + 1) (interior_subset hx.2)
  
  have hfront : ∀ x ∈ D, x ∈ closure Ω → x ∉ Ω → g x = x := by
    intro x hxD hxcl hxΩ
    by_cases hxO : x ∈ O
    · obtain ⟨K, hK⟩ := mem_iUnion.1 hxO
      have := mem_interior_perSet_of_mem_closure hN (n := n) f hK
        (closure_mono inter_subset_right hxcl)
      exact absurd ⟨hxD, this⟩ hxΩ
    · exact hV'Z x (hDsub hxD) hxO
  
  classical
  set h : M → M := Ω.piecewise g id
  have hhΩ : ∀ x ∈ Ω, h x = g x := fun x hx => Set.piecewise_eq_of_mem _ _ _ hx
  have hhnΩ : ∀ x ∉ Ω, h x = x := fun x hx => Set.piecewise_eq_of_notMem _ _ _ hx
  have hhc : ContinuousOn h D := by
    refine ContinuousOn.piecewise (fun x hx => ?_) hgc.continuousOn continuousOn_id
    rw [hΩo.frontier_eq] at hx
    exact hfront x hx.1 hx.2.1 hx.2.2
  have hhD : MapsTo h D D := by
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · rw [hhΩ x hxΩ]; exact hgD hx
    · rw [hhnΩ x hxΩ]; exact hx
  have hhit : ∀ j : ℕ, ∀ x ∈ Ω, h^[j] x = g^[j] x := by
    intro j
    induction j with
    | zero => intro x _; rfl
    | succ j ih =>
      intro x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih x hx,
        hhΩ _ (hgΩ.iterate j hx)]
  have hhper : ∀ x ∈ D, h^[m + 1] x = x := by
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · rw [hhit _ x hxΩ]; exact hΩper x hxΩ
    · exact Function.iterate_fixed (hhnΩ x hxΩ) _
  by_cases hdense : D ⊆ closure Ω
  · 
    have hDP : D ⊆ interior (HSFormal.perSet f ((k + 1) * (m + 1))) := interior_maximal (fun x hx => by
      change f^[(k + 1) * (m + 1)] x = x
      rw [Function.iterate_mul]
      by_cases hxΩ : x ∈ Ω
      · exact hΩper x hxΩ
      · exact Function.iterate_fixed (hfront x hx (hdense hx) hxΩ) _) hDo
    exact hyO (interior_perSet_subset_boundedSet f (Nat.mul_pos (Nat.succ_pos k)
      (Nat.succ_pos m)) (hDP hyD))
  · 
    obtain ⟨x, hxD, hxcl⟩ := not_subset.1 hdense
    have hid := newman_rigidity hN (n := n) hDo hDc isClosed_closure.isOpen_compl
      ⟨x, hxcl, hxD⟩ hhD hhc hhper
      (fun x hx => hhnΩ x fun hxΩ => hx.1 (subset_closure hxΩ))
    exact hgw ((hhΩ w hwΩ).symm.trans (hid w hwD))

end Montgomery

theorem pointwisePeriodicIsPeriodic_of_uniformNewman (h : HSFormal.UniformNewman) :
    HSFormal.PointwisePeriodicIsPeriodic := by
  intro n M _ _ _ _ _ f hf
  have hO := boundedSet_eq_univ h (n := n) f hf
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨1, one_pos, fun x => (IsEmpty.false x).elim⟩
  obtain ⟨N, hN⟩ := mem_iUnion.1 (hO.symm ▸ mem_univ x₀ : x₀ ∈ HSFormal.boundedSet f)
  have hcl : IsClopen (interior (HSFormal.perSet f (N + 1))) := by
    refine ⟨closure_subset_iff_isClosed.1 fun y hy => ?_, isOpen_interior⟩
    obtain ⟨K, hK⟩ := mem_iUnion.1 (hO.symm ▸ mem_univ y : y ∈ HSFormal.boundedSet f)
    exact mem_interior_perSet_of_mem_closure h (n := n) f hK hy
  have huniv := hcl.eq_univ ⟨x₀, hN⟩
  refine ⟨N + 1, Nat.succ_pos N, fun x => ?_⟩
  have hx : x ∈ interior (HSFormal.perSet f (N + 1)) := huniv.symm ▸ mem_univ x
  exact (interior_subset hx : x ∈ HSFormal.perSet f (N + 1))

end HSFormal

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3
end

section -- HSFormal.AsymptoticKaroubi
namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3

noncomputable section

namespace HSFormal

open Filter Matrix CategoryTheory CategoryTheory.Limits Metric
open scoped Classical ENNReal Topology

universe u

section Abstract

variable {C : Type*} [Category C] [Preadditive C]

protected structure Splitting (A : C) where
  E : C
  U : C
  ιE : E ⟶ A
  πE : A ⟶ E
  ιU : U ⟶ A
  πU : A ⟶ U
  ιE_πE : (CategoryTheory.CategoryStruct.comp ιE πE) = 𝟙 E
  ιU_πU : (CategoryTheory.CategoryStruct.comp ιU πU) = 𝟙 U
  ιE_πU : (CategoryTheory.CategoryStruct.comp ιE πU) = 0
  ιU_πE : (CategoryTheory.CategoryStruct.comp ιU πE) = 0
  total : (CategoryTheory.CategoryStruct.comp πE ιE) + (CategoryTheory.CategoryStruct.comp πU ιU) = 𝟙 A

protected def Splitting.idem {A : C} (σ : HSFormal.Splitting A) : A ⟶ A :=
  (CategoryTheory.CategoryStruct.comp σ.πE σ.ιE)

protected def IdemLE {A : C} (e e' : A ⟶ A) : Prop :=
  (CategoryTheory.CategoryStruct.comp e e') = e ∧ (CategoryTheory.CategoryStruct.comp e' e) = e

protected structure KaroubiFiltration (𝒰 : ObjectProperty C) where
  splittings : ∀ A : C, Set (HSFormal.Splitting A)
  mem : ∀ A, ∀ σ ∈ splittings A, 𝒰 σ.E
  nonempty : ∀ A, (splittings A).Nonempty
  directed : ∀ A, ∀ σ ∈ splittings A, ∀ τ ∈ splittings A,
    ∃ ρ ∈ splittings A, HSFormal.IdemLE σ.idem ρ.idem ∧ HSFormal.IdemLE τ.idem ρ.idem
  factor_to : ∀ {V A : C}, 𝒰 V → ∀ f : V ⟶ A,
    ∃ σ ∈ splittings A, ∃ g : V ⟶ σ.E, f = (CategoryTheory.CategoryStruct.comp g σ.ιE)
  factor_from : ∀ {A V : C}, 𝒰 V → ∀ f : A ⟶ V,
    ∃ σ ∈ splittings A, ∃ g : σ.E ⟶ V, f = (CategoryTheory.CategoryStruct.comp σ.πE g)
  sum : ∀ {A A' : C} (b : BinaryBicone A A'), b.IsBilimit →
    (∀ σ ∈ splittings b.pt, ∃ α ∈ splittings A, ∃ β ∈ splittings A',
      HSFormal.IdemLE σ.idem ((CategoryTheory.CategoryStruct.comp b.fst (CategoryTheory.CategoryStruct.comp α.idem b.inl)) + (CategoryTheory.CategoryStruct.comp b.snd (CategoryTheory.CategoryStruct.comp β.idem b.inr)))) ∧
    (∀ α ∈ splittings A, ∀ β ∈ splittings A', ∃ σ ∈ splittings b.pt,
      HSFormal.IdemLE ((CategoryTheory.CategoryStruct.comp b.fst (CategoryTheory.CategoryStruct.comp α.idem b.inl)) + (CategoryTheory.CategoryStruct.comp b.snd (CategoryTheory.CategoryStruct.comp β.idem b.inr))) σ.idem)

end Abstract

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  {π : ∀ i, G i →* H} {X : Type u} [MulAction H X] [PseudoEMetricSpace X]

namespace AsymptoticObject

variable (S : Set X)

private def nearPred (M : HSFormal.AsymptoticObject π X) (r : ℕ → ℝ≥0∞) : ∀ i, Fin (M.rank i) → Prop :=
  fun i k ↦ M.orbitDist S i k ≤ r i

variable {S}

theorem diagProj_nearPred_mono (M : HSFormal.AsymptoticObject π X) {r s : ℕ → ℝ≥0∞} (h : ∀ i, r i ≤ s i) :
    HSFormal.IdemLE (M.diagProj (M.nearPred S r)) (M.diagProj (M.nearPred S s)) :=
  M.diagProj_comp_diagProj _ _ fun i _ hk ↦ hk.trans (h i)

theorem diagProj_nearPred_supportDist (M : HSFormal.AsymptoticObject π X) :
    M.diagProj (M.nearPred S (M.supportDist S)) = 𝟙 M := by
  rw [← diagProj_true]
  congr
  funext i k
  simpa [nearPred] using orbitDist_le_supportDist i k

theorem diagProj_comp_diagProj_of_le {M N : HSFormal.AsymptoticObject π X} (f : M ⟶ N)
    {t r : ℕ → ℝ≥0∞} (h : ∀ i, t i + AsymptoticObject.propSeq M N f.1 i ≤ r i) :
    (CategoryTheory.CategoryStruct.comp (M.diagProj (M.nearPred S t)) (CategoryTheory.CategoryStruct.comp f (N.diagProj (N.nearPred S r)))) =
      (CategoryTheory.CategoryStruct.comp (M.diagProj (M.nearPred S t)) f) := by
  refine hom_ext fun i ↦ ?_
  simp only [comp_val, diagProj_val]
  ext c a
  simp only [diagonal_mul, mul_diagonal]
  by_cases ha : M.nearPred S t i a.1
  · by_cases hca : f.1 i c a = 0
    · simp [hca]
    · have hc : N.nearPred S r i c.1 :=
        (orbitDist_target_le f i c a hca).trans ((add_le_add ha le_rfl).trans (h i))
      simp [ha, hc]
  · simp [ha]

theorem diagProj_comp_diagProj_of_le' {M N : HSFormal.AsymptoticObject π X} (f : M ⟶ N)
    {t r : ℕ → ℝ≥0∞} (h : ∀ i, t i + AsymptoticObject.propSeq M N f.1 i ≤ r i) :
    (CategoryTheory.CategoryStruct.comp (M.diagProj (M.nearPred S r)) (CategoryTheory.CategoryStruct.comp f (N.diagProj (N.nearPred S t)))) =
      (CategoryTheory.CategoryStruct.comp f (N.diagProj (N.nearPred S t))) := by
  refine hom_ext fun i ↦ ?_
  simp only [comp_val, diagProj_val]
  ext c a
  simp only [diagonal_mul, mul_diagonal]
  by_cases hc : N.nearPred S t i c.1
  · by_cases hca : f.1 i c a = 0
    · simp [hca]
    · have ha : M.nearPred S r i a.1 :=
        (orbitDist_source_le f i c a hca).trans ((add_le_add hc le_rfl).trans (h i))
      simp [ha, hc]
  · simp [hc]

omit [∀ i, Fintype (G i)] in
theorem isSupported_restrict_nearPred (M : HSFormal.AsymptoticObject π X) {r : ℕ → ℝ≥0∞}
    (hr : Tendsto r atTop (𝓝 0)) : (M.restrict (M.nearPred S r)).IsSupported S := by
  refine tendsto_zero_of_le hr fun i ↦ iSup_le fun b ↦ ?_
  have hb : (M.restrict (M.nearPred S r)).fullLabel i b =
      M.fullLabel i ((M.restrictEmb (M.nearPred S r)).toFun i b.1, b.2) := by
    simp [AsymptoticObject.fullLabel, (M.restrictEmb _).label_toFun]
  rw [hb]
  exact (infEDist_le_orbitDist i _ b.2).trans
    ((M.mem_range_restrictEmb (M.nearPred S r) i _).mp ⟨b.1, rfl⟩)

end AsymptoticObject

open AsymptoticObject

namespace AsymptoticCategory

private def restrictSplitting (M : HSFormal.AsymptoticObject π X) (P : ∀ i, Fin (M.rank i) → Prop) :
    HSFormal.Splitting (AsymptoticCategory.functor.obj M) where
  E := AsymptoticCategory.functor.obj (M.restrict P)
  U := AsymptoticCategory.functor.obj (M.restrict fun i k ↦ ¬ P i k)
  ιE := AsymptoticCategory.functor.map (M.restrictEmb P).incl
  πE := AsymptoticCategory.functor.map (M.restrictEmb P).proj
  ιU := AsymptoticCategory.functor.map (M.restrictEmb _).incl
  πU := AsymptoticCategory.functor.map (M.restrictEmb _).proj
  ιE_πE := by rw [← Functor.map_comp, AsymptoticObject.OrbitEmbedding.incl_proj, CategoryTheory.Functor.map_id]
  ιU_πU := by rw [← Functor.map_comp, AsymptoticObject.OrbitEmbedding.incl_proj, CategoryTheory.Functor.map_id]
  ιE_πU := by rw [← Functor.map_comp, ← Functor.map_zero AsymptoticCategory.functor]; congr 1;
                exact (M.restrictBicone P).inl_snd
  ιU_πE := by rw [← Functor.map_comp, ← Functor.map_zero AsymptoticCategory.functor]; congr 1;
                exact (M.restrictBicone P).inr_fst
  total := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add, ← CategoryTheory.Functor.map_id]
    exact congrArg _ (M.restrictBicone_total P)

theorem restrictSplitting_idem (M : HSFormal.AsymptoticObject π X) (P : ∀ i, Fin (M.rank i) → Prop) :
    (restrictSplitting M P).idem = AsymptoticCategory.functor.map (M.diagProj P) := by
  rw [HSFormal.Splitting.idem, restrictSplitting, ← Functor.map_comp, restrict_proj_incl]

private def supportSplitting (S : Set X) (A : HSFormal.AsymptoticCategory π X) (r : ℕ → ℝ≥0∞) : HSFormal.Splitting A :=
  restrictSplitting A.as (A.as.nearPred S r)

variable {S : Set X}

theorem supportSplitting_idem (A : HSFormal.AsymptoticCategory π X) (r : ℕ → ℝ≥0∞) :
    (supportSplitting S A r).idem = AsymptoticCategory.functor.map (A.as.diagProj (A.as.nearPred S r)) :=
  restrictSplitting_idem _ _

theorem supportSplitting_transpose (A : HSFormal.AsymptoticCategory π X) (r : ℕ → ℝ≥0∞) :
    AsymptoticCategory.transpose (supportSplitting S A r).ιE = (supportSplitting S A r).πE ∧
      AsymptoticCategory.transpose (supportSplitting S A r).ιU = (supportSplitting S A r).πU :=
  ⟨rfl, rfl⟩

theorem idem_absorb {A B : HSFormal.AsymptoticCategory π X} (f : A.as ⟶ B.as) {t r : ℕ → ℝ≥0∞}
    (h : ∀ i, t i + AsymptoticObject.propSeq A.as B.as f.1 i ≤ r i) :
    (CategoryTheory.CategoryStruct.comp ((supportSplitting S A t).idem) (CategoryTheory.CategoryStruct.comp (AsymptoticCategory.functor.map f) ((supportSplitting S B r).idem))) =
      (CategoryTheory.CategoryStruct.comp ((supportSplitting S A t).idem) (AsymptoticCategory.functor.map f)) := by
  simp only [supportSplitting_idem, ← Functor.map_comp]
  exact congrArg _ (diagProj_comp_diagProj_of_le f h)

theorem idem_absorb' {A B : HSFormal.AsymptoticCategory π X} (f : A.as ⟶ B.as) {t r : ℕ → ℝ≥0∞}
    (h : ∀ i, t i + AsymptoticObject.propSeq A.as B.as f.1 i ≤ r i) :
    (CategoryTheory.CategoryStruct.comp ((supportSplitting S A r).idem) (CategoryTheory.CategoryStruct.comp (AsymptoticCategory.functor.map f) ((supportSplitting S B t).idem))) =
      (CategoryTheory.CategoryStruct.comp (AsymptoticCategory.functor.map f) ((supportSplitting S B t).idem)) := by
  simp only [supportSplitting_idem, ← Functor.map_comp]
  exact congrArg _ (diagProj_comp_diagProj_of_le' f h)

variable (S) in

protected def supportFiltration : HSFormal.KaroubiFiltration (AsymptoticCategory.supportProperty (π := π) S) where
  splittings A := {σ | ∃ r, Tendsto r atTop (𝓝 0) ∧ σ = supportSplitting S A r}
  mem := by
    rintro A _ ⟨r, hr, rfl⟩
    exact A.as.isSupported_restrict_nearPred hr
  nonempty A := ⟨_, 0, tendsto_const_nhds, rfl⟩
  directed := by
    rintro A _ ⟨r, hr, rfl⟩ _ ⟨s, hs, rfl⟩
    refine ⟨_, ⟨r ⊔ s, by simpa [Pi.sup_def] using hr.max hs, rfl⟩, ?_, ?_⟩ <;>
      simp only [supportSplitting_idem, HSFormal.IdemLE, ← Functor.map_comp]
    · exact ⟨congrArg _ (A.as.diagProj_nearPred_mono fun i ↦ le_sup_left).1,
        congrArg _ (A.as.diagProj_nearPred_mono fun i ↦ le_sup_left).2⟩
    · exact ⟨congrArg _ (A.as.diagProj_nearPred_mono fun i ↦ le_sup_right).1,
        congrArg _ (A.as.diagProj_nearPred_mono fun i ↦ le_sup_right).2⟩
  factor_to := by
    intro V A hV φ
    obtain ⟨f, rfl⟩ := exists_rep φ
    set r := fun i ↦ V.as.supportDist S i + AsymptoticObject.propSeq V.as A.as f.1 i
    refine ⟨_, ⟨r, by simpa using hV.add (tendsto_propSeq f), rfl⟩,
      AsymptoticCategory.functor.map ((CategoryTheory.CategoryStruct.comp f ((A.as.restrictEmb _).proj))), ?_⟩
    have h : (CategoryTheory.CategoryStruct.comp f (A.as.diagProj (A.as.nearPred S r))) = f := by
      have := diagProj_comp_diagProj_of_le (S := S) f (t := V.as.supportDist S) (r := r)
        fun i ↦ le_rfl
      simpa only [diagProj_nearPred_supportDist, Category.id_comp] using this
    change AsymptoticCategory.functor.map f = (CategoryTheory.CategoryStruct.comp (AsymptoticCategory.functor.map _) (AsymptoticCategory.functor.map (A.as.restrictEmb _).incl))
    rw [← Functor.map_comp, Category.assoc, restrict_proj_incl, h]
  factor_from := by
    intro A V hV φ
    obtain ⟨f, rfl⟩ := exists_rep φ
    set r := fun i ↦ V.as.supportDist S i + AsymptoticObject.propSeq A.as V.as f.1 i
    refine ⟨_, ⟨r, by simpa using hV.add (tendsto_propSeq f), rfl⟩,
      AsymptoticCategory.functor.map ((CategoryTheory.CategoryStruct.comp ((A.as.restrictEmb _).incl) f)), ?_⟩
    have h : (CategoryTheory.CategoryStruct.comp (A.as.diagProj (A.as.nearPred S r)) f) = f := by
      have := diagProj_comp_diagProj_of_le' (S := S) f (t := V.as.supportDist S) (r := r)
        fun i ↦ le_rfl
      simpa only [diagProj_nearPred_supportDist, Category.comp_id] using this
    change AsymptoticCategory.functor.map f = (CategoryTheory.CategoryStruct.comp (AsymptoticCategory.functor.map (A.as.restrictEmb _).proj) (AsymptoticCategory.functor.map _))
    rw [← Functor.map_comp, ← Category.assoc, restrict_proj_incl, h]
  sum := by
    intro A A' b hb
    have htot := IsBilimit.binary_total hb
    obtain ⟨fst, hfst⟩ := exists_rep b.fst
    obtain ⟨snd, hsnd⟩ := exists_rep b.snd
    obtain ⟨inl, hinl⟩ := exists_rep b.inl
    obtain ⟨inr, hinr⟩ := exists_rep b.inr
    set ε : ℕ → ℝ≥0∞ := fun i ↦ max (max (AsymptoticObject.propSeq _ _ fst.1 i) (AsymptoticObject.propSeq _ _ snd.1 i))
      (max (AsymptoticObject.propSeq _ _ inl.1 i) (AsymptoticObject.propSeq _ _ inr.1 i))
    have hε : Tendsto ε atTop (𝓝 0) := by
      simpa using ((tendsto_propSeq fst).max (tendsto_propSeq snd)).max
        ((tendsto_propSeq inl).max (tendsto_propSeq inr))
    have h1 : ∀ i, AsymptoticObject.propSeq _ _ fst.1 i ≤ ε i := fun i ↦ le_max_left _ _ |>.trans (le_max_left _ _)
    have h2 : ∀ i, AsymptoticObject.propSeq _ _ snd.1 i ≤ ε i := fun i ↦ le_max_right _ _ |>.trans (le_max_left _ _)
    have h3 : ∀ i, AsymptoticObject.propSeq _ _ inl.1 i ≤ ε i := fun i ↦ le_max_left _ _ |>.trans (le_max_right _ _)
    have h4 : ∀ i, AsymptoticObject.propSeq _ _ inr.1 i ≤ ε i := fun i ↦ le_max_right _ _ |>.trans (le_max_right _ _)
    constructor
    · rintro _ ⟨t, ht, rfl⟩
      have hr : Tendsto (t + ε) atTop (𝓝 0) := by simpa [Pi.add_def] using ht.add hε
      refine ⟨_, ⟨t + ε, hr, rfl⟩, _, ⟨t + ε, hr, rfl⟩, ?_, ?_⟩
      · have ha := idem_absorb (S := S) (A := b.pt) (B := A) fst (t := t) (r := t + ε)
          fun i ↦ add_le_add le_rfl (h1 i)
        have hb' := idem_absorb (S := S) (A := b.pt) (B := A') snd (t := t) (r := t + ε)
          fun i ↦ add_le_add le_rfl (h2 i)
        rw [hfst] at ha
        rw [hsnd] at hb'
        rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, ← Category.assoc,
          ← Category.assoc, Category.assoc _ b.fst, Category.assoc _ b.snd, ha, hb',
          Category.assoc, Category.assoc, ← Preadditive.comp_add, htot, Category.comp_id]
      · have ha := idem_absorb' (S := S) (A := A) (B := b.pt) inl (t := t) (r := t + ε)
          fun i ↦ add_le_add le_rfl (h3 i)
        have hb' := idem_absorb' (S := S) (A := A') (B := b.pt) inr (t := t) (r := t + ε)
          fun i ↦ add_le_add le_rfl (h4 i)
        rw [hinl] at ha
        rw [hinr] at hb'
        rw [Preadditive.add_comp, Category.assoc, Category.assoc, Category.assoc,
          Category.assoc, ha, hb', ← Category.assoc, ← Category.assoc, ← Preadditive.add_comp,
          htot, Category.id_comp]
    · rintro _ ⟨r, hr, rfl⟩ _ ⟨r', hr', rfl⟩
      have hs : Tendsto ((r ⊔ r') + ε) atTop (𝓝 0) := by
        simpa [Pi.add_def, Pi.sup_def] using (hr.max hr').add hε
      refine ⟨_, ⟨(r ⊔ r') + ε, hs, rfl⟩, ?_, ?_⟩
      · have ha := idem_absorb (S := S) (A := A) (B := b.pt) inl (t := r) (r := (r ⊔ r') + ε)
          fun i ↦ add_le_add le_sup_left (h3 i)
        have hb' := idem_absorb (S := S) (A := A') (B := b.pt) inr (t := r') (r := (r ⊔ r') + ε)
          fun i ↦ add_le_add le_sup_right (h4 i)
        rw [hinl] at ha
        rw [hinr] at hb'
        rw [Preadditive.add_comp, Category.assoc, Category.assoc, Category.assoc,
          Category.assoc, ha, hb']
      · have ha := idem_absorb' (S := S) (A := b.pt) (B := A) fst (t := r) (r := (r ⊔ r') + ε)
          fun i ↦ add_le_add le_sup_left (h1 i)
        have hb' := idem_absorb' (S := S) (A := b.pt) (B := A') snd (t := r') (r := (r ⊔ r') + ε)
          fun i ↦ add_le_add le_sup_right (h2 i)
        rw [hfst] at ha
        rw [hsnd] at hb'
        rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, ← Category.assoc,
          ← Category.assoc, ← Category.assoc, ← Category.assoc, Category.assoc _ b.fst,
          Category.assoc _ b.snd, ha, hb']

theorem supportFiltration_transpose (A : HSFormal.AsymptoticCategory π X) :
    ∀ σ ∈ (AsymptoticCategory.supportFiltration (π := π) S).splittings A,
      AsymptoticCategory.transpose σ.ιE = σ.πE ∧ AsymptoticCategory.transpose σ.ιU = σ.πU := by
  rintro _ ⟨r, -, rfl⟩
  exact supportSplitting_transpose A r

end AsymptoticCategory

end HSFormal
end

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3
end

section -- HSFormal.ControlledDuality
namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3

noncomputable section

namespace HSFormal.ControlledObject

open Filter Matrix CategoryTheory Opposite

universe u

variable {X : Type u} [PseudoMetricSpace X]

theorem nullControlled_transpose (A B : ControlledObject X) (f : ControlledObject.Family A B)
    (hf : NullControlled A B f) :
    NullControlled B A (fun i ↦ (f i).transpose) := by
  obtain ⟨ε, hεnonneg, hε, hfbound⟩ := hf
  refine ⟨ε, hεnonneg, hε, ?_⟩
  intro i
  exact hasPropagationLE_transpose (f i) (A.label i) (B.label i) (ε i) (hfbound i)

private def controlledTranspose {A B : ControlledObject X} (f : A ⟶ B) : B ⟶ A :=
  ⟨fun i ↦ (f.val i).transpose, nullControlled_transpose A B f.val f.property⟩

@[simp]
theorem transpose_family {A B : ControlledObject X} (f : A ⟶ B) (i : ℕ) :
    (controlledTranspose f).val i = (f.val i).transpose := rfl

@[simp]
theorem controlledTranspose_transpose {A B : ControlledObject X} (f : A ⟶ B) :
    controlledTranspose (controlledTranspose f) = f := by
  apply Subtype.ext
  funext i
  exact Matrix.transpose_transpose (f.val i)

@[simp]
theorem controlledTranspose_id (A : ControlledObject X) :
    controlledTranspose (𝟙 A) = 𝟙 A := by
  apply Subtype.ext
  funext i
  exact Matrix.transpose_one

@[simp]
theorem controlledTranspose_comp {A B C : ControlledObject X}
    (f : A ⟶ B) (g : B ⟶ C) :
    controlledTranspose ((CategoryTheory.CategoryStruct.comp f g)) = (CategoryTheory.CategoryStruct.comp (controlledTranspose g) (controlledTranspose f)) := by
  apply Subtype.ext
  funext i
  exact Matrix.transpose_mul (g.val i) (f.val i)

@[simp]
theorem controlledTranspose_add {A B : ControlledObject X} (f g : A ⟶ B) :
    controlledTranspose (f + g) = controlledTranspose f + controlledTranspose g := by
  apply Subtype.ext
  funext i
  exact Matrix.transpose_add (f.val i) (g.val i)

@[simp]
theorem controlledTranspose_smul {A B : ControlledObject X} (c : ℚ) (f : A ⟶ B) :
    controlledTranspose (c • f) = c • controlledTranspose f := by
  apply Subtype.ext
  funext i
  exact Matrix.transpose_smul c (f.val i)

@[simp]
theorem controlledTranspose_scale {A B : ControlledObject X}
    (c : ℕ → ℚ) (f : A ⟶ B) :
    controlledTranspose (controlledScale c f) = controlledScale c (controlledTranspose f) := by
  apply Subtype.ext
  funext i
  exact Matrix.transpose_smul (c i) (f.val i)

protected instance controlledObjectInvolutiveReverse : Quiver.HasInvolutiveReverse (ControlledObject X) where
  reverse' := controlledTranspose
  inv' := controlledTranspose_transpose

private def transposeFunctor : (ControlledObject X)ᵒᵖ ⥤ ControlledObject X where
  obj := Opposite.unop
  map f := controlledTranspose f.unop
  map_id A := by simp
  map_comp f g := by simp

protected instance transposeFunctor_additive : (transposeFunctor (X := X)).Additive where
  map_add := by
    intro A B f g
    exact controlledTranspose_add f.unop g.unop

protected instance controlledObjectOppositeHomModule (A B : (ControlledObject X)ᵒᵖ) :
    Module ℚ (A ⟶ B) := AddEquiv.module ℚ { opEquiv A B with map_add' := fun _ _ => rfl }

@[simp]
theorem controlledObject_unop_smul {A B : (ControlledObject X)ᵒᵖ} (c : ℚ) (f : A ⟶ B) :
    (c • f).unop = c • f.unop := rfl

protected instance controlledObjectOppositeLinear : CategoryTheory.Linear ℚ (ControlledObject X)ᵒᵖ where
  smul_comp A B C c f g := by
    apply Quiver.Hom.unop_inj
    exact CategoryTheory.Linear.comp_smul _ _ _ g.unop c f.unop
  comp_smul A B C f c g := by
    apply Quiver.Hom.unop_inj
    exact CategoryTheory.Linear.smul_comp _ _ _ c g.unop f.unop

protected instance transposeFunctor_linear : (transposeFunctor (X := X)).Linear ℚ := inferInstance

private def transposeEquivalence : (ControlledObject X)ᵒᵖ ≌ ControlledObject X where
  functor := transposeFunctor
  inverse := (transposeFunctor (X := X)).rightOp
  unitIso := NatIso.ofComponents (fun A ↦ Iso.refl A) (by
    intro A B f
    apply Quiver.Hom.unop_inj
    simp [transposeFunctor])
  counitIso := NatIso.ofComponents (fun A ↦ Iso.refl A) (by
    intro A B f
    simp [transposeFunctor])
  functor_unitIso_comp A := by simp [transposeFunctor, NatIso.ofComponents]

protected instance transposeEquivalence_inverse_additive :
    (transposeEquivalence (X := X)).inverse.Additive :=
  inferInstanceAs ((transposeFunctor (X := X)).rightOp.Additive)

protected instance transposeEquivalence_inverse_linear :
    (transposeEquivalence (X := X)).inverse.Linear ℚ := inferInstance

theorem eventualEquality_transpose {A B : ControlledObject X} {f g : A ⟶ B}
    (h : eventualEquality f g) :
    eventualEquality (controlledTranspose f) (controlledTranspose g) := by
  filter_upwards [h] with i hi
  exact congrArg Matrix.transpose hi

private def tailTranspose {A B : TailCategory X} (f : A ⟶ B) : B ⟶ A :=
  Quot.liftOn f (fun g ↦ Quot.mk _ (controlledTranspose g)) (by
    intro g h hgh
    apply Quot.sound
    rw [HomRel.compClosure_eq_self] at hgh ⊢
    exact eventualEquality_transpose hgh)

@[simp]
theorem tailTranspose_map {A B : ControlledObject X} (f : A ⟶ B) :
    tailTranspose ((tailFunctor (X := X)).map f) =
      (tailFunctor (X := X)).map (controlledTranspose f) := rfl

@[simp]
theorem tailTranspose_transpose {A B : TailCategory X} (f : A ⟶ B) :
    tailTranspose (tailTranspose f) = f := by
  obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor (eventualEquality (X := X))).map_surjective f
  change tailTranspose (tailTranspose ((tailFunctor (X := X)).map f)) =
    (tailFunctor (X := X)).map f
  rw [tailTranspose_map, tailTranspose_map, controlledTranspose_transpose]

@[simp]
theorem tailTranspose_id (A : TailCategory X) :
    tailTranspose (𝟙 A) = 𝟙 A := by
  change tailTranspose ((tailFunctor (X := X)).map (𝟙 A.as)) =
    (tailFunctor (X := X)).map (𝟙 A.as)
  rw [tailTranspose_map, controlledTranspose_id]

@[simp]
theorem tailTranspose_comp {A B C : TailCategory X} (f : A ⟶ B) (g : B ⟶ C) :
    tailTranspose ((CategoryTheory.CategoryStruct.comp f g)) = (CategoryTheory.CategoryStruct.comp (tailTranspose g) (tailTranspose f)) := by
  obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor (eventualEquality (X := X))).map_surjective f
  obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor (eventualEquality (X := X))).map_surjective g
  change tailTranspose ((CategoryTheory.CategoryStruct.comp ((tailFunctor (X := X)).map f) ((tailFunctor (X := X)).map g))) =
    (CategoryTheory.CategoryStruct.comp (tailTranspose ((tailFunctor (X := X)).map g)) (tailTranspose ((tailFunctor (X := X)).map f)))
  rw [← Functor.map_comp, tailTranspose_map, controlledTranspose_comp, Functor.map_comp,
    tailTranspose_map, tailTranspose_map]

@[simp]
theorem tailTranspose_add {A B : TailCategory X} (f g : A ⟶ B) :
    tailTranspose (f + g) = tailTranspose f + tailTranspose g := by
  obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor (eventualEquality (X := X))).map_surjective f
  obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor (eventualEquality (X := X))).map_surjective g
  change tailTranspose ((tailFunctor (X := X)).map f + (tailFunctor (X := X)).map g) =
    tailTranspose ((tailFunctor (X := X)).map f) + tailTranspose ((tailFunctor (X := X)).map g)
  rw [← Functor.map_add, tailTranspose_map, controlledTranspose_add, Functor.map_add,
    tailTranspose_map, tailTranspose_map]

@[simp]
theorem tailTranspose_smul {A B : TailCategory X} (c : ℚ) (f : A ⟶ B) :
    tailTranspose (c • f) = c • tailTranspose f := by
  obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor (eventualEquality (X := X))).map_surjective f
  change tailTranspose (c • (tailFunctor (X := X)).map f) =
    c • tailTranspose ((tailFunctor (X := X)).map f)
  rw [← Functor.map_smul, tailTranspose_map, controlledTranspose_smul, Functor.map_smul,
    tailTranspose_map]

protected instance tailCategoryInvolutiveReverse : Quiver.HasInvolutiveReverse (TailCategory X) where
  reverse' := tailTranspose
  inv' := tailTranspose_transpose

private def tailTransposeFunctor : (TailCategory X)ᵒᵖ ⥤ TailCategory X where
  obj := Opposite.unop
  map f := tailTranspose f.unop
  map_id A := by simp
  map_comp f g := by simp

protected instance tailTransposeFunctor_additive : (tailTransposeFunctor (X := X)).Additive where
  map_add := by
    intro A B f g
    exact tailTranspose_add f.unop g.unop

protected instance tailCategoryOppositeHomModule (A B : (TailCategory X)ᵒᵖ) :
    Module ℚ (A ⟶ B) := AddEquiv.module ℚ { opEquiv A B with map_add' := fun _ _ => rfl }

@[simp]
theorem tailCategory_unop_smul {A B : (TailCategory X)ᵒᵖ} (c : ℚ) (f : A ⟶ B) :
    (c • f).unop = c • f.unop := rfl

protected instance tailCategoryOppositeLinear : CategoryTheory.Linear ℚ (TailCategory X)ᵒᵖ where
  smul_comp A B C c f g := by
    apply Quiver.Hom.unop_inj
    exact CategoryTheory.Linear.comp_smul _ _ _ g.unop c f.unop
  comp_smul A B C f c g := by
    apply Quiver.Hom.unop_inj
    exact CategoryTheory.Linear.smul_comp _ _ _ c g.unop f.unop

protected instance tailTransposeFunctor_linear : (tailTransposeFunctor (X := X)).Linear ℚ := inferInstance

private def tailTransposeEquivalence : (TailCategory X)ᵒᵖ ≌ TailCategory X where
  functor := tailTransposeFunctor
  inverse := (tailTransposeFunctor (X := X)).rightOp
  unitIso := NatIso.ofComponents (fun A ↦ Iso.refl A) (by
    intro A B f
    apply Quiver.Hom.unop_inj
    simp [tailTransposeFunctor])
  counitIso := NatIso.ofComponents (fun A ↦ Iso.refl A) (by
    intro A B f
    simp [tailTransposeFunctor])
  functor_unitIso_comp A := by simp [tailTransposeFunctor, NatIso.ofComponents]

protected instance tailTransposeEquivalence_inverse_additive :
    (tailTransposeEquivalence (X := X)).inverse.Additive :=
  inferInstanceAs ((tailTransposeFunctor (X := X)).rightOp.Additive)

protected instance tailTransposeEquivalence_inverse_linear :
    (tailTransposeEquivalence (X := X)).inverse.Linear ℚ := inferInstance

private def tailFunctorTransposeIso :
    transposeFunctor ⋙ (tailFunctor (X := X)) ≅
      (tailFunctor (X := X)).op ⋙ tailTransposeFunctor :=
  NatIso.ofComponents (fun A ↦ Iso.refl _) (by
    intro A B f
    simp [transposeFunctor, tailTransposeFunctor])

end HSFormal.ControlledObject
end

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3
end

section -- HSFormal.WeakInputs
namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3

open Set Filter
open scoped Topology

namespace HSFormal

private def CompactTorsionFreeContainsPadic : Prop :=
  ∀ (C : Type) [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C]
    [T2Space C] [SecondCountableTopology C], Nontrivial C →
    (∀ g : C, IsOfFinOrder g → g = 1) →
    ∃ (p : ℕ) (_ : Fact p.Prime) (ι : Multiplicative ℤ_[p] →* C),
      Continuous ι ∧ Function.Injective ι

protected def NewmanPrimeOrder : Prop :=
  ∀ (n : ℕ) (M : Type) [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ConnectedSpace M] (U : Set M),
    IsOpen U → U.Nonempty →
    ∃ ε > 0, ∀ q : ℕ, q.Prime → ∀ f : M ≃ₜ M, (∀ x, f^[q] x = x) →
      (∀ k : ℕ, ∀ x ∈ U, dist (f^[k] x) x < ε) → ∀ x, f x = x

theorem newmanPrimeOrder_of_uniformNewman (hN : HSFormal.UniformNewman) : HSFormal.NewmanPrimeOrder := by
  intro n M _ _ _ _ U hU hUne
  obtain ⟨ε, hε, hC⟩ := hN n M U hU hUne
  refine ⟨ε, hε, fun q hq f hper hdisp => ?_⟩
  set σ : Equiv.Perm M := f.toEquiv
  have hσpow : ∀ k : ℕ, ⇑(σ ^ k) = (⇑f)^[k] := fun k => Equiv.Perm.coe_pow σ k
  have hσfin : IsOfFinOrder σ := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨q, hq.pos, Equiv.ext fun x => by rw [hσpow]; exact hper x⟩
  let C := Subgroup.zpowers σ
  letI : TopologicalSpace C := ⊥
  haveI : DiscreteTopology C := ⟨rfl⟩
  haveI : Finite C := finite_zpowers.2 hσfin
  have hpow : ∀ c : C, ∃ k : ℕ, (fun x : M => c • x) = (⇑f)^[k] := by
    intro c
    obtain ⟨k, hk⟩ := (hσfin.mem_powers_iff_mem_zpowers).2 c.2
    exact ⟨k, funext fun x => by rw [Subgroup.smul_def, ← hk, Equiv.Perm.smul_def, hσpow]⟩
  haveI : ContinuousSMul C M := ⟨continuous_prod_of_discrete_left.2 fun c => by
    obtain ⟨k, hk⟩ := hpow c
    rw [hk]
    exact f.continuous.iterate k⟩
  have htriv := hC C (isLieGroup_of_discreteTopology C) fun c x hx => by
    obtain ⟨k, hk⟩ := hpow c
    rw [show c • x = (⇑f)^[k] x from congrFun hk x]
    exact hdisp k x hx
  intro x
  exact htriv ⟨σ, Subgroup.mem_zpowers σ⟩ x

section Reduction

variable {n : ℕ} {M : Type} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [SecondCountableTopology G]

theorem exists_prime_pow_ne_one {H : Type*} [Monoid H] {g : H} (hg : IsOfFinOrder g)
    (hne : g ≠ 1) : ∃ (q : ℕ) (j : ℕ), q.Prime ∧ (g ^ j) ^ q = 1 ∧ g ^ j ≠ 1 := by
  have h1 : orderOf g ≠ 1 := fun h => hne (orderOf_eq_one_iff.1 h)
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd h1
  have hm : 0 < orderOf g := hg.orderOf_pos
  refine ⟨q, orderOf g / q, hq, ?_, ?_⟩
  · rw [← pow_mul, Nat.div_mul_cancel hqd, pow_orderOf_eq_one]
  · exact pow_ne_one_of_lt_orderOf (Nat.div_pos (Nat.le_of_dvd hm hqd) hq.pos).ne'
      (Nat.div_lt_self hm hq.one_lt)

theorem noSmallSubgroups_of_metric' (hT : CompactTorsionFreeContainsPadic)
    (hNewman : HSFormal.NewmanPrimeOrder) (hP : HSFormal.PadicExclusion) [LocallyCompactSpace G]
    [MetricSpace M] [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [ConnectedSpace M] [MulAction G M] [ContinuousSMul G M] [FaithfulSMul G M] :
    NoSmallSubgroups G := by
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x₀
  obtain ⟨ε, hε, hN⟩ := hNewman n M (interior K) isOpen_interior
    ⟨x₀, mem_interior_iff_mem_nhds.2 hKx⟩
  obtain ⟨V, hV, hmove⟩ := exists_mem_nhds_uniform_displacement (G := G) hK hε
  obtain ⟨W, hW, hWV, hWc⟩ := local_compact_nhds hV
  refine ⟨W, hW, fun S hS => ?_⟩
  set T := S.topologicalClosure
  have hTW : (T : Set G) ⊆ W := by
    rw [Subgroup.topologicalClosure_coe]
    exact closure_minimal hS hWc.isClosed
  have hTc : IsCompact (T : Set G) := hWc.of_isClosed_subset S.isClosed_topologicalClosure hTW
  
  have hprime : ∀ h ∈ T, ∀ q : ℕ, q.Prime → h ^ q = 1 → h = 1 := by
    intro h hh q hq hpow
    have hit : ∀ (k : ℕ) (x : M), (⇑(Homeomorph.smul h))^[k] x = h ^ k • x := by
      intro k x
      have : ⇑(Homeomorph.smul (α := M) h) = fun y => h • y := funext (Homeomorph.smul_apply h)
      rw [this, smul_iterate]
    have hfix := hN q hq (Homeomorph.smul h)
      (fun x => by rw [hit, hpow, one_smul])
      (fun k x hx => by
        rw [hit]
        exact hmove _ (hWV (hTW (T.pow_mem hh k))) x (interior_subset hx))
    exact eq_of_smul_eq_smul (α := M) fun x => by
      rw [one_smul]; exact (Homeomorph.smul_apply h x).symm.trans (hfix x)
  
  have htf : ∀ g : T, IsOfFinOrder g → g = 1 := by
    intro g hg
    by_contra hne
    obtain ⟨q, j, hq, hpow, hne'⟩ := exists_prime_pow_ne_one hg hne
    refine hne' (Subtype.ext ?_)
    refine hprime _ (g ^ j).2 q hq ?_
    rw [← Subgroup.coe_pow, hpow, Subgroup.coe_one]
  haveI : CompactSpace T := isCompact_iff_compactSpace.mp hTc
  haveI : SecondCountableTopology T := inferInstanceAs (SecondCountableTopology (T : Set G))
  refine (Subgroup.eq_bot_iff_forall S).2 fun g hg => ?_
  by_contra hg1
  have hnt : Nontrivial T :=
    ⟨⟨⟨g, S.le_topologicalClosure hg⟩, 1, fun h => hg1 (congrArg Subtype.val h)⟩⟩
  obtain ⟨p, _, ι, hcont, hinj⟩ := hT T hnt htf
  exact false_of_padic_hom hP (n := n) (M := M) (T.subtype.comp ι)
    (continuous_subtype_val.comp hcont) (Subtype.val_injective.comp hinj)

end Reduction

theorem hilbertSmith_of_padicExclusion' (hNSS : HSFormal.NSSIsLie) (hT : CompactTorsionFreeContainsPadic)
    (hNewman : HSFormal.NewmanPrimeOrder) (hP : HSFormal.PadicExclusion) : HSFormal.HilbertSmith := by
  intro n M _ _ _ _ _ G _ _ _ _ _ _ _ _ _
  refine hNSS G ?_
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  letI : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  exact noSmallSubgroups_of_metric' (n := n) (M := M) hT hNewman hP

theorem hilbertSmith_all_of_padicExclusion' (hNSS : HSFormal.NSSIsLie)
    (hT : CompactTorsionFreeContainsPadic) (hNewman : HSFormal.NewmanPrimeOrder) (hP : HSFormal.PadicExclusion) :
    HSFormal.HilbertSmith ∧ HSFormal.HilbertSmithWithBoundary ∧ HSFormal.PadicExclusionWithBoundary :=
  have hHS := hilbertSmith_of_padicExclusion' hNSS hT hNewman hP
  ⟨hHS, hilbertSmithWithBoundary_of_hilbertSmith hHS,
    padicExclusionWithBoundary_of_padicExclusion hP⟩

end HSFormal

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3
end

section -- HSFormal.Compression
namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3

namespace HSFormal.Compression

noncomputable section

open CategoryTheory Category Limits Preadditive HomologicalComplex

variable {V : Type*} [Category V] [Preadditive V]

section Retract

protected def far {X Y : V} (R : Retract X Y) : Y ⟶ Y := 𝟙 Y - (CategoryTheory.CategoryStruct.comp R.r R.i)

protected def compress {X₁ Y₁ X₂ Y₂ : V} (R₁ : Retract X₁ Y₁) (R₂ : Retract X₂ Y₂) (f : Y₁ ⟶ Y₂) :
    X₁ ⟶ X₂ :=
  (CategoryTheory.CategoryStruct.comp R₁.i (CategoryTheory.CategoryStruct.comp f R₂.r))

variable {X Y : V} (R : Retract X Y)

lemma r_i : (CategoryTheory.CategoryStruct.comp R.r R.i) = 𝟙 Y - Compression.far R := by simp [Compression.far]

@[simp]
lemma far_r : (CategoryTheory.CategoryStruct.comp (Compression.far R) R.r) = 0 := by simp [Compression.far]

@[simp]
lemma i_far : (CategoryTheory.CategoryStruct.comp R.i (Compression.far R)) = 0 := by simp [Compression.far]

@[simp]
lemma far_far : (CategoryTheory.CategoryStruct.comp (Compression.far R) (Compression.far R)) = Compression.far R := by simp [Compression.far]

lemma compress_comp {X₁ Y₁ X₂ Y₂ X₃ Y₃ : V} (R₁ : Retract X₁ Y₁) (R₂ : Retract X₂ Y₂)
    (R₃ : Retract X₃ Y₃) (f : Y₁ ⟶ Y₂) (g : Y₂ ⟶ Y₃) :
    (CategoryTheory.CategoryStruct.comp (Compression.compress R₁ R₂ f) (Compression.compress R₂ R₃ g)) =
      Compression.compress R₁ R₃ ((CategoryTheory.CategoryStruct.comp f g)) - (CategoryTheory.CategoryStruct.comp R₁.i (CategoryTheory.CategoryStruct.comp f (CategoryTheory.CategoryStruct.comp (Compression.far R₂) (CategoryTheory.CategoryStruct.comp g R₃.r)))) := by
  simp [Compression.compress, Compression.far]

lemma compress_comp_eq_add {X₁ Y₁ X₂ Y₂ X₃ Y₃ : V} (R₁ : Retract X₁ Y₁) (R₂ : Retract X₂ Y₂)
    (R₃ : Retract X₃ Y₃) (f : Y₁ ⟶ Y₂) (g : Y₂ ⟶ Y₃) :
    Compression.compress R₁ R₃ ((CategoryTheory.CategoryStruct.comp f g)) =
      (CategoryTheory.CategoryStruct.comp (Compression.compress R₁ R₂ f) (Compression.compress R₂ R₃ g)) + (CategoryTheory.CategoryStruct.comp R₁.i (CategoryTheory.CategoryStruct.comp f (CategoryTheory.CategoryStruct.comp (Compression.far R₂) (CategoryTheory.CategoryStruct.comp g R₃.r)))) := by
  rw [compress_comp]; abel

theorem eq_9_4 {X₁ Y₁ X₂ Y₂ X₃ Y₃ : V} (R₁ : Retract X₁ Y₁) (R₂ : Retract X₂ Y₂)
    (R₃ : Retract X₃ Y₃) (β : Y₁ ⟶ Y₂) (α : Y₂ ⟶ Y₃) :
    (CategoryTheory.CategoryStruct.comp (Compression.compress R₁ R₂ β) (Compression.compress R₂ R₃ α)) - Compression.compress R₁ R₃ ((CategoryTheory.CategoryStruct.comp β α)) =
      -((CategoryTheory.CategoryStruct.comp R₁.i (CategoryTheory.CategoryStruct.comp β (CategoryTheory.CategoryStruct.comp (Compression.far R₂) (CategoryTheory.CategoryStruct.comp α R₃.r))))) := by
  rw [compress_comp]; abel

theorem eq_9_7_left {X' Y' : V} (R' : Retract X' Y') (b : Y ⟶ Y') (φ : Y' ⟶ Y) :
    (CategoryTheory.CategoryStruct.comp (Compression.compress R R' b) (Compression.compress R' R φ)) = Compression.compress R R ((CategoryTheory.CategoryStruct.comp b φ)) - (CategoryTheory.CategoryStruct.comp R.i (CategoryTheory.CategoryStruct.comp b (CategoryTheory.CategoryStruct.comp (Compression.far R') (CategoryTheory.CategoryStruct.comp φ R.r)))) :=
  compress_comp R R' R b φ

theorem eq_9_7_right {X' Y' : V} (R' : Retract X' Y') (b : Y ⟶ Y') (φ : Y' ⟶ Y) :
    (CategoryTheory.CategoryStruct.comp (Compression.compress R' R φ) (Compression.compress R R' b)) = Compression.compress R' R' ((CategoryTheory.CategoryStruct.comp φ b)) - (CategoryTheory.CategoryStruct.comp R'.i (CategoryTheory.CategoryStruct.comp φ (CategoryTheory.CategoryStruct.comp (Compression.far R) (CategoryTheory.CategoryStruct.comp b R'.r)))) :=
  compress_comp R' R R' φ b

omit [Preadditive V] in

@[simp]
theorem compress_id : Compression.compress R R (𝟙 Y) = 𝟙 X := by simp [Compression.compress]

omit [Preadditive V] in

theorem compress_one {G : Type*} [One G] (a : G → (Y ⟶ Y)) (ha : a 1 = 𝟙 Y) :
    Compression.compress R R (a 1) = 𝟙 X := by
  rw [ha, compress_id]

theorem eq_9_8 {U : V} (a : Y ⟶ Y) (z : U ⟶ Y) (hz : (CategoryTheory.CategoryStruct.comp z a) = z) :
    (CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp z R.r)) (Compression.compress R R a)) - (CategoryTheory.CategoryStruct.comp z R.r) = -((CategoryTheory.CategoryStruct.comp z (CategoryTheory.CategoryStruct.comp (Compression.far R) (CategoryTheory.CategoryStruct.comp a R.r)))) := by
  simp only [Compression.compress, Compression.far, assoc, sub_comp, comp_sub, id_comp, reassoc_of% hz]
  abel

end Retract

section Complex

variable {ι : Type*} {c : ComplexShape ι}

protected abbrev NearPart (X : ι → V) (D : HomologicalComplex V c) := ∀ k, Retract (X k) (D.X k)

variable {X : ι → V} {D : HomologicalComplex V c} (R : Compression.NearPart X D)

private def hatD (i j : ι) : X i ⟶ X j := Compression.compress (R i) (R j) (D.d i j)

private def compressFamily {X' : ι → V} {D' : HomologicalComplex V c} (R' : Compression.NearPart X' D')
    (H : ∀ i j, D.X i ⟶ D'.X j) (i j : ι) : X i ⟶ X' j :=
  Compression.compress (R i) (R' j) (H i j)

protected def FarClosed : Prop := ∀ i j, (CategoryTheory.CategoryStruct.comp (Compression.far (R i)) (CategoryTheory.CategoryStruct.comp (D.d i j) ((R j).r))) = 0

private def NearClosed : Prop := ∀ i j, (CategoryTheory.CategoryStruct.comp ((R i).i) (CategoryTheory.CategoryStruct.comp (D.d i j) (Compression.far (R j)))) = 0

private def sectionDefect (i j : ι) : X i ⟶ D.X j := (CategoryTheory.CategoryStruct.comp ((R i).i) (D.d i j)) - (CategoryTheory.CategoryStruct.comp (hatD R i j) ((R j).i))

private def retractionDefect (i j : ι) : D.X i ⟶ X j := (CategoryTheory.CategoryStruct.comp ((R i).r) (hatD R i j)) - (CategoryTheory.CategoryStruct.comp (D.d i j) ((R j).r))

theorem sectionDefect_eq (i j : ι) :
    sectionDefect R i j = (CategoryTheory.CategoryStruct.comp ((R i).i) (CategoryTheory.CategoryStruct.comp (D.d i j) (Compression.far (R j)))) := by
  simp [sectionDefect, hatD, Compression.compress, Compression.far]

theorem retractionDefect_eq (i j : ι) :
    retractionDefect R i j = -((CategoryTheory.CategoryStruct.comp (Compression.far (R i)) (CategoryTheory.CategoryStruct.comp (D.d i j) ((R j).r)))) := by
  simp [retractionDefect, hatD, Compression.compress, Compression.far]

theorem farClosed_iff : Compression.FarClosed R ↔ ∀ i j, retractionDefect R i j = 0 := by
  simp [Compression.FarClosed, retractionDefect_eq]

theorem nearClosed_iff : NearClosed R ↔ ∀ i j, sectionDefect R i j = 0 := by
  simp [NearClosed, sectionDefect_eq]

theorem farClosed_of_subcomplex {F : HomologicalComplex V c} (j : F ⟶ D)
    (q : ∀ k, D.X k ⟶ F.X k) (hq : ∀ k, Compression.far (R k) = (CategoryTheory.CategoryStruct.comp (q k) (j.f k)))
    (hj : ∀ k, (CategoryTheory.CategoryStruct.comp (j.f k) ((R k).r)) = 0) : Compression.FarClosed R := by
  intro k l
  rw [hq, assoc, j.comm_assoc, hj, comp_zero, comp_zero]

theorem farClosed_of_hom {C : HomologicalComplex V c} (R : Compression.NearPart C.X D) (p : D ⟶ C)
    (hp : ∀ k, (R k).r = p.f k) : Compression.FarClosed R := by
  intro k l
  have hk : (CategoryTheory.CategoryStruct.comp ((R k).i) (p.f k)) = 𝟙 _ := by rw [← hp]; exact (R k).retract
  rw [Compression.far, hp, hp, sub_comp, id_comp, assoc, ← p.comm, reassoc_of% hk, sub_self]

theorem hatD_eq_of_hom {C : HomologicalComplex V c} (R : Compression.NearPart C.X D) (p : D ⟶ C)
    (hp : ∀ k, (R k).r = p.f k) (i j : ι) : hatD R i j = C.d i j := by
  have hi : (CategoryTheory.CategoryStruct.comp ((R i).i) (p.f i)) = 𝟙 _ := by rw [← hp]; exact (R i).retract
  rw [hatD, Compression.compress, hp, ← p.comm, reassoc_of% hi]

theorem nearClosed_of_hom {C : HomologicalComplex V c} (R : Compression.NearPart C.X D) (s : C ⟶ D)
    (hs : ∀ k, (R k).i = s.f k) : NearClosed R := by
  intro k l
  have hl : (CategoryTheory.CategoryStruct.comp (s.f l) ((R l).r)) = 𝟙 _ := by rw [← hs]; exact (R l).retract
  simp only [Compression.far, hs, comp_sub, comp_id, Hom.comm_assoc, reassoc_of% hl, Hom.comm, sub_self]

theorem hatD_comp_hatD (h : Compression.FarClosed R ∨ NearClosed R) (i j k : ι) :
    (CategoryTheory.CategoryStruct.comp (hatD R i j) (hatD R j k)) = 0 := by
  rw [hatD, hatD, compress_comp, D.d_comp_d]
  rcases h with h | h
  · simp [h j k, Compression.compress]
  · simp [reassoc_of% (h i j), Compression.compress]

protected def compressed (h : Compression.FarClosed R ∨ NearClosed R) : HomologicalComplex V c where
  X := X
  d := hatD R
  shape i j hij := by rw [hatD, Compression.compress, D.shape i j hij, zero_comp, comp_zero]
  d_comp_d' i j k _ _ := hatD_comp_hatD R h i j k

@[simp] lemma compressed_X.{_lu0, _lu1, _lu2} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu2, _lu0} V] [CategoryTheory.Preadditive.{_lu2, _lu0} V] {ι : Type _lu1} {c : ComplexShape.{_lu1} ι} {X : ι → V} {D : HomologicalComplex.{_lu2, _lu0, _lu1} V c} (R : HSFormal.Compression.NearPart.{_lu0, _lu1, _lu2} X D) (h : HSFormal.Compression.FarClosed.{_lu0, _lu1, _lu2} R ∨ HSFormal.Compression.NearClosed.{_lu0, _lu1, _lu2} R) (a : ι), Eq.{_lu0 + 1} (HomologicalComplex.X.{_lu2, _lu0, _lu1} (HSFormal.Compression.compressed.{_lu0, _lu1, _lu2} R h) a) (X a) := by intros; rfl
@[simp] lemma compressed_d.{_lu0, _lu1, _lu2} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu2, _lu0} V] [CategoryTheory.Preadditive.{_lu2, _lu0} V] {ι : Type _lu1} {c : ComplexShape.{_lu1} ι} {X : ι → V} {D : HomologicalComplex.{_lu2, _lu0, _lu1} V c} (R : HSFormal.Compression.NearPart.{_lu0, _lu1, _lu2} X D) (h : HSFormal.Compression.FarClosed.{_lu0, _lu1, _lu2} R ∨ HSFormal.Compression.NearClosed.{_lu0, _lu1, _lu2} R) (i j : ι), Eq.{_lu2 + 1} (HomologicalComplex.d.{_lu2, _lu0, _lu1} (HSFormal.Compression.compressed.{_lu0, _lu1, _lu2} R h) i j) (HSFormal.Compression.hatD.{_lu0, _lu1, _lu2} R i j) := by intros; rfl
protected def quotientMap (h : Compression.FarClosed R) : D ⟶ Compression.compressed R (.inl h) where
  f k := (R k).r
  comm' i j _ := by
    have := (farClosed_iff R).1 h i j
    rw [retractionDefect, sub_eq_zero] at this
    exact this

@[simp] lemma quotientMap_f.{_lu0, _lu1, _lu2} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu2, _lu0} V] [CategoryTheory.Preadditive.{_lu2, _lu0} V] {ι : Type _lu1} {c : ComplexShape.{_lu1} ι} {X : ι → V} {D : HomologicalComplex.{_lu2, _lu0, _lu1} V c} (R : HSFormal.Compression.NearPart.{_lu0, _lu1, _lu2} X D) (h : HSFormal.Compression.FarClosed.{_lu0, _lu1, _lu2} R) (k : ι), Eq.{_lu2 + 1} (HomologicalComplex.Hom.f.{_lu2, _lu0, _lu1} (HSFormal.Compression.quotientMap.{_lu0, _lu1, _lu2} R h) k) (CategoryTheory.Retract.r.{_lu2, _lu0} (R k)) := by intros; rfl
private def sectionMap (h : NearClosed R) : Compression.compressed R (.inr h) ⟶ D where
  f k := (R k).i
  comm' i j _ := by
    have := (nearClosed_iff R).1 h i j
    rw [sectionDefect, sub_eq_zero] at this
    exact this

@[simp] lemma sectionMap_f.{_lu0, _lu1, _lu2} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu2, _lu0} V] [CategoryTheory.Preadditive.{_lu2, _lu0} V] {ι : Type _lu1} {c : ComplexShape.{_lu1} ι} {X : ι → V} {D : HomologicalComplex.{_lu2, _lu0, _lu1} V c} (R : HSFormal.Compression.NearPart.{_lu0, _lu1, _lu2} X D) (h : HSFormal.Compression.NearClosed.{_lu0, _lu1, _lu2} R) (k : ι), Eq.{_lu2 + 1} (HomologicalComplex.Hom.f.{_lu2, _lu0, _lu1} (HSFormal.Compression.sectionMap.{_lu0, _lu1, _lu2} R h) k) (CategoryTheory.Retract.i.{_lu2, _lu0} (R k)) := by intros; rfl
variable {X' : ι → V} {D' : HomologicalComplex V c} (R' : Compression.NearPart X' D')

private def compressHom (h' : NearClosed R') (h : Compression.FarClosed R) (φ : D' ⟶ D) :
    Compression.compressed R' (.inr h') ⟶ Compression.compressed R (.inl h) :=
  (CategoryTheory.CategoryStruct.comp (sectionMap R' h') (CategoryTheory.CategoryStruct.comp φ (Compression.quotientMap R h)))

@[simp]
theorem compressHom_f (h' : NearClosed R') (h : Compression.FarClosed R) (φ : D' ⟶ D) (k : ι) :
    (compressHom R R' h' h φ).f k = Compression.compress (R' k) (R k) (φ.f k) :=
  rfl

theorem compress_comm (f : D ⟶ D') (i j : ι) :
    (CategoryTheory.CategoryStruct.comp (Compression.compress (R i) (R' i) (f.f i)) (hatD R' i j)) - (CategoryTheory.CategoryStruct.comp (hatD R i j) (Compression.compress (R j) (R' j) (f.f j))) =
      (CategoryTheory.CategoryStruct.comp ((R i).i) (CategoryTheory.CategoryStruct.comp (f.f i) (retractionDefect R' i j))) + (CategoryTheory.CategoryStruct.comp (sectionDefect R i j) (CategoryTheory.CategoryStruct.comp (f.f j) ((R' j).r))) := by
  simp only [Compression.compress, retractionDefect, sectionDefect, hatD, comp_sub, sub_comp, assoc]
  rw [← f.comm_assoc]
  abel

theorem eq_9_5 (h : Compression.FarClosed R) (a : D ⟶ D) (i j : ι) :
    (CategoryTheory.CategoryStruct.comp (Compression.compress (R i) (R i) (a.f i)) (hatD R i j)) - (CategoryTheory.CategoryStruct.comp (hatD R i j) (Compression.compress (R j) (R j) (a.f j))) =
      (CategoryTheory.CategoryStruct.comp ((R i).i) (CategoryTheory.CategoryStruct.comp (D.d i j) (CategoryTheory.CategoryStruct.comp (Compression.far (R j)) (CategoryTheory.CategoryStruct.comp (a.f j) ((R j).r))))) := by
  rw [compress_comm, (farClosed_iff R).1 h, sectionDefect_eq]
  simp

theorem bHat_chainDefect (b : D ⟶ D') (i j : ι) :
    (CategoryTheory.CategoryStruct.comp (Compression.compress (R i) (R' i) (b.f i)) (hatD R' i j)) - (CategoryTheory.CategoryStruct.comp (hatD R i j) (Compression.compress (R j) (R' j) (b.f j))) =
      (CategoryTheory.CategoryStruct.comp ((R i).i) (CategoryTheory.CategoryStruct.comp (b.f i) (retractionDefect R' i j))) + (CategoryTheory.CategoryStruct.comp (sectionDefect R i j) (CategoryTheory.CategoryStruct.comp (b.f j) ((R' j).r))) :=
  compress_comm R R' b i j

theorem compress_homotopy_at (f g : D ⟶ D') (H : ∀ i j, D.X i ⟶ D'.X j) (i n p : ι)
    (hH : f.f i = (CategoryTheory.CategoryStruct.comp (D.d i n) (H n i)) + (CategoryTheory.CategoryStruct.comp (H i p) (D'.d p i)) + g.f i) :
    Compression.compress (R i) (R' i) (f.f i) - Compression.compress (R i) (R' i) (g.f i) -
        ((CategoryTheory.CategoryStruct.comp (hatD R i n) (compressFamily R R' H n i)) + (CategoryTheory.CategoryStruct.comp (compressFamily R R' H i p) (hatD R' p i))) =
      (CategoryTheory.CategoryStruct.comp (sectionDefect R i n) (CategoryTheory.CategoryStruct.comp (H n i) ((R' i).r))) - (CategoryTheory.CategoryStruct.comp ((R i).i) (CategoryTheory.CategoryStruct.comp (H i p) (retractionDefect R' p i))) := by
  simp only [Compression.compress, compressFamily, retractionDefect, sectionDefect, hatD, hH, comp_sub,
    sub_comp, comp_add, add_comp, assoc]
  abel

private def hatDH (H : ∀ i j, D.X i ⟶ D'.X j) (i : ι) : X i ⟶ X' i :=
  (CategoryTheory.CategoryStruct.comp (hatD R i (c.next i)) (compressFamily R R' H (c.next i) i)) +
    (CategoryTheory.CategoryStruct.comp (compressFamily R R' H i (c.prev i)) (hatD R' (c.prev i) i))

theorem hatDH_eq (h : Compression.FarClosed R ∨ NearClosed R) (h' : Compression.FarClosed R' ∨ NearClosed R')
    (H : ∀ i j, D.X i ⟶ D'.X j) (i : ι) :
    (hatDH R R' H i : (Compression.compressed R h).X i ⟶ (Compression.compressed R' h').X i) =
      dNext (C := Compression.compressed R h) (D := Compression.compressed R' h') i (compressFamily R R' H) +
        prevD (C := Compression.compressed R h) (D := Compression.compressed R' h') i (compressFamily R R' H) :=
  rfl

theorem compress_homotopy {f g : D ⟶ D'} (H : Homotopy f g) (i : ι) :
    Compression.compress (R i) (R' i) (f.f i) - Compression.compress (R i) (R' i) (g.f i) - hatDH R R' H.hom i =
      (CategoryTheory.CategoryStruct.comp (sectionDefect R i (c.next i)) (CategoryTheory.CategoryStruct.comp (H.hom (c.next i) i) ((R' i).r))) -
        (CategoryTheory.CategoryStruct.comp ((R i).i) (CategoryTheory.CategoryStruct.comp (H.hom i (c.prev i)) (retractionDefect R' (c.prev i) i))) :=
  compress_homotopy_at R R' f g H.hom i (c.next i) (c.prev i) (H.comm i)

theorem eq_9_6 (h : Compression.FarClosed R) {a₁ a₂ a₃ : D ⟶ D} (B : Homotopy ((CategoryTheory.CategoryStruct.comp a₁ a₂)) a₃) (i : ι) :
    (CategoryTheory.CategoryStruct.comp (Compression.compress (R i) (R i) (a₁.f i)) (Compression.compress (R i) (R i) (a₂.f i))) - Compression.compress (R i) (R i) (a₃.f i) -
      hatDH R R B.hom i =
      -((CategoryTheory.CategoryStruct.comp ((R i).i) (CategoryTheory.CategoryStruct.comp (a₁.f i) (CategoryTheory.CategoryStruct.comp (Compression.far (R i)) (CategoryTheory.CategoryStruct.comp (a₂.f i) ((R i).r)))))) +
        (CategoryTheory.CategoryStruct.comp ((R i).i) (CategoryTheory.CategoryStruct.comp (D.d i (c.next i)) (CategoryTheory.CategoryStruct.comp (Compression.far (R (c.next i))) (CategoryTheory.CategoryStruct.comp (B.hom (c.next i) i) ((R i).r))))) := by
  have key := compress_homotopy R R B i
  rw [comp_f, compress_comp_eq_add (R i) (R i) (R i), (farClosed_iff R).1 h, sectionDefect_eq,
    comp_zero, comp_zero, sub_zero] at key
  rw [← sub_eq_zero, ← sub_eq_zero.mpr key]
  simp only [assoc]
  abel

theorem inverse_defect_left (h : Compression.FarClosed R) {b : D ⟶ D'} {φ : D' ⟶ D}
    (H : Homotopy ((CategoryTheory.CategoryStruct.comp b φ)) (𝟙 D)) (i : ι) :
    (CategoryTheory.CategoryStruct.comp (Compression.compress (R i) (R' i) (b.f i)) (Compression.compress (R' i) (R i) (φ.f i))) - 𝟙 (X i) =
      hatDH R R H.hom i +
        (CategoryTheory.CategoryStruct.comp (sectionDefect R i (c.next i)) (CategoryTheory.CategoryStruct.comp (H.hom (c.next i) i) ((R i).r))) -
        (CategoryTheory.CategoryStruct.comp ((R i).i) (CategoryTheory.CategoryStruct.comp (b.f i) (CategoryTheory.CategoryStruct.comp (Compression.far (R' i)) (CategoryTheory.CategoryStruct.comp (φ.f i) ((R i).r))))) := by
  have key := compress_homotopy R R H i
  rw [comp_f, id_f, compress_comp_eq_add (R i) (R' i) (R i), compress_id,
    (farClosed_iff R).1 h, comp_zero, comp_zero, sub_zero] at key
  rw [← sub_eq_zero, ← sub_eq_zero.mpr key]
  abel

theorem inverse_defect_right (h' : NearClosed R') {b : D ⟶ D'} {φ : D' ⟶ D}
    (H' : Homotopy ((CategoryTheory.CategoryStruct.comp φ b)) (𝟙 D')) (i : ι) :
    (CategoryTheory.CategoryStruct.comp (Compression.compress (R' i) (R i) (φ.f i)) (Compression.compress (R i) (R' i) (b.f i))) - 𝟙 (X' i) =
      hatDH R' R' H'.hom i -
        (CategoryTheory.CategoryStruct.comp ((R' i).i) (CategoryTheory.CategoryStruct.comp (H'.hom i (c.prev i)) (retractionDefect R' (c.prev i) i))) -
        (CategoryTheory.CategoryStruct.comp ((R' i).i) (CategoryTheory.CategoryStruct.comp (φ.f i) (CategoryTheory.CategoryStruct.comp (Compression.far (R i)) (CategoryTheory.CategoryStruct.comp (b.f i) ((R' i).r))))) := by
  have key := compress_homotopy R' R' H' i
  rw [comp_f, id_f, compress_comp_eq_add (R' i) (R i) (R' i), compress_id,
    (nearClosed_iff R').1 h', zero_comp, zero_sub] at key
  rw [← sub_eq_zero, ← sub_eq_zero.mpr key]
  abel

theorem adjoint_defect (h : Compression.FarClosed R) (h' : NearClosed R') {a : D ⟶ D} {a' : D' ⟶ D'}
    {φ : D' ⟶ D} (W : Homotopy ((CategoryTheory.CategoryStruct.comp φ a)) ((CategoryTheory.CategoryStruct.comp a' φ))) (i : ι) :
    (CategoryTheory.CategoryStruct.comp (Compression.compress (R' i) (R i) (φ.f i)) (Compression.compress (R i) (R i) (a.f i))) -
        (CategoryTheory.CategoryStruct.comp (Compression.compress (R' i) (R' i) (a'.f i)) (Compression.compress (R' i) (R i) (φ.f i))) - hatDH R' R W.hom i =
      -((CategoryTheory.CategoryStruct.comp ((R' i).i) (CategoryTheory.CategoryStruct.comp (φ.f i) (CategoryTheory.CategoryStruct.comp (Compression.far (R i)) (CategoryTheory.CategoryStruct.comp (a.f i) ((R i).r)))))) +
        (CategoryTheory.CategoryStruct.comp ((R' i).i) (CategoryTheory.CategoryStruct.comp (a'.f i) (CategoryTheory.CategoryStruct.comp (Compression.far (R' i)) (CategoryTheory.CategoryStruct.comp (φ.f i) ((R i).r))))) := by
  have key := compress_homotopy R' R W i
  rw [comp_f, comp_f, compress_comp_eq_add (R' i) (R i) (R i),
    compress_comp_eq_add (R' i) (R' i) (R i), (nearClosed_iff R').1 h', (farClosed_iff R).1 h,
    zero_comp, comp_zero, comp_zero, sub_zero] at key
  rw [← sub_eq_zero, ← sub_eq_zero.mpr key]
  abel

end Complex

protected structure StrictInvolution (V : Type*) [Category V] [Preadditive V] where
  
  star : ∀ {X Y : V}, (X ⟶ Y) → (Y ⟶ X)
  star_comp : ∀ {X Y Z : V} (f : X ⟶ Y) (g : Y ⟶ Z), star ((CategoryTheory.CategoryStruct.comp f g)) = (CategoryTheory.CategoryStruct.comp (star g) (star f))
  star_id : ∀ X : V, star (𝟙 X) = 𝟙 X
  star_add : ∀ {X Y : V} (f g : X ⟶ Y), star (f + g) = star f + star g
  star_star : ∀ {X Y : V} (f : X ⟶ Y), star (star f) = f

namespace StrictInvolution

variable (J : Compression.StrictInvolution V)

protected def starHom (X Y : V) : (X ⟶ Y) →+ (Y ⟶ X) := AddMonoidHom.mk' J.star J.star_add

@[simp]
lemma star_zero {X Y : V} : J.star (0 : X ⟶ Y) = 0 := map_zero (J.starHom X Y)

@[simp]
lemma star_neg {X Y : V} (f : X ⟶ Y) : J.star (-f) = -J.star f := map_neg (J.starHom X Y) f

@[simp]
lemma star_sub {X Y : V} (f g : X ⟶ Y) : J.star (f - g) = J.star f - J.star g :=
  map_sub (J.starHom X Y) f g

@[simp]
lemma star_units_smul {X Y : V} (u : ℤˣ) (f : X ⟶ Y) : J.star (u • f) = u • J.star f := by
  rw [Units.smul_def, Units.smul_def]
  exact map_zsmul (J.starHom X Y) (u : ℤ) f

@[simp] lemma star_id_simp.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] (self : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V) (X : V), Eq.{_lu1 + 1} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} self (CategoryTheory.CategoryStruct.id.{_lu1, _lu0} X)) (CategoryTheory.CategoryStruct.id.{_lu1, _lu0} X) := @HSFormal.Compression.StrictInvolution.star_id.{_lu0, _lu1}
@[simp] lemma star_star_simp.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] (self : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V) {X Y : V} (f : Quiver.Hom.{_lu1, _lu0} X Y), Eq.{_lu1 + 1} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} self (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} self f)) f := @HSFormal.Compression.StrictInvolution.star_star.{_lu0, _lu1}

end StrictInvolution

section Duality

variable (J : Compression.StrictInvolution V)

private def starRetract {X Y : V} (R : Retract X Y) : Retract X Y where
  i := J.star R.r
  r := J.star R.i
  retract := by rw [← J.star_comp, R.retract, J.star_id]

@[simp] lemma starRetract_i.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] (J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V) {X Y : V} (R : CategoryTheory.Retract.{_lu1, _lu0} X Y), Eq.{_lu1 + 1} (CategoryTheory.Retract.i.{_lu1, _lu0} (HSFormal.Compression.starRetract.{_lu0, _lu1} J R)) (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (CategoryTheory.Retract.r.{_lu1, _lu0} R)) := by intros; rfl
@[simp] lemma starRetract_r.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] (J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V) {X Y : V} (R : CategoryTheory.Retract.{_lu1, _lu0} X Y), Eq.{_lu1 + 1} (CategoryTheory.Retract.r.{_lu1, _lu0} (HSFormal.Compression.starRetract.{_lu0, _lu1} J R)) (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (CategoryTheory.Retract.i.{_lu1, _lu0} R)) := by intros; rfl
@[simp]
lemma far_starRetract {X Y : V} (R : Retract X Y) : Compression.far (starRetract J R) = J.star (Compression.far R) := by
  simp [Compression.far, J.star_comp]

lemma compress_star {X₁ Y₁ X₂ Y₂ : V} (R₁ : Retract X₁ Y₁) (R₂ : Retract X₂ Y₂) (f : Y₁ ⟶ Y₂) :
    Compression.compress (starRetract J R₂) (starRetract J R₁) (J.star f) = J.star (Compression.compress R₁ R₂ f) := by
  simp [Compression.compress, J.star_comp]

variable (N : ℤ)

protected abbrev dualComplex (D : ChainComplex V ℤ) : ChainComplex V ℤ where
  X r := D.X (N - r)
  d r r' := r.negOnePow • J.star (D.d (N - r') (N - r))
  shape r r' hr := by
    rw [D.shape, J.star_zero, smul_zero]
    simp only [ComplexShape.down_Rel] at hr ⊢
    omega
  d_comp_d' r r' r'' _ _ := by
    rw [Linear.units_smul_comp, Linear.comp_units_smul, ← J.star_comp, D.d_comp_d, J.star_zero,
      smul_zero, smul_zero]

@[simp] lemma dualComplex_X.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] (J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V) (N : ℤ) (D : ChainComplex.{_lu1, _lu0, 0} V ℤ) (r : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.Compression.dualComplex.{_lu0, _lu1} J N D) r) (HomologicalComplex.X.{_lu1, _lu0, 0} D (HSub.hSub.{0, 0, 0} N r)) := by intros; rfl
@[simp] lemma dualComplex_d.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] (J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V) (N : ℤ) (D : ChainComplex.{_lu1, _lu0, 0} V ℤ) (r r' : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.d.{_lu1, _lu0, 0} (HSFormal.Compression.dualComplex.{_lu0, _lu1} J N D) r r') (HSMul.hSMul.{0, _lu1, _lu1} r.negOnePow (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.d.{_lu1, _lu0, 0} D (HSub.hSub.{0, 0, 0} N r') (HSub.hSub.{0, 0, 0} N r)))) := by intros; rfl
protected def dualHom {D D' : ChainComplex V ℤ} (f : D ⟶ D') : Compression.dualComplex J N D' ⟶ Compression.dualComplex J N D where
  f r := J.star (f.f (N - r))
  comm' r r' _ := by
    simp only [dualComplex_d, Linear.comp_units_smul, Linear.units_smul_comp, ← J.star_comp,
      Hom.comm]

@[simp] lemma dualHom_f.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] (J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V) (N : ℤ) {D D' : ChainComplex.{_lu1, _lu0, 0} V ℤ} (f : Quiver.Hom.{_lu1, max _lu0 _lu1} D D') (r : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} (HSFormal.Compression.dualHom.{_lu0, _lu1} J N f) r) (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} f (HSub.hSub.{0, 0, 0} N r))) := by intros; rfl
@[simp]
lemma dualHom_comp {D D' D'' : ChainComplex V ℤ} (f : D ⟶ D') (g : D' ⟶ D'') :
    Compression.dualHom J N ((CategoryTheory.CategoryStruct.comp f g)) = (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N g) (Compression.dualHom J N f)) := by
  ext r; simp [J.star_comp]

@[simp]
lemma dualHom_id (D : ChainComplex V ℤ) : Compression.dualHom J N (𝟙 D) = 𝟙 _ := by
  ext r; simp

protected def dualHomotopy {D D' : ChainComplex V ℤ} {f g : D ⟶ D'} (T : Homotopy f g) :
    Homotopy (Compression.dualHom J N f) (Compression.dualHom J N g) where
  hom r r' := (r + 1).negOnePow • J.star (T.hom (N - r') (N - r))
  zero r r' hr := by
    rw [T.zero, J.star_zero, smul_zero]
    simp only [ComplexShape.down_Rel] at hr ⊢
    omega
  comm r := by
    have hT := T.comm (N - r)
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel (N - r) (N - (r + 1)) by simp; omega),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (N - (r - 1)) (N - r) by simp; omega)] at hT
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel r (r - 1) by simp),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (r + 1) r by simp)]
    simp only [dualHom_f, dualComplex_d, hT, J.star_add, Linear.units_smul_comp,
      Linear.comp_units_smul, ← J.star_comp, smul_smul, sub_add_cancel, Int.units_mul_self,
      one_smul]
    abel

@[simp] lemma dualHomotopy_hom.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] (J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V) (N : ℤ) {D D' : ChainComplex.{_lu1, _lu0, 0} V ℤ} {f g : Quiver.Hom.{_lu1, max _lu0 _lu1} D D'} (T : Homotopy.{_lu1, _lu0, 0} f g) (r r' : ℤ), Eq.{_lu1 + 1} (Homotopy.hom.{_lu1, _lu0, 0} (HSFormal.Compression.dualHomotopy.{_lu0, _lu1} J N T) r r') (HSMul.hSMul.{0, _lu1, _lu1} (HAdd.hAdd.{0, 0, 0} r 1).negOnePow (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (Homotopy.hom.{_lu1, _lu0, 0} T (HSub.hSub.{0, 0, 0} N r') (HSub.hSub.{0, 0, 0} N r)))) := by intros; rfl
private def adjointHomotopy {D : ChainComplex V ℤ} {a b : D ⟶ D} {φ : Compression.dualComplex J N D ⟶ D}
    (T : Homotopy ((CategoryTheory.CategoryStruct.comp a b)) (𝟙 D)) (U : Homotopy ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N a) (CategoryTheory.CategoryStruct.comp φ a))) φ) :
    Homotopy ((CategoryTheory.CategoryStruct.comp φ a)) ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N b) φ)) :=
  (Homotopy.ofEq (by simp)).trans <| ((Compression.dualHomotopy J N T).compRight ((CategoryTheory.CategoryStruct.comp φ a))).symm.trans <|
    (Homotopy.ofEq (by simp)).trans (U.compLeft (Compression.dualHom J N b))

lemma adjointHomotopy_hom {D : ChainComplex V ℤ} {a b : D ⟶ D} {φ : Compression.dualComplex J N D ⟶ D}
    (T : Homotopy ((CategoryTheory.CategoryStruct.comp a b)) (𝟙 D)) (U : Homotopy ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N a) (CategoryTheory.CategoryStruct.comp φ a))) φ) (r r' : ℤ) :
    (adjointHomotopy J N T U).hom r r' =
      -((CategoryTheory.CategoryStruct.comp ((Compression.dualHomotopy J N T).hom r r') (CategoryTheory.CategoryStruct.comp (φ.f r') (a.f r')))) + (CategoryTheory.CategoryStruct.comp ((Compression.dualHom J N b).f r) (U.hom r r')) := by
  simp [adjointHomotopy, Homotopy.ofEq, Homotopy.trans, Homotopy.symm, Homotopy.compRight,
    Homotopy.compLeft]

variable {X : ℤ → V} {D : ChainComplex V ℤ} (R : Compression.NearPart X D)

protected def dualNearPart : Compression.NearPart (fun r ↦ X (N - r)) (Compression.dualComplex J N D) :=
  fun r ↦ starRetract J (R (N - r))

@[simp]
lemma dualNearPart_i (r : ℤ) : (Compression.dualNearPart J N R r).i = J.star (R (N - r)).r := rfl

@[simp]
lemma dualNearPart_r (r : ℤ) : (Compression.dualNearPart J N R r).r = J.star (R (N - r)).i := rfl

theorem nearClosed_dual (h : Compression.FarClosed R) : NearClosed (Compression.dualNearPart J N R) := by
  intro r r'
  simp only [Compression.dualNearPart, far_starRetract, starRetract_i, dualComplex_d, Linear.units_smul_comp,
    Linear.comp_units_smul, ← J.star_comp, assoc]
  rw [h (N - r') (N - r), J.star_zero, smul_zero]

theorem farClosed_dual (h : NearClosed R) : Compression.FarClosed (Compression.dualNearPart J N R) := by
  intro r r'
  simp only [Compression.dualNearPart, far_starRetract, starRetract_r, dualComplex_d, Linear.units_smul_comp,
    Linear.comp_units_smul, ← J.star_comp, assoc]
  rw [h (N - r') (N - r), J.star_zero, smul_zero]

theorem hatD_dual (r r' : ℤ) :
    hatD (Compression.dualNearPart J N R) r r' = r.negOnePow • J.star (hatD R (N - r') (N - r)) := by
  simp only [hatD, Compression.dualNearPart, ← compress_star, dualComplex_d]
  simp [Compression.compress, Linear.units_smul_comp, Linear.comp_units_smul]

theorem compressed_dual (h : Compression.FarClosed R) :
    Compression.compressed (Compression.dualNearPart J N R) (.inr (nearClosed_dual J N R h)) =
      Compression.dualComplex J N (Compression.compressed R (.inl h)) :=
  HomologicalComplex.ext rfl fun r r' _ ↦
    (Category.comp_id _).trans ((hatD_dual J N R r r').trans (Category.id_comp _).symm)

theorem retractionDefect_dual (r r' : ℤ) :
    retractionDefect (Compression.dualNearPart J N R) r r' =
      (r + 1).negOnePow • J.star (sectionDefect R (N - r') (N - r)) := by
  rw [retractionDefect, hatD_dual, sectionDefect, J.star_sub, Int.negOnePow_succ, Units.neg_smul,
    smul_sub]
  simp only [dualNearPart_r, dualComplex_d, Linear.comp_units_smul, Linear.units_smul_comp,
    ← J.star_comp]
  abel

theorem sectionDefect_dual (r r' : ℤ) :
    sectionDefect (Compression.dualNearPart J N R) r r' =
      (r + 1).negOnePow • J.star (retractionDefect R (N - r') (N - r)) := by
  rw [sectionDefect, hatD_dual, retractionDefect, J.star_sub, Int.negOnePow_succ, Units.neg_smul,
    smul_sub]
  simp only [dualNearPart_i, dualComplex_d, Linear.comp_units_smul, Linear.units_smul_comp,
    ← J.star_comp]
  abel

theorem compress_dualHom {X' : ℤ → V} {D' : ChainComplex V ℤ} (R' : Compression.NearPart X' D') (f : D ⟶ D')
    (r : ℤ) :
    Compression.compress (Compression.dualNearPart J N R' r) (Compression.dualNearPart J N R r) ((Compression.dualHom J N f).f r) =
      J.star (Compression.compress (R (N - r)) (R' (N - r)) (f.f (N - r))) :=
  compress_star J _ _ _

theorem adjoint_formula (h : Compression.FarClosed R) {a b : D ⟶ D} {φ : Compression.dualComplex J N D ⟶ D}
    (W : Homotopy ((CategoryTheory.CategoryStruct.comp φ a)) ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N b) φ))) (r : ℤ) :
    (CategoryTheory.CategoryStruct.comp (Compression.compress (Compression.dualNearPart J N R r) (R r) (φ.f r)) (Compression.compress (R r) (R r) (a.f r))) -
        (CategoryTheory.CategoryStruct.comp (J.star (Compression.compress (R (N - r)) (R (N - r)) (b.f (N - r)))) (Compression.compress (Compression.dualNearPart J N R r) (R r) (φ.f r))) -
        hatDH (Compression.dualNearPart J N R) R W.hom r =
      -((CategoryTheory.CategoryStruct.comp (J.star (R (N - r)).r) (CategoryTheory.CategoryStruct.comp (φ.f r) (CategoryTheory.CategoryStruct.comp (Compression.far (R r)) (CategoryTheory.CategoryStruct.comp (a.f r) ((R r).r)))))) +
        (CategoryTheory.CategoryStruct.comp (J.star (R (N - r)).r) (CategoryTheory.CategoryStruct.comp (J.star (b.f (N - r))) (CategoryTheory.CategoryStruct.comp (J.star (Compression.far (R (N - r)))) (CategoryTheory.CategoryStruct.comp (φ.f r) ((R r).r))))) := by
  rw [← compress_dualHom J N R R b r, adjoint_defect R (Compression.dualNearPart J N R) h
    (nearClosed_dual J N R h) W r]
  simp [Compression.dualNearPart]

protected def hatPhi (h : Compression.FarClosed R) (φ : Compression.dualComplex J N D ⟶ D) :
    Compression.dualComplex J N (Compression.compressed R (.inl h)) ⟶ Compression.compressed R (.inl h) where
  f r := Compression.compress (Compression.dualNearPart J N R r) (R r) (φ.f r)
  comm' r r' _ := by
    have := (compressHom R (Compression.dualNearPart J N R) (nearClosed_dual J N R h) h φ).comm r r'
    rw [compressHom_f, compressHom_f] at this
    exact this.trans (by rw [compressed_d, hatD_dual]; rfl)

@[simp] lemma hatPhi_f.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] (J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V) (N : ℤ) {X : ℤ → V} {D : ChainComplex.{_lu1, _lu0, 0} V ℤ} (R : HSFormal.Compression.NearPart.{_lu0, 0, _lu1} X D) (h : HSFormal.Compression.FarClosed.{_lu0, 0, _lu1} R) (φ : Quiver.Hom.{_lu1, max _lu1 _lu0} (HSFormal.Compression.dualComplex.{_lu0, _lu1} J N D) D) (r : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} (HSFormal.Compression.hatPhi.{_lu0, _lu1} J N R h φ) r) (HSFormal.Compression.compress.{_lu0, _lu1} (HSFormal.Compression.dualNearPart.{_lu0, _lu1} J N R r) (R r) (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} φ r)) := by intros; rfl
protected def transposeFamily (Y : ℤ → V) (φ : ∀ r, Y (N - r) ⟶ Y r) (r : ℤ) : Y (N - r) ⟶ Y r :=
  (r * (N - r)).negOnePow • ((CategoryTheory.CategoryStruct.comp (J.star (φ (N - r))) (eqToHom (congrArg Y (sub_sub_cancel N r)))))

lemma retract_r_eqToHom {ι : Type*} {c : ComplexShape ι} {X : ι → V}
    {D : HomologicalComplex V c} (R : Compression.NearPart X D) {k k' : ι} (h : k = k') :
    (CategoryTheory.CategoryStruct.comp ((R k).r) (eqToHom (congrArg X h))) = (CategoryTheory.CategoryStruct.comp (eqToHom (congrArg D.X h)) ((R k').r)) := by
  subst h; simp

theorem compress_symmetric (φ : ∀ r, D.X (N - r) ⟶ D.X r)
    (hφ : ∀ r, φ r = Compression.transposeFamily J N D.X φ r) (r : ℤ) :
    Compression.compress (Compression.dualNearPart J N R r) (R r) (φ r) =
      Compression.transposeFamily J N X (fun s ↦ Compression.compress (Compression.dualNearPart J N R s) (R s) (φ s)) r := by
  rw [Compression.transposeFamily, hφ r, Compression.transposeFamily]
  simp only [Compression.compress, dualNearPart_i, J.star_comp, J.star_star, assoc, Linear.comp_units_smul,
    Linear.units_smul_comp]
  rw [retract_r_eqToHom R (sub_sub_cancel N r)]

end Duality

section Controlled

open ControlledObject

variable (X : Type*) [PseudoMetricSpace X]

private def controlledInvolution : Compression.StrictInvolution (ControlledObject X) where
  star := controlledTranspose
  star_comp := controlledTranspose_comp
  star_id := controlledTranspose_id
  star_add := controlledTranspose_add
  star_star := controlledTranspose_transpose

private def tailInvolution : Compression.StrictInvolution (TailCategory X) where
  star := tailTranspose
  star_comp := tailTranspose_comp
  star_id := tailTranspose_id
  star_add := tailTranspose_add
  star_star := tailTranspose_transpose

end Controlled

end

end HSFormal.Compression

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3
end

section -- HSFormal.GraphCornerChain
namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3

namespace HSFormal.GraphCorner

open CategoryTheory Category Limits Preadditive Opposite HomologicalComplex HSFormal.Compression

noncomputable section

variable {V : Type*} [Category V] [Preadditive V] (J : Compression.StrictInvolution V) (N : ℤ)

private abbrev ChainHomotopyCategory (V : Type*) [Category V] [Preadditive V] :=
  HomotopyCategory V (ComplexShape.down ℤ)

protected abbrev chainDual : (ChainComplex V ℤ)ᵒᵖ ⥤ ChainComplex V ℤ where
  obj D := Compression.dualComplex J N D.unop
  map f := Compression.dualHom J N f.unop

@[simp] lemma chainDual_map.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] (J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V) (N : ℤ) {X Y : Opposite.{max (_lu0 + 1) (_lu1 + 1)} (ChainComplex.{_lu1, _lu0, 0} V ℤ)} (f : Quiver.Hom.{_lu1, max _lu0 _lu1} X Y), Eq.{_lu1 + 1} (CategoryTheory.Functor.map.{_lu1, _lu1, max _lu0 _lu1, max _lu0 _lu1} (HSFormal.GraphCorner.chainDual.{_lu0, _lu1} J N) f) (HSFormal.Compression.dualHom.{_lu0, _lu1} J N (Quiver.Hom.unop.{max _lu0 _lu1, _lu1} f)) := by intros; rfl
@[simp] lemma chainDual_obj_X.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] (J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V) (N : ℤ) (D : Opposite.{max (_lu0 + 1) (_lu1 + 1)} (ChainComplex.{_lu1, _lu0, 0} V ℤ)) (r : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.X.{_lu1, _lu0, 0} (CategoryTheory.Functor.obj.{_lu1, _lu1, max _lu0 _lu1, max _lu0 _lu1} (HSFormal.GraphCorner.chainDual.{_lu0, _lu1} J N) D) r) (HomologicalComplex.X.{_lu1, _lu0, 0} (Opposite.unop.{max (_lu0 + 1) (_lu1 + 1)} D) (HSub.hSub.{0, 0, 0} N r)) := by intros; rfl
@[simp] lemma chainDual_obj_d.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] (J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V) (N : ℤ) (D : Opposite.{max (_lu0 + 1) (_lu1 + 1)} (ChainComplex.{_lu1, _lu0, 0} V ℤ)) (r r' : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.d.{_lu1, _lu0, 0} (CategoryTheory.Functor.obj.{_lu1, _lu1, max _lu0 _lu1, max _lu0 _lu1} (HSFormal.GraphCorner.chainDual.{_lu0, _lu1} J N) D) r r') (HSMul.hSMul.{0, _lu1, _lu1} r.negOnePow (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.d.{_lu1, _lu0, 0} (Opposite.unop.{max (_lu0 + 1) (_lu1 + 1)} D) (HSub.hSub.{0, 0, 0} N r') (HSub.hSub.{0, 0, 0} N r)))) := by intros; rfl
protected instance : (GraphCorner.chainDual J N).Additive where
  map_add := by
    intros
    ext
    simp [J.star_add]

private def homotopyDualAux : ChainHomotopyCategory V ⥤ (ChainHomotopyCategory V)ᵒᵖ :=
  CategoryTheory.Quotient.lift _
    ((GraphCorner.chainDual J N).rightOp ⋙ (HomotopyCategory.quotient V (ComplexShape.down ℤ)).op)
    fun _ _ _ _ ⟨h⟩ ↦ Quiver.Hom.unop_inj
      (HomotopyCategory.eq_of_homotopy _ _ (Compression.dualHomotopy J N h))

protected instance : (homotopyDualAux J N).Additive := by
  have : (HomotopyCategory.quotient V (ComplexShape.down ℤ) ⋙ homotopyDualAux J N).Additive :=
    inferInstanceAs ((GraphCorner.chainDual J N).rightOp ⋙
      (HomotopyCategory.quotient V (ComplexShape.down ℤ)).op).Additive
  exact Functor.additive_of_full_essSurj_comp (HomotopyCategory.quotient V _) _

protected def homotopyDual : (ChainHomotopyCategory V)ᵒᵖ ⥤ ChainHomotopyCategory V :=
  (homotopyDualAux J N).leftOp

protected instance : (GraphCorner.homotopyDual J N).Additive := by
  dsimp [GraphCorner.homotopyDual]
  infer_instance

@[simp]
lemma dualMap_homotopyDual_quotient_map {C D : ChainComplex V ℤ} (f : C ⟶ D) :
    GraphCorner.dualMap (GraphCorner.homotopyDual J N) ((HomotopyCategory.quotient V _).map f) =
      (HomotopyCategory.quotient V _).map (Compression.dualHom J N f) := rfl

lemma eqToHom_comp_d (D : ChainComplex V ℤ) {a b a' b' : ℤ} (ha : a = a') (hb : b = b') :
    (CategoryTheory.CategoryStruct.comp (eqToHom (congrArg D.X ha)) (D.d a' b')) = (CategoryTheory.CategoryStruct.comp (D.d a b) (eqToHom (congrArg D.X hb))) := by
  subst ha hb
  simp

lemma f_comp_eqToHom {D D' : ChainComplex V ℤ} (f : D ⟶ D') {a a' : ℤ} (h : a = a') :
    (CategoryTheory.CategoryStruct.comp (f.f a) (eqToHom (congrArg D'.X h))) = (CategoryTheory.CategoryStruct.comp (eqToHom (congrArg D.X h)) (f.f a')) := by
  subst h
  simp

protected def bidual (D : ChainComplex V ℤ) : Compression.dualComplex J N (Compression.dualComplex J N D) ⟶ D where
  f r := (r * (N - r)).negOnePow • eqToHom (congrArg D.X (sub_sub_cancel N r))
  comm' r r' h := by
    simp only [ComplexShape.down_Rel] at h
    subst h
    simp only [dualComplex_d, J.star_units_smul, J.star_star, Linear.units_smul_comp,
      Linear.comp_units_smul, smul_smul]
    rw [eqToHom_comp_d D (sub_sub_cancel N (r' + 1)) (sub_sub_cancel N r')]
    congr 1
    rw [← Int.negOnePow_add, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
    exact ⟨-r' - 1, by ring⟩

@[simp] lemma bidual_f.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] (J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V) (N : ℤ) (D : ChainComplex.{_lu1, _lu0, 0} V ℤ) (r : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} (HSFormal.GraphCorner.bidual.{_lu0, _lu1} J N D) r) (HSMul.hSMul.{0, _lu1, _lu1} (HMul.hMul.{0, 0, 0} r (HSub.hSub.{0, 0, 0} N r)).negOnePow (CategoryTheory.eqToHom.{_lu1, _lu0} (HSFormal.GraphCorner.bidual._proof_1.{_lu0, _lu1} N D r))) := by intros; rfl
lemma bidual_naturality {D D' : ChainComplex V ℤ} (f : D ⟶ D') :
    (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N (Compression.dualHom J N f)) (GraphCorner.bidual J N D')) = (CategoryTheory.CategoryStruct.comp (GraphCorner.bidual J N D) f) := by
  ext r
  simp only [comp_f, dualHom_f, J.star_star, bidual_f, Linear.comp_units_smul,
    Linear.units_smul_comp]
  rw [f_comp_eqToHom f (sub_sub_cancel N r)]

private def homotopyBidual : (GraphCorner.homotopyDual J N).rightOp ⋙ GraphCorner.homotopyDual J N ⟶ 𝟭 _ where
  app X := (HomotopyCategory.quotient V _).map (GraphCorner.bidual J N X.as)
  naturality X Y f := by
    obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient V _).map_surjective f
    change (CategoryTheory.CategoryStruct.comp ((HomotopyCategory.quotient V _).map (Compression.dualHom J N (Compression.dualHom J N f))) _) = _
    exact ((HomotopyCategory.quotient V _).map_comp _ _).symm.trans
      ((congrArg (HomotopyCategory.quotient V _).map (bidual_naturality J N f)).trans
        ((HomotopyCategory.quotient V _).map_comp _ _))

theorem transpose_quotient_map {D : ChainComplex V ℤ} (φ : Compression.dualComplex J N D ⟶ D) :
    GraphCorner.transpose (GraphCorner.homotopyDual J N) (homotopyBidual J N) ((HomotopyCategory.quotient V _).map φ) =
      (HomotopyCategory.quotient V _).map ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N φ) (GraphCorner.bidual J N D))) := by
  rfl

theorem dualHom_comp_bidual_f {D : ChainComplex V ℤ} (φ : Compression.dualComplex J N D ⟶ D) (r : ℤ) :
    ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N φ) (GraphCorner.bidual J N D))).f r = Compression.transposeFamily J N D.X (fun s ↦ φ.f s) r := by
  simp [Compression.transposeFamily, Linear.comp_units_smul]

protected structure HomotopyIsometryAction (G : Type) [Group G] (C : ChainComplex V ℤ)
    (φ : Compression.dualComplex J N C ⟶ C) where
  
  act : G → (C ⟶ C)
  act_one : act 1 = 𝟙 C
  
  mul : ∀ g h, Homotopy ((CategoryTheory.CategoryStruct.comp (act h) (act g))) (act (g * h))
  
  isometry : ∀ g, Homotopy ((CategoryTheory.CategoryStruct.comp φ (act g))) ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N (act g⁻¹)) φ))

namespace HomotopyIsometryAction

variable {J N} {G : Type} [Group G] {C : ChainComplex V ℤ} {φ : Compression.dualComplex J N C ⟶ C}
  (a : GraphCorner.HomotopyIsometryAction J N G C φ)

private def toEnd : G →* End ((HomotopyCategory.quotient V (ComplexShape.down ℤ)).obj C) where
  toFun g := (HomotopyCategory.quotient V _).map (a.act g)
  map_one' := by
    rw [a.act_one, CategoryTheory.Functor.map_id]
    rfl
  map_mul' g h := by
    rw [End.mul_def, ← CategoryTheory.Functor.map_comp]
    exact (HomotopyCategory.eq_of_homotopy _ _ (a.mul g h)).symm

theorem isIsometryAction :
    IsIsometryAction (GraphCorner.homotopyDual J N) a.toEnd ((HomotopyCategory.quotient V _).map φ) := by
  intro g
  change (CategoryTheory.CategoryStruct.comp ((HomotopyCategory.quotient V _).map φ) ((HomotopyCategory.quotient V _).map (a.act g))) =
    (CategoryTheory.CategoryStruct.comp ((HomotopyCategory.quotient V _).map (Compression.dualHom J N (a.act g⁻¹))) ((HomotopyCategory.quotient V _).map φ))
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  exact HomotopyCategory.eq_of_homotopy _ _ (a.isometry g)

end HomotopyIsometryAction

section Graph

variable {J N} [Linear ℚ V] {G : Type} [Group G] [Fintype G] {C : ChainComplex V ℤ}
  {φ : Compression.dualComplex J N C ⟶ C} (a : GraphCorner.HomotopyIsometryAction J N G C φ) [HasBiproduct fun _ : G ↦ C]

theorem quotient_map_graphIdem :
    (HomotopyCategory.quotient V _).map (GraphCorner.graphIdem a.act) =
      (CategoryTheory.CategoryStruct.comp ((graphMapIso (HomotopyCategory.quotient V _)).hom) (CategoryTheory.CategoryStruct.comp (GraphCorner.graphIdem a.toEnd) ((graphMapIso (HomotopyCategory.quotient V _)).inv))) :=
  map_graphIdem _ _

omit [Linear ℚ V] [Group G] in
theorem quotient_map_graphForm :
    (HomotopyCategory.quotient V _).map (GraphCorner.graphForm (G := G) (GraphCorner.chainDual J N) φ) =
      (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap (GraphCorner.homotopyDual J N) (graphMapIso (HomotopyCategory.quotient V _)).inv) (CategoryTheory.CategoryStruct.comp (GraphCorner.graphForm (GraphCorner.homotopyDual J N) ((HomotopyCategory.quotient V _).map φ)) ((graphMapIso (HomotopyCategory.quotient V _)).inv))) := by
  simp only [GraphCorner.graphForm, Functor.map_sum, sum_comp, comp_sum, CategoryTheory.Functor.map_comp,
    assoc]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hι : (HomotopyCategory.quotient V _).map (biproduct.ι (fun _ : G ↦ C) g) =
      (CategoryTheory.CategoryStruct.comp (biproduct.ι _ g) ((graphMapIso (HomotopyCategory.quotient V _)).inv)) := by
    simp
  rw [← dualMap_comp_assoc, ← hι]
  erw [Category.assoc, ← hι]
  rfl

private def graphIdemHomotopy : Homotopy ((CategoryTheory.CategoryStruct.comp (GraphCorner.graphIdem a.act) (GraphCorner.graphIdem a.act))) (GraphCorner.graphIdem a.act) :=
  HomotopyCategory.homotopyOfEq _ _ (by
    rw [CategoryTheory.Functor.map_comp, quotient_map_graphIdem]
    simp only [assoc, Iso.inv_hom_id_assoc, graphIdem_comp_graphIdem_assoc])

private def graphFormHomotopy :
    Homotopy ((CategoryTheory.CategoryStruct.comp (GraphCorner.graphForm (GraphCorner.chainDual J N) φ) (GraphCorner.graphIdem a.act)))
      ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N (GraphCorner.graphIdem a.act)) (GraphCorner.graphForm (GraphCorner.chainDual J N) φ))) :=
  HomotopyCategory.homotopyOfEq _ _ (by
    have h := graphForm_comp_graphIdem a.toEnd a.isIsometryAction
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      ← dualMap_homotopyDual_quotient_map, quotient_map_graphIdem, quotient_map_graphForm]
    simp only [dualMap_comp, assoc]
    repeat erw [Category.assoc]
    erw [Iso.inv_hom_id_assoc]
    erw [← dualMap_comp_assoc (GraphCorner.homotopyDual J N) (graphMapIso _).inv (graphMapIso _).hom]
    rw [Iso.inv_hom_id, dualMap_id, id_comp]
    erw [reassoc_of% h])

theorem lemma_5_2_chain {D : ChainHomotopyCategory V} (R : Retract D (GraphCorner.graph G _))
    (hR : (CategoryTheory.CategoryStruct.comp R.r R.i) = GraphCorner.graphIdem a.toEnd) :
    (CategoryTheory.CategoryStruct.comp (GraphCorner.dualMap (GraphCorner.homotopyDual J N) (cornerToSheet a.toEnd R)) (CategoryTheory.CategoryStruct.comp (cornerForm (GraphCorner.homotopyDual J N) (GraphCorner.order G)
          (GraphCorner.graphForm (GraphCorner.homotopyDual J N) ((HomotopyCategory.quotient V _).map φ)) R) (cornerToSheet a.toEnd R))) = (HomotopyCategory.quotient V _).map φ ∧
      IsIso (cornerToSheet a.toEnd R) :=
  ⟨lemma_5_2 hR a.isIsometryAction, (cornerIso hR).isIso_hom⟩

end Graph

end

end HSFormal.GraphCorner

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3
end

section -- HSFormal.LTheory.SymmetricComplex
namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression

noncomputable section

universe v u

variable {V : Type u} [Category.{v} V] [Preadditive V] (J : Compression.StrictInvolution V) (N : ℤ)

section Lemmas

lemma negOnePow_eq_of_eq {a b : ℤ} (k : ℤ) (h : a = b + 2 * k) : a.negOnePow = b.negOnePow := by
  rw [h, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]

omit [Preadditive V] in
lemma eqToHom_naturality₂ {X Y : ℤ → V} (F : ∀ i j, X i ⟶ Y j) {a a' b b' : ℤ} (ha : a = a')
    (hb : b = b') : (CategoryTheory.CategoryStruct.comp (F a b) (eqToHom (congrArg Y hb))) = (CategoryTheory.CategoryStruct.comp (eqToHom (congrArg X ha)) (F a' b')) := by
  subst ha hb; simp

lemma f_comp_eqToHom {C D : ChainComplex V ℤ} (f : C ⟶ D) {a b : ℤ} (h : a = b) :
    (CategoryTheory.CategoryStruct.comp (f.f a) (eqToHom (congrArg D.X h))) = (CategoryTheory.CategoryStruct.comp (eqToHom (congrArg C.X h)) (f.f b)) := by
  subst h; simp

lemma star_eqToHom {X Y : V} (h : X = Y) : J.star (eqToHom h) = eqToHom h.symm := by
  subst h; simp

lemma star_rat_smul [Linear ℚ V] {X Y : V} (q : ℚ) (f : X ⟶ Y) : J.star (q • f) = q • J.star f :=
  map_rat_smul (J.starHom X Y) q f

lemma units_smul_rat_smul [Linear ℚ V] {X Y : V} (u : ℤˣ) (q : ℚ) (f : X ⟶ Y) :
    u • q • f = q • u • f := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

protected def homotopyCongr {ι : Type*} {c : ComplexShape ι} {C D : HomologicalComplex V c}
    {f g f' g' : C ⟶ D} (H : Homotopy f g) (hf : f = f') (hg : g = g') : Homotopy f' g' where
  hom := H.hom
  zero := H.zero
  comm i := by subst hf hg; exact H.comm i

@[simp] lemma homotopyCongr_hom.{_lu0, _lu1, _lu2} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {ι : Type _lu2} {c : ComplexShape.{_lu2} ι} {C D : HomologicalComplex.{_lu0, _lu1, _lu2} V c} {f g f' g' : Quiver.Hom.{max _lu2 _lu0, max (max _lu1 _lu2) _lu0} C D} (H : Homotopy.{_lu0, _lu1, _lu2} f g) (hf : Eq.{max (_lu2 + 1) (_lu0 + 1)} f f') (hg : Eq.{max (_lu2 + 1) (_lu0 + 1)} g g') (i j : ι), Eq.{_lu0 + 1} (Homotopy.hom.{_lu0, _lu1, _lu2} (HSFormal.LTheory.homotopyCongr.{_lu0, _lu1, _lu2} H hf hg) i j) (Homotopy.hom.{_lu0, _lu1, _lu2} H i j) := by intros; rfl
variable {C D : ChainComplex V ℤ}

@[simp]
lemma dualHom_add (f g : C ⟶ D) : Compression.dualHom J N (f + g) = Compression.dualHom J N f + Compression.dualHom J N g := by
  ext; simp [J.star_add]

@[simp]
lemma dualHom_zero : Compression.dualHom J N (0 : C ⟶ D) = 0 := by ext; simp

@[simp]
lemma dualHom_neg (f : C ⟶ D) : Compression.dualHom J N (-f) = -Compression.dualHom J N f := by ext; simp

@[simp]
lemma dualHom_smul [Linear ℚ V] (q : ℚ) (f : C ⟶ D) : Compression.dualHom J N (q • f) = q • Compression.dualHom J N f := by
  ext; simp [star_rat_smul]

end Lemmas

section Transpose

protected def bidual (C : ChainComplex V ℤ) : Compression.dualComplex J N (Compression.dualComplex J N C) ≅ C :=
  Hom.isoOfComponents
    (fun r ↦
      { hom := (r * (N - r)).negOnePow • eqToHom (congrArg C.X (sub_sub_cancel N r))
        inv := (r * (N - r)).negOnePow • eqToHom (congrArg C.X (sub_sub_cancel N r)).symm
        hom_inv_id := by simp [smul_smul]
        inv_hom_id := by simp [smul_smul] })
    (fun r r' h ↦ by
      obtain rfl : r = r' + 1 := by simp at h; omega
      simp only [dualComplex_d, J.star_units_smul, J.star_star, Linear.units_smul_comp,
        Linear.comp_units_smul, smul_smul]
      rw [eqToHom_naturality₂ C.d (sub_sub_cancel N (r' + 1)) (sub_sub_cancel N r')]
      congr 1
      rw [← Int.negOnePow_add, ← Int.negOnePow_add]
      exact negOnePow_eq_of_eq (-(r' + 1)) (by ring))

@[simp]
lemma bidual_hom_f (C : ChainComplex V ℤ) (r : ℤ) :
    (LTheory.bidual J N C).hom.f r =
      (r * (N - r)).negOnePow • eqToHom (congrArg C.X (sub_sub_cancel N r)) := rfl

@[simp]
lemma bidual_inv_f (C : ChainComplex V ℤ) (r : ℤ) :
    (LTheory.bidual J N C).inv.f r =
      (r * (N - r)).negOnePow • eqToHom (congrArg C.X (sub_sub_cancel N r)).symm := rfl

lemma dualHom_dualHom_comp_bidual_hom {C D : ChainComplex V ℤ} (f : C ⟶ D) :
    (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N (Compression.dualHom J N f)) ((LTheory.bidual J N D).hom)) = (CategoryTheory.CategoryStruct.comp ((LTheory.bidual J N C).hom) f) := by
  ext r
  simp only [comp_f, dualHom_f, J.star_star, bidual_hom_f, Linear.comp_units_smul,
    Linear.units_smul_comp]
  rw [f_comp_eqToHom f (sub_sub_cancel N r)]

@[simp]
lemma dualHom_bidual_hom_comp_bidual_hom (C : ChainComplex V ℤ) :
    (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N (LTheory.bidual J N C).hom) ((LTheory.bidual J N (Compression.dualComplex J N C)).hom)) = 𝟙 _ := by
  ext r
  simp only [comp_f, dualHom_f, bidual_hom_f, J.star_units_smul, star_eqToHom,
    Linear.units_smul_comp, Linear.comp_units_smul, eqToHom_trans, smul_smul, id_f]
  rw [← Int.negOnePow_add, show r * (N - r) + (N - r) * (N - (N - r)) = 2 * (r * (N - r)) by ring,
    Int.negOnePow_two_mul, one_smul, eqToHom_refl]

@[simp] lemma dualHom_bidual_hom_comp_bidual_hom_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V) (N : ℤ) (C : ChainComplex.{_lu0, _lu1, 0} V ℤ) {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualComplex.{_lu1, _lu0} J N C) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J N (CategoryTheory.Iso.hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.bidual.{_lu0, _lu1} J N C))) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (CategoryTheory.Iso.hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.bidual.{_lu0, _lu1} J N (HSFormal.Compression.dualComplex.{_lu1, _lu0} J N C))) h)) h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.dualHom_bidual_hom_comp_bidual_hom.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma dualHom_bidual_hom_f_comp_bidual_hom_f (C : ChainComplex V ℤ) (r : ℤ) :
    (CategoryTheory.CategoryStruct.comp ((Compression.dualHom J N (LTheory.bidual J N C).hom).f r) ((LTheory.bidual J N (Compression.dualComplex J N C)).hom.f r)) = 𝟙 _ := by
  rw [← comp_f, dualHom_bidual_hom_comp_bidual_hom, id_f]

lemma dualHom_bidual_hom_f_comp_bidual_hom_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V) (N : ℤ) (C : ChainComplex.{_lu0, _lu1, 0} V ℤ) (r : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} C (HSub.hSub.{0, 0, 0} N r)) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J N (CategoryTheory.Iso.hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.bidual.{_lu0, _lu1} J N C))) r) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (CategoryTheory.Iso.hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.bidual.{_lu0, _lu1} J N (HSFormal.Compression.dualComplex.{_lu1, _lu0} J N C))) r) h)) h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.dualHom_bidual_hom_f_comp_bidual_hom_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
protected def transposeHom {C D : ChainComplex V ℤ} (φ : Compression.dualComplex J N C ⟶ D) : Compression.dualComplex J N D ⟶ C :=
  (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N φ) ((LTheory.bidual J N C).hom))

variable {J N} {C D : ChainComplex V ℤ}

lemma transposeHom_f (φ : Compression.dualComplex J N C ⟶ D) (r : ℤ) :
    (LTheory.transposeHom J N φ).f r = (r * (N - r)).negOnePow •
      ((CategoryTheory.CategoryStruct.comp (J.star (φ.f (N - r))) (eqToHom (congrArg C.X (sub_sub_cancel N r))))) := by
  simp [LTheory.transposeHom]

lemma transposeHom_f_eq_transposeFamily (φ : Compression.dualComplex J N C ⟶ C) (r : ℤ) :
    (LTheory.transposeHom J N φ).f r = Compression.transposeFamily J N C.X (fun s ↦ φ.f s) r :=
  transposeHom_f φ r

@[simp]
lemma transposeHom_transposeHom (φ : Compression.dualComplex J N C ⟶ D) :
    LTheory.transposeHom J N (LTheory.transposeHom J N φ) = φ := by
  simp only [LTheory.transposeHom, dualHom_comp, assoc, dualHom_dualHom_comp_bidual_hom,
    dualHom_bidual_hom_comp_bidual_hom_assoc]

lemma transposeHom_injective : Function.Injective (LTheory.transposeHom J N : (Compression.dualComplex J N C ⟶ D) → _) :=
  fun φ φ' h ↦ by rw [← transposeHom_transposeHom φ, h, transposeHom_transposeHom]

lemma transposeHom_comp {C' D' : ChainComplex V ℤ} (a : C ⟶ C') (φ : Compression.dualComplex J N C ⟶ D)
    (g : D ⟶ D') :
    LTheory.transposeHom J N ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N a) (CategoryTheory.CategoryStruct.comp φ g))) = (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N g) (CategoryTheory.CategoryStruct.comp (LTheory.transposeHom J N φ) a)) := by
  simp only [LTheory.transposeHom, dualHom_comp, assoc, dualHom_dualHom_comp_bidual_hom]

lemma transposeHom_conj {C' : ChainComplex V ℤ} (f : C ⟶ C') (φ : Compression.dualComplex J N C ⟶ C) :
    LTheory.transposeHom J N ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N f) (CategoryTheory.CategoryStruct.comp φ f))) = (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N f) (CategoryTheory.CategoryStruct.comp (LTheory.transposeHom J N φ) f)) :=
  transposeHom_comp f φ f

@[simp]
lemma transposeHom_add (φ φ' : Compression.dualComplex J N C ⟶ D) :
    LTheory.transposeHom J N (φ + φ') = LTheory.transposeHom J N φ + LTheory.transposeHom J N φ' := by
  simp [LTheory.transposeHom]

@[simp]
lemma transposeHom_neg (φ : Compression.dualComplex J N C ⟶ D) :
    LTheory.transposeHom J N (-φ) = -LTheory.transposeHom J N φ := by
  simp [LTheory.transposeHom]

@[simp]
lemma transposeHom_zero : LTheory.transposeHom J N (0 : Compression.dualComplex J N C ⟶ D) = 0 := by
  simp [LTheory.transposeHom]

@[simp]
lemma transposeHom_smul [Linear ℚ V] (q : ℚ) (φ : Compression.dualComplex J N C ⟶ D) :
    LTheory.transposeHom J N (q • φ) = q • LTheory.transposeHom J N φ := by
  simp [LTheory.transposeHom]

variable (J N) in

protected def IsStrictSymm (φ : Compression.dualComplex J N C ⟶ C) : Prop :=
  LTheory.transposeHom J N φ = φ

lemma IsStrictSymm.conj {C' : ChainComplex V ℤ} {φ : Compression.dualComplex J N C ⟶ C}
    (h : LTheory.IsStrictSymm J N φ) (f : C ⟶ C') : LTheory.IsStrictSymm J N ((CategoryTheory.CategoryStruct.comp (Compression.dualHom J N f) (CategoryTheory.CategoryStruct.comp φ f))) := by
  rw [LTheory.IsStrictSymm, transposeHom_conj, h]

lemma IsStrictSymm.add {φ φ' : Compression.dualComplex J N C ⟶ C} (h : LTheory.IsStrictSymm J N φ)
    (h' : LTheory.IsStrictSymm J N φ') : LTheory.IsStrictSymm J N (φ + φ') := by
  rw [LTheory.IsStrictSymm, transposeHom_add, h, h']

lemma IsStrictSymm.neg {φ : Compression.dualComplex J N C ⟶ C} (h : LTheory.IsStrictSymm J N φ) :
    LTheory.IsStrictSymm J N (-φ) := by
  rw [LTheory.IsStrictSymm, transposeHom_neg, h]

variable (J N) in

protected def symmetrize [Linear ℚ V] (φ : Compression.dualComplex J N C ⟶ C) : Compression.dualComplex J N C ⟶ C :=
  (1 / 2 : ℚ) • (φ + LTheory.transposeHom J N φ)

lemma isStrictSymm_symmetrize [Linear ℚ V] (φ : Compression.dualComplex J N C ⟶ C) :
    LTheory.IsStrictSymm J N (LTheory.symmetrize J N φ) := by
  simp [LTheory.IsStrictSymm, LTheory.symmetrize, add_comm]

lemma IsStrictSymm.symmetrize_eq [Linear ℚ V] {φ : Compression.dualComplex J N C ⟶ C}
    (h : LTheory.IsStrictSymm J N φ) : LTheory.symmetrize J N φ = φ := by
  rw [LTheory.symmetrize, show LTheory.transposeHom J N φ = φ from h, ← two_smul ℚ φ, smul_smul]; norm_num

end Transpose

section HomotopyTranspose

variable {J N} {C D : ChainComplex V ℤ}

variable (J N) in

protected def transposeHomFamily (h : ∀ i j, (Compression.dualComplex J N C).X i ⟶ D.X j) :
    ∀ i j, (Compression.dualComplex J N D).X i ⟶ C.X j :=
  fun r r' ↦ (r + 1).negOnePow • (CategoryTheory.CategoryStruct.comp (J.star (h (N - r') (N - r))) ((LTheory.bidual J N C).hom.f r'))

variable (J N) in

protected def transposeHomotopy {φ φ' : Compression.dualComplex J N C ⟶ D} (H : Homotopy φ φ') :
    Homotopy (LTheory.transposeHom J N φ) (LTheory.transposeHom J N φ') :=
  (Compression.dualHomotopy J N H).compRight (LTheory.bidual J N C).hom

lemma transposeHomotopy_hom {φ φ' : Compression.dualComplex J N C ⟶ D} (H : Homotopy φ φ') :
    (LTheory.transposeHomotopy J N H).hom = LTheory.transposeHomFamily J N H.hom := by
  funext r r'
  simp [LTheory.transposeHomotopy, LTheory.transposeHomFamily, smul_smul, mul_comm]

lemma dualHomotopy_compRight_hom {E : ChainComplex V ℤ} {f g : C ⟶ D} (H : Homotopy f g)
    (e : D ⟶ E) (r r' : ℤ) :
    (Compression.dualHomotopy J N (H.compRight e)).hom r r' =
      (CategoryTheory.CategoryStruct.comp ((Compression.dualHom J N e).f r) ((Compression.dualHomotopy J N H).hom r r')) := by
  simp [J.star_comp]

lemma dualHomotopy_dualHomotopy_hom_comp {f g : C ⟶ D} (H : Homotopy f g) (r r' : ℤ) :
    (CategoryTheory.CategoryStruct.comp ((Compression.dualHomotopy J N (Compression.dualHomotopy J N H)).hom r r') ((LTheory.bidual J N D).hom.f r')) =
      (CategoryTheory.CategoryStruct.comp ((LTheory.bidual J N C).hom.f r) (H.hom r r')) := by
  simp only [dualHomotopy_hom, J.star_units_smul, J.star_star, bidual_hom_f,
    Linear.units_smul_comp, Linear.comp_units_smul, smul_smul]
  rw [eqToHom_naturality₂ H.hom (sub_sub_cancel N r) (sub_sub_cancel N r')]
  by_cases h : r' = r + 1
  · subst h
    congr 1
    rw [← Int.negOnePow_add, ← Int.negOnePow_add]
    exact negOnePow_eq_of_eq (N - r) (by ring)
  · rw [H.zero r r' (by simp; omega), comp_zero, smul_zero, smul_zero]

@[simp]
lemma transposeHomotopy_transposeHomotopy_hom {φ φ' : Compression.dualComplex J N C ⟶ D}
    (H : Homotopy φ φ') : (LTheory.transposeHomotopy J N (LTheory.transposeHomotopy J N H)).hom = H.hom := by
  funext r r'
  simp only [LTheory.transposeHomotopy, Homotopy.compRight_hom]
  erw [dualHomotopy_compRight_hom]
  simp only [assoc, dualHomotopy_dualHomotopy_hom_comp,
    dualHom_bidual_hom_f_comp_bidual_hom_f_assoc]

lemma transposeHomFamily_transposeHomFamily {φ φ' : Compression.dualComplex J N C ⟶ D} (H : Homotopy φ φ') :
    LTheory.transposeHomFamily J N (LTheory.transposeHomFamily J N H.hom) = H.hom := by
  rw [← transposeHomotopy_hom, ← transposeHomotopy_hom, transposeHomotopy_transposeHomotopy_hom]

lemma transposeHomFamily_add (h h' : ∀ i j, (Compression.dualComplex J N C).X i ⟶ D.X j) :
    LTheory.transposeHomFamily J N (h + h') = LTheory.transposeHomFamily J N h + LTheory.transposeHomFamily J N h' := by
  funext r r'
  simp [LTheory.transposeHomFamily, J.star_add]

lemma transposeHomFamily_smul [Linear ℚ V] (q : ℚ) (h : ∀ i j, (Compression.dualComplex J N C).X i ⟶ D.X j) :
    LTheory.transposeHomFamily J N (q • h) = q • LTheory.transposeHomFamily J N h := by
  funext r r'
  simp [LTheory.transposeHomFamily, star_rat_smul, units_smul_rat_smul]

variable (J N) in

protected def IsSymmHomotopy {φ φ' : Compression.dualComplex J N C ⟶ C} (H : Homotopy φ φ') : Prop :=
  (LTheory.transposeHomotopy J N H).hom = H.hom

variable [Linear ℚ V]

protected def symmHomotopy {φ φ' : Compression.dualComplex J N C ⟶ C} (hφ : LTheory.IsStrictSymm J N φ)
    (hφ' : LTheory.IsStrictSymm J N φ') (H : Homotopy φ φ') : Homotopy φ φ' :=
  LTheory.homotopyCongr ((H.add (LTheory.transposeHomotopy J N H)).smul (1 / 2 : ℚ))
    (by rw [show LTheory.transposeHom J N φ = φ from hφ, ← two_smul ℚ φ, smul_smul]; norm_num)
    (by rw [show LTheory.transposeHom J N φ' = φ' from hφ', ← two_smul ℚ φ', smul_smul]; norm_num)

lemma symmHomotopy_hom {φ φ' : Compression.dualComplex J N C ⟶ C} (hφ : LTheory.IsStrictSymm J N φ)
    (hφ' : LTheory.IsStrictSymm J N φ') (H : Homotopy φ φ') :
    (LTheory.symmHomotopy hφ hφ' H).hom = (1 / 2 : ℚ) • (H.hom + LTheory.transposeHomFamily J N H.hom) := by
  funext r r'
  simp [LTheory.symmHomotopy, transposeHomotopy_hom]

lemma isSymmHomotopy_symmHomotopy {φ φ' : Compression.dualComplex J N C ⟶ C} (hφ : LTheory.IsStrictSymm J N φ)
    (hφ' : LTheory.IsStrictSymm J N φ') (H : Homotopy φ φ') :
    LTheory.IsSymmHomotopy J N (LTheory.symmHomotopy hφ hφ' H) := by
  rw [LTheory.IsSymmHomotopy, transposeHomotopy_hom, symmHomotopy_hom, transposeHomFamily_smul,
    transposeHomFamily_add, transposeHomFamily_transposeHomFamily, add_comm]

theorem exists_symm_homotopy {φ φ' : Compression.dualComplex J N C ⟶ C} (hφ : LTheory.IsStrictSymm J N φ)
    (hφ' : LTheory.IsStrictSymm J N φ') (H : Homotopy φ φ') :
    ∃ H' : Homotopy φ φ', LTheory.IsSymmHomotopy J N H' :=
  ⟨_, isSymmHomotopy_symmHomotopy hφ hφ' H⟩

private def homotopySymmetrize {φ : Compression.dualComplex J N C ⟶ C} (H : Homotopy φ (LTheory.transposeHom J N φ)) :
    Homotopy φ (LTheory.symmetrize J N φ) :=
  LTheory.homotopyCongr (((Homotopy.refl φ).add H).smul (1 / 2 : ℚ))
    (by rw [← two_smul ℚ φ, smul_smul]; norm_num) rfl

end HomotopyTranspose

section Kar

variable {J N} {C D : ChainComplex V ℤ}

protected def SupportedIn (p : C ⟶ C) (lo hi : ℤ) : Prop :=
  ∀ r, r < lo ∨ hi < r → p.f r = 0

lemma SupportedIn.mono {p : C ⟶ C} {lo hi lo' hi' : ℤ} (h : LTheory.SupportedIn p lo hi) (hlo : lo' ≤ lo)
    (hhi : hi ≤ hi') : LTheory.SupportedIn p lo' hi' :=
  fun r hr ↦ h r (by omega)

lemma SupportedIn.dualHom {p : C ⟶ C} {lo hi : ℤ} (h : LTheory.SupportedIn p lo hi) :
    LTheory.SupportedIn (Compression.dualHom J N p) (N - hi) (N - lo) :=
  fun r hr ↦ by rw [dualHom_f, h (N - r) (by omega), J.star_zero]

lemma SupportedIn.f_eq_zero {p : C ⟶ C} {lo hi : ℤ} (h : LTheory.SupportedIn p lo hi) {f : C ⟶ D}
    (hf : (CategoryTheory.CategoryStruct.comp p f) = f) (r : ℤ) (hr : r < lo ∨ hi < r) : f.f r = 0 := by
  rw [← hf, comp_f, h r hr, zero_comp]

lemma SupportedIn.f_eq_zero' {q : D ⟶ D} {lo hi : ℤ} (h : LTheory.SupportedIn q lo hi) {f : C ⟶ D}
    (hf : (CategoryTheory.CategoryStruct.comp f q) = f) (r : ℤ) (hr : r < lo ∨ hi < r) : f.f r = 0 := by
  rw [← hf, comp_f, h r hr, comp_zero]

protected def karHomotopy {p : C ⟶ C} {q : D ⟶ D} {f g : C ⟶ D} (H : Homotopy f g)
    (hf : (CategoryTheory.CategoryStruct.comp p (CategoryTheory.CategoryStruct.comp f q)) = f) (hg : (CategoryTheory.CategoryStruct.comp p (CategoryTheory.CategoryStruct.comp g q)) = g) : Homotopy f g :=
  LTheory.homotopyCongr ((H.compRight q).compLeft p) hf hg

@[simp] lemma karHomotopy_hom.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C D : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p : Quiver.Hom.{_lu0, max _lu1 _lu0} C C} {q : Quiver.Hom.{_lu0, max _lu1 _lu0} D D} {f g : Quiver.Hom.{_lu0, max _lu1 _lu0} C D} (H : Homotopy.{_lu0, _lu1, 0} f g) (hf : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} p (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} f q)) f) (hg : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} p (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} g q)) g) (i j : ℤ), Eq.{_lu0 + 1} (Homotopy.hom.{_lu0, _lu1, 0} (HSFormal.LTheory.karHomotopy.{_lu0, _lu1} H hf hg) i j) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} p i) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (Homotopy.hom.{_lu0, _lu1, 0} H i j) (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} q j))) := by intros; rfl
variable (J N) in

protected def IsPoincare (p : C ⟶ C) (φ : Compression.dualComplex J N C ⟶ C) : Prop :=
  ∃ ψ : C ⟶ Compression.dualComplex J N C, (CategoryTheory.CategoryStruct.comp p (CategoryTheory.CategoryStruct.comp ψ (Compression.dualHom J N p))) = ψ ∧
    Nonempty (Homotopy ((CategoryTheory.CategoryStruct.comp ψ φ)) p) ∧ Nonempty (Homotopy ((CategoryTheory.CategoryStruct.comp φ ψ)) (Compression.dualHom J N p))

lemma IsPoincare.of_homotopy {p : C ⟶ C} {φ φ' : Compression.dualComplex J N C ⟶ C}
    (h : LTheory.IsPoincare J N p φ) (H : Homotopy φ φ') : LTheory.IsPoincare J N p φ' := by
  obtain ⟨ψ, hψ, ⟨H₁⟩, ⟨H₂⟩⟩ := h
  exact ⟨ψ, hψ, ⟨((Homotopy.refl ψ).comp H).symm.trans H₁⟩,
    ⟨(H.comp (Homotopy.refl ψ)).symm.trans H₂⟩⟩

lemma IsPoincare.neg {p : C ⟶ C} {φ : Compression.dualComplex J N C ⟶ C} (h : LTheory.IsPoincare J N p φ) :
    LTheory.IsPoincare J N p (-φ) := by
  obtain ⟨ψ, hψ, ⟨H₁⟩, ⟨H₂⟩⟩ := h
  exact ⟨-ψ, by simp [hψ], ⟨LTheory.homotopyCongr H₁ (by simp) rfl⟩, ⟨LTheory.homotopyCongr H₂ (by simp) rfl⟩⟩

variable (J N) in

protected structure SymPoincare where
  C : ChainComplex V ℤ
  p : C ⟶ C
  p_idem : (CategoryTheory.CategoryStruct.comp p p) = p
  support : LTheory.SupportedIn p 0 N
  φ : Compression.dualComplex J N C ⟶ C
  φ_kar : (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N p) (CategoryTheory.CategoryStruct.comp φ p)) = φ
  symm : LTheory.IsStrictSymm J N φ
  poincare : LTheory.IsPoincare J N p φ

namespace SymPoincare

@[simp] lemma p_idem_simp.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (self : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} self) (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} self)) (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} self) := @HSFormal.LTheory.SymPoincare.p_idem.{_lu0, _lu1}
@[simp] lemma p_idem_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (self : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N) {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} self) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} self) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} self) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} self) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.SymPoincare.p_idem.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e

variable (P Q : LTheory.SymPoincare J N)

@[simp]
lemma φ_comp_p : (CategoryTheory.CategoryStruct.comp P.φ P.p) = P.φ := by
  rw [← P.φ_kar]; simp

@[simp] lemma φ_comp_p_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N) {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.φ.{_lu0, _lu1} P) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} P) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.φ.{_lu0, _lu1} P) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.SymPoincare.φ_comp_p.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma dualHom_p_comp_φ : (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N P.p) P.φ) = P.φ := by
  conv_lhs => rw [← P.φ_kar]
  rw [← assoc, ← dualHom_comp, P.p_idem, P.φ_kar]

@[simp] lemma dualHom_p_comp_φ_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N) {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J N (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} P)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.φ.{_lu0, _lu1} P) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.φ.{_lu0, _lu1} P) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.SymPoincare.dualHom_p_comp_φ.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma transposeHom_φ : LTheory.transposeHom J N P.φ = P.φ := P.symm

protected abbrev neg : LTheory.SymPoincare J N where
  C := P.C
  p := P.p
  p_idem := P.p_idem
  support := P.support
  φ := -P.φ
  φ_kar := by simp
  symm := P.symm.neg
  poincare := P.poincare.neg

@[simp] lemma neg_C.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N), Eq.{(max _lu1 _lu0) + 1} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} P)) (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) := by intros; rfl
@[simp] lemma neg_p.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} P)) (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} P) := by intros; rfl
@[simp] lemma neg_φ.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.φ.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} P)) (Neg.neg.{_lu0} (HSFormal.LTheory.SymPoincare.φ.{_lu0, _lu1} P)) := by intros; rfl
@[simp]
lemma neg_neg : P.neg.neg = P := by
  cases P; simp only [SymPoincare.neg]; congr 1; exact _root_.neg_neg _

private def ofHomotopySymm [Linear ℚ V] (C : ChainComplex V ℤ) (p : C ⟶ C) (p_idem : (CategoryTheory.CategoryStruct.comp p p) = p)
    (support : LTheory.SupportedIn p 0 N) (φ : Compression.dualComplex J N C ⟶ C) (φ_kar : (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N p) (CategoryTheory.CategoryStruct.comp φ p)) = φ)
    (H : Homotopy φ (LTheory.transposeHom J N φ)) (poincare : LTheory.IsPoincare J N p φ) : LTheory.SymPoincare J N where
  C := C
  p := p
  p_idem := p_idem
  support := support
  φ := LTheory.symmetrize J N φ
  φ_kar := by
    have := transposeHom_comp p φ p
    rw [φ_kar] at this
    simp only [LTheory.symmetrize, Linear.comp_smul, Linear.smul_comp, comp_add, add_comp, φ_kar,
      ← this]
  symm := isStrictSymm_symmetrize φ
  poincare := poincare.of_homotopy (homotopySymmetrize H)

@[simp] lemma ofHomotopySymm_C.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] (C : ChainComplex.{_lu0, _lu1, 0} V ℤ) (p : Quiver.Hom.{_lu0, max _lu1 _lu0} C C) (p_idem : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} p p) p) (support : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} p 0 N) (φ : Quiver.Hom.{_lu0, max _lu0 _lu1} (HSFormal.Compression.dualComplex.{_lu1, _lu0} J N C) C) (φ_kar : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J N p) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} φ p)) φ) (H : Homotopy.{_lu0, _lu1, 0} φ (HSFormal.LTheory.transposeHom.{_lu0, _lu1} J N φ)) (poincare : HSFormal.LTheory.IsPoincare.{_lu0, _lu1} J N p φ), Eq.{(max _lu1 _lu0) + 1} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.ofHomotopySymm.{_lu0, _lu1} C p p_idem support φ φ_kar H poincare)) C := by intros; rfl
@[simp] lemma ofHomotopySymm_p.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] (C : ChainComplex.{_lu0, _lu1, 0} V ℤ) (p : Quiver.Hom.{_lu0, max _lu1 _lu0} C C) (p_idem : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} p p) p) (support : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} p 0 N) (φ : Quiver.Hom.{_lu0, max _lu0 _lu1} (HSFormal.Compression.dualComplex.{_lu1, _lu0} J N C) C) (φ_kar : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J N p) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} φ p)) φ) (H : Homotopy.{_lu0, _lu1, 0} φ (HSFormal.LTheory.transposeHom.{_lu0, _lu1} J N φ)) (poincare : HSFormal.LTheory.IsPoincare.{_lu0, _lu1} J N p φ), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.ofHomotopySymm.{_lu0, _lu1} C p p_idem support φ φ_kar H poincare)) p := by intros; rfl
@[simp] lemma ofHomotopySymm_φ.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] (C : ChainComplex.{_lu0, _lu1, 0} V ℤ) (p : Quiver.Hom.{_lu0, max _lu1 _lu0} C C) (p_idem : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} p p) p) (support : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} p 0 N) (φ : Quiver.Hom.{_lu0, max _lu0 _lu1} (HSFormal.Compression.dualComplex.{_lu1, _lu0} J N C) C) (φ_kar : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J N p) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} φ p)) φ) (H : Homotopy.{_lu0, _lu1, 0} φ (HSFormal.LTheory.transposeHom.{_lu0, _lu1} J N φ)) (poincare : HSFormal.LTheory.IsPoincare.{_lu0, _lu1} J N p φ), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.φ.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.ofHomotopySymm.{_lu0, _lu1} C p p_idem support φ φ_kar H poincare)) (HSFormal.LTheory.symmetrize.{_lu0, _lu1} J N φ) := by intros; rfl
end SymPoincare

end Kar

section Sum

variable {C D : ChainComplex V ℤ} (b : ∀ r, BinaryBicone (C.X r) (D.X r))

protected abbrev sumComplex : ChainComplex V ℤ where
  X r := (b r).pt
  d r r' := (CategoryTheory.CategoryStruct.comp ((b r).fst) (CategoryTheory.CategoryStruct.comp (C.d r r') ((b r').inl))) + (CategoryTheory.CategoryStruct.comp ((b r).snd) (CategoryTheory.CategoryStruct.comp (D.d r r') ((b r').inr)))
  shape r r' h := by simp [C.shape r r' h, D.shape r r' h]
  d_comp_d' r r' r'' _ _ := by simp

@[simp] lemma sumComplex_X.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C D : ChainComplex.{_lu0, _lu1, 0} V ℤ} (b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} C r) (HomologicalComplex.X.{_lu0, _lu1, 0} D r)) (r : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.sumComplex.{_lu0, _lu1} b) r) (CategoryTheory.Limits.BinaryBicone.pt.{_lu0, _lu1} (b r)) := by intros; rfl
@[simp] lemma sumComplex_d.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C D : ChainComplex.{_lu0, _lu1, 0} V ℤ} (b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} C r) (HomologicalComplex.X.{_lu0, _lu1, 0} D r)) (r r' : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.d.{_lu0, _lu1, 0} (HSFormal.LTheory.sumComplex.{_lu0, _lu1} b) r r') (HAdd.hAdd.{_lu0, _lu0, _lu0} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.fst.{_lu0, _lu1} (b r)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.d.{_lu0, _lu1, 0} C r r') (CategoryTheory.Limits.BinaryBicone.inl.{_lu0, _lu1} (b r')))) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.snd.{_lu0, _lu1} (b r)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.d.{_lu0, _lu1, 0} D r r') (CategoryTheory.Limits.BinaryBicone.inr.{_lu0, _lu1} (b r'))))) := by intros; rfl
protected def sumInl : C ⟶ LTheory.sumComplex b where
  f r := (b r).inl

@[simp] lemma sumInl_f.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C D : ChainComplex.{_lu0, _lu1, 0} V ℤ} (b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} C r) (HomologicalComplex.X.{_lu0, _lu1, 0} D r)) (r : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumInl.{_lu0, _lu1} b) r) (CategoryTheory.Limits.BinaryBicone.inl.{_lu0, _lu1} (b r)) := by intros; rfl
protected def sumInr : D ⟶ LTheory.sumComplex b where
  f r := (b r).inr

@[simp] lemma sumInr_f.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C D : ChainComplex.{_lu0, _lu1, 0} V ℤ} (b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} C r) (HomologicalComplex.X.{_lu0, _lu1, 0} D r)) (r : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumInr.{_lu0, _lu1} b) r) (CategoryTheory.Limits.BinaryBicone.inr.{_lu0, _lu1} (b r)) := by intros; rfl
protected def sumFst : LTheory.sumComplex b ⟶ C where
  f r := (b r).fst

@[simp] lemma sumFst_f.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C D : ChainComplex.{_lu0, _lu1, 0} V ℤ} (b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} C r) (HomologicalComplex.X.{_lu0, _lu1, 0} D r)) (r : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumFst.{_lu0, _lu1} b) r) (CategoryTheory.Limits.BinaryBicone.fst.{_lu0, _lu1} (b r)) := by intros; rfl
protected def sumSnd : LTheory.sumComplex b ⟶ D where
  f r := (b r).snd

@[simp] lemma sumSnd_f.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C D : ChainComplex.{_lu0, _lu1, 0} V ℤ} (b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} C r) (HomologicalComplex.X.{_lu0, _lu1, 0} D r)) (r : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumSnd.{_lu0, _lu1} b) r) (CategoryTheory.Limits.BinaryBicone.snd.{_lu0, _lu1} (b r)) := by intros; rfl
@[simp]
lemma sumInl_sumFst : (CategoryTheory.CategoryStruct.comp (LTheory.sumInl b) (LTheory.sumFst b)) = 𝟙 C := by ext; simp

@[simp] lemma sumInl_sumFst_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C D : ChainComplex.{_lu0, _lu1, 0} V ℤ} (b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} C r) (HomologicalComplex.X.{_lu0, _lu1, 0} D r)) {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} C Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.sumInl.{_lu0, _lu1} b) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.sumFst.{_lu0, _lu1} b) h)) h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.sumInl_sumFst.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma sumInl_sumSnd : (CategoryTheory.CategoryStruct.comp (LTheory.sumInl b) (LTheory.sumSnd b)) = 0 := by ext; simp

@[simp] lemma sumInl_sumSnd_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C D : ChainComplex.{_lu0, _lu1, 0} V ℤ} (b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} C r) (HomologicalComplex.X.{_lu0, _lu1, 0} D r)) {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} D Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.sumInl.{_lu0, _lu1} b) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.sumSnd.{_lu0, _lu1} b) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} 0 h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.sumInl_sumSnd.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma sumInr_sumFst : (CategoryTheory.CategoryStruct.comp (LTheory.sumInr b) (LTheory.sumFst b)) = 0 := by ext; simp

@[simp] lemma sumInr_sumFst_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C D : ChainComplex.{_lu0, _lu1, 0} V ℤ} (b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} C r) (HomologicalComplex.X.{_lu0, _lu1, 0} D r)) {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} C Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.sumInr.{_lu0, _lu1} b) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.sumFst.{_lu0, _lu1} b) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} 0 h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.sumInr_sumFst.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma sumInr_sumSnd : (CategoryTheory.CategoryStruct.comp (LTheory.sumInr b) (LTheory.sumSnd b)) = 𝟙 D := by ext; simp

@[simp] lemma sumInr_sumSnd_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C D : ChainComplex.{_lu0, _lu1, 0} V ℤ} (b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} C r) (HomologicalComplex.X.{_lu0, _lu1, 0} D r)) {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} D Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.sumInr.{_lu0, _lu1} b) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.sumSnd.{_lu0, _lu1} b) h)) h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.sumInr_sumSnd.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma dualHom_sumFst_dualHom_sumInl : (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N (LTheory.sumFst b)) (Compression.dualHom J N (LTheory.sumInl b))) = 𝟙 _ := by
  rw [← dualHom_comp, sumInl_sumFst, dualHom_id]

@[simp] lemma dualHom_sumFst_dualHom_sumInl_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V) (N : ℤ) {C D : ChainComplex.{_lu0, _lu1, 0} V ℤ} (b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} C r) (HomologicalComplex.X.{_lu0, _lu1, 0} D r)) {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualComplex.{_lu1, _lu0} J N C) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J N (HSFormal.LTheory.sumFst.{_lu0, _lu1} b)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J N (HSFormal.LTheory.sumInl.{_lu0, _lu1} b)) h)) h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.dualHom_sumFst_dualHom_sumInl.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma dualHom_sumSnd_dualHom_sumInl : (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N (LTheory.sumSnd b)) (Compression.dualHom J N (LTheory.sumInl b))) = 0 := by
  rw [← dualHom_comp, sumInl_sumSnd, dualHom_zero]

@[simp] lemma dualHom_sumSnd_dualHom_sumInl_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V) (N : ℤ) {C D : ChainComplex.{_lu0, _lu1, 0} V ℤ} (b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} C r) (HomologicalComplex.X.{_lu0, _lu1, 0} D r)) {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualComplex.{_lu1, _lu0} J N C) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J N (HSFormal.LTheory.sumSnd.{_lu0, _lu1} b)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J N (HSFormal.LTheory.sumInl.{_lu0, _lu1} b)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} 0 h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.dualHom_sumSnd_dualHom_sumInl.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma dualHom_sumFst_dualHom_sumInr : (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N (LTheory.sumFst b)) (Compression.dualHom J N (LTheory.sumInr b))) = 0 := by
  rw [← dualHom_comp, sumInr_sumFst, dualHom_zero]

@[simp] lemma dualHom_sumFst_dualHom_sumInr_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V) (N : ℤ) {C D : ChainComplex.{_lu0, _lu1, 0} V ℤ} (b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} C r) (HomologicalComplex.X.{_lu0, _lu1, 0} D r)) {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualComplex.{_lu1, _lu0} J N D) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J N (HSFormal.LTheory.sumFst.{_lu0, _lu1} b)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J N (HSFormal.LTheory.sumInr.{_lu0, _lu1} b)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} 0 h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.dualHom_sumFst_dualHom_sumInr.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma dualHom_sumSnd_dualHom_sumInr : (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N (LTheory.sumSnd b)) (Compression.dualHom J N (LTheory.sumInr b))) = 𝟙 _ := by
  rw [← dualHom_comp, sumInr_sumSnd, dualHom_id]

@[simp] lemma dualHom_sumSnd_dualHom_sumInr_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V) (N : ℤ) {C D : ChainComplex.{_lu0, _lu1, 0} V ℤ} (b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} C r) (HomologicalComplex.X.{_lu0, _lu1, 0} D r)) {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualComplex.{_lu1, _lu0} J N D) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J N (HSFormal.LTheory.sumSnd.{_lu0, _lu1} b)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J N (HSFormal.LTheory.sumInr.{_lu0, _lu1} b)) h)) h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.dualHom_sumSnd_dualHom_sumInr.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
end Sum

protected structure UnitaryBicone (X Y : V) extends BinaryBicone X Y where
  isBilimit : toBinaryBicone.IsBilimit
  star_inl : J.star inl = fst
  star_inr : J.star inr = snd

namespace SymPoincare

variable {J N}

protected abbrev sum (P Q : LTheory.SymPoincare J N) (b : ∀ r, BinaryBicone (P.C.X r) (Q.C.X r)) :
    LTheory.SymPoincare J N where
  C := LTheory.sumComplex b
  p := (CategoryTheory.CategoryStruct.comp (LTheory.sumFst b) (CategoryTheory.CategoryStruct.comp P.p (LTheory.sumInl b))) + (CategoryTheory.CategoryStruct.comp (LTheory.sumSnd b) (CategoryTheory.CategoryStruct.comp Q.p (LTheory.sumInr b)))
  p_idem := by simp
  support r hr := by simp [P.support r hr, Q.support r hr]
  φ := (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N (LTheory.sumInl b)) (CategoryTheory.CategoryStruct.comp P.φ (LTheory.sumInl b))) + (CategoryTheory.CategoryStruct.comp (Compression.dualHom J N (LTheory.sumInr b)) (CategoryTheory.CategoryStruct.comp Q.φ (LTheory.sumInr b)))
  φ_kar := by simp
  symm := (P.symm.conj _).add (Q.symm.conj _)
  poincare := by
    obtain ⟨ψ, hψ, ⟨H₁⟩, ⟨H₂⟩⟩ := P.poincare
    obtain ⟨ψ', hψ', ⟨H₁'⟩, ⟨H₂'⟩⟩ := Q.poincare
    refine ⟨(CategoryTheory.CategoryStruct.comp (LTheory.sumFst b) (CategoryTheory.CategoryStruct.comp ψ (Compression.dualHom J N (LTheory.sumFst b)))) + (CategoryTheory.CategoryStruct.comp (LTheory.sumSnd b) (CategoryTheory.CategoryStruct.comp ψ' (Compression.dualHom J N (LTheory.sumSnd b)))),
      by simp [reassoc_of% hψ, reassoc_of% hψ'], ⟨LTheory.homotopyCongr
        (((H₁.compLeft (LTheory.sumFst b)).compRight (LTheory.sumInl b)).add
          ((H₁'.compLeft (LTheory.sumSnd b)).compRight (LTheory.sumInr b))) (by simp) (by simp)⟩,
      ⟨LTheory.homotopyCongr
        (((H₂.compLeft (Compression.dualHom J N (LTheory.sumInl b))).compRight (Compression.dualHom J N (LTheory.sumFst b))).add
          ((H₂'.compLeft (Compression.dualHom J N (LTheory.sumInr b))).compRight (Compression.dualHom J N (LTheory.sumSnd b))))
        (by simp) (by simp)⟩⟩

@[simp] lemma sum_C_X.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (P Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N) (b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} Q) r)) (r : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.sum.{_lu0, _lu1} P Q b)) r) (CategoryTheory.Limits.BinaryBicone.pt.{_lu0, _lu1} (b r)) := by intros; rfl
@[simp] lemma sum_C_d.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (P Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N) (b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} Q) r)) (r r' : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.d.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.sum.{_lu0, _lu1} P Q b)) r r') (HAdd.hAdd.{_lu0, _lu0, _lu0} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.fst.{_lu0, _lu1} (b r)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.d.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) r r') (CategoryTheory.Limits.BinaryBicone.inl.{_lu0, _lu1} (b r')))) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.snd.{_lu0, _lu1} (b r)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.d.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} Q) r r') (CategoryTheory.Limits.BinaryBicone.inr.{_lu0, _lu1} (b r'))))) := by intros; rfl
@[simp] lemma sum_p.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (P Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N) (b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} Q) r)), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.sum.{_lu0, _lu1} P Q b)) (HAdd.hAdd.{_lu0, _lu0, _lu0} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.sumFst.{_lu0, _lu1} b) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} P) (HSFormal.LTheory.sumInl.{_lu0, _lu1} b))) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.sumSnd.{_lu0, _lu1} b) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} Q) (HSFormal.LTheory.sumInr.{_lu0, _lu1} b)))) := by intros; rfl
@[simp] lemma sum_φ.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (P Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N) (b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} Q) r)), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.φ.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.sum.{_lu0, _lu1} P Q b)) (HAdd.hAdd.{_lu0, _lu0, _lu0} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J N (HSFormal.LTheory.sumInl.{_lu0, _lu1} b)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.φ.{_lu0, _lu1} P) (HSFormal.LTheory.sumInl.{_lu0, _lu1} b))) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J N (HSFormal.LTheory.sumInr.{_lu0, _lu1} b)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.φ.{_lu0, _lu1} Q) (HSFormal.LTheory.sumInr.{_lu0, _lu1} b)))) := by intros; rfl
lemma sum_φ_f_of_unitary (P Q : LTheory.SymPoincare J N) (b : ∀ r, LTheory.UnitaryBicone J (P.C.X r) (Q.C.X r))
    (r : ℤ) :
    (SymPoincare.sum P Q fun r ↦ (b r).toBinaryBicone).φ.f r =
      (CategoryTheory.CategoryStruct.comp ((b (N - r)).fst) (CategoryTheory.CategoryStruct.comp (P.φ.f r) ((b r).inl))) + (CategoryTheory.CategoryStruct.comp ((b (N - r)).snd) (CategoryTheory.CategoryStruct.comp (Q.φ.f r) ((b r).inr))) := by
  simp [SymPoincare.sum, (b _).star_inl, (b _).star_inr]

end SymPoincare

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3
end

namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3

theorem not_faithfulVAdd_padicInt_dim_zero {X : Type*}
    [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) X]
    (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] X] [ContinuousVAdd ℤ_[p] X] :
    ¬ FaithfulVAdd ℤ_[p] X := by
  intro hfaith
  have hsub_eucl : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
    (EuclideanSpace.equiv (Fin 0) ℝ).injective.subsingleton
  have hopen_sing : ∀ x : X, IsOpen ({x} : Set X) := by
    intro x
    let e := chartAt (EuclideanSpace ℝ (Fin 0)) x
    have hx : x ∈ e.source := mem_chart_source (EuclideanSpace ℝ (Fin 0)) x
    have heq : e.source = ({x} : Set X) := by
      ext y
      simp only [Set.mem_singleton_iff]
      refine ⟨fun hy ↦ e.injOn hy hx (hsub_eucl.elim (e y) (e x)), ?_⟩
      rintro rfl
      exact hx
    simpa [heq] using e.open_source
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  have hclopen : IsClopen ({x₀} : Set X) := ⟨isClosed_singleton, hopen_sing x₀⟩
  have huniv : ({x₀} : Set X) = Set.univ := hclopen.eq_univ ⟨x₀, Set.mem_singleton x₀⟩
  have hall_eq : ∀ y : X, y = x₀ := fun y ↦
    Set.mem_singleton_iff.mp (huniv.symm ▸ Set.mem_univ y)
  have hvadd : ∀ y : X, (1 : ℤ_[p]) +ᵥ y = (0 : ℤ_[p]) +ᵥ y := fun y ↦
    (hall_eq _).trans (hall_eq _).symm
  exact one_ne_zero (hfaith.eq_of_vadd_eq_vadd hvadd)

theorem padicInt_pow_succ_eq_two_mul (p : ℕ) [Fact p.Prime] (k : ℕ) (z : ℤ_[p]) :
    ∃ w : ℤ_[p], (p : ℤ_[p]) ^ (k + 1) * z = 2 * ((p : ℤ_[p]) ^ k * w) := by
  have hp : p.Prime := Fact.out
  rcases hp.eq_two_or_odd' with rfl | hodd
  · refine ⟨z, ?_⟩
    push_cast
    ring
  · have hnorm_le : ‖(2 : ℤ_[p])‖ ≤ 1 := PadicInt.norm_le_one (2 : ℤ_[p])
    have hnot_lt : ¬ ‖(2 : ℤ_[p])‖ < 1 := by
      intro hlt
      have hdvd_z : (p : ℤ) ∣ (2 : ℤ) :=
        (PadicInt.norm_int_lt_one_iff_dvd 2).mp (by simpa using hlt)
      have hdvd : p ∣ 2 := Int.ofNat_dvd.mp hdvd_z
      have hle2 : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
      rcases hodd with ⟨m, rfl⟩
      have hge2 := hp.two_le
      omega
    have hnorm_eq : ‖(2 : ℤ_[p])‖ = 1 := le_antisymm hnorm_le (not_lt.mp hnot_lt)
    obtain ⟨u, hu⟩ := PadicInt.isUnit_iff.mpr hnorm_eq
    refine ⟨(p : ℤ_[p]) * (↑(u⁻¹) : ℤ_[p]) * z, ?_⟩
    have hmul : (u : ℤ_[p]) * (↑(u⁻¹) : ℤ_[p]) = 1 := Units.mul_inv u
    calc
      (p : ℤ_[p]) ^ (k + 1) * z
          = ((u : ℤ_[p]) * (↑(u⁻¹) : ℤ_[p])) * ((p : ℤ_[p]) ^ (k + 1) * z) := by
            rw [hmul, one_mul]
      _ = 2 * ((p : ℤ_[p]) ^ k * ((p : ℤ_[p]) * (↑(u⁻¹) : ℤ_[p]) * z)) := by
            rw [hu]
            ring

theorem exists_pow_vadd_compact_subset {X : Type*} [TopologicalSpace X]
    (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] X] [ContinuousVAdd ℤ_[p] X]
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ k : ℕ, ∀ (z : ℤ_[p]) (x : X), x ∈ K → ((p : ℤ_[p]) ^ k * z) +ᵥ x ∈ U := by
  let N : Set (ℤ_[p] × X) := (fun q : ℤ_[p] × X ↦ q.1 +ᵥ q.2) ⁻¹' U
  have hN_open : IsOpen N := hU.preimage continuous_vadd
  have hsub : ({0} : Set ℤ_[p]) ×ˢ K ⊆ N := by
    rintro ⟨a, x⟩ hax
    have ha : a = 0 := Set.mem_singleton_iff.mp hax.1
    have hx : x ∈ K := hax.2
    subst ha
    change (0 : ℤ_[p]) +ᵥ x ∈ U
    rw [zero_vadd]
    exact hKU hx
  obtain ⟨V, W, hV_open, _, h0V, hKW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton hK hN_open hsub
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open 0 (h0V (Set.mem_singleton 0))
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have htend : Filter.Tendsto (fun k : ℕ ↦ ((p : ℝ)⁻¹) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  refine ⟨k, fun z x hxK ↦ ?_⟩
  have hnorm_pow : ‖(p : ℤ_[p]) ^ k‖ = ((p : ℝ)⁻¹) ^ k := by
    rw [PadicInt.norm_p_pow, zpow_neg, zpow_natCast, inv_pow]
  have hnorm_prod : ‖(p : ℤ_[p]) ^ k * z‖ < ε := by
    calc
      ‖(p : ℤ_[p]) ^ k * z‖ ≤ ‖(p : ℤ_[p]) ^ k‖ * ‖z‖ := norm_mul_le _ _
      _ ≤ ((p : ℝ)⁻¹) ^ k * 1 := by
            rw [hnorm_pow]
            exact mul_le_mul_of_nonneg_left (PadicInt.norm_le_one z) (by positivity)
      _ = ((p : ℝ)⁻¹) ^ k := mul_one _
      _ < ε := hk
  have hzV : (p : ℤ_[p]) ^ k * z ∈ V := by
    apply hball
    simpa [Metric.mem_ball, dist_zero_right] using hnorm_prod
  exact @hVW ((p : ℤ_[p]) ^ k * z, x) ⟨hzV, hKW hxK⟩

theorem coord_conj_strictMono_or_strictAnti {X : Type*} [TopologicalSpace X]
    {p : ℕ} [Fact p.Prime] [AddAction ℤ_[p] X] [ContinuousVAdd ℤ_[p] X]
    (e : OpenPartialHomeomorph X ℝ) {c δ : ℝ} (hδ : 0 < δ)
    (hIcc : Set.Icc (c - δ) (c + δ) ⊆ e.target) (a : ℤ_[p])
    (hmap : ∀ y ∈ Set.Icc (c - δ) (c + δ), a +ᵥ e.symm y ∈ e.source) :
    StrictMonoOn (fun y ↦ e (a +ᵥ e.symm y)) (Set.Icc (c - δ) (c + δ)) ∨
      StrictAntiOn (fun y ↦ e (a +ᵥ e.symm y)) (Set.Icc (c - δ) (c + δ)) := by
  have hcont_vadd : ContinuousOn (fun y : ℝ ↦ a +ᵥ e.symm y) (Set.Icc (c - δ) (c + δ)) :=
    (continuous_const.vadd continuous_id).comp_continuousOn (e.continuousOn_invFun.mono hIcc)
  have hcont : ContinuousOn (fun y : ℝ ↦ e (a +ᵥ e.symm y)) (Set.Icc (c - δ) (c + δ)) :=
    e.continuousOn.comp hcont_vadd hmap
  have hinj : Set.InjOn (fun y : ℝ ↦ e (a +ᵥ e.symm y)) (Set.Icc (c - δ) (c + δ)) := by
    intro y₁ hy₁ y₂ hy₂ heq
    have hv : a +ᵥ e.symm y₁ = a +ᵥ e.symm y₂ := e.injOn (hmap y₁ hy₁) (hmap y₂ hy₂) heq
    have hsymm : e.symm y₁ = e.symm y₂ := by
      have h := congrArg ((-a) +ᵥ ·) hv
      simpa [neg_vadd_vadd] using h
    exact e.symm.injOn (hIcc hy₁) (hIcc hy₂) hsymm
  exact ContinuousOn.strictMonoOn_of_injOn_Icc' (by linarith) hcont hinj

theorem fixed_on_interval_of_strictMonoOn {X : Type*} [TopologicalSpace X]
    (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] X] [ContinuousVAdd ℤ_[p] X]
    (e : OpenPartialHomeomorph X ℝ) {c δ₁ δ₂ : ℝ}
    (hIcc₁ : Set.Icc (c - δ₁) (c + δ₁) ⊆ e.target) (m : ℕ)
    (hmap₁ : ∀ (z : ℤ_[p]) (y : ℝ), y ∈ Set.Icc (c - δ₁) (c + δ₁) →
      ((p : ℤ_[p]) ^ m * z) +ᵥ e.symm y ∈ e.source)
    (hmono : ∀ z : ℤ_[p],
      StrictMonoOn (fun y ↦ e (((p : ℤ_[p]) ^ m * z) +ᵥ e.symm y)) (Set.Icc (c - δ₁) (c + δ₁)))
    (hmap₂ : ∀ (z : ℤ_[p]) (y : ℝ), y ∈ Set.Icc (c - δ₂) (c + δ₂) →
      ((p : ℤ_[p]) ^ m * z) +ᵥ e.symm y ∈ e.source ∩ e ⁻¹' Set.Ioo (c - δ₁) (c + δ₁)) :
    ∀ (x : X), x ∈ e.source ∩ e ⁻¹' Set.Ioo (c - δ₂) (c + δ₂) →
      ∀ z : ℤ_[p], ((p : ℤ_[p]) ^ m * z) +ᵥ x = x := by
  let ψ : ℤ_[p] → ℝ → ℝ := fun a y ↦ e (a +ᵥ e.symm y)
  intro x hx z
  let y₀ : ℝ := e x
  have hy₀ : y₀ ∈ Set.Icc (c - δ₂) (c + δ₂) := ⟨hx.2.1.le, hx.2.2.le⟩
  have hsymm_y₀ : e.symm y₀ = x := e.left_inv hx.1
  let f : ℤ_[p] → ℝ := fun w ↦ ψ ((p : ℤ_[p]) ^ m * w) y₀
  have hf_cont : Continuous f := by
    have hinner : Continuous (fun w : ℤ_[p] ↦ ((p : ℤ_[p]) ^ m * w) +ᵥ e.symm y₀) :=
      (continuous_const.mul continuous_id).vadd continuous_const
    exact e.continuousOn.comp_continuous hinner (fun w ↦ (hmap₂ w y₀ hy₀).1)
  let S : Set ℝ := Set.range f
  have hS_comp : IsCompact S := isCompact_range hf_cont
  have hS_ne : S.Nonempty := ⟨f 0, 0, rfl⟩
  have hS_sub : S ⊆ Set.Icc (c - δ₁) (c + δ₁) := by
    rintro _ ⟨w, rfl⟩
    have hw := (hmap₂ w y₀ hy₀).2
    exact ⟨hw.1.le, hw.2.le⟩
  let μ : ℝ := sInf S
  have hμ_mem : μ ∈ S := hS_comp.sInf_mem hS_ne
  obtain ⟨z₀, hz₀⟩ := hμ_mem
  have hμ_Icc : μ ∈ Set.Icc (c - δ₁) (c + δ₁) := hS_sub ⟨z₀, hz₀⟩
  have hsymm_μ : e.symm μ = ((p : ℤ_[p]) ^ m * z₀) +ᵥ e.symm y₀ := by
    rw [← hz₀]
    exact e.left_inv (hmap₂ z₀ y₀ hy₀).1
  have hψ_comp : ∀ w : ℤ_[p], ψ ((p : ℤ_[p]) ^ m * w) μ = f (w + z₀) := by
    intro w
    dsimp [ψ, f]
    rw [hsymm_μ, vadd_vadd, ← mul_add]
  have hμ_le_pos : μ ≤ ψ ((p : ℤ_[p]) ^ m * z) μ := by
    rw [hψ_comp z]
    exact csInf_le hS_comp.bddBelow ⟨z + z₀, rfl⟩
  have hneg_mem : ψ ((p : ℤ_[p]) ^ m * (-z)) μ ∈ S := by
    rw [hψ_comp (-z)]
    exact ⟨-z + z₀, rfl⟩
  have hμ_le_neg : μ ≤ ψ ((p : ℤ_[p]) ^ m * (-z)) μ :=
    csInf_le hS_comp.bddBelow hneg_mem
  have hneg_Icc : ψ ((p : ℤ_[p]) ^ m * (-z)) μ ∈ Set.Icc (c - δ₁) (c + δ₁) :=
    hS_sub hneg_mem
  have hpos_le_μ : ψ ((p : ℤ_[p]) ^ m * z) μ ≤ μ := by
    have hstep := (hmono z).monotoneOn hμ_Icc hneg_Icc hμ_le_neg
    have hcancel : ψ ((p : ℤ_[p]) ^ m * z) (ψ ((p : ℤ_[p]) ^ m * (-z)) μ) = μ := by
      have hsrc : ((p : ℤ_[p]) ^ m * (-z)) +ᵥ e.symm μ ∈ e.source := by
        rw [hsymm_μ, vadd_vadd, ← mul_add]
        exact (hmap₂ (-z + z₀) y₀ hy₀).1
      dsimp [ψ]
      rw [e.left_inv hsrc, vadd_vadd]
      have hzero : (p : ℤ_[p]) ^ m * z + (p : ℤ_[p]) ^ m * (-z) = 0 := by ring
      rw [hzero, zero_vadd, e.right_inv (hIcc₁ hμ_Icc)]
    change ψ ((p : ℤ_[p]) ^ m * z) μ ≤ ψ ((p : ℤ_[p]) ^ m * z) (ψ ((p : ℤ_[p]) ^ m * (-z)) μ) at hstep
    rwa [hcancel] at hstep
  have hψ_eq : ψ ((p : ℤ_[p]) ^ m * z) μ = μ := le_antisymm hpos_le_μ hμ_le_pos
  have hvadd_μ : ((p : ℤ_[p]) ^ m * z) +ᵥ e.symm μ = e.symm μ := by
    have hsrc : ((p : ℤ_[p]) ^ m * z) +ᵥ e.symm μ ∈ e.source := hmap₁ z μ hμ_Icc
    have h := congrArg e.symm hψ_eq
    simpa [ψ, e.left_inv hsrc] using h
  rw [hsymm_μ, vadd_vadd, add_comm, ← vadd_vadd] at hvadd_μ
  have hvadd_y₀ : ((p : ℤ_[p]) ^ m * z) +ᵥ e.symm y₀ = e.symm y₀ := by
    have h := congrArg ((-((p : ℤ_[p]) ^ m * z₀)) +ᵥ ·) hvadd_μ
    simpa [neg_vadd_vadd] using h
  rwa [hsymm_y₀] at hvadd_y₀

theorem not_faithfulVAdd_padicInt_dim_one {X : Type*}
    [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) X]
    (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] X] [ContinuousVAdd ℤ_[p] X] :
    ¬ FaithfulVAdd ℤ_[p] X := by
  intro hfaith
  let L : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    ((EuclideanSpace.equiv (Fin 1) ℝ).trans
      (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)).toHomeomorph
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let e₀ : OpenPartialHomeomorph X ℝ :=
    (chartAt (EuclideanSpace ℝ (Fin 1)) x₀).transHomeomorph L
  have hx₀_src : x₀ ∈ e₀.source := mem_chart_source (EuclideanSpace ℝ (Fin 1)) x₀
  let c₀ : ℝ := e₀ x₀
  obtain ⟨r₀, hr₀, hball₀⟩ :=
    Metric.isOpen_iff.mp e₀.open_target c₀ (e₀.map_source hx₀_src)
  have hIoo₀ : Set.Ioo (c₀ - r₀) (c₀ + r₀) ⊆ e₀.target := by
    simpa [Real.ball_eq_Ioo] using hball₀
  let O₀ : Set X := e₀.source ∩ e₀ ⁻¹' Set.Ioo (c₀ - r₀) (c₀ + r₀)
  have hO₀_open : IsOpen O₀ := e₀.isOpen_inter_preimage isOpen_Ioo
  let δ₀ : ℝ := r₀ / 2
  have hδ₀_def : δ₀ = r₀ / 2 := rfl
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hIcc_δ₀ : Set.Icc (c₀ - δ₀) (c₀ + δ₀) ⊆ e₀.target := fun y ⟨h1, h2⟩ ↦
    hIoo₀ ⟨by linarith, by linarith⟩
  let K₀ : Set X := e₀.symm '' Set.Icc (c₀ - δ₀) (c₀ + δ₀)
  have hK₀_comp : IsCompact K₀ :=
    isCompact_Icc.image_of_continuousOn (e₀.continuousOn_invFun.mono hIcc_δ₀)
  have hK₀_sub : K₀ ⊆ O₀ := by
    rintro _ ⟨y, ⟨h1, h2⟩, rfl⟩
    have hy_t : y ∈ e₀.target := hIcc_δ₀ ⟨h1, h2⟩
    exact ⟨e₀.map_target hy_t, by rw [Set.mem_preimage, e₀.right_inv hy_t]; exact ⟨by linarith, by linarith⟩⟩
  obtain ⟨k₁, hk₁⟩ := exists_pow_vadd_compact_subset p hK₀_comp hO₀_open hK₀_sub
  let O₁ : Set X := e₀.source ∩ e₀ ⁻¹' Set.Ioo (c₀ - δ₀) (c₀ + δ₀)
  have hO₁_open : IsOpen O₁ := e₀.isOpen_inter_preimage isOpen_Ioo
  let δ₁ : ℝ := r₀ / 4
  have hδ₁_def : δ₁ = r₀ / 4 := rfl
  have hδ₁_pos : 0 < δ₁ := by positivity
  have hIcc_δ₁ : Set.Icc (c₀ - δ₁) (c₀ + δ₁) ⊆ e₀.target := fun y ⟨h1, h2⟩ ↦
    hIoo₀ ⟨by linarith, by linarith⟩
  let K₁ : Set X := e₀.symm '' Set.Icc (c₀ - δ₁) (c₀ + δ₁)
  have hK₁_comp : IsCompact K₁ :=
    isCompact_Icc.image_of_continuousOn (e₀.continuousOn_invFun.mono hIcc_δ₁)
  have hK₁_sub : K₁ ⊆ O₁ := by
    rintro _ ⟨y, ⟨h1, h2⟩, rfl⟩
    have hy_t : y ∈ e₀.target := hIcc_δ₁ ⟨h1, h2⟩
    exact ⟨e₀.map_target hy_t, by rw [Set.mem_preimage, e₀.right_inv hy_t]; exact ⟨by linarith, by linarith⟩⟩
  obtain ⟨k₂, hk₂⟩ := exists_pow_vadd_compact_subset p hK₁_comp hO₁_open hK₁_sub
  let k : ℕ := max k₁ k₂
  let δ₂ : ℝ := r₀ / 8
  have hδ₂_def : δ₂ = r₀ / 8 := rfl
  have hδ₂_pos : 0 < δ₂ := by positivity
  have hIcc_δ₂ : Set.Icc (c₀ - δ₂) (c₀ + δ₂) ⊆ e₀.target := fun y ⟨h1, h2⟩ ↦
    hIoo₀ ⟨by linarith, by linarith⟩
  let K₂ : Set X := e₀.symm '' Set.Icc (c₀ - δ₂) (c₀ + δ₂)
  have hK₂_comp : IsCompact K₂ :=
    isCompact_Icc.image_of_continuousOn (e₀.continuousOn_invFun.mono hIcc_δ₂)
  let O₁' : Set X := e₀.source ∩ e₀ ⁻¹' Set.Ioo (c₀ - δ₁) (c₀ + δ₁)
  have hO₁'_open : IsOpen O₁' := e₀.isOpen_inter_preimage isOpen_Ioo
  have hK₂_sub : K₂ ⊆ O₁' := by
    rintro _ ⟨y, ⟨h1, h2⟩, rfl⟩
    have hy_t : y ∈ e₀.target := hIcc_δ₂ ⟨h1, h2⟩
    exact ⟨e₀.map_target hy_t, by rw [Set.mem_preimage, e₀.right_inv hy_t]; exact ⟨by linarith, by linarith⟩⟩
  obtain ⟨k₃, hk₃⟩ := exists_pow_vadd_compact_subset p hK₂_comp hO₁'_open hK₂_sub
  let m : ℕ := max (k + 1) k₃
  have hk₁_from_k : ∀ (w : ℤ_[p]) (y : ℝ), y ∈ Set.Icc (c₀ - δ₀) (c₀ + δ₀) →
      ((p : ℤ_[p]) ^ k * w) +ᵥ e₀.symm y ∈ O₀ := by
    intro w y hy
    have hpow : (p : ℤ_[p]) ^ k * w = (p : ℤ_[p]) ^ k₁ * ((p : ℤ_[p]) ^ (k - k₁) * w) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_max_left k₁ k₂)]
    rw [hpow]
    exact hk₁ _ _ ⟨y, hy, rfl⟩
  have hk₂_from_k : ∀ (w : ℤ_[p]) (y : ℝ), y ∈ Set.Icc (c₀ - δ₁) (c₀ + δ₁) →
      ((p : ℤ_[p]) ^ k * w) +ᵥ e₀.symm y ∈ O₁ := by
    intro w y hy
    have hpow : (p : ℤ_[p]) ^ k * w = (p : ℤ_[p]) ^ k₂ * ((p : ℤ_[p]) ^ (k - k₂) * w) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_max_right k₁ k₂)]
    rw [hpow]
    exact hk₂ _ _ ⟨y, hy, rfl⟩
  have hmono_m : ∀ z : ℤ_[p],
      StrictMonoOn (fun y ↦ e₀ (((p : ℤ_[p]) ^ m * z) +ᵥ e₀.symm y))
        (Set.Icc (c₀ - δ₁) (c₀ + δ₁)) := by
    intro z
    have hpow_m : (p : ℤ_[p]) ^ m * z =
        (p : ℤ_[p]) ^ (k + 1) * ((p : ℤ_[p]) ^ (m - (k + 1)) * z) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_max_left (k + 1) k₃)]
    obtain ⟨w, hw⟩ := padicInt_pow_succ_eq_two_mul p k ((p : ℤ_[p]) ^ (m - (k + 1)) * z)
    let a : ℤ_[p] := (p : ℤ_[p]) ^ k * w
    have hmz_eq : (p : ℤ_[p]) ^ m * z = a + a := by
      rw [hpow_m, hw, two_mul]
    have hdich := coord_conj_strictMono_or_strictAnti e₀ hδ₀_pos hIcc_δ₀ a
      (fun y hy ↦ (hk₁_from_k w y hy).1)
    have ha_Icc : ∀ y ∈ Set.Icc (c₀ - δ₁) (c₀ + δ₁),
        e₀ (a +ᵥ e₀.symm y) ∈ Set.Icc (c₀ - δ₀) (c₀ + δ₀) := fun y hy ↦
      ⟨(hk₂_from_k w y hy).2.1.le, (hk₂_from_k w y hy).2.2.le⟩
    have hcomp : ∀ y ∈ Set.Icc (c₀ - δ₁) (c₀ + δ₁),
        e₀ (((p : ℤ_[p]) ^ m * z) +ᵥ e₀.symm y) = e₀ (a +ᵥ e₀.symm (e₀ (a +ᵥ e₀.symm y))) := by
      intro y hy
      rw [hmz_eq, ← vadd_vadd, e₀.left_inv (hk₂_from_k w y hy).1]
    intro y₁ hy₁ y₂ hy₂ hy₁₂
    dsimp only
    rw [hcomp y₁ hy₁, hcomp y₂ hy₂]
    have hy₁_sub : y₁ ∈ Set.Icc (c₀ - δ₀) (c₀ + δ₀) := ⟨by linarith [hy₁.1], by linarith [hy₁.2]⟩
    have hy₂_sub : y₂ ∈ Set.Icc (c₀ - δ₀) (c₀ + δ₀) := ⟨by linarith [hy₂.1], by linarith [hy₂.2]⟩
    rcases hdich with hmon | hant
    · exact hmon (ha_Icc y₁ hy₁) (ha_Icc y₂ hy₂) (hmon hy₁_sub hy₂_sub hy₁₂)
    · exact hant (ha_Icc y₂ hy₂) (ha_Icc y₁ hy₁) (hant hy₁_sub hy₂_sub hy₁₂)
  have hmap₁_m : ∀ (z : ℤ_[p]) (y : ℝ), y ∈ Set.Icc (c₀ - δ₁) (c₀ + δ₁) →
      ((p : ℤ_[p]) ^ m * z) +ᵥ e₀.symm y ∈ e₀.source := by
    intro z y hy
    have hpow : (p : ℤ_[p]) ^ m * z =
        (p : ℤ_[p]) ^ k * ((p : ℤ_[p]) ^ (m - k) * z) := by
      rw [← mul_assoc, ← pow_add,
          Nat.add_sub_of_le ((Nat.le_succ k).trans (le_max_left (k + 1) k₃))]
    rw [hpow]
    exact (hk₂_from_k _ y hy).1
  have hmap₂_m : ∀ (z : ℤ_[p]) (y : ℝ), y ∈ Set.Icc (c₀ - δ₂) (c₀ + δ₂) →
      ((p : ℤ_[p]) ^ m * z) +ᵥ e₀.symm y ∈ e₀.source ∩ e₀ ⁻¹' Set.Ioo (c₀ - δ₁) (c₀ + δ₁) := by
    intro z y hy
    have hpow : (p : ℤ_[p]) ^ m * z =
        (p : ℤ_[p]) ^ k₃ * ((p : ℤ_[p]) ^ (m - k₃) * z) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_max_right (k + 1) k₃)]
    rw [hpow]
    exact hk₃ _ _ ⟨y, hy, rfl⟩
  have hfix_nhds₀ := fixed_on_interval_of_strictMonoOn p e₀ hIcc_δ₁ m
    hmap₁_m hmono_m hmap₂_m
  let F : Set X := {x : X | ∀ z : ℤ_[p], ((p : ℤ_[p]) ^ m * z) +ᵥ x = x}
  have hF_closed : IsClosed F := by
    have heq : F = ⋂ z : ℤ_[p], {x : X | ((p : ℤ_[p]) ^ m * z) +ᵥ x = x} := by
      ext x; simp [F]
    rw [heq]
    exact isClosed_iInter (fun z ↦ isClosed_eq (continuous_const.vadd continuous_id) continuous_id)
  let U : Set X := interior F
  have hO₂_open : IsOpen (e₀.source ∩ e₀ ⁻¹' Set.Ioo (c₀ - δ₂) (c₀ + δ₂)) :=
    e₀.isOpen_inter_preimage isOpen_Ioo
  have hx₀_O₂ : x₀ ∈ e₀.source ∩ e₀ ⁻¹' Set.Ioo (c₀ - δ₂) (c₀ + δ₂) :=
    ⟨hx₀_src, by rw [Set.mem_preimage]; exact ⟨by linarith, by linarith⟩⟩
  have hx₀_U : x₀ ∈ U :=
    mem_interior.mpr ⟨_, hfix_nhds₀, hO₂_open, hx₀_O₂⟩
  have hU_closed : IsClosed U := by
    rw [← closure_subset_iff_isClosed]
    intro x₁ hx₁_cl
    by_cases hx₁_U : x₁ ∈ U
    · exact hx₁_U
    · exfalso
      have hx₁_F : x₁ ∈ F :=
        (closure_minimal interior_subset hF_closed) hx₁_cl
      let e₁ : OpenPartialHomeomorph X ℝ :=
        (chartAt (EuclideanSpace ℝ (Fin 1)) x₁).transHomeomorph L
      have hx₁_src : x₁ ∈ e₁.source := mem_chart_source (EuclideanSpace ℝ (Fin 1)) x₁
      let c₁ : ℝ := e₁ x₁
      obtain ⟨r₁, hr₁, hball₁⟩ :=
        Metric.isOpen_iff.mp e₁.open_target c₁ (e₁.map_source hx₁_src)
      have hIoo₁ : Set.Ioo (c₁ - r₁) (c₁ + r₁) ⊆ e₁.target := by
        simpa [Real.ball_eq_Ioo] using hball₁
      let B₁ : Set X := e₁.source ∩ e₁ ⁻¹' Set.Ioo (c₁ - r₁) (c₁ + r₁)
      have hB₁_open : IsOpen B₁ := e₁.isOpen_inter_preimage isOpen_Ioo
      have hx₁_B₁ : x₁ ∈ B₁ := ⟨hx₁_src, by rw [Set.mem_preimage]; exact ⟨by linarith, by linarith⟩⟩
      let N₁ : Set (ℤ_[p] × X) :=
        (fun q : ℤ_[p] × X ↦ ((p : ℤ_[p]) ^ m * q.1) +ᵥ q.2) ⁻¹' B₁
      have hN₁_open : IsOpen N₁ :=
        hB₁_open.preimage ((continuous_const.mul continuous_fst).vadd continuous_snd)
      have hsub₁ : (Set.univ : Set ℤ_[p]) ×ˢ ({x₁} : Set X) ⊆ N₁ := by
        rintro ⟨z, y⟩ hzy
        have hy : y = x₁ := Set.mem_singleton_iff.mp hzy.2
        subst y
        change ((p : ℤ_[p]) ^ m * z) +ᵥ x₁ ∈ B₁
        rw [hx₁_F z]
        exact hx₁_B₁
      obtain ⟨V₁, W₁, _, hW₁_open, huniv_V₁, hx₁_W₁, hVW₁⟩ :=
        generalized_tube_lemma isCompact_univ isCompact_singleton hN₁_open hsub₁
      have hc₁_pre : c₁ ∈ e₁.target ∩ e₁.symm ⁻¹' (W₁ ∩ B₁) := by
        refine ⟨e₁.map_source hx₁_src, ?_⟩
        change e₁.symm (e₁ x₁) ∈ W₁ ∩ B₁
        rw [e₁.left_inv hx₁_src]
        exact ⟨hx₁_W₁ (Set.mem_singleton x₁), hx₁_B₁⟩
      have hopen_pre : IsOpen (e₁.target ∩ e₁.symm ⁻¹' (W₁ ∩ B₁)) :=
        e₁.symm.isOpen_inter_preimage (hW₁_open.inter hB₁_open)
      obtain ⟨η₁, hη₁, hball_η₁⟩ := Metric.isOpen_iff.mp hopen_pre c₁ hc₁_pre
      let τ₁ : ℝ := min (r₁ / 2) (η₁ / 2)
      have hτ₁_pos : 0 < τ₁ := lt_min (by positivity) (by positivity)
      have hτ₁_lt_r₁ : τ₁ < r₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hτ₁_lt_η₁ : τ₁ < η₁ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hIcc_τ₁ : Set.Icc (c₁ - τ₁) (c₁ + τ₁) ⊆ e₁.target := fun y ⟨h1, h2⟩ ↦
        hIoo₁ ⟨by linarith, by linarith⟩
      have hmap_τ₁ : ∀ (z : ℤ_[p]) (y : ℝ), y ∈ Set.Icc (c₁ - τ₁) (c₁ + τ₁) →
          ((p : ℤ_[p]) ^ m * z) +ᵥ e₁.symm y ∈ B₁ := by
        intro z y ⟨h1, h2⟩
        have hy_ball : y ∈ Metric.ball c₁ η₁ := by
          rw [Real.ball_eq_Ioo]
          exact ⟨by linarith, by linarith⟩
        have hy_W₁ : e₁.symm y ∈ W₁ := (hball_η₁ hy_ball).2.1
        exact @hVW₁ (z, e₁.symm y) ⟨huniv_V₁ (Set.mem_univ z), hy_W₁⟩
      let B_τ₁ : Set X := e₁.source ∩ e₁ ⁻¹' Set.Ioo (c₁ - τ₁) (c₁ + τ₁)
      have hB_τ₁_open : IsOpen B_τ₁ := e₁.isOpen_inter_preimage isOpen_Ioo
      have hx₁_B_τ₁ : x₁ ∈ B_τ₁ :=
        ⟨hx₁_src, by rw [Set.mem_preimage]; exact ⟨by linarith, by linarith⟩⟩
      obtain ⟨x₂, hx₂_B, hx₂_U⟩ := mem_closure_iff.mp hx₁_cl B_τ₁ hB_τ₁_open hx₁_B_τ₁
      have hx₂_ne : x₂ ≠ x₁ := fun h ↦ hx₁_U (h ▸ hx₂_U)
      have hx₂_F : x₂ ∈ F := interior_subset hx₂_U
      let y₂ : ℝ := e₁ x₂
      have hy₂_Icc : y₂ ∈ Set.Icc (c₁ - τ₁) (c₁ + τ₁) := ⟨hx₂_B.2.1.le, hx₂_B.2.2.le⟩
      have hc₁_Icc : c₁ ∈ Set.Icc (c₁ - τ₁) (c₁ + τ₁) := ⟨by linarith, by linarith⟩
      have hy₂_ne : y₂ ≠ c₁ := fun h ↦ hx₂_ne (e₁.injOn hx₂_B.1 hx₁_src h)
      have hmono_x₁ : ∀ z : ℤ_[p],
          StrictMonoOn (fun y ↦ e₁ (((p : ℤ_[p]) ^ m * z) +ᵥ e₁.symm y))
            (Set.Icc (c₁ - τ₁) (c₁ + τ₁)) := by
        intro z
        rcases coord_conj_strictMono_or_strictAnti e₁ hτ₁_pos hIcc_τ₁ ((p : ℤ_[p]) ^ m * z)
            (fun y hy ↦ (hmap_τ₁ z y hy).1) with hmon | hant
        · exact hmon
        · exfalso
          have hfix_c₁ : e₁ (((p : ℤ_[p]) ^ m * z) +ᵥ e₁.symm c₁) = c₁ := by
            change e₁ (((p : ℤ_[p]) ^ m * z) +ᵥ e₁.symm (e₁ x₁)) = c₁
            rw [e₁.left_inv hx₁_src, hx₁_F z]
          have hfix_y₂ : e₁ (((p : ℤ_[p]) ^ m * z) +ᵥ e₁.symm y₂) = y₂ := by
            change e₁ (((p : ℤ_[p]) ^ m * z) +ᵥ e₁.symm (e₁ x₂)) = e₁ x₂
            rw [e₁.left_inv hx₂_B.1, hx₂_F z]
          rcases lt_or_gt_of_ne hy₂_ne with hlt | hgt
          · have h := hant hy₂_Icc hc₁_Icc hlt
            dsimp only at h
            rw [hfix_y₂, hfix_c₁] at h
            linarith
          · have h := hant hc₁_Icc hy₂_Icc hgt
            dsimp only at h
            rw [hfix_c₁, hfix_y₂] at h
            linarith
      let N₂ : Set (ℤ_[p] × X) :=
        (fun q : ℤ_[p] × X ↦ ((p : ℤ_[p]) ^ m * q.1) +ᵥ q.2) ⁻¹' B_τ₁
      have hN₂_open : IsOpen N₂ :=
        hB_τ₁_open.preimage ((continuous_const.mul continuous_fst).vadd continuous_snd)
      have hsub₂ : (Set.univ : Set ℤ_[p]) ×ˢ ({x₁} : Set X) ⊆ N₂ := by
        rintro ⟨z, y⟩ hzy
        have hy : y = x₁ := Set.mem_singleton_iff.mp hzy.2
        subst y
        change ((p : ℤ_[p]) ^ m * z) +ᵥ x₁ ∈ B_τ₁
        rw [hx₁_F z]
        exact hx₁_B_τ₁
      obtain ⟨V₂, W₂, _, hW₂_open, huniv_V₂, hx₁_W₂, hVW₂⟩ :=
        generalized_tube_lemma isCompact_univ isCompact_singleton hN₂_open hsub₂
      have hc₁_pre₂ : c₁ ∈ e₁.target ∩ e₁.symm ⁻¹' (W₂ ∩ B_τ₁) := by
        refine ⟨e₁.map_source hx₁_src, ?_⟩
        change e₁.symm (e₁ x₁) ∈ W₂ ∩ B_τ₁
        rw [e₁.left_inv hx₁_src]
        exact ⟨hx₁_W₂ (Set.mem_singleton x₁), hx₁_B_τ₁⟩
      have hopen_pre₂ : IsOpen (e₁.target ∩ e₁.symm ⁻¹' (W₂ ∩ B_τ₁)) :=
        e₁.symm.isOpen_inter_preimage (hW₂_open.inter hB_τ₁_open)
      obtain ⟨η₂, hη₂, hball_η₂⟩ := Metric.isOpen_iff.mp hopen_pre₂ c₁ hc₁_pre₂
      let τ₂ : ℝ := min (τ₁ / 2) (η₂ / 2)
      have hτ₂_pos : 0 < τ₂ := lt_min (by positivity) (by positivity)
      have hτ₂_lt_η₂ : τ₂ < η₂ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hmap_τ₂ : ∀ (z : ℤ_[p]) (y : ℝ), y ∈ Set.Icc (c₁ - τ₂) (c₁ + τ₂) →
          ((p : ℤ_[p]) ^ m * z) +ᵥ e₁.symm y ∈ B_τ₁ := by
        intro z y ⟨h1, h2⟩
        have hy_ball : y ∈ Metric.ball c₁ η₂ := by
          rw [Real.ball_eq_Ioo]
          exact ⟨by linarith, by linarith⟩
        have hy_W₂ : e₁.symm y ∈ W₂ := (hball_η₂ hy_ball).2.1
        exact @hVW₂ (z, e₁.symm y) ⟨huniv_V₂ (Set.mem_univ z), hy_W₂⟩
      have hfix_nhds₁ := fixed_on_interval_of_strictMonoOn p e₁ hIcc_τ₁ m
        (fun z y hy ↦ (hmap_τ₁ z y hy).1) hmono_x₁ hmap_τ₂
      have hB_τ₂_open : IsOpen (e₁.source ∩ e₁ ⁻¹' Set.Ioo (c₁ - τ₂) (c₁ + τ₂)) :=
        e₁.isOpen_inter_preimage isOpen_Ioo
      have hx₁_B_τ₂ : x₁ ∈ e₁.source ∩ e₁ ⁻¹' Set.Ioo (c₁ - τ₂) (c₁ + τ₂) :=
        ⟨hx₁_src, by rw [Set.mem_preimage]; exact ⟨by linarith, by linarith⟩⟩
      exact hx₁_U (mem_interior.mpr ⟨_, hfix_nhds₁, hB_τ₂_open, hx₁_B_τ₂⟩)
  have hclopen : IsClopen U := ⟨hU_closed, isOpen_interior⟩
  have hU_univ : U = Set.univ := hclopen.eq_univ ⟨x₀, hx₀_U⟩
  have hpm_fix : ∀ x : X, ((p : ℤ_[p]) ^ m) +ᵥ x = (0 : ℤ_[p]) +ᵥ x := by
    intro x
    have hxU : x ∈ U := by rw [hU_univ]; trivial
    have hxF : x ∈ F := interior_subset hxU
    have h1 := hxF 1
    rw [mul_one] at h1
    rw [h1, zero_vadd]
  have hpm_zero : (p : ℤ_[p]) ^ m = 0 := hfaith.eq_of_vadd_eq_vadd hpm_fix
  have hp_ne : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact pow_ne_zero m hp_ne hpm_zero

theorem secondCountable_iUnion_open {X : Type*} [TopologicalSpace X] {ι : Type*} [Countable ι]
    {V : ι → Set X} (hV_open : ∀ i, IsOpen (V i))
    (hV_sc : ∀ i, SecondCountableTopology (V i)) :
    SecondCountableTopology (⋃ i, V i : Set X) := by
  let W : Set X := ⋃ i, V i
  let C_fam : ∀ i : ι, Set (Set W) := fun i ↦
    (fun s : Set (V i) ↦ (Subtype.val : W → X) ⁻¹' ((Subtype.val : V i → X) '' s)) ''
      (@TopologicalSpace.countableBasis (V i) _ (hV_sc i))
  let C : Set (Set W) := ⋃ i : ι, C_fam i
  have hC_count : C.Countable :=
    Set.countable_iUnion (fun i ↦
      (@TopologicalSpace.countable_countableBasis (V i) _ (hV_sc i)).image _)
  have hC_basis : TopologicalSpace.IsTopologicalBasis C := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro u hu
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
      obtain ⟨s, hs, rfl⟩ := hi
      have hs_open : IsOpen s :=
        @TopologicalSpace.isOpen_of_mem_countableBasis (V i) _ (hV_sc i) s hs
      have himg_open : IsOpen ((Subtype.val : V i → X) '' s) :=
        (hV_open i).isOpenMap_subtype_val s hs_open
      exact himg_open.preimage continuous_subtype_val
    · intro w O hwO hO_open
      obtain ⟨O_X, hOX_open, rfl⟩ := isOpen_induced_iff.mp hO_open
      obtain ⟨i, hwi⟩ := Set.mem_iUnion.mp w.2
      let w_i : V i := ⟨w.1, hwi⟩
      let O_i : Set (V i) := (Subtype.val : V i → X) ⁻¹' O_X
      have hOi_open : IsOpen O_i := hOX_open.preimage continuous_subtype_val
      have hwi_Oi : w_i ∈ O_i := hwO
      have hbasis_i := @TopologicalSpace.isBasis_countableBasis (V i) _ (hV_sc i)
      obtain ⟨s, hs_B, hwi_s, hs_sub⟩ :=
        hbasis_i.mem_nhds_iff.mp (hOi_open.mem_nhds hwi_Oi)
      refine ⟨(Subtype.val : W → X) ⁻¹' ((Subtype.val : V i → X) '' s),
        Set.mem_iUnion.mpr ⟨i, s, hs_B, rfl⟩, ⟨w_i, hwi_s, rfl⟩, ?_⟩
      rintro z ⟨z_i, hzi_s, hzi_eq⟩
      change z.1 ∈ O_X
      rw [← hzi_eq]
      exact hs_sub hzi_s
  exact @TopologicalSpace.IsTopologicalBasis.secondCountableTopology W _ C hC_basis hC_count

theorem secondCountable_union_open {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA_open : IsOpen A) (hB_open : IsOpen B)
    (hA_sc : SecondCountableTopology A) (hB_sc : SecondCountableTopology B) :
    SecondCountableTopology (A ∪ B : Set X) := by
  have heq : A ∪ B = ⋃ b : Bool, (if b then A else B) := by
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, Bool.exists_bool]
    exact or_comm
  rw [heq]
  refine secondCountable_iUnion_open (fun b ↦ ?_) (fun b ↦ ?_)
  · cases b <;> assumption
  · cases b <;> assumption

theorem exists_open_connected_secondCountable_nhds {X : Type*} [TopologicalSpace X] (n : ℕ)
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] (x : X) :
    ∃ B : Set X, IsOpen B ∧ IsConnected B ∧ SecondCountableTopology B ∧ x ∈ B := by
  let e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hx : x ∈ e.source := mem_chart_source (EuclideanSpace ℝ (Fin n)) x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hx)
  let b : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball (e x) r
  let B : Set X := e.source ∩ e ⁻¹' b
  have hB_open : IsOpen B := e.isOpen_inter_preimage Metric.isOpen_ball
  have hxB : x ∈ B := ⟨hx, Metric.mem_ball_self hr⟩
  have hB_eq_img : B = e.symm '' b := by
    ext z
    constructor
    · rintro ⟨hz_src, hz_b⟩
      exact ⟨e z, hz_b, e.left_inv hz_src⟩
    · rintro ⟨y, hy_b, rfl⟩
      have hy_t : y ∈ e.target := hball hy_b
      exact ⟨e.map_target hy_t, by rw [Set.mem_preimage, e.right_inv hy_t]; exact hy_b⟩
  have hb_conn : IsConnected b :=
    (convex_ball (e x) r).isConnected ⟨e x, Metric.mem_ball_self hr⟩
  have hB_conn : IsConnected B := by
    rw [hB_eq_img]
    exact hb_conn.image e.symm (e.continuousOn_invFun.mono hball)
  let hhomeo : B ≃ₜ b :=
    { toFun := fun z ↦ ⟨e z.1, z.2.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, e.map_target (hball y.2), by
        rw [Set.mem_preimage, e.right_inv (hball y.2)]
        exact y.2⟩
      left_inv := fun z ↦ Subtype.ext (e.left_inv z.2.1)
      right_inv := fun y ↦ Subtype.ext (e.right_inv (hball y.2))
      continuous_toFun :=
        (e.continuousOn.comp_continuous continuous_subtype_val (fun z ↦ z.2.1)).subtype_mk _
      continuous_invFun :=
        (e.continuousOn_invFun.comp_continuous continuous_subtype_val
          (fun y ↦ hball y.2)).subtype_mk _ }
  have hB_sc : SecondCountableTopology B := by
    convert TopologicalSpace.secondCountableTopology_induced B b hhomeo
    exact hhomeo.isInducing.eq_induced
  exact ⟨B, hB_open, hB_conn, hB_sc, hxB⟩

theorem exists_open_connected_secondCountable_pair {X : Type*} [TopologicalSpace X]
    [ConnectedSpace X] (n : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] (x₀ y : X) :
    ∃ V : Set X, IsOpen V ∧ IsConnected V ∧ SecondCountableTopology V ∧ x₀ ∈ V ∧ y ∈ V := by
  let S : Set X :=
    {z : X | ∃ V : Set X, IsOpen V ∧ IsConnected V ∧ SecondCountableTopology V ∧ x₀ ∈ V ∧ z ∈ V}
  have hx₀S : x₀ ∈ S := by
    obtain ⟨B, hBo, hBc, hBsc, hx₀B⟩ := exists_open_connected_secondCountable_nhds n x₀
    exact ⟨B, hBo, hBc, hBsc, hx₀B, hx₀B⟩
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro z ⟨V, hVo, hVc, hVsc, hx₀V, hzV⟩
    obtain ⟨B, hBo, hBc, hBsc, hzB⟩ := exists_open_connected_secondCountable_nhds n z
    refine ⟨B, ?_, hBo, hzB⟩
    intro w hwB
    have hunion_eq : V ∪ B = ⋃ b : Bool, (if b then V else B) := by
      ext u; simp only [Set.mem_union, Set.mem_iUnion, Bool.exists_bool]; exact or_comm
    have hunion_pre : IsPreconnected (V ∪ B) := by
      rw [hunion_eq]
      refine isPreconnected_iUnion ⟨z, Set.mem_iInter.mpr (fun b ↦ ?_)⟩ (fun b ↦ ?_)
      · cases b <;> assumption
      · cases b
        · exact hBc.isPreconnected
        · exact hVc.isPreconnected
    exact ⟨V ∪ B, hVo.union hBo, ⟨⟨x₀, Or.inl hx₀V⟩, hunion_pre⟩,
      secondCountable_union_open hVo hBo hVsc hBsc, Or.inl hx₀V, Or.inr hwB⟩
  have hSc_open : IsOpen Sᶜ := by
    rw [isOpen_iff_forall_mem_open]
    intro z hzSc
    obtain ⟨B, hBo, hBc, hBsc, hzB⟩ := exists_open_connected_secondCountable_nhds n z
    refine ⟨B, ?_, hBo, hzB⟩
    intro w hwB hwS
    obtain ⟨V, hVo, hVc, hVsc, hx₀V, hwV⟩ := hwS
    have hunion_eq : V ∪ B = ⋃ b : Bool, (if b then V else B) := by
      ext u; simp only [Set.mem_union, Set.mem_iUnion, Bool.exists_bool]; exact or_comm
    have hunion_pre : IsPreconnected (V ∪ B) := by
      rw [hunion_eq]
      refine isPreconnected_iUnion ⟨w, Set.mem_iInter.mpr (fun b ↦ ?_)⟩ (fun b ↦ ?_)
      · cases b <;> assumption
      · cases b
        · exact hBc.isPreconnected
        · exact hVc.isPreconnected
    exact hzSc ⟨V ∪ B, hVo.union hBo, ⟨⟨x₀, Or.inl hx₀V⟩, hunion_pre⟩,
      secondCountable_union_open hVo hBo hVsc hBsc, Or.inl hx₀V, Or.inr hzB⟩
  have hS_clopen : IsClopen S := ⟨isOpen_compl_iff.mp hSc_open, hS_open⟩
  have hS_univ : S = Set.univ := hS_clopen.eq_univ ⟨x₀, hx₀S⟩
  have hyS : y ∈ S := by rw [hS_univ]; trivial
  exact hyS

theorem small_of_t2_secondCountable {W : Type*} [TopologicalSpace W] [T2Space W]
    [SecondCountableTopology W] : Small.{0} W := by
  let B : Set (Set W) := TopologicalSpace.countableBasis W
  obtain ⟨idx, hidx_inj⟩ :=
    Set.countable_iff_exists_injOn.mp (TopologicalSpace.countable_countableBasis W)
  let φ : W → Set ℕ := fun w ↦ {m : ℕ | ∃ u ∈ B, idx u = m ∧ w ∈ u}
  have hφ_inj : Function.Injective φ := by
    intro w₁ w₂ heq
    by_contra hw_ne
    obtain ⟨U₁, U₂, hU₁_open, hU₂_open, hw₁_U₁, hw₂_U₂, hdisj⟩ := t2_separation hw_ne
    obtain ⟨u, hu_B, hw₁_u, hu_sub⟩ :=
      (TopologicalSpace.isBasis_countableBasis W).mem_nhds_iff.mp (hU₁_open.mem_nhds hw₁_U₁)
    have hmem₁ : idx u ∈ φ w₁ := ⟨u, hu_B, rfl, hw₁_u⟩
    rw [heq] at hmem₁
    obtain ⟨u', hu'_B, hidx_eq, hw₂_u'⟩ := hmem₁
    have hu_eq : u' = u := hidx_inj hu'_B hu_B hidx_eq
    rw [hu_eq] at hw₂_u'
    exact Set.disjoint_left.mp hdisj (hu_sub hw₂_u') hw₂_U₂
  exact @small_of_injective W (Set ℕ) inferInstance φ hφ_inj

theorem not_faithfulVAdd_of_secondCountable_type0 (n : ℕ)
    (h_sc0 : ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
      [SecondCountableTopology Y] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
      (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] Y] [ContinuousVAdd ℤ_[p] Y],
      ¬ FaithfulVAdd ℤ_[p] Y)
    {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] X] [ContinuousVAdd ℤ_[p] X] :
    ¬ FaithfulVAdd ℤ_[p] X := by
  intro hfaith
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  have hp_ne : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hex_witness : ∀ k : ℕ, ∃ y : X, ((p : ℤ_[p]) ^ k) +ᵥ y ≠ y := by
    intro k
    by_contra hall
    push Not at hall
    have hvadd : ∀ y : X, ((p : ℤ_[p]) ^ k) +ᵥ y = (0 : ℤ_[p]) +ᵥ y := fun y ↦ by
      rw [hall y, zero_vadd]
    exact pow_ne_zero k hp_ne (hfaith.eq_of_vadd_eq_vadd hvadd)
  choose y hy using hex_witness
  choose V₀ hV₀_open hV₀_conn hV₀_sc hx₀_V₀ hy_V₀ using
    fun k : ℕ ↦ exists_open_connected_secondCountable_pair n x₀ (y k)
  let A₀ : Set X := ⋃ k : ℕ, V₀ k
  have hA₀_open : IsOpen A₀ := isOpen_iUnion hV₀_open
  have hx₀_A₀ : x₀ ∈ A₀ := Set.mem_iUnion.mpr ⟨0, hx₀_V₀ 0⟩
  have hA₀_conn : IsConnected A₀ :=
    ⟨⟨x₀, hx₀_A₀⟩,
      isPreconnected_iUnion ⟨x₀, Set.mem_iInter.mpr hx₀_V₀⟩ (fun k ↦ (hV₀_conn k).isPreconnected)⟩
  have hA₀_sc : SecondCountableTopology A₀ := secondCountable_iUnion_open hV₀_open hV₀_sc
  choose C hC_open hC_conn hC_sc hx₀_C hmx₀_C using
    fun m : ℤ ↦ exists_open_connected_secondCountable_pair n x₀ ((m : ℤ_[p]) +ᵥ x₀)
  let vaddHomeo : ℤ_[p] → X ≃ₜ X := fun a ↦
    { toFun := fun x ↦ a +ᵥ x
      invFun := fun x ↦ (-a) +ᵥ x
      left_inv := fun x ↦ neg_vadd_vadd a x
      right_inv := fun x ↦ vadd_neg_vadd a x
      continuous_toFun := continuous_const.vadd continuous_id
      continuous_invFun := continuous_const.vadd continuous_id }
  let step : Set X → Set X := fun S ↦
    S ∪ ⋃ m : ℤ, (((m : ℤ_[p]) +ᵥ ·) '' S ∪ C m)
  have hstep : ∀ {S : Set X},
      IsOpen S → IsConnected S → SecondCountableTopology S → x₀ ∈ S →
      IsOpen (step S) ∧ IsConnected (step S) ∧ SecondCountableTopology (step S) ∧ x₀ ∈ step S := by
    intro S hSo hSc hSsc hx₀S
    let T : ℤ → Set X := fun m ↦ ((m : ℤ_[p]) +ᵥ ·) '' S
    have hTo : ∀ m : ℤ, IsOpen (T m) := fun m ↦ (vaddHomeo (m : ℤ_[p])).isOpenMap S hSo
    have hTc : ∀ m : ℤ, IsConnected (T m) := fun m ↦
      hSc.image _ (continuous_const.vadd continuous_id).continuousOn
    have hTsc : ∀ m : ℤ, SecondCountableTopology (T m) := fun m ↦ by
      let hsub : S ≃ₜ T m := (vaddHomeo (m : ℤ_[p])).image S
      convert TopologicalSpace.secondCountableTopology_induced (T m) S hsub.symm
      exact hsub.symm.isInducing.eq_induced
    let U_m : ℤ → Set X := fun m ↦ T m ∪ C m
    have hUmo : ∀ m : ℤ, IsOpen (U_m m) := fun m ↦ (hTo m).union (hC_open m)
    have hUmsc : ∀ m : ℤ, SecondCountableTopology (U_m m) := fun m ↦
      secondCountable_union_open (hTo m) (hC_open m) (hTsc m) (hC_sc m)
    have hUmc : ∀ m : ℤ, IsConnected (U_m m) := fun m ↦ by
      have heq : U_m m = ⋃ b : Bool, (if b then T m else C m) := by
        ext u; simp only [U_m, Set.mem_union, Set.mem_iUnion, Bool.exists_bool]; exact or_comm
      have hmx₀_Tm : (m : ℤ_[p]) +ᵥ x₀ ∈ T m := ⟨x₀, hx₀S, rfl⟩
      refine ⟨⟨x₀, Or.inr (hx₀_C m)⟩, ?_⟩
      rw [heq]
      refine isPreconnected_iUnion
        ⟨(m : ℤ_[p]) +ᵥ x₀, Set.mem_iInter.mpr (fun b ↦ ?_)⟩ (fun b ↦ ?_)
      · cases b
        · exact hmx₀_C m
        · exact hmx₀_Tm
      · cases b
        · exact (hC_conn m).isPreconnected
        · exact (hTc m).isPreconnected
    have hstep_open : IsOpen (step S) := hSo.union (isOpen_iUnion hUmo)
    have hstep_sc : SecondCountableTopology (step S) :=
      secondCountable_union_open hSo (isOpen_iUnion hUmo) hSsc
        (secondCountable_iUnion_open hUmo hUmsc)
    have hU_union_conn : IsConnected (⋃ m : ℤ, U_m m) :=
      ⟨⟨x₀, Set.mem_iUnion.mpr ⟨0, Or.inr (hx₀_C 0)⟩⟩,
        isPreconnected_iUnion
          ⟨x₀, Set.mem_iInter.mpr (fun m ↦ Or.inr (hx₀_C m))⟩
          (fun m ↦ (hUmc m).isPreconnected)⟩
    have hstep_eq : step S = ⋃ b : Bool, (if b then S else ⋃ m : ℤ, U_m m) := by
      ext u; simp [step, U_m, T, Bool.exists_bool, or_comm]
    have hstep_conn : IsConnected (step S) := by
      refine ⟨⟨x₀, Or.inl hx₀S⟩, ?_⟩
      rw [hstep_eq]
      refine isPreconnected_iUnion ⟨x₀, Set.mem_iInter.mpr (fun b ↦ ?_)⟩ (fun b ↦ ?_)
      · cases b
        · exact Set.mem_iUnion.mpr ⟨0, Or.inr (hx₀_C 0)⟩
        · exact hx₀S
      · cases b
        · exact hU_union_conn.isPreconnected
        · exact hSc.isPreconnected
    exact ⟨hstep_open, hstep_conn, hstep_sc, Or.inl hx₀S⟩
  have hiter : ∀ d : ℕ, IsOpen (step^[d] A₀) ∧ IsConnected (step^[d] A₀) ∧
      SecondCountableTopology (step^[d] A₀) ∧ x₀ ∈ step^[d] A₀ := by
    intro d
    induction d with
    | zero => exact ⟨hA₀_open, hA₀_conn, hA₀_sc, hx₀_A₀⟩
    | succ d ih =>
      rw [Function.iterate_succ_apply']
      exact hstep ih.1 ih.2.1 ih.2.2.1 ih.2.2.2
  let W_set : Set X := ⋃ d : ℕ, step^[d] A₀
  have hW_open : IsOpen W_set := isOpen_iUnion (fun d ↦ (hiter d).1)
  have hW_conn : IsConnected W_set :=
    ⟨⟨x₀, Set.mem_iUnion.mpr ⟨0, hx₀_A₀⟩⟩,
      isPreconnected_iUnion ⟨x₀, Set.mem_iInter.mpr (fun d ↦ (hiter d).2.2.2)⟩
        (fun d ↦ (hiter d).2.1.isPreconnected)⟩
  have hW_sc : SecondCountableTopology W_set :=
    secondCountable_iUnion_open (fun d ↦ (hiter d).1) (fun d ↦ (hiter d).2.2.1)
  have hW_int : ∀ (m : ℤ) (w : X), w ∈ W_set → (m : ℤ_[p]) +ᵥ w ∈ W_set := by
    intro m w hw
    obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hw
    refine Set.mem_iUnion.mpr ⟨d + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    exact Or.inr (Set.mem_iUnion.mpr ⟨m, Or.inl ⟨w, hd, rfl⟩⟩)
  have hW_inv : ∀ (z : ℤ_[p]) (w : X), w ∈ W_set → z +ᵥ w ∈ W_set := by
    intro z w hw
    let x : X := z +ᵥ w
    have hneg : (-z) +ᵥ x ∈ W_set := by
      simpa [x, neg_vadd_vadd] using hw
    let P : Set ℤ_[p] := (fun a : ℤ_[p] ↦ a +ᵥ x) ⁻¹' W_set
    have hP_open : IsOpen P := hW_open.preimage (continuous_id.vadd continuous_const)
    have hneg_cl : (-z : ℤ_[p]) ∈ closure (Set.range (Int.cast : ℤ → ℤ_[p])) :=
      PadicInt.denseRange_intCast (-z)
    obtain ⟨_, hP_mem, m, rfl⟩ := mem_closure_iff.mp hneg_cl P hP_open hneg
    have hmx : (m : ℤ_[p]) +ᵥ x ∈ W_set := hP_mem
    have hback := hW_int (-m) ((m : ℤ_[p]) +ᵥ x) hmx
    have hsum : ((-m : ℤ) : ℤ_[p]) + (m : ℤ_[p]) = 0 := by push_cast; ring
    rwa [vadd_vadd, hsum, zero_vadd] at hback
  let W_opens : TopologicalSpace.Opens X := ⟨W_set, hW_open⟩
  have : ConnectedSpace W_opens := isConnected_iff_connectedSpace.mp hW_conn
  have : SecondCountableTopology W_opens := hW_sc
  let : AddAction ℤ_[p] W_opens :=
    { vadd := fun z w ↦ ⟨z +ᵥ w.1, hW_inv z w.1 w.2⟩
      zero_vadd := fun w ↦ Subtype.ext (zero_vadd ℤ_[p] w.1)
      add_vadd := fun z₁ z₂ w ↦ Subtype.ext (add_vadd z₁ z₂ w.1) }
  have : ContinuousVAdd ℤ_[p] W_opens :=
    ⟨((continuous_fst.vadd (continuous_subtype_val.comp continuous_snd)).subtype_mk _)⟩
  have hW_faith : FaithfulVAdd ℤ_[p] W_opens := by
    refine ⟨fun {z₁ z₂} h ↦ ?_⟩
    let z : ℤ_[p] := z₁ - z₂
    have hz_fix : ∀ w : X, w ∈ W_set → z +ᵥ w = w := by
      intro w hw
      have hw' : (-z₂) +ᵥ w ∈ W_set := hW_inv (-z₂) w hw
      have heq := congrArg Subtype.val (h ⟨(-z₂) +ᵥ w, hw'⟩)
      change z₁ +ᵥ ((-z₂) +ᵥ w) = z₂ +ᵥ ((-z₂) +ᵥ w) at heq
      rw [vadd_vadd, vadd_neg_vadd] at heq
      simpa [z, sub_eq_add_neg] using heq
    by_contra hne
    have hz_ne : z ≠ 0 := sub_ne_zero.mpr hne
    have hspec := PadicInt.unitCoeff_spec hz_ne
    let k : ℕ := z.valuation
    let u : ℤ_[p]ˣ := PadicInt.unitCoeff hz_ne
    have hyk_W : y k ∈ W_set :=
      Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨k, hy_V₀ k⟩⟩
    let S_fix : Set ℤ_[p] := {a : ℤ_[p] | (a * z) +ᵥ y k = y k}
    have hS_closed : IsClosed S_fix :=
      isClosed_eq ((continuous_id.mul continuous_const).vadd continuous_const) continuous_const
    have hnat_mem : Set.range (Nat.cast : ℕ → ℤ_[p]) ⊆ S_fix := by
      rintro _ ⟨m, rfl⟩
      induction m with
      | zero =>
        change ((0 : ℕ) : ℤ_[p]) * z +ᵥ y k = y k
        simp
      | succ m ih =>
        change ((m + 1 : ℕ) : ℤ_[p]) * z +ᵥ y k = y k
        have hexp : ((m + 1 : ℕ) : ℤ_[p]) * z = z + (m : ℤ_[p]) * z := by
          push_cast; ring
        rw [hexp, add_vadd]
        have hm_eq : ((m : ℤ_[p]) * z) +ᵥ y k = y k := ih
        rw [hm_eq]
        exact hz_fix (y k) hyk_W
    have huinv_mem : (↑(u⁻¹) : ℤ_[p]) ∈ S_fix :=
      (closure_minimal hnat_mem hS_closed) (PadicInt.denseRange_natCast (↑(u⁻¹) : ℤ_[p]))
    have hpk_eq : (↑(u⁻¹) : ℤ_[p]) * z = (p : ℤ_[p]) ^ k := by
      calc
        (↑(u⁻¹) : ℤ_[p]) * z = (↑(u⁻¹) : ℤ_[p]) * ((u : ℤ_[p]) * (p : ℤ_[p]) ^ k) := by
          rw [← hspec]
        _ = ((↑(u⁻¹) : ℤ_[p]) * (u : ℤ_[p])) * (p : ℤ_[p]) ^ k := by ring
        _ = (p : ℤ_[p]) ^ k := by rw [Units.inv_mul u, one_mul]
    have hfix_yk : ((p : ℤ_[p]) ^ k) +ᵥ y k = y k := by
      change ((↑(u⁻¹) : ℤ_[p]) * z) +ᵥ y k = y k at huinv_mem
      rwa [hpk_eq] at huinv_mem
    exact hy k hfix_yk
  have : Small.{0} W_opens := small_of_t2_secondCountable
  let e : W_opens ≃ Shrink.{0} W_opens := equivShrink.{0} W_opens
  let Y : Type := Shrink.{0} W_opens
  let tY : TopologicalSpace Y := TopologicalSpace.induced e.symm inferInstance
  let he : W_opens ≃ₜ Y :=
    { toEquiv := e
      continuous_toFun := by
        rw [continuous_induced_rng]
        change Continuous (e.symm ∘ e)
        simpa [Function.comp_def] using continuous_id'
      continuous_invFun := continuous_induced_dom }
  have : T2Space Y := he.t2Space
  have : ConnectedSpace Y := he.surjective.connectedSpace he.continuous
  have : SecondCountableTopology Y :=
    TopologicalSpace.secondCountableTopology_induced Y W_opens e.symm
  let : ChartedSpace (EuclideanSpace ℝ (Fin n)) Y := he.chartedSpace
  let : AddAction ℤ_[p] Y :=
    { vadd := fun z y ↦ e (z +ᵥ e.symm y)
      zero_vadd := fun y ↦ by simp
      add_vadd := fun z₁ z₂ y ↦ by simp [add_vadd] }
  have : ContinuousVAdd ℤ_[p] Y :=
    ⟨he.continuous.comp (continuous_fst.vadd (he.symm.continuous.comp continuous_snd))⟩
  have hY_faith : FaithfulVAdd ℤ_[p] Y := by
    refine ⟨fun {z₁ z₂} h ↦ hW_faith.eq_of_vadd_eq_vadd (fun w ↦ ?_)⟩
    have hw := h (e w)
    change e (z₁ +ᵥ e.symm (e w)) = e (z₂ +ᵥ e.symm (e w)) at hw
    rw [e.symm_apply_apply] at hw
    exact e.injective hw
  exact h_sc0 p hY_faith


def H1 : Prop := OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3.HSFormal.NewmanPrimeOrder

def H2 : Prop := OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3.HSFormal.NewmanPrimeOrder → OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3.HSFormal.PadicExclusion

theorem main : H1 → H2 → OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1.H3 := by
  intro h1 h2 X _ _ _ _ p _ _ _
  exact not_faithfulVAdd_of_secondCountable_type0 3 (fun p' _ _ _ ↦ h2 h1 p' 3 _) p

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R3
