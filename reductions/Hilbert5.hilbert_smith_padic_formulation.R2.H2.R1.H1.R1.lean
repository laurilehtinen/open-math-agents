import OMAReductions.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.CategoryTheory.Idempotents.Biproducts
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Module

-- Formalization of the Hilbert-Smith conjecture for p-adic actions on topological manifolds
-- Based on adbrw/HS_proof (commit b75523f0036bc857f31620ee18af970151036311, Apache-2.0 / MIT)


section -- HSFormal.LTheory.Model.CZ
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HSFormal.Compression

noncomputable section

namespace CZ

variable (A : LTheory.InvCat)

protected structure Obj where
  
  obj : ℤ → A

lemma Obj.ext : ∀ {A : HSFormal.LTheory.InvCat} {x y : HSFormal.LTheory.CZ.Obj A}, x.obj = y.obj → x = y := by
  intros; rename_i _x _y _h; cases _x; cases _y; simp_all
lemma Obj.ext_iff : ∀ {A : HSFormal.LTheory.InvCat} {x y : HSFormal.LTheory.CZ.Obj A}, x = y ↔ x.obj = y.obj :=
  ⟨fun h => h ▸ rfl, HSFormal.LTheory.CZ.Obj.ext⟩
variable {A}

protected abbrev Mat (X Y : CZ.Obj A) : Type := ∀ w v : ℤ, X.obj v ⟶ Y.obj w

protected def PropLE {X Y : CZ.Obj A} (f : CZ.Mat X Y) (b : ℕ) : Prop :=
  ∀ w v, (b : ℤ) < |w - v| → f w v = 0

protected def window (v : ℤ) (b : ℕ) : Finset ℤ := Finset.Icc (v - b) (v + b)

lemma lt_abs_of_notMem_window {v w : ℤ} {b : ℕ} (h : w ∉ CZ.window v b) : (b : ℤ) < |w - v| := by
  simp only [CZ.window, Finset.mem_Icc, not_and_or, not_le] at h
  rw [lt_abs]; omega

lemma lt_abs_of_notMem_window' {v w : ℤ} {b : ℕ} (h : w ∉ CZ.window v b) : (b : ℤ) < |v - w| := by
  rw [abs_sub_comm]; exact lt_abs_of_notMem_window h

variable {X Y Z T : CZ.Obj A}

namespace PropLE

variable {f g : CZ.Mat X Y} {b c : ℕ}

lemma mono (hf : CZ.PropLE f b) (h : b ≤ c) : CZ.PropLE f c := fun w v hwv ↦
  hf w v (lt_of_le_of_lt (by exact_mod_cast h) hwv)

lemma zero (b : ℕ) : CZ.PropLE (0 : CZ.Mat X Y) b := fun _ _ _ ↦ rfl

lemma add (hf : CZ.PropLE f b) (hg : CZ.PropLE g c) : CZ.PropLE (f + g) (max b c) := fun w v h ↦ by
  change f w v + g w v = 0
  rw [(hf.mono (le_max_left b c)) w v h, (hg.mono (le_max_right b c)) w v h, add_zero]

lemma smul (r : ℚ) (hf : CZ.PropLE f b) : CZ.PropLE (r • f) b := fun w v h ↦ by
  change r • f w v = 0
  rw [hf w v h, smul_zero]

lemma eq_zero_col (hf : CZ.PropLE f b) {w v : ℤ} (h : w ∉ CZ.window v b) : f w v = 0 :=
  hf w v (lt_abs_of_notMem_window h)

lemma eq_zero_row (hf : CZ.PropLE f b) {w v : ℤ} (h : v ∉ CZ.window w b) : f w v = 0 :=
  hf w v (lt_abs_of_notMem_window' h)

end PropLE

private def boundedSubmodule (X Y : CZ.Obj A) : Submodule ℚ (CZ.Mat X Y) where
  carrier := {f | ∃ b, CZ.PropLE f b}
  zero_mem' := ⟨0, CZ.PropLE.zero 0⟩
  add_mem' := fun ⟨_, hf⟩ ⟨_, hg⟩ ↦ ⟨_, hf.add hg⟩
  smul_mem' r _ := fun ⟨_, hf⟩ ↦ ⟨_, hf.smul r⟩

lemma mem_boundedSubmodule {f : CZ.Mat X Y} : f ∈ boundedSubmodule X Y ↔ ∃ b, CZ.PropLE f b :=
  Iff.rfl

protected def matComp (f : CZ.Mat X Y) (g : CZ.Mat Y Z) : CZ.Mat X Z :=
  fun u v ↦ ∑ᶠ w, f w v ≫ g u w

lemma matComp_eq_sum {f : CZ.Mat X Y} {g : CZ.Mat Y Z} {u v : ℤ} (s : Finset ℤ)
    (h : ∀ w ∉ s, f w v ≫ g u w = 0) : CZ.matComp f g u v = ∑ w ∈ s, f w v ≫ g u w :=
  finsum_eq_sum_of_support_subset _ fun w hw ↦ by
    by_contra hs
    exact (Function.mem_support.mp hw) (h w hs)

lemma matComp_eq_sum_left {f : CZ.Mat X Y} {b : ℕ} (hf : CZ.PropLE f b) (g : CZ.Mat Y Z) (u v : ℤ) :
    CZ.matComp f g u v = ∑ w ∈ CZ.window v b, f w v ≫ g u w :=
  matComp_eq_sum _ fun _ hw ↦ by rw [hf.eq_zero_col hw, zero_comp]

lemma matComp_eq_sum_right (f : CZ.Mat X Y) {g : CZ.Mat Y Z} {b : ℕ} (hg : CZ.PropLE g b) (u v : ℤ) :
    CZ.matComp f g u v = ∑ w ∈ CZ.window u b, f w v ≫ g u w :=
  matComp_eq_sum _ fun _ hw ↦ by rw [hg.eq_zero_row hw, comp_zero]

lemma finite_support_comp (f : boundedSubmodule X Y) (g : CZ.Mat Y Z) (u v : ℤ) :
    (Function.support fun w ↦ f.1 w v ≫ g u w).Finite := by
  obtain ⟨b, hb⟩ := f.2
  refine (CZ.window v b).finite_toSet.subset fun w hw ↦ ?_
  by_contra h
  exact (Function.mem_support.mp hw) (by rw [hb.eq_zero_col h, zero_comp])

lemma PropLE.matComp {f : CZ.Mat X Y} {g : CZ.Mat Y Z} {b c : ℕ} (hf : CZ.PropLE f b) (hg : CZ.PropLE g c) :
    CZ.PropLE (CZ.matComp f g) (b + c) := fun u v h ↦ by
  rw [matComp_eq_sum_left hf]
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  refine (hg u w ?_).symm ▸ comp_zero
  simp only [CZ.window, Finset.mem_Icc] at hw
  push_cast at h
  rw [lt_abs] at h ⊢
  omega

lemma matComp_mem (f : boundedSubmodule X Y) (g : boundedSubmodule Y Z) :
    CZ.matComp f.1 g.1 ∈ boundedSubmodule X Z := by
  obtain ⟨b, hb⟩ := f.2
  obtain ⟨c, hc⟩ := g.2
  exact ⟨_, hb.matComp hc⟩

lemma matComp_assoc {f : CZ.Mat X Y} {h : CZ.Mat Z T} {b c : ℕ} (hf : CZ.PropLE f b) (g : CZ.Mat Y Z)
    (hh : CZ.PropLE h c) : CZ.matComp (CZ.matComp f g) h = CZ.matComp f (CZ.matComp g h) := by
  funext u v
  rw [matComp_eq_sum_right _ hh, matComp_eq_sum_left hf]
  simp_rw [matComp_eq_sum_left hf, matComp_eq_sum_right _ hh, Preadditive.sum_comp, Preadditive.comp_sum,
    Category.assoc]
  exact Finset.sum_comm

lemma matComp_add_left (f f' : CZ.Mat X Y) {g : CZ.Mat Y Z} {b : ℕ} (hg : CZ.PropLE g b) :
    CZ.matComp (f + f') g = CZ.matComp f g + CZ.matComp f' g := by
  funext u v
  simp only [matComp_eq_sum_right _ hg, Pi.add_apply, add_comp, Finset.sum_add_distrib]

lemma matComp_add_right {f : CZ.Mat X Y} {b : ℕ} (hf : CZ.PropLE f b) (g g' : CZ.Mat Y Z) :
    CZ.matComp f (g + g') = CZ.matComp f g + CZ.matComp f g' := by
  funext u v
  simp only [matComp_eq_sum_left hf, Pi.add_apply, comp_add, Finset.sum_add_distrib]

lemma matComp_smul_left (r : ℚ) (f : CZ.Mat X Y) {g : CZ.Mat Y Z} {b : ℕ} (hg : CZ.PropLE g b) :
    CZ.matComp (r • f) g = r • CZ.matComp f g := by
  funext u v
  simp only [matComp_eq_sum_right _ hg, Pi.smul_apply, Linear.smul_comp, Finset.smul_sum]

lemma matComp_smul_right {f : CZ.Mat X Y} {b : ℕ} (hf : CZ.PropLE f b) (r : ℚ) (g : CZ.Mat Y Z) :
    CZ.matComp f (r • g) = r • CZ.matComp f g := by
  funext u v
  simp only [matComp_eq_sum_left hf, Pi.smul_apply, Linear.comp_smul, Finset.smul_sum]

protected def diagMat (d : ∀ v, X.obj v ⟶ Y.obj v) : CZ.Mat X Y :=
  fun w v ↦ if h : v = w then d v ≫ eqToHom (congrArg Y.obj h) else 0

lemma diagMat_self (d : ∀ v, X.obj v ⟶ Y.obj v) (v : ℤ) : CZ.diagMat d v v = d v := by
  rw [CZ.diagMat, dif_pos rfl, eqToHom_refl, comp_id]

lemma diagMat_ne (d : ∀ v, X.obj v ⟶ Y.obj v) {w v : ℤ} (h : v ≠ w) : CZ.diagMat d w v = 0 :=
  dif_neg h

lemma propLE_diagMat (d : ∀ v, X.obj v ⟶ Y.obj v) : CZ.PropLE (CZ.diagMat d) 0 := fun w v h ↦
  diagMat_ne d fun hvw ↦ by subst hvw; simp at h

lemma diagMat_matComp (d : ∀ v, X.obj v ⟶ Y.obj v) (g : CZ.Mat Y Z) :
    CZ.matComp (CZ.diagMat d) g = fun u v ↦ d v ≫ g u v := by
  funext u v
  rw [matComp_eq_sum {v} fun w hw ↦ by
    rw [diagMat_ne d (Ne.symm (Finset.notMem_singleton.mp hw)), zero_comp],
    Finset.sum_singleton, diagMat_self]

lemma matComp_diagMat (f : CZ.Mat X Y) (e : ∀ v, Y.obj v ⟶ Z.obj v) :
    CZ.matComp f (CZ.diagMat e) = fun u v ↦ f u v ≫ e u := by
  funext u v
  rw [matComp_eq_sum {u} fun w hw ↦ by
    rw [diagMat_ne e (Finset.notMem_singleton.mp hw), comp_zero],
    Finset.sum_singleton, diagMat_self]

protected def matId (X : CZ.Obj A) : CZ.Mat X X := CZ.diagMat fun v ↦ 𝟙 (X.obj v)

lemma matId_matComp (f : CZ.Mat X Y) : CZ.matComp (CZ.matId X) f = f := by
  rw [CZ.matId, diagMat_matComp]; exact funext fun u ↦ funext fun v ↦ id_comp (f u v)

lemma matComp_matId (f : CZ.Mat X Y) : CZ.matComp f (CZ.matId Y) = f := by
  rw [CZ.matId, matComp_diagMat]; exact funext fun u ↦ funext fun v ↦ comp_id (f u v)

protected instance category : SmallCategory (CZ.Obj A) where
  Hom X Y := boundedSubmodule X Y
  id X := ⟨CZ.matId X, ⟨0, propLE_diagMat _⟩⟩
  comp f g := ⟨CZ.matComp f.1 g.1, matComp_mem f g⟩
  id_comp f := Subtype.ext (matId_matComp f.1)
  comp_id f := Subtype.ext (matComp_matId f.1)
  assoc f g h := Subtype.ext <| by
    obtain ⟨b, hb⟩ := f.2
    obtain ⟨c, hc⟩ := h.2
    exact matComp_assoc hb g.1 hc

lemma comp_mat (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).1 = CZ.matComp f.1 g.1 := rfl

lemma id_mat (X : CZ.Obj A) : (𝟙 X : X ⟶ X).1 = CZ.matId X := rfl

lemma comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (u v : ℤ) :
    (f ≫ g).1 u v = ∑ᶠ w, f.1 w v ≫ g.1 u w := rfl

lemma hom_ext {f g : X ⟶ Y} (h : ∀ w v, f.1 w v = g.1 w v) : f = g :=
  Subtype.ext (funext fun w ↦ funext fun v ↦ h w v)

protected def homMk (f : CZ.Mat X Y) (b : ℕ) (hf : CZ.PropLE f b) : X ⟶ Y := ⟨f, b, hf⟩

@[simp] lemma homMk_apply (f : CZ.Mat X Y) (b : ℕ) (hf : CZ.PropLE f b) (w v : ℤ) :
    (CZ.homMk f b hf).1 w v = f w v := rfl

lemma exists_propLE (f : X ⟶ Y) : ∃ b, CZ.PropLE f.1 b := f.2

lemma comp_apply_left (f : X ⟶ Y) {b : ℕ} (hf : CZ.PropLE f.1 b) (g : Y ⟶ Z) (u v : ℤ) :
    (f ≫ g).1 u v = ∑ w ∈ CZ.window v b, f.1 w v ≫ g.1 u w :=
  matComp_eq_sum_left hf g.1 u v

lemma comp_apply_right (f : X ⟶ Y) (g : Y ⟶ Z) {b : ℕ} (hg : CZ.PropLE g.1 b) (u v : ℤ) :
    (f ≫ g).1 u v = ∑ w ∈ CZ.window u b, f.1 w v ≫ g.1 u w :=
  matComp_eq_sum_right f.1 hg u v

protected instance preadditive : Preadditive (CZ.Obj A) where
  homGroup X Y := inferInstanceAs (AddCommGroup (boundedSubmodule X Y))
  add_comp _ _ _ f f' g := Subtype.ext <| by
    obtain ⟨b, hb⟩ := g.2
    exact matComp_add_left f.1 f'.1 hb
  comp_add _ _ _ f g g' := Subtype.ext <| by
    obtain ⟨b, hb⟩ := f.2
    exact matComp_add_right hb g.1 g'.1

protected instance linear : Linear ℚ (CZ.Obj A) where
  homModule X Y := inferInstanceAs (Module ℚ (boundedSubmodule X Y))
  smul_comp _ _ _ r f g := Subtype.ext <| by
    obtain ⟨b, hb⟩ := g.2
    exact matComp_smul_left r f.1 hb
  comp_smul _ _ _ f r g := Subtype.ext <| by
    obtain ⟨b, hb⟩ := f.2
    exact matComp_smul_right hb r g.1

private def entry (X Y : CZ.Obj A) (w v : ℤ) : (X ⟶ Y) →+ (X.obj v ⟶ Y.obj w) where
  toFun f := f.1 w v
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma entry_apply (f : X ⟶ Y) (w v : ℤ) : entry X Y w v f = f.1 w v := rfl

@[simp] lemma zero_apply (w v : ℤ) : (0 : X ⟶ Y).1 w v = 0 := rfl

@[simp] lemma add_apply (f g : X ⟶ Y) (w v : ℤ) : (f + g).1 w v = f.1 w v + g.1 w v := rfl

@[simp] lemma neg_apply (f : X ⟶ Y) (w v : ℤ) : (-f).1 w v = -f.1 w v := rfl

@[simp] lemma sub_apply (f g : X ⟶ Y) (w v : ℤ) : (f - g).1 w v = f.1 w v - g.1 w v := rfl

@[simp] lemma smul_apply (r : ℚ) (f : X ⟶ Y) (w v : ℤ) : (r • f).1 w v = r • f.1 w v := rfl

@[simp] lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) (w v : ℤ) :
    (∑ i ∈ s, f i).1 w v = ∑ i ∈ s, (f i).1 w v :=
  map_sum (entry X Y w v) f s

protected def diag (d : ∀ v, X.obj v ⟶ Y.obj v) : X ⟶ Y := ⟨CZ.diagMat d, 0, propLE_diagMat d⟩

lemma diag_mat (d : ∀ v, X.obj v ⟶ Y.obj v) : (CZ.diag d).1 = CZ.diagMat d := rfl

@[simp] lemma diag_apply_self (d : ∀ v, X.obj v ⟶ Y.obj v) (v : ℤ) : (CZ.diag d).1 v v = d v :=
  diagMat_self d v

lemma diag_apply_ne (d : ∀ v, X.obj v ⟶ Y.obj v) {w v : ℤ} (h : v ≠ w) : (CZ.diag d).1 w v = 0 :=
  diagMat_ne d h

@[simp] lemma diag_comp_apply (d : ∀ v, X.obj v ⟶ Y.obj v) (g : Y ⟶ Z) (u v : ℤ) :
    (CZ.diag d ≫ g).1 u v = d v ≫ g.1 u v :=
  congrFun (congrFun (diagMat_matComp d g.1) u) v

@[simp] lemma comp_diag_apply (f : X ⟶ Y) (e : ∀ v, Y.obj v ⟶ Z.obj v) (u v : ℤ) :
    (f ≫ CZ.diag e).1 u v = f.1 u v ≫ e u :=
  congrFun (congrFun (matComp_diagMat f.1 e) u) v

lemma diag_ext {d d' : ∀ v, X.obj v ⟶ Y.obj v} (h : ∀ v, d v = d' v) : CZ.diag d = CZ.diag d' :=
  congrArg CZ.diag (funext h)

lemma diag_id (X : CZ.Obj A) : CZ.diag (fun v ↦ 𝟙 (X.obj v)) = 𝟙 X := rfl

lemma diag_comp_diag (d : ∀ v, X.obj v ⟶ Y.obj v) (e : ∀ v, Y.obj v ⟶ Z.obj v) :
    CZ.diag d ≫ CZ.diag e = CZ.diag fun v ↦ d v ≫ e v := by
  apply hom_ext; intro w v
  rw [diag_comp_apply]
  by_cases h : v = w
  · subst h; rw [diag_apply_self, diag_apply_self]
  · rw [diag_apply_ne _ h, diag_apply_ne _ h, comp_zero]

lemma diag_entrywise {d : ∀ v, X.obj v ⟶ Y.obj v} {f : X ⟶ Y}
    (h : ∀ v, d v = f.1 v v) (h' : ∀ w v, v ≠ w → f.1 w v = 0) : CZ.diag d = f := by
  apply hom_ext; intro w v
  by_cases hvw : v = w
  · subst hvw; rw [diag_apply_self, h]
  · rw [diag_apply_ne _ hvw, h' w v hvw]

lemma diag_zero : CZ.diag (fun v ↦ (0 : X.obj v ⟶ Y.obj v)) = 0 :=
  diag_entrywise (fun _ ↦ rfl) fun _ _ _ ↦ rfl

lemma diag_add (d e : ∀ v, X.obj v ⟶ Y.obj v) : CZ.diag (fun v ↦ d v + e v) = CZ.diag d + CZ.diag e :=
  diag_entrywise (fun v ↦ by simp) fun w v h ↦ by simp [diag_apply_ne _ h]

lemma diag_neg (d : ∀ v, X.obj v ⟶ Y.obj v) : CZ.diag (fun v ↦ -d v) = -CZ.diag d :=
  diag_entrywise (fun v ↦ by simp) fun w v h ↦ by simp [diag_apply_ne _ h]

lemma diag_smul (r : ℚ) (d : ∀ v, X.obj v ⟶ Y.obj v) : CZ.diag (fun v ↦ r • d v) = r • CZ.diag d :=
  diag_entrywise (fun v ↦ by simp) fun w v h ↦ by simp [diag_apply_ne _ h]

lemma diag_sum {ι : Type*} (s : Finset ι) (d : ι → ∀ v, X.obj v ⟶ Y.obj v) :
    CZ.diag (fun v ↦ ∑ i ∈ s, d i v) = ∑ i ∈ s, CZ.diag (d i) :=
  diag_entrywise (fun v ↦ by simp) fun w v h ↦ by simp [diag_apply_ne _ h]

private def diagIso (e : ∀ v, X.obj v ≅ Y.obj v) : X ≅ Y where
  hom := CZ.diag fun v ↦ (e v).hom
  inv := CZ.diag fun v ↦ (e v).inv
  hom_inv_id := by rw [diag_comp_diag, ← diag_id]; exact diag_ext fun v ↦ (e v).hom_inv_id
  inv_hom_id := by rw [diag_comp_diag, ← diag_id]; exact diag_ext fun v ↦ (e v).inv_hom_id

@[simp] lemma diagIso_hom : ∀ {A : HSFormal.LTheory.InvCat} {X Y : HSFormal.LTheory.CZ.Obj A} (e : (v : ℤ) → X.obj v ≅ Y.obj v), (HSFormal.LTheory.CZ.diagIso e).hom = HSFormal.LTheory.CZ.diag fun (v : ℤ) => (e v).hom := by intros; rfl
@[simp] lemma diagIso_inv : ∀ {A : HSFormal.LTheory.InvCat} {X Y : HSFormal.LTheory.CZ.Obj A} (e : (v : ℤ) → X.obj v ≅ Y.obj v), (HSFormal.LTheory.CZ.diagIso e).inv = HSFormal.LTheory.CZ.diag fun (v : ℤ) => (e v).inv := by intros; rfl
open ZeroObject in

protected def zeroObj : CZ.Obj A := ⟨fun _ ↦ 0⟩

lemma isZero_of_forall {X : CZ.Obj A} (h : ∀ v, IsZero (X.obj v)) : IsZero X :=
  (IsZero.iff_id_eq_zero _).mpr (hom_ext fun _ v ↦ (h v).eq_of_src _ _)

open ZeroObject in
protected instance hasZeroObject : HasZeroObject (CZ.Obj A) :=
  ⟨⟨CZ.zeroObj, isZero_of_forall fun _ ↦ isZero_zero _⟩⟩

protected def biconeOf (b : ∀ v, BinaryBicone (X.obj v) (Y.obj v)) : BinaryBicone X Y where
  pt := ⟨fun v ↦ (b v).pt⟩
  fst := CZ.diag fun v ↦ (b v).fst
  snd := CZ.diag fun v ↦ (b v).snd
  inl := CZ.diag fun v ↦ (b v).inl
  inr := CZ.diag fun v ↦ (b v).inr
  inl_fst := by rw [diag_comp_diag, ← diag_id]; exact diag_ext fun v ↦ (b v).inl_fst
  inl_snd := by rw [diag_comp_diag, ← diag_zero]; exact diag_ext fun v ↦ (b v).inl_snd
  inr_fst := by rw [diag_comp_diag, ← diag_zero]; exact diag_ext fun v ↦ (b v).inr_fst
  inr_snd := by rw [diag_comp_diag, ← diag_id]; exact diag_ext fun v ↦ (b v).inr_snd

@[simp] lemma biconeOf_fst : ∀ {A : HSFormal.LTheory.InvCat} {X Y : HSFormal.LTheory.CZ.Obj A} (b : (v : ℤ) → CategoryTheory.Limits.BinaryBicone (X.obj v) (Y.obj v)), (HSFormal.LTheory.CZ.biconeOf b).fst = HSFormal.LTheory.CZ.diag fun (v : ℤ) => (b v).fst := by intros; rfl
@[simp] lemma biconeOf_inl : ∀ {A : HSFormal.LTheory.InvCat} {X Y : HSFormal.LTheory.CZ.Obj A} (b : (v : ℤ) → CategoryTheory.Limits.BinaryBicone (X.obj v) (Y.obj v)), (HSFormal.LTheory.CZ.biconeOf b).inl = HSFormal.LTheory.CZ.diag fun (v : ℤ) => (b v).inl := by intros; rfl
@[simp] lemma biconeOf_inr : ∀ {A : HSFormal.LTheory.InvCat} {X Y : HSFormal.LTheory.CZ.Obj A} (b : (v : ℤ) → CategoryTheory.Limits.BinaryBicone (X.obj v) (Y.obj v)), (HSFormal.LTheory.CZ.biconeOf b).inr = HSFormal.LTheory.CZ.diag fun (v : ℤ) => (b v).inr := by intros; rfl
@[simp] lemma biconeOf_pt_obj : ∀ {A : HSFormal.LTheory.InvCat} {X Y : HSFormal.LTheory.CZ.Obj A} (b : (v : ℤ) → CategoryTheory.Limits.BinaryBicone (X.obj v) (Y.obj v)) (v : ℤ), (HSFormal.LTheory.CZ.biconeOf b).pt.obj v = (b v).pt := by intros; rfl
@[simp] lemma biconeOf_snd : ∀ {A : HSFormal.LTheory.InvCat} {X Y : HSFormal.LTheory.CZ.Obj A} (b : (v : ℤ) → CategoryTheory.Limits.BinaryBicone (X.obj v) (Y.obj v)), (HSFormal.LTheory.CZ.biconeOf b).snd = HSFormal.LTheory.CZ.diag fun (v : ℤ) => (b v).snd := by intros; rfl
protected def biconeOfIsBilimit {b : ∀ v, BinaryBicone (X.obj v) (Y.obj v)} (hb : ∀ v, (b v).IsBilimit) :
    (CZ.biconeOf b).IsBilimit :=
  isBinaryBilimitOfTotal _ <| by
    simp only [biconeOf_fst, biconeOf_inl, biconeOf_snd, biconeOf_inr]
    erw [diag_comp_diag, diag_comp_diag, ← diag_add, ← diag_id]
    exact diag_ext fun v ↦ IsBilimit.binary_total (hb v)

protected instance hasBinaryBiproducts : HasBinaryBiproducts (CZ.Obj A) :=
  ⟨fun X Y ↦ HasBinaryBiproduct.mk
    ⟨_, CZ.biconeOfIsBilimit fun v ↦ (A.unitary (X.obj v) (Y.obj v)).some.isBilimit⟩⟩

protected instance hasFiniteBiproducts : HasFiniteBiproducts (CZ.Obj A) := hasFiniteBiproducts_of_binary

private def starMat (f : CZ.Mat X Y) : CZ.Mat Y X := fun v w ↦ A.inv.star (f w v)

lemma PropLE.starMat {f : CZ.Mat X Y} {b : ℕ} (hf : CZ.PropLE f b) : CZ.PropLE (starMat f) b :=
  fun v w h ↦ by
    change A.inv.star (f w v) = 0
    rw [hf w v (by rwa [abs_sub_comm]), A.inv.star_zero]

lemma star_finsetSum {P Q : A} {ι : Type*} (s : Finset ι) (f : ι → (P ⟶ Q)) :
    A.inv.star (∑ i ∈ s, f i) = ∑ i ∈ s, A.inv.star (f i) :=
  map_sum (A.inv.starHom P Q) f s

lemma starMat_matComp {f : CZ.Mat X Y} {b : ℕ} (hf : CZ.PropLE f b) (g : CZ.Mat Y Z) :
    starMat (CZ.matComp f g) = CZ.matComp (starMat g) (starMat f) := by
  funext w v
  change A.inv.star (CZ.matComp f g v w) = _
  rw [matComp_eq_sum_left hf, matComp_eq_sum_right _ hf.starMat, star_finsetSum]
  exact Finset.sum_congr rfl fun x _ ↦ A.inv.star_comp _ _

lemma starMat_diagMat (d : ∀ v, X.obj v ⟶ Y.obj v) :
    starMat (CZ.diagMat d) = CZ.diagMat fun v ↦ A.inv.star (d v) := by
  funext w v
  change A.inv.star (CZ.diagMat d v w) = _
  by_cases h : v = w
  · subst h; rw [diagMat_self, diagMat_self]
  · rw [diagMat_ne _ (Ne.symm h), diagMat_ne _ h, A.inv.star_zero]

lemma starMat_mem (f : X ⟶ Y) : starMat f.1 ∈ boundedSubmodule Y X :=
  f.2.elim fun _ hb ↦ ⟨_, hb.starMat⟩

protected def star (f : X ⟶ Y) : Y ⟶ X := ⟨starMat f.1, starMat_mem f⟩

protected def involution : Compression.StrictInvolution (CZ.Obj A) where
  star := CZ.star
  star_comp f g := Subtype.ext <| f.2.elim fun _ hb ↦ starMat_matComp hb g.1
  star_id X := Subtype.ext (starMat_diagMat _ |>.trans <| congrArg CZ.diagMat <|
    funext fun v ↦ A.inv.star_id (X.obj v))
  star_add _ _ := Subtype.ext <| funext fun _ ↦ funext fun _ ↦ A.inv.star_add _ _
  star_star _ := Subtype.ext <| funext fun _ ↦ funext fun _ ↦ A.inv.star_star _

@[simp] lemma star_apply (f : X ⟶ Y) (w v : ℤ) :
    (CZ.involution.star f).1 w v = A.inv.star (f.1 v w) := rfl

lemma star_diag (d : ∀ v, X.obj v ⟶ Y.obj v) :
    CZ.involution.star (CZ.diag d) = CZ.diag fun v ↦ A.inv.star (d v) :=
  Subtype.ext (starMat_diagMat d)

private def unitaryBicone (b : ∀ v, LTheory.UnitaryBicone A.inv (X.obj v) (Y.obj v)) :
    LTheory.UnitaryBicone CZ.involution X Y where
  toBinaryBicone := CZ.biconeOf fun v ↦ (b v).toBinaryBicone
  isBilimit := CZ.biconeOfIsBilimit fun v ↦ (b v).isBilimit
  star_inl := by
    rw [biconeOf_inl, biconeOf_fst]; erw [star_diag]; exact diag_ext fun v ↦ (b v).star_inl
  star_inr := by
    rw [biconeOf_inr, biconeOf_snd]; erw [star_diag]; exact diag_ext fun v ↦ (b v).star_inr

@[simp] lemma unitaryBicone_toBinaryBicone : ∀ {A : HSFormal.LTheory.InvCat} {X Y : HSFormal.LTheory.CZ.Obj A} (b : (v : ℤ) → HSFormal.LTheory.UnitaryBicone A.inv (X.obj v) (Y.obj v)), (HSFormal.LTheory.CZ.unitaryBicone b).toBinaryBicone = HSFormal.LTheory.CZ.biconeOf fun (v : ℤ) => (b v).toBinaryBicone := by intros; rfl
lemma unitary (X Y : CZ.Obj A) : Nonempty (LTheory.UnitaryBicone CZ.involution X Y) :=
  ⟨unitaryBicone fun v ↦ (A.unitary (X.obj v) (Y.obj v)).some⟩

end CZ

protected abbrev InvCat.cz (A : LTheory.InvCat) : LTheory.InvCat where
  carrier := CZ.Obj A
  inv := CZ.involution
  unitary := CZ.unitary

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.CZFunctor
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HSFormal.Compression

noncomputable section

namespace CZ

variable {A B C : LTheory.InvCat} {X Y Z : CZ.Obj A}

private abbrev mapObj (Φ : A ⟶ B) (X : CZ.Obj A) : CZ.Obj B := ⟨fun v ↦ Φ.F.obj (X.obj v)⟩

private def mapMat (Φ : A ⟶ B) (f : CZ.Mat X Y) : CZ.Mat (mapObj Φ X) (mapObj Φ Y) :=
  fun w v ↦ Φ.F.map (f w v)

lemma PropLE.mapMat (Φ : A ⟶ B) {f : CZ.Mat X Y} {b : ℕ} (hf : CZ.PropLE f b) :
    CZ.PropLE (CZ.mapMat Φ f) b := fun w v h ↦ by
  change Φ.F.map (f w v) = 0
  rw [hf w v h, Functor.map_zero]

lemma mapMat_diagMat (Φ : A ⟶ B) (d : ∀ v, X.obj v ⟶ Y.obj v) :
    mapMat Φ (CZ.diagMat d) = CZ.diagMat (Y := mapObj Φ Y) fun v ↦ Φ.F.map (d v) := by
  funext w v
  change Φ.F.map (CZ.diagMat d w v) = _
  by_cases h : v = w
  · subst h; rw [diagMat_self, diagMat_self]
  · rw [diagMat_ne _ h, diagMat_ne _ h, Functor.map_zero]

lemma mapMat_matComp (Φ : A ⟶ B) {f : CZ.Mat X Y} {b : ℕ} (hf : CZ.PropLE f b) (g : CZ.Mat Y Z) :
    mapMat Φ (CZ.matComp f g) = CZ.matComp (mapMat Φ f) (mapMat Φ g) := by
  funext u v
  change Φ.F.map (CZ.matComp f g u v) = _
  rw [matComp_eq_sum_left hf, matComp_eq_sum_left (hf.mapMat Φ), Functor.map_sum]
  exact Finset.sum_congr rfl fun w _ ↦ Φ.F.map_comp _ _

protected def mapHom (Φ : A ⟶ B) (f : X ⟶ Y) : mapObj Φ X ⟶ mapObj Φ Y :=
  ⟨mapMat Φ f.1, f.2.elim fun _ hb ↦ ⟨_, hb.mapMat Φ⟩⟩

private def mapFunctor (Φ : A ⟶ B) : CZ.Obj A ⥤ CZ.Obj B where
  obj := mapObj Φ
  map := CZ.mapHom Φ
  map_id X := Subtype.ext <| (mapMat_diagMat Φ _).trans <| congrArg CZ.diagMat <|
    funext fun v ↦ Φ.F.map_id (X.obj v)
  map_comp f g := Subtype.ext <| f.2.elim fun _ hb ↦ mapMat_matComp Φ hb g.1

protected def map (Φ : A ⟶ B) : A.cz ⟶ B.cz where
  F := mapFunctor Φ
  additive := ⟨fun {_ _ _ _} ↦ Subtype.ext <| funext fun _ ↦ funext fun _ ↦ Φ.F.map_add⟩
  map_star _ := Subtype.ext <| funext fun _ ↦ funext fun _ ↦ Φ.map_star _

@[simp] lemma map_obj_obj (Φ : A ⟶ B) (X : A.cz) (v : ℤ) :
    ((CZ.map Φ).F.obj X).obj v = Φ.F.obj (X.obj v) := rfl

@[simp] lemma map_map_apply (Φ : A ⟶ B) {X Y : A.cz} (f : X ⟶ Y) (w v : ℤ) :
    ((CZ.map Φ).F.map f).1 w v = Φ.F.map (f.1 w v) := rfl

lemma map_diag (Φ : A ⟶ B) {X Y : A.cz} (d : ∀ v, X.obj v ⟶ Y.obj v) :
    (CZ.map Φ).F.map (CZ.diag d) = CZ.diag (Y := (CZ.map Φ).F.obj Y) fun v ↦ Φ.F.map (d v) :=
  Subtype.ext (mapMat_diagMat Φ d)

lemma map_id (A : LTheory.InvCat) : CZ.map (𝟙 A) = 𝟙 A.cz := rfl

lemma map_comp (Φ : A ⟶ B) (Ψ : B ⟶ C) : CZ.map (Φ ≫ Ψ) = CZ.map Φ ≫ CZ.map Ψ := rfl

protected def mapUnitaryIso {Φ Ψ : A ⟶ B} (e : LTheory.InvCat.UnitaryIso Φ Ψ) :
    LTheory.InvCat.UnitaryIso (CZ.map Φ) (CZ.map Ψ) where
  iso := NatIso.ofComponents
    (fun X ↦ diagIso (X := (CZ.map Φ).F.obj X) (Y := (CZ.map Ψ).F.obj X) fun v ↦ e.iso.app (X.obj v))
    fun {X Y} f ↦ by
      apply CZ.hom_ext; intro u v
      erw [diagIso_hom, diagIso_hom, comp_diag_apply, diag_comp_apply, map_map_apply,
        map_map_apply]
      exact e.iso.hom.naturality (f.1 u v)
  star_hom X := (star_diag _).trans (diag_ext fun v ↦ e.star_hom (X.obj v))

@[simp] lemma mapUnitaryIso_iso_hom_app : ∀ {A B : HSFormal.LTheory.InvCat} {Φ Ψ : A ⟶ B} (e : HSFormal.LTheory.InvCat.UnitaryIso Φ Ψ) (X : A.cz.carrier), (HSFormal.LTheory.CZ.mapUnitaryIso e).iso.hom.app X = (HSFormal.LTheory.CZ.diagIso fun (v : ℤ) => e.iso.app (X.obj v)).hom := by intros; rfl
@[simp] lemma mapUnitaryIso_iso_inv_app : ∀ {A B : HSFormal.LTheory.InvCat} {Φ Ψ : A ⟶ B} (e : HSFormal.LTheory.InvCat.UnitaryIso Φ Ψ) (X : A.cz.carrier), (HSFormal.LTheory.CZ.mapUnitaryIso e).iso.inv.app X = (HSFormal.LTheory.CZ.diagIso fun (v : ℤ) => e.iso.app (X.obj v)).inv := by intros; rfl
private def mapInc {Φ S : A ⟶ B} (ι : Φ.F ⟶ S.F) : (CZ.map Φ).F ⟶ (CZ.map S).F where
  app X := CZ.diag (X := (CZ.map Φ).F.obj X) (Y := (CZ.map S).F.obj X) fun v ↦ ι.app (X.obj v)
  naturality X Y f := by
    apply CZ.hom_ext; intro u v
    erw [comp_diag_apply, diag_comp_apply, map_map_apply, map_map_apply]
    exact ι.naturality (f.1 u v)

@[simp] lemma mapInc_app : ∀ {A B : HSFormal.LTheory.InvCat} {Φ S : A ⟶ B} (ι : Φ.F ⟶ S.F) (X : A.cz.carrier), (HSFormal.LTheory.CZ.mapInc ι).app X = HSFormal.LTheory.CZ.diag fun (v : ℤ) => ι.app (X.obj v) := by intros; rfl
protected def mapIsFinSum {ι : Type*} [Fintype ι] {Φ : ι → (A ⟶ B)} {S : A ⟶ B}
    (h : LTheory.InvCat.IsFinSum Φ S) : LTheory.InvCat.IsFinSum (fun i ↦ CZ.map (Φ i)) (CZ.map S) where
  inc i := mapInc (h.inc i)
  inc_star_self i X := by
    erw [mapInc_app, star_diag, diag_comp_diag, ← diag_id]
    exact diag_ext fun v ↦ h.inc_star_self i (X.obj v)
  inc_star_ne i j hij X := by
    erw [mapInc_app, mapInc_app, star_diag, diag_comp_diag, ← diag_zero]
    exact diag_ext fun v ↦ h.inc_star_ne i j hij (X.obj v)
  total X := by
    simp only [mapInc_app]
    calc _ = ∑ i, CZ.diag (X := (CZ.map S).F.obj X) (Y := (CZ.map S).F.obj X)
            (fun v ↦ B.inv.star ((h.inc i).app (X.obj v)) ≫ (h.inc i).app (X.obj v)) :=
          Finset.sum_congr rfl fun i _ ↦ by erw [star_diag, diag_comp_diag]; rfl
      _ = 𝟙 _ := by
          rw [← diag_sum, ← diag_id]
          exact diag_ext fun v ↦ h.total (X.obj v)

@[simp] lemma mapIsFinSum_inc.{_lu0} : ∀ {A B : HSFormal.LTheory.InvCat} {ι : Type _lu0} [Fintype.{_lu0} ι] {Φ : ι → Quiver.Hom.{0, 1} A B} {S : Quiver.Hom.{0, 1} A B} (h : HSFormal.LTheory.InvCat.IsFinSum.{_lu0} Φ S) (i : ι), Eq.{1} (HSFormal.LTheory.InvCat.IsFinSum.inc.{_lu0} (HSFormal.LTheory.CZ.mapIsFinSum.{_lu0} h) i) (HSFormal.LTheory.CZ.mapInc (HSFormal.LTheory.InvCat.IsFinSum.inc.{_lu0} h i)) := by intros; rfl
end CZ

protected abbrev InvCat.czIter : ℕ → LTheory.InvCat → LTheory.InvCat
  | 0, A => A
  | k + 1, A => (LTheory.InvCat.czIter k A).cz

@[simp] lemma InvCat.czIter_zero (A : LTheory.InvCat) : A.czIter 0 = A := rfl

@[simp] lemma InvCat.czIter_succ (k : ℕ) (A : LTheory.InvCat) : A.czIter (k + 1) = (A.czIter k).cz :=
  rfl

namespace CZ

variable {A B C : LTheory.InvCat}

protected abbrev mapIter : ∀ (k : ℕ) {A B : LTheory.InvCat}, (A ⟶ B) → (A.czIter k ⟶ B.czIter k)
  | 0, _, _, Φ => Φ
  | k + 1, _, _, Φ => CZ.map (CZ.mapIter k Φ)

lemma mapIter_zero (Φ : A ⟶ B) : CZ.mapIter 0 Φ = Φ := rfl

lemma mapIter_succ (k : ℕ) (Φ : A ⟶ B) : CZ.mapIter (k + 1) Φ = CZ.map (CZ.mapIter k Φ) := rfl

lemma mapIter_id : ∀ (k : ℕ) (A : LTheory.InvCat), CZ.mapIter k (𝟙 A) = 𝟙 (A.czIter k)
  | 0, _ => rfl
  | k + 1, A => by rw [mapIter_succ, mapIter_id k A]; exact map_id _

lemma mapIter_comp : ∀ (k : ℕ) (Φ : A ⟶ B) (Ψ : B ⟶ C),
    CZ.mapIter k (Φ ≫ Ψ) = CZ.mapIter k Φ ≫ CZ.mapIter k Ψ
  | 0, _, _ => rfl
  | k + 1, Φ, Ψ => by rw [mapIter_succ, mapIter_comp k Φ Ψ]; exact map_comp _ _

protected def mapIterUnitaryIso : ∀ (k : ℕ) {Φ Ψ : A ⟶ B}, LTheory.InvCat.UnitaryIso Φ Ψ →
    LTheory.InvCat.UnitaryIso (CZ.mapIter k Φ) (CZ.mapIter k Ψ)
  | 0, _, _, e => e
  | k + 1, _, _, e => CZ.mapUnitaryIso (CZ.mapIterUnitaryIso k e)

protected def mapIterIsFinSum {ι : Type*} [Fintype ι] : ∀ (k : ℕ) {Φ : ι → (A ⟶ B)} {S : A ⟶ B},
    LTheory.InvCat.IsFinSum Φ S → LTheory.InvCat.IsFinSum (fun i ↦ CZ.mapIter k (Φ i)) (CZ.mapIter k S)
  | 0, _, _, h => h
  | k + 1, _, _, h => CZ.mapIsFinSum (CZ.mapIterIsFinSum k h)

end CZ

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.CZFiltration
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive

noncomputable section

section Generic

variable {C : Type*} [Category C] [Preadditive C] {𝒰 : ObjectProperty C} {X : C}

omit [Preadditive C] in
lemma IdemLE.trans {e e' e'' : X ⟶ X} (h : HSFormal.IdemLE e e') (h' : HSFormal.IdemLE e' e'') : HSFormal.IdemLE e e'' :=
  ⟨by rw [← h.1, assoc, h'.1], by rw [← h.2, ← assoc, h'.2]⟩

private def UpClosed (P : HSFormal.Splitting X → Prop) : Prop :=
  ∀ σ ρ : HSFormal.Splitting X, P σ → HSFormal.IdemLE σ.idem ρ.idem → P ρ

lemma upClosed_absorbR {V : C} (f : V ⟶ X) : UpClosed fun σ : HSFormal.Splitting X ↦ f ≫ σ.idem = f :=
  fun σ ρ (h : f ≫ σ.idem = f) hle ↦ show f ≫ ρ.idem = f by rw [← h, assoc, hle.1]

lemma upClosed_absorbL {V : C} (g : X ⟶ V) : UpClosed fun σ : HSFormal.Splitting X ↦ σ.idem ≫ g = g :=
  fun σ ρ (h : σ.idem ≫ g = g) hle ↦ show ρ.idem ≫ g = g by rw [← h, ← assoc, hle.2]

lemma absorbR_of_eq {V : C} {f : V ⟶ X} {σ : HSFormal.Splitting X} {g : V ⟶ σ.E} (h : f = g ≫ σ.ιE) :
    f ≫ σ.idem = f := by
  rw [h, HSFormal.Splitting.idem, assoc, ← assoc σ.ιE, σ.ιE_πE, id_comp]

lemma absorbL_of_eq {V : C} {f : X ⟶ V} {σ : HSFormal.Splitting X} {g : σ.E ⟶ V} (h : f = σ.πE ≫ g) :
    σ.idem ≫ f = f := by
  rw [h, HSFormal.Splitting.idem, assoc, ← assoc σ.ιE, σ.ιE_πE, id_comp]

section Directed

variable {S : Set (HSFormal.Splitting X)}
  (hd : ∀ σ ∈ S, ∀ τ ∈ S, ∃ ρ ∈ S, HSFormal.IdemLE σ.idem ρ.idem ∧ HSFormal.IdemLE τ.idem ρ.idem)
include hd

lemma exists_and_of_directed {P Q : HSFormal.Splitting X → Prop} (hP : UpClosed P) (hQ : UpClosed Q)
    (h₁ : ∃ σ ∈ S, P σ) (h₂ : ∃ σ ∈ S, Q σ) : ∃ ρ ∈ S, P ρ ∧ Q ρ := by
  obtain ⟨σ, hσ, hPσ⟩ := h₁
  obtain ⟨τ, hτ, hQτ⟩ := h₂
  obtain ⟨ρ, hρ, h, h'⟩ := hd σ hσ τ hτ
  exact ⟨ρ, hρ, hP σ ρ hPσ h, hQ τ ρ hQτ h'⟩

lemma exists_forall_of_directed (hne : S.Nonempty) {ι : Type*} (s : Finset ι)
    {P : ι → HSFormal.Splitting X → Prop} (hP : ∀ i, UpClosed (P i)) (h : ∀ i ∈ s, ∃ σ ∈ S, P i σ) :
    ∃ ρ ∈ S, ∀ i ∈ s, P i ρ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨hne.some, hne.some_mem, by simp⟩
  | insert a s ha ih =>
    obtain ⟨ρ, hρ, hρ'⟩ := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    obtain ⟨σ, hσ, h₁, h₂⟩ := exists_and_of_directed hd (P := fun ρ ↦ ∀ i ∈ s, P i ρ)
      (fun σ ρ h hle i hi ↦ hP i σ ρ (h i hi) hle) (hP a) ⟨ρ, hρ, hρ'⟩
      (h a (Finset.mem_insert_self a s))
    refine ⟨σ, hσ, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact h₂
    · exact h₁ i hi

end Directed

variable (𝒰) in

protected def _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.KaroubiFiltration.ofFactor (splittings : ∀ X : C, Set (HSFormal.Splitting X)) (mem : ∀ X, ∀ σ ∈ splittings X, 𝒰 σ.E)
    (nonempty : ∀ X, (splittings X).Nonempty)
    (directed : ∀ X, ∀ σ ∈ splittings X, ∀ τ ∈ splittings X,
      ∃ ρ ∈ splittings X, HSFormal.IdemLE σ.idem ρ.idem ∧ HSFormal.IdemLE τ.idem ρ.idem)
    (factor_to : ∀ {V X : C}, 𝒰 V → ∀ f : V ⟶ X,
      ∃ σ ∈ splittings X, ∃ g : V ⟶ σ.E, f = g ≫ σ.ιE)
    (factor_from : ∀ {X V : C}, 𝒰 V → ∀ f : X ⟶ V,
      ∃ σ ∈ splittings X, ∃ g : σ.E ⟶ V, f = σ.πE ≫ g) :
    HSFormal.KaroubiFiltration 𝒰 where
  splittings := splittings
  mem := mem
  nonempty := nonempty
  directed := directed
  factor_to := factor_to
  factor_from := factor_from
  sum := by
    intro X Y b hb
    have htot := IsBilimit.binary_total hb
    have absR : ∀ {V Z : C}, 𝒰 V → ∀ f : V ⟶ Z, ∃ σ ∈ splittings Z, f ≫ σ.idem = f :=
      fun hV f ↦ by
        obtain ⟨σ, hσ, g, hg⟩ := factor_to hV f
        exact ⟨σ, hσ, absorbR_of_eq hg⟩
    have absL : ∀ {V Z : C}, 𝒰 V → ∀ f : Z ⟶ V, ∃ σ ∈ splittings Z, σ.idem ≫ f = f :=
      fun hV f ↦ by
        obtain ⟨σ, hσ, g, hg⟩ := factor_from hV f
        exact ⟨σ, hσ, absorbL_of_eq hg⟩
    constructor
    · intro σ hσ
      have hE := mem _ σ hσ
      obtain ⟨α, hα, hα₁, hα₂⟩ := exists_and_of_directed (directed X)
        (upClosed_absorbR (σ.ιE ≫ b.fst)) (upClosed_absorbL (b.inl ≫ σ.πE))
        (absR hE _) (absL hE _)
      obtain ⟨β, hβ, hβ₁, hβ₂⟩ := exists_and_of_directed (directed Y)
        (upClosed_absorbR (σ.ιE ≫ b.snd)) (upClosed_absorbL (b.inr ≫ σ.πE))
        (absR hE _) (absL hE _)
      refine ⟨α, hα, β, hβ, ?_, ?_⟩
      · have e₁ : σ.idem ≫ b.fst ≫ α.idem ≫ b.inl = σ.idem ≫ b.fst ≫ b.inl := by
          simp only [HSFormal.Splitting.idem, assoc] at hα₁ ⊢
          rw [reassoc_of% hα₁]
        have e₂ : σ.idem ≫ b.snd ≫ β.idem ≫ b.inr = σ.idem ≫ b.snd ≫ b.inr := by
          simp only [HSFormal.Splitting.idem, assoc] at hβ₁ ⊢
          rw [reassoc_of% hβ₁]
        rw [comp_add, e₁, e₂, ← comp_add, htot, comp_id]
      · have e₁ : (b.fst ≫ α.idem ≫ b.inl) ≫ σ.idem = b.fst ≫ b.inl ≫ σ.idem := by
          simp only [HSFormal.Splitting.idem, assoc] at hα₂ ⊢
          rw [reassoc_of% hα₂]
        have e₂ : (b.snd ≫ β.idem ≫ b.inr) ≫ σ.idem = b.snd ≫ b.inr ≫ σ.idem := by
          simp only [HSFormal.Splitting.idem, assoc] at hβ₂ ⊢
          rw [reassoc_of% hβ₂]
        rw [add_comp, e₁, e₂, ← assoc, ← assoc, ← add_comp, htot, id_comp]
    · intro α hα β hβ
      obtain ⟨σ₁, hσ₁, h₁, h₂⟩ := exists_and_of_directed (directed b.pt)
        (upClosed_absorbR (α.ιE ≫ b.inl)) (upClosed_absorbR (β.ιE ≫ b.inr))
        (absR (mem _ α hα) _) (absR (mem _ β hβ) _)
      obtain ⟨σ₂, hσ₂, h₃, h₄⟩ := exists_and_of_directed (directed b.pt)
        (upClosed_absorbL (b.fst ≫ α.πE)) (upClosed_absorbL (b.snd ≫ β.πE))
        (absL (mem _ α hα) _) (absL (mem _ β hβ) _)
      obtain ⟨σ, hσ, H₁, H₂⟩ := exists_and_of_directed (directed b.pt)
        (P := fun σ ↦ (α.ιE ≫ b.inl) ≫ σ.idem = α.ιE ≫ b.inl ∧
          (β.ιE ≫ b.inr) ≫ σ.idem = β.ιE ≫ b.inr)
        (Q := fun σ ↦ σ.idem ≫ b.fst ≫ α.πE = b.fst ≫ α.πE ∧
          σ.idem ≫ b.snd ≫ β.πE = b.snd ≫ β.πE)
        (fun σ ρ h hle ↦ ⟨upClosed_absorbR _ σ ρ h.1 hle, upClosed_absorbR _ σ ρ h.2 hle⟩)
        (fun σ ρ h hle ↦ ⟨upClosed_absorbL _ σ ρ h.1 hle, upClosed_absorbL _ σ ρ h.2 hle⟩)
        ⟨σ₁, hσ₁, h₁, h₂⟩ ⟨σ₂, hσ₂, h₃, h₄⟩
      refine ⟨σ, hσ, ?_, ?_⟩
      · simp only [HSFormal.Splitting.idem, assoc, add_comp] at H₁ ⊢
        rw [H₁.1, H₁.2]
      · simp only [HSFormal.Splitting.idem, assoc, comp_add] at H₂ ⊢
        rw [reassoc_of% H₂.1, reassoc_of% H₂.2]

end Generic

section Retract

variable {V : Type*} [Category V] [Preadditive V] (P : ObjectProperty V)

omit [Preadditive V] in

lemma prop_of_factorsThrough_id [P.IsStableUnderRetracts] {X : V} (h : LTheory.FactorsThrough P (𝟙 X)) :
    P X := by
  obtain ⟨W, hW, u, u', h⟩ := h
  exact P.prop_of_retract ⟨u, u', h.symm⟩ hW

variable {P} in
lemma factorsThrough_sum [HasBinaryBiproducts V] [LTheory.IsAdditiveSub P] {X Y : V} {ι : Type*}
    (s : Finset ι) (f : ι → (X ⟶ Y)) (h : ∀ i ∈ s, LTheory.FactorsThrough P (f i)) :
    LTheory.FactorsThrough P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using LTheory.FactorsThrough.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

end Retract

namespace KaroubiFiltration

variable {A : LTheory.InvCat} (F : LTheory.KaroubiFiltration A)

protected instance isStableUnderRetracts : F.U.IsStableUnderRetracts where
  of_retract {X W} r hW := by
    obtain ⟨σ, hσ, g, hg⟩ := F.filt.factor_to hW r.r
    have h₁ : (r.i ≫ g) ≫ σ.ιE = 𝟙 X := by rw [assoc, ← hg, r.retract]
    have h₂ : σ.πE ≫ σ.ιE = 𝟙 X := by
      calc σ.πE ≫ σ.ιE = ((r.i ≫ g) ≫ σ.ιE) ≫ σ.πE ≫ σ.ιE := by rw [h₁, id_comp]
        _ = (r.i ≫ g) ≫ (σ.ιE ≫ σ.πE) ≫ σ.ιE := by simp only [assoc]
        _ = 𝟙 X := by rw [σ.ιE_πE, id_comp, h₁]
    exact F.U.prop_of_iso ⟨σ.ιE, σ.πE, σ.ιE_πE, h₂⟩ (F.filt.mem _ σ hσ)

end KaroubiFiltration

namespace CZ

variable {A : LTheory.InvCat}

private def indexwise (P : ObjectProperty A) : ObjectProperty A.cz := fun X ↦ ∀ v, P (X.obj v)

lemma id_apply_self (X : A.cz) (v : ℤ) : (𝟙 X : X ⟶ X).1 v v = 𝟙 (X.obj v) :=
  diagMat_self (fun v ↦ 𝟙 (X.obj v)) v

lemma id_apply_ne (X : A.cz) {w v : ℤ} (h : v ≠ w) : (𝟙 X : X ⟶ X).1 w v = 0 :=
  diagMat_ne (fun v ↦ 𝟙 (X.obj v)) h

variable (P : ObjectProperty A) [LTheory.IsAdditiveSub P]

lemma factorsThrough_comp_apply {X Y Z : A.cz} (f : X ⟶ Y) (g : Y ⟶ Z) (hY : indexwise P Y)
    (u v : ℤ) : LTheory.FactorsThrough P ((f ≫ g).1 u v) := by
  obtain ⟨b, hb⟩ := f.2
  rw [comp_apply_left f hb]
  exact factorsThrough_sum _ _ fun w _ ↦ LTheory.FactorsThrough.of_mem (hY w) _ _

lemma factorsThrough_apply {X Y : A.cz} {f : X ⟶ Y} (hf : LTheory.FactorsThrough (indexwise P) f)
    (w v : ℤ) : LTheory.FactorsThrough P (f.1 w v) := by
  obtain ⟨W, hW, u, u', rfl⟩ := hf
  exact factorsThrough_comp_apply P u u' hW w v

variable [P.IsStableUnderRetracts]

lemma indexwise_of_comp_eq_id {X Y : A.cz} (f : X ⟶ Y) (g : Y ⟶ X) (h : f ≫ g = 𝟙 X)
    (hY : indexwise P Y) : indexwise P X := fun v ↦ prop_of_factorsThrough_id P <| by
  have := factorsThrough_comp_apply P f g hY v v
  rwa [h, id_apply_self] at this

protected instance indexwise_isStableUnderRetracts : (indexwise P).IsStableUnderRetracts where
  of_retract r hY := indexwise_of_comp_eq_id P r.i r.r r.retract hY

protected instance indexwise_isAdditiveSub : LTheory.IsAdditiveSub (indexwise P) where
  of_iso e h := indexwise_of_comp_eq_id P e.inv e.hom e.inv_hom_id h
  exists_zero := by
    obtain ⟨Z, hZ, hP⟩ := P.exists_prop_of_containsZero
    exact ⟨⟨fun _ ↦ Z⟩, isZero_of_forall fun _ ↦ hZ, fun _ ↦ hP⟩
  biprod_mem b hb hX hY v := prop_of_factorsThrough_id P <| by
    have := congrArg (fun φ ↦ φ.1 v v) (IsBilimit.binary_total hb)
    simp only [add_apply] at this
    rw [id_apply_self] at this
    rw [← this]
    exact (factorsThrough_comp_apply P _ _ hX v v).add (factorsThrough_comp_apply P _ _ hY v v)

protected def diagSplitting {X : A.cz} (σ : ∀ v, HSFormal.Splitting (X.obj v)) : HSFormal.Splitting X where
  E := ⟨fun v ↦ (σ v).E⟩
  U := ⟨fun v ↦ (σ v).U⟩
  ιE := CZ.diag fun v ↦ (σ v).ιE
  πE := CZ.diag fun v ↦ (σ v).πE
  ιU := CZ.diag fun v ↦ (σ v).ιU
  πU := CZ.diag fun v ↦ (σ v).πU
  ιE_πE := by rw [diag_comp_diag, ← diag_id]; exact diag_ext fun v ↦ (σ v).ιE_πE
  ιU_πU := by rw [diag_comp_diag, ← diag_id]; exact diag_ext fun v ↦ (σ v).ιU_πU
  ιE_πU := by rw [diag_comp_diag, ← diag_zero]; exact diag_ext fun v ↦ (σ v).ιE_πU
  ιU_πE := by rw [diag_comp_diag, ← diag_zero]; exact diag_ext fun v ↦ (σ v).ιU_πE
  total := by
    rw [diag_comp_diag, diag_comp_diag, ← diag_add, ← diag_id]
    exact diag_ext fun v ↦ (σ v).total

@[simp] lemma diagSplitting_E_obj : ∀ {A : HSFormal.LTheory.InvCat} {X : A.cz.carrier} (σ : (v : ℤ) → HSFormal.Splitting (X.obj v)) (v : ℤ), (HSFormal.LTheory.CZ.diagSplitting σ).E.obj v = (σ v).E := by intros; rfl
@[simp] lemma diagSplitting_U_obj : ∀ {A : HSFormal.LTheory.InvCat} {X : A.cz.carrier} (σ : (v : ℤ) → HSFormal.Splitting (X.obj v)) (v : ℤ), (HSFormal.LTheory.CZ.diagSplitting σ).U.obj v = (σ v).U := by intros; rfl
@[simp] lemma diagSplitting_ιE : ∀ {A : HSFormal.LTheory.InvCat} {X : A.cz.carrier} (σ : (v : ℤ) → HSFormal.Splitting (X.obj v)), (HSFormal.LTheory.CZ.diagSplitting σ).ιE = HSFormal.LTheory.CZ.diag fun (v : ℤ) => (σ v).ιE := by intros; rfl
@[simp] lemma diagSplitting_ιU : ∀ {A : HSFormal.LTheory.InvCat} {X : A.cz.carrier} (σ : (v : ℤ) → HSFormal.Splitting (X.obj v)), (HSFormal.LTheory.CZ.diagSplitting σ).ιU = HSFormal.LTheory.CZ.diag fun (v : ℤ) => (σ v).ιU := by intros; rfl
@[simp] lemma diagSplitting_πE : ∀ {A : HSFormal.LTheory.InvCat} {X : A.cz.carrier} (σ : (v : ℤ) → HSFormal.Splitting (X.obj v)), (HSFormal.LTheory.CZ.diagSplitting σ).πE = HSFormal.LTheory.CZ.diag fun (v : ℤ) => (σ v).πE := by intros; rfl
@[simp] lemma diagSplitting_πU : ∀ {A : HSFormal.LTheory.InvCat} {X : A.cz.carrier} (σ : (v : ℤ) → HSFormal.Splitting (X.obj v)), (HSFormal.LTheory.CZ.diagSplitting σ).πU = HSFormal.LTheory.CZ.diag fun (v : ℤ) => (σ v).πU := by intros; rfl
lemma diagSplitting_idem {X : A.cz} (σ : ∀ v, HSFormal.Splitting (X.obj v)) :
    (CZ.diagSplitting σ).idem = CZ.diag fun v ↦ (σ v).idem :=
  diag_comp_diag _ _

lemma idemLE_diag {X : A.cz} {d e : ∀ v, X.obj v ⟶ X.obj v} (h : ∀ v, HSFormal.IdemLE (d v) (e v)) :
    HSFormal.IdemLE (CZ.diag d) (CZ.diag e) :=
  ⟨by rw [diag_comp_diag]; exact diag_ext fun v ↦ (h v).1,
    by rw [diag_comp_diag]; exact diag_ext fun v ↦ (h v).2⟩

end CZ

namespace KaroubiFiltration

open CZ

variable {A B C : LTheory.InvCat} (F : LTheory.KaroubiFiltration A)

lemma exists_row {X Y : A.cz} (f : X ⟶ Y) (h : ∀ w v, LTheory.FactorsThrough F.U (f.1 w v)) :
    ∃ ρ : ∀ w, HSFormal.Splitting (Y.obj w), (∀ w, ρ w ∈ F.filt.splittings (Y.obj w)) ∧
      f ≫ (CZ.diagSplitting ρ).idem = f := by
  obtain ⟨b, hb⟩ := f.2
  have key : ∀ w, ∃ ρ ∈ F.filt.splittings (Y.obj w),
      ∀ v ∈ CZ.window w b, f.1 w v ≫ ρ.idem = f.1 w v := fun w ↦
    exists_forall_of_directed (F.filt.directed _) (F.filt.nonempty _) _
      (fun v ↦ upClosed_absorbR (f.1 w v)) fun v _ ↦ by
        obtain ⟨σ, hσ, g, hg⟩ := (F.factorsThrough_iff_target _).mp (h w v)
        exact ⟨σ, hσ, absorbR_of_eq hg⟩
  choose ρ hρ hρ' using key
  refine ⟨ρ, hρ, hom_ext fun w v ↦ ?_⟩
  rw [diagSplitting_idem, comp_diag_apply]
  by_cases hv : v ∈ CZ.window w b
  · exact hρ' w v hv
  · rw [hb.eq_zero_row hv, zero_comp]

lemma exists_col {X Y : A.cz} (f : X ⟶ Y) (h : ∀ w v, LTheory.FactorsThrough F.U (f.1 w v)) :
    ∃ ρ : ∀ v, HSFormal.Splitting (X.obj v), (∀ v, ρ v ∈ F.filt.splittings (X.obj v)) ∧
      (CZ.diagSplitting ρ).idem ≫ f = f := by
  obtain ⟨b, hb⟩ := f.2
  have key : ∀ v, ∃ ρ ∈ F.filt.splittings (X.obj v),
      ∀ w ∈ CZ.window v b, ρ.idem ≫ f.1 w v = f.1 w v := fun v ↦
    exists_forall_of_directed (F.filt.directed _) (F.filt.nonempty _) _
      (fun w ↦ upClosed_absorbL (f.1 w v)) fun w _ ↦ by
        obtain ⟨σ, hσ, g, hg⟩ := (F.factorsThrough_iff_source _).mp (h w v)
        exact ⟨σ, hσ, absorbL_of_eq hg⟩
  choose ρ hρ hρ' using key
  refine ⟨ρ, hρ, hom_ext fun w v ↦ ?_⟩
  rw [diagSplitting_idem, diag_comp_apply]
  by_cases hw : w ∈ CZ.window v b
  · exact hρ' v w hw
  · rw [hb.eq_zero_col hw, comp_zero]

private def czSplittings (X : A.cz) : Set (HSFormal.Splitting X) :=
  {τ | ∃ σ : ∀ v, HSFormal.Splitting (X.obj v), (∀ v, σ v ∈ F.filt.splittings (X.obj v)) ∧
    τ = CZ.diagSplitting σ}

lemma factorsThrough_apply_of_mem {X Y : A.cz} (hX : indexwise F.U X) (f : X ⟶ Y) (w v : ℤ) :
    LTheory.FactorsThrough F.U (f.1 w v) := by
  simpa using LTheory.FactorsThrough.of_mem (hX v) (𝟙 _) (f.1 w v)

lemma factorsThrough_apply_of_mem' {X Y : A.cz} (hY : indexwise F.U Y) (f : X ⟶ Y) (w v : ℤ) :
    LTheory.FactorsThrough F.U (f.1 w v) := by
  simpa using LTheory.FactorsThrough.of_mem (hY w) (f.1 w v) (𝟙 _)

protected def cz : LTheory.KaroubiFiltration A.cz where
  U := indexwise F.U
  filt := HSFormal.KaroubiFiltration.ofFactor _ F.czSplittings
    (by
      rintro X _ ⟨σ, hσ, rfl⟩ v
      exact F.filt.mem _ _ (hσ v))
    (fun X ↦ ⟨_, fun v ↦ (F.filt.nonempty (X.obj v)).some,
      fun v ↦ (F.filt.nonempty (X.obj v)).some_mem, rfl⟩)
    (by
      rintro X _ ⟨σ, hσ, rfl⟩ _ ⟨τ, hτ, rfl⟩
      choose ρ hρ h₁ h₂ using fun v ↦ F.filt.directed _ _ (hσ v) _ (hτ v)
      refine ⟨_, ⟨ρ, hρ, rfl⟩, ?_, ?_⟩ <;> rw [diagSplitting_idem, diagSplitting_idem]
      exacts [idemLE_diag h₁, idemLE_diag h₂])
    (by
      intro V X hV f
      obtain ⟨ρ, hρ, hf⟩ := F.exists_row f (F.factorsThrough_apply_of_mem hV f)
      exact ⟨_, ⟨ρ, hρ, rfl⟩, f ≫ (CZ.diagSplitting ρ).πE, by rw [assoc]; exact hf.symm⟩)
    (by
      intro X V hV f
      obtain ⟨ρ, hρ, hf⟩ := F.exists_col f (F.factorsThrough_apply_of_mem' hV f)
      exact ⟨_, ⟨ρ, hρ, rfl⟩, (CZ.diagSplitting ρ).ιE ≫ f, by rw [← assoc]; exact hf.symm⟩)
  star_ιE := by
    rintro X _ ⟨σ, hσ, rfl⟩
    exact (star_diag _).trans (diag_ext fun v ↦ F.star_ιE _ _ (hσ v))
  star_ιU := by
    rintro X _ ⟨σ, hσ, rfl⟩
    exact (star_diag _).trans (diag_ext fun v ↦ F.star_ιU _ _ (hσ v))

@[simp] lemma cz_U : F.cz.U = indexwise F.U := rfl

protected instance cz_isAdditiveSub : LTheory.IsAdditiveSub F.cz.U := F.cz.additive

protected instance cz_isStableUnderRetracts : F.cz.U.IsStableUnderRetracts :=
  inferInstanceAs (indexwise F.U).IsStableUnderRetracts

lemma cz_splittings (X : A.cz) : F.cz.filt.splittings X = F.czSplittings X := rfl

theorem factorsThrough_cz_iff {X Y : A.cz} (f : X ⟶ Y) :
    LTheory.FactorsThrough F.cz.U f ↔ ∀ w v, LTheory.FactorsThrough F.U (f.1 w v) := by
  refine ⟨fun h ↦ factorsThrough_apply F.U h, fun h ↦ ?_⟩
  obtain ⟨ρ, hρ, hf⟩ := F.exists_row f h
  rw [← hf]
  exact LTheory.FactorsThrough.of_mem (W := (CZ.diagSplitting ρ).E) (fun w ↦ F.filt.mem _ _ (hρ w)) _ _
    |>.comp_left f

end KaroubiFiltration

namespace CZ

variable {A : LTheory.InvCat} (P : ObjectProperty A) [LTheory.IsAdditiveSub P] [P.IsStableUnderRetracts]

omit [P.IsStableUnderRetracts] in

lemma map_subIncl_injective {X Y : (A.sub P).cz} {f g : X ⟶ Y}
    (h : (CZ.map (A.subIncl P)).F.map f = (CZ.map (A.subIncl P)).F.map g) : f = g :=
  hom_ext fun w v ↦ ObjectProperty.hom_ext _ (congrArg (fun φ ↦ φ.1 w v) h)

omit [P.IsStableUnderRetracts] in

private def subToFunctor : (indexwise P).FullSubcategory ⥤ CZ.Obj (A.sub P) where
  obj X := ⟨fun v ↦ ⟨X.obj.obj v, X.2 v⟩⟩
  map f := ⟨fun w v ↦ ObjectProperty.homMk (f.hom.1 w v),
    f.hom.2.elim fun b hb ↦ ⟨b, fun w v h ↦ ObjectProperty.hom_ext _ (hb w v h)⟩⟩
  map_id X := map_subIncl_injective P (by rw [CategoryTheory.Functor.map_id]; rfl)
  map_comp f g := map_subIncl_injective P (by rw [CategoryTheory.Functor.map_comp]; rfl)

@[simp] lemma subToFunctor_obj : ∀ {A : HSFormal.LTheory.InvCat} (P : CategoryTheory.ObjectProperty A.carrier) [HSFormal.LTheory.IsAdditiveSub P] (X : (HSFormal.LTheory.CZ.indexwise P).FullSubcategory), (HSFormal.LTheory.CZ.subToFunctor P).obj X = { obj := fun (v : ℤ) => { obj := X.obj.obj v, property := HSFormal.LTheory.CZ.subToFunctor._proof_1 P X v } } := by intros; rfl
omit [P.IsStableUnderRetracts] in
@[simp] lemma subToFunctor_map_apply {X Y : (indexwise P).FullSubcategory} (f : X ⟶ Y)
    (w v : ℤ) : ((subToFunctor P).map f).1 w v = ObjectProperty.homMk (f.hom.1 w v) := rfl

private def subIso : A.cz.sub (indexwise P) ≅ (A.sub P).cz where
  hom :=
    { F := subToFunctor P
      additive := ⟨hom_ext fun _ _ ↦ ObjectProperty.hom_ext _ rfl⟩
      map_star _ := hom_ext fun _ _ ↦ ObjectProperty.hom_ext _ rfl }
  inv :=
    { F := (indexwise P).lift (CZ.map (A.subIncl P)).F fun Y v ↦ (Y.obj v).2
      additive := ⟨ObjectProperty.hom_ext _ (CZ.map (A.subIncl P)).F.map_add⟩
      map_star f := ObjectProperty.hom_ext _ ((CZ.map (A.subIncl P)).map_star f) }
  hom_inv_id := rfl
  inv_hom_id := rfl

lemma subIso_hom_F : (subIso P).hom.F = subToFunctor P := rfl

@[simp] lemma subIso_hom_comp_map_subIncl :
    (subIso P).hom ≫ CZ.map (A.subIncl P) = A.cz.subIncl (indexwise P) := rfl

@[simp] lemma subIso_inv_comp_subIncl :
    (subIso P).inv ≫ A.cz.subIncl (indexwise P) = CZ.map (A.subIncl P) := rfl

end CZ

namespace KaroubiFiltration

open CZ

variable {A B C : LTheory.InvCat} (F : LTheory.KaroubiFiltration A)

protected abbrev czSubIso : F.cz.sub ≅ F.sub.cz := CZ.subIso F.U

lemma czSubIso_hom_comp_map_incl : F.czSubIso.hom ≫ CZ.map F.incl = F.cz.incl := rfl

lemma czSubIso_inv_comp_incl : F.czSubIso.inv ≫ F.cz.incl = CZ.map F.incl := rfl

private def czQuotHom : F.cz.quot ⟶ F.quot.cz where
  F := CategoryTheory.Quotient.lift (LTheory.factorRel F.cz.U) (CZ.map F.proj).F
    fun _ _ f g (h : LTheory.FactorsThrough F.cz.U (f - g)) ↦ hom_ext fun w v ↦
      (F.proj_map_eq_iff _ _).mpr (by simpa using (F.factorsThrough_cz_iff _).mp h w v)
  additive := ⟨by
    rintro _ _ ⟨f⟩ ⟨g⟩
    exact (CZ.map F.proj).F.map_add⟩
  map_star := by
    rintro _ _ ⟨f⟩
    exact (CZ.map F.proj).map_star f

@[simp] lemma czQuotHom_map_mk {X Y : A.cz} (f : X ⟶ Y) :
    F.czQuotHom.F.map ((CategoryTheory.Quotient.functor (LTheory.factorRel F.cz.U)).map f) =
      (CZ.map F.proj).F.map f := rfl

lemma czQuotHom_map_injective {X Y : F.cz.quot} {f g : X ⟶ Y}
    (h : F.czQuotHom.F.map f = F.czQuotHom.F.map g) : f = g := by
  rcases f with ⟨f⟩
  rcases g with ⟨g⟩
  refine (quot_map_eq_iff f g).mpr ((F.factorsThrough_cz_iff _).mpr fun w v ↦ ?_)
  have := congrArg (fun φ ↦ φ.1 w v) h
  exact (F.proj_map_eq_iff _ _).mp this

open Classical in

private def quotRep {X Y : F.quot} (g : X ⟶ Y) : X.as ⟶ Y.as := if g = 0 then 0 else Quot.out g

lemma proj_map_quotRep {X Y : F.quot} (g : X ⟶ Y) : F.proj.F.map (F.quotRep g) = g := by
  unfold quotRep
  split_ifs with h
  · rw [h, Functor.map_zero] <;> rfl
  · exact Quot.out_eq g

private def czQuotRep {X Y : F.quot.cz} (g : X ⟶ Y) :
    (⟨fun v ↦ (X.obj v).as⟩ : A.cz) ⟶ ⟨fun v ↦ (Y.obj v).as⟩ :=
  ⟨fun w v ↦ F.quotRep (g.1 w v), g.2.elim fun b hb ↦ ⟨b, fun w v h ↦ by
    change F.quotRep (g.1 w v) = 0
    rw [quotRep, if_pos (hb w v h)]⟩⟩

private def czQuotLift {X Y : F.quot.cz} (g : X ⟶ Y) :
    (⟨⟨fun v ↦ (X.obj v).as⟩⟩ : F.cz.quot) ⟶ ⟨⟨fun v ↦ (Y.obj v).as⟩⟩ :=
  (CategoryTheory.Quotient.functor _).map (F.czQuotRep g)

lemma czQuotHom_map_lift {X Y : F.quot.cz} (g : X ⟶ Y) : F.czQuotHom.F.map (F.czQuotLift g) = g :=
  hom_ext fun w v ↦ F.proj_map_quotRep (g.1 w v)

private def czQuotInvFunctor : CZ.Obj F.quot ⥤ LTheory.QuotCat F.cz.U where
  obj Y := ⟨⟨fun v ↦ (Y.obj v).as⟩⟩
  map g := F.czQuotLift g
  map_id Y := F.czQuotHom_map_injective (by
    erw [czQuotHom_map_lift, CategoryTheory.Functor.map_id]; rfl)
  map_comp f g := F.czQuotHom_map_injective (by
    erw [czQuotHom_map_lift, CategoryTheory.Functor.map_comp, czQuotHom_map_lift,
      czQuotHom_map_lift]; rfl)

@[simp] lemma czQuotInvFunctor_map : ∀ {A : HSFormal.LTheory.InvCat} (F : HSFormal.LTheory.KaroubiFiltration A) {X Y : HSFormal.LTheory.CZ.Obj F.quot} (g : X ⟶ Y), F.czQuotInvFunctor.map g = F.czQuotLift g := by intros; rfl
@[simp] lemma czQuotInvFunctor_obj_as_obj : ∀ {A : HSFormal.LTheory.InvCat} (F : HSFormal.LTheory.KaroubiFiltration A) (Y : HSFormal.LTheory.CZ.Obj F.quot) (v : ℤ), (F.czQuotInvFunctor.obj Y).as.obj v = (Y.obj v).as := by intros; rfl
protected def czQuotIso : F.cz.quot ≅ F.quot.cz where
  hom := F.czQuotHom
  inv :=
    { F := F.czQuotInvFunctor
      additive := ⟨F.czQuotHom_map_injective (by
        erw [czQuotInvFunctor_map, czQuotHom_map_lift, CategoryTheory.Functor.map_add,
          czQuotInvFunctor_map, czQuotInvFunctor_map, czQuotHom_map_lift, czQuotHom_map_lift]; rfl)⟩
      map_star g := F.czQuotHom_map_injective (by
        erw [czQuotInvFunctor_map, czQuotHom_map_lift, F.czQuotHom.map_star,
          czQuotInvFunctor_map, czQuotHom_map_lift]; rfl) }
  hom_inv_id := LTheory.InvCat.hom_ext <| CategoryTheory.Functor.ext (fun _ ↦ rfl) fun X Y f ↦ by
    erw [eqToHom_refl, eqToHom_refl, comp_id, id_comp]
    exact F.czQuotHom_map_injective (F.czQuotHom_map_lift _)
  inv_hom_id := LTheory.InvCat.hom_ext <| CategoryTheory.Functor.ext (fun _ ↦ rfl) fun X Y g ↦ by
    erw [eqToHom_refl, eqToHom_refl, comp_id, id_comp]
    exact F.czQuotHom_map_lift g

lemma czQuotIso_hom : F.czQuotIso.hom = F.czQuotHom := rfl

lemma proj_comp_czQuotIso_hom : F.cz.proj ≫ F.czQuotIso.hom = CZ.map F.proj := rfl

end KaroubiFiltration

namespace FiltrationHom

variable {A B C : LTheory.InvCat} {F : LTheory.KaroubiFiltration A} {F' : LTheory.KaroubiFiltration B}
  {F'' : LTheory.KaroubiFiltration C} (Φ : LTheory.FiltrationHom F F')

protected def cz : LTheory.FiltrationHom F.cz F'.cz := ⟨CZ.map Φ.toHom, fun _ h v ↦ Φ.map_mem _ (h v)⟩

@[simp] lemma cz_toHom : ∀ {A B : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} {F' : HSFormal.LTheory.KaroubiFiltration B} (Φ : HSFormal.LTheory.FiltrationHom F F'), Φ.cz.toHom = HSFormal.LTheory.CZ.map Φ.toHom := by intros; rfl
variable (F) in
@[simp] lemma cz_id : (LTheory.FiltrationHom.id F).cz = LTheory.FiltrationHom.id F.cz := rfl

@[simp] lemma cz_comp (Ψ : LTheory.FiltrationHom F' F'') : (Φ.comp Ψ).cz = Φ.cz.comp Ψ.cz := rfl

lemma cz_sub_comp_czSubIso : Φ.cz.sub ≫ F'.czSubIso.hom = F.czSubIso.hom ≫ CZ.map Φ.sub := rfl

lemma cz_quot_comp_czQuotIso :
    Φ.cz.quot ≫ F'.czQuotIso.hom = F.czQuotIso.hom ≫ CZ.map Φ.quot :=
  LTheory.InvCat.hom_ext (CategoryTheory.Quotient.lift_unique' _ _ _ rfl)

end FiltrationHom

namespace KaroubiFiltration

open CZ

variable {A B : LTheory.InvCat} (F : LTheory.KaroubiFiltration A) (V : ObjectProperty A) [LTheory.IsAdditiveSub V]
  [V.IsStableUnderRetracts]

private def czRestrictHom : LTheory.FiltrationHom (F.cz.restrict (indexwise V)) (F.restrict V).cz :=
  ⟨(CZ.subIso V).hom, fun _ h v ↦ h v⟩

private def czRestrictInv : LTheory.FiltrationHom (F.restrict V).cz (F.cz.restrict (indexwise V)) :=
  ⟨(CZ.subIso V).inv, fun _ h v ↦ h v⟩

lemma czRestrictHom_comp_inv :
    (F.czRestrictHom V).comp (F.czRestrictInv V) = LTheory.FiltrationHom.id _ := rfl

lemma czRestrictInv_comp_hom :
    (F.czRestrictInv V).comp (F.czRestrictHom V) = LTheory.FiltrationHom.id _ := rfl

lemma czRestrictHom_comp_restrictHom :
    (F.czRestrictHom V).comp (F.restrictHom V).cz = F.cz.restrictHom (indexwise V) := rfl

end KaroubiFiltration

namespace CZ

protected def mapIso {A B : LTheory.InvCat} (e : A ≅ B) : A.cz ≅ B.cz where
  hom := CZ.map e.hom
  inv := CZ.map e.inv
  hom_inv_id := by rw [← map_comp, e.hom_inv_id, map_id]
  inv_hom_id := by rw [← map_comp, e.inv_hom_id, map_id]

@[simp] lemma mapIso_hom : ∀ {A B : HSFormal.LTheory.InvCat} (e : A ≅ B), (HSFormal.LTheory.CZ.mapIso e).hom = HSFormal.LTheory.CZ.map e.hom := by intros; rfl
@[simp] lemma mapIso_inv : ∀ {A B : HSFormal.LTheory.InvCat} (e : A ≅ B), (HSFormal.LTheory.CZ.mapIso e).inv = HSFormal.LTheory.CZ.map e.inv := by intros; rfl
end CZ

namespace KaroubiFiltration

variable {A B C : LTheory.InvCat} (F : LTheory.KaroubiFiltration A)

protected abbrev czIter : ∀ k : ℕ, LTheory.KaroubiFiltration (A.czIter k)
  | 0 => F
  | k + 1 => (KaroubiFiltration.czIter k).cz

@[simp] lemma czIter_zero : F.czIter 0 = F := rfl

@[simp] lemma czIter_succ (k : ℕ) : F.czIter (k + 1) = (F.czIter k).cz := rfl

protected def czIterSubIso : ∀ k : ℕ, (F.czIter k).sub ≅ F.sub.czIter k
  | 0 => Iso.refl _
  | k + 1 => (F.czIter k).czSubIso ≪≫ CZ.mapIso (KaroubiFiltration.czIterSubIso k)

protected def czIterQuotIso : ∀ k : ℕ, (F.czIter k).quot ≅ F.quot.czIter k
  | 0 => Iso.refl _
  | k + 1 => (F.czIter k).czQuotIso ≪≫ CZ.mapIso (KaroubiFiltration.czIterQuotIso k)

lemma czIterSubIso_hom_comp_mapIter_incl :
    ∀ k : ℕ, (F.czIterSubIso k).hom ≫ CZ.mapIter k F.incl = (F.czIter k).incl
  | 0 => Category.id_comp _
  | k + 1 => by
    change ((F.czIter k).czSubIso.hom ≫ CZ.map (F.czIterSubIso k).hom) ≫
      CZ.map (CZ.mapIter k F.incl) = _
    rw [assoc, ← CZ.map_comp, czIterSubIso_hom_comp_mapIter_incl k]
    rfl

lemma proj_comp_czIterQuotIso_hom :
    ∀ k : ℕ, (F.czIter k).proj ≫ (F.czIterQuotIso k).hom = CZ.mapIter k F.proj
  | 0 => Category.comp_id _
  | k + 1 => by
    change (F.czIter k).cz.proj ≫ (F.czIter k).czQuotIso.hom ≫ CZ.map (F.czIterQuotIso k).hom = _
    rw [← assoc, proj_comp_czQuotIso_hom, ← CZ.map_comp, proj_comp_czIterQuotIso_hom k]

end KaroubiFiltration

namespace FiltrationHom

variable {A B C : LTheory.InvCat} {F : LTheory.KaroubiFiltration A} {F' : LTheory.KaroubiFiltration B}
  {F'' : LTheory.KaroubiFiltration C} (Φ : LTheory.FiltrationHom F F')

protected abbrev czIter : ∀ k : ℕ, LTheory.FiltrationHom (F.czIter k) (F'.czIter k)
  | 0 => Φ
  | k + 1 => (FiltrationHom.czIter k).cz

@[simp] lemma czIter_zero : Φ.czIter 0 = Φ := rfl

@[simp] lemma czIter_succ (k : ℕ) : Φ.czIter (k + 1) = (Φ.czIter k).cz := rfl

lemma czIter_toHom : ∀ k : ℕ, (Φ.czIter k).toHom = CZ.mapIter k Φ.toHom
  | 0 => rfl
  | k + 1 => congrArg CZ.map (czIter_toHom k)

variable (F) in
lemma czIter_id : ∀ k : ℕ, (LTheory.FiltrationHom.id F).czIter k = LTheory.FiltrationHom.id (F.czIter k)
  | 0 => rfl
  | k + 1 => by rw [czIter_succ, czIter_id k]; rfl

lemma czIter_comp (Ψ : LTheory.FiltrationHom F' F'') :
    ∀ k : ℕ, (Φ.comp Ψ).czIter k = (Φ.czIter k).comp (Ψ.czIter k)
  | 0 => rfl
  | k + 1 => by rw [czIter_succ, czIter_comp Ψ k]; rfl

lemma czIter_sub_comp_czIterSubIso : ∀ k : ℕ,
    (Φ.czIter k).sub ≫ (F'.czIterSubIso k).hom = (F.czIterSubIso k).hom ≫ CZ.mapIter k Φ.sub
  | 0 => by simp [LTheory.KaroubiFiltration.czIterSubIso, CZ.mapIter_zero]
  | k + 1 => by
    change (Φ.czIter k).cz.sub ≫ (F'.czIter k).czSubIso.hom ≫ CZ.map (F'.czIterSubIso k).hom =
      ((F.czIter k).czSubIso.hom ≫ CZ.map (F.czIterSubIso k).hom) ≫ CZ.map (CZ.mapIter k Φ.sub)
    rw [← assoc, cz_sub_comp_czSubIso, assoc, assoc, ← CZ.map_comp, ← CZ.map_comp,
      czIter_sub_comp_czIterSubIso k]

lemma czIter_quot_comp_czIterQuotIso : ∀ k : ℕ,
    (Φ.czIter k).quot ≫ (F'.czIterQuotIso k).hom = (F.czIterQuotIso k).hom ≫ CZ.mapIter k Φ.quot
  | 0 => by simp [LTheory.KaroubiFiltration.czIterQuotIso, CZ.mapIter_zero]
  | k + 1 => by
    change (Φ.czIter k).cz.quot ≫ (F'.czIter k).czQuotIso.hom ≫ CZ.map (F'.czIterQuotIso k).hom =
      ((F.czIter k).czQuotIso.hom ≫ CZ.map (F.czIterQuotIso k).hom) ≫ CZ.map (CZ.mapIter k Φ.quot)
    rw [← assoc, cz_quot_comp_czQuotIso, assoc, assoc, ← CZ.map_comp, ← CZ.map_comp,
      czIter_quot_comp_czIterQuotIso k]

end FiltrationHom

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.NegK
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive Idempotents

noncomputable section

universe v u

section KarStable

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasBinaryBiproducts V]

protected def KarStablyFree {M : V} (e : M ⟶ M) (F F' : V) : Prop :=
  ∃ (u : M ⊞ F ⟶ F') (v : F' ⟶ M ⊞ F), u ≫ v = biprod.map e (𝟙 F) ∧ v ≫ u = 𝟙 F'

protected def KarAbsorbs {M : V} (e : M ⟶ M) (F : V) : Prop :=
  LTheory.KarStablyFree e F F

end KarStable

protected def NegK (B : LTheory.InvCat) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ (M : B.czIter k) (e : M ⟶ M), e ≫ e = e →
    ∃ F : B.czIter k, LTheory.KarAbsorbs e F

protected def NegKStablyFree (B : LTheory.InvCat) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ (M : B.czIter k) (e : M ⟶ M), e ≫ e = e →
    ∃ F F' : B.czIter k, LTheory.KarStablyFree e F F'

lemma NegK.stablyFree {B : LTheory.InvCat} (h : LTheory.NegK B) : LTheory.NegKStablyFree B := fun k hk M e he ↦
  let ⟨F, hF⟩ := h k hk M e he
  ⟨F, F, hF⟩

section Karoubi

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasBinaryBiproducts V]
  [HasFiniteBiproducts V]

local instance : HasBinaryBiproducts (Karoubi V) := hasBinaryBiproducts_of_finite_biproducts _

private def karSumBicone (P : Karoubi V) (F : V) : BinaryBicone P ((toKaroubi V).obj F) where
  pt := ⟨P.X ⊞ F, biprod.map P.p (𝟙 F), by ext <;> simp⟩
  fst := ⟨biprod.fst ≫ P.p, by simp⟩
  snd := ⟨biprod.snd, by simp⟩
  inl := ⟨P.p ≫ biprod.inl, by simp⟩
  inr := ⟨biprod.inr, by simp⟩
  inl_fst := by ext; simp
  inl_snd := by ext; simp
  inr_fst := by ext; simp
  inr_snd := by ext; simp

@[simp] lemma karSumBicone_fst_f.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (P : CategoryTheory.Idempotents.Karoubi.{_lu0, _lu1} V) (F : V), Eq.{_lu0 + 1} (CategoryTheory.Idempotents.Karoubi.Hom.f.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.fst.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.karSumBicone.{_lu0, _lu1} P F))) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} CategoryTheory.Limits.biprod.fst.{_lu0, _lu1} (CategoryTheory.Idempotents.Karoubi.p.{_lu0, _lu1} P)) := by intros; rfl
@[simp] lemma karSumBicone_inl_f.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (P : CategoryTheory.Idempotents.Karoubi.{_lu0, _lu1} V) (F : V), Eq.{_lu0 + 1} (CategoryTheory.Idempotents.Karoubi.Hom.f.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.inl.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.karSumBicone.{_lu0, _lu1} P F))) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Idempotents.Karoubi.p.{_lu0, _lu1} P) CategoryTheory.Limits.biprod.inl.{_lu0, _lu1}) := by intros; rfl
@[simp] lemma karSumBicone_inr_f.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (P : CategoryTheory.Idempotents.Karoubi.{_lu0, _lu1} V) (F : V), Eq.{_lu0 + 1} (CategoryTheory.Idempotents.Karoubi.Hom.f.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.inr.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.karSumBicone.{_lu0, _lu1} P F))) CategoryTheory.Limits.biprod.inr.{_lu0, _lu1} := by intros; rfl
@[simp] lemma karSumBicone_pt_X.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (P : CategoryTheory.Idempotents.Karoubi.{_lu0, _lu1} V) (F : V), Eq.{_lu1 + 1} (CategoryTheory.Idempotents.Karoubi.X.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.pt.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.karSumBicone.{_lu0, _lu1} P F))) (CategoryTheory.Limits.biprod.{_lu0, _lu1} (CategoryTheory.Idempotents.Karoubi.X.{_lu0, _lu1} P) F) := by intros; rfl
@[simp] lemma karSumBicone_pt_p.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (P : CategoryTheory.Idempotents.Karoubi.{_lu0, _lu1} V) (F : V), Eq.{_lu0 + 1} (CategoryTheory.Idempotents.Karoubi.p.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.pt.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.karSumBicone.{_lu0, _lu1} P F))) (CategoryTheory.Limits.biprod.map.{_lu0, _lu1} (CategoryTheory.Idempotents.Karoubi.p.{_lu0, _lu1} P) (CategoryTheory.CategoryStruct.id.{_lu0, _lu1} F)) := by intros; rfl
@[simp] lemma karSumBicone_snd_f.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (P : CategoryTheory.Idempotents.Karoubi.{_lu0, _lu1} V) (F : V), Eq.{_lu0 + 1} (CategoryTheory.Idempotents.Karoubi.Hom.f.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.snd.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.karSumBicone.{_lu0, _lu1} P F))) CategoryTheory.Limits.biprod.snd.{_lu0, _lu1} := by intros; rfl
private def karSumBiconeIsBilimit (P : Karoubi V) (F : V) : (karSumBicone P F).IsBilimit :=
  isBinaryBilimitOfTotal _ (by
    ext
    change (biprod.fst ≫ P.p) ≫ P.p ≫ biprod.inl + biprod.snd ≫ biprod.inr =
      biprod.map P.p (𝟙 F)
    rw [Category.assoc, P.idem_assoc, biprod.map_eq, Category.id_comp]
    rfl)

theorem karStablyFree_iff (P : Karoubi V) (F F' : V) :
    LTheory.KarStablyFree P.p F F' ↔ Nonempty (P ⊞ (toKaroubi V).obj F ≅ (toKaroubi V).obj F') := by
  let i₀ := biprod.uniqueUpToIso _ _ (karSumBiconeIsBilimit P F)
  constructor
  · rintro ⟨u, v, huv, hvu⟩
    have hu : biprod.map P.p (𝟙 F) ≫ u = u := by rw [← huv, assoc, hvu, comp_id]
    have hv : v ≫ biprod.map P.p (𝟙 F) = v := by rw [← huv, ← assoc, hvu, id_comp]
    exact ⟨i₀.symm ≪≫
      { hom := ⟨u, by change biprod.map P.p (𝟙 F) ≫ u ≫ 𝟙 F' = u; rw [Category.comp_id, hu]⟩
        inv := ⟨v, by change 𝟙 F' ≫ v ≫ biprod.map P.p (𝟙 F) = v; rw [Category.id_comp, hv]⟩
        hom_inv_id := by ext; exact huv
        inv_hom_id := by ext; exact hvu }⟩
  · rintro ⟨i⟩
    let j := i₀ ≪≫ i
    refine ⟨j.hom.f, j.inv.f, ?_, ?_⟩
    · erw [← Karoubi.comp_f, j.hom_inv_id, Karoubi.id_f]; rfl
    · erw [← Karoubi.comp_f, j.inv_hom_id, Karoubi.id_f]; rfl

theorem negK_iff_karoubi (B : LTheory.InvCat) :
    LTheory.NegK B ↔ ∀ k : ℕ, 1 ≤ k → ∀ P : Karoubi (B.czIter k), ∃ F : B.czIter k,
      Nonempty (P ⊞ (toKaroubi _).obj F ≅ (toKaroubi _).obj F) := by
  constructor
  · intro h k hk P
    obtain ⟨F, hF⟩ := h k hk P.X P.p P.idem
    exact ⟨F, (karStablyFree_iff P F F).mp hF⟩
  · intro h k hk M e he
    obtain ⟨F, hF⟩ := h k hk ⟨M, e, he⟩
    exact ⟨F, (karStablyFree_iff ⟨M, e, he⟩ F F).mpr hF⟩

end Karoubi

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.BoundaryConstruction
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression
  homotopyCofiber

noncomputable section

universe v v' u u'

variable {V : Type u} [Category.{v} V] [Preadditive V] (J : Compression.StrictInvolution V) (N : ℤ)

protected structure SymComplex where
  C : ChainComplex V ℤ
  p : C ⟶ C
  p_idem : p ≫ p = p
  φ : Compression.dualComplex J N C ⟶ C
  φ_kar : Compression.dualHom J N p ≫ φ ≫ p = φ
  symm : LTheory.IsStrictSymm J N φ

namespace SymComplex

variable {J N} (X : LTheory.SymComplex J N)

@[simp] lemma p_idem_simp.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (self : HSFormal.LTheory.SymComplex.{_lu0, _lu1} J N), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymComplex.p.{_lu0, _lu1} self) (HSFormal.LTheory.SymComplex.p.{_lu0, _lu1} self)) (HSFormal.LTheory.SymComplex.p.{_lu0, _lu1} self) := @HSFormal.LTheory.SymComplex.p_idem.{_lu0, _lu1}
@[simp] lemma p_idem_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (self : HSFormal.LTheory.SymComplex.{_lu0, _lu1} J N) {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymComplex.C.{_lu0, _lu1} self) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymComplex.p.{_lu0, _lu1} self) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymComplex.p.{_lu0, _lu1} self) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymComplex.p.{_lu0, _lu1} self) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.SymComplex.p_idem.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e

@[simp]
lemma φ_comp_p : X.φ ≫ X.p = X.φ := by
  rw [← X.φ_kar]; simp

@[simp] lemma φ_comp_p_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (X : HSFormal.LTheory.SymComplex.{_lu0, _lu1} J N) {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymComplex.C.{_lu0, _lu1} X) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymComplex.φ.{_lu0, _lu1} X) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymComplex.p.{_lu0, _lu1} X) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymComplex.φ.{_lu0, _lu1} X) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.SymComplex.φ_comp_p.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma dualHom_p_comp_φ : Compression.dualHom J N X.p ≫ X.φ = X.φ := by
  conv_lhs => rw [← X.φ_kar]
  rw [← assoc, ← dualHom_comp, X.p_idem, X.φ_kar]

@[simp] lemma dualHom_p_comp_φ_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (X : HSFormal.LTheory.SymComplex.{_lu0, _lu1} J N) {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymComplex.C.{_lu0, _lu1} X) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J N (HSFormal.LTheory.SymComplex.p.{_lu0, _lu1} X)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymComplex.φ.{_lu0, _lu1} X) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymComplex.φ.{_lu0, _lu1} X) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.SymComplex.dualHom_p_comp_φ.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma comm : Compression.dualHom J N X.p ≫ X.φ = X.φ ≫ X.p := by simp

@[simp]
lemma star_p_f_comp_φ_f (k : ℤ) : J.star (X.p.f (N - k)) ≫ X.φ.f k = X.φ.f k := by
  rw [← dualHom_f, ← comp_f, X.dualHom_p_comp_φ]

@[simp] lemma star_p_f_comp_φ_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (X : HSFormal.LTheory.SymComplex.{_lu0, _lu1} J N) (k : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymComplex.C.{_lu0, _lu1} X) k) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.SymComplex.p.{_lu0, _lu1} X) (HSub.hSub.{0, 0, 0} N k))) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.SymComplex.φ.{_lu0, _lu1} X) k) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.SymComplex.φ.{_lu0, _lu1} X) k) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.SymComplex.star_p_f_comp_φ_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_p_f_idem (k : ℤ) : J.star (X.p.f k) ≫ J.star (X.p.f k) = J.star (X.p.f k) := by
  rw [← J.star_comp, ← comp_f, X.p_idem]

@[simp]
lemma φ_f_comp_p_f (k : ℤ) : X.φ.f k ≫ X.p.f k = X.φ.f k := by
  rw [← comp_f, X.φ_comp_p]

@[simp] lemma φ_f_comp_p_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (X : HSFormal.LTheory.SymComplex.{_lu0, _lu1} J N) (k : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymComplex.C.{_lu0, _lu1} X) k) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.SymComplex.φ.{_lu0, _lu1} X) k) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.SymComplex.p.{_lu0, _lu1} X) k) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.SymComplex.φ.{_lu0, _lu1} X) k) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.SymComplex.φ_f_comp_p_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma dualHom_p_idem : Compression.dualHom J N X.p ≫ Compression.dualHom J N X.p = Compression.dualHom J N X.p := by
  rw [← dualHom_comp, X.p_idem]

end SymComplex

protected def SymPoincare.toSymComplex {J : Compression.StrictInvolution V} {N : ℤ} (P : LTheory.SymPoincare J N) :
    LTheory.SymComplex J N :=
  ⟨P.C, P.p, P.p_idem, P.φ, P.φ_kar, P.symm⟩

@[simp] lemma SymPoincare.toSymComplex_C.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N), Eq.{(max _lu1 _lu0) + 1} (HSFormal.LTheory.SymComplex.C.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.toSymComplex.{_lu0, _lu1} P)) (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) := by intros; rfl
@[simp] lemma SymPoincare.toSymComplex_p.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N), Eq.{_lu0 + 1} (HSFormal.LTheory.SymComplex.p.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.toSymComplex.{_lu0, _lu1} P)) (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} P) := by intros; rfl
@[simp] lemma SymPoincare.toSymComplex_φ.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N), Eq.{_lu0 + 1} (HSFormal.LTheory.SymComplex.φ.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.toSymComplex.{_lu0, _lu1} P)) (HSFormal.LTheory.SymPoincare.φ.{_lu0, _lu1} P) := by intros; rfl
namespace BoundaryConstruction

variable {J N} in
lemma dualComplex_XIsoOfEq_hom (K : ChainComplex V ℤ) {a b : ℤ} (h : a = b) :
    ((Compression.dualComplex J N K).XIsoOfEq h).hom = (K.XIsoOfEq (by omega : N - a = N - b)).hom := by
  subst h; simp

variable {J} in
@[simp]
lemma star_XIsoOfEq_hom (K : ChainComplex V ℤ) {a b : ℤ} (h : a = b) :
    J.star (K.XIsoOfEq h).hom = (K.XIsoOfEq h.symm).hom := by
  subst h; simp

variable {J} in
@[simp]
lemma XIsoOfEq_hom_star_d (K : ChainComplex V ℤ) {b b' : ℤ} (h : b = b') (a : ℤ) :
    (K.XIsoOfEq h).hom ≫ J.star (K.d a b') = J.star (K.d a b) := by
  subst h; simp

@[simp]
lemma XIsoOfEq_comp_f_comp_XIsoOfEq {K L : ChainComplex V ℤ} (f : K ⟶ L) {n n' : ℤ} (h : n = n')
    (h' : n' = n) : (K.XIsoOfEq h).hom ≫ f.f n' ≫ (L.XIsoOfEq h').hom = f.f n := by
  subst h; simp

@[simp] lemma XIsoOfEq_comp_f_comp_XIsoOfEq_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {K L : ChainComplex.{_lu0, _lu1, 0} V ℤ} (f : Quiver.Hom.{_lu0, max _lu1 _lu0} K L) {n n' : ℤ} (h : Eq.{1} n n') (h' : Eq.{1} n' n) {Z : V} (h_1 : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} L n) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Iso.hom.{_lu0, _lu1} (HomologicalComplex.XIsoOfEq.{_lu0, _lu1, 0} K h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} f n') (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Iso.hom.{_lu0, _lu1} (HomologicalComplex.XIsoOfEq.{_lu0, _lu1, 0} L h')) h_1))) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} f n) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.BoundaryConstruction.XIsoOfEq_comp_f_comp_XIsoOfEq.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
section ConeStar

variable {J} [HasBinaryBiproducts V] {A B : ChainComplex V ℤ} (f : A ⟶ B)

@[simp]
lemma star_d_star_inrX (i j : ℤ) :
    J.star (homotopyCofiber.d f i j) ≫ J.star (inrX f i) =
      J.star (inrX f j) ≫ J.star (B.d i j) := by
  rw [← J.star_comp, ← J.star_comp, inrX_d]

@[simp] lemma star_d_star_inrX_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {A B : ChainComplex.{_lu0, _lu1, 0} V ℤ} (f : Quiver.Hom.{_lu0, max _lu1 _lu0} A B) (i j : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} B i) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.d.{_lu0, _lu1, 0} f i j)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.inrX.{_lu0, _lu1, 0} f i)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.inrX.{_lu0, _lu1, 0} f j)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.d.{_lu0, _lu1, 0} B i j)) h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.BoundaryConstruction.star_d_star_inrX.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_d_star_inlX (i j k : ℤ) (hij : (ComplexShape.down ℤ).Rel i j)
    (hjk : (ComplexShape.down ℤ).Rel j k) :
    J.star (homotopyCofiber.d f i j) ≫ J.star (inlX f j i hij) =
      -(J.star (inlX f k j hjk) ≫ J.star (A.d j k)) + J.star (inrX f j) ≫ J.star (f.f j) := by
  rw [← J.star_comp, inlX_d f i j k hij hjk, J.star_add, J.star_neg, J.star_comp, J.star_comp]

lemma star_d_star_inlX_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {A B : ChainComplex.{_lu0, _lu1, 0} V ℤ} (f : Quiver.Hom.{_lu0, max _lu1 _lu0} A B) (i j k : ℤ) (hij : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) i j) (hjk : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) j k) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} A j) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.d.{_lu0, _lu1, 0} f i j)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.inlX.{_lu0, _lu1, 0} f j i hij)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HAdd.hAdd.{_lu0, _lu0, _lu0} (Neg.neg.{_lu0} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.inlX.{_lu0, _lu1, 0} f k j hjk)) (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.d.{_lu0, _lu1, 0} A j k)))) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.inrX.{_lu0, _lu1, 0} f j)) (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} f j)))) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.BoundaryConstruction.star_d_star_inlX.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma eqToHom_desusp_fstX {a b : ℤ} (h : a = b) (k : ℤ) (hk : (ComplexShape.down ℤ).Rel (b + 1) k) :
    eqToHom (congrArg (LTheory.desusp (LTheory.cone f)).X h) ≫ fstX f (b + 1) k hk =
      fstX f (a + 1) k (by simp at hk ⊢; omega) := by
  subst h; simp

@[simp]
lemma eqToHom_desusp_sndX {a b : ℤ} (h : a = b) :
    eqToHom (congrArg (LTheory.desusp (LTheory.cone f)).X h) ≫ sndX f (b + 1) =
      sndX f (a + 1) ≫ (B.XIsoOfEq (by rw [h])).hom := by
  subst h; simp

@[simp]
lemma inlX_fstX_of_rel {a b c : ℤ} (h : (ComplexShape.down ℤ).Rel c a)
    (h' : (ComplexShape.down ℤ).Rel c b) :
    inlX f a c h ≫ fstX f c b h' = (A.XIsoOfEq (by simp at h h'; omega : a = b)).hom := by
  obtain rfl : b = a := by simp at h h'; omega
  simp

@[simp] lemma inlX_fstX_of_rel_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {A B : ChainComplex.{_lu0, _lu1, 0} V ℤ} (f : Quiver.Hom.{_lu0, max _lu1 _lu0} A B) {a b c : ℤ} (h : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) c a) (h' : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) c b) {Z : V} (h_1 : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} A b) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.homotopyCofiber.inlX.{_lu0, _lu1, 0} f a c h) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.homotopyCofiber.fstX.{_lu0, _lu1, 0} f c b h') h_1)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Iso.hom.{_lu0, _lu1} (HomologicalComplex.XIsoOfEq.{_lu0, _lu1, 0} A (Decidable.byContradiction fun (a_1 : ¬Eq.{1} a b) => HSFormal.LTheory.BoundaryConstruction.inlX_fstX_of_rel._proof_1 (Eq.mp.{0} (ComplexShape.down_Rel.{0} ℤ c a) h) (Eq.mp.{0} (ComplexShape.down_Rel.{0} ℤ c b) h') a_1))) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.BoundaryConstruction.inlX_fstX_of_rel.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
variable {B' D' : ChainComplex V ℤ} {j : A ⟶ B} {j' : D' ⟶ B'} {m : A ⟶ D'} {n : B ⟶ B'}
  (hmn : m ≫ j' = j ≫ n)

@[simp]
lemma star_fstX_star_coneMap (i k : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) :
    J.star (fstX j' i k hk) ≫ J.star ((LTheory.coneMap m n hmn).f i) =
      J.star (m.f k) ≫ J.star (fstX j i k hk) := by
  rw [← J.star_comp, ← J.star_comp, coneMap_f_fstX]

@[simp] lemma star_fstX_star_coneMap_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {A B B' D' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {j : Quiver.Hom.{_lu0, max _lu1 _lu0} A B} {j' : Quiver.Hom.{_lu0, max _lu1 _lu0} D' B'} {m : Quiver.Hom.{_lu0, max _lu1 _lu0} A D'} {n : Quiver.Hom.{_lu0, max _lu1 _lu0} B B'} (hmn : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} m j') (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} j n)) (i k : ℤ) (hk : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) i k) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.cone.{_lu0, _lu1} j) i) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.fstX.{_lu0, _lu1, 0} j' i k hk)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.coneMap.{_lu0, _lu1} m n hmn) i)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} m k)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.fstX.{_lu0, _lu1, 0} j i k hk)) h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14 _p15 _p16 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.BoundaryConstruction.star_fstX_star_coneMap.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14 _p15 _p16) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_sndX_star_coneMap (i : ℤ) :
    J.star (sndX j' i) ≫ J.star ((LTheory.coneMap m n hmn).f i) = J.star (n.f i) ≫ J.star (sndX j i) := by
  rw [← J.star_comp, ← J.star_comp, coneMap_f_sndX]

@[simp] lemma star_sndX_star_coneMap_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {A B B' D' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {j : Quiver.Hom.{_lu0, max _lu1 _lu0} A B} {j' : Quiver.Hom.{_lu0, max _lu1 _lu0} D' B'} {m : Quiver.Hom.{_lu0, max _lu1 _lu0} A D'} {n : Quiver.Hom.{_lu0, max _lu1 _lu0} B B'} (hmn : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} m j') (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} j n)) (i : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.cone.{_lu0, _lu1} j) i) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.sndX.{_lu0, _lu1, 0} j' i)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.coneMap.{_lu0, _lu1} m n hmn) i)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} n i)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.sndX.{_lu0, _lu1, 0} j i)) h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.BoundaryConstruction.star_sndX_star_coneMap.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
end ConeStar

end BoundaryConstruction

open BoundaryConstruction

variable {J N} in

lemma isPoincare_comp_of_isIso {C : ChainComplex V ℤ} {p : C ⟶ C} (hp : p ≫ p = p)
    (φ : Compression.dualComplex J N C ⟶ C) [IsIso φ] (h : Compression.dualHom J N p ≫ φ = φ ≫ p) :
    LTheory.IsPoincare J N p (φ ≫ p) := by
  have hp' : Compression.dualHom J N p ≫ Compression.dualHom J N p = Compression.dualHom J N p := by rw [← dualHom_comp, hp]
  have hi : p ≫ inv φ = inv φ ≫ Compression.dualHom J N p := by
    rw [← cancel_epi φ, IsIso.hom_inv_id_assoc, ← reassoc_of% h, IsIso.hom_inv_id, comp_id]
  refine ⟨p ≫ inv φ ≫ Compression.dualHom J N p, by simp [reassoc_of% hp, hp'], ⟨Homotopy.ofEq ?_⟩,
    ⟨Homotopy.ofEq ?_⟩⟩
  · simp [reassoc_of% h, hp]
  · rw [assoc, reassoc_of% hp, reassoc_of% hi, IsIso.hom_inv_id_assoc, hp']

namespace SymComplex

variable {J N} [HasBinaryBiproducts V] (X : LTheory.SymComplex J (N + 1))

protected abbrev bdC : ChainComplex V ℤ := LTheory.desusp (LTheory.cone X.φ)

protected abbrev bdP : X.bdC ⟶ X.bdC := LTheory.desuspMap (LTheory.coneMap (Compression.dualHom J (N + 1) X.p) X.p X.comm)

lemma bdP_idem : X.bdP ≫ X.bdP = X.bdP := by
  rw [← desuspMap_comp, coneMap_idem _ X.dualHom_p_idem X.p_idem]

private def swapF (r : ℤ) : (Compression.dualComplex J N X.bdC).X r ⟶ X.bdC.X r :=
  (r * N).negOnePow • (J.star (inlX X.φ (N - r) (N - r + 1) (down_rel_succ _)) ≫
      (X.C.XIsoOfEq (by omega : N + 1 - (N - r) = r + 1)).hom ≫ inrX X.φ (r + 1)) +
    (N + r).negOnePow • (J.star (inrX X.φ (N - r + 1)) ≫
      (X.C.XIsoOfEq (by omega : N - r + 1 = N + 1 - r)).hom ≫
        inlX X.φ r (r + 1) (down_rel_succ r))

lemma star_fstX_swapF (r b : ℤ) (h : (ComplexShape.down ℤ).Rel (N - r + 1) b) :
    J.star (fstX X.φ (N - r + 1) b h) ≫ X.swapF r = (r * N).negOnePow •
      ((X.C.XIsoOfEq (by simp at h; omega : N + 1 - b = r + 1)).hom ≫ inrX X.φ (r + 1)) := by
  obtain rfl : b = N - r := by simp at h; omega
  simp [swapF]

lemma star_fstX_swapF_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (X : HSFormal.LTheory.SymComplex.{_lu0, _lu1} J (HAdd.hAdd.{0, 0, 0} N 1)) (r b : ℤ) (h : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) (HAdd.hAdd.{0, 0, 0} (HSub.hSub.{0, 0, 0} N r) 1) b) {Z : V} (h_1 : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.cone.{_lu0, _lu1} (HSFormal.LTheory.SymComplex.φ.{_lu0, _lu1} X)) (HAdd.hAdd.{0, 0, 0} r 1)) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.fstX.{_lu0, _lu1, 0} (HSFormal.LTheory.SymComplex.φ.{_lu0, _lu1} X) (HAdd.hAdd.{0, 0, 0} (HSub.hSub.{0, 0, 0} N r) 1) b h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.SymComplex.swapF.{_lu0, _lu1} X r) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSMul.hSMul.{0, _lu0, _lu0} (HMul.hMul.{0, 0, 0} r N).negOnePow (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Iso.hom.{_lu0, _lu1} (HomologicalComplex.XIsoOfEq.{_lu0, _lu1, 0} (HSFormal.LTheory.SymComplex.C.{_lu0, _lu1} X) (Decidable.byContradiction fun (a : ¬Eq.{1} (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) b) (HAdd.hAdd.{0, 0, 0} r 1)) => HSFormal.LTheory.SymComplex.star_fstX_swapF._proof_1 r b (Eq.mp.{0} (Eq.trans.{1} (ComplexShape.down_Rel.{0} ℤ (HAdd.hAdd.{0, 0, 0} (HSub.hSub.{0, 0, 0} N r) 1) b) (add_left_inj._simp_1.{0} 1)) h) a))) (HomologicalComplex.homotopyCofiber.inrX.{_lu0, _lu1, 0} (HSFormal.LTheory.SymComplex.φ.{_lu0, _lu1} X) (HAdd.hAdd.{0, 0, 0} r 1)))) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.SymComplex.star_fstX_swapF.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_sndX_swapF (r : ℤ) :
    J.star (sndX X.φ (N - r + 1)) ≫ X.swapF r = (N + r).negOnePow •
      ((X.C.XIsoOfEq (by omega : N - r + 1 = N + 1 - r)).hom ≫
        inlX X.φ r (r + 1) (down_rel_succ r)) := by
  simp [swapF]

lemma star_sndX_swapF_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (X : HSFormal.LTheory.SymComplex.{_lu0, _lu1} J (HAdd.hAdd.{0, 0, 0} N 1)) (r : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.cone.{_lu0, _lu1} (HSFormal.LTheory.SymComplex.φ.{_lu0, _lu1} X)) (HAdd.hAdd.{0, 0, 0} r 1)) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.sndX.{_lu0, _lu1, 0} (HSFormal.LTheory.SymComplex.φ.{_lu0, _lu1} X) (HAdd.hAdd.{0, 0, 0} (HSub.hSub.{0, 0, 0} N r) 1))) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.SymComplex.swapF.{_lu0, _lu1} X r) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSMul.hSMul.{0, _lu0, _lu0} (HAdd.hAdd.{0, 0, 0} N r).negOnePow (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Iso.hom.{_lu0, _lu1} (HomologicalComplex.XIsoOfEq.{_lu0, _lu1, 0} (HSFormal.LTheory.SymComplex.C.{_lu0, _lu1} X) (Decidable.byContradiction fun (a : ¬Eq.{1} (HAdd.hAdd.{0, 0, 0} (HSub.hSub.{0, 0, 0} N r) 1) (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) r)) => HSFormal.LTheory.SymComplex.swapF._proof_2 r a))) (HomologicalComplex.homotopyCofiber.inlX.{_lu0, _lu1, 0} (HSFormal.LTheory.SymComplex.φ.{_lu0, _lu1} X) r (HAdd.hAdd.{0, 0, 0} r 1) (HSFormal.LTheory.down_rel_succ r)))) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.SymComplex.star_sndX_swapF.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma swapF_fstX (r c : ℤ) (h : (ComplexShape.down ℤ).Rel (r + 1) c) :
    X.swapF r ≫ fstX X.φ (r + 1) c h = (N + r).negOnePow •
      (J.star (inrX X.φ (N - r + 1)) ≫
        (X.C.XIsoOfEq (by simp at h; omega : N - r + 1 = N + 1 - c)).hom) := by
  obtain rfl : c = r := by simp at h; omega
  simp [swapF]

lemma swapF_fstX_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (X : HSFormal.LTheory.SymComplex.{_lu0, _lu1} J (HAdd.hAdd.{0, 0, 0} N 1)) (r c : ℤ) (h : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) (HAdd.hAdd.{0, 0, 0} r 1) c) {Z : V} (h_1 : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymComplex.C.{_lu0, _lu1} X) (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) c)) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.SymComplex.swapF.{_lu0, _lu1} X r) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.homotopyCofiber.fstX.{_lu0, _lu1, 0} (HSFormal.LTheory.SymComplex.φ.{_lu0, _lu1} X) (HAdd.hAdd.{0, 0, 0} r 1) c h) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSMul.hSMul.{0, _lu0, _lu0} (HAdd.hAdd.{0, 0, 0} N r).negOnePow (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.inrX.{_lu0, _lu1, 0} (HSFormal.LTheory.SymComplex.φ.{_lu0, _lu1} X) (HAdd.hAdd.{0, 0, 0} (HSub.hSub.{0, 0, 0} N r) 1))) (CategoryTheory.Iso.hom.{_lu0, _lu1} (HomologicalComplex.XIsoOfEq.{_lu0, _lu1, 0} (HSFormal.LTheory.SymComplex.C.{_lu0, _lu1} X) (Decidable.byContradiction fun (a : ¬Eq.{1} (HAdd.hAdd.{0, 0, 0} (HSub.hSub.{0, 0, 0} N r) 1) (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) c)) => HSFormal.LTheory.SymComplex.swapF_fstX._proof_1 r c (Eq.mp.{0} (Eq.trans.{1} (ComplexShape.down_Rel.{0} ℤ (HAdd.hAdd.{0, 0, 0} r 1) c) (add_left_inj._simp_1.{0} 1)) h) a))))) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.SymComplex.swapF_fstX.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma swapF_sndX (r b : ℤ) (h : (ComplexShape.down ℤ).Rel (N - r + 1) b) :
    X.swapF r ≫ sndX X.φ (r + 1) = (r * N).negOnePow •
      (J.star (inlX X.φ b (N - r + 1) h) ≫
        (X.C.XIsoOfEq (by simp at h; omega : N + 1 - b = r + 1)).hom) := by
  obtain rfl : b = N - r := by simp at h; omega
  simp [swapF]

lemma swapF_sndX_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (X : HSFormal.LTheory.SymComplex.{_lu0, _lu1} J (HAdd.hAdd.{0, 0, 0} N 1)) (r b : ℤ) (h : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) (HAdd.hAdd.{0, 0, 0} (HSub.hSub.{0, 0, 0} N r) 1) b) {Z : V} (h_1 : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymComplex.C.{_lu0, _lu1} X) (HAdd.hAdd.{0, 0, 0} r 1)) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.SymComplex.swapF.{_lu0, _lu1} X r) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.homotopyCofiber.sndX.{_lu0, _lu1, 0} (HSFormal.LTheory.SymComplex.φ.{_lu0, _lu1} X) (HAdd.hAdd.{0, 0, 0} r 1)) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSMul.hSMul.{0, _lu0, _lu0} (HMul.hMul.{0, 0, 0} r N).negOnePow (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.inlX.{_lu0, _lu1, 0} (HSFormal.LTheory.SymComplex.φ.{_lu0, _lu1} X) b (HAdd.hAdd.{0, 0, 0} (HSub.hSub.{0, 0, 0} N r) 1) h)) (CategoryTheory.Iso.hom.{_lu0, _lu1} (HomologicalComplex.XIsoOfEq.{_lu0, _lu1, 0} (HSFormal.LTheory.SymComplex.C.{_lu0, _lu1} X) (Decidable.byContradiction fun (a : ¬Eq.{1} (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) b) (HAdd.hAdd.{0, 0, 0} r 1)) => HSFormal.LTheory.SymComplex.star_fstX_swapF._proof_1 r b (Eq.mp.{0} (Eq.trans.{1} (ComplexShape.down_Rel.{0} ℤ (HAdd.hAdd.{0, 0, 0} (HSub.hSub.{0, 0, 0} N r) 1) b) (add_left_inj._simp_1.{0} 1)) h) a))))) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.SymComplex.swapF_sndX.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
omit [HasBinaryBiproducts V] in

lemma star_φ_f_XIsoOfEq (a s : ℤ) (h : N + 1 - a = s) :
    J.star (X.φ.f a) ≫ (X.C.XIsoOfEq h).hom = (s * (N + 1 - s)).negOnePow •
      ((X.C.XIsoOfEq (by omega : a = N + 1 - s)).hom ≫ X.φ.f s) := by
  have hs := congrArg (fun f ↦ f.f s) X.symm
  simp only [transposeHom_f] at hs
  obtain rfl : a = N + 1 - s := by omega
  rw [← hs]
  simp [smul_smul, XIsoOfEq]

lemma star_φ_f_XIsoOfEq_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (X : HSFormal.LTheory.SymComplex.{_lu0, _lu1} J (HAdd.hAdd.{0, 0, 0} N 1)) (a s : ℤ) (h : Eq.{1} (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) a) s) {Z : V} (h_1 : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymComplex.C.{_lu0, _lu1} X) s) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.SymComplex.φ.{_lu0, _lu1} X) a)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Iso.hom.{_lu0, _lu1} (HomologicalComplex.XIsoOfEq.{_lu0, _lu1, 0} (HSFormal.LTheory.SymComplex.C.{_lu0, _lu1} X) h)) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSMul.hSMul.{0, _lu0, _lu0} (HMul.hMul.{0, 0, 0} s (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) s)).negOnePow (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Iso.hom.{_lu0, _lu1} (HomologicalComplex.XIsoOfEq.{_lu0, _lu1, 0} (HSFormal.LTheory.SymComplex.C.{_lu0, _lu1} X) (Decidable.byContradiction fun (a_1 : ¬Eq.{1} a (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) s)) => HSFormal.LTheory.SymComplex.star_φ_f_XIsoOfEq._proof_1 a s h a_1))) (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.SymComplex.φ.{_lu0, _lu1} X) s))) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.SymComplex.star_φ_f_XIsoOfEq.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_swapF (r : ℤ) :
    J.star (X.swapF r) = (r * N).negOnePow • (J.star (inrX X.φ (r + 1)) ≫
      (X.C.XIsoOfEq (by omega : r + 1 = N + 1 - (N - r))).hom ≫
        inlX X.φ (N - r) (N - r + 1) (down_rel_succ _)) +
    (N + r).negOnePow • (J.star (inlX X.φ r (r + 1) (down_rel_succ r)) ≫
      (X.C.XIsoOfEq (by omega : N + 1 - r = N - r + 1)).hom ≫ inrX X.φ (N - r + 1)) := by
  simp [swapF, J.star_add, J.star_comp, star_XIsoOfEq_hom]

protected def bdSwap : Compression.dualComplex J N X.bdC ⟶ X.bdC where
  f := X.swapF
  comm' r r' h := by
    obtain rfl : r = r' + 1 := by simp at h; omega
    apply ext_to_X X.φ (r' + 1) r' (down_rel_succ r')
    · simp [d_fstX X.φ (r' + 1 + 1) (r' + 1) r' (down_rel_succ _) (down_rel_succ _), swapF_fstX,
        swapF_fstX_assoc, star_d_XIsoOfEq]
      simp only [smul_smul, ← Units.neg_smul]
      congr 1
      (simp only [← Int.negOnePow_add, ← Int.negOnePow_succ, neg_neg]; rw [Int.negOnePow_eq_iff]; simp [parity_simps, ← Int.not_even_iff_odd]; try tauto)
    · simp [d_sndX X.φ (r' + 1 + 1) (r' + 1) (down_rel_succ _), swapF_fstX_assoc,
        swapF_sndX_assoc X (r' + 1) (N - (r' + 1)) (down_rel_succ _),
        swapF_sndX X r' (N - (r' + 1) + 1) (by simp; omega),
        star_d_star_inlX_assoc X.φ (N - r' + 1) (N - (r' + 1) + 1) (N - (r' + 1)) (by simp; omega)
          (down_rel_succ _), star_φ_f_XIsoOfEq, smul_smul]
      simp only [← Units.neg_smul]
      refine Eq.trans (add_comm _ _) ?_
      congr 1 <;> congr 1 <;> (simp only [← Int.negOnePow_add, ← Int.negOnePow_succ, neg_neg]; rw [Int.negOnePow_eq_iff]; simp [parity_simps, ← Int.not_even_iff_odd]; try tauto)

@[simp]
lemma bdSwap_f (r : ℤ) : X.bdSwap.f r = X.swapF r := rfl

lemma bdSwap_symm : LTheory.IsStrictSymm J N X.bdSwap := by
  ext r
  apply ext_to_X X.φ (r + 1) r (down_rel_succ r)
  · apply LTheory.cone.ext_star (J := J) X.φ (N - r + 1) (N - r) (down_rel_succ _)
    · simp [transposeHom_f, swapF_fstX, star_swapF]
    · simp [transposeHom_f, swapF_fstX, star_swapF, smul_smul]
      simp only [XIsoOfEq, eqToIso.hom, eqToHom_trans]
      congr 1
      (simp only [← Int.negOnePow_add, ← Int.negOnePow_succ, neg_neg]; rw [Int.negOnePow_eq_iff]; simp [parity_simps, ← Int.not_even_iff_odd]; try tauto)
  · apply LTheory.cone.ext_star (J := J) X.φ (N - r + 1) (N - r) (down_rel_succ _)
    · simp [transposeHom_f, swapF_sndX X r (N - r) (down_rel_succ _), star_swapF, smul_smul]
      simp only [XIsoOfEq, eqToIso.hom, eqToHom_trans]
      congr 1
      (simp only [← Int.negOnePow_add, ← Int.negOnePow_succ, neg_neg]; rw [Int.negOnePow_eq_iff]; simp [parity_simps, ← Int.not_even_iff_odd]; try tauto)
    · simp [transposeHom_f, swapF_sndX X r (N - r) (down_rel_succ _), star_swapF]

lemma dualHom_bdP_comp_bdSwap : Compression.dualHom J N X.bdP ≫ X.bdSwap = X.bdSwap ≫ X.bdP := by
  ext r
  apply ext_to_X X.φ (r + 1) r (down_rel_succ r) <;>
    apply LTheory.cone.ext_star (J := J) X.φ (N - r + 1) (N - r) (down_rel_succ _)
  · simp [star_fstX_swapF_assoc, swapF_fstX]
  · simp [star_sndX_swapF_assoc, swapF_fstX, star_f_XIsoOfEq]
  · simp [star_fstX_swapF_assoc, swapF_sndX X r (N - r) (down_rel_succ _), XIsoOfEq_hom_naturality]
  · simp [star_sndX_swapF_assoc, swapF_sndX X r (N - r) (down_rel_succ _)]

private def swapInvF (r : ℤ) : X.bdC.X r ⟶ (Compression.dualComplex J N X.bdC).X r :=
  (r * N).negOnePow • (sndX X.φ (r + 1) ≫
      (X.C.XIsoOfEq (by omega : r + 1 = N + 1 - (N - r))).hom ≫
        J.star (fstX X.φ (N - r + 1) (N - r) (down_rel_succ _))) +
    (N + r).negOnePow • (fstX X.φ (r + 1) r (down_rel_succ r) ≫
      (X.C.XIsoOfEq (by omega : N + 1 - r = N - r + 1)).hom ≫ J.star (sndX X.φ (N - r + 1)))

protected instance : IsIso X.bdSwap := by
  have (r : ℤ) : IsIso (X.bdSwap.f r) := by
    refine ⟨X.swapInvF r, ?_, ?_⟩
    · apply LTheory.cone.ext_star (J := J) X.φ (N - r + 1) (N - r) (down_rel_succ _)
      · simp [star_fstX_swapF_assoc, swapInvF, smul_smul]
      · simp [star_sndX_swapF_assoc, swapInvF, smul_smul]
    · apply ext_to_X X.φ (r + 1) r (down_rel_succ r)
      · simp [swapF_fstX, swapInvF, smul_smul]
      · simp [swapF_sndX X r (N - r) (down_rel_succ _), swapInvF, smul_smul]
  exact Hom.isIso_of_components _

protected def bdφ : Compression.dualComplex J N X.bdC ⟶ X.bdC := X.bdSwap ≫ X.bdP

lemma bdφ_kar : Compression.dualHom J N X.bdP ≫ X.bdφ ≫ X.bdP = X.bdφ := by
  rw [SymComplex.bdφ, assoc, reassoc_of% X.dualHom_bdP_comp_bdSwap, X.bdP_idem, X.bdP_idem]

lemma bdφ_symm : LTheory.IsStrictSymm J N X.bdφ := by
  have h := transposeHom_comp (J := J) (N := N) (𝟙 X.bdC) X.bdSwap X.bdP
  simp only [dualHom_id, id_comp, comp_id] at h
  rw [LTheory.IsStrictSymm, SymComplex.bdφ, h, X.bdSwap_symm, X.dualHom_bdP_comp_bdSwap]

lemma bdφ_poincare : LTheory.IsPoincare J N X.bdP X.bdφ :=
  isPoincare_comp_of_isIso X.bdP_idem X.bdSwap X.dualHom_bdP_comp_bdSwap

lemma bdP_comp_coneFst : X.bdP ≫ LTheory.coneFst X.φ = LTheory.coneFst X.φ ≫ Compression.dualHom J (N + 1) X.p := by
  ext n; simp

lemma bdP_comp_coneFst_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (X : HSFormal.LTheory.SymComplex.{_lu0, _lu1} J (HAdd.hAdd.{0, 0, 0} N 1)) {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualComplex.{_lu1, _lu0} J (HAdd.hAdd.{0, 0, 0} N 1) (HSFormal.LTheory.SymComplex.C.{_lu0, _lu1} X)) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymComplex.bdP.{_lu0, _lu1} X) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.coneFst.{_lu0, _lu1} (HSFormal.LTheory.SymComplex.φ.{_lu0, _lu1} X)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.coneFst.{_lu0, _lu1} (HSFormal.LTheory.SymComplex.φ.{_lu0, _lu1} X)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J (HAdd.hAdd.{0, 0, 0} N 1) (HSFormal.LTheory.SymComplex.p.{_lu0, _lu1} X)) h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.SymComplex.bdP_comp_coneFst.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma dualHom_coneFst_comp_bdSwap_comp_coneFst :
    Compression.dualHom J N (LTheory.coneFst X.φ) ≫ X.bdSwap ≫ LTheory.coneFst X.φ = 0 := by
  ext r
  simp [star_fstX_swapF_assoc]

protected def bdJ : X.bdC ⟶ Compression.dualComplex J (N + 1) X.C := LTheory.coneFst X.φ ≫ Compression.dualHom J (N + 1) X.p

@[simp]
lemma bdJ_f (n : ℤ) :
    X.bdJ.f n = fstX X.φ (n + 1) n (down_rel_succ n) ≫ (Compression.dualHom J (N + 1) X.p).f n := rfl

lemma bdJ_kar : X.bdP ≫ X.bdJ ≫ Compression.dualHom J (N + 1) X.p = X.bdJ := by
  simp [SymComplex.bdJ, X.bdP_comp_coneFst_assoc]

lemma bdJ_rel : Compression.dualHom J N X.bdJ ≫ X.bdφ ≫ X.bdJ = 0 := by
  rw [SymComplex.bdJ, SymComplex.bdφ, dualHom_comp]
  simp only [assoc, X.bdP_comp_coneFst_assoc,
    reassoc_of% X.dualHom_coneFst_comp_bdSwap_comp_coneFst, zero_comp, comp_zero]

protected def bdRel : Homotopy (Compression.dualHom J N X.bdJ ≫ X.bdφ ≫ X.bdJ) 0 := Homotopy.ofEq X.bdJ_rel

protected def coneι : X.C ⟶ LTheory.cone X.bdJ where
  f s := (X.C.XIsoOfEq (by omega : s = s - 1 + 1)).hom ≫ inrX X.φ (s - 1 + 1) ≫
    inlX X.bdJ (s - 1) s (down_rel_pred s)
  comm' s s' h := by
    obtain rfl : s' = s - 1 := by simp at h; omega
    apply ext_to_X X.bdJ (s - 1) (s - 1 - 1) (down_rel_pred _)
    · simp [inlX_d_assoc X.bdJ s (s - 1) (s - 1 - 1) (down_rel_pred s) (down_rel_pred _)]
    · simp [d_sndX X.bdJ s (s - 1) (down_rel_pred s)]

protected def coneπ : LTheory.cone X.bdJ ⟶ X.C where
  f s := fstX X.bdJ s (s - 1) (down_rel_pred s) ≫ sndX X.φ (s - 1 + 1) ≫
      (X.C.XIsoOfEq (by omega : s - 1 + 1 = s)).hom - sndX X.bdJ s ≫ X.φ.f s
  comm' s s' h := by
    obtain rfl : s' = s - 1 := by simp at h; omega
    apply ext_from_X X.bdJ (s - 1) s (down_rel_pred s)
    · apply ext_from_X X.φ (s - 1) (s - 1 + 1) (down_rel_succ _)
      · simp [inlX_d_assoc X.bdJ s (s - 1) (s - 1 - 1) (down_rel_pred s) (down_rel_pred _),
          d_sndX_assoc X.φ (s - 1 + 1) (s - 1 - 1 + 1) (by simp)]
      · simp [inlX_d_assoc X.bdJ s (s - 1) (s - 1 - 1) (down_rel_pred s) (down_rel_pred _),
          d_sndX_assoc X.φ (s - 1 + 1) (s - 1 - 1 + 1) (by simp)]
    · simp

@[simp]
lemma coneι_f (s : ℤ) : X.coneι.f s = (X.C.XIsoOfEq (by omega : s = s - 1 + 1)).hom ≫
    inrX X.φ (s - 1 + 1) ≫ inlX X.bdJ (s - 1) s (down_rel_pred s) := rfl

@[simp]
lemma coneπ_f (s : ℤ) : X.coneπ.f s = fstX X.bdJ s (s - 1) (down_rel_pred s) ≫
    sndX X.φ (s - 1 + 1) ≫ (X.C.XIsoOfEq (by omega : s - 1 + 1 = s)).hom -
      sndX X.bdJ s ≫ X.φ.f s := rfl

@[simp]
lemma coneι_coneπ : X.coneι ≫ X.coneπ = 𝟙 X.C := by
  ext s; simp

@[simp] lemma coneι_coneπ_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (X : HSFormal.LTheory.SymComplex.{_lu0, _lu1} J (HAdd.hAdd.{0, 0, 0} N 1)) {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymComplex.C.{_lu0, _lu1} X) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymComplex.coneι.{_lu0, _lu1} X) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymComplex.coneπ.{_lu0, _lu1} X) h)) h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.SymComplex.coneι_coneπ.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma bdP_comp_bdJ : X.bdP ≫ X.bdJ = X.bdJ ≫ Compression.dualHom J (N + 1) X.p := by
  simp [SymComplex.bdJ, X.bdP_comp_coneFst_assoc]

protected abbrev coneIdem : LTheory.cone X.bdJ ⟶ LTheory.cone X.bdJ := LTheory.coneMap X.bdP (Compression.dualHom J (N + 1) X.p) X.bdP_comp_bdJ

lemma coneIdem_comp_coneπ : X.coneIdem ≫ X.coneπ = X.coneπ ≫ X.p := by
  ext n
  apply ext_from_X X.bdJ (n - 1) n (down_rel_pred n)
  · apply ext_from_X X.φ (n - 1) (n - 1 + 1) (down_rel_succ _) <;>
      simp [XIsoOfEq_hom_naturality]
  · simp

protected def coneHomotopy : Homotopy X.coneIdem (X.coneIdem ≫ X.coneπ ≫ X.coneι) :=
  LTheory.homotopyCongr ((Homotopy.nullHomotopy' (C := LTheory.cone X.bdJ) (D := LTheory.cone X.bdJ) fun a b h ↦
    sndX X.bdJ a ≫ inlX X.φ a (a + 1) (down_rel_succ a) ≫ inlX X.bdJ a b h).add
      (Homotopy.refl (X.coneIdem ≫ X.coneπ ≫ X.coneι))) (by
    ext n
    rw [add_f_apply, Homotopy.nullHomotopicMap'_f (down_rel_succ n) (down_rel_pred n)]
    have h₁ := d_sndX X.bdJ n (n - 1) (down_rel_pred n)
    have h₂ := inlX_d X.bdJ (n + 1) n (n - 1) (down_rel_succ n) (down_rel_pred n)
    have h₃ := d_fstX X.φ (n + 1) (n - 1 + 1) (n - 1) (by simp) (down_rel_succ _)
    have h₄ := d_sndX X.φ (n + 1) (n - 1 + 1) (by simp)
    apply ext_from_X X.bdJ (n - 1) n (down_rel_pred n)
    · apply ext_from_X X.φ (n - 1) (n - 1 + 1) (down_rel_succ _) <;>
        apply ext_to_X X.bdJ n (n - 1) (down_rel_pred n) <;>
        (try apply ext_to_X X.φ (n - 1 + 1) (n - 1) (down_rel_succ _)) <;>
        simp [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, reassoc_of% h₄,
          XIsoOfEq_hom_naturality]
    · apply ext_to_X X.bdJ n (n - 1) (down_rel_pred n) <;>
        (try apply ext_to_X X.φ (n - 1 + 1) (n - 1) (down_rel_succ _)) <;>
        simp [h₁, h₂, h₃, h₄, reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, reassoc_of% h₄,
          XIsoOfEq_hom_naturality, dualComplex_XIsoOfEq_hom]) (zero_add _)

@[simp]
lemma relTop_bdRel (r : ℤ) : LTheory.relTop X.bdRel r = 0 := by
  simp [LTheory.relTop, SymComplex.bdRel, Homotopy.ofEq]

lemma star_fstX_star_coneι (s k : ℤ) (h : (ComplexShape.down ℤ).Rel s k) :
    J.star (fstX X.bdJ s k h) ≫ J.star (X.coneι.f s) =
      J.star (inrX X.φ (k + 1)) ≫ (X.C.XIsoOfEq (by simp at h; omega : k + 1 = s)).hom := by
  obtain rfl : k = s - 1 := by simp at h; omega
  simp [← J.star_comp]
  simp [J.star_comp]

lemma star_fstX_star_coneι_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (X : HSFormal.LTheory.SymComplex.{_lu0, _lu1} J (HAdd.hAdd.{0, 0, 0} N 1)) (s k : ℤ) (h : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) s k) {Z : V} (h_1 : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymComplex.C.{_lu0, _lu1} X) s) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.fstX.{_lu0, _lu1, 0} (HSFormal.LTheory.SymComplex.bdJ.{_lu0, _lu1} X) s k h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.SymComplex.coneι.{_lu0, _lu1} X) s)) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.inrX.{_lu0, _lu1, 0} (HSFormal.LTheory.SymComplex.φ.{_lu0, _lu1} X) (HAdd.hAdd.{0, 0, 0} k 1))) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Iso.hom.{_lu0, _lu1} (HomologicalComplex.XIsoOfEq.{_lu0, _lu1, 0} (HSFormal.LTheory.SymComplex.C.{_lu0, _lu1} X) (Eq.mp.{0} (ComplexShape.down_Rel.{0} ℤ s k) h))) h_1)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.SymComplex.star_fstX_star_coneι.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_sndX_star_coneι (s : ℤ) : J.star (sndX X.bdJ s) ≫ J.star (X.coneι.f s) = 0 := by
  simp [← J.star_comp]

lemma star_sndX_star_coneι_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (X : HSFormal.LTheory.SymComplex.{_lu0, _lu1} J (HAdd.hAdd.{0, 0, 0} N 1)) (s : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymComplex.C.{_lu0, _lu1} X) s) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.sndX.{_lu0, _lu1, 0} (HSFormal.LTheory.SymComplex.bdJ.{_lu0, _lu1} X) s)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.SymComplex.coneι.{_lu0, _lu1} X) s)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} 0 h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.SymComplex.star_sndX_star_coneι.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma relDuality_bdRel :
    LTheory.relDuality X.bdRel = (N + 1).negOnePow • Compression.dualHom J (N + 1) (X.p ≫ X.coneι) := by
  ext r
  apply LTheory.cone.ext_star (J := J) X.bdJ (N + 1 - r) (N - r) (down_rel_sub N r)
  · erw [relDuality_f]; simp [-coneι_f, SymComplex.bdφ, swapF_fstX_assoc, star_fstX_star_coneι_assoc, smul_smul]
    congr 1
    (simp only [← Int.negOnePow_add, ← Int.negOnePow_succ, neg_neg]; rw [Int.negOnePow_eq_iff]; simp [parity_simps, ← Int.not_even_iff_odd]; try tauto)
  · erw [relDuality_f]; simp [-coneι_f, SymComplex.bdφ, star_sndX_star_coneι_assoc, SymComplex.bdRel, LTheory.relTop, Homotopy.ofEq]

theorem isKarEquiv_relDuality :
    LTheory.IsKarEquiv (Compression.dualHom J (N + 1) X.coneIdem) (Compression.dualHom J (N + 1) X.p) (LTheory.relDuality X.bdRel) := by
  rw [relDuality_bdRel]
  suffices h : LTheory.IsKarEquiv (Compression.dualHom J (N + 1) X.coneIdem) (Compression.dualHom J (N + 1) X.p)
      (Compression.dualHom J (N + 1) (X.p ≫ X.coneι)) by
    rcases Int.units_eq_one_or (N + 1).negOnePow with e | e <;> rw [e]
    · simpa using h
    · simpa using h.neg
  refine ⟨Compression.dualHom J (N + 1) (X.coneπ ≫ X.p), ?_, ⟨Homotopy.ofEq ?_⟩, ⟨LTheory.homotopyCongr
    (Compression.dualHomotopy J (N + 1) X.coneHomotopy.symm) ?_ rfl⟩⟩
  · simp only [← dualHom_comp, assoc, reassoc_of% X.coneIdem_comp_coneπ, X.p_idem]
  · simp only [← dualHom_comp, assoc, X.coneι_coneπ_assoc, X.p_idem]
  · simp only [← dualHom_comp, assoc, reassoc_of% X.coneIdem_comp_coneπ, X.p_idem_assoc]

lemma bdP_support (h : LTheory.SupportedIn X.p 1 (N + 1)) : LTheory.SupportedIn X.bdP 0 N := by
  intro r hr
  rw [desuspMap_f, coneMap_f _ (r + 1) r (down_rel_succ r)]
  simp [h (r + 1) (by omega), h (N + 1 - r) (by omega)]

@[simp]
lemma star_fstX_bdφ_f_fstX (r : ℤ) :
    J.star (fstX X.φ (N - r + 1) (N - r) (down_rel_succ _)) ≫ X.bdφ.f r ≫
      fstX X.φ (r + 1) r (down_rel_succ r) = 0 := by
  simp [SymComplex.bdφ, star_fstX_swapF_assoc]

@[simp]
lemma star_fstX_bdφ_f_sndX (r : ℤ) :
    J.star (fstX X.φ (N - r + 1) (N - r) (down_rel_succ _)) ≫ X.bdφ.f r ≫ sndX X.φ (r + 1) =
      (r * N).negOnePow • ((X.C.XIsoOfEq (by omega : N + 1 - (N - r) = r + 1)).hom ≫
        X.p.f (r + 1)) := by
  simp [SymComplex.bdφ, star_fstX_swapF_assoc]

@[simp]
lemma star_sndX_bdφ_f_fstX (r : ℤ) :
    J.star (sndX X.φ (N - r + 1)) ≫ X.bdφ.f r ≫ fstX X.φ (r + 1) r (down_rel_succ r) =
      (N + r).negOnePow • ((X.C.XIsoOfEq (by omega : N - r + 1 = N + 1 - r)).hom ≫
        J.star (X.p.f (N + 1 - r))) := by
  simp [SymComplex.bdφ, star_sndX_swapF_assoc]

@[simp]
lemma star_sndX_bdφ_f_sndX (r : ℤ) :
    J.star (sndX X.φ (N - r + 1)) ≫ X.bdφ.f r ≫ sndX X.φ (r + 1) = 0 := by
  simp [SymComplex.bdφ, star_sndX_swapF_assoc]

protected def boundary (h : LTheory.SupportedIn X.p 1 (N + 1)) : LTheory.SymPoincare J N where
  C := X.bdC
  p := X.bdP
  p_idem := X.bdP_idem
  support := X.bdP_support h
  φ := X.bdφ
  φ_kar := X.bdφ_kar
  symm := X.bdφ_symm
  poincare := X.bdφ_poincare

@[simp] lemma boundary_C_X.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (X : HSFormal.LTheory.SymComplex.{_lu0, _lu1} J (HAdd.hAdd.{0, 0, 0} N 1)) (h : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} (HSFormal.LTheory.SymComplex.p.{_lu0, _lu1} X) 1 (HAdd.hAdd.{0, 0, 0} N 1)) (n : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} (HSFormal.LTheory.SymComplex.boundary.{_lu0, _lu1} X h)) n) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.cone.{_lu0, _lu1} (HSFormal.LTheory.SymComplex.φ.{_lu0, _lu1} X)) (HAdd.hAdd.{0, 0, 0} n 1)) := by intros; rfl
@[simp] lemma boundary_C_d.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (X : HSFormal.LTheory.SymComplex.{_lu0, _lu1} J (HAdd.hAdd.{0, 0, 0} N 1)) (h : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} (HSFormal.LTheory.SymComplex.p.{_lu0, _lu1} X) 1 (HAdd.hAdd.{0, 0, 0} N 1)) (n n' : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.d.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} (HSFormal.LTheory.SymComplex.boundary.{_lu0, _lu1} X h)) n n') (Neg.neg.{_lu0} (HomologicalComplex.d.{_lu0, _lu1, 0} (HSFormal.LTheory.cone.{_lu0, _lu1} (HSFormal.LTheory.SymComplex.φ.{_lu0, _lu1} X)) (HAdd.hAdd.{0, 0, 0} n 1) (HAdd.hAdd.{0, 0, 0} n' 1))) := by intros; rfl
@[simp] lemma boundary_p.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (X : HSFormal.LTheory.SymComplex.{_lu0, _lu1} J (HAdd.hAdd.{0, 0, 0} N 1)) (h : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} (HSFormal.LTheory.SymComplex.p.{_lu0, _lu1} X) 1 (HAdd.hAdd.{0, 0, 0} N 1)), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} (HSFormal.LTheory.SymComplex.boundary.{_lu0, _lu1} X h)) (HSFormal.LTheory.SymComplex.bdP.{_lu0, _lu1} X) := by intros; rfl
@[simp] lemma boundary_φ.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (X : HSFormal.LTheory.SymComplex.{_lu0, _lu1} J (HAdd.hAdd.{0, 0, 0} N 1)) (h : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} (HSFormal.LTheory.SymComplex.p.{_lu0, _lu1} X) 1 (HAdd.hAdd.{0, 0, 0} N 1)), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.φ.{_lu0, _lu1} (HSFormal.LTheory.SymComplex.boundary.{_lu0, _lu1} X h)) (HSFormal.LTheory.SymComplex.bdφ.{_lu0, _lu1} X) := by intros; rfl
private def boundaryPair (h : LTheory.SupportedIn X.p 1 (N + 1)) : LTheory.SymPair J N where
  bd := X.boundary h
  D := Compression.dualComplex J (N + 1) X.C
  pD := Compression.dualHom J (N + 1) X.p
  pD_idem := X.dualHom_p_idem
  support := (h.dualHom (J := J) (N := N + 1)).mono (by omega) (by omega)
  j := X.bdJ
  j_kar := X.bdJ_kar
  δφ := X.bdRel
  δφ_kar r r' := by simp [SymComplex.bdRel, Homotopy.ofEq]
  symm := by
    unfold LTheory.IsSymmHomotopy
    erw [transposeHomotopy_hom]
    funext r r'
    simp [SymComplex.bdRel, Homotopy.ofEq, LTheory.transposeHomFamily]
  poincare := X.isKarEquiv_relDuality

@[simp] lemma boundaryPair_D_X.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (X : HSFormal.LTheory.SymComplex.{_lu0, _lu1} J (HAdd.hAdd.{0, 0, 0} N 1)) (h : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} (HSFormal.LTheory.SymComplex.p.{_lu0, _lu1} X) 1 (HAdd.hAdd.{0, 0, 0} N 1)) (r : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPair.D.{_lu0, _lu1} (HSFormal.LTheory.SymComplex.boundaryPair.{_lu0, _lu1} X h)) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymComplex.C.{_lu0, _lu1} X) (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) r)) := by intros; rfl
@[simp] lemma boundaryPair_D_d.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (X : HSFormal.LTheory.SymComplex.{_lu0, _lu1} J (HAdd.hAdd.{0, 0, 0} N 1)) (h : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} (HSFormal.LTheory.SymComplex.p.{_lu0, _lu1} X) 1 (HAdd.hAdd.{0, 0, 0} N 1)) (r r' : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.d.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPair.D.{_lu0, _lu1} (HSFormal.LTheory.SymComplex.boundaryPair.{_lu0, _lu1} X h)) r r') (HSMul.hSMul.{0, _lu0, _lu0} r.negOnePow (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.d.{_lu0, _lu1, 0} (HSFormal.LTheory.SymComplex.C.{_lu0, _lu1} X) (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) r') (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) r)))) := by intros; rfl
@[simp] lemma boundaryPair_bd.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (X : HSFormal.LTheory.SymComplex.{_lu0, _lu1} J (HAdd.hAdd.{0, 0, 0} N 1)) (h : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} (HSFormal.LTheory.SymComplex.p.{_lu0, _lu1} X) 1 (HAdd.hAdd.{0, 0, 0} N 1)), Eq.{max (_lu1 + 1) (_lu0 + 1)} (HSFormal.LTheory.SymPair.bd.{_lu0, _lu1} (HSFormal.LTheory.SymComplex.boundaryPair.{_lu0, _lu1} X h)) (HSFormal.LTheory.SymComplex.boundary.{_lu0, _lu1} X h) := by intros; rfl
@[simp] lemma boundaryPair_j.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (X : HSFormal.LTheory.SymComplex.{_lu0, _lu1} J (HAdd.hAdd.{0, 0, 0} N 1)) (h : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} (HSFormal.LTheory.SymComplex.p.{_lu0, _lu1} X) 1 (HAdd.hAdd.{0, 0, 0} N 1)), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPair.j.{_lu0, _lu1} (HSFormal.LTheory.SymComplex.boundaryPair.{_lu0, _lu1} X h)) (HSFormal.LTheory.SymComplex.bdJ.{_lu0, _lu1} X) := by intros; rfl
@[simp] lemma boundaryPair_pD.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (X : HSFormal.LTheory.SymComplex.{_lu0, _lu1} J (HAdd.hAdd.{0, 0, 0} N 1)) (h : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} (HSFormal.LTheory.SymComplex.p.{_lu0, _lu1} X) 1 (HAdd.hAdd.{0, 0, 0} N 1)), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPair.pD.{_lu0, _lu1} (HSFormal.LTheory.SymComplex.boundaryPair.{_lu0, _lu1} X h)) (HSFormal.Compression.dualHom.{_lu1, _lu0} J (HAdd.hAdd.{0, 0, 0} N 1) (HSFormal.LTheory.SymComplex.p.{_lu0, _lu1} X)) := by intros; rfl
@[simp] lemma boundaryPair_δφ.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (X : HSFormal.LTheory.SymComplex.{_lu0, _lu1} J (HAdd.hAdd.{0, 0, 0} N 1)) (h : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} (HSFormal.LTheory.SymComplex.p.{_lu0, _lu1} X) 1 (HAdd.hAdd.{0, 0, 0} N 1)), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPair.δφ.{_lu0, _lu1} (HSFormal.LTheory.SymComplex.boundaryPair.{_lu0, _lu1} X h)) (HSFormal.LTheory.SymComplex.bdRel.{_lu0, _lu1} X) := by intros; rfl
theorem nullCobordant_boundary (h : LTheory.SupportedIn X.p 1 (N + 1)) :
    LTheory.NullCobordant (X.boundary h) :=
  ⟨X.boundaryPair h, rfl⟩

end SymComplex

section Map

variable {J N} {W : Type u'} [Category.{v'} W] [Preadditive W] {J' : Compression.StrictInvolution W}
  (Φ : LTheory.InvFunctor J J')

protected abbrev SymComplex.map (X : LTheory.SymComplex J N) : LTheory.SymComplex J' N where
  C := Φ.mapC X.C
  p := Φ.mapH X.p
  p_idem := by rw [← Functor.map_comp, X.p_idem]
  φ := Φ.mapDual X.φ
  φ_kar := by
    rw [Φ.mapDual_eq, Φ.dualHom_mapH]
    simp only [assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, X.φ_kar]
  symm := by rw [LTheory.IsStrictSymm, Φ.transposeHom_mapDual, X.symm]

@[simp] lemma SymComplex.map_C.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu2} [CategoryTheory.Category.{_lu0, _lu2} V] [CategoryTheory.Preadditive.{_lu0, _lu2} V] {J : HSFormal.Compression.StrictInvolution.{_lu2, _lu0} V} {N : ℤ} {W : Type _lu3} [CategoryTheory.Category.{_lu1, _lu3} W] [CategoryTheory.Preadditive.{_lu1, _lu3} W] {J' : HSFormal.Compression.StrictInvolution.{_lu3, _lu1} W} (Φ : HSFormal.LTheory.InvFunctor.{_lu0, _lu1, _lu2, _lu3} J J') (X : HSFormal.LTheory.SymComplex.{_lu0, _lu2} J N), Eq.{(max _lu3 _lu1) + 1} (HSFormal.LTheory.SymComplex.C.{_lu1, _lu3} (HSFormal.LTheory.SymComplex.map.{_lu0, _lu1, _lu2, _lu3} Φ X)) (HSFormal.LTheory.InvFunctor.mapC.{_lu0, _lu1, _lu2, _lu3} Φ (HSFormal.LTheory.SymComplex.C.{_lu0, _lu2} X)) := by intros; rfl
@[simp] lemma SymComplex.map_p.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu2} [CategoryTheory.Category.{_lu0, _lu2} V] [CategoryTheory.Preadditive.{_lu0, _lu2} V] {J : HSFormal.Compression.StrictInvolution.{_lu2, _lu0} V} {N : ℤ} {W : Type _lu3} [CategoryTheory.Category.{_lu1, _lu3} W] [CategoryTheory.Preadditive.{_lu1, _lu3} W] {J' : HSFormal.Compression.StrictInvolution.{_lu3, _lu1} W} (Φ : HSFormal.LTheory.InvFunctor.{_lu0, _lu1, _lu2, _lu3} J J') (X : HSFormal.LTheory.SymComplex.{_lu0, _lu2} J N), Eq.{_lu1 + 1} (HSFormal.LTheory.SymComplex.p.{_lu1, _lu3} (HSFormal.LTheory.SymComplex.map.{_lu0, _lu1, _lu2, _lu3} Φ X)) (HSFormal.LTheory.InvFunctor.mapH.{_lu0, _lu1, _lu2, _lu3} Φ (HSFormal.LTheory.SymComplex.p.{_lu0, _lu2} X)) := by intros; rfl
lemma SymComplex.map_φ (X : LTheory.SymComplex J N) : (X.map Φ).φ = Φ.mapDual X.φ := rfl

@[simp]
lemma SymComplex.map_φ_f (X : LTheory.SymComplex J N) (r : ℤ) : (X.map Φ).φ.f r = Φ.F.map (X.φ.f r) := rfl

lemma SymPoincare.toSymComplex_map (P : LTheory.SymPoincare J N) :
    (P.map Φ).toSymComplex = P.toSymComplex.map Φ := rfl

namespace BoundaryConstruction

lemma supportedIn_map {C : ChainComplex V ℤ} {p : C ⟶ C} {lo hi : ℤ} (h : LTheory.SupportedIn p lo hi) :
    LTheory.SupportedIn (Φ.mapH p) lo hi :=
  fun r hr ↦ by change Φ.F.map (p.f r) = 0; rw [h r hr, Φ.F.map_zero]

@[simp]
lemma map_XIsoOfEq_hom (K : ChainComplex V ℤ) {a b : ℤ} (h : a = b) :
    Φ.F.map (K.XIsoOfEq h).hom = ((Φ.mapC K).XIsoOfEq h).hom := by
  subst h; simp; rfl

@[simp]
lemma map_units_smul {A B : V} (u : ℤˣ) (f : A ⟶ B) :
    Φ.F.map (u • f) = u • Φ.F.map f := by
  rw [Units.smul_def, Functor.map_zsmul, ← Units.smul_def]

variable [HasBinaryBiproducts V] {A B : ChainComplex V ℤ} (f : A ⟶ B)

@[simp]
lemma map_inlX_fstX (i k : ℤ) (h : (ComplexShape.down ℤ).Rel i k) :
    Φ.F.map (inlX f k i h) ≫ Φ.F.map (fstX f i k h) = 𝟙 _ := by
  rw [← Φ.F.map_comp, inlX_fstX, Φ.F.map_id]

@[simp]
lemma map_inlX_sndX (i k : ℤ) (h : (ComplexShape.down ℤ).Rel i k) :
    Φ.F.map (inlX f k i h) ≫ Φ.F.map (sndX f i) = 0 := by
  rw [← Φ.F.map_comp, inlX_sndX, Φ.F.map_zero]

@[simp]
lemma map_inrX_fstX (i k : ℤ) (h : (ComplexShape.down ℤ).Rel i k) :
    Φ.F.map (inrX f i) ≫ Φ.F.map (fstX f i k h) = 0 := by
  rw [← Φ.F.map_comp, inrX_fstX, Φ.F.map_zero]

@[simp]
lemma map_inrX_sndX (i : ℤ) : Φ.F.map (inrX f i) ≫ Φ.F.map (sndX f i) = 𝟙 _ := by
  rw [← Φ.F.map_comp, inrX_sndX, Φ.F.map_id]

lemma map_cone_ext_from (i k : ℤ) (h : (ComplexShape.down ℤ).Rel i k) {T : W}
    {a b : Φ.F.obj ((LTheory.cone f).X i) ⟶ T}
    (h₁ : Φ.F.map (inlX f k i h) ≫ a = Φ.F.map (inlX f k i h) ≫ b)
    (h₂ : Φ.F.map (inrX f i) ≫ a = Φ.F.map (inrX f i) ≫ b) : a = b := by
  have e : 𝟙 (Φ.F.obj ((LTheory.cone f).X i)) = Φ.F.map (fstX f i k h) ≫ Φ.F.map (inlX f k i h) +
      Φ.F.map (sndX f i) ≫ Φ.F.map (inrX f i) := by
    rw [← Φ.F.map_comp, ← Φ.F.map_comp, ← Φ.F.map_add, ← LTheory.cone.id_X]
    exact (Φ.F.map_id _).symm
  rw [← id_comp a, ← id_comp b, e]
  simp only [add_comp, assoc, h₁, h₂]

end BoundaryConstruction

variable [HasBinaryBiproducts V]

variable [HasBinaryBiproducts W]

namespace SymComplex

variable (X : LTheory.SymComplex J (N + 1))

private def mapBdIsoX (r : ℤ) : (Φ.mapC X.bdC).X r ≅ (X.map Φ).bdC.X r :=
  let f1 : (Φ.mapC X.bdC).X r ⟶ (Compression.dualComplex J' (N + 1) (Φ.mapC X.C)).X r :=
    Φ.F.map (fstX X.φ (r + 1) r (down_rel_succ r))
  let f2 : (Φ.mapC X.bdC).X r ⟶ (Φ.mapC X.C).X (r + 1) :=
    Φ.F.map (sndX X.φ (r + 1))
  let i1 : (Compression.dualComplex J' (N + 1) (Φ.mapC X.C)).X r ⟶ (Φ.mapC X.bdC).X r :=
    Φ.F.map (inlX X.φ r (r + 1) (down_rel_succ r))
  let i2 : (Φ.mapC X.C).X (r + 1) ⟶ (Φ.mapC X.bdC).X r :=
    Φ.F.map (inrX X.φ (r + 1))
  have h_i1_f1 : i1 ≫ f1 = 𝟙 _ := map_inlX_fstX Φ X.φ (r + 1) r (down_rel_succ r)
  have h_i1_f2 : i1 ≫ f2 = 0 := map_inlX_sndX Φ X.φ (r + 1) r (down_rel_succ r)
  have h_i2_f1 : i2 ≫ f1 = 0 := map_inrX_fstX Φ X.φ (r + 1) r (down_rel_succ r)
  have h_i2_f2 : i2 ≫ f2 = 𝟙 _ := map_inrX_sndX Φ X.φ (r + 1)
  let m1 : (Φ.mapC X.bdC).X r ⟶ (X.map Φ).bdC.X r :=
    f1 ≫ inlX (X.map Φ).φ r (r + 1) (down_rel_succ r)
  let m2 : (Φ.mapC X.bdC).X r ⟶ (X.map Φ).bdC.X r :=
    f2 ≫ inrX (X.map Φ).φ (r + 1)
  let n1 : (X.map Φ).bdC.X r ⟶ (Φ.mapC X.bdC).X r :=
    fstX (X.map Φ).φ (r + 1) r (down_rel_succ r) ≫ i1
  let n2 : (X.map Φ).bdC.X r ⟶ (Φ.mapC X.bdC).X r :=
    sndX (X.map Φ).φ (r + 1) ≫ i2
  have h11 : i1 ≫ (m1 + m2) = inlX (X.map Φ).φ r (r + 1) (down_rel_succ r) := by
    dsimp only [m1, m2]
    rw [comp_add, ← assoc, ← assoc, h_i1_f1, h_i1_f2, id_comp, zero_comp, add_zero]
  have h22 : i2 ≫ (m1 + m2) = inrX (X.map Φ).φ (r + 1) := by
    dsimp only [m1, m2]
    rw [comp_add, ← assoc, ← assoc, h_i2_f1, h_i2_f2, zero_comp, id_comp, zero_add]
  have hn1 : inlX (X.map Φ).φ r (r + 1) (down_rel_succ r) ≫ (n1 + n2) = i1 := by
    dsimp only [n1, n2]
    rw [comp_add, ← assoc, ← assoc, inlX_fstX, inlX_sndX, id_comp, zero_comp, add_zero]
  have hn2 : inrX (X.map Φ).φ (r + 1) ≫ (n1 + n2) = i2 := by
    dsimp only [n1, n2]
    rw [comp_add, ← assoc, ← assoc, inrX_fstX, inrX_sndX, zero_comp, id_comp, zero_add]
  { hom := m1 + m2
    inv := n1 + n2
    hom_inv_id := by
      apply map_cone_ext_from Φ X.φ (r + 1) r (down_rel_succ r)
      · change i1 ≫ (m1 + m2) ≫ (n1 + n2) = i1 ≫ 𝟙 _
        rw [← assoc, h11, hn1, comp_id]
      · change i2 ≫ (m1 + m2) ≫ (n1 + n2) = i2 ≫ 𝟙 _
        rw [← assoc, h22, hn2, comp_id]
    inv_hom_id := by
      apply ext_from_X (X.map Φ).φ r (r + 1) (down_rel_succ r)
      · change inlX (X.map Φ).φ r (r + 1) (down_rel_succ r) ≫ (n1 + n2) ≫ (m1 + m2) =
          inlX (X.map Φ).φ r (r + 1) (down_rel_succ r) ≫ 𝟙 _
        rw [← assoc, hn1, h11, comp_id]
      · change inrX (X.map Φ).φ (r + 1) ≫ (n1 + n2) ≫ (m1 + m2) =
          inrX (X.map Φ).φ (r + 1) ≫ 𝟙 _
        rw [← assoc, hn2, h22, comp_id] }

@[simp]
lemma map_inlX_mapBdIsoX (r : ℤ) : Φ.F.map (inlX X.φ r (r + 1) (down_rel_succ r)) ≫
    (X.mapBdIsoX Φ r).hom = inlX (X.map Φ).φ r (r + 1) (down_rel_succ r) := by
  let f1 : (Φ.mapC X.bdC).X r ⟶ (Compression.dualComplex J' (N + 1) (Φ.mapC X.C)).X r :=
    Φ.F.map (fstX X.φ (r + 1) r (down_rel_succ r))
  let f2 : (Φ.mapC X.bdC).X r ⟶ (Φ.mapC X.C).X (r + 1) := Φ.F.map (sndX X.φ (r + 1))
  let i1 : (Compression.dualComplex J' (N + 1) (Φ.mapC X.C)).X r ⟶ (Φ.mapC X.bdC).X r :=
    Φ.F.map (inlX X.φ r (r + 1) (down_rel_succ r))
  have h1 : i1 ≫ f1 = 𝟙 _ := map_inlX_fstX Φ X.φ (r + 1) r (down_rel_succ r)
  have h2 : i1 ≫ f2 = 0 := map_inlX_sndX Φ X.φ (r + 1) r (down_rel_succ r)
  change i1 ≫ (f1 ≫ inlX (X.map Φ).φ r (r + 1) (down_rel_succ r) + f2 ≫ inrX (X.map Φ).φ (r + 1)) = _
  rw [comp_add, ← assoc, ← assoc, h1, h2, id_comp, zero_comp, add_zero]

@[simp]
lemma map_inrX_mapBdIsoX (r : ℤ) :
    Φ.F.map (inrX X.φ (r + 1)) ≫ (X.mapBdIsoX Φ r).hom = inrX (X.map Φ).φ (r + 1) := by
  let f1 : (Φ.mapC X.bdC).X r ⟶ (Compression.dualComplex J' (N + 1) (Φ.mapC X.C)).X r :=
    Φ.F.map (fstX X.φ (r + 1) r (down_rel_succ r))
  let f2 : (Φ.mapC X.bdC).X r ⟶ (Φ.mapC X.C).X (r + 1) := Φ.F.map (sndX X.φ (r + 1))
  let i2 : (Φ.mapC X.C).X (r + 1) ⟶ (Φ.mapC X.bdC).X r := Φ.F.map (inrX X.φ (r + 1))
  have h1 : i2 ≫ f1 = 0 := map_inrX_fstX Φ X.φ (r + 1) r (down_rel_succ r)
  have h2 : i2 ≫ f2 = 𝟙 _ := map_inrX_sndX Φ X.φ (r + 1)
  change i2 ≫ (f1 ≫ inlX (X.map Φ).φ r (r + 1) (down_rel_succ r) + f2 ≫ inrX (X.map Φ).φ (r + 1)) = _
  rw [comp_add, ← assoc, ← assoc, h1, h2, zero_comp, id_comp, zero_add]

@[simp]
lemma mapBdIsoX_fstX (r : ℤ) : (X.mapBdIsoX Φ r).hom ≫ fstX (X.map Φ).φ (r + 1) r
    (down_rel_succ r) = Φ.F.map (fstX X.φ (r + 1) r (down_rel_succ r)) := by
  let f1 : (Φ.mapC X.bdC).X r ⟶ (Compression.dualComplex J' (N + 1) (Φ.mapC X.C)).X r :=
    Φ.F.map (fstX X.φ (r + 1) r (down_rel_succ r))
  let f2 : (Φ.mapC X.bdC).X r ⟶ (Φ.mapC X.C).X (r + 1) := Φ.F.map (sndX X.φ (r + 1))
  change (f1 ≫ inlX (X.map Φ).φ r (r + 1) (down_rel_succ r) + f2 ≫ inrX (X.map Φ).φ (r + 1)) ≫
      fstX (X.map Φ).φ (r + 1) r (down_rel_succ r) = f1
  rw [add_comp, assoc, assoc, inlX_fstX, inrX_fstX, comp_zero, add_zero]
  erw [comp_id]

@[simp] lemma mapBdIsoX_fstX_assoc.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu2} [CategoryTheory.Category.{_lu0, _lu2} V] [CategoryTheory.Preadditive.{_lu0, _lu2} V] {J : HSFormal.Compression.StrictInvolution.{_lu2, _lu0} V} {N : ℤ} {W : Type _lu3} [CategoryTheory.Category.{_lu1, _lu3} W] [CategoryTheory.Preadditive.{_lu1, _lu3} W] {J' : HSFormal.Compression.StrictInvolution.{_lu3, _lu1} W} (Φ : HSFormal.LTheory.InvFunctor.{_lu0, _lu1, _lu2, _lu3} J J') [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu2} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu3} W] (X : HSFormal.LTheory.SymComplex.{_lu0, _lu2} J (HAdd.hAdd.{0, 0, 0} N 1)) (r : ℤ) {Z : W} (h : Quiver.Hom.{_lu1, _lu3} (HomologicalComplex.X.{_lu1, _lu3, 0} (HSFormal.LTheory.SymComplex.C.{_lu1, _lu3} (HSFormal.LTheory.SymComplex.map.{_lu0, _lu1, _lu2, _lu3} Φ X)) (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) r)) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu3} (CategoryTheory.Iso.hom.{_lu1, _lu3} (HSFormal.LTheory.SymComplex.mapBdIsoX.{_lu0, _lu1, _lu2, _lu3} Φ X r)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu3} (HomologicalComplex.homotopyCofiber.fstX.{_lu1, _lu3, 0} (HSFormal.LTheory.SymComplex.φ.{_lu1, _lu3} (HSFormal.LTheory.SymComplex.map.{_lu0, _lu1, _lu2, _lu3} Φ X)) (HAdd.hAdd.{0, 0, 0} r 1) r (HSFormal.LTheory.down_rel_succ r)) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu3} (CategoryTheory.Functor.map.{_lu0, _lu1, _lu2, _lu3} (HSFormal.LTheory.InvFunctor.F.{_lu0, _lu1, _lu2, _lu3} Φ) (HomologicalComplex.homotopyCofiber.fstX.{_lu0, _lu2, 0} (HSFormal.LTheory.SymComplex.φ.{_lu0, _lu2} X) (HAdd.hAdd.{0, 0, 0} r 1) r (HSFormal.LTheory.down_rel_succ r))) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.SymComplex.mapBdIsoX_fstX.{_lu0, _lu1, _lu2, _lu3} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma mapBdIsoX_sndX (r : ℤ) :
    (X.mapBdIsoX Φ r).hom ≫ sndX (X.map Φ).φ (r + 1) = Φ.F.map (sndX X.φ (r + 1)) := by
  let f1 : (Φ.mapC X.bdC).X r ⟶ (Compression.dualComplex J' (N + 1) (Φ.mapC X.C)).X r :=
    Φ.F.map (fstX X.φ (r + 1) r (down_rel_succ r))
  let f2 : (Φ.mapC X.bdC).X r ⟶ (Φ.mapC X.C).X (r + 1) := Φ.F.map (sndX X.φ (r + 1))
  change (f1 ≫ inlX (X.map Φ).φ r (r + 1) (down_rel_succ r) + f2 ≫ inrX (X.map Φ).φ (r + 1)) ≫
      sndX (X.map Φ).φ (r + 1) = f2
  rw [add_comp, assoc, assoc, inlX_sndX, inrX_sndX, comp_zero, zero_add]
  erw [comp_id]

private def mapBdIso : Φ.mapC X.bdC ≅ (X.map Φ).bdC :=
  Hom.isoOfComponents (X.mapBdIsoX Φ) (fun r r' h ↦ by
    obtain rfl : r = r' + 1 := by simp at h; omega
    have h₁ := inlX_d (X.map Φ).φ (r' + 1 + 1) (r' + 1) r' (down_rel_succ _) (down_rel_succ _)
    have h₂ := inlX_d X.φ (r' + 1 + 1) (r' + 1) r' (down_rel_succ _) (down_rel_succ _)
    have h₃ := d_sndX (X.map Φ).φ (r' + 1 + 1) (r' + 1) (down_rel_succ _)
    have h₄ := d_sndX X.φ (r' + 1 + 1) (r' + 1) (down_rel_succ _)
    let i1 : (Compression.dualComplex J' (N + 1) (Φ.mapC X.C)).X (r' + 1) ⟶ (Φ.mapC X.bdC).X (r' + 1) :=
      Φ.F.map (inlX X.φ (r' + 1) (r' + 1 + 1) (down_rel_succ _))
    let i2 : (Φ.mapC X.C).X (r' + 1 + 1) ⟶ (Φ.mapC X.bdC).X (r' + 1) :=
      Φ.F.map (inrX X.φ (r' + 1 + 1))
    have hi1 : i1 ≫ (X.mapBdIsoX Φ (r' + 1)).hom =
        inlX (X.map Φ).φ (r' + 1) (r' + 1 + 1) (down_rel_succ _) := map_inlX_mapBdIsoX Φ X (r' + 1)
    have hi2 : i2 ≫ (X.mapBdIsoX Φ (r' + 1)).hom = inrX (X.map Φ).φ (r' + 1 + 1) :=
      map_inrX_mapBdIsoX Φ X (r' + 1)
    apply map_cone_ext_from Φ X.φ (r' + 1 + 1) (r' + 1) (down_rel_succ _)
    · apply ext_to_X (X.map Φ).φ (r' + 1) r' (down_rel_succ _)
      · change (i1 ≫ (X.mapBdIsoX Φ (r' + 1)).hom ≫ (X.map Φ).bdC.d (r' + 1) r') ≫
            fstX (X.map Φ).φ (r' + 1) r' (down_rel_succ _) =
          (i1 ≫ (Φ.mapC X.bdC).d (r' + 1) r' ≫ (X.mapBdIsoX Φ r').hom) ≫
            fstX (X.map Φ).φ (r' + 1) r' (down_rel_succ _)
        rw [← assoc i1, hi1, assoc, assoc, assoc, mapBdIsoX_fstX]
        change inlX (X.map Φ).φ (r' + 1) (r' + 1 + 1) (down_rel_succ _) ≫
            (X.map Φ).bdC.d (r' + 1) r' ≫
            fstX (X.map Φ).φ (r' + 1) r' (down_rel_succ _) =
          Φ.F.map (inlX X.φ (r' + 1) (r' + 1 + 1) (down_rel_succ _)) ≫
            Φ.F.map (X.bdC.d (r' + 1) r') ≫
            Φ.F.map (fstX X.φ (r' + 1) r' (down_rel_succ _))
        simp only [SymComplex.bdC, desusp_d, comp_neg, neg_comp, Φ.F.map_neg, ← Φ.F.map_comp]
        congr 1
        rw [← assoc (inlX (X.map Φ).φ _ _ _), ← assoc (inlX X.φ _ _ _)]
        have h₁' : inlX (X.map Φ).φ (r' + 1) (r' + 1 + 1) (down_rel_succ _) ≫
            (LTheory.cone (X.map Φ).φ).d (r' + 1 + 1) (r' + 1) = _ := h₁
        have h₂' : inlX X.φ (r' + 1) (r' + 1 + 1) (down_rel_succ _) ≫
            (LTheory.cone X.φ).d (r' + 1 + 1) (r' + 1) = _ := h₂
        rw [h₁', h₂']
        simp only [add_comp, neg_comp, assoc, inlX_fstX, inrX_fstX, comp_zero, add_zero]
        simp [Φ.map_star]
        rfl
      · change (i1 ≫ (X.mapBdIsoX Φ (r' + 1)).hom ≫ (X.map Φ).bdC.d (r' + 1) r') ≫
            sndX (X.map Φ).φ (r' + 1) =
          (i1 ≫ (Φ.mapC X.bdC).d (r' + 1) r' ≫ (X.mapBdIsoX Φ r').hom) ≫
            sndX (X.map Φ).φ (r' + 1)
        rw [← assoc i1, hi1, assoc, assoc, assoc, mapBdIsoX_sndX]
        change inlX (X.map Φ).φ (r' + 1) (r' + 1 + 1) (down_rel_succ _) ≫
            (X.map Φ).bdC.d (r' + 1) r' ≫ sndX (X.map Φ).φ (r' + 1) =
          Φ.F.map (inlX X.φ (r' + 1) (r' + 1 + 1) (down_rel_succ _)) ≫
            Φ.F.map (X.bdC.d (r' + 1) r') ≫ Φ.F.map (sndX X.φ (r' + 1))
        simp only [SymComplex.bdC, desusp_d, comp_neg, neg_comp, Φ.F.map_neg, ← Φ.F.map_comp]
        congr 1
        have h₃' : (LTheory.cone (X.map Φ).φ).d (r' + 1 + 1) (r' + 1) ≫ sndX (X.map Φ).φ (r' + 1) = _ := h₃
        have h₄' : (LTheory.cone X.φ).d (r' + 1 + 1) (r' + 1) ≫ sndX X.φ (r' + 1) = _ := h₄
        rw [h₃', h₄', comp_add, comp_add, ← assoc, inlX_fstX, ← assoc, inlX_sndX, zero_comp, add_zero,
          ← assoc, inlX_fstX, ← assoc, inlX_sndX, zero_comp, add_zero, id_comp]
        erw [id_comp]; rfl
    · apply ext_to_X (X.map Φ).φ (r' + 1) r' (down_rel_succ _)
      · change (i2 ≫ (X.mapBdIsoX Φ (r' + 1)).hom ≫ (X.map Φ).bdC.d (r' + 1) r') ≫
            fstX (X.map Φ).φ (r' + 1) r' (down_rel_succ _) =
          (i2 ≫ (Φ.mapC X.bdC).d (r' + 1) r' ≫ (X.mapBdIsoX Φ r').hom) ≫
            fstX (X.map Φ).φ (r' + 1) r' (down_rel_succ _)
        rw [← assoc i2, hi2, assoc, assoc, assoc, mapBdIsoX_fstX]
        change inrX (X.map Φ).φ (r' + 1 + 1) ≫
            (X.map Φ).bdC.d (r' + 1) r' ≫
            fstX (X.map Φ).φ (r' + 1) r' (down_rel_succ _) =
          Φ.F.map (inrX X.φ (r' + 1 + 1)) ≫
            Φ.F.map (X.bdC.d (r' + 1) r') ≫
            Φ.F.map (fstX X.φ (r' + 1) r' (down_rel_succ _))
        simp only [SymComplex.bdC, desusp_d, comp_neg, neg_comp, Φ.F.map_neg, ← Φ.F.map_comp]
        congr 1
        have h₅ : inrX (X.map Φ).φ (r' + 1 + 1) ≫
            (LTheory.cone (X.map Φ).φ).d (r' + 1 + 1) (r' + 1) = _ :=
          inrX_d (X.map Φ).φ (r' + 1 + 1) (r' + 1)
        have h₆ : inrX X.φ (r' + 1 + 1) ≫
            (LTheory.cone X.φ).d (r' + 1 + 1) (r' + 1) = _ :=
          inrX_d X.φ (r' + 1 + 1) (r' + 1)
        rw [← assoc (inrX (X.map Φ).φ _), ← assoc (inrX X.φ _), h₅, h₆,
          assoc, assoc, inrX_fstX, inrX_fstX, comp_zero, comp_zero, Φ.F.map_zero]
        rfl
      · change (i2 ≫ (X.mapBdIsoX Φ (r' + 1)).hom ≫ (X.map Φ).bdC.d (r' + 1) r') ≫
            sndX (X.map Φ).φ (r' + 1) =
          (i2 ≫ (Φ.mapC X.bdC).d (r' + 1) r' ≫ (X.mapBdIsoX Φ r').hom) ≫
            sndX (X.map Φ).φ (r' + 1)
        rw [← assoc i2, hi2, assoc, assoc, assoc, mapBdIsoX_sndX]
        change inrX (X.map Φ).φ (r' + 1 + 1) ≫
            (X.map Φ).bdC.d (r' + 1) r' ≫ sndX (X.map Φ).φ (r' + 1) =
          Φ.F.map (inrX X.φ (r' + 1 + 1)) ≫
            Φ.F.map (X.bdC.d (r' + 1) r') ≫ Φ.F.map (sndX X.φ (r' + 1))
        simp only [SymComplex.bdC, desusp_d, comp_neg, neg_comp, Φ.F.map_neg, ← Φ.F.map_comp]
        congr 1
        have h₃' : (LTheory.cone (X.map Φ).φ).d (r' + 1 + 1) (r' + 1) ≫ sndX (X.map Φ).φ (r' + 1) = _ := h₃
        have h₄' : (LTheory.cone X.φ).d (r' + 1 + 1) (r' + 1) ≫ sndX X.φ (r' + 1) = _ := h₄
        rw [h₃', h₄', comp_add, comp_add, ← assoc, inrX_fstX, ← assoc, inrX_sndX, zero_comp, zero_add,
          ← assoc, inrX_fstX, ← assoc, inrX_sndX, zero_comp, zero_add, id_comp]
        erw [id_comp]; rfl)

@[simp]
lemma mapBdIso_hom_f (r : ℤ) : (X.mapBdIso Φ).hom.f r = (X.mapBdIsoX Φ r).hom := rfl

@[simp]
lemma mapBdIso_inv_f (r : ℤ) : (X.mapBdIso Φ).inv.f r = (X.mapBdIsoX Φ r).inv := rfl

@[simp]
lemma star_fstX_star_mapBdIsoX (s : ℤ) :
    J'.star (fstX (X.map Φ).φ (s + 1) s (down_rel_succ s)) ≫ J'.star (X.mapBdIsoX Φ s).hom =
      Φ.F.map (J.star (fstX X.φ (s + 1) s (down_rel_succ s))) := by
  rw [← J'.star_comp, Φ.map_star]; congr 1; exact X.mapBdIsoX_fstX Φ s

@[simp]
lemma star_sndX_star_mapBdIsoX (s : ℤ) :
    J'.star (sndX (X.map Φ).φ (s + 1)) ≫ J'.star (X.mapBdIsoX Φ s).hom =
      Φ.F.map (J.star (sndX X.φ (s + 1))) := by
  rw [← J'.star_comp, Φ.map_star]; congr 1; exact X.mapBdIsoX_sndX Φ s

lemma mapBdIso_hom_comp_bdP :
    (X.mapBdIso Φ).hom ≫ (X.map Φ).bdP = Φ.mapH X.bdP ≫ (X.mapBdIso Φ).hom := by
  ext r
  let i1 : (Compression.dualComplex J' (N + 1) (Φ.mapC X.C)).X r ⟶ (Φ.mapC X.bdC).X r :=
    Φ.F.map (inlX X.φ r (r + 1) (down_rel_succ r))
  let i2 : (Φ.mapC X.C).X (r + 1) ⟶ (Φ.mapC X.bdC).X r := Φ.F.map (inrX X.φ (r + 1))
  have hi1 : i1 ≫ (X.mapBdIsoX Φ r).hom = inlX (X.map Φ).φ r (r + 1) (down_rel_succ r) :=
    map_inlX_mapBdIsoX Φ X r
  have hi2 : i2 ≫ (X.mapBdIsoX Φ r).hom = inrX (X.map Φ).φ (r + 1) :=
    map_inrX_mapBdIsoX Φ X r
  apply map_cone_ext_from Φ X.φ (r + 1) r (down_rel_succ r)
  · apply ext_to_X (X.map Φ).φ (r + 1) r (down_rel_succ r)
    · change (i1 ≫ (X.mapBdIsoX Φ r).hom ≫ (X.map Φ).bdP.f r) ≫
          fstX (X.map Φ).φ (r + 1) r (down_rel_succ r) =
        (i1 ≫ (Φ.mapH X.bdP).f r ≫ (X.mapBdIsoX Φ r).hom) ≫
          fstX (X.map Φ).φ (r + 1) r (down_rel_succ r)
      rw [← assoc i1, hi1, assoc, assoc, assoc, mapBdIsoX_fstX]
      change inlX (X.map Φ).φ r (r + 1) (down_rel_succ r) ≫ (X.map Φ).bdP.f r ≫
          fstX (X.map Φ).φ (r + 1) r (down_rel_succ r) =
        Φ.F.map (inlX X.φ r (r + 1) (down_rel_succ r)) ≫ Φ.F.map (X.bdP.f r) ≫
          Φ.F.map (fstX X.φ (r + 1) r (down_rel_succ r))
      simp only [SymComplex.bdP, coneMap_f_fstX, inlX_coneMap_f_assoc, ← Φ.F.map_comp]
      simp [Φ.map_star]; rfl
    · change (i1 ≫ (X.mapBdIsoX Φ r).hom ≫ (X.map Φ).bdP.f r) ≫ sndX (X.map Φ).φ (r + 1) =
        (i1 ≫ (Φ.mapH X.bdP).f r ≫ (X.mapBdIsoX Φ r).hom) ≫ sndX (X.map Φ).φ (r + 1)
      rw [← assoc i1, hi1, assoc, assoc, assoc, mapBdIsoX_sndX]
      change inlX (X.map Φ).φ r (r + 1) (down_rel_succ r) ≫ (X.map Φ).bdP.f r ≫
          sndX (X.map Φ).φ (r + 1) =
        Φ.F.map (inlX X.φ r (r + 1) (down_rel_succ r)) ≫ Φ.F.map (X.bdP.f r) ≫
          Φ.F.map (sndX X.φ (r + 1))
      simp only [SymComplex.bdP, desuspMap_f, coneMap_f_sndX, inlX_coneMap_f_assoc, ← Φ.F.map_comp]
      rw [← assoc, inlX_sndX, zero_comp]
      simp; rfl
  · apply ext_to_X (X.map Φ).φ (r + 1) r (down_rel_succ r)
    · change (i2 ≫ (X.mapBdIsoX Φ r).hom ≫ (X.map Φ).bdP.f r) ≫
          fstX (X.map Φ).φ (r + 1) r (down_rel_succ r) =
        (i2 ≫ (Φ.mapH X.bdP).f r ≫ (X.mapBdIsoX Φ r).hom) ≫
          fstX (X.map Φ).φ (r + 1) r (down_rel_succ r)
      rw [← assoc i2, hi2, assoc, assoc, assoc, mapBdIsoX_fstX]
      change inrX (X.map Φ).φ (r + 1) ≫ (X.map Φ).bdP.f r ≫
          fstX (X.map Φ).φ (r + 1) r (down_rel_succ r) =
        Φ.F.map (inrX X.φ (r + 1)) ≫ Φ.F.map (X.bdP.f r) ≫
          Φ.F.map (fstX X.φ (r + 1) r (down_rel_succ r))
      simp only [SymComplex.bdP, desuspMap_f, coneMap_f_fstX, inrX_coneMap_f_assoc, ← Φ.F.map_comp]
      simp [Φ.map_star]; rfl
    · change (i2 ≫ (X.mapBdIsoX Φ r).hom ≫ (X.map Φ).bdP.f r) ≫ sndX (X.map Φ).φ (r + 1) =
        (i2 ≫ (Φ.mapH X.bdP).f r ≫ (X.mapBdIsoX Φ r).hom) ≫ sndX (X.map Φ).φ (r + 1)
      rw [← assoc i2, hi2, assoc, assoc, assoc, mapBdIsoX_sndX]
      change inrX (X.map Φ).φ (r + 1) ≫ (X.map Φ).bdP.f r ≫ sndX (X.map Φ).φ (r + 1) =
        Φ.F.map (inrX X.φ (r + 1)) ≫ Φ.F.map (X.bdP.f r) ≫ Φ.F.map (sndX X.φ (r + 1))
      simp only [SymComplex.bdP, desuspMap_f, coneMap_f_sndX, inrX_coneMap_f_assoc, ← Φ.F.map_comp]
      rw [← assoc, inrX_sndX]
      erw [id_comp]
      simp; rfl

lemma mapBdIso_bdφ :
    Compression.dualHom J' N (X.mapBdIso Φ).hom ≫ Φ.mapDual X.bdφ ≫ (X.mapBdIso Φ).hom = (X.map Φ).bdφ := by
  ext r
  let φ0 : (Compression.dualComplex J' N (Φ.mapC X.bdC)).X r ⟶ (Φ.mapC X.bdC).X r := Φ.F.map (X.bdφ.f r)
  apply ext_to_X (X.map Φ).φ (r + 1) r (down_rel_succ r)
  · apply LTheory.cone.ext_star (J := J') (X.map Φ).φ (N - r + 1) (N - r) (down_rel_succ _)
    · simp only [comp_f, dualHom_f, LTheory.InvFunctor.mapDual_f, mapBdIso_hom_f]
      change J'.star (fstX (X.map Φ).φ (N - r + 1) (N - r) (down_rel_succ _)) ≫
          (J'.star (X.mapBdIsoX Φ (N - r)).hom ≫ φ0 ≫ (X.mapBdIsoX Φ r).hom) ≫
          fstX (X.map Φ).φ (r + 1) r (down_rel_succ r) = _
      rw [assoc (J'.star (X.mapBdIsoX Φ (N - r)).hom), assoc φ0, mapBdIsoX_fstX,
        ← assoc, star_fstX_star_mapBdIsoX]
      change Φ.F.map (J.star (fstX X.φ (N - r + 1) (N - r) (down_rel_succ _))) ≫
          Φ.F.map (X.bdφ.f r) ≫ Φ.F.map (fstX X.φ (r + 1) r (down_rel_succ r)) = _
      simp only [← Φ.F.map_comp]; simp [Φ.map_star]; erw [star_fstX_bdφ_f_fstX (X.map Φ) r]; rfl
    · simp only [comp_f, dualHom_f, LTheory.InvFunctor.mapDual_f, mapBdIso_hom_f]
      change J'.star (sndX (X.map Φ).φ (N - r + 1)) ≫
          (J'.star (X.mapBdIsoX Φ (N - r)).hom ≫ φ0 ≫ (X.mapBdIsoX Φ r).hom) ≫
          fstX (X.map Φ).φ (r + 1) r (down_rel_succ r) = _
      rw [assoc (J'.star (X.mapBdIsoX Φ (N - r)).hom), assoc φ0, mapBdIsoX_fstX,
        ← assoc, star_sndX_star_mapBdIsoX]
      change Φ.F.map (J.star (sndX X.φ (N - r + 1))) ≫
          Φ.F.map (X.bdφ.f r) ≫ Φ.F.map (fstX X.φ (r + 1) r (down_rel_succ r)) = _
      simp only [← Φ.F.map_comp]; simp [Φ.map_star]; erw [star_sndX_bdφ_f_fstX (X.map Φ) r]; rfl
  · apply LTheory.cone.ext_star (J := J') (X.map Φ).φ (N - r + 1) (N - r) (down_rel_succ _)
    · simp only [comp_f, dualHom_f, LTheory.InvFunctor.mapDual_f, mapBdIso_hom_f]
      change J'.star (fstX (X.map Φ).φ (N - r + 1) (N - r) (down_rel_succ _)) ≫
          (J'.star (X.mapBdIsoX Φ (N - r)).hom ≫ φ0 ≫ (X.mapBdIsoX Φ r).hom) ≫
          sndX (X.map Φ).φ (r + 1) = _
      rw [assoc (J'.star (X.mapBdIsoX Φ (N - r)).hom), assoc φ0, mapBdIsoX_sndX,
        ← assoc, star_fstX_star_mapBdIsoX]
      change Φ.F.map (J.star (fstX X.φ (N - r + 1) (N - r) (down_rel_succ _))) ≫
          Φ.F.map (X.bdφ.f r) ≫ Φ.F.map (sndX X.φ (r + 1)) = _
      simp only [← Φ.F.map_comp]; simp [Φ.map_star]; erw [star_fstX_bdφ_f_sndX (X.map Φ) r]; rfl
    · simp only [comp_f, dualHom_f, LTheory.InvFunctor.mapDual_f, mapBdIso_hom_f]
      change J'.star (sndX (X.map Φ).φ (N - r + 1)) ≫
          (J'.star (X.mapBdIsoX Φ (N - r)).hom ≫ φ0 ≫ (X.mapBdIsoX Φ r).hom) ≫
          sndX (X.map Φ).φ (r + 1) = _
      rw [assoc (J'.star (X.mapBdIsoX Φ (N - r)).hom), assoc φ0, mapBdIsoX_sndX,
        ← assoc, star_sndX_star_mapBdIsoX]
      change Φ.F.map (J.star (sndX X.φ (N - r + 1))) ≫
          Φ.F.map (X.bdφ.f r) ≫ Φ.F.map (sndX X.φ (r + 1)) = _
      simp only [← Φ.F.map_comp]; simp [Φ.map_star]; erw [star_sndX_bdφ_f_sndX (X.map Φ) r]; rfl

lemma mapBdIso_hom_comp_bdJ :
    (X.mapBdIso Φ).hom ≫ (X.map Φ).bdJ = Φ.mapH X.bdJ ≫ (Φ.mapDualIso (N + 1) X.C).hom := by
  ext r
  simp [Φ.map_star]
  erw [comp_id, mapBdIsoX_fstX_assoc]
  rfl

private def boundaryMap (h : LTheory.SupportedIn X.p 1 (N + 1)) :
    LTheory.SymPoincare.HomotopyIsometry ((X.boundary h).map Φ)
      ((X.map Φ).boundary (supportedIn_map Φ h)) :=
  .ofIso (X.mapBdIso Φ) (X.mapBdIso_hom_comp_bdP Φ) (X.mapBdIso_bdφ Φ)

lemma boundary_map_isometric (h : LTheory.SupportedIn X.p 1 (N + 1)) :
    LTheory.SymPoincare.Isometric ((X.boundary h).map Φ) ((X.map Φ).boundary (supportedIn_map Φ h)) :=
  ⟨X.boundaryMap Φ h⟩

@[simp]
lemma boundaryPair_map_bd (h : LTheory.SupportedIn X.p 1 (N + 1)) :
    ((X.boundaryPair h).map Φ).bd = (X.boundary h).map Φ := rfl

end SymComplex

end Map

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.GlueKar
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex homotopyCofiber
  HSFormal.Compression

noncomputable section

universe v u

variable {V : Type u} [Category.{v} V] [Preadditive V]

section Middle

variable [HasBinaryBiproducts V] {K M Q : ChainComplex V ℤ} {i : K ⟶ M} {q : M ⟶ Q}
  (S : LTheory.DegreewiseSplit i q)

private def DegreewiseSplit.contractionMiddle (hK : Homotopy (𝟙 K) 0) (hQ : Homotopy (𝟙 Q) 0) :
    Homotopy (𝟙 M) 0 :=
  LTheory.homotopyCongr (Homotopy.nullHomotopy' fun a b _ ↦ S.t a ≫ hK.hom a b ≫ i.f b +
    q.f a ≫ hQ.hom a b ≫ S.s b -
      q.f a ≫ hQ.hom a b ≫ S.s b ≫ M.d b a ≫ S.t a ≫ hK.hom a b ≫ i.f b) (by
      ext n
      rw [Homotopy.nullHomotopicMap'_f (down_rel_succ n) (down_rel_pred n)]
      have cK := contraction_comm hK n (n - 1) (n + 1) (down_rel_pred n) (down_rel_succ n)
      have cQ := contraction_comm hQ n (n - 1) (n + 1) (down_rel_pred n) (down_rel_succ n)
      have e₁ := S.d_t n (n - 1)
      have e₄ := S.s_d (n + 1) n
      have e₇ := S.s_d_t_d (n + 1) n (n - 1)
      have e₃ : M.d n (n - 1) ≫ q.f (n - 1) = q.f n ≫ Q.d n (n - 1) := (q.comm _ _).symm
      have e₂ : i.f (n + 1) ≫ M.d (n + 1) n = K.d (n + 1) n ≫ i.f n := i.comm _ _
      have eK : hK.hom n (n + 1) ≫ K.d (n + 1) n ≫ i.f n =
          i.f n - K.d n (n - 1) ≫ hK.hom (n - 1) n ≫ i.f n := by
        have := congrArg (· ≫ i.f n) cK
        simp only [id_comp, add_comp, assoc] at this
        exact eq_sub_of_add_eq' this.symm
      have tK : S.t n ≫ i.f n = S.t n ≫ K.d n (n - 1) ≫ hK.hom (n - 1) n ≫ i.f n +
          S.t n ≫ hK.hom n (n + 1) ≫ K.d (n + 1) n ≫ i.f n := by
        have := congrArg (fun x ↦ S.t n ≫ x ≫ i.f n) cK
        simpa only [id_comp, add_comp, comp_add, assoc] using this
      have sQ : q.f n ≫ S.s n = q.f n ≫ Q.d n (n - 1) ≫ hQ.hom (n - 1) n ≫ S.s n +
          q.f n ≫ hQ.hom n (n + 1) ≫ Q.d (n + 1) n ≫ S.s n := by
        have := congrArg (fun x ↦ q.f n ≫ x ≫ S.s n) cQ
        simpa only [id_comp, add_comp, comp_add, assoc] using this
      have θQ (Z : V) (x : Q.X n ⟶ Z) : x = Q.d n (n - 1) ≫ hQ.hom (n - 1) n ≫ x +
          hQ.hom n (n + 1) ≫ Q.d (n + 1) n ≫ x := by
        conv_lhs => rw [← id_comp x, cQ]
        simp only [add_comp, assoc]
      have eA : M.d n (n - 1) ≫ S.t (n - 1) ≫ hK.hom (n - 1) n ≫ i.f n +
          S.t n ≫ hK.hom n (n + 1) ≫ i.f (n + 1) ≫ M.d (n + 1) n =
          S.t n ≫ i.f n + q.f n ≫ S.s n ≫ M.d n (n - 1) ≫ S.t (n - 1) ≫ hK.hom (n - 1) n ≫
            i.f n := by
        conv_lhs => rw [← assoc (M.d n (n - 1)), e₁, e₂]
        rw [tK]
        simp only [add_comp, assoc]
        abel
      have eB : M.d n (n - 1) ≫ q.f (n - 1) ≫ hQ.hom (n - 1) n ≫ S.s n +
          q.f n ≫ hQ.hom n (n + 1) ≫ S.s (n + 1) ≫ M.d (n + 1) n =
          q.f n ≫ S.s n + q.f n ≫ hQ.hom n (n + 1) ≫ S.s (n + 1) ≫ M.d (n + 1) n ≫ S.t n ≫
            i.f n := by
        conv_lhs => rw [← assoc (M.d n (n - 1)), e₃, e₄]
        rw [sQ]
        simp only [comp_add, assoc]
        abel
      have eC : M.d n (n - 1) ≫ q.f (n - 1) ≫ hQ.hom (n - 1) n ≫ S.s n ≫ M.d n (n - 1) ≫
          S.t (n - 1) ≫ hK.hom (n - 1) n ≫ i.f n +
          q.f n ≫ hQ.hom n (n + 1) ≫ S.s (n + 1) ≫ M.d (n + 1) n ≫ S.t n ≫ hK.hom n (n + 1) ≫
            i.f (n + 1) ≫ M.d (n + 1) n =
          q.f n ≫ S.s n ≫ M.d n (n - 1) ≫ S.t (n - 1) ≫ hK.hom (n - 1) n ≫ i.f n +
            q.f n ≫ hQ.hom n (n + 1) ≫ S.s (n + 1) ≫ M.d (n + 1) n ≫ S.t n ≫ i.f n := by
        have e₇' : S.s (n + 1) ≫ M.d (n + 1) n ≫ S.t n ≫ K.d n (n - 1) ≫ hK.hom (n - 1) n ≫
            i.f n = -(Q.d (n + 1) n ≫ S.s n ≫ M.d n (n - 1) ≫ S.t (n - 1) ≫ hK.hom (n - 1) n ≫
            i.f n) := by
          simp only [← assoc] at e₇ ⊢
          rw [e₇, neg_comp, neg_comp]
        conv_lhs => rw [← assoc (M.d n (n - 1)), e₃, e₂, eK]
        conv_rhs => rw [θQ _ (S.s n ≫ M.d n (n - 1) ≫ S.t (n - 1) ≫ hK.hom (n - 1) n ≫ i.f n)]
        simp only [comp_sub, comp_add, assoc, e₇', comp_neg]
        abel
      have hsum := sub_eq_zero.mpr (congr_arg₂ (fun x y => x - y) (congr_arg₂ (· + ·) eA eB) eC)
      beta_reduce at hsum
      simp only [comp_add, comp_sub, add_comp, sub_comp, assoc, id_f]
      rw [← S.total n, ← sub_eq_zero]
      refine Eq.trans ?_ hsum
      abel) (by simp)

variable {K' M' Q' : ChainComplex V ℤ} {i' : K' ⟶ M'} {q' : M' ⟶ Q'} (S' : LTheory.DegreewiseSplit i' q')

protected def homotopyEquivMiddle (el : HomotopyEquiv K K') (er : HomotopyEquiv Q Q') (m : M ⟶ M')
    (h₁ : i ≫ m = el.hom ≫ i') (h₂ : q ≫ er.hom = m ≫ q') : HomotopyEquiv M M' :=
  LTheory.homotopyEquivOfCone ((S.cone S' h₁ h₂).contractionMiddle (LTheory.coneContraction el)
    (LTheory.coneContraction er))

@[simp]
lemma homotopyEquivMiddle_hom (el : HomotopyEquiv K K') (er : HomotopyEquiv Q Q') (m : M ⟶ M')
    (h₁ : i ≫ m = el.hom ≫ i') (h₂ : q ≫ er.hom = m ≫ q') :
    (LTheory.homotopyEquivMiddle S S' el er m h₁ h₂).hom = m := rfl

end Middle

section Kar

open Idempotents

variable {X Y Z : ChainComplex V ℤ} {e : X ⟶ X} {e' : Y ⟶ Y} {e'' : Z ⟶ Z}

@[simp]
lemma idem_f (he : e ≫ e = e) (r : ℤ) : e.f r ≫ e.f r = e.f r := by rw [← comp_f, he]

@[simp] lemma idem_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {X : ChainComplex.{_lu0, _lu1, 0} V ℤ} {e : Quiver.Hom.{_lu0, max _lu1 _lu0} X X}, Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} e e) e → ∀ (r : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} X r) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} e r) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} e r) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} e r) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.idem_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma kar_left {f : X ⟶ Y} (he : e ≫ e = e) (hf : e ≫ f ≫ e' = f) : e ≫ f = f :=
  calc e ≫ f = e ≫ e ≫ f ≫ e' := by rw [hf]
  _ = e ≫ f ≫ e' := by rw [← assoc, he]
  _ = f := hf

lemma kar_right {f : X ⟶ Y} (he' : e' ≫ e' = e') (hf : e ≫ f ≫ e' = f) : f ≫ e' = f :=
  calc f ≫ e' = (e ≫ f ≫ e') ≫ e' := by rw [hf]
  _ = e ≫ f ≫ e' := by simp only [assoc, he']
  _ = f := hf

lemma kar_left_f {f : X ⟶ Y} (he : e ≫ e = e) (hf : e ≫ f ≫ e' = f) (r : ℤ) :
    e.f r ≫ f.f r = f.f r := by
  rw [← comp_f, kar_left he hf]

lemma kar_left_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {X Y : ChainComplex.{_lu0, _lu1, 0} V ℤ} {e : Quiver.Hom.{_lu0, max _lu1 _lu0} X X} {e' : Quiver.Hom.{_lu0, max _lu1 _lu0} Y Y} {f : Quiver.Hom.{_lu0, max _lu1 _lu0} X Y}, Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} e e) e → Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} e (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} f e')) f → ∀ (r : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} Y r) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} e r) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} f r) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} f r) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.kar_left_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma kar_right_f {f : X ⟶ Y} (he' : e' ≫ e' = e') (hf : e ≫ f ≫ e' = f) (r : ℤ) :
    f.f r ≫ e'.f r = f.f r := by
  rw [← comp_f, kar_right he' hf]

lemma kar_right_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {X Y : ChainComplex.{_lu0, _lu1, 0} V ℤ} {e : Quiver.Hom.{_lu0, max _lu1 _lu0} X X} {e' : Quiver.Hom.{_lu0, max _lu1 _lu0} Y Y} {f : Quiver.Hom.{_lu0, max _lu1 _lu0} X Y}, Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} e' e') e' → Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} e (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} f e')) f → ∀ (r : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} Y r) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} f r) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} e' r) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} f r) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.kar_right_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma kar_f {f : X ⟶ Y} (hf : e ≫ f ≫ e' = f) (r : ℤ) : e.f r ≫ f.f r ≫ e'.f r = f.f r := by
  rw [← comp_f, ← comp_f, hf]

variable (e) in

private abbrev karCx (he : e ≫ e = e) : ChainComplex (Karoubi V) ℤ where
  X r := ⟨X.X r, e.f r, idem_f he r⟩
  d r r' := ⟨e.f r ≫ X.d r r', by simp [e.comm_assoc, he]⟩
  shape r r' h := by ext; simp [X.shape r r' h]
  d_comp_d' r r' r'' _ _ := by ext; simp [e.comm_assoc]

@[simp]
lemma karCx_X_p (he : e ≫ e = e) (r : ℤ) : ((karCx e he).X r).p = e.f r := rfl

@[simp]
lemma karCx_d_f (he : e ≫ e = e) (r r' : ℤ) : ((karCx e he).d r r').f = e.f r ≫ X.d r r' := rfl

private def karMap (he : e ≫ e = e) (he' : e' ≫ e' = e') (f : X ⟶ Y) (hf : e ≫ f ≫ e' = f) :
    karCx e he ⟶ karCx e' he' where
  f r := ⟨f.f r, kar_f hf r⟩
  comm' r r' _ := by
    ext
    simp only [Karoubi.comp_f, karCx_d_f, assoc]
    rw [← Hom.comm, kar_left_f_assoc he hf, kar_right_f_assoc he' hf]

@[simp]
lemma karMap_f_f (he : e ≫ e = e) (he' : e' ≫ e' = e') (f : X ⟶ Y) (hf : e ≫ f ≫ e' = f)
    (r : ℤ) : ((karMap he he' f hf).f r).f = f.f r := rfl

lemma kar_comp (he : e ≫ e = e) (he'' : e'' ≫ e'' = e'') {f : X ⟶ Y} (hf : e ≫ f ≫ e' = f) {g : Y ⟶ Z} (hg : e' ≫ g ≫ e'' = g) :
    e ≫ (f ≫ g) ≫ e'' = f ≫ g := by
  rw [assoc, kar_right he'' hg, ← assoc, kar_left he hf]

variable (he : e ≫ e = e) (he' : e' ≫ e' = e') (he'' : e'' ≫ e'' = e'')

lemma karMap_comp (f : X ⟶ Y) (hf : e ≫ f ≫ e' = f) (g : Y ⟶ Z) (hg : e' ≫ g ≫ e'' = g) :
    karMap he he' f hf ≫ karMap he' he'' g hg = karMap he he'' (f ≫ g) (kar_comp he he'' hf hg) := by
  ext; rfl

lemma karMap_id : karMap he he e (by simp [he]) = 𝟙 _ := by
  ext; rfl

lemma karMap_congr {f g : X ⟶ Y} (hf : e ≫ f ≫ e' = f) (hg : e ≫ g ≫ e' = g) (h : f = g) :
    karMap he he' f hf = karMap he he' g hg := by
  subst h; rfl

private def ofKar (g : karCx e he ⟶ karCx e' he') : X ⟶ Y where
  f r := (g.f r).f
  comm' r r' _ := by
    have := congrArg Karoubi.Hom.f (g.comm r r')
    simp only [karCx_d_f, Karoubi.comp_f, assoc] at this
    have h₁ : e.f r ≫ X.d r r' ≫ (g.f r').f = X.d r r' ≫ (g.f r').f := by
      rw [← assoc, Hom.comm, assoc]
      congr 1
      exact Karoubi.p_comp (g.f r')
    have h₂ : (g.f r).f ≫ e'.f r = (g.f r).f := Karoubi.comp_p (g.f r)
    rw [← h₁, ← this, reassoc_of% h₂]

@[simp]
lemma ofKar_f (g : karCx e he ⟶ karCx e' he') (r : ℤ) : (ofKar he he' g).f r = (g.f r).f := rfl

lemma ofKar_kar (g : karCx e he ⟶ karCx e' he') : e ≫ ofKar he he' g ≫ e' = ofKar he he' g := by
  ext r
  exact (g.f r).comm

lemma karMap_ofKar (g : karCx e he ⟶ karCx e' he') :
    karMap he he' (ofKar he he' g) (ofKar_kar he he' g) = g := by
  ext; rfl

private def karHomotopy' {f g : X ⟶ Y} (hf : e ≫ f ≫ e' = f) (hg : e ≫ g ≫ e' = g) (H : Homotopy f g) :
    Homotopy (karMap he he' f hf) (karMap he he' g hg) where
  hom i j := ⟨e.f i ≫ H.hom i j ≫ e'.f j, by simp [he, he']⟩
  zero i j h := by ext; simp [H.zero i j h]
  comm i := by
    have h := H.comm i
    rw [dNext_eq _ (down_rel_pred i), prevD_eq _ (down_rel_succ i)] at h ⊢
    ext
    have h' := congrArg (fun x ↦ e.f i ≫ x ≫ e'.f i) h
    simp only [comp_add, add_comp, assoc, kar_f hf, kar_f hg] at h'
    simp only [karMap_f_f, add_def, Karoubi.comp_f, karCx_d_f, assoc]
    rw [h', ← Hom.comm_assoc e, idem_f_assoc he, ← Hom.comm e', idem_f_assoc he']

private def homotopyOfKar {f g : X ⟶ Y} (hf : e ≫ f ≫ e' = f) (hg : e ≫ g ≫ e' = g)
    (H : Homotopy (karMap he he' f hf) (karMap he he' g hg)) : Homotopy f g where
  hom i j := (H.hom i j).f
  zero i j h := by rw [H.zero i j h]; rfl
  comm i := by
    have h := congrArg Karoubi.Hom.f (H.comm i)
    rw [dNext_eq _ (down_rel_pred i), prevD_eq _ (down_rel_succ i)] at h ⊢
    simp only [karMap_f_f, add_def, Karoubi.comp_f, karCx_d_f, assoc] at h
    have h₁ : e.f (i - 1) ≫ (H.hom (i - 1) i).f = (H.hom (i - 1) i).f :=
      Karoubi.p_comp (H.hom (i - 1) i)
    have h₂ : (H.hom i (i + 1)).f ≫ e'.f (i + 1) = (H.hom i (i + 1)).f :=
      Karoubi.comp_p (H.hom i (i + 1))
    rw [h, Hom.comm_assoc, h₁, reassoc_of% h₂]

theorem isKarEquiv_iff {f : X ⟶ Y} (hf : e ≫ f ≫ e' = f) :
    LTheory.IsKarEquiv e e' f ↔ ∃ E : HomotopyEquiv (karCx e he) (karCx e' he'), E.hom = karMap he he' f hf := by
  constructor
  · rintro ⟨g, hg, ⟨H₁⟩, ⟨H₂⟩⟩
    refine ⟨⟨karMap he he' f hf, karMap he' he g hg,
      LTheory.homotopyCongr (karHomotopy' he he (kar_comp he he hf hg) (by simp [he]) H₂)
        (karMap_comp he he' he _ _ _ _).symm (karMap_id he),
      LTheory.homotopyCongr (karHomotopy' he' he' (kar_comp he' he' hg hf) (by simp [he']) H₁)
        (karMap_comp he' he he' _ _ _ _).symm (karMap_id he')⟩, rfl⟩
  · rintro ⟨E, hE⟩
    have hinv := karMap_ofKar he' he E.inv
    refine ⟨ofKar he' he E.inv, ofKar_kar he' he E.inv, ⟨homotopyOfKar he' he'
      (kar_comp he' he' (ofKar_kar he' he E.inv) hf) (by simp [he']) (LTheory.homotopyCongr
        E.homotopyInvHomId ?_ (karMap_id he').symm)⟩, ⟨homotopyOfKar he he
      (kar_comp he he hf (ofKar_kar he' he E.inv)) (by simp [he]) (LTheory.homotopyCongr
        E.homotopyHomInvId ?_ (karMap_id he).symm)⟩⟩
    · rw [hE]
      conv_lhs => rw [← hinv]
      exact karMap_comp he' he he' _ _ _ _
    · rw [hE]
      conv_lhs => rw [← hinv]
      exact karMap_comp he he' he _ _ _ _

end Kar

section KarSplit

variable {K M Q K' M' Q' : ChainComplex V ℤ} {eK : K ⟶ K} {eM : M ⟶ M} {eQ : Q ⟶ Q}
  {eK' : K' ⟶ K'} {eM' : M' ⟶ M'} {eQ' : Q' ⟶ Q'}

variable (eK eM eQ) in

protected structure KarSplit (i : K ⟶ M) (q : M ⟶ Q) where
  t : ∀ n, M.X n ⟶ K.X n
  s : ∀ n, Q.X n ⟶ M.X n
  t_kar : ∀ n, eM.f n ≫ t n ≫ eK.f n = t n
  s_kar : ∀ n, eQ.f n ≫ s n ≫ eM.f n = s n
  it : ∀ n, i.f n ≫ t n = eK.f n
  sq : ∀ n, s n ≫ q.f n = eQ.f n
  total : ∀ n, t n ≫ i.f n + q.f n ≫ s n = eM.f n

variable {i : K ⟶ M} {q : M ⟶ Q} {i' : K' ⟶ M'} {q' : M' ⟶ Q'}

open Idempotents in

protected def KarSplit.toKaroubi (S : LTheory.KarSplit eK eM eQ i q) (heK : eK ≫ eK = eK) (heM : eM ≫ eM = eM)
    (heQ : eQ ≫ eQ = eQ) (hi : eK ≫ i ≫ eM = i) (hq : eM ≫ q ≫ eQ = q) :
    LTheory.DegreewiseSplit (karMap heK heM i hi) (karMap heM heQ q hq) where
  t n := ⟨S.t n, S.t_kar n⟩
  s n := ⟨S.s n, S.s_kar n⟩
  it n := by ext; exact S.it n
  sq n := by ext; exact S.sq n
  total n := by ext; exact S.total n

variable [HasFiniteBiproducts V]

theorem isKarEquiv_middle (heK : eK ≫ eK = eK) (heM : eM ≫ eM = eM) (heQ : eQ ≫ eQ = eQ)
    (heK' : eK' ≫ eK' = eK') (heM' : eM' ≫ eM' = eM') (heQ' : eQ' ≫ eQ' = eQ')
    (hi : eK ≫ i ≫ eM = i) (hq : eM ≫ q ≫ eQ = q) (hi' : eK' ≫ i' ≫ eM' = i')
    (hq' : eM' ≫ q' ≫ eQ' = q') (S : LTheory.KarSplit eK eM eQ i q) (S' : LTheory.KarSplit eK' eM' eQ' i' q')
    {l : K ⟶ K'} {m : M ⟶ M'} {r : Q ⟶ Q'} (hl : eK ≫ l ≫ eK' = l) (hm : eM ≫ m ≫ eM' = m)
    (hr : eQ ≫ r ≫ eQ' = r) (h₁ : i ≫ m = l ≫ i') (h₂ : q ≫ r = m ≫ q')
    (el : LTheory.IsKarEquiv eK eK' l) (er : LTheory.IsKarEquiv eQ eQ' r) : LTheory.IsKarEquiv eM eM' m := by
  haveI : HasBinaryBiproducts (Idempotents.Karoubi V) := hasBinaryBiproducts_of_finite_biproducts _
  obtain ⟨El, hEl⟩ := (isKarEquiv_iff heK heK' hl).1 el
  obtain ⟨Er, hEr⟩ := (isKarEquiv_iff heQ heQ' hr).1 er
  refine (isKarEquiv_iff heM heM' hm).2 ⟨LTheory.homotopyEquivMiddle (S.toKaroubi heK heM heQ hi hq)
    (S'.toKaroubi heK' heM' heQ' hi' hq') El Er (karMap heM heM' m hm) ?_ ?_, rfl⟩
  · rw [hEl, karMap_comp, karMap_comp]
    exact karMap_congr _ _ _ _ h₁
  · rw [hEr, karMap_comp, karMap_comp]
    exact karMap_congr _ _ _ _ h₂

end KarSplit

section Dual

variable (J : Compression.StrictInvolution V) (N : ℤ)

variable {K M Q : ChainComplex V ℤ} {eK : K ⟶ K} {eM : M ⟶ M} {eQ : Q ⟶ Q} {i : K ⟶ M}
  {q : M ⟶ Q}

protected def KarSplit.dual (S : LTheory.KarSplit eK eM eQ i q) :
    LTheory.KarSplit (Compression.dualHom J N eQ) (Compression.dualHom J N eM) (Compression.dualHom J N eK) (Compression.dualHom J N q)
      (Compression.dualHom J N i) where
  t n := J.star (S.s (N - n))
  s n := J.star (S.t (N - n))
  t_kar n := by simp only [dualHom_f, ← J.star_comp, assoc, S.s_kar]
  s_kar n := by simp only [dualHom_f, ← J.star_comp, assoc, S.t_kar]
  it n := by simp only [dualHom_f, ← J.star_comp, S.sq]
  sq n := by simp only [dualHom_f, ← J.star_comp, S.it]
  total n := by
    simp only [dualHom_f, ← J.star_comp, ← J.star_add]
    rw [add_comm, S.total]

variable {J N}

lemma dualHom_idem {X : ChainComplex V ℤ} {e : X ⟶ X} (he : e ≫ e = e) :
    Compression.dualHom J N e ≫ Compression.dualHom J N e = Compression.dualHom J N e := by
  rw [← dualHom_comp, he]

lemma dualHom_kar {X Y : ChainComplex V ℤ} {e : X ⟶ X} {e' : Y ⟶ Y} {f : X ⟶ Y}
    (hf : e ≫ f ≫ e' = f) : Compression.dualHom J N e' ≫ Compression.dualHom J N f ≫ Compression.dualHom J N e = Compression.dualHom J N f := by
  rw [← dualHom_comp, ← dualHom_comp, assoc, hf]

lemma IsKarEquiv.dualHom {X Y : ChainComplex V ℤ} {e : X ⟶ X} {e' : Y ⟶ Y} {f : X ⟶ Y}
    (h : LTheory.IsKarEquiv e e' f) :
    LTheory.IsKarEquiv (HSFormal.Compression.dualHom J N e') (HSFormal.Compression.dualHom J N e)
      (HSFormal.Compression.dualHom J N f) := by
  obtain ⟨g, hg, ⟨H₁⟩, ⟨H₂⟩⟩ := h
  exact ⟨HSFormal.Compression.dualHom J N g, dualHom_kar hg,
    ⟨LTheory.homotopyCongr (Compression.dualHomotopy J N H₂) (dualHom_comp _ _ _ _) rfl⟩,
    ⟨LTheory.homotopyCongr (Compression.dualHomotopy J N H₁) (dualHom_comp _ _ _ _) rfl⟩⟩

lemma isKarEquiv_bidual {X : ChainComplex V ℤ} {e : X ⟶ X} (he : e ≫ e = e) :
    LTheory.IsKarEquiv (HSFormal.Compression.dualHom J N (HSFormal.Compression.dualHom J N e)) e
      (LTheory.bidual J N X).hom := by
  refine ⟨e ≫ (LTheory.bidual J N X).inv, ?_, ⟨Homotopy.ofEq ?_⟩, ⟨Homotopy.ofEq ?_⟩⟩
  · rw [← cancel_mono (LTheory.bidual J N X).hom]
    simp [dualHom_dualHom_comp_bidual_hom, he]
  · simp
  · rw [← assoc, ← dualHom_dualHom_comp_bidual_hom, assoc, Iso.hom_inv_id, comp_id]

lemma IsKarEquiv.transposeHom {X Y : ChainComplex V ℤ} {e : X ⟶ X} {e' : Y ⟶ Y}
    {f : Compression.dualComplex J N X ⟶ Y} (he : e ≫ e = e) (he' : e' ≫ e' = e')
    (h : LTheory.IsKarEquiv (HSFormal.Compression.dualHom J N e) e' f) :
    LTheory.IsKarEquiv (HSFormal.Compression.dualHom J N e') e (HSFormal.LTheory.transposeHom J N f) :=
  h.dualHom.comp (isKarEquiv_bidual he) (dualHom_idem he') (dualHom_idem (dualHom_idem he)) he

end Dual

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.GlueHomotopy
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex homotopyCofiber
  HSFormal.Compression

noncomputable section

universe v u

variable {V : Type u} [Category.{v} V] [Preadditive V] {J : Compression.StrictInvolution V} {N : ℤ}

section TransposeConj

variable {B D U : ChainComplex V ℤ}

lemma transposeHomFamily_conjMap (ι : D ⟶ U) (h : ∀ i k, (Compression.dualComplex J N D).X i ⟶ D.X k) :
    LTheory.transposeHomFamily J N (C := U) (D := U)
        (fun i k ↦ (Compression.dualHom J N ι).f i ≫ h i k ≫ ι.f k) =
      fun i k ↦ (Compression.dualHom J N ι).f i ≫ LTheory.transposeHomFamily J N h i k ≫ ι.f k := by
  funext r r'
  simp only [LTheory.transposeHomFamily, dualHom_f, J.star_comp, J.star_star, bidual_hom_f,
    Linear.units_smul_comp, Linear.comp_units_smul, assoc, f_comp_eqToHom ι (sub_sub_cancel N r')]

lemma IsSymmHomotopy.conjMap {φ φ' : Compression.dualComplex J N D ⟶ D} {H : Homotopy φ φ'}
    (hH : LTheory.IsSymmHomotopy J N H) (ι : D ⟶ U) :
    LTheory.IsSymmHomotopy J N ((H.compRight ι).compLeft (Compression.dualHom J N ι)) := by
  rw [LTheory.IsSymmHomotopy, transposeHomotopy_hom] at hH ⊢
  have e : ((H.compRight ι).compLeft (Compression.dualHom J N ι)).hom =
      fun i k ↦ (Compression.dualHom J N ι).f i ≫ H.hom i k ≫ ι.f k := by
    funext i k; simp
  rw [e, transposeHomFamily_conjMap, hH]

lemma dualHomotopy_compLeft_hom {C : ChainComplex V ℤ} {f g : D ⟶ U} (H : Homotopy f g)
    (e : C ⟶ D) (r r' : ℤ) :
    (Compression.dualHomotopy J N (H.compLeft e)).hom r r' =
      (Compression.dualHomotopy J N H).hom r r' ≫ (Compression.dualHom J N e).f r' := by
  simp [J.star_comp]

lemma dualHomotopy_trans_hom {f g h : D ⟶ U} (H₁ : Homotopy f g) (H₂ : Homotopy g h) (r r' : ℤ) :
    (Compression.dualHomotopy J N (H₁.trans H₂)).hom r r' =
      (Compression.dualHomotopy J N H₁).hom r r' + (Compression.dualHomotopy J N H₂).hom r r' := by
  simp [J.star_add]

variable (ψ : Compression.dualComplex J N B ⟶ B) {f f' : B ⟶ U} (K : Homotopy f f')

lemma conjHomotopy_refl_hom (i k : ℤ) :
    (LTheory.conjHomotopy K (Homotopy.refl ψ)).hom i k =
      (Compression.dualHomotopy J N K).hom i k ≫ ψ.f k ≫ f.f k + (Compression.dualHom J N f').f i ≫ ψ.f i ≫ K.hom i k := by
  simp [LTheory.conjHomotopy, Homotopy.comp]

lemma transposeHomotopy_conjHomotopy_hom (hψ : LTheory.IsStrictSymm J N ψ) (i k : ℤ) :
    (LTheory.transposeHomotopy J N (LTheory.conjHomotopy K (Homotopy.refl ψ))).hom i k =
      (Compression.dualHom J N f).f i ≫ ψ.f i ≫ K.hom i k + (Compression.dualHomotopy J N K).hom i k ≫ ψ.f k ≫ f'.f k := by
  have hψ' (r : ℤ) : (Compression.dualHom J N ψ).f r ≫ (LTheory.bidual J N B).hom.f r = ψ.f r := by
    rw [← comp_f]; exact congrArg (fun φ ↦ φ.f r) hψ
  have hf' : (Compression.dualHom J N (Compression.dualHom J N f')).f k ≫ (LTheory.bidual J N U).hom.f k =
      (LTheory.bidual J N B).hom.f k ≫ f'.f k := by
    rw [← comp_f, dualHom_dualHom_comp_bidual_hom, comp_f]
  simp only [LTheory.transposeHomotopy, Homotopy.compRight_hom, LTheory.conjHomotopy, Homotopy.comp,
    dualHomotopy_trans_hom, dualHomotopy_compRight_hom, dualHomotopy_compLeft_hom, add_comp,
    assoc, dualHomotopy_dualHomotopy_hom_comp, comp_f, dualHom_comp, hf']
  simp only [Homotopy.refl, Homotopy.ofEq, dualHomotopy_hom, Pi.zero_apply, J.star_zero,
    smul_zero, zero_comp, comp_zero, zero_add, ← assoc, hψ']

protected def conjL (i k : ℤ) : (Compression.dualComplex J N U).X i ⟶ U.X k :=
  (Compression.dualHomotopy J N K).hom i (i + 1) ≫ ψ.f (i + 1) ≫ K.hom (i + 1) k

lemma conjHomotopy_sub_transpose (hψ : LTheory.IsStrictSymm J N ψ) (i i₀ i₁ i₂ : ℤ) (h₀ : i₀ + 1 = i)
    (h₁ : i + 1 = i₁) (h₂ : i₁ + 1 = i₂) :
    (LTheory.conjHomotopy K (Homotopy.refl ψ)).hom i i₁ -
        (LTheory.transposeHomotopy J N (LTheory.conjHomotopy K (Homotopy.refl ψ))).hom i i₁ =
      LTheory.conjL ψ K i i₂ ≫ U.d i₂ i₁ - (Compression.dualComplex J N U).d i i₀ ≫ LTheory.conjL ψ K i₀ i₁ := by
  subst h₀ h₁ h₂
  rw [conjHomotopy_refl_hom, transposeHomotopy_conjHomotopy_hom ψ K hψ]
  have cK := homotopy_comm K (i₀ + 1 + 1) (i₀ + 1) (i₀ + 1 + 1 + 1) (by simp) (by simp)
  have cD := homotopy_comm (Compression.dualHomotopy J N K) (i₀ + 1) i₀ (i₀ + 1 + 1) (by simp) (by simp)
  have cψ : (Compression.dualComplex J N B).d (i₀ + 1 + 1) (i₀ + 1) ≫ ψ.f (i₀ + 1) =
      ψ.f (i₀ + 1 + 1) ≫ B.d (i₀ + 1 + 1) (i₀ + 1) := (ψ.comm _ _).symm
  rw [cK, cD]
  simp only [LTheory.conjL, add_comp, comp_add, assoc, reassoc_of% cψ]
  abel

end TransposeConj

section RelTopDiff

variable {C D : ChainComplex V ℤ} {j : C ⟶ D} {φ : Compression.dualComplex J N C ⟶ C}
  (H₁ H₂ : Homotopy (Compression.dualHom J N j ≫ φ ≫ j) 0)

protected def relTopDiff : Compression.dualComplex J (N + 1) D ⟶ D where
  f r := LTheory.relTop H₁ r - LTheory.relTop H₂ r
  comm' r r' h := by
    rw [sub_comp, relTop_comm H₁ r r' h, relTop_comm H₂ r r' h, comp_sub]
    abel

@[simp]
lemma relTopDiff_f (r : ℤ) : (LTheory.relTopDiff H₁ H₂).f r = LTheory.relTop H₁ r - LTheory.relTop H₂ r := rfl

variable [HasBinaryBiproducts V]

lemma relDuality_eq_add :
    LTheory.relDuality H₁ = LTheory.relDuality H₂ + Compression.dualHom J (N + 1) (inr j) ≫ LTheory.relTopDiff H₁ H₂ := by
  ext r
  simp only [relDuality_f, add_f_apply, comp_f, dualHom_f, inr_f, relTopDiff_f, comp_sub]
  abel

private def relDualityHomotopy (hΔ : Homotopy (LTheory.relTopDiff H₁ H₂) 0) :
    Homotopy (LTheory.relDuality H₁) (LTheory.relDuality H₂) :=
  LTheory.homotopyCongr ((Homotopy.refl (LTheory.relDuality H₂)).add (hΔ.compLeft (Compression.dualHom J (N + 1) (inr j))))
    (relDuality_eq_add H₁ H₂).symm (by simp)

omit [HasBinaryBiproducts V] in

protected def relTopDiffHomotopy (L : ∀ i k, (Compression.dualComplex J N D).X i ⟶ D.X k)
    (hL : ∀ i i₀ i₁ i₂, i₀ + 1 = i → i + 1 = i₁ → i₁ + 1 = i₂ →
      H₁.hom i i₁ - H₂.hom i i₁ = L i i₂ ≫ D.d i₂ i₁ - (Compression.dualComplex J N D).d i i₀ ≫ L i₀ i₁) :
    Homotopy (LTheory.relTopDiff H₁ H₂) 0 :=
  LTheory.homotopyCongr (Homotopy.nullHomotopy' fun r r' _ ↦
    (D.XIsoOfEq (by omega : N + 1 - r = N - (r - 1))).hom ≫ L (r - 1) r') (by
      ext r
      rw [Homotopy.nullHomotopicMap'_f (down_rel_succ r) (down_rel_pred r)]
      have h := hL (r - 1) (r - 1 - 1) r (r + 1) (by omega) (by omega) (by omega)
      have e := XIsoOfEq_star_d (J := J) D (by omega : N + 1 - (r - 1) = N - (r - 1 - 1))
        (by omega : N + 1 - r = N - (r - 1))
      simp only [relTopDiff_f, LTheory.relTop]
      rw [← comp_sub, h]
      simp only [comp_sub, dualComplex_d, Linear.units_smul_comp, Linear.comp_units_smul,
        reassoc_of% e]
      rw [show (r - 1).negOnePow = -r.negOnePow by rw [Int.negOnePow_sub, Int.negOnePow_one]; simp]
      simp only [Units.neg_smul, sub_neg_eq_add, assoc]
      abel) rfl

end RelTopDiff

variable [HasBinaryBiproducts V]

section TransposeRelDuality

variable {C D : ChainComplex V ℤ} {j : C ⟶ D} {φ : Compression.dualComplex J N C ⟶ C}
  (H : Homotopy (Compression.dualHom J N j ≫ φ ≫ j) 0)

lemma eqToHom_sndX {a b : ℤ} (h : a = b) (h' : (LTheory.cone j).X a = (LTheory.cone j).X b) :
    eqToHom h' ≫ sndX j b = sndX j a ≫ eqToHom (congrArg D.X h) := by
  subst h; simp

lemma eqToHom_fstX {a b a' b' : ℤ} (h : a = b) (h' : (LTheory.cone j).X a = (LTheory.cone j).X b)
    (ha : (ComplexShape.down ℤ).Rel a a') (hb : (ComplexShape.down ℤ).Rel b b') :
    eqToHom h' ≫ fstX j b b' hb =
      fstX j a a' ha ≫ eqToHom (congrArg C.X (by simp at ha hb; omega : a' = b')) := by
  subst h
  obtain rfl : a' = b' := by simp at ha hb; omega
  simp

lemma star_relDuality_f (r : ℤ) :
    J.star ((LTheory.relDuality H).f r) = J.star (LTheory.relTop H r) ≫ inrX j (N + 1 - r) +
      (r + 1).negOnePow • J.star (j.f r) ≫ J.star (φ.f r) ≫ inlX j (N - r) (N + 1 - r)
        (down_rel_sub N r) := by
  simp [J.star_add, J.star_comp]

lemma transposeHom_relDuality_f_sndX (hH : LTheory.IsSymmHomotopy J N H) (r : ℤ) :
    (LTheory.transposeHom J (N + 1) (LTheory.relDuality H)).f r ≫ sndX j r = LTheory.relTop H r := by
  rw [transposeHom_f, Linear.units_smul_comp, assoc, eqToHom_sndX (sub_sub_cancel (N + 1) r),
    star_relDuality_f]
  simp only [add_comp, assoc, inrX_sndX_assoc, Linear.units_smul_comp, inlX_sndX_assoc, zero_comp,
    comp_zero, smul_zero, add_zero]
  exact relTop_transpose H hH r

omit [HasBinaryBiproducts V] in
lemma XIsoOfEq_star_j_star_φ {a b m : ℤ} (h : a = b) (e₁ : C.X (N - b) = C.X m)
    (e₂ : C.X (N - a) = C.X m) :
    (D.XIsoOfEq h).hom ≫ J.star (j.f b) ≫ J.star (φ.f b) ≫ eqToHom e₁ =
      J.star (j.f a) ≫ J.star (φ.f a) ≫ eqToHom e₂ := by
  subst h; simp

lemma transposeHom_relDuality_f_fstX (hφ : LTheory.IsStrictSymm J N φ) (r : ℤ) :
    (LTheory.transposeHom J (N + 1) (LTheory.relDuality H)).f r ≫ fstX j r (r - 1) (down_rel_pred r) =
      -((D.XIsoOfEq (by omega : N + 1 - r = N - (r - 1))).hom ≫ J.star (j.f (N - (r - 1))) ≫
        φ.f (r - 1)) := by
  rw [transposeHom_f, Linear.units_smul_comp, assoc,
    eqToHom_fstX (sub_sub_cancel (N + 1) r) _ (down_rel_sub N (N + 1 - r)), star_relDuality_f]
  simp only [add_comp, assoc, inrX_fstX_assoc, zero_comp, comp_zero, zero_add,
    Linear.units_smul_comp, inlX_fstX_assoc]
  have hφ' := congrArg (fun ψ ↦ ψ.f (r - 1)) hφ
  simp only [transposeHom_f] at hφ'
  rw [← hφ', Linear.comp_units_smul, Linear.comp_units_smul,
    XIsoOfEq_star_j_star_φ (e₂ := congrArg C.X (by omega)),
    smul_smul, ← Int.negOnePow_add, ← Units.neg_smul, ← Int.negOnePow_succ]
  congr 1
  exact negOnePow_eq_of_eq (N + 1 - r) (by ring)

lemma relDuality_kar {pB : C ⟶ C} {pD : D ⟶ D} (hpD : pD ≫ pD = pD) (h : pB ≫ j = j ≫ pD)
    (hj : j ≫ pD = j) (hφ : Compression.dualHom J N pB ≫ φ = φ)
    (hH : ∀ r r', (Compression.dualHom J N pD).f r ≫ H.hom r r' ≫ pD.f r' = H.hom r r') :
    Compression.dualHom J (N + 1) (LTheory.coneMap pB pD h) ≫ LTheory.relDuality H ≫ pD = LTheory.relDuality H := by
  have hL (r r' : ℤ) : (Compression.dualHom J N pD).f r ≫ H.hom r r' = H.hom r r' := by
    conv_lhs => rw [← hH]
    rw [← assoc, ← comp_f, ← dualHom_comp, hpD, hH]
  have hR (r r' : ℤ) : H.hom r r' ≫ pD.f r' = H.hom r r' := by
    conv_lhs => rw [← hH]
    rw [assoc, assoc, ← comp_f, hpD, hH]
  have hj' (r : ℤ) : j.f r ≫ pD.f r = j.f r := by rw [← comp_f, hj]
  rw [← assoc, dualHom_coneMap_comp_relDuality h H hφ hL]
  ext r
  simp [LTheory.relTop, hR, hj']

omit [HasBinaryBiproducts V] in

lemma transposeHom_kar {X Y : ChainComplex V ℤ} {e : X ⟶ X} {e' : Y ⟶ Y}
    {f : Compression.dualComplex J N X ⟶ Y} (hf : Compression.dualHom J N e ≫ f ≫ e' = f) :
    Compression.dualHom J N e' ≫ LTheory.transposeHom J N f ≫ e = LTheory.transposeHom J N f := by
  rw [← transposeHom_comp, hf]

end TransposeRelDuality

section CompressSplit

variable {K M Q K' M' Q' : ChainComplex V ℤ} {eK : K ⟶ K} {eM : M ⟶ M} {eQ : Q ⟶ Q}
  {eK' : K' ⟶ K'} {eM' : M' ⟶ M'} {eQ' : Q' ⟶ Q'} {i : K ⟶ M} {q : M ⟶ Q} {i' : K' ⟶ M'}
  {q' : M' ⟶ Q'}

omit [HasBinaryBiproducts V] in

private def KarSplit.compress (S : LTheory.KarSplit eK eM eQ i q) (heK : eK ≫ eK = eK) (heM : eM ≫ eM = eM)
    (heQ : eQ ≫ eQ = eQ) (hq : eM ≫ q = q ≫ eQ) : LTheory.KarSplit eK eM eQ (eK ≫ i) (eM ≫ q) where
  t := S.t
  s := S.s
  t_kar := S.t_kar
  s_kar := S.s_kar
  it n := by rw [comp_f, assoc, S.it, idem_f heK]
  sq n := by
    have : S.s n ≫ eM.f n = S.s n := by rw [← S.s_kar n]; simp [idem_f heM]
    rw [comp_f, reassoc_of% this, S.sq]
  total n := by
    have h₁ : S.t n ≫ eK.f n = S.t n := by rw [← S.t_kar n]; simp [idem_f heK]
    have h₂ : eQ.f n ≫ S.s n = S.s n := by rw [← S.s_kar n]; simp [idem_f_assoc heQ]
    have h₃ : eM.f n ≫ q.f n = q.f n ≫ eQ.f n := by rw [← comp_f, hq, comp_f]
    simp only [comp_f, assoc, reassoc_of% h₁, reassoc_of% h₃, h₂, S.total]

variable [HasFiniteBiproducts V]

omit [HasBinaryBiproducts V] in

theorem isKarEquiv_middle_of_comm (heK : eK ≫ eK = eK) (heM : eM ≫ eM = eM)
    (heQ : eQ ≫ eQ = eQ) (heK' : eK' ≫ eK' = eK') (heM' : eM' ≫ eM' = eM')
    (heQ' : eQ' ≫ eQ' = eQ') (hi : eK ≫ i = i ≫ eM) (hq : eM ≫ q = q ≫ eQ)
    (hi' : eK' ≫ i' = i' ≫ eM') (hq' : eM' ≫ q' = q' ≫ eQ') (S : LTheory.KarSplit eK eM eQ i q)
    (S' : LTheory.KarSplit eK' eM' eQ' i' q') {l : K ⟶ K'} {m : M ⟶ M'} {r : Q ⟶ Q'}
    (hl : eK ≫ l ≫ eK' = l) (hm : eM ≫ m ≫ eM' = m) (hr : eQ ≫ r ≫ eQ' = r)
    (h₁ : i ≫ m = l ≫ i') (h₂ : q ≫ r = m ≫ q') (el : LTheory.IsKarEquiv eK eK' l)
    (er : LTheory.IsKarEquiv eQ eQ' r) : LTheory.IsKarEquiv eM eM' m := by
  have kar_of_comm {X Y : ChainComplex V ℤ} {e : X ⟶ X} {e' : Y ⟶ Y} {f : X ⟶ Y}
      (he : e ≫ e = e) (he' : e' ≫ e' = e') (h : e ≫ f = f ≫ e') : e ≫ (e ≫ f) ≫ e' = e ≫ f := by
    rw [assoc, ← h, reassoc_of% he, reassoc_of% he]
  refine isKarEquiv_middle heK heM heQ heK' heM' heQ' (kar_of_comm heK heM hi)
    (kar_of_comm heM heQ hq) (kar_of_comm heK' heM' hi') (kar_of_comm heM' heQ' hq')
    (S.compress heK heM heQ hq) (S'.compress heK' heM' heQ' hq') hl hm hr ?_ ?_ el er
  · rw [assoc, h₁]
    simp only [← assoc, kar_left heK hl, kar_right heK' hl]
  · rw [assoc, h₂]
    simp only [← assoc, kar_left heM hm, kar_right heM' hm]

end CompressSplit

section KarConj

variable {B D U : ChainComplex V ℤ}

omit [HasBinaryBiproducts V] in
lemma kar_conjMap {pD : D ⟶ D} {pU : U ⟶ U} (ι : D ⟶ U) (hι : ι ≫ pU = pD ≫ ι)
    {φ φ' : Compression.dualComplex J N D ⟶ D} (H : Homotopy φ φ')
    (hH : ∀ r r', (Compression.dualHom J N pD).f r ≫ H.hom r r' ≫ pD.f r' = H.hom r r') (r r' : ℤ) :
    (Compression.dualHom J N pU).f r ≫ ((H.compRight ι).compLeft (Compression.dualHom J N ι)).hom r r' ≫ pU.f r' =
      ((H.compRight ι).compLeft (Compression.dualHom J N ι)).hom r r' := by
  have h₁ : (Compression.dualHom J N pU).f r ≫ (Compression.dualHom J N ι).f r =
      (Compression.dualHom J N ι).f r ≫ (Compression.dualHom J N pD).f r := by
    rw [← comp_f, ← dualHom_comp, hι, dualHom_comp, comp_f]
  have h₂ : ι.f r' ≫ pU.f r' = pD.f r' ≫ ι.f r' := by rw [← comp_f, hι, comp_f]
  simp only [Homotopy.compLeft_hom, Homotopy.compRight_hom, assoc, h₂, reassoc_of% h₁]
  rw [← assoc (H.hom r r'), ← assoc ((Compression.dualHom J N pD).f r), hH]

omit [HasBinaryBiproducts V] in
lemma kar_conjHomotopy {pB : B ⟶ B} {pU : U ⟶ U} {f f' : B ⟶ U} (K : Homotopy f f')
    (hK : ∀ i k, K.hom i k ≫ pU.f k = pB.f i ≫ K.hom i k) (hf : f ≫ pU = f) (hf' : f' ≫ pU = f')
    (ψ : Compression.dualComplex J N B ⟶ B) (hψ : Compression.dualHom J N pB ≫ ψ = ψ) (hψ' : ψ ≫ pB = ψ) (r r' : ℤ) :
    (Compression.dualHom J N pU).f r ≫ (LTheory.conjHomotopy K (Homotopy.refl ψ)).hom r r' ≫ pU.f r' =
      (LTheory.conjHomotopy K (Homotopy.refl ψ)).hom r r' := by
  have h₁ : (Compression.dualHom J N pU).f r ≫ (Compression.dualHomotopy J N K).hom r r' =
      (Compression.dualHomotopy J N K).hom r r' ≫ (Compression.dualHom J N pB).f r' := by
    simp only [dualHom_f, dualHomotopy_hom, Linear.comp_units_smul, Linear.units_smul_comp,
      ← J.star_comp, hK]
  have h₂ : (Compression.dualHom J N pU).f r ≫ (Compression.dualHom J N f').f r = (Compression.dualHom J N f').f r := by
    rw [← comp_f, ← dualHom_comp, hf']
  have h₃ (k : ℤ) : (Compression.dualHom J N pB).f k ≫ ψ.f k = ψ.f k := by rw [← comp_f, hψ]
  have h₄ (k : ℤ) : ψ.f k ≫ pB.f k = ψ.f k := by rw [← comp_f, hψ']
  have h₅ (k : ℤ) : f.f k ≫ pU.f k = f.f k := by rw [← comp_f, hf]
  have h₃' (k : ℤ) {Z : V} (x : B.X k ⟶ Z) : (Compression.dualHom J N pB).f k ≫ ψ.f k ≫ x = ψ.f k ≫ x := by
    rw [← assoc, h₃]
  simp only [conjHomotopy_refl_hom, add_comp, comp_add, assoc, h₅, hK, reassoc_of% h₄,
    reassoc_of% h₁, reassoc_of% h₂, h₃']

end KarConj

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.Transport
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression

noncomputable section

universe v u

variable {V : Type u} [Category.{v} V] [Preadditive V]

section KarHtpyEquiv

variable {C C' C'' : ChainComplex V ℤ}

protected structure KarHtpyEquiv (p : C ⟶ C) (p' : C' ⟶ C') where
  f : C ⟶ C'
  g : C' ⟶ C
  pf : p ≫ f = f
  fp : f ≫ p' = f
  pg : p' ≫ g = g
  gp : g ≫ p = g
  fg : Homotopy (f ≫ g) p
  gf : Homotopy (g ≫ f) p'

namespace KarHtpyEquiv

@[simp] lemma pf_simp.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C C' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p : Quiver.Hom.{_lu0, max _lu1 _lu0} C C} {p' : Quiver.Hom.{_lu0, max _lu1 _lu0} C' C'} (self : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} p p'), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} p (HSFormal.LTheory.KarHtpyEquiv.f.{_lu0, _lu1} self)) (HSFormal.LTheory.KarHtpyEquiv.f.{_lu0, _lu1} self) := @HSFormal.LTheory.KarHtpyEquiv.pf.{_lu0, _lu1}
@[simp] lemma pf_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C C' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p : Quiver.Hom.{_lu0, max _lu1 _lu0} C C} {p' : Quiver.Hom.{_lu0, max _lu1 _lu0} C' C'} (self : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} p p') {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} C' Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} p (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.KarHtpyEquiv.f.{_lu0, _lu1} self) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.KarHtpyEquiv.f.{_lu0, _lu1} self) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.KarHtpyEquiv.pf.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp] lemma fp_simp.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C C' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p : Quiver.Hom.{_lu0, max _lu1 _lu0} C C} {p' : Quiver.Hom.{_lu0, max _lu1 _lu0} C' C'} (self : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} p p'), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.KarHtpyEquiv.f.{_lu0, _lu1} self) p') (HSFormal.LTheory.KarHtpyEquiv.f.{_lu0, _lu1} self) := @HSFormal.LTheory.KarHtpyEquiv.fp.{_lu0, _lu1}
@[simp] lemma fp_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C C' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p : Quiver.Hom.{_lu0, max _lu1 _lu0} C C} {p' : Quiver.Hom.{_lu0, max _lu1 _lu0} C' C'} (self : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} p p') {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} C' Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.KarHtpyEquiv.f.{_lu0, _lu1} self) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} p' h)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.KarHtpyEquiv.f.{_lu0, _lu1} self) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.KarHtpyEquiv.fp.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp] lemma pg_simp.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C C' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p : Quiver.Hom.{_lu0, max _lu1 _lu0} C C} {p' : Quiver.Hom.{_lu0, max _lu1 _lu0} C' C'} (self : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} p p'), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} p' (HSFormal.LTheory.KarHtpyEquiv.g.{_lu0, _lu1} self)) (HSFormal.LTheory.KarHtpyEquiv.g.{_lu0, _lu1} self) := @HSFormal.LTheory.KarHtpyEquiv.pg.{_lu0, _lu1}
@[simp] lemma pg_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C C' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p : Quiver.Hom.{_lu0, max _lu1 _lu0} C C} {p' : Quiver.Hom.{_lu0, max _lu1 _lu0} C' C'} (self : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} p p') {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} C Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} p' (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.KarHtpyEquiv.g.{_lu0, _lu1} self) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.KarHtpyEquiv.g.{_lu0, _lu1} self) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.KarHtpyEquiv.pg.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp] lemma gp_simp.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C C' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p : Quiver.Hom.{_lu0, max _lu1 _lu0} C C} {p' : Quiver.Hom.{_lu0, max _lu1 _lu0} C' C'} (self : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} p p'), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.KarHtpyEquiv.g.{_lu0, _lu1} self) p) (HSFormal.LTheory.KarHtpyEquiv.g.{_lu0, _lu1} self) := @HSFormal.LTheory.KarHtpyEquiv.gp.{_lu0, _lu1}
@[simp] lemma gp_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C C' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p : Quiver.Hom.{_lu0, max _lu1 _lu0} C C} {p' : Quiver.Hom.{_lu0, max _lu1 _lu0} C' C'} (self : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} p p') {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} C Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.KarHtpyEquiv.g.{_lu0, _lu1} self) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} p h)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.KarHtpyEquiv.g.{_lu0, _lu1} self) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.KarHtpyEquiv.gp.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e

variable {p : C ⟶ C} {p' : C' ⟶ C'} {p'' : C'' ⟶ C''} (e : LTheory.KarHtpyEquiv p p')

lemma f_kar : p ≫ e.f ≫ p' = e.f := by simp

lemma g_kar : p' ≫ e.g ≫ p = e.g := by simp

lemma isKarEquiv : LTheory.IsKarEquiv p p' e.f := ⟨e.g, e.g_kar, ⟨e.gf⟩, ⟨e.fg⟩⟩

protected def refl (hp : p ≫ p = p) : LTheory.KarHtpyEquiv p p where
  f := p
  g := p
  pf := hp
  fp := hp
  pg := hp
  gp := hp
  fg := .ofEq hp
  gf := .ofEq hp

@[simp] lemma refl_f.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p : Quiver.Hom.{_lu0, max _lu1 _lu0} C C} (hp : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} p p) p), Eq.{_lu0 + 1} (HSFormal.LTheory.KarHtpyEquiv.f.{_lu0, _lu1} (HSFormal.LTheory.KarHtpyEquiv.refl.{_lu0, _lu1} hp)) p := by intros; rfl
@[simp] lemma refl_fg.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p : Quiver.Hom.{_lu0, max _lu1 _lu0} C C} (hp : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} p p) p), Eq.{_lu0 + 1} (HSFormal.LTheory.KarHtpyEquiv.fg.{_lu0, _lu1} (HSFormal.LTheory.KarHtpyEquiv.refl.{_lu0, _lu1} hp)) (Homotopy.ofEq.{_lu0, _lu1, 0} hp) := by intros; rfl
@[simp] lemma refl_g.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p : Quiver.Hom.{_lu0, max _lu1 _lu0} C C} (hp : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} p p) p), Eq.{_lu0 + 1} (HSFormal.LTheory.KarHtpyEquiv.g.{_lu0, _lu1} (HSFormal.LTheory.KarHtpyEquiv.refl.{_lu0, _lu1} hp)) p := by intros; rfl
@[simp] lemma refl_gf.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p : Quiver.Hom.{_lu0, max _lu1 _lu0} C C} (hp : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} p p) p), Eq.{_lu0 + 1} (HSFormal.LTheory.KarHtpyEquiv.gf.{_lu0, _lu1} (HSFormal.LTheory.KarHtpyEquiv.refl.{_lu0, _lu1} hp)) (Homotopy.ofEq.{_lu0, _lu1, 0} hp) := by intros; rfl
protected def symm : LTheory.KarHtpyEquiv p' p := ⟨e.g, e.f, e.pg, e.gp, e.pf, e.fp, e.gf, e.fg⟩

@[simp] lemma symm_f.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C C' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p : Quiver.Hom.{_lu0, max _lu1 _lu0} C C} {p' : Quiver.Hom.{_lu0, max _lu1 _lu0} C' C'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} p p'), Eq.{_lu0 + 1} (HSFormal.LTheory.KarHtpyEquiv.f.{_lu0, _lu1} (HSFormal.LTheory.KarHtpyEquiv.symm.{_lu0, _lu1} e)) (HSFormal.LTheory.KarHtpyEquiv.g.{_lu0, _lu1} e) := by intros; rfl
@[simp] lemma symm_fg.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C C' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p : Quiver.Hom.{_lu0, max _lu1 _lu0} C C} {p' : Quiver.Hom.{_lu0, max _lu1 _lu0} C' C'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} p p'), Eq.{_lu0 + 1} (HSFormal.LTheory.KarHtpyEquiv.fg.{_lu0, _lu1} (HSFormal.LTheory.KarHtpyEquiv.symm.{_lu0, _lu1} e)) (HSFormal.LTheory.KarHtpyEquiv.gf.{_lu0, _lu1} e) := by intros; rfl
@[simp] lemma symm_g.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C C' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p : Quiver.Hom.{_lu0, max _lu1 _lu0} C C} {p' : Quiver.Hom.{_lu0, max _lu1 _lu0} C' C'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} p p'), Eq.{_lu0 + 1} (HSFormal.LTheory.KarHtpyEquiv.g.{_lu0, _lu1} (HSFormal.LTheory.KarHtpyEquiv.symm.{_lu0, _lu1} e)) (HSFormal.LTheory.KarHtpyEquiv.f.{_lu0, _lu1} e) := by intros; rfl
@[simp] lemma symm_gf.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C C' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p : Quiver.Hom.{_lu0, max _lu1 _lu0} C C} {p' : Quiver.Hom.{_lu0, max _lu1 _lu0} C' C'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} p p'), Eq.{_lu0 + 1} (HSFormal.LTheory.KarHtpyEquiv.gf.{_lu0, _lu1} (HSFormal.LTheory.KarHtpyEquiv.symm.{_lu0, _lu1} e)) (HSFormal.LTheory.KarHtpyEquiv.fg.{_lu0, _lu1} e) := by intros; rfl
protected def trans (e' : LTheory.KarHtpyEquiv p' p'') : LTheory.KarHtpyEquiv p p'' where
  f := e.f ≫ e'.f
  g := e'.g ≫ e.g
  pf := by simp
  fp := by simp
  pg := by simp
  gp := by simp
  fg := (LTheory.homotopyCongr ((Homotopy.refl e.f).comp (e'.fg.comp (Homotopy.refl e.g))) (by simp)
    (by simp)).trans e.fg
  gf := (LTheory.homotopyCongr ((Homotopy.refl e'.g).comp (e.gf.comp (Homotopy.refl e'.f))) (by simp)
    (by simp)).trans e'.gf

@[simp] lemma trans_f.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C C' C'' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p : Quiver.Hom.{_lu0, max _lu1 _lu0} C C} {p' : Quiver.Hom.{_lu0, max _lu1 _lu0} C' C'} {p'' : Quiver.Hom.{_lu0, max _lu1 _lu0} C'' C''} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} p p') (e' : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} p' p''), Eq.{_lu0 + 1} (HSFormal.LTheory.KarHtpyEquiv.f.{_lu0, _lu1} (HSFormal.LTheory.KarHtpyEquiv.trans.{_lu0, _lu1} e e')) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.KarHtpyEquiv.f.{_lu0, _lu1} e) (HSFormal.LTheory.KarHtpyEquiv.f.{_lu0, _lu1} e')) := by intros; rfl
@[simp] lemma trans_fg.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C C' C'' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p : Quiver.Hom.{_lu0, max _lu1 _lu0} C C} {p' : Quiver.Hom.{_lu0, max _lu1 _lu0} C' C'} {p'' : Quiver.Hom.{_lu0, max _lu1 _lu0} C'' C''} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} p p') (e' : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} p' p''), Eq.{_lu0 + 1} (HSFormal.LTheory.KarHtpyEquiv.fg.{_lu0, _lu1} (HSFormal.LTheory.KarHtpyEquiv.trans.{_lu0, _lu1} e e')) (Homotopy.trans.{_lu0, _lu1, 0} (HSFormal.LTheory.homotopyCongr.{_lu0, _lu1, 0} (Homotopy.comp.{_lu0, _lu1, 0} (Homotopy.refl.{_lu0, _lu1, 0} (HSFormal.LTheory.KarHtpyEquiv.f.{_lu0, _lu1} e)) (Homotopy.comp.{_lu0, _lu1, 0} (HSFormal.LTheory.KarHtpyEquiv.fg.{_lu0, _lu1} e') (Homotopy.refl.{_lu0, _lu1, 0} (HSFormal.LTheory.KarHtpyEquiv.g.{_lu0, _lu1} e)))) (HSFormal.LTheory.KarHtpyEquiv.trans._proof_5.{_lu0, _lu1} e e') (HSFormal.LTheory.KarHtpyEquiv.trans._proof_6.{_lu0, _lu1} e)) (HSFormal.LTheory.KarHtpyEquiv.fg.{_lu0, _lu1} e)) := by intros; rfl
@[simp] lemma trans_g.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C C' C'' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p : Quiver.Hom.{_lu0, max _lu1 _lu0} C C} {p' : Quiver.Hom.{_lu0, max _lu1 _lu0} C' C'} {p'' : Quiver.Hom.{_lu0, max _lu1 _lu0} C'' C''} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} p p') (e' : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} p' p''), Eq.{_lu0 + 1} (HSFormal.LTheory.KarHtpyEquiv.g.{_lu0, _lu1} (HSFormal.LTheory.KarHtpyEquiv.trans.{_lu0, _lu1} e e')) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.KarHtpyEquiv.g.{_lu0, _lu1} e') (HSFormal.LTheory.KarHtpyEquiv.g.{_lu0, _lu1} e)) := by intros; rfl
@[simp] lemma trans_gf.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C C' C'' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p : Quiver.Hom.{_lu0, max _lu1 _lu0} C C} {p' : Quiver.Hom.{_lu0, max _lu1 _lu0} C' C'} {p'' : Quiver.Hom.{_lu0, max _lu1 _lu0} C'' C''} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} p p') (e' : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} p' p''), Eq.{_lu0 + 1} (HSFormal.LTheory.KarHtpyEquiv.gf.{_lu0, _lu1} (HSFormal.LTheory.KarHtpyEquiv.trans.{_lu0, _lu1} e e')) (Homotopy.trans.{_lu0, _lu1, 0} (HSFormal.LTheory.homotopyCongr.{_lu0, _lu1, 0} (Homotopy.comp.{_lu0, _lu1, 0} (Homotopy.refl.{_lu0, _lu1, 0} (HSFormal.LTheory.KarHtpyEquiv.g.{_lu0, _lu1} e')) (Homotopy.comp.{_lu0, _lu1, 0} (HSFormal.LTheory.KarHtpyEquiv.gf.{_lu0, _lu1} e) (Homotopy.refl.{_lu0, _lu1, 0} (HSFormal.LTheory.KarHtpyEquiv.f.{_lu0, _lu1} e')))) (HSFormal.LTheory.KarHtpyEquiv.trans._proof_7.{_lu0, _lu1} e e') (HSFormal.LTheory.KarHtpyEquiv.trans._proof_8.{_lu0, _lu1} e')) (HSFormal.LTheory.KarHtpyEquiv.gf.{_lu0, _lu1} e')) := by intros; rfl
variable (J : Compression.StrictInvolution V) (N : ℤ) in

protected def dual : LTheory.KarHtpyEquiv (Compression.dualHom J N p') (Compression.dualHom J N p) where
  f := Compression.dualHom J N e.f
  g := Compression.dualHom J N e.g
  pf := by rw [← dualHom_comp, e.fp]
  fp := by rw [← dualHom_comp, e.pf]
  pg := by rw [← dualHom_comp, e.gp]
  gp := by rw [← dualHom_comp, e.pg]
  fg := LTheory.homotopyCongr (Compression.dualHomotopy J N e.gf) (dualHom_comp _ _ _ _) rfl
  gf := LTheory.homotopyCongr (Compression.dualHomotopy J N e.fg) (dualHom_comp _ _ _ _) rfl

@[simp] lemma dual_f.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C C' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p : Quiver.Hom.{_lu0, max _lu1 _lu0} C C} {p' : Quiver.Hom.{_lu0, max _lu1 _lu0} C' C'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} p p') (J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V) (N : ℤ), Eq.{_lu0 + 1} (HSFormal.LTheory.KarHtpyEquiv.f.{_lu0, _lu1} (HSFormal.LTheory.KarHtpyEquiv.dual.{_lu0, _lu1} e J N)) (HSFormal.Compression.dualHom.{_lu1, _lu0} J N (HSFormal.LTheory.KarHtpyEquiv.f.{_lu0, _lu1} e)) := by intros; rfl
@[simp] lemma dual_fg.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C C' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p : Quiver.Hom.{_lu0, max _lu1 _lu0} C C} {p' : Quiver.Hom.{_lu0, max _lu1 _lu0} C' C'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} p p') (J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V) (N : ℤ), Eq.{_lu0 + 1} (HSFormal.LTheory.KarHtpyEquiv.fg.{_lu0, _lu1} (HSFormal.LTheory.KarHtpyEquiv.dual.{_lu0, _lu1} e J N)) (HSFormal.LTheory.homotopyCongr.{_lu0, _lu1, 0} (HSFormal.Compression.dualHomotopy.{_lu1, _lu0} J N (HSFormal.LTheory.KarHtpyEquiv.gf.{_lu0, _lu1} e)) (HSFormal.LTheory.KarHtpyEquiv.dual._proof_5.{_lu0, _lu1} e J N) (HSFormal.LTheory.KarHtpyEquiv.dual._proof_6.{_lu0, _lu1} J N)) := by intros; rfl
@[simp] lemma dual_g.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C C' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p : Quiver.Hom.{_lu0, max _lu1 _lu0} C C} {p' : Quiver.Hom.{_lu0, max _lu1 _lu0} C' C'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} p p') (J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V) (N : ℤ), Eq.{_lu0 + 1} (HSFormal.LTheory.KarHtpyEquiv.g.{_lu0, _lu1} (HSFormal.LTheory.KarHtpyEquiv.dual.{_lu0, _lu1} e J N)) (HSFormal.Compression.dualHom.{_lu1, _lu0} J N (HSFormal.LTheory.KarHtpyEquiv.g.{_lu0, _lu1} e)) := by intros; rfl
@[simp] lemma dual_gf.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C C' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p : Quiver.Hom.{_lu0, max _lu1 _lu0} C C} {p' : Quiver.Hom.{_lu0, max _lu1 _lu0} C' C'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} p p') (J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V) (N : ℤ), Eq.{_lu0 + 1} (HSFormal.LTheory.KarHtpyEquiv.gf.{_lu0, _lu1} (HSFormal.LTheory.KarHtpyEquiv.dual.{_lu0, _lu1} e J N)) (HSFormal.LTheory.homotopyCongr.{_lu0, _lu1, 0} (HSFormal.Compression.dualHomotopy.{_lu1, _lu0} J N (HSFormal.LTheory.KarHtpyEquiv.fg.{_lu0, _lu1} e)) (HSFormal.LTheory.KarHtpyEquiv.dual._proof_7.{_lu0, _lu1} e J N) (HSFormal.LTheory.KarHtpyEquiv.dual._proof_6.{_lu0, _lu1} J N)) := by intros; rfl
protected def ofIsKarEquiv {f : C ⟶ C'} (h : LTheory.IsKarEquiv p p' f) (hf : p ≫ f ≫ p' = f) (hp : p ≫ p = p)
    (hp' : p' ≫ p' = p') : LTheory.KarHtpyEquiv p p' where
  f := f
  g := h.choose
  pf := kar_left hp hf
  fp := kar_right hp' hf
  pg := kar_left hp' h.choose_spec.1
  gp := kar_right hp h.choose_spec.1
  fg := h.choose_spec.2.2.some
  gf := h.choose_spec.2.1.some

private def karGf (hp' : p' ≫ p' = p') : Homotopy (e.g ≫ e.f) p' :=
  LTheory.karHomotopy (p := p') (q := p') e.gf (by simp) (by simp [hp'])

lemma karGf_kar (hp' : p' ≫ p' = p') (i j : ℤ) :
    p'.f i ≫ (e.karGf hp').hom i j ≫ p'.f j = (e.karGf hp').hom i j := by
  simp [karGf, idem_f hp', reassoc_of% (idem_f hp' i)]

lemma gf_f_eq_zero {r : ℤ} (hr : p.f r = 0) : (e.g ≫ e.f).f r = 0 := by
  rw [comp_f, ← e.gp, comp_f, hr, comp_zero, zero_comp]

end KarHtpyEquiv

end KarHtpyEquiv

section Trunc

variable {C : ChainComplex V ℤ} {p x : C ⟶ C}

lemma kar_hom_left {H : Homotopy x p} (hp : p ≫ p = p)
    (hH : ∀ i j, p.f i ≫ H.hom i j ≫ p.f j = H.hom i j) (i j : ℤ) :
    p.f i ≫ H.hom i j = H.hom i j := by
  rw [← hH, ← assoc, idem_f hp]

lemma kar_hom_left_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p x : Quiver.Hom.{_lu0, max _lu1 _lu0} C C} {H : Homotopy.{_lu0, _lu1, 0} x p}, Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} p p) p → (∀ (i j : ℤ), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} p i) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (Homotopy.hom.{_lu0, _lu1, 0} H i j) (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} p j))) (Homotopy.hom.{_lu0, _lu1, 0} H i j)) → ∀ (i j : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} C j) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} p i) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (Homotopy.hom.{_lu0, _lu1, 0} H i j) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (Homotopy.hom.{_lu0, _lu1, 0} H i j) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.kar_hom_left.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma kar_hom_right {H : Homotopy x p} (hp : p ≫ p = p)
    (hH : ∀ i j, p.f i ≫ H.hom i j ≫ p.f j = H.hom i j) (i j : ℤ) :
    H.hom i j ≫ p.f j = H.hom i j := by
  rw [← hH, assoc, assoc, idem_f hp]

lemma kar_hom_right_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p x : Quiver.Hom.{_lu0, max _lu1 _lu0} C C} {H : Homotopy.{_lu0, _lu1, 0} x p}, Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} p p) p → (∀ (i j : ℤ), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} p i) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (Homotopy.hom.{_lu0, _lu1, 0} H i j) (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} p j))) (Homotopy.hom.{_lu0, _lu1, 0} H i j)) → ∀ (i j : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} C j) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (Homotopy.hom.{_lu0, _lu1, 0} H i j) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} p j) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (Homotopy.hom.{_lu0, _lu1, 0} H i j) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.kar_hom_right.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
private def truncHiHom (H : Homotopy x p) (hi i j : ℤ) : C.X i ⟶ C.X j :=
  if hi ≤ i then H.hom i j else 0

private def truncLoHom (H : Homotopy x p) (lo i j : ℤ) : C.X i ⟶ C.X j :=
  if j ≤ lo then H.hom i j else 0

private def truncHi (H : Homotopy x p) (hi : ℤ) : C ⟶ C :=
  p + Homotopy.nullHomotopicMap (truncHiHom H hi)

protected def truncLo (H : Homotopy x p) (lo : ℤ) : C ⟶ C :=
  p + Homotopy.nullHomotopicMap (truncLoHom H lo)

lemma truncHi_f (H : Homotopy x p) (hi r : ℤ) : (truncHi H hi).f r =
    p.f r + (C.d r (r - 1) ≫ truncHiHom H hi (r - 1) r + truncHiHom H hi r (r + 1) ≫
      C.d (r + 1) r) := by
  rw [truncHi, add_f_apply, Homotopy.nullHomotopicMap_f (down_rel_succ r) (down_rel_pred r)]

lemma truncLo_f (H : Homotopy x p) (lo r : ℤ) : (LTheory.truncLo H lo).f r =
    p.f r + (C.d r (r - 1) ≫ truncLoHom H lo (r - 1) r + truncLoHom H lo r (r + 1) ≫
      C.d (r + 1) r) := by
  rw [LTheory.truncLo, add_f_apply, Homotopy.nullHomotopicMap_f (down_rel_succ r) (down_rel_pred r)]

lemma p_add_dH_Hd (H : Homotopy x p) (r : ℤ) :
    p.f r + (C.d r (r - 1) ≫ H.hom (r - 1) r + H.hom r (r + 1) ≫ C.d (r + 1) r) = x.f r := by
  rw [homotopy_comm H r (r - 1) (r + 1) (down_rel_pred r) (down_rel_succ r)]; abel

variable (H : Homotopy x p)

lemma truncHi_f_above {hi r : ℤ} (hx : x.f r = 0) (hr : hi < r) : (truncHi H hi).f r = 0 := by
  rw [truncHi_f, truncHiHom, truncHiHom, if_pos (by omega), if_pos (by omega), p_add_dH_Hd, hx]

lemma truncHi_f_self (hi : ℤ) :
    (truncHi H hi).f hi = p.f hi + H.hom hi (hi + 1) ≫ C.d (hi + 1) hi := by
  rw [truncHi_f, truncHiHom, truncHiHom, if_neg (by omega), if_pos le_rfl, comp_zero, zero_add]

lemma truncHi_f_below {hi r : ℤ} (hr : r < hi) : (truncHi H hi).f r = p.f r := by
  rw [truncHi_f, truncHiHom, truncHiHom, if_neg (by omega), if_neg (by omega)]; simp

lemma truncLo_f_below {lo r : ℤ} (hx : x.f r = 0) (hr : r < lo) : (LTheory.truncLo H lo).f r = 0 := by
  rw [truncLo_f, truncLoHom, truncLoHom, if_pos (by omega), if_pos (by omega), p_add_dH_Hd, hx]

lemma truncLo_f_self (lo : ℤ) :
    (LTheory.truncLo H lo).f lo = p.f lo + C.d lo (lo - 1) ≫ H.hom (lo - 1) lo := by
  rw [truncLo_f, truncLoHom, truncLoHom, if_pos le_rfl, if_neg (by omega), zero_comp, add_zero]

lemma truncLo_f_above {lo r : ℤ} (hr : lo < r) : (LTheory.truncLo H lo).f r = p.f r := by
  rw [truncLo_f, truncLoHom, truncLoHom, if_neg (by omega), if_neg (by omega)]; simp

private def truncHiHomotopy (hi : ℤ) : Homotopy (truncHi H hi) p :=
  LTheory.homotopyCongr ((Homotopy.nullHomotopy (truncHiHom H hi) (fun i j h ↦ by
    simp only [truncHiHom]; split_ifs <;> simp [H.zero i j h])).add (Homotopy.refl p))
    (add_comm _ _) (zero_add p)

private def truncLoHomotopy (lo : ℤ) : Homotopy (LTheory.truncLo H lo) p :=
  LTheory.homotopyCongr ((Homotopy.nullHomotopy (truncLoHom H lo) (fun i j h ↦ by
    simp only [truncLoHom]; split_ifs <;> simp [H.zero i j h])).add (Homotopy.refl p))
    (add_comm _ _) (zero_add p)

variable {H} (hp : p ≫ p = p) (hH : ∀ i j, p.f i ≫ H.hom i j ≫ p.f j = H.hom i j)
include hp hH

lemma truncHi_comp_p {hi : ℤ} (hx : ∀ r, hi < r → x.f r = 0) : truncHi H hi ≫ p = truncHi H hi := by
  ext r
  rcases lt_trichotomy r hi with hr | rfl | hr
  · simp [truncHi_f_below H hr, idem_f hp]
  · simp only [comp_f, truncHi_f_self, add_comp, assoc, idem_f hp, ← p.comm,
      kar_hom_right_assoc hp hH]
  · simp [truncHi_f_above H (hx r hr) hr]

lemma p_comp_truncHi {hi : ℤ} (hx : ∀ r, hi < r → x.f r = 0) : p ≫ truncHi H hi = truncHi H hi := by
  ext r
  rcases lt_trichotomy r hi with hr | rfl | hr
  · simp [truncHi_f_below H hr, idem_f hp]
  · simp only [comp_f, truncHi_f_self, comp_add, idem_f hp, kar_hom_left_assoc hp hH]
  · simp [truncHi_f_above H (hx r hr) hr]

lemma truncHi_idem {hi : ℤ} (hx : ∀ r, hi < r → x.f r = 0) :
    truncHi H hi ≫ truncHi H hi = truncHi H hi := by
  ext r
  rcases lt_trichotomy r hi with hr | rfl | hr
  · simp [truncHi_f_below H hr, idem_f hp]
  · have hk : C.d (r + 1) r ≫ H.hom r (r + 1) ≫ C.d (r + 1) r = -(p.f (r + 1) ≫ C.d (r + 1) r) := by
      have h := homotopy_comm H (r + 1) r (r + 1 + 1) (down_rel_succ r) (down_rel_succ (r + 1))
      rw [hx (r + 1) (by omega)] at h
      rw [← assoc, show C.d (r + 1) r ≫ H.hom r (r + 1) = -(H.hom (r + 1) (r + 1 + 1) ≫
        C.d (r + 1 + 1) (r + 1)) - p.f (r + 1) by rw [← sub_eq_zero, h]; abel]
      simp
    simp only [comp_f, truncHi_f_self, add_comp, comp_add, assoc, idem_f hp, ← p.comm,
      kar_hom_left_assoc hp hH, kar_hom_right_assoc hp hH, hk, comp_neg]
    abel
  · simp [truncHi_f_above H (hx r hr) hr]

lemma truncLo_comp_p {lo : ℤ} (hx : ∀ r, r < lo → x.f r = 0) : LTheory.truncLo H lo ≫ p = LTheory.truncLo H lo := by
  ext r
  rcases lt_trichotomy r lo with hr | rfl | hr
  · simp [truncLo_f_below H (hx r hr) hr]
  · simp only [comp_f, truncLo_f_self, add_comp, assoc, idem_f hp, kar_hom_right hp hH]
  · simp [truncLo_f_above H hr, idem_f hp]

lemma p_comp_truncLo {lo : ℤ} (hx : ∀ r, r < lo → x.f r = 0) : p ≫ LTheory.truncLo H lo = LTheory.truncLo H lo := by
  ext r
  rcases lt_trichotomy r lo with hr | rfl | hr
  · simp [truncLo_f_below H (hx r hr) hr]
  · simp only [comp_f, truncLo_f_self, comp_add, idem_f hp, p.comm_assoc, kar_hom_left hp hH]
  · simp [truncLo_f_above H hr, idem_f hp]

lemma truncLo_idem {lo : ℤ} (hx : ∀ r, r < lo → x.f r = 0) :
    LTheory.truncLo H lo ≫ LTheory.truncLo H lo = LTheory.truncLo H lo := by
  ext r
  rcases lt_trichotomy r lo with hr | rfl | hr
  · simp [truncLo_f_below H (hx r hr) hr]
  · have hk : C.d r (r - 1) ≫ H.hom (r - 1) r ≫ C.d r (r - 1) = -(C.d r (r - 1) ≫ p.f (r - 1)) := by
      have h := homotopy_comm H (r - 1) (r - 1 - 1) r (down_rel_pred (r - 1)) (down_rel_pred r)
      rw [hx (r - 1) (by omega)] at h
      rw [show H.hom (r - 1) r ≫ C.d r (r - 1) = -(C.d (r - 1) (r - 1 - 1) ≫
        H.hom (r - 1 - 1) (r - 1)) - p.f (r - 1) by rw [← sub_eq_zero, h]; abel]
      simp
    simp only [comp_f, truncLo_f_self, add_comp, comp_add, assoc, idem_f hp, p.comm_assoc,
      kar_hom_right hp hH, reassoc_of% hk, neg_comp]
    abel
  · simp [truncLo_f_above H hr, idem_f hp]

private def truncHiEquiv {hi : ℤ} (hx : ∀ r, hi < r → x.f r = 0) : LTheory.KarHtpyEquiv p (truncHi H hi) where
  f := truncHi H hi
  g := truncHi H hi
  pf := p_comp_truncHi hp hH hx
  fp := truncHi_idem hp hH hx
  pg := truncHi_idem hp hH hx
  gp := truncHi_comp_p hp hH hx
  fg := (Homotopy.ofEq (truncHi_idem hp hH hx)).trans (truncHiHomotopy H hi)
  gf := Homotopy.ofEq (truncHi_idem hp hH hx)

omit hp hH in
@[simp] lemma truncHiEquiv_f.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p x : Quiver.Hom.{_lu0, max _lu1 _lu0} C C} {H : Homotopy.{_lu0, _lu1, 0} x p} (hp : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} p p) p) (hH : ∀ (i j : ℤ), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} p i) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (Homotopy.hom.{_lu0, _lu1, 0} H i j) (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} p j))) (Homotopy.hom.{_lu0, _lu1, 0} H i j)) {hi : ℤ} (hx : ∀ (r : ℤ), LT.lt.{0} hi r → Eq.{_lu0 + 1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} x r) 0), Eq.{_lu0 + 1} (HSFormal.LTheory.KarHtpyEquiv.f.{_lu0, _lu1} (HSFormal.LTheory.truncHiEquiv.{_lu0, _lu1} hp hH hx)) (HSFormal.LTheory.truncHi.{_lu0, _lu1} H hi) := by intros; rfl
omit hp hH in
@[simp] lemma truncHiEquiv_fg.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p x : Quiver.Hom.{_lu0, max _lu1 _lu0} C C} {H : Homotopy.{_lu0, _lu1, 0} x p} (hp : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} p p) p) (hH : ∀ (i j : ℤ), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} p i) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (Homotopy.hom.{_lu0, _lu1, 0} H i j) (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} p j))) (Homotopy.hom.{_lu0, _lu1, 0} H i j)) {hi : ℤ} (hx : ∀ (r : ℤ), LT.lt.{0} hi r → Eq.{_lu0 + 1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} x r) 0), Eq.{_lu0 + 1} (HSFormal.LTheory.KarHtpyEquiv.fg.{_lu0, _lu1} (HSFormal.LTheory.truncHiEquiv.{_lu0, _lu1} hp hH hx)) (Homotopy.trans.{_lu0, _lu1, 0} (Homotopy.ofEq.{_lu0, _lu1, 0} (HSFormal.LTheory.truncHi_idem.{_lu0, _lu1} hp hH hx)) (HSFormal.LTheory.truncHiHomotopy.{_lu0, _lu1} H hi)) := by intros; rfl
omit hp hH in
@[simp] lemma truncHiEquiv_g.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p x : Quiver.Hom.{_lu0, max _lu1 _lu0} C C} {H : Homotopy.{_lu0, _lu1, 0} x p} (hp : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} p p) p) (hH : ∀ (i j : ℤ), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} p i) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (Homotopy.hom.{_lu0, _lu1, 0} H i j) (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} p j))) (Homotopy.hom.{_lu0, _lu1, 0} H i j)) {hi : ℤ} (hx : ∀ (r : ℤ), LT.lt.{0} hi r → Eq.{_lu0 + 1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} x r) 0), Eq.{_lu0 + 1} (HSFormal.LTheory.KarHtpyEquiv.g.{_lu0, _lu1} (HSFormal.LTheory.truncHiEquiv.{_lu0, _lu1} hp hH hx)) (HSFormal.LTheory.truncHi.{_lu0, _lu1} H hi) := by intros; rfl
omit hp hH in
@[simp] lemma truncHiEquiv_gf.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p x : Quiver.Hom.{_lu0, max _lu1 _lu0} C C} {H : Homotopy.{_lu0, _lu1, 0} x p} (hp : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} p p) p) (hH : ∀ (i j : ℤ), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} p i) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (Homotopy.hom.{_lu0, _lu1, 0} H i j) (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} p j))) (Homotopy.hom.{_lu0, _lu1, 0} H i j)) {hi : ℤ} (hx : ∀ (r : ℤ), LT.lt.{0} hi r → Eq.{_lu0 + 1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} x r) 0), Eq.{_lu0 + 1} (HSFormal.LTheory.KarHtpyEquiv.gf.{_lu0, _lu1} (HSFormal.LTheory.truncHiEquiv.{_lu0, _lu1} hp hH hx)) (Homotopy.ofEq.{_lu0, _lu1, 0} (HSFormal.LTheory.truncHi_idem.{_lu0, _lu1} hp hH hx)) := by intros; rfl
protected def truncLoEquiv {lo : ℤ} (hx : ∀ r, r < lo → x.f r = 0) : LTheory.KarHtpyEquiv p (LTheory.truncLo H lo) where
  f := LTheory.truncLo H lo
  g := LTheory.truncLo H lo
  pf := p_comp_truncLo hp hH hx
  fp := truncLo_idem hp hH hx
  pg := truncLo_idem hp hH hx
  gp := truncLo_comp_p hp hH hx
  fg := (Homotopy.ofEq (truncLo_idem hp hH hx)).trans (truncLoHomotopy H lo)
  gf := Homotopy.ofEq (truncLo_idem hp hH hx)

omit hp hH in
@[simp] lemma truncLoEquiv_f.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p x : Quiver.Hom.{_lu0, max _lu1 _lu0} C C} {H : Homotopy.{_lu0, _lu1, 0} x p} (hp : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} p p) p) (hH : ∀ (i j : ℤ), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} p i) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (Homotopy.hom.{_lu0, _lu1, 0} H i j) (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} p j))) (Homotopy.hom.{_lu0, _lu1, 0} H i j)) {lo : ℤ} (hx : ∀ (r : ℤ), LT.lt.{0} r lo → Eq.{_lu0 + 1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} x r) 0), Eq.{_lu0 + 1} (HSFormal.LTheory.KarHtpyEquiv.f.{_lu0, _lu1} (HSFormal.LTheory.truncLoEquiv.{_lu0, _lu1} hp hH hx)) (HSFormal.LTheory.truncLo.{_lu0, _lu1} H lo) := by intros; rfl
omit hp hH in
@[simp] lemma truncLoEquiv_fg.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p x : Quiver.Hom.{_lu0, max _lu1 _lu0} C C} {H : Homotopy.{_lu0, _lu1, 0} x p} (hp : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} p p) p) (hH : ∀ (i j : ℤ), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} p i) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (Homotopy.hom.{_lu0, _lu1, 0} H i j) (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} p j))) (Homotopy.hom.{_lu0, _lu1, 0} H i j)) {lo : ℤ} (hx : ∀ (r : ℤ), LT.lt.{0} r lo → Eq.{_lu0 + 1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} x r) 0), Eq.{_lu0 + 1} (HSFormal.LTheory.KarHtpyEquiv.fg.{_lu0, _lu1} (HSFormal.LTheory.truncLoEquiv.{_lu0, _lu1} hp hH hx)) (Homotopy.trans.{_lu0, _lu1, 0} (Homotopy.ofEq.{_lu0, _lu1, 0} (HSFormal.LTheory.truncLo_idem.{_lu0, _lu1} hp hH hx)) (HSFormal.LTheory.truncLoHomotopy.{_lu0, _lu1} H lo)) := by intros; rfl
omit hp hH in
@[simp] lemma truncLoEquiv_g.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p x : Quiver.Hom.{_lu0, max _lu1 _lu0} C C} {H : Homotopy.{_lu0, _lu1, 0} x p} (hp : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} p p) p) (hH : ∀ (i j : ℤ), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} p i) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (Homotopy.hom.{_lu0, _lu1, 0} H i j) (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} p j))) (Homotopy.hom.{_lu0, _lu1, 0} H i j)) {lo : ℤ} (hx : ∀ (r : ℤ), LT.lt.{0} r lo → Eq.{_lu0 + 1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} x r) 0), Eq.{_lu0 + 1} (HSFormal.LTheory.KarHtpyEquiv.g.{_lu0, _lu1} (HSFormal.LTheory.truncLoEquiv.{_lu0, _lu1} hp hH hx)) (HSFormal.LTheory.truncLo.{_lu0, _lu1} H lo) := by intros; rfl
omit hp hH in
@[simp] lemma truncLoEquiv_gf.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p x : Quiver.Hom.{_lu0, max _lu1 _lu0} C C} {H : Homotopy.{_lu0, _lu1, 0} x p} (hp : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} p p) p) (hH : ∀ (i j : ℤ), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} p i) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (Homotopy.hom.{_lu0, _lu1, 0} H i j) (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} p j))) (Homotopy.hom.{_lu0, _lu1, 0} H i j)) {lo : ℤ} (hx : ∀ (r : ℤ), LT.lt.{0} r lo → Eq.{_lu0 + 1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} x r) 0), Eq.{_lu0 + 1} (HSFormal.LTheory.KarHtpyEquiv.gf.{_lu0, _lu1} (HSFormal.LTheory.truncLoEquiv.{_lu0, _lu1} hp hH hx)) (Homotopy.ofEq.{_lu0, _lu1, 0} (HSFormal.LTheory.truncLo_idem.{_lu0, _lu1} hp hH hx)) := by intros; rfl
end Trunc

namespace KarHtpyEquiv

variable {C C' : ChainComplex V ℤ} {p : C ⟶ C} {p' : C' ⟶ C'} (e : LTheory.KarHtpyEquiv p p')
  (hp' : p' ≫ p' = p')

private def cutHi (hi : ℤ) (hs : ∀ r, hi < r → p.f r = 0) : LTheory.KarHtpyEquiv p (truncHi (e.karGf hp') hi) :=
  e.trans (truncHiEquiv hp' (e.karGf_kar hp') fun r hr ↦ e.gf_f_eq_zero (hs r hr))

lemma cutHi_idem (hi : ℤ) (hs : ∀ r, hi < r → p.f r = 0) :
    truncHi (e.karGf hp') hi ≫ truncHi (e.karGf hp') hi = truncHi (e.karGf hp') hi :=
  truncHi_idem hp' (e.karGf_kar hp') fun r hr ↦ e.gf_f_eq_zero (hs r hr)

protected def truncIdem (lo hi : ℤ) (hs : LTheory.SupportedIn p lo hi) : C' ⟶ C' :=
  LTheory.truncLo ((e.cutHi hp' hi fun r hr ↦ hs r (Or.inr hr)).karGf
    (e.cutHi_idem hp' hi fun r hr ↦ hs r (Or.inr hr))) lo

variable (lo hi : ℤ) (hs : LTheory.SupportedIn p lo hi)

lemma hx_lo : ∀ r, r < lo → ((e.cutHi hp' hi fun r hr ↦ hs r (Or.inr hr)).g ≫
    (e.cutHi hp' hi fun r hr ↦ hs r (Or.inr hr)).f).f r = 0 :=
  fun r hr ↦ LTheory.KarHtpyEquiv.gf_f_eq_zero _ (hs r (Or.inl hr))

lemma truncIdem_idem : e.truncIdem hp' lo hi hs ≫ e.truncIdem hp' lo hi hs =
    e.truncIdem hp' lo hi hs :=
  truncLo_idem (e.cutHi_idem hp' hi fun r hr ↦ hs r (Or.inr hr)) (LTheory.KarHtpyEquiv.karGf_kar _ _) (e.hx_lo hp' lo hi hs)

protected def trunc : LTheory.KarHtpyEquiv p (e.truncIdem hp' lo hi hs) :=
  (e.cutHi hp' hi fun r hr ↦ hs r (Or.inr hr)).trans
    (LTheory.truncLoEquiv (e.cutHi_idem hp' hi fun r hr ↦ hs r (Or.inr hr)) (LTheory.KarHtpyEquiv.karGf_kar _ _) (e.hx_lo hp' lo hi hs))

lemma supportedIn_truncIdem : LTheory.SupportedIn (e.truncIdem hp' lo hi hs) lo hi := by
  intro r hr
  rcases hr with hr | hr
  · exact truncLo_f_below _ (e.hx_lo hp' lo hi hs r hr) hr
  · rw [KarHtpyEquiv.truncIdem, ← p_comp_truncLo (e.cutHi_idem hp' hi fun r hr ↦ hs r (Or.inr hr)) (LTheory.KarHtpyEquiv.karGf_kar _ _)
      (e.hx_lo hp' lo hi hs), comp_f, truncHi_f_above _ (e.gf_f_eq_zero (hs r (Or.inr hr))) hr,
      zero_comp]

lemma p_comp_truncIdem : p' ≫ e.truncIdem hp' lo hi hs = e.truncIdem hp' lo hi hs := by
  rw [KarHtpyEquiv.truncIdem, ← p_comp_truncLo (e.cutHi_idem hp' hi fun r hr ↦ hs r (Or.inr hr)) (LTheory.KarHtpyEquiv.karGf_kar _ _)
      (e.hx_lo hp' lo hi hs), ← assoc, p_comp_truncHi hp' (e.karGf_kar hp')
      fun r hr ↦ e.gf_f_eq_zero (hs r (Or.inr hr))]

lemma truncIdem_comp_p : e.truncIdem hp' lo hi hs ≫ p' = e.truncIdem hp' lo hi hs := by
  rw [KarHtpyEquiv.truncIdem, ← truncLo_comp_p (e.cutHi_idem hp' hi fun r hr ↦ hs r (Or.inr hr)) (LTheory.KarHtpyEquiv.karGf_kar _ _)
      (e.hx_lo hp' lo hi hs), assoc, truncHi_comp_p hp' (e.karGf_kar hp')
      fun r hr ↦ e.gf_f_eq_zero (hs r (Or.inr hr))]

end KarHtpyEquiv

namespace SymPoincare

variable {J : Compression.StrictInvolution V} {N : ℤ}

protected abbrev transport (P : LTheory.SymPoincare J N) {C' : ChainComplex V ℤ} {p' : C' ⟶ C'} (hp' : p' ≫ p' = p')
    (hs : LTheory.SupportedIn p' 0 N) (e : LTheory.KarHtpyEquiv P.p p') : LTheory.SymPoincare J N where
  C := C'
  p := p'
  p_idem := hp'
  support := hs
  φ := Compression.dualHom J N e.f ≫ P.φ ≫ e.f
  φ_kar := by simp only [assoc, e.fp]; rw [← assoc, ← dualHom_comp, e.fp]
  symm := P.symm.conj e.f
  poincare := (e.dual J N).isKarEquiv.comp (LTheory.IsKarEquiv.comp P.poincare e.isKarEquiv
    (dualHom_idem P.p_idem) P.p_idem hp') (dualHom_idem hp') (dualHom_idem P.p_idem) hp'

@[simp] lemma transport_C.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N) {C' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p' : Quiver.Hom.{_lu0, max _lu1 _lu0} C' C'} (hp' : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} p' p') p') (hs : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} p' 0 N) (e : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} P) p'), Eq.{(max _lu1 _lu0) + 1} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.transport.{_lu0, _lu1} P hp' hs e)) C' := by intros; rfl
@[simp] lemma transport_p.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N) {C' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p' : Quiver.Hom.{_lu0, max _lu1 _lu0} C' C'} (hp' : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} p' p') p') (hs : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} p' 0 N) (e : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} P) p'), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.transport.{_lu0, _lu1} P hp' hs e)) p' := by intros; rfl
@[simp] lemma transport_φ.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N) {C' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p' : Quiver.Hom.{_lu0, max _lu1 _lu0} C' C'} (hp' : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} p' p') p') (hs : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} p' 0 N) (e : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} P) p'), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.φ.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.transport.{_lu0, _lu1} P hp' hs e)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J N (HSFormal.LTheory.KarHtpyEquiv.f.{_lu0, _lu1} e)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.φ.{_lu0, _lu1} P) (HSFormal.LTheory.KarHtpyEquiv.f.{_lu0, _lu1} e))) := by intros; rfl
protected def transportIsometry (P : LTheory.SymPoincare J N) {C' : ChainComplex V ℤ} {p' : C' ⟶ C'}
    (hp' : p' ≫ p' = p') (hs : LTheory.SupportedIn p' 0 N) (e : LTheory.KarHtpyEquiv P.p p') :
    SymPoincare.HomotopyIsometry P (P.transport hp' hs e) :=
  ⟨e.f, e.g, e.f_kar, e.g_kar, e.fg, e.gf, Homotopy.refl _⟩

@[simp] lemma transportIsometry_conj.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N) {C' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p' : Quiver.Hom.{_lu0, max _lu1 _lu0} C' C'} (hp' : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} p' p') p') (hs : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} p' 0 N) (e : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} P) p'), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.conj.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.transportIsometry.{_lu0, _lu1} P hp' hs e)) (Homotopy.refl.{_lu0, _lu1, 0} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J N (HSFormal.LTheory.KarHtpyEquiv.f.{_lu0, _lu1} e)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.φ.{_lu0, _lu1} P) (HSFormal.LTheory.KarHtpyEquiv.f.{_lu0, _lu1} e)))) := by intros; rfl
@[simp] lemma transportIsometry_f.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N) {C' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p' : Quiver.Hom.{_lu0, max _lu1 _lu0} C' C'} (hp' : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} p' p') p') (hs : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} p' 0 N) (e : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} P) p'), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.f.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.transportIsometry.{_lu0, _lu1} P hp' hs e)) (HSFormal.LTheory.KarHtpyEquiv.f.{_lu0, _lu1} e) := by intros; rfl
@[simp] lemma transportIsometry_fg.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N) {C' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p' : Quiver.Hom.{_lu0, max _lu1 _lu0} C' C'} (hp' : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} p' p') p') (hs : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} p' 0 N) (e : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} P) p'), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.fg.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.transportIsometry.{_lu0, _lu1} P hp' hs e)) (HSFormal.LTheory.KarHtpyEquiv.fg.{_lu0, _lu1} e) := by intros; rfl
@[simp] lemma transportIsometry_g.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N) {C' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p' : Quiver.Hom.{_lu0, max _lu1 _lu0} C' C'} (hp' : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} p' p') p') (hs : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} p' 0 N) (e : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} P) p'), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.g.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.transportIsometry.{_lu0, _lu1} P hp' hs e)) (HSFormal.LTheory.KarHtpyEquiv.g.{_lu0, _lu1} e) := by intros; rfl
@[simp] lemma transportIsometry_gf.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N) {C' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p' : Quiver.Hom.{_lu0, max _lu1 _lu0} C' C'} (hp' : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} p' p') p') (hs : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} p' 0 N) (e : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} P) p'), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.gf.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.transportIsometry.{_lu0, _lu1} P hp' hs e)) (HSFormal.LTheory.KarHtpyEquiv.gf.{_lu0, _lu1} e) := by intros; rfl
lemma isometric_transport (P : LTheory.SymPoincare J N) {C' : ChainComplex V ℤ} {p' : C' ⟶ C'}
    (hp' : p' ≫ p' = p') (hs : LTheory.SupportedIn p' 0 N) (e : LTheory.KarHtpyEquiv P.p p') :
    SymPoincare.Isometric P (P.transport hp' hs e) :=
  ⟨P.transportIsometry hp' hs e⟩

private abbrev transportTrunc (P : LTheory.SymPoincare J N) {C' : ChainComplex V ℤ} {p' : C' ⟶ C'}
    (hp' : p' ≫ p' = p') (e : LTheory.KarHtpyEquiv P.p p') : LTheory.SymPoincare J N :=
  P.transport (e.truncIdem_idem hp' 0 N P.support) (e.supportedIn_truncIdem hp' 0 N P.support)
    (e.trunc hp' 0 N P.support)

lemma isometric_transportTrunc (P : LTheory.SymPoincare J N) {C' : ChainComplex V ℤ} {p' : C' ⟶ C'}
    (hp' : p' ≫ p' = p') (e : LTheory.KarHtpyEquiv P.p p') : SymPoincare.Isometric P (P.transportTrunc hp' e) :=
  P.isometric_transport _ _ _

protected def HomotopyIsometry.toKarHtpyEquiv {P Q : LTheory.SymPoincare J N} (e : SymPoincare.HomotopyIsometry P Q) :
    LTheory.KarHtpyEquiv P.p Q.p :=
  ⟨e.f, e.g, e.p_comp_f, e.f_comp_p, e.p_comp_g, e.g_comp_p, e.fg, e.gf⟩

@[simp] lemma HomotopyIsometry.toKarHtpyEquiv_f.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (e : HSFormal.LTheory.SymPoincare.HomotopyIsometry.{_lu0, _lu1} P Q), Eq.{_lu0 + 1} (HSFormal.LTheory.KarHtpyEquiv.f.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.toKarHtpyEquiv.{_lu0, _lu1} e)) (HSFormal.LTheory.SymPoincare.HomotopyIsometry.f.{_lu0, _lu1} e) := by intros; rfl
@[simp] lemma HomotopyIsometry.toKarHtpyEquiv_fg.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (e : HSFormal.LTheory.SymPoincare.HomotopyIsometry.{_lu0, _lu1} P Q), Eq.{_lu0 + 1} (HSFormal.LTheory.KarHtpyEquiv.fg.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.toKarHtpyEquiv.{_lu0, _lu1} e)) (HSFormal.LTheory.SymPoincare.HomotopyIsometry.fg.{_lu0, _lu1} e) := by intros; rfl
@[simp] lemma HomotopyIsometry.toKarHtpyEquiv_g.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (e : HSFormal.LTheory.SymPoincare.HomotopyIsometry.{_lu0, _lu1} P Q), Eq.{_lu0 + 1} (HSFormal.LTheory.KarHtpyEquiv.g.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.toKarHtpyEquiv.{_lu0, _lu1} e)) (HSFormal.LTheory.SymPoincare.HomotopyIsometry.g.{_lu0, _lu1} e) := by intros; rfl
@[simp] lemma HomotopyIsometry.toKarHtpyEquiv_gf.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (e : HSFormal.LTheory.SymPoincare.HomotopyIsometry.{_lu0, _lu1} P Q), Eq.{_lu0 + 1} (HSFormal.LTheory.KarHtpyEquiv.gf.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.HomotopyIsometry.toKarHtpyEquiv.{_lu0, _lu1} e)) (HSFormal.LTheory.SymPoincare.HomotopyIsometry.gf.{_lu0, _lu1} e) := by intros; rfl
end SymPoincare

lemma Lconc.cls_transport {A : LTheory.InvCat} {N : ℤ} (P : LTheory.SymPoincare A.inv N)
    {C' : ChainComplex A ℤ} {p' : C' ⟶ C'} (hp' : p' ≫ p' = p') (hs : LTheory.SupportedIn p' 0 N)
    (e : LTheory.KarHtpyEquiv P.p p') : Lconc.cls (P.transport hp' hs e) = Lconc.cls P :=
  (cls_eq_of_isometry (P.transportIsometry hp' hs e)).symm

lemma Lconc.cls_transportTrunc {A : LTheory.InvCat} {N : ℤ} (P : LTheory.SymPoincare A.inv N)
    {C' : ChainComplex A ℤ} {p' : C' ⟶ C'} (hp' : p' ≫ p' = p') (e : LTheory.KarHtpyEquiv P.p p') :
    Lconc.cls (P.transportTrunc hp' e) = Lconc.cls P :=
  cls_transport _ _ _ _

section Susp

variable {B B' : ChainComplex V ℤ}

private abbrev susp (B : ChainComplex V ℤ) : ChainComplex V ℤ where
  X n := B.X (n - 1)
  d n n' := -B.d (n - 1) (n' - 1)
  shape n n' h := by
    rw [B.shape, neg_zero]
    simp only [ComplexShape.down_Rel] at h ⊢
    omega
  d_comp_d' n n' n'' _ _ := by simp

@[simp] lemma susp_X.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (B : ChainComplex.{_lu0, _lu1, 0} V ℤ) (n : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.susp.{_lu0, _lu1} B) n) (HomologicalComplex.X.{_lu0, _lu1, 0} B (HSub.hSub.{0, 0, 0} n 1)) := by intros; rfl
@[simp] lemma susp_d.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (B : ChainComplex.{_lu0, _lu1, 0} V ℤ) (n n' : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.d.{_lu0, _lu1, 0} (HSFormal.LTheory.susp.{_lu0, _lu1} B) n n') (Neg.neg.{_lu0} (HomologicalComplex.d.{_lu0, _lu1, 0} B (HSub.hSub.{0, 0, 0} n 1) (HSub.hSub.{0, 0, 0} n' 1))) := by intros; rfl
private def suspMap (f : B ⟶ B') : susp B ⟶ susp B' where
  f n := f.f (n - 1)

@[simp] lemma suspMap_f.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {B B' : ChainComplex.{_lu0, _lu1, 0} V ℤ} (f : Quiver.Hom.{_lu0, max _lu1 _lu0} B B') (n : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.suspMap.{_lu0, _lu1} f) n) (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} f (HSub.hSub.{0, 0, 0} n 1)) := by intros; rfl
@[simp]
lemma suspMap_comp {B'' : ChainComplex V ℤ} (f : B ⟶ B') (g : B' ⟶ B'') :
    suspMap (f ≫ g) = suspMap f ≫ suspMap g := rfl

private def suspHomotopy {f g : B ⟶ B'} (H : Homotopy f g) : Homotopy (suspMap f) (suspMap g) where
  hom n m := -H.hom (n - 1) (m - 1)
  zero n m h := by
    rw [H.zero, neg_zero]
    simp only [ComplexShape.down_Rel] at h ⊢
    omega
  comm n := by
    rw [dNext_eq _ (down_rel_pred n), prevD_eq _ (down_rel_succ n)]
    have h := homotopy_comm H (n - 1) (n - 1 - 1) (n + 1 - 1) (down_rel_pred _)
      (by simp only [ComplexShape.down_Rel]; omega)
    simp only [susp_d, suspMap_f, neg_comp, comp_neg, neg_neg, h]

lemma isKarEquiv_suspMap {e : B ⟶ B} {e' : B' ⟶ B'} {m : B ⟶ B'} (h : LTheory.IsKarEquiv e e' m) :
    LTheory.IsKarEquiv (suspMap e) (suspMap e') (suspMap m) := by
  obtain ⟨g, hg, ⟨H₁⟩, ⟨H₂⟩⟩ := h
  exact ⟨suspMap g, by rw [← suspMap_comp, ← suspMap_comp, hg], ⟨suspHomotopy H₁⟩,
    ⟨suspHomotopy H₂⟩⟩

end Susp

section ConeSplit

open homotopyCofiber

variable [HasBinaryBiproducts V] {B D : ChainComplex V ℤ} (j : B ⟶ D)

private def coneToSusp : LTheory.cone j ⟶ susp B where
  f n := fstX j n (n - 1) (down_rel_pred n)
  comm' n n' h := by
    obtain rfl : n' = n - 1 := by simp only [ComplexShape.down_Rel] at h; omega
    simp [d_fstX j n (n - 1) (n - 1 - 1) (down_rel_pred n) (down_rel_pred (n - 1))]

@[simp] lemma coneToSusp_f.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {B D : ChainComplex.{_lu0, _lu1, 0} V ℤ} (j : Quiver.Hom.{_lu0, max _lu1 _lu0} B D) (n : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.coneToSusp.{_lu0, _lu1} j) n) (HomologicalComplex.homotopyCofiber.fstX.{_lu0, _lu1, 0} j n (HSub.hSub.{0, 0, 0} n 1) (HSFormal.LTheory.down_rel_pred n)) := by intros; rfl
variable {j} {pB : B ⟶ B} {pD : D ⟶ D} (hB : pB ≫ pB = pB) (hD : pD ≫ pD = pD)
  (hj : pB ≫ j ≫ pD = j)

private def coneKarSplit : LTheory.KarSplit pD (LTheory.coneMap pB pD (comm_of_kar hB hD hj)) (suspMap pB) (pD ≫ inr j)
    (coneToSusp j ≫ suspMap pB) where
  t n := sndX j n ≫ pD.f n
  s n := pB.f (n - 1) ≫ inlX j (n - 1) n (down_rel_pred n)
  t_kar n := by simp [idem_f hD]
  s_kar n := by simp [idem_f_assoc hB]
  it n := by simp [idem_f hD]
  sq n := by simp [idem_f hB]
  total n := by
    rw [coneMap_f _ n (n - 1) (down_rel_pred n)]
    simp [idem_f_assoc hB, idem_f_assoc hD, add_comm]

end ConeSplit

section ConeFive

variable [HasFiniteBiproducts V] [HasBinaryBiproducts V] {B D B' D' : ChainComplex V ℤ}
  {j : B ⟶ D} {j' : B' ⟶ D'} {pB : B ⟶ B} {pD : D ⟶ D} {pB' : B' ⟶ B'} {pD' : D' ⟶ D'}

theorem isKarEquiv_coneMap (hB : pB ≫ pB = pB) (hD : pD ≫ pD = pD) (hB' : pB' ≫ pB' = pB')
    (hD' : pD' ≫ pD' = pD') (hj : pB ≫ j ≫ pD = j) (hj' : pB' ≫ j' ≫ pD' = j') {m : B ⟶ B'}
    {n : D ⟶ D'} (hm : pB ≫ m ≫ pB' = m) (hn : pD ≫ n ≫ pD' = n) (h : m ≫ j' = j ≫ n)
    (em : LTheory.IsKarEquiv pB pB' m) (en : LTheory.IsKarEquiv pD pD' n) :
    LTheory.IsKarEquiv (LTheory.coneMap pB pD (comm_of_kar hB hD hj)) (LTheory.coneMap pB' pD' (comm_of_kar hB' hD' hj'))
      (LTheory.coneMap m n h) := by
  have hm₁ := kar_left hB hm
  have hm₂ := kar_right hB' hm
  have hn₁ := kar_left hD hn
  have hn₂ := kar_right hD' hn
  refine isKarEquiv_middle hD (coneMap_idem _ hB hD) (by rw [← suspMap_comp, hB]) hD'
    (coneMap_idem _ hB' hD') (by rw [← suspMap_comp, hB']) ?_ ?_ ?_ ?_ (coneKarSplit hB hD hj)
    (coneKarSplit hB' hD' hj') hn ?_ ?_ ?_ ?_ en (isKarEquiv_suspMap em)
  · ext i; simp [idem_f_assoc hD]
  · ext i; simp [idem_f hB]
  · ext i; simp [idem_f_assoc hD']
  · ext i; simp [idem_f hB']
  · rw [coneMap_comp, coneMap_comp]; congr 1
  · rw [← suspMap_comp, ← suspMap_comp, hm]
  · ext i; simp [← comp_f_assoc, hn₁, hn₂]
  · ext i
    have e₁ : pB.f (i - 1) ≫ m.f (i - 1) = m.f (i - 1) := by rw [← comp_f, hm₁]
    have e₂ : m.f (i - 1) ≫ pB'.f (i - 1) = m.f (i - 1) := by rw [← comp_f, hm₂]
    simp only [comp_f, coneToSusp_f, suspMap_f, coneMap_f_fstX_assoc, assoc, e₁, e₂]

end ConeFive

section PairLemmas

variable {J : Compression.StrictInvolution V} {N : ℤ}

lemma transposeHomFamily_conj' {C D : ChainComplex V ℤ} (a : C ⟶ D)
    (h : ∀ i k, (Compression.dualComplex J N C).X i ⟶ C.X k) :
    LTheory.transposeHomFamily J N (C := D) (D := D) (fun i k ↦ (Compression.dualHom J N a).f i ≫ h i k ≫ a.f k) =
      fun i k ↦ (Compression.dualHom J N a).f i ≫ LTheory.transposeHomFamily J N h i k ≫ a.f k := by
  funext r r'
  simp only [LTheory.transposeHomFamily, dualHom_f, J.star_comp, J.star_star, bidual_hom_f,
    Linear.units_smul_comp, Linear.comp_units_smul, assoc, f_comp_eqToHom a (sub_sub_cancel N r')]

lemma transposeHomFamily_eq {C : ChainComplex V ℤ} {φ φ' : Compression.dualComplex J N C ⟶ C}
    {H : Homotopy φ φ'} (hH : LTheory.IsSymmHomotopy J N H) : LTheory.transposeHomFamily J N H.hom = H.hom := by
  rwa [LTheory.IsSymmHomotopy, transposeHomotopy_hom] at hH

lemma IsKarEquiv.of_comp_left {X Y Z : ChainComplex V ℤ} {e : X ⟶ X} {e' : Y ⟶ Y} {e'' : Z ⟶ Z}
    {a : X ⟶ Y} {b : Y ⟶ Z} (ha : LTheory.IsKarEquiv e e' a) (ha' : e ≫ a ≫ e' = a)
    (hab : LTheory.IsKarEquiv e e'' (a ≫ b)) (hb : e' ≫ b ≫ e'' = b) (he : e ≫ e = e)
    (he' : e' ≫ e' = e') (he'' : e'' ≫ e'' = e'') : LTheory.IsKarEquiv e' e'' b := by
  obtain ⟨a', ha'', ⟨H₁⟩, ⟨H₂⟩⟩ := ha
  have hinv : LTheory.IsKarEquiv e' e a' := ⟨a, ha', ⟨H₂⟩, ⟨H₁⟩⟩
  exact (hinv.comp hab he' he he'').of_homotopy
    (LTheory.homotopyCongr (H₁.compRight b) (assoc _ _ _) (kar_left he' hb))

section RelDuality

variable [HasBinaryBiproducts V] {B D : ChainComplex V ℤ} {j : B ⟶ D}
  {φ₁ φ₂ : Compression.dualComplex J N B ⟶ B}

open homotopyCofiber in

protected def transportRelDualityHomotopy (W : Homotopy φ₁ φ₂) (H₁ : Homotopy (Compression.dualHom J N j ≫ φ₁ ≫ j) 0)
    (H₂ : Homotopy (Compression.dualHom J N j ≫ φ₂ ≫ j) 0)
    (hH : ∀ r r', H₁.hom r r' = (Compression.dualHom J N j).f r ≫ W.hom r r' ≫ j.f r' + H₂.hom r r') :
    Homotopy (LTheory.relDuality H₁) (LTheory.relDuality H₂) where
  hom r r' := (r + 1).negOnePow •
    J.star (inlX j (N - r) (N + 1 - r) (down_rel_sub N r)) ≫ W.hom r r' ≫ j.f r'
  zero r r' h := by rw [W.zero r r' h]; simp
  comm r := by
    rw [dNext_eq _ (down_rel_pred r), prevD_eq _ (down_rel_succ r)]
    have hW := homotopy_comm W r (r - 1) (r + 1) (down_rel_pred r) (down_rel_succ r)
    have hR : LTheory.relTop H₁ r = (D.XIsoOfEq (by omega : N + 1 - r = N - (r - 1))).hom ≫
        (Compression.dualHom J N j).f (r - 1) ≫ W.hom (r - 1) r ≫ j.f r + LTheory.relTop H₂ r := by
      simp [LTheory.relTop, hH]
    have hrel : (ComplexShape.down ℤ).Rel (N + 1 - (r - 1)) (N + 1 - r) := by
      simp only [ComplexShape.down_Rel]; omega
    apply LTheory.cone.ext_star (J := J) j (N + 1 - r) (N - r) (down_rel_sub N r)
    · simp only [relDuality_f, dualComplex_d, comp_add, add_comp, assoc, Linear.comp_units_smul,
        Linear.units_smul_comp, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inlX_assoc, zero_comp,
        zero_add, LTheory.cone.star_fstX_d_assoc j _ _ _ hrel, neg_comp,
        LTheory.cone.star_fstX_inlX'_assoc j hrel (down_rel_sub N (r - 1)), hW, Hom.comm]
      rw [sub_add_cancel, star_d_XIsoOfEq_assoc]
      simp [Int.negOnePow_succ, smul_add, smul_smul]
    · simp only [relDuality_f, dualComplex_d, comp_add, add_comp, assoc, Linear.comp_units_smul,
        Linear.units_smul_comp, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inlX_assoc, zero_comp,
        add_zero, LTheory.cone.star_sndX_d_assoc j _ _ hrel, hR,
        LTheory.cone.star_fstX_inlX'_assoc j hrel (down_rel_sub N (r - 1)), comp_zero, smul_zero]
      rw [sub_add_cancel, star_f_XIsoOfEq_assoc]
      simp [smul_smul]

lemma relDuality_comp_pD {pD : D ⟶ D} (hj : j ≫ pD = j) (H : Homotopy (Compression.dualHom J N j ≫ φ₁ ≫ j) 0)
    (hH : ∀ r r', H.hom r r' ≫ pD.f r' = H.hom r r') : LTheory.relDuality H ≫ pD = LTheory.relDuality H := by
  have hj' (i : ℤ) : j.f i ≫ pD.f i = j.f i := by rw [← comp_f, hj]
  ext r
  simp [LTheory.relTop, hH, hj']

end RelDuality

end PairLemmas

namespace SymPair

open homotopyCofiber

variable [HasBinaryBiproducts V] {J : Compression.StrictInvolution V} {N : ℤ}

section TransportD

variable (X : LTheory.SymPair J N) {D' : ChainComplex V ℤ} {pD' : D' ⟶ D'} (e : LTheory.KarHtpyEquiv X.pD pD')

protected def transportDδφ : Homotopy (Compression.dualHom J N (X.j ≫ e.f) ≫ X.bd.φ ≫ X.j ≫ e.f) 0 :=
  LTheory.homotopyCongr ((X.δφ.compRight e.f).compLeft (Compression.dualHom J N e.f)) (by simp) (by simp)

@[simp]
lemma transportDδφ_hom (r r' : ℤ) : (X.transportDδφ e).hom r r' =
    (Compression.dualHom J N e.f).f r ≫ X.δφ.hom r r' ≫ e.f.f r' := rfl

lemma relTop_transportDδφ (r : ℤ) :
    LTheory.relTop (X.transportDδφ e) r = J.star (e.f.f (N + 1 - r)) ≫ LTheory.relTop X.δφ r ≫ e.f.f r := by
  simp only [LTheory.relTop, transportDδφ_hom, dualHom_f, assoc, star_f_XIsoOfEq_assoc]

lemma relDuality_transportDδφ (hc : X.bd.p ≫ X.j ≫ e.f = X.j ≫ e.f) :
    LTheory.relDuality (X.transportDδφ e) = Compression.dualHom J (N + 1) (LTheory.coneMap _ _ hc) ≫ X.Ψ ≫ e.f := by
  ext r
  have hφ : J.star (X.bd.p.f (N - r)) ≫ X.bd.φ.f r = X.bd.φ.f r := by
    rw [← dualHom_f, ← comp_f, X.bd.dualHom_p_comp_φ]
  simp [star_coneMap_f hc _ _ (down_rel_sub N r), relTop_transportDδφ, reassoc_of% hφ, add_comm]

lemma transportDδφ_kar (r r' : ℤ) :
    (Compression.dualHom J N pD').f r ≫ (X.transportDδφ e).hom r r' ≫ pD'.f r' = (X.transportDδφ e).hom r r' := by
  have h₁ : (Compression.dualHom J N pD').f r ≫ (Compression.dualHom J N e.f).f r = (Compression.dualHom J N e.f).f r := by
    rw [← comp_f, ← dualHom_comp, e.fp]
  have h₂ : e.f.f r' ≫ pD'.f r' = e.f.f r' := by rw [← comp_f, e.fp]
  simp only [transportDδφ_hom, assoc, h₂, reassoc_of% h₁]

lemma isSymmHomotopy_transportDδφ : LTheory.IsSymmHomotopy J N (X.transportDδφ e) := by
  rw [LTheory.IsSymmHomotopy, transposeHomotopy_hom]
  have e₁ : (X.transportDδφ e).hom =
      fun r r' ↦ (Compression.dualHom J N e.f).f r ≫ X.δφ.hom r r' ≫ e.f.f r' := rfl
  rw [e₁, transposeHomFamily_conj', transposeHomFamily_eq X.symm]

variable [HasFiniteBiproducts V]

protected abbrev transportD (hpD' : pD' ≫ pD' = pD') (hs : LTheory.SupportedIn pD' 0 (N + 1)) : LTheory.SymPair J N where
  bd := X.bd
  D := D'
  pD := pD'
  pD_idem := hpD'
  support := hs
  j := X.j ≫ e.f
  j_kar := by simp
  δφ := X.transportDδφ e
  δφ_kar := X.transportDδφ_kar e
  symm := X.isSymmHomotopy_transportDδφ e
  poincare := by
    have hc : X.bd.p ≫ X.j ≫ e.f = X.j ≫ e.f := by simp
    rw [relDuality_transportDδφ X e hc]
    have hC := isKarEquiv_coneMap X.bd.p_idem X.pD_idem X.bd.p_idem hpD' X.j_kar
      (j' := X.j ≫ e.f) (by simp) (by simp) e.f_kar hc
      (LTheory.KarHtpyEquiv.refl X.bd.p_idem).isKarEquiv e.isKarEquiv
    exact hC.dualHom.comp (X.poincare.comp e.isKarEquiv (dualHom_coneIdem_idem X) X.pD_idem hpD')
      (dualHom_idem (coneMap_idem _ X.bd.p_idem hpD')) (dualHom_coneIdem_idem X) hpD'

@[simp] lemma transportD_D.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (X : HSFormal.LTheory.SymPair.{_lu0, _lu1} J N) {D' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {pD' : Quiver.Hom.{_lu0, max _lu1 _lu0} D' D'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} (HSFormal.LTheory.SymPair.pD.{_lu0, _lu1} X) pD') [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] (hpD' : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} pD' pD') pD') (hs : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} pD' 0 (HAdd.hAdd.{0, 0, 0} N 1)), Eq.{(max _lu1 _lu0) + 1} (HSFormal.LTheory.SymPair.D.{_lu0, _lu1} (HSFormal.LTheory.SymPair.transportD.{_lu0, _lu1} X e hpD' hs)) D' := by intros; rfl
@[simp] lemma transportD_bd.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (X : HSFormal.LTheory.SymPair.{_lu0, _lu1} J N) {D' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {pD' : Quiver.Hom.{_lu0, max _lu1 _lu0} D' D'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} (HSFormal.LTheory.SymPair.pD.{_lu0, _lu1} X) pD') [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] (hpD' : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} pD' pD') pD') (hs : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} pD' 0 (HAdd.hAdd.{0, 0, 0} N 1)), Eq.{max (_lu1 + 1) (_lu0 + 1)} (HSFormal.LTheory.SymPair.bd.{_lu0, _lu1} (HSFormal.LTheory.SymPair.transportD.{_lu0, _lu1} X e hpD' hs)) (HSFormal.LTheory.SymPair.bd.{_lu0, _lu1} X) := by intros; rfl
@[simp] lemma transportD_j.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (X : HSFormal.LTheory.SymPair.{_lu0, _lu1} J N) {D' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {pD' : Quiver.Hom.{_lu0, max _lu1 _lu0} D' D'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} (HSFormal.LTheory.SymPair.pD.{_lu0, _lu1} X) pD') [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] (hpD' : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} pD' pD') pD') (hs : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} pD' 0 (HAdd.hAdd.{0, 0, 0} N 1)), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPair.j.{_lu0, _lu1} (HSFormal.LTheory.SymPair.transportD.{_lu0, _lu1} X e hpD' hs)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPair.j.{_lu0, _lu1} X) (HSFormal.LTheory.KarHtpyEquiv.f.{_lu0, _lu1} e)) := by intros; rfl
@[simp] lemma transportD_pD.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (X : HSFormal.LTheory.SymPair.{_lu0, _lu1} J N) {D' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {pD' : Quiver.Hom.{_lu0, max _lu1 _lu0} D' D'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} (HSFormal.LTheory.SymPair.pD.{_lu0, _lu1} X) pD') [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] (hpD' : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} pD' pD') pD') (hs : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} pD' 0 (HAdd.hAdd.{0, 0, 0} N 1)), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPair.pD.{_lu0, _lu1} (HSFormal.LTheory.SymPair.transportD.{_lu0, _lu1} X e hpD' hs)) pD' := by intros; rfl
@[simp] lemma transportD_δφ.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} (X : HSFormal.LTheory.SymPair.{_lu0, _lu1} J N) {D' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {pD' : Quiver.Hom.{_lu0, max _lu1 _lu0} D' D'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} (HSFormal.LTheory.SymPair.pD.{_lu0, _lu1} X) pD') [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] (hpD' : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} pD' pD') pD') (hs : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} pD' 0 (HAdd.hAdd.{0, 0, 0} N 1)), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPair.δφ.{_lu0, _lu1} (HSFormal.LTheory.SymPair.transportD.{_lu0, _lu1} X e hpD' hs)) (HSFormal.LTheory.SymPair.transportDδφ.{_lu0, _lu1} X e) := by intros; rfl
end TransportD

section TransportBd

variable [Linear ℚ V] (X : LTheory.SymPair J N) {C' : ChainComplex V ℤ} {p' : C' ⟶ C'}
  (e : LTheory.KarHtpyEquiv X.bd.p p')

protected def bdW₀ : Homotopy (Compression.dualHom J N (e.f ≫ e.g) ≫ X.bd.φ ≫ e.f ≫ e.g) X.bd.φ :=
  LTheory.karHomotopy (p := Compression.dualHom J N X.bd.p) (q := X.bd.p)
    (LTheory.homotopyCongr (LTheory.conjHomotopy e.fg (Homotopy.refl X.bd.φ)) rfl X.bd.φ_kar)
    (by simp only [assoc, e.gp]; rw [← assoc (Compression.dualHom J N X.bd.p), ← dualHom_comp, assoc, e.gp])
    X.bd.φ_kar

omit [Linear ℚ V] in
lemma bdW₀_kar (r r' : ℤ) : (Compression.dualHom J N X.bd.p).f r ≫ (X.bdW₀ e).hom r r' ≫ X.bd.p.f r' =
    (X.bdW₀ e).hom r r' := by
  have h₁ (i : ℤ) : X.bd.p.f i ≫ X.bd.p.f i = X.bd.p.f i := idem_f X.bd.p_idem i
  have h₂ : J.star (X.bd.p.f (N - r)) ≫ J.star (X.bd.p.f (N - r)) = J.star (X.bd.p.f (N - r)) := by
    rw [← J.star_comp, h₁]
  simp [SymPair.bdW₀, h₁, reassoc_of% h₂]

protected def bdW : Homotopy (Compression.dualHom J N (e.f ≫ e.g) ≫ X.bd.φ ≫ e.f ≫ e.g) X.bd.φ :=
  LTheory.symmHomotopy (X.bd.symm.conj _) X.bd.symm (X.bdW₀ e)

lemma bdW_kar (r r' : ℤ) : (Compression.dualHom J N X.bd.p).f r ≫ (X.bdW e).hom r r' ≫ X.bd.p.f r' =
    (X.bdW e).hom r r' :=
  kar_symmHomotopy_hom X.bd.p_idem _ _ _ (X.bdW₀_kar e) r r'

protected def transportBdδφ₀ :
    Homotopy (Compression.dualHom J N X.j ≫ (Compression.dualHom J N (e.f ≫ e.g) ≫ X.bd.φ ≫ e.f ≫ e.g) ≫ X.j) 0 :=
  (((X.bdW e).compRight X.j).compLeft (Compression.dualHom J N X.j)).trans X.δφ

protected def transportBdδφ : Homotopy (Compression.dualHom J N (e.g ≫ X.j) ≫ (Compression.dualHom J N e.f ≫ X.bd.φ ≫ e.f) ≫
    e.g ≫ X.j) 0 :=
  LTheory.homotopyCongr (X.transportBdδφ₀ e) (by simp) rfl

lemma transportBdδφ_hom : (X.transportBdδφ e).hom =
    (fun r r' ↦ (Compression.dualHom J N X.j).f r ≫ (X.bdW e).hom r r' ≫ X.j.f r') + X.δφ.hom := rfl

lemma transportBdδφ_kar (r r' : ℤ) : (Compression.dualHom J N X.pD).f r ≫ (X.transportBdδφ e).hom r r' ≫
    X.pD.f r' = (X.transportBdδφ e).hom r r' := by
  have h₁ : (Compression.dualHom J N X.pD).f r ≫ (Compression.dualHom J N X.j).f r = (Compression.dualHom J N X.j).f r := by
    rw [← comp_f, ← dualHom_comp, X.j_comp_pD]
  have h₂ : X.j.f r' ≫ X.pD.f r' = X.j.f r' := by rw [← comp_f, X.j_comp_pD]
  simp only [transportBdδφ_hom, Pi.add_apply, comp_add, add_comp, assoc, h₂, reassoc_of% h₁,
    X.δφ_kar]

lemma isSymmHomotopy_transportBdδφ : LTheory.IsSymmHomotopy J N (X.transportBdδφ e) := by
  rw [LTheory.IsSymmHomotopy, transposeHomotopy_hom, transportBdδφ_hom, transposeHomFamily_add,
    transposeHomFamily_conj', transposeHomFamily_eq (show LTheory.IsSymmHomotopy J N (X.bdW e) from
      isSymmHomotopy_symmHomotopy _ _ _), transposeHomFamily_eq X.symm]

variable [HasFiniteBiproducts V]

lemma isKarEquiv_transportBd (hp' : p' ≫ p' = p') (hj : p' ≫ (e.g ≫ X.j) ≫ X.pD = e.g ≫ X.j) :
    LTheory.IsKarEquiv (Compression.dualHom J (N + 1) (LTheory.coneMap p' X.pD (comm_of_kar hp' X.pD_idem hj))) X.pD
      (LTheory.relDuality (X.transportBdδφ e)) := by
  have hc : e.g ≫ X.j = (e.g ≫ X.j) ≫ X.pD := by simp
  have hC := isKarEquiv_coneMap hp' X.pD_idem X.bd.p_idem X.pD_idem hj X.j_kar e.g_kar
    (by simp) hc e.symm.isKarEquiv (LTheory.KarHtpyEquiv.refl X.pD_idem).isKarEquiv
  have hl (r r' : ℤ) : (Compression.dualHom J N X.pD).f r ≫ (X.transportBdδφ e).hom r r' =
      (X.transportBdδφ e).hom r r' := by
    conv_lhs => rw [← X.transportBdδφ_kar e]
    rw [← assoc, ← comp_f, ← dualHom_comp, X.pD_idem, X.transportBdδφ_kar]
  have hr (r r' : ℤ) : (X.transportBdδφ e).hom r r' ≫ X.pD.f r' = (X.transportBdδφ e).hom r r' := by
    conv_lhs => rw [← X.transportBdδφ_kar e]
    rw [assoc, assoc, ← comp_f, X.pD_idem, X.transportBdδφ_kar]
  have hid : Compression.dualHom J (N + 1) (LTheory.coneMap _ _ hc) ≫ LTheory.relDuality (X.transportBdδφ e) =
      LTheory.relDuality (X.transportBdδφ₀ e) := by
    ext r
    simp [star_coneMap_f hc _ _ (down_rel_sub N r), star_comp_relTop _ hl]
    rfl
  have hΨ := X.poincare.of_homotopy (LTheory.homotopyCongr (LTheory.transportRelDualityHomotopy (X.bdW e)
    (X.transportBdδφ₀ e) X.δφ fun _ _ ↦ rfl).symm rfl hid.symm)
  refine LTheory.IsKarEquiv.of_comp_left hC.dualHom (dualHom_kar ?_) hΨ ?_
    (dualHom_coneIdem_idem X) (dualHom_idem (coneMap_idem _ hp' X.pD_idem)) X.pD_idem
  · rw [coneMap_comp, coneMap_comp]; congr 1 <;> simp
  · have hφ' : Compression.dualHom J N p' ≫ (Compression.dualHom J N e.f ≫ X.bd.φ ≫ e.f) =
        Compression.dualHom J N e.f ≫ X.bd.φ ≫ e.f := by rw [← assoc, ← dualHom_comp, e.fp]
    rw [← assoc, dualHom_coneMap_comp_relDuality _ _ hφ' hl, relDuality_comp_pD (by simp) _ hr]

protected abbrev transportBd (hp' : p' ≫ p' = p') (hs : LTheory.SupportedIn p' 0 N) : LTheory.SymPair J N where
  bd := X.bd.transport hp' hs e
  D := X.D
  pD := X.pD
  pD_idem := X.pD_idem
  support := X.support
  j := e.g ≫ X.j
  j_kar := by simp
  δφ := X.transportBdδφ e
  δφ_kar := X.transportBdδφ_kar e
  symm := X.isSymmHomotopy_transportBdδφ e
  poincare := X.isKarEquiv_transportBd e hp' (by simp)

@[simp] lemma transportBd_D.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] (X : HSFormal.LTheory.SymPair.{_lu0, _lu1} J N) {C' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p' : Quiver.Hom.{_lu0, max _lu1 _lu0} C' C'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} (HSFormal.LTheory.SymPair.bd.{_lu0, _lu1} X)) p') [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] (hp' : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} p' p') p') (hs : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} p' 0 N), Eq.{(max _lu1 _lu0) + 1} (HSFormal.LTheory.SymPair.D.{_lu0, _lu1} (HSFormal.LTheory.SymPair.transportBd.{_lu0, _lu1} X e hp' hs)) (HSFormal.LTheory.SymPair.D.{_lu0, _lu1} X) := by intros; rfl
@[simp] lemma transportBd_bd.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] (X : HSFormal.LTheory.SymPair.{_lu0, _lu1} J N) {C' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p' : Quiver.Hom.{_lu0, max _lu1 _lu0} C' C'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} (HSFormal.LTheory.SymPair.bd.{_lu0, _lu1} X)) p') [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] (hp' : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} p' p') p') (hs : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} p' 0 N), Eq.{max (_lu1 + 1) (_lu0 + 1)} (HSFormal.LTheory.SymPair.bd.{_lu0, _lu1} (HSFormal.LTheory.SymPair.transportBd.{_lu0, _lu1} X e hp' hs)) (HSFormal.LTheory.SymPoincare.transport.{_lu0, _lu1} (HSFormal.LTheory.SymPair.bd.{_lu0, _lu1} X) hp' hs e) := by intros; rfl
@[simp] lemma transportBd_j.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] (X : HSFormal.LTheory.SymPair.{_lu0, _lu1} J N) {C' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p' : Quiver.Hom.{_lu0, max _lu1 _lu0} C' C'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} (HSFormal.LTheory.SymPair.bd.{_lu0, _lu1} X)) p') [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] (hp' : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} p' p') p') (hs : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} p' 0 N), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPair.j.{_lu0, _lu1} (HSFormal.LTheory.SymPair.transportBd.{_lu0, _lu1} X e hp' hs)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.KarHtpyEquiv.g.{_lu0, _lu1} e) (HSFormal.LTheory.SymPair.j.{_lu0, _lu1} X)) := by intros; rfl
@[simp] lemma transportBd_pD.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] (X : HSFormal.LTheory.SymPair.{_lu0, _lu1} J N) {C' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p' : Quiver.Hom.{_lu0, max _lu1 _lu0} C' C'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} (HSFormal.LTheory.SymPair.bd.{_lu0, _lu1} X)) p') [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] (hp' : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} p' p') p') (hs : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} p' 0 N), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPair.pD.{_lu0, _lu1} (HSFormal.LTheory.SymPair.transportBd.{_lu0, _lu1} X e hp' hs)) (HSFormal.LTheory.SymPair.pD.{_lu0, _lu1} X) := by intros; rfl
@[simp] lemma transportBd_δφ.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Linear.{0, _lu0, _lu1} ℚ V] (X : HSFormal.LTheory.SymPair.{_lu0, _lu1} J N) {C' : ChainComplex.{_lu0, _lu1, 0} V ℤ} {p' : Quiver.Hom.{_lu0, max _lu1 _lu0} C' C'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} (HSFormal.LTheory.SymPair.bd.{_lu0, _lu1} X)) p') [CategoryTheory.Limits.HasFiniteBiproducts.{_lu0, _lu1} V] (hp' : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} p' p') p') (hs : HSFormal.LTheory.SupportedIn.{_lu0, _lu1} p' 0 N), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPair.δφ.{_lu0, _lu1} (HSFormal.LTheory.SymPair.transportBd.{_lu0, _lu1} X e hp' hs)) (HSFormal.LTheory.SymPair.transportBdδφ.{_lu0, _lu1} X e) := by intros; rfl
private abbrev transportBdTrunc (hp' : p' ≫ p' = p') : LTheory.SymPair J N :=
  X.transportBd (e.trunc hp' 0 N X.bd.support) (e.truncIdem_idem hp' 0 N X.bd.support)
    (e.supportedIn_truncIdem hp' 0 N X.bd.support)

end TransportBd

section TransportBoth

variable [Linear ℚ V] [HasFiniteBiproducts V] (X : LTheory.SymPair J N) {C' D' : ChainComplex V ℤ}
  {p' : C' ⟶ C'} {pD' : D' ⟶ D'} (e : LTheory.KarHtpyEquiv X.bd.p p') (eD : LTheory.KarHtpyEquiv X.pD pD')

protected abbrev transport (hp' : p' ≫ p' = p') (hs : LTheory.SupportedIn p' 0 N) (hpD' : pD' ≫ pD' = pD')
    (hsD : LTheory.SupportedIn pD' 0 (N + 1)) : LTheory.SymPair J N :=
  (X.transportBd e hp' hs).transportD eD hpD' hsD

lemma transport_bd (hp' : p' ≫ p' = p') (hs : LTheory.SupportedIn p' 0 N) (hpD' : pD' ≫ pD' = pD')
    (hsD : LTheory.SupportedIn pD' 0 (N + 1)) :
    (X.transport e eD hp' hs hpD' hsD).bd = X.bd.transport hp' hs e := rfl

lemma transport_j (hp' : p' ≫ p' = p') (hs : LTheory.SupportedIn p' 0 N) (hpD' : pD' ≫ pD' = pD')
    (hsD : LTheory.SupportedIn pD' 0 (N + 1)) :
    (X.transport e eD hp' hs hpD' hsD).j = (e.g ≫ X.j) ≫ eD.f := rfl

private def transportSquare (hp' : p' ≫ p' = p') (hs : LTheory.SupportedIn p' 0 N) (hpD' : pD' ≫ pD' = pD')
    (hsD : LTheory.SupportedIn pD' 0 (N + 1)) :
    Homotopy (e.f ≫ (X.transport e eD hp' hs hpD' hsD).j) (X.j ≫ eD.f) :=
  LTheory.homotopyCongr ((e.fg.compRight X.j).compRight eD.f) (by simp) (by simp)

private abbrev transportTrunc (hp' : p' ≫ p' = p') (hpD' : pD' ≫ pD' = pD') : LTheory.SymPair J N :=
  X.transport (e.trunc hp' 0 N X.bd.support) (eD.trunc hpD' 0 (N + 1) X.support)
    (e.truncIdem_idem hp' 0 N X.bd.support) (e.supportedIn_truncIdem hp' 0 N X.bd.support)
    (eD.truncIdem_idem hpD' 0 (N + 1) X.support) (eD.supportedIn_truncIdem hpD' 0 (N + 1) X.support)

end TransportBoth

end SymPair

lemma NullCobordant.transport [HasFiniteBiproducts V] [HasBinaryBiproducts V] [Linear ℚ V]
    {J : Compression.StrictInvolution V} {N : ℤ} {P : LTheory.SymPoincare J N} (h : LTheory.NullCobordant P)
    {C' : ChainComplex V ℤ} {p' : C' ⟶ C'} (hp' : p' ≫ p' = p') (hs : LTheory.SupportedIn p' 0 N)
    (e : LTheory.KarHtpyEquiv P.p p') : LTheory.NullCobordant (P.transport hp' hs e) := by
  obtain ⟨X, rfl⟩ := h
  exact ⟨X.transportBd e hp' hs, rfl⟩

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.Glue
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex homotopyCofiber
  HSFormal.Compression

noncomputable section

universe v u

variable {V : Type u} [Category.{v} V] [Preadditive V] {J : Compression.StrictInvolution V} {N : ℤ}

variable [HasBinaryBiproducts V]

protected structure PairOn (P : LTheory.SymPoincare J N) where
  D : ChainComplex V ℤ
  pD : D ⟶ D
  pD_idem : pD ≫ pD = pD
  support : LTheory.SupportedIn pD 0 (N + 1)
  j : P.C ⟶ D
  j_kar : P.p ≫ j ≫ pD = j
  δφ : Homotopy (Compression.dualHom J N j ≫ P.φ ≫ j) 0
  δφ_kar : ∀ r r', (Compression.dualHom J N pD).f r ≫ δφ.hom r r' ≫ pD.f r' = δφ.hom r r'
  symm : LTheory.IsSymmHomotopy J N δφ
  poincare : LTheory.IsKarEquiv (Compression.dualHom J (N + 1) (LTheory.coneMap P.p pD (comm_of_kar P.p_idem pD_idem j_kar)))
    pD (LTheory.relDuality δφ)

namespace PairOn

variable {P : LTheory.SymPoincare J N}

protected abbrev toPair (T : LTheory.PairOn P) : LTheory.SymPair J N :=
  ⟨P, T.D, T.pD, T.pD_idem, T.support, T.j, T.j_kar, T.δφ, T.δφ_kar, T.symm, T.poincare⟩

@[simp] lemma toPair_D.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (T : HSFormal.LTheory.PairOn.{_lu0, _lu1} P), Eq.{(max _lu1 _lu0) + 1} (HSFormal.LTheory.SymPair.D.{_lu0, _lu1} (HSFormal.LTheory.PairOn.toPair.{_lu0, _lu1} T)) (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} T) := by intros; rfl
@[simp] lemma toPair_bd.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (T : HSFormal.LTheory.PairOn.{_lu0, _lu1} P), Eq.{max (_lu1 + 1) (_lu0 + 1)} (HSFormal.LTheory.SymPair.bd.{_lu0, _lu1} (HSFormal.LTheory.PairOn.toPair.{_lu0, _lu1} T)) P := by intros; rfl
@[simp] lemma toPair_j.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (T : HSFormal.LTheory.PairOn.{_lu0, _lu1} P), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPair.j.{_lu0, _lu1} (HSFormal.LTheory.PairOn.toPair.{_lu0, _lu1} T)) (HSFormal.LTheory.PairOn.j.{_lu0, _lu1} T) := by intros; rfl
@[simp] lemma toPair_pD.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (T : HSFormal.LTheory.PairOn.{_lu0, _lu1} P), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPair.pD.{_lu0, _lu1} (HSFormal.LTheory.PairOn.toPair.{_lu0, _lu1} T)) (HSFormal.LTheory.PairOn.pD.{_lu0, _lu1} T) := by intros; rfl
@[simp] lemma toPair_δφ.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (T : HSFormal.LTheory.PairOn.{_lu0, _lu1} P), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPair.δφ.{_lu0, _lu1} (HSFormal.LTheory.PairOn.toPair.{_lu0, _lu1} T)) (HSFormal.LTheory.PairOn.δφ.{_lu0, _lu1} T) := by intros; rfl
end PairOn

protected abbrev SymPair.toPairOn (T : LTheory.SymPair J N) : LTheory.PairOn T.bd :=
  ⟨T.D, T.pD, T.pD_idem, T.support, T.j, T.j_kar, T.δφ, T.δφ_kar, T.symm, T.poincare⟩

lemma nullCobordant_iff_nonempty_pairOn {P : LTheory.SymPoincare J N} :
    LTheory.NullCobordant P ↔ Nonempty (LTheory.PairOn P) :=
  ⟨fun ⟨T, hT⟩ ↦ hT ▸ ⟨T.toPairOn⟩, fun ⟨T⟩ ↦ ⟨T.toPair, rfl⟩⟩

protected structure BdSplit (P A B : LTheory.SymPoincare J N) where
  ιA : A.C ⟶ P.C
  ιB : B.C ⟶ P.C
  πA : P.C ⟶ A.C
  πB : P.C ⟶ B.C
  ιA_kar : A.p ≫ ιA ≫ P.p = ιA
  ιB_kar : B.p ≫ ιB ≫ P.p = ιB
  πA_kar : P.p ≫ πA ≫ A.p = πA
  πB_kar : P.p ≫ πB ≫ B.p = πB
  ιA_πA : ιA ≫ πA = A.p
  ιB_πB : ιB ≫ πB = B.p
  ιA_πB : ιA ≫ πB = 0
  ιB_πA : ιB ≫ πA = 0
  total : πA ≫ ιA + πB ≫ ιB = P.p
  φ_eq : P.φ = Compression.dualHom J N ιA ≫ A.φ ≫ ιA + Compression.dualHom J N ιB ≫ B.φ ≫ ιB

namespace PairOn

variable {P : LTheory.SymPoincare J N} (T : LTheory.PairOn P)

@[simp]
lemma pD_idem_f (n : ℤ) : T.pD.f n ≫ T.pD.f n = T.pD.f n := idem_f T.pD_idem n

@[simp] lemma pD_idem_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (T : HSFormal.LTheory.PairOn.{_lu0, _lu1} P) (n : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} T) n) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.pD.{_lu0, _lu1} T) n) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.pD.{_lu0, _lu1} T) n) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.pD.{_lu0, _lu1} T) n) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.PairOn.pD_idem_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma j_pD_f (n : ℤ) : T.j.f n ≫ T.pD.f n = T.j.f n := by
  rw [← comp_f]; exact congrArg (fun f ↦ f.f n) T.toPair.j_comp_pD

@[simp]
lemma p_j_f (n : ℤ) : P.p.f n ≫ T.j.f n = T.j.f n := by
  rw [← comp_f]; exact congrArg (fun f ↦ f.f n) T.toPair.p_comp_j

protected abbrev coneIdem : LTheory.cone T.j ⟶ LTheory.cone T.j :=
  LTheory.coneMap P.p T.pD (comm_of_kar P.p_idem T.pD_idem T.j_kar)

end PairOn

namespace BdSplit

variable {P A B : LTheory.SymPoincare J N} (σ : LTheory.BdSplit P A B) (n : ℤ)

omit [HasBinaryBiproducts V]

@[simp]
lemma ιA_πA_f : σ.ιA.f n ≫ σ.πA.f n = A.p.f n := by rw [← comp_f, σ.ιA_πA]
@[simp] lemma ιA_πA_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P A B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (σ : HSFormal.LTheory.BdSplit.{_lu0, _lu1} P A B) (n : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} A) n) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.BdSplit.ιA.{_lu0, _lu1} σ) n) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.BdSplit.πA.{_lu0, _lu1} σ) n) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} A) n) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.BdSplit.ιA_πA_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma ιB_πB_f : σ.ιB.f n ≫ σ.πB.f n = B.p.f n := by rw [← comp_f, σ.ιB_πB]
@[simp] lemma ιB_πB_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P A B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (σ : HSFormal.LTheory.BdSplit.{_lu0, _lu1} P A B) (n : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) n) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.BdSplit.ιB.{_lu0, _lu1} σ) n) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.BdSplit.πB.{_lu0, _lu1} σ) n) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} B) n) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.BdSplit.ιB_πB_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma ιA_πB_f : σ.ιA.f n ≫ σ.πB.f n = 0 := by rw [← comp_f, σ.ιA_πB, zero_f]
@[simp] lemma ιA_πB_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P A B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (σ : HSFormal.LTheory.BdSplit.{_lu0, _lu1} P A B) (n : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) n) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.BdSplit.ιA.{_lu0, _lu1} σ) n) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.BdSplit.πB.{_lu0, _lu1} σ) n) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} 0 h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.BdSplit.ιA_πB_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma ιB_πA_f : σ.ιB.f n ≫ σ.πA.f n = 0 := by rw [← comp_f, σ.ιB_πA, zero_f]
@[simp] lemma ιB_πA_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P A B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (σ : HSFormal.LTheory.BdSplit.{_lu0, _lu1} P A B) (n : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} A) n) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.BdSplit.ιB.{_lu0, _lu1} σ) n) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.BdSplit.πA.{_lu0, _lu1} σ) n) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} 0 h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.BdSplit.ιB_πA_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma p_ιA_f : A.p.f n ≫ σ.ιA.f n = σ.ιA.f n := kar_left_f A.p_idem σ.ιA_kar n
@[simp] lemma p_ιA_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P A B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (σ : HSFormal.LTheory.BdSplit.{_lu0, _lu1} P A B) (n : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) n) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} A) n) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.BdSplit.ιA.{_lu0, _lu1} σ) n) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.BdSplit.ιA.{_lu0, _lu1} σ) n) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.BdSplit.p_ιA_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma ιA_p_f : σ.ιA.f n ≫ P.p.f n = σ.ιA.f n := kar_right_f P.p_idem σ.ιA_kar n
@[simp] lemma ιA_p_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P A B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (σ : HSFormal.LTheory.BdSplit.{_lu0, _lu1} P A B) (n : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) n) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.BdSplit.ιA.{_lu0, _lu1} σ) n) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} P) n) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.BdSplit.ιA.{_lu0, _lu1} σ) n) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.BdSplit.ιA_p_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma p_ιB_f : B.p.f n ≫ σ.ιB.f n = σ.ιB.f n := kar_left_f B.p_idem σ.ιB_kar n
@[simp]
lemma ιB_p_f : σ.ιB.f n ≫ P.p.f n = σ.ιB.f n := kar_right_f P.p_idem σ.ιB_kar n
@[simp]
lemma p_πA_f : P.p.f n ≫ σ.πA.f n = σ.πA.f n := kar_left_f P.p_idem σ.πA_kar n
@[simp] lemma p_πA_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P A B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (σ : HSFormal.LTheory.BdSplit.{_lu0, _lu1} P A B) (n : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} A) n) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} P) n) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.BdSplit.πA.{_lu0, _lu1} σ) n) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.BdSplit.πA.{_lu0, _lu1} σ) n) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.BdSplit.p_πA_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma πA_p_f : σ.πA.f n ≫ A.p.f n = σ.πA.f n := kar_right_f A.p_idem σ.πA_kar n
@[simp] lemma πA_p_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P A B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (σ : HSFormal.LTheory.BdSplit.{_lu0, _lu1} P A B) (n : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} A) n) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.BdSplit.πA.{_lu0, _lu1} σ) n) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} A) n) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.BdSplit.πA.{_lu0, _lu1} σ) n) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.BdSplit.πA_p_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma p_πB_f : P.p.f n ≫ σ.πB.f n = σ.πB.f n := kar_left_f P.p_idem σ.πB_kar n
@[simp] lemma p_πB_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P A B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (σ : HSFormal.LTheory.BdSplit.{_lu0, _lu1} P A B) (n : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) n) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} P) n) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.BdSplit.πB.{_lu0, _lu1} σ) n) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.BdSplit.πB.{_lu0, _lu1} σ) n) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.BdSplit.p_πB_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma πB_p_f : σ.πB.f n ≫ B.p.f n = σ.πB.f n := kar_right_f B.p_idem σ.πB_kar n

@[simp] lemma πB_p_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {P A B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (σ : HSFormal.LTheory.BdSplit.{_lu0, _lu1} P A B) (n : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) n) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.BdSplit.πB.{_lu0, _lu1} σ) n) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} B) n) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.BdSplit.πB.{_lu0, _lu1} σ) n) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.BdSplit.πB_p_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma total_f : σ.πA.f n ≫ σ.ιA.f n + σ.πB.f n ≫ σ.ιB.f n = P.p.f n := by
  rw [← comp_f, ← comp_f, ← add_f_apply, σ.total]

end BdSplit

namespace Glue

variable {P A B : LTheory.SymPoincare J N} (σ : LTheory.BdSplit P A B) (W : LTheory.PairOn P) (Y : LTheory.PairOn B.neg)

protected abbrev bS (r : ℤ) : BinaryBicone (W.D.X r) (Y.D.X r) := BinaryBiproduct.bicone _ _

protected abbrev S : ChainComplex V ℤ := LTheory.sumComplex (HSFormal.LTheory.Glue.bS W Y)

protected def β : B.C ⟶ W.D := σ.ιB ≫ W.j

protected def a : A.C ⟶ W.D := σ.ιA ≫ W.j

protected def jY : B.C ⟶ Y.D := Y.j

lemma jY_f (r : ℤ) : (HSFormal.LTheory.Glue.jY Y).f r = Y.j.f r := rfl

protected def u : B.C ⟶ HSFormal.LTheory.Glue.S W Y := HSFormal.LTheory.Glue.β σ W ≫ LTheory.sumInl (HSFormal.LTheory.Glue.bS W Y) + HSFormal.LTheory.Glue.jY Y ≫ LTheory.sumInr (HSFormal.LTheory.Glue.bS W Y)

protected abbrev U : ChainComplex V ℤ := LTheory.cone (HSFormal.LTheory.Glue.u σ W Y)

protected def ιW : W.D ⟶ HSFormal.LTheory.Glue.U σ W Y := LTheory.sumInl (HSFormal.LTheory.Glue.bS W Y) ≫ inr (HSFormal.LTheory.Glue.u σ W Y)

protected def ιY : Y.D ⟶ HSFormal.LTheory.Glue.U σ W Y := LTheory.sumInr (HSFormal.LTheory.Glue.bS W Y) ≫ inr (HSFormal.LTheory.Glue.u σ W Y)

protected def pS : HSFormal.LTheory.Glue.S W Y ⟶ HSFormal.LTheory.Glue.S W Y :=
  LTheory.sumFst (HSFormal.LTheory.Glue.bS W Y) ≫ W.pD ≫ LTheory.sumInl (HSFormal.LTheory.Glue.bS W Y) + LTheory.sumSnd (HSFormal.LTheory.Glue.bS W Y) ≫ Y.pD ≫ LTheory.sumInr (HSFormal.LTheory.Glue.bS W Y)

lemma W_j_comp_pD : W.j ≫ W.pD = W.j := W.toPair.j_comp_pD
lemma Y_j_comp_pD : HSFormal.LTheory.Glue.jY Y ≫ Y.pD = HSFormal.LTheory.Glue.jY Y := Y.toPair.j_comp_pD
lemma p_comp_W_j : P.p ≫ W.j = W.j := W.toPair.p_comp_j
lemma p_comp_Y_j : B.p ≫ HSFormal.LTheory.Glue.jY Y = HSFormal.LTheory.Glue.jY Y := Y.toPair.p_comp_j

omit [HasBinaryBiproducts V] in
include σ in
lemma p_comp_ιB : B.p ≫ σ.ιB = σ.ιB := kar_left B.p_idem σ.ιB_kar

lemma β_pD : HSFormal.LTheory.Glue.β σ W ≫ W.pD = HSFormal.LTheory.Glue.β σ W := by rw [HSFormal.LTheory.Glue.β, assoc, W_j_comp_pD]

lemma p_β : B.p ≫ HSFormal.LTheory.Glue.β σ W = HSFormal.LTheory.Glue.β σ W := by rw [HSFormal.LTheory.Glue.β, ← assoc, p_comp_ιB]

lemma u_pS : B.p ≫ HSFormal.LTheory.Glue.u σ W Y = HSFormal.LTheory.Glue.u σ W Y ≫ HSFormal.LTheory.Glue.pS W Y := by
  simp only [HSFormal.LTheory.Glue.u, HSFormal.LTheory.Glue.pS, comp_add, add_comp, assoc, sumInl_sumFst_assoc, sumInl_sumSnd_assoc,
    sumInr_sumFst_assoc, sumInr_sumSnd_assoc, zero_comp, comp_zero, add_zero, zero_add]
  rw [reassoc_of% (p_β σ W), reassoc_of% (p_comp_Y_j Y), reassoc_of% (β_pD σ W),
    reassoc_of% (Y_j_comp_pD Y)]

protected abbrev pU : HSFormal.LTheory.Glue.U σ W Y ⟶ HSFormal.LTheory.Glue.U σ W Y := LTheory.coneMap B.p (HSFormal.LTheory.Glue.pS W Y) (u_pS σ W Y)

lemma pS_idem : HSFormal.LTheory.Glue.pS W Y ≫ HSFormal.LTheory.Glue.pS W Y = HSFormal.LTheory.Glue.pS W Y := by
  simp [HSFormal.LTheory.Glue.pS, add_comp, comp_add, reassoc_of% W.pD_idem, reassoc_of% Y.pD_idem]

lemma pU_idem : HSFormal.LTheory.Glue.pU σ W Y ≫ HSFormal.LTheory.Glue.pU σ W Y = HSFormal.LTheory.Glue.pU σ W Y := coneMap_idem _ B.p_idem (pS_idem W Y)

lemma inr_coneMap {B' D' B'' D'' : ChainComplex V ℤ} {j : B' ⟶ D'} {j' : B'' ⟶ D''}
    {m : B' ⟶ B''} {n : D' ⟶ D''} (h : m ≫ j' = j ≫ n) : inr j ≫ LTheory.coneMap m n h = n ≫ inr j' := by
  ext i; simp

lemma ιW_pU : HSFormal.LTheory.Glue.ιW σ W Y ≫ HSFormal.LTheory.Glue.pU σ W Y = W.pD ≫ HSFormal.LTheory.Glue.ιW σ W Y := by
  rw [HSFormal.LTheory.Glue.ιW, assoc, inr_coneMap, ← assoc, ← assoc]
  congr 1
  simp [HSFormal.LTheory.Glue.pS, comp_add]

lemma ιY_pU : HSFormal.LTheory.Glue.ιY σ W Y ≫ HSFormal.LTheory.Glue.pU σ W Y = Y.pD ≫ HSFormal.LTheory.Glue.ιY σ W Y := by
  rw [HSFormal.LTheory.Glue.ιY, assoc, inr_coneMap, ← assoc, ← assoc]
  congr 1
  simp [HSFormal.LTheory.Glue.pS, comp_add]

protected abbrev a' : A.C ⟶ HSFormal.LTheory.Glue.U σ W Y := HSFormal.LTheory.Glue.a σ W ≫ HSFormal.LTheory.Glue.ιW σ W Y

protected abbrev β' : B.C ⟶ HSFormal.LTheory.Glue.U σ W Y := HSFormal.LTheory.Glue.β σ W ≫ HSFormal.LTheory.Glue.ιW σ W Y

protected abbrev c' : B.C ⟶ HSFormal.LTheory.Glue.U σ W Y := HSFormal.LTheory.Glue.jY Y ≫ HSFormal.LTheory.Glue.ιY σ W Y

include σ in
omit [HasBinaryBiproducts V] in
lemma p_comp_ιA : A.p ≫ σ.ιA = σ.ιA := kar_left A.p_idem σ.ιA_kar

lemma a'_kar : A.p ≫ HSFormal.LTheory.Glue.a' σ W Y ≫ HSFormal.LTheory.Glue.pU σ W Y = HSFormal.LTheory.Glue.a' σ W Y := by
  rw [HSFormal.LTheory.Glue.a', HSFormal.LTheory.Glue.a, assoc, assoc, ιW_pU, reassoc_of% (W_j_comp_pD W), ← assoc, p_comp_ιA, assoc]

lemma β'_pU : HSFormal.LTheory.Glue.β' σ W Y ≫ HSFormal.LTheory.Glue.pU σ W Y = HSFormal.LTheory.Glue.β' σ W Y := by
  rw [HSFormal.LTheory.Glue.β', assoc, ιW_pU, reassoc_of% (β_pD σ W)]

lemma c'_pU : HSFormal.LTheory.Glue.c' σ W Y ≫ HSFormal.LTheory.Glue.pU σ W Y = HSFormal.LTheory.Glue.c' σ W Y := by
  rw [HSFormal.LTheory.Glue.c', assoc, ιY_pU, reassoc_of% (Y_j_comp_pD Y)]

lemma u_comp_inr : HSFormal.LTheory.Glue.u σ W Y ≫ inr (HSFormal.LTheory.Glue.u σ W Y) = HSFormal.LTheory.Glue.β' σ W Y + HSFormal.LTheory.Glue.c' σ W Y := by
  simp [HSFormal.LTheory.Glue.u, HSFormal.LTheory.Glue.β', HSFormal.LTheory.Glue.c', HSFormal.LTheory.Glue.ιW, HSFormal.LTheory.Glue.ιY, add_comp]
  rfl

protected def K' : Homotopy (HSFormal.LTheory.Glue.β' σ W Y) (-HSFormal.LTheory.Glue.c' σ W Y) :=
  LTheory.homotopyCongr ((inrCompHomotopy (HSFormal.LTheory.Glue.u σ W Y) down_exists_rel).add (Homotopy.refl (-HSFormal.LTheory.Glue.c' σ W Y)))
    (by rw [u_comp_inr]; abel) (by simp)

lemma K'_hom (i k : ℤ) :
    (HSFormal.LTheory.Glue.K' σ W Y).hom i k = (inrCompHomotopy (HSFormal.LTheory.Glue.u σ W Y) down_exists_rel).hom i k := by
  simp [HSFormal.LTheory.Glue.K']

lemma K'_hom_pU (i k : ℤ) :
    (HSFormal.LTheory.Glue.K' σ W Y).hom i k ≫ (HSFormal.LTheory.Glue.pU σ W Y).f k = B.p.f i ≫ (HSFormal.LTheory.Glue.K' σ W Y).hom i k := by
  by_cases h : (ComplexShape.down ℤ).Rel k i
  · rw [K'_hom, inrCompHomotopy_hom _ _ _ _ h]
    simp
  · rw [K'_hom, (inrCompHomotopy _ _).zero _ _ h]
    simp

protected def HW : Homotopy (Compression.dualHom J N (HSFormal.LTheory.Glue.ιW σ W Y) ≫ (Compression.dualHom J N W.j ≫ P.φ ≫ W.j) ≫ HSFormal.LTheory.Glue.ιW σ W Y)
    (Compression.dualHom J N (HSFormal.LTheory.Glue.ιW σ W Y) ≫ 0 ≫ HSFormal.LTheory.Glue.ιW σ W Y) :=
  (W.δφ.compRight (HSFormal.LTheory.Glue.ιW σ W Y)).compLeft (Compression.dualHom J N (HSFormal.LTheory.Glue.ιW σ W Y))

protected def HY : Homotopy (Compression.dualHom J N (HSFormal.LTheory.Glue.ιY σ W Y) ≫ (Compression.dualHom J N Y.j ≫ B.neg.φ ≫ Y.j) ≫ HSFormal.LTheory.Glue.ιY σ W Y)
    (Compression.dualHom J N (HSFormal.LTheory.Glue.ιY σ W Y) ≫ 0 ≫ HSFormal.LTheory.Glue.ιY σ W Y) :=
  (Y.δφ.compRight (HSFormal.LTheory.Glue.ιY σ W Y)).compLeft (Compression.dualHom J N (HSFormal.LTheory.Glue.ιY σ W Y))

protected def G : Homotopy (Compression.dualHom J N (HSFormal.LTheory.Glue.β' σ W Y) ≫ (-B.φ) ≫ HSFormal.LTheory.Glue.β' σ W Y)
    (Compression.dualHom J N (-HSFormal.LTheory.Glue.c' σ W Y) ≫ (-B.φ) ≫ (-HSFormal.LTheory.Glue.c' σ W Y)) :=
  LTheory.conjHomotopy (HSFormal.LTheory.Glue.K' σ W Y) (Homotopy.refl (-B.φ))

protected def Hns : Homotopy (Compression.dualHom J N (HSFormal.LTheory.Glue.a' σ W Y) ≫ A.φ ≫ HSFormal.LTheory.Glue.a' σ W Y) 0 :=
  LTheory.homotopyCongr ((HSFormal.LTheory.Glue.HW σ W Y).add ((HSFormal.LTheory.Glue.G σ W Y).trans (LTheory.homotopyCongr (HSFormal.LTheory.Glue.HY σ W Y)
    (by simp [HSFormal.LTheory.Glue.c', HSFormal.LTheory.Glue.jY]) rfl)))
    (by rw [σ.φ_eq]; simp [HSFormal.LTheory.Glue.a', HSFormal.LTheory.Glue.β', HSFormal.LTheory.Glue.a, HSFormal.LTheory.Glue.β, add_comp, comp_add]) (by simp)

lemma Hns_hom (i k : ℤ) : (HSFormal.LTheory.Glue.Hns σ W Y).hom i k =
    (HSFormal.LTheory.Glue.HW σ W Y).hom i k + ((HSFormal.LTheory.Glue.G σ W Y).hom i k + (HSFormal.LTheory.Glue.HY σ W Y).hom i k) := by
  simp [HSFormal.LTheory.Glue.Hns]

lemma Hns_kar (r r' : ℤ) :
    (Compression.dualHom J N (HSFormal.LTheory.Glue.pU σ W Y)).f r ≫ (HSFormal.LTheory.Glue.Hns σ W Y).hom r r' ≫ (HSFormal.LTheory.Glue.pU σ W Y).f r' =
      (HSFormal.LTheory.Glue.Hns σ W Y).hom r r' := by
  have hW : (Compression.dualHom J N (HSFormal.LTheory.Glue.pU σ W Y)).f r ≫ (HSFormal.LTheory.Glue.HW σ W Y).hom r r' ≫ (HSFormal.LTheory.Glue.pU σ W Y).f r' =
      (HSFormal.LTheory.Glue.HW σ W Y).hom r r' := kar_conjMap (HSFormal.LTheory.Glue.ιW σ W Y) (ιW_pU σ W Y) W.δφ W.δφ_kar r r'
  have hY : (Compression.dualHom J N (HSFormal.LTheory.Glue.pU σ W Y)).f r ≫ (HSFormal.LTheory.Glue.HY σ W Y).hom r r' ≫ (HSFormal.LTheory.Glue.pU σ W Y).f r' =
      (HSFormal.LTheory.Glue.HY σ W Y).hom r r' := kar_conjMap (HSFormal.LTheory.Glue.ιY σ W Y) (ιY_pU σ W Y) Y.δφ Y.δφ_kar r r'
  have hG : (Compression.dualHom J N (HSFormal.LTheory.Glue.pU σ W Y)).f r ≫ (HSFormal.LTheory.Glue.G σ W Y).hom r r' ≫ (HSFormal.LTheory.Glue.pU σ W Y).f r' =
      (HSFormal.LTheory.Glue.G σ W Y).hom r r' := kar_conjHomotopy (HSFormal.LTheory.Glue.K' σ W Y) (K'_hom_pU σ W Y) (β'_pU σ W Y)
    (by rw [neg_comp, c'_pU]) (-B.φ) (by simp) (by simp) r r'
  rw [Hns_hom]
  simp only [comp_add, add_comp, hW, hG, hY]

lemma HW_symm : LTheory.IsSymmHomotopy J N (HSFormal.LTheory.Glue.HW σ W Y) := W.symm.conjMap _

lemma HY_symm : LTheory.IsSymmHomotopy J N (HSFormal.LTheory.Glue.HY σ W Y) := Y.symm.conjMap _

lemma transposeHomotopy_Hns_hom (i k : ℤ) :
    (LTheory.transposeHomotopy J N (HSFormal.LTheory.Glue.Hns σ W Y)).hom i k =
      (HSFormal.LTheory.Glue.HW σ W Y).hom i k + ((LTheory.transposeHomotopy J N (HSFormal.LTheory.Glue.G σ W Y)).hom i k + (HSFormal.LTheory.Glue.HY σ W Y).hom i k) := by
  have e : (HSFormal.LTheory.Glue.Hns σ W Y).hom = (HSFormal.LTheory.Glue.HW σ W Y).hom + ((HSFormal.LTheory.Glue.G σ W Y).hom + (HSFormal.LTheory.Glue.HY σ W Y).hom) := by
    funext i k; exact Hns_hom σ W Y i k
  have hW := HW_symm σ W Y
  have hY := HY_symm σ W Y
  rw [LTheory.IsSymmHomotopy, transposeHomotopy_hom] at hW hY
  rw [transposeHomotopy_hom, e, transposeHomFamily_add, transposeHomFamily_add, hW, hY,
    ← transposeHomotopy_hom]
  rfl

variable [Linear ℚ V]

omit [Linear ℚ V] in
lemma isStrictSymm_a' : LTheory.IsStrictSymm J N (Compression.dualHom J N (HSFormal.LTheory.Glue.a' σ W Y) ≫ A.φ ≫ HSFormal.LTheory.Glue.a' σ W Y) :=
  A.symm.conj _

omit [Linear ℚ V] in
lemma isStrictSymm_zero : LTheory.IsStrictSymm J N (0 : Compression.dualComplex J N (HSFormal.LTheory.Glue.U σ W Y) ⟶ HSFormal.LTheory.Glue.U σ W Y) := by
  simp [LTheory.IsStrictSymm]

protected def δφZ : Homotopy (Compression.dualHom J N (HSFormal.LTheory.Glue.a' σ W Y) ≫ A.φ ≫ HSFormal.LTheory.Glue.a' σ W Y) 0 :=
  LTheory.symmHomotopy (isStrictSymm_a' σ W Y) (isStrictSymm_zero σ W Y) (HSFormal.LTheory.Glue.Hns σ W Y)

lemma δφZ_symm : LTheory.IsSymmHomotopy J N (HSFormal.LTheory.Glue.δφZ σ W Y) := isSymmHomotopy_symmHomotopy _ _ _

lemma δφZ_kar (r r' : ℤ) :
    (Compression.dualHom J N (HSFormal.LTheory.Glue.pU σ W Y)).f r ≫ (HSFormal.LTheory.Glue.δφZ σ W Y).hom r r' ≫ (HSFormal.LTheory.Glue.pU σ W Y).f r' =
      (HSFormal.LTheory.Glue.δφZ σ W Y).hom r r' :=
  kar_symmHomotopy_hom (pU_idem σ W Y) _ _ _ (Hns_kar σ W Y) r r'

private def relDualityδφZHomotopy : Homotopy (LTheory.relDuality (HSFormal.LTheory.Glue.δφZ σ W Y)) (LTheory.relDuality (HSFormal.LTheory.Glue.Hns σ W Y)) :=
  relDualityHomotopy _ _ (LTheory.relTopDiffHomotopy _ _
    (fun i k ↦ (-(1 / 2 : ℚ)) • LTheory.conjL (-B.φ) (HSFormal.LTheory.Glue.K' σ W Y) i k) (by
      intro i i₀ i₁ i₂ h₀ h₁ h₂
      have h := conjHomotopy_sub_transpose (-B.φ) (HSFormal.LTheory.Glue.K' σ W Y) B.symm.neg i i₀ i₁ i₂ h₀ h₁ h₂
      rw [HSFormal.LTheory.Glue.δφZ, symmHomotopy_hom, ← transposeHomotopy_hom]
      simp only [Pi.smul_apply, Pi.add_apply, transposeHomotopy_Hns_hom, Hns_hom]
      change (HSFormal.LTheory.Glue.G σ W Y).hom i i₁ - (LTheory.transposeHomotopy J N (HSFormal.LTheory.Glue.G σ W Y)).hom i i₁ = _ at h
      rw [Linear.smul_comp, Linear.comp_smul, ← smul_sub, ← h]
      module))

omit [Linear ℚ V]

private def nW : HSFormal.LTheory.Glue.U σ W Y ⟶ LTheory.cone W.j :=
  LTheory.coneMap (j := HSFormal.LTheory.Glue.u σ W Y) (j' := W.j) σ.ιB (LTheory.sumFst (HSFormal.LTheory.Glue.bS W Y)) (by simp [HSFormal.LTheory.Glue.u, HSFormal.LTheory.Glue.β])

lemma ιW_nW : HSFormal.LTheory.Glue.ιW σ W Y ≫ nW σ W Y = inr W.j := by
  rw [HSFormal.LTheory.Glue.ιW, nW, assoc, inr_coneMap, sumInl_sumFst_assoc]

lemma ιY_nW : HSFormal.LTheory.Glue.ιY σ W Y ≫ nW σ W Y = 0 := by
  rw [HSFormal.LTheory.Glue.ιY, nW, assoc, inr_coneMap, sumInr_sumFst_assoc, zero_comp]

protected def hπ : Homotopy (HSFormal.LTheory.Glue.a' σ W Y ≫ nW σ W Y) 0 :=
  LTheory.homotopyCongr ((inrCompHomotopy W.j down_exists_rel).compLeft σ.ιA)
    (by rw [HSFormal.LTheory.Glue.a', HSFormal.LTheory.Glue.a, assoc, assoc, ιW_nW]) (by simp)

protected def π : LTheory.cone (HSFormal.LTheory.Glue.a' σ W Y) ⟶ LTheory.cone W.j := desc (HSFormal.LTheory.Glue.a' σ W Y) (nW σ W Y) (HSFormal.LTheory.Glue.hπ σ W Y)

@[simp]
lemma inlX_π (i k : ℤ) (h : (ComplexShape.down ℤ).Rel k i) :
    inlX (HSFormal.LTheory.Glue.a' σ W Y) i k h ≫ (HSFormal.LTheory.Glue.π σ W Y).f k = σ.ιA.f i ≫ inlX W.j i k h := by
  rw [HSFormal.LTheory.Glue.π, inlX_desc_f _ _ _ _ _ h, HSFormal.LTheory.Glue.hπ, homotopyCongr_hom, Homotopy.compLeft_hom,
    inrCompHomotopy_hom _ _ _ _ h]

@[simp] lemma inlX_π_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {P A B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (σ : HSFormal.LTheory.BdSplit.{_lu0, _lu1} P A B) (W : HSFormal.LTheory.PairOn.{_lu0, _lu1} P) (Y : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) (i k : ℤ) (h : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) k i) {Z : V} (h_1 : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.cone.{_lu0, _lu1} (HSFormal.LTheory.PairOn.j.{_lu0, _lu1} W)) k) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.homotopyCofiber.inlX.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.a'.{_lu0, _lu1} σ W Y) i k h) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.π.{_lu0, _lu1} σ W Y) k) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.BdSplit.ιA.{_lu0, _lu1} σ) i) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.homotopyCofiber.inlX.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.j.{_lu0, _lu1} W) i k h) h_1)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Glue.inlX_π.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma inrX_π (i : ℤ) : inrX (HSFormal.LTheory.Glue.a' σ W Y) i ≫ (HSFormal.LTheory.Glue.π σ W Y).f i = (nW σ W Y).f i := by
  rw [HSFormal.LTheory.Glue.π, inrX_desc_f]

@[simp] lemma inrX_π_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {P A B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (σ : HSFormal.LTheory.BdSplit.{_lu0, _lu1} P A B) (W : HSFormal.LTheory.PairOn.{_lu0, _lu1} P) (Y : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) (i : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.cone.{_lu0, _lu1} (HSFormal.LTheory.PairOn.j.{_lu0, _lu1} W)) i) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.homotopyCofiber.inrX.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.a'.{_lu0, _lu1} σ W Y) i) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.π.{_lu0, _lu1} σ W Y) i) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.nW.{_lu0, _lu1} σ W Y) i) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Glue.inrX_π.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
private def ιY' : Y.D ⟶ LTheory.cone (HSFormal.LTheory.Glue.a' σ W Y) := HSFormal.LTheory.Glue.ιY σ W Y ≫ inr (HSFormal.LTheory.Glue.a' σ W Y)

protected def ρ : HSFormal.LTheory.Glue.U σ W Y ⟶ LTheory.cone Y.j :=
  LTheory.coneMap (j := HSFormal.LTheory.Glue.u σ W Y) (j' := Y.j) (𝟙 B.C) (LTheory.sumSnd (HSFormal.LTheory.Glue.bS W Y)) (by simp [HSFormal.LTheory.Glue.u, HSFormal.LTheory.Glue.jY])

protected abbrev pM : LTheory.cone (HSFormal.LTheory.Glue.a' σ W Y) ⟶ LTheory.cone (HSFormal.LTheory.Glue.a' σ W Y) :=
  LTheory.coneMap A.p (HSFormal.LTheory.Glue.pU σ W Y) (comm_of_kar A.p_idem (pU_idem σ W Y) (a'_kar σ W Y))

private def splitTop : LTheory.KarSplit Y.pD (HSFormal.LTheory.Glue.pM σ W Y) W.coneIdem (ιY' σ W Y) (HSFormal.LTheory.Glue.π σ W Y) where
  t n := sndX (HSFormal.LTheory.Glue.a' σ W Y) n ≫ sndX (HSFormal.LTheory.Glue.u σ W Y) n ≫ (HSFormal.LTheory.Glue.bS W Y n).snd ≫ Y.pD.f n
  s n := fstX W.j n (n - 1) (down_rel_pred n) ≫ (σ.πA.f (n - 1) ≫
      inlX (HSFormal.LTheory.Glue.a' σ W Y) (n - 1) n (down_rel_pred n) + σ.πB.f (n - 1) ≫
      inlX (HSFormal.LTheory.Glue.u σ W Y) (n - 1) n (down_rel_pred n) ≫ inrX (HSFormal.LTheory.Glue.a' σ W Y) n) +
    sndX W.j n ≫ W.pD.f n ≫ (HSFormal.LTheory.Glue.bS W Y n).inl ≫ inrX (HSFormal.LTheory.Glue.u σ W Y) n ≫ inrX (HSFormal.LTheory.Glue.a' σ W Y) n
  t_kar n := by simp [HSFormal.LTheory.Glue.pS]
  s_kar n := by simp [HSFormal.LTheory.Glue.pS]
  it n := by simp [ιY', HSFormal.LTheory.Glue.ιY]
  sq n := by
    rw [coneMap_f _ n (n - 1) (down_rel_pred n), ← σ.total_f]
    simp [nW, add_comp, comp_add]
  total n := by
    apply ext_from_X (HSFormal.LTheory.Glue.a' σ W Y) (n - 1) n (down_rel_pred n)
    · simp [ιY']
    · apply ext_from_X (HSFormal.LTheory.Glue.u σ W Y) (n - 1) n (down_rel_pred n)
      · simp [ιY', nW]
      · apply biprod.hom_ext'
        · simp [ιY', nW, HSFormal.LTheory.Glue.pS]
        · simp [ιY', HSFormal.LTheory.Glue.ιY, nW, HSFormal.LTheory.Glue.pS]

protected def splitBot : LTheory.KarSplit W.pD (HSFormal.LTheory.Glue.pU σ W Y) Y.coneIdem (HSFormal.LTheory.Glue.ιW σ W Y) (HSFormal.LTheory.Glue.ρ σ W Y) where
  t n := sndX (HSFormal.LTheory.Glue.u σ W Y) n ≫ (HSFormal.LTheory.Glue.bS W Y n).fst ≫ W.pD.f n
  s n := fstX Y.j n (n - 1) (down_rel_pred n) ≫ B.p.f (n - 1) ≫
      inlX (HSFormal.LTheory.Glue.u σ W Y) (n - 1) n (down_rel_pred n) +
    sndX Y.j n ≫ Y.pD.f n ≫ (HSFormal.LTheory.Glue.bS W Y n).inr ≫ inrX (HSFormal.LTheory.Glue.u σ W Y) n
  t_kar n := by simp [HSFormal.LTheory.Glue.pS]
  s_kar n := by simp [HSFormal.LTheory.Glue.pS]
  it n := by simp [HSFormal.LTheory.Glue.ιW]
  sq n := by
    rw [coneMap_f _ n (n - 1) (down_rel_pred n)]
    simp [HSFormal.LTheory.Glue.ρ, add_comp]
  total n := by
    apply ext_from_X (HSFormal.LTheory.Glue.u σ W Y) (n - 1) n (down_rel_pred n)
    · simp [HSFormal.LTheory.Glue.ιW, HSFormal.LTheory.Glue.ρ]
    · apply biprod.hom_ext'
      · simp [HSFormal.LTheory.Glue.ιW, HSFormal.LTheory.Glue.ρ, HSFormal.LTheory.Glue.pS]
      · simp [HSFormal.LTheory.Glue.ιW, HSFormal.LTheory.Glue.ρ, HSFormal.LTheory.Glue.pS]

@[simp]
lemma star_π_inrX (k : ℤ) :
    J.star ((HSFormal.LTheory.Glue.π σ W Y).f k) ≫ J.star (inrX (HSFormal.LTheory.Glue.a' σ W Y) k) = J.star ((nW σ W Y).f k) := by
  rw [← J.star_comp, inrX_π]

@[simp] lemma star_π_inrX_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {P A B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (σ : HSFormal.LTheory.BdSplit.{_lu0, _lu1} P A B) (W : HSFormal.LTheory.PairOn.{_lu0, _lu1} P) (Y : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) (k : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.U.{_lu0, _lu1} σ W Y) k) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.π.{_lu0, _lu1} σ W Y) k)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.inrX.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.a'.{_lu0, _lu1} σ W Y) k)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.nW.{_lu0, _lu1} σ W Y) k)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Glue.star_π_inrX.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_π_inlX (m k : ℤ) (h : (ComplexShape.down ℤ).Rel k m) :
    J.star ((HSFormal.LTheory.Glue.π σ W Y).f k) ≫ J.star (inlX (HSFormal.LTheory.Glue.a' σ W Y) m k h) =
      J.star (inlX W.j m k h) ≫ J.star (σ.ιA.f m) := by
  rw [← J.star_comp, inlX_π, J.star_comp]

@[simp] lemma star_π_inlX_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {P A B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (σ : HSFormal.LTheory.BdSplit.{_lu0, _lu1} P A B) (W : HSFormal.LTheory.PairOn.{_lu0, _lu1} P) (Y : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) (m k : ℤ) (h : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) k m) {Z : V} (h_1 : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} A) m) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.π.{_lu0, _lu1} σ W Y) k)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.inlX.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.a'.{_lu0, _lu1} σ W Y) m k h)) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.inlX.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.j.{_lu0, _lu1} W) m k h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.BdSplit.ιA.{_lu0, _lu1} σ) m)) h_1)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Glue.star_π_inlX.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_nW_ιW (k : ℤ) :
    J.star ((nW σ W Y).f k) ≫ J.star ((HSFormal.LTheory.Glue.ιW σ W Y).f k) = J.star (inrX W.j k) := by
  rw [← J.star_comp, ← comp_f, ιW_nW, inr_f]

@[simp] lemma star_nW_ιW_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {P A B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (σ : HSFormal.LTheory.BdSplit.{_lu0, _lu1} P A B) (W : HSFormal.LTheory.PairOn.{_lu0, _lu1} P) (Y : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) (k : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} W) k) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.nW.{_lu0, _lu1} σ W Y) k)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.ιW.{_lu0, _lu1} σ W Y) k)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.inrX.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.j.{_lu0, _lu1} W) k)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Glue.star_nW_ιW.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_nW_ιY (k : ℤ) : J.star ((nW σ W Y).f k) ≫ J.star ((HSFormal.LTheory.Glue.ιY σ W Y).f k) = 0 := by
  rw [← J.star_comp, ← comp_f, ιY_nW, zero_f, J.star_zero]

@[simp] lemma star_nW_ιY_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {P A B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (σ : HSFormal.LTheory.BdSplit.{_lu0, _lu1} P A B) (W : HSFormal.LTheory.PairOn.{_lu0, _lu1} P) (Y : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) (k : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} Y) k) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.nW.{_lu0, _lu1} σ W Y) k)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.ιY.{_lu0, _lu1} σ W Y) k)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} 0 h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Glue.star_nW_ιY.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_nW_inlX (m k : ℤ) (h : (ComplexShape.down ℤ).Rel k m) :
    J.star ((nW σ W Y).f k) ≫ J.star (inlX (HSFormal.LTheory.Glue.u σ W Y) m k h) =
      J.star (inlX W.j m k h) ≫ J.star (σ.ιB.f m) := by
  rw [← J.star_comp, nW, inlX_coneMap_f, J.star_comp]

@[simp] lemma star_nW_inlX_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {P A B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (σ : HSFormal.LTheory.BdSplit.{_lu0, _lu1} P A B) (W : HSFormal.LTheory.PairOn.{_lu0, _lu1} P) (Y : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) (m k : ℤ) (h : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) k m) {Z : V} (h_1 : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) m) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.nW.{_lu0, _lu1} σ W Y) k)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.inlX.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.u.{_lu0, _lu1} σ W Y) m k h)) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.inlX.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.j.{_lu0, _lu1} W) m k h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.BdSplit.ιB.{_lu0, _lu1} σ) m)) h_1)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Glue.star_nW_inlX.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma XIsoOfEq_star_inrX {B' D' : ChainComplex V ℤ} (j : B' ⟶ D') {k k' : ℤ} (h : k = k') :
    ((LTheory.cone j).XIsoOfEq h).hom ≫ J.star (inrX j k') = J.star (inrX j k) ≫ (D'.XIsoOfEq h).hom := by
  subst h; simp

lemma XIsoOfEq_star_inrX_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {B' D' : ChainComplex.{_lu0, _lu1, 0} V ℤ} (j : Quiver.Hom.{_lu0, max _lu1 _lu0} B' D') {k k' : ℤ} (h : Eq.{1} k k') {Z : V} (h_1 : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} D' k') Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Iso.hom.{_lu0, _lu1} (HomologicalComplex.XIsoOfEq.{_lu0, _lu1, 0} (HSFormal.LTheory.cone.{_lu0, _lu1} j) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.inrX.{_lu0, _lu1, 0} j k')) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.inrX.{_lu0, _lu1, 0} j k)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Iso.hom.{_lu0, _lu1} (HomologicalComplex.XIsoOfEq.{_lu0, _lu1, 0} D' h)) h_1)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Glue.XIsoOfEq_star_inrX.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma XIsoOfEq_star_inlX {B' D' : ChainComplex V ℤ} (j : B' ⟶ D') {m k k' : ℤ} (h : k = k')
    (hk : (ComplexShape.down ℤ).Rel k m) (hk' : (ComplexShape.down ℤ).Rel k' m) :
    ((LTheory.cone j).XIsoOfEq h).hom ≫ J.star (inlX j m k' hk') = J.star (inlX j m k hk) := by
  subst h; simp

lemma XIsoOfEq_star_inlX_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {B' D' : ChainComplex.{_lu0, _lu1, 0} V ℤ} (j : Quiver.Hom.{_lu0, max _lu1 _lu0} B' D') {m k k' : ℤ} (h : Eq.{1} k k') (hk : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) k m) (hk' : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) k' m) {Z : V} (h_1 : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} B' m) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Iso.hom.{_lu0, _lu1} (HomologicalComplex.XIsoOfEq.{_lu0, _lu1, 0} (HSFormal.LTheory.cone.{_lu0, _lu1} j) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.inlX.{_lu0, _lu1, 0} j m k' hk')) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.inlX.{_lu0, _lu1, 0} j m k hk)) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Glue.XIsoOfEq_star_inlX.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma square_left : Compression.dualHom J (N + 1) (HSFormal.LTheory.Glue.π σ W Y) ≫ LTheory.relDuality (HSFormal.LTheory.Glue.Hns σ W Y) =
    LTheory.relDuality W.δφ ≫ HSFormal.LTheory.Glue.ιW σ W Y := by
  ext r
  have hk : N + 1 - r = N - (r - 1) := by omega
  simp only [comp_f, dualHom_f, relDuality_f, comp_add, add_comp, assoc, Linear.comp_units_smul,
    Linear.units_smul_comp, star_π_inrX_assoc, star_π_inlX_assoc, LTheory.relTop, Hns_hom]
  have hrel : (ComplexShape.down ℤ).Rel (N - (r - 1)) (N - r) := by simp; omega
  rw [star_f_XIsoOfEq_assoc (nW σ W Y) hk, star_f_XIsoOfEq_assoc (nW σ W Y) hk,
    star_f_XIsoOfEq_assoc (nW σ W Y) hk, HSFormal.LTheory.Glue.G, conjHomotopy_refl_hom, dualHomotopy_hom, K'_hom,
    inrCompHomotopy_hom _ _ _ _ hrel]
  have hφ : P.φ.f r = J.star (σ.ιA.f (N - r)) ≫ A.φ.f r ≫ σ.ιA.f r +
      J.star (σ.ιB.f (N - r)) ≫ B.φ.f r ≫ σ.ιB.f r := by
    rw [σ.φ_eq]; simp
  rw [hφ]
  simp only [HSFormal.LTheory.Glue.HW, HSFormal.LTheory.Glue.HY, Homotopy.compLeft_hom, Homotopy.compRight_hom, dualHom_f, star_nW_ιW_assoc,
    star_nW_ιY_assoc, zero_comp, comp_zero, add_zero, XIsoOfEq_star_inrX_assoc, comp_add,
    Linear.comp_units_smul, Linear.units_smul_comp, star_nW_inlX_assoc,
    XIsoOfEq_star_inlX_assoc (h := hk) (hk := down_rel_sub N r), HSFormal.LTheory.Glue.c', comp_f, J.star_comp,
    neg_comp, J.star_neg, neg_f_apply, HSFormal.LTheory.Glue.β', HSFormal.LTheory.Glue.a', HSFormal.LTheory.Glue.a, HSFormal.LTheory.Glue.β, assoc, sub_add_cancel, comp_neg, neg_zero,
    add_comp, Int.negOnePow_succ, Units.neg_smul, smul_add]
  abel

@[simp]
lemma ιW_f_fstX (r k : ℤ) (h : (ComplexShape.down ℤ).Rel r k) :
    (HSFormal.LTheory.Glue.ιW σ W Y).f r ≫ fstX (HSFormal.LTheory.Glue.u σ W Y) r k h = 0 := by
  simp [HSFormal.LTheory.Glue.ιW]

@[simp] lemma ιW_f_fstX_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {P A B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (σ : HSFormal.LTheory.BdSplit.{_lu0, _lu1} P A B) (W : HSFormal.LTheory.PairOn.{_lu0, _lu1} P) (Y : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) (r k : ℤ) (h : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) r k) {Z : V} (h_1 : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) k) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.ιW.{_lu0, _lu1} σ W Y) r) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.homotopyCofiber.fstX.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.u.{_lu0, _lu1} σ W Y) r k h) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} 0 h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Glue.ιW_f_fstX.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma ιY_f_fstX (r k : ℤ) (h : (ComplexShape.down ℤ).Rel r k) :
    (HSFormal.LTheory.Glue.ιY σ W Y).f r ≫ fstX (HSFormal.LTheory.Glue.u σ W Y) r k h = 0 := by
  simp [HSFormal.LTheory.Glue.ιY]

@[simp] lemma ιY_f_fstX_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {P A B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (σ : HSFormal.LTheory.BdSplit.{_lu0, _lu1} P A B) (W : HSFormal.LTheory.PairOn.{_lu0, _lu1} P) (Y : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) (r k : ℤ) (h : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) r k) {Z : V} (h_1 : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} B) k) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.ιY.{_lu0, _lu1} σ W Y) r) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.homotopyCofiber.fstX.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.u.{_lu0, _lu1} σ W Y) r k h) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} 0 h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Glue.ιY_f_fstX.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma ιW_f_sndX (r : ℤ) : (HSFormal.LTheory.Glue.ιW σ W Y).f r ≫ sndX (HSFormal.LTheory.Glue.u σ W Y) r = biprod.inl := by
  simp [HSFormal.LTheory.Glue.ιW]

@[simp] lemma ιW_f_sndX_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {P A B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (σ : HSFormal.LTheory.BdSplit.{_lu0, _lu1} P A B) (W : HSFormal.LTheory.PairOn.{_lu0, _lu1} P) (Y : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) (r : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.pt.{_lu0, _lu1} (HSFormal.LTheory.Glue.bS.{_lu0, _lu1} W Y r)) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.ιW.{_lu0, _lu1} σ W Y) r) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.homotopyCofiber.sndX.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.u.{_lu0, _lu1} σ W Y) r) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} CategoryTheory.Limits.biprod.inl.{_lu0, _lu1} h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Glue.ιW_f_sndX.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma ιY_f_sndX (r : ℤ) : (HSFormal.LTheory.Glue.ιY σ W Y).f r ≫ sndX (HSFormal.LTheory.Glue.u σ W Y) r = biprod.inr := by
  simp [HSFormal.LTheory.Glue.ιY]

@[simp] lemma ιY_f_sndX_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {P A B : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (σ : HSFormal.LTheory.BdSplit.{_lu0, _lu1} P A B) (W : HSFormal.LTheory.PairOn.{_lu0, _lu1} P) (Y : HSFormal.LTheory.PairOn.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.neg.{_lu0, _lu1} B)) (r : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.pt.{_lu0, _lu1} (HSFormal.LTheory.Glue.bS.{_lu0, _lu1} W Y r)) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.ιY.{_lu0, _lu1} σ W Y) r) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.homotopyCofiber.sndX.{_lu0, _lu1, 0} (HSFormal.LTheory.Glue.u.{_lu0, _lu1} σ W Y) r) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} CategoryTheory.Limits.biprod.inr.{_lu0, _lu1} h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Glue.ιY_f_sndX.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma square_right : Compression.dualHom J (N + 1) (ιY' σ W Y) ≫ LTheory.transposeHom J (N + 1) (LTheory.relDuality Y.δφ) =
    LTheory.relDuality (HSFormal.LTheory.Glue.Hns σ W Y) ≫ HSFormal.LTheory.Glue.ρ σ W Y := by
  ext r
  have hk : N + 1 - r = N - (r - 1) := by omega
  have hrel : (ComplexShape.down ℤ).Rel r (r - 1) := down_rel_pred r
  apply ext_to_X Y.j r (r - 1) hrel
  · rw [comp_f, assoc, transposeHom_relDuality_f_fstX _ (B.neg.symm), comp_f, assoc, HSFormal.LTheory.Glue.ρ,
      coneMap_f_fstX]
    simp only [relDuality_f, add_comp, assoc, LTheory.relTop, Hns_hom, comp_add, Linear.units_smul_comp,
      HSFormal.LTheory.Glue.HW, HSFormal.LTheory.Glue.HY, HSFormal.LTheory.Glue.G, conjHomotopy_refl_hom, K'_hom, inrCompHomotopy_hom _ _ _ _ hrel,
      Homotopy.compLeft_hom, Homotopy.compRight_hom, dualHom_f, HSFormal.LTheory.Glue.a', HSFormal.LTheory.Glue.β', HSFormal.LTheory.Glue.c', comp_f, ιW_f_fstX,
      ιY_f_fstX, comp_zero, zero_add, add_zero, smul_zero, inlX_fstX, comp_id, ιY', inr_f,
      J.star_comp, neg_f_apply, J.star_neg, neg_comp, comp_neg, neg_neg, LTheory.SymPoincare.neg_φ,
      jY_f, id_f, neg_zero]
    rw [star_f_XIsoOfEq_assoc (HSFormal.LTheory.Glue.ιY σ W Y) hk]
  · rw [comp_f, assoc, transposeHom_relDuality_f_sndX _ Y.symm, comp_f, assoc, HSFormal.LTheory.Glue.ρ,
      coneMap_f_sndX]
    simp only [relDuality_f, add_comp, assoc, LTheory.relTop, Hns_hom, comp_add, Linear.units_smul_comp,
      HSFormal.LTheory.Glue.HW, HSFormal.LTheory.Glue.HY, HSFormal.LTheory.Glue.G, conjHomotopy_refl_hom, K'_hom, inrCompHomotopy_hom _ _ _ _ hrel,
      Homotopy.compLeft_hom, Homotopy.compRight_hom, dualHom_f, HSFormal.LTheory.Glue.a', HSFormal.LTheory.Glue.β', HSFormal.LTheory.Glue.c', comp_f,
      ιW_f_sndX_assoc, ιY_f_sndX_assoc, inlX_sndX_assoc, comp_zero, zero_add, add_zero, smul_zero,
      ιY', inr_f, J.star_comp, sumSnd_f, BinaryBiproduct.bicone_snd, biprod.inl_snd,
      biprod.inr_snd, comp_id, zero_comp]
    rw [star_f_XIsoOfEq_assoc (HSFormal.LTheory.Glue.ιY σ W Y) hk]

lemma nW_comm : HSFormal.LTheory.Glue.pU σ W Y ≫ nW σ W Y = nW σ W Y ≫ W.coneIdem := by
  rw [nW, coneMap_comp, coneMap_comp]
  congr 1
  · rw [p_comp_ιB, kar_right P.p_idem σ.ιB_kar]
  · ext r : 1; simp [HSFormal.LTheory.Glue.pS]

lemma π_comm : HSFormal.LTheory.Glue.pM σ W Y ≫ HSFormal.LTheory.Glue.π σ W Y = HSFormal.LTheory.Glue.π σ W Y ≫ W.coneIdem := by
  ext n
  apply ext_from_X (HSFormal.LTheory.Glue.a' σ W Y) (n - 1) n (down_rel_pred n)
  · simp
  · have h := congrArg (fun f ↦ f.f n) (nW_comm σ W Y)
    simp only [comp_f] at h
    simp [h]

lemma ιY'_comm : Y.pD ≫ ιY' σ W Y = ιY' σ W Y ≫ HSFormal.LTheory.Glue.pM σ W Y := by
  rw [ιY', assoc, inr_coneMap, ← assoc, ← assoc, ιY_pU]

lemma ρ_comm : HSFormal.LTheory.Glue.pU σ W Y ≫ HSFormal.LTheory.Glue.ρ σ W Y = HSFormal.LTheory.Glue.ρ σ W Y ≫ Y.coneIdem := by
  rw [HSFormal.LTheory.Glue.ρ, coneMap_comp, coneMap_comp]
  congr 1
  · simp
  · ext r : 1; simp [HSFormal.LTheory.Glue.pS]

lemma coneIdem_idem {Q : LTheory.SymPoincare J N} (T : LTheory.PairOn Q) : T.coneIdem ≫ T.coneIdem = T.coneIdem :=
  coneMap_idem _ Q.p_idem T.pD_idem

lemma pM_idem : HSFormal.LTheory.Glue.pM σ W Y ≫ HSFormal.LTheory.Glue.pM σ W Y = HSFormal.LTheory.Glue.pM σ W Y := coneMap_idem _ A.p_idem (pU_idem σ W Y)

variable [HasFiniteBiproducts V]

theorem poincare_Hns :
    LTheory.IsKarEquiv (Compression.dualHom J (N + 1) (HSFormal.LTheory.Glue.pM σ W Y)) (HSFormal.LTheory.Glue.pU σ W Y) (LTheory.relDuality (HSFormal.LTheory.Glue.Hns σ W Y)) := by
  have hcW := coneIdem_idem W
  have hcY := coneIdem_idem Y
  refine isKarEquiv_middle_of_comm (dualHom_idem hcW) (dualHom_idem (pM_idem σ W Y))
    (dualHom_idem Y.pD_idem) W.pD_idem (pU_idem σ W Y) hcY ?_ ?_ ?_ (ρ_comm σ W Y)
    ((splitTop σ W Y).dual J (N + 1)) (HSFormal.LTheory.Glue.splitBot σ W Y)
    (relDuality_kar W.δφ W.pD_idem _ (W_j_comp_pD W) W.toPair.bd.dualHom_p_comp_φ W.δφ_kar)
    (relDuality_kar (HSFormal.LTheory.Glue.Hns σ W Y) (pU_idem σ W Y) _ ?_ A.dualHom_p_comp_φ (Hns_kar σ W Y))
    (transposeHom_kar (relDuality_kar Y.δφ Y.pD_idem _ (Y_j_comp_pD Y)
      Y.toPair.bd.dualHom_p_comp_φ Y.δφ_kar)) (square_left σ W Y) (square_right σ W Y)
    W.poincare (Y.poincare.transposeHom hcY Y.pD_idem)
  · rw [← dualHom_comp, ← dualHom_comp, π_comm]
  · rw [← dualHom_comp, ← dualHom_comp, ιY'_comm]
  · exact (ιW_pU σ W Y).symm
  · exact kar_right (pU_idem σ W Y) (a'_kar σ W Y)

omit [HasFiniteBiproducts V] in
lemma pU_support : LTheory.SupportedIn (HSFormal.LTheory.Glue.pU σ W Y) 0 (N + 1) := by
  intro r hr
  rw [coneMap_f _ r (r - 1) (down_rel_pred r), B.support (r - 1) (by omega)]
  simp [HSFormal.LTheory.Glue.pS, W.support r hr, Y.support r hr]

variable [Linear ℚ V]

theorem poincare_δφZ :
    LTheory.IsKarEquiv (Compression.dualHom J (N + 1) (HSFormal.LTheory.Glue.pM σ W Y)) (HSFormal.LTheory.Glue.pU σ W Y) (LTheory.relDuality (HSFormal.LTheory.Glue.δφZ σ W Y)) :=
  (poincare_Hns σ W Y).of_homotopy (relDualityδφZHomotopy σ W Y).symm

end Glue

variable [HasFiniteBiproducts V] [Linear ℚ V]

private abbrev PairOn.glue {P A B : LTheory.SymPoincare J N} (σ : LTheory.BdSplit P A B) (W : LTheory.PairOn P) (Y : LTheory.PairOn B.neg) :
    LTheory.PairOn A where
  D := Glue.U σ W Y
  pD := Glue.pU σ W Y
  pD_idem := Glue.pU_idem σ W Y
  support := Glue.pU_support σ W Y
  j := Glue.a' σ W Y
  j_kar := Glue.a'_kar σ W Y
  δφ := Glue.δφZ σ W Y
  δφ_kar := Glue.δφZ_kar σ W Y
  symm := Glue.δφZ_symm σ W Y
  poincare := Glue.poincare_δφZ σ W Y

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.Wall
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression

noncomputable section

universe v u

namespace Wall

variable {V : Type u} [Category.{v} V] [Preadditive V]

protected structure KarIso {X Y : V} (e : X ⟶ X) (e' : Y ⟶ Y) where
  hom : X ⟶ Y
  inv : Y ⟶ X
  e_hom : e ≫ hom = hom
  hom_e : hom ≫ e' = hom
  e_inv : e' ≫ inv = inv
  inv_e : inv ≫ e = inv
  hom_inv : hom ≫ inv = e
  inv_hom : inv ≫ hom = e'

namespace KarIso

@[simp] lemma e_hom_simp.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] {X Y : V} {e : Quiver.Hom.{_lu0, _lu1} X X} {e' : Quiver.Hom.{_lu0, _lu1} Y Y} (self : HSFormal.LTheory.Wall.KarIso.{_lu0, _lu1} e e'), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} e (HSFormal.LTheory.Wall.KarIso.hom.{_lu0, _lu1} self)) (HSFormal.LTheory.Wall.KarIso.hom.{_lu0, _lu1} self) := @HSFormal.LTheory.Wall.KarIso.e_hom.{_lu0, _lu1}
@[simp] lemma e_hom_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] {X Y : V} {e : Quiver.Hom.{_lu0, _lu1} X X} {e' : Quiver.Hom.{_lu0, _lu1} Y Y} (self : HSFormal.LTheory.Wall.KarIso.{_lu0, _lu1} e e') {Z : V} (h : Quiver.Hom.{_lu0, _lu1} Y Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} e (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.Wall.KarIso.hom.{_lu0, _lu1} self) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.Wall.KarIso.hom.{_lu0, _lu1} self) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Wall.KarIso.e_hom.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp] lemma hom_e_simp.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] {X Y : V} {e : Quiver.Hom.{_lu0, _lu1} X X} {e' : Quiver.Hom.{_lu0, _lu1} Y Y} (self : HSFormal.LTheory.Wall.KarIso.{_lu0, _lu1} e e'), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.Wall.KarIso.hom.{_lu0, _lu1} self) e') (HSFormal.LTheory.Wall.KarIso.hom.{_lu0, _lu1} self) := @HSFormal.LTheory.Wall.KarIso.hom_e.{_lu0, _lu1}
@[simp] lemma hom_e_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] {X Y : V} {e : Quiver.Hom.{_lu0, _lu1} X X} {e' : Quiver.Hom.{_lu0, _lu1} Y Y} (self : HSFormal.LTheory.Wall.KarIso.{_lu0, _lu1} e e') {Z : V} (h : Quiver.Hom.{_lu0, _lu1} Y Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.Wall.KarIso.hom.{_lu0, _lu1} self) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} e' h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.Wall.KarIso.hom.{_lu0, _lu1} self) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Wall.KarIso.hom_e.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp] lemma e_inv_simp.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] {X Y : V} {e : Quiver.Hom.{_lu0, _lu1} X X} {e' : Quiver.Hom.{_lu0, _lu1} Y Y} (self : HSFormal.LTheory.Wall.KarIso.{_lu0, _lu1} e e'), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} e' (HSFormal.LTheory.Wall.KarIso.inv.{_lu0, _lu1} self)) (HSFormal.LTheory.Wall.KarIso.inv.{_lu0, _lu1} self) := @HSFormal.LTheory.Wall.KarIso.e_inv.{_lu0, _lu1}
@[simp] lemma e_inv_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] {X Y : V} {e : Quiver.Hom.{_lu0, _lu1} X X} {e' : Quiver.Hom.{_lu0, _lu1} Y Y} (self : HSFormal.LTheory.Wall.KarIso.{_lu0, _lu1} e e') {Z : V} (h : Quiver.Hom.{_lu0, _lu1} X Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} e' (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.Wall.KarIso.inv.{_lu0, _lu1} self) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.Wall.KarIso.inv.{_lu0, _lu1} self) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Wall.KarIso.e_inv.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp] lemma inv_e_simp.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] {X Y : V} {e : Quiver.Hom.{_lu0, _lu1} X X} {e' : Quiver.Hom.{_lu0, _lu1} Y Y} (self : HSFormal.LTheory.Wall.KarIso.{_lu0, _lu1} e e'), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.Wall.KarIso.inv.{_lu0, _lu1} self) e) (HSFormal.LTheory.Wall.KarIso.inv.{_lu0, _lu1} self) := @HSFormal.LTheory.Wall.KarIso.inv_e.{_lu0, _lu1}
@[simp] lemma inv_e_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] {X Y : V} {e : Quiver.Hom.{_lu0, _lu1} X X} {e' : Quiver.Hom.{_lu0, _lu1} Y Y} (self : HSFormal.LTheory.Wall.KarIso.{_lu0, _lu1} e e') {Z : V} (h : Quiver.Hom.{_lu0, _lu1} X Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.Wall.KarIso.inv.{_lu0, _lu1} self) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} e h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.Wall.KarIso.inv.{_lu0, _lu1} self) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Wall.KarIso.inv_e.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp] lemma hom_inv_simp.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] {X Y : V} {e : Quiver.Hom.{_lu0, _lu1} X X} {e' : Quiver.Hom.{_lu0, _lu1} Y Y} (self : HSFormal.LTheory.Wall.KarIso.{_lu0, _lu1} e e'), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.Wall.KarIso.hom.{_lu0, _lu1} self) (HSFormal.LTheory.Wall.KarIso.inv.{_lu0, _lu1} self)) e := @HSFormal.LTheory.Wall.KarIso.hom_inv.{_lu0, _lu1}
@[simp] lemma hom_inv_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] {X Y : V} {e : Quiver.Hom.{_lu0, _lu1} X X} {e' : Quiver.Hom.{_lu0, _lu1} Y Y} (self : HSFormal.LTheory.Wall.KarIso.{_lu0, _lu1} e e') {Z : V} (h : Quiver.Hom.{_lu0, _lu1} X Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.Wall.KarIso.hom.{_lu0, _lu1} self) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.Wall.KarIso.inv.{_lu0, _lu1} self) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} e h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Wall.KarIso.hom_inv.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp] lemma inv_hom_simp.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] {X Y : V} {e : Quiver.Hom.{_lu0, _lu1} X X} {e' : Quiver.Hom.{_lu0, _lu1} Y Y} (self : HSFormal.LTheory.Wall.KarIso.{_lu0, _lu1} e e'), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.Wall.KarIso.inv.{_lu0, _lu1} self) (HSFormal.LTheory.Wall.KarIso.hom.{_lu0, _lu1} self)) e' := @HSFormal.LTheory.Wall.KarIso.inv_hom.{_lu0, _lu1}
@[simp] lemma inv_hom_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] {X Y : V} {e : Quiver.Hom.{_lu0, _lu1} X X} {e' : Quiver.Hom.{_lu0, _lu1} Y Y} (self : HSFormal.LTheory.Wall.KarIso.{_lu0, _lu1} e e') {Z : V} (h : Quiver.Hom.{_lu0, _lu1} Y Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.Wall.KarIso.inv.{_lu0, _lu1} self) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.Wall.KarIso.hom.{_lu0, _lu1} self) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} e' h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Wall.KarIso.inv_hom.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e

variable {X Y Z : V} {e : X ⟶ X} {e' : Y ⟶ Y} {e'' : Z ⟶ Z}

protected def refl (he : e ≫ e = e) : HSFormal.LTheory.Wall.KarIso e e :=
  ⟨e, e, he, he, he, he, he, he⟩

@[simp] lemma refl_hom.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] {X : V} {e : Quiver.Hom.{_lu0, _lu1} X X} (he : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} e e) e), Eq.{_lu0 + 1} (HSFormal.LTheory.Wall.KarIso.hom.{_lu0, _lu1} (HSFormal.LTheory.Wall.KarIso.refl.{_lu0, _lu1} he)) e := by intros; rfl
@[simp] lemma refl_inv.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] {X : V} {e : Quiver.Hom.{_lu0, _lu1} X X} (he : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} e e) e), Eq.{_lu0 + 1} (HSFormal.LTheory.Wall.KarIso.inv.{_lu0, _lu1} (HSFormal.LTheory.Wall.KarIso.refl.{_lu0, _lu1} he)) e := by intros; rfl
lemma inv_eq_zero (α : HSFormal.LTheory.Wall.KarIso e e') (h : e = 0) : α.inv = 0 := by
  subst h; simpa using α.inv_e.symm

protected def trans (α : HSFormal.LTheory.Wall.KarIso e e') (β : HSFormal.LTheory.Wall.KarIso e' e'') : HSFormal.LTheory.Wall.KarIso e e'' where
  hom := α.hom ≫ β.hom
  inv := β.inv ≫ α.inv
  e_hom := by simp
  hom_e := by simp
  e_inv := by simp
  inv_e := by simp
  hom_inv := by rw [assoc, β.hom_inv_assoc, α.hom_e_assoc, α.hom_inv]
  inv_hom := by rw [assoc, α.inv_hom_assoc, β.e_hom, β.inv_hom]

@[simp] lemma trans_hom.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] {X Y Z : V} {e : Quiver.Hom.{_lu0, _lu1} X X} {e' : Quiver.Hom.{_lu0, _lu1} Y Y} {e'' : Quiver.Hom.{_lu0, _lu1} Z Z} (α : HSFormal.LTheory.Wall.KarIso.{_lu0, _lu1} e e') (β : HSFormal.LTheory.Wall.KarIso.{_lu0, _lu1} e' e''), Eq.{_lu0 + 1} (HSFormal.LTheory.Wall.KarIso.hom.{_lu0, _lu1} (HSFormal.LTheory.Wall.KarIso.trans.{_lu0, _lu1} α β)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.Wall.KarIso.hom.{_lu0, _lu1} α) (HSFormal.LTheory.Wall.KarIso.hom.{_lu0, _lu1} β)) := by intros; rfl
@[simp] lemma trans_inv.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] {X Y Z : V} {e : Quiver.Hom.{_lu0, _lu1} X X} {e' : Quiver.Hom.{_lu0, _lu1} Y Y} {e'' : Quiver.Hom.{_lu0, _lu1} Z Z} (α : HSFormal.LTheory.Wall.KarIso.{_lu0, _lu1} e e') (β : HSFormal.LTheory.Wall.KarIso.{_lu0, _lu1} e' e''), Eq.{_lu0 + 1} (HSFormal.LTheory.Wall.KarIso.inv.{_lu0, _lu1} (HSFormal.LTheory.Wall.KarIso.trans.{_lu0, _lu1} α β)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.Wall.KarIso.inv.{_lu0, _lu1} β) (HSFormal.LTheory.Wall.KarIso.inv.{_lu0, _lu1} α)) := by intros; rfl
protected def congr {f : X ⟶ X} {f' : Y ⟶ Y} (α : HSFormal.LTheory.Wall.KarIso e e') (h : e = f) (h' : e' = f') : HSFormal.LTheory.Wall.KarIso f f' :=
  ⟨α.hom, α.inv, h ▸ α.e_hom, h' ▸ α.hom_e, h' ▸ α.e_inv, h ▸ α.inv_e, h ▸ α.hom_inv,
    h' ▸ α.inv_hom⟩

@[simp] lemma congr_hom.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] {X Y : V} {e : Quiver.Hom.{_lu0, _lu1} X X} {e' : Quiver.Hom.{_lu0, _lu1} Y Y} {f : Quiver.Hom.{_lu0, _lu1} X X} {f' : Quiver.Hom.{_lu0, _lu1} Y Y} (α : HSFormal.LTheory.Wall.KarIso.{_lu0, _lu1} e e') (h : Eq.{_lu0 + 1} e f) (h' : Eq.{_lu0 + 1} e' f'), Eq.{_lu0 + 1} (HSFormal.LTheory.Wall.KarIso.hom.{_lu0, _lu1} (HSFormal.LTheory.Wall.KarIso.congr.{_lu0, _lu1} α h h')) (HSFormal.LTheory.Wall.KarIso.hom.{_lu0, _lu1} α) := by intros; rfl
@[simp] lemma congr_inv.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] {X Y : V} {e : Quiver.Hom.{_lu0, _lu1} X X} {e' : Quiver.Hom.{_lu0, _lu1} Y Y} {f : Quiver.Hom.{_lu0, _lu1} X X} {f' : Quiver.Hom.{_lu0, _lu1} Y Y} (α : HSFormal.LTheory.Wall.KarIso.{_lu0, _lu1} e e') (h : Eq.{_lu0 + 1} e f) (h' : Eq.{_lu0 + 1} e' f'), Eq.{_lu0 + 1} (HSFormal.LTheory.Wall.KarIso.inv.{_lu0, _lu1} (HSFormal.LTheory.Wall.KarIso.congr.{_lu0, _lu1} α h h')) (HSFormal.LTheory.Wall.KarIso.inv.{_lu0, _lu1} α) := by intros; rfl
protected def zero : HSFormal.LTheory.Wall.KarIso (0 : X ⟶ X) (0 : Y ⟶ Y) :=
  ⟨0, 0, by simp, by simp, by simp, by simp, by simp, by simp⟩

protected def sum {X' Y' : V} {f : X' ⟶ X'} {f' : Y' ⟶ Y'} (α : HSFormal.LTheory.Wall.KarIso e e') (β : HSFormal.LTheory.Wall.KarIso f f')
    (b : BinaryBicone X X') (c : BinaryBicone Y Y') :
    HSFormal.LTheory.Wall.KarIso (b.fst ≫ e ≫ b.inl + b.snd ≫ f ≫ b.inr) (c.fst ≫ e' ≫ c.inl + c.snd ≫ f' ≫ c.inr) where
  hom := b.fst ≫ α.hom ≫ c.inl + b.snd ≫ β.hom ≫ c.inr
  inv := c.fst ≫ α.inv ≫ b.inl + c.snd ≫ β.inv ≫ b.inr
  e_hom := by simp [add_comp, comp_add]
  hom_e := by simp [add_comp, comp_add]
  e_inv := by simp [add_comp, comp_add]
  inv_e := by simp [add_comp, comp_add]
  hom_inv := by simp [add_comp, comp_add]
  inv_hom := by simp [add_comp, comp_add]

@[simp] lemma sum_hom.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {X Y : V} {e : Quiver.Hom.{_lu0, _lu1} X X} {e' : Quiver.Hom.{_lu0, _lu1} Y Y} {X' Y' : V} {f : Quiver.Hom.{_lu0, _lu1} X' X'} {f' : Quiver.Hom.{_lu0, _lu1} Y' Y'} (α : HSFormal.LTheory.Wall.KarIso.{_lu0, _lu1} e e') (β : HSFormal.LTheory.Wall.KarIso.{_lu0, _lu1} f f') (b : CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} X X') (c : CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} Y Y'), Eq.{_lu0 + 1} (HSFormal.LTheory.Wall.KarIso.hom.{_lu0, _lu1} (HSFormal.LTheory.Wall.KarIso.sum.{_lu0, _lu1} α β b c)) (HAdd.hAdd.{_lu0, _lu0, _lu0} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.fst.{_lu0, _lu1} b) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.Wall.KarIso.hom.{_lu0, _lu1} α) (CategoryTheory.Limits.BinaryBicone.inl.{_lu0, _lu1} c))) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.snd.{_lu0, _lu1} b) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.Wall.KarIso.hom.{_lu0, _lu1} β) (CategoryTheory.Limits.BinaryBicone.inr.{_lu0, _lu1} c)))) := by intros; rfl
@[simp] lemma sum_inv.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {X Y : V} {e : Quiver.Hom.{_lu0, _lu1} X X} {e' : Quiver.Hom.{_lu0, _lu1} Y Y} {X' Y' : V} {f : Quiver.Hom.{_lu0, _lu1} X' X'} {f' : Quiver.Hom.{_lu0, _lu1} Y' Y'} (α : HSFormal.LTheory.Wall.KarIso.{_lu0, _lu1} e e') (β : HSFormal.LTheory.Wall.KarIso.{_lu0, _lu1} f f') (b : CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} X X') (c : CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} Y Y'), Eq.{_lu0 + 1} (HSFormal.LTheory.Wall.KarIso.inv.{_lu0, _lu1} (HSFormal.LTheory.Wall.KarIso.sum.{_lu0, _lu1} α β b c)) (HAdd.hAdd.{_lu0, _lu0, _lu0} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.fst.{_lu0, _lu1} c) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.Wall.KarIso.inv.{_lu0, _lu1} α) (CategoryTheory.Limits.BinaryBicone.inl.{_lu0, _lu1} b))) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.snd.{_lu0, _lu1} c) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.Wall.KarIso.inv.{_lu0, _lu1} β) (CategoryTheory.Limits.BinaryBicone.inr.{_lu0, _lu1} b)))) := by intros; rfl
private def sumZero {X' : V} (α : HSFormal.LTheory.Wall.KarIso e e') (b : BinaryBicone X X') :
    HSFormal.LTheory.Wall.KarIso (b.fst ≫ e ≫ b.inl + b.snd ≫ 0 ≫ b.inr) e' where
  hom := b.fst ≫ α.hom
  inv := α.inv ≫ b.inl
  e_hom := by simp
  hom_e := by simp
  e_inv := by simp
  inv_e := by simp
  hom_inv := by simp
  inv_hom := by simp

@[simp] lemma sumZero_hom.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {X Y : V} {e : Quiver.Hom.{_lu0, _lu1} X X} {e' : Quiver.Hom.{_lu0, _lu1} Y Y} {X' : V} (α : HSFormal.LTheory.Wall.KarIso.{_lu0, _lu1} e e') (b : CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} X X'), Eq.{_lu0 + 1} (HSFormal.LTheory.Wall.KarIso.hom.{_lu0, _lu1} (HSFormal.LTheory.Wall.KarIso.sumZero.{_lu0, _lu1} α b)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.fst.{_lu0, _lu1} b) (HSFormal.LTheory.Wall.KarIso.hom.{_lu0, _lu1} α)) := by intros; rfl
@[simp] lemma sumZero_inv.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {X Y : V} {e : Quiver.Hom.{_lu0, _lu1} X X} {e' : Quiver.Hom.{_lu0, _lu1} Y Y} {X' : V} (α : HSFormal.LTheory.Wall.KarIso.{_lu0, _lu1} e e') (b : CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} X X'), Eq.{_lu0 + 1} (HSFormal.LTheory.Wall.KarIso.inv.{_lu0, _lu1} (HSFormal.LTheory.Wall.KarIso.sumZero.{_lu0, _lu1} α b)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.Wall.KarIso.inv.{_lu0, _lu1} α) (CategoryTheory.Limits.BinaryBicone.inl.{_lu0, _lu1} b)) := by intros; rfl
variable [HasBinaryBiproducts V]

protected def ofStablyFree {M F F' : V} {e : M ⟶ M} {u : M ⊞ F ⟶ F'} {v : F' ⟶ M ⊞ F}
    (huv : u ≫ v = biprod.map e (𝟙 F)) (hvu : v ≫ u = 𝟙 F') :
    HSFormal.LTheory.Wall.KarIso (biprod.map e (𝟙 F)) (𝟙 F') where
  hom := u
  inv := v
  e_hom := by rw [← huv, assoc, hvu, comp_id]
  hom_e := comp_id u
  e_inv := id_comp v
  inv_e := by rw [← huv, ← assoc, hvu, id_comp]
  hom_inv := huv
  inv_hom := hvu

@[simp] lemma ofStablyFree_hom.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {M F F' : V} {e : Quiver.Hom.{_lu0, _lu1} M M} {u : Quiver.Hom.{_lu0, _lu1} (CategoryTheory.Limits.biprod.{_lu0, _lu1} M F) F'} {v : Quiver.Hom.{_lu0, _lu1} F' (CategoryTheory.Limits.biprod.{_lu0, _lu1} M F)} (huv : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} u v) (CategoryTheory.Limits.biprod.map.{_lu0, _lu1} e (CategoryTheory.CategoryStruct.id.{_lu0, _lu1} F))) (hvu : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} v u) (CategoryTheory.CategoryStruct.id.{_lu0, _lu1} F')), Eq.{_lu0 + 1} (HSFormal.LTheory.Wall.KarIso.hom.{_lu0, _lu1} (HSFormal.LTheory.Wall.KarIso.ofStablyFree.{_lu0, _lu1} huv hvu)) u := by intros; rfl
@[simp] lemma ofStablyFree_inv.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {M F F' : V} {e : Quiver.Hom.{_lu0, _lu1} M M} {u : Quiver.Hom.{_lu0, _lu1} (CategoryTheory.Limits.biprod.{_lu0, _lu1} M F) F'} {v : Quiver.Hom.{_lu0, _lu1} F' (CategoryTheory.Limits.biprod.{_lu0, _lu1} M F)} (huv : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} u v) (CategoryTheory.Limits.biprod.map.{_lu0, _lu1} e (CategoryTheory.CategoryStruct.id.{_lu0, _lu1} F))) (hvu : Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} v u) (CategoryTheory.CategoryStruct.id.{_lu0, _lu1} F')), Eq.{_lu0 + 1} (HSFormal.LTheory.Wall.KarIso.inv.{_lu0, _lu1} (HSFormal.LTheory.Wall.KarIso.ofStablyFree.{_lu0, _lu1} huv hvu)) v := by intros; rfl
private def absorb {M F F' : V} {e : M ⟶ M} (he : e ≫ e = e) {u : M ⊞ F ⟶ F'} {v : F' ⟶ M ⊞ F}
    (huv : u ≫ v = biprod.map e (𝟙 F)) (hvu : v ≫ u = 𝟙 F') (b : BinaryBicone M F) :
    HSFormal.LTheory.Wall.KarIso (b.fst ≫ e ≫ b.inl + b.snd ≫ b.inr) (𝟙 F') :=
  ((KarIso.sum (KarIso.refl he) (KarIso.refl (id_comp (𝟙 F))) b (BinaryBiproduct.bicone M F)).congr
    (by simp) (by simp [biprod.map_eq])).trans (KarIso.ofStablyFree huv hvu)

private def absorbSum {M F F' F'' : V} {e : M ⟶ M} (he : e ≫ e = e) {u : M ⊞ F ⟶ F'}
    {v : F' ⟶ M ⊞ F} (huv : u ≫ v = biprod.map e (𝟙 F)) (hvu : v ≫ u = 𝟙 F')
    (c : BinaryBicone F F'') (hc : c.fst ≫ c.inl + c.snd ≫ c.inr = 𝟙 c.pt)
    (b : BinaryBicone M c.pt) :
    HSFormal.LTheory.Wall.KarIso (b.fst ≫ e ≫ b.inl + b.snd ≫ b.inr) (𝟙 (F' ⊞ F'')) := by
  have hb : b.snd ≫ b.inr = b.snd ≫ c.fst ≫ c.inl ≫ b.inr + b.snd ≫ c.snd ≫ c.inr ≫ b.inr := by
    rw [← comp_add, ← assoc c.fst, ← assoc c.snd, ← add_comp, hc, id_comp]
  have he' {T : V} (h : M ⟶ T) : e ≫ e ≫ h = e ≫ h := by rw [← assoc, he]
  have huv' {T : V} (h : M ⊞ F ⟶ T) : u ≫ v ≫ h = biprod.map e (𝟙 F) ≫ h := by
    rw [← assoc, huv]
  have hv' {T : V} (h : M ⊞ F ⟶ T) :
      v ≫ biprod.fst ≫ e ≫ biprod.inl ≫ h + v ≫ biprod.snd ≫ biprod.inr ≫ h = v ≫ h := by
    have hv : v ≫ biprod.map e (𝟙 F) = v := (KarIso.ofStablyFree huv hvu).inv_e
    conv_rhs => rw [← hv]
    simp [biprod.map_eq, add_comp, comp_add]
  refine
    { hom := (b.fst ≫ e ≫ biprod.inl + b.snd ≫ c.fst ≫ biprod.inr) ≫ u ≫ biprod.inl +
        b.snd ≫ c.snd ≫ biprod.inr
      inv := biprod.fst ≫ v ≫ (biprod.fst ≫ e ≫ b.inl + biprod.snd ≫ c.inl ≫ b.inr) +
        biprod.snd ≫ c.inr ≫ b.inr
      e_hom := ?_
      hom_e := by simp
      e_inv := by simp
      inv_e := ?_
      hom_inv := ?_
      inv_hom := ?_ }
  · simp [add_comp, comp_add, he']
  · simp [add_comp, comp_add, he', add_assoc]
  · simp only [add_comp, comp_add, assoc, BinaryBicone.inl_fst_assoc, BinaryBicone.inl_snd_assoc,
      BinaryBicone.inr_fst_assoc, BinaryBicone.inr_snd_assoc, zero_comp, comp_zero, add_zero,
      zero_add, huv', biprod.map_eq, he', id_comp]
    rw [hb]; abel
  · apply biprod.hom_ext'
    · simp only [add_comp, comp_add, assoc, BinaryBicone.inl_fst_assoc,
        BinaryBicone.inl_snd_assoc, BinaryBicone.inr_fst_assoc, BinaryBicone.inr_snd_assoc,
        zero_comp, comp_zero, add_zero, zero_add, he', comp_id]
      rw [hv', reassoc_of% hvu]
    · simp [add_comp, comp_add]

end KarIso

private abbrev elemComplex (F : V) (s : ℤ) : ChainComplex V ℤ where
  X _ := F
  d i j := if i = s ∧ j = s - 1 then 𝟙 F else 0
  shape i j h := by
    rw [if_neg]
    rintro ⟨rfl, rfl⟩
    exact h (by simp)
  d_comp_d' i j k _ _ := by
    split_ifs with h₁ h₂
    · exfalso; omega
    all_goals simp

@[simp] lemma elemComplex_X.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (F : V) (s x : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.Wall.elemComplex.{_lu0, _lu1} F s) x) F := by intros; rfl
@[simp] lemma elemComplex_d.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (F : V) (s i j : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.d.{_lu0, _lu1, 0} (HSFormal.LTheory.Wall.elemComplex.{_lu0, _lu1} F s) i j) (ite.{_lu0 + 1} (Eq.{1} i s ∧ Eq.{1} j (HSub.hSub.{0, 0, 0} s 1)) (CategoryTheory.CategoryStruct.id.{_lu0, _lu1} F) 0) := by intros; rfl
private def elemIdem (F : V) (s : ℤ) : elemComplex F s ⟶ elemComplex F s where
  f i := if i = s ∨ i = s - 1 then 𝟙 F else 0
  comm' i j hij := by
    simp only [ComplexShape.down_Rel] at hij
    simp only [elemComplex_d]
    split_ifs <;> first | (exfalso; omega) | simp

@[simp] lemma elemIdem_f.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (F : V) (s i : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Wall.elemIdem.{_lu0, _lu1} F s) i) (ite.{_lu0 + 1} (Eq.{1} i s ∨ Eq.{1} i (HSub.hSub.{0, 0, 0} s 1)) (CategoryTheory.CategoryStruct.id.{_lu0, _lu1} F) 0) := by intros; rfl
lemma elemIdem_idem (F : V) (s : ℤ) : elemIdem F s ≫ elemIdem F s = elemIdem F s := by
  ext i
  simp only [comp_f, elemIdem_f]
  split_ifs <;> simp

lemma elemIdem_support (F : V) {s lo hi : ℤ} (h₁ : lo ≤ s - 1) (h₂ : s ≤ hi) :
    LTheory.SupportedIn (elemIdem F s) lo hi := fun r hr ↦ by
  rw [elemIdem_f, if_neg (by omega)]

private def elemHomotopy (F : V) (s : ℤ) : Homotopy (elemIdem F s) 0 where
  hom i j := if i = s - 1 ∧ j = s then 𝟙 F else 0
  zero i j hij := by
    rw [if_neg]
    rintro ⟨rfl, rfl⟩
    exact hij (by simp)
  comm i := by
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel i (i - 1) by simp),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (i + 1) i by simp)]
    simp only [elemComplex_d, elemIdem_f, zero_f, add_zero]
    split_ifs <;> first | (exfalso; omega) | simp

@[simp] lemma elemHomotopy_hom.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (F : V) (s i j : ℤ), Eq.{_lu0 + 1} (Homotopy.hom.{_lu0, _lu1, 0} (HSFormal.LTheory.Wall.elemHomotopy.{_lu0, _lu1} F s) i j) (ite.{_lu0 + 1} (Eq.{1} i (HSub.hSub.{0, 0, 0} s 1) ∧ Eq.{1} j s) (CategoryTheory.CategoryStruct.id.{_lu0, _lu1} F) 0) := by intros; rfl
private def KarFree {C : ChainComplex V ℤ} (p : C ⟶ C) (r : ℤ) : Prop :=
  ∃ F : V, Nonempty (HSFormal.LTheory.Wall.KarIso (p.f r) (𝟙 F))

lemma f_idem {C : ChainComplex V ℤ} {p : C ⟶ C} (hp : p ≫ p = p) (r : ℤ) :
    p.f r ≫ p.f r = p.f r := by
  rw [← comp_f, hp]

lemma karFree_sumElem_of_karFree [HasBinaryBiproducts V] {X F G : V} {e : X ⟶ X}
    (α : HSFormal.LTheory.Wall.KarIso e (𝟙 G)) (s r : ℤ) (b : BinaryBicone X F) :
    ∃ G' : V, Nonempty (HSFormal.LTheory.Wall.KarIso (b.fst ≫ e ≫ b.inl + b.snd ≫ (elemIdem F s).f r ≫ b.inr) (𝟙 G')) := by
  by_cases hr : r = s ∨ r = s - 1
  · refine ⟨G ⊞ F, ⟨(HSFormal.LTheory.Wall.KarIso.sum α (HSFormal.LTheory.Wall.KarIso.refl (id_comp (𝟙 F))) b
      (BinaryBiproduct.bicone G F)).congr ?_ ?_⟩⟩
    · rw [elemIdem_f, if_pos hr]
    · simp [biprod.total]
  · refine ⟨G, ⟨(HSFormal.LTheory.Wall.KarIso.sumZero α b).congr ?_ rfl⟩⟩
    rw [elemIdem_f, if_neg hr]

lemma karFree_sumElem_self [HasBinaryBiproducts V] {X F F' : V} {e : X ⟶ X} (he : e ≫ e = e)
    (h : LTheory.KarStablyFree e F F') {s m : ℤ} (hms : m = s ∨ m = s - 1) (b : BinaryBicone X F) :
    ∃ G' : V, Nonempty (HSFormal.LTheory.Wall.KarIso (b.fst ≫ e ≫ b.inl + b.snd ≫ (elemIdem F s).f m ≫ b.inr) (𝟙 G')) := by
  obtain ⟨u, v, huv, hvu⟩ := h
  refine ⟨F', ⟨(HSFormal.LTheory.Wall.KarIso.absorb he huv hvu b).congr ?_ rfl⟩⟩
  rw [elemIdem_f, if_pos hms, id_comp]

lemma exists_elem_degree {M m : ℤ} (hM : 1 ≤ M) (hm₀ : 0 ≤ m) (hmM : m ≤ M) :
    ∃ s : ℤ, 1 ≤ s ∧ s ≤ M ∧ (m = s ∨ m = s - 1) := by
  by_cases h : m = 0
  · exact ⟨1, le_rfl, hM, Or.inr (by omega)⟩
  · exact ⟨m, by omega, hmM, Or.inl rfl⟩

variable {J : Compression.StrictInvolution V} {N : ℤ}

private abbrev ofNullHomotopic (C : ChainComplex V ℤ) (p : C ⟶ C) (hp : p ≫ p = p)
    (hs : LTheory.SupportedIn p 0 N) (H : Homotopy p 0) : LTheory.SymPoincare J N where
  C := C
  p := p
  p_idem := hp
  support := hs
  φ := 0
  φ_kar := by simp
  symm := by simp [LTheory.IsStrictSymm, transposeHom_zero]
  poincare := ⟨0, by simp, ⟨LTheory.homotopyCongr H.symm (by simp) rfl⟩,
    ⟨LTheory.homotopyCongr (Compression.dualHomotopy J N H).symm (by simp [dualHom_zero]) rfl⟩⟩

private abbrev elem (F : V) {s : ℤ} (h₁ : 1 ≤ s) (h₂ : s ≤ N) : LTheory.SymPoincare J N :=
  ofNullHomotopic (elemComplex F s) (elemIdem F s) (elemIdem_idem F s)
    (elemIdem_support F (by omega) h₂) (elemHomotopy F s)

lemma sum_p_f (P Q : LTheory.SymPoincare J N) (b : ∀ r, BinaryBicone (P.C.X r) (Q.C.X r)) (r : ℤ) :
    (P.sum Q b).p.f r = (b r).fst ≫ P.p.f r ≫ (b r).inl + (b r).snd ≫ Q.p.f r ≫ (b r).inr := by
  simp

theorem isometric_sum_of_φ_eq_zero (P E : LTheory.SymPoincare J N) (hE : E.φ = 0)
    (b : ∀ r, BinaryBicone (P.C.X r) (E.C.X r)) : P.Isometric (P.sum E b) := by
  obtain ⟨ψ, -, ⟨H⟩, -⟩ := E.poincare
  have H' : Homotopy 0 E.p := LTheory.homotopyCongr H (by simp [hE]) rfl
  exact ⟨⟨P.p ≫ LTheory.sumInl b, LTheory.sumFst b ≫ P.p, by simp, by simp, .ofEq (by simp),
    LTheory.homotopyCongr ((Homotopy.refl (LTheory.sumFst b ≫ P.p ≫ LTheory.sumInl b)).add
      ((H'.compLeft (LTheory.sumSnd b)).compRight (LTheory.sumInr b))) (by simp) (by simp),
    .ofEq (by simp [hE])⟩⟩

section Transport

variable {C : ChainComplex V ℤ} (p : C ⟶ C) {X : ℤ → V} {q : ∀ r, X r ⟶ X r}
  (α : ∀ r, HSFormal.LTheory.Wall.KarIso (p.f r) (q r))

private abbrev transportComplex : ChainComplex V ℤ where
  X := X
  d i j := (α i).inv ≫ C.d i j ≫ (α j).hom
  shape i j h := by simp [C.shape i j h]
  d_comp_d' i j k _ _ := by
    simp only [assoc, HSFormal.LTheory.Wall.KarIso.hom_inv_assoc]
    rw [← p.comm_assoc, C.d_comp_d_assoc, zero_comp, comp_zero, comp_zero]

@[simp] lemma transportComplex_X.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C : ChainComplex.{_lu0, _lu1, 0} V ℤ} (p : Quiver.Hom.{_lu0, max _lu1 _lu0} C C) {X : ℤ → V} {q : (r : ℤ) → Quiver.Hom.{_lu0, _lu1} (X r) (X r)} (α : (r : ℤ) → HSFormal.LTheory.Wall.KarIso.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} p r) (q r)) (a : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.Wall.transportComplex.{_lu0, _lu1} p α) a) (X a) := by intros; rfl
@[simp] lemma transportComplex_d.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C : ChainComplex.{_lu0, _lu1, 0} V ℤ} (p : Quiver.Hom.{_lu0, max _lu1 _lu0} C C) {X : ℤ → V} {q : (r : ℤ) → Quiver.Hom.{_lu0, _lu1} (X r) (X r)} (α : (r : ℤ) → HSFormal.LTheory.Wall.KarIso.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} p r) (q r)) (i j : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.d.{_lu0, _lu1, 0} (HSFormal.LTheory.Wall.transportComplex.{_lu0, _lu1} p α) i j) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.LTheory.Wall.KarIso.inv.{_lu0, _lu1} (α i)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.d.{_lu0, _lu1, 0} C i j) (HSFormal.LTheory.Wall.KarIso.hom.{_lu0, _lu1} (α j)))) := by intros; rfl
private def transportHom : C ⟶ transportComplex p α where
  f r := (α r).hom
  comm' i j _ := by
    simp only [transportComplex_d, HSFormal.LTheory.Wall.KarIso.hom_inv_assoc]
    rw [p.comm_assoc, HSFormal.LTheory.Wall.KarIso.e_hom]

@[simp] lemma transportHom_f.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C : ChainComplex.{_lu0, _lu1, 0} V ℤ} (p : Quiver.Hom.{_lu0, max _lu1 _lu0} C C) {X : ℤ → V} {q : (r : ℤ) → Quiver.Hom.{_lu0, _lu1} (X r) (X r)} (α : (r : ℤ) → HSFormal.LTheory.Wall.KarIso.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} p r) (q r)) (r : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Wall.transportHom.{_lu0, _lu1} p α) r) (HSFormal.LTheory.Wall.KarIso.hom.{_lu0, _lu1} (α r)) := by intros; rfl
private def transportInv : transportComplex p α ⟶ C where
  f r := (α r).inv
  comm' i j _ := by
    simp only [transportComplex_d, assoc, HSFormal.LTheory.Wall.KarIso.hom_inv]
    rw [← p.comm, HSFormal.LTheory.Wall.KarIso.inv_e_assoc]

@[simp] lemma transportInv_f.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C : ChainComplex.{_lu0, _lu1, 0} V ℤ} (p : Quiver.Hom.{_lu0, max _lu1 _lu0} C C) {X : ℤ → V} {q : (r : ℤ) → Quiver.Hom.{_lu0, _lu1} (X r) (X r)} (α : (r : ℤ) → HSFormal.LTheory.Wall.KarIso.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} p r) (q r)) (r : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Wall.transportInv.{_lu0, _lu1} p α) r) (HSFormal.LTheory.Wall.KarIso.inv.{_lu0, _lu1} (α r)) := by intros; rfl
@[simp]
lemma transportHom_transportInv : transportHom p α ≫ transportInv p α = p := by
  ext r; simp

@[simp] lemma transportHom_transportInv_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C : ChainComplex.{_lu0, _lu1, 0} V ℤ} (p : Quiver.Hom.{_lu0, max _lu1 _lu0} C C) {X : ℤ → V} {q : (r : ℤ) → Quiver.Hom.{_lu0, _lu1} (X r) (X r)} (α : (r : ℤ) → HSFormal.LTheory.Wall.KarIso.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} p r) (q r)) {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} C Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.Wall.transportHom.{_lu0, _lu1} p α) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.Wall.transportInv.{_lu0, _lu1} p α) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} p h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Wall.transportHom_transportInv.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma p_transportHom : p ≫ transportHom p α = transportHom p α := by
  ext r; simp

@[simp]
lemma transportInv_p : transportInv p α ≫ p = transportInv p α := by
  ext r; simp

@[simp] lemma transportInv_p_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C : ChainComplex.{_lu0, _lu1, 0} V ℤ} (p : Quiver.Hom.{_lu0, max _lu1 _lu0} C C) {X : ℤ → V} {q : (r : ℤ) → Quiver.Hom.{_lu0, _lu1} (X r) (X r)} (α : (r : ℤ) → HSFormal.LTheory.Wall.KarIso.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} p r) (q r)) {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} C Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.Wall.transportInv.{_lu0, _lu1} p α) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} p h)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.Wall.transportInv.{_lu0, _lu1} p α) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Wall.transportInv_p.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
private abbrev transportIdem : transportComplex p α ⟶ transportComplex p α :=
  transportInv p α ≫ transportHom p α

lemma transportIdem_f (r : ℤ) : (transportIdem p α).f r = q r := by
  simp

lemma transportIdem_idem : transportIdem p α ≫ transportIdem p α = transportIdem p α := by
  simp

lemma transportIdem_support {lo hi : ℤ} (hs : LTheory.SupportedIn p lo hi) :
    LTheory.SupportedIn (transportIdem p α) lo hi := fun r hr ↦ by
  simp [(α r).inv_eq_zero (hs r hr)]

@[simp]
lemma dualHom_transportInv_dualHom_transportHom :
    Compression.dualHom J N (transportInv p α) ≫ Compression.dualHom J N (transportHom p α) = Compression.dualHom J N p := by
  rw [← dualHom_comp, transportHom_transportInv]

@[simp] lemma dualHom_transportInv_dualHom_transportHom_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {C : ChainComplex.{_lu0, _lu1, 0} V ℤ} (p : Quiver.Hom.{_lu0, max _lu1 _lu0} C C) {X : ℤ → V} {q : (r : ℤ) → Quiver.Hom.{_lu0, _lu1} (X r) (X r)} (α : (r : ℤ) → HSFormal.LTheory.Wall.KarIso.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} p r) (q r)) {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualComplex.{_lu1, _lu0} J N C) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J N (HSFormal.LTheory.Wall.transportInv.{_lu0, _lu1} p α)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J N (HSFormal.LTheory.Wall.transportHom.{_lu0, _lu1} p α)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J N p) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Wall.dualHom_transportInv_dualHom_transportHom.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma dualHom_p_dualHom_transportInv :
    Compression.dualHom J N p ≫ Compression.dualHom J N (transportInv p α) = Compression.dualHom J N (transportInv p α) := by
  rw [← dualHom_comp, transportInv_p]

variable (P : LTheory.SymPoincare J N) (β : ∀ r, HSFormal.LTheory.Wall.KarIso (P.p.f r) (q r))

private abbrev strictTransport : LTheory.SymPoincare J N where
  C := transportComplex P.p β
  p := transportIdem P.p β
  p_idem := transportIdem_idem P.p β
  support := transportIdem_support P.p β P.support
  φ := Compression.dualHom J N (transportHom P.p β) ≫ P.φ ≫ transportHom P.p β
  φ_kar := by simp
  symm := P.symm.conj _
  poincare := by
    obtain ⟨ψ, hψ, ⟨H₁⟩, ⟨H₂⟩⟩ := P.poincare
    have hψ' : P.p ≫ ψ = ψ := by rw [← hψ]; simp
    refine ⟨transportInv P.p β ≫ ψ ≫ Compression.dualHom J N (transportInv P.p β), ?_,
      ⟨LTheory.homotopyCongr ((H₁.compLeft (transportInv P.p β)).compRight (transportHom P.p β))
        (by simp) (by simp)⟩,
      ⟨LTheory.homotopyCongr ((H₂.compLeft (Compression.dualHom J N (transportHom P.p β))).compRight
        (Compression.dualHom J N (transportInv P.p β))) (by simp [reassoc_of% hψ']) (by simp)⟩⟩
    simp only [dualHom_comp, assoc, transportHom_transportInv_assoc, transportInv_p_assoc,
      dualHom_transportInv_dualHom_transportHom_assoc, dualHom_p_dualHom_transportInv]

@[simp] lemma strictTransport_C.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {X : ℤ → V} {q : (r : ℤ) → Quiver.Hom.{_lu0, _lu1} (X r) (X r)} (P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N) (β : (r : ℤ) → HSFormal.LTheory.Wall.KarIso.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} P) r) (q r)), Eq.{(max _lu1 _lu0) + 1} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} (HSFormal.LTheory.Wall.strictTransport.{_lu0, _lu1} P β)) (HSFormal.LTheory.Wall.transportComplex.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} P) β) := by intros; rfl
@[simp] lemma strictTransport_p.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {X : ℤ → V} {q : (r : ℤ) → Quiver.Hom.{_lu0, _lu1} (X r) (X r)} (P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N) (β : (r : ℤ) → HSFormal.LTheory.Wall.KarIso.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} P) r) (q r)), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} (HSFormal.LTheory.Wall.strictTransport.{_lu0, _lu1} P β)) (HSFormal.LTheory.Wall.transportIdem.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} P) β) := by intros; rfl
@[simp] lemma strictTransport_φ.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} {X : ℤ → V} {q : (r : ℤ) → Quiver.Hom.{_lu0, _lu1} (X r) (X r)} (P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N) (β : (r : ℤ) → HSFormal.LTheory.Wall.KarIso.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} P) r) (q r)), Eq.{_lu0 + 1} (HSFormal.LTheory.SymPoincare.φ.{_lu0, _lu1} (HSFormal.LTheory.Wall.strictTransport.{_lu0, _lu1} P β)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.Compression.dualHom.{_lu1, _lu0} J N (HSFormal.LTheory.Wall.transportHom.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} P) β)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.φ.{_lu0, _lu1} P) (HSFormal.LTheory.Wall.transportHom.{_lu0, _lu1} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} P) β))) := by intros; rfl
lemma strictTransport_p_f (r : ℤ) : (strictTransport P β).p.f r = q r :=
  transportIdem_f P.p β r

private def strictTransportIsometry : P.HomotopyIsometry (strictTransport P β) :=
  .ofEq (transportHom P.p β) (transportInv P.p β) (by simp) (by simp) (by simp) rfl rfl

end Transport

section Main

variable [HasBinaryBiproducts V]

private def StablyFreeObjects (V : Type u) [Category.{v} V] [Preadditive V] [HasBinaryBiproducts V] :
    Prop :=
  ∀ (M : V) (e : M ⟶ M), e ≫ e = e → ∃ F F' : V, LTheory.KarStablyFree e F F'

theorem exists_step (hK : StablyFreeObjects V) (hN : 1 ≤ N) (Q : LTheory.SymPoincare J N) {m : ℤ}
    (hm₀ : 0 ≤ m) (hmN : m ≤ N) :
    ∃ Q' : LTheory.SymPoincare J N, Q.Isometric Q' ∧ KarFree Q'.p m ∧
      ∀ r, KarFree Q.p r → KarFree Q'.p r := by
  obtain ⟨F, F', hF⟩ := hK (Q.C.X m) (Q.p.f m) (f_idem Q.p_idem m)
  obtain ⟨s, hs₁, hsN, hms⟩ := exists_elem_degree hN hm₀ hmN
  let E : LTheory.SymPoincare J N := elem F hs₁ hsN
  let b : ∀ r, BinaryBicone (Q.C.X r) (E.C.X r) := fun r ↦ BinaryBiproduct.bicone _ _
  refine ⟨Q.sum E b, isometric_sum_of_φ_eq_zero Q E rfl b, ?_, ?_⟩
  · simp only [KarFree, sum_p_f]
    exact karFree_sumElem_self (f_idem Q.p_idem m) hF hms (b m)
  · rintro r ⟨G, ⟨α⟩⟩
    simp only [KarFree, sum_p_f]
    exact karFree_sumElem_of_karFree α s r (b r)

theorem exists_isometric_karFree (hK : StablyFreeObjects V) (hN : 1 ≤ N) (P : LTheory.SymPoincare J N) :
    ∃ Q : LTheory.SymPoincare J N, P.Isometric Q ∧ ∀ r, 0 ≤ r → r ≤ N → KarFree Q.p r := by
  have key : ∀ m : ℕ, (m : ℤ) ≤ N + 1 → ∃ Q : LTheory.SymPoincare J N, P.Isometric Q ∧
      ∀ r : ℤ, 0 ≤ r → r < m → KarFree Q.p r := by
    intro m
    induction m with
    | zero => exact fun _ ↦ ⟨P, ⟨.refl P⟩, fun r h₀ h₁ ↦ by omega⟩
    | succ m ih =>
      intro hm
      obtain ⟨Q, hPQ, hQ⟩ := ih (by omega)
      obtain ⟨Q', hQQ', hm', hfree⟩ := exists_step hK hN Q (m := m) (by omega) (by omega)
      refine ⟨Q', LTheory.SymPoincare.isometric_equivalence.trans hPQ hQQ', fun r h₀ h₁ ↦ ?_⟩
      rcases lt_or_eq_of_le (show r ≤ m by omega) with h | rfl
      · exact hfree r (hQ r h₀ h)
      · exact hm'
  obtain ⟨Q, hPQ, hQ⟩ := key (N + 1).toNat (by omega)
  exact ⟨Q, hPQ, fun r h₀ h₁ ↦ hQ r h₀ (by omega)⟩

omit [HasBinaryBiproducts V] in

lemma exists_karIso_targets {C : ChainComplex V ℤ} (p : C ⟶ C) {lo hi : ℤ}
    (hs : LTheory.SupportedIn p lo hi) (hP : ∀ r, lo ≤ r → r ≤ hi → KarFree p r) (r : ℤ) :
    ∃ (X : V) (q : X ⟶ X), Nonempty (HSFormal.LTheory.Wall.KarIso (p.f r) q) ∧ (lo ≤ r → r ≤ hi → q = 𝟙 X) := by
  by_cases hr : lo ≤ r ∧ r ≤ hi
  · obtain ⟨F, hF⟩ := hP r hr.1 hr.2
    exact ⟨F, 𝟙 F, hF, fun _ _ ↦ rfl⟩
  · exact ⟨C.X r, 0, ⟨(HSFormal.LTheory.Wall.KarIso.zero (X := C.X r) (Y := C.X r)).congr
      (hs r (by omega)).symm rfl⟩, fun h₀ h₁ ↦ absurd ⟨h₀, h₁⟩ hr⟩

omit [HasBinaryBiproducts V] in

theorem exists_isometric_free_of_karFree (P : LTheory.SymPoincare J N)
    (hP : ∀ r, 0 ≤ r → r ≤ N → KarFree P.p r) :
    ∃ Q : LTheory.SymPoincare J N, P.Isometric Q ∧ ∀ r, 0 ≤ r → r ≤ N → Q.p.f r = 𝟙 _ := by
  choose X q hα hq using exists_karIso_targets P.p P.support hP
  exact ⟨strictTransport P (fun r ↦ (hα r).some), ⟨strictTransportIsometry P _⟩,
    fun r h₀ h₁ ↦ by rw [strictTransport_p_f]; exact hq r h₀ h₁⟩

theorem exists_isometric_free (hK : StablyFreeObjects V) (hN : 1 ≤ N) (P : LTheory.SymPoincare J N) :
    ∃ Q : LTheory.SymPoincare J N, P.Isometric Q ∧ ∀ r, 0 ≤ r → r ≤ N → Q.p.f r = 𝟙 _ := by
  obtain ⟨Q, hPQ, hQ⟩ := exists_isometric_karFree hK hN P
  obtain ⟨Q', hQQ', hQ'⟩ := exists_isometric_free_of_karFree Q hQ
  exact ⟨Q', LTheory.SymPoincare.isometric_equivalence.trans hPQ hQQ', hQ'⟩

end Main

section DimZero

variable [HasBinaryBiproducts V]

private abbrev constComplex (F : V) : ChainComplex V ℤ where
  X _ := F
  d _ _ := 0

@[simp] lemma constComplex_X.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (F : V) (x : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.Wall.constComplex.{_lu0, _lu1} F) x) F := by intros; rfl
@[simp] lemma constComplex_d.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (F : V) (x x_1 : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.d.{_lu0, _lu1, 0} (HSFormal.LTheory.Wall.constComplex.{_lu0, _lu1} F) x x_1) 0 := by intros; rfl
private def singleIdem (F : V) (s : ℤ) : constComplex F ⟶ constComplex F where
  f i := if i = s then 𝟙 F else 0

@[simp] lemma singleIdem_f.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (F : V) (s i : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.Wall.singleIdem.{_lu0, _lu1} F s) i) (ite.{_lu0 + 1} (Eq.{1} i s) (CategoryTheory.CategoryStruct.id.{_lu0, _lu1} F) 0) := by intros; rfl
variable (J) in

private abbrev shiftedZero (F : V) : LTheory.SymComplex J (0 + 1) where
  C := constComplex F
  p := singleIdem F 1
  p_idem := by
    ext i
    simp only [comp_f, singleIdem_f]
    split_ifs <;> simp
  φ := 0
  φ_kar := by simp
  symm := by simp [LTheory.IsStrictSymm, transposeHom_zero]

@[simp] lemma shiftedZero_C.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V) (F : V), Eq.{(max _lu1 _lu0) + 1} (HSFormal.LTheory.SymComplex.C.{_lu0, _lu1} (HSFormal.LTheory.Wall.shiftedZero.{_lu0, _lu1} J F)) (HSFormal.LTheory.Wall.constComplex.{_lu0, _lu1} F) := by intros; rfl
@[simp] lemma shiftedZero_p.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V) (F : V), Eq.{_lu0 + 1} (HSFormal.LTheory.SymComplex.p.{_lu0, _lu1} (HSFormal.LTheory.Wall.shiftedZero.{_lu0, _lu1} J F)) (HSFormal.LTheory.Wall.singleIdem.{_lu0, _lu1} F 1) := by intros; rfl
@[simp] lemma shiftedZero_φ.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V) (F : V), Eq.{_lu0 + 1} (HSFormal.LTheory.SymComplex.φ.{_lu0, _lu1} (HSFormal.LTheory.Wall.shiftedZero.{_lu0, _lu1} J F)) 0 := by intros; rfl
omit [HasBinaryBiproducts V] in
lemma shiftedZero_support (F : V) : LTheory.SupportedIn (shiftedZero J F).p 1 (0 + 1) := fun r hr ↦ by
  simp only [shiftedZero_p, singleIdem_f]
  rw [if_neg (by omega)]

variable (J) in

private abbrev hypBoundary (F : V) : LTheory.SymPoincare J 0 :=
  (shiftedZero J F).boundary (shiftedZero_support F)

lemma hypBoundary_p_f_zero (F : V) : (hypBoundary J F).p.f 0 = 𝟙 _ := by
  simp only [LTheory.SymComplex.boundary_p, desuspMap_f]
  erw [coneMap_f _ (0 + 1) 0 (by simp), dualHom_f, singleIdem_f,
    if_pos (by norm_num)]
  erw [J.star_id, id_comp, id_comp]
  exact (LTheory.cone.id_X _ (0 + 1) 0 _).symm

variable (J) in

private def hypBicone (F : V) : BinaryBicone F F where
  pt := (hypBoundary J F).C.X 0
  fst := homotopyCofiber.fstX (shiftedZero J F).φ (0 + 1) 0 (by simp)
  snd := homotopyCofiber.sndX (shiftedZero J F).φ (0 + 1)
  inl := homotopyCofiber.inlX (shiftedZero J F).φ 0 (0 + 1) (by simp)
  inr := homotopyCofiber.inrX (shiftedZero J F).φ (0 + 1)
  inl_fst := homotopyCofiber.inlX_fstX _ _ _ _
  inl_snd := homotopyCofiber.inlX_sndX _ _ _ _
  inr_fst := homotopyCofiber.inrX_fstX _ _ _ _
  inr_snd := homotopyCofiber.inrX_sndX _ _

@[simp] lemma hypBicone_fst.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V) [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (F : V), Eq.{_lu0 + 1} (CategoryTheory.Limits.BinaryBicone.fst.{_lu0, _lu1} (HSFormal.LTheory.Wall.hypBicone.{_lu0, _lu1} J F)) (HomologicalComplex.homotopyCofiber.fstX.{_lu0, _lu1, 0} (HSFormal.LTheory.SymComplex.φ.{_lu0, _lu1} (HSFormal.LTheory.Wall.shiftedZero.{_lu0, _lu1} J F)) (HAdd.hAdd.{0, 0, 0} 0 1) 0 HSFormal.LTheory.Wall.hypBicone._proof_2) := by intros; rfl
@[simp] lemma hypBicone_inl.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V) [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (F : V), Eq.{_lu0 + 1} (CategoryTheory.Limits.BinaryBicone.inl.{_lu0, _lu1} (HSFormal.LTheory.Wall.hypBicone.{_lu0, _lu1} J F)) (HomologicalComplex.homotopyCofiber.inlX.{_lu0, _lu1, 0} (HSFormal.LTheory.SymComplex.φ.{_lu0, _lu1} (HSFormal.LTheory.Wall.shiftedZero.{_lu0, _lu1} J F)) 0 (HAdd.hAdd.{0, 0, 0} 0 1) HSFormal.LTheory.Wall.hypBicone._proof_2) := by intros; rfl
@[simp] lemma hypBicone_inr.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V) [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (F : V), Eq.{_lu0 + 1} (CategoryTheory.Limits.BinaryBicone.inr.{_lu0, _lu1} (HSFormal.LTheory.Wall.hypBicone.{_lu0, _lu1} J F)) (HomologicalComplex.homotopyCofiber.inrX.{_lu0, _lu1, 0} (HSFormal.LTheory.SymComplex.φ.{_lu0, _lu1} (HSFormal.LTheory.Wall.shiftedZero.{_lu0, _lu1} J F)) (HAdd.hAdd.{0, 0, 0} 0 1)) := by intros; rfl
@[simp] lemma hypBicone_pt.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V) [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (F : V), Eq.{_lu1 + 1} (CategoryTheory.Limits.BinaryBicone.pt.{_lu0, _lu1} (HSFormal.LTheory.Wall.hypBicone.{_lu0, _lu1} J F)) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} (HSFormal.LTheory.Wall.hypBoundary.{_lu0, _lu1} J F)) 0) := by intros; rfl
@[simp] lemma hypBicone_snd.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] (J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V) [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] (F : V), Eq.{_lu0 + 1} (CategoryTheory.Limits.BinaryBicone.snd.{_lu0, _lu1} (HSFormal.LTheory.Wall.hypBicone.{_lu0, _lu1} J F)) (HomologicalComplex.homotopyCofiber.sndX.{_lu0, _lu1, 0} (HSFormal.LTheory.SymComplex.φ.{_lu0, _lu1} (HSFormal.LTheory.Wall.shiftedZero.{_lu0, _lu1} J F)) (HAdd.hAdd.{0, 0, 0} 0 1)) := by intros; rfl
lemma hypBicone_total (F : V) :
    (hypBicone J F).fst ≫ (hypBicone J F).inl + (hypBicone J F).snd ≫ (hypBicone J F).inr =
      𝟙 _ :=
  (LTheory.cone.id_X _ (0 + 1) 0 _).symm

theorem exists_karFree_sum_hypBoundary (hK : StablyFreeObjects V) (P : LTheory.SymPoincare J 0) :
    ∃ (F : V) (b : ∀ r, BinaryBicone (P.C.X r) ((hypBoundary J F).C.X r)),
      KarFree (P.sum (hypBoundary J F) b).p 0 := by
  obtain ⟨F, F', u, v, huv, hvu⟩ := hK (P.C.X 0) (P.p.f 0) (f_idem P.p_idem 0)
  let b : ∀ r, BinaryBicone (P.C.X r) ((hypBoundary J F).C.X r) :=
    fun r ↦ BinaryBiproduct.bicone _ _
  refine ⟨F, b, F' ⊞ F, ⟨(HSFormal.LTheory.Wall.KarIso.absorbSum (f_idem P.p_idem 0) huv hvu (hypBicone J F)
    (hypBicone_total F) (b 0)).congr ?_ rfl⟩⟩
  rw [sum_p_f, hypBoundary_p_f_zero]
  erw [id_comp] <;> rfl

end DimZero

theorem exists_cls_free_dim_zero {A : LTheory.InvCat} (hK : StablyFreeObjects A)
    (P : LTheory.SymPoincare A.inv 0) :
    ∃ Q : LTheory.SymPoincare A.inv 0, Q.p.f 0 = 𝟙 _ ∧ LTheory.Lconc.cls Q = LTheory.Lconc.cls P := by
  obtain ⟨F, b, hb⟩ := exists_karFree_sum_hypBoundary hK P
  obtain ⟨Q, hQ, hQf⟩ := exists_isometric_free_of_karFree (P.sum _ b) fun r h₀ h₁ ↦ by
    obtain rfl : r = 0 := by omega
    exact hb
  refine ⟨Q, hQf 0 le_rfl le_rfl, ?_⟩
  rw [← LTheory.Lconc.cls_eq_of_isometric hQ, LTheory.Lconc.cls_sum,
    LTheory.Lconc.cls_eq_zero (LTheory.SymComplex.nullCobordant_boundary _ _), add_zero]

theorem exists_cls_free {A : LTheory.InvCat} (hK : StablyFreeObjects A) {N : ℤ}
    (P : LTheory.SymPoincare A.inv N) :
    ∃ Q : LTheory.SymPoincare A.inv N, (∀ r, 0 ≤ r → r ≤ N → Q.p.f r = 𝟙 _) ∧
      LTheory.Lconc.cls Q = LTheory.Lconc.cls P := by
  rcases lt_trichotomy N 0 with hN | rfl | hN
  · exact ⟨P, fun r h₀ h₁ ↦ absurd (h₀.trans h₁) (by omega), rfl⟩
  · obtain ⟨Q, hQ, hcls⟩ := exists_cls_free_dim_zero hK P
    exact ⟨Q, fun r h₀ h₁ ↦ by obtain rfl : r = 0 := by omega
                               exact hQ, hcls⟩
  · obtain ⟨Q, hPQ, hQ⟩ := exists_isometric_free hK (by omega) P
    exact ⟨Q, hQ, (LTheory.Lconc.cls_eq_of_isometric hPQ).symm⟩

section Pairs

private abbrev sumElemIdem {D : ChainComplex V ℤ} (pD : D ⟶ D) (F : V) (s : ℤ)
    (b : ∀ r, BinaryBicone (D.X r) ((elemComplex F s).X r)) : LTheory.sumComplex b ⟶ LTheory.sumComplex b :=
  LTheory.sumFst b ≫ pD ≫ LTheory.sumInl b + LTheory.sumSnd b ≫ elemIdem F s ≫ LTheory.sumInr b

section SumElem

variable {D : ChainComplex V ℤ} {pD : D ⟶ D} (hpD : pD ≫ pD = pD) (F : V) (s : ℤ)
  (b : ∀ r, BinaryBicone (D.X r) ((elemComplex F s).X r))
include hpD

lemma sumElemIdem_idem :
    sumElemIdem pD F s b ≫ sumElemIdem pD F s b = sumElemIdem pD F s b := by
  simp [add_comp, comp_add, reassoc_of% hpD, reassoc_of% (elemIdem_idem F s)]

omit hpD in
lemma sumElemIdem_f (r : ℤ) : (sumElemIdem pD F s b).f r =
    (b r).fst ≫ pD.f r ≫ (b r).inl + (b r).snd ≫ (elemIdem F s).f r ≫ (b r).inr := by
  simp

omit hpD in
lemma sumElemIdem_support {M : ℤ} (hs : LTheory.SupportedIn pD 0 M) (h₁ : 1 ≤ s) (h₂ : s ≤ M) :
    LTheory.SupportedIn (sumElemIdem pD F s b) 0 M := fun r hr ↦ by
  rw [sumElemIdem_f, hs r hr, elemIdem_support F (by omega) h₂ r hr]
  simp

private def karHtpyEquivSumElem : LTheory.KarHtpyEquiv pD (sumElemIdem pD F s b) where
  f := pD ≫ LTheory.sumInl b
  g := LTheory.sumFst b ≫ pD
  pf := by rw [reassoc_of% hpD]
  fp := by simp [comp_add, reassoc_of% hpD]
  pg := by simp [add_comp, hpD]
  gp := by rw [assoc, hpD]
  fg := .ofEq (by simp [hpD])
  gf := LTheory.homotopyCongr ((Homotopy.refl (LTheory.sumFst b ≫ pD ≫ LTheory.sumInl b)).add
      (((elemHomotopy F s).symm.compLeft (LTheory.sumSnd b)).compRight (LTheory.sumInr b)))
    (by simp [reassoc_of% hpD]) (by simp)

end SumElem

section KarTransport

variable {C : ChainComplex V ℤ} (p : C ⟶ C) {X : ℤ → V} {q : ∀ r, X r ⟶ X r}
  (α : ∀ r, HSFormal.LTheory.Wall.KarIso (p.f r) (q r))

private def transportKarHtpyEquiv : LTheory.KarHtpyEquiv p (transportIdem p α) where
  f := transportHom p α
  g := transportInv p α
  pf := p_transportHom p α
  fp := by simp
  pg := by simp
  gp := transportInv_p p α
  fg := .ofEq (transportHom_transportInv p α)
  gf := Homotopy.refl _

@[simp] lemma transportKarHtpyEquiv_f.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C : ChainComplex.{_lu0, _lu1, 0} V ℤ} (p : Quiver.Hom.{_lu0, max _lu1 _lu0} C C) {X : ℤ → V} {q : (r : ℤ) → Quiver.Hom.{_lu0, _lu1} (X r) (X r)} (α : (r : ℤ) → HSFormal.LTheory.Wall.KarIso.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} p r) (q r)), Eq.{_lu0 + 1} (HSFormal.LTheory.KarHtpyEquiv.f.{_lu0, _lu1} (HSFormal.LTheory.Wall.transportKarHtpyEquiv.{_lu0, _lu1} p α)) (HSFormal.LTheory.Wall.transportHom.{_lu0, _lu1} p α) := by intros; rfl
@[simp] lemma transportKarHtpyEquiv_fg.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C : ChainComplex.{_lu0, _lu1, 0} V ℤ} (p : Quiver.Hom.{_lu0, max _lu1 _lu0} C C) {X : ℤ → V} {q : (r : ℤ) → Quiver.Hom.{_lu0, _lu1} (X r) (X r)} (α : (r : ℤ) → HSFormal.LTheory.Wall.KarIso.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} p r) (q r)), Eq.{_lu0 + 1} (HSFormal.LTheory.KarHtpyEquiv.fg.{_lu0, _lu1} (HSFormal.LTheory.Wall.transportKarHtpyEquiv.{_lu0, _lu1} p α)) (Homotopy.ofEq.{_lu0, _lu1, 0} (HSFormal.LTheory.Wall.transportHom_transportInv.{_lu0, _lu1} p α)) := by intros; rfl
@[simp] lemma transportKarHtpyEquiv_g.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C : ChainComplex.{_lu0, _lu1, 0} V ℤ} (p : Quiver.Hom.{_lu0, max _lu1 _lu0} C C) {X : ℤ → V} {q : (r : ℤ) → Quiver.Hom.{_lu0, _lu1} (X r) (X r)} (α : (r : ℤ) → HSFormal.LTheory.Wall.KarIso.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} p r) (q r)), Eq.{_lu0 + 1} (HSFormal.LTheory.KarHtpyEquiv.g.{_lu0, _lu1} (HSFormal.LTheory.Wall.transportKarHtpyEquiv.{_lu0, _lu1} p α)) (HSFormal.LTheory.Wall.transportInv.{_lu0, _lu1} p α) := by intros; rfl
@[simp] lemma transportKarHtpyEquiv_gf.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C : ChainComplex.{_lu0, _lu1, 0} V ℤ} (p : Quiver.Hom.{_lu0, max _lu1 _lu0} C C) {X : ℤ → V} {q : (r : ℤ) → Quiver.Hom.{_lu0, _lu1} (X r) (X r)} (α : (r : ℤ) → HSFormal.LTheory.Wall.KarIso.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} p r) (q r)), Eq.{_lu0 + 1} (HSFormal.LTheory.KarHtpyEquiv.gf.{_lu0, _lu1} (HSFormal.LTheory.Wall.transportKarHtpyEquiv.{_lu0, _lu1} p α)) (Homotopy.refl.{_lu0, _lu1, 0} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.Wall.transportInv.{_lu0, _lu1} p α) (HSFormal.LTheory.Wall.transportHom.{_lu0, _lu1} p α))) := by intros; rfl
end KarTransport

variable [HasBinaryBiproducts V] {D : ChainComplex V ℤ} {pD : D ⟶ D}

theorem exists_karStep (hK : StablyFreeObjects V) {M : ℤ} (hM : 1 ≤ M) (hpD : pD ≫ pD = pD)
    (hs : LTheory.SupportedIn pD 0 M) {m : ℤ} (hm₀ : 0 ≤ m) (hmM : m ≤ M) :
    ∃ (D' : ChainComplex V ℤ) (pD' : D' ⟶ D'), pD' ≫ pD' = pD' ∧ LTheory.SupportedIn pD' 0 M ∧
      Nonempty (LTheory.KarHtpyEquiv pD pD') ∧ KarFree pD' m ∧ ∀ r, KarFree pD r → KarFree pD' r := by
  obtain ⟨F, F', hF⟩ := hK (D.X m) (pD.f m) (f_idem hpD m)
  obtain ⟨s, hs₁, hsM, hms⟩ := exists_elem_degree hM hm₀ hmM
  let b : ∀ r, BinaryBicone (D.X r) ((elemComplex F s).X r) := fun r ↦ BinaryBiproduct.bicone _ _
  refine ⟨_, sumElemIdem pD F s b, sumElemIdem_idem hpD F s b,
    sumElemIdem_support F s b hs hs₁ hsM, ⟨karHtpyEquivSumElem hpD F s b⟩, ?_, ?_⟩
  · simp only [KarFree, sumElemIdem_f]
    exact karFree_sumElem_self (f_idem hpD m) hF hms (b m)
  · rintro r ⟨G, ⟨α⟩⟩
    simp only [KarFree, sumElemIdem_f]
    exact karFree_sumElem_of_karFree α s r (b r)

theorem exists_karHtpyEquiv_karFree (hK : StablyFreeObjects V) {M : ℤ} (hM : 1 ≤ M)
    (hpD : pD ≫ pD = pD) (hs : LTheory.SupportedIn pD 0 M) :
    ∃ (D' : ChainComplex V ℤ) (pD' : D' ⟶ D'), pD' ≫ pD' = pD' ∧ LTheory.SupportedIn pD' 0 M ∧
      Nonempty (LTheory.KarHtpyEquiv pD pD') ∧ ∀ r, 0 ≤ r → r ≤ M → KarFree pD' r := by
  have key : ∀ m : ℕ, (m : ℤ) ≤ M + 1 → ∃ (D' : ChainComplex V ℤ) (pD' : D' ⟶ D'),
      pD' ≫ pD' = pD' ∧ LTheory.SupportedIn pD' 0 M ∧ Nonempty (LTheory.KarHtpyEquiv pD pD') ∧
        ∀ r : ℤ, 0 ≤ r → r < m → KarFree pD' r := by
    intro m
    induction m with
    | zero => exact fun _ ↦ ⟨D, pD, hpD, hs, ⟨.refl hpD⟩, fun r h₀ h₁ ↦ by omega⟩
    | succ m ih =>
      intro hm
      obtain ⟨D₁, p₁, hp₁, hs₁, ⟨e₁⟩, hfree₁⟩ := ih (by omega)
      obtain ⟨D₂, p₂, hp₂, hs₂, ⟨e₂⟩, hm₂, hfree₂⟩ :=
        exists_karStep hK hM hp₁ hs₁ (m := m) (by omega) (by omega)
      refine ⟨D₂, p₂, hp₂, hs₂, ⟨e₁.trans e₂⟩, fun r h₀ h₁ ↦ ?_⟩
      rcases lt_or_eq_of_le (show r ≤ m by omega) with h | rfl
      · exact hfree₂ r (hfree₁ r h₀ h)
      · exact hm₂
  obtain ⟨D', pD', hpD', hs', e, hfree⟩ := key (M + 1).toNat (by omega)
  exact ⟨D', pD', hpD', hs', e, fun r h₀ h₁ ↦ hfree r h₀ (by omega)⟩

theorem exists_karHtpyEquiv_free (hK : StablyFreeObjects V) {M : ℤ} (hM : 1 ≤ M)
    (hpD : pD ≫ pD = pD) (hs : LTheory.SupportedIn pD 0 M) :
    ∃ (D' : ChainComplex V ℤ) (pD' : D' ⟶ D'), pD' ≫ pD' = pD' ∧ LTheory.SupportedIn pD' 0 M ∧
      Nonempty (LTheory.KarHtpyEquiv pD pD') ∧ ∀ r, 0 ≤ r → r ≤ M → pD'.f r = 𝟙 _ := by
  obtain ⟨D', pD', -, hs', ⟨e⟩, hfree⟩ := exists_karHtpyEquiv_karFree hK hM hpD hs
  choose X q hα hq using exists_karIso_targets pD' hs' hfree
  let α : ∀ r, HSFormal.LTheory.Wall.KarIso (pD'.f r) (q r) := fun r ↦ (hα r).some
  exact ⟨_, transportIdem pD' α, transportIdem_idem pD' α, transportIdem_support pD' α hs',
    ⟨e.trans (transportKarHtpyEquiv pD' α)⟩,
    fun r h₀ h₁ ↦ by rw [transportIdem_f]; exact hq r h₀ h₁⟩

variable [HasFiniteBiproducts V]

theorem exists_free_pair (hK : StablyFreeObjects V) (hN : 0 ≤ N) (X : LTheory.SymPair J N) :
    ∃ X' : LTheory.SymPair J N, X'.bd = X.bd ∧ ∀ r, 0 ≤ r → r ≤ N + 1 → X'.pD.f r = 𝟙 _ := by
  obtain ⟨D', pD', hpD', hs', ⟨e⟩, hfree⟩ :=
    exists_karHtpyEquiv_free hK (M := N + 1) (by omega) X.pD_idem X.support
  exact ⟨X.transportD e hpD' hs', rfl, hfree⟩

theorem exists_free_nullCobordism (hK : StablyFreeObjects V) (hN : 0 ≤ N)
    {P : LTheory.SymPoincare J N} (hP : LTheory.NullCobordant P) :
    ∃ X : LTheory.SymPair J N, X.bd = P ∧ ∀ r, 0 ≤ r → r ≤ N + 1 → X.pD.f r = 𝟙 _ := by
  obtain ⟨X, rfl⟩ := hP
  exact exists_free_pair hK hN X

end Pairs

end Wall

namespace NegKStablyFree

variable {B : LTheory.InvCat} (hK : LTheory.NegKStablyFree B) {k : ℕ} (hk : 1 ≤ k)
include hK hk

lemma stablyFreeObjects : Wall.StablyFreeObjects (B.czIter k) :=
  hK k hk

theorem exists_isometric_free {N : ℤ} (hN : 1 ≤ N) (P : LTheory.SymPoincare (B.czIter k).inv N) :
    ∃ Q : LTheory.SymPoincare (B.czIter k).inv N, P.Isometric Q ∧ ∀ r, 0 ≤ r → r ≤ N → Q.p.f r = 𝟙 _ :=
  Wall.exists_isometric_free (hK.stablyFreeObjects hk) hN P

theorem exists_cls_free {N : ℤ} (P : LTheory.SymPoincare (B.czIter k).inv N) :
    ∃ Q : LTheory.SymPoincare (B.czIter k).inv N, (∀ r, 0 ≤ r → r ≤ N → Q.p.f r = 𝟙 _) ∧
      LTheory.Lconc.cls Q = LTheory.Lconc.cls P :=
  Wall.exists_cls_free (hK.stablyFreeObjects hk) P

theorem exists_free_of_lconc {N : ℤ} (x : LTheory.Lconc (B.czIter k) N) :
    ∃ Q : LTheory.SymPoincare (B.czIter k).inv N, (∀ r, 0 ≤ r → r ≤ N → Q.p.f r = 𝟙 _) ∧
      LTheory.Lconc.cls Q = x := by
  obtain ⟨P, rfl⟩ := LTheory.Lconc.cls_surjective x
  exact hK.exists_cls_free hk P

theorem exists_free_pair {N : ℤ} (hN : 0 ≤ N) (X : LTheory.SymPair (B.czIter k).inv N) :
    ∃ X' : LTheory.SymPair (B.czIter k).inv N, X'.bd = X.bd ∧
      ∀ r, 0 ≤ r → r ≤ N + 1 → X'.pD.f r = 𝟙 _ :=
  Wall.exists_free_pair (hK.stablyFreeObjects hk) hN X

theorem exists_free_nullCobordism {N : ℤ} (hN : 0 ≤ N) {P : LTheory.SymPoincare (B.czIter k).inv N}
    (hP : LTheory.NullCobordant P) :
    ∃ X : LTheory.SymPair (B.czIter k).inv N, X.bd = P ∧ ∀ r, 0 ≤ r → r ≤ N + 1 → X.pD.f r = 𝟙 _ :=
  Wall.exists_free_nullCobordism (hK.stablyFreeObjects hk) hN hP

end NegKStablyFree

namespace NegK

variable {B : LTheory.InvCat} (hK : LTheory.NegK B) {k : ℕ} (hk : 1 ≤ k)
include hK hk

theorem exists_isometric_free {N : ℤ} (hN : 1 ≤ N) (P : LTheory.SymPoincare (B.czIter k).inv N) :
    ∃ Q : LTheory.SymPoincare (B.czIter k).inv N, P.Isometric Q ∧ ∀ r, 0 ≤ r → r ≤ N → Q.p.f r = 𝟙 _ :=
  hK.stablyFree.exists_isometric_free hk hN P

theorem exists_cls_free {N : ℤ} (P : LTheory.SymPoincare (B.czIter k).inv N) :
    ∃ Q : LTheory.SymPoincare (B.czIter k).inv N, (∀ r, 0 ≤ r → r ≤ N → Q.p.f r = 𝟙 _) ∧
      LTheory.Lconc.cls Q = LTheory.Lconc.cls P :=
  hK.stablyFree.exists_cls_free hk P

theorem exists_free_of_lconc {N : ℤ} (x : LTheory.Lconc (B.czIter k) N) :
    ∃ Q : LTheory.SymPoincare (B.czIter k).inv N, (∀ r, 0 ≤ r → r ≤ N → Q.p.f r = 𝟙 _) ∧
      LTheory.Lconc.cls Q = x :=
  hK.stablyFree.exists_free_of_lconc hk x

theorem exists_free_pair {N : ℤ} (hN : 0 ≤ N) (X : LTheory.SymPair (B.czIter k).inv N) :
    ∃ X' : LTheory.SymPair (B.czIter k).inv N, X'.bd = X.bd ∧
      ∀ r, 0 ≤ r → r ≤ N + 1 → X'.pD.f r = 𝟙 _ :=
  hK.stablyFree.exists_free_pair hk hN X

theorem exists_free_nullCobordism {N : ℤ} (hN : 0 ≤ N) {P : LTheory.SymPoincare (B.czIter k).inv N}
    (hP : LTheory.NullCobordant P) :
    ∃ X : LTheory.SymPair (B.czIter k).inv N, X.bd = P ∧ ∀ r, 0 ≤ r → r ≤ N + 1 → X.pD.f r = 𝟙 _ :=
  hK.stablyFree.exists_free_nullCobordism hk hN hP

end NegK

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.Cobordism
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex homotopyCofiber
  HSFormal.Compression

noncomputable section

universe v u

variable {V : Type u} [Category.{v} V] [Preadditive V] {J : Compression.StrictInvolution V} {N : ℤ}

protected def KarSplit.ofHom {K M Q : ChainComplex V ℤ} {eK : K ⟶ K} {eM : M ⟶ M} {eQ : Q ⟶ Q}
    {i : K ⟶ M} {q : M ⟶ Q} (t : M ⟶ K) (s : Q ⟶ M) (t_kar : eM ≫ t ≫ eK = t)
    (s_kar : eQ ≫ s ≫ eM = s) (it : i ≫ t = eK) (sq : s ≫ q = eQ) (total : t ≫ i + q ≫ s = eM) :
    LTheory.KarSplit eK eM eQ i q where
  t n := t.f n
  s n := s.f n
  t_kar n := by rw [← comp_f, ← comp_f, t_kar]
  s_kar n := by rw [← comp_f, ← comp_f, s_kar]
  it n := by rw [← comp_f, it]
  sq n := by rw [← comp_f, sq]
  total n := by rw [← comp_f, ← comp_f, ← add_f_apply, total]

section StarSum

variable {C D : ChainComplex V ℤ} (c : ∀ r, BinaryBicone (C.X r) (D.X r)) (k : ℤ)

@[simp]
lemma star_sumFst_sumInl : J.star ((LTheory.sumFst c).f k) ≫ J.star ((LTheory.sumInl c).f k) = 𝟙 _ := by
  rw [← J.star_comp, ← comp_f, sumInl_sumFst, id_f, J.star_id]

@[simp] lemma star_sumFst_sumInl_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {C D : ChainComplex.{_lu0, _lu1, 0} V ℤ} (c : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} C r) (HomologicalComplex.X.{_lu0, _lu1, 0} D r)) (k : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} C k) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumFst.{_lu0, _lu1} c) k)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumInl.{_lu0, _lu1} c) k)) h)) h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.star_sumFst_sumInl.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_sumFst_sumInr : J.star ((LTheory.sumFst c).f k) ≫ J.star ((LTheory.sumInr c).f k) = 0 := by
  rw [← J.star_comp, ← comp_f, sumInr_sumFst, zero_f, J.star_zero]

@[simp] lemma star_sumFst_sumInr_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {C D : ChainComplex.{_lu0, _lu1, 0} V ℤ} (c : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} C r) (HomologicalComplex.X.{_lu0, _lu1, 0} D r)) (k : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} D k) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumFst.{_lu0, _lu1} c) k)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumInr.{_lu0, _lu1} c) k)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} 0 h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.star_sumFst_sumInr.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_sumSnd_sumInl : J.star ((LTheory.sumSnd c).f k) ≫ J.star ((LTheory.sumInl c).f k) = 0 := by
  rw [← J.star_comp, ← comp_f, sumInl_sumSnd, zero_f, J.star_zero]

@[simp] lemma star_sumSnd_sumInl_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {C D : ChainComplex.{_lu0, _lu1, 0} V ℤ} (c : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} C r) (HomologicalComplex.X.{_lu0, _lu1, 0} D r)) (k : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} C k) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumSnd.{_lu0, _lu1} c) k)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumInl.{_lu0, _lu1} c) k)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} 0 h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.star_sumSnd_sumInl.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_sumSnd_sumInr : J.star ((LTheory.sumSnd c).f k) ≫ J.star ((LTheory.sumInr c).f k) = 𝟙 _ := by
  rw [← J.star_comp, ← comp_f, sumInr_sumSnd, id_f, J.star_id]

@[simp] lemma star_sumSnd_sumInr_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {C D : ChainComplex.{_lu0, _lu1, 0} V ℤ} (c : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} C r) (HomologicalComplex.X.{_lu0, _lu1, 0} D r)) (k : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} D k) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumSnd.{_lu0, _lu1} c) k)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumInr.{_lu0, _lu1} c) k)) h)) h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.star_sumSnd_sumInr.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma sumInl_f_sumFst_f : (LTheory.sumInl c).f k ≫ (LTheory.sumFst c).f k = 𝟙 _ := by
  rw [← comp_f, sumInl_sumFst, id_f]

@[simp] lemma sumInl_f_sumFst_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C D : ChainComplex.{_lu0, _lu1, 0} V ℤ} (c : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} C r) (HomologicalComplex.X.{_lu0, _lu1, 0} D r)) (k : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} C k) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumInl.{_lu0, _lu1} c) k) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumFst.{_lu0, _lu1} c) k) h)) h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.sumInl_f_sumFst_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma sumInl_f_sumSnd_f : (LTheory.sumInl c).f k ≫ (LTheory.sumSnd c).f k = 0 := by
  rw [← comp_f, sumInl_sumSnd, zero_f]

@[simp] lemma sumInl_f_sumSnd_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C D : ChainComplex.{_lu0, _lu1, 0} V ℤ} (c : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} C r) (HomologicalComplex.X.{_lu0, _lu1, 0} D r)) (k : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} D k) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumInl.{_lu0, _lu1} c) k) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumSnd.{_lu0, _lu1} c) k) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} 0 h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.sumInl_f_sumSnd_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma sumInr_f_sumFst_f : (LTheory.sumInr c).f k ≫ (LTheory.sumFst c).f k = 0 := by
  rw [← comp_f, sumInr_sumFst, zero_f]

@[simp] lemma sumInr_f_sumFst_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C D : ChainComplex.{_lu0, _lu1, 0} V ℤ} (c : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} C r) (HomologicalComplex.X.{_lu0, _lu1, 0} D r)) (k : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} C k) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumInr.{_lu0, _lu1} c) k) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumFst.{_lu0, _lu1} c) k) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} 0 h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.sumInr_f_sumFst_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma sumInr_f_sumSnd_f : (LTheory.sumInr c).f k ≫ (LTheory.sumSnd c).f k = 𝟙 _ := by
  rw [← comp_f, sumInr_sumSnd, id_f]

@[simp] lemma sumInr_f_sumSnd_f_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {C D : ChainComplex.{_lu0, _lu1, 0} V ℤ} (c : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} C r) (HomologicalComplex.X.{_lu0, _lu1, 0} D r)) (k : ℤ) {Z : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} D k) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumInr.{_lu0, _lu1} c) k) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumSnd.{_lu0, _lu1} c) k) h)) h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.sumInr_f_sumSnd_f.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
end StarSum

variable [HasBinaryBiproducts V]

lemma coneMap_ext' {B' D' B'' D'' : ChainComplex V ℤ} {j : B' ⟶ D'} {j' : B'' ⟶ D''}
    {m m' : B' ⟶ B''} {n n' : D' ⟶ D''} (h : m ≫ j' = j ≫ n) (h' : m' ≫ j' = j ≫ n')
    (hm : m = m') (hn : n = n') : LTheory.coneMap m n h = LTheory.coneMap m' n' h' := by
  subst hm hn; rfl

namespace PairOn

variable {P : LTheory.SymPoincare J N} (T : LTheory.PairOn P)

@[simp]
lemma j_comp_pD : T.j ≫ T.pD = T.j := T.toPair.j_comp_pD

@[simp] lemma j_comp_pD_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (T : HSFormal.LTheory.PairOn.{_lu0, _lu1} P) {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} T) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.PairOn.j.{_lu0, _lu1} T) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.PairOn.pD.{_lu0, _lu1} T) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.PairOn.j.{_lu0, _lu1} T) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.PairOn.j_comp_pD.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma p_comp_j : P.p ≫ T.j = T.j := T.toPair.p_comp_j

@[simp] lemma p_comp_j_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (T : HSFormal.LTheory.PairOn.{_lu0, _lu1} P) {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} T) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.SymPoincare.p.{_lu0, _lu1} P) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.PairOn.j.{_lu0, _lu1} T) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.PairOn.j.{_lu0, _lu1} T) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.PairOn.p_comp_j.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma pD_idem' : T.pD ≫ T.pD = T.pD := T.pD_idem

@[simp] lemma pD_idem'_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {P : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (T : HSFormal.LTheory.PairOn.{_lu0, _lu1} P) {Z : ChainComplex.{_lu0, _lu1, 0} V ℤ} (h : Quiver.Hom.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} T) Z), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.PairOn.pD.{_lu0, _lu1} T) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.PairOn.pD.{_lu0, _lu1} T) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, max _lu1 _lu0} (HSFormal.LTheory.PairOn.pD.{_lu0, _lu1} T) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.PairOn.pD_idem'.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
end PairOn

namespace PairSum

variable {P Q : LTheory.SymPoincare J N} (X : LTheory.PairOn P) (Z : LTheory.PairOn Q)
  (b : ∀ r, BinaryBicone (P.C.X r) (Q.C.X r))

protected abbrev bD (r : ℤ) : BinaryBicone (X.D.X r) (Z.D.X r) := BinaryBiproduct.bicone _ _

protected abbrev D : ChainComplex V ℤ := LTheory.sumComplex (PairSum.bD X Z)

protected def pD : PairSum.D X Z ⟶ PairSum.D X Z :=
  LTheory.sumFst (PairSum.bD X Z) ≫ X.pD ≫ LTheory.sumInl (PairSum.bD X Z) + LTheory.sumSnd (PairSum.bD X Z) ≫ Z.pD ≫ LTheory.sumInr (PairSum.bD X Z)

protected def j : (P.sum Q b).C ⟶ PairSum.D X Z :=
  LTheory.sumFst b ≫ X.j ≫ LTheory.sumInl (PairSum.bD X Z) + LTheory.sumSnd b ≫ Z.j ≫ LTheory.sumInr (PairSum.bD X Z)

@[simp]
lemma inl_j : LTheory.sumInl b ≫ PairSum.j X Z b = X.j ≫ LTheory.sumInl (PairSum.bD X Z) := by simp [PairSum.j]

@[simp]
lemma inr_j : LTheory.sumInr b ≫ PairSum.j X Z b = Z.j ≫ LTheory.sumInr (PairSum.bD X Z) := by simp [PairSum.j]

@[simp]
lemma j_fst : PairSum.j X Z b ≫ LTheory.sumFst (PairSum.bD X Z) = LTheory.sumFst b ≫ X.j := by simp [PairSum.j]

@[simp]
lemma j_snd : PairSum.j X Z b ≫ LTheory.sumSnd (PairSum.bD X Z) = LTheory.sumSnd b ≫ Z.j := by simp [PairSum.j]

lemma inl_pD : LTheory.sumInl (PairSum.bD X Z) ≫ PairSum.pD X Z = X.pD ≫ LTheory.sumInl (PairSum.bD X Z) := by simp [PairSum.pD]

lemma inr_pD : LTheory.sumInr (PairSum.bD X Z) ≫ PairSum.pD X Z = Z.pD ≫ LTheory.sumInr (PairSum.bD X Z) := by simp [PairSum.pD]

lemma pD_idem : PairSum.pD X Z ≫ PairSum.pD X Z = PairSum.pD X Z := by
  simp [PairSum.pD, add_comp, comp_add]

lemma j_kar : (P.sum Q b).p ≫ PairSum.j X Z b ≫ PairSum.pD X Z = PairSum.j X Z b := by
  simp [PairSum.j, PairSum.pD, add_comp, comp_add]

@[simp]
lemma inl_j_f (r : ℤ) : (LTheory.sumInl b).f r ≫ (PairSum.j X Z b).f r = X.j.f r ≫ (LTheory.sumInl (PairSum.bD X Z)).f r := by
  rw [← comp_f, inl_j, comp_f]

@[simp]
lemma inr_j_f (r : ℤ) : (LTheory.sumInr b).f r ≫ (PairSum.j X Z b).f r = Z.j.f r ≫ (LTheory.sumInr (PairSum.bD X Z)).f r := by
  rw [← comp_f, inr_j, comp_f]

variable {X Z b} in
lemma δφ_eq : Compression.dualHom J N (LTheory.sumInl (PairSum.bD X Z)) ≫ (Compression.dualHom J N X.j ≫ P.φ ≫ X.j) ≫ LTheory.sumInl (PairSum.bD X Z) +
    Compression.dualHom J N (LTheory.sumInr (PairSum.bD X Z)) ≫ (Compression.dualHom J N Z.j ≫ Q.φ ≫ Z.j) ≫ LTheory.sumInr (PairSum.bD X Z) =
      Compression.dualHom J N (PairSum.j X Z b) ≫ (P.sum Q b).φ ≫ PairSum.j X Z b := by
  simp only [LTheory.SymPoincare.sum_φ, comp_add, add_comp, assoc, inl_j, inr_j]
  simp only [← assoc, ← dualHom_comp, inl_j, inr_j]

protected def δφ : Homotopy (Compression.dualHom J N (PairSum.j X Z b) ≫ (P.sum Q b).φ ≫ PairSum.j X Z b) 0 :=
  LTheory.homotopyCongr (((X.δφ.compRight (LTheory.sumInl (PairSum.bD X Z))).compLeft (Compression.dualHom J N (LTheory.sumInl (PairSum.bD X Z)))).add
    ((Z.δφ.compRight (LTheory.sumInr (PairSum.bD X Z))).compLeft (Compression.dualHom J N (LTheory.sumInr (PairSum.bD X Z))))) δφ_eq
    (by simp)

lemma δφ_hom (r r' : ℤ) : (PairSum.δφ X Z b).hom r r' =
    ((X.δφ.compRight (LTheory.sumInl (PairSum.bD X Z))).compLeft (Compression.dualHom J N (LTheory.sumInl (PairSum.bD X Z)))).hom r r' +
      ((Z.δφ.compRight (LTheory.sumInr (PairSum.bD X Z))).compLeft (Compression.dualHom J N (LTheory.sumInr (PairSum.bD X Z)))).hom r r' := by
  simp [PairSum.δφ]

lemma δφ_kar (r r' : ℤ) :
    (Compression.dualHom J N (PairSum.pD X Z)).f r ≫ (PairSum.δφ X Z b).hom r r' ≫ (PairSum.pD X Z).f r' = (PairSum.δφ X Z b).hom r r' := by
  rw [δφ_hom, add_comp, comp_add, kar_conjMap _ (inl_pD X Z) _ X.δφ_kar,
    kar_conjMap _ (inr_pD X Z) _ Z.δφ_kar]

lemma δφ_symm : LTheory.IsSymmHomotopy J N (PairSum.δφ X Z b) := by
  have h₁ := X.symm.conjMap (LTheory.sumInl (PairSum.bD X Z))
  have h₂ := Z.symm.conjMap (LTheory.sumInr (PairSum.bD X Z))
  rw [LTheory.IsSymmHomotopy, transposeHomotopy_hom] at h₁ h₂ ⊢
  have e : (PairSum.δφ X Z b).hom = _ + _ := funext₂ (δφ_hom X Z b)
  rw [e, transposeHomFamily_add, h₁, h₂]

lemma pD_support : LTheory.SupportedIn (PairSum.pD X Z) 0 (N + 1) := by
  intro r hr
  simp [PairSum.pD, X.support r hr, Z.support r hr]

private abbrev cS : LTheory.cone (PairSum.j X Z b) ⟶ LTheory.cone (PairSum.j X Z b) :=
  LTheory.coneMap (P.sum Q b).p (PairSum.pD X Z) (comm_of_kar (P.sum Q b).p_idem (pD_idem X Z) (j_kar X Z b))

protected def i₀ : LTheory.cone Z.j ⟶ LTheory.cone (PairSum.j X Z b) :=
  LTheory.coneMap (j := Z.j) (j' := PairSum.j X Z b) (LTheory.sumInr b) (LTheory.sumInr (PairSum.bD X Z)) (inr_j X Z b)

protected def q₀ : LTheory.cone (PairSum.j X Z b) ⟶ LTheory.cone X.j :=
  LTheory.coneMap (j := PairSum.j X Z b) (j' := X.j) (LTheory.sumFst b) (LTheory.sumFst (PairSum.bD X Z)) (j_fst X Z b).symm

private def splitTop : LTheory.KarSplit Z.coneIdem (cS X Z b) X.coneIdem (PairSum.i₀ X Z b) (PairSum.q₀ X Z b) :=
  LTheory.KarSplit.ofHom
    (LTheory.coneMap (j := PairSum.j X Z b) (j' := Z.j) (LTheory.sumSnd b) (LTheory.sumSnd (PairSum.bD X Z)) (j_snd X Z b).symm ≫
      Z.coneIdem)
    (X.coneIdem ≫ LTheory.coneMap (j := X.j) (j' := PairSum.j X Z b) (LTheory.sumInl b) (LTheory.sumInl (PairSum.bD X Z)) (inl_j X Z b))
    (by simp only [coneMap_comp]; exact coneMap_ext' _ _ (by simp) (by simp [PairSum.pD]))
    (by simp only [coneMap_comp]; exact coneMap_ext' _ _ (by simp) (by simp [PairSum.pD]))
    (by simp only [PairSum.i₀, coneMap_comp]; exact coneMap_ext' _ _ (by simp) (by simp))
    (by simp only [PairSum.q₀, coneMap_comp]; exact coneMap_ext' _ _ (by simp) (by simp))
    (by
      simp only [PairSum.i₀, PairSum.q₀, coneMap_comp, ← coneMap_add]
      exact coneMap_ext' _ _ (by simp <;> abel) (by simp [PairSum.pD] <;> abel))

protected def splitBot : LTheory.KarSplit X.pD (PairSum.pD X Z) Z.pD (LTheory.sumInl (PairSum.bD X Z)) (LTheory.sumSnd (PairSum.bD X Z)) :=
  LTheory.KarSplit.ofHom (LTheory.sumFst (PairSum.bD X Z) ≫ X.pD) (Z.pD ≫ LTheory.sumInr (PairSum.bD X Z)) (by simp [PairSum.pD])
    (by simp [PairSum.pD]) (by simp) (by simp) (by simp [PairSum.pD])

@[simp]
lemma star_q₀_inrX (k : ℤ) : J.star ((PairSum.q₀ X Z b).f k) ≫ J.star (inrX (PairSum.j X Z b) k) =
    J.star (inrX X.j k) ≫ J.star ((LTheory.sumFst (PairSum.bD X Z)).f k) := by
  rw [← J.star_comp, PairSum.q₀, inrX_coneMap_f, J.star_comp]

@[simp] lemma star_q₀_inrX_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {P Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (X : HSFormal.LTheory.PairOn.{_lu0, _lu1} P) (Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} Q) (b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} Q) r)) (k : ℤ) {Z_1 : V} (h : Quiver.Hom.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.pt.{_lu0, _lu1} (HSFormal.LTheory.PairSum.bD.{_lu0, _lu1} X Z k)) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.PairSum.q₀.{_lu0, _lu1} X Z b) k)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.inrX.{_lu0, _lu1, 0} (HSFormal.LTheory.PairSum.j.{_lu0, _lu1} X Z b) k)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.inrX.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.j.{_lu0, _lu1} X) k)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumFst.{_lu0, _lu1} (HSFormal.LTheory.PairSum.bD.{_lu0, _lu1} X Z)) k)) h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.PairSum.star_q₀_inrX.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_q₀_inlX (m k : ℤ) (h : (ComplexShape.down ℤ).Rel k m) :
    J.star ((PairSum.q₀ X Z b).f k) ≫ J.star (inlX (PairSum.j X Z b) m k h) =
      J.star (inlX X.j m k h) ≫ J.star ((LTheory.sumFst b).f m) := by
  rw [← J.star_comp, PairSum.q₀, inlX_coneMap_f, J.star_comp]

@[simp] lemma star_q₀_inlX_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {P Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (X : HSFormal.LTheory.PairOn.{_lu0, _lu1} P) (Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} Q) (b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} Q) r)) (m k : ℤ) (h : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) k m) {Z_1 : V} (h_1 : Quiver.Hom.{_lu0, _lu1} (CategoryTheory.Limits.BinaryBicone.pt.{_lu0, _lu1} (b m)) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.PairSum.q₀.{_lu0, _lu1} X Z b) k)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.inlX.{_lu0, _lu1, 0} (HSFormal.LTheory.PairSum.j.{_lu0, _lu1} X Z b) m k h)) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.inlX.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.j.{_lu0, _lu1} X) m k h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumFst.{_lu0, _lu1} b) m)) h_1)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.PairSum.star_q₀_inlX.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_i₀_inrX (k : ℤ) : J.star ((PairSum.i₀ X Z b).f k) ≫ J.star (inrX Z.j k) =
    J.star (inrX (PairSum.j X Z b) k) ≫ J.star ((LTheory.sumInr (PairSum.bD X Z)).f k) := by
  rw [← J.star_comp, PairSum.i₀, inrX_coneMap_f, J.star_comp]

@[simp] lemma star_i₀_inrX_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {P Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (X : HSFormal.LTheory.PairOn.{_lu0, _lu1} P) (Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} Q) (b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} Q) r)) (k : ℤ) {Z_1 : V} (h : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.D.{_lu0, _lu1} Z) k) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.PairSum.i₀.{_lu0, _lu1} X Z b) k)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.inrX.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.j.{_lu0, _lu1} Z) k)) h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.inrX.{_lu0, _lu1, 0} (HSFormal.LTheory.PairSum.j.{_lu0, _lu1} X Z b) k)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumInr.{_lu0, _lu1} (HSFormal.LTheory.PairSum.bD.{_lu0, _lu1} X Z)) k)) h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.PairSum.star_i₀_inrX.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_i₀_inlX (m k : ℤ) (h : (ComplexShape.down ℤ).Rel k m) :
    J.star ((PairSum.i₀ X Z b).f k) ≫ J.star (inlX Z.j m k h) =
      J.star (inlX (PairSum.j X Z b) m k h) ≫ J.star ((LTheory.sumInr b).f m) := by
  rw [← J.star_comp, PairSum.i₀, inlX_coneMap_f, J.star_comp]

@[simp] lemma star_i₀_inlX_assoc.{_lu0, _lu1} : ∀ {V : Type _lu1} [CategoryTheory.Category.{_lu0, _lu1} V] [CategoryTheory.Preadditive.{_lu0, _lu1} V] {J : HSFormal.Compression.StrictInvolution.{_lu1, _lu0} V} {N : ℤ} [CategoryTheory.Limits.HasBinaryBiproducts.{_lu0, _lu1} V] {P Q : HSFormal.LTheory.SymPoincare.{_lu0, _lu1} J N} (X : HSFormal.LTheory.PairOn.{_lu0, _lu1} P) (Z : HSFormal.LTheory.PairOn.{_lu0, _lu1} Q) (b : (r : ℤ) → CategoryTheory.Limits.BinaryBicone.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} P) r) (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} Q) r)) (m k : ℤ) (h : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) k m) {Z_1 : V} (h_1 : Quiver.Hom.{_lu0, _lu1} (HomologicalComplex.X.{_lu0, _lu1, 0} (HSFormal.LTheory.SymPoincare.C.{_lu0, _lu1} Q) m) Z_1), Eq.{_lu0 + 1} (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.PairSum.i₀.{_lu0, _lu1} X Z b) k)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.inlX.{_lu0, _lu1, 0} (HSFormal.LTheory.PairOn.j.{_lu0, _lu1} Z) m k h)) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.homotopyCofiber.inlX.{_lu0, _lu1, 0} (HSFormal.LTheory.PairSum.j.{_lu0, _lu1} X Z b) m k h)) (CategoryTheory.CategoryStruct.comp.{_lu0, _lu1} (HSFormal.Compression.StrictInvolution.star.{_lu1, _lu0} J (HomologicalComplex.Hom.f.{_lu0, _lu1, 0} (HSFormal.LTheory.sumInr.{_lu0, _lu1} b) m)) h_1)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.PairSum.star_i₀_inlX.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma square_left : Compression.dualHom J (N + 1) (PairSum.q₀ X Z b) ≫ LTheory.relDuality (PairSum.δφ X Z b) =
    LTheory.relDuality X.δφ ≫ LTheory.sumInl (PairSum.bD X Z) := by
  ext r : 1
  have hk : N + 1 - r = N - (r - 1) := by omega
  simp only [comp_f, dualHom_f, relDuality_f, comp_add, add_comp, assoc, Linear.comp_units_smul,
    Linear.units_smul_comp, star_q₀_inrX_assoc, star_q₀_inlX_assoc, LTheory.relTop, δφ_hom]
  simp only [star_f_XIsoOfEq_assoc (LTheory.sumFst (PairSum.bD X Z)) hk, Homotopy.compLeft_hom,
    Homotopy.compRight_hom, dualHom_f, LTheory.SymPoincare.sum_φ, add_f_apply, comp_f, add_comp, comp_add,
    assoc, star_sumFst_sumInl_assoc, star_sumFst_sumInr_assoc, inl_j_f, inr_j_f, zero_comp,
    comp_zero, add_zero]

@[simp]
lemma j_snd_f (r : ℤ) : (PairSum.j X Z b).f r ≫ (LTheory.sumSnd (PairSum.bD X Z)).f r = (LTheory.sumSnd b).f r ≫ Z.j.f r := by
  rw [← comp_f, j_snd, comp_f]

lemma square_right : Compression.dualHom J (N + 1) (PairSum.i₀ X Z b) ≫ LTheory.relDuality Z.δφ =
    LTheory.relDuality (PairSum.δφ X Z b) ≫ LTheory.sumSnd (PairSum.bD X Z) := by
  ext r
  have hk : N + 1 - r = N - (r - 1) := by omega
  simp only [comp_f, dualHom_f, relDuality_f, comp_add, add_comp, assoc, Linear.comp_units_smul,
    Linear.units_smul_comp, star_i₀_inrX_assoc, star_i₀_inlX_assoc, LTheory.relTop, δφ_hom,
    star_f_XIsoOfEq_assoc (LTheory.sumInr (PairSum.bD X Z)) hk, Homotopy.compLeft_hom,
    Homotopy.compRight_hom, LTheory.SymPoincare.sum_φ, add_f_apply, j_snd_f, sumInl_f_sumSnd_f_assoc,
    sumInr_f_sumSnd_f_assoc, sumInl_f_sumSnd_f, sumInr_f_sumSnd_f, comp_zero, zero_comp, comp_id,
    smul_add, smul_zero, zero_add]

lemma i₀_comm : Z.coneIdem ≫ PairSum.i₀ X Z b = PairSum.i₀ X Z b ≫ cS X Z b := by
  simp only [PairSum.i₀, coneMap_comp]; exact coneMap_ext' _ _ (by simp) (by simp [PairSum.pD])

lemma q₀_comm : cS X Z b ≫ PairSum.q₀ X Z b = PairSum.q₀ X Z b ≫ X.coneIdem := by
  simp only [PairSum.q₀, coneMap_comp]; exact coneMap_ext' _ _ (by simp) (by simp [PairSum.pD])

variable [HasFiniteBiproducts V]

theorem poincare :
    LTheory.IsKarEquiv (Compression.dualHom J (N + 1) (cS X Z b)) (PairSum.pD X Z) (LTheory.relDuality (PairSum.δφ X Z b)) := by
  have hcX := Glue.coneIdem_idem X
  have hcZ := Glue.coneIdem_idem Z
  have hcS : cS X Z b ≫ cS X Z b = cS X Z b := coneMap_idem _ (P.sum Q b).p_idem (pD_idem X Z)
  refine isKarEquiv_middle_of_comm (dualHom_idem hcX) (dualHom_idem hcS) (dualHom_idem hcZ)
    X.pD_idem (pD_idem X Z) Z.pD_idem ?_ ?_ (inl_pD X Z).symm ?_
    ((splitTop X Z b).dual J (N + 1)) (PairSum.splitBot X Z)
    (relDuality_kar X.δφ X.pD_idem _ X.j_comp_pD P.dualHom_p_comp_φ X.δφ_kar)
    (relDuality_kar (PairSum.δφ X Z b) (pD_idem X Z) _ ?_ (P.sum Q b).dualHom_p_comp_φ (δφ_kar X Z b))
    (relDuality_kar Z.δφ Z.pD_idem _ Z.j_comp_pD Q.dualHom_p_comp_φ Z.δφ_kar)
    (square_left X Z b) (square_right X Z b) X.poincare Z.poincare
  · rw [← dualHom_comp, ← dualHom_comp, q₀_comm]
  · rw [← dualHom_comp, ← dualHom_comp, i₀_comm]
  · simp [PairSum.pD]
  · exact kar_right (pD_idem X Z) (j_kar X Z b)

end PairSum

variable [HasFiniteBiproducts V]

protected def PairOn.sum {P Q : LTheory.SymPoincare J N} (X : LTheory.PairOn P) (Z : LTheory.PairOn Q)
    (b : ∀ r, BinaryBicone (P.C.X r) (Q.C.X r)) : LTheory.PairOn (P.sum Q b) where
  D := PairSum.D X Z
  pD := PairSum.pD X Z
  pD_idem := PairSum.pD_idem X Z
  support := PairSum.pD_support X Z
  j := PairSum.j X Z b
  j_kar := PairSum.j_kar X Z b
  δφ := PairSum.δφ X Z b
  δφ_kar := PairSum.δφ_kar X Z b
  symm := PairSum.δφ_symm X Z b
  poincare := PairSum.poincare X Z b

theorem NullCobordant.sum {P Q : LTheory.SymPoincare J N} (hP : LTheory.NullCobordant P) (hQ : LTheory.NullCobordant Q)
    (b : ∀ r, BinaryBicone (P.C.X r) (Q.C.X r)) : LTheory.NullCobordant (P.sum Q b) := by
  obtain ⟨X⟩ := nullCobordant_iff_nonempty_pairOn.1 hP
  obtain ⟨Z⟩ := nullCobordant_iff_nonempty_pairOn.1 hQ
  exact nullCobordant_iff_nonempty_pairOn.2 ⟨X.sum Z b⟩

omit [HasBinaryBiproducts V] [HasFiniteBiproducts V] in

private def BdSplit.ofSum (A B : LTheory.SymPoincare J N) (b : ∀ r, BinaryBicone (A.C.X r) (B.C.X r)) :
    LTheory.BdSplit (A.sum B b) A B where
  ιA := A.p ≫ LTheory.sumInl b
  ιB := B.p ≫ LTheory.sumInr b
  πA := LTheory.sumFst b ≫ A.p
  πB := LTheory.sumSnd b ≫ B.p
  ιA_kar := by simp
  ιB_kar := by simp
  πA_kar := by simp [add_comp]
  πB_kar := by simp [add_comp]
  ιA_πA := by simp
  ιB_πB := by simp
  ιA_πB := by simp
  ιB_πA := by simp
  total := by simp
  φ_eq := by simp

variable [Linear ℚ V]

theorem NullCobordant.of_sum {A B : LTheory.SymPoincare J N} {b : ∀ r, BinaryBicone (A.C.X r) (B.C.X r)}
    (h : LTheory.NullCobordant (A.sum B b)) (h' : LTheory.NullCobordant B.neg) : LTheory.NullCobordant A := by
  obtain ⟨W⟩ := nullCobordant_iff_nonempty_pairOn.1 h
  obtain ⟨Y⟩ := nullCobordant_iff_nonempty_pairOn.1 h'
  exact nullCobordant_iff_nonempty_pairOn.2 ⟨W.glue (LTheory.BdSplit.ofSum A B b) Y⟩

omit [HasBinaryBiproducts V] [Linear ℚ V] in

protected abbrev zeroP : LTheory.SymPoincare J N := LTheory.SymPoincare.zero HomologicalComplex.zero

omit [HasBinaryBiproducts V] [Linear ℚ V] in
lemma isZero_zeroP_X (r : ℤ) : IsZero ((LTheory.zeroP (J := J) (N := N)).C.X r) := isZero_zero V

omit [HasBinaryBiproducts V] [HasFiniteBiproducts V] [Linear ℚ V] in

protected def BdSplit.ofRight (B Z : LTheory.SymPoincare J N) (hZ : Z.p = 0) : LTheory.BdSplit B Z B where
  ιA := 0
  ιB := B.p
  πA := 0
  πB := B.p
  ιA_kar := by simp
  ιB_kar := by simp
  πA_kar := by simp
  πB_kar := by simp
  ιA_πA := by simp [hZ]
  ιB_πB := by simp
  ιA_πB := by simp
  ιB_πA := by simp
  total := by simp
  φ_eq := by simp

protected abbrev PairOn.union {B : LTheory.SymPoincare J N} (X : LTheory.PairOn B) (Y : LTheory.PairOn B.neg) : LTheory.SymPoincare J (N + 1) :=
  (X.glue (LTheory.BdSplit.ofRight B LTheory.zeroP rfl) Y).toPair.closedOfIsZero isZero_zeroP_X

lemma PairOn.union_C {B : LTheory.SymPoincare J N} (X : LTheory.PairOn B) (Y : LTheory.PairOn B.neg) :
    (X.union Y).C = LTheory.cone (Glue.u (LTheory.BdSplit.ofRight B LTheory.zeroP rfl) X Y) := rfl

protected def SymPair.union (X Y : LTheory.SymPair J N) (h : Y.bd = X.bd.neg) : LTheory.SymPoincare J (N + 1) :=
  X.toPairOn.union (h ▸ Y.toPairOn)

theorem NullCobordant.of_isometry {P Q : LTheory.SymPoincare J N} (e : P.HomotopyIsometry Q)
    (h : LTheory.NullCobordant P) : LTheory.NullCobordant Q :=
  LTheory.NullCobordant.of_sum (e.symm.nullCobordant_sum_neg fun _ ↦ BinaryBiproduct.bicone _ _)
    (by rwa [LTheory.SymPoincare.neg_neg])

namespace SymPoincare

omit [HasBinaryBiproducts V] [HasFiniteBiproducts V] [Linear ℚ V]

variable (P Q R S : LTheory.SymPoincare J N)

private def sumComm (b : ∀ r, BinaryBicone (P.C.X r) (Q.C.X r))
    (b' : ∀ r, BinaryBicone (Q.C.X r) (P.C.X r)) : (P.sum Q b).HomotopyIsometry (Q.sum P b') := by
  refine .ofEq (LTheory.sumFst b ≫ P.p ≫ LTheory.sumInr b' + LTheory.sumSnd b ≫ Q.p ≫ LTheory.sumInl b')
    (LTheory.sumFst b' ≫ Q.p ≫ LTheory.sumInr b + LTheory.sumSnd b' ≫ P.p ≫ LTheory.sumInl b) ?_ ?_ ?_ ?_ ?_ <;>
    simp [add_comp, comp_add] <;> abel

private def sumAssoc (b : ∀ r, BinaryBicone (P.C.X r) (Q.C.X r))
    (c : ∀ r, BinaryBicone ((P.sum Q b).C.X r) (R.C.X r))
    (b' : ∀ r, BinaryBicone (Q.C.X r) (R.C.X r))
    (c' : ∀ r, BinaryBicone (P.C.X r) ((Q.sum R b').C.X r)) :
    ((P.sum Q b).sum R c).HomotopyIsometry (P.sum (Q.sum R b') c') := by
  refine .ofEq (LTheory.sumFst c ≫ LTheory.sumFst b ≫ P.p ≫ LTheory.sumInl c' +
      LTheory.sumFst c ≫ LTheory.sumSnd b ≫ Q.p ≫ LTheory.sumInl b' ≫ LTheory.sumInr c' + LTheory.sumSnd c ≫ R.p ≫ LTheory.sumInr b' ≫ LTheory.sumInr c')
    (LTheory.sumFst c' ≫ P.p ≫ LTheory.sumInl b ≫ LTheory.sumInl c + LTheory.sumSnd c' ≫ LTheory.sumFst b' ≫ Q.p ≫ LTheory.sumInr b ≫ LTheory.sumInl c +
      LTheory.sumSnd c' ≫ LTheory.sumSnd b' ≫ R.p ≫ LTheory.sumInr c) ?_ ?_ ?_ ?_ ?_ <;>
    simp [add_comp, comp_add] <;> abel

private def sumZero (Z : LTheory.SymPoincare J N) (hZ : Z.p = 0) (b : ∀ r, BinaryBicone (P.C.X r) (Z.C.X r)) :
    (P.sum Z b).HomotopyIsometry P := by
  have hφ : Z.φ = 0 := by rw [← Z.φ_comp_p, hZ, comp_zero]
  refine .ofEq (LTheory.sumFst b ≫ P.p) (P.p ≫ LTheory.sumInl b) ?_ ?_ ?_ ?_ ?_ <;>
    simp [hZ, hφ]

private def negSum (b : ∀ r, BinaryBicone (P.C.X r) (Q.C.X r))
    (b' : ∀ r, BinaryBicone (P.neg.C.X r) (Q.neg.C.X r)) :
    (P.sum Q b).neg.HomotopyIsometry (P.neg.sum Q.neg b') := by
  refine .ofEq (LTheory.sumFst b ≫ P.p ≫ LTheory.sumInl b' + LTheory.sumSnd b ≫ Q.p ≫ LTheory.sumInr b')
    (LTheory.sumFst b' ≫ P.p ≫ LTheory.sumInl b + LTheory.sumSnd b' ≫ Q.p ≫ LTheory.sumInr b) ?_ ?_ ?_ ?_ ?_ <;>
    simp [add_comp, comp_add]

private def negSumSwap (b : ∀ r, BinaryBicone (P.C.X r) (Q.neg.C.X r))
    (b' : ∀ r, BinaryBicone (Q.C.X r) (P.neg.C.X r)) :
    (P.sum Q.neg b).neg.HomotopyIsometry (Q.sum P.neg b') := by
  refine .ofEq (LTheory.sumFst b ≫ P.p ≫ LTheory.sumInr b' + LTheory.sumSnd b ≫ Q.p ≫ LTheory.sumInl b')
    (LTheory.sumFst b' ≫ Q.p ≫ LTheory.sumInr b + LTheory.sumSnd b' ≫ P.p ≫ LTheory.sumInl b) ?_ ?_ ?_ ?_ ?_ <;>
    simp [add_comp, comp_add] <;> abel

private def sumInterchange (b₁ : ∀ r, BinaryBicone (P.C.X r) (Q.C.X r))
    (b₂ : ∀ r, BinaryBicone (R.C.X r) (S.C.X r))
    (c : ∀ r, BinaryBicone ((P.sum Q b₁).C.X r) ((R.sum S b₂).C.X r))
    (b₃ : ∀ r, BinaryBicone (P.C.X r) (R.C.X r)) (b₄ : ∀ r, BinaryBicone (Q.C.X r) (S.C.X r))
    (c' : ∀ r, BinaryBicone ((P.sum R b₃).C.X r) ((Q.sum S b₄).C.X r)) :
    ((P.sum Q b₁).sum (R.sum S b₂) c).HomotopyIsometry ((P.sum R b₃).sum (Q.sum S b₄) c') := by
  refine .ofEq (LTheory.sumFst c ≫ LTheory.sumFst b₁ ≫ P.p ≫ LTheory.sumInl b₃ ≫ LTheory.sumInl c' +
      LTheory.sumFst c ≫ LTheory.sumSnd b₁ ≫ Q.p ≫ LTheory.sumInl b₄ ≫ LTheory.sumInr c' +
      LTheory.sumSnd c ≫ LTheory.sumFst b₂ ≫ R.p ≫ LTheory.sumInr b₃ ≫ LTheory.sumInl c' +
      LTheory.sumSnd c ≫ LTheory.sumSnd b₂ ≫ S.p ≫ LTheory.sumInr b₄ ≫ LTheory.sumInr c')
    (LTheory.sumFst c' ≫ LTheory.sumFst b₃ ≫ P.p ≫ LTheory.sumInl b₁ ≫ LTheory.sumInl c +
      LTheory.sumSnd c' ≫ LTheory.sumFst b₄ ≫ Q.p ≫ LTheory.sumInr b₁ ≫ LTheory.sumInl c +
      LTheory.sumFst c' ≫ LTheory.sumSnd b₃ ≫ R.p ≫ LTheory.sumInl b₂ ≫ LTheory.sumInr c +
      LTheory.sumSnd c' ≫ LTheory.sumSnd b₄ ≫ S.p ≫ LTheory.sumInr b₂ ≫ LTheory.sumInr c) ?_ ?_ ?_ ?_ ?_ <;>
    simp [add_comp, comp_add] <;> abel

private def negSumNeg (b : ∀ r, BinaryBicone (Q.neg.C.X r) (Q.C.X r))
    (b' : ∀ r, BinaryBicone (Q.C.X r) (Q.neg.C.X r)) :
    (Q.neg.sum Q b).neg.HomotopyIsometry (Q.sum Q.neg b') := by
  refine .ofEq (LTheory.sumFst b ≫ Q.p ≫ LTheory.sumInl b' + LTheory.sumSnd b ≫ Q.p ≫ LTheory.sumInr b')
    (LTheory.sumFst b' ≫ Q.p ≫ LTheory.sumInl b + LTheory.sumSnd b' ≫ Q.p ≫ LTheory.sumInr b) ?_ ?_ ?_ ?_ ?_ <;>
    simp [add_comp, comp_add]

private def sumInterchangeNeg (P' Q' : LTheory.SymPoincare J N) (b₁ : ∀ r, BinaryBicone (P.C.X r) (P'.neg.C.X r))
    (b₂ : ∀ r, BinaryBicone (Q.C.X r) (Q'.neg.C.X r))
    (c : ∀ r, BinaryBicone ((P.sum P'.neg b₁).C.X r) ((Q.sum Q'.neg b₂).C.X r))
    (b₃ : ∀ r, BinaryBicone (P.C.X r) (Q.C.X r)) (b₄ : ∀ r, BinaryBicone (P'.C.X r) (Q'.C.X r))
    (c' : ∀ r, BinaryBicone ((P.sum Q b₃).C.X r) ((P'.sum Q' b₄).neg.C.X r)) :
    ((P.sum P'.neg b₁).sum (Q.sum Q'.neg b₂) c).HomotopyIsometry
      ((P.sum Q b₃).sum (P'.sum Q' b₄).neg c') := by
  refine .ofEq (LTheory.sumFst c ≫ LTheory.sumFst b₁ ≫ P.p ≫ LTheory.sumInl b₃ ≫ LTheory.sumInl c' +
      LTheory.sumFst c ≫ LTheory.sumSnd b₁ ≫ P'.p ≫ LTheory.sumInl b₄ ≫ LTheory.sumInr c' +
      LTheory.sumSnd c ≫ LTheory.sumFst b₂ ≫ Q.p ≫ LTheory.sumInr b₃ ≫ LTheory.sumInl c' +
      LTheory.sumSnd c ≫ LTheory.sumSnd b₂ ≫ Q'.p ≫ LTheory.sumInr b₄ ≫ LTheory.sumInr c')
    (LTheory.sumFst c' ≫ LTheory.sumFst b₃ ≫ P.p ≫ LTheory.sumInl b₁ ≫ LTheory.sumInl c +
      LTheory.sumSnd c' ≫ LTheory.sumFst b₄ ≫ P'.p ≫ LTheory.sumInr b₁ ≫ LTheory.sumInl c +
      LTheory.sumFst c' ≫ LTheory.sumSnd b₃ ≫ Q.p ≫ LTheory.sumInl b₂ ≫ LTheory.sumInr c +
      LTheory.sumSnd c' ≫ LTheory.sumSnd b₄ ≫ Q'.p ≫ LTheory.sumInr b₂ ≫ LTheory.sumInr c) ?_ ?_ ?_ ?_ ?_ <;>
    simp [add_comp, comp_add] <;> abel

end SymPoincare

section CobordismRel

open SymPoincare

protected abbrev bb (P Q : LTheory.SymPoincare J N) (r : ℤ) : BinaryBicone (P.C.X r) (Q.C.X r) :=
  BinaryBiproduct.bicone _ _

variable (hU : ∀ X Y : V, Nonempty (LTheory.UnitaryBicone J X Y))
include hU

theorem cobordant_iff {P Q : LTheory.SymPoincare J N} (b : ∀ r, BinaryBicone (P.C.X r) (Q.neg.C.X r)) :
    LTheory.Cobordant P Q ↔ LTheory.NullCobordant (P.sum Q.neg b) := by
  constructor
  · rintro ⟨u, hu⟩
    exact hu.of_isometry (SymPoincare.sumIsometry P Q.neg _ b)
  · intro h
    let u : ∀ r, LTheory.UnitaryBicone J (P.C.X r) (Q.C.X r) := fun r ↦ (hU _ _).some
    exact ⟨u, h.of_isometry (SymPoincare.sumIsometry P Q.neg b _)⟩

theorem cobordant_refl' (P : LTheory.SymPoincare J N) : LTheory.Cobordant P P :=
  (cobordant_iff hU (LTheory.bb P P.neg)).2 (nullCobordant_sum_neg_self P _)

theorem Cobordant.symm' {P Q : LTheory.SymPoincare J N} (h : LTheory.Cobordant P Q) : LTheory.Cobordant Q P :=
  (cobordant_iff hU (LTheory.bb Q P.neg)).2
    (((cobordant_iff hU (LTheory.bb P Q.neg)).1 h).neg.of_isometry (negSumSwap P Q _ _))

theorem Cobordant.trans' {P Q R : LTheory.SymPoincare J N} (h₁ : LTheory.Cobordant P Q) (h₂ : LTheory.Cobordant Q R) :
    LTheory.Cobordant P R := by
  have h₁' := (cobordant_iff hU (LTheory.bb P Q.neg)).1 h₁
  have h₂' := ((cobordant_iff hU (LTheory.bb Q R.neg)).1 h₂).of_isometry (sumComm Q R.neg _ (LTheory.bb _ _))
  have h₃ := (h₁'.sum h₂' (LTheory.bb _ _)).of_isometry
    (sumInterchange P Q.neg R.neg Q _ _ _ (LTheory.bb _ _) (LTheory.bb _ _) (LTheory.bb _ _))
  have h₄ : LTheory.NullCobordant (Q.neg.sum Q (LTheory.bb _ _)).neg :=
    (nullCobordant_sum_neg_self Q (LTheory.bb _ _)).of_isometry (negSumNeg Q (LTheory.bb _ _) (LTheory.bb _ _)).symm
  exact (cobordant_iff hU (LTheory.bb P R.neg)).2 (h₃.of_sum h₄)

theorem cobordant_equivalence : Equivalence (LTheory.Cobordant (J := J) (N := N)) :=
  ⟨cobordant_refl' hU, fun h ↦ h.symm' hU, fun h₁ h₂ ↦ h₁.trans' hU h₂⟩

end CobordismRel

namespace CobGroup

open SymPoincare

variable (A : LTheory.InvCat) (N : ℤ)

private def setoid : Setoid (LTheory.SymPoincare A.inv N) := ⟨LTheory.Cobordant, cobordant_equivalence A.unitary⟩

private def Cls : Type := Quotient (setoid A N)

variable {A N}

protected def mk (P : LTheory.SymPoincare A.inv N) : Cls A N := Quotient.mk (setoid A N) P

lemma mk_eq_mk {P Q : LTheory.SymPoincare A.inv N} : CobGroup.mk P = CobGroup.mk Q ↔ LTheory.Cobordant P Q := Quotient.eq

lemma add_compat {P P' Q Q' : LTheory.SymPoincare A.inv N} (h : LTheory.Cobordant P P') (h' : LTheory.Cobordant Q Q') :
    LTheory.Cobordant (P.sum Q (LTheory.bb P Q)) (P'.sum Q' (LTheory.bb P' Q')) :=
  (cobordant_iff A.unitary (LTheory.bb _ _)).2
    ((((cobordant_iff A.unitary (LTheory.bb P P'.neg)).1 h).sum
      ((cobordant_iff A.unitary (LTheory.bb Q Q'.neg)).1 h') (LTheory.bb _ _)).of_isometry
        (sumInterchangeNeg P Q P' Q' _ _ _ (LTheory.bb _ _) (LTheory.bb _ _) (LTheory.bb _ _)))

lemma neg_compat {P Q : LTheory.SymPoincare A.inv N} (h : LTheory.Cobordant P Q) : LTheory.Cobordant P.neg Q.neg :=
  (cobordant_iff A.unitary (LTheory.bb _ _)).2
    (((cobordant_iff A.unitary (LTheory.bb P Q.neg)).1 h).neg.of_isometry (negSum P Q.neg _ _))

protected instance : Zero (Cls A N) := ⟨CobGroup.mk LTheory.zeroP⟩

protected instance : Add (Cls A N) :=
  ⟨Quotient.map₂ (fun P Q ↦ P.sum Q (LTheory.bb P Q)) (fun _ _ h _ _ h' ↦ add_compat h h')⟩

protected instance : Neg (Cls A N) := ⟨Quotient.map LTheory.SymPoincare.neg (fun _ _ h ↦ neg_compat h)⟩

lemma mk_add (P Q : LTheory.SymPoincare A.inv N) : CobGroup.mk P + CobGroup.mk Q = CobGroup.mk (P.sum Q (LTheory.bb P Q)) := rfl

lemma mk_neg (P : LTheory.SymPoincare A.inv N) : -CobGroup.mk P = CobGroup.mk P.neg := rfl

lemma mk_eq_of_isometry {P Q : LTheory.SymPoincare A.inv N} (e : P.HomotopyIsometry Q) : CobGroup.mk P = CobGroup.mk Q :=
  Quotient.sound (e.cobordant fun _ ↦ (A.unitary _ _).some)

lemma mk_eq_zero {P : LTheory.SymPoincare A.inv N} (h : LTheory.NullCobordant P) : CobGroup.mk P = 0 :=
  Quotient.sound ((cobordant_iff A.unitary (LTheory.bb _ _)).2
    (h.of_isometry (sumZero P LTheory.zeroP.neg rfl _).symm))

protected instance : AddCommGroup (Cls A N) where
  add_assoc := by
    rintro ⟨P⟩ ⟨Q⟩ ⟨R⟩
    exact mk_eq_of_isometry (sumAssoc P Q R _ _ _ _)
  zero_add := by
    rintro ⟨P⟩
    exact mk_eq_of_isometry ((sumComm _ _ _ (LTheory.bb _ _)).trans (sumZero P LTheory.zeroP rfl _))
  add_zero := by
    rintro ⟨P⟩
    exact mk_eq_of_isometry (sumZero P LTheory.zeroP rfl _)
  add_comm := by
    rintro ⟨P⟩ ⟨Q⟩
    exact mk_eq_of_isometry (sumComm P Q _ _)
  neg_add_cancel := by
    rintro ⟨P⟩
    exact mk_eq_zero ((nullCobordant_sum_neg_self P (LTheory.bb _ _)).of_isometry (sumComm _ _ _ _))
  nsmul := nsmulRec
  zsmul := zsmulRec

end CobGroup

namespace Lconc

open CobGroup

variable {A : LTheory.InvCat} {N : ℤ}

private def toCob : LTheory.Lconc A N →+ Cls A N :=
  Lconc.lift CobGroup.mk (fun P Q _ ↦ mk_eq_of_isometry (P.sumIsometry Q _ (LTheory.bb P Q)))
    (fun _ hP ↦ mk_eq_zero hP)

@[simp]
lemma toCob_cls (P : LTheory.SymPoincare A.inv N) : toCob (Lconc.cls P) = CobGroup.mk P := lift_cls _ _ _ P

theorem cls_eq_cls_iff {P Q : LTheory.SymPoincare A.inv N} : Lconc.cls P = Lconc.cls Q ↔ LTheory.Cobordant P Q :=
  ⟨fun h ↦ mk_eq_mk.1 (by simpa using congrArg toCob h), cls_eq_of_cobordant⟩

theorem cls_eq_zero_iff {P : LTheory.SymPoincare A.inv N} : Lconc.cls P = 0 ↔ LTheory.NullCobordant P := by
  refine ⟨fun h ↦ ?_, cls_eq_zero⟩
  rw [← cls_eq_zero_of_p_eq_zero (P := LTheory.zeroP) rfl, cls_eq_cls_iff,
    cobordant_iff A.unitary (LTheory.bb _ _)] at h
  exact h.of_isometry (LTheory.SymPoincare.sumZero P LTheory.zeroP.neg rfl _)

private def equivCob : LTheory.Lconc A N ≃+ Cls A N :=
  AddEquiv.ofBijective toCob ⟨fun x y h ↦ by
    obtain ⟨P, rfl⟩ := cls_surjective x
    obtain ⟨Q, rfl⟩ := cls_surjective y
    simp only [toCob_cls] at h
    exact cls_eq_of_cobordant (mk_eq_mk.1 h), fun x ↦ by
    obtain ⟨P⟩ := x
    exact ⟨Lconc.cls P, toCob_cls P⟩⟩

end Lconc

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.UnionRelStatement
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

noncomputable section

protected def UnionRel (A : LTheory.InvCat) (N : ℤ) : Prop :=
  ∀ (Y Y' Z : LTheory.SymPair A.inv N) (hYZ : Z.bd = Y.bd.neg) (hY'Z : Z.bd = Y'.bd.neg)
    (hYY' : Y'.neg.bd = Y.bd.neg),
    LTheory.Lconc.cls (LTheory.SymPair.union Y Z hYZ) - LTheory.Lconc.cls (LTheory.SymPair.union Y' Z hY'Z) =
      LTheory.Lconc.cls (LTheory.SymPair.union Y Y'.neg hYY')

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H1_R1

def H1 : Prop := ∀ (A : OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.InvCat) (N : ℤ), OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.UnionRel A N

def H2 : Prop := (∀ (A : OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.InvCat) (N : ℤ), OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.UnionRel A N) → Nonempty OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.LowerLTheory

theorem main : H1 → H2 → OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1.H1 := fun h1 h2 ↦ h2 h1

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H1_R1
