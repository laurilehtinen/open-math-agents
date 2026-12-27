import OMAReductions.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.UniformSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.HeineCantor

-- Formalization of the Hilbert-Smith conjecture for p-adic actions on topological manifolds
-- Based on adbrw/HS_proof (commit b75523f0036bc857f31620ee18af970151036311, Apache-2.0 / MIT)


section -- HSFormal.LTheory.PointCategory
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.AsymptoticObject

open CategoryTheory Category Limits

noncomputable section

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  {π : ∀ i, G i →* H} {X : Type} [MulAction H X] [PseudoEMetricSpace X]
  {M N : HSFormal.AsymptoticObject π X} {s t : Set ℕ}

open scoped Classical

private abbrev idxProj (M : HSFormal.AsymptoticObject π X) (s : Set ℕ) : M ⟶ M := M.diagProj fun j _ ↦ j ∈ s

lemma idxProj_val (M : HSFormal.AsymptoticObject π X) (s : Set ℕ) (j : ℕ) :
    (M.idxProj s).1 j = if j ∈ s then 1 else 0 := by
  by_cases h : j ∈ s <;> simp [h]

lemma idxProj_comm (f : M ⟶ N) (s : Set ℕ) : M.idxProj s ≫ f = f ≫ N.idxProj s :=
  hom_ext fun j ↦ by by_cases h : j ∈ s <;> simp [h]

lemma idxProj_idemLE (M : HSFormal.AsymptoticObject π X) (h : s ⊆ t) :
    HSFormal.IdemLE (M.idxProj s) (M.idxProj t) :=
  M.diagProj_comp_diagProj _ _ fun _ _ hj ↦ h hj

lemma idxProj_add_compl (M : HSFormal.AsymptoticObject π X) (s : Set ℕ) :
    M.idxProj s + M.idxProj sᶜ = 𝟙 M :=
  hom_ext fun j ↦ by by_cases h : j ∈ s <;> simp [h]

lemma sum_idxProj (M : HSFormal.AsymptoticObject π X) (S : Finset ℕ) :
    ∑ i ∈ S, M.idxProj {i} = M.idxProj ↑S := by
  induction S using Finset.induction_on with
  | empty => exact hom_ext fun j ↦ by simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, ih]
    refine hom_ext fun j ↦ ?_
    rcases eq_or_ne j a with rfl | h
    · simp [ha]
    · simp [h]

private abbrev idxRestrict (M : HSFormal.AsymptoticObject π X) (s : Set ℕ) : HSFormal.AsymptoticObject π X :=
  M.restrict fun j _ ↦ j ∈ s

private abbrev idxEmb (M : HSFormal.AsymptoticObject π X) (s : Set ℕ) : AsymptoticObject.OrbitEmbedding (M.idxRestrict s) M :=
  M.restrictEmb _

lemma idxEmb_proj_incl (M : HSFormal.AsymptoticObject π X) (s : Set ℕ) :
    (M.idxEmb s).proj ≫ (M.idxEmb s).incl = M.idxProj s :=
  M.restrict_proj_incl _

omit [MulAction H X] [PseudoEMetricSpace X] [∀ i, Fintype (G i)] in
lemma idxRestrict_rank_le (M : HSFormal.AsymptoticObject π X) (s : Set ℕ) (j : ℕ) :
    (M.idxRestrict s).rank j ≤ M.rank j := by
  change Fintype.card {k : Fin (M.rank j) // j ∈ s} ≤ _
  exact (Fintype.card_subtype_le _).trans (Fintype.card_fin _).le

omit [MulAction H X] [PseudoEMetricSpace X] [∀ i, Fintype (G i)] in
lemma idxRestrict_rank_eq_zero (M : HSFormal.AsymptoticObject π X) {j : ℕ} (h : j ∉ s) :
    (M.idxRestrict s).rank j = 0 := by
  change Fintype.card {k : Fin (M.rank j) // j ∈ s} = 0
  exact Fintype.card_eq_zero_iff.mpr ⟨fun k ↦ h k.2⟩

lemma rank_eq_zero_of_idxProj (h : M.idxProj s = 𝟙 M) {j : ℕ} (hj : j ∉ s) : M.rank j = 0 := by
  by_contra hM
  have : Nonempty (Fin (M.rank j)) := ⟨⟨0, by omega⟩⟩
  have := congrArg (fun f : M ⟶ M ↦ f.1 j) h
  simp only [idxProj_val, hj, ite_false, id_val] at this
  exact one_ne_zero this.symm

lemma idxProj_eq_id (h : ∀ j ∉ s, M.rank j = 0) : M.idxProj s = 𝟙 M :=
  hom_ext fun j ↦ by
    by_cases hj : j ∈ s
    · simp [hj]
    · ext a; have := a.1.2; have := h j hj; omega

lemma idxEmb_incl_proj_eq_zero (M : HSFormal.AsymptoticObject π X) (h : Disjoint s t) :
    (M.idxEmb s).incl ≫ (M.idxEmb t).proj = 0 :=
  AsymptoticObject.OrbitEmbedding.incl_proj_eq_zero _ _ fun j k k' hk ↦ by
    have h₁ := (M.mem_range_restrictEmb (fun j _ ↦ j ∈ s) j _).mp ⟨k, rfl⟩
    have h₂ := (M.mem_range_restrictEmb (fun j _ ↦ j ∈ t) j _).mp ⟨k', hk.symm⟩
    exact h.ne_of_mem h₁ h₂ rfl

end

end HSFormal.AsymptoticObject

namespace HSFormal.LTheory

open CategoryTheory Category Limits HSFormal.Compression Filter

noncomputable section

namespace LowerLTheory

variable (𝕃 : LTheory.LowerLTheory) {A : LTheory.InvCat} (F : LTheory.KaroubiFiltration A) {n : ℤ}

lemma map_map {B C : LTheory.InvCat} (Φ : A ⟶ B) (Ψ : B ⟶ C) (x : 𝕃.L A n) :
    𝕃.map Ψ n (𝕃.map Φ n x) = 𝕃.map (Φ ≫ Ψ) n x := by
  rw [𝕃.map_comp]
  rfl

lemma bdry_eq_zero_of_injective (h : Function.Injective (𝕃.map F.incl n))
    (x : 𝕃.L F.quot (n + 1)) : 𝕃.bdry F n x = 0 :=
  h (by rw [incl_bdry, map_zero])

lemma proj_surjective_of_injective (h : Function.Injective (𝕃.map F.incl n)) :
    Function.Surjective (𝕃.map F.proj (n + 1)) :=
  fun x ↦ (𝕃.exact_Q F n x).mp (𝕃.bdry_eq_zero_of_injective F h x)

lemma proj_eq_proj_iff {y y' : 𝕃.L A n} :
    𝕃.map F.proj n y = 𝕃.map F.proj n y' ↔ y - y' ∈ (𝕃.map F.incl n).range := by
  rw [← sub_eq_zero, ← map_sub, 𝕃.exact_A F n]
  rfl

private def quotLift (h : Function.Injective (𝕃.map F.incl n)) {Q : Type*} [AddCommGroup Q]
    (c : 𝕃.L A (n + 1) →+ Q) (hc : ∀ x, c (𝕃.map F.incl (n + 1) x) = 0) :
    𝕃.L F.quot (n + 1) →+ Q :=
  (QuotientAddGroup.lift _ c fun y hy ↦ by
      obtain ⟨x, rfl⟩ := (𝕃.exact_A F (n + 1) y).mp hy
      exact hc x).comp
    (QuotientAddGroup.quotientKerEquivOfSurjective _
      (𝕃.proj_surjective_of_injective F h)).symm.toAddMonoidHom

@[simp]
lemma quotLift_proj (h : Function.Injective (𝕃.map F.incl n)) {Q : Type*} [AddCommGroup Q]
    (c : 𝕃.L A (n + 1) →+ Q) (hc : ∀ x, c (𝕃.map F.incl (n + 1) x) = 0) (y : 𝕃.L A (n + 1)) :
    𝕃.quotLift F h c hc (𝕃.map F.proj (n + 1) y) = c y := by
  have : (QuotientAddGroup.quotientKerEquivOfSurjective _
      (𝕃.proj_surjective_of_injective F h)).symm (𝕃.map F.proj (n + 1) y) = (y : _ ⧸ _) :=
    (AddEquiv.symm_apply_eq _).mpr rfl
  simp [quotLift, this]

end LowerLTheory

namespace FreeQG

open AsymptoticObject

variable {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)] {M N : LTheory.prodFreeQG G}
  {s t : Set ℕ}

private abbrev res (M : LTheory.prodFreeQG G) (s : Set ℕ) : LTheory.prodFreeQG G := M.idxRestrict s

protected def inc (M : LTheory.prodFreeQG G) (s : Set ℕ) : res M s ⟶ M := (M.idxEmb s).incl

protected def prj (M : LTheory.prodFreeQG G) (s : Set ℕ) : M ⟶ res M s := (M.idxEmb s).proj

protected def idem (M : LTheory.prodFreeQG G) (s : Set ℕ) : M ⟶ M := M.idxProj s

open scoped Classical in
lemma idem_val (M : LTheory.prodFreeQG G) (s : Set ℕ) (j : ℕ) :
    (FreeQG.idem M s).1 j = if j ∈ s then 1 else 0 :=
  idxProj_val M s j

@[simp]
lemma inc_prj : FreeQG.inc M s ≫ FreeQG.prj M s = 𝟙 _ := AsymptoticObject.OrbitEmbedding.incl_proj _

@[simp] lemma inc_prj_assoc : ∀ {G : ℕ → Type} [(i : ℕ) → Group (G i)] [(i : ℕ) → Fintype (G i)] {M : (HSFormal.LTheory.prodFreeQG G).carrier} {s : Set ℕ} {Z : (HSFormal.LTheory.prodFreeQG G).carrier} (h : HSFormal.LTheory.FreeQG.res M s ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.FreeQG.inc M s) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.FreeQG.prj M s) h) = h := by
  intro _p0 _p1 _p2 _p3 _p4 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.FreeQG.inc_prj _p0 _p1 _p2 _p3 _p4) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma prj_inc : FreeQG.prj M s ≫ FreeQG.inc M s = FreeQG.idem M s := idxEmb_proj_incl M s

@[simp] lemma prj_inc_assoc : ∀ {G : ℕ → Type} [(i : ℕ) → Group (G i)] [(i : ℕ) → Fintype (G i)] {M : (HSFormal.LTheory.prodFreeQG G).carrier} {s : Set ℕ} {Z : (HSFormal.LTheory.prodFreeQG G).carrier} (h : M ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.FreeQG.prj M s) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.FreeQG.inc M s) h) = CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.FreeQG.idem M s) h := by
  intro _p0 _p1 _p2 _p3 _p4 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.FreeQG.prj_inc _p0 _p1 _p2 _p3 _p4) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma idem_comm (f : M ⟶ N) (s : Set ℕ) : FreeQG.idem M s ≫ f = f ≫ FreeQG.idem N s := idxProj_comm f s

lemma idem_comm_assoc : ∀ {G : ℕ → Type} [(i : ℕ) → Group (G i)] [(i : ℕ) → Fintype (G i)] {M N : (HSFormal.LTheory.prodFreeQG G).carrier} (f : M ⟶ N) (s : Set ℕ) {Z : (HSFormal.LTheory.prodFreeQG G).carrier} (h : N ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.FreeQG.idem M s) (CategoryTheory.CategoryStruct.comp f h) = CategoryTheory.CategoryStruct.comp f (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.FreeQG.idem N s) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.FreeQG.idem_comm _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp] lemma star_inc : (LTheory.prodFreeQG G).inv.star (FreeQG.inc M s) = FreeQG.prj M s := rfl

@[simp] lemma star_prj : (LTheory.prodFreeQG G).inv.star (FreeQG.prj M s) = FreeQG.inc M s :=
  AsymptoticObject.OrbitEmbedding.transpose_proj _

@[simp]
lemma inc_idem : FreeQG.inc M s ≫ FreeQG.idem M s = FreeQG.inc M s := by rw [← prj_inc, inc_prj_assoc]

@[simp] lemma inc_idem_assoc : ∀ {G : ℕ → Type} [(i : ℕ) → Group (G i)] [(i : ℕ) → Fintype (G i)] {M : (HSFormal.LTheory.prodFreeQG G).carrier} {s : Set ℕ} {Z : (HSFormal.LTheory.prodFreeQG G).carrier} (h : M ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.FreeQG.inc M s) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.FreeQG.idem M s) h) = CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.FreeQG.inc M s) h := by
  intro _p0 _p1 _p2 _p3 _p4 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.FreeQG.inc_idem _p0 _p1 _p2 _p3 _p4) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma idem_prj : FreeQG.idem M s ≫ FreeQG.prj M s = FreeQG.prj M s := by rw [← prj_inc, assoc, inc_prj, comp_id]

lemma idem_idemLE (h : s ⊆ t) : HSFormal.IdemLE (FreeQG.idem M s) (FreeQG.idem M t) := idxProj_idemLE M h

lemma idem_add_compl : FreeQG.idem M s + FreeQG.idem M sᶜ = 𝟙 M := idxProj_add_compl M s

lemma idem_eq_id (h : ∀ j ∉ s, M.rank j = 0) : FreeQG.idem M s = 𝟙 M := idxProj_eq_id h

lemma rank_eq_zero_of_idem (h : FreeQG.idem M s = 𝟙 M) {j : ℕ} (hj : j ∉ s) : M.rank j = 0 :=
  rank_eq_zero_of_idxProj h hj

lemma inc_prj_eq_zero (h : Disjoint s t) : FreeQG.inc M s ≫ FreeQG.prj M t = 0 :=
  idxEmb_incl_proj_eq_zero M h

lemma sum_idem (S : Finset ℕ) : ∑ i ∈ S, FreeQG.idem M {i} = FreeQG.idem M ↑S := sum_idxProj M S

private def splitting (M : LTheory.prodFreeQG G) (s : Set ℕ) : HSFormal.Splitting M where
  E := res M s
  U := res M sᶜ
  ιE := FreeQG.inc M s
  πE := FreeQG.prj M s
  ιU := FreeQG.inc M sᶜ
  πU := FreeQG.prj M sᶜ
  ιE_πE := inc_prj
  ιU_πU := inc_prj
  ιE_πU := inc_prj_eq_zero disjoint_compl_right
  ιU_πE := inc_prj_eq_zero disjoint_compl_left
  total := by rw [prj_inc, prj_inc, idem_add_compl]

@[simp] lemma splitting_idem : (splitting M s).idem = FreeQG.idem M s := prj_inc

end FreeQG

section FinSupp

open AsymptoticObject FreeQG

variable {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]

lemma finSuppIn_iff_eventually {M : LTheory.prodFreeQG G} :
    LTheory.finSuppIn G Set.univ M ↔ ∃ m, ∀ j, m ≤ j → M.rank j = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨m, hm⟩ ↦ ⟨(Set.finite_Iio m).subset fun j hj ↦ ?_, fun _ h ↦
    absurd (Set.mem_univ _) h⟩⟩
  · obtain ⟨m, hm⟩ := h.1.bddAbove
    exact ⟨m + 1, fun j hj ↦ by_contra fun h' ↦ by have := hm h'; omega⟩
  · by_contra h'
    exact hj (hm j (not_lt.mp h'))

lemma finSuppIn_res (M : LTheory.prodFreeQG G) (m : ℕ) : LTheory.finSuppIn G Set.univ (res M (Set.Iio m)) :=
  finSuppIn_iff_eventually.mpr ⟨m, fun _ hj ↦ idxRestrict_rank_eq_zero M (by simpa using hj)⟩

variable (G) in

private def finSuppFiltration : LTheory.KaroubiFiltration (LTheory.prodFreeQG G) where
  U := LTheory.finSuppIn G Set.univ
  filt :=
    { splittings M := Set.range fun m : ℕ ↦ splitting M (Set.Iio m)
      mem := by
        rintro M _ ⟨m, rfl⟩
        exact finSuppIn_res M m
      nonempty M := ⟨_, 0, rfl⟩
      directed := by
        rintro M _ ⟨m, rfl⟩ _ ⟨m', rfl⟩
        refine ⟨_, ⟨max m m', rfl⟩, ?_, ?_⟩ <;> rw [splitting_idem, splitting_idem]
        · exact idem_idemLE (Set.Iio_subset_Iio (le_max_left _ _))
        · exact idem_idemLE (Set.Iio_subset_Iio (le_max_right _ _))
      factor_to := by
        intro V M hV f
        obtain ⟨m, hm⟩ := finSuppIn_iff_eventually.mp hV
        refine ⟨_, ⟨m, rfl⟩, f ≫ FreeQG.prj M (Set.Iio m), ?_⟩
        change f = (f ≫ FreeQG.prj M _) ≫ FreeQG.inc M _
        rw [assoc, prj_inc, ← idem_comm, idem_eq_id fun j hj ↦ hm j (by simpa using hj), id_comp]
      factor_from := by
        intro M V hV f
        obtain ⟨m, hm⟩ := finSuppIn_iff_eventually.mp hV
        refine ⟨_, ⟨m, rfl⟩, FreeQG.inc M (Set.Iio m) ≫ f, ?_⟩
        change f = FreeQG.prj M _ ≫ FreeQG.inc M _ ≫ f
        rw [prj_inc_assoc, idem_comm, idem_eq_id fun j hj ↦ hm j (by simpa using hj), comp_id]
      sum := by
        intro M M' b hb
        have key (s t : Set ℕ) : b.fst ≫ (splitting M s).idem ≫ b.inl +
            b.snd ≫ (splitting M' t).idem ≫ b.inr =
              FreeQG.idem b.pt s ≫ b.fst ≫ b.inl + FreeQG.idem b.pt t ≫ b.snd ≫ b.inr := by
          rw [splitting_idem, splitting_idem, ← idem_comm_assoc b.fst, ← idem_comm_assoc b.snd]
        have htot := IsBilimit.binary_total hb
        constructor
        · rintro _ ⟨m, rfl⟩
          refine ⟨_, ⟨m, rfl⟩, _, ⟨m, rfl⟩, ?_⟩
          rw [key, ← Preadditive.comp_add, htot, comp_id, splitting_idem]
          exact idem_idemLE le_rfl
        · rintro _ ⟨m, rfl⟩ _ ⟨m', rfl⟩
          refine ⟨_, ⟨max m m', rfl⟩, ?_⟩
          rw [key, splitting_idem]
          have h₁ := idem_idemLE (M := b.pt) (Set.Iio_subset_Iio (le_max_left m m'))
          have h₂ := idem_idemLE (M := b.pt) (Set.Iio_subset_Iio (le_max_right m m'))
          constructor
          · rw [Preadditive.add_comp, assoc, assoc, assoc, assoc, ← idem_comm b.inl,
              ← idem_comm b.inr, ← idem_comm_assoc b.fst, ← idem_comm_assoc b.snd,
              reassoc_of% h₁.1, reassoc_of% h₂.1]
          · rw [Preadditive.comp_add, reassoc_of% h₁.2, reassoc_of% h₂.2] }
  star_ιE := by rintro M _ ⟨m, rfl⟩; exact star_inc
  star_ιU := by rintro M _ ⟨m, rfl⟩; exact star_inc

lemma finSuppFiltration_sub : (finSuppFiltration G).sub = LTheory.finSuppFreeQG G Set.univ := rfl

end FinSupp

section Point

open AsymptoticObject AsymptoticCategory FreeQG

variable {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  {H : Type*} [Group H] {H' : Type*} [Group H']

lemma prop_punit {A B : Type*} (u : Matrix B A ℚ) (s : A → PUnit) (t : B → PUnit) :
    HSFormal.prop u s t = 0 :=
  le_antisymm (prop_le_iff.mpr fun _ _ _ ↦ by simp) bot_le

variable (π : ∀ i, G i →* H) (π' : ∀ i, G i →* H')

private def pointChangeFunctor : HSFormal.AsymptoticObject π PUnit.{1} ⥤ HSFormal.AsymptoticObject π' PUnit.{1} where
  obj M := ⟨M.rank, M.label⟩
  map f := ⟨f.1, ⟨HSFormal.AsymptoticObject.equivariant f,
    tendsto_zero_of_forall_eq_zero fun _ ↦ prop_punit _ _ _⟩⟩

@[simp] lemma pointChangeFunctor_obj_label.{_lu0, _lu1} : ∀ {G : ℕ → Type} [(i : ℕ) → Group.{0} (G i)] [(i : ℕ) → Fintype.{0} (G i)] {H : Type _lu0} [Group.{_lu0} H] {H' : Type _lu1} [Group.{_lu1} H'] (π : (i : ℕ) → MonoidHom.{0, _lu0} (G i) H) (π' : (i : ℕ) → MonoidHom.{0, _lu1} (G i) H') (M : HSFormal.AsymptoticObject.{0, _lu0} π PUnit.{1}) (i : ℕ) (a : Fin (HSFormal.AsymptoticObject.rank.{0, _lu0} M i)), Eq.{1} (HSFormal.AsymptoticObject.label.{0, _lu1} (CategoryTheory.Functor.obj.{0, 0, 0, 0} (HSFormal.LTheory.pointChangeFunctor.{_lu0, _lu1} π π') M) i a) (HSFormal.AsymptoticObject.label.{0, _lu0} M i a) := by intros; rfl
@[simp] lemma pointChangeFunctor_obj_rank.{_lu0, _lu1} : ∀ {G : ℕ → Type} [(i : ℕ) → Group.{0} (G i)] [(i : ℕ) → Fintype.{0} (G i)] {H : Type _lu0} [Group.{_lu0} H] {H' : Type _lu1} [Group.{_lu1} H'] (π : (i : ℕ) → MonoidHom.{0, _lu0} (G i) H) (π' : (i : ℕ) → MonoidHom.{0, _lu1} (G i) H') (M : HSFormal.AsymptoticObject.{0, _lu0} π PUnit.{1}) (a : ℕ), Eq.{1} (HSFormal.AsymptoticObject.rank.{0, _lu1} (CategoryTheory.Functor.obj.{0, 0, 0, 0} (HSFormal.LTheory.pointChangeFunctor.{_lu0, _lu1} π π') M) a) (HSFormal.AsymptoticObject.rank.{0, _lu0} M a) := by intros; rfl
lemma factorsThrough_finSupp_iff {M N : LTheory.prodFreeQG G} (f : M ⟶ N) :
    LTheory.FactorsThrough (LTheory.finSuppIn G Set.univ) f ↔ ∀ᶠ j in atTop, f.1 j = 0 := by
  constructor
  · rintro ⟨W, hW, u, v, rfl⟩
    obtain ⟨m, hm⟩ := finSuppIn_iff_eventually.mp hW
    exact eventually_atTop.mpr ⟨m, fun j hj ↦ by
      erw [HSFormal.AsymptoticObject.comp_val]; exact mul_eq_zero_of_rank (hm j hj) _ _⟩
  · intro h
    obtain ⟨m, hm⟩ := eventually_atTop.mp h
    have : f = (f ≫ FreeQG.prj N (Set.Iio m)) ≫ FreeQG.inc N (Set.Iio m) := by
      rw [assoc, prj_inc]
      refine HSFormal.AsymptoticObject.hom_ext fun j ↦ ?_
      erw [HSFormal.AsymptoticObject.comp_val, idem_val]
      by_cases hj : j < m
      · simp [hj]
      · simp [hj, hm j (not_lt.mp hj)]
    rw [this]
    exact LTheory.FactorsThrough.of_mem (finSuppIn_res N m) _ _

lemma factorRel_finSupp_iff {M N : LTheory.prodFreeQG G} (f g : M ⟶ N) :
    LTheory.factorRel (LTheory.finSuppIn G Set.univ) f g ↔ ∀ᶠ j in atTop, f.1 j = g.1 j := by
  refine (factorsThrough_finSupp_iff _).trans (eventually_congr (.of_forall fun j ↦ ?_))
  erw [HSFormal.AsymptoticObject.sub_val, sub_eq_zero]

variable (G) in

private def pointIso : (finSuppFiltration G).quot ≅ LTheory.asymptoticInvCat π PUnit where
  hom :=
    { F := CategoryTheory.Quotient.lift _ (pointChangeFunctor _ π ⋙ AsymptoticCategory.functor) fun _ _ f g h ↦
        (functor_map_eq_iff _ _).mpr ((factorRel_finSupp_iff f g).mp h)
      additive := ⟨by rintro _ _ ⟨f⟩ ⟨g⟩; rfl⟩
      map_star := by rintro _ _ ⟨f⟩; rfl }
  inv :=
    { F := CategoryTheory.Quotient.lift _ (pointChangeFunctor π (fun i ↦ (1 : G i →* Unit)) ⋙
          Quotient.functor (LTheory.factorRel (LTheory.finSuppIn G Set.univ))) fun _ _ f g h ↦
        (quot_map_eq_iff _ _).mpr ((factorRel_finSupp_iff _ _).mpr h)
      additive := ⟨by rintro _ _ ⟨f⟩ ⟨g⟩; rfl⟩
      map_star := by rintro _ _ ⟨f⟩; rfl }
  hom_inv_id := LTheory.InvCat.hom_ext (Quotient.lift_unique' _ _ _ rfl)
  inv_hom_id := LTheory.InvCat.hom_ext (Quotient.lift_unique' _ _ _ rfl)

variable (G) in

protected def toPoint : LTheory.prodFreeQG G ⟶ LTheory.asymptoticInvCat π PUnit :=
  (finSuppFiltration G).proj ≫ (pointIso G π).hom

lemma toPoint_map {M N : LTheory.prodFreeQG G} (f : M ⟶ N) :
    (LTheory.toPoint G π).F.map f = AsymptoticCategory.functor.map ((pointChangeFunctor _ π).map f) := rfl

private def pointChange : LTheory.asymptoticInvCat π PUnit ⟶ LTheory.asymptoticInvCat π' PUnit :=
  (pointIso G π).inv ≫ (pointIso G π').hom

lemma toPoint_pointChange : LTheory.toPoint G π ≫ pointChange π π' = LTheory.toPoint G π' := by
  simp [LTheory.toPoint, pointChange]

end Point

namespace Lconc

variable {A : LTheory.InvCat} {N : ℤ}

lemma cls_eq_sum_map {ι : Type*} (s : Finset ι) {Φ : ι → (A ⟶ A)}
    (inc : ∀ i, (Φ i).F ⟶ (𝟙 A : A ⟶ A).F)
    (hself : ∀ i X, (inc i).app X ≫ A.inv.star ((inc i).app X) = 𝟙 _)
    (hne : ∀ i j, i ≠ j → ∀ X, (inc i).app X ≫ A.inv.star ((inc j).app X) = 0)
    (P : LTheory.SymPoincare A.inv N)
    (htot : ∀ r, P.p.f r ≫ ∑ i ∈ s, A.inv.star ((inc i).app (P.C.X r)) ≫ (inc i).app (P.C.X r) =
      P.p.f r) :
    Lconc.cls P = ∑ i ∈ s, Lconc.map (Φ i) (Lconc.cls P) := by
  classical
  have he i := isReducing_retractIdem P (hself i)
  have horth : ∀ i j, i ≠ j → LTheory.retractIdem (inc i) P ≫ LTheory.retractIdem (inc j) P = 0 :=
    fun i j hij ↦ by
      ext r
      change (A.inv.star ((inc i).app (P.C.X r)) ≫ (inc i).app (P.C.X r)) ≫
          A.inv.star ((inc j).app (P.C.X r)) ≫ (inc j).app (P.C.X r) = 0
      rw [assoc, ← assoc ((inc i).app (P.C.X r)), hne i j hij (P.C.X r), zero_comp, comp_zero]
  have hsum : (P.map (𝟙 A : A ⟶ A)).p ≫ ∑ i ∈ s, LTheory.retractIdem (inc i) P =
      (P.map (𝟙 A : A ⟶ A)).p := by
    ext r : 1
    rw [HomologicalComplex.comp_f, hom_sum_f]
    exact htot r
  change Lconc.cls (P.map (𝟙 A : A ⟶ A)) = _
  rw [← cls_cut_of_eq _ (LTheory.SymPoincare.IsReducing.sum s he horth) hsum, cls_cut_sum _ _ _ he horth]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_cls, map_retract _ (hself i) P]

end Lconc

section Coord

open AsymptoticObject FreeQG

variable {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)] {n : ℤ}

lemma finSuppIn_res_singleton (M : LTheory.prodFreeQG G) (i : ℕ) : LTheory.finSuppIn G {i} (res M {i}) :=
  ⟨(Set.finite_singleton i).subset fun _ hj ↦ by_contra fun h ↦ hj (idxRestrict_rank_eq_zero M h),
    fun _ hj ↦ idxRestrict_rank_eq_zero M hj⟩

variable (G) in

protected def evalQG (i : ℕ) : LTheory.prodFreeQG G ⟶ LTheory.finSuppFreeQG G {i} where
  F :=
    { obj M := ⟨res M {i}, finSuppIn_res_singleton M i⟩
      map {M N} f := ObjectProperty.homMk (FreeQG.inc M {i} ≫ f ≫ FreeQG.prj N {i})
      map_id M := ObjectProperty.hom_ext _ <| by
        change FreeQG.inc M {i} ≫ 𝟙 M ≫ FreeQG.prj M {i} = 𝟙 _
        simp
      map_comp {M N P} f g := ObjectProperty.hom_ext _ <| by
        change FreeQG.inc M {i} ≫ (f ≫ g) ≫ FreeQG.prj P {i} =
          (FreeQG.inc M {i} ≫ f ≫ FreeQG.prj N {i}) ≫ FreeQG.inc N {i} ≫ g ≫ FreeQG.prj P {i}
        rw [assoc, assoc, assoc, prj_inc_assoc, idem_comm_assoc, idem_prj] }
  additive := ⟨fun {M N f g} ↦ ObjectProperty.hom_ext _ <| by
    change FreeQG.inc M {i} ≫ (f + g) ≫ FreeQG.prj N {i} = FreeQG.inc M {i} ≫ f ≫ FreeQG.prj N {i} + FreeQG.inc M {i} ≫ g ≫ FreeQG.prj N {i}
    simp⟩
  map_star f := ObjectProperty.hom_ext _ (by
    change FreeQG.inc _ _ ≫ (LTheory.prodFreeQG G).inv.star f ≫ FreeQG.prj _ _ =
      (LTheory.prodFreeQG G).inv.star (FreeQG.inc _ _ ≫ f ≫ FreeQG.prj _ _)
    simp [(LTheory.prodFreeQG G).inv.star_comp])

@[simp] lemma evalQG_obj (i : ℕ) (M : LTheory.prodFreeQG G) : ((LTheory.evalQG G i).F.obj M).obj = res M {i} := rfl

@[simp] lemma evalQG_map_hom (i : ℕ) {M N : LTheory.prodFreeQG G} (f : M ⟶ N) :
    ((LTheory.evalQG G i).F.map f).hom = FreeQG.inc M {i} ≫ f ≫ FreeQG.prj N {i} := rfl

variable (G) in

private def finSuppIncl {T T' : Set ℕ} (h : T ⊆ T') : LTheory.finSuppFreeQG G T ⟶ LTheory.finSuppFreeQG G T' where
  F := (LTheory.finSuppIn G T').lift (LTheory.finSuppIn G T).ι fun X ↦ ⟨X.2.1, fun j hj ↦ X.2.2 j fun h' ↦ hj (h h')⟩
  additive := ⟨ObjectProperty.hom_ext _ rfl⟩
  map_star _ := ObjectProperty.hom_ext _ rfl

private abbrev coordEndo (i : ℕ) : LTheory.finSuppFreeQG G Set.univ ⟶ LTheory.finSuppFreeQG G Set.univ :=
  ((finSuppFiltration G).incl ≫ LTheory.evalQG G i) ≫ finSuppIncl G (Set.subset_univ _)

private def coordInc (i : ℕ) :
    (coordEndo (G := G) i).F ⟶ (𝟙 (LTheory.finSuppFreeQG G Set.univ) : _ ⟶ _).F where
  app M := ObjectProperty.homMk (FreeQG.inc M.obj {i})
  naturality M N f := ObjectProperty.hom_ext _ <| by
    change (FreeQG.inc M.obj {i} ≫ f.hom ≫ FreeQG.prj N.obj {i}) ≫ FreeQG.inc N.obj {i} = FreeQG.inc M.obj {i} ≫ f.hom
    rw [assoc, assoc, prj_inc, ← idem_comm, inc_idem_assoc]

lemma exists_finset_support (P : LTheory.SymPoincare (LTheory.finSuppFreeQG G Set.univ).inv n) :
    ∃ s : Finset ℕ, ∀ r, P.p.f r = 0 ∨ ∀ j ∉ s, (P.C.X r).obj.rank j = 0 := by
  classical
  refine ⟨(Finset.Icc 0 n).biUnion fun r ↦ (P.C.X r).property.1.toFinset, fun r ↦ ?_⟩
  by_cases hr : r ∈ Finset.Icc 0 n
  · exact Or.inr fun j hj ↦ by_contra fun h ↦ hj (Finset.mem_biUnion.mpr ⟨r, hr, by simpa using h⟩)
  · exact Or.inl (P.support r (by simp at hr; omega))

lemma Lconc.cls_eq_sum_coordEndo (P : LTheory.SymPoincare (LTheory.finSuppFreeQG G Set.univ).inv n)
    (s : Finset ℕ) (hs : ∀ r, P.p.f r = 0 ∨ ∀ j ∉ s, (P.C.X r).obj.rank j = 0) :
    LTheory.Lconc.cls P = ∑ i ∈ s, LTheory.Lconc.map (coordEndo i) (LTheory.Lconc.cls P) := by
  refine LTheory.Lconc.cls_eq_sum_map s coordInc (fun i X ↦ ObjectProperty.hom_ext _ inc_prj)
    (fun i j hij X ↦ ObjectProperty.hom_ext _ (inc_prj_eq_zero (by simpa using hij))) P
    fun r ↦ ?_
  rcases hs r with h | h
  · rw [h, zero_comp]; rfl
  · have : ∑ i ∈ s, (LTheory.finSuppFreeQG G Set.univ).inv.star ((coordInc i).app (P.C.X r)) ≫
        (coordInc i).app (P.C.X r) = 𝟙 _ := ObjectProperty.hom_ext _ <| by
      erw [← ObjectProperty.ι_map, Functor.map_sum]
      change ∑ i ∈ s, FreeQG.prj _ {i} ≫ FreeQG.inc _ {i} = 𝟙 _
      simp only [prj_inc]
      rw [sum_idem]
      exact idem_eq_id fun j hj ↦ h j (by simpa using hj)
    erw [this]
    exact comp_id _

theorem Lconc.eq_zero_of_map_evalQG {y : LTheory.Lconc (LTheory.finSuppFreeQG G Set.univ) n}
    (h : ∀ i, LTheory.Lconc.map ((finSuppFiltration G).incl ≫ LTheory.evalQG G i) y = 0) : y = 0 := by
  obtain ⟨P, rfl⟩ := LTheory.Lconc.cls_surjective y
  obtain ⟨s, hs⟩ := exists_finset_support P
  rw [LTheory.Lconc.cls_eq_sum_coordEndo P s hs]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [LTheory.Lconc.map_comp, AddMonoidHom.comp_apply]
  exact (congrArg _ (h i)).trans (map_zero _)

theorem Lconc.eventually_map_evalQG (y : LTheory.Lconc (LTheory.finSuppFreeQG G Set.univ) n) :
    ∀ᶠ i in atTop, LTheory.Lconc.map ((finSuppFiltration G).incl ≫ LTheory.evalQG G i) y = 0 := by
  obtain ⟨P, rfl⟩ := LTheory.Lconc.cls_surjective y
  obtain ⟨s, hs⟩ := exists_finset_support P
  refine eventually_atTop.mpr ⟨s.sup id + 1, fun i hi ↦ ?_⟩
  have hi' : i ∉ s := fun h ↦ by have := Finset.le_sup (f := id) h; simp at this; omega
  erw [LTheory.Lconc.map_cls]
  refine LTheory.Lconc.cls_eq_zero_of_p_eq_zero (HomologicalComplex.hom_ext _ _ fun r ↦ ?_)
  rcases hs r with h | h
  · change ((finSuppFiltration G).incl ≫ LTheory.evalQG G i).F.map (P.p.f r) = 0
    erw [h, Functor.map_zero]
  · refine ObjectProperty.hom_ext _ (HSFormal.AsymptoticObject.hom_ext fun j ↦ ?_)
    ext a b
    have h₁ : (a.1 : ℕ) < (res (P.C.X r).obj {i}).rank j := a.1.2
    have h₂ : (res (P.C.X r).obj {i}).rank j = 0 := by
      by_cases hj : j = i
      · subst hj; exact Nat.le_zero.mp ((idxRestrict_rank_le _ _ _).trans (h j hi').le)
      · exact idxRestrict_rank_eq_zero _ hj
    omega

end Coord

section Indexwise

open AsymptoticObject FreeQG

variable {G G' : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)] [∀ i, Group (G' i)]
  [∀ i, Fintype (G' i)]

private def IsIndexwise (Φ : LTheory.prodFreeQG G ⟶ LTheory.prodFreeQG G') : Prop :=
  ∀ (M : LTheory.prodFreeQG G) (s : Set ℕ), Φ.F.map (FreeQG.idem M s) = FreeQG.idem (Φ.F.obj M) s

namespace IsIndexwise

variable {Φ : LTheory.prodFreeQG G ⟶ LTheory.prodFreeQG G'} (hΦ : IsIndexwise Φ)
include hΦ

lemma map_finSuppIn {T : Set ℕ} {M : LTheory.prodFreeQG G} (hM : LTheory.finSuppIn G T M) :
    LTheory.finSuppIn G' T (Φ.F.obj M) := by
  have h : FreeQG.idem (Φ.F.obj M) {j | M.rank j ≠ 0} = 𝟙 _ := by
    rw [← hΦ, idem_eq_id fun j hj ↦ by simpa using hj, Φ.F.map_id]
  exact ⟨hM.1.subset fun j hj ↦ by_contra fun h' ↦ hj (rank_eq_zero_of_idem h h'),
    fun j hj ↦ rank_eq_zero_of_idem h fun h' ↦ h' (hM.2 j hj)⟩

protected def restrict (T : Set ℕ) : LTheory.finSuppFreeQG G T ⟶ LTheory.finSuppFreeQG G' T where
  F := (LTheory.finSuppIn G' T).lift ((LTheory.finSuppIn G T).ι ⋙ Φ.F) fun X ↦ hΦ.map_finSuppIn X.2
  additive := { map_add := ObjectProperty.hom_ext _ Φ.F.map_add }
  map_star f := ObjectProperty.hom_ext _ (Φ.map_star f.hom)

private def evalIso (i : ℕ) : LTheory.InvCat.UnitaryIso (Φ ≫ LTheory.evalQG G' i) (LTheory.evalQG G i ≫ hΦ.restrict {i}) where
  iso := NatIso.ofComponents (fun M ↦
    { hom := ObjectProperty.homMk (FreeQG.inc (Φ.F.obj M) {i} ≫ Φ.F.map (FreeQG.prj M {i}))
      inv := ObjectProperty.homMk (Φ.F.map (FreeQG.inc M {i}) ≫ FreeQG.prj (Φ.F.obj M) {i})
      hom_inv_id := ObjectProperty.hom_ext _ <| by
        change (FreeQG.inc _ _ ≫ Φ.F.map (FreeQG.prj M {i})) ≫ Φ.F.map (FreeQG.inc M {i}) ≫ FreeQG.prj _ _ = 𝟙 _
        rw [assoc, ← Φ.F.map_comp_assoc, prj_inc, hΦ, idem_prj, inc_prj]
      inv_hom_id := ObjectProperty.hom_ext _ <| by
        change (Φ.F.map (FreeQG.inc M {i}) ≫ FreeQG.prj _ _) ≫ FreeQG.inc _ _ ≫ Φ.F.map (FreeQG.prj M {i}) = 𝟙 _
        rw [assoc, prj_inc_assoc, ← hΦ, ← Φ.F.map_comp, ← Φ.F.map_comp, idem_prj, inc_prj,
          Φ.F.map_id] }) fun {M N} f ↦ ObjectProperty.hom_ext _ <| by
    change (FreeQG.inc _ _ ≫ Φ.F.map f ≫ FreeQG.prj _ _) ≫ FreeQG.inc _ _ ≫ Φ.F.map (FreeQG.prj N {i}) =
      (FreeQG.inc _ _ ≫ Φ.F.map (FreeQG.prj M {i})) ≫ Φ.F.map (FreeQG.inc M {i} ≫ f ≫ FreeQG.prj N {i})
    simp only [Functor.map_comp, assoc, prj_inc_assoc]
    rw [← Φ.F.map_comp_assoc (FreeQG.prj M {i}), prj_inc, hΦ, idem_comm_assoc]
  star_hom M := ObjectProperty.hom_ext _ <| by
    change (LTheory.prodFreeQG G').inv.star (FreeQG.inc _ _ ≫ Φ.F.map (FreeQG.prj M {i})) =
      Φ.F.map (FreeQG.inc M {i}) ≫ FreeQG.prj _ _
    rw [(LTheory.prodFreeQG G').inv.star_comp, ← Φ.map_star, star_prj, star_inc]

end IsIndexwise

variable (G) in

private def forgetQG : LTheory.prodFreeQG G ⟶ LTheory.prodFreeQG fun _ : ℕ ↦ Unit where
  F := HSFormal.AsymptoticObject.forgetFunctor _ PUnit
  additive := AsymptoticObject.forgetFunctor_additive
  map_star := forgetHom_transpose

lemma isIndexwise_forgetQG : IsIndexwise (forgetQG G) := fun M s ↦
  HSFormal.AsymptoticObject.hom_ext fun j ↦ by
    change (AsymptoticObject.forgetHom (FreeQG.idem M s)).1 j = (FreeQG.idem (AsymptoticObject.forgetObj M) s).1 j
    erw [forgetHom_val, idem_val, idem_val]
    split_ifs
    · convert Matrix.submatrix_one_equiv _
    · simp

lemma toPoint_forget {H : Type*} [Group H] (π : ∀ i, G i →* H) :
    LTheory.toPoint G π ≫ (HSFormal.AsymptoticCategory.forgetInv : LTheory.asymptoticInvCat π PUnit ⟶ _) =
      forgetQG G ≫ LTheory.toPoint _ (HSFormal.scalarHom H) :=
  rfl

end Indexwise

private def tailSubgroup (M : ℕ → Type*) [∀ i, AddCommGroup (M i)] : AddSubgroup (∀ i, M i) where
  carrier := {x | ∀ᶠ i in atTop, x i = 0}
  add_mem' hx hy := (hx.and hy).mono fun i h ↦ by simp [h.1, h.2]
  zero_mem' := .of_forall fun _ ↦ rfl
  neg_mem' hx := hx.mono fun i h ↦ by simp [h]

protected abbrev Tail (M : ℕ → Type*) [∀ i, AddCommGroup (M i)] : Type _ := (∀ i, M i) ⧸ tailSubgroup M

namespace Tail

variable {M M' : ℕ → Type*} [∀ i, AddCommGroup (M i)] [∀ i, AddCommGroup (M' i)]

protected def map (f : ∀ i, M i →+ M' i) : LTheory.Tail M →+ LTheory.Tail M' :=
  QuotientAddGroup.map _ _ (AddMonoidHom.pi fun i ↦ (f i).comp (Pi.evalAddMonoidHom M i))
    fun x (hx : ∀ᶠ i in atTop, x i = 0) ↦ show ∀ᶠ i in atTop, f i (x i) = 0 from
      hx.mono fun i h ↦ by simp [h]

@[simp]
lemma map_mk (f : ∀ i, M i →+ M' i) (x : ∀ i, M i) :
    Tail.map f (QuotientAddGroup.mk x) = QuotientAddGroup.mk fun i ↦ f i (x i) :=
  rfl

end Tail

namespace LowerLTheory

open AsymptoticObject FreeQG

variable (𝕃 : LTheory.LowerLTheory) {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)] {n : ℤ}
  {H : Type*} [Group H] (π : ∀ i, G i →* H)

variable (G) in

private def decEquiv (T : Set ℕ) (hn : 0 ≤ n) :
    LTheory.Lconc (LTheory.finSuppFreeQG G T) n ≃+ 𝕃.L (LTheory.finSuppFreeQG G T) n :=
  AddEquiv.ofBijective (𝕃.cls _ n) (𝕃.dec_bij G T n hn)

@[simp]
lemma decEquiv_apply (T : Set ℕ) (hn : 0 ≤ n) (x : LTheory.Lconc (LTheory.finSuppFreeQG G T) n) :
    𝕃.decEquiv G T hn x = 𝕃.cls _ n x :=
  rfl

theorem finSupp_incl_injective (hn : 0 ≤ n) :
    Function.Injective (𝕃.map (finSuppFiltration G).incl n) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := (𝕃.dec_bij G Set.univ n hn).2 x
  have : y = 0 := LTheory.Lconc.eq_zero_of_map_evalQG fun i ↦ (𝕃.dec_bij G {i} n hn).1 <| by
    have := congrArg (𝕃.map (LTheory.evalQG G i) n) hx
    erw [map_zero, map_map] at this
    exact ((𝕃.cls_map _ _ y).trans this).trans (map_zero _).symm
  rw [this, map_zero]; rfl

private def pointBdry (n : ℤ) :
    𝕃.L (LTheory.asymptoticInvCat π PUnit) (n + 1) →+ 𝕃.L (LTheory.finSuppFreeQG G Set.univ) n :=
  (𝕃.bdry (finSuppFiltration G) n).comp (𝕃.map (pointIso G π).inv (n + 1))

private def pointEquiv (n : ℤ) : 𝕃.L (finSuppFiltration G).quot n ≃+ 𝕃.L (LTheory.asymptoticInvCat π PUnit) n :=
  𝕃.mapAddEquiv (pointIso G π).hom (pointIso G π).inv
    (by rw [Iso.hom_inv_id]; exact .refl _) (by rw [Iso.inv_hom_id]; exact .refl _) n

lemma map_pointIso_hom_inv (x : 𝕃.L (LTheory.asymptoticInvCat π PUnit) n) :
    𝕃.map (pointIso G π).hom n (𝕃.map (pointIso G π).inv n x) = x := by
  rw [map_map, Iso.inv_hom_id, 𝕃.map_id, AddMonoidHom.id_apply]

lemma map_pointIso_inv_hom (x : 𝕃.L (finSuppFiltration G).quot n) :
    𝕃.map (pointIso G π).inv n (𝕃.map (pointIso G π).hom n x) = x := by
  rw [map_map, Iso.hom_inv_id, 𝕃.map_id, AddMonoidHom.id_apply]

lemma map_toPoint (y : 𝕃.L (LTheory.prodFreeQG G) n) :
    𝕃.map (LTheory.toPoint G π) n y = 𝕃.map (pointIso G π).hom n (𝕃.map (finSuppFiltration G).proj n y) :=
  by rw [LTheory.toPoint, 𝕃.map_comp, AddMonoidHom.comp_apply]

theorem exact_incl_toPoint :
    Function.Exact (𝕃.map (finSuppFiltration G).incl n) (𝕃.map (LTheory.toPoint G π) n) := fun y ↦ by
  rw [← 𝕃.exact_A (finSuppFiltration G) n y, map_toPoint]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  rw [← 𝕃.map_pointIso_inv_hom π (𝕃.map _ n y), h, map_zero]

theorem exact_toPoint_pointBdry :
    Function.Exact (𝕃.map (LTheory.toPoint G π) (n + 1)) (𝕃.pointBdry π n) := fun x ↦ by
  change 𝕃.bdry _ n (𝕃.map (pointIso G π).inv (n + 1) x) = 0 ↔ _
  rw [𝕃.exact_Q (finSuppFiltration G) n]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, by rw [map_toPoint, hy, map_pointIso_hom_inv]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, by rw [map_toPoint, map_pointIso_inv_hom]⟩

theorem exact_pointBdry_incl :
    Function.Exact (𝕃.pointBdry π n) (𝕃.map (finSuppFiltration G).incl n) := fun x ↦ by
  erw [𝕃.exact_U (finSuppFiltration G) n]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨𝕃.map (pointIso G π).hom (n + 1) y, by
      change 𝕃.bdry _ n (𝕃.map (pointIso G π).inv (n + 1) _) = _
      rw [map_pointIso_inv_hom]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, rfl⟩

theorem pointBdry_eq_zero (hn : 0 ≤ n) (x : 𝕃.L (LTheory.asymptoticInvCat π PUnit) (n + 1)) :
    𝕃.pointBdry π n x = 0 :=
  𝕃.bdry_eq_zero_of_injective _ (𝕃.finSupp_incl_injective hn) _

theorem toPoint_surjective (hn : 0 ≤ n) :
    Function.Surjective (𝕃.map (LTheory.toPoint G π) (n + 1)) := fun x ↦
  (𝕃.exact_toPoint_pointBdry π x).mp (𝕃.pointBdry_eq_zero π hn x)

theorem toPoint_eq_toPoint_iff {y y' : 𝕃.L (LTheory.prodFreeQG G) n} :
    𝕃.map (LTheory.toPoint G π) n y = 𝕃.map (LTheory.toPoint G π) n y' ↔
      y - y' ∈ (𝕃.map (finSuppFiltration G).incl n).range := by
  rw [← sub_eq_zero, ← map_sub, 𝕃.exact_incl_toPoint π]
  rfl

protected def coord (hn : 0 ≤ n) : 𝕃.L (LTheory.prodFreeQG G) n →+ ∀ i, LTheory.Lconc (LTheory.finSuppFreeQG G {i}) n :=
  AddMonoidHom.pi fun i ↦ (𝕃.decEquiv G {i} hn).symm.toAddMonoidHom.comp (𝕃.map (LTheory.evalQG G i) n)

lemma cls_coord (hn : 0 ≤ n) (y : 𝕃.L (LTheory.prodFreeQG G) n) (i : ℕ) :
    𝕃.cls _ n (𝕃.coord hn y i) = 𝕃.map (LTheory.evalQG G i) n y :=
  (𝕃.decEquiv G {i} hn).apply_symm_apply _

lemma coord_cls (hn : 0 ≤ n) (y : LTheory.Lconc (LTheory.prodFreeQG G) n) (i : ℕ) :
    𝕃.coord hn (𝕃.cls _ n y) i = LTheory.Lconc.map (LTheory.evalQG G i) y :=
  (𝕃.decEquiv G {i} hn).symm_apply_eq.mpr (𝕃.cls_map _ _ _).symm

lemma coord_incl_mem (hn : 0 ≤ n) (x : 𝕃.L (LTheory.finSuppFreeQG G Set.univ) n) :
    𝕃.coord hn (𝕃.map (finSuppFiltration G).incl n x) ∈ tailSubgroup _ := by
  obtain ⟨y, rfl⟩ := (𝕃.dec_bij G Set.univ n hn).2 x
  refine (LTheory.Lconc.eventually_map_evalQG y).mono fun i hi ↦ ?_
  erw [show 𝕃.map (finSuppFiltration G).incl n (𝕃.cls (LTheory.finSuppFreeQG G Set.univ) n y) =
    𝕃.cls _ n (LTheory.Lconc.map (finSuppFiltration G).incl y) from (𝕃.cls_map _ _ _).symm, coord_cls,
    ← AddMonoidHom.comp_apply, ← LTheory.Lconc.map_comp]
  exact hi

lemma coord_map {G' : ℕ → Type} [∀ i, Group (G' i)] [∀ i, Fintype (G' i)]
    {Φ : LTheory.prodFreeQG G ⟶ LTheory.prodFreeQG G'} (hΦ : IsIndexwise Φ) (hn : 0 ≤ n)
    (y : 𝕃.L (LTheory.prodFreeQG G) n) (i : ℕ) :
    𝕃.coord hn (𝕃.map Φ n y) i = LTheory.Lconc.map (hΦ.restrict {i}) (𝕃.coord hn y i) := by
  apply (𝕃.decEquiv G' {i} hn).injective
  rw [decEquiv_apply, decEquiv_apply, 𝕃.cls_map, cls_coord, cls_coord, map_map, map_map,
    𝕃.map_unitaryIso (hΦ.evalIso i)]

private def tail (hn : 0 ≤ n) :
    𝕃.L (LTheory.asymptoticInvCat π PUnit) (n + 1) →+ LTheory.Tail fun i ↦ LTheory.Lconc (LTheory.finSuppFreeQG G {i}) (n + 1) :=
  (𝕃.quotLift (finSuppFiltration G) (𝕃.finSupp_incl_injective hn)
    ((QuotientAddGroup.mk' _).comp (𝕃.coord (Int.le_add_one hn)))
    fun x ↦ (QuotientAddGroup.eq_zero_iff _).mpr (𝕃.coord_incl_mem _ x)).comp
    (𝕃.map (pointIso G π).inv (n + 1))

theorem tail_toPoint (hn : 0 ≤ n) (y : 𝕃.L (LTheory.prodFreeQG G) (n + 1)) :
    𝕃.tail π hn (𝕃.map (LTheory.toPoint G π) (n + 1) y) =
      QuotientAddGroup.mk (𝕃.coord (Int.le_add_one hn) y) := by
  erw [tail, AddMonoidHom.comp_apply, map_toPoint, map_pointIso_inv_hom, quotLift_proj]
  rfl

theorem tail_cls (hn : 0 ≤ n) (P : LTheory.SymPoincare (LTheory.prodFreeQG G).inv (n + 1)) :
    𝕃.tail π hn (𝕃.cls _ (n + 1) (LTheory.Lconc.cls (P.map (LTheory.toPoint G π)))) =
      QuotientAddGroup.mk fun i ↦ LTheory.Lconc.cls (P.map (LTheory.evalQG G i)) := by
  rw [← LTheory.Lconc.map_cls, 𝕃.cls_map, tail_toPoint]
  congr 1
  funext i
  rw [coord_cls, LTheory.Lconc.map_cls]

theorem tail_natural {G' : ℕ → Type} [∀ i, Group (G' i)] [∀ i, Fintype (G' i)]
    {H' : Type*} [Group H'] {π' : ∀ i, G' i →* H'} {Φ : LTheory.prodFreeQG G ⟶ LTheory.prodFreeQG G'}
    (hΦ : IsIndexwise Φ) (Ψ : LTheory.asymptoticInvCat π PUnit ⟶ LTheory.asymptoticInvCat π' PUnit)
    (hΨ : LTheory.toPoint G π ≫ Ψ = Φ ≫ LTheory.toPoint G' π') (hn : 0 ≤ n)
    (x : 𝕃.L (LTheory.asymptoticInvCat π PUnit) (n + 1)) :
    𝕃.tail π' hn (𝕃.map Ψ (n + 1) x) =
      LTheory.Tail.map (fun i ↦ LTheory.Lconc.map (hΦ.restrict {i})) (𝕃.tail π hn x) := by
  obtain ⟨y, rfl⟩ := 𝕃.toPoint_surjective π hn x
  rw [map_map, hΨ, ← map_map, tail_toPoint, tail_toPoint, LTheory.Tail.map_mk]
  exact congrArg _ (funext (𝕃.coord_map hΦ _ y))

theorem tail_forget (hn : 0 ≤ n) (x : 𝕃.L (LTheory.asymptoticInvCat π PUnit) (n + 1)) :
    𝕃.tail (HSFormal.scalarHom H) hn
        (𝕃.map (HSFormal.AsymptoticCategory.forgetInv : LTheory.asymptoticInvCat π PUnit ⟶ _) (n + 1) x) =
      LTheory.Tail.map (fun i ↦ LTheory.Lconc.map (isIndexwise_forgetQG.restrict {i})) (𝕃.tail π hn x) :=
  𝕃.tail_natural π isIndexwise_forgetQG _ (toPoint_forget π) hn x

theorem tail_pointChange {H' : Type*} [Group H'] (π' : ∀ i, G i →* H') (hn : 0 ≤ n)
    (x : 𝕃.L (LTheory.asymptoticInvCat π PUnit) (n + 1)) :
    𝕃.tail π' hn (𝕃.map (pointChange π π') (n + 1) x) = 𝕃.tail π hn x := by
  obtain ⟨y, rfl⟩ := 𝕃.toPoint_surjective π hn x
  rw [map_map, toPoint_pointChange, tail_toPoint, tail_toPoint]

end LowerLTheory

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Cubical.CylinderInvariance
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

namespace HSFormal.Cubical

open Filter Matrix CategoryTheory CategoryTheory.Limits HSFormal.LTheory HSFormal.Compression
open scoped ENNReal Topology Kronecker

private abbrev asymptoticObjInvCat {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (G i)] (π : ∀ i, G i →* H) (X : Type) [MulAction H X] [PseudoEMetricSpace X] :
    LTheory.InvCat where
  carrier := HSFormal.AsymptoticObject π X
  inv := Cubical.asymptoticObjInvolution π X
  unitary A B := ⟨{ toBinaryBicone := HSFormal.AsymptoticObject.biprodBicone A B
                    isBilimit := isBinaryBilimitOfTotal _ (HSFormal.AsymptoticObject.biprodBicone_total A B)
                    star_inl := rfl
                    star_inr := rfl }⟩

namespace BasedComplex

namespace ControlledSeq

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  {π : ∀ i, G i →* H} {X : Type} [MulAction H X] [PseudoEMetricSpace X] [IsIsometricSMul H X]
  {A B : BasedComplex.ControlledSeq X}

@[simp] theorem Hom.comp_f_f {B' : BasedComplex.ControlledSeq X} (G : ControlledSeq.Hom B B') (F : ControlledSeq.Hom A B) (i : ℕ) :
    ((G.comp F).f i).f = (G.f i).f * (F.f i).f := rfl

theorem Hom.toComplex_eq_zero {F : ControlledSeq.Hom A B} (hF : ∀ i, (F.f i).f = 0) : F.toComplex π = 0 := by
  ext r
  rw [HomologicalComplex.zero_f, ControlledSeq.Hom.toComplex_f]
  exact hom_eq_zero _ F.tendsto fun i κ σ _ _ ↦ by rw [hF]; rfl

end ControlledSeq

protected structure IsControlledDuality {X : Type*} [PseudoEMetricSpace X] {C : ℕ → Cubical.BasedComplex}
    {N : ℕ} {hN : ∀ i, (C i).DimLE N} (Φ : ∀ i, BasedComplex.SymDuality (C i) N (hN i))
    (ℓ : ∀ i, (C i).X → X) : Prop where
  d : BasedComplex.PropTendsto (fun i ↦ (C i).d) ℓ ℓ
  hom : BasedComplex.PropTendsto (fun i ↦ (Φ i).hom.f) ℓ ℓ
  inv : BasedComplex.PropTendsto (fun i ↦ (Φ i).inv.f) ℓ ℓ
  homInv : BasedComplex.PropTendsto (fun i ↦ (Φ i).homInv.h) ℓ ℓ
  invHom : BasedComplex.PropTendsto (fun i ↦ (Φ i).invHom.h) ℓ ℓ

namespace IsControlledDuality

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  (π : ∀ i, G i →* H) {X : Type} [MulAction H X] [PseudoEMetricSpace X] [IsIsometricSMul H X]
  {C : ℕ → Cubical.BasedComplex} {N : ℕ} {hN : ∀ i, (C i).DimLE N} {Φ : ∀ i, BasedComplex.SymDuality (C i) N (hN i)}
  {ℓ : ∀ i, (C i).X → X} (h : BasedComplex.IsControlledDuality Φ ℓ)

protected abbrev seq : BasedComplex.ControlledSeq X := ⟨C, ℓ, h.d⟩

protected abbrev symDuality : h.seq.SymDuality N hN :=
  BasedComplex.ControlledSeq.SymDuality.ofSeq Φ h.hom h.inv h.homInv h.invHom

protected abbrev toSymPoincare : LTheory.SymPoincare (asymptoticObjInvCat π X).inv N :=
  h.symDuality.symPoincareObj π

protected abbrev toAsymptotic : LTheory.SymPoincare (LTheory.asymptoticInvCat π X).inv N := h.symDuality.symPoincare π

open ControlledSeq

theorem cls_toAsymptotic :
    LTheory.Lconc.cls (h.toAsymptotic π) =
      LTheory.Lconc.map (Cubical.asymptoticQuotInv π X : asymptoticObjInvCat π X ⟶ LTheory.asymptoticInvCat π X)
        (LTheory.Lconc.cls (h.toSymPoincare π)) :=
  (LTheory.Lconc.map_cls (A := asymptoticObjInvCat π X) (B := LTheory.asymptoticInvCat π X) _ _).symm

theorem cls_toAsymptotic_congr {ℓ' : ∀ i, (C i).X → X} (h' : BasedComplex.IsControlledDuality Φ ℓ')
    (e : ℓ = ℓ') : LTheory.Lconc.cls (h.toAsymptotic π) = LTheory.Lconc.cls (h'.toAsymptotic π) := by
  subst e; rfl

theorem toSymPoincare_p : (h.toSymPoincare π).p = 𝟙 _ := rfl
theorem toSymPoincare_φ :
    (h.toSymPoincare π).φ = (BasedComplex.ControlledSeq.dualIso π h.seq N hN).hom ≫ h.symDuality.hom.toComplex π := rfl

theorem isReducing (e : h.seq.Hom h.seq) (he : ∀ i, (e.f i).f * (e.f i).f = (e.f i).f)
    (hadj : ∀ i, (Φ i).hom.f * (e.f i).fᵀ = (e.f i).f * (Φ i).hom.f) :
    (h.toSymPoincare π).IsReducing (e.toComplex π) where
  idem := by
    rw [← BasedComplex.ControlledSeq.Hom.toComplex_comp]
    exact BasedComplex.ControlledSeq.Hom.toComplex_congr fun i ↦ by simpa using he i
  comm := by simp [toSymPoincare_p]
  adj := by
    rw [toSymPoincare_φ]
    rw [dualHom_toComplex _ N hN hN]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← BasedComplex.ControlledSeq.Hom.toComplex_comp]
    congr 1
    exact BasedComplex.ControlledSeq.Hom.toComplex_congr fun i ↦ by simp; exact hadj i

variable {D : ℕ → Cubical.BasedComplex} {hD : ∀ i, (D i).DimLE N} {Ψ : ∀ i, BasedComplex.SymDuality (D i) N (hD i)}
  {m : ∀ i, (D i).X → X} (h' : BasedComplex.IsControlledDuality Ψ m)

theorem cls_cut_eq_cls_cut {eA : h.seq.Hom h.seq} {eB : h'.seq.Hom h'.seq}
    (heA : (h.toSymPoincare π).IsReducing (eA.toComplex π))
    (heB : (h'.toSymPoincare π).IsReducing (eB.toComplex π))
    (F : h.seq.Hom h'.seq) (G : h'.seq.Hom h.seq)
    (hF : ∀ i, (eB.f i).f * ((F.f i).f * (eA.f i).f) = (F.f i).f)
    (hG : ∀ i, (eA.f i).f * ((G.f i).f * (eB.f i).f) = (G.f i).f)
    (hGF : ∀ i, (G.f i).f * (F.f i).f = (eA.f i).f)
    (hFG : ∀ i, (F.f i).f * (G.f i).f = (eB.f i).f)
    (hconj : ∀ i, (F.f i).f * ((eA.f i).f * ((Φ i).hom.f * (F.f i).fᵀ)) =
      (eB.f i).f * (Ψ i).hom.f) :
    LTheory.Lconc.cls ((h.toSymPoincare π).cut heA) = LTheory.Lconc.cls ((h'.toSymPoincare π).cut heB) := by
  refine LTheory.Lconc.cls_eq_of_isometry (LTheory.SymPoincare.HomotopyIsometry.ofEq (F.toComplex π)
    (G.toComplex π) ?_ ?_ ?_ ?_ ?_)
  · simp only [LTheory.SymPoincare.cut_p, toSymPoincare_p, Category.id_comp, ← BasedComplex.ControlledSeq.Hom.toComplex_comp]
    exact BasedComplex.ControlledSeq.Hom.toComplex_congr fun i ↦ by simpa [Matrix.mul_assoc] using hF i
  · simp only [LTheory.SymPoincare.cut_p, toSymPoincare_p, Category.id_comp, ← BasedComplex.ControlledSeq.Hom.toComplex_comp]
    exact BasedComplex.ControlledSeq.Hom.toComplex_congr fun i ↦ by simpa [Matrix.mul_assoc] using hG i
  · simp only [LTheory.SymPoincare.cut_p, toSymPoincare_p, Category.id_comp, ← BasedComplex.ControlledSeq.Hom.toComplex_comp]
    exact BasedComplex.ControlledSeq.Hom.toComplex_congr fun i ↦ by simpa [Matrix.mul_assoc] using hGF i
  · simp only [LTheory.SymPoincare.cut_p, toSymPoincare_p, Category.id_comp, ← BasedComplex.ControlledSeq.Hom.toComplex_comp]
    exact BasedComplex.ControlledSeq.Hom.toComplex_congr fun i ↦ by simpa [Matrix.mul_assoc] using hFG i
  · simp only [LTheory.SymPoincare.cut_φ, toSymPoincare_φ, BasedComplex.ControlledSeq.dualityMap]
    rw [dualHom_toComplex _ N hN hD]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← BasedComplex.ControlledSeq.Hom.toComplex_comp]
    congr 1
    exact BasedComplex.ControlledSeq.Hom.toComplex_congr fun i ↦ by simp [Matrix.mul_assoc]; exact hconj i

theorem cls_eq_cls_cut_add {e e' : h.seq.Hom h.seq}
    (he : (h.toSymPoincare π).IsReducing (e.toComplex π))
    (he' : (h.toSymPoincare π).IsReducing (e'.toComplex π))
    (hsum : ∀ i, (e.f i).f + (e'.f i).f = 1) (h₁ : ∀ i, (e'.f i).f * (e.f i).f = 0)
    (h₂ : ∀ i, (e.f i).f * (e'.f i).f = 0) :
    LTheory.Lconc.cls (h.toSymPoincare π) =
      LTheory.Lconc.cls ((h.toSymPoincare π).cut he) + LTheory.Lconc.cls ((h.toSymPoincare π).cut he') := by
  have h₁₂ : e.toComplex π ≫ e'.toComplex π = 0 := by
    rw [← BasedComplex.ControlledSeq.Hom.toComplex_comp]; exact ControlledSeq.Hom.toComplex_eq_zero h₁
  have h₂₁ : e'.toComplex π ≫ e.toComplex π = 0 := by
    rw [← BasedComplex.ControlledSeq.Hom.toComplex_comp]; exact ControlledSeq.Hom.toComplex_eq_zero h₂
  rw [← LTheory.Lconc.cls_cut_add _ he he' h₁₂ h₂₁, LTheory.Lconc.cls_cut_of_eq]
  rw [toSymPoincare_p, Category.id_comp]
  ext r
  simp only [HomologicalComplex.add_f_apply, ControlledSeq.Hom.toComplex_f, HomologicalComplex.id_f]
  erw [← hom_add]
  exact (hom_congr (funext hsum) _ _ _ _).trans hom_one

end IsControlledDuality

section Blocks

variable {C : Cubical.BasedComplex} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] {N : ℕ}

private abbrev blocks (C : Cubical.BasedComplex) (ι : Type) [Fintype ι] [DecidableEq ι] : Cubical.BasedComplex where
  X := C.X × ι
  deg p := C.deg p.1
  d := C.d ⊗ₖ (1 : Matrix ι ι ℚ)
  d_deg := by
    rintro ⟨σ, j⟩ ⟨τ, j'⟩ h
    rw [kronecker_apply] at h
    exact C.d_deg σ τ (left_ne_zero_of_mul h)
  d_d := by rw [← mul_kronecker_mul, C.d_d, Matrix.one_mul, zero_kronecker]

theorem DimLE.blocks (hC : C.DimLE N) : (C.blocks ι).DimLE N := fun p ↦ hC p.1

theorem blocks_dual_d (hC : C.DimLE N) :
    ((C.blocks ι).dual N hC.blocks).d = (C.dual N hC).d ⊗ₖ (1 : Matrix ι ι ℚ) := by
  ext ⟨a, j⟩ ⟨b, j'⟩
  rw [dual_d_apply, kronecker_apply, dual_d_apply]
  change (-1) ^ N * ((-1) ^ C.deg b * (C.d b a * (1 : Matrix ι ι ℚ) j' j)) =
    (-1) ^ N * ((-1) ^ C.deg b * C.d b a) * (1 : Matrix ι ι ℚ) j j'
  rcases eq_or_ne j j' with rfl | h
  · simp
  · simp [one_apply_ne h, one_apply_ne h.symm]

private def SymDuality.blocks {hC : C.DimLE N} (P : BasedComplex.SymDuality C N hC) (ι : Type) [Fintype ι]
    [DecidableEq ι] : BasedComplex.SymDuality (C.blocks ι) N hC.blocks where
  hom := ⟨P.hom.f ⊗ₖ 1, by rintro ⟨σ, j⟩ ⟨τ, j'⟩ h; exact P.hom.deg0 σ τ (left_ne_zero_of_mul h),
    by rw [blocks_dual_d hC, ← mul_kronecker_mul, ← mul_kronecker_mul, P.hom.comm]⟩
  inv := ⟨P.inv.f ⊗ₖ 1, by rintro ⟨σ, j⟩ ⟨τ, j'⟩ h; exact P.inv.deg0 σ τ (left_ne_zero_of_mul h),
    by rw [blocks_dual_d hC, ← mul_kronecker_mul, ← mul_kronecker_mul, P.inv.comm]⟩
  homInv := ⟨P.homInv.h ⊗ₖ 1,
    by rintro ⟨σ, j⟩ ⟨τ, j'⟩ h; exact P.homInv.deg1 σ τ (left_ne_zero_of_mul h), by
      change P.inv.f ⊗ₖ 1 * P.hom.f ⊗ₖ 1 - 1 =
        ((C.blocks ι).dual N hC.blocks).d * P.homInv.h ⊗ₖ (1 : Matrix ι ι ℚ) +
          P.homInv.h ⊗ₖ 1 * ((C.blocks ι).dual N hC.blocks).d
      rw [blocks_dual_d hC, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
        ← one_kronecker_one, Matrix.mul_one, ← sub_kronecker, ← add_kronecker]
      exact congrArg (· ⊗ₖ (1 : Matrix ι ι ℚ)) P.homInv.eq⟩
  invHom := ⟨P.invHom.h ⊗ₖ 1,
    by rintro ⟨σ, j⟩ ⟨τ, j'⟩ h; exact P.invHom.deg1 σ τ (left_ne_zero_of_mul h), by
      change P.hom.f ⊗ₖ 1 * P.inv.f ⊗ₖ 1 - 1 =
        C.d ⊗ₖ 1 * P.invHom.h ⊗ₖ (1 : Matrix ι ι ℚ) + P.invHom.h ⊗ₖ 1 * C.d ⊗ₖ 1
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
        ← one_kronecker_one, Matrix.mul_one, ← sub_kronecker, ← add_kronecker]
      exact congrArg (· ⊗ₖ (1 : Matrix ι ι ℚ)) P.invHom.eq⟩
  symm := by
    refine (isSymm_iff _).mpr ?_
    rintro ⟨a, j⟩ ⟨b, j'⟩
    change _ * (P.hom.f b a * (1 : Matrix ι ι ℚ) j' j) = P.hom.f a b * (1 : Matrix ι ι ℚ) j j'
    rw [← mul_assoc, (isSymm_iff _).mp P.symm a b]
    rcases eq_or_ne j j' with rfl | h
    · rfl
    · simp [one_apply_ne h, one_apply_ne h.symm]

theorem SymDuality.blocks_hom_f {hC : C.DimLE N} (P : BasedComplex.SymDuality C N hC) :
    (P.blocks ι).hom.f = P.hom.f ⊗ₖ 1 := rfl

private def blocksMap (C : Cubical.BasedComplex) (D : Matrix ι' ι ℚ) : BasedComplex.Hom (C.blocks ι) (C.blocks ι') where
  f := (1 : Matrix C.X C.X ℚ) ⊗ₖ D
  deg0 := by
    rintro ⟨σ, j⟩ ⟨τ, j'⟩ h
    rw [kronecker_apply] at h
    obtain rfl : σ = τ := by by_contra h'; exact h (by simp [one_apply_ne h'])
    simp
  comm := by
    change C.d ⊗ₖ 1 * _ = _ * C.d ⊗ₖ 1
    rw [← mul_kronecker_mul, ← mul_kronecker_mul]
    simp

@[simp] lemma blocksMap_f : ∀ {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (C : HSFormal.Cubical.BasedComplex) (D : Matrix ι' ι ℚ), (C.blocksMap D).f = Matrix.kroneckerMap (fun (x1 x2 : ℚ) => x1 * x2) 1 D := by intros; rfl
private def blocksIncl (C : Cubical.BasedComplex) (j : ι) : BasedComplex.Hom C (C.blocks ι) where
  f := Matrix.of fun p σ ↦ if p.2 = j then (1 : Matrix C.X C.X ℚ) p.1 σ else 0
  deg0 := by
    rintro ⟨σ, j'⟩ τ h
    simp only [of_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at h
    obtain rfl : σ = τ := by by_contra h'; exact h.2 (one_apply_ne h')
    simp
  comm := by
    ext ⟨κ, j'⟩ σ
    simp [mul_apply, Fintype.sum_prod_type, one_apply, apply_ite]
    split_ifs <;> simp_all

@[simp] lemma blocksIncl_f : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (C : HSFormal.Cubical.BasedComplex) (j : ι), (C.blocksIncl j).f = Matrix.of fun (p : (C.blocks ι).X) (σ : C.X) => if p.2 = j then (1 : Matrix C.X C.X ℚ) p.1 σ else 0 := by intros; rfl
private def blocksProj (C : Cubical.BasedComplex) (j : ι) : BasedComplex.Hom (C.blocks ι) C where
  f := (blocksIncl C j).fᵀ
  deg0 p σ h := ((blocksIncl C j).deg0 σ p h).symm
  comm := by
    ext σ ⟨κ, j'⟩
    simp [mul_apply, Fintype.sum_prod_type, one_apply, apply_ite]
    split_ifs <;> simp_all

@[simp] lemma blocksProj_f : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (C : HSFormal.Cubical.BasedComplex) (j : ι), (C.blocksProj j).f = (C.blocksIncl j).f.transpose := by intros; rfl
end Blocks

section BlockProp

variable {X : Type*} [PseudoEMetricSpace X] {A B ι ι' : Type*}

theorem prop_kronecker_one_le [DecidableEq ι] (u : Matrix B A ℚ) (a : ι → A → X) (b : ι → B → X) :
    HSFormal.prop (u ⊗ₖ (1 : Matrix ι ι ℚ)) (fun p ↦ a p.2 p.1) (fun q ↦ b q.2 q.1) ≤
      ⨆ j, HSFormal.prop u (a j) (b j) := by
  refine prop_le_iff.mpr ?_
  rintro ⟨κ, j'⟩ ⟨σ, j⟩ h
  rw [kronecker_apply] at h
  obtain rfl : j' = j := by_contra fun hne ↦ h (by simp [one_apply_ne hne])
  exact (edist_le_prop (left_ne_zero_of_mul h)).trans (le_iSup (fun j ↦ HSFormal.prop u (a j) (b j)) j')

theorem prop_one_kronecker_le [DecidableEq A] (D : Matrix ι' ι ℚ) (a : ι → A → X)
    (b : ι' → A → X) :
    HSFormal.prop ((1 : Matrix A A ℚ) ⊗ₖ D) (fun p ↦ a p.2 p.1) (fun q ↦ b q.2 q.1) ≤
      ⨆ (j') (j) (_ : D j' j ≠ 0) (σ), edist (b j' σ) (a j σ) := by
  refine prop_le_iff.mpr ?_
  rintro ⟨κ, j'⟩ ⟨σ, j⟩ h
  rw [kronecker_apply] at h
  obtain rfl : κ = σ := by_contra fun hne ↦ h (by simp [one_apply_ne hne])
  exact le_iSup_of_le j' <| le_iSup_of_le j <| le_iSup_of_le (right_ne_zero_of_mul h) <|
    le_iSup_of_le κ le_rfl

theorem prop_one_kronecker_diagonal [DecidableEq A] [DecidableEq ι] (v : ι → ℚ) (L : A × ι → X) :
    HSFormal.prop ((1 : Matrix A A ℚ) ⊗ₖ diagonal v) L L = 0 := by
  rw [← diagonal_one, diagonal_kronecker_diagonal, prop_diagonal]

theorem prop_blocksIncl_le {C : Cubical.BasedComplex} {ι : Type} [Fintype ι] [DecidableEq ι] (j : ι)
    (a : C.X → X) (b : ι → C.X → X) :
    HSFormal.prop (blocksIncl C j).f a (fun q ↦ b q.2 q.1) ≤ ⨆ σ, edist (b j σ) (a σ) := by
  refine prop_le_iff.mpr ?_
  rintro ⟨κ, j'⟩ σ h
  simp only [blocksIncl_f, of_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at h
  obtain ⟨rfl, h⟩ := h
  obtain rfl : κ = σ := by_contra fun hne ↦ h (one_apply_ne hne)
  exact le_iSup (fun σ ↦ edist (b j' σ) (a σ)) κ

end BlockProp

section Scalar

variable {ι : Type*} [DecidableEq ι] {n : ℕ}

private def indMat (S : ι → Prop) [DecidablePred S] : Matrix ι ι ℚ := diagonal fun j ↦ if S j then 1 else 0

variable (S S' : ι → Prop) [DecidablePred S] [DecidablePred S']

theorem indMat_mul_indMat [Fintype ι] : indMat S * indMat S' = indMat fun j ↦ S j ∧ S' j := by
  rw [indMat, indMat, indMat, diagonal_mul_diagonal]
  congr 1
  ext j
  split_ifs <;> simp_all

theorem indMat_add_indMat_not : indMat S + indMat (fun j ↦ ¬S j) = 1 := by
  rw [indMat, indMat, diagonal_add, ← diagonal_one]
  congr 1
  ext j
  split_ifs <;> simp_all

theorem indMat_mul_self [Fintype ι] : indMat S * indMat S = indMat S := by
  rw [indMat, diagonal_mul_diagonal]
  congr 1
  ext j
  split_ifs <;> simp

theorem indMat_transpose : (indMat S)ᵀ = indMat S := diagonal_transpose _

private def shiftMat (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  of fun a b ↦ if (a : ℕ) = b + 1 then 1 else 0

theorem sum_ite_val_eq_succ (a : Fin (n + 1)) (f : Fin (n + 1) → ℚ) :
    ∑ x : Fin (n + 1), (if (a : ℕ) = (x : ℕ) + 1 then f x else 0) =
      if h : (a : ℕ) = 0 then 0 else f ⟨a - 1, by omega⟩ := by
  split_ifs with h
  · exact Finset.sum_eq_zero fun x _ ↦ if_neg (by omega)
  · rw [Fintype.sum_eq_single ⟨a - 1, by omega⟩ fun x hx ↦ if_neg fun h' ↦ hx (Fin.ext (by
      simp; omega)), if_pos (by simp; omega)]

theorem sum_ite_succ_eq_val (b : Fin (n + 1)) (f : Fin (n + 1) → ℚ) :
    ∑ x : Fin (n + 1), (if (x : ℕ) = (b : ℕ) + 1 then f x else 0) =
      if h : (b : ℕ) = n then 0 else f ⟨b + 1, by omega⟩ := by
  split_ifs with h
  · exact Finset.sum_eq_zero fun x _ ↦ if_neg (by omega)
  · rw [Fintype.sum_eq_single ⟨b + 1, by omega⟩ fun x hx ↦ if_neg fun h' ↦ hx (Fin.ext (by
      simp; omega)), if_pos rfl]

theorem shiftMat_ne_zero {a b : Fin (n + 1)} (h : shiftMat n a b ≠ 0) : (a : ℕ) = b + 1 := by
  by_contra h'
  simp [shiftMat, h'] at h

theorem shiftMat_mul_transpose : shiftMat n * (shiftMat n)ᵀ = indMat (fun a ↦ ¬a = 0) := by
  ext a a'
  simp only [shiftMat, indMat, mul_apply, transpose_apply, of_apply, diagonal_apply, mul_ite,
    mul_one, mul_zero, sum_ite_val_eq_succ, Fin.ext_iff, Fin.val_zero]
  split_ifs <;> first | rfl | (simp; done) | (exfalso; omega)

theorem transpose_mul_shiftMat :
    (shiftMat n)ᵀ * shiftMat n = indMat (fun a ↦ ¬a = Fin.last n) := by
  ext b b'
  simp only [shiftMat, indMat, mul_apply, transpose_apply, of_apply, diagonal_apply, ite_mul,
    one_mul, zero_mul, sum_ite_succ_eq_val, Fin.ext_iff, Fin.val_last]
  split_ifs <;> first | rfl | (simp; done) | (exfalso; omega)

theorem shiftMat_mul_indMat : shiftMat n * indMat (fun a ↦ ¬a = Fin.last n) = shiftMat n := by
  ext a b
  simp only [shiftMat, indMat, mul_diagonal, of_apply, Fin.ext_iff, Fin.val_last]
  split_ifs <;> first | rfl | (simp; done) | (exfalso; omega)

theorem indMat_mul_shiftMat : indMat (fun a ↦ ¬a = 0) * shiftMat n = shiftMat n := by
  ext a b
  simp only [shiftMat, indMat, diagonal_mul, of_apply, Fin.ext_iff, Fin.val_zero]
  split_ifs <;> first | rfl | (simp; done) | (exfalso; omega)

theorem transpose_shiftMat_mul_indMat :
    (shiftMat n)ᵀ * indMat (fun a ↦ ¬a = 0) = (shiftMat n)ᵀ := by
  rw [← indMat_transpose, ← transpose_mul, indMat_mul_shiftMat]

theorem indMat_mul_transpose_shiftMat :
    indMat (fun a ↦ ¬a = Fin.last n) * (shiftMat n)ᵀ = (shiftMat n)ᵀ := by
  rw [← indMat_transpose, ← transpose_mul, shiftMat_mul_indMat]

end Scalar

section BlockIncl

variable {C : Cubical.BasedComplex} {ι : Type} [Fintype ι] [DecidableEq ι] (j : ι)

theorem blocksIncl_transpose_mul : (blocksIncl C j).fᵀ * (blocksIncl C j).f = 1 := by
  ext σ τ
  simp only [blocksIncl_f, mul_apply, transpose_apply, of_apply, Fintype.sum_prod_type, one_apply,
    mul_ite, mul_one, mul_zero]
  by_cases h : σ = τ
  · subst h; simp
  · simp [h, Ne.symm h]

theorem blocksIncl_mul_transpose :
    (blocksIncl C j).f * (blocksIncl C j).fᵀ = (1 : Matrix C.X C.X ℚ) ⊗ₖ indMat (· = j) := by
  ext ⟨κ, a⟩ ⟨σ, b⟩
  simp only [blocksIncl_f, mul_apply, transpose_apply, of_apply, kronecker_apply, indMat,
    diagonal_apply, one_apply]
  split_ifs <;> simp_all [Finset.sum_ite_eq]

theorem indMat_mul_blocksIncl :
    (1 : Matrix C.X C.X ℚ) ⊗ₖ indMat (· = j) * (blocksIncl C j).f = (blocksIncl C j).f := by
  rw [← blocksIncl_mul_transpose, Matrix.mul_assoc, blocksIncl_transpose_mul, Matrix.mul_one]

theorem blocksIncl_transpose_mul_indMat :
    (blocksIncl C j).fᵀ * (1 : Matrix C.X C.X ℚ) ⊗ₖ indMat (· = j) = (blocksIncl C j).fᵀ := by
  rw [← blocksIncl_mul_transpose, ← Matrix.mul_assoc, blocksIncl_transpose_mul, Matrix.one_mul]

theorem blocksIncl_conj (u : Matrix C.X C.X ℚ) :
    (blocksIncl C j).f * (u * (blocksIncl C j).fᵀ) =
      (1 : Matrix C.X C.X ℚ) ⊗ₖ indMat (· = j) * u ⊗ₖ (1 : Matrix ι ι ℚ) := by
  ext ⟨κ, a⟩ ⟨σ, b⟩
  simp only [blocksIncl_f, mul_apply, transpose_apply, of_apply, kronecker_apply, indMat,
    diagonal_apply, one_apply, Fintype.sum_prod_type]
  rcases eq_or_ne a j with rfl | ha
  · rcases eq_or_ne b a with rfl | hb
    · simp [Finset.sum_ite_eq]
    · simp [hb, Ne.symm hb]
  · simp [ha]

end BlockIncl

private structure IsUnifControlledDuality {X : Type*} [PseudoEMetricSpace X] {C : ℕ → Cubical.BasedComplex}
    {N : ℕ} {hN : ∀ i, (C i).DimLE N} (Φ : ∀ i, BasedComplex.SymDuality (C i) N (hN i)) {T : ℕ → Type*}
    (ℓ : ∀ i, T i → (C i).X → X) : Prop where
  d : Tendsto (fun i ↦ ⨆ t, HSFormal.prop (C i).d (ℓ i t) (ℓ i t)) atTop (𝓝 0)
  hom : Tendsto (fun i ↦ ⨆ t, HSFormal.prop (Φ i).hom.f (ℓ i t) (ℓ i t)) atTop (𝓝 0)
  inv : Tendsto (fun i ↦ ⨆ t, HSFormal.prop (Φ i).inv.f (ℓ i t) (ℓ i t)) atTop (𝓝 0)
  homInv : Tendsto (fun i ↦ ⨆ t, HSFormal.prop (Φ i).homInv.h (ℓ i t) (ℓ i t)) atTop (𝓝 0)
  invHom : Tendsto (fun i ↦ ⨆ t, HSFormal.prop (Φ i).invHom.h (ℓ i t) (ℓ i t)) atTop (𝓝 0)

namespace IsUnifControlledDuality

variable {X : Type*} [PseudoEMetricSpace X] {C : ℕ → Cubical.BasedComplex} {N : ℕ}
  {hN : ∀ i, (C i).DimLE N} {Φ : ∀ i, BasedComplex.SymDuality (C i) N (hN i)} {T : ℕ → Type*}
  {ℓ : ∀ i, T i → (C i).X → X}

theorem apply (h : IsUnifControlledDuality Φ ℓ) (t : ∀ i, T i) :
    BasedComplex.IsControlledDuality Φ fun i ↦ ℓ i (t i) where
  d := tendsto_zero_of_le h.d fun i ↦ le_iSup (fun t ↦ HSFormal.prop (C i).d (ℓ i t) (ℓ i t)) (t i)
  hom := tendsto_zero_of_le h.hom fun i ↦
    le_iSup (fun t ↦ HSFormal.prop (Φ i).hom.f (ℓ i t) (ℓ i t)) (t i)
  inv := tendsto_zero_of_le h.inv fun i ↦
    le_iSup (fun t ↦ HSFormal.prop (Φ i).inv.f (ℓ i t) (ℓ i t)) (t i)
  homInv := tendsto_zero_of_le h.homInv fun i ↦
    le_iSup (fun t ↦ HSFormal.prop (Φ i).homInv.h (ℓ i t) (ℓ i t)) (t i)
  invHom := tendsto_zero_of_le h.invHom fun i ↦
    le_iSup (fun t ↦ HSFormal.prop (Φ i).invHom.h (ℓ i t) (ℓ i t)) (t i)

theorem blocks {T : ℕ → Type} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    {ℓ : ∀ i, T i → (C i).X → X} (h : IsUnifControlledDuality Φ ℓ) :
    BasedComplex.IsControlledDuality (fun i ↦ (Φ i).blocks (T i)) fun i p ↦ ℓ i p.2 p.1 where
  d := tendsto_zero_of_le h.d fun _ ↦ prop_kronecker_one_le _ _ _
  hom := tendsto_zero_of_le h.hom fun _ ↦ prop_kronecker_one_le _ _ _
  inv := tendsto_zero_of_le h.inv fun _ ↦ prop_kronecker_one_le _ _ _
  homInv := tendsto_zero_of_le h.homInv fun _ ↦ prop_kronecker_one_le _ _ _
  invHom := tendsto_zero_of_le h.invHom fun _ ↦ prop_kronecker_one_le _ _ _

end IsUnifControlledDuality

section Telescope

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  (π : ∀ i, G i →* H) {X : Type} [MulAction H X] [PseudoEMetricSpace X] [IsIsometricSMul H X]
  {C : ℕ → Cubical.BasedComplex} {N : ℕ} {hN : ∀ i, (C i).DimLE N} {Φ : ∀ i, BasedComplex.SymDuality (C i) N (hN i)}

theorem IsControlledDuality.isReducing_id {ℓ : ∀ i, (C i).X → X} (h : BasedComplex.IsControlledDuality Φ ℓ) :
    (h.toSymPoincare π).IsReducing ((BasedComplex.ControlledSeq.Hom.id h.seq).toComplex π) :=
  h.isReducing π _ (fun _ ↦ Matrix.one_mul _) fun _ ↦ by simp [BasedComplex.ControlledSeq.Hom.id]

theorem IsControlledDuality.cls_cut_id {ℓ : ∀ i, (C i).X → X} (h : BasedComplex.IsControlledDuality Φ ℓ) :
    LTheory.Lconc.cls ((h.toSymPoincare π).cut (h.isReducing_id π)) = LTheory.Lconc.cls (h.toSymPoincare π) :=
  LTheory.Lconc.cls_cut_of_eq _ _ (by rw [BasedComplex.ControlledSeq.Hom.toComplex_id]; exact Category.comp_id _)

namespace IsUnifControlledDuality

variable {k : ℕ → ℕ} {ℓ : ∀ i, Fin (k i + 1) → (C i).X → X} (h : IsUnifControlledDuality Φ ℓ)

private def indHom (S : ∀ i, Fin (k i + 1) → Prop) [∀ i, DecidablePred (S i)] :
    h.blocks.seq.Hom h.blocks.seq :=
  ⟨fun i ↦ blocksMap (C i) (indMat (S i)),
    tendsto_zero_of_forall_eq_zero fun _ ↦ prop_one_kronecker_diagonal _ _⟩

theorem isReducing_indHom (S : ∀ i, Fin (k i + 1) → Prop) [∀ i, DecidablePred (S i)] :
    (h.blocks.toSymPoincare π).IsReducing ((h.indHom S).toComplex π) := by
  refine h.blocks.isReducing π _ (fun i ↦ ?_) fun i ↦ ?_
  · change (1 : Matrix (C i).X (C i).X ℚ) ⊗ₖ indMat (S i) * (1 ⊗ₖ indMat (S i)) = 1 ⊗ₖ indMat (S i)
    rw [← mul_kronecker_mul, Matrix.one_mul, indMat_mul_self]
  · change (Φ i).hom.f ⊗ₖ (1 : Matrix (Fin (k i + 1)) _ ℚ) * (1 ⊗ₖ indMat (S i))ᵀ =
      1 ⊗ₖ indMat (S i) * (Φ i).hom.f ⊗ₖ 1
    rw [← kroneckerMap_transpose, transpose_one, indMat_transpose, ← mul_kronecker_mul,
      ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]

private def shiftHom (hstep : Tendsto (fun i ↦ ⨆ (j : Fin (k i)) (σ), edist (ℓ i j.succ σ)
      (ℓ i j.castSucc σ)) atTop (𝓝 0)) :
    h.blocks.seq.Hom h.blocks.seq :=
  ⟨fun i ↦ blocksMap (C i) (shiftMat (k i)), tendsto_zero_of_le hstep fun i ↦
    (prop_one_kronecker_le _ _ _).trans <| iSup₂_le fun a b ↦ iSup₂_le fun hab σ ↦ by
      have h₁ := shiftMat_ne_zero hab
      have h₂ := a.2
      refine le_iSup₂_of_le (⟨b, by omega⟩ : Fin (k i)) σ (le_of_eq ?_)
      congr 2
      exact Fin.ext (by simp [h₁])⟩

private def shiftTHom (hstep : Tendsto (fun i ↦ ⨆ (j : Fin (k i)) (σ), edist (ℓ i j.succ σ)
      (ℓ i j.castSucc σ)) atTop (𝓝 0)) :
    h.blocks.seq.Hom h.blocks.seq :=
  ⟨fun i ↦ blocksMap (C i) (shiftMat (k i))ᵀ, by
    have e : ∀ i, (blocksMap (C i) (shiftMat (k i))ᵀ).f = ((blocksMap (C i) (shiftMat (k i))).f)ᵀ :=
      fun i ↦ by rw [blocksMap_f, blocksMap_f, ← kroneckerMap_transpose, transpose_one]
    simpa only [BasedComplex.PropTendsto, e, shiftHom] using BasedComplex.PropTendsto.transpose (h.shiftHom hstep).tendsto⟩

protected def inclHom (j : ∀ i, Fin (k i + 1)) : (h.apply j).seq.Hom h.blocks.seq :=
  ⟨fun i ↦ blocksIncl (C i) (j i), tendsto_zero_of_forall_eq_zero fun _ ↦
    le_antisymm ((prop_blocksIncl_le _ _ _).trans (by simp)) bot_le⟩

protected def projHom (j : ∀ i, Fin (k i + 1)) : h.blocks.seq.Hom (h.apply j).seq :=
  ⟨fun i ↦ blocksProj (C i) (j i), by
    simpa only [BasedComplex.PropTendsto, blocksProj_f, prop_transpose, IsUnifControlledDuality.inclHom] using (h.inclHom j).tendsto⟩

theorem cls_apply_eq (j : ∀ i, Fin (k i + 1)) :
    LTheory.Lconc.cls ((h.apply j).toSymPoincare π) =
      LTheory.Lconc.cls ((h.blocks.toSymPoincare π).cut (h.isReducing_indHom π fun i a ↦ a = j i)) := by
  rw [← (h.apply j).cls_cut_id π]
  refine (h.apply j).cls_cut_eq_cls_cut π h.blocks _ _ (h.inclHom j) (h.projHom j)
    (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) fun i ↦ ?_
  · change _ * ((blocksIncl (C i) (j i)).f * 1) = _
    rw [Matrix.mul_one]; exact indMat_mul_blocksIncl _
  · change 1 * ((blocksIncl (C i) (j i)).fᵀ * _) = _
    rw [Matrix.one_mul]; exact blocksIncl_transpose_mul_indMat _
  · exact blocksIncl_transpose_mul _
  · exact blocksIncl_mul_transpose _
  · change (blocksIncl (C i) (j i)).f * (1 * ((Φ i).hom.f * (blocksIncl (C i) (j i)).fᵀ)) = _
    rw [Matrix.one_mul]; exact blocksIncl_conj _ _

theorem cls_eq_of_steps_obj (hstep : Tendsto (fun i ↦ ⨆ (j : Fin (k i)) (σ),
      edist (ℓ i j.succ σ) (ℓ i j.castSucc σ)) atTop (𝓝 0)) :
    LTheory.Lconc.cls ((h.apply fun _ ↦ 0).toSymPoincare π) =
      LTheory.Lconc.cls ((h.apply fun i ↦ Fin.last (k i)).toSymPoincare π) := by
  have hsum (S : ∀ i, Fin (k i + 1) → Prop) [∀ i, DecidablePred (S i)] (i : ℕ) :
      ((h.indHom S).f i).f + ((h.indHom fun i a ↦ ¬S i a).f i).f = 1 := by
    change (1 : Matrix (C i).X (C i).X ℚ) ⊗ₖ _ + 1 ⊗ₖ _ = 1
    rw [← kronecker_add, indMat_add_indMat_not, one_kronecker_one]
  have horth (S S' : ∀ i, Fin (k i + 1) → Prop) [∀ i, DecidablePred (S i)]
      [∀ i, DecidablePred (S' i)] (hS : ∀ i a, ¬(S i a ∧ S' i a)) (i : ℕ) :
      ((h.indHom S).f i).f * ((h.indHom S').f i).f = 0 := by
    change (1 : Matrix (C i).X (C i).X ℚ) ⊗ₖ _ * 1 ⊗ₖ _ = 0
    rw [← mul_kronecker_mul, indMat_mul_indMat, show (indMat fun a ↦ S i a ∧ S' i a) = 0 by
      simp [indMat, hS], kronecker_zero]
  have h₀ := h.blocks.cls_eq_cls_cut_add π (h.isReducing_indHom π fun _ a ↦ a = 0)
    (h.isReducing_indHom π fun _ a ↦ ¬a = 0) (hsum _) (horth _ _ fun _ _ h ↦ h.1 h.2)
    (horth _ _ fun _ _ h ↦ h.2 h.1)
  have h₁ := h.blocks.cls_eq_cls_cut_add π (h.isReducing_indHom π fun i a ↦ a = Fin.last (k i))
    (h.isReducing_indHom π fun i a ↦ ¬a = Fin.last (k i)) (hsum _)
    (horth _ _ fun _ _ h ↦ h.1 h.2) (horth _ _ fun _ _ h ↦ h.2 h.1)
  have hsh : LTheory.Lconc.cls ((h.blocks.toSymPoincare π).cut
      (h.isReducing_indHom π fun i a ↦ ¬a = Fin.last (k i))) =
      LTheory.Lconc.cls ((h.blocks.toSymPoincare π).cut (h.isReducing_indHom π fun _ a ↦ ¬a = 0)) := by
    refine h.blocks.cls_cut_eq_cls_cut π h.blocks _ _ (h.shiftHom hstep) (h.shiftTHom hstep)
      (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) fun i ↦ ?_ <;>
      simp only [indHom, shiftHom, shiftTHom, blocksMap_f, BasedComplex.SymDuality.blocks_hom_f,
        ← kroneckerMap_transpose, transpose_one, ← mul_kronecker_mul, Matrix.one_mul,
        Matrix.mul_one]
    · rw [shiftMat_mul_indMat, indMat_mul_shiftMat]
    · rw [transpose_shiftMat_mul_indMat, indMat_mul_transpose_shiftMat]
    · rw [transpose_mul_shiftMat]
    · rw [shiftMat_mul_transpose]
    · rw [← Matrix.mul_assoc, shiftMat_mul_indMat, shiftMat_mul_transpose]
  have := h₀.symm.trans h₁
  rw [← hsh] at this
  rw [h.cls_apply_eq π, h.cls_apply_eq π]
  exact add_right_cancel this

theorem cls_eq_of_steps (hstep : Tendsto (fun i ↦ ⨆ (j : Fin (k i)) (σ),
      edist (ℓ i j.succ σ) (ℓ i j.castSucc σ)) atTop (𝓝 0)) :
    LTheory.Lconc.cls ((h.apply fun _ ↦ 0).toAsymptotic π) =
      LTheory.Lconc.cls ((h.apply fun i ↦ Fin.last (k i)).toAsymptotic π) := by
  rw [BasedComplex.IsControlledDuality.cls_toAsymptotic, BasedComplex.IsControlledDuality.cls_toAsymptotic,
    h.cls_eq_of_steps_obj π hstep]

end IsUnifControlledDuality

end Telescope

section Relabel

variable {X K T : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace K]

theorem PropTendsto.iSup_comp {C D : ℕ → Cubical.BasedComplex} {u : ∀ i, Matrix (D i).X (C i).X ℚ}
    {a : ∀ i, (C i).X → K} {b : ∀ i, (D i).X → K} (hu : BasedComplex.PropTendsto u a b) {g : T → K → X}
    (hg : UniformEquicontinuous g) :
    Tendsto (fun i ↦ ⨆ t, HSFormal.prop (u i) (fun σ ↦ g t (a i σ)) fun κ ↦ g t (b i κ)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ, hδ, hg⟩ :=
    (uniformity_basis_edist.uniformEquicontinuous_iff uniformity_basis_edist).1 hg ε hε
  filter_upwards [hu.eventually (gt_mem_nhds hδ)] with i hi
  exact iSup_le fun t ↦ prop_le_iff.mpr fun κ σ h ↦
    (hg _ _ ((edist_le_prop h).trans_lt hi) t).le

variable {C : ℕ → Cubical.BasedComplex} {N : ℕ} {hN : ∀ i, (C i).DimLE N}
  {Φ : ∀ i, BasedComplex.SymDuality (C i) N (hN i)} {c : ∀ i, (C i).X → K}

theorem IsControlledDuality.unifComp (hc : BasedComplex.IsControlledDuality Φ c) {g : T → K → X}
    (hg : UniformEquicontinuous g) :
    IsUnifControlledDuality Φ fun i t σ ↦ g t (c i σ) :=
  ⟨hc.d.iSup_comp hg, hc.hom.iSup_comp hg, hc.inv.iSup_comp hg, hc.homInv.iSup_comp hg,
    hc.invHom.iSup_comp hg⟩

theorem IsControlledDuality.comp (hc : BasedComplex.IsControlledDuality Φ c) {f : K → X}
    (hf : UniformContinuous f) : BasedComplex.IsControlledDuality Φ fun i σ ↦ f (c i σ) :=
  ⟨.of_uniformContinuous hf hc.d, .of_uniformContinuous hf hc.hom,
    .of_uniformContinuous hf hc.inv, .of_uniformContinuous hf hc.homInv,
    .of_uniformContinuous hf hc.invHom⟩

theorem IsUnifControlledDuality.comp {T : ℕ → Type*} {T' : ℕ → Type*}
    {ℓ : ∀ i, T i → (C i).X → X} (h : IsUnifControlledDuality Φ ℓ) (f : ∀ i, T' i → T i) :
    IsUnifControlledDuality Φ fun i t ↦ ℓ i (f i t) where
  d := tendsto_zero_of_le h.d fun i ↦ iSup_le fun t ↦
    le_iSup (fun t ↦ HSFormal.prop (C i).d (ℓ i t) (ℓ i t)) (f i t)
  hom := tendsto_zero_of_le h.hom fun i ↦ iSup_le fun t ↦
    le_iSup (fun t ↦ HSFormal.prop (Φ i).hom.f (ℓ i t) (ℓ i t)) (f i t)
  inv := tendsto_zero_of_le h.inv fun i ↦ iSup_le fun t ↦
    le_iSup (fun t ↦ HSFormal.prop (Φ i).inv.f (ℓ i t) (ℓ i t)) (f i t)
  homInv := tendsto_zero_of_le h.homInv fun i ↦ iSup_le fun t ↦
    le_iSup (fun t ↦ HSFormal.prop (Φ i).homInv.h (ℓ i t) (ℓ i t)) (f i t)
  invHom := tendsto_zero_of_le h.invHom fun i ↦ iSup_le fun t ↦
    le_iSup (fun t ↦ HSFormal.prop (Φ i).invHom.h (ℓ i t) (ℓ i t)) (f i t)

end Relabel

private def unitTick (k j : ℕ) : unitInterval := Set.projIcc 0 1 zero_le_one (j / k)

theorem unitTick_zero (k : ℕ) : unitTick k 0 = 0 := by
  simp [unitTick, Set.projIcc_left]

theorem unitTick_self {k : ℕ} (hk : k ≠ 0) : unitTick k k = 1 := by
  rw [unitTick, div_self (Nat.cast_ne_zero.2 hk : (k : ℝ) ≠ 0), Set.projIcc_right]
  rfl

theorem edist_unitTick_succ_le (k j : ℕ) :
    edist (unitTick k (j + 1)) (unitTick k j) ≤ ENNReal.ofReal (1 / k) := by
  rw [edist_dist, Subtype.dist_eq, Real.dist_eq]
  refine ENNReal.ofReal_le_ofReal ((Set.abs_projIcc_sub_projIcc _).trans_eq ?_)
  push_cast
  rw [← sub_div, add_sub_cancel_left, abs_of_nonneg (by positivity)]

section Homotopy

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  (π : ∀ i, G i →* H) {X : Type} [MulAction H X] [PseudoEMetricSpace X] [IsIsometricSMul H X]
  {C : ℕ → Cubical.BasedComplex} {N : ℕ} {hN : ∀ i, (C i).DimLE N} {Φ : ∀ i, BasedComplex.SymDuality (C i) N (hN i)}

theorem IsUnifControlledDuality.cls_eq_of_homotopy {ℓ : ∀ i, unitInterval → (C i).X → X}
    (h : IsUnifControlledDuality Φ ℓ)
    (hℓ : UniformEquicontinuous fun p : (Σ i, (C i).X) ↦ fun t ↦ ℓ p.1 t p.2) :
    LTheory.Lconc.cls ((h.apply fun _ ↦ 0).toAsymptotic π) =
      LTheory.Lconc.cls ((h.apply fun _ ↦ 1).toAsymptotic π) := by
  have hτ := h.comp fun i (j : Fin (i + 1 + 1)) ↦ unitTick (i + 1) j
  have hstep : Tendsto (fun i ↦ ⨆ (j : Fin (i + 1)) (σ), edist (ℓ i (unitTick (i + 1) j.succ) σ)
      (ℓ i (unitTick (i + 1) j.castSucc) σ)) atTop (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hℓδ⟩ :=
      (uniformity_basis_edist.uniformEquicontinuous_iff uniformity_basis_edist).1 hℓ ε hε
    have h₀ : Tendsto (fun i : ℕ ↦ ENNReal.ofReal (1 / ((i + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal ((tendsto_one_div_add_atTop_nhds_zero_nat).congr
        fun i ↦ by push_cast; rfl)
    filter_upwards [(tendsto_order.1 h₀).2 δ hδ] with i hi
    refine iSup₂_le fun j σ ↦ (hℓδ _ _ ?_ ⟨i, σ⟩).le
    rw [Fin.val_succ, Fin.val_castSucc]
    exact (edist_unitTick_succ_le _ _).trans_lt hi
  have := hτ.cls_eq_of_steps π hstep
  rwa [BasedComplex.IsControlledDuality.cls_toAsymptotic_congr π (hτ.apply fun _ ↦ 0) (h.apply fun _ ↦ 0)
      (funext fun i ↦ by rw [Fin.val_zero, unitTick_zero]),
    BasedComplex.IsControlledDuality.cls_toAsymptotic_congr π (hτ.apply fun i ↦ Fin.last (i + 1))
      (h.apply fun _ ↦ 1)
      (funext fun i ↦ by rw [Fin.val_last, unitTick_self (Nat.succ_ne_zero i)])] at this

theorem IsControlledDuality.cls_eq_of_homotopic {K : Type*} [PseudoEMetricSpace K]
    [CompactSpace K] {c : ∀ i, (C i).X → K} (hc : BasedComplex.IsControlledDuality Φ c) {f₀ f₁ : C(K, X)}
    (hf : f₀.Homotopic f₁) (h₀ : BasedComplex.IsControlledDuality Φ fun i σ ↦ f₀ (c i σ))
    (h₁ : BasedComplex.IsControlledDuality Φ fun i σ ↦ f₁ (c i σ)) :
    LTheory.Lconc.cls (h₀.toAsymptotic π) = LTheory.Lconc.cls (h₁.toAsymptotic π) := by
  obtain ⟨F⟩ := hf
  have hF := EMetric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous F.continuous)
  have hg : UniformEquicontinuous fun (t : unitInterval) (x : K) ↦ F (t, x) :=
    (uniformity_basis_edist.uniformEquicontinuous_iff uniformity_basis_edist).2 fun ε hε ↦
      let ⟨δ, hδ, h⟩ := hF ε hε
      ⟨δ, hδ, fun x y hxy t ↦ h (by simpa [Prod.edist_eq] using hxy)⟩
  have hU := hc.unifComp hg
  have := hU.cls_eq_of_homotopy π
    ((uniformity_basis_edist.uniformEquicontinuous_iff uniformity_basis_edist).2 fun ε hε ↦
      let ⟨δ, hδ, h⟩ := hF ε hε
      ⟨δ, hδ, fun s t hst p ↦ h (by simpa [Prod.edist_eq] using hst)⟩)
  rwa [BasedComplex.IsControlledDuality.cls_toAsymptotic_congr π _ h₀ (funext fun i ↦ funext fun σ ↦
      F.apply_zero _),
    BasedComplex.IsControlledDuality.cls_toAsymptotic_congr π _ h₁ (funext fun i ↦ funext fun σ ↦
      F.apply_one _)] at this

end Homotopy

section Torus

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  (π : ∀ i, G i →* H) {X : Type} [MulAction H X] [PseudoEMetricSpace X] [IsIsometricSMul H X]
  (L : ℝ) [Fact (0 < L)] (n : ℕ) {m : ℕ → ℕ} [∀ i, NeZero (m i)]

theorem torusCP.isControlledDuality (hm : Tendsto m atTop atTop) :
    BasedComplex.IsControlledDuality (fun i ↦ BasedComplex.torusCP.duality (m i) n)
      fun i q ↦ BasedComplex.torus.center L (m i) n q.1 where
  d := tendsto_zero_of_le (tendsto_ofReal_mesh L hm) fun i ↦
    (BasedComplex.torusCP.prop_d_le L (m i) n).trans (BasedComplex.torus.le_mesh L (m i))
  hom := tendsto_zero_of_le (tendsto_ofReal_mesh L hm) fun i ↦
    (BasedComplex.torusCP.propLE L (m i) n).hom.trans (BasedComplex.torus.le_mesh L (m i))
  inv := tendsto_zero_of_le (tendsto_ofReal_mesh L hm) fun i ↦
    (BasedComplex.torusCP.propLE L (m i) n).inv.trans (BasedComplex.torus.le_mesh L (m i))
  homInv := tendsto_zero_of_le (tendsto_ofReal_mesh L hm) fun i ↦
    (BasedComplex.torusCP.propLE L (m i) n).homInv
  invHom := tendsto_zero_of_le (tendsto_ofReal_mesh L hm) fun i ↦
    (BasedComplex.torusCP.propLE L (m i) n).invHom

theorem torusCP.cls_eq_of_homotopic (hm : Tendsto m atTop atTop)
    {f₀ f₁ : C(Fin n → AddCircle L, X)} (hf : f₀.Homotopic f₁) :
    LTheory.Lconc.cls (((BasedComplex.torusCP.isControlledDuality L n hm).comp
        (CompactSpace.uniformContinuous_of_continuous f₀.continuous)).toAsymptotic π) =
      LTheory.Lconc.cls (((BasedComplex.torusCP.isControlledDuality L n hm).comp
        (CompactSpace.uniformContinuous_of_continuous f₁.continuous)).toAsymptotic π) :=
  (BasedComplex.torusCP.isControlledDuality L n hm).cls_eq_of_homotopic π hf _ _

end Torus

end BasedComplex

end HSFormal.Cubical
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.LocalizationSupport
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive Filter Topology Metric HSFormal.MVNilpotence
  HSFormal.AsymptoticCategory HSFormal.AsymptoticObject
open scoped ENNReal Pointwise

noncomputable section

variable {H : Type} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  {π : ∀ i, G i →* H} {X : Type} [MulAction H X] [PseudoEMetricSpace X]

section Support

variable (H) in

protected def IsClosedInv (S : Set X) : Prop := IsClosed S ∧ ∀ h : H, h • S = S

theorem IsClosedInv.union {S T : Set X} (hS : LTheory.IsClosedInv H S) (hT : LTheory.IsClosedInv H T) :
    LTheory.IsClosedInv H (S ∪ T) :=
  ⟨hS.1.union hT.1, fun h ↦ by rw [Set.smul_set_union, hS.2, hT.2]⟩

theorem IsClosedInv.inter {S T : Set X} (hS : LTheory.IsClosedInv H S) (hT : LTheory.IsClosedInv H T) :
    LTheory.IsClosedInv H (S ∩ T) :=
  ⟨hS.1.inter hT.1, fun h ↦ by rw [Set.smul_set_inter, hS.2, hT.2]⟩

protected abbrev supportIncl {S T : Set X} (h : S ⊆ T) :
    (LTheory.supportKaroubiFiltration π S).sub ⟶ (LTheory.supportKaroubiFiltration π T).sub :=
  (LTheory.asymptoticInvCat π X).subMap fun _ hP ↦ AsymptoticObject.IsSupported.mono h hP

theorem inIdeal_inter [CompactSpace X] {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    {P Q : HSFormal.AsymptoticCategory π X} (hP : AsymptoticCategory.supportProperty A P) (hQ : AsymptoticCategory.supportProperty A Q)
    {f : P ⟶ Q} (h : AsymptoticCategory.InIdeal B f) : AsymptoticCategory.InIdeal (A ∩ B) f := by
  obtain ⟨f, rfl⟩ := exists_rep f
  rw [inIdeal_map_iff] at h ⊢
  exact tendsto_endpointDist_inter hA hB f.1
    (tendsto_zero_of_le (by simpa using hQ.max hP) (endpointDist_le_of_supported f.1)) h

theorem eq_zero_of_inIdeal_empty {P Q : HSFormal.AsymptoticCategory π X} {f : P ⟶ Q}
    (h : AsymptoticCategory.InIdeal (∅ : Set X) f) : f = 0 := by
  obtain ⟨W, hW, u, v, rfl⟩ := h
  have hz : IsZero W := isZero_of_isSupported_empty hW
  rw [hz.eq_of_tgt u 0, zero_comp]

theorem exists_split [IsIsometricSMul H X] {A B : Set X} (hAinv : ∀ h : H, h • A = A)
    (hBinv : ∀ h : H, h • B = B) (P : HSFormal.AsymptoticCategory π X) (hP : AsymptoticCategory.supportProperty (A ∪ B) P) :
    ∃ (M : HSFormal.AsymptoticCategory π X) (_ : AsymptoticCategory.supportProperty A M) (u : M ⟶ P) (v : P ⟶ M),
      HSFormal.AsymptoticCategory.transpose u = v ∧ u ≫ v = 𝟙 M ∧ AsymptoticCategory.InIdeal B (v ≫ u - 𝟙 P) := by
  classical
  set N := P.as
  have hinv {S : Set X} (hS : ∀ h : H, h • S = S) (i : ℕ) (b : Fin (N.rank i) × G i) :
      infEDist (N.fullLabel i b) S = infEDist (N.label i b.1) S := by
    conv_lhs => rw [← hS (π i b.2)]
    exact infEDist_smul _ _ _
  have hmin (i : ℕ) (b : Fin (N.rank i) × G i) :
      min (infEDist (N.label i b.1) A) (infEDist (N.label i b.1) B) ≤ N.supportDist (A ∪ B) i := by
    rw [← infEDist_union, ← hinv (fun h ↦ by rw [Set.smul_set_union, hAinv, hBinv]) i b]
    exact infEDist_le_supportDist i b
  let Pr : ∀ i, Fin (N.rank i) → Prop := fun i k ↦
    infEDist (N.label i k) A ≤ infEDist (N.label i k) B
  refine ⟨AsymptoticCategory.functor.obj (N.restrict Pr), ?_, AsymptoticCategory.functor.map (N.restrictEmb Pr).incl,
    AsymptoticCategory.functor.map (N.restrictEmb Pr).proj, ?_, ?_, ?_⟩
  · refine tendsto_zero_of_le hP fun i ↦ iSup_le fun b ↦ ?_
    set k := (N.restrictEmb Pr).toFun i b.1
    have hk : Pr i k := (N.mem_range_restrictEmb Pr i k).mp ⟨b.1, rfl⟩
    have h := hmin i (k, b.2)
    rw [min_eq_left hk, ← hinv hAinv i (k, b.2)] at h
    exact h
  · rw [transpose_map, AsymptoticObject.OrbitEmbedding.transpose_incl]
  · rw [← Functor.map_comp, AsymptoticObject.OrbitEmbedding.incl_proj]
    rfl
  · rw [← Functor.map_comp, restrict_proj_incl]
    change AsymptoticCategory.InIdeal B (AsymptoticCategory.functor.map _ - AsymptoticCategory.functor.map (𝟙 N))
    rw [← Functor.map_sub, inIdeal_map_iff]
    refine tendsto_zero_of_le hP fun i ↦ endpointDist_le_iff.mpr fun c a hca ↦ ?_
    have hc : c = a ∧ ¬ Pr i a.1 := by
      by_cases hca' : c = a
      · subst hca'
        by_cases hPr : Pr i c.1
        · simp [hPr] at hca
        · exact ⟨rfl, hPr⟩
      · simp [Matrix.diagonal_apply_ne _ hca', Matrix.one_apply_ne hca'] at hca
    obtain ⟨rfl, hPr⟩ := hc
    have h := hmin i c
    rw [min_eq_right (not_le.mp hPr).le, ← hinv hBinv i c] at h
    exact ⟨h, h⟩

theorem isSupported_univ (P : HSFormal.AsymptoticCategory π X) : AsymptoticCategory.supportProperty Set.univ P :=
  tendsto_zero_of_forall_eq_zero fun _ ↦
    le_antisymm (iSup_le fun _ ↦ (infEDist_zero_of_mem (Set.mem_univ _)).le) bot_le

theorem isSupported_of_union_eq_univ {A B : Set X} (hcover : A ∪ B = Set.univ)
    (P : HSFormal.AsymptoticCategory π X) : AsymptoticCategory.supportProperty (A ∪ B) P :=
  hcover ▸ isSupported_univ P

end Support

section Excision

variable [CompactSpace X] [IsIsometricSMul H X] {A B : Set X}

variable (π A B) in

protected abbrev excisionHom :
    LTheory.FiltrationHom (LTheory.supportRestrictFiltration π (A ∩ B) A) (LTheory.supportRestrictFiltration π B (A ∪ B)) :=
  (LTheory.supportKaroubiFiltration π (A ∩ B)).restrictMap (LTheory.supportKaroubiFiltration π B)
    (fun _ h ↦ AsymptoticObject.IsSupported.mono Set.inter_subset_right h)
    (fun _ h ↦ AsymptoticObject.IsSupported.mono Set.subset_union_left h)

theorem isUnitaryEquiv_excision (hA : LTheory.IsClosedInv H A) (hB : LTheory.IsClosedInv H B) :
    LTheory.IsUnitaryEquiv (LTheory.excisionHom π A B).quot :=
  LTheory.KaroubiFiltration.isUnitaryEquiv_restrictMap _ _
    (fun _ h ↦ AsymptoticObject.IsSupported.mono Set.inter_subset_left h)
    (fun _ h ↦ AsymptoticObject.IsSupported.mono Set.subset_union_right h)
    (fun _ hP hQ hf ↦ inIdeal_inter hA.1 hB.1 hP hQ hf) fun Y hY ↦ exists_split hA.2 hB.2 Y hY

variable (π A B) in

private abbrev exteriorExcisionHom :
    LTheory.FiltrationHom (LTheory.supportRestrictFiltration π (A ∩ B) A) (LTheory.supportKaroubiFiltration π B) :=
  (LTheory.supportKaroubiFiltration π (A ∩ B)).restrictTo (V := (LTheory.supportKaroubiFiltration π A).U)
    (LTheory.supportKaroubiFiltration π B) fun _ h ↦ AsymptoticObject.IsSupported.mono Set.inter_subset_right h

theorem isUnitaryEquiv_exteriorExcision (hA : LTheory.IsClosedInv H A) (hB : LTheory.IsClosedInv H B)
    (hcover : A ∪ B = Set.univ) : LTheory.IsUnitaryEquiv (exteriorExcisionHom π A B).quot :=
  LTheory.KaroubiFiltration.isUnitaryEquiv_restrictTo _ (fun _ h ↦ AsymptoticObject.IsSupported.mono Set.inter_subset_left h)
    (fun _ hP hQ hf ↦ inIdeal_inter hA.1 hB.1 hP hQ hf)
    fun Y ↦ exists_split hA.2 hB.2 Y (isSupported_of_union_eq_univ hcover Y)

variable {S Y Z : Set X}

theorem isUnitaryEquiv_sep (hY : LTheory.IsClosedInv H Y) (hZ : LTheory.IsClosedInv H Z) (hYS : Y ⊆ S)
    (hZS : Z ⊆ S) (hS : S ⊆ Y ∪ Z) (hYZ : Disjoint Y Z) :
    LTheory.IsUnitaryEquiv (LTheory.supportIncl (π := π) hYS ≫ (LTheory.supportRestrictFiltration π Z S).proj) :=
  LTheory.KaroubiFiltration.isUnitaryEquiv_subMap_proj _ (fun _ h ↦ AsymptoticObject.IsSupported.mono hZS h)
    (fun _ hP hQ hf ↦ eq_zero_of_inIdeal_empty (hYZ.inter_eq ▸ inIdeal_inter hY.1 hZ.1 hP hQ hf))
    fun P hP ↦ exists_split hY.2 hZ.2 P (AsymptoticObject.IsSupported.mono hS hP)

protected def projSep (𝕃 : LTheory.LowerLTheory) (hY : LTheory.IsClosedInv H Y) (hZ : LTheory.IsClosedInv H Z) (hYS : Y ⊆ S)
    (hZS : Z ⊆ S) (hS : S ⊆ Y ∪ Z) (hYZ : Disjoint Y Z) (n : ℤ) :
    𝕃.L (LTheory.supportKaroubiFiltration π S).sub n →+ 𝕃.L (LTheory.supportKaroubiFiltration π Y).sub n :=
  𝕃.projSepOf _ (isUnitaryEquiv_sep hY hZ hYS hZS hS hYZ) n

theorem projSep_incl (𝕃 : LTheory.LowerLTheory) (hY : LTheory.IsClosedInv H Y) (hZ : LTheory.IsClosedInv H Z)
    (hYS : Y ⊆ S) (hZS : Z ⊆ S) (hS : S ⊆ Y ∪ Z) (hYZ : Disjoint Y Z) (n : ℤ)
    (x : 𝕃.L (LTheory.supportKaroubiFiltration π Y).sub n) :
    LTheory.projSep 𝕃 hY hZ hYS hZS hS hYZ n (𝕃.map (LTheory.supportIncl hYS) n x) = x :=
  𝕃.projSepOf_subMap _ _ n x

omit [CompactSpace X] [IsIsometricSMul H X] in
variable (π) in

theorem isLES_support (𝕃 : LTheory.LowerLTheory) (hYA : Y ⊆ A) :
    MVNilpotence.IsLES (fun n ↦ 𝕃.map (LTheory.supportIncl (π := π) hYA) n)
      (fun n ↦ 𝕃.map (LTheory.supportRestrictFiltration π Y A).proj n)
      (fun n ↦ (𝕃.map (LTheory.supportRestrictSubIso (π := π) hYA).hom n).comp
        (𝕃.bdry (LTheory.supportRestrictFiltration π Y A) n)) :=
  𝕃.isLES_iso _ _ _ (LTheory.KaroubiFiltration.restrictSubIso_hom_comp _)

variable (π) in

private def bdry41 (𝕃 : LTheory.LowerLTheory) (hA : LTheory.IsClosedInv H A) (hB : LTheory.IsClosedInv H B)
    (hcover : A ∪ B = Set.univ) (n : ℤ) :
    𝕃.L (LTheory.asymptoticInvCat π X) (n + 1) →+ 𝕃.L (LTheory.supportKaroubiFiltration π (A ∩ B)).sub n :=
  𝕃.mvBdryOf (exteriorExcisionHom π A B) (isUnitaryEquiv_exteriorExcision hA hB hcover)
    (LTheory.supportRestrictSubIso (π := π) (Set.inter_subset_left : A ∩ B ⊆ A)) n

theorem isLES_bdry41 (𝕃 : LTheory.LowerLTheory) (hA : LTheory.IsClosedInv H A) (hB : LTheory.IsClosedInv H B)
    (hcover : A ∪ B = Set.univ) :
    MVNilpotence.IsLES (MVNilpotence.mvIn (fun n ↦ 𝕃.map (LTheory.supportIncl (π := π) (Set.inter_subset_left : A ∩ B ⊆ A)) n)
        (fun n ↦ 𝕃.map (LTheory.supportIncl (π := π) (Set.inter_subset_right : A ∩ B ⊆ B)) n))
      (MVNilpotence.mvOut (fun n ↦ 𝕃.map (LTheory.supportKaroubiFiltration π B).incl n)
        (fun n ↦ 𝕃.map (LTheory.supportKaroubiFiltration π A).incl n))
      (bdry41 π 𝕃 hA hB hcover) :=
  𝕃.isLES_mayerVietoris_restrictTo (F := LTheory.supportKaroubiFiltration π (A ∩ B))
    (F' := LTheory.supportKaroubiFiltration π B) (V := (LTheory.supportKaroubiFiltration π A).U)
    (fun _ h ↦ AsymptoticObject.IsSupported.mono Set.inter_subset_right h)
    (fun _ h ↦ AsymptoticObject.IsSupported.mono Set.inter_subset_left h)
    (isUnitaryEquiv_exteriorExcision hA hB hcover)

variable (π) in

private def relabelEquiv (𝕃 : LTheory.LowerLTheory) (S : SubMulAction H X) (hS : IsClosed (S : Set X))
    [Nonempty S] (n : ℤ) :
    𝕃.L (LTheory.asymptoticInvCat π S) n ≃+ 𝕃.L (LTheory.supportKaroubiFiltration π (S : Set X)).sub n :=
  haveI : CompactSpace S := isCompact_iff_compactSpace.mp hS.isCompact
  𝕃.equivOf (relabelInvCatHom_equiv (π := π) (j := ((↑) : S → X))
    (fun h y ↦ SubMulAction.val_smul h y) (fun _ _ ↦ rfl) Subtype.range_coe) n

end Excision

theorem bdLift_map_supportRestrictSubIso {Y Y' A : Set X} (hYY' : Y ⊆ Y') (hYA : Y ⊆ A)
    (hY'A : Y' ⊆ A) {N : ℤ} (V : LTheory.SymPair (LTheory.supportKaroubiFiltration π A).sub.inv N)
    (hY : ∀ r, (LTheory.supportRestrictFiltration π Y A).U (V.bd.C.X r)) :
    ((V.bdLift _ hY).map (LTheory.supportRestrictSubIso (π := π) hYA).hom).map (LTheory.supportIncl hYY') =
      (V.bdLift (LTheory.supportRestrictFiltration π Y' A) fun r ↦ AsymptoticObject.IsSupported.mono hYY' (hY r)).map
        (LTheory.supportRestrictSubIso (π := π) hY'A).hom :=
  LTheory.KaroubiFiltration.bdLift_map_restrictSubIso _ _ _ V hY

section Cut

variable [CompactSpace X] [IsIsometricSMul H X] {A B Z : Set X} (𝕃 : LTheory.LowerLTheory)
  (hA : LTheory.IsClosedInv H A) (hB : LTheory.IsClosedInv H B) (hZ : LTheory.IsClosedInv H Z)
  (hcover : A ∪ B = Set.univ) (hZA : Z ⊆ A) (hZB : Disjoint Z B)

protected def cutBdry (n : ℤ) :
    𝕃.L (LTheory.exteriorInvCat π Z) (n + 1) →+ 𝕃.L (LTheory.supportKaroubiFiltration π (A ∩ B)).sub n :=
  (LTheory.projSep 𝕃 (hA.inter hB) hZ (Set.inter_subset_inter_right A Set.subset_union_left)
    (Set.subset_inter hZA Set.subset_union_right)
    (fun _ ⟨hxA, hx⟩ ↦ hx.elim (fun hxB ↦ Or.inl ⟨hxA, hxB⟩) Or.inr)
    (hZB.symm.mono_left Set.inter_subset_right) n).comp
  ((𝕃.map (LTheory.supportRestrictSubIso (π := π) (Set.inter_subset_left : A ∩ (B ∪ Z) ⊆ A)).hom n).comp
  (𝕃.cutOf (isUnitaryEquiv_exteriorExcision hA (hB.union hZ)
    (by rw [← Set.union_assoc, hcover, Set.univ_union]))
    (LTheory.supportFiltrationHom (π := π) (Set.subset_union_right : Z ⊆ B ∪ Z)).quot n))

theorem cutBdry_cls {N : ℤ} (X : LTheory.SymPair (LTheory.supportKaroubiFiltration π A).sub.inv N)
    (hY : ∀ r, (LTheory.supportRestrictFiltration π (A ∩ B) A).U (X.bd.C.X r))
    (Q : LTheory.SymPoincare (LTheory.exteriorInvCat π Z).inv (N + 1))
    (hQ : LTheory.SymPoincare.Isometric ((X.map (exteriorExcisionHom π A (B ∪ Z)).toHom).toQuot
      (LTheory.supportKaroubiFiltration π (B ∪ Z)) fun r ↦ AsymptoticObject.IsSupported.mono
        (Set.inter_subset_right.trans Set.subset_union_left) (hY r))
      (Q.map (LTheory.supportFiltrationHom (π := π) (Set.subset_union_right : Z ⊆ B ∪ Z)).quot)) :
    LTheory.cutBdry 𝕃 hA hB hZ hcover hZA hZB N (𝕃.cls _ (N + 1) (LTheory.Lconc.cls Q)) =
      𝕃.bsign N • 𝕃.cls _ N (LTheory.Lconc.cls ((X.bdLift (LTheory.supportRestrictFiltration π (A ∩ B) A) hY).map
        (LTheory.supportRestrictSubIso (π := π) (Set.inter_subset_left : A ∩ B ⊆ A)).hom)) := by
  have hYS : A ∩ B ⊆ A ∩ (B ∪ Z) := Set.inter_subset_inter_right A Set.subset_union_left
  have hU₁ : ∀ r, (LTheory.supportRestrictFiltration π (A ∩ (B ∪ Z)) A).U (X.bd.C.X r) :=
    fun r ↦ AsymptoticObject.IsSupported.mono hYS (hY r)
  simp only [LTheory.cutBdry, LTheory.LowerLTheory.cutOf, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  erw [← 𝕃.cls_map, LTheory.Lconc.map_cls,
    𝕃.bdry_symm_cls (exteriorExcisionHom π A (B ∪ Z)) _ (fun _ _ ↦ rfl) X hU₁ _ hQ,
    Units.smul_def, map_zsmul, map_zsmul, Units.smul_def, ← 𝕃.cls_map, LTheory.Lconc.map_cls,
    ← bdLift_map_supportRestrictSubIso hYS Set.inter_subset_left Set.inter_subset_left X hY,
    ← LTheory.Lconc.map_cls, 𝕃.cls_map, projSep_incl]

end Cut

section MV

variable [CompactSpace X] [IsIsometricSMul H X]

variable (H X) in

private def ClosedInvariant : Type := {S : Set X // LTheory.IsClosedInv H S}

protected instance : Lattice (ClosedInvariant H X) :=
  Subtype.lattice (fun _ _ hS hT ↦ hS.union hT) fun _ _ hS hT ↦ hS.inter hT

variable (π) in

protected def mvSystem (𝕃 : LTheory.LowerLTheory) : MVNilpotence.MVSystem (ClosedInvariant H X) where
  L S n := 𝕃.L (LTheory.supportKaroubiFiltration π S.1).sub n
  incl h n := 𝕃.map (LTheory.supportIncl h) n
  bdry A B n := 𝕃.mvBdryOf (LTheory.excisionHom π A.1 B.1) (isUnitaryEquiv_excision A.2 B.2)
    (LTheory.supportRestrictSubIso (π := π) (Set.inter_subset_left : A.1 ∩ B.1 ⊆ A.1)) n
  isLES A B := 𝕃.isLES_mayerVietoris_restrict (F := LTheory.supportKaroubiFiltration π (A.1 ∩ B.1))
    (F' := LTheory.supportKaroubiFiltration π B.1) (V := (LTheory.supportKaroubiFiltration π A.1).U)
    (V' := (LTheory.supportKaroubiFiltration π (A.1 ∪ B.1)).U)
    (fun _ h ↦ AsymptoticObject.IsSupported.mono Set.inter_subset_right h)
    (fun _ h ↦ AsymptoticObject.IsSupported.mono Set.subset_union_left h)
    (fun _ h ↦ AsymptoticObject.IsSupported.mono Set.inter_subset_left h)
    (fun _ h ↦ AsymptoticObject.IsSupported.mono Set.subset_union_right h) (isUnitaryEquiv_excision A.2 B.2)

theorem mvSystem_bdry_cls (𝕃 : LTheory.LowerLTheory) (A B : ClosedInvariant H X) {N : ℤ}
    (V : LTheory.SymPair (LTheory.supportKaroubiFiltration π A.1).sub.inv N)
    (hY : ∀ r, (LTheory.supportRestrictFiltration π (A.1 ∩ B.1) A.1).U (V.bd.C.X r))
    (P : LTheory.SymPoincare (LTheory.supportKaroubiFiltration π (A.1 ∪ B.1)).sub.inv (N + 1))
    (hP : LTheory.SymPoincare.Isometric ((V.map (LTheory.excisionHom π A.1 B.1).toHom).toQuot
      (LTheory.supportRestrictFiltration π B.1 (A.1 ∪ B.1)) fun r ↦
        (LTheory.excisionHom π A.1 B.1).map_mem _ (hY r))
      (P.map (LTheory.supportRestrictFiltration π B.1 (A.1 ∪ B.1)).proj)) :
    (LTheory.mvSystem π 𝕃).bdry A B N (𝕃.cls _ (N + 1) (LTheory.Lconc.cls P)) =
      𝕃.bsign N • 𝕃.cls _ N (LTheory.Lconc.cls ((V.bdLift _ hY).map
        (LTheory.supportRestrictSubIso (π := π) (Set.inter_subset_left : A.1 ∩ B.1 ⊆ A.1)).hom)) :=
  𝕃.mvBdryOf_cls _ _ _ V hY P hP

end MV

section Tensor

variable [CompactSpace X] [IsIsometricSMul H X] {Q : Type*} [Fintype Q] (ρ : H →* Equiv.Perm Q)

variable (π X) in

private def tensorHom : LTheory.asymptoticInvCat π X ⟶ LTheory.asymptoticInvCat π X :=
  AsymptoticCategory.tensorInv ρ

private abbrev supportTensorHom (S : Set X) :
    (LTheory.supportKaroubiFiltration π S).sub ⟶ (LTheory.supportKaroubiFiltration π S).sub :=
  (LTheory.asymptoticInvCat π X).subRestrict (LTheory.tensorHom π X ρ) fun _ h ↦ AsymptoticObject.IsSupported.tensorObj h

variable (π) in

private def tensorNatEnd (𝕃 : LTheory.LowerLTheory) : (LTheory.mvSystem (H := H) (X := X) π 𝕃).NatEnd where
  app S n := 𝕃.map (supportTensorHom ρ S.1) n
  incl_comm {S T} h n x := by
    change 𝕃.map _ n (𝕃.map _ n x) = 𝕃.map _ n (𝕃.map _ n x)
    refine (𝕃.map_comp_apply (supportTensorHom ρ S.1) (LTheory.supportIncl (π := π) h) n x).trans ?_
    refine Eq.trans ?_ (𝕃.map_comp_apply (LTheory.supportIncl (π := π) h) (supportTensorHom ρ T.1) n x).symm
    exact congrArg (𝕃.map · n x) (LTheory.InvCat.subRestrict_comp_subMap _ _ _ _)
  bdry_comm A B n x := 𝕃.mvBdryOf_restrict_comm (F := LTheory.supportKaroubiFiltration π (A.1 ∩ B.1))
    (F' := LTheory.supportKaroubiFiltration π B.1) (V := (LTheory.supportKaroubiFiltration π A.1).U)
    (V' := (LTheory.supportKaroubiFiltration π (A.1 ∪ B.1)).U) _ _ _ _ (LTheory.tensorHom π X ρ)
    (fun _ h ↦ AsymptoticObject.IsSupported.tensorObj h) (fun _ h ↦ AsymptoticObject.IsSupported.tensorObj h)
    (fun _ h ↦ AsymptoticObject.IsSupported.tensorObj h) (fun _ h ↦ AsymptoticObject.IsSupported.tensorObj h) n x

variable [Fintype H]

private def isFinSum_trivial (S : Set X) :
    LTheory.InvCat.IsFinSum (fun _ : H ↦ 𝟙 (LTheory.supportKaroubiFiltration π S).sub)
      (supportTensorHom (1 : H →* Equiv.Perm H) S) where
  inc q := AsymptoticCategory.sumIncl S q
  inc_star_self q P := (sumIncl_sumProj S q q P).trans (if_pos rfl)
  inc_star_ne q q' h P := (sumIncl_sumProj S q q' P).trans (if_neg h)
  total P := sum_sumProj_sumIncl S P

omit [CompactSpace X] [IsIsometricSMul H X] in

theorem map_supportTensorHom_tau [ContinuousConstSMul H X] (𝕃 : LTheory.LowerLTheory) {W₀ K S : Set X}
    (hW₀ : IsOpen W₀) (hdisj : ∀ h : H, h ≠ 1 → Disjoint (h • W₀) W₀) (hK : IsCompact K)
    (hKW : K ⊆ ⋃ h : H, h • W₀) (hSK : S ⊆ K) (n : ℤ) :
    𝕃.map (supportTensorHom (π := π) (HSFormal.tauAction H) S) n =
      (Fintype.card H : AddMonoid.End (𝕃.L (LTheory.supportKaroubiFiltration π S).sub n)) := by
  obtain ⟨e, he⟩ := exists_unitary_localTriv (π := π) hW₀ hdisj hK hKW hSK
  refine (𝕃.map_unitaryIso (Φ := supportTensorHom (HSFormal.tauAction H) S)
    (Ψ := supportTensorHom (1 : H →* Equiv.Perm H) S) ⟨e, he⟩ n).trans
    ((𝕃.map_finSum (isFinSum_trivial S) n).trans (AddMonoidHom.ext fun x ↦ ?_))
  erw [AddMonoid.End.natCast_apply]
  simp [𝕃.map_id]

omit [CompactSpace X] [IsIsometricSMul H X] [Fintype H] in
theorem pow_eq_zero_of_semiconj {M N : Type*} [AddCommGroup M] [AddCommGroup N] (E : M ≃+ N)
    {f : AddMonoid.End M} {g : AddMonoid.End N} (h : ∀ x, g (E x) = E (f x)) {s : ℕ}
    (hf : f ^ s = 0) : g ^ s = 0 := by
  have hsc : Function.Semiconj E f g := fun x ↦ (h x).symm
  refine AddMonoidHom.ext fun y ↦ ?_
  obtain ⟨x, rfl⟩ := E.surjective y
  have := hsc.iterate_right s x
  rw [← AddMonoid.End.coe_pow, ← AddMonoid.End.coe_pow, hf] at this
  exact this.symm.trans (map_zero E)

omit [CompactSpace X] [IsIsometricSMul H X] [Fintype H] in
theorem natSub_semiconj {M N : Type*} [AddCommGroup M] [AddCommGroup N] (E : M ≃+ N) (p : ℕ)
    {f : AddMonoid.End M} {g : AddMonoid.End N} (h : ∀ x, g (E x) = E (f x)) (x : M) :
    ((p : AddMonoid.End N) - g) (E x) = E (((p : AddMonoid.End M) - f) x) := by
  change p • E x - g (E x) = E (p • x - f x)
  rw [map_sub, map_nsmul, h]

variable (π) in

theorem lemma_6_2 [ContinuousConstSMul H X] (𝕃 : LTheory.LowerLTheory) {s : ℕ} (hs : 0 < s)
    (T : Fin s → Set X) (hT : ∀ a, LTheory.IsClosedInv H (T a)) (hcover : ⋃ a, T a = Set.univ)
    (W₀ : Fin s → Set X) (hW₀ : ∀ a, IsOpen (W₀ a))
    (hdisj : ∀ a, ∀ h : H, h ≠ 1 → Disjoint (h • W₀ a) (W₀ a))
    (hTW : ∀ a, T a ⊆ ⋃ h : H, h • W₀ a) (n : ℤ) :
    ((Fintype.card H : AddMonoid.End (𝕃.L (LTheory.asymptoticInvCat π X) n)) -
      𝕃.mapEnd (LTheory.tensorHom π X (HSFormal.tauAction H)) n) ^ s = 0 := by
  let top : ClosedInvariant H X := ⟨Set.univ, isClosed_univ, fun _ ↦ Set.smul_set_univ⟩
  have hX : IsLUB (Set.range fun a ↦ (⟨T a, hT a⟩ : ClosedInvariant H X)) top := by
    refine ⟨?_, fun U hU x _ ↦ ?_⟩
    · rintro _ ⟨a, rfl⟩
      exact Set.subset_univ (T a)
    · obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hcover.symm ▸ Set.mem_univ x : x ∈ ⋃ a, T a)
      exact hU ⟨a, rfl⟩ ha
  have h := (tensorNatEnd π (HSFormal.tauAction H) 𝕃).natSub_pow_eq_zero (Fintype.card H) hs _ hX
    (fun a S hS n ↦ map_supportTensorHom_tau 𝕃 (hW₀ a) (hdisj a) (hT a).1.isCompact (hTW a) hS n) n
  refine pow_eq_zero_of_semiconj (𝕃.mapIso (LTheory.InvCat.subTopIso _ isSupported_univ) n)
    (natSub_semiconj _ _ fun x ↦ ?_) h
  change 𝕃.map _ n (𝕃.map _ n x) = 𝕃.map _ n (𝕃.map _ n x)
  erw [LTheory.LowerLTheory.map_comp_apply, LTheory.LowerLTheory.map_comp_apply, ← LTheory.InvCat.subTopIso_hom_comp]

end Tensor

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Bridges
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

open CategoryTheory HSFormal.LTheory HSFormal.Compression
open scoped Matrix Kronecker

noncomputable section

namespace HSFormal.FixedData

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {M : Type*} [TopologicalSpace M] [AddAction ℤ_[p] M]
  (d : HSFormal.FixedData p n M)

protected def toTailGroups : HSFormal.TailGroups p d.Cp where
  G := d.G
  π := d.π
  isCyclic _ := inferInstance
  isPGroup i := IsPGroup.of_card (n := i + 1) (d.natCard_G i)
  surjective := d.π_surjective

@[simp] lemma toTailGroups_G : d.toTailGroups.G = d.G := rfl

@[simp] lemma toTailGroups_π (i : ℕ) : d.toTailGroups.π i = d.π i := rfl

lemma control_Cp : d.control.Cp = d.Cp := rfl

end HSFormal.FixedData

namespace HSFormal.LTheory.PermRep

open HSFormal.Cubical

section MatReal

variable (G S : Type) [Group G] [MulAction G S] [Fintype S] [DecidableEq S]

protected def kronOne {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix κ ι ℚ) :
    Matrix (Fin (Fintype.card κ) × S) (Fin (Fintype.card ι) × S) ℚ :=
  A.submatrix (Fintype.equivFin κ).symm (Fintype.equivFin ι).symm ⊗ₖ (1 : Matrix S S ℚ)

omit [Fintype S] in
lemma kronOne_mem {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix κ ι ℚ) :
    PermRep.kronOne S A ∈ PermRep.homSubmodule (G := G) ⟨Fintype.card ι⟩ ⟨Fintype.card κ⟩ := fun g i s j t ↦ by
  simp [PermRep.kronOne, Matrix.one_apply]

protected def matRealization : Cubical.MatRealization (LTheory.PermRep.inv G S) where
  obj ι _ := ⟨Fintype.card ι⟩
  mat A := ⟨PermRep.kronOne S A, kronOne_mem G S A⟩
  mat_add A B := hom_ext (by
    change PermRep.kronOne S (A + B) = PermRep.kronOne S A + PermRep.kronOne S B
    simp [PermRep.kronOne, Matrix.submatrix_add, Matrix.add_kronecker])
  mat_mul {ι κ μ} _ _ _ A B := hom_ext (by
    change PermRep.kronOne S (A * B) = PermRep.kronOne S A * PermRep.kronOne S B
    simp only [PermRep.kronOne]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.submatrix_mul_equiv])
  mat_one {ι} _ _ := hom_ext (by
    change PermRep.kronOne S (1 : Matrix ι ι ℚ) = 1
    simp only [PermRep.kronOne]
    rw [Matrix.submatrix_one_equiv, Matrix.one_kronecker_one])
  star_mat A := hom_ext (by
    change (PermRep.kronOne S A)ᵀ = PermRep.kronOne S Aᵀ
    simp only [PermRep.kronOne]
    rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one, Matrix.transpose_submatrix])

end MatReal

section CP

variable {G S : Type} [Group G] [MulAction G S] [Fintype S] [DecidableEq S]

variable (G S) in

private abbrev cpSymPoincare : LTheory.SymPoincare (LTheory.PermRep.inv G S) 4 :=
  Cubical.BasedComplex.CPcell.symPoincare (PermRep.matRealization G S)

private abbrev cpE : ChainComplex (LTheory.PermRep G S) ℤ :=
  Compression.dualComplex (LTheory.PermRep.inv G S) 4 (cpSymPoincare G S).C

private lemma cp_d (r r' : ℤ) : (cpSymPoincare G S).C.d r r' = 0 := by
  change (PermRep.matRealization G S).mat _ = 0
  simp only [Cubical.MatRealization.blk, Matrix.submatrix_zero]
  exact (PermRep.matRealization G S).mat_zero

private lemma cpE_d (r r' : ℤ) : (cpE (G := G) (S := S)).d r r' = 0 := by
  rw [dualComplex_d, cp_d, (LTheory.PermRep.inv G S).star_zero, smul_zero]

private lemma cp_mem_cycles (x : ((cpE (G := G) (S := S)).X 2).Sp) : x ∈ PermRep.cycles cpE 2 := by
  rw [PermRep.cycles, LinearMap.mem_ker, cpE_d, toLin_zero]

private lemma cp_karBoundaries (x : ((cpE (G := G) (S := S)).X 2).Sp)
    (hx : x ∈ PermRep.karBoundaries cpE (Compression.dualHom (LTheory.PermRep.inv G S) 4 (cpSymPoincare G S).p) 2) : x = 0 := by
  obtain ⟨_, ⟨w, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  have h2 : (Compression.dualHom (LTheory.PermRep.inv G S) 4 (cpSymPoincare G S).p).f 2 = 𝟙 _ := by
    rw [dualHom_f]
    exact (LTheory.PermRep.inv G S).star_id _
  rw [LinearMap.mem_ker, h2, toLin_id] at hz
  rw [cpE_d, hz, toLin_zero, zero_add]

private def cpF : ((cpE (G := G) (S := S)).X 2).Sp →ₗ[ℚ] (cpSymPoincare G S).middle 2 :=
  (Submodule.mkQ _).comp (LinearMap.id.codRestrict (PermRep.cycles cpE 2) cp_mem_cycles)

private def cpG : (cpSymPoincare G S).middle 2 →ₗ[ℚ] ((cpE (G := G) (S := S)).X 2).Sp :=
  Submodule.liftQ _ (PermRep.cycles cpE 2).subtype fun x hx ↦ by
    rw [Submodule.mem_comap] at hx
    rw [LinearMap.mem_ker]
    exact cp_karBoundaries _ hx

private lemma cpG_cpF (x : ((cpE (G := G) (S := S)).X 2).Sp) : cpG (cpF x) = x := rfl

private lemma cpF_surj : Function.Surjective (cpF (G := G) (S := S)) := fun u ↦ by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  exact ⟨x.1, rfl⟩

private lemma cp_comp_id : (cpSymPoincare G S).φ.f 2 ≫
    eqToHom (congrArg (cpSymPoincare G S).C.X (show (2 : ℤ) = 4 - 2 by norm_num)) =
      𝟙 ((cpE (G := G) (S := S)).X 2) := by
  have h1 := Cubical.BasedComplex.CPcell.symPoincare_φ_middle (PermRep.matRealization G S)
  have h2 := Cubical.MatRealization.eqToHom_complex_X (PermRep.matRealization G S) Cubical.BasedComplex.CPcell
    (show (2 : ℤ) = 4 - 2 by norm_num)
  erw [h1, h2, ← (PermRep.matRealization G S).mat_mul]
  rw [Cubical.MatRealization.blk_mul _ _ (fun κ σ h hσ ↦ by
    obtain rfl : κ = σ := by by_contra h'; exact h (Matrix.one_apply_ne h')
    change _ = _ at hσ ⊢; omega), Matrix.one_mul, Cubical.MatRealization.blk_one,
    (PermRep.matRealization G S).mat_one]
  rfl

private lemma cp_pairing (x y : ((cpE (G := G) (S := S)).X 2).Sp) :
    PermRep.pairing 2 (by norm_num) (cpSymPoincare G S).φ x y = x ⬝ᵥ y := by
  rw [pairing_apply, ← toLin_comp_eq (f_comp_eqToHom (cpSymPoincare G S).φ
    (show (2 : ℤ) = 4 - 2 by norm_num)), ← toLin_comp, cp_comp_id]
  exact congrArg _ (toLin_id y)

private def cpB : LinearMap.BilinForm ℚ ((cpE (G := G) (S := S)).X 2).Sp := Matrix.toBilin' 1

private lemma cpB_apply (x y : ((cpE (G := G) (S := S)).X 2).Sp) : cpB x y = x ⬝ᵥ y := by
  simp [cpB, Matrix.toBilin'_apply']

private lemma cp_hf (x y : ((cpE (G := G) (S := S)).X 2).Sp) :
    (cpSymPoincare G S).middleForm 2 (by norm_num) (cpF x) (cpF y) = cpB x y := by
  rw [cpB_apply, ← cp_pairing]; rfl

private lemma cp_card : Fintype.card ((cpE (G := G) (S := S)).X 2).Idx = Fintype.card S := by
  have : ((cpE (G := G) (S := S)).X 2).rank = 1 := rfl
  rw [Fintype.card_prod, Fintype.card_fin, this, one_mul]

private lemma cpB_inv : HSFormal.IsInvariantForm ((cpE (G := G) (S := S)).X 2).act cpB where
  isSymm := ⟨fun x y ↦ by rw [cpB_apply, cpB_apply, dotProduct_comm]⟩
  nondegenerate := Matrix.Nondegenerate.toBilin' (Matrix.nondegenerate_of_det_ne_zero (by simp))
  map_map g x y := by rw [cpB_apply, cpB_apply]; exact dotProduct_act _ g x y

variable [Fintype G]

theorem cpSymPoincare_sign₄_one : (cpSymPoincare G S).sign₄ 1 = Fintype.card S := by
  have h := ratEquivariantSignature_eq_of_isometries cpB_inv
    ((cpSymPoincare G S).isInvariantForm_middleForm 2 _ even_two) cpF cpG cp_hf (fun u v ↦ by
      obtain ⟨x, rfl⟩ := cpF_surj u; obtain ⟨y, rfl⟩ := cpF_surj v
      rw [cpG_cpF, cpG_cpF, cp_hf]) (fun σ v ↦ rfl)
  rw [LTheory.SymPoincare.sign₄, LTheory.SymPoincare.sign, h, ratEquivariantSignature_one cpB_inv.isSymm
    cpB_inv.nondegenerate cpB_inv.map_map, cpB, Cubical.BasedComplex.ratSignature_toBilin'_one, cp_card]
  simp

theorem cls_cpSymPoincare_ne_zero [Nonempty S] :
    LTheory.Lconc.cls (A := PermRep.invCat G S) (cpSymPoincare G S) ≠ 0 := by
  intro h
  have := congrFun (congrArg PermRep.sign₄Hom h) 1
  rw [signHom_cls, map_zero] at this
  have h1 : (cpSymPoincare G S).sign 2 (by norm_num) 1 = Fintype.card S :=
    cpSymPoincare_sign₄_one
  rw [h1] at this
  exact Fintype.card_ne_zero (Nat.cast_eq_zero.mp this)

theorem cpSymPoincare_unit_sign₄_one : (cpSymPoincare Unit Unit).sign₄ 1 = 1 := by
  rw [cpSymPoincare_sign₄_one, Fintype.card_unit, Nat.cast_one]

theorem cls_cpSymPoincare_unit_ne_zero :
    LTheory.Lconc.cls (A := PermRep.invCat Unit Unit) (cpSymPoincare Unit Unit) ≠ 0 :=
  cls_cpSymPoincare_ne_zero

end CP

end HSFormal.LTheory.PermRep

namespace HSFormal.AsymptoticCategory

variable {H : Type} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  (π : ∀ i, G i →* H) {X : Type} [MulAction H X] [PseudoEMetricSpace X]
  {Y : Type} [MulAction H Y] [PseudoEMetricSpace Y]

private def pushTailInvCat {j : Y → X} (hjeq : ∀ (h : H) (y : Y), j (h • y) = h • j y)
    (hj : UniformContinuous j) : LTheory.asymptoticInvCat π Y ⟶ LTheory.asymptoticInvCat π X :=
  AsymptoticCategory.pushTailInv hjeq hj

@[simp]
lemma pushTailInvCat_F {j : Y → X} (hjeq : ∀ (h : H) (y : Y), j (h • y) = h • j y)
    (hj : UniformContinuous j) :
    (pushTailInvCat π hjeq hj : LTheory.InvFunctor _ _).F = AsymptoticCategory.pushTail hjeq hj := rfl

variable (X) in

protected def forgetControl : LTheory.asymptoticInvCat π X ⟶ LTheory.asymptoticInvCat π PUnit :=
  pushTailInvCat π (j := fun _ : X ↦ PUnit.unit) (fun _ _ ↦ rfl) uniformContinuous_const

variable (X) in

private def toPointInvCat : LTheory.asymptoticInvCat π X ⟶ LTheory.asymptoticInvCat (HSFormal.scalarHom H) PUnit :=
  AsymptoticCategory.toPointInv π X

lemma forgetControl_comp_forgetInv :
    AsymptoticCategory.forgetControl π X ≫ (AsymptoticCategory.forgetInv : LTheory.asymptoticInvCat π PUnit ⟶ _) = toPointInvCat π X :=
  LTheory.InvCat.hom_ext (CategoryTheory.Quotient.lift_unique' _ _ _ rfl)

example (N : ℤ) : LTheory.Lconc (LTheory.asymptoticInvCat π X) N →+ LTheory.Lconc (LTheory.asymptoticInvCat π PUnit) N :=
  LTheory.Lconc.map (AsymptoticCategory.forgetControl π X)

end HSFormal.AsymptoticCategory

namespace HSFormal.ControlData

variable {p : ℕ} (cd : HSFormal.ControlData p) (Γ : HSFormal.TailGroups p cd.Cp)

private abbrev forgetControlT :
    LTheory.asymptoticInvCat Γ.π (Metric.sphere (0 : EuclideanSpace ℂ (Fin cd.m)) 1) ⟶
      LTheory.asymptoticInvCat Γ.π PUnit :=
  HSFormal.AsymptoticCategory.forgetControl Γ.π _

end HSFormal.ControlData

namespace HSFormal.LTheory.PermRep

variable {G S : Type} [Group G] [MulAction G S] [Fintype S] [DecidableEq S]
  (E : ChainComplex (LTheory.PermRep G S) ℤ) (e : E ⟶ E) (r : ℤ)

private def imCycles : Submodule ℚ (E.X r).Sp :=
  LinearMap.range (PermRep.toLin (e.f r)) ⊓ PermRep.cycles E r

private def imBoundaries : Submodule ℚ (E.X r).Sp :=
  LinearMap.range ((PermRep.toLin (E.d (r + 1) r)).comp (PermRep.toLin (e.f (r + 1))))

private abbrev imHomology : Type :=
  imCycles E e r ⧸ (imBoundaries E e r).comap (imCycles E e r).subtype

variable {E e r}

private lemma toLin_d_e (r' : ℤ) (x : (E.X r).Sp) :
    PermRep.toLin (E.d r r') (PermRep.toLin (e.f r) x) = PermRep.toLin (e.f r') (PermRep.toLin (E.d r r') x) :=
  toLin_comp_eq (e.comm r r') x

private lemma toLin_e_e (he : e ≫ e = e) (x : (E.X r).Sp) :
    PermRep.toLin (e.f r) (PermRep.toLin (e.f r) x) = PermRep.toLin (e.f r) x := by
  rw [← toLin_comp, ← HomologicalComplex.comp_f, he]

lemma e_mem_imCycles {x : (E.X r).Sp} (hx : x ∈ PermRep.cycles E r) :
    PermRep.toLin (e.f r) x ∈ imCycles E e r := by
  refine ⟨⟨x, rfl⟩, ?_⟩
  rw [PermRep.cycles, LinearMap.mem_ker] at hx
  change PermRep.toLin (E.d r (r - 1)) (PermRep.toLin (e.f r) x) = 0
  rw [toLin_d_e, hx, map_zero]

lemma e_mem_imBoundaries {x : (E.X r).Sp} (hx : x ∈ PermRep.karBoundaries E e r) :
    PermRep.toLin (e.f r) x ∈ imBoundaries E e r := by
  obtain ⟨_, ⟨w, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  rw [LinearMap.mem_ker] at hz
  rw [map_add, hz, add_zero, ← toLin_d_e]
  exact ⟨w, rfl⟩

lemma imBoundaries_le : imBoundaries E e r ≤ PermRep.karBoundaries E e r := by
  rintro _ ⟨w, rfl⟩
  exact Submodule.mem_sup_left ⟨_, rfl⟩

variable (r) in

private def karHomologyEquiv (he : e ≫ e = e) : PermRep.karHomology E e r ≃ₗ[ℚ] imHomology E e r :=
  LinearEquiv.ofLinear
    (Submodule.mapQ _ _ ((PermRep.toLin (e.f r)).restrict fun _ hx ↦ e_mem_imCycles hx)
      fun _ hx ↦ e_mem_imBoundaries hx)
    (Submodule.mapQ _ _ (Submodule.inclusion inf_le_right) fun _ hx ↦ imBoundaries_le hx)
    (Submodule.linearMap_qext _ (LinearMap.ext fun y ↦ congrArg Submodule.Quotient.mk
      (Subtype.ext (by
        obtain ⟨w, hw⟩ := y.2.1
        change PermRep.toLin (e.f r) y.1 = y.1
        rw [← hw, toLin_e_e he]))))
    (Submodule.linearMap_qext _ (LinearMap.ext fun x ↦ (Submodule.Quotient.eq _).mpr
      (Submodule.mem_sup_right (by
        change PermRep.toLin (e.f r) (PermRep.toLin (e.f r) x.1 - x.1) = 0
        rw [map_sub, toLin_e_e he, sub_self]))))

@[simp]
lemma karHomologyEquiv_mk (he : e ≫ e = e) (x : PermRep.cycles E r) :
    karHomologyEquiv r he (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨PermRep.toLin (e.f r) x, e_mem_imCycles x.2⟩ := rfl

end HSFormal.LTheory.PermRep

namespace HSFormal.LTheory.SymPoincare

open PermRep

variable {G S : Type} [Group G] [MulAction G S] [Fintype S] [DecidableEq S] {N : ℤ}
  (P : LTheory.SymPoincare (LTheory.PermRep.inv G S) N) (m : ℤ)

private def middleEquiv : P.middle m ≃ₗ[ℚ]
    imHomology (Compression.dualComplex (LTheory.PermRep.inv G S) N P.C) (Compression.dualHom (LTheory.PermRep.inv G S) N P.p) m :=
  karHomologyEquiv m (by rw [← dualHom_comp, P.p_idem])

end HSFormal.LTheory.SymPoincare
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.TailSignature
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression Filter
open LinearMap (BilinForm)
open scoped Matrix Kronecker TensorProduct

noncomputable section

namespace InvFunctor

variable {V W : Type*} [Category V] [Preadditive V] [Category W] [Preadditive W]
  {J : Compression.StrictInvolution V} {J' : Compression.StrictInvolution W} (Φ : LTheory.InvFunctor J J') {N : ℤ}

lemma dualComplex_mapC_d (C : ChainComplex V ℤ) (r r' : ℤ) :
    (Compression.dualComplex J' N (Φ.mapC C)).d r r' = Φ.F.map ((Compression.dualComplex J N C).d r r') := by
  simp [Φ.map_star]; rfl

lemma dualHom_mapH_f {C D : ChainComplex V ℤ} (f : C ⟶ D) (r : ℤ) :
    (Compression.dualHom J' N (Φ.mapH f)).f r = Φ.F.map ((Compression.dualHom J N f).f r) := by
  simp [Φ.map_star]; rfl

end InvFunctor

namespace PermRep

private structure TensorData (G S S' Q : Type) [Group G] [MulAction G S] [MulAction G S']
    [MulAction G Q] where
  r : ℕ → ℕ
  e : ∀ n, Fin (r n) × S' ≃ Q × (Fin n × S)
  e_smul : ∀ n (g : G) (k : Fin (r n)) (s : S'),
    e n (k, g • s) = (g • (e n (k, s)).1, (e n (k, s)).2.1, g • (e n (k, s)).2.2)

section PermChar

variable (G Q : Type) [Group G] [MulAction G Q] [Fintype Q]

private def permChar (g : G) : ℂ :=
  (LinearMap.trace ℚ (MonoidAlgebra ℚ Q) (Representation.ofMulAction ℚ G Q g) : ℂ)

variable {G Q}

lemma permChar_eq_zero {g : G} (h : ∀ q : Q, g • q ≠ q) : permChar G Q g = 0 := by
  classical
  simp [permChar, trace_ofMulAction, h]

end PermChar

lemma permChar_unit : permChar Unit Unit = 1 := by
  funext g
  simp [permChar, trace_ofMulAction]

namespace TensorData

variable {G S S' Q : Type} [Group G] [MulAction G S] [MulAction G S'] [MulAction G Q]
  (D : TensorData G S S' Q)

lemma e_symm_smul (n : ℕ) (g : G) (a : Q × (Fin n × S)) :
    (D.e n).symm (g • a.1, a.2.1, g • a.2.2) =
      (((D.e n).symm a).1, g • ((D.e n).symm a).2) := by
  rw [Equiv.symm_apply_eq, D.e_smul, Prod.mk.eta, Equiv.apply_symm_apply]

variable [DecidableEq Q]

protected def mat {m n : ℕ} (f : Matrix (Fin n × S) (Fin m × S) ℚ) :
    Matrix (Fin (D.r n) × S') (Fin (D.r m) × S') ℚ :=
  ((1 : Matrix Q Q ℚ) ⊗ₖ f).submatrix (D.e n) (D.e m)

lemma mat_apply {m n : ℕ} (f : Matrix (Fin n × S) (Fin m × S) ℚ) (b' : Fin (D.r n) × S')
    (b : Fin (D.r m) × S') :
    D.mat f b' b = if (D.e n b').1 = (D.e m b).1 then f (D.e n b').2 (D.e m b).2 else 0 := by
  simp [TensorData.mat, Matrix.one_apply]

lemma mat_transpose {m n : ℕ} (f : Matrix (Fin n × S) (Fin m × S) ℚ) :
    D.mat fᵀ = (D.mat f)ᵀ := by
  simp only [TensorData.mat, Matrix.transpose_submatrix, ← Matrix.kroneckerMap_transpose,
    Matrix.transpose_one]

lemma mat_add {m n : ℕ} (f g : Matrix (Fin n × S) (Fin m × S) ℚ) :
    D.mat (f + g) = D.mat f + D.mat g := by
  ext
  simp only [Matrix.add_apply, mat_apply]
  split_ifs <;> simp

lemma mat_zero {m n : ℕ} : D.mat (0 : Matrix (Fin n × S) (Fin m × S) ℚ) = 0 := by
  ext
  simp [mat_apply]

variable [Fintype S] [Fintype S'] [Fintype Q]

lemma mat_mul {l m n : ℕ} (f : Matrix (Fin m × S) (Fin l × S) ℚ)
    (g : Matrix (Fin n × S) (Fin m × S) ℚ) : D.mat (g * f) = D.mat g * D.mat f := by
  simp only [TensorData.mat, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, one_mul]

variable [DecidableEq S] [DecidableEq S']

omit [Fintype S] [Fintype S'] [Fintype Q] in
lemma mat_one (n : ℕ) : D.mat (1 : Matrix (Fin n × S) (Fin n × S) ℚ) = 1 := by
  simp only [TensorData.mat, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

omit [Fintype S'] [Fintype Q] [DecidableEq S'] in
lemma mat_mem {X Y : LTheory.PermRep G S} (f : X ⟶ Y) :
    D.mat f.1 ∈ PermRep.homSubmodule (⟨D.r X.rank⟩ : LTheory.PermRep G S') ⟨D.r Y.rank⟩ := by
  intro g i s j t
  rw [mat_apply, mat_apply, D.e_smul, D.e_smul]
  simp only [smul_left_cancel_iff]
  split_ifs
  exacts [f.2 g _ _ _ _, rfl]

protected abbrev functor : PermRep.invCat G S ⟶ PermRep.invCat G S' where
  F :=
    { obj X := ⟨D.r X.rank⟩
      map f := ⟨D.mat f.1, D.mat_mem f⟩
      map_id X := hom_ext (D.mat_one X.rank)
      map_comp f g := hom_ext (D.mat_mul f.1 g.1) }
  additive := ⟨fun {_ _ f g} ↦ hom_ext (D.mat_add f.1 g.1)⟩
  map_star f := hom_ext (D.mat_transpose f.1)

@[simp] lemma functor_obj (X : LTheory.PermRep G S) : (D.functor.F.obj X).rank = D.r X.rank := rfl

@[simp] lemma functor_map_val {X Y : LTheory.PermRep G S} (f : X ⟶ Y) :
    (D.functor.F.map f).1 = D.mat f.1 := rfl

protected def inj (X : LTheory.PermRep G S) (q : Q) : X.Sp →ₗ[ℚ] (D.functor.F.obj X).Sp where
  toFun v b := if (D.e X.rank b).1 = q then v (D.e X.rank b).2 else 0
  map_add' v w := funext fun b ↦ by by_cases h : (D.e X.rank b).1 = q <;> simp [h]
  map_smul' c v := funext fun b ↦ by by_cases h : (D.e X.rank b).1 = q <;> simp [h]

protected def proj (X : LTheory.PermRep G S) (q : Q) : (D.functor.F.obj X).Sp →ₗ[ℚ] X.Sp :=
  LinearMap.funLeft ℚ ℚ fun a ↦ (D.e X.rank).symm (q, a)

lemma inj_apply (X : LTheory.PermRep G S) (q : Q) (v : X.Sp) (b) :
    D.inj X q v b = if (D.e X.rank b).1 = q then v (D.e X.rank b).2 else 0 := rfl

lemma proj_apply (X : LTheory.PermRep G S) (q : Q) (w : (D.functor.F.obj X).Sp) (a) :
    D.proj X q w a = w ((D.e X.rank).symm (q, a)) := rfl

lemma inj_symm_apply (X : LTheory.PermRep G S) (q q' : Q) (v : X.Sp) (a) :
    D.inj X q v ((D.e X.rank).symm (q', a)) = if q' = q then v a else 0 := by
  rw [inj_apply, Equiv.apply_symm_apply]

lemma sum_e (X : LTheory.PermRep G S) (φ : (D.functor.F.obj X).Idx → ℚ) :
    ∑ b, φ b = ∑ q, ∑ a, φ ((D.e X.rank).symm (q, a)) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (D.e X.rank) _ _ fun b ↦ by simp

lemma toLin_map_inj {X Y : LTheory.PermRep G S} (f : X ⟶ Y) (q : Q) (v : X.Sp) :
    PermRep.toLin (D.functor.F.map f) (D.inj X q v) = D.inj Y q (PermRep.toLin f v) := by
  funext b'
  simp only [toLin_apply, Matrix.mulVec, dotProduct, functor_map_val]
  erw [sum_e]
  simp only [Equiv.apply_symm_apply, mat_apply]
  rw [Finset.sum_eq_single (D.e Y.rank b').1 (fun q' _ h ↦ Finset.sum_eq_zero fun a _ ↦ by
    rw [if_neg (Ne.symm h), zero_mul]) (by simp)]
  rw [inj_apply]
  split_ifs with h₁ h₂
  · show _ = ∑ a, (f.1 : Matrix _ _ ℚ) (D.e Y.rank b').2 a * v a
    exact Finset.sum_congr rfl fun a _ ↦ by rw [inj_symm_apply, if_pos h₂]
  · exact Finset.sum_eq_zero fun a _ ↦ by rw [inj_symm_apply, if_neg h₂, mul_zero]
  · exact absurd rfl h₁
  · exact absurd rfl h₁

lemma proj_toLin_map {X Y : LTheory.PermRep G S} (f : X ⟶ Y) (q : Q) (w : (D.functor.F.obj X).Sp) :
    D.proj Y q (PermRep.toLin (D.functor.F.map f) w) = PermRep.toLin f (D.proj X q w) := by
  funext a'
  rw [proj_apply]
  simp only [toLin_apply, Matrix.mulVec, dotProduct, functor_map_val]
  erw [sum_e]
  simp only [Equiv.apply_symm_apply, mat_apply]
  rw [Finset.sum_eq_single q (fun q' _ h ↦ Finset.sum_eq_zero fun a _ ↦ by
    rw [if_neg (Ne.symm h), zero_mul]) (by simp)]
  simp
  rfl

lemma proj_inj (X : LTheory.PermRep G S) (q q' : Q) (v : X.Sp) :
    D.proj X q (D.inj X q' v) = if q = q' then v else 0 := by
  funext a
  rw [proj_apply, inj_symm_apply]
  split_ifs <;> rfl

lemma dotProduct_eq_sum (X : LTheory.PermRep G S) (w w' : (D.functor.F.obj X).Sp) :
    w ⬝ᵥ w' = ∑ q, D.proj X q w ⬝ᵥ D.proj X q w' := by
  simp only [dotProduct, proj_apply]
  exact sum_e D X _

lemma proj_act (X : LTheory.PermRep G S) (g : G) (q : Q) (w : (D.functor.F.obj X).Sp) :
    D.proj X (g • q) ((D.functor.F.obj X).act g w) = X.act g (D.proj X q w) := by
  funext ⟨j, s⟩
  rw [proj_apply, act_apply, act_apply, proj_apply]
  congr 1
  have := D.e_symm_smul X.rank g⁻¹ (g • q, j, s)
  simp only [inv_smul_smul] at this
  rw [this]

variable {N : ℤ} (m : ℤ)

lemma toLin_dual_d_inj (C : ChainComplex (LTheory.PermRep G S) ℤ) (r r' : ℤ) (q : Q)
    (v : ((Compression.dualComplex (LTheory.PermRep.inv G S) N C).X r).Sp) :
    PermRep.toLin ((Compression.dualComplex (LTheory.PermRep.inv G S') N (D.functor.mapC C)).d r r')
      (D.inj ((Compression.dualComplex (LTheory.PermRep.inv G S) N C).X r) q v) =
      D.inj ((Compression.dualComplex (LTheory.PermRep.inv G S) N C).X r') q
        (PermRep.toLin ((Compression.dualComplex (LTheory.PermRep.inv G S) N C).d r r') v) := by
  erw [LTheory.InvFunctor.dualComplex_mapC_d]
  exact D.toLin_map_inj _ q v

lemma proj_toLin_dual_d (C : ChainComplex (LTheory.PermRep G S) ℤ) (r r' : ℤ) (q : Q)
    (w : ((Compression.dualComplex (LTheory.PermRep.inv G S') N (D.functor.mapC C)).X r).Sp) :
    D.proj ((Compression.dualComplex (LTheory.PermRep.inv G S) N C).X r') q
      (PermRep.toLin ((Compression.dualComplex (LTheory.PermRep.inv G S') N (D.functor.mapC C)).d r r') w) =
      PermRep.toLin ((Compression.dualComplex (LTheory.PermRep.inv G S) N C).d r r')
        (D.proj ((Compression.dualComplex (LTheory.PermRep.inv G S) N C).X r) q w) := by
  erw [LTheory.InvFunctor.dualComplex_mapC_d]
  exact D.proj_toLin_map _ q w

lemma toLin_dualHom_inj {C : ChainComplex (LTheory.PermRep G S) ℤ} (p : C ⟶ C) (r : ℤ) (q : Q)
    (v : ((Compression.dualComplex (LTheory.PermRep.inv G S) N C).X r).Sp) :
    PermRep.toLin ((Compression.dualHom (LTheory.PermRep.inv G S') N (D.functor.mapH p)).f r)
      (D.inj ((Compression.dualComplex (LTheory.PermRep.inv G S) N C).X r) q v) =
      D.inj ((Compression.dualComplex (LTheory.PermRep.inv G S) N C).X r) q (PermRep.toLin ((Compression.dualHom (LTheory.PermRep.inv G S) N p).f r) v) := by
  erw [LTheory.InvFunctor.dualHom_mapH_f]
  exact D.toLin_map_inj _ q v

lemma proj_toLin_dualHom {C : ChainComplex (LTheory.PermRep G S) ℤ} (p : C ⟶ C) (r : ℤ) (q : Q)
    (w : ((Compression.dualComplex (LTheory.PermRep.inv G S') N (D.functor.mapC C)).X r).Sp) :
    D.proj ((Compression.dualComplex (LTheory.PermRep.inv G S) N C).X r) q
      (PermRep.toLin ((Compression.dualHom (LTheory.PermRep.inv G S') N (D.functor.mapH p)).f r) w) =
      PermRep.toLin ((Compression.dualHom (LTheory.PermRep.inv G S) N p).f r) (D.proj ((Compression.dualComplex (LTheory.PermRep.inv G S) N C).X r) q w) := by
  erw [LTheory.InvFunctor.dualHom_mapH_f]
  exact D.proj_toLin_map _ q w

variable {C : ChainComplex (LTheory.PermRep G S) ℤ} (p : C ⟶ C)

lemma inj_mem_cycles (q : Q) {v : ((Compression.dualComplex (LTheory.PermRep.inv G S) N C).X m).Sp}
    (hv : v ∈ PermRep.cycles (Compression.dualComplex (LTheory.PermRep.inv G S) N C) m) :
    D.inj ((Compression.dualComplex (LTheory.PermRep.inv G S) N C).X m) q v ∈
      PermRep.cycles (Compression.dualComplex (LTheory.PermRep.inv G S') N (D.functor.mapC C)) m := by
  rw [PermRep.cycles, LinearMap.mem_ker] at hv
  change PermRep.toLin ((Compression.dualComplex (LTheory.PermRep.inv G S') N (D.functor.mapC C)).d m (m - 1))
    (D.inj ((Compression.dualComplex (LTheory.PermRep.inv G S) N C).X m) q v) = 0
  exact (D.toLin_dual_d_inj _ m (m - 1) q v).trans (by rw [hv, map_zero]; rfl)

lemma proj_mem_cycles (q : Q) {w : ((Compression.dualComplex (LTheory.PermRep.inv G S') N (D.functor.mapC C)).X m).Sp}
    (hw : w ∈ PermRep.cycles (Compression.dualComplex (LTheory.PermRep.inv G S') N (D.functor.mapC C)) m) :
    D.proj ((Compression.dualComplex (LTheory.PermRep.inv G S) N C).X m) q w ∈ PermRep.cycles (Compression.dualComplex (LTheory.PermRep.inv G S) N C) m := by
  rw [PermRep.cycles, LinearMap.mem_ker] at hw ⊢
  exact (D.proj_toLin_dual_d _ m (m - 1) q w).symm.trans
    (by rw [hw]; exact map_zero (D.proj ((Compression.dualComplex (LTheory.PermRep.inv G S) N C).X (m - 1)) q))

lemma inj_mem_karBoundaries (q : Q) {v : ((Compression.dualComplex (LTheory.PermRep.inv G S) N C).X m).Sp}
    (hv : v ∈ PermRep.karBoundaries (Compression.dualComplex (LTheory.PermRep.inv G S) N C) (Compression.dualHom (LTheory.PermRep.inv G S) N p) m) :
    D.inj ((Compression.dualComplex (LTheory.PermRep.inv G S) N C).X m) q v ∈
      PermRep.karBoundaries (Compression.dualComplex (LTheory.PermRep.inv G S') N (D.functor.mapC C))
        (Compression.dualHom (LTheory.PermRep.inv G S') N (D.functor.mapH p)) m := by
  obtain ⟨_, ⟨w, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
  let y : ((Compression.dualComplex (LTheory.PermRep.inv G S') N (D.functor.mapC C)).X m).Sp :=
    D.inj ((Compression.dualComplex (LTheory.PermRep.inv G S) N C).X m) q (PermRep.toLin ((Compression.dualComplex (LTheory.PermRep.inv G S) N C).d (m + 1) m) w)
  let z' : ((Compression.dualComplex (LTheory.PermRep.inv G S') N (D.functor.mapC C)).X m).Sp :=
    D.inj ((Compression.dualComplex (LTheory.PermRep.inv G S) N C).X m) q z
  have hmem : y + z' ∈
      PermRep.karBoundaries (Compression.dualComplex (LTheory.PermRep.inv G S') N (D.functor.mapC C))
        (Compression.dualHom (LTheory.PermRep.inv G S') N (D.functor.mapH p)) m := by
    refine Submodule.add_mem_sup ⟨_, D.toLin_dual_d_inj _ (m + 1) m q w⟩ ?_
    rw [LinearMap.mem_ker] at hz
    change PermRep.toLin ((Compression.dualHom (LTheory.PermRep.inv G S') N (D.functor.mapH p)).f m) z' = 0
    exact (D.toLin_dualHom_inj p m q z).trans (by rw [hz, map_zero]; rfl)
  have hadd : (D.inj ((Compression.dualComplex (LTheory.PermRep.inv G S) N C).X m) q
      (PermRep.toLin ((Compression.dualComplex (LTheory.PermRep.inv G S) N C).d (m + 1) m) w + z) :
      ((Compression.dualComplex (LTheory.PermRep.inv G S') N (D.functor.mapC C)).X m).Sp) = y + z' :=
    (D.inj ((Compression.dualComplex (LTheory.PermRep.inv G S) N C).X m) q).map_add _ _
  exact hadd.symm ▸ hmem

lemma proj_mem_karBoundaries (q : Q)
    {w : ((Compression.dualComplex (LTheory.PermRep.inv G S') N (D.functor.mapC C)).X m).Sp}
    (hw : w ∈ PermRep.karBoundaries (Compression.dualComplex (LTheory.PermRep.inv G S') N (D.functor.mapC C))
      (Compression.dualHom (LTheory.PermRep.inv G S') N (D.functor.mapH p)) m) :
    D.proj ((Compression.dualComplex (LTheory.PermRep.inv G S) N C).X m) q w ∈
      PermRep.karBoundaries (Compression.dualComplex (LTheory.PermRep.inv G S) N C) (Compression.dualHom (LTheory.PermRep.inv G S) N p) m := by
  obtain ⟨_, ⟨x, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.mp hw
  have hadd : D.proj ((Compression.dualComplex (LTheory.PermRep.inv G S) N C).X m) q
      (PermRep.toLin ((Compression.dualComplex (LTheory.PermRep.inv G S') N (D.functor.mapC C)).d (m + 1) m) x + z) =
    D.proj ((Compression.dualComplex (LTheory.PermRep.inv G S) N C).X m) q
      (PermRep.toLin ((Compression.dualComplex (LTheory.PermRep.inv G S') N (D.functor.mapC C)).d (m + 1) m) x) +
    D.proj ((Compression.dualComplex (LTheory.PermRep.inv G S) N C).X m) q z :=
    map_add (D.proj ((Compression.dualComplex (LTheory.PermRep.inv G S) N C).X m) q) _ _
  rw [hadd]
  refine Submodule.add_mem_sup ⟨_, (D.proj_toLin_dual_d _ (m + 1) m q x).symm⟩ ?_
  rw [LinearMap.mem_ker] at hz ⊢
  exact (D.proj_toLin_dualHom p m q z).symm.trans
    (by rw [hz]; exact map_zero (D.proj ((Compression.dualComplex (LTheory.PermRep.inv G S) N C).X m) q))

variable (P : LTheory.SymPoincare (LTheory.PermRep.inv G S) N)

private def middleInj (q : Q) : P.middle m →ₗ[ℚ] (P.map D.functor).middle m :=
  Submodule.mapQ _ _ ((D.inj _ q).restrict fun _ ↦ D.inj_mem_cycles m q)
    fun _ hv ↦ D.inj_mem_karBoundaries m P.p q hv

private def middleProj (q : Q) : (P.map D.functor).middle m →ₗ[ℚ] P.middle m :=
  Submodule.mapQ _ _ ((D.proj _ q).restrict fun _ ↦ D.proj_mem_cycles m q)
    fun _ hw ↦ D.proj_mem_karBoundaries m P.p q hw

lemma toLin_eqToHom_mapC (C : ChainComplex (LTheory.PermRep G S) ℤ) {a b : ℤ} (h : a = b)
    (w : ((Compression.dualComplex (LTheory.PermRep.inv G S') N (D.functor.mapC C)).X a).Sp) :
    PermRep.toLin (eqToHom (congrArg (Compression.dualComplex (LTheory.PermRep.inv G S') N (D.functor.mapC C)).X h)) w =
      PermRep.toLin (D.functor.F.map (eqToHom (congrArg (Compression.dualComplex (LTheory.PermRep.inv G S) N C).X h))) w := by
  subst h
  simp only [eqToHom_refl]
  exact congrArg (fun f ↦ PermRep.toLin f w) (D.functor.F.map_id _).symm

lemma pairing_map (hm : m = N - m) (x y : ((P.map D.functor).C.X (N - m)).Sp) :
    PermRep.pairing m hm (P.map D.functor).φ x y =
      ∑ q, PermRep.pairing m hm P.φ (D.proj (P.C.X (N - m)) q x) (D.proj (P.C.X (N - m)) q y) := by
  erw [pairing_apply, D.dotProduct_eq_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [pairing_apply]
  congr 1
  exact (congrArg (fun z ↦ D.proj _ q (PermRep.toLin (D.functor.F.map (P.φ.f (N - m))) z))
    (D.toLin_eqToHom_mapC P.C hm y)).trans
      ((D.proj_toLin_map _ q _).trans (congrArg _ (D.proj_toLin_map _ q y)))

lemma middleForm_map (hm : m = N - m) (u v : (P.map D.functor).middle m) :
    (P.map D.functor).middleForm m hm u v =
      ∑ q, P.middleForm m hm (D.middleProj m P q u) (D.middleProj m P q v) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  exact D.pairing_map m P hm x.1 y.1

lemma middleProj_middleInj (q q' : Q) (u : P.middle m) :
    D.middleProj m P q (D.middleInj m P q' u) = if q = q' then u else 0 := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  split_ifs with h
  · subst h
    exact congrArg Submodule.Quotient.mk (Subtype.ext ((D.proj_inj _ q q x.1).trans (if_pos rfl)))
  · exact (congrArg Submodule.Quotient.mk (Subtype.ext ((D.proj_inj _ q q' x.1).trans
      (if_neg h)))).trans (Submodule.Quotient.mk_zero _)

lemma middleProj_middleRep (g : G) (q : Q) (u : (P.map D.functor).middle m) :
    D.middleProj m P (g • q) ((P.map D.functor).middleRep m g u) =
      P.middleRep m g (D.middleProj m P q u) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  exact congrArg Submodule.Quotient.mk (Subtype.ext (D.proj_act _ g q x.1))

private def toTensor : (P.map D.functor).middle m →ₗ[ℚ] P.middle m ⊗[ℚ] MonoidAlgebra ℚ Q :=
  ∑ q, (TensorProduct.mk ℚ _ _).flip (MonoidAlgebra.single q 1) ∘ₗ D.middleProj m P q

lemma toTensor_apply (u : (P.map D.functor).middle m) :
    D.toTensor m P u = ∑ q, D.middleProj m P q u ⊗ₜ MonoidAlgebra.single q 1 := by
  simp [toTensor]

lemma toTensor_middleInj (q : Q) (u : P.middle m) :
    D.toTensor m P (D.middleInj m P q u) = u ⊗ₜ MonoidAlgebra.single q 1 := by
  rw [toTensor_apply, Finset.sum_eq_single q (fun q' _ h ↦ by
    rw [middleProj_middleInj, if_neg h, TensorProduct.zero_tmul]) (by simp),
    middleProj_middleInj, if_pos rfl]

lemma toTensor_isometry (hm : m = N - m) (u v : (P.map D.functor).middle m) :
    (P.middleForm m hm).tmul (HSFormal.permForm ℚ Q) (D.toTensor m P u) (D.toTensor m P v) =
      (P.map D.functor).middleForm m hm u v := by
  rw [middleForm_map, toTensor_apply, toTensor_apply]
  simp only [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_eq_single q (fun q' _ h ↦ by
    simp [MonoidAlgebra.coeff_single, Finsupp.single_apply, h]) (by simp)]
  simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]

lemma toTensor_middleRep (g : G) (u : (P.map D.functor).middle m) :
    D.toTensor m P ((P.map D.functor).middleRep m g u) =
      ((P.middleRep m).tprod (Representation.ofMulAction ℚ G Q)) g (D.toTensor m P u) := by
  rw [toTensor_apply, toTensor_apply, map_sum, ← Equiv.sum_comp (MulAction.toPerm g)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [MulAction.toPerm_apply, middleProj_middleRep, Representation.tprod_apply,
    TensorProduct.map_tmul, Representation.ofMulAction_single]

lemma toTensor_bijective (hm : m = N - m) : Function.Bijective (D.toTensor m P) := by
  refine ⟨injective_of_isometry ((P.map D.functor).middleForm_nondegenerate m hm).1
    (D.toTensor_isometry m P hm), LinearMap.range_eq_top.mp (eq_top_iff.mpr
      ((TensorProduct.span_tmul_eq_top ℚ _ _).symm.le.trans (Submodule.span_le.mpr ?_)))⟩
  rintro _ ⟨u, w, rfl⟩
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add w w' hw hw' => rw [TensorProduct.tmul_add]; exact add_mem hw hw'
  | single q a =>
    refine ⟨a • D.middleInj m P q u, ?_⟩
    rw [map_smul, toTensor_middleInj, ← TensorProduct.tmul_smul, MonoidAlgebra.smul_single',
      mul_one]

theorem sign_map [Finite G] (hm : m = N - m) (he : Even m) (g : G) :
    (P.map D.functor).sign m hm g =
      P.sign m hm g * (LinearMap.trace ℚ (MonoidAlgebra ℚ Q) (Representation.ofMulAction ℚ G Q g) :
        ℂ) := by
  have hb := P.isInvariantForm_middleForm m hm he
  rw [LTheory.SymPoincare.sign, LTheory.SymPoincare.sign, ← ratEquivariantSignature_tprod hb permForm_isSymm
    permForm_pos g, ← ratEquivariantSignature_congr
      ((P.map D.functor).isInvariantForm_middleForm m hm he)
      (LinearEquiv.ofBijective _ (D.toTensor_bijective m P hm)) (D.toTensor_middleRep m P)
      (D.toTensor_isometry m P hm)]

variable [Finite G]

theorem signHom_map (hm : m = N - m) (he : Even m) (x : LTheory.Lconc (PermRep.invCat G S) N) :
    PermRep.signHom m hm he (LTheory.Lconc.map D.functor x) = permChar G Q * PermRep.signHom m hm he x := by
  obtain ⟨P, rfl⟩ := LTheory.Lconc.cls_surjective x
  rw [LTheory.Lconc.map_cls, signHom_cls, signHom_cls]
  funext g
  rw [Pi.mul_apply, mul_comm]
  exact D.sign_map m P hm he g

end TensorData

private def TensorData.free (G Q : Type) [Group G] [MulAction G Q] [Fintype Q] :
    TensorData G G G Q where
  r n := n * Fintype.card Q
  e n :=
    { toFun b := (b.2 • ((HSFormal.tensorIdx Q n).symm b.1).2, ((HSFormal.tensorIdx Q n).symm b.1).1, b.2)
      invFun a := (HSFormal.tensorIdx Q n (a.2.1, a.2.2⁻¹ • a.1), a.2.2)
      left_inv b := by simp
      right_inv a := by simp }
  e_smul n g k s := by simp [mul_smul]

private def TensorData.flatten (S : Type) [Fintype S] : TensorData Unit S Unit Unit where
  r n := n * Fintype.card S
  e n := (Equiv.prodPUnit _).trans ((HSFormal.tensorIdx S n).symm.trans (Equiv.punitProd _).symm)
  e_smul _ _ _ _ := rfl

variable {G S : Type} [Group G] [MulAction G S] [Fintype S] [DecidableEq S] {N : ℤ}

theorem signHom_map_flatten (m : ℤ) (hm : m = N - m) (he : Even m)
    (x : LTheory.Lconc (PermRep.invCat Unit S) N) :
    PermRep.signHom m hm he (LTheory.Lconc.map (TensorData.flatten S).functor x) = PermRep.signHom m hm he x := by
  rw [TensorData.signHom_map _ m hm he, permChar_unit, one_mul]

variable [Finite G]

protected def sigHom (m : ℤ) (hm : m = N - m) (he : Even m) : LTheory.Lconc (PermRep.invCat G S) N →+ ℤ :=
  LTheory.Lconc.lift (fun P ↦ HSFormal.ratSignature (P.middleForm m hm))
    (fun P Q b ↦ Int.cast_injective (α := ℂ) <| by
      push_cast
      erw [← P.sign_one m hm he, ← Q.sign_one m hm he, ← LTheory.SymPoincare.sign_one _ m hm he,
        P.sign_sum Q m hm _ he]
      rfl)
    fun P hP ↦ Int.cast_injective (α := ℂ) <| by
      rw [Int.cast_zero, ← P.sign_one m hm he, LTheory.SymPoincare.sign_eq_zero_of_nullCobordant m hm hP he]
      rfl

@[simp]
lemma sigHom_cls (m : ℤ) (hm : m = N - m) (he : Even m) (P : LTheory.SymPoincare (PermRep.invCat G S).inv N) :
    PermRep.sigHom m hm he (LTheory.Lconc.cls P) = HSFormal.ratSignature (P.middleForm m hm) :=
  LTheory.Lconc.lift_cls _ _ _ P

lemma signHom_apply_one (m : ℤ) (hm : m = N - m) (he : Even m) (x : LTheory.Lconc (PermRep.invCat G S) N) :
    PermRep.signHom m hm he x 1 = PermRep.sigHom m hm he x := by
  obtain ⟨P, rfl⟩ := LTheory.Lconc.cls_surjective x
  rw [signHom_cls_one, sigHom_cls]

lemma sigHom_map_forget (m : ℤ) (hm : m = N - m) (he : Even m) (x : LTheory.Lconc (PermRep.invCat G S) N) :
    PermRep.sigHom m hm he (LTheory.Lconc.map (PermRep.forget G S) x) = PermRep.sigHom m hm he x := by
  apply Int.cast_injective (α := ℂ)
  rw [← signHom_apply_one, ← signHom_apply_one, signHom_map_forget_one]

theorem prime_dvd_sigHom [Fintype G] {m : ℤ} {hm : m = N - m} {he : Even m} {p k : ℕ}
    (hp : p.Prime) (hG : Fintype.card G = p ^ (k + 1)) {g : G} {x : LTheory.Lconc (PermRep.invCat G S) N}
    (hx : PermRep.signHom m hm he x g = 0) : (p : ℤ) ∣ PermRep.sigHom m hm he x := by
  obtain ⟨P, rfl⟩ := LTheory.Lconc.cls_surjective x
  rw [signHom_cls] at hx
  rw [sigHom_cls]
  have hb := P.isInvariantForm_middleForm m hm he
  exact prime_dvd_ratSignature hb.isSymm hb.nondegenerate hb.map_map hp hG hx

theorem prime_dvd_sigHom_of_nu_pow_eq_zero [Fintype G] {m : ℤ} {hm : m = N - m} {he : Even m}
    {p k s : ℕ} (hp : p.Prime) (hG : Fintype.card G = p ^ (k + 1)) {g : G} {A : Type*}
    [AddCommGroup A] (f : A →+ LTheory.Lconc (PermRep.invCat G S) N) (T : AddMonoid.End A) (χ : G → ℂ)
    (hχ : χ g = 0) (hT : ∀ y, PermRep.signHom m hm he (f (T y)) = χ * PermRep.signHom m hm he (f y)) {x : A}
    (hx : (((p : AddMonoid.End A) - T) ^ s) x = 0) : (p : ℤ) ∣ PermRep.sigHom m hm he (f x) := by
  have h := map_nu_pow ((PermRep.signHom m hm he).comp f) T χ hT p s x
  rw [hx, map_zero] at h
  refine prime_dvd_sigHom hp hG (g := g)
    (character_vanishes_of_prime_power_annihilation p s hp (PermRep.signHom m hm he (f x) g) ?_)
  simpa [hχ] using (congrFun h g).symm

end PermRep

lemma map_nu_pow_comm {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (TA : AddMonoid.End A) (TB : AddMonoid.End B) (h : ∀ a, f (TA a) = TB (f a)) (p s : ℕ)
    (a : A) :
    f ((((p : AddMonoid.End A) - TA) ^ s) a) = (((p : AddMonoid.End B) - TB) ^ s) (f a) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [pow_succ', pow_succ']
    change f (((p : AddMonoid.End A) - TA) ((((p : AddMonoid.End A) - TA) ^ s) a)) =
      ((p : AddMonoid.End B) - TB) ((((p : AddMonoid.End B) - TB) ^ s) (f a))
    erw [AddMonoidHom.sub_apply, AddMonoidHom.sub_apply, AddMonoid.End.natCast_apply,
      AddMonoid.End.natCast_apply, map_sub, map_nsmul, h, ih]
    rfl

lemma one_eq_one {n : Type*} [Fintype n] {d₁ d₂ : DecidableEq n} :
    @OfNat.ofNat (Matrix n n ℚ) 1 (@One.toOfNat1 _ (@Matrix.one n ℚ d₁ _ _)) =
      @OfNat.ofNat (Matrix n n ℚ) 1 (@One.toOfNat1 _ (@Matrix.one n ℚ d₂ _ _)) := by
  cases Subsingleton.elim d₁ d₂
  rfl

namespace FreeQG

open AsymptoticObject PermRep
open scoped Classical

variable {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)]

variable (G) in

protected def factor (i : ℕ) : LTheory.prodFreeQG G ⟶ LTheory.PermRep.invCat (G i) (G i) where
  F :=
    { obj M := ⟨M.rank i⟩
      map f := ⟨f.1 i, fun g a s b t ↦ HSFormal.AsymptoticObject.equivariant f i g (a, s) (b, t)⟩
      map_id _ := LTheory.PermRep.hom_ext one_eq_one
      map_comp _ _ := LTheory.PermRep.hom_ext rfl }
  additive := ⟨LTheory.PermRep.hom_ext rfl⟩
  map_star _ := LTheory.PermRep.hom_ext rfl

variable (G) in

protected abbrev factorFS (i : ℕ) : LTheory.finSuppFreeQG G {i} ⟶ LTheory.PermRep.invCat (G i) (G i) :=
  (LTheory.prodFreeQG G).subIncl _ ≫ FreeQG.factor G i

variable (G) (Q : Type) [Fintype Q] [∀ i, MulAction (G i) Q]

private def tensorQG : LTheory.prodFreeQG G ⟶ LTheory.prodFreeQG G where
  F :=
    { obj M := M.tensorObj Q
      map {M N} f := ⟨fun i ↦ (TensorData.free (G i) Q).mat (f.1 i),
        (⟨fun i g b' b ↦ (TensorData.free (G i) Q).mat_mem ((FreeQG.factor G i).F.map f) g b'.1 b'.2
            b.1 b.2, tendsto_zero_of_forall_eq_zero fun _ ↦ prop_punit _ _ _⟩ :
          AsymptoticObject.IsControlled (M.tensorObj Q) (N.tensorObj Q) _)⟩
      map_id _ := HSFormal.AsymptoticObject.hom_ext fun i ↦ (congrArg (TensorData.free (G i) Q).mat
        one_eq_one).trans (((TensorData.free (G i) Q).mat_one _).trans one_eq_one)
      map_comp _ _ := HSFormal.AsymptoticObject.hom_ext fun i ↦ (TensorData.free (G i) Q).mat_mul _ _ }
  additive := ⟨fun {_ _ f g} ↦ HSFormal.AsymptoticObject.hom_ext fun i ↦
    (TensorData.free (G i) Q).mat_add (f.1 i) (g.1 i)⟩
  map_star f := HSFormal.AsymptoticObject.hom_ext fun i ↦ (TensorData.free (G i) Q).mat_transpose (f.1 i)

lemma isIndexwise_tensorQG : IsIndexwise (tensorQG G Q) := fun M s ↦
  HSFormal.AsymptoticObject.hom_ext fun j ↦ by
    change (TensorData.free (G j) Q).mat ((FreeQG.idem M s).1 j) = (FreeQG.idem (M.tensorObj Q) s).1 j
    erw [idem_val, idem_val]
    split_ifs
    exacts [(congrArg (TensorData.free (G j) Q).mat one_eq_one).trans
      (((TensorData.free (G j) Q).mat_one _).trans one_eq_one), (TensorData.free (G j) Q).mat_zero]

lemma restrict_tensorQG_factorFS (i : ℕ) :
    (isIndexwise_tensorQG G Q).restrict {i} ≫ FreeQG.factorFS G i =
      FreeQG.factorFS G i ≫ (TensorData.free (G i) Q).functor :=
  rfl

theorem toPoint_tensorInv {H : Type*} [Group H] (π : ∀ i, G i →* H) {Q : Type} [Fintype Q]
    (ρ : H →* Equiv.Perm Q) :
    letI : ∀ i, MulAction (G i) Q := fun i ↦ MulAction.compHom Q (ρ.comp (π i))
    LTheory.toPoint G π ≫ (HSFormal.AsymptoticCategory.tensorInv ρ : LTheory.asymptoticInvCat π PUnit ⟶ _) =
      tensorQG G Q ≫ LTheory.toPoint G π :=
  rfl

variable {G}

lemma restrict_forgetQG_factorFS (i : ℕ) :
    isIndexwise_forgetQG.restrict {i} ≫ FreeQG.factorFS (fun _ ↦ Unit) i =
      FreeQG.factorFS G i ≫ LTheory.PermRep.forget (G i) (G i) ≫ (TensorData.flatten (G i)).functor := by
  refine LTheory.InvCat.hom_ext (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun M N f ↦ ?_)
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  refine LTheory.PermRep.hom_ext (Matrix.ext fun b' b ↦ ?_)
  change ((f.hom.1 i).submatrix (AsymptoticObject.forgetCoord N.obj i) (AsymptoticObject.forgetCoord M.obj i)) b' b =
    (TensorData.flatten (G i)).mat (f.hom.1 i) b' b
  simp [TensorData.mat, TensorData.flatten, AsymptoticObject.forgetCoord]
  erw [Matrix.submatrix_apply, Matrix.submatrix_apply]
  simp [Matrix.kroneckerMap_apply]
  rfl

variable (G) in

private def signAt (i : ℕ) : LTheory.Lconc (LTheory.finSuppFreeQG G {i}) 4 →+ (G i → ℂ) :=
  PermRep.sign₄Hom.comp (LTheory.Lconc.map (FreeQG.factorFS G i))

variable (G) in

protected def sigAt (i : ℕ) : LTheory.Lconc (LTheory.finSuppFreeQG G {i}) 4 →+ ℤ :=
  (PermRep.sigHom 2 (by norm_num) even_two).comp (LTheory.Lconc.map (FreeQG.factorFS G i))

lemma signAt_apply_one (i : ℕ) (w : LTheory.Lconc (LTheory.finSuppFreeQG G {i}) 4) :
    signAt G i w 1 = FreeQG.sigAt G i w :=
  signHom_apply_one _ _ even_two _

variable (G) in

private def signSeq : (∀ i, LTheory.Lconc (LTheory.finSuppFreeQG G {i}) 4) →+ ∀ i, G i → ℂ :=
  AddMonoidHom.pi fun i ↦ (signAt G i).comp (Pi.evalAddMonoidHom _ i)

lemma map_signAt_mk (w : ∀ i, LTheory.Lconc (LTheory.finSuppFreeQG G {i}) 4) :
    LTheory.Tail.map (signAt G) (QuotientAddGroup.mk w) = QuotientAddGroup.mk (signSeq G w) :=
  rfl

lemma signAt_restrict_tensorQG (i : ℕ) (w : LTheory.Lconc (LTheory.finSuppFreeQG G {i}) 4) :
    signAt G i (LTheory.Lconc.map ((isIndexwise_tensorQG G Q).restrict {i}) w) =
      permChar (G i) Q * signAt G i w := by
  rw [signAt, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply
    (LTheory.Lconc.map _), ← LTheory.Lconc.map_comp, restrict_tensorQG_factorFS, LTheory.Lconc.map_comp,
    AddMonoidHom.comp_apply]
  exact TensorData.signHom_map _ 2 _ even_two _

variable (G) in

private def tensorAt (i : ℕ) : AddMonoid.End (LTheory.Lconc (LTheory.finSuppFreeQG G {i}) 4) :=
  LTheory.Lconc.map ((isIndexwise_tensorQG G Q).restrict {i})

lemma sigAt_restrict_forgetQG (i : ℕ) (w : LTheory.Lconc (LTheory.finSuppFreeQG G {i}) 4) :
    FreeQG.sigAt (fun _ ↦ Unit) i (LTheory.Lconc.map (isIndexwise_forgetQG.restrict {i}) w) = FreeQG.sigAt G i w := by
  rw [FreeQG.sigAt, FreeQG.sigAt, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply
    (LTheory.Lconc.map _), ← LTheory.Lconc.map_comp, restrict_forgetQG_factorFS, LTheory.Lconc.map_comp,
    LTheory.Lconc.map_comp, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    ← sigHom_map_forget 2 _ even_two (LTheory.Lconc.map (FreeQG.factorFS G i) w)]
  apply Int.cast_injective (α := ℂ)
  rw [← signHom_apply_one, ← signHom_apply_one, signHom_map_flatten]

end FreeQG

namespace Tail

private def germEquiv : LTheory.Tail (fun _ : ℕ ↦ ℤ) ≃+ Germ (atTop : Filter ℕ) ℤ :=
  (QuotientAddGroup.quotientAddEquivOfEq (AddSubgroup.ext fun _ ↦ Germ.coe_eq.symm)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (Germ.coeAddHom atTop)
      fun g ↦ Germ.inductionOn g fun f ↦ ⟨f, rfl⟩)

@[simp]
lemma germEquiv_mk (x : ℕ → ℤ) : germEquiv (QuotientAddGroup.mk x) = (x : Germ atTop ℤ) :=
  rfl

end Tail

namespace LowerLTheory

open FreeQG PermRep

variable (𝕃 : LTheory.LowerLTheory) {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  [∀ i, DecidableEq (G i)] {H : Type*} [Group H] (π : ∀ i, G i →* H)

omit [∀ i, DecidableEq (G i)] in

lemma toPoint_surjective₄ : Function.Surjective (𝕃.map (LTheory.toPoint G π) 4) :=
  𝕃.toPoint_surjective π (n := 3) (by norm_num)

private def SignTail : 𝕃.L (LTheory.asymptoticInvCat π PUnit) 4 →+ LTheory.Tail fun i ↦ G i → ℂ :=
  (LTheory.Tail.map (signAt G)).comp (𝕃.tail π (n := 3) (by norm_num))

protected def σtail : 𝕃.L (LTheory.asymptoticInvCat π PUnit) 4 →+ Germ (atTop : Filter ℕ) ℤ :=
  LTheory.Tail.germEquiv.toAddMonoidHom.comp
    ((LTheory.Tail.map (FreeQG.sigAt G)).comp (𝕃.tail π (n := 3) (by norm_num)))

lemma SignTail_toPoint (y : 𝕃.L (LTheory.prodFreeQG G) 4) :
    𝕃.SignTail π (𝕃.map (LTheory.toPoint G π) 4 y) =
      QuotientAddGroup.mk fun i ↦ signAt G i (𝕃.coord (by norm_num) y i) :=
  congrArg (LTheory.Tail.map (signAt G)) (𝕃.tail_toPoint π (n := 3) (by norm_num) y)

lemma σtail_toPoint (y : 𝕃.L (LTheory.prodFreeQG G) 4) :
    𝕃.σtail π (𝕃.map (LTheory.toPoint G π) 4 y) =
      ((fun i ↦ FreeQG.sigAt G i (𝕃.coord (by norm_num) y i) : ℕ → ℤ) : Germ atTop ℤ) :=
  congrArg (LTheory.Tail.germEquiv.toAddMonoidHom.comp (LTheory.Tail.map (FreeQG.sigAt G)))
    (𝕃.tail_toPoint π (n := 3) (by norm_num) y)

theorem SignTail_one (x : 𝕃.L (LTheory.asymptoticInvCat π PUnit) 4) :
    LTheory.Tail.map (fun i ↦ Pi.evalAddMonoidHom (fun _ : G i ↦ ℂ) 1) (𝕃.SignTail π x) =
      LTheory.Tail.map (fun _ ↦ Int.castAddHom ℂ) (LTheory.Tail.germEquiv.symm (𝕃.σtail π x)) := by
  obtain ⟨y, rfl⟩ := 𝕃.toPoint_surjective₄ π x
  rw [SignTail_toPoint, σtail_toPoint, ← LTheory.Tail.germEquiv_mk, AddEquiv.symm_apply_apply,
    LTheory.Tail.map_mk, LTheory.Tail.map_mk]
  simp [signAt_apply_one]

theorem SignTail_tensor (Q : Type) [Fintype Q] [∀ i, MulAction (G i) Q]
    (Ψ : LTheory.asymptoticInvCat π PUnit ⟶ LTheory.asymptoticInvCat π PUnit)
    (hΨ : LTheory.toPoint G π ≫ Ψ = tensorQG G Q ≫ LTheory.toPoint G π)
    (x : 𝕃.L (LTheory.asymptoticInvCat π PUnit) 4) :
    𝕃.SignTail π (𝕃.map Ψ 4 x) =
      LTheory.Tail.map (fun i ↦ AddMonoidHom.mulLeft (permChar (G i) Q)) (𝕃.SignTail π x) := by
  obtain ⟨y, rfl⟩ := 𝕃.toPoint_surjective₄ π x
  rw [map_map, hΨ, ← map_map, SignTail_toPoint, SignTail_toPoint, LTheory.Tail.map_mk]
  congr 1
  funext i
  rw [𝕃.coord_map (isIndexwise_tensorQG G Q), signAt_restrict_tensorQG]
  rfl

theorem σtail_forget (x : 𝕃.L (LTheory.asymptoticInvCat π PUnit) 4) :
    𝕃.σtail (HSFormal.scalarHom H)
        (𝕃.map (HSFormal.AsymptoticCategory.forgetInv : LTheory.asymptoticInvCat π PUnit ⟶ _) 4 x) =
      𝕃.σtail π x := by
  obtain ⟨y, rfl⟩ := 𝕃.toPoint_surjective₄ π x
  erw [map_map, toPoint_forget, ← map_map, σtail_toPoint, σtail_toPoint]
  congr 1
  funext i
  rw [𝕃.coord_map isIndexwise_forgetQG, sigAt_restrict_forgetQG]

theorem eventually_nu_pow_coord_eq_zero (Q : Type) [Fintype Q] [∀ i, MulAction (G i) Q]
    (Ψ : LTheory.asymptoticInvCat π PUnit ⟶ LTheory.asymptoticInvCat π PUnit)
    (hΨ : LTheory.toPoint G π ≫ Ψ = tensorQG G Q ≫ LTheory.toPoint G π)
    (T : AddMonoid.End (𝕃.L (LTheory.asymptoticInvCat π PUnit) 4)) (hT : ∀ z, T z = 𝕃.map Ψ 4 z)
    {p s : ℕ} (y : 𝕃.L (LTheory.prodFreeQG G) 4)
    (hy : (((p : AddMonoid.End (𝕃.L (LTheory.asymptoticInvCat π PUnit) 4)) - T) ^ s)
      (𝕃.map (LTheory.toPoint G π) 4 y) = 0) :
    ∀ᶠ i in atTop, (((p : AddMonoid.End (LTheory.Lconc (LTheory.finSuppFreeQG G {i}) 4)) - tensorAt G Q i) ^ s)
      (𝕃.coord (by norm_num) y i) = 0 := by
  let TP : AddMonoid.End (𝕃.L (LTheory.prodFreeQG G) 4) := 𝕃.map (tensorQG G Q) 4
  set z := (((p : AddMonoid.End (𝕃.L (LTheory.prodFreeQG G) 4)) - TP) ^ s) y
  have h₁ : 𝕃.map (LTheory.toPoint G π) 4 z = 0 :=
    (map_nu_pow_comm _ TP T (fun a ↦ by erw [hT, map_map, map_map, hΨ]) p s y).trans hy
  have h₂ : (QuotientAddGroup.mk (𝕃.coord (by norm_num) z) : LTheory.Tail _) = 0 :=
    (𝕃.tail_toPoint π (n := 3) (by norm_num) _).symm.trans
      ((congrArg (𝕃.tail π (n := 3) (by norm_num)) h₁).trans (map_zero _))
  have h₃ : ∀ᶠ i in atTop, 𝕃.coord (by norm_num) z i = 0 := (QuotientAddGroup.eq_zero_iff _).mp h₂
  refine h₃.mono fun i hi ↦ ?_
  exact (map_nu_pow_comm ((Pi.evalAddMonoidHom _ i).comp (𝕃.coord (by norm_num))) TP
    (tensorAt G Q i) (fun a ↦ 𝕃.coord_map (isIndexwise_tensorQG G Q) (by norm_num) a i) p s
    y).symm.trans hi

theorem σtail_liftPred_dvd (Q : Type) [Fintype Q] [∀ i, MulAction (G i) Q]
    (Ψ : LTheory.asymptoticInvCat π PUnit ⟶ LTheory.asymptoticInvCat π PUnit)
    (hΨ : LTheory.toPoint G π ≫ Ψ = tensorQG G Q ≫ LTheory.toPoint G π)
    (T : AddMonoid.End (𝕃.L (LTheory.asymptoticInvCat π PUnit) 4)) (hT : ∀ z, T z = 𝕃.map Ψ 4 z)
    {p s : ℕ} (hp : p.Prime) (k : ℕ → ℕ) (hG : ∀ i, Fintype.card (G i) = p ^ (k i + 1))
    (g : ∀ i, G i) (hg : ∀ i (q : Q), g i • q ≠ q) (x : 𝕃.L (LTheory.asymptoticInvCat π PUnit) 4)
    (hx : (((p : AddMonoid.End (𝕃.L (LTheory.asymptoticInvCat π PUnit) 4)) - T) ^ s) x = 0) :
    (𝕃.σtail π x).LiftPred fun z ↦ (p : ℤ) ∣ z := by
  obtain ⟨y, rfl⟩ := 𝕃.toPoint_surjective₄ π x
  rw [σtail_toPoint, Germ.liftPred_coe]
  filter_upwards [𝕃.eventually_nu_pow_coord_eq_zero π Q Ψ hΨ T hT y hx] with i hi
  exact prime_dvd_sigHom_of_nu_pow_eq_zero (he := even_two) hp (hG i) (LTheory.Lconc.map (FreeQG.factorFS G i))
    _ _ (permChar_eq_zero (hg i)) (signAt_restrict_tensorQG Q i) hi

theorem σtail_liftPred_dvd_of_fixedData {p n : ℕ} [Fact p.Prime] {M : Type*} [TopologicalSpace M]
    [AddAction ℤ_[p] M] (d : HSFormal.FixedData p n M) [Fintype d.Cp]
    (T : AddMonoid.End (𝕃.L (LTheory.asymptoticInvCat d.π PUnit) 4))
    (hT : ∀ z, T z = 𝕃.map (HSFormal.AsymptoticCategory.tensorInv (HSFormal.tauAction d.Cp) :
      LTheory.asymptoticInvCat d.π PUnit ⟶ LTheory.asymptoticInvCat d.π PUnit) 4 z)
    {s : ℕ} (x : 𝕃.L (LTheory.asymptoticInvCat d.π PUnit) 4)
    (hx : (((p : AddMonoid.End (𝕃.L (LTheory.asymptoticInvCat d.π PUnit) 4)) - T) ^ s) x = 0) :
    (𝕃.σtail d.π x).LiftPred fun z ↦ (p : ℤ) ∣ z :=
  letI : ∀ i, MulAction (d.G i) d.Cp := fun i ↦ MulAction.compHom _ ((HSFormal.tauAction d.Cp).comp (d.π i))
  𝕃.σtail_liftPred_dvd d.π d.Cp _ (toPoint_tensorInv _ d.π (HSFormal.tauAction d.Cp)) T hT Fact.out
    (fun i ↦ i) d.card_G d.gen (fun i q h ↦ d.π_gen_ne_one i (mul_eq_right.mp
      (show d.π i (d.gen i) * q = q from h))) x hx

end LowerLTheory

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Germ
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

namespace HSFormal

open Filter Topology OnePoint Metric LTheory Cubical Cubical.BasedComplex

section ChartCollapse

variable {n : ℕ}

theorem norm_ofLp_le_norm (v : (EuclideanSpace ℝ (Fin n))) : ‖WithLp.ofLp v‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i ↦ PiLp.norm_apply_le v i

private def collapseDen (v : (EuclideanSpace ℝ (Fin n))) : ℝ := min 1 ((6 - ‖WithLp.ofLp v‖) / 2)

theorem continuous_collapseDen : Continuous (collapseDen (n := n)) :=
  continuous_const.min ((continuous_const.sub
    (continuous_norm.comp (PiLp.continuous_ofLp 2 _))).div_const 2)

theorem collapseDen_le_one (v : (EuclideanSpace ℝ (Fin n))) : collapseDen v ≤ 1 := min_le_left _ _

theorem collapseDen_of_le {v : (EuclideanSpace ℝ (Fin n))} (hv : ‖WithLp.ofLp v‖ ≤ 4) : collapseDen v = 1 :=
  min_eq_left (by linarith)

theorem collapseDen_pos_iff {v : (EuclideanSpace ℝ (Fin n))} : 0 < collapseDen v ↔ ‖WithLp.ofLp v‖ < 6 := by
  rw [collapseDen, lt_min_iff]
  constructor
  · rintro ⟨-, h⟩; linarith
  · intro h; exact ⟨one_pos, by linarith⟩

private def chartCollapse : C(OnePoint (EuclideanSpace ℝ (Fin n)), OnePoint (EuclideanSpace ℝ (Fin n))) where
  toFun z := z.elim ∞ fun v ↦ HSFormal.divOrInfty (collapseDen v) v
  continuous_toFun := by
    refine continuous_elim (continuous_divOrInfty continuous_collapseDen continuous_id
      fun v hv h0 ↦ ?_) fun s hs ↦ ?_
    · subst h0
      have : 0 < collapseDen (0 : (EuclideanSpace ℝ (Fin n))) := collapseDen_pos_iff.2 (by simp)
      linarith
    · have hK : IsCompact (WithLp.toLp 2 '' closedBall (0 : Fin n → ℝ) 6 : Set (EuclideanSpace ℝ (Fin n))) :=
        (isCompact_closedBall _ _).image (PiLp.continuous_toLp 2 _)
      refine ⟨_, hK.isClosed, hK, fun v hv ↦ ?_⟩
      have h6 : 6 ≤ ‖WithLp.ofLp v‖ := by
        by_contra h
        exact hv ⟨WithLp.ofLp v, mem_closedBall_zero_iff.2 (not_le.1 h).le, rfl⟩
      rw [divOrInfty_of_nonpos (not_lt.1 (mt collapseDen_pos_iff.1 (not_lt.2 h6)))]
      exact mem_of_mem_nhds hs

@[simp]
theorem chartCollapse_infty : chartCollapse (n := n) ∞ = ∞ := rfl

theorem chartCollapse_coe (v : (EuclideanSpace ℝ (Fin n))) :
    chartCollapse (v : OnePoint (EuclideanSpace ℝ (Fin n))) = HSFormal.divOrInfty (collapseDen v) v := rfl

theorem chartCollapse_coe_of_le {v : (EuclideanSpace ℝ (Fin n))} (hv : ‖WithLp.ofLp v‖ ≤ 4) :
    chartCollapse (v : OnePoint (EuclideanSpace ℝ (Fin n))) = v := by
  rw [chartCollapse_coe, collapseDen_of_le hv, divOrInfty_of_pos one_pos, inv_one, one_smul]

theorem chartCollapse_coe_of_ge {v : (EuclideanSpace ℝ (Fin n))} (hv : 6 ≤ ‖WithLp.ofLp v‖) :
    chartCollapse (v : OnePoint (EuclideanSpace ℝ (Fin n))) = ∞ := by
  rw [chartCollapse_coe, divOrInfty_of_nonpos (not_lt.1 (mt collapseDen_pos_iff.1 (not_lt.2 hv)))]

theorem norm_le_of_chartCollapse_eq {v w : (EuclideanSpace ℝ (Fin n))} (h : chartCollapse (v : OnePoint (EuclideanSpace ℝ (Fin n))) = w) :
    ‖WithLp.ofLp v‖ ≤ ‖WithLp.ofLp w‖ := by
  rw [chartCollapse_coe] at h
  rcases lt_or_ge 0 (collapseDen v) with hd | hd
  · rw [divOrInfty_of_pos hd, OnePoint.coe_eq_coe] at h
    subst h
    rw [WithLp.ofLp_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hd.le)]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_inv₀ hd |>.2 (collapseDen_le_one v))
  · rw [divOrInfty_of_nonpos hd] at h
    exact absurd h.symm (OnePoint.coe_ne_infty w)

theorem chartCollapse_far {v : (EuclideanSpace ℝ (Fin n))} (hv : 4 ≤ ‖WithLp.ofLp v‖) :
    chartCollapse (v : OnePoint (EuclideanSpace ℝ (Fin n))) = ∞ ∨
      ∃ w : (EuclideanSpace ℝ (Fin n)), chartCollapse (v : OnePoint (EuclideanSpace ℝ (Fin n))) = w ∧ 4 ≤ ‖WithLp.ofLp w‖ := by
  induction h : chartCollapse (v : OnePoint (EuclideanSpace ℝ (Fin n))) using OnePoint.rec with
  | infty => exact .inl rfl
  | coe w => exact .inr ⟨w, rfl, hv.trans (norm_le_of_chartCollapse_eq h)⟩

theorem comp_chartCollapse {Z : Type*} (c : OnePoint (EuclideanSpace ℝ (Fin n)) → Z)
    (hc : ∀ w : (EuclideanSpace ℝ (Fin n)), 4 ≤ ‖WithLp.ofLp w‖ → c w = c ∞) (z : OnePoint (EuclideanSpace ℝ (Fin n))) :
    c (chartCollapse z) = c z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe v =>
    rcases le_or_gt ‖WithLp.ofLp v‖ 4 with hv | hv
    · rw [chartCollapse_coe_of_le hv]
    · rw [hc v hv.le]
      rcases chartCollapse_far hv.le with h | ⟨w, h, hw⟩
      · rw [h]
      · rw [h, hc w hw]

end ChartCollapse

section Lift

variable (L : ℝ) [Fact (0 < L)] {n : ℕ}

theorem norm_ofLp_liftVec (x : Fin n → AddCircle L) : ‖WithLp.ofLp (HSFormal.Cubical.BasedComplex.liftVec L x)‖ = ‖x‖ := by
  have h : ∀ i, ‖WithLp.ofLp (HSFormal.Cubical.BasedComplex.liftVec L x) i‖ = ‖x i‖ := fun i ↦ by
    rw [← abs_liftHalf, ← Real.norm_eq_abs]; rfl
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i ↦ ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_)
  · rw [h]; exact norm_le_pi_norm x i
  · rw [← h]; exact norm_le_pi_norm _ i

theorem continuous_comp_liftVec_supNorm {Z : Type*} [TopologicalSpace Z]
    {F : OnePoint (EuclideanSpace ℝ (Fin n)) → Z} (hF : Continuous F) {r : ℝ} (hr : r < L / 2)
    (hconst : ∀ v : EuclideanSpace ℝ (Fin n), r ≤ ‖WithLp.ofLp v‖ → F v = F ∞) :
    Continuous fun x ↦ F (HSFormal.Cubical.BasedComplex.liftVec L x : EuclideanSpace ℝ (Fin n)) := by
  have hL : (0 : ℝ) < L := Fact.out
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  rcases lt_or_ge r ‖x‖ with hx | hx
  · have hev : ∀ᶠ y in 𝓝 x, F (HSFormal.Cubical.BasedComplex.liftVec L y : EuclideanSpace ℝ (Fin n)) = F ∞ := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
      exact hconst _ (by rw [norm_ofLp_liftVec]; exact hy.le)
    exact (continuousAt_const (y := F ∞)).congr (hev.mono fun _ h ↦ h.symm)
  · have hseam : ∀ i, x i ≠ ((-(L / 2) : ℝ) : AddCircle L) := fun i hi ↦ by
      have hnorm : ‖x i‖ = L / 2 := by
        rw [hi, (AddCircle.norm_coe_eq_abs_iff L hL.ne').mpr (by
          rw [abs_neg, abs_of_pos hL, abs_of_pos (by linarith)]), abs_neg,
          abs_of_pos (by linarith)]
      linarith [norm_le_pi_norm x i]
    have h₁ : ∀ i, ContinuousAt (fun y : Fin n → AddCircle L ↦ HSFormal.Cubical.BasedComplex.liftHalf L (y i)) x := fun i ↦
      (continuous_subtype_val.continuousAt.comp
        (AddCircle.continuousAt_equivIco L _ (hseam i))).comp
        (f := fun y : Fin n → AddCircle L ↦ y i) (continuous_apply i).continuousAt
    have h : ContinuousAt (HSFormal.Cubical.BasedComplex.liftVec L) x :=
      (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.mpr h₁)
    exact hF.continuousAt.comp (OnePoint.continuous_coe.continuousAt.comp h)

end Lift

section GermCollapse

variable (n : ℕ)

protected def germCollapse : C(Fin n → AddCircle (16 : ℝ), HSFormal.RoundSphere n) where
  toFun x := HSFormal.RoundSphere.toOnePoint.symm (chartCollapse (HSFormal.Cubical.BasedComplex.liftVec 16 x : OnePoint _))
  continuous_toFun := HSFormal.RoundSphere.toOnePoint.symm.continuous.comp <|
    continuous_comp_liftVec_supNorm 16 chartCollapse.continuous (r := 6) (by norm_num)
      fun _ hv ↦ chartCollapse_coe_of_ge hv

variable {n}

theorem germCollapse_apply (x : Fin n → AddCircle (16 : ℝ)) :
    HSFormal.germCollapse n x = HSFormal.RoundSphere.toOnePoint.symm (chartCollapse (HSFormal.Cubical.BasedComplex.liftVec 16 x : OnePoint _)) :=
  rfl

theorem germCollapse_of_norm_le {x : Fin n → AddCircle (16 : ℝ)} (hx : ‖x‖ ≤ 4) :
    HSFormal.germCollapse n x = HSFormal.RoundSphere.toOnePoint.symm (HSFormal.Cubical.BasedComplex.liftVec 16 x : OnePoint _) := by
  rw [germCollapse_apply, chartCollapse_coe_of_le (by rwa [norm_ofLp_liftVec])]

theorem germCollapse_of_le_norm {x : Fin n → AddCircle (16 : ℝ)} (hx : 6 ≤ ‖x‖) :
    HSFormal.germCollapse n x = HSFormal.RoundSphere.infty := by
  rw [germCollapse_apply, chartCollapse_coe_of_ge (by rwa [norm_ofLp_liftVec])]; rfl

theorem norm_le_of_germCollapse_eq {x : Fin n → AddCircle (16 : ℝ)} {w : EuclideanSpace ℝ (Fin n)}
    (h : HSFormal.germCollapse n x = HSFormal.RoundSphere.toOnePoint.symm (w : OnePoint _)) :
    ‖x‖ ≤ ‖WithLp.ofLp w‖ := by
  rw [← norm_ofLp_liftVec 16]
  exact norm_le_of_chartCollapse_eq h

theorem liftVec_eq_of_germCollapse_eq {x : Fin n → AddCircle (16 : ℝ)}
    {w : EuclideanSpace ℝ (Fin n)}
    (h : HSFormal.germCollapse n x = HSFormal.RoundSphere.toOnePoint.symm (w : OnePoint _))
    (hw : ‖WithLp.ofLp w‖ ≤ 4) : ‖x‖ ≤ 4 ∧ HSFormal.Cubical.BasedComplex.liftVec 16 x = w := by
  have hx := (norm_le_of_germCollapse_eq h).trans hw
  refine ⟨hx, ?_⟩
  rw [germCollapse_of_norm_le hx] at h
  exact OnePoint.coe_injective (HSFormal.RoundSphere.toOnePoint.symm.injective h)

theorem germCollapse_far {x : Fin n → AddCircle (16 : ℝ)} (hx : 4 ≤ ‖x‖) :
    HSFormal.germCollapse n x = HSFormal.RoundSphere.infty ∨ ∃ w : EuclideanSpace ℝ (Fin n),
      HSFormal.germCollapse n x = HSFormal.RoundSphere.toOnePoint.symm (w : OnePoint _) ∧ 4 ≤ ‖WithLp.ofLp w‖ :=
  chartCollapse_far (by rwa [norm_ofLp_liftVec])

theorem comp_germCollapse {Z : Type*} (c : HSFormal.RoundSphere n → Z)
    (hc : ∀ w : EuclideanSpace ℝ (Fin n), 4 ≤ ‖WithLp.ofLp w‖ →
      c (HSFormal.RoundSphere.toOnePoint.symm (w : OnePoint _)) = c HSFormal.RoundSphere.infty)
    (x : Fin n → AddCircle (16 : ℝ)) :
    c (HSFormal.germCollapse n x) = c (HSFormal.RoundSphere.toOnePoint.symm (HSFormal.Cubical.BasedComplex.liftVec 16 x : OnePoint _)) :=
  comp_chartCollapse (fun z ↦ c (HSFormal.RoundSphere.toOnePoint.symm z)) hc _

end GermCollapse

theorem FixedData.fhatS_germCollapse {p : ℕ} [Fact p.Prime] {n : ℕ} {M : Type*}
    [TopologicalSpace M] [AddAction ℤ_[p] M] [ContinuousVAdd ℤ_[p] M] [LocallyCompactSpace M]
    [FirstCountableTopology M] (d : HSFormal.FixedData p n M) (x : Fin n → AddCircle (16 : ℝ)) :
    d.fhatS (HSFormal.germCollapse n x) = d.torusLabel x :=
  comp_germCollapse d.fhatS (fun w hw ↦ by
    change d.fhat w = ∞
    rw [d.fhat_coe, if_neg (not_lt.2 (by linarith [norm_ofLp_le_norm w]))]) x

protected def germMesh (i : ℕ) : ℕ := i + 2

protected instance (i : ℕ) : NeZero (HSFormal.germMesh i) := ⟨Nat.succ_ne_zero _⟩

theorem two_le_germMesh (i : ℕ) : 2 ≤ HSFormal.germMesh i := Nat.le_add_left 2 i

theorem tendsto_germMesh : Tendsto HSFormal.germMesh atTop atTop :=
  tendsto_add_atTop_nat 2

theorem germ_isControlledDuality (n : ℕ) (c : C(HSFormal.RoundSphere n, HSFormal.RoundSphere n)) :
    HSFormal.Cubical.BasedComplex.IsControlledDuality (fun i ↦ HSFormal.Cubical.BasedComplex.torusCP.duality (HSFormal.germMesh i) n)
      fun i σ ↦ c (HSFormal.germCollapse n (HSFormal.Cubical.BasedComplex.torus.center 16 (HSFormal.germMesh i) n σ.1)) :=
  (HSFormal.Cubical.BasedComplex.torusCP.isControlledDuality 16 n tendsto_germMesh).comp
    (CompactSpace.uniformContinuous_of_continuous (c.comp (HSFormal.germCollapse n)).continuous)

protected def manifoldGerm : HSFormal.ManifoldGerm := fun _ cd c ↦
  LTheory.Lconc.cls ((germ_isControlledDuality cd.n c).toAsymptotic (HSFormal.scalarHom cd.Cp))

theorem manifoldGerm_def {p : ℕ} (cd : HSFormal.ControlData p) (c : C(HSFormal.RoundSphere cd.n, HSFormal.RoundSphere cd.n)) :
    HSFormal.manifoldGerm cd c =
      LTheory.Lconc.cls ((germ_isControlledDuality cd.n c).toAsymptotic (HSFormal.scalarHom cd.Cp)) :=
  rfl

theorem germHomotopyInvariance : HSFormal.GermHomotopyInvariance HSFormal.manifoldGerm := by
  intro p _ cd c₀ c₁ h
  have := HSFormal.Cubical.BasedComplex.torusCP.cls_eq_of_homotopic (HSFormal.scalarHom cd.Cp) 16 cd.n tendsto_germMesh
    (h.comp (ContinuousMap.Homotopic.refl (HSFormal.germCollapse cd.n)))
  rw [manifoldGerm_def, manifoldGerm_def]
  exact this

theorem FixedData.manifoldGerm_fhatS {p : ℕ} [Fact p.Prime] {n : ℕ} {M : Type*}
    [TopologicalSpace M] [AddAction ℤ_[p] M] [ContinuousVAdd ℤ_[p] M] [LocallyCompactSpace M]
    [FirstCountableTopology M] (d : HSFormal.FixedData p n M) :
    HSFormal.manifoldGerm d.control d.fhatS =
      LTheory.Lconc.cls (((HSFormal.Cubical.BasedComplex.torusCP.isControlledDuality 16 n tendsto_germMesh).comp
        (CompactSpace.uniformContinuous_of_continuous d.continuous_torusLabel)).toAsymptotic
          (HSFormal.scalarHom d.Cp)) :=
  HSFormal.Cubical.BasedComplex.IsControlledDuality.cls_toAsymptotic_congr _ _ _
    (funext fun _ ↦ funext fun _ ↦ d.fhatS_germCollapse _)

end HSFormal
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Theorem63
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Filter Topology Metric AsymptoticCategory AsymptoticObject
open scoped Pointwise

noncomputable section

section Cover

variable {H : Type} [Group H] [Fintype H] {X : Type} [MetricSpace X] [MulAction H X]
  [IsIsometricSMul H X]

omit [IsIsometricSMul H X] in

theorem exists_sep_radius (hfree : ∀ (h : H) (x : X), h • x = x → h = 1) (x : X) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ h : H, h ≠ 1 → 4 * ε < dist (h • x) x := by
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ∀ h : H, h ≠ 1 → 4 * ε < dist (h • x) x := by
    refine eventually_mem_nhdsWithin.and ?_
    rw [Filter.eventually_all]
    intro h
    by_cases hh : h = 1
    · exact Eventually.of_forall fun _ h' ↦ absurd hh h'
    have hd : 0 < dist (h • x) x := dist_pos.2 fun e ↦ hh (hfree h x e)
    have ht : Tendsto (fun ε : ℝ ↦ 4 * ε) (𝓝 0) (𝓝 0) := by
      have hc : Continuous fun ε : ℝ ↦ 4 * ε := continuous_const.mul continuous_id
      simpa using hc.tendsto 0
    exact nhdsWithin_le_nhds ((ht.eventually (gt_mem_nhds hd)).mono fun _ h' _ ↦ h')
  exact hev.exists

private def orbitPiece (x : X) (ε : ℝ) : Set X := ⋃ h : H, h • closedBall x ε

theorem isClosedInv_orbitPiece (x : X) (ε : ℝ) : LTheory.IsClosedInv H (orbitPiece (H := H) x ε) := by
  refine ⟨isClosed_iUnion_of_finite fun h ↦ ?_, fun g ↦ ?_⟩
  · rw [Metric.smul_closedBall]
    exact isClosed_closedBall
  · rw [orbitPiece, Set.smul_set_iUnion]
    simp_rw [smul_smul]
    exact (Equiv.mulLeft g).surjective.iUnion_comp (fun h ↦ h • closedBall x ε)

theorem exists_trivializingCover [CompactSpace X] (hfree : ∀ (h : H) (x : X), h • x = x → h = 1) :
    ∃ (s : ℕ) (_ : 0 < s) (T : Fin s → Set X) (W₀ : Fin s → Set X),
      (∀ a, LTheory.IsClosedInv H (T a)) ∧ ⋃ a, T a = Set.univ ∧ (∀ a, IsOpen (W₀ a)) ∧
      (∀ a, ∀ h : H, h ≠ 1 → Disjoint (h • W₀ a) (W₀ a)) ∧ (∀ a, T a ⊆ ⋃ h : H, h • W₀ a) := by
  choose ε hε hsep using exists_sep_radius hfree
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : X ↦ ball x (ε x))
    (fun _ ↦ isOpen_ball) fun x _ ↦ Set.mem_iUnion.2 ⟨x, mem_ball_self (hε x)⟩
  let pt : Fin (t.card + 1) → Option X := fun a ↦
    if h : (a : ℕ) < t.card then some (t.equivFin.symm ⟨a, h⟩ : X) else none
  let T : Fin (t.card + 1) → Set X := fun a ↦ (pt a).elim ∅ fun x ↦ orbitPiece (H := H) x (ε x)
  let W₀ : Fin (t.card + 1) → Set X := fun a ↦ (pt a).elim ∅ fun x ↦ ball x (2 * ε x)
  refine ⟨t.card + 1, Nat.succ_pos _, T, W₀, fun a ↦ ?_, ?_, fun a ↦ ?_, fun a h hh ↦ ?_,
    fun a ↦ ?_⟩
  · rcases hpa : pt a with _ | x <;> simp only [T, hpa, Option.elim_none, Option.elim_some]
    · exact ⟨isClosed_empty, fun _ ↦ Set.smul_set_empty⟩
    · exact isClosedInv_orbitPiece x (ε x)
  · refine Set.eq_univ_of_forall fun y ↦ ?_
    obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
    obtain ⟨k, hk⟩ : ∃ k : Fin t.card, (t.equivFin.symm k : X) = x :=
      ⟨t.equivFin ⟨x, hx⟩, by simp⟩
    refine Set.mem_iUnion.2 ⟨⟨k, k.2.trans (Nat.lt_succ_self _)⟩, ?_⟩
    have hpt : pt ⟨k, k.2.trans (Nat.lt_succ_self _)⟩ = some x := by
      simp only [pt, dif_pos k.2]
      exact congrArg some hk
    simp only [T, hpt, Option.elim_some]
    exact Set.mem_iUnion.2 ⟨1, by rw [one_smul]; exact ball_subset_closedBall hy⟩
  · rcases hpa : pt a with _ | x <;> simp only [W₀, hpa, Option.elim_none, Option.elim_some]
    · exact isOpen_empty
    · exact isOpen_ball
  · rcases hpa : pt a with _ | x <;> simp only [W₀, hpa, Option.elim_none, Option.elim_some]
    · simp
    · rw [Metric.smul_ball]
      exact ball_disjoint_ball (by linarith [hsep x h hh])
  · rcases hpa : pt a with _ | x <;> simp only [T, W₀, hpa, Option.elim_none, Option.elim_some]
    · exact Set.empty_subset _
    · refine Set.iUnion_mono fun h ↦ Set.smul_set_mono ?_
      exact closedBall_subset_ball (by linarith [hε x])

end Cover

section Theorem63

variable (𝕃 : LTheory.LowerLTheory) {H : Type} [Group H] {G : ℕ → Type} [∀ i, Group (G i)]
  [∀ i, Fintype (G i)] (π : ∀ i, G i →* H)

theorem forgetControl_comp_tensor (X : Type) [MulAction H X] [PseudoEMetricSpace X] {Q : Type}
    [Fintype Q] (ρ : H →* Equiv.Perm Q) :
    AsymptoticCategory.forgetControl π X ≫ (HSFormal.AsymptoticCategory.tensorInv ρ :
      LTheory.asymptoticInvCat π PUnit ⟶ LTheory.asymptoticInvCat π PUnit) =
      LTheory.tensorHom π X ρ ≫ AsymptoticCategory.forgetControl π X :=
  LTheory.InvCat.hom_ext (pushTail_comp_tensor ρ (fun _ _ ↦ rfl) uniformContinuous_const)

theorem σtail_forgetControl_liftPred_dvd [Fintype H] [∀ i, DecidableEq (G i)] {X : Type}
    [MetricSpace X] [CompactSpace X] [MulAction H X] [IsIsometricSMul H X]
    (hfree : ∀ (h : H) (x : X), h • x = x → h = 1) {p : ℕ} (hp : p.Prime)
    (hH : Fintype.card H = p) (k : ℕ → ℕ) (hG : ∀ i, Fintype.card (G i) = p ^ (k i + 1))
    (g : ∀ i, G i) (hg : ∀ i, π i (g i) ≠ 1) (x : 𝕃.L (LTheory.asymptoticInvCat π X) 4) :
    (𝕃.σtail π (𝕃.map (AsymptoticCategory.forgetControl π X) 4 x)).LiftPred fun z ↦ (p : ℤ) ∣ z := by
  obtain ⟨s, hs, T, W₀, hT, hcover, hW₀, hdisj, hTW⟩ := exists_trivializingCover (H := H) hfree
  have h62 := lemma_6_2 π 𝕃 hs T hT hcover W₀ hW₀ hdisj hTW 4
  letI : ∀ i, MulAction (G i) H := fun i ↦ MulAction.compHom H ((HSFormal.tauAction H).comp (π i))
  refine 𝕃.σtail_liftPred_dvd π H _ (FreeQG.toPoint_tensorInv G π (HSFormal.tauAction H))
    (𝕃.mapEnd (HSFormal.AsymptoticCategory.tensorInv (HSFormal.tauAction H)) 4) (fun _ ↦ rfl) (s := s) hp k hG g
    (fun i q h ↦ hg i (mul_eq_right.mp (show π i (g i) * q = q from h))) _ ?_
  rw [← map_nu_pow_comm (𝕃.map (AsymptoticCategory.forgetControl π X) 4) (𝕃.mapEnd (LTheory.tensorHom π X (HSFormal.tauAction H)) 4)
    _ (fun a ↦ by
      change 𝕃.map _ 4 (𝕃.map _ 4 a) = 𝕃.map _ 4 (𝕃.map _ 4 a)
      erw [LTheory.LowerLTheory.map_comp_apply, LTheory.LowerLTheory.map_comp_apply,
        forgetControl_comp_tensor]) p s x, ← hH, h62]
  exact map_zero _

theorem theorem_6_3 {p : ℕ} [hp : Fact p.Prime] (cd : HSFormal.ControlData p) (Γ : HSFormal.TailGroups p cd.Cp)
    [∀ i, DecidableEq (Γ.G i)]
    (x : 𝕃.L (LTheory.asymptoticInvCat Γ.π (sphere (0 : EuclideanSpace ℂ (Fin cd.m)) 1)) 4) :
    𝕃.σtail Γ.π (𝕃.map (cd.forgetControlT Γ) 4 x) ∈ HSFormal.divTail p := by
  haveI : Finite cd.Cp := Nat.finite_of_card_ne_zero (by rw [cd.card_Cp]; exact hp.out.ne_zero)
  letI : Fintype cd.Cp := Fintype.ofFinite _
  have hH : Fintype.card cd.Cp = p := by rw [← Nat.card_eq_fintype_card, cd.card_Cp]
  have hcard (i : ℕ) : ∃ k, Fintype.card (Γ.G i) = p ^ (k + 1) := by
    obtain ⟨n, hn⟩ := (IsPGroup.iff_card (G := Γ.G i)).mp (Γ.isPGroup i)
    have hdvd := Subgroup.card_dvd_of_surjective (Γ.π i) (Γ.surjective i)
    rw [cd.card_Cp, hn] at hdvd
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := Nat.exists_eq_add_one.mpr <| Nat.pos_of_ne_zero fun h0 ↦
      hp.out.one_lt.ne' (Nat.dvd_one.mp (by simpa [h0] using hdvd))
    exact ⟨k, by rw [← Nat.card_eq_fintype_card, hn]⟩
  choose k hk using hcard
  have hgen (i : ℕ) : ∃ g : Γ.G i, Γ.π i g ≠ 1 := by
    haveI : Nontrivial cd.Cp :=
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [hH]; exact hp.out.one_lt)
    obtain ⟨c, hc⟩ := exists_ne (1 : cd.Cp)
    obtain ⟨g, rfl⟩ := Γ.surjective i c
    exact ⟨g, hc⟩
  choose g hg using hgen
  exact σtail_forgetControl_liftPred_dvd 𝕃 Γ.π (fun h v hv ↦ Subtype.ext
    (eq_one_of_smul_sphere_eq (z := (h : Circle)) hv)) hp.out hH k hk g hg x

end Theorem63

namespace LowerLTheory

variable (𝕃 : LTheory.LowerLTheory)

theorem mvBdryOf_natural {A B A₂ B₂ : LTheory.InvCat} {F : LTheory.KaroubiFiltration A} {F' : LTheory.KaroubiFiltration B}
    {F₂ : LTheory.KaroubiFiltration A₂} {F₂' : LTheory.KaroubiFiltration B₂} {Φ : LTheory.FiltrationHom F F'}
    {Φ₂ : LTheory.FiltrationHom F₂ F₂'} (hΦ : LTheory.IsUnitaryEquiv Φ.quot) (hΦ₂ : LTheory.IsUnitaryEquiv Φ₂.quot)
    {C₁ C₂ : LTheory.InvCat} (u₁ : F.sub ≅ C₁) (u₂ : F₂.sub ≅ C₂) (α : LTheory.FiltrationHom F F₂)
    (β : LTheory.FiltrationHom F' F₂') (c : C₁ ⟶ C₂) (hαβ : Φ.toHom ≫ β.toHom = α.toHom ≫ Φ₂.toHom)
    (hc : u₁.hom ≫ c = α.sub ≫ u₂.hom) (n : ℤ) :
    (𝕃.map c n).comp (𝕃.mvBdryOf Φ hΦ u₁ n) =
      (𝕃.mvBdryOf Φ₂ hΦ₂ u₂ n).comp (𝕃.map β.toHom (n + 1)) := by
  ext x
  have h := DFunLike.congr_fun
    (𝕃.cutOf_natural hΦ hΦ₂ F'.proj F₂'.proj α β β.toHom hαβ β.comp_proj.symm n) x
  simp only [AddMonoidHom.comp_apply] at h
  change 𝕃.map c n (𝕃.map u₁.hom n (𝕃.cutOf hΦ F'.proj n x)) =
    𝕃.map u₂.hom n (𝕃.cutOf hΦ₂ F₂'.proj n (𝕃.map β.toHom (n + 1) x))
  rw [← h, map_comp_apply, map_comp_apply, hc]

end LowerLTheory

section MV41

variable {H : Type} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  {X : Type} [MulAction H X] [PseudoEMetricSpace X] [CompactSpace X] [IsIsometricSMul H X]

variable (π : ∀ i, G i →* H) in

protected def mvBdry41 (𝕃 : LTheory.LowerLTheory) {A B : Set X} (hA : LTheory.IsClosedInv H A) (hB : LTheory.IsClosedInv H B)
    (n : ℤ) :
    𝕃.L (LTheory.supportKaroubiFiltration π (A ∪ B)).sub (n + 1) →+
      𝕃.L (LTheory.supportKaroubiFiltration π (A ∩ B)).sub n :=
  𝕃.mvBdryOf (LTheory.excisionHom π A B) (isUnitaryEquiv_excision hA hB)
    (LTheory.supportRestrictSubIso (π := π) (Set.inter_subset_left : A ∩ B ⊆ A)) n

end MV41

section Abstract

variable {A B : LTheory.InvCat} (Θ : A ⟶ B)

theorem subMap_comp_filtSub {F₁ F₂ : LTheory.KaroubiFiltration A} {F₁' F₂' : LTheory.KaroubiFiltration B}
    (h : ∀ X, F₁.U X → F₂.U X) (h' : ∀ X, F₁'.U X → F₂'.U X)
    (h₁ : ∀ X, F₁.U X → F₁'.U (Θ.F.obj X)) (h₂ : ∀ X, F₂.U X → F₂'.U (Θ.F.obj X)) :
    A.subMap h ≫ (⟨Θ, h₂⟩ : LTheory.FiltrationHom F₂ F₂').sub =
      (⟨Θ, h₁⟩ : LTheory.FiltrationHom F₁ F₁').sub ≫ B.subMap h' :=
  rfl

theorem restrictSubIso_comp_filtSub {F G : LTheory.KaroubiFiltration A} {F' G' : LTheory.KaroubiFiltration B}
    [G.U.IsStableUnderRetracts] [G'.U.IsStableUnderRetracts]
    (hFG : ∀ X, F.U X → G.U X) (hF'G' : ∀ X, F'.U X → G'.U X)
    (hF : ∀ X, F.U X → F'.U (Θ.F.obj X)) (hG : ∀ X, G.U X → G'.U (Θ.F.obj X))
    (hR : ∀ X, (F.restrict G.U).U X →
      (F'.restrict G'.U).U ((⟨Θ, hG⟩ : LTheory.FiltrationHom G G').sub.F.obj X)) :
    (F.restrictSubIso G.U hFG).hom ≫ (⟨Θ, hF⟩ : LTheory.FiltrationHom F F').sub =
      (⟨(⟨Θ, hG⟩ : LTheory.FiltrationHom G G').sub, hR⟩ :
        LTheory.FiltrationHom (F.restrict G.U) (F'.restrict G'.U)).sub ≫
        (F'.restrictSubIso G'.U hF'G').hom :=
  rfl

end Abstract

section SupportHom

variable {H : Type} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  {π : ∀ i, G i →* H} {X : Type} [MulAction H X] [PseudoEMetricSpace X]
  {H' : Type} [Group H'] {G' : ℕ → Type} [∀ i, Group (G' i)] [∀ i, Fintype (G' i)]
  {π' : ∀ i, G' i →* H'} {X' : Type} [MulAction H' X'] [PseudoEMetricSpace X']

variable (π π') in

private structure SupportHom (j : X → X') where
  toHom : LTheory.asymptoticInvCat π X ⟶ LTheory.asymptoticInvCat π' X'
  map_mem : ∀ {S : Set X} {S' : Set X'}, Set.MapsTo j S S' → ∀ P,
    (LTheory.supportKaroubiFiltration π S).U P → (LTheory.supportKaroubiFiltration π' S').U (toHom.F.obj P)

namespace SupportHom

variable {j : X → X'} (Φ : SupportHom π π' j)

private def filt {S : Set X} {S' : Set X'} (h : Set.MapsTo j S S') :
    LTheory.FiltrationHom (LTheory.supportKaroubiFiltration π S) (LTheory.supportKaroubiFiltration π' S') :=
  ⟨Φ.toHom, Φ.map_mem h⟩

protected abbrev sub {S : Set X} {S' : Set X'} (h : Set.MapsTo j S S') :
    (LTheory.supportKaroubiFiltration π S).sub ⟶ (LTheory.supportKaroubiFiltration π' S').sub :=
  (Φ.filt h).sub

private def restrictFilt {Y A : Set X} {Y' A' : Set X'} (hY : Set.MapsTo j Y Y')
    (hA : Set.MapsTo j A A') :
    LTheory.FiltrationHom (LTheory.supportRestrictFiltration π Y A) (LTheory.supportRestrictFiltration π' Y' A') :=
  ⟨Φ.sub hA, fun P h ↦ Φ.map_mem hY P.obj h⟩

theorem supportIncl_comp_sub {S T : Set X} {S' T' : Set X'} (hST : S ⊆ T) (hST' : S' ⊆ T')
    (hS : Set.MapsTo j S S') (hT : Set.MapsTo j T T') :
    LTheory.supportIncl (π := π) hST ≫ Φ.sub hT = Φ.sub hS ≫ LTheory.supportIncl hST' :=
  subMap_comp_filtSub Φ.toHom _ _ _ _

theorem map_supportIncl (𝕃 : LTheory.LowerLTheory) {S T : Set X} {S' T' : Set X'} (hST : S ⊆ T)
    (hST' : S' ⊆ T') (hS : Set.MapsTo j S S') (hT : Set.MapsTo j T T') (n : ℤ) :
    (𝕃.map (Φ.sub hT) n).comp (𝕃.map (LTheory.supportIncl (π := π) hST) n) =
      (𝕃.map (LTheory.supportIncl hST') n).comp (𝕃.map (Φ.sub hS) n) :=
  𝕃.map_comp_eq (Φ.supportIncl_comp_sub hST hST' hS hT) n

variable [CompactSpace X] [IsIsometricSMul H X] [CompactSpace X'] [IsIsometricSMul H' X']

theorem mvBdry41_natural (𝕃 : LTheory.LowerLTheory) {A B : Set X} {A' B' : Set X'} (hA : LTheory.IsClosedInv H A)
    (hB : LTheory.IsClosedInv H B) (hA' : LTheory.IsClosedInv H' A') (hB' : LTheory.IsClosedInv H' B')
    (mA : Set.MapsTo j A A') (mB : Set.MapsTo j B B') (n : ℤ) :
    (𝕃.map (Φ.sub (mA.inter_inter mB)) n).comp (LTheory.mvBdry41 π 𝕃 hA hB n) =
      (LTheory.mvBdry41 π' 𝕃 hA' hB' n).comp (𝕃.map (Φ.sub (mA.union_union mB)) (n + 1)) :=
  𝕃.mvBdryOf_natural _ _ _ _ (Φ.restrictFilt (mA.inter_inter mB) mA)
    (Φ.restrictFilt mB (mA.union_union mB)) _
    (subMap_comp_filtSub Φ.toHom (fun _ h ↦ AsymptoticObject.IsSupported.mono Set.subset_union_left h)
      (fun _ h ↦ AsymptoticObject.IsSupported.mono Set.subset_union_left h) _ _)
    (restrictSubIso_comp_filtSub Φ.toHom _ _ _ _ _) n

theorem projSep_natural (𝕃 : LTheory.LowerLTheory) {Y Z S : Set X} {Y' Z' S' : Set X'}
    (hY : LTheory.IsClosedInv H Y) (hZ : LTheory.IsClosedInv H Z) (hYS : Y ⊆ S) (hZS : Z ⊆ S) (hS : S ⊆ Y ∪ Z)
    (hYZ : Disjoint Y Z) (hY' : LTheory.IsClosedInv H' Y') (hZ' : LTheory.IsClosedInv H' Z') (hYS' : Y' ⊆ S')
    (hZS' : Z' ⊆ S') (hS' : S' ⊆ Y' ∪ Z') (hYZ' : Disjoint Y' Z') (mY : Set.MapsTo j Y Y')
    (mZ : Set.MapsTo j Z Z') (mS : Set.MapsTo j S S') (n : ℤ) :
    (𝕃.map (Φ.sub mY) n).comp (LTheory.projSep 𝕃 hY hZ hYS hZS hS hYZ n) =
      (LTheory.projSep 𝕃 hY' hZ' hYS' hZS' hS' hYZ' n).comp (𝕃.map (Φ.sub mS) n) := by
  ext x
  have hsq := subMap_comp_filtSub Φ.toHom (F₁ := LTheory.supportKaroubiFiltration π Y)
    (F₂ := LTheory.supportKaroubiFiltration π S) (F₁' := LTheory.supportKaroubiFiltration π' Y')
    (F₂' := LTheory.supportKaroubiFiltration π' S') (fun _ h ↦ AsymptoticObject.IsSupported.mono hYS h)
    (fun _ h ↦ AsymptoticObject.IsSupported.mono hYS' h) (Φ.map_mem mY) (Φ.map_mem mS)
  have h : (LTheory.supportIncl (π := π) hYS ≫ (LTheory.supportRestrictFiltration π Z S).proj) ≫
      (Φ.restrictFilt mZ mS).quot =
      Φ.sub mY ≫ (LTheory.supportIncl (π := π') hYS' ≫ (LTheory.supportRestrictFiltration π' Z' S').proj) := by
    rw [assoc, ← LTheory.FiltrationHom.comp_proj, ← assoc, ← assoc]
    exact congrArg (· ≫ (LTheory.supportRestrictFiltration π' Z' S').proj) hsq
  simp only [LTheory.projSep, LTheory.LowerLTheory.projSepOf, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom]
  refine (𝕃.equivOf_symm_natural (isUnitaryEquiv_sep hY hZ hYS hZS hS hYZ)
    (isUnitaryEquiv_sep hY' hZ' hYS' hZS' hS' hYZ') _ _ h n _).symm.trans (congrArg _ ?_)
  exact (𝕃.map_comp_apply _ _ n x).trans ((congrArg (fun Θ ↦ 𝕃.map Θ n x)
    (LTheory.FiltrationHom.comp_proj (Φ.restrictFilt mZ mS)).symm).trans (𝕃.map_comp_apply _ _ n x).symm)

theorem cutBdry_natural (𝕃 : LTheory.LowerLTheory) {A B Z : Set X} {A' B' Z' : Set X'}
    (hA : LTheory.IsClosedInv H A) (hB : LTheory.IsClosedInv H B) (hZ : LTheory.IsClosedInv H Z)
    (hcover : A ∪ B = Set.univ) (hZA : Z ⊆ A) (hZB : Disjoint Z B)
    (hA' : LTheory.IsClosedInv H' A') (hB' : LTheory.IsClosedInv H' B') (hZ' : LTheory.IsClosedInv H' Z')
    (hcover' : A' ∪ B' = Set.univ) (hZA' : Z' ⊆ A') (hZB' : Disjoint Z' B')
    (mA : Set.MapsTo j A A') (mB : Set.MapsTo j B B') (mZ : Set.MapsTo j Z Z') (n : ℤ) :
    (𝕃.map (Φ.sub (mA.inter_inter mB)) n).comp (LTheory.cutBdry 𝕃 hA hB hZ hcover hZA hZB n) =
      (LTheory.cutBdry 𝕃 hA' hB' hZ' hcover' hZA' hZB' n).comp (𝕃.map (Φ.filt mZ).quot (n + 1)) := by
  have mBZ := mB.union_union mZ
  have mS := mA.inter_inter mBZ
  have hsep := Φ.projSep_natural 𝕃 (hA.inter hB) hZ
    (Set.inter_subset_inter_right A Set.subset_union_left)
    (Set.subset_inter hZA Set.subset_union_right)
    (fun _ ⟨hxA, hx⟩ ↦ hx.elim (fun hxB ↦ Or.inl ⟨hxA, hxB⟩) Or.inr)
    (hZB.symm.mono_left Set.inter_subset_right) (hA'.inter hB') hZ'
    (Set.inter_subset_inter_right A' Set.subset_union_left)
    (Set.subset_inter hZA' Set.subset_union_right)
    (fun _ ⟨hxA, hx⟩ ↦ hx.elim (fun hxB ↦ Or.inl ⟨hxA, hxB⟩) Or.inr)
    (hZB'.symm.mono_left Set.inter_subset_right) (mA.inter_inter mB) mZ mS n
  have hiso : (𝕃.map (Φ.sub mS) n).comp
      (𝕃.map (LTheory.supportRestrictSubIso (π := π) (Set.inter_subset_left : A ∩ (B ∪ Z) ⊆ A)).hom n) =
      (𝕃.map (LTheory.supportRestrictSubIso (π := π') (Set.inter_subset_left : A' ∩ (B' ∪ Z') ⊆ A')).hom
        n).comp (𝕃.map (Φ.restrictFilt mS mA).sub n) :=
    𝕃.map_comp_eq (restrictSubIso_comp_filtSub Φ.toHom
    (F := LTheory.supportKaroubiFiltration π (A ∩ (B ∪ Z))) (G := LTheory.supportKaroubiFiltration π A)
    (F' := LTheory.supportKaroubiFiltration π' (A' ∩ (B' ∪ Z'))) (G' := LTheory.supportKaroubiFiltration π' A')
    (fun _ h ↦ AsymptoticObject.IsSupported.mono Set.inter_subset_left h)
    (fun _ h ↦ AsymptoticObject.IsSupported.mono Set.inter_subset_left h) (Φ.map_mem mS) (Φ.map_mem mA)
    (fun P h ↦ Φ.map_mem mS P.obj h)) n
  have hq : (LTheory.supportFiltrationHom (π := π) (Set.subset_union_right : Z ⊆ B ∪ Z)).quot ≫
      (Φ.filt mBZ).quot = (Φ.filt mZ).quot ≫
        (LTheory.supportFiltrationHom (π := π') (Set.subset_union_right : Z' ⊆ B' ∪ Z')).quot := by
    rw [← LTheory.FiltrationHom.comp_quot, ← LTheory.FiltrationHom.comp_quot]
    congr 1
  have hcut := 𝕃.cutOf_natural
    (isUnitaryEquiv_exteriorExcision hA (hB.union hZ)
      (by rw [← Set.union_assoc, hcover, Set.univ_union]))
    (isUnitaryEquiv_exteriorExcision hA' (hB'.union hZ')
      (by rw [← Set.union_assoc, hcover', Set.univ_union]))
    _ _ (Φ.restrictFilt mS mA) (Φ.filt mBZ) _ (Φ.filt mA).incl_comp hq n
  ext x
  have e1 := DFunLike.congr_fun hsep
  have e2 := DFunLike.congr_fun hiso
  have e3 := DFunLike.congr_fun hcut x
  simp only [AddMonoidHom.comp_apply] at e1 e2 e3 ⊢
  simp only [LTheory.cutBdry, AddMonoidHom.comp_apply]
  rw [e1, e2, e3]

end SupportHom

end SupportHom

section CutFlag

variable (H : Type) [Group H] (X : Type) [MulAction H X] [PseudoEMetricSpace X]

protected structure CutFlag (Z : Set X) (m : ℕ) where
  A : Set X
  B : Set X
  Y : ℕ → Set X
  a : ℕ → Set X
  b : ℕ → Set X
  P : Set X
  Q : Set X
  hZ : LTheory.IsClosedInv H Z
  hA : LTheory.IsClosedInv H A
  hB : LTheory.IsClosedInv H B
  ha : ∀ k, LTheory.IsClosedInv H (a k)
  hb : ∀ k, LTheory.IsClosedInv H (b k)
  hP : LTheory.IsClosedInv H P
  hQ : LTheory.IsClosedInv H Q
  cover : A ∪ B = Set.univ
  ZA : Z ⊆ A
  ZB : Disjoint Z B
  top : A ∩ B ⊆ Y m
  succ : ∀ k, Y (k + 1) ⊆ a k ∪ b k
  inter : ∀ k, a k ∩ b k ⊆ Y k
  PY : P ⊆ Y 0
  QY : Q ⊆ Y 0
  YPQ : Y 0 ⊆ P ∪ Q
  PQ : Disjoint P Q

variable {H X}

namespace CutFlag

variable {H' : Type} [Group H'] {X' : Type} [MulAction H' X'] [PseudoEMetricSpace X']
  {Z : Set X} {Z' : Set X'} {m : ℕ}

private structure MapsTo (j : X → X') (F : LTheory.CutFlag H X Z m) (F' : LTheory.CutFlag H' X' Z' m) : Prop where
  Z : Set.MapsTo j Z Z'
  A : Set.MapsTo j F.A F'.A
  B : Set.MapsTo j F.B F'.B
  Y : ∀ k, Set.MapsTo j (F.Y k) (F'.Y k)
  a : ∀ k, Set.MapsTo j (F.a k) (F'.a k)
  b : ∀ k, Set.MapsTo j (F.b k) (F'.b k)
  P : Set.MapsTo j F.P F'.P
  Q : Set.MapsTo j F.Q F'.Q

variable [CompactSpace X] [IsIsometricSMul H X] {G : ℕ → Type} [∀ i, Group (G i)]
  [∀ i, Fintype (G i)] (π : ∀ i, G i →* H) (𝕃 : LTheory.LowerLTheory) (F : LTheory.CutFlag H X Z m)

protected abbrev C (k : ℕ) : LTheory.InvCat := (LTheory.supportKaroubiFiltration π (F.Y k)).sub

protected def cut (n : ℤ) : 𝕃.L (LTheory.exteriorInvCat π Z) (n + 1) →+ 𝕃.L (F.C π m) n :=
  (𝕃.map (LTheory.supportIncl F.top) n).comp (LTheory.cutBdry 𝕃 F.hA F.hB F.hZ F.cover F.ZA F.ZB n)

protected def mvCut (k : ℕ) (n : ℤ) : 𝕃.L (F.C π (k + 1)) (n + 1) →+ 𝕃.L (F.C π k) n :=
  (𝕃.map (LTheory.supportIncl (F.inter k)) n).comp
    ((LTheory.mvBdry41 π 𝕃 (F.ha k) (F.hb k) n).comp
      (𝕃.map (LTheory.supportIncl (F.succ k)) (n + 1)))

private def delta (d : ℤ) : 𝕃.L (LTheory.exteriorInvCat π Z) ((m : ℤ) + d + 1) →+
    𝕃.L (LTheory.supportKaroubiFiltration π F.P).sub d :=
  (LTheory.projSep 𝕃 F.hP F.hQ F.PY F.QY F.YPQ F.PQ d).comp
    ((𝕃.iterDown (F.C π) d (fun k ↦ F.mvCut π 𝕃 k ((k : ℤ) + d)) m).comp
      (F.cut π 𝕃 ((m : ℤ) + d)))

variable [CompactSpace X'] [IsIsometricSMul H' X'] {G' : ℕ → Type} [∀ i, Group (G' i)]
  [∀ i, Fintype (G' i)] {π' : ∀ i, G' i →* H'} {j : X → X'} (Φ : SupportHom π π' j)
  {F' : LTheory.CutFlag H' X' Z' m}

theorem cut_natural (hF : MapsTo j F F') (n : ℤ) :
    (𝕃.map (Φ.sub (hF.Y m)) n).comp (F.cut π 𝕃 n) =
      (F'.cut π' 𝕃 n).comp (𝕃.map (Φ.filt hF.Z).quot (n + 1)) := by
  ext x
  have e1 := DFunLike.congr_fun (Φ.map_supportIncl 𝕃 F.top F'.top (hF.A.inter_inter hF.B)
    (hF.Y m) n)
  have e2 := DFunLike.congr_fun (Φ.cutBdry_natural 𝕃 F.hA F.hB F.hZ F.cover F.ZA F.ZB F'.hA
    F'.hB F'.hZ F'.cover F'.ZA F'.ZB hF.A hF.B hF.Z n) x
  simp only [AddMonoidHom.comp_apply] at e1 e2 ⊢
  simp only [CutFlag.cut, AddMonoidHom.comp_apply]
  rw [e1, e2]

omit [CompactSpace X'] [IsIsometricSMul H' X'] in
theorem mvCut_apply (k : ℕ) (n : ℤ) (x : 𝕃.L (F.C π (k + 1)) (n + 1)) :
    F.mvCut π 𝕃 k n x = 𝕃.map (LTheory.supportIncl (F.inter k)) n
      (LTheory.mvBdry41 π 𝕃 (F.ha k) (F.hb k) n (𝕃.map (LTheory.supportIncl (F.succ k)) (n + 1) x)) := by
  simp only [CutFlag.mvCut, AddMonoidHom.comp_apply]

omit [CompactSpace X'] [IsIsometricSMul H' X'] in
theorem delta_apply (d : ℤ) (x : 𝕃.L (LTheory.exteriorInvCat π Z) ((m : ℤ) + d + 1)) :
    F.delta π 𝕃 d x = LTheory.projSep 𝕃 F.hP F.hQ F.PY F.QY F.YPQ F.PQ d
      (𝕃.iterDown (F.C π) d (fun k ↦ F.mvCut π 𝕃 k ((k : ℤ) + d)) m
        (F.cut π 𝕃 ((m : ℤ) + d) x)) :=
  rfl

private theorem mvCut_natural_aux₁ (hF : MapsTo j F F') (k : ℕ) (n : ℤ)
    (x : 𝕃.L (LTheory.supportKaroubiFiltration π (F.a k ∪ F.b k)).sub (n + 1)) :
    𝕃.map (LTheory.supportIncl (F'.inter k)) n (𝕃.map (Φ.sub ((hF.a k).inter_inter (hF.b k))) n
      (LTheory.mvBdry41 π 𝕃 (F.ha k) (F.hb k) n x)) =
    𝕃.map (LTheory.supportIncl (F'.inter k)) n (LTheory.mvBdry41 π' 𝕃 (F'.ha k) (F'.hb k) n
      (𝕃.map (Φ.sub ((hF.a k).union_union (hF.b k))) (n + 1) x)) := by
  have e := DFunLike.congr_fun (Φ.mvBdry41_natural 𝕃 (F.ha k) (F.hb k) (F'.ha k) (F'.hb k)
    (hF.a k) (hF.b k) n) x
  simp only [AddMonoidHom.comp_apply] at e
  rw [e]

omit [CompactSpace X] [IsIsometricSMul H X] [CompactSpace X'] [IsIsometricSMul H' X'] in
private theorem mvCut_natural_aux₂ (hF : MapsTo j F F') (k : ℕ) (n : ℤ)
    (x : 𝕃.L (F.C π (k + 1)) (n + 1)) :
    𝕃.map (Φ.sub ((hF.a k).union_union (hF.b k))) (n + 1)
      (𝕃.map (LTheory.supportIncl (F.succ k)) (n + 1) x) =
    𝕃.map (LTheory.supportIncl (F'.succ k)) (n + 1) (𝕃.map (Φ.sub (hF.Y (k + 1))) (n + 1) x) := by
  have e := DFunLike.congr_fun (Φ.map_supportIncl 𝕃 (F.succ k) (F'.succ k) (hF.Y (k + 1))
    ((hF.a k).union_union (hF.b k)) (n + 1)) x
  simpa using e

theorem mvCut_natural (hF : MapsTo j F F') (k : ℕ) (n : ℤ) :
    (𝕃.map (Φ.sub (hF.Y k)) n).comp (F.mvCut π 𝕃 k n) =
      (F'.mvCut π' 𝕃 k n).comp (𝕃.map (Φ.sub (hF.Y (k + 1))) (n + 1)) := by
  ext x
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, mvCut_apply π 𝕃 F, mvCut_apply π' 𝕃 F']
  have e1 := DFunLike.congr_fun (Φ.map_supportIncl 𝕃 (F.inter k) (F'.inter k)
    ((hF.a k).inter_inter (hF.b k)) (hF.Y k) n)
  simp only [AddMonoidHom.comp_apply] at e1
  rw [e1, mvCut_natural_aux₁ π 𝕃 F Φ hF, mvCut_natural_aux₂ π 𝕃 F Φ hF]

theorem delta_natural (hF : MapsTo j F F') (d : ℤ) :
    (𝕃.map (Φ.sub hF.P) d).comp (F.delta π 𝕃 d) =
      (F'.delta π' 𝕃 d).comp (𝕃.map (Φ.filt hF.Z).quot ((m : ℤ) + d + 1)) := by
  have hiter := 𝕃.iterDown_natural (fun k ↦ Φ.sub (hF.Y k)) d
    (fun k ↦ F.mvCut_natural π 𝕃 Φ hF k ((k : ℤ) + d)) m
  have hsep := Φ.projSep_natural 𝕃 F.hP F.hQ F.PY F.QY F.YPQ F.PQ F'.hP F'.hQ F'.PY F'.QY F'.YPQ
    F'.PQ hF.P hF.Q (hF.Y 0) d
  ext x
  have e1 := DFunLike.congr_fun hsep
  have e2 := DFunLike.congr_fun hiter
  have e3 := DFunLike.congr_fun (F.cut_natural π 𝕃 Φ hF ((m : ℤ) + d)) x
  simp only [AddMonoidHom.comp_apply] at e1 e2 e3
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, delta_apply, delta_apply, e1, e2, e3]

end CutFlag

end CutFlag

end

end HSFormal.LTheory

namespace HSFormal.RoundSphere

open Metric
open scoped Pointwise

noncomputable section

variable {n : ℕ}

private def amb (z : HSFormal.RoundSphere n) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (HSFormal.roundSphere n (RoundSphere.toOnePoint z) : EuclideanSpace ℝ (Fin (n + 1)))

theorem continuous_amb : Continuous (amb (n := n)) :=
  continuous_subtype_val.comp ((HSFormal.roundSphere n).continuous.comp RoundSphere.toOnePoint.continuous)

theorem norm_amb (z : HSFormal.RoundSphere n) : ‖amb z‖ = 1 :=
  norm_eq_of_mem_sphere (HSFormal.roundSphere n (RoundSphere.toOnePoint z))

theorem dist_eq_norm_amb (z z' : HSFormal.RoundSphere n) : dist z z' = ‖amb z - amb z'‖ := by
  rw [dist_eq, HSFormal.roundDist, Subtype.dist_eq, dist_eq_norm]
  rfl

theorem amb_infty : amb (RoundSphere.infty : HSFormal.RoundSphere n) = HSFormal.northPole n := by
  simp only [amb, RoundSphere.infty, Homeomorph.apply_symm_apply]
  exact roundSphere_infty n

theorem amb_eq_neg_northPole {y : HSFormal.RoundSphere n} (hy : dist y RoundSphere.infty = 2) :
    amb y = -HSFormal.northPole n := by
  have h₁ := norm_add_sq_real (amb y) (HSFormal.northPole n)
  have h₂ := norm_sub_sq_real (amb y) (HSFormal.northPole n)
  rw [← amb_infty, ← dist_eq_norm_amb, hy, amb_infty, norm_amb, norm_northPole] at h₂
  rw [norm_amb, norm_northPole] at h₁
  have h : ‖amb y + HSFormal.northPole n‖ ^ 2 = 0 := by linarith
  rw [eq_neg_iff_add_eq_zero, ← norm_eq_zero]
  exact pow_eq_zero_iff two_ne_zero |>.mp h

protected def coord (k : ℕ) (z : HSFormal.RoundSphere n) : ℝ :=
  if h : k < n + 1 then amb z ⟨k, h⟩ else 0

theorem continuous_coord (k : ℕ) : Continuous (RoundSphere.coord (n := n) k) := by
  by_cases h : k < n + 1
  · have e : RoundSphere.coord (n := n) k = fun z ↦ amb z ⟨k, h⟩ := funext fun _ ↦ dif_pos h
    rw [e]
    exact (PiLp.continuous_apply 2 _ _).comp continuous_amb
  · have e : RoundSphere.coord (n := n) k = fun _ ↦ 0 := funext fun _ ↦ dif_neg h
    rw [e]
    exact continuous_const

theorem coord_val (z : HSFormal.RoundSphere n) (i : Fin (n + 1)) : RoundSphere.coord i z = amb z i := by
  simp [RoundSphere.coord, i.2]

theorem smul_set_eq {G : Type*} [Monoid G] (g : G) (S : Set (HSFormal.RoundSphere n)) : g • S = S :=
  Set.image_id S

theorem coord_last_ne_zero (hn : 0 < n) {y : HSFormal.RoundSphere n} (hy : dist y RoundSphere.infty = 2) {r : ℝ}
    (hr : 0 < r) (hr2 : r < 2) {z : HSFormal.RoundSphere n} (hz : dist y z = r)
    (h0 : ∀ i, 0 < i → i < n → RoundSphere.coord i z = 0) : RoundSphere.coord n z ≠ 0 := by
  intro hlast
  have hw := norm_amb z
  rw [dist_eq_norm_amb, amb_eq_neg_northPole hy] at hz
  have hz' : ‖amb z + HSFormal.northPole n‖ = r := by
    rw [← hz, ← norm_neg]
    congr 1
    abel
  have h₁ := norm_add_sq_real (amb z) (HSFormal.northPole n)
  rw [hz', hw, norm_northPole, HSFormal.northPole, EuclideanSpace.inner_single_right] at h₁
  simp only [one_mul, conj_trivial] at h₁
  have h₂ := EuclideanSpace.norm_sq_eq (amb z)
  rw [hw, Finset.sum_eq_add (0 : Fin (n + 1)) (Fin.last n) (by
      rw [Ne, Fin.ext_iff]; simp; omega) (fun c _ hc ↦ ?_) (by simp) (by simp)] at h₂
  · have hl : amb z (Fin.last n) = 0 := by rw [← coord_val]; simpa using hlast
    rw [hl, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h₂
    norm_num at h₂
    have ha1 : amb z 0 < 1 := by nlinarith
    have ha2 : -1 < amb z 0 := by nlinarith
    nlinarith [mul_pos (sub_pos.mpr ha1) (neg_lt_iff_pos_add.mp ha2)]
  · have hc0 : 0 < (c : ℕ) := Nat.pos_of_ne_zero fun h ↦ hc.1 (Fin.ext h)
    have hcn : (c : ℕ) < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp c.2) fun h ↦ hc.2 (Fin.ext h)
    rw [← coord_val, h0 c hc0 hcn, norm_zero]
    norm_num

end

end HSFormal.RoundSphere

namespace HSFormal.LTheory

open CategoryTheory Category AsymptoticCategory
open scoped Pointwise

noncomputable section

namespace CutFlag

variable {H : Type} [Group H] {n : ℕ} {Z : Set (HSFormal.RoundSphere n)} {m : ℕ}

protected def lift (T : Type) [MulAction H T] [PseudoEMetricSpace T] (F : LTheory.CutFlag H (HSFormal.RoundSphere n) Z m) :
    LTheory.CutFlag H (T × HSFormal.RoundSphere n) (Set.univ ×ˢ Z) m where
  A := Set.univ ×ˢ F.A
  B := Set.univ ×ˢ F.B
  Y k := Set.univ ×ˢ F.Y k
  a k := Set.univ ×ˢ F.a k
  b k := Set.univ ×ˢ F.b k
  P := Set.univ ×ˢ F.P
  Q := Set.univ ×ˢ F.Q
  hZ := ⟨isClosed_univ.prod F.hZ.1, fun h ↦ smul_univ_prod h _⟩
  hA := ⟨isClosed_univ.prod F.hA.1, fun h ↦ smul_univ_prod h _⟩
  hB := ⟨isClosed_univ.prod F.hB.1, fun h ↦ smul_univ_prod h _⟩
  ha k := ⟨isClosed_univ.prod (F.ha k).1, fun h ↦ smul_univ_prod h _⟩
  hb k := ⟨isClosed_univ.prod (F.hb k).1, fun h ↦ smul_univ_prod h _⟩
  hP := ⟨isClosed_univ.prod F.hP.1, fun h ↦ smul_univ_prod h _⟩
  hQ := ⟨isClosed_univ.prod F.hQ.1, fun h ↦ smul_univ_prod h _⟩
  cover := by rw [← Set.prod_union, F.cover, Set.univ_prod_univ]
  ZA := Set.prod_mono subset_rfl F.ZA
  ZB := Set.disjoint_prod.mpr (Or.inr F.ZB)
  top := by rw [Set.prod_inter_prod, Set.inter_self]; exact Set.prod_mono subset_rfl F.top
  succ k := by rw [← Set.prod_union]; exact Set.prod_mono subset_rfl (F.succ k)
  inter k := by
    rw [Set.prod_inter_prod, Set.inter_self]; exact Set.prod_mono subset_rfl (F.inter k)
  PY := Set.prod_mono subset_rfl F.PY
  QY := Set.prod_mono subset_rfl F.QY
  YPQ := by rw [← Set.prod_union]; exact Set.prod_mono subset_rfl F.YPQ
  PQ := Set.disjoint_prod.mpr (Or.inr F.PQ)

theorem mapsTo_lift (T : Type) [MulAction H T] [PseudoEMetricSpace T]
    (F : LTheory.CutFlag H (HSFormal.RoundSphere n) Z m) : MapsTo Prod.snd (F.lift T) F where
  Z _ h := h.2
  A _ h := h.2
  B _ h := h.2
  Y _ _ h := h.2
  a _ _ h := h.2
  b _ _ h := h.2
  P _ h := h.2
  Q _ h := h.2

end CutFlag

section ForgetPush

variable {H : Type} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  (π : ∀ i, G i →* H) {X Y : Type} [MulAction H X] [PseudoEMetricSpace X] [MulAction H Y]
  [PseudoEMetricSpace Y] {j : Y → X} (hjeq : ∀ (h : H) (y : Y), j (h • y) = h • j y)
  (hj : UniformContinuous j)

private def forgetPush : SupportHom π (HSFormal.scalarHom H) j where
  toHom := (HSFormal.forgetFiltrationHom π (Set.univ : Set Y)).toHom ≫
    (HSFormal.pushFiltrationHom (π := HSFormal.scalarHom H) hjeq hj (Set.mapsTo_univ j Set.univ)).toHom
  map_mem {S _} hS P hP :=
    ((HSFormal.forgetFiltrationHom π S).comp (HSFormal.pushFiltrationHom hjeq hj hS)).map_mem P hP

omit [∀ i, Fintype (G i)] in

theorem pushTailInvCat_comp {W : Type} [MulAction H W] [PseudoEMetricSpace W] [∀ i, Fintype (G i)]
    {j' : X → W} (hjeq' : ∀ (h : H) (x : X), j' (h • x) = h • j' x) (hj' : UniformContinuous j') :
    pushTailInvCat π hjeq hj ≫ pushTailInvCat π hjeq' hj' =
      pushTailInvCat π (j := j' ∘ j) (fun h y ↦ by simp only [Function.comp_apply, hjeq, hjeq'])
        (hj'.comp hj) :=
  LTheory.InvCat.hom_ext (CategoryTheory.Quotient.lift_unique' _ _ _ rfl)

omit [MulAction H Y] [PseudoEMetricSpace Y] in

theorem toPointInvCat_eq :
    toPointInvCat π X = (HSFormal.AsymptoticCategory.forgetInv :
      LTheory.asymptoticInvCat π X ⟶ LTheory.asymptoticInvCat (HSFormal.scalarHom H) X) ≫ AsymptoticCategory.forgetControl (HSFormal.scalarHom H) X :=
  rfl

theorem forgetPush_filt_quot {Z : Set Y} {Z' : Set X} (hZ : Set.MapsTo j Z Z') :
    ((forgetPush π hjeq hj).filt hZ).quot =
      (HSFormal.forgetFiltrationHom π Z).quot ≫ (HSFormal.pushFiltrationHom hjeq hj hZ).quot := by
  rw [← LTheory.FiltrationHom.comp_quot]
  rfl

end ForgetPush

end

end HSFormal.LTheory

namespace HSFormal.ControlData

open CategoryTheory Category LTheory AsymptoticCategory RoundSphere Metric

noncomputable section

variable {p : ℕ} (cd : HSFormal.ControlData p)

protected abbrev T : Type := sphere (0 : EuclideanSpace ℂ (Fin cd.m)) 1

private def hemi (k : ℕ) : Set (HSFormal.RoundSphere cd.n) :=
  {z | dist cd.y z = cd.r ∧ ∀ i, k < i → i < cd.n → RoundSphere.coord i z = 0}

theorem isClosed_hemi (k : ℕ) : IsClosed (cd.hemi k) := by
  simp only [hemi, Set.setOf_and, Set.setOf_forall]
  exact (isClosed_eq (continuous_const.dist continuous_id) continuous_const).inter
    (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_coord i) continuous_const)

theorem isClosedInv_dist_ge (s : ℝ) : LTheory.IsClosedInv cd.Cp {z : HSFormal.RoundSphere cd.n | s ≤ dist cd.y z} :=
  ⟨isClosed_le continuous_const (continuous_const.dist continuous_id), fun h ↦ smul_set_eq h _⟩

theorem isClosedInv_of_isClosed {S : Set (HSFormal.RoundSphere cd.n)} (hS : IsClosed S) :
    LTheory.IsClosedInv cd.Cp S :=
  ⟨hS, fun h ↦ smul_set_eq h _⟩

private def flag : LTheory.CutFlag cd.Cp (HSFormal.RoundSphere cd.n) cd.Z₀ (cd.n - 1) where
  A := {z | cd.r ≤ dist cd.y z}
  B := {z | dist cd.y z ≤ cd.r}
  Y := cd.hemi
  a k := cd.hemi (k + 1) ∩ {z | 0 ≤ RoundSphere.coord (k + 1) z}
  b k := cd.hemi (k + 1) ∩ {z | RoundSphere.coord (k + 1) z ≤ 0}
  P := cd.hemi 0 ∩ {z | 0 ≤ RoundSphere.coord cd.n z}
  Q := cd.hemi 0 ∩ {z | RoundSphere.coord cd.n z ≤ 0}
  hZ := cd.isClosedInv_dist_ge cd.R
  hA := cd.isClosedInv_dist_ge cd.r
  hB := cd.isClosedInv_of_isClosed
    (isClosed_le (continuous_const.dist continuous_id) continuous_const)
  ha k := cd.isClosedInv_of_isClosed
    ((cd.isClosed_hemi _).inter (isClosed_le continuous_const (continuous_coord _)))
  hb k := cd.isClosedInv_of_isClosed
    ((cd.isClosed_hemi _).inter (isClosed_le (continuous_coord _) continuous_const))
  hP := cd.isClosedInv_of_isClosed
    ((cd.isClosed_hemi _).inter (isClosed_le continuous_const (continuous_coord _)))
  hQ := cd.isClosedInv_of_isClosed
    ((cd.isClosed_hemi _).inter (isClosed_le (continuous_coord _) continuous_const))
  cover := Set.eq_univ_of_forall fun z ↦ le_total cd.r (dist cd.y z)
  ZA _ hz := cd.r_lt_R.le.trans hz
  ZB := Set.disjoint_left.mpr fun _ h₁ h₂ ↦ absurd (le_trans h₁ h₂) (not_le.mpr cd.r_lt_R)
  top _ hz := ⟨le_antisymm hz.2 hz.1, fun i hi hin ↦ absurd hin (by omega)⟩
  succ k z hz := (le_total 0 (RoundSphere.coord (k + 1) z)).imp (fun h ↦ ⟨hz, h⟩) fun h ↦ ⟨hz, h⟩
  inter k z hz := ⟨hz.1.1.1, fun i hi hin ↦ by
    by_cases hik : i = k + 1
    · subst hik
      exact le_antisymm hz.2.2 hz.1.2
    · exact hz.1.1.2 i (by omega) hin⟩
  PY := Set.inter_subset_left
  QY := Set.inter_subset_left
  YPQ z hz := (le_total 0 (RoundSphere.coord cd.n z)).imp (fun h ↦ ⟨hz, h⟩) fun h ↦ ⟨hz, h⟩
  PQ := Set.disjoint_left.mpr fun _ h₁ h₂ ↦ coord_last_ne_zero cd.n_pos cd.dist_y_infty cd.r_pos
    (cd.r_lt_R.trans cd.R_lt) h₁.1.1 h₁.1.2 (le_antisymm h₂.2 h₁.2)

theorem N_eq : cd.N = ((cd.n - 1 : ℕ) : ℤ) + 4 + 1 := by
  have := cd.n_pos
  simp only [ControlData.N]
  omega

variable (𝕃 : LTheory.LowerLTheory) {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  (π : ∀ i, G i →* cd.Cp) (F : LTheory.CutFlag cd.Cp (HSFormal.RoundSphere cd.n) cd.Z₀ (cd.n - 1))

private def deltaT : 𝕃.L (cd.BG π) cd.N →+ 𝕃.L (LTheory.asymptoticInvCat π cd.T) 4 :=
  (𝕃.map ((LTheory.supportKaroubiFiltration π (F.lift cd.T).P).incl ≫
    pushTailInvCat π (j := Prod.fst) (fun _ _ ↦ rfl) uniformContinuous_fst) 4).comp
    (((F.lift cd.T).delta π 𝕃 4).comp (𝕃.castDeg _ cd.N_eq).toAddMonoidHom)

protected def delta1 : 𝕃.L cd.B1S cd.N →+ 𝕃.L (LTheory.asymptoticInvCat (HSFormal.scalarHom cd.Cp) PUnit) 4 :=
  (𝕃.map ((LTheory.supportKaroubiFiltration (HSFormal.scalarHom cd.Cp) F.P).incl ≫
    AsymptoticCategory.forgetControl (HSFormal.scalarHom cd.Cp) (HSFormal.RoundSphere cd.n)) 4).comp
    ((F.delta (HSFormal.scalarHom cd.Cp) 𝕃 4).comp (𝕃.castDeg _ cd.N_eq).toAddMonoidHom)

private abbrev forgetPushSnd : SupportHom π (HSFormal.scalarHom cd.Cp) (Prod.snd : cd.X → HSFormal.RoundSphere cd.n) :=
  forgetPush π (j := Prod.snd) (fun _ _ ↦ rfl) uniformContinuous_snd

theorem res_push_eq :
    cd.res π ≫ cd.push =
      ((cd.forgetPushSnd π).filt (fun _ hx ↦ hx.2 : Set.MapsTo Prod.snd cd.Z cd.Z₀)).quot :=
  (forgetPush_filt_quot π _ _ _).symm

theorem pushFst_toPoint :
    pushTailInvCat π (Y := cd.X) (j := Prod.fst) (fun _ _ ↦ rfl) uniformContinuous_fst ≫
      toPointInvCat π cd.T =
    (cd.forgetPushSnd π).toHom ≫ AsymptoticCategory.forgetControl (HSFormal.scalarHom cd.Cp) (HSFormal.RoundSphere cd.n) := by
  have h₁ : pushTailInvCat π (Y := cd.X) (j := Prod.fst) (fun _ _ ↦ rfl) uniformContinuous_fst ≫
      AsymptoticCategory.forgetControl π cd.T = AsymptoticCategory.forgetControl π cd.X :=
    pushTailInvCat_comp π (j := Prod.fst) _ _ _ _
  have h₂ : pushTailInvCat (HSFormal.scalarHom cd.Cp) (Y := cd.X) (j := Prod.snd) (fun _ _ ↦ rfl)
      uniformContinuous_snd ≫
      AsymptoticCategory.forgetControl (HSFormal.scalarHom cd.Cp) (HSFormal.RoundSphere cd.n) = AsymptoticCategory.forgetControl (HSFormal.scalarHom cd.Cp) cd.X :=
    pushTailInvCat_comp (HSFormal.scalarHom cd.Cp) (j := Prod.snd) _ _ _ _
  erw [← forgetControl_comp_forgetInv, ← assoc, h₁, forgetControl_comp_forgetInv, toPointInvCat_eq,
    ← h₂]
  rfl

theorem toPoint_deltaT :
    (𝕃.map (toPointInvCat π cd.T) 4).comp (cd.deltaT 𝕃 π F) =
      (cd.delta1 𝕃 F).comp (𝕃.map (cd.res π ≫ cd.push) cd.N) := by
  have hF := F.mapsTo_lift cd.T
  have hsq : ((LTheory.supportKaroubiFiltration π (F.lift cd.T).P).incl ≫
      pushTailInvCat π (j := Prod.fst) (fun _ _ ↦ rfl) uniformContinuous_fst) ≫
        toPointInvCat π cd.T =
      (cd.forgetPushSnd π).sub hF.P ≫ (LTheory.supportKaroubiFiltration (HSFormal.scalarHom cd.Cp) F.P).incl ≫
        AsymptoticCategory.forgetControl (HSFormal.scalarHom cd.Cp) (HSFormal.RoundSphere cd.n) := by
    rw [← assoc, ← LTheory.FiltrationHom.incl_comp, assoc, assoc, pushFst_toPoint]
    rfl
  have hnat := LTheory.CutFlag.delta_natural π 𝕃 (F.lift cd.T) (cd.forgetPushSnd π) hF 4
  ext y
  simp only [deltaT, ControlData.delta1, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  erw [LTheory.LowerLTheory.map_comp_apply, hsq, ← LTheory.LowerLTheory.map_comp_apply, res_push_eq,
    ← LTheory.LowerLTheory.map_castDeg]
  exact congrArg _ (DFunLike.congr_fun hnat _)

end

end HSFormal.ControlData

namespace HSFormal

open CategoryTheory LTheory AsymptoticCategory

noncomputable section

protected abbrev FlagChoice : Type :=
  ∀ ⦃p : ℕ⦄ (cd : HSFormal.ControlData p), LTheory.CutFlag cd.Cp (HSFormal.RoundSphere cd.n) cd.Z₀ (cd.n - 1)

protected def fibreSignatureOf (𝕃 : LTheory.LowerLTheory) (F : HSFormal.FlagChoice) : HSFormal.FibreSignature := fun _ cd ↦
  (𝕃.σtail (HSFormal.scalarHom cd.Cp)).comp ((cd.delta1 𝕃 (F cd)).comp (𝕃.cls cd.B1S cd.N))

private def fibreSignature (𝕃 : LTheory.LowerLTheory) : HSFormal.FibreSignature :=
  HSFormal.fibreSignatureOf 𝕃 fun _ cd ↦ cd.flag

theorem transferDivisibility_of (𝕃 : LTheory.LowerLTheory) (F : HSFormal.FlagChoice) :
    HSFormal.TransferDivisibility (HSFormal.fibreSignatureOf 𝕃 F) := by
  intro p _ cd Γ x
  classical
  have h := DFunLike.congr_fun (cd.toPoint_deltaT 𝕃 Γ.π (F cd)) (𝕃.cls _ _ x)
  simp only [AddMonoidHom.comp_apply] at h
  change 𝕃.σtail _ (cd.delta1 𝕃 (F cd) (𝕃.cls _ _ (LTheory.Lconc.map (cd.res Γ.π ≫ cd.push) x))) ∈
    HSFormal.divTail p
  erw [𝕃.cls_map, ← h, ← forgetControl_comp_forgetInv, ← LTheory.LowerLTheory.map_comp_apply,
    LTheory.LowerLTheory.σtail_forget]
  exact theorem_6_3 𝕃 cd Γ _

theorem transferDivisibility (𝕃 : LTheory.LowerLTheory) : HSFormal.TransferDivisibility (fibreSignature 𝕃) :=
  transferDivisibility_of 𝕃 _

end

end HSFormal

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.SphereSelfMapSurjective → OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.ClassConstruction' OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.manifoldGerm

def H2 : Prop := ∃ F : OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.FlagChoice, ∀ 𝕃 : OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.LowerLTheory, OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.PinchSignature (OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.fibreSignatureOf 𝕃 F) OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.manifoldGerm

theorem main : H1 → H2 → OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := fun h1 h2 hInd hSph hMon ⟨𝕃⟩ ↦
  let ⟨F, hpinch⟩ := h2
  OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.padicExclusion_of_steps' hMon (OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.fibreSignatureOf 𝕃 F) OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.manifoldGerm (h1 hSph)
    (OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.cruxStar_of_steps hInd (OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.transferDivisibility_of 𝕃 F))
    (OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.scalarSignatureOne_of_steps OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.germHomotopyInvariance (hpinch 𝕃))

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
