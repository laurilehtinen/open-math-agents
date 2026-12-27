import OMAReductions.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H1_R1

-- Formalization of the Hilbert-Smith conjecture for p-adic actions on topological manifolds
-- Based on adbrw/HS_proof (commit b75523f0036bc857f31620ee18af970151036311, Apache-2.0 / MIT)


section -- HSFormal.LTheory.Model.Cascade
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression

noncomputable section

namespace Casc

variable {C : Type*} [Category C] [Preadditive C] {X : C} (σ : HSFormal.Splitting X)

@[simp]
lemma idem_idem : σ.idem ≫ σ.idem = σ.idem := by
  simp [HSFormal.Splitting.idem, reassoc_of% σ.ιE_πE]

@[simp] lemma idem_idem_assoc.{_lu0, _lu1} : ∀ {C : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} C] [CategoryTheory.Preadditive.{_lu1, _lu0} C] {X : C} (σ : HSFormal.Splitting.{_lu0, _lu1} X) {Z : C} (h : Quiver.Hom.{_lu1, _lu0} X Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Splitting.idem.{_lu0, _lu1} σ) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Splitting.idem.{_lu0, _lu1} σ) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Splitting.idem.{_lu0, _lu1} σ) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Casc.idem_idem.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma idemLE_refl : HSFormal.IdemLE σ.idem σ.idem := ⟨idem_idem σ, idem_idem σ⟩

omit [Preadditive C] in
lemma idemLE_trans {e e' e'' : X ⟶ X} (h : HSFormal.IdemLE e e') (h' : HSFormal.IdemLE e' e'') : HSFormal.IdemLE e e'' :=
  ⟨by rw [← h.1, assoc, h'.1], by rw [← h.2, ← assoc, h'.2]⟩

@[simp]
lemma ιE_idem : σ.ιE ≫ σ.idem = σ.ιE := by simp [HSFormal.Splitting.idem, reassoc_of% σ.ιE_πE]

@[simp] lemma ιE_idem_assoc.{_lu0, _lu1} : ∀ {C : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} C] [CategoryTheory.Preadditive.{_lu1, _lu0} C] {X : C} (σ : HSFormal.Splitting.{_lu0, _lu1} X) {Z : C} (h : Quiver.Hom.{_lu1, _lu0} X Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Splitting.ιE.{_lu0, _lu1} σ) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Splitting.idem.{_lu0, _lu1} σ) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Splitting.ιE.{_lu0, _lu1} σ) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Casc.ιE_idem.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma idem_πE : σ.idem ≫ σ.πE = σ.πE := by simp [HSFormal.Splitting.idem, σ.ιE_πE]

@[simp]
lemma idem_πU : σ.idem ≫ σ.πU = 0 := by simp [HSFormal.Splitting.idem, σ.ιE_πU]

@[simp]
lemma ιU_idem : σ.ιU ≫ σ.idem = 0 := by simp [HSFormal.Splitting.idem, reassoc_of% σ.ιU_πE]

lemma πU_ιU : σ.πU ≫ σ.ιU = 𝟙 X - σ.idem := by
  rw [← σ.total, HSFormal.Splitting.idem]; abel

lemma πU_ιU_assoc.{_lu0, _lu1} : ∀ {C : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} C] [CategoryTheory.Preadditive.{_lu1, _lu0} C] {X : C} (σ : HSFormal.Splitting.{_lu0, _lu1} X) {Z : C} (h : Quiver.Hom.{_lu1, _lu0} X Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Splitting.πU.{_lu0, _lu1} σ) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Splitting.ιU.{_lu0, _lu1} σ) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSub.hSub.{_lu1, _lu1, _lu1} (CategoryTheory.CategoryStruct.id.{_lu1, _lu0} X) (HSFormal.Splitting.idem.{_lu0, _lu1} σ)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Casc.πU_ιU.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma comp_πU_eq_zero_iff {W : C} (f : W ⟶ X) :
    f ≫ σ.πU = 0 ↔ f = (f ≫ σ.πE) ≫ σ.ιE := by
  constructor
  · intro h
    conv_lhs => rw [← comp_id f, ← σ.total]
    simp [reassoc_of% h]
  · intro h; rw [h]; simp [σ.ιE_πU]

lemma comp_πU_eq_zero_iff_idem {W : C} (f : W ⟶ X) : f ≫ σ.πU = 0 ↔ f ≫ σ.idem = f := by
  rw [comp_πU_eq_zero_iff, HSFormal.Splitting.idem, assoc, eq_comm]

lemma ιU_comp_eq_zero_iff {W : C} (g : X ⟶ W) :
    σ.ιU ≫ g = 0 ↔ g = σ.πE ≫ σ.ιE ≫ g := by
  constructor
  · intro h
    conv_lhs => rw [← id_comp g, ← σ.total]
    simp [h]
  · intro h; rw [h, reassoc_of% σ.ιU_πE, zero_comp]

lemma ιU_comp_eq_zero_iff_idem {W : C} (g : X ⟶ W) : σ.ιU ≫ g = 0 ↔ σ.idem ≫ g = g := by
  rw [ιU_comp_eq_zero_iff, HSFormal.Splitting.idem, assoc, eq_comm]

variable {σ} {τ : HSFormal.Splitting X}

lemma ιE_πU_of_le (h : HSFormal.IdemLE σ.idem τ.idem) : σ.ιE ≫ τ.πU = 0 := by
  rw [← ιE_idem σ, assoc, ← h.1, assoc, idem_πU, comp_zero, comp_zero]

lemma ιU_πE_of_le (h : HSFormal.IdemLE σ.idem τ.idem) : τ.ιU ≫ σ.πE = 0 := by
  rw [← idem_πE σ, ← h.2, assoc, reassoc_of% (ιU_idem τ), zero_comp]

lemma ιU_πE_of_le_assoc.{_lu0, _lu1} : ∀ {C : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} C] [CategoryTheory.Preadditive.{_lu1, _lu0} C] {X : C} {σ τ : HSFormal.Splitting.{_lu0, _lu1} X}, HSFormal.IdemLE.{_lu0, _lu1} (HSFormal.Splitting.idem.{_lu0, _lu1} σ) (HSFormal.Splitting.idem.{_lu0, _lu1} τ) → ∀ {Z : C} (h : Quiver.Hom.{_lu1, _lu0} (HSFormal.Splitting.E.{_lu0, _lu1} σ) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Splitting.ιU.{_lu0, _lu1} τ) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Splitting.πE.{_lu0, _lu1} σ) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} 0 h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.Casc.ιU_πE_of_le.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
end Casc

namespace KaroubiFiltration

variable {A : LTheory.InvCat} (F : LTheory.KaroubiFiltration A)

private def cofinal (X : A) : Filter (HSFormal.Splitting X) where
  sets := {S | ∃ σ₀ ∈ F.filt.splittings X, ∀ σ ∈ F.filt.splittings X, HSFormal.IdemLE σ₀.idem σ.idem → σ ∈ S}
  univ_sets := let ⟨σ₀, h⟩ := F.filt.nonempty X; ⟨σ₀, h, fun _ _ _ ↦ trivial⟩
  sets_of_superset := fun ⟨σ₀, h, H⟩ hST ↦ ⟨σ₀, h, fun σ hσ hle ↦ hST (H σ hσ hle)⟩
  inter_sets := fun ⟨σ₀, h₀, H₀⟩ ⟨σ₁, h₁, H₁⟩ ↦ by
    obtain ⟨ρ, hρ, h0, h1⟩ := F.filt.directed _ σ₀ h₀ σ₁ h₁
    exact ⟨ρ, hρ, fun σ hσ hle ↦
      ⟨H₀ σ hσ (Casc.idemLE_trans h0 hle), H₁ σ hσ (Casc.idemLE_trans h1 hle)⟩⟩

variable {F} {X W : A}

lemma mem_cofinal {S : Set (HSFormal.Splitting X)} : S ∈ F.cofinal X ↔
    ∃ σ₀ ∈ F.filt.splittings X, ∀ σ ∈ F.filt.splittings X, HSFormal.IdemLE σ₀.idem σ.idem → σ ∈ S :=
  Iff.rfl

protected instance (X : A) : (F.cofinal X).NeBot :=
  Filter.forall_mem_nonempty_iff_neBot.mp fun _ ⟨σ₀, h, H⟩ ↦ ⟨σ₀, H σ₀ h (Casc.idemLE_refl σ₀)⟩

variable (F) in
lemma eventually_mem (X : A) : ∀ᶠ σ in F.cofinal X, σ ∈ F.filt.splittings X :=
  let ⟨σ₀, h⟩ := F.filt.nonempty X; ⟨σ₀, h, fun _ hσ _ ↦ hσ⟩

lemma eventually_idemLE {σ₀ : HSFormal.Splitting X} (h : σ₀ ∈ F.filt.splittings X) :
    ∀ᶠ σ in F.cofinal X, HSFormal.IdemLE σ₀.idem σ.idem :=
  ⟨σ₀, h, fun _ _ hle ↦ hle⟩

lemma eventually_comp_πU {f : W ⟶ X} (hf : LTheory.FactorsThrough F.U f) :
    ∀ᶠ σ in F.cofinal X, f ≫ σ.πU = 0 := by
  obtain ⟨σ₀, hσ₀, g, rfl⟩ := (F.factorsThrough_iff_target f).mp hf
  exact ⟨σ₀, hσ₀, fun σ _ hle ↦ by simp [Casc.ιE_πU_of_le hle]⟩

lemma eventually_ιU_comp {g : X ⟶ W} (hg : LTheory.FactorsThrough F.U g) :
    ∀ᶠ σ in F.cofinal X, σ.ιU ≫ g = 0 := by
  obtain ⟨σ₀, hσ₀, g, rfl⟩ := (F.factorsThrough_iff_source g).mp hg
  exact ⟨σ₀, hσ₀, fun σ _ hle ↦ by simp [Casc.ιU_πE_of_le_assoc hle]⟩

lemma eventually_comp_idem {f : W ⟶ X} (hf : LTheory.FactorsThrough F.U f) :
    ∀ᶠ σ in F.cofinal X, f ≫ σ.idem = f :=
  (eventually_comp_πU hf).mono fun σ h ↦ (Casc.comp_πU_eq_zero_iff_idem σ f).mp h

lemma eventually_idem_comp {g : X ⟶ W} (hg : LTheory.FactorsThrough F.U g) :
    ∀ᶠ σ in F.cofinal X, σ.idem ≫ g = g :=
  (eventually_ιU_comp hg).mono fun σ h ↦ (Casc.ιU_comp_eq_zero_iff_idem σ g).mp h

lemma factorsThrough_of_comp_πU {σ : HSFormal.Splitting X} (hσ : σ ∈ F.filt.splittings X) {f : W ⟶ X}
    (h : f ≫ σ.πU = 0) : LTheory.FactorsThrough F.U f := by
  rw [(Casc.comp_πU_eq_zero_iff σ f).mp h]
  exact LTheory.FactorsThrough.of_mem (F.filt.mem X σ hσ) _ _

lemma factorsThrough_of_ιU_comp {σ : HSFormal.Splitting X} (hσ : σ ∈ F.filt.splittings X) {g : X ⟶ W}
    (h : σ.ιU ≫ g = 0) : LTheory.FactorsThrough F.U g := by
  rw [(Casc.ιU_comp_eq_zero_iff σ g).mp h]
  exact LTheory.FactorsThrough.of_mem (F.filt.mem X σ hσ) _ _

lemma factorsThrough_ιE_comp {σ : HSFormal.Splitting X} (hσ : σ ∈ F.filt.splittings X) (g : X ⟶ W) :
    LTheory.FactorsThrough F.U (σ.ιE ≫ g) := by
  rw [← id_comp (σ.ιE ≫ g)]
  exact LTheory.FactorsThrough.of_mem (F.filt.mem X σ hσ) _ _

lemma factorsThrough_comp_πE {σ : HSFormal.Splitting X} (hσ : σ ∈ F.filt.splittings X) (f : W ⟶ X) :
    LTheory.FactorsThrough F.U (f ≫ σ.πE) := by
  rw [← comp_id (f ≫ σ.πE)]
  exact LTheory.FactorsThrough.of_mem (F.filt.mem X σ hσ) _ _

theorem factorsThrough_iff_eventually (f : W ⟶ X) :
    LTheory.FactorsThrough F.U f ↔ ∀ᶠ σ in F.cofinal X, f ≫ σ.πU = 0 := by
  refine ⟨eventually_comp_πU, fun h ↦ ?_⟩
  obtain ⟨σ, h, hσ⟩ := (h.and (F.eventually_mem X)).exists
  exact factorsThrough_of_comp_πU hσ h

theorem factorsThrough_iff_eventually' (g : X ⟶ W) :
    LTheory.FactorsThrough F.U g ↔ ∀ᶠ σ in F.cofinal X, σ.ιU ≫ g = 0 := by
  refine ⟨eventually_ιU_comp, fun h ↦ ?_⟩
  obtain ⟨σ, h, hσ⟩ := (h.and (F.eventually_mem X)).exists
  exact factorsThrough_of_ιU_comp hσ h

theorem exists_splitting_kill {ι κ : Type*} [Finite ι] [Finite κ] {V : ι → A} {V' : κ → A}
    (f : ∀ i, V i ⟶ X) (g : ∀ k, X ⟶ V' k) (hf : ∀ i, LTheory.FactorsThrough F.U (f i))
    (hg : ∀ k, LTheory.FactorsThrough F.U (g k)) :
    ∃ σ ∈ F.filt.splittings X, (∀ i, f i ≫ σ.πU = 0) ∧ (∀ k, σ.ιU ≫ g k = 0) := by
  obtain ⟨σ, hσ, h₁, h₂⟩ := ((F.eventually_mem X).and ((Filter.eventually_all.mpr fun i ↦
    eventually_comp_πU (hf i)).and (Filter.eventually_all.mpr fun k ↦
      eventually_ιU_comp (hg k)))).exists
  exact ⟨σ, hσ, h₁, h₂⟩

lemma star_comp_πU {σ : HSFormal.Splitting X} (hσ : σ ∈ F.filt.splittings X) (f : W ⟶ X) :
    A.inv.star (f ≫ σ.πU) = σ.ιU ≫ A.inv.star f := by
  rw [A.inv.star_comp, star_πU hσ]

lemma star_ιU_comp {σ : HSFormal.Splitting X} (hσ : σ ∈ F.filt.splittings X) (g : X ⟶ W) :
    A.inv.star (σ.ιU ≫ g) = A.inv.star g ≫ σ.πU := by
  rw [A.inv.star_comp, F.star_ιU X σ hσ]

lemma star_ιE_comp {σ : HSFormal.Splitting X} (hσ : σ ∈ F.filt.splittings X) (g : X ⟶ W) :
    A.inv.star (σ.ιE ≫ g) = A.inv.star g ≫ σ.πE := by
  rw [A.inv.star_comp, F.star_ιE X σ hσ]

lemma proj_map_πU_ιU {σ : HSFormal.Splitting X} (hσ : σ ∈ F.filt.splittings X) :
    F.proj.F.map σ.πU ≫ F.proj.F.map σ.ιU = 𝟙 _ := by
  rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id, F.proj_map_eq_iff, Casc.πU_ιU,
    sub_sub_cancel_left, HSFormal.Splitting.idem]
  exact (LTheory.FactorsThrough.of_mem (F.filt.mem X σ hσ) _ _).neg

lemma proj_map_πU_ιU_assoc : ∀ {A : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} {X : A.carrier} {σ : HSFormal.Splitting X}, σ ∈ F.filt.splittings X → ∀ {Z : F.quot.carrier} (h : F.proj.F.obj X ⟶ Z), CategoryTheory.CategoryStruct.comp (F.proj.F.map σ.πU) (CategoryTheory.CategoryStruct.comp (F.proj.F.map σ.ιU) h) = h := by
  intro _p0 _p1 _p2 _p3 _p4 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.KaroubiFiltration.proj_map_πU_ιU _p0 _p1 _p2 _p3 _p4) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma proj_map_ιU_πU (σ : HSFormal.Splitting X) : F.proj.F.map σ.ιU ≫ F.proj.F.map σ.πU = 𝟙 _ := by
  rw [← Functor.map_comp, σ.ιU_πU, CategoryTheory.Functor.map_id]

end KaroubiFiltration

namespace KaroubiFiltration

variable {A : LTheory.InvCat} (F : LTheory.KaroubiFiltration A)

open Classical in

private def chooseSplitting {Y : A} (Q : HSFormal.Splitting Y → Prop) : HSFormal.Splitting Y :=
  if h : ∃ σ ∈ F.filt.splittings Y, Q σ then h.choose else (F.filt.nonempty Y).some

lemma chooseSplitting_mem {Y : A} (Q : HSFormal.Splitting Y → Prop) :
    F.chooseSplitting Q ∈ F.filt.splittings Y := by
  unfold chooseSplitting
  split_ifs with h
  · exact h.choose_spec.1
  · exact (F.filt.nonempty Y).some_mem

lemma chooseSplitting_spec {Y : A} {Q : HSFormal.Splitting Y → Prop} (hQ : ∀ᶠ σ in F.cofinal Y, Q σ) :
    Q (F.chooseSplitting Q) := by
  have h : ∃ σ ∈ F.filt.splittings Y, Q σ := by
    obtain ⟨σ, h₁, h₂⟩ := ((F.eventually_mem Y).and hQ).exists
    exact ⟨σ, h₁, h₂⟩
  unfold chooseSplitting
  rw [dif_pos h]
  exact h.choose_spec.2

variable {X : ℤ → A} (d : ∀ i j, X i ⟶ X j) (top : ℤ) (P : ∀ r, HSFormal.Splitting (X r) → Prop)

private def cascade (r : ℤ) : HSFormal.Splitting (X r) :=
  if top ≤ r then F.chooseSplitting (P r)
  else F.chooseSplitting fun τ ↦ P r τ ∧ (cascade (r + 1)).ιE ≫ d (r + 1) r ≫ τ.πU = 0
termination_by (top - r).toNat
decreasing_by omega

protected structure Cascade where
  σ : ∀ r, HSFormal.Splitting (X r)
  mem : ∀ r, σ r ∈ F.filt.splittings (X r)
  ιE_d_πU : ∀ i j, (σ i).ιE ≫ d i j ≫ (σ j).πU = 0

theorem exists_cascade (hshape : ∀ i j, ¬ (ComplexShape.down ℤ).Rel i j → d i j = 0)
    (htop : ∀ i j, top < i → d i j = 0) (hP : ∀ r, ∀ᶠ σ in F.cofinal (X r), P r σ) :
    ∃ c : F.Cascade d, ∀ r, P r (c.σ r) := by
  have mem : ∀ r, F.cascade d top P r ∈ F.filt.splittings (X r) := fun r ↦ by
    rw [cascade]; split_ifs <;> exact F.chooseSplitting_mem _
  have key : ∀ r, P r (F.cascade d top P r) ∧
      (F.cascade d top P (r + 1)).ιE ≫ d (r + 1) r ≫ (F.cascade d top P r).πU = 0 := fun r ↦ by
    by_cases h : top ≤ r
    · refine ⟨?_, by rw [htop _ _ (by omega)]; simp⟩
      rw [cascade, if_pos h]
      exact F.chooseSplitting_spec (hP r)
    · rw [cascade, if_neg h]
      exact F.chooseSplitting_spec ((hP r).and ((eventually_comp_πU
        (factorsThrough_ιE_comp (mem (r + 1)) (d (r + 1) r))).mono fun τ h ↦ by rwa [assoc] at h))
  refine ⟨⟨F.cascade d top P, mem, fun i j ↦ ?_⟩, fun r ↦ (key r).1⟩
  by_cases hij : i = j + 1
  · subst hij; exact (key j).2
  · rw [hshape i j (by simp; omega)]; simp

namespace Cascade

variable {F} {d} (c : F.Cascade d)

lemma ιE_d_πE_ιE (i j : ℤ) :
    (c.σ i).ιE ≫ d i j ≫ (c.σ j).πE ≫ (c.σ j).ιE = (c.σ i).ιE ≫ d i j := by
  have := (Casc.comp_πU_eq_zero_iff_idem (c.σ j) ((c.σ i).ιE ≫ d i j)).mp
    (by rw [assoc]; exact c.ιE_d_πU i j)
  simpa [HSFormal.Splitting.idem] using this

lemma ιE_d_πE_ιE_assoc : ∀ {A : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} {X : ℤ → A.carrier} {d : (i j : ℤ) → X i ⟶ X j} (c : F.Cascade d) (i j : ℤ) {Z : A.carrier} (h : X j ⟶ Z), CategoryTheory.CategoryStruct.comp (c.σ i).ιE (CategoryTheory.CategoryStruct.comp (d i j) (CategoryTheory.CategoryStruct.comp (c.σ j).πE (CategoryTheory.CategoryStruct.comp (c.σ j).ιE h))) = CategoryTheory.CategoryStruct.comp (c.σ i).ιE (CategoryTheory.CategoryStruct.comp (d i j) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.KaroubiFiltration.Cascade.ιE_d_πE_ιE _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma πU_ιU_d_πU (i j : ℤ) :
    (c.σ i).πU ≫ (c.σ i).ιU ≫ d i j ≫ (c.σ j).πU = d i j ≫ (c.σ j).πU := by
  rw [Casc.πU_ιU_assoc, sub_comp, id_comp, HSFormal.Splitting.idem, assoc, c.ιE_d_πU, comp_zero,
    sub_zero]

lemma ιU_star_d_πU_ιU (i j : ℤ) :
    (c.σ j).ιU ≫ A.inv.star (d i j) ≫ (c.σ i).πU ≫ (c.σ i).ιU =
      (c.σ j).ιU ≫ A.inv.star (d i j) := by
  have := congrArg A.inv.star (c.πU_ιU_d_πU i j)
  simpa only [A.inv.star_comp, star_πU (c.mem _), F.star_ιU _ _ (c.mem _), assoc] using this

lemma ιU_star_d_πU_ιU_assoc : ∀ {A : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} {X : ℤ → A.carrier} {d : (i j : ℤ) → X i ⟶ X j} (c : F.Cascade d) (i j : ℤ) {Z : A.carrier} (h : X i ⟶ Z), CategoryTheory.CategoryStruct.comp (c.σ j).ιU (CategoryTheory.CategoryStruct.comp (A.inv.star (d i j)) (CategoryTheory.CategoryStruct.comp (c.σ i).πU (CategoryTheory.CategoryStruct.comp (c.σ i).ιU h))) = CategoryTheory.CategoryStruct.comp (c.σ j).ιU (CategoryTheory.CategoryStruct.comp (A.inv.star (d i j)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.KaroubiFiltration.Cascade.ιU_star_d_πU_ιU _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
private abbrev uComplex (hshape : ∀ i j, ¬ (ComplexShape.down ℤ).Rel i j → d i j = 0)
    (hdd : ∀ i j k, d i j ≫ d j k ≫ (c.σ k).πU = 0) : ChainComplex A ℤ where
  X r := (c.σ r).U
  d i j := (c.σ i).ιU ≫ d i j ≫ (c.σ j).πU
  shape i j h := by rw [hshape i j h]; simp
  d_comp_d' i j k _ _ := by
    simp only [assoc]
    rw [c.πU_ιU_d_πU j k, hdd, comp_zero]

@[simp] lemma uComplex_X : ∀ {A : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} {X : ℤ → A.carrier} {d : (i j : ℤ) → X i ⟶ X j} (c : F.Cascade d) (hshape : ∀ (i j : ℤ), ¬(ComplexShape.down ℤ).Rel i j → d i j = 0) (hdd : ∀ (i j k : ℤ), CategoryTheory.CategoryStruct.comp (d i j) (CategoryTheory.CategoryStruct.comp (d j k) (c.σ k).πU) = 0) (r : ℤ), (c.uComplex hshape hdd).X r = (c.σ r).U := by intros; rfl
@[simp] lemma uComplex_d : ∀ {A : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} {X : ℤ → A.carrier} {d : (i j : ℤ) → X i ⟶ X j} (c : F.Cascade d) (hshape : ∀ (i j : ℤ), ¬(ComplexShape.down ℤ).Rel i j → d i j = 0) (hdd : ∀ (i j k : ℤ), CategoryTheory.CategoryStruct.comp (d i j) (CategoryTheory.CategoryStruct.comp (d j k) (c.σ k).πU) = 0) (i j : ℤ), (c.uComplex hshape hdd).d i j = CategoryTheory.CategoryStruct.comp (c.σ i).ιU (CategoryTheory.CategoryStruct.comp (d i j) (c.σ j).πU) := by intros; rfl
end Cascade

end KaroubiFiltration

namespace KaroubiFiltration

namespace Cascade

variable {A : LTheory.InvCat} {F : LTheory.KaroubiFiltration A} {D : ChainComplex A ℤ} (c : F.Cascade D.d)

private abbrev ePart : ChainComplex A ℤ where
  X r := (c.σ r).E
  d i j := (c.σ i).ιE ≫ D.d i j ≫ (c.σ j).πE
  shape i j h := by rw [D.shape i j h]; simp
  d_comp_d' i j k _ _ := by simp only [assoc]; rw [c.ιE_d_πE_ιE_assoc]; simp

@[simp] lemma ePart_X : ∀ {A : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} {D : ChainComplex A.carrier ℤ} (c : F.Cascade D.d) (r : ℤ), c.ePart.X r = (c.σ r).E := by intros; rfl
@[simp] lemma ePart_d : ∀ {A : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} {D : ChainComplex A.carrier ℤ} (c : F.Cascade D.d) (i j : ℤ), c.ePart.d i j = CategoryTheory.CategoryStruct.comp (c.σ i).ιE (CategoryTheory.CategoryStruct.comp (D.d i j) (c.σ j).πE) := by intros; rfl
lemma ePart_mem (r : ℤ) : F.U (c.ePart.X r) := F.filt.mem _ _ (c.mem r)

protected def ι : c.ePart ⟶ D where
  f r := (c.σ r).ιE
  comm' i j _ := by simp only [ePart_d, assoc]; rw [c.ιE_d_πE_ιE]

@[simp] lemma ι_f : ∀ {A : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} {D : ChainComplex A.carrier ℤ} (c : F.Cascade D.d) (r : ℤ), c.ι.f r = (c.σ r).ιE := by intros; rfl
private abbrev uPart : ChainComplex A ℤ := c.uComplex D.shape fun i j k ↦ by simp

protected def π : D ⟶ c.uPart where
  f r := (c.σ r).πU
  comm' i j _ := by simp only [uComplex_d]; rw [c.πU_ιU_d_πU]

@[simp] lemma π_f : ∀ {A : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} {D : ChainComplex A.carrier ℤ} (c : F.Cascade D.d) (r : ℤ), c.π.f r = (c.σ r).πU := by intros; rfl
@[simp]
lemma ι_π : c.ι ≫ c.π = 0 := by ext r; simp [(c.σ r).ιE_πU]

private def factor {W : ChainComplex A ℤ} (e : W ⟶ D) (he : ∀ r, e.f r ≫ (c.σ r).πU = 0) :
    W ⟶ c.ePart where
  f r := e.f r ≫ (c.σ r).πE
  comm' i j _ := by
    have h : e.f i ≫ (c.σ i).πE ≫ (c.σ i).ιE = e.f i := by
      rw [← assoc]; exact ((Casc.comp_πU_eq_zero_iff _ _).mp (he i)).symm
    simp only [ePart_d, assoc]
    rw [reassoc_of% h, e.comm_assoc]

@[simp] lemma factor_f : ∀ {A : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} {D : ChainComplex A.carrier ℤ} (c : F.Cascade D.d) {W : ChainComplex A.carrier ℤ} (e : W ⟶ D) (he : ∀ (r : ℤ), CategoryTheory.CategoryStruct.comp (e.f r) (c.σ r).πU = 0) (r : ℤ), (c.factor e he).f r = CategoryTheory.CategoryStruct.comp (e.f r) (c.σ r).πE := by intros; rfl
@[simp]
lemma factor_ι {W : ChainComplex A ℤ} (e : W ⟶ D) (he : ∀ r, e.f r ≫ (c.σ r).πU = 0) :
    c.factor e he ≫ c.ι = e := by
  ext r
  simpa using ((Casc.comp_πU_eq_zero_iff _ _).mp (he r)).symm

@[simp] lemma factor_ι_assoc : ∀ {A : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} {D : ChainComplex A.carrier ℤ} (c : F.Cascade D.d) {W : ChainComplex A.carrier ℤ} (e : W ⟶ D) (he : ∀ (r : ℤ), CategoryTheory.CategoryStruct.comp (e.f r) (c.σ r).πU = 0) {Z : ChainComplex A.carrier ℤ} (h : D ⟶ Z), CategoryTheory.CategoryStruct.comp (c.factor e he) (CategoryTheory.CategoryStruct.comp c.ι h) = CategoryTheory.CategoryStruct.comp e h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.KaroubiFiltration.Cascade.factor_ι _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
private def toNearPart : Compression.NearPart (fun r ↦ (c.σ r).U) D :=
  fun r ↦ ⟨(c.σ r).ιU, (c.σ r).πU, (c.σ r).ιU_πU⟩

lemma far_toNearPart (r : ℤ) : Compression.far (c.toNearPart r) = (c.σ r).idem := by
  simp [Compression.far, toNearPart, Casc.πU_ιU]

theorem farClosed : Compression.FarClosed c.toNearPart := fun i j ↦ by
  rw [far_toNearPart, HSFormal.Splitting.idem]
  simp [toNearPart, c.ιE_d_πU]

theorem compressed_eq : Compression.compressed c.toNearPart (.inl c.farClosed) = c.uPart := rfl

end Cascade

variable {A : LTheory.InvCat} (F : LTheory.KaroubiFiltration A)

theorem exists_cascade_absorb {D W : ChainComplex A ℤ} (top : ℤ)
    (htop : ∀ i j, top < i → D.d i j = 0) (e : W ⟶ D) (he : ∀ r, LTheory.FactorsThrough F.U (e.f r)) :
    ∃ c : F.Cascade D.d, ∀ r, e.f r ≫ (c.σ r).πU = 0 :=
  F.exists_cascade D.d top _ D.shape htop fun r ↦ eventually_comp_πU (he r)

end KaroubiFiltration

namespace Casc

lemma map_units_smul {V W : Type*} [Category V] [Preadditive V] [Category W] [Preadditive W]
    (Φ : V ⥤ W) [Φ.Additive] {X Y : V} (u : ℤˣ) (f : X ⟶ Y) : Φ.map (u • f) = u • Φ.map f := by
  rw [Units.smul_def, Units.smul_def, Functor.map_zsmul]

lemma comp_eqToHom_fam {V : Type*} [Category V] {X Y : ℤ → V} (g : ∀ k, X k ⟶ Y k) {a b : ℤ}
    (h : a = b) : g a ≫ eqToHom (congrArg Y h) = eqToHom (congrArg X h) ≫ g b := by
  subst h; simp

end Casc

namespace KaroubiFiltration

variable {A : LTheory.InvCat} (F : LTheory.KaroubiFiltration A) (N : ℤ)

protected structure SymLift where
  X : ℤ → A
  d : ∀ i j, X i ⟶ X j
  shape : ∀ i j, ¬ (ComplexShape.down ℤ).Rel i j → d i j = 0
  d_comp_d : ∀ i j k, LTheory.FactorsThrough F.U (d i j ≫ d j k)
  top : ℤ
  d_eq_zero : ∀ i j, top < i → d i j = 0
  φ : ∀ r, X (N - r) ⟶ X r
  comm : ∀ r r', LTheory.FactorsThrough F.U
    (φ r ≫ d r r' - (r.negOnePow • A.inv.star (d (N - r') (N - r))) ≫ φ r')

namespace SymLift

variable {F N} (L : F.SymLift N)

protected def dualD (r r' : ℤ) : L.X (N - r) ⟶ L.X (N - r') :=
  r.negOnePow • A.inv.star (L.d (N - r') (N - r))

protected structure Cascade extends F.Cascade L.d where
  dd : ∀ i j k, L.d i j ≫ L.d j k ≫ (σ k).πU = 0
  comm : ∀ r r', (L.φ r ≫ L.d r r' - L.dualD r r' ≫ L.φ r') ≫ (σ r').πU = 0

theorem nonempty_cascade : Nonempty L.Cascade := by
  obtain ⟨c, hc⟩ := F.exists_cascade L.d L.top
    (fun r τ ↦ L.d (r + 1 + 1) (r + 1) ≫ L.d (r + 1) r ≫ τ.πU = 0 ∧
      (L.φ (r + 1) ≫ L.d (r + 1) r - L.dualD (r + 1) r ≫ L.φ r) ≫ τ.πU = 0)
    L.shape L.d_eq_zero fun r ↦
      ((eventually_comp_πU (L.d_comp_d _ _ _)).mono fun τ h ↦ by rwa [assoc] at h).and
        (eventually_comp_πU (L.comm _ _))
  refine ⟨⟨c, fun i j k ↦ ?_, fun r r' ↦ ?_⟩⟩
  · by_cases hjk : j = k + 1
    · by_cases hij : i = j + 1
      · subst hjk hij; exact (hc k).1
      · rw [L.shape i j (by simp; omega)]; simp
    · rw [L.shape j k (by simp; omega)]; simp
  · by_cases h : r = r' + 1
    · subst h; exact (hc r').2
    · rw [L.shape r r' (by simp; omega), SymLift.dualD, L.shape (N - r') (N - r) (by simp; omega)]; simp

private def cascade : L.Cascade := Classical.choice L.nonempty_cascade

protected abbrev quotComplex : ChainComplex F.quot ℤ where
  X r := F.proj.F.obj (L.X r)
  d i j := F.proj.F.map (L.d i j)
  shape i j h := by rw [L.shape i j h, Functor.map_zero]
  d_comp_d' i j k _ _ := by
    rw [← Functor.map_comp, ← Functor.map_zero F.proj.F (L.X i) (L.X k), F.proj_map_eq_iff,
      sub_zero]
    exact L.d_comp_d i j k

@[simp] lemma quotComplex_X : ∀ {A : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} {N : ℤ} (L : F.SymLift N) (r : ℤ), L.quotComplex.X r = F.proj.F.obj (L.X r) := by intros; rfl
@[simp] lemma quotComplex_d : ∀ {A : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} {N : ℤ} (L : F.SymLift N) (i j : ℤ), L.quotComplex.d i j = F.proj.F.map (L.d i j) := by intros; rfl
private def quotSym : Compression.dualComplex F.quot.inv N L.quotComplex ⟶ L.quotComplex where
  f r := F.proj.F.map (L.φ r)
  comm' r r' _ := by
    simp only [quotComplex_d, dualComplex_d, quotComplex_X, ← F.proj.map_star,
      ← Casc.map_units_smul, ← Functor.map_comp]
    exact (F.proj_map_eq_iff _ _).mpr (L.comm r r')

@[simp] lemma quotSym_f : ∀ {A : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} {N : ℤ} (L : F.SymLift N) (r : ℤ), L.quotSym.f r = F.proj.F.map (L.φ r) := by intros; rfl
namespace Cascade

variable {L} (c : L.Cascade)

protected abbrev complex : ChainComplex A ℤ := c.toCascade.uComplex L.shape c.dd

lemma complex_d_eq_zero {i j : ℤ} (h : L.d i j = 0) : c.complex.d i j = 0 := by
  simp [h]

protected def sym : Compression.dualComplex A.inv N c.complex ⟶ c.complex where
  f r := (c.σ (N - r)).ιU ≫ L.φ r ≫ (c.σ r).πU
  comm' r r' _ := by
    have h := c.comm r r'
    rw [sub_comp, sub_eq_zero, assoc, assoc, SymLift.dualD, Linear.units_smul_comp] at h
    simp only [dualComplex_d, KaroubiFiltration.Cascade.uComplex_d, A.inv.star_comp, star_πU (c.mem _),
      F.star_ιU _ _ (c.mem _), assoc, Linear.units_smul_comp]
    rw [c.toCascade.πU_ιU_d_πU r r', c.toCascade.ιU_star_d_πU_ιU_assoc, h,
      Linear.comp_units_smul]

@[simp] lemma sym_f : ∀ {A : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} {N : ℤ} {L : F.SymLift N} (c : L.Cascade) (r : ℤ), c.sym.f r = CategoryTheory.CategoryStruct.comp (c.σ (N - r)).ιU (CategoryTheory.CategoryStruct.comp (L.φ r) (c.σ r).πU) := by intros; rfl
theorem isStrictSymm_sym (hφ : ∀ r, L.φ r = Compression.transposeFamily A.inv N L.X L.φ r) :
    LTheory.IsStrictSymm A.inv N c.sym := by
  ext r
  rw [transposeHom_f, sym_f, sym_f]
  simp only [A.inv.star_comp, star_πU (c.mem _), F.star_ιU _ _ (c.mem _), assoc]
  rw [Casc.comp_eqToHom_fam (Y := c.complex.X) (fun k ↦ (c.σ k).πU) (sub_sub_cancel N r),
    hφ r, Compression.transposeFamily]
  simp [Linear.comp_units_smul, Linear.units_smul_comp]

protected def quotIso : (F.proj : LTheory.InvFunctor A.inv F.quot.inv).mapC c.complex ≅ L.quotComplex :=
  Hom.isoOfComponents
    (fun r ↦ { hom := F.proj.F.map (c.σ r).ιU
               inv := F.proj.F.map (c.σ r).πU
               hom_inv_id := proj_map_ιU_πU _
               inv_hom_id := proj_map_πU_ιU (c.mem r) })
    (fun i j _ ↦ by
      change F.proj.F.map (c.σ i).ιU ≫ F.proj.F.map (L.d i j) =
        F.proj.F.map ((c.σ i).ιU ≫ L.d i j ≫ (c.σ j).πU) ≫ F.proj.F.map (c.σ j).ιU
      simp only [← Functor.map_comp, assoc]
      have : L.d i j - L.d i j ≫ (c.σ j).πU ≫ (c.σ j).ιU = L.d i j ≫ (c.σ j).idem := by
        rw [Casc.πU_ιU, comp_sub, comp_id, sub_sub_cancel]
      rw [F.proj_map_eq_iff, ← comp_sub, this, HSFormal.Splitting.idem, ← assoc, ← assoc]
      exact (F.factorsThrough_comp_πE (c.mem j) _).comp_right _)

@[simp] lemma quotIso_hom_f (r : ℤ) : c.quotIso.hom.f r = F.proj.F.map (c.σ r).ιU := rfl
@[simp] lemma quotIso_inv_f (r : ℤ) : c.quotIso.inv.f r = F.proj.F.map (c.σ r).πU := rfl

theorem quot_sym : Compression.dualHom F.quot.inv N c.quotIso.hom ≫
    (F.proj : LTheory.InvFunctor A.inv F.quot.inv).mapDual c.sym ≫ c.quotIso.hom = L.quotSym := by
  ext r
  change F.quot.inv.star (F.proj.F.map (c.σ (N - r)).ιU) ≫
      F.proj.F.map ((c.σ (N - r)).ιU ≫ L.φ r ≫ (c.σ r).πU) ≫ F.proj.F.map (c.σ r).ιU =
    F.proj.F.map (L.φ r)
  simp only [← F.proj.map_star, F.star_ιU _ _ (c.mem _), Functor.map_comp, assoc]
  rw [proj_map_πU_ιU_assoc (c.mem _), proj_map_πU_ιU (c.mem _), comp_id]

end Cascade

end SymLift

end KaroubiFiltration

lemma Casc.mapDual_symmetrize {V W : Type*} [Category V] [Preadditive V] [Linear ℚ V]
    [Category W] [Preadditive W] [Linear ℚ W] {J : Compression.StrictInvolution V} {J' : Compression.StrictInvolution W}
    (Φ : LTheory.InvFunctor J J') [Φ.F.Linear ℚ] (N : ℤ) {C : ChainComplex V ℤ}
    (φ : Compression.dualComplex J N C ⟶ C) :
    Φ.mapDual (LTheory.symmetrize J N φ) = LTheory.symmetrize J' N (Φ.mapDual φ) := by
  ext r
  simp [LTheory.symmetrize, Φ.transposeHom_mapDual]
  rfl

namespace KaroubiFiltration

variable {A : LTheory.InvCat} (F : LTheory.KaroubiFiltration A) {N : ℤ}

lemma proj_linear : F.proj.F.Linear ℚ :=
  inferInstanceAs ((Quotient.functor (LTheory.factorRel F.U)).Linear ℚ)

protected def liftQuotHom {X Y : A} (f : F.proj.F.obj X ⟶ F.proj.F.obj Y) : X ⟶ Y :=
  open Classical in if f = 0 then 0 else Quot.out f

@[simp]
lemma map_liftQuotHom {X Y : A} (f : F.proj.F.obj X ⟶ F.proj.F.obj Y) :
    F.proj.F.map (F.liftQuotHom f) = f := by
  unfold KaroubiFiltration.liftQuotHom
  split_ifs with h
  · rw [h, Functor.map_zero]
  · exact Quot.out_eq f

lemma liftQuotHom_zero {X Y : A} {f : F.proj.F.obj X ⟶ F.proj.F.obj Y} (h : f = 0) :
    F.liftQuotHom f = 0 := by
  unfold KaroubiFiltration.liftQuotHom; rw [if_pos h]

namespace SymLift

variable (N) in

private def ofQuot (C : ChainComplex F.quot ℤ) (φ : Compression.dualComplex F.quot.inv N C ⟶ C) (top : ℤ)
    (hC : ∀ i j, top < i → C.d i j = 0) : F.SymLift N where
  X r := (C.X r).as
  d i j := F.liftQuotHom (C.d i j)
  shape i j h := F.liftQuotHom_zero (C.shape i j h)
  d_comp_d i j k := by
    simpa using (F.proj_map_eq_iff (F.liftQuotHom (C.d i j) ≫ F.liftQuotHom (C.d j k)) 0).mp
      (by erw [Functor.map_comp, map_liftQuotHom, map_liftQuotHom, C.d_comp_d, Functor.map_zero] <;> rfl)
  top := top
  d_eq_zero i j h := F.liftQuotHom_zero (hC i j h)
  φ r := F.liftQuotHom (φ.f r)
  comm r r' := by
    erw [← F.proj_map_eq_iff, Functor.map_comp, Functor.map_comp, Casc.map_units_smul,
      F.proj.map_star, map_liftQuotHom, map_liftQuotHom, map_liftQuotHom, map_liftQuotHom]
    exact φ.comm r r'

@[simp] lemma ofQuot_X : ∀ {A : HSFormal.LTheory.InvCat} (F : HSFormal.LTheory.KaroubiFiltration A) (N : ℤ) (C : ChainComplex F.quot.carrier ℤ) (φ : HSFormal.Compression.dualComplex F.quot.inv N C ⟶ C) (top : ℤ) (hC : ∀ (i j : ℤ), top < i → C.d i j = 0) (r : ℤ), (HSFormal.LTheory.KaroubiFiltration.SymLift.ofQuot F N C φ top hC).X r = (C.X r).as := by intros; rfl
@[simp] lemma ofQuot_d : ∀ {A : HSFormal.LTheory.InvCat} (F : HSFormal.LTheory.KaroubiFiltration A) (N : ℤ) (C : ChainComplex F.quot.carrier ℤ) (φ : HSFormal.Compression.dualComplex F.quot.inv N C ⟶ C) (top : ℤ) (hC : ∀ (i j : ℤ), top < i → C.d i j = 0) (i j : ℤ), (HSFormal.LTheory.KaroubiFiltration.SymLift.ofQuot F N C φ top hC).d i j = F.liftQuotHom (C.d i j) := by intros; rfl
@[simp] lemma ofQuot_top : ∀ {A : HSFormal.LTheory.InvCat} (F : HSFormal.LTheory.KaroubiFiltration A) (N : ℤ) (C : ChainComplex F.quot.carrier ℤ) (φ : HSFormal.Compression.dualComplex F.quot.inv N C ⟶ C) (top : ℤ) (hC : ∀ (i j : ℤ), top < i → C.d i j = 0), (HSFormal.LTheory.KaroubiFiltration.SymLift.ofQuot F N C φ top hC).top = top := by intros; rfl
@[simp] lemma ofQuot_φ : ∀ {A : HSFormal.LTheory.InvCat} (F : HSFormal.LTheory.KaroubiFiltration A) (N : ℤ) (C : ChainComplex F.quot.carrier ℤ) (φ : HSFormal.Compression.dualComplex F.quot.inv N C ⟶ C) (top : ℤ) (hC : ∀ (i j : ℤ), top < i → C.d i j = 0) (r : ℤ), (HSFormal.LTheory.KaroubiFiltration.SymLift.ofQuot F N C φ top hC).φ r = F.liftQuotHom (φ.f r) := by intros; rfl
variable {F}

private def ofQuotIso (C : ChainComplex F.quot ℤ) (φ : Compression.dualComplex F.quot.inv N C ⟶ C) (top : ℤ)
    (hC : ∀ i j, top < i → C.d i j = 0) : (ofQuot F N C φ top hC).quotComplex ≅ C :=
  Hom.isoOfComponents (fun r ↦ Iso.refl _) (fun i j _ ↦ by
    simp only [Iso.refl_hom, quotComplex_d, ofQuot_d]
    erw [id_comp, map_liftQuotHom, comp_id])

lemma ofQuot_quotSym (C : ChainComplex F.quot ℤ) (φ : Compression.dualComplex F.quot.inv N C ⟶ C) (top : ℤ)
    (hC : ∀ i j, top < i → C.d i j = 0) :
    (ofQuot F N C φ top hC).quotSym =
      Compression.dualHom F.quot.inv N (ofQuotIso C φ top hC).inv ≫ φ ≫ (ofQuotIso C φ top hC).inv := by
  ext r
  simp only [ofQuotIso, comp_f, dualHom_f, quotSym_f, ofQuot_φ, map_liftQuotHom,
    Hom.isoOfComponents_inv_f, Iso.refl_inv]
  erw [F.quot.inv.star_id, id_comp, comp_id, map_liftQuotHom]

namespace Cascade

variable {L : F.SymLift N} (c : L.Cascade)

private def liftSym : Compression.dualComplex A.inv N c.complex ⟶ c.complex := LTheory.symmetrize A.inv N c.sym

lemma isStrictSymm_liftSym : LTheory.IsStrictSymm A.inv N c.liftSym := isStrictSymm_symmetrize _

theorem quot_liftSym (h : LTheory.IsStrictSymm F.quot.inv N L.quotSym) :
    Compression.dualHom F.quot.inv N c.quotIso.hom ≫
      (F.proj : LTheory.InvFunctor A.inv F.quot.inv).mapDual c.liftSym ≫ c.quotIso.hom = L.quotSym := by
  have := F.proj_linear
  have hT : Compression.dualHom F.quot.inv N c.quotIso.hom ≫
      LTheory.transposeHom F.quot.inv N ((F.proj : LTheory.InvFunctor A.inv F.quot.inv).mapDual c.sym) ≫
        c.quotIso.hom = L.quotSym := by
    rw [← transposeHom_comp, c.quot_sym, h]
  rw [liftSym, Casc.mapDual_symmetrize, LTheory.symmetrize]
  simp only [Linear.smul_comp, Linear.comp_smul, add_comp, comp_add, c.quot_sym, hT]
  rw [← two_smul ℚ L.quotSym, smul_smul]
  norm_num

end Cascade

end SymLift

theorem exists_strictLift (C : ChainComplex F.quot ℤ) (φ : Compression.dualComplex F.quot.inv N C ⟶ C)
    (hφ : LTheory.IsStrictSymm F.quot.inv N φ) (top : ℤ) (hC : ∀ i j, top < i → C.d i j = 0) :
    ∃ (C'' : ChainComplex A ℤ) (φ'' : Compression.dualComplex A.inv N C'' ⟶ C'')
      (e : (F.proj : LTheory.InvFunctor A.inv F.quot.inv).mapC C'' ≅ C),
      LTheory.IsStrictSymm A.inv N φ'' ∧
      Compression.dualHom F.quot.inv N e.hom ≫ (F.proj : LTheory.InvFunctor A.inv F.quot.inv).mapDual φ'' ≫ e.hom =
        φ ∧ (∀ i j, C.d i j = 0 → C''.d i j = 0) ∧ ∀ r, φ.f r = 0 → φ''.f r = 0 := by
  set L := KaroubiFiltration.SymLift.ofQuot F N C φ top hC
  set e₀ := KaroubiFiltration.SymLift.ofQuotIso C φ top hC
  have hq : L.quotSym = Compression.dualHom F.quot.inv N e₀.inv ≫ φ ≫ e₀.inv := KaroubiFiltration.SymLift.ofQuot_quotSym ..
  have hL : LTheory.IsStrictSymm F.quot.inv N L.quotSym := hq ▸ hφ.conj e₀.inv
  have hφ₀ : ∀ r, φ.f r = 0 → φ.f (N - r) = 0 := fun r h ↦ by
    have h' : φ.f (N - (N - r)) = 0 := by rw [show N - (N - r) = r by omega]; exact h
    rw [← show LTheory.transposeHom _ N φ = φ from hφ, transposeHom_f, h', Compression.StrictInvolution.star_zero,
      zero_comp, smul_zero]
  refine ⟨L.cascade.complex, L.cascade.liftSym, L.cascade.quotIso ≪≫ e₀,
    L.cascade.isStrictSymm_liftSym, ?_, fun i j h ↦ L.cascade.complex_d_eq_zero
      (F.liftQuotHom_zero h), fun r h ↦ ?_⟩
  swap
  · simp only [KaroubiFiltration.SymLift.Cascade.liftSym, LTheory.symmetrize, HomologicalComplex.smul_f_apply,
      HomologicalComplex.add_f_apply, transposeHom_f, KaroubiFiltration.SymLift.Cascade.sym_f]
    rw [show L.φ r = 0 from F.liftQuotHom_zero h,
      show L.φ (N - r) = 0 from F.liftQuotHom_zero (hφ₀ r h)]
    simp
  have key := Compression.dualHom F.quot.inv N e₀.hom ≫= (L.cascade.quot_liftSym hL =≫ e₀.hom)
  simp only [assoc] at key
  rw [Iso.trans_hom, dualHom_comp]
  simp only [assoc]
  rw [key, hq]
  simp only [assoc, Iso.inv_hom_id, comp_id]
  rw [← assoc, ← dualHom_comp, Iso.inv_hom_id, dualHom_id, id_comp]

end KaroubiFiltration

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.LiftComplex
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression

noncomputable section

namespace LiftComplex

variable {V : Type*} [Category V] [Preadditive V]

section Trunc

variable {C : ChainComplex V ℤ} (p : C ⟶ C)

lemma f_idem (hp : p ≫ p = p) (r : ℤ) : p.f r ≫ p.f r = p.f r := by rw [← comp_f, hp]

lemma f_idem_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} (p : Quiver.Hom.{_lu1, max _lu0 _lu1} C C), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p p) p → ∀ (r : ℤ) {Z : V} (h : Quiver.Hom.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} C r) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} p r) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} p r) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} p r) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LiftComplex.f_idem.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
protected abbrev karTrunc (hp : p ≫ p = p) : ChainComplex V ℤ where
  X := C.X
  d i j := p.f i ≫ C.d i j
  shape i j h := by rw [C.shape i j h, comp_zero]
  d_comp_d' i j k _ _ := by
    rw [assoc, ← p.comm_assoc, f_idem_assoc p hp, C.d_comp_d, comp_zero]

@[simp] lemma karTrunc_X.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} (p : Quiver.Hom.{_lu1, max _lu0 _lu1} C C) (hp : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p p) p) (a : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.LiftComplex.karTrunc.{_lu0, _lu1} p hp) a) (HomologicalComplex.X.{_lu1, _lu0, 0} C a) := by intros; rfl
@[simp] lemma karTrunc_d.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} (p : Quiver.Hom.{_lu1, max _lu0 _lu1} C C) (hp : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p p) p) (i j : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.d.{_lu1, _lu0, 0} (HSFormal.LTheory.LiftComplex.karTrunc.{_lu0, _lu1} p hp) i j) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} p i) (HomologicalComplex.d.{_lu1, _lu0, 0} C i j)) := by intros; rfl
protected def karTruncTo (hp : p ≫ p = p) : C ⟶ LiftComplex.karTrunc p hp where
  f := p.f
  comm' i j _ := by simp only [karTrunc_d]; rw [f_idem_assoc p hp, p.comm]

@[simp] lemma karTruncTo_f.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} (p : Quiver.Hom.{_lu1, max _lu0 _lu1} C C) (hp : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p p) p) (i : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} (HSFormal.LTheory.LiftComplex.karTruncTo.{_lu0, _lu1} p hp) i) (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} p i) := by intros; rfl
protected def karTruncFrom (hp : p ≫ p = p) : LiftComplex.karTrunc p hp ⟶ C where
  f := p.f
  comm' i j _ := by simp only [karTrunc_d, assoc]; rw [← p.comm, f_idem_assoc p hp]

@[simp] lemma karTruncFrom_f.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} (p : Quiver.Hom.{_lu1, max _lu0 _lu1} C C) (hp : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p p) p) (i : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} (HSFormal.LTheory.LiftComplex.karTruncFrom.{_lu0, _lu1} p hp) i) (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} p i) := by intros; rfl
@[simp]
lemma karTruncTo_comp_from (hp : p ≫ p = p) : LiftComplex.karTruncTo p hp ≫ LiftComplex.karTruncFrom p hp = p := by
  ext r; simp [f_idem p hp]

variable (C) (lo hi : ℤ) (hC : ∀ i j, ¬ (lo ≤ i ∧ i ≤ hi ∧ lo ≤ j ∧ j ≤ hi) → C.d i j = 0)

protected def degTrunc : C ⟶ C where
  f r := if lo ≤ r ∧ r ≤ hi then 𝟙 _ else 0
  comm' i j _ := by
    by_cases h : lo ≤ i ∧ i ≤ hi ∧ lo ≤ j ∧ j ≤ hi
    · simp [h.1, h.2.1, h.2.2.1, h.2.2.2]
    · rw [hC i j h]; simp

@[simp] lemma degTrunc_f.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] (C : ChainComplex.{_lu1, _lu0, 0} V ℤ) (lo hi : ℤ) (hC : ∀ (i j : ℤ), ¬(LE.le.{0} lo i ∧ LE.le.{0} i hi ∧ LE.le.{0} lo j ∧ LE.le.{0} j hi) → Eq.{_lu1 + 1} (HomologicalComplex.d.{_lu1, _lu0, 0} C i j) 0) (r : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} (HSFormal.LTheory.LiftComplex.degTrunc.{_lu0, _lu1} C lo hi hC) r) (ite.{_lu1 + 1} (LE.le.{0} lo r ∧ LE.le.{0} r hi) (CategoryTheory.CategoryStruct.id.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} C r)) 0) := by intros; rfl
variable {C lo hi}

lemma degTrunc_f_of_mem {r : ℤ} (h : lo ≤ r ∧ r ≤ hi) : (LiftComplex.degTrunc C lo hi hC).f r = 𝟙 _ :=
  if_pos h

lemma degTrunc_f_of_not_mem {r : ℤ} (h : ¬ (lo ≤ r ∧ r ≤ hi)) : (LiftComplex.degTrunc C lo hi hC).f r = 0 :=
  if_neg h

lemma degTrunc_idem : LiftComplex.degTrunc C lo hi hC ≫ LiftComplex.degTrunc C lo hi hC = LiftComplex.degTrunc C lo hi hC := by
  ext r; by_cases h : lo ≤ r ∧ r ≤ hi <;> simp [h]

lemma supportedIn_degTrunc : LTheory.SupportedIn (LiftComplex.degTrunc C lo hi hC) lo hi :=
  fun _ hr ↦ degTrunc_f_of_not_mem hC (by omega)

end Trunc

variable {J : Compression.StrictInvolution V} {N : ℤ}

lemma isPoincare_of_strict (P : LTheory.SymPoincare J N) {C : ChainComplex V ℤ} {p : C ⟶ C}
    {φ : Compression.dualComplex J N C ⟶ C} (hφ : Compression.dualHom J N p ≫ φ ≫ p = φ) (f : C ⟶ P.C) (g : P.C ⟶ C)
    (hfg : f ≫ g = p) (hgf : g ≫ f = P.p) (hpf : p ≫ f = f)
    (hconj : Compression.dualHom J N f ≫ φ ≫ f = P.φ) : LTheory.IsPoincare J N p φ := by
  obtain ⟨ψ, -, ⟨H₁⟩, ⟨H₂⟩⟩ := P.poincare
  have hfp : f ≫ P.p = f := by rw [← hgf, ← assoc, hfg, hpf]
  have h₁ : Compression.dualHom J N f ≫ φ = P.φ ≫ g := by
    calc Compression.dualHom J N f ≫ φ = Compression.dualHom J N (g ≫ f) ≫ (Compression.dualHom J N f ≫ φ ≫ f) ≫ g := by
          conv_lhs => rw [← hφ, ← hfg]
          simp only [dualHom_comp, assoc]
      _ = P.φ ≫ g := by rw [hgf, hconj, P.dualHom_p_comp_φ_assoc]
  have h₂ : φ ≫ f = Compression.dualHom J N g ≫ P.φ := by
    calc φ ≫ f = Compression.dualHom J N g ≫ (Compression.dualHom J N f ≫ φ ≫ f) ≫ g ≫ f := by
          conv_lhs => rw [← hφ, ← hfg]
          simp only [dualHom_comp, assoc]
      _ = Compression.dualHom J N g ≫ P.φ := by rw [hgf, hconj, P.φ_comp_p]
  refine ⟨f ≫ ψ ≫ Compression.dualHom J N f, ?_, ⟨LTheory.homotopyCongr ((H₁.compRight g).compLeft f) ?_ ?_⟩,
    ⟨LTheory.homotopyCongr ((H₂.compRight (Compression.dualHom J N f)).compLeft (Compression.dualHom J N g)) ?_ ?_⟩⟩
  · simp only [assoc, reassoc_of% hpf]; rw [← dualHom_comp, hpf]
  · simp only [assoc, h₁]
  · rw [reassoc_of% hfp, hfg]
  · rw [reassoc_of% h₂]; simp only [assoc]
  · rw [← dualHom_comp, ← dualHom_comp, hfp, hfg]

protected def strictIsometry {P Q : LTheory.SymPoincare J N} (f : Q.C ⟶ P.C) (g : P.C ⟶ Q.C) (hfg : f ≫ g = Q.p)
    (hgf : g ≫ f = P.p) (hpf : Q.p ≫ f = f) (hgp : P.p ≫ g = g)
    (hconj : Compression.dualHom J N f ≫ Q.φ ≫ f = P.φ) : LTheory.SymPoincare.HomotopyIsometry Q P where
  f := f
  g := g
  f_kar := by rw [reassoc_of% hpf, ← hgf, ← assoc, hfg, hpf]
  g_kar := by rw [reassoc_of% hgp, ← hfg, ← assoc, hgf, hgp]
  fg := Homotopy.ofEq hfg
  gf := Homotopy.ofEq hgf
  conj := Homotopy.ofEq hconj

lemma _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.InvFunctor.mapDual_kar {W : Type*} [Category W] [Preadditive W]
    {J' : Compression.StrictInvolution W} (Φ : LTheory.InvFunctor J J') {C : ChainComplex V ℤ} {p : C ⟶ C}
    {φ : Compression.dualComplex J N C ⟶ C} (h : Compression.dualHom J N p ≫ φ ≫ p = φ) :
    Compression.dualHom J' N (Φ.mapH p) ≫ Φ.mapDual φ ≫ Φ.mapH p = Φ.mapDual φ := by
  rw [Φ.mapDual_eq, Φ.dualHom_mapH]
  simp only [assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, h]

private abbrev zeroCx (X : ℤ → V) : ChainComplex V ℤ where
  X := X
  d _ _ := 0

@[simp] lemma zeroCx_X.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] (X : ℤ → V) (a : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.LiftComplex.zeroCx.{_lu0, _lu1} X) a) (X a) := by intros; rfl
@[simp] lemma zeroCx_d.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] (X : ℤ → V) (x x_1 : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.d.{_lu1, _lu0, 0} (HSFormal.LTheory.LiftComplex.zeroCx.{_lu0, _lu1} X) x x_1) 0 := by intros; rfl
lemma transposeHomFamily_zeroCx {X : ℤ → V} (h : ∀ i j, X (N - i) ⟶ X j)
    (hh : ∀ i j, ¬ (ComplexShape.down ℤ).Rel j i → h i j = 0) :
    LTheory.transposeHomFamily J N (C := zeroCx X) (D := zeroCx X)
      (LTheory.transposeHomFamily J N (C := zeroCx X) (D := zeroCx X) h) = h :=
  transposeHomFamily_transposeHomFamily (J := J) (N := N) (C := zeroCx X) (D := zeroCx X)
    (φ := 0) (φ' := 0)
    { hom := h
      zero := hh
      comm := fun i ↦ by
        rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel i (i - 1) by simp),
          prevD_eq _ (show (ComplexShape.down ℤ).Rel (i + 1) i by simp)]
        simp }

section Pairs

open homotopyCofiber

variable [HasBinaryBiproducts V] {B D D' : ChainComplex V ℤ} {φ : Compression.dualComplex J N B ⟶ B}
  {pB : B ⟶ B} {j : B ⟶ D} {j' : B ⟶ D'}

lemma dualHom_coneMap_comp_relDuality_comp (n : D ⟶ D') (h : pB ≫ j' = j ≫ n)
    (H : Homotopy (Compression.dualHom J N j ≫ φ ≫ j) 0) (H' : Homotopy (Compression.dualHom J N j' ≫ φ ≫ j') 0)
    (hφ : Compression.dualHom J N pB ≫ φ = φ) (hj : j ≫ n = j')
    (hH : ∀ r r', (Compression.dualHom J N n).f r ≫ H.hom r r' ≫ n.f r' = H'.hom r r') :
    Compression.dualHom J (N + 1) (LTheory.coneMap pB n h) ≫ LTheory.relDuality H ≫ n = LTheory.relDuality H' := by
  have hφ' (r : ℤ) {Z : V} (g : B.X r ⟶ Z) : J.star (pB.f (N - r)) ≫ φ.f r ≫ g = φ.f r ≫ g := by
    rw [← dualHom_f, ← comp_f_assoc, hφ]
  have hj' (r : ℤ) : j.f r ≫ n.f r = j'.f r := by rw [← comp_f, hj]
  have hT (r : ℤ) : J.star (n.f (N + 1 - r)) ≫ LTheory.relTop H r ≫ n.f r = LTheory.relTop H' r := by
    rw [LTheory.relTop, LTheory.relTop]; simp only [assoc]
    rw [star_f_XIsoOfEq_assoc, ← hH (r - 1) r, dualHom_f]
  ext r
  simp [star_coneMap_f h _ _ (down_rel_sub N r), hφ', hj', hT]

omit [HasBinaryBiproducts V] in
lemma isKarEquiv_of_strict {X Y : ChainComplex V ℤ} {e : X ⟶ X} {e' : Y ⟶ Y} (u : X ⟶ Y)
    (v : Y ⟶ X) (huv : u ≫ v = e) (hvu : v ≫ u = e') (hv : e' ≫ v ≫ e = v) :
    LTheory.IsKarEquiv e e' u :=
  ⟨v, hv, ⟨Homotopy.ofEq hvu⟩, ⟨Homotopy.ofEq huv⟩⟩

lemma coneMap_congr {m m' : B ⟶ B} {n n' : D ⟶ D'} (hm : m = m') (hn : n = n')
    (h : m ≫ j' = j ≫ n) (h' : m' ≫ j' = j ≫ n') : LTheory.coneMap m n h = LTheory.coneMap m' n' h' := by
  subst hm hn; rfl

lemma isKarEquiv_relDuality_of_strict {pD : D ⟶ D} {pD' : D' ⟶ D'} (hB : pB ≫ pB = pB)
    (hD : pD ≫ pD = pD) (hD' : pD' ≫ pD' = pD') (hjk : pB ≫ j ≫ pD = j)
    (hjk' : pB ≫ j' ≫ pD' = j') (H : Homotopy (Compression.dualHom J N j ≫ φ ≫ j) 0)
    (H' : Homotopy (Compression.dualHom J N j' ≫ φ ≫ j') 0) (hφ : Compression.dualHom J N pB ≫ φ = φ) (f : D' ⟶ D)
    (g : D ⟶ D') (hfg : f ≫ g = pD') (hgf : g ≫ f = pD) (hfk : pD' ≫ f ≫ pD = f)
    (hj : j' ≫ f = j) (hH : ∀ r r', (Compression.dualHom J N g).f r ≫ H.hom r r' ≫ g.f r' = H'.hom r r')
    (hP : LTheory.IsKarEquiv (Compression.dualHom J (N + 1) (LTheory.coneMap pB pD (comm_of_kar hB hD hjk))) pD
      (LTheory.relDuality H)) :
    LTheory.IsKarEquiv (Compression.dualHom J (N + 1) (LTheory.coneMap pB pD' (comm_of_kar hB hD' hjk'))) pD'
      (LTheory.relDuality H') := by
  have e₁ : pB ≫ j' = j' := by
    conv_lhs => rw [← hjk']
    rw [reassoc_of% hB, hjk']
  have e₂ : pB ≫ j = j := by
    conv_lhs => rw [← hjk]
    rw [reassoc_of% hB, hjk]
  have e₃ : j' ≫ pD' = j' := by
    conv_lhs => rw [← hjk']
    rw [assoc, assoc, hD', hjk']
  have hjg : j ≫ g = j' := by rw [← hj, assoc, hfg, e₃]
  have h₁ : pB ≫ j' = j ≫ g := by rw [e₁, hjg]
  have h₂ : pB ≫ j = j' ≫ f := by rw [e₂, hj]
  have hu : LTheory.IsKarEquiv (Compression.dualHom J (N + 1) (LTheory.coneMap pB pD' (comm_of_kar hB hD' hjk')))
      (Compression.dualHom J (N + 1) (LTheory.coneMap pB pD (comm_of_kar hB hD hjk)))
      (Compression.dualHom J (N + 1) (LTheory.coneMap pB g h₁)) :=
    isKarEquiv_of_strict _ (Compression.dualHom J (N + 1) (LTheory.coneMap pB f h₂))
      (by rw [← dualHom_comp, coneMap_comp, coneMap_congr hB hfg])
      (by rw [← dualHom_comp, coneMap_comp, coneMap_congr hB hgf])
      (by rw [← dualHom_comp, ← dualHom_comp, coneMap_comp, coneMap_comp,
        coneMap_congr (by rw [hB, hB]) (by rw [assoc, hfk])])
  have hidem {X : ChainComplex V ℤ} {e : X ⟶ X} (he : e ≫ e = e) :
      Compression.dualHom J (N + 1) e ≫ Compression.dualHom J (N + 1) e = Compression.dualHom J (N + 1) e := by
    rw [← dualHom_comp, he]
  refine ((hu.comp hP (hidem (coneMap_idem _ hB hD')) (hidem (coneMap_idem _ hB hD)) hD).comp
    (isKarEquiv_of_strict g f hgf hfg hfk) (hidem (coneMap_idem _ hB hD')) hD hD').of_eq ?_
  rw [assoc, dualHom_coneMap_comp_relDuality_comp g h₁ H H' hφ hjg hH]

end Pairs

end LiftComplex

open LiftComplex

namespace KaroubiFiltration

variable {A : LTheory.InvCat} (F : LTheory.KaroubiFiltration A) (N : ℤ)

protected abbrev projF : LTheory.InvFunctor A.inv F.quot.inv := F.proj

protected structure QuotPoincare where
  C : ChainComplex A ℤ
  p : C ⟶ C
  p_idem : p ≫ p = p
  support : LTheory.SupportedIn p 0 N
  φ : Compression.dualComplex A.inv N C ⟶ C
  φ_kar : Compression.dualHom A.inv N p ≫ φ ≫ p = φ
  symm : LTheory.IsStrictSymm A.inv N φ
  poincare : LTheory.IsPoincare F.quot.inv N (F.projF.mapH p) (F.projF.mapDual φ)

variable {F N}

protected abbrev QuotPoincare.toQuot (L : F.QuotPoincare N) : LTheory.SymPoincare F.quot.inv N where
  C := F.projF.mapC L.C
  p := F.projF.mapH L.p
  p_idem := by rw [← Functor.map_comp, L.p_idem]
  support r hr := by
    show F.proj.F.map (L.p.f r) = 0
    rw [L.support r hr, Functor.map_zero]
  φ := F.projF.mapDual L.φ
  φ_kar := F.projF.mapDual_kar L.φ_kar
  symm := by rw [LTheory.IsStrictSymm, LTheory.InvFunctor.transposeHom_mapDual, L.symm]
  poincare := L.poincare

@[simp] lemma QuotPoincare.toQuot_C : ∀ {A : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} {N : ℤ} (L : F.QuotPoincare N), L.toQuot.C = F.projF.mapC L.C := by intros; rfl
@[simp] lemma QuotPoincare.toQuot_p : ∀ {A : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} {N : ℤ} (L : F.QuotPoincare N), L.toQuot.p = F.projF.mapH L.p := by intros; rfl
@[simp] lemma QuotPoincare.toQuot_φ : ∀ {A : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} {N : ℤ} (L : F.QuotPoincare N), L.toQuot.φ = F.projF.mapDual L.φ := by intros; rfl
lemma iso_hom_inv_f {V : Type*} [Category V] [Preadditive V] {C D : ChainComplex V ℤ}
    (e : C ≅ D) (r : ℤ) : e.hom.f r ≫ e.inv.f r = 𝟙 _ := by
  rw [← comp_f, e.hom_inv_id, id_f]

lemma iso_inv_hom_f {V : Type*} [Category V] [Preadditive V] {C D : ChainComplex V ℤ}
    (e : C ≅ D) (r : ℤ) : e.inv.f r ≫ e.hom.f r = 𝟙 _ := by
  rw [← comp_f, e.inv_hom_id, id_f]

theorem exists_quotPoincare (P : LTheory.SymPoincare F.quot.inv N)
    (hp : ∀ r, 0 ≤ r → r ≤ N → P.p.f r = 𝟙 _) :
    ∃ L : F.QuotPoincare N, (∀ r, 0 ≤ r → r ≤ N → L.p.f r = 𝟙 _) ∧
      Nonempty (LTheory.SymPoincare.HomotopyIsometry L.toQuot P) := by
  have hp0 : ∀ r, ¬ (0 ≤ r ∧ r ≤ N) → P.p.f r = 0 := fun r h ↦ P.support r (by omega)
  obtain ⟨C'', φ'', e, hsym, hconj, hd, hφ0⟩ := F.exists_strictLift (LiftComplex.karTrunc P.p P.p_idem)
    (Compression.dualHom F.quot.inv N (LiftComplex.karTruncTo P.p P.p_idem) ≫ P.φ ≫ LiftComplex.karTruncTo P.p P.p_idem)
    (P.symm.conj (LiftComplex.karTruncTo P.p P.p_idem)) N
    (fun i k h ↦ by rw [karTrunc_d, hp0 i (by omega), zero_comp])
  have hd' : ∀ i k, ¬ (0 ≤ i ∧ i ≤ N ∧ 0 ≤ k ∧ k ≤ N) → C''.d i k = 0 := fun i k h ↦ hd i k (by
    rw [karTrunc_d]
    by_cases hi : 0 ≤ i ∧ i ≤ N
    · rw [P.p.comm, hp0 k (by omega), comp_zero]
    · rw [hp0 i hi, zero_comp])
  set τ := LiftComplex.degTrunc C'' 0 N hd'
  have hkar : Compression.dualHom A.inv N τ ≫ φ'' ≫ τ = φ'' := by
    ext r
    simp only [comp_f, dualHom_f]
    by_cases h : 0 ≤ r ∧ r ≤ N
    · rw [degTrunc_f_of_mem hd' h, degTrunc_f_of_mem hd' (by omega)]
      erw [A.inv.star_id]
      rw [id_comp, comp_id]
    · rw [hφ0 r (by simp [hp0 r h]), zero_comp, comp_zero]
  have hτ : ∀ r, F.proj.F.map (τ.f r) = if 0 ≤ r ∧ r ≤ N then 𝟙 _ else 0 := fun r ↦ by
    by_cases h : 0 ≤ r ∧ r ≤ N
    · rw [degTrunc_f_of_mem hd' h, if_pos h, CategoryTheory.Functor.map_id]
    · rw [degTrunc_f_of_not_mem hd' h, if_neg h, Functor.map_zero]
  have hfg : (e.hom ≫ LiftComplex.karTruncFrom P.p P.p_idem) ≫ LiftComplex.karTruncTo P.p P.p_idem ≫ e.inv =
      F.projF.mapH τ := by
    ext r
    simp only [comp_f, karTruncFrom_f, karTruncTo_f, LTheory.InvFunctor.mapH,
      Functor.mapHomologicalComplex_map_f, hτ]
    split_ifs with h
    · rw [hp r h.1 h.2]; erw [comp_id, id_comp]; exact iso_hom_inv_f e r
    · rw [hp0 r h]; simp; rfl
  have hgf : (LiftComplex.karTruncTo P.p P.p_idem ≫ e.inv) ≫ e.hom ≫ LiftComplex.karTruncFrom P.p P.p_idem = P.p := by
    ext r; simp
  have hpf : F.projF.mapH τ ≫ e.hom ≫ LiftComplex.karTruncFrom P.p P.p_idem =
      e.hom ≫ LiftComplex.karTruncFrom P.p P.p_idem := by
    ext r
    simp only [comp_f, karTruncFrom_f, LTheory.InvFunctor.mapH, Functor.mapHomologicalComplex_map_f, hτ]
    split_ifs with h
    · erw [id_comp]
    · rw [hp0 r h]; simp; erw [zero_comp]
  have hgp : P.p ≫ LiftComplex.karTruncTo P.p P.p_idem ≫ e.inv = LiftComplex.karTruncTo P.p P.p_idem ≫ e.inv := by
    ext r; simp [reassoc_of% f_idem P.p P.p_idem]
  have hconj' : Compression.dualHom F.quot.inv N (e.hom ≫ LiftComplex.karTruncFrom P.p P.p_idem) ≫
      F.projF.mapDual φ'' ≫ e.hom ≫ LiftComplex.karTruncFrom P.p P.p_idem = P.φ := by
    rw [dualHom_comp]
    simp only [assoc]
    rw [reassoc_of% hconj, karTruncTo_comp_from, ← assoc (Compression.dualHom _ N (LiftComplex.karTruncFrom P.p P.p_idem)),
      ← dualHom_comp, karTruncTo_comp_from, P.φ_kar]
  let L : F.QuotPoincare N :=
    { C := C''
      p := τ
      p_idem := degTrunc_idem hd'
      support := supportedIn_degTrunc hd'
      φ := φ''
      φ_kar := hkar
      symm := hsym
      poincare := isPoincare_of_strict P (F.projF.mapDual_kar hkar) _ _ hfg hgf hpf hconj' }
  exact ⟨L, fun r h h' ↦ degTrunc_f_of_mem hd' ⟨h, h'⟩,
    ⟨LiftComplex.strictIsometry (Q := L.toQuot) _ _ hfg hgf hpf hgp hconj'⟩⟩

end KaroubiFiltration

namespace KaroubiFiltration

variable {A : LTheory.InvCat} {F : LTheory.KaroubiFiltration A} {N : ℤ}

theorem SymLift.exists_cascade_with (L : F.SymLift N) (Q : ∀ r, HSFormal.Splitting (L.X r) → Prop)
    (hQ : ∀ r, ∀ᶠ σ in F.cofinal (L.X r), Q r σ) : ∃ c : L.Cascade, ∀ r, Q r (c.σ r) := by
  obtain ⟨c, hc⟩ := F.exists_cascade L.d L.top
    (fun r τ ↦ (L.d (r + 1 + 1) (r + 1) ≫ L.d (r + 1) r ≫ τ.πU = 0 ∧
      (L.φ (r + 1) ≫ L.d (r + 1) r - L.dualD (r + 1) r ≫ L.φ r) ≫ τ.πU = 0) ∧ Q r τ)
    L.shape L.d_eq_zero fun r ↦
      (((eventually_comp_πU (L.d_comp_d _ _ _)).mono fun τ h ↦ by rwa [assoc] at h).and
        (eventually_comp_πU (L.comm _ _))).and (hQ r)
  refine ⟨⟨c, fun i j k ↦ ?_, fun r r' ↦ ?_⟩, fun r ↦ (hc r).2⟩
  · by_cases hjk : j = k + 1
    · by_cases hij : i = j + 1
      · subst hjk hij; exact (hc k).1.1
      · rw [L.shape i j (by simp; omega)]; simp
    · rw [L.shape j k (by simp; omega)]; simp
  · by_cases h : r = r' + 1
    · subst h; exact (hc r').1.2
    · rw [L.shape r r' (by simp; omega), KaroubiFiltration.SymLift.dualD, L.shape (N - r') (N - r) (by simp; omega)]
      simp

section Extend

variable (F) {X : ℤ → A} (d : ∀ i j, X i ⟶ X j) (r₀ : ℤ) (σ₀ : ∀ r, HSFormal.Splitting (X r))
  (P : ∀ r, HSFormal.Splitting (X r) → Prop)

private def cascadeFrom (r : ℤ) : HSFormal.Splitting (X r) :=
  if r₀ ≤ r then σ₀ r
  else F.chooseSplitting fun τ ↦ P r τ ∧ (cascadeFrom (r + 1)).ιE ≫ d (r + 1) r ≫ τ.πU = 0
termination_by (r₀ - r).toNat
decreasing_by omega

theorem exists_cascade_extend (hshape : ∀ i j, ¬ (ComplexShape.down ℤ).Rel i j → d i j = 0)
    (hmem : ∀ r, r₀ ≤ r → σ₀ r ∈ F.filt.splittings (X r))
    (hcl : ∀ r, r₀ ≤ r → (σ₀ (r + 1)).ιE ≫ d (r + 1) r ≫ (σ₀ r).πU = 0)
    (hP₀ : ∀ r, r₀ ≤ r → P r (σ₀ r)) (hP : ∀ r, r < r₀ → ∀ᶠ σ in F.cofinal (X r), P r σ) :
    ∃ c : F.Cascade d, (∀ r, P r (c.σ r)) ∧ ∀ r, r₀ ≤ r → c.σ r = σ₀ r := by
  have hfro : ∀ r, r₀ ≤ r → F.cascadeFrom d r₀ σ₀ P r = σ₀ r := fun r h ↦ by
    rw [cascadeFrom, if_pos h]
  have mem : ∀ r, F.cascadeFrom d r₀ σ₀ P r ∈ F.filt.splittings (X r) := fun r ↦ by
    by_cases h : r₀ ≤ r
    · rw [hfro r h]; exact hmem r h
    · rw [cascadeFrom, if_neg h]; exact F.chooseSplitting_mem _
  have key : ∀ r, P r (F.cascadeFrom d r₀ σ₀ P r) ∧ (F.cascadeFrom d r₀ σ₀ P (r + 1)).ιE ≫
      d (r + 1) r ≫ (F.cascadeFrom d r₀ σ₀ P r).πU = 0 := fun r ↦ by
    by_cases h : r₀ ≤ r
    · rw [hfro r h, hfro (r + 1) (by omega)]; exact ⟨hP₀ r h, hcl r h⟩
    · rw [cascadeFrom, if_neg h]
      exact F.chooseSplitting_spec ((hP r (by omega)).and ((eventually_comp_πU
        (factorsThrough_ιE_comp (mem (r + 1)) (d (r + 1) r))).mono fun τ h ↦ by rwa [assoc] at h))
  refine ⟨⟨F.cascadeFrom d r₀ σ₀ P, mem, fun i j ↦ ?_⟩, fun r ↦ (key r).1, hfro⟩
  by_cases hij : i = j + 1
  · subst hij; exact (key j).2
  · rw [hshape i j (by simp; omega)]; simp

end Extend

variable (F N) in

protected structure RelLift where
  X : ℤ → A
  d : ∀ i j, X i ⟶ X j
  shape : ∀ i j, ¬ (ComplexShape.down ℤ).Rel i j → d i j = 0
  d_comp_d : ∀ i j k, LTheory.FactorsThrough F.U (d i j ≫ d j k)
  top : ℤ
  d_eq_zero : ∀ i j, top < i → d i j = 0
  B : ChainComplex A ℤ
  ψ : ∀ r, B.X (N - r) ⟶ B.X r
  j : ∀ r, B.X r ⟶ X r
  j_comm : ∀ i k, LTheory.FactorsThrough F.U (j i ≫ d i k - B.d i k ≫ j k)
  H : ∀ r r', X (N - r) ⟶ X r'
  H_shape : ∀ r r', ¬ (ComplexShape.down ℤ).Rel r' r → H r r' = 0
  H_comm : ∀ r, LTheory.FactorsThrough F.U (A.inv.star (j (N - r)) ≫ ψ r ≫ j r -
    ((r.negOnePow • A.inv.star (d (N - (r - 1)) (N - r))) ≫ H (r - 1) r +
      H r (r + 1) ≫ d (r + 1) r))

namespace RelLift

variable (R : F.RelLift N)

protected abbrev toSymLift : F.SymLift N where
  X := R.X
  d := R.d
  shape := R.shape
  d_comp_d := R.d_comp_d
  top := R.top
  d_eq_zero := R.d_eq_zero
  φ _ := 0
  comm _ _ := by simp only [zero_comp, comp_zero, sub_zero]; exact LTheory.FactorsThrough.zero

protected abbrev dualD (r r' : ℤ) : R.X (N - r) ⟶ R.X (N - r') := R.toSymLift.dualD r r'

protected structure Cascade extends toSymCascade : R.toSymLift.Cascade where
  jcomm : ∀ i k, (R.j i ≫ R.d i k - R.B.d i k ≫ R.j k) ≫ (σ k).πU = 0
  Hcomm : ∀ r, (A.inv.star (R.j (N - r)) ≫ R.ψ r ≫ R.j r -
    (R.dualD r (r - 1) ≫ R.H (r - 1) r + R.H r (r + 1) ≫ R.d (r + 1) r)) ≫ (σ r).πU = 0

theorem nonempty_cascade : Nonempty R.Cascade := by
  obtain ⟨c, hc⟩ := R.toSymLift.exists_cascade_with
    (fun r τ ↦ (R.j (r + 1) ≫ R.d (r + 1) r - R.B.d (r + 1) r ≫ R.j r) ≫ τ.πU = 0 ∧
      (A.inv.star (R.j (N - r)) ≫ R.ψ r ≫ R.j r -
        (R.dualD r (r - 1) ≫ R.H (r - 1) r + R.H r (r + 1) ≫ R.d (r + 1) r)) ≫ τ.πU = 0)
    fun r ↦ (eventually_comp_πU (R.j_comm _ _)).and (eventually_comp_πU (R.H_comm r))
  refine ⟨⟨c, fun i k ↦ ?_, fun r ↦ (hc r).2⟩⟩
  by_cases h : i = k + 1
  · subst h; exact (hc k).1
  · rw [R.shape i k (by simp; omega), R.B.shape i k (by simp; omega)]; simp

namespace Cascade

variable {R} (c : R.Cascade)

protected abbrev complex : ChainComplex A ℤ := c.toSymCascade.complex

protected def jHom : R.B ⟶ c.complex where
  f r := R.j r ≫ (c.σ r).πU
  comm' i k _ := by
    have h := c.jcomm i k
    rw [sub_comp, sub_eq_zero, assoc, assoc] at h
    simp only [LTheory.KaroubiFiltration.Cascade.uComplex_d, assoc]
    rw [c.toCascade.πU_ιU_d_πU, h]

@[simp] lemma jHom_f : ∀ {A : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} {N : ℤ} {R : F.RelLift N} (c : R.Cascade) (r : ℤ), c.jHom.f r = CategoryTheory.CategoryStruct.comp (R.j r) (c.σ r).πU := by intros; rfl
protected def relH (r r' : ℤ) : (Compression.dualComplex A.inv N c.complex).X r ⟶ c.complex.X r' :=
  (c.σ (N - r)).ιU ≫ R.H r r' ≫ (c.σ r').πU

theorem relH_comm (r : ℤ) :
    A.inv.star (c.jHom.f (N - r)) ≫ R.ψ r ≫ c.jHom.f r =
      (Compression.dualComplex A.inv N c.complex).d r (r - 1) ≫ c.relH (r - 1) r +
        c.relH r (r + 1) ≫ c.complex.d (r + 1) r := by
  have h := c.Hcomm r
  rw [sub_comp, sub_eq_zero] at h
  simp only [jHom_f, Cascade.relH, dualComplex_d, LTheory.KaroubiFiltration.Cascade.uComplex_d, A.inv.star_comp,
    star_πU (c.mem _), F.star_ιU _ _ (c.mem _), assoc, Linear.units_smul_comp, add_comp,
    KaroubiFiltration.RelLift.dualD, KaroubiFiltration.SymLift.dualD] at h ⊢
  rw [c.toCascade.ιU_star_d_πU_ιU_assoc, c.toCascade.πU_ιU_d_πU, h]
  simp only [comp_add, Linear.comp_units_smul]

private def relHomotopy (φB : Compression.dualComplex A.inv N R.B ⟶ R.B) (hψ : ∀ r, R.ψ r = φB.f r) :
    Homotopy (Compression.dualHom A.inv N c.jHom ≫ φB ≫ c.jHom) 0 where
  hom := c.relH
  zero r r' h := by simp only [Cascade.relH, R.H_shape r r' h, zero_comp, comp_zero]
  comm r := by
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel r (r - 1) by simp),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (r + 1) r by simp)]
    simp only [comp_f, dualHom_f, ← hψ, HomologicalComplex.zero_f, add_zero]
    exact c.relH_comm r

@[simp] lemma relHomotopy_hom (φB : Compression.dualComplex A.inv N R.B ⟶ R.B) (hψ : ∀ r, R.ψ r = φB.f r) :
    (c.relHomotopy φB hψ).hom = c.relH := rfl

theorem relH_symm (hH : R.H = LTheory.transposeHomFamily A.inv N (C := zeroCx R.X) (D := zeroCx R.X) R.H) :
    LTheory.transposeHomFamily A.inv N (C := c.complex) (D := c.complex) c.relH = c.relH := by
  funext r r'
  conv_rhs => rw [Cascade.relH, hH]
  simp only [LTheory.transposeHomFamily, Cascade.relH, bidual_hom_f, A.inv.star_comp, star_πU (c.mem _),
    F.star_ιU _ _ (c.mem _), assoc, Linear.comp_units_smul, Linear.units_smul_comp]
  rw [Casc.comp_eqToHom_fam (Y := c.complex.X) (fun k ↦ (c.σ k).πU) (sub_sub_cancel N r')]

lemma quot_jHom (r : ℤ) :
    F.proj.F.map (c.jHom.f r) ≫ c.toSymCascade.quotIso.hom.f r = F.proj.F.map (R.j r) := by
  rw [KaroubiFiltration.SymLift.Cascade.quotIso_hom_f, jHom_f, Functor.map_comp, assoc, proj_map_πU_ιU (c.mem r),
    comp_id]

lemma quot_relH (r r' : ℤ) :
    (Compression.dualHom F.quot.inv N c.toSymCascade.quotIso.hom).f r ≫ F.proj.F.map (c.relH r r') ≫
      c.toSymCascade.quotIso.hom.f r' = F.proj.F.map (R.H r r') := by
  change F.quot.inv.star (F.proj.F.map (c.σ (N - r)).ιU) ≫
      F.proj.F.map ((c.σ (N - r)).ιU ≫ R.H r r' ≫ (c.σ r').πU) ≫
      F.proj.F.map (c.σ r').ιU = F.proj.F.map (R.H r r')
  rw [← F.proj.map_star, F.star_ιU _ _ (c.mem _), Functor.map_comp, Functor.map_comp, assoc, assoc,
    proj_map_πU_ιU_assoc (c.mem _), proj_map_πU_ιU (c.mem _), comp_id]

end Cascade

end RelLift

end KaroubiFiltration

namespace KaroubiFiltration

variable {A : LTheory.InvCat} (F : LTheory.KaroubiFiltration A) {N : ℤ}

private abbrev objCx (D : ChainComplex F.quot ℤ) : ChainComplex A ℤ := zeroCx fun k ↦ (D.X k).as

private def liftFam (D : ChainComplex F.quot ℤ) (h : ∀ r r', D.X (N - r) ⟶ D.X r') (r r' : ℤ) :
    (Compression.dualComplex A.inv N (objCx F D)).X r ⟶ (objCx F D).X r' :=
  F.liftQuotHom (h r r')

protected def liftFamily (D : ChainComplex F.quot ℤ) (h : ∀ r r', D.X (N - r) ⟶ D.X r') :
    ∀ r r', (Compression.dualComplex A.inv N (objCx F D)).X r ⟶ (objCx F D).X r' :=
  (1 / 2 : ℚ) • (F.liftFam D h + LTheory.transposeHomFamily A.inv N (F.liftFam D h))

variable {F} {D : ChainComplex F.quot ℤ} (h : ∀ r r', D.X (N - r) ⟶ D.X r')

lemma liftFamily_eq_zero {r r' : ℤ} (h₁ : h r r' = 0) (h₂ : h (N - r') (N - r) = 0) :
    F.liftFamily D h r r' = 0 := by
  simp [KaroubiFiltration.liftFamily, LTheory.transposeHomFamily, liftFam, F.liftQuotHom_zero h₁, F.liftQuotHom_zero h₂]

lemma liftFamily_shape (hh : ∀ r r', ¬ (ComplexShape.down ℤ).Rel r' r → h r r' = 0) (r r' : ℤ)
    (hr : ¬ (ComplexShape.down ℤ).Rel r' r) : F.liftFamily D h r r' = 0 :=
  liftFamily_eq_zero h (hh r r' hr) (hh _ _ (by simp only [ComplexShape.down_Rel] at hr ⊢; omega))

lemma liftFamily_symm (hh : ∀ r r', ¬ (ComplexShape.down ℤ).Rel r' r → h r r' = 0) :
    LTheory.transposeHomFamily A.inv N (F.liftFamily D h) = F.liftFamily D h := by
  rw [KaroubiFiltration.liftFamily, transposeHomFamily_smul, transposeHomFamily_add,
    transposeHomFamily_zeroCx (X := fun k ↦ (D.X k).as) (F.liftFam D h)
      fun r r' hr ↦ F.liftQuotHom_zero (hh r r' hr), add_comm]

lemma map_liftFamily (hs : LTheory.transposeHomFamily F.quot.inv N (C := D) (D := D) h = h) (r r' : ℤ) :
    F.proj.F.map (F.liftFamily D h r r') = h r r' := by
  have := F.proj_linear
  have e := congrFun (congrFun (F.projF.transposeHomFamily_map (N := N) (C := objCx F D)
    (F.liftFam D h)) r) r'
  have e' : (fun r r' ↦ F.proj.F.map (F.liftFam D h r r')) = h := by
    funext r r'; exact map_liftQuotHom _ _
  rw [e'] at e
  simp only [KaroubiFiltration.liftFamily, Pi.smul_apply, Pi.add_apply, Functor.map_smul, Functor.map_add, ← e]
  rw [show LTheory.transposeHomFamily F.quot.inv N (C := F.projF.mapC (objCx F D))
    (D := F.projF.mapC (objCx F D)) h r r' = h r r' from congrFun (congrFun hs r) r',
    liftFam]
  erw [map_liftQuotHom]
  erw [← two_smul ℚ (h r r'), smul_smul]
  norm_num; exact one_smul ℚ _

variable (F N) in

private def RelLift.ofQuot (B : ChainComplex A ℤ) (φB : Compression.dualComplex A.inv N B ⟶ B)
    (D : ChainComplex F.quot ℤ) (top : ℤ) (hD : ∀ i k, top < i → D.d i k = 0)
    (j : F.projF.mapC B ⟶ D) (δφ : Homotopy (Compression.dualHom F.quot.inv N j ≫ F.projF.mapDual φB ≫ j) 0)
    (hδφ : LTheory.IsSymmHomotopy F.quot.inv N δφ) : F.RelLift N where
  X r := (D.X r).as
  d i k := F.liftQuotHom (D.d i k)
  shape i k h := F.liftQuotHom_zero (D.shape i k h)
  d_comp_d i k l := by
    simpa using (F.proj_map_eq_iff (F.liftQuotHom (D.d i k) ≫ F.liftQuotHom (D.d k l)) 0).mp
      (by erw [Functor.map_comp, map_liftQuotHom, map_liftQuotHom, D.d_comp_d, Functor.map_zero] <;> rfl)
  top := top
  d_eq_zero i k h := F.liftQuotHom_zero (hD i k h)
  B := B
  ψ r := φB.f r
  j r := F.liftQuotHom (j.f r)
  j_comm i k := (F.proj_map_eq_iff _ _).mp (by
    rw [Functor.map_comp, Functor.map_comp]
    have hi : F.proj.F.map (F.liftQuotHom (j.f i)) = j.f i := F.map_liftQuotHom _
    have hk : F.proj.F.map (F.liftQuotHom (j.f k)) = j.f k := F.map_liftQuotHom _
    have hd : F.proj.F.map (F.liftQuotHom (D.d i k)) = D.d i k := F.map_liftQuotHom _
    change F.proj.F.map (F.liftQuotHom (j.f i)) ≫ F.proj.F.map (F.liftQuotHom (D.d i k)) =
      (F.projF.mapC B).d i k ≫ F.proj.F.map (F.liftQuotHom (j.f k))
    rw [hi, hk, hd]
    exact j.comm i k)
  H := F.liftFamily D δφ.hom
  H_shape := liftFamily_shape δφ.hom δφ.zero
  H_comm r := (F.proj_map_eq_iff _ _).mp (by
    have hs : LTheory.transposeHomFamily F.quot.inv N δφ.hom = δφ.hom := by
      rw [← transposeHomotopy_hom]; exact hδφ
    have := δφ.comm r
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel r (r - 1) by simp),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (r + 1) r by simp)] at this
    have hj1 : F.proj.F.map (F.liftQuotHom (j.f (N - r))) = j.f (N - r) := F.map_liftQuotHom _
    have hj2 : F.proj.F.map (F.liftQuotHom (j.f r)) = j.f r := F.map_liftQuotHom _
    simp only [Functor.map_comp, Functor.map_add, Casc.map_units_smul, F.proj.map_star,
      map_liftQuotHom, map_liftFamily δφ.hom hs]
    rw [hj1, hj2]
    change F.quot.inv.star (j.f (N - r)) ≫ F.proj.F.map (φB.f r) ≫ j.f r =
      (r.negOnePow • F.quot.inv.star (D.d (N - (r - 1)) (N - r))) ≫ δφ.hom (r - 1) r +
        δφ.hom r (r + 1) ≫ D.d (r + 1) r + 0 at this
    rw [add_zero] at this
    erw [map_liftQuotHom, map_liftQuotHom]; exact this)

@[simp] lemma RelLift.ofQuot_B : ∀ {A : HSFormal.LTheory.InvCat} (F : HSFormal.LTheory.KaroubiFiltration A) (N : ℤ) (B : ChainComplex A.carrier ℤ) (φB : HSFormal.Compression.dualComplex A.inv N B ⟶ B) (D : ChainComplex F.quot.carrier ℤ) (top : ℤ) (hD : ∀ (i k : ℤ), top < i → D.d i k = 0) (j : F.projF.mapC B ⟶ D) (δφ : Homotopy (CategoryTheory.CategoryStruct.comp (HSFormal.Compression.dualHom F.quot.inv N j) (CategoryTheory.CategoryStruct.comp (F.projF.mapDual φB) j)) 0) (hδφ : HSFormal.LTheory.IsSymmHomotopy F.quot.inv N δφ), (HSFormal.LTheory.KaroubiFiltration.RelLift.ofQuot F N B φB D top hD j δφ hδφ).B = B := by intros; rfl
@[simp] lemma RelLift.ofQuot_H : ∀ {A : HSFormal.LTheory.InvCat} (F : HSFormal.LTheory.KaroubiFiltration A) (N : ℤ) (B : ChainComplex A.carrier ℤ) (φB : HSFormal.Compression.dualComplex A.inv N B ⟶ B) (D : ChainComplex F.quot.carrier ℤ) (top : ℤ) (hD : ∀ (i k : ℤ), top < i → D.d i k = 0) (j : F.projF.mapC B ⟶ D) (δφ : Homotopy (CategoryTheory.CategoryStruct.comp (HSFormal.Compression.dualHom F.quot.inv N j) (CategoryTheory.CategoryStruct.comp (F.projF.mapDual φB) j)) 0) (hδφ : HSFormal.LTheory.IsSymmHomotopy F.quot.inv N δφ) (r r' : ℤ), (HSFormal.LTheory.KaroubiFiltration.RelLift.ofQuot F N B φB D top hD j δφ hδφ).H r r' = F.liftFamily D δφ.hom r r' := by intros; rfl
@[simp] lemma RelLift.ofQuot_X : ∀ {A : HSFormal.LTheory.InvCat} (F : HSFormal.LTheory.KaroubiFiltration A) (N : ℤ) (B : ChainComplex A.carrier ℤ) (φB : HSFormal.Compression.dualComplex A.inv N B ⟶ B) (D : ChainComplex F.quot.carrier ℤ) (top : ℤ) (hD : ∀ (i k : ℤ), top < i → D.d i k = 0) (j : F.projF.mapC B ⟶ D) (δφ : Homotopy (CategoryTheory.CategoryStruct.comp (HSFormal.Compression.dualHom F.quot.inv N j) (CategoryTheory.CategoryStruct.comp (F.projF.mapDual φB) j)) 0) (hδφ : HSFormal.LTheory.IsSymmHomotopy F.quot.inv N δφ) (r : ℤ), (HSFormal.LTheory.KaroubiFiltration.RelLift.ofQuot F N B φB D top hD j δφ hδφ).X r = (D.X r).as := by intros; rfl
@[simp] lemma RelLift.ofQuot_d : ∀ {A : HSFormal.LTheory.InvCat} (F : HSFormal.LTheory.KaroubiFiltration A) (N : ℤ) (B : ChainComplex A.carrier ℤ) (φB : HSFormal.Compression.dualComplex A.inv N B ⟶ B) (D : ChainComplex F.quot.carrier ℤ) (top : ℤ) (hD : ∀ (i k : ℤ), top < i → D.d i k = 0) (j : F.projF.mapC B ⟶ D) (δφ : Homotopy (CategoryTheory.CategoryStruct.comp (HSFormal.Compression.dualHom F.quot.inv N j) (CategoryTheory.CategoryStruct.comp (F.projF.mapDual φB) j)) 0) (hδφ : HSFormal.LTheory.IsSymmHomotopy F.quot.inv N δφ) (i k : ℤ), (HSFormal.LTheory.KaroubiFiltration.RelLift.ofQuot F N B φB D top hD j δφ hδφ).d i k = F.liftQuotHom (D.d i k) := by intros; rfl
@[simp] lemma RelLift.ofQuot_j : ∀ {A : HSFormal.LTheory.InvCat} (F : HSFormal.LTheory.KaroubiFiltration A) (N : ℤ) (B : ChainComplex A.carrier ℤ) (φB : HSFormal.Compression.dualComplex A.inv N B ⟶ B) (D : ChainComplex F.quot.carrier ℤ) (top : ℤ) (hD : ∀ (i k : ℤ), top < i → D.d i k = 0) (j : F.projF.mapC B ⟶ D) (δφ : Homotopy (CategoryTheory.CategoryStruct.comp (HSFormal.Compression.dualHom F.quot.inv N j) (CategoryTheory.CategoryStruct.comp (F.projF.mapDual φB) j)) 0) (hδφ : HSFormal.LTheory.IsSymmHomotopy F.quot.inv N δφ) (r : ℤ), (HSFormal.LTheory.KaroubiFiltration.RelLift.ofQuot F N B φB D top hD j δφ hδφ).j r = F.liftQuotHom (j.f r) := by intros; rfl
@[simp] lemma RelLift.ofQuot_top : ∀ {A : HSFormal.LTheory.InvCat} (F : HSFormal.LTheory.KaroubiFiltration A) (N : ℤ) (B : ChainComplex A.carrier ℤ) (φB : HSFormal.Compression.dualComplex A.inv N B ⟶ B) (D : ChainComplex F.quot.carrier ℤ) (top : ℤ) (hD : ∀ (i k : ℤ), top < i → D.d i k = 0) (j : F.projF.mapC B ⟶ D) (δφ : Homotopy (CategoryTheory.CategoryStruct.comp (HSFormal.Compression.dualHom F.quot.inv N j) (CategoryTheory.CategoryStruct.comp (F.projF.mapDual φB) j)) 0) (hδφ : HSFormal.LTheory.IsSymmHomotopy F.quot.inv N δφ), (HSFormal.LTheory.KaroubiFiltration.RelLift.ofQuot F N B φB D top hD j δφ hδφ).top = top := by intros; rfl
@[simp] lemma RelLift.ofQuot_ψ : ∀ {A : HSFormal.LTheory.InvCat} (F : HSFormal.LTheory.KaroubiFiltration A) (N : ℤ) (B : ChainComplex A.carrier ℤ) (φB : HSFormal.Compression.dualComplex A.inv N B ⟶ B) (D : ChainComplex F.quot.carrier ℤ) (top : ℤ) (hD : ∀ (i k : ℤ), top < i → D.d i k = 0) (j : F.projF.mapC B ⟶ D) (δφ : Homotopy (CategoryTheory.CategoryStruct.comp (HSFormal.Compression.dualHom F.quot.inv N j) (CategoryTheory.CategoryStruct.comp (F.projF.mapDual φB) j)) 0) (hδφ : HSFormal.LTheory.IsSymmHomotopy F.quot.inv N δφ) (r : ℤ), (HSFormal.LTheory.KaroubiFiltration.RelLift.ofQuot F N B φB D top hD j δφ hδφ).ψ r = φB.f r := by intros; rfl
private def RelLift.ofQuotIso (B : ChainComplex A ℤ) (φB : Compression.dualComplex A.inv N B ⟶ B)
    (D : ChainComplex F.quot ℤ) (top : ℤ) (hD : ∀ i k, top < i → D.d i k = 0)
    (j : F.projF.mapC B ⟶ D) (δφ : Homotopy (Compression.dualHom F.quot.inv N j ≫ F.projF.mapDual φB ≫ j) 0)
    (hδφ : LTheory.IsSymmHomotopy F.quot.inv N δφ) :
    (KaroubiFiltration.RelLift.ofQuot F N B φB D top hD j δφ hδφ).toSymLift.quotComplex ≅ D :=
  Hom.isoOfComponents (fun _ ↦ Iso.refl _) (fun i k _ ↦ by
    simp only [Iso.refl_hom, KaroubiFiltration.SymLift.quotComplex_d, KaroubiFiltration.RelLift.toSymLift, KaroubiFiltration.RelLift.ofQuot_d]
    erw [id_comp, comp_id, map_liftQuotHom])

theorem exists_relLift (B : ChainComplex A ℤ) (φB : Compression.dualComplex A.inv N B ⟶ B)
    (D : ChainComplex F.quot ℤ) (top : ℤ) (hD : ∀ i k, top < i → D.d i k = 0)
    (j : F.projF.mapC B ⟶ D) (δφ : Homotopy (Compression.dualHom F.quot.inv N j ≫ F.projF.mapDual φB ≫ j) 0)
    (hδφ : LTheory.IsSymmHomotopy F.quot.inv N δφ) :
    ∃ (D'' : ChainComplex A ℤ) (j'' : B ⟶ D'')
      (δφ'' : Homotopy (Compression.dualHom A.inv N j'' ≫ φB ≫ j'') 0) (e : F.projF.mapC D'' ≅ D),
      LTheory.IsSymmHomotopy A.inv N δφ'' ∧ F.projF.mapH j'' ≫ e.hom = j ∧
      (∀ r r', (Compression.dualHom F.quot.inv N e.hom).f r ≫ F.proj.F.map (δφ''.hom r r') ≫ e.hom.f r' =
        δφ.hom r r') ∧
      (∀ i k, D.d i k = 0 → D''.d i k = 0) ∧ (∀ r, j.f r = 0 → j''.f r = 0) ∧
      ∀ r r', δφ.hom r r' = 0 → δφ.hom (N - r') (N - r) = 0 → δφ''.hom r r' = 0 := by
  have hs : LTheory.transposeHomFamily F.quot.inv N δφ.hom = δφ.hom := by
    rw [← transposeHomotopy_hom]; exact hδφ
  obtain ⟨c⟩ := (KaroubiFiltration.RelLift.ofQuot F N B φB D top hD j δφ hδφ).nonempty_cascade
  refine ⟨c.complex, c.jHom, c.relHomotopy φB fun _ ↦ rfl,
    c.toSymCascade.quotIso ≪≫ KaroubiFiltration.RelLift.ofQuotIso B φB D top hD j δφ hδφ, ?_, ?_, ?_,
    fun i k h ↦ c.toSymCascade.complex_d_eq_zero (F.liftQuotHom_zero h), fun r h ↦ ?_,
    fun r r' h₁ h₂ ↦ ?_⟩
  · unfold LTheory.IsSymmHomotopy
    erw [transposeHomotopy_hom, KaroubiFiltration.RelLift.Cascade.relHomotopy_hom]
    exact c.relH_symm (liftFamily_symm δφ.hom δφ.zero).symm
  · ext r
    change F.proj.F.map (c.jHom.f r) ≫ c.toSymCascade.quotIso.hom.f r ≫
        (KaroubiFiltration.RelLift.ofQuotIso B φB D top hD j δφ hδφ).hom.f r = j.f r
    erw [← assoc, c.quot_jHom r]
    simp only [KaroubiFiltration.RelLift.ofQuot_j, KaroubiFiltration.RelLift.ofQuotIso, Hom.isoOfComponents_hom_f, Iso.refl_hom]
    erw [comp_id]
    exact F.map_liftQuotHom _
  · intro r r'
    have := c.quot_relH r r'
    simp only [Iso.trans_hom, dualHom_comp, comp_f, assoc, KaroubiFiltration.RelLift.ofQuotIso,
      Hom.isoOfComponents_hom_f, Iso.refl_hom, dualHom_f] at this ⊢
    erw [F.quot.inv.star_id, id_comp, comp_id, this]
    exact map_liftFamily δφ.hom hs r r'
  · simp [F.liftQuotHom_zero h] <;> exact zero_comp
  · erw [KaroubiFiltration.RelLift.Cascade.relHomotopy_hom]
    simp [KaroubiFiltration.RelLift.Cascade.relH, liftFamily_eq_zero δφ.hom h₁ h₂] <;>
      erw [zero_comp, comp_zero]

end KaroubiFiltration

namespace KaroubiFiltration

variable {A : LTheory.InvCat} {F : LTheory.KaroubiFiltration A} {N : ℤ} (L : F.QuotPoincare N)

private structure QuotPair where
  D : ChainComplex A ℤ
  pD : D ⟶ D
  pD_idem : pD ≫ pD = pD
  support : LTheory.SupportedIn pD 0 (N + 1)
  j : L.C ⟶ D
  j_kar : L.p ≫ j ≫ pD = j
  δφ : Homotopy (Compression.dualHom A.inv N j ≫ L.φ ≫ j) 0
  δφ_kar : ∀ r r', (Compression.dualHom A.inv N pD).f r ≫ δφ.hom r r' ≫ pD.f r' = δφ.hom r r'
  symm : LTheory.IsSymmHomotopy A.inv N δφ
  poincare : LTheory.IsKarEquiv (Compression.dualHom F.quot.inv (N + 1) (LTheory.coneMap (F.projF.mapH L.p) (F.projF.mapH pD)
    (comm_of_kar L.toQuot.p_idem (by rw [← Functor.map_comp, pD_idem])
      (by simp only [← Functor.map_comp, j_kar])))) (F.projF.mapH pD)
    (LTheory.relDuality (F.projF.mapRel δφ))

protected def QuotPair.toQuot {L : F.QuotPoincare N} (X : F.QuotPair L) : LTheory.SymPair F.quot.inv N where
  bd := L.toQuot
  D := F.projF.mapC X.D
  pD := F.projF.mapH X.pD
  pD_idem := by rw [← Functor.map_comp, X.pD_idem]
  support r hr := by
    show F.proj.F.map (X.pD.f r) = 0
    rw [X.support r hr, Functor.map_zero]
  j := F.projF.mapH X.j
  j_kar := by simp only [KaroubiFiltration.QuotPoincare.toQuot_p, ← Functor.map_comp, X.j_kar]
  δφ := F.projF.mapRel X.δφ
  δφ_kar r r' := by
    rw [LTheory.InvFunctor.mapRel_hom]
    change F.quot.inv.star (F.proj.F.map (X.pD.f (N - r))) ≫ F.proj.F.map (X.δφ.hom r r') ≫
        F.proj.F.map (X.pD.f r') = F.proj.F.map (X.δφ.hom r r')
    rw [← F.proj.map_star, ← F.proj.F.map_comp, ← F.proj.F.map_comp]
    exact congrArg F.proj.F.map (X.δφ_kar r r')
  symm := by
    have e : (F.projF.mapRel X.δφ).hom = fun r r' ↦ F.proj.F.map (X.δφ.hom r r') :=
      funext₂ fun _ _ ↦ LTheory.InvFunctor.mapRel_hom _ _ _ _
    have hs := X.symm
    rw [LTheory.IsSymmHomotopy, transposeHomotopy_hom] at hs ⊢
    rw [e, F.projF.transposeHomFamily_map, hs]
  poincare := X.poincare

@[simp] lemma QuotPair.toQuot_D : ∀ {A : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} {N : ℤ} {L : F.QuotPoincare N} (X : HSFormal.LTheory.KaroubiFiltration.QuotPair L), X.toQuot.D = F.projF.mapC X.D := by intros; rfl
@[simp] lemma QuotPair.toQuot_bd : ∀ {A : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} {N : ℤ} {L : F.QuotPoincare N} (X : HSFormal.LTheory.KaroubiFiltration.QuotPair L), X.toQuot.bd = L.toQuot := by intros; rfl
@[simp] lemma QuotPair.toQuot_j : ∀ {A : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} {N : ℤ} {L : F.QuotPoincare N} (X : HSFormal.LTheory.KaroubiFiltration.QuotPair L), X.toQuot.j = F.projF.mapH X.j := by intros; rfl
@[simp] lemma QuotPair.toQuot_pD : ∀ {A : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} {N : ℤ} {L : F.QuotPoincare N} (X : HSFormal.LTheory.KaroubiFiltration.QuotPair L), X.toQuot.pD = F.projF.mapH X.pD := by intros; rfl
@[simp] lemma QuotPair.toQuot_δφ : ∀ {A : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} {N : ℤ} {L : F.QuotPoincare N} (X : HSFormal.LTheory.KaroubiFiltration.QuotPair L), X.toQuot.δφ = F.projF.mapRel X.δφ := by intros; rfl
theorem exists_quotPair (hL : ∀ r, 0 ≤ r → r ≤ N → L.p.f r = 𝟙 _) (Y : LTheory.SymPair F.quot.inv N)
    (hY : Y.bd = L.toQuot) (hpD : ∀ r, 0 ≤ r → r ≤ N + 1 → Y.pD.f r = 𝟙 _) :
    ∃ X : F.QuotPair L, (∀ r, 0 ≤ r → r ≤ N + 1 → X.pD.f r = 𝟙 _) ∧
      ∃ (f : X.toQuot.D ⟶ Y.D) (g : Y.D ⟶ X.toQuot.D), f ≫ g = X.toQuot.pD ∧ g ≫ f = Y.pD ∧
        X.toQuot.pD ≫ f ≫ Y.pD = f ∧
        X.toQuot.j ≫ f = eqToHom (congrArg LTheory.SymPoincare.C hY.symm) ≫ Y.j ∧
        ∀ r r', (Compression.dualHom F.quot.inv N f).f r ≫ X.toQuot.δφ.hom r r' ≫ f.f r' = Y.δφ.hom r r' := by
  obtain ⟨bd, D, pD, pD_idem, support, j, j_kar, δφ, δφ_kar, symm, poincare⟩ := Y
  dsimp only at hY hpD ⊢
  subst hY
  have hp0 : ∀ r, ¬ (0 ≤ r ∧ r ≤ N + 1) → pD.f r = 0 := fun r h ↦ support r (by omega)
  have hjp : j ≫ pD = j := by
    conv_lhs => rw [← j_kar]
    rw [assoc, assoc, pD_idem, j_kar]
  
  let δφ' : Homotopy (Compression.dualHom F.quot.inv N (j ≫ LiftComplex.karTruncTo pD pD_idem) ≫ F.projF.mapDual L.φ ≫
      (j ≫ LiftComplex.karTruncTo pD pD_idem)) 0 :=
    LTheory.homotopyCongr ((δφ.compRight (LiftComplex.karTruncTo pD pD_idem)).compLeft
      (Compression.dualHom F.quot.inv N (LiftComplex.karTruncTo pD pD_idem))) (by rw [dualHom_comp]; simp only [assoc])
      (by simp)
  have hδ : ∀ r r', δφ'.hom r r' = δφ.hom r r' := fun r r' ↦ δφ_kar r r'
  have hδ' : ∀ a b, (¬ (0 ≤ N - a ∧ N - a ≤ N + 1) ∨ ¬ (0 ≤ b ∧ b ≤ N + 1)) →
      δφ'.hom a b = 0 := fun a b h ↦ by
    change (Compression.dualHom F.quot.inv N pD).f a ≫ δφ.hom a b ≫ pD.f b = 0
    rcases h with h | h
    · rw [dualHom_f, hp0 _ h, Compression.StrictInvolution.star_zero, zero_comp]
    · rw [hp0 _ h, comp_zero, comp_zero]
  have hsymm' : LTheory.IsSymmHomotopy F.quot.inv N δφ' := by
    rw [LTheory.IsSymmHomotopy, transposeHomotopy_hom] at symm ⊢
    rw [show δφ'.hom = δφ.hom from funext₂ hδ]
    exact symm
  obtain ⟨D'', j'', δφ'', e, hsym, hj, hconj, hdd, hj0, hH0⟩ := F.exists_relLift L.C L.φ
    (LiftComplex.karTrunc pD pD_idem) (N + 1) (fun i k h ↦ by rw [karTrunc_d, hp0 i (by omega), zero_comp])
    (j ≫ LiftComplex.karTruncTo pD pD_idem) δφ' hsymm'
  have hd'' : ∀ i k, ¬ (0 ≤ i ∧ i ≤ N + 1 ∧ 0 ≤ k ∧ k ≤ N + 1) → D''.d i k = 0 :=
    fun i k h ↦ hdd i k (by
      rw [karTrunc_d]
      by_cases hi : 0 ≤ i ∧ i ≤ N + 1
      · rw [pD.comm, hp0 k (by omega), comp_zero]
      · rw [hp0 i hi, zero_comp])
  set τ := LiftComplex.degTrunc D'' 0 (N + 1) hd''
  have hjr : ∀ r, ¬ (0 ≤ r ∧ r ≤ N) → j''.f r = 0 := fun r h ↦ hj0 r (by
    have := congrArg (fun x ↦ x.f r) j_kar
    simp only [comp_f] at this
    rw [comp_f, ← this]
    change (F.proj.F.map (L.p.f r) ≫ _) ≫ _ = 0
    rw [L.support r (by omega), Functor.map_zero]
    erw [zero_comp, zero_comp])
  have hHr : ∀ r r', (¬ (0 ≤ N - r ∧ N - r ≤ N + 1) ∨ ¬ (0 ≤ r' ∧ r' ≤ N + 1)) →
      δφ''.hom r r' = 0 := fun r r' h ↦ hH0 r r' (hδ' r r' h) (hδ' _ _ (by omega))
  have hτ : ∀ r, F.proj.F.map (τ.f r) = if 0 ≤ r ∧ r ≤ N + 1 then 𝟙 _ else 0 := fun r ↦ by
    by_cases h : 0 ≤ r ∧ r ≤ N + 1
    · rw [degTrunc_f_of_mem hd'' h, if_pos h, CategoryTheory.Functor.map_id]
    · rw [degTrunc_f_of_not_mem hd'' h, if_neg h, Functor.map_zero]
  have hjk : L.p ≫ j'' ≫ τ = j'' := by
    ext r
    simp only [comp_f]
    by_cases h : 0 ≤ r ∧ r ≤ N
    · rw [hL r h.1 h.2, degTrunc_f_of_mem hd'' ⟨h.1, by omega⟩, id_comp, comp_id]
    · rw [L.support r (by omega), zero_comp, hjr r h]
  have hfg : (e.hom ≫ LiftComplex.karTruncFrom pD pD_idem) ≫ LiftComplex.karTruncTo pD pD_idem ≫ e.inv =
      F.projF.mapH τ := by
    ext r
    simp only [comp_f, karTruncFrom_f, karTruncTo_f, LTheory.InvFunctor.mapH,
      Functor.mapHomologicalComplex_map_f, hτ]
    split_ifs with h
    · rw [hpD r h.1 h.2]; erw [comp_id, id_comp]; exact iso_hom_inv_f e r
    · rw [hp0 r h]; simp; rfl
  have hgf : (LiftComplex.karTruncTo pD pD_idem ≫ e.inv) ≫ e.hom ≫ LiftComplex.karTruncFrom pD pD_idem = pD := by
    ext r; simp
  have hfk : F.projF.mapH τ ≫ (e.hom ≫ LiftComplex.karTruncFrom pD pD_idem) ≫ pD =
      e.hom ≫ LiftComplex.karTruncFrom pD pD_idem := by
    ext r
    simp only [comp_f, karTruncFrom_f, LTheory.InvFunctor.mapH, Functor.mapHomologicalComplex_map_f, hτ,
      assoc, f_idem pD pD_idem]
    split_ifs with h
    · erw [id_comp]
    · rw [hp0 r h]; simp; erw [zero_comp]
  have hj' : F.projF.mapH j'' ≫ e.hom ≫ LiftComplex.karTruncFrom pD pD_idem = j := by
    rw [← assoc, hj, assoc, karTruncTo_comp_from, hjp]
  have hconj' : ∀ r r', (Compression.dualHom F.quot.inv N (e.hom ≫ LiftComplex.karTruncFrom pD pD_idem)).f r ≫
      F.proj.F.map (δφ''.hom r r') ≫ (e.hom ≫ LiftComplex.karTruncFrom pD pD_idem).f r' = δφ.hom r r' := by
    intro r r'
    rw [dualHom_comp, comp_f, comp_f]
    let d0 : (Compression.dualComplex F.quot.inv N (F.projF.mapC D'')).X r ⟶ (F.projF.mapC D'').X r' :=
      F.proj.F.map (δφ''.hom r r')
    have hc : (Compression.dualHom F.quot.inv N e.hom).f r ≫ d0 ≫ e.hom.f r' = δφ'.hom r r' := hconj r r'
    change ((Compression.dualHom F.quot.inv N (LiftComplex.karTruncFrom pD pD_idem)).f r ≫
        (Compression.dualHom F.quot.inv N e.hom).f r) ≫ d0 ≫ e.hom.f r' ≫ (LiftComplex.karTruncFrom pD pD_idem).f r' = _
    have hstep : (Compression.dualHom F.quot.inv N (LiftComplex.karTruncFrom pD pD_idem)).f r ≫
        ((Compression.dualHom F.quot.inv N e.hom).f r ≫ d0 ≫ e.hom.f r') ≫
        (LiftComplex.karTruncFrom pD pD_idem).f r' = δφ.hom r r' := by
      rw [hc, hδ]
      exact δφ_kar r r'
    simpa only [assoc] using hstep
  let X : F.QuotPair L :=
    { D := D''
      pD := τ
      pD_idem := degTrunc_idem hd''
      support := supportedIn_degTrunc hd''
      j := j''
      j_kar := hjk
      δφ := δφ''
      δφ_kar := fun r r' ↦ by
        by_cases h : (0 ≤ N - r ∧ N - r ≤ N + 1) ∧ (0 ≤ r' ∧ r' ≤ N + 1)
        · rw [dualHom_f, degTrunc_f_of_mem hd'' h.1, degTrunc_f_of_mem hd'' h.2]
          erw [A.inv.star_id]
          rw [id_comp, comp_id]
        · rw [hHr r r' (by tauto)]; simp
      symm := hsym
      poincare := isKarEquiv_relDuality_of_strict L.toQuot.p_idem pD_idem
        (by rw [← Functor.map_comp, degTrunc_idem hd'']) j_kar
        (by simp only [KaroubiFiltration.QuotPoincare.toQuot_p, ← Functor.map_comp, hjk]) δφ (F.projF.mapRel δφ'')
        L.toQuot.dualHom_p_comp_φ _ _ hfg hgf hfk hj' (fun r r' ↦ by
          have h₁ : (Compression.dualHom F.quot.inv N e.inv).f r ≫ (Compression.dualHom F.quot.inv N e.hom).f r = 𝟙 _ := by
            rw [← comp_f, ← dualHom_comp, e.hom_inv_id, dualHom_id, id_f]
          have hk : ∀ {Z} (x : D.X r' ⟶ Z), (Compression.dualHom F.quot.inv N (LiftComplex.karTruncTo pD pD_idem)).f r ≫
              δφ.hom r r' ≫ (LiftComplex.karTruncTo pD pD_idem).f r' ≫ x = δφ.hom r r' ≫ x :=
            fun x ↦ (reassoc_of% (δφ_kar r r')) x
          rw [LTheory.InvFunctor.mapRel_hom, dualHom_comp, comp_f, comp_f]
          simp only [assoc]
          rw [hk, ← hδ, ← hconj r r']
          simp only [assoc]
          rw [reassoc_of% h₁]
          have h2 : e.hom.f r' ≫ e.inv.f r' = 𝟙 _ := iso_hom_inv_f e r'
          erw [assoc, h2, comp_id]) poincare }
  refine ⟨X, fun r h h' ↦ degTrunc_f_of_mem hd'' ⟨h, h'⟩, e.hom ≫ LiftComplex.karTruncFrom pD pD_idem,
    LiftComplex.karTruncTo pD pD_idem ≫ e.inv, hfg, hgf, hfk, ?_, fun r r' ↦ ?_⟩
  · rw [eqToHom_refl, id_comp]; exact hj'
  · rw [QuotPair.toQuot_δφ, LTheory.InvFunctor.mapRel_hom]; exact hconj' r r'

end KaroubiFiltration

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.LineComplex
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression
  homotopyCofiber

noncomputable section

section ConeHomotopy

variable {V : Type*} [Category V] [Preadditive V] [HasBinaryBiproducts V]
  {K L K' L' : ChainComplex V ℤ} {a : K ⟶ L} {b : K' ⟶ L'}
  {m m' : K ⟶ K'} {n n' : L ⟶ L'} (h : m ≫ b = a ≫ n) (h' : m' ≫ b = a ≫ n')

protected def coneMapHomotopy (Hm : Homotopy m m') (Hn : Homotopy n n')
    (hc : ∀ i k, Hm.hom i k ≫ b.f k = a.f i ≫ Hn.hom i k) :
    Homotopy (LTheory.coneMap m n h) (LTheory.coneMap m' n' h') where
  hom i i' := if hi : (ComplexShape.down ℤ).Rel i' i then
      -(fstX a i (i - 1) (by simp) ≫ Hm.hom (i - 1) i ≫ inlX b i i' hi) +
        sndX a i ≫ Hn.hom i i' ≫ inrX b i'
    else 0
  zero i i' hi := dif_neg hi
  comm i := by
    have h₁ : (ComplexShape.down ℤ).Rel i (i - 1) := by simp
    have h₂ : (ComplexShape.down ℤ).Rel (i - 1) (i - 1 - 1) := by simp
    have h₃ : (ComplexShape.down ℤ).Rel (i + 1) i := by simp
    rw [dNext_eq _ h₁, prevD_eq _ h₃, dif_pos h₁, dif_pos h₃]
    have em := Hm.comm (i - 1)
    have en := Hn.comm i
    rw [dNext_eq _ h₂, prevD_eq _ h₁] at em
    rw [dNext_eq _ h₁, prevD_eq _ h₃] at en
    apply ext_from_X a (i - 1) i h₁
    · apply ext_to_X b i (i - 1) h₁
      · simp only [homotopyCofiber_d, inlX_coneMap_f_assoc, coneMap_f_fstX, add_comp, assoc,
          comp_add, inlX_d_assoc a i (i - 1) (i - 1 - 1) h₁ h₂, neg_comp, inlX_fstX_assoc,
          inlX_sndX_assoc, zero_comp, add_zero, inrX_fstX_assoc, neg_add_rev, neg_neg, comp_neg,
          d_fstX b (i + 1) i (i - 1) h₃ h₁, inlX_fstX, inrX_d_assoc, comp_zero, neg_zero,
          zero_add]
        rw [em]
        simp only [comp_id, inrX_sndX_assoc, inrX_fstX, comp_zero, add_zero]
      · simp only [homotopyCofiber_d, inlX_coneMap_f_assoc, coneMap_f_sndX, add_comp, assoc,
          comp_add, inlX_d_assoc a i (i - 1) (i - 1 - 1) h₁ h₂, neg_comp, inlX_fstX_assoc,
          inlX_sndX_assoc, zero_comp, add_zero, inrX_fstX_assoc, comp_neg,
          d_sndX b (i + 1) i h₃, inlX_sndX, inrX_d_assoc, inrX_sndX_assoc, comp_zero,
          neg_zero, zero_add, inrX_sndX, inlX_fstX, comp_id]
        rw [hc, add_neg_cancel]
    · apply ext_to_X b i (i - 1) h₁
      · simp only [homotopyCofiber_d, inrX_coneMap_f_assoc, coneMap_f_fstX, add_comp, assoc,
          comp_add, inrX_d_assoc, inrX_fstX_assoc, zero_comp, neg_comp, inrX_sndX_assoc,
          comp_neg, d_fstX b (i + 1) i (i - 1) h₃ h₁, inrX_fstX, comp_zero, neg_zero,
          zero_add, add_zero]
      · simp only [homotopyCofiber_d, inrX_coneMap_f_assoc, coneMap_f_sndX, add_comp, assoc,
          comp_add, inrX_d_assoc, inrX_fstX_assoc, zero_comp, neg_comp, inrX_sndX_assoc,
          comp_neg, d_sndX b (i + 1) i h₃, inrX_sndX, comp_zero, neg_zero, zero_add, add_zero,
          comp_id, inrX_fstX]
        exact en

end ConeHomotopy

lemma coneMap_congr {V : Type*} [Category V] [Preadditive V] [HasBinaryBiproducts V]
    {K L K' L' : ChainComplex V ℤ} {a : K ⟶ L} {b : K' ⟶ L'} {m m' : K ⟶ K'} {n n' : L ⟶ L'}
    (h : m ≫ b = a ≫ n) (hm : m = m') (hn : n = n') :
    LTheory.coneMap m n h = LTheory.coneMap m' n' (hm ▸ hn ▸ h) := by
  subst hm hn; rfl

lemma negOnePow_sub_one' (r : ℤ) : (r - 1).negOnePow = -r.negOnePow := by
  rw [show r = r - 1 + 1 by ring, Int.negOnePow_succ]; simp

@[simp]
lemma units_smul_units_smul_self {V : Type*} [Category V] [Preadditive V] {X Y : V} (u : ℤˣ)
    (f : X ⟶ Y) : u • u • f = f := by
  rw [smul_smul, Int.units_mul_self, one_smul]

lemma XIsoOfEq_comp_star_d {V : Type*} [Category V] [Preadditive V] (J : Compression.StrictInvolution V)
    (K : ChainComplex V ℤ) (a : ℤ) {b b' : ℤ} (h : b = b') :
    (K.XIsoOfEq h).hom ≫ J.star (K.d a b') = J.star (K.d a b) := by
  subst h; simp

lemma XIsoOfEq_comp_star_d_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] (J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V) (K : ChainComplex.{_lu1, _lu0, 0} V ℤ) (a : ℤ) {b b' : ℤ} (h : Eq.{1} b b') {Z : V} (h_1 : Quiver.Hom.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} K a) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (CategoryTheory.Iso.hom.{_lu1, _lu0} (HomologicalComplex.XIsoOfEq.{_lu1, _lu0, 0} K h)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.d.{_lu1, _lu0, 0} K a b')) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.d.{_lu1, _lu0, 0} K a b)) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.XIsoOfEq_comp_star_d.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma star_XIsoOfEq_hom {V : Type*} [Category V] [Preadditive V] (J : Compression.StrictInvolution V)
    (K : ChainComplex V ℤ) {a b : ℤ} (h : a = b) : J.star (K.XIsoOfEq h).hom = (K.XIsoOfEq h).inv := by
  subst h; simp

@[simp]
lemma star_XIsoOfEq_inv {V : Type*} [Category V] [Preadditive V] (J : Compression.StrictInvolution V)
    (K : ChainComplex V ℤ) {a b : ℤ} (h : a = b) : J.star (K.XIsoOfEq h).inv = (K.XIsoOfEq h).hom := by
  subst h; simp

lemma XIsoOfEq_inv_eq {V : Type*} [Category V] [Preadditive V]
    (K : ChainComplex V ℤ) {a b : ℤ} (h : a = b) : (K.XIsoOfEq h).inv = (K.XIsoOfEq h.symm).hom := by
  subst h; simp

section ConeIdx

variable {V : Type*} [Category V] [Preadditive V] [HasBinaryBiproducts V]
  {K L' : ChainComplex V ℤ} (φ : K ⟶ L')

@[simp]
lemma inlX_fstX' {i k k' : ℤ} (h : (ComplexShape.down ℤ).Rel i k)
    (h' : (ComplexShape.down ℤ).Rel i k') :
    inlX φ k i h ≫ fstX φ i k' h' =
      (K.XIsoOfEq (by simp only [ComplexShape.down_Rel] at h h'; omega)).hom := by
  obtain rfl : k' = k := by simp only [ComplexShape.down_Rel] at h h'; omega
  simp

@[simp] lemma inlX_fstX'_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {K L' : ChainComplex.{_lu1, _lu0, 0} V ℤ} (φ : Quiver.Hom.{_lu1, max _lu0 _lu1} K L') {i k k' : ℤ} (h : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) i k) (h' : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) i k') {Z : V} (h_1 : Quiver.Hom.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} K k') Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HomologicalComplex.homotopyCofiber.inlX.{_lu1, _lu0, 0} φ k i h) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HomologicalComplex.homotopyCofiber.fstX.{_lu1, _lu0, 0} φ i k' h') h_1)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (CategoryTheory.Iso.hom.{_lu1, _lu0} (HomologicalComplex.XIsoOfEq.{_lu1, _lu0, 0} K (Decidable.byContradiction fun (a : ¬Eq.{1} k k') => HSFormal.LTheory.inlX_fstX'._proof_1 (Eq.mp.{0} (ComplexShape.down_Rel.{0} ℤ i k) h) (Eq.mp.{0} (ComplexShape.down_Rel.{0} ℤ i k') h') a))) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.inlX_fstX'.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma inlX_d'' {i j : ℤ} (hij : (ComplexShape.down ℤ).Rel i j) :
    inlX φ j i hij ≫ homotopyCofiber.d φ i j =
      -K.d j (j - 1) ≫ inlX φ (j - 1) j (by simp) + φ.f j ≫ inrX φ j :=
  inlX_d φ i j (j - 1) hij (by simp)

lemma inlX_d''_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {K L' : ChainComplex.{_lu1, _lu0, 0} V ℤ} (φ : Quiver.Hom.{_lu1, max _lu0 _lu1} K L') {i j : ℤ} (hij : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) i j) {Z : V} (h : Quiver.Hom.{_lu1, _lu0} (HomologicalComplex.homotopyCofiber.X.{_lu1, _lu0, 0} φ j) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HomologicalComplex.homotopyCofiber.inlX.{_lu1, _lu0, 0} φ j i hij) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HomologicalComplex.homotopyCofiber.d.{_lu1, _lu0, 0} φ i j) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HAdd.hAdd.{_lu1, _lu1, _lu1} (Neg.neg.{_lu1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HomologicalComplex.d.{_lu1, _lu0, 0} K j (HSub.hSub.{0, 0, 0} j 1)) (HomologicalComplex.homotopyCofiber.inlX.{_lu1, _lu0, 0} φ (HSub.hSub.{0, 0, 0} j 1) j (of_eq_true (Eq.trans.{1} (ComplexShape.down_Rel.{0} ℤ j (HSub.hSub.{0, 0, 0} j 1)) (Eq.trans.{1} (congrFun'.{1, 1} (congrArg.{1, 1} Eq.{1} (sub_add_cancel.{0} j 1)) j) (eq_self.{1} j))))))) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} φ j) (HomologicalComplex.homotopyCofiber.inrX.{_lu1, _lu0, 0} φ j))) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.inlX_d''.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
variable (J : Compression.StrictInvolution V)

lemma star_fstX_star_d {i i' k : ℤ} (hi : (ComplexShape.down ℤ).Rel i i')
    (hk : (ComplexShape.down ℤ).Rel i' k) :
    J.star (fstX φ i' k hk) ≫ J.star (homotopyCofiber.d φ i i') =
      -(J.star (K.d i' k) ≫ J.star (fstX φ i i' hi)) := by
  rw [← J.star_comp, d_fstX φ i i' k hi hk, J.star_neg, J.star_comp]

lemma star_fstX_star_d_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {K L' : ChainComplex.{_lu1, _lu0, 0} V ℤ} (φ : Quiver.Hom.{_lu1, max _lu0 _lu1} K L') (J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V) {i i' k : ℤ} (hi : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) i i') (hk : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) i' k) {Z : V} (h : Quiver.Hom.{_lu1, _lu0} (HomologicalComplex.homotopyCofiber.X.{_lu1, _lu0, 0} φ i) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.homotopyCofiber.fstX.{_lu1, _lu0, 0} φ i' k hk)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.homotopyCofiber.d.{_lu1, _lu0, 0} φ i i')) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (Neg.neg.{_lu1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.d.{_lu1, _lu0, 0} K i' k)) (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.homotopyCofiber.fstX.{_lu1, _lu0, 0} φ i i' hi)))) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.star_fstX_star_d.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_sndX_star_d {i i' : ℤ} (hi : (ComplexShape.down ℤ).Rel i i') :
    J.star (sndX φ i') ≫ J.star (homotopyCofiber.d φ i i') =
      J.star (φ.f i') ≫ J.star (fstX φ i i' hi) + J.star (L'.d i i') ≫ J.star (sndX φ i) := by
  rw [← J.star_comp, d_sndX φ i i' hi, J.star_add, J.star_comp, J.star_comp]

lemma star_sndX_star_d_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {K L' : ChainComplex.{_lu1, _lu0, 0} V ℤ} (φ : Quiver.Hom.{_lu1, max _lu0 _lu1} K L') (J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V) {i i' : ℤ} (hi : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) i i') {Z : V} (h : Quiver.Hom.{_lu1, _lu0} (HomologicalComplex.homotopyCofiber.X.{_lu1, _lu0, 0} φ i) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.homotopyCofiber.sndX.{_lu1, _lu0, 0} φ i')) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.homotopyCofiber.d.{_lu1, _lu0, 0} φ i i')) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HAdd.hAdd.{_lu1, _lu1, _lu1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} φ i')) (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.homotopyCofiber.fstX.{_lu1, _lu0, 0} φ i i' hi))) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.d.{_lu1, _lu0, 0} L' i i')) (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.homotopyCofiber.sndX.{_lu1, _lu0, 0} φ i)))) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.star_sndX_star_d.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma ext_to_star {i k : ℤ} (h : (ComplexShape.down ℤ).Rel i k) {Z : V}
    {f g : Z ⟶ (homotopyCofiber φ).X i}
    (h₁ : f ≫ J.star (inlX φ k i h) = g ≫ J.star (inlX φ k i h))
    (h₂ : f ≫ J.star (inrX φ i) = g ≫ J.star (inrX φ i)) : f = g := by
  have e (x : Z ⟶ (homotopyCofiber φ).X i) : x = x ≫ J.star (inlX φ k i h) ≫
      J.star (fstX φ i k h) + x ≫ J.star (inrX φ i) ≫ J.star (sndX φ i) := by
    rw [← J.star_comp, ← J.star_comp, ← comp_add, ← J.star_add, ← LTheory.cone.id_X]
    simp
  rw [e f, e g, reassoc_of% h₁, reassoc_of% h₂]

end ConeIdx

section ConeEqToHom

variable {V : Type*} [Category V] [Preadditive V] [HasBinaryBiproducts V]
  {K L' : ChainComplex V ℤ} (φ : K ⟶ L')

lemma inrX_eqToHom' {i i' : ℤ} (h : i = i') :
    inrX φ i ≫ eqToHom (congrArg (homotopyCofiber φ).X h) = (L'.XIsoOfEq h).hom ≫ inrX φ i' := by
  subst h; simp

lemma inrX_eqToHom'_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {K L' : ChainComplex.{_lu1, _lu0, 0} V ℤ} (φ : Quiver.Hom.{_lu1, max _lu0 _lu1} K L') {i i' : ℤ} (h : Eq.{1} i i') {Z : V} (h_1 : Quiver.Hom.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} (HomologicalComplex.homotopyCofiber.{_lu1, _lu0, 0} φ) i') Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HomologicalComplex.homotopyCofiber.inrX.{_lu1, _lu0, 0} φ i) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (CategoryTheory.eqToHom.{_lu1, _lu0} (congrArg.{1, _lu0 + 1} (HomologicalComplex.X.{_lu1, _lu0, 0} (HomologicalComplex.homotopyCofiber.{_lu1, _lu0, 0} φ)) h)) h_1)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (CategoryTheory.Iso.hom.{_lu1, _lu0} (HomologicalComplex.XIsoOfEq.{_lu1, _lu0, 0} L' h)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HomologicalComplex.homotopyCofiber.inrX.{_lu1, _lu0, 0} φ i') h_1)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.inrX_eqToHom'.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma inlX_eqToHom' {k i i' : ℤ} (hk : (ComplexShape.down ℤ).Rel i k) (h : i = i') :
    inlX φ k i hk ≫ eqToHom (congrArg (homotopyCofiber φ).X h) =
      (K.XIsoOfEq (show k = i' - 1 by simp only [ComplexShape.down_Rel] at hk; omega)).hom ≫
        inlX φ (i' - 1) i' (by simp) := by
  subst h
  obtain rfl : k = i - 1 := by simp only [ComplexShape.down_Rel] at hk; omega
  simp

lemma inlX_eqToHom'_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {K L' : ChainComplex.{_lu1, _lu0, 0} V ℤ} (φ : Quiver.Hom.{_lu1, max _lu0 _lu1} K L') {k i i' : ℤ} (hk : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) i k) (h : Eq.{1} i i') {Z : V} (h_1 : Quiver.Hom.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} (HomologicalComplex.homotopyCofiber.{_lu1, _lu0, 0} φ) i') Z),
  Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HomologicalComplex.homotopyCofiber.inlX.{_lu1, _lu0, 0} φ k i hk) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (CategoryTheory.eqToHom.{_lu1, _lu0} (congrArg.{1, _lu0 + 1} (HomologicalComplex.X.{_lu1, _lu0, 0} (HomologicalComplex.homotopyCofiber.{_lu1, _lu0, 0} φ)) h)) h_1))
    (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0}
      (CategoryTheory.Iso.hom.{_lu1, _lu0}
        (HomologicalComplex.XIsoOfEq.{_lu1, _lu0, 0} K
          (have this := Decidable.byContradiction fun (a : ¬Eq.{1} k (HSub.hSub.{0, 0, 0} i' 1)) => HSFormal.LTheory.inlX_eqToHom'._proof_1 h (Eq.mp.{0} (ComplexShape.down_Rel.{0} ℤ i k) hk) a;
          this)))
      (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HomologicalComplex.homotopyCofiber.inlX.{_lu1, _lu0, 0} φ (HSub.hSub.{0, 0, 0} i' 1) i' (of_eq_true (Eq.trans.{1} (ComplexShape.down_Rel.{0} ℤ i' (HSub.hSub.{0, 0, 0} i' 1)) (Eq.trans.{1} (congrFun'.{1, 1} (congrArg.{1, 1} Eq.{1} (sub_add_cancel.{0} i' 1)) i') (eq_self.{1} i'))))) h_1)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.inlX_eqToHom'.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
end ConeEqToHom

protected structure LineData (A B : LTheory.InvCat) where
  
  Δ : A ⟶ B
  
  s : LTheory.InvCat.UnitaryIso Δ Δ

namespace LineData

variable {A B : LTheory.InvCat} (L : LTheory.LineData A B)

@[simp]
lemma s_hom_inv (X : A) : L.s.iso.hom.app X ≫ L.s.iso.inv.app X = 𝟙 _ :=
  L.s.iso.hom_inv_id_app X

@[simp] lemma s_hom_inv_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) (X : A.carrier) {Z : B.carrier} (h : L.Δ.F.obj X ⟶ Z), CategoryTheory.CategoryStruct.comp (L.s.iso.hom.app X) (CategoryTheory.CategoryStruct.comp (L.s.iso.inv.app X) h) = h := by
  intro _p0 _p1 _p2 _p3 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.s_hom_inv _p0 _p1 _p2 _p3) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma s_inv_hom (X : A) : L.s.iso.inv.app X ≫ L.s.iso.hom.app X = 𝟙 _ :=
  L.s.iso.inv_hom_id_app X

@[simp] lemma s_inv_hom_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) (X : A.carrier) {Z : B.carrier} (h : L.Δ.F.obj X ⟶ Z), CategoryTheory.CategoryStruct.comp (L.s.iso.inv.app X) (CategoryTheory.CategoryStruct.comp (L.s.iso.hom.app X) h) = h := by
  intro _p0 _p1 _p2 _p3 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.s_inv_hom _p0 _p1 _p2 _p3) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma s_hom_nat {X Y : A} (f : X ⟶ Y) :
    L.Δ.F.map f ≫ L.s.iso.hom.app Y = L.s.iso.hom.app X ≫ L.Δ.F.map f :=
  L.s.iso.hom.naturality f

@[simp]
lemma s_inv_nat {X Y : A} (f : X ⟶ Y) :
    L.Δ.F.map f ≫ L.s.iso.inv.app Y = L.s.iso.inv.app X ≫ L.Δ.F.map f :=
  L.s.iso.inv.naturality f

@[simp]
lemma star_s_hom (X : A) : B.inv.star (L.s.iso.hom.app X) = L.s.iso.inv.app X :=
  L.s.star_hom X

@[simp]
lemma star_s_inv (X : A) : B.inv.star (L.s.iso.inv.app X) = L.s.iso.hom.app X :=
  L.s.star_inv X

protected def g (C : ChainComplex A ℤ) : L.Δ.mapC C ⟶ L.Δ.mapC C where
  f i := L.s.iso.hom.app (C.X i) - 𝟙 _
  comm' i j _ := by
    change (L.s.iso.hom.app (C.X i) - 𝟙 (L.Δ.F.obj (C.X i))) ≫ L.Δ.F.map (C.d i j) =
      L.Δ.F.map (C.d i j) ≫ (L.s.iso.hom.app (C.X j) - 𝟙 (L.Δ.F.obj (C.X j)))
    simp [sub_comp, comp_sub]

@[simp] lemma g_f (C : ChainComplex A ℤ) (i : ℤ) :
    (L.g C).f i = L.s.iso.hom.app (C.X i) - 𝟙 _ := rfl

protected abbrev cx (C : ChainComplex A ℤ) : ChainComplex B ℤ := LTheory.cone (L.g C)

lemma mapH_comp_g {C D : ChainComplex A ℤ} (f : C ⟶ D) :
    L.Δ.mapH f ≫ L.g D = L.g C ≫ L.Δ.mapH f := by
  ext i
  change L.Δ.F.map (f.f i) ≫ (L.s.iso.hom.app (D.X i) - 𝟙 (L.Δ.F.obj (D.X i))) =
    (L.s.iso.hom.app (C.X i) - 𝟙 (L.Δ.F.obj (C.X i))) ≫ L.Δ.F.map (f.f i)
  simp [sub_comp, comp_sub]

protected def map {C D : ChainComplex A ℤ} (f : C ⟶ D) : L.cx C ⟶ L.cx D :=
  LTheory.coneMap (L.Δ.mapH f) (L.Δ.mapH f) (L.mapH_comp_g f)

variable {L}

@[simp]
lemma inlX_map {C D : ChainComplex A ℤ} (f : C ⟶ D) (i k : ℤ)
    (hk : (ComplexShape.down ℤ).Rel i k) :
    inlX (L.g C) k i hk ≫ (L.map f).f i = L.Δ.F.map (f.f k) ≫ inlX (L.g D) k i hk :=
  inlX_coneMap_f _ i k hk

@[simp] lemma inlX_map_assoc : ∀ {A B : HSFormal.LTheory.InvCat} {L : HSFormal.LTheory.LineData A B} {C D : ChainComplex A.carrier ℤ} (f : C ⟶ D) (i k : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) {Z : B.carrier} (h : (L.cx D).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (HomologicalComplex.homotopyCofiber.inlX (L.g C) k i hk) (CategoryTheory.CategoryStruct.comp ((L.map f).f i) h) = CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.comp (L.Δ.F.map (f.f k)) (HomologicalComplex.homotopyCofiber.inlX (L.g D) k i hk)) h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.inlX_map _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma inrX_map {C D : ChainComplex A ℤ} (f : C ⟶ D) (i : ℤ) :
    inrX (L.g C) i ≫ (L.map f).f i = L.Δ.F.map (f.f i) ≫ inrX (L.g D) i :=
  inrX_coneMap_f _ i

@[simp] lemma inrX_map_assoc : ∀ {A B : HSFormal.LTheory.InvCat} {L : HSFormal.LTheory.LineData A B} {C D : ChainComplex A.carrier ℤ} (f : C ⟶ D) (i : ℤ) {Z : B.carrier} (h : (L.cx D).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (HomologicalComplex.homotopyCofiber.inrX (L.g C) i) (CategoryTheory.CategoryStruct.comp ((L.map f).f i) h) = CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.comp (L.Δ.F.map (f.f i)) (HomologicalComplex.homotopyCofiber.inrX (L.g D) i)) h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.inrX_map _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma map_fstX {C D : ChainComplex A ℤ} (f : C ⟶ D) (i k : ℤ)
    (hk : (ComplexShape.down ℤ).Rel i k) :
    (L.map f).f i ≫ fstX (L.g D) i k hk = fstX (L.g C) i k hk ≫ L.Δ.F.map (f.f k) :=
  coneMap_f_fstX _ i k hk

@[simp]
lemma map_sndX {C D : ChainComplex A ℤ} (f : C ⟶ D) (i : ℤ) :
    (L.map f).f i ≫ sndX (L.g D) i = sndX (L.g C) i ≫ L.Δ.F.map (f.f i) :=
  coneMap_f_sndX _ i

variable (L)

@[simp]
lemma map_comp {C D E : ChainComplex A ℤ} (f : C ⟶ D) (f' : D ⟶ E) :
    L.map (f ≫ f') = L.map f ≫ L.map f' := by
  rw [LineData.map, LineData.map, LineData.map, coneMap_comp]
  exact coneMap_congr _ (Functor.map_comp _ _ _) (Functor.map_comp _ _ _)

@[simp] lemma map_comp_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C D E : ChainComplex A.carrier ℤ} (f : C ⟶ D) (f' : D ⟶ E) {Z : ChainComplex B.carrier ℤ} (h : L.cx E ⟶ Z), CategoryTheory.CategoryStruct.comp (L.map (CategoryTheory.CategoryStruct.comp f f')) h = CategoryTheory.CategoryStruct.comp (L.map f) (CategoryTheory.CategoryStruct.comp (L.map f') h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.map_comp _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma map_id (C : ChainComplex A ℤ) : L.map (𝟙 C) = 𝟙 _ := by
  rw [LineData.map, coneMap_congr _ ((L.Δ.F.mapHomologicalComplex _).map_id C)
    ((L.Δ.F.mapHomologicalComplex _).map_id C)]
  exact coneMap_id _

@[simp]
lemma map_add {C D : ChainComplex A ℤ} (f f' : C ⟶ D) :
    L.map (f + f') = L.map f + L.map f' := by
  rw [LineData.map, LineData.map, LineData.map, ← coneMap_add]
  exact coneMap_congr _ (Functor.map_add _) (Functor.map_add _)

@[simp]
lemma map_zero (C D : ChainComplex A ℤ) : L.map (0 : C ⟶ D) = 0 := by
  rw [LineData.map, ← coneMap_zero]
  exact coneMap_congr _ (Functor.map_zero _ _ _) (Functor.map_zero _ _ _)

@[simp]
lemma map_neg {C D : ChainComplex A ℤ} (f : C ⟶ D) : L.map (-f) = -L.map f := by
  rw [eq_neg_iff_add_eq_zero, ← map_add, neg_add_cancel, map_zero]

protected def htpy {C D : ChainComplex A ℤ} {f f' : C ⟶ D} (H : Homotopy f f') :
    Homotopy (L.map f) (L.map f') :=
  LTheory.coneMapHomotopy _ _ (L.Δ.F.mapHomotopy H) (L.Δ.F.mapHomotopy H) fun i k ↦ by
    change L.Δ.F.map (H.hom i k) ≫ (L.s.iso.hom.app (D.X k) - 𝟙 (L.Δ.F.obj (D.X k))) =
      (L.s.iso.hom.app (C.X i) - 𝟙 (L.Δ.F.obj (C.X i))) ≫ L.Δ.F.map (H.hom i k)
    simp [sub_comp, comp_sub]

lemma s_hom_XIsoOfEq (C : ChainComplex A ℤ) {a b : ℤ} (h : a = b) :
    L.s.iso.hom.app (C.X a) ≫ ((L.Δ.mapC C).XIsoOfEq h).hom =
      ((L.Δ.mapC C).XIsoOfEq h).hom ≫ L.s.iso.hom.app (C.X b) := by
  subst h; simp only [XIsoOfEq_rfl, Iso.refl_hom]; erw [comp_id, id_comp]

lemma s_inv_XIsoOfEq (C : ChainComplex A ℤ) {a b : ℤ} (h : a = b) :
    L.s.iso.inv.app (C.X a) ≫ ((L.Δ.mapC C).XIsoOfEq h).hom =
      ((L.Δ.mapC C).XIsoOfEq h).hom ≫ L.s.iso.inv.app (C.X b) := by
  subst h; simp only [XIsoOfEq_rfl, Iso.refl_hom]; erw [comp_id, id_comp]

lemma s_hom_XIsoOfEq_inv (C : ChainComplex A ℤ) {a b : ℤ} (h : b = a) :
    L.s.iso.hom.app (C.X a) ≫ ((L.Δ.mapC C).XIsoOfEq h).inv =
      ((L.Δ.mapC C).XIsoOfEq h).inv ≫ L.s.iso.hom.app (C.X b) := by
  subst h; simp only [XIsoOfEq_rfl, Iso.refl_inv]; erw [comp_id, id_comp]

lemma s_inv_XIsoOfEq_inv (C : ChainComplex A ℤ) {a b : ℤ} (h : b = a) :
    L.s.iso.inv.app (C.X a) ≫ ((L.Δ.mapC C).XIsoOfEq h).inv =
      ((L.Δ.mapC C).XIsoOfEq h).inv ≫ L.s.iso.inv.app (C.X b) := by
  subst h; simp only [XIsoOfEq_rfl, Iso.refl_inv]; erw [comp_id, id_comp]

lemma s_hom_map {X Y : A} (f : X ⟶ Y) :
    L.s.iso.hom.app X ≫ L.Δ.F.map f = L.Δ.F.map f ≫ L.s.iso.hom.app Y :=
  (L.s.iso.hom.naturality f).symm

lemma s_inv_map {X Y : A} (f : X ⟶ Y) :
    L.s.iso.inv.app X ≫ L.Δ.F.map f = L.Δ.F.map f ≫ L.s.iso.inv.app Y :=
  (L.s.iso.inv.naturality f).symm

lemma s_hom_star_map {X Y : A} (f : X ⟶ Y) :
    L.s.iso.hom.app Y ≫ B.inv.star (L.Δ.F.map f) = B.inv.star (L.Δ.F.map f) ≫ L.s.iso.hom.app X := by
  rw [← L.Δ.map_star]; exact (L.s.iso.hom.naturality _).symm

lemma s_inv_star_map {X Y : A} (f : X ⟶ Y) :
    L.s.iso.inv.app Y ≫ B.inv.star (L.Δ.F.map f) = B.inv.star (L.Δ.F.map f) ≫ L.s.iso.inv.app X := by
  rw [← L.Δ.map_star]; exact (L.s.iso.inv.naturality _).symm

lemma XIsoOfEq_map {C D : ChainComplex A ℤ} (f : C ⟶ D) {a b : ℤ} (h : a = b) :
    ((L.Δ.mapC C).XIsoOfEq h).hom ≫ L.Δ.F.map (f.f b) =
      L.Δ.F.map (f.f a) ≫ ((L.Δ.mapC D).XIsoOfEq h).hom := by
  subst h; simp only [XIsoOfEq_rfl, Iso.refl_hom]; erw [id_comp, comp_id]

lemma XIsoOfEq_star_map {C D : ChainComplex A ℤ} (f : C ⟶ D) {a b : ℤ} (h : a = b) :
    ((L.Δ.mapC D).XIsoOfEq h).hom ≫ B.inv.star (L.Δ.F.map (f.f b)) =
      B.inv.star (L.Δ.F.map (f.f a)) ≫ ((L.Δ.mapC C).XIsoOfEq h).hom := by
  subst h; simp only [XIsoOfEq_rfl, Iso.refl_hom]; erw [id_comp, comp_id]; rfl

lemma XIsoOfEq_inv_star_map {C D : ChainComplex A ℤ} (f : C ⟶ D) {a b : ℤ} (h : b = a) :
    ((L.Δ.mapC D).XIsoOfEq h).inv ≫ B.inv.star (L.Δ.F.map (f.f b)) =
      B.inv.star (L.Δ.F.map (f.f a)) ≫ ((L.Δ.mapC C).XIsoOfEq h).inv := by
  subst h; simp only [XIsoOfEq_rfl, Iso.refl_inv]; erw [id_comp, comp_id]; rfl

lemma XIsoOfEq_inv_map {C D : ChainComplex A ℤ} (f : C ⟶ D) {a b : ℤ} (h : b = a) :
    ((L.Δ.mapC C).XIsoOfEq h).inv ≫ L.Δ.F.map (f.f b) =
      L.Δ.F.map (f.f a) ≫ ((L.Δ.mapC D).XIsoOfEq h).inv := by
  subst h; simp only [XIsoOfEq_rfl, Iso.refl_inv]; erw [id_comp, comp_id]

variable {L} in
lemma star_fstX_star_map {C D : ChainComplex A ℤ} (f : C ⟶ D) {i k : ℤ}
    (hk : (ComplexShape.down ℤ).Rel i k) :
    B.inv.star (fstX (L.g D) i k hk) ≫ B.inv.star ((L.map f).f i) =
      B.inv.star (L.Δ.F.map (f.f k)) ≫ B.inv.star (fstX (L.g C) i k hk) := by
  erw [← B.inv.star_comp, map_fstX, B.inv.star_comp]; rfl

variable {L} in
lemma star_sndX_star_map {C D : ChainComplex A ℤ} (f : C ⟶ D) (i : ℤ) :
    B.inv.star (sndX (L.g D) i) ≫ B.inv.star ((L.map f).f i) =
      B.inv.star (L.Δ.F.map (f.f i)) ≫ B.inv.star (sndX (L.g C) i) := by
  erw [← B.inv.star_comp, map_sndX, B.inv.star_comp]; rfl

lemma XIsoOfEq_map_fam {C D : ChainComplex A ℤ} (F : ∀ i j, C.X i ⟶ D.X j) {a a' : ℤ}
    (h : a = a') (b : ℤ) :
    ((L.Δ.mapC C).XIsoOfEq h).hom ≫ L.Δ.F.map (F a' b) = L.Δ.F.map (F a b) := by
  subst h; simp only [XIsoOfEq_rfl, Iso.refl_hom]; erw [id_comp]

lemma map_fam_XIsoOfEq {C D : ChainComplex A ℤ} (F : ∀ i j, C.X i ⟶ D.X j) (a : ℤ) {b b' : ℤ}
    (h : b = b') :
    L.Δ.F.map (F a b) ≫ ((L.Δ.mapC D).XIsoOfEq h).hom = L.Δ.F.map (F a b') := by
  subst h; simp only [XIsoOfEq_rfl, Iso.refl_hom]; erw [comp_id]

lemma XIsoOfEq_star_map_fam {C D : ChainComplex A ℤ} (F : ∀ i j, C.X i ⟶ D.X j) {b b' : ℤ}
    (h : b = b') (a : ℤ) :
    ((L.Δ.mapC D).XIsoOfEq h).hom ≫ B.inv.star (L.Δ.F.map (F a b')) =
      B.inv.star (L.Δ.F.map (F a b)) := by
  subst h; simp only [XIsoOfEq_rfl, Iso.refl_hom]; erw [id_comp]; rfl

lemma star_map_fam_XIsoOfEq {C D : ChainComplex A ℤ} (F : ∀ i j, C.X i ⟶ D.X j) (b : ℤ)
    {a a' : ℤ} (h : a = a') :
    B.inv.star (L.Δ.F.map (F a b)) ≫ ((L.Δ.mapC C).XIsoOfEq h).hom =
      B.inv.star (L.Δ.F.map (F a' b)) := by
  subst h; simp only [XIsoOfEq_rfl, Iso.refl_hom]; erw [comp_id]

lemma mapC_dual_XIsoOfEq {M : ℤ} (C : ChainComplex A ℤ) {a b : ℤ} (h : a = b) :
    (L.Δ.mapC (Compression.dualComplex A.inv M C)).XIsoOfEq h =
      (L.Δ.mapC C).XIsoOfEq (show M - a = M - b by omega) := by
  subst h; rfl

lemma map_eqToHom_X (C : ChainComplex A ℤ) {a b : ℤ} (h : a = b) :
    L.Δ.F.map (eqToHom (congrArg C.X h)) = ((L.Δ.mapC C).XIsoOfEq h).hom := by
  subst h; simp; rfl

lemma mapC_dual_d (M : ℤ) (C : ChainComplex A ℤ) (r r' : ℤ) :
    (L.Δ.mapC (Compression.dualComplex A.inv M C)).d r r' =
      r.negOnePow • B.inv.star ((L.Δ.mapC C).d (M - r') (M - r)) := by
  change L.Δ.F.map (r.negOnePow • A.inv.star (C.d (M - r') (M - r))) =
    r.negOnePow • B.inv.star (L.Δ.F.map (C.d (M - r') (M - r)))
  rw [Units.smul_def, Functor.map_zsmul, ← Units.smul_def, L.Δ.map_star]

lemma s_hom_star_d (C : ChainComplex A ℤ) (a b : ℤ) :
    L.s.iso.hom.app (C.X b) ≫ B.inv.star ((L.Δ.mapC C).d a b) =
      B.inv.star ((L.Δ.mapC C).d a b) ≫ L.s.iso.hom.app (C.X a) := by
  change L.s.iso.hom.app (C.X b) ≫ B.inv.star (L.Δ.F.map (C.d a b)) =
    B.inv.star (L.Δ.F.map (C.d a b)) ≫ L.s.iso.hom.app (C.X a)
  rw [← L.Δ.map_star]
  exact (L.s.iso.hom.naturality _).symm

lemma s_inv_star_d (C : ChainComplex A ℤ) (a b : ℤ) :
    L.s.iso.inv.app (C.X b) ≫ B.inv.star ((L.Δ.mapC C).d a b) =
      B.inv.star ((L.Δ.mapC C).d a b) ≫ L.s.iso.inv.app (C.X a) := by
  change L.s.iso.inv.app (C.X b) ≫ B.inv.star (L.Δ.F.map (C.d a b)) =
    B.inv.star (L.Δ.F.map (C.d a b)) ≫ L.s.iso.inv.app (C.X a)
  rw [← L.Δ.map_star]
  exact (L.s.iso.inv.naturality _).symm

variable (a b : ℚ)

protected abbrev cf (X : A) : L.Δ.F.obj X ⟶ L.Δ.F.obj X := a • 𝟙 _ + b • L.s.iso.hom.app X

protected abbrev cf' (X : A) : L.Δ.F.obj X ⟶ L.Δ.F.obj X := a • L.s.iso.inv.app X + b • 𝟙 _

protected def sHomC (C : ChainComplex A ℤ) (r : ℤ) : (L.Δ.mapC C).X r ⟶ (L.Δ.mapC C).X r :=
  L.s.iso.hom.app (C.X r)

protected def sInvC (C : ChainComplex A ℤ) (r : ℤ) : (L.Δ.mapC C).X r ⟶ (L.Δ.mapC C).X r :=
  L.s.iso.inv.app (C.X r)

lemma sHomC_inv (C : ChainComplex A ℤ) (r : ℤ) :
    L.sHomC C r ≫ L.sInvC C r = 𝟙 ((L.Δ.mapC C).X r) := by
  change L.s.iso.hom.app (C.X r) ≫ L.s.iso.inv.app (C.X r) = 𝟙 (L.Δ.F.obj (C.X r))
  exact L.s.iso.hom_inv_id_app (C.X r)

lemma sHomC_inv_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) (C : ChainComplex A.carrier ℤ) (r : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC L.Δ C).X r ⟶ Z), CategoryTheory.CategoryStruct.comp (L.sHomC C r) (CategoryTheory.CategoryStruct.comp (L.sInvC C r) h) = h := by
  intro _p0 _p1 _p2 _p3 _p4 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.sHomC_inv _p0 _p1 _p2 _p3 _p4) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma sInvC_hom (C : ChainComplex A ℤ) (r : ℤ) :
    L.sInvC C r ≫ L.sHomC C r = 𝟙 ((L.Δ.mapC C).X r) := by
  change L.s.iso.inv.app (C.X r) ≫ L.s.iso.hom.app (C.X r) = 𝟙 (L.Δ.F.obj (C.X r))
  exact L.s.iso.inv_hom_id_app (C.X r)

lemma sInvC_hom_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) (C : ChainComplex A.carrier ℤ) (r : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC L.Δ C).X r ⟶ Z), CategoryTheory.CategoryStruct.comp (L.sInvC C r) (CategoryTheory.CategoryStruct.comp (L.sHomC C r) h) = h := by
  intro _p0 _p1 _p2 _p3 _p4 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.sInvC_hom _p0 _p1 _p2 _p3 _p4) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_sHomC (C : ChainComplex A ℤ) (r : ℤ) :
    B.inv.star (L.sHomC C r) = L.sInvC C r := L.s.star_hom (C.X r)

lemma star_sInvC (C : ChainComplex A ℤ) (r : ℤ) :
    B.inv.star (L.sInvC C r) = L.sHomC C r := L.s.star_inv (C.X r)

lemma sHomC_XIsoOfEq (C : ChainComplex A ℤ) {a b : ℤ} (h : a = b) :
    L.sHomC C a ≫ ((L.Δ.mapC C).XIsoOfEq h).hom =
      ((L.Δ.mapC C).XIsoOfEq h).hom ≫ L.sHomC C b := by
  subst h; simp

lemma sHomC_XIsoOfEq_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) (C : ChainComplex A.carrier ℤ) {a b : ℤ} (h : a = b) {Z : B.carrier} (h_1 : (HSFormal.LTheory.InvFunctor.mapC L.Δ C).X b ⟶ Z), CategoryTheory.CategoryStruct.comp (L.sHomC C a) (CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC L.Δ C) h).hom h_1) = CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC L.Δ C) h).hom (CategoryTheory.CategoryStruct.comp (L.sHomC C b) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.sHomC_XIsoOfEq _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma sInvC_XIsoOfEq (C : ChainComplex A ℤ) {a b : ℤ} (h : a = b) :
    L.sInvC C a ≫ ((L.Δ.mapC C).XIsoOfEq h).hom =
      ((L.Δ.mapC C).XIsoOfEq h).hom ≫ L.sInvC C b := by
  subst h; simp

lemma sInvC_XIsoOfEq_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) (C : ChainComplex A.carrier ℤ) {a b : ℤ} (h : a = b) {Z : B.carrier} (h_1 : (HSFormal.LTheory.InvFunctor.mapC L.Δ C).X b ⟶ Z), CategoryTheory.CategoryStruct.comp (L.sInvC C a) (CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC L.Δ C) h).hom h_1) = CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC L.Δ C) h).hom (CategoryTheory.CategoryStruct.comp (L.sInvC C b) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.sInvC_XIsoOfEq _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma sHomC_XIsoOfEq_inv (C : ChainComplex A ℤ) {a b : ℤ} (h : b = a) :
    L.sHomC C a ≫ ((L.Δ.mapC C).XIsoOfEq h).inv =
      ((L.Δ.mapC C).XIsoOfEq h).inv ≫ L.sHomC C b := by
  subst h; simp

lemma sHomC_XIsoOfEq_inv_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) (C : ChainComplex A.carrier ℤ) {a b : ℤ} (h : b = a) {Z : B.carrier} (h_1 : (HSFormal.LTheory.InvFunctor.mapC L.Δ C).X b ⟶ Z), CategoryTheory.CategoryStruct.comp (L.sHomC C a) (CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC L.Δ C) h).inv h_1) = CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC L.Δ C) h).inv (CategoryTheory.CategoryStruct.comp (L.sHomC C b) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.sHomC_XIsoOfEq_inv _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma sInvC_XIsoOfEq_inv (C : ChainComplex A ℤ) {a b : ℤ} (h : b = a) :
    L.sInvC C a ≫ ((L.Δ.mapC C).XIsoOfEq h).inv =
      ((L.Δ.mapC C).XIsoOfEq h).inv ≫ L.sInvC C b := by
  subst h; simp

lemma sInvC_XIsoOfEq_inv_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) (C : ChainComplex A.carrier ℤ) {a b : ℤ} (h : b = a) {Z : B.carrier} (h_1 : (HSFormal.LTheory.InvFunctor.mapC L.Δ C).X b ⟶ Z), CategoryTheory.CategoryStruct.comp (L.sInvC C a) (CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC L.Δ C) h).inv h_1) = CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC L.Δ C) h).inv (CategoryTheory.CategoryStruct.comp (L.sInvC C b) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.sInvC_XIsoOfEq_inv _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma sHomC_star_d (C : ChainComplex A ℤ) (a b : ℤ) :
    L.sHomC C b ≫ B.inv.star ((L.Δ.mapC C).d a b) =
      B.inv.star ((L.Δ.mapC C).d a b) ≫ L.sHomC C a :=
  L.s_hom_star_d C a b

lemma sHomC_star_d_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) (C : ChainComplex A.carrier ℤ) (a b : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC L.Δ C).X a ⟶ Z), CategoryTheory.CategoryStruct.comp (L.sHomC C b) (CategoryTheory.CategoryStruct.comp (B.inv.star ((HSFormal.LTheory.InvFunctor.mapC L.Δ C).d a b)) h) = CategoryTheory.CategoryStruct.comp (B.inv.star ((HSFormal.LTheory.InvFunctor.mapC L.Δ C).d a b)) (CategoryTheory.CategoryStruct.comp (L.sHomC C a) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.sHomC_star_d _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma sInvC_star_d (C : ChainComplex A ℤ) (a b : ℤ) :
    L.sInvC C b ≫ B.inv.star ((L.Δ.mapC C).d a b) =
      B.inv.star ((L.Δ.mapC C).d a b) ≫ L.sInvC C a :=
  L.s_inv_star_d C a b

lemma sInvC_star_d_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) (C : ChainComplex A.carrier ℤ) (a b : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC L.Δ C).X a ⟶ Z), CategoryTheory.CategoryStruct.comp (L.sInvC C b) (CategoryTheory.CategoryStruct.comp (B.inv.star ((HSFormal.LTheory.InvFunctor.mapC L.Δ C).d a b)) h) = CategoryTheory.CategoryStruct.comp (B.inv.star ((HSFormal.LTheory.InvFunctor.mapC L.Δ C).d a b)) (CategoryTheory.CategoryStruct.comp (L.sInvC C a) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.sInvC_star_d _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma g_fC (C : ChainComplex A ℤ) (i : ℤ) :
    (L.g C).f i = L.sHomC C i - 𝟙 ((L.Δ.mapC C).X i) := rfl

protected def dualXIso (M : ℤ) (C : ChainComplex A ℤ) (r : ℤ) :
    (L.Δ.mapC C).X (M - r) ≅ (L.Δ.mapC (Compression.dualComplex A.inv M C)).X r where
  hom := 𝟙 (L.Δ.F.obj (C.X (M - r)))
  inv := 𝟙 (L.Δ.F.obj (C.X (M - r)))
  hom_inv_id := by change 𝟙 _ ≫ 𝟙 _ = 𝟙 _; exact id_comp _
  inv_hom_id := by change 𝟙 _ ≫ 𝟙 _ = 𝟙 _; exact id_comp _

lemma dualXIso_hom_sHomC (M : ℤ) (C : ChainComplex A ℤ) (r : ℤ) :
    (L.dualXIso M C r).hom ≫ L.sHomC (Compression.dualComplex A.inv M C) r =
      L.sHomC C (M - r) ≫ (L.dualXIso M C r).hom := by
  change 𝟙 _ ≫ L.s.iso.hom.app (C.X (M - r)) = L.s.iso.hom.app (C.X (M - r)) ≫ 𝟙 _
  rw [id_comp, comp_id]

lemma dualXIso_hom_sHomC_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) (M : ℤ) (C : ChainComplex A.carrier ℤ) (r : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC L.Δ (HSFormal.Compression.dualComplex A.inv M C)).X r ⟶ Z), CategoryTheory.CategoryStruct.comp (L.dualXIso M C r).hom (CategoryTheory.CategoryStruct.comp (L.sHomC (HSFormal.Compression.dualComplex A.inv M C) r) h) = CategoryTheory.CategoryStruct.comp (L.sHomC C (M - r)) (CategoryTheory.CategoryStruct.comp (L.dualXIso M C r).hom h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.dualXIso_hom_sHomC _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma dualXIso_hom_sInvC (M : ℤ) (C : ChainComplex A ℤ) (r : ℤ) :
    (L.dualXIso M C r).hom ≫ L.sInvC (Compression.dualComplex A.inv M C) r =
      L.sInvC C (M - r) ≫ (L.dualXIso M C r).hom := by
  change 𝟙 _ ≫ L.s.iso.inv.app (C.X (M - r)) = L.s.iso.inv.app (C.X (M - r)) ≫ 𝟙 _
  rw [id_comp, comp_id]

lemma dualXIso_hom_sInvC_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) (M : ℤ) (C : ChainComplex A.carrier ℤ) (r : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC L.Δ (HSFormal.Compression.dualComplex A.inv M C)).X r ⟶ Z), CategoryTheory.CategoryStruct.comp (L.dualXIso M C r).hom (CategoryTheory.CategoryStruct.comp (L.sInvC (HSFormal.Compression.dualComplex A.inv M C) r) h) = CategoryTheory.CategoryStruct.comp (L.sInvC C (M - r)) (CategoryTheory.CategoryStruct.comp (L.dualXIso M C r).hom h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.dualXIso_hom_sInvC _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma sHomC_dualXIso_inv (M : ℤ) (C : ChainComplex A ℤ) (r : ℤ) :
    L.sHomC (Compression.dualComplex A.inv M C) r ≫ (L.dualXIso M C r).inv =
      (L.dualXIso M C r).inv ≫ L.sHomC C (M - r) := by
  change L.s.iso.hom.app (C.X (M - r)) ≫ 𝟙 _ = 𝟙 _ ≫ L.s.iso.hom.app (C.X (M - r))
  rw [id_comp, comp_id]

lemma sHomC_dualXIso_inv_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) (M : ℤ) (C : ChainComplex A.carrier ℤ) (r : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC L.Δ C).X (M - r) ⟶ Z), CategoryTheory.CategoryStruct.comp (L.sHomC (HSFormal.Compression.dualComplex A.inv M C) r) (CategoryTheory.CategoryStruct.comp (L.dualXIso M C r).inv h) = CategoryTheory.CategoryStruct.comp (L.dualXIso M C r).inv (CategoryTheory.CategoryStruct.comp (L.sHomC C (M - r)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.sHomC_dualXIso_inv _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma sInvC_dualXIso_inv (M : ℤ) (C : ChainComplex A ℤ) (r : ℤ) :
    L.sInvC (Compression.dualComplex A.inv M C) r ≫ (L.dualXIso M C r).inv =
      (L.dualXIso M C r).inv ≫ L.sInvC C (M - r) := by
  change L.s.iso.inv.app (C.X (M - r)) ≫ 𝟙 _ = 𝟙 _ ≫ L.s.iso.inv.app (C.X (M - r))
  rw [id_comp, comp_id]

lemma sInvC_dualXIso_inv_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) (M : ℤ) (C : ChainComplex A.carrier ℤ) (r : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC L.Δ C).X (M - r) ⟶ Z), CategoryTheory.CategoryStruct.comp (L.sInvC (HSFormal.Compression.dualComplex A.inv M C) r) (CategoryTheory.CategoryStruct.comp (L.dualXIso M C r).inv h) = CategoryTheory.CategoryStruct.comp (L.dualXIso M C r).inv (CategoryTheory.CategoryStruct.comp (L.sInvC C (M - r)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.sInvC_dualXIso_inv _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma dualXIso_hom_d (M : ℤ) (C : ChainComplex A ℤ) (r r' : ℤ) :
    (L.dualXIso M C r).hom ≫ (L.Δ.mapC (Compression.dualComplex A.inv M C)).d r r' =
      (r.negOnePow • B.inv.star ((L.Δ.mapC C).d (M - r') (M - r))) ≫ (L.dualXIso M C r').hom := by
  change 𝟙 _ ≫ L.Δ.F.map (r.negOnePow • A.inv.star (C.d (M - r') (M - r))) =
    (r.negOnePow • B.inv.star (L.Δ.F.map (C.d (M - r') (M - r)))) ≫ 𝟙 _
  rw [id_comp, comp_id, Units.smul_def, Functor.map_zsmul, ← Units.smul_def, L.Δ.map_star]

lemma dualXIso_hom_d_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) (M : ℤ) (C : ChainComplex A.carrier ℤ) (r r' : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC L.Δ (HSFormal.Compression.dualComplex A.inv M C)).X r' ⟶ Z), CategoryTheory.CategoryStruct.comp (L.dualXIso M C r).hom (CategoryTheory.CategoryStruct.comp ((HSFormal.LTheory.InvFunctor.mapC L.Δ (HSFormal.Compression.dualComplex A.inv M C)).d r r') h) = CategoryTheory.CategoryStruct.comp (r.negOnePow • B.inv.star ((HSFormal.LTheory.InvFunctor.mapC L.Δ C).d (M - r') (M - r))) (CategoryTheory.CategoryStruct.comp (L.dualXIso M C r').hom h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.dualXIso_hom_d _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma dualXIso_hom_mapH_dual (M : ℤ) {C D : ChainComplex A ℤ} (f : C ⟶ D) (r : ℤ) :
    (L.dualXIso M D r).hom ≫ (L.Δ.mapH (Compression.dualHom A.inv M f)).f r =
      B.inv.star ((L.Δ.mapH f).f (M - r)) ≫ (L.dualXIso M C r).hom := by
  change 𝟙 _ ≫ L.Δ.F.map (A.inv.star (f.f (M - r))) =
    B.inv.star (L.Δ.F.map (f.f (M - r))) ≫ 𝟙 _
  rw [id_comp, comp_id, L.Δ.map_star]

lemma dualXIso_hom_mapH_dual_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) (M : ℤ) {C D : ChainComplex A.carrier ℤ} (f : C ⟶ D) (r : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC L.Δ (HSFormal.Compression.dualComplex A.inv M C)).X r ⟶ Z), CategoryTheory.CategoryStruct.comp (L.dualXIso M D r).hom (CategoryTheory.CategoryStruct.comp ((HSFormal.LTheory.InvFunctor.mapH L.Δ (HSFormal.Compression.dualHom A.inv M f)).f r) h) = CategoryTheory.CategoryStruct.comp (B.inv.star ((HSFormal.LTheory.InvFunctor.mapH L.Δ f).f (M - r))) (CategoryTheory.CategoryStruct.comp (L.dualXIso M C r).hom h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.dualXIso_hom_mapH_dual _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma dualXIso_hom_bidual (M : ℤ) (C : ChainComplex A ℤ) (r : ℤ) :
    (L.dualXIso M (Compression.dualComplex A.inv M C) r).hom ≫ (L.Δ.mapH (LTheory.bidual A.inv M C).hom).f r =
      (r * (M - r)).negOnePow • ((L.dualXIso M C (M - r)).inv ≫
        ((L.Δ.mapC C).XIsoOfEq (show M - (M - r) = r by omega)).hom) := by
  change 𝟙 _ ≫ L.Δ.F.map ((r * (M - r)).negOnePow • eqToHom (congrArg C.X (by omega))) =
    (r * (M - r)).negOnePow • (𝟙 _ ≫ ((L.Δ.mapC C).XIsoOfEq (show M - (M - r) = r by omega)).hom)
  rw [id_comp, id_comp, Units.smul_def, Functor.map_zsmul, ← Units.smul_def,
    map_eqToHom_X (h := show M - (M - r) = r by omega)]
  rfl

lemma dualXIso_hom_bidual_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) (M : ℤ) (C : ChainComplex A.carrier ℤ) (r : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC L.Δ C).X r ⟶ Z),
  CategoryTheory.CategoryStruct.comp (L.dualXIso M (HSFormal.Compression.dualComplex A.inv M C) r).hom (CategoryTheory.CategoryStruct.comp ((HSFormal.LTheory.InvFunctor.mapH L.Δ (HSFormal.LTheory.bidual A.inv M C).hom).f r) h) =
    CategoryTheory.CategoryStruct.comp
      ((r * (M - r)).negOnePow •
        CategoryTheory.CategoryStruct.comp (L.dualXIso M C (M - r)).inv
          (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC L.Δ C)
              (have this := Decidable.byContradiction fun (a : ¬M - (M - r) = r) => HSFormal.LTheory.LineData.dualXIso_hom_bidual._proof_1 M r a;
              this)).hom)
      h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.dualXIso_hom_bidual _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_dualXIso_hom (M : ℤ) (C : ChainComplex A ℤ) (r : ℤ) :
    B.inv.star (L.dualXIso M C r).hom = (L.dualXIso M C r).inv := by
  change B.inv.star (𝟙 (L.Δ.F.obj (C.X (M - r)))) = 𝟙 (L.Δ.F.obj (C.X (M - r)))
  exact B.inv.star_id _

lemma star_dualXIso_inv (M : ℤ) (C : ChainComplex A ℤ) (r : ℤ) :
    B.inv.star (L.dualXIso M C r).inv = (L.dualXIso M C r).hom := by
  change B.inv.star (𝟙 (L.Δ.F.obj (C.X (M - r)))) = 𝟙 (L.Δ.F.obj (C.X (M - r)))
  exact B.inv.star_id _

lemma XIsoOfEq_dualXIso_inv (M : ℤ) (C : ChainComplex A ℤ) {a b : ℤ} (h : a = b) :
    ((L.Δ.mapC (Compression.dualComplex A.inv M C)).XIsoOfEq h).hom ≫ (L.dualXIso M C b).inv =
      (L.dualXIso M C a).inv ≫ ((L.Δ.mapC C).XIsoOfEq (show M - a = M - b by omega)).hom := by
  subst h; simp only [XIsoOfEq_rfl, Iso.refl_hom, id_comp, comp_id]

lemma XIsoOfEq_dualXIso_inv_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) (M : ℤ) (C : ChainComplex A.carrier ℤ) {a b : ℤ} (h : a = b) {Z : B.carrier} (h_1 : (HSFormal.LTheory.InvFunctor.mapC L.Δ C).X (M - b) ⟶ Z),
  CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC L.Δ (HSFormal.Compression.dualComplex A.inv M C)) h).hom (CategoryTheory.CategoryStruct.comp (L.dualXIso M C b).inv h_1) =
    CategoryTheory.CategoryStruct.comp (L.dualXIso M C a).inv
      (CategoryTheory.CategoryStruct.comp
        (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC L.Δ C)
            (have this := Decidable.byContradiction fun (a_1 : ¬M - a = M - b) => HSFormal.LTheory.LineData.mapC_dual_XIsoOfEq._proof_1 h a_1;
            this)).hom
        h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.XIsoOfEq_dualXIso_inv _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_fstX_star_mapC {C D : ChainComplex A ℤ} (f : C ⟶ D) {i k : ℤ}
    (hk : (ComplexShape.down ℤ).Rel i k) :
    B.inv.star (fstX (L.g D) i k hk) ≫ B.inv.star ((L.map f).f i) =
      B.inv.star ((L.Δ.mapH f).f k) ≫ B.inv.star (fstX (L.g C) i k hk) :=
  L.star_fstX_star_map f hk

lemma star_fstX_star_mapC_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C D : ChainComplex A.carrier ℤ} (f : C ⟶ D) {i k : ℤ} (hk : (ComplexShape.down ℤ).Rel i k) {Z : B.carrier} (h : (L.cx C).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (B.inv.star (HomologicalComplex.homotopyCofiber.fstX (L.g D) i k hk)) (CategoryTheory.CategoryStruct.comp (B.inv.star ((L.map f).f i)) h) = CategoryTheory.CategoryStruct.comp (B.inv.star ((HSFormal.LTheory.InvFunctor.mapH L.Δ f).f k)) (CategoryTheory.CategoryStruct.comp (B.inv.star (HomologicalComplex.homotopyCofiber.fstX (L.g C) i k hk)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.star_fstX_star_mapC _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_sndX_star_mapC {C D : ChainComplex A ℤ} (f : C ⟶ D) (i : ℤ) :
    B.inv.star (sndX (L.g D) i) ≫ B.inv.star ((L.map f).f i) =
      B.inv.star ((L.Δ.mapH f).f i) ≫ B.inv.star (sndX (L.g C) i) :=
  L.star_sndX_star_map f i

lemma star_sndX_star_mapC_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C D : ChainComplex A.carrier ℤ} (f : C ⟶ D) (i : ℤ) {Z : B.carrier} (h : (L.cx C).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (B.inv.star (HomologicalComplex.homotopyCofiber.sndX (L.g D) i)) (CategoryTheory.CategoryStruct.comp (B.inv.star ((L.map f).f i)) h) = CategoryTheory.CategoryStruct.comp (B.inv.star ((HSFormal.LTheory.InvFunctor.mapH L.Δ f).f i)) (CategoryTheory.CategoryStruct.comp (B.inv.star (HomologicalComplex.homotopyCofiber.sndX (L.g C) i)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.star_sndX_star_mapC _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma mapC_fstX {C D : ChainComplex A ℤ} (f : C ⟶ D) {i k : ℤ}
    (hk : (ComplexShape.down ℤ).Rel i k) :
    (L.map f).f i ≫ fstX (L.g D) i k hk =
      fstX (L.g C) i k hk ≫ (L.Δ.mapH f).f k :=
  L.map_fstX f i k hk

lemma mapC_fstX_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C D : ChainComplex A.carrier ℤ} (f : C ⟶ D) {i k : ℤ} (hk : (ComplexShape.down ℤ).Rel i k) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC L.Δ D).X k ⟶ Z), CategoryTheory.CategoryStruct.comp ((L.map f).f i) (CategoryTheory.CategoryStruct.comp (HomologicalComplex.homotopyCofiber.fstX (L.g D) i k hk) h) = CategoryTheory.CategoryStruct.comp (HomologicalComplex.homotopyCofiber.fstX (L.g C) i k hk) (CategoryTheory.CategoryStruct.comp ((HSFormal.LTheory.InvFunctor.mapH L.Δ f).f k) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.mapC_fstX _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma mapC_sndX {C D : ChainComplex A ℤ} (f : C ⟶ D) (i : ℤ) :
    (L.map f).f i ≫ sndX (L.g D) i =
      sndX (L.g C) i ≫ (L.Δ.mapH f).f i :=
  L.map_sndX f i

lemma mapC_sndX_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C D : ChainComplex A.carrier ℤ} (f : C ⟶ D) (i : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC L.Δ D).X i ⟶ Z), CategoryTheory.CategoryStruct.comp ((L.map f).f i) (CategoryTheory.CategoryStruct.comp (HomologicalComplex.homotopyCofiber.sndX (L.g D) i) h) = CategoryTheory.CategoryStruct.comp (HomologicalComplex.homotopyCofiber.sndX (L.g C) i) (CategoryTheory.CategoryStruct.comp ((HSFormal.LTheory.InvFunctor.mapH L.Δ f).f i) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.mapC_sndX _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma sHomC_star_mapH {C D : ChainComplex A ℤ} (f : C ⟶ D) (i : ℤ) :
    B.inv.star ((L.Δ.mapH f).f i) ≫ L.sHomC C i =
      L.sHomC D i ≫ B.inv.star ((L.Δ.mapH f).f i) :=
  (L.s_hom_star_map (f.f i)).symm

lemma sHomC_star_mapH_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C D : ChainComplex A.carrier ℤ} (f : C ⟶ D) (i : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC L.Δ C).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (B.inv.star ((HSFormal.LTheory.InvFunctor.mapH L.Δ f).f i)) (CategoryTheory.CategoryStruct.comp (L.sHomC C i) h) = CategoryTheory.CategoryStruct.comp (L.sHomC D i) (CategoryTheory.CategoryStruct.comp (B.inv.star ((HSFormal.LTheory.InvFunctor.mapH L.Δ f).f i)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.sHomC_star_mapH _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma sInvC_star_mapH {C D : ChainComplex A ℤ} (f : C ⟶ D) (i : ℤ) :
    B.inv.star ((L.Δ.mapH f).f i) ≫ L.sInvC C i =
      L.sInvC D i ≫ B.inv.star ((L.Δ.mapH f).f i) :=
  (L.s_inv_star_map (f.f i)).symm

lemma sInvC_star_mapH_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C D : ChainComplex A.carrier ℤ} (f : C ⟶ D) (i : ℤ) {Z : B.carrier} (h : (HSFormal.LTheory.InvFunctor.mapC L.Δ C).X i ⟶ Z), CategoryTheory.CategoryStruct.comp (B.inv.star ((HSFormal.LTheory.InvFunctor.mapH L.Δ f).f i)) (CategoryTheory.CategoryStruct.comp (L.sInvC C i) h) = CategoryTheory.CategoryStruct.comp (L.sInvC D i) (CategoryTheory.CategoryStruct.comp (B.inv.star ((HSFormal.LTheory.InvFunctor.mapH L.Δ f).f i)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.sInvC_star_mapH _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_mapH_XIsoOfEq {C D : ChainComplex A ℤ} (f : C ⟶ D) {a b : ℤ} (h : a = b) :
    B.inv.star ((L.Δ.mapH f).f a) ≫ ((L.Δ.mapC C).XIsoOfEq h).hom =
      ((L.Δ.mapC D).XIsoOfEq h).hom ≫ B.inv.star ((L.Δ.mapH f).f b) :=
  (L.XIsoOfEq_star_map f h).symm

lemma star_mapH_XIsoOfEq_assoc : ∀ {A B : HSFormal.LTheory.InvCat} (L : HSFormal.LTheory.LineData A B) {C D : ChainComplex A.carrier ℤ} (f : C ⟶ D) {a b : ℤ} (h : a = b) {Z : B.carrier} (h_1 : (HSFormal.LTheory.InvFunctor.mapC L.Δ C).X b ⟶ Z), CategoryTheory.CategoryStruct.comp (B.inv.star ((HSFormal.LTheory.InvFunctor.mapH L.Δ f).f a)) (CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC L.Δ C) h).hom h_1) = CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq (HSFormal.LTheory.InvFunctor.mapC L.Δ D) h).hom (CategoryTheory.CategoryStruct.comp (B.inv.star ((HSFormal.LTheory.InvFunctor.mapH L.Δ f).f b)) h_1) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.LineData.star_mapH_XIsoOfEq _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
variable (M : ℤ)

protected def θ (C : ChainComplex A ℤ) :
    Compression.dualComplex B.inv (M + 1) (L.cx C) ⟶ L.cx (Compression.dualComplex A.inv M C) where
  f r := B.inv.star (inrX (L.g C) (M + 1 - r)) ≫
      ((L.Δ.mapC C).XIsoOfEq (show M + 1 - r = M - (r - 1) by omega)).hom ≫
        (a • L.sInvC C (M - (r - 1)) + b • 𝟙 _) ≫ (L.dualXIso M C (r - 1)).hom ≫
        inlX (L.g (Compression.dualComplex A.inv M C)) (r - 1) r (by simp) +
    r.negOnePow • (B.inv.star (inlX (L.g C) (M - r) (M + 1 - r) (down_rel_sub M r)) ≫
      (a • 𝟙 _ + b • L.sHomC C (M - r)) ≫ (L.dualXIso M C r).hom ≫
      inrX (L.g (Compression.dualComplex A.inv M C)) r)
  comm' r r' h := by
    obtain rfl : r' = r - 1 := by simp only [ComplexShape.down_Rel] at h; omega
    have h₁ : (ComplexShape.down ℤ).Rel (M + 1 - (r - 1)) (M + 1 - r) := by
      simp only [ComplexShape.down_Rel]; omega
    have h₂ : (ComplexShape.down ℤ).Rel (r - 1) (r - 1 - 1) := by simp
    apply LTheory.cone.ext_star (J := B.inv) (L.g C) _ _ (down_rel_sub M r)
    all_goals apply ext_to_X (L.g (Compression.dualComplex A.inv M C)) (r - 1) (r - 1 - 1) h₂
    all_goals simp only [dualComplex_d, comp_add, add_comp, assoc, Linear.comp_units_smul,
          Linear.units_smul_comp, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inlX_assoc,
          LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inlX_assoc,
          LTheory.cone.star_fstX_d_assoc _ _ _ _ h₁ (down_rel_sub M r),
          LTheory.cone.star_sndX_d_assoc _ _ _ h₁,
          LTheory.cone.star_fstX_inlX'_assoc (L.g C) h₁ (down_rel_sub M (r - 1)), neg_comp, zero_comp,
          comp_zero, smul_zero, zero_add, add_zero]
    all_goals simp only [homotopyCofiber_d, comp_add, add_comp, assoc,
          inlX_d_assoc _ r (r - 1) (r - 1 - 1) h h₂, inrX_d_assoc, inrX_fstX, inrX_sndX,
          inlX_fstX, inlX_sndX, inrX_fstX_assoc, inrX_sndX_assoc,
          inlX_fstX_assoc, inlX_sndX_assoc, d_fstX _ _ _ _ h h₂, d_sndX _ _ _ h, Linear.smul_comp,
          id_comp, comp_id, Linear.comp_smul, Linear.comp_units_smul, Linear.units_smul_comp,
          neg_comp, zero_comp, comp_neg, comp_zero, smul_zero, zero_add, add_zero, smul_neg,
          neg_zero]
    all_goals simp only [g_fC, dualXIso_hom_d, dualXIso_hom_d_assoc, dualXIso_hom_sHomC,
          dualXIso_hom_sHomC_assoc, B.inv.star_sub, star_sHomC, B.inv.star_id, sub_comp, comp_sub,
          assoc, Linear.smul_comp, Linear.comp_smul, Linear.comp_units_smul,
          Linear.units_smul_comp, comp_add, add_comp]
    all_goals simp only [comp_id, id_comp, B.inv.star_id, sub_self, smul_zero, zero_add, add_zero,
      star_d_XIsoOfEq, star_d_XIsoOfEq_assoc, sHomC_XIsoOfEq_assoc, sInvC_XIsoOfEq_assoc,
      sHomC_star_d_assoc, sInvC_star_d_assoc, sInvC_hom, sHomC_inv, sInvC_hom_assoc,
      sHomC_inv_assoc, sHomC_star_d, sInvC_star_d, sHomC_XIsoOfEq, sInvC_XIsoOfEq,
      XIsoOfEq_comp_star_d, XIsoOfEq_comp_star_d_assoc, negOnePow_sub_one', Units.neg_smul,
      units_smul_units_smul_self, neg_neg, smul_neg, smul_add, smul_sub, neg_add_rev,
      Linear.units_smul_comp, Linear.comp_units_smul, Linear.smul_comp, Linear.comp_smul,
      units_smul_rat_smul, comp_add, add_comp, comp_sub, sub_comp, neg_comp, comp_neg, assoc]
    all_goals abel

@[simp]
lemma θ_f (C : ChainComplex A ℤ) (r : ℤ) :
    (L.θ a b M C).f r = B.inv.star (inrX (L.g C) (M + 1 - r)) ≫
      ((L.Δ.mapC C).XIsoOfEq (show M + 1 - r = M - (r - 1) by omega)).hom ≫
        (a • L.sInvC C (M - (r - 1)) + b • 𝟙 _) ≫ (L.dualXIso M C (r - 1)).hom ≫
        inlX (L.g (Compression.dualComplex A.inv M C)) (r - 1) r (by simp) +
    r.negOnePow • (B.inv.star (inlX (L.g C) (M - r) (M + 1 - r) (down_rel_sub M r)) ≫
      (a • 𝟙 _ + b • L.sHomC C (M - r)) ≫ (L.dualXIso M C r).hom ≫
      inrX (L.g (Compression.dualComplex A.inv M C)) r) := rfl

private def θHtpy (C : ChainComplex A ℤ) : Homotopy (L.θ a b M C) (L.θ (a + b) 0 M C) where
  hom r r' := if hr : (ComplexShape.down ℤ).Rel r' r then
      b • r.negOnePow • (B.inv.star (inlX (L.g C) (M - r) (M + 1 - r) (down_rel_sub M r)) ≫
        (L.dualXIso M C r).hom ≫ inlX (L.g (Compression.dualComplex A.inv M C)) r r' hr)
    else 0
  zero r r' hr := dif_neg hr
  comm r := by
    have h₀ : (ComplexShape.down ℤ).Rel r (r - 1) := by simp
    have h₃ : (ComplexShape.down ℤ).Rel (r + 1) r := by simp
    have h₁ : (ComplexShape.down ℤ).Rel (M + 1 - (r - 1)) (M + 1 - r) := by
      simp only [ComplexShape.down_Rel]; omega
    have h₁' : (ComplexShape.down ℤ).Rel (M + 1 - r) (M + 1 - (r + 1)) := by
      simp only [ComplexShape.down_Rel]; omega
    rw [dNext_eq _ h₀, prevD_eq _ h₃, dif_pos h₀, dif_pos h₃]
    apply LTheory.cone.ext_star (J := B.inv) (L.g C) _ _ (down_rel_sub M r)
    all_goals apply ext_to_X (L.g (Compression.dualComplex A.inv M C)) r (r - 1) h₀
    all_goals simp only [dualComplex_d, comp_add, add_comp, assoc, Linear.comp_units_smul,
          Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, θ_f,
          LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inlX_assoc,
          LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inlX_assoc,
          LTheory.cone.star_fstX_d_assoc _ _ _ _ h₁ (down_rel_sub M r),
          LTheory.cone.star_sndX_d_assoc _ _ _ h₁,
          LTheory.cone.star_fstX_inlX'_assoc (L.g C) h₁ (down_rel_sub M (r - 1)), neg_comp, zero_comp,
          comp_zero, smul_zero, zero_add, add_zero]
    all_goals simp only [homotopyCofiber_d, comp_add, add_comp, assoc,
          inlX_d_assoc _ (r + 1) r (r - 1) h₃ h₀, inrX_d_assoc, inrX_fstX, inrX_sndX,
          inlX_fstX, inlX_sndX, inrX_fstX_assoc, inrX_sndX_assoc,
          inlX_fstX_assoc, inlX_sndX_assoc, d_fstX _ _ _ _ h₃ h₀, d_sndX _ _ _ h₃, Linear.smul_comp,
          id_comp, comp_id, Linear.comp_smul, Linear.comp_units_smul, Linear.units_smul_comp,
          neg_comp, zero_comp, comp_neg, comp_zero, smul_zero, zero_add, add_zero, smul_neg,
          neg_zero, zero_smul]
    all_goals simp only [g_fC, dualXIso_hom_d, dualXIso_hom_d_assoc, dualXIso_hom_sHomC,
          dualXIso_hom_sHomC_assoc, B.inv.star_sub, star_sHomC, B.inv.star_id, sub_comp, comp_sub,
          assoc, Linear.smul_comp, Linear.comp_smul, Linear.comp_units_smul,
          Linear.units_smul_comp, comp_add, add_comp]
    all_goals simp only [comp_id, id_comp, B.inv.star_id, sub_self, smul_zero, zero_add, add_zero,
      star_d_XIsoOfEq, star_d_XIsoOfEq_assoc, sHomC_XIsoOfEq_assoc, sInvC_XIsoOfEq_assoc,
      sHomC_star_d_assoc, sInvC_star_d_assoc, sInvC_hom, sHomC_inv, sInvC_hom_assoc,
      sHomC_inv_assoc, sHomC_star_d, sInvC_star_d, sHomC_XIsoOfEq, sInvC_XIsoOfEq,
      XIsoOfEq_comp_star_d, XIsoOfEq_comp_star_d_assoc, negOnePow_sub_one', Units.neg_smul,
      units_smul_units_smul_self, neg_neg, smul_neg, smul_add, smul_sub, neg_add_rev, add_smul,
      units_smul_rat_smul, Linear.units_smul_comp, Linear.comp_units_smul, Linear.smul_comp,
      Linear.comp_smul, comp_add, add_comp, assoc]
    all_goals abel

private def θinvf (C : ChainComplex A ℤ) (r : ℤ) :
    (L.cx (Compression.dualComplex A.inv M C)).X r ⟶ (Compression.dualComplex B.inv (M + 1) (L.cx C)).X r :=
  r.negOnePow • (sndX (L.g (Compression.dualComplex A.inv M C)) r ≫ (L.dualXIso M C r).inv ≫
      B.inv.star (fstX (L.g C) (M + 1 - r) (M - r) (down_rel_sub M r))) +
    fstX (L.g (Compression.dualComplex A.inv M C)) r (r - 1) (by simp) ≫ (L.dualXIso M C (r - 1)).inv ≫
      ((L.Δ.mapC C).XIsoOfEq (show M + 1 - r = M - (r - 1) by omega)).inv ≫
      L.sHomC C (M + 1 - r) ≫ B.inv.star (sndX (L.g C) (M + 1 - r))

lemma θ_θinvf (C : ChainComplex A ℤ) (r : ℤ) : (L.θ 1 0 M C).f r ≫ L.θinvf M C r = 𝟙 _ := by
  apply LTheory.cone.ext_star (J := B.inv) (L.g C) _ _ (down_rel_sub M r)
  all_goals apply ext_to_star (L.g C) B.inv (down_rel_sub M r)
  all_goals dsimp only [LineData.cx, LTheory.cone]
  all_goals simp only [θ_f, θinvf]
  all_goals ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [dualComplex_d, homotopyCofiber_d, comp_add, add_comp, assoc, LTheory.LineData.sHomC_inv_assoc, LTheory.LineData.sHomC_inv, LTheory.LineData.sInvC_hom_assoc, LTheory.LineData.sInvC_hom, LTheory.LineData.star_sHomC, LTheory.LineData.star_sInvC, LTheory.LineData.sHomC_XIsoOfEq_assoc, LTheory.LineData.sHomC_XIsoOfEq, LTheory.LineData.sInvC_XIsoOfEq_assoc, LTheory.LineData.sInvC_XIsoOfEq, LTheory.LineData.sHomC_XIsoOfEq_inv_assoc, LTheory.LineData.sHomC_XIsoOfEq_inv, LTheory.LineData.sInvC_XIsoOfEq_inv_assoc, LTheory.LineData.sInvC_XIsoOfEq_inv, LTheory.LineData.sHomC_star_d_assoc, LTheory.LineData.sHomC_star_d, LTheory.LineData.sInvC_star_d_assoc, LTheory.LineData.sInvC_star_d, LTheory.LineData.g_fC, LTheory.LineData.dualXIso_hom_sHomC_assoc, LTheory.LineData.dualXIso_hom_sHomC, LTheory.LineData.dualXIso_hom_sInvC_assoc, LTheory.LineData.dualXIso_hom_sInvC, LTheory.LineData.sHomC_dualXIso_inv_assoc, LTheory.LineData.sHomC_dualXIso_inv, LTheory.LineData.sInvC_dualXIso_inv_assoc, LTheory.LineData.sInvC_dualXIso_inv, LTheory.LineData.dualXIso_hom_d_assoc, LTheory.LineData.dualXIso_hom_d, LTheory.LineData.dualXIso_hom_mapH_dual_assoc, LTheory.LineData.dualXIso_hom_mapH_dual, LTheory.LineData.dualXIso_hom_bidual_assoc, LTheory.LineData.dualXIso_hom_bidual, LTheory.LineData.star_dualXIso_hom, LTheory.LineData.star_dualXIso_inv, LTheory.LineData.XIsoOfEq_dualXIso_inv_assoc, LTheory.LineData.XIsoOfEq_dualXIso_inv, LTheory.LineData.star_fstX_star_mapC_assoc, LTheory.LineData.star_fstX_star_mapC, LTheory.LineData.star_sndX_star_mapC_assoc, LTheory.LineData.star_sndX_star_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.sHomC_star_mapH_assoc, LTheory.LineData.sHomC_star_mapH, LTheory.LineData.sInvC_star_mapH_assoc, LTheory.LineData.sInvC_star_mapH, LTheory.LineData.star_mapH_XIsoOfEq_assoc, LTheory.LineData.star_mapH_XIsoOfEq, comp_sub, sub_comp, Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, neg_comp, comp_neg, zero_comp, comp_zero, smul_zero, smul_neg, zero_add, add_zero, neg_zero, neg_neg, id_comp, comp_id, sub_self, zero_smul, one_smul, smul_add, smul_sub, add_smul, Units.neg_smul, units_smul_units_smul_self, units_smul_rat_smul, negOnePow_sub_one', Int.negOnePow_succ, neg_add_rev, sub_neg_eq_add, sub_zero, zero_sub, LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_fstX_inlX, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inrX, LTheory.cone.star_sndX_inlX_assoc, LTheory.cone.star_sndX_inlX, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inrX, LTheory.cone.star_fstX_inlX'_assoc, LTheory.cone.star_fstX_inlX', star_fstX_star_d_assoc, star_fstX_star_d, star_sndX_star_d_assoc, star_sndX_star_d, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, Compression.StrictInvolution.star_sub, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_id, Compression.StrictInvolution.star_zero, star_d_XIsoOfEq_assoc, star_d_XIsoOfEq, XIsoOfEq_comp_star_d_assoc, XIsoOfEq_comp_star_d, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, dualHom_f, comp_f, bidual_hom_f, Functor.map_units_smul, star_XIsoOfEq_hom, star_XIsoOfEq_inv, XIsoOfEq_inv_eq, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_rfl, Iso.refl_hom])) <;> (try rfl))
  all_goals erw [id_comp]
  all_goals ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [dualComplex_d, homotopyCofiber_d, comp_add, add_comp, assoc, LTheory.LineData.sHomC_inv_assoc, LTheory.LineData.sHomC_inv, LTheory.LineData.sInvC_hom_assoc, LTheory.LineData.sInvC_hom, LTheory.LineData.star_sHomC, LTheory.LineData.star_sInvC, LTheory.LineData.sHomC_XIsoOfEq_assoc, LTheory.LineData.sHomC_XIsoOfEq, LTheory.LineData.sInvC_XIsoOfEq_assoc, LTheory.LineData.sInvC_XIsoOfEq, LTheory.LineData.sHomC_XIsoOfEq_inv_assoc, LTheory.LineData.sHomC_XIsoOfEq_inv, LTheory.LineData.sInvC_XIsoOfEq_inv_assoc, LTheory.LineData.sInvC_XIsoOfEq_inv, LTheory.LineData.sHomC_star_d_assoc, LTheory.LineData.sHomC_star_d, LTheory.LineData.sInvC_star_d_assoc, LTheory.LineData.sInvC_star_d, LTheory.LineData.g_fC, LTheory.LineData.dualXIso_hom_sHomC_assoc, LTheory.LineData.dualXIso_hom_sHomC, LTheory.LineData.dualXIso_hom_sInvC_assoc, LTheory.LineData.dualXIso_hom_sInvC, LTheory.LineData.sHomC_dualXIso_inv_assoc, LTheory.LineData.sHomC_dualXIso_inv, LTheory.LineData.sInvC_dualXIso_inv_assoc, LTheory.LineData.sInvC_dualXIso_inv, LTheory.LineData.dualXIso_hom_d_assoc, LTheory.LineData.dualXIso_hom_d, LTheory.LineData.dualXIso_hom_mapH_dual_assoc, LTheory.LineData.dualXIso_hom_mapH_dual, LTheory.LineData.dualXIso_hom_bidual_assoc, LTheory.LineData.dualXIso_hom_bidual, LTheory.LineData.star_dualXIso_hom, LTheory.LineData.star_dualXIso_inv, LTheory.LineData.XIsoOfEq_dualXIso_inv_assoc, LTheory.LineData.XIsoOfEq_dualXIso_inv, LTheory.LineData.star_fstX_star_mapC_assoc, LTheory.LineData.star_fstX_star_mapC, LTheory.LineData.star_sndX_star_mapC_assoc, LTheory.LineData.star_sndX_star_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.sHomC_star_mapH_assoc, LTheory.LineData.sHomC_star_mapH, LTheory.LineData.sInvC_star_mapH_assoc, LTheory.LineData.sInvC_star_mapH, LTheory.LineData.star_mapH_XIsoOfEq_assoc, LTheory.LineData.star_mapH_XIsoOfEq, comp_sub, sub_comp, Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, neg_comp, comp_neg, zero_comp, comp_zero, smul_zero, smul_neg, zero_add, add_zero, neg_zero, neg_neg, id_comp, comp_id, sub_self, zero_smul, one_smul, smul_add, smul_sub, add_smul, Units.neg_smul, units_smul_units_smul_self, units_smul_rat_smul, negOnePow_sub_one', Int.negOnePow_succ, neg_add_rev, sub_neg_eq_add, sub_zero, zero_sub, LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_fstX_inlX, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inrX, LTheory.cone.star_sndX_inlX_assoc, LTheory.cone.star_sndX_inlX, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inrX, LTheory.cone.star_fstX_inlX'_assoc, LTheory.cone.star_fstX_inlX', star_fstX_star_d_assoc, star_fstX_star_d, star_sndX_star_d_assoc, star_sndX_star_d, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, Compression.StrictInvolution.star_sub, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_id, Compression.StrictInvolution.star_zero, star_d_XIsoOfEq_assoc, star_d_XIsoOfEq, XIsoOfEq_comp_star_d_assoc, XIsoOfEq_comp_star_d, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, dualHom_f, comp_f, bidual_hom_f, Functor.map_units_smul, star_XIsoOfEq_hom, star_XIsoOfEq_inv, XIsoOfEq_inv_eq, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_rfl, Iso.refl_hom])) <;> (try rfl))

lemma θinvf_θ (C : ChainComplex A ℤ) (r : ℤ) : L.θinvf M C r ≫ (L.θ 1 0 M C).f r = 𝟙 _ := by
  apply ext_from_X (L.g (Compression.dualComplex A.inv M C)) (r - 1) r (by simp)
  all_goals apply ext_to_X (L.g (Compression.dualComplex A.inv M C)) r (r - 1) (by simp)
  all_goals dsimp only [LineData.cx, LTheory.cone]
  all_goals simp only [θ_f, θinvf]
  all_goals ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [dualComplex_d, homotopyCofiber_d, comp_add, add_comp, assoc, LTheory.LineData.sHomC_inv_assoc, LTheory.LineData.sHomC_inv, LTheory.LineData.sInvC_hom_assoc, LTheory.LineData.sInvC_hom, LTheory.LineData.star_sHomC, LTheory.LineData.star_sInvC, LTheory.LineData.sHomC_XIsoOfEq_assoc, LTheory.LineData.sHomC_XIsoOfEq, LTheory.LineData.sInvC_XIsoOfEq_assoc, LTheory.LineData.sInvC_XIsoOfEq, LTheory.LineData.sHomC_XIsoOfEq_inv_assoc, LTheory.LineData.sHomC_XIsoOfEq_inv, LTheory.LineData.sInvC_XIsoOfEq_inv_assoc, LTheory.LineData.sInvC_XIsoOfEq_inv, LTheory.LineData.sHomC_star_d_assoc, LTheory.LineData.sHomC_star_d, LTheory.LineData.sInvC_star_d_assoc, LTheory.LineData.sInvC_star_d, LTheory.LineData.g_fC, LTheory.LineData.dualXIso_hom_sHomC_assoc, LTheory.LineData.dualXIso_hom_sHomC, LTheory.LineData.dualXIso_hom_sInvC_assoc, LTheory.LineData.dualXIso_hom_sInvC, LTheory.LineData.sHomC_dualXIso_inv_assoc, LTheory.LineData.sHomC_dualXIso_inv, LTheory.LineData.sInvC_dualXIso_inv_assoc, LTheory.LineData.sInvC_dualXIso_inv, LTheory.LineData.dualXIso_hom_d_assoc, LTheory.LineData.dualXIso_hom_d, LTheory.LineData.dualXIso_hom_mapH_dual_assoc, LTheory.LineData.dualXIso_hom_mapH_dual, LTheory.LineData.dualXIso_hom_bidual_assoc, LTheory.LineData.dualXIso_hom_bidual, LTheory.LineData.star_dualXIso_hom, LTheory.LineData.star_dualXIso_inv, LTheory.LineData.XIsoOfEq_dualXIso_inv_assoc, LTheory.LineData.XIsoOfEq_dualXIso_inv, LTheory.LineData.star_fstX_star_mapC_assoc, LTheory.LineData.star_fstX_star_mapC, LTheory.LineData.star_sndX_star_mapC_assoc, LTheory.LineData.star_sndX_star_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.sHomC_star_mapH_assoc, LTheory.LineData.sHomC_star_mapH, LTheory.LineData.sInvC_star_mapH_assoc, LTheory.LineData.sInvC_star_mapH, LTheory.LineData.star_mapH_XIsoOfEq_assoc, LTheory.LineData.star_mapH_XIsoOfEq, comp_sub, sub_comp, Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, neg_comp, comp_neg, zero_comp, comp_zero, smul_zero, smul_neg, zero_add, add_zero, neg_zero, neg_neg, id_comp, comp_id, sub_self, zero_smul, one_smul, smul_add, smul_sub, add_smul, Units.neg_smul, units_smul_units_smul_self, units_smul_rat_smul, negOnePow_sub_one', Int.negOnePow_succ, neg_add_rev, sub_neg_eq_add, sub_zero, zero_sub, LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_fstX_inlX, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inrX, LTheory.cone.star_sndX_inlX_assoc, LTheory.cone.star_sndX_inlX, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inrX, LTheory.cone.star_fstX_inlX'_assoc, LTheory.cone.star_fstX_inlX', star_fstX_star_d_assoc, star_fstX_star_d, star_sndX_star_d_assoc, star_sndX_star_d, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, Compression.StrictInvolution.star_sub, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_id, Compression.StrictInvolution.star_zero, star_d_XIsoOfEq_assoc, star_d_XIsoOfEq, XIsoOfEq_comp_star_d_assoc, XIsoOfEq_comp_star_d, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, dualHom_f, comp_f, bidual_hom_f, Functor.map_units_smul, star_XIsoOfEq_hom, star_XIsoOfEq_inv, XIsoOfEq_inv_eq, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_rfl, Iso.refl_hom])) <;> (try rfl))
  all_goals erw [id_comp]
  all_goals ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [dualComplex_d, homotopyCofiber_d, comp_add, add_comp, assoc, LTheory.LineData.sHomC_inv_assoc, LTheory.LineData.sHomC_inv, LTheory.LineData.sInvC_hom_assoc, LTheory.LineData.sInvC_hom, LTheory.LineData.star_sHomC, LTheory.LineData.star_sInvC, LTheory.LineData.sHomC_XIsoOfEq_assoc, LTheory.LineData.sHomC_XIsoOfEq, LTheory.LineData.sInvC_XIsoOfEq_assoc, LTheory.LineData.sInvC_XIsoOfEq, LTheory.LineData.sHomC_XIsoOfEq_inv_assoc, LTheory.LineData.sHomC_XIsoOfEq_inv, LTheory.LineData.sInvC_XIsoOfEq_inv_assoc, LTheory.LineData.sInvC_XIsoOfEq_inv, LTheory.LineData.sHomC_star_d_assoc, LTheory.LineData.sHomC_star_d, LTheory.LineData.sInvC_star_d_assoc, LTheory.LineData.sInvC_star_d, LTheory.LineData.g_fC, LTheory.LineData.dualXIso_hom_sHomC_assoc, LTheory.LineData.dualXIso_hom_sHomC, LTheory.LineData.dualXIso_hom_sInvC_assoc, LTheory.LineData.dualXIso_hom_sInvC, LTheory.LineData.sHomC_dualXIso_inv_assoc, LTheory.LineData.sHomC_dualXIso_inv, LTheory.LineData.sInvC_dualXIso_inv_assoc, LTheory.LineData.sInvC_dualXIso_inv, LTheory.LineData.dualXIso_hom_d_assoc, LTheory.LineData.dualXIso_hom_d, LTheory.LineData.dualXIso_hom_mapH_dual_assoc, LTheory.LineData.dualXIso_hom_mapH_dual, LTheory.LineData.dualXIso_hom_bidual_assoc, LTheory.LineData.dualXIso_hom_bidual, LTheory.LineData.star_dualXIso_hom, LTheory.LineData.star_dualXIso_inv, LTheory.LineData.XIsoOfEq_dualXIso_inv_assoc, LTheory.LineData.XIsoOfEq_dualXIso_inv, LTheory.LineData.star_fstX_star_mapC_assoc, LTheory.LineData.star_fstX_star_mapC, LTheory.LineData.star_sndX_star_mapC_assoc, LTheory.LineData.star_sndX_star_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.sHomC_star_mapH_assoc, LTheory.LineData.sHomC_star_mapH, LTheory.LineData.sInvC_star_mapH_assoc, LTheory.LineData.sInvC_star_mapH, LTheory.LineData.star_mapH_XIsoOfEq_assoc, LTheory.LineData.star_mapH_XIsoOfEq, comp_sub, sub_comp, Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, neg_comp, comp_neg, zero_comp, comp_zero, smul_zero, smul_neg, zero_add, add_zero, neg_zero, neg_neg, id_comp, comp_id, sub_self, zero_smul, one_smul, smul_add, smul_sub, add_smul, Units.neg_smul, units_smul_units_smul_self, units_smul_rat_smul, negOnePow_sub_one', Int.negOnePow_succ, neg_add_rev, sub_neg_eq_add, sub_zero, zero_sub, LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_fstX_inlX, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inrX, LTheory.cone.star_sndX_inlX_assoc, LTheory.cone.star_sndX_inlX, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inrX, LTheory.cone.star_fstX_inlX'_assoc, LTheory.cone.star_fstX_inlX', star_fstX_star_d_assoc, star_fstX_star_d, star_sndX_star_d_assoc, star_sndX_star_d, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, Compression.StrictInvolution.star_sub, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_id, Compression.StrictInvolution.star_zero, star_d_XIsoOfEq_assoc, star_d_XIsoOfEq, XIsoOfEq_comp_star_d_assoc, XIsoOfEq_comp_star_d, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, dualHom_f, comp_f, bidual_hom_f, Functor.map_units_smul, star_XIsoOfEq_hom, star_XIsoOfEq_inv, XIsoOfEq_inv_eq, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_rfl, Iso.refl_hom])) <;> (try rfl))

protected def θIso (C : ChainComplex A ℤ) :
    Compression.dualComplex B.inv (M + 1) (L.cx C) ≅ L.cx (Compression.dualComplex A.inv M C) :=
  Hom.isoOfComponents (fun r ↦ ⟨(L.θ 1 0 M C).f r, L.θinvf M C r, L.θ_θinvf M C r,
    L.θinvf_θ M C r⟩) (fun r r' _ ↦ (L.θ 1 0 M C).comm r r')

@[simp]
lemma θIso_hom (C : ChainComplex A ℤ) : (L.θIso M C).hom = L.θ 1 0 M C := by ext; rfl

lemma θ_natural {C D : ChainComplex A ℤ} (f : C ⟶ D) :
    Compression.dualHom B.inv (M + 1) (L.map f) ≫ L.θ a b M C = L.θ a b M D ≫ L.map (Compression.dualHom A.inv M f) := by
  ext r
  apply LTheory.cone.ext_star (J := B.inv) (L.g D) _ _ (down_rel_sub M r)
  all_goals apply ext_to_X (L.g (Compression.dualComplex A.inv M C)) r (r - 1) (by simp)
  all_goals simp only [comp_f, dualHom_f, θ_f]
  all_goals ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [dualComplex_d, homotopyCofiber_d, comp_add, add_comp, assoc, LTheory.LineData.sHomC_inv_assoc, LTheory.LineData.sHomC_inv, LTheory.LineData.sInvC_hom_assoc, LTheory.LineData.sInvC_hom, LTheory.LineData.star_sHomC, LTheory.LineData.star_sInvC, LTheory.LineData.sHomC_XIsoOfEq_assoc, LTheory.LineData.sHomC_XIsoOfEq, LTheory.LineData.sInvC_XIsoOfEq_assoc, LTheory.LineData.sInvC_XIsoOfEq, LTheory.LineData.sHomC_XIsoOfEq_inv_assoc, LTheory.LineData.sHomC_XIsoOfEq_inv, LTheory.LineData.sInvC_XIsoOfEq_inv_assoc, LTheory.LineData.sInvC_XIsoOfEq_inv, LTheory.LineData.sHomC_star_d_assoc, LTheory.LineData.sHomC_star_d, LTheory.LineData.sInvC_star_d_assoc, LTheory.LineData.sInvC_star_d, LTheory.LineData.g_fC, LTheory.LineData.dualXIso_hom_sHomC_assoc, LTheory.LineData.dualXIso_hom_sHomC, LTheory.LineData.dualXIso_hom_sInvC_assoc, LTheory.LineData.dualXIso_hom_sInvC, LTheory.LineData.sHomC_dualXIso_inv_assoc, LTheory.LineData.sHomC_dualXIso_inv, LTheory.LineData.sInvC_dualXIso_inv_assoc, LTheory.LineData.sInvC_dualXIso_inv, LTheory.LineData.dualXIso_hom_d_assoc, LTheory.LineData.dualXIso_hom_d, LTheory.LineData.dualXIso_hom_mapH_dual_assoc, LTheory.LineData.dualXIso_hom_mapH_dual, LTheory.LineData.dualXIso_hom_bidual_assoc, LTheory.LineData.dualXIso_hom_bidual, LTheory.LineData.star_dualXIso_hom, LTheory.LineData.star_dualXIso_inv, LTheory.LineData.XIsoOfEq_dualXIso_inv_assoc, LTheory.LineData.XIsoOfEq_dualXIso_inv, LTheory.LineData.star_fstX_star_mapC_assoc, LTheory.LineData.star_fstX_star_mapC, LTheory.LineData.star_sndX_star_mapC_assoc, LTheory.LineData.star_sndX_star_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.sHomC_star_mapH_assoc, LTheory.LineData.sHomC_star_mapH, LTheory.LineData.sInvC_star_mapH_assoc, LTheory.LineData.sInvC_star_mapH, LTheory.LineData.star_mapH_XIsoOfEq_assoc, LTheory.LineData.star_mapH_XIsoOfEq, comp_sub, sub_comp, Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, neg_comp, comp_neg, zero_comp, comp_zero, smul_zero, smul_neg, zero_add, add_zero, neg_zero, neg_neg, id_comp, comp_id, sub_self, zero_smul, one_smul, smul_add, smul_sub, add_smul, Units.neg_smul, units_smul_units_smul_self, units_smul_rat_smul, negOnePow_sub_one', Int.negOnePow_succ, neg_add_rev, sub_neg_eq_add, sub_zero, zero_sub, LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_fstX_inlX, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inrX, LTheory.cone.star_sndX_inlX_assoc, LTheory.cone.star_sndX_inlX, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inrX, LTheory.cone.star_fstX_inlX'_assoc, LTheory.cone.star_fstX_inlX', star_fstX_star_d_assoc, star_fstX_star_d, star_sndX_star_d_assoc, star_sndX_star_d, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, Compression.StrictInvolution.star_sub, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_id, Compression.StrictInvolution.star_zero, star_d_XIsoOfEq_assoc, star_d_XIsoOfEq, XIsoOfEq_comp_star_d_assoc, XIsoOfEq_comp_star_d, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, dualHom_f, comp_f, bidual_hom_f, Functor.map_units_smul, star_XIsoOfEq_hom, star_XIsoOfEq_inv, XIsoOfEq_inv_eq, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_rfl, Iso.refl_hom])) <;> (try rfl))

lemma θ_natural_assoc {C D : ChainComplex A ℤ} (f : C ⟶ D) {Z : ChainComplex B ℤ}
    (h : L.cx (Compression.dualComplex A.inv M C) ⟶ Z) :
    Compression.dualHom B.inv (M + 1) (L.map f) ≫ L.θ a b M C ≫ h =
      L.θ a b M D ≫ L.map (Compression.dualHom A.inv M f) ≫ h := by
  rw [← assoc, θ_natural, assoc]

lemma θ_transpose (C : ChainComplex A ℤ) :
    Compression.dualHom B.inv (M + 1) (L.θ a b M C) ≫ (LTheory.bidual B.inv (M + 1) (L.cx C)).hom =
      L.θ b a M (Compression.dualComplex A.inv M C) ≫ L.map (LTheory.bidual A.inv M C).hom := by
  ext r
  apply LTheory.cone.ext_star (J := B.inv) (L.g (Compression.dualComplex A.inv M C)) _ _ (down_rel_sub M r)
  all_goals apply ext_to_X (L.g C) r (r - 1) (by simp)
  all_goals simp only [comp_f, dualHom_f, θ_f, bidual_hom_f, B.inv.star_add, B.inv.star_comp,
    B.inv.star_units_smul, B.inv.star_star, star_rat_smul, Linear.units_smul_comp,
    Linear.comp_units_smul, assoc, add_comp, Linear.smul_comp, Linear.comp_smul]
  all_goals simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [inrX_eqToHom'_assoc, inlX_eqToHom'_assoc,
    Functor.map_units_smul]
  all_goals ( (try (simp (disch := (first | omega | (simp only [ComplexShape.down_Rel]; omega))) only [dualComplex_d, homotopyCofiber_d, comp_add, add_comp, assoc, LTheory.LineData.sHomC_inv_assoc, LTheory.LineData.sHomC_inv, LTheory.LineData.sInvC_hom_assoc, LTheory.LineData.sInvC_hom, LTheory.LineData.star_sHomC, LTheory.LineData.star_sInvC, LTheory.LineData.sHomC_XIsoOfEq_assoc, LTheory.LineData.sHomC_XIsoOfEq, LTheory.LineData.sInvC_XIsoOfEq_assoc, LTheory.LineData.sInvC_XIsoOfEq, LTheory.LineData.sHomC_XIsoOfEq_inv_assoc, LTheory.LineData.sHomC_XIsoOfEq_inv, LTheory.LineData.sInvC_XIsoOfEq_inv_assoc, LTheory.LineData.sInvC_XIsoOfEq_inv, LTheory.LineData.sHomC_star_d_assoc, LTheory.LineData.sHomC_star_d, LTheory.LineData.sInvC_star_d_assoc, LTheory.LineData.sInvC_star_d, LTheory.LineData.g_fC, LTheory.LineData.dualXIso_hom_sHomC_assoc, LTheory.LineData.dualXIso_hom_sHomC, LTheory.LineData.dualXIso_hom_sInvC_assoc, LTheory.LineData.dualXIso_hom_sInvC, LTheory.LineData.sHomC_dualXIso_inv_assoc, LTheory.LineData.sHomC_dualXIso_inv, LTheory.LineData.sInvC_dualXIso_inv_assoc, LTheory.LineData.sInvC_dualXIso_inv, LTheory.LineData.dualXIso_hom_d_assoc, LTheory.LineData.dualXIso_hom_d, LTheory.LineData.dualXIso_hom_mapH_dual_assoc, LTheory.LineData.dualXIso_hom_mapH_dual, LTheory.LineData.dualXIso_hom_bidual_assoc, LTheory.LineData.dualXIso_hom_bidual, LTheory.LineData.star_dualXIso_hom, LTheory.LineData.star_dualXIso_inv, LTheory.LineData.XIsoOfEq_dualXIso_inv_assoc, LTheory.LineData.XIsoOfEq_dualXIso_inv, LTheory.LineData.star_fstX_star_mapC_assoc, LTheory.LineData.star_fstX_star_mapC, LTheory.LineData.star_sndX_star_mapC_assoc, LTheory.LineData.star_sndX_star_mapC, LTheory.LineData.mapC_fstX_assoc, LTheory.LineData.mapC_fstX, LTheory.LineData.mapC_sndX_assoc, LTheory.LineData.mapC_sndX, LTheory.LineData.sHomC_star_mapH_assoc, LTheory.LineData.sHomC_star_mapH, LTheory.LineData.sInvC_star_mapH_assoc, LTheory.LineData.sInvC_star_mapH, LTheory.LineData.star_mapH_XIsoOfEq_assoc, LTheory.LineData.star_mapH_XIsoOfEq, comp_sub, sub_comp, Linear.comp_units_smul, Linear.units_smul_comp, Linear.comp_smul, Linear.smul_comp, neg_comp, comp_neg, zero_comp, comp_zero, smul_zero, smul_neg, zero_add, add_zero, neg_zero, neg_neg, id_comp, comp_id, sub_self, zero_smul, one_smul, smul_add, smul_sub, add_smul, Units.neg_smul, units_smul_units_smul_self, units_smul_rat_smul, negOnePow_sub_one', Int.negOnePow_succ, neg_add_rev, sub_neg_eq_add, sub_zero, zero_sub, LTheory.cone.star_fstX_inlX_assoc, LTheory.cone.star_fstX_inlX, LTheory.cone.star_fstX_inrX_assoc, LTheory.cone.star_fstX_inrX, LTheory.cone.star_sndX_inlX_assoc, LTheory.cone.star_sndX_inlX, LTheory.cone.star_sndX_inrX_assoc, LTheory.cone.star_sndX_inrX, LTheory.cone.star_fstX_inlX'_assoc, LTheory.cone.star_fstX_inlX', star_fstX_star_d_assoc, star_fstX_star_d, star_sndX_star_d_assoc, star_sndX_star_d, inlX_fstX_assoc, inlX_fstX, inlX_sndX_assoc, inlX_sndX, inrX_fstX_assoc, inrX_fstX, inrX_sndX_assoc, inrX_sndX, inlX_fstX'_assoc, inlX_fstX', d_fstX_assoc, d_fstX, d_sndX_assoc, d_sndX, inlX_d''_assoc, inlX_d'', inrX_d_assoc, inrX_d, Compression.StrictInvolution.star_sub, Compression.StrictInvolution.star_neg, Compression.StrictInvolution.star_id, Compression.StrictInvolution.star_zero, star_d_XIsoOfEq_assoc, star_d_XIsoOfEq, XIsoOfEq_comp_star_d_assoc, XIsoOfEq_comp_star_d, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, dualHom_f, comp_f, bidual_hom_f, Functor.map_units_smul, star_XIsoOfEq_hom, star_XIsoOfEq_inv, XIsoOfEq_inv_eq, XIsoOfEq_hom_comp_XIsoOfEq_hom_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom, XIsoOfEq_rfl, Iso.refl_hom])) <;> (try rfl))
  · rw [show (r * (M + 1 - r)).negOnePow = r.negOnePow * (r * (M - r)).negOnePow by
      rw [← Int.negOnePow_add]; congr 1; ring]
    simp only [mul_smul]
    abel
  · have e : (r * (M + 1 - r)).negOnePow * (M + 1 - r).negOnePow =
        ((r - 1) * (M - (r - 1))).negOnePow := by
      rw [← Int.negOnePow_add]; exact negOnePow_eq_of_eq (M + 1 - r) (by ring)
    simp only [smul_smul, e]
    abel

protected abbrev θs (C : ChainComplex A ℤ) :
    Compression.dualComplex B.inv (M + 1) (L.cx C) ⟶ L.cx (Compression.dualComplex A.inv M C) :=
  L.θ (1 / 2) (1 / 2) M C

lemma θs_transpose (C : ChainComplex A ℤ) :
    Compression.dualHom B.inv (M + 1) (L.θs M C) ≫ (LTheory.bidual B.inv (M + 1) (L.cx C)).hom =
      L.θs M (Compression.dualComplex A.inv M C) ≫ L.map (LTheory.bidual A.inv M C).hom :=
  L.θ_transpose _ _ M C

protected def θsHtpy (C : ChainComplex A ℤ) : Homotopy (L.θs M C) (L.θ 1 0 M C) :=
  LTheory.homotopyCongr (L.θHtpy (1 / 2) (1 / 2) M C) rfl (by norm_num)

lemma transposeHom_θs_map {C : ChainComplex A ℤ} {N : ℤ} (φ : Compression.dualComplex A.inv N C ⟶ C) :
    LTheory.transposeHom B.inv (N + 1) (L.θs N C ≫ L.map φ) =
      L.θs N C ≫ L.map (LTheory.transposeHom A.inv N φ) := by
  rw [LTheory.transposeHom, dualHom_comp, assoc, θs_transpose, θ_natural_assoc, ← map_comp,
    LTheory.transposeHom]

lemma map_supportedIn {C : ChainComplex A ℤ} {p : C ⟶ C} {lo hi : ℤ}
    (hp : LTheory.SupportedIn p lo hi) : LTheory.SupportedIn (L.map p) lo (hi + 1) := fun r hr ↦ by
  apply ext_from_X (L.g C) (r - 1) r (by simp)
  · simp [hp (r - 1) (by omega)]; erw [zero_comp]; rfl
  · simp [hp r (by omega)]; erw [zero_comp]; rfl

lemma θIso_inv_natural {C D : ChainComplex A ℤ} (f : C ⟶ D) :
    (L.θIso M D).inv ≫ Compression.dualHom B.inv (M + 1) (L.map f) =
      L.map (Compression.dualHom A.inv M f) ≫ (L.θIso M C).inv := by
  rw [Iso.inv_comp_eq, ← assoc, Iso.eq_comp_inv, θIso_hom, θIso_hom, θ_natural]

variable {M} in

lemma isKarEquiv_θ_map {C D : ChainComplex A ℤ} {e : Compression.dualComplex A.inv M C ⟶ Compression.dualComplex A.inv M C}
    {e' : D ⟶ D} {Ψ : Compression.dualComplex A.inv M C ⟶ D} (h : LTheory.IsKarEquiv e e' Ψ) :
    LTheory.IsKarEquiv (L.map e) (L.map e') (L.map Ψ) := by
  obtain ⟨g, hg, ⟨H₁⟩, ⟨H₂⟩⟩ := h
  exact ⟨L.map g, by rw [← map_comp, ← map_comp, hg],
    ⟨LTheory.homotopyCongr (L.htpy H₁) (map_comp _ _ _) rfl⟩,
    ⟨LTheory.homotopyCongr (L.htpy H₂) (map_comp _ _ _) rfl⟩⟩

variable {N : ℤ}

protected abbrev sym (P : LTheory.SymPoincare A.inv N) : LTheory.SymPoincare B.inv (N + 1) where
  C := L.cx P.C
  p := L.map P.p
  p_idem := by rw [← map_comp, P.p_idem]
  support := L.map_supportedIn P.support
  φ := L.θs N P.C ≫ L.map P.φ
  φ_kar := by simp only [assoc]; rw [θ_natural_assoc, ← map_comp, ← map_comp, P.φ_kar]
  symm := by rw [LTheory.IsStrictSymm, transposeHom_θs_map, P.transposeHom_φ]
  poincare := by
    obtain ⟨ψ, hψ, ⟨H₁⟩, ⟨H₂⟩⟩ := P.poincare
    refine LTheory.IsPoincare.of_homotopy (φ := L.θ 1 0 N P.C ≫ L.map P.φ) ?_
      (((L.θsHtpy N P.C).compRight (L.map P.φ)).symm)
    refine ⟨L.map ψ ≫ (L.θIso N P.C).inv, ?_, ⟨?_⟩, ⟨?_⟩⟩
    · rw [assoc, θIso_inv_natural, ← map_comp_assoc, ← map_comp_assoc, assoc, hψ]
    · refine LTheory.homotopyCongr (L.htpy H₁) ?_ rfl
      rw [map_comp, assoc, ← θIso_hom, Iso.inv_hom_id_assoc]
    · refine LTheory.homotopyCongr (((L.htpy H₂).compLeft (L.θIso N P.C).hom).compRight
        (L.θIso N P.C).inv) ?_ ?_
      · simp only [θIso_hom, map_comp, assoc]
      · rw [θIso_hom, ← θ_natural, assoc, ← θIso_hom, Iso.hom_inv_id, comp_id]

@[simp] lemma sym_C (P : LTheory.SymPoincare A.inv N) : (L.sym P).C = L.cx P.C := rfl
@[simp] lemma sym_p (P : LTheory.SymPoincare A.inv N) : (L.sym P).p = L.map P.p := rfl
@[simp] lemma sym_φ (P : LTheory.SymPoincare A.inv N) : (L.sym P).φ = L.θs N P.C ≫ L.map P.φ := rfl

lemma _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.SymPoincare.sum_C {V : Type*} [Category V] [Preadditive V]
    {J : Compression.StrictInvolution V} {N : ℤ} (P Q : LTheory.SymPoincare J N)
    (b : ∀ r, BinaryBicone (P.C.X r) (Q.C.X r)) : (P.sum Q b).C = LTheory.sumComplex b := rfl

protected def symSumIsometry (P Q : LTheory.SymPoincare A.inv N) (b : ∀ r, BinaryBicone (P.C.X r) (Q.C.X r))
    (b' : ∀ r, BinaryBicone ((L.sym P).C.X r) ((L.sym Q).C.X r)) :
    (L.sym (P.sum Q b)).HomotopyIsometry ((L.sym P).sum (L.sym Q) b') := by
  have hθ {X Y : ChainComplex A ℤ} (x : X ⟶ Y) {Z : ChainComplex B ℤ} (y : _ ⟶ Z) :
      Compression.dualHom B.inv (N + 1) (L.map x) ≫ L.θs N X ≫ y =
        L.θs N Y ≫ L.map (Compression.dualHom A.inv N x) ≫ y := θ_natural_assoc _ _ _ _ _ _
  refine .ofEq (L.map (LTheory.sumFst b ≫ P.p) ≫ LTheory.sumInl b' + L.map (LTheory.sumSnd b ≫ Q.p) ≫ LTheory.sumInr b')
    (LTheory.sumFst b' ≫ L.map (P.p ≫ LTheory.sumInl b) + LTheory.sumSnd b' ≫ L.map (Q.p ≫ LTheory.sumInr b)) ?_ ?_ ?_ ?_ ?_
  · simp only [sym_p, LTheory.SymPoincare.sum_p, add_comp, comp_add, assoc, sumInl_sumFst_assoc,
      sumInl_sumSnd_assoc, sumInr_sumFst_assoc, sumInr_sumSnd_assoc, zero_comp, comp_zero,
      add_zero, zero_add, ← map_comp_assoc, ← map_comp, P.p_idem, Q.p_idem, sumInl_sumFst,
      sumInl_sumSnd, sumInr_sumFst, sumInr_sumSnd, comp_id, map_zero, P.p_idem_assoc,
      Q.p_idem_assoc]
  · simp only [sym_p, LTheory.SymPoincare.sum_p, add_comp, comp_add, assoc, sumInl_sumFst_assoc,
      sumInl_sumSnd_assoc, sumInr_sumFst_assoc, sumInr_sumSnd_assoc, zero_comp, comp_zero,
      add_zero, zero_add, ← map_comp_assoc, ← map_comp, P.p_idem, Q.p_idem, sumInl_sumFst,
      sumInl_sumSnd, sumInr_sumFst, sumInr_sumSnd, comp_id, map_zero, P.p_idem_assoc,
      Q.p_idem_assoc, id_comp]
  · simp only [sym_p, LTheory.SymPoincare.sum_p, add_comp, comp_add, assoc, sumInl_sumFst_assoc,
      sumInl_sumSnd_assoc, sumInr_sumFst_assoc, sumInr_sumSnd_assoc, zero_comp, comp_zero,
      add_zero, zero_add, ← map_comp_assoc, ← map_comp, P.p_idem, Q.p_idem, sumInl_sumFst,
      sumInl_sumSnd, sumInr_sumFst, sumInr_sumSnd, comp_id, map_zero, P.p_idem_assoc,
      Q.p_idem_assoc, map_add]
  · simp only [sym_p, LTheory.SymPoincare.sum_p, add_comp, comp_add, assoc, sumInl_sumFst_assoc,
      sumInl_sumSnd_assoc, sumInr_sumFst_assoc, sumInr_sumSnd_assoc, zero_comp, comp_zero,
      add_zero, zero_add, ← map_comp_assoc, ← map_comp, P.p_idem, Q.p_idem, sumInl_sumFst,
      sumInl_sumSnd, sumInr_sumFst, sumInr_sumSnd, comp_id, map_zero, P.p_idem_assoc,
      Q.p_idem_assoc]
  · simp only [sym_φ, LTheory.SymPoincare.sum_φ, LTheory.SymPoincare.sum_C, dualHom_add, dualHom_comp, add_comp, comp_add, assoc,
      hθ, ← map_comp, ← map_comp_assoc, dualHom_sumFst_dualHom_sumInl_assoc,
      dualHom_sumSnd_dualHom_sumInl_assoc, dualHom_sumFst_dualHom_sumInr_assoc,
      dualHom_sumSnd_dualHom_sumInr_assoc, sumInl_sumFst_assoc, sumInl_sumSnd_assoc,
      sumInr_sumFst_assoc, sumInr_sumSnd_assoc, zero_comp, comp_zero, add_zero, zero_add,
      map_add, map_zero, P.φ_comp_p_assoc, Q.φ_comp_p_assoc, P.φ_comp_p, Q.φ_comp_p,
      LTheory.SymPoincare.dualHom_p_comp_φ_assoc, LTheory.SymPoincare.dualHom_p_comp_φ, id_comp, sumInl_sumFst,
      sumInr_sumSnd, comp_id, dualHom_sumFst_dualHom_sumInl, dualHom_sumSnd_dualHom_sumInr]

end LineData

namespace CZ

variable (A : LTheory.InvCat)

protected abbrev constObj (X : A) : CZ.Obj A := ⟨fun _ ↦ X⟩

private abbrev constFunctor : A ⥤ CZ.Obj A where
  obj := CZ.constObj A
  map {X Y} f := CZ.diag (X := CZ.constObj A X) (Y := CZ.constObj A Y) fun _ ↦ f
  map_id X := diag_id _
  map_comp {X Y Z} f g :=
    (diag_comp_diag (X := CZ.constObj A X) (Y := CZ.constObj A Y) (Z := CZ.constObj A Z) _ _).symm

@[simp] lemma constFunctor_obj (X : A) : (constFunctor A).obj X = CZ.constObj A X := rfl

lemma constFunctor_map {X Y : A} (f : X ⟶ Y) :
    (constFunctor A).map f = CZ.diag (X := CZ.constObj A X) (Y := CZ.constObj A Y) fun _ ↦ f := rfl

protected abbrev const : A ⟶ A.cz where
  F := constFunctor A
  additive := ⟨fun {X Y f g} ↦ diag_add (X := CZ.constObj A X) (Y := CZ.constObj A Y)
    (fun _ ↦ f) (fun _ ↦ g)⟩
  map_star {X Y} f := (star_diag (X := CZ.constObj A X) (Y := CZ.constObj A Y) fun _ ↦ f).symm

variable {A}

private def shiftMat (k : ℤ) (X : A) : CZ.Mat (CZ.constObj A X) (CZ.constObj A X) :=
  fun w v ↦ if w = v + k then 𝟙 X else 0

lemma propLE_shiftMat (k : ℤ) (X : A) : CZ.PropLE (shiftMat k X) k.natAbs := fun w v h ↦ by
  simp only [shiftMat]
  rw [if_neg]
  intro hw
  subst hw
  simp at h

protected def constShift (k : ℤ) (X : A) : CZ.constObj A X ⟶ CZ.constObj A X :=
  CZ.homMk (shiftMat k X) _ (propLE_shiftMat k X)

@[simp] lemma shift_apply (k : ℤ) (X : A) (w v : ℤ) :
    (CZ.constShift k X).1 w v = if w = v + k then 𝟙 X else 0 := rfl

lemma shift_comp_shift (k l : ℤ) (X : A) : CZ.constShift k X ≫ CZ.constShift l X = CZ.constShift (k + l) X := by
  apply CZ.hom_ext; intro w v
  rw [comp_apply, finsum_eq_single _ (v + k) fun u hu ↦ by simp [hu]]
  simp only [shift_apply, if_true, id_comp, add_assoc]

lemma shift_zero (X : A) : CZ.constShift 0 X = 𝟙 _ := by
  apply CZ.hom_ext; intro w v
  rw [shift_apply, id_mat, CZ.matId, CZ.diagMat]
  by_cases h : v = w
  · subst h; simp
  · rw [if_neg (by omega), dif_neg h]

lemma shift_natural (k : ℤ) {X Y : A} (f : X ⟶ Y) :
    (constFunctor A).map f ≫ CZ.constShift k Y = CZ.constShift k X ≫ (constFunctor A).map f := by
  apply CZ.hom_ext; intro w v
  rw [constFunctor_map, diag_comp_apply, comp_diag_apply, shift_apply, shift_apply]
  split_ifs <;> simp

lemma star_shift (k : ℤ) (X : A) : CZ.involution.star (CZ.constShift k X) = CZ.constShift (-k) X := by
  apply CZ.hom_ext; intro w v
  rw [star_apply, shift_apply, shift_apply]
  by_cases h : v = w + k
  · rw [if_pos h, if_pos (by omega), A.inv.star_id]
  · rw [if_neg h, if_neg (by omega), A.inv.star_zero]

variable (A)

protected def lineData : LTheory.LineData A A.cz where
  Δ := CZ.const A
  s :=
    { iso := NatIso.ofComponents
        (fun X ↦ ⟨CZ.constShift 1 X, CZ.constShift (-1) X, by rw [shift_comp_shift]; exact shift_zero X,
          by rw [shift_comp_shift]; exact shift_zero X⟩)
        fun f ↦ shift_natural 1 f
      star_hom := fun X ↦ star_shift 1 X }

@[simp] lemma lineData_Δ_obj (X : A) : ((CZ.lineData A).Δ.F.obj X).obj = fun _ ↦ X := rfl

@[simp] lemma lineData_s_hom (X : A) : (CZ.lineData A).s.iso.hom.app X = CZ.constShift 1 X := rfl

@[simp] lemma lineData_s_inv (X : A) : (CZ.lineData A).s.iso.inv.app X = CZ.constShift (-1) X := rfl

end CZ

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.NegK.KarDiagStatement
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive

protected def KarDiagStatement : Prop :=
  ∀ (G : ℕ → Type) [∀ i, Group (G i)] [∀ i, Fintype (G i)] (T : Set ℕ)
    (X : (LTheory.finSuppFreeQG G T).cz) (p : X ⟶ X), p ≫ p = p → ∀ b : ℕ, CZ.PropLE p.1 b →
    ∃ (Q : (LTheory.finSuppFreeQG G T).cz) (d : ∀ v, Q.obj v ⟶ Q.obj v) (α : X ⟶ Q) (β : Q ⟶ X),
      (∀ v, d v ≫ d v = d v) ∧ α ≫ β = p ∧ β ≫ α = CZ.diag d ∧
      p ≫ α = α ∧ α ≫ CZ.diag d = α ∧ CZ.diag d ≫ β = β ∧ β ≫ p = β ∧
      CZ.PropLE α.1 b ∧ CZ.PropLE β.1 (2 * b)

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.Swindle
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HSFormal.Compression

noncomputable section

namespace InvCat

variable {A B C : LTheory.InvCat}

namespace UnitaryIso

private def whiskerLeft (Θ : C ⟶ A) {Φ Ψ : A ⟶ B} (e : InvCat.UnitaryIso Φ Ψ) :
    InvCat.UnitaryIso (Θ ≫ Φ) (Θ ≫ Ψ) where
  iso := Functor.isoWhiskerLeft Θ.F e.iso
  star_hom X := e.star_hom (Θ.F.obj X)

private def whiskerRight {Φ Ψ : A ⟶ B} (e : InvCat.UnitaryIso Φ Ψ) (Θ : B ⟶ C) :
    InvCat.UnitaryIso (Φ ≫ Θ) (Ψ ≫ Θ) where
  iso := Functor.isoWhiskerRight e.iso Θ.F
  star_hom X := by
    change C.inv.star (Θ.F.map (e.iso.hom.app X)) = Θ.F.map (e.iso.inv.app X)
    rw [← Θ.map_star, e.star_hom]

end UnitaryIso

namespace IsFinSum

variable {ι : Type*} [Fintype ι] {Φ : ι → (A ⟶ B)} {S : A ⟶ B}

private def whiskerLeft (Θ : C ⟶ A) (h : InvCat.IsFinSum Φ S) : InvCat.IsFinSum (fun i ↦ Θ ≫ Φ i) (Θ ≫ S) where
  inc i := Functor.whiskerLeft Θ.F (h.inc i)
  inc_star_self i X := h.inc_star_self i (Θ.F.obj X)
  inc_star_ne i j hij X := h.inc_star_ne i j hij (Θ.F.obj X)
  total X := h.total (Θ.F.obj X)

private def whiskerRight (h : InvCat.IsFinSum Φ S) (Θ : B ⟶ C) : InvCat.IsFinSum (fun i ↦ Φ i ≫ Θ) (S ≫ Θ) where
  inc i := Functor.whiskerRight (h.inc i) Θ.F
  inc_star_self i X := by
    change Θ.F.map _ ≫ C.inv.star (Θ.F.map _) = 𝟙 _
    rw [← Θ.map_star, ← Θ.F.map_comp, h.inc_star_self, Θ.F.map_id]
  inc_star_ne i j hij X := by
    change Θ.F.map _ ≫ C.inv.star (Θ.F.map _) = 0
    rw [← Θ.map_star, ← Θ.F.map_comp, h.inc_star_ne i j hij, Θ.F.map_zero]
  total X := by
    change ∑ i, C.inv.star (Θ.F.map _) ≫ Θ.F.map _ = 𝟙 _
    simp_rw [← Θ.map_star, ← Θ.F.map_comp]
    rw [← Θ.F.map_sum, h.total, Θ.F.map_id]

end IsFinSum

section Sub

variable {U : ObjectProperty A} [LTheory.IsAdditiveSub U] {V : ObjectProperty B} [LTheory.IsAdditiveSub V]

variable (U V) in

private abbrev subHom (Φ : A ⟶ B) (h : ∀ X, U X → V (Φ.F.obj X)) : A.sub U ⟶ B.sub V where
  F := V.lift (U.ι ⋙ Φ.F) fun X ↦ h _ X.2
  additive := { map_add := ObjectProperty.hom_ext _ (Φ.F).map_add }
  map_star f := ObjectProperty.hom_ext _ (Φ.map_star f.hom)

@[simp] lemma subHom_obj_obj (Φ : A ⟶ B) (h : ∀ X, U X → V (Φ.F.obj X)) (X : A.sub U) :
    ((subHom U V Φ h).F.obj X).obj = Φ.F.obj X.obj := rfl

@[simp] lemma subHom_map_hom (Φ : A ⟶ B) (h : ∀ X, U X → V (Φ.F.obj X)) {X Y : A.sub U}
    (f : X ⟶ Y) : ((subHom U V Φ h).F.map f).hom = Φ.F.map f.hom := rfl

private def UnitaryIso.subHom {Φ Ψ : A ⟶ B} (e : InvCat.UnitaryIso Φ Ψ) (hΦ : ∀ X, U X → V (Φ.F.obj X))
    (hΨ : ∀ X, U X → V (Ψ.F.obj X)) : InvCat.UnitaryIso (subHom U V Φ hΦ) (subHom U V Ψ hΨ) where
  iso := NatIso.ofComponents (fun X ↦ ObjectProperty.isoMk _ (e.iso.app X.obj))
    fun f ↦ ObjectProperty.hom_ext _ (e.iso.hom.naturality f.hom)
  star_hom X := ObjectProperty.hom_ext _ (e.star_hom X.obj)

end Sub

end InvCat

namespace CZ

variable {B : LTheory.InvCat}

lemma star_id_apply (X : B.cz) (w v : ℤ) :
    B.inv.star ((𝟙 X : X ⟶ X).1 v w) = (𝟙 X : X ⟶ X).1 w v := by
  by_cases h : v = w
  · subst h; rw [id_apply_self, B.inv.star_id]
  · rw [id_apply_ne X (Ne.symm h), id_apply_ne X h, B.inv.star_zero]

lemma id_comp_apply {X Y : B.cz} (f : X ⟶ Y) (u a : ℤ) :
    ∑ᶠ w, (𝟙 X : X ⟶ X).1 w a ≫ f.1 u w = f.1 u a := by
  rw [← comp_apply, id_comp]

lemma comp_id_apply {X Y : B.cz} (f : X ⟶ Y) (u a : ℤ) :
    ∑ᶠ w, f.1 w a ≫ (𝟙 Y : Y ⟶ Y).1 u w = f.1 u a := by
  rw [← comp_apply, comp_id]

lemma comp_apply_eq_zero {X Y Z : B.cz} (f : X ⟶ Y) (g : Y ⟶ Z) {b : ℕ} (hf : CZ.PropLE f.1 b)
    {u v : ℤ} (h : ∀ w ∈ CZ.window v b, IsZero (Y.obj w)) : (f ≫ g).1 u v = 0 := by
  rw [comp_apply_left f hf]
  exact Finset.sum_eq_zero fun w hw ↦ by rw [(h w hw).eq_of_tgt (f.1 w v) 0, zero_comp]

lemma isZero_of_comp_eq_id {X Y : B.cz} (f : X ⟶ Y) (g : Y ⟶ X) (h : f ≫ g = 𝟙 X) {b : ℕ}
    (hf : CZ.PropLE f.1 b) {v : ℤ} (hv : ∀ w ∈ CZ.window v b, IsZero (Y.obj w)) : IsZero (X.obj v) := by
  rw [IsZero.iff_id_eq_zero, ← id_apply_self, ← h]
  exact comp_apply_eq_zero f g hf hv

private def IsIsometry (σ : ℤ ≃ ℤ) : Prop := ∀ w v, |σ w - σ v| = |w - v|

private abbrev reindexObj (σ : ℤ ≃ ℤ) (X : CZ.Obj B) : CZ.Obj B := ⟨fun v ↦ X.obj (σ v)⟩

lemma PropLE.reindex {σ : ℤ ≃ ℤ} (hσ : IsIsometry σ) {X Y : CZ.Obj B} {f : CZ.Mat X Y} {b : ℕ}
    (hf : CZ.PropLE f b) :
    CZ.PropLE (X := reindexObj σ X) (Y := reindexObj σ Y) (fun w v ↦ f (σ w) (σ v)) b :=
  fun w v h ↦ hf _ _ (by rw [hσ]; exact h)

private def reindexHom {σ : ℤ ≃ ℤ} (hσ : IsIsometry σ) {X Y : CZ.Obj B} (f : X ⟶ Y) :
    reindexObj σ X ⟶ reindexObj σ Y :=
  ⟨fun w v ↦ f.1 (σ w) (σ v), f.2.elim fun _ hb ↦ ⟨_, hb.reindex hσ⟩⟩

lemma id_apply_reindex (σ : ℤ ≃ ℤ) (X : CZ.Obj B) (w v : ℤ) :
    (𝟙 X : X ⟶ X).1 (σ w) (σ v) = (𝟙 (reindexObj σ X) : _ ⟶ _).1 w v := by
  by_cases h : v = w
  · subst h; rw [id_apply_self, id_apply_self]
  · rw [id_apply_ne _ h, id_apply_ne _ fun h' ↦ h (σ.injective h')] <;> rfl

private abbrev reindex (σ : ℤ ≃ ℤ) (hσ : IsIsometry σ) : B.cz ⟶ B.cz where
  F :=
    { obj := reindexObj σ
      map := reindexHom hσ
      map_id X := hom_ext fun w v ↦ id_apply_reindex σ X w v
      map_comp f g := hom_ext fun u v ↦
        (finsum_comp_equiv σ (f := fun w ↦ f.1 w (σ v) ≫ g.1 (σ u) w)).symm }
  additive := ⟨fun {_ _ _ _} ↦ hom_ext fun _ _ ↦ rfl⟩
  map_star _ := rfl

@[simp] lemma reindex_obj_obj (σ : ℤ ≃ ℤ) (hσ : IsIsometry σ) (X : B.cz) (v : ℤ) :
    ((reindex σ hσ).F.obj X).obj v = X.obj (σ v) := rfl

@[simp] lemma reindex_map_apply (σ : ℤ ≃ ℤ) (hσ : IsIsometry σ) {X Y : B.cz} (f : X ⟶ Y)
    (w v : ℤ) : ((reindex σ hσ).F.map f).1 w v = f.1 (σ w) (σ v) := rfl

private def reindexIso {σ τ : ℤ ≃ ℤ} (hσ : IsIsometry σ) (hτ : IsIsometry τ) (c : ℕ)
    (hc : ∀ v, |σ v - τ v| ≤ c) :
    LTheory.InvCat.UnitaryIso (reindex σ hσ : B.cz ⟶ B.cz) (reindex τ hτ) where
  iso := NatIso.ofComponents
    (fun X ↦
      { hom := ⟨fun w v ↦ (𝟙 X : X ⟶ X).1 (τ w) (σ v), c, fun w v h ↦ id_apply_ne X fun h' ↦ by
          have h₁ := hτ w v
          have h₂ := hc v
          have h₃ := abs_sub_comm (τ v) (σ v)
          rw [← h', abs_sub_comm] at h₁
          omega⟩
        inv := ⟨fun w v ↦ (𝟙 X : X ⟶ X).1 (σ w) (τ v), c, fun w v h ↦ id_apply_ne X fun h' ↦ by
          have h₁ := hσ w v
          have h₂ := hc v
          have h₃ := abs_sub_comm (τ v) (σ v)
          rw [← h'] at h₁
          omega⟩
        hom_inv_id := hom_ext fun u v ↦ by
          refine (finsum_comp_equiv τ
            (f := fun w ↦ (𝟙 X : X ⟶ X).1 w (σ v) ≫ (𝟙 X : X ⟶ X).1 (σ u) w)).trans ?_
          rw [← comp_apply, id_comp]
          exact id_apply_reindex σ X u v
        inv_hom_id := hom_ext fun u v ↦ by
          refine (finsum_comp_equiv σ
            (f := fun w ↦ (𝟙 X : X ⟶ X).1 w (τ v) ≫ (𝟙 X : X ⟶ X).1 (τ u) w)).trans ?_
          rw [← comp_apply, id_comp]
          exact id_apply_reindex τ X u v })
    fun {X Y} f ↦ hom_ext fun u v ↦ by
      change ∑ᶠ w, f.1 (σ w) (σ v) ≫ (𝟙 Y : Y ⟶ Y).1 (τ u) (σ w) =
        ∑ᶠ w, (𝟙 X : X ⟶ X).1 (τ w) (σ v) ≫ f.1 (τ u) (τ w)
      rw [finsum_comp_equiv σ (f := fun w ↦ f.1 w (σ v) ≫ (𝟙 Y : Y ⟶ Y).1 (τ u) w),
        finsum_comp_equiv τ (f := fun w ↦ (𝟙 X : X ⟶ X).1 w (σ v) ≫ f.1 (τ u) w),
        comp_id_apply, id_comp_apply]
  star_hom X := hom_ext fun w v ↦ star_id_apply X _ _

variable (B) in

protected def posHalf : ObjectProperty B.cz := fun X ↦ ∃ c : ℤ, ∀ v < c, IsZero (X.obj v)

variable (B) in

protected def negHalf : ObjectProperty B.cz := fun X ↦ ∃ c : ℤ, ∀ v, c < v → IsZero (X.obj v)

lemma posHalf_of_comp_eq_id {X Y : B.cz} (f : X ⟶ Y) (g : Y ⟶ X) (h : f ≫ g = 𝟙 X)
    (hY : CZ.posHalf B Y) : CZ.posHalf B X := by
  obtain ⟨c, hc⟩ := hY
  obtain ⟨b, hb⟩ := f.2
  exact ⟨c - b, fun v hv ↦ isZero_of_comp_eq_id f g h hb fun w hw ↦ hc w <| by
    simp only [CZ.window, Finset.mem_Icc] at hw; omega⟩

lemma negHalf_of_comp_eq_id {X Y : B.cz} (f : X ⟶ Y) (g : Y ⟶ X) (h : f ≫ g = 𝟙 X)
    (hY : CZ.negHalf B Y) : CZ.negHalf B X := by
  obtain ⟨c, hc⟩ := hY
  obtain ⟨b, hb⟩ := f.2
  exact ⟨c + b, fun v hv ↦ isZero_of_comp_eq_id f g h hb fun w hw ↦ hc w <| by
    simp only [CZ.window, Finset.mem_Icc] at hw; omega⟩

open ZeroObject in
protected instance : LTheory.IsAdditiveSub (CZ.posHalf B) where
  of_iso e h := posHalf_of_comp_eq_id e.inv e.hom e.inv_hom_id h
  exists_zero := ⟨CZ.zeroObj, isZero_of_forall fun _ ↦ isZero_zero _, 0, fun _ _ ↦ isZero_zero _⟩
  biprod_mem {X Y} b hb hX hY := by
    obtain ⟨c₁, h₁⟩ := hX
    obtain ⟨c₂, h₂⟩ := hY
    obtain ⟨b₁, hb₁⟩ := b.fst.2
    obtain ⟨b₂, hb₂⟩ := b.snd.2
    refine ⟨min (c₁ - b₁) (c₂ - b₂), fun v hv ↦ ?_⟩
    rw [IsZero.iff_id_eq_zero, ← id_apply_self, ← IsBilimit.binary_total hb, add_apply,
      comp_apply_eq_zero _ _ hb₁ fun w hw ↦ h₁ w ?_, comp_apply_eq_zero _ _ hb₂ fun w hw ↦ h₂ w ?_,
      add_zero] <;>
    · simp only [CZ.window, Finset.mem_Icc] at hw; omega

open ZeroObject in
protected instance : LTheory.IsAdditiveSub (CZ.negHalf B) where
  of_iso e h := negHalf_of_comp_eq_id e.inv e.hom e.inv_hom_id h
  exists_zero := ⟨CZ.zeroObj, isZero_of_forall fun _ ↦ isZero_zero _, 0, fun _ _ ↦ isZero_zero _⟩
  biprod_mem {X Y} b hb hX hY := by
    obtain ⟨c₁, h₁⟩ := hX
    obtain ⟨c₂, h₂⟩ := hY
    obtain ⟨b₁, hb₁⟩ := b.fst.2
    obtain ⟨b₂, hb₂⟩ := b.snd.2
    refine ⟨max (c₁ + b₁) (c₂ + b₂), fun v hv ↦ ?_⟩
    rw [IsZero.iff_id_eq_zero, ← id_apply_self, ← IsBilimit.binary_total hb, add_apply,
      comp_apply_eq_zero _ _ hb₁ fun w hw ↦ h₁ w ?_, comp_apply_eq_zero _ _ hb₂ fun w hw ↦ h₂ w ?_,
      add_zero] <;>
    · simp only [CZ.window, Finset.mem_Icc] at hw; omega

protected instance : (CZ.posHalf B).IsStableUnderRetracts where
  of_retract r h := posHalf_of_comp_eq_id r.i r.r r.retract h

protected instance : (CZ.negHalf B).IsStableUnderRetracts where
  of_retract r h := negHalf_of_comp_eq_id r.i r.r r.retract h

namespace Tower

variable {B : LTheory.InvCat} (x : ℤ → B) (s : ℤ)

protected def ub (P Q : B) : LTheory.UnitaryBicone B.inv P Q := (B.unitary P Q).some

open ZeroObject in

protected abbrev obj : ℕ → B
  | 0 => 0
  | n + 1 => (Tower.ub (x (s + n)) (Tower.obj n)).pt

protected def inc : ∀ (n : ℕ) (u : ℤ), x u ⟶ Tower.obj x s n
  | 0, _ => 0
  | n + 1, u => if h : u = s + n then eqToHom (congrArg x h) ≫ (Tower.ub (x (s + n)) (Tower.obj x s n)).inl
      else Tower.inc n u ≫ (Tower.ub (x (s + n)) (Tower.obj x s n)).inr

lemma inc_succ_self (n : ℕ) : Tower.inc x s (n + 1) (s + n) = (Tower.ub (x (s + n)) (Tower.obj x s n)).inl := by
  simp [Tower.inc]

lemma inc_succ_ne (n : ℕ) {u : ℤ} (h : u ≠ s + n) :
    Tower.inc x s (n + 1) u = Tower.inc x s n u ≫ (Tower.ub (x (s + n)) (Tower.obj x s n)).inr := by
  simp [Tower.inc, h]

lemma inc_eq_zero : ∀ (n : ℕ) {u : ℤ}, u < s ∨ s + n ≤ u → Tower.inc x s n u = 0
  | 0, _, _ => rfl
  | n + 1, u, h => by
    rw [inc_succ_ne x s n (by push_cast at h; omega), inc_eq_zero n (by push_cast at h; omega),
      zero_comp]

lemma inc_star_self : ∀ (n : ℕ) {u : ℤ}, s ≤ u → u < s + n →
    Tower.inc x s n u ≫ B.inv.star (Tower.inc x s n u) = 𝟙 _
  | 0, _, h₁, h₂ => by simp at h₂; omega
  | n + 1, u, h₁, h₂ => by
    by_cases hu : u = s + n
    · subst hu
      rw [inc_succ_self, (Tower.ub _ _).star_inl, (Tower.ub _ _).inl_fst]
    · rw [inc_succ_ne x s n hu, B.inv.star_comp, (Tower.ub _ _).star_inr, assoc,
        (Tower.ub _ _).inr_snd_assoc, inc_star_self n h₁ (by push_cast at h₂; omega)]

lemma inc_star_ne : ∀ (n : ℕ) {u u' : ℤ}, u ≠ u' → Tower.inc x s n u ≫ B.inv.star (Tower.inc x s n u') = 0
  | 0, _, _, _ => zero_comp
  | n + 1, u, u', h => by
    by_cases hu : u = s + n
    · subst hu
      rw [inc_succ_self, inc_succ_ne x s n (Ne.symm h), B.inv.star_comp, (Tower.ub _ _).star_inr,
        (Tower.ub _ _).inl_snd_assoc, zero_comp]
    · by_cases hu' : u' = s + n
      · subst hu'
        rw [inc_succ_self, inc_succ_ne x s n hu, (Tower.ub _ _).star_inl, assoc, (Tower.ub _ _).inr_fst,
          comp_zero]
      · rw [inc_succ_ne x s n hu, inc_succ_ne x s n hu', B.inv.star_comp, (Tower.ub _ _).star_inr,
          assoc, (Tower.ub _ _).inr_snd_assoc, inc_star_ne n h]

open ZeroObject in
lemma total : ∀ n : ℕ,
    ∑ u ∈ Finset.Ico s (s + n), B.inv.star (Tower.inc x s n u) ≫ Tower.inc x s n u = 𝟙 _
  | 0 => by
    rw [Nat.cast_zero, add_zero, Finset.Ico_self, Finset.sum_empty]
    exact (isZero_zero B).eq_of_src _ _
  | n + 1 => by
    have hI : Finset.Ico s (s + ((n + 1 : ℕ) : ℤ)) = insert (s + n) (Finset.Ico s (s + n)) := by
      ext u; simp only [Finset.mem_Ico, Finset.mem_insert]; push_cast; omega
    rw [hI, Finset.sum_insert (by simp), inc_succ_self, (Tower.ub _ _).star_inl]
    rw [Finset.sum_congr rfl fun u hu ↦ by
      rw [inc_succ_ne x s n (by simp only [Finset.mem_Ico] at hu; omega), B.inv.star_comp,
        (Tower.ub _ _).star_inr, assoc, ← assoc (B.inv.star _)]]
    rw [← comp_sum, ← sum_comp, total n, id_comp]
    exact IsBilimit.binary_total (Tower.ub _ _).isBilimit

end Tower

lemma comp_congr_index {P Q : B} {Y : ℤ → B} (F : ∀ a, P ⟶ Y a) (G : ∀ a, Y a ⟶ Q) {a b : ℤ}
    (h : a = b) : F a ≫ G a = F b ≫ G b := by
  subst h; rfl

lemma sum_window_shift {M : Type*} [AddCommMonoid M] (F : ℤ → M) (b : ℕ) (u v : ℤ) :
    ∑ w ∈ CZ.window v b, F (u + (w - v)) = ∑ w ∈ CZ.window u b, F w :=
  Finset.sum_equiv (Equiv.addRight (u - v))
    (fun w ↦ by simp only [CZ.window, Finset.mem_Icc, Equiv.coe_addRight]; omega)
    fun w _ ↦ by simp only [Equiv.coe_addRight]; congr 1; ring

private def shiftEquiv : ℤ ≃ ℤ := Equiv.subRight 1

lemma isIsometry_shiftEquiv : IsIsometry shiftEquiv := fun w v ↦ by
  change |(w - 1) - (v - 1)| = |w - v|
  rw [sub_sub_sub_cancel_right]

private def reflEquiv : ℤ ≃ ℤ := Equiv.neg ℤ

lemma isIsometry_reflEquiv : IsIsometry reflEquiv := fun w v ↦ by
  simp only [reflEquiv, Equiv.neg_apply, neg_sub_neg, abs_sub_comm]

lemma isIsometry_refl : IsIsometry (Equiv.refl ℤ) := fun _ _ ↦ rfl

variable (B) in

private abbrev shift : B.cz ⟶ B.cz := reindex shiftEquiv isIsometry_shiftEquiv

variable (B) in

private def reflection : B.cz ⟶ B.cz := reindex reflEquiv isIsometry_reflEquiv

variable (B) in

private def shiftIso : LTheory.InvCat.UnitaryIso (shift B) (𝟙 B.cz) :=
  reindexIso isIsometry_shiftEquiv isIsometry_refl 1 fun v ↦ by simp [shiftEquiv]

variable (B) in

private def reflectionIso : LTheory.InvCat.UnitaryIso (reflection B ≫ reflection B) (𝟙 B.cz) :=
  reindexIso (σ := reflEquiv.trans reflEquiv)
    (fun w v ↦ by simp [reflEquiv]) isIsometry_refl 0 fun v ↦ by simp [reflEquiv]

end CZ

protected abbrev InvCat.czPos (B : LTheory.InvCat) : LTheory.InvCat := B.cz.sub (CZ.posHalf B)

protected abbrev InvCat.czNeg (B : LTheory.InvCat) : LTheory.InvCat := B.cz.sub (CZ.negHalf B)

namespace CZ

variable (B : LTheory.InvCat)

private abbrev posShift : B.czPos ⟶ B.czPos :=
  LTheory.InvCat.subHom _ _ (shift B) fun _ ⟨c, hc⟩ ↦ ⟨c + 1, fun v hv ↦ hc (v - 1) (by omega)⟩

private def posShiftIso : LTheory.InvCat.UnitaryIso (posShift B) (𝟙 B.czPos) :=
  LTheory.InvCat.UnitaryIso.subHom (shiftIso B) _ fun _ h ↦ h

private def negToPos : B.czNeg ⟶ B.czPos :=
  LTheory.InvCat.subHom _ _ (reflection B) fun _ ⟨c, hc⟩ ↦ ⟨-c, fun v hv ↦ hc (-v) (by omega)⟩

private def posToNeg : B.czPos ⟶ B.czNeg :=
  LTheory.InvCat.subHom _ _ (reflection B) fun _ ⟨c, hc⟩ ↦ ⟨-c, fun v hv ↦ hc (-v) (by omega)⟩

private def negToPosToNegIso : LTheory.InvCat.UnitaryIso (negToPos B ≫ posToNeg B) (𝟙 B.czNeg) :=
  LTheory.InvCat.UnitaryIso.subHom (reflectionIso B)
    (fun X h ↦ ((negToPos B ≫ posToNeg B).F.obj ⟨X, h⟩).2) fun _ h ↦ h

private def posToNegToPosIso : LTheory.InvCat.UnitaryIso (posToNeg B ≫ negToPos B) (𝟙 B.czPos) :=
  LTheory.InvCat.UnitaryIso.subHom (reflectionIso B)
    (fun X h ↦ ((posToNeg B ≫ negToPos B).F.obj ⟨X, h⟩).2) fun _ h ↦ h

namespace PosSwindle

variable {B : LTheory.InvCat}

private def start (X : B.czPos) : ℤ := Classical.choose X.property

lemma isZero_of_lt_start (X : B.czPos) {v : ℤ} (h : v < start X) : IsZero (X.obj.obj v) :=
  Classical.choose_spec X.property v h

private def len (X : B.czPos) (v : ℤ) : ℕ := (v - start X + 1).toNat

protected def pt (X : B.czPos) (v : ℤ) : B := Tower.obj X.obj.obj (start X) (len X v)

protected def ι (X : B.czPos) (v u : ℤ) : X.obj.obj u ⟶ PosSwindle.pt X v :=
  Tower.inc X.obj.obj (start X) (len X v) u

protected def π (X : B.czPos) (v u : ℤ) : PosSwindle.pt X v ⟶ X.obj.obj u := B.inv.star (PosSwindle.ι X v u)

lemma star_π (X : B.czPos) (v u : ℤ) : B.inv.star (PosSwindle.π X v u) = PosSwindle.ι X v u := B.inv.star_star _

lemma ι_eq_zero (X : B.czPos) {v u : ℤ} (h : u < start X ∨ v < u) : PosSwindle.ι X v u = 0 :=
  Tower.inc_eq_zero _ _ _ (by unfold len; omega)

lemma π_eq_zero (X : B.czPos) {v u : ℤ} (h : u < start X ∨ v < u) : PosSwindle.π X v u = 0 := by
  rw [PosSwindle.π, ι_eq_zero X h, B.inv.star_zero]

lemma ι_π_self (X : B.czPos) {v u : ℤ} (h : u ≤ v) : PosSwindle.ι X v u ≫ PosSwindle.π X v u = 𝟙 _ := by
  by_cases hu : start X ≤ u
  · exact Tower.inc_star_self _ _ _ hu (by unfold len; omega)
  · exact (isZero_of_lt_start X (not_le.mp hu)).eq_of_src _ _

lemma ι_π_ne (X : B.czPos) (v : ℤ) {u u' : ℤ} (h : u ≠ u') : PosSwindle.ι X v u ≫ PosSwindle.π X v u' = 0 :=
  Tower.inc_star_ne _ _ _ h

lemma total (X : B.czPos) (v : ℤ) (T : Finset ℤ) (hT : ∀ u, start X ≤ u → u ≤ v → u ∈ T) :
    ∑ u ∈ T, PosSwindle.π X v u ≫ PosSwindle.ι X v u = 𝟙 _ := by
  have hsub : Finset.Ico (start X) (start X + len X v) ⊆ T := fun u hu ↦ by
    simp only [Finset.mem_Ico] at hu
    exact hT u hu.1 (by unfold len at hu; omega)
  rw [← Finset.sum_subset hsub fun u _ hu ↦ ?_]
  · exact Tower.total _ _ _
  · simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hu
    rw [ι_eq_zero X (by unfold len at hu; omega), comp_zero]

lemma isZero_pt (X : B.czPos) {v : ℤ} (h : v < start X) : IsZero (PosSwindle.pt X v) := by
  have : len X v = 0 := by unfold len; omega
  rw [PosSwindle.pt, this]
  exact isZero_zero B

lemma ι_comp_sum (X : B.czPos) {w a : ℤ} (ha : a ≤ w) (T : Finset ℤ)
    (hT : start X ≤ a → a ∈ T) {Q : B} (G : ∀ u, X.obj.obj u ⟶ Q) :
    PosSwindle.ι X w a ≫ ∑ u ∈ T, PosSwindle.π X w u ≫ G u = G a := by
  by_cases hs : start X ≤ a
  · rw [comp_sum, Finset.sum_eq_single a
      (fun u _ hu ↦ by rw [← assoc, ι_π_ne X w (Ne.symm hu), zero_comp])
      (fun h ↦ absurd (hT hs) h), ← assoc, ι_π_self X ha, id_comp]
  · exact (isZero_of_lt_start X (not_le.mp hs)).eq_of_src _ _

private abbrev sigmaObj (X : B.czPos) : (CZ.posHalf B).FullSubcategory :=
  ⟨⟨fun v ↦ PosSwindle.pt X v⟩, start X, fun _ h ↦ isZero_pt X h⟩

private def sigmaMat {X Y : B.czPos} (f : X ⟶ Y) : CZ.Mat (sigmaObj X).obj (sigmaObj Y).obj :=
  fun w v ↦ ∑ u ∈ Finset.Icc (start X) v,
    PosSwindle.π X v u ≫ f.hom.1 (u + (w - v)) u ≫ PosSwindle.ι Y w (u + (w - v))

lemma sigmaMat_eq {X Y : B.czPos} (f : X ⟶ Y) (w v : ℤ) (T : Finset ℤ)
    (hT : ∀ u, start X ≤ u → u ≤ v → u ∈ T) :
    sigmaMat f w v = ∑ u ∈ T, PosSwindle.π X v u ≫ f.hom.1 (u + (w - v)) u ≫ PosSwindle.ι Y w (u + (w - v)) :=
  Finset.sum_subset (fun u hu ↦ by simp only [Finset.mem_Icc] at hu; exact hT u hu.1 hu.2)
    fun u _ hu ↦ by
      rw [π_eq_zero X (by simp only [Finset.mem_Icc, not_and_or, not_le] at hu; omega),
        zero_comp]

lemma propLE_sigmaMat {X Y : B.czPos} (f : X ⟶ Y) {b : ℕ} (hf : CZ.PropLE f.hom.1 b) :
    CZ.PropLE (sigmaMat f) b := fun w v h ↦ Finset.sum_eq_zero fun u _ ↦ by
  rw [hf _ _ (by rwa [show u + (w - v) - u = w - v by ring]), zero_comp, comp_zero]

private def sigmaHom {X Y : B.czPos} (f : X ⟶ Y) : sigmaObj X ⟶ sigmaObj Y :=
  ObjectProperty.homMk ⟨sigmaMat f, f.hom.2.elim fun _ hb ↦ ⟨_, propLE_sigmaMat f hb⟩⟩

@[simp] lemma sigmaHom_apply {X Y : B.czPos} (f : X ⟶ Y) (w v : ℤ) :
    (sigmaHom f).hom.1 w v = sigmaMat f w v := rfl

lemma sigmaHom_id (X : B.czPos) : sigmaHom (𝟙 X) = 𝟙 (sigmaObj X) := by
  apply ObjectProperty.hom_ext; apply CZ.hom_ext; intro w v
  change ∑ u ∈ Finset.Icc (start X) v, PosSwindle.π X v u ≫ (𝟙 X.obj : X.obj ⟶ X.obj).1 (u + (w - v)) u ≫
    PosSwindle.ι X w (u + (w - v)) = (𝟙 (sigmaObj X).obj : _ ⟶ _).1 w v
  by_cases h : v = w
  · subst h
    rw [id_apply_self]
    refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans
      (total X v _ fun u h₁ h₂ ↦ Finset.mem_Icc.mpr ⟨h₁, h₂⟩)
    rw [comp_congr_index (fun a ↦ (𝟙 X.obj : X.obj ⟶ X.obj).1 a u) (PosSwindle.ι X v)
      (show u + (v - v) = u by ring), id_apply_self, id_comp]
  · rw [id_apply_ne _ h]
    exact Finset.sum_eq_zero fun u _ ↦ by
      rw [id_apply_ne _ (show u ≠ u + (w - v) by omega), zero_comp, comp_zero]

lemma sigmaHom_comp {X Y Z : B.czPos} (f : X ⟶ Y) (g : Y ⟶ Z) :
    sigmaHom (f ≫ g) = sigmaHom f ≫ sigmaHom g := by
  obtain ⟨b, hb⟩ := f.hom.2
  apply ObjectProperty.hom_ext; apply CZ.hom_ext; intro t v
  change sigmaMat (f ≫ g) t v = ((sigmaHom f).hom ≫ (sigmaHom g).hom).1 t v
  rw [comp_apply_left _ (propLE_sigmaMat f hb)]
  have key (w : ℤ) : (sigmaHom f).hom.1 w v ≫ (sigmaHom g).hom.1 t w =
      ∑ u ∈ Finset.Icc (start X) v, PosSwindle.π X v u ≫
        (f.hom.1 (u + (w - v)) u ≫ g.hom.1 (u + (t - v)) (u + (w - v))) ≫ PosSwindle.ι Z t (u + (t - v)) := by
    rw [sigmaHom_apply, sigmaHom_apply, sigmaMat, sum_comp]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    simp only [Finset.mem_Icc] at hu
    rw [assoc, assoc, sigmaMat, ι_comp_sum Y (a := u + (w - v)) (by omega) _
      (fun h ↦ Finset.mem_Icc.mpr ⟨h, by omega⟩)
      (fun u' ↦ g.hom.1 (u' + (t - w)) u' ≫ PosSwindle.ι Z t (u' + (t - w))),
      comp_congr_index (fun a ↦ g.hom.1 a (u + (w - v))) (PosSwindle.ι Z t)
        (show u + (w - v) + (t - w) = u + (t - v) by ring)]
    simp only [assoc]
  rw [Finset.sum_congr rfl fun w _ ↦ key w, Finset.sum_comm, sigmaMat]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← comp_sum, ← sum_comp]
  congr 2
  rw [sum_window_shift (fun w' ↦ f.hom.1 w' u ≫ g.hom.1 (u + (t - v)) w') b u v]
  exact comp_apply_left f.hom hb g.hom _ _

lemma sigmaHom_star {X Y : B.czPos} (f : X ⟶ Y) :
    sigmaHom (B.czPos.inv.star f) = B.czPos.inv.star (sigmaHom f) := by
  apply ObjectProperty.hom_ext; apply CZ.hom_ext; intro w v
  change ∑ u ∈ Finset.Icc (start Y) v,
      PosSwindle.π Y v u ≫ B.inv.star (f.hom.1 u (u + (w - v))) ≫ PosSwindle.ι X w (u + (w - v)) =
    B.inv.star (∑ u ∈ Finset.Icc (start X) w,
      PosSwindle.π X w u ≫ f.hom.1 (u + (v - w)) u ≫ PosSwindle.ι Y v (u + (v - w)))
  rw [star_finsetSum]
  simp only [B.inv.star_comp, star_π, assoc]
  change _ = ∑ u ∈ Finset.Icc (start X) w,
    PosSwindle.π Y v (u + (v - w)) ≫ B.inv.star (f.hom.1 (u + (v - w)) u) ≫ PosSwindle.ι X w u
  have h₁ : ∑ u ∈ Finset.Icc (start Y) v,
        PosSwindle.π Y v u ≫ B.inv.star (f.hom.1 u (u + (w - v))) ≫ PosSwindle.ι X w (u + (w - v)) =
      ∑ u ∈ Finset.Icc (min (start Y) (start X + (v - w))) v,
        PosSwindle.π Y v u ≫ B.inv.star (f.hom.1 u (u + (w - v))) ≫ PosSwindle.ι X w (u + (w - v)) :=
    Finset.sum_subset (fun u hu ↦ by simp only [Finset.mem_Icc] at hu ⊢; omega)
      fun u _ hu ↦ by
        rw [π_eq_zero Y (by simp only [Finset.mem_Icc, not_and_or, not_le] at hu; omega),
          zero_comp]
  have h₂ : ∑ u ∈ Finset.Icc (start X) w,
        PosSwindle.π Y v (u + (v - w)) ≫ B.inv.star (f.hom.1 (u + (v - w)) u) ≫ PosSwindle.ι X w u =
      ∑ u ∈ Finset.Icc (min (start Y) (start X + (v - w)) + (w - v)) w,
        PosSwindle.π Y v (u + (v - w)) ≫ B.inv.star (f.hom.1 (u + (v - w)) u) ≫ PosSwindle.ι X w u :=
    Finset.sum_subset (fun u hu ↦ by simp only [Finset.mem_Icc] at hu ⊢; omega)
      fun u hu hu' ↦ by
        simp only [Finset.mem_Icc] at hu hu'
        rw [ι_eq_zero X (by omega), comp_zero, comp_zero]
  rw [h₁, h₂]
  symm
  refine Finset.sum_equiv (Equiv.addRight (v - w))
    (fun u ↦ by simp only [Finset.mem_Icc, Equiv.coe_addRight]; omega) fun u _ ↦ ?_
  simp only [Equiv.coe_addRight]
  rw [← assoc, ← assoc, comp_congr_index (fun b ↦ PosSwindle.π Y v (u + (v - w)) ≫
      B.inv.star (f.hom.1 (u + (v - w)) b)) (PosSwindle.ι X w) (show u = u + (v - w) + (w - v) by ring)]

variable (B) in

private def sigma : B.czPos ⟶ B.czPos where
  F :=
    { obj := sigmaObj
      map := sigmaHom
      map_id := sigmaHom_id
      map_comp := sigmaHom_comp }
  additive := ⟨fun {X Y f g} ↦ ObjectProperty.hom_ext _ <| hom_ext fun w v ↦ by
    change sigmaMat (f + g) w v = sigmaMat f w v + sigmaMat g w v
    simp only [sigmaMat, ← Finset.sum_add_distrib, ← add_comp, ← comp_add]
    rfl⟩
  map_star := sigmaHom_star

private def d₀ (X : B.czPos) : X.obj ⟶ (sigmaObj X).obj := CZ.diag fun v ↦ PosSwindle.ι X v v

protected def J (X : B.czPos) (v : ℤ) : PosSwindle.pt X (v - 1) ⟶ PosSwindle.pt X v :=
  ∑ u ∈ Finset.Icc (start X) (v - 1), PosSwindle.π X (v - 1) u ≫ PosSwindle.ι X v u

private def d₁ (X : B.czPos) : ((posShift B).F.obj (sigmaObj X)).obj ⟶ (sigmaObj X).obj :=
  CZ.diag fun v ↦ PosSwindle.J X v

lemma star_J (X : B.czPos) (v : ℤ) :
    B.inv.star (PosSwindle.J X v) = ∑ u ∈ Finset.Icc (start X) (v - 1), PosSwindle.π X v u ≫ PosSwindle.ι X (v - 1) u := by
  rw [PosSwindle.J, star_finsetSum]
  simp only [B.inv.star_comp, star_π]
  rfl

lemma J_star_J (X : B.czPos) (v : ℤ) : PosSwindle.J X v ≫ B.inv.star (PosSwindle.J X v) = 𝟙 _ := by
  rw [star_J, PosSwindle.J, sum_comp]
  refine (Finset.sum_congr rfl fun u hu ↦ ?_).trans
    (total X (v - 1) _ fun u h₁ h₂ ↦ Finset.mem_Icc.mpr ⟨h₁, h₂⟩)
  simp only [Finset.mem_Icc] at hu
  rw [assoc, ι_comp_sum X (by omega) _ (fun _ ↦ Finset.mem_Icc.mpr hu) (fun u' ↦ PosSwindle.ι X (v - 1) u')]

lemma ι_star_J (X : B.czPos) (v : ℤ) : PosSwindle.ι X v v ≫ B.inv.star (PosSwindle.J X v) = 0 := by
  rw [star_J, comp_sum]
  exact Finset.sum_eq_zero fun u hu ↦ by
    simp only [Finset.mem_Icc] at hu
    rw [← assoc, ι_π_ne X v (by omega), zero_comp]

lemma J_π (X : B.czPos) (v : ℤ) : PosSwindle.J X v ≫ PosSwindle.π X v v = 0 := by
  rw [PosSwindle.J, sum_comp]
  exact Finset.sum_eq_zero fun u hu ↦ by
    simp only [Finset.mem_Icc] at hu
    rw [assoc, ι_π_ne X v (by omega), comp_zero]

lemma total_J (X : B.czPos) (v : ℤ) :
    B.inv.star (PosSwindle.J X v) ≫ PosSwindle.J X v + PosSwindle.π X v v ≫ PosSwindle.ι X v v = 𝟙 _ := by
  have h : B.inv.star (PosSwindle.J X v) ≫ PosSwindle.J X v =
      ∑ u ∈ Finset.Icc (start X) (v - 1), PosSwindle.π X v u ≫ PosSwindle.ι X v u := by
    rw [star_J, sum_comp]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    simp only [Finset.mem_Icc] at hu
    rw [assoc, PosSwindle.J, ι_comp_sum X (w := v - 1) (by omega) _ (fun _ ↦ Finset.mem_Icc.mpr hu)
      (fun u' ↦ PosSwindle.ι X v u')]
  rw [h, add_comm, ← Finset.sum_insert (s := Finset.Icc (start X) (v - 1))
    (f := fun u ↦ PosSwindle.π X v u ≫ PosSwindle.ι X v u) (by simp)]
  exact total X v _ fun u h₁ h₂ ↦ by
    simp only [Finset.mem_insert, Finset.mem_Icc]; omega

variable (B) in

private def inc₀ : (𝟙 B.czPos : B.czPos ⟶ B.czPos).F ⟶ (sigma B).F where
  app X := ObjectProperty.homMk (d₀ X)
  naturality X Y f := ObjectProperty.hom_ext _ <| hom_ext fun w v ↦ by
    change (f.hom ≫ d₀ Y).1 w v = (d₀ X ≫ (sigmaHom f).hom).1 w v
    rw [d₀, d₀, comp_diag_apply, diag_comp_apply, sigmaHom_apply, sigmaMat,
      ι_comp_sum X le_rfl _ (fun h ↦ Finset.mem_Icc.mpr ⟨h, le_rfl⟩)
        (fun u ↦ f.hom.1 (u + (w - v)) u ≫ PosSwindle.ι Y w (u + (w - v)))]
    exact comp_congr_index (fun a ↦ f.hom.1 a v) (PosSwindle.ι Y w) (by ring)

variable (B) in

private def inc₁ : (sigma B ≫ posShift B).F ⟶ (sigma B).F where
  app X := ObjectProperty.homMk (d₁ X)
  naturality X Y f := ObjectProperty.hom_ext _ <| hom_ext fun w v ↦ by
    change ((shift B).F.map (sigmaHom f).hom ≫ d₁ Y).1 w v = (d₁ X ≫ (sigmaHom f).hom).1 w v
    erw [d₁, d₁, comp_diag_apply, diag_comp_apply, sigmaHom_apply]
    change sigmaMat f (w - 1) (v - 1) ≫ PosSwindle.J Y w = PosSwindle.J X v ≫ sigmaMat f w v
    have lhs : sigmaMat f (w - 1) (v - 1) ≫ PosSwindle.J Y w = ∑ u ∈ Finset.Icc (start X) (v - 1),
        PosSwindle.π X (v - 1) u ≫ f.hom.1 (u + (w - v)) u ≫ PosSwindle.ι Y w (u + (w - v)) := by
      rw [sigmaMat, sum_comp]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      simp only [Finset.mem_Icc] at hu
      rw [assoc, assoc, PosSwindle.J, ι_comp_sum Y (by omega) _
        (fun h ↦ Finset.mem_Icc.mpr ⟨h, by omega⟩) (fun u' ↦ PosSwindle.ι Y w u'),
        comp_congr_index (fun a ↦ f.hom.1 a u) (PosSwindle.ι Y w)
          (show u + (w - 1 - (v - 1)) = u + (w - v) by ring)]
    have rhs : PosSwindle.J X v ≫ sigmaMat f w v = ∑ u ∈ Finset.Icc (start X) (v - 1),
        PosSwindle.π X (v - 1) u ≫ f.hom.1 (u + (w - v)) u ≫ PosSwindle.ι Y w (u + (w - v)) := by
      rw [PosSwindle.J, sum_comp]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      simp only [Finset.mem_Icc] at hu
      rw [assoc, sigmaMat, ι_comp_sum X (by omega) _
        (fun h ↦ Finset.mem_Icc.mpr ⟨h, by omega⟩)
        (fun u' ↦ f.hom.1 (u' + (w - v)) u' ≫ PosSwindle.ι Y w (u' + (w - v)))]
    rw [lhs, rhs]

lemma inc₀_star_self (X : B.czPos) :
    (inc₀ B).app X ≫ B.czPos.inv.star ((inc₀ B).app X) = 𝟙 _ :=
  ObjectProperty.hom_ext _ <| by
    change d₀ X ≫ CZ.involution.star (d₀ X) = 𝟙 X.obj
    rw [d₀, star_diag, diag_comp_diag, ← diag_id]
    exact diag_ext fun v ↦ ι_π_self X le_rfl

lemma inc₁_star_self (X : B.czPos) :
    (inc₁ B).app X ≫ B.czPos.inv.star ((inc₁ B).app X) = 𝟙 _ :=
  ObjectProperty.hom_ext _ <| by
    change d₁ X ≫ CZ.involution.star (d₁ X) = 𝟙 _
    erw [d₁, star_diag, diag_comp_diag, ← diag_id]
    exact diag_ext fun v ↦ J_star_J X v

lemma inc₀_star_inc₁ (X : B.czPos) :
    (inc₀ B).app X ≫ B.czPos.inv.star ((inc₁ B).app X) = 0 :=
  ObjectProperty.hom_ext _ <| by
    change d₀ X ≫ CZ.involution.star (d₁ X) = 0
    erw [d₀, d₁, star_diag, diag_comp_diag, ← diag_zero]
    exact diag_ext fun v ↦ ι_star_J X v

lemma inc₁_star_inc₀ (X : B.czPos) :
    (inc₁ B).app X ≫ B.czPos.inv.star ((inc₀ B).app X) = 0 :=
  ObjectProperty.hom_ext _ <| by
    change d₁ X ≫ CZ.involution.star (d₀ X) = 0
    erw [d₀, d₁, star_diag, diag_comp_diag, ← diag_zero]
    exact diag_ext fun v ↦ J_π X v

lemma total_inc (X : B.czPos) :
    B.czPos.inv.star ((inc₁ B).app X) ≫ (inc₁ B).app X +
      B.czPos.inv.star ((inc₀ B).app X) ≫ (inc₀ B).app X = 𝟙 _ :=
  ObjectProperty.hom_ext _ <| by
    change CZ.involution.star (d₁ X) ≫ d₁ X + CZ.involution.star (d₀ X) ≫ d₀ X = 𝟙 _
    erw [d₀, d₁, star_diag, star_diag, diag_comp_diag, diag_comp_diag, ← diag_add, ← diag_id]
    exact diag_ext fun v ↦ total_J X v

variable (B) in

protected def summand (b : Bool) : B.czPos ⟶ B.czPos := cond b (sigma B ≫ posShift B) (𝟙 B.czPos)

variable (B) in

protected def isFinSum : LTheory.InvCat.IsFinSum (PosSwindle.summand B) (sigma B) where
  inc b := match b with
    | false => inc₀ B
    | true => inc₁ B
  inc_star_self b X := by
    cases b
    · exact inc₀_star_self X
    · exact inc₁_star_self X
  inc_star_ne b b' h X := by
    cases b <;> cases b'
    · exact absurd rfl h
    · exact inc₀_star_inc₁ X
    · exact inc₁_star_inc₀ X
    · exact absurd rfl h
  total X := by
    rw [Fintype.sum_bool]
    exact total_inc X

end PosSwindle

end CZ

protected structure InvCat.Swindle (A : LTheory.InvCat) where
  
  sum : A ⟶ A
  
  shift : A ⟶ A
  shiftIso : LTheory.InvCat.UnitaryIso shift (𝟙 A)
  
  summand : Bool → (A ⟶ A)
  isFinSum : LTheory.InvCat.IsFinSum summand sum
  summandIsoId : LTheory.InvCat.UnitaryIso (summand false) (𝟙 A)
  summandIsoShift : LTheory.InvCat.UnitaryIso (summand true) (sum ≫ shift)

namespace InvCat.Swindle

variable {A B : LTheory.InvCat}

theorem eq_zero_of_map (s : A.Swindle) {M : Type*} [AddCommGroup M] (m : (A ⟶ A) → (M →+ M))
    (m_id : m (𝟙 A) = AddMonoidHom.id M)
    (m_comp : ∀ Φ Ψ : A ⟶ A, m (Φ ≫ Ψ) = (m Ψ).comp (m Φ))
    (m_iso : ∀ {Φ Ψ : A ⟶ A}, LTheory.InvCat.UnitaryIso Φ Ψ → m Φ = m Ψ)
    (m_sum : ∀ {Φ : Bool → (A ⟶ A)} {S : A ⟶ A}, LTheory.InvCat.IsFinSum Φ S → m S = ∑ b, m (Φ b))
    (x : M) : x = 0 := by
  have h := m_sum s.isFinSum
  rw [Fintype.sum_bool, m_iso s.summandIsoShift, m_iso s.summandIsoId, m_comp,
    m_iso s.shiftIso, m_id] at h
  have hx := DFunLike.congr_fun h x
  simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.id_apply] at hx
  simpa using hx

protected def sumShiftIso (s : A.Swindle) : LTheory.InvCat.UnitaryIso (s.sum ≫ s.shift) s.sum :=
  s.shiftIso.whiskerLeft s.sum

theorem lconc_eq_zero (s : A.Swindle) {N : ℤ} (x : LTheory.Lconc A N) : x = 0 :=
  s.eq_zero_of_map (fun Φ ↦ LTheory.Lconc.map Φ) LTheory.Lconc.map_id (fun Φ Ψ ↦ LTheory.Lconc.map_comp Φ Ψ)
    (fun e ↦ LTheory.Lconc.map_eq_of_unitaryIso e) (fun h ↦ LTheory.Lconc.map_finSum h) x

theorem lowerL_eq_zero (s : A.Swindle) (𝕃 : LTheory.LowerLTheory) {n : ℤ} (x : 𝕃.L A n) : x = 0 :=
  s.eq_zero_of_map (fun Φ ↦ 𝕃.map Φ n) (𝕃.map_id A n) (fun Φ Ψ ↦ 𝕃.map_comp Φ Ψ n)
    (fun e ↦ 𝕃.map_unitaryIso e n) (fun h ↦ 𝕃.map_finSum h n) x

protected def cz (s : A.Swindle) : A.cz.Swindle where
  sum := CZ.map s.sum
  shift := CZ.map s.shift
  shiftIso := CZ.mapUnitaryIso s.shiftIso
  summand b := CZ.map (s.summand b)
  isFinSum := CZ.mapIsFinSum s.isFinSum
  summandIsoId := CZ.mapUnitaryIso s.summandIsoId
  summandIsoShift := CZ.mapUnitaryIso s.summandIsoShift

protected def czIter : ∀ k : ℕ, A.Swindle → (A.czIter k).Swindle
  | 0, s => s
  | k + 1, s => (Swindle.czIter k s).cz

theorem lconc_czIter_eq_zero (s : A.Swindle) (k : ℕ) {N : ℤ} (x : LTheory.Lconc (A.czIter k) N) :
    x = 0 :=
  (s.czIter k).lconc_eq_zero x

protected def transport (Φ : B ⟶ A) (Ψ : A ⟶ B) (e₁ : LTheory.InvCat.UnitaryIso (Φ ≫ Ψ) (𝟙 B))
    (e₂ : LTheory.InvCat.UnitaryIso (Ψ ≫ Φ) (𝟙 A)) (s : A.Swindle) : B.Swindle where
  sum := Φ ≫ s.sum ≫ Ψ
  shift := Φ ≫ s.shift ≫ Ψ
  shiftIso := ((s.shiftIso.whiskerRight Ψ).whiskerLeft Φ).trans e₁
  summand b := Φ ≫ s.summand b ≫ Ψ
  isFinSum := (s.isFinSum.whiskerRight Ψ).whiskerLeft Φ
  summandIsoId := ((s.summandIsoId.whiskerRight Ψ).whiskerLeft Φ).trans e₁
  summandIsoShift := ((s.summandIsoShift.whiskerRight Ψ).whiskerLeft Φ).trans
    (((e₂.symm.whiskerLeft s.sum).whiskerRight (s.shift ≫ Ψ)).whiskerLeft Φ)

end InvCat.Swindle

namespace CZ

variable (B : LTheory.InvCat)

protected def posSwindle : B.czPos.Swindle where
  sum := PosSwindle.sigma B
  shift := posShift B
  shiftIso := posShiftIso B
  summand := PosSwindle.summand B
  isFinSum := PosSwindle.isFinSum B
  summandIsoId := .refl _
  summandIsoShift := .refl _

protected def negSwindle : B.czNeg.Swindle :=
  (CZ.posSwindle B).transport (negToPos B) (posToNeg B) (negToPosToNegIso B) (posToNegToPosIso B)

end CZ

namespace CZ

variable {B : LTheory.InvCat}

open ZeroObject

protected def splitE (P : B) : HSFormal.Splitting P where
  E := P
  U := 0
  ιE := 𝟙 P
  πE := 𝟙 P
  ιU := 0
  πU := 0
  ιE_πE := id_comp _
  ιU_πU := (isZero_zero B).eq_of_src _ _
  ιE_πU := comp_zero
  ιU_πE := zero_comp
  total := by simp

@[simp] lemma splitE_E : ∀ {B : HSFormal.LTheory.InvCat} (P : B.carrier), (HSFormal.LTheory.CZ.splitE P).E = P := by intros; rfl
@[simp] lemma splitE_U : ∀ {B : HSFormal.LTheory.InvCat} (P : B.carrier), (HSFormal.LTheory.CZ.splitE P).U = 0 := by intros; rfl
@[simp] lemma splitE_ιE : ∀ {B : HSFormal.LTheory.InvCat} (P : B.carrier), (HSFormal.LTheory.CZ.splitE P).ιE = CategoryTheory.CategoryStruct.id P := by intros; rfl
@[simp] lemma splitE_ιU : ∀ {B : HSFormal.LTheory.InvCat} (P : B.carrier), (HSFormal.LTheory.CZ.splitE P).ιU = 0 := by intros; rfl
@[simp] lemma splitE_πE : ∀ {B : HSFormal.LTheory.InvCat} (P : B.carrier), (HSFormal.LTheory.CZ.splitE P).πE = CategoryTheory.CategoryStruct.id P := by intros; rfl
@[simp] lemma splitE_πU : ∀ {B : HSFormal.LTheory.InvCat} (P : B.carrier), (HSFormal.LTheory.CZ.splitE P).πU = 0 := by intros; rfl
protected def splitU (P : B) : HSFormal.Splitting P where
  E := 0
  U := P
  ιE := 0
  πE := 0
  ιU := 𝟙 P
  πU := 𝟙 P
  ιE_πE := (isZero_zero B).eq_of_src _ _
  ιU_πU := id_comp _
  ιE_πU := zero_comp
  ιU_πE := comp_zero
  total := by simp

@[simp] lemma splitU_E : ∀ {B : HSFormal.LTheory.InvCat} (P : B.carrier), (HSFormal.LTheory.CZ.splitU P).E = 0 := by intros; rfl
@[simp] lemma splitU_U : ∀ {B : HSFormal.LTheory.InvCat} (P : B.carrier), (HSFormal.LTheory.CZ.splitU P).U = P := by intros; rfl
@[simp] lemma splitU_ιE : ∀ {B : HSFormal.LTheory.InvCat} (P : B.carrier), (HSFormal.LTheory.CZ.splitU P).ιE = 0 := by intros; rfl
@[simp] lemma splitU_ιU : ∀ {B : HSFormal.LTheory.InvCat} (P : B.carrier), (HSFormal.LTheory.CZ.splitU P).ιU = CategoryTheory.CategoryStruct.id P := by intros; rfl
@[simp] lemma splitU_πE : ∀ {B : HSFormal.LTheory.InvCat} (P : B.carrier), (HSFormal.LTheory.CZ.splitU P).πE = 0 := by intros; rfl
@[simp] lemma splitU_πU : ∀ {B : HSFormal.LTheory.InvCat} (P : B.carrier), (HSFormal.LTheory.CZ.splitU P).πU = CategoryTheory.CategoryStruct.id P := by intros; rfl
lemma star_ite_ιE (P : B) (c : Prop) [Decidable c] :
    B.inv.star (if c then CZ.splitE P else CZ.splitU P).ιE = (if c then CZ.splitE P else CZ.splitU P).πE := by
  by_cases h : c
  · rw [if_pos h]; exact B.inv.star_id _
  · rw [if_neg h]; exact B.inv.star_zero

lemma star_ite_ιU (P : B) (c : Prop) [Decidable c] :
    B.inv.star (if c then CZ.splitE P else CZ.splitU P).ιU = (if c then CZ.splitE P else CZ.splitU P).πU := by
  by_cases h : c
  · rw [if_pos h]; exact B.inv.star_zero
  · rw [if_neg h]; exact B.inv.star_id _

protected def cut (X : B.cz) (p : ℤ → Prop) [DecidablePred p] : HSFormal.Splitting X :=
  CZ.diagSplitting fun v ↦ if p v then CZ.splitE (X.obj v) else CZ.splitU (X.obj v)

lemma isZero_cut_E (X : B.cz) (p : ℤ → Prop) [DecidablePred p] {v : ℤ} (h : ¬p v) :
    IsZero ((CZ.cut X p).E.obj v) := by
  change IsZero (if p v then CZ.splitE (X.obj v) else CZ.splitU (X.obj v)).E
  rw [if_neg h]
  exact isZero_zero B

lemma cut_idem (X : B.cz) (p : ℤ → Prop) [DecidablePred p] :
    (CZ.cut X p).idem = CZ.diag fun v ↦ if p v then 𝟙 (X.obj v) else 0 := by
  rw [CZ.cut, diagSplitting_idem]
  exact diag_ext fun v ↦ by
    split_ifs <;> simp [HSFormal.Splitting.idem] <;> first | exact Category.comp_id _ | exact zero_comp

lemma star_cut_ιE (X : B.cz) (p : ℤ → Prop) [DecidablePred p] :
    B.cz.inv.star (CZ.cut X p).ιE = (CZ.cut X p).πE := by
  erw [CZ.cut, diagSplitting_ιE, diagSplitting_πE, star_diag]
  exact diag_ext fun v ↦ star_ite_ιE (X.obj v) (p v)

lemma star_cut_ιU (X : B.cz) (p : ℤ → Prop) [DecidablePred p] :
    B.cz.inv.star (CZ.cut X p).ιU = (CZ.cut X p).πU := by
  erw [CZ.cut, diagSplitting_ιU, diagSplitting_πU, star_diag]
  exact diag_ext fun v ↦ star_ite_ιU (X.obj v) (p v)

lemma idemLE_cut (X : B.cz) {p q : ℤ → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ v, p v → q v) : HSFormal.IdemLE (CZ.cut X p).idem (CZ.cut X q).idem := by
  rw [cut_idem, cut_idem]
  refine idemLE_diag fun v ↦ ?_
  by_cases hp : p v
  · simp [hp, h v hp, HSFormal.IdemLE]
  · by_cases hq : q v <;> simp [hp, hq, HSFormal.IdemLE]

lemma comp_cut_idem {W X : B.cz} (f : W ⟶ X) (p : ℤ → Prop) [DecidablePred p]
    (h : ∀ w v, ¬p w → f.1 w v = 0) : f ≫ (CZ.cut X p).idem = f := by
  rw [cut_idem]
  apply CZ.hom_ext; intro w v
  rw [comp_diag_apply]
  by_cases hw : p w
  · rw [if_pos hw, comp_id]
  · rw [if_neg hw, comp_zero, h w v hw]

lemma cut_idem_comp {X W : B.cz} (f : X ⟶ W) (p : ℤ → Prop) [DecidablePred p]
    (h : ∀ w v, ¬p v → f.1 w v = 0) : (CZ.cut X p).idem ≫ f = f := by
  rw [cut_idem]
  apply CZ.hom_ext; intro w v
  rw [diag_comp_apply]
  by_cases hv : p v
  · rw [if_pos hv, id_comp]
  · rw [if_neg hv, zero_comp, h w v hv]

private def cutFiltration (U : ObjectProperty B.cz) [LTheory.IsAdditiveSub U] (p : ℤ → ℤ → Prop)
    [∀ c, DecidablePred (p c)] (mem : ∀ X c, U (CZ.cut X (p c)).E)
    (directed : ∀ c₁ c₂, ∃ c, (∀ v, p c₁ v → p c v) ∧ ∀ v, p c₂ v → p c v)
    (factor_to : ∀ {W X : B.cz}, U W → ∀ f : W ⟶ X, ∃ c, ∀ w v, ¬p c w → f.1 w v = 0)
    (factor_from : ∀ {X W : B.cz}, U W → ∀ f : X ⟶ W, ∃ c, ∀ w v, ¬p c v → f.1 w v = 0) :
    LTheory.KaroubiFiltration B.cz where
  U := U
  filt := HSFormal.KaroubiFiltration.ofFactor U (fun X ↦ Set.range fun c ↦ CZ.cut X (p c))
    (by rintro X _ ⟨c, rfl⟩; exact mem X c)
    (fun X ↦ ⟨_, 0, rfl⟩)
    (by
      rintro X _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩
      obtain ⟨c, h₁, h₂⟩ := directed c₁ c₂
      exact ⟨_, ⟨c, rfl⟩, idemLE_cut X h₁, idemLE_cut X h₂⟩)
    (fun {W X} hW f ↦ by
      obtain ⟨c, hc⟩ := factor_to hW f
      exact ⟨_, ⟨c, rfl⟩, f ≫ (CZ.cut X (p c)).πE, by
        rw [assoc, ← HSFormal.Splitting.idem, comp_cut_idem f _ hc]⟩)
    (fun {X W} hW f ↦ by
      obtain ⟨c, hc⟩ := factor_from hW f
      exact ⟨_, ⟨c, rfl⟩, (CZ.cut X (p c)).ιE ≫ f, by
        rw [← assoc, ← HSFormal.Splitting.idem, cut_idem_comp f _ hc]⟩)
  star_ιE := by rintro X _ ⟨c, rfl⟩; exact star_cut_ιE X _
  star_ιU := by rintro X _ ⟨c, rfl⟩; exact star_cut_ιU X _

variable (B) in

private def posFiltration : LTheory.KaroubiFiltration B.cz :=
  cutFiltration (CZ.posHalf B) (fun c v ↦ c ≤ v)
    (fun X c ↦ ⟨c, fun v hv ↦ isZero_cut_E X _ (by omega)⟩)
    (fun c₁ c₂ ↦ ⟨min c₁ c₂, fun v h ↦ by omega, fun v h ↦ by omega⟩)
    (fun {W X} ⟨c, hc⟩ f ↦ by
      obtain ⟨b, hb⟩ := f.2
      refine ⟨c - b, fun w v hw ↦ ?_⟩
      by_cases h : (b : ℤ) < |w - v|
      · exact hb w v h
      · exact (hc v (by rw [not_lt, abs_le] at h; omega)).eq_of_src _ _)
    (fun {X W} ⟨c, hc⟩ f ↦ by
      obtain ⟨b, hb⟩ := f.2
      refine ⟨c - b, fun w v hv ↦ ?_⟩
      by_cases h : (b : ℤ) < |w - v|
      · exact hb w v h
      · exact (hc w (by rw [not_lt, abs_le] at h; omega)).eq_of_tgt _ _)

variable (B) in

private def negFiltration : LTheory.KaroubiFiltration B.cz :=
  cutFiltration (CZ.negHalf B) (fun c v ↦ v ≤ c)
    (fun X c ↦ ⟨c, fun v hv ↦ isZero_cut_E X _ (by omega)⟩)
    (fun c₁ c₂ ↦ ⟨max c₁ c₂, fun v h ↦ by omega, fun v h ↦ by omega⟩)
    (fun {W X} ⟨c, hc⟩ f ↦ by
      obtain ⟨b, hb⟩ := f.2
      refine ⟨c + b, fun w v hw ↦ ?_⟩
      by_cases h : (b : ℤ) < |w - v|
      · exact hb w v h
      · exact (hc v (by rw [not_lt, abs_le] at h; omega)).eq_of_src _ _)
    (fun {X W} ⟨c, hc⟩ f ↦ by
      obtain ⟨b, hb⟩ := f.2
      refine ⟨c + b, fun w v hv ↦ ?_⟩
      by_cases h : (b : ℤ) < |w - v|
      · exact hb w v h
      · exact (hc w (by rw [not_lt, abs_le] at h; omega)).eq_of_tgt _ _)

lemma posFiltration_U : (posFiltration B).U = CZ.posHalf B := rfl

lemma negFiltration_U : (negFiltration B).U = CZ.negHalf B := rfl

lemma posFiltration_sub : (posFiltration B).sub = B.czPos := rfl

lemma negFiltration_sub : (negFiltration B).sub = B.czNeg := rfl

private def posFiltrationHom {B' : LTheory.InvCat} (Φ : B ⟶ B') :
    LTheory.FiltrationHom (posFiltration B) (posFiltration B') :=
  ⟨CZ.map Φ, fun _ ⟨c, hc⟩ ↦ ⟨c, fun v hv ↦ Φ.F.map_isZero (hc v hv)⟩⟩

private def negFiltrationHom {B' : LTheory.InvCat} (Φ : B ⟶ B') :
    LTheory.FiltrationHom (negFiltration B) (negFiltration B') :=
  ⟨CZ.map Φ, fun _ ⟨c, hc⟩ ↦ ⟨c, fun v hv ↦ Φ.F.map_isZero (hc v hv)⟩⟩

end CZ

namespace Lconc

variable (B : LTheory.InvCat) {N : ℤ}

theorem czPos_eq_zero (x : LTheory.Lconc B.czPos N) : x = 0 := (CZ.posSwindle B).lconc_eq_zero x

theorem czNeg_eq_zero (x : LTheory.Lconc B.czNeg N) : x = 0 := (CZ.negSwindle B).lconc_eq_zero x

protected instance : Subsingleton (LTheory.Lconc B.czPos N) :=
  ⟨fun x y ↦ by rw [czPos_eq_zero B x, czPos_eq_zero B y]⟩

protected instance : Subsingleton (LTheory.Lconc B.czNeg N) :=
  ⟨fun x y ↦ by rw [czNeg_eq_zero B x, czNeg_eq_zero B y]⟩

theorem czIter_czPos_eq_zero (k : ℕ) (x : LTheory.Lconc (B.czPos.czIter k) N) : x = 0 :=
  (CZ.posSwindle B).lconc_czIter_eq_zero k x

theorem czIter_czNeg_eq_zero (k : ℕ) (x : LTheory.Lconc (B.czNeg.czIter k) N) : x = 0 :=
  (CZ.negSwindle B).lconc_czIter_eq_zero k x

variable {B}

theorem cls_eq_zero_of_posHalf (P : LTheory.SymPoincare B.cz.inv N) (h : ∀ r, CZ.posHalf B (P.C.X r)) :
    Lconc.cls P = 0 := by
  have e : Lconc.cls P = Lconc.map (B.cz.subIncl (CZ.posHalf B)) (Lconc.cls (P.lift h)) := by
    erw [map_cls]; rfl
  rw [e, czPos_eq_zero B (Lconc.cls (P.lift h)), map_zero]

theorem cls_eq_zero_of_negHalf (P : LTheory.SymPoincare B.cz.inv N) (h : ∀ r, CZ.negHalf B (P.C.X r)) :
    Lconc.cls P = 0 := by
  have e : Lconc.cls P = Lconc.map (B.cz.subIncl (CZ.negHalf B)) (Lconc.cls (P.lift h)) := by
    erw [map_cls]; rfl
  rw [e, czNeg_eq_zero B (Lconc.cls (P.lift h)), map_zero]

end Lconc

namespace LowerLTheory

variable (𝕃 : LTheory.LowerLTheory) (B : LTheory.InvCat) {n : ℤ}

theorem L_czPos_eq_zero (x : 𝕃.L B.czPos n) : x = 0 := (CZ.posSwindle B).lowerL_eq_zero 𝕃 x

theorem L_czNeg_eq_zero (x : 𝕃.L B.czNeg n) : x = 0 := (CZ.negSwindle B).lowerL_eq_zero 𝕃 x

theorem map_proj_posFiltration_bijective (n : ℤ) :
    Function.Bijective (𝕃.map (CZ.posFiltration B).proj n) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := (𝕃.exact_A (CZ.posFiltration B) n x).mp hx
    erw [L_czPos_eq_zero 𝕃 B y, map_zero]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
    exact (𝕃.exact_Q (CZ.posFiltration B) m z).mp (L_czPos_eq_zero 𝕃 B _)

theorem map_proj_negFiltration_bijective (n : ℤ) :
    Function.Bijective (𝕃.map (CZ.negFiltration B).proj n) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := (𝕃.exact_A (CZ.negFiltration B) n x).mp hx
    erw [L_czNeg_eq_zero 𝕃 B y, map_zero]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
    exact (𝕃.exact_Q (CZ.negFiltration B) m z).mp (L_czNeg_eq_zero 𝕃 B _)

end LowerLTheory

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.CutWindow
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HSFormal.Compression

noncomputable section

namespace CZ

variable {B : LTheory.InvCat}

variable (B) in

protected def bdd : ObjectProperty B.cz := fun X ↦ CZ.posHalf B X ∧ CZ.negHalf B X

lemma bdd_iff {X : B.cz} : CZ.bdd B X ↔ ∃ a c : ℤ, ∀ v, v < a ∨ c < v → IsZero (X.obj v) := by
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨c, hc⟩⟩
    exact ⟨a, c, fun v hv ↦ hv.elim (ha v) (hc v)⟩
  · rintro ⟨a, c, h⟩
    exact ⟨⟨a, fun v hv ↦ h v (Or.inl hv)⟩, ⟨c, fun v hv ↦ h v (Or.inr hv)⟩⟩

open ZeroObject in
protected instance : LTheory.IsAdditiveSub (CZ.bdd B) where
  of_iso e h := ⟨(CZ.posHalf B).prop_of_iso e h.1, (CZ.negHalf B).prop_of_iso e h.2⟩
  exists_zero := ⟨CZ.zeroObj, isZero_of_forall fun _ ↦ isZero_zero _,
    ⟨0, fun _ _ ↦ isZero_zero _⟩, ⟨0, fun _ _ ↦ isZero_zero _⟩⟩
  biprod_mem b hb hX hY :=
    ⟨LTheory.IsAdditiveSub.biprod_mem b hb hX.1 hY.1, LTheory.IsAdditiveSub.biprod_mem b hb hX.2 hY.2⟩

protected instance : (CZ.bdd B).IsStableUnderRetracts where
  of_retract r h := ⟨posHalf_of_comp_eq_id r.i r.r r.retract h.1,
    negHalf_of_comp_eq_id r.i r.r r.retract h.2⟩

lemma factorsThrough_bdd_of_rows {X Y : B.cz} (f : X ⟶ Y) (lo hi : ℤ)
    (h : ∀ w v, w < lo ∨ hi < w → f.1 w v = 0) : LTheory.FactorsThrough (CZ.bdd B) f :=
  ⟨(CZ.cut Y (fun v ↦ lo ≤ v ∧ v ≤ hi)).E,
    bdd_iff.2 ⟨lo, hi, fun v hv ↦ isZero_cut_E Y _ (by omega)⟩,
    f ≫ (CZ.cut Y (fun v ↦ lo ≤ v ∧ v ≤ hi)).πE, (CZ.cut Y (fun v ↦ lo ≤ v ∧ v ≤ hi)).ιE, by
      rw [assoc, ← HSFormal.Splitting.idem, comp_cut_idem f _ fun w v hw ↦ h w v (by omega)]⟩

lemma factorsThrough_bdd_of_cols {X Y : B.cz} (f : X ⟶ Y) (lo hi : ℤ)
    (h : ∀ w v, v < lo ∨ hi < v → f.1 w v = 0) : LTheory.FactorsThrough (CZ.bdd B) f :=
  ⟨(CZ.cut X (fun v ↦ lo ≤ v ∧ v ≤ hi)).E,
    bdd_iff.2 ⟨lo, hi, fun v hv ↦ isZero_cut_E X _ (by omega)⟩,
    (CZ.cut X (fun v ↦ lo ≤ v ∧ v ≤ hi)).πE, (CZ.cut X (fun v ↦ lo ≤ v ∧ v ≤ hi)).ιE ≫ f, by
      rw [← assoc, ← HSFormal.Splitting.idem, cut_idem_comp f _ fun w v hv ↦ h w v (by omega)]⟩

variable (B) in

protected def bddFiltration : LTheory.KaroubiFiltration B.cz :=
  cutFiltration (CZ.bdd B) (fun c v ↦ -c ≤ v ∧ v ≤ c)
    (fun X c ↦ bdd_iff.2 ⟨-c, c, fun v hv ↦ isZero_cut_E X _ (by omega)⟩)
    (fun c₁ c₂ ↦ ⟨max c₁ c₂, fun v h ↦ by omega, fun v h ↦ by omega⟩)
    (fun {W X} hW f ↦ by
      obtain ⟨a, c, hc⟩ := bdd_iff.1 hW
      obtain ⟨b, hb⟩ := f.2
      refine ⟨max (b - a) (c + b), fun w v hw ↦ ?_⟩
      by_cases h : (b : ℤ) < |w - v|
      · exact hb w v h
      · exact (hc v (by rw [not_lt, abs_le] at h; omega)).eq_of_src _ _)
    (fun {X W} hW f ↦ by
      obtain ⟨a, c, hc⟩ := bdd_iff.1 hW
      obtain ⟨b, hb⟩ := f.2
      refine ⟨max (b - a) (c + b), fun w v hv ↦ ?_⟩
      by_cases h : (b : ℤ) < |w - v|
      · exact hb w v h
      · exact (hc w (by rw [not_lt, abs_le] at h; omega)).eq_of_tgt _ _)

lemma bddFiltration_U : (CZ.bddFiltration B).U = CZ.bdd B := rfl

end CZ

protected abbrev InvCat.czBdd (B : LTheory.InvCat) : LTheory.InvCat := B.cz.sub (CZ.bdd B)

namespace CZ

variable {B : LTheory.InvCat}

lemma bddFiltration_sub : (CZ.bddFiltration B).sub = B.czBdd := rfl

variable (B) in

private def bddToPos : B.czBdd ⟶ B.czPos :=
  LTheory.InvCat.subHom (CZ.bdd B) (CZ.posHalf B) (𝟙 B.cz) fun _ h ↦ h.1

variable (B) in

private def bddToNeg : B.czBdd ⟶ B.czNeg :=
  LTheory.InvCat.subHom (CZ.bdd B) (CZ.negHalf B) (𝟙 B.cz) fun _ h ↦ h.2

lemma cut_πE_eq_diag (X : B.cz) (p : ℤ → Prop) [DecidablePred p] :
    (CZ.cut X p).πE = CZ.diag fun v ↦ (if p v then CZ.splitE (X.obj v) else CZ.splitU (X.obj v)).πE := rfl

lemma cut_ιE_eq_diag (X : B.cz) (p : ℤ → Prop) [DecidablePred p] :
    (CZ.cut X p).ιE = CZ.diag fun v ↦ (if p v then CZ.splitE (X.obj v) else CZ.splitU (X.obj v)).ιE := rfl

lemma cut_πU_eq_diag (X : B.cz) (p : ℤ → Prop) [DecidablePred p] :
    (CZ.cut X p).πU = CZ.diag fun v ↦ (if p v then CZ.splitE (X.obj v) else CZ.splitU (X.obj v)).πU := rfl

lemma cut_ιU_eq_diag (X : B.cz) (p : ℤ → Prop) [DecidablePred p] :
    (CZ.cut X p).ιU = CZ.diag fun v ↦ (if p v then CZ.splitE (X.obj v) else CZ.splitU (X.obj v)).ιU := rfl

lemma star_cut_πE (X : B.cz) (p : ℤ → Prop) [DecidablePred p] :
    B.cz.inv.star (CZ.cut X p).πE = (CZ.cut X p).ιE := by
  rw [← star_cut_ιE, B.cz.inv.star_star]

lemma star_cut_idem (X : B.cz) (p : ℤ → Prop) [DecidablePred p] :
    B.cz.inv.star (CZ.cut X p).idem = (CZ.cut X p).idem := by
  rw [HSFormal.Splitting.idem, B.cz.inv.star_comp, star_cut_ιE, star_cut_πE]

namespace Window

protected def lo (X : B.czBdd) : ℤ := Classical.choose X.property.1

protected def hi (X : B.czBdd) : ℤ := Classical.choose X.property.2

lemma isZero_of_lt (X : B.czBdd) {v : ℤ} (h : v < Window.lo X) : IsZero (X.obj.obj v) :=
  Classical.choose_spec X.property.1 v h

lemma isZero_of_gt (X : B.czBdd) {v : ℤ} (h : Window.hi X < v) : IsZero (X.obj.obj v) :=
  Classical.choose_spec X.property.2 v h

lemma isZero_of_not_mem (X : B.czBdd) {v : ℤ} (h : ¬ (Window.lo X ≤ v ∧ v ≤ Window.hi X)) :
    IsZero (X.obj.obj v) := by
  by_cases h' : v < Window.lo X
  · exact isZero_of_lt X h'
  · exact isZero_of_gt X (by omega)

protected def supp (X : B.czBdd) : Finset ℤ := Finset.Icc (Window.lo X) (Window.hi X)

lemma mem_supp {X : B.czBdd} {v : ℤ} : v ∈ Window.supp X ↔ Window.lo X ≤ v ∧ v ≤ Window.hi X := Finset.mem_Icc

lemma isZero_of_not_mem_supp (X : B.czBdd) {v : ℤ} (h : v ∉ Window.supp X) : IsZero (X.obj.obj v) :=
  isZero_of_not_mem X (mem_supp.not.mp h)

private def len (X : B.czBdd) : ℕ := (Window.hi X - Window.lo X + 1).toNat

protected def pt (X : B.czBdd) : B := Tower.obj X.obj.obj (Window.lo X) (len X)

protected def ι (X : B.czBdd) (u : ℤ) : X.obj.obj u ⟶ Window.pt X := Tower.inc X.obj.obj (Window.lo X) (len X) u

protected def π (X : B.czBdd) (u : ℤ) : Window.pt X ⟶ X.obj.obj u := B.inv.star (Window.ι X u)

lemma star_π (X : B.czBdd) (u : ℤ) : B.inv.star (Window.π X u) = Window.ι X u := B.inv.star_star _

lemma star_ι (X : B.czBdd) (u : ℤ) : B.inv.star (Window.ι X u) = Window.π X u := rfl

@[simp]
lemma ι_π_self (X : B.czBdd) (u : ℤ) : Window.ι X u ≫ Window.π X u = 𝟙 _ := by
  by_cases h : Window.lo X ≤ u ∧ u ≤ Window.hi X
  · exact Tower.inc_star_self _ _ _ h.1 (by unfold len; omega)
  · exact (isZero_of_not_mem X h).eq_of_src _ _

@[simp] lemma ι_π_self_assoc : ∀ {B : HSFormal.LTheory.InvCat} (X : B.czBdd.carrier) (u : ℤ) {Z : B.carrier} (h : X.obj.obj u ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.Window.ι X u) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.Window.π X u) h) = h := by
  intro _p0 _p1 _p2 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.CZ.Window.ι_π_self _p0 _p1 _p2) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma ι_π_ne (X : B.czBdd) {u u' : ℤ} (h : u ≠ u') : Window.ι X u ≫ Window.π X u' = 0 :=
  Tower.inc_star_ne _ _ _ h

lemma ι_π_ne_assoc : ∀ {B : HSFormal.LTheory.InvCat} (X : B.czBdd.carrier) {u u' : ℤ}, u ≠ u' → ∀ {Z : B.carrier} (h : X.obj.obj u' ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.Window.ι X u) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.Window.π X u') h) = CategoryTheory.CategoryStruct.comp 0 h := by
  intro _p0 _p1 _p2 _p3 _p4 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.CZ.Window.ι_π_ne _p0 _p1 _p2 _p3 _p4) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma total (X : B.czBdd) (T : Finset ℤ) (hT : Window.supp X ⊆ T) :
    ∑ u ∈ T, Window.π X u ≫ Window.ι X u = 𝟙 (Window.pt X) := by
  have hsub : Finset.Ico (Window.lo X) (Window.lo X + len X) ⊆ T := fun u hu ↦ by
    simp only [Finset.mem_Ico] at hu
    exact hT (mem_supp.2 ⟨hu.1, by unfold len at hu; omega⟩)
  rw [← Finset.sum_subset hsub fun u _ hu ↦ ?_]
  · exact Tower.total _ _ _
  · simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hu
    have h0 : Window.ι X u = 0 := Tower.inc_eq_zero _ _ _ hu
    rw [h0, comp_zero]

lemma ι_comp_sum (X : B.czBdd) (a : ℤ) (T : Finset ℤ) (hT : Window.supp X ⊆ T) {Q : B}
    (G : ∀ u, X.obj.obj u ⟶ Q) : Window.ι X a ≫ ∑ u ∈ T, Window.π X u ≫ G u = G a := by
  by_cases ha : a ∈ T
  · rw [comp_sum, Finset.sum_eq_single a
      (fun u _ hu ↦ by rw [ι_π_ne_assoc X (Ne.symm hu), zero_comp])
      (fun h ↦ absurd ha h), ι_π_self_assoc]
  · exact (isZero_of_not_mem_supp X fun h ↦ ha (hT h)).eq_of_src _ _

lemma sum_comp_π (X : B.czBdd) (a : ℤ) (T : Finset ℤ) (hT : Window.supp X ⊆ T) {Q : B}
    (G : ∀ u, Q ⟶ X.obj.obj u) : (∑ u ∈ T, G u ≫ Window.ι X u) ≫ Window.π X a = G a := by
  by_cases ha : a ∈ T
  · rw [sum_comp, Finset.sum_eq_single a
      (fun u _ hu ↦ by rw [assoc, ι_π_ne X hu, comp_zero])
      (fun h ↦ absurd ha h), assoc, ι_π_self, comp_id]
  · exact (isZero_of_not_mem_supp X fun h ↦ ha (hT h)).eq_of_tgt _ _

lemma π_ι_eq_id (X : B.czBdd) (a : ℤ) (h : ∀ v, v ≠ a → IsZero (X.obj.obj v)) :
    Window.π X a ≫ Window.ι X a = 𝟙 (Window.pt X) := by
  classical
  rw [← total X (insert a (Window.supp X)) (Finset.subset_insert _ _), Finset.sum_eq_single a
    (fun u _ hu ↦ by rw [(h u hu).eq_of_tgt (Window.π X u) 0, zero_comp])
    (fun h' ↦ absurd (Finset.mem_insert_self a _) h')]

protected def sumHom {X Y : B.czBdd} (f : X ⟶ Y) : Window.pt X ⟶ Window.pt Y :=
  ∑ v ∈ Window.supp X, ∑ w ∈ Window.supp Y, Window.π X v ≫ f.hom.1 w v ≫ Window.ι Y w

lemma sumHom_eq {X Y : B.czBdd} (f : X ⟶ Y) (S T : Finset ℤ) (hS : Window.supp X ⊆ S)
    (hT : Window.supp Y ⊆ T) : Window.sumHom f = ∑ v ∈ S, ∑ w ∈ T, Window.π X v ≫ f.hom.1 w v ≫ Window.ι Y w := by
  rw [Window.sumHom, Finset.sum_subset hS fun v _ hv ↦ Finset.sum_eq_zero fun w _ ↦ by
    rw [(isZero_of_not_mem_supp X hv).eq_of_tgt (Window.π X v) 0, zero_comp]]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_subset hT fun w _ hw ↦ ?_
  rw [(isZero_of_not_mem_supp Y hw).eq_of_src (Window.ι Y w) 0, comp_zero, comp_zero]

lemma ι_sumHom {X Y : B.czBdd} (f : X ⟶ Y) (a : ℤ) :
    Window.ι X a ≫ Window.sumHom f = ∑ w ∈ Window.supp Y, f.hom.1 w a ≫ Window.ι Y w := by
  rw [Window.sumHom]
  simp_rw [← comp_sum]
  exact ι_comp_sum X a _ subset_rfl (fun v ↦ ∑ w ∈ Window.supp Y, f.hom.1 w v ≫ Window.ι Y w)

lemma sumHom_π {X Y : B.czBdd} (f : X ⟶ Y) (a : ℤ) :
    Window.sumHom f ≫ Window.π Y a = ∑ v ∈ Window.supp X, Window.π X v ≫ f.hom.1 a v := by
  rw [Window.sumHom, sum_comp]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← sum_comp_π Y a _ subset_rfl (fun w ↦ Window.π X v ≫ f.hom.1 w v)]
  simp only [assoc]

lemma sumHom_id (X : B.czBdd) : Window.sumHom (𝟙 X) = 𝟙 (Window.pt X) := by
  rw [← total X (Window.supp X) subset_rfl, Window.sumHom]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [Finset.sum_eq_single v (fun w _ hw ↦ by
      change Window.π X v ≫ (𝟙 X.obj : X.obj ⟶ X.obj).1 w v ≫ Window.ι X w = 0
      rw [id_apply_ne _ (Ne.symm hw), zero_comp, comp_zero]) (fun h ↦ absurd hv h)]
  change Window.π X v ≫ (𝟙 X.obj : X.obj ⟶ X.obj).1 v v ≫ Window.ι X v = _
  rw [id_apply_self, id_comp]

lemma sumHom_comp {X Y Z : B.czBdd} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Window.sumHom (f ≫ g) = Window.sumHom f ≫ Window.sumHom g := by
  rw [Window.sumHom, Window.sumHom, sum_comp]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [sum_comp]
  simp only [assoc, ι_sumHom, comp_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have e : (f.hom ≫ g.hom).1 u v = ∑ w ∈ Window.supp Y, f.hom.1 w v ≫ g.hom.1 u w :=
    matComp_eq_sum (Window.supp Y) fun w hw ↦ by
      rw [(isZero_of_not_mem_supp Y hw).eq_of_tgt (f.hom.1 w v) 0, zero_comp]
  change Window.π X v ≫ (f.hom ≫ g.hom).1 u v ≫ Window.ι Z u = _
  rw [e]
  simp only [sum_comp, comp_sum, assoc]

lemma sumHom_add {X Y : B.czBdd} (f g : X ⟶ Y) : Window.sumHom (f + g) = Window.sumHom f + Window.sumHom g := by
  simp only [Window.sumHom, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  change Window.π X v ≫ (f.hom + g.hom).1 w v ≫ Window.ι Y w = _
  rw [add_apply, add_comp, comp_add]

lemma sumHom_star {X Y : B.czBdd} (f : X ⟶ Y) :
    Window.sumHom (B.czBdd.inv.star f) = B.inv.star (Window.sumHom f) := by
  rw [Window.sumHom, Window.sumHom, star_finsetSum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [star_finsetSum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  change Window.π Y w ≫ B.inv.star (f.hom.1 w v) ≫ Window.ι X v = _
  rw [B.inv.star_comp, B.inv.star_comp, star_π, star_ι, assoc]

variable (B) in

protected abbrev sumF : B.czBdd ⟶ B where
  F :=
    { obj := Window.pt
      map := Window.sumHom
      map_id := sumHom_id
      map_comp := sumHom_comp }
  additive := ⟨fun {_ _ f g} ↦ sumHom_add f g⟩
  map_star := sumHom_star

@[simp] lemma sumF_obj (X : B.czBdd) : (Window.sumF B).F.obj X = Window.pt X := rfl

@[simp] lemma sumF_map {X Y : B.czBdd} (f : X ⟶ Y) : (Window.sumF B).F.map f = Window.sumHom f := rfl

protected abbrev constObj (X : B) : B.cz := ⟨fun _ ↦ X⟩

private def constHom {X Y : B} (f : X ⟶ Y) : Window.constObj X ⟶ Window.constObj Y := CZ.diag fun _ ↦ f

private abbrev cut0 (X : B) : HSFormal.Splitting (Window.constObj X) := CZ.cut (Window.constObj X) (fun v ↦ v = 0)

private abbrev obj0 (X : B) : B.cz := (cut0 X).E

lemma isZero_obj0 (X : B) {v : ℤ} (h : v ≠ 0) : IsZero ((obj0 X).obj v) :=
  isZero_cut_E _ _ h

lemma bdd_obj0 (X : B) : CZ.bdd B (obj0 X) :=
  bdd_iff.2 ⟨0, 0, fun v hv ↦ isZero_obj0 X (by omega)⟩

lemma constHom_cut0_idem {X Y : B} (f : X ⟶ Y) :
    constHom f ≫ (cut0 Y).idem = (cut0 X).idem ≫ constHom f := by
  rw [cut_idem, cut_idem, constHom, diag_comp_diag, diag_comp_diag]
  exact diag_ext fun v ↦ by split_ifs <;> simp

private abbrev hom0 {X Y : B} (f : X ⟶ Y) : obj0 X ⟶ obj0 Y := (cut0 X).ιE ≫ constHom f ≫ (cut0 Y).πE

lemma constHom_id (X : B) : constHom (𝟙 X) = 𝟙 (Window.constObj X) := diag_id (Window.constObj X)

lemma constHom_comp {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    constHom (f ≫ g) = constHom f ≫ constHom g := by
  rw [constHom, constHom, constHom, diag_comp_diag]

lemma hom0_id (X : B) : hom0 (𝟙 X) = 𝟙 (obj0 X) := by
  rw [hom0, constHom_id, id_comp]
  exact (cut0 X).ιE_πE

lemma hom0_comp {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) : hom0 (f ≫ g) = hom0 f ≫ hom0 g := by
  have h2 : (cut0 X).ιE ≫ (cut0 X).idem = (cut0 X).ιE := by
    rw [HSFormal.Splitting.idem, ← assoc, (cut0 X).ιE_πE, id_comp]
  rw [hom0, hom0, hom0, constHom_comp]
  simp only [assoc]
  rw [← assoc (cut0 Y).πE, ← HSFormal.Splitting.idem, show constHom f ≫ (cut0 Y).idem ≫ constHom g ≫
    (cut0 Z).πE = (cut0 X).idem ≫ constHom f ≫ constHom g ≫ (cut0 Z).πE by
      rw [← assoc, constHom_cut0_idem, assoc], reassoc_of% h2]

lemma hom0_add {X Y : B} (f g : X ⟶ Y) : hom0 (f + g) = hom0 f + hom0 g := by
  have h : constHom (f + g) = constHom f + constHom g := by
    rw [constHom, constHom, constHom, ← diag_add]
  simp [hom0, h, add_comp, comp_add]

lemma star_constHom {X Y : B} (f : X ⟶ Y) :
    B.cz.inv.star (constHom f) = constHom (B.inv.star f) := by
  rw [constHom, constHom, star_diag]

lemma hom0_star {X Y : B} (f : X ⟶ Y) : hom0 (B.inv.star f) = B.cz.inv.star (hom0 f) := by
  rw [hom0, hom0, B.cz.inv.star_comp, B.cz.inv.star_comp, star_constHom, star_cut_ιE,
    star_cut_πE, assoc]

variable (B) in

protected abbrev ofBase : B ⟶ B.czBdd where
  F :=
    { obj := fun X ↦ ⟨obj0 X, bdd_obj0 X⟩
      map := fun f ↦ ObjectProperty.homMk (hom0 f)
      map_id := fun X ↦ ObjectProperty.hom_ext _ (hom0_id X)
      map_comp := fun f g ↦ ObjectProperty.hom_ext _ (hom0_comp f g) }
  additive := ⟨fun {_ _ f g} ↦ ObjectProperty.hom_ext _ (hom0_add f g)⟩
  map_star f := ObjectProperty.hom_ext _ (hom0_star f)

@[simp] lemma ofBase_obj_obj (X : B) : ((Window.ofBase B).F.obj X).obj = obj0 X := rfl

@[simp] lemma ofBase_map_hom {X Y : B} (f : X ⟶ Y) : ((Window.ofBase B).F.map f).hom = hom0 f := rfl

private abbrev u0 (X : B) : X ⟶ (obj0 X).obj 0 := (cut0 X).πE.1 0 0

private abbrev u0' (X : B) : (obj0 X).obj 0 ⟶ X := (cut0 X).ιE.1 0 0

@[simp]
lemma u0_u0' (X : B) : u0 X ≫ u0' X = 𝟙 X := by
  have h := congrArg (fun g ↦ g.1 0 0) (cut_idem (Window.constObj X) (fun v ↦ v = 0))
  erw [HSFormal.Splitting.idem, cut_πE_eq_diag, diag_comp_apply, diag_apply_self] at h
  simp only [if_true] at h
  rw [u0, u0']; erw [cut_πE_eq_diag, diag_apply_self]; simp only [if_true]; exact h

@[simp]
lemma u0'_u0 (X : B) : u0' X ≫ u0 X = 𝟙 _ := by
  have h := congrArg (fun g ↦ g.1 0 0) (cut0 X).ιE_πE
  erw [cut_ιE_eq_diag, diag_comp_apply] at h
  have h1 : (cut0 X).ιE.1 0 0 = (if 0 = 0 then CZ.splitE ((Window.constObj X).obj 0) else CZ.splitU ((Window.constObj X).obj 0)).ιE := by erw [cut_ιE_eq_diag, diag_apply_self]
  change (cut0 X).ιE.1 0 0 ≫ (cut0 X).πE.1 0 0 = 𝟙 _
  rw [h1]
  exact h.trans (id_apply_self _ _)

@[simp] lemma u0'_u0_assoc : ∀ {B : HSFormal.LTheory.InvCat} (X : B.carrier) {Z : B.carrier} (h : (HSFormal.LTheory.CZ.Window.obj0 X).obj 0 ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.Window.u0' X) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.Window.u0 X) h) = h := by
  intro _p0 _p1 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.CZ.Window.u0'_u0 _p0 _p1) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma star_u0' (X : B) : B.inv.star (u0' X) = u0 X := by
  have h := congrArg (fun g ↦ g.1 0 0) (star_cut_ιE (Window.constObj X) (fun v ↦ v = 0))
  simpa [u0, u0'] using h

lemma hom0_apply_zero {X Y : B} (f : X ⟶ Y) : (hom0 f).1 0 0 = u0' X ≫ f ≫ u0 Y := by
  erw [hom0, cut_ιE_eq_diag, diag_comp_apply, constHom, diag_comp_apply, cut_πE_eq_diag,
    diag_apply_self, u0', u0, cut_ιE_eq_diag, cut_πE_eq_diag, diag_apply_self, diag_apply_self]

lemma sumHom_eq_of_isZero {X Y : B.czBdd} (f : X ⟶ Y) (S T : Finset ℤ)
    (hS : ∀ v ∉ S, IsZero (X.obj.obj v)) (hT : ∀ w ∉ T, IsZero (Y.obj.obj w)) :
    Window.sumHom f = ∑ v ∈ S, ∑ w ∈ T, Window.π X v ≫ f.hom.1 w v ≫ Window.ι Y w := by
  classical
  rw [sumHom_eq f (Window.supp X ∪ S) (Window.supp Y ∪ T) Finset.subset_union_left Finset.subset_union_left]
  symm
  rw [Finset.sum_subset Finset.subset_union_right fun v _ hv ↦ Finset.sum_eq_zero fun w _ ↦ by
    rw [(hS v hv).eq_of_tgt (Window.π X v) 0, zero_comp]]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_subset Finset.subset_union_right
    fun w _ hw ↦ ?_
  rw [(hT w hw).eq_of_src (Window.ι Y w) 0, comp_zero, comp_zero]

lemma isZero_ofBase_obj (X : B) {v : ℤ} (h : v ∉ ({0} : Finset ℤ)) :
    IsZero (((Window.ofBase B).F.obj X).obj.obj v) :=
  isZero_obj0 X (by simpa using h)

lemma sumHom_ofBase {X Y : B} (f : X ⟶ Y) :
    Window.sumHom ((Window.ofBase B).F.map f) =
      Window.π ((Window.ofBase B).F.obj X) 0 ≫ (u0' X ≫ f ≫ u0 Y) ≫ Window.ι ((Window.ofBase B).F.obj Y) 0 := by
  rw [sumHom_eq_of_isZero _ {0} {0} (fun _ h ↦ isZero_ofBase_obj X h)
    (fun _ h ↦ isZero_ofBase_obj Y h)]
  simp only [Finset.sum_singleton]; erw [hom0_apply_zero]

variable (B) in

private def ofBaseSumIso : LTheory.InvCat.UnitaryIso (Window.ofBase B ≫ Window.sumF B) (𝟙 B) where
  iso := NatIso.ofComponents
    (fun X ↦
      { hom := Window.π ((Window.ofBase B).F.obj X) 0 ≫ u0' X
        inv := u0 X ≫ Window.ι ((Window.ofBase B).F.obj X) 0
        hom_inv_id := by
          erw [assoc]
          erw [u0'_u0_assoc]
          exact π_ι_eq_id _ 0 fun v hv ↦ isZero_obj0 X hv
        inv_hom_id := by
          erw [assoc]
          erw [ι_π_self_assoc]
          exact u0_u0' X })
    (fun {X Y} f ↦ by
      change Window.sumHom ((Window.ofBase B).F.map f) ≫ Window.π ((Window.ofBase B).F.obj Y) 0 ≫ u0' Y =
        (Window.π ((Window.ofBase B).F.obj X) 0 ≫ u0' X) ≫ f
      rw [sumHom_ofBase]
      simp only [assoc]
      erw [ι_π_self_assoc, u0_u0', comp_id])
  star_hom X := by
    change B.inv.star (Window.π ((Window.ofBase B).F.obj X) 0 ≫ u0' X) = u0 X ≫ Window.ι ((Window.ofBase B).F.obj X) 0
    rw [B.inv.star_comp, star_u0', star_π]

private def bound (X : B.czBdd) : ℕ := (Window.hi X).toNat + (-Window.lo X).toNat

private def rowMat (X : B.czBdd) : CZ.Mat X.obj (Window.constObj (Window.pt X)) := fun w v ↦ if w = 0 then Window.ι X v else 0

private def colMat (X : B.czBdd) : CZ.Mat (Window.constObj (Window.pt X)) X.obj := fun w v ↦ if v = 0 then Window.π X w else 0

lemma propLE_rowMat (X : B.czBdd) : CZ.PropLE (rowMat X) (bound X) := fun w v h ↦ by
  unfold rowMat
  split_ifs with hw
  · subst hw
    by_cases hv : Window.lo X ≤ v ∧ v ≤ Window.hi X
    · exfalso
      rw [lt_abs] at h
      unfold bound at h
      omega
    · exact (isZero_of_not_mem X hv).eq_of_src _ _
  · rfl

lemma propLE_colMat (X : B.czBdd) : CZ.PropLE (colMat X) (bound X) := fun w v h ↦ by
  unfold colMat
  split_ifs with hv
  · subst hv
    by_cases hw : Window.lo X ≤ w ∧ w ≤ Window.hi X
    · exfalso
      rw [lt_abs] at h
      unfold bound at h
      omega
    · exact (isZero_of_not_mem X hw).eq_of_tgt _ _
  · rfl

private def rowHom (X : B.czBdd) : X.obj ⟶ Window.constObj (Window.pt X) := CZ.homMk (rowMat X) _ (propLE_rowMat X)

private def colHom (X : B.czBdd) : Window.constObj (Window.pt X) ⟶ X.obj := CZ.homMk (colMat X) _ (propLE_colMat X)

lemma star_rowHom (X : B.czBdd) : B.cz.inv.star (rowHom X) = colHom X := by
  apply CZ.hom_ext; intro w v
  change B.inv.star (rowMat X v w) = colMat X w v
  unfold rowMat colMat
  split_ifs <;> simp [star_ι]

lemma rowHom_colHom (X : B.czBdd) : rowHom X ≫ colHom X = 𝟙 X.obj := by
  apply CZ.hom_ext; intro w v
  rw [comp_apply, rowHom, colHom]
  change CZ.matComp (rowMat X) (colMat X) w v = _
  rw [matComp_eq_sum {0} fun u hu ↦ by
    simp only [rowMat, if_neg (show u ≠ 0 by simpa using hu), zero_comp]]
  simp only [Finset.sum_singleton, rowMat, colMat, if_true]
  by_cases h : v = w
  · subst h; rw [ι_π_self, id_apply_self]
  · rw [ι_π_ne X h, id_apply_ne _ h]

lemma colHom_rowHom (X : B.czBdd) : colHom X ≫ rowHom X = (cut0 (Window.pt X)).idem := by
  apply CZ.hom_ext; intro w v
  rw [comp_apply, rowHom, colHom, cut_idem]
  change CZ.matComp (colMat X) (rowMat X) w v = _
  rw [matComp_eq_sum (Window.supp X) fun u hu ↦ by
    simp only [colMat, rowMat]
    split_ifs <;> simp [(isZero_of_not_mem_supp X hu).eq_of_tgt (Window.π X u) 0]]
  simp only [colMat, rowMat]
  by_cases h : v = w
  · subst h
    rw [diag_apply_self]
    split_ifs with h0
    · exact total X _ subset_rfl
    · simp
  · rw [diag_apply_ne _ h]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    split_ifs <;> first | (exfalso; omega) | simp

lemma rowHom_cut0_idem (X : B.czBdd) : rowHom X ≫ (cut0 (Window.pt X)).idem = rowHom X :=
  comp_cut_idem _ _ fun w v hw ↦ by simp [rowHom, rowMat, hw]

lemma rowHom_cut0_idem_assoc : ∀ {B : HSFormal.LTheory.InvCat} (X : B.czBdd.carrier) {Z : HSFormal.LTheory.CZ.Obj B} (h : HSFormal.LTheory.CZ.Window.constObj (HSFormal.LTheory.CZ.Window.pt X) ⟶ Z), CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.Window.rowHom X) (CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.Window.cut0 (HSFormal.LTheory.CZ.Window.pt X)).idem h) = CategoryTheory.CategoryStruct.comp (HSFormal.LTheory.CZ.Window.rowHom X) h := by
  intro _p0 _p1 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.CZ.Window.rowHom_cut0_idem _p0 _p1) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma cut0_idem_colHom (X : B.czBdd) : (cut0 (Window.pt X)).idem ≫ colHom X = colHom X :=
  cut_idem_comp _ _ fun w v hv ↦ by simp [colHom, colMat, hv]

private def fromSum (X : B.czBdd) : obj0 (Window.pt X) ⟶ X.obj := (cut0 (Window.pt X)).ιE ≫ colHom X

private def toSum (X : B.czBdd) : X.obj ⟶ obj0 (Window.pt X) := rowHom X ≫ (cut0 (Window.pt X)).πE

lemma toSum_fromSum (X : B.czBdd) : toSum X ≫ fromSum X = 𝟙 X.obj := by
  rw [toSum, fromSum, assoc, ← assoc (cut0 _).πE, ← HSFormal.Splitting.idem, rowHom_cut0_idem_assoc,
    rowHom_colHom]

lemma fromSum_toSum (X : B.czBdd) : fromSum X ≫ toSum X = 𝟙 _ := by
  rw [toSum, fromSum, assoc, reassoc_of% colHom_rowHom, HSFormal.Splitting.idem]
  rw [← assoc, ← assoc, HSFormal.Splitting.ιE_πE]
  erw [id_comp]
  exact HSFormal.Splitting.ιE_πE _

lemma star_fromSum (X : B.czBdd) : B.cz.inv.star (fromSum X) = toSum X := by
  rw [fromSum, B.cz.inv.star_comp, ← star_rowHom, B.cz.inv.star_star, star_cut_ιE, toSum]

lemma constHom_colHom {X Y : B.czBdd} (f : X ⟶ Y) :
    constHom (Window.sumHom f) ≫ colHom Y = colHom X ≫ f.hom := by
  apply CZ.hom_ext; intro w v
  rw [constHom, diag_comp_apply, comp_apply, colHom, colHom]
  change Window.sumHom f ≫ colMat Y w v = CZ.matComp (colMat X) f.hom.1 w v
  rw [matComp_eq_sum (Window.supp X) fun u hu ↦ by
    simp only [colMat]
    split_ifs <;> simp [(isZero_of_not_mem_supp X hu).eq_of_tgt (Window.π X u) 0]]
  simp only [colMat]
  split_ifs with h
  · rw [sumHom_π]
  · simp

variable (B) in

protected def sumOfBaseIso : LTheory.InvCat.UnitaryIso (Window.sumF B ≫ Window.ofBase B) (𝟙 B.czBdd) where
  iso := NatIso.ofComponents
    (fun X ↦
      { hom := ObjectProperty.homMk (fromSum X)
        inv := ObjectProperty.homMk (toSum X)
        hom_inv_id := ObjectProperty.hom_ext _ (fromSum_toSum X)
        inv_hom_id := ObjectProperty.hom_ext _ (toSum_fromSum X) })
    (fun {X Y} f ↦ ObjectProperty.hom_ext _ (by
      change hom0 (Window.sumHom f) ≫ fromSum Y = fromSum X ≫ f.hom
      rw [hom0, fromSum, fromSum]
      simp only [assoc]
      rw [← assoc (cut0 (Window.pt Y)).πE, ← HSFormal.Splitting.idem, cut0_idem_colHom, constHom_colHom]))
  star_hom X := ObjectProperty.hom_ext _ (star_fromSum X)

end Window

protected abbrev atZero (B : LTheory.InvCat) : B ⟶ B.cz := Window.ofBase B ≫ B.cz.subIncl (CZ.bdd B)

end CZ

namespace Lconc

variable (B : LTheory.InvCat) (N : ℤ)

protected def czBddEquiv : LTheory.Lconc B.czBdd N ≃+ LTheory.Lconc B N where
  toFun := Lconc.map (CZ.Window.sumF B)
  invFun := Lconc.map (CZ.Window.ofBase B)
  left_inv x := by
    rw [← AddMonoidHom.comp_apply, ← map_comp, map_eq_of_unitaryIso (CZ.Window.sumOfBaseIso B),
      map_id, AddMonoidHom.id_apply]
  right_inv x := by
    rw [← AddMonoidHom.comp_apply, ← map_comp, map_eq_of_unitaryIso (CZ.Window.ofBaseSumIso B),
      map_id, AddMonoidHom.id_apply]
  map_add' := map_add _

@[simp]
lemma czBddEquiv_apply (x : LTheory.Lconc B.czBdd N) : Lconc.czBddEquiv B N x = Lconc.map (CZ.Window.sumF B) x := rfl

@[simp]
lemma czBddEquiv_symm_apply (x : LTheory.Lconc B N) :
    (Lconc.czBddEquiv B N).symm x = Lconc.map (CZ.Window.ofBase B) x := rfl

end Lconc

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.CutTrunc
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression

noncomputable section

namespace KarCancel

variable {V : Type*} [Category V] [Preadditive V] {D : ChainComplex V ℤ}

protected def hom (a b : ℤ) (hab : a + 1 = b) (ρ : D.X a ⟶ D.X b) (i j : ℤ)
    (hij : (ComplexShape.down ℤ).Rel j i) : D.X i ⟶ D.X j :=
  if h : i = a then (D.XIsoOfEq h).hom ≫ ρ ≫
    (D.XIsoOfEq (by simp only [ComplexShape.down_Rel] at hij; omega : b = j)).hom else 0

variable {a b : ℤ} {hab : a + 1 = b} {ρ : D.X a ⟶ D.X b}

lemma hom_self (h : (ComplexShape.down ℤ).Rel b a) : KarCancel.hom a b hab ρ a b h = ρ := by
  simp [KarCancel.hom]

lemma hom_ne {i j : ℤ} (h : (ComplexShape.down ℤ).Rel j i) (hi : i ≠ a) :
    KarCancel.hom a b hab ρ i j h = 0 := by
  simp [KarCancel.hom, hi]

variable (hab ρ) in

private def nmap : D ⟶ D := Homotopy.nullHomotopicMap' (KarCancel.hom a b hab ρ)

lemma nmap_f_self : (nmap hab ρ).f a = ρ ≫ D.d b a := by
  rw [nmap, Homotopy.nullHomotopicMap'_f (k₂ := b) (k₁ := a) (k₀ := a - 1)
    (by simp only [ComplexShape.down_Rel]; omega) (by simp), hom_ne _ (by omega), hom_self,
    comp_zero, zero_add]

lemma nmap_f_succ : (nmap hab ρ).f b = D.d b a ≫ ρ := by
  rw [nmap, Homotopy.nullHomotopicMap'_f (k₂ := b + 1) (k₁ := b) (k₀ := a) (by simp)
    (by simp only [ComplexShape.down_Rel]; omega), hom_ne _ (by omega : b ≠ a), hom_self,
    zero_comp, add_zero]

lemma nmap_f_of_ne {r : ℤ} (h₁ : r ≠ a) (h₂ : r ≠ b) : (nmap hab ρ).f r = 0 := by
  rw [nmap, Homotopy.nullHomotopicMap'_f (k₂ := r + 1) (k₁ := r) (k₀ := r - 1) (by simp)
    (by simp), hom_ne _ (by omega : r - 1 ≠ a), hom_ne _ h₁, comp_zero, zero_comp, add_zero]

variable (a b) in

lemma f_cases {E : ChainComplex V ℤ} {f g : D ⟶ E} (ha : f.f a = g.f a)
    (hb : f.f b = g.f b) (ho : ∀ r, r ≠ a → r ≠ b → f.f r = g.f r) : f = g := by
  ext r
  by_cases h₁ : r = a
  · subst h₁; exact ha
  · by_cases h₂ : r = b
    · subst h₂; exact hb
    · exact ho r h₁ h₂

variable {p : D ⟶ D} (h₁ : ρ ≫ D.d b a ≫ ρ = ρ) (h₂ : p.f a ≫ ρ = ρ) (h₃ : ρ ≫ p.f b = ρ)

include h₂ in
lemma p_nmap : p ≫ nmap hab ρ = nmap hab ρ := by
  refine f_cases a b ?_ ?_ fun r h h' ↦ by rw [comp_f, nmap_f_of_ne h h', comp_zero]
  · rw [comp_f, nmap_f_self, reassoc_of% h₂]
  · rw [comp_f, nmap_f_succ, ← assoc, p.comm, assoc, h₂]

include h₃ in
lemma nmap_p : nmap hab ρ ≫ p = nmap hab ρ := by
  refine f_cases a b ?_ ?_ fun r h h' ↦ by rw [comp_f, nmap_f_of_ne h h', zero_comp]
  · rw [comp_f, nmap_f_self, assoc, ← p.comm, reassoc_of% h₃]
  · rw [comp_f, nmap_f_succ, assoc, h₃]

include h₁ in
lemma nmap_idem : nmap hab ρ ≫ nmap hab ρ = nmap hab ρ := by
  refine f_cases a b ?_ ?_ fun r h h' ↦ by rw [comp_f, nmap_f_of_ne h h', zero_comp]
  · rw [comp_f, nmap_f_self, assoc, reassoc_of% h₁]
  · rw [comp_f, nmap_f_succ]
    simp only [assoc]
    rw [h₁]

omit h₁ h₂ h₃ in

protected def cancel (p : D ⟶ D) (hab : a + 1 = b) (ρ : D.X a ⟶ D.X b) : D ⟶ D := p - nmap hab ρ

lemma cancel_f_of_ne {r : ℤ} (h : r ≠ a) (h' : r ≠ b) : (KarCancel.cancel p hab ρ).f r = p.f r := by
  rw [KarCancel.cancel, sub_f_apply, nmap_f_of_ne h h', sub_zero]

lemma cancel_f_self : (KarCancel.cancel p hab ρ).f a = p.f a - ρ ≫ D.d b a := by
  rw [KarCancel.cancel, sub_f_apply, nmap_f_self]

lemma cancel_f_succ : (KarCancel.cancel p hab ρ).f b = p.f b - D.d b a ≫ ρ := by
  rw [KarCancel.cancel, sub_f_apply, nmap_f_succ]

include h₁ h₂ h₃ in
lemma cancel_idem (hp : p ≫ p = p) : KarCancel.cancel p hab ρ ≫ KarCancel.cancel p hab ρ = KarCancel.cancel p hab ρ := by
  rw [KarCancel.cancel, sub_comp, comp_sub, comp_sub, hp, p_nmap h₂, nmap_p h₃, nmap_idem h₁]
  abel

include h₂ in
lemma p_cancel (hp : p ≫ p = p) : p ≫ KarCancel.cancel p hab ρ = KarCancel.cancel p hab ρ := by
  rw [KarCancel.cancel, comp_sub, hp, p_nmap h₂]

include h₃ in
lemma cancel_p (hp : p ≫ p = p) : KarCancel.cancel p hab ρ ≫ p = KarCancel.cancel p hab ρ := by
  rw [KarCancel.cancel, sub_comp, hp, nmap_p h₃]

private def cancelHomotopy : Homotopy (KarCancel.cancel p hab ρ) p :=
  (Homotopy.equivSubZero.symm (LTheory.homotopyCongr (Homotopy.nullHomotopy' (KarCancel.hom a b hab ρ))
    (by rw [KarCancel.cancel, sub_sub_cancel]; rfl) rfl)).symm

include h₁ h₂ h₃ in

protected def cancelEquiv (hp : p ≫ p = p) : LTheory.KarHtpyEquiv p (KarCancel.cancel p hab ρ) where
  f := KarCancel.cancel p hab ρ
  g := KarCancel.cancel p hab ρ
  pf := p_cancel h₂ hp
  fp := cancel_idem h₁ h₂ h₃ hp
  pg := cancel_idem h₁ h₂ h₃ hp
  gp := cancel_p h₃ hp
  fg := LTheory.homotopyCongr cancelHomotopy (cancel_idem h₁ h₂ h₃ hp).symm rfl
  gf := Homotopy.ofEq (cancel_idem h₁ h₂ h₃ hp)

end KarCancel

variable {V : Type*} [Category V] [Preadditive V] [HasBinaryBiproducts V]

protected structure RawPair (J : Compression.StrictInvolution V) (N : ℤ) where
  C : ChainComplex V ℤ
  p : C ⟶ C
  p_idem : p ≫ p = p
  φ : Compression.dualComplex J N C ⟶ C
  φ_kar : Compression.dualHom J N p ≫ φ ≫ p = φ
  φ_symm : LTheory.IsStrictSymm J N φ
  φ_poincare : LTheory.IsPoincare J N p φ
  D : ChainComplex V ℤ
  pD : D ⟶ D
  pD_idem : pD ≫ pD = pD
  support : LTheory.SupportedIn pD 0 (N + 1)
  j : C ⟶ D
  j_kar : p ≫ j ≫ pD = j
  δφ : Homotopy (Compression.dualHom J N j ≫ φ ≫ j) 0
  δφ_kar : ∀ r r', (Compression.dualHom J N pD).f r ≫ δφ.hom r r' ≫ pD.f r' = δφ.hom r r'
  symm : LTheory.IsSymmHomotopy J N δφ
  poincare : LTheory.IsKarEquiv (Compression.dualHom J (N + 1) (LTheory.coneMap p pD (comm_of_kar p_idem pD_idem j_kar)))
    pD (LTheory.relDuality δφ)

namespace RawPair

variable {J : Compression.StrictInvolution V} {N : ℤ} (X : LTheory.RawPair J N) {C' : ChainComplex V ℤ}
  {p' : C' ⟶ C'} (e : LTheory.KarHtpyEquiv X.p p')

@[simp] lemma p_idem_simp.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (self : HSFormal.LTheory.RawPair.{_lu0, _lu1} J N), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.RawPair.p.{_lu0, _lu1} self) (HSFormal.LTheory.RawPair.p.{_lu0, _lu1} self)) (HSFormal.LTheory.RawPair.p.{_lu0, _lu1} self) := @HSFormal.LTheory.RawPair.p_idem.{_lu0, _lu1}
@[simp] lemma p_idem_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (self : HSFormal.LTheory.RawPair.{_lu0, _lu1} J N) {Z : ChainComplex.{_lu1, _lu0, 0} V ℤ} (h : Quiver.Hom.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.RawPair.C.{_lu0, _lu1} self) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.RawPair.p.{_lu0, _lu1} self) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.RawPair.p.{_lu0, _lu1} self) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.RawPair.p.{_lu0, _lu1} self) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.RawPair.p_idem.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp] lemma pD_idem_simp.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (self : HSFormal.LTheory.RawPair.{_lu0, _lu1} J N), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.RawPair.pD.{_lu0, _lu1} self) (HSFormal.LTheory.RawPair.pD.{_lu0, _lu1} self)) (HSFormal.LTheory.RawPair.pD.{_lu0, _lu1} self) := @HSFormal.LTheory.RawPair.pD_idem.{_lu0, _lu1}
@[simp] lemma pD_idem_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (self : HSFormal.LTheory.RawPair.{_lu0, _lu1} J N) {Z : ChainComplex.{_lu1, _lu0, 0} V ℤ} (h : Quiver.Hom.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.RawPair.D.{_lu0, _lu1} self) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.RawPair.pD.{_lu0, _lu1} self) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.RawPair.pD.{_lu0, _lu1} self) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.RawPair.pD.{_lu0, _lu1} self) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.RawPair.pD_idem.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e

@[simp]
lemma j_comp_pD : X.j ≫ X.pD = X.j := kar_right X.pD_idem X.j_kar

@[simp]
lemma p_comp_j : X.p ≫ X.j = X.j := kar_left X.p_idem X.j_kar

protected abbrev bdTransport (hp' : p' ≫ p' = p') (hs : LTheory.SupportedIn p' 0 N) : LTheory.SymPoincare J N where
  C := C'
  p := p'
  p_idem := hp'
  support := hs
  φ := Compression.dualHom J N e.f ≫ X.φ ≫ e.f
  φ_kar := by simp only [assoc, e.fp]; rw [← assoc, ← dualHom_comp, e.fp]
  symm := X.φ_symm.conj e.f
  poincare := (e.dual J N).isKarEquiv.comp (LTheory.IsKarEquiv.comp X.φ_poincare e.isKarEquiv
    (dualHom_idem X.p_idem) X.p_idem hp') (dualHom_idem hp') (dualHom_idem X.p_idem) hp'

@[simp] lemma bdTransport_C.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (X : HSFormal.LTheory.RawPair.{_lu0, _lu1} J N) {C' : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p' : Quiver.Hom.{_lu1, max _lu0 _lu1} C' C'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu1, _lu0} (HSFormal.LTheory.RawPair.p.{_lu0, _lu1} X) p') (hp' : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p' p') p') (hs : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} p' 0 N), Eq.{(max _lu0 _lu1) + 1} (HSFormal.LTheory.SymPoincare.C.{_lu1, _lu0} (HSFormal.LTheory.RawPair.bdTransport.{_lu0, _lu1} X e hp' hs)) C' := by intros; rfl
@[simp] lemma bdTransport_p.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (X : HSFormal.LTheory.RawPair.{_lu0, _lu1} J N) {C' : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p' : Quiver.Hom.{_lu1, max _lu0 _lu1} C' C'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu1, _lu0} (HSFormal.LTheory.RawPair.p.{_lu0, _lu1} X) p') (hp' : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p' p') p') (hs : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} p' 0 N), Eq.{_lu1 + 1} (HSFormal.LTheory.SymPoincare.p.{_lu1, _lu0} (HSFormal.LTheory.RawPair.bdTransport.{_lu0, _lu1} X e hp' hs)) p' := by intros; rfl
@[simp] lemma bdTransport_φ.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (X : HSFormal.LTheory.RawPair.{_lu0, _lu1} J N) {C' : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p' : Quiver.Hom.{_lu1, max _lu0 _lu1} C' C'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu1, _lu0} (HSFormal.LTheory.RawPair.p.{_lu0, _lu1} X) p') (hp' : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p' p') p') (hs : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} p' 0 N), Eq.{_lu1 + 1} (HSFormal.LTheory.SymPoincare.φ.{_lu1, _lu0} (HSFormal.LTheory.RawPair.bdTransport.{_lu0, _lu1} X e hp' hs)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.Compression.dualHom.{_lu0, _lu1} J N (HSFormal.LTheory.KarHtpyEquiv.f.{_lu1, _lu0} e)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.RawPair.φ.{_lu0, _lu1} X) (HSFormal.LTheory.KarHtpyEquiv.f.{_lu1, _lu0} e))) := by intros; rfl
variable [Linear ℚ V]

protected def bdW₀ : Homotopy (Compression.dualHom J N (e.f ≫ e.g) ≫ X.φ ≫ e.f ≫ e.g) X.φ :=
  LTheory.karHomotopy (p := Compression.dualHom J N X.p) (q := X.p)
    (LTheory.homotopyCongr (LTheory.conjHomotopy e.fg (Homotopy.refl X.φ)) rfl X.φ_kar)
    (by simp only [assoc, e.gp]; rw [← assoc (Compression.dualHom J N X.p), ← dualHom_comp, assoc, e.gp])
    X.φ_kar

omit [Linear ℚ V] in
lemma bdW₀_kar (r r' : ℤ) : (Compression.dualHom J N X.p).f r ≫ (X.bdW₀ e).hom r r' ≫ X.p.f r' =
    (X.bdW₀ e).hom r r' := by
  have h₁ (i : ℤ) : X.p.f i ≫ X.p.f i = X.p.f i := idem_f X.p_idem i
  have h₂ : J.star (X.p.f (N - r)) ≫ J.star (X.p.f (N - r)) = J.star (X.p.f (N - r)) := by
    rw [← J.star_comp, h₁]
  simp [RawPair.bdW₀, h₁, reassoc_of% h₂]

protected def bdW : Homotopy (Compression.dualHom J N (e.f ≫ e.g) ≫ X.φ ≫ e.f ≫ e.g) X.φ :=
  LTheory.symmHomotopy (X.φ_symm.conj _) X.φ_symm (X.bdW₀ e)

lemma bdW_kar (r r' : ℤ) : (Compression.dualHom J N X.p).f r ≫ (X.bdW e).hom r r' ≫ X.p.f r' =
    (X.bdW e).hom r r' :=
  kar_symmHomotopy_hom X.p_idem _ _ _ (X.bdW₀_kar e) r r'

protected def transportBdδφ₀ :
    Homotopy (Compression.dualHom J N X.j ≫ (Compression.dualHom J N (e.f ≫ e.g) ≫ X.φ ≫ e.f ≫ e.g) ≫ X.j) 0 :=
  (((X.bdW e).compRight X.j).compLeft (Compression.dualHom J N X.j)).trans X.δφ

protected def transportBdδφ : Homotopy (Compression.dualHom J N (e.g ≫ X.j) ≫ (Compression.dualHom J N e.f ≫ X.φ ≫ e.f) ≫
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
  have hC := isKarEquiv_coneMap hp' X.pD_idem X.p_idem X.pD_idem hj X.j_kar e.g_kar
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
    (dualHom_idem (coneMap_idem _ X.p_idem X.pD_idem))
    (dualHom_idem (coneMap_idem _ hp' X.pD_idem)) X.pD_idem
  · rw [coneMap_comp, coneMap_comp]; congr 1 <;> simp
  · have hφ' : Compression.dualHom J N p' ≫ (Compression.dualHom J N e.f ≫ X.φ ≫ e.f) =
        Compression.dualHom J N e.f ≫ X.φ ≫ e.f := by rw [← assoc, ← dualHom_comp, e.fp]
    rw [← assoc, dualHom_coneMap_comp_relDuality _ _ hφ' hl, relDuality_comp_pD (by simp) _ hr]

protected abbrev transportBd (hp' : p' ≫ p' = p') (hs : LTheory.SupportedIn p' 0 N) : LTheory.SymPair J N where
  bd := X.bdTransport e hp' hs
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

@[simp] lemma transportBd_D.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (X : HSFormal.LTheory.RawPair.{_lu0, _lu1} J N) {C' : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p' : Quiver.Hom.{_lu1, max _lu0 _lu1} C' C'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu1, _lu0} (HSFormal.LTheory.RawPair.p.{_lu0, _lu1} X) p') [CategoryTheory.Linear.{0, _lu1, _lu0} ℚ V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu1, _lu0} V] (hp' : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p' p') p') (hs : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} p' 0 N), Eq.{(max _lu0 _lu1) + 1} (HSFormal.LTheory.SymPair.D.{_lu1, _lu0} (HSFormal.LTheory.RawPair.transportBd.{_lu0, _lu1} X e hp' hs)) (HSFormal.LTheory.RawPair.D.{_lu0, _lu1} X) := by intros; rfl
@[simp] lemma transportBd_bd.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (X : HSFormal.LTheory.RawPair.{_lu0, _lu1} J N) {C' : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p' : Quiver.Hom.{_lu1, max _lu0 _lu1} C' C'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu1, _lu0} (HSFormal.LTheory.RawPair.p.{_lu0, _lu1} X) p') [CategoryTheory.Linear.{0, _lu1, _lu0} ℚ V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu1, _lu0} V] (hp' : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p' p') p') (hs : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} p' 0 N), Eq.{max (_lu0 + 1) (_lu1 + 1)} (HSFormal.LTheory.SymPair.bd.{_lu1, _lu0} (HSFormal.LTheory.RawPair.transportBd.{_lu0, _lu1} X e hp' hs)) (HSFormal.LTheory.RawPair.bdTransport.{_lu0, _lu1} X e hp' hs) := by intros; rfl
@[simp] lemma transportBd_j.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (X : HSFormal.LTheory.RawPair.{_lu0, _lu1} J N) {C' : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p' : Quiver.Hom.{_lu1, max _lu0 _lu1} C' C'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu1, _lu0} (HSFormal.LTheory.RawPair.p.{_lu0, _lu1} X) p') [CategoryTheory.Linear.{0, _lu1, _lu0} ℚ V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu1, _lu0} V] (hp' : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p' p') p') (hs : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} p' 0 N), Eq.{_lu1 + 1} (HSFormal.LTheory.SymPair.j.{_lu1, _lu0} (HSFormal.LTheory.RawPair.transportBd.{_lu0, _lu1} X e hp' hs)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.KarHtpyEquiv.g.{_lu1, _lu0} e) (HSFormal.LTheory.RawPair.j.{_lu0, _lu1} X)) := by intros; rfl
@[simp] lemma transportBd_pD.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (X : HSFormal.LTheory.RawPair.{_lu0, _lu1} J N) {C' : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p' : Quiver.Hom.{_lu1, max _lu0 _lu1} C' C'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu1, _lu0} (HSFormal.LTheory.RawPair.p.{_lu0, _lu1} X) p') [CategoryTheory.Linear.{0, _lu1, _lu0} ℚ V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu1, _lu0} V] (hp' : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p' p') p') (hs : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} p' 0 N), Eq.{_lu1 + 1} (HSFormal.LTheory.SymPair.pD.{_lu1, _lu0} (HSFormal.LTheory.RawPair.transportBd.{_lu0, _lu1} X e hp' hs)) (HSFormal.LTheory.RawPair.pD.{_lu0, _lu1} X) := by intros; rfl
@[simp] lemma transportBd_δφ.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (X : HSFormal.LTheory.RawPair.{_lu0, _lu1} J N) {C' : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p' : Quiver.Hom.{_lu1, max _lu0 _lu1} C' C'} (e : HSFormal.LTheory.KarHtpyEquiv.{_lu1, _lu0} (HSFormal.LTheory.RawPair.p.{_lu0, _lu1} X) p') [CategoryTheory.Linear.{0, _lu1, _lu0} ℚ V] [CategoryTheory.Limits.HasFiniteBiproducts.{_lu1, _lu0} V] (hp' : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p' p') p') (hs : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} p' 0 N), Eq.{_lu1 + 1} (HSFormal.LTheory.SymPair.δφ.{_lu1, _lu0} (HSFormal.LTheory.RawPair.transportBd.{_lu0, _lu1} X e hp' hs)) (HSFormal.LTheory.RawPair.transportBdδφ.{_lu0, _lu1} X e) := by intros; rfl
end RawPair

namespace SymComplex

variable {J : Compression.StrictInvolution V} {N : ℤ} (X : LTheory.SymComplex J (N + 1))

protected abbrev rawBoundaryPair (h : LTheory.SupportedIn X.p 0 (N + 1)) : LTheory.RawPair J N where
  C := X.bdC
  p := X.bdP
  p_idem := X.bdP_idem
  φ := X.bdφ
  φ_kar := X.bdφ_kar
  φ_symm := X.bdφ_symm
  φ_poincare := X.bdφ_poincare
  D := Compression.dualComplex J (N + 1) X.C
  pD := Compression.dualHom J (N + 1) X.p
  pD_idem := X.dualHom_p_idem
  support := (h.dualHom (J := J) (N := N + 1)).mono (by omega) (by omega)
  j := X.bdJ
  j_kar := X.bdJ_kar
  δφ := X.bdRel
  δφ_kar r r' := by simp [SymComplex.bdRel, Homotopy.ofEq]
  symm := by
    rw [LTheory.IsSymmHomotopy, transposeHomotopy_hom]
    funext r r'
    simp [SymComplex.bdRel, Homotopy.ofEq, LTheory.transposeHomFamily]
  poincare := X.isKarEquiv_relDuality

@[simp] lemma rawBoundaryPair_C_X.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (X : HSFormal.LTheory.SymComplex.{_lu1, _lu0} J (HAdd.hAdd.{0, 0, 0} N 1)) (h : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.SymComplex.p.{_lu1, _lu0} X) 0 (HAdd.hAdd.{0, 0, 0} N 1)) (n : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.RawPair.C.{_lu0, _lu1} (HSFormal.LTheory.SymComplex.rawBoundaryPair.{_lu0, _lu1} X h)) n) (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.cone.{_lu1, _lu0} (HSFormal.LTheory.SymComplex.φ.{_lu1, _lu0} X)) (HAdd.hAdd.{0, 0, 0} n 1)) := by intros; rfl
@[simp] lemma rawBoundaryPair_C_d.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (X : HSFormal.LTheory.SymComplex.{_lu1, _lu0} J (HAdd.hAdd.{0, 0, 0} N 1)) (h : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.SymComplex.p.{_lu1, _lu0} X) 0 (HAdd.hAdd.{0, 0, 0} N 1)) (n n' : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.d.{_lu1, _lu0, 0} (HSFormal.LTheory.RawPair.C.{_lu0, _lu1} (HSFormal.LTheory.SymComplex.rawBoundaryPair.{_lu0, _lu1} X h)) n n') (Neg.neg.{_lu1} (HomologicalComplex.d.{_lu1, _lu0, 0} (HSFormal.LTheory.cone.{_lu1, _lu0} (HSFormal.LTheory.SymComplex.φ.{_lu1, _lu0} X)) (HAdd.hAdd.{0, 0, 0} n 1) (HAdd.hAdd.{0, 0, 0} n' 1))) := by intros; rfl
@[simp] lemma rawBoundaryPair_D_X.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (X : HSFormal.LTheory.SymComplex.{_lu1, _lu0} J (HAdd.hAdd.{0, 0, 0} N 1)) (h : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.SymComplex.p.{_lu1, _lu0} X) 0 (HAdd.hAdd.{0, 0, 0} N 1)) (r : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.RawPair.D.{_lu0, _lu1} (HSFormal.LTheory.SymComplex.rawBoundaryPair.{_lu0, _lu1} X h)) r) (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.SymComplex.C.{_lu1, _lu0} X) (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) r)) := by intros; rfl
@[simp] lemma rawBoundaryPair_D_d.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (X : HSFormal.LTheory.SymComplex.{_lu1, _lu0} J (HAdd.hAdd.{0, 0, 0} N 1)) (h : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.SymComplex.p.{_lu1, _lu0} X) 0 (HAdd.hAdd.{0, 0, 0} N 1)) (r r' : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.d.{_lu1, _lu0, 0} (HSFormal.LTheory.RawPair.D.{_lu0, _lu1} (HSFormal.LTheory.SymComplex.rawBoundaryPair.{_lu0, _lu1} X h)) r r') (HSMul.hSMul.{0, _lu1, _lu1} r.negOnePow (HSFormal.Compression.StrictInvolution.star.{_lu0, _lu1} J (HomologicalComplex.d.{_lu1, _lu0, 0} (HSFormal.LTheory.SymComplex.C.{_lu1, _lu0} X) (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) r') (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} N 1) r)))) := by intros; rfl
@[simp] lemma rawBoundaryPair_j.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (X : HSFormal.LTheory.SymComplex.{_lu1, _lu0} J (HAdd.hAdd.{0, 0, 0} N 1)) (h : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.SymComplex.p.{_lu1, _lu0} X) 0 (HAdd.hAdd.{0, 0, 0} N 1)), Eq.{_lu1 + 1} (HSFormal.LTheory.RawPair.j.{_lu0, _lu1} (HSFormal.LTheory.SymComplex.rawBoundaryPair.{_lu0, _lu1} X h)) (HSFormal.LTheory.SymComplex.bdJ.{_lu1, _lu0} X) := by intros; rfl
@[simp] lemma rawBoundaryPair_p.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (X : HSFormal.LTheory.SymComplex.{_lu1, _lu0} J (HAdd.hAdd.{0, 0, 0} N 1)) (h : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.SymComplex.p.{_lu1, _lu0} X) 0 (HAdd.hAdd.{0, 0, 0} N 1)), Eq.{_lu1 + 1} (HSFormal.LTheory.RawPair.p.{_lu0, _lu1} (HSFormal.LTheory.SymComplex.rawBoundaryPair.{_lu0, _lu1} X h)) (HSFormal.LTheory.SymComplex.bdP.{_lu1, _lu0} X) := by intros; rfl
@[simp] lemma rawBoundaryPair_pD.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (X : HSFormal.LTheory.SymComplex.{_lu1, _lu0} J (HAdd.hAdd.{0, 0, 0} N 1)) (h : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.SymComplex.p.{_lu1, _lu0} X) 0 (HAdd.hAdd.{0, 0, 0} N 1)), Eq.{_lu1 + 1} (HSFormal.LTheory.RawPair.pD.{_lu0, _lu1} (HSFormal.LTheory.SymComplex.rawBoundaryPair.{_lu0, _lu1} X h)) (HSFormal.Compression.dualHom.{_lu0, _lu1} J (HAdd.hAdd.{0, 0, 0} N 1) (HSFormal.LTheory.SymComplex.p.{_lu1, _lu0} X)) := by intros; rfl
@[simp] lemma rawBoundaryPair_δφ.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (X : HSFormal.LTheory.SymComplex.{_lu1, _lu0} J (HAdd.hAdd.{0, 0, 0} N 1)) (h : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.SymComplex.p.{_lu1, _lu0} X) 0 (HAdd.hAdd.{0, 0, 0} N 1)), Eq.{_lu1 + 1} (HSFormal.LTheory.RawPair.δφ.{_lu0, _lu1} (HSFormal.LTheory.SymComplex.rawBoundaryPair.{_lu0, _lu1} X h)) (HSFormal.LTheory.SymComplex.bdRel.{_lu1, _lu0} X) := by intros; rfl
@[simp] lemma rawBoundaryPair_φ.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu1} V} {N : ℤ} (X : HSFormal.LTheory.SymComplex.{_lu1, _lu0} J (HAdd.hAdd.{0, 0, 0} N 1)) (h : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} (HSFormal.LTheory.SymComplex.p.{_lu1, _lu0} X) 0 (HAdd.hAdd.{0, 0, 0} N 1)), Eq.{_lu1 + 1} (HSFormal.LTheory.RawPair.φ.{_lu0, _lu1} (HSFormal.LTheory.SymComplex.rawBoundaryPair.{_lu0, _lu1} X h)) (HSFormal.LTheory.SymComplex.bdφ.{_lu1, _lu0} X) := by intros; rfl
variable [Linear ℚ V] [HasFiniteBiproducts V]

protected abbrev boundaryPairOf (h : LTheory.SupportedIn X.p 0 (N + 1)) {C' : ChainComplex V ℤ} {p' : C' ⟶ C'}
    (e : LTheory.KarHtpyEquiv X.bdP p') (hp' : p' ≫ p' = p') (hs : LTheory.SupportedIn p' 0 N) : LTheory.SymPair J N :=
  (X.rawBoundaryPair h).transportBd e hp' hs

end SymComplex

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.Domination
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression

noncomputable section

namespace FFLift

variable {V W : Type*} [Category V] [Preadditive V] [Category W] [Preadditive W]
  {Φ : V ⥤ W} [Φ.Additive] (hΦ : Φ.FullyFaithful) {X Y : ChainComplex V ℤ}

private abbrev preimH (g : (Φ.mapHomologicalComplex _).obj X ⟶ (Φ.mapHomologicalComplex _).obj Y) :
    X ⟶ Y where
  f n := hΦ.preimage (g.f n)
  comm' i j _ := hΦ.map_injective (by
    have hg : g.f i ≫ Φ.map (Y.d i j) = Φ.map (X.d i j) ≫ g.f j := g.comm i j
    rw [Functor.map_comp, Functor.map_comp]
    erw [hΦ.map_preimage, hΦ.map_preimage]
    exact hg)

@[simp] lemma preimH_f.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu0} {W : Type _lu1} [CategoryTheory.Category.{_lu2, _lu0} V] [CategoryTheory.Preadditive.{_lu2, _lu0} V] [CategoryTheory.Category.{_lu3, _lu1} W] [CategoryTheory.Preadditive.{_lu3, _lu1} W] {Φ : CategoryTheory.Functor.{_lu2, _lu3, _lu0, _lu1} V W} [CategoryTheory.Functor.Additive.{_lu2, _lu0, _lu3, _lu1} Φ] (hΦ : CategoryTheory.Functor.FullyFaithful.{_lu2, _lu3, _lu0, _lu1} Φ) {X Y : ChainComplex.{_lu2, _lu0, 0} V ℤ} (g : Quiver.Hom.{_lu3, max _lu1 _lu3} (CategoryTheory.Functor.obj.{_lu2, _lu3, max _lu0 _lu2, max _lu1 _lu3} (CategoryTheory.Functor.mapHomologicalComplex.{0, _lu2, _lu0, _lu3, _lu1} Φ (ComplexShape.down.{0} ℤ)) X) (CategoryTheory.Functor.obj.{_lu2, _lu3, max _lu0 _lu2, max _lu1 _lu3} (CategoryTheory.Functor.mapHomologicalComplex.{0, _lu2, _lu0, _lu3, _lu1} Φ (ComplexShape.down.{0} ℤ)) Y)) (n : ℤ), Eq.{_lu2 + 1} (HomologicalComplex.Hom.f.{_lu2, _lu0, 0} (HSFormal.LTheory.FFLift.preimH.{_lu0, _lu1, _lu2, _lu3} hΦ g) n) (CategoryTheory.Functor.FullyFaithful.preimage.{_lu2, _lu3, _lu0, _lu1} hΦ (HomologicalComplex.Hom.f.{_lu3, _lu1, 0} g n)) := by intros; rfl
@[simp]
lemma map_preimH (g : (Φ.mapHomologicalComplex _).obj X ⟶ (Φ.mapHomologicalComplex _).obj Y) :
    (Φ.mapHomologicalComplex _).map (preimH hΦ g) = g := by
  ext n; exact hΦ.map_preimage (g.f n)

include hΦ in
lemma mapH_injective {f f' : X ⟶ Y}
    (h : (Φ.mapHomologicalComplex _).map f = (Φ.mapHomologicalComplex _).map f') : f = f' := by
  ext n; exact hΦ.map_injective (congrArg (fun x ↦ x.f n) h)

private def preimHomotopy {f f' : X ⟶ Y} (H : Homotopy ((Φ.mapHomologicalComplex _).map f)
    ((Φ.mapHomologicalComplex _).map f')) : Homotopy f f' where
  hom i j := hΦ.preimage (H.hom i j)
  zero i j h := hΦ.map_injective (by
    rw [Φ.map_zero]
    exact (hΦ.map_preimage (H.hom i j)).trans (H.zero i j h))
  comm i := hΦ.map_injective (by
    have this := homotopy_comm H i (i - 1) (i + 1) (down_rel_pred i) (down_rel_succ i)
    let h1 : Φ.obj (X.X (i - 1)) ⟶ Φ.obj (Y.X i) := H.hom (i - 1) i
    let h2 : Φ.obj (X.X i) ⟶ Φ.obj (Y.X (i + 1)) := H.hom i (i + 1)
    have hcomm : Φ.map (f.f i) = Φ.map (X.d i (i - 1)) ≫ h1 +
        h2 ≫ Φ.map (Y.d (i + 1) i) + Φ.map (f'.f i) := this
    rw [dNext_eq _ (down_rel_pred i), prevD_eq _ (down_rel_succ i)]
    rw [Functor.map_add, Functor.map_add, Functor.map_comp, Functor.map_comp]
    erw [hΦ.map_preimage h1, hΦ.map_preimage h2]
    exact hcomm)

section Inv

variable {J : Compression.StrictInvolution V} {J' : Compression.StrictInvolution W} (Ψ : LTheory.InvFunctor J J')
  (hΨ : Ψ.F.FullyFaithful) {N : ℤ}

@[simp]
lemma mapH_preimH {X Y : ChainComplex V ℤ} (g : Ψ.mapC X ⟶ Ψ.mapC Y) :
    Ψ.mapH (preimH hΨ g) = g :=
  map_preimH hΨ g

include hΨ in
lemma mapDual_injective {C D : ChainComplex V ℤ} {φ φ' : Compression.dualComplex J N C ⟶ D}
    (h : Ψ.mapDual φ = Ψ.mapDual φ') : φ = φ' := by
  ext r; exact hΨ.map_injective (show Ψ.F.map (φ.f r) = Ψ.F.map (φ'.f r) from congrArg (fun x ↦ x.f r) h)

variable (X : ChainComplex V ℤ) (e : X ⟶ X)

lemma mapH_dualHom_comp_hom :
    Ψ.mapH (Compression.dualHom J N e) ≫ (Ψ.mapDualIso N X).hom =
      (Ψ.mapDualIso N X).hom ≫ Compression.dualHom J' N (Ψ.mapH e) := by
  rw [Ψ.dualHom_mapH]; simp

lemma mapH_dualHom_comp_hom_assoc.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu0} {W : Type _lu1} [CategoryTheory.Category.{_lu3, _lu0} V] [CategoryTheory.Preadditive.{_lu3, _lu0} V] [CategoryTheory.Category.{_lu2, _lu1} W] [CategoryTheory.Preadditive.{_lu2, _lu1} W] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu3} V} {J' : HSFormal.Compression.StrictInvolution.{_lu1, _lu2} W} (Ψ : HSFormal.LTheory.InvFunctor.{_lu3, _lu2, _lu0, _lu1} J J') {N : ℤ} (X : ChainComplex.{_lu3, _lu0, 0} V ℤ) (e : Quiver.Hom.{_lu3, max _lu0 _lu3} X X) {Z : ChainComplex.{_lu2, _lu1, 0} W ℤ} (h : Quiver.Hom.{_lu2, max _lu1 _lu2} (HSFormal.Compression.dualComplex.{_lu1, _lu2} J' N (HSFormal.LTheory.InvFunctor.mapC.{_lu3, _lu2, _lu0, _lu1} Ψ X)) Z), Eq.{_lu2 + 1} (CategoryTheory.CategoryStruct.comp.{_lu2, max _lu1 _lu2} (HSFormal.LTheory.InvFunctor.mapH.{_lu3, _lu2, _lu0, _lu1} Ψ (HSFormal.Compression.dualHom.{_lu0, _lu3} J N e)) (CategoryTheory.CategoryStruct.comp.{_lu2, max _lu1 _lu2} (CategoryTheory.Iso.hom.{_lu2, max _lu1 _lu2} (HSFormal.LTheory.InvFunctor.mapDualIso.{_lu3, _lu2, _lu0, _lu1} N Ψ X)) h)) (CategoryTheory.CategoryStruct.comp.{_lu2, max _lu1 _lu2} (CategoryTheory.Iso.hom.{_lu2, max _lu1 _lu2} (HSFormal.LTheory.InvFunctor.mapDualIso.{_lu3, _lu2, _lu0, _lu1} N Ψ X)) (CategoryTheory.CategoryStruct.comp.{_lu2, max _lu1 _lu2} (HSFormal.Compression.dualHom.{_lu1, _lu2} J' N (HSFormal.LTheory.InvFunctor.mapH.{_lu3, _lu2, _lu0, _lu1} Ψ e)) h)) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.FFLift.mapH_dualHom_comp_hom.{_lu0, _lu1, _lu2, _lu3} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma inv_comp_mapH_dualHom :
    (Ψ.mapDualIso N X).inv ≫ Ψ.mapH (Compression.dualHom J N e) =
      Compression.dualHom J' N (Ψ.mapH e) ≫ (Ψ.mapDualIso N X).inv := by
  rw [Ψ.dualHom_mapH]; simp

variable {X} (φ : Compression.dualComplex J' N (Ψ.mapC X) ⟶ Ψ.mapC X)

private abbrev preimDual : Compression.dualComplex J N X ⟶ X := preimH hΨ ((Ψ.mapDualIso N X).hom ≫ φ)

@[simp]
lemma mapDual_preimDual : Ψ.mapDual (preimDual Ψ hΨ φ) = φ := by
  rw [Ψ.mapDual_eq, preimDual, mapH_preimH, Iso.inv_hom_id_assoc]

private def preimPoincare (he : e ≫ e = e) (hs : LTheory.SupportedIn e 0 N)
    (hkar : Compression.dualHom J' N (Ψ.mapH e) ≫ φ ≫ Ψ.mapH e = φ) (hsymm : LTheory.IsStrictSymm J' N φ)
    (hP : LTheory.IsPoincare J' N (Ψ.mapH e) φ) : LTheory.SymPoincare J N where
  C := X
  p := e
  p_idem := he
  support := hs
  φ := preimDual Ψ hΨ φ
  φ_kar := mapH_injective hΨ (by
    simp only [Functor.map_comp, map_preimH, assoc, mapH_dualHom_comp_hom_assoc, hkar])
  symm := mapDual_injective Ψ hΨ (by
    rw [← Ψ.transposeHom_mapDual, mapDual_preimDual]; exact hsymm)
  poincare := by
    obtain ⟨ψ, hψ, ⟨H₁⟩, ⟨H₂⟩⟩ := hP
    refine ⟨preimH hΨ (ψ ≫ (Ψ.mapDualIso N X).inv), mapH_injective hΨ ?_,
      ⟨preimHomotopy hΨ (LTheory.homotopyCongr H₁ ?_ rfl)⟩,
      ⟨preimHomotopy hΨ (LTheory.homotopyCongr ((H₂.compRight (Ψ.mapDualIso N X).inv).compLeft
        (Ψ.mapDualIso N X).hom) ?_ ?_)⟩⟩
    · simp only [Functor.map_comp, map_preimH, assoc, inv_comp_mapH_dualHom]
      rw [← assoc (Ψ.mapH e), ← assoc (Ψ.mapH e ≫ ψ), assoc (Ψ.mapH e), hψ]
    · simp
    · simp
    · rw [Ψ.dualHom_mapH]; simp

@[simp] lemma preimPoincare_C.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu0} {W : Type _lu1} [CategoryTheory.Category.{_lu2, _lu0} V] [CategoryTheory.Preadditive.{_lu2, _lu0} V] [CategoryTheory.Category.{_lu3, _lu1} W] [CategoryTheory.Preadditive.{_lu3, _lu1} W] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu2} V} {J' : HSFormal.Compression.StrictInvolution.{_lu1, _lu3} W} (Ψ : HSFormal.LTheory.InvFunctor.{_lu2, _lu3, _lu0, _lu1} J J') (hΨ : CategoryTheory.Functor.FullyFaithful.{_lu2, _lu3, _lu0, _lu1} (HSFormal.LTheory.InvFunctor.F.{_lu2, _lu3, _lu0, _lu1} Ψ)) {N : ℤ} {X : ChainComplex.{_lu2, _lu0, 0} V ℤ} (e : Quiver.Hom.{_lu2, max _lu0 _lu2} X X) (φ : Quiver.Hom.{_lu3, max _lu3 _lu1} (HSFormal.Compression.dualComplex.{_lu1, _lu3} J' N (HSFormal.LTheory.InvFunctor.mapC.{_lu2, _lu3, _lu0, _lu1} Ψ X)) (HSFormal.LTheory.InvFunctor.mapC.{_lu2, _lu3, _lu0, _lu1} Ψ X)) (he : Eq.{_lu2 + 1} (CategoryTheory.CategoryStruct.comp.{_lu2, max _lu0 _lu2} e e) e) (hs : HSFormal.LTheory.SupportedIn.{_lu2, _lu0} e 0 N) (hkar : Eq.{_lu3 + 1} (CategoryTheory.CategoryStruct.comp.{_lu3, max _lu1 _lu3} (HSFormal.Compression.dualHom.{_lu1, _lu3} J' N (HSFormal.LTheory.InvFunctor.mapH.{_lu2, _lu3, _lu0, _lu1} Ψ e)) (CategoryTheory.CategoryStruct.comp.{_lu3, max _lu1 _lu3} φ (HSFormal.LTheory.InvFunctor.mapH.{_lu2, _lu3, _lu0, _lu1} Ψ e))) φ) (hsymm : HSFormal.LTheory.IsStrictSymm.{_lu3, _lu1} J' N φ) (hP : HSFormal.LTheory.IsPoincare.{_lu3, _lu1} J' N (HSFormal.LTheory.InvFunctor.mapH.{_lu2, _lu3, _lu0, _lu1} Ψ e) φ), Eq.{(max _lu0 _lu2) + 1} (HSFormal.LTheory.SymPoincare.C.{_lu2, _lu0} (HSFormal.LTheory.FFLift.preimPoincare.{_lu0, _lu1, _lu2, _lu3} Ψ hΨ e φ he hs hkar hsymm hP)) X := by intros; rfl
@[simp] lemma preimPoincare_p.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu0} {W : Type _lu1} [CategoryTheory.Category.{_lu2, _lu0} V] [CategoryTheory.Preadditive.{_lu2, _lu0} V] [CategoryTheory.Category.{_lu3, _lu1} W] [CategoryTheory.Preadditive.{_lu3, _lu1} W] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu2} V} {J' : HSFormal.Compression.StrictInvolution.{_lu1, _lu3} W} (Ψ : HSFormal.LTheory.InvFunctor.{_lu2, _lu3, _lu0, _lu1} J J') (hΨ : CategoryTheory.Functor.FullyFaithful.{_lu2, _lu3, _lu0, _lu1} (HSFormal.LTheory.InvFunctor.F.{_lu2, _lu3, _lu0, _lu1} Ψ)) {N : ℤ} {X : ChainComplex.{_lu2, _lu0, 0} V ℤ} (e : Quiver.Hom.{_lu2, max _lu0 _lu2} X X) (φ : Quiver.Hom.{_lu3, max _lu3 _lu1} (HSFormal.Compression.dualComplex.{_lu1, _lu3} J' N (HSFormal.LTheory.InvFunctor.mapC.{_lu2, _lu3, _lu0, _lu1} Ψ X)) (HSFormal.LTheory.InvFunctor.mapC.{_lu2, _lu3, _lu0, _lu1} Ψ X)) (he : Eq.{_lu2 + 1} (CategoryTheory.CategoryStruct.comp.{_lu2, max _lu0 _lu2} e e) e) (hs : HSFormal.LTheory.SupportedIn.{_lu2, _lu0} e 0 N) (hkar : Eq.{_lu3 + 1} (CategoryTheory.CategoryStruct.comp.{_lu3, max _lu1 _lu3} (HSFormal.Compression.dualHom.{_lu1, _lu3} J' N (HSFormal.LTheory.InvFunctor.mapH.{_lu2, _lu3, _lu0, _lu1} Ψ e)) (CategoryTheory.CategoryStruct.comp.{_lu3, max _lu1 _lu3} φ (HSFormal.LTheory.InvFunctor.mapH.{_lu2, _lu3, _lu0, _lu1} Ψ e))) φ) (hsymm : HSFormal.LTheory.IsStrictSymm.{_lu3, _lu1} J' N φ) (hP : HSFormal.LTheory.IsPoincare.{_lu3, _lu1} J' N (HSFormal.LTheory.InvFunctor.mapH.{_lu2, _lu3, _lu0, _lu1} Ψ e) φ), Eq.{_lu2 + 1} (HSFormal.LTheory.SymPoincare.p.{_lu2, _lu0} (HSFormal.LTheory.FFLift.preimPoincare.{_lu0, _lu1, _lu2, _lu3} Ψ hΨ e φ he hs hkar hsymm hP)) e := by intros; rfl
@[simp] lemma preimPoincare_φ.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu0} {W : Type _lu1} [CategoryTheory.Category.{_lu2, _lu0} V] [CategoryTheory.Preadditive.{_lu2, _lu0} V] [CategoryTheory.Category.{_lu3, _lu1} W] [CategoryTheory.Preadditive.{_lu3, _lu1} W] {J : HSFormal.Compression.StrictInvolution.{_lu0, _lu2} V} {J' : HSFormal.Compression.StrictInvolution.{_lu1, _lu3} W} (Ψ : HSFormal.LTheory.InvFunctor.{_lu2, _lu3, _lu0, _lu1} J J') (hΨ : CategoryTheory.Functor.FullyFaithful.{_lu2, _lu3, _lu0, _lu1} (HSFormal.LTheory.InvFunctor.F.{_lu2, _lu3, _lu0, _lu1} Ψ)) {N : ℤ} {X : ChainComplex.{_lu2, _lu0, 0} V ℤ} (e : Quiver.Hom.{_lu2, max _lu0 _lu2} X X) (φ : Quiver.Hom.{_lu3, max _lu3 _lu1} (HSFormal.Compression.dualComplex.{_lu1, _lu3} J' N (HSFormal.LTheory.InvFunctor.mapC.{_lu2, _lu3, _lu0, _lu1} Ψ X)) (HSFormal.LTheory.InvFunctor.mapC.{_lu2, _lu3, _lu0, _lu1} Ψ X)) (he : Eq.{_lu2 + 1} (CategoryTheory.CategoryStruct.comp.{_lu2, max _lu0 _lu2} e e) e) (hs : HSFormal.LTheory.SupportedIn.{_lu2, _lu0} e 0 N) (hkar : Eq.{_lu3 + 1} (CategoryTheory.CategoryStruct.comp.{_lu3, max _lu1 _lu3} (HSFormal.Compression.dualHom.{_lu1, _lu3} J' N (HSFormal.LTheory.InvFunctor.mapH.{_lu2, _lu3, _lu0, _lu1} Ψ e)) (CategoryTheory.CategoryStruct.comp.{_lu3, max _lu1 _lu3} φ (HSFormal.LTheory.InvFunctor.mapH.{_lu2, _lu3, _lu0, _lu1} Ψ e))) φ) (hsymm : HSFormal.LTheory.IsStrictSymm.{_lu3, _lu1} J' N φ) (hP : HSFormal.LTheory.IsPoincare.{_lu3, _lu1} J' N (HSFormal.LTheory.InvFunctor.mapH.{_lu2, _lu3, _lu0, _lu1} Ψ e) φ), Eq.{_lu2 + 1} (HSFormal.LTheory.SymPoincare.φ.{_lu2, _lu0} (HSFormal.LTheory.FFLift.preimPoincare.{_lu0, _lu1, _lu2, _lu3} Ψ hΨ e φ he hs hkar hsymm hP)) (HSFormal.LTheory.FFLift.preimDual.{_lu0, _lu1, _lu2, _lu3} Ψ hΨ φ) := by intros; rfl
lemma map_preimPoincare_φ (he : e ≫ e = e) (hs : LTheory.SupportedIn e 0 N)
    (hkar : Compression.dualHom J' N (Ψ.mapH e) ≫ φ ≫ Ψ.mapH e = φ) (hsymm : LTheory.IsStrictSymm J' N φ)
    (hP : LTheory.IsPoincare J' N (Ψ.mapH e) φ) :
    ((preimPoincare Ψ hΨ e φ he hs hkar hsymm hP).map Ψ).φ = φ := by
  simp only [LTheory.SymPoincare.map_φ, preimPoincare_φ]
  exact mapDual_preimDual (Ψ := Ψ) (hΨ := hΨ) (φ := φ)

end Inv

end FFLift

section MapCone

open homotopyCofiber

variable {V W : Type*} [Category V] [Preadditive V] [HasBinaryBiproducts V] [Category W]
  [Preadditive W] [HasBinaryBiproducts W] (Φ : V ⥤ W) [Φ.Additive] {B D B' D' : ChainComplex V ℤ}
  (j : B ⟶ D)

private def mapConeInv : LTheory.cone ((Φ.mapHomologicalComplex _).map j) ⟶
    (Φ.mapHomologicalComplex _).obj (LTheory.cone j) :=
  desc _ ((Φ.mapHomologicalComplex _).map (inr j))
    (LTheory.homotopyCongr (Φ.mapHomotopy (inrCompHomotopy j down_exists_rel)) (Functor.map_comp _ _ _)
      (Functor.map_zero _ _ _))

@[simp]
lemma inlX_mapConeInv (i k : ℤ) (hk : (ComplexShape.down ℤ).Rel i k) :
    inlX ((Φ.mapHomologicalComplex _).map j) k i hk ≫ (mapConeInv Φ j).f i =
      Φ.map (inlX j k i hk) := by
  simp [mapConeInv, LTheory.homotopyCongr, inrCompHomotopy_hom _ _ _ _ hk]; rfl

@[simp] lemma inlX_mapConeInv_assoc.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu0} {W : Type _lu1} [CategoryTheory.Category.{_lu3, _lu0} V] [CategoryTheory.Preadditive.{_lu3, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu3, _lu0} V] [CategoryTheory.Category.{_lu2, _lu1} W] [CategoryTheory.Preadditive.{_lu2, _lu1} W] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu2, _lu1} W] (Φ : CategoryTheory.Functor.{_lu3, _lu2, _lu0, _lu1} V W) [CategoryTheory.Functor.Additive.{_lu3, _lu0, _lu2, _lu1} Φ] {B D : ChainComplex.{_lu3, _lu0, 0} V ℤ} (j : Quiver.Hom.{_lu3, max _lu0 _lu3} B D) (i k : ℤ) (hk : ComplexShape.Rel.{0} (ComplexShape.down.{0} ℤ) i k) {Z : W} (h : Quiver.Hom.{_lu2, _lu1} (HomologicalComplex.X.{_lu2, _lu1, 0} (CategoryTheory.Functor.obj.{_lu3, _lu2, max _lu0 _lu3, max _lu1 _lu2} (CategoryTheory.Functor.mapHomologicalComplex.{0, _lu3, _lu0, _lu2, _lu1} Φ (ComplexShape.down.{0} ℤ)) (HSFormal.LTheory.cone.{_lu3, _lu0} j)) i) Z), Eq.{_lu2 + 1} (CategoryTheory.CategoryStruct.comp.{_lu2, _lu1} (HomologicalComplex.homotopyCofiber.inlX.{_lu2, _lu1, 0} (CategoryTheory.Functor.map.{_lu3, _lu2, max _lu0 _lu3, max _lu1 _lu2} (CategoryTheory.Functor.mapHomologicalComplex.{0, _lu3, _lu0, _lu2, _lu1} Φ (ComplexShape.down.{0} ℤ)) j) k i hk) (CategoryTheory.CategoryStruct.comp.{_lu2, _lu1} (HomologicalComplex.Hom.f.{_lu2, _lu1, 0} (HSFormal.LTheory.mapConeInv.{_lu0, _lu1, _lu3, _lu2} Φ j) i) h)) (CategoryTheory.CategoryStruct.comp.{_lu2, _lu1} (CategoryTheory.Functor.map.{_lu3, _lu2, _lu0, _lu1} Φ (HomologicalComplex.homotopyCofiber.inlX.{_lu3, _lu0, 0} j k i hk)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14 _p15 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.inlX_mapConeInv.{_lu0, _lu1, _lu2, _lu3} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _p14 _p15) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma inrX_mapConeInv (i : ℤ) :
    inrX ((Φ.mapHomologicalComplex _).map j) i ≫ (mapConeInv Φ j).f i = Φ.map (inrX j i) := by
  simp [mapConeInv]; rfl

@[simp] lemma inrX_mapConeInv_assoc.{_lu0, _lu1, _lu2, _lu3} : ∀ {V : Type _lu0} {W : Type _lu1} [CategoryTheory.Category.{_lu3, _lu0} V] [CategoryTheory.Preadditive.{_lu3, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu3, _lu0} V] [CategoryTheory.Category.{_lu2, _lu1} W] [CategoryTheory.Preadditive.{_lu2, _lu1} W] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu2, _lu1} W] (Φ : CategoryTheory.Functor.{_lu3, _lu2, _lu0, _lu1} V W) [CategoryTheory.Functor.Additive.{_lu3, _lu0, _lu2, _lu1} Φ] {B D : ChainComplex.{_lu3, _lu0, 0} V ℤ} (j : Quiver.Hom.{_lu3, max _lu0 _lu3} B D) (i : ℤ) {Z : W} (h : Quiver.Hom.{_lu2, _lu1} (HomologicalComplex.X.{_lu2, _lu1, 0} (CategoryTheory.Functor.obj.{_lu3, _lu2, max _lu0 _lu3, max _lu1 _lu2} (CategoryTheory.Functor.mapHomologicalComplex.{0, _lu3, _lu0, _lu2, _lu1} Φ (ComplexShape.down.{0} ℤ)) (HSFormal.LTheory.cone.{_lu3, _lu0} j)) i) Z), Eq.{_lu2 + 1} (CategoryTheory.CategoryStruct.comp.{_lu2, _lu1} (HomologicalComplex.homotopyCofiber.inrX.{_lu2, _lu1, 0} (CategoryTheory.Functor.map.{_lu3, _lu2, max _lu0 _lu3, max _lu1 _lu2} (CategoryTheory.Functor.mapHomologicalComplex.{0, _lu3, _lu0, _lu2, _lu1} Φ (ComplexShape.down.{0} ℤ)) j) i) (CategoryTheory.CategoryStruct.comp.{_lu2, _lu1} (HomologicalComplex.Hom.f.{_lu2, _lu1, 0} (HSFormal.LTheory.mapConeInv.{_lu0, _lu1, _lu3, _lu2} Φ j) i) h)) (CategoryTheory.CategoryStruct.comp.{_lu2, _lu1} (CategoryTheory.Functor.map.{_lu3, _lu2, _lu0, _lu1} Φ (HomologicalComplex.homotopyCofiber.inrX.{_lu3, _lu0, 0} j i)) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.inrX_mapConeInv.{_lu0, _lu1, _lu2, _lu3} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _p10 _p11 _p12 _p13) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
private def mapConeX (i : ℤ) : Φ.obj ((LTheory.cone j).X i) ⟶ (LTheory.cone ((Φ.mapHomologicalComplex _).map j)).X i :=
  Φ.map (fstX j i (i - 1) (down_rel_pred i)) ≫
      inlX ((Φ.mapHomologicalComplex _).map j) (i - 1) i (down_rel_pred i) +
    Φ.map (sndX j i) ≫ inrX ((Φ.mapHomologicalComplex _).map j) i

protected instance (i : ℤ) : IsIso ((mapConeInv Φ j).f i) := by
  let g1 : ((Φ.mapHomologicalComplex _).obj (LTheory.cone j)).X i ⟶
      ((Φ.mapHomologicalComplex _).obj B).X (i - 1) :=
    Φ.map (fstX j i (i - 1) (down_rel_pred i))
  let g2 : ((Φ.mapHomologicalComplex _).obj (LTheory.cone j)).X i ⟶
      ((Φ.mapHomologicalComplex _).obj D).X i :=
    Φ.map (sndX j i)
  let inl' : ((Φ.mapHomologicalComplex _).obj B).X (i - 1) ⟶
      (LTheory.cone ((Φ.mapHomologicalComplex _).map j)).X i :=
    inlX ((Φ.mapHomologicalComplex _).map j) (i - 1) i (down_rel_pred i)
  let inr' : ((Φ.mapHomologicalComplex _).obj D).X i ⟶
      (LTheory.cone ((Φ.mapHomologicalComplex _).map j)).X i :=
    inrX ((Φ.mapHomologicalComplex _).map j) i
  let a1 : ((Φ.mapHomologicalComplex _).obj B).X (i - 1) ⟶
      ((Φ.mapHomologicalComplex _).obj (LTheory.cone j)).X i :=
    Φ.map (inlX j (i - 1) i (down_rel_pred i))
  let a2 : ((Φ.mapHomologicalComplex _).obj D).X i ⟶
      ((Φ.mapHomologicalComplex _).obj (LTheory.cone j)).X i :=
    Φ.map (inrX j i)
  have hinl : inl' ≫ (mapConeInv Φ j).f i = a1 :=
    inlX_mapConeInv Φ j i (i - 1) (down_rel_pred i)
  have hinr : inr' ≫ (mapConeInv Φ j).f i = a2 :=
    inrX_mapConeInv Φ j i
  refine ⟨mapConeX Φ j i, ?_, ?_⟩
  · apply ext_from_X ((Φ.mapHomologicalComplex _).map j) (i - 1) i (down_rel_pred i)
    · change inl' ≫ (mapConeInv Φ j).f i ≫ (g1 ≫ inl' + g2 ≫ inr') = inl' ≫ 𝟙 _
      rw [comp_add, comp_add, ← assoc, ← assoc, hinl, ← assoc, ← assoc, hinl]
      have h1 : a1 ≫ g1 = 𝟙 _ := by
        change Φ.map (inlX j (i - 1) i (down_rel_pred i)) ≫ Φ.map (fstX j i (i - 1) (down_rel_pred i)) = _
        rw [← Φ.map_comp, inlX_fstX, Φ.map_id]; rfl
      have h2 : a1 ≫ g2 = 0 := by
        change Φ.map (inlX j (i - 1) i (down_rel_pred i)) ≫ Φ.map (sndX j i) = 0
        rw [← Φ.map_comp, inlX_sndX, Φ.map_zero]
      rw [h1, h2, zero_comp, add_zero, id_comp, comp_id]
    · change inr' ≫ (mapConeInv Φ j).f i ≫ (g1 ≫ inl' + g2 ≫ inr') = inr' ≫ 𝟙 _
      rw [comp_add, comp_add, ← assoc, ← assoc, hinr, ← assoc, ← assoc, hinr]
      have h1 : a2 ≫ g1 = 0 := by
        change Φ.map (inrX j i) ≫ Φ.map (fstX j i (i - 1) (down_rel_pred i)) = 0
        rw [← Φ.map_comp, inrX_fstX, Φ.map_zero]
      have h2 : a2 ≫ g2 = 𝟙 _ := by
        change Φ.map (inrX j i) ≫ Φ.map (sndX j i) = _
        rw [← Φ.map_comp, inrX_sndX, Φ.map_id]; rfl
      rw [h1, h2, zero_comp, zero_add, id_comp, comp_id]
  · change (g1 ≫ inl' + g2 ≫ inr') ≫ (mapConeInv Φ j).f i = 𝟙 _
    rw [add_comp, assoc, assoc, hinl, hinr]
    change Φ.map (fstX j i (i - 1) (down_rel_pred i)) ≫ Φ.map (inlX j (i - 1) i (down_rel_pred i)) +
        Φ.map (sndX j i) ≫ Φ.map (inrX j i) = 𝟙 (Φ.obj ((LTheory.cone j).X i))
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add,
      ← LTheory.cone.id_X j i (i - 1) (down_rel_pred i)]
    exact Φ.map_id _

protected instance isIso_mapConeInv : IsIso (mapConeInv Φ j) := Hom.isIso_of_components _

variable {j} {j' : B' ⟶ D'}

lemma coneMap_comp_mapConeInv {m : B ⟶ B'} {n : D ⟶ D'} (h : m ≫ j' = j ≫ n) :
    LTheory.coneMap ((Φ.mapHomologicalComplex _).map m) ((Φ.mapHomologicalComplex _).map n)
        (by simp only [← Functor.map_comp, h]) ≫ mapConeInv Φ j' =
      mapConeInv Φ j ≫ (Φ.mapHomologicalComplex _).map (LTheory.coneMap m n h) := by
  ext i
  apply ext_from_X ((Φ.mapHomologicalComplex _).map j) (i - 1) i (down_rel_pred i)
  · simp only [comp_f, inlX_coneMap_f_assoc, inlX_mapConeInv_assoc, inlX_mapConeInv]
    change Φ.map (m.f (i - 1)) ≫ Φ.map (inlX j' (i - 1) i (down_rel_pred i)) =
      Φ.map (inlX j (i - 1) i (down_rel_pred i)) ≫ Φ.map ((LTheory.coneMap m n h).f i)
    rw [← Functor.map_comp, ← Functor.map_comp, inlX_coneMap_f]
  · simp only [comp_f, inrX_coneMap_f_assoc, inrX_mapConeInv_assoc, inrX_mapConeInv]
    change Φ.map (n.f i) ≫ Φ.map (inrX j' i) = Φ.map (inrX j i) ≫ Φ.map ((LTheory.coneMap m n h).f i)
    rw [← Functor.map_comp, ← Functor.map_comp, inrX_coneMap_f]

end MapCone

section KarLemmas

variable {V : Type*} [Category V] [Preadditive V]

lemma coneMap_congr' [HasBinaryBiproducts V] {B D B' D' : ChainComplex V ℤ} {j : B ⟶ D}
    {j' : B' ⟶ D'} {m m' : B ⟶ B'} {n n' : D ⟶ D'} (h : m ≫ j' = j ≫ n) (h' : m' ≫ j' = j ≫ n')
    (hm : m = m') (hn : n = n') : LTheory.coneMap m n h = LTheory.coneMap m' n' h' := by
  subst hm hn; rfl

lemma homotopy_zero_of_isKarEquiv {X Y : ChainComplex V ℤ} {e : X ⟶ X} {e' : Y ⟶ Y}
    {f : X ⟶ Y} (h : LTheory.IsKarEquiv e e' f) (H : Homotopy e' 0) : Nonempty (Homotopy e 0) := by
  obtain ⟨g, hg, -, ⟨H₂⟩⟩ := h
  exact ⟨H₂.symm.trans (LTheory.homotopyCongr ((Homotopy.refl f).comp (H.comp (Homotopy.refl (g ≫ e))))
    (by rw [hg]) (by simp))⟩

private def homotopyZeroOfIso {X Y : ChainComplex V ℤ} (a : X ⟶ Y) [IsIso a] {u : X ⟶ X} {v : Y ⟶ Y}
    (h : u ≫ a = a ≫ v) (H : Homotopy u 0) : Homotopy v 0 :=
  LTheory.homotopyCongr ((Homotopy.refl (inv a)).comp (H.comp (Homotopy.refl a)))
    (by rw [h, IsIso.inv_hom_id_assoc]) (by simp)

private def coneIdHomotopy [HasBinaryBiproducts V] {C : ChainComplex V ℤ} {p : C ⟶ C} (hp : p ≫ p = p)
    (h : p ≫ p = p ≫ p) : Homotopy (LTheory.coneMap (j := p) (j' := p) p p h) 0 :=
  LTheory.homotopyCongr (LTheory.coneNullHomotopy p p p) (coneMap_congr' _ _ hp hp) rfl

end KarLemmas

section Compress

variable {V : Type*} [Category V] [Preadditive V] {D : ChainComplex V ℤ} (p : D ⟶ D)

private abbrev compressC : ChainComplex V ℤ where
  X := D.X
  d i j := p.f i ≫ D.d i j
  shape i j h := by rw [D.shape i j h, comp_zero]
  d_comp_d' i j k _ _ := by
    simp only [assoc]
    rw [← p.comm_assoc]
    simp

@[simp] lemma compressC_X.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {D : ChainComplex.{_lu1, _lu0, 0} V ℤ} (p : Quiver.Hom.{_lu1, max _lu0 _lu1} D D) (a : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.compressC.{_lu0, _lu1} p) a) (HomologicalComplex.X.{_lu1, _lu0, 0} D a) := by intros; rfl
@[simp] lemma compressC_d.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {D : ChainComplex.{_lu1, _lu0, 0} V ℤ} (p : Quiver.Hom.{_lu1, max _lu0 _lu1} D D) (i j : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.d.{_lu1, _lu0, 0} (HSFormal.LTheory.compressC.{_lu0, _lu1} p) i j) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} p i) (HomologicalComplex.d.{_lu1, _lu0, 0} D i j)) := by intros; rfl
lemma p_f_comp_d_eq_zero {p : D ⟶ D} {lo hi : ℤ} (hs : LTheory.SupportedIn p lo hi) {i j : ℤ}
    (h : ¬ (lo ≤ i ∧ i ≤ hi ∧ lo ≤ j ∧ j ≤ hi)) : p.f i ≫ D.d i j = 0 := by
  by_cases hi' : lo ≤ i ∧ i ≤ hi
  · rw [p.comm, hs j (by omega), comp_zero]
  · rw [hs i (by omega), zero_comp]

private def degIndicator (K : ChainComplex V ℤ) (lo hi : ℤ)
    (hK : ∀ i j, ¬ (lo ≤ i ∧ i ≤ hi ∧ lo ≤ j ∧ j ≤ hi) → K.d i j = 0) : K ⟶ K where
  f n := if lo ≤ n ∧ n ≤ hi then 𝟙 _ else 0
  comm' i j _ := by
    by_cases h : lo ≤ i ∧ i ≤ hi ∧ lo ≤ j ∧ j ≤ hi
    · rw [if_pos ⟨h.1, h.2.1⟩, if_pos ⟨h.2.2.1, h.2.2.2⟩, id_comp, comp_id]
    · rw [hK i j h, comp_zero, zero_comp]

@[simp] lemma degIndicator_f.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] (K : ChainComplex.{_lu1, _lu0, 0} V ℤ) (lo hi : ℤ) (hK : ∀ (i j : ℤ), ¬(LE.le.{0} lo i ∧ LE.le.{0} i hi ∧ LE.le.{0} lo j ∧ LE.le.{0} j hi) → Eq.{_lu1 + 1} (HomologicalComplex.d.{_lu1, _lu0, 0} K i j) 0) (n : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} (HSFormal.LTheory.degIndicator.{_lu0, _lu1} K lo hi hK) n) (ite.{_lu1 + 1} (LE.le.{0} lo n ∧ LE.le.{0} n hi) (CategoryTheory.CategoryStruct.id.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} K n)) 0) := by intros; rfl
lemma degIndicator_idem (K : ChainComplex V ℤ) (lo hi : ℤ)
    (hK : ∀ i j, ¬ (lo ≤ i ∧ i ≤ hi ∧ lo ≤ j ∧ j ≤ hi) → K.d i j = 0) :
    degIndicator K lo hi hK ≫ degIndicator K lo hi hK = degIndicator K lo hi hK := by
  ext n; simp only [comp_f, degIndicator_f]; split_ifs <;> simp

lemma supportedIn_degIndicator (K : ChainComplex V ℤ) (lo hi : ℤ)
    (hK : ∀ i j, ¬ (lo ≤ i ∧ i ≤ hi ∧ lo ≤ j ∧ j ≤ hi) → K.d i j = 0) :
    LTheory.SupportedIn (degIndicator K lo hi hK) lo hi := fun r hr ↦ by
  rw [degIndicator_f, if_neg (by omega)]

variable {p} (hp : p ≫ p = p)
include hp

private def toCompress : D ⟶ compressC p where
  f n := p.f n
  comm' i j _ := by rw [compressC_d, idem_f_assoc hp, p.comm]

omit hp in
@[simp] lemma toCompress_f.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {D : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p : Quiver.Hom.{_lu1, max _lu0 _lu1} D D} (hp : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p p) p) (n : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} (HSFormal.LTheory.toCompress.{_lu0, _lu1} hp) n) (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} p n) := by intros; rfl
private def fromCompress : compressC p ⟶ D where
  f n := p.f n
  comm' i j _ := by simp only [compressC_d, assoc, ← p.comm, idem_f_assoc hp]

omit hp in
@[simp] lemma fromCompress_f.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {D : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p : Quiver.Hom.{_lu1, max _lu0 _lu1} D D} (hp : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p p) p) (n : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} (HSFormal.LTheory.fromCompress.{_lu0, _lu1} hp) n) (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} p n) := by intros; rfl
@[simp]
lemma p_comp_toCompress : p ≫ toCompress hp = toCompress hp := by ext n; simp [idem_f hp]

omit hp in
@[simp] lemma p_comp_toCompress_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {D : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p : Quiver.Hom.{_lu1, max _lu0 _lu1} D D} (hp : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p p) p) {Z : ChainComplex.{_lu1, _lu0, 0} V ℤ} (h : Quiver.Hom.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.compressC.{_lu0, _lu1} p) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.toCompress.{_lu0, _lu1} hp) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.toCompress.{_lu0, _lu1} hp) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.p_comp_toCompress.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma fromCompress_comp_p : fromCompress hp ≫ p = fromCompress hp := by ext n; simp [idem_f hp]

@[simp]
lemma toCompress_comp_fromCompress : toCompress hp ≫ fromCompress hp = p := by
  ext n; simp [idem_f hp]

omit hp in
@[simp] lemma toCompress_comp_fromCompress_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {D : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p : Quiver.Hom.{_lu1, max _lu0 _lu1} D D} (hp : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p p) p) {Z : ChainComplex.{_lu1, _lu0, 0} V ℤ} (h : Quiver.Hom.{_lu1, max _lu0 _lu1} D Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.toCompress.{_lu0, _lu1} hp) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.fromCompress.{_lu0, _lu1} hp) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.toCompress_comp_fromCompress.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
end Compress

namespace KaroubiFiltration

variable {A : LTheory.InvCat} (F : LTheory.KaroubiFiltration A)

protected abbrev inclI : LTheory.InvFunctor F.sub.inv A.inv := F.incl

protected abbrev projI : LTheory.InvFunctor A.inv F.quot.inv := F.proj

private def inclI_ff : F.inclI.F.FullyFaithful := F.U.fullyFaithfulι

protected def ContractibleMod {D : ChainComplex A ℤ} (p : D ⟶ D) : Prop :=
  ∃ e : D ⟶ D, p ≫ e ≫ p = e ∧ (∀ r, LTheory.FactorsThrough F.U (e.f r)) ∧ Nonempty (Homotopy e p)

variable {F}

theorem contractibleMod_of_homotopy {D : ChainComplex A ℤ} {p : D ⟶ D} (hp : p ≫ p = p)
    (H : Homotopy (F.projI.mapH p) 0) : F.ContractibleMod p := by
  let h : ∀ i j, D.X i ⟶ D.X j := fun i j ↦ F.liftQuotHom (H.hom i j)
  have hz : ∀ i j, ¬ (ComplexShape.down ℤ).Rel j i → h i j = 0 :=
    fun i j hij ↦ F.liftQuotHom_zero (H.zero i j hij)
  let e₀ := p - Homotopy.nullHomotopicMap h
  have H₀ : Homotopy e₀ p := (Homotopy.equivSubZero.symm (LTheory.homotopyCongr
    (Homotopy.nullHomotopy h hz) (sub_sub_cancel _ _).symm rfl)).symm
  have hU : ∀ r, LTheory.FactorsThrough F.U (e₀.f r) := fun r ↦ by
    have h₁ := homotopy_comm H r (r - 1) (r + 1) (down_rel_pred r) (down_rel_succ r)
    have h₂ := Homotopy.nullHomotopicMap_f (down_rel_succ r) (down_rel_pred r) h
    simp only [Functor.mapHomologicalComplex_map_f, Functor.mapHomologicalComplex_obj_d,
      zero_f, add_zero] at h₁
    let h1 : F.proj.F.obj (D.X (r - 1)) ⟶ F.proj.F.obj (D.X r) := H.hom (r - 1) r
    let h2 : F.proj.F.obj (D.X r) ⟶ F.proj.F.obj (D.X (r + 1)) := H.hom r (r + 1)
    have h1' : F.proj.F.map (p.f r) =
        F.proj.F.map (D.d r (r - 1)) ≫ h1 + h2 ≫ F.proj.F.map (D.d (r + 1) r) := h₁
    have key : F.proj.F.map (p.f r) = F.proj.F.map ((Homotopy.nullHomotopicMap h).f r) := by
      rw [h₂, Functor.map_add, Functor.map_comp, Functor.map_comp]
      erw [map_liftQuotHom, map_liftQuotHom]
      exact h1'
    simpa [e₀] using (F.proj_map_eq_iff _ _).mp key
  refine ⟨p ≫ e₀ ≫ p, by simp only [assoc, hp, reassoc_of% hp], fun r ↦ ?_,
    ⟨LTheory.homotopyCongr ((H₀.compRight p).compLeft p) rfl (by simp [hp])⟩⟩
  rw [comp_f, comp_f, ← assoc]
  exact ((hU r).comp_left _).comp_right _

lemma ContractibleMod.desusp {D : ChainComplex A ℤ} {p : D ⟶ D} (h : F.ContractibleMod p) :
    F.ContractibleMod (LTheory.desuspMap p) := by
  obtain ⟨e, he, hU, ⟨H⟩⟩ := h
  exact ⟨LTheory.desuspMap e, by rw [← desuspMap_comp, ← desuspMap_comp, he], fun r ↦ hU (r + 1),
    ⟨LTheory.homotopyCongr (LTheory.desuspHomotopy H) rfl rfl⟩⟩

variable (F)

protected structure Domination {D : ChainComplex A ℤ} (p : D ⟶ D) (lo hi : ℤ) where
  K : ChainComplex A ℤ
  mem : ∀ n, F.U (K.X n)
  q : K ⟶ K
  q_idem : q ≫ q = q
  support : LTheory.SupportedIn q lo hi
  i : D ⟶ K
  r : K ⟶ D
  i_kar : p ≫ i ≫ q = i
  r_kar : q ≫ r ≫ p = r
  ir : Homotopy (i ≫ r) p

variable {F}

theorem exists_domination {D : ChainComplex A ℤ} {p : D ⟶ D} (hp : p ≫ p = p) {lo hi : ℤ}
    (hs : LTheory.SupportedIn p lo hi) (hc : F.ContractibleMod p) : Nonempty (F.Domination p lo hi) := by
  obtain ⟨e, he, heU, ⟨H⟩⟩ := hc
  have hpe : p ≫ e = e := kar_left hp he
  let ec : compressC p ⟶ compressC p := fromCompress hp ≫ e ≫ toCompress hp
  have hec : ∀ n, ec.f n = e.f n := fun n ↦ by
    have := congrArg (fun x ↦ x.f n) he
    simp only [HomologicalComplex.comp_f] at this
    exact this
  obtain ⟨c, hc⟩ := F.exists_cascade_absorb hi
    (fun i j h ↦ by simp [hs i (Or.inr h)]) ec (fun r ↦ by rw [hec]; exact heU r)
  have hK : ∀ i j, ¬ (lo ≤ i ∧ i ≤ hi ∧ lo ≤ j ∧ j ≤ hi) → c.ePart.d i j = 0 :=
    fun i j h ↦ by simp [p_f_comp_d_eq_zero hs h]
  let q := degIndicator c.ePart lo hi hK
  have hq : q ≫ q = q := degIndicator_idem _ _ _ _
  have hfq : c.factor ec hc ≫ q = c.factor ec hc := by
    ext n
    simp only [comp_f, degIndicator_f, q]
    split_ifs with h
    · rw [comp_id]
    · rw [comp_zero, KaroubiFiltration.Cascade.factor_f, hec, ← hpe, comp_f, hs n (by omega), zero_comp,
        zero_comp]
  have hir : (toCompress hp ≫ c.factor ec hc) ≫ q ≫ c.ι ≫ fromCompress hp = e := by
    simp only [assoc]
    rw [reassoc_of% hfq, KaroubiFiltration.Cascade.factor_ι_assoc]
    simp [ec, he]
  exact ⟨{ K := c.ePart
           mem := c.ePart_mem
           q := q
           q_idem := hq
           support := supportedIn_degIndicator _ _ _ _
           i := toCompress hp ≫ c.factor ec hc
           r := q ≫ c.ι ≫ fromCompress hp
           i_kar := by rw [assoc, hfq, p_comp_toCompress_assoc]
           r_kar := by simp only [assoc, fromCompress_comp_p, reassoc_of% hq]
           ir := (Homotopy.ofEq hir).trans H }⟩

theorem exists_domination_of_isZero {D : ChainComplex A ℤ} {lo hi : ℤ}
    (hD : ∀ r, r < lo ∨ hi < r → IsZero (D.X r)) (H : Homotopy (𝟙 (F.projI.mapC D)) 0) :
    Nonempty (F.Domination (𝟙 D) lo hi) :=
  exists_domination (by simp) (fun r hr ↦ (hD r hr).eq_of_src _ _)
    (contractibleMod_of_homotopy (by simp)
      (LTheory.homotopyCongr H ((F.projI.F.mapHomologicalComplex _).map_id D).symm rfl))

private abbrev liftSubC (K : ChainComplex A ℤ) (h : ∀ n, F.U (K.X n)) : ChainComplex F.sub ℤ where
  X n := ⟨K.X n, h n⟩
  d i j := ObjectProperty.homMk (K.d i j)
  shape i j hij := F.U.fullyFaithfulι.map_injective (by
    erw [Functor.map_zero]; simp [K.shape i j hij])
  d_comp_d' i j k _ _ := F.U.fullyFaithfulι.map_injective (by
    erw [Functor.map_zero, Functor.map_comp]; simp)

@[simp] lemma liftSubC_X_obj : ∀ {A : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} (K : ChainComplex A.carrier ℤ) (h : ∀ (n : ℤ), F.U (K.X n)) (n : ℤ), ((HSFormal.LTheory.KaroubiFiltration.liftSubC K h).X n).obj = K.X n := by intros; rfl
@[simp] lemma liftSubC_d : ∀ {A : HSFormal.LTheory.InvCat} {F : HSFormal.LTheory.KaroubiFiltration A} (K : ChainComplex A.carrier ℤ) (h : ∀ (n : ℤ), F.U (K.X n)) (i j : ℤ), (HSFormal.LTheory.KaroubiFiltration.liftSubC K h).d i j = CategoryTheory.ObjectProperty.homMk (K.d i j) := by intros; rfl
variable (F) in

protected structure SubModel {D : ChainComplex A ℤ} (p : D ⟶ D) (lo hi : ℤ) where
  X : ChainComplex F.sub ℤ
  e : X ⟶ X
  e_idem : e ≫ e = e
  support : LTheory.SupportedIn e lo hi
  equiv : LTheory.KarHtpyEquiv p (F.inclI.mapH e)

theorem Domination.nonempty_subModel {D : ChainComplex A ℤ} {p : D ⟶ D} (hp : p ≫ p = p)
    {lo hi : ℤ} (dom : F.Domination p lo hi) : Nonempty (F.SubModel p lo hi) := by
  have hΦ := F.inclI_ff
  let K' := liftSubC dom.K dom.mem
  let q' : K' ⟶ K' := FFLift.preimH hΦ dom.q
  let E' : K' ⟶ K' := FFLift.preimH hΦ (dom.r ≫ dom.i)
  have hpi : p ≫ dom.i = dom.i := kar_left hp dom.i_kar
  have hiq : dom.i ≫ dom.q = dom.i := kar_right dom.q_idem dom.i_kar
  have hqr : dom.q ≫ dom.r = dom.r := kar_left dom.q_idem dom.r_kar
  have hrp : dom.r ≫ p = dom.r := kar_right hp dom.r_kar
  have hq_map : (F.inclI.F.mapHomologicalComplex _).map q' = dom.q := by
    ext r; exact hΦ.map_preimage (X := K'.X r) (Y := K'.X r) (dom.q.f r)
  have hmE : (F.inclI.F.mapHomologicalComplex _).map E' = dom.r ≫ dom.i := by
    ext r; exact hΦ.map_preimage (X := K'.X r) (Y := K'.X r) ((dom.r ≫ dom.i).f r)
  have hq' : q' ≫ q' = q' := FFLift.mapH_injective hΦ (by
    rw [Functor.map_comp, hq_map]; exact dom.q_idem)
  have hE' : q' ≫ E' ≫ q' = E' := FFLift.mapH_injective hΦ (by
    rw [Functor.map_comp, Functor.map_comp, hq_map, hmE]
    erw [assoc, hiq, reassoc_of% hqr]; rfl)
  have idem' : Homotopy (E' ≫ E') E' := FFLift.preimHomotopy hΦ (LTheory.homotopyCongr
    ((Homotopy.refl dom.r).comp (dom.ir.comp (Homotopy.refl dom.i)))
    (by rw [Functor.map_comp, hmE]; erw [assoc, assoc]; rfl)
    (by rw [hmE]; exact (reassoc_of% hrp) dom.i))
  have hs' : LTheory.SupportedIn q' lo hi := fun r hr ↦ hΦ.map_injective (by
    erw [Functor.map_zero]; exact (hΦ.map_preimage (X := K'.X r) (Y := K'.X r) (dom.q.f r)).trans
      (dom.support r hr))
  obtain ⟨S, hS⟩ := LTheory.KarSplitting.exists_splitting hq' hE' idem' hs'
  let T : Homotopy (S.ι ≫ E' ≫ S.r) S.e :=
    ((Homotopy.refl S.ι).comp (S.rι.symm.comp (Homotopy.refl S.r))).trans
      (LTheory.homotopyCongr (S.ιr.comp S.ιr) (by simp) S.e_idem)
  exact ⟨{ X := S.D
           e := S.e
           e_idem := S.e_idem
           support := hS
           equiv :=
            { f := dom.i ≫ F.inclI.mapH S.r
              g := F.inclI.mapH S.ι ≫ dom.r
              pf := by erw [← assoc, hpi]
              fp := by erw [assoc, ← Functor.map_comp, S.r_e]
              pg := by erw [← assoc, ← Functor.map_comp, S.e_ι]
              gp := by erw [assoc, hrp]
              fg := LTheory.homotopyCongr (((Homotopy.refl dom.i).comp
                  ((F.inclI.F.mapHomotopy S.rι).comp (Homotopy.refl dom.r))).trans
                  (LTheory.homotopyCongr (dom.ir.comp dom.ir) (by rw [hmE]; erw [assoc, assoc]; rfl) hp))
                (by rw [Functor.map_comp]; erw [assoc, assoc]; rfl) rfl
              gf := LTheory.homotopyCongr (F.inclI.F.mapHomotopy T)
                (by rw [Functor.map_comp, Functor.map_comp, hmE]; erw [assoc, assoc]; rfl) rfl } }⟩

theorem exists_subModel {D : ChainComplex A ℤ} {p : D ⟶ D} (hp : p ≫ p = p) {lo hi : ℤ}
    (hs : LTheory.SupportedIn p lo hi) (hc : F.ContractibleMod p) : Nonempty (F.SubModel p lo hi) :=
  (exists_domination hp hs hc).elim fun dom ↦ dom.nonempty_subModel hp

variable {N : ℤ}

theorem _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.SymPoincare.exists_sub (P : LTheory.SymPoincare A.inv N)
    (hc : F.ContractibleMod P.p) :
    ∃ Q : LTheory.SymPoincare F.sub.inv N, Nonempty (LTheory.SymPoincare.HomotopyIsometry P (Q.map F.inclI)) := by
  obtain ⟨M⟩ := LTheory.KaroubiFiltration.exists_subModel P.p_idem P.support hc
  have hp' : F.inclI.mapH M.e ≫ F.inclI.mapH M.e = F.inclI.mapH M.e := by
    rw [← Functor.map_comp, M.e_idem]
  have hs' : LTheory.SupportedIn (F.inclI.mapH M.e) 0 N := fun r hr ↦ by
    change F.inclI.F.map (M.e.f r) = 0
    rw [M.support r hr, Functor.map_zero]
  let P' := P.transport hp' hs' M.equiv
  refine ⟨FFLift.preimPoincare F.inclI F.inclI_ff M.e P'.φ M.e_idem M.support P'.φ_kar P'.symm
    P'.poincare, ⟨(P.transportIsometry hp' hs' M.equiv).trans
      (LTheory.SymPoincare.HomotopyIsometry.ofIso (Iso.refl _)
        ((Category.id_comp _).trans (Category.comp_id _).symm) ?_)⟩⟩
  rw [FFLift.map_preimPoincare_φ]
  simp [P']
  erw [dualHom_id, Category.id_comp, Category.comp_id]

theorem contractibleMod_desusp_cone {B D : ChainComplex A ℤ} {j : B ⟶ D} {pB : B ⟶ B}
    {pD : D ⟶ D} (hB : pB ≫ pB = pB) (hD : pD ≫ pD = pD) (hj : pB ≫ j ≫ pD = j)
    (h : LTheory.IsKarEquiv (F.projI.mapH pB) (F.projI.mapH pD) (F.projI.mapH j)) :
    F.ContractibleMod (LTheory.desuspMap (LTheory.coneMap pB pD (comm_of_kar hB hD hj))) := by
  have hB' : F.projI.mapH pB ≫ F.projI.mapH pB = F.projI.mapH pB := by
    rw [← Functor.map_comp, hB]
  have hD' : F.projI.mapH pD ≫ F.projI.mapH pD = F.projI.mapH pD := by
    rw [← Functor.map_comp, hD]
  have hj' : F.projI.mapH pB ≫ F.projI.mapH j ≫ F.projI.mapH pD = F.projI.mapH j := by
    rw [← Functor.map_comp, ← Functor.map_comp, hj]
  have hDD : F.projI.mapH pD ≫ F.projI.mapH pD ≫ F.projI.mapH pD = F.projI.mapH pD := by
    rw [hD', hD']
  have en : LTheory.IsKarEquiv (F.projI.mapH pD) (F.projI.mapH pD) (F.projI.mapH pD) :=
    ⟨F.projI.mapH pD, hDD, ⟨Homotopy.ofEq hD'⟩, ⟨Homotopy.ofEq hD'⟩⟩
  have K := isKarEquiv_coneMap hB' hD' hD' hD' hj' hDD hj' hDD rfl h en
  obtain ⟨H⟩ := homotopy_zero_of_isKarEquiv K (coneIdHomotopy hD' _)
  have hc := coneMap_comp_mapConeInv F.proj.F (j := j) (j' := j) (m := pB) (n := pD)
    (comm_of_kar hB hD hj)
  have H' : Homotopy (F.projI.mapH (LTheory.coneMap pB pD (comm_of_kar hB hD hj))) 0 :=
    homotopyZeroOfIso (mapConeInv F.proj.F j) hc H
  exact (contractibleMod_of_homotopy (coneMap_idem (comm_of_kar hB hD hj) hB hD) H').desusp

lemma isKarEquiv_mapH_of_isPoincare {C : ChainComplex A ℤ} {p : C ⟶ C}
    {φ : Compression.dualComplex A.inv N C ⟶ C}
    (h : LTheory.IsPoincare F.quot.inv N (F.projI.mapH p) (F.projI.mapDual φ)) :
    LTheory.IsKarEquiv (F.projI.mapH (Compression.dualHom A.inv N p)) (F.projI.mapH p) (F.projI.mapH φ) := by
  have h' := (isPoincare_iff.mp h).conjIso (F.projI.mapDualIso N C).symm
  have e₁ : (F.projI.mapDualIso N C).symm.inv ≫ Compression.dualHom F.quot.inv N (F.projI.mapH p) ≫
      (F.projI.mapDualIso N C).symm.hom = F.projI.mapH (Compression.dualHom A.inv N p) := by
    rw [F.projI.dualHom_mapH]; simp
  have e₂ : (F.projI.mapDualIso N C).symm.inv ≫ F.projI.mapDual φ = F.projI.mapH φ := by
    rw [F.projI.mapDual_eq]; simp
  rwa [e₁, e₂] at h'

theorem contractibleMod_bd {C : ChainComplex A ℤ} {p : C ⟶ C} (hp : p ≫ p = p)
    {φ : Compression.dualComplex A.inv (N + 1) C ⟶ C} (hφ : Compression.dualHom A.inv (N + 1) p ≫ φ ≫ p = φ)
    (hc : Compression.dualHom A.inv (N + 1) p ≫ φ = φ ≫ p)
    (h : LTheory.IsPoincare F.quot.inv (N + 1) (F.projI.mapH p) (F.projI.mapDual φ)) :
    F.ContractibleMod (LTheory.desuspMap (LTheory.coneMap (Compression.dualHom A.inv (N + 1) p) p hc)) :=
  contractibleMod_desusp_cone (dualHom_idem hp) hp hφ (isKarEquiv_mapH_of_isPoincare h)

theorem _root_.OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.SymComplex.exists_sub_boundary (X : LTheory.SymComplex A.inv (N + 1))
    (h : LTheory.SupportedIn X.p 1 (N + 1))
    (hX : LTheory.IsPoincare F.quot.inv (N + 1) (F.projI.mapH X.p) (F.projI.mapDual X.φ)) :
    ∃ Q : LTheory.SymPoincare F.sub.inv N,
      Nonempty (LTheory.SymPoincare.HomotopyIsometry (X.boundary h) (Q.map F.inclI)) :=
  LTheory.SymPoincare.exists_sub _ (LTheory.KaroubiFiltration.contractibleMod_bd X.p_idem X.φ_kar X.comm hX)

end KaroubiFiltration

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.FreeLineAux
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HomologicalComplex HSFormal.Compression
  homotopyCofiber

noncomputable section

namespace FreeLine

variable {V : Type*} [Category V] [Preadditive V]

section ETrick

variable [HasBinaryBiproducts V] {K : ChainComplex V ℤ} (a q : K ⟶ K)

protected def eDiff : K ⟶ K := q ≫ a + q - 𝟙 K

omit [HasBinaryBiproducts V] in
lemma eDiff_f (i : ℤ) : (FreeLine.eDiff a q).f i = q.f i ≫ a.f i + q.f i - 𝟙 _ := rfl

variable {a q}

omit [HasBinaryBiproducts V] in
lemma eDiff_sq_to (hq : q ≫ q = q) (hc : q ≫ a = a ≫ q) : q ≫ FreeLine.eDiff a q = a ≫ q := by
  rw [FreeLine.eDiff, comp_sub, comp_add, ← assoc, hq, comp_id, add_sub_cancel_right, hc]

omit [HasBinaryBiproducts V] in
lemma eDiff_sq_from (hq : q ≫ q = q) (hc : q ≫ a = a ≫ q) : q ≫ a = FreeLine.eDiff a q ≫ q := by
  rw [FreeLine.eDiff, sub_comp, add_comp, id_comp, hq, add_sub_cancel_right, assoc, ← hc, ← assoc, hq]

variable (hq : q ≫ q = q) (hc : q ≫ a = a ≫ q)

protected def eTo : LTheory.cone a ⟶ LTheory.cone (FreeLine.eDiff a q) := LTheory.coneMap q q (eDiff_sq_to hq hc)

protected def eFrom : LTheory.cone (FreeLine.eDiff a q) ⟶ LTheory.cone a := LTheory.coneMap q q (eDiff_sq_from hq hc)

lemma eTo_eq : FreeLine.eTo hq hc = LTheory.coneMap q q (eDiff_sq_to hq hc) := rfl

lemma eFrom_eq : FreeLine.eFrom hq hc = LTheory.coneMap q q (eDiff_sq_from hq hc) := rfl

private def eHomotopy : Homotopy (LTheory.coneMap q q (j := FreeLine.eDiff a q) (j' := FreeLine.eDiff a q)
    (by rw [eDiff_sq_to hq hc, ← hc, eDiff_sq_from hq hc])) (𝟙 _) :=
  LTheory.homotopyCongr (LTheory.coneHomotopy (𝟙 K - q) (m := q) (n := q) (m' := 𝟙 K) (n' := 𝟙 K) _ (by simp)
      (by
        rw [comp_sub, comp_id, ← eDiff_sq_from hq hc]
        simp only [FreeLine.eDiff]; abel)
      (by
        rw [sub_comp, id_comp, eDiff_sq_to hq hc, ← hc]
        simp only [FreeLine.eDiff]; abel)) rfl (coneMap_id _)

protected def eTrick : LTheory.KarHtpyEquiv (LTheory.coneMap q q hc : LTheory.cone a ⟶ LTheory.cone a) (𝟙 (LTheory.cone (FreeLine.eDiff a q))) where
  f := FreeLine.eTo hq hc
  g := FreeLine.eFrom hq hc
  pf := by rw [FreeLine.eTo, coneMap_comp]; congr 1
  fp := comp_id _
  pg := id_comp _
  gp := by rw [FreeLine.eFrom, coneMap_comp]; congr 1
  fg := Homotopy.ofEq (by rw [FreeLine.eTo, FreeLine.eFrom, coneMap_comp]; congr 1)
  gf := LTheory.homotopyCongr (eHomotopy hq hc)
    (by rw [FreeLine.eTo, FreeLine.eFrom, coneMap_comp]; congr 1 <;> exact hq.symm) rfl

@[simp] lemma eTrick_f.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {K : ChainComplex.{_lu1, _lu0, 0} V ℤ} {a q : Quiver.Hom.{_lu1, max _lu0 _lu1} K K} (hq : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} q q) q) (hc : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} q a) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} a q)), Eq.{_lu1 + 1} (HSFormal.LTheory.KarHtpyEquiv.f.{_lu1, _lu0} (HSFormal.LTheory.FreeLine.eTrick.{_lu0, _lu1} hq hc)) (HSFormal.LTheory.FreeLine.eTo.{_lu0, _lu1} hq hc) := by intros; rfl
@[simp] lemma eTrick_fg.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {K : ChainComplex.{_lu1, _lu0, 0} V ℤ} {a q : Quiver.Hom.{_lu1, max _lu0 _lu1} K K} (hq : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} q q) q) (hc : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} q a) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} a q)), Eq.{_lu1 + 1} (HSFormal.LTheory.KarHtpyEquiv.fg.{_lu1, _lu0} (HSFormal.LTheory.FreeLine.eTrick.{_lu0, _lu1} hq hc)) (Homotopy.ofEq.{_lu1, _lu0, 0} (HSFormal.LTheory.FreeLine.eTrick._proof_5.{_lu1, _lu0} hq hc)) := by intros; rfl
@[simp] lemma eTrick_g.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {K : ChainComplex.{_lu1, _lu0, 0} V ℤ} {a q : Quiver.Hom.{_lu1, max _lu0 _lu1} K K} (hq : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} q q) q) (hc : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} q a) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} a q)), Eq.{_lu1 + 1} (HSFormal.LTheory.KarHtpyEquiv.g.{_lu1, _lu0} (HSFormal.LTheory.FreeLine.eTrick.{_lu0, _lu1} hq hc)) (HSFormal.LTheory.FreeLine.eFrom.{_lu0, _lu1} hq hc) := by intros; rfl
@[simp] lemma eTrick_gf.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasBinaryBiproducts.{_lu1, _lu0} V] {K : ChainComplex.{_lu1, _lu0, 0} V ℤ} {a q : Quiver.Hom.{_lu1, max _lu0 _lu1} K K} (hq : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} q q) q) (hc : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} q a) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} a q)), Eq.{_lu1 + 1} (HSFormal.LTheory.KarHtpyEquiv.gf.{_lu1, _lu0} (HSFormal.LTheory.FreeLine.eTrick.{_lu0, _lu1} hq hc)) (HSFormal.LTheory.homotopyCongr.{_lu1, _lu0, 0} (HSFormal.LTheory.FreeLine.eHomotopy.{_lu0, _lu1} hq hc) (HSFormal.LTheory.FreeLine.eTrick._proof_6.{_lu1, _lu0} hq hc) HSFormal.LTheory.FreeLine.eTrick._proof_7.{_lu1, _lu0}) := by intros; rfl
end ETrick

lemma isZero_cone_X [HasBinaryBiproducts V] {B D : ChainComplex V ℤ} (j : B ⟶ D) (i : ℤ)
    (hB : IsZero (B.X (i - 1))) (hD : IsZero (D.X i)) : IsZero ((LTheory.cone j).X i) := by
  rw [IsZero.iff_id_eq_zero, LTheory.cone.id_X j i (i - 1) (by simp),
    hB.eq_of_src (inlX j (i - 1) i _) 0, hD.eq_of_src (inrX j i) 0]
  simp

section Cut

open ZeroObject

variable [HasZeroObject V] (C : ChainComplex V ℤ) (lo hi : ℤ)

protected def cutX (r : ℤ) : V := if lo ≤ r ∧ r ≤ hi then C.X r else 0

variable {C lo hi}

lemma cutX_of_mem {r : ℤ} (h : lo ≤ r ∧ r ≤ hi) : FreeLine.cutX C lo hi r = C.X r := if_pos h

lemma isZero_cutX {r : ℤ} (h : ¬ (lo ≤ r ∧ r ≤ hi)) : IsZero (FreeLine.cutX C lo hi r) := by
  rw [FreeLine.cutX, if_neg h]; exact isZero_zero V

variable (C lo hi)

private def cutIn (r : ℤ) : C.X r ⟶ FreeLine.cutX C lo hi r :=
  if h : lo ≤ r ∧ r ≤ hi then eqToHom (cutX_of_mem h).symm else 0

private def cutOut (r : ℤ) : FreeLine.cutX C lo hi r ⟶ C.X r :=
  if h : lo ≤ r ∧ r ≤ hi then eqToHom (cutX_of_mem h) else 0

variable {C lo hi}

@[simp]
lemma cutOut_cutIn (r : ℤ) : cutOut C lo hi r ≫ cutIn C lo hi r = 𝟙 _ := by
  by_cases h : lo ≤ r ∧ r ≤ hi
  · simp [cutOut, cutIn, h]
  · exact (isZero_cutX h).eq_of_src _ _

lemma cutIn_cutOut_of_mem {r : ℤ} (h : lo ≤ r ∧ r ≤ hi) :
    cutIn C lo hi r ≫ cutOut C lo hi r = 𝟙 _ := by
  simp [cutOut, cutIn, h]

lemma cutIn_cutOut_of_mem_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasZeroObject.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} {lo hi r : ℤ}, LE.le.{0} lo r ∧ LE.le.{0} r hi → ∀ {Z : V} (h : Quiver.Hom.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} C r) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.LTheory.FreeLine.cutIn.{_lu0, _lu1} C lo hi r) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.LTheory.FreeLine.cutOut.{_lu0, _lu1} C lo hi r) h)) h := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.FreeLine.cutIn_cutOut_of_mem.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma cutIn_of_not_mem {r : ℤ} (h : ¬ (lo ≤ r ∧ r ≤ hi)) : cutIn C lo hi r = 0 := by
  simp [cutIn, h]

lemma cutOut_of_not_mem {r : ℤ} (h : ¬ (lo ≤ r ∧ r ≤ hi)) : cutOut C lo hi r = 0 := by
  simp [cutOut, h]

variable (C lo hi)

protected abbrev cutCx : ChainComplex V ℤ where
  X := FreeLine.cutX C lo hi
  d i j := cutOut C lo hi i ≫ C.d i j ≫ cutIn C lo hi j
  shape i j h := by rw [C.shape i j h, zero_comp, comp_zero]
  d_comp_d' i j k _ _ := by
    simp only [assoc]
    by_cases h : lo ≤ j ∧ j ≤ hi
    · rw [cutIn_cutOut_of_mem_assoc h, C.d_comp_d_assoc, zero_comp, comp_zero]
    · rw [cutIn_of_not_mem h, zero_comp, comp_zero, comp_zero]

@[simp] lemma cutCx_X.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasZeroObject.{_lu1, _lu0} V] (C : ChainComplex.{_lu1, _lu0, 0} V ℤ) (lo hi r : ℤ), Eq.{_lu0 + 1} (HomologicalComplex.X.{_lu1, _lu0, 0} (HSFormal.LTheory.FreeLine.cutCx.{_lu0, _lu1} C lo hi) r) (HSFormal.LTheory.FreeLine.cutX.{_lu0, _lu1} C lo hi r) := by intros; rfl
@[simp] lemma cutCx_d.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasZeroObject.{_lu1, _lu0} V] (C : ChainComplex.{_lu1, _lu0, 0} V ℤ) (lo hi i j : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.d.{_lu1, _lu0, 0} (HSFormal.LTheory.FreeLine.cutCx.{_lu0, _lu1} C lo hi) i j) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.LTheory.FreeLine.cutOut.{_lu0, _lu1} C lo hi i) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HomologicalComplex.d.{_lu1, _lu0, 0} C i j) (HSFormal.LTheory.FreeLine.cutIn.{_lu0, _lu1} C lo hi j))) := by intros; rfl
lemma isZero_cutCx_X {r : ℤ} (h : ¬ (lo ≤ r ∧ r ≤ hi)) : IsZero ((FreeLine.cutCx C lo hi).X r) :=
  isZero_cutX h

variable {C lo hi} {p : C ⟶ C} (hs : LTheory.SupportedIn p lo hi)
include hs

lemma p_cutIn_cutOut (r : ℤ) : p.f r ≫ cutIn C lo hi r ≫ cutOut C lo hi r = p.f r := by
  by_cases h : lo ≤ r ∧ r ≤ hi
  · rw [cutIn_cutOut_of_mem h, comp_id]
  · rw [hs r (by omega), zero_comp]

omit hs in
lemma p_cutIn_cutOut_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasZeroObject.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} {lo hi : ℤ} {p : Quiver.Hom.{_lu1, max _lu0 _lu1} C C}, HSFormal.LTheory.SupportedIn.{_lu1, _lu0} p lo hi → ∀ (r : ℤ) {Z : V} (h : Quiver.Hom.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} C r) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} p r) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.LTheory.FreeLine.cutIn.{_lu0, _lu1} C lo hi r) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.LTheory.FreeLine.cutOut.{_lu0, _lu1} C lo hi r) h))) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} p r) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.FreeLine.p_cutIn_cutOut.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma cutIn_cutOut_p (r : ℤ) : cutIn C lo hi r ≫ cutOut C lo hi r ≫ p.f r = p.f r := by
  by_cases h : lo ≤ r ∧ r ≤ hi
  · rw [cutIn_cutOut_of_mem_assoc h]
  · rw [hs r (by omega), comp_zero, comp_zero]

omit hs in
lemma cutIn_cutOut_p_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasZeroObject.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} {lo hi : ℤ} {p : Quiver.Hom.{_lu1, max _lu0 _lu1} C C}, HSFormal.LTheory.SupportedIn.{_lu1, _lu0} p lo hi → ∀ (r : ℤ) {Z : V} (h : Quiver.Hom.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} C r) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.LTheory.FreeLine.cutIn.{_lu0, _lu1} C lo hi r) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.LTheory.FreeLine.cutOut.{_lu0, _lu1} C lo hi r) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} p r) h))) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} p r) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.FreeLine.cutIn_cutOut_p.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
protected def cutTo : C ⟶ FreeLine.cutCx C lo hi where
  f r := p.f r ≫ cutIn C lo hi r
  comm' i j _ := by
    simp only [cutCx_d, assoc, p_cutIn_cutOut_assoc hs]
    rw [← p.comm_assoc]

omit hs in
@[simp] lemma cutTo_f.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasZeroObject.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} {lo hi : ℤ} {p : Quiver.Hom.{_lu1, max _lu0 _lu1} C C} (hs : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} p lo hi) (r : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} (HSFormal.LTheory.FreeLine.cutTo.{_lu0, _lu1} hs) r) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} p r) (HSFormal.LTheory.FreeLine.cutIn.{_lu0, _lu1} C lo hi r)) := by intros; rfl
protected def cutFrom : FreeLine.cutCx C lo hi ⟶ C where
  f r := cutOut C lo hi r ≫ p.f r
  comm' i j _ := by
    simp only [cutCx_d, assoc, cutIn_cutOut_p hs]
    rw [p.comm]

omit hs in
@[simp] lemma cutFrom_f.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasZeroObject.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} {lo hi : ℤ} {p : Quiver.Hom.{_lu1, max _lu0 _lu1} C C} (hs : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} p lo hi) (r : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} (HSFormal.LTheory.FreeLine.cutFrom.{_lu0, _lu1} hs) r) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.LTheory.FreeLine.cutOut.{_lu0, _lu1} C lo hi r) (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} p r)) := by intros; rfl
protected def cutP : FreeLine.cutCx C lo hi ⟶ FreeLine.cutCx C lo hi where
  f r := cutOut C lo hi r ≫ p.f r ≫ cutIn C lo hi r
  comm' i j _ := by
    simp only [cutCx_d, assoc, p_cutIn_cutOut_assoc hs, cutIn_cutOut_p_assoc hs]
    rw [p.comm_assoc]

omit hs in
@[simp] lemma cutP_f.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasZeroObject.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} {lo hi : ℤ} {p : Quiver.Hom.{_lu1, max _lu0 _lu1} C C} (hs : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} p lo hi) (r : ℤ), Eq.{_lu1 + 1} (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} (HSFormal.LTheory.FreeLine.cutP.{_lu0, _lu1} hs) r) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HSFormal.LTheory.FreeLine.cutOut.{_lu0, _lu1} C lo hi r) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} p r) (HSFormal.LTheory.FreeLine.cutIn.{_lu0, _lu1} C lo hi r))) := by intros; rfl
variable (hp : p ≫ p = p)
include hp

omit hs [HasZeroObject V] in
lemma p_f_idem (r : ℤ) : p.f r ≫ p.f r = p.f r := by rw [← comp_f, hp]

omit hs hp in
lemma p_f_idem_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} {p : Quiver.Hom.{_lu1, max _lu0 _lu1} C C}, Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p p) p → ∀ (r : ℤ) {Z : V} (h : Quiver.Hom.{_lu1, _lu0} (HomologicalComplex.X.{_lu1, _lu0, 0} C r) Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} p r) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} p r) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, _lu0} (HomologicalComplex.Hom.f.{_lu1, _lu0, 0} p r) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.FreeLine.p_f_idem.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma cutTo_cutFrom : FreeLine.cutTo hs ≫ FreeLine.cutFrom hs = p := by
  ext r; simp [p_cutIn_cutOut_assoc hs, p_f_idem hp]

omit hs hp in
@[simp] lemma cutTo_cutFrom_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasZeroObject.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} {lo hi : ℤ} {p : Quiver.Hom.{_lu1, max _lu0 _lu1} C C} (hs : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} p lo hi), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p p) p → ∀ {Z : ChainComplex.{_lu1, _lu0, 0} V ℤ} (h : Quiver.Hom.{_lu1, max _lu0 _lu1} C Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.FreeLine.cutTo.{_lu0, _lu1} hs) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.FreeLine.cutFrom.{_lu0, _lu1} hs) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.FreeLine.cutTo_cutFrom.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
@[simp]
lemma cutFrom_cutTo : FreeLine.cutFrom hs ≫ FreeLine.cutTo hs = FreeLine.cutP hs := by
  ext r; simp [p_f_idem_assoc hp]

lemma cutTo_cutP : FreeLine.cutTo hs ≫ FreeLine.cutP hs = FreeLine.cutTo hs := by
  ext r; simp [p_cutIn_cutOut_assoc hs, p_f_idem_assoc hp]

lemma cutP_cutFrom : FreeLine.cutP hs ≫ FreeLine.cutFrom hs = FreeLine.cutFrom hs := by
  ext r; simp [p_cutIn_cutOut_assoc hs, p_f_idem hp]

omit hs hp in
lemma cutP_cutFrom_assoc.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasZeroObject.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} {lo hi : ℤ} {p : Quiver.Hom.{_lu1, max _lu0 _lu1} C C} (hs : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} p lo hi), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p p) p → ∀ {Z : ChainComplex.{_lu1, _lu0, 0} V ℤ} (h : Quiver.Hom.{_lu1, max _lu0 _lu1} C Z), Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.FreeLine.cutP.{_lu0, _lu1} hs) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.FreeLine.cutFrom.{_lu0, _lu1} hs) h)) (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} (HSFormal.LTheory.FreeLine.cutFrom.{_lu0, _lu1} hs) h) := by
  intro _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9 _Z _h
  have _e := CategoryTheory.eq_whisker (@HSFormal.LTheory.FreeLine.cutP_cutFrom.{_lu0, _lu1} _p0 _p1 _p2 _p3 _p4 _p5 _p6 _p7 _p8 _p9) _h
  try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp] at _e ⊢
  exact _e
lemma p_cutTo : p ≫ FreeLine.cutTo hs = FreeLine.cutTo hs := by
  ext r; simp [p_f_idem_assoc hp]

lemma cutFrom_p : FreeLine.cutFrom hs ≫ p = FreeLine.cutFrom hs := by
  ext r; simp [p_f_idem hp]

lemma cutP_idem : FreeLine.cutP hs ≫ FreeLine.cutP hs = FreeLine.cutP hs := by
  ext r; simp [cutIn_cutOut_p_assoc hs, p_f_idem_assoc hp]

omit hp in
lemma supportedIn_cutP : LTheory.SupportedIn (FreeLine.cutP hs) lo hi := fun r hr ↦ by
  simp [hs r hr]

protected def cutEquiv : LTheory.KarHtpyEquiv p (FreeLine.cutP hs) where
  f := FreeLine.cutTo hs
  g := FreeLine.cutFrom hs
  pf := p_cutTo hs hp
  fp := cutTo_cutP hs hp
  pg := cutP_cutFrom hs hp
  gp := cutFrom_p hs hp
  fg := Homotopy.ofEq (cutTo_cutFrom hs hp)
  gf := Homotopy.ofEq (cutFrom_cutTo hs hp)

omit hs hp in
@[simp] lemma cutEquiv_f.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasZeroObject.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} {lo hi : ℤ} {p : Quiver.Hom.{_lu1, max _lu0 _lu1} C C} (hs : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} p lo hi) (hp : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p p) p), Eq.{_lu1 + 1} (HSFormal.LTheory.KarHtpyEquiv.f.{_lu1, _lu0} (HSFormal.LTheory.FreeLine.cutEquiv.{_lu0, _lu1} hs hp)) (HSFormal.LTheory.FreeLine.cutTo.{_lu0, _lu1} hs) := by intros; rfl
omit hs hp in
@[simp] lemma cutEquiv_fg.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasZeroObject.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} {lo hi : ℤ} {p : Quiver.Hom.{_lu1, max _lu0 _lu1} C C} (hs : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} p lo hi) (hp : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p p) p), Eq.{_lu1 + 1} (HSFormal.LTheory.KarHtpyEquiv.fg.{_lu1, _lu0} (HSFormal.LTheory.FreeLine.cutEquiv.{_lu0, _lu1} hs hp)) (Homotopy.ofEq.{_lu1, _lu0, 0} (HSFormal.LTheory.FreeLine.cutTo_cutFrom.{_lu0, _lu1} hs hp)) := by intros; rfl
omit hs hp in
@[simp] lemma cutEquiv_g.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasZeroObject.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} {lo hi : ℤ} {p : Quiver.Hom.{_lu1, max _lu0 _lu1} C C} (hs : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} p lo hi) (hp : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p p) p), Eq.{_lu1 + 1} (HSFormal.LTheory.KarHtpyEquiv.g.{_lu1, _lu0} (HSFormal.LTheory.FreeLine.cutEquiv.{_lu0, _lu1} hs hp)) (HSFormal.LTheory.FreeLine.cutFrom.{_lu0, _lu1} hs) := by intros; rfl
omit hs hp in
@[simp] lemma cutEquiv_gf.{_lu0, _lu1} : ∀ {V : Type _lu0} [CategoryTheory.Category.{_lu1, _lu0} V] [CategoryTheory.Preadditive.{_lu1, _lu0} V] [CategoryTheory.Limits.HasZeroObject.{_lu1, _lu0} V] {C : ChainComplex.{_lu1, _lu0, 0} V ℤ} {lo hi : ℤ} {p : Quiver.Hom.{_lu1, max _lu0 _lu1} C C} (hs : HSFormal.LTheory.SupportedIn.{_lu1, _lu0} p lo hi) (hp : Eq.{_lu1 + 1} (CategoryTheory.CategoryStruct.comp.{_lu1, max _lu0 _lu1} p p) p), Eq.{_lu1 + 1} (HSFormal.LTheory.KarHtpyEquiv.gf.{_lu1, _lu0} (HSFormal.LTheory.FreeLine.cutEquiv.{_lu0, _lu1} hs hp)) (Homotopy.ofEq.{_lu1, _lu0, 0} (HSFormal.LTheory.FreeLine.cutFrom_cutTo.{_lu0, _lu1} hs hp)) := by intros; rfl
end Cut

end FreeLine

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.NegK.KarSwindle
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive HSFormal.Compression

noncomputable section

universe v u v' u'

section General

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasBinaryBiproducts V]

lemma KarStablyFree.ofKarIso {M F F' : V} {e : M ⟶ M}
    (γ : Wall.KarIso (biprod.map e (𝟙 F)) (𝟙 F')) : LTheory.KarStablyFree e F F' :=
  ⟨γ.hom, γ.inv, γ.hom_inv, γ.inv_hom⟩

lemma KarStablyFree.karIso {M F F' : V} {e : M ⟶ M} (h : LTheory.KarStablyFree e F F') :
    Nonempty (Wall.KarIso (biprod.map e (𝟙 F)) (𝟙 F')) :=
  let ⟨_, _, huv, hvu⟩ := h
  ⟨Wall.KarIso.ofStablyFree huv hvu⟩

lemma KarStablyFree.of_karIso {M N F F' : V} {e : M ⟶ M} {e' : N ⟶ N} (α : Wall.KarIso e e')
    (h : LTheory.KarStablyFree e' F F') : LTheory.KarStablyFree e F F' := by
  obtain ⟨γ⟩ := h.karIso
  exact .ofKarIso <| ((Wall.KarIso.sum α (Wall.KarIso.refl (id_comp (𝟙 F)))
    (BinaryBiproduct.bicone M F) (BinaryBiproduct.bicone N F)).congr
      (by simp [biprod.map_eq]) (by simp [biprod.map_eq])).trans γ

lemma KarAbsorbs.of_karIso {M N F : V} {e : M ⟶ M} {e' : N ⟶ N} (α : Wall.KarIso e e')
    (h : LTheory.KarAbsorbs e' F) : LTheory.KarAbsorbs e F :=
  LTheory.KarStablyFree.of_karIso α h

lemma KarStablyFree.map {W : Type u'} [Category.{v'} W] [Preadditive W] [HasBinaryBiproducts W]
    (Φ : V ⥤ W) [Φ.Additive] {M F F' : V} {e : M ⟶ M} (h : LTheory.KarStablyFree e F F') :
    LTheory.KarStablyFree (Φ.map e) (Φ.obj F) (Φ.obj F') := by
  obtain ⟨u, v, huv, hvu⟩ := h
  refine ⟨biprod.desc (Φ.map biprod.inl) (Φ.map biprod.inr) ≫ Φ.map u,
    Φ.map v ≫ biprod.lift (Φ.map biprod.fst) (Φ.map biprod.snd), ?_, ?_⟩
  · have h' : Φ.map u ≫ Φ.map v = Φ.map (biprod.map e (𝟙 F)) := by rw [← Φ.map_comp, huv]
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp only [assoc, biprod.inl_desc_assoc, biprod.inr_desc_assoc, reassoc_of% h',
        biprod.lift_fst, biprod.lift_snd, ← Φ.map_comp] <;> simp
  · have h' : Φ.map biprod.fst ≫ Φ.map biprod.inl + Φ.map biprod.snd ≫ Φ.map biprod.inr =
        𝟙 (Φ.obj (M ⊞ F)) := by
      rw [← Φ.map_comp, ← Φ.map_comp, ← Φ.map_add, biprod.total, Φ.map_id]
    simp only [assoc, biprod.lift_desc_assoc, reassoc_of% h']
    rw [← Φ.map_comp, hvu, Φ.map_id]

lemma KarAbsorbs.map {W : Type u'} [Category.{v'} W] [Preadditive W] [HasBinaryBiproducts W]
    (Φ : V ⥤ W) [Φ.Additive] {M F : V} {e : M ⟶ M} (h : LTheory.KarAbsorbs e F) :
    LTheory.KarAbsorbs (Φ.map e) (Φ.obj F) :=
  LTheory.KarStablyFree.map Φ h

end General

section Swindle

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasBinaryBiproducts V]

theorem karAbsorbs_of_swindle {M N : V} {e : M ⟶ M} {E : N ⟶ N} (he : e ≫ e = e)
    (hE : E ≫ E = E) (i₀ : M ⟶ N) (p₀ : N ⟶ M) (i₁ p₁ : N ⟶ N) (h₀₀ : i₀ ≫ p₀ = 𝟙 M)
    (h₁₁ : i₁ ≫ p₁ = 𝟙 N) (h₀₁ : i₀ ≫ p₁ = 0) (h₁₀ : i₁ ≫ p₀ = 0)
    (htot : p₀ ≫ i₀ + p₁ ≫ i₁ = 𝟙 N) (hi₀ : i₀ ≫ E = e ≫ i₀) (hi₁ : i₁ ≫ E = E ≫ i₁) :
    LTheory.KarAbsorbs e N := by
  
  have hp₀ : p₀ ≫ e = E ≫ p₀ := by
    have : E ≫ p₀ = (p₀ ≫ i₀ + p₁ ≫ i₁) ≫ E ≫ p₀ := by rw [htot, id_comp]
    rw [this, add_comp, assoc, assoc, reassoc_of% hi₀, reassoc_of% hi₁, h₀₀, h₁₀, comp_id,
      comp_zero, comp_zero, add_zero]
  have hp₁ : p₁ ≫ E = E ≫ p₁ := by
    have : E ≫ p₁ = (p₀ ≫ i₀ + p₁ ≫ i₁) ≫ E ≫ p₁ := by rw [htot, id_comp]
    rw [this, add_comp, assoc, assoc, reassoc_of% hi₀, reassoc_of% hi₁, h₀₁, h₁₁, comp_id,
      comp_zero, comp_zero, zero_add]
  have he' {Z : V} (g : M ⟶ Z) : e ≫ e ≫ g = e ≫ g := by rw [← assoc, he]
  have hE' {Z : V} (g : N ⟶ Z) : E ≫ E ≫ g = E ≫ g := by rw [← assoc, hE]
  have hi₀' {Z : V} (g : N ⟶ Z) : i₀ ≫ E ≫ g = e ≫ i₀ ≫ g := by rw [← assoc, hi₀, assoc]
  have hi₁' {Z : V} (g : N ⟶ Z) : i₁ ≫ E ≫ g = E ≫ i₁ ≫ g := by rw [← assoc, hi₁, assoc]
  have hp₀' {Z : V} (g : M ⟶ Z) : p₀ ≫ e ≫ g = E ≫ p₀ ≫ g := by rw [← assoc, hp₀, assoc]
  have hp₁' {Z : V} (g : N ⟶ Z) : p₁ ≫ E ≫ g = E ≫ p₁ ≫ g := by rw [← assoc, hp₁, assoc]
  have htot' : E ≫ p₁ ≫ i₁ = E - E ≫ p₀ ≫ i₀ := by
    rw [eq_sub_iff_add_eq, ← comp_add, add_comm, htot, comp_id]
  refine ⟨biprod.desc (e ≫ i₀) (E ≫ i₁ + (𝟙 N - E)),
    biprod.lift (E ≫ p₀) (E ≫ p₁ + (𝟙 N - E)), ?_, ?_⟩
  · ext <;> simp [hi₀, hi₀', hi₁, hi₁', he, he', hE, hE', h₀₀, h₁₁, h₀₁, h₁₀, comp_sub, sub_comp]
  · simp only [biprod.lift_desc, add_comp, comp_add, sub_comp, comp_sub, assoc, id_comp,
      comp_id, hp₀', hE', hp₁, hp₁', hE, htot']
    abel

end Swindle

namespace InvCat.Swindle

variable {A : LTheory.InvCat}

theorem karAbsorbs (s : A.Swindle) {M : A} {e : M ⟶ M} (he : e ≫ e = e) :
    LTheory.KarAbsorbs e (s.sum.F.obj M) := by
  let φ₀ : LTheory.InvCat.UnitaryIso (s.summand false) (𝟙 A) := s.summandIsoId
  let φ₁ : LTheory.InvCat.UnitaryIso (s.summand true) s.sum := s.summandIsoShift.trans s.sumShiftIso
  let ι₀ := (s.isFinSum.inc false).app M
  let ι₁ := (s.isFinSum.inc true).app M
  let i₀ : M ⟶ s.sum.F.obj M := φ₀.iso.inv.app M ≫ ι₀
  let i₁ : s.sum.F.obj M ⟶ s.sum.F.obj M := φ₁.iso.inv.app M ≫ ι₁
  have hs₀ : A.inv.star i₀ = A.inv.star ι₀ ≫ φ₀.iso.hom.app M := by
    erw [A.inv.star_comp, φ₀.star_inv]
    rfl
  have hs₁ : A.inv.star i₁ = A.inv.star ι₁ ≫ φ₁.iso.hom.app M := by
    rw [A.inv.star_comp, φ₁.star_inv]
  refine karAbsorbs_of_swindle he (by rw [← s.sum.F.map_comp, he]) i₀ (A.inv.star i₀) i₁
    (A.inv.star i₁) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · erw [hs₀, assoc, ← assoc ι₀, s.isFinSum.inc_star_self false M, id_comp]
    exact φ₀.iso.inv_hom_id_app M
  · rw [hs₁, assoc, ← assoc ι₁, s.isFinSum.inc_star_self true M, id_comp]
    exact φ₁.iso.inv_hom_id_app M
  · erw [hs₁, assoc, ← assoc ι₀, s.isFinSum.inc_star_ne false true (by simp) M, zero_comp,
      comp_zero]
  · erw [hs₀, assoc, ← assoc ι₁, s.isFinSum.inc_star_ne true false (by simp) M, zero_comp,
      comp_zero]
  · erw [hs₀, hs₁, assoc, assoc, φ₀.iso.hom_inv_id_app_assoc, φ₁.iso.hom_inv_id_app_assoc,
      ← s.isFinSum.total M, Fintype.sum_bool, add_comm]
  · have h := φ₀.iso.inv.naturality_assoc e ι₀
    change (φ₀.iso.inv.app M ≫ ι₀) ≫ s.sum.F.map e = e ≫ φ₀.iso.inv.app M ≫ ι₀
    rw [assoc, ← (s.isFinSum.inc false).naturality]
    exact h.symm
  · change (φ₁.iso.inv.app M ≫ ι₁) ≫ s.sum.F.map e = s.sum.F.map e ≫ φ₁.iso.inv.app M ≫ ι₁
    rw [assoc, ← (s.isFinSum.inc true).naturality, φ₁.iso.inv.naturality_assoc]

end InvCat.Swindle

section Splitting

variable {V : Type u} [Category.{v} V] [Preadditive V]

lemma SplitKar.idem_idem {Q : V} (σ : HSFormal.Splitting Q) : σ.idem ≫ σ.idem = σ.idem := by
  rw [HSFormal.Splitting.idem, assoc, ← assoc σ.ιE, σ.ιE_πE, id_comp]

lemma SplitKar.πU_ιU {Q : V} (σ : HSFormal.Splitting Q) : σ.πU ≫ σ.ιU = 𝟙 Q - σ.idem := by
  rw [← σ.total, HSFormal.Splitting.idem, add_sub_cancel_left]

lemma SplitKar.idem_E {Q : V} (σ : HSFormal.Splitting Q) {q : Q ⟶ Q} (hq : q ≫ q = q)
    (hc : q ≫ σ.idem = σ.idem ≫ q) : (σ.ιE ≫ q ≫ σ.πE) ≫ σ.ιE ≫ q ≫ σ.πE = σ.ιE ≫ q ≫ σ.πE := by
  have : q ≫ σ.πE ≫ σ.ιE ≫ q = σ.πE ≫ σ.ιE ≫ q := by
    rw [← assoc σ.πE, ← HSFormal.Splitting.idem, ← assoc, hc, assoc, hq]
  rw [assoc, assoc, reassoc_of% this, ← assoc σ.ιE, σ.ιE_πE, id_comp]

lemma SplitKar.idem_U {Q : V} (σ : HSFormal.Splitting Q) {q : Q ⟶ Q} (hq : q ≫ q = q)
    (hc : q ≫ σ.idem = σ.idem ≫ q) : (σ.ιU ≫ q ≫ σ.πU) ≫ σ.ιU ≫ q ≫ σ.πU = σ.ιU ≫ q ≫ σ.πU := by
  have : q ≫ σ.πU ≫ σ.ιU ≫ q = σ.πU ≫ σ.ιU ≫ q := by
    have h : q ≫ σ.idem ≫ q = σ.idem ≫ q := by rw [← assoc, hc, assoc, hq]
    rw [← assoc σ.πU, SplitKar.πU_ιU σ, sub_comp, id_comp, comp_sub, hq, h]
  rw [assoc, assoc, reassoc_of% this, ← assoc σ.ιU, σ.ιU_πU, id_comp]

lemma SplitKar.eq_add_of_comm {Q : V} (σ : HSFormal.Splitting Q) {q : Q ⟶ Q}
    (hc : q ≫ σ.idem = σ.idem ≫ q) :
    q = σ.πE ≫ σ.ιE ≫ q ≫ σ.πE ≫ σ.ιE + σ.πU ≫ σ.ιU ≫ q ≫ σ.πU ≫ σ.ιU := by
  have h₁ : σ.πE ≫ σ.ιE ≫ q ≫ σ.πE ≫ σ.ιE = σ.idem ≫ q ≫ σ.idem := by
    simp only [HSFormal.Splitting.idem, assoc]
  have h₂ : σ.πU ≫ σ.ιU ≫ q ≫ σ.πU ≫ σ.ιU = (𝟙 Q - σ.idem) ≫ q ≫ (𝟙 Q - σ.idem) := by
    rw [← SplitKar.πU_ιU σ]; simp only [assoc]
  have hI' {Z : V} (g : Q ⟶ Z) : σ.idem ≫ σ.idem ≫ g = σ.idem ≫ g := by
    rw [← assoc, SplitKar.idem_idem σ]
  rw [h₁, h₂]
  simp only [comp_sub, sub_comp, comp_id, id_comp, hc, hI']
  abel

variable [HasBinaryBiproducts V]

theorem karAbsorbs_of_splitting {Q : V} (σ : HSFormal.Splitting Q) {q : Q ⟶ Q}
    (hc : q ≫ σ.idem = σ.idem ≫ q) {F₁ F₂ : V} (h₁ : LTheory.KarAbsorbs (σ.ιE ≫ q ≫ σ.πE) F₁)
    (h₂ : LTheory.KarAbsorbs (σ.ιU ≫ q ≫ σ.πU) F₂) : LTheory.KarAbsorbs q (F₁ ⊞ F₂) := by
  obtain ⟨α⟩ := LTheory.KarStablyFree.karIso h₁
  obtain ⟨β⟩ := LTheory.KarStablyFree.karIso h₂
  let b : BinaryBicone (σ.E ⊞ F₁) (σ.U ⊞ F₂) :=
    { pt := Q ⊞ (F₁ ⊞ F₂)
      fst := biprod.map σ.πE biprod.fst
      snd := biprod.map σ.πU biprod.snd
      inl := biprod.map σ.ιE biprod.inl
      inr := biprod.map σ.ιU biprod.inr
      inl_fst := by ext <;> simp [σ.ιE_πE]
      inl_snd := by ext <;> simp [σ.ιE_πU]
      inr_fst := by ext <;> simp [σ.ιU_πE]
      inr_snd := by ext <;> simp [σ.ιU_πU] }
  refine .ofKarIso <| (Wall.KarIso.sum α β b (BinaryBiproduct.bicone F₁ F₂)).congr ?_ ?_
  · have hq' := SplitKar.eq_add_of_comm σ hc
    ext <;> first | (simp [b]; done) | simpa [b] using hq'.symm
  · simp

end Splitting

section StablyFree

open Idempotents

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasBinaryBiproducts V]
  [HasFiniteBiproducts V]

theorem karAbsorbs_of_karStablyFree {M F F' G G' : V} {e : M ⟶ M} (he : e ≫ e = e)
    (h : LTheory.KarStablyFree e F F') (hG : LTheory.KarAbsorbs (𝟙 F) G) (hG' : LTheory.KarAbsorbs (𝟙 F') G') :
    LTheory.KarAbsorbs e (G ⊞ G') := by
  letI : HasBinaryBiproducts (Karoubi V) := hasBinaryBiproducts_of_finite_biproducts _
  haveI := preservesBinaryBiproducts_of_preservesBiproducts (toKaroubi V)
  let P : Karoubi V := ⟨M, e, he⟩
  let t := toKaroubi V
  obtain ⟨i₁⟩ := (karStablyFree_iff P F F').mp h
  obtain ⟨i₂⟩ := (karStablyFree_iff (t.obj F) G G).mp hG
  obtain ⟨i₃⟩ := (karStablyFree_iff (t.obj F') G' G').mp hG'
  let j := t.mapBiprod G G'
  refine (karStablyFree_iff P _ _).mpr ⟨?_⟩
  exact biprod.mapIso (Iso.refl P) j ≪≫
    biprod.mapIso (Iso.refl P) (biprod.mapIso i₂.symm (Iso.refl _)) ≪≫
    biprod.mapIso (Iso.refl P) (biprod.associator _ _ _) ≪≫ (biprod.associator _ _ _).symm ≪≫
    biprod.mapIso i₁ (Iso.refl _) ≪≫ (biprod.associator _ _ _).symm ≪≫
    biprod.mapIso (biprod.braiding _ _) (Iso.refl _) ≪≫ biprod.associator _ _ _ ≪≫
    biprod.mapIso (Iso.refl _) i₃ ≪≫ j.symm

end StablyFree

namespace CZ

variable {B : LTheory.InvCat}

lemma isZero_cut_U (X : B.cz) (p : ℤ → Prop) [DecidablePred p] {v : ℤ} (h : p v) :
    IsZero ((CZ.cut X p).U.obj v) := by
  change IsZero (if p v then CZ.splitE (X.obj v) else CZ.splitU (X.obj v)).U
  rw [if_pos h]
  exact isZero_zero B

lemma diag_comm_cut_idem {Q : B.cz} (d : ∀ v, Q.obj v ⟶ Q.obj v) (p : ℤ → Prop)
    [DecidablePred p] : CZ.diag d ≫ (CZ.cut Q p).idem = (CZ.cut Q p).idem ≫ CZ.diag d := by
  rw [cut_idem, diag_comp_diag, diag_comp_diag]
  exact diag_ext fun v ↦ by split_ifs <;> simp

theorem karAbsorbs_diag {Q : B.cz} (d : ∀ v, Q.obj v ⟶ Q.obj v) (hd : ∀ v, d v ≫ d v = d v) :
    ∃ F : B.cz, LTheory.KarAbsorbs (CZ.diag d) F := by
  let σ := CZ.cut Q (fun v ↦ 0 ≤ v)
  have hq : CZ.diag d ≫ CZ.diag d = CZ.diag d := by rw [diag_comp_diag]; exact diag_ext hd
  have hc := diag_comm_cut_idem d (fun v ↦ 0 ≤ v)
  let Qp : B.czPos := ⟨σ.E, 0, fun v hv ↦ isZero_cut_E Q _ (by omega)⟩
  let Qn : B.czNeg := ⟨σ.U, -1, fun v hv ↦ isZero_cut_U Q _ (by omega)⟩
  let qp : Qp ⟶ Qp := ObjectProperty.homMk (σ.ιE ≫ CZ.diag d ≫ σ.πE)
  let qn : Qn ⟶ Qn := ObjectProperty.homMk (σ.ιU ≫ CZ.diag d ≫ σ.πU)
  have hqp : qp ≫ qp = qp := ObjectProperty.hom_ext _ (SplitKar.idem_E σ hq hc)
  have hqn : qn ≫ qn = qn := ObjectProperty.hom_ext _ (SplitKar.idem_U σ hq hc)
  have hpos := ((CZ.posSwindle B).karAbsorbs hqp).map (B.cz.subIncl (CZ.posHalf B)).F
  have hneg := ((CZ.negSwindle B).karAbsorbs hqn).map (B.cz.subIncl (CZ.negHalf B)).F
  exact ⟨_, karAbsorbs_of_splitting σ hc hpos hneg⟩

theorem karAbsorbs_id (X : B.cz) : ∃ G : B.cz, LTheory.KarAbsorbs (𝟙 X) G :=
  karAbsorbs_diag (fun v ↦ 𝟙 (X.obj v)) fun _ ↦ id_comp _

theorem exists_karAbsorbs_of_karStablyFree {M F F' : B.cz} {e : M ⟶ M} (he : e ≫ e = e)
    (h : LTheory.KarStablyFree e F F') : ∃ H : B.cz, LTheory.KarAbsorbs e H :=
  let ⟨_, hG⟩ := karAbsorbs_id F
  let ⟨_, hG'⟩ := karAbsorbs_id F'
  ⟨_, karAbsorbs_of_karStablyFree he h hG hG'⟩

theorem karAbsorbs_of_karIso_diag {X Q : B.cz} {p : X ⟶ X} {d : ∀ v, Q.obj v ⟶ Q.obj v}
    (hd : ∀ v, d v ≫ d v = d v) (α : Wall.KarIso p (CZ.diag d)) : ∃ F : B.cz, LTheory.KarAbsorbs p F :=
  let ⟨F, hF⟩ := karAbsorbs_diag d hd
  ⟨F, hF.of_karIso α⟩

protected def karIsoOfFactor {V : Type u} [Category.{v} V] {X Q : V} {p : X ⟶ X} {q : Q ⟶ Q}
    (hp : p ≫ p = p) (hq : q ≫ q = q) (α : X ⟶ Q) (β : Q ⟶ X) (hαβ : α ≫ β = p)
    (hβα : β ≫ α = q) : Wall.KarIso p q where
  hom := α ≫ q
  inv := q ≫ β
  e_hom := by rw [← hαβ]; simp only [assoc]; rw [reassoc_of% hβα, hq]
  hom_e := by rw [assoc, hq]
  e_inv := by rw [← assoc, hq]
  inv_e := by rw [assoc, ← hαβ, reassoc_of% hβα, reassoc_of% hq]
  hom_inv := by
    simp only [assoc]
    rw [reassoc_of% hq, ← hβα]
    simp only [assoc]
    rw [reassoc_of% hαβ, hαβ, hp]
  inv_hom := by
    simp only [assoc]
    rw [reassoc_of% hβα, reassoc_of% hq, hq]

private def KarDiagonalizable (B : LTheory.InvCat) : Prop :=
  ∀ (X : B.cz) (p : X ⟶ X), p ≫ p = p → ∃ (Q : B.cz) (d : ∀ v, Q.obj v ⟶ Q.obj v),
    (∀ v, d v ≫ d v = d v) ∧ Nonempty (Wall.KarIso p (CZ.diag d))

theorem karAbsorbs_of_karDiagonalizable (hB : KarDiagonalizable B) (X : B.cz) (p : X ⟶ X)
    (hp : p ≫ p = p) : ∃ F : B.cz, LTheory.KarAbsorbs p F :=
  let ⟨_, _, hd, ⟨α⟩⟩ := hB X p hp
  karAbsorbs_of_karIso_diag hd α

end CZ

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.LTheory.Model.NegK.LevelOne
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

namespace HSFormal.LTheory

open CategoryTheory Category Limits Preadditive

noncomputable section

protected def NegKOne (B : LTheory.InvCat) : Prop :=
  ∀ (M : B.czIter 1) (e : M ⟶ M), e ≫ e = e → ∃ F : B.czIter 1, LTheory.KarAbsorbs e F

private def NegKHigh (B : LTheory.InvCat) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ (M : B.czIter k) (e : M ⟶ M), e ≫ e = e →
    ∃ F : B.czIter k, LTheory.KarAbsorbs e F

protected def NegKHighStablyFree (B : LTheory.InvCat) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ (M : B.czIter k) (e : M ⟶ M), e ≫ e = e →
    ∃ F F' : B.czIter k, LTheory.KarStablyFree e F F'

theorem NegK.of_high {B : LTheory.InvCat} (hH : NegKHigh B) (h₁ : LTheory.NegKOne B) : LTheory.NegK B := fun k hk ↦ by
  rcases Nat.lt_or_ge k 2 with h | h
  · obtain rfl : k = 1 := by omega
    exact h₁
  · exact hH k h

theorem NegK.iff_high {B : LTheory.InvCat} : LTheory.NegK B ↔ NegKHigh B ∧ LTheory.NegKOne B :=
  ⟨fun h ↦ ⟨fun k hk ↦ h k (by omega), h 1 le_rfl⟩, fun h ↦ LTheory.NegK.of_high h.1 h.2⟩

theorem NegKStablyFree.of_high {B : LTheory.InvCat} (hH : NegKHigh B) (h₁ : LTheory.NegKOne B) :
    LTheory.NegKStablyFree B :=
  (LTheory.NegK.of_high hH h₁).stablyFree

theorem exists_karAbsorbs_of_karStablyFree_czIter {B : LTheory.InvCat} {k : ℕ} (hk : 1 ≤ k)
    {M F F' : B.czIter k} {e : M ⟶ M} (he : e ≫ e = e) (h : LTheory.KarStablyFree e F F') :
    ∃ H : B.czIter k, LTheory.KarAbsorbs e H := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact CZ.exists_karAbsorbs_of_karStablyFree (B := B.czIter k) he h

theorem NegK.iff_stablyFree {B : LTheory.InvCat} : LTheory.NegK B ↔ LTheory.NegKStablyFree B :=
  ⟨LTheory.NegK.stablyFree, fun h k hk M e he ↦
    let ⟨_, _, hF⟩ := h k hk M e he
    exists_karAbsorbs_of_karStablyFree_czIter hk he hF⟩

theorem negKHigh_iff_stablyFree {B : LTheory.InvCat} : NegKHigh B ↔ LTheory.NegKHighStablyFree B :=
  ⟨fun h k hk M e he ↦ let ⟨F, hF⟩ := h k hk M e he; ⟨F, F, hF⟩, fun h k hk M e he ↦
    let ⟨_, _, hF⟩ := h k hk M e he
    exists_karAbsorbs_of_karStablyFree_czIter (by omega) he hF⟩

theorem negKOne_of_karDiagonalizable {B : LTheory.InvCat} (hB : CZ.KarDiagonalizable B) : LTheory.NegKOne B :=
  fun M e he ↦ CZ.karAbsorbs_of_karDiagonalizable hB M e he

variable {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]

theorem CZ.karDiagonalizable_of_karDiagStatement (hA : LTheory.KarDiagStatement) (T : Set ℕ) :
    CZ.KarDiagonalizable (LTheory.finSuppFreeQG G T) := fun X p hp ↦ by
  obtain ⟨b, hb⟩ := CZ.exists_propLE p
  obtain ⟨Q, d, α, β, hd, hαβ, hβα, hpα, hαd, hdβ, hβp, -, -⟩ := hA G T X p hp b hb
  exact ⟨Q, d, hd, ⟨⟨α, β, hpα, hαd, hdβ, hβp, hαβ, hβα⟩⟩⟩

theorem negK_levelOne (hA : LTheory.KarDiagStatement) (T : Set ℕ) : LTheory.NegKOne (LTheory.finSuppFreeQG G T) :=
  negKOne_of_karDiagonalizable (CZ.karDiagonalizable_of_karDiagStatement hA T)

theorem negK_of_high (hA : LTheory.KarDiagStatement) {T : Set ℕ} (hH : NegKHigh (LTheory.finSuppFreeQG G T)) :
    LTheory.NegK (LTheory.finSuppFreeQG G T) :=
  LTheory.NegK.of_high hH (negK_levelOne hA T)

protected def NegKAll : Prop :=
  ∀ (G : ℕ → Type) [∀ i, Group (G i)] [∀ i, Fintype (G i)] (T : Set ℕ),
    LTheory.NegK (LTheory.finSuppFreeQG G T)

protected def NegKHighAll : Prop :=
  ∀ (G : ℕ → Type) [∀ i, Group (G i)] [∀ i, Fintype (G i)] (T : Set ℕ),
    NegKHigh (LTheory.finSuppFreeQG G T)

theorem negKAll_of_high (hA : LTheory.KarDiagStatement) (hH : LTheory.NegKHighAll) : LTheory.NegKAll :=
  fun G _ _ T ↦ negK_of_high hA (hH G T)

private def NegKHighStablyFreeAll : Prop :=
  ∀ (G : ℕ → Type) [∀ i, Group (G i)] [∀ i, Fintype (G i)] (T : Set ℕ),
    LTheory.NegKHighStablyFree (LTheory.finSuppFreeQG G T)

lemma negKHighAll_iff_stablyFree : LTheory.NegKHighAll ↔ NegKHighStablyFreeAll :=
  ⟨fun h G _ _ T ↦ negKHigh_iff_stablyFree.mp (h G T),
    fun h G _ _ T ↦ negKHigh_iff_stablyFree.mpr (h G T)⟩

theorem negKAll_of_highStablyFree (hA : LTheory.KarDiagStatement) (hH : NegKHighStablyFreeAll) :
    LTheory.NegKAll :=
  negKAll_of_high hA (negKHighAll_iff_stablyFree.mpr hH)

theorem negKStablyFreeAll_of_high (hA : LTheory.KarDiagStatement) (hH : LTheory.NegKHighAll)
    (G : ℕ → Type) [∀ i, Group (G i)] [∀ i, Fintype (G i)] (T : Set ℕ) :
    LTheory.NegKStablyFree (LTheory.finSuppFreeQG G T) :=
  (negKAll_of_high hA hH G T).stablyFree

end

end HSFormal.LTheory

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H1_R1_H2_R1

def H1 : Prop := OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.NegKAll

def H2 : Prop := OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.NegKAll → (∀ (A : OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.InvCat) (N : ℤ), OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.UnionRel A N) → Nonempty OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.LTheory.LowerLTheory

theorem main : H1 → H2 → OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H1_R1.H2 := fun h1 h2 hU ↦ h2 h1 hU

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H1_R1_H2_R1
