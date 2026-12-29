import OMAReductions.R_RiemannZetaValues_transcendental_three_R2_H1_R1
section
namespace OAI
public abbrev c {C : Type*} [CategoryTheory.Category C] {X Y Z : C} (f : Quiver.Hom X Y) (g : Quiver.Hom Y Z) : Quiver.Hom X Z := CategoryTheory.CategoryStruct.comp f g
end OAI
end

/-!
-- Source: https://github.com/openai/math/tree/0a7d702/lean/OAI/NumberTheory/Transcendence
-- Credit: OpenAI (openai/math, commit 0a7d702, Apache License 2.0)
Adapted under Apache License 2.0 into a shallow 4-ary reduction tree (<= 4 levels below H1).
-/

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Point.Basic ===
section
section
noncomputable section
open CategoryTheory
namespace AlgebraicGeometry
universe u
variable {X Y Z : Scheme.{u}}
variable {R S A B C : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing C]
public abbrev Sp (R : Type u) [CommRing R] : Scheme.{u} := Spec (.of R)
public def Sp.map (f : A →+* B) : Sp B ⟶ Sp A :=
  Spec.map (CommRingCat.ofHom f)
public structure Scheme.pt (X : Scheme.{u}) (A : Type u) [CommRing A] where
  hom : Sp A ⟶ X
theorem _root_.AlgebraicGeometry.Scheme.pt.ext.{_w0} : ∀ {X : AlgebraicGeometry.Scheme.{_w0}} {A : Type _w0} {inst : CommRing.{_w0} A} {x y : AlgebraicGeometry.Scheme.pt.{_w0} X A}, Eq.{_w0 + 1} (AlgebraicGeometry.Scheme.pt.hom.{_w0} x) (AlgebraicGeometry.Scheme.pt.hom.{_w0} y) → Eq.{_w0 + 1} x y := by intros; rename_i _x _y _h1; cases _x; cases _y; simp_all
theorem _root_.AlgebraicGeometry.Scheme.pt.ext_iff.{_w0} : ∀ {X : AlgebraicGeometry.Scheme.{_w0}} {A : Type _w0} {inst : CommRing.{_w0} A} {x y : AlgebraicGeometry.Scheme.pt.{_w0} X A}, Eq.{_w0 + 1} x y ↔ Eq.{_w0 + 1} (AlgebraicGeometry.Scheme.pt.hom.{_w0} x) (AlgebraicGeometry.Scheme.pt.hom.{_w0} y) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.AlgebraicGeometry.Scheme.pt.ext; exact _h⟩
public def Scheme.Hom.pt (f : X ⟶ Y) (x : X.pt A) : Y.pt A :=
  ⟨OAI.c x.hom f⟩
public def Scheme.pt.map (x : X.pt A) (f : A →+* B) : X.pt B :=
  ⟨OAI.c (Sp.map f) x.hom⟩
namespace Sp
@[simp] theorem map_id : map (RingHom.id A) = 𝟙 (Sp A) :=
  Spec.map_id _
theorem map_comp (g : B →+* C) (f : A →+* B) :
    map (g.comp f) = OAI.c (map g) (map f) :=
  Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)
theorem _root_.AlgebraicGeometry.Sp.map_comp_assoc.{_w0} : ∀ {A B C : Type _w0} [inst : CommRing.{_w0} A] [inst_1 : CommRing.{_w0} B] [inst_2 : CommRing.{_w0} C] (g : RingHom.{_w0, _w0} B C) (f : RingHom.{_w0, _w0} A B) {Z : AlgebraicGeometry.Scheme.{_w0}} (h : Quiver.Hom.{_w0, _w0 + 1} (AlgebraicGeometry.Sp.{_w0} A) Z), Eq.{_w0 + 1} (CategoryTheory.CategoryStruct.comp.{_w0, _w0 + 1} (AlgebraicGeometry.Sp.map.{_w0} (RingHom.comp.{_w0, _w0, _w0} g f)) h) (CategoryTheory.CategoryStruct.comp.{_w0, _w0 + 1} (AlgebraicGeometry.Sp.map.{_w0} g) (CategoryTheory.CategoryStruct.comp.{_w0, _w0 + 1} (AlgebraicGeometry.Sp.map.{_w0} f) h)) := by intros; simp only [← CategoryTheory.Category.assoc, _root_.AlgebraicGeometry.Sp.map_comp, CategoryTheory.Category.id_comp]
public def pre (f : Sp B ⟶ Sp A) : A →+* B :=
  (Spec.preimage f).hom
@[simp] theorem pre_map (f : A →+* B) : pre (map f) = f :=
  congrArg CommRingCat.Hom.hom (Spec.preimage_map (CommRingCat.ofHom f))
@[simp] theorem map_pre (f : Sp B ⟶ Sp A) : map (pre f) = f :=
  Spec.map_preimage f
end Sp
namespace Scheme.pt
lemma hom_pt (f : X ⟶ Y) (x : X.pt A) :
    (f.pt x).hom = OAI.c x.hom f := rfl
lemma hom_map (x : X.pt A) (g : A →+* B) :
    (x.map g).hom = OAI.c (Sp.map g) x.hom := rfl
@[simp] lemma pt_id (x : X.pt A) : Scheme.Hom.pt (𝟙 X) x = x := by
  apply Scheme.pt.ext
  rw [OAI.c, hom_pt, Category.comp_id]
@[simp] lemma pt_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.pt A) :
    (OAI.c f g).pt x = g.pt (f.pt x) :=
  Scheme.pt.ext (Category.assoc x.hom f g).symm
@[simp] lemma pt_map (f : X ⟶ Y) (x : X.pt A) (g : A →+* B) :
    f.pt (x.map g) = (f.pt x).map g :=
  Scheme.pt.ext (Category.assoc _ _ _)
@[simp] lemma map_id (x : X.pt A) : x.map (RingHom.id A) = x := by
  apply Scheme.pt.ext
  rw [OAI.c, hom_map, Sp.map_id, Category.id_comp]
@[simp] lemma map_map (x : X.pt A) (f : A →+* B) (g : B →+* C) :
    (x.map f).map g = x.map (g.comp f) := by
  apply Scheme.pt.ext
  rw [hom_map, hom_map, hom_map, Sp.map_comp]; simp only [OAI.c, Category.assoc]
end Scheme.pt
public def Sp.pt (f : R →+* A) : (Sp R).pt A :=
  ⟨Sp.map f⟩
public def Scheme.pt.toRingHom (x : (Sp R).pt A) : R →+* A :=
  Sp.pre x.hom
namespace Sp
lemma hom_pt (f : R →+* A) : (pt f).hom = map f := rfl
@[simp] lemma pt_toRingHom (x : (Sp R).pt A) : pt x.toRingHom = x :=
  Scheme.pt.ext (map_pre _)
@[simp] lemma toRingHom_pt (f : R →+* A) : (pt f).toRingHom = f :=
  pre_map _
@[simp] lemma pt_map (f : R →+* A) (g : A →+* B) :
    (pt f).map g = pt (g.comp f) :=
  Scheme.pt.ext (map_comp g f).symm
@[simp] lemma map_pt (g : R →+* S) (x : (Sp S).pt A) :
    (map g).pt x = pt (x.toRingHom.comp g) := by
  apply Scheme.pt.ext
  rw [Scheme.pt.hom_pt, hom_pt, map_comp]
  unfold Scheme.pt.toRingHom
  rw [map_pre]
@[simp] lemma toRingHom_map (x : (Sp R).pt A) (g : A →+* B) :
    (x.map g).toRingHom = g.comp x.toRingHom := by
  rw [← pt_toRingHom x, pt_map, toRingHom_pt, toRingHom_pt]
public def ptEquiv : (Sp R).pt A ≃ (R →+* A) where
  toFun := Scheme.pt.toRingHom
  invFun := pt
  left_inv := pt_toRingHom
  right_inv := toRingHom_pt
end Sp
end AlgebraicGeometry
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.AffineSol ===
section
section
namespace OAI.NumberTheory.Transcendence
variable {R S L M : Type*}
variable [CommRing R] [CommRing S] [CommRing L] [CommRing M]
public structure Sol (ι : R →+* L) (A : Type*) [CommRing A] [Algebra R A] extends A →+* L where
  commutes' (r : R) : toRingHom (algebraMap R A r) = ι r
namespace Sol
variable {ι : R →+* L} {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
public instance : FunLike (Sol ι A) A L where
  coe x := x.toRingHom
  coe_injective := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    have : x = y := DFunLike.coe_injective h
    cases this
    rfl
public instance : RingHomClass (Sol ι A) A L where
  map_zero x := map_zero x.toRingHom
  map_one x := map_one x.toRingHom
  map_add x := map_add x.toRingHom
  map_mul x := map_mul x.toRingHom
@[simp] theorem commutes (x : Sol ι A) (r : R) : x (algebraMap R A r) = ι r := x.commutes' r
theorem map_smul (x : Sol ι A) (r : R) (a : A) : x (r • a) = ι r * x a := by
  rw [Algebra.smul_def, map_mul, commutes]
theorem ext {x y : Sol ι A} (h : ∀ a, x a = y a) : x = y := DFunLike.ext _ _ h
@[simp] theorem coe_toRingHom (x : Sol ι A) : ⇑x.toRingHom = x := rfl
@[simp] theorem coe_mk (x : A →+* L) (hx) : ⇑(mk (ι := ι) x hx) = x := rfl
public def ofEq (x : Sol ι A) {ι' : R →+* L} (e : ι = ι') : Sol ι' A :=
  ⟨x.toRingHom, e ▸ x.commutes⟩
@[simp] theorem ofEq_apply (x : Sol ι A) {ι' : R →+* L} (e : ι = ι') (a : A) :
    x.ofEq e a = x a := rfl
public def equivAlgHom [Algebra R L] :
    Sol (algebraMap R L) A ≃ (A →ₐ[R] L) where
  toFun x := { x.toRingHom with commutes' := x.commutes }
  invFun f := ⟨f.toRingHom, f.commutes⟩
  left_inv _ := rfl
  right_inv _ := rfl
@[simp] theorem equivAlgHom_apply [Algebra R L] (x : Sol (algebraMap R L) A) (a : A) :
    equivAlgHom x a = x a := rfl
@[simp] theorem equivAlgHom_symm_apply [Algebra R L] (x : A →ₐ[R] L) (a : A) :
    equivAlgHom.symm x a = x a := rfl
public def map (x : Sol ι A) (σ : L →+* M) : Sol (σ.comp ι) A :=
  ⟨σ.comp x.toRingHom, fun r => congrArg σ (x.commutes r)⟩
@[simp] theorem map_apply (x : Sol ι A) (σ : L →+* M) (a : A) :
    x.map σ a = σ (x a) := rfl
public def comp (x : Sol ι B) (f : A →ₐ[R] B) : Sol ι A :=
  ⟨x.toRingHom.comp f.toRingHom, fun r => by simp⟩
@[simp] theorem comp_apply (x : Sol ι B) (f : A →ₐ[R] B) (a : A) :
    x.comp f a = x (f a) := rfl
public def restrictScalars (S : Type*) [CommRing S] [Algebra S R] [Algebra S A]
    [IsScalarTower S R A] (x : Sol ι A) : Sol (ι.comp (algebraMap S R)) A :=
  ⟨x.toRingHom, fun s => by rw [IsScalarTower.algebraMap_apply S R A, x.commutes']; rfl⟩
@[simp] theorem restrictScalars_apply (S : Type*) [CommRing S] [Algebra S R] [Algebra S A]
    [IsScalarTower S R A] (x : Sol ι A) (a : A) :
    x.restrictScalars S a = x a := rfl
section Topology
open Topology
variable [TopologicalSpace L]
public instance : TopologicalSpace (Sol ι A) := .induced (fun x => (x : A → L)) inferInstance
theorem isEmbedding : IsEmbedding fun x : Sol ι A => (x : A → L) :=
  ⟨⟨rfl⟩, DFunLike.coe_injective⟩
public instance [T2Space L] : T2Space (Sol ι A) := isEmbedding.t2Space
theorem continuous_apply (a : A) : Continuous fun x : Sol ι A => x a :=
  (_root_.continuous_apply _).comp isEmbedding.continuous
theorem continuous_iff {X : Type*} [TopologicalSpace X] (f : X → Sol ι A) :
    Continuous f ↔ ∀ a, Continuous fun x => f x a :=
  isEmbedding.continuous_iff.trans continuous_pi_iff
theorem continuous_comp (f : A →ₐ[R] B) :
    Continuous fun x : Sol ι B => x.comp f :=
  (continuous_iff _).mpr fun _ => continuous_apply _
end Topology
open TensorProduct
section Tensor
variable [Algebra R S] {σ : S →+* L}
public def restrictTensor (x : Sol σ (S ⊗[R] A)) : Sol (σ.comp (algebraMap R S)) A :=
  (x.restrictScalars R).comp Algebra.TensorProduct.includeRight
@[simp] theorem restrictTensor_apply (x : Sol σ (S ⊗[R] A)) (a : A) :
    x.restrictTensor a = x (1 ⊗ₜ[R] a) := rfl
public noncomputable def extendTensor (x : Sol (σ.comp (algebraMap R S)) A) : Sol σ (S ⊗[R] A) := by
  letI := σ.toAlgebra
  letI := (σ.comp (algebraMap R S)).toAlgebra
  letI : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact equivAlgHom.symm <|
    Algebra.TensorProduct.lift (Algebra.ofId S L) (equivAlgHom x) (fun _ _ => Commute.all ..)
@[simp] theorem extendTensor_tmul (x : Sol (σ.comp (algebraMap R S)) A) (s : S) (a : A) :
    x.extendTensor (s ⊗ₜ[R] a) = σ s * x a := by
  let := σ.toAlgebra
  let := (σ.comp (algebraMap R S)).toAlgebra
  let : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.TensorProduct.lift_tmul (Algebra.ofId S L) (equivAlgHom x) (fun _ _ => Commute.all ..) s a
public noncomputable def tensorEquiv : Sol σ (S ⊗[R] A) ≃ Sol (σ.comp (algebraMap R S)) A where
  toFun := restrictTensor
  invFun := extendTensor
  left_inv x := by
    apply Sol.ext; intro v
    induction v with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul s a =>
      rw [extendTensor_tmul, restrictTensor_apply, ← Sol.map_smul]
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  right_inv x := by apply Sol.ext; intro a; simp
public noncomputable def tensorHomeomorph [TopologicalSpace L] [IsTopologicalRing L] :
    Sol σ (S ⊗[R] A) ≃ₜ Sol (σ.comp (algebraMap R S)) A where
  toEquiv := tensorEquiv
  continuous_toFun := (continuous_iff _).mpr fun _ => continuous_apply _
  continuous_invFun := by
    change Continuous extendTensor
    refine (continuous_iff _).mpr fun v => ?_
    induction v with
    | zero => simp only [map_zero]; exact continuous_const
    | add a b ha hb => simp only [map_add]; exact ha.add hb
    | tmul => simp only [extendTensor_tmul]; exact continuous_const.mul (continuous_apply _)
end Tensor
end Sol
end OAI.NumberTheory.Transcendence
theorem _root_.OAI.NumberTheory.Transcendence.Sol.ext_iff.{_w0,_w1,_w2} : ∀ {R : Type _w0} {L : Type _w1} [inst : CommRing.{_w0} R] [inst_1 : CommRing.{_w1} L] {ι : RingHom.{_w0, _w1} R L} {A : Type _w2} [inst_2 : CommRing.{_w2} A] [inst_3 : Algebra.{_w0, _w2} R A] {x y : OAI.NumberTheory.Transcendence.Sol.{_w0, _w1, _w2} ι A}, Eq.{max (_w1 + 1) (_w2 + 1)} x y ↔ ∀ (a : A), Eq.{_w1 + 1} (x a) (y a) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.Sol.ext; exact _h⟩
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.AlgHeight.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
variable {K ι : Type*} [Field K] [CharZero K]
public def jointDegree (x : ι → K) : ℕ :=
  Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range x))
open Classical in
public def projectiveHeight (x : ι → K) : ℝ :=
  let F := IntermediateField.adjoin ℚ (Set.range x)
  if h : (Set.range x).Finite ∧ NumberField F then
    letI : NumberField F := h.2
    let y : ι → F := fun i ↦ ⟨x i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
    Height.logHeight y / jointDegree x
  else 0
public def affineHeight (x : ι → K) : ℝ :=
  projectiveHeight (fun i ↦ Option.elim i 1 x)
public def height (x : K) : ℝ := affineHeight (fun _ : Unit ↦ x)
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Galois ===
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
  change (x : ℂ) ∈ (⊥ : IntermediateField ℚ ℂ) ↔ x ∈ (⊥ : IntermediateField ℚ qbar)
  rw [IntermediateField.mem_bot, IntermediateField.mem_bot]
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
  apply le_antisymm
  · intro x hx
    have hmap : ((qPart K ⊔ qPart L).map qbar.val) = K ⊔ L := by
      apply le_antisymm
      · refine IntermediateField.map_le_iff_le_comap.mpr ?_
        exact sup_le (IntermediateField.map_le_iff_le_comap.mp ((map_qPart K).le.trans le_sup_left))
          (IntermediateField.map_le_iff_le_comap.mp ((map_qPart L).le.trans le_sup_right))
      · refine sup_le ?_ ?_
        · intro z hz
          have hz' : z ∈ (qPart K).map qbar.val := (map_qPart K).symm ▸ hz
          obtain ⟨y, hy, rfl⟩ := hz'
          exact ⟨y, le_sup_left (a := qPart K) (b := qPart L) hy, rfl⟩
        · intro z hz
          have hz' : z ∈ (qPart L).map qbar.val := (map_qPart L).symm ▸ hz
          obtain ⟨y, hy, rfl⟩ := hz'
          exact ⟨y, le_sup_right (a := qPart K) (b := qPart L) hy, rfl⟩
    have hx' : (x : ℂ) ∈ (qPart K ⊔ qPart L).map qbar.val := hmap.symm ▸ hx
    obtain ⟨y, hy, hyx⟩ := hx'
    exact Subtype.ext hyx ▸ hy
  · exact sup_le (fun x hx => le_sup_left (a := K) (b := L) hx)
      (fun x hx => le_sup_right (a := K) (b := L) hx)
theorem GK_sup : GK (K ⊔ L) = GK K ⊓ GK L := by
  unfold GK
  rw [qPart_sup, fixingSubgroup_sup]
end Finite
theorem exists_galois_GK_subset [NumberField K] {s : Set GQ} (hs : s ∈ 𝓝 (1 : GQ)) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ IsGalois ℚ L ∧ K ≤ L ∧
      (GK L : Set GQ) ⊆ s := by
  obtain ⟨L, hL, hLn, hLs⟩ := (krullTopology_mem_nhds_one_iff_of_normal ℚ qbar _).mp
    (inter_mem hs ((isOpen_GK K).mem_nhds (GK K).one_mem))
  haveI : FiniteDimensional ℚ L := hL
  haveI : Normal ℚ L := hLn
  haveI : NumberField L := NumberField.of_module_finite ℚ _
  haveI : FiniteDimensional ℚ (L.map qbar.val) :=
    Module.Finite.equiv (L.equivMap qbar.val).toLinearEquiv
  have hMapNf : NumberField (L.map qbar.val) := NumberField.of_module_finite ℚ _
  have hMapNorm : Normal ℚ (L.map qbar.val) := Normal.of_algEquiv (L.equivMap qbar.val)
  have hMapGal : IsGalois ℚ (L.map qbar.val) := ⟨⟩
  have hex : (GK (L.map qbar.val) : Set GQ) ⊆ s ∩ (GK K : Set GQ) := by
    rw [GK_map]
    exact hLs
  exact ⟨L.map qbar.val, hMapNf, hMapGal,
    (GK_le_iff _ _).mp (hex.trans Set.inter_subset_right), hex.trans Set.inter_subset_left⟩
theorem exists_GK_eq (U : Subgroup GQ) (h : IsOpen (U : Set GQ)) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ GK L = U := by
  let L := fixedField U
  have he : L.fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U, U.isClosed_of_isOpen h⟩
  have hf : FiniteDimensional ℚ L :=
    (InfiniteGalois.isOpen_iff_finite L).mp (by rw [he]; exact h)
  haveI : FiniteDimensional ℚ L := hf
  haveI : FiniteDimensional ℚ (L.map qbar.val) :=
    Module.Finite.equiv (L.equivMap qbar.val).toLinearEquiv
  haveI : NumberField (L.map qbar.val) := NumberField.of_module_finite ℚ _
  exact ⟨L.map qbar.val, inferInstance, (GK_map L).trans he⟩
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

-- === MOD: OAI.NumberTheory.Transcendence.Curves.AlgebraDefs ===
section
section
noncomputable section
open KaehlerDifferential
namespace OAI.NumberTheory.Transcendence.Curves
public class SmoothCurve (k A : Type*) [Field k] [CommRing A] [Algebra k A] : Prop
    extends Algebra.Smooth k A where
  rankAtStalk : Module.rankAtStalk (R := A) Ω[A⁄k] = 1
public abbrev HdR (k A : Type*) [Field k] [CommRing A] [Algebra k A] :=
  Ω[A⁄k] ⧸ LinearMap.range (D k A).toLinearMap
public abbrev classOf (k A : Type*) [Field k] [CommRing A] [Algebra k A] :
    Ω[A⁄k] →ₗ[k] HdR k A :=
  Submodule.mkQ _
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Basic ===
section
section
namespace OAI.NumberTheory.Transcendence.Curves
public abbrev U (S : Finset ℂ) : Set ℂ := (S : Set ℂ)ᶜ
@[simp] lemma mem_U {S : Finset ℂ} {z : ℂ} : z ∈ U S ↔ z ∉ S := Iff.rfl
lemma isOpen_U (S : Finset ℂ) : IsOpen (U S) := S.finite_toSet.isClosed.isOpen_compl
public abbrev πpath {X : Type*} [TopologicalSpace X] := (Path.Homotopic.Quotient (X := X))
end OAI.NumberTheory.Transcendence.Curves
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Cover.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Polynomial
public structure Line (k : Type) [Field k] where
  d : k[X]
  ne : d ≠ 0
variable {k : Type} [Field k]
namespace Line
variable (L : Line k)
public def R : Type := Localization.Away L.d
public instance : CommRing L.R := inferInstanceAs (CommRing (Localization.Away L.d))
public instance : Algebra k L.R := inferInstanceAs (Algebra k (Localization.Away L.d))
public instance : Algebra k[X] L.R := inferInstanceAs (Algebra k[X] (Localization.Away L.d))
public instance : IsScalarTower k k[X] L.R := inferInstanceAs (IsScalarTower k k[X] (Localization.Away L.d))
public instance : IsLocalization.Away L.d L.R :=
  inferInstanceAs (IsLocalization.Away L.d (Localization.Away L.d))
public instance : IsDomain L.R :=
  IsLocalization.isDomain_of_le_nonZeroDivisors _ (powers_le_nonZeroDivisors_of_noZeroDivisors L.ne)
theorem injective : Function.Injective (algebraMap k[X] L.R) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors L.ne)
theorem d_unit : IsUnit (algebraMap k[X] L.R L.d) :=
  IsLocalization.Away.algebraMap_isUnit L.d
public instance : IsPrincipalIdealRing L.R := by
  constructor
  intro I
  rw [← IsLocalization.map_under (Submonoid.powers L.d) L.R I]
  infer_instance
public def t : L.R := algebraMap k[X] L.R X
variable {M : Type*} [CommRing M] (ι : k →+* M)
public def eval (z : M) (hz : IsUnit (L.d.eval₂ ι z)) : Sol ι L.R :=
  ⟨IsLocalization.Away.lift L.d (g := eval₂RingHom ι z) hz, fun r => by
    erw [IsScalarTower.algebraMap_apply k k[X] L.R, IsLocalization.Away.lift_eq]
    simp⟩
@[simp] theorem eval_t (z : M) (hz) : L.eval ι z hz L.t = z := by
  change (IsLocalization.Away.lift L.d (g := eval₂RingHom ι z) hz : L.R →+* M) (algebraMap _ _ X) = z
  erw [IsLocalization.Away.lift_eq]
  simp
variable {ι}
theorem sol_poly (p : Sol ι L.R) (f : k[X]) :
    p (algebraMap _ _ f) = f.eval₂ ι (p L.t) := by
  have h : p.toRingHom.comp (algebraMap k[X] L.R) = eval₂RingHom ι (p L.t) := by
    apply Polynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      simp
    · simp [t]
  exact DFunLike.congr_fun h f
theorem sol_ext {p q : Sol ι L.R} (h : p L.t = q L.t) : p = q := by
  have H : p.toRingHom = q.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers L.d)
    apply DFunLike.ext
    intro f
    simp only [RingHom.coe_comp, Function.comp_apply, Sol.coe_toRingHom]
    rw [L.sol_poly, L.sol_poly, h]
  have := DFunLike.congr_fun H
  exact Sol.ext this
theorem eval_isUnit (p : Sol ι L.R) : IsUnit (L.d.eval₂ ι (p L.t)) := by
  rw [← L.sol_poly]
  exact L.d_unit.map p
public def poles (ι : k →+* ℂ) : Finset ℂ :=
  (L.d.map ι).roots.toFinset
theorem mem_poles (ι : k →+* ℂ) (z : ℂ) : z ∈ L.poles ι ↔ L.d.eval₂ ι z = 0 := by
  simp [poles, mem_roots (Polynomial.map_ne_zero L.ne), IsRoot, eval_map]
public def map {K : Type} [Field K] (ι : k →+* K) : Line K :=
  ⟨L.d.map ι, Polynomial.map_ne_zero L.ne⟩
public def punctured (S : Finset k) : Line k :=
  ⟨∏ a ∈ S, (X - C a), Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _⟩
end Line
public structure Cover (L : Line k) where
  carrier : Type
  [ring : CommRing carrier]
  [alg : Algebra L.R carrier]
  [poly : Algebra k[X] carrier]
  [base : Algebra k carrier]
  [towerPoly : IsScalarTower k[X] L.R carrier]
  [tower : IsScalarTower k L.R carrier]
  [finite : Module.Finite L.R carrier]
  [etale : Algebra.Etale L.R carrier]
namespace Cover
variable {L : Line k}
public instance _mtInst_15 : {k : Type} → [inst : Field.{0} k] → {L : OAI.NumberTheory.Transcendence.Curves.Line k} → (self : OAI.NumberTheory.Transcendence.Curves.Cover L) → CommRing.{0} self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.Cover.ring
public instance _mtInst_16 : {k : Type} → [inst : Field.{0} k] → {L : OAI.NumberTheory.Transcendence.Curves.Line k} → (self : OAI.NumberTheory.Transcendence.Curves.Cover L) → Algebra.{0, 0} L.R self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.Cover.alg
public instance _mtInst_17 : {k : Type} → [inst : Field.{0} k] → {L : OAI.NumberTheory.Transcendence.Curves.Line k} → (self : OAI.NumberTheory.Transcendence.Curves.Cover L) → Algebra.{0, 0} (Polynomial.{0} k) self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.Cover.poly
public instance _mtInst_18 : {k : Type} → [inst : Field.{0} k] → {L : OAI.NumberTheory.Transcendence.Curves.Line k} → (self : OAI.NumberTheory.Transcendence.Curves.Cover L) → Algebra.{0, 0} k self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.Cover.base
public instance _mtInst_19 : ∀ {k : Type} [inst : Field.{0} k] {L : OAI.NumberTheory.Transcendence.Curves.Line k} (self : OAI.NumberTheory.Transcendence.Curves.Cover L), IsScalarTower.{0, 0, 0} (Polynomial.{0} k) L.R self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.Cover.towerPoly
public instance _mtInst_20 : ∀ {k : Type} [inst : Field.{0} k] {L : OAI.NumberTheory.Transcendence.Curves.Line k} (self : OAI.NumberTheory.Transcendence.Curves.Cover L), IsScalarTower.{0, 0, 0} k L.R self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.Cover.tower
public instance _mtInst_21 : ∀ {k : Type} [inst : Field.{0} k] {L : OAI.NumberTheory.Transcendence.Curves.Line k} (self : OAI.NumberTheory.Transcendence.Curves.Cover L), Module.Finite.{0, 0} L.R self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.Cover.finite
public instance _mtInst_22 : ∀ {k : Type} [inst : Field.{0} k] {L : OAI.NumberTheory.Transcendence.Curves.Line k} (self : OAI.NumberTheory.Transcendence.Curves.Cover L), Algebra.Etale.{0, 0} L.R self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.Cover.etale
public instance : CoeSort (Cover L) Type := ⟨carrier⟩
variable (A : Cover L)
public instance : IsScalarTower k k[X] A :=
  .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k L.R A,
      IsScalarTower.algebraMap_apply k k[X] L.R,
      ← IsScalarTower.algebraMap_apply]
public instance : Module.Free L.R A := by infer_instance
public def deg : ℕ := Module.finrank L.R A
public def basis : Module.Basis (Fin A.deg) L.R A := Module.finBasis _ _
public def t : A := algebraMap L.R A L.t
theorem t_eq : A.t = algebraMap k[X] A X :=
  (IsScalarTower.algebraMap_apply k[X] L.R A X).symm
variable {M : Type*} [CommRing M]
public abbrev Pt (ι : k →+* M) := Sol ι A
public def z {ι : k →+* M} (p : A.Pt ι) : M := p A.t
public abbrev Fiber (ι : k →+* M) (z₀ : M) := {p : A.Pt ι // A.z p = z₀}
public def res {ι : k →+* M} (p : A.Pt ι) : Sol ι L.R :=
  p.comp (IsScalarTower.toAlgHom k L.R A)
theorem eval_isUnit {ι : k →+* M} (p : A.Pt ι) :
    IsUnit (L.d.eval₂ ι (A.z p)) := L.eval_isUnit (A.res p)
theorem z_notMem_poles {ι : k →+* ℂ} (p : A.Pt ι) :
    A.z p ∉ L.poles ι :=
  mt (L.mem_poles ..).mp (A.eval_isUnit p).ne_zero
theorem continuous_z [TopologicalSpace M] (ι : k →+* M) :
    Continuous (A.z (ι := ι)) := Sol.continuous_apply _
variable {A} {B : Cover L}
public def pull (f : A →ₐ[L.R] B) {ι : k →+* M} (p : B.Pt ι) : A.Pt ι :=
  p.comp (f.restrictScalars k)
@[simp] theorem pull_apply (f : A →ₐ[L.R] B) {ι : k →+* M} (p : B.Pt ι) (a : A) :
    pull f p a = p (f a) := rfl
@[simp] theorem z_pull (f : A →ₐ[L.R] B) {ι : k →+* M} (p : B.Pt ι) :
    A.z (pull f p) = B.z p := by simp [z, t]
theorem continuous_pull [TopologicalSpace M] (f : A →ₐ[L.R] B) (ι : k →+* M) :
    Continuous (pull f (ι := ι)) := Sol.continuous_comp _
public def unit (L : Line k) : Cover L where carrier := L.R
public def unitPt {ι : k →+* M} (z : M) (hz : IsUnit (L.d.eval₂ ι z)) : (unit L).Pt ι :=
  L.eval ι z hz
public def ofRing (L : Line k) (A : Type) [CommRing A] [Algebra L.R A]
    [Module.Finite L.R A] [Algebra.Etale L.R A] : Cover L := by
  letI := Algebra.compHom A (algebraMap k L.R)
  letI := Algebra.compHom A (algebraMap k[X] L.R)
  exact {
    carrier := A
    tower := .of_algebraMap_eq fun _ => rfl
    towerPoly := .of_algebraMap_eq fun _ => rfl }
variable (A) {ι : k →+* M}
public def fiberEquiv (z : M) (hz : IsUnit (L.d.eval₂ ι z)) :
    A.Fiber ι z ≃ Sol (L.eval ι z hz).toRingHom A where
  toFun p := ⟨p.val.toRingHom, fun r => by
    have e : A.res p.val = L.eval ι z hz := L.sol_ext (p.2.trans (L.eval_t ..).symm)
    have := DFunLike.congr_fun e r
    exact this⟩
  invFun p :=
    ⟨⟨p.toRingHom, fun a => by
      rw [IsScalarTower.algebraMap_apply k L.R A, p.commutes']
      exact (L.eval ι z hz).commutes a⟩, by
      change p (algebraMap L.R A _) = _
      rw [p.commutes]
      exact L.eval_t ..⟩
  left_inv _ := rfl
  right_inv _ := rfl
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Cover.IsChange ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open TensorProduct Module
variable {R S T K A B C : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing K]
  [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra S B] [Algebra T C]
public def Sol.pre (σ : R →+* S) (f : A →+* B)
    (hf : ∀ r, f (algebraMap R A r) = algebraMap S B (σ r))
    {g : S →+* K} (x : Sol g B) : Sol (g.comp σ) A :=
  ⟨x.toRingHom.comp f, fun r => by simp [hf]⟩
public structure IsChange (σ : R →+* S) (f : A →+* B) : Prop where
  commutes (r : R) : f (algebraMap R A r) = algebraMap S B (σ r)
  bijective {K : Type} [CommRing K] (g : S →+* K) :
    Function.Bijective (Sol.pre σ f commutes (g := g))
namespace IsChange
variable {σ : R →+* S} {f : A →+* B} (h : IsChange σ f)
public def sol (g : S →+* K) : Sol g B ≃ Sol (g.comp σ) A :=
  Equiv.ofBijective _ (h.bijective g)
@[simp] theorem sol_apply (g : S →+* K) (x : Sol g B) (a : A) :
    h.sol g x a = x (f a) := rfl
@[simp] theorem sol_symm_apply (g : S →+* K) (x : Sol (g.comp σ) A) (a : A) :
    (h.sol g).symm x (f a) = x a :=
  DFunLike.congr_fun ((h.sol g).apply_symm_apply x) a
public def lift (g : S →+* K) (p : A →+* K) (hp : ∀ r, p (algebraMap R A r) = g (σ r)) : B →+* K :=
  ((h.sol g).symm ⟨p,hp⟩).toRingHom
@[simp] theorem lift_algebraMap (g : S →+* K) (p : A →+* K) (hp) (s : S) :
    h.lift g p hp (algebraMap S B s) = g s := Sol.commutes' _ _
@[simp] theorem lift_apply (g : S →+* K) (p : A →+* K) (hp) (a : A) :
    h.lift g p hp (f a) = p a := h.sol_symm_apply g ⟨p,hp⟩ _
section
include h
theorem sol_ext {g : S →+* K} {x y : Sol g B} (e : ∀ a, x (f a) = y (f a)) : x = y :=
  (h.sol g).injective <| Sol.ext e
theorem hom_ext {x y : B →+* K}
    (e₁ : ∀ s, x (algebraMap S B s) = y (algebraMap S B s))
    (e₂ : ∀ a, x (f a) = y (f a)) : x = y := by
  let g := y.comp (algebraMap S B)
  have : (⟨x,e₁⟩ : Sol g B) = ⟨y, fun _ => rfl⟩ := h.sol_ext e₂
  exact congrArg Sol.toRingHom this
theorem smul (r : R) (a : A) : f (r • a) = σ r • f a := by
  simp [Algebra.smul_def, h.commutes]
end
theorem id (R A : Type) [CommRing R] [CommRing A] [Algebra R A] :
    IsChange (RingHom.id R) (RingHom.id A) :=
  ⟨fun _ => rfl, fun _ => Function.bijective_id⟩
theorem comp {τ : S →+* T} {f' : B →+* C} (h' : IsChange τ f') (h : IsChange σ f) :
    IsChange (τ.comp σ) (f'.comp f) :=
  ⟨by simp [h.commutes, h'.commutes], fun g =>
    (h.bijective (g.comp τ)).comp (h'.bijective g)⟩
theorem ofEquiv {B' : Type} [CommRing B'] [Algebra R B'] (e : A ≃ₐ[R] B') :
    IsChange (RingHom.id R) e.toAlgHom.toRingHom := by
  refine ⟨e.commutes, fun g => ?_⟩
  refine Function.bijective_iff_has_inverse.mpr
    ⟨(fun x => x.comp e.symm.toAlgHom), ?_, ?_⟩ <;>
    intro x <;> apply Sol.ext <;> intro a <;> simp [Sol.pre]
section Vertical
variable {D E : Type} [CommRing D] [CommRing E]
  [Algebra A D] [Algebra R D] [Algebra B E] [Algebra S E]
  [IsScalarTower R A D] [IsScalarTower S B E]
  {p : D →+* E}
include h
theorem vertical (hp : IsChange f p) : IsChange σ p := by
  refine ⟨fun r => ?_, fun g => ⟨fun x y e => ?_, fun x => ?_⟩⟩
  · rw [IsScalarTower.algebraMap_apply R A D, hp.commutes, h.commutes,
      IsScalarTower.algebraMap_apply S B E]
  · have e₁ : ∀ a, x (p a) = y (p a) := DFunLike.congr_fun e
    apply Sol.ext
    change ∀ a, x.toRingHom a = y.toRingHom a
    refine DFunLike.congr_fun (hp.hom_ext (x := x.toRingHom) (y := y.toRingHom) ?_ e₁)
    change ∀ b, (x.toRingHom.comp (algebraMap B E)) b = (y.toRingHom.comp (algebraMap B E)) b
    refine DFunLike.congr_fun
      (h.hom_ext (x := x.toRingHom.comp (algebraMap B E)) (y := y.toRingHom.comp (algebraMap B E)) ?_ ?_)
    · intro s
      simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, Sol.coe_toRingHom, Sol.commutes]
    · intro a
      simp only [RingHom.comp_apply, ← hp.commutes, Sol.coe_toRingHom, e₁]
  · let y := (h.sol g).symm (x.comp (IsScalarTower.toAlgHom R A D))
    have u (a : A) : x.toRingHom (algebraMap A D a) = y.toRingHom (f a) := by simp [y]
    refine ⟨⟨hp.lift y.toRingHom x.toRingHom u, fun s => ?_⟩, Sol.ext fun a => hp.lift_apply ..⟩
    rw [IsScalarTower.algebraMap_apply S B E, hp.lift_algebraMap, y.commutes']
theorem of_vertical (hp : IsChange σ p)
    (hp' : ∀ a, p (algebraMap A D a) = algebraMap B E (f a)) : IsChange f p := by
  refine ⟨hp', fun g => ⟨fun x y e => ?_, fun x => ?_⟩⟩
  · have u := hp.sol_ext (x := x.restrictScalars S) (y := y.restrictScalars S) (DFunLike.congr_fun e)
    exact Sol.ext fun a => by exact DFunLike.congr_fun u a
  · let t := g.comp (algebraMap S B)
    have ec (r : R) : x.toRingHom (algebraMap R D r) = t (σ r) := by
      rw [IsScalarTower.algebraMap_apply R A D, x.commutes', RingHom.comp_apply, h.commutes]; rfl
    let y := hp.lift t x.toRingHom ec
    refine ⟨⟨y, ?_⟩, Sol.ext fun a => hp.lift_apply ..⟩
    change ∀ b, (y.comp (algebraMap B E)) b = g b
    refine DFunLike.congr_fun (h.hom_ext ?_ ?_)
    · intro s
      rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, hp.lift_algebraMap]
      rfl
    · intro a
      rw [RingHom.comp_apply, ← hp', hp.lift_apply, x.commutes']
      rfl
end Vertical
section Unique
variable {B' : Type} [CommRing B'] [Algebra S B'] {f' : A →+* B'} (h' : IsChange σ f')
public def compareHom : B →ₐ[S] B' where
  __ := h.lift (algebraMap S B') f' h'.commutes
  commutes' _ := h.lift_algebraMap ..
@[simp] theorem compareHom_apply (a : A) : h.compareHom h' (f a) = f' a := h.lift_apply ..
theorem compareHom_inv :
    (h'.compareHom h).comp (h.compareHom h') = AlgHom.id S B := by
  suffices ((h'.compareHom h).comp (h.compareHom h')).toRingHom = RingHom.id B from
    DFunLike.ext _ _ fun b => by exact DFunLike.congr_fun this b
  apply h.hom_ext <;> simp
public def compare : B ≃ₐ[S] B' :=
  AlgEquiv.ofAlgHom (h.compareHom h') (h'.compareHom h)
    (h'.compareHom_inv h) (h.compareHom_inv h')
@[simp] theorem compare_apply (a : A) : h.compare h' (f a) = f' a := h.compareHom_apply ..
@[simp] theorem compare_symm : (h.compare h').symm = h'.compare h := rfl
end Unique
section Tensor
variable [Algebra R S]
theorem tensor (R S A : Type) [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] :
    IsChange (algebraMap R S) (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).toRingHom :=
  ⟨by intro; simp [← IsScalarTower.algebraMap_apply],
    fun _ => Sol.tensorEquiv.bijective⟩
variable (h : IsChange (algebraMap R S) f)
public def tensorEquiv : S ⊗[R] A ≃ₐ[S] B :=
  (tensor R S A).compare h
@[simp] theorem tensorEquiv_tmul (s : S) (a : A) :
    h.tensorEquiv (s ⊗ₜ[R] a) = s • f a := by
  have : h.tensorEquiv (1 ⊗ₜ[R] a) = f a := (tensor R S A).compare_apply h a
  rw [← this, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
theorem of_tensorEquiv (e : S ⊗[R] A ≃ₐ[S] B) (he : ∀ a, e (1 ⊗ₜ[R] a) = f a) :
    IsChange (algebraMap R S) f := by
  have : f = e.toAlgHom.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom :=
    DFunLike.ext _ _ fun a => (he a).symm
  rw [this]
  exact (ofEquiv e).comp (tensor R S A)
end Tensor
include h in
theorem induction {motive : B → Prop}
    (smul : ∀ s : S, ∀ a : A, motive (s • f a))
    (add : ∀ x y, motive x → motive y → motive (x+y)) (b : B) : motive b := by
  let := σ.toAlgebra
  change IsChange (algebraMap R S) f at h
  obtain ⟨b,rfl⟩ := h.tensorEquiv.surjective b
  induction b with
  | zero => rw [map_zero]; simpa using smul 0 0
  | add _ _ ha hb => rw [map_add]; exact add _ _ ha hb
  | tmul => rw [h.tensorEquiv_tmul]; apply smul
include h in
theorem span_range : Submodule.span S (Set.range f) = ⊤ := by
  rw [eq_top_iff]
  rintro b -
  induction b using h.induction with
  | smul => exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  | add _ _ hx hy => exact Submodule.add_mem _ hx hy
section Basis
variable {ι : Type*}
public def basis (b : Basis ι R A) : Basis ι S B := by
  letI := σ.toAlgebra
  have h' : IsChange (algebraMap R S) f := h
  exact (b.baseChange S).map h'.tensorEquiv.toLinearEquiv
@[simp] theorem basis_apply (b : Basis ι R A) (i : ι) :
    h.basis b i = f (b i) := by
  let := σ.toAlgebra
  have h' : IsChange (algebraMap R S) f := h
  rw [basis, Basis.map_apply, Basis.baseChange_apply]
  exact (tensor R S A).compare_apply h' _
theorem basis_repr (b : Basis ι R A) (a : A) (i : ι) :
    (h.basis b).repr (f a) i = σ (b.repr a i) := by
  let := σ.toAlgebra
  have h' : IsChange (algebraMap R S) f := h
  rw [basis, Basis.map_repr, LinearEquiv.trans_apply]
  have : h'.tensorEquiv.toLinearEquiv.symm (f a) = 1 ⊗ₜ[R] a := by
    apply h'.tensorEquiv.toLinearEquiv.injective
    rw [LinearEquiv.apply_symm_apply]
    exact ((tensor R S A).compare_apply h' _).symm
  rw [this, Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
  rfl
theorem of_basis (b : Basis ι R A) (c : Basis ι S B)
    (comm : ∀ r, f (algebraMap R A r) = algebraMap S B (σ r)) (hc : ∀ i, f (b i) = c i) :
    IsChange σ f := by
  let := σ.toAlgebra
  let u : S ⊗[R] A →ₐ[S] B :=
    { (tensor R S A).lift (algebraMap S B) f comm with
      commutes' := (tensor R S A).lift_algebraMap _ _ _ }
  have hu (a : A) : u (1 ⊗ₜ[R] a) = f a := (tensor R S A).lift_apply _ _ comm a
  have e : u.toLinearMap = ((b.baseChange S).equiv c (Equiv.refl _)).toLinearMap := by
    refine (b.baseChange S).ext fun i => ?_
    rw [LinearEquiv.coe_coe, Basis.equiv_apply, Basis.baseChange_apply]
    exact (hu _).trans (hc _)
  have bij : Function.Bijective u := by
    change Function.Bijective u.toLinearMap
    rw [e]
    exact ((b.baseChange S).equiv c (Equiv.refl _)).bijective
  exact of_tensorEquiv (AlgEquiv.ofBijective u bij) hu
end Basis
include h in
theorem injective [Module.Free R A] (hi : Function.Injective σ) :
    Function.Injective f := by
  let b := Module.Free.chooseBasis R A
  intro x y e
  apply b.repr.injective
  ext i
  apply hi
  rw [← h.basis_repr, ← h.basis_repr, e]
include h in
theorem surjective (hs : Function.Surjective σ) : Function.Surjective f := by
  intro b
  induction b using h.induction with
  | smul s a =>
    obtain ⟨r,rfl⟩ := hs s
    exact ⟨_, h.smul r a⟩
  | add _ _ hx hy =>
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨y,rfl⟩ := hy
    exact ⟨_, map_add f x y⟩
public def solHomeomorph [TopologicalSpace K] [IsTopologicalRing K] (g : S →+* K) :
    Sol g B ≃ₜ Sol (g.comp σ) A where
  toEquiv := h.sol g
  continuous_toFun := (Sol.continuous_iff _).mpr fun _ => Sol.continuous_apply _
  continuous_invFun := by
    change Continuous (h.sol g).symm
    refine (Sol.continuous_iff _).mpr fun b => ?_
    induction b using h.induction with
    | smul =>
      simp only [Sol.map_smul, sol_symm_apply]
      exact continuous_const.mul (Sol.continuous_apply _)
    | add _ _ hx hy =>
      simp only [map_add]
      exact hx.add hy
end IsChange
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Cover.BaseChange ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Polynomial Module TensorProduct
variable {k K E : Type} [Field k] [Field K] [Field E]
  {S : Type} [CommRing S]
namespace Line
theorem ext {L M : Line k} (h : L.d = M.d) : L = M := by
  cases L; cases M; cases h; rfl
public structure Change (σ : k →+* K) (L : Line k) (M : Line K) : Prop where
  d : M.d = L.d.map σ
variable {L : Line k} {M : Line K} {N : Line E} {σ : k →+* K} {τ : K →+* E}
theorem change (L : Line k) (σ : k →+* K) : Change σ L (L.map σ) := ⟨rfl⟩
namespace Change
theorem id (L : Line k) : Change (RingHom.id k) L L := ⟨by simp⟩
theorem comp (h' : Change τ M N) (h : Change σ L M) : Change (τ.comp σ) L N :=
  ⟨by rw [h'.d, h.d, Polynomial.map_map]⟩
variable (h : Change σ L M)
include h
theorem eq : M = L.map σ := ext h.d
theorem eval₂_d (g : K →+* S) (z : S) : M.d.eval₂ g z = L.d.eval₂ (g.comp σ) z := by
  rw [h.d, eval₂_map]
theorem poles (ι : K →+* ℂ) : M.poles ι = L.poles (ι.comp σ) := by
  ext z
  rw [M.mem_poles, L.mem_poles, h.eval₂_d]
public def sol : Sol ((algebraMap K M.R).comp σ) L.R :=
  L.eval _ M.t (by
    rw [← h.eval₂_d]
    exact M.eval_isUnit ⟨RingHom.id _, fun _ => rfl⟩)
public def hom : L.R →+* M.R := h.sol.toRingHom
@[simp] theorem hom_t : h.hom L.t = M.t := L.eval_t ..
@[simp] theorem hom_base (a : k) : h.hom (algebraMap k L.R a) = algebraMap K M.R (σ a) :=
  h.sol.commutes _
@[simp] theorem hom_poly (p : k[X]) :
    h.hom (algebraMap k[X] L.R p) = algebraMap K[X] M.R (p.map σ) := by
  let y : Sol (algebraMap K M.R) M.R := ⟨RingHom.id _, fun _ => rfl⟩
  change h.sol _ = y (algebraMap K[X] M.R (p.map σ))
  rw [L.sol_poly, M.sol_poly, eval₂_map, show h.sol L.t = M.t from h.hom_t]
  rfl
theorem isChange : IsChange σ h.hom := by
  refine ⟨h.hom_base, fun g => ⟨fun x y e => ?_, fun x => ?_⟩⟩
  · apply M.sol_ext
    rw [← h.hom_t]
    exact DFunLike.congr_fun e L.t
  · refine ⟨M.eval g (x L.t) (by rw [h.eval₂_d]; exact L.eval_isUnit x), L.sol_ext ?_⟩
    simp [Sol.pre]
theorem injective : Function.Injective h.hom := h.isChange.injective σ.injective
end Change
theorem hom_ext (L : Line k) {f g : L.R →+* S}
    (hb : ∀ r, f (algebraMap k L.R r) = g (algebraMap k L.R r)) (ht : f L.t = g L.t) :
    f = g := by
  have : (⟨f,hb⟩ : Sol (g.comp (algebraMap k L.R)) L.R) = ⟨g, fun _ => rfl⟩ :=
    L.sol_ext ht
  exact congrArg Sol.toRingHom this
theorem Change.hom_id (L : Line k) : (Change.id L).hom = RingHom.id L.R :=
  L.hom_ext (by simp) (by simp)
theorem Change.hom_comp (h' : Change τ M N) (h : Change σ L M) :
    (h'.comp h).hom = h'.hom.comp h.hom :=
  L.hom_ext (by simp) (by simp)
@[simp] theorem poles_map (L : Line k) (σ : k →+* K) (ι : K →+* ℂ) :
    (L.map σ).poles ι = L.poles (ι.comp σ) :=
  (L.change σ).poles ι
@[simp] theorem map_id (L : Line k) : L.map (RingHom.id k) = L := (Change.id L).eq.symm
theorem map_map (L : Line k) (σ : k →+* K) (τ : K →+* E) :
    (L.map σ).map τ = L.map (τ.comp σ) :=
  (((L.map σ).change τ).comp (L.change σ)).eq
end Line
variable {L : Line k} {M : Line K} {N : Line E} {σ : k →+* K} {τ : K →+* E}
namespace Cover
public structure Change (σ : k →+* K) (A : Cover L) (B : Cover M) extends A →+* B where
  line : Line.Change σ L M
  isChangeR : IsChange line.hom toRingHom
variable {A : Cover L} {B : Cover M} {C : Cover N}
namespace Change
public instance : FunLike (Change σ A B) A B where
  coe e := e.toRingHom
  coe_injective := by
    rintro ⟨e,_⟩ ⟨f,_⟩ h
    have : e = f := DFunLike.coe_injective h
    cases this; rfl
public instance : RingHomClass (Change σ A B) A B where
  map_zero e := map_zero e.toRingHom
  map_add e := map_add e.toRingHom
  map_one e := map_one e.toRingHom
  map_mul e := map_mul e.toRingHom
theorem ext {e f : Change σ A B} (h : ∀ a, e a = f a) : e = f :=
  DFunLike.ext _ _ h
variable (e : Change σ A B)
@[simp] theorem coe_toRingHom : ⇑e.toRingHom = e := rfl
theorem isChange : IsChange σ e.toRingHom := e.line.isChange.vertical e.isChangeR
@[simp] theorem map_L (r : L.R) :
    e (algebraMap L.R A r) = algebraMap M.R B (e.line.hom r) :=
  e.isChangeR.commutes r
@[simp] theorem map_t : e A.t = B.t := by simp [t]
@[simp] theorem map_base (r : k) : e (algebraMap k A r) = algebraMap K B (σ r) :=
  e.isChange.commutes r
@[simp] theorem map_poly (p : k[X]) :
    e (algebraMap k[X] A p) = algebraMap K[X] B (p.map σ) := by
  rw [IsScalarTower.algebraMap_apply k[X] L.R A, map_L, e.line.hom_poly,
    ← IsScalarTower.algebraMap_apply]
theorem smul (r : k) (a : A) : e (r • a) = σ r • e a := e.isChange.smul r a
theorem smul_L (r : L.R) (a : A) : e (r • a) = e.line.hom r • e a := e.isChangeR.smul r a
theorem injective : Function.Injective e := e.isChange.injective σ.injective
theorem surjective (h : Function.Surjective σ) : Function.Surjective e :=
  e.isChange.surjective h
theorem induction {motive : B → Prop}
    (smul : ∀ s : K, ∀ a : A, motive (s • e a))
    (add : ∀ x y, motive x → motive y → motive (x+y)) (b : B) : motive b :=
  e.isChange.induction smul add b
theorem span_range : Submodule.span K (Set.range e) = ⊤ := e.isChange.span_range
public def basis {ι : Type*} (b : Basis ι L.R A) : Basis ι M.R B := e.isChangeR.basis b
@[simp] theorem basis_apply {ι : Type*} (b : Basis ι L.R A) (i : ι) :
    e.basis b i = e (b i) := e.isChangeR.basis_apply b i
theorem basis_repr {ι : Type*} (b : Basis ι L.R A) (a : A) (i : ι) :
    (e.basis b).repr (e a) i = e.line.hom (b.repr a i) :=
  e.isChangeR.basis_repr b a i
include e in theorem deg : B.deg = A.deg := by
  change finrank M.R B = A.deg
  simpa using finrank_eq_card_basis (e.basis A.basis)
public def pt (ι : K →+* S) : B.Pt ι ≃ A.Pt (ι.comp σ) := e.isChange.sol ι
@[simp] theorem pt_apply (ι : K →+* S) (p : B.Pt ι) (a : A) : e.pt ι p a = p (e a) := rfl
@[simp] theorem pt_symm_apply (ι : K →+* S) (p : A.Pt (ι.comp σ)) (a : A) :
    (e.pt ι).symm p (e a) = p a :=
  e.isChange.sol_symm_apply ι p a
@[simp] theorem z_pt (ι : K →+* S) (p : B.Pt ι) : A.z (e.pt ι p) = B.z p := by simp [z]
@[simp] theorem z_pt_symm (ι : K →+* S) (p : A.Pt (ι.comp σ)) :
    B.z ((e.pt ι).symm p) = A.z p := by
  rw [← e.z_pt, Equiv.apply_symm_apply]
public def fiber (ι : K →+* S) (z : S) : B.Fiber ι z ≃ A.Fiber (ι.comp σ) z :=
  Equiv.subtypeEquiv (e.pt ι) (by simp)
@[simp] theorem fiber_apply (ι : K →+* S) (z : S) (p : B.Fiber ι z) :
    (e.fiber ι z p).val = e.pt ι p.val := rfl
@[simp] theorem fiber_symm_apply (ι : K →+* S) (z : S) (p : A.Fiber (ι.comp σ) z) :
    ((e.fiber ι z).symm p).val = (e.pt ι).symm p.val := rfl
section Homeomorph
variable [TopologicalSpace S] [IsTopologicalRing S] {ι : K →+* S} {ι₀ : k →+* S}
public def homeo (h : ι.comp σ = ι₀) : B.Pt ι ≃ₜ A.Pt ι₀ :=
  (e.isChange.solHomeomorph ι).trans
    { toFun := fun p => p.ofEq h
      invFun := fun p => p.ofEq h.symm
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (Sol.continuous_iff _).mpr fun _ => Sol.continuous_apply _
      continuous_invFun := (Sol.continuous_iff _).mpr fun _ => Sol.continuous_apply _ }
@[simp] theorem homeo_apply (h : ι.comp σ = ι₀) (p : B.Pt ι) (a : A) :
    e.homeo h p a = p (e a) := rfl
@[simp] theorem homeo_symm_apply (h : ι.comp σ = ι₀) (p : A.Pt ι₀) (a : A) :
    (e.homeo h).symm p (e a) = p a :=
  DFunLike.congr_fun ((e.homeo h).apply_symm_apply p) _
@[simp] theorem z_homeo (h : ι.comp σ = ι₀) (p : B.Pt ι) :
    A.z (e.homeo h p) = B.z p := by simp [z]
@[simp] theorem z_homeo_symm (h : ι.comp σ = ι₀) (p : A.Pt ι₀) :
    B.z ((e.homeo h).symm p) = A.z p := by
  rw [← e.z_homeo h, Homeomorph.apply_symm_apply]
theorem continuous_pt (ι : K →+* S) : Continuous (e.pt ι) :=
  (e.homeo rfl).continuous
theorem continuous_pt_symm (ι : K →+* S) : Continuous (e.pt ι).symm :=
  (e.homeo rfl).symm.continuous
end Homeomorph
section Tensor
variable [Algebra k K]
public def tensorEquiv (e : Change (algebraMap k K) A B) : K ⊗[k] A ≃ₐ[K] B :=
  e.isChange.tensorEquiv
@[simp] theorem tensorEquiv_tmul (e : Change (algebraMap k K) A B) (x : K) (a : A) :
    e.tensorEquiv (x ⊗ₜ[k] a) = x • e a :=
  e.isChange.tensorEquiv_tmul _ _
end Tensor
public def ofIsChange (h : Line.Change σ L M) (f : A →+* B) (hf : IsChange σ f)
    (ht : f A.t = B.t) : Change σ A B where
  toRingHom := f
  line := h
  isChangeR := by
    refine h.isChange.of_vertical hf ?_
    change ∀ r, (f.comp (algebraMap L.R A)) r = ((algebraMap M.R B).comp h.hom) r
    refine DFunLike.congr_fun (L.hom_ext ?_ ?_)
    · intro r
      simp [← IsScalarTower.algebraMap_apply, hf.commutes]
    · simpa [t] using ht
public def comp (d : Change τ B C) (e : Change σ A B) : Change (τ.comp σ) A C :=
  ofIsChange (d.line.comp e.line) _ (d.isChange.comp e.isChange) (by simp)
@[simp] theorem comp_apply (d : Change τ B C) (e : Change σ A B) (a : A) :
    d.comp e a = d (e a) := rfl
public def ofEquiv {A' : Cover L} (f : A ≃ₐ[L.R] A') : Change (RingHom.id k) A A' where
  toRingHom := f.toAlgHom.toRingHom
  line := Line.Change.id L
  isChangeR := by
    rw [Line.Change.hom_id]
    exact .ofEquiv f
@[simp] theorem ofEquiv_apply {A' : Cover L} (f : A ≃ₐ[L.R] A') (a : A) :
    ofEquiv f a = f a := rfl
public def id (A : Cover L) : Change (RingHom.id k) A A := ofEquiv (AlgEquiv.refl)
@[simp] theorem id_apply (a : A) : id A a = a := rfl
public def ofEq {σ' : k →+* K} (h : σ = σ') : Change σ' A B where
  toRingHom := e.toRingHom
  line := h ▸ e.line
  isChangeR := by subst σ'; exact e.isChangeR
@[simp] theorem ofEq_apply {σ' : k →+* K} (h : σ = σ') (a : A) :
    e.ofEq h a = e a := rfl
variable {A' : Cover L} {B' : Cover M}
theorem hom_ext {f g : B →ₐ[M.R] B'} (h : ∀ a, f (e a) = g (e a)) : f = g := by
  have p : f.toRingHom = g.toRingHom := e.isChangeR.hom_ext (by simp) h
  exact DFunLike.ext _ _ fun _ => by exact DFunLike.congr_fun p _
public def lift (f : A →+* B')
    (hf : ∀ r, f (algebraMap L.R A r) = algebraMap M.R B' (e.line.hom r)) :
    B →ₐ[M.R] B' where
  __ := e.isChangeR.lift (algebraMap M.R B') f hf
  commutes' := e.isChangeR.lift_algebraMap _ _ _
@[simp] theorem lift_apply (f : A →+* B') (hf) (a : A) :
    e.lift f hf (e a) = f a := e.isChangeR.lift_apply _ f hf a
public def hom (e' : Change σ A' B') (f : A →ₐ[L.R] A') : B →ₐ[M.R] B' :=
  e.lift (e'.toRingHom.comp f.toRingHom) (by simp)
@[simp] theorem hom_apply (e' : Change σ A' B') (f : A →ₐ[L.R] A') (a : A) :
    e.hom e' f (e a) = e' (f a) := by simp [hom]
theorem hom_id : e.hom e (AlgHom.id L.R A) = AlgHom.id M.R B :=
  e.hom_ext (by simp)
theorem hom_comp {A'' : Cover L} {B'' : Cover M}
    (e' : Change σ A' B') (e'' : Change σ A'' B'')
    (f : A' →ₐ[L.R] A'') (g : A →ₐ[L.R] A') :
    e.hom e'' (f.comp g) = (e'.hom e'' f).comp (e.hom e' g) :=
  e.hom_ext (by simp)
public def equiv (e' : Change σ A' B') (f : A ≃ₐ[L.R] A') : B ≃ₐ[M.R] B' :=
  AlgEquiv.ofAlgHom (e.hom e' f.toAlgHom) (e'.hom e f.symm.toAlgHom)
    (e'.hom_ext (by simp)) (e.hom_ext (by simp))
@[simp] theorem equiv_apply (e' : Change σ A' B') (f : A ≃ₐ[L.R] A') (a : A) :
    e.equiv e' f (e a) = e' (f a) :=
  e.hom_apply e' f.toAlgHom a
@[simp] theorem equiv_symm (e' : Change σ A' B') (f : A ≃ₐ[L.R] A') :
    (e.equiv e' f).symm = e'.equiv e f.symm := rfl
public def compare (e' : Change σ A B') : B ≃ₐ[M.R] B' := e.equiv e' .refl
@[simp] theorem compare_apply (e' : Change σ A B') (a : A) :
    e.compare e' (e a) = e' a := e.equiv_apply _ _ _
@[simp] theorem compare_symm (e' : Change σ A B') :
    (e.compare e').symm = e'.compare e := rfl
@[simp] theorem pt_pull (e' : Change σ A' B') (f : A →ₐ[L.R] A')
    (ι : K →+* S) (p : B'.Pt ι) :
    e.pt ι (pull (e.hom e' f) p) = pull f (e'.pt ι p) := by
  apply Sol.ext; intro a; simp
@[simp] theorem pt_symm_pull (e' : Change σ A' B') (f : A →ₐ[L.R] A')
    (ι : K →+* S) (p : A'.Pt (ι.comp σ)) :
    (e.pt ι).symm (pull f p) = pull (e.hom e' f) ((e'.pt ι).symm p) := by
  apply (e.pt ι).injective; simp
end Change
end Cover
end OAI.NumberTheory.Transcendence.Curves
namespace OAI.NumberTheory.Transcendence.IsChange
open TensorProduct
variable {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S}
  {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra S B] {f : A →+* B}
theorem finite (h : IsChange σ f) [Module.Finite R A] : Module.Finite S B := by
  let := σ.toAlgebra
  change IsChange (algebraMap R S) f at h
  exact .equiv h.tensorEquiv.toLinearEquiv
theorem etale (h : IsChange σ f) [Algebra.Etale R A] : Algebra.Etale S B := by
  let := σ.toAlgebra
  change IsChange (algebraMap R S) f at h
  exact .of_equiv h.tensorEquiv
end OAI.NumberTheory.Transcendence.IsChange
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open Polynomial TensorProduct
variable {k K : Type} [Field k] [Field K]
  {L : Line k} {M : Line K} {σ : k →+* K} (A : Cover L)
section OfChange
variable (h : Line.Change σ L M)
  {B : Type} [CommRing B] [Algebra K B] {f : A →+* B} (hf : IsChange σ f)
public def ofChangeHom : M.R →+* B :=
  h.isChange.lift (algebraMap K B) (f.comp (algebraMap L.R A)) fun r => by
    rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, hf.commutes]
theorem ofChangeHom_base (r : K) :
    A.ofChangeHom h hf (algebraMap K M.R r) = algebraMap K B r :=
  h.isChange.lift_algebraMap ..
theorem ofChangeHom_hom (r : L.R) :
    A.ofChangeHom h hf (h.hom r) = f (algebraMap L.R A r) :=
  h.isChange.lift_apply ..
public def ofChange : Cover M := by
  letI := (A.ofChangeHom h hf).toAlgebra
  letI : IsScalarTower K M.R B :=
    .of_algebraMap_eq fun r => (A.ofChangeHom_base h hf r).symm
  have hb : IsChange h.hom f :=
    h.isChange.of_vertical hf (fun r => (A.ofChangeHom_hom h hf r).symm)
  letI := Algebra.compHom B (algebraMap K[X] M.R)
  exact {
    carrier := B
    towerPoly := .of_algebraMap_eq fun _ => rfl
    finite := hb.finite
    etale := hb.etale }
public def ofChangeChange : Change σ A (A.ofChange h hf) :=
  Change.ofIsChange h f hf (by
    change f (algebraMap L.R A L.t) = A.ofChangeHom h hf M.t
    rw [← h.hom_t, ofChangeHom_hom])
end OfChange
section Tensor
variable (K) [Algebra k K]
public def tensor : Cover (L.map (algebraMap k K)) :=
  A.ofChange (L.change (algebraMap k K)) (IsChange.tensor k K A)
public def tensorChange : Change (algebraMap k K) A (A.tensor K) :=
  A.ofChangeChange (L.change _) (IsChange.tensor k K A)
theorem tensorChange_apply (a : A) :
    (A.tensorChange K a : K ⊗[k] A) = 1 ⊗ₜ[k] a := rfl
end Tensor
public def mapTo (h : Line.Change σ L M) : Cover M :=
  letI := σ.toAlgebra
  A.ofChange h (IsChange.tensor k K A)
public def changeTo (h : Line.Change σ L M) : Change σ A (A.mapTo h) :=
  letI := σ.toAlgebra
  A.ofChangeChange h (IsChange.tensor k K A)
public def map (σ : k →+* K) : Cover (L.map σ) := A.mapTo (L.change σ)
public def change (σ : k →+* K) : Change σ A (A.map σ) := A.changeTo (L.change σ)
@[simp] theorem deg_map (σ : k →+* K) : (A.map σ).deg = A.deg := (A.change σ).deg
section Restrict
variable [Algebra k K]
theorem isChange_base (h : Line.Change (algebraMap k K) L M) :
    letI := h.hom.toAlgebra
    IsChange (algebraMap k L.R) (algebraMap K M.R) := by
  let := h.hom.toAlgebra
  refine ⟨fun r => (h.hom_base r).symm, fun g => ⟨fun x y e => ?_, fun x => ?_⟩⟩
  · have : x.toRingHom = y.toRingHom := h.isChange.hom_ext
      (DFunLike.congr_fun e) fun r => (x.commutes r).trans (y.commutes r).symm
    exact Sol.ext fun _ => by exact DFunLike.congr_fun this _
  · exact ⟨⟨h.isChange.lift x.toRingHom g (fun r => (x.commutes r).symm),
       fun r => h.isChange.lift_apply ..⟩, Sol.ext fun a => h.isChange.lift_algebraMap ..⟩
variable [CharZero k] [FiniteDimensional k K]
theorem finite_etale_extension : Algebra.Etale k K := by
  have : Algebra.FormallyEtale k K := Algebra.FormallyEtale.of_isSeparable k K
  have : Algebra.FinitePresentation k K :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact {}
variable (h : Line.Change (algebraMap k K) L M)
  (B : Cover M)
public def restrict : Cover L := by
  letI := h.hom.toAlgebra
  letI := Algebra.compHom B h.hom
  have : IsScalarTower L.R M.R B := .of_algebraMap_eq fun _ => rfl
  have : Algebra.Etale k K := finite_etale_extension
  have hb : IsChange (algebraMap k L.R) (algebraMap K M.R) := isChange_base h
  have : Module.Finite L.R M.R := hb.finite
  have : Algebra.Etale L.R M.R := hb.etale
  have : Module.Finite L.R B := .trans M.R _
  have : Algebra.Etale L.R B := .comp _ M.R _
  exact Cover.ofRing L B
theorem restrict_algebraMap (a : k) :
    (algebraMap k (B.restrict h) a : B) = algebraMap K B (algebraMap k K a) := by
  change algebraMap M.R B (h.hom (algebraMap k L.R a)) = _
  rw [h.hom_base, ← IsScalarTower.algebraMap_apply]
theorem restrict_t : ((B.restrict h).t : B) = B.t :=
  congrArg (algebraMap M.R B) h.hom_t
variable {S : Type} [CommRing S] {ι : K →+* S}
public def restrictPt (p : B.Pt ι) : (B.restrict h).Pt (ι.comp (algebraMap k K)) :=
  ⟨p.toRingHom, fun r => by rw [restrict_algebraMap]; exact p.commutes _⟩
theorem restrictPt_apply (p : B.Pt ι) (b : B) : B.restrictPt h p b = p b := rfl
theorem z_restrictPt (p : B.Pt ι) :
    (B.restrict h).z (B.restrictPt h p) = B.z p :=
  congrArg p (B.restrict_t h)
theorem injective_restrictPt : Function.Injective (B.restrictPt h (ι := ι)) :=
  fun _ _ e => Sol.ext fun b => DFunLike.congr_fun e (show B.restrict h from b)
theorem continuous_restrictPt [TopologicalSpace S] :
    Continuous (B.restrictPt h (ι := ι)) :=
  (Sol.continuous_iff _).mpr fun _ => Sol.continuous_apply _
end Restrict
end OAI.NumberTheory.Transcendence.Curves.Cover
theorem _root_.OAI.NumberTheory.Transcendence.Curves.Line.ext_iff : ∀ {k : Type} [inst : Field.{0} k] {L M : OAI.NumberTheory.Transcendence.Curves.Line k}, Eq.{1} L M ↔ Eq.{1} L.d M.d := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.Curves.Line.ext; exact _h⟩
theorem _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ext_iff : ∀ {k K : Type} [inst : Field.{0} k] [inst_1 : Field.{0} K] {L : OAI.NumberTheory.Transcendence.Curves.Line k} {M : OAI.NumberTheory.Transcendence.Curves.Line K} {σ : RingHom.{0, 0} k K} {A : OAI.NumberTheory.Transcendence.Curves.Cover L} {B : OAI.NumberTheory.Transcendence.Curves.Cover M} {e f : OAI.NumberTheory.Transcendence.Curves.Cover.Change σ A B}, Eq.{1} e f ↔ ∀ (a : A.carrier), Eq.{1} (e a) (f a) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.Change.ext; exact _h⟩
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Cover.Splitting ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Module Polynomial
variable {R A S B K : Type} [CommRing R] [CommRing A] [CommRing S]
  [CommRing B] [Field K] [Algebra R A] [Algebra S B]
  {σ : R →+* S} {τ : R →+* K}
namespace IsChange
variable {f : A →+* B} (h : IsChange σ f)
theorem leftMulMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι R A) (a : A) :
    Algebra.leftMulMatrix (h.basis b) (f a) = (Algebra.leftMulMatrix b a).map σ := by
  ext i j
  rw [Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, h.basis_apply, ← map_mul,
    h.basis_repr, Algebra.leftMulMatrix_eq_repr_mul]
include h
variable [Module.Free R A] [Module.Finite R A]
theorem trace (a : A) : σ (Algebra.trace R A a) = Algebra.trace S B (f a) := by
  classical
  let b := Free.chooseBasis R A
  rw [Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace (h.basis b),
    h.leftMulMatrix]
  simp [Matrix.trace]
theorem charpoly [Module.Free S B] [Module.Finite S B] (a : A) :
    (Algebra.lmul R A a).charpoly.map σ = (Algebra.lmul S B (f a)).charpoly := by
  classical
  let b := Free.chooseBasis R A
  rw [← LinearMap.charpoly_toMatrix _ b,
    ← LinearMap.charpoly_toMatrix _ (h.basis b),
    ← Algebra.leftMulMatrix_apply, ← Algebra.leftMulMatrix_apply,
    h.leftMulMatrix, Matrix.charpoly_map]
end IsChange
namespace Sol
variable {I J : Type}
public def evalMap (x : I → Sol σ A) : A →+* (I → S) :=
  RingHom.pi fun i => (x i).toRingHom
@[simp] theorem evalMap_apply (x : I → Sol σ A) (a : A) (i : I) :
    evalMap x a i = x i a := rfl
public def IsSplitting (x : I → Sol σ A) : Prop := IsChange σ (evalMap x)
namespace IsSplitting
variable {x : I → Sol σ A} (h : IsSplitting x)
theorem isChange (h : IsSplitting x) : IsChange σ (evalMap x) := h
public def basis (b : Basis J R A) : Basis J S (I → S) := h.isChange.basis b
@[simp] theorem basis_apply (b : Basis J R A) (j : J) (i : I) :
    h.basis b j i = x i (b j) := by simp [basis]
theorem of_basis (b : Basis J R A) (c : Basis J S (I → S))
    (hc : ∀ j i, c j i = x i (b j)) : IsSplitting x :=
  IsChange.of_basis b c (by intro; ext; exact Sol.commutes ..) (fun j => funext fun i => (hc j i).symm)
include h in
theorem reindex (e : J ≃ I) : IsSplitting (fun j => x (e j)) := by
  have he := IsChange.ofEquiv (AlgEquiv.piCongrLeft' S (fun _ : I => S) e.symm)
  exact he.comp h.isChange
include h in
theorem injective [Nontrivial S] : Function.Injective x := by
  classical
  intro i j hij
  have H (b : I → S) : b i = b j := by
    induction b using h.isChange.induction with
    | smul => simp [hij]
    | add _ _ h₁ h₂ => simp [h₁,h₂]
  by_contra hne
  simpa [hne] using H (Pi.single j 1)
variable [Fintype I]
theorem leftMulMatrix_pi [DecidableEq I] (a : I → S) :
    Algebra.leftMulMatrix (Pi.basisFun S I) a = Matrix.diagonal a := by
  ext
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  simp [Pi.single_apply, Matrix.diagonal_apply]
theorem iff_isUnit_det [DecidableEq I] (b : Basis I R A) :
    IsSplitting x ↔ IsUnit (Matrix.of fun i j => x i (b j)).det := by
  let v : I → I → S := fun j i => x i (b j)
  let c := Pi.basisFun S I
  have hv : Matrix.of (fun i j => x i (b j)) = c.toMatrix v := by
    ext; simp [c, Basis.toMatrix_apply, v]
  rw [hv]
  change IsSplitting x ↔ IsUnit (c.det v)
  constructor
  · intro h'
    have : v = h'.basis b := by ext; simp [v]
    rw [this]
    exact c.isUnit_det _
  · intro h'
    obtain ⟨hl, hs⟩ := c.is_basis_iff_det.mpr h'
    exact of_basis b (.mk hl hs.ge) (by simp [v])
variable [Module.Free R A] [Module.Finite R A]
include h
theorem trace (a : A) : σ (Algebra.trace R A a) = ∑ i, x i a := by
  classical
  rw [h.isChange.trace, Algebra.trace_eq_matrix_trace (Pi.basisFun S I),
    leftMulMatrix_pi, Matrix.trace_diagonal]
  rfl
theorem charpoly (a : A) :
    (Algebra.lmul R A a).charpoly.map σ = ∏ i, (X - C (x i a)) := by
  classical
  rw [h.isChange.charpoly,
    ← LinearMap.charpoly_toMatrix _ (Pi.basisFun S I),
    ← Algebra.leftMulMatrix_apply, leftMulMatrix_pi, Matrix.charpoly_diagonal]
  rfl
theorem card [Nontrivial S] : Fintype.card I = finrank R A := by
  have : Nontrivial R := σ.domain_nontrivial
  simpa using finrank_eq_card_basis (h.basis (Module.finBasis R A))
theorem map [Nontrivial S] {T : Type} [CommRing T] (g : S →+* T) :
    IsSplitting (fun i => (x i).map g) := by
  classical
  have : Nontrivial R := σ.domain_nontrivial
  let b := (Module.finBasis R A).reindex (Fintype.equivFinOfCardEq h.card).symm
  rw [iff_isUnit_det b]
  have u := ((iff_isUnit_det b).mp h).map g
  rw [RingHom.map_det] at u
  exact u
end IsSplitting
theorem linearIndependent (b : Basis J R A) :
    LinearIndependent K (fun x : Sol τ A => (fun j => x (b j))) := by
  let := τ.toAlgebra
  change LinearIndependent K (fun x : Sol (algebraMap R K) A => (fun j => x (b j)))
  let f : (A →ₗ[R] K) →ₗ[K] J → K := ⟨⟨fun u j => u (b j), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hf : Function.Injective f := fun _ _ e => b.ext (congrFun e)
  exact ((linearIndependent_algHom_toLinearMap R A K).map' f
    (LinearMap.ker_eq_bot.mpr hf)).comp equivAlgHom equivAlgHom.injective
section Field
variable [Module.Free R A] [Module.Finite R A]
theorem finite (τ : R →+* K) : Finite (Sol τ A) :=
  (linearIndependent (Free.chooseBasis R A)).finite
theorem card_le (τ : R →+* K) [Fintype (Sol τ A)] :
    Fintype.card (Sol τ A) ≤ finrank R A := by
  have : Nontrivial R := τ.domain_nontrivial
  simpa using (linearIndependent (τ := τ) (Module.finBasis R A)).fintype_card_le_finrank
namespace IsSplitting
variable {x : I → Sol τ A} [Fintype I]
theorem of_injective (hi : Function.Injective x) (hc : Fintype.card I = finrank R A) :
    IsSplitting x := by
  classical
  have : Nontrivial R := τ.domain_nontrivial
  let b := (Module.finBasis R A).reindex (Fintype.equivFinOfCardEq hc).symm
  rw [iff_isUnit_det b, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit]
  exact (linearIndependent b).comp x hi
theorem bijective (h : IsSplitting x) : Function.Bijective x := by
  have : Finite (Sol τ A) := finite τ
  let := Fintype.ofFinite (Sol τ A)
  exact (Fintype.bijective_iff_injective_and_card x).mpr ⟨h.injective,
    le_antisymm (Fintype.card_le_of_injective x h.injective)
      (h.card.symm ▸ card_le τ)⟩
theorem card_sol (h : IsSplitting x) [Fintype (Sol τ A)] :
    Fintype.card (Sol τ A) = finrank R A :=
  (Fintype.card_congr (Equiv.ofBijective x h.bijective).symm).trans h.card
end IsSplitting
open TensorProduct
theorem card_of_finiteSplit [Algebra R K] [Algebra.IsFiniteSplit K (K ⊗[R] A)]
    [Fintype (Sol (algebraMap R K) A)] :
    Fintype.card (Sol (algebraMap R K) A) = finrank R A := by
  obtain ⟨n,⟨e⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun K (K ⊗[R] A)
  have h := (IsChange.ofEquiv e).comp (IsChange.tensor R K A)
  let f := e.toAlgHom.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  let x (i : Fin n) : Sol (algebraMap R K) A :=
    ⟨(Pi.evalRingHom (fun _ => K) i).comp f, fun r => congrFun (h.commutes r) i⟩
  have : IsSplitting x := h
  exact this.card_sol
variable [Algebra.Etale R A] [IsAlgClosed K]
theorem card (τ : R →+* K) [Fintype (Sol τ A)] :
    Fintype.card (Sol τ A) = finrank R A := by
  let := τ.toAlgebra
  change Fintype.card (Sol (algebraMap R K) A) = _
  exact card_of_finiteSplit
theorem isSplitting (τ : R →+* K) : IsSplitting (fun x : Sol τ A => x) := by
  have : Finite (Sol τ A) := finite τ
  let := Fintype.ofFinite (Sol τ A)
  exact .of_injective (fun _ _ h => h) (card τ)
theorem exists_isSplitting [Fintype I] (b : Basis I R A) (τ : R →+* K) :
    ∃ x : I → Sol τ A, IsSplitting x := by
  have : Nontrivial R := τ.domain_nontrivial
  have : Finite (Sol τ A) := finite τ
  let := Fintype.ofFinite (Sol τ A)
  exact ⟨_, (isSplitting τ).reindex (Fintype.equivOfCardEq
    (by rw [card τ, finrank_eq_card_basis b]))⟩
end Field
end Sol
open scoped Matrix
variable {I J : Type}
theorem Sol.IsSplitting.discr [Fintype I] [DecidableEq I]
    [Module.Free R A] [Module.Finite R A]
    {x : I → Sol σ A} (h : Sol.IsSplitting x) (v : I → A) :
    σ (Algebra.discr R v) = (Matrix.of fun i j => x i (v j)).det ^ 2 := by
  rw [Algebra.discr_def, RingHom.map_det, sq]
  let M := Matrix.of fun i j => x i (v j)
  have : σ.mapMatrix (Algebra.traceMatrix R v) = Mᵀ * M := by
    ext i j
    change σ (Algebra.traceMatrix R v i j) = _
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, h.trace, Matrix.mul_apply, M]
  rw [this, Matrix.det_mul, Matrix.det_transpose]
namespace EtaleTrace
theorem isUnit_of_map_ne_zero (r : R)
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (τ : R →+* K), τ r ≠ 0) :
    IsUnit r := by
  by_contra hn
  obtain ⟨m,hm,le⟩ :=
    Ideal.exists_le_maximal (Ideal.span {r}) (mt Ideal.span_singleton_eq_top.mp hn)
  let := Ideal.Quotient.field m
  let K := AlgebraicClosure (R ⧸ m)
  apply h K ((algebraMap (R ⧸ m) K).comp (Ideal.Quotient.mk m))
  have : Ideal.Quotient.mk m r = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (le (Ideal.subset_span rfl))
  simp [this]
theorem isUnit_discr [Algebra.Etale R A] [Fintype I] [DecidableEq I] (b : Basis I R A) :
    IsUnit (Algebra.discr R b) := by
  have := Module.Finite.of_basis b
  have := Module.Free.of_basis b
  refine isUnit_of_map_ne_zero _ fun K _ _ τ => ?_
  obtain ⟨x,h⟩ := Sol.exists_isSplitting b τ
  rw [h.discr]
  exact ((Sol.IsSplitting.iff_isUnit_det b).mp h).pow 2 |>.ne_zero
public def Dual (b c : Basis I R A) : Prop :=
  ∀ a i, Algebra.trace R A (a * c i) = b.repr a i
theorem dual_iff [DecidableEq I] (b c : Basis I R A) :
    Dual b c ↔ ∀ i j, Algebra.trace R A (b i * c j) = if i = j then 1 else 0 := by
  constructor
  · intro h i j; rw [h (b i) j, Basis.repr_self, Finsupp.single_apply]
  · intro h a i
    have H : Algebra.traceForm R A (c i) = b.coord i := by
      refine b.ext fun j => ?_
      rw [Algebra.traceForm_apply, mul_comm, h]
      simp [Finsupp.single_apply]
    rw [mul_comm, ← Algebra.traceForm_apply, H]
    rfl
theorem exists_dual_of_discr [Fintype I] [DecidableEq I]
    (b : Basis I R A) (h : IsUnit (Algebra.discr R b)) :
    ∃ c : Basis I R A, Dual b c := by
  have hM : IsUnit (LinearMap.toMatrix b b.dualBasis (Algebra.traceForm R A)).det := by
    have eq : LinearMap.toMatrix b b.dualBasis (Algebra.traceForm R A) =
        Algebra.traceMatrix R b := by
      ext i j
      rw [LinearMap.toMatrix_apply, Algebra.traceMatrix_apply]
      simp [Algebra.traceForm_apply, mul_comm]
    rw [eq, ← Algebra.discr_def]
    exact h
  let e := LinearEquiv.ofIsUnitDet hM
  refine ⟨b.dualBasis.map e.symm, fun a i => ?_⟩
  rw [mul_comm, ← Algebra.traceForm_apply, Basis.map_apply]
  change e _ a = _
  rw [LinearEquiv.apply_symm_apply]
  simp
theorem exists_dual [Finite I] [Algebra.Etale R A] (b : Basis I R A) :
    ∃ c : Basis I R A, Dual b c := by
  classical
  let := Fintype.ofFinite I
  exact exists_dual_of_discr b (isUnit_discr b)
public def dual [Finite I] [Algebra.Etale R A] (b : Basis I R A) : Basis I R A :=
  (exists_dual b).choose
theorem dual_spec [Finite I] [Algebra.Etale R A] (b : Basis I R A) :
    Dual b (dual b) :=
  (exists_dual b).choose_spec
namespace Dual
variable {b c : Basis I R A} (d : Dual b c)
include d
theorem symm : Dual c b := by
  classical
  rw [dual_iff] at *
  intro i j
  rw [mul_comm, d, eq_comm (a := j)]
theorem trace (a : A) (i : I) : Algebra.trace R A (a * c i) = b.repr a i := d _ _
theorem ext {a a' : A} (h : ∀ y, Algebra.trace R A (a * y) = Algebra.trace R A (a' * y)) :
    a = a' :=
  b.repr.injective <| Finsupp.ext fun i => by rw [← d.trace, ← d.trace]; exact h _
theorem unique {c' : Basis I R A} (d' : Dual b c') : c = c' := by
  ext i
  exact d.ext fun y => by rw [mul_comm, d.trace, mul_comm, d'.trace]
theorem transpose (a : A) (i j : I) :
    b.repr (a * b i) j = c.repr (a * c j) i := by
  rw [← d.trace, ← d.symm.trace, mul_right_comm]
theorem change {f : A →+* B} (h : IsChange σ f) [Finite I] :
    Dual (h.basis b) (h.basis c) := by
  classical
  have := Module.Finite.of_basis b
  have := Module.Free.of_basis b
  rw [dual_iff] at *
  intro i j
  rw [h.basis_apply, h.basis_apply, ← map_mul, ← h.trace, d]
  split <;> simp
variable [Fintype I]
theorem sum_mul : ∑ i, b i * c i = 1 := by
  classical
  refine d.ext fun y => ?_
  rw [one_mul]
  conv_lhs =>
    rw [Finset.sum_mul, map_sum]
    arg 2; ext i
    rw [mul_comm, ← mul_assoc, d.trace]
  rw [Algebra.trace_eq_matrix_trace b y]
  simp [Matrix.trace, Algebra.leftMulMatrix_eq_repr_mul]
theorem casimir {V : Type} [AddCommMonoid V] [Module R V]
    (f : A →ₗ[R] A →ₗ[R] V) (a : A) :
    ∑ i, f (a * b i) (c i) = ∑ i, f (b i) (a * c i) := by
  conv_lhs =>
    arg 2; ext i
    rw [← b.sum_repr (a * b i)]
  conv_rhs =>
    arg 2; ext i
    rw [← c.sum_repr (a * c i)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, d.transpose]
  rw [Finset.sum_comm]
open KaehlerDifferential
theorem D_zero (a : A) : D R A a = 0 := by
  let f : A →ₗ[R] A →ₗ[R] Ω[A⁄R] := LinearMap.mk₂ R (fun x y => x • D R A y)
    (fun _ _ _ => add_smul ..)
    (fun _ _ _ => smul_assoc ..)
    (fun _ _ _ => by simp [smul_add])
    (fun _ _ _ => by rw [Derivation.map_smul, smul_comm])
  have e : ∑ i, (a * b i) • D R A (c i) = ∑ i, b i • D R A (a * c i) :=
    d.casimir f a
  simp only [Derivation.leibniz, smul_add, Finset.sum_add_distrib, ← mul_smul,
    mul_comm (b _) a, ← Finset.sum_smul, d.sum_mul, one_smul] at e
  exact (add_eq_left.mp e.symm)
theorem unramified : Algebra.FormallyUnramified R A := by
  rw [Algebra.formallyUnramified_iff]
  have H (x : Ω[A⁄R]) : x = 0 := by
    have : Submodule.span A (Set.range (D R A)) ≤ ⊥ := by
      rw [Submodule.span_le]
      rintro _ ⟨a,rfl⟩
      exact d.D_zero a
    rw [span_range_derivation] at this
    exact this (Submodule.mem_top (x := x))
  exact ⟨fun x y => (H x).trans (H y).symm⟩
theorem etale : Algebra.Etale R A := by
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  have := d.unramified
  have : Module.FinitePresentation R A := Module.finitePresentation_of_projective _ _
  have := Algebra.FinitePresentation.of_finitePresentation (R := R) (S := A)
  exact .of_formallyUnramified_of_flat
theorem eq_mul (x y : Sol σ A) (a : A) :
    (∑ i, x (b i) * y (c i)) * x a = (∑ i, x (b i) * y (c i)) * y a := by
  let := σ.toAlgebra
  let f : A →ₗ[R] A →ₗ[R] S := LinearMap.mk₂ R (fun a b => x a * y b)
    (fun _ _ _ => by simp [add_mul])
    (fun _ _ _ => by rw [Sol.map_smul, mul_assoc, Algebra.smul_def]; rfl)
    (fun _ _ _ => by simp [mul_add])
    (fun _ _ _ => by rw [Sol.map_smul, mul_left_comm, Algebra.smul_def]; rfl)
  have e : ∑ i, x (a * b i) * y (c i) = ∑ i, x (b i) * y (a * c i) := d.casimir f a
  simpa only [Finset.sum_mul, Finset.mul_sum, map_mul, mul_assoc, mul_comm, mul_left_comm] using e
theorem dot_self (x : Sol σ A) : ∑ i, x (b i) * x (c i) = 1 := by
  simp only [← map_mul, ← map_sum, d.sum_mul, map_one]
theorem idempotent (x y : Sol σ A) : IsIdempotentElem (∑ i, x (b i) * y (c i)) := by
  unfold IsIdempotentElem
  conv_lhs =>
    rw [Finset.mul_sum]
    arg 2; ext i
    rw [← mul_assoc, d.eq_mul x y (b i), mul_assoc]
  rw [← Finset.mul_sum, d.dot_self, mul_one]
theorem dot_zero [IsDomain S] {x y : Sol σ A} (h : x ≠ y) :
    ∑ i, x (b i) * y (c i) = 0 :=
  by_contra fun hn => h (Sol.ext fun a => mul_left_cancel₀ hn (d.eq_mul x y a))
end Dual
theorem etale_iff_discr [Fintype I] [DecidableEq I] (b : Basis I R A) :
    Algebra.Etale R A ↔ IsUnit (Algebra.discr R b) := by
  constructor
  · intro h
    exact isUnit_discr b
  · intro h
    obtain ⟨_,hd⟩ := exists_dual_of_discr b h
    exact hd.etale
end EtaleTrace
namespace Sol.IsSplitting
variable [Fintype I] {x : I → Sol σ A} (h : Sol.IsSplitting x)
  {b c : Basis J R A} (d : EtaleTrace.Dual b c)
include h d
theorem repr (v : I → S) (j : J) [Finite J] :
    (h.basis b).repr v j = ∑ i, v i * x i (c j) := by
  classical
  rw [basis,
    ← (d.change h.isChange).trace, Algebra.trace_eq_matrix_trace (Pi.basisFun S I),
    leftMulMatrix_pi, Matrix.trace_diagonal]
  simp [Pi.mul_apply, evalMap_apply]
theorem coord [DecidableEq J] [Finite J] (j j' : J) :
    ∑ i, x i (b j) * x i (c j') = if j = j' then 1 else 0 := by
  simp only [← h.basis_apply b]
  rw [← h.repr d, Basis.repr_self, Finsupp.single_apply]
theorem dot [DecidableEq I] [Fintype J] (i i' : I) :
    ∑ j, x i (b j) * x i' (c j) = if i = i' then 1 else 0 := by
  have e := congrFun ((h.basis b).sum_repr (Pi.single i' 1)) i
  simp [Finset.sum_apply, h.repr d, Pi.single_apply] at e
  simpa only [mul_comm] using e
theorem matrix_mul [DecidableEq I] [Fintype J] :
    (Matrix.of fun i j => x i (b j)) * (Matrix.of fun j i => x i (c j)) = 1 := by
  ext i i'
  simp [Matrix.mul_apply, h.dot d, Matrix.one_apply]
theorem mul_matrix [DecidableEq J] [Finite J] :
    (Matrix.of fun j i => x i (c j)) * (Matrix.of fun i j => x i (b j)) = 1 := by
  ext j j'
  simp [Matrix.mul_apply, h.coord d.symm, Matrix.one_apply]
end Sol.IsSplitting
variable [Module.Free R A] [Module.Finite R A]
theorem IsChange.norm {f : A →+* B} (h : IsChange σ f) (a : A) :
    σ (Algebra.norm R a) = Algebra.norm S (f a) := by
  classical
  let b := Free.chooseBasis R A
  rw [Algebra.norm_eq_matrix_det b, Algebra.norm_eq_matrix_det (h.basis b),
    h.leftMulMatrix, RingHom.map_det]
  rfl
namespace Sol.IsSplitting
variable {x : I → Sol σ A} (h : Sol.IsSplitting x)
include h
theorem norm [Fintype I] (a : A) : σ (Algebra.norm R a) = ∏ i, x i a := by
  classical
  rw [h.isChange.norm, Algebra.norm_eq_matrix_det (Pi.basisFun S I),
    leftMulMatrix_pi, Matrix.det_diagonal]
  rfl
theorem idempotent_zero [IsDomain R] [Nontrivial S] {a : A}
    (ha : IsIdempotentElem a) (hx : ∀ i, x i a = 0) : a = 0 := by
  have hn : σ (Algebra.norm R (1 - a)) = 1 := by
    have : evalMap x (1 - a) = 1 := by ext; rw [evalMap_apply]; simp [hx]
    rw [h.isChange.norm, this, map_one]
  have hn' : Algebra.norm R (1 - a) ≠ 0 :=
    fun e => zero_ne_one (by rwa [e, map_zero] at hn)
  rw [Algebra.norm_apply, ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot,
    not_ne_iff, LinearMap.ker_eq_bot] at hn'
  apply hn'
  change (1 - a)*a = (1 - a)*0
  simp [sub_mul, ha.eq]
end Sol.IsSplitting
end OAI.NumberTheory.Transcendence
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open Module Polynomial
variable {k K : Type} [Field k] [Field K] {L : Line k} (A : Cover L)
  {S : Type} [CommRing S] {ι : k →+* S} {z : S}
  {I J : Type}
public def charpoly (a : A) : L.R[X] := (Algebra.lmul L.R A a).charpoly
public def traceDual (b : Basis J L.R A) : Basis J L.R A :=
  letI := Module.Finite.finite_basis b
  EtaleTrace.dual b
theorem dual (b : Basis J L.R A) : EtaleTrace.Dual b (A.traceDual b) :=
  letI := Module.Finite.finite_basis b
  EtaleTrace.dual_spec b
theorem trace_traceDual (b : Basis J L.R A) (a : A) (i : J) :
    Algebra.trace L.R A (a * A.traceDual b i) = b.repr a i :=
  A.dual b a i
theorem fiber_algebraMap (p : A.Fiber ι z) (hz : IsUnit (L.d.eval₂ ι z)) (r : L.R) :
    p.val (algebraMap L.R A r) = L.eval ι z hz r :=
  (A.fiberEquiv _ hz p).commutes _
public structure IsSplitting (x : I → A.Fiber ι z) : Prop where
  good : IsUnit (L.d.eval₂ ι z)
  sol : Sol.IsSplitting (fun i => A.fiberEquiv z good (x i))
variable {A}
namespace IsSplitting
variable {x : I → A.Fiber ι z} (h : A.IsSplitting x)
public def basis (b : Basis J L.R A) : Basis J S (I → S) := h.sol.basis b
@[simp] theorem basis_apply (b : Basis J L.R A) (j : J) (i : I) :
    h.basis b j i = (x i).val (b j) := h.sol.basis_apply ..
theorem of_basis (hz : IsUnit (L.d.eval₂ ι z))
    (b : Basis J L.R A) (c : Basis J S (I → S))
    (hc : ∀ j i, c j i = (x i).val (b j)) : A.IsSplitting x :=
  ⟨hz,.of_basis b c hc⟩
theorem iff_isUnit_det [Fintype I] [DecidableEq I] (b : Basis I L.R A)
    (hz : IsUnit (L.d.eval₂ ι z)) :
    A.IsSplitting x ↔ IsUnit (Matrix.of fun i j => (x i).val (b j)).det :=
  ⟨fun h => (Sol.IsSplitting.iff_isUnit_det b).mp h.sol,
    fun hm => ⟨hz,(Sol.IsSplitting.iff_isUnit_det b).mpr hm⟩⟩
include h
theorem reindex (e : J ≃ I) : A.IsSplitting (fun j => x (e j)) :=
  ⟨h.good,h.sol.reindex e⟩
theorem injective [Nontrivial S] : Function.Injective x :=
  fun _ _ e => h.sol.injective (congrArg _ e)
theorem idempotent_zero [Nontrivial S] {a : A}
    (ha : IsIdempotentElem a) (hx : ∀ i, (x i).val a = 0) : a = 0 :=
  h.sol.idempotent_zero ha hx
variable [Fintype I]
theorem card [Nontrivial S] : Fintype.card I = A.deg := h.sol.card
theorem trace (a : A) :
    L.eval ι z h.good (Algebra.trace L.R A a) = ∑ i, (x i).val a :=
  h.sol.trace a
theorem charpoly (a : A) :
    (A.charpoly a).map (L.eval ι z h.good).toRingHom = ∏ i, (X - C ((x i).val a)) :=
  h.sol.charpoly a
theorem norm (a : A) :
    L.eval ι z h.good (Algebra.norm L.R a) = ∏ i, (x i).val a :=
  h.sol.norm a
theorem basis_repr (b : Basis J L.R A) (v : I → S) (j : J) :
    (h.basis b).repr v j = ∑ i, v i * (x i).val (A.traceDual b j) :=
  letI := Module.Finite.finite_basis b
  h.sol.repr (A.dual b) _ _
theorem coord [DecidableEq J] (b : Basis J L.R A) (j j' : J) :
    ∑ i, (x i).val (b j) * (x i).val (A.traceDual b j') =
      if j = j' then 1 else 0 :=
  letI := Module.Finite.finite_basis b
  h.sol.coord (A.dual b) _ _
theorem dot [DecidableEq I] [Fintype J] (b : Basis J L.R A) (i i' : I) :
    ∑ j, (x i).val (b j) * (x i').val (A.traceDual b j) =
      if i = i' then 1 else 0 :=
  h.sol.dot (A.dual b) i i'
theorem matrix_mul [DecidableEq I] [Fintype J] (b : Basis J L.R A) :
    (Matrix.of fun i j => (x i).val (b j)) * (Matrix.of fun j i => (x i).val (A.traceDual b j)) = 1 :=
  h.sol.matrix_mul (A.dual b)
theorem mul_matrix [DecidableEq J] (b : Basis J L.R A) :
    (Matrix.of fun j i => (x i).val (A.traceDual b j)) * (Matrix.of fun i j => (x i).val (b j)) = 1 :=
  letI := Module.Finite.finite_basis b
  h.sol.mul_matrix (A.dual b)
theorem map [Nontrivial S] {T : Type} [CommRing T] {ι' : k →+* T} {w : T}
    (g : S →+* T) (y : I → A.Fiber ι' w)
    (hw : IsUnit (L.d.eval₂ ι' w))
    (hy : ∀ i a, (y i).val a = g ((x i).val a)) : A.IsSplitting y := by
  let h' := h.sol.map g
  exact of_basis hw A.basis (h'.basis A.basis) fun j i => by
    rw [hy]
    exact h'.basis_apply _ _ _
end IsSplitting
section Field
variable (A) (τ : k →+* K) (z : K)
theorem finite_fiber : Finite (A.Fiber τ z) := by
  cases isEmpty_or_nonempty (A.Fiber τ z) with
  | inl => infer_instance
  | inr h =>
    obtain ⟨⟨p,rfl⟩⟩ := h
    let e := A.fiberEquiv _ (A.eval_isUnit p)
    exact @Finite.of_equiv _ _ (Sol.finite _) e.symm
public instance : Fintype (A.Fiber τ z) :=
  letI := A.finite_fiber τ z
  Fintype.ofFinite _
theorem card_fiber_le : Fintype.card (A.Fiber τ z) ≤ A.deg := by
  cases isEmpty_or_nonempty (A.Fiber τ z) with
  | inl => simp
  | inr h =>
    obtain ⟨⟨p,rfl⟩⟩ := h
    let e := A.fiberEquiv _ (A.eval_isUnit p)
    let := Fintype.ofEquiv _ e
    rw [Fintype.card_congr e]
    exact Sol.card_le _
variable {A τ z}
theorem IsSplitting.of_injective [Fintype I] {x : I → A.Fiber τ z}
    (hz : L.d.eval₂ τ z ≠ 0)
    (hi : Function.Injective x) (hc : Fintype.card I = A.deg) :
    A.IsSplitting x :=
  ⟨hz.isUnit, .of_injective ((A.fiberEquiv z hz.isUnit).injective.comp hi) hc⟩
theorem IsSplitting.bijective [Fintype I] {x : I → A.Fiber τ z}
    (h : A.IsSplitting x) : Function.Bijective x := by
  refine (Fintype.bijective_iff_injective_and_card x).mpr ⟨h.injective,
    le_antisymm (Fintype.card_le_of_injective x h.injective) ?_⟩
  rw [h.card]; exact A.card_fiber_le ..
theorem isSplitting_of_card (hz : L.d.eval₂ τ z ≠ 0)
    (hc : Fintype.card (A.Fiber τ z) = A.deg) :
    A.IsSplitting (fun p : A.Fiber τ z => p) :=
  .of_injective hz (fun _ _ h => h) hc
variable (A) [IsAlgClosed K]
theorem card_fiber (hz : L.d.eval₂ τ z ≠ 0) : Fintype.card (A.Fiber τ z) = A.deg := by
  let e := A.fiberEquiv _ hz.isUnit
  let := Fintype.ofEquiv _ e
  rw [Fintype.card_congr e]
  exact Sol.card _
theorem isSplitting (hz : L.d.eval₂ τ z ≠ 0) : A.IsSplitting (fun p : A.Fiber τ z => p) :=
  isSplitting_of_card hz (A.card_fiber hz)
end Field
namespace Change
variable {σ : k →+* K} {M : Line K} {B : Cover M} (e : Change σ A B)
theorem charpoly (a : A) :
    B.charpoly (e a) = (A.charpoly a).map e.line.hom :=
  (e.isChangeR.charpoly a).symm
theorem trace (a : A) :
    Algebra.trace M.R B (e a) = e.line.hom (Algebra.trace L.R A a) :=
  (e.isChangeR.trace a).symm
theorem traceDual (b : Basis J L.R A) :
    B.traceDual (e.basis b) = e.basis (A.traceDual b) :=
  letI := Module.Finite.finite_basis b
  (B.dual _).unique ((A.dual b).change e.isChangeR)
theorem isSplitting_iff {τ : K →+* S} (x : I → B.Fiber τ z) :
    A.IsSplitting (fun i => e.fiber τ z (x i)) ↔ B.IsSplitting x := by
  constructor
  · intro h
    refine .of_basis (by rw [e.line.eval₂_d]; exact h.good)
      (e.basis A.basis) (h.basis A.basis) (by simp)
  · intro h
    refine .of_basis (by rw [← e.line.eval₂_d]; exact h.good)
      A.basis (h.basis (e.basis A.basis)) (by simp)
end Change
variable (A)
theorem monic_charpoly (a : A) : (A.charpoly a).Monic :=
  LinearMap.charpoly_monic _
theorem aeval_charpoly (a : A) : aeval a (A.charpoly a) = 0 := by
  have h : Algebra.lmul L.R A (aeval a (A.charpoly a)) = 0 := by
    rw [← aeval_algHom_apply]
    exact LinearMap.aeval_self_charpoly _
  simpa using DFunLike.congr_fun h 1
@[simp] theorem natDegree_charpoly (a : A) : (A.charpoly a).natDegree = A.deg :=
  LinearMap.charpoly_natDegree _
theorem eval₂_charpoly (p : A.Pt ι) (a : A) :
    (A.charpoly a).eval₂ (A.res p).toRingHom (p a) = 0 := by
  have := congrArg p.toRingHom (A.aeval_charpoly a)
  rw [aeval_def, hom_eval₂, map_zero] at this
  exact this
end OAI.NumberTheory.Transcendence.Curves.Cover
namespace OAI.NumberTheory.Transcendence.Curves
open Polynomial
variable {k K : Type} [Field k] [Field K]
  {L : Line k} {U : Set K}
theorem Line.zero_of_eval (L : Line k) (τ : k →+* K) {a : L.R}
    (hU : U.Infinite)
    (h : ∀ z ∈ U, ∀ hz, L.eval τ z hz a = 0) : a = 0 := by
  obtain ⟨n,f,hf⟩ := IsLocalization.Away.surj L.d a
  have H : (f * L.d).map τ = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply hU.mono
    intro z hz
    rw [Set.mem_ofPred, IsRoot, eval_map, eval₂_mul]
    by_cases he : L.d.eval₂ τ z = 0
    · rw [he, mul_zero]
    have u := congrArg (L.eval τ z (Ne.isUnit he)) hf
    rw [map_mul, h z hz, zero_mul, L.sol_poly, L.eval_t] at u
    rw [← u, zero_mul]
  have : f = 0 := by simpa [L.ne] using H
  rw [this, map_zero] at hf
  exact (mul_eq_zero.mp hf).resolve_right (L.d_unit.pow _).ne_zero
namespace Cover
variable (A : Cover L) (τ : k →+* K) [IsAlgClosed K]
theorem eq_of_eval (hU : U.Infinite) {a b : A}
    (h : ∀ p : A.Pt τ, A.z p ∈ U → p a = p b) : a = b := by
  refine (A.dual A.basis).ext fun y => sub_eq_zero.mp
    (L.zero_of_eval τ hU (fun z hz hu => ?_))
  rw [map_sub, (A.isSplitting hu.ne_zero).trace, (A.isSplitting hu.ne_zero).trace,
    sub_eq_zero]
  exact Finset.sum_congr rfl fun p _ => by
    rw [map_mul, map_mul, h p.val (p.property.symm ▸ hz)]
theorem pt_ext {a b : A} (h : ∀ p : A.Pt τ, p a = p b) : a = b :=
  A.eq_of_eval τ Set.infinite_univ (fun p _ => h p)
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Cover.RET ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover
variable {k : Type} [Field k] {L : Line k}
public def proj (A : Cover L) (ι : k →+* ℂ) (p : A.Pt ι) : U (L.poles ι) :=
  ⟨A.z p, A.z_notMem_poles p⟩
section
variable (A : Cover L) (ι : k →+* ℂ)
@[simp] theorem coe_proj (p : A.Pt ι) : (A.proj ι p : ℂ) = A.z p := rfl
theorem continuous_proj : Continuous (A.proj ι) :=
  Continuous.subtype_mk (A.continuous_z ι) _
public def projFiber (x : U (L.poles ι)) :
    (A.proj ι ⁻¹' {x}) ≃ A.Fiber ι x.val :=
  Equiv.subtypeEquiv (Equiv.refl _) fun _ => Subtype.ext_iff
theorem finite_fiber_proj (x : U (L.poles ι)) :
    (A.proj ι ⁻¹' {x}).Finite :=
  Set.finite_coe_iff.mp (Finite.of_equiv _ (A.projFiber ι x).symm)
theorem card_fiber_proj (x : U (L.poles ι)) :
    Nat.card (A.proj ι ⁻¹' {x}) = A.deg := by
  rw [Nat.card_congr (A.projFiber ι x), Nat.card_eq_fintype_card]
  exact A.card_fiber (mt (L.mem_poles ..).mpr x.property)
theorem surjective_proj (h : 0 < A.deg) : Function.Surjective (A.proj ι) := by
  intro x
  rw [← A.card_fiber_proj ι x] at h
  exact Set.nonempty_coe_sort.mp (Nat.card_pos_iff.mp h).1
variable {A ι}
variable {B : Cover L}
@[simp] theorem proj_pull (f : A →ₐ[L.R] B) (p : B.Pt ι) :
    A.proj ι (pull f p) = B.proj ι p :=
  Subtype.ext (z_pull f p)
theorem pull_injective (ι : k →+* ℂ) :
    Function.Injective (fun f : A →ₐ[L.R] B => pull f (ι := ι)) := by
  intro f g e
  exact DFunLike.ext _ _ fun a => B.pt_ext ι fun p =>
    DFunLike.congr_fun (congrFun e p) a
end
public class Clopen : Prop where
  exists_idempotent {k : Type} [Field k] [IsAlgClosed k] {L : Line k}
    (A : Cover L) (ι : k →+* ℂ) (S : Set (A.Pt ι)) (h : IsClopen S) :
    ∃ a : A, IsIdempotentElem a ∧ ∀ p : A.Pt ι, p a = 1 ↔ p ∈ S
public class RET : Prop where
  full {k : Type} [Field k] [IsAlgClosed k] {L : Line k} {A B : Cover L}
    {ι : k →+* ℂ}
    (g : B.Pt ι → A.Pt ι) (hc : Continuous g) (hg : ∀ p, A.z (g p) = B.z p) :
    ∃! f : A →ₐ[L.R] B, pull f = g
  ess_surj_finite {k : Type} [Field k] [Algebra k ℂ]
    (L : Line k) {X : Type} [TopologicalSpace X]
    (p : X → U (L.poles (algebraMap k ℂ))) (hp : IsCoveringMap p)
    (hf : ∀ y, (p ⁻¹' {y}).Finite) :
    ∃ K : IntermediateField k ℂ, FiniteDimensional k K ∧
    ∃ A : Cover (L.map (algebraMap k K)), ∃ e : X ≃ₜ A.Pt (algebraMap K ℂ),
      ∀ x, A.z (e x) = p x
namespace RET
variable [RET]
theorem ess_surj [IsAlgClosed k]
    (L : Line k) (ι : k →+* ℂ) {X : Type} [TopologicalSpace X]
    (p : X → U (L.poles ι)) (hp : IsCoveringMap p)
    (hf : ∀ y, (p ⁻¹' {y}).Finite) :
    ∃ A : Cover L, ∃ e : X ≃ₜ A.Pt ι, ∀ x, A.proj ι (e x) = p x := by
  let := ι.toAlgebra
  obtain ⟨K,hK,A,e,he⟩ := ess_surj_finite L p hp hf
  let f : K →ₐ[k] k := IsAlgClosed.lift
  have hι : ι.comp f.toRingHom = algebraMap K ℂ := by
    apply DFunLike.ext
    intro x
    have : algebraMap k K (f x) = x := f.injective (f.commutes _)
    exact congrArg (algebraMap K ℂ) this
  have hL : Line.Change f.toRingHom (L.map (algebraMap k K)) L :=
    ⟨by simp [Line.map, Polynomial.map_map]⟩
  exact ⟨_, e.trans ((A.changeTo hL).homeo hι).symm,
    fun x => Subtype.ext (((A.changeTo hL).z_homeo_symm hι _).trans (he x))⟩
theorem cofinal
    (L : Line k) (ι : k →+* ℂ) {X : Type} [TopologicalSpace X]
    (p : X → U (L.poles ι)) (hp : IsCoveringMap p)
    (hf : ∀ y, (p ⁻¹' {y}).Finite) :
    ∃ A : Cover L, ∃ f : X → A.Pt ι, Continuous f ∧ Function.Injective f ∧
      ∀ x, A.proj ι (f x) = p x := by
  let := ι.toAlgebra
  obtain ⟨K,hK,A,e,he⟩ := ess_surj_finite L p hp hf
  have : CharZero k := ι.charZero
  let hL := L.change (algebraMap k K)
  exact ⟨A.restrict hL, A.restrictPt hL (ι := algebraMap K ℂ) ∘ e,
    (A.continuous_restrictPt hL).comp e.continuous,
    (A.injective_restrictPt hL).comp e.injective,
    fun x => Subtype.ext ((A.z_restrictPt hL _).trans (he x))⟩
end RET
section
variable {A B C : Cover L} {ι : k →+* ℂ}
private theorem pull_id (p : A.Pt ι) : pull (AlgHom.id L.R A) p = p := rfl
private theorem pull_comp (f : B →ₐ[L.R] C) (g : A →ₐ[L.R] B) (p : C.Pt ι) :
    pull (f.comp g) p = pull g (pull f p) := rfl
theorem exists_equiv_of_full (e : B.Pt ι ≃ₜ A.Pt ι)
    (hz : ∀ p, A.z (e p) = B.z p)
    (full : ∀ {A B : Cover L} (g : B.Pt ι → A.Pt ι), Continuous g →
      (∀ p, A.z (g p) = B.z p) → ∃ f : A →ₐ[L.R] B, pull f = g) :
    ∃ f : A ≃ₐ[L.R] B, pull f.toAlgHom = e := by
  obtain ⟨f,hf⟩ := full e e.continuous hz
  obtain ⟨g,hg⟩ := full e.symm e.symm.continuous (fun p => by rw [← hz, e.apply_symm_apply])
  exact ⟨AlgEquiv.ofAlgHom f g
    (pull_injective ι (by funext p; simp [pull_comp,pull_id,hg,hf]))
    (pull_injective ι (by funext p; simp [pull_comp,pull_id,hg,hf])), hf⟩
theorem RET.exists_equiv [RET] [IsAlgClosed k] (e : B.Pt ι ≃ₜ A.Pt ι)
    (hz : ∀ p, A.z (e p) = B.z p) : ∃ f : A ≃ₐ[L.R] B, pull f.toAlgHom = e :=
  exists_equiv_of_full e hz fun g hc hg => (RET.full g hc hg).exists
end
end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Analytic.Plots ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Analytic
open Set Topology Filter
open scoped ContDiff
public abbrev Cn (n : ℕ) := Fin n → ℂ
public inductive Reg where
| smooth
| hol
deriving DecidableEq
namespace Reg
public instance : PartialOrder Reg where
  le i j := i = smooth ∨ j = hol
  le_refl i := by cases i <;> simp
  le_trans i j k := by cases i <;> cases j <;> cases k <;> simp
  le_antisymm i j := by cases i <;> cases j <;> simp
@[simp] lemma smooth_le (k : Reg) : smooth ≤ k := .inl rfl
@[simp] lemma le_hol (k : Reg) : k ≤ hol := .inr rfl
@[simp] lemma not_hol_le_smooth : ¬ hol ≤ smooth := by rintro (h|h) <;> cases h
@[simp] lemma le_smooth {k : Reg} : k ≤ smooth ↔ k = smooth :=
  ⟨(·.antisymm (smooth_le k)), le_of_eq⟩
@[simp] lemma hol_le {k : Reg} : hol ≤ k ↔ k = hol :=
  ⟨(le_hol k).antisymm, fun h => le_of_eq h.symm⟩
end Reg
variable {k l : Reg}
public def SmoothNear {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] (f : E → F) (x : E) : Prop :=
  ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y
namespace SmoothNear
variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  {f f' : E → F} {g : F → G} {x : E}
protected lemma contDiffAt (h : SmoothNear f x) : ContDiffAt ℝ ∞ f x :=
  mem_of_mem_nhds h
protected lemma eventually (h : SmoothNear f x) : ∀ᶠ y in 𝓝 x, SmoothNear f y :=
  eventually_eventually_nhds.mpr h
protected lemma continuousAt (h : SmoothNear f x) : ContinuousAt f x :=
  h.contDiffAt.continuousAt
protected lemma congr (h : SmoothNear f x) (he : f =ᶠ[𝓝 x] f') : SmoothNear f' x :=
  (Eventually.and h (eventually_eventually_nhds.mpr he.symm)).mono fun _ hy =>
    hy.1.congr_of_eventuallyEq hy.2
protected lemma comp (hg : SmoothNear g (f x)) (hf : SmoothNear f x) :
    SmoothNear (g ∘ f) x :=
  (Eventually.and hf (hf.continuousAt.tendsto.eventually hg)).mono fun _ hy => hy.2.comp _ hy.1
lemma of_contDiff (h : ContDiff ℝ ∞ f) : SmoothNear f x :=
  .of_forall (fun _ => h.contDiffAt)
lemma of_analyticAt [NormedSpace ℂ E] [NormedSpace ℂ F] [CompleteSpace F]
    (h : AnalyticAt ℂ f x) : SmoothNear f x :=
  h.eventually_analyticAt.mono fun _ hy => hy.contDiffAt.restrict_scalars ℝ
end SmoothNear
section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  [NormedSpace ℂ E] [NormedSpace ℂ F] [NormedSpace ℂ G]
  {f f' : E → F} {g : F → G} {x : E}
public def ModelRegAt (k : Reg) (f : E → F) (x : E) : Prop := match k with
  | .smooth => SmoothNear f x
  | .hol => AnalyticAt ℂ f x
namespace ModelRegAt
protected lemma congr (h : ModelRegAt k f x) (he : f =ᶠ[𝓝 x] f') : ModelRegAt k f' x := by
  cases k
  · exact SmoothNear.congr h he
  · exact AnalyticAt.congr h he
protected lemma comp (hg : ModelRegAt k g (f x)) (hf : ModelRegAt k f x) :
    ModelRegAt k (g ∘ f) x := by
  cases k
  · exact SmoothNear.comp hg hf
  · exact AnalyticAt.comp hg hf
protected lemma const {y : F} : ModelRegAt k (fun _ => y) x := by
  cases k
  · exact SmoothNear.of_contDiff contDiff_const
  · exact analyticAt_const
protected lemma id : ModelRegAt k id x := by
  cases k
  · exact SmoothNear.of_contDiff contDiff_id
  · exact analyticAt_id
variable [CompleteSpace F]
protected lemma smoothNear (h : ModelRegAt k f x) : SmoothNear f x := by
  cases k
  · exact h
  · exact .of_analyticAt h
protected lemma mono (h : ModelRegAt k f x) (le : l ≤ k) : ModelRegAt l f x := by
  cases l
  · exact h.smoothNear
  · cases Reg.hol_le.mp le; exact h
protected lemma continuousAt (h : ModelRegAt k f x) : ContinuousAt f x :=
  h.smoothNear.continuousAt
protected lemma eventually (h : ModelRegAt k f x) : ∀ᶠ y in 𝓝 x, ModelRegAt k f y := by
  cases k
  · exact SmoothNear.eventually h
  · exact AnalyticAt.eventually_analyticAt h
end ModelRegAt
end
public class Plots (X : Type*) [TopologicalSpace X] where
  PlotAt (k : Reg) {n : ℕ} : (Cn n → X) → Cn n → Prop
  congr {k : Reg} {n : ℕ} {f g : Cn n → X} {x : Cn n} :
    PlotAt k f x → f =ᶠ[𝓝 x] g → PlotAt k g x
  eventually {k : Reg} {n : ℕ} {f : Cn n → X} {x : Cn n} :
    PlotAt k f x → ∀ᶠ y in 𝓝 x, PlotAt k f y
  continuousAt {k : Reg} {n : ℕ} {f : Cn n → X} {x : Cn n} :
    PlotAt k f x → ContinuousAt f x
  const {k : Reg} {n : ℕ} {x : Cn n} {c : X} : PlotAt k (fun _ => c) x
  mono {k l : Reg} {n : ℕ} {f : Cn n → X} {x : Cn n} :
    PlotAt k f x → l ≤ k → PlotAt l f x
  precomp {k : Reg} {m n : ℕ} {f : Cn n → X} {g : Cn m → Cn n} {x : Cn m} :
    PlotAt k f (g x) → ModelRegAt k g x → PlotAt k (f ∘ g) x
export Plots (PlotAt)
namespace Plots.PlotAt
alias congr := Plots.congr
alias eventually := Plots.eventually
alias continuousAt := Plots.continuousAt
alias const := Plots.const
alias mono := Plots.mono
alias precomp := Plots.precomp
end Plots.PlotAt
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [Plots X] [Plots Y] [Plots Z]
public def RegAt (k : Reg) (f : X → Y) (x : X) : Prop :=
  ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧
    ∀ ⦃l : Reg⦄, l ≤ k → ∀ ⦃n : ℕ⦄ ⦃p : Cn n → X⦄ ⦃t : Cn n⦄,
      p t = y → PlotAt l p t → PlotAt l (f ∘ p) t
public abbrev SmoothAt (f : X → Y) (x : X) : Prop := RegAt Reg.smooth f x
public abbrev HolAt (f : X → Y) (x : X) : Prop := RegAt Reg.hol f x
public def RegOn (k : Reg) (f : X → Y) (s : Set X) : Prop :=
  ∀ ⦃x⦄, x ∈ s → RegAt k f x
public abbrev SmoothOn (f : X → Y) (s : Set X) : Prop := RegOn Reg.smooth f s
public abbrev HolOn (f : X → Y) (s : Set X) : Prop := RegOn Reg.hol f s
variable {f f' : X → Y} {x : X} {g : Y → Z}
namespace RegAt
protected lemma eventually (h : RegAt k f x) : ∀ᶠ y in 𝓝 x, RegAt k f y :=
  eventually_eventually_nhds.mpr h
protected lemma continuousAt (h : RegAt k f x) : ContinuousAt f x :=
  (Filter.Eventually.self_of_nhds h).1
lemma comp_plot_of_le {n : ℕ} {p : Cn n → X} {t : Cn n} (h : RegAt k f (p t))
    (le : l ≤ k) (hp : PlotAt l p t) : PlotAt l (f ∘ p) t :=
  (Filter.Eventually.self_of_nhds h).2 le rfl hp
lemma comp_plot {n : ℕ} {p : Cn n → X} {t : Cn n} (h : RegAt k f (p t))
    (hp : PlotAt k p t) : PlotAt k (f ∘ p) t :=
  h.comp_plot_of_le le_rfl hp
protected lemma mono (h : RegAt k f x) (le : l ≤ k) : RegAt l f x :=
  Eventually.mono h fun _ hy => ⟨hy.1, fun _ hl' => hy.2 (hl'.trans le)⟩
lemma smoothAt (h : RegAt k f x) : SmoothAt f x := h.mono (Reg.smooth_le k)
lemma of_holAt (h : HolAt f x) : RegAt k f x := h.mono (Reg.le_hol k)
protected lemma congr (h : RegAt k f x) (he : f =ᶠ[𝓝 x] f') : RegAt k f' x := by
  filter_upwards [h, eventually_eventually_nhds.mpr he] with y hy he'
  refine ⟨hy.1.congr he', ?_⟩
  rintro _ le _ _ _ rfl hp
  exact (hy.2 le rfl hp).congr (hp.continuousAt.tendsto.eventually he')
protected lemma comp (hg : RegAt k g (f x)) (hf : RegAt k f x) : RegAt k (g ∘ f) x := by
  filter_upwards [hf.eventually, hf.continuousAt.tendsto.eventually hg.eventually] with y hf' hg'
  refine ⟨hg'.continuousAt.comp hf'.continuousAt, ?_⟩
  rintro _ le _ p t rfl hp
  exact hg'.comp_plot_of_le (p := f ∘ p) le (hf'.comp_plot_of_le le hp)
lemma fun_comp (hg : RegAt k g (f x)) (hf : RegAt k f x) : RegAt k (fun y => g (f y)) x :=
  hg.comp hf
lemma regOn (h : RegAt k f x) : ∃ s ∈ 𝓝 x, RegOn k f s :=
  ⟨{y | RegAt k f y}, h.eventually, fun _ hy => hy⟩
end RegAt
lemma isOpen_regAt : IsOpen {x | RegAt k f x} :=
  isOpen_iff_mem_nhds.2 fun _ h => RegAt.eventually h
lemma regAt_const {c : Y} : RegAt k (fun _ => c) x :=
  Eventually.of_forall fun _ => ⟨continuousAt_const, fun _ _ _ _ _ _ _ => Plots.const⟩
lemma regAt_id : RegAt k (fun x => x) x :=
  Eventually.of_forall fun _ => ⟨continuousAt_id, fun _ _ _ _ _ _ hp => hp⟩
variable {s t : Set X} {u : Set Y}
namespace RegOn
protected lemma regAt (h : RegOn k f s) (hx : x ∈ s) : RegAt k f x := h hx
protected lemma continuousOn (h : RegOn k f s) : ContinuousOn f s :=
  fun _ hx => (h hx).continuousAt.continuousWithinAt
protected lemma mono (h : RegOn k f s) (ht : t ⊆ s) : RegOn k f t := fun _ hx => h (ht hx)
protected lemma of_le (h : RegOn k f s) (le : l ≤ k) : RegOn l f s :=
  fun _ hx => (h hx).mono le
protected lemma smoothOn (h : RegOn k f s) : SmoothOn f s := h.of_le (Reg.smooth_le k)
lemma congr' (h : RegOn k f s) (he : ∀ x ∈ s, f =ᶠ[𝓝 x] f') : RegOn k f' s :=
  fun _ hx => (h hx).congr (he _ hx)
protected lemma congr (h : RegOn k f s) (hs : IsOpen s) (he : EqOn f f' s) : RegOn k f' s :=
  h.congr' fun _ hx => (hs.eventually_mem hx).mono fun _ hy => he hy
protected lemma comp (hg : RegOn k g u) (hf : RegOn k f s) (hm : MapsTo f s u) :
    RegOn k (g ∘ f) s :=
  fun _ hx => (hg (hm hx)).comp (hf hx)
end RegOn
lemma regOn_const {c : Y} : RegOn k (fun _ => c) s := fun _ _ => regAt_const
lemma regOn_id : RegOn k id s := fun _ _ => regAt_id
section Initial
variable {A : Type*} [TopologicalSpace A] {I : Type*} {T : I → Type*}
  [∀ i, TopologicalSpace (T i)] [∀ i, Plots (T i)]
  (pr : ∀ i, A → T i) (d : I → Set A)
public def Plots.initial : Plots A where
  PlotAt k _ p t :=
    ∀ᶠ b in 𝓝 t, ContinuousAt p b ∧ ∀ i, p b ∈ d i → PlotAt k (pr i ∘ p) b
  congr h he := by
    filter_upwards [h, he, eventually_eventually_nhds.mpr he] with b hb he' he''
    refine ⟨hb.1.congr he'', fun i hi => ?_⟩
    rw [← he'] at hi
    exact (hb.2 i hi).congr (EventuallyEq.fun_comp he'' (pr i))
  eventually := eventually_eventually_nhds.mpr
  continuousAt h := (Eventually.self_of_nhds h).1
  const := Eventually.of_forall fun _ => ⟨continuousAt_const, fun _ _ => Plots.const⟩
  mono h le := h.mono fun _ hb => ⟨hb.1, fun i hi => (hb.2 i hi).mono le⟩
  precomp hp hg := by
    filter_upwards [hg.continuousAt.tendsto.eventually hp, hg.eventually] with b hb hg'
    exact ⟨hb.1.comp hg'.continuousAt, fun i hi => (hb.2 i hi).precomp hg'⟩
lemma regOn_initial (i : I) (hd : IsOpen (d i)) (hc : ContinuousOn (pr i) (d i)) :
    letI := Plots.initial pr d
    RegOn k (pr i) (d i) := by
  intro a ha
  filter_upwards [hd.eventually_mem ha] with b hb
  refine ⟨hc.continuousAt (hd.mem_nhds hb), ?_⟩
  rintro l _ _ _ _ rfl hp
  exact (Eventually.self_of_nhds hp).2 i hb
lemma regAt_initial {h : X → A}
    (hreg : ∀ᶠ y in 𝓝 x, ContinuousAt h y ∧
      ∀ i, h y ∈ d i → RegAt k (pr i ∘ h) y) :
    letI := Plots.initial pr d
    RegAt k h x := by
  filter_upwards [hreg, eventually_eventually_nhds.mpr hreg] with y hy hy'
  refine ⟨hy.1, ?_⟩
  rintro l le _ p t rfl hp
  filter_upwards [hp.continuousAt.tendsto.eventually hy', hp.eventually] with b hb hp'
  exact ⟨hb.1.comp hp'.continuousAt, fun i hi => (hb.2 i hi).comp_plot_of_le le hp'⟩
end Initial
section Induced
variable {A : Type*} [TopologicalSpace A] (j : A → Y)
public def Plots.induced : Plots A :=
  Plots.initial (fun _ : Unit => j) (fun _ => univ)
lemma regAt_induced (hj : Continuous j) {a : A} :
    letI := Plots.induced j
    RegAt k j a :=
  regOn_initial (k := k) (fun _ => j) (fun _ => univ) () isOpen_univ hj.continuousOn (mem_univ a)
lemma regAt_induced_of_comp {h : X → A} (hc : ∀ᶠ y in 𝓝 x, ContinuousAt h y)
    (hreg : RegAt k (j ∘ h) x) :
    letI := Plots.induced j
    RegAt k h x :=
  regAt_initial (fun _ : Unit => j) (fun _ => univ)
    ((hc.and hreg.eventually).mono fun _ hy => ⟨hy.1, fun _ _ => hy.2⟩)
lemma regAt_induced_iff (hj : IsInducing j) {h : X → A} :
    letI := Plots.induced j
    RegAt k h x ↔ RegAt k (j ∘ h) x := by
  let := Plots.induced j
  refine ⟨fun hh => (regAt_induced j hj.continuous).comp hh, fun hh =>
    regAt_induced_of_comp j ?_ hh⟩
  exact hh.eventually.mono fun _ hy => hj.continuousAt_iff.mpr hy.continuousAt
end Induced
section Subtype
public instance {p : X → Prop} : Plots (Subtype p) :=
  Plots.induced Subtype.val
lemma regAt_subtype {p : Y → Prop} {h : X → Subtype p} :
    RegAt k h x ↔ RegAt k (fun x => (h x : Y)) x :=
  regAt_induced_iff Subtype.val (IsInducing.subtypeVal (t := {y | p y}))
lemma regAt_subtype_val {p : X → Prop} {x : Subtype p} :
    RegAt k (fun y => y.1) x :=
  regAt_induced Subtype.val continuous_subtype_val
lemma RegAt.subtype_val {p : Y → Prop} {h : X → Subtype p} (hh : RegAt k h x) :
    RegAt k (fun x => (h x : Y)) x := regAt_subtype.mp hh
lemma RegAt.subtype_mk {p : Y → Prop} (hf : RegAt k f x) (hp : ∀ x, p (f x)) :
    RegAt k (fun x => (⟨f x, hp x⟩ : Subtype p)) x :=
  regAt_subtype.mpr hf
lemma RegAt.restrict (hf : RegAt k f x) (hx : x ∈ s) :
    RegAt k (s.domRestrict f) ⟨x, hx⟩ :=
  hf.comp (f := Subtype.val) regAt_subtype_val
end Subtype
public instance : Plots (X × Y) where
  PlotAt k _ p t := PlotAt k (Prod.fst ∘ p) t ∧ PlotAt k (Prod.snd ∘ p) t
  congr h he := ⟨h.1.congr (he.fun_comp _), h.2.congr (he.fun_comp _)⟩
  eventually h := h.1.eventually.and h.2.eventually
  continuousAt h := h.1.continuousAt.prodMk_nhds h.2.continuousAt
  mono h le := ⟨h.1.mono le, h.2.mono le⟩
  precomp hp hg := ⟨hp.1.precomp hg, hp.2.precomp hg⟩
  const := ⟨Plots.const, Plots.const⟩
lemma plotAt_prod {n : ℕ} {p : Cn n → X × Y} {t : Cn n} :
    PlotAt k p t ↔ PlotAt k (Prod.fst ∘ p) t ∧ PlotAt k (Prod.snd ∘ p) t := Iff.rfl
lemma regAt_fst {xy : X × Y} : RegAt k Prod.fst xy :=
  Eventually.of_forall fun _ => ⟨continuous_fst.continuousAt, fun _ _ _ _ _ _ hp => hp.1⟩
lemma regAt_snd {xy : X × Y} : RegAt k Prod.snd xy :=
  Eventually.of_forall fun _ => ⟨continuous_snd.continuousAt, fun _ _ _ _ _ _ hp => hp.2⟩
lemma RegAt.fst {h : X → Y × Z} (hh : RegAt k h x) : RegAt k (fun x => (h x).1) x :=
  regAt_fst.comp hh
lemma RegAt.snd {h : X → Y × Z} (hh : RegAt k h x) : RegAt k (fun x => (h x).2) x :=
  regAt_snd.comp hh
lemma RegAt.prodMk {h : X → Z} (hf : RegAt k f x) (hh : RegAt k h x) :
    RegAt k (fun x => (f x, h x)) x := by
  filter_upwards [hf, hh] with y hf' hh'
  exact ⟨hf'.1.prodMk_nhds hh'.1, fun _ le _ _ _ he hp =>
    ⟨hf'.2 le he hp, hh'.2 le he hp⟩⟩
lemma regAt_prod {h : X → Y × Z} :
    RegAt k h x ↔ RegAt k (fun x => (h x).1) x ∧ RegAt k (fun x => (h x).2) x :=
  ⟨fun hh => ⟨hh.fst, hh.snd⟩, fun hh => hh.1.prodMk hh.2⟩
section Pi
variable {I : Type*} {T : I → Type*} [∀ i, TopologicalSpace (T i)] [∀ i, Plots (T i)]
  {h : X → ∀ i, T i}
public instance : Plots (∀ i, T i) :=
  Plots.initial (fun i h => h i) (fun _ => univ)
lemma regAt_apply (i : I) {a : ∀ i, T i} : RegAt k (fun u => u i) a :=
  regOn_initial (k := k) (fun i (h : ∀ i, T i) => h i) (fun _ => univ) i isOpen_univ
    (continuous_apply i).continuousOn (mem_univ a)
lemma RegAt.apply (hh : RegAt k h x) (i : I) : RegAt k (fun x => h x i) x :=
  (regAt_apply i).comp hh
lemma regAt_pi' :
    RegAt k h x ↔ ∀ᶠ y in 𝓝 x, ∀ i, RegAt k (fun x => h x i) y :=
  ⟨fun hh => hh.eventually.mono fun _ hy => hy.apply,
    fun hh => regAt_initial (fun i (h : ∀ i, T i) => h i) (fun _ => univ)
      (hh.mono fun _ hy => ⟨continuousAt_pi.mpr fun i => (hy i).continuousAt, fun i _ => hy i⟩)⟩
lemma regAt_pi [Finite I] :
    RegAt k h x ↔ ∀ i, RegAt k (fun x => h x i) x :=
  ⟨fun hh => hh.apply,
    fun hh => regAt_pi'.mpr (eventually_all.mpr fun i => (hh i).eventually)⟩
lemma RegAt.pi [Finite I] (hh : ∀ i, RegAt k (fun x => h x i) x) :
    RegAt k (fun x i => h x i) x :=
  regAt_pi.mpr hh
lemma plotAt_pi [Finite I] {n : ℕ} {p : Cn n → ∀ i, T i} {t : Cn n} :
    PlotAt k p t ↔ ∀ i, PlotAt k (fun t => p t i) t := by
  refine ⟨fun hp i => (regAt_apply i).comp_plot hp, fun hp => ?_⟩
  have he : ∀ᶠ b in 𝓝 t, ∀ i, PlotAt k (fun t => p t i) b :=
    eventually_all.mpr fun i => (hp i).eventually
  exact he.mono fun _ hb => ⟨continuousAt_pi.mpr (fun i => (hb i).continuousAt), fun i _ => hb i⟩
end Pi
public class IsSmoothModel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Plots E] : Prop where
  plotAt_smooth {n : ℕ} {f : Cn n → E} {x : Cn n} :
    PlotAt .smooth f x ↔ SmoothNear f x
public class IsHolModel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [Plots E] : Prop extends IsSmoothModel E where
  plotAt_hol {n : ℕ} {f : Cn n → E} {x : Cn n} : PlotAt .hol f x ↔ AnalyticAt ℂ f x
export IsSmoothModel (plotAt_smooth)
export IsHolModel (plotAt_hol)
section
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
public def Plots.ofReal : Plots E where
  PlotAt _ := SmoothNear
  congr := SmoothNear.congr
  eventually := SmoothNear.eventually
  continuousAt := SmoothNear.continuousAt
  const := .of_contDiff contDiff_const
  mono h _ := h
  precomp h hg := h.comp hg.smoothNear
public instance : @IsSmoothModel E _ _ (Plots.ofReal E) := by
  let := Plots.ofReal E
  exact { plotAt_smooth := .rfl }
variable [NormedSpace ℂ E] [CompleteSpace E]
public def Plots.ofComplex : Plots E where
  PlotAt k := ModelRegAt k
  congr := ModelRegAt.congr
  eventually := ModelRegAt.eventually
  continuousAt := ModelRegAt.continuousAt
  const := .const
  mono := ModelRegAt.mono
  precomp := ModelRegAt.comp
public instance isHolModel_ofComplex : @IsHolModel E _ _ _ (Plots.ofComplex E) := by
  let := Plots.ofComplex E
  exact { plotAt_smooth := .rfl, plotAt_hol := .rfl }
end
public instance : Plots ℂ := Plots.ofComplex ℂ
public instance : IsHolModel ℂ := isHolModel_ofComplex ℂ
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [Plots E] [Plots F]
lemma plotAt_model [NormedSpace ℂ E] [IsHolModel E] {n : ℕ} {p : Cn n → E} {t : Cn n} :
    PlotAt k p t ↔ ModelRegAt k p t := by
  cases k
  · exact plotAt_smooth
  · exact plotAt_hol
public instance [IsSmoothModel E] [IsSmoothModel F] : IsSmoothModel (E × F) where
  plotAt_smooth := by
    intros
    rw [plotAt_prod, plotAt_smooth, plotAt_smooth]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact (Eventually.and h₁ h₂).mono fun _ hb => hb.1.prodMk hb.2
    · intro h
      exact ⟨Eventually.mono h fun _ hb => hb.fst, Eventually.mono h fun _ hb => hb.snd⟩
public instance [NormedSpace ℂ E] [NormedSpace ℂ F] [IsHolModel E] [IsHolModel F] :
    IsHolModel (E × F) where
  toIsSmoothModel := inferInstance
  plotAt_hol := by
    intros
    rw [plotAt_prod, plotAt_hol, plotAt_hol]
    exact ⟨fun h => h.1.prod h.2, fun h =>
      ⟨analyticAt_fst.comp h, analyticAt_snd.comp h⟩⟩
section
variable {I : Type*} [Fintype I] {T : I → Type*}
  [∀ i, NormedAddCommGroup (T i)] [∀ i, NormedSpace ℝ (T i)] [∀ i, Plots (T i)]
public instance [∀ i, IsSmoothModel (T i)] : IsSmoothModel (∀ i, T i) where
  plotAt_smooth := by
    intros
    rw [plotAt_pi]
    simp only [plotAt_smooth, SmoothNear, contDiffAt_pi, eventually_all]
public instance [∀ i, NormedSpace ℂ (T i)] [∀ i, IsHolModel (T i)] :
    IsHolModel (∀ i, T i) where
  toIsSmoothModel := inferInstance
  plotAt_hol := by
    intro n p t
    rw [plotAt_pi]
    simp only [plotAt_hol]
    exact (analyticAt_pi_iff (f := fun i t => p t i)).symm
end
lemma regAt_cn {n : ℕ} {p : Cn n → X} {t : Cn n} :
    RegAt k p t ↔ PlotAt k p t := by
  constructor
  · intro h
    have hid : PlotAt k id t := plotAt_model.mpr .id
    exact h.comp_plot (p := id) hid
  · intro hp
    filter_upwards [hp.eventually] with b hb
    refine ⟨hb.continuousAt, ?_⟩
    rintro l le _ _ _ rfl hq
    exact (hb.mono le).precomp (plotAt_model.mp hq)
alias ⟨RegAt.plotAt, Plots.PlotAt.regAt⟩ := regAt_cn
public instance : Plots ℝ := Plots.induced Complex.ofReal
lemma regAt_ofReal_iff {h : X → ℝ} :
    RegAt k (fun x => (h x : ℂ)) x ↔ RegAt k h x :=
  (regAt_induced_iff _ Complex.isometry_ofReal.isEmbedding.isInducing).symm
lemma RegAt.ofReal {h : X → ℝ} (hh : RegAt k h x) :
    RegAt k (fun x => (h x : ℂ)) x := regAt_ofReal_iff.mpr hh
public instance : IsSmoothModel ℝ where
  plotAt_smooth := by
    intro n p t
    rw [← regAt_cn, ← regAt_ofReal_iff, regAt_cn, plotAt_smooth]
    exact ⟨fun h => (SmoothNear.of_contDiff Complex.reCLM.contDiff).comp h,
      fun h => (SmoothNear.of_contDiff Complex.ofRealCLM.contDiff).comp h⟩
lemma SmoothNear.smoothAt [IsSmoothModel E] [IsSmoothModel F]
    {f : E → F} {x : E} (h : SmoothNear f x) : SmoothAt f x := by
  filter_upwards [h.eventually] with y hy
  refine ⟨hy.continuousAt, ?_⟩
  rintro l le _ _ _ rfl hp
  cases Reg.le_smooth.mp le
  exact plotAt_smooth.mpr (hy.comp (plotAt_smooth.mp hp))
lemma smoothAt_of_contDiff [IsSmoothModel E] [IsSmoothModel F]
    {f : E → F} {x : E} (h : ContDiff ℝ ∞ f) : SmoothAt f x :=
  (SmoothNear.of_contDiff h).smoothAt
section
variable [NormedSpace ℂ E] [NormedSpace ℂ F] [IsHolModel E] [IsHolModel F]
  [CompleteSpace F] {f : E → F} {x : E}
lemma ModelRegAt.regAt (h : ModelRegAt k f x) : RegAt k f x := by
  filter_upwards [h.eventually] with y hy
  refine ⟨hy.continuousAt, ?_⟩
  rintro l le _ _ _ rfl hp
  exact plotAt_model.mpr ((hy.mono le).comp (plotAt_model.mp hp))
lemma holAt_of_analyticAt (h : AnalyticAt ℂ f x) : HolAt f x :=
  ModelRegAt.regAt h
end
end OAI.NumberTheory.Transcendence.Analytic
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.An.Sol ===
section
section
noncomputable section
open Topology Filter OAI.NumberTheory.Transcendence.Analytic
namespace OAI.NumberTheory.Transcendence.Sol
variable {R A B : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [CommRing B] [Algebra R B]
  {ι : R →+* ℂ}
  {X : Type*} [TopologicalSpace X] [Plots X] {x : X} {k : Reg}
public instance : Plots (Sol ι A) :=
  Plots.induced (fun y => (y : A → ℂ))
theorem regAt_coe_iff {f : X → Sol ι A} :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun x => (f x : A → ℂ)) x ↔ OAI.NumberTheory.Transcendence.Analytic.RegAt k f x :=
  (regAt_induced_iff _ isEmbedding.isInducing).symm
theorem regAt_iff {f : X → Sol ι A} :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k f x ↔ ∀ᶠ y in 𝓝 x, ∀ a : A, OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun x => f x a) y :=
  regAt_coe_iff.symm.trans regAt_pi'
theorem regOn_iff {f : X → Sol ι A} {s : Set X} (hs : IsOpen s) :
    RegOn k f s ↔ ∀ a : A, RegOn k (fun x => f x a) s :=
  ⟨fun h a _ hx => (regAt_iff.mp (h hx)).self_of_nhds a,
   fun h _ hx => regAt_iff.mpr <| (hs.eventually_mem hx).mono fun _ hy a => h a hy⟩
theorem regAt_apply (p : Sol ι A) (a : A) : OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun y => y a) p :=
  (regAt_coe_iff.mpr regAt_id).apply a
theorem regAt_comp (p : Sol ι B) (f : A →ₐ[R] B) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun y => y.comp f) p :=
  regAt_iff.mpr <| Eventually.of_forall fun _ a => regAt_apply _ (f a)
end OAI.NumberTheory.Transcendence.Sol
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Analytic.Models ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Analytic
open Set Topology Filter
open scoped ContDiff
variable {k : Reg}
public structure CnSplit (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  n : ℕ
  inc : E →L[ℝ] Cn n
  proj : Cn n →L[ℝ] E
  proj_inc (x : E) : proj (inc x) = x
@[simp] theorem _mtSimp_74.{_w0} : ∀ {E : Type _w0} [inst : NormedAddCommGroup.{_w0} E] [inst_1 : NormedSpace.{0, _w0} ℝ E] (self : OAI.NumberTheory.Transcendence.Analytic.CnSplit.{_w0} E) (x : E), Eq.{_w0 + 1} ((OAI.NumberTheory.Transcendence.Analytic.CnSplit.proj.{_w0} self) ((OAI.NumberTheory.Transcendence.Analytic.CnSplit.inc.{_w0} self) x)) x := @_root_.OAI.NumberTheory.Transcendence.Analytic.CnSplit.proj_inc.{_w0}
public def CnSplit.ofFiniteDimensional (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : CnSplit E :=
  let n := Module.finrank ℝ E
  let e : E ≃L[ℝ] (Fin n → ℝ) := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let i : (Fin n → ℝ) →L[ℝ] Cn n :=
    ContinuousLinearMap.pi fun j => Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)
  let p : Cn n →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun j => Complex.reCLM.comp (ContinuousLinearMap.proj j)
  ⟨n, i.comp e.toContinuousLinearMap, e.symm.toContinuousLinearMap.comp p, e.symm_apply_apply⟩
section Model
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [Plots E] [Plots F]
  {f : E → F} {x : E}
section Smooth
variable [IsSmoothModel E] [IsSmoothModel F]
lemma smoothAt_clm (L : E →L[ℝ] F) : SmoothAt (fun x => L x) x :=
  smoothAt_of_contDiff L.contDiff
lemma smoothAt_cle (L : E ≃L[ℝ] F) : SmoothAt (fun x => L x) x :=
  smoothAt_of_contDiff L.contDiff
variable [FiniteDimensional ℝ E]
lemma RegAt.smoothNear (hf : RegAt k f x) : SmoothNear f x := by
  let S := CnSplit.ofFiniteDimensional E
  have h : SmoothNear (f ∘ S.proj) (S.inc x) :=
    plotAt_smooth.mp (((S.proj_inc x).symm ▸ hf.smoothAt : SmoothAt f (S.proj (S.inc x))).comp
      (smoothAt_clm S.proj)).plotAt
  refine (h.comp (.of_contDiff S.inc.contDiff)).congr (Eventually.of_forall fun y => ?_)
  exact congrArg f (S.proj_inc y)
lemma RegAt.contDiffAt (hf : RegAt k f x) : ContDiffAt ℝ ∞ f x :=
  hf.smoothNear.contDiffAt
lemma RegAt.differentiableAt (hf : RegAt k f x) : DifferentiableAt ℝ f x :=
  hf.contDiffAt.differentiableAt (by simp)
lemma smoothAt_iff : SmoothAt f x ↔ ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y :=
  ⟨RegAt.smoothNear, SmoothNear.smoothAt⟩
lemma RegOn.contDiffOn {s : Set E} (hf : RegOn k f s) : ContDiffOn ℝ ∞ f s :=
  fun _ hx => (hf hx).contDiffAt.contDiffWithinAt
lemma smoothOn_iff {s : Set E} (hs : IsOpen s) :
    SmoothOn f s ↔ ContDiffOn ℝ ∞ f s :=
  ⟨RegOn.contDiffOn, fun hf _ hx => smoothAt_iff.mpr <|
    (hs.eventually_mem hx).mono fun _ hy => hf.contDiffAt (hs.mem_nhds hy)⟩
lemma forall_smoothAt : (∀ x, SmoothAt f x) ↔ ContDiff ℝ ∞ f := by
  rw [← contDiffOn_univ, ← smoothOn_iff isOpen_univ]
  exact ⟨fun h _ _ => h _, fun h _ => h (mem_univ _)⟩
end Smooth
variable [NormedSpace ℂ E] [NormedSpace ℂ F] [IsHolModel E] [IsHolModel F]
lemma holAt_of_smooth_analytic (hs : SmoothAt f x)
    (ha : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ f y) : HolAt f x := by
  filter_upwards [hs.eventually, ha] with y hs' ha'
  refine ⟨hs'.continuousAt, ?_⟩
  rintro (_|_) _ _ _ _ rfl hp
  · exact hs'.comp_plot hp
  · exact plotAt_hol.mpr (ha'.comp (plotAt_hol.mp hp))
lemma regAt_of_entire (hs : ContDiff ℂ ∞ f) (ha : ∀ x, AnalyticAt ℂ f x) :
    RegAt k f x :=
  (holAt_of_smooth_analytic (smoothAt_of_contDiff (hs.restrict_scalars ℝ))
    (Eventually.of_forall ha)).of_holAt
lemma regAt_clm (L : E →L[ℂ] F) : RegAt k (fun x => L x) x :=
  regAt_of_entire L.contDiff L.analyticAt
lemma regAt_cle (L : E ≃L[ℂ] F) : RegAt k (fun x => L x) x :=
  regAt_of_entire L.contDiff L.analyticAt
variable [FiniteDimensional ℂ E]
lemma RegAt.analyticAt (hf : HolAt f x) : AnalyticAt ℂ f x := by
  let e : E ≃L[ℂ] Cn (Module.finrank ℂ E) :=
    (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  have hf' : HolAt f (e.symm (e x)) := by simpa using hf
  have h : AnalyticAt ℂ (f ∘ e.symm) (e x) :=
    plotAt_hol.mp (hf'.comp (regAt_cle _)).plotAt
  exact (h.comp (e.analyticAt x)).congr
    (Eventually.of_forall fun y => congrArg f (e.symm_apply_apply y))
lemma RegOn.analyticOnNhd {s : Set E} (hf : HolOn f s) : AnalyticOnNhd ℂ f s :=
  fun _ hx => (hf hx).analyticAt
variable [CompleteSpace F]
lemma holAt_iff : HolAt f x ↔ AnalyticAt ℂ f x :=
  ⟨RegAt.analyticAt, holAt_of_analyticAt⟩
lemma holOn_iff {s : Set E} : HolOn f s ↔ AnalyticOnNhd ℂ f s :=
  ⟨RegOn.analyticOnNhd, fun hf _ hx => holAt_iff.mpr (hf _ hx)⟩
end Model
public class RegAdd (k : Reg) (Y : Type*) [TopologicalSpace Y] [Plots Y] [Add Y] : Prop where
  regAt_add {y : Y × Y} : RegAt k (fun z => z.1 + z.2) y
public class RegNeg (k : Reg) (Y : Type*) [TopologicalSpace Y] [Plots Y] [Neg Y] : Prop where
  regAt_neg {y : Y} : RegAt k Neg.neg y
public class RegMul (k : Reg) (Y : Type*) [TopologicalSpace Y] [Plots Y] [Mul Y] : Prop where
  regAt_mul {y : Y × Y} : RegAt k (fun z => z.1 * z.2) y
public class RegInv₀ (k : Reg) (Y : Type*) [TopologicalSpace Y] [Plots Y] [Zero Y] [Inv Y] : Prop where
  regAt_inv {y : Y} : y ≠ 0 → RegAt k Inv.inv y
public class RegSMul (k : Reg) (R Y : Type*) [TopologicalSpace R] [Plots R]
    [TopologicalSpace Y] [Plots Y] [SMul R Y] : Prop where
  regAt_smul {y : R × Y} : RegAt k (fun z => z.1 • z.2) y
variable {X Y : Type*} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
  {x : X}
namespace RegAt
variable {f g : X → Y}
protected lemma add [Add Y] [RegAdd k Y] (hf : RegAt k f x) (hg : RegAt k g x) :
    RegAt k (fun x => f x + g x) x :=
  RegAdd.regAt_add.comp (hf.prodMk hg)
protected lemma neg [Neg Y] [RegNeg k Y] (hf : RegAt k f x) :
    RegAt k (fun x => - f x) x :=
  RegNeg.regAt_neg.comp hf
protected lemma sub [AddGroup Y] [RegAdd k Y] [RegNeg k Y]
    (hf : RegAt k f x) (hg : RegAt k g x) :
    RegAt k (fun x => f x - g x) x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg
protected lemma mul [Mul Y] [RegMul k Y] (hf : RegAt k f x) (hg : RegAt k g x) :
    RegAt k (fun x => f x * g x) x :=
  RegMul.regAt_mul.comp (hf.prodMk hg)
protected lemma inv [Zero Y] [Inv Y] [RegInv₀ k Y] (hf : RegAt k f x) (h : f x ≠ 0) :
    RegAt k (fun x => (f x)⁻¹) x :=
  (RegInv₀.regAt_inv h).comp hf
protected lemma div [GroupWithZero Y] [RegMul k Y] [RegInv₀ k Y]
    (hf : RegAt k f x) (hg : RegAt k g x) (h : g x ≠ 0) :
    RegAt k (fun x => f x / g x) x := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv h)
protected lemma pow [Monoid Y] [RegMul k Y] (hf : RegAt k f x) (n : ℕ) :
    RegAt k (fun x => f x ^ n) x := by
  induction n with
  | zero => simp only [pow_zero]; exact regAt_const
  | succ n ih => simp only [pow_succ]; exact ih.mul hf
protected lemma smul {R : Type*} [TopologicalSpace R] [Plots R] [SMul R Y] [RegSMul k R Y]
    {c : X → R} (hc : RegAt k c x) (hf : RegAt k f x) :
    RegAt k (fun x => c x • f x) x :=
  RegSMul.regAt_smul.comp (hc.prodMk hf)
protected lemma sum [AddCommMonoid Y] [RegAdd k Y]
    {I : Type*} {f : I → X → Y} {s : Finset I}
    (hf : ∀ i ∈ s, RegAt k (f i) x) :
    RegAt k (fun x => ∑ i ∈ s, f i x) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact regAt_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
protected lemma prod [CommMonoid Y] [RegMul k Y]
    {I : Type*} {f : I → X → Y} {s : Finset I}
    (hf : ∀ i ∈ s, RegAt k (f i) x) :
    RegAt k (fun x => ∏ i ∈ s, f i x) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact regAt_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).mul (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
end RegAt
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Plots E]
  {A : Type*} [NormedRing A] [Plots A]
section Complex
variable [NormedSpace ℂ E] [IsHolModel E]
  [NormedAlgebra ℂ A] [NormedSpace ℝ A] [IsHolModel A]
public instance : RegAdd k E where
  regAt_add := regAt_of_entire (contDiff_fst.add contDiff_snd)
    fun _ => analyticAt_fst.add analyticAt_snd
public instance : RegNeg k E where
  regAt_neg := regAt_of_entire contDiff_id.neg fun _ => analyticAt_id.neg
public instance : RegMul k A where
  regAt_mul := regAt_of_entire (contDiff_fst.mul contDiff_snd)
    fun _ => analyticAt_fst.mul analyticAt_snd
public instance [Module A E] [IsBoundedSMul A E] [IsScalarTower ℂ A E] : RegSMul k A E where
  regAt_smul := regAt_of_entire (contDiff_fst.smul contDiff_snd)
    fun _ => analyticAt_fst.smul analyticAt_snd
end Complex
variable [IsSmoothModel E] [NormedAlgebra ℝ A] [IsSmoothModel A]
public instance : RegAdd .smooth E where
  regAt_add := smoothAt_of_contDiff (contDiff_fst.add contDiff_snd)
public instance : RegNeg .smooth E where
  regAt_neg := smoothAt_of_contDiff contDiff_id.neg
public instance : RegMul .smooth A where
  regAt_mul := smoothAt_of_contDiff (contDiff_fst.mul contDiff_snd)
public instance [Module A E] [IsBoundedSMul A E] [IsScalarTower ℝ A E] : RegSMul .smooth A E where
  regAt_smul := smoothAt_of_contDiff (contDiff_fst.smul contDiff_snd)
end
public instance : RegInv₀ k ℂ where
  regAt_inv h := (holAt_of_analyticAt (analyticAt_inv h)).of_holAt
public instance : RegAdd k ℝ where
  regAt_add := by
    intro
    rw [← regAt_ofReal_iff]
    simp only [Complex.ofReal_add]
    exact regAt_fst.ofReal.add regAt_snd.ofReal
public instance : RegNeg k ℝ where
  regAt_neg := by
    intro
    rw [← regAt_ofReal_iff]
    simp only [Complex.ofReal_neg]
    exact regAt_id.ofReal.neg
public instance : RegMul k ℝ where
  regAt_mul := by
    intro
    rw [← regAt_ofReal_iff]
    simp only [Complex.ofReal_mul]
    exact regAt_fst.ofReal.mul regAt_snd.ofReal
public instance : RegInv₀ k ℝ where
  regAt_inv h := by
    rw [← regAt_ofReal_iff]
    simp only [Complex.ofReal_inv]
    exact regAt_id.ofReal.inv (Complex.ofReal_ne_zero.mpr h)
public instance : RegSMul k ℝ ℝ where
  regAt_smul := RegMul.regAt_mul
public instance (priority := 900) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [Plots E] [IsHolModel E] : RegSMul k ℝ E where
  regAt_smul := by
    intro y
    have h : RegAt k (fun z : ℝ × E => (z.1 : ℂ) • z.2) y := regAt_fst.ofReal.smul regAt_snd
    exact h.congr (Eventually.of_forall fun z => IsScalarTower.algebraMap_smul ℂ z.1 z.2)
lemma RegAt.re {f : X → ℂ} (hf : SmoothAt f x) :
    SmoothAt (fun y => (f y).re) x :=
  (smoothAt_clm Complex.reCLM).comp hf
lemma RegAt.im {f : X → ℂ} (hf : SmoothAt f x) :
    SmoothAt (fun y => (f y).im) x :=
  (smoothAt_clm Complex.imCLM).comp hf
lemma RegAt.conj {f : X → ℂ} (hf : SmoothAt f x) :
    SmoothAt (fun y => (starRingEnd ℂ) (f y)) x :=
  (smoothAt_cle Complex.conjCLE).comp hf
end OAI.NumberTheory.Transcendence.Analytic
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Analytic.Chart ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Analytic
open Set Topology Filter
open scoped ContDiff
public structure RegChart (k : Reg) (X Y : Type*) [TopologicalSpace X] [Plots X]
    [TopologicalSpace Y] [Plots Y] extends OpenPartialHomeomorph X Y where
  regOn : RegOn k toOpenPartialHomeomorph source
  regOn_symm : RegOn k toOpenPartialHomeomorph.symm target
public abbrev Chart (X Y : Type*) [TopologicalSpace X] [Plots X]
    [TopologicalSpace Y] [Plots Y] := RegChart .hol X Y
variable {k l : Reg}
  {X Y Z W : Type*}
  [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
  [TopologicalSpace Z] [Plots Z] [TopologicalSpace W] [Plots W]
  {x : X} {y : Y}
namespace RegChart
variable (e : RegChart k X Y)
public def coeFn : X → Y := e.toOpenPartialHomeomorph
public instance : CoeFun (RegChart k X Y) fun _ => X → Y := ⟨coeFn⟩
protected def symm : RegChart k Y X :=
  ⟨e.toOpenPartialHomeomorph.symm, e.regOn_symm, e.regOn⟩
@[simp] lemma symm_symm : e.symm.symm = e := rfl
@[simp] lemma symm_source : e.symm.source = e.target := rfl
@[simp] lemma symm_target : e.symm.target = e.source := rfl
@[simp] lemma coe_toOpenPartialHomeomorph : ⇑e.toOpenPartialHomeomorph = e := rfl
@[simp] lemma coe_toOpenPartialHomeomorph_symm : ⇑e.toOpenPartialHomeomorph.symm = e.symm := rfl
@[simp] lemma map_source (hx : x ∈ e.source) : e x ∈ e.target := e.map_source' hx
@[simp] lemma map_target (hy : y ∈ e.target) : e.symm y ∈ e.source := e.map_target' hy
@[simp] lemma left_inv (hx : x ∈ e.source) : e.symm (e x) = x := e.left_inv' hx
@[simp] lemma right_inv (hy : y ∈ e.target) : e (e.symm y) = y := e.right_inv' hy
lemma eventually_left_inv (hx : x ∈ e.source) : ∀ᶠ z in 𝓝 x, e.symm (e z) = z :=
  (e.open_source.eventually_mem hx).mono fun _ hz => e.left_inv hz
lemma eventually_right_inv (hy : y ∈ e.target) : ∀ᶠ z in 𝓝 y, e (e.symm z) = z :=
  e.symm.eventually_left_inv hy
lemma regAt (hx : x ∈ e.source) : RegAt k (fun x => e x) x := e.regOn hx
lemma symm_regAt (hy : y ∈ e.target) : RegAt k (fun y => e.symm y) y :=
  e.symm.regAt hy
lemma smoothAt (hx : x ∈ e.source) : SmoothAt e x := (e.regAt hx).smoothAt
protected lemma continuousAt (hx : x ∈ e.source) : ContinuousAt e x :=
  (e.regAt hx).continuousAt
lemma map_nhds_eq (hx : x ∈ e.source) : Filter.map e (𝓝 x) = 𝓝 (e x) :=
  e.toOpenPartialHomeomorph.map_nhds_eq hx
lemma regAt_comp_iff (le : l ≤ k) (hx : x ∈ e.source) {g : Y → Z} :
    RegAt l (g ∘ e) x ↔ RegAt l g (e x) := by
  refine ⟨fun h => ?_, fun h => h.comp ((e.regAt hx).mono le)⟩
  have he := e.map_source hx
  have h' : RegAt l (g ∘ e) (e.symm (e x)) := (e.left_inv hx).symm ▸ h
  exact (h'.comp ((e.symm_regAt he).mono le)).congr
    ((e.eventually_right_inv he).mono fun _ hy => congrArg g hy)
lemma regAt_postcomp_iff (le : l ≤ k) {f : Z → X} {z : Z}
    (h : ∀ᶠ w in 𝓝 z, f w ∈ e.source) :
    RegAt l (e ∘ f) z ↔ RegAt l f z :=
  ⟨fun hf => (((e.symm_regAt (e.map_source h.self_of_nhds)).mono le).comp (f := e ∘ f) hf).congr
      (h.mono fun _ hw => e.left_inv hw),
    fun hf => ((e.regAt h.self_of_nhds).mono le).comp hf⟩
public def ofLE (le : l ≤ k) : RegChart l X Y :=
  ⟨e.toOpenPartialHomeomorph, e.regOn.of_le le, e.regOn_symm.of_le le⟩
@[simp] lemma ofLE_source (le : l ≤ k) : (e.ofLE le).source = e.source := rfl
@[simp] lemma ofLE_target (le : l ≤ k) : (e.ofLE le).target = e.target := rfl
@[simp] lemma coe_ofLE (le : l ≤ k) : ⇑(e.ofLE le) = e := rfl
@[simp] lemma coe_ofLE_symm (le : l ≤ k) : ⇑(e.ofLE le).symm = e.symm := rfl
section
variable (k X)
protected def refl : RegChart k X X :=
  ⟨.refl _, regOn_id, regOn_id⟩
@[simp] lemma refl_source : (RegChart.refl k X).source = univ := rfl
@[simp] lemma refl_target : (RegChart.refl k X).target = univ := rfl
@[simp] lemma refl_symm : (RegChart.refl k X).symm = RegChart.refl k X := rfl
@[simp] lemma coe_refl : ⇑(RegChart.refl k X) = id := rfl
end
section
variable (e' : RegChart k Y Z)
protected def trans : RegChart k X Z where
  toOpenPartialHomeomorph := e.toOpenPartialHomeomorph.trans e'.toOpenPartialHomeomorph
  regOn := by
    rw [OpenPartialHomeomorph.trans_source]
    exact fun _ hx => (e'.regAt hx.2).comp (e.regAt hx.1)
  regOn_symm := by
    rw [OpenPartialHomeomorph.trans_target]
    exact fun _ hz => (e.symm_regAt hz.2).comp (e'.symm_regAt hz.1)
@[simp] lemma trans_source : (e.trans e').source = e.source ∩ e ⁻¹' e'.source :=
  OpenPartialHomeomorph.trans_source _ _
@[simp] lemma trans_target : (e.trans e').target = e'.target ∩ e'.symm ⁻¹' e.target :=
  OpenPartialHomeomorph.trans_target _ _
@[simp] lemma coe_trans : ⇑(e.trans e') = e' ∘ e := rfl
@[simp] lemma coe_trans_symm : ⇑(e.trans e').symm = e.symm ∘ e'.symm := rfl
end
section
variable (s : Set X)
protected def restr : RegChart k X Y where
  toOpenPartialHomeomorph := e.toOpenPartialHomeomorph.restr s
  regOn := by
    rw [OpenPartialHomeomorph.restr_source]
    exact e.regOn.mono inter_subset_left
  regOn_symm := by
    rw [OpenPartialHomeomorph.restr_target]
    exact e.regOn_symm.mono inter_subset_left
@[simp] lemma restr_source : (e.restr s).source = e.source ∩ interior s :=
  OpenPartialHomeomorph.restr_source _ _
@[simp] lemma restr_target : (e.restr s).target = e.target ∩ e.symm ⁻¹' interior s :=
  OpenPartialHomeomorph.restr_target _ _
@[simp] lemma coe_restr : ⇑(e.restr s) = e := rfl
@[simp] lemma coe_restr_symm : ⇑(e.restr s).symm = e.symm := rfl
end
section
variable (e' : RegChart k Z W)
protected def prod : RegChart k (X × Z) (Y × W) where
  toOpenPartialHomeomorph := e.toOpenPartialHomeomorph.prod e'.toOpenPartialHomeomorph
  regOn _ h := ((e.regAt h.1).comp regAt_fst).prodMk ((e'.regAt h.2).comp regAt_snd)
  regOn_symm _ h := ((e.symm_regAt h.1).comp regAt_fst).prodMk ((e'.symm_regAt h.2).comp regAt_snd)
@[simp] lemma prod_source : (e.prod e').source = e.source ×ˢ e'.source := rfl
@[simp] lemma prod_target : (e.prod e').target = e.target ×ˢ e'.target := rfl
@[simp] lemma prod_apply (x : X × Z) : e.prod e' x = (e x.1, e' x.2) := rfl
@[simp] lemma prod_symm_apply (y : Y × W) :
    (e.prod e').symm y = (e.symm y.1, e'.symm y.2) := rfl
end
section
variable (h : X ≃ₜ Y) (h₁ : ∀ x, RegAt k h x) (h₂ : ∀ y, RegAt k h.symm y)
public def ofHomeomorph : RegChart k X Y :=
  ⟨h.toOpenPartialHomeomorph, fun _ _ => h₁ _, fun _ _ => h₂ _⟩
@[simp] lemma ofHomeomorph_source : (ofHomeomorph h h₁ h₂).source = univ := rfl
@[simp] lemma ofHomeomorph_target : (ofHomeomorph h h₁ h₂).target = univ := rfl
@[simp] lemma coe_ofHomeomorph : ⇑(ofHomeomorph h h₁ h₂) = h := rfl
@[simp] lemma coe_ofHomeomorph_symm : ⇑(ofHomeomorph h h₁ h₂).symm = h.symm := rfl
end
end RegChart
section
variable (e : PartialEquiv X Y) (hs : IsOpen e.source) (ht : IsOpen e.target)
  (hf : RegOn k e e.source) (hg : RegOn k e.symm e.target)
public def RegChart.ofPartialEquiv : RegChart k X Y where
  toPartialEquiv := e
  continuousOn_toFun := hf.continuousOn
  continuousOn_invFun := hg.continuousOn
  open_source := hs
  open_target := ht
  regOn := hf
  regOn_symm := hg
end
section
variable (s : Set X) (hs : s.Nonempty)
public def Chart.subtype : Chart s X := by
  classical
  let g : X → s := fun x => if h : x ∈ s then ⟨x,h⟩ else ⟨_,hs.some_mem⟩
  have hg : ∀ x ∈ interior s, (g x : X) = x :=
    fun x hx => by simp [g, interior_subset hx]
  let e : PartialEquiv s X := {
    toFun := Subtype.val
    invFun := g
    source := Subtype.val ⁻¹' interior s
    target := interior s
    map_source' := fun _ hx => hx
    map_target' := fun x hx => show (g x : X) ∈ interior s by rwa [hg x hx]
    left_inv' := fun _ hx => Subtype.ext (hg _ hx)
    right_inv' := fun _ hx => hg _ hx
  }
  exact RegChart.ofPartialEquiv e (isOpen_interior.preimage continuous_subtype_val)
    isOpen_interior (fun _ _ => regAt_subtype_val)
    (fun _ hx => regAt_subtype.mpr <| regAt_id.congr
      ((isOpen_interior.eventually_mem hx).mono fun _ hy => (hg _ hy).symm))
@[simp] lemma Chart.subtype_source : (Chart.subtype s hs).source = Subtype.val ⁻¹' interior s :=
  rfl
@[simp] lemma Chart.subtype_target : (Chart.subtype s hs).target = interior s := rfl
@[simp] lemma Chart.coe_subtype : ⇑(Chart.subtype s hs) = Subtype.val := rfl
end
lemma regAt_restrict {s : Set X} {x : s} (hs : s ∈ 𝓝 (x : X)) {f : X → Y} :
    RegAt k (s.domRestrict f) x ↔ RegAt k f (x : X) :=
  (Chart.subtype s ⟨_,x.2⟩).regAt_comp_iff (g := f) (x := x) (Reg.le_hol k)
    (mem_interior_iff_mem_nhds.mpr hs)
namespace Plots
variable {A : Type*} [TopologicalSpace A] {I : Type*} {T : I → Type*}
  [∀ i, TopologicalSpace (T i)] [∀ i, Plots (T i)]
  (e : ∀ i, OpenPartialHomeomorph A (T i))
public def ofAtlas : Plots A :=
  initial (fun i => e i) (fun i => (e i).source)
public def chartOfAtlas
    (h : ∀ i j, RegOn k ((e j) ∘ (e i).symm)
      ((e i).target ∩ (e i).symm ⁻¹' (e j).source))
    (i : I) : letI := ofAtlas e; RegChart k A (T i) := by
  letI := ofAtlas e
  refine ⟨e i, ?_, ?_⟩
  · exact regOn_initial (fun j => e j) (fun j => (e j).source) i
      (e i).open_source (e i).continuousOn
  · intro y hy
    exact regAt_initial (fun j => e j) (fun j => (e j).source)
      (((e i).open_target.eventually_mem hy).mono fun _ hz =>
        ⟨(e i).symm.continuousAt hz, fun j hj => h i j ⟨hz,hj⟩⟩)
end Plots
section
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedAddCommGroup F] [Plots E] [Plots F]
namespace RegChart
section
variable [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
  (e : RegChart k E F) {x : E}
lemma leftInverse_fderiv (hx : x ∈ e.source)
    (hf : DifferentiableAt 𝕜 e x) (hg : DifferentiableAt 𝕜 e.symm (e x)) :
    Function.LeftInverse (fderiv 𝕜 e.symm (e x)) (fderiv 𝕜 e x) := by
  have h := (hg.hasFDerivAt.comp x hf.hasFDerivAt).unique
    ((hasFDerivAt_id x).congr_of_eventuallyEq (e.eventually_left_inv hx))
  exact fun v => DFunLike.congr_fun h v
public def fderivEquivOf (hx : x ∈ e.source)
    (hf : DifferentiableAt 𝕜 e x) (hg : DifferentiableAt 𝕜 e.symm (e x)) : E ≃L[𝕜] F :=
  .equivOfInverse (fderiv 𝕜 e x) (fderiv 𝕜 e.symm (e x))
    (e.leftInverse_fderiv hx hf hg)
    (by simpa only [Function.RightInverse, symm_symm, e.left_inv hx] using
      e.symm.leftInverse_fderiv (e.map_source hx) hg (by simpa [e.left_inv hx] using hf))
end
variable [NormedSpace ℝ E] [NormedSpace ℝ F] {x : E}
section
variable [IsSmoothModel E] [IsSmoothModel F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (e : RegChart k E F)
public def fderivEquiv (hx : x ∈ e.source) : E ≃L[ℝ] F :=
  e.fderivEquivOf hx (e.regAt hx).differentiableAt
    (e.symm_regAt (e.map_source hx)).differentiableAt
lemma fderivEquiv_eq (hx : x ∈ e.source) :
    (e.fderivEquiv hx).toContinuousLinearMap = fderiv ℝ e x := rfl
end
variable [NormedSpace ℂ E] [NormedSpace ℂ F] [IsHolModel E] [IsHolModel F]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] (e : Chart E F)
public def fderivEquivC (hx : x ∈ e.source) : E ≃L[ℂ] F :=
  e.fderivEquivOf hx (e.regAt hx).analyticAt.differentiableAt
    (e.symm_regAt (e.map_source hx)).analyticAt.differentiableAt
lemma fderivEquivC_eq (hx : x ∈ e.source) :
    (e.fderivEquivC hx).toContinuousLinearMap = fderiv ℂ e x := rfl
end RegChart
namespace Chart
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℂ E] [NormedSpace ℂ F]
  [IsHolModel E] [IsHolModel F] (L : E ≃L[ℂ] F)
public def ofCLE : Chart E F :=
  RegChart.ofHomeomorph L.toHomeomorph (fun _ => regAt_cle L) (fun _ => regAt_cle L.symm)
@[simp] lemma ofCLE_source : (ofCLE L).source = univ := rfl
@[simp] lemma ofCLE_target : (ofCLE L).target = univ := rfl
@[simp] lemma coe_ofCLE : ⇑(ofCLE L) = L := rfl
@[simp] lemma coe_ofCLE_symm : ⇑(ofCLE L).symm = L.symm := rfl
end Chart
end
public def HasDim (x : X) (n : ℕ) : Prop :=
  ∃ e : Chart X (Cn n), x ∈ e.source
public class CManifold (X : Type*) [TopologicalSpace X] [Plots X] : Prop where
  exists_dim (x : X) : ∃ n, HasDim x n
public def PureDim (X : Type*) [TopologicalSpace X] [Plots X] (n : ℕ) : Prop :=
  ∀ x : X, HasDim x n
public def cdim (x : X) : ℕ :=
  open scoped Classical in
  if h : ∃ n, HasDim x n then h.choose else 0
variable {n m : ℕ}
lemma PureDim.cManifold (h : PureDim X n) : CManifold X :=
  ⟨fun x => ⟨n, h x⟩⟩
lemma HasDim.eventually (h : HasDim x n) : ∀ᶠ z in 𝓝 x, HasDim z n := by
  obtain ⟨e,hx⟩ := h
  exact (e.open_source.eventually_mem hx).mono fun _ hz => ⟨e,hz⟩
lemma RegChart.hasDim_iff (e : Chart X Y) (hx : x ∈ e.source) :
    HasDim (e x) n ↔ HasDim x n := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨e.trans f, ?_⟩
    rw [e.trans_source]
    exact ⟨hx,hf⟩
  · rintro ⟨f,hf⟩
    refine ⟨e.symm.trans f, ?_⟩
    rw [RegChart.trans_source]
    exact ⟨e.map_source hx, mem_preimage.mpr (by rwa [e.left_inv hx])⟩
lemma HasDim.unique (hn : HasDim x n) (hm : HasDim x m) : n = m := by
  obtain ⟨e,hx⟩ := hn
  obtain ⟨f,hf⟩ := (e.hasDim_iff hx).mpr hm
  simpa only [Cn, Module.finrank_pi, Fintype.card_fin] using
    (f.fderivEquivC hf).toLinearEquiv.finrank_eq
lemma HasDim.cdim_eq (h : HasDim x n) : cdim x = n := by
  have he : ∃ n, HasDim x n := ⟨n,h⟩
  rw [cdim, dif_pos he]
  exact he.choose_spec.unique h
lemma hasDim_cdim [CManifold X] (x : X) : HasDim x (cdim x) := by
  obtain ⟨n,hn⟩ := CManifold.exists_dim x
  rwa [hn.cdim_eq]
lemma cdim_eventually [CManifold X] (x : X) : ∀ᶠ z in 𝓝 x, cdim z = cdim x :=
  (hasDim_cdim x).eventually.mono fun _ hz => hz.cdim_eq
lemma hasDim_iff [CManifold X] : HasDim x n ↔ cdim x = n :=
  ⟨HasDim.cdim_eq, fun h => h ▸ hasDim_cdim x⟩
section Model
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [Plots E] [IsHolModel E] [FiniteDimensional ℂ E]
lemma pureDim_model : PureDim E (Module.finrank ℂ E) :=
  fun x => ⟨Chart.ofCLE (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv, mem_univ x⟩
public instance (priority := 100) : CManifold E :=
  (pureDim_model E).cManifold
lemma cdim_model (x : E) : cdim x = Module.finrank ℂ E := (pureDim_model E x).cdim_eq
end Model
lemma pureDim_cn (n : ℕ) : PureDim (Cn n) n :=
  fun x => ⟨RegChart.refl _ _, mem_univ x⟩
lemma pureDim_complex : PureDim ℂ 1 := by simpa using pureDim_model ℂ
lemma HasDim.prod (hx : HasDim x n) (hy : HasDim y m) : HasDim (x,y) (n+m) := by
  obtain ⟨e,hx⟩ := hx
  obtain ⟨f,hy⟩ := hy
  apply ((e.prod f).hasDim_iff (x := (x,y)) ⟨hx,hy⟩).mp
  have hd : PureDim (Cn n × Cn m) (n + m) := by
    simpa only [Cn, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin] using
      pureDim_model (Cn n × Cn m)
  exact hd _
lemma PureDim.prod (h : PureDim X n) (h' : PureDim Y m) : PureDim (X × Y) (n+m) :=
  fun z => (h z.1).prod (h' z.2)
public instance [CManifold X] [CManifold Y] : CManifold (X × Y) :=
  ⟨fun z => ⟨_, (hasDim_cdim z.1).prod (hasDim_cdim z.2)⟩⟩
lemma cdim_prod [CManifold X] [CManifold Y] (z : X × Y) :
    cdim z = cdim z.1 + cdim z.2 :=
  ((hasDim_cdim z.1).prod (hasDim_cdim z.2)).cdim_eq
lemma hasDim_subtype {s : Set X} {x : s} (hs : s ∈ 𝓝 (x : X)) :
    HasDim x n ↔ HasDim (x : X) n :=
  ((Chart.subtype s ⟨_,x.2⟩).hasDim_iff (x := x) (mem_interior_iff_mem_nhds.mpr hs)).symm
lemma PureDim.subtype (h : PureDim X n) {s : Set X} (hs : IsOpen s) : PureDim s n :=
  fun x => (hasDim_subtype (hs.mem_nhds x.2)).mpr (h x)
lemma cManifold_subtype [CManifold X] {s : Set X} (hs : IsOpen s) : CManifold s :=
  ⟨fun x => ⟨_, (hasDim_subtype (hs.mem_nhds x.2)).mpr (hasDim_cdim _)⟩⟩
public instance [CManifold X] (s : TopologicalSpace.Opens X) : CManifold s :=
  cManifold_subtype s.isOpen
end OAI.NumberTheory.Transcendence.Analytic
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.SolMaps ===
section
section
noncomputable section
open Topology Filter
namespace OAI.NumberTheory.Transcendence.Sol
variable {R A B L : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing L]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
section Restrict
variable {ι : R →+* L}
variable (A) in
public def restrict (q : Sol ι B) : Sol ι A := q.comp (IsScalarTower.toAlgHom R A B)
@[simp] theorem restrict_apply (q : Sol ι B) (a : A) :
    q.restrict A a = q (algebraMap _ _ a) := rfl
variable (A) in
theorem continuous_restrict [TopologicalSpace L] : Continuous (restrict A (ι := ι) (B := B)) :=
  continuous_comp _
variable (A) in
public def restrictC [TopologicalSpace L] : C(Sol ι B, Sol ι A) :=
  ⟨_, continuous_restrict A⟩
@[simp] theorem coe_restrictC [TopologicalSpace L] :
    ⇑(restrictC A (ι := ι) (B := B)) = (restrict A : _ → Sol ι A) := rfl
theorem restrict_injective (S : Submonoid A) [IsLocalization S B] :
    Function.Injective (restrict A (ι := ι) (B := B)) := by
  intro q r h
  apply Sol.ext
  apply DFunLike.congr_fun (f := q.toRingHom) (g := r.toRingHom)
  apply IsLocalization.ringHom_ext S
  exact congrArg toRingHom h
end Restrict
section Away
variable (B) {ι : R →+* L} (s : A) [IsLocalization.Away s B]
public def liftAway (q : Sol ι A) (h : IsUnit (q s)) : Sol ι B :=
  ⟨IsLocalization.Away.lift s (g := q.toRingHom) h, fun a => by
    rw [IsScalarTower.algebraMap_apply R A B, IsLocalization.Away.lift_eq]
    exact q.commutes a⟩
@[simp] theorem liftAway_apply (q : Sol ι A) (h) (a : A) :
    q.liftAway B s h (algebraMap A B a) = q a :=
  IsLocalization.Away.lift_eq s (g := q.toRingHom) h a
@[simp] theorem restrict_liftAway (q : Sol ι A) (h) :
    (q.liftAway B s h).restrict A = q :=
  Sol.ext (liftAway_apply B s q h)
variable {B}
theorem restrict_isUnit (q : Sol ι B) : IsUnit (q.restrict A s) :=
  (IsLocalization.Away.algebraMap_isUnit (S := B) s).map q
theorem range_restrict_away :
    Set.range (restrict A (ι := ι) (B := B)) = {x | IsUnit (x s)} :=
  Set.ext fun x => ⟨by rintro ⟨q,rfl⟩; exact q.restrict_isUnit s,
    fun h => ⟨x.liftAway B s h, restrict_liftAway ..⟩⟩
end Away
open Analytic
variable (A) in
theorem regAt_restrict {k : Reg} {ι : R →+* ℂ} (q : Sol ι B) :
    RegAt k (restrict A) q :=
  q.regAt_comp _
theorem regAt_restrict_iff (S : Submonoid A) [IsLocalization S B] {ι : R →+* ℂ}
    {X : Type*} [TopologicalSpace X] [Plots X] {x : X} {f : X → Sol ι B} {k : Reg} :
    RegAt k (restrict A ∘ f) x ↔ RegAt k f x := by
  refine ⟨fun h => ?_, fun h => (regAt_restrict _ _).comp h⟩
  rw [regAt_iff] at h ⊢
  filter_upwards [h] with y hy b
  obtain ⟨⟨a,s⟩,hb⟩ := IsLocalization.surj S b
  have hn (z : X) : (restrict A ∘ f) z s ≠ 0 :=
    ((IsLocalization.map_units B s).map (f z)).ne_zero
  have eq : (fun z => f z b) =
      (fun z => (restrict A ∘ f) z a / (restrict A ∘ f) z s) := by
    funext z
    rw [eq_div_iff (hn z)]
    change _ * f z _ = f z _
    rw [← map_mul]
    exact congrArg (f z) hb
  rw [eq]
  exact (hy a).div (hy s) (hn y)
section AwayComplex
variable (B) {ι : R →+* ℂ} (s : A) [IsLocalization.Away s B]
public def awayHomeo : Sol ι B ≃ₜ {x : Sol ι A | x s ≠ 0} where
  toFun q := ⟨q.restrict A, (q.restrict_isUnit s).ne_zero⟩
  invFun x := x.val.liftAway B s (isUnit_iff_ne_zero.mpr x.property)
  left_inv _ := restrict_injective (Submonoid.powers s) (restrict_liftAway ..)
  right_inv _ := Subtype.ext (restrict_liftAway ..)
  continuous_toFun := (continuous_restrict _).subtype_mk _
  continuous_invFun := by
    rw [continuous_iff_continuousAt]
    intro x
    apply RegAt.continuousAt (k := .hol)
    rw [← regAt_restrict_iff (Submonoid.powers s)]
    simpa only [Function.comp_def, restrict_liftAway] using
      (regAt_subtype_val (k := .hol) (x := x))
@[simp]
theorem val_awayHomeo (q : Sol ι B) : (awayHomeo B s q).val = q.restrict A := rfl
@[simp]
theorem restrict_awayHomeo_symm (x : {x : Sol ι A | x s ≠ 0}) :
    ((awayHomeo B s).symm x).restrict A = x.val := restrict_liftAway ..
theorem regAt_awayHomeo {k : Reg} (q : Sol ι B) :
    RegAt k (awayHomeo B s) q :=
  regAt_subtype.mpr (regAt_restrict ..)
theorem regAt_awayHomeo_symm {k : Reg} (x : {x : Sol ι A | x s ≠ 0}) :
    RegAt k (awayHomeo B s).symm x := by
  rw [← regAt_restrict_iff (Submonoid.powers s)]
  simpa only [Function.comp_def, restrict_awayHomeo_symm] using
    (regAt_subtype_val (k := k) (x := x))
theorem isOpen_away : IsOpen {x : Sol ι A | x s ≠ 0} :=
  isOpen_ne_fun (continuous_apply _) continuous_const
include s in
theorem isOpenEmbedding_restrict_away :
    IsOpenEmbedding (restrict A (ι := ι) (B := B)) :=
  (isOpen_away _).isOpenEmbedding_subtypeVal.comp (awayHomeo (ι := ι) B s).isOpenEmbedding
theorem exists_chart_away (hne : Nonempty (Sol ι B)) :
    ∃ e : Chart (Sol ι B) (Sol ι A),
      ⇑e = restrict A ∧ e.source = Set.univ ∧ e.target = {x | x s ≠ 0} := by
  let e := RegChart.ofHomeomorph (k := .hol) (awayHomeo (ι := ι) B s)
    (regAt_awayHomeo B s) (regAt_awayHomeo_symm B s)
  obtain ⟨q⟩ := hne
  refine ⟨e.trans (Chart.subtype _ ⟨_,(e q).property⟩), rfl, ?_, ?_⟩
  · erw [RegChart.trans_source, Chart.subtype_source, (isOpen_away _).interior_eq,
      Subtype.coe_preimage_self, Set.preimage_univ, Set.inter_univ]
    rfl
  · erw [RegChart.trans_target, Chart.subtype_target, (isOpen_away _).interior_eq,
      show e.target = Set.univ from rfl, Set.preimage_univ, Set.inter_univ]
end AwayComplex
section Proper
variable {ι : R →+* L}
open Polynomial
theorem isRoot_restrict {b : B} {p : A[X]} (h : aeval b p = 0) (q : Sol ι B) :
    (p.map (q.restrict A).toRingHom).IsRoot (q b) := by
  change (p.map (q.toRingHom.comp (algebraMap A B))).IsRoot (q.toRingHom b)
  rw [IsRoot, ← Polynomial.map_map, eval_map, eval₂_at_apply, eval_map,
    ← aeval_def, h, map_zero]
open scoped NNReal
private theorem continuous_cb {A R : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {ι : R →+* ℂ} {p : A[X]} (hp : p.Monic) :
    Continuous (fun q : Sol ι A => (p.map q.toRingHom).cauchyBound) := by
  simp only [cauchyBound, (hp.map _).leadingCoeff, nnnorm_one, div_one, hp.natDegree_map,
    coeff_map, coe_toRingHom]
  exact Continuous.add (Continuous.finset_sup_apply (fun i _ =>
    (continuous_apply (p.coeff i)).nnnorm)) continuous_const
variable (A) in
theorem isProperMap_restrict [Algebra.IsIntegral A B] {σ : R →+* ℂ} :
    IsProperMap (restrict A (ι := σ) (B := B)) := by
  refine isProperMap_iff_ultrafilter.mpr ⟨continuous_restrict _, ?_⟩
  intro 𝒰 x hx
  have hcoord (b : B) : ∃ z : ℂ, Tendsto (fun q => q b) (𝒰 : Filter (Sol σ B)) (𝓝 z) := by
    obtain ⟨p, hp, hb⟩ := Algebra.IsIntegral.isIntegral (R := A) b
    obtain ⟨d,hd⟩ := exists_gt (p.map x.toRingHom).cauchyBound
    have hd' : ∀ᶠ q in (𝒰 : Filter (Sol σ B)), (p.map (q.restrict A).toRingHom).cauchyBound < d :=
      ((continuous_cb hp).continuousAt.tendsto.comp hx).eventually (gt_mem_nhds hd)
    have hlim : ↑(𝒰.map fun q => q b) ≤ 𝓟 (Metric.closedBall (0 : ℂ) d) := by
      apply le_principal_iff.mpr
      change ∀ᶠ q in (𝒰 : Filter (Sol σ B)), dist (q b) 0 ≤ d
      filter_upwards [hd'] with q hq
      rw [dist_zero_right]
      exact NNReal.coe_le_coe.mpr
        (((isRoot_restrict hb q).norm_lt_cauchyBound (hp.map _).ne_zero).trans hq).le
    obtain ⟨z,-,hz⟩ := (isCompact_closedBall ..).ultrafilter_le_nhds _ hlim
    exact ⟨z,hz⟩
  choose z hz using hcoord
  let q : Sol σ B :=
    { toFun := z
      map_add' := fun a b => tendsto_nhds_unique_of_eventuallyEq (hz _) ((hz a).add (hz b))
        (.of_forall fun q => map_add q _ _)
      map_mul' := fun a b => tendsto_nhds_unique_of_eventuallyEq (hz _) ((hz a).mul (hz b))
        (.of_forall fun q => map_mul q _ _)
      map_zero' := tendsto_nhds_unique_of_eventuallyEq (hz _) tendsto_const_nhds
        (.of_forall fun q => map_zero q)
      map_one' := tendsto_nhds_unique_of_eventuallyEq (hz _) tendsto_const_nhds
        (.of_forall fun q => map_one q)
      commutes' := fun _ => tendsto_nhds_unique_of_eventuallyEq (hz _) tendsto_const_nhds
        (.of_forall fun q => q.commutes _) }
  refine ⟨q, Sol.ext fun a => tendsto_nhds_unique (hz (algebraMap A B a))
    ((continuous_apply a).continuousAt.tendsto.comp hx), ?_⟩
  exact tendsto_id'.mp (isEmbedding.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr hz))
end Proper
section Fiber
variable (B) {ι : R →+* L}
public def restrictFiberEquiv (p : Sol ι A) :
    {q : Sol ι B // q.restrict A = p} ≃ Sol p.toRingHom B where
  toFun q := ⟨q.val.toRingHom, fun a => DFunLike.congr_fun q.property a⟩
  invFun q := ⟨⟨q.toRingHom, fun r => by
    rw [IsScalarTower.algebraMap_apply R A B, q.commutes']
    exact p.commutes r⟩, Sol.ext fun a => q.commutes a⟩
  left_inv _ := rfl
  right_inv _ := rfl
theorem finite_restrictFiber [Module.Finite A B] {K : Type*} [Field K]
    {σ : R →+* K} (p : Sol σ A) :
    {q : Sol σ B | q.restrict A = p}.Finite := by
  let := p.toRingHom.toAlgebra
  exact Set.finite_coe_iff.mp (Finite.of_equiv (B →ₐ[A] K)
    ((restrictFiberEquiv B p).trans equivAlgHom).symm)
end Fiber
section Poly
open Polynomial
public def polynomialEquiv (ι : R →+* L) : Sol ι R[X] ≃ L where
  toFun p := p X
  invFun z := ⟨eval₂RingHom ι z, fun a => by rw [Polynomial.algebraMap_eq]; simp⟩
  right_inv z := eval₂_X ..
  left_inv p := by
    apply Sol.ext
    change ∀ a, (eval₂RingHom ι (p X)) a = p.toRingHom a
    apply DFunLike.congr_fun
    apply Polynomial.ringHom_ext
    · intro a; simpa [Polynomial.algebraMap_eq] using (p.commutes a).symm
    · simp
@[simp] theorem polynomialEquiv_apply (ι : R →+* L) (p) : polynomialEquiv ι p = p X := rfl
@[simp] theorem polynomialEquiv_symm_apply (ι : R →+* L) (z) (a : R[X]) :
    (polynomialEquiv ι).symm z a = a.eval₂ ι z := rfl
theorem regAt_polynomialEquiv_symm {k : Reg} (ι : R →+* ℂ) (z) :
    RegAt k (polynomialEquiv ι).symm z := by
  refine regAt_iff.mpr <| .of_forall fun w a => ?_
  induction a using Polynomial.induction_on' with
  | monomial =>
    simp only [polynomialEquiv_symm_apply, eval₂_monomial]
    exact regAt_const.mul (regAt_id.pow _)
  | add a b ha hb => simp only [map_add]; exact ha.add hb
public def polynomialHomeo (ι : R →+* ℂ) : Sol ι R[X] ≃ₜ ℂ where
  toEquiv := polynomialEquiv ι
  continuous_toFun := continuous_apply _
  continuous_invFun := continuous_iff_continuousAt.mpr fun z =>
    (regAt_polynomialEquiv_symm (k := .hol) ι z).continuousAt
@[simp] theorem polynomialHomeo_apply (ι : R →+* ℂ) (p) : polynomialHomeo ι p = p X := rfl
@[simp] theorem polynomialHomeo_symm_apply (ι : R →+* ℂ) (z) (a : R[X]) :
    (polynomialHomeo ι).symm z a = a.eval₂ ι z := rfl
end Poly
end OAI.NumberTheory.Transcendence.Sol
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.An.Immersion ===
section
section
noncomputable section
open Filter Topology Function
namespace OAI.NumberTheory.Transcendence.Analytic
variable {X Y Z W : Type*}
  [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
  [TopologicalSpace Z] [Plots Z] [TopologicalSpace W] [Plots W]
public structure HolImmersionAt (f : X → Y) (x : X) : Prop where
  holAt : HolAt f x
  exists_retract : ∃ g, HolAt g (f x) ∧ g ∘ f =ᶠ[𝓝 x] id
public def HolImmersion (f : X → Y) : Prop :=
  ∀ x, HolImmersionAt f x
public structure HolEmbedding (f : X → Y) : Prop where
  holImmersion : HolImmersion f
  isEmbedding : IsEmbedding f
public structure HolIsoAt (f : X → Y) (x : X) : Prop where
  holAt : HolAt f x
  exists_inverse : ∃ g, HolAt g (f x) ∧ g ∘ f =ᶠ[𝓝 x] id ∧ f ∘ g =ᶠ[𝓝 (f x)] id
variable {f f' : X → Y} {g : Y → Z} {x : X} {y : Y} {z : Z}
private theorem regAt_prodMap {p : Z → W} {k : Reg} (hf : OAI.NumberTheory.Transcendence.Analytic.RegAt k f x) (hp : OAI.NumberTheory.Transcendence.Analytic.RegAt k p z) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (Prod.map f p) (x,z) :=
  (hf.comp regAt_fst).prodMk (hp.comp regAt_snd)
namespace HolImmersionAt
theorem of_comp (hg : HolAt g (f x)) (hf : HolAt f x)
    (h : HolImmersionAt (g ∘ f) x) : HolImmersionAt f x :=
  ⟨hf, let ⟨_,hr,e⟩ := h.exists_retract; ⟨_,hr.comp (f := g) hg,e⟩⟩
protected theorem id : HolImmersionAt id x := ⟨regAt_id,_,regAt_id,.rfl⟩
theorem congr (h : HolImmersionAt f x) (e : f =ᶠ[𝓝 x] f') : HolImmersionAt f' x :=
  ⟨h.holAt.congr e, let ⟨r,hr,he⟩ := h.exists_retract
                    ⟨r,e.self_of_nhds ▸ hr,(e.symm.fun_comp r).trans he⟩⟩
theorem comp (hg : HolImmersionAt g (f x)) (hf : HolImmersionAt f x) :
    HolImmersionAt (g ∘ f) x := by
  obtain ⟨r,hr,er⟩ := hf.exists_retract
  obtain ⟨s,hs,es⟩ := hg.exists_retract
  refine ⟨hg.holAt.comp hf.holAt, r ∘ s, OAI.NumberTheory.Transcendence.Analytic.RegAt.comp ?_ hs,
    ((es.comp_tendsto hf.holAt.continuousAt).fun_comp r).trans er⟩
  rwa [show s ((g ∘ f) x) = _ from es.self_of_nhds]
theorem eventually (h : HolImmersionAt f x) : ∀ᶠ u in 𝓝 x, HolImmersionAt f u := by
  obtain ⟨r,hr,e⟩ := h.exists_retract
  filter_upwards [h.holAt.eventually, h.holAt.continuousAt.tendsto.eventually hr.eventually,
    eventually_eventually_nhds.mpr e] with _ h k e
  exact ⟨h,r,k,e⟩
theorem injOn (h : HolImmersionAt f x) : ∃ s ∈ 𝓝 x, Set.InjOn f s :=
  let ⟨r,_,e⟩ := h.exists_retract
  ⟨_,e,fun _ hx _ hy hxy => hx.symm.trans ((congrArg r hxy).trans hy)⟩
theorem regAt_comp_iff {p : Z → X} {k : Reg} (h : HolImmersionAt f (p z))
    (hp : ContinuousAt p z) : OAI.NumberTheory.Transcendence.Analytic.RegAt k (f ∘ p) z ↔ OAI.NumberTheory.Transcendence.Analytic.RegAt k p z := by
  obtain ⟨r,hr,e⟩ := h.exists_retract
  exact ⟨fun h' => (hr.of_holAt.comp (f := f ∘ p) h').congr (e.comp_tendsto hp),
    fun h' => h.holAt.of_holAt.comp h'⟩
theorem prodMk (h : HolImmersionAt f x) {p : X → Z} (hp : HolAt p x) :
    HolImmersionAt (fun u => (f u, p u)) x :=
  of_comp regAt_fst (h.holAt.prodMk hp) h
theorem prodMap (h : HolImmersionAt f x) {p : Z → W} (hp : HolImmersionAt p z) :
    HolImmersionAt (Prod.map f p) (x,z) := by
  obtain ⟨r,hr,er⟩ := h.exists_retract
  obtain ⟨s,hs,es⟩ := hp.exists_retract
  refine ⟨regAt_prodMap h.holAt hp.holAt, Prod.map r s, regAt_prodMap hr hs, ?_⟩
  filter_upwards [continuous_fst.continuousAt.tendsto.eventually er,
    continuous_snd.continuousAt.tendsto.eventually es] with _ e e'
  exact Prod.ext e e'
end HolImmersionAt
namespace HolImmersion
theorem holAt (h : HolImmersion f) (x : X) : HolAt f x := (h x).holAt
theorem continuous (h : HolImmersion f) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (h.holAt x).continuousAt
theorem isLocallyInjective (h : HolImmersion f) : IsLocallyInjective f :=
  isLocallyInjective_iff_nhds.mpr fun x => (h x).injOn
protected theorem id : HolImmersion (id : X → X) := fun _ => .id
theorem comp (hg : HolImmersion g) (hf : HolImmersion f) : HolImmersion (g ∘ f) :=
  fun _ => (hg _).comp (hf _)
theorem holEmbedding [CompactSpace X] [T2Space Y] (h : HolImmersion f)
    (hi : Injective f) : HolEmbedding f :=
  ⟨h, (h.continuous.isClosedEmbedding hi).isEmbedding⟩
end HolImmersion
namespace HolEmbedding
theorem holAt (h : HolEmbedding f) (x : X) : HolAt f x := h.holImmersion.holAt x
theorem continuous (h : HolEmbedding f) : Continuous f := h.isEmbedding.continuous
theorem injective (h : HolEmbedding f) : Injective f := h.isEmbedding.injective
protected theorem id : HolEmbedding (id : X → X) := ⟨.id, .id⟩
theorem comp (hg : HolEmbedding g) (hf : HolEmbedding f) : HolEmbedding (g ∘ f) :=
  ⟨hg.holImmersion.comp hf.holImmersion, hg.isEmbedding.comp hf.isEmbedding⟩
theorem regAt_comp_iff {p : Z → X} {k : Reg} (h : HolEmbedding f) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (f ∘ p) z ↔ OAI.NumberTheory.Transcendence.Analytic.RegAt k p z :=
  ⟨fun h' => ((h.holImmersion _).regAt_comp_iff
      (h.isEmbedding.continuousAt_iff.mpr h'.continuousAt)).mp h',
   fun h' => (h.holAt _).of_holAt.comp h'⟩
theorem of_comp (hg : ∀ y, HolAt g y) (hf : ∀ x, HolAt f x)
    (h : HolEmbedding (g ∘ f)) : HolEmbedding f := by
  have he : HolImmersion f := fun _ => .of_comp (hg _) (hf _) (h.holImmersion _)
  exact ⟨he, .of_comp he.continuous
    (continuous_iff_continuousAt.mpr fun y => (hg y).continuousAt) h.isEmbedding⟩
theorem comp_iff (hg : HolEmbedding g) :
    HolEmbedding (g ∘ f) ↔ HolEmbedding f :=
  ⟨fun h => .of_comp hg.holAt (fun x => hg.regAt_comp_iff.mp (h.holAt x)) h, hg.comp⟩
theorem prodMk (h : HolEmbedding f) {p : X → Z} (hp : ∀ x, HolAt p x) :
    HolEmbedding (fun u => (f u, p u)) :=
  of_comp (fun _ => regAt_fst) (fun x => (h.holAt x).prodMk (hp x)) h
theorem prodMap (h : HolEmbedding f) {p : Z → W} (hp : HolEmbedding p) :
    HolEmbedding (Prod.map f p) :=
  ⟨fun _ => (h.holImmersion _).prodMap (hp.holImmersion _), h.isEmbedding.prodMap hp.isEmbedding⟩
end HolEmbedding
namespace HolIsoAt
theorem holImmersionAt (h : HolIsoAt f x) : HolImmersionAt f x :=
  ⟨h.holAt, let ⟨_,hr,e,_⟩ := h.exists_inverse; ⟨_,hr,e⟩⟩
theorem map_nhds_eq (h : HolIsoAt f x) : map f (𝓝 x) = 𝓝 (f x) := by
  obtain ⟨g,hg,e,e'⟩ := h.exists_inverse
  have eg : Tendsto g (𝓝 (f x)) (𝓝 x) :=
    hg.continuousAt.tendsto.trans_eq (congrArg nhds e.self_of_nhds)
  refine le_antisymm h.holAt.continuousAt ?_
  simpa only [map_map, map_congr e', map_id] using map_mono (m := f) eg
theorem of_map_nhds (h : HolImmersionAt f x) (hm : 𝓝 (f x) ≤ map f (𝓝 x)) :
    HolIsoAt f x := by
  obtain ⟨g,hg,e⟩ := h.exists_retract
  refine ⟨h.holAt,g,hg,e,?_⟩
  apply Eventually.filter_mono hm
  exact eventually_map.mpr (e.fun_comp f)
protected theorem id : HolIsoAt id x := of_map_nhds .id (by simp)
theorem congr (h : HolIsoAt f x) (e : f =ᶠ[𝓝 x] f') : HolIsoAt f' x :=
  of_map_nhds (h.holImmersionAt.congr e)
    (by rw [← e.self_of_nhds, ← map_congr e, h.map_nhds_eq])
theorem comp (hg : HolIsoAt g (f x)) (hf : HolIsoAt f x) :
    HolIsoAt (g ∘ f) x :=
  of_map_nhds (hg.holImmersionAt.comp hf.holImmersionAt)
    (by rw [← map_map, hf.map_nhds_eq, hg.map_nhds_eq]; exact le_rfl)
theorem exists_chart_subset {s : Set X} (h : HolIsoAt f x) (hs : s ∈ 𝓝 x) :
    ∃ e : Chart X Y, x ∈ e.source ∧ ⇑e = f ∧ e.source ⊆ s := by
  obtain ⟨g,hg,e,e'⟩ := h.exists_inverse
  obtain ⟨U,hU,oU,hx⟩ := mem_nhds_iff.mp (inter_mem hs (e.and h.holAt.eventually))
  obtain ⟨V,hV,oV,hy⟩ := mem_nhds_iff.mp (e'.and hg.eventually)
  refine ⟨RegChart.ofPartialEquiv {
    toFun := f
    invFun := g
    source := U ∩ f ⁻¹' V
    target := V ∩ g ⁻¹' U
    map_source' := fun _ h => ⟨h.2, show (g ∘ f) _ ∈ U by rw [(hU h.1).2.1]; exact h.1⟩
    map_target' := fun _ h => ⟨h.2, show (f ∘ g) _ ∈ V by rw [(hV h.1).1]; exact h.1⟩
    left_inv' := fun _ h => (hU h.1).2.1
    right_inv' := fun _ h => (hV h.1).1
  } ?_ ?_ (fun _ h => (hU h.1).2.2) (fun _ h => (hV h.1).2), ⟨hx,hy⟩,rfl,
    fun _ h => (hU h.1).1⟩
  · exact ContinuousOn.isOpen_inter_preimage
      (fun _ h => (hU h).2.2.continuousAt.continuousWithinAt) oU oV
  · exact ContinuousOn.isOpen_inter_preimage
      (fun _ h => (hV h).2.continuousAt.continuousWithinAt) oV oU
theorem exists_chart (h : HolIsoAt f x) : ∃ e : Chart X Y, x ∈ e.source ∧ ⇑e = f :=
  let ⟨e,a,b,_⟩ := h.exists_chart_subset univ_mem
  ⟨e,a,b⟩
end HolIsoAt
theorem RegChart.holIsoAt (e : Chart X Y) (hx : x ∈ e.source) : HolIsoAt e x :=
  ⟨e.regAt hx, e.symm, e.symm_regAt (e.map_source hx), e.eventually_left_inv hx,
    e.eventually_right_inv (e.map_source hx)⟩
namespace HolIsoAt
theorem hasDim_iff {n : ℕ} (h : HolIsoAt f x) : HasDim x n ↔ HasDim (f x) n := by
  obtain ⟨e,hx,rfl⟩ := h.exists_chart
  exact (e.hasDim_iff hx).symm
theorem cdim_eq (h : HolIsoAt f x) : cdim x = cdim (f x) := by
  by_cases hx : ∃ n, HasDim x n
  · obtain ⟨n,hx⟩ := hx
    rw [hx.cdim_eq, (h.hasDim_iff.mp hx).cdim_eq]
  · have hy : ¬ ∃ n, HasDim (f x) n := by simpa only [h.hasDim_iff] using hx
    rw [cdim, cdim, dif_neg hx, dif_neg hy]
theorem eventually (h : HolIsoAt f x) : ∀ᶠ u in 𝓝 x, HolIsoAt f u := by
  obtain ⟨e,hx,rfl⟩ := h.exists_chart
  exact (e.open_source.eventually_mem hx).mono fun _ => e.holIsoAt
theorem regAt_comp_iff {k : Reg} (h : HolIsoAt f x) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (g ∘ f) x ↔ OAI.NumberTheory.Transcendence.Analytic.RegAt k g (f x) := by
  obtain ⟨e,hx,rfl⟩ := h.exists_chart
  exact e.regAt_comp_iff (Reg.le_hol _) hx
theorem symm {r : Y → X} (h : HolIsoAt f x) (hr : r ∘ f =ᶠ[𝓝 x] id) :
    HolIsoAt r (f x) := by
  obtain ⟨e,hx,rfl⟩ := h.exists_chart
  refine (e.symm.holIsoAt (e.map_source hx)).congr ?_
  rw [← h.map_nhds_eq, EventuallyEq, eventually_map]
  filter_upwards [e.eventually_left_inv hx, hr] with _ a b using a.trans b.symm
theorem exists_symm (h : HolIsoAt f x) :
    ∃ r, HolIsoAt r (f x) ∧ r ∘ f =ᶠ[𝓝 x] id ∧ f ∘ r =ᶠ[𝓝 (f x)] id :=
  let ⟨r,_,l,t⟩ := h.exists_inverse
  ⟨r,h.symm l,l,t⟩
theorem prodMap (h : HolIsoAt f x) {p : Z → W} (hp : HolIsoAt p z) :
    HolIsoAt (Prod.map f p) (x,z) := by
  obtain ⟨e,hx,rfl⟩ := h.exists_chart
  obtain ⟨e',hz,rfl⟩ := hp.exists_chart
  exact (e.prod e').holIsoAt ⟨hx,hz⟩
theorem holImmersionAt_comp_iff (h : HolIsoAt f x) :
    HolImmersionAt (g ∘ f) x ↔ HolImmersionAt g (f x) := by
  obtain ⟨r,hr,l,t⟩ := h.exists_symm
  have lr : r (f x) = x := l.self_of_nhds
  refine ⟨fun hg => (HolImmersionAt.comp (g := g ∘ f) ?_ hr.holImmersionAt).congr (t.fun_comp g),
    fun hg => hg.comp h.holImmersionAt⟩
  rwa [lr]
theorem comp_iff (h : HolIsoAt f x) :
    HolIsoAt (g ∘ f) x ↔ HolIsoAt g (f x) :=
  ⟨fun hg => of_map_nhds (h.holImmersionAt_comp_iff.mp hg.holImmersionAt)
    (by rw [← h.map_nhds_eq, map_map, hg.map_nhds_eq]; exact le_rfl),
   fun hg => hg.comp h⟩
theorem postcomp_iff (h : HolIsoAt g (f x)) (hf : ContinuousAt f x) :
    HolIsoAt (g ∘ f) x ↔ HolIsoAt f x := by
  obtain ⟨r,hr,l,t⟩ := h.exists_symm
  exact ⟨fun hg => (hr.comp (f := g ∘ f) hg).congr (l.comp_tendsto hf), h.comp⟩
theorem isLocalHomeomorph (h : ∀ x, HolIsoAt f x) : IsLocalHomeomorph f := by
  intro x
  obtain ⟨e,hx,rfl⟩ := (h x).exists_chart
  exact ⟨e.toOpenPartialHomeomorph,hx,rfl⟩
theorem subtype_val {s : Set X} {p : s} (h : s ∈ 𝓝 (p : X)) :
    HolIsoAt Subtype.val p :=
  (Chart.subtype s ⟨_,p.2⟩).holIsoAt (mem_interior_iff_mem_nhds.mpr h)
theorem ofHomeomorph (e : X ≃ₜ Y) (he : HolAt e x) (hs : HolAt e.symm (e x)) :
    HolIsoAt e x :=
  ⟨he, e.symm, hs, .of_forall (e.symm_apply_apply), .of_forall (e.apply_symm_apply)⟩
end HolIsoAt
theorem HolEmbedding.subtype_val {s : Set X} (hs : IsOpen s) :
    HolEmbedding (Subtype.val : s → X) :=
  ⟨fun p => (HolIsoAt.subtype_val (hs.mem_nhds p.2)).holImmersionAt, .subtypeVal⟩
theorem HolEmbedding.ofHomeomorph (e : X ≃ₜ Y) (he : ∀ x, HolAt e x)
    (hs : ∀ y, HolAt e.symm y) : HolEmbedding e :=
  ⟨fun _ => (HolIsoAt.ofHomeomorph e (he _) (hs _)).holImmersionAt, e.isEmbedding⟩
theorem HolEmbedding.holIsoAt_range (h : HolEmbedding f) (x : X) :
    HolIsoAt h.isEmbedding.toHomeomorph x :=
  .of_map_nhds
    (.of_comp regAt_subtype_val (regAt_subtype.mpr (h.holAt x)) (h.holImmersion x))
    (Homeomorph.map_nhds_eq _ x).ge
end OAI.NumberTheory.Transcendence.Analytic
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.An.Basic ===
section
section
noncomputable section
open CategoryTheory Topology
namespace AlgebraicGeometry
variable {X Y Z S S' : Scheme.{0}}
namespace Scheme.pt
public abbrev affineComplexTopology (R : Type) [CommRing R] : TopologicalSpace ((Sp R).pt ℂ) :=
  .induced (fun x => (x.toRingHom : R → ℂ)) inferInstance
public instance complexTopology : TopologicalSpace (X.pt ℂ) :=
  ⨆ (R : Type) (_ : CommRing R) (g : Sp R ⟶ X),
    .coinduced g.pt (affineComplexTopology R)
private theorem isOpen_aux_iff {t : Set (X.pt ℂ)} :
    IsOpen t ↔ ∀ (R : Type) [CommRing R] (g : Sp R ⟶ X),
      IsOpen[affineComplexTopology R] (g.pt ⁻¹' t) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]
theorem complexTopology_affine (R : Type) [CommRing R] :
    (complexTopology (X := Sp R)) = affineComplexTopology R := by
  ext t
  rw [isOpen_aux_iff]
  constructor
  · intro h
    have hid : (Scheme.Hom.pt (𝟙 (Sp R)) : (Sp R).pt ℂ → _) = id := funext pt_id
    simpa only [hid, Set.preimage_id] using h R (𝟙 _)
  · intro ht A inst g
    let := affineComplexTopology A
    let := affineComplexTopology R
    suffices Continuous[affineComplexTopology A, affineComplexTopology R] g.pt from
      ht.preimage this
    rw [affineComplexTopology, affineComplexTopology, continuous_induced_rng]
    rw [← Sp.map_pre g]
    simp only [Function.comp_def, Sp.map_pt, Sp.toRingHom_pt, continuous_pi_iff]
    intro r
    exact (continuous_apply (Sp.pre g r)).comp continuous_induced_dom
theorem isOpen_complex_iff {t : Set (X.pt ℂ)} :
    IsOpen t ↔ ∀ (R : Type) [CommRing R] (g : Sp R ⟶ X), IsOpen (g.pt ⁻¹' t) := by
  rw [isOpen_aux_iff]
  apply forall_congr' fun R => forall_congr' fun _ => forall_congr' fun g => ?_
  rw [← complexTopology_affine]
end Scheme.pt
theorem Scheme.Hom.continuous_pt (f : X ⟶ Y) : Continuous (f.pt : X.pt ℂ → _) := by
  refine continuous_def.2 fun t ht => Scheme.pt.isOpen_complex_iff.mpr fun R _ g => ?_
  have h : f.pt ∘ g.pt = ((OAI.c g f).pt : (Sp R).pt ℂ → _) :=
    funext fun x => (pt.pt_comp g f x).symm
  rw [← Set.preimage_comp, h]
  exact Scheme.pt.isOpen_complex_iff.mp ht R (OAI.c g f)
namespace Sp
variable (R : Type) [CommRing R]
theorem isEmbedding_toRingHom : IsEmbedding
    (fun x : (Sp R).pt ℂ => (x.toRingHom : R → ℂ)) := by
  refine ⟨⟨Scheme.pt.complexTopology_affine R⟩, fun x y h => ?_⟩
  exact Sp.ptEquiv.injective (DFunLike.coe_injective h)
theorem continuous_toRingHom_apply (r : R) :
    Continuous (fun x : (Sp R).pt ℂ => x.toRingHom r) :=
  (continuous_apply _).comp (isEmbedding_toRingHom R).continuous
variable {R}
theorem continuous_toRingHom {T : Type*} [TopologicalSpace T] {x : T → (Sp R).pt ℂ}
    (h : Continuous x) (r : R) : Continuous (fun t => (x t).toRingHom r) :=
  (continuous_toRingHom_apply R r).comp h
theorem continuous_point_iff {T : Type*} [TopologicalSpace T] {x : T → (Sp R).pt ℂ} :
    Continuous x ↔ ∀ r : R, Continuous (fun t => (x t).toRingHom r) :=
  (isEmbedding_toRingHom R).continuous_iff.trans continuous_pi_iff
theorem continuous_pt_iff {T : Type*} [TopologicalSpace T] {x : T → R →+* ℂ} :
    Continuous (fun t => pt (x t)) ↔ ∀ r : R, Continuous (fun t => x t r) := by
  rw [continuous_point_iff]
  simp only [toRingHom_pt]
theorem continuous_pt {T : Type*} [TopologicalSpace T] {x : T → R →+* ℂ}
    (h : ∀ r : R, Continuous (fun t => x t r)) : Continuous (fun t => pt (x t)) :=
  continuous_pt_iff.mpr h
end Sp
namespace Scheme.Hom
public abbrev An (π : X ⟶ S) (s : S.pt ℂ) : Type := {x : X.pt ℂ // π.pt x = s}
variable (f : X ⟶ Y) {π : X ⟶ S} {s : S.pt ℂ}
public def anOf {π' : Y ⟶ S'} {s' : S'.pt ℂ}
    (h : ∀ x : π.An s, π'.pt (f.pt x.1) = s') : π.An s → π'.An s' :=
  fun x => ⟨f.pt x.1, h x⟩
section Square
variable {π' : Y ⟶ S'} {s' : S'.pt ℂ}
  (h : ∀ x : π.An s, π'.pt (f.pt x.1) = s')
@[simp]
theorem anOf_val (x : π.An s) : (f.anOf h x).1 = f.pt x.1 := rfl
theorem continuous_anOf : Continuous (f.anOf h) :=
  (f.continuous_pt.comp continuous_subtype_val).subtype_mk _
variable (k : S ⟶ S') (w : OAI.c f π' = OAI.c π k) (hs : k.pt s = s')
public def anSq (w : OAI.c f π' = OAI.c π k) (hs : k.pt s = s') : π.An s → π'.An s' :=
  f.anOf (fun x => by rw [← pt.pt_comp, w, pt.pt_comp, x.2, hs])
@[simp]
theorem anSq_val (x : π.An s) : (f.anSq k w hs x).1 = f.pt x.1 := rfl
theorem continuous_anSq : Continuous (f.anSq k w hs) :=
  f.continuous_anOf _
end Square
section Triangle
variable {π' : Y ⟶ S} (w : OAI.c f π' = π)
public def an (w : OAI.c f π' = π) : π.An s → π'.An s :=
  f.anOf (fun x => by rw [← pt.pt_comp, w, x.2])
@[simp]
theorem an_val (x : π.An s) : (f.an w x).1 = f.pt x.1 := rfl
theorem continuous_an : Continuous (f.an (s := s) w) :=
  f.continuous_anOf _
theorem an_id (h : OAI.c (𝟙 X) π = π) :
    an (𝟙 X) (s := s) h = id :=
  funext fun _ => Subtype.ext (pt.pt_id _)
theorem an_comp {π'' : Z ⟶ S} (g : Y ⟶ Z) (w' : OAI.c g π'' = π') :
    (OAI.c f g).an (π := π) (π' := π'') (s := s)
        (by simp only [OAI.c, Category.assoc]; rw [w', w]) = (g.an w') ∘ (f.an w) :=
  funext fun _ => Subtype.ext (pt.pt_comp _ _ _)
end Triangle
end Scheme.Hom
end AlgebraicGeometry
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.An.Plots ===
section
section
noncomputable section
open CategoryTheory Filter Topology OAI.NumberTheory.Transcendence.Analytic
namespace AlgebraicGeometry
variable {X Y S S' : Scheme.{0}} {k : Reg}
namespace Scheme.pt
public instance complexPlots : Plots (X.pt ℂ) where
  PlotAt k _ p t :=
    ∃ (R : Type) (_ : CommRing R) (g : Sp R ⟶ X) (q : _ → (Sp R).pt ℂ),
      p =ᶠ[𝓝 t] g.pt ∘ q ∧
      OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun z => ((q z).toRingHom : R → ℂ)) t
  congr := by
    rintro _ _ _ _ _ ⟨R, i, g, q, h, hq⟩ e
    exact ⟨R, i, g, q, e.symm.trans h, hq⟩
  eventually := by
    rintro _ _ _ _ ⟨R, i, g, q, h, hq⟩
    filter_upwards [eventually_eventually_nhds.mpr h, hq.eventually] with _ e a
    exact ⟨R, i, g, q, e, a⟩
  continuousAt := by
    rintro _ _ _ t ⟨R, i, g, q, h, hq⟩
    have hc : ContinuousAt q t :=
      (Sp.isEmbedding_toRingHom R).continuousAt_iff.mpr hq.continuousAt
    exact (g.continuous_pt.continuousAt.comp hc).congr h.symm
  const := by
    intro _ _ _ c
    refine ⟨ℂ, inferInstance, c.hom, fun _ => ⟨𝟙 _⟩, .of_forall fun _ => ?_, regAt_const⟩
    exact Scheme.pt.ext (Category.id_comp _).symm
  mono := by
    rintro _ _ _ _ _ ⟨R, i, g, q, h, hq⟩ he
    exact ⟨R, i, g, q, h, hq.mono he⟩
  precomp := by
    rintro _ _ _ _ v _ ⟨R, i, g, q, h, hq⟩ hv
    exact ⟨R, i, g, q ∘ v, hv.continuousAt.tendsto.eventually h,
      hq.comp hv.regAt⟩
end Scheme.pt
namespace Scheme.Hom
theorem regAt_pt (f : X ⟶ Y) (x : X.pt ℂ) : OAI.NumberTheory.Transcendence.Analytic.RegAt k f.pt x := by
  refine Eventually.of_forall fun _ => ⟨f.continuous_pt.continuousAt, ?_⟩
  rintro _ _ _ _ _ _ ⟨R, i, g, q, h, hq⟩
  refine ⟨R, i, OAI.c g f, q, ?_, hq⟩
  filter_upwards [h] with z hz
  rw [Function.comp_apply, hz, Function.comp_apply, Function.comp_apply, pt.pt_comp]
variable (f : X ⟶ Y) {π : X ⟶ S} {s : S.pt ℂ}
theorem regAt_anOf {π' : Y ⟶ S'} {s' : S'.pt ℂ}
    (h : ∀ x : π.An s, π'.pt (f.pt x.1) = s') (x : π.An s) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (f.anOf h) x :=
  regAt_subtype.mpr ((f.regAt_pt _).comp regAt_subtype_val)
theorem regAt_anSq {π' : Y ⟶ S'} {s' : S'.pt ℂ}
    (g : S ⟶ S') (w : OAI.c f π' = OAI.c π g) (hs : g.pt s = s') (x : π.An s) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (f.anSq g w hs) x := f.regAt_anOf _ x
theorem regAt_an {π' : Y ⟶ S} (w : OAI.c f π' = π) (x : π.An s) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (f.an w) x := f.regAt_anOf _ x
end Scheme.Hom
namespace Sp
variable {R : Type} [CommRing R]
theorem regAt_toRingHom_apply (x : (Sp R).pt ℂ) (r : R) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun y => y.toRingHom r) x := by
  refine Eventually.of_forall fun _ => ⟨(continuous_toRingHom_apply R r).continuousAt, ?_⟩
  rintro _ _ _ _ _ _ ⟨A, i, g, q, h, hq⟩
  refine (hq.apply (Sp.pre g r)).plotAt.congr ?_
  filter_upwards [h] with z hz
  rw [Function.comp_apply, hz, Function.comp_apply]
  conv_rhs => rw [← Sp.map_pre g, Sp.map_pt, Sp.toRingHom_pt]
  rfl
theorem regAt_toRingHom (x : (Sp R).pt ℂ) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun y => (y.toRingHom : R → ℂ)) x :=
  regAt_pi'.mpr (Eventually.of_forall fun _ _ => regAt_toRingHom_apply _ _)
variable {T : Type*} [TopologicalSpace T] [Plots T] {t : T}
theorem regAt_point_iff {x : T → (Sp R).pt ℂ} :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k x t ↔ OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun t => ((x t).toRingHom : R → ℂ)) t := by
  refine ⟨fun hx => (regAt_toRingHom _).comp hx, fun h => ?_⟩
  filter_upwards [h.eventually] with a ha
  refine ⟨(isEmbedding_toRingHom R).continuousAt_iff.mpr ha.continuousAt, ?_⟩
  rintro _ hk _ p _ rfl hp
  exact ⟨R, inferInstance, 𝟙 _, x ∘ p,
    .of_forall fun _ => (Scheme.pt.pt_id _).symm,
    (ha.mono hk).comp hp.regAt⟩
theorem regAt_pt_iff {x : T → R →+* ℂ} :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun t => Sp.pt (x t)) t ↔ OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun t => (x t : R → ℂ)) t := by
  rw [regAt_point_iff]
  simp only [Sp.toRingHom_pt]
theorem regOn_point_iff {s : Set T} (hs : IsOpen s) {x : T → (Sp R).pt ℂ} :
    RegOn k x s ↔ ∀ r : R, RegOn k (fun t => (x t).toRingHom r) s := by
  simp only [RegOn, regAt_point_iff, regAt_pi']
  exact ⟨fun h r _ ht => (h ht).self_of_nhds r,
    fun h _ ht => (hs.eventually_mem ht).mono fun _ hu r => h r hu⟩
theorem regOn_pt_iff {s : Set T} (hs : IsOpen s) {x : T → R →+* ℂ} :
    RegOn k (fun t => Sp.pt (x t)) s ↔ ∀ r : R, RegOn k (fun t => x t r) s := by
  rw [regOn_point_iff hs]
  simp only [Sp.toRingHom_pt]
end Sp
end AlgebraicGeometry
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
    (OAI.c f g).mapOs x = (f.mapOs x).comp (g.mapOs (f x)) :=
  CommRingCat.hom_ext_iff.mp (f.stalkMap_comp g x)
@[simp] lemma id_rawMap (X : Scheme.{u}) : (𝟙 X : X ⟶ X).rawMap = RingHom.id X.Raw := by
  apply RingHom.ext
  intro s
  funext x
  exact DFunLike.congr_fun (id_mapOs x) _
@[simp] lemma comp_rawMap : (OAI.c f g).rawMap = f.rawMap.comp g.rawMap := by
  apply RingHom.ext
  intro s
  funext x
  exact DFunLike.congr_fun (f.comp_mapOs g x) _
lemma id_mapOs' (x : X) : (𝟙 X : X ⟶ X).mapOs' x x rfl = RingHom.id (X.Os x) :=
  id_mapOs x
lemma comp_mapOs' (x : X) (y : Y) (z : Z) (h : f x = y) (i : g y = z) :
    (OAI.c f g).mapOs' x z ((congrArg g h).trans i) =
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
    (OAI.c f g).spCoord r = f.rawMap (g.spCoord r) := by
  rw [spCoord_def, comp_rawMap]; rfl
lemma spCoord_comp_map (f : X ⟶ Sp R) (g : A →+* R) (a : A) :
    (OAI.c f (Sp.map g)).spCoord a = f.spCoord (g a) := by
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
  exact ⟨OAI.c X.toSpecΓ (Sp.map g),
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

-- === MOD: OAI.NumberTheory.Transcendence.Geo.An.Eval ===
section
section
noncomputable section
open CategoryTheory Topology Filter OAI.NumberTheory.Transcendence.Analytic
namespace AlgebraicGeometry
variable {X Y S : Scheme.{0}} {R : Type} [CommRing R] {k : Reg}
    {T : Type*} [TopologicalSpace T] [Plots T] {t : T}
namespace Sp
theorem complex_support_mem (x : (Sp R).pt ℂ) (r : R) :
    x.support ∈ PrimeSpectrum.basicOpen r ↔ x.toRingHom r ≠ 0 := by
  rw [← pt_toRingHom x, toRingHom_pt]
  change (¬¬IsUnit (x.toRingHom r)) ↔ _
  simp
theorem continuous_support :
    Continuous (fun x : (Sp R).pt ℂ => x.support) := by
  apply PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.mpr
  rintro _ ⟨r,rfl⟩
  have e : ((fun x : (Sp R).pt ℂ => x.support) ⁻¹' (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum _)))
      = {x | x.toRingHom r ≠ 0} := Set.ext fun x => complex_support_mem x r
  erw [e]
  exact isOpen_ne_fun (continuous_toRingHom_apply R r) continuous_const
end Sp
theorem Scheme.pt.continuous_support :
    Continuous (fun x : X.pt ℂ => x.support) := by
  apply continuous_def.mpr
  intro U hU
  apply isOpen_complex_iff.mpr
  intro R _ g
  exact hU.preimage (g.continuous.comp Sp.continuous_support)
namespace Sp
private lemma exists_fraction (x : Sp R) (a : (Sp R).Os x) :
    ∃ r s : R, IsUnit (raw s x) ∧ a * raw s x = raw r x := by
  let p : PrimeSpectrum R := x
  let B := (Spec.structureSheaf R).presheaf.stalk p
  have h (r) : raw r x = algebraMap R B r := raw_eq_germ r x
  obtain ⟨⟨r,s⟩,e⟩ := IsLocalization.surj p.asIdeal.primeCompl (show B from a)
  refine ⟨r,s,?_,?_⟩
  · rw [h]
    exact IsLocalization.map_units B s
  · rw [h,h]
    exact e
theorem regAt_eval {x : (Sp R).pt ℂ} {f : (Sp R).Raw}
    (h : (Sp R).RegAt x.support f) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun y => y.eval f) x := by
  obtain ⟨r,s,u,e⟩ := exists_fraction _ (f x.support)
  have hs : x.toRingHom s ≠ 0 := by
    rw [← eval_raw]
    exact (u.map x.evalOs).ne_zero
  have he := (h.mul (regAt_raw s _)).eventuallyEq (regAt_raw r _) e
  apply ((regAt_toRingHom_apply x r).div (regAt_toRingHom_apply x s) hs).congr
  filter_upwards [continuous_support.continuousAt.tendsto.eventually he,
      (continuous_toRingHom_apply R s).continuousAt.eventually_ne hs] with y ey hy
  apply (div_eq_iff hy).mpr
  rw [← eval_raw, ← eval_raw, ← map_mul]
  exact y.eval_congr ey.symm
end Sp
section Final
variable {Z : Type*} [TopologicalSpace Z] {f : X.pt ℂ → Z} {U : Set (X.pt ℂ)}
theorem Scheme.pt.continuousOn_iff (hU : IsOpen U) :
    ContinuousOn f U ↔ ∀ (R : Type) [CommRing R] (g : Sp R ⟶ X),
      ContinuousOn (f ∘ g.pt) (g.pt ⁻¹' U) := by
  refine ⟨fun h R _ g => h.comp g.continuous_pt.continuousOn (fun _ => id), fun h => ?_⟩
  rw [continuousOn_open_iff hU]
  intro V hV
  apply isOpen_complex_iff.mpr
  intro R _ g
  exact (h R g).isOpen_inter_preimage (hU.preimage g.continuous_pt) hV
variable [Plots Z]
theorem regOn_pt_iff (hU : IsOpen U) :
    RegOn k f U ↔ ∀ (R : Type) [CommRing R] (g : Sp R ⟶ X),
      RegOn k (f ∘ g.pt) (g.pt ⁻¹' U) := by
  refine ⟨fun h _ _ g _ hx => (h hx).comp (g.regAt_pt _), fun h => ?_⟩
  have hc := (Scheme.pt.continuousOn_iff hU).mpr
    (fun R _ g => (h R g).continuousOn)
  intro x hx
  filter_upwards [hU.eventually_mem hx] with y hy
  refine ⟨hc.continuousAt (hU.mem_nhds hy), ?_⟩
  rintro l le _ p s rfl ⟨R, _, g, q, e, hq⟩
  rw [e.eq_of_nhds] at hy
  exact (((h R g hy).mono le).comp (Sp.regAt_point_iff.mpr hq)).plotAt.congr (e.symm.fun_comp f)
end Final
theorem Scheme.pt.regAt_eval {x : X.pt ℂ} {f : X.Raw} (h : X.RegAt x.support f) :
    (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (fun y => y.eval f) x := by
  obtain ⟨U,hx,hU⟩ := h.exists_regOn
  have ho := U.isOpen.preimage continuous_support
  refine (regOn_pt_iff ho).mpr ?_ hx
  intro R _ g
  simp only [Function.comp_def, eval_pt]
  intro y hy
  exact Sp.regAt_eval ((hU _ hy).map g _)
theorem Scheme.RegAt.holAt_eval {x : X.pt ℂ} {f : X.Raw} (h : X.RegAt x.support f) :
    HolAt (fun y => y.eval f) x := pt.regAt_eval h
theorem Scheme.pt.continuousAt_eval {x : X.pt ℂ} {f : X.Raw} (h : X.RegAt x.support f) :
    ContinuousAt (fun y => y.eval f) x :=
  h.holAt_eval.continuousAt
namespace Scheme.pt
variable {I : Type*} {l : Filter I}
theorem exists_affine (x : X.pt ℂ) :
    ∃ (R : Type) (_ : CommRing R) (g : Sp R ⟶ X) (_ : IsOpenImmersion g)
      (y : (Sp R).pt ℂ), g.pt y = x := by
  let f := X.affineCover.f (X.affineCover.idx x.support)
  have h : x.support ∈ Set.range f := X.affineCover.covers _
  have : IsOpenImmersion f := by unfold f; infer_instance
  have e := x.pt_lift f h
  exact ⟨_, _, f, this, _, e⟩
theorem eventually_range_pt (g : X ⟶ Y) [IsOpenImmersion g] (x : X.pt ℂ)
    {v : I → Y.pt ℂ}
    (h : Tendsto (fun i => (v i).support) l (𝓝 (g.pt x).support)) :
    ∀ᶠ i in l, v i ∈ Set.range g.pt := by
  have := g.isOpenEmbedding.isOpen_range.eventually_mem
    (show (g.pt x).support ∈ Set.range g from ⟨_,rfl⟩)
  exact (h.eventually this).mono fun _ => (mem_range_pt_iff _ _).mpr
theorem pull_eval (g : X ⟶ Y) [SurjectiveOnStalks g]
    {x : X.pt ℂ} {f : X.Raw} (h : X.RegAt x.support f) :
    ∃ s : Y.Raw, Y.RegAt (g.pt x).support s ∧
      ∀ᶠ z in 𝓝 x.support, g.rawMap s z = f z := by
  obtain ⟨a,e⟩ := g.stalkMap_surjective x.support (f x.support)
  obtain ⟨s,hs,rfl⟩ := Y.exists_regAt a
  exact ⟨s,hs,(hs.map g _).eventuallyEq h e⟩
section Limit
public def EvalLimit (u : I → X.pt ℂ) (l : Filter I) (x : X.pt ℂ) : Prop :=
  Tendsto (fun i => (u i).support) l (𝓝 x.support) ∧
  ∀ f : X.Raw, X.RegAt x.support f →
    Tendsto (fun i => (u i).eval f) l (𝓝 (x.eval f))
variable {u : I → X.pt ℂ} {x : X.pt ℂ}
theorem EvalLimit.of_preimmersion
    (g : X ⟶ Y) [IsPreimmersion g] {v : I → Y.pt ℂ}
    (h : EvalLimit v l (g.pt x)) (e : v =ᶠ[l] g.pt ∘ u) :
    EvalLimit u l x := by
  have hc : Tendsto (fun i => (u i).support) l (𝓝 x.support) :=
    g.isEmbedding.tendsto_nhds_iff.mpr (h.1.congr' (e.fun_comp support))
  refine ⟨hc, fun f hf => ?_⟩
  obtain ⟨s,hs,es⟩ := pull_eval g hf
  have ht := h.2 s hs
  rw [eval_pt, x.eval_congr es.self_of_nhds] at ht
  apply ht.congr'
  filter_upwards [e,hc.eventually es] with i ei hi
  rw [ei, Function.comp_apply, eval_pt]
  exact (u i).eval_congr hi
theorem EvalLimit.tendsto_affine {u : I → (Sp R).pt ℂ} {x : (Sp R).pt ℂ}
    (h : EvalLimit u l x) : Tendsto u l (𝓝 x) := by
  rw [(Sp.isEmbedding_toRingHom R).tendsto_nhds_iff,tendsto_pi_nhds]
  intro r
  simpa only [Sp.eval_raw] using! h.2 _ (Sp.regAt_raw r _)
theorem EvalLimit.tendsto (h : EvalLimit u l x) : Tendsto u l (𝓝 x) := by
  classical
  obtain ⟨R,_,g,_,z,rfl⟩ := exists_affine x
  let v : I → (Sp R).pt ℂ := fun i =>
    if h : u i ∈ Set.range g.pt then h.choose else z
  have e : g.pt ∘ v =ᶠ[l] u := by
    filter_upwards [eventually_range_pt g z h.1] with i hi
    simp only [Function.comp_apply,v,dif_pos hi]
    exact hi.choose_spec
  have hv := (EvalLimit.of_preimmersion g h e.symm).tendsto_affine
  exact (g.continuous_pt.continuousAt.tendsto.comp hv).congr' e
theorem tendsto_iff : Tendsto u l (𝓝 x) ↔
    Tendsto (fun i => (u i).support) l (𝓝 x.support) ∧
    ∀ f : X.Raw, X.RegAt x.support f →
      Tendsto (fun i => (u i).eval f) l (𝓝 (x.eval f)) :=
  ⟨fun h => ⟨continuous_support.continuousAt.tendsto.comp h,
    fun _ hf => (continuousAt_eval hf).tendsto.comp h⟩,
   EvalLimit.tendsto⟩
end Limit
omit [Plots T] in
theorem continuousAt_iff {u : T → X.pt ℂ} : ContinuousAt u t ↔
    ContinuousAt (fun z => (u z).support) t ∧
    ∀ f : X.Raw, X.RegAt (u t).support f → ContinuousAt (fun z => (u z).eval f) t :=
  tendsto_iff
section Regular
public def EvalReg (k : Reg) (u : T → X.pt ℂ) (t : T) : Prop :=
  ∀ᶠ z in 𝓝 t, ContinuousAt (fun w => (u w).support) z ∧
    ∀ f : X.Raw, X.RegAt (u z).support f → (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (fun w => (u w).eval f) z
variable {u : T → X.pt ℂ}
theorem EvalReg.of_preimmersion (g : X ⟶ Y) [IsPreimmersion g]
    {v : T → Y.pt ℂ} (h : EvalReg k v t) (e : v =ᶠ[𝓝 t] g.pt ∘ u) :
    EvalReg k u t := by
  unfold EvalReg
  filter_upwards [h,e.eventuallyEq_nhds] with z hz ez
  have hc : ContinuousAt (fun w => (u w).support) z :=
    g.isEmbedding.continuousAt_iff.mpr (hz.1.congr (ez.fun_comp support))
  refine ⟨hc, fun f hf => ?_⟩
  obtain ⟨s,hs,es⟩ := pull_eval g hf
  apply (hz.2 s (by rw [ez.eq_of_nhds]; exact hs)).congr
  filter_upwards [ez,hc.tendsto.eventually es] with w ew hw
  rw [ew, Function.comp_apply, eval_pt]
  exact (u w).eval_congr hw
theorem EvalReg.affine {u : T → (Sp R).pt ℂ} (h : EvalReg k u t) : (OAI.NumberTheory.Transcendence.Analytic.RegAt) k u t := by
  rw [Sp.regAt_point_iff, regAt_pi']
  filter_upwards [h] with z hz
  intro r
  simpa only [Sp.eval_raw] using! hz.2 _ (Sp.regAt_raw r _)
theorem EvalReg.regAt (h : EvalReg k u t) : (OAI.NumberTheory.Transcendence.Analytic.RegAt) k u t := by
  classical
  obtain ⟨R,_,g,_,x,hx⟩ := exists_affine (u t)
  let v : T → (Sp R).pt ℂ := fun z =>
    if h : u z ∈ Set.range g.pt then h.choose else x
  have he : ∀ᶠ z in 𝓝 t, u z ∈ Set.range g.pt :=
    eventually_range_pt g x (by rw [hx]; exact h.self_of_nhds.1)
  have e : g.pt ∘ v =ᶠ[𝓝 t] u := by
    filter_upwards [he] with z hz
    simp only [Function.comp_apply,v,dif_pos hz]
    exact hz.choose_spec
  have hv := (EvalReg.of_preimmersion g h e.symm).affine
  exact ((g.regAt_pt _).comp hv).congr e
theorem regAt_iff : (OAI.NumberTheory.Transcendence.Analytic.RegAt) k u t ↔
    ∀ᶠ z in 𝓝 t, ContinuousAt (fun w => (u w).support) z ∧
      ∀ f : X.Raw, X.RegAt (u z).support f → (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (fun w => (u w).eval f) z :=
  ⟨fun h => h.eventually.mono (fun _ hz =>
      ⟨continuous_support.continuousAt.comp hz.continuousAt,
       fun _ hf => (regAt_eval hf).comp hz⟩),
    EvalReg.regAt⟩
end Regular
end Scheme.pt
namespace Scheme.Hom
variable (f : X ⟶ Y)
theorem range_pt_support [SurjectiveOnStalks f] {K : Type} [Field K] :
    Set.range (f.pt : X.pt K → _) = pt.support ⁻¹' Set.range f := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨z,hz⟩
    let g := y.evalOs' _ hz.symm
    have hk : RingHom.ker (f.mapOs z) ≤ RingHom.ker g := by
      intro a ha
      apply RingHom.mem_ker.mpr
      by_contra h
      have hu := (isUnit_map_iff g a).mp (isUnit_iff_ne_zero.mpr h)
      exact (hu.map (f.mapOs z)).ne_zero ha
    let h := (f.mapOs z).liftOfSurjective (f.stalkMap_surjective z) ⟨g,hk⟩
    have e : h.comp (f.mapOs z) = g := RingHom.liftOfSurjective_comp ..
    refine ⟨(X.ptOs z).map h, ?_⟩
    rw [pt.pt_map, pt_ptOs, pt.map_map,e]
    exact y.ptOs_map_evalOs' _ _
theorem isEmbedding_pt [IsPreimmersion f] :
    IsEmbedding (f.pt : X.pt ℂ → _) := by
  refine ⟨isInducing_iff_nhds.mpr (fun x =>
    le_antisymm (map_le_iff_le_comap.mp f.continuous_pt.continuousAt) ?_), f.pt_injective⟩
  have ht : Tendsto (f.pt ∘ id) (comap f.pt (𝓝 (f.pt x))) (𝓝 (f.pt x)) :=
    map_le_iff_le_comap.mpr le_rfl
  exact tendsto_id'.mp (pt.EvalLimit.of_preimmersion f (u := id)
    (pt.tendsto_iff.mp ht) .rfl).tendsto
theorem isOpenEmbedding_pt [IsOpenImmersion f] :
    IsOpenEmbedding (f.pt : X.pt ℂ → _) := by
  refine ⟨f.isEmbedding_pt, ?_⟩
  rw [range_pt_support]
  exact f.isOpenEmbedding.isOpen_range.preimage pt.continuous_support
theorem isClosedEmbedding_pt [IsClosedImmersion f] :
    IsClosedEmbedding (f.pt : X.pt ℂ → _) := by
  refine ⟨f.isEmbedding_pt, ?_⟩
  rw [range_pt_support]
  exact f.isClosedEmbedding.isClosed_range.preimage pt.continuous_support
theorem regAt_pt_comp_iff [IsPreimmersion f] {u : T → X.pt ℂ} :
    (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (fun z => f.pt (u z)) t ↔ (OAI.NumberTheory.Transcendence.Analytic.RegAt) k u t :=
  ⟨fun h => (pt.EvalReg.of_preimmersion f (pt.regAt_iff.mp h) .rfl).regAt,
    fun h => (f.regAt_pt _).comp h⟩
variable {π : X ⟶ S} {π' : Y ⟶ S} {s : S.pt ℂ}
public def anSupport (π : X ⟶ S) (s : S.pt ℂ) : C(π.An s, X) :=
  ⟨fun x => x.1.support, pt.continuous_support.comp continuous_subtype_val⟩
theorem regAt_eval {x : π.An s} {v : X.Raw} (h : X.RegAt x.1.support v) :
    (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (fun y : π.An s => y.1.eval v) x :=
  (pt.regAt_eval h).comp regAt_subtype_val
theorem regAt_an_iff {u : T → π.An s} : (OAI.NumberTheory.Transcendence.Analytic.RegAt) k u t ↔
    ∀ᶠ z in 𝓝 t, ContinuousAt (fun w => (u w).1.support) z ∧
      ∀ v : X.Raw, X.RegAt (u z).1.support v → (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (fun w => (u w).1.eval v) z :=
  regAt_subtype.trans pt.regAt_iff
theorem tendsto_an_iff {I : Type*} {l : Filter I} {u : I → π.An s} {x : π.An s} :
    Tendsto u l (𝓝 x) ↔
      Tendsto (fun i => (u i).1.support) l (𝓝 x.1.support) ∧
      ∀ v : X.Raw, X.RegAt x.1.support v →
        Tendsto (fun i => (u i).1.eval v) l (𝓝 (x.1.eval v)) :=
  IsEmbedding.subtypeVal.tendsto_nhds_iff.trans pt.tendsto_iff
theorem support_an (w : OAI.c f π' = π) (x : π.An s) :
    (f.an w x).1.support = f x.1.support := rfl
theorem isEmbedding_an [IsPreimmersion f] (w : OAI.c f π' = π) :
    IsEmbedding (f.an (s := s) w) :=
  IsEmbedding.of_comp (f.continuous_an w) continuous_subtype_val
    (f.isEmbedding_pt.comp IsEmbedding.subtypeVal)
theorem regAt_an_comp_iff [IsPreimmersion f] (w : OAI.c f π' = π) {u : T → π.An s} :
    (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (fun z => f.an w (u z)) t ↔ (OAI.NumberTheory.Transcendence.Analytic.RegAt) k u t := by
  rw [regAt_subtype, regAt_subtype]
  exact f.regAt_pt_comp_iff
theorem range_an_support [SurjectiveOnStalks f] (w : OAI.c f π' = π) :
    Set.range (f.an (s := s) w) = (π'.anSupport s) ⁻¹' Set.range f := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  · intro hy
    obtain ⟨x,hx⟩ : y.1 ∈ Set.range f.pt := by rw [f.range_pt_support]; exact hy
    exact ⟨⟨x, by rw [← w,pt.pt_comp,hx,y.2]⟩,Subtype.ext hx⟩
theorem isOpenEmbedding_an [IsOpenImmersion f] (w : OAI.c f π' = π) :
    IsOpenEmbedding (f.an (s := s) w) :=
  ⟨f.isEmbedding_an w, by
    rw [range_an_support]
    exact f.isOpenEmbedding.isOpen_range.preimage (π'.anSupport s).continuous⟩
theorem isClosedEmbedding_an [IsClosedImmersion f] (w : OAI.c f π' = π) :
    IsClosedEmbedding (f.an (s := s) w) :=
  ⟨f.isEmbedding_an w, by
    rw [range_an_support]
    exact f.isClosedEmbedding.isClosed_range.preimage (π'.anSupport s).continuous⟩
public def chartOpenAux {U V : Type} [TopologicalSpace U] [Plots U]
    [TopologicalSpace V] [Plots V] [Nonempty U]
    (g : U → V) (h : IsOpenEmbedding g) (hg : ∀ u, HolAt g u)
    (hi : ∀ (v : V → U) (x : V), HolAt (fun z => g (v z)) x → HolAt v x) :
    Chart U V where
  toOpenPartialHomeomorph := h.toOpenPartialHomeomorph g
  regOn _ _ := hg _
  regOn_symm := by
    let e := h.toOpenPartialHomeomorph g
    intro x hx
    exact hi _ x (regAt_id.congr
      ((e.open_target.eventually_mem hx).mono fun _ hy => (e.right_inv hy).symm))
public def ptOpenChart [IsOpenImmersion f] [Nonempty (X.pt ℂ)] :
    Chart (X.pt ℂ) (Y.pt ℂ) :=
  chartOpenAux f.pt f.isOpenEmbedding_pt f.regAt_pt (fun _ _ => f.regAt_pt_comp_iff.mp)
public def anOpenChart [IsOpenImmersion f] [Nonempty (π.An s)] (w : OAI.c f π' = π) :
    Chart (π.An s) (π'.An s) :=
  chartOpenAux (f.an w) (f.isOpenEmbedding_an w) (f.regAt_an w)
    (fun _ _ => (f.regAt_an_comp_iff w).mp)
variable [IsOpenImmersion f]
section
variable [Nonempty (X.pt ℂ)]
@[simp] theorem ptOpenChart_source : f.ptOpenChart.source = Set.univ := rfl
@[simp] theorem ptOpenChart_target : f.ptOpenChart.target = Set.range f.pt :=
  f.isOpenEmbedding_pt.toOpenPartialHomeomorph_target _
@[simp] theorem coe_ptOpenChart : (f.ptOpenChart : X.pt ℂ → Y.pt ℂ) = f.pt := rfl
end
section
variable [Nonempty (π.An s)] (w : OAI.c f π' = π)
@[simp] theorem anOpenChart_source :
    (f.anOpenChart (s := s) w).source = Set.univ := rfl
@[simp] theorem anOpenChart_target :
    (f.anOpenChart (s := s) w).target = Set.range (f.an w) :=
  (f.isOpenEmbedding_an w).toOpenPartialHomeomorph_target _
@[simp] theorem coe_anOpenChart :
    (f.anOpenChart w : π.An s → π'.An s) = f.an w := rfl
end
end Scheme.Hom
namespace Scheme.pt
open CategoryTheory.Limits
public def prodPair (x : X.pt ℂ) (y : Y.pt ℂ) : (X ⨯ Y).pt ℂ :=
  ⟨prod.lift x.hom y.hom⟩
lemma fst_prodPair (x : X.pt ℂ) (y : Y.pt ℂ) :
    Hom.pt prod.fst (prodPair x y) = x := pt.ext (prod.lift_fst ..)
lemma snd_prodPair (x : X.pt ℂ) (y : Y.pt ℂ) :
    Hom.pt prod.snd (prodPair x y) = y := pt.ext (prod.lift_snd ..)
lemma prodPair_eq (z : (X ⨯ Y).pt ℂ) :
    prodPair (Hom.pt prod.fst z) (Hom.pt prod.snd z) = z :=
  pt.ext (prod.hom_ext (prod.lift_fst ..) (prod.lift_snd ..))
private lemma holPair_affine {A : Type} [CommRing A]
    (f : Sp R ⟶ X) (g : Sp A ⟶ Y)
    (w : (Sp R).pt ℂ × (Sp A).pt ℂ) :
    HolAt (fun z => prodPair (f.pt z.1) (g.pt z.2)) w := by
  let V := (Sp R).pt ℂ × (Sp A).pt ℂ
  let H : Subalgebra ℂ (V → ℂ) :=
    { carrier := {p | ∀ z, HolAt p z}
      algebraMap_mem' := fun _ _ => regAt_const
      add_mem' := fun a b z => (a z).add (b z)
      mul_mem' := fun a b z => (a z).mul (b z) }
  let a := (RingHom.pi fun z : V => z.1.toRingHom).codRestrict H
    (fun r _ => (Sp.regAt_toRingHom_apply _ r).comp regAt_fst)
  let b := (RingHom.pi fun z : V => z.2.toRingHom).codRestrict H
    (fun r _ => (Sp.regAt_toRingHom_apply _ r).comp regAt_snd)
  let p := prod.lift (OAI.c (Sp.map a) f) (OAI.c (Sp.map b) g)
  let φ (z : V) := (Pi.evalRingHom _ z).comp H.val.toRingHom
  have hφ : HolAt (fun z => Sp.pt (φ z)) w :=
    Sp.regAt_pt_iff.mpr (regAt_pi'.mpr (Eventually.of_forall fun z q => q.2 z))
  apply ((p.regAt_pt _).comp hφ).congr (Eventually.of_forall fun z => ?_)
  rw [Function.comp_apply, ← prodPair_eq (p.pt _)]
  unfold p
  simp only [OAI.c]; rw [← pt_comp, ← pt_comp, prod.lift_fst, prod.lift_snd,
    pt_comp, pt_comp, Sp.map_pt, Sp.map_pt, Sp.toRingHom_pt]
  have ha : (φ z).comp a = z.1.toRingHom := RingHom.ext fun _ => rfl
  have hb : (φ z).comp b = z.2.toRingHom := RingHom.ext fun _ => rfl
  rw [ha,hb,Sp.pt_toRingHom,Sp.pt_toRingHom]
lemma holPair (w : X.pt ℂ × Y.pt ℂ) : HolAt (fun z => prodPair z.1 z.2) w := by
  obtain ⟨x,y⟩ := w
  obtain ⟨R,_,f,_,x,rfl⟩ := exists_affine x
  obtain ⟨A,_,g,_,y,rfl⟩ := exists_affine y
  have : Nonempty ((Sp R).pt ℂ) := ⟨x⟩
  have : Nonempty ((Sp A).pt ℂ) := ⟨y⟩
  exact ((f.ptOpenChart.prod g.ptOpenChart).regAt_comp_iff
    (x := (x,y)) le_rfl ⟨trivial,trivial⟩).mp (holPair_affine f g _)
public def prodHomeomorph (X Y : Scheme.{0}) : (X ⨯ Y).pt ℂ ≃ₜ X.pt ℂ × Y.pt ℂ where
  toFun z := (Hom.pt prod.fst z, Hom.pt prod.snd z)
  invFun w := ⟨prod.lift w.1.hom w.2.hom⟩
  left_inv := prodPair_eq
  right_inv _ := Prod.ext (fst_prodPair _ _) (snd_prodPair _ _)
  continuous_toFun := (Hom.continuous_pt _).prodMk (Hom.continuous_pt _)
  continuous_invFun := continuous_iff_continuousAt.mpr fun _ => (holPair _).continuousAt
theorem regAt_prodHomeomorph (z : (X ⨯ Y).pt ℂ) : (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (prodHomeomorph X Y) z :=
  (Hom.regAt_pt _ _).prodMk (Hom.regAt_pt _ _)
theorem regAt_prodHomeomorph_symm (w : X.pt ℂ × Y.pt ℂ) :
    (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (prodHomeomorph X Y).symm w :=
  (holPair w).mono (Reg.le_hol _)
theorem regAt_prod_iff {u : T → (X ⨯ Y).pt ℂ} : (OAI.NumberTheory.Transcendence.Analytic.RegAt) k u t ↔
    (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (fun z => Hom.pt prod.fst (u z)) t ∧ (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (fun z => Hom.pt prod.snd (u z)) t :=
  ⟨fun h => ⟨(Hom.regAt_pt _ _).comp h, (Hom.regAt_pt _ _).comp h⟩,
   fun h => ((regAt_prodHomeomorph_symm _).comp (h.1.prodMk h.2)).congr
    (Eventually.of_forall fun _ => prodPair_eq _)⟩
end Scheme.pt
open CategoryTheory.Limits
section Pullback
variable {P : Scheme.{0}} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
  (h : IsPullback a b f g)
include h
theorem isImmersion_prod_of_isPullback : IsImmersion (prod.lift a b) := by
  have hd : IsPullback (OAI.c a f) (prod.lift a b) (prod.lift (𝟙 S) (𝟙 S)) (prod.map f g) := by
    refine IsPullback.mk' ?_ ?_ ?_
    · simp [h.w]
    · intro _ _ _ _ e
      exact h.hom_ext
        (by simpa [OAI.c, prod.lift_fst] using congrArg (OAI.c · prod.fst) e)
        (by simpa [OAI.c, prod.lift_snd] using congrArg (OAI.c · prod.snd) e)
    · intro _ u v e
      have e₁ : OAI.c (OAI.c v prod.fst) f = u := by simpa [OAI.c, prod.lift_fst] using congrArg (OAI.c · prod.fst) e.symm
      have e₂ : OAI.c (OAI.c v prod.snd) g = u := by simpa [OAI.c, prod.lift_snd] using congrArg (OAI.c · prod.snd) e.symm
      refine ⟨h.lift _ _ (e₁.trans e₂.symm), ?_, ?_⟩
      · simp only [OAI.c] at e₁ ⊢; rw [← Category.assoc, h.lift_fst, e₁]
      · apply prod.hom_ext <;> simp [prod.lift_fst, prod.lift_snd]
  exact MorphismProperty.of_isPullback (P := @IsImmersion) hd inferInstance
open Scheme
theorem _root_.CategoryTheory.IsPullback.isEmbedding_pt :
    IsEmbedding (fun z : P.pt ℂ => (a.pt z, b.pt z)) := by
  have := isImmersion_prod_of_isPullback h
  have e : (pt.prodHomeomorph X Y) ∘ (prod.lift a b).pt =
      (fun z => (a.pt z, b.pt z)) := by
    funext z
    change (Hom.pt prod.fst _, Hom.pt prod.snd _) = _
    simp only [OAI.c]; rw [← pt.pt_comp, ← pt.pt_comp, prod.lift_fst, prod.lift_snd]
  rw [← e]
  exact (pt.prodHomeomorph X Y).isEmbedding.comp (prod.lift a b).isEmbedding_pt
theorem _root_.CategoryTheory.IsPullback.regAt_pt_iff {u : T → P.pt ℂ} :
    (OAI.NumberTheory.Transcendence.Analytic.RegAt) k u t ↔ (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (fun z => a.pt (u z)) t ∧ (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (fun z => b.pt (u z)) t := by
  have := isImmersion_prod_of_isPullback h
  rw [← (prod.lift a b).regAt_pt_comp_iff, pt.regAt_prod_iff]
  simp only [OAI.c, ← pt.pt_comp, prod.lift_fst, prod.lift_snd]
theorem _root_.CategoryTheory.IsPullback.range_pt :
    Set.range (fun z : P.pt ℂ => (a.pt z, b.pt z)) =
      {p | f.pt p.1 = g.pt p.2} := by
  ext p
  constructor
  · rintro ⟨z,rfl⟩
    simp only [OAI.c]; exact (pt.pt_comp _ _ _).symm.trans (by rw [h.w]; exact pt.pt_comp _ _ _)
  · intro hp
    exact ⟨⟨h.lift p.1.hom p.2.hom (congrArg pt.hom hp)⟩,
      Prod.ext (pt.ext (h.lift_fst ..)) (pt.ext (h.lift_snd ..))⟩
variable {y : Y.pt ℂ} {s : S.pt ℂ} (e : g.pt y = s)
theorem _root_.CategoryTheory.IsPullback.regAt_anSq_iff {u : T → b.An y} :
    (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (a.anSq g h.w e ∘ u) t ↔ (OAI.NumberTheory.Transcendence.Analytic.RegAt) k u t := by
  rw [regAt_subtype, regAt_subtype, h.regAt_pt_iff]
  refine (and_iff_left ?_).symm
  exact regAt_const.congr (.of_forall fun z => (u z).2.symm)
theorem _root_.CategoryTheory.IsPullback.bijective_anSq :
    Function.Bijective (a.anSq g h.w e) := by
  constructor
  · intro x x' hx
    exact Subtype.ext (h.isEmbedding_pt.injective
      (Prod.ext (congrArg Subtype.val hx) (x.2.trans x'.2.symm)))
  · intro x
    have : (x.1,y) ∈ Set.range (fun z : P.pt ℂ => (a.pt z, b.pt z)) := by
      rw [h.range_pt]
      exact x.2.trans e.symm
    obtain ⟨z,hz⟩ := this
    exact ⟨⟨z,congrArg Prod.snd hz⟩,Subtype.ext (congrArg Prod.fst hz)⟩
public def _root_.CategoryTheory.IsPullback.anHomeomorph : b.An y ≃ₜ f.An s where
  toEquiv := Equiv.ofBijective _ (h.bijective_anSq e)
  continuous_toFun := a.continuous_anSq g h.w e
  continuous_invFun := by
    let v := Equiv.ofBijective _ (h.bijective_anSq e)
    refine continuous_iff_continuousAt.mpr fun x => OAI.NumberTheory.Transcendence.Analytic.RegAt.continuousAt
      (k := .hol) ((h.regAt_anSq_iff e).mp ?_)
    exact regAt_id.congr (.of_forall fun z => (v.apply_symm_apply z).symm)
theorem _root_.CategoryTheory.IsPullback.coe_anHomeomorph :
    ⇑(h.anHomeomorph e) = a.anSq g h.w e := rfl
theorem _root_.CategoryTheory.IsPullback.regAt_anHomeomorph (x : b.An y) :
    (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (h.anHomeomorph e) x := a.regAt_anSq g h.w e x
theorem _root_.CategoryTheory.IsPullback.regAt_anHomeomorph_symm (x : f.An s) :
    (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (h.anHomeomorph e).symm x :=
  (h.regAt_anSq_iff e).mp (regAt_id.congr (.of_forall fun z =>
    ((h.anHomeomorph e).apply_symm_apply z).symm))
section
variable {π : P ⟶ S} (w : OAI.c a f = π)
theorem _root_.CategoryTheory.IsPullback.regAt_anPair_iff {u : T → π.An s} :
    (OAI.NumberTheory.Transcendence.Analytic.RegAt) k u t ↔ (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (a.an w ∘ u) t ∧ (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (b.an (h.w.symm.trans w) ∘ u) t := by
  rw [regAt_subtype, h.regAt_pt_iff,
    regAt_subtype, regAt_subtype]
  rfl
theorem _root_.CategoryTheory.IsPullback.regAt_anProd_iff {u : T → π.An s} :
    (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (fun z => (a.an w (u z), b.an (h.w.symm.trans w) (u z))) t ↔ (OAI.NumberTheory.Transcendence.Analytic.RegAt) k u t := by
  rw [h.regAt_anPair_iff w]
  exact ⟨fun hu => ⟨hu.fst, hu.snd⟩, fun hu => hu.1.prodMk hu.2⟩
theorem _root_.CategoryTheory.IsPullback.bijective_anProd :
    Function.Bijective (fun z : π.An s => (a.an w z, b.an (h.w.symm.trans w) z)) := by
  constructor
  · intro x x' hx
    exact Subtype.ext (h.isEmbedding_pt.injective
      (congrArg (fun p => (p.1.1, p.2.1)) hx))
  · rintro ⟨x,y⟩
    have : (x.1,y.1) ∈ Set.range (fun z : P.pt ℂ => (a.pt z, b.pt z)) := by
      rw [h.range_pt]
      exact x.2.trans y.2.symm
    obtain ⟨z,hz⟩ := this
    have hx : a.pt z = x.1 := congrArg Prod.fst hz
    exact ⟨⟨z,by rw [← w,pt.pt_comp,hx,x.2]⟩,
      Prod.ext (Subtype.ext hx) (Subtype.ext (congrArg Prod.snd hz))⟩
public def _root_.CategoryTheory.IsPullback.anProdHomeomorph :
    π.An s ≃ₜ f.An s × g.An s where
  toEquiv := Equiv.ofBijective _ (h.bijective_anProd w)
  continuous_toFun := (a.continuous_an w).prodMk (b.continuous_an (h.w.symm.trans w))
  continuous_invFun := by
    let v := Equiv.ofBijective _ (h.bijective_anProd (s := s) w)
    refine continuous_iff_continuousAt.mpr fun x => OAI.NumberTheory.Transcendence.Analytic.RegAt.continuousAt
      (k := .hol) ((h.regAt_anProd_iff w).mp ?_)
    exact regAt_id.congr (.of_forall fun z => (v.apply_symm_apply z).symm)
theorem _root_.CategoryTheory.IsPullback.anProdHomeomorph_apply (x : π.An s) :
    h.anProdHomeomorph w x = (a.an w x, b.an (h.w.symm.trans w) x) := rfl
theorem _root_.CategoryTheory.IsPullback.regAt_anProdHomeomorph (x : π.An s) :
    (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (h.anProdHomeomorph w) x :=
  (a.regAt_an w x).prodMk (b.regAt_an (h.w.symm.trans w) x)
theorem _root_.CategoryTheory.IsPullback.regAt_anProdHomeomorph_symm (x : f.An s × g.An s) :
    (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (h.anProdHomeomorph w).symm x :=
  (h.regAt_anProd_iff w).mp (regAt_id.congr (.of_forall fun z =>
    ((h.anProdHomeomorph w).apply_symm_apply z).symm))
end
end Pullback
end AlgebraicGeometry
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.An.Separated ===
section
section
noncomputable section
open Filter Topology OAI.NumberTheory.Transcendence.Analytic CategoryTheory CategoryTheory.Limits
namespace AlgebraicGeometry
variable {P X Y S : Scheme.{0}}
section Pullback
variable {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
  (h : IsPullback a b f g)
public def _root_.CategoryTheory.IsPullback.ptHomeomorph :
    P.pt ℂ ≃ₜ Function.Pullback (f.pt : X.pt ℂ → _) g.pt :=
  h.isEmbedding_pt.toHomeomorph.trans (.setCongr h.range_pt)
theorem _root_.CategoryTheory.IsPullback.ptHomeomorph_val (z : P.pt ℂ) :
    (h.ptHomeomorph z).1 = (a.pt z, b.pt z) := rfl
variable {k : Reg}
theorem _root_.CategoryTheory.IsPullback.regAt_ptHomeomorph (z : P.pt ℂ) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k h.ptHomeomorph z :=
  regAt_subtype.mpr ((a.regAt_pt z).prodMk (b.regAt_pt z))
theorem _root_.CategoryTheory.IsPullback.regAt_ptHomeomorph_symm
    (w : Function.Pullback (f.pt : X.pt ℂ → _) g.pt) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k h.ptHomeomorph.symm w := by
  rw [h.regAt_pt_iff]
  refine (regAt_prod (h := fun p => (h.ptHomeomorph (h.ptHomeomorph.symm p)).1)).mp ?_
  exact regAt_subtype_val.congr (.of_forall fun p =>
    congrArg Subtype.val (h.ptHomeomorph.apply_symm_apply p).symm)
end Pullback
namespace Scheme.Hom
variable (f : X ⟶ Y) {π : X ⟶ S} {π' : Y ⟶ S} {s : S.pt ℂ}
theorem toPullbackDiag_pt :
    toPullbackDiag (f.pt : X.pt ℂ → _) =
      (IsPullback.of_hasPullback f f).ptHomeomorph ∘ (pullback.diagonal f).pt := by
  funext x
  apply Subtype.ext
  simp only [Function.comp_apply, IsPullback.ptHomeomorph_val, ← pt.pt_comp,
    pullback.diagonal_fst, pullback.diagonal_snd, pt.pt_id]
  rfl
section
variable [AlgebraicGeometry.IsSeparated f]
theorem isSeparatedMap_pt : IsSeparatedMap (f.pt : X.pt ℂ → _) := by
  rw [isSeparatedMap_iff_isClosedEmbedding, toPullbackDiag_pt]
  exact (Homeomorph.isClosedEmbedding _).comp (isClosedEmbedding_pt _)
theorem isSeparatedMap_an (w : OAI.c f π' = π) : IsSeparatedMap (f.an (s := s) w) :=
  fun x y e => f.isSeparatedMap_pt.comp_right continuous_subtype_val Subtype.val_injective x y
    (congrArg Subtype.val e)
public instance t2Space_an (y : Y.pt ℂ) : T2Space (f.An y) where
  t2 x x' := f.isSeparatedMap_pt.comp_right continuous_subtype_val Subtype.val_injective x x'
    (x.2.trans x'.2.symm)
end
public instance _root_.AlgebraicGeometry.Scheme.pt.t2Space [Scheme.IsSeparated X] :
    T2Space (X.pt ℂ) where
  t2 x x' := (terminal.from X).isSeparatedMap_pt x x' (pt.ext (Subsingleton.elim ..))
section
variable [IsOpenImmersion (pullback.diagonal f)]
theorem isLocallyInjective_pt : IsLocallyInjective (f.pt : X.pt ℂ → _) := by
  rw [IsLocallyInjective_iff_isOpenEmbedding, toPullbackDiag_pt]
  exact (Homeomorph.isOpenEmbedding _).comp (isOpenEmbedding_pt _)
theorem isLocallyInjective_an (w : OAI.c f π' = π) : IsLocallyInjective (f.an (s := s) w) := by
  intro x
  obtain ⟨U,hU,hx,h⟩ := f.isLocallyInjective_pt.comp_right continuous_subtype_val
    Subtype.val_injective x
  exact ⟨U,hU,hx,fun _ hx _ hy e => h hx hy (congrArg Subtype.val e)⟩
theorem discreteTopology_an (y : Y.pt ℂ) : DiscreteTopology (f.An y) := by
  rw [discreteTopology_iff_locallyInjective y,
    ← show f.pt ∘ (@Subtype.val _ _ : f.An y → _) = _ from funext (fun x => x.2)]
  exact f.isLocallyInjective_pt.comp_right continuous_subtype_val Subtype.val_injective
end
end Scheme.Hom
end AlgebraicGeometry
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Smooth.RingDefs ===
section
section
noncomputable section
open scoped TensorProduct
open scoped KaehlerDifferential
namespace RingHom
variable {R A : Type*} [CommRing R] [CommRing A] {ι : Type*}
public def FormalCoord (f : R →+* A) (z : ι → A) : Prop :=
  (MvPolynomial.eval₂Hom f z).FormallySmooth
public def FormalChart (f : R →+* A) (z : ι → A) : Prop :=
  (MvPolynomial.eval₂Hom f z).FormallyEtale
public def rdim (f : R →+* A) : ℕ :=
  letI := f.toAlgebra
  Module.finrank A Ω[A⁄R]
end RingHom
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Smooth.Defs ===
section
section
noncomputable section
open CategoryTheory
universe u
namespace AlgebraicGeometry.Scheme.Hom
variable {X S : Scheme.{u}} {ι : Type*}
public def FPAt (f : X ⟶ S) (x : X) : Prop :=
  ∃ U : X.Opens, x ∈ U ∧ LocallyOfFinitePresentation (OAI.c U.ι f)
public structure SmoothAt (f : X ⟶ S) (x : X) : Prop where
  fpAt : f.FPAt x
  formal : (f.mapOs x).FormallySmooth
public structure EtaleAt (f : X ⟶ S) (x : X) : Prop where
  fpAt : f.FPAt x
  formal : (f.mapOs x).FormallyEtale
public structure Coord (f : X ⟶ S) (x : X) (z : ι → X.Os x) : Prop where
  fpAt : f.FPAt x
  formal : (f.mapOs x).FormalCoord z
public structure Chart (f : X ⟶ S) (x : X) (z : ι → X.Os x) : Prop where
  fpAt : f.FPAt x
  formal : (f.mapOs x).FormalChart z
public def rdim (f : X ⟶ S) (x : X) : ℕ :=
  (f.mapOs x).rdim
end AlgebraicGeometry.Scheme.Hom
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Smooth.RingBasic ===
section
section
noncomputable section
namespace RingHom
universe u v w
open Function
variable {R : Type u} {A : Type v} {B C : Type*}
  [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  {f : R →+* A} {g : A →+* B}
lemma formallyEtale_iff :
    f.FormallyEtale ↔ f.FormallySmooth ∧ f.FormallyUnramified := by
  let := f.toAlgebra
  exact Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth.trans and_comm
lemma FormallyEtale.formallySmooth (hf : f.FormallyEtale) : f.FormallySmooth :=
  (formallyEtale_iff.mp hf).1
lemma FormallyEtale.formallyUnramified (hf : f.FormallyEtale) : f.FormallyUnramified :=
  (formallyEtale_iff.mp hf).2
lemma FormallyEtale.of_bijective (hf : Bijective f) : f.FormallyEtale :=
  formallyEtale_iff.mpr ⟨.of_bijective hf, .of_surjective hf.2⟩
lemma FormallyEtale.id (R : Type*) [CommRing R] : (RingHom.id R).FormallyEtale :=
  .of_bijective bijective_id
lemma FormallyEtale.localization [Algebra R A] (M : Submonoid R) [IsLocalization M A] :
    (algebraMap R A).FormallyEtale :=
  formallyEtale_algebraMap.mpr (.of_isLocalization M)
lemma FormallySmooth.of_comp (hf : f.FormallyUnramified)
    (h : (g.comp f).FormallySmooth) : g.FormallySmooth := by
  algebraize [f, g, g.comp f]
  exact Algebra.FormallySmooth.of_restrictScalars R A B
lemma FormallySmooth.lift (hf : f.FormallySmooth)
    {p : B →+* C} (surj : Surjective p) (nilp : IsNilpotent (ker p))
    {r : R →+* B} {a : A →+* C} (h : p.comp r = a.comp f) :
    ∃ b : A →+* B, p.comp b = a ∧ b.comp f = r := by
  algebraize [f, r, p.comp r]
  let q : B →ₐ[R] C := ⟨p, fun _ ↦ rfl⟩
  let x : A →ₐ[R] C := ⟨a, RingHom.congr_fun h.symm⟩
  let y := Algebra.FormallySmooth.liftOfSurjective x q surj nilp
  exact ⟨y.toRingHom, congrArg AlgHom.toRingHom (Algebra.FormallySmooth.comp_liftOfSurjective
    x q surj nilp), RingHom.ext y.commutes⟩
lemma FormallyUnramified.ext (hf : f.FormallyUnramified) {p : B →+* C}
    (nilp : IsNilpotent (ker p)) {a b : A →+* B}
    (h : p.comp a = p.comp b) (hh : a.comp f = b.comp f) : a = b := by
  algebraize [f, b.comp f]
  let x : A →ₐ[R] B := ⟨a, RingHom.congr_fun hh⟩
  let y : A →ₐ[R] B := ⟨b, fun _ ↦ rfl⟩
  exact congrArg AlgHom.toRingHom
    (Algebra.FormallyUnramified.lift_unique_of_ringHom p nilp x y h)
lemma FormallySmooth.of_lift (h : ∀ ⦃D : Type max u v⦄ [CommRing D] (p : D →+* A),
    Surjective p → ker p ^ 2 = ⊥ → ∀ (r : R →+* D), p.comp r = f →
    ∃ b : A →+* D, p.comp b = RingHom.id _ ∧ b.comp f = r) :
    f.FormallySmooth := by
  let := f.toAlgebra
  let P := Algebra.Generators.self R A
  let a := IsScalarTower.toAlgHom R P.Ring A
  let p := a.kerSquareLift
  have surj : Surjective p :=
    Ideal.Quotient.lift_surjective_of_surjective _ _ P.algebraMap_surjective
  have sq : ker p.toRingHom ^ 2 = ⊥ := by
    rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square]
  obtain ⟨b, h1, h2⟩ := h p.toRingHom surj sq _ p.comp_algebraMap
  exact Algebra.FormallySmooth.of_split a ⟨b, RingHom.congr_fun h2⟩
    (AlgHom.ext (RingHom.congr_fun h1))
lemma FormallyUnramified.of_ext (h : ∀ ⦃D : Type v⦄ [CommRing D] (p : D →+* A),
    ker p ^ 2 = ⊥ → ∀ (a b : A →+* D), p.comp a = RingHom.id _ →
    p.comp b = RingHom.id _ → a.comp f = b.comp f → a = b) :
    f.FormallyUnramified := by
  let := f.toAlgebra
  let p := (Algebra.TensorProduct.lmul' R (S := A)).kerSquareLift
  have sq : ker p.toRingHom ^ 2 = ⊥ := by
    rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square]
  constructor
  by_contra! hn
  obtain ⟨a, b, ne⟩ := (KaehlerDifferential.endEquiv R A).injective.nontrivial
  exact ne (Subtype.ext (AlgHom.coe_ringHom_injective (h p.toRingHom sq _ _
    (congrArg AlgHom.toRingHom a.2) (congrArg AlgHom.toRingHom b.2)
    (a.1.comp_algebraMap.trans b.1.comp_algebraMap.symm))))
variable {ι : Type w} {κ : Type*} {z : ι → A} {t : κ → B}
open MvPolynomial
public def UnramCoord (f : R →+* A) (z : ι → A) : Prop :=
  (eval₂Hom f z).FormallyUnramified
lemma formalChart_iff : f.FormalChart z ↔ f.FormalCoord z ∧ f.UnramCoord z :=
  formallyEtale_iff
lemma FormalChart.formalCoord (h : f.FormalChart z) : f.FormalCoord z :=
  (formalChart_iff.mp h).1
lemma FormalChart.unramCoord (h : f.FormalChart z) : f.UnramCoord z :=
  (formalChart_iff.mp h).2
lemma FormalCoord.formallySmooth (h : f.FormalCoord z) : f.FormallySmooth := by
  have : (eval₂Hom f z).comp (algebraMap R _) = f := RingHom.ext (eval₂Hom_C _ _)
  rw [← this]
  exact .comp (formallySmooth_algebraMap.mpr inferInstance) h
lemma FormalChart.formallySmooth (h : f.FormalChart z) : f.FormallySmooth :=
  h.formalCoord.formallySmooth
lemma FormalCoord.lift (hf : f.FormalCoord z)
    {p : B →+* C} (surj : Surjective p) (nilp : IsNilpotent (ker p))
    {r : R →+* B} {a : A →+* C} (h : p.comp r = a.comp f)
    (v : ι → B) (hv : ∀ i, p (v i) = a (z i)) :
    ∃ b : A →+* B, p.comp b = a ∧ b.comp f = r ∧ ∀ i, b (z i) = v i := by
  obtain ⟨b, hp, hb⟩ := FormallySmooth.lift hf surj nilp
    (r := eval₂Hom r v) (a := a) (by rw [comp_eval₂Hom, comp_eval₂Hom, h, funext hv])
  refine ⟨b, hp, RingHom.ext fun x ↦ ?_, fun i ↦ ?_⟩
  · simpa using RingHom.congr_fun hb (MvPolynomial.C x)
  · simpa using RingHom.congr_fun hb (X i)
lemma UnramCoord.ext (hf : f.UnramCoord z)
    {p : B →+* C} (nilp : IsNilpotent (ker p)) {a b : A →+* B}
    (h : p.comp a = p.comp b) (hh : a.comp f = b.comp f)
    (hz : ∀ i, a (z i) = b (z i)) : a = b :=
  FormallyUnramified.ext hf nilp h (by rw [comp_eval₂Hom, comp_eval₂Hom, hh, funext hz])
lemma FormalCoord.of_lift (h : ∀ ⦃D : Type max u v w⦄ [CommRing D] (p : D →+* A),
    Surjective p → ker p ^ 2 = ⊥ → ∀ (r : R →+* D), p.comp r = f →
    ∀ v : ι → D, (∀ i, p (v i) = z i) →
    ∃ b : A →+* D, p.comp b = RingHom.id _ ∧ b.comp f = r ∧ ∀ i, b (z i) = v i) :
    f.FormalCoord z := by
  refine FormallySmooth.of_lift fun D _ p surj sq r hr ↦ ?_
  obtain ⟨b, hp, hb, hz⟩ := h p surj sq (r.comp MvPolynomial.C)
    (by rw [← RingHom.comp_assoc, hr]; exact RingHom.ext (eval₂Hom_C _ _))
    (fun i ↦ r (X i)) (fun i ↦ by simpa using RingHom.congr_fun hr (X i))
  refine ⟨b, hp, ringHom_ext (fun x ↦ ?_) (fun i ↦ ?_)⟩
  · rw [RingHom.comp_apply, eval₂Hom_C]
    exact RingHom.congr_fun hb x
  · simpa using hz i
lemma UnramCoord.of_ext (h : ∀ ⦃D : Type v⦄ [CommRing D] (p : D →+* A),
    ker p ^ 2 = ⊥ → ∀ (a b : A →+* D), p.comp a = RingHom.id _ →
    p.comp b = RingHom.id _ → a.comp f = b.comp f →
    (∀ i, a (z i) = b (z i)) → a = b) :
    f.UnramCoord z :=
  FormallyUnramified.of_ext fun _ _ p sq a b ha hb hab ↦ h p sq a b ha hb
    (RingHom.ext fun x ↦ by simpa using RingHom.congr_fun hab (MvPolynomial.C x))
    (fun i ↦ by simpa using RingHom.congr_fun hab (X i))
lemma FormalCoord.restrict (h : f.FormalCoord z) {e : κ → ι} (he : Injective e) :
    f.FormalCoord (z ∘ e) := by
  refine of_lift fun D _ p surj sq r hr v hv ↦ ?_
  choose w hw using fun i ↦ surj (z i)
  obtain ⟨b, hp, hb, hz⟩ := h.lift surj ⟨2, sq⟩ (a := RingHom.id _) hr (extend e v w) (by
    intro i
    by_cases hi : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [he.extend_apply]
      exact hv j
    · rw [extend_apply' _ _ _ hi]
      exact hw i)
  exact ⟨b, hp, hb, fun j ↦ (hz (e j)).trans (he.extend_apply _ _ _)⟩
lemma UnramCoord.mono (h : f.UnramCoord z) {w : κ → A}
    (hw : Set.range z ⊆ Set.range w) : f.UnramCoord w := by
  refine of_ext fun D _ p sq a b ha hb hab he ↦ h.ext ⟨2, sq⟩ (ha.trans hb.symm) hab fun i ↦ ?_
  obtain ⟨j, hj⟩ := hw ⟨i, rfl⟩
  rw [← hj, he]
lemma FormalChart.reindex (h : f.FormalChart z) (e : κ ≃ ι) :
    f.FormalChart (z ∘ e) :=
  formalChart_iff.mpr ⟨h.formalCoord.restrict e.injective, h.unramCoord.mono
    (by rw [e.surjective.range_comp])⟩
lemma formalCoord_empty [IsEmpty ι] : f.FormalCoord z ↔ f.FormallySmooth := by
  refine ⟨FormalCoord.formallySmooth, fun h ↦ FormalCoord.of_lift fun D _ p surj sq r hr v hv ↦ ?_⟩
  obtain ⟨b, hp, hb⟩ := h.lift surj ⟨2, sq⟩ (a := RingHom.id _) hr
  exact ⟨b, hp, hb, isEmptyElim⟩
lemma FormallyUnramified.unramCoord (h : f.FormallyUnramified) (z : ι → A) : f.UnramCoord z :=
  UnramCoord.of_ext fun _ _ _ sq _ _ ha hb hab _ ↦ h.ext ⟨2, sq⟩ (ha.trans hb.symm) hab
lemma unramCoord_empty [IsEmpty ι] : f.UnramCoord z ↔ f.FormallyUnramified :=
  ⟨fun h ↦ .of_ext fun _ _ _ sq _ _ ha hb hab ↦ h.ext ⟨2, sq⟩ (ha.trans hb.symm) hab isEmptyElim,
   fun h ↦ h.unramCoord _⟩
lemma formalChart_empty [IsEmpty ι] : f.FormalChart z ↔ f.FormallyEtale := by
  rw [formalChart_iff, formallyEtale_iff, formalCoord_empty, unramCoord_empty]
lemma formalChart_X (R ι : Type*) [CommRing R] :
    (algebraMap R (MvPolynomial ι R)).FormalChart X := by
  have : eval₂Hom (algebraMap R (MvPolynomial ι R)) X = RingHom.id _ :=
    ringHom_ext (fun x ↦ eval₂Hom_C _ _ x) (by simp)
  rw [FormalChart, this]
  exact .id _
lemma FormalCoord.comp (hf : f.FormalCoord z) (hg : g.FormalCoord t) :
    (g.comp f).FormalCoord (Sum.elim (g ∘ z) t) := by
  refine of_lift fun D _ p surj sq r hr v hv ↦ ?_
  obtain ⟨a, ha, ha', hz⟩ := hf.lift surj ⟨2, sq⟩ hr (v ∘ Sum.inl) (fun i ↦ hv (.inl i))
  obtain ⟨b, hp, hb, ht⟩ := hg.lift surj ⟨2, sq⟩ (a := RingHom.id _) ha
    (v ∘ Sum.inr) (fun j ↦ hv (.inr j))
  refine ⟨b, hp, by rw [← RingHom.comp_assoc, hb, ha'], fun i ↦ ?_⟩
  cases i with
  | inl i => exact (RingHom.congr_fun hb (z i)).trans (hz i)
  | inr j => exact ht j
lemma UnramCoord.comp (hf : f.UnramCoord z) (hg : g.UnramCoord t) :
    (g.comp f).UnramCoord (Sum.elim (g ∘ z) t) := by
  refine of_ext fun D _ p sq a b ha hb hab he ↦ ?_
  refine hg.ext ⟨2, sq⟩ (ha.trans hb.symm) ?_ (fun j ↦ he (.inr j))
  exact hf.ext ⟨2, sq⟩ (by rw [← RingHom.comp_assoc, ha, ← RingHom.comp_assoc _ b, hb])
    hab (fun i ↦ he (.inl i))
lemma FormalChart.comp (hf : f.FormalChart z) (hg : g.FormalChart t) :
    (g.comp f).FormalChart (Sum.elim (g ∘ z) t) :=
  formalChart_iff.mpr ⟨hf.formalCoord.comp hg.formalCoord, hf.unramCoord.comp hg.unramCoord⟩
lemma FormalCoord.postcomp (hf : f.FormalCoord z) (hg : g.FormallySmooth) :
    (g.comp f).FormalCoord (g ∘ z) := by
  unfold FormalCoord
  change (eval₂Hom (g.comp f) (fun i ↦ g (z i))).FormallySmooth
  rw [← comp_eval₂Hom]
  exact .comp hf hg
lemma UnramCoord.postcomp (hf : f.UnramCoord z) (hg : g.FormallyUnramified) :
    (g.comp f).UnramCoord (g ∘ z) := by
  unfold UnramCoord
  change (eval₂Hom (g.comp f) (fun i ↦ g (z i))).FormallyUnramified
  rw [← comp_eval₂Hom]
  exact .comp hf hg
lemma FormalChart.postcomp (hf : f.FormalChart z) (hg : g.FormallyEtale) :
    (g.comp f).FormalChart (g ∘ z) := by
  unfold FormalChart
  change (eval₂Hom (g.comp f) (fun i ↦ g (z i))).FormallyEtale
  rw [← comp_eval₂Hom]
  exact .comp hf hg
lemma FormalCoord.precomp (hg : g.FormalCoord t) (hf : f.FormallySmooth) :
    (g.comp f).FormalCoord t :=
  ((formalCoord_empty (z := Empty.elim)).mpr hf |>.comp hg).restrict Sum.inr_injective
lemma UnramCoord.precomp (hg : g.UnramCoord t) (hf : f.FormallyUnramified) :
    (g.comp f).UnramCoord t := by
  apply ((hf.unramCoord Empty.elim).comp hg).mono
  rintro _ ⟨(_|i), rfl⟩
  · contradiction
  · exact ⟨i, rfl⟩
lemma FormalChart.precomp (hg : g.FormalChart t) (hf : f.FormallyEtale) :
    (g.comp f).FormalChart t :=
  formalChart_iff.mpr ⟨hg.formalCoord.precomp hf.formallySmooth,
    hg.unramCoord.precomp hf.formallyUnramified⟩
lemma FormalCoord.of_comp (h : (g.comp f).FormalCoord (Sum.elim (g ∘ z) t))
    (hf : f.UnramCoord z) : g.FormalCoord t := by
  refine of_lift fun D _ p surj sq r hr v hv ↦ ?_
  obtain ⟨b, hp, hb, ht⟩ := h.lift surj ⟨2, sq⟩ (r := r.comp f) (a := RingHom.id _)
    (by rw [← RingHom.comp_assoc, hr]; rfl) (Sum.elim (r ∘ z) v)
    (Sum.rec (fun i ↦ RingHom.congr_fun hr (z i)) hv)
  exact ⟨b, hp, hf.ext ⟨2, sq⟩ (by rw [← RingHom.comp_assoc, hp, hr]; rfl)
    hb (fun i ↦ ht (.inl i)), fun j ↦ ht (.inr j)⟩
lemma UnramCoord.of_comp (h : (g.comp f).UnramCoord (Sum.elim (g ∘ z) t)) :
    g.UnramCoord t :=
  of_ext fun _ _ _ sq _ _ ha hb hab he ↦ h.ext ⟨2, sq⟩ (ha.trans hb.symm)
    (by rw [← RingHom.comp_assoc, hab, RingHom.comp_assoc])
    (Sum.rec (fun i ↦ RingHom.congr_fun hab (z i)) he)
lemma FormalChart.of_comp (h : (g.comp f).FormalChart (Sum.elim (g ∘ z) t))
    (hf : f.UnramCoord z) : g.FormalChart t :=
  formalChart_iff.mpr ⟨h.formalCoord.of_comp hf, h.unramCoord.of_comp⟩
lemma FormalCoord.of_precomp (h : (g.comp f).FormalCoord t) (hf : f.FormallyUnramified) :
    g.FormalCoord t := by
  refine of_lift fun D _ p surj sq r hr v hv ↦ ?_
  obtain ⟨b, hp, hb, ht⟩ := h.lift surj ⟨2, sq⟩ (r := r.comp f) (a := RingHom.id _)
    (by rw [← RingHom.comp_assoc, hr]; rfl) v hv
  exact ⟨b, hp, hf.ext ⟨2, sq⟩ (by rw [← RingHom.comp_assoc, hp, hr]; rfl) hb, ht⟩
lemma UnramCoord.of_precomp (h : (g.comp f).UnramCoord t) : g.UnramCoord t :=
  of_ext fun _ _ _ sq _ _ ha hb hab he ↦ h.ext ⟨2, sq⟩ (ha.trans hb.symm)
    (by rw [← RingHom.comp_assoc, hab, RingHom.comp_assoc]) he
lemma FormalChart.of_precomp (h : (g.comp f).FormalChart t) (hf : f.FormallyUnramified) :
    g.FormalChart t :=
  formalChart_iff.mpr ⟨h.formalCoord.of_precomp hf, h.unramCoord.of_precomp⟩
lemma FormalCoord.formallySmooth_of_comp (h : (g.comp f).FormalCoord (g ∘ z))
    (hf : f.UnramCoord z) : g.FormallySmooth :=
  .of_comp hf (by rw [comp_eval₂Hom]; exact h)
lemma UnramCoord.formallyUnramified_of_comp (h : (g.comp f).UnramCoord (g ∘ z)) :
    g.FormallyUnramified :=
  .of_comp (f := eval₂Hom f z) (by rw [comp_eval₂Hom]; exact h)
lemma FormalChart.formallyEtale_of_comp (h : (g.comp f).FormalChart (g ∘ z))
    (hf : f.UnramCoord z) : g.FormallyEtale :=
  .of_comp hf (by rw [comp_eval₂Hom]; exact h)
section Quotient
variable {w : κ → A}
lemma FormalCoord.quotient (h : f.FormalCoord (Sum.elim z w))
    (hg : Surjective g) (hk : ker g = Ideal.span (Set.range z)) :
    (g.comp f).FormalCoord (g ∘ w) := by
  refine of_lift fun D _ p surj sq r hr v hv ↦ ?_
  have hz (i) : g (z i) = 0 :=
    show z i ∈ ker g from hk.symm ▸ Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨a, hp, hr', he⟩ := h.lift surj ⟨2, sq⟩ hr (Sum.elim 0 v)
    (Sum.rec (fun i ↦ (map_zero p).trans (hz i).symm) hv)
  have ha : ker g ≤ ker a := by
    rw [hk, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact he (.inl i)
  let b := g.liftOfSurjective hg ⟨a, ha⟩
  have hb : b.comp g = a := g.liftOfSurjective_comp ..
  exact ⟨b, (RingHom.cancel_right hg).mp (by rw [RingHom.comp_assoc, hb, hp]; rfl),
    by rw [← RingHom.comp_assoc, hb, hr'], fun j ↦
      (RingHom.congr_fun hb (w j)).trans (he (.inr j))⟩
lemma UnramCoord.quotient (h : f.UnramCoord (Sum.elim z w))
    (hg : g.FormallyUnramified) (hz : ∀ i, g (z i) = 0) :
    (g.comp f).UnramCoord (g ∘ w) := by
  refine of_ext fun D _ p sq a b ha hb hab hw ↦ ?_
  refine (h.postcomp hg).ext ⟨2, sq⟩ (ha.trans hb.symm) hab (Sum.rec (fun i ↦ ?_) hw)
  simp [hz]
lemma FormalChart.quotient (h : f.FormalChart (Sum.elim z w))
    (hg : Surjective g) (hk : ker g = Ideal.span (Set.range z)) :
    (g.comp f).FormalChart (g ∘ w) :=
  formalChart_iff.mpr ⟨h.formalCoord.quotient hg hk, h.unramCoord.quotient (.of_surjective hg)
    fun i ↦ show z i ∈ ker g from hk.symm ▸ Ideal.subset_span ⟨i, rfl⟩⟩
lemma FormalCoord.formallySmooth_quotient (h : f.FormalCoord z)
    (hg : Surjective g) (hk : ker g = Ideal.span (Set.range z)) :
    (g.comp f).FormallySmooth := by
  have hh : f.FormalCoord (Sum.elim z Empty.elim) := by
    convert h.restrict (Equiv.sumEmpty ι Empty).injective using 1
    exact funext (Sum.rec (fun _ ↦ rfl) isEmptyElim)
  exact formalCoord_empty.mp (hh.quotient hg hk)
lemma FormalCoord.quotient_set (h : f.FormalCoord z) {s : Set ι}
    (hg : Surjective g) (hk : ker g = Ideal.span (z '' s)) :
    (g.comp f).FormalCoord (fun i : ↥(sᶜ) ↦ g (z i)) := by
  classical
  have hh : f.FormalCoord (Sum.elim (s.domRestrict z) (sᶜ.domRestrict z)) := by
    convert h.restrict (Equiv.Set.sumCompl s).injective using 1
    exact funext (Sum.rec (fun _ ↦ rfl) (fun _ ↦ rfl))
  exact hh.quotient hg (by rw [Set.range_domRestrict, hk])
lemma FormalChart.formallyEtale_quotient (h : f.FormalChart z)
    (hg : Surjective g) (hk : ker g = Ideal.span (Set.range z)) :
    (g.comp f).FormallyEtale := by
  have hh : f.FormalChart (Sum.elim z Empty.elim) := by
    convert h.reindex (Equiv.sumEmpty ι Empty) using 1
    exact funext (Sum.rec (fun _ ↦ rfl) isEmptyElim)
  exact formalChart_empty.mp (hh.quotient hg hk)
lemma FormalChart.quotient_set (h : f.FormalChart z) {s : Set ι}
    (hg : Surjective g) (hk : ker g = Ideal.span (z '' s)) :
    (g.comp f).FormalChart (fun i : ↥(sᶜ) ↦ g (z i)) := by
  classical
  have hh : f.FormalChart (Sum.elim (s.domRestrict z) (sᶜ.domRestrict z)) := by
    convert h.reindex (Equiv.Set.sumCompl s) using 1
    exact funext (Sum.rec (fun _ ↦ rfl) (fun _ ↦ rfl))
  exact hh.quotient hg (by rw [Set.range_domRestrict, hk])
end Quotient
section BaseChange
variable {S : Type*} [CommRing S] [Algebra R S] [Algebra R A]
  [Algebra R B] [Algebra A B] [Algebra S B] [IsScalarTower R S B] [IsScalarTower R A B]
lemma _root_.Algebra.IsPushout.exists_ringHom (H : Algebra.IsPushout R S A B)
    {a : S →+* C} {b : A →+* C} (hab : a.comp (algebraMap R S) = b.comp (algebraMap R A)) :
    ∃ c : B →+* C, c.comp (algebraMap S B) = a ∧ c.comp (algebraMap A B) = b := by
  let := (a.comp (algebraMap R S)).toAlgebra
  let x : S →ₐ[R] C := ⟨a, fun _ ↦ rfl⟩
  let y : A →ₐ[R] C := ⟨b, RingHom.congr_fun hab.symm⟩
  have h : ∀ i j, x i * y j = y j * x i := fun _ _ ↦ mul_comm ..
  exact ⟨(Algebra.pushoutDesc B x y h).toRingHom,
    RingHom.ext (Algebra.pushoutDesc_left B x y h), RingHom.ext (Algebra.pushoutDesc_right B x y h)⟩
lemma _root_.Algebra.IsPushout.ringHom_ext (H : Algebra.IsPushout R S A B)
    {a b : B →+* C} (h : a.comp (algebraMap S B) = b.comp (algebraMap S B))
    (h' : a.comp (algebraMap A B) = b.comp (algebraMap A B)) : a = b := by
  let := (b.comp (algebraMap R B)).toAlgebra
  have he : a.comp (algebraMap R B) = b.comp (algebraMap R B) := by
    rw [IsScalarTower.algebraMap_eq R S B, ← RingHom.comp_assoc, h, RingHom.comp_assoc]
  let x : B →ₐ[R] C := ⟨a, RingHom.congr_fun he⟩
  let y : B →ₐ[R] C := ⟨b, fun _ ↦ rfl⟩
  have e : x = y := Algebra.IsPushout.algHom_ext (S := S) (R' := A) B
    (AlgHom.ext (RingHom.congr_fun h')) (AlgHom.ext (RingHom.congr_fun h))
  exact congrArg AlgHom.toRingHom e
lemma FormalCoord.baseChange (h : (algebraMap R A).FormalCoord z)
    (H : Algebra.IsPushout R S A B) :
    (algebraMap S B).FormalCoord (algebraMap A B ∘ z) := by
  refine of_lift fun D _ p surj sq r hr v hv ↦ ?_
  obtain ⟨a, hp, ha, hz⟩ := h.lift surj ⟨2, sq⟩ (a := algebraMap A B)
    (r := r.comp (algebraMap R S))
    (by rw [← RingHom.comp_assoc, hr, ← IsScalarTower.algebraMap_eq,
      ← IsScalarTower.algebraMap_eq]) v hv
  obtain ⟨b, hb, hb'⟩ := H.exists_ringHom ha.symm
  refine ⟨b, H.ringHom_ext ?_ ?_, hb, fun i ↦
    (RingHom.congr_fun hb' (z i)).trans (hz i)⟩
  · rw [RingHom.comp_assoc, hb, hr]; rfl
  · rw [RingHom.comp_assoc, hb', hp]; rfl
lemma UnramCoord.baseChange (h : (algebraMap R A).UnramCoord z)
    (H : Algebra.IsPushout R S A B) :
    (algebraMap S B).UnramCoord (algebraMap A B ∘ z) := by
  refine of_ext fun D _ p sq a b ha hb hab hz ↦ H.ringHom_ext hab
    (h.ext ⟨2, sq⟩ ?_ ?_ hz)
  · rw [← RingHom.comp_assoc, ha, ← RingHom.comp_assoc _ b, hb]
  · rw [RingHom.comp_assoc, RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq,
      IsScalarTower.algebraMap_eq R S B, ← RingHom.comp_assoc, hab, RingHom.comp_assoc]
lemma FormalChart.baseChange (h : (algebraMap R A).FormalChart z)
    (H : Algebra.IsPushout R S A B) :
    (algebraMap S B).FormalChart (algebraMap A B ∘ z) :=
  formalChart_iff.mpr ⟨h.formalCoord.baseChange H, h.unramCoord.baseChange H⟩
end BaseChange
end RingHom
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Smooth.Basic ===
section
section
noncomputable section
open CategoryTheory Filter Topology
namespace AlgebraicGeometry
universe u
variable {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
lemma locallyOfFinitePresentation_of_comp_ft (f : X ⟶ Y) (g : Y ⟶ Z)
    [LocallyOfFinitePresentation (OAI.c f g)] [LocallyOfFiniteType g] :
    LocallyOfFinitePresentation f := by
  refine (HasRingHomProperty.iff_exists_appLE (P := @LocallyOfFinitePresentation)
    ((RingHom.finitePresentation_stableUnderComposition.stableUnderCompositionWithLocalizationAway
      RingHom.finitePresentation_holdsForLocalizationAway).left)).mpr fun x ↦ ?_
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
    (show g (f x) ∈ (⊤ : Z.Opens) from trivial)
  obtain ⟨V, hV, hxV, leV⟩ := exists_isAffineOpen_mem_and_subset
    (show f x ∈ g ⁻¹ᵁ U from hxU)
  obtain ⟨W, hW, hxW, leW⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ f ⁻¹ᵁ V from hxV)
  refine ⟨⟨V, hV⟩, ⟨W, hW⟩, hxW, leW,
    RingHom.FinitePresentation.of_comp_finiteType _ ?_ (g.finiteType_appLE hU hV leV)⟩
  rw [← CommRingCat.hom_comp]
  erw [f.appLE_comp_appLE]
  exact (OAI.c f g).finitePresentation_appLE hU hW _
namespace Scheme.Hom
variable {x : X}
lemma fpAt (f : X ⟶ Y) [LocallyOfFinitePresentation f] (x : X) : f.FPAt x :=
  ⟨⊤, trivial, inferInstance⟩
lemma fp_iff_forall_fpAt : LocallyOfFinitePresentation f ↔ ∀ x, f.FPAt x := by
  refine ⟨fun _ ↦ fpAt f, fun h ↦ ?_⟩
  choose U hx hU using h
  have : IsZariskiLocalAtSource (@LocallyOfFinitePresentation : MorphismProperty Scheme) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := (@LocallyOfFinitePresentation : MorphismProperty Scheme)) U
    (top_le_iff.mp ?_) hU
  exact fun x _ ↦ le_iSup U x (hx x)
lemma FPAt.eventually (h : f.FPAt x) : ∀ᶠ y in 𝓝 x, f.FPAt y := by
  obtain ⟨U, hx, hU⟩ := h
  exact mem_of_superset (U.isOpen.mem_nhds hx) fun y hy ↦ ⟨U, hy, hU⟩
lemma FPAt.shrink (h : f.FPAt x) {U : X.Opens} (hx : x ∈ U) :
    ∃ V ≤ U, x ∈ V ∧ LocallyOfFinitePresentation (OAI.c V.ι f) := by
  obtain ⟨V, hxV, hV⟩ := h
  refine ⟨U ⊓ V, inf_le_left, ⟨hx, hxV⟩, ?_⟩
  simp only [OAI.c]; rw [← X.homOfLE_ι (inf_le_right (a := U) (b := V)), Category.assoc]
  infer_instance
lemma FPAt.comp (hf : f.FPAt x) (hg : g.FPAt (f x)) : (OAI.c f g).FPAt x := by
  obtain ⟨U, hx, hU⟩ := hg
  obtain ⟨V, leV, hxV, hV⟩ := hf.shrink (show x ∈ f ⁻¹ᵁ U from hx)
  have : LocallyOfFinitePresentation (OAI.c (f.resLE U V leV) U.ι) := by simp only [OAI.c]; rwa [f.resLE_comp_ι]
  have := locallyOfFinitePresentation_of_comp_ft (f.resLE U V leV) U.ι
  refine ⟨V, hxV, ?_⟩
  simp only [OAI.c]; rw [← Category.assoc, ← f.resLE_comp_ι leV, Category.assoc]
  infer_instance
lemma FPAt.of_comp_ft (h : (OAI.c f g).FPAt x) {U : Y.Opens} (hx : f x ∈ U)
    [LocallyOfFiniteType (OAI.c U.ι g)] : f.FPAt x := by
  obtain ⟨V, leV, hxV, hV⟩ := h.shrink (show x ∈ f ⁻¹ᵁ U from hx)
  simp only [OAI.c] at hV; rw [← Category.assoc, ← f.resLE_comp_ι leV, Category.assoc] at hV
  have := locallyOfFinitePresentation_of_comp_ft (f.resLE U V leV) (OAI.c U.ι g)
  refine ⟨V, hxV, ?_⟩
  simp only [OAI.c]; rw [← f.resLE_comp_ι leV]
  infer_instance
lemma FPAt.of_comp (h : (OAI.c f g).FPAt x) (hg : g.FPAt (f x)) : f.FPAt x :=
  let ⟨_U, hx, _hU⟩ := hg
  h.of_comp_ft hx
lemma FPAt.of_open (h : (OAI.c f g).FPAt x) [IsOpenImmersion f] : g.FPAt (f x) := by
  obtain ⟨U, hx, hU⟩ := h
  simp only [OAI.c] at hU; rw [← Category.assoc] at hU
  refine ⟨(OAI.c U.ι f).opensRange, ⟨⟨x, hx⟩, rfl⟩, ?_⟩
  simp only [OAI.c]; rw [← isoOpensRange_inv_comp, Category.assoc]
  infer_instance
variable {X' Y' : Scheme.{u}} {f' : X' ⟶ Y'} {i : X' ⟶ X} {j : Y' ⟶ Y} {x' : X'}
lemma FPAt.baseChange (sq : IsPullback i f' f j) (hf : f.FPAt (i x')) :
    f'.FPAt x' := by
  obtain ⟨U, hx, hU⟩ := hf
  exact ⟨i ⁻¹ᵁ U, hx, MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation)
    ((isPullback_morphismRestrict i U).paste_vert sq) hU⟩
lemma smoothAt (f : X ⟶ Y) [Smooth f] (x : X) : f.SmoothAt x :=
  ⟨f.fpAt x, mem_smoothLocus.mp ((f.smoothLocus_eq_top).ge (show x ∈ (⊤ : X.Opens) from trivial))⟩
lemma etaleAt (f : X ⟶ Y) [AlgebraicGeometry.Etale f] (x : X) : f.EtaleAt x :=
  ⟨f.fpAt x, RingHom.formallyEtale_iff.mpr
    ⟨(f.smoothAt x).formal, FormallyUnramified.stalkMap _ _⟩⟩
lemma EtaleAt.smoothAt (h : f.EtaleAt x) : f.SmoothAt x :=
  ⟨h.fpAt, h.formal.formallySmooth⟩
lemma smooth_iff_forall_smoothAt : Smooth f ↔ ∀ x, f.SmoothAt x := by
  refine ⟨fun _ ↦ f.smoothAt, fun h ↦ ?_⟩
  have := fp_iff_forall_fpAt.mpr (fun x ↦ (h x).fpAt)
  exact smoothLocus_eq_top_iff.mp (top_le_iff.mp fun x _ ↦ mem_smoothLocus.mpr (h x).formal)
variable {ι κ : Type*} {z : ι → X.Os x} {t : κ → Y.Os (f x)}
lemma Coord.smoothAt (h : f.Coord x z) : f.SmoothAt x :=
  ⟨h.fpAt, h.formal.formallySmooth⟩
lemma Chart.coord (h : f.Chart x z) : f.Coord x z :=
  ⟨h.fpAt, h.formal.formalCoord⟩
lemma Chart.smoothAt (h : f.Chart x z) : f.SmoothAt x :=
  h.coord.smoothAt
lemma Coord.restrict (h : f.Coord x z) {e : κ → ι} (he : Function.Injective e) :
    f.Coord x (z ∘ e) :=
  ⟨h.fpAt, h.formal.restrict he⟩
lemma Chart.reindex (h : f.Chart x z) (e : κ ≃ ι) : f.Chart x (z ∘ e) :=
  ⟨h.fpAt, h.formal.reindex e⟩
lemma coord_empty [IsEmpty ι] : f.Coord x z ↔ f.SmoothAt x :=
  ⟨Coord.smoothAt, fun h ↦ ⟨h.fpAt, RingHom.formalCoord_empty.mpr h.formal⟩⟩
lemma chart_empty [IsEmpty ι] : f.Chart x z ↔ f.EtaleAt x :=
  ⟨fun h ↦ ⟨h.fpAt, RingHom.formalChart_empty.mp h.formal⟩,
   fun h ↦ ⟨h.fpAt, RingHom.formalChart_empty.mpr h.formal⟩⟩
lemma SmoothAt.comp (hf : f.SmoothAt x) (hg : g.SmoothAt (f x)) :
    (OAI.c f g).SmoothAt x :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hg.formal.comp hf.formal⟩
lemma SmoothAt.of_comp (h : (OAI.c f g).SmoothAt x) (hg : g.EtaleAt (f x)) :
    f.SmoothAt x :=
  ⟨h.fpAt.of_comp hg.fpAt,
    .of_comp hg.formal.formallyUnramified (by rw [← comp_mapOs]; exact h.formal)⟩
lemma Coord.comp (hf : f.Coord x z) (hg : g.Coord (f x) t) :
    (OAI.c f g).Coord x (Sum.elim (f.mapOs x ∘ t) z) :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hg.formal.comp hf.formal⟩
lemma Coord.postcomp (hf : f.Coord x z) (hg : g.SmoothAt (f x)) :
    (OAI.c f g).Coord x z :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hf.formal.precomp hg.formal⟩
lemma Coord.precomp (hg : g.Coord (f x) t) (hf : f.SmoothAt x) :
    (OAI.c f g).Coord x (f.mapOs x ∘ t) :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hg.formal.postcomp hf.formal⟩
lemma Coord.of_comp (h : (OAI.c f g).Coord x (Sum.elim (f.mapOs x ∘ t) z))
    (hg : g.Chart (f x) t) : f.Coord x z := by
  have hr := h.formal
  rw [comp_mapOs] at hr
  exact ⟨h.fpAt.of_comp hg.fpAt, hr.of_comp hg.formal.unramCoord⟩
lemma Coord.of_postcomp (h : (OAI.c f g).Coord x z) (hg : g.EtaleAt (f x)) :
    f.Coord x z := by
  have hr := h.formal
  rw [comp_mapOs] at hr
  exact ⟨h.fpAt.of_comp hg.fpAt, hr.of_precomp hg.formal.formallyUnramified⟩
lemma Coord.smoothAt_of_comp (h : (OAI.c f g).Coord x (f.mapOs x ∘ t))
    (hg : g.Chart (f x) t) : f.SmoothAt x := by
  have hr := h.formal
  rw [comp_mapOs] at hr
  exact ⟨h.fpAt.of_comp hg.fpAt, hr.formallySmooth_of_comp hg.formal.unramCoord⟩
lemma EtaleAt.comp (hf : f.EtaleAt x) (hg : g.EtaleAt (f x)) :
    (OAI.c f g).EtaleAt x :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hg.formal.comp hf.formal⟩
lemma EtaleAt.of_comp (h : (OAI.c f g).EtaleAt x) (hg : g.EtaleAt (f x)) :
    f.EtaleAt x :=
  ⟨h.fpAt.of_comp hg.fpAt,
    .of_comp hg.formal.formallyUnramified (by rw [← comp_mapOs]; exact h.formal)⟩
lemma Chart.comp (hf : f.Chart x z) (hg : g.Chart (f x) t) :
    (OAI.c f g).Chart x (Sum.elim (f.mapOs x ∘ t) z) :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hg.formal.comp hf.formal⟩
lemma Chart.postcomp (hf : f.Chart x z) (hg : g.EtaleAt (f x)) :
    (OAI.c f g).Chart x z :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hf.formal.precomp hg.formal⟩
lemma Chart.precomp (hg : g.Chart (f x) t) (hf : f.EtaleAt x) :
    (OAI.c f g).Chart x (f.mapOs x ∘ t) :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hg.formal.postcomp hf.formal⟩
lemma Chart.of_comp (h : (OAI.c f g).Chart x (Sum.elim (f.mapOs x ∘ t) z))
    (hg : g.Chart (f x) t) : f.Chart x z := by
  have hr := h.formal
  rw [comp_mapOs] at hr
  exact ⟨h.fpAt.of_comp hg.fpAt, hr.of_comp hg.formal.unramCoord⟩
lemma Chart.of_postcomp (h : (OAI.c f g).Chart x z) (hg : g.EtaleAt (f x)) :
    f.Chart x z := by
  have hr := h.formal
  rw [comp_mapOs] at hr
  exact ⟨h.fpAt.of_comp hg.fpAt, hr.of_precomp hg.formal.formallyUnramified⟩
lemma Chart.etaleAt_of_comp (h : (OAI.c f g).Chart x (f.mapOs x ∘ t))
    (hg : g.Chart (f x) t) : f.EtaleAt x := by
  have hr := h.formal
  rw [comp_mapOs] at hr
  exact ⟨h.fpAt.of_comp hg.fpAt, hr.formallyEtale_of_comp hg.formal.unramCoord⟩
section
variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  {a : R →+* A} {b : A →+* B} {w : ι → A}
lemma _root_.RingHom.FormalCoord.of_postcomp_bijective
    (h : (b.comp a).FormalCoord (b ∘ w)) (hb : Function.Bijective b) : a.FormalCoord w := by
  let e := RingEquiv.ofBijective b hb
  simpa only [Function.comp_def, show ∀ x, e.symm.toRingHom (b x) = x from e.symm_apply_apply,
    show e.symm.toRingHom.comp (b.comp a) = a from RingHom.ext fun _ ↦ e.symm_apply_apply _]
    using h.postcomp (g := e.symm.toRingHom) (.of_bijective e.symm.bijective)
lemma _root_.RingHom.FormalChart.of_postcomp_bijective
    (h : (b.comp a).FormalChart (b ∘ w)) (hb : Function.Bijective b) : a.FormalChart w := by
  let e := RingEquiv.ofBijective b hb
  simpa only [Function.comp_def, show ∀ x, e.symm.toRingHom (b x) = x from e.symm_apply_apply,
    show e.symm.toRingHom.comp (b.comp a) = a from RingHom.ext fun _ ↦ e.symm_apply_apply _]
    using h.postcomp (g := e.symm.toRingHom) (.of_bijective e.symm.bijective)
end
private lemma bijective_stalk_open (f : X ⟶ Y) [IsOpenImmersion f] (x : X) :
    Function.Bijective (f.mapOs x) :=
  ConcreteCategory.bijective_of_isIso (f.stalkMap x)
lemma Coord.of_open (h : (OAI.c f g).Coord x (f.mapOs x ∘ t)) [IsOpenImmersion f] :
    g.Coord (f x) t := by
  have hr := h.formal
  rw [comp_mapOs] at hr
  exact ⟨h.fpAt.of_open, hr.of_postcomp_bijective (bijective_stalk_open ..)⟩
lemma SmoothAt.of_open (h : (OAI.c f g).SmoothAt x) [IsOpenImmersion f] :
    g.SmoothAt (f x) :=
  (coord_empty (z := Empty.elim)).mp (Coord.of_open (coord_empty.mpr h))
lemma Chart.of_open (h : (OAI.c f g).Chart x (f.mapOs x ∘ t)) [IsOpenImmersion f] :
    g.Chart (f x) t := by
  have hr := h.formal
  rw [comp_mapOs] at hr
  exact ⟨h.fpAt.of_open, hr.of_postcomp_bijective (bijective_stalk_open ..)⟩
lemma EtaleAt.of_open (h : (OAI.c f g).EtaleAt x) [IsOpenImmersion f] :
    g.EtaleAt (f x) :=
  (chart_empty (z := Empty.elim)).mp (Chart.of_open (chart_empty.mpr h))
lemma SmoothAt.eventually (h : f.SmoothAt x) : ∀ᶠ y in 𝓝 x, f.SmoothAt y := by
  obtain ⟨U, hx, hU⟩ := h.fpAt
  let a : U := ⟨x, hx⟩
  have ha : a ∈ (OAI.c U.ι f).smoothLocus :=
    mem_smoothLocus.mpr (((U.ι.smoothAt a).comp h).formal)
  have hop := U.ι.isOpenEmbedding.isOpenMap _ (OAI.c U.ι f).smoothLocus.isOpen
  apply mem_of_superset (hop.mem_nhds (show x ∈ _ from ⟨a, ha, rfl⟩))
  rintro _ ⟨y, hy, rfl⟩
  exact SmoothAt.of_open ⟨Hom.fpAt _ _, mem_smoothLocus.mp hy⟩
lemma SmoothAt.nhds (h : f.SmoothAt x) : ∃ U : X.Opens, x ∈ U ∧ Smooth (OAI.c U.ι f) := by
  obtain ⟨U, hU, op, hx⟩ := mem_nhds_iff.mp h.eventually
  exact ⟨⟨U, op⟩, hx, smooth_iff_forall_smoothAt.mpr fun y ↦
    (smoothAt _ y).comp (hU y.property)⟩
lemma SmoothAt.baseChange (sq : IsPullback i f' f j) (hf : f.SmoothAt (i x')) :
    f'.SmoothAt x' := by
  obtain ⟨U, hx, hU⟩ := hf.nhds
  have : Smooth (OAI.c (i ⁻¹ᵁ U).ι f') := MorphismProperty.of_isPullback (P := @Smooth)
    ((isPullback_morphismRestrict i U).paste_vert sq) hU
  exact (smoothAt (OAI.c (i ⁻¹ᵁ U).ι f') ⟨x', hx⟩).of_open
section affine
variable {U : Y.Opens} {V : X.Opens}
lemma _root_.AlgebraicGeometry.IsAffineOpen.formallyEtale_germOs
    (hV : IsAffineOpen V) (hx : x ∈ V) : (X.germOs V x hx).FormallyEtale := by
  let := (X.germOs V x hx).toAlgebra
  have : IsLocalization.AtPrime (X.Os x) (hV.primeIdealOf ⟨x, hx⟩).asIdeal :=
    hV.isLocalization_stalk ⟨x, hx⟩
  exact RingHom.FormallyEtale.localization (R := Γ(X, V)) (A := X.Os x)
    (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
lemma comp_germOs_appLE (f : X ⟶ Y) (e : V ≤ f ⁻¹ᵁ U) (hx : x ∈ V) :
    (f.mapOs x).comp (Y.germOs U (f x) (e hx)) =
      (X.germOs V x hx).comp (f.appLE U V e).hom :=
  RingHom.ext fun a ↦ (f.mapOs_germOs _ _ _ _).trans
    (X.germOs_res (CategoryTheory.homOfLE e) x hx (f.app U a)).symm
lemma exists_affine_pair_nhds (f : X ⟶ Y) (x : X) :
    ∃ (U : Y.Opens) (V : X.Opens), IsAffineOpen U ∧ IsAffineOpen V ∧
      V ≤ f ⁻¹ᵁ U ∧ x ∈ V := by
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset
    (show f x ∈ (⊤ : Y.Opens) from trivial)
  obtain ⟨V, hV, hxV, e⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ f ⁻¹ᵁ U from hx)
  exact ⟨U, V, hU, hV, e, hxV⟩
lemma formallyUnramified_mapOs_iff (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (e : V ≤ f ⁻¹ᵁ U) (hx : x ∈ V) :
    letI := (f.appLE U V e).hom.toAlgebra
    (f.mapOs x).FormallyUnramified ↔
      hV.primeIdealOf ⟨x, hx⟩ ∈ Algebra.unramifiedLocus Γ(Y, U) Γ(X, V) := by
  let := (f.appLE U V e).hom.toAlgebra
  let := (X.germOs V x hx).toAlgebra
  let := ((X.germOs V x hx).comp (f.appLE U V e).hom).toAlgebra
  let p := (hV.primeIdealOf ⟨x, hx⟩).asIdeal
  have : IsLocalization.AtPrime (X.Os x) p := hV.isLocalization_stalk ⟨x, hx⟩
  have : IsScalarTower Γ(Y, U) Γ(X, V) (X.Os x) := .of_algebraMap_eq' rfl
  refine Iff.trans (b := ((f.mapOs x).comp (Y.germOs U (f x) (e hx))).FormallyUnramified)
    ⟨(hU.formallyEtale_germOs _).formallyUnramified.comp, .of_comp⟩ ?_
  rw [comp_germOs_appLE f e hx]
  exact Algebra.FormallyUnramified.iff_of_equiv ((IsLocalization.algEquiv
    p.primeCompl (X.Os x) (Localization.AtPrime p)).restrictScalars Γ(Y, U))
lemma formallyUnramified_iff_forall_mapOs :
    FormallyUnramified f ↔ ∀ x, (f.mapOs x).FormallyUnramified := by
  refine ⟨fun _ x ↦ FormallyUnramified.stalkMap _ _, fun h ↦
    ⟨fun {U} hU {V} hV e ↦ ?_⟩⟩
  let := (f.appLE U V e).hom.toAlgebra
  refine Algebra.formallyUnramified_iff_forall.mpr fun q ↦ ?_
  have hs : Function.Surjective hV.primeIdealOf := fun q ↦
    ⟨hV.isoSpec.inv q, congrArg (fun (g : Spec Γ(X,V) ⟶ Spec Γ(X,V)) ↦ g q) hV.isoSpec.inv_hom_id⟩
  obtain ⟨⟨x, hx⟩, rfl⟩ := hs q
  exact (formallyUnramified_mapOs_iff hU hV e hx).mp (h x)
lemma eventually_formallyUnramified_mapOs [LocallyOfFiniteType f]
    (h : (f.mapOs x).FormallyUnramified) :
    ∀ᶠ y in 𝓝 x, (f.mapOs y).FormallyUnramified := by
  obtain ⟨U, V, hU, hV, e, hx⟩ := f.exists_affine_pair_nhds x
  let := (f.appLE U V e).hom.toAlgebra
  have : Algebra.FiniteType Γ(Y, U) Γ(X, V) := f.finiteType_appLE hU hV e
  have op : IsOpen (hV.primeIdealOf ⁻¹' Algebra.unramifiedLocus Γ(Y, U) Γ(X, V)) :=
    Algebra.isOpen_unramifiedLocus.preimage hV.isoSpec.hom.continuous
  apply mem_of_superset ((V.ι.isOpenEmbedding.isOpenMap _ op).mem_nhds
    ⟨⟨x, hx⟩, (formallyUnramified_mapOs_iff hU hV e hx).mp h, rfl⟩)
  rintro _ ⟨⟨y, hy⟩, h', rfl⟩
  exact (formallyUnramified_mapOs_iff hU hV e hy).mpr h'
end affine
lemma etaleAt_iff :
    f.EtaleAt x ↔ f.SmoothAt x ∧ (f.mapOs x).FormallyUnramified :=
  ⟨fun h ↦ ⟨h.smoothAt, h.formal.formallyUnramified⟩,
    fun ⟨s, u⟩ ↦ ⟨s.fpAt, RingHom.formallyEtale_iff.mpr ⟨s.formal, u⟩⟩⟩
lemma etale_iff_forall_etaleAt : AlgebraicGeometry.Etale f ↔ ∀ x, f.EtaleAt x := by
  refine ⟨fun _ ↦ f.etaleAt, fun h ↦ ?_⟩
  have := smooth_iff_forall_smoothAt.mpr (fun x ↦ (h x).smoothAt)
  have := formallyUnramified_iff_forall_mapOs.mpr (fun x ↦ (h x).formal.formallyUnramified)
  exact AlgebraicGeometry.Etale.of_formallyUnramified_of_flat _
lemma EtaleAt.eventually (h : f.EtaleAt x) : ∀ᶠ y in 𝓝 x, f.EtaleAt y := by
  obtain ⟨U, hx, hU⟩ := h.smoothAt.nhds
  let y : (U : Scheme) := ⟨x, hx⟩
  have atU := ((U.ι.etaleAt y).comp h).formal.formallyUnramified
  obtain ⟨V, hV, op, hxV⟩ := mem_nhds_iff.mp (eventually_formallyUnramified_mapOs atU)
  apply mem_of_superset ((U.ι.isOpenEmbedding.isOpenMap _ op).mem_nhds ⟨⟨x, hx⟩, hxV, rfl⟩)
  rintro _ ⟨y, hy, rfl⟩
  exact EtaleAt.of_open (etaleAt_iff.mpr ⟨Hom.smoothAt _ y, hV hy⟩)
lemma EtaleAt.nhds (h : f.EtaleAt x) :
    ∃ U : X.Opens, x ∈ U ∧ AlgebraicGeometry.Etale (OAI.c U.ι f) := by
  obtain ⟨U, hU, op, hx⟩ := mem_nhds_iff.mp h.eventually
  exact ⟨⟨U, op⟩, hx, etale_iff_forall_etaleAt.mpr fun y ↦
    (etaleAt _ y).comp (hU y.property)⟩
lemma EtaleAt.baseChange (sq : IsPullback i f' f j) (hf : f.EtaleAt (i x')) :
    f'.EtaleAt x' := by
  obtain ⟨U, hx, hU⟩ := hf.nhds
  have : AlgebraicGeometry.Etale (OAI.c (i ⁻¹ᵁ U).ι f') :=
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Etale)
      ((isPullback_morphismRestrict i U).paste_vert sq) hU
  exact (etaleAt (OAI.c (i ⁻¹ᵁ U).ι f') ⟨x', hx⟩).of_open
lemma FPAt.essFiniteType (h : f.FPAt x) : (f.mapOs x).EssFiniteType := by
  obtain ⟨U, hx, hU⟩ := h
  let y : (U : Scheme) := ⟨x, hx⟩
  have : IsIso (U.ι.stalkMap y) := inferInstance
  refine (RingHom.EssFiniteType.respectsIso.cancel_right_isIso
    (f.stalkMap (U.ι y)) (U.ι.stalkMap y)).mp ?_
  have : ((OAI.c U.ι f).mapOs y).EssFiniteType := LocallyOfFiniteType.stalkMap _ _
  rw [comp_mapOs] at this
  exact this
lemma SmoothAt.flat (h : f.SmoothAt x) : (f.mapOs x).Flat := by
  obtain ⟨U, hx, hU⟩ := h.nhds
  let y : (U : Scheme) := ⟨x, hx⟩
  have : IsIso (U.ι.stalkMap y) := inferInstance
  refine (RingHom.Flat.respectsIso.cancel_right_isIso
    (f.stalkMap (U.ι y)) (U.ι.stalkMap y)).mp ?_
  have : ((OAI.c U.ι f).mapOs y).Flat := Flat.stalkMap _ _
  rw [comp_mapOs] at this
  exact this
end Scheme.Hom
end AlgebraicGeometry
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

-- === MOD: OAI.NumberTheory.Transcendence.Geo.An.SmoothLift ===
section
section
noncomputable section
open CategoryTheory Filter Topology
universe u
namespace AlgebraicGeometry.Scheme.Hom
variable {X Y : Scheme.{u}} {f : X ⟶ Y}
theorem SmoothAt.exists_affine_pair {x : X} (h : f.SmoothAt x) :
    ∃ (R S : Type u) (_ : CommRing R) (_ : CommRing S)
      (i : Sp R ⟶ Y) (_ : IsOpenImmersion i)
      (j : Sp S ⟶ X) (_ : IsOpenImmersion j)
      (g : R →+* S),
      x ∈ Set.range j ∧ OAI.c (Sp.map g) i = OAI.c j f ∧ g.Smooth := by
  obtain ⟨U,hU,hxU,_⟩ := exists_isAffineOpen_mem_and_subset
    (show f x ∈ (⊤ : Y.Opens) from trivial)
  obtain ⟨W,hW,oW,hxW⟩ := mem_nhds_iff.mp h.eventually
  obtain ⟨V,hV,hxV,hVW⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ f ⁻¹ᵁ U ⊓ (⟨W,oW⟩ : X.Opens) from ⟨hxU,hxW⟩)
  have e := hU.SpecMap_appLE_fromSpec f hV (hVW.trans inf_le_left)
  refine ⟨Γ(Y,U), Γ(X,V), inferInstance, inferInstance, hU.fromSpec,inferInstance,
    hV.fromSpec,inferInstance,(f.appLE U V (hVW.trans inf_le_left)).hom,
    hV.range_fromSpec.ge hxV,e, (HasRingHomProperty.Spec_iff (P := @Smooth)).mp ?_⟩
  rw [smooth_iff_forall_smoothAt]
  intro z
  refine .of_comp ?_ (etaleAt hU.fromSpec _)
  simp only [OAI.c]; rw [e]
  exact (smoothAt hV.fromSpec z).comp (hW (hVW (hV.range_fromSpec.le ⟨z,rfl⟩)).2)
end AlgebraicGeometry.Scheme.Hom
open IsLocalRing in
theorem RingHom.Smooth.exists_lift_henselian {R S A k : Type*}
    [CommRing R] [CommRing S] [CommRing A] [HenselianLocalRing A] [Field k]
    {f : R →+* S} (h : f.Smooth)
    {p : A →+* k} [IsLocalHom p] (hp : Function.Surjective p)
    {x : S →+* k} {y : R →+* A} (he : x.comp f = p.comp y) :
    ∃ z : S →+* A, p.comp z = x ∧ z.comp f = y := by
  let := f.toAlgebra
  let := y.toAlgebra
  have : Algebra.Smooth R S := h
  have hpres (a : A) : ResidueField.lift p (residue A a) = p a := rfl
  let e := RingEquiv.ofBijective (ResidueField.lift p)
    ⟨(ResidueField.lift p).injective, fun z => by
      obtain ⟨a,rfl⟩ := hp z; exact ⟨_,hpres a⟩⟩
  have hc (r : R) : e (algebraMap R (ResidueField A) r) = x (f r) :=
    DFunLike.congr_fun he.symm r
  obtain ⟨g,hg⟩ := OAI.NumberTheory.Transcendence.Hensel.smooth_lift (A := R)
    (.mk (e.symm.toRingHom.comp x) (fun r => e.symm_apply_eq.mpr (hc r).symm))
  exact ⟨g.toRingHom, RingHom.ext fun s =>
    (e.eq_symm_apply.mp (hg s)), g.comp_algebraMap⟩
namespace AlgebraicGeometry.Scheme.Hom
theorem SmoothAt.exists_lift_henselian
    {X Y : Scheme.{u}} {A k : Type u} [CommRing A] [HenselianLocalRing A] [Field k]
    {f : X ⟶ Y} {x : X.pt k} (h : f.SmoothAt x.support)
    {p : A →+* k} [IsLocalHom p] (hp : Function.Surjective p)
    {y : Y.pt A} (he : f.pt x = y.map p) :
    ∃ z : X.pt A, z.map p = x ∧ f.pt z = y := by
  obtain ⟨R,S,_,_,i,_,j,_,g,hx,e,hg⟩ := h.exists_affine_pair
  obtain ⟨x,rfl⟩ : ∃ x', j.pt x' = x := ⟨_, x.pt_lift j hx⟩
  rw [← pt.pt_comp, ← e, pt.pt_comp] at he
  have hy : y.support ∈ Set.range i := by
    rw [← y.support_map p, ← he, pt.support_pt]
    exact Set.mem_range_self _
  obtain ⟨y,rfl⟩ : ∃ y', i.pt y' = y := ⟨_, y.pt_lift i hy⟩
  rw [← pt.pt_map] at he
  obtain ⟨z,hz,hg⟩ := hg.exists_lift_henselian hp
    (x := x.toRingHom) (y := y.toRingHom) (by
      simpa [Sp.map_pt] using congrArg (·.toRingHom) (i.pt_injective he))
  refine ⟨j.pt (Sp.pt z), ?_, ?_⟩
  · rw [← pt.pt_map, Sp.pt_map, hz, Sp.pt_toRingHom]
  · rw [← pt.pt_comp, ← e, pt.pt_comp, Sp.map_pt, Sp.toRingHom_pt, hg, Sp.pt_toRingHom]
end AlgebraicGeometry.Scheme.Hom
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.An.HolRing ===
section
section
noncomputable section
open Filter Topology
namespace OAI.NumberTheory.Transcendence.Analytic
public class HolRing (A : Type*) [CommRing A] [Algebra ℂ A] where
  value : A →ₐ[ℂ] ℂ
  op {ι : Type} [Fintype ι] (f : (ι → ℂ) → ℂ) (v : ι → A) : A
  op_undefined {ι : Type} [Fintype ι] {f} {v : ι → A} (hf : ¬AnalyticAt ℂ f (value ∘ v)) :
    op f v = 0
  value_op {ι : Type} [Fintype ι] {f} {v : ι → A} (hf : AnalyticAt ℂ f (value ∘ v)) :
    value (op f v) = f (value ∘ v)
  op_congr {ι : Type} [Fintype ι] {f g} {v : ι → A}
      (h : f =ᶠ[𝓝 (value ∘ v)] g) : op f v = op g v
  op_const {ι : Type} [Fintype ι] (c : ℂ) (v : ι → A) :
    op (fun _ => c) v = algebraMap ℂ A c
  op_coord {ι : Type} [Fintype ι] (i : ι) (v : ι → A) :
    op (fun z => z i) v = v i
  op_add {ι : Type} [Fintype ι] {f g : (ι → ℂ) → ℂ} {v : ι → A}
      (hf : AnalyticAt ℂ f (value ∘ v)) (hg : AnalyticAt ℂ g (value ∘ v)) :
    op (fun z => f z + g z) v = op f v + op g v
  op_mul {ι : Type} [Fintype ι] {f g : (ι → ℂ) → ℂ} {v : ι → A}
      (hf : AnalyticAt ℂ f (value ∘ v)) (hg : AnalyticAt ℂ g (value ∘ v)) :
    op (fun z => f z * g z) v = op f v * op g v
  op_comp {ι κ : Type} [Fintype ι] [Fintype κ]
      {f : (κ → ℂ) → ℂ} {g : (ι → ℂ) → (κ → ℂ)} {v : ι → A}
      (hf : AnalyticAt ℂ f (g (value ∘ v))) (hg : AnalyticAt ℂ g (value ∘ v)) :
    op (fun z => f (g z)) v = op f (fun j => op (fun z => g z j) v)
namespace HolRing
variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ C] [HolRing A] [HolRing B] [HolRing C]
  {ι κ : Type} [Fintype ι] [Fintype κ]
@[simp] theorem _mtSimp_72.{_w0} : ∀ {A : Type _w0} {inst : CommRing.{_w0} A} {inst_1 : Algebra.{0, _w0} ℂ A} [self : OAI.NumberTheory.Transcendence.Analytic.HolRing.{_w0} A] {ι : Type} [inst_2 : Fintype.{0} ι] (c : ℂ) (v : ι → A), Eq.{_w0 + 1} (OAI.NumberTheory.Transcendence.Analytic.HolRing.op.{_w0} (fun x => c) v) ((Algebra.algebraMap.{0, _w0} ℂ A) c) := @_root_.OAI.NumberTheory.Transcendence.Analytic.HolRing.op_const.{_w0}
@[simp] theorem _mtSimp_73.{_w0} : ∀ {A : Type _w0} {inst : CommRing.{_w0} A} {inst_1 : Algebra.{0, _w0} ℂ A} [self : OAI.NumberTheory.Transcendence.Analytic.HolRing.{_w0} A] {ι : Type} [inst_2 : Fintype.{0} ι] (i : ι) (v : ι → A), Eq.{_w0 + 1} (OAI.NumberTheory.Transcendence.Analytic.HolRing.op.{_w0} (fun z => z i) v) (v i) := @_root_.OAI.NumberTheory.Transcendence.Analytic.HolRing.op_coord.{_w0}
theorem analyticAt_coord {z : ι → ℂ} (i : ι) :
    AnalyticAt ℂ (fun v => v i) z :=
  (analyticAt_pi_iff (Fm := fun (_ : ι) => ℂ) (f := fun j (v : ι → ℂ) => v j)).mp analyticAt_id i
theorem op_neg {f : (ι → ℂ) → ℂ} {v : ι → A}
    (hf : AnalyticAt ℂ f (value ∘ v)) :
    op (fun z => -f z) v = -op f v := by
  apply eq_neg_of_add_eq_zero_left
  rw [← op_add (f := fun z => -f z) hf.neg hf]
  simp
theorem op_sub {f g : (ι → ℂ) → ℂ} {v : ι → A}
    (hf : AnalyticAt ℂ f (value ∘ v)) (hg : AnalyticAt ℂ g (value ∘ v)) :
    op (fun z => f z - g z) v = op f v - op g v := by
  simp only [sub_eq_add_neg]
  rw [op_add (g := fun z => -g z) hf hg.neg, op_neg hg]
theorem op_reindex (r : κ → ι) (f : (κ → ℂ) → ℂ) (v : ι → A)
    (hf : AnalyticAt ℂ f (value ∘ v ∘ r)) :
    op (fun z => f (z ∘ r)) v = op f (v ∘ r) := by
  rw [op_comp (g := fun z => z ∘ r) hf (AnalyticAt.pi fun j => analyticAt_coord (r j))]
  simp only [Function.comp_apply, op_coord]
  rfl
theorem isUnit_iff {x : A} : IsUnit x ↔ value x ≠ 0 := by
  refine ⟨fun hx => (hx.map value).ne_zero, fun h => isUnit_iff_exists_inv.mpr ?_⟩
  let v : Unit → A := fun _ => x
  refine ⟨op (fun z => (z ())⁻¹) v, ?_⟩
  have ha := analyticAt_coord (z := value ∘ v) ()
  have hb : AnalyticAt ℂ (fun z => (z ())⁻¹) (value ∘ v) := ha.inv h
  have he : (fun z => z () * (z ())⁻¹) =ᶠ[𝓝 (value ∘ v)] fun _ => (1 : ℂ) :=
    (ha.continuousAt.eventually_ne h).mono fun _ hz => mul_inv_cancel₀ hz
  simpa [op_mul ha hb] using op_congr he
theorem isLocalRing (A : Type*) [CommRing A] [Algebra ℂ A] [HolRing A] :
    IsLocalRing A := by
  let := (value (A := A)).toRingHom.domain_nontrivial
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  rw [isUnit_iff, isUnit_iff]
  by_cases h : value x = 0
  · right; rw [map_sub, h, sub_zero, map_one]; exact one_ne_zero
  · exact Or.inl h
public instance : IsLocalHom (value (A := A)) where
  map_nonunit _ hu := isUnit_iff.mpr hu.ne_zero
public structure Hom (A B : Type*) [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    [HolRing A] [HolRing B] extends A →ₐ[ℂ] B where
  value' (x : A) : value (toAlgHom x) = value x
  op' {ι : Type} [Fintype ι] (f : (ι → ℂ) → ℂ) (v : ι → A) :
    toAlgHom (op f v) = op f (fun i => toAlgHom (v i))
namespace Hom
theorem toAlgHom_injective : Function.Injective (toAlgHom (A := A) (B := B)) := by
  rintro ⟨f, _⟩ ⟨g, _⟩ rfl
  rfl
public instance : FunLike (Hom A B) A B where
  coe φ := φ.toAlgHom
  coe_injective := DFunLike.coe_injective.comp toAlgHom_injective
public instance : AlgHomClass (Hom A B) ℂ A B where
  map_add φ := map_add φ.toAlgHom
  map_mul φ := map_mul φ.toAlgHom
  map_one φ := map_one φ.toAlgHom
  map_zero φ := map_zero φ.toAlgHom
  commutes φ := φ.toAlgHom.commutes
theorem ext {φ ψ : Hom A B} (h : ∀ x, φ x = ψ x) : φ = ψ := DFunLike.ext _ _ h
@[simp]
theorem coe_toAlgHom (φ : Hom A B) : (φ.toAlgHom : A → B) = φ := rfl
@[simp]
theorem value_apply (φ : Hom A B) (x : A) : value (φ x) = value x := φ.value' x
@[simp]
theorem map_op (φ : Hom A B) (f : (ι → ℂ) → ℂ) (v : ι → A) :
    φ (op f v) = op f (fun i => φ (v i)) := φ.op' f v
public instance (φ : Hom A B) : IsLocalHom φ where
  map_nonunit x h := isUnit_iff.mpr (by simpa using isUnit_iff.mp h)
public def id (A : Type*) [CommRing A] [Algebra ℂ A] [HolRing A] : Hom A A where
  toAlgHom := .id _ _
  value' _ := rfl
  op' _ _ := rfl
@[simp]
theorem id_apply (x : A) : id A x = x := rfl
public def comp (φ : Hom B C) (ψ : Hom A B) : Hom A C where
  toAlgHom := φ.toAlgHom.comp ψ.toAlgHom
  value' _ := by simp
  op' _ _ := by simp
@[simp]
theorem comp_apply (φ : Hom B C) (ψ : Hom A B) (x : A) :
    φ.comp ψ x = φ (ψ x) := rfl
public def ofAlgHom (φ : A →ₐ[ℂ] B) (hv : ∀ x, value (φ x) = value x)
    (ho : ∀ {ι : Type} [Fintype ι] (f : (ι → ℂ) → ℂ) (v : ι → A),
      AnalyticAt ℂ f (value ∘ v) → φ (op f v) = op f (φ ∘ v)) : Hom A B where
  toAlgHom := φ
  value' := hv
  op' f v := by
    by_cases h : AnalyticAt ℂ f (value ∘ v)
    · exact ho f v h
    · rw [op_undefined h, map_zero, op_undefined]
      simpa only [Function.comp_def, hv] using h
end Hom
open scoped Classical in
public instance : HolRing ℂ where
  value := AlgHom.id ℂ ℂ
  op f v := if AnalyticAt ℂ f v then f v else 0
  op_undefined h := if_neg h
  value_op h := if_pos h
  op_congr := by
    intro ι _ f g v h
    by_cases hf : AnalyticAt ℂ f v
    · rw [if_pos hf, if_pos (hf.congr h)]
      exact h.eq_of_nhds
    · rw [if_neg hf, if_neg]
      exact fun hg => hf (hg.congr h.symm)
  op_const c v := if_pos analyticAt_const
  op_coord i v := if_pos (analyticAt_coord i)
  op_add hf hg := by
    simp at hf hg
    rw [if_pos hf, if_pos hg, if_pos]
    exact hf.add hg
  op_mul hf hg := by
    simp at hf hg
    rw [if_pos hf, if_pos hg, if_pos]
    exact hf.mul hg
  op_comp := by
    intro ι κ _ _ f g v hf hg
    simp at hf hg
    have hh (j : κ) : AnalyticAt ℂ (fun z => g z j) v := (analyticAt_coord j).fun_comp hg
    simp only [if_pos (hh _)]
    rw [if_pos, if_pos hf]
    exact hf.fun_comp hg
@[simp]
theorem value_complex (z : ℂ) : value z = z := rfl
theorem op_complex {f : (ι → ℂ) → ℂ} {v : ι → ℂ} (hf : AnalyticAt ℂ f v) :
    op f v = f v :=
  value_op (v := v) hf
public def residue (A : Type*) [CommRing A] [Algebra ℂ A] [HolRing A] : Hom A ℂ :=
  Hom.ofAlgHom value (fun _ => rfl)
    (fun _ _ hf => (value_op hf).trans (op_complex hf).symm)
@[simp]
theorem residue_apply (a : A) : residue A a = value a := rfl
end HolRing
end OAI.NumberTheory.Transcendence.Analytic
theorem _root_.OAI.NumberTheory.Transcendence.Analytic.HolRing.Hom.ext_iff.{_w0,_w1} : ∀ {A : Type _w0} {B : Type _w1} [inst : CommRing.{_w0} A] [inst_1 : CommRing.{_w1} B] [inst_2 : Algebra.{0, _w0} ℂ A] [inst_3 : Algebra.{0, _w1} ℂ B] [inst_4 : OAI.NumberTheory.Transcendence.Analytic.HolRing.{_w0} A] [inst_5 : OAI.NumberTheory.Transcendence.Analytic.HolRing.{_w1} B] {φ ψ : OAI.NumberTheory.Transcendence.Analytic.HolRing.Hom.{_w0, _w1} A B}, Eq.{max (_w0 + 1) (_w1 + 1)} φ ψ ↔ ∀ (x : A), Eq.{_w1 + 1} (φ x) (ψ x) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.Analytic.HolRing.Hom.ext; exact _h⟩
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.An.Henselian ===
section
noncomputable section
open Filter Topology
open scoped Polynomial ContDiff
namespace OAI.NumberTheory.Transcendence.Analytic.HolRing
variable {A : Type*} [CommRing A] [Algebra ℂ A] [HolRing A]
  {ι : Type} [Fintype ι]
theorem op_sum {J : Type*} {s : Finset J} {f : J → (ι → ℂ) → ℂ} {v : ι → A}
    (hf : ∀ j ∈ s, AnalyticAt ℂ (f j) (value ∘ v)) :
    op (fun z => ∑ j ∈ s, f j z) v = ∑ j ∈ s, op (f j) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s h ih =>
    have hs := fun a ha => hf a (Finset.mem_insert_of_mem ha)
    simp only [Finset.sum_insert h]
    rw [op_add (hf j (Finset.mem_insert_self ..)) (Finset.analyticAt_fun_sum s hs), ih hs]
theorem op_pow {f : (ι → ℂ) → ℂ} {v : ι → A} (hf : AnalyticAt ℂ f (value ∘ v)) (n : ℕ) :
    op (fun z => f z ^ n) v = op f v ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ]
    rw [op_mul (f := fun z => f z ^ n) (hf.pow _) hf, ih]
private theorem implicit_root {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : E × ℂ → ℂ} {p : E} {a b : ℂ} (h : AnalyticAt ℂ f (p,a)) (hz : f (p,a) = 0)
    (hd : HasDerivAt (fun t => f (p,t)) b a) (hb : b ≠ 0) :
    ∃ g, AnalyticAt ℂ g p ∧ g p = a ∧ ∀ᶠ x in 𝓝 p, f (x,g x) = 0 := by
  have hi : (fderiv ℂ f (p,a) ∘L .inr ℂ E ℂ).IsInvertible := by
    rw [((h.differentiableAt.hasFDerivAt.comp a
      (hasFDerivAt_prodMk_right p a)).unique hd.hasFDerivAt)]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut _ (Units.mk0 b hb), rfl⟩
  have hc := h.contDiffAt (n := ω)
  have pn : (ω : ℕ∞ω) ≠ 0 := by simp
  exact ⟨_, (hc.contDiffAt_implicitFunction pn hi).analyticAt,
    hc.implicitFunction_apply_self pn hi, (hc.eventually_apply_implicitFunction pn hi).mono
      fun _ he => he.trans hz⟩
theorem lift_root (P : A[X]) (a : ℂ)
    (ha : (P.map value.toRingHom).eval a = 0)
    (hd : (P.map value.toRingHom).derivative.eval a ≠ 0) :
    ∃ x, P.eval x = 0 ∧ value x = a := by
  let J := Fin (P.natDegree + 1)
  let v : J → A := fun i => P.coeff i
  let p := value ∘ v
  let f : (J → ℂ) × ℂ → ℂ := fun z => ∑ i : J, z.1 i * z.2 ^ (i : ℕ)
  have hf : AnalyticAt ℂ f (p,a) :=
    Finset.analyticAt_fun_sum _ fun i _ =>
      ((analyticAt_coord i).comp analyticAt_fst).mul (analyticAt_snd.pow _)
  have hpa (t) : f (p,t) = (P.map value.toRingHom).eval t := by
    rw [← Polynomial.eval₂_eq_eval_map, Polynomial.eval₂_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    rfl
  obtain ⟨g,hg,hga,he⟩ := implicit_root hf ((hpa a).trans ha)
    (by simp only [hpa]; exact Polynomial.hasDerivAt ..) hd
  refine ⟨op g v, ?_, (value_op hg).trans hga⟩
  rw [Polynomial.eval_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  have hz := op_congr (v := v) (f := fun z => f (z,g z)) (g := fun _ => 0) he
  dsimp only [f] at hz
  rw [op_const, map_zero,
    op_sum (f := fun i z => z i * g z ^ (i : ℕ)) (fun i _ => (analyticAt_coord i).mul (hg.pow _))] at hz
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hz
  rw [op_mul (g := fun z => g z ^ (i : ℕ)) (analyticAt_coord i) (hg.pow _), op_coord, op_pow hg]
theorem mem_maximalIdeal_iff [IsLocalRing A] (x : A) :
    x ∈ IsLocalRing.maximalIdeal A ↔ value x = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff, not_ne_iff]
theorem henselianLocalRing (A : Type*) [CommRing A] [Algebra ℂ A] [HolRing A] :
    HenselianLocalRing A := by
  have := isLocalRing A
  constructor
  intro P _ a ha hd
  obtain ⟨x,hx,e⟩ := lift_root P (value.toRingHom a)
    (by rw [Polynomial.eval_map_apply]; exact (mem_maximalIdeal_iff _).mp ha)
    (by rw [Polynomial.derivative_map, Polynomial.eval_map_apply]; exact isUnit_iff.mp hd)
  exact ⟨x,hx, (mem_maximalIdeal_iff _).mpr (by rw [map_sub, sub_eq_zero]; exact e)⟩
end OAI.NumberTheory.Transcendence.Analytic.HolRing
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.An.HolFamily ===
section
section
noncomputable section
open Topology Filter
namespace OAI.NumberTheory.Transcendence.Analytic.HolRing
variable {T : Type*} [TopologicalSpace T]
public structure Family (A : T → Type*) [∀ t, CommRing (A t)] [∀ t, Algebra ℂ (A t)]
    [∀ t, HolRing (A t)] (x : T) where
  allowed : Subalgebra ℂ (∀ t, A t)
  cont (u) (h : u ∈ allowed) : ContinuousAt (fun t => value (u t)) x
  op_mem {ι : Type} [Fintype ι] (f : (ι → ℂ) → ℂ) (u : ι → ∀ t, A t)
      (h : ∀ i, u i ∈ allowed)
      (hf : AnalyticAt ℂ f (fun i => value (u i x))) :
    (fun t => op f (fun i => u i t)) ∈ allowed
namespace Family
variable {A : T → Type*} [∀ t, CommRing (A t)] [∀ t, Algebra ℂ (A t)]
    [∀ t, HolRing (A t)] {x : T} (F : Family A x)
public def nullIdeal : Ideal F.allowed where
  carrier := {u | ∀ᶠ t in 𝓝 x, u.1 t = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' := by
    intro u v hu hv
    exact (Eventually.and hu hv).mono fun _ h => add_eq_zero_iff_eq_neg.mpr
      (by rw [h.1, h.2, neg_zero])
  smul_mem' c u hu := Eventually.mono hu fun _ h => mul_eq_zero_of_right _ h
public def Stalk := F.allowed ⧸ F.nullIdeal
public instance : CommRing F.Stalk := inferInstanceAs (CommRing (_ ⧸ F.nullIdeal))
public instance : Algebra ℂ F.Stalk := inferInstanceAs (Algebra ℂ (_ ⧸ F.nullIdeal))
public def germ : F.allowed →ₐ[ℂ] F.Stalk := Ideal.Quotient.mkₐ _ _
theorem germ_surjective : Function.Surjective F.germ :=
  Ideal.Quotient.mkₐ_surjective _ _
public def repr (a : F.Stalk) : F.allowed := (F.germ_surjective a).choose
@[simp]
theorem germ_repr (a : F.Stalk) : F.germ (F.repr a) = a :=
  (F.germ_surjective a).choose_spec
theorem germ_eq_iff {u v : F.allowed} :
    F.germ u = F.germ v ↔ ∀ᶠ t in 𝓝 x, u.1 t = v.1 t := by
  refine Ideal.Quotient.eq.trans ?_
  change (∀ᶠ t in 𝓝 x, u.1 t - v.1 t = 0) ↔ _
  simp only [sub_eq_zero]
public def lift {B : Type*} [CommRing B] [Algebra ℂ B]
    (φ : F.allowed →ₐ[ℂ] B)
    (h : ∀ u : F.allowed, (∀ᶠ t in 𝓝 x, u.1 t = 0) → φ u = 0) :
    F.Stalk →ₐ[ℂ] B :=
  Ideal.Quotient.liftₐ _ φ h
@[simp]
theorem lift_germ {B : Type*} [CommRing B] [Algebra ℂ B]
    (φ : F.allowed →ₐ[ℂ] B) (h) (u : F.allowed) : F.lift φ h (F.germ u) = φ u :=
  rfl
public def atCenter : F.Stalk →ₐ[ℂ] A x :=
  F.lift ((Pi.evalAlgHom _ _ x).comp F.allowed.val) (fun _ h => h.self_of_nhds)
@[simp]
theorem atCenter_germ (u : F.allowed) : F.atCenter (F.germ u) = u.1 x := rfl
public def res : F.Stalk →ₐ[ℂ] ℂ := value.comp F.atCenter
@[simp]
theorem res_germ (u : F.allowed) : F.res (F.germ u) = value (u.1 x) := rfl
section Represents
public def valAt (t : T) (a : F.Stalk) : A t := (F.repr a).1 t
theorem ext_eventually {a b : F.Stalk} (h : ∀ᶠ t in 𝓝 x, F.valAt t a = F.valAt t b) :
    a = b := by simpa using F.germ_eq_iff.mpr h
theorem valAt_germ (u : F.allowed) : ∀ᶠ t in 𝓝 x, F.valAt t (F.germ u) = u.1 t :=
  F.germ_eq_iff.mp (F.germ_repr _)
theorem valAt_center (a : F.Stalk) : F.valAt x a = F.atCenter a :=
  congrArg F.atCenter (F.germ_repr a)
theorem value_valAt_center (a : F.Stalk) : value (F.valAt x a) = F.res a :=
  congrArg value (F.valAt_center a)
theorem valAt_add (a b : F.Stalk) :
    ∀ᶠ t in 𝓝 x, F.valAt t (a + b) = F.valAt t a + F.valAt t b :=
  (F.germ_eq_iff (v := F.repr a + F.repr b)).mp (by simp)
theorem valAt_mul (a b : F.Stalk) :
    ∀ᶠ t in 𝓝 x, F.valAt t (a * b) = F.valAt t a * F.valAt t b :=
  (F.germ_eq_iff (v := F.repr a * F.repr b)).mp (by simp)
theorem valAt_algebraMap (c : ℂ) :
    ∀ᶠ t in 𝓝 x, F.valAt t (algebraMap ℂ _ c) = algebraMap ℂ _ c :=
  (F.germ_eq_iff (v := algebraMap ℂ _ c)).mp (by simp)
variable {ι κ : Type} [Fintype ι] [Fintype κ]
omit [Fintype ι] in
theorem tendsto_value_valAt (v : ι → F.Stalk) :
    Tendsto (fun t => value ∘ (F.valAt t ∘ v)) (𝓝 x) (𝓝 (F.res ∘ v)) := by
  rw [tendsto_pi_nhds]
  intro i
  dsimp only [Function.comp_apply]
  rw [← F.value_valAt_center]
  exact F.cont _ (F.repr (v i)).2
theorem eventually_analyticAt {f : (ι → ℂ) → ℂ} {v : ι → F.Stalk}
    (hf : AnalyticAt ℂ f (F.res ∘ v)) :
    ∀ᶠ t in 𝓝 x, AnalyticAt ℂ f (value ∘ (F.valAt t ∘ v)) :=
  (F.tendsto_value_valAt v).eventually hf.eventually_analyticAt
open scoped Classical in
public def germOp (f : (ι → ℂ) → ℂ) (v : ι → F.Stalk) : F.Stalk :=
  if hf : AnalyticAt ℂ f (F.res ∘ v) then
    F.germ ⟨(fun t => op f (F.valAt t ∘ v)), F.op_mem f
      (fun i t => F.valAt t (v i)) (fun i => (F.repr (v i)).2)
      (by simp only [value_valAt_center]; exact hf)⟩
  else 0
theorem valAt_germOp {f : (ι → ℂ) → ℂ} {v : ι → F.Stalk}
    (hf : AnalyticAt ℂ f (F.res ∘ v)) :
    ∀ᶠ t in 𝓝 x, F.valAt t (F.germOp f v) = op f (F.valAt t ∘ v) := by
  rw [germOp, dif_pos hf]
  exact F.valAt_germ _
theorem res_germOp {f : (ι → ℂ) → ℂ} {v : ι → F.Stalk}
    (hf : AnalyticAt ℂ f (F.res ∘ v)) :
    F.res (F.germOp f v) = f (F.res ∘ v) := by
  rw [← F.value_valAt_center, (F.valAt_germOp hf).self_of_nhds,
    value_op (F.eventually_analyticAt hf).self_of_nhds]
  exact congrArg f (funext fun i => F.value_valAt_center (v i))
end Represents
public instance : HolRing F.Stalk where
  value := F.res
  op := F.germOp
  op_undefined h := dif_neg h
  value_op := F.res_germOp
  op_congr := by
    intro ι _ f g v h
    by_cases hf : AnalyticAt ℂ f (F.res ∘ v)
    · apply F.ext_eventually
      filter_upwards [F.valAt_germOp hf, F.valAt_germOp (hf.congr h),
        (F.tendsto_value_valAt v).eventually (eventually_eventually_nhds.mpr h)] with _ e e' H
      rw [e, e']
      exact op_congr H
    · have hg : ¬AnalyticAt ℂ g (F.res ∘ v) := fun hg => hf (hg.congr h.symm)
      simp only [germOp, dif_neg hf, dif_neg hg]
  op_const c v := by
    apply F.ext_eventually
    filter_upwards [F.valAt_algebraMap c,
      F.valAt_germOp (f := fun _ => c) (v := v) analyticAt_const] with _ h e
    rw [e, h, op_const]
  op_coord i v := by
    apply F.ext_eventually
    filter_upwards [F.valAt_germOp (v := v) (analyticAt_coord i)] with _ e
    rw [e, op_coord]; rfl
  op_add := by
    intro ι _ f g v hf hg
    apply F.ext_eventually
    have ha : AnalyticAt ℂ (fun z => f z + g z) (F.res ∘ v) := hf.add hg
    filter_upwards [F.valAt_germOp ha, F.valAt_add (F.germOp f v) (F.germOp g v),
      F.valAt_germOp hf, F.valAt_germOp hg, F.eventually_analyticAt hf,
      F.eventually_analyticAt hg] with _ a b c d f' g'
    rw [a, b, c, d, op_add f' g']
  op_mul := by
    intro ι _ f g v hf hg
    apply F.ext_eventually
    have ha : AnalyticAt ℂ (fun z => f z * g z) (F.res ∘ v) := hf.mul hg
    filter_upwards [F.valAt_germOp ha, F.valAt_mul (F.germOp f v) (F.germOp g v),
      F.valAt_germOp hf, F.valAt_germOp hg, F.eventually_analyticAt hf,
      F.eventually_analyticAt hg] with _ a b c d f' g'
    rw [a, b, c, d, op_mul f' g']
  op_comp := by
    intro ι κ _ _ f g v hf hg
    apply F.ext_eventually
    let b : κ → F.Stalk := fun j => F.germOp (fun z => g z j) v
    change ∀ᶠ t in 𝓝 x, _ = F.valAt t (F.germOp f b)
    have hj (j : κ) : AnalyticAt ℂ (fun z => g z j) (F.res ∘ v) :=
      (analyticAt_coord j).fun_comp hg
    have hb : AnalyticAt ℂ f (F.res ∘ b) := by
      rw [show F.res ∘ b = g (F.res ∘ v) from funext fun j => F.res_germOp (hj j)]
      exact hf
    filter_upwards [F.valAt_germOp (hf.fun_comp hg), F.valAt_germOp hb,
      eventually_all.mpr (fun j => F.valAt_germOp (hj j)),
      (F.tendsto_value_valAt v).eventually hg.eventually_analyticAt,
      (hg.continuousAt.tendsto.comp (F.tendsto_value_valAt v)).eventually
        hf.eventually_analyticAt] with t e e' h hg' hf'
    rw [e, e', show F.valAt t ∘ b =
      (fun j => op (fun z => g z j) (F.valAt t ∘ v)) from funext h]
    exact op_comp hf' hg'
theorem value_eq (a : F.Stalk) : value a = F.res a := rfl
@[simp]
theorem value_germ (u : F.allowed) : value (F.germ u) = value (u.1 x) := rfl
variable {ι : Type} [Fintype ι]
theorem valAt_op {f : (ι → ℂ) → ℂ} {v : ι → F.Stalk}
    (hf : AnalyticAt ℂ f (value ∘ v)) :
    ∀ᶠ t in 𝓝 x, F.valAt t (op f v) = op f (F.valAt t ∘ v) :=
  F.valAt_germOp hf
theorem op_germ (f : (ι → ℂ) → ℂ) (u : ι → F.allowed)
    (hf : AnalyticAt ℂ f (fun i => value ((u i).1 x))) :
    op f (fun i => F.germ (u i)) =
      F.germ ⟨fun t => op f (fun i => (u i).1 t),
        F.op_mem f _ (fun i => (u i).2) hf⟩ := by
  let b : F.allowed := ⟨_, F.op_mem f _ (fun i => (u i).2) hf⟩
  change _ = F.germ b
  apply F.ext_eventually
  filter_upwards [F.valAt_op (v := fun i => F.germ (u i)) hf, F.valAt_germ b,
    eventually_all.mpr (fun i => F.valAt_germ (u i))] with _ e e' h
  rw [e, e']
  exact congrArg (op f) (funext h)
public def liftHom {B : Type*} [CommRing B] [Algebra ℂ B] [HolRing B]
    (φ : F.allowed →ₐ[ℂ] B)
    (h : ∀ u : F.allowed, (∀ᶠ t in 𝓝 x, u.1 t = 0) → φ u = 0)
    (hv : ∀ u, value (φ u) = value (u.1 x))
    (ho : ∀ {ι : Type} [Fintype ι] (f : (ι → ℂ) → ℂ) (u : ι → F.allowed)
      (hf : AnalyticAt ℂ f (fun i => value ((u i).1 x))),
      φ ⟨fun t => op f (fun i => (u i).1 t),
        F.op_mem f _ (fun i => (u i).2) hf⟩ = op f (φ ∘ u)) : Hom F.Stalk B :=
  .ofAlgHom (F.lift φ h)
    (by intro a; obtain ⟨u, rfl⟩ := F.germ_surjective a; exact hv u)
    (by
      intro _ _ f v hf
      let u := F.repr ∘ v
      have he : (fun i => F.germ (u i)) = v := funext fun _ => F.germ_repr _
      rw [← he] at hf ⊢
      rw [F.op_germ f u hf]
      exact ho f u hf)
@[simp]
theorem liftHom_germ {B : Type*} [CommRing B] [Algebra ℂ B] [HolRing B]
    (φ : F.allowed →ₐ[ℂ] B) (h hv ho) (u : F.allowed) :
    F.liftHom φ h hv ho (F.germ u) = φ u := rfl
end Family
end OAI.NumberTheory.Transcendence.Analytic.HolRing
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.An.HolOs ===
section
section
noncomputable section
open Topology Filter
namespace OAI.NumberTheory.Transcendence.Analytic
open HolRing
variable {X Y Z : Type*} [TopologicalSpace X] [Plots X]
    [TopologicalSpace Y] [Plots Y] [TopologicalSpace Z] [Plots Z]
public def holFamily (x : X) : HolRing.Family (fun _ => ℂ) x where
  allowed :=
    { carrier := {f | HolAt f x}
      mul_mem' := fun h g => OAI.NumberTheory.Transcendence.Analytic.RegAt.mul h g
      add_mem' := fun h g => OAI.NumberTheory.Transcendence.Analytic.RegAt.add h g
      algebraMap_mem' := fun _ => regAt_const }
  cont _ h := OAI.NumberTheory.Transcendence.Analytic.RegAt.continuousAt h
  op_mem f u h hf := by
    have hu : HolAt (fun y i => u i y) x := regAt_pi.mpr h
    change AnalyticAt ℂ f (fun i => u i x) at hf
    apply ((holAt_of_analyticAt hf).comp hu).congr
    filter_upwards [hu.continuousAt.tendsto.eventually hf.eventually_analyticAt] with _ hy
    exact (op_complex hy).symm
public def HolOs (x : X) := (holFamily x).Stalk
variable {x : X}
public instance : CommRing (HolOs x) := inferInstanceAs (CommRing (holFamily x).Stalk)
public instance : Algebra ℂ (HolOs x) := inferInstanceAs (Algebra ℂ (holFamily x).Stalk)
public instance : HolRing (HolOs x) := inferInstanceAs (HolRing (holFamily x).Stalk)
public instance : IsLocalRing (HolOs x) := HolRing.isLocalRing _
open scoped Classical in
public def holGerm (x : X) (f : X → ℂ) : HolOs x :=
  if h : HolAt f x then (holFamily x).germ ⟨f, h⟩ else 0
variable {f g : X → ℂ}
theorem holGerm_of_holAt (h : HolAt f x) :
    holGerm x f = (holFamily x).germ ⟨f, h⟩ := dif_pos h
public def HolOs.rep (a : HolOs x) : X → ℂ := ((holFamily x).repr a).1
theorem HolOs.holAt_rep (a : HolOs x) : HolAt a.rep x := ((holFamily x).repr a).2
@[simp]
theorem HolOs.holGerm_rep (a : HolOs x) : holGerm x a.rep = a := by
  rw [holGerm_of_holAt a.holAt_rep]
  exact (holFamily x).germ_repr a
theorem holGerm_eq_iff (hf : HolAt f x) (hg : HolAt g x) :
    holGerm x f = holGerm x g ↔ f =ᶠ[𝓝 x] g := by
  rw [holGerm_of_holAt hf, holGerm_of_holAt hg]
  exact (holFamily x).germ_eq_iff
theorem holGerm_congr (h : f =ᶠ[𝓝 x] g) : holGerm x f = holGerm x g := by
  by_cases hf : HolAt f x
  · exact (holGerm_eq_iff hf (hf.congr h)).mpr h
  · have hg : ¬ HolAt g x := fun hg => hf (hg.congr h.symm)
    simp [holGerm, hf, hg]
theorem HolOs.ext_rep {a b : HolOs x} (h : a.rep =ᶠ[𝓝 x] b.rep) : a = b := by
  simpa using holGerm_congr h
theorem value_holGerm (hf : HolAt f x) : value (holGerm x f) = f x := by
  rw [holGerm_of_holAt hf]
  rfl
@[simp]
theorem HolOs.rep_self (a : HolOs x) : a.rep x = value a := by
  simpa using (value_holGerm a.holAt_rep).symm
theorem rep_holGerm (hf : HolAt f x) : (holGerm x f).rep =ᶠ[𝓝 x] f :=
  (holGerm_eq_iff (HolOs.holAt_rep _) hf).mp (HolOs.holGerm_rep _)
@[simp]
theorem holGerm_const (c : ℂ) : holGerm x (fun _ => c) = algebraMap ℂ _ c := by
  rw [holGerm_of_holAt regAt_const]
  exact (holFamily x).germ.commutes c
theorem holGerm_add (hf : HolAt f x) (hg : HolAt g x) :
    holGerm x (fun y => f y + g y) = holGerm x f + holGerm x g := by
  have h : HolAt (fun y => f y + g y) x := hf.add hg
  rw [holGerm_of_holAt h, holGerm_of_holAt hf, holGerm_of_holAt hg]
  exact map_add (holFamily x).germ ⟨f, hf⟩ ⟨g, hg⟩
theorem holGerm_sub (hf : HolAt f x) (hg : HolAt g x) :
    holGerm x (fun y => f y - g y) = holGerm x f - holGerm x g := by
  have h : HolAt (fun y => f y - g y) x := hf.sub hg
  rw [holGerm_of_holAt h, holGerm_of_holAt hf, holGerm_of_holAt hg]
  exact map_sub (holFamily x).germ ⟨f, hf⟩ ⟨g, hg⟩
theorem holGerm_mul (hf : HolAt f x) (hg : HolAt g x) :
    holGerm x (fun y => f y * g y) = holGerm x f * holGerm x g := by
  have h : HolAt (fun y => f y * g y) x := hf.mul hg
  rw [holGerm_of_holAt h, holGerm_of_holAt hf, holGerm_of_holAt hg]
  exact map_mul (holFamily x).germ ⟨f, hf⟩ ⟨g, hg⟩
theorem holGerm_neg (hf : HolAt f x) :
    holGerm x (fun y => -f y) = -holGerm x f := by
  have h : HolAt (fun y => -f y) x := hf.neg
  rw [holGerm_of_holAt h, holGerm_of_holAt hf]
  exact map_neg (holFamily x).germ ⟨f, hf⟩
variable {ι : Type} [Fintype ι]
theorem op_holGerm {u : ι → X → ℂ} (hu : ∀ i, HolAt (u i) x)
    (p : (ι → ℂ) → ℂ) (hp : AnalyticAt ℂ p (fun i => u i x)) :
    op p (fun i => holGerm x (u i)) =
      holGerm x (fun y => p (fun i => u i y)) := by
  have hu' : HolAt (fun y i => u i y) x := regAt_pi.mpr hu
  have h : HolAt (fun y => p (fun i => u i y)) x :=
    (holAt_of_analyticAt hp).comp hu'
  simp_rw [holGerm_of_holAt h, holGerm_of_holAt (hu _)]
  refine ((holFamily x).op_germ p (fun i => ⟨u i, hu i⟩) hp).trans ?_
  apply (holFamily x).germ_eq_iff.mpr
  filter_upwards [hu'.continuousAt.tendsto.eventually hp.eventually_analyticAt] with _ hy
  exact op_complex hy
namespace HolOs
theorem rep_op (v : ι → HolOs x) (p : (ι → ℂ) → ℂ)
    (hp : AnalyticAt ℂ p (value ∘ v)) :
    (op p v).rep =ᶠ[𝓝 x] fun y => p (fun i => (v i).rep y) := by
  have h : AnalyticAt ℂ p (fun i => (v i).rep x) := by
    simp only [rep_self]
    exact hp
  have h₁ (i : ι) := (v i).holAt_rep
  apply (holGerm_eq_iff (HolOs.holAt_rep _)
    ((holAt_of_analyticAt h).comp (regAt_pi.mpr h₁))).mp
  simpa [Function.comp_def] using op_holGerm h₁ p h
public def preAux {s : X → Y} (hs : HolAt s x) :
    (holFamily (s x)).allowed →ₐ[ℂ] (holFamily x).allowed where
  toFun g := ⟨g.1 ∘ s, (show HolAt g.1 (s x) from g.2).comp hs⟩
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl
  commutes' _ := rfl
public def pull (s : X → Y) (hs : HolAt s x) : Hom (HolOs (s x)) (HolOs x) :=
  (holFamily _).liftHom ((holFamily x).germ.comp (preAux hs))
    (fun _ hu => Eq.trans
      (((holFamily x).germ_eq_iff (v := 0)).mpr (hs.continuousAt.tendsto.eventually hu))
      (map_zero (holFamily x).germ))
    (fun _ => rfl)
    (fun p u hp => ((holFamily x).op_germ p (preAux hs ∘ u) hp).symm)
theorem pull_holGerm (s : X → Y) (hs : HolAt s x)
    {p : Y → ℂ} (hp : HolAt p (s x)) :
    pull s hs (holGerm (s x) p) = holGerm x (p ∘ s) := by
  rw [holGerm_of_holAt hp, holGerm_of_holAt (hp.comp hs)]
  rfl
theorem rep_pull (s : X → Y) (hs : HolAt s x) (a : HolOs (s x)) :
    (pull s hs a).rep =ᶠ[𝓝 x] a.rep ∘ s := by
  apply (holGerm_eq_iff (holAt_rep _) (a.holAt_rep.comp hs)).mp
  rw [← pull_holGerm s hs a.holAt_rep, holGerm_rep, holGerm_rep]
@[simp]
theorem pull_id (a : HolOs x) : pull id regAt_id a = a :=
  ext_rep (rep_pull id regAt_id a)
theorem pull_comp (s : X → Y) (hs : HolAt s x)
    (t : Y → Z) (ht : HolAt t (s x)) (a : HolOs (t (s x))) :
    pull (fun x => t (s x)) (ht.comp hs) a = pull s hs (pull t ht a) := by
  rw [← holGerm_rep a, pull_holGerm (fun x => t (s x)) _ a.holAt_rep,
    pull_holGerm _ _ a.holAt_rep,
    pull_holGerm _ _ (a.holAt_rep.comp ht)]
  rfl
public def pull' (s : X → Y) (hs : HolAt s x) {y : Y} (e : s x = y) :
    Hom (HolOs y) (HolOs x) :=
  e ▸ pull s hs
theorem pull'_holGerm (s : X → Y) (hs : HolAt s x) {y : Y} (e : s x = y)
    {p : Y → ℂ} (hp : HolAt p y) :
    pull' s hs e (holGerm y p) = holGerm x (p ∘ s) := by
  subst y
  exact pull_holGerm _ _ hp
theorem rep_pull' (s : X → Y) (hs : HolAt s x) {y : Y} (e : s x = y)
    (a : HolOs y) :
    (pull' s hs e a).rep =ᶠ[𝓝 x] a.rep ∘ s := by
  subst y
  exact rep_pull _ _ _
theorem pull'_congr {s t : X → Y} (h : s =ᶠ[𝓝 x] t)
    (hs : HolAt s x) (ht : HolAt t x)
    {y : Y} (es : s x = y) (et : t x = y) :
    pull' s hs es = pull' t ht et := by
  apply HolRing.Hom.ext; intro a
  exact ext_rep ((rep_pull' _ _ _ a).trans ((h.fun_comp a.rep).trans
    (rep_pull' _ _ _ a).symm))
end HolOs
namespace HolOs
variable {A : Type*} [CommRing A] [Algebra ℂ A] [HolRing A]
  {c : ι → ℂ}
public def coord (c : ι → ℂ) (i : ι) : HolOs c :=
  holGerm c (fun z => z i)
omit [Fintype ι] in
@[simp]
theorem value_coord (i : ι) : value (coord c i) = c i :=
  value_holGerm (regAt_apply _)
theorem op_coord (f : (ι → ℂ) → ℂ) (hf : AnalyticAt ℂ f c) :
    op f (coord c) = holGerm c f :=
  op_holGerm (fun _ => regAt_apply _) _ hf
theorem op_coord_rep (a : HolOs c) : op a.rep (coord c) = a :=
  (op_coord _ a.holAt_rep.analyticAt).trans a.holGerm_rep
theorem hom_coord_ext {φ ψ : Hom (HolOs c) A}
    (h : ∀ i, φ (coord c i) = ψ (coord c i)) : φ = ψ := by
  apply HolRing.Hom.ext; intro a
  rw [← op_coord_rep a, Hom.map_op, Hom.map_op]
  exact congrArg (op _) (funext h)
variable (v : ι → A) (h : value ∘ v = c)
include h in
theorem op_rep_holGerm {f : (ι → ℂ) → ℂ} (hf : AnalyticAt ℂ f c) :
    op (holGerm c f).rep v = op f v := by
  apply op_congr
  rw [h]
  exact rep_holGerm (holAt_iff.mpr hf)
public def evalAux : (holFamily c).allowed →ₐ[ℂ] A := by
  have hf (a : (holFamily c).allowed) : AnalyticAt ℂ a.1 (value ∘ v) := by
    rw [h]
    exact holAt_iff.mp a.2
  exact
    { toFun := fun a => op a.1 v
      map_one' := (op_const 1 v).trans (map_one _)
      map_zero' := (op_const 0 v).trans (map_zero _)
      map_mul' := fun a b => op_mul (hf a) (hf b)
      map_add' := fun a b => op_add (hf a) (hf b)
      commutes' := fun _ => op_const _ _ }
public def eval : Hom (HolOs c) A :=
  (holFamily c).liftHom (evalAux v h)
    (by
      intro a e
      change op a.1 v = 0
      refine (op_congr (g := fun _ => 0) (by rw [h]; exact e)).trans ?_
      rw [op_const, map_zero])
    (by
      intro a
      change value (op a.1 v) = a.1 c
      rw [value_op, h]
      rw [h]
      exact holAt_iff.mp a.2)
    (by
      intro κ _ f u hf
      let g : (ι → ℂ) → κ → ℂ := fun t i => (u i).1 t
      have hg : AnalyticAt ℂ g (value ∘ v) := by
        rw [h]
        exact AnalyticAt.pi fun i => holAt_iff.mp (u i).2
      have hf' : AnalyticAt ℂ f (g (value ∘ v)) := by rw [h]; exact hf
      refine Eq.trans (op_congr ?_) (op_comp hf' hg)
      filter_upwards [hg.continuousAt.tendsto.eventually hf'.eventually_analyticAt] with _ ht
      exact op_complex ht)
theorem eval_holGerm {f : (ι → ℂ) → ℂ} (hf : AnalyticAt ℂ f c) :
    eval v h (holGerm c f) = op f v := by
  rw [holGerm_of_holAt (holAt_iff.mpr hf)]
  rfl
@[simp]
theorem eval_coord (i : ι) :
    eval v h (coord c i) = v i :=
  (eval_holGerm v h (analyticAt_coord i)).trans (HolRing.op_coord _ _)
end HolOs
end OAI.NumberTheory.Transcendence.Analytic
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.An.Polynomial ===
section
section
noncomputable section
open Filter Topology
namespace OAI.NumberTheory.Transcendence.Analytic
variable {k : Reg} {T : Type*} [TopologicalSpace T] [Plots T] {t : T}
  {R σ : Type*} [CommRing R]
namespace OAI.NumberTheory.Transcendence.Analytic.RegAt
theorem mvEval (P : MvPolynomial σ ℂ) {v : T → σ → ℂ} (hv : OAI.NumberTheory.Transcendence.Analytic.RegAt k v t) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun x => P.eval (v x)) t := by
  induction P using MvPolynomial.induction_on with
  | C => simp only [MvPolynomial.eval_C]; exact regAt_const
  | add P Q hP hQ => simp only [map_add]; exact hP.add hQ
  | mul_X P i hP => simp only [map_mul, MvPolynomial.eval_X]; exact hP.mul (hv.apply i)
theorem mvEval₂Hom (P : MvPolynomial σ R)
    {f : T → R →+* ℂ} (hf : ∀ r, OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun x => f x r) t)
    {v : T → σ → ℂ} (hv : ∀ i, OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun x => v x i) t) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun x => MvPolynomial.eval₂Hom (f x) (v x) P) t := by
  induction P using MvPolynomial.induction_on with
  | C => simp only [MvPolynomial.eval₂Hom_C]; exact hf _
  | add P Q hP hQ => simp only [map_add]; exact hP.add hQ
  | mul_X P i hP =>
    simp only [map_mul, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    exact hP.mul (hv i)
end OAI.NumberTheory.Transcendence.Analytic.RegAt
open AlgebraicGeometry
theorem regAt_pt_mvEval₂Hom {R σ : Type} [CommRing R]
    {f : T → R →+* ℂ} {v : T → σ → ℂ}
    (hf : OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun x => (f x : R → ℂ)) t) (hv : OAI.NumberTheory.Transcendence.Analytic.RegAt k v t) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun x => Sp.pt (MvPolynomial.eval₂Hom (f x) (v x))) t := by
  rw [Sp.regAt_pt_iff, regAt_pi']
  filter_upwards [hf.eventually, hv.eventually] with _ hf hv P
  exact OAI.NumberTheory.Transcendence.Analytic.RegAt.mvEval₂Hom P (fun r => hf.apply r) (fun i => hv.apply i)
theorem OAI.NumberTheory.Transcendence.Analytic.RegAt.pt_mvEval {σ : Type} {v : T → σ → ℂ} (hv : OAI.NumberTheory.Transcendence.Analytic.RegAt k v t) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun x => Sp.pt (MvPolynomial.eval (v x))) t :=
  regAt_pt_mvEval₂Hom regAt_const hv
end OAI.NumberTheory.Transcendence.Analytic
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.An.Etale ===
section
noncomputable section
open Filter Topology OAI.NumberTheory.Transcendence.Analytic CategoryTheory
namespace AlgebraicGeometry
namespace Sp
variable {R S : Type} [CommRing R] [CommRing S]
  {T : Type} [TopologicalSpace T] [Plots T] {t : T}
private def holGermHom {u : T → R →+* ℂ} (hu : HolAt (fun z => (u z : R → ℂ)) t) :
    R →+* HolOs t where
  toFun a := holGerm t fun z => u z a
  map_one' := by simp
  map_zero' := by simp
  map_add' a b := by simp only [map_add]; exact holGerm_add (hu.apply a) (hu.apply b)
  map_mul' a b := by simp only [map_mul]; exact holGerm_mul (hu.apply a) (hu.apply b)
private theorem factor {u : T → R →+* ℂ} (hu : HolAt (fun z => (u z : R → ℂ)) t)
    (f : R →+* S) (hf : Function.Surjective f) (hfg : (RingHom.ker f).FG)
    (v : S →+* HolOs t) (he : holGermHom hu = v.comp f) :
    ∃ w : T → S →+* ℂ, HolAt (fun z => (w z : S → ℂ)) t ∧
      w t = HolRing.value.toRingHom.comp v ∧
      ∀ᶠ z in 𝓝 t, (w z).comp f = u z := by
  obtain ⟨s,hs⟩ := hfg
  have hz : ∀ᶠ z in 𝓝 t, ∀ r ∈ s, u z r = 0 := by
    refine (eventually_all_finset _).mpr fun r hr => ?_
    have hr0 : f r = 0 := RingHom.mem_ker.mp (hs.le <| Submodule.subset_span hr)
    apply (holGerm_eq_iff (hu.apply r) regAt_const).mp
    change holGermHom hu r = _
    rw [he, RingHom.comp_apply, hr0, holGerm_const, map_zero, map_zero]
  classical
  let w := fun z => if h : RingHom.ker f ≤ RingHom.ker (u z) then
      f.liftOfSurjective hf ⟨u z,h⟩ else HolRing.value.toRingHom.comp v
  have hw : ∀ᶠ z in 𝓝 t, (w z).comp f = u z := by
    filter_upwards [hz] with z hz'
    have h : RingHom.ker f ≤ RingHom.ker (u z) := by rw [← hs]; exact Ideal.span_le.mpr hz'
    simp only [w, dif_pos h, RingHom.liftOfSurjective_comp]
  refine ⟨w, ?_, ?_, hw⟩
  · unfold HolAt; rw [regAt_pi']
    filter_upwards [eventually_eventually_nhds.mpr hw, hu.eventually] with z h hz b
    obtain ⟨r,rfl⟩ := hf b
    exact (hz.apply r).congr (h.mono fun _ e => DFunLike.congr_fun e.symm r)
  · apply (RingHom.cancel_right hf).mp
    rw [hw.self_of_nhds, RingHom.comp_assoc, ← he]
    exact RingHom.ext fun r => (value_holGerm (hu.apply r)).symm
open MvPolynomial in
private theorem exists_lift {u : T → R →+* ℂ} (hu : HolAt (fun z => (u z : R → ℂ)) t)
    {f : R →+* S} (hf : f.Smooth) {x : S →+* ℂ} (hx : x.comp f = u t) :
    ∃ w : T → S →+* ℂ, HolAt (fun z => (w z : S → ℂ)) t ∧
      w t = x ∧ ∀ᶠ z in 𝓝 t, (w z).comp f = u z := by
  have := HolRing.henselianLocalRing (HolOs t)
  have surj : Function.Surjective (HolRing.value (A := HolOs t)).toRingHom :=
    fun c => ⟨algebraMap ℂ _ c, HolRing.value.commutes c⟩
  have : IsLocalHom (HolRing.value (A := HolOs t)).toRingHom :=
    ⟨fun _ hx => HolRing.isUnit_iff.mpr hx.ne_zero⟩
  obtain ⟨v,rfl,hv⟩ := hf.exists_lift_henselian surj (y := holGermHom hu)
    (hx.trans (RingHom.ext fun r => (value_holGerm (hu.apply r)).symm))
  let := f.toAlgebra
  have : Algebra.Smooth R S := hf
  obtain ⟨n,P,hP,hfg⟩ := Algebra.FinitePresentation.out (R := R) (A := S)
  let y := fun z => eval₂Hom (u z) (fun i => (v (P (X i))).rep z)
  have hy : HolAt (fun z => (y z : _ → ℂ)) t := Sp.regAt_pt_iff.mp
    (regAt_pt_mvEval₂Hom hu (OAI.NumberTheory.Transcendence.Analytic.RegAt.pi fun _ => HolOs.holAt_rep _))
  have yc (z) : (y z).comp C = u z := eval₂Hom_comp_C ..
  have Pc : P.toRingHom.comp C = f := P.comp_algebraMap
  have he : holGermHom hy = v.comp P.toRingHom := by
    refine ringHom_ext' ?_ fun i => ?_
    · rw [RingHom.comp_assoc, Pc, hv]
      exact RingHom.ext fun r => holGerm_congr (.of_forall fun z => DFunLike.congr_fun (yc z) r)
    · change holGerm t (fun z => y z (X i)) = v (P (X i))
      simp [y]
  obtain ⟨w,hw,hw0,e⟩ := factor hy P.toRingHom hP hfg v he
  exact ⟨w,hw,hw0, e.mono fun z h => by rw [← Pc, ← RingHom.comp_assoc, h, yc]⟩
private theorem lift_pt {f : R →+* S} (hf : f.Smooth)
    {u : T → (Sp R).pt ℂ} (hu : HolAt u t)
    {x : (Sp S).pt ℂ} (hx : (Sp.map f).pt x = u t) :
    ∃ w, HolAt w t ∧ w t = x ∧ (Sp.map f).pt ∘ w =ᶠ[𝓝 t] u := by
  have h : x.toRingHom.comp f = (u t).toRingHom := by rw [← hx, Sp.map_pt, Sp.toRingHom_pt]
  obtain ⟨w,hw,hw0,e⟩ := exists_lift (Sp.regAt_point_iff.mp hu) hf h
  refine ⟨fun z => Sp.pt (w z), Sp.regAt_pt_iff.mpr hw,
    by simp only [hw0,Sp.pt_toRingHom], e.mono fun z he => ?_⟩
  rw [Function.comp_apply, Sp.map_pt, Sp.toRingHom_pt, he, Sp.pt_toRingHom]
end Sp
namespace Scheme.Hom
variable {X Y : Scheme.{0}} {f : X ⟶ Y}
section
variable {x : X.pt ℂ}
theorem holIsoAt_pt_of_isOpenImmersion (f : X ⟶ Y) [IsOpenImmersion f] (x : X.pt ℂ) :
    HolIsoAt f.pt x :=
  letI := Nonempty.intro x
  f.ptOpenChart.holIsoAt (by simp)
theorem SmoothAt.exists_ptSection (h : f.SmoothAt x.support) :
    ∃ g : Y.pt ℂ → X.pt ℂ, HolAt g (f.pt x) ∧ g (f.pt x) = x ∧
      f.pt ∘ g =ᶠ[𝓝 (f.pt x)] id := by
  obtain ⟨R,S,_,_,i,_,j,_,p,hx,e,hp⟩ := h.exists_affine_pair
  obtain ⟨x,rfl⟩ : ∃ x', j.pt x' = x := ⟨_, x.pt_lift j hx⟩
  rw [← pt.pt_comp, ← e, pt.pt_comp]
  obtain ⟨u,hu,l,r⟩ := (i.holIsoAt_pt_of_isOpenImmersion ((Sp.map p).pt x)).exists_inverse
  obtain ⟨w,hw,hw0,hew⟩ := Sp.lift_pt hp hu l.self_of_nhds.symm
  refine ⟨j.pt ∘ w, (j.regAt_pt _).comp hw, congrArg j.pt hw0, ?_⟩
  refine EventuallyEq.trans ?_ r
  filter_upwards [hew] with z he
  rw [Function.comp_apply, Function.comp_apply, ← pt.pt_comp, ← e, pt.pt_comp,
    Function.comp_apply, ← he]
  rfl
theorem SmoothAt.map_nhds_pt (h : f.SmoothAt x.support) :
    map f.pt (𝓝 x) = 𝓝 (f.pt x) := by
  obtain ⟨g,hg,l,r⟩ := h.exists_ptSection
  refine le_antisymm f.continuous_pt.continuousAt ?_
  have h' : Tendsto g (𝓝 (f.pt x)) (𝓝 x) := hg.continuousAt.tendsto.trans_eq (congrArg _root_.nhds l)
  simpa only [map_map, map_congr r, map_id] using map_mono (m := f.pt) h'
theorem isOpenMap_pt (f : X ⟶ Y) [Smooth f] :
    IsOpenMap (f.pt : X.pt ℂ → _) :=
  IsOpenMap.of_nhds_le fun _ => (f.smoothAt _).map_nhds_pt.ge
theorem holIsoAt_pt (f : X ⟶ Y) [Etale f] (x : X.pt ℂ) :
    HolIsoAt f.pt x := by
  obtain ⟨g,hg,l,r⟩ := (f.smoothAt x.support).exists_ptSection
  refine ⟨f.regAt_pt _,g,hg,?_,r⟩
  obtain ⟨U,hU,hx,hi⟩ := f.isLocallyInjective_pt x
  have hc := f.continuous_pt.continuousAt (x := x)
  have ht : Tendsto (g ∘ f.pt) (𝓝 x) (𝓝 x) :=
    (hg.continuousAt.comp hc).tendsto.trans_eq (congrArg nhds l)
  filter_upwards [hc.tendsto.eventually r, hU.eventually_mem hx,
    ht.eventually (hU.eventually_mem hx)] with z e hz hz'
  exact hi hz' hz e
theorem EtaleAt.holIsoAt_pt (h : f.EtaleAt x.support) : HolIsoAt f.pt x := by
  obtain ⟨U,hx,he⟩ := h.nhds
  obtain ⟨x,rfl⟩ : ∃ z, U.ι.pt z = x :=
    ⟨_, x.pt_lift U.ι (by rwa [U.range_ι])⟩
  exact (U.ι.holIsoAt_pt_of_isOpenImmersion x).comp_iff.mp
    (((OAI.c U.ι f).holIsoAt_pt x).congr (.of_forall fun _ => pt.pt_comp ..))
theorem isLocalHomeomorph_pt (f : X ⟶ Y) [Etale f] :
    IsLocalHomeomorph (f.pt : X.pt ℂ → _) :=
  HolIsoAt.isLocalHomeomorph f.holIsoAt_pt
end
variable {S : Scheme.{0}} {π : X ⟶ S} {π' : Y ⟶ S} {s : S.pt ℂ}
  {x : π.An s}
private theorem anSectionAux {g : Y.pt ℂ → X.pt ℂ}
    (w : OAI.c f π' = π)
    (hg : HolAt g (f.pt x.1)) (l : g (f.pt x.1) = x.1)
    (r : f.pt ∘ g =ᶠ[𝓝 (f.pt x.1)] id) :
    ∃ h, HolAt h (f.an w x) ∧ h (f.an w x) = x ∧
      f.an w ∘ h =ᶠ[𝓝 (f.an w x)] id ∧
      ∀ᶠ y in 𝓝 (f.an w x), (h y).1 = g y.1 := by
  classical
  let h := fun y : π'.An s => if hy : π.pt (g y.1) = s then (⟨_,hy⟩ : π.An s) else x
  have er : ∀ᶠ y in 𝓝 (f.an w x), f.pt (g y.1) = y.1 :=
    (continuous_subtype_val.continuousAt (x := f.an w x)).tendsto.eventually r
  have eh : ∀ᶠ y in 𝓝 (f.an w x), (h y).1 = g y.1 := by
    filter_upwards [er] with y he
    have hy : π.pt (g y.1) = s := by rw [← w, pt.pt_comp, he]; exact y.2
    simp [h,hy]
  refine ⟨h,regAt_subtype.mpr ((hg.comp (f := Subtype.val) (x := f.an w x) regAt_subtype_val).congr
      (eh.mono fun _ e => e.symm)),
    Subtype.ext (eh.self_of_nhds.trans l), ?_,eh⟩
  filter_upwards [er,eh] with y er e
  exact Subtype.ext ((congrArg f.pt e).trans er)
theorem SmoothAt.exists_anSection (h : f.SmoothAt x.1.support)
    (w : OAI.c f π' = π) :
    ∃ g, HolAt g (f.an w x) ∧ g (f.an w x) = x ∧
      f.an w ∘ g =ᶠ[𝓝 (f.an w x)] id :=
  let ⟨_,hg,l,r⟩ := h.exists_ptSection
  let ⟨_,a,b,c,_⟩ := anSectionAux (x := x) w hg l r
  ⟨_,a,b,c⟩
theorem SmoothAt.map_nhds_an (h : f.SmoothAt x.1.support)
    (w : OAI.c f π' = π) :
    map (f.an w) (𝓝 x) = 𝓝 (f.an w x) := by
  obtain ⟨g,hg,l,r⟩ := h.exists_anSection w
  refine le_antisymm (f.continuous_an w).continuousAt ?_
  have h' : Tendsto g (𝓝 (f.an w x)) (𝓝 x) :=
    hg.continuousAt.tendsto.trans_eq (congrArg _root_.nhds l)
  simpa only [map_map, map_congr r, map_id] using map_mono (m := f.an w) h'
variable (f) in
theorem isOpenMap_an [Smooth f] (w : OAI.c f π' = π) :
    IsOpenMap (f.an (s := s) w) :=
  IsOpenMap.of_nhds_le fun _ => ((f.smoothAt _).map_nhds_an w).ge
theorem EtaleAt.holIsoAt_an (h : f.EtaleAt x.1.support)
    (w : OAI.c f π' = π) : HolIsoAt (f.an w) x := by
  obtain ⟨g,hg,l,r⟩ := h.holIsoAt_pt.exists_inverse
  obtain ⟨a,ha,_,r',e⟩ := anSectionAux (x := x) w hg l.self_of_nhds r
  refine ⟨f.regAt_an w _,a,ha,?_,r'⟩
  filter_upwards [(f.continuous_an w).continuousAt.tendsto.eventually e,
    continuous_subtype_val.continuousAt.tendsto.eventually l] with _ he hl
  exact Subtype.ext (he.trans hl)
variable (f)
theorem holIsoAt_an [Etale f] (w : OAI.c f π' = π) (x : π.An s) :
    HolIsoAt (f.an w) x :=
  (f.etaleAt _).holIsoAt_an w
theorem isLocalHomeomorph_an [Etale f] (w : OAI.c f π' = π) :
    IsLocalHomeomorph (f.an (s := s) w) :=
  HolIsoAt.isLocalHomeomorph (f.holIsoAt_an w)
end Scheme.Hom
end AlgebraicGeometry
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.An.SolEquiv ===
section
section
noncomputable section
open AlgebraicGeometry OAI.NumberTheory.Transcendence.Analytic
namespace OAI.NumberTheory.Transcendence.Sol
universe u
variable {R A B C D : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  [Algebra R A] [Algebra R B] {ι : R →+* C}
public def pt (x : Sol ι A) : (Sp A).pt C := Sp.pt x.toRingHom
@[simp]
theorem toRingHom_pt (x : Sol ι A) : x.pt.toRingHom = x.toRingHom :=
  Sp.toRingHom_pt _
theorem pt_over (x : Sol ι A) : (Sp.map (algebraMap R A)).pt x.pt = Sp.pt ι := by
  have h : x.toRingHom.comp (algebraMap R A) = ι := RingHom.ext x.commutes
  rw [Sp.map_pt, toRingHom_pt, h]
@[simp]
theorem pt_map (x : Sol ι A) (σ : C →+* D) :
    (x.map σ).pt = x.pt.map σ :=
  (Sp.pt_map x.toRingHom σ).symm
theorem pt_comp (x : Sol ι B) (f : A →ₐ[R] B) :
    (x.comp f).pt = (Sp.map f.toRingHom).pt x.pt := by
  rw [Sp.map_pt, toRingHom_pt]
  rfl
theorem pt_injective : Function.Injective (pt : Sol ι A → _) := by
  intro x y h
  have he : x.toRingHom = y.toRingHom := by rw [← toRingHom_pt, h, toRingHom_pt]
  exact Sol.ext fun a => DFunLike.congr_fun he a
public def ofPt (x : (Sp A).pt C) (h : (Sp.map (algebraMap R A)).pt x = Sp.pt ι) :
    Sol ι A where
  toRingHom := x.toRingHom
  commutes' := by
    have he := congrArg Scheme.pt.toRingHom h
    rw [Sp.map_pt, Sp.toRingHom_pt, Sp.toRingHom_pt] at he
    exact fun r => DFunLike.congr_fun he r
@[simp]
theorem ofPt_apply (x : (Sp A).pt C) (h : (Sp.map (algebraMap R A)).pt x = Sp.pt ι) (a : A) :
    ofPt x h a = x.toRingHom a := rfl
@[simp]
theorem pt_ofPt (x : (Sp A).pt C) (h : (Sp.map (algebraMap R A)).pt x = Sp.pt ι) :
    (ofPt x h).pt = x := Sp.pt_toRingHom x
@[simp]
theorem ofPt_pt (x : Sol ι A) : ofPt x.pt x.pt_over = x :=
  pt_injective (pt_ofPt _ _)
public def ptEquiv (ι : R →+* C) (A : Type u) [CommRing A] [Algebra R A] :
    Sol ι A ≃ {x : (Sp A).pt C // (Sp.map (algebraMap R A)).pt x = Sp.pt ι} where
  toFun x := ⟨x.pt, x.pt_over⟩
  invFun x := ofPt x.1 x.2
  left_inv := ofPt_pt
  right_inv _ := Subtype.ext (pt_ofPt _ _)
end OAI.NumberTheory.Transcendence.Sol
namespace OAI.NumberTheory.Transcendence.Sol
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {ι : R →+* ℂ} {k : Reg}
theorem regAt_pt (x : Sol ι A) : OAI.NumberTheory.Transcendence.Analytic.RegAt k pt x :=
  Sp.regAt_pt_iff.mpr (regAt_coe_iff.mpr regAt_id)
theorem regAt_ptEquiv (x : Sol ι A) : OAI.NumberTheory.Transcendence.Analytic.RegAt k (ptEquiv ι A) x :=
  regAt_subtype.mpr (regAt_pt _)
theorem regAt_ptEquiv_symm
    (x : (Sp.map (algebraMap R A)).An (Sp.pt ι)) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (ptEquiv ι A).symm x :=
  regAt_coe_iff.mp ((Sp.regAt_toRingHom _).comp regAt_subtype_val)
public def ptHomeo (ι : R →+* ℂ) (A : Type) [CommRing A] [Algebra R A] :
    Sol ι A ≃ₜ (Sp.map (algebraMap R A)).An (Sp.pt ι) where
  toEquiv := ptEquiv ι A
  continuous_toFun := continuous_iff_continuousAt.mpr fun _ =>
    (regAt_ptEquiv (k := .hol) _).continuousAt
  continuous_invFun := continuous_iff_continuousAt.mpr fun _ =>
    (regAt_ptEquiv_symm (k := .hol) _).continuousAt
theorem regAt_ptHomeo (x : Sol ι A) : OAI.NumberTheory.Transcendence.Analytic.RegAt k (ptHomeo ι A) x := regAt_ptEquiv _
theorem regAt_ptHomeo_symm (x : (Sp.map (algebraMap R A)).An (Sp.pt ι)) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (ptHomeo ι A).symm x := regAt_ptEquiv_symm _
@[simp]
theorem ptHomeo_apply_val (x : Sol ι A) :
    (ptHomeo ι A x).val = x.pt := rfl
@[simp]
theorem pt_ptHomeo_symm (x : (Sp.map (algebraMap R A)).An (Sp.pt ι)) :
    ((ptHomeo ι A).symm x).pt = x.val :=
  pt_ofPt x.val x.property
@[simp]
theorem ptHomeo_symm_apply_apply (x : (Sp.map (algebraMap R A)).An (Sp.pt ι)) (a : A) :
    (ptHomeo ι A).symm x a = x.val.toRingHom a := rfl
end OAI.NumberTheory.Transcendence.Sol
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Cover.Analytic ===
section
section
noncomputable section
open Filter Topology OAI.NumberTheory.Transcendence.Analytic
namespace OAI.NumberTheory.Transcendence.Sol
open AlgebraicGeometry
theorem holIsoAt_restrict {R : Type} [CommRing R] (A : Type) [CommRing A] [Algebra R A]
    {B : Type} [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Algebra.Etale A B] {ι : R →+* ℂ} (p : Sol ι B) :
    HolIsoAt (restrict A) p := by
  have : Etale (Sp.map (algebraMap A B)) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  have w : CategoryTheory.CategoryStruct.comp (Sp.map (algebraMap A B))
      (Sp.map (algebraMap R A)) = Sp.map (algebraMap R B) := by
    rw [IsScalarTower.algebraMap_eq R A B, Sp.map_comp]
  have hb : HolIsoAt (ptHomeo ι B) p :=
    .ofHomeomorph _ (regAt_ptHomeo _) (regAt_ptHomeo_symm _)
  have ha : HolIsoAt (ptHomeo ι A) (restrict A p) :=
    .ofHomeomorph _ (regAt_ptHomeo _) (regAt_ptHomeo_symm _)
  rw [← ha.postcomp_iff (continuous_restrict A).continuousAt]
  refine (((Sp.map _).holIsoAt_an w _).comp hb).congr (.of_forall fun q => ?_)
  apply Subtype.ext
  exact (pt_comp q (IsScalarTower.toAlgHom R A B)).symm
theorem isCoveringMap_restrict {R : Type} [CommRing R]
    (A : Type) [CommRing A] [Algebra R A]
    {B : Type} [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Algebra.Etale A B] [Module.Finite A B] {ι : R →+* ℂ} :
    IsCoveringMap (restrict A (ι := ι) (B := B)) :=
  fun x => (isProperMap_restrict A).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun y _ => finite_restrictFiber B y)
    (HolIsoAt.isLocalHomeomorph (holIsoAt_restrict A)).isLocalHomeomorphOn x (Set.mem_univ x)
end OAI.NumberTheory.Transcendence.Sol
namespace OAI.NumberTheory.Transcendence.Curves
variable {k : Type} [Field k]
namespace Line
variable (L : Line k) (ι : k →+* ℂ)
lemma eval_isUnit_coe (z : U (L.poles ι)) : IsUnit (L.d.eval₂ ι z.val) :=
  isUnit_iff_ne_zero.mpr (mt (L.mem_poles ..).mpr z.property)
lemma regAt_eval_coe {r : Reg} (z : U (L.poles ι)) :
    RegAt r (fun w => L.eval ι w.val (L.eval_isUnit_coe ι w)) z := by
  rw [← Sol.regAt_restrict_iff (Submonoid.powers L.d)]
  refine ((Sol.regAt_polynomialEquiv_symm ι _).comp regAt_subtype_val).congr ?_
  exact .of_forall fun w => Sol.ext fun f => by
    rw [Function.comp_apply, Sol.polynomialEquiv_symm_apply, Function.comp_apply,
      Sol.restrict_apply, L.sol_poly, L.eval_t]
public def solEquiv : Sol ι L.R ≃ₜ U (L.poles ι) where
  toFun p := ⟨p L.t, mt (L.mem_poles ..).mp (L.eval_isUnit p).ne_zero⟩
  invFun w := L.eval ι w.val (L.eval_isUnit_coe ι w)
  left_inv _ := L.sol_ext (L.eval_t ..)
  right_inv _ := Subtype.ext (L.eval_t ..)
  continuous_toFun := (Sol.continuous_apply _).subtype_mk _
  continuous_invFun := continuous_iff_continuousAt.mpr fun z =>
    (L.regAt_eval_coe (r := .hol) ι z).continuousAt
@[simp] lemma coe_solEquiv (p : Sol ι L.R) : (L.solEquiv ι p : ℂ) = p L.t := rfl
lemma solEquiv_symm_apply (z : U (L.poles ι)) :
    (L.solEquiv ι).symm z = L.eval ι z.val (L.eval_isUnit_coe ι z) := rfl
lemma regAt_solEquiv {r : Reg} (p : Sol ι L.R) : RegAt r (L.solEquiv ι) p :=
  regAt_subtype.mpr (Sol.regAt_apply _ _)
lemma regAt_solEquiv_symm {r : Reg} (z : U (L.poles ι)) :
    RegAt r (L.solEquiv ι).symm z :=
  L.regAt_eval_coe _ _
lemma holIsoAt_solEquiv (p : Sol ι L.R) : HolIsoAt (L.solEquiv ι) p :=
  .ofHomeomorph _ (L.regAt_solEquiv ..) (L.regAt_solEquiv_symm ..)
end Line
namespace Cover
variable {L : Line k} (A : Cover L) (ι : k →+* ℂ)
lemma holIsoAt_proj (p : A.Pt ι) : HolIsoAt (A.proj ι) p :=
  (L.holIsoAt_solEquiv ι _).comp (Sol.holIsoAt_restrict L.R p)
lemma holIsoAt_z (p : A.Pt ι) : HolIsoAt A.z p :=
  (HolIsoAt.subtype_val ((isOpen_U _).mem_nhds (A.proj ι p).property)).comp (A.holIsoAt_proj ι p)
lemma isProperMap_proj : IsProperMap (A.proj ι) :=
  (L.solEquiv ι).isProperMap.comp (Sol.isProperMap_restrict L.R)
theorem isCoveringMap : IsCoveringMap (A.proj ι) :=
  (Sol.isCoveringMap_restrict L.R).homeomorph_comp (L.solEquiv ι)
lemma isLocalHomeomorph_z : IsLocalHomeomorph (A.z (ι := ι)) :=
  HolIsoAt.isLocalHomeomorph (A.holIsoAt_z ι)
public def chart (x : A.Pt ι) : Chart (A.Pt ι) ℂ :=
  (A.holIsoAt_z ι x).exists_chart.choose
lemma mem_chart_source (x : A.Pt ι) : x ∈ (A.chart ι x).source :=
  (A.holIsoAt_z ι x).exists_chart.choose_spec.1
lemma coe_chart (x : A.Pt ι) : ⇑(A.chart ι x) = A.z :=
  (A.holIsoAt_z ι x).exists_chart.choose_spec.2
lemma chart_apply (x y : A.Pt ι) : A.chart ι x y = A.z y :=
  congrFun (A.coe_chart ι x) y
lemma z_chart_symm (x : A.Pt ι) {w : ℂ} (hw : w ∈ (A.chart ι x).target) :
    A.z ((A.chart ι x).symm w) = w :=
  (A.chart_apply ..).symm.trans ((A.chart ι x).right_inv hw)
lemma z_mem_chart_target (x : A.Pt ι) : A.z x ∈ (A.chart ι x).target := by
  rw [← A.chart_apply ι x x]
  exact (A.chart ι x).map_source (A.mem_chart_source ι x)
lemma chart_symm_z (x : A.Pt ι) : (A.chart ι x).symm (A.z x) = x := by
  rw [← A.chart_apply ι x x]
  exact (A.chart ι x).left_inv (A.mem_chart_source ι x)
variable {ι}
lemma regAt_z_iff {X : Type*} [TopologicalSpace X] [Plots X]
    {s : X → A.Pt ι} {x : X} (hs : ContinuousAt s x) {r : Reg} :
    RegAt r (A.z ∘ s) x ↔ RegAt r s x :=
  (A.holIsoAt_z ι _).holImmersionAt.regAt_comp_iff hs
lemma analyticAt_eval {s : ℂ → A.Pt ι} {x : ℂ} (hs : ContinuousAt s x)
    (hz : AnalyticAt ℂ (A.z ∘ s) x) (a : A) :
    AnalyticAt ℂ (fun w => s w a) x :=
  ((Sol.regAt_apply _ a).comp ((A.regAt_z_iff hs).mp (holAt_iff.mpr hz))).analyticAt
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Punctured ===
section
section
noncomputable section
open Set Filter Path.Homotopic.Quotient
open scoped Topology
namespace OAI.NumberTheory.Transcendence.Curves
namespace πpath
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {x y z : X}
protected theorem ind {motive : πpath x y → Prop}
    (mk : (p : Path x y) → motive (mk p)) (p : πpath x y) : motive p :=
  Path.Homotopic.Quotient.ind mk p
@[simp] lemma symm_refl (x : X) : (refl x).symm = refl x := rfl
@[simp] lemma symm_symm (p : πpath x y) : p.symm.symm = p := by
  induction p using πpath.ind with
  | mk p => exact congrArg mk p.symm_symm
@[simp] lemma symm_of_trans (p : πpath x y) (q : πpath y z) :
    (p.trans q).symm = q.symm.trans p.symm := by
  induction p using πpath.ind with
  | mk p =>
    induction q using πpath.ind with
    | mk q => exact congrArg mk (Path.trans_symm p q)
@[simp] lemma trans_symm_trans (p : πpath x y) (q : πpath x z) :
    p.trans (p.symm.trans q) = q := by
  rw [← trans_assoc, trans_symm, refl_trans]
@[simp] lemma symm_trans_trans (p : πpath x y) (q : πpath y z) :
    p.symm.trans (p.trans q) = q := by
  rw [← trans_assoc, symm_trans, refl_trans]
@[simp] lemma map_refl (x : X) (f : C(X,Y)) :
    (refl x).map f = refl (f x) := rfl
@[simp] lemma map_symm (p : πpath x y) (f : C(X,Y)) :
    p.symm.map f = (p.map f).symm := by
  induction p using πpath.ind with
  | mk p => rfl
@[simp] lemma map_trans (p : πpath x y) (q : πpath y z) (f : C(X,Y)) :
    (p.trans q).map f = (p.map f).trans (q.map f) := by
  induction p using πpath.ind with
  | mk p =>
    induction q using πpath.ind with
    | mk q => exact congrArg mk (p.map_trans q f.continuous)
@[simp] lemma map_id (p : πpath x y) :
    p.map (.id X) = p := by
  induction p using πpath.ind with
  | mk p => rfl
lemma cast_trans {x' y' z' : X} (p : πpath x y) (q : πpath y z)
    (hx : x' = x) (hy : y' = y) (hz : z' = z) :
    (p.trans q).cast hx hz = (p.cast hx hy).trans (q.cast hy hz) := by
  subst x' y' z'; simp
lemma cast_symm {x' y' : X} (p : πpath x y) (hx : x' = x) (hy : y' = y) :
    p.symm.cast hy hx = (p.cast hx hy).symm := by
  subst x' y'; simp
lemma trans_left_cancel (p : πpath x y) {q₁ q₂ : πpath y z}
    (h : p.trans q₁ = p.trans q₂) : q₁ = q₂ := by
  simpa using congrArg p.symm.trans h
lemma trans_right_cancel {p₁ p₂ : πpath x y} (q : πpath y z)
    (h : p₁.trans q = p₂.trans q) : p₁ = p₂ := by
  simpa using congrArg (·.trans q.symm) h
end πpath
section segments
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s t : Set E}
lemma πpath.eq_of_segment {x y : s} (p q : Path x y)
    (h : ∀ b, segment ℝ (p b : E) (q b : E) ⊆ s) : mk p = mk q := by
  let f (a b : unitInterval) : E := Path.segment (p b : E) (q b : E) a
  have hf (a b) : f a b ∈ s := by
    apply h b
    rw [← Path.range_segment]
    exact mem_range_self (f := Path.segment _ _) a
  apply eq.mpr
  refine ⟨{
    toFun := fun (a,b) => ⟨f a b, hf a b⟩
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_
  }⟩
  · exact Continuous.subtype_mk (by
      simp only [f, Path.segment_apply, AffineMap.lineMap_apply_module]
      exact ((continuous_const.sub continuous_fst.subtype_val).smul
        (p.continuous.subtype_val.comp continuous_snd)).add
        (continuous_fst.subtype_val.smul (q.continuous.subtype_val.comp continuous_snd))) _
  · intro b
    apply Subtype.ext
    exact Path.source _
  · intro b
    apply Subtype.ext
    exact Path.target _
  · intro a b hb
    change b = 0 ∨ b = 1 at hb
    rcases hb with hb | hb <;> simp [hb, f]
lemma πpath.eq_of_convex {x y : s} {p q : Path x y}
    (ht : Convex ℝ t) (hts : t ⊆ s)
    (hp : ∀ b, (p b : E) ∈ t)
    (hq : ∀ b, (q b : E) ∈ t) : mk p = mk q :=
  πpath.eq_of_segment p q fun b => (ht.segment_subset (hp b) (hq b)).trans hts
lemma πpath.allEq_of_convex {x y : s} (hs : Convex ℝ s)
    (p q : πpath x y) : p = q := by
  induction p using πpath.ind with | mk p =>
    induction q using πpath.ind with | mk q =>
      exact πpath.eq_of_convex hs (Subset.refl _) (fun b => (p b).prop) (fun b => (q b).prop)
public def segPathRep (x y : s) (h : segment ℝ (x : E) y ⊆ s) : Path x y where
  toFun b := ⟨Path.segment (x : E) y b, h (Path.range_segment (x : E) y ▸ mem_range_self b)⟩
  continuous_toFun := (Path.segment _ _).continuous.subtype_mk _
  source' := Subtype.ext (Path.source _)
  target' := Subtype.ext (Path.target _)
public def segPath (x y : s) (h : segment ℝ (x : E) y ⊆ s) : πpath x y :=
  mk (segPathRep x y h)
variable {x y z : s}
lemma segPathRep_apply (h : segment ℝ (x : E) y ⊆ s) (b : unitInterval) :
    (segPathRep x y h b : E) = Path.segment (x : E) y b := rfl
lemma segPathRep_mem (h : segment ℝ (x : E) y ⊆ s) (b : unitInterval) :
    (segPathRep x y h b : E) ∈ segment ℝ (x : E) y := by
  rw [segPathRep_apply, ← Path.range_segment]
  exact mem_range_self b
@[simp] lemma segPath_refl (x : s) (h : segment ℝ (x : E) x ⊆ s) :
    segPath x x h = refl x := by
  apply congrArg mk
  ext b
  rw [segPathRep_apply, Path.segment_same]
  rfl
lemma segPath_symm (h : segment ℝ (x : E) y ⊆ s) :
    (segPath x y h).symm = segPath y x (by rwa [segment_symm]) := by
  unfold segPath
  rw [← mk_symm]
  apply congrArg mk
  ext b
  exact congrArg (fun p => p b) (Path.segment_symm (x : E) y)
lemma segPath_inclusion (hst : s ⊆ t) (h : segment ℝ (x : E) y ⊆ s) :
    (segPath x y h).map (.inclusion hst) = segPath _ _ (by exact h.trans hst) := rfl
lemma segPath_trans (ht : Convex ℝ t) (hts : t ⊆ s)
    (hx : (x : E) ∈ t) (hy : (y : E) ∈ t) (hz : (z : E) ∈ t) :
    (segPath x y ((ht.segment_subset hx hy).trans hts)).trans
        (segPath y z ((ht.segment_subset hy hz).trans hts)) =
      segPath x z ((ht.segment_subset hx hz).trans hts) := by
  let X : t := ⟨x, hx⟩
  let Y : t := ⟨y, hy⟩
  let Z : t := ⟨z, hz⟩
  let p := segPath X Y (ht.segment_subset hx hy)
  let q := segPath Y Z (ht.segment_subset hy hz)
  let r := segPath X Z (ht.segment_subset hx hz)
  let i := ContinuousMap.inclusion hts
  change (p.map i).trans (q.map i) = r.map i
  rw [← πpath.map_trans, πpath.allEq_of_convex ht (p.trans q) r]
lemma segPath_cast (h : segment ℝ (x : E) y ⊆ s) {x' y' : s}
    (hx : x' = x) (hy : y' = y) :
    (segPath x y h).cast hx hy = segPath x' y' (by rwa [hx,hy]) := by
  subst x' y'; simp
lemma exists_open_convex_of_segment_subset (hs : IsOpen s) {a b : E}
    (h : segment ℝ a b ⊆ s) :
    ∃ t ⊆ s, IsOpen t ∧ Convex ℝ t ∧ a ∈ t ∧ b ∈ t := by
  have hc : IsCompact (segment ℝ a b) := Path.range_segment a b ▸
    isCompact_range (Path.segment a b).continuous
  obtain ⟨δ,hδ,hsub⟩ := hc.exists_thickening_subset_open hs h
  exact ⟨_, hsub, Metric.isOpen_thickening, (convex_segment ..).thickening δ,
    Metric.self_subset_thickening hδ _ (left_mem_segment ..),
    Metric.self_subset_thickening hδ _ (right_mem_segment ..)⟩
lemma isOpen_segment_subset (hs : IsOpen s) :
    IsOpen {p : E × E | segment ℝ p.1 p.2 ⊆ s} := by
  refine isOpen_iff_mem_nhds.mpr fun _ hp => ?_
  obtain ⟨t, hsub, ho, hc, ha, hb⟩ := exists_open_convex_of_segment_subset hs hp
  exact mem_of_superset ((ho.prod ho).mem_nhds ⟨ha,hb⟩) fun p hp =>
    (hc.segment_subset hp.1 hp.2).trans hsub
lemma eventually_segment_subset (hs : IsOpen s) {a b : E}
    (h : segment ℝ a b ⊆ s) :
    ∀ᶠ c in 𝓝 b, segment ℝ a c ⊆ s :=
  (continuous_const.prodMk continuous_id).continuousAt.eventually
    ((isOpen_segment_subset hs).eventually_mem h)
end segments
variable (A : Finset ℂ)
lemma isPathConnected_U : IsPathConnected (U A) :=
  A.finite_toSet.countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact_mod_cast Nat.one_lt_two)
public instance U_pathConnectedSpace : PathConnectedSpace (U A) :=
  isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_U A)
public instance U_locPathConnectedSpace : LocallyPathConnectedSpace (U A) :=
  (isOpen_U A).locallyPathConnectedSpace
open Classical in
public def toU (z : ℂ) : U A :=
  if h : z ∈ U A then ⟨z, h⟩ else Classical.ofNonempty
variable {A}
lemma toU_of_mem {z : ℂ} (h : z ∈ U A) : toU A z = ⟨z, h⟩ := dif_pos h
lemma coe_toU {z : ℂ} (h : z ∈ U A) : (toU A z : ℂ) = z := by rw [toU_of_mem h]
@[simp] lemma toU_coe (x : U A) : toU A x = x := toU_of_mem x.prop
lemma map_coe_nhds_U (x : U A) :
    map (fun y : U A => (y : ℂ)) (𝓝 x) = 𝓝 (x : ℂ) :=
  (map_nhds_subtype_val x).trans ((isOpen_U A).nhdsWithin_eq x.prop)
lemma map_toU_nhds (x : U A) :
    map (toU A) (𝓝 (x : ℂ)) = 𝓝 x := by
  rw [← map_coe_nhds_U, map_map]
  simp [Function.comp_def]
lemma tendsto_toU (x : U A) : Tendsto (toU A) (𝓝 (x : ℂ)) (𝓝 x) :=
  (map_toU_nhds x).le
lemma eventually_coe_toU (x : U A) : ∀ᶠ z in 𝓝 (x : ℂ), (toU A z : ℂ) = z :=
  ((isOpen_U A).eventually_mem x.prop).mono fun _ => coe_toU
private def fallbackLeg (x : U A) : πpath (toU A 0) x :=
  mk (PathConnectedSpace.somePath _ _)
open Classical in
public def direct (x y : U A) : πpath x y :=
  if h : segment ℝ (x : ℂ) y ⊆ U A then segPath x y h
  else (fallbackLeg x).symm.trans (fallbackLeg y)
variable {x y z : U A}
lemma direct_eq (h : segment ℝ (x : ℂ) y ⊆ U A) :
    direct x y = segPath x y h := dif_pos h
@[simp] lemma direct_refl (x : U A) : direct x x = refl x := by
  rw [direct_eq, segPath_refl]
  rw [segment_same]
  exact singleton_subset_iff.mpr x.prop
lemma direct_symm (x y : U A) : (direct x y).symm = direct y x := by
  by_cases h : segment ℝ (x : ℂ) y ⊆ U A
  · rw [direct_eq h, direct_eq (by rwa [segment_symm]), segPath_symm]
  · unfold direct
    rw [dif_neg h, dif_neg (by rwa [segment_symm])]
    simp
lemma direct_trans {s : Set ℂ} (hs : Convex ℝ s) (hsU : s ⊆ U A)
    (hx : (x : ℂ) ∈ s) (hy : (y : ℂ) ∈ s) (hz : (z : ℂ) ∈ s) :
    (direct x y).trans (direct y z) = direct x z := by
  rw [direct_eq ((hs.segment_subset hx hy).trans hsU),
    direct_eq ((hs.segment_subset hy hz).trans hsU),
    direct_eq ((hs.segment_subset hx hz).trans hsU)]
  exact segPath_trans hs hsU hx hy hz
lemma direct_inclusion {B : Finset ℂ} (hAB : U A ⊆ U B)
    (h : segment ℝ (x : ℂ) y ⊆ U A) :
    (direct x y).map (.inclusion hAB) = direct _ _ := by
  rw [direct_eq h, direct_eq (by exact h.trans hAB)]
  exact segPath_inclusion hAB h
lemma direct_cast {x' y' : U A} (hx : x' = x) (hy : y' = y) :
    (direct x y).cast hx hy = direct x' y' := by subst x' y'; simp
lemma eq_direct {s : Set ℂ} (hs : Convex ℝ s) (hsU : s ⊆ U A)
    {p : Path x y} (hp : ∀ b, (p b : ℂ) ∈ s) : mk p = direct x y := by
  have hx : (x : ℂ) ∈ s := p.source ▸ hp 0
  have hy : (y : ℂ) ∈ s := p.target ▸ hp 1
  rw [direct_eq ((hs.segment_subset hx hy).trans hsU)]
  exact πpath.eq_of_convex hs hsU hp
    fun b => hs.segment_subset hx hy (segPathRep_mem _ b)
lemma map_inclusion_eq_direct {s : Set ℂ} (hs : Convex ℝ s) (hsU : s ⊆ U A)
    {a b : s} (p : πpath a b) : p.map (.inclusion hsU) = direct _ _ := by
  induction p using πpath.ind with
  | mk p =>
    rw [← mk_map]
    exact eq_direct hs hsU (fun t => (p t).prop)
lemma eventually_segment_subset_U (x : U A) :
    ∀ᶠ y : U A in 𝓝 x, segment ℝ (x : ℂ) y ⊆ U A :=
  continuous_subtype_val.continuousAt.eventually <|
    eventually_segment_subset (isOpen_U A)
      (by rw [segment_same]; exact singleton_subset_iff.mpr x.prop)
lemma eventually_direct_trans (h : segment ℝ (x : ℂ) y ⊆ U A) :
    ∀ᶠ z in 𝓝 y, (direct x y).trans (direct y z) = direct x z := by
  obtain ⟨t, hsub, ho, hc, hx, hy⟩ := exists_open_convex_of_segment_subset (isOpen_U A) h
  exact (continuous_subtype_val.continuousAt.eventually (ho.eventually_mem hy)).mono
    fun z hz => direct_trans hc hsub hx hy hz
lemma eventually_direct_trans_left (h : segment ℝ (y : ℂ) z ⊆ U A) :
    ∀ᶠ x in 𝓝 y, (direct x y).trans (direct y z) = direct x z := by
  obtain ⟨t, hsub, ho, hc, hy, hz⟩ := exists_open_convex_of_segment_subset (isOpen_U A) h
  exact (continuous_subtype_val.continuousAt.eventually (ho.eventually_mem hy)).mono
    fun x hx => direct_trans hc hsub hx hy hz
lemma eventually_direct_square (h : segment ℝ (x : ℂ) y ⊆ U A) :
    ∀ᶠ p in 𝓝 (x,y), (direct x y).trans (direct y p.2) =
      (direct x p.1).trans (direct p.1 p.2) := by
  obtain ⟨t, hsub, ho, hc, hx, hy⟩ := exists_open_convex_of_segment_subset (isOpen_U A) h
  have ho' := ho.preimage (continuous_subtype_val (p := (· ∈ U A)))
  exact ((ho'.prod ho').eventually_mem (x := (x,y)) ⟨hx,hy⟩).mono fun p hp =>
    (direct_trans hc hsub hx hy hp.2).trans (direct_trans hc hsub hx hp.1 hp.2).symm
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.ProPath ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Path.Homotopic.Quotient Function Topology
open ProfiniteGrp.ProfiniteCompletion (completion)
universe u
variable {X : Type u} [TopologicalSpace X] {w x y z : X}
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
namespace ProPath
public abbrev LoopCompletion (x : X) : Type u :=
  completion (GrpCat.of (FundamentalGroup X x))
public def eta (x : X) : FundamentalGroup X x →* LoopCompletion x :=
  (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of (FundamentalGroup X x))).hom
theorem denseRange_eta (x : X) : DenseRange (eta x) :=
  ProfiniteGrp.ProfiniteCompletion.denseRange _
public def lift (f : FundamentalGroup X x →* G) : LoopCompletion x →ₜ* G :=
  (ProfiniteGrp.ProfiniteCompletion.lift
    (P := ProfiniteGrp.of G) (GrpCat.ofHom f)).hom
@[simp]
theorem lift_eta (f : FundamentalGroup X x →* G) (p : FundamentalGroup X x) :
    lift f (eta x p) = f p :=
  CategoryTheory.ConcreteCategory.congr_hom
    (ProfiniteGrp.ProfiniteCompletion.lift_eta (P := ProfiniteGrp.of G)
      (GrpCat.ofHom f)) p
open scoped Classical in
public def route (h : Joined x y) : πpath x y :=
  if e : y = x then (refl x).cast rfl e else .mk h.somePath
@[simp] theorem route_self (x : X) : route (Joined.refl x) = refl x := by
  simp [route]
end ProPath
public structure ProPath (x y : X) where
  joined : Joined x y
  loop : ProPath.LoopCompletion x
namespace ProPath
theorem loop_injective : Injective (loop : ProPath x y → _) := by
  rintro ⟨⟩ ⟨⟩
  simp
public instance : TopologicalSpace (ProPath x y) :=
  .induced loop inferInstance
theorem isEmbedding_loop : IsEmbedding (loop : ProPath x y → _) :=
  ⟨⟨rfl⟩, loop_injective⟩
theorem continuous_loop : Continuous (loop : ProPath x y → _) :=
  isEmbedding_loop.continuous
public instance : T2Space (ProPath x y) :=
  isEmbedding_loop.t2Space
theorem continuous_mk (h : Joined x y) : Continuous (ProPath.mk h) :=
  isEmbedding_loop.continuous_iff.mpr continuous_id
theorem mk_surjective (h : Joined x y) : Surjective (ProPath.mk h) :=
  fun p => ⟨p.loop, rfl⟩
public instance : CompactSpace (ProPath x y) := by
  rcases isEmpty_or_nonempty (ProPath x y) with h|⟨⟨p⟩⟩
  · infer_instance
  exact (mk_surjective p.joined).compactSpace (continuous_mk _)
public instance : TotallyDisconnectedSpace (ProPath x y) where
  isTotallyDisconnected_univ _ _ hs _ ha _ hb :=
    loop_injective ((hs.image _ continuous_loop.continuousOn).subsingleton
      (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb))
theorem joined_path (p : πpath x y) : Joined x y := ⟨p.out⟩
public def of (p : πpath x y) : ProPath x y :=
  ⟨joined_path p, eta x (p.trans (route (joined_path p)).symm)⟩
theorem loop_of (p : πpath x y) :
    (of p).loop = eta x (p.trans (route (joined_path p)).symm) := rfl
@[simp] theorem loop_of_loop (p : πpath x x) : (of p).loop = eta x p := by
  simp [loop_of]
theorem denseRange_of : DenseRange (of : πpath x y → _) := by
  intro p
  have hd := (mk_surjective p.joined).denseRange.comp (denseRange_eta x) (continuous_mk _)
  refine closure_mono ?_ (hd p)
  rintro _ ⟨l,rfl⟩
  refine ⟨(show πpath x x from l).trans (route p.joined), loop_injective ?_⟩
  rw [loop_of]
  simp
theorem induction {motive : ProPath x y → Prop}
    (closed : IsClosed {p | motive p})
    (of : ∀ p : πpath x y, motive (ProPath.of p))
    (p : ProPath x y) : motive p :=
  denseRange_of.induction_on p closed of
theorem induction₂ {motive : ProPath w x → ProPath y z → Prop}
    (closed : IsClosed {p : _ × _ | motive p.1 p.2})
    (of : ∀ p q, motive (ProPath.of p) (ProPath.of q))
    (p : ProPath w x) (q : ProPath y z) : motive p q :=
  (denseRange_of.prodMap denseRange_of).induction_on (p := fun r => motive r.1 r.2)
    (p,q) closed (fun r => of r.1 r.2)
public def cast (p : ProPath w x) (h : y = w) (k : z = x) : ProPath y z :=
  h ▸ k ▸ p
@[simp] theorem cast_rfl (p : ProPath x y) : p.cast rfl rfl = p := rfl
@[simp] theorem cast_cast (p : ProPath w x) {a b : X}
    (h : y = w) (k : z = x) (i : a = y) (j : b = z) :
    (p.cast h k).cast i j = p.cast (i.trans h) (j.trans k) := by subst_vars; rfl
@[simp] theorem of_cast (p : πpath w x) (h : y = w) (k : z = x) :
    of (p.cast h k) = (of p).cast h k := by subst_vars; simp
theorem continuous_cast (h : y = w) (k : z = x) :
    Continuous (fun p : ProPath w x => p.cast h k) := by
  subst_vars
  exact continuous_id
public def refl (x : X) : ProPath x x := of (.refl x)
@[simp] theorem of_refl (x : X) : of (.refl x) = refl x := rfl
@[simp] theorem cast_refl (h : y = x) : (refl x).cast h h = refl y :=
  by subst_vars; rfl
public def conjBase (p : πpath x y) :
    LoopCompletion y →ₜ* LoopCompletion x :=
  lift
    { toFun := fun q => eta x (p.trans ((show πpath y y from q).trans p.symm))
      map_one' := by
        rw [FundamentalGroup.one_def, refl_trans, trans_symm]
        exact map_one _
      map_mul' := by
        intro a b
        rw [← map_mul, FundamentalGroup.mul_def, FundamentalGroup.mul_def]
        simp }
theorem conjBase_eta (p : πpath x y) (q : πpath y y) :
    conjBase p (eta y q) = eta x (p.trans (q.trans p.symm)) :=
  lift_eta _ _
public def trans (p : ProPath x y) (q : ProPath y z) : ProPath x z :=
  ⟨p.joined.trans q.joined,
    (of ((route p.joined).trans (route q.joined))).loop *
      conjBase (route p.joined) q.loop * p.loop⟩
@[simp] theorem of_trans (p : πpath x y) (q : πpath y z) :
    of (p.trans q) = (of p).trans (of q) := by
  apply loop_injective
  simp only [trans, loop_of, conjBase_eta]
  rw [← map_mul, ← map_mul, FundamentalGroup.mul_def, FundamentalGroup.mul_def]
  simp
theorem continuous_trans : Continuous
    (fun p : ProPath x y × ProPath y z => p.1.trans p.2) := by
  rcases isEmpty_or_nonempty (ProPath x y × ProPath y z) with h|⟨⟨p⟩⟩
  · exact continuous_of_discreteTopology
  refine (continuous_mk (p.1.joined.trans p.2.joined)).comp
    (((continuous_const (y := (of ((route p.1.joined).trans (route p.2.joined))).loop)).mul
      ((conjBase (route p.1.joined)).continuous.comp
      (continuous_loop.comp continuous_snd))).mul (continuous_loop.comp continuous_fst))
theorem continuous_trans_comp {α : Type*} [TopologicalSpace α] {a b c : X}
    {f : α → ProPath a b} {g : α → ProPath b c} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t => (f t).trans (g t)) :=
  @Continuous.comp' α (ProPath a b × ProPath b c) (ProPath a c) _ _ _ (fun t => (f t, g t)) (fun p => p.1.trans p.2)
    continuous_trans (hf.prodMk hg)
theorem cast_trans (p : ProPath x y) (q : ProPath y z)
    {a b c : X} (h : a = x) (i : b = y) (j : c = z) :
    (p.trans q).cast h j = (p.cast h i).trans (q.cast i j) := by subst_vars; rfl
@[simp] theorem trans_cast_cast (p : ProPath x y) (q : ProPath y z)
    {a b c : X} (h : a = x) (i : b = y) (j : c = z) :
    (p.cast h i).trans (q.cast i j) = (p.trans q).cast h j := by subst_vars; rfl
@[simp] theorem refl_trans (p : ProPath x y) : (refl x).trans p = p := by
  induction p using induction
  · exact isClosed_eq (continuous_trans_comp continuous_const continuous_id) continuous_id
  · simp only [← of_refl, ← of_trans, Path.Homotopic.Quotient.refl_trans]
@[simp] theorem trans_refl (p : ProPath x y) : p.trans (refl y) = p := by
  induction p using induction
  · exact isClosed_eq (continuous_trans_comp continuous_id continuous_const) continuous_id
  · simp only [← of_refl, ← of_trans, Path.Homotopic.Quotient.trans_refl]
@[simp] theorem trans_assoc (p : ProPath w x) (q : ProPath x y) (r : ProPath y z) :
    (p.trans q).trans r = p.trans (q.trans r) := by
  induction p using induction
  · exact isClosed_eq (continuous_trans_comp (continuous_trans_comp continuous_id continuous_const) continuous_const) (continuous_trans_comp continuous_id continuous_const)
  induction q, r using induction₂
  · exact isClosed_eq (continuous_trans_comp (continuous_trans_comp continuous_const continuous_fst) continuous_snd) (continuous_trans_comp continuous_const continuous_trans)
  simp only [← of_trans, Path.Homotopic.Quotient.trans_assoc]
public def symm (p : ProPath x y) : ProPath y x :=
  ⟨p.joined.symm,
   (of (route p.joined).symm).loop * conjBase (route p.joined).symm p.loop⁻¹⟩
@[simp] theorem of_symm (p : πpath x y) : of p.symm = (of p).symm := by
  apply loop_injective
  simp only [symm, loop_of]
  rw [← map_inv, FundamentalGroup.inv_def, conjBase_eta,
      ← map_mul, FundamentalGroup.mul_def]
  simp
theorem continuous_symm : Continuous (symm : ProPath x y → _) := by
  rcases isEmpty_or_nonempty (ProPath x y) with h|⟨⟨p⟩⟩
  · exact continuous_of_discreteTopology
  let u := (route p.joined).symm
  exact (continuous_mk p.joined.symm).comp
    ((continuous_const (y := (of u).loop)).mul
      ((conjBase u).continuous.comp continuous_loop.inv))
theorem continuous_symm_comp {α : Type*} [TopologicalSpace α] {a b : X}
    {f : α → ProPath a b} (hf : Continuous f) :
    Continuous (fun t => (f t).symm) :=
  @Continuous.comp' α (ProPath a b) (ProPath b a) _ _ _ f symm continuous_symm hf
@[simp] theorem symm_refl (x : X) : (refl x).symm = refl x := by
  rw [← of_refl, ← of_symm, πpath.symm_refl]
@[simp] theorem symm_symm (p : ProPath x y) : p.symm.symm = p := by
  induction p using induction
  · exact isClosed_eq (continuous_symm_comp continuous_symm) continuous_id
  · rw [← of_symm, ← of_symm, πpath.symm_symm]
@[simp] theorem trans_symm (p : ProPath x y) : p.trans p.symm = refl x := by
  induction p using induction
  · exact isClosed_eq (continuous_trans_comp continuous_id continuous_symm) continuous_const
  · rw [← of_symm, ← of_trans, Path.Homotopic.Quotient.trans_symm, of_refl]
@[simp] theorem symm_trans (p : ProPath x y) : p.symm.trans p = refl y := by
  simpa only [symm_symm] using trans_symm p.symm
@[simp] theorem trans_symm_trans (p : ProPath x y) (q : ProPath x z) :
    p.trans (p.symm.trans q) = q := by rw [← trans_assoc, trans_symm, refl_trans]
@[simp] theorem symm_trans_trans (p : ProPath x y) (q : ProPath y z) :
    p.symm.trans (p.trans q) = q := by rw [← trans_assoc, symm_trans, refl_trans]
@[simp] theorem trans_left_cancel_iff (p : ProPath x y) (q r : ProPath y z) :
    p.trans q = p.trans r ↔ q = r := by
  constructor
  · intro h; simpa using congrArg p.symm.trans h
  · exact congrArg _
@[simp] theorem trans_right_cancel_iff (p q : ProPath x y) (r : ProPath y z) :
    p.trans r = q.trans r ↔ p = q := by
  constructor
  · intro h; simpa using congrArg (·.trans r.symm) h
  · rintro rfl; rfl
@[simp] theorem symm_of_trans (p : ProPath x y) (q : ProPath y z) :
    (p.trans q).symm = q.symm.trans p.symm :=
  (trans_left_cancel_iff (p.trans q) ..).mp (by rw [trans_symm]; simp)
@[simp] theorem symm_cast (p : ProPath w x) (h : y = w) (k : z = x) :
    (p.cast h k).symm = p.symm.cast k h := by subst_vars; rfl
public instance : Group (ProPath x x) where
  mul p q := q.trans p
  mul_assoc p q r := (r.trans_assoc q p).symm
  one := refl x
  one_mul := trans_refl
  mul_one := refl_trans
  inv := symm
  inv_mul_cancel := trans_symm
theorem one_def : (1 : ProPath x x) = refl x := rfl
theorem mul_def (p q : ProPath x x) : p * q = q.trans p := rfl
theorem inv_def (p : ProPath x x) : p⁻¹ = p.symm := rfl
public instance : IsTopologicalGroup (ProPath x x) where
  continuous_mul := continuous_trans_comp continuous_snd continuous_fst
  continuous_inv := continuous_symm
public def ofLoop (x : X) : FundamentalGroup X x →* ProPath x x where
  toFun := of
  map_one' := rfl
  map_mul' p q := of_trans q p
public def loopEquiv (x : X) : ProPath x x ≃ₜ* LoopCompletion x where
  toFun := loop
  invFun := mk (Joined.refl x)
  continuous_toFun := continuous_loop
  continuous_invFun := continuous_mk (Joined.refl x)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' p q := by
    induction p,q using induction₂
    · exact isClosed_eq (continuous_loop.comp continuous_mul) ((continuous_loop.comp continuous_fst).mul (continuous_loop.comp continuous_snd))
    · rw [mul_def, ← of_trans, loop_of_loop, loop_of_loop, loop_of_loop]
      exact map_mul _ _ _
@[simp] theorem loopEquiv_of (p : πpath x x) :
    loopEquiv x (of p) = eta x p := loop_of_loop p
public def extendHom (f : FundamentalGroup X x →* G) : ProPath x x →ₜ* G :=
  (lift f).comp (loopEquiv x)
@[simp] theorem extendHom_of (f : FundamentalGroup X x →* G) (p : πpath x x) :
    extendHom f (of p) = f p := by
  change lift f (loopEquiv x (of p)) = _
  rw [loopEquiv_of, lift_eta]
public def transHomeomorph (x : X) (q : ProPath y z) :
    ProPath x y ≃ₜ ProPath x z where
  toFun p := p.trans q
  invFun p := p.trans q.symm
  continuous_toFun := continuous_trans_comp continuous_id continuous_const
  continuous_invFun := continuous_trans_comp continuous_id continuous_const
  left_inv _ := by simp
  right_inv _ := by simp
@[simp] theorem transHomeomorph_apply (q : ProPath y z) (p : ProPath x y) :
    transHomeomorph x q p = p.trans q := rfl
section
variable {D : Type*} [TopologicalSpace D]
public def Extendable (f : πpath x y → D) : Prop :=
  ∃ g : ProPath x y → D, Continuous g ∧ ∀ p, g (of p) = f p
public def Extendable.extension {f : πpath x y → D} (h : Extendable f) :
    ProPath x y → D := h.choose
theorem Extendable.continuous_extension {f : πpath x y → D} (h : Extendable f) :
    Continuous h.extension := h.choose_spec.1
@[simp] theorem Extendable.extension_of {f : πpath x y → D} (h : Extendable f)
    (p : πpath x y) :
    h.extension (of p) = f p := h.choose_spec.2 p
theorem extendable_of_hom {f : πpath x y → D} (ρ : FundamentalGroup X x →* G)
    (g : πpath x y → G → D)
    (hg : ∀ p, Continuous (g p))
    (h : ∀ (l : πpath x x) (p : πpath x y), g p (ρ l) = f (l.trans p)) :
    Extendable f := by
  rcases isEmpty_or_nonempty (ProPath x y) with he|⟨⟨r⟩⟩
  · exact ⟨isEmptyElim, continuous_of_discreteTopology, fun p => isEmptyElim (of p)⟩
  let p := route r.joined
  refine ⟨fun q => g p (lift ρ q.loop), (hg p).comp ((lift ρ).continuous.comp continuous_loop),
    fun q => ?_⟩
  simp [loop_of, h, p]
end
variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
theorem extendable_map (f : C(X,Y)) :
    Extendable (fun p : πpath x y => of (p.map f)) := by
  refine extendable_of_hom ((ofLoop (f x)).comp (FundamentalGroup.map f x))
    (fun p q => q.trans (of (p.map f))) (fun p => continuous_trans_comp continuous_id continuous_const) ?_
  intro l p
  rw [πpath.map_trans, of_trans]
  rfl
public def map (f : C(X,Y)) : ProPath x y → ProPath (f x) (f y) :=
  (extendable_map f).extension
theorem continuous_map (f : C(X,Y)) :
    Continuous (map f : ProPath x y → _) :=
  (extendable_map f).continuous_extension
@[simp] theorem map_of (f : C(X,Y)) (p : πpath x y) :
    (of p).map f = of (p.map f) :=
  (extendable_map f).extension_of _
@[simp] theorem map_refl (f : C(X,Y)) (x : X) :
    (refl x).map f = refl (f x) := map_of f (.refl x)
@[simp] theorem map_trans (f : C(X,Y)) (p : ProPath x y) (q : ProPath y z) :
    (p.trans q).map f = (p.map f).trans (q.map f) := by
  induction p, q using induction₂
  · exact isClosed_eq ((continuous_map f).comp continuous_trans) (continuous_trans_comp ((continuous_map f).comp continuous_fst) ((continuous_map f).comp continuous_snd))
  · simp only [← of_trans, map_of, πpath.map_trans]
@[simp] theorem map_symm (f : C(X,Y)) (p : ProPath x y) :
    p.symm.map f = (p.map f).symm := by
  induction p using induction
  · exact isClosed_eq ((continuous_map f).comp continuous_symm) (continuous_symm_comp (continuous_map f))
  · simp only [← of_symm, map_of, πpath.map_symm]
@[simp] theorem map_cast (f : C(X,Y)) (p : ProPath w x) (h : y = w) (k : z = x) :
    (p.cast h k).map f = (p.map f).cast (congrArg f h) (congrArg f k) := by subst_vars; rfl
theorem map_comp (p : ProPath x y) (f : C(X,Y)) (g : C(Y,Z)) :
    p.map (g.comp f) = (p.map f).map g := by
  induction p using induction
  · exact isClosed_eq (continuous_map (g.comp f)) ((continuous_map g).comp (continuous_map f))
  · rw [map_of, map_of, map_of, Path.Homotopic.Quotient.map_comp]
@[simp] theorem map_id (p : ProPath x y) : p.map (.id X) = p := by
  induction p using induction
  · exact isClosed_eq (g := fun p : ProPath x y => p) (continuous_map (.id X)) continuous_id
  · simp
theorem map_congr (p : ProPath x y) {f g : C(X,Y)} (h : ∀ a, f a = g a) :
    p.map f = (p.map g).cast (h x) (h y) := by
  have := ContinuousMap.ext h
  subst f
  rfl
theorem map_surjective (f : C(X,Y))
    (h : Surjective (fun p : πpath x y => p.map f)) :
    Surjective (map f : ProPath x y → _) := by
  intro q
  change q ∈ Set.range _
  induction q using induction with
  | closed => exact (isCompact_range (continuous_map f)).isClosed
  | of q => obtain ⟨p,rfl⟩ := h q; exact ⟨of p, map_of ..⟩
theorem map_leftInverse {f : C(X,Y)} {g : C(Y,X)} (h : LeftInverse g f) (p : ProPath x y) :
    (p.map f).map g = p.cast (h x) (h y) :=
  (map_comp p f g).symm.trans
    ((map_congr p (f := g.comp f) (g := .id X) h).trans (congrArg (fun q : ProPath x y =>
      q.cast (h x) (h y)) (map_id p)))
public def congr (e : X ≃ₜ Y) (x y : X) : ProPath x y ≃ₜ ProPath (e x) (e y) where
  toFun := map (e : C(X,Y))
  invFun q := (q.map (e.symm : C(Y,X))).cast (e.symm_apply_apply x).symm (e.symm_apply_apply y).symm
  continuous_toFun := continuous_map (e : C(X,Y))
  continuous_invFun := @Continuous.comp' _ _ _ _ _ _ (map (e.symm : C(Y,X))) (fun p => p.cast (e.symm_apply_apply x).symm (e.symm_apply_apply y).symm) (continuous_cast _ _) (continuous_map (e.symm : C(Y,X)))
  left_inv p := by
    dsimp only
    erw [map_leftInverse (f := (e : C(X,Y))) (g := (e.symm : C(Y,X))) e.left_inv,
      cast_cast, cast_rfl]
  right_inv q := by
    erw [map_cast,
      map_leftInverse (f := (e.symm : C(Y,X))) (g := (e : C(X,Y))) e.right_inv,
      cast_cast, cast_rfl]
@[simp] theorem congr_apply (e : X ≃ₜ Y) (p : ProPath x y) :
    congr e x y p = p.map (e : C(X,Y)) := rfl
end ProPath
public structure PathAction {X : Type*} [TopologicalSpace X] (F : X → Type*) where
  act {x y : X} : πpath x y → F x ≃ F y
  act_trans {x y z : X} (p : πpath x y) (q : πpath y z) (a : F x) :
    act (p.trans q) a = act q (act p a)
theorem _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ext.{_w0,_w1} : ∀ {X : Type _w0} {inst : TopologicalSpace.{_w0} X} {F : X → Type _w1} {x y : OAI.NumberTheory.Transcendence.Curves.PathAction.{_w0, _w1} F}, Eq.{max (_w0 + 1) (_w1 + 1)} (@OAI.NumberTheory.Transcendence.Curves.PathAction.act.{_w0, _w1} X inst F x) (@OAI.NumberTheory.Transcendence.Curves.PathAction.act.{_w0, _w1} X inst F y) → Eq.{max (_w0 + 1) (_w1 + 1)} x y := by intros; rename_i _x _y _h1; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ext_iff.{_w0,_w1} : ∀ {X : Type _w0} {inst : TopologicalSpace.{_w0} X} {F : X → Type _w1} {x y : OAI.NumberTheory.Transcendence.Curves.PathAction.{_w0, _w1} F}, Eq.{max (_w0 + 1) (_w1 + 1)} x y ↔ Eq.{max (_w0 + 1) (_w1 + 1)} (@OAI.NumberTheory.Transcendence.Curves.PathAction.act.{_w0, _w1} X inst F x) (@OAI.NumberTheory.Transcendence.Curves.PathAction.act.{_w0, _w1} X inst F y) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.ext; exact _h⟩
@[simp] theorem _mtSimp_49.{_w0,_w1} : ∀ {X : Type _w0} [inst : TopologicalSpace.{_w0} X] {F : X → Type _w1} (self : OAI.NumberTheory.Transcendence.Curves.PathAction.{_w0, _w1} F) {x y z : X} (p : OAI.NumberTheory.Transcendence.Curves.πpath.{_w0} x y) (q : OAI.NumberTheory.Transcendence.Curves.πpath.{_w0} y z) (a : F x), Eq.{_w1 + 1} ((OAI.NumberTheory.Transcendence.Curves.PathAction.act.{_w0, _w1} self (Path.Homotopic.Quotient.trans.{_w0} p q)) a) ((OAI.NumberTheory.Transcendence.Curves.PathAction.act.{_w0, _w1} self q) ((OAI.NumberTheory.Transcendence.Curves.PathAction.act.{_w0, _w1} self p) a)) := @_root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_trans.{_w0,_w1}
namespace PathAction
universe v
section
variable {F : X → Type v} (T : PathAction F)
@[simp] theorem act_refl (x : X) : T.act (refl x) = .refl _ :=
  Equiv.ext fun a => (T.act (refl x)).injective
    (by rw [← act_trans, refl_trans]; rfl)
@[simp] theorem act_symm (p : πpath x y) : T.act p.symm = (T.act p).symm :=
  Equiv.ext fun a => (T.act p).injective (by rw [← act_trans]; simp)
theorem act_cast (p : πpath w x) (h : y = w) (k : z = x) (a : F y) :
    T.act (p.cast h k) a = (k ▸ T.act p (h ▸ a)) := by subst_vars; simp
public def loops (x : X) : FundamentalGroup X x →* Equiv.Perm (F x) where
  toFun := T.act
  map_one' := T.act_refl x
  map_mul' p q := Equiv.ext (T.act_trans q p)
@[simp] theorem loops_apply (p : FundamentalGroup X x) : T.loops x p = T.act p := rfl
open CategoryTheory
public def functor : FundamentalGroupoid X ⥤ Type v where
  obj x := F x.as
  map p := (T.act p).toIso.hom
  map_id x := by
    change (T.act (refl x.as)).toIso.hom = _
    rw [act_refl]
    rfl
  map_comp p q := by ext a; exact T.act_trans p q a
public def ofFunctor (F : FundamentalGroupoid X ⥤ Type v) :
    PathAction (fun x => F.obj ⟨x⟩) where
  act p := (asIso (F.map p)).toEquiv
  act_trans {x y z} p q a :=
    ConcreteCategory.congr_hom
      (F.map_comp (X := ⟨x⟩) (Y := ⟨y⟩) (Z := ⟨z⟩) p q) a
theorem functor_ofFunctor (F : FundamentalGroupoid X ⥤ Type v) :
    (ofFunctor F).functor = F := by rfl
theorem ofFunctor_functor : ofFunctor T.functor = T := by apply PathAction.ext; funext x y p; ext a; rfl
end
section
variable {A : Type*} (ρ : FundamentalGroup X x →* Equiv.Perm A)
open scoped Classical in
public def ofLoops : PathAction (fun _ : X => A) where
  act {y z} p := if h : Joined x y then
    ρ ((ProPath.route h).trans (p.trans (ProPath.route (h.trans (ProPath.joined_path p))).symm))
    else .refl _
  act_trans {y z w} p q a := by
    by_cases h : Joined x y
    · rw [dif_pos h, dif_pos (h.trans (ProPath.joined_path p)), dif_pos h,
          ← Equiv.Perm.mul_apply, ← map_mul, FundamentalGroup.mul_def]
      simp
    · have h' : ¬ Joined x z := fun i => h (i.trans (ProPath.joined_path p).symm)
      simp [h, h']
@[simp] theorem ofLoops_loop (p : πpath x x) :
    (ofLoops ρ).act p = ρ p := by
  simp [ofLoops, Joined.refl]
end
variable {F : X → Type u} (T : PathAction F)
theorem exists_proAct [Finite (F x)] :
    ∃ g : ProPath x y → F x ≃ F y,
      IsLocallyConstant g ∧ ∀ p, g (.of p) = T.act p := by
  let : TopologicalSpace (F x ≃ F y) := ⊥
  have : DiscreteTopology (F x ≃ F y) := ⟨rfl⟩
  let : TopologicalSpace (Equiv.Perm (F x)) := ⊥
  have : DiscreteTopology (Equiv.Perm (F x)) := ⟨rfl⟩
  simp only [IsLocallyConstant.iff_continuous]
  exact ProPath.extendable_of_hom (T.loops x)
    (fun p q => q.trans (T.act p)) (fun _ => continuous_of_discreteTopology)
    (fun l p => (Equiv.ext (T.act_trans l p)).symm)
variable [Finite (F x)]
public def proAct : ProPath x y → F x ≃ F y :=
  T.exists_proAct.choose
theorem isLocallyConstant_proAct : IsLocallyConstant (T.proAct (x := x) (y := y)) :=
  T.exists_proAct.choose_spec.1
theorem lc (a : F x) : IsLocallyConstant (fun p : ProPath x y => T.proAct p a) :=
  T.isLocallyConstant_proAct.comp (fun e => e a)
@[simp] theorem proAct_of (p : πpath x y) :
    T.proAct (.of p) = T.act p := T.exists_proAct.choose_spec.2 _
@[simp] theorem proAct_refl :
    T.proAct (.refl x) = .refl _ := by rw [← ProPath.of_refl, proAct_of, act_refl]
@[simp] theorem proAct_trans [Finite (F y)] (p : ProPath x y) (q : ProPath y z) (a : F x) :
    T.proAct (p.trans q) a = T.proAct q (T.proAct p a) := by
  induction p,q using ProPath.induction₂
  · let : TopologicalSpace (F z) := ⊥
    have : DiscreteTopology (F z) := ⟨rfl⟩
    exact isClosed_eq ((T.lc a).continuous.comp ProPath.continuous_trans)
      ((((T.lc a).comp_continuous continuous_fst).prodMk
        (T.isLocallyConstant_proAct.comp_continuous continuous_snd)).comp
          (fun b => b.2 b.1)).continuous
  · simp only [← ProPath.of_trans, proAct_of, act_trans]
@[simp] theorem proAct_symm [Finite (F y)] (p : ProPath x y) :
    T.proAct p.symm = (T.proAct p).symm :=
  Equiv.ext fun a => (T.proAct p).injective (by rw [← proAct_trans]; simp)
end PathAction
namespace ProPath
theorem eq_refl_of_forall_proAct (p : ProPath x x)
    (h : ∀ (A : Type u) [Finite A] (T : PathAction (fun _ : X => A)) (a : A),
      T.proAct p a = a) : p = refl x := by
  by_contra hne
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (X := ProPath x x)) (show 1 ∈ ({p} : Set _)ᶜ from Ne.symm hne)
  let A := ProPath x x ⧸ N.toSubgroup
  let q : ProPath x x →* A := QuotientGroup.mk' _
  have : Finite A := by unfold A; infer_instance
  have : DiscreteTopology A := by unfold A; infer_instance
  let T := PathAction.ofLoops ((MulAction.toPermHom A A).comp (q.comp (ofLoop x)))
  have hq (r : ProPath x x) : T.proAct r 1 = q r := by
    induction r using induction with
    | closed => exact isClosed_eq (T.lc 1).continuous QuotientGroup.continuous_mk
    | of l =>
      rw [PathAction.proAct_of, PathAction.ofLoops_loop]
      exact mul_one (q (of l))
  exact hN ((QuotientGroup.eq_one_iff _).mp ((hq p).symm.trans (h A T 1))) rfl
theorem ext {p q : ProPath x y}
    (h : ∀ (A : Type u) [Finite A] (T : PathAction (fun _ : X => A)) (a : A),
      T.proAct p a = T.proAct q a) : p = q := by
  apply (trans_right_cancel_iff _ _ q.symm).mp
  rw [trans_symm]
  exact eq_refl_of_forall_proAct _ fun A _ T a => by
    rw [PathAction.proAct_trans, h A, ← PathAction.proAct_trans, trans_symm,
      PathAction.proAct_refl]
    rfl
theorem exists_of_eq {A : Type*} {g : ProPath x y → A}
    (hg : IsLocallyConstant g) (p : ProPath x y) :
    ∃ q, g (of q) = g p :=
  denseRange_of.exists_mem_open (hg {g p}) ⟨p, show g p = g p from rfl⟩
universe v
theorem continuous_of_lc {D : Type*} [TopologicalSpace D]
    [CompactSpace X] {f : D → X}
    (h : ∀ x y : X, (∀ (A : Type v) (g : X → A),
      IsLocallyConstant g → IsLocallyConstant (g ∘ f) → g x = g y) → x = y) :
    Continuous f := by
  let ι := Σ A : Type v, {g : X → A // IsLocallyConstant g ∧ IsLocallyConstant (g ∘ f)}
  let (i : ι) : TopologicalSpace i.1 := ⊥
  have (i : ι) : DiscreteTopology i.1 := ⟨rfl⟩
  let G (x : X) (i : ι) : i.1 := i.2.val x
  have hc : Continuous G := continuous_pi fun i => i.2.property.1.continuous
  have hi : Injective G :=
    fun x y e => h x y fun A g h₁ h₂ => congrFun e ⟨A,g,h₁,h₂⟩
  exact (hc.isClosedEmbedding hi).isEmbedding.continuous_iff.mpr
    (continuous_pi fun i => i.2.property.2.continuous)
theorem continuous_iff {D : Type*} [TopologicalSpace D] {f : D → ProPath x y} :
    Continuous f ↔
      ∀ (A : Type u) [Finite A] (T : PathAction (fun _ : X => A)) (a : A),
        IsLocallyConstant (fun d => T.proAct (f d) a) :=
  ⟨fun hf _ _ T a => (T.lc a).comp_continuous hf,
   fun h => continuous_of_lc fun _ _ he => ext fun A _ T a =>
     he A _ (T.lc a) (h A T a)⟩
end ProPath
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.Covering ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Set Function Topology
namespace πpath
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x y : X}
theorem map_congr (p : πpath x y) {f g : C(X,Y)} (h : ∀ a, f a = g a) :
    p.map f = (p.map g).cast (h x) (h y) := by
  have := ContinuousMap.ext h
  subst f
  simp
end πpath
public abbrev Pfiber {E X : Type*} (f : E → X) (x : X) := ↥(f ⁻¹' {x})
namespace PathAction
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {x y z : X}
  {F : X → Type*} {G : X → Type*} {H : X → Type*} (T : PathAction F) (S : PathAction G)
public def Map (g : ∀ x, F x → G x) : Prop :=
  ∀ ⦃x y⦄ (p : πpath x y) (a : F x), S.act p (g x a) = g y (T.act p a)
public structure Iso where
  e (x : X) : F x ≃ G x
  commutes {x y : X} (p : πpath x y) (a : F x) : S.act p (e x a) = e y (T.act p a)
theorem _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.Iso.ext.{_w0,_w1,_w2} : ∀ {X : Type _w0} {inst : TopologicalSpace.{_w0} X} {F : X → Type _w1} {G : X → Type _w2} {T : OAI.NumberTheory.Transcendence.Curves.PathAction.{_w0, _w1} F} {S : OAI.NumberTheory.Transcendence.Curves.PathAction.{_w0, _w2} G} {x y : OAI.NumberTheory.Transcendence.Curves.PathAction.Iso.{_w0, _w1, _w2} T S}, Eq.{max (max (_w0 + 1) (_w1 + 1)) (_w2 + 1)} (OAI.NumberTheory.Transcendence.Curves.PathAction.Iso.e.{_w0, _w1, _w2} x) (OAI.NumberTheory.Transcendence.Curves.PathAction.Iso.e.{_w0, _w1, _w2} y) → Eq.{max (max (_w0 + 1) (_w1 + 1)) (_w2 + 1)} x y := by intros; rename_i _x _y _h1; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.Iso.ext_iff.{_w0,_w1,_w2} : ∀ {X : Type _w0} {inst : TopologicalSpace.{_w0} X} {F : X → Type _w1} {G : X → Type _w2} {T : OAI.NumberTheory.Transcendence.Curves.PathAction.{_w0, _w1} F} {S : OAI.NumberTheory.Transcendence.Curves.PathAction.{_w0, _w2} G} {x y : OAI.NumberTheory.Transcendence.Curves.PathAction.Iso.{_w0, _w1, _w2} T S}, Eq.{max (max (_w0 + 1) (_w1 + 1)) (_w2 + 1)} x y ↔ Eq.{max (max (_w0 + 1) (_w1 + 1)) (_w2 + 1)} (OAI.NumberTheory.Transcendence.Curves.PathAction.Iso.e.{_w0, _w1, _w2} x) (OAI.NumberTheory.Transcendence.Curves.PathAction.Iso.e.{_w0, _w1, _w2} y) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.Iso.ext; exact _h⟩
namespace Iso
variable {T S} {R : PathAction H}
public def refl (T : PathAction F) : Iso T T where
  e _ := .refl _
  commutes _ _ := rfl
public def symm (i : Iso T S) : Iso S T where
  e x := (i.e x).symm
  commutes {x y} p a := (i.e y).injective (by rw [← i.commutes]; simp)
public def trans (i : Iso T S) (j : Iso S R) : Iso T R where
  e x := (i.e x).trans (j.e x)
  commutes p a := (j.commutes p _).trans (congrArg _ (i.commutes p a))
@[simp] theorem symm_e (i : Iso T S) (x) : i.symm.e x = (i.e x).symm := rfl
@[simp] theorem trans_e (i : Iso T S) (j : Iso S R) (x) :
    (i.trans j).e x = (i.e x).trans (j.e x) := rfl
end Iso
public def rename (e : ∀ x, F x ≃ G x) : PathAction G where
  act {x y} p := (e x).symm.trans ((T.act p).trans (e y))
  act_trans := by simp
public def renameIso (e : ∀ x, F x ≃ G x) : Iso T (T.rename e) where
  e := e
  commutes p a := by simp [rename]
public def pull (f : C(Y,X)) : PathAction (fun y => F (f y)) where
  act p := T.act (p.map f)
  act_trans := by simp
section
variable [PathConnectedSpace X]
theorem map_of_loops (k : F x → G x)
    (hk : ∀ (p : πpath x x) a, S.act p (k a) = k (T.act p a)) :
    ∃! f, Map T S f ∧ f x = k := by
  let p (y : X) := ProPath.route (PathConnectedSpace.joined x y)
  let f y a := S.act (p y) (k (T.act (p y).symm a))
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro y z q a
    apply (S.act (p z).symm).injective
    unfold f
    rw [← act_trans, ← act_trans, hk]
    simp
  · simp [f, p]
  · rintro g ⟨hg,h⟩
    funext y a
    unfold f
    rw [← h, hg]
    simp
public def isoOfLoops (e : F x ≃ G x)
    (he : ∀ (p : πpath x x) a, S.act p (e a) = e (T.act p a)) :
    {i : Iso T S // i.e x = e} :=
  let f := (map_of_loops T S e he).exists.choose
  have hf : Map T S f ∧ f x = e := (map_of_loops T S e he).exists.choose_spec
  have hb y : Bijective (f y) := by
    let p := ProPath.route (PathConnectedSpace.joined x y)
    have : f y = S.act p ∘ e ∘ T.act p.symm := by
      funext a; rw [Function.comp_apply, Function.comp_apply, ← hf.2, hf.1]; simp
    rw [this]
    exact (S.act p).bijective.comp (e.bijective.comp (T.act p.symm).bijective)
  ⟨⟨fun y => Equiv.ofBijective _ (hb y), fun p a => hf.1 p a⟩, Equiv.ext (congrFun hf.2)⟩
end
end PathAction
namespace Covering
variable {E D X Y : Type*}
  [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace Y]
  {p : E → X} (hp : IsCoveringMap p) {x y : X}
public def action : PathAction (Pfiber p) :=
  PathAction.ofFunctor hp.monodromyFunctor
@[simp] theorem act (γ : πpath x y) (a : Pfiber p x) :
    (action hp).act γ a = hp.monodromy γ a := rfl
theorem monodromy_eq_iff (γ : πpath x y) (a : Pfiber p x) (b : Pfiber p y) :
    hp.monodromy γ a = b ↔
      ∃ Γ : πpath a.val b.val,
        Γ.map ⟨p,hp.continuous⟩ = γ.cast a.property b.property := by
  refine ⟨?_, fun ⟨Γ,h⟩ => hp.monodromy_eq_of_map_eq Γ h⟩
  rintro rfl
  exact ⟨_, hp.map_liftPathQuotient ..⟩
theorem monodromy_lift (f : C(Y,X)) (g : Y → E) (hc : Continuous g)
    (h : ∀ y, p (g y) = f y) {u v : Y} (γ : πpath u v) :
    hp.monodromy (γ.map f) ⟨g u,h u⟩ = ⟨g v,h v⟩ := by
  exact hp.monodromy_eq_of_map_eq (γ.map ⟨g,hc⟩)
    (Path.Homotopic.Quotient.map_comp.symm.trans (πpath.map_congr _ h))
theorem continuous_lift_iff [LocallyPathConnectedSpace Y]
    (f : C(Y,X)) (g : Y → E) (h : ∀ y, p (g y) = f y) :
    Continuous g ↔ ∀ ⦃u v : Y⦄ (γ : πpath u v),
      hp.monodromy (γ.map f) ⟨g u,h u⟩ = ⟨g v,h v⟩ := by
  refine ⟨fun hc _ _ => monodromy_lift hp f g hc h, fun hg =>
    continuous_iff_continuousAt.mpr fun u => ?_⟩
  obtain ⟨e,hu,rfl⟩ := hp.isLocalHomeomorph (g u)
  obtain ⟨s,⟨hs,hc⟩,hsub⟩ := (LocallyPathConnectedSpace.path_connected_basis u).mem_iff.mp
    ((e.open_target.preimage f.continuous).mem_nhds (show f u ∈ _ from h u ▸ e.map_source hu))
  have : PathConnectedSpace s := isPathConnected_iff_pathConnectedSpace.mp hc
  let i : C(s,Y) := ⟨_,continuous_subtype_val⟩
  let a : s := ⟨u,mem_of_mem_nhds hs⟩
  let k := e.symm ∘ f
  have hk : ContinuousOn k s := e.continuousOn_symm.comp f.continuous.continuousOn hsub
  have hk' (v : s) : e (k v) = (f.comp i) v := e.right_inv (hsub v.property)
  have he : (⟨k a,hk' a⟩ : Pfiber e ((f.comp i) a)) = ⟨g a,h a⟩ := by
    exact Subtype.ext (show e.symm (f u) = g u by rw [← h, e.left_inv hu])
  refine (hk.congr ?_).continuousAt hs
  intro v hv
  let γ := ProPath.route (PathConnectedSpace.joined a ⟨v,hv⟩)
  have hl := monodromy_lift hp _ _ hk.domRestrict hk' γ
  erw [he, Path.Homotopic.Quotient.map_comp] at hl
  exact congrArg Subtype.val ((hg (γ.map i)).symm.trans hl)
theorem locallyPath_of_localHomeomorph [LocallyPathConnectedSpace X]
    (hl : IsLocalHomeomorph p) : LocallyPathConnectedSpace E := by
  refine ⟨fun a => ⟨fun s => ⟨fun hs => ?_,
    fun ⟨_,⟨ht,_⟩,h⟩ => Filter.mem_of_superset ht h⟩⟩⟩
  obtain ⟨e,ha,rfl⟩ := hl a
  have hmap := e.symm.map_nhds_eq (e.map_source ha)
  rw [e.left_inv ha] at hmap
  rw [← hmap, Filter.mem_map] at hs
  obtain ⟨t,⟨ht,hc⟩,hsub⟩ := (LocallyPathConnectedSpace.path_connected_basis _).mem_iff.mp
    (Filter.inter_mem hs (e.open_target.mem_nhds (e.map_source ha)))
  refine ⟨e.symm '' t, ⟨?_, hc.image' (e.continuousOn_symm.mono (subset_inter_iff.mp hsub).2)⟩,
    image_subset_iff.mpr (subset_inter_iff.mp hsub).1⟩
  rw [← hmap]
  exact Filter.image_mem_map ht
include hp in
theorem locallyPath [LocallyPathConnectedSpace X] : LocallyPathConnectedSpace E :=
  locallyPath_of_localHomeomorph hp.isLocalHomeomorph
section
variable {q : D → Y} (hq : IsCoveringMap q)
public def fiberMap {f : X → Y} {g : E → D} (h : ∀ a, q (g a) = f (p a))
    (x : X) (a : Pfiber p x) : Pfiber q (f x) :=
  ⟨g a, (h _).trans (congrArg f a.property)⟩
theorem monodromy_natural (f : C(X,Y)) {g : E → D} (hc : Continuous g)
    (h : ∀ a, q (g a) = f (p a))
    (γ : πpath x y) (a : Pfiber p x) :
    hq.monodromy (γ.map f) (fiberMap h x a) =
      fiberMap h y (hp.monodromy γ a) := by
  let Γ := hp.liftPathQuotient γ a
  apply hq.monodromy_eq_of_map_eq (Γ.map ⟨g,hc⟩)
  erw [← Path.Homotopic.Quotient.map_comp, πpath.map_congr Γ
    (f := (ContinuousMap.mk q hq.continuous).comp ⟨g,hc⟩)
    (g := f.comp ⟨p,hp.continuous⟩) h, Path.Homotopic.Quotient.map_comp,
    hp.map_liftPathQuotient γ a]
  erw [Path.Homotopic.Quotient.map_cast, Path.Homotopic.Quotient.cast_cast]
  rfl
theorem map_fiberMap (f : C(X,Y)) {g : E → D} (hc : Continuous g)
    (h : ∀ a, q (g a) = f (p a)) :
    (action hp).Map ((action hq).pull f) (fiberMap h) :=
  fun _ _ => monodromy_natural hp hq f hc h
public def total {f : X → Y} (g : ∀ x, Pfiber p x → Pfiber q (f x)) (a : E) : D :=
  g (p a) ⟨a,rfl⟩
omit [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace Y] in
theorem total_proj {f : X → Y} (g : ∀ x, Pfiber p x → Pfiber q (f x))
    (a : E) : q (total g a) = f (p a) :=
  (g (p a) ⟨a,rfl⟩).property
omit [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace Y] in
theorem total_apply {f : X → Y} (g : ∀ x, Pfiber p x → Pfiber q (f x))
    (a : Pfiber p x) : total g a = (g x a).val := by
  obtain ⟨a,ha⟩ := a
  change p a = x at ha
  subst x
  rfl
theorem continuous_total [LocallyPathConnectedSpace X]
    (f : C(X,Y)) (g : ∀ x, Pfiber p x → Pfiber q (f x))
    (h : (action hp).Map ((action hq).pull f) g) :
    Continuous (total g) := by
  have := locallyPath hp
  refine (continuous_lift_iff hq (f.comp ⟨p,hp.continuous⟩) _ (total_proj g)).mpr
    (fun {a b} Γ => ?_)
  rw [Path.Homotopic.Quotient.map_comp]
  exact (h _ ⟨a,rfl⟩).trans (congrArg _ (hp.monodromy_map Γ))
end
section
variable {q : D → X} (hq : IsCoveringMap q)
public def fiberOver {g : E → D} (h : ∀ a, q (g a) = p a)
    (x : X) : Pfiber p x → Pfiber q x :=
  fiberMap (f := id) h x
theorem map_fiberOver {g : E → D} (hc : Continuous g)
    (h : ∀ a, q (g a) = p a) :
    (action hp).Map (action hq) (fiberOver h) := by
  intro x y γ a
  have := monodromy_natural hp hq (.id X) hc h γ a
  rw [πpath.map_id] at this
  exact this
public def isoFiberOver (g : E ≃ₜ D) (h : ∀ a, q (g a) = p a) :
    (action hp).Iso (action hq) where
  e x := g.toEquiv.subtypeEquiv (fun a => by simp [h])
  commutes γ a := map_fiberOver hp hq g.continuous h γ a
variable [LocallyPathConnectedSpace X]
theorem exists_continuous (g : ∀ x, Pfiber p x → Pfiber q x)
    (h : (action hp).Map (action hq) g) :
    ∃ f : E → D, Continuous f ∧ (∀ a, q (f a) = p a) ∧
      ∀ x (a : Pfiber p x), f a = (g x a).val := by
  refine ⟨total (f := id) g, continuous_total hp hq (.id X) g ?_,
    total_proj (f := id) g, fun _ => total_apply (f := id) g⟩
  intro x y γ a
  change (action hq).act (γ.map (.id X)) _ = _
  rw [πpath.map_id]
  exact h γ a
theorem exists_homeo (i : (action hp).Iso (action hq)) :
    ∃ f : E ≃ₜ D, (∀ a, q (f a) = p a) ∧
      ∀ x (a : Pfiber p x), f a = (i.e x a).val := by
  obtain ⟨f,cf,hf,ef⟩ := exists_continuous hp hq (fun x => i.e x) (fun _ _ => i.commutes)
  obtain ⟨g,cg,_,eg⟩ := exists_continuous hq hp (fun x => i.symm.e x)
    (fun _ _ => i.symm.commutes)
  refine ⟨⟨⟨f,g,?_,?_⟩,cf,cg⟩,hf,ef⟩
  · intro a
    rw [show f a = _ from ef (p a) ⟨a,rfl⟩, eg]
    simp
  · intro b
    rw [show g b = _ from eg (q b) ⟨b,rfl⟩, ef]
    simp
theorem exists_continuous_loops [PathConnectedSpace X]
    (k : Pfiber p x → Pfiber q x)
    (hk : ∀ (γ : πpath x x) a, hq.monodromy γ (k a) = k (hp.monodromy γ a)) :
    ∃ f : E → D, Continuous f ∧ (∀ a, q (f a) = p a) ∧
      ∀ a : Pfiber p x, f a = (k a).val := by
  obtain ⟨g,⟨hg,rfl⟩,_⟩ := PathAction.map_of_loops (action hp) (action hq) k hk
  obtain ⟨f, cf, hf, ef⟩ := exists_continuous hp hq g hg
  exact ⟨f, cf, hf, ef x⟩
theorem exists_homeo_loops [PathConnectedSpace X]
    (e : Pfiber p x ≃ Pfiber q x)
    (he : ∀ (γ : πpath x x) a, hq.monodromy γ (e a) = e (hp.monodromy γ a)) :
    ∃ f : E ≃ₜ D, (∀ a, q (f a) = p a) ∧ ∀ a : Pfiber p x, f a = (e a).val := by
  obtain ⟨i,rfl⟩ := PathAction.isoOfLoops (action hp) (action hq) e he
  obtain ⟨f,hf,ef⟩ := exists_homeo hp hq i
  exact ⟨f,hf,ef x⟩
end
theorem exists_monodromy_eq (a : Pfiber p x) (b : Pfiber p y) :
    (∃ γ, hp.monodromy γ a = b) ↔ Joined a.val b.val := by
  simp only [monodromy_eq_iff]
  constructor
  · rintro ⟨γ,Γ,_⟩
    exact ProPath.joined_path Γ
  · intro h
    let Γ := ProPath.route h
    refine ⟨(Γ.map ⟨p,hp.continuous⟩).cast a.property.symm b.property.symm, Γ, ?_⟩
    erw [Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl]
theorem connected_iff [LocallyPathConnectedSpace X] :
    ConnectedSpace E ↔ (∃ x, Nonempty (Pfiber p x)) ∧
      ∀ (x y : X) (a : Pfiber p x) (b : Pfiber p y), ∃ γ, hp.monodromy γ a = b := by
  have := locallyPath hp
  simp only [exists_monodromy_eq]
  constructor
  · intro h
    have : PathConnectedSpace E := .of_locallyPathConnectedSpace
    obtain ⟨a⟩ := h.toNonempty
    exact ⟨⟨_, ⟨⟨a,rfl⟩⟩⟩, fun _ _ _ _ => PathConnectedSpace.joined _ _⟩
  · rintro ⟨⟨x,⟨a⟩⟩,h⟩
    have : PathConnectedSpace E := ⟨⟨a⟩, fun b c => h _ _ ⟨b,rfl⟩ ⟨c,rfl⟩⟩
    infer_instance
end Covering
universe u
variable {E D X Y : Type u}
  [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace Y]
  {x y : X}
namespace PathAction
variable {F : X → Type u} {G : Y → Type u}
  {T : PathAction F} {S : PathAction G}
theorem Map.proAct_pull {f : C(X,Y)} {g : ∀ x, F x → G (f x)}
    (h : T.Map (S.pull f) g) [Finite (F x)] [Finite (G (f x))]
    (p : ProPath x y) (a : F x) :
    S.proAct (p.map f) (g x a) = g y (T.proAct p a) := by
  induction p using ProPath.induction
  · let : TopologicalSpace (G (f y)) := ⊥
    have : DiscreteTopology (G (f y)) := ⟨rfl⟩
    exact isClosed_eq ((S.lc _).continuous.comp (ProPath.continuous_map f))
      ((T.lc a).comp (g y)).continuous
  · rw [ProPath.map_of, proAct_of, proAct_of]
    exact h _ _
variable {H : X → Type u} {R : PathAction H} [Finite (F x)] [Finite (H x)]
theorem Map.proAct {g : ∀ x, F x → H x} (h : T.Map R g)
    (p : ProPath x y) (a : F x) :
    R.proAct p (g x a) = g y (T.proAct p a) := by
  induction p using ProPath.induction
  · let : TopologicalSpace (H y) := ⊥
    have : DiscreteTopology (H y) := ⟨rfl⟩
    exact isClosed_eq (R.lc _).continuous ((T.lc a).comp (g y)).continuous
  · rw [proAct_of, proAct_of]
    exact h _ _
theorem Iso.proAct (i : Iso T R) (p : ProPath x y) (a : F x) :
    R.proAct p (i.e x a) = i.e y (T.proAct p a) :=
  Map.proAct (g := fun x => i.e x) (fun _ _ => i.commutes) p a
end PathAction
namespace Covering
variable {p : E → X} (hp : IsCoveringMap p)
theorem proAct_eq_iff [Finite (Pfiber p x)] (γ : ProPath x y)
    (a : Pfiber p x) (b : Pfiber p y) :
    (action hp).proAct γ a = b ↔
      ∃ Γ : ProPath a.val b.val,
        Γ.map ⟨p,hp.continuous⟩ = γ.cast a.property b.property := by
  constructor
  · induction γ using ProPath.induction
    · erw [show {γ | (action hp).proAct γ a = b → _} =
          {γ | (action hp).proAct γ a ≠ b} ∪
          {γ | γ.cast a.property b.property ∈
            Set.range (ProPath.map ⟨p,hp.continuous⟩)} from
            Set.ext fun _ => imp_iff_not_or]
      exact ((action hp).lc a {b}).isClosed_compl.union
        ((isCompact_range (ProPath.continuous_map _)).isClosed.preimage (ProPath.continuous_cast _ _))
    · intro h
      rw [PathAction.proAct_of, act, monodromy_eq_iff] at h
      obtain ⟨Γ,h⟩ := h
      refine ⟨.of Γ, ?_⟩
      rw [ProPath.map_of, h]
      erw [ProPath.of_cast]
  · rintro ⟨Γ,h⟩
    have hγ : γ = (Γ.map ⟨p,hp.continuous⟩).cast a.property.symm b.property.symm := by
      rw [h]
      erw [ProPath.cast_cast, ProPath.cast_rfl]
    suffices hLift : ∀ Δ : ProPath a.val b.val,
        (action hp).proAct ((Δ.map ⟨p, hp.continuous⟩).cast a.property.symm b.property.symm) a = b by
      rw [hγ]
      exact hLift Γ
    clear h hγ Γ γ
    intro Γ
    induction Γ using ProPath.induction
    · exact (((action hp).lc a).comp_continuous
        ((ProPath.continuous_cast a.property.symm b.property.symm).comp
          (ProPath.continuous_map (x := a.val) (y := b.val) ⟨p, hp.continuous⟩))).isClosed_fiber b
    · rw [ProPath.map_of, ← ProPath.of_cast, PathAction.proAct_of, act, monodromy_eq_iff]
      rename_i Γ
      refine ⟨Γ, ?_⟩
      erw [Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl]
section
variable {F : E → Type u} (T : PathAction F)
public abbrev IndFiber (p : E → X) (F : E → Type u) (x : X) := Σ a : Pfiber p x, F a
public def indMap (γ : πpath x y) (b : IndFiber p F x) : IndFiber p F y :=
  ⟨hp.monodromy γ b.1, T.act (hp.liftPathQuotient γ b.1) b.2⟩
theorem indMap_eq {γ : πpath x y} {a : Pfiber p x} {b : Pfiber p y}
    (Γ : πpath a.val b.val)
    (h : Γ.map ⟨p,hp.continuous⟩ = γ.cast a.property b.property)
    (i : F a) : indMap hp T γ ⟨a,i⟩ = ⟨b,T.act Γ i⟩ := by
  have := hp.monodromy_eq_of_map_eq Γ h
  subst b
  have h' : Γ = hp.liftPathQuotient γ a :=
    hp.injective_path_homotopic_map _ _ (h.trans (hp.map_liftPathQuotient ..).symm)
  subst Γ
  rfl
@[simp] theorem indMap_refl (b : IndFiber p F x) :
    indMap hp T (.refl x) b = b := by
  obtain ⟨⟨a,h⟩,i⟩ := b
  change p a = x at h
  subst x
  simpa using indMap_eq hp T (a := ⟨a,rfl⟩) (b := ⟨a,rfl⟩)
    (γ := .refl _) (.refl a) rfl i
theorem indMap_trans {z : X} (γ : πpath x y) (δ : πpath y z) (b : IndFiber p F x) :
    indMap hp T (γ.trans δ) b = indMap hp T δ (indMap hp T γ b) := by
  obtain ⟨a,i⟩ := b
  rw [indMap_eq hp T
    ((hp.liftPathQuotient γ a).trans (hp.liftPathQuotient δ (hp.monodromy γ a))) _ i,
    T.act_trans]
  · rfl
  · rw [πpath.map_trans, hp.map_liftPathQuotient, hp.map_liftPathQuotient]
    erw [← πpath.cast_trans]
public def induced : PathAction (IndFiber p F) where
  act γ :=
    { toFun := indMap hp T γ
      invFun := indMap hp T γ.symm
      left_inv _ := by simp [← indMap_trans]
      right_inv _ := by simp [← indMap_trans] }
  act_trans := indMap_trans hp T
theorem map_induced : T.Map ((induced hp T).pull ⟨p,hp.continuous⟩)
    (fun a i => ⟨⟨a,rfl⟩,i⟩) :=
  fun a b γ => indMap_eq hp T (γ := γ.map ⟨p,hp.continuous⟩) (a := ⟨a,rfl⟩) (b := ⟨b,rfl⟩) γ (by simp)
theorem proAct_induced {a b : E} [Finite (Pfiber p (p a))] [∀ a, Finite (F a)]
    (Γ : ProPath a b) (i : F a) :
    (induced hp T).proAct (Γ.map ⟨p,hp.continuous⟩) ⟨⟨a,rfl⟩,i⟩ =
      ⟨⟨b,rfl⟩,T.proAct Γ i⟩ :=
  (map_induced hp T).proAct_pull _ _
end
theorem proMap_injective (a b : E) [Finite (Pfiber p (p a))] :
    Injective (ProPath.map ⟨p,hp.continuous⟩ : ProPath a b → _) := by
  intro γ δ h
  apply ProPath.ext
  intro A hA T i
  have e := proAct_induced hp T γ i
  rw [h, proAct_induced] at e
  exact congrArg (fun b : IndFiber p (fun _ => A) (p b) => b.2) e.symm
theorem proAct_eq_iff_unique [Finite (Pfiber p x)] (γ : ProPath x y)
    (a : Pfiber p x) (b : Pfiber p y) :
    (action hp).proAct γ a = b ↔
      ∃! Γ : ProPath a.val b.val,
        Γ.map ⟨p,hp.continuous⟩ = γ.cast a.property b.property := by
  have : Finite (Pfiber p (p a)) := by rw [show p a = x from a.property]; infer_instance
  rw [proAct_eq_iff]
  exact ⟨fun ⟨Γ,h⟩ => ⟨Γ,h, fun _ h' => proMap_injective hp _ _ (h'.trans h.symm)⟩,
    ExistsUnique.exists⟩
include hp in
theorem t2Space [T2Space X] : T2Space E := by
  constructor
  intro a b h
  by_cases he : p a = p b
  · exact hp.isSeparatedMap a b he h
  obtain ⟨s, t, hs, ht, ha, hb, hd⟩ := t2_separation he
  exact ⟨_, _, hs.preimage hp.continuous, ht.preimage hp.continuous, ha, hb, hd.preimage _⟩
end Covering
public structure FinCovering (p : E → X) : Prop where
  covering : IsCoveringMap p
  finite_fiber (x : X) : (p ⁻¹' {x}).Finite
namespace FinCovering
open TopologicalSpace
variable {p : E → X} (h : FinCovering p)
include h
theorem finite (x : X) : Finite (Pfiber p x) := h.finite_fiber _
theorem proper : IsProperMap p := by
  have hl (x : X) : ∃ s : Opens X, x ∈ s ∧ IsClosedMap ((s : Set X).restrictPreimage p) := by
    have : Finite (p ⁻¹' {x}) := h.finite x
    obtain ⟨_,s,hx,ho,_,e,he⟩ := h.covering x
    refine ⟨⟨s,ho⟩,hx, ?_⟩
    have hh : s.restrictPreimage p = Prod.fst ∘ e := funext fun a => Subtype.ext (he a).symm
    exact hh ▸ isClosedMap_fst_of_compactSpace.comp e.isClosedMap
  choose s hs hc using hl
  have hu : IsOpenCover s := .mk (top_unique fun x _ => le_iSup s x (hs x))
  exact isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨h.covering.continuous, hu.isClosedMap_iff_restrictPreimage.mpr hc,
     fun x => (h.finite_fiber x).isCompact⟩
omit h in
theorem of_proper [T2Space E] (hp : IsProperMap p) (hl : IsLocalHomeomorph p) :
    FinCovering p := by
  have he (a) : ∃ e : OpenPartialHomeomorph E X, a ∈ e.source ∧ (e : E → X) = p := by
    obtain ⟨e,ha,h⟩ := hl a
    exact ⟨e,ha,h.symm⟩
  have hf x : (p ⁻¹' {x}).Finite :=
    (hp.isCompact_preimage isCompact_singleton).finite
      (.of_openPartialHomeomorph p Subset.rfl (fun a _ => he a))
  exact ⟨fun x => hp.isClosedMap.isEvenlyCovered_of_openPartialHomeomorph (hf x)
    (fun a _ => he a), hf⟩
theorem comp [T2Space X] {q : D → E} (k : FinCovering q) :
    FinCovering (p ∘ q) :=
  have := Covering.t2Space h.covering
  have := Covering.t2Space k.covering
  of_proper (h.proper.comp k.proper) (h.covering.isLocalHomeomorph.comp k.covering.isLocalHomeomorph)
theorem of_comp [T2Space X] {q : D → E} (hc : Continuous q) (k : FinCovering (p ∘ q)) :
    FinCovering q :=
  have := Covering.t2Space h.covering
  have := Covering.t2Space k.covering
  of_proper (isProperMap_of_comp_of_t2 hc h.covering.continuous k.proper)
    (k.covering.isLocalHomeomorph.of_comp h.covering.isLocalHomeomorph hc)
omit h in
theorem subtype [T2Space X] {s : Set X} (hs : IsClopen s) :
    FinCovering (Subtype.val : s → X) :=
  of_proper hs.isClosed.isClosedEmbedding_subtypeVal.isProperMap
    hs.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph
theorem restrictPreimage (s : Set X) : FinCovering (s.restrictPreimage p) where
  covering := h.covering.restrictPreimage s
  finite_fiber x := ((h.finite_fiber x).preimage Subtype.val_injective.injOn).subset
    (fun _ h => congrArg Subtype.val h)
end FinCovering
namespace Covering
variable {p : E → X} (hp : IsCoveringMap p)
section
variable (A : Type*) [TopologicalSpace A] [DiscreteTopology A]
theorem covering_fst : IsCoveringMap (Prod.fst : X × A → X) := by
  intro x
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := A)
  let e : ((Prod.fst : X × A → X) ⁻¹' univ) ≃ₜ ↥(univ : Set X) × A :=
    { toFun := fun a => (⟨a.val.1,trivial⟩,a.val.2)
      invFun := fun a => ⟨(a.1,a.2),trivial⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  exact ⟨inferInstance,univ,trivial,isOpen_univ,isOpen_univ,e,fun _ => rfl⟩
theorem monodromy_fst (γ : πpath x y) (a : A) :
    (covering_fst A).monodromy γ ⟨(x,a),rfl⟩ = ⟨(y,a),rfl⟩ := by
  simpa using monodromy_lift (covering_fst A) (.id X) (·,a) (by fun_prop) (fun _ => rfl) γ
end
theorem trivial_of_monodromy [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (x : X) (h : ∀ (γ : πpath x x) (a : Pfiber p x), hp.monodromy γ a = a) :
    ∃ e : E ≃ₜ (X × Pfiber p x), ∀ a, (e a).1 = p a := by
  have := (hp x).discreteTopology_fiber
  let e : Pfiber p x ≃ Pfiber (Prod.fst : X × Pfiber p x → X) x :=
    { toFun := fun a => ⟨(x,a),rfl⟩
      invFun := fun a => a.val.2
      left_inv _ := rfl
      right_inv a := Subtype.ext (Prod.ext a.property.symm rfl) }
  obtain ⟨f,hf,_⟩ := exists_homeo_loops hp (covering_fst _) e (fun γ a => by
    rw [h]
    exact monodromy_fst _ γ a)
  exact ⟨f,hf⟩
include hp in
theorem trivial_of_simplyConnected [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (x : X) : ∃ e : E ≃ₜ (X × Pfiber p x), ∀ a, (e a).1 = p a :=
  trivial_of_monodromy hp x (fun γ a => by
    rw [Subsingleton.elim γ (.refl x), hp.monodromy_refl]; rfl)
end Covering
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Fields.Core ===
section
section
noncomputable section
universe u v w
open Set Function Cardinal
namespace IntermediateField
variable {F : Type*} {E : Type u} [Field F] [Field E] [Algebra F E]
  {K L M N : IntermediateField F E} {x : E} {s t : Set E}
  {E' : Type*} [Field E'] [Algebra F E']
public def adjoinSet (K : IntermediateField F E) (s : Set E) : IntermediateField F E :=
  (adjoin K s).restrictScalars F
section
variable (K s)
theorem adjoinSet_eq : K.adjoinSet s = K ⊔ adjoin F s := by
  rw [adjoinSet, restrictScalars_adjoin, adjoin_union, adjoin_self]
theorem le_adjoinSet : K ≤ K.adjoinSet s := by rw [adjoinSet_eq]; exact le_sup_left
theorem subset_adjoinSet : s ⊆ K.adjoinSet s := subset_adjoin K s
@[simp] theorem adjoinSet_empty : K.adjoinSet ∅ = K := by simp [adjoinSet_eq]
@[simp] theorem adjoinSet_bot : (⊥ : IntermediateField F E).adjoinSet s = adjoin F s := by
  simp [adjoinSet_eq]
@[simp] theorem adjoinSet_coe (L : IntermediateField F E) :
    K.adjoinSet (L : Set E) = K ⊔ L := by simp [adjoinSet_eq]
theorem map_adjoinSet (f : E →ₐ[F] E') :
    (K.adjoinSet s).map f = (K.map f).adjoinSet (f '' s) := by
  rw [adjoinSet_eq, adjoinSet_eq, map_sup, adjoin_map]
end
theorem adjoinSet_le_iff : K.adjoinSet s ≤ L ↔ K ≤ L ∧ s ⊆ L := by
  rw [adjoinSet_eq, sup_le_iff, adjoin_le_iff]
theorem adjoinSet_mono (h : K ≤ L) (hst : s ⊆ t) : K.adjoinSet s ≤ L.adjoinSet t :=
  adjoinSet_le_iff.mpr ⟨h.trans (le_adjoinSet ..), hst.trans (subset_adjoinSet ..)⟩
theorem adjoinSet_union (K : IntermediateField F E) (s t : Set E) :
    K.adjoinSet (s ∪ t) = (K.adjoinSet s).adjoinSet t := by
  simp only [adjoinSet_eq, adjoin_union, sup_assoc]
section
variable {I J : Type*} {a : I → E} {b : J → E}
variable {F' B : Type*} [Field F'] [Field B] [Algebra F' B] (g : E →+* B) (e : F ≃+* F')
theorem ai_of_ringHom (f : F →+* F')
    (he : ∀ x, g (algebraMap F E x) = algebraMap F' B (f x))
    (h : AlgebraicIndependent F' (g ∘ a)) : AlgebraicIndependent F a := by
  let := f.toAlgebra
  let := ((algebraMap F' B).comp f).toAlgebra
  have : IsScalarTower F F' B := .of_algebraMap_eq fun _ => rfl
  let j : E →ₐ[F] B := { g with commutes' := he }
  exact (h.restrictScalars (algebraMap F F').injective).of_comp j
theorem ai_ringHom_iff
    (he : ∀ x, g (algebraMap F E x) = algebraMap F' B (e x)) :
    AlgebraicIndependent F' (g ∘ a) ↔ AlgebraicIndependent F a := by
  refine ⟨ai_of_ringHom g e.toRingHom he, fun h => ?_⟩
  let := (g.comp (algebraMap F E)).toAlgebra
  let j : E →ₐ[F] B := { g with commutes' := fun _ => rfl }
  apply ai_of_ringHom (RingHom.id B) e.symm.toRingHom _ (h.map' j.injective)
  intro x
  change algebraMap F' B x = g (algebraMap F E (e.symm x))
  rw [he, RingEquiv.apply_symm_apply]
theorem isAlgebraic_ringHom_iff
    (he : ∀ x, g (algebraMap F E x) = algebraMap F' B (e x)) :
    IsAlgebraic F' (g x) ↔ IsAlgebraic F x := by
  have h := ai_ringHom_iff (a := fun _ : Unit => x) g e he
  rw [algebraicIndependent_singleton_iff (), algebraicIndependent_singleton_iff ()] at h
  exact not_iff_not.mp h
theorem ai_bot : AlgebraicIndependent (⊥ : IntermediateField F E) a ↔
    AlgebraicIndependent F a :=
  ai_ringHom_iff (RingHom.id E) (botEquiv F E).symm.toRingEquiv (fun _ => rfl)
theorem ai_map_iff (f : E →ₐ[F] E') :
    AlgebraicIndependent (K.map f) (f ∘ a) ↔ AlgebraicIndependent K a :=
  ai_ringHom_iff f.toRingHom (K.equivMap f).toRingEquiv (fun _ => rfl)
theorem _root_.AlgebraicIndependent.mono_base (h : AlgebraicIndependent L a) (hKL : K ≤ L) :
    AlgebraicIndependent K a :=
  ai_of_ringHom (RingHom.id E) (inclusion hKL).toRingHom (fun _ => rfl) h
theorem ai_sum_comm : AlgebraicIndependent F (Sum.elim a b) ↔
    AlgebraicIndependent F (Sum.elim b a) :=
  algebraicIndependent_equiv' (Equiv.sumComm ..) (by ext (_ | _) <;> rfl)
theorem ai_sum_iff : AlgebraicIndependent F (Sum.elim a b) ↔
    AlgebraicIndependent F a ∧ AlgebraicIndependent (adjoin F (range a)) b := by
  rw [ai_sum_comm, AlgebraicIndependent.sumElim_iff, algebraicIndependent_adjoin_iff]
theorem ai_sum_iff' : AlgebraicIndependent K (Sum.elim a b) ↔
    AlgebraicIndependent K a ∧ AlgebraicIndependent (K.adjoinSet (range a)) b :=
  ai_sum_iff
end
public def acl (K : IntermediateField F E) : IntermediateField F E :=
  (algebraicClosure K E).restrictScalars F
theorem mem_acl : x ∈ K.acl ↔ IsAlgebraic K x :=
  mem_algebraicClosure_iff
theorem le_acl (K : IntermediateField F E) : K ≤ K.acl :=
  fun x hx => (algebraicClosure K E).algebraMap_mem ⟨x, hx⟩
theorem acl_mono (h : K ≤ L) : K.acl ≤ L.acl :=
  algebraicClosure.le_restrictScalars K (extendScalars h) E
theorem _root_.IsAlgebraic.mono_base (hx : IsAlgebraic K x) (h : K ≤ L) : IsAlgebraic L x :=
  mem_acl.mp (acl_mono h (mem_acl.mpr hx))
theorem ai_acl_iff {ι : Type*} {a : ι → E} :
    AlgebraicIndependent K.acl a ↔ AlgebraicIndependent K a :=
  ⟨fun h => h.mono_base K.le_acl, fun h => h.algebraicClosure⟩
@[simp] theorem acl_acl (K : IntermediateField F E) : K.acl.acl = K.acl := by
  ext x
  rw [mem_acl, mem_acl]
  exact not_iff_not.mp (algebraicIndependent_iff_transcendental.symm.trans <|
    ai_acl_iff.trans algebraicIndependent_iff_transcendental)
theorem acl_le_acl : K.acl ≤ L.acl ↔ K ≤ L.acl :=
  ⟨le_trans K.le_acl, fun h => L.acl_acl ▸ acl_mono h⟩
theorem map_mem_acl (f : E →ₐ[F] E') :
    f x ∈ (K.map f).acl ↔ x ∈ K.acl :=
  mem_acl.trans ((isAlgebraic_ringHom_iff f.toRingHom (K.equivMap f).toRingEquiv
    (fun _ => rfl)).trans mem_acl.symm)
theorem map_acl_le (f : E →ₐ[F] E') (K : IntermediateField F E) :
    K.acl.map f ≤ (K.map f).acl :=
  map_le_iff_le_comap.mpr fun _ h => (map_mem_acl f).mpr h
theorem acl_eq_self (K : IntermediateField F E) [IsAlgClosed K] : K.acl = K := by
  refine le_antisymm ?_ K.le_acl
  rw [acl, eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K E)]
  rintro _ ⟨x, rfl⟩
  exact x.2
theorem isAlgebraic_iff_mem [IsAlgClosed K] : IsAlgebraic K x ↔ x ∈ K := by
  rw [← mem_acl, acl_eq_self]
public instance (K : IntermediateField F E) [IsAlgClosed E] : IsAlgClosed K.acl :=
  show IsAlgClosed (algebraicClosure K E) from IsAlgClosure.isAlgClosed K
theorem isAlgClosed_transfer {A B : Type*} [Field A] [Field B] [IsAlgClosed A] (e : A ≃+* B) :
    IsAlgClosed B := by
  constructor
  intro p
  have := (IsAlgClosed.splits (p.map e.symm.toRingHom)).map e.toRingHom
  simpa [Polynomial.map_map] using this
theorem isAlgClosed_map (f : E →ₐ[F] E') (K : IntermediateField F E) [IsAlgClosed K] :
    IsAlgClosed (K.map f) :=
  isAlgClosed_transfer (K.equivMap f).toRingEquiv
theorem map_acl (f : E →ₐ[F] E') (K : IntermediateField F E) [IsAlgClosed E] :
    K.acl.map f = (K.map f).acl := by
  have := isAlgClosed_map f K.acl
  exact le_antisymm (map_acl_le f K)
    ((acl_mono (map_mono f K.le_acl)).trans_eq (acl_eq_self _))
theorem acl_bot : (⊥ : IntermediateField F E).acl = algebraicClosure F E := by
  ext x
  rw [mem_acl, mem_algebraicClosure_iff]
  exact isAlgebraic_ringHom_iff (RingHom.id E) (botEquiv F E).symm.toRingEquiv (fun _ => rfl)
section
variable {ι : Type*} [Nonempty ι] {A : ι → IntermediateField F E} (hA : Directed (· ≤ ·) A)
include hA
theorem mem_directed_iSup : x ∈ iSup A ↔ ∃ i, x ∈ A i := by
  rw [← SetLike.mem_coe, coe_iSup_of_directed hA, mem_iUnion]
  rfl
theorem exists_of_finite_mem {J : Type*} [Finite J] (a : J → E) (h : ∀ j, a j ∈ iSup A) :
    ∃ i, ∀ j, a j ∈ A i := by
  choose f hf using fun j => (mem_directed_iSup hA).mp (h j)
  obtain ⟨i, hi⟩ := hA.finite_le f
  exact ⟨i, fun j => hi j (hf j)⟩
theorem ai_iSup {J : Type*} {a : J → E} :
    AlgebraicIndependent ↥(iSup A) a ↔ ∀ i, AlgebraicIndependent (A i) a := by
  refine ⟨fun h i => h.mono_base (le_iSup ..), fun h => algebraicIndependent_iff.mpr ?_⟩
  intro p hp
  obtain ⟨i, hi⟩ := exists_of_finite_mem hA (fun x : p.coeffs => x.1.1) (fun x => x.1.2)
  let f := (inclusion (le_iSup A i)).toRingHom
  have hm : p ∈ range (MvPolynomial.map f) :=
    MvPolynomial.mem_range_map_iff_coeffs_subset.mpr fun x hx => ⟨⟨x, hi ⟨x, hx⟩⟩, rfl⟩
  obtain ⟨q, rfl⟩ := hm
  rw [(h i).eq_zero_of_aeval_eq_zero q
    ((MvPolynomial.eval₂_map f a (algebraMap _ E) q).symm.trans hp), map_zero]
theorem mem_acl_iSup : x ∈ (iSup A).acl ↔ ∃ i, x ∈ (A i).acl := by
  rw [← not_iff_not, not_exists]
  simp only [mem_acl, ← Transcendental.eq_def, ← algebraicIndependent_iff_transcendental,
    ai_iSup hA]
end
section
variable {ι : Type*} {a : ι → E}
theorem adjoinSet_finite (K : IntermediateField F E) (a : ι → E) :
    K.adjoinSet (range a) = ⨆ t : Finset ι, K.adjoinSet (a '' t) := by
  let f := fun t : Finset ι => K.adjoinSet (a '' t)
  refine le_antisymm (adjoinSet_le_iff.mpr
    ⟨(le_adjoinSet ..).trans (le_iSup f ∅), ?_⟩)
    (iSup_le fun t => adjoinSet_mono le_rfl (image_subset_range ..))
  rintro _ ⟨i, rfl⟩
  exact le_iSup f {i} (subset_adjoinSet _ _ ⟨i, Finset.mem_singleton_self _, rfl⟩)
theorem mem_acl_adjoinSet_range : x ∈ (K.adjoinSet (range a)).acl ↔
    ∃ t : Finset ι, x ∈ (K.adjoinSet (a '' t)).acl := by
  rw [adjoinSet_finite]
  exact mem_acl_iSup (Monotone.directed_le fun _ _ h =>
    adjoinSet_mono le_rfl (image_mono h))
end
open AlgebraicIndependent
public def relDegree (K L : IntermediateField F E) : Cardinal.{u} :=
  Algebra.trdeg K (adjoin K (L : Set E))
variable {I : Type u} {a : I → E}
theorem matroid_indep : (matroid F E).Indep s ↔ AlgebraicIndependent F ((↑) : s → E) :=
  matroid_indep_iff
theorem matroid_closure : (matroid F E).closure s = ((adjoin F s).acl : Set E) := by
  ext
  rw [matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure,
    SetLike.mem_coe, mem_acl, isAlgebraic_adjoin_iff]
theorem matroid_closure' :
    (matroid K E).closure s = ((K.adjoinSet s).acl : Set E) :=
  matroid_closure
theorem mk_le_cRk (h : AlgebraicIndependent F a) (hs : ∀ i, a i ∈ s) :
    #I ≤ (matroid F E).cRk s := by
  rw [mk_congr (Equiv.ofInjective a h.injective)]
  exact (matroid_indep.mpr h.coe_range).cardinalMk_le_cRk_of_subset
    (range_subset_iff.mpr hs)
theorem trdeg_eq_cRk (K : IntermediateField F E) :
    Algebra.trdeg F K = (matroid F E).cRk K := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F K
    rw [← hs.cardinalMk_eq_trdeg]
    exact mk_le_cRk (hs.1.map' K.val.injective) fun i => i.1.2
  · apply Matroid.cRk_le_iff.mpr
    intro s hs
    let a : s → K := fun x => ⟨x, hs.subset x.2⟩
    exact (of_comp (x := a) K.val (matroid_indep.mp hs.indep)).cardinalMk_le_trdeg
theorem trdeg_adjoin_eq_cRk (F : Type*) [Field F] [Algebra F E] (s : Set E) :
    Algebra.trdeg F (adjoin F s) = (matroid F E).cRk s := by
  rw [trdeg_eq_cRk]
  refine le_antisymm ?_ ((matroid F E).cRk_mono (subset_adjoin F s))
  rw [← Matroid.cRk_closure _ s, matroid_closure]
  exact (matroid F E).cRk_mono (le_acl _)
theorem relDegree_eq_cRk (K L : IntermediateField F E) :
    K.relDegree L = (matroid K E).cRk L := by
  rw [relDegree, trdeg_adjoin_eq_cRk]
theorem relDegree_le (h : L ≤ (K ⊔ M).acl) : K.relDegree L ≤ K.relDegree M := by
  rw [relDegree_eq_cRk, relDegree_eq_cRk, ← Matroid.cRk_closure _ (M : Set E),
    matroid_closure', adjoinSet_coe]
  exact (matroid K E).cRk_mono h
theorem relDegree_mono (h : L ≤ M) : K.relDegree L ≤ K.relDegree M :=
  relDegree_le (h.trans (le_sup_right.trans (le_acl _)))
@[simp] theorem relDegree_sup (K L : IntermediateField F E) :
    K.relDegree (K ⊔ L) = K.relDegree L :=
  le_antisymm (relDegree_le (le_acl _)) (relDegree_mono le_sup_right)
@[simp] theorem relDegree_acl (K L : IntermediateField F E) :
    K.relDegree L.acl = K.relDegree L :=
  le_antisymm (relDegree_le (acl_mono le_sup_right)) (relDegree_mono L.le_acl)
theorem relDegree_adjoinSet (K : IntermediateField F E) (s : Set E) :
    K.relDegree (K.adjoinSet s) = Algebra.trdeg K (adjoin K s) := by
  rw [relDegree_eq_cRk, trdeg_eq_cRk]; rfl
theorem relDegree_top (K : IntermediateField F E) :
    K.relDegree ⊤ = Algebra.trdeg K E := by
  rw [relDegree_eq_cRk, ← matroid_cRank_eq, ← Matroid.cRk_ground,
    matroid_e, coe_top]
theorem relDegree_anti (h : K ≤ L.acl) : L.relDegree M ≤ K.relDegree M := by
  rw [relDegree_eq_cRk, relDegree_eq_cRk]
  exact Matroid.cRk_le_iff.mpr fun _ hs =>
    mk_le_cRk ((ai_acl_iff.mpr (matroid_indep.mp hs.indep)).mono_base h)
      (fun i => hs.subset i.2)
@[simp] theorem acl_relDegree (K L : IntermediateField F E) :
    K.acl.relDegree L = K.relDegree L :=
  le_antisymm (relDegree_anti (K.le_acl.trans (le_acl _))) (relDegree_anti le_rfl)
theorem relDegree_eq_zero : K.relDegree L = 0 ↔ L ≤ K.acl := by
  rw [relDegree, trdeg_eq_zero_iff, isAlgebraic_adjoin_iff_isAlgebraic]
  simp only [← mem_acl]
  exact forall₂_congr fun _ _ => .rfl
@[simp] theorem relDegree_self (K : IntermediateField F E) : K.relDegree K = 0 :=
  relDegree_eq_zero.mpr K.le_acl
theorem bot_relDegree (L : IntermediateField F E) :
    relDegree ⊥ L = Algebra.trdeg F L := by
  rw [relDegree_eq_cRk, trdeg_eq_cRk]
  exact le_antisymm
    (Matroid.cRk_le_iff.mpr fun _ hs =>
      mk_le_cRk (ai_bot.mp (matroid_indep.mp hs.indep)) (fun i => hs.subset i.2))
    (Matroid.cRk_le_iff.mpr fun _ hs =>
      mk_le_cRk (ai_bot.mpr (matroid_indep.mp hs.indep)) (fun i => hs.subset i.2))
theorem relDegree_of_le (h : K ≤ L) :
    K.relDegree L = Algebra.trdeg K (extendScalars h) := by
  rw [relDegree_eq_cRk, trdeg_eq_cRk, coe_extendScalars]
private theorem tower_aux (h : K ≤ L) :
    Algebra.trdeg F K + K.relDegree L = Algebra.trdeg F L := by
  haveI : FaithfulSMul K (extendScalars h) := (faithfulSMul_iff_algebraMap_injective K (extendScalars h)).mpr (algebraMap K (extendScalars h)).injective
  rw [relDegree_of_le h, trdeg_add_eq]
  rfl
theorem relDegree_tower (h : K ≤ L) (h' : L ≤ M) :
    K.relDegree L + L.relDegree M = K.relDegree M := by
  rw [relDegree_of_le h, relDegree_of_le (h.trans h')]
  have hr : (extendScalars h).relDegree (extendScalars (h.trans h')) = L.relDegree M := by
    rw [relDegree_eq_cRk, relDegree_eq_cRk, coe_extendScalars]
    rfl
  rw [← hr]
  exact tower_aux (show extendScalars h ≤ extendScalars (h.trans h') from h')
theorem relDegree_add (K L M : IntermediateField F E) :
    K.relDegree L + (K ⊔ L).relDegree M = K.relDegree (L ⊔ M) := by
  have := relDegree_tower (show K ≤ K ⊔ L from le_sup_left)
    (show K ⊔ L ≤ K ⊔ L ⊔ M from le_sup_left)
  rwa [relDegree_sup, relDegree_sup, sup_assoc, relDegree_sup] at this
theorem relDegree_triangle (K L M : IntermediateField F E) :
    K.relDegree (L ⊔ M) ≤ K.relDegree L + L.relDegree M := by
  rw [← relDegree_add]
  exact add_le_add le_rfl (relDegree_anti (le_sup_right.trans (le_acl _)))
theorem relDegree_sup_le (K L M : IntermediateField F E) :
    K.relDegree (L ⊔ M) ≤ K.relDegree L + K.relDegree M := by
  rw [← relDegree_add]
  exact add_le_add le_rfl (relDegree_anti (le_sup_left.trans (le_acl _)))
theorem le_acl_of_relDegree_le (h : K.relDegree (L ⊔ M) ≤ K.relDegree L)
    (fin : K.relDegree L < ℵ₀) : M ≤ (K ⊔ L).acl := by
  rw [← relDegree_add] at h
  rw [← relDegree_eq_zero]
  refine nonpos_iff_eq_zero.mp ((add_le_add_iff_of_lt_aleph0 fin).mp ?_)
  rwa [zero_add, add_comm]
theorem exists_ai_of_le_cRk (h : #I ≤ (matroid F E).cRk s) :
    ∃ a : I → E, AlgebraicIndependent F a ∧ ∀ i, a i ∈ s := by
  obtain ⟨t, ht⟩ := (matroid F E).exists_isBasis s
  rw [← ht.cardinalMk_eq_cRk] at h
  obtain ⟨f⟩ := h
  exact ⟨_, (matroid_indep.mp ht.indep).comp f f.injective, fun i => ht.subset (f i).2⟩
theorem trdeg_adjoin_le (F : Type*) [Field F] [Algebra F E] (a : I → E) :
    Algebra.trdeg F (adjoin F (range a)) ≤ #I := by
  rw [trdeg_adjoin_eq_cRk]
  exact ((matroid F E).cRk_le_cardinalMk _).trans mk_range_le
theorem trdeg_adjoin_of_ai (h : AlgebraicIndependent F a) :
    Algebra.trdeg F (adjoin F (range a)) = #I :=
  le_antisymm (trdeg_adjoin_le ..) (by
    rw [trdeg_adjoin_eq_cRk]; exact mk_le_cRk h (mem_range_self))
theorem ai_of_le_trdeg [Finite I] (h : #I ≤ Algebra.trdeg F (adjoin F (range a))) :
    AlgebraicIndependent F a := by
  rw [trdeg_adjoin_eq_cRk] at h
  obtain ⟨b, hb, hb'⟩ := exists_ai_of_le_cRk h
  choose f hf using hb'
  have he : a ∘ f = b := funext hf
  subst b
  have hi := hb.injective.of_comp
  exact (algebraicIndependent_equiv
    (Equiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩)).mp hb
theorem le_relDegree_iff :
    #I ≤ K.relDegree L ↔ ∃ a : I → E, AlgebraicIndependent K a ∧ ∀ i, a i ∈ L := by
  rw [relDegree_eq_cRk]
  exact ⟨exists_ai_of_le_cRk, fun ⟨_, h, hm⟩ => mk_le_cRk h hm⟩
theorem relDegree_adjoinSet_le (K : IntermediateField F E) (a : I → E) :
    K.relDegree (K.adjoinSet (range a)) ≤ #I := by
  rw [relDegree_adjoinSet]
  exact trdeg_adjoin_le ..
theorem relDegree_adjoinSet_of_ai (h : AlgebraicIndependent K a) :
    K.relDegree (K.adjoinSet (range a)) = #I := by
  rw [relDegree_adjoinSet]
  exact trdeg_adjoin_of_ai h
theorem ai_of_le_relDegree [Finite I] (h : #I ≤ K.relDegree (K.adjoinSet (range a))) :
    AlgebraicIndependent K a := by
  rw [relDegree_adjoinSet] at h
  exact ai_of_le_trdeg h
theorem mk_le_relDegree (ha : AlgebraicIndependent K a)
    (hr : ∀ i, a i ∈ (K ⊔ L).acl) : #I ≤ K.relDegree L := by
  rw [← relDegree_sup, ← relDegree_acl]
  exact le_relDegree_iff.mpr ⟨a, ha, hr⟩
theorem relDegree_le_mk (h : L ≤ (K.adjoinSet (range a)).acl) : K.relDegree L ≤ #I :=
  (relDegree_mono h).trans (by rw [relDegree_acl]; exact relDegree_adjoinSet_le ..)
theorem relDegree_of_basis (ha : AlgebraicIndependent K a)
    (hr : ∀ i, a i ∈ (K ⊔ L).acl)
    (hs : L ≤ (K.adjoinSet (range a)).acl) : K.relDegree L = #I :=
  le_antisymm (relDegree_le_mk hs) (mk_le_relDegree ha hr)
theorem exists_basis_subset (F : Type*) [Field F] [Algebra F E] (s : Set E) :
    ∃ t ⊆ s, AlgebraicIndependent F ((↑) : t → E) ∧ s ⊆ (adjoin F t).acl := by
  obtain ⟨t, h⟩ := (matroid F E).exists_isBasis s
  refine ⟨t, h.subset, matroid_indep.mp h.indep, ?_⟩
  rw [← matroid_closure]
  exact h.subset_closure
theorem exists_basis_subset' (K : IntermediateField F E) (s : Set E) :
    ∃ t ⊆ s, AlgebraicIndependent K ((↑) : t → E) ∧ s ⊆ (K.adjoinSet t).acl :=
  exists_basis_subset K s
theorem exists_rel_basis (K L : IntermediateField F E) :
    ∃ (I : Type u) (a : I → E), AlgebraicIndependent K a ∧ (∀ i, a i ∈ L) ∧
      L ≤ (K.adjoinSet (range a)).acl ∧ K.relDegree L = #I := by
  obtain ⟨t, ht, hi, hs⟩ := exists_basis_subset' K L
  have he : L ≤ (K.adjoinSet (range ((↑) : t → E))).acl := by rw [Subtype.range_coe]; exact hs
  exact ⟨t, _, hi, fun x => ht x.2, he, relDegree_of_basis hi
    (fun x => (show L ≤ (K ⊔ L).acl from le_sup_right.trans (le_acl _)) (ht x.2)) he⟩
theorem tb_iff {J : Type*} {b : J → E} :
    IsTranscendenceBasis F b ↔ AlgebraicIndependent F b ∧ (adjoin F (range b)).acl = ⊤ := by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic,
    ← isAlgebraic_adjoin_iff_top]
  refine and_congr_right fun _ => ?_
  rw [eq_top_iff]
  exact ⟨fun h x _ => mem_acl.mpr (h.1 x), fun h => ⟨fun _ => mem_acl.mp (h trivial)⟩⟩
theorem exists_tb_sum {J : Type*} {b : J → E} (h : AlgebraicIndependent F b) :
    ∃ s : Set E, IsTranscendenceBasis F (Sum.elim b ((↑) : s → E)) := by
  obtain ⟨s, _, hi, hs⟩ := exists_basis_subset' (adjoin F (range b)) univ
  refine ⟨s, tb_iff.mpr ⟨ai_sum_iff.mpr ⟨h, hi⟩, ?_⟩⟩
  rw [Set.Sum.elim_range, Subtype.range_coe, adjoin_union, ← adjoinSet_eq]
  exact top_unique hs
theorem relDegree_map {B : Type u} [Field B] [Algebra F B]
    (f : E →ₐ[F] B) (K L : IntermediateField F E) :
    (K.map f).relDegree (L.map f) = K.relDegree L := by
  obtain ⟨I, a, ha,hm,hs,hr⟩ := exists_rel_basis K L
  rw [hr]
  apply relDegree_of_basis ((ai_map_iff f).mpr ha)
  · intro i
    apply le_acl
    exact (show L.map f ≤ _ from le_sup_right) ⟨a i, hm i, rfl⟩
  rw [range_comp, ← map_adjoinSet]
  exact (map_mono f hs).trans (map_acl_le ..)
theorem _root_.AlgebraicIndependent.replace_finite [Finite I] {b : I → E}
    (ha : AlgebraicIndependent F a)
    (h : ∀ i, IsAlgebraic (adjoin F (range b)) (a i)) :
    AlgebraicIndependent F b := by
  apply ai_of_le_trdeg
  rw [← bot_relDegree]
  apply mk_le_relDegree (ai_bot.mpr ha)
  rw [bot_sup_eq]
  exact fun i => mem_acl.mpr (h i)
theorem _root_.AlgebraicIndependent.replace_blocks {b : I → E}
    (ha : AlgebraicIndependent F a)
    (h : ∀ s : Set I, s.Finite → ∃ t, s ⊆ t ∧ t.Finite ∧
      ∀ i ∈ t, IsAlgebraic (adjoin F (b '' t)) (a i)) :
    AlgebraicIndependent F b := by
  refine algebraicIndependent_of_finite_type fun s hs => ?_
  obtain ⟨t, ht, hf, hm⟩ := h s hs
  have := hf.to_subtype
  have hb : AlgebraicIndependent F (fun i : t => b i) :=
    (ha.comp ((↑) : t → I) Subtype.val_injective).replace_finite (by
      rw [← image_eq_range]; exact fun i => hm i i.2)
  exact hb.comp (Set.inclusion ht) (Set.inclusion_injective ht)
theorem _root_.AlgebraicIndependent.replace_singletons {b : I → E}
    (ha : AlgebraicIndependent F a)
    (h : ∀ i, IsAlgebraic F⟮b i⟯ (a i)) :
    AlgebraicIndependent F b :=
  ha.replace_blocks fun s hs => ⟨s, subset_rfl, hs, fun i hi =>
    (h i).mono_base (adjoin.mono _ _ _ (singleton_subset_iff.mpr (mem_image_of_mem _ hi)))⟩
end IntermediateField
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Fields.Automorphism ===
section
section
noncomputable section
open Function Set IntermediateField Cardinal
universe u v
namespace OAI.NumberTheory.Transcendence.Fields
variable {F : Type*} {E : Type u} {D : Type v} [Field F] [Field E] [Field D]
  [Algebra F E] [Algebra F D]
  {I : Type*} {a : I → E} {b : I → D}
  {K : IntermediateField F E}
theorem exists_adjoin_equiv (ha : AlgebraicIndependent F a)
    (hb : AlgebraicIndependent F b) :
    ∃ e : adjoin F (range a) ≃ₐ[F] adjoin F (range b),
      ∀ i, (e ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩ : D) = b i := by
  refine ⟨ha.aevalEquivField.symm.trans hb.aevalEquivField, fun i => ?_⟩
  let p : MvPolynomial I F := MvPolynomial.X i
  have h : ha.aevalEquivField (algebraMap _ _ p) =
      ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩ :=
    Subtype.ext (by rw [ha.aevalEquivField_algebraMap_apply_coe]; exact MvPolynomial.aeval_X ..)
  rw [← h, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
    hb.aevalEquivField_algebraMap_apply_coe]
  exact MvPolynomial.aeval_X ..
theorem exists_algHom_tb [IsAlgClosed D] (ha : IsTranscendenceBasis F a)
    (hb : AlgebraicIndependent F b) :
    ∃ f : E →ₐ[F] D, ∀ i, f (a i) = b i := by
  obtain ⟨e, he⟩ := exists_adjoin_equiv ha.1 hb
  have := ha.isAlgebraic_field
  obtain ⟨f, hf⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := E)
    ((adjoin F (range b)).val.comp e.toAlgHom)
  refine ⟨f, fun i => ?_⟩
  have h := DFunLike.congr_fun hf ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩
  exact h.trans (he i)
theorem exists_equiv_tb [IsAlgClosed E] [IsAlgClosed D] (ha : IsTranscendenceBasis F a)
    (hb : IsTranscendenceBasis F b) :
    ∃ e : E ≃ₐ[F] D, ∀ i, e (a i) = b i := by
  obtain ⟨f, hf⟩ := exists_algHom_tb ha hb.1
  have : IsAlgClosed f.fieldRange := isAlgClosed_transfer f.equivFieldRange.toRingEquiv
  have hr : adjoin F (range b) ≤ f.fieldRange :=
    adjoin_le_iff.mpr (range_subset_iff.mpr fun i => ⟨_, hf i⟩)
  replace hr := acl_mono hr
  rw [(tb_iff.mp hb).2, acl_eq_self] at hr
  have hs : Surjective f := fun y => hr (show y ∈ (⊤ : IntermediateField F D) from trivial)
  exact ⟨AlgEquiv.ofBijective f ⟨f.injective, hs⟩, hf⟩
theorem equiv_trdeg [IsAlgClosed E] [IsAlgClosed D]
    (h : Cardinal.lift.{v} (Algebra.trdeg F E) = Cardinal.lift.{u} (Algebra.trdeg F D)) :
    Nonempty (E ≃ₐ[F] D) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F E
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis F D
  rw [← hs.cardinalMk_eq_trdeg, ← ht.cardinalMk_eq_trdeg] at h
  obtain ⟨e⟩ := Cardinal.lift_mk_eq'.mp h
  obtain ⟨f, _⟩ := exists_equiv_tb hs ((isTranscendenceBasis_equiv e).mpr ht)
  exact ⟨f⟩
theorem algHom_trdeg [IsAlgClosed D]
    (h : Cardinal.lift.{v} (Algebra.trdeg F E) ≤ Cardinal.lift.{u} (Algebra.trdeg F D)) :
    Nonempty (E →ₐ[F] D) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F E
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis F D
  rw [← hs.cardinalMk_eq_trdeg, ← ht.cardinalMk_eq_trdeg] at h
  obtain ⟨e⟩ := Cardinal.lift_mk_le'.mp h
  obtain ⟨f, _⟩ := exists_algHom_tb hs (ht.1.comp e e.injective)
  exact ⟨f⟩
private theorem cancel_small {x y z t : Cardinal.{u}} (h₁ : x + y = t) (h₂ : x + z = t)
    (h : x < ℵ₀ ∨ x < t) : y = z := by
  rcases lt_or_ge x ℵ₀ with hf | hi
  · rw [add_comm] at h₁ h₂
    exact (add_le_add_iff_of_lt_aleph0 hf |>.mp (h₁.trans h₂.symm).le).antisymm
      (add_le_add_iff_of_lt_aleph0 hf |>.mp (h₂.trans h₁.symm).le)
  have hx := h.resolve_left hi.not_gt
  have hi' := hi.trans hx.le
  have eq {w : Cardinal} (hw : x + w = t) : w = t :=
    (le_add_self.trans_eq hw).antisymm (not_lt.mp fun hw' =>
      (add_lt_of_lt hi' hx hw').ne hw)
  exact (eq h₁).trans (eq h₂).symm
variable [IsAlgClosed E]
theorem exists_extend_equiv {B : Type u} [Field B] [Algebra F B] [IsAlgClosed B]
    (f : K →ₐ[F] B)
    (h : Algebra.trdeg F K < ℵ₀ ∨ Algebra.trdeg F K < Algebra.trdeg F E)
    (he : Algebra.trdeg F E = Algebra.trdeg F B) :
    ∃ σ : E ≃ₐ[F] B, ∀ x : K, σ x = f x := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower F K B := .of_algebraMap_eq (fun x => (f.commutes x).symm)
  have hd : Algebra.trdeg K E = Algebra.trdeg K B :=
    cancel_small (trdeg_add_eq F K) ((trdeg_add_eq F K).trans he.symm) h
  obtain ⟨e⟩ : Nonempty (E ≃ₐ[K] B) := equiv_trdeg (by simpa)
  exact ⟨e.restrictScalars F, fun x => e.commutes x⟩
theorem exists_extend (f : K →ₐ[F] E)
    (h : Algebra.trdeg F K < ℵ₀ ∨ Algebra.trdeg F K < Algebra.trdeg F E) :
    ∃ σ : E ≃ₐ[F] E, ∀ x : K, σ x = f x :=
  exists_extend_equiv f h rfl
theorem exists_extend_adjoin {s : Set E} (h : s.Finite) (f : adjoin F s →ₐ[F] E) :
    ∃ σ : E ≃ₐ[F] E, ∀ x : adjoin F s, σ x = f x := by
  apply exists_extend f
  left
  rw [trdeg_adjoin_eq_cRk]
  exact (Matroid.cRk_le_cardinalMk _ _).trans_lt (mk_lt_aleph0_iff.mpr h.to_subtype)
theorem exists_auto_ai [Finite I] {a' : I → E}
    (ha : AlgebraicIndependent F a) (ha' : AlgebraicIndependent F a') :
    ∃ σ : E ≃ₐ[F] E, ∀ i, σ (a i) = a' i := by
  obtain ⟨e, he⟩ := exists_adjoin_equiv ha ha'
  obtain ⟨σ, hσ⟩ := exists_extend_adjoin (finite_range a)
    ((adjoin F (range a')).val.comp e.toAlgHom)
  exact ⟨σ, fun i => (hσ ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩).trans (he i)⟩
theorem exists_auto_transcendental {x y : E} (hx : Transcendental F x)
    (hy : Transcendental F y) :
    ∃ σ : E ≃ₐ[F] E, σ x = y := by
  obtain ⟨σ, hσ⟩ := exists_auto_ai (algebraicIndependent_iff_transcendental.mpr hx)
    (algebraicIndependent_iff_transcendental.mpr hy)
  exact ⟨σ, hσ 0⟩
variable (F)
theorem fixed_iff [CharZero F] (x : E) :
    (∀ σ : E ≃ₐ[F] E, σ x = x) ↔ x ∈ (⊥ : IntermediateField F E) := by
  refine ⟨fun h => ?_, ?_⟩
  · have ha : IsAlgebraic F x := by
      by_contra hx
      have hy : Transcendental F (x + 1) :=
        fun h' => hx (by simpa using h'.sub isAlgebraic_one)
      obtain ⟨σ, hσ⟩ := exists_auto_transcendental hx hy
      have := hσ.symm.trans (h σ)
      simp at this
    have huniq (f : F⟮x⟯ →ₐ[F] E) : f = F⟮x⟯.val := by
      obtain ⟨σ, hσ⟩ := exists_extend_adjoin (finite_singleton x) f
      apply adjoin_algHom_ext
      intro y hy
      obtain rfl : y = x := hy
      exact (hσ ⟨y, mem_adjoin_simple_self _ _⟩).symm.trans (h σ)
    have : Unique (F⟮x⟯ →ₐ[F] E) := ⟨⟨_⟩, huniq⟩
    have he : F⟮x⟯ = ⊥ := by
      rw [← IntermediateField.finrank_eq_one_iff, adjoin.finrank ha.isIntegral,
        ← card_algHom_adjoin_integral (K := E) F ha.isIntegral
          (minpoly.irreducible ha.isIntegral).separable (IsAlgClosed.splits _)]
      exact Nat.card_unique
    exact he ▸ mem_adjoin_simple_self F x
  · rintro ⟨y, rfl⟩ σ
    exact σ.commutes y
variable {F}
theorem fixed_iff_mem [CharZero E] (K : IntermediateField F E) (x : E) :
    (∀ σ : E ≃ₐ[K] E, σ x = x) ↔ x ∈ K := by
  rw [fixed_iff]
  exact ⟨fun ⟨y,hy⟩ => hy ▸ y.2, fun h => ⟨⟨x,h⟩,rfl⟩⟩
theorem exists_auto_eqOn (f : E →ₐ[F] E) {s : Set E} (h : s.Finite) :
    ∃ σ : E ≃ₐ[F] E, EqOn σ f s := by
  obtain ⟨σ, hσ⟩ := exists_extend_adjoin h (f.comp (adjoin F s).val)
  exact ⟨σ, fun _ hx => hσ ⟨_, subset_adjoin _ _ hx⟩⟩
theorem isAlgebraic_of_countable_orbit [Uncountable E] (x : E)
    (h : (range fun σ : E ≃ₐ[F] E => σ x).Countable) :
    IsAlgebraic F x := by
  by_contra hx
  let s := range fun σ : E ≃ₐ[F] E => σ x
  have hcover : Set.univ ⊆ s ∪ ((· - x) '' s) := by
    intro y _
    by_cases hy : IsAlgebraic F y
    · right
      exact ⟨y + x, exists_auto_transcendental hx
        (fun ha => hx (by simpa using ha.sub hy)), add_sub_cancel_right ..⟩
    · left
      exact exists_auto_transcendental hx hy
  exact not_countable_univ ((h.union (h.image _)).mono hcover)
end OAI.NumberTheory.Transcendence.Fields
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Fields.TopAuto ===
section
section
noncomputable section
open Set Function IntermediateField Filter Polynomial
open scoped Topology
namespace OAI.NumberTheory.Transcendence
theorem Fields.exists_extend_qbar (σ : GQ) :
    ∃ τ : Gal(ℂ/ℚ), ∀ x : qbar, τ x = σ x := by
  apply Fields.exists_extend (qbar.val.comp σ.toAlgHom)
  left
  rw [trdeg_eq_zero]
  exact Cardinal.aleph0_pos
theorem galRes_surjective : Surjective galRes := by
  intro σ
  obtain ⟨τ, hτ⟩ := Fields.exists_extend_qbar σ
  refine ⟨τ, AlgEquiv.ext fun x => Subtype.ext ?_⟩
  rw [coe_galRes, hτ]
namespace Fields
section Limit
variable {F : Type*} [Field F] [Algebra F ℂ] {I : Type*} (l : Ultrafilter I)
  (σ : I → ℂ →+* ℂ)
private theorem converges_isAlgebraic
    (h : ∀ x : F, Tendsto (fun i => σ i (algebraMap F ℂ x)) l (𝓝 (algebraMap F ℂ x)))
    (y : ℂ) (hy : IsAlgebraic F y) :
    ∃ z, Tendsto (fun i => σ i y) l (𝓝 z) := by
  obtain ⟨q, hq, hr⟩ := hy.isIntegral
  let p := q.map (algebraMap F ℂ)
  have hp : p.Monic := hq.map _
  have hp' : p.IsRoot y := by rw [IsRoot.def, eval_map]; exact hr
  have ht : Tendsto (fun i => (p.map (σ i)).cauchyBound) l (𝓝 p.cauchyBound) := by
    simp only [cauchyBound, hp.natDegree_map, (hp.map _).leadingCoeff, hp.leadingCoeff,
      nnnorm_one, div_one, coeff_map]
    refine (Tendsto.finset_sup_nhds_apply ?_).add tendsto_const_nhds
    intro n _
    rw [show p.coeff n = algebraMap F ℂ (q.coeff n) from coeff_map ..]
    exact (h _).nnnorm
  obtain ⟨R, hR⟩ := exists_gt p.cauchyBound
  have hb : ∀ᶠ i in (l : Filter I), σ i y ∈ Metric.closedBall (0 : ℂ) R := by
    filter_upwards [ht.eventually (gt_mem_nhds hR)] with i hi
    rw [Metric.mem_closedBall, dist_zero_right]
    exact_mod_cast ((hp'.map (f := σ i)).norm_lt_cauchyBound (hp.map _).ne_zero).le.trans hi.le
  obtain ⟨z, _, hz⟩ := isCompact_iff_ultrafilter_le_nhds'.mp (isCompact_closedBall _ _)
    (l.map (fun i => σ i y)) hb
  exact ⟨z, hz⟩
theorem limit_equiv [Algebra.IsAlgebraic F ℂ]
    (h : ∀ x : F, Tendsto (fun i => σ i (algebraMap F ℂ x)) l (𝓝 (algebraMap F ℂ x))) :
    ∃ τ : ℂ ≃ₐ[F] ℂ, ∀ y, Tendsto (fun i => σ i y) l (𝓝 (τ y)) := by
  choose f hf using fun y => converges_isAlgebraic l σ h y (Algebra.IsAlgebraic.isAlgebraic y)
  let g : ℂ →ₐ[F] ℂ :=
    { toFun := f
      map_zero' := tendsto_nhds_unique_of_eventuallyEq (hf _) tendsto_const_nhds
        (.of_forall fun _ => map_zero _)
      map_one' := tendsto_nhds_unique_of_eventuallyEq (hf _) tendsto_const_nhds
        (.of_forall fun _ => map_one _)
      map_add' := fun x y => tendsto_nhds_unique_of_eventuallyEq (hf _) ((hf x).add (hf y))
        (.of_forall fun _ => map_add ..)
      map_mul' := fun x y => tendsto_nhds_unique_of_eventuallyEq (hf _) ((hf x).mul (hf y))
        (.of_forall fun _ => map_mul ..)
      commutes' := fun x => tendsto_nhds_unique (hf _) (h x) }
  exact ⟨AlgEquiv.ofBijective g (Algebra.IsAlgebraic.algHom_bijective g), hf⟩
end Limit
variable {F : Type*} [Field F] [Algebra F ℂ] {x : ℂ}
private theorem lift_near (hx : Transcendental F x) [Algebra.IsAlgebraic F⟮x⟯ ℂ]
    (U : Set (ℂ → ℂ)) (hU : U ∈ 𝓝 id)
    (y : ℕ → ℂ) (hy : Tendsto y atTop (𝓝 x)) (ht : ∀ n, Transcendental F (y n)) :
    ∃ n, ∃ σ : ℂ ≃ₐ[F] ℂ, (σ : ℂ → ℂ) ∈ U ∧ σ x = y n := by
  choose σ hσ using fun n => exists_auto_transcendental hx (ht n)
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have hlim (a : ℂ) (ha : a ∈ F⟮x⟯) : Tendsto (fun n => σ n a) l (𝓝 a) := by
    induction ha using adjoin_induction with
    | mem a ha =>
      rcases mem_singleton_iff.mp ha with rfl
      simp_rw [hσ]
      exact hy.mono_left (Ultrafilter.of_le _)
    | algebraMap a => simp
    | add _ _ _ _ ih jh => simp_rw [map_add]; exact ih.add jh
    | mul _ _ _ _ ih jh => simp_rw [map_mul]; exact ih.mul jh
    | inv a _ ih =>
      by_cases h : a = 0
      · simp [h]
      simp_rw [map_inv₀]
      exact ih.inv₀ h
  obtain ⟨τ, hτ⟩ := limit_equiv (F := F⟮x⟯) l
    (fun n => (σ n).toRingEquiv.toRingHom) (fun a => hlim _ a.2)
  have he : Tendsto (fun n y => σ n (τ.symm y)) l (𝓝 id) := by
    refine tendsto_pi_nhds.mpr fun y => ?_
    have h := hτ (τ.symm y)
    rw [AlgEquiv.apply_symm_apply] at h
    exact h
  obtain ⟨n, hn⟩ := (he.eventually hU).exists
  refine ⟨n, (τ.symm.restrictScalars F).trans (σ n), hn, ?_⟩
  change σ n (τ.symm x) = _
  have h : τ.symm x = x := τ.symm.commutes ⟨x, mem_adjoin_simple_self _ _⟩
  rw [h, hσ]
private theorem exists_complement (hx : Transcendental F x) :
    ∃ K : IntermediateField F ℂ, Transcendental K x ∧ Algebra.IsAlgebraic K⟮x⟯ ℂ := by
  let a : Unit → ℂ := fun _ => x
  have ha : AlgebraicIndependent F a := (algebraicIndependent_singleton_iff ()).mpr hx
  obtain ⟨t, ht⟩ := exists_tb_sum ha
  let b := ((↑) : t → ℂ)
  let K := adjoin F (range b)
  have hx' : AlgebraicIndependent K a := (ai_sum_iff.mp (ai_sum_comm.mp ht.1)).2
  refine ⟨K, (algebraicIndependent_singleton_iff ()).mp hx', ?_⟩
  have he : ((K⟮x⟯).restrictScalars F).acl = ⊤ := by
    rw [← (tb_iff.mp ht).2, Set.Sum.elim_range]
    change ((adjoin F (range b))⟮x⟯ |>.restrictScalars F).acl =
      (adjoin F (range a ∪ range b)).acl
    rw [adjoin_adjoin_left, union_comm, show range a = {x} by simp [a]]
  exact ⟨fun z => mem_acl.mp (show z ∈ ((K⟮x⟯).restrictScalars F).acl by rw [he]; trivial)⟩
theorem isAlgebraic_of_countable_orbit_nhds (s : Set ℂ) (hs : s.Countable)
    (h : ∀ᶠ f in 𝓝 (id : ℂ → ℂ), ∀ σ : ℂ ≃ₐ[F] ℂ, (σ : ℂ → ℂ) = f → σ x ∈ s) :
    IsAlgebraic F x := by
  by_contra hx
  obtain ⟨K, hx', hK⟩ := exists_complement hx
  let S := ⋃ n : ℕ, (fun y => (y - x) * (n + 1 : ℂ)) '' s
  have hS : S.Countable := countable_iUnion fun _ => hs.image _
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  apply not_countable_univ (α := ℂ)
  refine (hS.union (hS.image Neg.neg)).mono ?_
  intro z _
  have hex (w : ℂ) : ∃ y, Transcendental K y ∧ (y - x = w ∨ y - x = -w) := by
    by_cases hp : IsAlgebraic K (x + w)
    · refine ⟨x - w, fun hm => hx' ?_, Or.inr (by ring)⟩
      apply mem_acl.mp
      rw [show x = ((x + w) + (x - w))/2 by ring]
      exact K.acl.div_mem (mem_acl.mpr (hp.add hm)) (by simp)
    · exact ⟨x + w, hp, Or.inl (by ring)⟩
  choose y ht hy using fun n : ℕ => hex (z / (n + 1 : ℂ))
  have hlim : Tendsto y atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have e : (fun n => ‖y n - x‖) = fun n : ℕ => ‖z / (n + 1 : ℂ)‖ := by
      ext n
      rcases hy n with e | e <;> simp only [e, norm_neg]
    rw [e]
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul z).norm
  let U := { f | ∀ σ : ℂ ≃ₐ[F] ℂ, (σ : ℂ → ℂ) = f → σ x ∈ s }
  obtain ⟨n, σ, hσ, he⟩ := lift_near hx' U h y hlim ht
  have hm : y n ∈ s := by
    rw [← he]
    exact hσ (σ.restrictScalars F) rfl
  have hz : (y n - x) * (n + 1 : ℂ) ∈ S := mem_iUnion.mpr ⟨n, _, hm, rfl⟩
  have dne : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rcases hy n with e | e
  · left; rwa [e, div_mul_cancel₀ _ dne] at hz
  · right
    rw [e, neg_mul, div_mul_cancel₀ _ dne] at hz
    exact ⟨-z, hz, neg_neg z⟩
end Fields
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.GalRel ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Set Function Filter Topology
namespace Sol
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {ι ι' ι'' : R →+* ℂ} {x : Sol ι A} {x' : Sol ι' A} {x'' : Sol ι'' A}
  {σ τ : Gal(ℂ/ℚ)}
public def Conj (σ : Gal(ℂ/ℚ)) (x : Sol ι A) (x' : Sol ι' A) : Prop :=
  ∀ a, σ (x a) = x' a
theorem Conj.base (h : Conj σ x x') (r : R) : σ (ι r) = ι' r := by
  simpa using h (algebraMap R A r)
theorem Conj.one (x : Sol ι A) : Conj 1 x x := fun _ => rfl
theorem Conj.inv (h : Conj σ x x') : Conj (σ⁻¹) x' x := by
  intro a; rw [← h]; exact σ.symm_apply_apply _
theorem Conj.trans (h : Conj σ x x') (h' : Conj τ x' x'') :
    Conj (τ * σ) x x'' :=
  fun a => (congrArg τ (h a)).trans (h' a)
public def conj (σ : Gal(ℂ/ℚ)) (h : ∀ r, σ (ι r) = ι' r) : Sol ι A ≃ Sol ι' A where
  toFun x := (x.map σ).ofEq (RingHom.ext h)
  invFun x' := (x'.map σ.symm).ofEq (RingHom.ext (fun r => by
    change σ.symm (ι' r) = _
    rw [← h, σ.symm_apply_apply]))
  left_inv _ := ext fun _ => σ.symm_apply_apply _
  right_inv _ := ext fun _ => σ.apply_symm_apply _
@[simp] theorem conj_apply (h) (x : Sol ι A) (a) :
    conj (ι' := ι') σ h x a = σ (x a) := rfl
@[simp] theorem Conj.conj (σ : Gal(ℂ/ℚ)) (h) (x : Sol ι A) :
    Conj σ x (Sol.conj (ι' := ι') σ h x) := fun _ => rfl
theorem Conj.conj_eq (h : Conj σ x x') :
    Sol.conj σ h.base x = x' := ext h
end Sol
namespace Curves
public structure FinEt (k A : Type) [Field k] [CommRing A] [Algebra k A] where
  carrier : Type
  [ring : CommRing carrier]
  [alg : Algebra k carrier]
  [alg₀ : Algebra A carrier]
  [tower : IsScalarTower k A carrier]
  [etale : Algebra.Etale A carrier]
  [finite : Module.Finite A carrier]
public instance _mtInst_39 : {k A : Type} → [inst : Field.{0} k] → [inst_1 : CommRing.{0} A] → [inst_2 : Algebra.{0, 0} k A] → (self : OAI.NumberTheory.Transcendence.Curves.FinEt k A) → CommRing.{0} self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.FinEt.ring
public instance _mtInst_40 : {k A : Type} → [inst : Field.{0} k] → [inst_1 : CommRing.{0} A] → [inst_2 : Algebra.{0, 0} k A] → (self : OAI.NumberTheory.Transcendence.Curves.FinEt k A) → Algebra.{0, 0} k self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.FinEt.alg
public instance _mtInst_41 : {k A : Type} → [inst : Field.{0} k] → [inst_1 : CommRing.{0} A] → [inst_2 : Algebra.{0, 0} k A] → (self : OAI.NumberTheory.Transcendence.Curves.FinEt k A) → Algebra.{0, 0} A self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.FinEt.alg₀
public instance _mtInst_42 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] (self : OAI.NumberTheory.Transcendence.Curves.FinEt k A), IsScalarTower.{0, 0, 0} k A self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tower
public instance _mtInst_43 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] (self : OAI.NumberTheory.Transcendence.Curves.FinEt k A), Algebra.Etale.{0, 0} A self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.FinEt.etale
public instance _mtInst_44 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] (self : OAI.NumberTheory.Transcendence.Curves.FinEt k A), Module.Finite.{0, 0} A self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.FinEt.finite
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι' : k →+* ℂ} {σ : Gal(ℂ/ℚ)}
  {x y z : Sol ι A} {x' y' z' : Sol ι' A}
namespace FinEt
public instance : CoeSort (FinEt k A) Type := ⟨carrier⟩
public def of (k A : Type) [Field k] [CommRing A] [Algebra k A]
    (B : Type) [CommRing B] [Algebra A B] [Algebra.Etale A B] [Module.Finite A B] :
    FinEt k A :=
  letI := ((algebraMap A B).comp (algebraMap k A)).toAlgebra
  { carrier := B
    tower := IsScalarTower.of_algebraMap_eq (fun _ => rfl) }
variable (B : FinEt k A)
public abbrev proj (ι : k →+* ℂ) : C(Sol ι B, Sol ι A) := Sol.restrictC A
theorem proj_finCovering (ι : k →+* ℂ) : FinCovering (B.proj ι) :=
  ⟨Sol.isCoveringMap_restrict _, Sol.finite_restrictFiber B⟩
public abbrev Fiber (x : Sol ι A) := Sol x.toRingHom B
public def fiberEquiv (x : Sol ι A) : Pfiber (B.proj ι) x ≃ B.Fiber x :=
  Sol.restrictFiberEquiv _ _
public instance (x : Sol ι A) : Finite (B.Fiber x) :=
  have := (B.proj_finCovering ι).finite x
  Finite.of_equiv _ (B.fiberEquiv x)
public def action (ι : k →+* ℂ) : PathAction (B.Fiber (ι := ι)) :=
  (Covering.action (B.proj_finCovering ι).covering).rename B.fiberEquiv
public def fiberIso (ι : k →+* ℂ) :
    (Covering.action (B.proj_finCovering ι).covering).Iso (B.action ι) :=
  (Covering.action (B.proj_finCovering ι).covering).renameIso B.fiberEquiv
public def tr (p : ProPath x y) : B.Fiber x ≃ B.Fiber y :=
  (B.action ι).proAct p
@[simp] theorem tr_refl (x : Sol ι A) : B.tr (.refl x) = .refl _ :=
  (B.action ι).proAct_refl
@[simp] theorem tr_symm (p : ProPath x y) : B.tr p.symm = (B.tr p).symm :=
  (B.action ι).proAct_symm p
@[simp] theorem tr_trans (p : ProPath x y) (q : ProPath y z) (u : B.Fiber x) :
    B.tr (p.trans q) u = B.tr q (B.tr p u) :=
  (B.action ι).proAct_trans p q u
theorem lc (x y : Sol ι A) (u : B.Fiber x) :
    IsLocallyConstant (fun p : ProPath x y => B.tr p u) :=
  (B.action ι).lc u
public def point (u : B.Fiber x) : Sol ι B :=
  ((B.fiberEquiv x).symm u).val
@[simp] theorem point_apply (u : B.Fiber x) (a) : B.point u a = u a := rfl
theorem proj_point (u : B.Fiber x) : B.proj ι (B.point u) = x :=
  ((B.fiberEquiv x).symm u).property
theorem tr_eq_iff (p : ProPath x y) (u : B.Fiber x) (v : B.Fiber y) :
    B.tr p u = v ↔ ∃ q : ProPath (B.point u) (B.point v),
      q.map (B.proj ι) = p.cast (B.proj_point u) (B.proj_point v) := by
  have := (B.proj_finCovering ι).finite x
  rw [← ((B.fiberIso ι).symm.e y).injective.eq_iff, tr, ← (B.fiberIso ι).symm.proAct,
    Covering.proAct_eq_iff]
  rfl
theorem tr_natural {k₂ A₂ : Type} [Field k₂] [CommRing A₂] [Algebra k₂ A₂] (D : FinEt k₂ A₂)
    {ι₂ : k₂ →+* ℂ} (f : C(Sol ι A, Sol ι₂ A₂))
    (φ : A₂ →+* A) (hf : ∀ x a, f x a = x (φ a))
    (ψ : D →+* B) (hψ : ∀ a, ψ (algebraMap A₂ D a) = algebraMap A B (φ a))
    (p : ProPath x y) (u : B.Fiber x) (v : D.Fiber (f x)) (h : ∀ b, v b = u (ψ b)) (b : D) :
    D.tr (p.map f) v b = B.tr p u (ψ b) := by
  let r x (u : B.Fiber x) : D.Fiber (f x) :=
    ⟨u.toRingHom.comp ψ, fun a => by simp [hψ, hf]⟩
  let g : C(Sol ι B, Sol ι₂ D) :=
    ⟨fun a => D.point (r (B.proj ι a) (B.fiberEquiv _ ⟨a,rfl⟩)),
      (Sol.continuous_iff _).mpr fun d => Sol.continuous_apply (ψ d)⟩
  have hg a : D.proj ι₂ (g a) = f (B.proj ι a) := D.proj_point _
  obtain ⟨q,hq⟩ := (B.tr_eq_iff p u _).mp rfl
  rw [show v = r x u from Sol.ext h]
  have e : D.tr (p.map f) (r x u) = r y (B.tr p u) := by
    refine (D.tr_eq_iff ..).mpr ⟨q.map g, ?_⟩
    erw [← ProPath.map_comp, ProPath.map_congr q
      (f := (D.proj ι₂).comp g) (g := f.comp (B.proj ι)) hg, ProPath.map_comp,
      hq, ProPath.map_cast, ProPath.cast_cast]
    rfl
  exact DFunLike.congr_fun e b
theorem tr_comp {B D : FinEt k A} (f : D →ₐ[A] B) (p : ProPath x y) (u : B.Fiber x) :
    D.tr p (u.comp f) = (B.tr p u).comp f := by
  have h := B.tr_natural D (.id _) (.id _) (fun _ _ => rfl) _ (f.commutes) p u
    (u.comp f) (fun _ => rfl)
  rw [ProPath.map_id] at h
  exact Sol.ext h
open TensorProduct in
theorem baseChange (k₂ : Type) {A₂ : Type} [Field k₂] [CommRing A₂] [Algebra k₂ A₂]
    (φ : A →+* A₂) :
    ∃ (D : FinEt k₂ A₂) (ψ : B →+* D), IsChange φ ψ := by
  let := φ.toAlgebra
  exact ⟨of k₂ A₂ (A₂ ⊗[A] B), _, IsChange.tensor A A₂ B⟩
end FinEt
namespace ProPath
public structure GalRel (σ : Gal(ℂ/ℚ)) (p : ProPath x y) (p' : ProPath x' y') : Prop where
  source : Sol.Conj σ x x'
  target : Sol.Conj σ y y'
  tr (B : FinEt k A) {u : B.Fiber x} {u' : B.Fiber x'} :
    Sol.Conj σ u u' → Sol.Conj σ (B.tr p u) (B.tr p' u')
namespace GalRel
variable {p : ProPath x y} {p' : ProPath x' y'}
theorem tr_conj (h : GalRel σ p p') (B : FinEt k A) (u : B.Fiber x) :
    B.tr p' (Sol.conj σ h.source u) = Sol.conj σ h.target (B.tr p u) :=
  Sol.ext fun b => (h.tr B (Sol.Conj.conj σ h.source u) b).symm
theorem one (p : ProPath x y) : GalRel 1 p p := by
  refine ⟨.one x, .one y, fun B u u' e => ?_⟩
  rw [show u = u' from Sol.ext e]
  exact .one _
theorem inv (h : GalRel σ p p') : GalRel (σ⁻¹) p' p := by
  refine ⟨h.source.inv, h.target.inv, fun B u u' e => ?_⟩
  exact (h.tr B (inv_inv σ ▸ e.inv)).inv
theorem mul {ι'' : k →+* ℂ} {x'' y'' : Sol ι'' A} {p'' : ProPath x'' y''}
    {τ : Gal(ℂ/ℚ)} (h : GalRel σ p p') (h' : GalRel τ p' p'') :
    GalRel (τ * σ) p p'' :=
  ⟨h.source.trans h'.source, h.target.trans h'.target,
    fun B u _ e => (h.tr B (Sol.Conj.conj σ h.source u)).trans (h'.tr B (fun b => e b))⟩
theorem refl (hx : Sol.Conj σ x x') : GalRel σ (.refl x) (.refl x') :=
  ⟨hx,hx,by simp⟩
theorem trans {q : ProPath y z} {q' : ProPath y' z'}
    (h : GalRel σ p p') (h' : GalRel σ q q') :
    GalRel σ (p.trans q) (p'.trans q') := by
  refine ⟨h.source,h'.target,fun B u u' e => ?_⟩
  rw [FinEt.tr_trans, FinEt.tr_trans]
  exact h'.tr B (h.tr B e)
theorem symm (h : GalRel σ p p') : GalRel σ p.symm p'.symm := by
  refine ⟨h.target,h.source,fun B u u' e => ?_⟩
  rw [FinEt.tr_symm, FinEt.tr_symm]
  have : Sol.conj σ h.source ((B.tr p).symm u) = (B.tr p').symm u' := by
    apply (B.tr p').injective
    rw [h.tr_conj, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact Sol.ext e
  exact DFunLike.congr_fun this
theorem cast (h : GalRel σ p p') {a b : Sol ι A} {a' b' : Sol ι' A}
    (ha : a = x) (hb : b = y) (ha' : a' = x') (hb' : b' = y') :
    GalRel σ (p.cast ha hb) (p'.cast ha' hb') := by subst_vars; exact h
theorem map (h : GalRel σ p p')
    {l R : Type} [Field l] [CommRing R] [Algebra l R] {j j' : l →+* ℂ}
    (φ : R →+* A)
    {f : C(Sol ι A, Sol j R)} {f' : C(Sol ι' A, Sol j' R)}
    (hf : ∀ x a, f x a = x (φ a)) (hf' : ∀ x a, f' x a = x (φ a)) :
    GalRel σ (p.map f) (p'.map f') := by
  refine ⟨fun a => by rw [hf,hf']; exact h.source _,
    fun a => by rw [hf,hf']; exact h.target _, fun D u u' e d => ?_⟩
  obtain ⟨B,ψ,hψ⟩ := D.baseChange k φ
  let v : B.Fiber x :=
    (hψ.sol x.toRingHom).symm (u.ofEq (RingHom.ext (hf x)))
  have hv (b) : u b = v (ψ b) :=
    (hψ.sol_symm_apply x.toRingHom (u.ofEq (RingHom.ext (hf x))) b).symm
  have hv' (b) : u' b = Sol.conj σ h.source v (ψ b) := by rw [← e b, hv]; rfl
  rw [B.tr_natural D f φ hf ψ hψ.commutes p v u hv d,
    B.tr_natural D f' φ hf' ψ hψ.commutes p' _ u' hv' d, h.tr_conj]
  rfl
end GalRel
end ProPath
public class ProGalois : Prop where
  exists_unique {k A : Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
    {ι ι' : k →+* ℂ} {x y : Sol ι A} {x' y' : Sol ι' A}
    {σ : Gal(ℂ/ℚ)} (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (p : ProPath x y) : ∃! p' : ProPath x' y', ProPath.GalRel σ p p'
namespace ProPath
variable [ProGalois] [SmoothCurve k A]
theorem GalRel.unique {p : ProPath x y} {p' p'' : ProPath x' y'}
    (h : GalRel σ p p') (h' : GalRel σ p p'') : p' = p'' :=
  (ProGalois.exists_unique h.source h.target p).unique h h'
theorem finite_ext {p q : ProPath x y}
    (h : ∀ (B : FinEt k A) (u : B.Fiber x), B.tr p u = B.tr q u) :
    p = q := by
  refine (GalRel.one p).unique ⟨.one x,.one y,fun B u u' e => ?_⟩
  rw [h, show u = u' from Sol.ext e]
  exact .one _
theorem continuous_of_tr {X : Type*} [TopologicalSpace X] {g : X → ProPath x y}
    (h : ∀ (B : FinEt k A) (u : B.Fiber x), Continuous fun t => B.tr (g t) u) :
    Continuous g := by
  let r (p : ProPath x y) (B : FinEt k A) (u : B.Fiber x) := B.tr p u
  have hr : Continuous r :=
    continuous_pi (fun B => continuous_pi fun u => (B.lc _ _ u).continuous)
  have he : Injective r :=
    fun _ _ e => finite_ext (fun B u => congrFun (congrFun e B) u)
  exact (hr.isClosedEmbedding he).isEmbedding.continuous_iff.mpr
    (continuous_pi fun B => continuous_pi fun u => h B u)
theorem GalRel.continuous {X : Type*} [TopologicalSpace X]
    {g : X → Gal(ℂ/ℚ)} {p : X → ProPath x y} {p' : X → ProPath x' y'}
    (h : ∀ t, GalRel (g t) (p t) (p' t)) (hc : Continuous p)
    (hx : ∀ (B : FinEt k A) (u : B.Fiber x),
      Continuous fun t => Sol.conj (g t) (h t).source u)
    (hy : ∀ (B : FinEt k A) (u : B.Fiber y),
      Continuous fun t => Sol.conj (g t) (h t).target u) :
    Continuous p' := by
  refine continuous_of_tr fun B u' => continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨u,rfl⟩ := (Sol.conj (g t) (h t).source).surjective u'
  apply (hy B (B.tr (p t) u)).continuousAt.congr_of_eventuallyEq
  have : ∀ᶠ s in 𝓝 t, Sol.conj (g s) (h s).source u = Sol.conj (g t) (h t).source u :=
    by simpa [nhds_discrete, tendsto_pure] using (hx B u).tendsto t
  filter_upwards [this, (hc.tendsto t).eventually ((B.lc _ _ u).eventually_eq _)] with s e e'
  rw [← e, (h s).tr_conj, e']
variable (σ)
theorem GalRel.continuous_right {X : Type*} [TopologicalSpace X]
    {p : X → ProPath x y} {p' : X → ProPath x' y'}
    (h : ∀ t, GalRel σ (p t) (p' t)) (hc : Continuous p) :
    Continuous p' := by
  rcases isEmpty_or_nonempty X with _|⟨⟨t⟩⟩
  · exact continuous_of_discreteTopology
  exact GalRel.continuous h hc
    (fun _ u => continuous_const (y := Sol.conj σ (h t).source u))
    (fun _ u => continuous_const (y := Sol.conj σ (h t).target u))
public def gal (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y') : ProPath x y ≃ₜ ProPath x' y' where
  toFun p := (ProGalois.exists_unique hx hy p).exists.choose
  invFun q := (ProGalois.exists_unique hx.inv hy.inv q).exists.choose
  left_inv p := (ProGalois.exists_unique hx.inv hy.inv _).exists.choose_spec.unique
    ((ProGalois.exists_unique hx hy p).exists.choose_spec.inv)
  right_inv q := (ProGalois.exists_unique hx hy _).exists.choose_spec.unique
    (by simpa only [inv_inv] using (ProGalois.exists_unique hx.inv hy.inv q).exists.choose_spec.inv)
  continuous_toFun := GalRel.continuous_right _
    (fun p => (ProGalois.exists_unique hx hy p).exists.choose_spec) continuous_id
  continuous_invFun := GalRel.continuous_right _
    (fun q => (ProGalois.exists_unique hx.inv hy.inv q).exists.choose_spec) continuous_id
theorem galRel (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y') (p : ProPath x y) :
    GalRel σ p (gal σ hx hy p) :=
  (ProGalois.exists_unique hx hy p).exists.choose_spec
variable {σ} in
theorem GalRel.gal_eq {p : ProPath x y} {q : ProPath x' y'}
    (h : GalRel σ p q) : gal σ h.source h.target p = q :=
  (galRel ..).unique h
theorem gal_eq_iff (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (p : ProPath x y) (q : ProPath x' y') : gal σ hx hy p = q ↔ GalRel σ p q :=
  ⟨fun e => e ▸ galRel .., GalRel.gal_eq⟩
theorem gal_trans (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (hz : Sol.Conj σ z z') (p : ProPath x y) (q : ProPath y z) :
    gal σ hx hz (p.trans q) = (gal σ hx hy p).trans (gal σ hy hz q) :=
  (galRel ..).unique ((galRel ..).trans (galRel ..))
theorem gal_one (p : ProPath x y) :
    gal 1 (.one x) (.one y) p = p :=
  (galRel ..).unique (.one _)
theorem symm_gal (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y') :
    (gal σ hx hy).symm = gal (σ⁻¹) hx.inv hy.inv := by
  ext
  rfl
theorem gal_mul {ι'' : k →+* ℂ} {x'' y'' : Sol ι'' A}
    {τ : Gal(ℂ/ℚ)} (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (hx' : Sol.Conj τ x' x'') (hy' : Sol.Conj τ y' y'') (p : ProPath x y) :
    gal (τ * σ) (hx.trans hx') (hy.trans hy') p =
      gal τ hx' hy' (gal σ hx hy p) :=
  ((galRel ..).mul (galRel ..)).gal_eq
end ProPath
end Curves
namespace Sol
section
variable {R A T : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing T]
public def extend (x : Sol (RingHom.id R) A) (ι : R →+* T) : Sol ι A := x.map ι
@[simp] theorem extend_apply (x : Sol (RingHom.id R) A) (ι : R →+* T) (a) :
    x.extend ι a = ι (x a) := rfl
theorem conj_extend (x : Sol (RingHom.id R) A) {σ : Gal(ℂ/ℚ)} {ι ι' : R →+* ℂ}
    (e : ∀ r, σ (ι r) = ι' r) : Conj σ (x.extend ι) (x.extend ι') :=
  fun a => e (x a)
end
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {ι ι' : R →+* ℂ} {x : Sol ι A} {σ : Gal(ℂ/ℚ)}
public def Algebraic (x : Sol ι A) : Prop :=
  ∀ a, x a ∈ qbar
theorem algebraic_integral [Algebra.IsIntegral R A]
    (h : ∀ r, ι r ∈ qbar) (x : Sol ι A) : x.Algebraic := by
  let := ι.toAlgebra
  let := (ι.codRestrict qbar h).toAlgebra
  have : IsScalarTower R qbar ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  intro a
  have : IsIntegral R (x a) :=
    (Algebra.IsIntegral.isIntegral a).map (equivAlgHom x)
  exact mem_algebraicClosure_iff.mpr ((this.tower_top (A := qbar)).isAlgebraic.restrictScalars ℚ)
theorem Algebraic.continuous_conj {X : Type*} [TopologicalSpace X] (hx : x.Algebraic)
    (g : X → Gal(ℂ/ℚ)) (hc : Continuous (galRes ∘ g))
    (h : ∀ t r, g t (ι r) = ι' r) :
    Continuous (fun t => Sol.conj (g t) (h t) x) := by
  refine (continuous_iff _).mpr (fun a => continuous_iff_continuousAt.mpr fun t => ?_)
  refine tendsto_nhds_of_eventually_eq ?_
  let u : qbar := ⟨x a,hx a⟩
  exact ((hc.tendsto t).eventually (eventually_krull_apply_eq
    (Algebra.IsAlgebraic.isAlgebraic u) _)).mono (fun s e => by
      simpa only [Function.comp_apply, coe_galRes, conj_apply] using congrArg Subtype.val e)
theorem Algebraic.conj (hx : x.Algebraic) {x' : Sol ι' A} (h : Conj σ x x') :
    x'.Algebraic :=
  fun a => (h a) ▸ mem_algebraicClosure_iff.mpr
    ((mem_algebraicClosure_iff.mp (hx a)).algHom σ.toAlgHom)
theorem Conj.of_galRes_eq (hx : x.Algebraic)
    {x' : Sol ι' A} (h : Conj σ x x') {τ : Gal(ℂ/ℚ)} (e : galRes τ = galRes σ) :
    Conj τ x x' :=
  fun a => (coe_galRes τ ⟨x a,hx a⟩).symm.trans (by rw [e, coe_galRes]; exact h a)
theorem algebraic_extend {k : Type*} [Field k] [NumberField k] [Algebra k A]
    (x : Sol (RingHom.id k) A) (ι : k →+* ℂ) : (x.extend ι).Algebraic :=
  fun a => mem_algebraicClosure_iff.mpr
    ((Algebra.IsAlgebraic.isAlgebraic (x a)).algHom ⟨ι, fun r => by simp⟩)
theorem conj_extend_fixed
    {K : IntermediateField ℚ ℂ} [NumberField K] [Algebra K A]
    (x : Sol (RingHom.id K) A)
    (h : galRes σ ∈ GK K) :
    Conj σ (x.extend (algebraMap K ℂ)) (x.extend (algebraMap K ℂ)) :=
  conj_extend x (fun a => (galRes_mem_GK K).mp h _ a.property)
end Sol
namespace Curves
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι' : k →+* ℂ} {σ τ : Gal(ℂ/ℚ)}
  {x y : Sol ι A} {x' y' : Sol ι' A}
theorem FinEt.algebraic (B : FinEt k A) (hx : x.Algebraic) (u : B.Fiber x) :
    Sol.Algebraic u :=
  Sol.algebraic_integral hx u
namespace ProPath
theorem GalRel.of_galRes_eq {p : ProPath x y} {p' : ProPath x' y'}
    (h : GalRel σ p p') (hx : x.Algebraic) (hy : y.Algebraic)
    (e : galRes τ = galRes σ) : GalRel τ p p' :=
  ⟨h.source.of_galRes_eq hx e, h.target.of_galRes_eq hy e,
    fun B _ _ g => (h.tr B (g.of_galRes_eq (B.algebraic hx _) e.symm)).of_galRes_eq
      (B.algebraic hy _) e⟩
variable [ProGalois] [SmoothCurve k A]
theorem continuous_gal {X : Type*} [TopologicalSpace X]
    {g : X → Gal(ℂ/ℚ)} {p : X → ProPath x y}
    (hx : x.Algebraic) (hy : y.Algebraic)
    (hx' : ∀ t, Sol.Conj (g t) x x') (hy' : ∀ t, Sol.Conj (g t) y y')
    (hc : Continuous (galRes ∘ g)) (hp : Continuous p) :
    Continuous (fun t => gal (g t) (hx' t) (hy' t) (p t)) :=
  GalRel.continuous (fun _ => galRel ..) hp
    (fun B u => (B.algebraic hx u).continuous_conj g hc hx')
    (fun B u => (B.algebraic hy u).continuous_conj g hc hy')
end ProPath
public def liftGQ (g : GQ) : Gal(ℂ/ℚ) := (galRes_surjective g).choose
@[simp] theorem galRes_liftGQ (g : GQ) : galRes (liftGQ g) = g :=
  (galRes_surjective g).choose_spec
theorem liftGQ_apply (g : GQ) (x : qbar) : liftGQ g (x : ℂ) = (g x : ℂ) := by
  rw [← coe_galRes, galRes_liftGQ]
namespace ProPath
section
variable {K : IntermediateField ℚ ℂ} [NumberField K]
    {R : Type} [CommRing R] [Algebra K R]
    [ProGalois] [SmoothCurve K R]
public def galK (x y : Sol (RingHom.id K) R) (g : GK K) :
    ProPath (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ)) ≃ₜ ProPath (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ)) :=
  gal (liftGQ g)
    (x.conj_extend_fixed (by rw [galRes_liftGQ]; exact g.property))
    (y.conj_extend_fixed (by rw [galRes_liftGQ]; exact g.property))
variable (x y z : Sol (RingHom.id K) R)
theorem galK_rel (g : GK K) (p : ProPath (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ)))
    (h : galRes σ = g) :
    GalRel σ p (galK x y g p) := by
  unfold galK
  exact (galRel ..).of_galRes_eq (x.algebraic_extend _) (y.algebraic_extend _)
    (by rw [galRes_liftGQ,h])
theorem galK_mul (g h : GK K) (p) :
    galK x y (h*g) p = galK x y h (galK x y g p) :=
  (galK_rel x y _ p (σ := liftGQ h * liftGQ g) (by simp)).unique
    ((galK_rel _ _ g p (galRes_liftGQ _)).mul (galK_rel _ _ h _ (galRes_liftGQ _)))
@[simp] theorem galK_one (p) : galK x y 1 p = p :=
  (galK_rel x y 1 p (σ := 1) (by simp)).unique (.one p)
theorem galK_trans (g : GK K) (p q) :
    galK x z g (p.trans q) = (galK x y g p).trans (galK y z g q) :=
  gal_trans _ _ _ _ _ _
theorem continuous_galK {X : Type*} [TopologicalSpace X] {g : X → GK K}
    {p : X → ProPath (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ))}
    (hc : Continuous g) (hp : Continuous p) :
    Continuous (fun t => galK x y (g t) (p t)) := by
  exact continuous_gal (x.algebraic_extend _) (y.algebraic_extend _)
    (g := fun t => liftGQ (g t))
    (fun t => x.conj_extend_fixed (by rw [galRes_liftGQ]; exact (g t).property))
    (fun t => y.conj_extend_fixed (by rw [galRes_liftGQ]; exact (g t).property))
    (by simpa [Function.comp_def] using continuous_subtype_val.comp hc)
    hp
end
end ProPath
end Curves
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Drive.AGL ===
section
section
noncomputable section
open Matrix
namespace OAI.NumberTheory.Transcendence
public structure AGL (ι R : Type*) [DecidableEq ι] [Fintype ι] [CommRing R] where
  lin : GL ι R
  offset : ι → R
namespace AGL
theorem ext {ι R : Type*} [DecidableEq ι] [Fintype ι] [CommRing R] {g h : AGL ι R} (h1 : g.lin = h.lin) (h2 : g.offset = h.offset) : g = h := by cases g; cases h; cases h1; cases h2; rfl
variable {ι R S T : Type*} [DecidableEq ι] [Fintype ι] [CommRing R] [CommRing S] [CommRing T]
public def act (g : AGL ι R) (x : ι → R) : ι → R :=
  g.lin.val *ᵥ x + g.offset
public instance : Mul (AGL ι R) := ⟨fun g h => ⟨g.lin * h.lin, g.act h.offset⟩⟩
public instance : One (AGL ι R) := ⟨⟨1, 0⟩⟩
public instance : Inv (AGL ι R) := ⟨fun g => ⟨g.lin⁻¹, -(g.lin⁻¹.val *ᵥ g.offset)⟩⟩
section
variable (g h : AGL ι R)
@[simp] lemma lin_mul : (g * h).lin = g.lin * h.lin := rfl
@[simp] lemma lin_one : (1 : AGL ι R).lin = 1 := rfl
@[simp] lemma lin_inv : g⁻¹.lin = g.lin⁻¹ := rfl
@[simp] lemma offset_mul : (g * h).offset = g.act h.offset := rfl
@[simp] lemma offset_one : (1 : AGL ι R).offset = 0 := rfl
lemma offset_inv : g⁻¹.offset = -(g.lin⁻¹.val *ᵥ g.offset) := rfl
@[simp] lemma act_zero : g.act 0 = g.offset := by simp [act]
@[simp] lemma act_one (x : ι → R) : (1 : AGL ι R).act x = x := by simp [act]
lemma act_mul (x : ι → R) : (g * h).act x = g.act (h.act x) := by
  simp [act, mulVec_add, add_assoc]
end
public instance : Group (AGL ι R) where
  one_mul g := AGL.ext (by simp) (by simp)
  mul_one g := AGL.ext (by simp) (by simp)
  mul_assoc g h i := AGL.ext (by simp [mul_assoc]) (by simp [act_mul])
  inv_mul_cancel g := AGL.ext (by simp) (by simp [act, offset_inv])
lemma ext_act {g h : AGL ι R} (H : ∀ x, g.act x = h.act x) : g = h := by
  have hb : g.offset = h.offset := by simpa using H 0
  exact AGL.ext (Units.ext <| mulVec_injective <| funext fun x => by
    simpa [act, hb] using H x) hb
public def linear : GL ι R →* AGL ι R where
  toFun A := ⟨A, 0⟩
  map_one' := rfl
  map_mul' A B := AGL.ext rfl (by simp)
@[simp] lemma lin_linear (A : GL ι R) : (linear A).lin = A := rfl
@[simp] lemma offset_linear (A : GL ι R) : (linear A).offset = 0 := rfl
@[simp] lemma act_linear (A : GL ι R) (x) : (linear A).act x = A.val *ᵥ x := by simp [act]
public def shift (x : ι → R) : AGL ι R := ⟨1, x⟩
section
variable (x y : ι → R)
@[simp] lemma lin_shift : (shift x).lin = 1 := rfl
@[simp] lemma offset_shift : (shift x).offset = x := rfl
@[simp] lemma act_shift : (shift x).act y = y + x := by simp [act]
@[simp] lemma shift_zero : shift (0 : ι → R) = 1 := rfl
lemma shift_add : shift (x + y) = shift x * shift y :=
  AGL.ext (by simp) (by simp [add_comm])
lemma shift_neg : shift (-x) = (shift x)⁻¹ :=
  inv_eq_of_mul_eq_one_left (by simp [← shift_add]) |>.symm
lemma conj_shift (g : AGL ι R) (x : ι → R) :
    g * shift x * g⁻¹ = shift (g.lin.val *ᵥ x) := by
  rw [mul_inv_eq_iff_eq_mul]
  exact AGL.ext (by simp) (by simp [act, add_comm])
lemma decompose (g : AGL ι R) :
    shift g.offset * linear g.lin = g :=
  AGL.ext (by simp) (by simp)
end
public def map (f : R →+* S) : AGL ι R →* AGL ι S where
  toFun g := ⟨GeneralLinearGroup.map f g.lin, f ∘ g.offset⟩
  map_one' := AGL.ext (by simp) (by ext; simp)
  map_mul' g h := AGL.ext (by simp) (by
    funext i
    simp [act, RingHom.map_mulVec])
section
variable (f : R →+* S) (g : AGL ι R)
@[simp] lemma lin_map : (map f g).lin = GeneralLinearGroup.map f g.lin := rfl
@[simp] lemma offset_map : (map f g).offset = f ∘ g.offset := rfl
@[simp] lemma map_linear (A : GL ι R) :
    map f (linear A) = linear (GeneralLinearGroup.map f A) :=
  AGL.ext rfl (by ext; simp)
@[simp] lemma map_shift (x : ι → R) : map f (shift x) = shift (f ∘ x) :=
  AGL.ext (by simp) rfl
lemma map_act (x : ι → R) : f ∘ g.act x = (map f g).act (f ∘ x) := by
  exact congrArg offset (_root_.map_mul (map f) g (shift x))
@[simp] lemma map_id : map (RingHom.id R) g = g := rfl
lemma map_map (f : S →+* T) (h : R →+* S) (g : AGL ι R) :
    map f (map h g) = map (f.comp h) g := rfl
end
public inductive Coord (ι : Type*)
  | lin (i j : ι)
  | linInv (i j : ι)
  | offset (i : ι)
  | offsetInv (i : ι)
  deriving DecidableEq, Fintype
@[simp]
public def coord (g : AGL ι R) : Coord ι → R
  | .lin i j => g.lin.val i j
  | .linInv i j => g.lin⁻¹.val i j
  | .offset i => g.offset i
  | .offsetInv i => g⁻¹.offset i
lemma coord_injective : Function.Injective (coord (ι := ι) (R := R)) := by
  intro g h e
  exact AGL.ext (Units.ext <| Matrix.ext fun i j => congrFun e (.lin i j))
    (funext fun i => congrFun e (.offset i))
lemma coord_map (f : R →+* S) (g : AGL ι R) :
    (map f g).coord = f ∘ g.coord := by
  funext v
  cases v with
  | offsetInv => rw [coord, ← map_inv]; rfl
  | _ => rfl
public instance [Finite R] : Finite (AGL ι R) :=
  .of_injective coord coord_injective
public instance [Finite R] : Fintype (AGL ι R) := Fintype.ofFinite _
lemma card_le [Fintype R] :
    Fintype.card (AGL ι R) ≤ Fintype.card R ^ Fintype.card (Coord ι) := by
  simpa using Fintype.card_le_of_injective (coord (ι := ι) (R := R)) coord_injective
end AGL
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
variable {m n K : Type*}
public def MatSmall [Norm K] (h : ℝ) (A : Matrix m n K) : Prop :=
  ∀ i j, ‖A i j‖ ≤ Real.exp h
public def LowRank [Fintype n] [Field K] (r : ℝ) (A : Matrix m n K) : Prop :=
  (A.rank : ℝ) ≤ r
public def Near [Fintype n] [NormedField K] (r h : ℝ) (A B : Matrix m n K) : Prop :=
  ∃ X, LowRank r X ∧ MatSmall h (A - B - X)
public structure Coord (m n K : Type*) [Fintype m] [Fintype n] [Semiring K] where
  mat : Matrix m n K
  inv : Matrix n m K
  mat_inv [DecidableEq m] : mat * inv = 1
  inv_mat [DecidableEq n] : inv * mat = 1
namespace Coord
variable {p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Semiring K]
@[simp] theorem mat_inv_simp [DecidableEq m] (G : Coord m n K) : G.mat * G.inv = 1 := G.mat_inv
@[simp] theorem inv_mat_simp [DecidableEq n] (G : Coord m n K) : G.inv * G.mat = 1 := G.inv_mat
public def symm (G : Coord m n K) : Coord n m K where
  mat := G.inv
  inv := G.mat
  mat_inv := G.inv_mat
  inv_mat := G.mat_inv
public def comp (G : Coord m n K) (H : Coord n p K) : Coord m p K where
  mat := G.mat * H.mat
  inv := H.inv * G.inv
  mat_inv := by
    intro
    classical
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc H.mat, mat_inv, Matrix.one_mul, mat_inv]
  inv_mat := by
    intro
    classical
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc G.inv, inv_mat, Matrix.one_mul, inv_mat]
public def change (G : Coord m n K) (H : Coord p q K) (A : Matrix n q K) : Matrix m p K :=
  G.mat * A * H.inv
public def Small [Norm K] (G : Coord m n K) (h : ℝ) : Prop :=
  MatSmall h G.mat ∧ MatSmall h G.inv
end Coord
variable {ι : Type*} [Fintype ι] {μ ν : ι → Type*} [CommMonoid K]
public def piKronecker (A : ∀ i, Matrix (μ i) (ν i) K) : Matrix (∀ i, μ i) (∀ i, ν i) K :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)
theorem piKronecker_apply (A : ∀ i, Matrix (μ i) (ν i) K)
    (x : ∀ i, μ i) (y : ∀ i, ν i) :
    piKronecker A x y = ∏ i, A i (x i) (y i) := rfl
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Torsion.ZHat ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
public instance zhatFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩
public abbrev ZHat := ∀ p : Nat.Primes, ℤ_[p.val]
public abbrev QZ := AddCircle (1 : ℚ)
namespace ZHat
open Function Topology Filter
public def proj (p : Nat.Primes) : ZHat →+* ℤ_[p.val] :=
  Pi.evalRingHom _ _
@[simp] lemma proj_apply (p : Nat.Primes) (x : ZHat) : proj p x = x p := rfl
lemma continuous_proj (p : Nat.Primes) : Continuous (proj p) :=
  continuous_apply p
lemma surjective_proj (p : Nat.Primes) : Surjective (proj p) := by
  classical
  exact fun x => ⟨Pi.single p x, by simp⟩
lemma dvd_iff {x y : ZHat} : x ∣ y ↔ ∀ p, x p ∣ y p := by
  refine ⟨fun h p => map_dvd (proj p) h, fun h => ?_⟩
  choose z hz using h
  exact ⟨z, funext hz⟩
lemma prime_pow_dvd (p : Nat.Primes) (k : ℕ) {x : ZHat} :
    (p.val : ZHat) ^ k ∣ x ↔ (p.val : ℤ_[p.val]) ^ k ∣ x p := by
  simp only [dvd_iff, Pi.pow_apply, Pi.natCast_apply]
  refine ⟨fun h => h p, fun h q => ?_⟩
  rcases eq_or_ne q p with (rfl | hp)
  · exact h
  · have hunit : IsUnit (p.val : ℤ_[q.val]) := by
      rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff, Nat.coprime_primes q.2 p.2]
      exact fun e => hp (Subtype.ext e)
    exact (hunit.pow k).dvd
public instance : CharZero ZHat := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  constructor
  intro m n h
  simpa using congrArg (proj p) h
lemma exists_mod (m : ℕ) (h : m ≠ 0) :
    ∃ f : ZHat →+* ZMod m, ∀ x, f x = 0 → (m : ZHat) ∣ x := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => contradiction
  | prime_pow p k hp =>
    let q : Nat.Primes := ⟨p, hp⟩
    have : Fact p.Prime := ⟨hp⟩
    change ∃ f : ZHat →+* ZMod (q.val ^ k), _
    refine ⟨(PadicInt.toZModPow k).comp (proj q), fun x hx => ?_⟩
    rw [Nat.cast_pow, prime_pow_dvd q]
    rwa [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
  | coprime a b ha hb hc ia ib =>
    obtain ⟨f, hf⟩ := ia (by omega)
    obtain ⟨g, hg⟩ := ib (by omega)
    let e := (ZMod.chineseRemainder hc).symm
    refine ⟨e.toRingHom.comp (f.prod g), fun x hx => ?_⟩
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp (e.map_eq_zero_iff.mp hx)
    have hab : IsCoprime (a : ZHat) (b : ZHat) := by
      simpa using hc.isCoprime.map (Int.castRingHom ZHat)
    rw [Nat.cast_mul]
    exact hab.mul_dvd (hf x h₁) (hg x h₂)
public def mod (m : ℕ) [NeZero m] : ZHat →+* ZMod m :=
  (exists_mod m (NeZero.ne _)).choose
section Mod
variable (m : ℕ) [NeZero m]
lemma mod_eq_zero (x : ZHat) :
    mod m x = 0 ↔ (m : ZHat) ∣ x := by
  refine ⟨(exists_mod m (NeZero.ne _)).choose_spec _, ?_⟩
  rintro ⟨y, rfl⟩
  simp
lemma mod_eq (x y : ZHat) :
    mod m x = mod m y ↔ (m : ZHat) ∣ x - y := by
  rw [← sub_eq_zero, ← map_sub, mod_eq_zero]
lemma dvd_sub_mod_val (x : ZHat) : (m : ZHat) ∣ x - (mod m x).val := by
  rw [← mod_eq]
  simp
lemma ker_mod : RingHom.ker (mod m) = Ideal.span {(m : ZHat)} := by
  ext x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, mod_eq_zero]
lemma surjective_mod : Surjective (mod m) :=
  ZMod.ringHom_surjective _
lemma eq_mod (f : ZHat →+* ZMod m) : f = mod m := by
  ext x
  simpa [sub_eq_zero] using map_dvd f (dvd_sub_mod_val m x)
lemma continuous_mod : Continuous (mod m) := by
  refine continuous_iff_isClosed.mpr (fun s _ => ?_)
  rw [show mod m ⁻¹' s = ⋃ i ∈ s, {x | mod m x = i} by ext; simp]
  refine s.toFinite.isClosed_biUnion (fun i _ => ?_)
  obtain ⟨y, rfl⟩ := surjective_mod m i
  let f (z : ZHat) := (m : ZHat) * z + y
  rw [show {x | mod m x = mod m y} = Set.range f by
    ext x
    simp only [Set.mem_ofPred_eq, mod_eq, dvd_def, sub_eq_iff_eq_add, Set.mem_range, f]
    exact exists_congr fun _ => eq_comm]
  exact (isCompact_range (by unfold f; fun_prop)).isClosed
end Mod
lemma cast_mod {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) (x : ZHat) :
    (mod n x).cast = mod m x := by
  exact DFunLike.congr_fun (eq_mod _ ((ZMod.castHom h (ZMod m)).comp (mod n))) _
lemma mod_eq_of_dvd {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) {x y : ZHat}
    (e : mod n x = mod n y) : mod m x = mod m y := by
  rw [← cast_mod h x, ← cast_mod h y, e]
lemma mod_prime_pow (p : Nat.Primes) (k : ℕ) (x : ZHat) :
    mod (p.val ^ k) x = PadicInt.toZModPow k (x p) :=
  DFunLike.congr_fun (eq_mod _ ((PadicInt.toZModPow k).comp (proj p))).symm _
lemma mod_prime (p : Nat.Primes) (x : ZHat) :
    mod p.val x = PadicInt.toZMod (x p) :=
  DFunLike.congr_fun (eq_mod _ (PadicInt.toZMod.comp (proj p))).symm _
lemma eq_of_mod {x y : ZHat} (h : ∀ m : ℕ, [NeZero m] → mod m x = mod m y) :
    x = y := by
  funext p
  refine PadicInt.ext_of_toZModPow.mp (fun k => ?_)
  rw [← mod_prime_pow, ← mod_prime_pow, h]
lemma exists_all_pnat {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (s : ℕ+ → Set X) (hc : ∀ m, IsClosed (s m)) (hne : ∀ m, (s m).Nonempty)
    (hd : ∀ (m n : ℕ+), m.val ∣ n.val → s n ⊆ s m) :
    ∃ x, ∀ m, x ∈ s m := by
  simp only [← Set.mem_iInter]
  refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed s ?_ hne
    (fun m => (hc m).isCompact) hc
  intro m n
  exact ⟨m*n, hd _ _ (dvd_mul_right m.val n.val), hd _ _ (dvd_mul_left n.val m.val)⟩
lemma exists_of_compatible (f : ∀ m : ℕ+, ZMod m)
    (h : ∀ m n : ℕ+, m.val ∣ n.val → (f n).cast = f m) :
    ∃ x, ∀ m : ℕ+, mod m x = f m := by
  apply exists_all_pnat (fun m => {x | mod m x = f m}) (fun m =>
    isClosed_eq (continuous_mod _) continuous_const) (fun m => surjective_mod _ _)
  intro m n d x hx
  change mod m x = f m
  rw [← cast_mod d, show mod n x = f n from hx, h _ _ d]
public def lift (f : ∀ m : ℕ+, ZMod m)
    (h : ∀ m n : ℕ+, m.val ∣ n.val → (f n).cast = f m) : ZHat :=
  (exists_of_compatible f h).choose
@[simp]
lemma mod_lift (f : ∀ m : ℕ+, ZMod m)
    (h : ∀ m n : ℕ+, m.val ∣ n.val → (f n).cast = f m)
    (m : ℕ+) : mod m (lift f h) = f m :=
  (exists_of_compatible f h).choose_spec m
lemma hasBasis_mod (x : ZHat) :
    (𝓝 x).HasBasis (fun _ : ℕ+ => True) (fun m => {y | mod m y = mod m x}) := by
  constructor
  intro s
  simp only [true_and]
  constructor
  · intro hs
    obtain ⟨u, hus, hu, hx⟩ := mem_nhds_iff.mp hs
    by_contra! h
    let t (m : ℕ+) := {y | mod m y = mod m x} ∩ uᶜ
    have hc m : IsClosed (t m) :=
      (isClosed_eq (continuous_mod _) continuous_const).inter hu.isClosed_compl
    have hn m : (t m).Nonempty := by
      obtain ⟨y, h₁, h₂⟩ := Set.not_subset.mp (h m)
      exact ⟨y, h₁, fun hy => h₂ (hus hy)⟩
    obtain ⟨y, hy⟩ := exists_all_pnat t hc hn
      (fun _ _ d _ hz => ⟨mod_eq_of_dvd d hz.1, hz.2⟩)
    have he : y = x := eq_of_mod (fun m _ => (hy ⟨m, NeZero.pos _⟩).1)
    subst y
    exact (hy 1).2 hx
  · rintro ⟨m, hm⟩
    exact mem_of_superset ((continuous_mod (m:ℕ)).continuousAt
      (show {mod m x} ∈ 𝓝 _ from (isOpen_discrete _).mem_nhds rfl)) hm
lemma tendsto_iff {X : Type*} {l : Filter X} {f : X → ZHat} {x : ZHat} :
    Tendsto f l (𝓝 x) ↔ ∀ m : ℕ+, ∀ᶠ i in l, mod m (f i) = mod m x := by
  simp only [(hasBasis_mod x).tendsto_right_iff, true_implies, Set.mem_ofPred_eq]
lemma continuous_iff {X : Type*} [TopologicalSpace X] {f : X → ZHat} :
    Continuous f ↔ ∀ m : ℕ+, Continuous (mod m ∘ f) := by
  refine ⟨fun h m => (continuous_mod _).comp h, fun h => ?_⟩
  exact continuous_iff_continuousAt.mpr (fun x => tendsto_iff.mpr (fun m =>
    (h m).continuousAt (show {mod m (f x)} ∈ 𝓝 _ from (isOpen_discrete _).mem_nhds rfl)))
lemma denseRange_natCast : DenseRange (Nat.cast : ℕ → ZHat) := by
  intro x
  refine mem_closure_iff_nhds.mpr (fun t ht => ?_)
  obtain ⟨m, _, hm⟩ := (hasBasis_mod x).mem_iff.mp ht
  exact ⟨(mod m x).val, hm (by simp), (mod m x).val, rfl⟩
lemma denseRange_intCast : DenseRange (Int.cast : ℤ → ZHat) := by
  intro x
  refine closure_mono ?_ (denseRange_natCast x)
  rintro _ ⟨n, rfl⟩
  exact ⟨(n:ℤ), by simp⟩
end ZHat
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Drive.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Drive
open Matrix MatrixApprox
public structure Vertex (K : IntermediateField ℚ ℂ) (ι : Type) [DecidableEq ι] [Fintype ι] where
  P : GL ι ℂ
  gal : GK K →* GL ι ZHat
theorem _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.ext : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {ι : Type} {inst : DecidableEq.{1} ι} {inst_1 : Fintype.{0} ι} {x y : OAI.NumberTheory.Transcendence.Drive.Vertex K ι}, Eq.{1} x.P y.P → Eq.{1} x.gal y.gal → Eq.{1} x y := by intros; rename_i _x _y _h1 _h2; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.ext_iff : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {ι : Type} {inst : DecidableEq.{1} ι} {inst_1 : Fintype.{0} ι} {x y : OAI.NumberTheory.Transcendence.Drive.Vertex K ι}, Eq.{1} x y ↔ Eq.{1} x.P y.P ∧ Eq.{1} x.gal y.gal := by intros; refine ⟨by rintro rfl; simp, by rintro ⟨_h0, _h1⟩; exact _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.ext _h0 _h1⟩
variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
public def Vertex.galMod (V : Vertex K ι) (n : ℕ) [NeZero n] :
    GK K →* GL ι (ZMod n) :=
  (GeneralLinearGroup.map (ZHat.mod n)).comp V.gal
public def Vertex.dR (V : Vertex K ι) : AGL ι ℤ →* AGL ι ℂ :=
  (MulAut.conj (AGL.linear V.P)).toMonoidHom.comp (AGL.map (Int.castRingHom ℂ))
lemma Vertex.dR_shift (V : Vertex K ι) (x : ι → ℤ) :
    V.dR (AGL.shift x) = AGL.shift (V.P.val *ᵥ fun i => (x i : ℂ)) := by
  simp [Vertex.dR, AGL.conj_shift, Function.comp_def]
public structure Deck (K : IntermediateField ℚ ℂ) (ι : Type) [DecidableEq ι] [Fintype ι] (n : ℕ) where
  H : Type
  [decEq : DecidableEq H]
  [fin : Fintype H]
  [ne : Nonempty H]
  frame : H → AGL ι (ZMod n)
  gal : GK K →* Equiv.Perm H
  move : (ι → ℤ) → Equiv.Perm H
  threshold : ℕ
  tile : ℕ → H → AGL ι ℤ
public instance {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι] {n : ℕ} (D : Deck K ι n) : DecidableEq D.H := D.decEq
public instance {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι] {n : ℕ} (D : Deck K ι n) : Fintype D.H := D.fin
public instance {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι] {n : ℕ} (D : Deck K ι n) : Nonempty D.H := D.ne
variable {n : ℕ} {J : Type} [DecidableEq J] [Fintype J]
public structure SmallRep (d : ℕ) (ρ : AGL ι ℂ →* Matrix J J ℂ) : Prop where
  card : (Fintype.card J : ℝ) ≤ Real.exp d
  polynomial (i j : J) :
    ∃ p : MvPolynomial (AGL.Coord ι) ℤ, p.totalDegree ≤ d ∧
      (∑ e ∈ p.support, ‖p.coeff e‖) ≤ Real.exp d ∧
      ∀ g, MvPolynomial.aeval g.coord p = ρ g i j
public def Cube (ι : Type) (A : ℕ) :=
  {a : ι → ℤ // ∀ i, (a i).natAbs ≤ A}
public instance {A : ℕ} : Fintype (Cube ι A) := by
  let f : Cube ι A → ι → Set.Icc (-(A : ℤ)) (A : ℤ) :=
    fun a i => ⟨a.1 i, by have := a.2 i; constructor <;> omega⟩
  exact Fintype.ofInjective f fun _ _ h =>
    Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
namespace Deck
variable (D : Deck K ι n)
public def center (B : ℕ) (h : D.H) : AGL ι (ZMod n) :=
  (AGL.map (Int.castRingHom _) (D.tile B h))⁻¹ * D.frame h
public structure Good [NeZero n] (V : Vertex K ι) (c A : ℕ) : Prop where
  card : Fintype.card D.H ≤ (n * A)^c
  small {B : ℕ} (hB : 2 ≤ B) (hBA : B ≤ A) (h : D.H) (i : AGL.Coord ι) :
    ((D.tile B h).coord i).natAbs ≤ B^c
  frame_gal (σ : GK K) (h : D.H) :
    D.frame (D.gal σ h) = AGL.linear (V.galMod n σ) * D.frame h
  frame_move (a : ι → ℤ) (h : D.H) :
    D.frame (D.move a h) = AGL.shift (fun i => (a i : ZMod n)) * D.frame h
  move_add (a b : ι → ℤ) : D.move (a + b) = D.move a * D.move b
public abbrev State (m : ℕ) (J : Type) := (D.H × Fin m) × J
variable {m : ℕ}
public def Invariant (M : Matrix (D.State m J) (D.State m J) qbar) : Prop :=
  ∀ (σ : GK K) h' b' j' h b j, (σ : GQ) (M ((h', b'), j') ((h, b), j)) =
    M ((D.gal σ h', b'), j') ((D.gal σ h, b), j)
variable (V : Vertex K ι) (ρ : AGL ι ℂ →* Matrix J J ℂ)
public def ideal (m : ℕ) (a : ι → ℤ) : Matrix (D.State m J) (D.State m J) ℂ :=
  of fun ((h', b'), j') ((h, b), j) =>
    if h' = D.move a h ∧ b' = b then ρ (V.dR (AGL.shift a)) j' j else 0
public def Localizes (B : ℕ) (M : Matrix (D.State m J) (D.State m J) ℂ) : Prop :=
  ∀ h' b' h b, ∃ z : ℂ, (z ≠ 0 → D.center B h' = D.center B h) ∧
    ∀ j' j,
      M ((h', b'), j') ((h, b), j) = z * ρ (V.dR (D.tile B h' * (D.tile B h)⁻¹)) j' j
end Deck
public structure Gate (V : Vertex K ι) (D : Deck K ι n) (ρ : AGL ι ℂ →* Matrix J J ℂ)
    (k c A d m : ℕ) where
  mat : Cube ι A → Matrix (D.State m J) (D.State m J) qbar
  invariant (a) : D.Invariant (mat a)
  height :
    Arith.affineHeight (fun t : Cube ι A × D.State m J × D.State m J =>
      mat t.1 t.2.1 t.2.2) ≤ c * m * Real.log ((n : ℝ) * d * A)
  ref (a) :
    MatSmall (-((k : ℝ) * m)) ((mat a).map qbar.val - D.ideal V ρ m a.1)
  loc (a : Cube ι A) {B : ℕ} :
    2 ≤ B → B ≤ A → (∀ i, (a.1 i).natAbs ≤ B) →
    ∃ M, D.Localizes V ρ B M ∧
      Near ((Fintype.card (D.State m J) : ℝ) / B) (-((B : ℝ) * m)) ((mat a).map qbar.val) M
public structure Deck.Works (D : Deck K ι n) [NeZero n] (V : Vertex K ι) (Q : Prop)
    (k c A : ℕ) : Prop extends D.Good V c A where
  quant : Q → D.threshold = 0
  gate {J : Type} [DecidableEq J] [Fintype J] {d m : ℕ}
      {ρ : AGL ι ℂ →* Matrix J J ℂ} :
    2 ≤ d → (n * d * A)^c ≤ m → D.threshold ≤ m →
      SmallRep d ρ → Nonempty (Gate V D ρ k c A d m)
public def Vertex.HasDecks (V : Vertex K ι) (Q : Prop) (k c : ℕ) : Prop :=
  ∀ {n A : ℕ} [NeZero n], 2 ≤ n → 2 ≤ A →
    ∃ D : Deck K ι n, D.Works V Q k c A
public def Vertex.Ready (V : Vertex K ι) (Q : Prop) : Prop :=
  ∀ k : ℕ, ∃ c : ℕ, 2 ≤ c ∧ V.HasDecks Q k c
variable {Q Q' : Prop}
lemma Vertex.HasDecks.mono {V : Vertex K ι} {k c : ℕ} (hv : V.HasDecks Q k c)
    (h : Q' → Q) : V.HasDecks Q' k c := by
  intro n A _ hn hA
  obtain ⟨D, hd⟩ := hv hn hA
  exact ⟨D, { hd with quant := hd.quant ∘ h }⟩
lemma Vertex.Ready.mono {V : Vertex K ι} (hv : V.Ready Q)
    (h : Q' → Q) : V.Ready Q' := by
  intro k
  obtain ⟨c, hc, hv'⟩ := hv k
  exact ⟨c, hc, hv'.mono h⟩
end OAI.NumberTheory.Transcendence.Drive
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RSys.Matrix ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
open scoped Kronecker TensorProduct
public structure FI where
  α : Type
  [dec : DecidableEq α]
  [fin : Fintype α]
public instance _mtInst_102 : (self : OAI.NumberTheory.Transcendence.Groups.FI) → DecidableEq.{1} self.α := @_root_.OAI.NumberTheory.Transcendence.Groups.FI.dec
public instance _mtInst_103 : (self : OAI.NumberTheory.Transcendence.Groups.FI) → Fintype.{0} self.α := @_root_.OAI.NumberTheory.Transcendence.Groups.FI.fin
public instance : CoeSort FI Type := ⟨FI.α⟩
public abbrev FI.of (n : Type) [DecidableEq n] [Fintype n] : FI := ⟨n⟩
public inductive TensorExpr
  | x
  | one
  | plus (e f : TensorExpr)
  | tens (e f : TensorExpr)
  | dual (e : TensorExpr)
namespace TensorExpr
public abbrev idxFI (e : TensorExpr) (n : FI) : FI :=
  TensorExpr.rec (motive := fun _ => FI) n (.of Unit)
    (fun _ _ i j => .of (i ⊕ j)) (fun _ _ i j => .of (i × j)) (fun _ i => i) e
public abbrev idx (e : TensorExpr) (n : Type) [DecidableEq n] [Fintype n] : Type :=
  e.idxFI (.of n)
end TensorExpr
section linear
variable {m n R S : Type*} [CommRing R] [CommRing S]
variable [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
public def glSum : GL m R × GL n R →* GL (m ⊕ n) R :=
  MonoidHom.toHomUnits
    { toFun := fun x ↦ fromBlocks x.1.val 0 0 x.2.val
      map_one' := fromBlocks_one
      map_mul' := fun x y ↦ by simp [fromBlocks_multiply] }
@[simp]
lemma glSum_val (x : GL m R × GL n R) :
    (glSum x).val = fromBlocks x.1.val 0 0 x.2.val := rfl
@[simp]
lemma glSum_inv_val (x : GL m R × GL n R) :
    ((glSum x)⁻¹).val = fromBlocks (x.1⁻¹).val 0 0 (x.2⁻¹).val := rfl
lemma glSum_injective : Function.Injective (glSum (m := m) (n := n) (R := R)) := by
  intro x y h
  rw [Units.ext_iff, glSum_val, glSum_val, fromBlocks_inj] at h
  exact Prod.ext (Units.ext h.1) (Units.ext h.2.2.2)
public def glTens : GL m R × GL n R →* GL (m × n) R where
  toFun x := x.1.kronecker x.2
  map_one' := Units.ext one_kronecker_one
  map_mul' x y := Units.ext (mul_kronecker_mul x.1.val y.1.val x.2.val y.2.val)
@[simp]
lemma glTens_val (x : GL m R × GL n R) :
    (glTens x).val = x.1.val ⊗ₖ x.2.val := rfl
@[simp]
lemma glTens_inv_val (x : GL m R × GL n R) :
    ((glTens x)⁻¹).val = (x.1⁻¹).val ⊗ₖ (x.2⁻¹).val := rfl
public def glDual : GL n R →* GL n R :=
  MonoidHom.toHomUnits
    { toFun := fun x ↦ (x⁻¹).valᵀ
      map_one' := transpose_one
      map_mul' := fun x y ↦ (transpose_mul (y⁻¹).val (x⁻¹).val) }
@[simp]
lemma glDual_val (x : GL n R) : (glDual x).val = (x⁻¹).valᵀ := rfl
@[simp]
lemma glDual_inv_val (x : GL n R) : ((glDual x)⁻¹).val = x.valᵀ := rfl
@[simp]
lemma glDual_glDual (x : GL n R) : glDual (glDual x) = x := rfl
public def glReindex (e : m ≃ n) : GL m R ≃* GL n R :=
  Units.mapEquiv (reindexRingEquiv R e).toMulEquiv
@[simp]
lemma glReindex_symm (e : m ≃ n) : (glReindex (R := R) e).symm = glReindex e.symm := rfl
@[simp]
lemma glReindex_val (e : m ≃ n) (x : GL m R) :
    (glReindex e x).val = reindex e e x.val := rfl
@[simp]
lemma glReindex_inv_val (e : m ≃ n) (x : GL m R) :
    ((glReindex e x)⁻¹).val = reindex e e (x⁻¹).val := rfl
lemma map_glSum (σ : R →+* S) (x : GL m R) (y : GL n R) :
    GeneralLinearGroup.map σ (glSum (x, y)) =
      glSum (GeneralLinearGroup.map σ x, GeneralLinearGroup.map σ y) := by
  ext i j
  cases i <;> cases j <;> first | rfl | exact map_zero σ
lemma map_glTens (σ : R →+* S) (x : GL m R) (y : GL n R) :
    GeneralLinearGroup.map σ (glTens (x, y)) =
      glTens (GeneralLinearGroup.map σ x, GeneralLinearGroup.map σ y) := by
  ext i j
  exact map_mul σ _ _
lemma map_glDual (σ : R →+* S) (x : GL n R) :
    GeneralLinearGroup.map σ (glDual x) = glDual (GeneralLinearGroup.map σ x) :=
  rfl
lemma map_glReindex (σ : R →+* S) (e : m ≃ n) (x : GL m R) :
    GeneralLinearGroup.map σ (glReindex e x) = glReindex e (GeneralLinearGroup.map σ x) :=
  rfl
public def glLinear : GL n R ≃* ((n → R) ≃ₗ[R] (n → R)) :=
  GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv ..)
lemma glLinear_apply (x : GL n R) (v : n → R) :
    glLinear x v = x.val *ᵥ v := rfl
lemma glLinear_eq_smul (x : GL n R) (v : n → R) :
    glLinear x v = x • v := rfl
lemma glLinear_toLinearMap (x : GL n R) :
    (glLinear x).toLinearMap = x.val.toLin' := rfl
lemma glLinear_symm_val (e : (n → R) ≃ₗ[R] (n → R)) :
    (glLinear.symm e).val = LinearMap.toMatrix' e.toLinearMap := rfl
@[simp]
lemma glLinear_symm_mulVec (e : (n → R) ≃ₗ[R] (n → R)) (v : n → R) :
    (glLinear.symm e).val *ᵥ v = e v :=
  congrArg (fun e => DFunLike.coe e v) (glLinear.apply_symm_apply e)
end linear
namespace TensorExpr
variable {n : Type} [DecidableEq n] [Fintype n] {R S : Type*} [CommRing R] [CommRing S]
public def eval (e : TensorExpr) : GL n R →* GL (e.idx n) R :=
  TensorExpr.rec (motive := fun e => GL n R →* GL (e.idx n) R)
    (.id _) 1 (fun _ _ g h => glSum.comp (g.prod h)) (fun _ _ g h => glTens.comp (g.prod h))
    (fun _ g => glDual.comp g) e
lemma eval_x (g : GL n R) : x.eval g = g := rfl
lemma eval_one (g : GL n R) : one.eval g = 1 := rfl
lemma eval_plus (e f : TensorExpr) (g : GL n R) :
    (plus e f).eval g = glSum (e.eval g, f.eval g) := rfl
lemma eval_tens (e f : TensorExpr) (g : GL n R) :
    (tens e f).eval g = glTens (e.eval g, f.eval g) := rfl
lemma eval_dual (e : TensorExpr) (g : GL n R) : e.dual.eval g = glDual (e.eval g) := rfl
lemma map_eval (σ : R →+* S) (e : TensorExpr) (g : GL n R) :
    GeneralLinearGroup.map σ (e.eval g) = e.eval (GeneralLinearGroup.map σ g) := by
  induction e with
  | x => rfl
  | one => exact map_one (GeneralLinearGroup.map σ)
  | plus _ _ ih jh => rw [eval_plus, eval_plus, map_glSum, ih, jh]
  | tens _ _ ih jh => rw [eval_tens, eval_tens, map_glTens, ih, jh]
  | dual _ ih => rw [eval_dual, eval_dual, map_glDual, ih]
end TensorExpr
variable {m n m' n' R : Type*} [CommRing R]
section sum
variable (m n R) in
public def vecSumEquiv : ((m → R) × (n → R)) ≃ₗ[R] (m ⊕ n → R) :=
  (LinearEquiv.sumArrowLequivProdArrow ..).symm
@[simp]
lemma vecSumEquiv_apply (p : (m → R) × (n → R)) :
    vecSumEquiv m n R p = Sum.elim p.1 p.2 := rfl
@[simp]
lemma vecSumEquiv_symm_apply (v : m ⊕ n → R) :
    (vecSumEquiv m n R).symm v = (v ∘ Sum.inl, v ∘ Sum.inr) := rfl
variable [Fintype m] [Fintype n]
lemma fromBlocks_mulVec_sumElim
    (A : Matrix m' m R) (B : Matrix m' n R) (C : Matrix n' m R) (D : Matrix n' n R)
    (x : m → R) (y : n → R) :
    fromBlocks A B C D *ᵥ Sum.elim x y =
      Sum.elim (A *ᵥ x + B *ᵥ y) (C *ᵥ x + D *ᵥ y) :=
  fromBlocks_mulVec ..
lemma fromBlocks_mulVec_sumElim_diag
    (A : Matrix m' m R) (D : Matrix n' n R) (x : m → R) (y : n → R) :
    fromBlocks A 0 0 D *ᵥ Sum.elim x y = Sum.elim (A *ᵥ x) (D *ᵥ y) := by
  rw [fromBlocks_mulVec_sumElim, zero_mulVec, zero_mulVec, add_zero, zero_add]
lemma fromBlocks_mulVec_vecSumEquiv
    (A : Matrix m' m R) (D : Matrix n' n R) (p : (m → R) × (n → R)) :
    fromBlocks A 0 0 D *ᵥ vecSumEquiv m n R p =
      vecSumEquiv m' n' R ((A.mulVecLin.prodMap D.mulVecLin) p) :=
  fromBlocks_mulVec_sumElim_diag ..
end sum
section tensor
public def vecTensor : (m → R) →ₗ[R] (n → R) →ₗ[R] (m × n → R) :=
  LinearMap.mk₂ R (fun x y i => x i.1 * y i.2)
    (fun _ _ _ => funext fun _ => add_mul ..) (fun _ _ _ => funext fun _ => mul_assoc ..)
    (fun _ _ _ => funext fun _ => mul_add ..) (fun _ _ _ => funext fun _ => mul_left_comm ..)
@[simp]
lemma vecTensor_apply (x : m → R) (y : n → R) (i : m × n) :
    vecTensor x y i = x i.1 * y i.2 := rfl
lemma vecTensor_add_left (x x' : m → R) (y : n → R) :
    vecTensor (x + x') y = vecTensor x y + vecTensor x' y := by
  rw [map_add, LinearMap.add_apply]
lemma vecTensor_smul_left (r : R) (x : m → R) (y : n → R) :
    vecTensor (r • x) y = r • vecTensor x y := by
  rw [map_smul, LinearMap.smul_apply]
lemma vecTensor_single_single [DecidableEq m] [DecidableEq n]
    (i : m) (j : n) (a b : R) :
    vecTensor (Pi.single i a) (Pi.single j b) = Pi.single (i, j) (a * b) := by
  funext ⟨k, l⟩
  by_cases h : l = j <;> simp [Pi.single_apply, h, ite_mul]
section equivalence
variable [Finite m] [Finite n]
variable (m n R) in
public def vecTensorEquiv : (m → R) ⊗[R] (n → R) ≃ₗ[R] (m × n → R) :=
  ((Pi.basisFun R m).tensorProduct (Pi.basisFun R n)).equivFun
@[simp]
lemma vecTensorEquiv_tmul (x : m → R) (y : n → R) :
    vecTensorEquiv m n R (x ⊗ₜ[R] y) = vecTensor x y := by
  funext ⟨i, j⟩
  rw [vecTensorEquiv, Module.Basis.equivFun_apply, Module.Basis.tensorProduct_repr_tmul_apply,
    Pi.basisFun_repr, Pi.basisFun_repr]
  exact _root_.mul_comm ..
@[simp]
lemma vecTensorEquiv_symm_vecTensor (x : m → R) (y : n → R) :
    (vecTensorEquiv m n R).symm (vecTensor x y) = x ⊗ₜ[R] y := by
  rw [← vecTensorEquiv_tmul, LinearEquiv.symm_apply_apply]
lemma vecTensor_induction {motive : (m × n → R) → Prop} (v : m × n → R)
    (tmul : ∀ x y, motive (vecTensor x y))
    (add : ∀ u v, motive u → motive v → motive (u + v)) : motive v := by
  obtain ⟨t, rfl⟩ := (vecTensorEquiv m n R).surjective v
  induction t with
  | zero => rw [map_zero]; simpa [vecTensor] using tmul 0 0
  | tmul x y => rw [vecTensorEquiv_tmul]; exact tmul ..
  | add x y ih jh => rw [map_add]; exact add _ _ ih jh
end equivalence
variable [Fintype m] [Fintype n]
lemma dotProduct_vecTensor_vecTensor (x : m → R) (y : n → R) (x' : m → R) (y' : n → R) :
    vecTensor x y ⬝ᵥ vecTensor x' y' = (x ⬝ᵥ x') * (y ⬝ᵥ y') := by
  unfold dotProduct
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..
lemma kronecker_mulVec_vecTensor
    (A : Matrix m' m R) (B : Matrix n' n R) (x : m → R) (y : n → R) :
    (A ⊗ₖ B) *ᵥ vecTensor x y = vecTensor (A *ᵥ x) (B *ᵥ y) := by
  funext i
  exact dotProduct_vecTensor_vecTensor (A i.1) (B i.2) x y
lemma kronecker_mulVec_vecTensorEquiv [Finite m'] [Finite n']
    (A : Matrix m' m R) (B : Matrix n' n R) (t : (m → R) ⊗[R] (n → R)) :
    (A ⊗ₖ B) *ᵥ vecTensorEquiv m n R t =
      vecTensorEquiv m' n' R (TensorProduct.map A.mulVecLin B.mulVecLin t) := by
  induction t with
  | zero => simp
  | tmul x y =>
    rw [vecTensorEquiv_tmul, TensorProduct.map_tmul, vecTensorEquiv_tmul]
    exact kronecker_mulVec_vecTensor ..
  | add x y ih jh => rw [map_add, mulVec_add, map_add, map_add, ih, jh]
end tensor
section dual
variable [Fintype m] [Fintype n]
lemma transpose_mulVec_dotProduct (A : Matrix m n R) (x : m → R) (y : n → R) :
    (Aᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (A *ᵥ y) := by
  rw [mulVec_transpose, dotProduct_mulVec]
variable [DecidableEq m] [DecidableEq n]
lemma dotProductEquiv_transpose_mulVec (A : Matrix m n R) (x : m → R) :
    dotProductEquiv R n (Aᵀ *ᵥ x) =
      A.mulVecLin.dualMap (dotProductEquiv R m x) :=
  LinearMap.ext fun _ => transpose_mulVec_dotProduct ..
lemma dotProduct_glDual_mulVec (g : GL n R) (x y : n → R) :
    ((glDual g).val *ᵥ x) ⬝ᵥ (g.val *ᵥ y) = x ⬝ᵥ y := by
  rw [glDual_val, transpose_mulVec_dotProduct, mulVec_mulVec, Units.inv_mul, one_mulVec]
end dual
end OAI.NumberTheory.Transcendence.Groups
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RSys.Block ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
variable {ι : Type*} {d : ι → Type*}
variable [DecidableEq ι] [Fintype ι] [∀ i, DecidableEq (d i)] [∀ i, Fintype (d i)]
variable {R S : Type*} [CommRing R] [CommRing S]
public def glBlock : (∀ i, GL (d i) R) →* GL (Σ i, d i) R :=
  MonoidHom.toHomUnits
    { toFun := fun x => blockDiagonal' fun i => (x i).val
      map_one' := blockDiagonal'_one
      map_mul' := fun _ _ => blockDiagonal'_mul _ _ }
@[simp]
lemma glBlock_val (x : ∀ i, GL (d i) R) :
    (glBlock x).val = blockDiagonal' fun i => (x i).val := rfl
@[simp]
lemma glBlock_inv_val (x : ∀ i, GL (d i) R) :
    ((glBlock x)⁻¹).val = blockDiagonal' fun i => (x i)⁻¹.val := rfl
lemma glBlock_injective : Function.Injective (glBlock (d := d) (R := R)) := by
  intro x y h
  rw [Units.ext_iff, glBlock_val, glBlock_val, blockDiagonal'_inj] at h
  exact funext fun i => Units.ext (congrFun h i)
lemma map_glBlock (σ : R →+* S) (x : ∀ i, GL (d i) R) :
    GeneralLinearGroup.map σ (glBlock x) =
      glBlock (fun i => GeneralLinearGroup.map σ (x i)) :=
  Units.ext (blockDiagonal'_map (fun i => (x i).val) σ (map_zero σ))
section Continuous
variable {m n : Type*} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
variable [TopologicalSpace R]
lemma continuous_glBlock :
    Continuous (glBlock (d := d) (R := R)) :=
  Units.continuous_iff.mpr
    ⟨(continuous_pi fun i => Units.continuous_val.comp (continuous_apply i)).matrix_blockDiagonal',
     (continuous_pi fun i => Units.continuous_coe_inv.comp (continuous_apply i)).matrix_blockDiagonal'⟩
lemma continuous_glSum :
    Continuous (glSum (m := m) (n := n) (R := R)) :=
  Units.continuous_iff.mpr
    ⟨(Units.continuous_val.comp continuous_fst).matrix_fromBlocks
      continuous_const continuous_const (Units.continuous_val.comp continuous_snd),
     (Units.continuous_coe_inv.comp continuous_fst).matrix_fromBlocks
      continuous_const continuous_const (Units.continuous_coe_inv.comp continuous_snd)⟩
lemma continuous_glReindex (e : m ≃ n) :
    Continuous (glReindex (R := R) e) :=
  Units.continuous_iff.mpr
    ⟨Units.continuous_val.matrix_reindex _ _, Units.continuous_coe_inv.matrix_reindex _ _⟩
lemma continuous_glDual :
    Continuous (glDual (n := n) (R := R)) :=
  Units.continuous_iff.mpr
    ⟨Units.continuous_coe_inv.matrix_transpose, Units.continuous_val.matrix_transpose⟩
lemma continuous_glTens [ContinuousMul R] :
    Continuous (glTens (m := m) (n := n) (R := R)) :=
  Units.continuous_iff.mpr
    ⟨continuous_matrix fun i j =>
      ((Units.continuous_val.comp continuous_fst).matrix_elem i.1 j.1).mul
        ((Units.continuous_val.comp continuous_snd).matrix_elem i.2 j.2),
     continuous_matrix fun i j =>
      ((Units.continuous_coe_inv.comp continuous_fst).matrix_elem i.1 j.1).mul
        ((Units.continuous_coe_inv.comp continuous_snd).matrix_elem i.2 j.2)⟩
end Continuous
section Split
public def blockSplit (d : ι → Type*) (i : ι) :
    (Σ j : ι, d j) ≃ d i ⊕ (Σ j : {j // j ≠ i}, d j) where
  toFun
    | ⟨j, k⟩ => if h : j = i then .inl (h ▸ k) else .inr ⟨⟨j, h⟩, k⟩
  invFun := Sum.elim (fun k => ⟨i, k⟩) (fun ⟨j, k⟩ => ⟨j, k⟩)
  left_inv := by
    rintro ⟨j, k⟩
    dsimp
    split_ifs with h
    · subst j; rfl
    · rfl
  right_inv := by
    rintro (k | ⟨⟨j, h⟩, k⟩) <;> simp_all
lemma glBlock_split (x : ∀ i, GL (d i) R) (i : ι) :
    glReindex (blockSplit d i) (glBlock x) =
      glSum (x i, glBlock (fun j : {j // j ≠ i} => x j)) := by
  apply Units.ext
  apply Matrix.ext
  rintro (k | ⟨j, k⟩) (l | ⟨j', l⟩)
  · exact blockDiagonal'_apply_eq (fun j => (x j).val) _ _ _
  · exact blockDiagonal'_apply_ne (fun j => (x j).val) _ _ j'.2.symm
  · exact blockDiagonal'_apply_ne (fun j => (x j).val) _ _ j.2
  · change blockDiagonal' (fun a => (x a).val) ⟨j, k⟩ ⟨j', l⟩ =
      blockDiagonal' (fun a : {j // j ≠ i} => (x a).val) ⟨j, k⟩ ⟨j', l⟩
    rcases eq_or_ne j j' with h|h
    · subst j'
      rw [blockDiagonal'_apply_eq, blockDiagonal'_apply_eq]
    · rw [blockDiagonal'_apply_ne _ _ _ (fun e => h (Subtype.ext e)),
          blockDiagonal'_apply_ne _ _ _ h]
end Split
section Copies
variable (J : Type*) [DecidableEq J] [Fintype J]
public def glCopies : GL ι R →* GL (J × ι) R :=
  glTens.comp (MonoidHom.inr _ _)
lemma glCopies_val (x : GL ι R) :
    (glCopies J x).val = kronecker 1 x.val := rfl
lemma glCopies_val_apply (x : GL ι R) (ij kl : J × ι) :
    (glCopies J x).val ij kl = if ij.1 = kl.1 then x.val ij.2 kl.2 else 0 := by
  simp [glCopies_val, one_apply]
lemma map_glCopies (σ : R →+* S) (x : GL ι R) :
    GeneralLinearGroup.map σ (glCopies J x) =
      glCopies J (GeneralLinearGroup.map σ x) := by
  simpa [glCopies] using map_glTens σ (1 : GL J R) x
lemma glCopies_mulVec (x : GL ι R) (v : J × ι → R) (j : J) (i : ι) :
    ((glCopies J x).val *ᵥ v) (j, i) = (x.val *ᵥ (fun k => v (j, k))) i := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, glCopies_val_apply, ite_mul]
lemma glCopies_eq_block (x : GL ι R) :
    glCopies J x = glReindex (Equiv.sigmaEquivProd J ι)
      (glBlock (fun _ : J => x)) := by
  apply Units.ext
  ext ⟨j, i⟩ ⟨l, k⟩
  rw [glCopies_val_apply, glReindex_val, glBlock_val]
  change (if j = l then _ else _) =
    blockDiagonal' (fun _ : J => x.val) ⟨j, i⟩ ⟨l, k⟩
  split_ifs with h
  · subst l; rw [blockDiagonal'_apply_eq]
  · rw [blockDiagonal'_apply_ne _ _ _ h]
lemma continuous_glCopies [TopologicalSpace R] :
    Continuous (glCopies J (ι := ι) (R := R)) := by
  simp_rw [show ⇑(glCopies J (ι := ι) (R := R)) = _ from
    funext (glCopies_eq_block (R := R) (ι := ι) J)]
  exact (continuous_glReindex _).comp
    (continuous_glBlock.comp (continuous_pi fun _ => continuous_id))
end Copies
end OAI.NumberTheory.Transcendence.Groups
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Drive.Operations ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Drive
open Matrix Groups
variable {Q : Prop} {K L : IntermediateField ℚ ℂ} {ι J : Type}
variable [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]
variable {δ : ι → Type} [∀ i, DecidableEq (δ i)] [∀ i, Fintype (δ i)]
public instance [IsEmpty ι] : Subsingleton (Vertex K ι) :=
  ⟨fun _ _ => Vertex.ext (Subsingleton.elim ..) (MonoidHom.ext fun _ => Subsingleton.elim ..)⟩
lemma Vertex.continuous_galMod (V : Vertex K ι) (hv : Continuous V.gal) (n : ℕ) [NeZero n] :
    Continuous (V.galMod n) :=
  (ZHat.continuous_mod n).generalLinearGroup_map.comp hv
public def Vertex.baseChange (V : Vertex K ι) (h : K ≤ L) : Vertex L ι where
  P := V.P
  gal := V.gal.comp (Subgroup.inclusion (GK_antitone h))
@[simp]
lemma Vertex.baseChange_P (V : Vertex K ι) (h : K ≤ L) :
    (V.baseChange h).P = V.P := rfl
@[simp]
lemma Vertex.baseChange_gal (V : Vertex K ι) (h : K ≤ L) (σ : GK L) :
    (V.baseChange h).gal σ = V.gal (Subgroup.inclusion (GK_antitone h) σ) := rfl
lemma Vertex.continuous_gal_baseChange {V : Vertex K ι} (hv : Continuous V.gal) (h : K ≤ L) :
    Continuous (V.baseChange h).gal :=
  hv.comp (continuous_subtype_val.subtype_mk _)
public def Deck.baseChange {n : ℕ} (D : Deck K ι n) (h : K ≤ L) : Deck L ι n :=
  { D with gal := D.gal.comp (Subgroup.inclusion (GK_antitone h)) }
lemma Vertex.HasDecks.baseChange {V : Vertex K ι} {k c : ℕ}
    (hv : V.HasDecks Q k c) (h : K ≤ L) :
    (V.baseChange h).HasDecks Q k c := by
  intro n A _ hn hA
  obtain ⟨D, hd⟩ := hv hn hA
  refine ⟨D.baseChange h, {
    quant := hd.quant
    card := hd.card
    small := hd.small
    frame_gal := fun σ => hd.frame_gal (Subgroup.inclusion (GK_antitone h) σ)
    frame_move := hd.frame_move
    move_add := hd.move_add
    gate := ?_
  }⟩
  intro J _ _ d m ρ hd' hm ht hρ
  obtain ⟨G⟩ := hd.gate hd' hm ht hρ
  exact ⟨{ G with invariant := fun a σ => G.invariant a (Subgroup.inclusion (GK_antitone h) σ) }⟩
lemma Vertex.Ready.baseChange {V : Vertex K ι} (hv : V.Ready Q) (h : K ≤ L) :
    (V.baseChange h).Ready Q := by
  intro k
  obtain ⟨c,hc,hv'⟩ := hv k
  exact ⟨c,hc,hv'.baseChange h⟩
namespace Vertex
public def unit (K : IntermediateField ℚ ℂ) (ι : Type) [DecidableEq ι] [Fintype ι] :
    Vertex K ι where
  P := 1
  gal := 1
@[simp] lemma unit_P : (unit K ι).P = 1 := rfl
@[simp] lemma unit_gal (σ : GK K) : (unit K ι).gal σ = 1 := rfl
public def reindex (V : Vertex K ι) (e : ι ≃ J) : Vertex K J where
  P := glReindex e V.P
  gal := (glReindex e).toMonoidHom.comp V.gal
public def sum (V : Vertex K ι) (W : Vertex K J) : Vertex K (ι ⊕ J) where
  P := glSum (V.P, W.P)
  gal := glSum.comp (V.gal.prod W.gal)
public def sigma (V : ∀ i, Vertex K (δ i)) : Vertex K (Σ i, δ i) where
  P := glBlock fun i => (V i).P
  gal := glBlock.comp (MonoidHom.pi fun i => (V i).gal)
public def copies (J : Type) [DecidableEq J] [Fintype J] (V : Vertex K ι) : Vertex K (J × ι) where
  P := glCopies J V.P
  gal := (glCopies J).comp V.gal
section
variable (V : Vertex K ι) (W : Vertex K J)
@[simp] lemma sum_P :
    (V.sum W).P = glSum (V.P, W.P) := rfl
@[simp] lemma sum_gal (σ : GK K) :
    (V.sum W).gal σ = glSum (V.gal σ, W.gal σ) := rfl
@[simp] lemma sum_galMod (n : ℕ) [NeZero n] (σ : GK K) :
    (V.sum W).galMod n σ = glSum (V.galMod n σ, W.galMod n σ) :=
  map_glSum _ _ _
end
section
variable (V : ∀ i, Vertex K (δ i))
@[simp] lemma sigma_P :
    (sigma V).P = glBlock (fun i => (V i).P) := rfl
@[simp] lemma sigma_gal (σ : GK K) :
    (sigma V).gal σ = glBlock (fun i => (V i).gal σ) := rfl
@[simp] lemma sigma_galMod (n : ℕ) [NeZero n] (σ : GK K) :
    (sigma V).galMod n σ = glBlock (fun i => (V i).galMod n σ) :=
  map_glBlock _ _
end
section
variable (V : Vertex K ι)
@[simp] lemma copies_P :
    (V.copies J).P = glCopies J (V.P) := rfl
@[simp] lemma copies_gal (σ : GK K) :
    (V.copies J).gal σ = glCopies J (V.gal σ) := rfl
@[simp] lemma copies_galMod (n : ℕ) [NeZero n] (σ : GK K) :
    (V.copies J).galMod n σ = glCopies J (V.galMod n σ) :=
  map_glCopies _ _ _
end
section
variable (V : Vertex K ι) (e : ι ≃ J)
@[simp] lemma reindex_P :
    (V.reindex e).P = glReindex e (V.P) := rfl
@[simp] lemma reindex_gal (σ : GK K) :
    (V.reindex e).gal σ = glReindex e (V.gal σ) := rfl
@[simp] lemma reindex_galMod (n : ℕ) [NeZero n] (σ : GK K) :
    (V.reindex e).galMod n σ = glReindex e (V.galMod n σ) :=
  rfl
end
lemma continuous_gal_reindex {V : Vertex K ι} (hv : Continuous V.gal) (e : ι ≃ J) :
    Continuous (V.reindex e).gal :=
  (continuous_glReindex e).comp hv
lemma continuous_gal_sum {V : Vertex K ι} {W : Vertex K J}
    (hv : Continuous V.gal) (hw : Continuous W.gal) :
    Continuous (V.sum W).gal :=
  continuous_glSum.comp (hv.prodMk hw)
lemma continuous_gal_sigma {V : ∀ i, Vertex K (δ i)} (hv : ∀ i, Continuous (V i).gal) :
    Continuous (sigma V).gal :=
  continuous_glBlock.comp (continuous_pi hv)
lemma continuous_gal_copies {V : Vertex K ι} (hv : Continuous V.gal) :
    Continuous (V.copies J).gal :=
  (continuous_glCopies J).comp hv
lemma sigma_split (V : ∀ i, Vertex K (δ i)) (i : ι) :
    (sigma V).reindex (blockSplit δ i) =
      (V i).sum (sigma (fun j : {j // j ≠ i} => V j)) :=
  Vertex.ext (glBlock_split _ _) (MonoidHom.ext fun _ => glBlock_split _ _)
lemma copies_eq_sigma (V : Vertex K ι) :
    V.copies J = (sigma fun _ : J => V).reindex (Equiv.sigmaEquivProd J ι) :=
  Vertex.ext (glCopies_eq_block _ _) (MonoidHom.ext fun _ => glCopies_eq_block _ _)
@[simp]
lemma reindex_symm_reindex (V : Vertex K ι) (e : ι ≃ J) :
    (V.reindex e).reindex e.symm = V :=
  Vertex.ext ((glReindex _).symm_apply_apply _) (MonoidHom.ext fun _ => (glReindex _).symm_apply_apply _)
end Vertex
public class Closure : Prop where
  empty {Q : Prop} {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
      [IsEmpty ι] (V : Vertex K ι) : V.Ready Q
  sum {Q : Prop} {K : IntermediateField ℚ ℂ} {ι J : Type}
      [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]
      {V : Vertex K ι} {W : Vertex K J} :
      V.Ready Q → W.Ready Q → (V.sum W).Ready Q
  reindex {Q : Prop} {K : IntermediateField ℚ ℂ} {ι J : Type}
      [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]
      {V : Vertex K ι} :
      V.Ready Q → ∀ e : ι ≃ J, (V.reindex e).Ready Q
namespace Vertex.Ready
variable [Closure]
lemma sum {V : Vertex K ι} {W : Vertex K J} (hv : V.Ready Q) (hw : W.Ready Q) :
    (V.sum W).Ready Q := Closure.sum hv hw
lemma reindex {V : Vertex K ι} (hv : V.Ready Q) (e : ι ≃ J) :
    (V.reindex e).Ready Q := Closure.reindex hv e
lemma sigma {V : ∀ i, Vertex K (δ i)} (hv : ∀ i, (V i).Ready Q) :
    (Vertex.sigma V).Ready Q := by
  induction h : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    cases isEmpty_or_nonempty ι
    · exact Closure.empty _
    · obtain ⟨i⟩ := ‹Nonempty ι›
      rw [← Vertex.reindex_symm_reindex (Vertex.sigma V) (blockSplit δ i), Vertex.sigma_split]
      apply reindex
      apply sum (hv i)
      refine ih _ ?_ (fun j => hv j) rfl
      rw [← h]
      exact Fintype.card_subtype_lt (x := i) (by simp)
variable (J) in
lemma copies {V : Vertex K ι} (hv : V.Ready Q) :
    (V.copies J).Ready Q := by
  rw [Vertex.copies_eq_sigma]
  exact reindex (sigma (fun _ => hv)) _
end Vertex.Ready
end OAI.NumberTheory.Transcendence.Drive
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.LoopD.Qual ===
section
section
namespace OAI.NumberTheory.Transcendence.LoopD
open Matrix MvPolynomial
public def DQual : Prop :=
  ∀ {K : IntermediateField ℚ ℂ} [NumberField K] {ι : Type} [DecidableEq ι] [Fintype ι]
    (V : Drive.Vertex K ι),
  V.Ready False → Continuous V.gal →
  ∀ f : MvPolynomial (ι × ι) K,
    aeval (fun i => V.P.val i.1 i.2) f = 0 →
  ∀ (p : Nat.Primes) (e : ℤ_[p.val] →+* ℂ) (σ : GK K),
    aeval (fun i =>
      (V.P * GeneralLinearGroup.map (e.comp (ZHat.proj p)) (V.gal σ)).val i.1 i.2) f = 0
theorem DQual.rat (d : DQual) {K : IntermediateField ℚ ℂ} [NumberField K] {ι : Type}
    [DecidableEq ι] [Fintype ι] (V : Drive.Vertex K ι)
    (h : V.Ready False) (hc : Continuous V.gal)
    (f : MvPolynomial (ι × ι) ℚ) (hf : aeval (fun i => V.P.val i.1 i.2) f = 0)
    (p : Nat.Primes) (e : ℤ_[p.val] →+* ℂ) (σ : GK K) :
    aeval (fun i =>
      (V.P * GeneralLinearGroup.map (e.comp (ZHat.proj p)) (V.gal σ)).val i.1 i.2) f = 0 := by
  rw [← aeval_map_algebraMap K] at hf ⊢
  exact d V h hc _ hf p e σ
end OAI.NumberTheory.Transcendence.LoopD
end
end

namespace OMA.R_RiemannZetaValues_transcendental_three_R2_H1_R1_H1_R1

def H1 : Prop := OAI.NumberTheory.Transcendence.Curves.ProGalois
def H2 : Prop := OAI.NumberTheory.Transcendence.Drive.Closure
def H3 : Prop := OAI.NumberTheory.Transcendence.Drive.Closure → OAI.NumberTheory.Transcendence.LoopD.DQual
def H4 : Prop := OAI.NumberTheory.Transcendence.Curves.ProGalois → OAI.NumberTheory.Transcendence.Drive.Closure →
  OAI.NumberTheory.Transcendence.LoopD.DQual → OAI.NumberTheory.Transcendence.MixedTate.Hoffman.ActorAssembly

theorem main : H1 → H2 → H3 → H4 → OMA.R_RiemannZetaValues_transcendental_three_R2_H1_R1.H1 :=
  fun h1 h2 h3 h4 => h4 h1 h2 (h3 h2)

end OMA.R_RiemannZetaValues_transcendental_three_R2_H1_R1_H1_R1
