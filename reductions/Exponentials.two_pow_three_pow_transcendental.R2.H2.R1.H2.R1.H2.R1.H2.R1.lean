import OMAReductions.R_Exponentials_two_pow_three_pow_transcendental_R2_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/Transcendence, license Apache-2.0).
This closed atomic reduction tree partitions the 649-module (~6.72 MB stripped)
proof into 15 reductions and 16 leaf proofs, each <= 460 KB and <= 60 local
definitions per reduction. The `scl` tactic / `Arith.Scl.*` and `generic_point`
modules were replaced with direct Mathlib proofs, and all disallowed `set_option`,
`attribute`, `notation`, and `@[...]` directives were replaced with plain Lean 4.33.1.
-/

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
      mul_mem' := fun h g => RegAt.mul h g
      add_mem' := fun h g => RegAt.add h g
      algebraMap_mem' := fun _ => regAt_const }
  cont _ h := RegAt.continuousAt h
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
  apply Hom.ext; intro a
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
  apply Hom.ext; intro a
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
  refine ⟨R, i, (g ≫ f), q, ?_, hq⟩
  filter_upwards [h] with z hz
  rw [Function.comp_apply, hz, Function.comp_apply, Function.comp_apply, pt.pt_comp]
variable (f : X ⟶ Y) {π : X ⟶ S} {s : S.pt ℂ}
theorem regAt_anOf {π' : Y ⟶ S'} {s' : S'.pt ℂ}
    (h : ∀ x : π.An s, π'.pt (f.pt x.1) = s') (x : π.An s) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (f.anOf h) x :=
  regAt_subtype.mpr ((f.regAt_pt _).comp regAt_subtype_val)
theorem regAt_anSq {π' : Y ⟶ S'} {s' : S'.pt ℂ}
    (g : S ⟶ S') (w : (f ≫ π') = (π ≫ g)) (hs : g.pt s = s') (x : π.An s) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (f.anSq g w hs) x := f.regAt_anOf _ x
theorem regAt_an {π' : Y ⟶ S} (w : (f ≫ π') = π) (x : π.An s) :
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

-- === MOD: OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Global ===
section
section
noncomputable section
open CategoryTheory
namespace AlgebraicGeometry
universe u
variable {X Y Z : Scheme.{u}}
variable {A B R S : Type u} [CommRing A] [CommRing B] [CommRing R] [CommRing S]
lemma Scheme.Hom.comp_appTop_apply (f : X ⟶ Y) (g : Y ⟶ Z) (z : Γ(Z, ⊤)) :
    ((f ≫ g)).appTop z = f.appTop (g.appTop z) := rfl
lemma Scheme.Hom.id_appTop_apply (x : Γ(X, ⊤)) :
    (𝟙 X :).appTop x = x := rfl
namespace Sp
@[simp] lemma appTop_map_global (f : R →+* S) (r : R) :
    (map f).appTop (global r) = global (f r) :=
  ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)).symm r
@[simp] lemma global_symm_appTop_map (f : R →+* S) (x : Γ(Sp R, ⊤)) :
    global.symm ((map f).appTop x) = f (global.symm x) :=
  ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f)) x
public def adj : (X ⟶ Sp R) ≃ (R →+* Γ(X, ⊤)) :=
  (ΓSpec.adjunction.homEquiv X (.op (.of R))).symm.trans <|
    (opEquiv _ (.op (CommRingCat.of R))).trans <|
      ConcreteCategory.homEquiv (X := CommRingCat.of R) (Y := Γ(X, ⊤))
lemma adj_apply (f : X ⟶ Sp R) (r : R) : adj f r = f.appTop (global r) := rfl
lemma adj_symm_eq (f : R →+* Γ(X, ⊤)) :
    adj.symm f = (X.toSpecΓ ≫ map f) := rfl
@[simp] lemma adj_id (r : R) : adj (𝟙 (Sp R)) r = global r := rfl
@[simp] lemma adj_symm_appTop (f : R →+* Γ(X, ⊤)) (r : R) :
    (adj.symm f).appTop (global r) = f r := by
  rw [← adj_apply, Equiv.apply_symm_apply]
@[simp] lemma adj_map (f : R →+* S) (r : R) :
    adj (map f) r = global (f r) := by
  rw [adj_apply, appTop_map_global]
lemma adj_comp (f : X ⟶ Y) (g : Y ⟶ Sp R) (r : R) :
    adj ((f ≫ g)) r = f.appTop (adj g r) := rfl
@[simp] lemma adj_comp_map (f : X ⟶ Sp S) (g : R →+* S) (r : R) :
    adj ((f ≫ map g)) r = adj f (g r) := by
  rw [adj_comp, adj_map, adj_apply]
@[simp] lemma adj_toSpecΓ :
    adj (R := Γ(X, ⊤)) X.toSpecΓ = RingHom.id _ := by
  apply adj.symm.injective
  rw [Equiv.symm_apply_apply, adj_symm_eq, map_id]
  exact (Category.comp_id X.toSpecΓ).symm
lemma adj_pre (f : Sp S ⟶ Sp R) (r : R) :
    adj f r = global (pre f r) := by
  rw [← adj_map, map_pre]
end Sp
namespace Scheme.pt
public def evalΓ (x : X.pt A) : Γ(X, ⊤) →+* A :=
  Sp.global.symm.toRingHom.comp x.hom.appTop.hom
lemma evalΓ_def (x : X.pt A) (s : Γ(X, ⊤)) :
    x.evalΓ s = Sp.global.symm (x.hom.appTop s) := rfl
lemma global_evalΓ (x : X.pt A) (s : Γ(X, ⊤)) :
    Sp.global (x.evalΓ s) = x.hom.appTop s :=
  Sp.global.apply_symm_apply _
@[simp] lemma evalΓ_map (x : X.pt A) (f : A →+* B) (s : Γ(X, ⊤)) :
    (x.map f).evalΓ s = f (x.evalΓ s) :=
  Sp.global_symm_appTop_map f (x.hom.appTop s)
lemma evalΓ_pt (f : X ⟶ Y) (x : X.pt A) (s : Γ(Y, ⊤)) :
    (f.pt x).evalΓ s = x.evalΓ (f.appTop s) := rfl
@[simp] lemma evalΓ_global (x : (Sp R).pt A) (r : R) :
    x.evalΓ (Sp.global r) = x.toRingHom r := by
  rw [evalΓ_def, ← Sp.adj_apply, Sp.adj_pre, RingEquiv.symm_apply_apply]
  rfl
@[simp] lemma evalΓ_adj (x : X.pt A) (f : X ⟶ Sp R) (r : R) :
    x.evalΓ (Sp.adj f r) = (f.pt x).toRingHom r := by
  rw [Sp.adj_apply, ← evalΓ_pt, evalΓ_global]
@[simp] lemma toRingHom_pt_toSpecΓ (x : X.pt A) :
    toRingHom (R := Γ(X, ⊤)) (X.toSpecΓ.pt x) = x.evalΓ := by
  ext s
  rw [← evalΓ_adj, Sp.adj_toSpecΓ, RingHom.id_apply]
variable [IsLocalRing A]
@[simp] lemma evalΓ_ptOs (x : X) (s : Γ(X, ⊤)) :
    (X.ptOs x).evalΓ s = X.germOs ⊤ x trivial s := by
  rw [← toRingHom_pt_toSpecΓ]
  exact (Hom.spCoord_apply (R := Γ(X, ⊤)) X.toSpecΓ s x).symm.trans
    (Hom.spCoord_toSpecΓ s x)
lemma evalOs'_germOs_top (x : X.pt A) (y : X) (h : x.support = y) (s : Γ(X, ⊤)) :
    x.evalOs' y h (X.germOs ⊤ y trivial s) = x.evalΓ s := by
  rw [← evalΓ_ptOs, ← evalΓ_map, ptOs_map_evalOs']
lemma evalOs_germOs_top (x : X.pt A) (s : Γ(X, ⊤)) :
    x.evalOs (X.germOs ⊤ _ trivial s) = x.evalΓ s :=
  x.evalOs'_germOs_top _ rfl _
lemma eval_rawOf_top (x : X.pt A) (s : Γ(X, ⊤)) :
    x.eval (X.rawOf ⊤ s) = x.evalΓ s := by
  rw [eval_def, X.rawOf_apply s trivial, evalOs_germOs_top]
lemma support_basicOpen_iff_evalΓ (x : X.pt A) (s : Γ(X, ⊤)) :
    x.support ∈ X.basicOpen s ↔ IsUnit (x.evalΓ s) := by
  rw [← x.evalOs_germOs_top, isUnit_map_iff]
  exact X.mem_basicOpen_top _ _
end Scheme.pt
lemma Scheme.Hom.germOs_adj (f : X ⟶ Sp R) (r : R) (x : X) :
    X.germOs ⊤ x trivial (Sp.adj f r) = f.spCoord r x := by
  rw [← pt.evalΓ_ptOs, pt.evalΓ_adj, spCoord_apply]
lemma Scheme.Hom.rawOf_adj (f : X ⟶ Sp R) (r : R) :
    X.rawOf ⊤ (Sp.adj f r) = f.spCoord r := by
  funext x
  rw [X.rawOf_apply (Sp.adj f r) trivial, germOs_adj]
lemma Scheme.ext_evalΓ_local {s t : Γ(X, ⊤)}
    (h : ∀ {A : Type u} [CommRing A] [IsLocalRing A] (x : X.pt A),
      x.evalΓ s = x.evalΓ t) : s = t := by
  apply X.germOs_ext
  intro x _
  rw [← Scheme.pt.evalΓ_ptOs, h, Scheme.pt.evalΓ_ptOs]
namespace Scheme.Hom
public def unitMap (f : X ⟶ Y) : (Γ(Y, ⊤))ˣ →* (Γ(X, ⊤))ˣ :=
  Units.map f.appTop.hom.toMonoidHom
@[simp] lemma val_unitMap (f : X ⟶ Y) (u : (Γ(Y, ⊤))ˣ) :
    ↑(f.unitMap u) = f.appTop ↑u := rfl
@[simp] lemma id_unitMap (u : (Γ(X, ⊤))ˣ) :
    (𝟙 X :).unitMap u = u := rfl
@[simp] lemma comp_unitMap (f : X ⟶ Y) (g : Y ⟶ Z) (u : (Γ(Z, ⊤))ˣ) :
    ((f ≫ g)).unitMap u = f.unitMap (g.unitMap u) := rfl
end Scheme.Hom
namespace Scheme.pt
public def evalUnit (x : X.pt A) : (Γ(X, ⊤))ˣ →* Aˣ :=
  Units.map x.evalΓ.toMonoidHom
@[simp] lemma val_evalUnit (x : X.pt A) (u : (Γ(X, ⊤))ˣ) :
    (x.evalUnit u : A) = x.evalΓ ↑u := rfl
@[simp] lemma evalUnit_map (x : X.pt A) (f : A →+* B) (u : (Γ(X, ⊤))ˣ) :
    (x.map f).evalUnit u = Units.map f.toMonoidHom (x.evalUnit u) :=
  Units.ext (evalΓ_map x f ↑u)
lemma evalUnit_pt (f : X ⟶ Y) (x : X.pt A) (u : (Γ(Y, ⊤))ˣ) :
    (f.pt x).evalUnit u = x.evalUnit (f.unitMap u) := rfl
end Scheme.pt
end AlgebraicGeometry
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
    [LocallyOfFinitePresentation ((f ≫ g))] [LocallyOfFiniteType g] :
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
  exact ((f ≫ g)).finitePresentation_appLE hU hW _
namespace Scheme.Hom
variable {x : X}
lemma fpAt (f : X ⟶ Y) [LocallyOfFinitePresentation f] (x : X) : f.FPAt x :=
  ⟨⊤, trivial, inferInstance⟩
lemma fp_iff_forall_fpAt : LocallyOfFinitePresentation f ↔ ∀ x, f.FPAt x := by
  refine ⟨fun _ ↦ fpAt f, fun h ↦ ?_⟩
  choose U hx hU using h
  letI : IsZariskiLocalAtSource (P := @LocallyOfFinitePresentation) := HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @LocallyOfFinitePresentation) U
    (top_le_iff.mp ?_) hU
  exact fun x _ ↦ le_iSup U x (hx x)
lemma FPAt.eventually (h : f.FPAt x) : ∀ᶠ y in 𝓝 x, f.FPAt y := by
  obtain ⟨U, hx, hU⟩ := h
  exact mem_of_superset (U.isOpen.mem_nhds hx) fun y hy ↦ ⟨U, hy, hU⟩
lemma FPAt.shrink (h : f.FPAt x) {U : X.Opens} (hx : x ∈ U) :
    ∃ V ≤ U, x ∈ V ∧ LocallyOfFinitePresentation ((V.ι ≫ f)) := by
  obtain ⟨V, hxV, hV⟩ := h
  refine ⟨U ⊓ V, inf_le_left, ⟨hx, hxV⟩, ?_⟩
  rw [← X.homOfLE_ι (inf_le_right (a := U) (b := V)), Category.assoc]
  infer_instance
lemma FPAt.comp (hf : f.FPAt x) (hg : g.FPAt (f x)) : ((f ≫ g)).FPAt x := by
  obtain ⟨U, hx, hU⟩ := hg
  obtain ⟨V, leV, hxV, hV⟩ := hf.shrink (show x ∈ f ⁻¹ᵁ U from hx)
  have : LocallyOfFinitePresentation ((f.resLE U V leV ≫ U.ι)) := by rwa [f.resLE_comp_ι]
  have := locallyOfFinitePresentation_of_comp_ft (f.resLE U V leV) U.ι
  refine ⟨V, hxV, ?_⟩
  rw [← Category.assoc, ← f.resLE_comp_ι leV, Category.assoc]
  infer_instance
lemma FPAt.of_comp_ft (h : ((f ≫ g)).FPAt x) {U : Y.Opens} (hx : f x ∈ U)
    [LocallyOfFiniteType ((U.ι ≫ g))] : f.FPAt x := by
  obtain ⟨V, leV, hxV, hV⟩ := h.shrink (show x ∈ f ⁻¹ᵁ U from hx)
  rw [← Category.assoc, ← f.resLE_comp_ι leV, Category.assoc] at hV
  have := locallyOfFinitePresentation_of_comp_ft (f.resLE U V leV) ((U.ι ≫ g))
  refine ⟨V, hxV, ?_⟩
  rw [← f.resLE_comp_ι leV]
  infer_instance
lemma FPAt.of_comp (h : ((f ≫ g)).FPAt x) (hg : g.FPAt (f x)) : f.FPAt x :=
  let ⟨_U, hx, _hU⟩ := hg
  h.of_comp_ft hx
lemma FPAt.of_open (h : ((f ≫ g)).FPAt x) [IsOpenImmersion f] : g.FPAt (f x) := by
  obtain ⟨U, hx, hU⟩ := h
  rw [← Category.assoc] at hU
  refine ⟨((U.ι ≫ f)).opensRange, ⟨⟨x, hx⟩, rfl⟩, ?_⟩
  rw [← isoOpensRange_inv_comp, Category.assoc]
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
    ((f ≫ g)).SmoothAt x :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hg.formal.comp hf.formal⟩
lemma SmoothAt.of_comp (h : ((f ≫ g)).SmoothAt x) (hg : g.EtaleAt (f x)) :
    f.SmoothAt x :=
  ⟨h.fpAt.of_comp hg.fpAt,
    .of_comp hg.formal.formallyUnramified (by rw [← comp_mapOs]; exact h.formal)⟩
lemma Coord.comp (hf : f.Coord x z) (hg : g.Coord (f x) t) :
    ((f ≫ g)).Coord x (Sum.elim (f.mapOs x ∘ t) z) :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hg.formal.comp hf.formal⟩
lemma Coord.postcomp (hf : f.Coord x z) (hg : g.SmoothAt (f x)) :
    ((f ≫ g)).Coord x z :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hf.formal.precomp hg.formal⟩
lemma Coord.precomp (hg : g.Coord (f x) t) (hf : f.SmoothAt x) :
    ((f ≫ g)).Coord x (f.mapOs x ∘ t) :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hg.formal.postcomp hf.formal⟩
lemma Coord.of_comp (h : ((f ≫ g)).Coord x (Sum.elim (f.mapOs x ∘ t) z))
    (hg : g.Chart (f x) t) : f.Coord x z := by
  have hr := h.formal
  rw [comp_mapOs] at hr
  exact ⟨h.fpAt.of_comp hg.fpAt, hr.of_comp hg.formal.unramCoord⟩
lemma Coord.of_postcomp (h : ((f ≫ g)).Coord x z) (hg : g.EtaleAt (f x)) :
    f.Coord x z := by
  have hr := h.formal
  rw [comp_mapOs] at hr
  exact ⟨h.fpAt.of_comp hg.fpAt, hr.of_precomp hg.formal.formallyUnramified⟩
lemma Coord.smoothAt_of_comp (h : ((f ≫ g)).Coord x (f.mapOs x ∘ t))
    (hg : g.Chart (f x) t) : f.SmoothAt x := by
  have hr := h.formal
  rw [comp_mapOs] at hr
  exact ⟨h.fpAt.of_comp hg.fpAt, hr.formallySmooth_of_comp hg.formal.unramCoord⟩
lemma EtaleAt.comp (hf : f.EtaleAt x) (hg : g.EtaleAt (f x)) :
    ((f ≫ g)).EtaleAt x :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hg.formal.comp hf.formal⟩
lemma EtaleAt.of_comp (h : ((f ≫ g)).EtaleAt x) (hg : g.EtaleAt (f x)) :
    f.EtaleAt x :=
  ⟨h.fpAt.of_comp hg.fpAt,
    .of_comp hg.formal.formallyUnramified (by rw [← comp_mapOs]; exact h.formal)⟩
lemma Chart.comp (hf : f.Chart x z) (hg : g.Chart (f x) t) :
    ((f ≫ g)).Chart x (Sum.elim (f.mapOs x ∘ t) z) :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hg.formal.comp hf.formal⟩
lemma Chart.postcomp (hf : f.Chart x z) (hg : g.EtaleAt (f x)) :
    ((f ≫ g)).Chart x z :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hf.formal.precomp hg.formal⟩
lemma Chart.precomp (hg : g.Chart (f x) t) (hf : f.EtaleAt x) :
    ((f ≫ g)).Chart x (f.mapOs x ∘ t) :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hg.formal.postcomp hf.formal⟩
lemma Chart.of_comp (h : ((f ≫ g)).Chart x (Sum.elim (f.mapOs x ∘ t) z))
    (hg : g.Chart (f x) t) : f.Chart x z := by
  have hr := h.formal
  rw [comp_mapOs] at hr
  exact ⟨h.fpAt.of_comp hg.fpAt, hr.of_comp hg.formal.unramCoord⟩
lemma Chart.of_postcomp (h : ((f ≫ g)).Chart x z) (hg : g.EtaleAt (f x)) :
    f.Chart x z := by
  have hr := h.formal
  rw [comp_mapOs] at hr
  exact ⟨h.fpAt.of_comp hg.fpAt, hr.of_precomp hg.formal.formallyUnramified⟩
lemma Chart.etaleAt_of_comp (h : ((f ≫ g)).Chart x (f.mapOs x ∘ t))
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
lemma Coord.of_open (h : ((f ≫ g)).Coord x (f.mapOs x ∘ t)) [IsOpenImmersion f] :
    g.Coord (f x) t := by
  have hr := h.formal
  rw [comp_mapOs] at hr
  exact ⟨h.fpAt.of_open, hr.of_postcomp_bijective (bijective_stalk_open ..)⟩
lemma SmoothAt.of_open (h : ((f ≫ g)).SmoothAt x) [IsOpenImmersion f] :
    g.SmoothAt (f x) :=
  (coord_empty (z := Empty.elim)).mp (Coord.of_open (coord_empty.mpr h))
lemma Chart.of_open (h : ((f ≫ g)).Chart x (f.mapOs x ∘ t)) [IsOpenImmersion f] :
    g.Chart (f x) t := by
  have hr := h.formal
  rw [comp_mapOs] at hr
  exact ⟨h.fpAt.of_open, hr.of_postcomp_bijective (bijective_stalk_open ..)⟩
lemma EtaleAt.of_open (h : ((f ≫ g)).EtaleAt x) [IsOpenImmersion f] :
    g.EtaleAt (f x) :=
  (chart_empty (z := Empty.elim)).mp (Chart.of_open (chart_empty.mpr h))
lemma SmoothAt.eventually (h : f.SmoothAt x) : ∀ᶠ y in 𝓝 x, f.SmoothAt y := by
  obtain ⟨U, hx, hU⟩ := h.fpAt
  let a : U := ⟨x, hx⟩
  have ha : a ∈ ((U.ι ≫ f)).smoothLocus :=
    mem_smoothLocus.mpr (((U.ι.smoothAt a).comp h).formal)
  have hop := U.ι.isOpenEmbedding.isOpenMap _ ((U.ι ≫ f)).smoothLocus.isOpen
  apply mem_of_superset (hop.mem_nhds (show x ∈ _ from ⟨a, ha, rfl⟩))
  rintro _ ⟨y, hy, rfl⟩
  exact SmoothAt.of_open ⟨Hom.fpAt _ _, mem_smoothLocus.mp hy⟩
lemma SmoothAt.nhds (h : f.SmoothAt x) : ∃ U : X.Opens, x ∈ U ∧ Smooth ((U.ι ≫ f)) := by
  obtain ⟨U, hU, op, hx⟩ := mem_nhds_iff.mp h.eventually
  exact ⟨⟨U, op⟩, hx, smooth_iff_forall_smoothAt.mpr fun y ↦
    (smoothAt _ y).comp (hU y.property)⟩
lemma SmoothAt.baseChange (sq : IsPullback i f' f j) (hf : f.SmoothAt (i x')) :
    f'.SmoothAt x' := by
  obtain ⟨U, hx, hU⟩ := hf.nhds
  have : Smooth (((i ⁻¹ᵁ U).ι ≫ f')) := MorphismProperty.of_isPullback (P := @Smooth)
    ((isPullback_morphismRestrict i U).paste_vert sq) hU
  exact (smoothAt (((i ⁻¹ᵁ U).ι ≫ f')) ⟨x', hx⟩).of_open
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
  let yU : (U : Scheme.{u}) := ⟨x, hx⟩
  have atU := ((U.ι.etaleAt yU).comp h).formal.formallyUnramified
  obtain ⟨V, hV, op, hxV⟩ := mem_nhds_iff.mp (eventually_formallyUnramified_mapOs atU)
  apply mem_of_superset ((U.ι.isOpenEmbedding.isOpenMap _ op).mem_nhds ⟨⟨x, hx⟩, hxV, rfl⟩)
  rintro _ ⟨y, hy, rfl⟩
  exact EtaleAt.of_open (etaleAt_iff.mpr ⟨Hom.smoothAt _ y, hV hy⟩)
lemma EtaleAt.nhds (h : f.EtaleAt x) :
    ∃ U : X.Opens, x ∈ U ∧ AlgebraicGeometry.Etale ((U.ι ≫ f)) := by
  obtain ⟨U, hU, op, hx⟩ := mem_nhds_iff.mp h.eventually
  exact ⟨⟨U, op⟩, hx, etale_iff_forall_etaleAt.mpr fun y ↦
    (etaleAt _ y).comp (hU y.property)⟩
lemma EtaleAt.baseChange (sq : IsPullback i f' f j) (hf : f.EtaleAt (i x')) :
    f'.EtaleAt x' := by
  obtain ⟨U, hx, hU⟩ := hf.nhds
  have : AlgebraicGeometry.Etale (((i ⁻¹ᵁ U).ι ≫ f')) :=
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Etale)
      ((isPullback_morphismRestrict i U).paste_vert sq) hU
  exact (etaleAt (((i ⁻¹ᵁ U).ι ≫ f')) ⟨x', hx⟩).of_open
lemma FPAt.essFiniteType (h : f.FPAt x) : (f.mapOs x).EssFiniteType := by
  obtain ⟨U, hx, hU⟩ := h
  let yU : (U : Scheme.{u}) := ⟨x, hx⟩
  have : IsIso (U.ι.stalkMap yU) := (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 yU
  refine (RingHom.EssFiniteType.respectsIso.cancel_right_isIso
    (f.stalkMap (U.ι yU)) (U.ι.stalkMap yU)).mp ?_
  have : (((U.ι ≫ f)).mapOs yU).EssFiniteType := LocallyOfFiniteType.stalkMap _ _
  rw [comp_mapOs] at this
  exact this
lemma SmoothAt.flat (h : f.SmoothAt x) : (f.mapOs x).Flat := by
  obtain ⟨U, hx, hU⟩ := h.nhds
  let yU : (U : Scheme.{u}) := ⟨x, hx⟩
  have : IsIso (U.ι.stalkMap yU) := (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 yU
  refine (RingHom.Flat.respectsIso.cancel_right_isIso
    (f.stalkMap (U.ι yU)) (U.ι.stalkMap yU)).mp ?_
  have : (((U.ι ≫ f)).mapOs yU).Flat := Flat.stalkMap _ _
  rw [comp_mapOs] at this
  exact this
end Scheme.Hom
end AlgebraicGeometry
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.TopSite.Reg ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open CategoryTheory TopologicalSpace Filter Topology
variable {X : Type} [TopologicalSpace X]
variable {A : X → Type*} {B : X → Type*} {D : X → Type*}
public abbrev TopSheets (A : X → Type*) := Sheets (S := TopSite X) A
theorem TopSite.exists_open_forall {p : X → Prop} {x : X} (hp : ∀ᶠ y in 𝓝 x, p y) :
    ∃ U : Opens X, x ∈ U ∧ ∀ y ∈ U, p y := by
  obtain ⟨V, hV, ho, hx⟩ := mem_nhds_iff.mp hp
  exact ⟨⟨V, ho⟩, hx, fun _ hy => hV hy⟩
theorem TopSite.eventually_mem {x : X} {U : Opens X} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, y ∈ U := U.isOpen.mem_nhds hx
theorem TopSite.exists_extend [∀ x, Nonempty (A x)] {U : Opens X}
    (s : (TopSite X).Fam A U) :
    ∃ t : ∀ x, A x, ∀ x h, t x = s x h := by
  classical
  refine ⟨fun x => if h : x ∈ U then s x ⟨h⟩ else Classical.ofNonempty, fun x h => ?_⟩
  exact dif_pos h.down
namespace Sheets
public def RegAt (a : TopSheets A) (x : X) (s : ∀ y, A y) : Prop :=
  ∃ U : Opens X, x ∈ U ∧ a.Good (U := U) (fun y _ => s y)
public def RegOn (a : TopSheets A) (W : Set X) (s : ∀ y, A y) : Prop :=
  ∀ ⦃x⦄, x ∈ W → a.RegAt x s
variable {a : TopSheets A} {b : TopSheets B} {d : TopSheets D}
variable {x : X} {U V : Opens X} {W W' : Set X}
variable {s t : ∀ y, A y}
theorem Good.regOn (h : a.Good (U := U) (fun y _ => s y)) : a.RegOn U s :=
  fun _ hx => ⟨U, hx, h⟩
theorem RegOn.good (h : a.RegOn U s) : a.Good (U := U) (fun y _ => s y) := by
  refine a.locality fun p hp => ?_
  obtain ⟨V, hx, hV⟩ := h hp.down
  exact ⟨U ⊓ V, ⟨hp.down, hx⟩, inf_le_left.hom, rfl, a.res inf_le_right.hom hV⟩
theorem regOn_iff_good :
    a.RegOn U s ↔ a.Good (U := U) (fun y _ => s y) :=
  ⟨RegOn.good, Good.regOn⟩
theorem RegAt.exists_regOn (h : a.RegAt x s) :
    ∃ U : Opens X, x ∈ U ∧ a.RegOn U s :=
  let ⟨U, hx, hU⟩ := h
  ⟨U, hx, hU.regOn⟩
theorem RegAt.eventually (h : a.RegAt x s) : ∀ᶠ y in 𝓝 x, a.RegAt y s :=
  let ⟨_, hx, hU⟩ := h.exists_regOn
  (TopSite.eventually_mem hx).mono fun _ hy => hU hy
theorem isOpen_regAt : IsOpen {x | a.RegAt x s} :=
  isOpen_iff_mem_nhds.mpr fun _ hx => RegAt.eventually hx
theorem RegOn.mono (h : a.RegOn W s) (hsub : W' ⊆ W) : a.RegOn W' s :=
  fun _ hx => h (hsub hx)
theorem RegAt.congr (h : a.RegAt x s) (hst : ∀ᶠ y in 𝓝 x, s y = t y) :
    a.RegAt x t := by
  obtain ⟨U, hx, hU⟩ := TopSite.exists_open_forall (h.eventually.and hst)
  have hs : a.RegOn U s := fun _ hy => (hU _ hy).1
  refine ⟨U, hx, ?_⟩
  have he : (fun y (_ : PLift (y ∈ U)) => s y) = (fun y _ => t y) :=
    funext fun y => funext fun hy => (hU y hy.down).2
  rw [← he]
  exact hs.good
theorem RegOn.congr (h : a.RegOn W s) (ho : IsOpen W) (hst : ∀ y ∈ W, s y = t y) :
    a.RegOn W t :=
  fun x hx => (h hx).congr ((show ∀ᶠ y in 𝓝 x, y ∈ W from ho.mem_nhds hx).mono hst)
theorem RegAt.eventuallyEq (hs : a.RegAt x s) (ht : a.RegAt x t)
    (he : s x = t x) : ∀ᶠ y in 𝓝 x, s y = t y := by
  obtain ⟨U, hx, hU⟩ := TopSite.exists_open_forall (hs.eventually.and ht.eventually)
  have hus : a.RegOn U s := fun _ hy => (hU _ hy).1
  have hut : a.RegOn U t := fun _ hy => (hU _ hy).2
  obtain ⟨V, hy, _, -, hV⟩ := a.local_eq hus.good hut.good ⟨hx⟩ he
  exact (TopSite.eventually_mem hy.down).mono fun _ hz => hV _ ⟨hz⟩
theorem Good.exists_extend [∀ x, Nonempty (A x)] {r : (TopSite X).Fam A U} (hr : a.Good r) :
    ∃ s, a.RegOn U s ∧ ∀ y h, s y = r y h := by
  obtain ⟨s, he⟩ := TopSite.exists_extend r
  refine ⟨s, regOn_iff_good.mpr ?_, he⟩
  have : (fun y _ => s y) = r := funext fun y => funext (he y)
  rw [this]
  exact hr
theorem exists_regAt [∀ x, Nonempty (A x)] (a : TopSheets A) (v : A x) :
    ∃ s, a.RegAt x s ∧ s x = v := by
  obtain ⟨U, hx, r, hr, he⟩ := a.exists_good v
  obtain ⟨s, hs, hs'⟩ := hr.exists_extend
  exact ⟨s, hs hx.down, (hs' x hx).trans he⟩
theorem Global.regAt (h : a.Global s) (x : X) : a.RegAt x s := ⟨⊤, trivial, h ⊤⟩
theorem Global.regOn (h : a.Global s) (W : Set X) : a.RegOn W s := fun x _ => h.regAt x
theorem global_of_regAt (h : ∀ x, a.RegAt x s) : a.Global s :=
  fun _ => regOn_iff_good.mp (fun x _ => h x)
theorem global_iff_regAt : a.Global s ↔ ∀ x, a.RegAt x s :=
  ⟨fun h => h.regAt, global_of_regAt⟩
@[simp] theorem regOn_univ : a.RegOn Set.univ s ↔ a.Global s :=
  ⟨fun h => global_of_regAt (fun _ => h (Set.mem_univ _)), fun h => h.regOn _⟩
section
variable {f : ∀ x, A x → B x} {g : ∀ x, A x → B x → D x} {r : ∀ x, B x}
theorem Map.regAt (hf : a.Map b f) (hs : a.RegAt x s) :
    b.RegAt x (fun y => f y (s y)) :=
  let ⟨U, hx, hU⟩ := hs
  ⟨U, hx, hf hU⟩
theorem Map.regOn (hf : a.Map b f) (hs : a.RegOn W s) :
    b.RegOn W (fun y => f y (s y)) :=
  fun _ hx => hf.regAt (hs hx)
theorem Map₂.regAt (hg : a.Map₂ b d g) (hs : a.RegAt x s) (hr : b.RegAt x r) :
    d.RegAt x (fun y => g y (s y) (r y)) := by
  obtain ⟨U, hx, hU⟩ := TopSite.exists_open_forall (hs.eventually.and hr.eventually)
  have hus : a.RegOn U s := fun _ hy => (hU _ hy).1
  have hur : b.RegOn U r := fun _ hy => (hU _ hy).2
  exact ⟨U, hx, hg hus.good hur.good⟩
theorem Map₂.regOn (hg : a.Map₂ b d g) (hs : a.RegOn W s) (hr : b.RegOn W r) :
    d.RegOn W (fun y => g y (s y) (r y)) :=
  fun _ hx => hg.regAt (hs hx) (hr hx)
theorem Hom.regAt (F : a.Hom b) (hs : a.RegAt x s) : b.RegAt x (fun y => F y (s y)) :=
  F.map.regAt hs
theorem Hom.regOn (F : a.Hom b) (hs : a.RegOn W s) : b.RegOn W (fun y => F y (s y)) :=
  F.map.regOn hs
variable [∀ x, Nonempty (A x)]
theorem map_of_regAt (h : ∀ x s, a.RegAt x s → b.RegAt x (fun y => f y (s y))) :
    a.Map b f := by
  intro V s hs
  obtain ⟨s', hs', he⟩ := hs.exists_extend
  have he' : (fun y _ => s' y) = s := funext fun y => funext (he y)
  rw [← he']
  exact RegOn.good fun y hy => h y s' (hs' hy)
theorem map_iff_regAt :
    a.Map b f ↔ ∀ x s, a.RegAt x s → b.RegAt x (fun y => f y (s y)) :=
  ⟨fun hf _ _ => hf.regAt, map_of_regAt⟩
theorem eq_of_regAt {a' : TopSheets A}
    (h : ∀ x s, a.RegAt x s ↔ a'.RegAt x s) : a = a' := by
  have h1 : a.Map a' (fun _ x => x) := map_of_regAt fun x s => (h x s).mp
  have h2 : a'.Map a (fun _ x => x) := map_of_regAt fun x s => (h x s).mpr
  have : @a.Good = @a'.Good :=
    funext fun _ => funext fun _ => propext ⟨fun hs => h1 hs, fun hs => h2 hs⟩
  cases a; cases a'; exact (Sheets.mk.injEq ..).mpr this
variable [∀ x, Nonempty (B x)]
theorem map₂_of_regAt
    (h : ∀ x s r, a.RegAt x s → b.RegAt x r → d.RegAt x (fun y => g y (s y) (r y))) :
    a.Map₂ b d g := by
  intro V s r hs hr
  obtain ⟨s', hs', hse⟩ := hs.exists_extend
  obtain ⟨r', hr', hre⟩ := hr.exists_extend
  have hse' : (fun y _ => s' y) = s := funext fun y => funext (hse y)
  have hre' : (fun y _ => r' y) = r := funext fun y => funext (hre y)
  rw [← hse', ← hre']
  exact RegOn.good fun y hy => h y s' r' (hs' hy) (hr' hy)
theorem map₂_iff_regAt :
    a.Map₂ b d g ↔
      ∀ x s r, a.RegAt x s → b.RegAt x r → d.RegAt x (fun y => g y (s y) (r y)) :=
  ⟨fun hg _ _ _ => hg.regAt, map₂_of_regAt⟩
end
section Additive
variable [∀ x, AddCommGroup (A x)] [a.Additive]
theorem regAt_zero (a : TopSheets A) [a.Additive] (x : X) : a.RegAt x 0 :=
  (Sheets.Additive.zero (a := a)).regAt x
theorem regOn_zero (a : TopSheets A) [a.Additive] (W : Set X) : a.RegOn W 0 :=
  (Sheets.Additive.zero (a := a)).regOn W
theorem RegAt.add (hs : a.RegAt x s) (ht : a.RegAt x t) : a.RegAt x (s + t) :=
  (Sheets.Additive.add (a := a)).regAt hs ht
theorem RegAt.neg (hs : a.RegAt x s) : a.RegAt x (-s) :=
  (Sheets.Additive.neg (a := a)).regAt hs
theorem RegAt.sub (hs : a.RegAt x s) (ht : a.RegAt x t) : a.RegAt x (s - t) := by
  rw [sub_eq_add_neg]
  exact hs.add ht.neg
public def regAtAddSubgroup (a : TopSheets A) [a.Additive] (x : X) :
    AddSubgroup (∀ x, A x) where
  carrier := {s | a.RegAt x s}
  add_mem' := RegAt.add
  zero_mem' := a.regAt_zero x
  neg_mem' := RegAt.neg
theorem RegAt.nsmul (hs : a.RegAt x s) (n : ℕ) : a.RegAt x (n • s) :=
  (a.regAtAddSubgroup x).nsmul_mem hs n
theorem RegAt.zsmul (hs : a.RegAt x s) (n : ℤ) : a.RegAt x (n • s) :=
  (a.regAtAddSubgroup x).zsmul_mem hs n
theorem regAt_sum {ι : Type*} {I : Finset ι} {f : ι → ∀ x, A x}
    (h : ∀ i ∈ I, a.RegAt x (f i)) : a.RegAt x (∑ i ∈ I, f i) :=
  (a.regAtAddSubgroup x).sum_mem h
theorem RegOn.add (hs : a.RegOn W s) (ht : a.RegOn W t) : a.RegOn W (s + t) :=
  (Sheets.Additive.add (a := a)).regOn hs ht
theorem RegOn.neg (hs : a.RegOn W s) : a.RegOn W (-s) :=
  (Sheets.Additive.neg (a := a)).regOn hs
theorem RegOn.sub (hs : a.RegOn W s) (ht : a.RegOn W t) : a.RegOn W (s - t) := by
  rw [sub_eq_add_neg]
  exact hs.add ht.neg
public def regOnAddSubgroup (a : TopSheets A) [a.Additive] (W : Set X) :
    AddSubgroup (∀ x, A x) where
  carrier := {s | a.RegOn W s}
  add_mem' := RegOn.add
  zero_mem' := a.regOn_zero W
  neg_mem' := RegOn.neg
theorem RegOn.nsmul (hs : a.RegOn W s) (n : ℕ) : a.RegOn W (n • s) :=
  (a.regOnAddSubgroup W).nsmul_mem hs n
theorem RegOn.zsmul (hs : a.RegOn W s) (n : ℤ) : a.RegOn W (n • s) :=
  (a.regOnAddSubgroup W).zsmul_mem hs n
theorem regOn_sum {ι : Type*} {I : Finset ι} {f : ι → ∀ x, A x}
    (h : ∀ i ∈ I, a.RegOn W (f i)) : a.RegOn W (∑ i ∈ I, f i) :=
  (a.regOnAddSubgroup W).sum_mem h
end Additive
end Sheets
public structure SheetGerms (A : X → Type*) where
  RegAt (x : X) (s : ∀ y, A y) : Prop
  congr {x s t} : RegAt x s → (∀ᶠ y in 𝓝 x, s y = t y) → RegAt x t
  eventually {x s} : RegAt x s → ∀ᶠ y in 𝓝 x, RegAt y s
  exists_regAt {x : X} (v : A x) : ∃ s, RegAt x s ∧ s x = v
  local_eq {x s t} : RegAt x s → RegAt x t → s x = t x → ∀ᶠ y in 𝓝 x, s y = t y
public def Sheets.sheetGerms [∀ x, Nonempty (A x)] (a : TopSheets A) : SheetGerms A where
  RegAt := a.RegAt
  congr := Sheets.RegAt.congr
  eventually := Sheets.RegAt.eventually
  exists_regAt := a.exists_regAt
  local_eq := Sheets.RegAt.eventuallyEq
namespace SheetGerms
variable (g : SheetGerms A)
public def sheets : TopSheets A where
  Good {U} s := ∀ x ∈ U, ∃ t, g.RegAt x t ∧ ∀ᶠ y in 𝓝 x, ∀ h, t y = s y h
  res f _ hs x hx := by
    obtain ⟨t, ht, he⟩ := hs x (f.le hx)
    exact ⟨t, ht, he.mono fun _ hy _ => hy _⟩
  locality h x hx := by
    obtain ⟨V, hy, f, -, hV⟩ := h x ⟨hx⟩
    obtain ⟨t, ht, he⟩ := hV x hy.down
    refine ⟨t, ht, ?_⟩
    filter_upwards [he, TopSite.eventually_mem hy.down] with y he' hy' h'
    rw [he' ⟨hy'⟩]
  exists_good v := by
    obtain ⟨s, hs, he⟩ := g.exists_regAt v
    obtain ⟨U, hx, hU⟩ := TopSite.exists_open_forall (g.eventually hs)
    exact ⟨U, ⟨hx⟩, fun y _ => s y,
      fun y hy => ⟨s, hU y hy, Eventually.of_forall fun _ _ => rfl⟩, he⟩
  local_eq {U s t} hs ht x hx he := by
    obtain ⟨s', hs', hse⟩ := hs x hx.down
    obtain ⟨t', ht', hte⟩ := ht x hx.down
    have he' : s' x = t' x := by rw [hse.self_of_nhds hx, hte.self_of_nhds hx, he]
    obtain ⟨V, hy, hV⟩ :=
      TopSite.exists_open_forall ((g.local_eq hs' ht' he').and (hse.and hte))
    refine ⟨U ⊓ V, ⟨hx.down, hy⟩, inf_le_left.hom, rfl, fun y hz => ?_⟩
    obtain ⟨hst, hss, htt⟩ := hV y hz.down.2
    rw [← hss, ← htt, hst]
@[simp]
theorem regAt_sheets {x : X} {s : ∀ y, A y} : g.sheets.RegAt x s ↔ g.RegAt x s := by
  constructor
  · rintro ⟨U, hx, hs⟩
    obtain ⟨t, ht, he⟩ := hs x hx
    exact g.congr ht ((he.and (TopSite.eventually_mem hx)).mono fun _ hy => hy.1 ⟨hy.2⟩)
  · intro hs
    obtain ⟨U, hx, hU⟩ := TopSite.exists_open_forall (g.eventually hs)
    exact ⟨U, hx, fun y hy => ⟨s, hU y hy, Eventually.of_forall fun _ _ => rfl⟩⟩
public def equiv [∀ x, Nonempty (A x)] : SheetGerms A ≃ TopSheets A where
  toFun := sheets
  invFun := Sheets.sheetGerms
  left_inv g := by
    have h : g.sheets.sheetGerms.RegAt = g.RegAt :=
      funext fun _ => funext fun _ => propext g.regAt_sheets
    cases g
    exact (SheetGerms.mk.injEq ..).mpr h
  right_inv _ := Sheets.eq_of_regAt fun _ _ => regAt_sheets _
end SheetGerms
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.Comonad.Finite ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Sheets
open CategoryTheory
variable {S : Site} {A : S.pt → Type*} {B : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B}
variable {P Q : ∀ p, A p → Prop}
public def Open (a : Sheets A) (P : ∀ p, A p → Prop) : Prop :=
  ∀ ⦃U : S.Obj⦄ ⦃s : S.Fam A U⦄, a.Good s → ∀ ⦃p : S.pt⦄ (x : S.ptOver U p),
    P p (s p x) → ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U),
      S.map i p y = x ∧ ∀ q z, P q (s q (S.map i q z))
theorem Open.congr (hp : a.Open P) (e : ∀ p x, P p x ↔ Q p x) : a.Open Q :=
  show a.Open Q from (show P = Q from funext fun p => funext fun x => propext (e p x)) ▸ hp
public def induceOpen (a : Sheets A) (i : ∀ p, B p → A p)
    (hi : ∀ p, Function.Injective (i p))
    (ho : a.Open (fun p y => ∃ x, i p x = y)) : Sheets B where
  Good s := a.Good (fun p x => i p (s p x))
  res f _ hs := a.res f hs
  locality h := a.locality h
  exists_good := by
    intro p x
    obtain ⟨U, u, s, hs, e⟩ := a.exists_good (i p x)
    obtain ⟨V, v, j, rfl, h⟩ := ho hs u ⟨x, e.symm⟩
    obtain ⟨t, ht⟩ := Classical.axiom_of_choice (fun q => Classical.axiom_of_choice (h q))
    refine ⟨V, v, t, ?_, hi p ((ht ..).trans e)⟩
    exact (hs.res j).congr (fun q y => (ht q y).symm)
  local_eq hs ht p x h := by
    obtain ⟨V, v, j, e, f⟩ := a.local_eq hs ht x (congrArg (i p) h)
    exact ⟨V, v, j, e, fun q y => hi q (f q y)⟩
public def Open.sub (hp : a.Open P) : Sheets (fun p => Subtype (P p)) :=
  a.induceOpen (fun _ => Subtype.val) (fun _ => Subtype.val_injective)
    (hp.congr (by simp))
theorem Open.map_val (hp : a.Open P) : hp.sub.Map a (fun _ => Subtype.val) :=
  fun _ _ h => h
end OAI.NumberTheory.Transcendence.Sheets
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Topos.Geom ===
section
section
namespace OAI.NumberTheory.Transcendence
open CategoryTheory
namespace Geom
variable {R : Site} {S : Site} {T : Site}
variable (f : Geom S T)
variable {A : T.pt → Type*} {B : T.pt → Type*} {C : T.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {U V : T.Obj} {D : S.Obj}
lemma lift_pair {W : T.Obj}
    (u : (f.overS U).Sec D) (v : (f.overS V).Sec D)
    {p : S.pt} (x : S.ptOver D p)
    (i : W ⟶ U) (j : W ⟶ V) (z : T.ptOver W (f p))
    (hu : u p x = T.map i _ z)
    (hv : v p x = T.map j _ z) :
    ∃ (E : S.Obj) (y : S.ptOver E p) (k : E ⟶ D) (w : (f.overS W).Sec E),
      S.map k p y = x ∧ w p y = z ∧
      (∀ q t, u q (S.map k q t) = T.map i _ (w q t)) ∧
      (∀ q t, v q (S.map k q t) = T.map j _ (w q t)) := by
  obtain ⟨D', x', k, rfl, w, hw, rfl⟩ := (f.overS W).exists_good_over x z
  obtain ⟨E, y, l, rfl, hu'⟩ := (f.overS U).local_eq (u.good.res k) (f.map i hw) x' hu
  obtain ⟨E', y', m, rfl, hv'⟩ := (f.overS V).local_eq ((v.good.res k).res l)
    ((f.map j hw).res l) y hv
  refine ⟨E', y', (m ≫ l ≫ k), (f.overS W).mkSec _ ((hw.res l).res m), by simp, rfl, ?_, ?_⟩
  · intro q t
    simpa using hu' q (S.map m q t)
  · simpa using hv'
public def pullBasis (a : Sheets A) : Sheets.Basis (fun p => A (f p)) where
  Basic {D} s :=
    ∃ (U : T.Obj) (u : (f.overS U).Sec D) (t : a.Sec U),
      (fun p x => t (f p) (u p x)) = s
  res i _ hs := by
    obtain ⟨U, u, t, rfl⟩ := hs
    exact ⟨U, u.res i, t, rfl⟩
  exists_basic {p} x := by
    obtain ⟨U, y, t, ht, rfl⟩ := a.exists_good x
    obtain ⟨D, d, u, hu, rfl⟩ := (f.overS U).exists_good y
    exact ⟨D, d, _, ⟨U, Sheets.mkSec _ u hu, Sheets.mkSec _ t ht, rfl⟩, rfl⟩
  local_eq h₁ h₂ p x h := by
    obtain ⟨U, u, s, rfl⟩ := h₁
    obtain ⟨V, v, t, rfl⟩ := h₂
    obtain ⟨W, z, i, j, hu, hv⟩ := T.refine_pair (u p x) (v p x)
    obtain ⟨Z, z', k, rfl, he⟩ := a.local_eq (s.good.res i) (t.good.res j) z (by
      rw [hu, hv]; exact h)
    obtain ⟨E, y, l, w, hy, _, hu', hv'⟩ := f.lift_pair u v x ((k ≫ i)) ((k ≫ j)) z'
      (by simpa using hu.symm) (by simpa using hv.symm)
    refine ⟨E, y, l, hy, fun q t' => ?_⟩
    dsimp only
    rw [hu', hv']
    simpa using he _ (w q t')
public def pullSheets (a : Sheets A) : Sheets (fun p => A (f p)) :=
  (f.pullBasis a).generate
lemma pull_good {u : S.Fam (fun p => T.ptOver U (f p)) D} (hu : (f.overS U).Good u)
    {s : T.Fam A U} (hs : a.Good s) : (f.pullSheets a).Good (fun p x => s (f p) (u p x)) :=
  (f.pullBasis a).good ⟨U, Sheets.mkSec _ _ hu, a.mkSec _ hs, rfl⟩
lemma from_pull {Z : S.pt → Type*} {z : Sheets Z} {m : ∀ p, A (f p) → Z p}
    (h : ∀ ⦃U⦄ (s : a.Sec U), (f.overS U).Map z (fun p x => m p (s (f p) x))) :
    (f.pullSheets a).Map z m :=
  (f.pullBasis a).map (by rintro D s ⟨U, u, t, rfl⟩; exact h t u.good)
lemma pull_map {m : ∀ q, A q → B q} (h : a.Map b m) :
    (f.pullSheets a).Map (f.pullSheets b) (fun p => m (f p)) :=
  f.from_pull fun _ s _ _ hu => f.pull_good hu (h s.good)
lemma pull_global {s : ∀ q, A q} (h : a.Global s) :
    (f.pullSheets a).Global (fun p => s (f p)) := by
  intro D
  apply Sheets.locality
  intro p x
  obtain ⟨U, y⟩ := T.inhabited (f p)
  obtain ⟨E, y, i, hi, u, hu, _⟩ := (f.overS U).exists_good_over x y.some
  exact ⟨E, y, i, hi, f.pull_good hu (h U)⟩
lemma from_pull₂ {Z : S.pt → Type*} {z : Sheets Z} {m : ∀ p, A (f p) → B (f p) → Z p}
    (h : ∀ ⦃U⦄ (s : a.Sec U) (t : b.Sec U),
      (f.overS U).Map z (fun p x => m p (s (f p) x) (t (f p) x))) :
    (f.pullSheets a).Map₂ (f.pullSheets b) z m := by
  apply (f.pullBasis a).map₂ (f.pullBasis b)
  rintro D _ _ ⟨U, u, s, rfl⟩ ⟨V, v, t, rfl⟩
  apply Sheets.locality
  intro p x
  obtain ⟨W, y, i, j, hu, hv⟩ := T.refine_pair (u p x) (v p x)
  obtain ⟨E, y', k, w, e, _, hu', hv'⟩ := f.lift_pair u v x i j y hu.symm hv.symm
  refine ⟨E, y', k, e, (h (s.res i) (t.res j) w.good).congr fun q y => ?_⟩
  simp [hu', hv']
lemma pull_map₂ {m : ∀ q, A q → B q → C q} (h : a.Map₂ b c m) :
    (f.pullSheets a).Map₂ (f.pullSheets b) (f.pullSheets c) (fun p => m (f p)) :=
  f.from_pull₂ fun _ s t _ _ hu => f.pull_good hu (h s.good t.good)
lemma pull_chart (U : T.Obj) : f.pullSheets (T.chart U) = f.overS U :=
  Eq.symm <| Sheets.eq_of_le fun _ _ hu => f.pull_good hu (T.chart_good_id U)
lemma pull_const (X : Type*) : f.pullSheets (Sheets.const T X) = Sheets.const S X :=
  Eq.symm <| Sheets.eq_of_le <| Sheets.map_from_const fun x => f.pull_global (Sheets.global_const T x)
public instance pull_additive [∀ p, AddCommGroup (A p)] (a : Sheets A) [ha : a.Additive] :
    (f.pullSheets a).Additive where
  zero := f.pull_global ha.zero
  add := f.pull_map₂ ha.add
  neg := f.pull_map ha.neg
public def pullHom (s : a.Hom b) : (f.pullSheets a).Hom (f.pullSheets b) :=
  ⟨_, f.pull_map s.map⟩
public def pullSec (s : a.Sec U) : (f.overS U).Hom (f.pullSheets a) :=
  ⟨fun p => s (f p), fun _ _ hu => f.pull_good hu s.good⟩
public def pullSections (s : a.Sections) : (f.pullSheets a).Sections :=
  Sheets.mkGlobal _ _ (f.pull_global s.isGlobal)
@[simp] lemma pullHom_app (s : a.Hom b) (p : S.pt) : f.pullHom s p = s (f p) := rfl
@[simp] lemma pullSec_app (s : a.Sec U) (p : S.pt) : f.pullSec s p = s (f p) := rfl
@[simp] lemma pullSections_app (s : a.Sections) (p : S.pt) :
    f.pullSections s p () = s (f p) () := rfl
public def pullSh (F : Sh T) : Sh S := ⟨_, f.pullSheets F.sheets⟩
public def pullAb (F : AbSh T) : AbSh S where
  stalk p := F.stalk (f p)
  sheets := f.pullSheets F.sheets
  additive := f.pull_additive F.sheets
public def comp (g : Geom R S) : Geom R T where
  pt p := f (g p)
  overS U := g.pullSheets (f.overS U)
  map i := g.pull_map (f.map i)
public def id (S : Site) : Geom S S where
  pt p := p
  overS := S.chart
  map i := (S.chart_good i).map
theorem ext {f g : Geom S T} (h : ∀ p, f p = g p)
    (h' : ∀ U, (f.overS U).Map (g.overS U) (fun p x => h p ▸ x)) :
    f = g := by
  rcases f with ⟨pf, of_, mf⟩
  rcases g with ⟨pg, og, mg⟩
  obtain rfl : pf = pg := funext h
  obtain rfl : of_ = og := funext fun U => Sheets.eq_of_le (h' U)
  rfl
lemma pull_comp (g : Geom R S) (a : Sheets A) :
    (f.comp g).pullSheets a = g.pullSheets (f.pullSheets a) :=
  Sheets.eq_of_le <| (f.comp g).from_pull fun _ s => g.pull_map (f.pullSec s).map
lemma pull_id (a : Sheets A) : (id T).pullSheets a = a :=
  Sheets.eq_of_le <| (id T).from_pull fun _ s => s.map
lemma comp_assoc {Q : Site} (g : Geom R S) (h : Geom Q R) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  refine ext (fun _ => rfl) fun U => ?_
  change (h.pullSheets (g.pullSheets _)).Map ((g.comp h).pullSheets _) (fun _ x => x)
  rw [pull_comp]
  exact Sheets.Map.id _
@[simp] lemma comp_id : f.comp (id S) = f := by
  refine ext (fun _ => rfl) fun U => ?_
  change ((id S).pullSheets _).Map _ (fun _ x => x)
  rw [pull_id]
  exact Sheets.Map.id _
@[simp] lemma id_comp : (id T).comp f = f := by
  refine ext (fun _ => rfl) fun U => ?_
  change (f.pullSheets (T.chart U)).Map _ (fun _ x => x)
  rw [pull_chart]
  exact Sheets.Map.id _
lemma comp_pt (g : Geom R S) (p : R.pt) : (f.comp g) p = f (g p) := rfl
lemma id_pt (p : T.pt) : id T p = p := rfl
end Geom
lemma Sheets.Map.pull_trans
    {R : Site} {S : Site} {T : Site}
    {g : Geom S T} {f : Geom R S}
    {A : T.pt → Type*} {a : Sheets A} {B : S.pt → Type*} {b : Sheets B}
    {C : R.pt → Type*} {c : Sheets C}
    {u : ∀ p, A (g p) → B p} {v : ∀ p, B (f p) → C p}
    (hu : (g.pullSheets a).Map b u) (hv : (f.pullSheets b).Map c v) :
    ((g.comp f).pullSheets a).Map c (fun p x => v p (u _ x)) := by
  rw [Geom.pull_comp]
  exact hv.comp (f.pull_map hu)
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Topos.Quotient ===
section
section
namespace OAI.NumberTheory.Transcendence.Sheets
open CategoryTheory
variable {S : Site}
variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
variable {A' : S.pt → Type*} {B' : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {a' : Sheets A'} {b' : Sheets B'}
variable {f : ∀ p, A p → B p}
theorem Map.local_lift (hf : a.Map b f)
    {U : S.Obj} {s : S.Fam B U} (hs : b.Good s)
    {p : S.pt} {x : S.ptOver U p} {v : A p} (h : f p v = s p x) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
      ∃ t : S.Fam A V, a.Good t ∧ t p y = v ∧
        ∀ q z, f q (t q z) = s q (S.map i q z) := by
  obtain ⟨V, y, i, rfl, t, ht, rfl⟩ := a.exists_good_over x v
  obtain ⟨W, z, j, rfl, e⟩ := b.local_eq (hf ht) (hs.res i) y h
  exact ⟨W, z, (j ≫ i), S.map_comp .., _, ht.res j, rfl, by simpa using e⟩
theorem Map.local_surj (hf : a.Map b f) (hsurj : ∀ p, Function.Surjective (f p))
    {U : S.Obj} {s : S.Fam B U} (hs : b.Good s) {p : S.pt} (x : S.ptOver U p) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
      ∃ t : S.Fam A V, a.Good t ∧
        ∀ q z, f q (t q z) = s q (S.map i q z) := by
  obtain ⟨v, hv⟩ := hsurj p (s p x)
  obtain ⟨V, y, i, rfl, t, ht, -, e⟩ := hf.local_lift hs hv
  exact ⟨V, y, i, rfl, t, ht, e⟩
theorem Map.of_surjective (hf : a.Map b f) (hsurj : ∀ p, Function.Surjective (f p))
    {g : ∀ p, B p → C p} (h : a.Map c (fun p x => g p (f p x))) :
    b.Map c g := by
  intro U s hs
  refine c.locality fun p x => ?_
  obtain ⟨V, y, i, rfl, t, ht, e⟩ := hf.local_surj hsurj hs x
  exact ⟨V, y, i, rfl, (h ht).congr (fun q z => congrArg (g q) (e q z))⟩
theorem Map₂.of_surjective (hf : a.Map b f) (hsurj : ∀ p, Function.Surjective (f p))
    {f' : ∀ p, A' p → B' p} (hf' : a'.Map b' f') (hsurj' : ∀ p, Function.Surjective (f' p))
    {g : ∀ p, B p → B' p → C p}
    (h : a.Map₂ a' c (fun p x y => g p (f p x) (f' p y))) :
    b.Map₂ b' c g := by
  intro U s s' hs hs'
  refine c.locality fun p x => ?_
  obtain ⟨V, y, i, rfl, t, ht, e⟩ := hf.local_surj hsurj hs x
  obtain ⟨W, z, j, rfl, t', ht', e'⟩ := hf'.local_surj hsurj' (hs'.res i) y
  exact ⟨W, z, (j ≫ i), S.map_comp .., (h (ht.res j) ht').congr (fun q z => by
    simp only [e, e', S.map_comp])⟩
theorem Map.additive_of_surjective [∀ p, AddCommGroup (A p)] [∀ p, AddCommGroup (B p)]
    [ha : a.Additive] (f : ∀ p, A p →+ B p) (hf : a.Map b (fun p => f p))
    (hsurj : ∀ p, Function.Surjective (f p)) : b.Additive where
  zero U := (hf (ha.zero U)).congr fun _ _ => map_zero _
  add := Map₂.of_surjective hf hsurj hf hsurj
    (fun _ _ _ hs ht => (hf (ha.add hs ht)).congr fun _ _ => map_add _ _ _)
  neg := Map.of_surjective hf hsurj
    (fun _ _ hs => (hf (ha.neg hs)).congr fun _ _ => map_neg _ _)
public def KernelPairOpen (a : Sheets A) (f : ∀ p, A p → B p) : Prop :=
  ∀ ⦃U : S.Obj⦄ ⦃s t : S.Fam A U⦄, a.Good s → a.Good t →
    ∀ ⦃p : S.pt⦄ (x : S.ptOver U p), f p (s p x) = f p (t p x) →
      ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
        ∀ q z, f q (s q (S.map i q z)) = f q (t q (S.map i q z))
theorem Map.kernelPairOpen (hf : a.Map b f) : a.KernelPairOpen f :=
  fun _ _ _ hs ht _ x h => b.local_eq (hf hs) (hf ht) x h
public def quotientBasis (a : Sheets A) (f : ∀ p, A p → B p)
    (hf : a.KernelPairOpen f) (hsurj : ∀ p, Function.Surjective (f p)) :
    Basis B where
  Basic {U} s := ∃ t : S.Fam A U, a.Good t ∧ s = fun p x => f p (t p x)
  res := by
    rintro _ _ i _ ⟨_, ht, rfl⟩
    exact ⟨_, ht.res i, rfl⟩
  exists_basic {p} v := by
    obtain ⟨w, rfl⟩ := hsurj p v
    obtain ⟨U, x, t, ht, rfl⟩ := a.exists_good w
    exact ⟨U, x, _, ⟨_, ht, rfl⟩, rfl⟩
  local_eq := by rintro _ _ _ ⟨_, hs, rfl⟩ ⟨_, ht, rfl⟩; exact fun x => hf hs ht x
public def quotient (a : Sheets A) (f : ∀ p, A p → B p)
    (hf : a.KernelPairOpen f) (hsurj : ∀ p, Function.Surjective (f p)) : Sheets B :=
  (a.quotientBasis f hf hsurj).generate
theorem map_quotient (hf : a.KernelPairOpen f) (hsurj : ∀ p, Function.Surjective (f p)) :
    a.Map (a.quotient f hf hsurj) f :=
  fun _ _ hs => (a.quotientBasis f hf hsurj).good ⟨_, hs, rfl⟩
theorem quotient_eq_of_map (hf : a.KernelPairOpen f)
    (hsurj : ∀ p, Function.Surjective (f p)) (h : a.Map b f) :
    a.quotient f hf hsurj = b :=
  eq_of_le (Map.of_surjective (map_quotient hf hsurj) hsurj h)
end OAI.NumberTheory.Transcendence.Sheets
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Topos.OverPoint ===
section
section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Transcendence.OverPoint
universe u
variable {C : Type u} [Category.{0} C]
variable {ι : Type u} {A : ι → C} {X Y Z : C}
variable (x : OverPoint A X)
theorem push_eq_iff (f g : X ⟶ Y) :
    x.push f = x.push g ↔ (x.hom ≫ f) = (x.hom ≫ g) := by
  simp [push]
public abbrev taut (f : X ⟶ Y) : (x.push f).Lift f := ⟨x.hom, rfl⟩
namespace Lift
variable {x} {f : Y ⟶ X} (t : x.Lift f)
public abbrev up : OverPoint A Y := ⟨x.idx, t.hom⟩
@[simp] lemma push_up : t.up.push f = x := congrArg (OverPoint.mk x.idx) t.fac
@[simp] lemma hom_taut (y : OverPoint A Y) : (y.taut f).hom = y.hom := rfl
@[simp] lemma up_taut (y : OverPoint A Y) : (y.taut f).up = y := rfl
public def induction {motive : (x : OverPoint A X) → (t : x.Lift f) → Sort*}
    (taut : ∀ y : OverPoint A Y, motive _ (y.taut f))
    (x : OverPoint A X) (t : x.Lift f) : motive x t := by
  cases x with | mk Ω hom =>
  cases t with | mk g fac =>
  change A Ω ⟶ Y at g
  change (g ≫ f) = hom at fac
  subst hom
  exact taut ⟨Ω, g⟩
public def sigmaEquiv (f : Y ⟶ X) : (Σ x : OverPoint A X, Lift x f) ≃ OverPoint A Y where
  toFun p := p.2.up
  invFun y := ⟨_, y.taut f⟩
  left_inv := by
    rintro ⟨x, t⟩
    induction x, t using Lift.induction with | taut y => rfl
  right_inv _ := rfl
lemma up_injective : Function.Injective (up (x := x) (f := f)) := by
  intro t s h
  exact Sigma.mk.inj_iff.mp ((sigmaEquiv f).injective (a₁ := ⟨_, t⟩) (a₂ := ⟨_, s⟩) h)
    |>.2 |> eq_of_heq
public instance [Mono f] : Subsingleton (x.Lift f) :=
  ⟨fun t s => Lift.ext ((cancel_mono f).mp (t.fac.trans s.fac.symm))⟩
public def post (g : Y ⟶ Z) {i : Z ⟶ X} (w : (g ≫ i) = f) : x.Lift i where
  hom := (t.hom ≫ g)
  fac := by rw [Category.assoc, w, t.fac]
@[simp] lemma hom_post (g : Y ⟶ Z) {i : Z ⟶ X} (w : (g ≫ i) = f) :
    (t.post g w).hom = (t.hom ≫ g) := rfl
@[simp] lemma up_post (g : Y ⟶ Z) {i : Z ⟶ X} (w : (g ≫ i) = f) :
    (t.post g w).up = t.up.push g := rfl
variable {W : C} {i : Y ⟶ Z} {g : X ⟶ W} {p : Z ⟶ W}
public def map (w : CommSq i f p g) : (x.push g).Lift p where
  hom := (t.hom ≫ i)
  fac := by rw [Category.assoc, w.w, t.fac_assoc, push_hom]
@[simp] lemma hom_map (w : CommSq i f p g) : (t.map w).hom = (t.hom ≫ i) := rfl
@[simp] lemma up_map (w : CommSq i f p g) : (t.map w).up = t.up.push i := rfl
lemma map_bijective (h : IsPullback i f p g) :
    Function.Bijective (fun t : x.Lift f => t.map h.toCommSq) := by
  constructor
  · intro t s e
    exact Lift.ext (h.hom_ext (congrArg Lift.hom e) (by simp))
  · intro s
    obtain ⟨l, h₁, h₂⟩ := h.exists_lift s.hom x.hom s.fac
    exact ⟨⟨l, h₂⟩, Lift.ext h₁⟩
public def equiv (x : OverPoint A X) (h : IsPullback i f p g) : x.Lift f ≃ (x.push g).Lift p :=
  Equiv.ofBijective _ (map_bijective h)
@[simp] lemma equiv_apply (h : IsPullback i f p g) :
    equiv _ h t = t.map h.toCommSq := rfl
end Lift
end OAI.NumberTheory.Transcendence.OverPoint
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.Affine.Coordinates ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix Set
variable {X Y Z : Type} [Preaffine X] [Preaffine Y] [Preaffine Z]
theorem Regular.map_range_pull {f : X → Y} (hf : Regular f) :
    hf.pull.range.map (coords X).val = (coords Y).map (functionPull f) := by
  rw [← AlgHom.range_comp]
  change ((functionPull f).comp (coords Y).val).range = _
  rw [AlgHom.range_comp, Subalgebra.range_val]
theorem ZInducing.of_comp {f : X → Y} {g : Y → Z}
    (h : ZInducing (g ∘ f)) (hf : Regular f) (hg : Regular g) :
    ZInducing f :=
  hf.zInducing_iff.mpr <| Function.Surjective.of_comp
    (show Function.Surjective (hf.pull ∘ hg.pull) from h.surjective_pull)
theorem Regular.zInducing_of_leftInverse {f : X → Y} {g : Y → X}
    (hf : Regular f) (hg : Regular g) (h : Function.LeftInverse g f) :
    ZInducing f :=
  ZInducing.of_comp (by rw [h.id]; exact zInducing_id) hf hg
theorem ZInducing.comp_iff {g : Y → Z} (hg : ZInducing g) {f : X → Y} :
    ZInducing (g ∘ f) ↔ ZInducing f :=
  ⟨fun h => h.of_comp (hg.regular_iff.mpr h.regular) hg.regular, hg.comp⟩
theorem ZInducing.of_factors {f : X → Y} {g : Y → Z} {h : X → Z}
    (hh : ZInducing h) (hf : Regular f) (hg : Regular g)
    (he : ∀ x, g (f x) = h x) : ZInducing f :=
  ZInducing.of_comp ((funext he : g ∘ f = h).symm ▸ hh) hf hg
theorem ZInducing.restrict {f : X → Y} (hf : ZInducing f) (s : Set X) :
    ZInducing (s.domRestrict f) :=
  hf.comp zInducing_subtype_val
theorem zInducing_inclusion {s t : Set X} (h : s ⊆ t) :
    ZInducing (inclusion h) :=
  zInducing_subtype_val.comp_iff.mp zInducing_subtype_val
theorem ZInducing.fg {f : X → Y} (hf : ZInducing f) (hy : (coords Y).FG) :
    (coords X).FG := by
  rw [hf]
  exact hy.map _
theorem sup_range_pull_prod :
    (regular_fst (X := X) (Y := Y)).pull.range ⊔ regular_snd.pull.range = ⊤ := by
  apply Subalgebra.map_injective (f := (coords (X × Y)).val) Subtype.val_injective
  rw [Algebra.map_sup, Regular.map_range_pull, Regular.map_range_pull, Algebra.map_top,
    Subalgebra.range_val]
  rfl
variable {ι : Type} {A : ι → Type} [∀ i, Preaffine (A i)]
theorem iSup_range_pull_pi :
    ⨆ i, (regular_apply (A := A) i).pull.range = ⊤ := by
  apply Subalgebra.map_injective (f := (coords (∀ i, A i)).val) Subtype.val_injective
  rw [(Subalgebra.gc_map_comap _).l_iSup, Algebra.map_top, Subalgebra.range_val]
  simp_rw [Regular.map_range_pull]
  rfl
omit [Preaffine X] in
theorem ZInducing.map_le_of_square {W : Type} [Preaffine W]
    {g : Z → W} {p : X → Z} {q : Y → W} {f : X → Y}
    (hg : ZInducing g) (hq : Regular q) (h : ∀ x, q (f x) = g (p x)) :
    (coords Z).map (functionPull p) ≤ (coords Y).map (functionPull f) := by
  apply Subalgebra.map_le.mpr
  intro a ha
  obtain ⟨b, hb, rfl⟩ := hg.exists_extend (Groups.regular_iff.mpr ha)
  exact Subalgebra.mem_map.mpr ⟨_, (hb.comp hq).mem_coords, funext fun x => congrArg b (h x)⟩
theorem ZInducing.prodMap {W : Type} [Preaffine W]
    {f : X → Z} {g : Y → W} (hf : ZInducing f) (hg : ZInducing g) :
    ZInducing (Prod.map f g) :=
  le_antisymm (sup_le
    (hf.map_le_of_square regular_fst fun _ => rfl)
    (hg.map_le_of_square regular_snd fun _ => rfl))
    (regular_iff_map_le.mp ((hf.regular.comp regular_fst).prodMk
      (hg.regular.comp regular_snd)))
theorem zInducing_piMap {B : ι → Type} [∀ i, Preaffine (B i)]
    {f : ∀ i, A i → B i} (hf : ∀ i, ZInducing (f i)) :
    ZInducing (fun x : ∀ i, A i => fun i => f i (x i)) :=
  le_antisymm (iSup_le fun i => (hf i).map_le_of_square (regular_apply i) fun _ => rfl)
    (regular_iff_map_le.mp (regular_pi fun i => (hf i).regular.comp (regular_apply i)))
theorem coords_complex : coords ℂ = Algebra.adjoin ℂ {id} := rfl
theorem coords_pi_complex :
    coords (ι → ℂ) = Algebra.adjoin ℂ (range fun i x => x i) := by
  refine le_antisymm (iSup_le fun i => ?_) (Algebra.adjoin_le ?_)
  · rw [coords_complex, AlgHom.map_adjoin_singleton]
    exact Algebra.adjoin_mono (singleton_subset_iff.mpr (mem_range.mpr ⟨i, rfl⟩))
  · rintro _ ⟨i, rfl⟩
    exact (regular_apply i).mem_coords
theorem zInducing_pi_complex_iff {g : X → ι → ℂ} :
    ZInducing g ↔ Algebra.adjoin ℂ (range fun i x => g x i) = coords X := by
  rw [ZInducing, coords_pi_complex, AlgHom.map_adjoin, ← range_comp, eq_comm]
  rfl
theorem zInducing_of_adjoin {s : Set (X → ℂ)} (hs : Algebra.adjoin ℂ s = coords X) :
    ZInducing (fun x (f : s) => f.val x) := by
  apply zInducing_pi_complex_iff.mpr
  simpa using hs
section Algebra
variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
theorem adjoin_eq_top_iff {S : Subalgebra k R} {s : Set S} :
    Algebra.adjoin k s = ⊤ ↔ Algebra.adjoin k (S.val '' s) = S := by
  rw [← (Subalgebra.map_injective (f := S.val) Subtype.val_injective).eq_iff,
    AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val]
theorem exists_finite_of_mem_adjoin {s : Set R} {x : R} (hx : x ∈ Algebra.adjoin k s) :
    ∃ t : Set R, t.Finite ∧ t ⊆ s ∧ x ∈ Algebra.adjoin k t := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    exact ⟨{y}, finite_singleton _, singleton_subset_iff.mpr hy,
      Algebra.subset_adjoin (mem_singleton _)⟩
  | algebraMap c =>
    exact ⟨∅, finite_empty, empty_subset _, (Algebra.adjoin k _).algebraMap_mem _⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨t, ft, ht, hx⟩ := hx
    obtain ⟨u, fu, hu, hy⟩ := hy
    exact ⟨_, ft.union fu, union_subset ht hu, add_mem
      (Algebra.adjoin_mono subset_union_left hx)
      (Algebra.adjoin_mono subset_union_right hy)⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨t, ft, ht, hx⟩ := hx
    obtain ⟨u, fu, hu, hy⟩ := hy
    exact ⟨_, ft.union fu, union_subset ht hu, mul_mem
      (Algebra.adjoin_mono subset_union_left hx)
      (Algebra.adjoin_mono subset_union_right hy)⟩
theorem exists_fin_generators {S : Subalgebra k R} (hfg : S.FG)
    {s : Set R} (hs : Algebra.adjoin k s = S) :
    ∃ (n : ℕ) (f : Fin n → R), Algebra.adjoin k (range f) = S ∧ ∀ i, f i ∈ s := by
  obtain ⟨t, ht, rfl⟩ := Subalgebra.fg_def.mp hfg
  have := ht.fintype
  have h (i : t) : i.val ∈ Algebra.adjoin k s := hs.symm ▸ Algebra.subset_adjoin i.prop
  choose u fu hu hu' using fun i => exists_finite_of_mem_adjoin (h i)
  let v := ⋃ i, u i
  have hv : v ⊆ s := iUnion_subset hu
  have := (finite_iUnion fu).fintype
  let e := Fintype.equivFin v
  refine ⟨_, Subtype.val ∘ e.symm, ?_, fun _ => hv (e.symm _).prop⟩
  have he : range (Subtype.val ∘ e.symm) = v := by simp [range_comp]
  rw [he]
  refine le_antisymm ((Algebra.adjoin_mono hv).trans (le_of_eq hs)) (Algebra.adjoin_le ?_)
  exact fun x hx => Algebra.adjoin_mono (subset_iUnion u _) (hu' ⟨x, hx⟩)
end Algebra
theorem zInducing_coord_iff {f : ι → coords X} :
    ZInducing (fun x i => (f i).val x) ↔ Algebra.adjoin ℂ (range f) = ⊤ := by
  rw [adjoin_eq_top_iff, ← range_comp, zInducing_pi_complex_iff]
  rfl
theorem zInducing_coords :
    ZInducing (fun (x : X) (f : coords X) => f.val x) :=
  (zInducing_coord_iff (f := id)).mpr (by simp)
theorem coords_fg_iff :
    (coords X).FG ↔ ∃ (n : ℕ) (f : X → Fin n → ℂ), ZInducing f := by
  constructor
  · intro h
    obtain ⟨n, g, hg, -⟩ := exists_fin_generators h (Algebra.adjoin_eq _)
    exact ⟨n, fun x i => g i x, zInducing_pi_complex_iff.mpr hg⟩
  · rintro ⟨_, _, h⟩
    exact Subalgebra.fg_def.mpr ⟨_, finite_range _, zInducing_pi_complex_iff.mp h⟩
theorem ZInducing.adjoin_eq_top {g : X → ι → ℂ} (hg : ZInducing g) :
    Algebra.adjoin ℂ (range fun i => (hg.regular.apply i).coord) = ⊤ :=
  zInducing_coord_iff.mp hg
theorem zInducing_iff_surjective_aeval {f : ι → coords X} :
    ZInducing (fun x i => (f i).val x) ↔
      Function.Surjective (MvPolynomial.aeval (R := ℂ) f) := by
  rw [zInducing_coord_iff, ← MvPolynomial.aeval_range, AlgHom.range_eq_top]
theorem ZInducing.surjective_aeval {g : X → ι → ℂ} (hg : ZInducing g) :
    Function.Surjective
      (MvPolynomial.aeval (R := ℂ) fun i => (hg.regular.apply i).coord) :=
  zInducing_iff_surjective_aeval.mp hg
variable {R : Type*} [CommSemiring R] [Algebra R ℂ]
theorem coord_mv_aeval_apply (g : ι → coords X) (p : MvPolynomial ι R) (x : X) :
    (MvPolynomial.aeval g p).val x = MvPolynomial.aeval (fun i => (g i).val x) p :=
  MvPolynomial.comp_aeval_apply g ((point x).restrictScalars R) p
theorem coord_aeval_apply (g : coords X) (p : Polynomial R) (x : X) :
    (Polynomial.aeval g p).val x = Polynomial.aeval (g.val x) p :=
  (Polynomial.aeval_algHom_apply ((point x).restrictScalars R) g p).symm
theorem ZInducing.regular_iff_polynomial {g : X → ι → ℂ} (hg : ZInducing g) {f : X → ℂ} :
    Regular f ↔ ∃ p : MvPolynomial ι ℂ, ∀ x, MvPolynomial.eval (g x) p = f x := by
  constructor
  · intro hf
    obtain ⟨p, hp⟩ := hg.surjective_aeval hf.coord
    refine ⟨p, fun x => ?_⟩
    have hx := congrFun (congrArg Subtype.val hp) x
    rw [coord_mv_aeval_apply] at hx
    exact hx
  · rintro ⟨p, hp⟩
    exact (hg.regular.mv_eval p).congr hp
theorem regular_pi_complex_iff {f : (ι → ℂ) → ℂ} :
    Regular f ↔ ∃ p : MvPolynomial ι ℂ, ∀ x, MvPolynomial.eval x p = f x :=
  zInducing_id.regular_iff_polynomial
public def mvPolyEquivCoords (ι : Type) : MvPolynomial ι ℂ ≃ₐ[ℂ] coords (ι → ℂ) :=
  AlgEquiv.ofBijective
    (MvPolynomial.aeval fun i => (regular_apply i).coord)
    ⟨by
      intro p q h
      apply MvPolynomial.funext
      intro x
      have hx := congrFun (congrArg Subtype.val h) x
      rw [coord_mv_aeval_apply, coord_mv_aeval_apply] at hx
      exact hx,
    zInducing_iff_surjective_aeval.mp zInducing_id⟩
@[simp] theorem mvPolyEquivCoords_apply (p : MvPolynomial ι ℂ) (x : ι → ℂ) :
    (mvPolyEquivCoords ι p).val x = MvPolynomial.eval x p :=
  coord_mv_aeval_apply (fun i => (regular_apply i).coord) p x
@[simp] theorem mvPolyEquivCoords_X (i : ι) :
    mvPolyEquivCoords ι (MvPolynomial.X i) = (regular_apply i).coord :=
  MvPolynomial.aeval_X _ _
theorem mvPolyEquivCoords_toAlgHom :
    (mvPolyEquivCoords ι).toAlgHom = MvPolynomial.aeval fun i => (regular_apply i).coord :=
  rfl
@[simp] theorem eval_mvPolyEquivCoords_symm (f : coords (ι → ℂ)) (x : ι → ℂ) :
    MvPolynomial.eval x ((mvPolyEquivCoords ι).symm f) = f.val x := by
  rw [← mvPolyEquivCoords_apply, AlgEquiv.apply_symm_apply]
theorem adjoin_complex_coord :
    Algebra.adjoin ℂ {(regular_id (X := ℂ)).coord} = ⊤ := by
  rw [adjoin_eq_top_iff, image_singleton]
  rfl
public def polyEquivCoords : Polynomial ℂ ≃ₐ[ℂ] coords ℂ :=
  AlgEquiv.ofBijective (Polynomial.aeval regular_id.coord)
    ⟨by
      intro p q h
      apply Polynomial.funext
      intro x
      have hx := congrFun (congrArg Subtype.val h) x
      rw [coord_aeval_apply, coord_aeval_apply] at hx
      exact hx, by
      rw [← AlgHom.range_eq_top, ← Algebra.adjoin_singleton_eq_range_aeval]
      exact adjoin_complex_coord⟩
@[simp] theorem polyEquivCoords_apply (p : Polynomial ℂ) (x : ℂ) :
    (polyEquivCoords p).val x = p.eval x :=
  coord_aeval_apply regular_id.coord p x
@[simp] theorem polyEquivCoords_X :
    polyEquivCoords Polynomial.X = regular_id.coord :=
  Polynomial.aeval_X _
theorem polyEquivCoords_toAlgHom :
    polyEquivCoords.toAlgHom = Polynomial.aeval regular_id.coord := rfl
@[simp] theorem eval_polyEquivCoords_symm (f : coords ℂ) (x : ℂ) :
    (polyEquivCoords.symm f).eval x = f.val x := by
  rw [← polyEquivCoords_apply, AlgEquiv.apply_symm_apply]
theorem regular_complex_iff {f : ℂ → ℂ} :
    Regular f ↔ ∃ p : Polynomial ℂ, ∀ x, p.eval x = f x :=
  ⟨fun hf => ⟨_, eval_polyEquivCoords_symm hf.coord⟩,
   fun ⟨p, hp⟩ => (regular_id.poly_eval p).congr hp⟩
section
variable [HasSigma X] [HasSigma Y]
theorem Regular.map_le_adjoin_rat [RationalFrame Y]
    {f : X → Y} (hf : Regular f) (he : EquivariantOver ℚ f) :
    (coords Y).map (functionPull f) ≤
      Algebra.adjoin ℂ {g | g ∈ coords X ∧ EquivariantOver ℚ g} := by
  apply Subalgebra.map_le.mpr
  refine (RationalFrame.generated Y).trans (Algebra.adjoin_le ?_)
  rintro g ⟨hg, he'⟩
  exact Algebra.subset_adjoin ⟨hf hg, he'.comp he⟩
theorem ZInducing.rationalFrame [RationalFrame Y] {f : X → Y}
    (hf : ZInducing f) (he : EquivariantOver ℚ f) :
    RationalFrame X :=
  ⟨(le_of_eq hf).trans (hf.regular.map_le_adjoin_rat he)⟩
public instance : RationalFrame ℂ where
  generated :=
    Algebra.adjoin_mono (singleton_subset_iff.mpr ⟨regular_id.mem_coords, equivariantOver_id⟩)
public instance [RationalFrame X] [RationalFrame Y] : RationalFrame (X × Y) where
  generated := sup_le
    (regular_fst.map_le_adjoin_rat fun _ _ _ => rfl)
    (regular_snd.map_le_adjoin_rat fun _ _ _ => rfl)
public instance [∀ i, HasSigma (A i)] [∀ i, RationalFrame (A i)] :
    RationalFrame (∀ i, A i) where
  generated := iSup_le fun i => (regular_apply i).map_le_adjoin_rat fun _ _ _ => rfl
public instance {m n : Type} [RationalFrame X] : RationalFrame (Matrix m n X) :=
  inferInstanceAs (RationalFrame (m → n → X))
public instance : RationalFrame ℂˣ :=
  zInducing_units.rationalFrame fun _ _ _ => rfl
public instance {n : Type} [Fintype n] [DecidableEq n] : RationalFrame (GL n ℂ) :=
  zInducing_units.rationalFrame fun _ _ _ => rfl
variable [RationalFrame X]
theorem adjoin_rat :
    Algebra.adjoin ℂ {f | f ∈ coords X ∧ EquivariantOver ℚ f} = coords X :=
  le_antisymm (Algebra.adjoin_le fun _ hf => hf.1) (RationalFrame.generated X)
theorem exists_zInducing_rat (X : Type) [Preaffine X] [HasSigma X] [RationalFrame X] :
    ∃ (ι : Type) (f : X → ι → ℂ), ZInducing f ∧ EquivariantOver ℚ f :=
  ⟨_, _, zInducing_of_adjoin adjoin_rat, equivariantOver_pi_iff.mpr fun i => i.prop.2⟩
theorem exists_zInducing_fin_rat (hfg : (coords X).FG) :
    ∃ (n : ℕ) (f : X → Fin n → ℂ), ZInducing f ∧ EquivariantOver ℚ f := by
  obtain ⟨n, g, hg, he⟩ := exists_fin_generators hfg adjoin_rat
  exact ⟨n, fun x i => g i x, zInducing_pi_complex_iff.mpr hg,
    equivariantOver_pi_iff.mpr fun i => (he i).2⟩
theorem Regular.conjugate_scalar {f : X → ℂ} (hf : Regular f) (σ : GalC) :
    Regular (fun x => σ (f (twist σ.symm x))) := by
  replace hf := RationalFrame.generated X hf.mem_coords
  induction hf using Algebra.adjoin_induction with
  | mem g hg =>
    refine (regular_iff.mpr hg.1).congr fun x => ?_
    exact ((hg.2 σ (.rat σ) _).trans (congrArg g (twist_twist_symm σ x))).symm
  | algebraMap c => exact regular_const (X := X) (y := σ c)
  | add _ _ _ _ hx hy => exact (hx.add hy).congr fun _ => (map_add σ _ _).symm
  | mul _ _ _ _ hx hy => exact (hx.mul hy).congr fun _ => (map_mul σ _ _).symm
theorem Regular.conjugate [RationalFrame Y]
    {f : X → Y} (hf : Regular f) (σ : GalC) :
    Regular (fun x => twist σ (f (twist σ.symm x))) := by
  apply regular_of_generators (RationalFrame.generated Y)
  rintro g ⟨hg, he⟩
  exact (((regular_iff.mpr hg).comp hf).conjugate_scalar σ).congr fun _ => he σ (.rat σ) _
theorem Regular.conjugate_on [RationalFrame Y] {s t : Set X} {f : s → Y} (hf : Regular f)
    (σ : GalC) (h : MapsTo (twist σ.symm) t s) :
    Regular (fun x : t => twist σ (f ⟨_, h x.prop⟩)) := by
  apply regular_of_generators (RationalFrame.generated Y)
  rintro g ⟨hg, he⟩
  obtain ⟨a, ha, ha'⟩ := regular_on_iff.mp ((regular_iff.mpr hg).comp hf)
  exact ((ha.conjugate_scalar σ).restrict t).congr fun x =>
    (congrArg σ (ha' ⟨_, h x.prop⟩)).trans (he σ (.rat σ) _)
end
public class ZFiniteType (X : Type) [Preaffine X] : Prop where
  fg (X) : (coords X).FG
public instance [ZFiniteType X] : Algebra.FiniteType ℂ (coords X) :=
  (Subalgebra.fg_iff_finiteType _).mp (ZFiniteType.fg X)
public instance [ZFiniteType X] : IsNoetherianRing (coords X) :=
  isNoetherianRing_of_fg (ZFiniteType.fg X)
public instance (priority := 100) [Affine X] : ZFiniteType X := ⟨Affine.fg X⟩
public instance : ZFiniteType ℂ :=
  ⟨Subalgebra.fg_def.mpr ⟨_, finite_singleton _, coords_complex.symm⟩⟩
public instance [ZFiniteType X] [ZFiniteType Y] : ZFiniteType (X × Y) :=
  ⟨((ZFiniteType.fg X).map _).sup ((ZFiniteType.fg Y).map _)⟩
theorem subalgebra_fg_iSup {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
    [Finite ι] {S : ι → Subalgebra k R} (h : ∀ i, (S i).FG) :
    (⨆ i, S i).FG := by
  choose t ft ht using fun i => Subalgebra.fg_def.mp (h i)
  exact Subalgebra.fg_def.mpr ⟨_, finite_iUnion ft,
    by rw [Algebra.adjoin_iUnion]; simp_rw [ht]⟩
public instance [Finite ι] [∀ i, ZFiniteType (A i)] : ZFiniteType (∀ i, A i) :=
  ⟨subalgebra_fg_iSup fun i => (ZFiniteType.fg (A i)).map _⟩
public instance {m n : Type} [Finite m] [Finite n] [ZFiniteType X] :
    ZFiniteType (Matrix m n X) :=
  inferInstanceAs (ZFiniteType (m → n → X))
theorem ZInducing.finiteType [ZFiniteType Y] {f : X → Y} (hf : ZInducing f) :
    ZFiniteType X :=
  ⟨hf.fg (ZFiniteType.fg Y)⟩
public instance [ZFiniteType X] {p : X → Prop} : ZFiniteType (Subtype p) :=
  zInducing_subtype_val.finiteType
public instance [ZFiniteType X] [Monoid X] : ZFiniteType Xˣ :=
  zInducing_units.finiteType
theorem exists_zInducing_fin (X : Type) [Preaffine X] [ZFiniteType X] :
    ∃ (n : ℕ) (f : X → Fin n → ℂ), ZInducing f :=
  coords_fg_iff.mp (ZFiniteType.fg X)
public class ZSeparated (X : Type) [Preaffine X] : Prop where
  point_injective : Function.Injective (@point X _)
export ZSeparated (point_injective)
public instance (priority := 100) [Affine X] : ZSeparated X :=
  ⟨(Affine.bijective_point X).injective⟩
@[simp] theorem point_inj [ZSeparated X] {x y : X} : point x = point y ↔ x = y :=
  point_injective.eq_iff
theorem eq_of_coords [ZSeparated X] {x y : X}
    (h : ∀ f : coords X, f.val x = f.val y) : x = y :=
  point_injective (AlgHom.ext h)
theorem ZInducing.injective [ZSeparated X] {f : X → Y} (hf : ZInducing f) :
    Function.Injective f := by
  intro x y he
  apply eq_of_coords
  intro g
  obtain ⟨p, rfl⟩ := hf.surjective_pull g
  exact congrArg p.val he
theorem Regular.congr_of_point_eq [ZSeparated Y] {f : X → Y}
    (hf : Regular f) {x y : X} (h : point x = point y) : f x = f y :=
  eq_of_coords fun g => DFunLike.congr_fun h (hf.pull g)
theorem Regular.zSeparated [ZSeparated Y] {f : X → Y}
    (hf : Regular f) (hi : Function.Injective f) : ZSeparated X :=
  ⟨fun _ _ h => hi (hf.congr_of_point_eq h)⟩
public instance : ZSeparated ℂ :=
  ⟨fun _ _ h => DFunLike.congr_fun h regular_id.coord⟩
public instance [ZSeparated X] [ZSeparated Y] : ZSeparated (X × Y) :=
  ⟨fun _ _ h => Prod.ext (regular_fst.congr_of_point_eq h)
    (regular_snd.congr_of_point_eq h)⟩
public instance [∀ i, ZSeparated (A i)] : ZSeparated (∀ i, A i) :=
  ⟨fun _ _ h => funext fun i => (regular_apply i).congr_of_point_eq h⟩
public instance {m n : Type} [ZSeparated X] : ZSeparated (Matrix m n X) :=
  inferInstanceAs (ZSeparated (m → n → X))
public instance [ZSeparated X] {p : X → Prop} : ZSeparated (Subtype p) :=
  regular_subtype_val.zSeparated Subtype.val_injective
public instance [ZSeparated X] [Monoid X] : ZSeparated Xˣ :=
  regular_units_val.zSeparated Units.val_injective
theorem Regular.ext_of_pull [ZSeparated Y] {f g : X → Y}
    (hf : Regular f) (hg : Regular g) (h : hf.pull = hg.pull) : f = g :=
  funext fun x => eq_of_coords fun p =>
    congrFun (congrArg Subtype.val (DFunLike.congr_fun h p)) x
section
variable {S : Type*} [Semiring S] [Algebra ℂ S]
theorem coords_complex_hom_ext {φ ψ : coords ℂ →ₐ[ℂ] S}
    (h : φ regular_id.coord = ψ regular_id.coord) : φ = ψ :=
  AlgHom.ext_of_adjoin_eq_top adjoin_complex_coord (by rintro _ rfl; exact h)
theorem coords_prod_hom_ext {φ ψ : coords (X × Y) →ₐ[ℂ] S}
    (h₁ : φ.comp regular_fst.pull = ψ.comp regular_fst.pull)
    (h₂ : φ.comp regular_snd.pull = ψ.comp regular_snd.pull) :
    φ = ψ := by
  have h : ⊤ ≤ φ.equalizer ψ := by
    rw [← sup_range_pull_prod]
    apply sup_le
    · rintro _ ⟨x, rfl⟩
      exact DFunLike.congr_fun h₁ x
    · rintro _ ⟨x, rfl⟩
      exact DFunLike.congr_fun h₂ x
  exact AlgHom.ext fun _ => h Algebra.mem_top
theorem coords_pi_hom_ext {φ ψ : coords (∀ i, A i) →ₐ[ℂ] S}
    (h : ∀ i, φ.comp (regular_apply i).pull = ψ.comp (regular_apply i).pull) :
    φ = ψ := by
  have hh : ⊤ ≤ φ.equalizer ψ := by
    rw [← iSup_range_pull_pi]
    apply iSup_le
    rintro i _ ⟨x, rfl⟩
    exact DFunLike.congr_fun (h i) x
  exact AlgHom.ext fun _ => hh Algebra.mem_top
end
theorem point_surjective [Affine X] : Function.Surjective (@point X _) :=
  (Affine.bijective_point X).surjective
theorem affine_of_point_surjective [ZFiniteType X] [ZSeparated X]
    (h : Function.Surjective (@point X _)) : Affine X :=
  ⟨ZFiniteType.fg X, point_injective, h⟩
public instance : Affine ℂ :=
  affine_of_point_surjective fun φ => ⟨φ regular_id.coord, coords_complex_hom_ext rfl⟩
public instance [Affine X] [Affine Y] : Affine (X × Y) := by
  apply affine_of_point_surjective
  intro φ
  obtain ⟨x, hx⟩ := point_surjective (φ.comp regular_fst.pull)
  obtain ⟨y, hy⟩ := point_surjective (φ.comp regular_snd.pull)
  exact ⟨(x, y), coords_prod_hom_ext hx hy⟩
public instance [Finite ι] [∀ i, Affine (A i)] : Affine (∀ i, A i) := by
  apply affine_of_point_surjective
  intro φ
  choose x hx using fun i => point_surjective (φ.comp (regular_apply i).pull)
  exact ⟨x, coords_pi_hom_ext hx⟩
public instance {m n : Type} [Finite m] [Finite n] [Affine X] :
    Affine (Matrix m n X) :=
  inferInstanceAs (Affine (m → n → X))
theorem exists_regular_pull [Affine Y] (φ : coords Y →ₐ[ℂ] coords X) :
    ∃ (f : X → Y) (hf : Regular f), hf.pull = φ := by
  choose f hf using fun x => point_surjective ((point x).comp φ)
  have e (p : coords Y) : p.val ∘ f = (φ p).val :=
    funext fun x => DFunLike.congr_fun (hf x) p
  have hr : Regular f := by
    rintro p hp
    exact (e ⟨p, hp⟩).symm ▸ (φ ⟨p, hp⟩).prop
  exact ⟨f, hr, AlgHom.ext fun p => Subtype.ext (e p)⟩
public def regularPullEquiv (X Y : Type) [Preaffine X] [Preaffine Y] [Affine Y] :
    {f : X → Y // Regular f} ≃ (coords Y →ₐ[ℂ] coords X) :=
  Equiv.ofBijective (fun f => f.prop.pull)
    ⟨fun f g h => Subtype.ext (f.prop.ext_of_pull g.prop h), fun φ => by
      obtain ⟨f, hf, h⟩ := exists_regular_pull φ
      exact ⟨⟨f, hf⟩, h⟩⟩
@[simp] theorem regularPullEquiv_apply [Affine Y] (f : {f : X → Y // Regular f}) :
    regularPullEquiv X Y f = f.prop.pull := rfl
@[simp] theorem pull_regularPullEquiv_symm [Affine Y] (φ : coords Y →ₐ[ℂ] coords X) :
    ((regularPullEquiv X Y).symm φ).prop.pull = φ :=
  (regularPullEquiv X Y).apply_symm_apply φ
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RationalPoint ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
variable {K : Type} [Field K] [Algebra K ℂ]
theorem isRationalPoint_iff {z : ℂ} :
    IsRationalPoint K z ↔ z ∈ Set.range (algebraMap K ℂ) := by
  constructor
  · intro h
    have : CharZero K := CharZero.of_module ℂ
    exact (Fields.fixed_iff K z).mp (fun σ => h _ (fixes_algEquiv σ))
  · rintro ⟨x,rfl⟩
    exact isRationalPoint_algebraMap x
theorem isRationalPoint_iff_mem {F : IntermediateField K ℂ} {z : ℂ} :
    IsRationalPoint F z ↔ z ∈ F := by
  rw [isRationalPoint_iff]
  exact ⟨by rintro ⟨x,rfl⟩; exact x.2, fun h => ⟨⟨_,h⟩, rfl⟩⟩
variable {m n : Type}
theorem isRationalPoint_matrix_iff_range {A : Matrix m n ℂ} :
    IsRationalPoint K A ↔ ∃ A' : Matrix m n K, A'.map (algebraMap K ℂ) = A := by
  rw [isRationalPoint_matrix_iff]
  simp_rw [isRationalPoint_iff, Set.mem_range]
  exact ⟨fun h => by
    choose f hf using h
    exact ⟨of f, Matrix.ext hf⟩, by
    rintro ⟨A',rfl⟩ i j
    exact ⟨_,rfl⟩⟩
theorem isRationalPoint_gl_iff_range [Fintype n] [DecidableEq n] {g : GL n ℂ} :
    IsRationalPoint K g ↔ ∃ g' : GL n K,
      GeneralLinearGroup.map (algebraMap K ℂ) g' = g := by
  rw [isRationalPoint_gl_iff, isRationalPoint_matrix_iff_range]
  constructor
  · rintro ⟨A, hA⟩
    have u : IsUnit A := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      apply ne_zero_of_map (f := algebraMap K ℂ)
      change (algebraMap K ℂ).mapMatrix A = g.val at hA
      rw [RingHom.map_det, hA]
      exact ((Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit).ne_zero
    exact ⟨u.unit, Units.ext hA⟩
  · rintro ⟨g',rfl⟩
    exact ⟨g'.val,rfl⟩
namespace IsRationalPoint
variable [Fintype n] [Fintype m] {A : Matrix m n ℂ}
theorem exists_leftInverse [DecidableEq n]
    (h : IsRationalPoint K A) (hA : Function.Injective A.mulVec) :
    ∃ B : Matrix n m ℂ, IsRationalPoint K B ∧ B * A = 1 := by
  classical
  obtain ⟨A,rfl⟩ := isRationalPoint_matrix_iff_range.mp h
  have hi : Function.Injective (toLin' A) := by
    intro v w hvw
    have e : algebraMap K ℂ ∘ v = algebraMap K ℂ ∘ w := by
      apply hA
      funext i
      change A *ᵥ v = A *ᵥ w at hvw
      rw [← RingHom.map_mulVec, ← RingHom.map_mulVec, hvw]
    exact funext fun i => (algebraMap K ℂ).injective (congrFun e i)
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨B,rfl⟩ := toLin'.surjective f
  have he : B * A = 1 := toLin'.injective (by rw [toLin'_mul, hf, toLin'_one])
  refine ⟨B.map (algebraMap K ℂ), isRationalPoint_matrix_iff_range.mpr ⟨_,rfl⟩, ?_⟩
  rw [← Matrix.map_mul, he, Matrix.map_one] <;> simp
theorem exists_rightInverse [DecidableEq m]
    (h : IsRationalPoint K A) (hA : Function.Surjective A.mulVec) :
    ∃ B : Matrix n m ℂ, IsRationalPoint K B ∧ A * B = 1 := by
  have h' : IsRationalPoint K Aᵀ :=
    isRationalPoint_matrix_iff.mpr fun _ _ => isRationalPoint_matrix_iff.mp h _ _
  have ht : Function.Injective Aᵀ.mulVec := by
    obtain ⟨B,hB⟩ := mulVec_surjective_iff_exists_right_inverse.mp hA
    intro x y hxy
    have h := congr_arg Bᵀ.mulVec hxy
    rwa [mulVec_mulVec, mulVec_mulVec, ← transpose_mul, hB, transpose_one,
      one_mulVec, one_mulVec] at h
  obtain ⟨B,hB,e⟩ := h'.exists_leftInverse ht
  exact ⟨Bᵀ, isRationalPoint_matrix_iff.mpr fun _ _ =>
    isRationalPoint_matrix_iff.mp hB _ _, by simpa using congr_arg transpose e⟩
end IsRationalPoint
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.Group.Regular ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
variable {X Y Z : Type} [Preaffine X] [Preaffine Y] [Preaffine Z]
section Subgroup
variable [Group X]
public instance [RegularMul X] (G : Subgroup X) : RegularMul G where
  regular_mul := regular_subtype_iff.mpr (regular_fst.subtype_val.mul regular_snd.subtype_val)
public instance [RegularInv X] (G : Subgroup X) : RegularInv G where
  regular_inv := regular_subtype_iff.mpr regular_subtype_val.inv
public instance [SMul X Y] [RegularSMul X Y] (G : Subgroup X) : RegularSMul G Y where
  regular_smul := regular_fst.subtype_val.smul regular_snd
theorem regular_subgroup_subtype (G : Subgroup X) : Regular G.subtype :=
  regular_subtype_val
theorem regular_subgroup_inclusion {G H : Subgroup X} (h : G ≤ H) :
    Regular (Subgroup.inclusion h) :=
  regular_inclusion h
end Subgroup
section
variable [MulOneClass X] [MulOneClass Y] [MulOneClass Z]
theorem Regular.monoidHom_restrict {S : Type*} [SetLike S X] [SubmonoidClass S X]
    {f : X →* Y} (hf : Regular f) (s : S) :
    Regular (f.domRestrict s) :=
  hf.comp regular_subtype_val
theorem Regular.monoidHom_codRestrict {S : Type*} [SetLike S Y] [SubmonoidClass S Y]
    {f : X →* Y} (hf : Regular f) (s : S) (h : ∀ x, f x ∈ s) :
    Regular (f.codRestrict s h) :=
  regular_subtype_iff.mpr hf
theorem Regular.monoidHom_comp {g : Y →* Z} {f : X →* Y} (hg : Regular g) (hf : Regular f) :
    Regular (g.comp f) :=
  hg.comp hf
theorem regular_monoidHom_id : Regular (MonoidHom.id X) := regular_id
theorem regular_monoidHom_one : Regular (1 : X →* Y) := regular_const
theorem regular_monoidHom_fst : Regular (MonoidHom.fst X Y) := regular_fst
theorem regular_monoidHom_snd : Regular (MonoidHom.snd X Y) := regular_snd
theorem regular_monoidHom_inl : Regular (MonoidHom.inl X Y) :=
  regular_id.prodMk regular_const
theorem regular_monoidHom_inr : Regular (MonoidHom.inr X Y) :=
  regular_const.prodMk regular_id
theorem Regular.monoidHom_prod {f : X →* Y} {g : X →* Z} (hf : Regular f) (hg : Regular g) :
    Regular (f.prod g) :=
  hf.prodMk hg
theorem Regular.monoidHom_prodMap {W : Type} [Preaffine W] [MulOneClass W]
    {f : X →* Y} {g : W →* Z} (hf : Regular f) (hg : Regular g) :
    Regular (f.prodMap g) :=
  (hf.comp regular_fst).prodMk (hg.comp regular_snd)
theorem regular_monoidHom_pi {ι : Type} {A : ι → Type} [∀ i, Preaffine (A i)]
    [∀ i, MulOneClass (A i)] {f : ∀ i, X →* (A i)}
    (hf : ∀ i, Regular (f i)) :
    Regular (MonoidHom.pi f) :=
  regular_pi hf
end
theorem Regular.monoidHom_mul [MulOneClass X] [CommMonoid Y] [RegularMul Y]
    {f g : X →* Y} (hf : Regular f) (hg : Regular g) :
    Regular (f * g : X →* Y) :=
  hf.mul hg
theorem Regular.monoidHom_inv [MulOneClass X] [CommGroup Y] [RegularInv Y]
    {f : X →* Y} (hf : Regular f) :
    Regular (f⁻¹ : X →* Y) :=
  hf.inv
section
variable [Group X] [Group Y]
theorem Regular.subgroupMap {f : X →* Y} (hf : Regular f) (G : Subgroup X) :
    Regular (f.subgroupMap G) :=
  regular_subtype_iff.mpr (hf.comp regular_subtype_val)
theorem Regular.subgroupComap {f : X →* Y} (hf : Regular f) (G : Subgroup Y) :
    Regular (f.subgroupComap G) :=
  regular_subtype_iff.mpr (hf.comp regular_subtype_val)
theorem Regular.monoidHom_rangeRestrict {f : X →* Y} (hf : Regular f) :
    Regular f.rangeRestrict :=
  regular_subtype_iff.mpr hf
end
theorem Regular.mulEquiv_toMonoidHom [MulOneClass X] [MulOneClass Y]
    {f : X ≃* Y} (hf : Regular f) : Regular (f : X →* Y) :=
  hf
section
variable [Group Y] [RegularMul Y] [RegularInv Y]
theorem Regular.mulAut_conj {f g : X → Y} (hf : Regular f) (hg : Regular g) :
    Regular fun x => MulAut.conj (f x) (g x) :=
  (hf.mul hg).mul hf.inv
theorem Regular.mulAut_conjNormal {H : Subgroup Y} [H.Normal] {f : X → Y} {g : X → H}
    (hf : Regular f) (hg : Regular g) :
    Regular fun x => MulAut.conjNormal (f x) (g x) :=
  regular_subtype_iff.mpr (hf.mulAut_conj hg.subtype_val)
open scoped commutatorElement in
theorem Regular.commutatorElement {f g : X → Y} (hf : Regular f) (hg : Regular g) :
    Regular fun x => ⁅f x, g x⁆ :=
  ((hf.mul hg).mul hf.inv).mul hg.inv
end
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RSys.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
open Function (Injective Surjective)
section
variable {R n : Type*} [CommSemiring R] [Fintype n]
public def MatStable (A : Matrix n n R) (S : Submodule R (n → R)) : Prop :=
  ∀ ⦃v⦄, v ∈ S → A *ᵥ v ∈ S
lemma matStable_iff (A : Matrix n n R) (S : Submodule R (n → R)) :
    MatStable A S ↔ S ∈ Module.End.invtSubmodule A.mulVecLin := Iff.rfl
end
public structure RSys (K : IntermediateField ℚ ℂ) (I : Type*) (n : Type)
    [DecidableEq n] [Fintype n] where
  P : GL n ℂ
  T : I → GL n ℂ
theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.ext_iff.{_su0} {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n : Type} {inst : DecidableEq.{1} n} {inst_1 : Fintype.{0} n} {x y : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n} : Eq.{_su0 + 1} x y ↔ Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} x) (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} y) ∧ Eq.{_su0 + 1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} x) (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} y) := by cases x; cases y; simp
theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.ext.{_su0} {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n : Type} {inst : DecidableEq.{1} n} {inst_1 : Fintype.{0} n} {x y : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n} : Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} x) (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} y) → Eq.{_su0 + 1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} x) (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} y) → Eq.{_su0 + 1} x y := by cases x; cases y; intros; simp_all
namespace RSys
variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable (X : RSys K I n) (Y : RSys K I m)
public def dR (f : Matrix m n ℂ) : Matrix m n ℂ :=
  Y.P.val * f * (X.P⁻¹).val
public structure IsHom (f : Matrix m n ℂ) : Prop where
  rat : IsRationalPoint ℚ f
  rat_dR : IsRationalPoint K (X.dR Y f)
  comm (i : I) : f * (X.T i).val = (Y.T i).val * f
public def dRSub (S : Submodule ℂ (n → ℂ)) : Submodule ℂ (n → ℂ) :=
  S.map X.P.val.mulVecLin
public structure IsSub (S : Submodule ℂ (n → ℂ)) : Prop where
  defined : DefinedOver ℚ (SetLike.coe S)
  defined_dR : DefinedOver K (SetLike.coe (X.dRSub S))
  stable (i : I) : MatStable (X.T i).val S
public def Subquotient : Prop :=
  ∃ (u : FI) (Z : RSys K I u) (i : Matrix m u ℂ) (p : Matrix n u ℂ),
    Z.IsHom Y i ∧ Injective i.mulVec ∧ Z.IsHom X p ∧ Surjective p.mulVec
variable (K I n) in
public def trivialSys : RSys K I n where
  P := 1
  T _ := 1
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.trivialSys_P.{_su0} : ∀ (K : IntermediateField.{0, 0} ℚ ℂ) (I : Type _su0) (n : Type) [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n], Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.trivialSys.{_su0} K I n)) 1 := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.trivialSys_T.{_su0} : ∀ (K : IntermediateField.{0, 0} ℚ ℂ) (I : Type _su0) (n : Type) [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (x : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.trivialSys.{_su0} K I n) x) 1 := by intros; rfl
variable (K I) in
public def unit : RSys K I Unit where
  P := 1
  T _ := 1
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.unit_P.{_su0} : ∀ (K : IntermediateField.{0, 0} ℚ ℂ) (I : Type _su0), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.unit.{_su0} K I)) 1 := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.unit_T.{_su0} : ∀ (K : IntermediateField.{0, 0} ℚ ℂ) (I : Type _su0) (x : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.unit.{_su0} K I) x) 1 := by intros; rfl
public def sum : RSys K I (n ⊕ m) where
  P := glSum (X.P, Y.P)
  T i := glSum (X.T i, Y.T i)
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.sum_T.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n m : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] [inst_2 : DecidableEq.{1} m] [inst_3 : Fintype.{0} m] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (Y : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I m) (i : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.sum.{_su0} X Y) i) (OAI.NumberTheory.Transcendence.Groups.glSum.{0, 0, 0} (Prod.mk.{0, 0} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} X i) (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} Y i))) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.sum_P.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n m : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] [inst_2 : DecidableEq.{1} m] [inst_3 : Fintype.{0} m] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (Y : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I m), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.sum.{_su0} X Y)) (OAI.NumberTheory.Transcendence.Groups.glSum.{0, 0, 0} (Prod.mk.{0, 0} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} X) (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} Y))) := by intros; rfl
public def tens : RSys K I (n × m) where
  P := glTens (X.P, Y.P)
  T i := glTens (X.T i, Y.T i)
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.tens_T.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n m : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] [inst_2 : DecidableEq.{1} m] [inst_3 : Fintype.{0} m] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (Y : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I m) (i : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.tens.{_su0} X Y) i) (OAI.NumberTheory.Transcendence.Groups.glTens.{0, 0, 0} (Prod.mk.{0, 0} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} X i) (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} Y i))) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.tens_P.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n m : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] [inst_2 : DecidableEq.{1} m] [inst_3 : Fintype.{0} m] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (Y : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I m), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.tens.{_su0} X Y)) (OAI.NumberTheory.Transcendence.Groups.glTens.{0, 0, 0} (Prod.mk.{0, 0} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} X) (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} Y))) := by intros; rfl
public def dual : RSys K I n where
  P := glDual X.P
  T i := glDual (X.T i)
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.dual_P.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.dual.{_su0} X)) (OAI.NumberTheory.Transcendence.Groups.glDual.{0, 0} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} X)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.dual_T.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (i : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.dual.{_su0} X) i) (OAI.NumberTheory.Transcendence.Groups.glDual.{0, 0} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} X i)) := by intros; rfl
public def eval (e : TensorExpr) : RSys K I (e.idx n) where
  P := e.eval X.P
  T i := e.eval (X.T i)
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.eval_T.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (e : OAI.NumberTheory.Transcendence.Groups.TensorExpr) (i : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.eval.{_su0} X e) i) ((OAI.NumberTheory.Transcendence.Groups.TensorExpr.eval.{0} e) (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} X i)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.eval_P.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (e : OAI.NumberTheory.Transcendence.Groups.TensorExpr), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.eval.{_su0} X e)) ((OAI.NumberTheory.Transcendence.Groups.TensorExpr.eval.{0} e) (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} X)) := by intros; rfl
lemma eval_x : X.eval .x = X := rfl
lemma eval_one : X.eval .one = unit K I := rfl
lemma eval_plus (e f : TensorExpr) :
    X.eval (e.plus f) = (X.eval e).sum (X.eval f) := rfl
lemma eval_tens (e f : TensorExpr) :
    X.eval (e.tens f) = (X.eval e).tens (X.eval f) := rfl
lemma eval_dual (e : TensorExpr) :
    X.eval e.dual = (X.eval e).dual := rfl
public def GeneratedBy : Prop :=
  ∃ e : TensorExpr, X.Subquotient (Y.eval e)
public def reindex (e : n ≃ m) : RSys K I m where
  P := glReindex e X.P
  T i := glReindex e (X.T i)
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.reindex_T.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n m : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] [inst_2 : DecidableEq.{1} m] [inst_3 : Fintype.{0} m] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (e : Equiv.{1, 1} n m) (i : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.reindex.{_su0} X e) i) ((OAI.NumberTheory.Transcendence.Groups.glReindex.{0, 0, 0} e) (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} X i)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.reindex_P.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n m : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] [inst_2 : DecidableEq.{1} m] [inst_3 : Fintype.{0} m] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (e : Equiv.{1, 1} n m), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.reindex.{_su0} X e)) ((OAI.NumberTheory.Transcendence.Groups.glReindex.{0, 0, 0} e) (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} X)) := by intros; rfl
public def changeFrames (b d : GL n ℂ) : RSys K I n where
  P := d * X.P * b⁻¹
  T i := b * X.T i * b⁻¹
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.changeFrames_T.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (b d : Matrix.GeneralLinearGroup.{0, 0} n ℂ) (i : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.changeFrames.{_su0} X b d) i) (HMul.hMul.{0, 0, 0} (HMul.hMul.{0, 0, 0} b (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} X i)) (Inv.inv.{0} b)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.changeFrames_P.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (b d : Matrix.GeneralLinearGroup.{0, 0} n ℂ), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.changeFrames.{_su0} X b d)) (HMul.hMul.{0, 0, 0} (HMul.hMul.{0, 0, 0} d (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} X)) (Inv.inv.{0} b)) := by intros; rfl
public def restrict (L : IntermediateField ℚ ℂ) {J : Type*} (r : J → I) : RSys L J n where
  P := X.P
  T j := X.T (r j)
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.restrict_P.{_su0, _su1} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (L : IntermediateField.{0, 0} ℚ ℂ) {J : Type _su1} (r : J → I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su1} (OAI.NumberTheory.Transcendence.Groups.RSys.restrict.{_su0, _su1} X L r)) (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} X) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.restrict_T.{_su0, _su1} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (L : IntermediateField.{0, 0} ℚ ℂ) {J : Type _su1} (r : J → I) (j : J), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su1} (OAI.NumberTheory.Transcendence.Groups.RSys.restrict.{_su0, _su1} X L r) j) (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} X (r j)) := by intros; rfl
variable (K I) in
public abbrev Pred :=
  ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a], RSys K I a → Prop
public structure Pred.TensorClosed (p : Pred K I) : Prop where
  unit : p (unit K I)
  sum ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ : p A → p B → p (A.sum B)
  tens ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ : p A → p B → p (A.tens B)
  dual ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃A : RSys K I a⦄ : p A → p A.dual
  subquotient ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ : p B → A.Subquotient B → p A
public inductive Pred.Generate (p : Pred K I) : Pred K I where
  | of ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃A : RSys K I a⦄ : p A → p.Generate A
  | unit : p.Generate (unit K I)
  | sum ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ :
    p.Generate A → p.Generate B → p.Generate (A.sum B)
  | tens ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ :
    p.Generate A → p.Generate B → p.Generate (A.tens B)
  | dual ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃A : RSys K I a⦄ :
    p.Generate A → p.Generate A.dual
  | subquotient ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ :
    p.Generate B → A.Subquotient B → p.Generate A
namespace Pred
variable {X Y}
lemma tensorClosed_generate (p : Pred K I) : p.Generate.TensorClosed where
  unit := .unit
  sum := .sum
  tens := .tens
  dual := .dual
  subquotient := .subquotient
variable {p q : Pred K I}
lemma le_generate (p : Pred K I) : p ≤ p.Generate :=
  fun _ _ _ _ h => Generate.of h
lemma generate_le (h : p ≤ q) (hq : q.TensorClosed) : p.Generate ≤ q := by
  intro a _ _ X hX
  induction hX with
  | of hX => exact h _ _ _ _ hX
  | unit => exact hq.unit
  | sum _ _ ih jh => exact hq.sum ih jh
  | tens _ _ ih jh => exact hq.tens ih jh
  | dual _ ih => exact hq.dual ih
  | subquotient _ hsub ih => exact hq.subquotient ih hsub
lemma TensorClosed.eval (hp : p.TensorClosed) (hX : p X) (e : TensorExpr) :
    p (X.eval e) := by
  induction e with
  | x => exact hX
  | one => exact hp.unit
  | plus _ _ ih jh => exact hp.sum ih jh
  | tens _ _ ih jh => exact hp.tens ih jh
  | dual _ ih => exact hp.dual ih
lemma TensorClosed.generatedBy (hp : p.TensorClosed) (hY : p Y) (h : X.GeneratedBy Y) :
    p X := by
  obtain ⟨e, he⟩ := h
  exact hp.subquotient (hp.eval hY e) he
end Pred
public def jump (σ : GalC) : GL n ℂ :=
  X.P⁻¹ * twist σ X.P
public abbrev Gen (K : IntermediateField ℚ ℂ) (I : Type*) :=
  I ⊕ {σ : GalC // Fixes σ K}
public def gen : Gen K I → GL n ℂ :=
  Sum.elim X.T (fun σ => X.jump σ.val)
@[simp]
lemma gen_inl (i : I) : X.gen (.inl i) = X.T i := rfl
@[simp]
lemma gen_inr (σ : {σ : GalC // Fixes σ K}) : X.gen (.inr σ) = X.jump σ.val := rfl
public def «group» : Subgroup (GL n ℂ) :=
  zSubgroupClosureOver ℚ (Set.range X.gen)
public def torsor : Set (GL n ℂ) :=
  {q | X.P⁻¹ * q ∈ X.group}
public def Generic : Prop :=
  zClosureOver K {X.P} = X.torsor
lemma gen_mem_group (i : Gen K I) : X.gen i ∈ X.group :=
  subset_zSubgroupClosureOver ℚ _ (Set.mem_range_self i)
lemma T_mem_group (i : I) : X.T i ∈ X.group :=
  X.gen_mem_group (.inl i)
lemma jump_mem_group {σ : GalC} (hσ : Fixes σ K) : X.jump σ ∈ X.group :=
  X.gen_mem_group (.inr ⟨σ, hσ⟩)
lemma zClosed_group : ZClosed (SetLike.coe X.group) :=
  zClosed_zSubgroupClosureOver ..
lemma definedOver_group : DefinedOver ℚ (SetLike.coe X.group) :=
  definedOver_zSubgroupClosureOver ℚ _
lemma group_minimal {G : Subgroup (GL n ℂ)}
    (hG : ZClosed (SetLike.coe G)) (hQ : DefinedOver ℚ (SetLike.coe G))
    (h : ∀ i, X.gen i ∈ G) :
    X.group ≤ G :=
  zSubgroupClosureOver_minimal (Set.range_subset_iff.mpr h) hG hQ
lemma group_le {G : Subgroup (GL n ℂ)}
    (hG : ZClosed (SetLike.coe G)) (hQ : DefinedOver ℚ (SetLike.coe G))
    (hT : ∀ i, X.T i ∈ G) (hj : ∀ σ, Fixes σ K → X.jump σ ∈ G) :
    X.group ≤ G :=
  X.group_minimal hG hQ (Sum.rec hT (fun σ => hj σ.val σ.property))
public def genElt (i : Gen K I) : X.group :=
  ⟨X.gen i, X.gen_mem_group i⟩
@[simp]
lemma genElt_val (i : Gen K I) : (X.genElt i).val = X.gen i := rfl
lemma mem_torsor {q : GL n ℂ} : q ∈ X.torsor ↔ X.P⁻¹ * q ∈ X.group := Iff.rfl
lemma P_mem_torsor : X.P ∈ X.torsor := by
  rw [mem_torsor, inv_mul_cancel]
  exact X.group.one_mem
lemma P_mul_mem_torsor (g : GL n ℂ) : X.P * g ∈ X.torsor ↔ g ∈ X.group := by
  rw [mem_torsor, inv_mul_cancel_left]
lemma torsor_eq_image : X.torsor = (X.P * ·) '' SetLike.coe X.group := by
  ext q
  exact ⟨fun h => ⟨_, (X.mem_torsor.mp h), mul_inv_cancel_left ..⟩, by
    rintro ⟨_, hg, rfl⟩
    exact (X.P_mul_mem_torsor _).mpr hg⟩
end RSys
end OAI.NumberTheory.Transcendence.Groups
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RSys.RegularBlock ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
variable {ι : Type} [DecidableEq ι]
theorem Regular.matrix_blockDiagonal' {d e : ι → Type} {X : Type} [Preaffine X]
    {A : ∀ i, X → Matrix (d i) (e i) ℂ} (h : ∀ i, Regular (A i)) :
    Regular (fun x => blockDiagonal' fun i => A i x) := by
  apply regular_matrix
  rintro ⟨i,a⟩ ⟨j,b⟩
  rcases eq_or_ne i j with rfl | hne
  · simp only [blockDiagonal'_apply_eq]
    exact (h _).matrix_apply ..
  · simp_rw [blockDiagonal'_apply_ne _ _ _ hne]
    exact regular_const
variable {d : ι → Type} [Fintype ι] [∀ i, DecidableEq (d i)] [∀ i, Fintype (d i)]
theorem regular_glBlock :
    Regular (glBlock (d := d) (R := ℂ)) := by
  apply regular_units_iff.mpr
  simp only [glBlock_val, glBlock_inv_val]
  exact ⟨.matrix_blockDiagonal' fun i => (regular_apply i).units_val,
    .matrix_blockDiagonal' fun i => (regular_apply i).inv.units_val⟩
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Chain ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
section
variable {m n : ℕ → Type} [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
variable [DecidableEq (m 0)] [DecidableEq (n 0)]
variable {K L : Type}
export MumfordTate.L (msteps)
section
variable [Semiring K] (A : ∀ i, Matrix (m (i+1)) (m i) K)
theorem msteps_zero : msteps A 0 = 1 := rfl
theorem msteps_succ (i : ℕ) : msteps A (i+1) = A i * msteps A i := rfl
theorem msteps_add (a b : ℕ) [DecidableEq (m a)] :
    msteps A (a+b) =
      msteps (V:=fun i => m (a+i)) (fun i => A (a+i)) b * msteps A a := by
  induction b with
  | zero => simp [msteps_zero]
  | succ b ih =>
    change msteps A (a+b+1) = _
    rw [msteps_succ, msteps_succ, Matrix.mul_assoc, ih]
variable {A} {k : ℕ}
theorem msteps_congr {B : ∀ i, Matrix (m (i+1)) (m i) K}
    (h : ∀ i < k, A i = B i) :
    msteps A k = msteps B k := by
  induction k with
  | zero => simp [msteps_zero]
  | succ k ih =>
    rw [msteps_succ, msteps_succ, h _ (Nat.lt_succ_self _), ih (fun i hi => h i (by omega))]
theorem msteps_comm {B : ∀ i, Matrix (n (i+1)) (n i) K}
    (C : ∀ i, Matrix (n i) (m i) K)
    (h : ∀ i < k, C (i+1) * A i = B i * C i) :
    C k * msteps A k = msteps B k * C 0 := by
  induction k with
  | zero => simp [msteps_zero]
  | succ k ih =>
    rw [msteps_succ, msteps_succ, ← Matrix.mul_assoc, h _ (Nat.lt_succ_self _),
        Matrix.mul_assoc, ih (fun i hi => h i (by omega)), Matrix.mul_assoc]
end
section
open Finset
variable {A B : ∀ i, Matrix (m (i+1)) (m i) K} {a r : ℕ → ℝ} {k : ℕ}
theorem LowRank.msteps_sub_msteps [Field K]
    (h : ∀ i < k, LowRank (r i) (A i - B i)) :
    LowRank (∑ i ∈ range k, r i) (msteps A k - msteps B k) := by
  induction k with
  | zero => simp [msteps_zero, LowRank.zero]
  | succ k ih =>
    rw [msteps_succ, msteps_succ, sum_range_succ, add_comm _ (r k)]
    exact (h k (by omega)).mul_sub_mul (ih fun i hi => h i (by omega))
variable [NormedField K]
theorem MatSmall.msteps
    (h : ∀ i < k, MatSmall (a i) (A i)) :
    MatSmall (∑ i ∈ range k, (a i + log (Fintype.card (m i)))) (msteps A k) := by
  induction k with
  | zero => simp [msteps_zero, MatSmall.one]
  | succ k ih =>
    rw [msteps_succ, sum_range_succ]
    refine ((h k (by omega)).mul (ih fun i hi => h i (by omega))).mono ?_
    rw [add_comm (a k), add_assoc]
theorem Near.msteps {c : ℝ}
    (hc : 0 ≤ c)
    (h : ∀ i < k, Near (r i) (a i - c) (A i) (B i))
    (ha : ∀ i < k, MatSmall (a i) (A i)) :
    Near (∑ i ∈ range k, r i)
      ((∑ i ∈ range k, (a i + log (Fintype.card (m i)) + 2)) - c)
      (msteps A k) (msteps B k) := by
  induction k with
  | zero => simp [msteps_zero, Near.refl]
  | succ k ih =>
    specialize ih (fun i hi => h i (by omega)) (fun i hi => ha i (by omega))
    rw [msteps_succ, msteps_succ, sum_range_succ, sum_range_succ]
    have he := Nat.lt_succ_self k
    refine ((h k he).mul_precision ih (ha k he) ?_ hc).mono (add_comm ..).le ?_
    · refine (MatSmall.msteps (fun i hi => ha i (by omega))).mono ?_
      exact sum_le_sum (fun _ _ => le_add_of_nonneg_right (by norm_num))
    · rw [add_comm (a k)]; simp only [add_assoc, le_refl]
theorem msteps_small {a d : ℝ} (h : ∀ i < k, MatSmall a (A i))
    (hd : ∀ i < k, log (Fintype.card (m i)) ≤ d) :
    MatSmall (k * (a+d)) (msteps A k) := by
  refine (MatSmall.msteps h).mono ?_
  have hs : ∀ i ∈ range k, a + log (Fintype.card (m i)) ≤ a + d :=
    fun i hi => by gcongr; exact hd i (mem_range.mp hi)
  simpa only [sum_const, card_range, nsmul_eq_mul] using sum_le_sum hs
theorem msteps_near {a d r c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i < k, Near r (a-c) (A i) (B i))
    (ha : ∀ i < k, MatSmall a (A i))
    (hd : ∀ i < k, log (Fintype.card (m i)) ≤ d) :
    Near (k*r) (k * (a+d+2) - c) (msteps A k) (msteps B k) := by
  refine (Near.msteps hc h ha).mono (by simp) (sub_le_sub ?_ le_rfl)
  have hs : ∀ i ∈ range k, a + log (Fintype.card (m i)) + 2 ≤ a + d + 2 :=
    fun i hi => by gcongr; exact hd i (mem_range.mp hi)
  simpa only [sum_const, card_range, nsmul_eq_mul] using sum_le_sum hs
end
end
section list
variable {K : Type*}
variable {i j : Type*} [Fintype i] [DecidableEq i]
variable {l : List j} {A B : j → Matrix i i K} {a d r c : ℝ}
theorem LowRank.list_prod_sub [Field K]
    (h : ∀ x ∈ l, LowRank r (A x - B x)) :
    LowRank (l.length*r) ((l.map A).prod - (l.map B).prod) := by
  induction l with
  | nil => simp [LowRank.zero]
  | cons x l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact h.1.mul_sub_mul (ih h.2)
variable [NormedField K]
theorem MatSmall.list_prod (h : ∀ x ∈ l, MatSmall a (A x)) :
    MatSmall (l.length * (a + log (Fintype.card i))) (l.map A).prod := by
  induction l with
  | nil => simp [MatSmall.one]
  | cons x l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    refine (h.1.mul (ih h.2)).mono ?_
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm a, add_assoc]
theorem Near.list_prod (hc : 0 ≤ c)
    (h : ∀ x ∈ l, Near r (a-c) (A x) (B x)) (ha : ∀ x ∈ l, MatSmall a (A x)) :
    Near (l.length*r) (l.length * (a + log (Fintype.card i) + 2) - c)
      (l.map A).prod (l.map B).prod := by
  induction l with
  | nil => simp [Near.refl]
  | cons x l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h ha
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ r]
    refine (h.1.mul_precision (ih h.2 ha.2) ha.1 ?_ hc).mono le_rfl ?_
    · refine (MatSmall.list_prod ha.2).mono ?_
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num)) (Nat.cast_nonneg _)
    · rw [add_mul, one_mul, add_comm a]; simp only [add_assoc, le_refl]
end list
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Factor ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
variable {m n p q K : Type*} {A : Matrix m n K}
section basisMap
section
variable (K) [Zero K] [One K]
open Classical in
public def basisMap (f : n → m) : Matrix m n K := (1 : Matrix m m K).submatrix id f
theorem basisMap_apply [DecidableEq m] (f : n → m) (i j) :
    basisMap K f i j = if i = f j then 1 else 0 := by
  simp only [basisMap, submatrix_apply, one_apply, id_eq]
  congr
@[simp]
theorem basisMap_id [DecidableEq m] :
    basisMap K (id : m → m) = 1 := by
  ext; rw [basisMap_apply, one_apply]; rfl
theorem basisMap_transpose (e : m ≃ n) :
    (basisMap K e)ᵀ = basisMap K e.symm := by
  classical
  ext i j
  rw [transpose_apply, basisMap_apply, basisMap_apply]
  simp only [eq_comm (a := j), e.eq_symm_apply]
theorem basisMap_map {L : Type*} [Zero L] [One L]
    {F : Type*} [FunLike F K L] [ZeroHomClass F K L] [OneHomClass F K L]
    (f : n → m) (σ : F) :
    (basisMap K f).map σ = basisMap L f := by
  classical
  ext
  rw [map_apply, basisMap_apply, basisMap_apply, apply_ite σ, map_one, map_zero]
end
section
variable [Semiring K]
theorem mul_basisMap [Fintype n] (A : Matrix m n K) (f : p → n) :
    A * basisMap K f = A.submatrix id f := by
  classical
  ext
  simp [mul_apply, basisMap_apply]
theorem basisMap_transpose_mul [Fintype m] (f : p → m) (A : Matrix m n K) :
    (basisMap K f)ᵀ * A = A.submatrix f id := by
  classical
  ext
  simp [mul_apply, basisMap_apply]
theorem submatrix_eq [Fintype m] [Fintype n] (A : Matrix m n K) (f : p → m) (g : q → n) :
    A.submatrix f g = (basisMap K f)ᵀ * A * basisMap K g := by
  rw [mul_basisMap, basisMap_transpose_mul]; rfl
theorem basisMap_mul [Fintype m] (e : m ≃ p) (A : Matrix m n K) :
    basisMap K e * A = A.submatrix e.symm id := by
  simpa [basisMap_transpose] using basisMap_transpose_mul e.symm A
theorem basisMap_comp (K : Type*) [Semiring K] [Fintype n] (f : n → m) (g : p → n) :
    basisMap K (f ∘ g) = basisMap K f * basisMap K g := by
  rw [mul_basisMap]
  rfl
variable {f : m → p}
theorem basisMap_left_inv [Fintype p] [DecidableEq m] (hf : Function.Injective f) :
    (basisMap K f)ᵀ * basisMap K f = 1 := by
  classical
  rw [basisMap_transpose_mul]
  ext i j
  simp only [submatrix_apply, id_eq, basisMap_apply, one_apply, hf.eq_iff]
variable [Fintype m]
theorem basisMap_mul_apply (hf : Function.Injective f) (A : Matrix m n K) (i j) :
    (basisMap K f * A) (f i) j = A i j := by
  classical
  simp [mul_apply, basisMap_apply, hf.eq_iff]
theorem basisMap_mul_apply_of_notMem {i} (hi : i ∉ Set.range f)
    (A : Matrix m n K) (j) :
    (basisMap K f * A) i j = 0 := by
  classical
  rw [mul_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  rw [basisMap_apply, if_neg (fun e => hi ⟨k, e.symm⟩), zero_mul]
theorem mul_basisMap_transpose_apply (hf : Function.Injective f) (A : Matrix n m K) (i j) :
    (A * (basisMap K f)ᵀ) i (f j) = A i j := by
  classical
  simp [mul_apply, basisMap_apply, hf.eq_iff]
theorem mul_basisMap_transpose_apply_of_notMem {j} (hj : j ∉ Set.range f)
    (A : Matrix n m K) (i) :
    (A * (basisMap K f)ᵀ) i j = 0 := by
  classical
  rw [mul_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  rw [transpose_apply, basisMap_apply, if_neg (fun e => hj ⟨k, e.symm⟩), mul_zero]
theorem extend_mul_extend [Fintype p] (hf : Function.Injective f)
    (X : Matrix n m K) (Y : Matrix m q K) :
    X * (basisMap K f)ᵀ * (basisMap K f * Y) = X * Y := by
  classical
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Y, basisMap_left_inv hf, Matrix.one_mul]
end
section
variable [NormedField K] {a r : ℝ}
theorem basisMap_small (f : n → m) : MatSmall 0 (basisMap K f) := by
  classical
  intro i j; rw [basisMap_apply]; split <;> simp
theorem MatSmall.extend_rows [Fintype m] {f : m → p} (h : MatSmall a A)
    (hf : Function.Injective f) :
    MatSmall a (basisMap K f * A) := by
  intro i j
  by_cases hi : i ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hi
    rw [basisMap_mul_apply hf]; exact h i j
  · rw [basisMap_mul_apply_of_notMem hi, norm_zero]
    exact (Real.exp_pos _).le
theorem MatSmall.extend_cols [Fintype n] {f : n → p} (h : MatSmall a A)
    (hf : Function.Injective f) :
    MatSmall a (A * (basisMap K f)ᵀ) := by
  simpa only [transpose_mul, transpose_transpose] using (h.transpose.extend_rows hf).transpose
variable [Fintype n] {A' : Matrix m n K}
theorem Near.extend_rows [Fintype m] {f : m → p} (h : Near r a A A')
    (hf : Function.Injective f) :
    Near r a (basisMap K f * A) (basisMap K f * A') := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_left (basisMap K f), by
    simpa only [Matrix.mul_sub] using e.extend_rows hf⟩
theorem Near.extend_cols [Fintype p] {f : n → p} (h : Near r a A A')
    (hf : Function.Injective f) :
    Near r a (A * (basisMap K f)ᵀ) (A' * (basisMap K f)ᵀ) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_right (basisMap K f)ᵀ, by
    simpa only [Matrix.sub_mul] using e.extend_cols hf⟩
end
end basisMap
theorem range_le_iff_exists_mul [CommSemiring K] [Fintype n] [Fintype p]
    (A : Matrix m n K) (B : Matrix m p K) :
    A.mulVecLin.range ≤ B.mulVecLin.range ↔ ∃ X : Matrix p n K, B * X = A := by
  constructor
  · intro h
    rw [range_mulVecLin, Submodule.span_le, Set.range_subset_iff] at h
    change ∀ i, ∃ x, B *ᵥ x = A.col i at h
    choose x hx using h
    exact ⟨(Matrix.of x)ᵀ, Matrix.ext fun i j => congrFun (hx j) i⟩
  · rintro ⟨X, rfl⟩
    rw [mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
section rank
variable [Field K] [Fintype n] [Fintype p]
theorem exists_factor_cols (g : p → n) (h : A.rank ≤ (A.submatrix id g).rank) :
    ∃ Y : Matrix p n K, A.submatrix id g * Y = A := by
  rw [← range_le_iff_exists_mul]
  refine ge_of_eq (Submodule.eq_of_le_of_finrank_le ?_ h)
  exact (range_le_iff_exists_mul ..).mpr ⟨_, mul_basisMap A g⟩
section
variable [DecidableEq p]
theorem skeleton (hr : A.rank ≤ Fintype.card p) {f : p → m} {g : p → n}
    (h : (A.submatrix f g).det ≠ 0) :
    A.submatrix id g * (A.submatrix f g)⁻¹ * A.submatrix f id = A := by
  obtain ⟨Y, hY⟩ := exists_factor_cols g
    (hr.trans (le_rank_of_submatrix_det_ne_zero (f := f) (g := id) h))
  have e : A.submatrix f id = A.submatrix f g * Y :=
    congrArg (fun M => M.submatrix f id) hY.symm
  rw [e, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Y,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mul, hY]
variable [Fintype m]
theorem le_rank_iff_op (A : Matrix m n K) :
    Fintype.card p ≤ A.rank ↔
      ∃ L : Matrix p m K, ∃ R : Matrix n p K, L * A * R = 1 := by
  constructor
  · intro h
    obtain ⟨f, g, hfg⟩ := A.exists_submatrix_det_ne_zero h
    refine ⟨(A.submatrix f g)⁻¹ * (basisMap K f)ᵀ, basisMap K g, ?_⟩
    rw [Matrix.mul_assoc _ _ A, Matrix.mul_assoc, ← submatrix_eq]
    exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hfg)
  · rintro ⟨L, R, e⟩
    simpa only [e, rank_one] using ((L*A).rank_mul_le_left R).trans (L.rank_mul_le_right A)
end
variable [Fintype m]
theorem op_to_rank (A : Matrix m n K) :
    ∃ L : Matrix (Fin A.rank) m K, ∃ R : Matrix n (Fin A.rank) K, L * A * R = 1 :=
  (le_rank_iff_op A).mp (Fintype.card_fin _).le
theorem factor_rank (A : Matrix m n K) :
    ∃ X : Matrix m (Fin A.rank) K, ∃ Y : Matrix (Fin A.rank) n K, X * Y = A := by
  obtain ⟨f, g, h⟩ := (A.le_rank_iff_minor _).mp le_rfl
  exact ⟨_, _, skeleton (Fintype.card_fin _).ge h⟩
theorem rank_le_iff_factor (A : Matrix m n K) :
    A.rank ≤ Fintype.card p ↔
      ∃ X : Matrix m p K, ∃ Y : Matrix p n K, X * Y = A := by
  constructor
  · intro h
    obtain ⟨X, Y, e⟩ := factor_rank A
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin _).trans_le h)
    exact ⟨_, _, (extend_mul_extend f.injective X Y).trans e⟩
  · rintro ⟨X, Y, rfl⟩
    exact (X.rank_mul_le_left Y).trans X.rank_le_card_width
variable {r : ℝ}
omit [Fintype m] in
theorem LowRank.le_floor (h : LowRank r A) : A.rank ≤ ⌊r⌋₊ :=
  Nat.le_floor h
theorem LowRank.factor (h : LowRank r A) (hp : ⌊r⌋₊ ≤ Fintype.card p) :
    ∃ X : Matrix m p K, ∃ Y : Matrix p n K, X * Y = A :=
  (rank_le_iff_factor A).mp (h.le_floor.trans hp)
theorem LowRank.factor_fin (h : LowRank r A) :
    ∃ X : Matrix m (Fin ⌊r⌋₊) K, ∃ Y : Matrix (Fin ⌊r⌋₊) n K, X * Y = A :=
  h.factor (Fintype.card_fin _).ge
theorem LowRank.map (h : LowRank r A) {L : Type*} [Field L] (σ : K →+* L) :
    LowRank r (A.map σ) := by
  simpa only [LowRank, rank_map]
end rank
section minor
variable [Fintype p] [DecidableEq p]
theorem det_minor_update_col [Field K] {f : p → m} {g : p → n}
    (h : (A.submatrix f g).det ≠ 0) (j : p) (k : n) :
    (A.submatrix f (Function.update g j k)).det =
      ((A.submatrix f g)⁻¹ * A.submatrix f id) j k * (A.submatrix f g).det := by
  let M := A.submatrix f g
  let Y := M⁻¹ * A.submatrix f id
  have e : M * Y = A.submatrix f id := by
    unfold Y
    rw [← Matrix.mul_assoc, mul_nonsing_inv M (isUnit_iff_ne_zero.mpr h), Matrix.one_mul]
  refine Eq.trans ?_ (det_updateCol_sum M j (fun i => Y i k))
  congr 1
  ext x y
  rw [updateCol_apply]
  split
  next hy =>
    subst y
    rw [submatrix_apply, Function.update_self]
    simpa only [mul_apply, mul_comm, smul_eq_mul, submatrix_apply, id_eq] using
      (Matrix.ext_iff.mpr e x k).symm
  next hy =>
    rw [submatrix_apply, Function.update_of_ne hy]; rfl
variable [NormedField K]
public structure MaxMinor (A : Matrix m n K) (f : p → m) (g : p → n) : Prop where
  ne_zero : (A.submatrix f g).det ≠ 0
  le (u : p → m) (v : p → n) : ‖(A.submatrix u v).det‖ ≤ ‖(A.submatrix f g).det‖
variable {f : p → m} {g : p → n}
namespace MaxMinor
theorem transpose (h : MaxMinor A f g) : MaxMinor Aᵀ g f := by
  constructor
  · rw [← transpose_submatrix, det_transpose]
    exact h.ne_zero
  · intro v u
    rw [← transpose_submatrix, ← transpose_submatrix, det_transpose, det_transpose]
    exact h.le u v
theorem inj_rows (h : MaxMinor A f g) : Function.Injective f := by
  intro i j e
  by_contra ne
  exact h.ne_zero (det_zero_of_row_eq ne (by ext; simp only [submatrix_apply, e]))
theorem inj_cols (h : MaxMinor A f g) : Function.Injective g :=
  h.transpose.inj_rows
theorem small_right (h : MaxMinor A f g) :
    MatSmall 0 ((A.submatrix f g)⁻¹ * A.submatrix f id) := by
  intro j k
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h.ne_zero)
  rw [Real.exp_zero, one_mul, ← norm_mul, ← det_minor_update_col h.ne_zero j k]
  exact h.le ..
theorem small_left (h : MaxMinor A f g) :
    MatSmall 0 (A.submatrix id g * (A.submatrix f g)⁻¹) := by
  have := h.transpose.small_right.transpose
  rwa [transpose_mul, transpose_nonsing_inv, transpose_submatrix, transpose_submatrix,
       transpose_transpose] at this
end MaxMinor
theorem exists_maxMinor [Fintype m] [Fintype n] (hp : Fintype.card p ≤ A.rank) :
    ∃ f : p ↪ m, ∃ g : p ↪ n, MaxMinor A f g := by
  obtain ⟨u, v, h⟩ := A.exists_submatrix_det_ne_zero hp
  have : Nonempty ((p → m) × (p → n)) := ⟨(u, v)⟩
  obtain ⟨⟨f, g⟩, hfg⟩ := Finite.exists_max
    (fun t : (p → m) × (p → n) => ‖(A.submatrix t.1 t.2).det‖)
  have mm : MaxMinor A f g :=
    ⟨norm_pos_iff.mp ((norm_pos_iff.mpr h).trans_le (hfg (u, v))), fun a b => hfg (a, b)⟩
  exact ⟨⟨f, mm.inj_rows⟩, ⟨g, mm.inj_cols⟩, mm⟩
end minor
section
variable [NormedField K] [Fintype m] [Fintype n] [Fintype p] {a r : ℝ}
theorem exists_interpolation [DecidableEq p] (hp : Fintype.card p = A.rank) :
    ∃ g : p ↪ n, ∃ Y : Matrix p n K,
      A.submatrix id g * Y = A ∧ MatSmall 0 Y ∧ Y.submatrix id g = 1 := by
  obtain ⟨f, g, mm⟩ := exists_maxMinor hp.le
  refine ⟨g, _, ?_, mm.small_right, ?_⟩
  · rw [← Matrix.mul_assoc, skeleton hp.ge mm.ne_zero]
  · exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr mm.ne_zero)
theorem factor_small (hs : MatSmall a A) (hp : A.rank ≤ Fintype.card p) :
    ∃ X : Matrix m p K, ∃ Y : Matrix p n K,
      X * Y = A ∧ MatSmall a X ∧ MatSmall 0 Y := by
  obtain ⟨g, Y, e, hY, _⟩ := exists_interpolation (A := A) (Fintype.card_fin _)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin _).trans_le hp)
  exact ⟨_, _, (extend_mul_extend f.injective _ _).trans e,
    (hs.submatrix _ _).extend_cols f.injective, hY.extend_rows f.injective⟩
theorem LowRank.factor_small (h : LowRank r A) (hs : MatSmall a A)
    (hp : ⌊r⌋₊ ≤ Fintype.card p) :
    ∃ X : Matrix m p K, ∃ Y : Matrix p n K,
      X * Y = A ∧ MatSmall a X ∧ MatSmall 0 Y :=
  MatrixApprox.factor_small hs (h.le_floor.trans hp)
theorem LowRank.factor_small_fin (h : LowRank r A) (hs : MatSmall a A) :
    ∃ X : Matrix m (Fin ⌊r⌋₊) K, ∃ Y : Matrix (Fin ⌊r⌋₊) n K,
      X * Y = A ∧ MatSmall a X ∧ MatSmall 0 Y :=
  h.factor_small hs (Fintype.card_fin _).ge
end
section block
variable {ι : Type*} [DecidableEq ι]
variable {μ ν : ι → Type*} {M N : ∀ i, Matrix (μ i) (ν i) K}
variable {P Q : ι → Matrix m n K} {r : ι → ℝ} {a : ℝ}
theorem MatSmall.blockDiagonal' [NormedField K] (h : ∀ i, MatSmall a (M i)) :
    MatSmall a (blockDiagonal' M) := by
  rintro ⟨i, x⟩ ⟨j, y⟩
  by_cases e : i = j
  · subst j; rw [blockDiagonal'_apply_eq]
    exact h i x y
  · rw [blockDiagonal'_apply_ne _ _ _ e, norm_zero]
    exact (Real.exp_pos _).le
theorem MatSmall.blockDiagonal [NormedField K] (h : ∀ i, MatSmall a (P i)) :
    MatSmall a (blockDiagonal P) := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal]
  exact (MatSmall.blockDiagonal' h).submatrix _ _
variable [Fintype ι] [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)] [Fintype m] [Fintype n]
theorem rank_blockDiagonal' [Field K] (M : ∀ i, Matrix (μ i) (ν i) K) :
    (blockDiagonal' M).rank = ∑ i, (M i).rank := by
  calc
    _ = Fintype.card (Σ i, Fin (M i).rank) := ?_
    _ = _ := by simp only [Fintype.card_sigma, Fintype.card_fin]
  apply le_antisymm
  · choose X Y e using (fun i => factor_rank (M i))
    exact (rank_le_iff_factor _).mpr
      ⟨_, _, (blockDiagonal'_mul X Y).symm.trans (congrArg _ (funext e))⟩
  · choose L R e using (fun i => op_to_rank (M i))
    refine (le_rank_iff_op _).mpr ⟨blockDiagonal' L, blockDiagonal' R, ?_⟩
    rw [← blockDiagonal'_mul, ← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext e)
theorem rank_blockDiagonal [Field K] (P : ι → Matrix m n K) :
    (blockDiagonal P).rank = ∑ i, (P i).rank := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal, ← rank_blockDiagonal' P]
  exact rank_submatrix _
    ((Equiv.prodComm m ι).trans (Equiv.sigmaEquivProd ι m).symm)
    ((Equiv.prodComm n ι).trans (Equiv.sigmaEquivProd ι n).symm)
theorem LowRank.blockDiagonal' [Field K] (h : ∀ i, LowRank (r i) (M i)) :
    LowRank (∑ i, r i) (blockDiagonal' M) := by
  rw [LowRank, rank_blockDiagonal', Nat.cast_sum]
  exact Finset.sum_le_sum (fun i _ => h i)
theorem LowRank.blockDiagonal [Field K] (h : ∀ i, LowRank (r i) (P i)) :
    LowRank (∑ i, r i) (blockDiagonal P) := by
  rw [LowRank, rank_blockDiagonal, Nat.cast_sum]
  exact Finset.sum_le_sum (fun i _ => h i)
theorem Near.blockDiagonal' [NormedField K] (h : ∀ i, Near (r i) a (M i) (N i)) :
    Near (∑ i, r i) a (blockDiagonal' M) (blockDiagonal' N) := by
  unfold Near at h
  choose X hX e using h
  refine ⟨_, LowRank.blockDiagonal' hX, ?_⟩
  rw [← blockDiagonal'_sub, ← blockDiagonal'_sub]
  exact MatSmall.blockDiagonal' e
theorem Near.blockDiagonal [NormedField K] (h : ∀ i, Near (r i) a (P i) (Q i)) :
    Near (∑ i, r i) a (blockDiagonal P) (blockDiagonal Q) := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal, ← blockDiagonal'_submatrix_eq_blockDiagonal]
  exact (Near.blockDiagonal' h).submatrix _ _
end block
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Taylor ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix PowerSeries Metric Filter
open scoped Topology
open Real (exp log)
variable {R a : ℝ}
theorem taylor_error_one (hR : 2 ≤ R) {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (ball 0 R)) (hb : ∀ z ∈ sphere 0 R, ‖f z‖ ≤ exp a) (N : ℕ) :
    ‖f 1 - f 0 - ∑ k : Fin N, coeff (k.val + 1) (taylorSeries 0 f)‖ ≤
      exp (a - N * log R) := by
  have hR0 : 0 < R := by linarith
  have h : (1 : ℂ) ∈ ball 0 R := by simp; linarith
  have hs := hasSum_taylorSeries hf.differentiableOn h
  simp only [sub_zero, one_pow, mul_one] at hs
  have ht := (hasSum_nat_add_iff' (N + 1)).mpr hs
  rw [Finset.sum_range_succ', coeff_zero_eq_constantCoeff, constantCoeff_taylorSeries,
      ← Fin.sum_univ_eq_sum_range, add_comm _ (f 0), ← sub_sub] at ht
  have hg : HasSum (fun n => exp a / R^N / 2 * (1 / 2)^n) (exp (a - N * log R)) := by
    convert! (hasSum_geometric_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num)).mul_left
      (exp a / R^N / 2) using 1
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log hR0]
    ring
  refine ht.norm_le_of_bounded hg fun n =>
    (norm_coeff_taylorSeries_le hR0 hf hb _).trans ?_
  rw [pow_add, pow_succ, mul_comm (R^n), ← div_div, ← div_div, one_div, inv_pow,
      ← div_eq_mul_inv]
  gcongr
variable {m n q : Type*} [Fintype n] [Fintype q]
theorem lowRank_taylor {K : Type*} [Field K] [CharZero K]
    {F : Matrix m n K⟦X⟧}
    (G : Matrix m q K⟦X⟧) (H : Matrix q n K⟦X⟧)
    (h : ∀ i j, PowerSeries.derivative K (F i j) = (G * H) i j) (N : ℕ) :
    LowRank (Fintype.card q * (N : ℝ))
      (Matrix.of (fun i j => ∑ k : Fin N, coeff (k.val + 1) (F i j))) := by
  let A : Matrix m (q × Fin N) K := Matrix.of fun i l =>
    ∑ k : Fin N, coeff k.val (G i l.1 * X ^ l.2.val) / (k.val + 1 : K)
  let B : Matrix (q × Fin N) n K := Matrix.of fun l j => coeff l.2.val (H l.1 j)
  suffices A * B = Matrix.of (fun i j => ∑ k : Fin N, coeff (k.val + 1) (F i j)) by
    rw [← this]
    simpa using LowRank.mul A B
  ext i j
  simp only [A, B, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  rewrite [div_eq_iff (by exact_mod_cast Nat.succ_ne_zero k.val), ← coeff_derivative, h,
      Matrix.mul_apply, map_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => (coeff_mul_jet N k (G i a) (H a j)).symm
theorem near_of_deriv {F : ℂ → Matrix m n ℂ}
    (hR : 2 ≤ R) (hf : ∀ i j, DiffContOnCl ℂ (fun z => F z i j) (ball 0 R))
    (hb : ∀ z ∈ sphere 0 R, MatSmall a (F z))
    {G : ℂ → Matrix m q ℂ} {H : ℂ → Matrix q n ℂ}
    (hG : ∀ i j, AnalyticAt ℂ (fun z => G z i j) 0)
    (hH : ∀ i j, AnalyticAt ℂ (fun z => H z i j) 0)
    (hd : ∀ i j, deriv (fun z => F z i j) =ᶠ[𝓝 0] fun z => (G z * H z) i j) (N : ℕ) :
    Near (Fintype.card q * (N : ℝ)) (a - N * log R) (F 1) (F 0) := by
  refine ⟨_, lowRank_taylor
    (F := Matrix.of fun i j => taylorSeries 0 (fun z => F z i j))
    (Matrix.of fun i j => taylorSeries 0 (fun z => G z i j))
    (Matrix.of fun i j => taylorSeries 0 (fun z => H z i j)) ?_ N,
    fun i j => taylor_error_one hR (hf i j) (fun z hz => hb z hz i j) N⟩
  intro i j
  rw [Matrix.of_apply, ← taylorSeries_deriv, taylorSeries_congr (hd i j)]
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [taylorSeries_fun_sum (f := fun k z => G z i k * H z k j)
    (fun k _ => (hG i k).mul (hH k j))]
  exact Finset.sum_congr rfl fun k _ => taylorSeries_fun_mul (hG i k) (hH k j)
end OAI.NumberTheory.Transcendence.MatrixApprox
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

-- === MOD: OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Energy ===
section
section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks
section
open Finset Real
noncomputable section
public def fermionEnergy (s : Finset ℕ) : ℝ := ∑ i ∈ s, ((i : ℝ) + 1 / 2)
theorem fermionEnergy_nonneg (s : Finset ℕ) : 0 ≤ fermionEnergy s :=
  Finset.sum_nonneg (fun i _ ↦ by positivity)
theorem Fermion.weight_eq_twice_energy (s : State) : (weight s : ℝ) = 2 * fermionEnergy s := by
  simp only [weight, fermionEnergy, Nat.cast_sum, Finset.mul_sum, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one]
  exact Finset.sum_congr rfl fun i _ ↦ by ring
public def fermionStates (H : ℝ) : Finset (Finset ℕ) := Fermion.states ⌊2 * H⌋
@[simp] theorem mem_fermionStates {s : Finset ℕ} {H : ℝ} :
    s ∈ fermionStates H ↔ fermionEnergy s ≤ H := by
  rw [fermionStates, Fermion.mem_states, Int.le_floor, Int.cast_natCast,
    Fermion.weight_eq_twice_energy]
  constructor <;> intro h <;> linarith
theorem Fermion.states_eq_fermionStates (B : ℤ) : states B = fermionStates ((B : ℝ) / 2) := by
  rw [fermionStates, show 2 * ((B : ℝ) / 2) = B by ring, Int.floor_intCast]
public def fermionCount (H : ℝ) : ℕ := (fermionStates H).card
theorem fermionCount_pos {H : ℝ} (hH : 0 ≤ H) : 0 < fermionCount H :=
  Finset.card_pos.mpr ⟨∅, mem_fermionStates.mpr (by simpa [fermionEnergy] using hH)⟩
public def fermionLogPartition (a : ℝ) : ℝ :=
  ∑' i : ℕ, Real.log (1 + Real.exp (-a * ((i : ℝ) + 1 / 2)))
private theorem summable_modeWeight {a : ℝ} (ha : 0 < a) :
    Summable (fun i : ℕ ↦ Real.exp (-a * ((i : ℝ) + 1 / 2))) :=
  Real.summable_exp_nat_mul_of_ge (neg_lt_zero.mpr ha) (fun _ ↦ by linarith)
theorem summable_fermionWeight {a : ℝ} (ha : 0 < a) :
    Summable (fun s : Finset ℕ ↦ Real.exp (-a * fermionEnergy s)) := by
  simpa only [fermionEnergy, Finset.mul_sum, Real.exp_sum] using
    summable_finsetProd_of_summable_nonneg (fun i ↦ Real.exp_nonneg _) (summable_modeWeight ha)
theorem tsum_fermionWeight {a : ℝ} (ha : 0 < a) :
    ∑' s : Finset ℕ, Real.exp (-a * fermionEnergy s) = Real.exp (fermionLogPartition a) := by
  rw [fermionLogPartition, Real.rexp_tsum_eq_tprod (fun _ ↦ by positivity)
    (Real.summable_log_one_add_of_summable (summable_modeWeight ha)),
    tprod_one_add (summable_finsetProd_of_summable_nonneg (fun _ ↦ Real.exp_nonneg _)
      (summable_modeWeight ha))]
  simp only [fermionEnergy, Finset.mul_sum, Real.exp_sum]
theorem fermionCount_le_exp {a : ℝ} (ha : 0 < a) (H : ℝ) :
    (fermionCount H : ℝ) ≤ Real.exp (a * H + fermionLogPartition a) := by
  have hsum := (summable_fermionWeight ha).sum_le_tsum (fermionStates H)
    (fun s _ ↦ (Real.exp_pos _).le)
  rw [tsum_fermionWeight ha] at hsum
  have hmin : ∑ s ∈ fermionStates H, Real.exp (-a * H) ≤
      ∑ s ∈ fermionStates H, Real.exp (-a * fermionEnergy s) :=
    Finset.sum_le_sum fun s hs ↦ Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (mem_fermionStates.mp hs) (by linarith))
  have h := hmin.trans hsum
  simp only [Finset.sum_const, nsmul_eq_mul] at h
  rw [Real.exp_add]
  simpa [fermionCount, ← Real.exp_add, mul_assoc, mul_comm (Real.exp (a * H))] using
    mul_le_mul_of_nonneg_right h (Real.exp_pos (a * H)).le
end
end
section
open Filter Real
open scoped Topology
private theorem exists_tilt_near_one {s c : ℝ} (hc : c < 2 * s) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ c < s * q + s * q ^ 3 := by
  have ht : Tendsto (fun q : ℝ ↦ s * q + s * q ^ 3) (𝓝[<] 1) (𝓝 (2 * s)) := by
    have h : Continuous (fun q : ℝ ↦ s * q + s * q ^ 3) := by fun_prop
    simpa [two_mul] using h.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (1 : ℝ)) (s := Set.Iio 1))
  have hp : ∀ᶠ q : ℝ in 𝓝[<] 1, 0 < q := nhdsWithin_le_nhds (eventually_gt_nhds zero_lt_one)
  have hlt : ∀ᶠ q : ℝ in 𝓝[<] 1, q < 1 := self_mem_nhdsWithin
  exact (hp.and (hlt.and (ht.eventually (eventually_gt_nhds hc)))).exists
theorem tendsto_log_fermionCount_div_sqrt_of_partition {A : ℝ} (hA : 0 < A)
    (hF : ∀ k : ℝ, 0 < k → Tendsto (fun X : ℝ ↦ fermionLogPartition (k / X) / X)
      atTop (𝓝 (A / k)))
    (hlower : ∀ q : ℝ, 0 < q → q < 1 → ∀ᶠ X : ℝ in atTop,
      fermionLogPartition ((√A / q) / X) + (√A * q ^ 3) * X - log 2 ≤
        log (fermionCount (X ^ 2))) :
    Tendsto (fun H : ℝ ↦ log (fermionCount H) / √H) atTop (𝓝 (2 * √A)) := by
  have hs : 0 < √A := sqrt_pos.mpr hA
  have hsq := sq_sqrt hA.le
  have hX : ∀ᶠ X : ℝ in atTop, 0 < X := eventually_gt_atTop 0
  have hscaled : Tendsto (fun X : ℝ ↦ log (fermionCount (X ^ 2)) / X) atTop (𝓝 (2 * √A)) := by
    apply tendsto_order.mpr
    constructor
    · intro c hc
      obtain ⟨q, hq, hq1, hqc⟩ := exists_tilt_near_one hc
      have hquot : A / (√A / q) = √A * q := by field_simp; nlinarith
      have hzero : Tendsto (fun X : ℝ ↦ log 2 / X) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have ht := ((hF (√A / q) (div_pos hs hq)).add_const (√A * q ^ 3)).sub hzero
      rw [hquot, sub_zero] at ht
      filter_upwards [ht.eventually (eventually_gt_nhds hqc), hlower q hq hq1, hX] with X h₁ h₂ hpos
      apply lt_of_lt_of_le h₁
      calc
        fermionLogPartition ((√A / q) / X) / X + √A * q ^ 3 - log 2 / X =
            (fermionLogPartition ((√A / q) / X) + (√A * q ^ 3) * X - log 2) / X := by
              field_simp
        _ ≤ _ := div_le_div_of_nonneg_right h₂ hpos.le
    · intro c hc
      have ht := (hF (√A) hs).const_add (√A)
      have heq : √A + A / √A = 2 * √A := by field_simp; nlinarith
      rw [heq] at ht
      filter_upwards [ht.eventually (eventually_lt_nhds hc), hX] with X hbound hpos
      apply lt_of_le_of_lt _ hbound
      have hcount : 0 < (fermionCount (X ^ 2) : ℝ) := by
        exact_mod_cast fermionCount_pos (sq_nonneg X)
      have hlog := (log_le_log hcount (fermionCount_le_exp (div_pos hs hpos) (X ^ 2)))
      rw [log_exp] at hlog
      calc
        log (fermionCount (X ^ 2)) / X ≤
            ((√A / X) * X ^ 2 + fermionLogPartition (√A / X)) / X :=
              div_le_div_of_nonneg_right hlog hpos.le
        _ = √A + fermionLogPartition (√A / X) / X := by field_simp
  apply (hscaled.comp Real.tendsto_sqrt_atTop).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with H hH
  simp [Function.comp_apply, sq_sqrt hH]
theorem tendsto_logb_fermionCount_div_sqrt_of_log {L : ℝ}
    (h : Tendsto (fun H : ℝ ↦ log (fermionCount H) / √H) atTop (𝓝 L)) :
    Tendsto (fun H : ℝ ↦ logb 2 (fermionCount H) / √H) atTop (𝓝 (L / log 2)) := by
  simpa only [logb, div_right_comm (log _) (log 2)] using h.div_const (log 2)
end
section
noncomputable section
section
open MeasureTheory Real Set Filter Topology
public def fermionProfile (x : ℝ) : ℝ := log (1 + exp (-x))
public def fermionFreeEnergy : ℝ := ∫ x in Ioi (0 : ℝ), fermionProfile x
theorem fermionProfile_pos (x : ℝ) : 0 < fermionProfile x :=
  log_pos (by simpa using exp_pos (-x))
private theorem antitone_fermionProfile : Antitone fermionProfile := by
  intro x y hxy
  exact log_le_log (by positivity) (add_le_add_right (exp_le_exp.mpr (neg_le_neg hxy)) 1)
private theorem summable_profile_nat {a : ℝ} (ha : 0 < a) :
    Summable (fun i : ℕ ↦ fermionProfile (a * i)) := by
  simpa only [fermionProfile, neg_mul] using Real.summable_log_one_add_of_summable
    (Real.summable_exp_nat_mul_of_ge (neg_lt_zero.mpr ha) (fun i : ℕ ↦ le_refl (i : ℝ)))
private theorem integrable_profile_scaled {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ fermionProfile (a * x)) (Ioi 0) :=
  (antitone_fermionProfile.comp_monotone (fun _ _ h ↦ mul_le_mul_of_nonneg_left h ha.le)).antitoneOn (Ici 0)
    |>.integrableOn_Ioi_zero_of_summable (summable_profile_nat ha) (fun x _ ↦ (fermionProfile_pos (a * x)).le)
theorem fermionFreeEnergy_pos : 0 < fermionFreeEnergy := by
  have hi : IntegrableOn fermionProfile (Ioi 0) := by
    simpa using integrable_profile_scaled zero_lt_one
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun x ↦ (fermionProfile_pos x).le) hi).mpr
  have hs : Function.support fermionProfile = univ :=
    Set.eq_univ_of_forall fun x ↦ (fermionProfile_pos x).ne'
  rw [hs, univ_inter]
  exact isOpen_Ioi.measure_pos volume nonempty_Ioi
theorem fermionLogPartition_integral_bounds {a : ℝ} (ha : 0 < a) :
    fermionFreeEnergy - a * fermionProfile 0 ≤ a * fermionLogPartition a ∧
    a * fermionLogPartition a ≤ fermionFreeEnergy + a * fermionProfile 0 := by
  let F (x : ℝ) := fermionProfile (a * x)
  have anti : Antitone F := antitone_fermionProfile.comp_monotone
    (fun _ _ h ↦ mul_le_mul_of_nonneg_left h ha.le)
  have nonneg (x : ℝ) : 0 ≤ F x := (fermionProfile_pos _).le
  have hs : Summable (fun i : ℕ ↦ F i) := summable_profile_nat ha
  have hm : Summable (fun i : ℕ ↦ F (i + 1 / 2)) :=
    hs.of_nonneg_of_le (fun i ↦ nonneg _) (fun i ↦ anti (by linarith))
  have hl : ∑' i : ℕ, F (i + 1 / 2) ≤ ∑' i : ℕ, F i :=
    hm.tsum_le_tsum (fun i ↦ anti (by linarith)) hs
  have hr : ∑' i : ℕ, F (i + 1 : ℕ) ≤ ∑' i : ℕ, F (i + 1 / 2) :=
    (summable_nat_add_iff 1 |>.mpr hs).tsum_le_tsum (fun i ↦ anti (by push_cast; linarith)) hm
  have h₁ := (anti.antitoneOn (Ici 0)).tsum_le_integral (integrable_profile_scaled ha) (fun x _ ↦ nonneg x)
  have h₂ := (anti.antitoneOn (Ici 0)).integral_le_tsum hs (fun x _ ↦ nonneg x)
  have heq := hs.tsum_eq_zero_add
  have hi : a * (∫ x in Ioi 0, F x) = fermionFreeEnergy := by
    unfold F
    rw [integral_comp_mul_left_Ioi fermionProfile _ ha, smul_eq_mul, mul_inv_cancel_left₀ ha.ne', mul_zero]
    rfl
  have hmEq : (∑' i : ℕ, F (i + 1 / 2)) = fermionLogPartition a := by
    simp only [F, fermionProfile, fermionLogPartition, neg_mul]
  have hF : F 0 = fermionProfile 0 := by simp [F]
  rw [← hmEq, ← hi, ← hF]
  constructor
  · rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ ha.le
    change (∑' i : ℕ, F (i : ℝ)) = F (0 : ℕ) + ∑' i : ℕ, F (i + 1 : ℕ) at heq
    norm_cast at heq
    linarith
  · rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ ha.le
    linarith
theorem tendsto_fermionFreeEnergy :
    Tendsto (fun a : ℝ ↦ a * fermionLogPartition a) (𝓝[>] 0) (𝓝 fermionFreeEnergy) := by
  have h0 : Tendsto (fun a : ℝ ↦ a * fermionProfile 0) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).mul_const
      (fermionProfile 0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using h0.const_sub fermionFreeEnergy) (by simpa using h0.const_add fermionFreeEnergy)
  · filter_upwards [self_mem_nhdsWithin] with a ha using (fermionLogPartition_integral_bounds ha).1
  · filter_upwards [self_mem_nhdsWithin] with a ha using (fermionLogPartition_integral_bounds ha).2
end
end
end
section
open Filter Real
open scoped Topology
theorem eventually_exp_le_exp_div_of_rate {F G : ℝ → ℝ} {c : ℝ} (hc : c < 0)
    (h : Tendsto (fun X ↦ (F X - G X) / X) atTop (𝓝 c)) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ X in atTop, exp (F X) ≤ exp (G X) / d := by
  have hz : Tendsto (fun X : ℝ ↦ -log d / X) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (-log d)
  filter_upwards [h.eventually_lt hz hc, eventually_gt_atTop (0 : ℝ)] with X hX hpos
  have hsub := (div_lt_div_iff_of_pos_right hpos).mp hX
  rw [← exp_log hd, ← exp_sub]
  exact exp_le_exp.mpr (by linarith)
private theorem eventually_fermion_tilt {A k t w : ℝ} (hk : 0 < k) (ht : 0 < t)
    (hF : ∀ k : ℝ, 0 < k →
      Tendsto (fun X : ℝ ↦ fermionLogPartition (k / X) / X) atTop (𝓝 (A / k)))
    (hgap : (t - k) * w + A / t - A / k < 0) :
    ∀ᶠ X : ℝ in atTop, exp ((t / X - k / X) * (w * X ^ 2) + fermionLogPartition (t / X)) ≤
      exp (fermionLogPartition (k / X)) / 4 := by
  apply eventually_exp_le_exp_div_of_rate hgap _ (by norm_num)
  refine (((hF t ht).const_add ((t - k) * w)).sub (hF k hk)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
  field_simp
theorem eventually_fermion_tilt_tails {A q : ℝ} (hA : 0 < A)
    (hF : ∀ k : ℝ, 0 < k →
      Tendsto (fun X : ℝ ↦ fermionLogPartition (k / X) / X) atTop (𝓝 (A / k)))
    (hq : 0 < q) (hq1 : q < 1) :
    let k := sqrt A / q
    let a := q * k
    let b := k / q
    ∀ᶠ X : ℝ in atTop, 0 < X ∧
      exp ((b / X - k / X) * (q ^ 4 * X ^ 2) + fermionLogPartition (b / X)) ≤
        exp (fermionLogPartition (k / X)) / 4 ∧
      exp ((a / X - k / X) * X ^ 2 + fermionLogPartition (a / X)) ≤
        exp (fermionLogPartition (k / X)) / 4 := by
  dsimp only
  let k := sqrt A / q
  have hk : 0 < k := div_pos (sqrt_pos.mpr hA) hq
  have hAk : A = (q * k) ^ 2 := by
    rw [show q * k = sqrt A by dsimp [k]; field_simp, sq_sqrt hA.le]
  have gap₁ : (k / q - k) * q ^ 4 + A / (k / q) - A / k < 0 := by
    rw [show (k / q - k) * q ^ 4 + A / (k / q) - A / k = -(1 - q) ^ 2 * k * q ^ 2 by
      rw [hAk]; field_simp; ring]
    have hp : 0 < (1 - q) ^ 2 * k * q ^ 2 := by positivity
    linarith
  have gap₂ : (q * k - k) * 1 + A / (q * k) - A / k < 0 := by
    rw [show (q * k - k) * 1 + A / (q * k) - A / k = -(1 - q) ^ 2 * k by
      rw [hAk]; field_simp; ring]
    have hp : 0 < (1 - q) ^ 2 * k := by positivity
    linarith
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_fermion_tilt hk (div_pos hk hq) hF gap₁,
    eventually_fermion_tilt hk (mul_pos hq hk) hF gap₂] with X hX h₁ h₂
  exact ⟨hX, h₁, by simpa only [one_mul] using h₂⟩
end
section
open Real
theorem fermionPartition_le_window {a w b : ℝ} (ha : 0 < a) (haw : a < w) (hwb : w < b)
    (L H : ℝ) : exp (fermionLogPartition w) ≤
    exp ((b - w) * L + fermionLogPartition b) + fermionCount H * exp (-w * L) +
      exp ((a - w) * H + fermionLogPartition a) := by
  classical
  let mid (s : Finset ℕ) := if s ∈ fermionStates H then exp (-w * L) else 0
  have hm : HasSum mid ((fermionCount H : ℝ) * exp (-w * L)) := by
    have h := hasSum_sum_of_ne_finset_zero (L := .unconditional _) (s := fermionStates H) (f := mid)
      (fun s hs ↦ by simp only [mid, hs, ↓reduceIte])
    have hh : ∑ s ∈ fermionStates H, mid s = (fermionCount H : ℝ) * exp (-w * L) := calc
      _ = ∑ _s ∈ fermionStates H, exp (-w * L) :=
        Finset.sum_congr rfl (fun s hs ↦ by simp only [mid, hs, ↓reduceIte])
      _ = _ := by simp [fermionCount]
    exact hh ▸ h
  have hw (c : ℝ) (hc : 0 < c) : HasSum (fun s : Finset ℕ ↦ exp (-c * fermionEnergy s))
      (exp (fermionLogPartition c)) := tsum_fermionWeight hc ▸ (summable_fermionWeight hc).hasSum
  have hb := ((hw b (ha.trans (haw.trans hwb))).mul_left (exp ((b - w) * L)))
  have hr := ((hw a ha).mul_left (exp ((a - w) * H)))
  rw [exp_add, exp_add]
  apply hasSum_le _ (hw w (ha.trans haw)) ((hb.add hm).add hr)
  intro s
  have hmid : 0 ≤ mid s := by simp only [mid]; split <;> positivity
  have hlow : 0 ≤ exp ((b - w) * L) * exp (-b * fermionEnergy s) := by positivity
  have hhigh : 0 ≤ exp ((a - w) * H) * exp (-a * fermionEnergy s) := by positivity
  rcases le_total (fermionEnergy s) L with h | h
  · have he : -w * fermionEnergy s ≤ (b - w) * L + -b * fermionEnergy s := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hwb.le) (sub_nonneg.mpr h)]
    have hh := Real.exp_le_exp.mpr he
    rw [exp_add] at hh
    linarith
  by_cases hs : fermionEnergy s ≤ H
  · have hle : exp (-w * fermionEnergy s) ≤ mid s := by
      simp only [mid, mem_fermionStates.mpr hs, ↓reduceIte]
      exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (by linarith))
    linarith
  · have he : -w * fermionEnergy s ≤ (a - w) * H + -a * fermionEnergy s := by
      nlinarith [mul_nonneg (sub_nonneg.mpr haw.le) (sub_nonneg.mpr (le_of_not_ge hs))]
    have hh := Real.exp_le_exp.mpr he
    rw [exp_add] at hh
    linarith
end
section
open Filter Real
open scoped Topology
private theorem tendsto_fermionLogPartition_scaled (k : ℝ) (hk : 0 < k) :
    Tendsto (fun X : ℝ ↦ fermionLogPartition (k / X) / X) atTop (𝓝 (fermionFreeEnergy / k)) := by
  have ht : Tendsto (fun X : ℝ ↦ k / X) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.const_div_atTop k, (eventually_gt_atTop (0 : ℝ)).mono
      (fun _ hx ↦ div_pos hk hx)⟩
  refine ((tendsto_fermionFreeEnergy.comp ht).div_const k).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hx
  dsimp only [Function.comp_apply]
  field_simp
private theorem eventually_fermionCount_sqrt_lower (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    ∀ᶠ X : ℝ in atTop, fermionLogPartition ((√fermionFreeEnergy / q) / X) +
      (√fermionFreeEnergy * q ^ 3) * X - log 2 ≤ log (fermionCount (X ^ 2)) := by
  let k := √fermionFreeEnergy / q
  let a := q * k
  let b := k / q
  have hk : 0 < k := div_pos (sqrt_pos.mpr fermionFreeEnergy_pos) hq
  have ha : 0 < a := mul_pos hq hk
  have haw : a < k := by dsimp [a]; nlinarith [mul_pos (sub_pos.mpr hq1) hk]
  have hwb : k < b := (lt_div_iff₀ hq).mpr (by simpa [mul_comm] using haw)
  filter_upwards [eventually_fermion_tilt_tails fermionFreeEnergy_pos
    tendsto_fermionLogPartition_scaled hq hq1] with X ⟨hX, hlow, hhigh⟩
  have hwindow := fermionPartition_le_window (div_pos ha hX)
    ((div_lt_div_iff_of_pos_right hX).mpr haw) ((div_lt_div_iff_of_pos_right hX).mpr hwb)
    (q ^ 4 * X ^ 2) (X ^ 2)
  have half : exp (fermionLogPartition (k / X)) / 2 ≤
      (fermionCount (X ^ 2) : ℝ) * exp (-(k / X) * (q ^ 4 * X ^ 2)) := by
    linarith only [hwindow, hlow, hhigh]
  have key : -(k / X) * (q ^ 4 * X ^ 2) = -((√fermionFreeEnergy * q ^ 3) * X) := by
    dsimp [k]
    field_simp
  rw [key, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)] at half
  rw [le_log_iff_exp_le (by exact_mod_cast fermionCount_pos (sq_nonneg X)), exp_sub, exp_add,
    exp_log (by norm_num : (0 : ℝ) < 2)]
  linarith only [half]
theorem tendsto_log_fermionCount_div_sqrt :
    Tendsto (fun H : ℝ ↦ log (fermionCount H) / √H) atTop (𝓝 (2 * √fermionFreeEnergy)) :=
  tendsto_log_fermionCount_div_sqrt_of_partition fermionFreeEnergy_pos
    tendsto_fermionLogPartition_scaled eventually_fermionCount_sqrt_lower
theorem tendsto_logb_fermionCount_div_sqrt :
    Tendsto (fun H : ℝ ↦ logb 2 (fermionCount H) / √H) atTop
      (𝓝 (2 * √fermionFreeEnergy / log 2)) :=
  tendsto_logb_fermionCount_div_sqrt_of_log tendsto_log_fermionCount_div_sqrt
end
section
namespace Fermion
open Filter Real
open scoped Topology
theorem tendsto_label_log_of_states {H : ℕ → ℕ} {t : ℝ} (ht : 0 < t)
    (h : Tendsto (fun n : ℕ ↦ logb 2 ((states (H n)).card) / n) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ ↦ logb 2 (Fintype.card (Label (H n))) / n) atTop (𝓝 t) := by
  have hcount : ∀ᶠ n : ℕ in atTop, 2 ≤ (states (H n)).card := by
    filter_upwards [h.eventually (eventually_gt_nhds ht)] with n hn
    by_contra! hsmall
    interval_cases (states (H n)).card <;> simp at hn
  have hbounds : ∀ᶠ n : ℕ in atTop,
      logb 2 (states (H n)).card - 1 ≤ logb 2 (Fintype.card (Label (H n))) ∧
      logb 2 (Fintype.card (Label (H n))) ≤ logb 2 (states (H n)).card := by
    filter_upwards [hcount] with n hn
    rw [card_label]
    have hc : (2 : ℝ) ≤ (states (H n)).card := by exact_mod_cast hn
    have hp : (0 : ℝ) < (states (H n)).card - 1 := by linarith
    rw [Nat.cast_sub (by omega : 1 ≤ (states (H n)).card), Nat.cast_one]
    constructor
    · have hhalf := logb_le_logb_of_le (b := (2 : ℝ)) (by norm_num)
          (show 0 < ((states (H n)).card : ℝ) / 2 by positivity)
          (show ((states (H n)).card : ℝ) / 2 ≤ (states (H n)).card - 1 by linarith)
      simpa [logb_div (show ((states (H n)).card : ℝ) ≠ 0 by positivity) (by norm_num : (2 : ℝ) ≠ 0),
        logb_self_eq_one] using hhalf
    · exact logb_le_logb_of_le (by norm_num) hp (by linarith)
  have hlow := h.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  rw [sub_zero] at hlow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow h
  · filter_upwards [hbounds] with n hn
    simpa only [sub_div] using div_le_div_of_nonneg_right hn.1 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  · filter_upwards [hbounds] with n hn
    exact div_le_div_of_nonneg_right hn.2 (Nat.cast_nonneg n)
theorem tendsto_logb_cube_overhead {H : ℕ → ℕ} {q : ℝ} (hq : 0 ≤ q)
    (hH : ∀ n : ℕ, (H n : ℝ) ≤ q * (n : ℝ) ^ 2) :
    Tendsto (fun n : ℕ ↦ logb 2 ((H n + 1 : ℕ) ^ 3) / n) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ logb 2 (n : ℝ) / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
  have hup := (tendsto_const_div_atTop_nhds_zero_nat (logb 2 (q + 1))).add (hlog.const_mul 2)
  have hupper := hup.const_mul 3
  simp only [mul_zero, add_zero] at hupper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · exact Filter.Eventually.of_forall fun n ↦ div_nonneg
      (logb_nonneg (by norm_num) (by exact_mod_cast (Nat.one_le_pow 3 _ (by omega) : 1 ≤ (H n + 1) ^ 3)))
      (Nat.cast_nonneg n)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hq' : 0 < q + 1 := by linarith
    have hm := logb_le_logb_of_le (b := (2 : ℝ)) (by norm_num)
      (show 0 < (H n : ℝ) + 1 by positivity)
      (show (H n : ℝ) + 1 ≤ (q + 1) * (n : ℝ) ^ 2 by nlinarith [hH n])
    rw [logb_mul hq'.ne' (by positivity), logb_pow] at hm
    push_cast
    rw [logb_pow]
    push_cast at hm ⊢
    have hh := div_le_div_of_nonneg_right hm (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    simpa only [add_div, mul_div_assoc] using
      mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 3)
end Fermion
end
section
noncomputable section
namespace Fermion
open Filter Real
open scoped Topology
private abbrev countCoefficient : ℝ := 2 * √fermionFreeEnergy / log 2
private theorem countCoefficient_pos : 0 < countCoefficient :=
  div_pos (mul_pos (by norm_num) (sqrt_pos.mpr fermionFreeEnergy_pos)) (log_pos (by norm_num))
private theorem tendsto_natCast_sq :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop atTop :=
  (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
private theorem tendsto_floor_scaled (a : ℝ) :
    Tendsto (fun n : ℕ ↦ (⌊a * (n : ℝ) ^ 2⌋ : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 a) := by
  have he : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_sq
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub he)
    (tendsto_const_nhds (x := a))
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n : ℝ) ^ 2 := by positivity
    rw [le_div_iff₀ hn', sub_mul, inv_mul_cancel₀ hn'.ne']
    linarith [Int.lt_floor_add_one (a * (n : ℝ)^2)]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_le_iff₀ (by positivity)).mpr (Int.floor_le _)
private theorem tendsto_states_log {B : ℕ → ℤ} {w : ℝ} (hw : 0 < w)
    (hB : Tendsto (fun n : ℕ ↦ (B n : ℝ) / 2 / (n : ℝ)^2) atTop
      (𝓝 (w / countCoefficient ^ 2))) :
    Tendsto (fun n : ℕ ↦ logb 2 ((states (B n)).card) / n) atTop (𝓝 (√w)) := by
  have hc := countCoefficient_pos
  let X (n : ℕ) : ℝ := (B n : ℝ) / 2
  have hp : 0 < w / countCoefficient ^ 2 := by positivity
  have hX : Tendsto X atTop atTop := by
    refine (hB.pos_mul_atTop hp tendsto_natCast_sq).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ (by positivity)
  have hs : Tendsto (fun n : ℕ ↦ √(X n) / n) atTop (𝓝 (√w / countCoefficient)) := by
    simpa only [Real.sqrt_div (show 0 ≤ w from hw.le), Real.sqrt_sq hc.le,
      Real.sqrt_div' _ (sq_nonneg (_ : ℝ)), Real.sqrt_sq (Nat.cast_nonneg _)] using hB.sqrt
  have ha := (tendsto_logb_fermionCount_div_sqrt.comp hX).mul hs
  change Tendsto _ _ (𝓝 (countCoefficient * (√w / countCoefficient))) at ha
  rw [show countCoefficient * (√w / countCoefficient) = √w by rw [mul_comm, div_mul_cancel₀ _ hc.ne']] at ha
  refine ha.congr' ?_
  filter_upwards [hX.eventually_gt_atTop 0] with n hn
  change logb 2 (fermionCount (X n)) / √(X n) * (√(X n) / n) = _
  rw [states_eq_fermionStates]
  unfold fermionCount
  field_simp [ne_of_gt (sqrt_pos.mpr hn)]
  rfl
private def scaledCutoff (x : ℝ) (n : ℕ) : ℕ :=
  ⌊(2 * x ^ 2 / countCoefficient ^ 2) * (n : ℝ) ^ 2⌋₊
private def scaledShift (δ : ℝ) (n : ℕ) : ℤ :=
  ⌊(δ / countCoefficient ^ 2) * (n : ℝ) ^ 2⌋
private theorem scaledCutoff_le (x : ℝ) (n : ℕ) :
    (scaledCutoff x n : ℝ) ≤ (2 * x ^ 2 / countCoefficient ^ 2) * (n : ℝ)^2 :=
  Nat.floor_le (by positivity)
private theorem tendsto_scaledCutoff (x : ℝ) :
    Tendsto (fun n : ℕ ↦ (scaledCutoff x n : ℝ) / 2 / (n : ℝ)^2) atTop
      (𝓝 (x ^ 2 / countCoefficient ^ 2)) := by
  have h := ((tendsto_nat_floor_mul_div_atTop
    (show 0 ≤ 2 * x ^ 2 / countCoefficient ^ 2 by positivity)).comp tendsto_natCast_sq).div_const 2
  convert h using 1
  · funext n
    dsimp [scaledCutoff]
    ring
  · congr 1
    ring
private theorem tendsto_scaledShift (δ : ℝ) :
    Tendsto (fun n : ℕ ↦ (scaledShift δ n : ℝ) / (n : ℝ)^2) atTop
      (𝓝 (δ / countCoefficient ^ 2)) :=
  tendsto_floor_scaled _
private theorem tendsto_shifted_cutoffs (t u δ : ℝ) :
    Tendsto (fun n : ℕ ↦ (((scaledCutoff u n : ℤ) + scaledCutoff t n +
      2 * scaledShift δ n : ℤ) : ℝ) / 2 / (n : ℝ)^2) atTop
        (𝓝 ((t^2 + u^2 + δ) / countCoefficient ^ 2)) ∧
    Tendsto (fun n : ℕ ↦ (((scaledCutoff u n : ℤ) + scaledCutoff t n -
      2 * scaledShift δ n : ℤ) : ℝ) / 2 / (n : ℝ)^2) atTop
        (𝓝 ((t^2 + u^2 - δ) / countCoefficient ^ 2)) := by
  have h := (tendsto_scaledCutoff t).add (tendsto_scaledCutoff u)
  constructor
  · convert h.add (tendsto_scaledShift δ) using 1
    · funext n
      push_cast
      ring
    · congr 1
      ring
  · convert h.sub (tendsto_scaledShift δ) using 1
    · funext n
      push_cast
      ring
    · congr 1
      ring
private theorem eventually_dim_pos {D : ℕ → ℕ} {l : ℝ} (hl : 0 < l)
    (h : Tendsto (fun n : ℕ ↦ logb 2 (D n) / n) atTop (𝓝 l)) :
    ∀ᶠ n in atTop, 0 < D n := by
  filter_upwards [h.eventually_const_lt hl] with n hn
  by_contra! h
  simp [Nat.eq_zero_of_le_zero h] at hn
private theorem tendsto_logb_product {D Q : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (hD : Tendsto (fun n : ℕ ↦ logb 2 (D n) / n) atTop (𝓝 w))
    (hQ : Tendsto (fun n : ℕ ↦ logb 2 (Q n) / n) atTop (𝓝 0)) (hq : ∀ n, 0 < Q n) :
    Tendsto (fun n : ℕ ↦ logb 2 (Q n * D n : ℕ) / n) atTop (𝓝 w) := by
  refine (by simpa using hQ.add hD : Tendsto _ _ (𝓝 w)).congr' ?_
  filter_upwards [eventually_dim_pos hw hD] with n hn
  simp only [Nat.cast_mul, logb_mul (b := 2) (x := (Q n : ℝ)) (y := (D n : ℝ))
    (by exact_mod_cast (hq n).ne') (by exact_mod_cast hn.ne'), add_div]
theorem exists_scaled_dimensions (t u δ : ℝ) (ht : 0 < t) (hu : 0 < u)
    (hlo : -(t^2 + u^2) < δ) (hhi : δ < t^2 + u^2) :
    ∃ (H E : ℕ → ℕ) (s : ℕ → ℤ),
      (∀ᶠ n in atTop, 0 < Fintype.card (Label (H n)) ∧ 0 < (states (E n)).card) ∧
      Tendsto (fun n : ℕ ↦ logb 2 (Fintype.card (Label (H n))) / n) atTop (𝓝 t) ∧
      Tendsto (fun n : ℕ ↦ logb 2 ((states (E n)).card) / n) atTop (𝓝 u) ∧
      Tendsto (fun n : ℕ ↦ logb 2 (((H n+1)^3 * (states ((E n : ℤ) + H n + 2*s n)).card : ℕ)) / n)
        atTop (𝓝 (√(t^2 + u^2 + δ))) ∧
      Tendsto (fun n : ℕ ↦ logb 2 (((H n+1)^3 * (states ((E n : ℤ) + H n - 2*s n)).card : ℕ)) / n)
        atTop (𝓝 (√(t^2 + u^2 - δ))) := by
  let H := scaledCutoff t
  let E := scaledCutoff u
  let s := scaledShift δ
  have hstate (x : ℝ) (hx : 0 < x) :
      Tendsto (fun n : ℕ ↦ logb 2 ((states (scaledCutoff x n)).card) / n) atTop (𝓝 x) := by
    have hx' := @tendsto_states_log (fun n ↦ (scaledCutoff x n : ℤ)) (x^2) (by positivity)
      (by simpa only [Int.cast_natCast] using tendsto_scaledCutoff x)
    simpa only [sqrt_sq hx.le] using hx'
  have hlabel := tendsto_label_log_of_states ht (hstate t ht)
  have htag := tendsto_logb_cube_overhead (by positivity : 0 ≤ 2 * t^2 / countCoefficient^2)
    (scaledCutoff_le t)
  obtain ⟨hp, hm⟩ := tendsto_shifted_cutoffs t u δ
  refine ⟨H, E, s, (eventually_dim_pos ht hlabel).and (eventually_dim_pos hu (hstate u hu)),
    hlabel, hstate u hu, ?_, ?_⟩
  · exact tendsto_logb_product (sqrt_pos.mpr (by linarith)) (tendsto_states_log (by linarith) hp)
      (by simpa only [H, Nat.cast_pow] using htag) (fun _ ↦ by positivity)
  · exact tendsto_logb_product (sqrt_pos.mpr (by linarith)) (tendsto_states_log (by linarith) hm)
      (by simpa only [H, Nat.cast_pow] using htag) (fun _ ↦ by positivity)
end Fermion
end
end
end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Wick ===
section
section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks
section
namespace Fermion
open scoped BigOperators
variable {α k E : Type*} [CommRing k] [Ring E] [Algebra k E]
public def normal (k : Type*) [CommRing k] [Algebra k E] (C A : α → E) : List α → E
  | [] => 1
  | f :: r => C f * normal k C A r + (-1 : k) ^ r.length • (normal k C A r * A f)
private def contractions (C A : α → E) (κ : α → α → k) (x : α) (r : List α) : E :=
  ∑ j : Fin r.length, ((-1 : k) ^ j.val * κ x r[j.val]) • normal k C A (r.eraseIdx j.val)
private theorem contractions_cons (C A : α → E) (κ : α → α → k) (x f : α) (r : List α) :
    contractions C A κ x (f :: r) = κ x f • normal k C A r -
      C f * contractions C A κ x r +
      (-1 : k) ^ r.length • (contractions C A κ x r * A f) := by
  classical
  unfold contractions
  simp only [List.length_cons]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, List.getElem_cons_zero, List.eraseIdx_zero,
    Fin.val_succ, List.getElem_cons_succ, List.eraseIdx_cons_succ, normal, Finset.mul_sum,
    Finset.sum_mul, Finset.smul_sum, ← Finset.sum_neg_distrib, sub_eq_add_neg, add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hlen : (r.eraseIdx j.val).length + 1 = r.length := by
    have hj := j.isLt
    rw [List.length_eraseIdx_of_lt j.isLt]
    omega
  have hsign : (-1 : k) ^ r.length = -((-1 : k) ^ (r.eraseIdx j.val).length) := by
    conv_lhs => rw [← hlen, pow_succ]
    simp
  simp [hsign, pow_succ, smul_add, smul_smul, mul_comm,
    mul_left_comm]
theorem ann_mul_normal (C A : α → E) (κ : α → α → k)
    (hac : ∀ x y, A x * C y + C y * A x = algebraMap k E (κ x y))
    (haa : ∀ x y, A x * A y + A y * A x = 0) (x : α) (r : List α) :
    A x * normal k C A r = (-1 : k) ^ r.length • (normal k C A r * A x) +
      ∑ j : Fin r.length, ((-1 : k) ^ j.val * κ x r[j.val]) • normal k C A (r.eraseIdx j.val) := by
  change _ = _ + contractions C A κ x r
  induction r with
  | nil => simp [normal, contractions]
  | cons f r ih =>
    have hc := eq_sub_of_add_eq (hac x f)
    have ha := eq_neg_of_add_eq_zero_left (haa x f)
    rw [contractions_cons, normal, List.length_cons, pow_succ]
    simp only [mul_neg, mul_one, neg_smul, mul_add, mul_smul_comm, ← mul_assoc (A x), hc,
      sub_mul, mul_assoc (C f), ih, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      add_mul, smul_add, mul_assoc, ha, mul_neg, smul_neg]
    abel
end Fermion
end
section
namespace Fermion
open scoped BigOperators
variable {α : Type*}
public def Matching : List α → List α → Type
  | [], _ => Unit
  | _ :: l, r => Matching l r ⊕ Σ j : Fin r.length, Matching l (r.eraseIdx j.val)
public instance matchingFintype : (l r : List α) → Fintype (Matching l r)
  | [], _ => inferInstanceAs (Fintype Unit)
  | _ :: l, r => by
    letI := matchingFintype l r
    letI (j : Fin r.length) := matchingFintype l (r.eraseIdx j.val)
    exact inferInstanceAs (Fintype (_ ⊕ Σ _ : Fin r.length, _))
namespace Matching
public def residual : {l r : List α} → Matching l r → List α
  | [], r, _ => r
  | x :: _, _, .inl m => x :: residual m
  | _ :: _, _, .inr ⟨_, m⟩ => residual m
public def weight {k : Type*} [CommRing k] (κ : α → α → k) :
    {l r : List α} → Matching l r → k
  | [], _, _ => 1
  | _ :: _, _, .inl m => weight κ m
  | x :: l, r, .inr ⟨j, m⟩ =>
    ((-1 : k) ^ l.length * ((-1 : k) ^ j.val * κ x r[j.val])) * weight κ m
theorem residual_sign {k : Type*} [CommRing k] (l r : List α) (p : Matching l r) :
    (-1 : k) ^ (residual p).length = (-1 : k) ^ l.length * (-1 : k) ^ r.length := by
  induction l generalizing r with
  | nil => simp [residual]
  | cons x l ih =>
    rcases p with p | ⟨j,p⟩
    · simpa [residual, pow_succ, mul_assoc, mul_comm, mul_left_comm] using
        congrArg (fun v : k ↦ v * (-1)) (ih r p)
    · rw [residual, ih]
      have h := j.isLt
      have hlen : (r.eraseIdx j.val).length + 1 = r.length := by
        rw [List.length_eraseIdx_of_lt h]
        omega
      rw [List.length_cons, ← congrArg (fun n : ℕ ↦ (-1 : k) ^ n) hlen, pow_succ, pow_succ]
      ring
end Matching
variable {k E : Type*} [CommRing k] [Ring E] [Algebra k E]
public def wickSum (κ : α → α → k) (H : List α → E) (l r : List α) : E :=
  ∑ p : Matching l r, p.weight κ • H p.residual
private theorem wickSum_cons (κ : α → α → k) (H : List α → E) (x : α) (l r : List α) :
    wickSum κ H (x :: l) r = wickSum κ (fun w ↦ H (x :: w)) l r +
      ∑ j : Fin r.length, ((-1 : k) ^ l.length * ((-1 : k) ^ j.val * κ x r[j.val])) •
        wickSum κ H l (r.eraseIdx j.val) := by
  unfold wickSum
  change (∑ p : Matching l r ⊕ (Σ j : Fin r.length, Matching l (r.eraseIdx j.val)), _) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [Matching.residual, Matching.weight, Finset.smul_sum, smul_smul]
variable (C A : α → E) (κ : α → α → k)
private theorem wickSum_normal_cons (x : α) (l r : List α) :
    wickSum κ (fun w ↦ normal k C A (x :: w)) l r =
      C x * wickSum κ (normal k C A) l r + ((-1 : k)^l.length * (-1 : k)^r.length) •
        (wickSum κ (normal k C A) l r * A x) := by
  simp only [wickSum, normal, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [Matching.residual_sign, smul_add, mul_smul_comm, smul_mul_assoc, smul_smul, smul_smul,
    mul_comm (m.weight κ) _]
theorem normal_mul_normal
    (hac : ∀ x y, A x * C y + C y * A x = algebraMap k E (κ x y))
    (haa : ∀ x y, A x * A y + A y * A x = 0) (l r : List α) :
    normal k C A l * normal k C A r =
      ∑ p : Matching l r, p.weight κ • normal k C A p.residual := by
  change _ = wickSum κ (normal k C A) l r
  induction l generalizing r with
  | nil =>
    change (1 : E) * normal k C A r = ∑ _ : Unit, (1 : k) • normal k C A r
    simp
  | cons x l ih =>
    rw [normal, wickSum_cons, wickSum_normal_cons, ← ih]
    simp_rw [← ih]
    rw [add_mul, smul_mul_assoc, mul_assoc, mul_assoc, ann_mul_normal C A κ hac haa, mul_add,
      smul_add, Finset.mul_sum, Finset.smul_sum, mul_smul_comm, smul_smul, mul_assoc, add_assoc]
    simp only [mul_smul_comm, smul_smul]
end Fermion
end
section
namespace Fermion
variable (k : Type*) {α E : Type*} [CommRing k] [Ring E] [Algebra k E]
variable (C A : α → E)
variable (hcc : ∀ x y, C x * C y + C y * C x = 0)
variable (haa : ∀ x y, A x * A y + A y * A x = 0)
private theorem normal_prefix_smul (p l r : List α) (a : k) (hlen : l.length = r.length)
    (h : normal k C A l = a • normal k C A r) :
    normal k C A (p ++ l) = a • normal k C A (p ++ r) := by
  induction p with
  | nil => exact h
  | cons x p ih =>
    simp only [List.cons_append, normal, ih, List.length_append, hlen,
      mul_smul_comm, smul_mul_assoc, smul_add]
    rw [smul_comm]
include hcc haa in
theorem normal_swap_adjacent (p : List α) (x y : α) (s : List α) :
    normal k C A (p ++ x :: y :: s) = -normal k C A (p ++ y :: x :: s) := by
  have hc := eq_neg_of_add_eq_zero_left (hcc x y)
  have ha := eq_neg_of_add_eq_zero_left (haa y x)
  rw [← neg_one_smul k]
  apply normal_prefix_smul <;> try rfl
  simp only [normal, one_smul, List.length_cons, pow_succ, mul_neg, mul_one, neg_smul,
    mul_add, add_mul, smul_add, mul_smul_comm, smul_mul_assoc, ← mul_assoc (C x) (C y), hc,
    neg_mul, mul_assoc, ha, smul_neg]
  abel
include hcc haa in
private theorem normal_move_one (p : List α) (x : α) (r s : List α) :
    normal k C A (p ++ x :: (r ++ s)) =
      (-1 : k) ^ r.length • normal k C A (p ++ r ++ x :: s) := by
  induction r generalizing p with
  | nil => simp
  | cons y r ih =>
    simp only [List.cons_append, List.length_cons, pow_succ, mul_neg, mul_one, neg_smul]
    rw [normal_swap_adjacent k C A hcc haa]
    simpa [List.append_assoc] using congrArg Neg.neg (ih (p ++ [y]))
include hcc haa in
theorem normal_swap_blocks (p l r s : List α) :
    normal k C A (p ++ l ++ r ++ s) =
      (-1 : k) ^ (l.length * r.length) • normal k C A (p ++ r ++ l ++ s) := by
  induction l generalizing p with
  | nil => simp
  | cons x l ih =>
    have step₁ := ih (p ++ [x])
    have step₂ := normal_move_one k C A hcc haa p x r (l ++ s)
    simp only [List.append_assoc, List.nil_append, List.cons_append] at step₁
    simp only [List.append_assoc, List.length_cons, Nat.succ_mul, pow_add, List.cons_append] at step₂ ⊢
    rw [step₁, step₂, smul_smul]
include hcc haa in
theorem normal_append_swap (l r : List α) :
    normal k C A (l ++ r) = (-1 : k) ^ (l.length * r.length) • normal k C A (r ++ l) := by
  simpa using normal_swap_blocks k C A hcc haa [] l r []
end Fermion
end
section
namespace Fermion.Matching
variable {α : Type*}
public def skipCol (x : α) : {l r : List α} → Matching l r → Matching l (x :: r)
  | [], _, _ => ()
  | _ :: _, _, .inl p => .inl (skipCol x p)
  | _ :: _, _, .inr ⟨j, p⟩ => .inr ⟨j.succ, skipCol x p⟩
public def pairAt (x : α) : {l r : List α} → (j : Fin l.length) →
    Matching (l.eraseIdx j.val) r → Matching l (x :: r)
  | [], _, j, _ => Fin.elim0 j
  | _ :: _, _, ⟨0, _⟩, p => .inr ⟨0, p⟩
  | _ :: l, r, ⟨j+1, h⟩, p =>
    match (p : Matching (_ :: l.eraseIdx j) r) with
    | .inl q => .inl (pairAt x ⟨j, Nat.lt_of_succ_lt_succ h⟩ q)
    | .inr ⟨k,q⟩ => .inr ⟨k.succ, pairAt x ⟨j, Nat.lt_of_succ_lt_succ h⟩ q⟩
public def noCols : (l : List α) → Matching l []
  | [] => ()
  | _ :: l => .inl (noCols l)
public def reverse : {l r : List α} → Matching l r → Matching r l
  | [], r, _ => noCols r
  | x :: _, _, .inl p => skipCol x (reverse p)
  | x :: _, _, .inr ⟨j,p⟩ => pairAt x j (reverse p)
end Fermion.Matching
end
section
namespace Fermion.Matching
variable {α : Type*}
public def leftRest : {l r : List α} → Matching l r → List α
  | [], _, _ => []
  | x :: _, _, .inl p => x :: leftRest p
  | _ :: _, _, .inr ⟨_,p⟩ => leftRest p
public def rightRest : {l r : List α} → Matching l r → List α
  | [], r, _ => r
  | _ :: _, _, .inl p => rightRest p
  | _ :: _, _, .inr ⟨_,p⟩ => rightRest p
theorem residual_eq_append {l r : List α} (p : Matching l r) :
    p.residual = p.leftRest ++ p.rightRest := by
  induction l generalizing r with
  | nil => rfl
  | cons x l ih =>
    rcases p with p | ⟨j,p⟩ <;> simp [residual, leftRest, rightRest, ih]
private theorem rest_skipCol (x : α) {l r : List α} (p : Matching l r) :
    (skipCol x p).leftRest = p.leftRest ∧ (skipCol x p).rightRest = x :: p.rightRest := by
  induction l generalizing r with
  | nil => exact ⟨rfl,rfl⟩
  | cons y l ih =>
    rcases p with p | ⟨j,p⟩ <;> simp [skipCol, leftRest, rightRest, (ih p).1, (ih p).2]
private theorem rest_pairAt (x : α) {l r : List α} (j : Fin l.length)
    (p : Matching (l.eraseIdx j.val) r) :
    (pairAt x j p).leftRest = p.leftRest ∧ (pairAt x j p).rightRest = p.rightRest := by
  induction l generalizing r with
  | nil => exact Fin.elim0 j
  | cons y l ih =>
    obtain ⟨_|j,hj⟩ := j
    · exact ⟨rfl,rfl⟩
    · change Matching (y :: l.eraseIdx j) r at p
      rcases p with p | ⟨k,p⟩ <;>
        simpa [pairAt, leftRest, rightRest] using ih ⟨j, Nat.lt_of_succ_lt_succ hj⟩ p
private theorem rest_noCols (l : List α) :
    (noCols l).leftRest = l ∧ (noCols l).rightRest = [] := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons x l ih => simp [noCols, leftRest, rightRest, ih]
private theorem rest_reverse {l r : List α} (p : Matching l r) :
    p.reverse.leftRest = p.rightRest ∧ p.reverse.rightRest = p.leftRest := by
  induction l generalizing r with
  | nil => exact rest_noCols r
  | cons x l ih =>
    rcases p with p | ⟨j,p⟩
    · simp only [reverse, leftRest, rightRest, (rest_skipCol x p.reverse).1,
        (rest_skipCol x p.reverse).2, (ih p).1, (ih p).2, and_self]
    · simpa only [reverse, leftRest, rightRest, (rest_pairAt x j p.reverse).1,
        (rest_pairAt x j p.reverse).2] using ih p
@[simp] theorem leftRest_reverse {l r : List α} (p : Matching l r) :
    p.reverse.leftRest = p.rightRest := (rest_reverse p).1
@[simp] theorem rightRest_reverse {l r : List α} (p : Matching l r) :
    p.reverse.rightRest = p.leftRest := (rest_reverse p).2
end Fermion.Matching
end
section
namespace Fermion.Matching
variable {α k : Type*} [CommRing k]
public def edges : {l r : List α} → Matching l r → ℕ
  | [], _, _ => 0
  | _ :: _, _, .inl p => edges p
  | _ :: _, _, .inr ⟨_,p⟩ => edges p + 1
theorem edges_le {l r : List α} (p : Matching l r) : edges p ≤ l.length ∧ edges p ≤ r.length := by
  induction l generalizing r with
  | nil => simp [edges]
  | cons x l ih =>
    rcases p with p | ⟨j,p⟩
    · have := ih p
      simp only [edges, List.length_cons]
      omega
    · have h := ih p
      rw [List.length_eraseIdx_of_lt j.isLt] at h
      have := j.isLt
      simp only [edges, List.length_cons]
      omega
@[simp] theorem edges_skipCol (x : α) {l r : List α} (p : Matching l r) :
    edges (skipCol x p) = edges p := by
  induction l generalizing r with
  | nil => rfl
  | cons y l ih =>
    rcases p with p | ⟨j,p⟩ <;> simp [skipCol, edges, ih]
@[simp] theorem edges_pairAt (x : α) {l r : List α} (j : Fin l.length)
    (p : Matching (l.eraseIdx j.val) r) : edges (pairAt x j p) = edges p + 1 := by
  induction l generalizing r with
  | nil => exact Fin.elim0 j
  | cons y l ih =>
    obtain ⟨_|j,hj⟩ := j
    · rfl
    · change Matching (y :: l.eraseIdx j) r at p
      rcases p with p | ⟨k,p⟩ <;> simp [pairAt, edges, ih]
@[simp] theorem edges_noCols (l : List α) : edges (noCols l) = 0 := by
  induction l <;> simp [noCols, edges, *]
@[simp] theorem edges_reverse {l r : List α} (p : Matching l r) : edges (reverse p) = edges p := by
  induction l generalizing r with
  | nil => simp [reverse, edges]
  | cons x l ih =>
    rcases p with p | ⟨j,p⟩ <;> simp [reverse, edges, ih]
theorem weight_skipCol (κ : α → α → k) (x : α) {l r : List α} (p : Matching l r) :
    weight κ (skipCol x p) = (-1 : k) ^ edges p * weight κ p := by
  induction l generalizing r with
  | nil => simp [weight, edges]
  | cons y l ih =>
    rcases p with p | ⟨j,p⟩
    · simp [skipCol, weight, edges, ih]
    · simp only [skipCol, weight, edges, Fin.val_succ, List.getElem_cons_succ, List.eraseIdx_cons_succ, ih, pow_succ]
      ring
theorem weight_pairAt (κ : α → α → k) (x : α) {l r : List α} (j : Fin l.length)
    (p : Matching (l.eraseIdx j.val) r) :
    weight κ (pairAt x j p) = (-1 : k) ^ (l.length - (j.val + 1)) * κ l[j.val] x * weight κ p := by
  induction l generalizing r with
  | nil => exact Fin.elim0 j
  | cons y l ih =>
    obtain ⟨_|j,hj⟩ := j
    · simp [pairAt, weight]
    · change Matching (y :: l.eraseIdx j) r at p
      have hlt : j < l.length := Nat.lt_of_succ_lt_succ hj
      have hlen : l.length = (l.eraseIdx j).length + 1 := by rw [List.length_eraseIdx_of_lt hlt]; omega
      rcases p with p | ⟨t,p⟩
      · simp [pairAt, weight, ih]
      · simp only [pairAt, weight, Fin.val_succ, List.getElem_cons_succ, List.length_cons,
          Nat.add_sub_add_right, List.eraseIdx_cons_succ, ih, pow_succ]
        rw [show (-1 : k)^l.length = (-1)^(l.eraseIdx j).length * (-1) by rw [hlen, pow_succ]]
        ring
@[simp] theorem weight_noCols (κ : α → α → k) (l : List α) : weight κ (noCols l) = 1 := by
  induction l <;> simp [noCols, weight, *]
private theorem sign_skip {l r q : ℕ} (hl : q ≤ l) (hr : q ≤ r) :
    (-1 : k)^q * (-1)^(l*r + (l-q)*(r-q)) =
      (-1)^((l+1)*r + (l+1-q)*(r-q)) := by
  rw [← pow_add, neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (R := k) ((l+1)*r + _)]
  congr 1
  rw [show l+1-q = (l-q)+1 by omega, Nat.add_mul, Nat.add_mul]
  simp only [one_mul]
  omega
private theorem sign_pair {l r q j : ℕ} (hj : j ≤ r) :
    ((-1 : k)^(r-j) * (-1)) * (-1)^(l*r + (l-q)*(r-q)) =
      (-1)^((l+1)*(r+1) + (l-q)*(r-q)) * ((-1)^l * (-1)^j) := by
  rw [← pow_succ, ← pow_add, ← pow_add, ← pow_add, neg_one_pow_eq_pow_mod_two,
    neg_one_pow_eq_pow_mod_two (R := k) ((l+1)*(r+1) + (l-q)*(r-q) + _)]
  congr 1
  simp only [Nat.add_mul, Nat.mul_add, one_mul, mul_one]
  omega
theorem weight_reverse (κ : α → α → k) {l r : List α} (p : Matching l r) :
    weight (fun x y ↦ -κ y x) (reverse p) =
      (-1 : k)^(l.length*r.length + (l.length-edges p)*(r.length-edges p)) * weight κ p := by
  induction l generalizing r with
  | nil => simp [reverse, weight, edges]
  | cons x l ih =>
    rcases p with p | ⟨j,p⟩
    · simp only [reverse, weight_skipCol, edges_reverse, ih, edges, weight, List.length_cons,
        ← mul_assoc, sign_skip (edges_le p).1 (edges_le p).2]
    · simp only [reverse, weight_pairAt, ih, edges, weight, List.length_cons]
      let t := (r.eraseIdx j.val).length
      have ht : r.length = t + 1 := by
        dsimp [t]
        rw [List.length_eraseIdx_of_lt j.isLt]
        have := j.isLt
        omega
      have hj : j.val ≤ t := by have := j.isLt; omega
      have he := sign_pair (k := k) (l := l.length) (q := edges p) hj
      have hr : r.length - (j.val+1) = t-j.val := by omega
      have hb : r.length - (edges p+1) = t-edges p := by omega
      rw [hr, hb, Nat.add_sub_add_right]
      rw [show (l.length+1)*r.length = (l.length+1)*(t+1) by rw [ht]]
      change (-1 : k) ^ (t-↑j) * -κ x r[↑j] *
          ((-1) ^ (l.length*t + (l.length-edges p)*(t-edges p)) * weight κ p) = _
      linear_combination he * κ x r[↑j] * weight κ p
end Fermion.Matching
end
section
namespace Fermion.Matching
variable {α : Type*}
private theorem length_rest_add_edges {l r : List α} (p : Matching l r) :
    p.leftRest.length + p.edges = l.length ∧ p.rightRest.length + p.edges = r.length := by
  induction l generalizing r with
  | nil => simp [leftRest, rightRest, edges]
  | cons x l ih =>
    rcases p with p | ⟨j,p⟩
    · obtain ⟨hl, hr⟩ := ih p
      simp only [leftRest, rightRest, edges, List.length_cons]
      omega
    · obtain ⟨hl, hr⟩ := ih p
      rw [List.length_eraseIdx_of_lt j.isLt] at hr
      have := j.isLt
      simp only [leftRest, rightRest, edges, List.length_cons]
      omega
theorem leftRest_length {l r : List α} (p : Matching l r) :
    p.leftRest.length = l.length - p.edges := by
  have := (length_rest_add_edges p).1
  omega
theorem rightRest_length {l r : List α} (p : Matching l r) :
    p.rightRest.length = r.length - p.edges := by
  have := (length_rest_add_edges p).2
  omega
end Fermion.Matching
end
section
namespace Fermion.Matching
variable {α : Type*}
@[simp] theorem reverse_skipCol (x : α) (l r : List α) (p : Matching l r) :
    reverse (skipCol x p) = (.inl (reverse p) : Matching (x :: r) l) := by
  induction l generalizing r with
  | nil => rfl
  | cons y l ih =>
    rcases p with p | ⟨j,p⟩
    · simp only [skipCol, reverse, ih]; rfl
    · exact (congrArg (pairAt (l := x :: r) (r := l) y j.succ) (ih _ p)).trans rfl
@[simp] theorem reverse_pairAt (x : α) (l r : List α) (j : Fin l.length)
    (p : Matching (l.eraseIdx j.val) r) :
    reverse (pairAt x j p) = (.inr ⟨j, reverse p⟩ : Matching (x :: r) l) := by
  induction l generalizing r with
  | nil => exact Fin.elim0 j
  | cons y l ih =>
    obtain ⟨j, hj⟩ := j
    cases j with
    | zero => rfl
    | succ j =>
      change Matching (y :: l.eraseIdx j) r at p
      rcases p with p | ⟨k,p⟩
      · simp only [pairAt, reverse, skipCol, ih]
        rfl
      · exact (congrArg (pairAt (l := x :: r) (r := l) y k.succ)
          (ih _ ⟨j, Nat.lt_of_succ_lt_succ hj⟩ p)).trans rfl
@[simp] theorem reverse_reverse (l r : List α) (p : Matching l r) : reverse (reverse p) = p := by
  induction l generalizing r with
  | nil => exact Subsingleton.elim (α := Unit) _ _
  | cons x l ih =>
    rcases p with p | ⟨j,p⟩
    · simp only [reverse, reverse_skipCol, ih]; rfl
    · simp only [reverse, reverse_pairAt, ih]; rfl
public def reverseEquiv (l r : List α) : Matching l r ≃ Matching r l where
  toFun := reverse
  invFun := reverse
  left_inv := reverse_reverse l r
  right_inv := reverse_reverse r l
end Fermion.Matching
end
section
namespace Fermion
variable {α k E : Type*} [CommRing k] [Ring E] [Algebra k E]
variable (C A : α → E)
variable (hcc : ∀ x y, C x * C y + C y * C x = 0)
variable (haa : ∀ x y, A x * A y + A y * A x = 0)
include hcc haa in
theorem wickTerm_reverse (κ : α → α → k) {l r : List α} (p : Matching l r) :
    p.reverse.weight (fun x y ↦ -κ y x) • normal k C A p.reverse.residual =
      (-1 : k)^(l.length*r.length) • (p.weight κ • normal k C A p.residual) := by
  rw [Matching.weight_reverse, p.reverse.residual_eq_append, p.residual_eq_append,
    Matching.leftRest_reverse, Matching.rightRest_reverse,
    normal_append_swap k C A hcc haa p.leftRest p.rightRest, p.leftRest_length, p.rightRest_length,
    pow_add, smul_smul, smul_smul]
  congr 1
  ring
include hcc haa in
theorem wickSum_reverse (κ : α → α → k) (l r : List α) :
    wickSum (fun x y ↦ -κ y x) (normal k C A) r l =
      (-1 : k)^(l.length*r.length) • wickSum κ (normal k C A) l r := by
  unfold wickSum
  rw [Finset.smul_sum, ← (Matching.reverseEquiv l r).sum_comp]
  apply Finset.sum_congr rfl
  intro p _
  exact wickTerm_reverse C A hcc haa κ p
end Fermion
end
section
namespace Fermion
open Finset
variable {k E ι : Type*} [CommRing k] [Ring E] [Algebra k E] [Fintype ι]
private theorem weighted_anticommutator (a c : ι → E) (v w : ι → k) :
    (∑ i, v i • a i) * (∑ j, w j • c j) + (∑ j, w j • c j) * (∑ i, v i • a i) =
      ∑ i, ∑ j, (v i * w j) • (a i * c j + c j * a i) := by
  simp only [sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul, smul_add]
  rw [Finset.sum_comm (f := fun j i ↦ (w j * v i) • (a i * c j)),
    ← Finset.sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by simp [Finset.sum_add_distrib, mul_comm]
theorem weighted_same_modes (a : ι → E) (h : ∀ i j, a i * a j + a j * a i = 0)
    (v w : ι → k) :
    (∑ i, v i • a i) * (∑ j, w j • a j) + (∑ j, w j • a j) * (∑ i, v i • a i) = 0 := by
  rw [weighted_anticommutator]
  simp [h]
theorem weighted_mixed_modes [DecidableEq ι] (a c : ι → E)
    (h : ∀ i j, a i * c j + c j * a i = if i = j then 1 else 0) (v w : ι → k) :
    (∑ i, v i • a i) * (∑ j, w j • c j) + (∑ j, w j • c j) * (∑ i, v i • a i) =
      algebraMap k E (∑ i, v i * w i) := by
  rw [weighted_anticommutator]
  simp [h, smul_ite, Algebra.algebraMap_eq_smul_one]
end Fermion
end
section
namespace Fermion
open Finset
theorem wedgeSign_insert (i : ℕ) {s : State} {j : ℕ} (hj : j ∉ s) :
    wedgeSign i (insert j s) = (if j < i then -1 else 1) * wedgeSign i s := by
  by_cases hji : j < i
  · simp [wedgeSign, filter_insert, hji, Finset.notMem_mono (filter_subset _ _) hj, pow_succ]
  · simp [wedgeSign, filter_insert, hji]
theorem wedgeSign_erase (i : ℕ) {s : State} {j : ℕ} (hj : j ∈ s) :
    wedgeSign i (s.erase j) = (if j < i then -1 else 1) * wedgeSign i s := by
  have h := wedgeSign_insert i (s := s.erase j) (j := j) (notMem_erase _ _)
  rw [insert_erase hj] at h
  rw [h]
  split <;> simp
theorem wedgeSign_mul_self (i : ℕ) (s : State) : wedgeSign i s * wedgeSign i s = 1 := by
  simp [wedgeSign, ← mul_pow]
end Fermion
end
section
namespace Fermion
open Finset
open scoped BigOperators
public abbrev FockState (N : ℕ) := ↥((range N).powerset)
public def FockState.erase {N : ℕ} (S : FockState N) (r : ℕ) : FockState N :=
  ⟨S.val.erase r, mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp S.property))⟩
public def FockState.insert {N : ℕ} (S : FockState N) (r : Fin N) : FockState N :=
  ⟨Insert.insert r.val S.val, mem_powerset.mpr <|
    insert_subset (mem_range.mpr r.isLt) (mem_powerset.mp S.property)⟩
variable (K : Type*) [CommRing K] {N : ℕ}
public def creation (r : Fin N) : Matrix (FockState N) (FockState N) K := Matrix.of fun α β ↦
  if r.val ∈ α.val then if α.erase r = β then (wedgeSign r α.val : K) else 0 else 0
public def annihilation (r : Fin N) : Matrix (FockState N) (FockState N) K := (creation K r).transpose
theorem creation_apply (r : Fin N) (α β : FockState N) :
    creation K r α β =
      if r.val ∈ α.val then if α.erase r = β then (wedgeSign r α.val : K) else 0 else 0 := rfl
theorem annihilation_apply (r : Fin N) (α β : FockState N) :
    annihilation K r α β =
      if r.val ∈ α.val then 0 else if α.insert r = β then (wedgeSign r α.val : K) else 0 := by
  change creation K r β α = _
  rw [creation_apply]
  by_cases hβ : r.val ∈ β.val
  · by_cases h : β.erase r = α
    · subst α
      have he : (β.erase r).insert r = β := Subtype.ext (insert_erase hβ)
      simp [hβ, he, show (β.erase r).val = β.val.erase r.val from rfl, wedgeSign_erase _ hβ]
    · by_cases ha : r.val ∈ α.val
      · simp [hβ, h, ha]
      · have hi : α.insert r ≠ β := by
          intro he
          apply h
          apply Subtype.ext
          have he' := congrArg Subtype.val he
          change insert r.val α.val = β.val at he'
          change β.val.erase r.val = α.val
          rw [← he', erase_insert ha]
        simp [hβ, h, ha, hi]
  · have hi : α.insert r ≠ β := by
      intro he
      apply hβ
      rw [← he]
      exact mem_insert_self _ _
    simp [hβ, hi]
theorem creation_mul_apply (r : Fin N) (B : Matrix (FockState N) (FockState N) K)
    (α β : FockState N) :
    (creation K r * B) α β =
      if r.val ∈ α.val then (wedgeSign r α.val : K) * B (α.erase r) β else 0 := by
  classical
  by_cases h : r.val ∈ α.val <;> simp [Matrix.mul_apply, creation_apply, h, ite_mul]
theorem mul_annihilation_apply (r : Fin N) (B : Matrix (FockState N) (FockState N) K)
    (α β : FockState N) :
    (B * annihilation K r) α β =
      if r.val ∈ β.val then B α (β.erase r) * (wedgeSign r β.val : K) else 0 := by
  classical
  by_cases h : r.val ∈ β.val <;>
    simp [Matrix.mul_apply, annihilation, creation_apply, h, mul_ite]
theorem annihilation_mul_apply (r : Fin N) (B : Matrix (FockState N) (FockState N) K)
    (α β : FockState N) :
    (annihilation K r * B) α β =
      if r.val ∈ α.val then 0 else (wedgeSign r α.val : K) * B (α.insert r) β := by
  classical
  by_cases h : r.val ∈ α.val <;> simp [Matrix.mul_apply, annihilation_apply, h, ite_mul]
theorem creation_mul_creation (i j : Fin N) :
    creation K i * creation K j + creation K j * creation K i = 0 := by
  ext α β
  change (creation K i * creation K j) α β + (creation K j * creation K i) α β = 0
  simp only [creation_mul_apply, creation_apply]
  have herase (r s : ℕ) : (α.erase r).erase s = (α.erase s).erase r :=
    Subtype.ext erase_right_comm
  have hval (r : ℕ) : (α.erase r).val = α.val.erase r := rfl
  by_cases hij : i.val = j.val
  · have h : i = j := Fin.ext hij
    subst j
    simp [hval]
  · have hji := Ne.symm hij
    by_cases hi : i.val ∈ α.val <;> by_cases hj : j.val ∈ α.val <;>
      simp [hi, hj, hval, hij, hji, herase i j]
    split
    · rw [wedgeSign_erase _ hi, wedgeSign_erase _ hj]
      rcases lt_or_gt_of_ne hij with h | h <;> simp [h, not_lt.mpr h.le] <;> ring
    · simp
theorem annihilation_mul_annihilation (i j : Fin N) :
    annihilation K i * annihilation K j + annihilation K j * annihilation K i = 0 := by
  simpa only [annihilation, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_zero]
    using congrArg Matrix.transpose (creation_mul_creation K j i)
theorem annihilation_mul_creation (r s : Fin N) :
    annihilation K r * creation K s + creation K s * annihilation K r =
      if r = s then 1 else 0 := by
  classical
  ext α β
  rw [Matrix.add_apply, annihilation_mul_apply, creation_mul_apply]
  by_cases hrs : r = s
  · subst s
    rw [if_pos (rfl : r = r), Matrix.one_apply]
    have hsq : (wedgeSign r α.val : K) * (wedgeSign r α.val : K) = 1 := by
      rw [← Int.cast_mul, wedgeSign_mul_self, Int.cast_one]
    by_cases h : r.val ∈ α.val
    · have he : (α.erase r).insert r = α := Subtype.ext (insert_erase h)
      simp [h, annihilation_apply, show (α.erase r).val = α.val.erase r.val from rfl,
        he, wedgeSign_erase _ h, mul_ite, hsq]
    · have he : (α.insert r).erase r = α := Subtype.ext (erase_insert h)
      simp [h, creation_apply, show (α.insert r).val = insert r.val α.val from rfl,
        he, wedgeSign_insert _ h, mul_ite, hsq]
  · have hn : r.val ≠ s.val := fun h ↦ hrs (Fin.ext h)
    have hins : (α.insert r).val = insert r.val α.val := rfl
    have hera : (α.erase s).val = α.val.erase s.val := rfl
    have hcomm : (α.insert r).erase s = (α.erase s).insert r := Subtype.ext (erase_insert_of_ne hn)
    rw [if_neg hrs, Matrix.zero_apply]
    by_cases hr : r.val ∈ α.val <;> by_cases hs : s.val ∈ α.val <;>
      simp [hr, hs, creation_apply, annihilation_apply, hins, hera, hn, hn.symm, hcomm]
    by_cases hb : (α.erase s).insert r = β
    · rw [if_pos hb, if_pos hb, wedgeSign_insert _ hr, wedgeSign_erase _ hs]
      rcases lt_or_gt_of_ne hn with h | h
      · simp [h, not_lt_of_gt h, mul_comm]
      · simp [h, not_lt_of_gt h, mul_comm]
    · simp [hb]
end Fermion
end
section
namespace Fermion
public noncomputable def contractionPolynomial (N : ℕ) (f g : FieldLabel) : LaurentPolynomial ℤ :=
  ∑ r : Fin N, annihilationCoeff f r.val * creationCoeff g r.val
end Fermion
end
section
noncomputable section
namespace Fermion
public def creationField (N : ℕ) (f : FieldLabel) :
    Matrix (FockState N) (FockState N) (LaurentPolynomial ℤ) :=
  ∑ r : Fin N, creationCoeff f r.val • creation (LaurentPolynomial ℤ) r
public def annihilationField (N : ℕ) (f : FieldLabel) :
    Matrix (FockState N) (FockState N) (LaurentPolynomial ℤ) :=
  ∑ r : Fin N, annihilationCoeff f r.val • annihilation (LaurentPolynomial ℤ) r
end Fermion
end
end
section
noncomputable section
namespace Fermion
open scoped BigOperators
theorem creationField_anticommute (N : ℕ) (f g : FieldLabel) :
    creationField N f * creationField N g + creationField N g * creationField N f = 0 :=
  weighted_same_modes _ (creation_mul_creation (LaurentPolynomial ℤ)) _ _
theorem annihilationField_anticommute (N : ℕ) (f g : FieldLabel) :
    annihilationField N f * annihilationField N g + annihilationField N g * annihilationField N f = 0 :=
  weighted_same_modes _ (annihilation_mul_annihilation (LaurentPolynomial ℤ)) _ _
theorem annihilationField_creationField (N : ℕ) (f g : FieldLabel) :
    annihilationField N f * creationField N g + creationField N g * annihilationField N f =
      algebraMap (LaurentPolynomial ℤ) _ (contractionPolynomial N f g) :=
  weighted_mixed_modes _ _ (annihilation_mul_creation (LaurentPolynomial ℤ)) _ _
theorem finite_normal_mul_normal (N : ℕ) (l r : List FieldLabel) :
    normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) l *
      normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) r =
      ∑ p : Matching l r, p.weight (contractionPolynomial N) •
        normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) p.residual :=
  normal_mul_normal _ _ _ (annihilationField_creationField N) (annihilationField_anticommute N) l r
theorem finite_normal_append_swap (N : ℕ) (l r : List FieldLabel) :
    normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) (l ++ r) =
      (-1 : LaurentPolynomial ℤ) ^ (l.length * r.length) •
        normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) (r ++ l) :=
  normal_append_swap _ _ _ (creationField_anticommute N) (annihilationField_anticommute N) l r
end Fermion
end
end
end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Displacement.Interpolation ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement
open Matrix Function
section confluent
open Polynomial
variable {e : ℕ}
private theorem double_root_vanish {p : ℂ[X]} {y : Fin e → ℂ}
    (inj : Injective y) (deg : p.degree < (↑(2 * e : ℕ) : WithBot ℕ))
    (root : ∀ i, p.IsRoot (y i) ∧ (derivative p).IsRoot (y i)) :
    p = 0 := by
  classical
  by_contra hp
  have hd : p.roots.card < 2 * e := WithBot.coe_lt_coe.mp ((card_roots hp).trans_lt deg)
  let s := Finset.univ.map (⟨y, inj⟩ : Fin e ↪ ℂ)
  apply hd.not_ge
  calc
    _ = ∑ _x ∈ s, 2 := by simp [s, Nat.mul_comm]
    _ ≤ ∑ x ∈ s, p.roots.count x := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
      rw [count_roots]
      exact (one_lt_rootMultiplicity_iff_isRoot hp).mpr (root i)
    _ ≤ ∑ x ∈ s ∪ p.roots.toFinset, p.roots.count x :=
      Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = _ := Multiset.sum_count_eq_card (fun _ h =>
      Finset.subset_union_right (Multiset.mem_toFinset.mpr h))
private theorem confluent_vanish {v : Fin (2 * e) → ℂ} {y : Fin e → ℂ}
    (inj : Injective y) (ne : ∀ i, y i ≠ 0)
    (h : ∀ i, ∑ a, v a * y i ^ a.val = 0)
    (h' : ∀ i, ∑ a, v a * (-(a.val : ℂ)) * y i ^ a.val = 0) :
    v = 0 := by
  let p := ∑ a, monomial a.val (v a)
  have hp : p = 0 := by
    apply double_root_vanish inj
    · simpa only [C_mul_X_pow_eq_monomial] using degree_sum_fin_lt v
    intro i
    unfold p Polynomial.IsRoot
    simp only [eval_finsetSum, map_sum, derivative_monomial, eval_monomial]
    refine ⟨h i, ?_⟩
    apply mul_right_cancel₀ (neg_ne_zero.mpr (ne i))
    rw [zero_mul, Finset.sum_mul, ← h' i]
    apply Finset.sum_congr rfl
    intro a _
    cases a.val with
    | zero => simp
    | succ n => simp only [Nat.succ_sub_one, pow_succ, mul_assoc, mul_neg, neg_mul]
  funext i
  have hc := congrArg (fun q => Polynomial.coeff q i.val) hp
  simpa [p, finsetSum_coeff, coeff_monomial, Fin.val_inj] using hc
private theorem frame_bijective
    {i₀ : Fin e} {c v : Matrix (Fin e) (Fin e) ℂ} {y : Fin e → ℂ}
    (inj : Injective y) (ne : ∀ i, y i ≠ 0) (hv : ∀ i, v i i₀ = 1)
    (hc : SemiconjBy v c (diagonal y)) :
    Bijective (bFrame i₀ c).mulVec := by
  suffices h : Injective (bFrame i₀ c).mulVecLin by
    refine ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp h⟩
    simp [two_mul]
  rw [injective_iff_map_eq_zero]
  intro u hu
  have eigen (i k) : y i ^ k = ∑ j, v i j * (c ^ k) j i₀ := by
    rw [← Matrix.mul_apply, (hc.pow_right k).eq, diagonal_pow, diagonal_mul, hv,
      mul_one, Pi.pow_apply]
  have reduce (z : Fin (2 * e) → ℂ)
      (hz : ∀ j, ∑ a, z a * (c ^ a.val) j i₀ = 0) (i) :
      ∑ a, z a * y i ^ a.val = 0 := by
    simp_rw [eigen, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    simp_rw [mul_left_comm _ (v i j), ← Finset.mul_sum, hz, mul_zero]
  apply confluent_vanish inj ne (reduce u ?_) (reduce _ ?_)
  · intro j
    convert! congrFun hu (.inl j) using 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · intro j
    convert! congrFun hu (.inr j) using 1
    exact Finset.sum_congr rfl fun _ _ => (mul_assoc ..).trans (mul_comm ..)
end confluent
open MvPolynomial
section denominators
section
variable {R E κ : Type*} [CommRing R] [Field E] [Finite κ]
theorem clear_of_closure (f : R →+* E) {z : κ → E}
    (hz : ∀ i, z i ∈ Subfield.closure (Set.range f)) :
    ∃ d, f d ≠ 0 ∧ ∃ c : κ → R, ∀ i, f d * z i = f (c i) := by
  classical
  let := Fintype.ofFinite κ
  have hle : Subring.closure (Set.range f) ≤ f.range :=
    Subring.closure_le.mpr Set.Subset.rfl
  have one (i : κ) : ∃ d, f d ≠ 0 ∧ ∃ c, f d * z i = f c := by
    obtain ⟨x, hx, y, hy, he⟩ := Subfield.mem_closure_iff.mp (hz i)
    obtain ⟨c, rfl⟩ := hle hx
    obtain ⟨d, rfl⟩ := hle hy
    by_cases hd : f d = 0
    · exact ⟨1, by simp, 0, by simp [← he, hd]⟩
    exact ⟨d, hd, c, by rw [← he, mul_div_cancel₀ _ hd]⟩
  choose d hd c hc using one
  refine ⟨∏ i, d i, ?_, fun i => (∏ j ∈ Finset.univ.erase i, d j) * c i, fun i => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_mul, map_mul, mul_assoc, hc]
variable {ν : Type*}
private theorem clear_of_adjoin_aux {K : Type*} [Field K] [Algebra K E] [Algebra R E]
    {x : ν → E} {z : κ → E}
    (hz : ∀ i, z i ∈ IntermediateField.adjoin K (Set.range x))
    (hk : ∀ S : Subfield E, (∀ a : R, algebraMap R E a ∈ S) →
      ∀ a, algebraMap K E a ∈ S) :
    ∃ d : MvPolynomial ν R, aeval x d ≠ 0 ∧
      ∃ c : κ → MvPolynomial ν R, ∀ i, aeval x d * z i = aeval x (c i) := by
  let f := aeval (R := R) x
  let S := Subfield.closure (Set.range f)
  have hR (a) : algebraMap R E a ∈ S :=
    Subfield.subset_closure ⟨_, f.commutes a⟩
  have le : IntermediateField.adjoin K (Set.range x) ≤ S.toIntermediateField (hk S hR) := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact Subfield.subset_closure ⟨X i, aeval_X x i⟩
  exact clear_of_closure f.toRingHom (z := z) fun i => le (hz i)
theorem clear_of_adjoin {K : Type*} [Field K] [Algebra K E]
    {x : ν → E} {z : κ → E}
    (hz : ∀ i, z i ∈ IntermediateField.adjoin K (Set.range x)) :
    ∃ d : MvPolynomial ν K, aeval x d ≠ 0 ∧
      ∃ c : κ → MvPolynomial ν K, ∀ i, aeval x d * z i = aeval x (c i) :=
  clear_of_adjoin_aux hz (fun _ => id)
theorem clear_of_rat_adjoin [CharZero E]
    {x : ν → E} {z : κ → E}
    (hz : ∀ i, z i ∈ IntermediateField.adjoin ℚ (Set.range x)) :
    ∃ d : MvPolynomial ν ℤ, aeval x d ≠ 0 ∧
      ∃ c : κ → MvPolynomial ν ℤ, ∀ i, aeval x d * z i = aeval x (c i) :=
  clear_of_adjoin_aux hz (fun S _ a => SubfieldClass.ratCast_mem S a)
end
end denominators
variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν]
  {G : Subgroup (GL ι ℂ)} {x : Coord ι ν → ℂ} {y : ℂ}
namespace Seed
variable (s : Seed G x y)
private theorem to_auto (i : Fin s.e) :
    ∃ τ : ℂ ≃ₐ[(argField x)] ℂ, τ y = s.Y i ∧ τ s.w = s.W i := by
  simpa only [Set.mem_range, Prod.mk.injEq] using s.orbit.subset (Set.mem_range_self i)
private theorem from_auto (τ : ℂ ≃ₐ[(argField x)] ℂ) :
    ∃ i, s.Y i = τ y ∧ s.W i = τ s.w := by
  simpa only [Set.mem_range, Prod.mk.injEq] using s.orbit.symm.subset (Set.mem_range_self τ)
private theorem base : ∃ i, s.Y i = y ∧ s.W i = s.w := s.from_auto 1
private theorem vdet : (vandermonde s.W).det ≠ 0 :=
  det_vandermonde_ne_zero_iff.mpr s.injW
private theorem vunit : IsUnit (vandermonde s.W) :=
  (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr s.vdet)
private theorem linearIndependent :
    LinearIndependent (argField x) (fun i : Fin s.e => s.w ^ i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  suffices h : (fun j => (g j : ℂ)) = 0 from Subtype.ext (congrFun h i)
  apply mulVec_injective_iff_isUnit.mpr s.vunit
  rw [mulVec_zero]
  ext k
  change ∑ j, s.W k ^ j.val * (g j : ℂ) = 0
  obtain ⟨τ, -, hk⟩ := s.to_auto k
  have h := congrArg τ hg
  simp only [map_sum, map_mul, AlgEquiv.commutes, map_pow, map_zero, hk, Algebra.smul_def] at h
  rw [← h]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
private theorem interpolate
    (f : ℂ → ℂ → ℂ) (hf : ∀ a b, ∀ τ : ℂ ≃ₐ[(argField x)] ℂ, τ (f a b) = f (τ a) (τ b)) :
    ∃ v : Fin s.e → ℂ, (∀ i, v i ∈ (argField x)) ∧
      ∀ k, f (s.Y k) (s.W k) = ∑ i, v i * s.W k ^ i.val := by
  obtain ⟨v, hv⟩ := mulVec_surjective_iff_isUnit.mpr s.vunit (fun k => f (s.Y k) (s.W k))
  have hv' (k) : ∑ i, s.W k ^ i.val * v i = f (s.Y k) (s.W k) := congrFun hv k
  refine ⟨v, ?_, fun k => by rw [← hv']; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _⟩
  intro i
  apply (Fields.fixed_iff_mem (argField x) _).mp
  intro τ
  suffices τ ∘ v = v from congrFun this i
  apply mulVec_injective_iff_isUnit.mpr s.vunit
  rw [hv]
  funext k
  obtain ⟨σ, hy, hw⟩ := s.to_auto k
  obtain ⟨j, hy', hw'⟩ := s.from_auto (τ.symm * σ)
  have h := congrArg τ (hv' j)
  simp only [map_sum, map_mul, map_pow, hf, hy', hw', AlgEquiv.mul_apply,
    AlgEquiv.apply_symm_apply, hy, hw] at h
  exact h
private theorem interpolate_clear {κ : Type} [Finite κ]
    (f : κ → ℂ → ℂ → ℂ)
    (hf : ∀ j a b, ∀ τ : ℂ ≃ₐ[(argField x)] ℂ, τ (f j a b) = f j (τ a) (τ b)) :
    ∃ d : MvPolynomial (Coord ι ν) ℤ, aeval x d ≠ 0 ∧
      ∃ u : κ → Fin s.e → MvPolynomial (Coord ι ν) ℤ,
      ∀ j k, aeval x d * f j (s.Y k) (s.W k) =
        ∑ i, aeval x (u j i) * s.W k ^ i.val := by
  choose v hv hv' using fun j => s.interpolate (f j) (hf j)
  obtain ⟨d, hd, u, hu⟩ := clear_of_rat_adjoin (z := uncurry v)
    (x := x) (fun ji => hv ji.1 ji.2)
  refine ⟨d, hd, curry u, fun j k => ?_⟩
  rw [hv', Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [curry_apply, ← hu, mul_assoc]
  rfl
private theorem no_extra {d : ℂ} {u : Fin s.e → ℂ}
    (hd : d ≠ 0)
    (hu : ∀ k, d * s.W k ^ s.e = ∑ i, u i * s.W k ^ i.val)
    {w : ℂ} (nw : w ∉ Set.range s.W) :
    d * w ^ s.e ≠ ∑ i, u i * w ^ i.val := by
  intro hw
  have inj := Fin.snoc_injective_iff.mpr ⟨s.injW, nw⟩
  have eq : (Fin.snoc u (-d) : Fin _ → ℂ) = 0 := by
    apply eq_zero_of_forall_index_sum_mul_pow_eq_zero inj
    intro j
    rw [Fin.sum_univ_castSucc]
    induction j using Fin.lastCases <;> simp [← hu, ← hw]
  exact hd (by simpa using congrFun eq (Fin.last _))
variable {d : MvPolynomial (Coord ι ν) ℤ}
private theorem moves
    {u : Fin s.e → MvPolynomial (Coord ι ν) ℤ}
    (hd : aeval x d ≠ 0)
    (hu : ∀ k, aeval x d * s.W k ^ s.e = ∑ i, aeval x (u i) * s.W k ^ i.val) :
    ∃ i, ∃ g ∈ G,
      aeval x (u i) * aeval (translate x g.val) d ≠
      aeval (translate x g.val) (u i) * aeval x d := by
  obtain ⟨g, hg, σ, hσ, nw⟩ := s.moving
  by_contra! h
  have hmap (p : MvPolynomial (Coord ι ν) ℤ) :
      aeval (translate x g.val) p = σ (aeval x p) := by
    rw [← hσ]
    exact (DFunLike.congr_fun (comp_aeval x (σ.restrictScalars ℤ).toAlgHom) p).symm
  apply s.no_extra (u := fun i => aeval x (u i)) hd hu nw
  obtain ⟨k, -, hk⟩ := s.base
  have eq := congrArg σ (hu k)
  simp only [hk, map_mul, map_pow, map_sum] at eq
  apply mul_left_cancel₀ ((map_ne_zero σ).mpr hd)
  rw [mul_left_comm, eq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := h i g hg
  simp only [hmap] at hi
  rw [← mul_assoc, ← mul_assoc, mul_comm (aeval x d), ← hi,
    mul_comm (aeval x (u i))]
private theorem det_frame (hy : y ≠ 0)
    {c : Matrix (Fin s.e) (Fin s.e) (MvPolynomial (Coord ι ν) ℤ)}
    (hd : aeval x d ≠ 0)
    (hc : ∀ k j, aeval x d * s.Y k * s.W k ^ j.val =
      ∑ i, aeval x (c i j) * s.W k ^ i.val) :
    c.det ≠ 0 ∧ Bijective (bFrame ⟨0, s.pos⟩ (c.map (aeval x))).mulVec := by
  let f := fun k => aeval x d * s.Y k
  have ne (k) : f k ≠ 0 := by
    obtain ⟨τ, hk, -⟩ := s.to_auto k
    unfold f
    rw [← hk]
    exact mul_ne_zero hd ((map_ne_zero τ).mpr hy)
  have h : vandermonde s.W * c.map (aeval x) = diagonal f * vandermonde s.W := by
    ext k j
    rw [diagonal_mul, vandermonde_apply]
    unfold f
    rw [hc, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  constructor
  · have hdet := congrArg det h
    have hmap : aeval x c.det = (c.map (aeval x)).det := (aeval x).map_det c
    intro hz
    rw [det_mul, det_mul, ← hmap, hz, map_zero, mul_zero, det_diagonal] at hdet
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ne i) s.vdet hdet.symm
  · refine frame_bijective ?_ ne ?_ h
    · exact fun _ _ e => s.injY (mul_left_cancel₀ hd e)
    · exact fun _ => pow_zero _
include s in
theorem witness (hx : AlgebraicIndependent ℚ x) (hy : y ≠ 0) :
    Nonempty (Witness G x y) := by
  let f (j : Option (Fin s.e)) (y w : ℂ) : ℂ :=
    j.elim (w ^ s.e) fun i => y * w ^ i.val
  obtain ⟨d, hd, u, hu⟩ := s.interpolate_clear f (by
    rintro (_|i) a b τ <;> simp [f])
  let c := Matrix.of fun i j => u (some j) i
  have hc (k j) : aeval x d * s.Y k * s.W k ^ j.val =
      ∑ i, aeval x (c i j) * s.W k ^ i.val := by
    rw [mul_assoc]
    exact hu (some j) k
  obtain ⟨det_ne, frame⟩ := s.det_frame (c := c) hy hd hc
  obtain ⟨k, hyk, hwk⟩ := s.base
  exact ⟨{
    D := s.D
    L := s.L
    w := s.w
    e := s.e
    d := d
    u := u none
    c := c
    indep := hx
    y_ne := hy
    D_x := s.D_x
    equivariance := s.equivariance
    w_eq := s.w_eq
    e_pos := s.pos
    d_ne := hd
    linearIndependent := s.linearIndependent
    w_pow := by rw [← hwk]; exact hu none k
    y_mul := by
      intro j
      have h := hc k j
      rw [hyk, hwk] at h
      exact h
    moves := s.moves hd (hu none)
    det_ne := det_ne
    frame := frame
  }⟩
end Seed
section
open Groups IntermediateField
variable {K : IntermediateField ℚ ℂ}
theorem ai_qbar_iff {I : Type} {a : I → ℂ} :
    AlgebraicIndependent qbar a ↔ AlgebraicIndependent ℚ a := by
  rw [qbar, ← acl_bot, ai_acl_iff, ai_bot]
theorem translate_indep (hx : AlgebraicIndependent K x)
    {g : GL ι ℂ} (hg : ∀ i j, g i j ∈ K) :
    AlgebraicIndependent K (translate x g.val) := by
  let z := translate x g.val
  let L := K.adjoinSet (Set.range z)
  have hK : K ≤ L := le_adjoinSet ..
  have hz (c) : z c ∈ L := subset_adjoinSet _ _ (Set.mem_range_self c)
  have hg' : ∀ i j, (g⁻¹) i j ∈ K := by
    rwa [← matrixField_le_iff, matrixField_inv, matrixField_le_iff]
  have he : translate z (g⁻¹).val = x := by
    rw [show z = translate x g.val from rfl, ← translate_mul, Units.mul_inv, translate_one]
  apply hx.replace_finite
  intro c
  suffices h : x c ∈ L from mem_acl.mp (le_acl _ h)
  rw [← he]
  rcases c with (⟨i,j⟩|c)
  · rw [translate_inl]
    exact sum_mem fun _ _ => mul_mem (hz _) (hK (hg' _ _))
  · exact hz (.inr c)
theorem exists_translate_auto (hx : AlgebraicIndependent K x)
    {g : GL ι ℂ} (hg : ∀ i j, g i j ∈ K) :
    ∃ σ : ℂ ≃ₐ[K] ℂ, σ ∘ x = translate x g.val := by
  obtain ⟨σ, hσ⟩ := Fields.exists_auto_ai hx (translate_indep hx hg)
  exact ⟨σ, funext hσ⟩
theorem lift_of_no_witness (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    {s : Set ℂ} (hs : s.Finite) (hs' : ∀ y ∈ s, IsAlgebraic (argField x) y)
    (h : ∀ y ∈ s, ∀ (m : ℕ), 0 < m → ∀ a, SameLine a (y ^ m) → Witness G x a → False) :
    ∃ n : ℕ, 0 < n ∧ ∀ (g : GL ι ℂ), g ∈ G → (∀ i j, g i j ∈ qbar) →
      ∃ σ : ℂ ≃ₐ[qbar] ℂ, σ ∘ x = translate x (g ^ n).val ∧
        ∀ y ∈ s, SameLine (σ y) y := by
  let := hs.fintype
  choose n hn hp using fun y : s =>
    period_of_no_seed (G := G) hx hx' (hs' y y.prop) (fun m hm a ha hl seed =>
      h y y.prop m hm a hl (seed.witness hx ha).some)
  refine ⟨∏ y, n y, Finset.prod_pos fun i _ => hn i, fun g hg hg' => ?_⟩
  obtain ⟨σ, hσ⟩ := exists_translate_auto (ai_qbar_iff.mpr hx) hg'
  refine ⟨_, (pow_translate hg' hσ _).1, fun y hy => ?_⟩
  exact (hp ⟨y,hy⟩ g hg hg' σ hσ).pow_apply_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
open Cardinal
theorem countable_field_adjoin (F : Type) [Field F] [Countable F] [Algebra F ℂ]
    {s : Set ℂ} (hs : s.Countable) :
    Countable (adjoin F s) :=
  mk_le_aleph0_iff.mp ((cardinalMk_adjoin_le F s).trans
    (sup_le (sup_le mk_le_aleph0 hs.le_aleph0) le_rfl))
theorem exists_indep_in (F : Type) [Field F] [Countable F] [Algebra F ℂ]
    (I : Type) [Countable I] {s : Set ℂ} (hs : ¬ s.Countable) :
    ∃ a : I → ℂ, (∀ i, a i ∈ s) ∧ AlgebraicIndependent F a := by
  obtain ⟨t, sub, ind, span⟩ := exists_basis_subset F s
  have ht : ¬ t.Countable := by
    intro ht
    have := countable_field_adjoin F ht
    exact hs ((Algebraic.countable (adjoin F t) ℂ).mono fun z hz => mem_acl.mp (span hz))
  have lt : ℵ₀ < #t := by
    rwa [← not_le, mk_le_aleph0_iff, Set.countable_coe_iff]
  obtain ⟨e⟩ : Nonempty (I ↪ t) := show #I ≤ #t from mk_le_aleph0.trans lt.le
  exact ⟨_, fun i => sub (e i).prop, ind.comp e e.injective⟩
theorem isUnit_of_indep {F : Type*} [Field F] [Algebra F ℂ] {a : Matrix ι ι ℂ}
    (ha : AlgebraicIndependent F (fun ij : ι × ι => a ij.1 ij.2)) :
    IsUnit a := by
  let m : Matrix ι ι (MvPolynomial (ι × ι) F) := .of (fun i j => X (i,j))
  have eval (b : Matrix ι ι ℂ) :
      aeval (fun ij : ι × ι => b ij.1 ij.2) m.det = b.det := by
    rw [AlgHom.map_det]
    congr 1
    exact Matrix.ext fun i j => aeval_X _ (i,j)
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h
  have hm : m.det = 0 := ha (by rw [eval, h, map_zero])
  simpa [hm] using eval 1
private abbrev entries (p : GL ι ℂ) (ij : ι × ι) : ℂ := p ij.1 ij.2
private theorem exists_pad (p : GL ι ℂ) {s : Set ℂ} (hs : ¬ s.Countable) :
    ∃ M : GL ι ℂ, (∀ i j, M i j ∈ s) ∧ AlgebraicIndependent ℚ (entries (M*p)) := by
  have : Countable (matrixField ℚ p) :=
    countable_field_adjoin ℚ (Set.countable_range _)
  obtain ⟨a, mem, ha⟩ := exists_indep_in (matrixField ℚ p) (Coord ι Empty) hs
  have u : IsUnit (block a) := isUnit_of_indep (ha.comp Sum.inl Sum.inl_injective)
  refine ⟨u.unit, fun i j => mem (.inl (i,j)), ?_⟩
  exact ai_bot.mp (((translate_indep ha (matrixField_mem ℚ p)).comp
    Sum.inl Sum.inl_injective).mono_base bot_le)
private theorem finite_basis_for
    (K : IntermediateField ℚ ℂ) (S : Set ℂ) {s : Set ℂ}
    (fin : s.Finite) (span : s ⊆ (K.adjoinSet S).acl) :
    ∃ t ⊆ S, t.Finite ∧ AlgebraicIndependent K ((↑) : t → ℂ) ∧
      s ⊆ (K.adjoinSet t).acl := by
  obtain ⟨b, sub, ind, basis⟩ := K.exists_basis_subset' S
  have e : (K.adjoinSet S).acl ≤ (K.adjoinSet b).acl :=
    acl_le_acl.mpr (adjoinSet_le_iff.mpr
      ⟨(le_adjoinSet _ _).trans (le_acl _), basis⟩)
  have h (z) (hz : z ∈ s) : z ∈ (K.adjoinSet (Set.range ((↑) : b → ℂ))).acl := by
    rw [Subtype.range_coe]
    exact e (span hz)
  choose f hf using fun z : s => mem_acl_adjoinSet_range.mp (h z z.prop)
  let t := ⋃ z, Subtype.val '' (f z : Set b)
  have ht : t ⊆ b := by
    apply Set.iUnion_subset
    rintro z _ ⟨a, -, rfl⟩
    exact a.prop
  have := fin.to_subtype
  refine ⟨t, ht.trans sub, Set.finite_iUnion (fun z => (f z).finite_toSet.image _),
    ind.mono ht, fun z hz => ?_⟩
  let i : s := ⟨z,hz⟩
  have sub' : Subtype.val '' (f i : Set b) ⊆ t :=
    Set.subset_iUnion (fun j => Subtype.val '' (f j : Set b)) i
  exact acl_mono (adjoinSet_mono (K := K) le_rfl sub') (hf i)
variable {S : IntermediateField qbar ℂ} {M p : GL ι ℂ} {s : Set ℂ}
private theorem field_le_padded (hm : ∀ i j, M i j ∈ S) :
    (S ⊔ matrixField qbar p).restrictScalars ℚ ≤
      (matrixField ℚ (M*p)).adjoinSet S := by
  rw [← restrictScalars_sup, sup_le_iff]
  refine ⟨fun _ h => subset_adjoinSet _ _ h, ?_⟩
  have hp : matrixField ℚ p ≤ (matrixField ℚ (M*p)).adjoinSet S := by
    nth_rw 1 [← inv_mul_cancel_left M p]
    refine matrixField_mul_le ?_ (le_adjoinSet _ _)
    rw [matrixField_inv]
    exact matrixField_le_iff.mpr fun i j => subset_adjoinSet _ _ (hm i j)
  refine (restrictScalars_adjoin ℚ qbar (Set.range (entries p))).le.trans (adjoin_le_iff.mpr ?_)
  exact Set.union_subset (fun a ha => subset_adjoinSet _ _ (S.algebraMap_mem ⟨a,ha⟩))
    (adjoin_le_iff.mp hp)
private theorem lift_indep_block {s : Set ℂ} (ind : AlgebraicIndependent ℚ (entries p))
    (fin : s.Finite) (alg : s ⊆ ((matrixField ℚ p).adjoinSet S).acl)
    (h : ∀ {ν : Type} [Fintype ν] (z : ν → ℂ), (∀ i, z i ∈ S) →
      ∀ y ∈ s, ∀ (m : ℕ), 0 < m → ∀ a, SameLine a (y ^ m) →
      Witness G (glueCoords p.val z) a → False) :
    ∃ n : ℕ, 0 < n ∧ ∀ (g : GL ι ℂ), g ∈ G → (∀ i j, g i j ∈ qbar) →
      ∃ σ : ℂ ≃ₐ[qbar] ℂ, GeneralLinearGroup.map σ.toAlgHom.toRingHom p = p * g ^ n ∧
        ∀ y ∈ s, SameLine (σ y) y := by
  obtain ⟨t, sub, ft, it, span⟩ := finite_basis_for (matrixField ℚ p) S fin alg
  let := ft.fintype
  let z : t → ℂ := Subtype.val
  let x := glueCoords p.val z
  have ix : AlgebraicIndependent ℚ x :=
    ai_sum_iff.mpr ⟨ind, it⟩
  have le : (matrixField ℚ p).adjoinSet t ≤ argField x := by
    rw [adjoinSet_le_iff, matrixField_le_iff]
    exact ⟨fun i j => subset_adjoin _ _ ⟨Sum.inl (i,j), rfl⟩,
      fun a ha => subset_adjoin _ _ ⟨Sum.inr ⟨a,ha⟩, rfl⟩⟩
  obtain ⟨n, hn, lift⟩ := lift_of_no_witness (G := G) ix p.isUnit fin
    (fun _ hy => mem_acl.mp (acl_mono le (span hy))) (h z fun i => sub i.prop)
  refine ⟨n, hn, fun g hg hg' => ?_⟩
  obtain ⟨σ, hσ, lines⟩ := lift g hg hg'
  exact ⟨σ, Units.ext (congrArg block hσ), lines⟩
theorem lift_matrix_of_no_witness
    (hS : ¬ (S : Set ℂ).Countable)
    (hy : IsAlgebraic ↥(S ⊔ matrixField qbar p) y)
    (h : ∀ M : GL ι ℂ, (∀ i j, M i j ∈ S) →
      ∀ {ν : Type} [Fintype ν] (z : ν → ℂ), (∀ i, z i ∈ S) →
      ∀ c ∈ S, ∀ m : ℕ, Witness G (glueCoords (M*p).val z) (c * y ^ m) → False)
    (fin : s.Finite) (small : s ⊆ S) :
    ∃ n : ℕ, 0 < n ∧ ∀ (g : GL ι ℂ), g ∈ G → (∀ i j, g i j ∈ qbar) →
      ∃ σ : ℂ ≃ₐ[qbar] ℂ, GeneralLinearGroup.map σ.toAlgHom.toRingHom p = p * g ^ n ∧
        SameLine (σ y) y ∧ ∀ a ∈ s, σ a = a := by
  obtain ⟨M, hm, ind⟩ := exists_pad p hS
  let t := s ∪ Set.range (entries M)
  let u := t ∪ (· + 1) '' t
  have ft := fin.union (Set.finite_range (entries M))
  have fu : (insert y u).Finite := (ft.union (ft.image _)).insert _
  have st : t ⊆ S := Set.union_subset small (Set.range_subset_iff.mpr fun i => hm i.1 i.2)
  have su : u ⊆ S := Set.union_subset st (Set.image_subset_iff.mpr
    fun _ ha => add_mem (st ha) (one_mem _))
  have alg : insert y u ⊆ ((matrixField ℚ (M*p)).adjoinSet S).acl := by
    rintro _ (rfl|ha)
    · exact acl_mono (field_le_padded hm) (mem_acl.mpr hy)
    · exact le_acl _ (subset_adjoinSet _ _ (su ha))
  obtain ⟨n, hn, lift⟩ := lift_indep_block (G := G) ind fu alg (by
    intro ν _ z hz b hb m _ a ha
    obtain ⟨c, hc, -, rfl⟩ := ha
    have cs : c ∈ S := S.algebraMap_mem ⟨c,hc⟩
    rcases hb with (rfl|hb)
    · exact h M hm z hz c cs m
    · simpa only [pow_zero, mul_one] using
        h M hm z hz _ (mul_mem cs (pow_mem (su hb) m)) 0)
  refine ⟨n, hn, fun g hg hg' => ?_⟩
  obtain ⟨σ, hp, lines⟩ := lift g hg hg'
  have fixed (a) (ha : a ∈ t) : σ a = a :=
    SameLine.eq_of_add_one σ (lines _ (.inr (.inl ha)))
      (lines _ (.inr (.inr ⟨_,ha,rfl⟩)))
  refine ⟨σ, ?_, lines _ (.inl rfl), fun a ha => fixed a (.inl ha)⟩
  have hM : GeneralLinearGroup.map σ.toAlgHom.toRingHom M = M :=
    Units.ext (Matrix.ext fun i j => fixed (M i j) (.inr ⟨(i,j), rfl⟩))
  rwa [map_mul, hM, mul_assoc, mul_right_inj] at hp
end
end OAI.NumberTheory.Transcendence.Exponential.Displacement
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Fields.Disjoint ===
section
section
noncomputable section
universe u
namespace IntermediateField
open OAI.NumberTheory.Transcendence.Fields Set Module Cardinal
variable {F : Type*} {E : Type u} [Field F] [Field E] [Algebra F E]
    {K L A B C : IntermediateField F E} {ι : Type*} {a : ι → E}
public def AlgebraicDisjoint (A B : IntermediateField F E) : Prop :=
  ∀ ⦃I : Type u⦄ ⦃x : I → E⦄, AlgebraicIndependent F x → (∀ i, x i ∈ A) →
    AlgebraicIndependent B x
theorem AlgebraicDisjoint.ai (h : A.AlgebraicDisjoint B) (ha : AlgebraicIndependent F a)
    (hm : ∀ i, a i ∈ A) : AlgebraicIndependent B a :=
  (h ha.coe_range (by rintro ⟨_, i, rfl⟩; exact hm i)).comp (Set.rangeFactorization a)
    (fun _ _ e => ha.injective (congrArg Subtype.val e))
theorem AlgebraicDisjoint.mono (h : A.AlgebraicDisjoint B) (hK : K ≤ A) (hL : L ≤ B) :
    K.AlgebraicDisjoint L :=
  fun _ _ ha hm => (h ha (fun i => hK (hm i))).mono_base hL
theorem LinearDisjoint.li (h : A.LinearDisjoint B) (ha : LinearIndependent F a)
    (hm : ∀ i, a i ∈ A) : LinearIndependent B a :=
  h.linearIndependent_left (a := fun i => ⟨_, hm i⟩)
    (LinearIndependent.of_comp A.val.toLinearMap ha)
open MvPolynomial in
theorem ai_iff_li_monomials :
    AlgebraicIndependent F a ↔
      LinearIndependent F (fun m : ι →₀ ℕ => m.prod fun i n => a i ^ n) := by
  let f := (aeval a).toLinearMap (R := F)
  let b := basisMonomials ι F
  have he : f ∘ b = (fun m => m.prod fun i n => a i ^ n) := by
    ext m
    simp [b, f, coe_basisMonomials, aeval_monomial]
  rw [← he]
  refine ⟨fun h => b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr h), fun h => ?_⟩
  have := Submodule.range_ker_disjoint h
  rw [b.span_eq, disjoint_iff, top_inf_eq] at this
  exact (LinearMap.ker_eq_bot.mp this)
theorem LinearDisjoint.algebraicDisjoint (h : A.LinearDisjoint B) : A.AlgebraicDisjoint B := by
  intro I x hx hm
  rw [ai_iff_li_monomials] at hx ⊢
  refine h.li hx fun m => ?_
  exact prod_mem fun i _ => pow_mem (hm i) _
section
variable [CharZero E]
theorem algebraicDisjoint_iff :
    A.AlgebraicDisjoint B ↔ Disjoint (dSpan F (A : Set E)) (dSpan F (B : Set E)) := by
  constructor
  · intro h
    obtain ⟨t, ht, hi, hs⟩ := exists_basis_subset F (A : Set E)
    have := (ai_field_iff.mp (h hi (fun x => ht x.2))).2
    rw [Subtype.range_coe] at this
    exact this.mono_left (dSpan_le_iff.mpr hs)
  intro h I x hx hm
  exact ai_field_iff.mpr ⟨hx, h.mono_left (dSpan_mono (range_subset_iff.mpr hm))⟩
namespace AlgebraicDisjoint
theorem symm (h : A.AlgebraicDisjoint B) : B.AlgebraicDisjoint A :=
  algebraicDisjoint_iff.mpr (algebraicDisjoint_iff.mp h).symm
theorem acl (h : A.AlgebraicDisjoint B) : A.acl.AlgebraicDisjoint B.acl := by
  simpa only [algebraicDisjoint_iff, dSpan_acl] using h
theorem of_ai (ha : AlgebraicIndependent B a) (hs : A ≤ (adjoin F (range a)).acl) :
    A.AlgebraicDisjoint B :=
  algebraicDisjoint_iff.mpr ((ai_field_iff.mp ha).2.mono_left (dSpan_le_iff.mpr hs))
theorem of_ai_adjoin (ha : AlgebraicIndependent B a) :
    (IntermediateField.adjoin F (range a)).AlgebraicDisjoint B :=
  of_ai ha (le_acl _)
theorem liftDeriv (h : A.AlgebraicDisjoint B) (d : Derivation F B B) :
    ∃ d' : Derivation F E E, (∀ x : B, d' x = d x) ∧ ∀ x ∈ A, d' x = 0 := by
  obtain ⟨t, ht, hi, hs⟩ := exists_basis_subset F (A : Set E)
  obtain ⟨d', hd, hv⟩ := OAI.NumberTheory.Transcendence.FieldDerivation.extend_derivation
    (h hi (fun x => ht x.2)) d (fun _ => 0)
  exact ⟨d', hd, fun x hx => OAI.NumberTheory.Transcendence.FieldDerivation.deriv_zero_of_isAlgebraic_adjoin
    (mem_acl.mp (hs hx)) (fun y hy => hv ⟨y, hy⟩)⟩
theorem coeff_alg (h : A.AlgebraicDisjoint B) (ha : LinearIndependent B a)
    (hm : ∀ i, a i ∈ A) (s : Finset ι) (c : ι → B)
    (hc : ∑ i ∈ s, c i • a i ∈ A) :
    ∀ i ∈ s, IsAlgebraic F (c i) := by
  intro i hi
  refine OAI.NumberTheory.Transcendence.FieldDerivation.isAlgebraic_iff_deriv_zero.mpr fun d => ?_
  obtain ⟨d', hB, hA⟩ := h.liftDeriv d
  apply linearIndependent_iff'.mp ha s (fun j => d (c j)) _ i hi
  rw [← hA _ hc, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (d (c j) : E) * a j = d' ((c j : E) * a j)
  rw [d'.leibniz, hB, hA _ (hm j)]
  simp [mul_comm]
theorem span_alg (h : A.AlgebraicDisjoint B) {s : Set E} (hs : s ⊆ A)
    {x : E} (hx : x ∈ A) (hxs : x ∈ Submodule.span B s) :
    x ∈ Submodule.span ↥(B ⊓ algebraicClosure F E) s := by
  obtain ⟨t, ht, he, hi⟩ := exists_linearIndependent B s
  rw [← he, ← Subtype.range_coe (s := t)] at hxs
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hxs
  refine Submodule.sum_mem _ fun i hi' => ?_
  have hc := (h.coeff_alg hi (fun j => hs (ht j.2)) _ _ hx i hi').isIntegral
  have hm : (c i : E) ∈ B ⊓ algebraicClosure F E :=
    ⟨(c i).2, mem_algebraicClosure_iff.mpr (hc.map B.val).isAlgebraic⟩
  exact (Submodule.span ↥(B ⊓ algebraicClosure F E) s).smul_mem ⟨_, hm⟩ (Submodule.subset_span (ht i.2))
theorem li_of_li_alg (h : A.AlgebraicDisjoint B)
    (ha : LinearIndependent ↥(B ⊓ algebraicClosure F E) a) (hm : ∀ i, a i ∈ A) :
    LinearIndependent B a := by
  rw [linearIndependent_iff_notMem_span] at ha ⊢
  refine fun i hx => ha i (h.span_alg ?_ (hm i) hx)
  rintro _ ⟨j, -, rfl⟩
  exact hm j
theorem ld_of_ld_alg (h : A.AlgebraicDisjoint B)
    (halg : A.LinearDisjoint ↥(B ⊓ algebraicClosure F E)) : A.LinearDisjoint B := by
  let b := Module.Free.chooseBasis F A
  apply LinearDisjoint.of_basis_left b
  exact h.li_of_li_alg (halg.linearIndependent_left b.linearIndependent) fun i => (b i).2
theorem linearDisjoint [IsAlgClosed F] (h : A.AlgebraicDisjoint B) : A.LinearDisjoint B := by
  apply h.ld_of_ld_alg
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure F E), inf_bot_eq]
  exact LinearDisjoint.bot_right _
end AlgebraicDisjoint
theorem linearDisjoint_iff_algPart :
    A.LinearDisjoint B ↔ A.AlgebraicDisjoint B ∧
      (A ⊓ algebraicClosure F E).LinearDisjoint ↥(B ⊓ algebraicClosure F E) :=
  ⟨fun h => ⟨h.algebraicDisjoint, h.of_le inf_le_left inf_le_left⟩, fun ⟨h, h'⟩ =>
    h.ld_of_ld_alg ((h.symm.mono inf_le_left le_rfl).ld_of_ld_alg h'.symm).symm⟩
theorem ad_iff_ld [IsAlgClosed F] : A.AlgebraicDisjoint B ↔ A.LinearDisjoint B :=
  ⟨AlgebraicDisjoint.linearDisjoint, LinearDisjoint.algebraicDisjoint⟩
theorem LinearDisjoint.acl [IsAlgClosed F] (h : A.LinearDisjoint B) :
    A.acl.LinearDisjoint B.acl :=
  h.algebraicDisjoint.acl.linearDisjoint
end
public def supOver (K A : IntermediateField F E) : IntermediateField K E :=
  extendScalars (show K ≤ K ⊔ A from le_sup_left)
theorem supOver_eq (K A : IntermediateField F E) :
    supOver K A = adjoin K (A : Set E) := by
  ext x
  change x ∈ K ⊔ A ↔ x ∈ K.adjoinSet _
  rw [adjoinSet_coe]
theorem supOver_of_le (h : K ≤ A) : supOver K A = extendScalars h := by
  ext x
  change x ∈ K ⊔ A ↔ x ∈ A
  rw [sup_of_le_right h]
public def RelAD (K A B : IntermediateField F E) : Prop :=
  (supOver K A).AlgebraicDisjoint (supOver K B)
public def RelLD (K A B : IntermediateField F E) : Prop :=
  (supOver K A).LinearDisjoint (supOver K B)
theorem RelLD.symm (h : RelLD K A B) : RelLD K B A :=
  LinearDisjoint.symm h
theorem RelLD.li (h : RelLD K A B) (ha : LinearIndependent K a)
    (hm : ∀ i, a i ∈ K ⊔ A) : LinearIndependent ↥(K ⊔ B) a :=
  LinearDisjoint.li (B := supOver K B) h ha hm
theorem RelLD.ad (h : RelLD K A B) : RelAD K A B :=
  LinearDisjoint.algebraicDisjoint h
variable [CharZero E]
theorem RelAD.ld [IsAlgClosed K] (h : RelAD K A B) : RelLD K A B :=
  AlgebraicDisjoint.linearDisjoint h
theorem relAD_iff_dSpan :
    RelAD K A B ↔ Disjoint (dSpan K (A : Set E)) (dSpan K (B : Set E)) := by
  rw [RelAD, algebraicDisjoint_iff, supOver_eq, supOver_eq, dSpan_adjoin, dSpan_adjoin]
namespace RelAD
theorem symm (h : RelAD K A B) : RelAD K B A :=
  AlgebraicDisjoint.symm h
theorem ai' (h : RelAD K A B) (ha : AlgebraicIndependent K a)
    (hm : ∀ i, a i ∈ (K ⊔ A).acl) : AlgebraicIndependent ↥(K ⊔ B) a := by
  change AlgebraicIndependent (supOver K B) _
  have h' := AlgebraicDisjoint.acl h
  apply ai_acl_iff.mp
  exact h'.ai ha hm
theorem ai (h : RelAD K A B) (ha : AlgebraicIndependent K a)
    (hm : ∀ i, a i ∈ A) : AlgebraicIndependent ↥(K ⊔ B) a :=
  h.ai' ha fun i => (le_sup_right.trans (le_acl _)) (hm i)
theorem of_ai (ha : AlgebraicIndependent ↥(K ⊔ B) a)
    (hm : A ≤ (K.adjoinSet (range a)).acl) : RelAD K A B := by
  change AlgebraicIndependent (supOver K B) _ at ha
  apply AlgebraicDisjoint.of_ai ha
  rw [supOver_eq]
  exact adjoin_le_iff.mpr hm
theorem mk (h : ∀ {I : Type u} {x : I → E}, AlgebraicIndependent K x →
    (∀ i, x i ∈ A) → AlgebraicIndependent ↥(K ⊔ B) x) : RelAD K A B := by
  obtain ⟨_, _, hi, hm, hs, _⟩ := exists_rel_basis K A
  exact of_ai (h hi hm) hs
theorem contract (h : RelAD K A B) (hK : K ≤ L.acl)
    (hB : L ⊔ C ≤ (K ⊔ B).acl) : RelAD L A C :=
  mk fun ha hm => (ai_acl_iff.mpr (h.ai ((ai_acl_iff.mpr ha).mono_base hK) hm)).mono_base hB
theorem mono_right (h : RelAD K A B) (hC : C ≤ (K ⊔ B).acl) : RelAD K A C :=
  h.contract K.le_acl (sup_le (le_sup_left.trans (le_acl _)) hC)
theorem mono' (h : RelAD K A B) {A' B' : IntermediateField F E}
    (hA : A' ≤ (K ⊔ A).acl) (hB : B' ≤ (K ⊔ B).acl) : RelAD K A' B' :=
  ((h.mono_right hB).symm.mono_right hA).symm
theorem mono (h : RelAD K A B) {A' B' : IntermediateField F E}
    (hA : A' ≤ A) (hB : B' ≤ B) : RelAD K A' B' :=
  h.mono' (hA.trans (le_sup_right.trans (le_acl _)))
    (hB.trans (le_sup_right.trans (le_acl _)))
theorem sup_iff : RelAD K A (B ⊔ C) ↔ RelAD K A B ∧ RelAD (K ⊔ B) A C := by
  refine ⟨fun h => ⟨h.mono le_rfl le_sup_left, h.contract ?_ ?_⟩, fun ⟨h, h'⟩ => ?_⟩
  · exact le_sup_left.trans (le_acl _)
  · rw [sup_assoc]; exact le_acl _
  · refine mk fun ha hm => ?_
    rw [← sup_assoc]
    exact h'.ai (h.ai ha hm) hm
theorem of_le (h : B ≤ K.acl) : RelAD K A B :=
  mk fun ha _ => (ai_acl_iff.mpr ha).mono_base (sup_le K.le_acl h)
theorem inf_le (h : RelAD K A B) : (K ⊔ A).acl ⊓ (K ⊔ B).acl ≤ K.acl := by
  rintro x ⟨hx, hx'⟩
  rw [mem_acl]
  by_contra hn
  have hx0 : AlgebraicIndependent K (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.mpr hn
  exact algebraicIndependent_unique_type_iff.mp (h.ai' hx0 (fun _ => hx)) (mem_acl.mp hx')
theorem degree (h : RelAD K A B) : (K ⊔ B).relDegree A = K.relDegree A := by
  obtain ⟨I, x, hi, hm, hs, he⟩ := exists_rel_basis K A
  rw [he]
  exact relDegree_of_basis (h.ai hi hm)
    (fun i => (le_sup_right.trans (le_acl _)) (hm i))
    (hs.trans (acl_mono (adjoinSet_mono le_sup_left subset_rfl)))
theorem of_degree (h : K.relDegree A ≤ (K ⊔ B).relDegree A) (fin : K.relDegree A < ℵ₀) :
    RelAD K A B := by
  obtain ⟨I, x, hi, hm, hs, he⟩ := exists_rel_basis K A
  rw [he] at fin h
  have := mk_lt_aleph0_iff.mp fin
  exact of_ai (ai_of_le_relDegree (h.trans (relDegree_le
    (hs.trans (acl_mono ((adjoinSet_mono le_sup_left subset_rfl).trans le_sup_right)))))) hs
end RelAD
theorem relAD_bot : RelAD ⊥ A B ↔ A.AlgebraicDisjoint B := by
  constructor
  · intro h I a ha hm
    rw [← bot_sup_eq B]
    exact h.ai (ai_bot.mpr ha) hm
  · intro h
    refine RelAD.mk fun ha hm => ?_
    rw [bot_sup_eq]
    exact h (ai_bot.mp ha) hm
theorem relAD_iSup {I : Type*} [Nonempty I] {B : I → IntermediateField F E}
    (hB : Directed (· ≤ ·) B) :
    RelAD K A (iSup B) ↔ ∀ i, RelAD K A (B i) := by
  refine ⟨fun h i => h.mono le_rfl (le_iSup ..), fun h => RelAD.mk fun ha hm => ?_⟩
  rw [sup_iSup, ai_iSup]
  · exact fun i => (h i).ai ha hm
  intro i j
  obtain ⟨k, hi, hj⟩ := hB i j
  exact ⟨k, sup_le_sup le_rfl hi, sup_le_sup le_rfl hj⟩
theorem relAD_map {E' : Type*} [Field E'] [Algebra F E'] (f : E →ₐ[F] E') :
    RelAD (K.map f) (A.map f) (B.map f) ↔ RelAD K A B := by
  have : CharZero E' := ⟨fun _ _ h =>
    (Nat.cast_injective (R := E)) (f.injective (by rw [map_natCast, map_natCast]; exact h))⟩
  constructor
  · intro h
    refine RelAD.mk fun ha hm => (ai_map_iff f).mp ?_
    rw [map_sup]
    exact h.ai ((ai_map_iff f).mpr ha) fun i => ⟨_, hm i, rfl⟩
  · intro h
    apply RelAD.mk
    intro I a ha hm
    choose x hx he using hm
    have he' : f ∘ x = a := funext he
    subst a
    rw [← map_sup]
    exact (ai_map_iff f).mpr (h.ai ((ai_map_iff f).mp ha) hx)
end IntermediateField
namespace MvPolynomial
theorem exists_basisExpansion {R S ι J : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] (b : Module.Basis J R S) (p : MvPolynomial ι S) :
    ∃ (t : Finset J) (q : J → MvPolynomial ι R),
      p = ∑ j ∈ t, map (algebraMap R S) (q j) * C (b j) := by
  let : Algebra (MvPolynomial ι R) (MvPolynomial ι S) :=
    (map (algebraMap R S)).toAlgebra
  let U := Submodule.span (MvPolynomial ι R)
    (Set.range (fun j => C (b j) : J → MvPolynomial ι S))
  have hp : p ∈ U := by
    induction p using induction_on with
    | C x =>
      have hx : x ∈ Submodule.span R (Set.range b) := by rw [b.span_eq]; trivial
      induction hx using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨j, rfl⟩ := hx
        exact Submodule.subset_span ⟨j, rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul r x _ hx =>
        rw [Algebra.smul_def, map_mul, ← map_C]
        exact U.smul_mem (C r) hx
    | add _ _ hp hq => exact add_mem hp hq
    | mul_X p i hp =>
      rw [mul_comm, ← map_X (algebraMap R S)]
      exact U.smul_mem (X i) hp
  obtain ⟨q, h⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp
  exact ⟨q.support, q, h.symm⟩
end MvPolynomial
namespace IntermediateField
open MvPolynomial
variable {F E : Type*} [Field F] [Field E] [Algebra F E]
    {A : IntermediateField F E} {ι : Type*} {a : ι → E}
theorem LinearDisjoint.ker_aeval {L : Type*} [Field L] [Algebra F L] [Algebra L E]
    [IsScalarTower F L E] (h : A.LinearDisjoint L) (hm : ∀ i, a i ∈ A) :
    RingHom.ker (aeval (R := L) a) =
      (RingHom.ker (aeval a)).map (MvPolynomial.map (algebraMap F L)) := by
  let b := Module.Free.chooseBasis F L
  have he (p : MvPolynomial ι F) : aeval a p ∈ A := by
    let x : ι → A := fun i => ⟨_, hm i⟩
    change aeval (algebraMap A E ∘ x) p ∈ A
    rw [aeval_algebraMap_apply]
    exact (aeval x p).2
  apply le_antisymm
  · intro p hp
    obtain ⟨t, q, rfl⟩ := exists_basisExpansion b p
    simp only [RingHom.mem_ker, map_sum, map_mul, aeval_map_algebraMap, aeval_C] at hp
    have hq := linearIndependent_iff'.mp (h.linearIndependent_right' b.linearIndependent) t
      (fun j => ⟨_, he (q j)⟩) hp
    refine sum_mem fun j hj => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
    exact congrArg Subtype.val (hq j hj)
  · rw [Ideal.map_le_iff_le_comap]
    intro p hp
    rw [Ideal.mem_comap, RingHom.mem_ker, aeval_map_algebraMap]
    exact RingHom.mem_ker.mp hp
theorem RelLD.ld {K B : IntermediateField F E} (h : RelLD K A B)
    {A' B' : IntermediateField K E} (hA : A' ≤ supOver K A) (hB : B' ≤ supOver K B) :
    A'.LinearDisjoint B' :=
  LinearDisjoint.of_le h hA hB
theorem RelLD.ker_aeval {K B : IntermediateField F E}
    (h : RelLD K A B) (hK : K ≤ B) (hm : ∀ i, a i ∈ A) :
    RingHom.ker (aeval (R := B) a) =
      (RingHom.ker (aeval a)).map (MvPolynomial.map (inclusion hK).toRingHom) := by
  have hp := h.ld le_rfl (supOver_of_le hK).ge
  exact hp.ker_aeval (a := a) (fun i => (show A ≤ K ⊔ A from le_sup_right) (hm i))
end IntermediateField
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Fields.Linear ===
section
noncomputable section
namespace AlgebraicIndependent
open Set OAI.NumberTheory.Transcendence Fields
variable {F E : Type*} [Field F] [Field E] [CharZero E] [Algebra F E]
    {ι ι' : Type*} {x : ι → E} {y : ι' → E}
theorem of_linearIndependent {K : Type*} [Field K] [Algebra K E] [Algebra K F]
    [IsScalarTower K F E]
    (h : AlgebraicIndependent F x) (hli : LinearIndependent K y)
    (hmem : ∀ i, y i ∈ Submodule.span K (range x)) :
    AlgebraicIndependent F y := by
  rw [FieldDerivation.algebraicIndependent_iff_deriv]
  intro z
  obtain ⟨g,hg⟩ := exists_linearMap hli z
  obtain ⟨d,hd⟩ := exists_derivation h (g ∘ x)
  refine ⟨d,fun i => ?_⟩
  rw [← hg i]
  apply LinearMap.eqOn_span (f := d.toLinearMap.restrictScalars K) _ (hmem i)
  rintro _ ⟨j,rfl⟩
  exact hd j
end AlgebraicIndependent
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

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Braid.Clean ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid
open MatrixApprox
open scoped Classical in
public def Ported {X I M Z K R : Type}
    (slot : M → K) (read : K → I → R) (b : ℝ)
    (g : X → Matrix (I × M × Z) (I × M × Z) ℂ) : Prop :=
  ∃ (P : Type) (_ : Fintype P) (_ : Nonempty P), logCard P ≤ b ∧
  ∃ (U : P → X → R → Matrix M M ℂ) (V : P → Matrix Z Z ℂ),
    ∀ x i' m' z' i m z, g x (i', m', z') (i, m, z) =
      if i' = i ∧ slot m' = slot m then
        ∑ p, U p x (read (slot m) i) m' m * V p z' z
      else 0
public def CleanNear (s n : ℕ) (a N r h : ℝ)
    {S X Y : Type} [Fintype S] (ga : X → Matrix S S ℂ) (gb : Y → Matrix S S ℂ) : Prop :=
  ∃ (I M Z K : Type) (_ : Fintype I) (_ : Fintype M) (_ : Fintype Z)
      (slot : M → K) (L : Mask n I K),
    logCard I ≤ N * (1 + (s : ℝ) ^ (-30 : ℤ)) ∧
    logCard M ≤ N / (s : ℝ)^30 ∧
    L.Valid s a N ∧
    ∃ (A : X → Matrix (I × M × Z) (I × M × Z) ℂ)
      (B : Y → Matrix (I × M × Z) (I × M × Z) ℂ)
      (g₀ g₁ g₂ : Coord (I × M × Z) S ℂ),
      Ported slot L.front (√N / (s : ℝ)^30) A ∧
      Ported (fun _ => ()) (fun _ => L.back) (√N / (s : ℝ)^30) B ∧
      (∀ x, Near r h (ga x) (g₁.inv * A x * g₀.mat)) ∧
      (∀ y, Near r h (gb y) (g₂.inv * B y * g₁.mat))
end OAI.NumberTheory.Transcendence.Exponential.Braid
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Braid.Slip ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid
public structure Slip (n : ℕ) where
  t : ℕ
  H : ℕ
  [nz_t : NeZero t]
  [nz_H : NeZero H]
  lo : n ≤ t^2 * H
  hi : t^2 * H ≤ n + H
namespace Slip
public noncomputable instance _inst_fa91_nz_t_1 : ∀ {n : ℕ} (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Slip n), NeZero.{0} self.t := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Slip.nz_t
public noncomputable instance _inst_fa91_nz_H_2 : ∀ {n : ℕ} (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Slip n), NeZero.{0} self.H := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Slip.nz_H
public abbrev Digit (n : ℕ) := ZMod n × ZMod n
variable {n : ℕ} (s : Slip n)
public def L := s.t * s.H
public def span := s.L + 3*s.H
public instance : NeZero s.L := by unfold L; infer_instance
public instance : NeZero s.span := ⟨by
  unfold span
  have := NeZero.ne s.L
  omega⟩
public abbrev Coarse := Fin s.t × Fin (s.t^2)
public abbrev Front := s.Coarse × Fin s.span
public abbrev Last := Fin (s.t^2) × Fin (s.t * s.span)
public abbrev Chord := Fin s.H
theorem card_front : Nat.card s.Front = s.t^2 * (s.t * s.span) := by
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin, Nat.card_fin]
  ring
theorem card_last : Nat.card s.Last = Nat.card s.Front := by
  rw [card_front, Nat.card_prod, Nat.card_fin, Nat.card_fin]
variable [NeZero n]
private def block (x : ZMod n) : Fin s.t :=
  ⟨x.val / s.L, (Nat.div_lt_iff_lt_mul (NeZero.pos s.L)).mpr <| by
    have e : s.t * s.L = s.t^2 * s.H := by unfold L; ring
    exact (x.val_lt.trans_le s.lo).trans_eq e.symm⟩
private def low (x : ZMod n) : Fin s.L :=
  ⟨x.val % s.L, Nat.mod_lt _ (NeZero.pos _)⟩
private theorem block_low (x : ZMod n) :
    (s.L : ZMod n) * (s.block x).val + (s.low x).val = x := by
  rw [← Nat.cast_mul, ← Nat.cast_add]
  change ((↑(s.L * (x.val / s.L) + x.val % s.L)) : ZMod n) = x
  rw [Nat.div_add_mod, ZMod.natCast_zmod_val]
private def key (y : ZMod n) : Fin (s.t^2) :=
  ⟨y.val / s.H, (Nat.div_lt_iff_lt_mul (NeZero.pos s.H)).mpr (y.val_lt.trans_le s.lo)⟩
private def lo₂ (y : ZMod n) : Fin s.H :=
  ⟨y.val % s.H, Nat.mod_lt _ (NeZero.pos _)⟩
private theorem key_lo (y : ZMod n) :
    (s.H : ZMod n) * (s.key y).val + (s.lo₂ y).val = y := by
  rw [← Nat.cast_mul, ← Nat.cast_add]
  exact Eq.trans (congrArg _ (Nat.div_add_mod _ _)) (ZMod.natCast_zmod_val _)
private def shift (k : Fin (s.t^2)) (b : ZMod n) : ℕ :=
  (s.lo₂ b).val +
    if s.t^2 ≤ k.val + (s.key b).val then s.t^2 * s.H - n else 0
private theorem shift_lt (k : Fin (s.t^2)) (b : ZMod n) :
    s.shift k b < 2*s.H := by
  have h := s.hi
  unfold shift
  split <;> omega
private theorem shifted (y b : ZMod n) :
    (s.H : ZMod n) * (s.key y + s.key b).val + (s.lo₂ y).val + s.shift (s.key y) b =
      y + b := by
  calc
    _ = (s.H : ZMod n) * (s.key y).val + (s.lo₂ y).val +
        ((s.H : ZMod n) * (s.key b).val + (s.lo₂ b).val) := by
      rw [shift, Fin.val_add_eq_ite]
      split
      · rename_i h
        rw [Nat.cast_sub h, Nat.cast_add, Nat.cast_add, Nat.cast_sub s.lo,
          ZMod.natCast_self, Nat.cast_mul]
        ring
      · rw [Nat.cast_add, Nat.add_zero]
        ring
    _ = _ := by rw [key_lo, key_lo]
variable (x m : Digit n)
private def coarse : s.Coarse :=
  (s.block (x.1 + m.1), s.key x.2 + s.key m.2)
private def i : Fin s.L := s.low (x.1 + m.1)
public def v : s.Chord := s.lo₂ x.2
private def b : ℕ := s.shift (s.key x.2) m.2
private def u : ℕ :=
  ((s.L : ZMod n) * (s.coarse x m).1.val - m.1).val
private theorem masked_first :
    (s.L : ZMod n) * (s.coarse x m).1.val + (s.i x m).val = x.1 + m.1 :=
  s.block_low _
private theorem unrotate :
    (s.u x m : ZMod n) + (s.i x m).val = x.1 := by
  rw [u, ZMod.natCast_zmod_val, sub_add_eq_add_sub, masked_first, add_sub_cancel_right]
public def oa : s.Front :=
  (s.coarse x m,
    ⟨(s.i x m).val + 3*s.H - ((s.v x).val + s.b x m), by
      exact (Nat.sub_le _ _).trans_lt (Nat.add_lt_add_right (s.i x m).isLt _)⟩)
private theorem oa_eq :
    (s.oa x m).2.val + ((s.v x).val + s.b x m) = (s.i x m).val + 3*s.H := by
  have hb : s.b x m < 2*s.H := s.shift_lt _ _
  have hv : (s.v x).val < s.H := (s.v x).isLt
  exact Nat.sub_add_cancel (by omega)
public def ra : s.Front :=
  (s.coarse x m, ⟨(s.i x m).val, (s.i x m).isLt.trans_le (Nat.le_add_right ..)⟩)
public def rt : s.Last :=
  (s.key x.2, ⟨s.u x m + (s.i x m).val + (s.v x).val, by
    have hu : s.u x m < n := ZMod.val_lt _
    have hv : (s.v x).val < s.H := (s.v x).isLt
    have hl : s.H ≤ s.L := Nat.le_mul_of_pos_left _ (NeZero.pos _)
    have hr : s.t * s.span = s.t^2 * s.H + 3*s.L := by unfold span L; ring
    have := s.lo
    omega⟩)
public def read (p q : s.Front) : Digit n :=
  (s.L * (p.1.1.val : ZMod n) + q.2.val,
   s.H * (p.1.2.val : ZMod n) + (q.2.val + (↑(3*s.H : ℕ) : ZMod n) - p.2.val))
public def recover (p : s.Chord) (q : s.Last) : Digit n :=
  ((q.2.val : ZMod n) - p.val, s.H * (q.1.val : ZMod n) + p.val)
theorem read_ok :
    s.read (s.oa x m) (s.ra x m) = x + m := by
  refine Prod.ext (s.masked_first x m) ?_
  change s.H * ((s.key x.2 + s.key m.2).val : ZMod n) +
      ((s.i x m).val + (↑(3*s.H : ℕ) : ZMod n) - (s.oa x m).2.val) = x.2 + m.2
  rw [← Nat.cast_add, ← oa_eq, Nat.cast_add, add_sub_cancel_left, Nat.cast_add,
    ← add_assoc]
  exact s.shifted x.2 m.2
theorem recover_ok : s.recover (s.v x) (s.rt x m) = x := by
  refine Prod.ext ?_ (s.key_lo _)
  change ((↑(s.u x m + (s.i x m).val + (s.v x).val) : ZMod n)) - (s.v x).val = _
  rw [Nat.cast_add, add_sub_cancel_right, Nat.cast_add]
  exact s.unrotate x m
private def atO : ℝ :=
  (↑(s.i x m).val : ℝ)^2 + (↑(s.v x).val : ℝ)^2 + 2 * (s.v x).val * s.u x m
private def atR : ℝ :=
  (↑(s.i x m).val : ℝ)^2 + (↑(s.v x).val : ℝ)^2 - 2 * (s.i x m).val * s.b x m
private def atA (p q : s.Front) : ℝ :=
  -2 * ((p.2.val : ℝ) - 3 * s.H) * q.2.val
private def atT (p : s.Chord) (q : s.Last) : ℝ :=
  -2 * p.val * q.2.val
private theorem key_eq {x y m : Digit n}
    (hc : s.coarse x m = s.coarse y m) : s.key x.2 = s.key y.2 :=
  add_right_cancel (congrArg Prod.snd hc)
private def gap (x y m : Digit n) : ℝ :=
  ((s.i x m).val - ((s.i y m).val : ℝ))^2 +
  ((s.v x).val - ((s.v y).val : ℝ))^2
private theorem scores_add (x y m : Digit n) (hc : s.coarse x m = s.coarse y m) :
    s.atO x m + s.atR y m + s.atA (s.oa x m) (s.ra y m) + s.atT (s.v x) (s.rt y m) =
      s.gap x y m := by
  have hb : s.b y m = s.b x m := by unfold b; rw [s.key_eq hc]
  have hu : s.u x m = s.u y m := by unfold u; rw [hc]
  unfold atO atR atA atT gap
  have he := congrArg (Nat.cast (R := ℝ)) (s.oa_eq x m)
  push_cast at he
  rw [hb, hu, eq_sub_of_add_eq he]
  simp only [ra, rt, Nat.cast_add]
  ring
private theorem gap_pos {x y m : Digit n} (hc : s.coarse x m = s.coarse y m)
    (hne : x ≠ y) : 0 < s.gap x y m := by
  unfold gap
  refine lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) ?_
  intro h
  obtain ⟨hi,hv⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h.symm
  have hi' : (s.i x m).val = (s.i y m).val :=
    Nat.cast_injective (sub_eq_zero.mp (sq_eq_zero_iff.mp hi))
  have hv' : (s.lo₂ x.2).val = (s.lo₂ y.2).val :=
    Nat.cast_injective (sub_eq_zero.mp (sq_eq_zero_iff.mp hv))
  apply hne
  apply Prod.ext
  · apply add_right_cancel (b := m.1)
    rw [← s.masked_first x m, ← s.masked_first y m, hc, hi']
  · rw [← s.key_lo x.2, ← s.key_lo y.2, hv', s.key_eq hc]
open Filter Topology
private def monom (t score : ℝ) : ℂ := Real.exp (-t * score)
private theorem monom_add (t a b : ℝ) : monom t (a+b) = monom t a * monom t b := by
  simp [monom, mul_add, Real.exp_add]
public def kernelO (t : ℝ) (x m : Digit n) := monom t (s.atO x m)
public def kernelR (t : ℝ) (y m : Digit n) := monom t (s.atR y m)
public def kernelA (t : ℝ) (a : Digit n) (p q : s.Front) :=
  if p.1 = q.1 ∧ a = s.read p q then monom t (s.atA p q) else 0
public def kernelT (t : ℝ) (z : Digit n) (p : s.Chord) (q : s.Last) :=
  if z = s.recover p q then monom t (s.atT p q) else 0
private theorem vanish {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t => monom t c) atTop (𝓝 0) := by
  simpa only [monom, neg_mul, Complex.ofReal_zero, Function.comp_def, id_eq] using
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hc)).ofReal
theorem protocol (x y a z m : Digit n) :
    Tendsto
      (fun t => s.kernelO t x m * s.kernelR t y m *
        s.kernelA t a (s.oa x m) (s.ra y m) *
        s.kernelT t z (s.v x) (s.rt y m))
      atTop (𝓝 (if y = x ∧ a = x + m ∧ z = x then 1 else 0)) := by
  unfold kernelO kernelR kernelA kernelT
  by_cases hy : y = x
  · subst y
    have h : (s.oa x m).1 = (s.ra x m).1 := rfl
    simp only [read_ok, recover_ok, h, true_and]
    by_cases ha : a = x + m
    · by_cases hz : z = x
      · simp only [ha, hz, and_self, ite_true, ← monom_add, s.scores_add _ _ _ rfl]
        simp [gap, monom]
      · simp [hz]
    · simp [ha]
  rw [if_neg (fun h => hy h.1)]
  split_ifs
  · rename_i hc _
    have h : s.coarse x m = s.coarse y m := hc.1
    simp only [← monom_add, s.scores_add _ _ _ h]
    exact vanish (s.gap_pos h (Ne.symm hy))
  all_goals simp
theorem chord_bound (ht : 2 ≤ s.t) :
    logCard s.Chord ≤ Real.log n - 2 * Real.log s.t + 1 / (s.t : ℝ) := by
  have ht' : (2 : ℝ) ≤ s.t := by exact_mod_cast ht
  have htp : (0 : ℝ) < s.t := by linarith
  have hH : (0 : ℝ) < s.H := Nat.cast_pos.mpr (NeZero.pos _)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  have hhi : (s.t : ℝ)^2 * s.H ≤ n + (s.H : ℝ) := by exact_mod_cast s.hi
  have hsmall : (s.H : ℝ) * s.t ≤ n := by
    have h : (s.t : ℝ) + 1 ≤ (s.t : ℝ)^2 := by nlinarith only [ht']
    linarith only [mul_le_mul_of_nonneg_right h hH.le, hhi]
  have ht2 := pow_pos htp 2
  have key := Real.log_le_sub_one_of_pos (div_pos (mul_pos ht2 hH) hn)
  rw [Real.log_div (mul_pos ht2 hH).ne' hn.ne', Real.log_mul ht2.ne' hH.ne',
    Real.log_pow] at key
  have h' : (s.t : ℝ)^2 * s.H / n - 1 ≤ 1 / s.t := by
    rw [div_sub_one hn.ne', div_le_div_iff₀ hn htp]
    linarith only [mul_le_mul_of_nonneg_right hhi htp.le, hsmall]
  rw [logCard_fin]
  push_cast at key
  linarith only [key, h']
theorem front_bound (ht : 2 ≤ s.t) :
    logCard s.Front ≤ Real.log n + 2 * Real.log s.t + 4 / (s.t : ℝ) := by
  have htp : (0 : ℝ) < s.t := Nat.cast_pos.mpr (NeZero.pos _)
  have hH : (0 : ℝ) < s.H := Nat.cast_pos.mpr (NeZero.pos _)
  have h : 0 < (s.t : ℝ) + 3 := by positivity
  have key := Real.log_le_sub_one_of_pos (div_pos h htp)
  rw [Real.log_div h.ne' htp.ne', div_sub_one htp.ne', add_sub_cancel_left] at key
  have chord := s.chord_bound ht
  rw [logCard_fin] at chord
  have eq : (Nat.card s.Front : ℝ) = (s.t : ℝ)^3 * (s.t + 3) * s.H := by
    rw [card_front, span, L]
    push_cast
    ring
  rw [logCard, eq, Real.log_mul (by positivity) hH.ne',
    Real.log_mul (by positivity) h.ne', Real.log_pow]
  push_cast
  linarith only [key, chord, show (1 : ℝ)/s.t + 3/s.t = 4/s.t by ring]
omit [NeZero n] in
theorem logCard_last : logCard s.Last = logCard s.Front := by
  rw [logCard, card_last, logCard]
theorem exists_slip (N : ℝ) (hN : 2 ≤ N)
    (big : 8 * Real.log N ≤ Real.log n) :
    ∃ s : Slip n, 2 ≤ s.t ∧ N ≤ s.t ∧ Real.log s.t ≤ 2 * Real.log N := by
  have hp : 0 < N := by linarith
  let t := ⌈N⌉₊
  have hNt : N ≤ t := Nat.le_ceil _
  have ht : (0 : ℝ) < t := hp.trans_le hNt
  have hlog := Real.log_le_log ht (show (t : ℝ) ≤ N^2 by
    exact (Nat.ceil_lt_add_one hp.le).le.trans (by nlinarith only [hN]))
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  have tle : (t : ℝ)^4 ≤ n := by
    rw [← Real.log_le_log_iff (pow_pos ht _) hn, Real.log_pow]
    push_cast
    linarith only [big, hlog]
  have tle' : t^2 * t^2 ≤ n := by
    rw [← pow_add]
    exact_mod_cast tle
  have ht' : 0 < t := by exact_mod_cast ht
  let s : Slip n := {
    t
    H := n / (t^2) + 1
    nz_t := ⟨ht'.ne'⟩
    lo := (Nat.lt_mul_div_succ n (pow_pos ht' 2)).le
    hi := by
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add (Nat.mul_div_le ..)
        (Nat.le.step ((Nat.le_div_iff_mul_le (pow_pos ht' 2)).mpr tle'))
  }
  exact ⟨s, show 2 ≤ t by exact_mod_cast hN.trans hNt, hNt, hlog⟩
end Slip
end OAI.NumberTheory.Transcendence.Exponential.Braid
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Probe.Valid ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Probe.Board
variable (B : Board)
public def payloadA : ℝ := logCard B.PayloadA
public def payloadB : ℝ := logCard B.PayloadB
public def N : ℝ := B.payloadA + B.payloadB
public def Masked (pad : B.Pad) : Prop :=
  ∃ C : Braid.Mask B.n B.Sig B.Slot, C.Valid B.s B.payloadA B.N ∧
    (∀ k z z', C.front k z = C.front k z' →
      B.reads pad none k z = B.reads pad none k z') ∧
    (∀ i k z z', C.back z = C.back z' →
      B.reads pad (some i) k z = B.reads pad (some i) k z')
public structure Valid : Prop where
  s_low : 2 ≤ B.s
  b_low : B.s ^ 100000000 ≤ B.b
  L_eq : B.L = B.s ^ 100000000
  r_eq : B.r = 2 * B.b ^ 10000
  c_eq : B.c = B.b ^ 500
  stride_low : 10 ^ 1000 ≤ B.stride
  stride_high : B.stride ≤ B.b
  ib_le : B.ib ≤ B.s
  n_low : (B.b : ℝ) ^ 100 ≤ Real.log B.n
  n_high : Real.log B.n ≤ (B.b : ℝ) ^ 101
  m_dvd : B.m ∣ B.n
  m_low : 2 ≤ B.m
  m_lt_U : B.m < B.U
  U_lt_n : B.U < B.n
  m_gap : Real.log B.n - Real.log B.m ≤ (B.b : ℝ) ^ 60
  U_gap : (B.b : ℝ) ^ 50 ≤ Real.log B.n - Real.log B.U
  m_U_gap : (B.b : ℝ) ^ 50 ≤ Real.log B.U - Real.log B.m
  card_W : Nat.card B.W ≤ B.b
  card_M : Nat.card B.M ≤ B.b
  card_I (i : B.Island) : Nat.card (B.I i) ≤ B.b
  T_le (i k w j) : |(B.T i k w j : ℝ)| ≤ Real.exp B.b
  N_pos : 0 < B.N
  N_s : (B.s : ℝ) ^ 100000000 ≤ B.N
  N_low : (B.r : ℝ) * B.c * (B.b : ℝ) ^ 99 ≤ B.N
  N_high : B.N ≤ (B.b : ℝ) ^ 10610
  log_N : Real.log B.N ≤ Real.log B.n / (B.s : ℝ) ^ 30
  logCard_sig : logCard B.Sig ≤ B.N * (1 + (B.s : ℝ) ^ (-30 : ℤ))
  U_tiny : ((Nat.card B.Ia : ℝ) + Nat.card B.Ib) * B.U / B.n ≤
    (B.s : ℝ) ^ (-3000000 : ℤ)
  m_tiny : ((Nat.card B.Ia : ℝ) + Nat.card B.Ib) * B.m / B.U ≤
    (B.s : ℝ) ^ (-100 : ℤ)
  log_U : Real.log B.U ≤ 2 * Real.log B.m
end OAI.NumberTheory.Transcendence.Exponential.Probe.Board
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Sum ===
section
section
noncomputable section
open scoped NNReal OAI.NumberTheory.Transcendence.MvPolynomialNorm
variable {σ τ : Type*}
namespace Finsupp
lemma induction_sumElim {γ : Type*} [Zero γ] {motive : (σ ⊕ τ →₀ γ) → Prop}
    (d : σ ⊕ τ →₀ γ) (sumElim : ∀ a b, motive (sumElim a b)) : motive d := by
  rw [← comapDomain_sumElim_comapDomain d]
  exact sumElim ..
@[simp]
lemma degree_sumElim (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    (a.sumElim b).degree = a.degree + b.degree :=
  sum_sumElim a b (fun _ n => n)
end Finsupp
namespace MvPolynomial
variable {R S : Type*}
section
variable [CommSemiring R] [CommSemiring S]
  (a : σ →₀ ℕ) (b : τ →₀ ℕ)
  (p : MvPolynomial (σ ⊕ τ) R) (q : MvPolynomial σ (MvPolynomial τ R))
lemma coeff_coeff_sumAlgEquiv :
    coeff b (coeff a (sumAlgEquiv R σ τ p)) = coeff (a.sumElim b) p := by
  exact AddMonoidAlgebra.coeff_domCongr (R := R) Finsupp.sumFinsuppAddEquivProdFinsupp p (a, b)
lemma coeff_sumAlgEquiv_symm :
    coeff (a.sumElim b) ((sumAlgEquiv R σ τ).symm q) = coeff b (coeff a q) := by
  rw [← coeff_coeff_sumAlgEquiv, AlgEquiv.apply_symm_apply]
lemma coeff_coeff_commAlgEquiv :
    coeff a (coeff b (commAlgEquiv R σ τ q)) = coeff b (coeff a q) := by
  exact AddMonoidAlgebra.coeff_domCongr (R := R) AddEquiv.prodComm
    ((AddMonoidAlgebra.curryAlgEquiv R).symm q) (b, a)
lemma sumAlgEquiv_monomial_sumElim (x : R) :
    sumAlgEquiv R σ τ (monomial (a.sumElim b) x) = monomial a (monomial b x) := by
  classical
  ext i j
  change coeff j (coeff i (sumAlgEquiv R σ τ (monomial (a.sumElim b) x))) =
    coeff j (coeff i (monomial a (monomial b x)))
  rw [coeff_coeff_sumAlgEquiv, coeff_monomial_apply, coeff_monomial_apply]
  have : a.sumElim b = i.sumElim j ↔ a = i ∧ b = j :=
    Finsupp.sumFinsuppEquivProdFinsupp.symm.injective.eq_iff.trans
      (iff_of_eq (Prod.mk.injEq a b i j))
  simp only [this]
  by_cases h : a = i <;> simp [h]
lemma sumAlgEquiv_symm_monomial_monomial (x : R) :
    (sumAlgEquiv R σ τ).symm (monomial a (monomial b x)) = monomial (a.sumElim b) x := by
  rw [← sumAlgEquiv_monomial_sumElim, AlgEquiv.symm_apply_apply]
lemma sumAlgEquiv_map (f : R →+* S) :
    sumAlgEquiv S σ τ (map f p) = map (map f) (sumAlgEquiv R σ τ p) := by
  ext i j
  change coeff j (coeff i (sumAlgEquiv S σ τ (map f p))) =
    coeff j (coeff i (map (map f) (sumAlgEquiv R σ τ p)))
  rw [coeff_coeff_sumAlgEquiv, coeff_map_apply, coeff_map_apply, coeff_map_apply, coeff_coeff_sumAlgEquiv]
lemma eval₂Hom_sumAlgEquiv (f : R →+* S) (x : σ → S) (y : τ → S) :
    eval₂Hom (eval₂Hom f y) x (sumAlgEquiv R σ τ p) = eval₂Hom f (Sum.elim x y) p := by
  induction p using induction_on with
  | C => simp
  | add _ _ h g => rw [map_add, map_add, map_add, h, g]
  | mul_X _ i h =>
    rw [map_mul, map_mul, map_mul, h]
    cases i <;> simp
lemma mem_support_sumAlgEquiv :
    a ∈ (sumAlgEquiv R σ τ p).support ↔ ∃ b, a.sumElim b ∈ p.support := by
  simp only [mem_support_iff, ← coeff_coeff_sumAlgEquiv]
  simp [Ne, MvPolynomial.ext_iff]
lemma mem_support_coeff_sumAlgEquiv :
    b ∈ (coeff a (sumAlgEquiv R σ τ p)).support ↔ a.sumElim b ∈ p.support := by
  rw [mem_support_iff, mem_support_iff]
  change coeff b (coeff a (sumAlgEquiv R σ τ p)) ≠ 0 ↔ coeff (a.sumElim b) p ≠ 0
  rw [coeff_coeff_sumAlgEquiv]
lemma mem_support_sumAlgEquiv_symm :
    a.sumElim b ∈ ((sumAlgEquiv R σ τ).symm q).support ↔ b ∈ (coeff a q).support := by
  rw [mem_support_iff, mem_support_iff]
  change coeff (a.sumElim b) ((sumAlgEquiv R σ τ).symm q) ≠ 0 ↔ coeff b (coeff a q) ≠ 0
  rw [coeff_sumAlgEquiv_symm]
lemma totalDegree_sumAlgEquiv_le :
    (sumAlgEquiv R σ τ p).totalDegree ≤ p.totalDegree := by
  rw [totalDegree_le_iff]
  intro a ha
  obtain ⟨b, hb⟩ := (mem_support_sumAlgEquiv ..).mp ha
  have h := degree_le_totalDegree hb
  rw [Finsupp.degree_sumElim] at h
  exact (Nat.le_add_right ..).trans h
lemma totalDegree_coeff_sumAlgEquiv_le_sub :
    (coeff a (sumAlgEquiv R σ τ p)).totalDegree ≤ p.totalDegree - a.degree := by
  rw [totalDegree_le_iff]
  intro b hb
  rw [mem_support_coeff_sumAlgEquiv] at hb
  have h := degree_le_totalDegree hb
  rw [Finsupp.degree_sumElim] at h
  omega
lemma totalDegree_coeff_sumAlgEquiv_le :
    (coeff a (sumAlgEquiv R σ τ p)).totalDegree ≤ p.totalDegree :=
  (totalDegree_coeff_sumAlgEquiv_le_sub ..).trans (Nat.sub_le ..)
lemma totalDegree_sumAlgEquiv_symm_le {d : ℕ}
    (h : ∀ a ∈ q.support, (coeff a q).totalDegree ≤ d) :
    ((sumAlgEquiv R σ τ).symm q).totalDegree ≤ q.totalDegree + d := by
  rw [totalDegree_le_iff]
  intro e
  induction e using Finsupp.induction_sumElim with
  | sumElim a b =>
    rw [mem_support_sumAlgEquiv_symm, Finsupp.degree_sumElim]
    intro hb
    have ha : a ∈ q.support := by
      apply mem_support_iff.mpr
      intro hz
      simp [hz] at hb
    exact Nat.add_le_add (degree_le_totalDegree ha) ((degree_le_totalDegree hb).trans (h _ ha))
lemma degreeOf_sumAlgEquiv (i : σ) :
    degreeOf i (sumAlgEquiv R σ τ p) = degreeOf (.inl i) p := by
  refine le_antisymm (degreeOf_le_iff.mpr ?_) (degreeOf_le_iff.mpr ?_)
  · intro a ha
    obtain ⟨b, hb⟩ := (mem_support_sumAlgEquiv ..).mp ha
    exact (degreeOf_le_iff (n := .inl i)).mp le_rfl _ hb
  · intro e
    induction e using Finsupp.induction_sumElim with
    | sumElim a b =>
      intro hb
      exact degreeOf_le_iff.mp le_rfl _ ((mem_support_sumAlgEquiv ..).mpr ⟨b, hb⟩)
lemma degreeOf_coeff_sumAlgEquiv_le (j : τ) :
    degreeOf j (coeff a (sumAlgEquiv R σ τ p)) ≤ degreeOf (.inr j) p := by
  rw [degreeOf_le_iff]
  intro b hb
  rw [mem_support_coeff_sumAlgEquiv] at hb
  exact (degreeOf_le_iff (n := .inr j)).mp le_rfl _ hb
lemma sumAlgEquiv_rename_inl (p : MvPolynomial σ R) :
    sumAlgEquiv R σ τ (rename Sum.inl p) = map C p :=
  DFunLike.congr_fun (sumAlgEquiv_comp_rename_inl ..) p
lemma sumAlgEquiv_rename_inr (p : MvPolynomial τ R) :
    sumAlgEquiv R σ τ (rename Sum.inr p) = C p :=
  DFunLike.congr_fun (sumAlgEquiv_comp_rename_inr ..) p
lemma commAlgEquiv_sumAlgEquiv :
    commAlgEquiv R σ τ (sumAlgEquiv R σ τ p) =
      sumAlgEquiv R τ σ (rename Sum.swap p) := by
  induction p using induction_on with
  | C => simp
  | add _ _ h g => simp only [map_add, h, g]
  | mul_X _ i h => cases i <;> simp [h]
end
section Subring
variable [CommRing R] (s : Subring R)
lemma sumAlgEquiv_mem_coeffsSubring (p : MvPolynomial (σ ⊕ τ) R) :
    sumAlgEquiv R σ τ p ∈ coeffsSubring σ (coeffsSubring τ s) ↔ p ∈ coeffsSubring _ s := by
  simp only [mem_coeffsSubring, coeff_coeff_sumAlgEquiv]
  exact ⟨fun h d => Finsupp.induction_sumElim (motive := fun d => coeff d p ∈ s) d h, fun h _ _ => h _⟩
lemma sumAlgEquiv_symm_mem_coeffsSubring (q : MvPolynomial σ (MvPolynomial τ R)) :
    (sumAlgEquiv R σ τ).symm q ∈ coeffsSubring _ s ↔
      q ∈ coeffsSubring σ (coeffsSubring τ s) := by
  rw [← sumAlgEquiv_mem_coeffsSubring, AlgEquiv.apply_symm_apply]
lemma commAlgEquiv_mem_coeffsSubring (q : MvPolynomial σ (MvPolynomial τ R)) :
    commAlgEquiv R σ τ q ∈ coeffsSubring τ (coeffsSubring σ s) ↔
      q ∈ coeffsSubring σ (coeffsSubring τ s) := by
  simp only [mem_coeffsSubring, coeff_coeff_commAlgEquiv]
  exact forall_comm
end Subring
lemma sum_support_split [CommSemiring R] {M : Type*} [AddCommMonoid M]
    (p : MvPolynomial (σ ⊕ τ) R) (f : (σ ⊕ τ →₀ ℕ) → M) :
    ∑ d ∈ p.support, f d =
      ∑ a ∈ (sumAlgEquiv R σ τ p).support,
        ∑ b ∈ (coeff a (sumAlgEquiv R σ τ p)).support, f (a.sumElim b) := by
  rw [Finset.sum_sigma']
  symm
  apply Finset.sum_bij (fun x _ => x.1.sumElim x.2)
  · intro x hx
    exact (mem_support_coeff_sumAlgEquiv ..).mp (Finset.mem_sigma.mp hx).2
  · rintro ⟨a, b⟩ _ ⟨i, j⟩ _ h
    have : (a, b) = (i, j) := Finsupp.sumFinsuppEquivProdFinsupp.symm.injective h
    cases this; rfl
  · intro d
    induction d using Finsupp.induction_sumElim with
    | sumElim a b =>
      intro hd
      refine ⟨⟨a, b⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, rfl⟩
      · exact (mem_support_sumAlgEquiv ..).mpr ⟨b, hd⟩
      · exact (mem_support_coeff_sumAlgEquiv ..).mpr hd
  · intro; intros; rfl
section
lemma radiusWeight_sumElim (r : σ → ℝ≥0) (s : τ → ℝ≥0)
    (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    radiusWeight (Sum.elim r s) (a.sumElim b) = radiusWeight r a * radiusWeight s b := by
  unfold radiusWeight
  rw [Finsupp.prod_sumElim]
  rfl
variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  (v : F) (r : σ → ℝ≥0) (s : τ → ℝ≥0)
  (p : MvPolynomial (σ ⊕ τ) R) (q : MvPolynomial σ (MvPolynomial τ R))
lemma l1_sumAlgEquiv :
    l1 (l1 v s) r (sumAlgEquiv R σ τ p) = l1 v (Sum.elim r s) p := by
  simp only [l1_apply, Finset.sum_mul]
  rw [sum_support_split p]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [coeff_coeff_sumAlgEquiv, radiusWeight_sumElim, mul_assoc, mul_comm (radiusWeight s b)]
lemma l1_sumAlgEquiv_symm :
    l1 v (Sum.elim r s) ((sumAlgEquiv R σ τ).symm q) = l1 (l1 v s) r q := by
  rw [← l1_sumAlgEquiv, AlgEquiv.apply_symm_apply]
lemma l1_commAlgEquiv :
    l1 (l1 v r) s (commAlgEquiv R σ τ q) = l1 (l1 v s) r q := by
  obtain ⟨p, rfl⟩ := (sumAlgEquiv R σ τ).surjective q
  have : Sum.elim s r ∘ Sum.swap = Sum.elim r s := by ext (_ | _) <;> rfl
  have hi : Function.Injective (Sum.swap : σ ⊕ τ → _) := (Equiv.sumComm σ τ).injective
  rw [commAlgEquiv_sumAlgEquiv, l1_sumAlgEquiv, l1_sumAlgEquiv,
    l1_rename _ _ hi, this]
end
variable [SeminormedCommRing R]
@[simp]
lemma norm_sumAlgEquiv (p : MvPolynomial (σ ⊕ τ) R) :
    ‖sumAlgEquiv R σ τ p‖ = ‖p‖ := by
  have h := l1_sumAlgEquiv (SeminormedRing.toRingSeminorm R) 1 1 p
  have : Sum.elim (1 : σ → ℝ≥0) (1 : τ → ℝ≥0) = 1 := by ext (_ | _) <;> rfl
  rw [this] at h
  exact h
@[simp]
lemma norm_sumAlgEquiv_symm (q : MvPolynomial σ (MvPolynomial τ R)) :
    ‖(sumAlgEquiv R σ τ).symm q‖ = ‖q‖ := by
  rw [← norm_sumAlgEquiv, AlgEquiv.apply_symm_apply]
@[simp]
lemma norm_commAlgEquiv (q : MvPolynomial σ (MvPolynomial τ R)) :
    ‖commAlgEquiv R σ τ q‖ = ‖q‖ :=
  l1_commAlgEquiv (SeminormedRing.toRingSeminorm R) 1 1 q
end MvPolynomial
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.PolyAction.Coords ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction
variable {σ : Type*} {d : ℕ}
private lemma degree_opt (m : Option σ →₀ ℕ) : m.degree = m none + m.some.degree :=
  m.sum_option_index (fun _ x => x) (by intros; rfl) (by intros; rfl)
public def Mon.homogEquiv : Mon σ d ≃ {m : Option σ →₀ ℕ // m.degree = d} where
  toFun m := ⟨m.val.optionElim (d - m.val.degree), by
    rw [degree_opt, Finsupp.some_optionElim, Finsupp.optionElim_apply_none,
      Nat.sub_add_cancel m.le]⟩
  invFun m := ⟨m.val.some, by
    exact le_trans (Nat.le_add_left _ (m.val none))
      ((degree_opt m.val).symm.trans m.property).le⟩
  left_inv m := Mon.ext (Finsupp.some_optionElim _ _)
  right_inv m := Subtype.ext <| by
    change m.val.some.optionElim (d - m.val.some.degree) = m.val
    rw [show d - m.val.some.degree = m.val none by
          have := (degree_opt m.val).symm.trans m.property
          omega, Finsupp.optionElim_some]
@[simp] lemma Mon.homogEquiv_apply (m : Mon σ d) :
    (Mon.homogEquiv m).val = m.val.optionElim (d - m.val.degree) :=
  rfl
theorem Mon.card [Fintype σ] :
    Fintype.card (Mon σ d) = (d + Fintype.card σ).choose (Fintype.card σ) := by
  classical
  rw [Fintype.card_congr (Mon.homogEquiv.trans (Sym.equivNatSum (Option σ) d).symm),
      Sym.card_sym_eq_choose, Fintype.card_option,
      show Fintype.card σ + 1 + d - 1 = d + Fintype.card σ by omega, Nat.choose_symm_add]
variable {R S : Type*}
section
variable [CommMonoid R] [CommMonoid S]
lemma map_evalVec {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (f : F) (x : σ → R) (m : Mon σ d) :
    f (evalVec d x m) = evalVec d (fun i => f (x i)) m := by
  simp only [evalVec, map_finsuppProd, map_pow]
lemma evalVec_prod [Fintype σ] (x : σ → R) (m : Mon σ d) :
    evalVec d x m = ∏ i, x i ^ m.val i :=
  Finsupp.prod_fintype _ _ (fun _ => pow_zero _)
@[simp] lemma evalVec_apply_zero (x : σ → R) : evalVec d x 0 = 1 := by
  simp [evalVec]
lemma evalVec_smul (a : R) (x : σ → R) (m : Mon σ d) :
    evalVec d (a • x) m = a ^ m.val.degree * evalVec d x m := by
  simp only [evalVec, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
             Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
end
open MvPolynomial
variable [CommSemiring R] [CommSemiring S]
public def coeffVec (d : ℕ) : MvPolynomial σ R →ₗ[R] (Mon σ d → R) where
  toFun p m := coeff m.val p
  map_add' p q := by funext m; simp [coeff_add_apply]
  map_smul' a p := by funext m; simp
lemma coeffVec_apply (m : Mon σ d) (p : MvPolynomial σ R) : coeffVec d p m = coeff m.val p :=
  rfl
lemma coeffVec_ext {p q : MvPolynomial σ R} (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d)
    (h : coeffVec d p = coeffVec d q) : p = q := by
  ext m
  by_cases hm : m.degree ≤ d
  · exact congrFun h ⟨m, hm⟩
  · have H (r : MvPolynomial σ R) (hr : r.totalDegree ≤ d) : coeff m r = 0 := by
      by_contra hn
      exact hm ((le_totalDegree (mem_support_iff.mpr hn)).trans hr)
    exact (H p hp).trans (H q hq).symm
lemma coeffVec_map (f : R →+* S) (p : MvPolynomial σ R) :
    coeffVec d (map f p) = fun m => f (coeffVec d p m) := by
  funext m
  exact coeff_map_apply f p m.val
variable [Finite σ]
public def fromCoeffs : (Mon σ d → R) →ₗ[R] MvPolynomial σ R where
  toFun c := ∑ m, monomial m.val (c m)
  map_add' c b := by simp [Finset.sum_add_distrib]
  map_smul' a c := by simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]
lemma fromCoeffs_apply (c : Mon σ d → R) :
    fromCoeffs c = ∑ m, monomial m.val (c m) :=
  rfl
lemma totalDegree_fromCoeffs (c : Mon σ d → R) :
    (fromCoeffs c).totalDegree ≤ d :=
  totalDegree_finsetSum_le fun m _ => (totalDegree_monomial_le _ _).trans m.le
@[simp] lemma coeffVec_fromCoeffs (c : Mon σ d → R) : coeffVec d (fromCoeffs c) = c := by
  classical
  funext m
  simp [coeffVec_apply, fromCoeffs_apply, coeff_sum_apply, Mon.val_injective.eq_iff]
@[simp] lemma fromCoeffs_coeffVec {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    fromCoeffs (coeffVec d p) = p :=
  coeffVec_ext (totalDegree_fromCoeffs _) hp (coeffVec_fromCoeffs _)
lemma map_fromCoeffs (f : R →+* S) (c : Mon σ d → R) :
    map f (fromCoeffs c) = fromCoeffs (fun m => f (c m)) := by
  simp only [fromCoeffs_apply, map_sum, map_monomial]
lemma eval₂Hom_fromCoeffs (f : R →+* S) (x : σ → S) (c : Mon σ d → R) :
    eval₂Hom f x (fromCoeffs c) = (fun m => f (c m)) ⬝ᵥ evalVec d x := by
  simp only [fromCoeffs_apply, map_sum, eval₂Hom_monomial, dotProduct, evalVec]
lemma eval_fromCoeffs (x : σ → R) (c : Mon σ d → R) :
    eval x (fromCoeffs c) = c ⬝ᵥ evalVec d x :=
  eval₂Hom_fromCoeffs (.id R) x c
lemma aeval_fromCoeffs [Algebra R S] (x : σ → S) (c : Mon σ d → R) :
    aeval x (fromCoeffs c) = (fun m => algebraMap R S (c m)) ⬝ᵥ evalVec d x :=
  eval₂Hom_fromCoeffs (algebraMap R S) x c
lemma coeffVec_dotProduct (x : σ → R) {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    coeffVec d p ⬝ᵥ evalVec d x = eval x p := by
  rw [← eval_fromCoeffs, fromCoeffs_coeffVec hp]
lemma map_coeffVec_dotProduct (f : R →+* S) (x : σ → S)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    (fun m => f (coeffVec d p m)) ⬝ᵥ evalVec d x = eval₂Hom f x p := by
  rw [← eval₂Hom_fromCoeffs, fromCoeffs_coeffVec hp]
end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.ME.Arc ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.ME
open Filter Metric PowerSeries
open scoped Topology
lemma exists_div_power {s : Set ℂ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f s) (hs : 0 ∈ s) {n : ℕ} (hn : n ≤ analyticOrderAt f 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g s ∧ (∀ z, f z = z ^ n * g z) ∧
      coeff n (taylorSeries 0 f) = g 0 := by
  obtain ⟨g, ha, hg⟩ := (hf _ hs).exists_eq_sum_add_pow_mul n
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf _ hs)] at hn
  have he z : f z = z ^ n * g z := by
    rw [hg, Finset.sum_eq_zero, zero_add, smul_eq_mul]
    exact fun i hi => by rw [hn i (Finset.mem_range.mp hi), smul_zero]
  refine ⟨g, ?_, he, ?_⟩
  · intro z hz
    by_cases hz0 : z = 0
    · rwa [hz0]
    have hd : AnalyticAt ℂ (fun w => f w / w ^ n) z :=
      (hf z hz).div (analyticAt_id.pow _) (pow_ne_zero _ hz0)
    apply hd.congr
    filter_upwards [eventually_ne_nhds hz0] with w hw
    rw [he, mul_div_cancel_left₀ _ (pow_ne_zero _ hw)]
  · have : AnalyticAt ℂ (fun z : ℂ => z) 0 := analyticAt_id
    rw [funext he, taylorSeries_fun_mul (this.fun_pow n) ha, taylorSeries_fun_pow this]
    simpa using coeff_X_pow_mul (taylorSeries 0 g) n 0
private lemma re_kernel_nonpos {a z : ℂ} (h : ‖a‖ ≤ ‖z‖) :
    ((a+z) / (a-z)).re ≤ 0 := by
  rw [Complex.div_re, ← add_div]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (Complex.normSq_nonneg _)
  have h' := pow_le_pow_left₀ (norm_nonneg a) h 2
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply] at h'
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  linarith
private lemma re_kernel_le (a z : ℂ) (hn : a - z ≠ 0) :
    ((a+z) / (a-z)).re ≤ 2 * ‖a‖ / ‖a-z‖ := by
  rw [show (a+z)/(a-z) = 2*a/(a-z)-1 from by field_simp; ring,
    Complex.sub_re, Complex.one_re]
  grw [sub_le_self _ zero_le_one, Complex.re_le_norm]
  simp
lemma arc {a : ℂ} {R r A B : ℝ} (hr : 0 < r) (hr' : r < ‖a‖) (ha : ‖a‖ ≤ R)
    (hB : 0 ≤ B) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall 0 R))
    {n : ℕ} (hn : n ≤ analyticOrderAt f 0)
    (hOuter : ∀ z, ‖z‖ = R → ‖f z‖ ≤ ‖z‖ ^ n * Real.exp A)
    (hInner : ∀ z, ‖a-z‖ = r → ‖f z‖ ≤ ‖z‖ ^ n * Real.exp (A - B * (2 * ‖a‖ / r))) :
    ‖coeff n (taylorSeries 0 f)‖ ≤ Real.exp (A - B) := by
  have ha0 := hr.trans hr'
  have hR := ha0.trans_le ha
  obtain ⟨g, hg, he, hc⟩ := exists_div_power hf (mem_closedBall_self hR.le) hn
  let F z := g z * Complex.exp (B * ((a+z)/(a-z)))
  let s := closedBall 0 R \ ball a r
  have hs : IsClosed s := isClosed_closedBall.sdiff isOpen_ball
  have mem (z) : z ∈ s ↔ ‖z‖ ≤ R ∧ r ≤ ‖a-z‖ := by
    simp [s, norm_sub_rev, dist_eq_norm]
  have interior_mem (z) (ho : ‖z‖ < R) (hi : r < ‖a-z‖) : z ∈ interior s := by
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [continuous_norm.continuousAt.eventually_le_const ho,
      (continuousAt_const.sub (continuousAt_id' z)).norm.eventually_const_le hi]
      with w ho hi using (mem w).mpr ⟨ho, hi⟩
  have hz0 := interior_mem 0 (by simpa) (by simpa)
  have hfa : AnalyticOnNhd ℂ F s := by
    intro z hz
    have hz' : a - z ≠ 0 := norm_pos_iff.mp (hr.trans_le ((mem z).mp hz).2)
    exact (hg z hz.1).mul (analyticAt_const.mul
      ((analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id) hz')).cexp
  have nf (z) : ‖F z‖ = ‖g z‖ * Real.exp (B * ((a+z)/(a-z)).re) := by
    simp [F, Complex.norm_exp]
  rw [hc, Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
  have nf0 : ‖F 0‖ = ‖g 0‖ * Real.exp B := by
    simp [nf, norm_pos_iff.mp ha0]
  rw [← nf0]
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (hU := isBounded_closedBall.subset (Set.sdiff_subset : s ⊆ _))
    (hd := .mk hfa.differentiableOn (by rw [hs.closure_eq]; exact hfa.continuousOn))
    (hz := subset_closure (interior_subset hz0))
  intro z hz
  have hz' := (mem z).mp (hs.frontier_subset hz)
  have hnz : z ≠ 0 := fun h => hz.2 (h.symm ▸ hz0)
  rw [nf, ← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub]
  apply (mul_le_mul_iff_right₀ (pow_pos (norm_pos_iff.mpr hnz) n)).mp
  rw [show ‖z‖ ^ n * ‖g z‖ = ‖f z‖ by rw [he, norm_mul, norm_pow]]
  rcases hz'.1.eq_or_lt with ho | ho
  · apply (hOuter z ho).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp, le_sub_iff_add_le, add_le_iff_nonpos_right]
    exact mul_nonpos_of_nonneg_of_nonpos hB (re_kernel_nonpos (ho.symm ▸ ha))
  · have hi : ‖a - z‖ = r := by
      exact le_antisymm (not_lt.mp fun h => hz.2 (interior_mem z ho h)) hz'.2
    apply (hInner z hi).trans
    gcongr
    simpa only [hi] using re_kernel_le a z (norm_pos_iff.mp (hr.trans_le hz'.2))
private lemma pow_loss {x t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hx : 1 - t ≤ x) (n : ℕ) :
    Real.exp (-2 * n * t) ≤ x ^ n := by
  rw [show (-2 : ℝ) * n * t = n * (-(2*t)) by ring, Real.exp_nat_mul]
  gcongr
  apply le_trans _ hx
  rw [Real.exp_neg, inv_le_comm₀ (by positivity) (by linarith)]
  apply le_trans _ (Real.add_one_le_exp _)
  rw [← one_div, div_le_iff₀ (by linarith)]
  nlinarith
lemma arc_vanishing {f : ℂ → ℂ} {y G : ℝ} (hy : 0 < y) (hy' : y ≤ 1/8)
    (hG : 0 < G) (hf : AnalyticOnNhd ℂ f (ball 0 1))
    (hi : ∀ n, ∃ a : ℤ, coeff n (taylorSeries 0 f) = a)
    (hOuter : ∀ z, ‖z‖ = 1 - y^2 → ‖f z‖ ≤ Real.exp G)
    (hInner : ∀ z, ‖(1 - y : ℂ) - z‖ = y/2 → ‖f z‖ ≤ Real.exp (-32 * G/y))
    (N : ℕ) (hN : N * y^2 ≤ G) :
    ↑N ≤ analyticOrderAt f 0 := by
  have h0 := hf 0 (by simp)
  rw [natCast_le_analyticOrderAt_iff_coeff_taylorSeries h0]
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn' : n ≤ analyticOrderAt f 0 :=
      (natCast_le_analyticOrderAt_iff_coeff_taylorSeries h0 n).mpr
        fun i h => ih i h (h.trans hn)
    have hnG : n * y^2 ≤ G :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn.le) (sq_nonneg y)).trans hN
    suffices h : ‖coeff n (taylorSeries 0 f)‖ ≤ Real.exp (3*G - 4*G) by
      obtain ⟨a, ha⟩ := hi n
      rw [ha, Complex.norm_intCast] at h
      have : a = 0 := Int.abs_lt_one_iff.mp
        (by exact_mod_cast h.trans_lt (Real.exp_lt_one_iff.mpr (by linarith)))
      simp [ha, this]
    have ha : ‖(1-y : ℂ)‖ = 1-y := by
      simpa using Complex.norm_of_nonneg (show 0 ≤ 1-y by linarith)
    refine arc (a := 1-y) (r := y/2) (R := 1-y^2) (by positivity)
      (by rw [ha]; linarith) (by rw [ha]; nlinarith) (by positivity)
      (hf.mono (closedBall_subset_ball (by nlinarith))) hn' ?_ ?_
    · intro z hz
      grw [hOuter z hz, ← pow_loss (sq_nonneg y) (by nlinarith) hz.ge]
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith
    · intro z hz
      have hl : 1 - 2*y ≤ ‖z‖ := by
        linarith [norm_sub_norm_le (1 - y : ℂ) z]
      grw [hInner z hz, ← pow_loss (by positivity) (by linarith) hl]
      rw [← Real.exp_add, Real.exp_le_exp, ha]
      field_simp
      nlinarith
open Complex
open scoped Real
private lemma inner_circle {y : ℝ} {q : ℂ} (hy : 0 < y) (hy' : y ≤ 1/8)
    (hq : ‖1 - y - q‖ = y/2) :
    ∃ z : ℂ, 0 < z.im ∧ ‖z‖ ≤ 20/y ∧ ‖exp (2*π*I*z)‖ ≤ Real.exp (-1/y) ∧
      exp (2*π*I*(-1/z)) = q := by
  have ha : ‖(1-y : ℂ)‖ = 1-y := by
    simpa using Complex.norm_of_nonneg (show 0 ≤ 1-y by linarith)
  have hq0 : 0 < ‖q‖ := by linarith [norm_sub_norm_le (1-y : ℂ) q]
  have hr : (log q).re ≤ -y/2 := by
    have := norm_sub_norm_le q (1-y)
    rw [norm_sub_rev q, hq, ha] at this
    rw [log_re]
    linarith [Real.log_le_sub_one_of_pos hq0]
  have hl : y/2 ≤ ‖log q‖ := by linarith [(abs_le.mp (abs_re_le_norm (log q))).1]
  have hl0 := (half_pos hy).trans_le hl
  have hx : ‖q - 1‖ ≤ y/2 + y := by
    rw [norm_sub_rev, ← hq]
    simpa [abs_of_pos hy, show 1 - y - q + y = 1 - q by ring] using norm_add_le (1 - y - q) (y : ℂ)
  have hu : ‖log q‖ ≤ 3*y := by
    have := norm_log_one_add_half_le_self (z := q-1) (by linarith)
    rw [add_sub_cancel] at this
    linarith
  let z := -(2*π*I) / log q
  have hz : 1/(4*y) ≤ z.im := by
    have : z.im = 2 * π * (-(log q).re) / ‖log q‖^2 := by
      simp [z, Complex.div_im, normSq_eq_norm_sq]
    rw [this]
    calc
      _ ≤ 2 * 3 * (y/2) / (3*y)^2 := by field_simp; norm_num
      _ ≤ _ := by
        have hr0 : 0 ≤ -(log q).re := by linarith
        gcongr <;> linarith [Real.pi_gt_three]
  refine ⟨z, lt_of_lt_of_le (by positivity) hz, ?_, ?_, ?_⟩
  · unfold z
    rw [norm_div, norm_neg, norm_mul, norm_mul, norm_I, norm_ofNat, mul_one,
      Complex.norm_of_nonneg Real.pi_pos.le]
    grw [Real.pi_lt_four, ← hl]
    field_simp
    norm_num
  · rw [norm_exp, Real.exp_le_exp]
    have : (2*π*I*z).re = -(2*π*z.im) := by simp
    rw [this, neg_div, neg_le_neg_iff]
    grw [← hz, ← Real.pi_gt_three]
    field_simp
    norm_num
  · have : 2*π*I*(-1/z) = log q := by unfold z; field_simp [I_ne_zero, Real.pi_ne_zero]
    rw [this, exp_log (norm_pos_iff.mp hq0)]
namespace Param
public def y (p : Param) := (p.depth : ℝ)⁻¹
public structure ArcConditions (p : Param) (G : ℝ) : Prop where
  y_pos : 0 < p.y
  y_le : p.y ≤ 1/8
  pos : 0 < G
  order : (↑(p.depth ^ 2 * p.k : ℕ)) * p.y^2 ≤ G
  outer :
    (p.d * (p.d * (p.k : ℝ))) *
      (Real.exp ((p.1 : ℝ)^2 * p.k) *
        (10^6 / (p.y^2)^7) ^ (12*p.k + total p.d)) ≤ Real.exp G
  inner :
    (20/p.y) ^ (12*p.k) * Real.exp (-((p.1 : ℝ)^43 * p.k)) ≤
      Real.exp (-32 * G / p.y)
end Param
lemma obstruction_tate (rank : Rank)
    (h : ∀ᶠ p : Param in large, ∃ G, p.ArcConditions G) :
    Obstruction (1/(2*π*I)) := by
  refine ⟨1, one_pos, (fun z => 20 * (↑(z^40 : ℕ) : ℝ)), ?_⟩
  filter_upwards [rank.vanishing, h] with p hv hac
  obtain ⟨G, ac⟩ := hac
  intro P hd
  refine hd.nz (hv P fun r hr => ?_)
  refine arc_vanishing ac.y_pos ac.y_le ac.pos
    (fun q hq => P.analyticAt_testCusp _ _ _ (by simpa using hq)) ?_ ?_ ?_ _ ac.order
  · intro n
    simpa using P.exists_int_coeff_taylorSeries_testCusp r 1 0 n
  · intro q hq
    apply (P.norm_testCusp_le _ (hd.coefficients _ hr) hq.le
      (sub_lt_self _ (pow_pos ac.y_pos 2)) le_rfl (by simp) (by simp)).trans
    simpa using ac.outer
  · intro q hq
    obtain ⟨z, hz, hzn, hq', he⟩ := inner_circle ac.y_pos ac.y_le hq
    rw [← he, rank.inversion _ _ _ hz, norm_mul, norm_pow]
    apply le_trans _ ac.inner
    have := ac.y_pos
    gcongr
    exact hd.small r hr _ z (by simpa [Param.y] using hq')
      (by simpa [Param.y, Param.depth] using hzn)
end OAI.NumberTheory.Transcendence.Exponential.ME
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLArithmetic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open scoped Classical
variable {σ τ α β I : Type}
variable {S : Signals σ} {w k l m : ℕ}
 {n : ℕ}
public def lowBits (n : ℕ) (x : σ → ℤ) : Signals σ :=
  Set.range (fun i : Fin n => fun s => (x s).testBit i)
public def Low (w : ℕ) (S : Signals σ) (k n : ℕ) (x : σ → ℤ) : Prop :=
  Makes w S k (lowBits n x)
namespace Low
variable {x y : σ → ℤ}
theorem mono (h : Low w S k n x) (hk : k ≤ l) : Low w S l n x :=
  Makes.mono h hk
theorem more (h : Low w S k n x) {D : Signals σ} (hs : S ⊆ D) : Low w D k n x :=
  Makes.more h hs
theorem after (h : Low w S k n x) {T : Signals σ} (g : Makes w T l S) :
    Low w T (l+k) n x :=
  Makes.trans g h
theorem congr (h : Low w S k n x) (he : ∀ s, x s = y s) : Low w S k n y :=
  (funext he : x = y) ▸ h
theorem empty : Low w S k 0 x :=
  Makes.stop (by rintro _ ⟨i,_⟩; exact i.elim0)
theorem input (hx : lowBits n x ⊆ S) : Low w S k n x :=
  Makes.stop (hx.trans Set.subset_union_left)
theorem const (a : ℤ) : Low w S k n (fun _ => a) :=
  Makes.stop (by rintro _ ⟨i,rfl⟩; exact .inr ⟨_,rfl⟩)
theorem cut (h : Low w S k n x) (hle : m ≤ n) : Low w S k m x :=
  Makes.sub h (by rintro _ ⟨i,rfl⟩; exact ⟨i.castLE hle,rfl⟩)
theorem bit (h : Low w S k n x) {i : ℕ} (hi : i < n) :
    Bit w S k (fun s => (x s).testBit i) :=
  Makes.bit h ⟨⟨i,hi⟩,rfl⟩
theorem of_bit (h : ∀ i < n, Bit w S k (fun s => (x s).testBit i)) :
    Low w S (n*k) n x := by
  simpa [Low, lowBits] using Makes.range (fun i : Fin n => h i i.isLt)
theorem cons {a : σ → Bool} (ha : Bit w S l a) (h : Low w S k n x) :
    Low w S (l+k) (n+1) (fun s => Int.bit (a s) (x s)) := by
  apply Makes.sub (Makes.union ha h)
  rintro _ ⟨⟨(_ | i),hi⟩,rfl⟩
  · left; exact Set.mem_singleton_iff.mpr (funext (fun s => Int.testBit_bit_zero ..))
  · right; exact ⟨⟨i,Nat.lt_of_succ_lt_succ hi⟩, funext (fun s => (Int.testBit_bit_succ ..).symm)⟩
theorem bodd (h : Low w S k (n+1) x) :
    Bit w S k (fun s => (x s).bodd) :=
  (h.bit (Nat.zero_lt_succ _)).congr (fun s => by
    simpa only [Int.bit_decomp] using Int.testBit_bit_zero (x s).bodd (x s).div2)
theorem div2 (h : Low w S k (n+1) x) :
    Low w S k n (fun s => (x s).div2) := by
  apply Makes.sub h
  rintro _ ⟨i,rfl⟩
  exact ⟨i.succ, funext (fun s => by
    simpa only [Fin.val_succ, Int.bit_decomp] using Int.testBit_bit_succ i (x s).bodd (x s).div2)⟩
theorem mask {a : σ → Bool} (h : Low w S k n x) (ha : Bit w S l a) :
    Low w S (k+l+n) n (fun s => if a s then x s else 0) := by
  let T := lowBits n x ∪ {a}
  have h' : Low w T 0 n x := input Set.subset_union_left
  have ha' : Bit w T 0 a := .input (.inr (Set.mem_singleton _))
  apply after _ (Makes.union h ha)
  simpa only [Nat.mul_one, Nat.zero_add] using
    of_bit (x:=fun s => if a s then x s else 0) (fun i hi =>
      (Bit.ite ha'.test (h'.bit hi) (.const (k:=0) (Int.testBit 0 i))).congr
        (by intro s; cases a s <;> rfl))
private def carry (a b c : Bool) : Bool := (a && b) || ((a || b) && c)
private def parity (a b c : Bool) : Bool := xor (xor a b) c
private theorem ripple (u v : ℤ) (c : Bool) :
    Int.bit (parity u.bodd v.bodd c)
      (u.div2 + v.div2 + (carry u.bodd v.bodd c).toNat)
    = u + v + c.toNat := by
  have h := Int.bodd_add_div2 u
  have g := Int.bodd_add_div2 v
  cases hu : u.bodd <;> cases hv : v.bodd <;> cases c <;>
    simp [hu, hv, Int.bit_val, parity, carry] at * <;> omega
theorem add_carry (h : Low w S k n x) (g : Low w S l n y)
    {a : σ → Bool} (ha : Bit w S m a) :
    Low w S (k+l+m+2*n) n (fun s => x s + y s + (a s).toNat) := by
  induction n generalizing S k l m x y a with
  | zero => exact empty
  | succ n ih =>
    let T := lowBits (n+1) x ∪ lowBits (n+1) y ∪ {a}
    have h' : Low w T 0 (n+1) x :=
      input (Set.subset_union_left.trans Set.subset_union_left)
    have g' : Low w T 0 (n+1) y :=
      input (Set.subset_union_right.trans Set.subset_union_left)
    have ha' : Bit w T 0 a := .input (.inr (Set.mem_singleton _))
    apply after _ ((Makes.union h g).union ha)
    exact ((cons (h'.bodd.map₃ g'.bodd ha' parity)
      (ih h'.div2 g'.div2 (h'.bodd.map₃ g'.bodd ha' carry))).congr
        (fun _ => ripple ..)).mono (by omega)
theorem add (h : Low w S k n x) (g : Low w S l n y) :
    Low w S (k+l+2*n) n (fun s => x s + y s) := by
  simpa using h.add_carry g (.const (k:=0) false)
theorem lnot (h : Low w S k n x) :
    Low w S (k+n) n (fun s => (x s).lnot) := by
  have h' : Low w (lowBits n x) 0 n x := input Set.Subset.rfl
  apply after _ h
  exact (of_bit (fun _ hi => (h'.bit hi).not.congr
    (fun _ => (Int.testBit_lnot ..).symm))).mono (by omega)
theorem sub (h : Low w S k n x) (g : Low w S l n y) :
    Low w S (k+l+3*n) n (fun s => x s - y s) :=
  ((h.add_carry g.lnot (.const (k:=0) true)).congr
    (by intro s; cases y s <;> simp [Int.lnot] <;> omega)).mono (by omega)
private theorem partial_mul (u v : ℤ) :
    Int.bit false (u * v.div2) + (if v.bodd then u else 0) = u * v := by
  conv => rhs; rw [← Int.bodd_add_div2 v, mul_add, mul_left_comm u 2]
  cases v.bodd <;> simp [Int.bit_val, add_comm]
theorem mul (h : Low w S k n x) (g : Low w S l n y) :
    Low w S (k+l+3*n*n) n (fun s => x s * y s) := by
  induction n generalizing S k l y with
  | zero => exact empty
  | succ n ih =>
    let T := lowBits (n+1) x ∪ lowBits (n+1) y
    have h' : Low w T 0 (n+1) x := input Set.subset_union_left
    have g' : Low w T 0 (n+1) y := input Set.subset_union_right
    apply after _ (Makes.union h g)
    exact (((cons (.const (k:=0) false) (ih (h'.cut (by omega)) g'.div2)).add
      (h'.mask g'.bodd)).congr (fun _ => partial_mul ..)).mono (by
        rw [Nat.mul_succ _ n, Nat.mul_succ, Nat.mul_succ, Nat.add_mul]
        omega)
theorem sum (t : Finset I) {z : I → σ → ℤ} (h : ∀ i ∈ t, Low w S k n (z i)) :
    Low w S (t.card * (k + 2*n)) n (fun s => ∑ i ∈ t, z i s) := by
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    rw [Nat.succ_mul]
    exact ((h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))).mono (by omega)
theorem prod (t : Finset I) {z : I → σ → ℤ} (h : ∀ i ∈ t, Low w S k n (z i)) :
    Low w S (t.card * (k + 3*n*n)) n (fun s => ∏ i ∈ t, z i s) := by
  induction t using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const 1
  | @insert i t hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    rw [Nat.succ_mul]
    exact ((h i (by simp)).mul (ih (fun j hj => h j (by simp [hj])))).mono (by omega)
end Low
namespace Digits
variable {x y : σ → ℤ}
theorem low (h : Digits w S k x) (n : ℕ) : Low w S (n*k) n x :=
  .of_bit (fun i _ => h i)
theorem of_small (h : ∀ i < n+2, Bit w S k (fun s => (x s).testBit i))
    (hx : ∀ s, (x s).natAbs ≤ 2^n) : Digits w S k x := by
  intro i
  by_cases hi : i < n+2
  · exact h i hi
  apply (h (n+1) (by omega)).congr
  intro s
  rw [testBit_hi (hx s) (by omega), testBit_hi (hx s) (by omega)]
theorem of_low (h : Low w S k (n+2) x) (hx : ∀ s, (x s).natAbs ≤ 2^n) :
    Digits w S k x :=
  of_small (fun _ => h.bit) hx
theorem add (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (bd : ∀ s, (x s + y s).natAbs ≤ 2^n) :
    Digits w S ((n+2)*(k+l+2)) (fun s => x s + y s) := by
  rw [Nat.mul_add, Nat.mul_add _ k l, Nat.mul_comm (n+2) (2)]
  exact of_low ((h.low _).add (g.low _)) bd
theorem sub (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (bd : ∀ s, (x s - y s).natAbs ≤ 2^n) :
    Digits w S ((n+2)*(k+l+3)) (fun s => x s - y s) := by
  rw [Nat.mul_add, Nat.mul_add _ k l, Nat.mul_comm (n+2) (3)]
  exact of_low ((h.low _).sub (g.low _)) bd
theorem mul (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (bd : ∀ s, (x s * y s).natAbs ≤ 2^n) :
    Digits w S ((n+2)*(k+l+3*(n+2))) (fun s => x s * y s) := by
  rw [Nat.mul_add, Nat.mul_add _ k l, Nat.mul_comm (n+2) (3*(n+2))]
  exact of_low ((h.low _).mul (g.low _)) bd
theorem neg (h : Digits w S k x) (n : ℕ) (bd : ∀ s, (x s).natAbs ≤ 2^n) :
    Digits w S ((n+2)*(k+3)) (fun s => -x s) := by
  simpa using (const (k:=0) 0).sub h n (fun s => by simpa using bd s)
theorem sign_test (h : Digits w S k x) (n : ℕ) (hx : ∀ s, (x s).natAbs ≤ 2^n) :
    Test w S k (fun s => x s < 0) :=
  (h (n+1)).test.congr (fun s => by rw [testBit_hi (hx s) (by omega)]; simp)
theorem lt (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (hx : ∀ s, (x s).natAbs ≤ 2^n) (hy : ∀ s, (y s).natAbs ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)) (fun s => x s < y s) := by
  have bd (s) : (x s - y s).natAbs ≤ 2^(n+1) :=
    (Int.natAbs_sub_le ..).trans ((Nat.add_le_add (hx s) (hy s)).trans (by rw [pow_succ]; omega))
  exact ((h.sub g _ bd).sign_test _ bd).congr (fun _ => sub_neg)
theorem le (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (hx : ∀ s, (x s).natAbs ≤ 2^n) (hy : ∀ s, (y s).natAbs ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)+1) (fun s => x s ≤ y s) := by
  rw [Nat.add_comm k l]
  exact (g.lt h n hy hx).not.congr (fun _ => not_lt)
theorem sum (t : Finset I) {z : I → σ → ℤ} (h : ∀ i ∈ t, Digits w S k (z i)) (n : ℕ)
    (bd : ∀ s, (∑ i ∈ t, z i s).natAbs ≤ 2^n) :
    Digits w S (t.card * ((n+2)*(k+2))) (fun s => ∑ i ∈ t, z i s) := by
  rw [Nat.mul_add (n+2) k, Nat.mul_comm (n+2) (2)]
  exact of_low (.sum t (fun i hi => (h i hi).low _)) bd
theorem prod (t : Finset I) {z : I → σ → ℤ} (h : ∀ i ∈ t, Digits w S k (z i)) (n : ℕ)
    (bd : ∀ s, (∏ i ∈ t, z i s).natAbs ≤ 2^n) :
    Digits w S (t.card * ((n+2)*(k+3*(n+2)))) (fun s => ∏ i ∈ t, z i s) := by
  rw [Nat.mul_add (n+2) k, Nat.mul_comm (n+2) (3*(n+2))]
  exact of_low (.prod t (fun i hi => (h i hi).low _)) bd
theorem prod_sign (t : Finset I) {z : I → σ → ℤ} (h : ∀ i ∈ t, Digits w S k (z i))
    (bd : ∀ i ∈ t, ∀ s, (z i s).natAbs ≤ 1) :
    Digits w S (t.card * (2*(k+6))) (fun s => ∏ i ∈ t, z i s) := by
  apply prod t h 0
  clear h
  intro s
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Int.natAbs_mul]
    exact Nat.mul_le_mul (bd i (by simp) s)
      (ih (fun j hj => bd j (by simp [hj])))
end Digits
namespace Codec
@[simp] theorem len_signed (n : ℕ) : (signed n).len = n+2 := by
  change Nat.card (Fin _) = _
  simp
theorem easy_signed_iff {x : σ → Signed n} :
    (signed n).Easy w S k x ↔ Digits w S k (fun s => (x s).val) :=
  ⟨fun h => Digits.of_small (fun i hi => h ⟨i,hi⟩) (fun s => (x s).property),
   fun h i => h i.val⟩
theorem Easy.signed_val {x : σ → Signed n} (h : (signed n).Easy w S k x) :
    Digits w S k (fun s => (x s).val) := easy_signed_iff.mp h
end Codec
theorem Digits.signed {x : σ → ℤ} (h : Digits w S k x) (n : ℕ)
    (hx : ∀ s, (x s).natAbs ≤ 2^n) :
    (Codec.signed n).Easy w S k (fun s => ⟨x s,hx s⟩) := Codec.easy_signed_iff.mpr h
theorem Digits.eq {x y : σ → ℤ} (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (hx : ∀ s, (x s).natAbs ≤ 2^n) (hy : ∀ s, (y s).natAbs ≤ 2^n) :
    Test w S ((n+2)*(k+l+2)) (fun s => x s = y s) := by
  simpa using (h.signed n hx).eq (g.signed n hy)
public def NDigits (w : ℕ) (S : Signals σ) (k : ℕ) (x : σ → ℕ) : Prop :=
  Digits w S k (fun s => x s)
namespace NDigits
variable {x y : σ → ℕ}
theorem cast (h : NDigits w S k x) : Digits w S k (fun s => x s) := h
theorem testBit (h : NDigits w S k x) (i : ℕ) : Bit w S k (fun s => (x s).testBit i) := h i
theorem mono (h : NDigits w S k x) (hk : k ≤ l) : NDigits w S l x := h.cast.mono hk
theorem widen (h : NDigits w S k x) {w' : ℕ} (hw : w ≤ w') :
    NDigits w' S k x := h.cast.widen hw
theorem more (h : NDigits w S k x) {D : Signals σ} (hs : S ⊆ D) :
    NDigits w D k x := h.cast.more hs
theorem const (a : ℕ) : NDigits w S k (fun _ => a) := Digits.const _
theorem congr (h : NDigits w S k x) (he : ∀ s, x s = y s) : NDigits w S k y :=
  (funext he : x = y) ▸ h
theorem after (h : NDigits w S k x) {T : Signals σ} (g : Makes w T l S) :
    NDigits w T (l+k) x := h.cast.after g
theorem pull (h : NDigits w S k x) (f : τ → σ) :
    NDigits w (S.pull f) k (fun t => x (f t)) := h.cast.pull f
theorem comp {c : Codec α} {z : α → ℕ} {a : σ → α} (h : NDigits w c.src k z)
    (g : c.Easy w S l a) :
    NDigits w S (c.len*l+k) (fun s => z (a s)) := h.cast.comp g
theorem ite {P : σ → Prop} [DecidablePred P] (h : Test w S k P)
    (g : NDigits w S l x) (i : NDigits w S m y) :
    NDigits w S (k+l+m+1) (fun s => if P s then x s else y s) :=
  (Digits.ite h g.cast i.cast).congr (fun s => by by_cases hs : P s <;> simp [hs])
theorem by_cases {P : σ → Prop}
    (h : Test w S k P)
    (yes : NDigits w (S.pull Subtype.val) l (fun s : {s // P s} => x s.val))
    (no : NDigits w (S.pull Subtype.val) m (fun s : {s // ¬ P s} => x s.val)) :
    NDigits w S (k+l+m+1) x :=
  Digits.by_cases h yes no
theorem cover [Finite I] {P : I → σ → Prop}
    (h : ∀ i, Test w S k (P i)) (hall : ∀ s, ∃ i, P i s)
    (g : ∀ i, NDigits w (S.pull Subtype.val) l (fun s : {s // P i s} => x s.val)) :
    NDigits w S (Nat.card I * (k+l+2)) x :=
  Digits.cover h hall g
theorem lookup [Finite I] {c : Codec I} {i : σ → I} {a : I → σ → ℕ}
    (hi : c.Easy w S k i) (h : ∀ j, NDigits w S l (a j)) :
    NDigits w S (Nat.card I * (c.len*(k+2)+l+2)) (fun s => a (i s) s) :=
  Digits.lookup hi (fun j => (h j).cast)
theorem add (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (bd : ∀ s, x s + y s ≤ 2^n) :
    NDigits w S ((n+2)*(k+l+2)) (fun s => x s + y s) := by
  simp only [NDigits, Nat.cast_add]
  apply h.cast.add g.cast n
  intro s
  rw [← Nat.cast_add, Int.natAbs_natCast]
  exact bd s
theorem mul (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (bd : ∀ s, x s * y s ≤ 2^n) :
    NDigits w S ((n+2)*(k+l+3*(n+2))) (fun s => x s * y s) := by
  simp only [NDigits, Nat.cast_mul]
  apply h.cast.mul g.cast n
  intro s
  rw [← Nat.cast_mul, Int.natAbs_natCast]
  exact bd s
theorem sum (t : Finset I) {z : I → σ → ℕ} (h : ∀ i ∈ t, NDigits w S k (z i)) (n : ℕ)
    (bd : ∀ s, (∑ i ∈ t, z i s) ≤ 2^n) :
    NDigits w S (t.card * ((n+2)*(k+2))) (fun s => ∑ i ∈ t, z i s) := by
  simp only [NDigits, Nat.cast_sum]
  apply Digits.sum t (fun i hi => (h i hi).cast) n
  intro s
  rw [← Nat.cast_sum, Int.natAbs_natCast]
  exact bd s
theorem prod (t : Finset I) {z : I → σ → ℕ} (h : ∀ i ∈ t, NDigits w S k (z i)) (n : ℕ)
    (bd : ∀ s, (∏ i ∈ t, z i s) ≤ 2^n) :
    NDigits w S (t.card * ((n+2)*(k+3*(n+2)))) (fun s => ∏ i ∈ t, z i s) := by
  simp only [NDigits, Nat.cast_prod]
  apply Digits.prod t (fun i hi => (h i hi).cast) n
  intro s
  rw [← Nat.cast_prod, Int.natAbs_natCast]
  exact bd s
theorem lt (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (hx : ∀ s, x s ≤ 2^n) (hy : ∀ s, y s ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)) (fun s => x s < y s) := by
  simpa using h.cast.lt g.cast n (by simpa) (by simpa)
theorem le (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (hx : ∀ s, x s ≤ 2^n) (hy : ∀ s, y s ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)+1) (fun s => x s ≤ y s) := by
  simpa using h.cast.le g.cast n (by simpa) (by simpa)
theorem eq (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (hx : ∀ s, x s ≤ 2^n) (hy : ∀ s, y s ≤ 2^n) :
    Test w S ((n+2)*(k+l+2)) (fun s => x s = y s) := by
  simpa using h.cast.eq g.cast n (by simpa) (by simpa)
end NDigits
theorem Codec.Easy.gate_ndigits {c : Codec α} {x : σ → α}
    (h : c.Easy w S k x) (hw : c.len ≤ max 4 w) (f : α → ℕ) :
    NDigits w S (c.len*k+1) (fun s => f (x s)) :=
  h.gate_digits hw (fun a => f a)
theorem Digits.toNat {x : σ → ℤ} (h : Digits w S k x) (n : ℕ)
    (bd : ∀ s, (x s).natAbs ≤ 2^n) :
    NDigits w S (k+k+1) (fun s => (x s).toNat) :=
  (Digits.ite (h.sign_test n bd) (.const (k:=0) 0) h).congr
    (by intro s; dsimp only; split <;> omega)
theorem Digits.natAbs {x : σ → ℤ} (h : Digits w S k x) (n : ℕ)
    (bd : ∀ s, (x s).natAbs ≤ 2^n) :
    NDigits w S (k+(n+2)*(k+3)+k+1) (fun s => (x s).natAbs) :=
  (Digits.ite (h.sign_test n bd) (h.neg n bd) h).congr
    (by intro s; dsimp only; split <;> omega)
theorem NDigits.sub {x y : σ → ℕ} (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (hx : ∀ s, x s ≤ 2^n) (hy : ∀ s, y s ≤ 2^n) :
    NDigits w S (2*((n+2)*(k+l+3))+1) (fun s => x s - y s) := by
  have bd (s) : ((x s : ℤ) - y s).natAbs ≤ 2^n := by
    have := hx s
    have := hy s
    omega
  rw [two_mul]
  exact ((h.cast.sub g.cast n bd).toNat n bd).congr (by intro; omega)
namespace Codec
@[simp] theorem len_fin (m : ℕ) : (fin m).len = Nat.clog 2 m := by
  change Nat.card (Fin _) = _
  simp
@[simp] theorem len_tiny (α : Type) [Finite α] : (tiny α).len = Nat.clog 2 (Nat.card α) :=
  len_fin _
theorem easy_fin_iff {x : σ → Fin m} :
    (fin m).Easy w S k x ↔ NDigits w S k (fun s => (x s).val) := by
  refine ⟨fun h i => ?_, fun h i => h i.val⟩
  cases lt_or_ge i (Nat.clog 2 m) with
  | inl hi => exact h ⟨i,hi⟩
  | inr hi => exact (Bit.const false).congr (fun s => (finBit_hi (x s) hi).symm)
theorem Easy.fin_val {x : σ → Fin m} (h : (fin m).Easy w S k x) :
    NDigits w S k (fun s => (x s).val) := easy_fin_iff.mp h
end Codec
theorem NDigits.fin {x : σ → ℕ} (h : NDigits w S k x) (m : ℕ) (hx : ∀ s, x s < m) :
    (Codec.fin m).Easy w S k (fun s => ⟨x s,hx s⟩) := Codec.easy_fin_iff.mpr h
theorem testBit_ofBits_fin (u : Fin n → Bool) (i : Fin n) :
    (Nat.ofBits u).testBit i = u i := by
  simp [i.isLt]
theorem NDigits.ofBits_iff {a : σ → Fin n → Bool} :
    NDigits w S k (fun s => Nat.ofBits (a s)) ↔
    ∀ i, Bit w S k (a · i) := by
  refine ⟨fun h i => (h.testBit i.val).congr (fun _ => testBit_ofBits_fin ..), fun h i => ?_⟩
  change Bit w S k (fun s => (Nat.ofBits (a s)).testBit i)
  simp only [Nat.testBit_ofBits]
  by_cases hi : i < n
  · simpa [hi] using h ⟨i,hi⟩
  · simpa [hi] using (Bit.const false : Bit w S k _)
namespace Codec
theorem ofBits_fin_val (x : Fin m) :
    Nat.ofBits (n:=Nat.clog 2 m) ((fin m).val x) = x.val :=
  (Nat.ofBits_testBit ..).trans
    (Nat.mod_eq_of_lt (x.isLt.trans_le (Nat.le_pow_clog (by decide) m)))
theorem range_fin (u : Fin (Nat.clog 2 m) → Bool) :
    u ∈ Set.range (fin m).val ↔ Nat.ofBits u < m :=
  ⟨by rintro ⟨x,rfl⟩; rw [ofBits_fin_val]; exact x.isLt,
    fun h => ⟨⟨_,h⟩,funext (testBit_ofBits_fin u)⟩⟩
theorem fast_fin (m : ℕ) : (fin m).Fast w ((Nat.clog 2 m + 3)*3) where
  len_le := by rw [len_fin]; omega
  test := by
    have hu : NDigits w (coords (Fin (Nat.clog 2 m))) 0 Nat.ofBits :=
      NDigits.ofBits_iff.mpr (fun i => .coord i)
    exact (hu.lt (.const (k:=0) m) (Nat.clog 2 m)
      (fun u => (Nat.ofBits_lt_two_pow u).le)
      (fun _ => Nat.le_pow_clog (by decide) m)).congr (fun u => (range_fin u).symm)
theorem fast_tiny (α : Type) [Finite α] :
    (tiny α).Fast w ((Nat.clog 2 (Nat.card α) + 3)*3) :=
  (fast_fin _).equiv _
theorem Easy.fin_lt {x y : σ → Fin m} (h : (fin m).Easy w S k x)
    (g : (fin m).Easy w S l y) :
    Test w S ((Nat.clog 2 m+3)*(k+l+3)) (fun s => x s < y s) :=
  h.fin_val.lt g.fin_val _
    (fun s => (x s).isLt.le.trans (Nat.le_pow_clog (by decide) m))
    (fun s => (y s).isLt.le.trans (Nat.le_pow_clog (by decide) m))
theorem Easy.fin_le {x y : σ → Fin m} (h : (fin m).Easy w S k x)
    (g : (fin m).Easy w S l y) :
    Test w S ((Nat.clog 2 m+3)*(k+l+3)+1) (fun s => x s ≤ y s) :=
  h.fin_val.le g.fin_val _
    (fun s => (x s).isLt.le.trans (Nat.le_pow_clog (by decide) m))
    (fun s => (y s).isLt.le.trans (Nat.le_pow_clog (by decide) m))
theorem range_signed (u : Fin (n+2) → Bool) :
    u ∈ Set.range (signed n).val ↔
      Nat.ofBits u ≤ 2^n ∨ Nat.ofBits (fun i => !(u i)) < 2^n := by
  have h : (2:ℕ)^n < 2^(n+2) := Nat.pow_lt_pow_right (by decide) (by omega)
  constructor
  · rintro ⟨⟨(a|a),ha⟩,rfl⟩
    · left
      change Nat.ofBits (fun i : Fin (n+2) => a.testBit i) ≤ _
      rw [Nat.ofBits_testBit, Nat.mod_eq_of_lt ((show a ≤ 2^n from ha).trans_lt h)]
      exact ha
    · right
      have ha' : a < 2^n := ha
      change Nat.ofBits (fun i : Fin (n+2) => !!(a.testBit i)) < _
      simp only [Bool.not_not, Nat.ofBits_testBit, Nat.mod_eq_of_lt (ha'.trans h)]
      exact ha'
  · rintro (hu|hu)
    · exact ⟨⟨Nat.ofBits u,hu⟩,funext (testBit_ofBits_fin u)⟩
    · refine ⟨⟨.negSucc (Nat.ofBits (fun i => !(u i))),hu⟩, funext ?_⟩
      intro (i : Fin (n+2))
      change (!(Nat.ofBits (fun j => !(u j))).testBit i) = u i
      rw [testBit_ofBits_fin, Bool.not_not]
theorem fast_signed (n : ℕ) : (signed n).Fast w (7*n+37) where
  len_le := by rw [len_signed]; omega
  test := by
    have hu : NDigits w (coords (Fin (n+2))) 0 Nat.ofBits :=
      NDigits.ofBits_iff.mpr (fun i => .coord i)
    have hv : NDigits w (coords (Fin (n+2))) 1 (fun u => Nat.ofBits (fun i => !(u i))) :=
      NDigits.ofBits_iff.mpr (fun i => (Bit.coord (k:=0) i).not)
    have h : (2:ℕ)^n ≤ 2^(n+2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hy := hu.le (.const (k:=0) (2^n)) (n+2)
      (fun _ => (Nat.ofBits_lt_two_pow _).le) (fun _ => h)
    have hn := hv.lt (.const (k:=0) (2^n)) (n+2)
      (fun _ => (Nat.ofBits_lt_two_pow _).le) (fun _ => h)
    exact ((hy.or hn).congr (fun u => (range_signed u).symm)).mono (by omega)
variable (c : Codec α)
public def pos : c.idx ≃ Fin c.len := Finite.equivFin _
public def encNat : α ↪ Fin (2^c.len) where
  toFun a := ⟨Nat.ofBits (fun i => c.val a (c.pos.symm i)), Nat.ofBits_lt_two_pow _⟩
  inj' a b e := by
    apply c.inj
    funext i
    have h :
        Nat.ofBits (fun i => c.val a (c.pos.symm i)) =
        Nat.ofBits (fun i => c.val b (c.pos.symm i)) := congrArg Fin.val e
    have h' := congrArg (Nat.testBit · (c.pos i)) h
    simpa only [testBit_ofBits_fin, Equiv.symm_apply_apply] using h'
public def embedFin (hm : 2^c.len ≤ m) : α ↪ Fin m :=
  c.encNat.trans (Fin.castLEEmb hm)
theorem testBit_encNat (a : α) (i : c.idx) :
    (c.encNat a).val.testBit (c.pos i) = c.val a i := by
  change (Nat.ofBits (fun j => c.val a (c.pos.symm j))).testBit _ = _
  rw [testBit_ofBits_fin, Equiv.symm_apply_apply]
theorem range_embedFin (hm : 2^c.len ≤ m) (j : Fin m) :
    j ∈ Set.range (c.embedFin hm) ↔
      j.val < 2^c.len ∧ (fun i => j.val.testBit (c.pos i)) ∈ Set.range c.val := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨(c.encNat a).isLt,a,funext (fun i => (c.testBit_encNat a i).symm)⟩
  · rintro ⟨hj,a,ha⟩
    refine ⟨a, Fin.ext ?_⟩
    change Nat.ofBits (fun i => c.val a (c.pos.symm i)) = j.val
    simp only [ha, Equiv.apply_symm_apply, Nat.ofBits_testBit, Nat.mod_eq_of_lt hj]
public abbrev order : LinearOrder α := LinearOrder.lift' c.encNat c.encNat.injective
variable {c} {x y : σ → α}
theorem easy_encNat_iff :
    (fin (2^c.len)).Easy w S k (fun s => c.encNat (x s)) ↔ c.Easy w S k x := by
  rw [easy_fin_iff]
  constructor
  · intro h i
    exact (h.testBit (c.pos i)).congr (fun _ => c.testBit_encNat ..)
  · intro h
    exact NDigits.ofBits_iff.mpr (fun i => h (c.pos.symm i))
theorem Easy.encNat (h : c.Easy w S k x) :
    (fin (2^c.len)).Easy w S k (fun s => c.encNat (x s)) := easy_encNat_iff.mpr h
theorem easy_embedFin_iff (hm : 2^c.len ≤ m) :
    (fin m).Easy w S k (fun s => c.embedFin hm (x s)) ↔ c.Easy w S k x := by
  rw [easy_fin_iff]
  exact (easy_fin_iff (x:=fun s => c.encNat (x s))).symm.trans easy_encNat_iff
theorem Easy.embedFin (h : c.Easy w S k x) (hm : 2^c.len ≤ m) :
    (fin m).Easy w S k (fun s => c.embedFin hm (x s)) := (easy_embedFin_iff hm).mpr h
theorem Easy.order_lt (h : c.Easy w S k x) (g : c.Easy w S l y) :
    Test w S ((c.len+3)*(k+l+3)) (fun s => c.order.lt (x s) (y s)) :=
  h.encNat.fin_val.lt g.encNat.fin_val _
    (fun _ => (c.encNat _).isLt.le) (fun _ => (c.encNat _).isLt.le)
theorem Easy.order_le (h : c.Easy w S k x) (g : c.Easy w S l y) :
    Test w S ((c.len+3)*(k+l+3)+1) (fun s => c.order.le (x s) (y s)) :=
  h.encNat.fin_val.le g.encNat.fin_val _
    (fun _ => (c.encNat _).isLt.le) (fun _ => (c.encNat _).isLt.le)
theorem Fast.range_embedFin (h : c.Fast w k) (hm : 2^c.len ≤ m) :
    Test w (fin m).src ((Nat.clog 2 m + 3) * 3 + k + 1)
      (fun j => j ∈ Set.range (c.embedFin hm)) := by
  have he := (Easy.id (w:=w) (k:=0) (fin m)).fin_val
  have hm' := Nat.le_pow_clog (b:=2) (by decide) m
  have hlt := he.lt (.const (k:=0) (2^c.len)) (Nat.clog 2 m)
    (fun j => j.isLt.le.trans hm') (fun _ => hm.trans hm')
  have hr := h.check_input (fun (j : Fin m) i => j.val.testBit (c.pos i))
    (fun i => he.testBit (c.pos i))
  exact (hlt.and hr).congr (fun j => (c.range_embedFin hm j).symm)
end Codec
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLLift ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {σ α β : Type} {w k : ℕ}
namespace Codec
variable {c : Codec α} {d : Codec β} {f : α → β} {p q : ℕ}
theorem Easy.from_input (c : Codec α) (g : σ → α) : c.Easy w (c.ofFn g) k g :=
  fun i => Bit.input ⟨i, rfl⟩
lemma Easy.decoder (h : c.Easy w (d.ofFn f) q _root_.id) :
    ∃ g : β → c.idx → Bool, (word _).Easy w d.src q g ∧ ∀ x, g (f x) = c.val x := by
  rw [← d.pull_src] at h
  choose t ht he using fun i => (h i).extend
  exact ⟨fun y i => t i y, ht, fun x => funext (fun i => he i x)⟩
lemma Easy.injective (h : c.Easy w (d.ofFn f) q _root_.id) : Function.Injective f := by
  obtain ⟨g, -, hg⟩ := h.decoder
  exact fun _ _ e => c.inj (by rw [← hg, ← hg, e])
theorem Fast.test_image_exists (hc : c.Fast w k) (hf : d.Easy w c.src p f)
    (hb : c.Easy w (d.ofFn f) q id) {R : α → Prop} {r : ℕ} (hr : Test w c.src r R) :
    Test w d.src (c.len*q + (k+r + d.len*(p+2)+2)) (fun y => ∃ x, f x = y ∧ R x) := by
  obtain ⟨g, hg, hgf⟩ := hb.decoder
  let T := d.src ∪ (word _).ofFn g
  have hread : (word _).Easy w T 0 g := (Easy.from_input _ _).more Set.subset_union_right
  have htest := (hc.test_exists hr).rewire (u := g) hread
  choose out ho he using fun i => (hf i).extend_src
  have checks : Test w T (d.len*(p+2)) (fun y => ∀ i, out i (g y) = d.val y i) := by
    apply Test.all
    intro i
    have t : Bit w T p (fun y => out i (g y)) := by simpa using (ho i).comp_word (u := g) hread
    exact t.eq (l := 0) ((Bit.src d i).more Set.subset_union_left)
  apply Test.after _ hg.make.keep
  refine ((htest.and checks).congr ?_).mono (by omega)
  intro y
  constructor
  · rintro ⟨⟨x, hx, h⟩, h'⟩
    exact ⟨x, d.inj (funext fun i => by rw [← he, hx, h']), h⟩
  · rintro ⟨x, rfl, h⟩
    exact ⟨⟨x, (hgf x).symm, h⟩, fun i => by rw [hgf, he]⟩
theorem Fast.test_image (hc : c.Fast w k) (hf : d.Easy w c.src p f)
    (hb : c.Easy w (d.ofFn f) q id) :
    Test w d.src (c.len*q + (k + d.len*(p+2)+2)) (fun y => y ∈ Set.range f) :=
  (hc.test_image_exists hf hb (r := 0) (.const True)).congr (by simp [Set.mem_range])
theorem Fast.digits_extend (hc : c.Fast w k) (hf : d.Easy w c.src p f)
    (hb : c.Easy w (d.ofFn f) q id) {z : α → ℤ} {r : ℕ} (hz : Digits w c.src r z) :
    Digits w d.src (c.len*q + (k+r + d.len*(p+2)+2)) (Function.extend f z (fun _ => 0)) := by
  intro i
  apply test_bit_iff.mp
  apply (hc.test_image_exists hf hb (hz i).test).congr
  intro y
  by_cases hy : ∃ x, f x = y
  · obtain ⟨x, rfl⟩ := hy
    simp [hb.injective.eq_iff, hb.injective.extend_apply]
  · rw [Function.extend_apply' _ _ _ hy]
    simp [show ∀ x, f x ≠ y from not_exists.mp hy]
    exact Nat.zero_testBit _
variable {I : Type}
public def patch (c : Codec α) (e : c.idx ↪ I) (x : α) : I → Bool :=
  Function.extend e (c.val x) (fun _ => false)
theorem patch_apply (e : c.idx ↪ I) (x : α) (i : c.idx) :
    c.patch e x (e i) = c.val x i :=
  e.injective.extend_apply ..
theorem patch_outside (e : c.idx ↪ I) (x : α) {j : I} (hj : j ∉ Set.range e) :
    c.patch e x j = false :=
  Function.extend_apply' _ _ _ hj
theorem patch_injective (e : c.idx ↪ I) : Function.Injective (c.patch e) :=
  fun _ _ h => c.inj (funext fun i => by rw [← patch_apply e, h, patch_apply])
public def intoFin (c : Codec α) {n : ℕ} (h : c.len ≤ n) : c.idx ↪ Fin n :=
  (Finite.equivFin c.idx).toEmbedding.trans (Fin.castLEEmb h)
variable [Finite I]
variable {S : Signals σ} {x : σ → α}
theorem Easy.patch (h : c.Easy w S k x) (e : c.idx ↪ I) :
    (word _).Easy w S k (fun s => c.patch e (x s)) := by
  intro j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hj
    exact (h i).congr (fun s => (patch_apply ..).symm)
  · exact (Bit.const false).congr (fun s => (patch_outside e _ hj).symm)
theorem Easy.of_patch {e : c.idx ↪ I}
    (h : (word _).Easy w S k (fun s => c.patch e (x s))) : c.Easy w S k x :=
  fun i => (h (e i)).congr (fun _ => patch_apply ..)
end Codec
public def JointPairs {I A : Type} (R : σ → Prop) (table : σ → I → A) (x : I → A) : Prop :=
  ∀ i j, ∃ t, R t ∧ table t i = x i ∧ table t j = x j
lemma JointPairs.of_mem {I A : Type} {R : σ → Prop} {table : σ → I → A} {t : σ} (h : R t) :
    JointPairs R table (table t) :=
  fun _ _ => ⟨t, h, rfl, rfl⟩
namespace JointPairs
variable {S D : Signals σ} {q : ℕ}
public abbrev Script (k q : ℕ) := Fin k → Fin q → Bool
private theorem helpers (hq : max 4 w ≤ q) (h : Makes w S k D)
    (I : Type) :
    ∃ H : σ → Script k q,
      ∀ (E : I → Set σ), (∀ i j, (E i ∩ E j).Nonempty) →
      ∀ x, (∀ b ∈ available S, ∃ i, ∀ t ∈ E i, b t = b x) →
      ∀ y : Script k q, (∀ l, ∃ i, ∀ t ∈ E i, H t l = y l) →
        H x = y ∧ ∀ b ∈ D, ∃ i, ∀ t ∈ E i, b t = b x := by
  induction h with
  | stop h =>
    refine ⟨fun _ _ _ => false, fun E hE x hx y hy => ⟨funext fun l => ?_, fun _ hb => hx _ (h hb)⟩⟩
    obtain ⟨i, hi⟩ := hy l
    obtain ⟨t, ht, _⟩ := hE i i
    exact hi t ht
  | @step S k D n hn A hA f _ ih =>
    obtain ⟨H, hH⟩ := ih
    let enc := (Codec.word _).patch (Fin.castLEEmb (hn.trans hq))
    have hi : Function.Injective enc := Codec.patch_injective _
    let recd (x) := enc (A · x)
    refine ⟨fun x => Fin.cons (recd x) (H x), fun E hE x hx y hy => ?_⟩
    obtain ⟨j, hj⟩ := hy 0
    simp only [Fin.cons_zero] at hj
    have ha (t) (ht : t ∈ E j) : (A · t) = (A · x) := by
      funext a
      obtain ⟨i, hb⟩ := hx _ (hA a)
      obtain ⟨u, hu, hui⟩ := hE j i
      exact (congrFun (hi ((hj t ht).trans (hj u hu).symm)) a).trans (hb u hui)
    have h0 : recd x = y 0 := by
      obtain ⟨t, ht, _⟩ := hE j j
      exact (congrArg enc (ha t ht)).symm.trans (hj t ht)
    rw [available_insert] at hH
    obtain ⟨he, h⟩ := hH E hE x
      (by
        rintro _ (rfl|hb)
        · exact ⟨j, fun t ht => congrArg f (ha t ht)⟩
        · exact hx _ hb)
      (fun l => y l.succ) (fun l => by simpa using hy l.succ)
    refine ⟨?_, h⟩
    simp only [h0, he]
    exact Fin.cons_self_tail y
public def view (c : Codec σ) (x : σ) (y : Script k q) : c.idx ⊕ Fin k → Fin q → Bool :=
  Sum.elim (fun i _ => c.val x i) y
theorem lift {c : Codec σ} {R : σ → Prop} (h : Test w c.src k R)
    (hq : max 4 w ≤ q) (hne : Nonempty (c.idx ⊕ Fin k)) :
    ∃ H : σ → Script k q, ∀ x y,
      (JointPairs R (fun t => view c t (H t)) (view c x y) ↔ R x ∧ H x = y) := by
  classical
  have hd := h.bit
  obtain ⟨H, hH⟩ := helpers hq hd (c.idx ⊕ Fin k)
  refine ⟨H, fun x y => ⟨fun hp => ?_, ?_⟩⟩
  · let E (i) := {t | R t ∧ view c t (H t) i = view c x y i}
    have hE (i j) : (E i ∩ E j).Nonempty :=
      let ⟨t, ht, hi, hj⟩ := hp i j
      ⟨t, ⟨ht, hi⟩, ht, hj⟩
    obtain ⟨he, hs⟩ := hH E hE x (by
      rintro _ (⟨i, rfl⟩|⟨b, rfl⟩)
      · exact ⟨.inl i, fun _ ht => congrFun ht.2 ⟨0, by omega⟩⟩
      · exact hne.elim fun i => ⟨i, fun _ _ => rfl⟩)
      y (fun l => ⟨.inr l, fun _ ht => ht.2⟩)
    obtain ⟨i, hi⟩ := hs _ rfl
    obtain ⟨t, ht, _⟩ := hE i i
    exact ⟨(decide_eq_decide.mp (hi t ht)).mp ht.1, he⟩
  · rintro ⟨hx, rfl⟩
    exact JointPairs.of_mem hx
section
open Codec
public abbrev scriptCodec (k q : ℕ) : Codec (Script k q) := pi fun _ => word _
public def count (c : Codec σ) (k : ℕ) := Nat.card ((c.idx ⊕ Fin k) × (c.idx ⊕ Fin k))
theorem count_eq (c : Codec σ) (k : ℕ) : count c k = (c.len + k) ^ 2 := by
  simp [count, Nat.card_prod, Nat.card_sum, len, pow_two]
public def width (c : Codec σ) (k q : ℕ) := Nat.clog 2 (count c k) + (q + q)
private def pair (c : Codec σ) (k : ℕ) :
    Fin (count c k) ≃ (c.idx ⊕ Fin k) × (c.idx ⊕ Fin k) :=
  (Finite.equivFin _).symm
private abbrev queryCodec (c : Codec σ) (k q : ℕ) :=
  (fin (count c k)).prod ((word (Fin q)).prod (word (Fin q)))
private theorem len_query (c : Codec σ) (k q : ℕ) : (queryCodec c k q).len = width c k q := by
  have e (m) : (fin m).len = Nat.clog 2 m := Nat.card_fin _
  simp [queryCodec, e, width]
variable {c : Codec σ} {n : ℕ}
public def request (hn : width c k q ≤ n) (x : σ) (y : Script k q)
    (i : Fin (count c k)) : Fin n → Bool :=
  (queryCodec c k q).patch ((queryCodec c k q).intoFin ((len_query ..).le.trans hn))
    (i, view c x y (pair c k i).1, view c x y (pair c k i).2)
theorem easy_request (hn : width c k q ≤ n) {S : Signals α} {r : ℕ}
    {x : α → σ} {y : α → Script k q}
    (hx : c.Easy w S r x) (hy : (scriptCodec k q).Easy w S r y)
    (i : Fin (count c k)) :
    (word _).Easy w S r (fun a => request hn (x a) (y a) i) := by
  have h (j : _) : (word _).Easy w S r (fun a => view c (x a) (y a) j) := by
    cases j with
    | inl j => exact fun _ => hx j
    | inr j => exact hy.apply j
  unfold request
  exact Easy.patch (Easy.prod (.const _) ((h _).prod (h _))) _
theorem realize (hn : width c k q ≤ n) (hq : max 4 w ≤ q) (hk : 0 < k)
    {R : σ → Prop} (h : Test w c.src k R) :
    ∃ (allow : (Fin n → Bool) → Bool) (H : σ → Script k q),
      ∀ x y, ((∀ i, allow (request hn x y i) = true) ↔ R x ∧ H x = y) := by
  classical
  obtain ⟨H, hH⟩ := lift h hq ⟨.inr ⟨0, hk⟩⟩
  let allow (r) := decide (∃ (x : σ) (i : Fin (count c k)), R x ∧ request hn x (H x) i = r)
  refine ⟨allow, H, fun x y => ⟨fun ha => (hH x y).mp ?_, ?_⟩⟩
  · intro j l
    obtain ⟨i, hi⟩ := (pair c k).surjective (j, l)
    obtain ⟨t, i', ht, he⟩ := of_decide_eq_true (ha i)
    unfold request at he
    have hp := patch_injective _ he
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, hp⟩ := hp
    exact ⟨t, ht, by rwa [hi] at hp⟩
  · rintro ⟨hx, rfl⟩ i
    exact decide_eq_true ⟨x, i, hx, rfl⟩
end
end JointPairs
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLRealize ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open scoped Classical
variable {σ τ α β I : Type}
variable {S : Signals σ} {w k l m : ℕ}
variable {J : Type}
namespace WirePlan
public abbrev Ref (I : Type) (k : ℕ) := Bool ⊕ I ⊕ Fin k
public def read (u : I → Bool) (t : Fin k → Bool) : Ref I k → Bool :=
  Sum.elim id (Sum.elim u t)
end WirePlan
open WirePlan (Ref read)
public structure WirePlan (I J : Type) (w k : ℕ) where
  arg : Fin k → Fin (max 4 w) → Ref I k
  op : Fin k → (Fin (max 4 w) → Bool) → Bool
  out : J → Ref I k
  trace : (I → Bool) → Fin k → Bool
  trace_iff (u : I → Bool) (t : Fin k → Bool) :
    t = trace u ↔ ∀ i, t i = op i (fun j => read u t (arg i j))
namespace WirePlan
public def eval (P : WirePlan I J w k) (u : I → Bool) (j : J) : Bool :=
  read u (P.trace u) (P.out j)
private def fromIn (k : ℕ) : Bool ⊕ I → Ref I k := Sum.map id Sum.inl
private theorem read_fromIn (u : I → Bool) (t : Fin k → Bool) (a : Bool ⊕ I) :
    read u t (fromIn k a) = Sum.elim id u a := by cases a <;> rfl
private theorem blank (w k : ℕ) (outs : J → Bool ⊕ I) :
    ∃ P : WirePlan I J w k, ∀ u j, P.eval u j = Sum.elim id u (outs j) :=
  ⟨{ arg := fun _ _ => .inl false
     op := fun _ _ => false
     out := fun j => fromIn k (outs j)
     trace := fun _ _ => false
     trace_iff := fun _ _ => funext_iff }, fun _ _ => read_fromIn ..⟩
private def extend (b : Bool) (u : I → Bool) : Option I → Bool :=
  (·.elim b u)
private def shift : Ref (Option I) k → Ref I (k+1)
  | .inl b => .inl b
  | .inr (.inl none) => .inr (.inr 0)
  | .inr (.inl (some i)) => .inr (.inl i)
  | .inr (.inr g) => .inr (.inr g.succ)
private theorem read_shift (u : I → Bool) (t : Fin (k+1) → Bool) (a : Ref (Option I) k) :
    read u t (shift a) = read (extend (t 0) u) (Fin.tail t) a := by
  rcases a with (_|((_|_)|_)) <;> rfl
private theorem cons (A : Fin (max 4 w) → Bool ⊕ I)
    (f : (Fin (max 4 w) → Bool) → Bool)
    (P : WirePlan (Option I) J w k) :
    ∃ Q : WirePlan I J w (k+1), ∀ u,
      Q.eval u = P.eval (extend (f (fun i => Sum.elim id u (A i))) u) := by
  let b (u : I → Bool) := f (fun i => Sum.elim id u (A i))
  let v (u : I → Bool) := extend (b u) u
  let tr (u : I → Bool) : Fin (k+1) → Bool := Fin.cons (b u) (P.trace (v u))
  refine ⟨{ arg := Fin.cons (fun i => fromIn _ (A i)) (fun g i => shift (P.arg g i))
            op := Fin.cons f P.op
            out := fun j => shift (P.out j)
            trace := tr
            trace_iff := ?_ }, ?_⟩
  swap
  · intro u
    funext j
    change read u (tr u) (shift (P.out j)) = read (v u) (P.trace (v u)) (P.out j)
    simp [tr, read_shift, v]
  · intro u t
    rw [Fin.forall_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, read_fromIn, read_shift]
    change t = tr u ↔ t 0 = b u ∧ ∀ i, Fin.tail t i = _
    rw [← P.trace_iff]
    constructor
    · rintro rfl
      simp [tr, v]
    · rintro ⟨h0,h⟩
      calc
        _ = Fin.cons (t 0) (Fin.tail t) := (Fin.cons_self_tail t).symm
        _ = _ := by rw [h,h0]
private theorem from_available {x : σ → I → Bool} {a : σ → Bool}
    (hs : S ⊆ Set.range (fun i s => x s i)) (ha : a ∈ available S) :
    ∃ r, ∀ s, Sum.elim id (x s) r = a s := by
  rcases ha with (ha|⟨b,rfl⟩)
  · obtain ⟨i,rfl⟩ := hs ha
    exact ⟨.inr i, fun _ => rfl⟩
  · exact ⟨.inl b, fun _ => rfl⟩
end WirePlan
open WirePlan in
theorem Makes.realize_from {D : Signals σ} (h : Makes w S k D)
    (x : σ → I → Bool) (hx : S ⊆ Set.range (fun i s => x s i))
    (y : σ → J → Bool) (hy : ∀ j, (y · j) ∈ D) :
    ∃ P : WirePlan I J w k, ∀ s, P.eval (x s) = y s := by
  induction h generalizing I with
  | @stop _ k _ hd =>
    choose r hr using fun j => from_available hx (hd (hy j))
    obtain ⟨P,hP⟩ := blank w k r
    exact ⟨P, fun s => funext (fun j => (hP _ j).trans (hr j s))⟩
  | @step S _ _ n hn A hA f _ ih =>
    let b (s : σ) := f (A · s)
    let v (s : σ) := WirePlan.extend (b s) (x s)
    have hv : insert b S ⊆ Set.range (fun i s => v s i) := by
      rintro a (rfl|ha)
      · exact ⟨none,rfl⟩
      · obtain ⟨i,rfl⟩ := hx ha
        exact ⟨some i,rfl⟩
    obtain ⟨P,hP⟩ := ih v hv hy
    choose r hr using fun i => from_available hx (hA i)
    let R : Fin (max 4 w) → Bool ⊕ I :=
      Function.extend (Fin.castLEEmb hn) r (fun _ => .inl false)
    let F (u : Fin (max 4 w) → Bool) := f (fun i => u (Fin.castLEEmb hn i))
    obtain ⟨Q,hQ⟩ := WirePlan.cons R F P
    refine ⟨Q, fun s => ?_⟩
    have hb : F (fun i => Sum.elim id (x s) (R i)) = b s :=
      congrArg f (funext (fun i => by
        dsimp only
        rw [show R (Fin.castLEEmb hn i) = r i from (Fin.castLEEmb hn).injective.extend_apply ..]
        exact hr i s))
    rw [hQ, hb]
    exact hP s
theorem Makes.realize {y : (I → Bool) → J → Bool}
    (h : Makes w (coords I) k (Set.range (fun j u => y u j))) :
    ∃ P : WirePlan I J w k, P.eval = y := by
  obtain ⟨P,hP⟩ := h.realize_from id Set.Subset.rfl y (fun j => ⟨j,rfl⟩)
  exact ⟨P, funext hP⟩
namespace Codec.Fast
theorem realize {c : Codec α} (h : c.Fast w k)
    (y : α → J → Bool) (hy : Makes w c.src l (Set.range (fun j a => y a j)))
    (hm : k+l ≤ m) :
    ∃ P : WirePlan c.idx (Option J) w m,
      (∀ u, P.eval u none = true ↔ u ∈ Set.range c.val) ∧
      ∀ a j, P.eval (c.val a) (some j) = y a j := by
  obtain ⟨D,hD,hsub⟩ := hy.extend (coords_pull_val c).symm.subset
  choose v hv he using fun j => hsub (Set.mem_range_self j)
  let z (u : c.idx → Bool) : Option J → Bool :=
    (·.elim (decide (u ∈ Set.range c.val)) (fun j => v j u))
  have hz : Makes w (coords c.idx) m (Set.range (fun j u => z u j)) := by
    apply ((Makes.union h.test.bit hD).mono hm).sub
    rintro _ ⟨(_|j),rfl⟩
    · left; exact Set.mem_singleton _
    · exact .inr (hv _)
  obtain ⟨P,hP⟩ := hz.realize
  refine ⟨P, ?_⟩
  rw [hP]
  exact ⟨by simp [z], fun a j => congrFun (he j) a⟩
theorem realize_easy {c : Codec α} (h : c.Fast w k)
    {d : Codec β} {y : α → β} (hy : d.Easy w c.src l y)
    (hm : k+d.len*l ≤ m) :
    ∃ P : WirePlan c.idx (Option d.idx) w m,
      (∀ u, P.eval u none = true ↔ u ∈ Set.range c.val) ∧
      ∀ a j, P.eval (c.val a) (some j) = d.val (y a) j :=
  h.realize (fun a => d.val (y a)) hy.make hm
end Codec.Fast
variable {b n : ℕ}
public structure RealizationLoom {α : Type} {b : ℕ} (lab : α → Fin b → Bool)
    (wt : α → ℤ) (n m : ℕ) where
  le : b ≤ m+1
  Word : Type
  [finite : Finite Word]
  ok : Fin (n+1) → Fin (m+1) → Bool → Word → Prop
  bit : Word → Bool
  score : Word → ℤ
  small : ∀ v, (score v).natAbs ≤ 1
  row : α → Fin (n+1) → Bool
  col : α → Fin (m+1) → Word
  inj : Function.Injective row
  valid : ∀ a i j, ok i j (row a i) (col a j)
  onto : ∀ u v, (∀ i j, ok i j (u i) (v j)) → ∃ a, row a = u ∧ col a = v
  score_col : ∀ a j, score (col a j) = wt a
  bit_col : ∀ a j, bit (col a (Fin.castLE le j)) = lab a j
public noncomputable instance _inst_91d9_finite_1 : ∀ {α : Type} {b : ℕ} {lab : α → Fin b → Bool} {wt : α → ℤ} {n m : ℕ} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.RealizationLoom lab wt n m), Finite.{1} self.Word := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.RealizationLoom.finite
namespace WirePlan
private abbrev Slot (w : ℕ) :=
  Option (Fin 2 ⊕ Unit ⊕ Unit ⊕ Fin (max 4 w))
private abbrev Word (w : ℕ) := Slot w → Bool
variable (P : WirePlan I (Option (Fin 2 ⊕ Fin b)) w (m+1))
private abbrev smallQ (i : Fin 2) : Slot w := some (.inl i)
private abbrev bitQ : Slot w := some (.inr (.inl ()))
private abbrev rowQ : Slot w := some (.inr (.inr (.inl ())))
private abbrev argQ (i : Fin (max 4 w)) : Slot w := some (.inr (.inr (.inr i)))
private def query (j : Fin (m+1)) : Slot w → Ref I (m+1)
  | none => P.out none
  | some (.inl i) => P.out (some (.inl i))
  | some (.inr (.inl _)) =>
      if h : j.val < b then P.out (some (.inr ⟨j,h⟩)) else .inl false
  | some (.inr (.inr (.inl _))) => .inr (.inr j)
  | some (.inr (.inr (.inr k))) => P.arg j k
private def rows (u : I → Bool) : Ref I (m+1) → Bool := read u (P.trace u)
private def cols (u : I → Bool) (j : Fin (m+1)) : Word w :=
  fun s => rows P u (query P j s)
private def ok (i : Ref I (m+1)) (j : Fin (m+1)) (h : Bool) (v : Word w) : Prop :=
  (∀ d, i = .inl d → h = d) ∧
  (∀ s, i = query P j s → h = v s) ∧
  v none = true ∧ v rowQ = P.op j (v <| argQ ·)
private theorem valid (u : I → Bool) (hu : P.eval u none = true) (i j) :
    ok P i j (rows P u i) (cols P u j) :=
  ⟨by rintro _ rfl; rfl, by rintro _ rfl; rfl, hu, ((P.trace_iff u _).mp rfl) j⟩
private theorem onto (r v) (h : ∀ i j, ok P i j (r i) (v j)) :
    ∃ u, P.eval u none = true ∧ rows P u = r ∧ cols P u = v := by
  let u (i : I) := r (.inr (.inl i))
  let t (j : Fin (m+1)) := r (.inr (.inr j))
  have hr : read u t = r := by
    funext i
    rcases i with (d|(_|_))
    · exact ((h (.inl d) 0).1 d rfl).symm
    · rfl
    · rfl
  have hv (j s) : read u t (query P j s) = v j s := by
    rw [hr]
    exact (h _ j).2.1 s rfl
  have ht : t = P.trace u := by
    apply (P.trace_iff _ _).mpr
    intro j
    exact (hv j rowQ).trans ((h (.inl false) j).2.2.2.trans
      (congrArg _ (funext (fun i => (hv j (argQ i)).symm))))
  rw [ht] at hr hv
  exact ⟨u,(hv 0 none).trans (h (.inl false) 0).2.2.1,hr,funext (fun j => funext (hv j))⟩
private theorem rows_inj : Function.Injective (rows P) :=
  fun _ _ h => funext (fun i => congrFun h (.inr (.inl i)))
private def score (v : Word w) : ℤ :=
  if v (smallQ 1) then -1 else if v (smallQ 0) then 1 else 0
private theorem small (v : Word w) : (score v).natAbs ≤ 1 := by
  unfold score
  split
  · decide
  split <;> decide
private theorem score_of (v : Word w) (z : ℤ) (hz : z.natAbs ≤ 1)
    (hv : ∀ i : Fin 2, v (smallQ i) = z.testBit i.val) :
    score v = z := by
  rw [score, hv, hv]
  have : z = -1 ∨ z = 0 ∨ z = 1 := by omega
  rcases this with (rfl|rfl|rfl) <;> decide
private theorem score_cols (u : I → Bool) (z : ℤ) (hz : z.natAbs ≤ 1)
    (h : ∀ i : Fin 2, P.eval u (some (.inl i)) = z.testBit i.val) (j) :
    score (cols P u j) = z :=
  score_of _ _ hz h
private theorem bit_cols (u : I → Bool) (hb : b ≤ m+1) (j : Fin b) :
    cols P u (Fin.castLE hb j) bitQ = P.eval u (some (.inr j)) := by
  rw [cols]
  simp [query, j.isLt]
  rfl
private theorem card_word (w : ℕ) :
    Nat.card (Word w) ≤ 2^(max 4 w + 5) := by
  simp [Word, Slot, Nat.card_eq_fintype_card]
  exact Nat.pow_le_pow_right (by decide) (by omega)
end WirePlan
open WirePlan in
theorem Codec.Fast.loom {c : Codec α} (h : c.Fast w k)
    {lab : α → Fin b → Bool} (hl : (Codec.word (Fin b)).Easy w c.src k lab)
    {wt : α → ℤ} (hw : Digits w c.src k wt) (hs : ∀ a, (wt a).natAbs ≤ 1)
    (hb : b ≤ m+1) (hm : k + (2+b)*k ≤ m+1) :
    ∃ L : RealizationLoom lab wt (2+c.len+m) m,
      Nat.card L.Word ≤ 2^(max 4 w + 5) := by
  let y (a : α) : Fin 2 ⊕ Fin b → Bool :=
    Sum.elim (fun i => (wt a).testBit i) (lab a)
  have hy (j) : Bit w c.src k (y · j) := by
    cases j with
    | inl i => exact hw i
    | inr i => exact hl i
  obtain ⟨P,hP,hout⟩ := h.realize y (Makes.range hy)
    (m:=m+1) (by simpa [Nat.card_sum] using hm)
  let e : Fin (2+c.len+m+1) ≃ Ref c.idx (m+1) :=
    (Finite.equivFinOfCardEq (by simp [Ref, Nat.card_sum, len, add_assoc])).symm
  refine ⟨{
    le := hb
    Word := Word w
    ok := fun i => ok P (e i)
    bit := (· bitQ)
    score := score
    small := small
    row := fun a i => rows P (c.val a) (e i)
    col := fun a => cols P (c.val a)
    inj := ?_
    valid := fun a i j => valid P _ ((hP _).mpr ⟨a,rfl⟩) _ j
    onto := ?_
    score_col := fun a => score_cols P _ _ (hs a) (fun i => hout a (.inl i))
    bit_col := fun a j => (bit_cols P _ hb j).trans (hout a (.inr j))
  }, card_word _⟩
  · intro a b he
    apply c.inj
    apply rows_inj P
    funext i
    obtain ⟨i,rfl⟩ := e.surjective i
    exact congrFun he i
  · intro r v hv
    obtain ⟨u,hu,hr,hc⟩ := onto P (r ∘ e.symm) v (by
      intro i j
      obtain ⟨i,rfl⟩ := e.surjective i
      simpa using hv i j)
    obtain ⟨a,rfl⟩ := (hP _).mp hu
    exact ⟨a, by simp [hr], hc⟩
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorGraded ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Graded
public structure Budget where
  w : ℕ
  fuel : ℕ → ℕ
  big (n : ℕ) : 4096 ≤ fuel n
  pow (n : ℕ) : fuel n ^ 32 ≤ fuel (n+1)
public structure Source (σ : Type) where
  b : Budget
  inputs : Signals σ
variable {σ α β I : Type}
public structure Recognize (b : Budget) (n : ℕ) (c : Codec α) : Prop where
  fast : c.Fast b.w (b.fuel n)
public structure Access (S : Source σ) (n : ℕ) (c : Codec α) (x : σ → α) : Prop where
  len : c.len ≤ S.b.fuel n
  easy : c.Easy S.b.w S.inputs (S.b.fuel n) x
public structure Query (S : Source σ) (n : ℕ) (P : σ → Prop) : Prop where
  test : Test S.b.w S.inputs (S.b.fuel n) P
public structure Amount (S : Source σ) (n : ℕ) (x : σ → ℕ) : Prop where
  bound : ∀ s, x s ≤ 2 ^ S.b.fuel n
  digits : Digits S.b.w S.inputs (S.b.fuel n) (fun s => (x s : ℤ))
namespace Budget
variable (b : Budget) {n m : ℕ}
theorem pow' (n : ℕ) {k} (hk : k ≤ 32) : b.fuel n ^ k ≤ b.fuel (n+1) :=
  le_trans (Nat.pow_le_pow_right (by have := b.big n; omega) hk) (b.pow n)
theorem jump (n) : 4096 * b.fuel n ≤ b.fuel (n+1) := calc
  _ ≤ b.fuel n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (b.big n)
  _ ≤ _ := b.pow' n (by decide)
theorem mono : Monotone b.fuel :=
  monotone_nat_of_le_succ fun n => by have := b.jump n; omega
theorem base (n) : b.fuel 0 ≤ b.fuel n := b.mono (Nat.zero_le _)
theorem left (n m) : b.fuel n ≤ b.fuel (max n m) := b.mono (le_max_left ..)
theorem right (n m) : b.fuel m ≤ b.fuel (max n m) := b.mono (le_max_right ..)
theorem add_two (n m) :
    b.fuel n + b.fuel m + 1 ≤ b.fuel (max n m + 1) := by
  have := b.jump (max n m)
  have := b.left n m
  have := b.right n m
  have := b.big n
  omega
theorem add_three (n m l) :
    b.fuel n + b.fuel m + b.fuel l + 1 ≤ b.fuel (max n (max m l) + 1) := by
  have := b.jump (max n (max m l))
  have := b.left n (max m l)
  have := b.right n (max m l)
  have := b.left m l
  have := b.right m l
  have := b.big n
  omega
theorem square (n) : 4096 * b.fuel n ≤ b.fuel n ^ 2 := by
  rw [pow_two]
  exact Nat.mul_le_mul_right _ (b.big n)
theorem repeat_cost {n k l} (hk : k ≤ b.fuel n) (hl : l ≤ b.fuel n ^ 2) :
    k * l ≤ b.fuel (n+1) := calc
  _ ≤ b.fuel n ^ (2+1) := by rw [pow_succ, mul_comm _ (b.fuel n)]; exact Nat.mul_le_mul hk hl
  _ ≤ _ := b.pow' n (by decide)
theorem repeats (n) {k} (hk : k ≤ b.fuel 0) :
    k * (b.fuel n + 1) ≤ b.fuel (n+1) :=
  b.repeat_cost (hk.trans (b.base n)) (by have := b.big n; have := b.square n; omega)
end Budget
variable {b : Budget} {S : Source σ} {n m l : ℕ}
variable {c : Codec α} {d : Codec β} {e : Codec I}
namespace Recognize
theorem mono (h : Recognize b n c) (le : n ≤ m) : Recognize b m c :=
  ⟨h.fast.mono (b.mono le)⟩
theorem prod (h : Recognize b n c) (g : Recognize b m d) :
    Recognize b (max n m + 1) (c.prod d) :=
  ⟨(h.fast.prod g.fast).mono (b.add_two ..)⟩
theorem array [Finite I] (h : Recognize b n c) (hI : Nat.card I ≤ b.fuel 0) :
    Recognize b (n+1) (Codec.pi (fun _ : I => c)) :=
  ⟨(Codec.Fast.pi (fun _ => h.fast)).mono (b.repeats _ hI)⟩
end Recognize
variable {P Q : σ → Prop}
namespace Query
theorem const (p : Prop) : Query S 0 (fun _ => p) := ⟨.const p⟩
theorem mono (h : Query S n P) (le : n ≤ m) : Query S m P :=
  ⟨h.test.mono (S.b.mono le)⟩
theorem congr (h : Query S n P) (he : ∀ s, P s ↔ Q s) : Query S n Q :=
  ⟨h.test.congr he⟩
theorem not (h : Query S n P) : Query S (n+1) (fun s => ¬P s) :=
  ⟨h.test.not.mono (by have := S.b.big n; have := S.b.jump n; omega)⟩
theorem and (h : Query S n P) (g : Query S m Q) :
    Query S (max n m + 1) (fun s => P s ∧ Q s) :=
  ⟨(h.test.and g.test).mono (S.b.add_two ..)⟩
theorem or (h : Query S n P) (g : Query S m Q) :
    Query S (max n m + 1) (fun s => P s ∨ Q s) :=
  ⟨(h.test.or g.test).mono (S.b.add_two ..)⟩
theorem imp (h : Query S n P) (g : Query S m Q) :
    Query S (max n m + 1) (fun s => P s → Q s) :=
  ⟨(h.test.imp g.test).mono (S.b.add_two ..)⟩
variable [Finite I] {R : I → σ → Prop}
theorem all (hI : Nat.card I ≤ S.b.fuel 0) (h : ∀ i, Query S n (R i)) :
    Query S (n+1) (fun s => ∀ i, R i s) :=
  ⟨(Test.all (fun i => (h i).test)).mono (S.b.repeats _ hI)⟩
theorem ex (hI : Nat.card I ≤ S.b.fuel 0) (h : ∀ i, Query S n (R i)) :
    Query S (n+1) (fun s => ∃ i, R i s) :=
  ⟨(Test.ex (fun i => (h i).test)).mono (S.b.repeats _ hI)⟩
end Query
namespace Access
variable {x y : σ → α}
theorem mono (h : Access S n c x) (le : n ≤ m) : Access S m c x :=
  ⟨h.len.trans (S.b.mono le), h.easy.mono (S.b.mono le)⟩
theorem prod {z : σ → β} (h : Access S n c x) (g : Access S m d z) :
    Access S (max n m + 1) (c.prod d) (fun s => (x s, z s)) := by
  have add := S.b.add_two n m
  exact ⟨by rw [Codec.len_prod]; exact (Nat.add_le_add h.len g.len).trans (by omega),
    (h.easy.mono (by omega)).prod (g.easy.mono (by omega))⟩
theorem fst {z : σ → α × β} (h : Access S n (c.prod d) z) :
    Access S n c (fun s => (z s).1) :=
  ⟨(by rw [Codec.len_prod]; omega : _ ≤ (c.prod d).len).trans h.len, h.easy.fst⟩
theorem snd {z : σ → α × β} (h : Access S n (c.prod d) z) :
    Access S n d (fun s => (z s).2) :=
  ⟨(by rw [Codec.len_prod]; omega : _ ≤ (c.prod d).len).trans h.len, h.easy.snd⟩
theorem get [Finite I] {z : σ → I → α}
    (h : Access S n (Codec.pi fun _ : I => c) z) (i : I) :
    Access S n c (fun s => z s i) := by
  refine ⟨le_trans ?_ h.len, h.easy.apply i⟩
  exact Nat.card_le_card_of_injective (fun j => ⟨i, j⟩) (fun _ _ he => congrArg (fun z => z.2) he)
theorem eq (h : Access S n c x) (g : Access S m c y) :
    Query S (max n m + 1) (fun s => x s = y s) := by
  refine ⟨(h.easy.eq g.easy).mono (S.b.repeat_cost (h.len.trans (S.b.left n m)) ?_)⟩
  have := S.b.left n m
  have := S.b.right n m
  have := S.b.big n
  have := S.b.square (max n m)
  omega
theorem eq_const (h : Access S n c x) (a : α) :
    Query S (n+1) (fun s => x s = a) := by
  refine ⟨(h.easy.eq_const a).mono (S.b.repeat_cost h.len ?_)⟩
  have := S.b.big n
  have := S.b.square n
  omega
theorem ite [DecidablePred P] (h : Query S n P) (g : Access S m c x) (f : Access S l c y) :
    Access S (max n (max m l) + 1) c (fun s => if P s then x s else y s) :=
  ⟨g.len.trans (S.b.mono (by omega)), (Codec.Easy.ite h.test g.easy f.easy).mono (S.b.add_three ..)⟩
end Access
namespace Amount
variable {x y : σ → ℕ}
theorem const (k : ℕ) (hk : k ≤ 2 ^ S.b.fuel 0) :
    Amount S 0 (fun _ => k) :=
  ⟨fun _ => hk, .const _⟩
theorem tiny (k : ℕ) (hk : k ≤ 4096 := by decide) : Amount S 0 (fun _ => k) :=
  const k ((hk.trans (S.b.big _)).trans Nat.lt_two_pow_self.le)
theorem mono (h : Amount S n x) (le : n ≤ m) : Amount S m x :=
  ⟨fun s => (h.bound s).trans (Nat.pow_le_pow_right (by decide) (S.b.mono le)),
    h.digits.mono (S.b.mono le)⟩
theorem ite [DecidablePred P] (h : Query S n P) (g : Amount S m x) (f : Amount S l y) :
    Amount S (max n (max m l) + 1) (fun s => if P s then x s else y s) := by
  refine ⟨fun s => ?_, ?_⟩
  · split
    · exact (g.mono (by omega)).bound s
    · exact (f.mono (by omega)).bound s
  · exact ((Digits.ite h.test g.digits f.digits).mono (S.b.add_three ..)).congr
      (fun s => by cases Decidable.em (P s) <;> simp [*])
end Amount
public class Numeric : Prop where
  fin (b : Budget) (k : ℕ) (hk : k ≤ 2 ^ b.fuel 0) :
    Recognize b 1 (Codec.fin k)
  val {σ : Type} {S : Source σ} {n k : ℕ} {x : σ → Fin k} (h : Access S n (Codec.fin k) x) :
    Amount S n (fun s => (x s).val)
  add {σ : Type} {S : Source σ} {n : ℕ} {x y : σ → ℕ} (h : Amount S n x) (g : Amount S n y) :
    Amount S (n+1) (fun s => x s + y s)
  scale {σ : Type} {S : Source σ} {n : ℕ} {x : σ → ℕ} (h : Amount S n x) {k : ℕ} (hk : k ≤ 2 ^ S.b.fuel 0) :
    Amount S (n+1) (fun s => k * x s)
  lt {σ : Type} {S : Source σ} {n : ℕ} {x y : σ → ℕ} (h : Amount S n x) (g : Amount S n y) :
    Query S (n+1) (fun s => x s < y s)
  le {σ : Type} {S : Source σ} {n : ℕ} {x y : σ → ℕ} (h : Amount S n x) (g : Amount S n y) :
    Query S (n+1) (fun s => x s ≤ y s)
  eq {σ : Type} {S : Source σ} {n : ℕ} {x y : σ → ℕ} (h : Amount S n x) (g : Amount S n y) :
    Query S (n+1) (fun s => x s = y s)
variable [Numeric]
theorem Access.val {k} {x : σ → Fin k} (h : Access S n (Codec.fin k) x) :
    Amount S n (fun s => (x s).val) :=
  Numeric.val h
namespace Amount
variable {x y : σ → ℕ}
theorem scale (h : Amount S n x) {k : ℕ} (hk : k ≤ 2 ^ S.b.fuel 0) :
    Amount S (n+1) (fun s => k * x s) :=
  Numeric.scale h hk
theorem add (h : Amount S n x) (g : Amount S m y) :
    Amount S (max n m + 1) (fun s => x s + y s) :=
  Numeric.add (h.mono (le_max_left ..)) (g.mono (le_max_right ..))
theorem lt (h : Amount S n x) (g : Amount S m y) :
    Query S (max n m + 1) (fun s => x s < y s) :=
  Numeric.lt (h.mono (le_max_left ..)) (g.mono (le_max_right ..))
theorem le (h : Amount S n x) (g : Amount S m y) :
    Query S (max n m + 1) (fun s => x s ≤ y s) :=
  Numeric.le (h.mono (le_max_left ..)) (g.mono (le_max_right ..))
theorem eq (h : Amount S n x) (g : Amount S m y) :
    Query S (max n m + 1) (fun s => x s = y s) :=
  Numeric.eq (h.mono (le_max_left ..)) (g.mono (le_max_right ..))
end Amount
end Graded
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.Clip ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {I : Type} [Fintype I]
open Finset
omit [Fintype I] in
theorem prod_two_zpow (s : Finset I) (e : I → ℤ) :
    ∏ i ∈ s, (2 : ℝ) ^ e i = 2 ^ ∑ i ∈ s, e i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, ih, sum_insert hi, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
theorem err_eq_zpow (n : ℕ) : err n = 2 ^ (-(n : ℤ)) := by
  rw [err, zpow_neg, zpow_natCast]
omit [Fintype I] in
theorem abs_prod_le_two_zpow {s : Finset I} {f : I → ℝ} {e : I → ℤ}
    (h : ∀ i ∈ s, |f i| ≤ 2 ^ e i) {m : ℤ} (hm : ∑ i ∈ s, e i ≤ m) :
    |∏ i ∈ s, f i| ≤ 2 ^ m := by
  apply le_trans _ (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm)
  rw [← prod_two_zpow]
  apply le_trans (map_prod absHom f _).le
  exact prod_le_prod (fun i _ => abs_nonneg _) h
omit [Fintype I] in
theorem abs_sum_le_two_zpow {s : Finset I} {f : I → ℝ} {e : ℤ}
    (h : ∀ i ∈ s, |f i| ≤ 2 ^ e) {b : ℕ} (hc : s.card ≤ 2^b)
    {m : ℤ} (hm : b + e ≤ m) :
    |∑ i ∈ s, f i| ≤ 2 ^ m := by
  calc
    _ ≤ ∑ i ∈ s, |f i| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _i ∈ s, (2 : ℝ)^e := sum_le_sum h
    _ ≤ 2 ^ ((b:ℤ)+e) := by
      rw [sum_const, nsmul_eq_mul, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_natCast]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (zpow_nonneg (by norm_num) _)
    _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) hm
private theorem abs_mul_le_two {x y : ℝ} {a b c : ℤ}
    (hx : |x| ≤ 2 ^ a) (hy : |y| ≤ 2 ^ b) (hc : a+b ≤ c) :
    |x*y| ≤ 2 ^ c := by
  rw [abs_mul]
  apply le_trans (mul_le_mul hx hy (abs_nonneg _) (zpow_nonneg (by norm_num) _))
  rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
  exact zpow_le_zpow_right₀ (by norm_num) hc
private theorem abs_sub_le_two {x y : ℝ} {a b : ℤ}
    (hx : |x| ≤ 2 ^ a) (hy : |y| ≤ 2 ^ a) (hab : a+1 ≤ b) :
    |x-y| ≤ 2 ^ b := by
  apply le_trans (abs_sub _ _)
  apply le_trans (add_le_add hx hy)
  apply le_trans _ (zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) hab)
  rw [zpow_add_one₀ (by norm_num : (2:ℝ) ≠ 0), mul_two]
private theorem abs_two_zpow_le (a : ℤ) : |(2:ℝ) ^ a| ≤ 2 ^ a :=
  (abs_of_nonneg (zpow_nonneg (by norm_num) _)).le
private theorem abs_sum_product_tail [DecidableEq I] {J : I → Type} [∀ i, Fintype (J i)]
    (f : (i : I) → J i → ℝ) (low : (i : I) → J i → Prop) [∀ i, DecidablePred (low i)]
    (omitSet : Finset I → Prop) [DecidablePred omitSet]
    (a fee : ℤ)
    (hlo : ∀ i, |∑ j with low i j, f i j| ≤ 2 ^ (a - fee))
    (hrest : ∀ i, |∑ j with ¬low i j, f i j| ≤ 2 ^ a)
    (b : ℤ)
    (hcost : ∀ S, omitSet S → Fintype.card I * (a+1) - S.card * fee ≤ b) :
    |∑ j : ∀ i, J i with omitSet {i | low i (j i)}, ∏ i, f i (j i)| ≤ 2 ^ b := by
  let L (j : ∀ i, J i) : Finset I := {i | low i (j i)}
  rw [← sum_fiberwise_of_maps_to (t := univ.filter omitSet) (g := L)
    (by intro j hj; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩)]
  apply abs_sum_le_two_zpow (e := b - Fintype.card I) (b := Fintype.card I)
  · intro S hS
    have hs := (mem_filter.mp hS).2
    rw [show (univ.filter (fun j => omitSet (L j))).filter (L · = S) =
        univ.filter (L · = S) by ext j; simp; intro h; rwa [h]]
    have expand :
        (∏ i, ∑ j with (low i j ↔ i ∈ S), f i j) =
          ∑ j with L j = S, ∏ i, f i (j i) := by
      simp only [sum_filter, Fintype.prod_sum, Fintype.prod_ite_zero]
      apply sum_congr rfl
      intro j _
      simp [Finset.ext_iff, L]
    rw [← expand]
    apply abs_prod_le_two_zpow (e := fun i => a - if i ∈ S then fee else 0)
    · intro i _
      by_cases hi : i ∈ S
      · simpa [hi] using hlo i
      · simpa [hi] using hrest i
    · rw [sum_sub_distrib, ← sum_filter]
      simpa using show (Fintype.card I : ℤ)*a - S.card*fee ≤ b - Fintype.card I by
        linarith [hcost S hs]
  · simpa using card_le_card (filter_subset omitSet univ)
  · omega
public def Clip (B L w N : ℕ) (d : ℤ) (e : I → ℤ) : Prop :=
  -(L : ℤ)*w*N ≤ d ∧ B * #{i | 2*e i ≤ -(L : ℤ)*w} ≤ N ∧ d + ∑ i, e i ≤ 0
public instance (B L w N : ℕ) (d : ℤ) (e : I → ℤ) : Decidable (Clip B L w N d e) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))
theorem Clip.lower {B L w N : ℕ} {d : ℤ} {e : I → ℤ} (h : Clip B L w N d e)
    (he : ∀ i, -(L : ℤ)*w ≤ e i) (hc : Fintype.card I ≤ N) :
    -2*(L : ℤ)*w*N ≤ d + ∑ i, e i := by
  have s := sum_le_sum (s := univ) (fun i _ => he i)
  simp only [sum_const, card_univ, nsmul_eq_mul] at s
  have c := mul_le_mul_of_nonneg_left (show (Fintype.card I : ℤ) ≤ N by exact_mod_cast hc)
    (show 0 ≤ (L : ℤ)*w by positivity)
  linarith [h.1]
theorem Clip.high_bound {B L w N : ℕ} {d : ℤ} {e : I → ℤ} (h : Clip B L w N d e)
    (he : ∀ i, -(L : ℤ)*w ≤ e i) (hc : Fintype.card I ≤ N)
    (hL : 0 < L) (hw : 0 < w) :
    B * #{i | 2*(B : ℤ)*L*w ≤ e i} ≤ N := by
  let bit := 2*(B : ℤ)*L*w
  have p : 0 ≤ (L : ℤ)*w := by positivity
  have s : ∑ i, (if bit ≤ e i then bit else 0) ≤ ∑ i, (e i + (L : ℤ)*w) := by
    apply sum_le_sum
    intro i _
    split <;> linarith [he i]
  rw [← sum_filter, sum_add_distrib, sum_const, sum_const, card_univ,
    nsmul_eq_mul, nsmul_eq_mul] at s
  have c := mul_le_mul_of_nonneg_left (show (Fintype.card I : ℤ) ≤ N by exact_mod_cast hc) p
  rw [← Int.ofNat_le, Int.natCast_mul]
  apply le_of_mul_le_mul_left _ (show 0 < 2*(L : ℤ)*w by positivity)
  unfold bit at s
  linarith [h.1, h.2.2]
theorem Near.omit_pos {d : ℤ} (hd : 0 < d) (v : ℤ) :
    Near 0 (2 ^ d * v) 0 := by
  obtain ⟨n,hn⟩ : ∃ n : ℕ, d = n + 1 := ⟨(d - 1).toNat, by omega⟩
  refine ⟨2 ^ n * v, ?_⟩
  rw [hn, zpow_add_one₀ (by norm_num : (2:ℝ) ≠ 0), zpow_natCast]
  rw [show modulus = 2 from rfl]
  push_cast
  rw [abs_nonpos_iff]
  ring
omit [Fintype I] in
theorem Near.omit_pos_sum (s : Finset I) (e v : I → ℤ) :
    Near 0 (∑ i ∈ s, 2 ^ e i * (v i : ℝ)) (∑ i ∈ s with e i ≤ 0, 2 ^ e i * (v i : ℝ)) := by
  rw [sum_filter]
  have zero : (0 : ℝ) = ∑ _i ∈ s, 0 := by simp
  nth_rw 1 [zero]
  apply Near.sum
  intro i _
  split
  · exact Near.refl _
  · exact Near.omit_pos (by omega) _
private theorem factor_bounds (B C L w : ℕ)
    (hB : 0 < B) (hL : 8*B*(C+2) ≤ L)
    (e v : I → ℤ) (x : ℝ)
    (hx : |x| ≤ 2 ^ (C*w))
    (hv : ∀ j, |v j| ≤ 2 ^ (C*w))
    (hc : Fintype.card I ≤ 2 ^ (C*w))
    (he : x = ∑ j, 2 ^ e j * (v j : ℝ)) :
    |∑ j with 2*e j ≤ -(L:ℤ)*w, (2:ℝ) ^ e j * (v j : ℝ)|
        ≤ 2 ^ (((C:ℤ)*w + 1) - 2*B*(C+2)*w) ∧
    |∑ j with ¬2*e j ≤ -(L:ℤ)*w, (2:ℝ) ^ e j * (v j : ℝ)|
        ≤ 2 ^ ((C:ℤ)*w + 1) := by
  have hL' : 8*(B:ℤ)*(C+2)*w ≤ L*w := by
    exact_mod_cast Nat.mul_le_mul_right w hL
  have hB' : (C:ℤ)*w ≤ B*(C+2)*w := by
    rw [← one_mul (C:ℤ)]
    gcongr <;> omega
  have low :
      |∑ j with 2*e j ≤ -(L:ℤ)*w, (2:ℝ) ^ e j * (v j : ℝ)|
        ≤ 2 ^ (-(2*(B:ℤ)*(C+2)*w)) := by
    apply abs_sum_le_two_zpow (e := -(3*(B:ℤ)*(C+2)*w)) (b := C*w)
    · intro j hj
      apply abs_mul_le_two (abs_two_zpow_le _) (b := ((C*w:ℕ):ℤ))
      · rw [zpow_natCast]
        exact_mod_cast hv j
      · push_cast
        linarith [(mem_filter.mp hj).2]
    · exact (card_filter_le ..).trans (by simpa using hc)
    · push_cast
      linarith
  constructor
  · apply le_trans low (zpow_le_zpow_right₀ (by norm_num) _)
    linarith [show 0 ≤ (C:ℤ)*w by positivity]
  · rw [← sum_filter_add_sum_filter_not univ (fun j => 2*e j ≤ -(L:ℤ)*w)] at he
    rw [← sub_eq_of_eq_add' he]
    apply abs_sub_le_two (a := (C:ℤ)*w)
    · rwa [← Int.natCast_mul, zpow_natCast]
    · exact low.trans (zpow_le_zpow_right₀ (by norm_num)
        ((neg_nonpos.mpr (by positivity)).trans (by positivity)))
    · exact le_rfl
theorem clip_prod [DecidableEq I] {J : I → Type} [∀ i, Fintype (J i)]
    (B C L w N : ℕ) (d : ℤ)
    (e v : (i : I) → J i → ℤ) (x : I → ℝ)
    (hB : 0 < B) (hw : 0 < w) (hL : 8*B*(C+2) ≤ L)
    (hd : d ≤ 0)
    (hI : Fintype.card I ≤ N)
    (hJ : ∀ i, Fintype.card (J i) ≤ 2 ^ (C*w))
    (hx : ∀ i, |x i| ≤ 2 ^ (C*w))
    (hv : ∀ i j, |v i j| ≤ 2 ^ (C*w))
    (he : ∀ i, x i = ∑ j, 2 ^ e i j * (v i j : ℝ)) :
    Near (err (C*w*N))
      (2 ^ d * ∏ i, x i)
      (∑ j : ∀ i, J i with Clip B L w N d (fun i => e i (j i)),
        2 ^ (d + ∑ i, e i (j i)) * ((∏ i, v i (j i) : ℤ) : ℝ)) := by
  have hI' : (Fintype.card I : ℤ) ≤ N := by exact_mod_cast hI
  by_cases deep : -(L:ℤ)*w*N ≤ d
  swap
  · simp only [Clip, deep, false_and, filter_false, sum_empty]
    apply Near.of_abs
    rw [sub_zero, err_eq_zpow]
    apply abs_mul_le_two (abs_two_zpow_le _) (b := ((C*w*N:ℕ):ℤ))
    · apply abs_prod_le_two_zpow (e := fun _ => ((C*w:ℕ):ℤ))
      · simpa only [zpow_natCast, mem_univ, forall_const] using hx
      · rw [sum_const, nsmul_eq_mul, card_univ]
        push_cast
        linarith [mul_le_mul_of_nonneg_right hI' (show 0 ≤ (C:ℤ)*w by positivity)]
    · have h2 : 2*C ≤ L :=
        le_trans (Nat.mul_le_mul (by omega) (show C ≤ C+2 by omega)) hL
      have : 2*(C:ℤ)*w*N ≤ L*w*N := by
        exact_mod_cast Nat.mul_le_mul_right N (Nat.mul_le_mul_right w h2)
      push_cast
      linarith
  let good (j : ∀ i, J i) := B * #{i | 2*e i (j i) ≤ -(L : ℤ)*w} ≤ N
  let clipped (j : ∀ i, J i) : ℝ :=
    2 ^ (d + ∑ i, e i (j i)) * ((∏ i, v i (j i) : ℤ) : ℝ)
  have mid : Near (err (C*w*N)) (2 ^ d * ∏ i, x i) (∑ j with good j, clipped j) := by
    have identity : 2 ^ d * ∏ i, x i = ∑ j, clipped j := by
      simp only [he, Fintype.prod_sum, mul_sum, clipped, prod_mul_distrib,
        prod_two_zpow, Int.cast_prod, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), mul_assoc]
    apply Near.of_abs
    rw [identity, ← sum_filter_add_sum_filter_not univ good, add_sub_cancel_left, err_eq_zpow]
    let f (i : I) (j : J i) : ℝ := 2 ^ e i j * (v i j : ℝ)
    have ce (j : ∀ i, J i) : clipped j = 2 ^ d * ∏ i, f i (j i) := by
      simp only [clipped, f, prod_mul_distrib, prod_two_zpow, Int.cast_prod,
        zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), mul_assoc]
    simp_rw [ce, ← mul_sum]
    apply abs_mul_le_two (abs_two_zpow_le _) _ (add_le_of_nonpos_left hd)
    have factors (i : I) :=
      factor_bounds B C L w hB hL _ _ _ (hx i) (hv i) (hJ i) (he i)
    apply abs_sum_product_tail f (fun i j => 2*e i j ≤ -(L:ℤ)*w) (fun S => ¬B*S.card ≤ N)
      _ _ (fun i => (factors i).1) (fun i => (factors i).2)
    intro S hS
    have c := mul_le_mul_of_nonneg_right hI' (show 0 ≤ ((C:ℤ)*w+1+1) by positivity)
    have s : (N:ℤ) ≤ B*S.card := by exact_mod_cast (not_le.mp hS).le
    push_cast
    linarith [mul_le_mul_of_nonneg_right s (show 0 ≤ ((C:ℤ)+2)*w by positivity),
      mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ w by omega) (show 0 ≤ (N:ℤ) by positivity)]
  have z := Near.omit_pos_sum (univ.filter good)
    (fun j => d + ∑ i, e i (j i)) (fun j => ∏ i, v i (j i))
  rw [filter_filter] at z
  simpa only [Clip, deep, true_and, add_zero] using mid.trans z
theorem expands_prod [DecidableEq I] {J : I → Type} [∀ i, Fintype (J i)]
    {flavor : Flavor} [Working flavor]
    (B C L w N : ℕ) (d : ℤ)
    (e v : (i : I) → J i → ℤ) (x : I → ℤ)
    (hB : 0 < B) (hw : 0 < w) (hL : 8*B*(C+2) ≤ L)
    (hd : d ≤ 0)
    (hI : Fintype.card I ≤ N)
    (hJ : ∀ i, Fintype.card (J i) ≤ 2 ^ (C*w))
    (hx : ∀ i, |x i| ≤ 2 ^ (C*w))
    (hv : ∀ i j, |v i j| ≤ 2 ^ (C*w))
    (he : ∀ i, Expands (x i) (e i) (v i)) :
    Near (err (C*w*N))
      (cash d * ∏ i, (x i : ℝ))
      (∑ j : ∀ i, J i with Clip B L w N d (fun i => e i (j i)),
        cash (d + ∑ i, e i (j i)) * ((∏ i, v i (j i) : ℤ) : ℝ)) := by
  cases flavor with
  | dyadic =>
    exact clip_prod B C L w N d e v _ hB hw hL hd hI hJ (fun i => by exact_mod_cast hx i) hv he
  | residue m hm =>
    have hz i j : e i j = 0 := (he i).1 j
    simp_rw [hz, sum_const_zero, add_zero]
    apply (Near.mono · (err_nonneg _))
    by_cases h : d = 0
    · subst d
      have hprod : (0 : ℤ) < (L : ℤ) * w := by
        have : 0 < L := lt_of_lt_of_le (by positivity) hL
        positivity
      have hc : Clip B L w N 0 (fun _ : I => 0) := by
        refine ⟨?_, ?_, by simp⟩
        · rw [neg_mul, neg_mul, neg_nonpos]
          positivity
        · have : ¬(0 : ℤ) ≤ -(L : ℤ)*w := by rw [neg_mul]; omega
          simp only [mul_zero, this, filter_false, card_empty, Nat.zero_le]
      rw [filter_true_of_mem (fun _ _ => hc)]
      simp only [cash_zero, one_mul]
      have hz' i : (x i : ZMod m) = ∑ j, (v i j : ZMod m) := (he i).2
      have cong : (m : ℤ) ∣ (∏ i, x i) - ∑ j : ∀ i, J i, ∏ i, v i (j i) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        simp_rw [hz', Fintype.prod_sum, sub_self]
      obtain ⟨z,hz⟩ := cong
      refine ⟨z,?_⟩
      rw [abs_nonpos_iff, sub_eq_zero]
      show _ = (m : ℝ) * z
      exact_mod_cast hz
    · have : cash d = 0 := by simp [cash,h]
      simp only [this, zero_mul, sum_const_zero]
      exact Near.refl _
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskBasic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
section Area
variable (x y z : Plane)
@[simp] theorem wedge_zero : wedge x 0 = 0 := by simp [wedge]
@[simp] theorem zero_wedge : wedge 0 x = 0 := by simp [wedge]
@[simp] theorem wedge_self : wedge x x = 0 := by simp [wedge, mul_comm]
@[simp] theorem wedge_neg : wedge x (-y) = -wedge x y := by simp [wedge]; ring
@[simp] theorem neg_wedge : wedge (-x) y = -wedge x y := by simp [wedge]; ring
theorem wedge_flip : wedge y x = -wedge x y := by unfold wedge; ring
theorem wedge_add : wedge x (y + z) = wedge x y + wedge x z := by simp [wedge]; ring
theorem add_wedge : wedge (x + y) z = wedge x z + wedge y z := by simp [wedge]; ring
variable (a b : List Plane)
@[simp] theorem area_nil : area [] = 0 := rfl
theorem area_cons : area (x::a) = area a + wedge x a.sum := rfl
@[simp] theorem area_singleton : area [x] = 0 := by simp [area_cons]
@[simp] theorem area_cons_zero : area (0::a) = area a := by simp [area_cons]
theorem area_append :
    area (a ++ b) = area a + area b + wedge a.sum b.sum := by
  induction a with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.cons_append, area_cons, ih, List.sum_append, wedge_add,
      List.sum_cons, add_wedge]
    ring
theorem area_append_closed (h : a.sum + b.sum = 0) :
    area (a ++ b) = area a + area b := by
  rw [area_append]
  simp [eq_neg_of_add_eq_zero_left h]
theorem area_cycle (h : a.sum + b.sum = 0) : area (a ++ b) = area (b ++ a) := by
  rw [area_append_closed _ _ h, area_append_closed, add_comm]
  rwa [add_comm]
theorem area_cons_closed (h : x + a.sum = 0) : area (x::a) = area a := by
  simp [area_cons, eq_neg_of_add_eq_zero_left h]
@[simp] theorem area_reverse : area a.reverse = -area a := by
  induction a with
  | nil => simp
  | cons _ _ ih =>
    rw [List.reverse_cons, area_append, ih, area_singleton, area_cons,
      List.sum_reverse, List.sum_singleton, wedge_flip]
    ring
theorem sum_map_neg : (a.map (-·)).sum = -a.sum := by
  induction a with
  | nil => simp
  | cons _ _ ih => simp [ih, add_comm]
@[simp] theorem area_map_neg : area (a.map (-·)) = area a := by
  induction a with
  | nil => simp
  | cons _ _ ih =>
    rw [List.map_cons, area_cons, ih, area_cons, sum_map_neg]
    simp
@[simp] theorem area_append_zero : area (a ++ 0::b) = area (a ++ b) := by
  simp [area_append]
@[simp] theorem area_concat_zero : area (a ++ [0]) = area a := by simp [area_append]
@[simp] theorem area_replicate_zero (n : ℕ) : area (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ] using ih
end Area
section Flow
variable {V A : Type} [AddCommGroup A] {G : Map V} {b : List (Dart V)} {u : Dart V → A}
theorem Flow.mono (h : G.Flow b u) {b' : List (Dart V)} (hsub : b ⊆ b') :
    G.Flow b' u := ⟨h.sum, fun d hd => h.neg d (mt (@hsub d) hd)⟩
variable [IsAddTorsionFree A]
theorem Flow.zero (h : G.Flow b u) (d : Dart V) (hd : d ∉ b) (hs : G.flip d = d) :
    u d = 0 :=
  neg_eq_self.mp (by simpa [hs] using (h.neg d hd).symm)
theorem sum_internal_zero [DecidableEq V] [Fintype V]
    (hs : ∀ d ∈ b, G.flip d = d)
    (hn : ∀ d ∉ b, u (G.flip d) = - u d) :
    ∑ d ∈ b.toFinsetᶜ, u d = 0 := by
  refine Finset.sum_involution (fun d _ => G.flip d) ?_ ?_ ?_ (fun _ _ => G.flip_flip _)
  · intro d hd
    rw [hn d (by simpa using hd), add_neg_cancel]
  · intro d hd ne eq
    exact ne (neg_eq_self.mp (by simpa [eq] using (hn d (by simpa using hd)).symm))
  · simp only [Finset.mem_compl, List.mem_toFinset]
    intro d hd hm
    exact hd (by rwa [← G.flip_flip d, hs _ hm])
theorem sum_boundary_eq [Fintype V] (hb : b.Nodup)
    (hs : ∀ d ∈ b, G.flip d = d)
    (hn : ∀ d ∉ b, u (G.flip d) = - u d) :
    (b.map u).sum = ∑ v : V, ∑ p, u (v,p) := by
  classical
  rw [← Fintype.sum_prod_type, ← Finset.sum_add_sum_compl b.toFinset,
    sum_internal_zero hs hn, add_zero, List.sum_toFinset _ hb]
theorem Flow.boundary_sum [Finite V] (h : G.Flow b u) (hb : b.Nodup)
    (hs : ∀ d ∈ b, G.flip d = d) :
    (b.map u).sum = 0 := by
  let := Fintype.ofFinite V
  simp [sum_boundary_eq hb hs h.neg, h.sum]
theorem Disk.closed (h : G.Disk b) (hs : ∀ d ∈ b, G.flip d = d) : G.Disk [] := by
  intro u hu
  have hb : b.map u = List.replicate b.length 0 := by
    rw [List.eq_replicate_iff]
    refine ⟨List.length_map .., ?_⟩
    intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    exact hu.zero _ (by simp) (hs d hd)
  rw [h u (hu.mono (by simp)), hb, area_replicate_zero]
  rfl
theorem Disk.limited (h : G.Disk b) (hs : ∀ d ∈ b, G.flip d = d) (k : ℕ) :
    G.Limited k :=
  ⟨0, fun u hu _ => h.closed hs u hu⟩
theorem Panel.limited {n : ℕ} {terminal : V → Option (Fin n)}
    (h : G.Panel terminal) : G.Limited 0 := by
  apply h.disk.limited
  simp
end Flow
section Rename
variable {V W : Type} {G : Map V} {b : List (Dart V)} (e : V ≃ W)
theorem totalArea_eq [Fintype V] (u : Dart V → Plane) :
    totalArea u = ∑ v, vertexArea u v :=
  finsum_eq_sum_of_fintype _
theorem totalArea_comp (u : Dart W → Plane) :
    totalArea (u ∘ onDart e) = totalArea u :=
  finsum_comp_equiv e (f := vertexArea u)
theorem flow_rename_iff {A : Type} [AddCommGroup A] (u : Dart W → A) :
    (G.rename e).Flow (b.map (onDart e)) u ↔ G.Flow b (u ∘ onDart e) := by
  have hinj : Function.Injective (onDart e) :=
    fun _ _ h => by simpa [onDart] using congrArg (onDart e.symm) h
  constructor
  · intro h
    refine ⟨fun v => h.sum (e v), ?_⟩
    rintro ⟨v,p⟩ hd
    simp only [Function.comp_apply]
    rw [← rename_flip_apply]
    exact h.neg _ (mt (List.mem_map_of_injective hinj).mp hd)
  · intro h
    constructor
    · intro w
      obtain ⟨v,rfl⟩ := e.surjective w
      exact h.sum v
    · rintro ⟨w,p⟩ hd
      obtain ⟨v,rfl⟩ := e.surjective w
      rw [G.rename_flip_apply e (v,p)]
      exact h.neg (v,p) (fun hm => hd (List.mem_map_of_mem hm))
theorem Disk.rename (h : G.Disk b) : (G.rename e).Disk (b.map (onDart e)) := by
  intro u hu
  rw [← totalArea_comp e, List.map_map]
  exact h _ ((flow_rename_iff e u).mp hu)
theorem OpenLift.rename (h : G.OpenLift b) : (G.rename e).OpenLift (b.map (onDart e)) := by
  intro l hl hs
  obtain ⟨u, hu, he, ha⟩ := h l (by simpa using hl) hs
  have hc : (u ∘ onDart e.symm) ∘ onDart e = u := by funext d; simp [onDart]
  refine ⟨u ∘ onDart e.symm, ?_, ?_, ?_⟩
  · rwa [flow_rename_iff, hc]
  · rwa [List.map_map, hc]
  · rwa [totalArea_comp]
theorem Panel.rename {n : ℕ} {terminal : V → Option (Fin n)}
    (h : G.Panel terminal) : (G.rename e).Panel (terminal ∘ e.symm) := by
  refine ⟨h.preconn.rename e, fun i => ⟨e (h.root i), ?_, ?_⟩, ?_, ?_⟩
  · simpa using h.terminal_root i
  · intro w hw
    rw [← h.eq_root hw, e.apply_symm_apply]
  · intro w hw
    rw [rename_flip]
    simp [onDart, h.stub (e.symm w) hw]
  · intro r hr
    have := (h.disk_of (e.symm ∘ r) hr).rename e
    simpa [List.map_ofFn, Function.comp_def, onDart] using this
end Rename
section Join
variable {I : Type} {V B : I → Type}
    (G : (i : I) → Map (V i))
    (stub : (i : I) → B i → Dart (V i))
    (hinj : ∀ i, Function.Injective (stub i))
    (hfix : ∀ i s, (G i).flip (stub i s) = stub i s)
    (φ : Sigma B → Sigma B)
    (hinv : Function.Involutive φ)
public abbrev embedDart (i : I) : Dart (V i) → Dart (Sigma V) :=
  onDart (Sigma.mk i)
public def embedStub (s : Sigma B) : Dart (Sigma V) :=
  embedDart s.1 (stub s.1 s.2)
public def joinFlip (d : Dart (Sigma V)) : Dart (Sigma V) := by
  classical
  exact if h : (d.1.2,d.2) ∈ Set.range (stub d.1.1) then
    embedStub stub (φ ⟨d.1.1,h.choose⟩)
  else
    embedDart d.1.1 ((G d.1.1).flip (d.1.2,d.2))
include hinj in
private theorem joinFlip_stub (s : Sigma B) :
    joinFlip G stub φ (embedStub stub s) = embedStub stub (φ s) := by
  classical
  have h := Set.mem_range_self (f := stub s.1) s.2
  unfold joinFlip
  split
  · change embedStub stub (φ ⟨s.1,h.choose⟩) = _
    rw [hinj _ h.choose_spec]
  · exact False.elim (by rename_i he; exact he h)
private theorem joinFlip_other (i : I) (d : Dart (V i)) (hd : d ∉ Set.range (stub i)) :
    joinFlip G stub φ (embedDart i d) = embedDart i ((G i).flip d) :=
  dif_neg hd
theorem dart_cases {P : Dart (Sigma V) → Prop}
    (h : ∀ i d, P (embedDart i d)) : ∀ d, P d :=
  fun d => h d.1.1 (d.1.2,d.2)
theorem stub_cases {P : Dart (Sigma V) → Prop}
    (hs : ∀ s, P (embedStub stub s))
    (ho : ∀ i d, d ∉ Set.range (stub i) → P (embedDart i d)) : ∀ d, P d :=
  dart_cases fun i d => by
    by_cases hd : d ∈ Set.range (stub i)
    · obtain ⟨s,rfl⟩ := hd
      exact hs ⟨i,s⟩
    · exact ho i d hd
public def join : Map (Sigma V) where
  flip := joinFlip G stub φ
  involutive := by
    refine stub_cases stub ?_ ?_
    · intro s
      rw [joinFlip_stub G stub hinj, joinFlip_stub G stub hinj, hinv]
    · intro i d hd
      have he : (G i).flip d ∉ Set.range (stub i) := by
        rintro ⟨s,e⟩
        exact hd ⟨s, (G i).involutive.injective ((hfix i s).trans e)⟩
      rw [joinFlip_other _ _ _ _ _ hd, joinFlip_other _ _ _ _ _ he, flip_flip]
theorem join_flip_stub (s : Sigma B) :
    ((join G stub hinj hfix φ hinv)).flip (embedStub stub s) = embedStub stub (φ s) :=
  joinFlip_stub G stub hinj φ s
theorem join_flip_other (i : I) (d : Dart (V i)) (hd : d ∉ Set.range (stub i)) :
    ((join G stub hinj hfix φ hinv)).flip (embedDart i d) = embedDart i ((G i).flip d) :=
  joinFlip_other G stub φ i d hd
theorem join_inner (i : I) {x y : V i} (h : (G i).Reach x y) : ((join G stub hinj hfix φ hinv)).Reach ⟨i,x⟩ ⟨i,y⟩ := by
  refine h.map _ ?_
  intro d
  by_cases hd : d ∈ Set.range (stub i)
  · obtain ⟨s,rfl⟩ := hd
    rw [hfix i s]; exact Relation.ReflTransGen.refl
  · have := ((join G stub hinj hfix φ hinv)).reach_flip (embedDart i d)
    rw [join_flip_other _ _ _ _ _ _ _ _ hd] at this
    exact this
public def WiringReach : I → I → Prop :=
  Relation.ReflTransGen fun i j => ∃ s, (φ ⟨i,s⟩).1 = j
theorem join_reach_iff (conn : ∀ i, (G i).Preconn) (x y : Sigma V) :
    ((join G stub hinj hfix φ hinv)).Reach x y ↔ WiringReach φ x.1 y.1 := by
  constructor
  · have step : ∀ d, WiringReach φ d.1.1 (((join G stub hinj hfix φ hinv)).flip d).1.1 := by
      refine stub_cases stub ?_ ?_
      · intro s
        rw [join_flip_stub]
        exact .tail .refl ⟨s.2,rfl⟩
      · intro i d hd
        rw [join_flip_other _ _ _ _ _ _ _ _ hd]
        exact .refl
    intro h
    exact h.induct (P := fun y => WiringReach φ x.1 y.1) .refl
      fun v p ih => Relation.ReflTransGen.trans ih (step (v,p))
  · obtain ⟨j,y⟩ := y
    change WiringReach φ x.1 j → _
    intro h
    induction h with
    | refl =>
      exact join_inner _ _ _ _ _ _ x.1 (conn x.1 x.2 y)
    | @tail i j _ e ih =>
      obtain ⟨s,rfl⟩ := e
      have k := ((join G stub hinj hfix φ hinv)).reach_flip (embedStub stub ⟨i,s⟩)
      rw [join_flip_stub] at k
      exact ((ih _).trans k).trans (join_inner _ _ _ _ _ _ _ (conn _ _ _))
theorem join_preconn_iff [∀ i, Nonempty (V i)] (conn : ∀ i, (G i).Preconn) :
    ((join G stub hinj hfix φ hinv)).Preconn ↔ ∀ i j, WiringReach φ i j :=
  ⟨fun h i j =>
    (join_reach_iff _ _ _ _ _ _ conn _ _).mp
      (h ⟨i,Classical.ofNonempty⟩ ⟨j,Classical.ofNonempty⟩),
   fun h x y => (join_reach_iff _ _ _ _ _ _ conn x y).mpr (h _ _)⟩
theorem totalArea_sigma [Fintype I] [∀ i, Finite (V i)]
    (u : Dart (Sigma V) → Plane) :
    totalArea u = ∑ i, totalArea (u ∘ embedDart i) := by
  let : ∀ i, Fintype (V i) := fun _ => Fintype.ofFinite _
  simp only [totalArea_eq]
  exact Fintype.sum_sigma _
end Join
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarKnit ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {flavor : Flavor} [Working flavor]
public structure Knit (b : ℕ) (D : Type) where
  R : Type
  [finite : Finite R]
  terminal : R → Option (Fin b)
  bit : R → Bool
  K : Type
  sock : R → Port → Socket K
  pos : 0 < b
  sound {V : Type} [Finite V] (hne : Nonempty V) (G : Map V) (f : V → R)
      (hm : G.Match (onPorts sock f))
      (hr : ((Multiset.tab f).map terminal).count (some ⟨0,pos⟩) ≤ 1) :
      Function.Injective (onPorts sock f) ∧ G.Panel (terminal ∘ f)
  charge : R → D → ℤ
  heat : R → ℕ
public noncomputable instance _inst_05e0_finite_1 : ∀ {b : ℕ} {D : Type} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit b D), Finite.{1} self.R := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.finite
namespace Knit
variable {b : ℕ} {D : Type} (L : Knit b D)
public def roots (m : Multiset L.R) : ℕ :=
  (m.map L.terminal).count (some ⟨0, L.pos⟩)
public def Exposes (x : Fin b → Bool) (m : Multiset L.R) : Prop :=
  ∀ r ∈ m, ∀ i, L.terminal r = some i → L.bit r = x i
public structure Valid (x : Fin b → Bool) (m : Multiset L.R) : Prop where
  bal : Bal L.sock m
  roots : L.roots m = 1
  exposes : L.Exposes x m
public structure Cfg (x : Fin b → Bool) where
  rows : Multiset L.R
  valid : L.Valid x rows
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Cfg.ext {b : ℕ} {D : Type} (L : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit b D) {x : Fin b → Bool} {a c : L.Cfg x} : Eq.{1} a.rows c.rows → Eq.{1} a c := by cases a; cases c; intros; simp_all
public def cost (m : Multiset L.R) : D → ℤ :=
  (m.map L.charge).sum
variable {L} {x : Fin b → Bool} {m : Multiset L.R} {V : Type} [Finite V]
@[simp] theorem exposes_tab {f : V → L.R} :
    L.Exposes x (Multiset.tab f) ↔ ∀ v i, L.terminal (f v) = some i → L.bit (f v) = x i := by
  simp [Exposes]
theorem Valid.nonempty (h : L.Valid x m) {f : V → L.R}
    (hf : Multiset.tab f = m) : Nonempty V := by
  have hcount := h.roots
  rw [Knit.roots, ← hf, Multiset.map_tab, Multiset.count_tab] at hcount
  obtain ⟨⟨v, _⟩⟩ := (Nat.card_pos_iff.mp (Nat.one_pos.trans_eq hcount.symm)).1
  exact ⟨v⟩
theorem Valid.sound (h : L.Valid x m) {f : V → L.R} (hf : Multiset.tab f = m)
    {G : Map V} (hm : G.Match (onPorts L.sock f)) :
    Function.Injective (onPorts L.sock f) ∧ G.Panel (L.terminal ∘ f) := by
  subst m
  exact L.sound (h.nonempty rfl) G f hm h.roots.le
theorem Valid.exists_match (h : L.Valid x m) {f : V → L.R} (hf : Multiset.tab f = m) :
    ∃ G : Map V, G.Match (onPorts L.sock f) := by
  subst m
  exact bal_tab.mp h.bal
theorem Valid.sock_inj (h : L.Valid x m) {f : V → L.R} (hf : Multiset.tab f = m) :
    Function.Injective (onPorts L.sock f) := by
  obtain ⟨_,hm⟩ := h.exists_match hf
  exact (h.sound hf hm).1
theorem Valid.inj (h : L.Valid x m) {f : V → L.R} (hf : Multiset.tab f = m) :
    Function.Injective f := by
  intro v w h'
  have : ((v,0) : Dart V) = (w,0) := h.sock_inj hf (by simp [onPorts, h'])
  exact congrArg Prod.fst this
theorem Valid.nodup (h : L.Valid x m) : m.Nodup := by
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  exact Multiset.nodup_tab.mpr (h.inj rfl)
public instance : Fintype (L.Cfg x) := by
  letI := Fintype.ofFinite L.R
  have : Finite (L.Cfg x) :=
    Finite.of_injective (fun c => (⟨c.rows, c.valid.nodup⟩ : Finset L.R))
      fun _ _ h => Cfg.ext _ (congrArg Finset.val h)
  exact Fintype.ofFinite _
theorem roots_eq_of_panel {f : V → L.R} {G : Map V} (hp : G.Panel (L.terminal ∘ f)) :
    L.roots (Multiset.tab f) = 1 := by
  rw [roots, Multiset.map_tab, Multiset.count_tab, Nat.card_eq_one_iff_unique]
  obtain ⟨v, hv, huniq⟩ := hp.each ⟨0,L.pos⟩
  exact ⟨⟨fun a b => Subtype.ext ((huniq a a.2).trans (huniq b b.2).symm)⟩, ⟨⟨v,hv⟩⟩⟩
theorem existsUnique_valid (hb : Bal L.sock m) (hroot : L.roots m ≤ 1) (hne : m ≠ 0) :
    ∃! x, L.Valid x m := by
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  obtain ⟨G,hm⟩ := bal_tab.mp hb
  have hV : Nonempty V := by
    exact Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (by simpa [← Multiset.card_eq_zero] using hne))
  obtain ⟨_,hp⟩ := L.sound hV G f hm hroot
  refine ⟨(fun i => L.bit (f (hp.root i))), ⟨hb, roots_eq_of_panel hp, ?_⟩, ?_⟩
  · rw [exposes_tab]
    intro v i hv
    rw [hp.eq_root hv]
  · intro x hx
    funext i
    exact (exposes_tab.mp hx.exposes _ i (hp.terminal_root i)).symm
end Knit
public structure Kit (b : ℕ) (D : Type) extends Knit b D where
  wt : R → ℤ
  cheap : ∀ r, |wt r| ≤ 1
public def Kit.weight {b : ℕ} {D : Type} (L : Kit b D) (m : Multiset L.R) : ℤ :=
  (m.map L.wt).prod
public structure CostGate (D : Type) where
  slope : D → ℤ
  limit : D → ℤ
  τ : D
namespace CostGate
variable {D : Type}
public def Accept (C : CostGate D) (j : ℤ) (cost : D → ℤ) : Prop :=
  ∀ d, cost d + C.slope d * j ≤ C.limit d
public def exponent (C : CostGate D) (j : ℤ) (cost : D → ℤ) : ℤ :=
  j + cost C.τ
end CostGate
variable {D I : Type} [Fintype I] {b : I → ℕ}
  (bundle : ∀ i, Kit (b i) D) (C : CostGate D)
open Classical in
public def bundleValue (x : ∀ i, Fin (b i) → Bool) (j : ℤ) : ℝ :=
  ∑ c : ∀ i, (bundle i).Cfg (x i),
    let cost := ∑ i, (bundle i).cost (c i).rows
    if C.Accept j cost then
      cash (C.exponent j cost) * ((∏ i, (bundle i).weight (c i).rows : ℤ) : ℝ)
    else 0
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchSpec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Patch
public structure Piece (s : ℕ) where
  n : ℕ
  size : n ≤ 3*s
  G : Map (Fin n)
  rule : Fin n → LocalRule
  leg : Fin s → Dart (Fin n)
  inj : Function.Injective leg
  fixed (i : Fin s) : G.flip (leg i) = leg i
  preconn : G.Preconn
  disk : G.Disk (List.ofFn leg)
  e : ℤ
namespace Piece
variable {s : ℕ}
public def eval (t : Piece s) : (Fin s → ℕ × ℕ) → ℤ :=
  t.G.partition t.rule t.leg
public structure Bounds (t : Piece s) (K M L H w : ℕ) : Prop where
  lower : -(L:ℤ)*w ≤ t.e
  upper : t.e ≤ ((H:ℤ)+M)*w
  wide (v : Fin t.n) : (t.rule v).Small (1000*(K+1)*w)
  narrow : (-(L:ℤ)+M)*w < t.e → t.e < H*w → ∀ v, (t.rule v).Small (1000*w)
end Piece
public def CanExpand {flavor : Flavor} [Working flavor] (K M L H w : ℕ) : Prop :=
  ∀ {V : Type} [Finite V] (_ : Nat.card V ≤ K)
    (G : Map V) (r : V → LocalRule) (_ : ∀ v, (r v).Small w)
    {s : ℕ} (_ : 0 < s)
    (leg : Fin s → Dart V)
    (_ : Function.Injective leg)
    (_ : ∀ i, G.flip (leg i) = leg i),
    ∃ (c : ℕ) (t : Fin c → Piece s),
      c ≤ 2^(2*w) ∧
      (∀ i, (t i).Bounds K M L H w) ∧
      ∀ x : Fin s → ℕ × ℕ, Expands (G.partition r leg x)
        (fun i => (t i).e) (fun i => (t i).eval x)
end Patch
public def PatchRule {flavor : Flavor} [Working flavor] : Prop :=
  ∀ K : ℕ, ∃ M : ℕ, 0 < M ∧
    ∀ L H : ℕ, 2*M < L → 2*M < H →
      ∀ᶠ w in Filter.atTop, Patch.CanExpand K M L H w
public def CrossingImpliesPatch : Prop :=
  CrossingRule → PatchRule
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.MesoSpec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Codec
public def port : Codec Port := Codec.fin 4
public def env {α : Type} (c : Codec α) : Codec (Env α) :=
  (c.prod (Codec.pi fun _ => c.prod port)).equiv Env.equiv
variable {σ α β : Type} {c : Codec α} {w k : ℕ} {S : Signals σ} {z : σ → Env α}
@[simp] theorem len_port : port.len = 2 := by
  change Nat.card (Fin (Nat.clog 2 4)) = _
  rw [Nat.card_fin]
  decide
theorem fast_port : port.Fast w 3 := by
  simpa using Codec.fast_short (c := port) (w := w) (by rw [len_port]; omega)
theorem easy_env_iff :
    c.env.Easy w S k z ↔ c.Easy w S k (fun x => (z x).self) ∧
      ∀ i, (c.prod port).Easy w S k (fun x => (z x).nbr i) := by
  rw [env, easy_equiv_iff, easy_prod_iff, easy_pi_iff]
  rfl
theorem Easy.self (h : c.env.Easy w S k z) :
    c.Easy w S k (fun x => (z x).self) :=
  (easy_env_iff.mp h).1
theorem Easy.nbr (h : c.env.Easy w S k z) (i : Port) :
    (c.prod port).Easy w S k (fun x => (z x).nbr i) :=
  (easy_env_iff.mp h).2 i
theorem Fast.env (h : c.Fast w k) :
    c.env.Fast w (5*k+24) :=
  ((h.prod (.pi fun _ => h.prod fast_port)).equiv Env.equiv).mono (by rw [Nat.card_fin]; omega)
@[simp] theorem len_env : c.env.len = c.len + 4 * (c.len + 2) := by
  simp [env, len_pi]
end Codec
namespace Scale
public abbrev mesoNames (s : Scale) := 2 ^ s.B (10^20)
public abbrev mesoShrink (s : Scale) := s.B (2*gap)
public abbrev mesoSize (s : Scale) := s.B (10^950)
public abbrev mesoBudget (s : Scale) := s.B (10^100)
public abbrev mesoWidth (s : Scale) := s.B 1000
end Scale
public structure MesoScheme (s : Scale)
    extends SepScheme s.mesoNames s.mesoShrink s.mesoSize where
  codec : Codec alphabet
  fast : codec.Fast s.mesoWidth s.mesoBudget
  key_easy : (Codec.fin s.mesoNames).Easy s.mesoWidth codec.src s.mesoBudget key
  test_easy : Test s.mesoWidth (((Codec.fin s.mesoNames).prod codec).env.src) s.mesoBudget test
public class HasMeso : Prop where
  scheme (s : Scale) : Nonempty (MesoScheme s)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

namespace OAI.Exp
public def _m5 : Prop := ∀ w : ℕ, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.port.Fast w 3
end OAI.Exp

namespace OMA.R_Exponentials_two_pow_three_pow_transcendental_R2_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.Exp._m5
def H2 : Prop := OAI.Exp._m1 → OAI.Exp._m2 → OAI.Exp._m3 → OAI.Exp._m4 → OAI.Exp._m5 → ∀ (ι : Type) (ℓ : ι → ℂ), (∀ i, Complex.exp (ℓ i) ∈ algebraicClosure ℚ ℂ) → LinearIndependent ℚ ℓ → AlgebraicIndependent (algebraicClosure ℚ ℂ) ℓ

theorem main : H1 → H2 → OMA.R_Exponentials_two_pow_three_pow_transcendental_R2_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hm1 hm2 hm3 hm4 => h2 hm1 hm2 hm3 hm4 h1

end OMA.R_Exponentials_two_pow_three_pow_transcendental_R2_H2_R1_H2_R1_H2_R1_H2_R1
