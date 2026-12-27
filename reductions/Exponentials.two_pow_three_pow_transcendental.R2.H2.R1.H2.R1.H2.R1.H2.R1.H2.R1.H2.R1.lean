import OMAReductions.R_Exponentials_two_pow_three_pow_transcendental_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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
theorem support_an (w : (f ≫ π') = π) (x : π.An s) :
    (f.an w x).1.support = f x.1.support := rfl
theorem isEmbedding_an [IsPreimmersion f] (w : (f ≫ π') = π) :
    IsEmbedding (f.an (s := s) w) :=
  IsEmbedding.of_comp (f.continuous_an w) continuous_subtype_val
    (f.isEmbedding_pt.comp IsEmbedding.subtypeVal)
theorem regAt_an_comp_iff [IsPreimmersion f] (w : (f ≫ π') = π) {u : T → π.An s} :
    (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (fun z => f.an w (u z)) t ↔ (OAI.NumberTheory.Transcendence.Analytic.RegAt) k u t := by
  rw [regAt_subtype, regAt_subtype]
  exact f.regAt_pt_comp_iff
theorem range_an_support [SurjectiveOnStalks f] (w : (f ≫ π') = π) :
    Set.range (f.an (s := s) w) = (π'.anSupport s) ⁻¹' Set.range f := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  · intro hy
    obtain ⟨x,hx⟩ : y.1 ∈ Set.range f.pt := by rw [f.range_pt_support]; exact hy
    exact ⟨⟨x, by rw [← w,pt.pt_comp,hx,y.2]⟩,Subtype.ext hx⟩
theorem isOpenEmbedding_an [IsOpenImmersion f] (w : (f ≫ π') = π) :
    IsOpenEmbedding (f.an (s := s) w) :=
  ⟨f.isEmbedding_an w, by
    rw [range_an_support]
    exact f.isOpenEmbedding.isOpen_range.preimage (π'.anSupport s).continuous⟩
theorem isClosedEmbedding_an [IsClosedImmersion f] (w : (f ≫ π') = π) :
    IsClosedEmbedding (f.an (s := s) w) :=
  ⟨f.isEmbedding_an w, by
    rw [range_an_support]
    exact f.isClosedEmbedding.isClosed_range.preimage (π'.anSupport s).continuous⟩
public def chartOpenAux {U V : Type} [TopologicalSpace U] [Plots U]
    [TopologicalSpace V] [Plots V] [Nonempty U]
    (g : U → V) (h : IsOpenEmbedding g) (hg : ∀ u, HolAt g u)
    (hi : ∀ (v : V → U) (x : V), HolAt (fun z => g (v z)) x → HolAt v x) :
    OAI.NumberTheory.Transcendence.Analytic.Chart U V where
  toOpenPartialHomeomorph := h.toOpenPartialHomeomorph g
  regOn _ _ := hg _
  regOn_symm := by
    let e := h.toOpenPartialHomeomorph g
    intro x hx
    exact hi _ x (regAt_id.congr
      ((e.open_target.eventually_mem hx).mono fun _ hy => (e.right_inv hy).symm))
public def ptOpenChart [IsOpenImmersion f] [Nonempty (X.pt ℂ)] :
    OAI.NumberTheory.Transcendence.Analytic.Chart (X.pt ℂ) (Y.pt ℂ) :=
  chartOpenAux f.pt f.isOpenEmbedding_pt f.regAt_pt (fun _ _ => f.regAt_pt_comp_iff.mp)
public def anOpenChart [IsOpenImmersion f] [Nonempty (π.An s)] (w : (f ≫ π') = π) :
    OAI.NumberTheory.Transcendence.Analytic.Chart (π.An s) (π'.An s) :=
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
variable [Nonempty (π.An s)] (w : (f ≫ π') = π)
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
  let p := prod.lift ((Sp.map a ≫ f)) ((Sp.map b ≫ g))
  let φ (z : V) := (Pi.evalRingHom _ z).comp H.val.toRingHom
  have hφ : HolAt (fun z => Sp.pt (φ z)) w :=
    Sp.regAt_pt_iff.mpr (regAt_pi'.mpr (Eventually.of_forall fun z q => q.2 z))
  apply ((p.regAt_pt _).comp hφ).congr (Eventually.of_forall fun z => ?_)
  rw [Function.comp_apply, ← prodPair_eq (p.pt _)]
  unfold p
  rw [← pt_comp, ← pt_comp, prod.lift_fst, prod.lift_snd,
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
  have hd : IsPullback ((a ≫ f)) (prod.lift a b) (prod.lift (𝟙 S) (𝟙 S)) (prod.map f g) := by
    refine IsPullback.mk' ?_ ?_ ?_
    · simp [h.w]
    · intro _ _ _ _ e
      exact h.hom_ext
        (by simpa [prod.lift_fst] using congrArg (fun x => CategoryStruct.comp x prod.fst) e)
        (by simpa [prod.lift_snd] using congrArg (fun x => CategoryStruct.comp x prod.snd) e)
    · intro _ u v e
      have e₁ : (((v ≫ prod.fst)) ≫ f) = u := by simpa [prod.lift_fst] using congrArg (fun x => CategoryStruct.comp x prod.fst) e.symm
      have e₂ : (((v ≫ prod.snd)) ≫ g) = u := by simpa [prod.lift_snd] using congrArg (fun x => CategoryStruct.comp x prod.snd) e.symm
      refine ⟨h.lift _ _ (e₁.trans e₂.symm), ?_, ?_⟩
      · rw [← Category.assoc, h.lift_fst, e₁]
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
    rw [← pt.pt_comp, ← pt.pt_comp, prod.lift_fst, prod.lift_snd]
  rw [← e]
  exact (pt.prodHomeomorph X Y).isEmbedding.comp (prod.lift a b).isEmbedding_pt
theorem _root_.CategoryTheory.IsPullback.regAt_pt_iff {u : T → P.pt ℂ} :
    (OAI.NumberTheory.Transcendence.Analytic.RegAt) k u t ↔ (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (fun z => a.pt (u z)) t ∧ (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (fun z => b.pt (u z)) t := by
  have := isImmersion_prod_of_isPullback h
  rw [← (prod.lift a b).regAt_pt_comp_iff, pt.regAt_prod_iff]
  simp only [← pt.pt_comp, prod.lift_fst, prod.lift_snd]
theorem _root_.CategoryTheory.IsPullback.range_pt :
    Set.range (fun z : P.pt ℂ => (a.pt z, b.pt z)) =
      {p | f.pt p.1 = g.pt p.2} := by
  ext p
  constructor
  · rintro ⟨z,rfl⟩
    exact (pt.pt_comp _ _ _).symm.trans (by rw [h.w]; exact pt.pt_comp _ _ _)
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
variable {π : P ⟶ S} (w : (a ≫ f) = π)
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

-- === MOD: OAI.NumberTheory.Transcendence.Geo.An.Polynomial ===
section
section
noncomputable section
open Filter Topology
namespace OAI.NumberTheory.Transcendence.Analytic
variable {k : Reg} {T : Type*} [TopologicalSpace T] [Plots T] {t : T}
  {R σ : Type*} [CommRing R]
namespace RegAt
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
end RegAt
open AlgebraicGeometry
theorem regAt_pt_mvEval₂Hom {R σ : Type} [CommRing R]
    {f : T → R →+* ℂ} {v : T → σ → ℂ}
    (hf : OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun x => (f x : R → ℂ)) t) (hv : OAI.NumberTheory.Transcendence.Analytic.RegAt k v t) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun x => Sp.pt (MvPolynomial.eval₂Hom (f x) (v x))) t := by
  rw [Sp.regAt_pt_iff, regAt_pi']
  filter_upwards [hf.eventually, hv.eventually] with _ hf hv P
  exact RegAt.mvEval₂Hom P (fun r => hf.apply r) (fun i => hv.apply i)
theorem RegAt.pt_mvEval {σ : Type} {v : T → σ → ℂ} (hv : OAI.NumberTheory.Transcendence.Analytic.RegAt k v t) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun x => Sp.pt (MvPolynomial.eval (v x))) t :=
  regAt_pt_mvEval₂Hom regAt_const hv
end OAI.NumberTheory.Transcendence.Analytic
end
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
      x ∈ Set.range j ∧ (Sp.map g ≫ i) = (j ≫ f) ∧ g.Smooth := by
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
  rw [e]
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

-- === MOD: OAI.NumberTheory.Transcendence.Deep.Lisse.Near ===
section
section
namespace OAI.NumberTheory.Transcendence
open CategoryTheory
namespace Site
theorem refine_family (S : Site) {ι : Type*} [Finite ι] {U : ι → S.Obj} {p : S.pt}
    (x : ∀ i, S.ptOver (U i) p) :
    ∃ V y, ∃ f : ∀ i, V ⟶ U i, ∀ i, S.map (f i) p y = x i := by
  classical
  cases nonempty_fintype ι
  suffices h : ∀ t : Finset ι, ∃ V y, ∀ i ∈ t, ∃ f : V ⟶ U i, S.map f p y = x i by
    obtain ⟨V, y, h⟩ := h Finset.univ
    exact ⟨V, y, Classical.skolem.mp (fun i => h i (Finset.mem_univ i))⟩
  intro t
  induction t using Finset.induction with
  | empty => simpa using S.inhabited p
  | @insert i _ _ ih =>
    obtain ⟨V, y, h⟩ := ih
    obtain ⟨W, z, g, f, hg, rfl⟩ := S.refine_pair (x i) y
    refine ⟨W, z, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ⟨g, hg⟩
    obtain ⟨k, hk⟩ := h j hj
    exact ⟨(f ≫ k), by simpa⟩
variable {S : Site} {p : S.pt} {U V : S.Obj}
public abbrev Near (x : S.ptOver U p) (P : ∀ q, S.ptOver U q → Prop) :=
  ∃ (W : S.Obj) (y : S.ptOver W p) (f : W ⟶ U), S.map f p y = x ∧
    ∀ q z, P q (S.map f q z)
namespace Near
variable {x : S.ptOver U p} {P Q : ∀ q, S.ptOver U q → Prop}
theorem of_forall (h : ∀ q z, P q z) : Near x P :=
  ⟨U, x, 𝟙 _, by simp, fun _ _ => h ..⟩
theorem self (hp : Near x P) : P p x := by
  obtain ⟨_, y, _, rfl, h⟩ := hp
  exact h p y
theorem mono (hp : Near x P) (h : ∀ q z, P q z → Q q z) : Near x Q := by
  obtain ⟨_, _, _, e, hp⟩ := hp
  exact ⟨_, _, _, e, fun q z => h _ _ (hp q z)⟩
theorem of_map (f : V ⟶ U) (y : S.ptOver V p)
    (hp : Near y fun q w => P q (S.map f q w)) : Near (S.map f p y) P := by
  obtain ⟨W, z, g, rfl, h⟩ := hp
  exact ⟨W, z, (g ≫ f), by simp, by simpa⟩
theorem map (f : V ⟶ U) (y : S.ptOver V p) (hp : Near (S.map f p y) P) :
    Near y (fun q w => P q (S.map f q w)) := by
  obtain ⟨W, z, g, e, h⟩ := hp
  obtain ⟨Z, t, i, j, -, ey, he⟩ := S.refine_square _ _ _ _ e
  exact ⟨Z, t, j, ey, fun q w => by dsimp; rw [← map_comp, ← he, map_comp]; exact h ..⟩
theorem and (hp : Near x P) (hq : Near x Q) : Near x (fun q z => P q z ∧ Q q z) := by
  obtain ⟨W, z, g, rfl, h⟩ := hp
  exact of_map g z ((hq.map g z).mono fun q w hw => ⟨h q w, hw⟩)
theorem all {ι : Type*} [Finite ι] {P : ι → ∀ q, S.ptOver U q → Prop}
    (hp : ∀ i, Near x (P i)) : Near x (fun q z => ∀ i, P i q z) := by
  classical
  cases nonempty_fintype ι
  suffices h : ∀ s : Finset ι, Near x (fun q z => ∀ i ∈ s, P i q z) by simpa using h Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => exact of_forall (by simp)
  | @insert i _ _ ih => simpa using (hp i).and ih
end Near
end Site
namespace Sheets
variable {S : Site} {U : S.Obj}
variable {A : S.pt → Type*} {B : S.pt → Type*} {a : Sheets A} {b : Sheets B}
  {C : S.pt → Type*} {c : Sheets C}
theorem Good.near_eq {p : S.pt} {x : S.ptOver U p} {s t : S.Fam A U}
    (hs : a.Good s) (ht : a.Good t) (e : s p x = t p x) :
    Site.Near x (fun q z => s q z = t q z) :=
  a.local_eq hs ht x e
public def prod (a : Sheets A) (b : Sheets B) : Sheets (fun p => A p × B p) where
  Good s := a.Good (fun p x => (s p x).1) ∧ b.Good (fun p x => (s p x).2)
  res f _ h := ⟨h.1.res f, h.2.res f⟩
  locality h := by
    choose V y f e g using h
    exact ⟨a.locality (fun p x => ⟨_, _, _, e p x, (g p x).1⟩),
      b.locality (fun p x => ⟨_, _, _, e p x, (g p x).2⟩)⟩
  exists_good := by
    rintro p ⟨u, v⟩
    obtain ⟨U, x, s, hs, rfl⟩ := a.exists_good u
    obtain ⟨V, y, f, rfl, t, ht, rfl⟩ := b.exists_good_over x v
    exact ⟨V, y, fun q z => (s q (S.map f q z), t q z), ⟨hs.res f, ht⟩, rfl⟩
  local_eq hs ht _ x e :=
    Site.Near.mono ((hs.1.near_eq ht.1 (congrArg Prod.fst e)).and
      (hs.2.near_eq ht.2 (congrArg Prod.snd e))) fun _ _ h => Prod.ext h.1 h.2
theorem Good.pair {s : S.Fam A U} {t : S.Fam B U} (hs : a.Good s) (ht : b.Good t) :
    (a.prod b).Good (fun p x => (s p x, t p x)) := ⟨hs, ht⟩
theorem map_fst (a : Sheets A) (b : Sheets B) : (a.prod b).Map a (fun _ => Prod.fst) :=
  fun _ _ h => h.1
theorem map_snd (a : Sheets A) (b : Sheets B) : (a.prod b).Map b (fun _ => Prod.snd) :=
  fun _ _ h => h.2
theorem Map.pair {f : ∀ p, C p → A p} {g : ∀ p, C p → B p}
    (hf : c.Map a f) (hg : c.Map b g) :
    c.Map (a.prod b) (fun p x => (f p x, g p x)) :=
  fun _ _ h => ⟨hf h, hg h⟩
theorem Map₂.uncurry {f : ∀ p, A p → B p → C p} (hf : a.Map₂ b c f) :
    (a.prod b).Map c (fun p x => f p x.1 x.2) := fun _ _ h => hf h.1 h.2
theorem Map.curry {f : ∀ p, A p × B p → C p} (hf : (a.prod b).Map c f) :
    a.Map₂ b c (fun p x y => f p (x, y)) := fun _ _ _ hs ht => hf (hs.pair ht)
public instance [∀ p, AddCommGroup (A p)] [∀ p, AddCommGroup (B p)] [a.Additive] [b.Additive] :
    (a.prod b).Additive where
  zero _ := ⟨a.good_zero _, b.good_zero _⟩
  add _ _ _ h g := ⟨h.1.add g.1, h.2.add g.2⟩
  neg _ _ h := ⟨h.1.neg, h.2.neg⟩
variable {ι : Type*} [Finite ι] {D : ι → S.pt → Type*}
public def pi (d : ∀ i, Sheets (D i)) : Sheets (fun p => ∀ i, D i p) where
  Good s := ∀ i, (d i).Good (fun p x => s p x i)
  res f _ h i := (h i).res f
  locality h i := (d i).locality fun p x => by
    obtain ⟨_, _, _, e, g⟩ := h p x
    exact ⟨_, _, _, e, g i⟩
  exists_good {p} v := by
    choose U x s hs e using fun i => (d i).exists_good (v i)
    obtain ⟨V, y, f, h⟩ := S.refine_family x
    exact ⟨V, y, fun q z i => s i q (S.map (f i) q z), fun i => (hs i).res _,
      funext fun i => by simp only [h, e]⟩
  local_eq hs ht _ _ e :=
    Site.Near.mono (Site.Near.all fun i => (hs i).near_eq (ht i) (congr_fun e i))
      fun _ _ h => funext h
theorem map_eval (d : ∀ i, Sheets (D i)) (i) :
    (pi d).Map (d i) (fun _ x => x i) := fun _ _ h => h i
theorem Map.pi {d : ∀ i, Sheets (D i)} {f : ∀ i p, A p → D i p} (hf : ∀ i, a.Map (d i) (f i)) :
    a.Map (pi d) (fun p v i => f i p v) := fun _ _ h i => hf i h
public instance {d : ∀ i, Sheets (D i)} [∀ i p, AddCommGroup (D i p)] [∀ i, (d i).Additive] :
    (pi d).Additive where
  zero _ i := (d i).good_zero _
  add _ _ _ h g i := (h i).add (g i)
  neg _ _ h i := (h i).neg
theorem _root_.OAI.NumberTheory.Transcendence.Geom.pull_prod {R : Site} (f : Geom R S)
    (a : Sheets A) (b : Sheets B) :
    f.pullSheets (a.prod b) = (f.pullSheets a).prod (f.pullSheets b) :=
  eq_of_le ((f.pull_map (map_fst a b)).pair (f.pull_map (map_snd a b)))
theorem _root_.OAI.NumberTheory.Transcendence.Geom.pull_pi {R : Site} (f : Geom R S)
    (d : ∀ i, Sheets (D i)) :
    f.pullSheets (pi d) = pi (fun i => f.pullSheets (d i)) :=
  eq_of_le (Map.pi fun i => f.pull_map (map_eval d i))
end Sheets
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.TopSite.Local ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open CategoryTheory TopologicalSpace Filter Topology
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
namespace TopSite
theorem map_id : map (ContinuousMap.id X) = Geom.id (TopSite X) :=
  geom_ext (fun _ => rfl)
theorem map_comp (f : C(Y, Z)) (g : C(X, Y)) : map (f.comp g) = (map f).comp (map g) :=
  geom_ext (fun _ => rfl)
theorem chart_good (U : Opens X) {V : Opens X}
    (s : (TopSite X).Fam ((TopSite X).ptOver U) V) : ((TopSite X).chart U).Good s :=
  over_good (Geom.id (TopSite X)) U s
theorem over_eq_chart (f : C(X, Y)) (U : Opens Y) :
    (map f).overS U = (TopSite X).chart (Opens.comap f U) :=
  Sheets.eq_of_le fun _ _ _ => chart_good _ _
theorem pull_chart (f : C(X, Y)) (U : Opens Y) :
    (map f).pullSheets ((TopSite Y).chart U) = (TopSite X).chart (Opens.comap f U) :=
  ((map f).pull_chart U).trans (over_eq_chart f U)
theorem pull_id {A : X → Type*} (a : TopSheets A) :
    (map (ContinuousMap.id X)).pullSheets a = a :=
  Eq.symm <| Sheets.eq_of_le fun _ _ hs =>
    (map (ContinuousMap.id X)).pull_good (u := fun _ h => h) trivial hs
theorem pull_comp {A : Z → Type*} (f : C(Y, Z)) (g : C(X, Y)) (a : TopSheets A) :
    (map (f.comp g)).pullSheets a = (map g).pullSheets ((map f).pullSheets a) := by
  apply Sheets.eq_of_le
  apply Geom.from_pull
  intro U s V t _
  have ht : ((map g).pullSheets ((map f).overS U)).Good t := by
    rw [over_eq_chart]
    erw [pull_chart g (Opens.comap f U)]
    exact chart_good _ _
  exact (map g).pull_map ((map f).pullSec s).map ht
end TopSite
namespace Sheets
section Pull
variable {A : X → Type*} {B : Y → Type*} {a : TopSheets A} {b : TopSheets B}
variable {x : X} {U : Opens Y}
variable (f : C(X, Y))
theorem Good.pull {s : (TopSite Y).Fam B U} (h : b.Good s) :
    ((TopSite.map f).pullSheets b).Good (U := Opens.comap f U) (fun x hx => s (f x) hx) :=
  (TopSite.map f).pull_good (D := Opens.comap f U) (U := U) (u := fun _ h => h) trivial h
theorem RegAt.pull {s : ∀ y, B y} (h : b.RegAt (f x) s) :
    ((TopSite.map f).pullSheets b).RegAt x (fun z => s (f z)) :=
  let ⟨_, hx, hU⟩ := h
  ⟨_, hx, hU.pull f⟩
theorem RegOn.pull {s : ∀ y, B y} {W : Set Y} (h : b.RegOn W s) :
    ((TopSite.map f).pullSheets b).RegOn (f ⁻¹' W) (fun z => s (f z)) :=
  fun _ hz => (h hz).pull f
public def Hom.pullOpen (s : b.Sec U) : ((TopSite.map f).pullSheets b).Sec (Opens.comap f U) :=
  mkSec _ _ (s.good.pull f)
@[simp]
theorem Hom.pullOpen_app (s : b.Sec U) (x : X) (h) :
    s.pullOpen f x h = s (f x) h := rfl
variable {f}
theorem regAt_pull_iff [∀ y, Nonempty (B y)] {s : ∀ x, B (f x)} :
    ((TopSite.map f).pullSheets b).RegAt x s ↔
      ∃ t, b.RegAt (f x) t ∧ ∀ᶠ z in 𝓝 x, t (f z) = s z := by
  constructor
  · intro hs
    obtain ⟨t, ht, he⟩ := b.exists_regAt (s x)
    exact ⟨t, ht, (ht.pull f).eventuallyEq hs he⟩
  · rintro ⟨t, ht, he⟩
    exact (ht.pull f).congr he
variable {m : ∀ x, B (f x) → A x}
theorem map_pull_iff [∀ y, Nonempty (B y)] :
    ((TopSite.map f).pullSheets b).Map a m ↔
      ∀ x s, b.RegAt (f x) s → a.RegAt x (fun z => m z (s (f z))) := by
  constructor
  · exact fun h _ _ hs => h.regAt (hs.pull f)
  · intro h
    refine map_of_regAt fun x s hs => ?_
    obtain ⟨t, ht, he⟩ := regAt_pull_iff.mp hs
    exact (h x t ht).congr (he.mono fun z => congrArg (m z))
theorem map_pull_iff_good :
    ((TopSite.map f).pullSheets b).Map a m ↔
      ∀ (V : Opens Y) (s : (TopSite Y).Fam B V), b.Good s →
        a.Good (U := Opens.comap f V) (fun x hx => m x (s (f x) hx)) := by
  constructor
  · exact fun h _ _ hs => h (hs.pull f)
  · intro h
    apply Geom.from_pull
    intro V s
    rw [TopSite.over_eq_chart]
    exact (h _ _ s.good).map
end Pull
section Good
variable {A : X → Type*} {a : TopSheets A} {x : X} {U V : Opens X}
variable {s : (TopSite X).Fam A U} {t : (TopSite X).Fam A V}
theorem Good.eventuallyEq (hs : a.Good s) (ht : a.Good t)
    {hx kx} (h : s x hx = t x kx) :
    ∀ᶠ y in 𝓝 x, ∀ hy ky, s y hy = t y ky := by
  let i : U ⊓ V ⟶ U := inf_le_left.hom
  let j : U ⊓ V ⟶ V := inf_le_right.hom
  obtain ⟨_, hz, _, -, hW⟩ := a.local_eq (hs.res i) (ht.res j)
    (p := x) ⟨hx.down, kx.down⟩ h
  exact (TopSite.eventually_mem hz.down).mono fun y hy _ _ => hW y ⟨hy⟩
theorem Good.isOpen_eq (hs : a.Good s) (ht : a.Good t) :
    IsOpen {x | ∃ hx kx, s x hx = t x kx} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx, kx, h⟩
  filter_upwards [TopSite.eventually_mem hx.down, TopSite.eventually_mem kx.down,
    hs.eventuallyEq ht h] with y hy ky eq
  exact ⟨⟨hy⟩, ⟨ky⟩, eq _ _⟩
theorem good_of_isOpen_eq
    (h : ∀ (V : Opens X) (t : (TopSite X).Fam A V), a.Good t →
      IsOpen {x | ∃ hx kx, s x hx = t x kx}) :
    a.Good s := by
  refine a.locality fun x hx => ?_
  obtain ⟨V, kx, t, ht, e⟩ := a.exists_good (s x hx)
  let W : Opens X := ⟨_, h V t ht⟩
  have i : W ≤ U := by rintro _ ⟨hy, -⟩; exact hy.down
  have j : W ≤ V := by rintro _ ⟨_, ky, -⟩; exact ky.down
  refine ⟨W, ⟨hx, kx, e.symm⟩, i.hom, rfl, (ht.res j.hom).congr fun y hy => ?_⟩
  obtain ⟨hy', ky, e'⟩ := hy.down
  exact e'.symm
theorem good_of_pull (f : C(Y, X))
    (hf : ∀ W : Set X, W ⊆ U → IsOpen (f ⁻¹' W) → IsOpen W)
    (h : ((TopSite.map f).pullSheets a).Good (U := Opens.comap f U)
      (fun y hy => s (f y) hy)) :
    a.Good s := by
  refine good_of_isOpen_eq fun V t ht => hf _ (fun _ h => ?_) ?_
  · obtain ⟨hy, -⟩ := h
    exact hy.down
  exact h.isOpen_eq (ht.pull f)
end Good
end Sheets
namespace TopSite
public abbrev val (W : Set X) : C(W, X) := ⟨Subtype.val, continuous_subtype_val⟩
public abbrev subtype (W : Set X) := map (val W)
end TopSite
namespace Sheets
section Subtype
variable {A : X → Type*} {a : TopSheets A} {U : Opens X}
public abbrev onSet (a : TopSheets A) (W : Set X) : TopSheets (fun x : W => A x) :=
  (TopSite.subtype W).pullSheets a
theorem RegOn.global_onSet {s : ∀ x, A x} {W : Set X} (h : a.RegOn W s) :
    (a.onSet W).Global (fun x => s x) :=
  global_of_regAt fun x => (h x.property).pull (TopSite.val W)
theorem good_iff_global_onSet {s : (TopSite X).Fam A U} :
    a.Good s ↔ (a.onSet U).Global (fun x => s x ⟨x.property⟩) := by
  constructor
  · intro hs V
    have h : V ≤ Opens.comap (TopSite.val U) U := fun x _ => x.property
    exact (hs.pull (TopSite.val U)).res h.hom
  · intro hs
    refine good_of_pull (TopSite.val U) ?_ (hs _)
    intro W hW ho
    have e : Subtype.val '' ((TopSite.val U) ⁻¹' W) = W :=
      Set.image_preimage_eq_of_subset (by simpa only [Subtype.range_coe] using hW)
    exact e ▸ U.isOpen.isOpenMap_subtype_val _ ho
theorem regOn_iff_global_onSet {W : Set X} (ho : IsOpen W) {s : ∀ x, A x} :
    a.RegOn W s ↔ (a.onSet W).Global (fun x => s x) :=
  (regOn_iff_good (U := ⟨W, ho⟩)).trans good_iff_global_onSet
public def secEquivOnSet (a : TopSheets A) (U : Opens X) : a.Sec U ≃ (a.onSet U).Sections where
  toFun s := mkGlobal _ _ (good_iff_global_onSet.mp s.good)
  invFun t := mkSec _ (fun x hx => t ⟨x, hx.down⟩ ()) (good_iff_global_onSet.mpr t.isGlobal)
  left_inv _ := rfl
  right_inv _ := rfl
@[simp]
theorem secEquivOnSet_app (s : a.Sec U) (x : U) :
    a.secEquivOnSet U s x () = s x ⟨x.property⟩ := rfl
@[simp]
theorem secEquivOnSet_symm_app (s : (a.onSet U).Sections) (x hx) :
    (a.secEquivOnSet U).symm s x hx = s ⟨x, hx.down⟩ () := rfl
end Subtype
section Const
variable {R : Type*}
theorem regAt_const_iff {x : X} {s : X → R} :
    (const (TopSite X) R).RegAt x s ↔ ∀ᶠ y in 𝓝 x, s y = s x :=
  let h := (global_const (TopSite X) (s x)).regAt x
  ⟨fun hs => hs.eventuallyEq h rfl, fun hs => h.congr (hs.mono fun _ => Eq.symm)⟩
theorem global_const_iff {s : X → R} :
    (const (TopSite X) R).Global s ↔ IsLocallyConstant s := by
  rw [global_iff_regAt, IsLocallyConstant.iff_eventually_eq]
  exact forall_congr' fun _ => regAt_const_iff
theorem onSet_const (W : Set X) :
    (const (TopSite X) R).onSet W = const (TopSite W) R :=
  (TopSite.subtype W).pull_const R
theorem good_const_iff {U : Opens X} {s : (TopSite X).Fam (fun _ => R) U} :
    (const (TopSite X) R).Good s ↔
      IsLocallyConstant (fun x : U => s x ⟨x.property⟩) := by
  rw [good_iff_global_onSet, onSet_const, global_const_iff]
  rfl
end Const
section Extension
variable {A : X → Type*} {a : TopSheets A} {U : Opens X}
public def RegOn.sec {s : ∀ x, A x} (h : a.RegOn U s) : a.Sec U := mkSec _ _ h.good
@[simp] theorem RegOn.sec_app {s : ∀ x, A x} (h : a.RegOn U s) (x hx) :
    h.sec x hx = s x := rfl
namespace Hom
variable [∀ x, Zero (A x)] (s : a.Sec U)
open Classical in
public def extend (x : X) : A x :=
  if h : x ∈ U then s x ⟨h⟩ else 0
@[simp]
theorem extend_of_mem {x : X} (h : x ∈ U) : s.extend x = s x ⟨h⟩ :=
  dif_pos h
@[simp]
theorem extend_of_notMem {x : X} (h : x ∉ U) : s.extend x = 0 :=
  dif_neg h
theorem regOn_extend : a.RegOn U s.extend :=
  Good.regOn (s.good.congr fun _ h => (s.extend_of_mem h.down).symm)
@[simp]
theorem sec_extend : s.regOn_extend.sec = s :=
  Hom.ext (funext fun _ => funext fun h => s.extend_of_mem h.down)
theorem extend_injective : Function.Injective (extend (a := a) (U := U)) := by
  intro s t e
  refine Hom.ext (funext fun x => funext fun h => ?_)
  exact (s.extend_of_mem h.down).symm.trans ((congrFun e x).trans (t.extend_of_mem h.down))
end Hom
section
variable [∀ x, AddCommGroup (A x)] [a.Additive]
@[simp]
theorem Hom.extend_zero : (0 : a.Sec U).extend = 0 := by
  funext x
  by_cases hx : x ∈ U
  · rw [extend_of_mem _ hx]
    rfl
  · exact extend_of_notMem _ hx
@[simp]
theorem Hom.extend_add (s t : a.Sec U) : (s + t).extend = s.extend + t.extend := by
  funext x
  by_cases hx : x ∈ U
  · rw [extend_of_mem _ hx, Pi.add_apply, extend_of_mem _ hx, extend_of_mem _ hx]
    rfl
  · simp [hx]
public def extendAddHom (a : TopSheets A) [a.Additive] (U : Opens X) :
    a.Sec U →+ ∀ x, A x where
  toFun := Hom.extend
  map_zero' := Hom.extend_zero
  map_add' := Hom.extend_add
@[simp] theorem extendAddHom_apply (s : a.Sec U) : a.extendAddHom U s = s.extend := rfl
end
end Extension
section Local
variable {A : X → Type*} {B : X → Type*} {a : TopSheets A} {b : TopSheets B}
variable {s : ∀ x, A x} {x : X} {m : ∀ x, A x → B x}
theorem regAt_of_pull (f : C(Y, X)) (y : Y) (hf : 𝓝 (f y) ≤ Filter.map f (𝓝 y))
    (h : ((TopSite.map f).pullSheets a).RegAt y (fun z => s (f z))) :
    a.RegAt (f y) s := by
  let : ∀ x, Nonempty (A x) := fun x => ⟨s x⟩
  obtain ⟨t, ht, he⟩ := regAt_pull_iff.mp h
  exact ht.congr (Eventually.filter_mono hf (eventually_map.mpr he))
theorem Map.exists_lift_regAt (hm : a.Map b m) [∀ x, Nonempty (A x)]
    {t : ∀ x, B x} (ht : b.RegAt x t) (v : A x) (hv : m x v = t x) :
    ∃ s, a.RegAt x s ∧ s x = v ∧ ∀ᶠ z in 𝓝 x, m z (s z) = t z := by
  obtain ⟨s, hs, rfl⟩ := a.exists_regAt v
  exact ⟨s, hs, rfl, (hm.regAt hs).eventuallyEq ht hv⟩
theorem Map.reflect_regAt (hm : a.Map b m)
    (hi : ∀ᶠ z in 𝓝 x, Function.Injective (m z))
    (h : b.RegAt x (fun z => m z (s z))) :
    a.RegAt x s := by
  let : ∀ x, Nonempty (A x) := fun x => ⟨s x⟩
  obtain ⟨t, ht, -, he⟩ := hm.exists_lift_regAt h (s x) rfl
  exact ht.congr ((hi.and he).mono fun _ hz => hz.1 hz.2)
end Local
end Sheets
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Topos.GermMap ===
section
section
namespace OAI.NumberTheory.Transcendence
open CategoryTheory
lemma Sheets.map_of_enough_germs {S : Site} {A : S.pt → Type*} {B : S.pt → Type*}
    {a : Sheets A} {b : Sheets B} {m : ∀ p, A p → B p}
    (h : ∀ p (t : A p), ∃ (U : S.Obj) (x : S.ptOver U p) (s : S.Fam A U),
      s p x = t ∧ a.Good s ∧ b.Good (fun q z => m q (s q z))) :
    a.Map b m := by
  intro U s hs
  apply b.locality
  intro p x
  obtain ⟨V, y, t, e, ht, hm⟩ := h p (s p x)
  obtain ⟨W, z, i, j, hi, hj⟩ := S.refine_pair x y
  obtain ⟨W', z', k, hk, he⟩ := a.local_eq (ht.res j) (hs.res i) z (by simpa [hi, hj])
  exact ⟨W', z', (k ≫ i), by simp [hk, hi],
    ((hm.res j).res k).congr fun q z => by simp [he]⟩
lemma Geom.from_pull_enough_germs {S : Site} {T : Site} {f : Geom S T}
    {A : T.pt → Type*} {B : S.pt → Type*}
    {a : Sheets A} {b : Sheets B} {m : ∀ p, A (f p) → B p}
    (h : ∀ p (t : A (f p)), ∃ (U : T.Obj) (x : T.ptOver U (f p)) (s : T.Fam A U),
      s (f p) x = t ∧ a.Good s ∧
      (f.overS U).Map b (fun q z => m q (s (f q) z))) :
    (f.pullSheets a).Map b m := by
  apply Sheets.map_of_enough_germs
  intro p t
  obtain ⟨U, x, s, e, hs, hm⟩ := h p t
  obtain ⟨V, y, u, hu, rfl⟩ := (f.overS U).exists_good x
  exact ⟨V, y, _, e, f.pull_good hu hs, hm hu⟩
lemma Geom.from_pull_generate {S : Site} {T : Site} {f : Geom S T}
    {A : T.pt → Type*} {B : S.pt → Type*}
    (a : Sheets.Basis A) {b : Sheets B} {m : ∀ p, A (f p) → B p}
    (h : ∀ {U : T.Obj} (s : T.Fam A U), a.Basic s →
      (f.overS U).Map b (fun q z => m q (s (f q) z))) :
    (f.pullSheets a.generate).Map b m := by
  apply Geom.from_pull_enough_germs
  intro p t
  obtain ⟨U, x, s, hs, e⟩ := a.exists_basic t
  exact ⟨_, x, s, e, a.good hs, h s hs⟩
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.Et.Site ===
section
section
noncomputable section
open CategoryTheory Limits
open AlgebraicGeometry
namespace OAI.NumberTheory.Transcendence
public structure EtField where
  carrier : Type
  [field : Field carrier]
  [closed : IsAlgClosed carrier]
public noncomputable instance _inst_cf0b_field_1 : (self : OAI.NumberTheory.Transcendence.EtField) → Field.{0} self.carrier := @_root_.OAI.NumberTheory.Transcendence.EtField.field
public noncomputable instance _inst_cf0b_closed_2 : ∀ (self : OAI.NumberTheory.Transcendence.EtField), IsAlgClosed.{0} self.carrier := @_root_.OAI.NumberTheory.Transcendence.EtField.closed
public abbrev EtField.sp (k : EtField) := Sp k.carrier
public abbrev EtSite (X : Scheme.{0}) := OverSite (@Etale) EtField.sp X
end OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence
namespace AlgebraicGeometry.Scheme
public abbrev GeomPt (X : Scheme.{0}) := OverPoint EtField.sp X
public abbrev GeomPt.of {X : Scheme.{0}} {Ω : Type} [Field Ω] [IsAlgClosed Ω] (f : Sp Ω ⟶ X) :
    X.GeomPt := ⟨⟨Ω⟩, f⟩
public abbrev EtChart (X : Scheme.{0}) := OverChart (@Etale) X
public instance (X : Scheme.{0}) : Category.{0} X.EtChart :=
  OverChart.instCategory
public abbrev EtChart.of {X Y : Scheme.{0}} (f : Y ⟶ X) [Etale f] : X.EtChart :=
  ⟨_, f, inferInstance⟩
end AlgebraicGeometry.Scheme
namespace OAI.NumberTheory.Transcendence
variable {X Y Z : Scheme.{0}}
public instance (U : X.EtChart) : Etale U.hom := U.prop
public instance {U V : X.EtChart} (f : OverChart.Hom U V) : Etale f.left := by
  have : Etale ((f.left ≫ V.hom)) := f.w.symm ▸ (inferInstance : Etale U.hom)
  exact Etale.of_comp f.left V.hom
namespace OverPoint
variable (x : X.GeomPt)
public abbrev Ω := x.idx.carrier
public abbrev pt : X.pt x.Ω := ⟨x.hom⟩
public def center : X := x.hom default
@[simp] lemma center_push (f : X ⟶ Y) : (x.push f).center = f x.center := rfl
@[simp] lemma hom_apply (t : Sp x.Ω) : x.hom t = x.center :=
  congrArg _ (Subsingleton.elim t default)
public def ofPoint (x : X) : X.GeomPt :=
  ⟨⟨AlgebraicClosure (X.residueField x)⟩,
    (Sp.map (algebraMap (X.residueField x) _) ≫ X.fromSpecResidueField x)⟩
@[simp] lemma center_ofPoint (x : X) : (ofPoint x).center = x := by
  exact X.fromSpecResidueField_apply x
    ((Sp.map (algebraMap (X.residueField x) (AlgebraicClosure (X.residueField x)))) default)
lemma center_surjective : Function.Surjective (center (X := X)) :=
  fun x => ⟨_, center_ofPoint x⟩
@[simp] lemma Lift.apply_center_up {x : X.GeomPt} {f : Y ⟶ X} (t : x.Lift f) :
    f t.up.center = x.center := congrArg center t.push_up
section
variable (f : Y ⟶ X) [Etale f]
lemma exists_lift_of_center (y : Y) (h : f y = x.center) :
    ∃ t : x.Lift f, t.up.center = y := by
  obtain ⟨l, h₁, h₂⟩ := Scheme.exists_fac_of_etale_of_isSepClosed f x.hom _ h
  exact ⟨⟨l, h₁⟩, h₂⟩
lemma nonempty_lift_iff : Nonempty (x.Lift f) ↔ x.center ∈ Set.range f := by
  constructor
  · rintro ⟨t⟩
    exact ⟨_, t.apply_center_up⟩
  · rintro ⟨y, hy⟩
    obtain ⟨t, _⟩ := x.exists_lift_of_center f y hy
    exact ⟨t⟩
end
theorem isPullback_equalizer_diagonal {C : Type*} [Category* C] {X Y Z : C}
    {f g : X ⟶ Y} {p : Y ⟶ Z} [HasEqualizer f g] [HasPullback p p]
    (h : (f ≫ p) = (g ≫ p)) :
    IsPullback (equalizer.ι f g) ((equalizer.ι f g ≫ f))
      (pullback.lift f g h) (pullback.diagonal p) := by
  refine IsPullback.mk' ?_ ?_ ?_
  · apply pullback.hom_ext
    · simp only [Category.assoc]; erw [pullback.lift_fst, pullback.diagonal_fst]; simp
    · simp only [Category.assoc]; erw [pullback.lift_snd, pullback.diagonal_snd]; simp [equalizer.condition f g]
  · exact fun _ _ _ e _ => (cancel_mono (equalizer.ι f g)).mp e
  · intro T a b w
    have e : (a ≫ f) = b := by
      have hw := congrArg (· ≫ pullback.fst p p) w
      simp only [Category.assoc] at hw
      erw [pullback.lift_fst, pullback.diagonal_fst, Category.comp_id] at hw
      exact hw
    have e' : (a ≫ g) = b := by
      have hw := congrArg (· ≫ pullback.snd p p) w
      simp only [Category.assoc] at hw
      erw [pullback.lift_snd, pullback.diagonal_snd, Category.comp_id] at hw
      exact hw
    exact ⟨equalizer.lift a (e.trans e'.symm), by simp, by simp [e]⟩
lemma isOpenImmersion_equalizer {f g : X ⟶ Y} (p : Y ⟶ Z)
    [IsOpenImmersion (pullback.diagonal p)] (h : (f ≫ p) = (g ≫ p)) :
    IsOpenImmersion (equalizer.ι f g) :=
  MorphismProperty.of_isPullback (isPullback_equalizer_diagonal h).flip inferInstance
lemma nonempty_lift_equalizer (x : X.GeomPt) (f g : X ⟶ Y) :
    Nonempty (x.Lift (equalizer.ι f g)) ↔ x.push f = x.push g := by
  rw [push_eq_iff]
  constructor
  · rintro ⟨t⟩
    rw [← t.fac, Category.assoc, Category.assoc, equalizer.condition]
  · exact fun h => ⟨⟨equalizer.lift _ h, equalizer.lift_ι _ h⟩⟩
lemma hom_ext {f g : X ⟶ Y} (p : Y ⟶ Z) [IsOpenImmersion (pullback.diagonal p)]
    (w : (f ≫ p) = (g ≫ p)) (h : ∀ x : X.GeomPt, x.push f = x.push g) : f = g := by
  have := isOpenImmersion_equalizer p w
  have he : IsIso (equalizer.ι f g) := by
    rw [isIso_iff_isOpenImmersion_and_surjective]
    refine ⟨this, ⟨fun y => ?_⟩⟩
    obtain ⟨x, rfl⟩ := center_surjective y
    exact (x.nonempty_lift_iff _).mp ((x.nonempty_lift_equalizer ..).mpr (h x))
  exact (cancel_epi _).mp (equalizer.condition f g)
end OverPoint
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.Topos.OverMap ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open CategoryTheory CategoryTheory.Limits
universe u
variable {C : Type u} [Category.{0} C]
variable {P : MorphismProperty C}
variable {ι : Type u} {Z : ι → C} {X Y : C}
namespace OverChart
section
variable (P X)
public abbrev toOver : OverChart P X ⥤ P.Over ⊤ X where
  obj U := MorphismProperty.Over.mk _ U.hom U.prop
  map f := MorphismProperty.Over.homMk f.left f.w
  map_id _ := rfl
  map_comp _ _ := rfl
public abbrev ofOver : P.Over ⊤ X ⥤ OverChart P X where
  obj U := ⟨U.left, U.hom, U.prop⟩
  map f := ⟨f.left, MorphismProperty.Over.w f⟩
  map_id _ := rfl
  map_comp _ _ := rfl
theorem to_of : toOver P X ⋙ ofOver P X = 𝟭 _ := rfl
theorem of_to : ofOver P X ⋙ toOver P X = 𝟭 _ := rfl
public def equivalence : OverChart P X ≌ P.Over ⊤ X where
  functor := toOver P X
  inverse := ofOver P X
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp U := Category.comp_id (𝟙 ((toOver P X).obj U))
end
public abbrev unit (P : MorphismProperty C) [P.ContainsIdentities] (X : C) : OverChart P X :=
  ⟨X, 𝟙 X, P.id_mem _⟩
public abbrev toUnit [P.ContainsIdentities] (U : OverChart P X) : U ⟶ unit P X :=
  ⟨U.hom, Category.comp_id _⟩
public abbrev join [P.IsStableUnderComposition] (U : OverChart P X) (V : OverChart P U.left) :
    OverChart P X :=
  ⟨V.left, (V.hom ≫ U.hom), P.comp_mem _ _ V.prop U.prop⟩
public abbrev joinHom [P.IsStableUnderComposition] (U : OverChart P X) (V : OverChart P U.left) :
    U.join V ⟶ U :=
  ⟨V.hom, rfl⟩
theorem Hom.prop [P.HasOfPostcompProperty P] {U V : OverChart P X} (f : U ⟶ V) :
    P f.left :=
  P.of_postcomp f.left V.hom V.prop (f.w.symm ▸ U.prop)
section
variable [HasPullbacks C] [P.IsStableUnderBaseChange]
public abbrev pull (U : OverChart P Y) (f : X ⟶ Y) : OverChart P X :=
  ⟨_, pullback.snd U.hom f, MorphismProperty.pullback_snd _ _ U.prop⟩
public abbrev fst (U : OverChart P Y) (f : X ⟶ Y) : (U.pull f).left ⟶ U.left :=
  pullback.fst _ _
theorem isPullback (U : OverChart P Y) (f : X ⟶ Y) :
    IsPullback (U.fst f) (U.pull f).hom U.hom f :=
  IsPullback.of_hasPullback _ _
end
theorem factor {U U' : OverChart P X} {V : OverChart P Y} {f : X ⟶ Y}
    {g : U.left ⟶ V.left} {g' : U'.left ⟶ V.left}
    (h : IsPullback g U.hom V.hom f) (h' : CommSq g' U'.hom V.hom f) :
    ∃ i : U' ⟶ U, (i.left ≫ g) = g' :=
  ⟨⟨h.lift _ _ h'.w, h.lift_snd ..⟩, h.lift_fst ..⟩
variable [HasPullbacks C] [P.IsStableUnderBaseChange] [P.IsMultiplicative]
    [P.HasOfPostcompProperty P]
theorem refine_square_equal {U : OverChart P X} {V : OverChart P Y} {f : X ⟶ Y}
    {g g' : U.left ⟶ V.left} (h : CommSq g U.hom V.hom f) (h' : CommSq g' U.hom V.hom f)
    {p : OverPoint Z X} (x : p.Lift U.hom) (he : (x.hom ≫ g) = (x.hom ≫ g')) :
    ∃ (W : OverChart P X) (y : p.Lift W.hom) (i : W ⟶ U),
      y.res i = x ∧ (i.left ≫ g) = (i.left ≫ g') := by
  obtain ⟨j, rfl⟩ := factor (V.isPullback f) h
  obtain ⟨j', rfl⟩ := factor (V.isPullback f) h'
  obtain ⟨W, y, i, hy, hi⟩ := OverPoint.refineEqual j j' x <| by
    refine OverPoint.Lift.ext <| (V.isPullback f).hom_ext ?_ (by simp)
    simpa [OverPoint.Lift.res] using he
  exact ⟨W, y, i, hy, by simp [← Category.assoc, ← comp_left, hi]⟩
end OverChart
namespace OverPoint.Lift
theorem cast_up {p q : OverPoint Z X} (h : p = q) {f : Y ⟶ X} (x : p.Lift f) :
    (h ▸ x : q.Lift f).up = x.up := by
  cases h; rfl
@[simp] theorem res_up {p : OverPoint Z X} {U V : OverChart P X} (x : p.Lift U.hom)
    (i : U ⟶ V) : (x.res i).up = x.up.push i.left := rfl
theorem eq_cast {p q : OverPoint Z X} (h : p = q) {f : Y ⟶ X} {x : p.Lift f} {y : q.Lift f}
    (hu : y.up = x.up) :
    y = h ▸ x := by
  cases h; exact up_injective hu
end OverPoint.Lift
namespace OverSite
open OverPoint
variable [HasPullbacks C] [P.IsStableUnderBaseChange] [P.IsMultiplicative]
    [P.HasOfPostcompProperty P]
theorem site_map {U V : OverChart P X} (i : U ⟶ V) (p : OverPoint Z X) :
    (OverSite P Z X).map i p = fun x => x.res i := rfl
public def squareBasis (Z : ι → C) (f : X ⟶ Y) (V : OverChart P Y) :
    Sheets.Basis (S := OverSite P Z X) (fun p => (p.push f).Lift V.hom) where
  Basic {U} s := ∃ (g : U.left ⟶ V.left) (w : CommSq g U.hom V.hom f),
    s = fun _ x => x.map w
  res i _ hs := by
    obtain ⟨g, w, rfl⟩ := hs
    exact ⟨(i.left ≫ g), ⟨by rw [Category.assoc, w.w, i.w_assoc]⟩,
      funext fun p => funext fun x => Lift.ext (Category.assoc ..)⟩
  exists_basic y := by
    let h := V.isPullback f
    obtain ⟨x, hx⟩ := (Lift.map_bijective h).surjective y
    exact ⟨V.pull f, x, _, ⟨_, h.toCommSq, rfl⟩, hx⟩
  local_eq hs ht _ x he := by
    obtain ⟨g, w, rfl⟩ := hs
    obtain ⟨g', w', rfl⟩ := ht
    obtain ⟨W, y, i, hy, hi⟩ := OverChart.refine_square_equal w w' x (congrArg Lift.hom he)
    exact ⟨W, y, i, hy, fun q z => Lift.ext <| show CategoryStruct.comp (CategoryStruct.comp _ _) _ = CategoryStruct.comp (CategoryStruct.comp _ _) _ by
      rw [Category.assoc, Category.assoc, hi]⟩
variable (P Z) in
public abbrev map (f : X ⟶ Y) :
    Geom (OverSite P Z X) (OverSite P Z Y) where
  pt p := p.push f
  overS V := (squareBasis Z f V).generate
  map {V W} i := by
    apply (squareBasis Z f V).map
    rintro U s ⟨g, w, rfl⟩
    apply (squareBasis Z f W).good
    exact ⟨(g ≫ i.left), ⟨by rw [Category.assoc, i.w, w.w]⟩,
      funext fun p => funext fun x => Lift.ext (Category.assoc ..)⟩
@[simp] theorem map_pt (f : X ⟶ Y) (p : OverPoint Z X) :
    map P Z f p = p.push f := rfl
variable {f : X ⟶ Y} {U : OverChart P X} {V : OverChart P Y} {g : U.left ⟶ V.left}
theorem square_good (w : CommSq g U.hom V.hom f) :
    ((map P Z f).overS V).Good (U := U) (fun _ x => x.map w) :=
  (squareBasis ..).good ⟨_, w, rfl⟩
public def square (Z : ι → C) (w : CommSq g U.hom V.hom f) :
    ((map P Z f).overS V).Sec U :=
  Sheets.mkSec _ _ (square_good w)
@[simp] theorem square_app (w : CommSq g U.hom V.hom f) (p : OverPoint Z X)
    (x : p.Lift U.hom) :
    square Z w p x = x.map w := rfl
theorem triangle_global (g : X ⟶ V.left) (w : (g ≫ V.hom) = f) :
    ((map P Z f).overS V).Global (fun p => ⟨(p.hom ≫ g), by simp [w]⟩) := by
  intro U
  have w' : CommSq ((U.hom ≫ g)) U.hom V.hom f := ⟨by rw [Category.assoc, w]⟩
  exact (square_good w').congr fun p x => Lift.ext (x.fac_assoc _)
theorem taut_global (V : OverChart P Y) :
    ((map P Z V.hom).overS V).Global (fun p => p.taut V.hom) :=
  fun U => (triangle_global _ (Category.id_comp V.hom) U).congr fun _ _ =>
    Lift.ext (Category.comp_id _)
public def taut (Z : ι → C) (V : OverChart P Y) :
    ((map P Z V.hom).overS V).Sections :=
  Sheets.mkGlobal _ _ (taut_global V)
theorem from_over {A : OverPoint Z X → Type*} {a : Sheets (S := OverSite P Z X) A}
    {m : ∀ p : OverPoint Z X, (p.push f).Lift V.hom → A p}
    (h : ∀ ⦃U : OverChart P X⦄ ⦃g : U.left ⟶ V.left⦄ (w : CommSq g U.hom V.hom f),
      a.Good (U := U) (fun p x => m p (x.map w))) :
    ((map P Z f).overS V).Map a m :=
  (squareBasis ..).map (by rintro _ _ ⟨_, w, rfl⟩; exact h w)
theorem from_pull {A : OverPoint Z X → Type*} {a : Sheets (S := OverSite P Z X) A}
    {B : OverPoint Z Y → Type*} {b : Sheets (S := OverSite P Z Y) B}
    {m : ∀ p : OverPoint Z X, B (p.push f) → A p}
    (h : ∀ ⦃U : OverChart P X⦄ ⦃V : OverChart P Y⦄ ⦃g : U.left ⟶ V.left⦄
      (w : CommSq g U.hom V.hom f) (s : b.Sec V),
      a.Good (U := U) (fun p x => m p (s (p.push f) (x.map w)))) :
    ((map P Z f).pullSheets b).Map a m :=
  (map P Z f).from_pull fun _ s => from_over fun _ _ w => h w s
variable (P Z)
@[simp] theorem map_id :
    map P Z (𝟙 X) = Geom.id (OverSite P Z X) := by
  symm
  refine Geom.ext (fun p => (p.push_id).symm) fun U => Sheets.Good.map ?_
  have w : CommSq (𝟙 _) U.hom U.hom (𝟙 _) := ⟨by simp⟩
  exact (square_good w).congr fun p x => Lift.eq_cast _ <| by
    exact (Lift.up_map ..).trans (push_id _)
theorem map_comp {T : C} (f : X ⟶ Y) (g : Y ⟶ T) :
    map P Z ((f ≫ g)) = (map P Z g).comp (map P Z f) := by
  refine Geom.ext (fun p => p.push_comp f g) fun V => from_over ?_
  intro U h w
  let pb := V.isPullback g
  obtain ⟨k, rfl, hk⟩ := pb.exists_lift h ((U.hom ≫ f)) (by rw [w.w, Category.assoc])
  exact ((map P Z f).pull_good (square_good ⟨hk⟩) (square_good pb.toCommSq)).congr
    fun p x => Lift.eq_cast _ <| by
      rw [Lift.up_map, Lift.up_map, Lift.up_map, push_comp]
variable {P Z}
theorem from_over_pullback {A : OverPoint Z X → Type*} {a : Sheets (S := OverSite P Z X) A}
    {m : ∀ p : OverPoint Z X, (p.push f).Lift V.hom → A p}
    (h : IsPullback g U.hom V.hom f)
    (hm : a.Good (U := U) (fun p x => m p (x.map h.toCommSq))) :
    ((map P Z f).overS V).Map a m := by
  apply from_over
  intro U' g' w
  obtain ⟨i, rfl⟩ := OverChart.factor h w
  exact (hm.res i).congr fun p x => congrArg (m p) (Lift.ext (Category.assoc ..))
end OverSite
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.Affine.Basic ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Set Topology TopologicalSpace
noncomputable local instance (priority := high) _lhinst_0ccb_zariski_1 : (X : Type) → [OAI.NumberTheory.Transcendence.Groups.Preaffine X] → TopologicalSpace.{0} X := @_root_.OAI.NumberTheory.Transcendence.Groups.zariski
variable {X Y : Type} [Preaffine X] [Preaffine Y]
variable {s t : Set X} {x : X}
theorem ZOpen.isOpen (h : ZOpen s) : IsOpen s := h
theorem ZClosed.isClosed (h : ZClosed s) : IsClosed s := h
@[simp] theorem zClosed_univ : ZClosed (univ : Set X) := isClosed_univ
@[simp] theorem zClosed_empty : ZClosed (∅ : Set X) := isClosed_empty
@[simp] theorem zOpen_univ : ZOpen (univ : Set X) := isOpen_univ
@[simp] theorem zOpen_empty : ZOpen (∅ : Set X) := isOpen_empty
theorem ZClosed.compl (h : ZClosed s) : ZOpen sᶜ := h.isClosed.isOpen_compl
theorem ZOpen.compl (h : ZOpen s) : ZClosed sᶜ := h.isOpen.isClosed_compl
@[simp] theorem zClosed_compl_iff : ZClosed sᶜ ↔ ZOpen s := isClosed_compl_iff
@[simp] theorem zOpen_compl_iff : ZOpen sᶜ ↔ ZClosed s := isOpen_compl_iff
theorem ZClosed.union (hs : ZClosed s) (ht : ZClosed t) : ZClosed (s ∪ t) :=
  hs.isClosed.union ht
theorem ZClosed.inter (hs : ZClosed s) (ht : ZClosed t) : ZClosed (s ∩ t) :=
  hs.isClosed.inter ht
theorem ZOpen.union (hs : ZOpen s) (ht : ZOpen t) : ZOpen (s ∪ t) :=
  hs.isOpen.union ht
theorem ZOpen.inter (hs : ZOpen s) (ht : ZOpen t) : ZOpen (s ∩ t) :=
  hs.isOpen.inter ht
theorem ZClosed.sdiff (hs : ZClosed s) (ht : ZOpen t) : ZClosed (s \ t) :=
  hs.isClosed.sdiff ht
theorem ZOpen.sdiff (hs : ZOpen s) (ht : ZClosed t) : ZOpen (s \ t) :=
  hs.isOpen.sdiff ht
section
variable {ι : Sort*} {u : ι → Set X}
theorem zClosed_iInter (hu : ∀ i, ZClosed (u i)) : ZClosed (⋂ i, u i) :=
  isClosed_iInter hu
theorem zClosed_sInter {U : Set (Set X)} (h : ∀ t ∈ U, ZClosed t) : ZClosed (⋂₀ U) :=
  isClosed_sInter h
theorem zOpen_iUnion (hu : ∀ i, ZOpen (u i)) : ZOpen (⋃ i, u i) :=
  isOpen_iUnion hu
theorem zClosed_iUnion [Finite ι] (hu : ∀ i, ZClosed (u i)) : ZClosed (⋃ i, u i) :=
  isClosed_iUnion_of_finite hu
theorem zOpen_iInter [Finite ι] (hu : ∀ i, ZOpen (u i)) : ZOpen (⋂ i, u i) :=
  isOpen_iInter_of_finite hu
theorem zClosed_setOf_forall {p : X → ι → Prop} (hp : ∀ i, ZClosed {x | p x i}) :
    ZClosed {x | ∀ i, p x i} := by
  rw [Set.ofPred_forall]
  exact zClosed_iInter hp
end
theorem subset_zClosure : s ⊆ zClosure s := subset_closure
theorem zClosed_zClosure : ZClosed (zClosure s) := isClosed_closure
theorem ZClosed.zClosure_eq (h : ZClosed s) : zClosure s = s := h.isClosed.closure_eq
theorem zClosure_minimal (h : s ⊆ t) (ht : ZClosed t) : zClosure s ⊆ t := closure_minimal h ht
theorem zClosure_mono (h : s ⊆ t) : zClosure s ⊆ zClosure t := closure_mono h
@[simp] theorem zClosure_zClosure : zClosure (zClosure s) = zClosure s :=
  zClosed_zClosure.zClosure_eq
@[simp] theorem zClosure_empty : zClosure (∅ : Set X) = ∅ := zClosed_empty.zClosure_eq
@[simp] theorem zClosure_univ : zClosure (univ : Set X) = univ := zClosed_univ.zClosure_eq
theorem zClosure_union : zClosure (s ∪ t) = zClosure s ∪ zClosure t := closure_union
@[simp] theorem zClosure_nonempty : (zClosure s).Nonempty ↔ s.Nonempty := closure_nonempty_iff
theorem ZOpen.inter_zClosure (hs : ZOpen s) :
    s ∩ zClosure t ⊆ zClosure (s ∩ t) :=
  hs.isOpen.inter_closure
theorem isTopologicalBasis_zariski :
    IsTopologicalBasis (range fun f : coords X => {x | f.val x ≠ 0}) := by
  have h : univ ∈ range fun f : coords X => {x | f.val x ≠ 0} := by
    refine ⟨1, ?_⟩
    exact eq_univ_of_forall fun _ => (one_ne_zero : (1 : ℂ) ≠ 0)
  rw [← insert_eq_of_mem h]
  apply isTopologicalBasis_of_subbasis_of_inter rfl
  rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
  exact ⟨f * g, Set.ext fun _ => mul_ne_zero_iff⟩
theorem zOpen_coord_ne_zero (f : coords X) : ZOpen {x | f.val x ≠ 0} :=
  isTopologicalBasis_zariski.isOpen (mem_range_self f)
theorem zClosed_coord_eq_zero (f : coords X) : ZClosed {x | f.val x = 0} :=
  zOpen_compl_iff.mp (zOpen_coord_ne_zero f)
theorem Regular.zClosed_eq_zero {f : X → ℂ} (hf : Regular f) : ZClosed {x | f x = 0} :=
  zClosed_coord_eq_zero hf.coord
theorem Regular.zOpen_ne_zero {f : X → ℂ} (hf : Regular f) : ZOpen {x | f x ≠ 0} :=
  zOpen_coord_ne_zero hf.coord
theorem ZOpen.exists_coord (hs : ZOpen s) (hx : x ∈ s) :
    ∃ f : coords X, f.val x ≠ 0 ∧ {x | f.val x ≠ 0} ⊆ s := by
  obtain ⟨_, ⟨f, rfl⟩, h⟩ := isTopologicalBasis_zariski.exists_subset_of_mem_open hx hs
  exact ⟨f, h⟩
theorem ZClosed.exists_coord (hs : ZClosed s) (hx : x ∉ s) :
    ∃ f : coords X, (∀ y ∈ s, f.val y = 0) ∧ f.val x ≠ 0 := by
  obtain ⟨f, hx', h⟩ := hs.compl.exists_coord hx
  exact ⟨f, fun _ hy => of_not_not fun hy' => h hy' hy, hx'⟩
theorem mem_zClosure_iff :
    x ∈ zClosure s ↔ ∀ f : coords X, (∀ y ∈ s, f.val y = 0) → f.val x = 0 := by
  constructor
  · intro hx f hf
    exact zClosure_minimal (fun y hy => hf y hy) (zClosed_coord_eq_zero f) hx
  · intro h
    by_contra hx
    obtain ⟨f, hf, hf'⟩ := zClosed_zClosure.exists_coord hx
    exact hf' (h f fun y hy => hf y (subset_zClosure hy))
theorem ZClosed.mem_iff (hs : ZClosed s) :
    x ∈ s ↔ ∀ f : coords X, (∀ y ∈ s, f.val y = 0) → f.val x = 0 := by
  rw [← mem_zClosure_iff, hs.zClosure_eq]
theorem mem_zClosure_iff_regular :
    x ∈ zClosure s ↔
      ∀ f : X → ℂ, Regular f → (∀ y ∈ s, f y = 0) → f x = 0 :=
  mem_zClosure_iff.trans
    ⟨fun h _ hf => h hf.coord, fun h f => h f.val (regular_coord f)⟩
theorem ZInducing.mem_zClosure_iff_polynomial {ι : Type} {g : X → ι → ℂ}
    (hg : ZInducing g) :
    x ∈ zClosure s ↔ ∀ p : MvPolynomial ι ℂ,
      (∀ y ∈ s, MvPolynomial.eval (g y) p = 0) → MvPolynomial.eval (g x) p = 0 := by
  rw [mem_zClosure_iff_regular]
  refine ⟨fun h p => h _ (hg.regular.mv_eval p), fun h f hf hz => ?_⟩
  obtain ⟨p, hp⟩ := hg.regular_iff_polynomial.mp hf
  exact (hp x).symm.trans (h p fun y hy => (hp y).trans (hz y hy))
theorem Regular.continuous {f : X → Y} (hf : Regular f) : Continuous f := by
  apply isTopologicalBasis_zariski.continuous_iff.mpr
  rintro _ ⟨p, rfl⟩
  exact zOpen_coord_ne_zero (hf.pull p)
theorem ZInducing.isInducing {f : X → Y} (hf : ZInducing f) : IsInducing f := by
  refine ⟨le_antisymm (continuous_iff_le_induced.mp hf.regular.continuous)
    (le_generateFrom ?_)⟩
  rintro _ ⟨p, rfl⟩
  obtain ⟨q, rfl⟩ := hf.surjective_pull p
  exact ⟨_, zOpen_coord_ne_zero q, rfl⟩
theorem zariski_subtype {p : X → Prop} :
    zariski (Subtype p) = induced Subtype.val (zariski X) :=
  zInducing_subtype_val.isInducing.eq_induced
variable {u : Set Y}
theorem ZClosed.preimage {f : X → Y} (h : ZClosed u) (hf : Regular f) :
    ZClosed (f ⁻¹' u) :=
  h.isClosed.preimage hf.continuous
theorem ZOpen.preimage {f : X → Y} (h : ZOpen u) (hf : Regular f) :
    ZOpen (f ⁻¹' u) :=
  h.isOpen.preimage hf.continuous
theorem Regular.mapsTo_zClosure {f : X → Y} (hf : Regular f) (h : MapsTo f s u) :
    MapsTo f (zClosure s) (zClosure u) :=
  h.closure hf.continuous
theorem Regular.image_zClosure_subset {f : X → Y} (hf : Regular f) :
    f '' zClosure s ⊆ zClosure (f '' s) :=
  (hf.mapsTo_zClosure (mapsTo_image _ _)).image_subset
theorem Regular.zClosure_image_zClosure {f : X → Y} (hf : Regular f) :
    zClosure (f '' zClosure s) = zClosure (f '' s) :=
  Subset.antisymm (zClosure_minimal hf.image_zClosure_subset zClosed_zClosure)
    (zClosure_mono (image_mono subset_zClosure))
theorem ZInducing.zClosure_eq {f : X → Y} (hf : ZInducing f) :
    zClosure s = f ⁻¹' zClosure (f '' s) :=
  hf.isInducing.closure_eq_preimage_closure_image _
theorem ZInducing.zClosed_iff {f : X → Y} (hf : ZInducing f) :
    ZClosed s ↔ ∃ t, ZClosed t ∧ f ⁻¹' t = s :=
  hf.isInducing.isClosed_iff
theorem ZInducing.zOpen_iff {f : X → Y} (hf : ZInducing f) :
    ZOpen s ↔ ∃ t, ZOpen t ∧ f ⁻¹' t = s :=
  hf.isInducing.isOpen_iff
theorem ZClosed.image_val (hs : ZClosed s) {v : Set s} (hv : ZClosed v) :
    ZClosed (Subtype.val '' v) :=
  zInducing_subtype_val.isInducing.isClosedMap (by simpa using hs.isClosed) v hv
theorem zClosure_subtype {v : Set s} :
    zClosure v = Subtype.val ⁻¹' zClosure (Subtype.val '' v) :=
  zInducing_subtype_val.zClosure_eq
theorem zClosure_subtype_preimage (h : t ⊆ s) :
    zClosure ((Subtype.val : s → X) ⁻¹' t) = Subtype.val ⁻¹' zClosure t := by
  rw [zClosure_subtype, image_preimage_eq_of_subset (by simpa using h)]
theorem zClosure_eq_univ_subtype_iff {v : Set s} :
    zClosure v = univ ↔ s ⊆ zClosure (Subtype.val '' v) := by
  rw [zClosure_subtype, preimage_eq_univ_iff]
  simp
theorem Regular.injective_pull_iff {f : X → Y} (hf : Regular f) :
    Function.Injective hf.pull ↔ zClosure (range f) = univ := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro hi
    apply eq_univ_of_forall
    intro y
    apply mem_zClosure_iff.mpr
    intro p hp
    have h := hi p (Subtype.ext (funext fun x => hp _ (mem_range_self x)))
    rw [h]
    rfl
  · intro hd p hp
    refine Subtype.ext (funext fun y => ?_)
    refine mem_zClosure_iff.mp (show y ∈ zClosure (range f) by rw [hd]; trivial) p ?_
    rintro _ ⟨x, rfl⟩
    exact congrFun (congrArg Subtype.val hp) x
theorem ZClosed.prod (hs : ZClosed s) (hu : ZClosed u) : ZClosed (s ×ˢ u) :=
  (hs.preimage regular_fst).inter (hu.preimage regular_snd)
theorem ZOpen.prod (hs : ZOpen s) (hu : ZOpen u) : ZOpen (s ×ˢ u) :=
  (hs.preimage regular_fst).inter (hu.preimage regular_snd)
theorem zClosure_prod : zClosure (s ×ˢ u) = zClosure s ×ˢ zClosure u := by
  refine Subset.antisymm (zClosure_minimal (prod_mono subset_zClosure subset_zClosure)
    (zClosed_zClosure.prod zClosed_zClosure)) ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  refine zClosure_minimal ?_ (zClosed_zClosure.preimage
    (regular_id'.prodMk (regular_const (y := y)))) hx
  intro x' hx'
  exact ((regular_const (y := x')).prodMk regular_id').mapsTo_zClosure
    (u := s ×ˢ u) (fun _ hu => ⟨hx', hu⟩) hy
theorem ZOpen.image_fst {v : Set (X × Y)} (hv : ZOpen v) :
    ZOpen (Prod.fst '' v) := by
  have e : Prod.fst '' v = ⋃ y, (fun x => (x, y)) ⁻¹' v := by ext; simp
  rw [e]
  exact zOpen_iUnion fun _ => hv.preimage (regular_id'.prodMk regular_const)
theorem ZOpen.image_snd {v : Set (X × Y)} (hv : ZOpen v) :
    ZOpen (Prod.snd '' v) := by
  have e : Prod.snd '' v = ⋃ x, (fun y => (x, y)) ⁻¹' v := by ext; simp
  rw [e]
  exact zOpen_iUnion fun _ => hv.preimage (regular_const.prodMk regular_id')
theorem Regular.zClosed_eq [ZSeparated Y] {f g : X → Y}
    (hf : Regular f) (hg : Regular g) : ZClosed {x | f x = g x} := by
  have e : {x | f x = g x} =
      {x | ∀ p : coords Y, p.val (f x) - p.val (g x) = 0} :=
    Set.ext fun _ => ⟨fun h p => sub_eq_zero.mpr (congrArg p.val h),
      fun h => eq_of_coords fun p => sub_eq_zero.mp (h p)⟩
  rw [e]
  exact zClosed_setOf_forall fun p =>
    (((regular_coord p).comp hf).sub ((regular_coord p).comp hg)).zClosed_eq_zero
@[simp] theorem zClosed_singleton [ZSeparated X] : ZClosed ({x} : Set X) :=
  regular_id.zClosed_eq regular_const
public instance [ZSeparated X] : T1Space X :=
  ⟨fun _ => zClosed_singleton⟩
theorem zClosed_of_finite [ZSeparated X] (hs : s.Finite) : ZClosed s :=
  hs.isClosed
theorem Regular.eqOn_zClosure [ZSeparated Y] {f g : X → Y}
    (hf : Regular f) (hg : Regular g) (h : EqOn f g s) :
    EqOn f g (zClosure s) :=
  fun _ hx => zClosure_minimal (fun _ hy => h hy) (hf.zClosed_eq hg) hx
theorem Regular.ext_of_dense [ZSeparated Y] {f g : X → Y}
    (hf : Regular f) (hg : Regular g) (hd : zClosure s = univ) (h : EqOn f g s) :
    f = g :=
  funext fun _ => hf.eqOn_zClosure hg h (by rw [hd]; trivial)
theorem ZInducing.mem_zClosure_range_iff {f : X → Y}
    (hf : ZInducing f) {y : Y} :
    y ∈ zClosure (range f) ↔
      ∃ φ : coords X →ₐ[ℂ] ℂ, φ.comp hf.regular.pull = point y := by
  rw [mem_zClosure_iff]
  constructor
  · intro h
    refine ⟨_, AlgHom.liftOfSurjective_comp _ hf.surjective_pull _ ?_⟩
    intro p hp
    apply h p
    rintro _ ⟨x, rfl⟩
    exact congrFun (congrArg Subtype.val (show hf.regular.pull p = 0 from hp)) x
  · rintro ⟨φ, e⟩ p hp
    have h : hf.regular.pull p = 0 :=
      Subtype.ext (funext fun x => hp _ (mem_range_self x))
    change point y p = 0
    rw [← e, AlgHom.comp_apply, h, map_zero]
theorem ZInducing.zClosed_range [Affine X] [ZSeparated Y] {f : X → Y}
    (hf : ZInducing f) : ZClosed (range f) := by
  have e : zClosure (range f) = range f := by
    refine Subset.antisymm ?_ subset_zClosure
    intro y hy
    obtain ⟨φ, hφ⟩ := hf.mem_zClosure_range_iff.mp hy
    obtain ⟨x, rfl⟩ := point_surjective φ
    exact ⟨x, point_injective hφ⟩
  rw [← e]
  exact zClosed_zClosure
theorem ZInducing.zClosed_image [Affine X] [ZSeparated Y] {f : X → Y}
    (hf : ZInducing f) (hs : ZClosed s) : ZClosed (f '' s) :=
  hf.isInducing.isClosedMap hf.zClosed_range _ hs
theorem ZInducing.affine [Affine Y] {f : X → Y}
    (hf : ZInducing f) (hi : Function.Injective f) (hc : ZClosed (range f)) :
    Affine X := by
  have := hf.finiteType
  have := hf.regular.zSeparated hi
  apply affine_of_point_surjective
  intro φ
  obtain ⟨y, hy⟩ := point_surjective (φ.comp hf.regular.pull)
  have h := hf.mem_zClosure_range_iff.mpr ⟨φ, hy.symm⟩
  rw [hc.zClosure_eq] at h
  obtain ⟨x, rfl⟩ := h
  exact ⟨x, (AlgHom.cancel_right hf.surjective_pull).mp hy⟩
theorem ZClosed.affine [Affine X] (h : ZClosed s) : Affine s :=
  zInducing_subtype_val.affine Subtype.val_injective (by simpa using h)
theorem zClosed_of_affine [ZSeparated X] (s : Set X) [Affine s] : ZClosed s := by
  simpa using (zInducing_subtype_val (p := fun x => x ∈ s)).zClosed_range
theorem affine_iff_zClosed [Affine X] : Affine s ↔ ZClosed s :=
  ⟨fun _ => zClosed_of_affine s, ZClosed.affine⟩
public instance [Affine X] (s : Set X) : Affine (zClosure s) :=
  zClosed_zClosure.affine
public instance [Affine X] : Affine (univ : Set X) :=
  zClosed_univ.affine
theorem affine_iff_exists_closed_embedding :
    Affine X ↔ ∃ (n : ℕ) (f : X → Fin n → ℂ),
      ZInducing f ∧ Function.Injective f ∧ ZClosed (range f) := by
  constructor
  · intro _
    obtain ⟨n, f, hf⟩ := exists_zInducing_fin X
    exact ⟨n, f, hf, hf.injective, hf.zClosed_range⟩
  · rintro ⟨_, _, hf, hi, hc⟩
    exact hf.affine hi hc
public instance [Monoid X] [RegularMul X] [Affine X] : Affine Xˣ := by
  apply zInducing_units.affine
  · exact fun _ _ h => Units.ext (congrArg Prod.fst h)
  · have e : range (fun x : Xˣ => ((x : X), (↑(x⁻¹) : X))) =
        {p | p.1 * p.2 = 1} ∩ {p | p.2 * p.1 = 1} := by
      ext p
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x.val_inv, x.inv_val⟩
      · exact fun h => ⟨⟨p.1, p.2, h.1, h.2⟩, rfl⟩
    rw [e]
    exact (regular_mul.zClosed_eq regular_const).inter
      ((regular_snd.mul regular_fst).zClosed_eq regular_const)
public def ZInducing.coordsEquiv {f : X → Y} (hf : ZInducing f) (hd : zClosure (range f) = univ) :
    coords Y ≃ₐ[ℂ] coords X :=
  AlgEquiv.ofBijective hf.regular.pull ⟨hf.regular.injective_pull_iff.mpr hd, hf.surjective_pull⟩
theorem ZInducing.exists_extension {Z : Type} [Preaffine Z] [Affine Z]
    {f : X → Y} (hf : ZInducing f) (hd : zClosure (range f) = univ)
    {g : X → Z} (hg : Regular g) :
    ∃ h : Y → Z, Regular h ∧ h ∘ f = g := by
  let e := hf.coordsEquiv hd
  obtain ⟨h, hh, he⟩ := exists_regular_pull (e.symm.toAlgHom.comp hg.pull)
  refine ⟨h, hh, (hh.comp hf.regular).ext_of_pull hg ?_⟩
  rw [Regular.pull_comp hh hf.regular, he]
  exact AlgHom.ext fun _ => e.apply_symm_apply _
theorem zClosure_range_inclusion (h : s ⊆ t) :
    zClosure (range (inclusion h)) = Subtype.val ⁻¹' zClosure s := by
  rw [range_inclusion]
  exact zClosure_subtype_preimage h
theorem zClosure_range_inclusion_eq_univ (h : s ⊆ t) (h' : t ⊆ zClosure s) :
    zClosure (range (inclusion h)) = univ := by
  rw [zClosure_range_inclusion]
  exact eq_univ_of_forall fun x => h' x.prop
public def coordsZClosureEquiv (s : Set X) : coords (zClosure s) ≃ₐ[ℂ] coords s :=
  (zInducing_inclusion subset_zClosure).coordsEquiv
    (zClosure_range_inclusion_eq_univ _ (Subset.refl _))
@[simp] theorem coordsZClosureEquiv_apply (f : coords (zClosure s)) (x : s) :
    (coordsZClosureEquiv s f).val x = f.val (inclusion subset_zClosure x) := rfl
theorem Regular.exists_extension_zClosure [Affine Y] {f : s → Y} (hf : Regular f) :
    ∃ g : zClosure s → Y, Regular g ∧ g ∘ inclusion subset_zClosure = f :=
  (zInducing_inclusion subset_zClosure).exists_extension
    (zClosure_range_inclusion_eq_univ _ (Subset.refl _)) hf
variable [HasSigma X]
variable {K L : Type} [Field K] [Field L] [Algebra K ℂ] [Algebra L ℂ]
theorem zClosed_zClosureOver : ZClosed (zClosureOver K s) := zClosed_zClosure
public instance [Affine X] (K : Type) [Field K] [Algebra K ℂ] (s : Set X) :
    Affine (zClosureOver K s) :=
  zClosed_zClosureOver.affine
theorem twist_mem_zClosureOver {σ : GalC} (h : Fixes σ K) (hx : x ∈ s) :
    twist σ x ∈ zClosureOver K s :=
  subset_zClosure (mem_iUnion₂.mpr ⟨σ, h, x, hx, rfl⟩)
theorem subset_zClosureOver : s ⊆ zClosureOver K s := by
  intro x hx
  simpa only [twist_refl] using twist_mem_zClosureOver (Fixes.refl K) hx
theorem zClosure_subset_zClosureOver : zClosure s ⊆ zClosureOver K s :=
  zClosure_minimal subset_zClosureOver zClosed_zClosureOver
theorem zClosureOver_minimal (h : s ⊆ t) (hc : ZClosed t) (hd : DefinedOver K t) :
    zClosureOver K s ⊆ t :=
  zClosure_minimal (iUnion₂_subset fun σ hσ => image_subset_iff.mpr fun _ hx =>
    hd σ hσ (h hx)) hc
theorem zClosureOver_mono (h : s ⊆ t) : zClosureOver K s ⊆ zClosureOver K t :=
  zClosure_mono (iUnion_mono fun _ => iUnion_mono fun _ => image_mono h)
theorem DefinedOver.zClosureOver_eq (hs : DefinedOver K s) :
    zClosureOver K s = zClosure s :=
  Subset.antisymm (zClosure_mono (iUnion₂_subset fun σ hσ => (hs σ hσ).image_subset))
    zClosure_subset_zClosureOver
theorem ZClosed.zClosureOver_eq (hs : ZClosed s) (hd : DefinedOver K s) :
    zClosureOver K s = s :=
  hd.zClosureOver_eq.trans hs.zClosure_eq
@[simp] theorem zClosureOver_complex : zClosureOver ℂ s = zClosure s :=
  (definedOver_complex s).zClosureOver_eq
@[simp] theorem zClosureOver_univ : zClosureOver K (univ : Set X) = univ :=
  zClosed_univ.zClosureOver_eq definedOver_univ
@[simp] theorem zClosureOver_empty : zClosureOver K (∅ : Set X) = ∅ :=
  zClosed_empty.zClosureOver_eq definedOver_empty
@[simp] theorem zClosure_zClosureOver : zClosure (zClosureOver K s) = zClosureOver K s :=
  zClosed_zClosureOver.zClosure_eq
theorem zClosureOver_anti_of_fixes (h : ∀ σ : GalC, Fixes σ L → Fixes σ K) :
    zClosureOver L s ⊆ zClosureOver K s :=
  zClosure_mono (iUnion_mono fun σ => iUnion_subset fun hσ => subset_iUnion
    (fun _ => twist σ '' s) (h σ hσ))
theorem zClosureOver_anti_range
    (h : range (algebraMap K ℂ) ⊆ range (algebraMap L ℂ)) :
    zClosureOver L s ⊆ zClosureOver K s :=
  zClosureOver_anti_of_fixes fun _ hσ => hσ.of_range_subset h
theorem zClosureOver_anti [Algebra K L] [IsScalarTower K L ℂ] :
    zClosureOver L s ⊆ zClosureOver K s :=
  zClosureOver_anti_of_fixes fun _ hσ => hσ.of_tower K
theorem Regular.mapsTo_zClosureOver [HasSigma Y] {f : X → Y}
    (hf : Regular f) (he : EquivariantOver K f) (h : MapsTo f s u) :
    MapsTo f (zClosureOver K s) (zClosureOver K u) := by
  apply hf.mapsTo_zClosure
  intro x hx
  obtain ⟨σ, hσ, y, hy, rfl⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨σ, hσ, _, h hy, he σ hσ y⟩
theorem Regular.mapsTo_zClosureOver_on [HasSigma Y] {v : Set t} {f : t → Y}
    (hf : Regular f) (he : RationalOn K f) (ht : DefinedOver K t)
    (h : MapsTo f v u) :
    MapsTo f (Subtype.val ⁻¹' zClosureOver K (Subtype.val '' v)) (zClosureOver K u) := by
  let w := ⋃ σ : GalC, ⋃ (_ : Fixes σ K), twist σ '' (Subtype.val '' v)
  have hw : w ⊆ t := by
    intro x hx
    obtain ⟨σ, hσ, _, ⟨y, -, rfl⟩, rfl⟩ := mem_iUnion₂.mp hx
    exact ht σ hσ y.prop
  change MapsTo f (Subtype.val ⁻¹' zClosure w) _
  rw [← zClosure_subtype_preimage hw]
  apply hf.mapsTo_zClosure
  intro x hx
  obtain ⟨σ, hσ, _, ⟨y, hy, rfl⟩, e⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨σ, hσ, _, h hy, he.twist_eq hσ e⟩
variable [RationalFrame X]
theorem zariski_continuous_twist (σ : GalC) : Continuous (twist σ : X → X) := by
  apply isTopologicalBasis_zariski.continuous_iff.mpr
  rintro _ ⟨p, rfl⟩
  have e : twist σ ⁻¹' {x | p.val x ≠ 0} =
      {x | σ.symm (p.val (twist σ x)) ≠ 0} := by ext; simp
  rw [e]
  exact ((regular_coord p).conjugate_scalar σ.symm).zOpen_ne_zero
public def zariskiTwist (σ : GalC) : X ≃ₜ X where
  toEquiv := twistEquiv σ
  continuous_toFun := zariski_continuous_twist σ
  continuous_invFun := zariski_continuous_twist σ.symm
@[simp] theorem zariskiTwist_apply (σ : GalC) (x : X) : zariskiTwist σ x = twist σ x := rfl
theorem ZClosed.image_twist (hs : ZClosed s) (σ : GalC) : ZClosed (twist σ '' s) :=
  (zariskiTwist σ).isClosedMap s hs
theorem image_twist_zClosure (σ : GalC) : twist σ '' zClosure s = zClosure (twist σ '' s) :=
  (zariskiTwist σ).image_closure s
theorem DefinedOver.zClosure (hs : DefinedOver K s) : DefinedOver K (zClosure s) :=
  fun σ h => (hs σ h).closure (zariski_continuous_twist _)
theorem definedOver_zClosureOver : DefinedOver K (zClosureOver K s) := by
  apply DefinedOver.zClosure
  intro σ hσ x hx
  obtain ⟨τ, hτ, y, hy, rfl⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨_, hτ.trans hσ, y, hy, twist_trans _ _ _⟩
@[simp] theorem zClosureOver_zClosureOver :
    zClosureOver K (zClosureOver K s) = zClosureOver K s :=
  zClosed_zClosureOver.zClosureOver_eq definedOver_zClosureOver
@[simp] theorem zClosureOver_zClosure : zClosureOver K (zClosure s) = zClosureOver K s :=
  Subset.antisymm
    (zClosureOver_minimal zClosure_subset_zClosureOver zClosed_zClosureOver
      definedOver_zClosureOver)
    (zClosureOver_mono subset_zClosure)
theorem zClosureOver_singleton_eq_of_twist {σ : GalC} (h : Fixes σ K) :
    zClosureOver K {twist σ x} = zClosureOver K {x} := by
  apply Subset.antisymm <;>
    apply zClosureOver_minimal _ zClosed_zClosureOver definedOver_zClosureOver <;>
    apply singleton_subset_iff.mpr
  · exact twist_mem_zClosureOver h (mem_singleton _)
  · simpa only [twist_symm_twist] using twist_mem_zClosureOver h.symm (mem_singleton (twist σ x))
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.Group.Coordinates ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix MvPolynomial
variable {n : Type} [DecidableEq n] [Fintype n]
theorem regular_glEntries : Regular (glEntries (R := ℂ) (n := n)) := by
  apply regular_pi
  rintro ⟨(_|_), i, j⟩
  · change Regular (fun x : GL n ℂ => x.val i j)
    exact (regular_apply j).comp ((regular_apply i).comp (regular_units_val (Y := Matrix n n ℂ)))
  · change Regular (fun x : GL n ℂ => (x⁻¹).val i j)
    exact (regular_apply j).comp ((regular_apply i).comp (regular_units_inv (Y := Matrix n n ℂ)))
theorem zInducing_glEntries : ZInducing (glEntries (R := ℂ) (n := n)) := by
  let read (x : Bool × n × n → ℂ) (b : Bool) := Matrix.of fun i j => x (b,i,j)
  have hr (b : Bool) : Regular (fun x => read x b) := by
    unfold read
    exact regular_pi fun i => regular_pi fun j => regular_apply (b, i, j)
  exact zInducing_units.of_factors regular_glEntries ((hr false).prodMk (hr true)) (fun _ => rfl)
theorem twist_glEntries (σ : GalC) (x : GL n ℂ) :
    twist σ (glEntries x) = glEntries (twist σ x) := by
  rw [twist_gl_eq_map, glEntries_map]
  rfl
theorem equivariantOver_glEntries {K : Type} [Field K] [Algebra K ℂ] :
    EquivariantOver K (glEntries (R := ℂ) (n := n)) :=
  fun σ _ x => twist_glEntries σ x
theorem regular_GL_iff {f : GL n ℂ → ℂ} :
    Regular f ↔ ∃ p : MvPolynomial (Bool × n × n) ℂ,
      ∀ x, aeval (glEntries x) p = f x :=
  zInducing_glEntries.regular_iff_polynomial
theorem regular_GL_on_iff {s : Set (GL n ℂ)} {f : s → ℂ} :
    Regular f ↔ ∃ p : MvPolynomial (Bool × n × n) ℂ,
      ∀ x : s, aeval (glEntries x.val) p = f x :=
  (zInducing_glEntries.restrict s).regular_iff_polynomial
theorem Regular.exists_coeff {f : GL n ℂ → ℂ} (hf : Regular f) :
    ∃ (e : TensorExpr) (u v : e.idx n → ℂ),
      ∀ g, f g = v ⬝ᵥ ((e.eval g).val *ᵥ u) := by
  obtain ⟨p, hp⟩ := regular_GL_iff.mp hf
  obtain ⟨e, u, v, h⟩ := exists_coeff_poly.{0,0} p
  exact ⟨e, u, v, fun g => (hp g).symm.trans (h ℂ g)⟩
theorem Regular.exists_coeff_on {s : Set (GL n ℂ)} {f : s → ℂ} (hf : Regular f) :
    ∃ (e : TensorExpr) (u v : e.idx n → ℂ),
      ∀ g : s, f g = v ⬝ᵥ ((e.eval g.val).val *ᵥ u) := by
  obtain ⟨p, hp⟩ := regular_GL_on_iff.mp hf
  obtain ⟨e, u, v, h⟩ := exists_coeff_poly.{0,0} p
  exact ⟨e, u, v, fun g => (hp g).symm.trans (h ℂ g.val)⟩
variable {ι : Type*} [Finite ι]
lemma exists_coeff_poly_family {K : Type} [CommRing K] [Algebra K ℂ]
    (p : ι → MvPolynomial (Bool × n × n) K) :
    ∃ (e : TensorExpr) (u : e.idx n → K) (v : ι → e.idx n → K),
      ∀ i (g : GL n ℂ), aeval (glEntries g) (p i) =
        (algebraMap K ℂ ∘ v i) ⬝ᵥ ((e.eval g).val *ᵥ (algebraMap K ℂ ∘ u)) := by
  obtain ⟨d, hd⟩ := (Set.finite_range fun i => (p i).totalDegree).bddAbove
  obtain ⟨e, u, h⟩ := exists_coeff_polys.{0,0} n d
  choose v hv using fun i => h K (p i) (hd ⟨i, rfl⟩)
  refine ⟨e, fun j => (u j : K), v, fun i g => ?_⟩
  rw [hv i ℂ g, show algebraMap K ℂ ∘ (fun i => (u i : K)) = (fun i => (u i : ℂ)) from
    funext fun _ => _root_.map_intCast _ _]
lemma exists_coeff_on_family {s : Set (GL n ℂ)} {f : ι → s → ℂ} (hf : ∀ i, Regular (f i)) :
    ∃ (e : TensorExpr) (u : e.idx n → ℂ) (v : ι → e.idx n → ℂ),
      ∀ i (g : s), f i g = v i ⬝ᵥ ((e.eval g.val).val *ᵥ u) := by
  choose p hp using fun i => regular_GL_on_iff.mp (hf i)
  obtain ⟨e, u, v, h⟩ := exists_coeff_poly_family p
  exact ⟨e, u, v, fun i g => (hp i g).symm.trans (h i g.val)⟩
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Lens.Basic ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential
open Groups Matrix
open scoped Kronecker
variable {m n R S : Type} [CommRing R] [CommRing S]
namespace Lens
public structure Pair (m R : Type) where
  N : Matrix m m R
  d : R
theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.ext {m R : Type} {x y : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair m R} : Eq.{1} x.N y.N → Eq.{1} x.d y.d → Eq.{1} x y := by cases x; cases y; intros; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.ext_iff {m R : Type} {x y : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair m R} : Eq.{1} x y ↔ Eq.{1} x.N y.N ∧ Eq.{1} x.d y.d := by cases x; cases y; simp
namespace Pair
public def map (f : R →+* S) (P : Pair m R) : Pair m S := ⟨P.N.map f, f P.d⟩
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.map_N : ∀ {m R S : Type} [inst : CommRing.{0} R] [inst_1 : CommRing.{0} S] (f : RingHom.{0, 0} R S) (P : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair m R), Eq.{1} (OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.map f P).N (Matrix.map.{0, 0, 0, 0} P.N ⇑f) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.map_d : ∀ {m R S : Type} [inst : CommRing.{0} R] [inst_1 : CommRing.{0} S] (f : RingHom.{0, 0} R S) (P : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair m R), Eq.{1} (OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.map f P).d (f P.d) := by intros; rfl
public def sum (P : Pair m R) (Q : Pair n R) : Pair (m ⊕ n) R :=
  ⟨fromBlocks (Q.d • P.N) 0 0 (P.d • Q.N), P.d * Q.d⟩
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.sum_N : ∀ {m n R : Type} [inst : CommRing.{0} R] (P : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair m R) (Q : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair n R), Eq.{1} (P.sum Q).N (Matrix.fromBlocks.{0, 0, 0, 0, 0} (HSMul.hSMul.{0, 0, 0} Q.d P.N) 0 0 (HSMul.hSMul.{0, 0, 0} P.d Q.N)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.sum_d : ∀ {m n R : Type} [inst : CommRing.{0} R] (P : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair m R) (Q : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair n R), Eq.{1} (P.sum Q).d (HMul.hMul.{0, 0, 0} P.d Q.d) := by intros; rfl
public def tens (P : Pair m R) (Q : Pair n R) : Pair (m × n) R :=
  ⟨P.N ⊗ₖ Q.N, P.d * Q.d⟩
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.tens_d : ∀ {m n R : Type} [inst : CommRing.{0} R] (P : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair m R) (Q : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair n R), Eq.{1} (P.tens Q).d (HMul.hMul.{0, 0, 0} P.d Q.d) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.tens_N : ∀ {m n R : Type} [inst : CommRing.{0} R] (P : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair m R) (Q : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair n R), Eq.{1} (P.tens Q).N (Matrix.kroneckerMap.{0, 0, 0, 0, 0, 0, 0} (fun x1 x2 => HMul.hMul.{0, 0, 0} x1 x2) P.N Q.N) := by intros; rfl
public def image [Fintype m] (P : Pair m R) (f : Matrix n m R) (s : Matrix m n R) (b : R) :
    Pair n R :=
  ⟨f * P.N * s, b * P.d⟩
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.image_N : ∀ {m n R : Type} [inst : CommRing.{0} R] [inst_1 : Fintype.{0} m] (P : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair m R) (f : Matrix.{0, 0, 0} n m R) (s : Matrix.{0, 0, 0} m n R) (b : R), Eq.{1} (P.image f s b).N (HMul.hMul.{0, 0, 0} (HMul.hMul.{0, 0, 0} f P.N) s) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.image_d : ∀ {m n R : Type} [inst : CommRing.{0} R] [inst_1 : Fintype.{0} m] (P : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair m R) (f : Matrix.{0, 0, 0} n m R) (s : Matrix.{0, 0, 0} m n R) (b : R), Eq.{1} (P.image f s b).d (HMul.hMul.{0, 0, 0} b P.d) := by intros; rfl
@[simp]
lemma map_sum (f : R →+* S) (P : Pair m R) (Q : Pair n R) :
    (P.sum Q).map f = (P.map f).sum (Q.map f) := by
  refine Pair.ext ?_ (_root_.map_mul f _ _)
  ext (i|i) (j|j) <;> first | exact _root_.map_mul f _ _ | exact _root_.map_zero f
@[simp]
lemma map_tens (f : R →+* S) (P : Pair m R) (Q : Pair n R) :
    (P.tens Q).map f = (P.map f).tens (Q.map f) := by
  refine Pair.ext ?_ (_root_.map_mul f _ _); ext; exact _root_.map_mul f _ _
@[simp]
lemma map_image [Fintype m] (g : R →+* S) (P : Pair m R)
    (f : Matrix n m R) (s : Matrix m n R) (b : R) :
    (P.image f s b).map g = (P.map g).image (f.map g) (s.map g) (g b) := by
  refine Pair.ext ?_ (_root_.map_mul g _ _)
  simp only [map_N, image_N, Matrix.map_mul]
variable [DecidableEq m] [DecidableEq n]
public def pure : Pair m R := ⟨1, 1⟩
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.pure_N {m R : Type} [CommRing R] [DecidableEq m] : (OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.pure (m := m) (R := R)).N = 1 := rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.pure_d {m R : Type} [CommRing R] [DecidableEq m] : (OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.pure (m := m) (R := R)).d = 1 := rfl
@[simp]
lemma map_pure (f : R →+* S) :
    (pure (m := m)).map f = pure :=
  Pair.ext (Matrix.map_one _ (_root_.map_zero f) (_root_.map_one f)) (_root_.map_one f)
@[simp]
lemma sum_pure : (pure (m := m) (R := R)).sum (pure (m := n)) = pure := by
  apply Pair.ext <;> simp [fromBlocks_one]
@[simp]
lemma tens_pure : (pure (m := m) (R := R)).tens (pure (m := n)) = pure := by
  apply Pair.ext <;> simp
variable [Fintype m] [Fintype n]
public def dual (P : Pair m R) : Pair m R :=
  ⟨P.d • P.N.adjugateᵀ, P.N.det⟩
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.dual_d : ∀ {m R : Type} [inst : CommRing.{0} R] [inst_1 : DecidableEq.{1} m] [inst_2 : Fintype.{0} m] (P : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair m R), Eq.{1} P.dual.d (Matrix.det.{0, 0} P.N) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Exponential.Lens.Pair.dual_N : ∀ {m R : Type} [inst : CommRing.{0} R] [inst_1 : DecidableEq.{1} m] [inst_2 : Fintype.{0} m] (P : OAI.NumberTheory.Transcendence.Exponential.Lens.Pair m R), Eq.{1} P.dual.N (HSMul.hSMul.{0, 0, 0} P.d (Matrix.transpose.{0, 0, 0} (Matrix.adjugate.{0, 0} P.N))) := by intros; rfl
@[simp]
lemma dual_pure : (pure (m := m) (R := R)).dual = pure := by
  apply Pair.ext <;> simp
@[simp]
lemma map_dual (f : R →+* S) (P : Pair m R) : P.dual.map f = (P.map f).dual := by
  refine Pair.ext ?_ (f.map_det _)
  simp only [map_N, dual_N, map_d]
  rw [Matrix.map_smul' _ _ _ (_root_.map_mul f)]
  exact congrArg (fun x => f P.d • xᵀ) (f.map_adjugate _)
end Pair
variable [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
public structure Along (g : GL m R) (c : R) (P P' : Pair m R) : Prop where
  N : P'.N = c • (g.val * P.N)
  d : P'.d = c * P.d
variable {P P' : Pair m R} {Q Q' : Pair n R}
variable {g : GL m R} {h : GL n R} {c c' : R}
lemma Along.rfl : Along 1 1 P P := ⟨by simp, by simp⟩
lemma Along.comp {P'' : Pair m R} {g' : GL m R}
    (a : Along g' c' P' P'') (b : Along g c P P') :
    Along (g' * g) (c' * c) P P'' where
  N := by rw [a.N, b.N, mul_smul_comm, Units.val_mul, mul_assoc, mul_smul]
  d := by rw [a.d, b.d, mul_assoc]
lemma Along.map (a : Along g c P P') (f : R →+* S) :
    Along (GeneralLinearGroup.map f g) (f c) (P.map f) (P'.map f) where
  N := by
    rw [Pair.map_N, a.N, Matrix.map_smul' _ _ _ (_root_.map_mul f), Matrix.map_mul]
    rfl
  d := by rw [Pair.map_d, a.d, _root_.map_mul]; rfl
lemma Along.of_map (f : R →+* S) (hf : Function.Injective f)
    (a : Along (GeneralLinearGroup.map f g) (f c) (P.map f) (P'.map f)) : Along g c P P' where
  N := by
    apply Matrix.map_injective hf
    dsimp only
    rw [Matrix.map_smul' _ _ _ (_root_.map_mul f), Matrix.map_mul]
    exact a.N
  d := hf (a.d.trans (_root_.map_mul f _ _).symm)
lemma Along.sum (a : Along g c P P') (b : Along h c' Q Q') :
    Along (glSum (g, h)) (c * c') (P.sum Q) (P'.sum Q') where
  N := by
    simp only [Pair.sum_N, a.N, b.N, a.d, b.d, glSum_val, fromBlocks_multiply, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add, fromBlocks_smul, smul_zero, mul_smul_comm, smul_smul]
    rw [mul_comm (c' * _) c, ← mul_assoc, mul_right_comm c P.d]
  d := by rw [Pair.sum_d, a.d, b.d, Pair.sum_d, mul_mul_mul_comm]
lemma Along.tens (a : Along g c P P') (b : Along h c' Q Q') :
    Along (glTens (g, h)) (c * c') (P.tens Q) (P'.tens Q') where
  N := by
    rw [Pair.tens_N, Pair.tens_N, a.N, b.N, glTens_val, ← mul_kronecker_mul,
        smul_kronecker, kronecker_smul, mul_smul]
  d := by rw [Pair.tens_d, a.d, b.d, Pair.tens_d, mul_mul_mul_comm]
lemma Along.image (a : Along g c P P') {f f' : Matrix n m R} (s : Matrix m n R) (b : R)
    (hf : f' * g.val = h.val * f) :
    Along h c (P.image f s b) (P'.image f' s b) where
  N := by
    rw [Pair.image_N, Pair.image_N, a.N, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.mul_assoc, hf, Matrix.mul_assoc h.val, Matrix.mul_assoc]
  d := by rw [Pair.image_d, Pair.image_d, a.d, mul_left_comm]
lemma Along.dual (a : Along g c P P') :
    Along (glDual g) (c • g.val).det P.dual P'.dual where
  N := by
    have : c • (c • g.val).adjugate = (c • g.val).det • (g⁻¹).val := by
      apply g.isUnit.mul_left_cancel
      rw [Matrix.mul_smul, ← Matrix.smul_mul, mul_adjugate, Matrix.mul_smul, Units.mul_inv]
    rw [Pair.dual_N, Pair.dual_N, a.d, a.N, ← Matrix.smul_mul,
      adjugate_mul_distrib, transpose_mul, mul_comm c P.d, mul_smul, ← Matrix.smul_mul,
      ← transpose_smul, this, transpose_smul, Matrix.smul_mul, smul_comm, Matrix.mul_smul]
    rfl
  d := by rw [Pair.dual_d, Pair.dual_d, a.N, ← Matrix.smul_mul, det_mul]
public structure Focused (P : Pair m R) : Prop where
  N : P.N = P.d • (1 : Matrix m m R)
  d : P.d ≠ 0
omit [Fintype m] in
lemma Focused.map (a : Focused P) (f : R →+* S) (hf : f P.d ≠ 0) : Focused (P.map f) where
  N := by
    rw [Pair.map_N, a.N, Matrix.map_smul' _ _ _ (_root_.map_mul f),
        Matrix.map_one _ (_root_.map_zero f) (_root_.map_one f)]
    rfl
  d := hf
lemma focused_iff : Focused P ↔ ∃ c : R, c ≠ 0 ∧ Along 1 c .pure P := by
  constructor
  · exact fun a => ⟨_, a.d, by simpa using a.N, by simp⟩
  rintro ⟨c, hc, a⟩
  have : P.d = c := by simpa using a.d
  subst c
  exact ⟨by simpa using a.N, hc⟩
variable [NoZeroDivisors R]
lemma Focused.sum (a : Focused P) (b : Focused Q) : Focused (P.sum Q) := by
  rw [focused_iff] at *
  obtain ⟨c, hc, a⟩ := a
  obtain ⟨c', hc', b⟩ := b
  have h : glSum ((1 : GL m R), (1 : GL n R)) = 1 := _root_.map_one glSum
  exact ⟨_, mul_ne_zero hc hc', by simpa only [h, Pair.sum_pure] using a.sum b⟩
lemma Focused.tens (a : Focused P) (b : Focused Q) : Focused (P.tens Q) := by
  rw [focused_iff] at *
  obtain ⟨c, hc, a⟩ := a
  obtain ⟨c', hc', b⟩ := b
  have h : glTens ((1 : GL m R), (1 : GL n R)) = 1 := _root_.map_one glTens
  exact ⟨_, mul_ne_zero hc hc', by simpa only [h, Pair.tens_pure] using a.tens b⟩
omit [Fintype n] in
lemma Focused.image (a : Focused P) {f : Matrix n m R} {s : Matrix m n R} {b : R}
    (hb : b ≠ 0) (hf : f * s = b • (1 : Matrix n n R)) :
    Focused (P.image f s b) where
  N := by
    rw [Pair.image_N, Pair.image_d, a.N, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      hf, smul_smul, mul_comm]
  d := mul_ne_zero hb a.d
variable [Nontrivial R]
lemma det_smul_ne_zero (g : GL m R) (hc : c ≠ 0) : (c • g.val).det ≠ 0 := by
  rw [det_smul]
  exact mul_ne_zero (pow_ne_zero _ hc) ((isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
lemma Focused.dual (a : Focused P) : Focused P.dual := by
  rw [focused_iff] at *
  obtain ⟨c, hc, a⟩ := a
  exact ⟨_, det_smul_ne_zero (1 : GL m R) hc, by simpa using a.dual⟩
end Lens
namespace Lens
open MvPolynomial
variable {u v : Type} {K : IntermediateField ℚ ℂ} {I : Type*}
public def beval (x : u → R) : MvPolynomial u ℤ →+* R := eval₂Hom (Int.castRingHom _) x
public def reval (K : IntermediateField ℚ ℂ) (x : u → ℂ) :
    MvPolynomial u K →+* ℂ := eval₂Hom (algebraMap K ℂ) x
lemma Pair.map_beval (P : Pair m (MvPolynomial u ℤ)) (f : R →+* S) (x : u → R) :
    (P.map (beval x)).map f = P.map (beval (f ∘ x)) := by
  change P.map (f.comp (beval x)) = _
  congr 1
  ext <;> simp [beval]
variable [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
variable [DecidableEq u] [Fintype u] [DecidableEq v] [Fintype v]
public structure LensAt (Y : RSys K I u) (A : RSys K I m) (a : u → ℤ) where
  B : Pair m (MvPolynomial u ℤ)
  R : Pair m (MvPolynomial u K)
  focus : Focused (B.map (beval a))
  alongP : ∃ c : ℂ, c ≠ 0 ∧ ∀ x, Along A.P c (B.map (beval x))
    (R.map (reval K (Y.P.val *ᵥ x)))
  alongT (i : I) : ∃ c : ℂ, c ≠ 0 ∧ ∀ x, Along (A.T i) c (B.map (beval x))
    (B.map (beval ((Y.T i).val *ᵥ x)))
variable {Y : RSys K I u} {A : RSys K I m} {A' : RSys K I n} {a : u → ℤ}
namespace LensAt
public def unit (Y : RSys K I u) (a : u → ℤ) : LensAt Y (RSys.unit K I) a where
  B := .pure
  R := .pure
  focus := by rw [Pair.map_pure, focused_iff]; exact ⟨_, one_ne_zero, .rfl⟩
  alongP := ⟨_, one_ne_zero, fun _ => by simp only [Pair.map_pure]; exact .rfl⟩
  alongT _ := ⟨_, one_ne_zero, fun _ => by simp only [Pair.map_pure]; exact .rfl⟩
public def sum (L : LensAt Y A a) (L' : LensAt Y A' a) : LensAt Y (A.sum A') a where
  B := L.B.sum L'.B
  R := L.R.sum L'.R
  focus := by rw [Pair.map_sum]; exact L.focus.sum L'.focus
  alongP := by
    obtain ⟨c, hc, h⟩ := L.alongP
    obtain ⟨c', hc', h'⟩ := L'.alongP
    simp only [Pair.map_sum]
    exact ⟨_, mul_ne_zero hc hc', fun x => (h x).sum (h' x)⟩
  alongT i := by
    obtain ⟨c, hc, h⟩ := L.alongT i
    obtain ⟨c', hc', h'⟩ := L'.alongT i
    simp only [Pair.map_sum]
    exact ⟨_, mul_ne_zero hc hc', fun x => (h x).sum (h' x)⟩
public def tens (L : LensAt Y A a) (L' : LensAt Y A' a) : LensAt Y (A.tens A') a where
  B := L.B.tens L'.B
  R := L.R.tens L'.R
  focus := by rw [Pair.map_tens]; exact L.focus.tens L'.focus
  alongP := by
    obtain ⟨c, hc, h⟩ := L.alongP
    obtain ⟨c', hc', h'⟩ := L'.alongP
    simp only [Pair.map_tens]
    exact ⟨_, mul_ne_zero hc hc', fun x => (h x).tens (h' x)⟩
  alongT i := by
    obtain ⟨c, hc, h⟩ := L.alongT i
    obtain ⟨c', hc', h'⟩ := L'.alongT i
    simp only [Pair.map_tens]
    exact ⟨_, mul_ne_zero hc hc', fun x => (h x).tens (h' x)⟩
public def dual (L : LensAt Y A a) : LensAt Y A.dual a where
  B := L.B.dual
  R := L.R.dual
  focus := by rw [Pair.map_dual]; exact L.focus.dual
  alongP := by
    obtain ⟨c, hc, h⟩ := L.alongP
    simp only [Pair.map_dual]
    exact ⟨_, det_smul_ne_zero A.P hc, fun x => (h x).dual⟩
  alongT i := by
    obtain ⟨c, hc, h⟩ := L.alongT i
    simp only [Pair.map_dual]
    exact ⟨_, det_smul_ne_zero (A.T i) hc, fun x => (h x).dual⟩
omit [DecidableEq m] [Fintype m] [DecidableEq u] [Fintype u] [DecidableEq v] [Fintype v] in
private lemma map_rename {T S : Type} [CommRing T] [CommRing S]
    (P : Pair m (MvPolynomial u T)) (f : u → v) (g : T →+* S) (x : v → S) :
    (P.map (rename f).toRingHom).map (eval₂Hom g x) =
      P.map (eval₂Hom g (x ∘ f)) := by
  change P.map ((eval₂Hom g x).comp (rename f).toRingHom) = _
  congr 1
  ext <;> simp
public def enlarge (L : LensAt Y A a) (Z : RSys K I v) (b : v → ℤ) (f : u → v)
    (ha : b ∘ f = a)
    (hP : ∀ x, (Z.P.val *ᵥ x) ∘ f = Y.P.val *ᵥ (x ∘ f))
    (hT : ∀ i x, ((Z.T i).val *ᵥ x) ∘ f = (Y.T i).val *ᵥ (x ∘ f)) :
    LensAt Z A b where
  B := L.B.map (rename f).toRingHom
  R := L.R.map (rename f).toRingHom
  focus := by rw [beval, map_rename, ha]; exact L.focus
  alongP := by
    obtain ⟨c, hc, h⟩ := L.alongP
    simp only [beval, reval, map_rename, hP]
    exact ⟨_, hc, fun x => h (x ∘ f)⟩
  alongT i := by
    obtain ⟨c, hc, h⟩ := L.alongT i
    simp only [beval, map_rename, hT]
    exact ⟨_, hc, fun x => h (x ∘ f)⟩
private lemma glSum_mulVec (g : GL u ℂ) (h : GL v ℂ) (x : u ⊕ v → ℂ) :
    (glSum (g, h)).val *ᵥ x =
      Sum.elim (g.val *ᵥ (x ∘ Sum.inl)) (h.val *ᵥ (x ∘ Sum.inr)) := by
  rw [glSum_val, ← fromBlocks_mulVec_sumElim_diag]
  congr 1
  funext i
  cases i <;> rfl
public def inl (L : LensAt Y A a) (Z : RSys K I v) (b : v → ℤ) :
    LensAt (Y.sum Z) A (Sum.elim a b) :=
  enlarge L _ _ Sum.inl rfl (fun _ => by rw [RSys.sum_P, glSum_mulVec]; rfl)
    (fun _ _ => by rw [RSys.sum_T, glSum_mulVec]; rfl)
public def inr (L : LensAt Y A a) (Z : RSys K I v) (b : v → ℤ) :
    LensAt (Z.sum Y) A (Sum.elim b a) :=
  enlarge L _ _ Sum.inr rfl (fun _ => by rw [RSys.sum_P, glSum_mulVec]; rfl)
    (fun _ _ => by rw [RSys.sum_T, glSum_mulVec]; rfl)
end LensAt
end Lens
end OAI.NumberTheory.Transcendence.Exponential
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.Hodge.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
public abbrev HT := ℂˣ × ℂˣ
public def hodgeChar (i : ℤ × ℤ) : HT →* ℂ where
  toFun t := (t.1 : ℂ) ^ i.1 * (t.2 : ℂ) ^ i.2
  map_one' := by simp
  map_mul' t s := by
    simp only [Prod.fst_mul, Prod.snd_mul, Units.val_mul, mul_zpow]
    exact mul_mul_mul_comm ..
lemma hodgeChar_apply (i : ℤ × ℤ) (t : HT) :
    hodgeChar i t = (t.1 : ℂ) ^ i.1 * (t.2 : ℂ) ^ i.2 := rfl
lemma hodgeChar_add (i j : ℤ × ℤ) (t : HT) :
    hodgeChar (i + j) t = hodgeChar i t * hodgeChar j t := by
  simp only [hodgeChar_apply, Prod.fst_add, Prod.snd_add, zpow_add₀ (Units.ne_zero _)]
  exact mul_mul_mul_comm ..
section
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [StarAddMonoid V] [StarModule ℂ V]
public def conjSub : Submodule ℂ V ≃o Submodule ℂ V :=
  (Submodule.orderIsoMapComap (starLinearEquiv ℂ)).symm
@[simp]
lemma mem_conjSub (S : Submodule ℂ V) (x : V) : x ∈ conjSub S ↔ star x ∈ S := Iff.rfl
@[simp]
lemma conjSub_conjSub (S : Submodule ℂ V) : conjSub (conjSub S) = S := by
  ext
  simp
lemma map_star_eq (S : Submodule ℂ V) :
    S.map (starLinearEquiv ℂ).toLinearMap = conjSub S := by
  change conjSub.symm S = _
  rw [OrderIso.symm_apply_eq, conjSub_conjSub]
end
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
public structure MHS (n : Type) [DecidableEq n] [Fintype n] where
  W : ℤ → Submodule ℂ (n → ℂ)
  F : ℤ → Submodule ℂ (n → ℂ)
  defined_W (w : ℤ) : DefinedOver ℚ (SetLike.coe (W w))
  opposed : IsOpposed W F (fun q => conjSub (F q))
theorem _root_.OAI.NumberTheory.Transcendence.Groups.MHS.ext_iff {n : Type} {inst : DecidableEq.{1} n} {inst_1 : Fintype.{0} n} {x y : OAI.NumberTheory.Transcendence.Groups.MHS n} : Eq.{1} x y ↔ Eq.{1} x.W y.W ∧ Eq.{1} x.F y.F := by cases x; cases y; simp
theorem _root_.OAI.NumberTheory.Transcendence.Groups.MHS.ext {n : Type} {inst : DecidableEq.{1} n} {inst_1 : Fintype.{0} n} {x y : OAI.NumberTheory.Transcendence.Groups.MHS n} : Eq.{1} x.W y.W → Eq.{1} x.F y.F → Eq.{1} x y := by cases x; cases y; intros; simp_all
public structure MHS.IsHom (M : MHS n) (N : MHS m) (f : Matrix m n ℂ) : Prop where
  rat : IsRationalPoint ℚ f
  map_W (w : ℤ) : (M.W w).map f.mulVecLin ≤ N.W w
  map_F (p : ℤ) : (M.F p).map f.mulVecLin ≤ N.F p
public structure MHS.IsSub (M : MHS n) (S : Submodule ℂ (n → ℂ)) : Prop where
  defined : DefinedOver ℚ (SetLike.coe S)
  opposed : IsOpposed (fun w => (M.W w).comap S.subtype)
    (fun p => (M.F p).comap S.subtype) (fun q => (conjSub (M.F q)).comap S.subtype)
public def MHS.IsHodge (M : MHS n) (v : n → ℂ) : Prop :=
  IsRationalPoint ℚ v ∧ v ∈ M.W 0 ∧ v ∈ M.F 0
public def hodgeSpace (T : HT → GL n ℂ) (i : ℤ × ℤ) : Submodule ℂ (n → ℂ) :=
  ⨅ t, Module.End.eigenspace (T t).val.mulVecLin (hodgeChar i t)
lemma mem_hodgeSpace {T : HT → GL n ℂ} {i : ℤ × ℤ} {v : n → ℂ} :
    v ∈ hodgeSpace T i ↔ ∀ t, (T t).val *ᵥ v = hodgeChar i t • v :=
  (Submodule.mem_iInf _).trans (forall_congr' fun _ => Module.End.mem_eigenspace_iff)
public def hodgeAction (W F : ℤ → Submodule ℂ (n → ℂ)) : HT →* GL n ℂ :=
  Classical.epsilon fun T => ∀ i,
    delignePiece W F (fun q => conjSub (F q)) i ≤ hodgeSpace T i
namespace MHS
variable (M : MHS n)
public def piece : ℤ × ℤ → Submodule ℂ (n → ℂ) :=
  delignePiece M.W M.F (fun q => conjSub (M.F q))
public def action : HT →* GL n ℂ := hodgeAction M.W M.F
public def mu : ℂˣ →* GL n ℂ :=
  M.action.comp (MonoidHom.inl _ _)
lemma mu_apply (z : ℂˣ) : M.mu z = M.action (z,1) := rfl
public def mt : Subgroup (GL n ℂ) :=
  zSubgroupClosureOver ℚ (Set.range M.action)
lemma action_mem_mt (t : HT) : M.action t ∈ M.mt :=
  subset_zSubgroupClosureOver ℚ _ (Set.mem_range_self t)
lemma zClosed_mt : ZClosed (SetLike.coe M.mt) :=
  zClosed_zSubgroupClosureOver ..
lemma definedOver_mt : DefinedOver ℚ (SetLike.coe M.mt) :=
  definedOver_zSubgroupClosureOver ℚ _
lemma mt_minimal {G : Subgroup (GL n ℂ)} (hG : ZClosed (SetLike.coe G))
    (hQ : DefinedOver ℚ (SetLike.coe G)) (h : ∀ t, M.action t ∈ G) :
    M.mt ≤ G :=
  zSubgroupClosureOver_minimal (Set.range_subset_iff.mpr h) hG hQ
public def sys : RSys ⊤ HT n where
  P := 1
  T := M.action
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.MHS.sys_P : ∀ {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (M : OAI.NumberTheory.Transcendence.Groups.MHS n), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{0} M.sys) 1 := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.MHS.sys_T : ∀ {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (M : OAI.NumberTheory.Transcendence.Groups.MHS n) (a : OAI.NumberTheory.Transcendence.Groups.HT), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{0} M.sys a) (M.action a) := by intros; rfl
end MHS
public abbrev HSys (n : Type) [DecidableEq n] [Fintype n] :=
  RSys qbar HT n
namespace RSys
variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable (X : RSys K I n) (h : HT → I)
public structure HasMHS (M : MHS n) : Prop where
  act (t : HT) : X.T (h t) = M.action t
  defined (p : ℤ) : DefinedOver K (SetLike.coe (X.dRSub (M.F p)))
public def IsMHS : Prop := ∃ M, X.HasMHS h M
variable {X h} in
lemma HasMHS.isMHS {M : MHS n} (hM : X.HasMHS h M) : X.IsMHS h := ⟨M, hM⟩
public def hodgePiece : ℤ × ℤ → Submodule ℂ (n → ℂ) :=
  hodgeSpace (fun t => X.T (h t))
public def W (w : ℤ) : Submodule ℂ (n → ℂ) :=
  ⨆ i : ℤ × ℤ, ⨆ _ : i.1 + i.2 ≤ w, X.hodgePiece h i
public def F (p : ℤ) : Submodule ℂ (n → ℂ) :=
  ⨆ i : ℤ × ℤ, ⨆ _ : p ≤ i.1, X.hodgePiece h i
public def FdR (p : ℤ) : Submodule ℂ (n → ℂ) :=
  X.dRSub (X.F h p)
public def mt : Subgroup (GL n ℂ) :=
  (X.restrict ⊤ h).group
variable {X h}
lemma mem_hodgePiece {i : ℤ × ℤ} {v : n → ℂ} :
    v ∈ X.hodgePiece h i ↔ ∀ t, (X.T (h t)).val *ᵥ v = hodgeChar i t • v :=
  mem_hodgeSpace
variable (X h)
lemma hodgePiece_le_W (i : ℤ × ℤ) :
    X.hodgePiece h i ≤ X.W h (i.1 + i.2) :=
  le_iSup₂_of_le i le_rfl le_rfl
lemma hodgePiece_le_F (i : ℤ × ℤ) :
    X.hodgePiece h i ≤ X.F h i.1 :=
  le_iSup₂_of_le i le_rfl le_rfl
lemma mono_W : Monotone (X.W h) :=
  fun _ _ hle => iSup₂_le fun i hi => le_iSup₂_of_le i (le_trans hi hle) le_rfl
lemma anti_F : Antitone (X.F h) :=
  fun _ _ hle => iSup₂_le fun i hi => le_iSup₂_of_le i (hle.trans hi) le_rfl
lemma anti_FdR : Antitone (X.FdR h) :=
  fun _ _ hle => Submodule.map_mono (X.anti_F h hle)
lemma T_mem_mt (t : HT) : X.T (h t) ∈ X.mt h :=
  (X.restrict ⊤ h).T_mem_group t
lemma zClosed_mt : ZClosed (SetLike.coe (X.mt h)) :=
  (X.restrict ⊤ h).zClosed_group
lemma definedOver_mt : DefinedOver ℚ (SetLike.coe (X.mt h)) :=
  (X.restrict ⊤ h).definedOver_group
lemma mt_minimal {G : Subgroup (GL n ℂ)} (hG : ZClosed (SetLike.coe G))
    (hQ : DefinedOver ℚ (SetLike.coe G)) (ha : ∀ t, X.T (h t) ∈ G) :
    X.mt h ≤ G := by
  refine (X.restrict ⊤ h).group_le hG hQ ha (fun σ hσ => ?_)
  have : σ = .refl _ := RingEquiv.ext fun z => hσ ⟨z, trivial⟩
  rw [jump, this, twist_refl, inv_mul_cancel]
  exact G.one_mem
lemma mt_le_group : X.mt h ≤ X.group :=
  X.mt_minimal h X.zClosed_group X.definedOver_group (fun _ => X.T_mem_group _)
variable {X h}
lemma HasMHS.mt_eq {M : MHS n} (hM : X.HasMHS h M) :
    X.mt h = M.mt := by
  apply le_antisymm
  · apply X.mt_minimal h M.zClosed_mt M.definedOver_mt
    intro t
    rw [hM.act]
    exact M.action_mem_mt t
  · apply M.mt_minimal (X.zClosed_mt h) (X.definedOver_mt h)
    intro t
    rw [← hM.act]
    exact X.T_mem_mt h t
variable {Y : RSys K I m} {f : Matrix m n ℂ}
lemma IsHom.map_hodgePiece_le (hf : X.IsHom Y f) (h : HT → I) (i : ℤ × ℤ) :
    (X.hodgePiece h i).map f.mulVecLin ≤ Y.hodgePiece h i := by
  rw [Submodule.map_le_iff_le_comap]
  intro v hv
  refine mem_hodgePiece.mpr fun t => ?_
  change _ *ᵥ (f *ᵥ v) = _ • (f *ᵥ v)
  rw [mulVec_mulVec, ← hf.comm, ← mulVec_mulVec, mem_hodgePiece.mp hv, mulVec_smul]
lemma IsHom.map_W_le (hf : X.IsHom Y f) (h : HT → I) (w : ℤ) :
    (X.W h w).map f.mulVecLin ≤ Y.W h w := by
  simp only [W, Submodule.map_iSup]
  exact iSup₂_mono fun i _ => hf.map_hodgePiece_le h i
lemma IsHom.map_F_le (hf : X.IsHom Y f) (h : HT → I) (p : ℤ) :
    (X.F h p).map f.mulVecLin ≤ Y.F h p := by
  simp only [F, Submodule.map_iSup]
  exact iSup₂_mono fun i _ => hf.map_hodgePiece_le h i
end RSys
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RSys.GoursatDefs ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups.RSys
variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {n : Type} [DecidableEq n] [Fintype n]
public def Principal (X : RSys K I n) : Pred K I :=
  fun _ _ _ Y => Y.GeneratedBy X
public def Pred.SinglyGenerated (p : Pred K I) : Prop :=
  ∃ (n : FI) (X : RSys K I n), p = X.Principal
theorem singlyGenerated_principal (X : RSys K I n) : Pred.SinglyGenerated X.Principal :=
  ⟨.of n, X, rfl⟩
universe u
public class Goursat : Prop where
  criterion {K : IntermediateField ℚ ℂ} {I : Type u} {n m : Type}
      [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
      (X : RSys K I n) (Y : RSys K I m) (a b) :
    glSum (a, b) ∈ (X.sum Y).group ↔
      ∀ ⦃r : Type⦄ [DecidableEq r] [Fintype r] ⦃Z : RSys K I r⦄,
        Z.GeneratedBy X → Z.GeneratedBy Y →
        ∃ c, glSum (a, c) ∈ (X.sum Z).group ∧ glSum (b, c) ∈ (Y.sum Z).group
  criterion_single {K : IntermediateField ℚ ℂ} {I : Type u} {n m r : Type}
      [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] [DecidableEq r] [Fintype r]
      {X : RSys K I n} {Y : RSys K I m} {Z : RSys K I r} :
    X.Principal ⊓ Y.Principal = Z.Principal → ∀ {a b},
      glSum (a, b) ∈ (X.sum Y).group ↔
        ∃ c, glSum (a, c) ∈ (X.sum Z).group ∧ glSum (b, c) ∈ (Y.sum Z).group
  singly_generated {K : IntermediateField ℚ ℂ} {I : Type u} {p q : Pred K I} :
    p.TensorClosed → q.SinglyGenerated → p ≤ q → p.SinglyGenerated
end OAI.NumberTheory.Transcendence.Groups.RSys
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RSys.Period ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
section
variable (K : Type*) [CommRing K] {Ω : Type*} [CommRing Ω] [Algebra K Ω]
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
public def matrixAlg (p : GL n Ω) : Subalgebra K Ω :=
  Algebra.adjoin K (Set.range (fun i : n × n => p i.1 i.2) ∪
    Set.range (fun i : n × n => (p⁻¹) i.1 i.2))
variable {K} {p : GL n Ω} {A : Subalgebra K Ω}
theorem matrixAlg_le_iff :
    matrixAlg K p ≤ A ↔ (∀ i j, p i j ∈ A) ∧ (∀ i j, (p⁻¹) i j ∈ A) := by
  simp [matrixAlg, Algebra.adjoin_le_iff, Set.union_subset_iff, Set.range_subset_iff]
variable (K) (p)
theorem matrixAlg_mem (i j : n) : p i j ∈ matrixAlg K p :=
  (matrixAlg_le_iff.mp le_rfl).1 _ _
theorem matrixAlg_inv_mem (i j : n) : (p⁻¹) i j ∈ matrixAlg K p :=
  (matrixAlg_le_iff.mp le_rfl).2 _ _
@[simp]
theorem matrixAlg_inv : matrixAlg K p⁻¹ = matrixAlg K p := by
  apply eq_of_forall_ge_iff
  intro A
  rw [matrixAlg_le_iff, matrixAlg_le_iff, inv_inv, and_comm]
@[simp]
theorem matrixAlg_one : matrixAlg K (1 : GL n Ω) = ⊥ := by
  apply bot_unique
  rw [matrixAlg_le_iff, inv_one, and_self]
  intro i j
  change (1 : Matrix n n Ω) i j ∈ _
  rw [Matrix.one_apply]
  split
  · exact one_mem _
  · exact zero_mem _
variable {K p}
public def overAlg (hp : matrixAlg K p ≤ A) : GL n A where
  val := of fun i j => ⟨p i j, hp (matrixAlg_mem K p i j)⟩
  inv := of fun i j => ⟨(p⁻¹) i j, hp (matrixAlg_inv_mem K p i j)⟩
  val_inv := by
    apply (show Function.Injective (A.val.toRingHom.mapMatrix (m := n)) from
      Matrix.map_injective Subtype.val_injective)
    rw [map_one, map_mul]
    exact p.mul_inv
  inv_val := by
    apply (show Function.Injective (A.val.toRingHom.mapMatrix (m := n)) from
      Matrix.map_injective Subtype.val_injective)
    rw [map_one, map_mul]
    exact p.inv_mul
@[simp]
theorem map_overAlg (hp : matrixAlg K p ≤ A) :
    GeneralLinearGroup.map A.val.toRingHom (overAlg hp) = p :=
  Units.ext rfl
theorem matrixAlg_le_iff_mem_range :
    matrixAlg K p ≤ A ↔ p ∈ (GeneralLinearGroup.map A.val.toRingHom).range := by
  refine ⟨fun h => ⟨_, map_overAlg h⟩, ?_⟩
  rintro ⟨q,rfl⟩
  rw [matrixAlg_le_iff, ← map_inv]
  exact ⟨fun i j => (q i j).2, fun i j => ((q⁻¹) i j).2⟩
theorem matrixAlg_mul_le {q : GL n Ω} (hp : matrixAlg K p ≤ A) (hq : matrixAlg K q ≤ A) :
    matrixAlg K (p * q) ≤ A := by
  rw [matrixAlg_le_iff_mem_range] at hp hq ⊢
  exact mul_mem hp hq
variable (K) (p)
@[simp]
theorem matrixAlg_glSum (q : GL m Ω) :
    matrixAlg K (glSum (p, q)) = matrixAlg K p ⊔ matrixAlg K q := by
  apply eq_of_forall_ge_iff
  intro A
  rw [sup_le_iff]
  constructor
  · simp only [matrixAlg_le_iff]
    rintro ⟨h,k⟩
    exact ⟨⟨fun i j => h (.inl i) (.inl j), fun i j => k (.inl i) (.inl j)⟩,
      ⟨fun i j => h (.inr i) (.inr j), fun i j => k (.inr i) (.inr j)⟩⟩
  · simp only [matrixAlg_le_iff_mem_range]
    rintro ⟨⟨x,rfl⟩, ⟨y,rfl⟩⟩
    exact ⟨_, map_glSum _ x y⟩
@[simp]
theorem matrixAlg_glDual : matrixAlg K (glDual p) = matrixAlg K p := by
  apply eq_of_forall_ge_iff
  intro A
  rw [matrixAlg_le_iff, matrixAlg_le_iff]
  exact ⟨fun h => ⟨fun i j => h.2 j i, fun i j => h.1 j i⟩,
    fun h => ⟨fun i j => h.2 j i, fun i j => h.1 j i⟩⟩
variable {K p}
theorem matrixAlg_glTens_le {q : GL m Ω}
    (hp : matrixAlg K p ≤ A) (hq : matrixAlg K q ≤ A) :
    matrixAlg K (glTens (p, q)) ≤ A := by
  rw [matrixAlg_le_iff_mem_range] at hp hq ⊢
  obtain ⟨x,rfl⟩ := hp
  obtain ⟨y,rfl⟩ := hq
  exact ⟨_, map_glTens _ x y⟩
end
section
variable {K : Type*} [Field K] {Ω : Type*} [Field Ω] [Algebra K Ω]
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
theorem matrixAlg_le_toSubalgebra {p : GL n Ω} {F : IntermediateField K Ω} :
    matrixAlg K p ≤ F.toSubalgebra ↔ matrixField K p ≤ F := by
  rw [matrixAlg_le_iff_mem_range, matrixField_le_iff_mem_range]
  rfl
theorem matrixField_le_of_matrixAlg_le {p : GL n Ω} {q : GL m Ω}
    (h : matrixAlg K p ≤ matrixAlg K q) : matrixField K p ≤ matrixField K q :=
  matrixAlg_le_toSubalgebra.mp (h.trans (matrixAlg_le_toSubalgebra.mpr le_rfl))
variable (K)
theorem adjoin_matrixAlg (p : GL n Ω) :
    IntermediateField.adjoin K (matrixAlg K p : Set Ω) = matrixField K p := by
  apply eq_of_forall_ge_iff
  intro F
  rw [IntermediateField.adjoin_le_iff, ← matrixAlg_le_toSubalgebra]
  rfl
@[simp]
theorem matrixField_glSum (p : GL n Ω) (q : GL m Ω) :
    matrixField K (glSum (p, q)) = matrixField K p ⊔ matrixField K q := by
  apply eq_of_forall_ge_iff
  intro F
  rw [← matrixAlg_le_toSubalgebra, matrixAlg_glSum, sup_le_iff, sup_le_iff,
    matrixAlg_le_toSubalgebra, matrixAlg_le_toSubalgebra]
@[simp]
theorem matrixField_glDual (p : GL n Ω) :
    matrixField K (glDual p) = matrixField K p := by
  rw [← adjoin_matrixAlg, matrixAlg_glDual, adjoin_matrixAlg]
end
namespace RSys
variable {K : IntermediateField ℚ ℂ} {I : Type*}
section morphism
variable {l m n : Type} {A : Subalgebra K ℂ}
private theorem entries_mul [Fintype m] {f : Matrix l m ℂ} {g : Matrix m n ℂ}
    (hf : ∀ i j, f i j ∈ A) (hg : ∀ i j, g i j ∈ A) :
    ∀ i j, (f * g) i j ∈ A := by
  intro i j
  rw [Matrix.mul_apply]
  exact sum_mem fun _ _ => mul_mem (hf _ _) (hg _ _)
private theorem entries_mem {f : Matrix m n ℂ}
    (h : IsRationalPoint K f) (i j) : f i j ∈ A := by
  obtain ⟨z,hz⟩ := isRationalPoint_iff.mp (isRationalPoint_matrix_iff.mp h i j)
  rw [← hz]
  exact A.algebraMap_mem _
variable [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
variable {X : RSys K I n} {Y : RSys K I m} {f : Matrix m n ℂ}
private theorem cmp_fwd (X : RSys K I n) (Y : RSys K I m) (f : Matrix m n ℂ) :
    X.dR Y f * X.P.val = Y.P.val * f := by
  rw [dR, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
private theorem cmp_bwd (X : RSys K I n) (Y : RSys K I m) (f : Matrix m n ℂ) :
    f * (X.P⁻¹).val = (Y.P⁻¹).val * X.dR Y f := by
  rw [dR, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
private theorem cmp_vec (X : RSys K I n) (Y : RSys K I m) (f : Matrix m n ℂ) :
    (X.dR Y f).mulVec = glLinear Y.P ∘ f.mulVec ∘ glLinear X.P⁻¹ := by
  funext v
  simp only [Function.comp_apply, glLinear_apply, mulVec_mulVec, dR, Matrix.mul_assoc]
theorem IsHom.matrixAlg_le_of_injective (h : X.IsHom Y f)
    (hi : Function.Injective f.mulVec) : matrixAlg K X.P ≤ matrixAlg K Y.P := by
  have hg : Function.Injective (X.dR Y f).mulVec := by
    rw [cmp_vec]
    exact (glLinear _).injective.comp (hi.comp (glLinear _).injective)
  have hf := h.rat.of_rat K
  rw [matrixAlg_le_iff]
  constructor
  · obtain ⟨u,hu,eu⟩ := h.rat_dR.exists_leftInverse hg
    change ∀ i j, X.P.val i j ∈ _
    rw [← Matrix.one_mul X.P.val, ← eu, Matrix.mul_assoc, cmp_fwd]
    exact entries_mul (entries_mem hu) (entries_mul (matrixAlg_mem _ _) (entries_mem hf))
  · obtain ⟨u,hu,eu⟩ := hf.exists_leftInverse hi
    change ∀ i j, (X.P⁻¹).val i j ∈ _
    rw [← Matrix.one_mul (X.P⁻¹).val, ← eu, Matrix.mul_assoc, cmp_bwd X Y]
    exact entries_mul (entries_mem hu) (entries_mul (matrixAlg_inv_mem _ _) (entries_mem h.rat_dR))
theorem IsHom.matrixAlg_le_of_surjective (h : X.IsHom Y f)
    (hi : Function.Surjective f.mulVec) : matrixAlg K Y.P ≤ matrixAlg K X.P := by
  have hg : Function.Surjective (X.dR Y f).mulVec := by
    rw [cmp_vec]
    exact (glLinear _).surjective.comp (hi.comp (glLinear _).surjective)
  have hf := h.rat.of_rat K
  rw [matrixAlg_le_iff]
  constructor
  · obtain ⟨u,hu,eu⟩ := hf.exists_rightInverse hi
    change ∀ i j, Y.P.val i j ∈ _
    rw [← Matrix.mul_one Y.P.val, ← eu, ← Matrix.mul_assoc, ← cmp_fwd X]
    exact entries_mul (entries_mul (entries_mem h.rat_dR) (matrixAlg_mem _ _)) (entries_mem hu)
  · obtain ⟨u,hu,eu⟩ := h.rat_dR.exists_rightInverse hg
    change ∀ i j, (Y.P⁻¹).val i j ∈ _
    rw [← Matrix.mul_one (Y.P⁻¹).val, ← eu, ← Matrix.mul_assoc, ← cmp_bwd]
    exact entries_mul (entries_mul (entries_mem hf) (matrixAlg_inv_mem _ _)) (entries_mem hu)
theorem IsHom.matrixAlg_eq (h : X.IsHom Y f) (hi : Function.Bijective f.mulVec) :
    matrixAlg K X.P = matrixAlg K Y.P :=
  le_antisymm (h.matrixAlg_le_of_injective hi.1) (h.matrixAlg_le_of_surjective hi.2)
theorem Subquotient.matrixAlg_le (h : X.Subquotient Y) :
    matrixAlg K X.P ≤ matrixAlg K Y.P := by
  obtain ⟨_,_,_,_, hi, hinj, hp, hsurj⟩ := h
  exact (hp.matrixAlg_le_of_surjective hsurj).trans (hi.matrixAlg_le_of_injective hinj)
theorem Subquotient.matrixField_le (h : X.Subquotient Y) :
    matrixField K X.P ≤ matrixField K Y.P :=
  matrixField_le_of_matrixAlg_le h.matrixAlg_le
theorem tensorClosed_matrixAlg_le (A : Subalgebra K ℂ) :
    Pred.TensorClosed (K := K) (I := I) (fun _ _ _ X => matrixAlg K X.P ≤ A) where
  unit := by change matrixAlg K 1 ≤ A; simp
  sum := by
    rintro a b _ _ _ _ X Y hx hy
    change matrixAlg K (glSum _) ≤ A
    rw [matrixAlg_glSum]
    exact sup_le hx hy
  tens := fun _ _ _ _ _ _ _ _ hx hy => matrixAlg_glTens_le hx hy
  dual := by
    intro a _ _ X hx
    change matrixAlg K (glDual _) ≤ A
    rwa [matrixAlg_glDual]
  subquotient := fun _ _ _ _ _ _ _ _ hx h => h.matrixAlg_le.trans hx
theorem GeneratedBy.matrixAlg_le (h : X.GeneratedBy Y) :
    matrixAlg K X.P ≤ matrixAlg K Y.P :=
  (tensorClosed_matrixAlg_le _).generatedBy le_rfl h
theorem GeneratedBy.matrixField_le (h : X.GeneratedBy Y) :
    matrixField K X.P ≤ matrixField K Y.P :=
  matrixField_le_of_matrixAlg_le h.matrixAlg_le
end morphism
theorem tensorClosed_matrixField_le (F : IntermediateField K ℂ) :
    Pred.TensorClosed (K := K) (I := I) (fun _ _ _ X => matrixField K X.P ≤ F) := by
  simp_rw [← matrixAlg_le_toSubalgebra]
  exact tensorClosed_matrixAlg_le _
namespace Pred
public def periodRing (p : Pred K I) : Subalgebra K ℂ :=
  ⨆ (n : FI) (X : RSys K I n) (_ : p X), matrixAlg K X.P
theorem periodRing_le_iff {p : Pred K I} {A : Subalgebra K ℂ} :
    periodRing p ≤ A ↔ ∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n] ⦃X : RSys K I n⦄,
      p X → matrixAlg K X.P ≤ A := by
  simp only [periodRing, iSup_le_iff]
  exact ⟨fun h n _ _ X => h (.of n) X, fun h _ _ hx => h hx⟩
variable {p q : Pred K I} {n : Type} [DecidableEq n] [Fintype n] {X : RSys K I n}
theorem matrixAlg_le_periodRing (h : p X) :
    matrixAlg K X.P ≤ periodRing p :=
  periodRing_le_iff.mp le_rfl h
theorem mem_periodRing (h : p X) (i j) : X.P i j ∈ periodRing p :=
  matrixAlg_le_periodRing h (matrixAlg_mem K X.P i j)
theorem inv_mem_periodRing (h : p X) (i j) : (X.P⁻¹) i j ∈ periodRing p :=
  matrixAlg_le_periodRing h (matrixAlg_inv_mem K X.P i j)
theorem periodRing_mono (h : p ≤ q) : periodRing p ≤ periodRing q :=
  periodRing_le_iff.mpr fun _ _ _ _ hx => matrixAlg_le_periodRing (h _ _ _ _ hx)
@[simp]
theorem periodRing_generate (p : Pred K I) :
    periodRing (Generate p) = periodRing p := by
  refine le_antisymm ?_ (periodRing_mono (le_generate p))
  rw [periodRing_le_iff]
  have h := generate_le (p := p) (fun _ _ _ _ hx => matrixAlg_le_periodRing hx)
    (tensorClosed_matrixAlg_le (periodRing p))
  exact h
theorem periodRing_eq_adjoin
    (h : ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃X : RSys K I a⦄, p X → p X.dual) :
    periodRing p = Algebra.adjoin K {z | ∃ (n : FI) (X : RSys K I n), p X ∧ ∃ i j, X.P i j = z} := by
  apply le_antisymm
  · rw [periodRing_le_iff]
    intro n _ _ X hx
    rw [matrixAlg_le_iff]
    exact ⟨fun i j => Algebra.subset_adjoin ⟨.of n, X, hx, i, j, rfl⟩,
      fun i j => Algebra.subset_adjoin ⟨.of n, X.dual, h hx, j, i, rfl⟩⟩
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨_,_,hx,i,j,rfl⟩
    exact mem_periodRing hx i j
public def periodField (p : Pred K I) : IntermediateField K ℂ :=
  IntermediateField.adjoin K (periodRing p : Set ℂ)
theorem periodRing_le_periodField (p : Pred K I) :
    periodRing p ≤ (periodField p).toSubalgebra :=
  IntermediateField.subset_adjoin K _
theorem periodField_le_iff {F : IntermediateField K ℂ} :
    periodField p ≤ F ↔ ∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n] ⦃X : RSys K I n⦄,
      p X → matrixField K X.P ≤ F := by
  rw [periodField, IntermediateField.adjoin_le_iff]
  change periodRing p ≤ F.toSubalgebra ↔ _
  simp only [periodRing_le_iff, matrixAlg_le_toSubalgebra]
theorem matrixField_le_periodField (h : p X) :
    matrixField K X.P ≤ periodField p :=
  periodField_le_iff.mp le_rfl h
theorem mem_periodField (h : p X) (i j) : X.P i j ∈ periodField p :=
  periodRing_le_periodField p (mem_periodRing h i j)
theorem periodField_mono (h : p ≤ q) : periodField p ≤ periodField q :=
  IntermediateField.adjoin.mono _ _ _ (periodRing_mono h)
@[simp]
theorem periodField_generate (p : Pred K I) :
    periodField (Generate p) = periodField p := by
  rw [periodField, periodRing_generate, periodField]
theorem TensorClosed.capture_periodField
    (hp : TensorClosed p) {ι : Type*} [Finite ι] (x : ι → ℂ)
    (hx : ∀ i, x i ∈ periodField p) :
    ∃ (n : FI) (X : RSys K I n), p X ∧ ∀ i, x i ∈ matrixField K X.P := by
  classical
  let J := Σ n : FI, {X : RSys K I n // p X}
  let f (j : J) := matrixField K j.2.1.P
  have : Nonempty J := ⟨⟨.of Unit, _, hp.unit⟩⟩
  have d : Directed (· ≤ ·) f := by
    rintro ⟨a,X,hX⟩ ⟨b,Y,hY⟩
    refine ⟨⟨.of (a ⊕ b), _, hp.sum hX hY⟩, ?_⟩
    simp [f]
  have h : periodField p ≤ iSup f :=
    periodField_le_iff.mpr fun n _ _ X hX => le_iSup f ⟨.of n,X,hX⟩
  have mem (i : ι) : x i ∈ (↑(iSup f) : Set ℂ) := h (hx i)
  simp only [IntermediateField.coe_iSup_of_directed d, Set.mem_iUnion] at mem
  choose g hg using mem
  obtain ⟨j,hj⟩ := d.finset_le (Set.finite_range g).toFinset
  exact ⟨j.1,j.2.1,j.2.2,fun i => hj (g i) (by simp) (hg i)⟩
theorem TensorClosed.capture_periodRing
    (hp : TensorClosed p) {ι : Type*} [Finite ι] (x : ι → ℂ)
    (hx : ∀ i, x i ∈ periodRing p) :
    ∃ (n : FI) (X : RSys K I n), p X ∧ ∀ i, x i ∈ matrixAlg K X.P := by
  classical
  let J := Σ n : FI, {X : RSys K I n // p X}
  let f (j : J) := matrixAlg K j.2.1.P
  have : Nonempty J := ⟨⟨.of Unit, _, hp.unit⟩⟩
  have d : Directed (· ≤ ·) f := by
    rintro ⟨a,X,hX⟩ ⟨b,Y,hY⟩
    refine ⟨⟨.of (a ⊕ b), _, hp.sum hX hY⟩, ?_⟩
    simp [f]
  have h : periodRing p ≤ iSup f :=
    periodRing_le_iff.mpr fun n _ _ X hX => le_iSup f ⟨.of n,X,hX⟩
  have mem (i : ι) : x i ∈ (↑(iSup f) : Set ℂ) := h (hx i)
  simp only [Subalgebra.coe_iSup_of_directed d, Set.mem_iUnion] at mem
  choose g hg using mem
  obtain ⟨j,hj⟩ := d.finset_le (Set.finite_range g).toFinset
  exact ⟨j.1,j.2.1,j.2.2,fun i => hj (g i) (by simp) (hg i)⟩
end Pred
end RSys
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RSys.Restrict ===
section
section
noncomputable section
open Matrix
namespace OAI.NumberTheory.Transcendence.Groups
variable {K L : IntermediateField ℚ ℂ}
section
variable {X : Type} [HasSigma X]
lemma Fixes.weaken {σ : GalC} (h : Fixes σ L) (hKL : K ≤ L) : Fixes σ K :=
  fun x => h ⟨_, hKL x.prop⟩
lemma fixes_top_iff {σ : GalC} :
    Fixes σ (⊤ : IntermediateField ℚ ℂ) ↔ σ = .refl ℂ :=
  ⟨fun h => RingEquiv.ext (fun x => h ⟨x, trivial⟩), by rintro rfl x; rfl⟩
lemma IsRationalPoint.weaken {x : X} (h : IsRationalPoint K x) (hKL : K ≤ L) :
    IsRationalPoint L x :=
  fun σ hσ => h σ (hσ.weaken hKL)
lemma DefinedOver.weaken {s : Set X} (h : DefinedOver K s) (hKL : K ≤ L) :
    DefinedOver L s :=
  fun σ hσ => h σ (hσ.weaken hKL)
lemma isRationalPoint_top (x : X) :
    IsRationalPoint (⊤ : IntermediateField ℚ ℂ) x := by
  intro σ hσ
  rw [fixes_top_iff.mp hσ, twist_refl]
lemma definedOver_top (s : Set X) :
    DefinedOver (⊤ : IntermediateField ℚ ℂ) s := by
  intro σ hσ x hx
  rwa [fixes_top_iff.mp hσ, twist_refl]
end
namespace RSys
variable {I J : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {X : RSys K I n} {Y : RSys K I m}
lemma IsHom.restrict {f : Matrix m n ℂ} (h : X.IsHom Y f)
    (hKL : K ≤ L) (r : J → I) :
    (X.restrict L r).IsHom (Y.restrict L r) f where
  rat := h.rat
  rat_dR := h.rat_dR.weaken hKL
  comm j := h.comm (r j)
lemma IsSub.restrict {S : Submodule ℂ (n → ℂ)} (h : X.IsSub S)
    (hKL : K ≤ L) (r : J → I) :
    (X.restrict L r).IsSub S where
  defined := h.defined
  defined_dR := h.defined_dR.weaken hKL
  stable j := h.stable (r j)
lemma Subquotient.restrict (h : X.Subquotient Y)
    (hKL : K ≤ L) (r : J → I) :
    (X.restrict L r).Subquotient (Y.restrict L r) := by
  obtain ⟨u, Z, i, p, hi, hi', hp, hp'⟩ := h
  exact ⟨u, Z.restrict L r, i, p, hi.restrict hKL r, hi', hp.restrict hKL r, hp'⟩
lemma GeneratedBy.restrict (h : X.GeneratedBy Y)
    (hKL : K ≤ L) (r : J → I) :
    (X.restrict L r).GeneratedBy (Y.restrict L r) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, he.restrict hKL r⟩
section
variable (X Y L) (r : J → I)
lemma restrict_trivialSys :
    (trivialSys K I n).restrict L r = trivialSys L J n := rfl
lemma restrict_unit :
    (unit K I).restrict L r = unit L J := rfl
lemma restrict_sum :
    (X.sum Y).restrict L r = (X.restrict L r).sum (Y.restrict L r) := rfl
lemma restrict_tens :
    (X.tens Y).restrict L r = (X.restrict L r).tens (Y.restrict L r) := rfl
lemma restrict_dual :
    X.dual.restrict L r = (X.restrict L r).dual := rfl
lemma restrict_eval (e : TensorExpr) :
    (X.eval e).restrict L r = (X.restrict L r).eval e := rfl
lemma restrict_reindex (e : n ≃ m) :
    (X.reindex e).restrict L r = (X.restrict L r).reindex e := rfl
lemma restrict_changeFrames (b d) :
    (X.changeFrames b d).restrict L r = (X.restrict L r).changeFrames b d := rfl
lemma restrict_dR (f : Matrix m n ℂ) :
    (X.restrict L r).dR (Y.restrict L r) f = X.dR Y f := rfl
lemma restrict_dRSub (S : Submodule ℂ (n → ℂ)) :
    (X.restrict L r).dRSub S = X.dRSub S := rfl
@[simp]
lemma restrict_jump (σ : GalC) :
    (X.restrict L r).jump σ = X.jump σ := rfl
lemma restrict_restrict (M : IntermediateField ℚ ℂ) {J' : Type*} (r' : J' → J) :
    (X.restrict L r).restrict M r' = X.restrict M (r ∘ r') := rfl
lemma restrict_id :
    X.restrict K id = X := rfl
end
lemma Pred.TensorClosed.pre_restrict {p : Pred L J} (h : p.TensorClosed)
    (hKL : K ≤ L) (r : J → I) :
    Pred.TensorClosed (K := K) (fun {_} _ _ X => p (X.restrict L r)) where
  unit := h.unit
  sum {_ _} _ _ _ _ {_ _} ha hb := h.sum ha hb
  tens {_ _} _ _ _ _ {_ _} ha hb := h.tens ha hb
  dual {_} _ _ {_} ha := h.dual ha
  subquotient {_ _} _ _ _ _ {_ _} hb hsub := h.subquotient hb (hsub.restrict hKL r)
lemma Pred.Generate.restrict {p : Pred K I} {q : Pred L J} (h : p.Generate X)
    (hKL : K ≤ L) (r : J → I)
    (hp : ∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n] ⦃A : RSys K I n⦄,
      p A → q.Generate (A.restrict L r)) :
    q.Generate (X.restrict L r) :=
  generate_le (fun _ _ _ _ ha => hp ha) (q.tensorClosed_generate.pre_restrict hKL r) _ _ _ _ h
variable (X)
lemma group_restrict_le (hKL : K ≤ L) (r : J → I) :
    (X.restrict L r).group ≤ X.group :=
  (X.restrict L r).group_le X.zClosed_group X.definedOver_group
    (fun j => X.T_mem_group (r j))
    (fun _ hσ => X.jump_mem_group (hσ.weaken hKL))
lemma torsor_restrict_subset (hKL : K ≤ L) (r : J → I) :
    (X.restrict L r).torsor ⊆ X.torsor :=
  fun _ h => X.group_restrict_le hKL r h
section Top
variable (X : RSys ⊤ I n) (Y : RSys ⊤ I m)
lemma isHom_top_iff (f : Matrix m n ℂ) :
    X.IsHom Y f ↔ IsRationalPoint ℚ f ∧
      ∀ i, f * (X.T i).val = (Y.T i).val * f :=
  ⟨fun h => ⟨h.rat, h.comm⟩,
   fun h => ⟨h.1, isRationalPoint_top _, h.2⟩⟩
lemma isSub_top_iff (S : Submodule ℂ (n → ℂ)) :
    X.IsSub S ↔ DefinedOver ℚ (SetLike.coe S) ∧
      ∀ i, MatStable (X.T i).val S :=
  ⟨fun h => ⟨h.defined, h.stable⟩,
   fun h => ⟨h.1, definedOver_top _, h.2⟩⟩
lemma group_top_le {G : Subgroup (GL n ℂ)}
    (hG : ZClosed (SetLike.coe G)) (hQ : DefinedOver ℚ (SetLike.coe G))
    (hT : ∀ i, X.T i ∈ G) :
    X.group ≤ G := by
  refine X.group_le hG hQ hT (fun σ hσ => ?_)
  rw [fixes_top_iff.mp hσ, jump, twist_refl, inv_mul_cancel]
  exact G.one_mem
lemma group_top_eq :
    X.group = zSubgroupClosureOver ℚ (Set.range X.T) :=
  le_antisymm
    (X.group_top_le (zClosed_zSubgroupClosureOver ..)
      (definedOver_zSubgroupClosureOver _ _)
      (fun i => subset_zSubgroupClosureOver ℚ _ (Set.mem_range_self i)))
    (zSubgroupClosureOver_minimal (Set.range_subset_iff.mpr X.T_mem_group)
      X.zClosed_group X.definedOver_group)
end Top
end RSys
end OAI.NumberTheory.Transcendence.Groups
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RSys.Sandwich ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups.RSys
open Matrix
variable {K : IntermediateField ℚ ℂ} {I : Type*}
public abbrev Op (K : IntermediateField ℚ ℂ) (I : Type*) :=
  ∀ {n : Type} [DecidableEq n] [Fintype n], RSys K I n → Matrix n n ℂ
public structure Op.Natural (A : Op K I) : Prop where
  comm {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
      {X : RSys K I n} {Y : RSys K I m} {f : Matrix m n ℂ} :
    X.IsHom Y f → f * A X = A Y * f
variable {A B : Op K I}
namespace Op.Natural
theorem T (i : I) : Natural (K := K) (fun X => (X.T i).val) where
  comm h := h.comm i
theorem zero : Natural (K := K) (I := I) (fun _ => 0) where
  comm _ := by rw [Matrix.mul_zero, Matrix.zero_mul]
theorem one : Natural (K := K) (I := I) (fun _ => 1) where
  comm _ := by rw [Matrix.mul_one, Matrix.one_mul]
theorem add (hA : A.Natural) (hB : B.Natural) :
    Natural (fun X => A X + B X) where
  comm h := by rw [Matrix.mul_add, Matrix.add_mul, hA.comm h, hB.comm h]
theorem neg (hA : A.Natural) : Natural (fun X => -A X) where
  comm h := by rw [Matrix.mul_neg, Matrix.neg_mul, hA.comm h]
theorem sub (hA : A.Natural) (hB : B.Natural) :
    Natural (fun X => A X - B X) where
  comm h := by rw [Matrix.mul_sub, Matrix.sub_mul, hA.comm h, hB.comm h]
theorem mul (hA : A.Natural) (hB : B.Natural) :
    Natural (fun X => A X * B X) where
  comm h := by rw [← Matrix.mul_assoc, hA.comm h, Matrix.mul_assoc, hB.comm h, Matrix.mul_assoc]
theorem smul (hA : A.Natural) (c : ℂ) : Natural (fun X => c • A X) where
  comm h := by rw [Matrix.mul_smul, Matrix.smul_mul, hA.comm h]
theorem pow (hA : A.Natural) (k : ℕ) : Natural (fun X => A X ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact one
  | succ _ ih => simp only [pow_succ]; exact ih.mul hA
theorem inv
    (F : ∀ {n : Type} [DecidableEq n] [Fintype n], RSys K I n → GL n ℂ)
    (h : Natural (fun X => (F X).val)) :
    Natural (fun X => ((F X)⁻¹).val) where
  comm {n m _ _ _ _ X Y f} hf := by
    have aux := congrArg (fun a => ((F Y)⁻¹).val * (a * ((F X)⁻¹).val)) (h.comm hf)
    rw [Matrix.mul_assoc f, Units.mul_inv, Matrix.mul_one, Matrix.mul_assoc (F Y).val,
      ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at aux
    exact aux.symm
theorem T_inv (i : I) : Natural (K := K) (fun X => ((X.T i)⁻¹).val) :=
  inv (fun X => X.T i) (T i)
end Op.Natural
namespace Subquotient
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  {X : RSys K I n} {Y : RSys K I m}
theorem exists_sandwich (h : X.Subquotient Y) :
    ∃ (L : Matrix n m ℚ) (R : Matrix m n ℚ),
    ∀ {A : Op K I}, A.Natural →
      A X = L.map (algebraMap ℚ ℂ) * A Y * R.map (algebraMap ℚ ℂ) := by
  obtain ⟨u, Z, i, p, hi, hi', hp, hp'⟩ := h
  obtain ⟨i', hi'rat, hi'inv⟩ := hi.rat.exists_leftInverse hi'
  obtain ⟨p', hp'rat, hp'inv⟩ := hp.rat.exists_rightInverse hp'
  have hL : IsRationalPoint ℚ (p * i') := fun σ hσ => by
    rw [twist_matrix_mul, hp.rat σ hσ, hi'rat σ hσ]
  have hR : IsRationalPoint ℚ (i * p') := fun σ hσ => by
    rw [twist_matrix_mul, hi.rat σ hσ, hp'rat σ hσ]
  obtain ⟨L, hL⟩ := isRationalPoint_matrix_iff_range.mp hL
  obtain ⟨R, hR⟩ := isRationalPoint_matrix_iff_range.mp hR
  refine ⟨L, R, fun {A} hA => ?_⟩
  rw [hL, hR, Matrix.mul_assoc, ← Matrix.mul_assoc (A Y), ← hA.comm hi,
    Matrix.mul_assoc i, Matrix.mul_assoc, ← Matrix.mul_assoc i', hi'inv, Matrix.one_mul,
    ← Matrix.mul_assoc, hA.comm hp, Matrix.mul_assoc, hp'inv, Matrix.mul_one]
theorem exists_sandwich_T (h : X.Subquotient Y) :
    ∃ (L : Matrix n m ℚ) (R : Matrix m n ℚ), ∀ i,
      (X.T i).val = L.map (algebraMap ℚ ℂ) * (Y.T i).val * R.map (algebraMap ℚ ℂ) := by
  obtain ⟨L, R, hLR⟩ := h.exists_sandwich
  exact ⟨L, R, fun i => hLR (.T i)⟩
theorem op_eq (h : X.Subquotient Y) (hA : A.Natural) (hB : B.Natural) (hY : A Y = B Y) :
    A X = B X := by
  obtain ⟨L, R, hLR⟩ := h.exists_sandwich
  rw [hLR hA, hLR hB, hY]
theorem T_eq (h : X.Subquotient Y) {i j} (hY : Y.T i = Y.T j) :
    X.T i = X.T j :=
  Units.ext (h.op_eq (.T i) (.T j) (congrArg Units.val hY))
theorem T_one (h : X.Subquotient Y) {i} (hY : Y.T i = 1) : X.T i = 1 :=
  Units.ext (h.op_eq (.T i) .one (congrArg Units.val hY))
theorem T_mul (h : X.Subquotient Y) {i j k} (hY : Y.T k = Y.T i * Y.T j) :
    X.T k = X.T i * X.T j :=
  Units.ext (h.op_eq (.T k) (.mul (.T i) (.T j)) (congrArg Units.val hY))
theorem T_commute (h : X.Subquotient Y) {i j} (hY : Commute (Y.T i) (Y.T j)) :
    Commute (X.T i) (X.T j) :=
  Units.ext (h.op_eq (.mul (.T i) (.T j)) (.mul (.T j) (.T i)) (congrArg Units.val hY.eq))
theorem T_scalar (h : X.Subquotient Y) {i} {c : ℂˣ} (hY : Y.T i = c • 1) :
    X.T i = c • 1 :=
  Units.ext (h.op_eq (.T i) (.smul .one c.val) (congrArg Units.val hY))
end Subquotient
end OAI.NumberTheory.Transcendence.Groups.RSys
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RSys.Stable ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
open Function (Injective Surjective)
variable {n m R : Type*} [CommRing R] [Fintype n]
variable {A B : Matrix n n R} {S T : Submodule R (n → R)}
lemma matStable_iff_le_comap :
    MatStable A S ↔ S ≤ S.comap A.mulVecLin := .rfl
lemma matStable_iff_map_le :
    MatStable A S ↔ S.map A.mulVecLin ≤ S :=
  matStable_iff_le_comap.trans Submodule.map_le_iff_le_comap.symm
lemma MatStable.map_le (h : MatStable A S) : S.map A.mulVecLin ≤ S :=
  matStable_iff_map_le.mp h
lemma MatStable.le_comap (h : MatStable A S) : S ≤ S.comap A.mulVecLin := h
lemma MatStable.mem (h : MatStable A S) {v : n → R} (hv : v ∈ S) : A *ᵥ v ∈ S := h hv
lemma MatStable.mul (h : MatStable A S) (h' : MatStable B S) :
    MatStable (A * B) S :=
  fun v hv => (mulVec_mulVec v A B) ▸ h (h' hv)
lemma MatStable.add (h : MatStable A S) (h' : MatStable B S) :
    MatStable (A + B) S := by
  intro v hv
  rw [add_mulVec]
  exact S.add_mem (h hv) (h' hv)
lemma MatStable.smul (h : MatStable A S) (r : R) :
    MatStable (r • A) S := by
  intro v hv
  rw [smul_mulVec]
  exact S.smul_mem r (h hv)
lemma matStable_one [DecidableEq n] : MatStable 1 S := by
  intro v hv
  rwa [one_mulVec]
lemma matStable_zero : MatStable 0 S := by
  intro v _
  rw [zero_mulVec]
  exact S.zero_mem
public def matStabilizer [DecidableEq n] (S : Submodule R (n → R)) :
    Subalgebra R (Matrix n n R) where
  carrier := {A | MatStable A S}
  add_mem' := MatStable.add
  mul_mem' := MatStable.mul
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact matStable_one.smul r
lemma mem_matStabilizer [DecidableEq n] : A ∈ matStabilizer S ↔ MatStable A S := .rfl
lemma matStable_top : MatStable A ⊤ := fun _ _ => trivial
lemma matStable_bot : MatStable A ⊥ :=
  Module.End.invtSubmodule.bot_mem A.mulVecLin
lemma MatStable.inf (h : MatStable A S) (h' : MatStable A T) :
    MatStable A (S ⊓ T) :=
  Module.End.invtSubmodule.inf_mem (f := A.mulVecLin) h h'
lemma MatStable.sup (h : MatStable A S) (h' : MatStable A T) :
    MatStable A (S ⊔ T) :=
  Module.End.invtSubmodule.sup_mem (f := A.mulVecLin) h h'
lemma MatStable.iInf {ι : Sort*} {U : ι → Submodule R (n → R)}
    (h : ∀ i, MatStable A (U i)) : MatStable A (⨅ i, U i) := by
  rw [matStable_iff_map_le]
  exact le_iInf fun i => (Submodule.map_mono (iInf_le U i)).trans (h i).map_le
lemma MatStable.iSup {ι : Sort*} {U : ι → Submodule R (n → R)}
    (h : ∀ i, MatStable A (U i)) : MatStable A (⨆ i, U i) := by
  rw [matStable_iff_le_comap]
  exact iSup_le fun i => (h i).le_comap.trans (Submodule.comap_mono (le_iSup U i))
lemma matStable_span_iff {s : Set (n → R)} :
    MatStable A (Submodule.span R s) ↔ ∀ v ∈ s, A *ᵥ v ∈ Submodule.span R s := by
  rw [matStable_iff_le_comap, Submodule.span_le]
  exact ⟨fun h _ hv => h hv, fun h _ hv => h _ hv⟩
lemma matStable_span_singleton_iff {v : n → R} :
    MatStable A (R ∙ v) ↔ A *ᵥ v ∈ R ∙ v := by
  simp only [matStable_span_iff, Set.mem_singleton_iff, forall_eq]
section
variable [Fintype m] {C : Matrix m m R} {f : Matrix m n R}
variable {U : Submodule R (m → R)}
lemma MatStable.map (h : MatStable A S) (hf : f * A = C * f) :
    MatStable C (S.map f.mulVecLin) := by
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨_, h hv, msq_mulVec hf v⟩
lemma MatStable.comap (h : MatStable C U) (hf : f * A = C * f) :
    MatStable A (U.comap f.mulVecLin) := by
  intro v hv
  change f *ᵥ A *ᵥ v ∈ U
  rw [msq_mulVec hf]
  exact h hv
lemma matStable_range_iff :
    MatStable C f.mulVecLin.range ↔
      (C * f).mulVecLin.range ≤ f.mulVecLin.range := by
  rw [matStable_iff_map_le, mat_range_mul]
omit [Fintype m] in
lemma matStable_ker_iff :
    MatStable A f.mulVecLin.ker ↔
      f.mulVecLin.ker ≤ (f * A).mulVecLin.ker := by
  rw [matStable_iff_le_comap, mat_ker_mul]
lemma matStable_range (h : f * A = C * f) :
    MatStable C f.mulVecLin.range := by
  rw [matStable_range_iff, ← h]
  exact mat_range_mul_le ..
lemma matStable_ker (h : f * A = C * f) :
    MatStable A f.mulVecLin.ker := by
  rw [matStable_ker_iff, h]
  exact mat_le_ker_mul ..
lemma matStable_range_iff_exists :
    MatStable C f.mulVecLin.range ↔ ∃ A : Matrix n n R, f * A = C * f :=
  ⟨fun h => mat_range_lift (matStable_range_iff.mp h),
    fun ⟨_, h⟩ => matStable_range h⟩
lemma matStable_ker_iff_exists (hf : Surjective f.mulVec) :
    MatStable A f.mulVecLin.ker ↔ ∃ C : Matrix m m R, f * A = C * f := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := mat_ker_desc hf (matStable_ker_iff.mp h)
    exact ⟨C, hC.symm⟩
  · rintro ⟨_, h⟩
    exact matStable_ker h
end
section
variable [DecidableEq n] {g : GL n R}
lemma MatStable.inv (h : MatStable g.val S) : MatStable (g⁻¹).val S := by
  let f := S.mapQ S g.val.mulVecLin h.le_comap
  have hf (v) : f (S.mkQ ((g⁻¹).val *ᵥ v)) = S.mkQ v :=
    congrArg (⇑S.mkQ) (gl_mulVec_inv_cancel g v)
  have hi : Injective f := by
    apply OrzechProperty.injective_of_surjective_endomorphism
    intro w
    obtain ⟨v, rfl⟩ := S.mkQ_surjective w
    exact ⟨_, hf v⟩
  intro v hv
  rw [← S.ker_mkQ, LinearMap.mem_ker] at hv ⊢
  exact hi (by rw [hf, hv, map_zero])
lemma MatStable.mem_iff (h : MatStable g.val S) {v : n → R} :
    g.val *ᵥ v ∈ S ↔ v ∈ S :=
  ⟨fun hv => gl_inv_mulVec_cancel g v ▸ h.inv hv, fun hv => h hv⟩
lemma MatStable.comap_eq (h : MatStable g.val S) :
    S.comap g.val.mulVecLin = S :=
  Submodule.ext fun _ => h.mem_iff
lemma MatStable.glSub_eq (h : MatStable g.val S) :
    glSub g S = S :=
  (glSub_eq_comap g S).trans h.inv.comap_eq
lemma MatStable.map_eq (h : MatStable g.val S) :
    S.map g.val.mulVecLin = S := h.glSub_eq
lemma matStable_iff_glSub :
    MatStable g.val S ↔ glSub g S = S :=
  ⟨fun h => h.glSub_eq, fun h => matStable_iff_map_le.mpr h.le⟩
open scoped Pointwise
lemma glSub_eq_smul (g : GL n R) (S : Submodule R (n → R)) :
    glSub g S = g • S := rfl
public def glSubStabilizer (S : Submodule R (n → R)) : Subgroup (GL n R) :=
  MulAction.stabilizer _ S
lemma mem_glSubStabilizer :
    g ∈ glSubStabilizer S ↔ MatStable g.val S :=
  matStable_iff_glSub.symm
end
lemma exists_gl_of_range_eq [DecidableEq n]
    {i j : Matrix m n R} (hi : Injective i.mulVec) (hj : Injective j.mulVec)
    (h : i.mulVecLin.range = j.mulVecLin.range) :
    ∃ a : GL n R, i * a.val = j := by
  obtain ⟨A, hA⟩ := mat_range_lift h.ge
  obtain ⟨B, hB⟩ := mat_range_lift h.le
  refine ⟨⟨A, B, mat_cancel_left hi ?_, mat_cancel_left hj ?_⟩, hA⟩
  · rw [← Matrix.mul_assoc, hA, hB, Matrix.mul_one]
  · rw [← Matrix.mul_assoc, hB, hA, Matrix.mul_one]
variable [Fintype m] [DecidableEq m]
lemma exists_gl_of_ker_eq {p q : Matrix m n R}
    (hp : Surjective p.mulVec) (hq : Surjective q.mulVec)
    (h : p.mulVecLin.ker = q.mulVecLin.ker) :
    ∃ b : GL m R, b.val * p = q := by
  obtain ⟨A, hA⟩ := mat_ker_desc hp h.le
  obtain ⟨B, hB⟩ := mat_ker_desc hq h.ge
  refine ⟨⟨A, B, mat_cancel_right hq ?_, mat_cancel_right hp ?_⟩, hA⟩
  · rw [Matrix.mul_assoc, hB, hA, Matrix.one_mul]
  · rw [Matrix.mul_assoc, hA, hB, Matrix.one_mul]
variable [DecidableEq n] {f f' : Matrix m n R} {a : GL n R} {b : GL m R}
lemma exists_msq_of_glSub_range (hi : Injective f.mulVec) (hi' : Injective f'.mulVec)
    (h : glSub b f.mulVecLin.range = f'.mulVecLin.range) :
    ∃ a : GL n R, f' * a.val = b.val * f :=
  exists_gl_of_range_eq hi' (minj_mul (minj_gl b) hi) (by rw [mat_range_mul]; exact h.symm)
lemma exists_msq_of_glSub_ker (hs : Surjective f.mulVec) (hs' : Surjective f'.mulVec)
    (h : glSub a f.mulVecLin.ker = f'.mulVecLin.ker) :
    ∃ b : GL m R, f' * a.val = b.val * f := by
  have he : f.mulVecLin.ker = (f' * a.val).mulVecLin.ker := by
    rw [mat_ker_mul, ← h]
    exact ((glSub a).symm_apply_apply _).symm
  obtain ⟨b, hb⟩ := exists_gl_of_ker_eq hs (msurj_mul hs' (msurj_gl a)) he
  exact ⟨b, hb.symm⟩
lemma MatStable.lift_gl (h : MatStable b.val f.mulVecLin.range)
    (hi : Injective f.mulVec) :
    ∃ a : GL n R, f * a.val = b.val * f :=
  exists_msq_of_glSub_range hi hi h.glSub_eq
lemma MatStable.desc_gl (h : MatStable a.val f.mulVecLin.ker)
    (hs : Surjective f.mulVec) :
    ∃ b : GL m R, f * a.val = b.val * f :=
  exists_msq_of_glSub_ker hs hs h.glSub_eq
variable {G : Type*} [Monoid G]
lemma exists_lift_gl (ρ : G →* GL m R)
    (hi : Injective f.mulVec) (h : ∀ g, MatStable (ρ g).val f.mulVecLin.range) :
    ∃ σ : G →* GL n R, ∀ g, f * (σ g).val = (ρ g).val * f := by
  choose σ hσ using fun g => (h g).lift_gl hi
  refine ⟨{ toFun := σ, map_one' := ?_, map_mul' := ?_ }, hσ⟩
  · refine Units.ext (mat_cancel_left hi ?_)
    rw [hσ, map_one, Units.val_one, Units.val_one, Matrix.one_mul, Matrix.mul_one]
  · intro g g'
    refine Units.ext (mat_cancel_left hi ?_)
    rw [hσ, map_mul, Units.val_mul, Units.val_mul]
    exact (msq_mul (hσ _) (hσ _)).symm
lemma exists_desc_gl (ρ : G →* GL n R)
    (hs : Surjective f.mulVec) (h : ∀ g, MatStable (ρ g).val f.mulVecLin.ker) :
    ∃ σ : G →* GL m R, ∀ g, f * (ρ g).val = (σ g).val * f := by
  choose σ hσ using fun g => (h g).desc_gl hs
  refine ⟨{ toFun := σ, map_one' := ?_, map_mul' := ?_ }, hσ⟩
  · refine Units.ext (mat_cancel_right hs ?_)
    rw [← hσ, map_one, Units.val_one, Units.val_one, Matrix.one_mul, Matrix.mul_one]
  · intro g g'
    refine Units.ext (mat_cancel_right hs ?_)
    rw [← hσ, map_mul, Units.val_mul, Units.val_mul]
    exact msq_mul (hσ _) (hσ _)
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RSys.TateDefs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
section matrix
variable {R n : Type*} [CommRing R] [DecidableEq n] [Fintype n]
public def gl1 : GL Unit R ≃* Rˣ :=
  Units.mapEquiv Matrix.uniqueRingEquiv.toMulEquiv
lemma gl1_val (g : GL Unit R) : (gl1 g).val = g.val () () := rfl
lemma gl1_symm_val (a : Rˣ) : (gl1.symm a).val () () = a.val := rfl
lemma gl1_eq_det (g : GL Unit R) : gl1 g = g.det :=
  Units.ext (Matrix.det_unique g.val).symm
@[simp] lemma gl1_smul (a : Rˣ) (g : GL Unit R) :
    gl1 (a • g) = a * gl1 g := Units.ext rfl
@[simp] lemma gl1_scalar (a : Rˣ) : gl1 (GeneralLinearGroup.scalar Unit a) = a :=
  Units.ext (Matrix.diagonal_apply_eq (fun _ => a.val) ())
lemma gl1_symm_eq_scalar (a : Rˣ) : gl1.symm a = GeneralLinearGroup.scalar Unit a :=
  gl1.injective (by simp)
lemma gl1_smul_eq (g h : GL Unit R) : gl1 g • h = g * h :=
  gl1.injective (by simp)
lemma gl_unit_comm (g h : GL Unit R) : g * h = h * g :=
  gl1.injective (by simp [mul_comm])
lemma gl_smul_val (a : Rˣ) (g : GL n R) : (a • g).val = a.val • g.val := rfl
lemma gl_smul_inv_val (a : Rˣ) (g : GL n R) :
    ((a • g)⁻¹).val = (a⁻¹).val • (g⁻¹).val := rfl
lemma gl_smul_inv (a : Rˣ) (g : GL n R) : (a • g)⁻¹ = a⁻¹ • g⁻¹ := Units.ext rfl
lemma gl_smul_mul (a : Rˣ) (g h : GL n R) : a • g * h = a • (g * h) :=
  Units.ext (smul_mul_assoc a g.val h.val)
lemma gl_mul_smul (a : Rˣ) (g h : GL n R) : g * a • h = a • (g * h) :=
  Units.ext (_root_.mul_smul_comm a g.val h.val)
lemma gl_smul_mul_smul (a : Rˣ) (g : GL n R) (b : Rˣ) (h : GL n R) :
    a • g * b • h = (a * b) • (g * h) := by
  rw [gl_smul_mul, gl_mul_smul, mul_smul]
lemma gl_smul_eq_scalar (a : Rˣ) (g : GL n R) :
    a • g = GeneralLinearGroup.scalar n a * g :=
  Units.ext (Algebra.smul_def a.val g.val)
lemma gl_smul_zpow (a : Rˣ) (g : GL n R) (z : ℤ) :
    (a • g) ^ z = (a ^ z) • (g ^ z) := by
  rw [gl_smul_eq_scalar, gl_smul_eq_scalar, map_zpow,
    Commute.mul_zpow (GeneralLinearGroup.scalar_commute ..)]
lemma gl1_smul_eq_reindex (t : GL Unit R) (g : GL n R) :
    gl1 t • g = glReindex (Equiv.prodPUnit n) (glTens (g, t)) := by
  ext i j
  exact _root_.mul_comm (t.val () ()) (g.val i j)
lemma glDual_unit (g : GL Unit R) : glDual g = g⁻¹ := Units.ext rfl
lemma glDual_smul (a : Rˣ) (g : GL n R) : glDual (a • g) = a⁻¹ • glDual g := Units.ext rfl
variable {m : Type*} [DecidableEq m] [Fintype m]
lemma glSum_smul (a : Rˣ) (g : GL n R) (h : GL m R) :
    glSum (a • g, a • h) = a • glSum (g, h) := by
  rw [Units.ext_iff, glSum_val, gl_smul_val _ (glSum _), glSum_val, fromBlocks_smul,
    smul_zero, smul_zero]
  rfl
lemma glTens_smul_left (a : Rˣ) (g : GL n R) (h : GL m R) :
    glTens (a • g, h) = a • glTens (g, h) :=
  Units.ext (smul_kronecker a g.val h.val)
lemma glTens_smul_right (a : Rˣ) (g : GL n R) (h : GL m R) :
    glTens (g, a • h) = a • glTens (g, h) :=
  Units.ext (kronecker_smul a g.val h.val)
lemma glReindex_smul (e : n ≃ m) (a : Rˣ) (g : GL n R) :
    glReindex e (a • g) = a • glReindex e g := rfl
variable {S : Type*} [CommRing S]
lemma gl1_map (σ : R →+* S) (t : GL Unit R) :
    gl1 (GeneralLinearGroup.map σ t) = Units.map σ.toMonoidHom (gl1 t) := rfl
lemma gl_map_smul (σ : R →+* S) (a : Rˣ) (g : GL n R) :
    GeneralLinearGroup.map σ (a • g) = Units.map σ.toMonoidHom a • GeneralLinearGroup.map σ g := by
  rw [gl_smul_eq_scalar, map_mul, GeneralLinearGroup.map_scalar, ← gl_smul_eq_scalar]
  rfl
end matrix
namespace RSys
variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable (X : RSys K I n) (Y : RSys K I m) (t t' : RSys K I Unit)
public def lineTwist : RSys K I n where
  P := gl1 t.P • X.P
  T i := gl1 (t.T i) • X.T i
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.lineTwist_P.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (t : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I Unit), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.lineTwist.{_su0} X t)) (HSMul.hSMul.{0, 0, 0} (OAI.NumberTheory.Transcendence.Groups.gl1.{0} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} t)) (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} X)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.lineTwist_T.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (t : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I Unit) (i : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.lineTwist.{_su0} X t) i) (HSMul.hSMul.{0, 0, 0} (OAI.NumberTheory.Transcendence.Groups.gl1.{0} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} t i)) (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} X i)) := by intros; rfl
public def linePow (a : ℤ) : RSys K I Unit where
  P := t.P ^ a
  T i := t.T i ^ a
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.linePow_P.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} (t : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I Unit) (a : ℤ), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.linePow.{_su0} t a)) (HPow.hPow.{0, 0, 0} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} t) a) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.linePow_T.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} (t : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I Unit) (a : ℤ) (i : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.linePow.{_su0} t a) i) (HPow.hPow.{0, 0, 0} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} t i) a) := by intros; rfl
public def tateTwist (a : ℤ) : RSys K I n := X.lineTwist (t.linePow a)
@[simp] lemma tateTwist_P (a : ℤ) : (X.tateTwist t a).P = (gl1 t.P ^ a) • X.P := by
  rw [tateTwist, lineTwist_P, linePow_P, map_zpow]
@[simp] lemma tateTwist_T (a : ℤ) (i : I) :
    (X.tateTwist t a).T i = (gl1 (t.T i) ^ a) • X.T i := by
  rw [tateTwist, lineTwist_T, linePow_T, map_zpow]
lemma lineTwist_eq_tens :
    X.lineTwist t = (X.tens t).reindex (Equiv.prodPUnit n) :=
  RSys.ext (gl1_smul_eq_reindex ..) (funext fun _ => gl1_smul_eq_reindex ..)
lemma lineTwist_comm : t.lineTwist t' = t'.lineTwist t := by
  simp only [RSys.ext_iff, funext_iff, lineTwist_P, lineTwist_T, gl1_smul_eq, gl_unit_comm,
    implies_true, and_self]
@[simp] lemma lineTwist_unit : X.lineTwist (unit K I) = X := by
  simp [RSys.ext_iff, funext_iff]
@[simp] lemma unit_lineTwist : (unit K I).lineTwist t = t := by
  rw [lineTwist_comm, lineTwist_unit]
lemma lineTwist_assoc :
    (X.lineTwist t).lineTwist t' = X.lineTwist (t.lineTwist t') := by
  simp [RSys.ext_iff, funext_iff, mul_smul]
@[simp] lemma lineTwist_dual_self : t.lineTwist t.dual = unit K I := by
  simp [RSys.ext_iff, funext_iff, gl1_smul_eq, glDual_unit, -map_inv]
@[simp] lemma lineTwist_lineTwist_dual : (X.lineTwist t).lineTwist t.dual = X := by
  rw [lineTwist_assoc, lineTwist_dual_self, lineTwist_unit]
@[simp] lemma linePow_zero : t.linePow 0 = unit K I := by simp [RSys.ext_iff, funext_iff]
@[simp] lemma linePow_one : t.linePow 1 = t := by simp [RSys.ext_iff, funext_iff]
lemma linePow_neg (a : ℤ) : t.linePow (-a) = (t.linePow a).dual := by
  simp [RSys.ext_iff, funext_iff, glDual_unit]
@[simp] lemma linePow_neg_one : t.linePow (-1) = t.dual := by rw [linePow_neg, linePow_one]
lemma linePow_add (a b : ℤ) : t.linePow (a + b) = (t.linePow a).lineTwist (t.linePow b) := by
  rw [lineTwist_comm]
  simp [RSys.ext_iff, funext_iff, _root_.zpow_add, gl1_smul_eq, -map_zpow]
lemma linePow_mul (a b : ℤ) : t.linePow (a * b) = (t.linePow a).linePow b := by
  simp [RSys.ext_iff, funext_iff, _root_.zpow_mul]
lemma tateTwist_add (a b : ℤ) :
    X.tateTwist t (a + b) = (X.tateTwist t a).tateTwist t b := by
  rw [tateTwist, linePow_add, ← lineTwist_assoc, tateTwist, tateTwist]
@[simp] lemma tateTwist_zero : X.tateTwist t 0 = X := by
  rw [tateTwist, linePow_zero, lineTwist_unit]
lemma tateTwist_one : X.tateTwist t 1 = X.lineTwist t := by rw [tateTwist, linePow_one]
@[simp] lemma unit_tateTwist (a : ℤ) : (unit K I).tateTwist t a = t.linePow a :=
  unit_lineTwist ..
lemma tateTwist_dual (a : ℤ) : X.tateTwist t.dual a = X.tateTwist t (-a) := by
  rw [tateTwist, tateTwist, ← linePow_neg_one, ← linePow_mul, neg_one_mul]
@[simp] lemma tateTwist_tateTwist_neg (a : ℤ) :
    (X.tateTwist t a).tateTwist t (-a) = X := by
  rw [← tateTwist_add, add_neg_cancel, tateTwist_zero]
@[simp] lemma tateTwist_neg_tateTwist (a : ℤ) :
    (X.tateTwist t (-a)).tateTwist t a = X := by
  rw [← tateTwist_add, neg_add_cancel, tateTwist_zero]
lemma dual_lineTwist : (X.lineTwist t).dual = X.dual.lineTwist t.dual := by
  simp [RSys.ext_iff, funext_iff, glDual_smul, glDual_unit]
lemma dual_tateTwist (a : ℤ) :
    (X.tateTwist t a).dual = X.dual.tateTwist t (-a) := by
  rw [tateTwist, dual_lineTwist, tateTwist, linePow_neg]
lemma sum_lineTwist : (X.lineTwist t).sum (Y.lineTwist t) = (X.sum Y).lineTwist t :=
  RSys.ext (glSum_smul ..) (funext fun _ => glSum_smul ..)
lemma tens_lineTwist_left : (X.lineTwist t).tens Y = (X.tens Y).lineTwist t :=
  RSys.ext (glTens_smul_left ..) (funext fun _ => glTens_smul_left ..)
lemma tens_lineTwist_right : X.tens (Y.lineTwist t) = (X.tens Y).lineTwist t :=
  RSys.ext (glTens_smul_right ..) (funext fun _ => glTens_smul_right ..)
lemma tens_lineTwist :
    (X.lineTwist t).tens (Y.lineTwist t') = (X.tens Y).lineTwist (t.lineTwist t') := by
  rw [tens_lineTwist_right, tens_lineTwist_left, lineTwist_assoc]
lemma sum_tateTwist (a : ℤ) :
    (X.tateTwist t a).sum (Y.tateTwist t a) = (X.sum Y).tateTwist t a :=
  sum_lineTwist ..
lemma tens_tateTwist_left (a : ℤ) :
    (X.tateTwist t a).tens Y = (X.tens Y).tateTwist t a :=
  tens_lineTwist_left ..
lemma tens_tateTwist_right (a : ℤ) :
    X.tens (Y.tateTwist t a) = (X.tens Y).tateTwist t a :=
  tens_lineTwist_right ..
lemma tens_tateTwist (a b : ℤ) :
    (X.tateTwist t a).tens (Y.tateTwist t b) = (X.tens Y).tateTwist t (a + b) := by
  rw [tens_tateTwist_right, tens_tateTwist_left, tateTwist_add]
@[simp] lemma lineTwist_dR (f : Matrix m n ℂ) :
    (X.lineTwist t).dR (Y.lineTwist t) f = X.dR Y f := by
  rw [dR, dR, lineTwist_P, lineTwist_P, Units.val_smul, gl_smul_inv, Units.val_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, inv_smul_smul]
@[simp] lemma tateTwist_dR (a : ℤ) (f : Matrix m n ℂ) :
    (X.tateTwist t a).dR (Y.tateTwist t a) f = X.dR Y f :=
  lineTwist_dR ..
section
variable {X Y}
lemma IsHom.lineTwist {f : Matrix m n ℂ} (h : X.IsHom Y f) :
    (X.lineTwist t).IsHom (Y.lineTwist t) f where
  rat := h.rat
  rat_dR := by rw [lineTwist_dR]; exact h.rat_dR
  comm i := by
    rw [lineTwist_T, lineTwist_T, gl_smul_val, gl_smul_val, Matrix.mul_smul, Matrix.smul_mul,
      h.comm]
lemma IsHom.tateTwist {f : Matrix m n ℂ} (h : X.IsHom Y f) (a : ℤ) :
    (X.tateTwist t a).IsHom (Y.tateTwist t a) f :=
  h.lineTwist _
lemma Subquotient.lineTwist (h : X.Subquotient Y) :
    (X.lineTwist t).Subquotient (Y.lineTwist t) := by
  obtain ⟨u, Z, i, p, him, hii, hpm, hps⟩ := h
  exact ⟨u, Z.lineTwist t, i, p, him.lineTwist t, hii, hpm.lineTwist t, hps⟩
lemma Subquotient.tateTwist (h : X.Subquotient Y) (a : ℤ) :
    (X.tateTwist t a).Subquotient (Y.tateTwist t a) :=
  h.lineTwist _
end
lemma lineTwist_isHom (f : Matrix m n ℂ) :
    (X.lineTwist t).IsHom (Y.lineTwist t) f ↔ X.IsHom Y f :=
  ⟨fun h => by simpa using h.lineTwist t.dual, fun h => h.lineTwist _⟩
lemma tateTwist_isHom (a : ℤ) (f : Matrix m n ℂ) :
    (X.tateTwist t a).IsHom (Y.tateTwist t a) f ↔ X.IsHom Y f :=
  lineTwist_isHom ..
lemma lineTwist_subquotient :
    (X.lineTwist t).Subquotient (Y.lineTwist t) ↔ X.Subquotient Y :=
  ⟨fun h => by simpa using h.lineTwist t.dual, fun h => h.lineTwist _⟩
lemma tateTwist_subquotient (a : ℤ) :
    (X.tateTwist t a).Subquotient (Y.tateTwist t a) ↔ X.Subquotient Y :=
  lineTwist_subquotient ..
@[simp] lemma lineTwist_dRSub (U : Submodule ℂ (n → ℂ)) :
    (X.lineTwist t).dRSub U = X.dRSub U := by
  rw [dRSub, dRSub, lineTwist_P, gl_smul_val]
  change Submodule.map (Matrix.toLin' _) U = _
  rw [map_smul]
  exact Submodule.map_smul _ _ _ (Units.ne_zero _)
@[simp] lemma tateTwist_dRSub (a : ℤ) (U : Submodule ℂ (n → ℂ)) :
    (X.tateTwist t a).dRSub U = X.dRSub U :=
  lineTwist_dRSub ..
variable {X} in
lemma IsSub.lineTwist {U : Submodule ℂ (n → ℂ)} (h : X.IsSub U) :
    (X.lineTwist t).IsSub U where
  defined := h.defined
  defined_dR := by rw [lineTwist_dRSub]; exact h.defined_dR
  stable i _ hv := by
    rw [lineTwist_T, gl_smul_val, smul_mulVec]
    exact U.smul_mem _ (h.stable i hv)
variable {X} in
lemma IsSub.tateTwist {U : Submodule ℂ (n → ℂ)} (h : X.IsSub U) (a : ℤ) :
    (X.tateTwist t a).IsSub U :=
  h.lineTwist _
lemma lineTwist_isSub (U : Submodule ℂ (n → ℂ)) :
    (X.lineTwist t).IsSub U ↔ X.IsSub U :=
  ⟨fun h => by simpa using h.lineTwist t.dual, fun h => h.lineTwist _⟩
lemma tateTwist_isSub (a : ℤ) (U : Submodule ℂ (n → ℂ)) :
    (X.tateTwist t a).IsSub U ↔ X.IsSub U :=
  lineTwist_isSub ..
end RSys
end OAI.NumberTheory.Transcendence.Groups
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Coords ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
open scoped Kronecker
variable {K L m n p q r s ι : Type*}
  [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Fintype r] [Fintype s]
namespace Coord
section
variable [Semiring K]
public def of [DecidableEq m] [DecidableEq n]
    (A : Matrix m n K) (B : Matrix n m K)
    (h : A * B = 1) (h' : B * A = 1) : Coord m n K where
  mat := A
  inv := B
  mat_inv := by intro; rw [h]; congr; exact Subsingleton.elim ..
  inv_mat := by intro; rw [h']; congr; exact Subsingleton.elim ..
theorem ext {G H : Coord m n K} (h : G.mat = H.mat) : G = H := by
  classical
  have e : G.inv = H.inv := by
    rw [← Matrix.mul_one G.inv, ← H.mat_inv, ← Matrix.mul_assoc, ← h,
        inv_mat, Matrix.one_mul]
  cases G; cases H
  exact Coord.mk.injEq .. |>.mpr ⟨h, e⟩
variable (G : Coord m n K)
@[simp] theorem symm_mat : G.symm.mat = G.inv := rfl
@[simp] theorem symm_inv : G.symm.inv = G.mat := rfl
@[simp] theorem symm_symm : G.symm.symm = G := rfl
theorem comp_mat (H : Coord n p K) :
    (G.comp H).mat = G.mat * H.mat := rfl
theorem comp_inv (H : Coord n p K) :
    (G.comp H).inv = H.inv * G.inv := rfl
theorem comp_symm_eq (H : Coord n p K) :
    (G.comp H).symm = H.symm.comp G.symm := rfl
theorem comp_assoc (H : Coord n p K) (J : Coord p q K) :
    (G.comp H).comp J = G.comp (H.comp J) :=
  ext (Matrix.mul_assoc ..)
variable (K) in
public def perm (e : n ≃ m) : Coord m n K where
  mat := basisMap K e
  inv := basisMap K e.symm
  mat_inv := by intro; rw [← basisMap_comp]; simp
  inv_mat := by intro; rw [← basisMap_comp]; simp
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.perm_mat.{_su0, _su1, _su2} : ∀ {K : Type _su0} {m : Type _su1} {n : Type _su2} [inst : Fintype.{_su1} m] [inst_1 : Fintype.{_su2} n] [inst_2 : Semiring.{_su0} K] (e : Equiv.{_su2 + 1, _su1 + 1} n m), Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su1, _su2, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.perm.{_su0, _su1, _su2} K e)) (OAI.NumberTheory.Transcendence.MatrixApprox.basisMap.{_su1, _su2, _su0} K ⇑e) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.perm_inv.{_su0, _su1, _su2} : ∀ {K : Type _su0} {m : Type _su1} {n : Type _su2} [inst : Fintype.{_su1} m] [inst_1 : Fintype.{_su2} n] [inst_2 : Semiring.{_su0} K] (e : Equiv.{_su2 + 1, _su1 + 1} n m), Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su1, _su2, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.perm.{_su0, _su1, _su2} K e)) (OAI.NumberTheory.Transcendence.MatrixApprox.basisMap.{_su2, _su1, _su0} K ⇑(Equiv.symm.{_su2 + 1, _su1 + 1} e)) := by intros; rfl
variable (K m) in
public def refl : Coord m m K := perm K (.refl _)
@[simp]
theorem perm_symm (e : n ≃ m) : (perm K e).symm = perm K e.symm := rfl
theorem perm_trans (e : n ≃ m) (f : m ≃ p) :
    perm K (e.trans f) = (perm K f).comp (perm K e) :=
  ext (basisMap_comp K f e)
@[simp] theorem refl_mat [DecidableEq m] : (refl K m).mat = 1 := basisMap_id _
@[simp] theorem refl_inv [DecidableEq m] : (refl K m).inv = 1 := basisMap_id _
@[simp] theorem refl_symm : (refl K m).symm = refl K m := rfl
@[simp] theorem refl_comp : (refl K m).comp G = G := by
  classical
  apply ext; rw [comp_mat, refl_mat, Matrix.one_mul]
@[simp] theorem comp_refl : G.comp (refl K n) = G := by
  classical
  apply ext; rw [comp_mat, refl_mat, Matrix.mul_one]
@[simp] theorem comp_symm : G.comp G.symm = refl K m := by
  classical
  apply ext; rw [comp_mat, symm_mat, mat_inv, refl_mat]
@[simp] theorem symm_comp : G.symm.comp G = refl K n := G.symm.comp_symm
variable (H : Coord p q K)
theorem comp_change (G' : Coord n r K) (H' : Coord q s K)
    (A : Matrix r s K) :
    (G.comp G').change (H.comp H') A = G.change H (G'.change H' A) := by
  simp only [change, comp_mat, comp_inv, Matrix.mul_assoc]
@[simp] theorem refl_change (A : Matrix m n K) :
    (refl K m).change (refl K n) A = A := by
  classical
  simp [change]
@[simp] theorem change_symm_change (A : Matrix m p K) :
    G.change H (G.symm.change H.symm A) = A := by
  rw [← comp_change, comp_symm, comp_symm, refl_change]
@[simp] theorem symm_change_change (A : Matrix n q K) :
    G.symm.change H.symm (G.change H A) = A :=
  G.symm.change_symm_change H.symm A
theorem change_eq_iff (A : Matrix n q K) (B : Matrix m p K) :
    G.change H A = B ↔ A = G.symm.change H.symm B := by
  constructor <;> rintro rfl <;> simp
theorem change_mul_mat (A : Matrix n q K) :
    G.change H A * H.mat = G.mat * A := by
  classical
  rw [change, Matrix.mul_assoc, inv_mat, Matrix.mul_one]
theorem change_eq_iff_comm (A : Matrix n q K) (B : Matrix m p K) :
    G.change H A = B ↔ G.mat * A = B * H.mat := by
  classical
  constructor
  · rintro rfl; rw [change_mul_mat]
  · intro h; rw [change, h, Matrix.mul_assoc, mat_inv, Matrix.mul_one]
theorem perm_change (e : n ≃ m) (f : q ≃ p) (A : Matrix n q K) :
    (perm K e).change (perm K f) A = reindex e f A := by
  rw [change, perm_mat, perm_inv, basisMap_mul, mul_basisMap]
  rfl
@[simp]
theorem change_one [DecidableEq m] [DecidableEq n] :
    G.change G 1 = 1 := by simp [change]
theorem change_mul (J : Coord r s K) (A : Matrix n q K) (B : Matrix q s K) :
    G.change J (A * B) = G.change H A * H.change J B := by
  rw [change_eq_iff_comm, Matrix.mul_assoc, change_mul_mat, ← Matrix.mul_assoc _ _ B,
      ← Matrix.mul_assoc, change_mul_mat]
theorem change_list_prod [DecidableEq m] [DecidableEq n] (l : List ι)
    (A : ι → Matrix n n K) :
    G.change G (l.map A).prod = (l.map fun i => G.change G (A i)).prod := by
  induction l with
  | nil => simp
  | cons i l ih => rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
                        G.change_mul G, ih]
@[simp] theorem change_zero : G.change H 0 = 0 := by simp [change]
theorem change_add (A B : Matrix n q K) :
    G.change H (A + B) = G.change H A + G.change H B := by
  simp only [change, Matrix.mul_add, Matrix.add_mul]
theorem change_sum (t : Finset ι) (A : ι → Matrix n q K) :
    G.change H (∑ i ∈ t, A i) = ∑ i ∈ t, G.change H (A i) := by
  simp only [change, Matrix.mul_sum, Matrix.sum_mul]
variable [Semiring L] {F : Type*} [FunLike F K L] [RingHomClass F K L]
public def map (σ : F) : Coord m n L where
  mat := G.mat.map σ
  inv := G.inv.map σ
  mat_inv := by intro; rw [← Matrix.map_mul, mat_inv, Matrix.map_one] <;> simp
  inv_mat := by intro; rw [← Matrix.map_mul, inv_mat, Matrix.map_one] <;> simp
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.map_mat.{_su0, _su1, _su2, _su3, _su4} : ∀ {K : Type _su0} {L : Type _su1} {m : Type _su2} {n : Type _su3} [inst : Fintype.{_su2} m] [inst_1 : Fintype.{_su3} n] [inst_2 : Semiring.{_su0} K] (G : OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su2, _su3, _su0} m n K) [inst_3 : Semiring.{_su1} L] {F : Type _su4} [inst_4 : FunLike.{_su4 + 1, _su0 + 1, _su1 + 1} F K L] [inst_5 : RingHomClass.{_su4, _su0, _su1} F K L] (σ : F), Eq.{max (max (_su1 + 1) (_su2 + 1)) (_su3 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su2, _su3, _su1} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.map.{_su0, _su1, _su2, _su3, _su4} G σ)) (Matrix.map.{_su0, _su1, _su2, _su3} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su2, _su3, _su0} G) ⇑σ) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.map_inv.{_su0, _su1, _su2, _su3, _su4} : ∀ {K : Type _su0} {L : Type _su1} {m : Type _su2} {n : Type _su3} [inst : Fintype.{_su2} m] [inst_1 : Fintype.{_su3} n] [inst_2 : Semiring.{_su0} K] (G : OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su2, _su3, _su0} m n K) [inst_3 : Semiring.{_su1} L] {F : Type _su4} [inst_4 : FunLike.{_su4 + 1, _su0 + 1, _su1 + 1} F K L] [inst_5 : RingHomClass.{_su4, _su0, _su1} F K L] (σ : F), Eq.{max (max (_su1 + 1) (_su2 + 1)) (_su3 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su2, _su3, _su1} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.map.{_su0, _su1, _su2, _su3, _su4} G σ)) (Matrix.map.{_su0, _su1, _su3, _su2} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su2, _su3, _su0} G) ⇑σ) := by intros; rfl
theorem map_change (A : Matrix n q K) (σ : F) :
    (G.change H A).map σ = (G.map σ).change (H.map σ) (A.map σ) := by
  rw [change, Matrix.map_mul, Matrix.map_mul]
  rfl
end
theorem change_msteps {R : Type} [Semiring R]
    {μ ν : ℕ → Type} [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)]
    [DecidableEq (μ 0)] [DecidableEq (ν 0)]
    (G : ∀ i, Coord (μ i) (ν i) R)
    (A : ∀ i, Matrix (ν (i+1)) (ν i) R) (k : ℕ) :
    (G k).change (G 0) (msteps A k) =
      msteps (fun i => (G (i+1)).change (G i) (A i)) k := by
  rw [change_eq_iff_comm]
  apply msteps_comm (fun i => (G i).mat)
  exact fun i _ => ((G _).change_mul_mat (G _) (A i)).symm
theorem change_sub [Ring K] (G : Coord m n K) (H : Coord p q K)
    (A B : Matrix n q K) :
    G.change H (A - B) = G.change H A - G.change H B := by
  simp only [change, Matrix.mul_sub, Matrix.sub_mul]
section
variable [CommSemiring K]
public def toLinearEquiv (G : Coord m n K) : (n → K) ≃ₗ[K] (m → K) :=
  LinearEquiv.ofLinearMap G.mat.mulVecLin G.inv.mulVecLin
    (by classical rw [← mulVecLin_mul, mat_inv, mulVecLin_one])
    (by classical rw [← mulVecLin_mul, inv_mat, mulVecLin_one])
theorem toLinearEquiv_apply (G : Coord m n K) (v : n → K) :
    G.toLinearEquiv v = G.mat *ᵥ v := rfl
public def equivLinearEquiv [DecidableEq m] [DecidableEq n] :
    Coord m n K ≃ ((n → K) ≃ₗ[K] (m → K)) where
  toFun := toLinearEquiv
  invFun f := of (LinearMap.toMatrix' f) (LinearMap.toMatrix' f.symm)
    (by rw [← LinearMap.toMatrix'_comp]; simp)
    (by rw [← LinearMap.toMatrix'_comp]; simp)
  left_inv G := ext (LinearMap.toMatrix'_toLin' G.mat)
  right_inv f := LinearEquiv.ext fun v =>
    LinearMap.congr_fun (Matrix.toLin'_toMatrix' f.toLinearMap) v
theorem card [StrongRankCondition K] (G : Coord m n K) :
    Fintype.card m = Fintype.card n := by
  simpa using G.toLinearEquiv.finrank_eq.symm
theorem change_smul (G : Coord m n K) (H : Coord p q K)
    (a : K) (A : Matrix n q K) :
    G.change H (a • A) = a • G.change H A := by
  rw [change, change, Matrix.mul_smul, Matrix.smul_mul]
public def kronecker (G : Coord m n K) (H : Coord p q K) :
    Coord (m × p) (n × q) K := by
  classical
  exact of (G.mat ⊗ₖ H.mat) (G.inv ⊗ₖ H.inv)
    (by rw [← mul_kronecker_mul, mat_inv, mat_inv, one_kronecker_one])
    (by rw [← mul_kronecker_mul, inv_mat, inv_mat, one_kronecker_one])
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.kronecker_mat.{_su0, _su1, _su2, _su3, _su4} : ∀ {K : Type _su0} {m : Type _su1} {n : Type _su2} {p : Type _su3} {q : Type _su4} [inst : Fintype.{_su1} m] [inst_1 : Fintype.{_su2} n] [inst_2 : Fintype.{_su3} p] [inst_3 : Fintype.{_su4} q] [inst_4 : CommSemiring.{_su0} K] (G : OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su1, _su2, _su0} m n K) (H : OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su3, _su4, _su0} p q K), Eq.{max (max (max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)) (_su3 + 1)) (_su4 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{max _su1 _su3, max _su2 _su4, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.kronecker.{_su0, _su1, _su2, _su3, _su4} G H)) (Matrix.kroneckerMap.{_su0, _su0, _su0, _su1, _su2, _su3, _su4} (fun x1 x2 => HMul.hMul.{_su0, _su0, _su0} x1 x2) (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su1, _su2, _su0} G) (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su3, _su4, _su0} H)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.kronecker_inv.{_su0, _su1, _su2, _su3, _su4} : ∀ {K : Type _su0} {m : Type _su1} {n : Type _su2} {p : Type _su3} {q : Type _su4} [inst : Fintype.{_su1} m] [inst_1 : Fintype.{_su2} n] [inst_2 : Fintype.{_su3} p] [inst_3 : Fintype.{_su4} q] [inst_4 : CommSemiring.{_su0} K] (G : OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su1, _su2, _su0} m n K) (H : OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su3, _su4, _su0} p q K), Eq.{max (max (max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)) (_su3 + 1)) (_su4 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{max _su1 _su3, max _su2 _su4, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.kronecker.{_su0, _su1, _su2, _su3, _su4} G H)) (Matrix.kroneckerMap.{_su0, _su0, _su0, _su2, _su1, _su4, _su3} (fun x1 x2 => HMul.hMul.{_su0, _su0, _su0} x1 x2) (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su1, _su2, _su0} G) (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su3, _su4, _su0} H)) := by intros; rfl
theorem kronecker_change {t u : Type*} [Fintype t] [Fintype u]
    (G : Coord m n K) (H : Coord p q K)
    (J : Coord r s K) (I : Coord t u K)
    (A : Matrix n s K) (B : Matrix q u K) :
    (G.kronecker H).change (J.kronecker I) (A ⊗ₖ B) =
      G.change J A ⊗ₖ H.change I B := by
  simp only [change, kronecker_mat, kronecker_inv, mul_kronecker_mul]
theorem kronecker_comp (G : Coord m n K) (H : Coord p q K)
    (J : Coord n r K) (I : Coord q s K) :
    (G.kronecker H).comp (J.kronecker I) =
      (G.comp J).kronecker (H.comp I) :=
  ext (mul_kronecker_mul ..).symm
public def transpose (G : Coord m n K) : Coord n m K where
  mat := G.matᵀ
  inv := G.invᵀ
  mat_inv := by intro; rw [← transpose_mul, inv_mat, transpose_one]
  inv_mat := by intro; rw [← transpose_mul, mat_inv, transpose_one]
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.transpose_mat.{_su0, _su1, _su2} : ∀ {K : Type _su0} {m : Type _su1} {n : Type _su2} [inst : Fintype.{_su1} m] [inst_1 : Fintype.{_su2} n] [inst_2 : CommSemiring.{_su0} K] (G : OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su1, _su2, _su0} m n K), Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su2, _su1, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.transpose.{_su0, _su1, _su2} G)) (Matrix.transpose.{_su0, _su1, _su2} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su1, _su2, _su0} G)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.transpose_inv.{_su0, _su1, _su2} : ∀ {K : Type _su0} {m : Type _su1} {n : Type _su2} [inst : Fintype.{_su1} m] [inst_1 : Fintype.{_su2} n] [inst_2 : CommSemiring.{_su0} K] (G : OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su1, _su2, _su0} m n K), Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su2, _su1, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.transpose.{_su0, _su1, _su2} G)) (Matrix.transpose.{_su0, _su2, _su1} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su1, _su2, _su0} G)) := by intros; rfl
theorem transpose_change (G : Coord m n K) (H : Coord p q K)
    (A : Matrix n q K) :
    (G.change H A)ᵀ = H.symm.transpose.change G.symm.transpose Aᵀ := by
  rw [change, transpose_mul, transpose_mul, ← Matrix.mul_assoc]; rfl
end
section
variable [Semiring K]
public def ofUnits [DecidableEq m] (U : (Matrix m m K)ˣ) : Coord m m K :=
  of U (↑U⁻¹) U.mul_inv U.inv_mul
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.ofUnits_mat.{_su0, _su1} : ∀ {K : Type _su0} {m : Type _su1} [inst : Fintype.{_su1} m] [inst_1 : Semiring.{_su0} K] [inst_2 : DecidableEq.{_su1 + 1} m] (U : Units.{max _su0 _su1} (Matrix.{_su1, _su1, _su0} m m K)), Eq.{max (_su0 + 1) (_su1 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su1, _su1, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.ofUnits.{_su0, _su1} U)) ↑U := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.ofUnits_inv.{_su0, _su1} : ∀ {K : Type _su0} {m : Type _su1} [inst : Fintype.{_su1} m] [inst_1 : Semiring.{_su0} K] [inst_2 : DecidableEq.{_su1 + 1} m] (U : Units.{max _su0 _su1} (Matrix.{_su1, _su1, _su0} m m K)), Eq.{max (_su0 + 1) (_su1 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su1, _su1, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.ofUnits.{_su0, _su1} U)) ↑(Inv.inv.{max _su0 _su1} U) := by intros; rfl
public def units [DecidableEq m] (G : Coord m m K) : (Matrix m m K)ˣ :=
  ⟨G.mat, G.inv, G.mat_inv, G.inv_mat⟩
variable [DecidableEq ι] [Fintype ι]
public def blockDiagonal (G : ι → Coord m n K) : Coord (m × ι) (n × ι) K := by
  classical
  refine of (Matrix.blockDiagonal fun i => (G i).mat)
    (Matrix.blockDiagonal fun i => (G i).inv) ?_ ?_
  · rw [← blockDiagonal_mul, ← blockDiagonal_one]
    exact congrArg _ (funext fun i => (G i).mat_inv)
  · rw [← blockDiagonal_mul, ← blockDiagonal_one]
    exact congrArg _ (funext fun i => (G i).inv_mat)
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.blockDiagonal_inv.{_su0, _su1, _su2, _su3} : ∀ {K : Type _su0} {m : Type _su1} {n : Type _su2} {ι : Type _su3} [inst : Fintype.{_su1} m] [inst_1 : Fintype.{_su2} n] [inst_2 : Semiring.{_su0} K] [inst_3 : DecidableEq.{_su3 + 1} ι] [inst_4 : Fintype.{_su3} ι] (G : ι → OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su1, _su2, _su0} m n K), Eq.{max (max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)) (_su3 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{max _su1 _su3, max _su2 _su3, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.blockDiagonal.{_su0, _su1, _su2, _su3} G)) (Matrix.blockDiagonal.{_su2, _su1, _su3, _su0} fun i => OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su1, _su2, _su0} (G i)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.blockDiagonal_mat.{_su0, _su1, _su2, _su3} : ∀ {K : Type _su0} {m : Type _su1} {n : Type _su2} {ι : Type _su3} [inst : Fintype.{_su1} m] [inst_1 : Fintype.{_su2} n] [inst_2 : Semiring.{_su0} K] [inst_3 : DecidableEq.{_su3 + 1} ι] [inst_4 : Fintype.{_su3} ι] (G : ι → OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su1, _su2, _su0} m n K), Eq.{max (max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)) (_su3 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{max _su1 _su3, max _su2 _su3, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.blockDiagonal.{_su0, _su1, _su2, _su3} G)) (Matrix.blockDiagonal.{_su1, _su2, _su3, _su0} fun i => OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su1, _su2, _su0} (G i)) := by intros; rfl
theorem blockDiagonal_change (G : ι → Coord m n K) (H : ι → Coord p q K)
    (A : ι → Matrix n q K) :
    (blockDiagonal G).change (blockDiagonal H) (Matrix.blockDiagonal A) =
      Matrix.blockDiagonal (fun i => (G i).change (H i) (A i)) := by
  rw [change, blockDiagonal_mat, blockDiagonal_inv,
    ← blockDiagonal_mul, ← blockDiagonal_mul]; rfl
variable {μ ν ρ τ : ι → Type*}
  [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)]
  [∀ i, Fintype (ρ i)] [∀ i, Fintype (τ i)]
public def blockDiagonal' (G : ∀ i, Coord (μ i) (ν i) K) :
    Coord (Σ i, μ i) (Σ i, ν i) K := by
  classical
  refine of (Matrix.blockDiagonal' fun i => (G i).mat)
    (Matrix.blockDiagonal' fun i => (G i).inv) ?_ ?_
  · rw [← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext fun i => (G i).mat_inv)
  · rw [← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext fun i => (G i).inv_mat)
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.blockDiagonal'_mat.{_su0, _su1, _su2, _su3} : ∀ {K : Type _su0} {ι : Type _su1} [inst : Semiring.{_su0} K] [inst_1 : DecidableEq.{_su1 + 1} ι] [inst_2 : Fintype.{_su1} ι] {μ : ι → Type _su2} {ν : ι → Type _su3} [inst_3 : (i : ι) → Fintype.{_su2} (μ i)] [inst_4 : (i : ι) → Fintype.{_su3} (ν i)] (G : (i : ι) → OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su2, _su3, _su0} (μ i) (ν i) K), Eq.{max (max (max (_su0 + 1) (_su2 + 1)) (_su3 + 1)) (_su1 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{max _su2 _su1, max _su3 _su1, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.blockDiagonal'.{_su0, _su1, _su2, _su3} G)) (Matrix.blockDiagonal'.{_su1, _su2, _su3, _su0} fun i => OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su2, _su3, _su0} (G i)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.blockDiagonal'_inv.{_su0, _su1, _su2, _su3} : ∀ {K : Type _su0} {ι : Type _su1} [inst : Semiring.{_su0} K] [inst_1 : DecidableEq.{_su1 + 1} ι] [inst_2 : Fintype.{_su1} ι] {μ : ι → Type _su2} {ν : ι → Type _su3} [inst_3 : (i : ι) → Fintype.{_su2} (μ i)] [inst_4 : (i : ι) → Fintype.{_su3} (ν i)] (G : (i : ι) → OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su2, _su3, _su0} (μ i) (ν i) K), Eq.{max (max (max (_su0 + 1) (_su2 + 1)) (_su3 + 1)) (_su1 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{max _su2 _su1, max _su3 _su1, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.blockDiagonal'.{_su0, _su1, _su2, _su3} G)) (Matrix.blockDiagonal'.{_su1, _su3, _su2, _su0} fun i => OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su2, _su3, _su0} (G i)) := by intros; rfl
theorem blockDiagonal'_change (G : ∀ i, Coord (μ i) (ν i) K)
    (H : ∀ i, Coord (ρ i) (τ i) K) (A : ∀ i, Matrix (ν i) (τ i) K) :
    (blockDiagonal' G).change (blockDiagonal' H) (Matrix.blockDiagonal' A) =
      Matrix.blockDiagonal' (fun i => (G i).change (H i) (A i)) := by
  rw [change, blockDiagonal'_mat, blockDiagonal'_inv,
    ← blockDiagonal'_mul, ← blockDiagonal'_mul]; rfl
end
section
variable [Field K]
public def ofRightInv [DecidableEq m] (A B : Matrix m m K) (h : A * B = 1) :
    Coord m m K :=
  of A B h (mul_eq_one_comm.mp h)
public def diagonal [DecidableEq m] (f : m → K) (hf : ∀ i, f i ≠ 0) :
    Coord m m K :=
  ofRightInv (Matrix.diagonal f) (Matrix.diagonal fun i => (f i)⁻¹)
    (by rw [diagonal_mul_diagonal]; simp [hf])
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.diagonal_inv.{_su0, _su1} : ∀ {K : Type _su0} {m : Type _su1} [inst : Fintype.{_su1} m] [inst_1 : Field.{_su0} K] [inst_2 : DecidableEq.{_su1 + 1} m] (f : m → K) (hf : ∀ (i : m), Ne.{_su0 + 1} (f i) 0), Eq.{max (_su0 + 1) (_su1 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su1, _su1, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.diagonal.{_su0, _su1} f hf)) (Matrix.diagonal.{_su0, _su1} fun i => Inv.inv.{_su0} (f i)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.diagonal_mat.{_su0, _su1} : ∀ {K : Type _su0} {m : Type _su1} [inst : Fintype.{_su1} m] [inst_1 : Field.{_su0} K] [inst_2 : DecidableEq.{_su1 + 1} m] (f : m → K) (hf : ∀ (i : m), Ne.{_su0 + 1} (f i) 0), Eq.{max (_su0 + 1) (_su1 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su1, _su1, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.diagonal.{_su0, _su1} f hf)) (Matrix.diagonal.{_su0, _su1} f) := by intros; rfl
theorem diagonal_change_apply [DecidableEq m] [DecidableEq n]
    (f : m → K) (g : n → K) (hf : ∀ i, f i ≠ 0) (hg : ∀ j, g j ≠ 0)
    (A : Matrix m n K) (i j) :
    (diagonal f hf).change (diagonal g hg) A i j = f i * A i j * (g j)⁻¹ := by
  rw [change, diagonal_mat, diagonal_inv, mul_diagonal, diagonal_mul]
theorem rank_change (G : Coord m n K) (H : Coord p q K) (A : Matrix n q K) :
    (G.change H A).rank = A.rank := by
  apply le_antisymm
  · exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · conv_lhs => rw [← G.symm_change_change H A]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
end
section
variable [Fintype ι] [DecidableEq ι]
theorem kronecker_refl [CommSemiring K] (G : Coord m n K) :
    G.kronecker (refl K ι) = blockDiagonal (fun _ => G) := by
  apply ext; rw [kronecker_mat, refl_mat, kronecker_one]; rfl
theorem blockDiagonal_diagonal [Field K] [DecidableEq m] (d : ι → m → K)
    (hd : ∀ i x, d i x ≠ 0) :
    blockDiagonal (fun i => diagonal (d i) (hd i)) =
      diagonal (fun x : m × ι => d x.2 x.1) (fun x => hd x.2 x.1) :=
  ext (Matrix.blockDiagonal_diagonal d)
theorem blockDiagonal_comp [Semiring K] (G : ι → Coord m n K) (H : ι → Coord n p K) :
    blockDiagonal (fun i => (G i).comp (H i)) =
      (blockDiagonal G).comp (blockDiagonal H) :=
  ext (blockDiagonal_mul (fun i => (G i).mat) (fun i => (H i).mat))
end
end Coord
omit [Fintype m] [Fintype r] [Fintype p] [Fintype s] in
theorem reindex_mul [Semiring K] (e : m ≃ p) (f : n ≃ q) (g : r ≃ s)
    (A : Matrix m n K) (B : Matrix n r K) :
    reindex e g (A * B) = reindex e f A * reindex f g B :=
  (submatrix_mul_equiv A B _ f.symm _).symm
omit [Fintype m] [Fintype n] in
theorem reindex_one [One K] [Zero K] [DecidableEq m] [DecidableEq n] (e : m ≃ n) :
    reindex e e (1 : Matrix m m K) = 1 := by
  ext; simp only [reindex_apply, submatrix_apply, one_apply, EmbeddingLike.apply_eq_iff_eq]
omit [Fintype m] [Fintype n] [Fintype p] [Fintype q] in
theorem map_reindex (e : m ≃ p) (f : n ≃ q) (A : Matrix m n K) (σ : K → L) :
    (reindex e f A).map σ = reindex e f (A.map σ) := rfl
namespace Coord
section
variable [Semiring K]
public def reindex (G : Coord m n K) (e : m ≃ p) (f : n ≃ q) : Coord p q K := by
  classical
  exact of (Matrix.reindex e f G.mat) (Matrix.reindex f e G.inv)
    (by rw [← reindex_mul, mat_inv, reindex_one])
    (by rw [← reindex_mul, inv_mat, reindex_one])
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.reindex_mat.{_su0, _su1, _su2, _su3, _su4} : ∀ {K : Type _su0} {m : Type _su1} {n : Type _su2} {p : Type _su3} {q : Type _su4} [inst : Fintype.{_su1} m] [inst_1 : Fintype.{_su2} n] [inst_2 : Fintype.{_su3} p] [inst_3 : Fintype.{_su4} q] [inst_4 : Semiring.{_su0} K] (G : OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su1, _su2, _su0} m n K) (e : Equiv.{_su1 + 1, _su3 + 1} m p) (f : Equiv.{_su2 + 1, _su4 + 1} n q), Eq.{max (max (_su0 + 1) (_su3 + 1)) (_su4 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su3, _su4, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.reindex.{_su0, _su1, _su2, _su3, _su4} G e f)) ((Matrix.reindex.{_su0, _su3, _su1, _su2, _su4} e f) (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su1, _su2, _su0} G)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.reindex_inv.{_su0, _su1, _su2, _su3, _su4} : ∀ {K : Type _su0} {m : Type _su1} {n : Type _su2} {p : Type _su3} {q : Type _su4} [inst : Fintype.{_su1} m] [inst_1 : Fintype.{_su2} n] [inst_2 : Fintype.{_su3} p] [inst_3 : Fintype.{_su4} q] [inst_4 : Semiring.{_su0} K] (G : OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su1, _su2, _su0} m n K) (e : Equiv.{_su1 + 1, _su3 + 1} m p) (f : Equiv.{_su2 + 1, _su4 + 1} n q), Eq.{max (max (_su0 + 1) (_su3 + 1)) (_su4 + 1)} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su3, _su4, _su0} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.reindex.{_su0, _su1, _su2, _su3, _su4} G e f)) ((Matrix.reindex.{_su0, _su4, _su2, _su1, _su3} f e) (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su1, _su2, _su0} G)) := by intros; rfl
theorem reindex_change {t u : Type*} [Fintype t] [Fintype u]
    (G : Coord m n K) (H : Coord p q K)
    (e : m ≃ r) (f : n ≃ s) (g : p ≃ t) (h : q ≃ u) (A : Matrix n q K) :
    (G.reindex e f).change (H.reindex g h) (Matrix.reindex f h A) =
      Matrix.reindex e g (G.change H A) := by
  rw [change, reindex_mat, reindex_inv, ← reindex_mul, ← reindex_mul]; rfl
end
end Coord
variable {a b c d : ℝ}
theorem LowRank.change [Field K] {A : Matrix n q K} (h : LowRank d A)
    (G : Coord m n K) (H : Coord p q K) :
    LowRank d (G.change H A) := by
  simpa only [LowRank, Coord.rank_change]
variable [NormedField K]
omit [Fintype m] [Fintype n] [Fintype p] [Fintype q] in
theorem MatSmall.kronecker {A : Matrix m n K} {B : Matrix p q K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a + b) (A ⊗ₖ B) :=
  fun i j => norm_mul_le_exp (h i.1 j.1) (h' i.2 j.2)
namespace Coord
variable {G : Coord m n K}
theorem Small.mono (h : G.Small a) (hab : a ≤ b) : G.Small b :=
  ⟨h.1.mono hab, h.2.mono hab⟩
theorem Small.symm (h : G.Small a) : G.symm.Small a :=
  ⟨h.2, h.1⟩
theorem Small.transpose (h : G.Small a) : G.transpose.Small a :=
  ⟨h.1.transpose, h.2.transpose⟩
theorem Small.comp {H : Coord n p K}
    (h : G.Small a) (h' : H.Small b) :
    (G.comp H).Small (a + b + log (Fintype.card n)) :=
  ⟨h.1.mul h'.1, by rw [add_comm a]; exact h'.2.mul h.2⟩
theorem Small.reindex (h : G.Small a) (e : m ≃ p) (f : n ≃ q) :
    (G.reindex e f).Small a :=
  ⟨h.1.reindex e f, h.2.reindex f e⟩
theorem Small.kronecker {H : Coord p q K}
    (h : G.Small a) (h' : H.Small b) :
    (G.kronecker H).Small (a + b) :=
  ⟨h.1.kronecker h'.1, h.2.kronecker h'.2⟩
theorem perm_small (e : n ≃ m) : (perm K e).Small 0 :=
  ⟨basisMap_small e, basisMap_small e.symm⟩
theorem refl_small : (refl K m).Small 0 := perm_small (.refl _)
theorem diagonal_small [DecidableEq m] {f : m → K} {hf : ∀ i, f i ≠ 0}
    (h : ∀ i, ‖f i‖ ≤ exp a) (h' : ∀ i, ‖(f i)⁻¹‖ ≤ exp a) :
    (diagonal f hf).Small a :=
  ⟨MatSmall.diagonal h, MatSmall.diagonal h'⟩
variable [DecidableEq ι] [Fintype ι]
theorem blockDiagonal_small {G : ι → Coord m n K}
    (h : ∀ i, (G i).Small a) :
    (blockDiagonal G).Small a :=
  ⟨MatSmall.blockDiagonal (fun i => (h i).1), MatSmall.blockDiagonal (fun i => (h i).2)⟩
theorem blockDiagonal'_small {μ ν : ι → Type*}
    [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)]
    {G : ∀ i, Coord (μ i) (ν i) K}
    (h : ∀ i, (G i).Small a) :
    (blockDiagonal' G).Small a :=
  ⟨MatSmall.blockDiagonal' (fun i => (h i).1), MatSmall.blockDiagonal' (fun i => (h i).2)⟩
end Coord
variable {A B : Matrix n q K} {G : Coord m n K} {H : Coord p q K}
theorem MatSmall.change (h : MatSmall a A) (hG : G.Small b) (hH : H.Small c) :
    MatSmall (b + a + log (Fintype.card n) + c + log (Fintype.card q)) (G.change H A) :=
  (hG.1.mul h).mul hH.2
theorem Near.change (h : Near d a A B) (hG : G.Small b) (hH : H.Small c) :
    Near d (b + a + log (Fintype.card n) + c + log (Fintype.card q))
      (G.change H A) (G.change H B) :=
  (h.mul_left hG.1).mul_right hH.2
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Instructions.Kernel ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Instructions.Kernel
open Matrix MatrixApprox
open Real (exp log)
public def pascal (P : ℕ) : Matrix (Fin P) (Fin P) ℤ :=
  Matrix.of fun i j => (P + i.val + j.val).choose j.val
public def tailTr (P : ℕ) (a : ℤ) : Matrix (Fin P) (Fin P) ℤ :=
  (translateMat (P + P) (P + P) a).submatrix (Fin.natAdd P) (Fin.natAdd P)
public def pascalInv (P : ℕ) : Matrix (Fin P) (Fin P) ℤ :=
  tailTr P (-1) * (translateMat P P (-1))ᵀ
theorem tail_mul (P : ℕ) : tailTr P (-1) * tailTr P 1 = 1 := by
  have hh : translateMat (P + P) (P + P) (-1 : ℤ) * translateMat _ (P + P) 1 = 1 := by
    rw [translateMat_mul le_rfl, neg_add_cancel, translateMat_zero]
  ext i j
  have h := congrFun (congrFun hh (Fin.natAdd P i)) (Fin.natAdd P j)
  rw [Matrix.mul_apply, Fin.sum_univ_add, Finset.sum_eq_zero, zero_add] at h
  · simpa [Matrix.mul_apply, tailTr, Matrix.one_apply, Fin.ext_iff] using h
  · intro k _
    rw [translateMat_apply, Nat.choose_eq_zero_of_lt]
    · simp
    · simp; omega
theorem pascal_factor (P : ℕ) :
    pascal P = (translateMat P P 1)ᵀ * tailTr P 1 := by
  ext i j
  simp only [pascal, of_apply, Matrix.mul_apply, transpose_apply, tailTr, submatrix_apply,
    translateMat_apply, one_pow, mul_one, Fin.val_natAdd]
  norm_cast
  rw [add_comm P, add_assoc, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Fin.sum_univ_eq_sum_range (fun k => i.val.choose k * (P + j.val).choose (P + k))]
  refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono j.isLt) ?_ ?_
  · intro k hk
    have : j.val < k := by simpa [Nat.succ_le_iff] using (Finset.mem_sdiff.mp hk).2
    rw [Nat.choose_eq_zero_of_lt (by omega : P + j.val<P + k), mul_zero]
  · intro k hk
    have := Finset.mem_range.mp hk
    rw [← Nat.choose_symm (by omega : P + k ≤ P + j.val), Nat.add_sub_add_left]
theorem pascalInv_mul (P : ℕ) : pascalInv P * pascal P = 1 := by
  rw [pascal_factor, pascalInv, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (tailTr P 1),
      ← transpose_mul, translateMat_mul le_rfl, add_neg_cancel, translateMat_zero,
      transpose_one, Matrix.one_mul, tail_mul]
theorem choose_le_exp (n k : ℕ) : (n.choose k : ℝ) ≤ exp n := by
  calc
    _ ≤ (2 : ℝ)^n := by exact_mod_cast Nat.choose_le_two_pow n k
    _ ≤ exp 1 ^ n := by
      gcongr
      exact (by norm_num : (2 : ℝ) ≤ 1 + 1).trans (Real.add_one_le_exp _)
    _ = exp n := by rw [← Real.exp_nat_mul, mul_one]
theorem pascalInv_small (P : ℕ) :
    MatSmall (4 * P) ((pascalInv P).map (Int.castRingHom ℂ)) := by
  have h (n : ℕ) : MatSmall n ((translateMat n n (-1)).map (Int.castRingHom ℂ)) := by
    intro i j
    simp [translateMat_apply, norm_pow]
    exact (choose_le_exp ..).trans (Real.exp_le_exp.mpr (Nat.cast_le.mpr j.isLt.le))
  have hp : MatSmall ((P + P : ℕ) : ℝ) ((tailTr P (-1)).map (Int.castRingHom ℂ)) :=
    (h (P + P)).submatrix (Fin.natAdd P) (Fin.natAdd P)
  rw [pascalInv, Matrix.map_mul, transpose_map]
  refine (hp.mul (h P).transpose).mono ?_
  rw [Fintype.card_fin, Nat.cast_add]
  linarith [Real.log_le_self (Nat.cast_nonneg (α := ℝ) P)]
variable {F : Type*} [Field F]
public def trunc (n : ℕ) (z : F) : F :=
  ∑ k ∈ Finset.range (n + 1), z ^ k / k.factorial
public def entry (i j : ℕ) (d : ℤ) (w : F) : F :=
  (i + j).choose j * (d : F)⁻¹ ^ (i + j + 1) * trunc (i + j) (-d * w)
theorem trunc_zero (n : ℕ) : trunc n (0 : F) = 1 := by
  simp [trunc, Finset.sum_range_succ']
theorem trunc_succ (n : ℕ) (z : F) :
    trunc (n + 1) z = trunc n z + z^(n + 1) / (n + 1).factorial :=
  Finset.sum_range_succ _ _
theorem norm_trunc (n : ℕ) (z : ℂ) : ‖trunc n z‖ ≤ exp ‖z‖ := by
  apply (norm_sum_le _ _).trans
  simp only [norm_div, norm_pow, Complex.norm_natCast]
  exact Real.sum_le_exp_of_nonneg (norm_nonneg _) _
private theorem trunc_deriv (n : ℕ) (z : ℂ) :
    HasDerivAt (trunc n) (trunc n z - z^n / n.factorial) z := by
  induction n with
  | zero => unfold trunc; simpa using hasDerivAt_const z (1 : ℂ)
  | succ n ih =>
    rw [trunc_succ, add_sub_cancel_right]
    rw [show trunc (n + 1) = (fun x : ℂ => trunc n x + x^(n + 1) / (n + 1).factorial)
          from funext (trunc_succ n)]
    convert! ih.add ((hasDerivAt_pow (n + 1) z).div_const ((n + 1).factorial : ℂ)) using 1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
    field_simp
    ring
private theorem entry_deriv (i j : ℕ) {d : ℤ} (hd : d ≠ 0) (z : ℂ) :
    HasDerivAt (fun w => Complex.exp (d * w) * entry i j d w)
      (Complex.exp (d * z) * ((-z)^i / i.factorial) * ((-z)^j / j.factorial)) z := by
  unfold entry
  have h (b : ℂ) : HasDerivAt (fun w => b * w) b z := by
    simpa using (hasDerivAt_id' z).const_mul b
  convert! (h d).cexp.mul (((trunc_deriv (i + j) _).comp z (h (-d))).const_mul
    ((i + j).choose j * (d : ℂ)⁻¹ ^ (i + j + 1))) using 1
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  rw [Function.comp_apply, ← Nat.choose_symm_add, Nat.cast_add_choose]
  rw [inv_pow, pow_succ]
  field_simp [Nat.factorial_ne_zero]
  ring
theorem norm_entry (i j : ℕ) {d : ℤ} {a : ℝ} (hd : exp a ≤ |(d : ℝ)|) (w : ℂ) :
    ‖entry i j d w‖ ≤
      exp (i + j + (i + j + 1) * (-a) + ‖(d:ℂ) * w‖) := by
  apply norm_mul_le_exp
  · apply norm_mul_le_exp
    · rw [Complex.norm_natCast, ← Nat.cast_add i j]
      exact choose_le_exp ..
    · rw [norm_pow, norm_inv, Complex.norm_intCast, ← Nat.cast_add i j,
          ← Nat.cast_add_one, Real.exp_nat_mul, Real.exp_neg]
      gcongr
  · exact (norm_trunc ..).trans_eq (by rw [neg_mul, norm_neg])
variable {K : Type*} (u : K → ℕ)
public def shift (k l : K) : ℤ := u k + 1 - (u l : ℤ)
theorem shift_self (k : K) : shift u k k = 1 := by unfold shift; ring
public def Far : Prop := ∀ k l, k ≠ l → exp 20 ≤ |(shift u k l : ℝ)|
variable {u} in
theorem Far.abs (h : Far u) (k l : K) : exp 0 ≤ |(shift u k l : ℝ)| := by
  by_cases hk : k = l
  · simp [hk, shift_self]
  exact (Real.exp_le_exp.mpr (by norm_num : (0:ℝ) ≤ 20)).trans (h k l hk)
variable {u} in
theorem Far.ne (h : Far u) (k l : K) : shift u k l ≠ 0 := by
  intro he
  have := h.abs k l
  norm_num [he] at this
variable (P : ℕ)
public abbrev Jet (K : Type*) (P : ℕ) := Fin P × K
public def base (w : F) : Matrix (Jet K P) (Jet K P) F :=
  Matrix.of fun i j => entry (P + i.1.val) j.1.val (shift u i.2 j.2) w
public def raw (w : F) : Matrix (Jet K P) (Jet K P) F :=
  Matrix.of fun i j => ∑ t, (pascalInv P i.1 t : F) * base u P w (t, i.2) j
public def twist (w : ℂ) (A : Matrix (Jet K P) (Jet K P) ℂ) :
    Matrix (Jet K P) (Jet K P) ℂ :=
  Matrix.of fun i j => Complex.exp (shift u i.2 j.2 * w) * A i j
theorem twist_zero (A : Matrix (Jet K P) (Jet K P) ℂ) : twist u P 0 A = A := by
  ext; simp [twist]
theorem raw_map {L : Type*} [Field L] (σ : F →+* L) (w : F) :
    (raw u P w).map σ = raw u P (σ w) := by
  ext; simp [raw, base, entry, trunc]
section
variable [Fintype K] [DecidableEq K]
variable (K F) in
public def normMat : Matrix (Jet K P) (Jet K P) F :=
  Matrix.blockDiagonal fun _ => (pascalInv P).map (Int.castRingHom F)
omit [Fintype K] in
theorem normMat_small : MatSmall (4 * P) (normMat ℂ K P) := by
  intro i j
  rw [normMat, Matrix.blockDiagonal_apply]
  split
  · exact pascalInv_small P _ _
  · simpa using (Real.exp_pos (4 * P)).le
theorem twist_raw (w : ℂ) :
    twist u P w (raw u P w) = normMat ℂ K P * twist u P w (base u P w) := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right, Fintype.sum_eq_single i.2]
  · simp only [normMat, blockDiagonal_apply, twist, of_apply, raw, ↓reduceIte,
      Matrix.map_apply, Int.coe_castRingHom, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  · intro l hl
    simp [normMat, blockDiagonal_apply, Ne.symm hl]
end
theorem raw_match (k : K) (i j : Fin P) :
    raw u P (0 : F) (i, k) (j, k) = if i = j then 1 else 0 := by
  have h := congrArg (fun M => (M i j : ℤ)) (pascalInv_mul P)
  apply_fun (Int.cast : ℤ → F) at h
  simpa [raw, base, shift_self, entry, trunc_zero, pascal, Matrix.one_apply,
    Matrix.mul_apply, apply_ite Int.cast] using h
theorem norm_base {a : ℝ} (ha : 0 ≤ a) (w : ℂ) (i j : Jet K P)
    (hd : exp a ≤ |(shift u i.2 j.2 : ℝ)|) :
    ‖base u P w i j‖ ≤ exp ((3 - a) * P + ‖shift u i.2 j.2 * w‖) := by
  apply (norm_entry (P + i.1.val) j.1.val hd w).trans
  apply Real.exp_le_exp.mpr
  push_cast
  have hi : (i.1.val : ℝ) ≤ P := Nat.cast_le.mpr i.1.isLt.le
  have hj : (j.1.val : ℝ) ≤ P := Nat.cast_le.mpr j.1.isLt.le
  nlinarith [Nat.cast_nonneg (α := ℝ) i.1.val, Nat.cast_nonneg (α := ℝ) j.1.val]
theorem norm_raw {a : ℝ} (ha : 0 ≤ a) (w : ℂ) (i j : Jet K P)
    (hd : exp a ≤ |(shift u i.2 j.2 : ℝ)|) :
    ‖raw u P w i j‖ ≤ exp ((8 - a) * P + ‖shift u i.2 j.2 * w‖) := by
  apply (norm_sum_le_exp (fun t => norm_mul_le_exp
    (b := (3 - a) * P + ‖shift u i.2 j.2 * w‖) (pascalInv_small P i.1 t)
    (norm_base u P ha w (t, i.2) j hd))).trans
  rw [Fintype.card_fin]
  apply Real.exp_le_exp.mpr
  linarith [Real.log_le_self (Nat.cast_nonneg (α := ℝ) P)]
variable {u} in
theorem pure_small [DecidableEq K] (h : Far u) :
    MatSmall (-(P : ℝ)) (raw u P (0 : ℂ) - 1) := by
  rintro ⟨i, k⟩ ⟨j, l⟩
  rw [Matrix.sub_apply, Matrix.one_apply]
  by_cases hk : k = l
  · subst l
    simpa [raw_match] using (Real.exp_pos (-(P : ℝ))).le
  · rw [if_neg (by simp [hk]), sub_zero]
    apply (norm_raw u P (by norm_num : (0 : ℝ) ≤ 20) 0 (i, k) (j, l) (h k l hk)).trans
    rw [mul_zero, norm_zero, add_zero]
    exact Real.exp_le_exp.mpr (by linarith)
private def path (w z : ℂ) : Matrix (Jet K P) (Jet K P) ℂ :=
  twist u P (w * z) (base u P (w * z))
variable {u} in
private theorem path_deriv (h : Far u) (w : ℂ) (i j : Jet K P) (z : ℂ) :
    HasDerivAt (fun z => path u P w z i j)
      (Complex.exp (shift u i.2 j.2 * (w * z)) *
       ((-(w * z))^(P + i.1.val) / (P + i.1.val).factorial) *
       ((-(w * z))^j.1.val / j.1.val.factorial) * w) z :=
  (entry_deriv _ _ (h.ne _ _) (w * z)).comp z
    (show HasDerivAt (fun z => w * z) w z by simpa using (hasDerivAt_id' z).const_mul w)
variable {P u} [Fintype K]
private theorem near_path (h : Far u) (hp : 2 ≤ P) {w : ℂ} {c : ℝ}
    (hc : ∀ k l, ‖shift u k l * w‖ ≤ c) (N : ℕ) :
    Near N ((3 + 2 * c) * P - N * log P) (path u P w 1) (path u P w 0) := by
  let G (z : ℂ) : Matrix (Jet K P) Unit ℂ := Matrix.of fun i _ =>
    Complex.exp ((u i.2 + 1 : ℂ) * (w * z)) *
      ((-(w * z))^(P + i.1.val) / (P + i.1.val).factorial)
  let H (z : ℂ) : Matrix Unit (Jet K P) ℂ := Matrix.of fun _ j =>
    Complex.exp (-(u j.2 : ℂ) * (w * z)) *
      ((-(w * z))^j.1.val / j.1.val.factorial) * w
  nth_rw 1 [show (N : ℝ) = (Fintype.card Unit : ℝ) * N from by simp]
  refine near_of_deriv (G := G) (H := H) (by exact_mod_cast hp) ?_ ?_ ?_ ?_ ?_ N
  · intro i j
    exact Differentiable.diffContOnCl (fun z => (path_deriv P h w i j z).differentiableAt)
  · intro z hz i j
    have hz' : ‖z‖ = P := by simpa using hz
    apply (norm_mul_le_exp (Complex.norm_exp_le_exp_norm _)
      (norm_base u P le_rfl (w * z) i j (h.abs ..))).trans
    rw [← mul_assoc, norm_mul, hz']
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right (hc i.2 j.2) (Nat.cast_nonneg (α := ℝ) P)]
  · intro i j; dsimp [G]; fun_prop
  · intro i j; dsimp [H]; fun_prop
  · intro i j
    apply Filter.Eventually.of_forall
    intro z
    beta_reduce
    rw [(path_deriv P h w i j z).deriv, Matrix.mul_apply, Fintype.sum_unique]
    simp only [G, H, of_apply, shift]
    push_cast
    rw [sub_eq_add_neg, add_mul (_+1), Complex.exp_add]
    ring
theorem analytic_bounds (h : Far u) (w : ℂ) :
    ∃ C : ℝ, ∀ P : ℕ, 2 ≤ P →
      MatSmall (C * P) (raw u P w) ∧ ∀ N : ℕ,
      Near N (C * P - N * log P) (twist u P w (raw u P w)) (raw u P 0) := by
  classical
  obtain ⟨c, hc⟩ := (Set.finite_range
    (fun x : K × K => ‖shift u x.1 x.2 * w‖)).bddAbove
  have hc' k l : ‖shift u k l * w‖ ≤ |c| :=
    (hc (Set.mem_range_self (k, l))).trans (le_abs_self _)
  refine ⟨8 + 2*|c| + Fintype.card K, fun P hp => ?_⟩
  constructor
  · intro i j
    apply (norm_raw u P le_rfl w i j (h.abs ..)).trans
    apply Real.exp_le_exp.mpr
    have : (2:ℝ) ≤ P := by exact_mod_cast hp
    nlinarith [hc' i.2 j.2, abs_nonneg c, Nat.cast_nonneg (α := ℝ) (Fintype.card K)]
  · intro N
    have hn := near_path h hp hc' N
    rw [path, path, mul_zero, mul_one] at hn
    rw [← twist_zero u P (raw u P 0), twist_raw, twist_raw]
    refine (hn.mul_left (normMat_small P)).mono le_rfl ?_
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    linarith [Real.log_le_self (show 0 ≤ (P:ℝ) * Fintype.card K by positivity)]
end OAI.NumberTheory.Transcendence.Exponential.Instructions.Kernel
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Kernel ===
section
section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks
section
noncomputable section
namespace Fermion
open PowerSeries
open scoped PowerSeries
public def kernelNumerator (i j : ℕ) : ℤ := (-1)^i * ((i+j).choose i : ℤ)
public def forwardKernel (k : ℕ) : ℤ → ℤ
  | .ofNat n => coeff n (invOneSubPow ℤ k).val
  | .negSucc _ => 0
public def reverseKernel (k : ℕ) (s : ℤ) : ℤ := (-1)^k * forwardKernel k (-s-k)
theorem forwardKernel_succ_nat (k n : ℕ) :
    forwardKernel (k+1) n = ((k+n).choose k : ℤ) := by
  simp [forwardKernel, invOneSubPow_val_succ_eq_mk_add_choose]
theorem differentiated_kernel (r i j : ℕ) :
    negativeChoose r i * (r.choose j : ℤ) =
      kernelNumerator i j * forwardKernel (i+j+1) ((r : ℤ)-j) := by
  by_cases h : j ≤ r
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.cast_add, add_sub_cancel_left, forwardKernel_succ_nat]
    have hn := Nat.choose_mul (n := i+j+t) (k := i+j) (s := i) (by omega)
    have hsub : i+j+t-i = j+t := by omega
    rw [hsub, Nat.add_sub_cancel_left] at hn
    have hn' : ((j+t+i).choose i : ℤ) * (j+t).choose j =
        ((i+j).choose i : ℤ) * (i+j+t).choose (i+j) := by
      exact_mod_cast (by simpa [add_assoc, add_comm, add_left_comm, mul_comm] using hn.symm :
        (j+t+i).choose i * (j+t).choose j = (i+j).choose i * (i+j+t).choose (i+j))
    simpa only [negativeChoose, kernelNumerator, mul_assoc] using congrArg ((-1:ℤ)^i * ·) hn'
  · rw [Nat.choose_eq_zero_of_lt (by omega : r < j)]
    have he : (r : ℤ)-j = .negSucc (j-r-1) := by omega
    simp [he, forwardKernel]
public def kernelDifference (f : ℤ → ℤ) (s : ℤ) := f s - f (s-1)
private theorem annihilate (k : ℕ) : (1 - (X : ℤ⟦X⟧)) * (invOneSubPow ℤ (k+1)).val =
    (invOneSubPow ℤ k).val := by
  simpa using one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ℤ k 1
theorem difference_forwardKernel (k : ℕ) :
    kernelDifference (forwardKernel (k+1)) = forwardKernel k := by
  funext s
  cases s with
  | negSucc n =>
    have he : Int.negSucc n - 1 = .negSucc (n+1) := by omega
    simp [kernelDifference, forwardKernel, he]
  | ofNat n =>
    have h := congrArg (coeff n) (annihilate k)
    cases n with
    | zero =>
      change coeff 0 (invOneSubPow ℤ (k+1)).val - 0 = coeff 0 (invOneSubPow ℤ k).val
      simpa [sub_mul] using h
    | succ n =>
      unfold kernelDifference
      rw [show Int.ofNat (n+1) - 1 = Int.ofNat n by simp [Int.ofNat_eq_natCast]]
      change coeff (n+1) (invOneSubPow ℤ (k+1)).val - coeff n (invOneSubPow ℤ (k+1)).val =
        coeff (n+1) (invOneSubPow ℤ k).val
      simpa [sub_mul] using h
theorem difference_reverseKernel (k : ℕ) :
    kernelDifference (reverseKernel (k+1)) = reverseKernel k := by
  funext s
  have h := congrFun (difference_forwardKernel k) (-s-k)
  unfold kernelDifference at h
  simp only [kernelDifference, reverseKernel, Nat.cast_add, Nat.cast_one, pow_succ]
  rw [show -s - ((k : ℤ)+1) = -s-k-1 by ring,
    show -(s-1) - ((k : ℤ)+1) = -s-k by ring, ← h]
  ring
private theorem iterate_forwardKernel (n k : ℕ) :
    kernelDifference^[n] (forwardKernel (k+n)) = forwardKernel k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    change kernelDifference^[n] (kernelDifference (forwardKernel ((k+n)+1))) = _
    rw [difference_forwardKernel, ih]
private theorem iterate_reverseKernel (n k : ℕ) :
    kernelDifference^[n] (reverseKernel (k+n)) = reverseKernel k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    change kernelDifference^[n] (kernelDifference (reverseKernel ((k+n)+1))) = _
    rw [difference_reverseKernel, ih]
theorem kernel_zero_equal : forwardKernel 0 = reverseKernel 0 := by
  funext s
  unfold reverseKernel
  simp only [pow_zero, one_mul, Nat.cast_zero, sub_zero]
  rcases s with (_ | n) | n
  · rfl
  · rw [show -Int.ofNat (n+1) = Int.negSucc n by simp [Int.ofNat_eq_natCast, Int.negSucc_eq]]
    simp [forwardKernel, invOneSubPow_zero]
  · rw [show -Int.negSucc n = Int.ofNat (n+1) by simp [Int.ofNat_eq_natCast, Int.negSucc_eq]]
    simp [forwardKernel, invOneSubPow_zero]
theorem kernel_partial_cancellation (L k : ℕ) (h : k ≤ L) :
    kernelDifference^[L] (forwardKernel k) = kernelDifference^[L] (reverseKernel k) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm k n, Function.iterate_add_apply, Function.iterate_add_apply]
  rw [show kernelDifference^[k] (forwardKernel k) = forwardKernel 0 by
        simpa using iterate_forwardKernel k 0,
      show kernelDifference^[k] (reverseKernel k) = reverseKernel 0 by
        simpa using iterate_reverseKernel k 0, kernel_zero_equal]
theorem kernel_full_delta (L : ℕ) (s : ℤ) :
    (kernelDifference^[L] (forwardKernel (L+1))) s -
      (kernelDifference^[L] (reverseKernel (L+1))) s = 1 := by
  rw [add_comm L 1, iterate_forwardKernel, iterate_reverseKernel]
  rcases s with n | n
  · rw [reverseKernel, show -Int.ofNat n - (↑(1:ℕ) : ℤ) = Int.negSucc n by simp [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega]
    simp [forwardKernel, invOneSubPow]
  · rw [reverseKernel, show -Int.negSucc n - (↑(1:ℕ) : ℤ) = Int.ofNat n by simp [Int.ofNat_eq_natCast, Int.negSucc_eq]]
    simp [forwardKernel, invOneSubPow]
end Fermion
end
end
section
noncomputable section
namespace Fermion
open Filter PowerSeries LaurentPolynomial
open scoped Polynomial PowerSeries BigOperators
public def poleEmbed (rev : Bool) (k : ℕ) (P : Polynomial ℤ) : LaurentPolynomial ℤ :=
  if rev then LaurentPolynomial.C ((-1)^k) * (T (-(k:ℤ)) * invert P.toLaurent)
  else P.toLaurent
private theorem poleEmbed_mul (rev : Bool) (k l : ℕ) (P Q : Polynomial ℤ) :
    poleEmbed rev (k+l) (P*Q) = poleEmbed rev k P * poleEmbed rev l Q := by
  cases rev
  · simp [poleEmbed]
  · simp only [poleEmbed, ite_true, pow_add, map_mul, Nat.cast_add, neg_add, T_add]
    ring
public def PoleApprox (rev : Bool) (k : ℕ) (c : ℤ) (p : ℕ → LaurentPolynomial ℤ) : Prop :=
  ∃ P : ℕ → Polynomial ℤ, (∀ N, p N = poleEmbed rev k (P N)) ∧
    ∀ n : ℕ, ∀ᶠ N in atTop, (P N).coeff n = c * forwardKernel k n
namespace PoleApprox
theorem constant (rev : Bool) (c : ℤ) :
    PoleApprox rev 0 c (fun _ ↦ LaurentPolynomial.C c) := by
  refine ⟨fun _ ↦ Polynomial.C c, fun N ↦ ?_, fun n ↦ Eventually.of_forall fun N ↦ ?_⟩
  · cases rev <;> simp [poleEmbed]
  · change (Polynomial.C c).coeff n = c * PowerSeries.coeff n _
    rw [Polynomial.coeff_C, invOneSubPow_zero]
    simp [mul_ite]
theorem mul {rev : Bool} {k l : ℕ} {c d : ℤ} {p q : ℕ → LaurentPolynomial ℤ}
    (hp : PoleApprox rev k c p) (hq : PoleApprox rev l d q) :
    PoleApprox rev (k+l) (c*d) (fun N ↦ p N*q N) := by
  obtain ⟨P,hP,cp⟩ := hp
  obtain ⟨Q,hQ,cq⟩ := hq
  refine ⟨fun N ↦ P N * Q N, fun N ↦ by dsimp only; rw [hP, hQ, poleEmbed_mul], fun n ↦ ?_⟩
  filter_upwards [(eventually_all_finset (Finset.HasAntidiagonal.antidiagonal n)).mpr
      (fun (t : ℕ × ℕ) _ ↦ (cp t.1).and (cq t.2))] with N hN
  rw [Polynomial.coeff_mul]
  change _ = (c*d)*coeff n (invOneSubPow ℤ (k+l)).val
  rw [invOneSubPow_add, Units.val_mul, PowerSeries.coeff_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [(hN t ht).1, (hN t ht).2]
  unfold forwardKernel
  ring
end PoleApprox
public def trimPole (rev : Bool) (k : ℕ) (c : ℤ) (n : ℕ) : LaurentPolynomial ℤ :=
  if rev then ∑ t ∈ Finset.range n,
    LaurentPolynomial.C ((-1)^k * c * forwardKernel k (t:ℤ)) * T (-(t:ℤ)-k)
  else ∑ t ∈ Finset.range n, LaurentPolynomial.C (c * forwardKernel k (t:ℤ)) * T t
private def approxPoly (k : ℕ) (c : ℤ) (n : ℕ) : Polynomial ℤ :=
  ∑ t ∈ Finset.range n, Polynomial.monomial t (c*forwardKernel k t)
private theorem trimPole_eq_embed (rev : Bool) (k : ℕ) (c : ℤ) (n : ℕ) :
    trimPole rev k c n = poleEmbed rev k (approxPoly k c n) := by
  cases rev
  · simp [trimPole, poleEmbed, approxPoly, map_sum]
  · simp only [trimPole, poleEmbed, ite_true, approxPoly, map_sum, Polynomial.toLaurent_C_mul_T,
      map_mul, invert_C, invert_T, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [sub_eq_add_neg, T_add]
    ring
theorem PoleApprox.trim (rev : Bool) (k : ℕ) (c : ℤ) (d : ℕ) :
    PoleApprox rev k c (fun N ↦ trimPole rev k c (N-d)) := by
  refine ⟨fun N ↦ approxPoly k c (N-d), fun N ↦ trimPole_eq_embed _ _ _ _, fun n ↦ ?_⟩
  filter_upwards [eventually_ge_atTop (n+d+1)] with N hN
  have hn : n < N-d := by omega
  simp [approxPoly, Polynomial.coeff_monomial, hn]
private theorem coeff_toLaurent_nat (P : Polynomial ℤ) (n : ℕ) :
    P.toLaurent.coeff n = P.coeff n := by
  rw [LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_apply Nat.castEmbedding.injective _ n
private theorem coeff_toLaurent_neg (P : Polynomial ℤ) (n : ℕ) :
    P.toLaurent.coeff (.negSucc n) = 0 := by
  rw [LaurentPolynomial.coeff_toLaurent]
  apply Finsupp.mapDomain_of_not_mem_image_support
  rintro ⟨a, _, ha⟩
  change (a:ℤ) = .negSucc n at ha
  omega
theorem PoleApprox.coeff {rev : Bool} {k : ℕ} {c : ℤ} {p : ℕ → LaurentPolynomial ℤ}
    (h : PoleApprox rev k c p) (s : ℤ) :
    ∀ᶠ N in atTop, (p N).coeff s = c * (if rev then reverseKernel else forwardKernel) k s := by
  obtain ⟨P,hP,cp⟩ := h
  have hcoeff (t : ℤ) : ∀ᶠ N in atTop, (P N).toLaurent.coeff t = c * forwardKernel k t := by
    cases t with
    | ofNat n => simpa only [Int.ofNat_eq_natCast, coeff_toLaurent_nat] using cp n
    | negSucc n => exact Eventually.of_forall fun N ↦ by rw [coeff_toLaurent_neg]; simp [forwardKernel]
  cases rev
  · simpa [hP, poleEmbed] using hcoeff s
  · filter_upwards [hcoeff (-s-k)] with N hN
    rw [hP]
    simp only [poleEmbed, ite_true, reverseKernel]
    change (AddMonoidAlgebra.single 0 ((-1:ℤ)^k) *
      (AddMonoidAlgebra.single (-(k:ℤ)) 1 * invert (P N).toLaurent)).coeff s = _
    simp only [AddMonoidAlgebra.coeff_single_mul_apply, neg_zero, zero_add, neg_neg,
      one_mul, invert_apply]
    rw [show -((k:ℤ)+s) = -s-k by ring, hN]
    ring
end Fermion
end
end
section
namespace Fermion
open LaurentPolynomial Finset
noncomputable section
theorem contractionPolynomial_forward (N i j : ℕ) :
    contractionPolynomial N (false, i) (true, j) =
      ∑ t ∈ range (N - j), C (kernelNumerator i j * forwardKernel (i + j + 1) (t : ℤ)) *
        T (t : ℤ) := by
  rw [contractionPolynomial, Fin.sum_univ_eq_sum_range
    (fun r ↦ annihilationCoeff (false, i) r * creationCoeff (true, j) r)]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    by_cases hj : j ≤ N
    · rw [show N + 1 - j = (N - j) + 1 by omega, sum_range_succ]
      congr 1
      simp only [annihilationCoeff, creationCoeff, fieldExponent, Bool.false_eq_true, ite_false,
        ite_true, T_zero, mul_one, Nat.cast_sub hj, ← mul_assoc, ← map_mul, differentiated_kernel]
    · have h₀ : N.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [show N + 1 - j = 0 by omega, show N - j = 0 by omega, creationCoeff, h₀]
end
end Fermion
end
section
namespace Fermion
open LaurentPolynomial
private theorem reverse_kernelNumerator (i j : ℕ) :
    -kernelNumerator j i = (-1) ^ (i + j + 1) * kernelNumerator i j := by
  have hsign : (-1 : ℤ)^i * (-1)^i = 1 := by rw [← mul_pow]; simp
  unfold kernelNumerator
  rw [add_comm j i, ← Nat.choose_symm_add (a := i) (b := j), pow_succ, pow_add]
  linear_combination ((-1 : ℤ)^j * ((i+j).choose i : ℤ)) * hsign
private theorem reverse_contraction_mode (i j t : ℕ) :
    -(annihilationCoeff (true,j) (i+t) * creationCoeff (false,i) (i+t)) =
      C (((-1) ^ (i+j+1) : ℤ) * kernelNumerator i j * forwardKernel (i+j+1) (t : ℤ)) *
        T (-(t : ℤ) - i - j - 1) := by
  have hd := differentiated_kernel (i+t) j i
  rw [Nat.cast_add, add_sub_cancel_left, add_comm j i] at hd
  simp only [annihilationCoeff, creationCoeff, fieldExponent, ite_true, Bool.false_eq_true, ite_false,
    T_zero, mul_one, Nat.cast_add]
  rw [mul_right_comm (C _) (T _) (C _), ← map_mul, ← neg_mul, ← map_neg, hd, ← neg_mul,
    reverse_kernelNumerator]
  congr 2
  ring
theorem neg_contractionPolynomial_reverse (N i j : ℕ) :
    -contractionPolynomial N (true,j) (false,i) =
      ∑ t ∈ Finset.range (N-i),
        C (((-1)^(i+j+1) : ℤ) * kernelNumerator i j * forwardKernel (i+j+1) (t:ℤ)) *
          T (-(t:ℤ)-i-j-1) := by
  unfold contractionPolynomial
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ annihilationCoeff (true,j) r * creationCoeff (false,i) r),
    ← Finset.sum_neg_distrib]
  have hvanish (n : ℕ) (hn : n ≤ i) :
      ∑ r ∈ Finset.range n, -(annihilationCoeff (true,j) r * creationCoeff (false,i) r) = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    simp [creationCoeff, Nat.choose_eq_zero_of_lt ((Finset.mem_range.mp hr).trans_le hn)]
  rcases le_total N i with hN | hN
  · rw [hvanish N hN, Nat.sub_eq_zero_of_le hN]
    simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
    rw [Finset.sum_range_add, hvanish i le_rfl, zero_add, Nat.add_sub_cancel_left]
    exact Finset.sum_congr rfl fun t _ ↦ reverse_contraction_mode i j t
end Fermion
end
section
namespace Fermion
theorem poleApprox_contractionPolynomial (rev : Bool) (i j : ℕ) :
    PoleApprox rev (i+j+1) (kernelNumerator i j)
      (fun N ↦ if rev then -contractionPolynomial N (true,j) (false,i)
        else contractionPolynomial N (false,i) (true,j)) := by
  cases rev
  · simpa only [Bool.false_eq_true, ite_false, contractionPolynomial_forward, trimPole] using
      PoleApprox.trim false (i+j+1) (kernelNumerator i j) j
  · simpa only [ite_true, neg_contractionPolynomial_reverse, trimPole, Nat.cast_add, Nat.cast_one,
      sub_add_eq_sub_sub] using PoleApprox.trim true (i+j+1) (kernelNumerator i j) i
end Fermion
end
section
namespace Fermion
variable {α : Type*}
public def wordWeight (mode : α → ℕ) (l : List α) : ℕ := (l.map (fun x ↦ 2 * mode x + 1)).sum
theorem wordWeight_eq (mode : α → ℕ) (l : List α) :
    wordWeight mode l = 2 * (l.map mode).sum + l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [wordWeight, List.map_cons, List.sum_cons, List.length_cons] at *
    omega
private theorem wordWeight_erase (mode : α → ℕ) (l : List α) (j : Fin l.length) :
    wordWeight mode (l.eraseIdx j.val) + (2 * mode l[j.val] + 1) = wordWeight mode l := by
  induction l with
  | nil => exact Fin.elim0 j
  | cons x l ih =>
    cases j using Fin.cases with
    | zero => simp [wordWeight, Nat.add_comm]
    | succ k =>
      have h := ih k
      simp only [wordWeight, List.map_cons, List.sum_cons, Fin.val_succ,
        List.eraseIdx_cons_succ, List.getElem_cons_succ] at *
      omega
namespace Matching
public def poleOrder (mode : α → ℕ) : {l r : List α} → Matching l r → ℕ
  | [], _, _ => 0
  | _ :: _, _, .inl p => poleOrder mode p
  | x :: _, r, .inr ⟨j, p⟩ => mode x + mode r[j.val] + 1 + poleOrder mode p
theorem twice_poleOrder_add_residual (mode : α → ℕ) (l r : List α) (p : Matching l r) :
    2 * p.poleOrder mode + wordWeight mode p.residual = wordWeight mode l + wordWeight mode r := by
  induction l generalizing r with
  | nil => simp [poleOrder, residual, wordWeight]
  | cons x l ih =>
    rcases p with p | ⟨j, p⟩
    · have h := ih r p
      simp only [poleOrder, residual, wordWeight, List.map_cons, List.sum_cons] at *
      omega
    · have h := ih _ p
      have h' := wordWeight_erase mode r j
      simp only [poleOrder, residual, wordWeight, List.map_cons, List.sum_cons] at *
      omega
theorem poleOrder_le_of_residual_ne_nil (mode : α → ℕ) {l r : List α}
    (p : Matching l r) (hlr : l.length = r.length) (hp : p.residual ≠ []) :
    p.poleOrder mode ≤ order (wordWeight mode l) (wordWeight mode r) := by
  have h := p.twice_poleOrder_add_residual mode ..
  rw [wordWeight_eq, wordWeight_eq mode l, wordWeight_eq mode r] at h
  have hn : 0 < p.residual.length := List.length_pos_iff.mpr hp
  simp only [order, wordWeight_eq]
  omega
theorem poleOrder_eq_of_residual_nil (mode : α → ℕ) {l r : List α}
    (p : Matching l r) (hlr : l.length = r.length) (hl : l ≠ []) (hp : p.residual = []) :
    p.poleOrder mode = order (wordWeight mode l) (wordWeight mode r) + 1 := by
  have h := p.twice_poleOrder_add_residual mode ..
  rw [hp] at h
  have hn : 0 < l.length := List.length_pos_iff.mpr hl
  simp only [show wordWeight mode [] = 0 from rfl, add_zero, wordWeight_eq] at h
  simp only [order, wordWeight_eq]
  omega
end Matching
end Fermion
end
section
namespace Fermion.Matching
open LaurentPolynomial
noncomputable section
theorem weight_product_estimate {α : Type*} (mode : α → ℕ)
    (R : ℕ → ℤ → (ℕ → LaurentPolynomial ℤ) → Prop)
    (hC : ∀ c, R 0 c (fun _ ↦ C c))
    (hmul : ∀ {i j c d f g}, R i c f → R j d g → R (i+j) (c*d) (fun N ↦ f N * g N))
    (num : α → α → ℤ) (kern : ℕ → α → α → LaurentPolynomial ℤ)
    (l r : List α) (p : Matching l r)
    (hatom : ∀ x ∈ l, ∀ y ∈ r, R (mode x + mode y + 1) (num x y) (fun N ↦ kern N x y)) :
    R (p.poleOrder mode) (p.weight num) (fun N ↦ p.weight (kern N)) := by
  induction l generalizing r with
  | nil => simpa [poleOrder, weight] using hC 1
  | cons x l ih =>
    rcases p with p | ⟨j,p⟩
    · exact ih _ p (fun y hy ↦ hatom y (List.mem_cons_of_mem _ hy))
    · have htail := ih _ p (fun y hy z hz ↦
        hatom y (List.mem_cons_of_mem _ hy) z (List.mem_of_mem_eraseIdx hz))
      have hpair := hatom x List.mem_cons_self _ (List.getElem_mem j.isLt)
      have hsign := hC (((-1:ℤ)^l.length) * ((-1:ℤ)^j.val))
      have hprod := hmul (hmul hsign hpair) htail
      simpa only [poleOrder, weight, Nat.zero_add, map_mul, map_pow, map_neg, map_one,
        mul_assoc] using hprod
end
end Fermion.Matching
end
section
namespace Fermion.Matching
theorem weightPoleApprox (rev : Bool) (l r : List FieldLabel) (p : Matching l r)
    (hl : ∀ f ∈ l, f.1 = false) (hr : ∀ g ∈ r, g.1 = true) :
    PoleApprox rev (p.poleOrder Prod.snd) (p.weight (fun x y ↦ kernelNumerator x.2 y.2))
      (fun N ↦ p.weight (fun x y ↦ if rev then -contractionPolynomial N y x
        else contractionPolynomial N x y)) := by
  apply weight_product_estimate Prod.snd (PoleApprox rev) (PoleApprox.constant rev)
    (fun h g ↦ PoleApprox.mul h g)
  intro x hx y hy
  have hxy := poleApprox_contractionPolynomial rev x.2 y.2
  obtain ⟨side, i⟩ := x
  obtain ⟨other, j⟩ := y
  have hs : side = false := hl _ hx
  have ht : other = true := hr _ hy
  subst side other
  exact hxy
end Fermion.Matching
end
section
noncomputable section
namespace Fermion
open Filter LaurentPolynomial
public def laurentAction (P : LaurentPolynomial ℤ) (f : ℤ → ℤ) (s : ℤ) : ℤ :=
  ∑ t ∈ P.coeff.support, f (s-t) * P.coeff t
theorem laurentAction_coeff (P Q : LaurentPolynomial ℤ) (s : ℤ) :
    (Q * P).coeff s = laurentAction P Q.coeff s := by
  simpa only [laurentAction, Finsupp.sum, sub_eq_add_neg] using
    AddMonoidAlgebra.coeff_mul_apply_right Q P s
theorem eventually_coeff_mul_residual (p : ℕ → LaurentPolynomial ℤ) (f : ℤ → ℤ)
    (h : ∀ s, ∀ᶠ N : ℕ in atTop, (p N).coeff s = f s)
    (P : LaurentPolynomial ℤ) (s : ℤ) :
    ∀ᶠ N : ℕ in atTop, (p N * P).coeff s = laurentAction P f s := by
  have hall : ∀ᶠ N : ℕ in atTop, ∀ t ∈ P.coeff.support, (p N).coeff (s-t) = f (s-t) :=
    (eventually_all_finset _).mpr (fun t _ => h (s-t))
  filter_upwards [hall] with N hN
  rw [laurentAction_coeff]
  exact Finset.sum_congr rfl fun t ht => congrArg (· * P.coeff t) (hN t ht)
theorem coeff_clear_pow (Q : LaurentPolynomial ℤ) (L : ℕ) (s : ℤ) :
    ((1 - T 1)^L * Q).coeff s = (kernelDifference^[L] Q.coeff) s := by
  induction L generalizing s with
  | zero => simp
  | succ L ih =>
    rw [pow_succ', mul_assoc, sub_mul, one_mul, Function.iterate_succ_apply']
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    simp only [kernelDifference, T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul, ← ih]
    rw [show -(1 : ℤ) + s = s - 1 by omega]
private theorem eventually_kernelDifference_iterate (p : ℕ → ℤ → ℤ) (f : ℤ → ℤ)
    (h : ∀ s, ∀ᶠ N : ℕ in atTop, p N s = f s) (L : ℕ) (s : ℤ) :
    ∀ᶠ N : ℕ in atTop, (kernelDifference^[L] (p N)) s = (kernelDifference^[L] f) s := by
  induction L generalizing s with
  | zero => exact h s
  | succ L ih =>
    filter_upwards [ih s, ih (s-1)] with N h₁ h₂
    simp only [Function.iterate_succ_apply', kernelDifference, h₁, h₂]
theorem eventually_coeff_clear_residual (p : ℕ → LaurentPolynomial ℤ) (f : ℤ → ℤ)
    (h : ∀ s, ∀ᶠ N : ℕ in atTop, (p N).coeff s = f s)
    (P : LaurentPolynomial ℤ) (L : ℕ) (s : ℤ) :
    ∀ᶠ N : ℕ in atTop, ((1 - T 1)^L * (p N * P)).coeff s =
      laurentAction P (kernelDifference^[L] f) s := by
  simp_rw [← mul_assoc]
  apply eventually_coeff_mul_residual
  intro t
  simp_rw [coeff_clear_pow]
  exact eventually_kernelDifference_iterate (fun N => (p N).coeff) f h L t
theorem laurentAction_kernel_partial_cancellation (P : LaurentPolynomial ℤ) (L k : ℕ)
    (h : k ≤ L) (s : ℤ) :
    laurentAction P (kernelDifference^[L] (forwardKernel k)) s =
      laurentAction P (kernelDifference^[L] (reverseKernel k)) s := by
  rw [kernel_partial_cancellation L k h]
theorem laurentAction_kernel_full_delta (P : LaurentPolynomial ℤ) (L : ℕ) (s : ℤ) :
    laurentAction P (kernelDifference^[L] (forwardKernel (L+1))) s -
      laurentAction P (kernelDifference^[L] (reverseKernel (L+1))) s =
      ∑ t ∈ P.coeff.support, P.coeff t := by
  unfold laurentAction
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun t _ => by rw [← sub_mul, kernel_full_delta, one_mul]
theorem iterate_kernelDifference_const_mul (a : ℤ) (f : ℤ → ℤ) (L : ℕ) :
    kernelDifference^[L] (fun s => a * f s) = fun s => a * (kernelDifference^[L] f) s := by
  induction L with
  | zero => rfl
  | succ L ih =>
    funext s
    simp only [Function.iterate_succ_apply', ih, kernelDifference, mul_sub]
theorem laurentAction_const_mul (P : LaurentPolynomial ℤ) (a : ℤ) (f : ℤ → ℤ) (s : ℤ) :
    laurentAction P (fun t => a * f t) s = a * laurentAction P f s := by
  simp only [laurentAction, Finset.mul_sum, mul_assoc]
theorem eventually_coeff_clear_residual_const_mul (p : ℕ → LaurentPolynomial ℤ)
    (a : ℤ) (f : ℤ → ℤ) (h : ∀ s, ∀ᶠ N : ℕ in atTop, (p N).coeff s = a * f s)
    (P : LaurentPolynomial ℤ) (L : ℕ) (s : ℤ) :
    ∀ᶠ N : ℕ in atTop, ((1 - T 1)^L * (p N * P)).coeff s =
      a * laurentAction P (kernelDifference^[L] f) s := by
  simpa only [iterate_kernelDifference_const_mul, laurentAction_const_mul] using
    eventually_coeff_clear_residual p _ h P L s
theorem eventually_coeff_clear_partial (p q : ℕ → LaurentPolynomial ℤ) (a : ℤ)
    (k L : ℕ) (hk : k ≤ L)
    (hp : ∀ s, ∀ᶠ N : ℕ in atTop, (p N).coeff s = a * forwardKernel k s)
    (hq : ∀ s, ∀ᶠ N : ℕ in atTop, (q N).coeff s = a * reverseKernel k s)
    (P : LaurentPolynomial ℤ) (s : ℤ) :
    ∀ᶠ N : ℕ in atTop, ((1 - T 1)^L * (p N * P)).coeff s -
      ((1 - T 1)^L * (q N * P)).coeff s = 0 := by
  filter_upwards [eventually_coeff_clear_residual_const_mul p a _ hp P L s,
    eventually_coeff_clear_residual_const_mul q a _ hq P L s] with N h₁ h₂
  rw [h₁, h₂, laurentAction_kernel_partial_cancellation P L k hk, sub_self]
theorem eventually_coeff_clear_full (p q : ℕ → LaurentPolynomial ℤ) (a : ℤ) (L : ℕ)
    (hp : ∀ s, ∀ᶠ N : ℕ in atTop, (p N).coeff s = a * forwardKernel (L+1) s)
    (hq : ∀ s, ∀ᶠ N : ℕ in atTop, (q N).coeff s = a * reverseKernel (L+1) s)
    (P : LaurentPolynomial ℤ) (s : ℤ) :
    ∀ᶠ N : ℕ in atTop, ((1 - T 1)^L * (p N * P)).coeff s -
      ((1 - T 1)^L * (q N * P)).coeff s = a * ∑ t ∈ P.coeff.support, P.coeff t := by
  filter_upwards [eventually_coeff_clear_residual_const_mul p a _ hp P L s,
    eventually_coeff_clear_residual_const_mul q a _ hq P L s] with N h₁ h₂
  rw [h₁, h₂, ← mul_sub, laurentAction_kernel_full_delta]
end Fermion
end
end
section
noncomputable section
namespace Fermion
open LaurentPolynomial Filter
private theorem sum_empty_residual (α β : State) :
    ∑ t ∈ (mixedNormal [] α β).coeff.support, (mixedNormal [] α β).coeff t =
      (if α = β then 1 else 0) := by
  by_cases h : α = β
  · simp only [mixedNormal, if_pos h, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
      Finsupp.support_single _ (one_ne_zero : (1 : ℤ) ≠ 0), Finset.sum_singleton,
      Finsupp.single_eq_same]
  · simp [mixedNormal, h]
theorem Matching.eventually_clear_of_coeff {l r : List FieldLabel} (p : Matching l r)
    (hlen : l.length = r.length) (hne : l ≠ [])
    (f g : ℕ → LaurentPolynomial ℤ) (a : ℤ)
    (hf : ∀ t, ∀ᶠ N in atTop, (f N).coeff t = a * forwardKernel (p.poleOrder Prod.snd) t)
    (hg : ∀ t, ∀ᶠ N in atTop, (g N).coeff t = a * reverseKernel (p.poleOrder Prod.snd) t)
    (α β : State) (s : ℤ) :
    let L := order (wordWeight Prod.snd l) (wordWeight Prod.snd r)
    let P := mixedNormal p.residual α β
    ∀ᶠ N in atTop, ((1-T 1)^L * (f N * P)).coeff s -
      ((1-T 1)^L * (g N * P)).coeff s =
      if p.residual = [] then a * (if α = β then 1 else 0) else 0 := by
  dsimp only
  by_cases hp : p.residual = []
  · have hk := p.poleOrder_eq_of_residual_nil Prod.snd hlen hne hp
    rw [hk] at hf hg
    simpa only [hp, ite_true, sum_empty_residual] using
      eventually_coeff_clear_full f g a _ hf hg (mixedNormal p.residual α β) s
  · simpa only [if_neg hp] using eventually_coeff_clear_partial f g a _ _
      (p.poleOrder_le_of_residual_ne_nil Prod.snd hlen hp) hf hg (mixedNormal p.residual α β) s
end Fermion
end
end
section
noncomputable section
namespace Fermion
open LaurentPolynomial Filter
theorem Matching.eventually_clear_term {l r : List FieldLabel} (p : Matching l r)
    (hlen : l.length = r.length) (hne : l ≠ [])
    (hl : ∀ f ∈ l, f.1 = false) (hr : ∀ g ∈ r, g.1 = true) (α β : State) (s : ℤ) :
    let L := order (wordWeight Prod.snd l) (wordWeight Prod.snd r)
    let P := mixedNormal p.residual α β
    ∀ᶠ N in atTop, ((1-T 1)^L * (p.weight (contractionPolynomial N) * P)).coeff s -
      ((1-T 1)^L * (p.weight (fun x y => -contractionPolynomial N y x) * P)).coeff s =
      if p.residual = [] then p.weight (fun x y => kernelNumerator x.2 y.2) *
        (if α = β then 1 else 0) else 0 := by
  apply p.eventually_clear_of_coeff hlen hne
  · intro t
    simpa only [Bool.false_eq_true, ↓reduceIte] using
      (Matching.weightPoleApprox false l r p hl hr).coeff t
  · intro t
    simpa only [↓reduceIte] using (Matching.weightPoleApprox true l r p hl hr).coeff t
end Fermion
end
end
section
namespace Fermion
open Finset LaurentPolynomial
private theorem multiplier_succ_succ (L a : ℕ) :
    multiplier (L+1) (a+1) = multiplier L (a+1) - multiplier L a := by
  simp only [multiplier, pow_succ, Nat.choose_succ_succ, Nat.cast_add]
  ring
theorem iterate_kernelDifference_eq_sum (f : ℤ → ℤ) (L : ℕ) (s : ℤ) :
    (kernelDifference^[L] f) s = ∑ a ∈ range (L+1), multiplier L a * f (s-a) := by
  induction L generalizing s with
  | zero => simp [multiplier]
  | succ L ih =>
    rw [Function.iterate_succ_apply', kernelDifference, ih, ih, sum_range_succ' (n := L+1)]
    simp_rw [multiplier_succ_succ, sub_mul]
    rw [sum_sub_distrib]
    have hsum : (∑ a ∈ range (L+1), multiplier L (a+1) * f (s-(a+1 : ℕ))) +
        multiplier L 0 * f (s-(0 : ℕ)) = ∑ a ∈ range (L+1), multiplier L a * f (s-a) := by
      rw [← sum_range_succ' (fun a ↦ multiplier L a * f (s-a))]
      rw [sum_range_succ]
      simp [multiplier]
    have hshift (a : ℕ) : s-(a+1 : ℕ) = s-1-a := by push_cast; ring
    simp only [hshift] at *
    simp only [multiplier, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
      Nat.cast_zero, sub_zero] at *
    omega
theorem iterate_kernelDifference_eq_fin_sum (f : ℤ → ℤ) {L H : ℕ} (h : L ≤ H) (s : ℤ) :
    (kernelDifference^[L] f) s = ∑ a : Fin (H+1), multiplier L a * f (s-a) := by
  rw [iterate_kernelDifference_eq_sum, Fin.sum_univ_eq_sum_range (fun a : ℕ ↦ multiplier L a * f (s-a))]
  apply sum_subset_zero_on_sdiff (Finset.range_mono (by omega))
  · intro a ha
    have hla : L < a := by simpa using (mem_sdiff.mp ha).2
    simp [multiplier, Nat.choose_eq_zero_of_lt hla]
  · intro _ _
    rfl
theorem coeff_clear_pow_multiplier (f : LaurentPolynomial ℤ) (L : ℕ) (s : ℤ) :
    ((1 - T 1)^L * f).coeff s = ∑ a ∈ range (L+1), multiplier L a * f.coeff (s-a) := by
  rw [coeff_clear_pow, iterate_kernelDifference_eq_sum]
end Fermion
end
end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Continuation.Dominance ===
section
section
namespace OAI.NumberTheory.Transcendence.Curves.Kernel.Packet
open Real (exp)
open scoped Pointwise
variable {A : Finset ℂ} {R X : ℝ} {h : ℕ} (P : Packet A R X h)
  {x y : U A}
public structure Matches {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : πpath x y → E) (z : E) : Prop where
  bound : ∀ p ∈ (P.w x y).support, ‖F p‖ ≤ exp (h / 100)
  error : ‖z - ∑ p ∈ (P.w x y).support, P.w x y p • F p‖ ≤ exp (-X * h / 2)
private theorem approx_of_sum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Set E}
    {ι : Type*} {s : Finset ι} {f : ι → E} {c : ι → ℂ} {z : E} {a b d p : ℝ}
    (hf : ∀ i ∈ s, ‖f i‖ ≤ exp a)
    (hS : ∀ i ∈ s, f i ∈ S)
    (hc : ∑ i ∈ s, ‖c i‖ ≤ exp b)
    (hz : ‖z - ∑ i ∈ s, c i • f i‖ ≤ exp (d - p))
    (hp : 1 ≤ p) (hb : b ≤ d) (hd : b + a ≤ d - 1) :
    HullApprox S d p z := by
  have hnorm : ‖∑ i ∈ s, c i • f i‖ ≤ exp (d - 1) := by
    refine (norm_sum_le_of_le s (fun i hi =>
      (norm_smul_le ..).trans (mul_le_mul_of_nonneg_left (hf i hi) (norm_nonneg _)))).trans ?_
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hd
  refine ⟨?_, _, (InHull.sum fun i hi => InHull.atom (hS i hi) (c i)).mono
    (hc.trans (Real.exp_le_exp.mpr hb)), hnorm.trans (Real.exp_le_exp.mpr (by linarith)), hz⟩
  have diff := hz.trans (Real.exp_le_exp.mpr (sub_le_sub_left hp d))
  rw [← sub_add_cancel z (∑ i ∈ s, c i • f i)]
  refine (norm_add_le ..).trans ((add_le_add diff hnorm).trans ?_)
  calc
    _ ≤ exp (d - 1) * exp 1 := by
      simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left
        (Real.add_one_le_exp 1) (Real.exp_pos (d - 1)).le
    _ = _ := by rw [← Real.exp_add, sub_add_cancel]
variable {P}
theorem Matches.approx
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : πpath x y → E} {z : E} (hz : P.Matches F z)
    (hR : 1 ≤ overhead R) (hX : 100 * overhead R ≤ X) (hh : 4 ≤ h)
    {S : Set E} (hS : ∀ p ∈ (P.w x y).support, F p ∈ S) :
    HullApprox S (4 * overhead R * h) (X * h / 4) z := by
  have h4 : (4 : ℝ) ≤ h := by exact_mod_cast hh
  have hcost := mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg' (α := ℝ) h)
  have hprec := mul_le_mul_of_nonneg_right hX (Nat.cast_nonneg' (α := ℝ) h)
  apply approx_of_sum hz.bound hS (P.mass x y)
  · exact hz.error.trans (Real.exp_le_exp.mpr (by linarith))
  all_goals linarith
theorem Matches.approx_off
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : πpath x y → E} {z : E} (hz : P.Matches F z)
    (hR : 1 ≤ overhead R) (hX : 100 * overhead R ≤ X) (hh : 4 ≤ h)
    {S : Set E} (hS : ∀ p ∈ (P.w x y).support, F p ∈ S)
    (hx : InCore R x) (hy : InCore R y) (hxy : dist x y ≤ 1 / overhead R) :
    HullApprox S (-(h / 2 : ℝ)) (X * h / 4)
      (F (direct x y) - (P.w x y (direct x y))⁻¹ • z) := by
  classical
  let d := direct x y
  let w := P.w x y
  let c := (w d)⁻¹
  let s := w.support.erase d
  have hwd : exp (-overhead R * h) ≤ ‖w d‖ := P.direct_lower hx hy hxy
  have hp := (Real.exp_pos _).trans_le hwd
  have hne : w d ≠ 0 := norm_pos_iff.mp hp
  have hc : ‖c‖ ≤ exp (overhead R * h) := by
    have := inv_anti₀ (Real.exp_pos _) hwd
    rwa [← norm_inv, neg_mul, Real.exp_neg, inv_inv] at this
  have h4 : (4 : ℝ) ≤ h := by exact_mod_cast hh
  have hcost := mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg' (α := ℝ) h)
  have hprec := mul_le_mul_of_nonneg_right hX (Nat.cast_nonneg' (α := ℝ) h)
  refine approx_of_sum (s := s) (c := fun p => -(c * w p)) (b := -(h : ℝ))
    (fun p hp => hz.bound p (Finset.mem_of_mem_erase hp))
    (fun p hp => hS p (Finset.mem_of_mem_erase hp)) ?_ ?_ (by linarith) (by linarith) (by linarith)
  · simp only [norm_neg, norm_mul, ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left
      (P.off_direct hx hy hxy s (Finset.notMem_erase _ _)) (norm_nonneg _)).trans ?_
    apply le_of_eq
    rw [mul_comm, mul_assoc, ← norm_mul]
    change _ * ‖w d * (w d)⁻¹‖ = _
    rw [mul_inv_cancel₀ hne, norm_one, mul_one]
  · have hd : d ∈ w.support := Finsupp.mem_support_iff.mpr hne
    have e :
        c • (∑ p ∈ w.support, w p • F p) =
          F d + c • (∑ p ∈ s, w p • F p) := by
      rw [← Finset.add_sum_erase _ _ hd, smul_add, smul_smul]
      dsimp only [c]
      rw [inv_mul_cancel₀ hne, one_smul]
    change ‖F d - c • z - _‖ ≤ _
    simp only [neg_smul, Finset.sum_neg_distrib, mul_smul, ← Finset.smul_sum]
    rw [sub_neg_eq_add, sub_add_eq_add_sub, ← e, ← smul_sub]
    refine (norm_smul_le ..).trans ?_
    rw [norm_sub_rev]
    exact (mul_le_mul hc hz.error (norm_nonneg _) (Real.exp_pos _).le).trans
      (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith))
theorem Matches.approx_inv
    {E : Type*} [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E]
    {F : πpath x y → E} {z : E} (hz : P.Matches F z)
    (hR : 1 ≤ overhead R) (hX : 100 * overhead R ≤ X) (hh : 4 ≤ h)
    {S : Set E} (hS : ∀ p ∈ (P.w x y).support, F p ∈ S)
    (hx : InCore R x) (hy : InCore R y) (hxy : dist x y ≤ 1 / overhead R)
    (hone : ‖(1 : E)‖ ≤ 1) (hd : F (direct x y) = 1) :
    IsUnit z ∧ HullApprox (S ^ ⌈X⌉₊) (4 * overhead R * h) (X * h / 4)
      (Ring.inverse z) := by
  have hwd := P.direct_lower hx hy hxy
  have hne := norm_pos_iff.mp ((Real.exp_pos _).trans_le hwd)
  have h1 : 1 ∈ S := hd ▸ hS _ (Finsupp.mem_support_iff.mpr hne)
  have hc : ‖(P.w x y (direct x y))⁻¹‖ ≤ exp (overhead R * h) := by
    have := inv_anti₀ (Real.exp_pos _) hwd
    rwa [← norm_inv, neg_mul, Real.exp_neg, inv_inv] at this
  have h4 : (4 : ℝ) ≤ h := by exact_mod_cast hh
  have hn : X * h / 4 ≤ ⌈X⌉₊ * (h / 2 : ℝ) := by
    have hx : 0 ≤ X := by linarith
    have := mul_le_mul_of_nonneg_right (Nat.le_ceil X) (Nat.cast_nonneg' (α := ℝ) h)
    linarith [mul_nonneg hx (Nat.cast_nonneg' (α := ℝ) h)]
  have off := hz.approx_off hR hX hh hS hx hy hxy
  rw [hd] at off
  obtain ⟨hu, hm⟩ := off.inverse_of_scaled (inv_ne_zero hne) hc (by linarith) hone h1 hn
  have hcost := mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg' (α := ℝ) h)
  exact ⟨hu, hm.weaken (by linarith)⟩
end OAI.NumberTheory.Transcendence.Curves.Kernel.Packet
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Braid.Spec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid
open Arith MatrixApprox
public structure Shape where
  A : Type
  B : Type
  U : Type
  X : Type
  Y : Type
  R : Type
  V : Type
  [finA : Fintype A]
  [finB : Fintype B]
  [finU : Fintype U]
  [finX : Fintype X]
  [finY : Fintype Y]
  [finR : Fintype R]
  [finV : Fintype V]
  [neA : Nonempty A]
  [neB : Nonempty B]
  [neU : Nonempty U]
  [neX : Nonempty X]
  [neY : Nonempty Y]
  [neR : Nonempty R]
  [neV : Nonempty V]
  sendA : A → X → R
  sendB : B → Y → V
namespace Shape
public noncomputable instance _inst_0645_finA_1 : (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape) → Fintype.{0} self.A := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.finA
public noncomputable instance _inst_0645_finB_2 : (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape) → Fintype.{0} self.B := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.finB
public noncomputable instance _inst_0645_finU_3 : (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape) → Fintype.{0} self.U := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.finU
public noncomputable instance _inst_0645_finX_4 : (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape) → Fintype.{0} self.X := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.finX
public noncomputable instance _inst_0645_finY_5 : (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape) → Fintype.{0} self.Y := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.finY
public noncomputable instance _inst_0645_finR_6 : (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape) → Fintype.{0} self.R := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.finR
public noncomputable instance _inst_0645_finV_7 : (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape) → Fintype.{0} self.V := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.finV
public noncomputable instance _inst_0645_neA_8 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape), Nonempty.{1} self.A := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.neA
public noncomputable instance _inst_0645_neB_9 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape), Nonempty.{1} self.B := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.neB
public noncomputable instance _inst_0645_neU_10 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape), Nonempty.{1} self.U := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.neU
public noncomputable instance _inst_0645_neX_11 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape), Nonempty.{1} self.X := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.neX
public noncomputable instance _inst_0645_neY_12 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape), Nonempty.{1} self.Y := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.neY
public noncomputable instance _inst_0645_neR_13 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape), Nonempty.{1} self.R := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.neR
public noncomputable instance _inst_0645_neV_14 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape), Nonempty.{1} self.V := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Shape.neV
variable (P : Shape)
public abbrev Msg := P.A × P.B × P.U
public def N : ℝ := logCard P.A + logCard P.B
public structure Valid (s n : ℕ) : Prop where
  size : (s : ℝ)^30 ≤ P.N
  digits : Real.log P.N ≤ Real.log n / (s : ℝ)^30
  rails : logCard P.X + logCard P.Y ≤ 10 * P.N
  returnA : logCard P.R ≤ logCard P.X + (s : ℝ) ^ (-30 : ℤ)
  returnB : logCard P.V ≤ logCard P.Y + (s : ℝ) ^ (-30 : ℤ)
open scoped Classical in
public def Reach (r h : ℝ) {S : Type} [Fintype S]
    (ga : P.X → Matrix S S ℂ) (gb : P.Y → Matrix S S ℂ) : Prop :=
  ∃ (A : P.X → Matrix S S ℂ) (B : P.Y → Matrix S S ℂ),
    (∀ x, LowRank r (A x - ga x)) ∧
    (∀ y, LowRank r (B y - gb y)) ∧
    ∃ (α : P.A → ℂ) (β : P.B → ℂ) (γ : P.Msg → P.X → P.Y → ℂ)
      (i : Matrix S P.Msg ℂ) (j : Matrix P.Msg S ℂ),
      ∀ (o o' : P.Msg) x x' y y' a b,
        P.sendA a x = P.sendA o'.1 x' →
        P.sendB b y = P.sendB o'.2.1 y' →
        ‖α a * β b * γ o' x' y' * (j * B y * A x * i) o' o -
          (if o = o' ∧ x = x' ∧ y = y' ∧ a = o.1 ∧ b = o.2.1 then 1 else 0)‖ ≤ Real.exp h
end Shape
open Filter
public def NoBraid : Prop :=
  ∀ᶠ s : ℕ in atTop, ∀ᶠ D : ℝ in atTop,
    ∀ (n : ℕ) [NeZero n] (P : Shape), P.Valid s n →
    ∀ (S : Type) [Fintype S] [Nonempty S], Nat.card S = Nat.card P.Msg →
      logCard S ≤ D ^ (0.0001 : ℝ) →
    ∀ (A : P.X → Matrix S S qbar) (B : P.Y → Matrix S S qbar),
      affineHeight (fun i : P.X × S × S => A i.1 i.2.1 i.2.2) ≤ (s : ℝ)^100 * D →
      affineHeight (fun i : P.Y × S × S => B i.1 i.2.1 i.2.2) ≤ (s : ℝ)^100 * D →
      P.Reach ((s : ℝ) ^ (-1000000 : ℤ) * Nat.card S) (-(D ^ (0.1 : ℝ)))
        (fun x => (A x).map (↑)) (fun y => (B y).map (↑)) →
      ¬ Often (1 / s) (fun σ =>
        let a x := (A x).map (fun z => (σ z : ℂ))
        let b y := (B y).map (fun z => (σ z : ℂ))
        (∀ x, MatSmall ((s : ℝ)^200 * D) (a x)) ∧
        (∀ y, MatSmall ((s : ℝ)^200 * D) (b y)) ∧
        CleanNear s n (logCard P.A) P.N
          ((s : ℝ) ^ (-2000000 : ℤ) * Nat.card S) (-((s : ℝ)^2000000 * D)) a b)
end OAI.NumberTheory.Transcendence.Exponential.Braid
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Instructions.Ported ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid.Ported
open scoped Classical
variable {X Y I M Z K R : Type} {slot : M → K} {read : K → I → R} {b b' : ℝ}
  {f g : X → Matrix (I × M × Z) (I × M × Z) ℂ}
theorem mono (h : Ported slot read b g) (hb : b ≤ b') :
    Ported slot read b' g := by
  obtain ⟨P, inst, ne, hb', rest⟩ := h
  exact ⟨P, inst, ne, hb'.trans hb, rest⟩
theorem precomp (h : Ported slot read b g) (a : Y → X) :
    Ported slot read b (fun y => g (a y)) := by
  obtain ⟨P, inst, ne, hb, U, V, h⟩ := h
  exact ⟨P, inst, ne, hb, fun p y => U p (a y), V, fun y => h (a y)⟩
theorem relax [Nonempty I] {K' R' : Type} {slot' : M → K'} {read' : K' → I → R'}
    (h : Ported slot read b g)
    (hs : ∀ m' m, slot m' = slot m → slot' m' = slot' m)
    (hr : ∀ m i' i, read' (slot' m) i' = read' (slot' m) i →
      read (slot m) i' = read (slot m) i) :
    Ported slot' read' b g := by
  obtain ⟨P, inst, ne, hb, U, V, h⟩ := h
  refine ⟨P, inst, ne, hb, fun p x r => Matrix.of fun m' m =>
    if slot m' = slot m then
      U p x (read (slot m) (Function.invFun (read' (slot' m)) r)) m' m
    else 0, V, ?_⟩
  intro x i' m' z' i m z
  rw [h]
  by_cases h₁ : i' = i
  · by_cases h₂ : slot m' = slot m
    · simp only [h₁, h₂, hs m' m h₂, and_self, ↓reduceIte, Matrix.of_apply]
      rw [hr m _ i (Function.invFun_eq ⟨i, rfl⟩)]
    · simp [h₂]
  · simp [h₁]
theorem one [DecidableEq I] [DecidableEq M] [DecidableEq Z] :
    Ported slot read 0
      (fun _ : X => (1 : Matrix (I × M × Z) (I × M × Z) ℂ)) := by
  refine ⟨Unit, inferInstance, inferInstance, logCard_unit.le,
    fun _ _ _ => 1, fun _ => 1, ?_⟩
  intros
  simp [Matrix.one_apply]
  grind
section mul
variable [Fintype I] [Fintype M] [Fintype Z]
theorem mul (hf : Ported slot read b f) (hg : Ported slot read b' g) :
    Ported slot read (b + b') (fun x => f x * g x) := by
  obtain ⟨P, instP, neP, hP, A, C, hf⟩ := hf
  obtain ⟨Q, instQ, neQ, hQ, B, D, hg⟩ := hg
  refine ⟨P × Q, inferInstance, inferInstance,
    (logCard_prod P Q).le.trans (add_le_add hP hQ),
    fun p x r => Matrix.of fun m' m =>
      ∑ n, if slot n = slot m then A p.1 x r m' n * B p.2 x r n m else 0,
    fun p => C p.1 * D p.2, ?_⟩
  intro x i' m' z' i m z
  beta_reduce
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single i]
  swap
  · intro j hj
    rw [Fintype.sum_prod_type]
    simp [hg, hj]
  rw [Fintype.sum_prod_type]
  split_ifs with h
  swap
  · apply Finset.sum_eq_zero
    intro n _
    apply Finset.sum_eq_zero
    intro t _
    rw [hf, hg]
    split_ifs <;> grind
  rcases h with ⟨rfl, hm⟩
  simp only [Matrix.of_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Matrix.mul_apply, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hf, hg, Fintype.sum_prod_type]
  by_cases hn : slot n = slot m
  · simp only [hm, hn, and_self, ↓reduceIte]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  · simp [hn]
theorem list_prod [DecidableEq I] [DecidableEq M] [DecidableEq Z]
    {ι : Type*} {g : ι → X → Matrix (I × M × Z) (I × M × Z) ℂ}
    {b : ι → ℝ} {l : List ι}
    (hg : ∀ i ∈ l, Ported slot read (b i) (g i)) :
    Ported slot read (l.map b).sum
      (fun x => (l.map (fun i => g i x)).prod) := by
  induction l with
  | nil => simpa using (one (slot := slot) (read := read) (X := X) (Z := Z))
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact mul (hg i (by simp)) (ih fun j hj => hg j (by simp [hj]))
end mul
theorem mux {J : Type} [Fintype K] [Nonempty K] [DecidableEq K] [DecidableEq J]
    {g : K → X → Matrix (I × M × Z) (I × M × Z) ℂ}
    {g' : X → Matrix (I × (K × M) × J × Z) (I × (K × M) × J × Z) ℂ}
    (hg : ∀ k, Ported (fun _ => ()) (fun _ => read k) b (g k))
    (h : ∀ x i' k' m' j' z' i k m j z,
      g' x (i', (k', m'), j', z') (i, (k, m), j, z) =
        if k' = k ∧ j' = j then g k x (i', m', z') (i, m, z) else 0) :
    Ported Prod.fst read (logCard K + b) g' := by
  choose P inst ne hb U V hu using hg
  have : Nonempty (Sigma P) := by
    let k : K := Classical.arbitrary _
    exact ⟨⟨k, Classical.choice (ne k)⟩⟩
  refine ⟨Sigma P, inferInstance, inferInstance, ?_,
    fun p x r => Matrix.of fun m' m =>
      if p.1 = m.1 then U p.1 p.2 x r m'.2 m.2 else 0,
    fun p => Matrix.of fun z' z =>
      if z'.1 = z.1 then V p.1 p.2 z'.2 z.2 else 0, ?_⟩
  · rw [logCard_le_iff_le_exp, Nat.card_sigma, Nat.cast_sum, Real.exp_add, exp_logCard,
        @Nat.card_eq_fintype_card K, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun k _ => logCard_le_iff_le_exp.mp (hb k)
  · rintro x i' ⟨k', m'⟩ ⟨j', z'⟩ i ⟨k, m⟩ ⟨j, z⟩
    rw [h, hu, Fintype.sum_sigma, Fintype.sum_eq_single k]
    · by_cases hk : k' = k
      · by_cases hj : j' = j
        · simp [hk, hj]
        · simp [hj]
      · simp [hk]
    · intro a ha
      simp [ha]
theorem shift {read : I → R} [Fintype K] [Nonempty K] [DecidableEq I] [DecidableEq M]
    {g : X → Matrix (I × (K × M) × Z) (I × (K × M) × Z) ℂ}
    (v : Matrix (K × Z) (K × Z) ℂ)
    (h : ∀ x i' k' m' z' i k m z,
      g x (i', (k', m'), z') (i, (k, m), z) =
        if i' = i ∧ m' = m then v (k', z') (k, z) else 0) :
    Ported (fun _ => ()) (fun _ => read) (2 * logCard K) g := by
  refine ⟨K × K, inferInstance, inferInstance, by rw [logCard_prod, two_mul],
    fun p _ _ => Matrix.of fun m' m =>
      if p = (m'.1, m.1) ∧ m'.2 = m.2 then 1 else 0,
    fun p => Matrix.of fun z' z => v (p.1, z') (p.2, z), ?_⟩
  rintro x i' ⟨k', m'⟩ z' i ⟨k, m⟩ z
  rw [h, Fintype.sum_eq_single (k', k)]
  · by_cases hm : m' = m <;> simp [hm]
  · intro p hp
    simp [hp]
end OAI.NumberTheory.Transcendence.Exponential.Braid.Ported
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Instructions.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Instructions
open MatrixApprox
section
variable {S : Type*} [Fintype S] [d : DecidableEq S]
public def flat (β : ℂ) (w : S → ℕ) (l : ℕ) : Coord S S ℂ where
  mat := Matrix.diagonal fun i => (Complex.exp β ^ l) ^ w i
  inv := Matrix.diagonal fun i => ((Complex.exp β ^ l) ^ w i)⁻¹
  mat_inv := by
    intro d'
    have hd : d' = d := Subsingleton.elim _ _
    subst d'
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h, Complex.exp_ne_zero]
  inv_mat := by
    intro d'
    have hd : d' = d := Subsingleton.elim _ _
    subst d'
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h, Complex.exp_ne_zero]
end
variable {B : Probe.Board}
public def colPhase (κ : (ZMod B.n)ˣ) (i : B.Island) (c : B.Col)
    (x : B.Arg i) (r : B.Reads i) : ℂ :=
  ZMod.stdAddChar
    (κ.val * ∑ a : B.Row, ∑ j : B.I i, ((x (a,c) j).val : ZMod B.n) * r (a,c) j)
public structure Columns (B : Probe.Board) where
  S : Type
  [finS : Fintype S]
  [decS : DecidableEq S]
  [neS : Nonempty S]
  wt : S → ℕ
  raw : (i : B.Island) → B.Slot → B.Col → B.Arg i → Matrix S S qbar
  Aux : Type
  Spine : Type
  [finAux : Fintype Aux]
  [finSpine : Fintype Spine]
  [decAux : DecidableEq Aux]
  [decSpine : DecidableEq Spine]
  [neAux : Nonempty Aux]
  [neSpine : Nonempty Spine]
namespace Columns
public noncomputable instance _inst_4d69_finS_1 : {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} → (self : OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns B) → Fintype.{0} self.S := @_root_.OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns.finS
public noncomputable instance _inst_4d69_decS_2 : {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} → (self : OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns B) → DecidableEq.{1} self.S := @_root_.OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns.decS
public noncomputable instance _inst_4d69_neS_3 : ∀ {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} (self : OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns B), Nonempty.{1} self.S := @_root_.OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns.neS
public noncomputable instance _inst_4d69_finAux_4 : {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} → (self : OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns B) → Fintype.{0} self.Aux := @_root_.OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns.finAux
public noncomputable instance _inst_4d69_finSpine_5 : {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} → (self : OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns B) → Fintype.{0} self.Spine := @_root_.OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns.finSpine
public noncomputable instance _inst_4d69_decAux_6 : {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} → (self : OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns B) → DecidableEq.{1} self.Aux := @_root_.OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns.decAux
public noncomputable instance _inst_4d69_decSpine_7 : {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} → (self : OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns B) → DecidableEq.{1} self.Spine := @_root_.OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns.decSpine
public noncomputable instance _inst_4d69_neAux_8 : ∀ {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} (self : OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns B), Nonempty.{1} self.Aux := @_root_.OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns.neAux
public noncomputable instance _inst_4d69_neSpine_9 : ∀ {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} (self : OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns B), Nonempty.{1} self.Spine := @_root_.OAI.NumberTheory.Transcendence.Exponential.Instructions.Columns.neSpine
variable (C : Columns B)
public abbrev Labels := B.Sig × C.Aux × C.Spine
public abbrev Basis := Coord C.Labels C.S ℂ
public def gauge (β : ℂ) (G : C.Basis) (l : ℕ) : C.Basis :=
  G.comp (flat β C.wt l)
public def express (β : ℂ) (G : C.Basis) (i : B.Island) (k : B.Slot)
    (A : Matrix C.S C.S ℂ) : Matrix C.Labels C.Labels ℂ :=
  let g := C.gauge β G (B.pos i k)
  g.change g A
public def ideal (pad : B.Pad) (κ : (ZMod B.n)ˣ) (i : B.Island) (k : B.Slot)
    (c : B.Col) (x : B.Arg i) : Matrix C.Labels C.Labels ℂ :=
  Matrix.diagonal (fun z => colPhase κ i c x (B.reads pad i k z.1))
public def rankBudget : ℝ := Fintype.card C.S / (B.b : ℝ)^600
public def Reference (β : qbar) (D : ℝ) : Prop :=
  ∃ (pad : B.Pad) (κ : (ZMod B.n)ˣ) (G : C.Basis),
    B.Reference pad ∧ G.Small (D / (B.b : ℝ)^600) ∧
    ∀ i k c x, Near C.rankBudget (-(D ^ (0.99 : ℝ)))
      (C.express β G i k ((C.raw i k c x).map (fun a => (a : ℂ))))
      (C.ideal pad κ i k c x)
public def Saving (β : qbar) (D : ℝ) (σ : GQ) : Prop :=
  σ β = β ∧
  (∀ i k c x, MatSmall (D / (B.b : ℝ)^600)
    ((C.raw i k c x).map (fun a => (σ a : ℂ)))) ∧
  ∃ (pad : B.Pad) (G : C.Basis),
    B.Masked pad ∧ G.Small (D / (B.b : ℝ)^600) ∧
    ∀ i k c, ∃ clean : B.Arg i → Matrix C.Labels C.Labels ℂ,
      Braid.Ported (fun _ => ()) (fun _ => B.reads pad i k) ((B.b : ℝ)^2000) clean ∧
      ∀ x, Near C.rankBudget (-((B.b : ℝ)^1000 * D))
        (C.express β G i k ((C.raw i k c x).map (fun a => (σ a : ℂ))))
        (clean x)
public structure Valid (β : qbar) (wtMax : ℕ) (D : ℝ) : Prop where
  wt_le : ∀ j, C.wt j ≤ wtMax
  size : logCard C.S ≤ D ^ (0.00001 : ℝ)
  aux_size : logCard C.Aux ≤ B.r * (B.b : ℝ)^200
  height : ∀ i k c, Arith.affineHeight
    (fun z : B.Arg i × C.S × C.S => C.raw i k c z.1 z.2.1 z.2.2) ≤ D / (B.b : ℝ)^600
  reference : C.Reference β D
  saving : Arith.Often (1 / (B.s : ℝ)) (C.Saving β D)
end Columns
open Filter
public def NoColumn : Prop :=
  ∀ᶠ s : ℕ in atTop, ∀ B : Probe.Board, s = B.s → B.Valid →
    ∀ (β : qbar) (wtMax : ℕ), ∀ᶠ D : ℝ in atTop, ∀ C : Columns B,
      ¬ C.Valid β wtMax D
end OAI.NumberTheory.Transcendence.Exponential.Instructions
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Lift.Spec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift
open Probe Drive PolyAction Arith Filter
open scoped Matrix
public structure Seed (B : Board) where
  F : IntermediateField ℚ ℂ
  K : IntermediateField ℚ ℂ
  [nfF : NumberField F]
  [nfK : NumberField K]
  α : Scale
  β : qbar
  ι : Type
  [dec : DecidableEq ι]
  [fin : Fintype ι]
  V : Vertex F ι
  d : ℕ
  x : ι → ℤ
  M : (i : B.Island) → B.I i → Matrix (B.I i) (Mon ι d) ℤ
  ev : B.W → ℂ
  u : (i : B.Island) → B.Slot → B.I i → Mon ι d → ℂ
  β_mem : (β : ℂ) ∈ K
  decks : ∃ c ≤ B.b, V.HasDecks False 1 c
  card_ι : Nat.card ι ≤ B.b
  card_Mon : Nat.card (Mon ι d) ≤ B.b
  d_le : d ≤ B.b
  x_le (t) : (x t).natAbs ≤ B.b
  M_le (i j a m) : |(M i j a m : ℝ)| ≤ Real.exp B.b
  ev_indep : LinearIndependent ℚ ev
  u_light (i k j m) :
    ∃ v, α.Light v ∧ α.Rep v (u i k j m) ∧ ∀ᶠ r in α.ultra, v r ∈ K
  law (i k j) :
    (α.ι (Complex.exp β)) ^ B.pos i k •
        (u i k j ᵥ* affMat d (V.P.val.map α.ι) 0) =
      (ev ᵥ* (B.T i k).map (Int.castRingHom ℂ)) ᵥ* (M i j).map (Int.castRingHom ℂ)
namespace Seed
public noncomputable instance _inst_8f3b_dec_1 : {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} → (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Seed B) → DecidableEq.{1} self.ι := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Seed.dec
public noncomputable instance _inst_8f3b_fin_2 : {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} → (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Seed B) → Fintype.{0} self.ι := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Seed.fin
public noncomputable instance _inst_8f3b_nfF_3 : ∀ {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Seed B), NumberField.{0} ↥self.F := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Seed.nfF
public noncomputable instance _inst_8f3b_nfK_4 : ∀ {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Seed B), NumberField.{0} ↥self.K := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Seed.nfK
variable {B : Board} (S : Seed B)
public def Activates {n : ℕ} (κ : (ZMod n)ˣ) : Prop :=
  ∀ i j, (S.M i j).map (Int.castRingHom (ZMod n)) *ᵥ
      evalVec S.d (fun t => (S.x t : ZMod n)) =
    Pi.single j (κ : ZMod n)
public def Rel {n : ℕ} [NeZero n] (σ : GK S.F) (τ : (ZMod n)ˣ) (i : B.Island)
    (a a' : B.I i → ZMod n) : Prop :=
  ∀ j,
    (a ᵥ* (S.M i j).map (Int.castRingHom (ZMod n))) ᵥ*
        affMat S.d (S.V.galMod n σ)⁻¹.val 0 =
      (τ : ZMod n) • (a' ᵥ* (S.M i j).map (Int.castRingHom (ZMod n)))
public def Saves (pad : B.Pad) : Prop :=
  Often (B.s : ℝ)⁻¹ fun σ =>
    σ ∈ GK S.K ∧ ∃ h : σ ∈ GK S.F, ∃ (pad' : B.Pad) (τ : (ZMod B.n)ˣ),
      B.Masked pad' ∧ ∀ i t, S.Rel ⟨σ, h⟩ τ i (pad i t) (pad' i t)
end Seed
public def NoLift : Prop :=
  ∀ᶠ s : ℕ in atTop, ∀ B : Board, B.s = s → B.Valid →
    ∀ (S : Seed B) (κ : (ZMod B.n)ˣ), S.Activates κ →
      ∀ pad, B.Reference pad → S.Saves pad → False
end OAI.NumberTheory.Transcendence.Exponential.Lift
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Displacement.Code ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness
open Matrix MvPolynomial PolyAction
variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν]
variable {G : Subgroup (GL ι ℂ)} {x : Coord ι ν → ℂ} {y : ℂ}
variable (H : Witness G x y) {J N : ℕ}
public def seed (i : Fin (H.e + 1)) : Fin H.e → MvPolynomial (Coord ι ν) ℤ :=
  Fin.lastCases H.u (fun t => Pi.single t H.d) i
@[simp] lemma seed_top : H.seed (Fin.last _) = H.u := by simp [seed]
@[simp] lemma seed_low (t : Fin H.e) : H.seed t.castSucc = Pi.single t H.d := by simp [seed]
public def dBase : ℕ :=
  max H.d.totalDegree (max
    (Finset.univ.sup fun i => Finset.univ.sup fun j => (H.seed i j).totalDegree)
    (Finset.univ.sup fun i => Finset.univ.sup fun j => (H.c i j).totalDegree))
public def deg (J N : ℕ) : ℕ :=
  J + (N + 1) * H.dBase
public abbrev Track (J N : ℕ) :=
  Fin H.e × Mon (Coord ι ν) (H.deg J N)
public abbrev Space (J N : ℕ) :=
  Option (Fin H.e ⊕ Fin H.e) × H.Track J N
public abbrev ArgA (J : ℕ) := Fin (H.e + 1) × Mon (Coord ι ν) J
public abbrev ArgB (J : ℕ) := Fin H.e × Mon (Coord ι ν) J
public def runP (N l : ℕ) (i : Fin (H.e+1)) (m : Mon (Coord ι ν) J) (r : Fin H.e) :
    MvPolynomial (Coord ι ν) ℤ :=
  monomial m.val 1 * (H.d ^ (N-l) * ((H.c ^ l) *ᵥ H.seed i) r)
private lemma totalDegree_running (l : ℕ) (i : Fin (H.e+1)) (r : Fin H.e) :
    (((H.c ^ l) *ᵥ H.seed i) r).totalDegree ≤ (l+1) * H.dBase := by
  induction l generalizing r with
  | zero =>
    rw [pow_zero, one_mulVec, zero_add, one_mul, dBase]
    refine le_max_of_le_right (le_max_of_le_left ?_)
    exact Finset.le_sup_of_le (Finset.mem_univ i) (Finset.le_sup_of_le (Finset.mem_univ r) le_rfl)
  | succ l ih =>
    rw [pow_succ', ← mulVec_mulVec, Nat.add_comm (l+1) 1, add_mul, one_mul]
    apply totalDegree_finsetSum_le
    intro j _
    refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ (ih j))
    unfold dBase
    refine le_max_of_le_right (le_max_of_le_right ?_)
    exact Finset.le_sup_of_le (Finset.mem_univ r) (Finset.le_sup_of_le (Finset.mem_univ j) le_rfl)
lemma totalDegree_runP {l : ℕ} (hl : l ≤ N) (i : Fin (H.e+1)) (m : Mon (Coord ι ν) J)
    (r : Fin H.e) :
    (H.runP N l i m r).totalDegree ≤ H.deg J N := by
  unfold runP deg
  refine (totalDegree_mul _ _).trans (Nat.add_le_add
    ((totalDegree_monomial_le _ _).trans m.le) ?_)
  rw [show N+1 = (N-l) + (l+1) by omega, add_mul]
  exact (totalDegree_mul _ _).trans (Nat.add_le_add
    ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (le_max_left ..)))
    (H.totalDegree_running ..))
public def column (N l : ℕ) (i : Fin (H.e+1)) (m : Mon (Coord ι ν) J) :
    H.Track J N → ℤ :=
  fun p => coeffVec _ (H.runP N l i m p.1) p.2
variable {R : Type*} [CommRing R]
public def probe (z : Coord ι ν → R) (b : Fin H.e → R) :
    H.Track J N → R :=
  fun p => b p.1 * evalVec _ z p.2
lemma probe_dot_column {l : ℕ} (hl : l ≤ N) (i : Fin (H.e+1)) (m : Mon (Coord ι ν) J)
    (z : Coord ι ν → R) (b : Fin H.e → R) :
    H.probe z b ⬝ᵥ (fun p => (H.column N l i m p : R)) =
      (aeval z H.d ^ (N-l) *
        ((b ᵥ* (H.c.map (aeval z) ^ l)) ⬝ᵥ (aeval z ∘ H.seed i))) *
      evalVec J z m := by
  rw [dotProduct, Fintype.sum_prod_type, ← dotProduct_mulVec, dotProduct, Finset.mul_sum,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  simp only [probe, column, mul_assoc, ← Finset.mul_sum]
  have hs : (∑ i', evalVec (H.deg J N) z i' * ↑(coeffVec _ (H.runP N l i m r) i')) =
      aeval z (H.runP N l i m r) := by
    change (evalVec (H.deg J N) z ⬝ᵥ _) = _
    rw [dotProduct_comm]
    exact map_coeffVec_dotProduct (Int.castRingHom R) z (H.totalDegree_runP hl i m r)
  rw [hs, runP, map_mul, aeval_monomial, map_one, one_mul, map_mul, _root_.map_pow]
  let f := (aeval z (R := ℤ)).toRingHom
  rw [show aeval z (((H.c ^ l) *ᵥ H.seed i) r) = _ from f.map_mulVec _ _ _, Matrix.map_pow]
  unfold f evalVec
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  ring
lemma aeval_seed_low (z : Coord ι ν → R) (t : Fin H.e) :
    aeval z ∘ H.seed t.castSucc = Pi.single t (aeval z H.d) := by
  rw [seed_low]
  funext j
  simp [Pi.single_apply, apply_ite (aeval z)]
public def fstLane : Fin H.e := ⟨0, H.e_pos⟩
lemma probe_dot_zero {l : ℕ} (hl : l ≤ N) (m : Mon (Coord ι ν) J) (z : Coord ι ν → R)
    (b : Fin H.e → R) :
    H.probe z b ⬝ᵥ (fun p => (H.column N l 0 m p : R)) =
      (aeval z H.d ^ (N-l+1) * ((b ᵥ* (H.c.map (aeval z) ^ l)) H.fstLane)) *
      evalVec J z m := by
  rw [probe_dot_column _ hl, show (0 : Fin (H.e+1)) = H.fstLane.castSucc from rfl,
    aeval_seed_low, dotProduct_single, pow_succ]
  ring
public def tagRow {R' : Type*} (χ : H.Track J N → R')
    (η ψ : Fin H.e → H.Track J N → R') :
    H.Space J N → R' :=
  fun p => p.1.elim χ (Sum.elim η ψ) p.2
public def diff (i : Fin (H.e+1)) (j : Fin H.e) : Fin (H.e+1) :=
  ⟨i.val - 1 - j.val, by omega⟩
public def matA (J N l : ℕ) : Matrix (H.Space J N) (H.ArgA J) ℤ :=
  .of fun p im =>
    H.tagRow
      (H.column N l im.1 im.2)
      (fun j => if j.val < im.1.val then H.column N l (H.diff im.1 j) im.2 else 0)
      0
      p
public def matB (J N l : ℕ) : Matrix (H.Space J N) (H.ArgB J) ℤ :=
  .of fun p im =>
    H.tagRow
      0
      (Pi.single im.1 ((-(l:ℤ)) • H.column N l 0 im.2))
      (Pi.single im.1 (H.column N l 0 im.2))
      p
variable (χ : H.Track J N → R) (η ψ : Fin H.e → H.Track J N → R)
lemma row_matA (l : ℕ) (i : Fin (H.e+1)) (m : Mon (Coord ι ν) J) :
    ((H.tagRow χ η ψ) ᵥ* ((H.matA J N l).map (Int.castRingHom R))) (i,m) =
      χ ⬝ᵥ (fun p => (H.column N l i m p : R)) +
      ∑ j, if j.val < i.val then
        η j ⬝ᵥ (fun p => (H.column N l (H.diff i j) m p : R)) else 0 := by
  rw [vecMul, dotProduct, Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_sum_type]
  simp [tagRow, matA, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp
lemma row_matB (l : ℕ) (i : Fin H.e) (m : Mon (Coord ι ν) J) :
    ((H.tagRow χ η ψ) ᵥ* ((H.matB J N l).map (Int.castRingHom R))) (i,m) =
      -(l:R) * (η i ⬝ᵥ (fun p => (H.column N l 0 m p : R))) +
      ψ i ⬝ᵥ (fun p => (H.column N l 0 m p : R)) := by
  rw [vecMul, dotProduct, Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_sum_type]
  simp [tagRow, matB, Pi.single_apply, ite_apply, dotProduct]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)
public def wpowers : Fin H.e → ℂ := fun r => H.w ^ r.val
public def evalTrack : H.Track J N → ℂ :=
  ((aeval x H.d ^ (N+1))⁻¹) • H.probe x H.wpowers
public def ev (t : ℂ) : H.Space J N → ℂ :=
  H.tagRow H.evalTrack
    (fun j => ((t-H.w) * t ^ j.val) • H.evalTrack)
    (fun j => t ^ (H.e+1+j.val) • H.evalTrack - t ^ j.val • (H.D ∘ H.evalTrack))
lemma wpowers_mul (l : ℕ) :
    H.wpowers ᵥ* (H.c.map (aeval x) ^ l) =
      (aeval x H.d * y) ^ l • H.wpowers := by
  have hone : H.wpowers ᵥ* (H.c.map (aeval x)) = (aeval x H.d * y) • H.wpowers := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, wpowers, H.y_mul]
    exact dotProduct_comm ..
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, ← vecMul_vecMul, ih, smul_vecMul, hone, smul_smul, ← pow_succ]
lemma wpowers_seed (i : Fin (H.e+1)) :
    H.wpowers ⬝ᵥ (aeval x ∘ H.seed i) = aeval x H.d * H.w ^ i.val := by
  induction i using Fin.lastCases with
  | last =>
    rw [seed_top, Fin.val_last, H.w_pow, dotProduct_comm]
    rfl
  | cast j =>
    rw [aeval_seed_low, dotProduct_single]
    exact mul_comm ..
lemma evalTrack_column {l : ℕ} (hl : l ≤ N) (i : Fin (H.e+1)) (m : Mon (Coord ι ν) J) :
    H.evalTrack ⬝ᵥ (fun p => (H.column N l i m p : ℂ)) =
      y^l * evalVec J x m * H.w ^ i.val := by
  rw [evalTrack, smul_dotProduct, smul_eq_mul, probe_dot_column _ hl, wpowers_mul,
    smul_dotProduct, smul_eq_mul, wpowers_seed, mul_pow,
    inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ H.d_ne)]
  rw [pow_succ _ N, show aeval x H.d ^ N = aeval x H.d ^ (N-l) * aeval x H.d ^ l by
    rw [← pow_add, Nat.sub_add_cancel hl]]
  ring
private lemma telescope {n m : ℕ} (h : n ≤ m) (a w t : ℂ) :
    a * w^n +
      (∑ j : Fin m, if j.val < n then
        ((t-w) * t^j.val) * (a * w^(n-1-j.val)) else 0) =
    a * t^n := by
  rw [Fin.sum_univ_eq_sum_range
    (fun j => if j < n then ((t-w) * t^j) * (a * w^(n-1-j)) else 0),
    ← Finset.sum_filter, show {j ∈ Finset.range m | j < n} = Finset.range n by
      ext; simp; omega, ← eq_sub_iff_add_eq',
    ← mul_sub, ← geom_sum₂_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)
lemma ev_matA {l : ℕ} (hl : l ≤ N) (t : ℂ)
    (i : Fin (H.e+1)) (m : Mon (Coord ι ν) J) :
    ((H.ev t) ᵥ* ((H.matA J N l).map (Int.castRingHom ℂ))) (i,m) =
      y^l * (t ^ i.val * evalVec J x m) := by
  rw [ev, row_matA]
  simp only [smul_dotProduct, smul_eq_mul, evalTrack_column _ hl, diff]
  rw [telescope (Nat.le_of_lt_succ i.isLt)]
  ring
private lemma dyPow (l : ℕ) : H.D (y^l) = (l:ℂ) * H.w * y^l := by
  have : H.D y = H.w * y := (eq_div_iff H.y_ne).mp H.w_eq |>.symm
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, H.D.leibniz, ih, this, smul_eq_mul, smul_eq_mul, Nat.cast_succ]
    ring
private lemma dDot {ι' : Type*} [Fintype ι'] (u : ι' → ℂ) (v : ι' → ℤ) :
    (H.D ∘ u) ⬝ᵥ (fun p => (v p : ℂ)) = H.D (u ⬝ᵥ (fun p => (v p : ℂ))) := by
  simp [dotProduct, H.D.leibniz, mul_comm]
lemma ev_matB {l : ℕ} (hl : l ≤ N) (t : ℂ)
    (i : Fin H.e) (m : Mon (Coord ι ν) J) :
    ((H.ev t) ᵥ* ((H.matB J N l).map (Int.castRingHom ℂ))) (i,m) =
      y^l * (t ^ i.val *
        ((t^(H.e+1) - (l:ℂ) * t) * evalVec J x m - H.D (evalVec J x m))) := by
  rw [ev, row_matB, sub_dotProduct]
  simp only [smul_dotProduct, smul_eq_mul, dDot, evalTrack_column _ hl, Fin.val_zero,
    pow_zero, mul_one]
  rw [H.D.leibniz, dyPow, smul_eq_mul, smul_eq_mul]
  ring
lemma linearIndependent_scale {ι' : Type*} {v : ι' → ℂ}
    (h : LinearIndependent ℚ v) {c : ℂ} (hc : c ≠ 0) :
    LinearIndependent ℚ (c • v) :=
  h.map' (LinearMap.mulLeft ℚ c) (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hc))
lemma linearIndependent_evalTrack :
    LinearIndependent ℚ (H.evalTrack (J := J) (N := N)) := by
  unfold evalTrack
  refine linearIndependent_scale ?_ (inv_ne_zero (pow_ne_zero _ H.d_ne))
  have hmem : (aeval x (R:=ℚ)).range ≤ (argField x).toSubalgebra := by
    rw [aeval_range]
    exact Algebra.adjoin_le (IntermediateField.subset_adjoin ..)
  rw [Fintype.linearIndependent_iff]
  rintro c hc ⟨r,m⟩
  let p r := fromCoeffs (fun m => c (r,m))
  let b (r : Fin H.e) : argField x := ⟨aeval x (p r), hmem ⟨_, rfl⟩⟩
  have hb : b r = 0 := by
    apply Fintype.linearIndependent_iff.mp H.linearIndependent
    rw [← hc, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    change aeval x (p i) * H.wpowers i = _
    rw [show p i = fromCoeffs _ from rfl, aeval_fromCoeffs, dotProduct, Finset.sum_mul]
    simp only [Algebra.smul_def, probe]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hz : p r = 0 := H.indep (by rw [map_zero]; exact congrArg Subtype.val hb)
  unfold p at hz
  simpa using congrArg (fun p => coeffVec _ p m) hz
private lemma triangular {α β : Type*} [Fintype α] [Fintype β]
    {v : β → ℂ} (hv : LinearIndependent ℚ v)
    (P : α × β → Polynomial ℂ) (n : α → ℕ) (inj : Function.Injective n)
    (hc : ∀ a b, (P (a,b)).coeff (n a) = v b)
    (hz : ∀ a b m, n a < m → (P (a,b)).coeff m = 0) :
    LinearIndependent ℚ P := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c h p
  by_contra hp
  let s := Finset.univ.filter fun q => c q ≠ 0
  obtain ⟨⟨a,b⟩, hmem, hmax⟩ :=
    s.exists_max_image (fun q => n q.1) ⟨p, by simpa [s]⟩
  apply (Finset.mem_filter.mp hmem).2
  refine Fintype.linearIndependent_iff.mp hv (fun b => c (a,b)) ?_ b
  have eqn := congrArg (fun f : Polynomial ℂ => f.coeff (n a)) h
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_smul, Polynomial.coeff_zero] at eqn
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)] at eqn
  · simpa only [hc] using eqn
  · intro a' _ hne
    apply Finset.sum_eq_zero
    intro b' _
    by_cases h' : c (a',b') = 0
    · rw [h', zero_smul]
    · rw [hz _ _ _ (lt_of_le_of_ne (hmax (a',b') (by simpa [s])) (inj.ne hne)), smul_zero]
private lemma specializeIndependent {α : Type*} [Fintype α]
    {P : α → Polynomial ℂ} (hp : LinearIndependent ℚ P)
    {s : Set ℂ} (hs : ¬ s.Countable) :
    ∃ t ∈ s, LinearIndependent ℚ (fun i => (P i).eval t) := by
  classical
  let S := ⋃ c : {c : α → ℚ // c ≠ 0}, {t | (∑ i, c.val i • P i).IsRoot t}
  have hS : S.Countable := Set.countable_iUnion fun c =>
    (Polynomial.finite_setOfPred_isRoot (fun h => c.property
      (funext (Fintype.linearIndependent_iff.mp hp c.val h)))).countable
  obtain ⟨t,ht,h⟩ := Set.not_subset.mp (fun h => hs (hS.mono h))
  refine ⟨t, ht, Fintype.linearIndependent_iff.mpr ?_⟩
  intro c hc i
  by_contra hn
  apply h
  apply Set.mem_iUnion.mpr
  refine ⟨⟨c, fun hz => hn (congrFun hz i)⟩, ?_⟩
  change Polynomial.evalRingHom t (∑ i, c i • P i) = 0
  simp only [map_sum, map_rat_smul]
  exact hc
lemma exists_ev (J N : ℕ) {s : Set ℂ} (hs : ¬ s.Countable) :
    ∃ t ∈ s, LinearIndependent ℚ (H.ev (J:=J) (N:=N) t) := by
  let n : Option (Fin H.e ⊕ Fin H.e) → ℕ :=
    fun o => o.elim 0 (Sum.elim (fun j => j.val+1) (fun j => H.e+1+j.val))
  let P : H.Space J N → Polynomial ℂ :=
    fun ap =>
      Polynomial.monomial (n ap.1) (H.evalTrack ap.2) -
      H.tagRow 0
        (fun j p => Polynomial.monomial j.val (H.w * H.evalTrack p))
        (fun j p => Polynomial.monomial j.val (H.D (H.evalTrack p))) ap
  have hp : LinearIndependent ℚ P := by
    apply triangular H.linearIndependent_evalTrack P n
    · rintro (_|j|j) (_|k|k) <;> simp [n] <;> omega
    · rintro (_|j|j) p <;> simp [P, n, tagRow, Polynomial.coeff_monomial]
    · rintro (_|j|j) p m h <;> simp [n] at h <;>
        simp [P, n, tagRow, Polynomial.coeff_monomial, Polynomial.coeff_C, h.ne] <;> omega
  obtain ⟨t,ht,h⟩ := specializeIndependent hp hs
  have he : H.ev t = fun i => (P i).eval t := by
    funext i
    rcases i with ⟨(_|j|j),p⟩ <;>
      simp [ev, P, n, tagRow, Polynomial.eval_monomial] <;> ring
  exact ⟨t,ht,he.symm ▸ h⟩
end OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.PolyAction.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction
variable {σ τ υ : Type*} {R S : Type*} {I J K : Type*} {d : ℕ}
section
variable [CommMonoid R] [CommMonoid S]
public def monoEval (m : σ →₀ ℕ) (x : σ → R) : R :=
  m.prod (fun i n => x i ^ n)
lemma evalVec_eq (x : σ → R) (m : Mon σ d) : evalVec d x m = monoEval m.val x :=
  rfl
lemma monoEval_prod [Fintype σ] (m : σ →₀ ℕ) (x : σ → R) :
    monoEval m x = ∏ i, (x i) ^ m i :=
  Finsupp.prod_fintype m _ (fun _ => pow_zero _)
@[simp] lemma monoEval_zero (x : σ → R) : monoEval 0 x = 1 := by
  simp [monoEval]
lemma monoEval_add (m n : σ →₀ ℕ) (x : σ → R) :
    monoEval (m + n) x = monoEval m x * monoEval n x := by
  unfold monoEval
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)
@[simp] lemma monoEval_single (i : σ) (n : ℕ) (x : σ → R) :
    monoEval (Finsupp.single i n) x = (x i) ^ n := by
  simp [monoEval]
lemma monoEval_mul (m : σ →₀ ℕ) (x y : σ → R) :
    monoEval m (x * y) = monoEval m x * monoEval m y := by
  simp [monoEval, mul_pow, Finsupp.prod, Finset.prod_mul_distrib]
lemma monoEval_mapDomain (f : σ → τ) (m : σ →₀ ℕ) (x : τ → R) :
    monoEval (Finsupp.mapDomain f m) x = monoEval m (x ∘ f) := by
  unfold monoEval
  exact Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ => pow_add _)
lemma map_monoEval {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (f : F) (m : σ →₀ ℕ) (x : σ → R) :
    f (monoEval m x) = monoEval m (fun i => f (x i)) := by
  simp [monoEval, map_finsuppProd]
end
open MvPolynomial
open scoped Matrix
variable [CommSemiring R] [CommSemiring S]
lemma monoEval_X (m : σ →₀ ℕ) :
    monoEval m X = monomial m (1 : R) := by
  rw [monomial_eq, map_one, one_mul, monoEval]
lemma bind₁_monomial_eq (f : τ → MvPolynomial σ R) (m : τ →₀ ℕ) (c : R) :
    bind₁ f (monomial m c) = C c * monoEval m f :=
  bind₁_monomial f m c
lemma bind₁_monomial_one (f : τ → MvPolynomial σ R) (m : τ →₀ ℕ) :
    bind₁ f (monomial m 1) = monoEval m f := by
  rw [bind₁_monomial_eq, map_one, one_mul]
lemma sum_monomial_coeff_on [Fintype I] (idx : I → σ →₀ ℕ)
    (hi : Function.Injective idx) (p : MvPolynomial σ R)
    (hp : ∀ m ∈ p.support, m ∈ Set.range idx) :
    ∑ i, monomial (idx i) (coeff (idx i) p) = p := by
  classical
  ext m
  by_cases hm : m ∈ Set.range idx
  · obtain ⟨i, rfl⟩ := hm
    simp [coeff_sum, coeff_monomial, hi.eq_iff]
  · have hne (i : I) : idx i ≠ m := fun h => hm ⟨i, h⟩
    have hz : coeff m p = 0 := notMem_support_iff.mp fun h => hm (hp _ h)
    simp [coeff_sum, coeff_monomial, hne, hz]
section subMat
variable (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ) (f : τ → MvPolynomial σ R)
lemma subMat_apply (i : I) (j : J) :
    subMat out inp f i j = coeff (inp j) (monoEval (out i) f) :=
  rfl
lemma map_subMat (φ : R →+* S) :
    (subMat out inp f).map φ = subMat out inp (fun i => map φ (f i)) := by
  ext i j
  rw [Matrix.map_apply, subMat_apply, ← coeff_map, map_monoEval, subMat_apply]
lemma subMat_X [DecidableEq J] (hi : Function.Injective inp) :
    subMat inp inp X = (1 : Matrix J J R) := by
  classical
  ext i j
  simp [subMat_apply, monoEval_X, coeff_monomial, hi.eq_iff, Matrix.one_apply]
public def ClosedOn : Prop :=
  ∀ i, ∀ m ∈ (monoEval (out i) f).support, m ∈ Set.range inp
lemma closedOn_X : ClosedOn (R := R) inp inp X := by
  classical
  intro i m hm
  rw [monoEval_X, mem_support_iff, coeff_monomial] at hm
  exact ⟨i, of_not_not fun h => hm (if_neg h)⟩
variable {out inp f}
lemma ClosedOn.map (h : ClosedOn out inp f) (φ : R →+* S) :
    ClosedOn out inp (fun i => map φ (f i)) := by
  intro i m hm
  rw [← map_monoEval] at hm
  exact h i m (support_map_subset _ _ hm)
lemma ClosedOn.bind (h : ClosedOn out inp f) {p : MvPolynomial τ R}
    (hp : ∀ m ∈ p.support, m ∈ Set.range out) :
    ∀ m ∈ (bind₁ f p).support, m ∈ Set.range inp := by
  intro m hm
  rw [p.as_sum, map_sum, mem_support_iff, coeff_sum] at hm
  obtain ⟨n, hn, hnm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  obtain ⟨i, rfl⟩ := hp n hn
  rw [bind₁_monomial_eq, coeff_C_mul] at hnm
  exact h i m (mem_support_iff.mpr (right_ne_zero_of_mul hnm))
lemma ClosedOn.comp (h : ClosedOn out inp f) {inp' : K → υ →₀ ℕ}
    {g : σ → MvPolynomial υ R} (hg : ClosedOn inp inp' g) :
    ClosedOn out inp' (fun i => bind₁ g (f i)) := by
  intro i
  rw [← map_monoEval]
  exact hg.bind (h i)
lemma coeff_bind₁_of_support [Fintype I] (hi : Function.Injective out)
    {p : MvPolynomial τ R} (hp : ∀ m ∈ p.support, m ∈ Set.range out)
    (f : τ → MvPolynomial σ R) (m : σ →₀ ℕ) :
    coeff m (bind₁ f p) = ∑ i, coeff (out i) p * coeff m (monoEval (out i) f) := by
  conv_lhs => rw [← sum_monomial_coeff_on out hi p hp]
  simp_rw [map_sum, coeff_sum, bind₁_monomial_eq, coeff_C_mul]
lemma coeff_vecMul_subMat [Fintype I] (hi : Function.Injective out)
    {p : MvPolynomial τ R} (hp : ∀ m ∈ p.support, m ∈ Set.range out)
    (inp : J → σ →₀ ℕ) (f : τ → MvPolynomial σ R) :
    (fun i => coeff (out i) p) ᵥ* subMat out inp f =
      fun j => coeff (inp j) (bind₁ f p) := by
  funext j
  exact (coeff_bind₁_of_support hi hp f (inp j)).symm
variable [Fintype J]
lemma ClosedOn.sum_monomial (h : ClosedOn out inp f) (hi : Function.Injective inp) (i : I) :
    ∑ j, monomial (inp j) (subMat out inp f i j) = monoEval (out i) f :=
  sum_monomial_coeff_on inp hi _ (h i)
lemma subMat_mul_apply_of_support (hi : Function.Injective inp) {i : I}
    (h : ∀ m ∈ (monoEval (out i) f).support, m ∈ Set.range inp)
    (inp' : K → υ →₀ ℕ) (g : σ → MvPolynomial υ R) (j : K) :
    (subMat out inp f * subMat inp inp' g) i j =
      subMat out inp' (fun k => bind₁ g (f k)) i j := by
  rw [subMat_apply, ← map_monoEval]
  exact (coeff_bind₁_of_support hi h g (inp' j)).symm
lemma subMat_mul_of_closed (hi : Function.Injective inp)
    (h : ClosedOn out inp f) (inp' : K → υ →₀ ℕ) (g : σ → MvPolynomial υ R) :
    subMat out inp f * subMat inp inp' g = subMat out inp' (fun k => bind₁ g (f k)) := by
  ext i j
  exact subMat_mul_apply_of_support hi (h i) inp' g j
lemma map_subMat_mulVec_monoEval (hi : Function.Injective inp)
    (h : ClosedOn out inp f) (φ : R →+* S) (x : σ → S) :
    (subMat out inp f).map φ *ᵥ (fun j => monoEval (inp j) x) =
      fun i => monoEval (out i) (fun k => eval₂Hom φ x (f k)) := by
  funext i
  rw [← map_monoEval, ← h.sum_monomial hi i, map_sum]
  simp_rw [eval₂Hom_monomial]
  rfl
lemma subMat_mulVec_monoEval (hi : Function.Injective inp)
    (h : ClosedOn out inp f) (x : σ → R) :
    subMat out inp f *ᵥ (fun j => monoEval (inp j) x) =
      fun i => monoEval (out i) (fun k => eval x (f k)) :=
  map_subMat_mulVec_monoEval hi h (.id R) x
end subMat
section affine
variable [Fintype σ] (M : Matrix τ σ R) (b : τ → R)
lemma affine_eq :
    affine M b = M.map C *ᵥ X + C ∘ b :=
  rfl
lemma eval₂Hom_affine (φ : R →+* S) (x : σ → S) (i : τ) :
    eval₂Hom φ x (affine M b i) = (M.map φ *ᵥ x + φ ∘ b) i := by
  simp [affine, Matrix.mulVec, dotProduct]
lemma eval_affine (x : σ → R) (i : τ) :
    eval x (affine M b i) = (M *ᵥ x + b) i :=
  eval₂Hom_affine M b (.id R) x i
lemma map_affine (φ : R →+* S) (i : τ) :
    map φ (affine M b i) = affine (M.map φ) (φ ∘ b) i := by
  simp [affine]
lemma bind₁_affine (g : σ → MvPolynomial υ R) (i : τ) :
    bind₁ g (affine M b i) = (M.map C *ᵥ g) i + C (b i) :=
  eval₂Hom_affine M b C g i
lemma bind₁_affine_affine [Fintype υ] (N : Matrix σ υ R) (c : σ → R) (i : τ) :
    bind₁ (affine N c) (affine M b i) =
      affine (M * N) (M *ᵥ c + b) i := by
  rw [bind₁_affine]
  simp [affine_eq, Matrix.mulVec_add, Matrix.map_mul, RingHom.map_mulVec,
    add_assoc]
lemma bind₁_affine_comp [Fintype υ] (N : Matrix σ υ R) (c : σ → R) (p : MvPolynomial τ R) :
    bind₁ (affine N c) (bind₁ (affine M b) p) =
      bind₁ (affine (M * N) (M *ᵥ c + b)) p := by
  simp_rw [bind₁_bind₁, bind₁_affine_affine]
@[simp] lemma affine_one [DecidableEq σ] :
    affine (1 : Matrix σ σ R) 0 = X := by
  funext i
  simp [affine, Matrix.one_apply]
lemma affine_diagonal [DecidableEq σ] (a : σ → R) :
    affine (Matrix.diagonal a) 0 = (C ∘ a) * X := by
  funext i
  simp [affine, Matrix.diagonal_apply, apply_ite C]
lemma monoEval_affine_diagonal [DecidableEq σ] (a : σ → R) (m : σ →₀ ℕ) :
    monoEval m (affine (Matrix.diagonal a) 0) = monomial m (monoEval m a) := by
  rw [affine_diagonal, monoEval_mul, Function.comp_def, ← map_monoEval, monoEval_X,
    C_mul_monomial, mul_one]
@[simp] lemma coeff_zero_affine (i : τ) :
    coeff 0 (affine M b i) = b i := by
  classical
  simp [affine, coeff_add, coeff_sum, coeff_C_mul, coeff_X, coeff_C]
@[simp] lemma coeff_single_affine (i : τ) (j : σ) :
    coeff (Finsupp.single j 1) (affine M b i) = M i j := by
  classical
  have ne : 0 ≠ Finsupp.single j (1 : ℕ) := Ne.symm (by simp)
  simp [affine, coeff_add, coeff_sum, coeff_C_mul, coeff_X, coeff_C, ne,
    (Finsupp.single_left_injective (one_ne_zero (α := ℕ))).eq_iff]
lemma mem_support_affine (i : τ) (m : σ →₀ ℕ) :
    m ∈ (affine M b i).support ↔
      (∃ j, m = Finsupp.single j 1 ∧ M i j ≠ 0) ∨ (m = 0 ∧ b i ≠ 0) := by
  classical
  rw [mem_support_iff]
  change coeff m (affine M b i) ≠ 0 ↔ _
  constructor
  · intro h
    by_cases hz : 0 = m
    · subst m
      rw [coeff_zero_affine] at h
      exact .inr ⟨rfl, h⟩
    by_cases hs : ∃ j, Finsupp.single j 1 = m
    · obtain ⟨j, rfl⟩ := hs
      rw [coeff_single_affine] at h
      exact .inl ⟨j, rfl, h⟩
    push Not at hs
    simp [affine, coeff_add, coeff_sum, coeff_C_mul, coeff_X, coeff_C, hz, hs] at h
  · rintro (⟨j, rfl, hj⟩ | ⟨rfl, hb⟩)
    · rwa [coeff_single_affine]
    · rwa [coeff_zero_affine]
lemma totalDegree_affine_le (i : τ) :
    (affine M b i).totalDegree ≤ 1 := by
  refine totalDegree_le_iff.mpr fun m hm => ?_
  rcases (mem_support_affine ..).mp hm with ⟨j, rfl, -⟩|⟨rfl, -⟩ <;> simp
lemma totalDegree_bind₁_affine_le (p : MvPolynomial τ R) :
    (bind₁ (affine M b) p).totalDegree ≤ p.totalDegree := by
  simpa using totalDegree_bind₁_le (totalDegree_affine_le M b) p
end affine
lemma totalDegree_monoEval_le {f : τ → MvPolynomial σ R}
    (hf : ∀ i, (f i).totalDegree ≤ d) (m : τ →₀ ℕ) :
    (monoEval m f).totalDegree ≤ m.degree * d := by
  rw [← bind₁_monomial_one]
  exact (totalDegree_bind₁_le hf _).trans
    (Nat.mul_le_mul_right d (totalDegree_monomial_le _ _))
lemma totalDegree_le_iff_Mon {p : MvPolynomial σ R} :
    p.totalDegree ≤ d ↔ ∀ m ∈ p.support, m ∈ Set.range (@Mon.val σ d) := by
  rw [totalDegree_le_iff]
  constructor
  · exact fun h m hm => ⟨⟨m, h m hm⟩, rfl⟩
  · intro h m hm
    obtain ⟨j, rfl⟩ := h m hm
    exact j.le
section affMat
variable [Fintype σ] (d : ℕ) (M : Matrix τ σ R) (b : τ → R)
lemma totalDegree_monoEval_affine_le (m : τ →₀ ℕ) :
    (monoEval m (affine M b)).totalDegree ≤ m.degree := by
  simpa using totalDegree_monoEval_le (totalDegree_affine_le M b) m
lemma closedOn_affine :
    ClosedOn (@Mon.val τ d) (@Mon.val σ d) (affine M b) :=
  fun m => totalDegree_le_iff_Mon.mp ((totalDegree_monoEval_affine_le M b m.val).trans m.le)
lemma affMat_apply (m : Mon τ d) (n : Mon σ d) :
    affMat d M b m n = coeff n.val (monoEval m.val (affine M b)) :=
  rfl
@[simp] lemma affMat_one [DecidableEq σ] :
    affMat d (1 : Matrix σ σ R) 0 = 1 := by
  rw [affMat, affine_one, subMat_X _ Mon.val_injective]
lemma affMat_mul [Fintype υ] (N : Matrix σ υ R) (c : σ → R) :
    affMat d M b * affMat d N c = affMat d (M * N) (M *ᵥ c + b) := by
  unfold affMat
  rw [subMat_mul_of_closed Mon.val_injective (closedOn_affine d M b)]
  simp_rw [bind₁_affine_affine]
lemma affMat_mul_linear [Fintype υ] (N : Matrix σ υ R) :
    affMat d (M * N) 0 = affMat d M 0 * affMat d N 0 := by
  simp [affMat_mul]
lemma map_affMat (φ : R →+* S) :
    (affMat d M b).map φ = affMat d (M.map φ) (φ ∘ b) := by
  simp_rw [affMat, map_subMat, map_affine]
lemma map_affMat_linear (φ : R →+* S) :
    (affMat d M 0).map φ = affMat d (M.map φ) 0 := by
  rw [map_affMat]
  congr
  ext; simp
lemma map_affMat_apply {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (φ : F) (m : Mon τ d) (n : Mon σ d) :
    φ (affMat d M b m n) = affMat d (M.map φ) (φ ∘ b) m n :=
  congrFun (congrFun (map_affMat d M b (φ : R →+* S)) m) n
lemma affMat_diagonal [DecidableEq σ] (a : σ → R) :
    affMat d (Matrix.diagonal a) 0 = Matrix.diagonal (evalVec d a) := by
  ext m n
  simp [affMat_apply, monoEval_affine_diagonal, coeff_monomial, Matrix.diagonal_apply,
    evalVec_eq, Mon.val_injective.eq_iff]
lemma affMat_mulVec_evalVec (x : σ → R) :
    affMat d M b *ᵥ evalVec d x = evalVec d (M *ᵥ x + b) := by
  have h := subMat_mulVec_monoEval Mon.val_injective (closedOn_affine d M b) x
  simp_rw [eval_affine] at h
  exact h
lemma affMat_mulVec_evalVec_linear (x : σ → R) :
    affMat d M 0 *ᵥ evalVec d x = evalVec d (M *ᵥ x) := by
  rw [affMat_mulVec_evalVec, add_zero]
lemma fromCoeffs_affMat (m : Mon τ d) :
    fromCoeffs (affMat d M b m) = monoEval m.val (affine M b) :=
  (closedOn_affine d M b).sum_monomial Mon.val_injective m
variable {d} [Finite τ]
lemma coeffVec_bind₁_affine {p : MvPolynomial τ R} (hp : p.totalDegree ≤ d) :
    coeffVec d (bind₁ (affine M b) p) = coeffVec d p ᵥ* affMat d M b :=
  (coeff_vecMul_subMat Mon.val_injective (totalDegree_le_iff_Mon.mp hp) _ _).symm
lemma bind₁_affine_fromCoeffs (c : Mon τ d → R) :
    bind₁ (affine M b) (fromCoeffs c) = fromCoeffs (c ᵥ* affMat d M b) := by
  apply coeffVec_ext ((totalDegree_bind₁_affine_le M b _).trans (totalDegree_fromCoeffs c))
    (totalDegree_fromCoeffs _)
  rw [coeffVec_bind₁_affine M b (totalDegree_fromCoeffs c),
    coeffVec_fromCoeffs, coeffVec_fromCoeffs]
end affMat
section Weight
lemma mem_support_monoEval_rel
    (r : (τ →₀ ℕ) → (σ →₀ ℕ) → Prop)
    (h0 : r 0 0)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    {f : τ → MvPolynomial σ R}
    (hf : ∀ i, ∀ n ∈ (f i).support, r (Finsupp.single i 1) n)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ} (h : n ∈ (monoEval m f).support) :
    r m n := by
  rw [← bind₁_monomial_one] at h
  obtain ⟨k, hk, hk'⟩ := mem_support_bind₁_rel r h0 hadd hf h
  rwa [← eq_of_mem_support_monomial hk]
variable [Fintype σ] {M : Matrix τ σ R} {b : τ → R}
lemma mem_support_monoEval_affine_rel
    (r : (τ →₀ ℕ) → (σ →₀ ℕ) → Prop)
    (h0 : r 0 0)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    (hM : ∀ i j, M i j ≠ 0 → r (Finsupp.single i 1) (Finsupp.single j 1))
    (hb : ∀ i, b i ≠ 0 → r (Finsupp.single i 1) 0)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ} (h : n ∈ (monoEval m (affine M b)).support) :
    r m n := by
  refine mem_support_monoEval_rel r h0 hadd (fun i k hk => ?_) h
  rcases (mem_support_affine ..).mp hk with ⟨j, rfl, hj⟩|⟨rfl, h⟩
  · exact hM i j hj
  · exact hb i h
variable {W : Type*} [AddCommMonoid W] (w : τ → W) (v : σ → W)
lemma weight_eq_of_mem_support_monoEval_affine
    (hM : ∀ i j, M i j ≠ 0 → v j = w i)
    (hb : ∀ i, b i ≠ 0 → 0 = w i)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ}
    (h : n ∈ (monoEval m (affine M b)).support) :
    Finsupp.weight v n = Finsupp.weight w m :=
  mem_support_monoEval_affine_rel (fun m n => Finsupp.weight v n = Finsupp.weight w m)
    (by simp) (fun h h' => by rw [map_add, map_add]; exact congrArg₂ (· + ·) h h')
    (fun i j h => by simpa [Finsupp.weight_single] using hM i j h)
    (fun i h => by simpa [Finsupp.weight_single] using hb i h) h
lemma weight_eq_of_affMat
    (hM : ∀ i j, M i j ≠ 0 → v j = w i)
    (hb : ∀ i, b i ≠ 0 → 0 = w i)
    {m : Mon τ d} {n : Mon σ d} (h : affMat d M b m n ≠ 0) :
    Finsupp.weight v n.val = Finsupp.weight w m.val :=
  weight_eq_of_mem_support_monoEval_affine w v hM hb (mem_support_iff.mpr h)
variable [Preorder W] [IsOrderedAddMonoid W]
lemma weight_le_of_mem_support_monoEval_affine
    (hM : ∀ i j, M i j ≠ 0 → v j ≤ w i)
    (hb : ∀ i, b i ≠ 0 → 0 ≤ w i)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ}
    (h : n ∈ (monoEval m (affine M b)).support) :
    Finsupp.weight v n ≤ Finsupp.weight w m :=
  mem_support_monoEval_affine_rel (fun m n => Finsupp.weight v n ≤ Finsupp.weight w m)
    (by simp) (fun h h' => by rw [map_add, map_add]; exact add_le_add h h')
    (fun i j h => by simpa [Finsupp.weight_single] using hM i j h)
    (fun i h => by simpa [Finsupp.weight_single] using hb i h) h
lemma weight_le_of_affMat
    (hM : ∀ i j, M i j ≠ 0 → v j ≤ w i)
    (hb : ∀ i, b i ≠ 0 → 0 ≤ w i)
    {m : Mon τ d} {n : Mon σ d} (h : affMat d M b m n ≠ 0) :
    Finsupp.weight v n.val ≤ Finsupp.weight w m.val :=
  weight_le_of_mem_support_monoEval_affine w v hM hb (mem_support_iff.mpr h)
lemma weight_ge_of_mem_support_monoEval_affine
    (hM : ∀ i j, M i j ≠ 0 → v j ≥ w i)
    (hb : ∀ i, b i ≠ 0 → 0 ≥ w i)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ}
    (h : n ∈ (monoEval m (affine M b)).support) :
    Finsupp.weight v n ≥ Finsupp.weight w m :=
  weight_le_of_mem_support_monoEval_affine (W := Wᵒᵈ) w v hM hb h
lemma weight_ge_of_affMat
    (hM : ∀ i j, M i j ≠ 0 → v j ≥ w i)
    (hb : ∀ i, b i ≠ 0 → 0 ≥ w i)
    {m : Mon τ d} {n : Mon σ d} (h : affMat d M b m n ≠ 0) :
    Finsupp.weight v n.val ≥ Finsupp.weight w m.val :=
  weight_ge_of_mem_support_monoEval_affine w v hM hb (mem_support_iff.mpr h)
lemma degree_le_of_affMat {m : Mon τ d} {n : Mon σ d}
    (h : affMat d M b m n ≠ 0) : n.val.degree ≤ m.val.degree := by
  simp only [Finsupp.degree_eq_weight_one]
  exact weight_le_of_affMat _ _ (by simp) (by simp) h
lemma degree_eq_of_affMat {m : Mon τ d} {n : Mon σ d}
    (h : affMat d M 0 m n ≠ 0) : n.val.degree = m.val.degree := by
  simp only [Finsupp.degree_eq_weight_one]
  exact weight_eq_of_affMat _ _ (by simp) (by simp) h
end Weight
end OAI.NumberTheory.Transcendence.PolyAction
namespace OAI.NumberTheory.Transcendence.AGL
open Matrix PolyAction
variable {ι R S : Type*} [DecidableEq ι] [Fintype ι] [CommRing R] [CommRing S]
variable (d : ℕ)
public def sym : AGL ι R →* GL (Mon ι d) R :=
  MonoidHom.toHomUnits {
    toFun := fun g => affMat d g.lin.val g.offset
    map_one' := affMat_one d
    map_mul' := fun g h => (affMat_mul d g.lin.val g.offset h.lin.val h.offset).symm
  }
lemma val_sym (g : AGL ι R) :
    (sym d g).val = affMat d g.lin.val g.offset := rfl
lemma map_sym (φ : R →+* S) (g : AGL ι R) :
    GeneralLinearGroup.map φ (sym d g) = sym d (map φ g) :=
  Units.ext (map_affMat d g.lin.val g.offset φ)
lemma map_val_sym (φ : R →+* S) (g : AGL ι R) :
    (sym d g).val.map φ = (sym d (map φ g)).val :=
  map_affMat d g.lin.val g.offset φ
lemma sym_mulVec_evalVec (g : AGL ι R) (x : ι → R) :
    (sym d g).val *ᵥ evalVec d x = evalVec d (g.act x) :=
  affMat_mulVec_evalVec d g.lin.val g.offset x
open MvPolynomial (aeval X)
variable (ι) in
public def symPoly (d : ℕ) : Matrix (Mon ι d) (Mon ι d) (MvPolynomial (Coord ι) ℤ) :=
  affMat d (.of fun i j => X (.lin i j)) (fun i => X (.offset i))
lemma aeval_symPoly (g : AGL ι R) (m n : Mon ι d) :
    aeval g.coord (symPoly ι d m n) = (sym d g).val m n := by
  simp only [symPoly, map_affMat_apply, val_sym]
  congr 1 <;> ext <;> simp
lemma map_symPoly (g : AGL ι R) :
    (symPoly ι d).map (aeval g.coord) = (sym d g).val :=
  Matrix.ext (aeval_symPoly d g)
variable (ι) in
public def symInvPoly (d : ℕ) : Matrix (Mon ι d) (Mon ι d) (MvPolynomial (Coord ι) ℤ) :=
  affMat d (.of fun i j => X (.linInv i j)) (fun i => X (.offsetInv i))
lemma aeval_symInvPoly (g : AGL ι R) (m n : Mon ι d) :
    aeval g.coord (symInvPoly ι d m n) = (sym d g⁻¹).val m n := by
  simp only [symInvPoly, map_affMat_apply, val_sym]
  congr 1 <;> ext <;> simp
lemma map_symInvPoly (g : AGL ι R) :
    (symInvPoly ι d).map (aeval g.coord) = (sym d g⁻¹).val :=
  Matrix.ext (aeval_symInvPoly d g)
end OAI.NumberTheory.Transcendence.AGL
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.PolyAction.Span ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction
open MvPolynomial
variable {K : Type*} [Field K]
lemma span_evalVec_of_test {σ : Type*} [Finite σ] (s : Set (σ → K)) (d : ℕ)
    (h : ∀ p : MvPolynomial σ K, p.totalDegree ≤ d → (∀ x ∈ s, eval x p = 0) → p = 0) :
    Submodule.span K (evalVec d '' s) = ⊤ := by
  classical
  by_contra hn
  obtain ⟨f, hf, hmf⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
    (lt_top_iff_ne_top.mpr hn) inferInstance
  obtain ⟨v, rfl⟩ := (dotProductEquiv K (Mon σ d)).surjective f
  have hp := h (fromCoeffs v) (totalDegree_fromCoeffs v) (by
    intro x hx
    rw [eval_fromCoeffs, ← Submodule.mem_bot K, ← hmf]
    exact ⟨evalVec d x, Submodule.subset_span ⟨x, hx, rfl⟩, rfl⟩)
  have hv : v = 0 := by
    rw [← coeffVec_fromCoeffs v, hp, map_zero]
  exact hf (by rw [hv, map_zero])
variable {σ : Type*} [Finite σ] {d : ℕ}
lemma span_evalVec_grid (s : Set (σ → K)) (grid : σ → Finset K)
    (p : MvPolynomial σ K) (hp : p ≠ 0)
    (hd : ∀ i, degreeOf i p + d < (grid i).card)
    (hs : ∀ x, (∀ i, x i ∈ grid i) → eval x p ≠ 0 → x ∈ s) :
    Submodule.span K (evalVec d '' s) = ⊤ := by
  apply span_evalVec_of_test
  intro q hq hv
  have h : p * q = 0 := by
    apply eq_zero_of_eval_zero_at_prod_finset _ grid
    · intro i
      apply lt_of_le_of_lt _ (hd i)
      exact (degreeOf_mul_le _ _ _).trans
        (Nat.add_le_add_left ((degreeOf_le_totalDegree q i).trans hq) _)
    · intro x hx
      rw [map_mul]
      by_cases hz : eval x p = 0
      · rw [hz, zero_mul]
      rw [hv x (hs x hx hz), mul_zero]
  exact (mul_eq_zero.mp h).resolve_left hp
lemma span_evalVec_open (p : MvPolynomial σ K) (hp : p ≠ 0)
    (hd : Infinite K ∨ p.totalDegree + d < Nat.card K) :
    Submodule.span K (evalVec d '' {x : σ → K | eval x p ≠ 0}) = ⊤ := by
  have hgrid : ∃ grid : Finset K, p.totalDegree + d < grid.card := by
    rcases finite_or_infinite K with h | h
    · let _ := Fintype.ofFinite K
      exact ⟨Finset.univ, by
        simpa only [Finset.card_univ, Nat.card_eq_fintype_card]
          using hd.resolve_left (not_infinite_iff_finite.mpr h)⟩
    · obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq K (p.totalDegree + d + 1)
      exact ⟨s, by rw [hs]; exact Nat.lt_succ_self _⟩
  obtain ⟨grid, hgrid⟩ := hgrid
  exact span_evalVec_grid _ (fun _ => grid) p hp
    (fun i => lt_of_le_of_lt (Nat.add_le_add_right (degreeOf_le_totalDegree p i) _) hgrid)
    (fun _ _ hx => hx)
lemma span_evalVec [Infinite K] (d : ℕ) :
    Submodule.span K (Set.range (fun x : σ → K => evalVec d x)) = ⊤ := by
  simpa using span_evalVec_open (d := d) (1 : MvPolynomial σ K) one_ne_zero
    (Or.inl inferInstance)
lemma exists_basis_evalVec {s : Set (σ → K)}
    (hs : Submodule.span K (evalVec d '' s) = ⊤) :
    ∃ x : Mon σ d → σ → K, (∀ i, x i ∈ s) ∧
      ∃ b : Module.Basis (Mon σ d) K (Mon σ d → K), ∀ i, b i = evalVec d (x i) := by
  classical
  let b := Module.Basis.ofSpan hs.ge
  let b' := b.reindex (b.indexEquiv (Pi.basisFun K (Mon σ d)))
  have h : ∀ i, ∃ x ∈ s, evalVec d x = b' i := by
    intro i
    have hr : Set.range b' ⊆ evalVec d '' s := by
      unfold b'
      rw [Module.Basis.range_reindex]
      exact Module.Basis.ofSpan_subset hs.ge
    exact hr ⟨i, rfl⟩
  choose x hx he using h
  exact ⟨x, hx, b', fun i => (he i).symm⟩
private lemma choose_sample {ι α : Type*} [Nonempty α] [Fintype ι]
    (v : α → ι → K) :
    ∃ t : ι → α, Submodule.span K (Set.range v) ≤ Submodule.span K (Set.range (v ∘ t)) := by
  obtain ⟨f, hf, hs, _⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range v)
  choose t ht using hf
  have hsiz : Fintype.card (Fin (Module.finrank K (Submodule.span K (Set.range v)))) ≤
      Fintype.card ι := by
    rw [Fintype.card_fin, ← Module.finrank_fintype_fun_eq_card K]
    exact Submodule.finrank_le _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hsiz
  refine ⟨Function.extend e t (fun _ => Classical.ofNonempty), ?_⟩
  apply hs.ge.trans
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨e i, by rw [Function.comp_apply, e.injective.extend_apply, ht]⟩
lemma exists_eval_sample {α : Type*} [Nonempty α] (x : α → σ → K) (d : ℕ) :
    ∃ t : Mon σ d → α, ∀ p : MvPolynomial σ K, p.totalDegree ≤ d →
      (∀ i, eval (x (t i)) p = 0) → (∀ a, eval (x a) p = 0) := by
  obtain ⟨t, ht⟩ := choose_sample (fun a => evalVec d (x a))
  use t
  intro p hp hv a
  let f := dotProductBilin K K (coeffVec d p)
  rw [← coeffVec_dotProduct _ hp]
  change evalVec d (x a) ∈ LinearMap.ker f
  refine ((ht.trans (Submodule.span_le.mpr ?_)) (Submodule.subset_span ⟨a, rfl⟩))
  rintro _ ⟨i, rfl⟩
  change coeffVec d p ⬝ᵥ evalVec d (x (t i)) = 0
  rw [coeffVec_dotProduct _ hp, hv]
lemma mem_of_sum_evalVec_mem [Infinite K]
    {V : Type*} [AddCommGroup V] [Module K V]
    (S : Submodule K V) (c : Mon σ d → V)
    (h : ∀ x : σ → K, (∑ m, evalVec d x m • c m) ∈ S)
    (m : Mon σ d) : c m ∈ S := by
  classical
  have H (u : Mon σ d → K) : (∑ i, u i • c i) ∈ S := by
    have hu : u ∈ Submodule.span K (Set.range (evalVec d)) := by
      rw [span_evalVec]
      exact Submodule.mem_top
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨x, rfl⟩ := hu
      exact h x
    | zero => simp
    | add x y _ _ hx hy =>
      simpa only [Pi.add_apply, add_smul, Finset.sum_add_distrib] using S.add_mem hx hy
    | smul a u _ hu =>
      simpa only [Pi.smul_apply, smul_assoc, Finset.smul_sum] using S.smul_mem a hu
  simpa [Pi.single_apply] using H (Pi.single m 1)
lemma coeff_mem_of_eval_mem [Infinite K]
    {R : Type*} [CommRing R] [Algebra K R]
    (S : Submodule K R) (p : MvPolynomial σ R)
    (h : ∀ x : σ → K, eval (fun i => algebraMap K R (x i)) p ∈ S)
    (m : σ →₀ ℕ) : coeff m p ∈ S := by
  let d := max m.degree p.totalDegree
  refine mem_of_sum_evalVec_mem S (coeffVec d p) ?_ ⟨m, le_max_left ..⟩
  intro x
  specialize h x
  rw [← coeffVec_dotProduct (d := d) _ (le_max_right ..), dotProduct_comm] at h
  simp only [Algebra.smul_def, map_evalVec]
  exact h
end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.ME.Transfer ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.ME
open PowerSeries Complex Metric
variable {R : Type*} [CommSemiring R]
public def sourceJet (a : R) (s n i : ℕ) : R :=
  ∑ j ∈ Finset.range (i+1), (i.choose j : R) * jet s n j * a ^ (i-j)
lemma map_sourceJet {S : Type*} [CommSemiring S] (f : R →+* S) (a : R) (s n i : ℕ) :
    f (sourceJet a s n i) = sourceJet (f a) s n i := by
  simp [sourceJet]
lemma deriv_pow_cexp (a : ℂ) (s n i : ℕ) :
    iteratedDeriv i (fun z => z ^ s * exp (a*z)) n =
      exp a ^ n * sourceJet a s n i := by
  rw [iteratedDeriv_fun_mul (by fun_prop) (by fun_prop), sourceJet, Finset.mul_sum]
  simp_rw [iteratedDeriv_pow, iteratedDeriv_cexp_const_mul, mul_comm a (n : ℂ),
    exp_nat_mul, jet, Nat.cast_mul, Nat.cast_pow]
  exact Finset.sum_congr rfl fun _ _ => by ring
public def twistJet (a b : ℂ) (H r n i : ℕ) : ℂ :=
  ∑ h ∈ Finset.range H, ((-a) ^ h / h.factorial) * (b ^ n * sourceJet a (r+h) n i)
lemma twistJet_eq (a b : ℂ) (H r n i : ℕ) :
    twistJet a b H r n i =
      iteratedDeriv i (fun z =>
        (b / exp a)^n * (z^r * exp (a*z) *
          ∑ h ∈ Finset.range H, (-a*z)^h / h.factorial)) n := by
  rw [iteratedDeriv_const_mul_field]
  simp_rw [Finset.mul_sum]
  rw [iteratedDeriv_fun_sum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun h _ => ?_
    simp_rw [show ∀ z, z^r * exp (a*z) * ((-a*z)^h / h.factorial) =
      ((-a)^h / h.factorial) * (z^(r+h) * exp (a*z)) from fun z => by ring]
    rw [iteratedDeriv_const_mul_field, deriv_pow_cexp, div_pow]
    field_simp
  · intro h _
    fun_prop
private lemma pow_error {u : ℂ} {δ : ℝ} (h : ‖u - 1‖ ≤ δ) (hδ : δ ≤ 1) (n : ℕ) :
    ‖u^n - 1‖ ≤ 2^n * δ := by
  have hu : ‖u‖ ≤ 2 := by linarith [norm_sub_norm_le u 1, norm_one (α := ℂ)]
  have hd : 0 ≤ δ := (norm_nonneg _).trans h
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [show u^(n+1) - 1 = u^n - 1 + u^n * (u-1) by ring]
    grw [norm_add_le, ih, norm_mul, norm_pow, hu, h]
    rw [pow_succ]
    linarith
private lemma trunc_error {u w : ℂ} {δ A : ℝ} (h : ‖u - 1‖ ≤ δ) (hδ : δ ≤ 1)
    (hw : ‖w‖ ≤ A) {H : ℕ} (hp : 0 < H) (hH : 2*A ≤ H) (n : ℕ) :
    ‖u^n * (exp w * (∑ j ∈ Finset.range H, (-w)^j / j.factorial)) - 1‖ ≤
      2^n * (δ + Real.exp A * (A^H * (Real.exp H / H^H) * 2)) := by
  have hA : 0 ≤ A := (norm_nonneg _).trans hw
  have hu : ‖u‖ ≤ 2 := by linarith [norm_sub_norm_le u 1, norm_one (α := ℂ)]
  have hw' : ‖-w‖ / H.succ ≤ 1/2 := by
    rw [norm_neg, div_le_iff₀ (by positivity), Nat.cast_succ]
    linarith
  have hf : ((H.factorial : ℝ))⁻¹ ≤ Real.exp H / H^H := by
    rw [le_div_iff₀' (by positivity), ← div_eq_mul_inv]
    exact Real.pow_div_factorial_le_exp _ (by positivity) _
  rw [show ∀ z, u^n * (exp w * z) - 1 =
    u^n - 1 - u^n * (exp w * (exp (-w) - z)) from fun z => by
      rw [mul_sub, ← exp_add, add_neg_cancel, exp_zero]; ring]
  grw [norm_sub_le, pow_error h hδ, norm_mul, norm_mul, norm_pow, hu,
    norm_exp_le_exp_norm, exp_bound' hw', norm_neg, hw]
  rw [mul_add, div_eq_mul_inv (‖w‖^H)]
  gcongr
public def jetErr (A δ : ℝ) (H D S L : ℕ) : ℝ :=
  (L+1 : ℝ)^L * ((D+1 : ℝ)^S *
    (2^D * (δ + Real.exp A * (A^H * (Real.exp H / H^H) * 2))))
lemma norm_twistJet_sub {H D S L r n i : ℕ} (hr : r ≤ S) (hn : n ≤ D) (hi : i ≤ L)
    {a b : ℂ} {A δ : ℝ} (hA : ‖a‖ * (D+1 : ℝ) ≤ A) (hp : 0 < H) (hH : 2*A ≤ H)
    (h : ‖b / exp a - 1‖ ≤ δ) (hδ : δ ≤ 1) :
    ‖twistJet a b H r n i - jet r n i‖ ≤ jetErr A δ H D S L := by
  let g (z : ℂ) :=
    (b / exp a)^n * (z^r * exp (a*z) * ∑ j ∈ Finset.range H, (-a*z)^j / j.factorial)
  have hg : Differentiable ℂ g := by unfold g; fun_prop
  have hz : Differentiable ℂ (fun z : ℂ => z ^ r) := by fun_prop
  have eq : twistJet a b H r n i - jet r n i =
      iteratedDeriv i (fun z => g z - z^r) n := by
    rw [iteratedDeriv_fun_sub hg.contDiff.contDiffAt hz.contDiff.contDiffAt, twistJet_eq,
      iteratedDeriv_pow, jet, Nat.cast_mul, Nat.cast_pow]
  have hf : (i.factorial : ℝ) ≤ (L+1 : ℝ)^L := by
    exact_mod_cast ((Nat.factorial_le_pow i).trans
      ((Nat.pow_le_pow_left (hi.trans (Nat.le_succ L)) _).trans
        (Nat.pow_le_pow_right (by omega) hi)))
  have hA0 : 0 ≤ A := (by positivity : 0 ≤ ‖a‖ * (D+1 : ℝ)).trans hA
  have hδ0 := (norm_nonneg _).trans h
  rw [eq, jetErr]
  grw [← hf]
  conv_rhs => rw [← div_one (_ * _)]; rhs; rw [← one_pow i]
  apply norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i zero_lt_one
    (hg.fun_sub hz).diffContOnCl
  intro z hz
  have hzD : ‖z‖ ≤ (D+1 : ℝ) := by
    rw [mem_sphere, dist_eq_norm] at hz
    have := norm_sub_norm_le z (n : ℂ)
    rw [norm_natCast] at this
    linarith [show (n : ℝ) ≤ D by exact_mod_cast hn]
  have hw : ‖a*z‖ ≤ A := by grw [norm_mul, hzD]; exact hA
  unfold g
  simp_rw [neg_mul]
  rw [show ∀ Z, (b / exp a)^n * (z^r * exp (a*z) * Z) - z^r =
    z^r * ((b / exp a)^n * (exp (a*z) * Z) - 1) from fun Z => by ring,
    norm_mul, norm_pow]
  grw [trunc_error h hδ hw hp hH, hzD]
  gcongr <;> simp
lemma jet_le {r n i S D L : ℕ} (hr : r ≤ S) (hn : n ≤ D) (hi : i ≤ L) :
    jet r n i ≤ (S+1)^L * (D+1)^S := by
  unfold jet
  grw [Nat.descFactorial_le_pow, hn.trans (Nat.le_succ _)]
  have he : r ^ i ≤ (S+1)^L := (Nat.pow_le_pow_left (hr.trans (Nat.le_succ _)) i).trans
    (Nat.pow_le_pow_right (by omega) hi)
  exact Nat.mul_le_mul he (Nat.pow_le_pow_right (by omega) (by omega))
lemma frequency_le {d} (i : Fin d) : frequency i ≤ total d := Nat.sub_le ..
namespace Param
variable (p : Param)
public def H := p.1^44 * p.L
public def M := p.1^4 * p.k
public def D := total p.d
public def src := p.tests + p.H
public def size : ℝ := Real.exp ((p.1 : ℝ) * p.k)
public def testSize : ℝ := Real.exp ((p.1 : ℝ)^2 * p.k)
public abbrev Var := Col p.k p.d × Fin p.L
public abbrev Row := Fin p.src × Fin p.M × Fin (p.D+1)
public def entry {K : Type*} [CommRing K] (a κ : K) (u : p.Row) (v : p.Var) : K :=
  κ ^ frequency v.1.1 * sourceJet a u.1 (frequency v.1.1) v.2 *
    (coeff u.2.1 (v.1.cuspSeries u.2.2.val 1) : ℤ)
lemma map_entry {K K' : Type*} [CommRing K] [CommRing K'] (f : K →+* K')
    (a κ : K) (u : p.Row) (v : p.Var) :
    f (p.entry a κ u v) = p.entry (f a) (f κ) u v := by
  simp [entry, map_sourceJet]
public structure Source (a κ : ℂ) (P : p.ArrayCoeff) : Prop where
  nz : P ≠ 0
  size (v) : |(P v : ℝ)| ≤ p.size
  vanishes (u) : ∑ v, p.entry a κ u v * (P v : ℂ) = 0
public def twist (P : p.ArrayCoeff) (a κ X θ : ℂ) (r : ℕ) (q : ℂ) : ℂ :=
  ∑ v, (P v : ℂ) * twistJet a (κ * θ) p.H r (frequency v.1.1) v.2 * v.1.cusp q X θ
variable {p} {P : p.ArrayCoeff} {a κ θ : ℂ} {r : ℕ}
lemma analyticAt_twist (P : p.ArrayCoeff) (a κ X θ r) {q : ℂ} (hq : ‖q‖ < 1) :
    AnalyticAt ℂ (p.twist P a κ X θ r) q :=
  Finset.analyticAt_fun_sum _ fun _ _ => analyticAt_const.mul (Col.analyticAt_cusp _ _ _ hq)
lemma Source.order_twist (src : p.Source a κ P)
    (hθ : θ ≠ 0) (X) (hr : r < p.tests) :
    p.M ≤ analyticOrderAt (p.twist P a κ X θ r) 0 := by
  rw [natCast_le_analyticOrderAt_iff_coeff_taylorSeries (analyticAt_twist P a κ X θ r (by simp))]
  intro m hm
  obtain ⟨w, hw⟩ := exists_coeff_weights p.k p.d X hθ
  unfold twist
  rw [taylorSeries_fun_sum (fun _ _ => analyticAt_const.fun_mul
    (Col.analyticAt_cusp _ _ _ (by simp))), map_sum]
  simp_rw [taylorSeries_const_mul, coeff_C_mul, twistJet, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro h hh
  let u (i : Fin (total p.d + 1)) : p.Row :=
    (⟨r+h, Nat.add_lt_add hr (Finset.mem_range.mp hh)⟩, ⟨m, hm⟩, i)
  calc
    _ = ∑ v, ∑ i, ((-a)^h / h.factorial * w i) * (p.entry a κ (u i) v * (P v : ℂ)) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [mul_pow, show ∀ P A k t s c : ℂ, P * (A * (k * t * s)) * c =
        P * A * k * s * (t * c) from by intros; ring, hw, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [entry, u]
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, src.vanishes, mul_zero, Finset.sum_const_zero]
variable (p)
public def precision := Real.exp (-((p.1 : ℝ)^44 * p.k))
public def goal := Real.exp (-((p.1 : ℝ)^43 * p.k))
public def ncol : ℕ := p.d * (p.d * p.k)
public def outer (V : ℝ) := (10^6 / (1 - 1/2)^7) ^ (12*p.k + p.D) * V ^ p.D
public structure TransferConditions (c V A : ℝ) : Prop where
  coeff :
    p.L * (p.size * ((p.tests + 1 : ℝ)^p.L * (p.D + 1 : ℝ)^p.tests)) ≤ p.testSize
  hp : 0 < p.H
  hH : 2*A ≤ p.H
  error :
    ↑(p.ncol * p.L : ℕ) *
      (p.size * jetErr A p.precision p.H p.D p.tests p.L * p.outer V) ≤ p.goal / 2
  depth : Real.exp (-c*p.depth) ≤ 1/2
  save :
    (p.ncol * (p.testSize * p.outer V) + 1) *
      (Real.exp (-c*p.depth) / (1/2))^p.M ≤ p.goal / 2
variable {p} {c V A : ℝ}
lemma Source.coeff_bound (src : p.Source a κ P) (tc : p.TransferConditions c V A)
    (hr : r < p.tests) (j) : |(P.test r j : ℝ)| ≤ p.testSize := by
  apply le_trans _ tc.coeff
  rw [show (p.L : ℝ) = (Finset.univ : Finset (Fin p.L)).card by simp,
    ← nsmul_eq_mul, ← Finset.sum_const]
  unfold ArrayCoeff.test
  rw [Int.cast_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro i _
  rw [Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast]
  have : 0 ≤ p.size := (Real.exp_pos _).le
  refine mul_le_mul (src.size _) ?_ (by positivity) this
  exact_mod_cast jet_le hr.le (frequency_le _) i.isLt.le
lemma testCusp_eq (P : p.ArrayCoeff) (r) (q X θ : ℂ) :
    P.testCusp r q X θ =
      ∑ v, (P v : ℂ) * jet r (frequency v.1.1) v.2 * v.1.cusp q X θ := by
  rw [Fintype.sum_prod_type]
  simp [ArrayCoeff.testCusp, ArrayCoeff.test, Finset.sum_mul]
lemma Source.error (src : p.Source a κ P) (tc : p.TransferConditions c V A)
    (he : ‖κ * θ / exp a - 1‖ ≤ p.precision) (hr : r < p.tests)
    (hA : ‖a‖ * (p.D+1 : ℝ) ≤ A) (hV : 1 ≤ V)
    {q X : ℂ} (hX : ‖X‖ ≤ V) (hθ : ‖θ‖ ≤ V) (hq : ‖q‖ ≤ 1/2) :
    ‖p.twist P a κ X θ r q - P.testCusp r q X θ‖ ≤ p.goal / 2 := by
  apply le_trans _ tc.error
  rw [twist, testCusp_eq, ← Finset.sum_sub_distrib,
    show p.ncol * p.L = (Finset.univ : Finset p.Var).card from by simp [ncol, Var, Col],
    ← nsmul_eq_mul, ← Finset.sum_const]
  apply norm_sum_le_of_le
  intro v _
  rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, Complex.norm_intCast]
  have : 0 ≤ p.size := (Real.exp_pos _).le
  have hp : p.precision ≤ 1 := by
    rw [precision, Real.exp_le_one_iff, neg_nonpos]
    positivity
  have hj := norm_twistJet_sub hr.le (frequency_le v.1.1) v.2.isLt.le hA tc.hp tc.hH he hp
  exact mul_le_mul
    (mul_le_mul (src.size _) hj (norm_nonneg _) this)
    (v.1.norm_cusp_le hq (by norm_num) hV hX hθ)
    (norm_nonneg _) (mul_nonneg this ((norm_nonneg _).trans hj))
end Param
lemma schwarz_order {r B : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) {m : ℕ} (hm : m ≤ analyticOrderAt f 0)
    (hB : ∀ z, ‖z‖ = r → ‖f z‖ ≤ B) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖f z‖ ≤ B * (‖z‖ / r)^m := by
  obtain ⟨g, hg, he, -⟩ := exists_div_power hf (mem_closedBall_self hr.le) hm
  rw [he, norm_mul, norm_pow, div_pow, ← mul_div_assoc, mul_comm B, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hg.differentiableOn.diffContOnCl_ball .rfl) ?_ ?_
  · intro w hw
    have hw' : ‖w‖ = r := by simpa using frontier_ball_subset_sphere hw
    rw [le_div_iff₀' (by positivity)]
    simpa [he, hw'] using hB w hw'
  · simpa [closure_ball _ hr.ne'] using hz
namespace Param
lemma Source.deep {p : Param} {P : p.ArrayCoeff} {a κ θ : ℂ} {c V A : ℝ}
    (src : p.Source a κ P) (tc : p.TransferConditions c V A)
    (he : ‖κ * θ / exp a - 1‖ ≤ p.precision)
    (hA : ‖a‖ * (p.D+1 : ℝ) ≤ A) (hV : 1 ≤ V)
    (hθ : ‖θ‖ ≤ V) (hne : θ ≠ 0) :
    p.Deep c V θ P := by
  refine ⟨src.nz, fun r hr => src.coeff_bound tc hr, fun r hr q X hq hX => ?_⟩
  let f := p.twist P a κ X θ r
  have hf : AnalyticOnNhd ℂ f (closedBall 0 (1/2)) := by
    intro z hz
    exact analyticAt_twist _ _ _ _ _ _ (lt_of_le_of_lt (by simpa using hz) (by norm_num))
  have hb z (hz : ‖z‖ = 1/2) :
      ‖f z‖ ≤ p.ncol * (p.testSize * p.outer V) + 1 := by
    have h1 : ‖P.testCusp r z X θ‖ ≤ p.ncol * (p.testSize * p.outer V) := by
      simpa [ncol, D, outer] using
        P.norm_testCusp_le _ (src.coeff_bound tc hr) hz.le (by norm_num) hV hX hθ
    have h2 : ‖f z - P.testCusp r z X θ‖ ≤ p.goal / 2 :=
      src.error tc he hr hA hV hX hθ hz.le
    have : p.goal ≤ 1 := by rw [goal, Real.exp_le_one_iff, neg_nonpos]; positivity
    linarith [norm_sub_norm_le (f z) (P.testCusp r z X θ)]
  have hq' := hq.trans tc.depth
  have hfq : ‖f q‖ ≤ p.goal / 2 := by
    apply (schwarz_order (by norm_num) hf (src.order_twist hne X hr) hb hq').trans
    apply le_trans _ tc.save
    gcongr
    exact (norm_nonneg _).trans (hb (1/2) (by norm_num))
  have herr : ‖f q - P.testCusp r q X θ‖ ≤ p.goal / 2 :=
    src.error tc he hr hA hV hX hθ hq'
  change _ ≤ p.goal
  rw [norm_sub_rev] at herr
  linarith [norm_sub_norm_le (P.testCusp r q X θ) (f q)]
open Filter
public def budget (p : Param) := (p.k : ℝ) / (p.1 : ℝ)^54
private lemma exists_k (Z m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 0 ≤ h) :
    ∃ n ≥ m, h ≤ (k (Z,n) : ℝ) ∧ (k (Z,n) : ℝ) ≤ 4*h + k (Z,m) := by
  classical
  have ex : ∃ n ≥ m, h ≤ (k (Z,n) : ℝ) := by
    obtain ⟨l, hl⟩ := exists_nat_gt h
    refine ⟨m+l, by omega, hl.le.trans (Nat.cast_le.mpr ?_)⟩
    exact (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _))
  let n := Nat.find ex
  obtain ⟨hn, hn'⟩ := Nat.find_spec ex
  change m ≤ n at hn
  refine ⟨n, hn, hn', ?_⟩
  rcases hn.eq_or_lt with eq | lt
  · rw [← eq]
    linarith
  · obtain ⟨l, hl⟩ : ∃ l, n = l+1 := ⟨n-1, by omega⟩
    have hlh : (k (Z,l) : ℝ) < h := lt_of_not_ge fun bad =>
      Nat.find_min ex (show l < n by omega) ⟨by omega, bad⟩
    have hstep : k (Z,n) ≤ 4 * k (Z,l) := by
      rw [hl]
      change (l+1) * 2^(l+1) ≤ 4 * (l * 2^l)
      rw [pow_succ]
      grw [show l+1 ≤ 2*l by omega]
      exact le_of_eq (by ring)
    linarith [show (k (Z,n) : ℝ) ≤ 4 * k (Z,l) by exact_mod_cast hstep]
lemma select {Q : Param → Prop} (hq : ∀ᶠ p in large, Q p) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 ≤ h → ∃ p, Q p ∧ h ≤ p.budget ∧
      Real.exp (-C * (1+h)) * B ≤ p.precision := by
  obtain ⟨Z, hq', hz⟩ := ((eventually_curry_iff.mp hq).and (eventually_ge_atTop 1)).exists
  obtain ⟨m, hm⟩ := eventually_atTop.1 (hq'.and (eventually_ge_atTop 1))
  have hz' : 0 < (Z : ℝ) := by exact_mod_cast hz
  refine ⟨(Z:ℝ)^44 * (4*Z^54 + k (Z,m)) + |B|, by positivity, fun h hh => ?_⟩
  obtain ⟨n, hn, hn1, hn2⟩ := exists_k Z m (hm m le_rfl).2 (h * Z^54) (by positivity)
  refine ⟨(Z,n), (hm n hn).1, (le_div_iff₀ (pow_pos hz' _)).mpr hn1, ?_⟩
  have hb : B ≤ Real.exp |B| := (le_abs_self _).trans (Real.add_one_le_exp _ |>.trans' (by linarith))
  apply le_trans (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)
  rw [← Real.exp_add, precision, Real.exp_le_exp]
  dsimp
  have hpos : 0 ≤ (Z : ℝ)^44 * k (Z,m) * h + (Z : ℝ)^98 * 4 + |B| * h := by positivity
  linear_combination (Z : ℝ)^44 * hn2 + hpos
end Param
open Filter
lemma auxiliary_of_source
    (htc : ∀ c : ℝ, 0 < c → ∀ V : ℕ → ℝ, (∀ z, 1 ≤ V z) →
      ∀ a : ℂ, ∀ᶠ p : Param in large, ∃ A, ‖a‖ * (p.D+1 : ℝ) ≤ A ∧
        p.TransferConditions c (V p.1) A)
    (hn : ∀ κ : qbar, 0 ≤ Arith.height κ)
    (hs : ∀ a : qbar, ∀ d : ℕ, ∀ᶠ p : Param in large,
      ∀ κ : qbar, (minpoly ℚ κ).natDegree ≤ d → Arith.height κ ≤ p.budget →
        ∃ P, p.Source a κ P) :
    Auxiliary := by
  intro θ hθ hob a d
  obtain ⟨c, hc, V, hob⟩ := hob
  let V' z := max 1 (max (V z) ‖θ‖)
  have hv' : ∀ z, 1 ≤ V' z := fun _ => le_max_left ..
  obtain ⟨C, hC, sel⟩ := Param.select
    (hob.and ((htc c hc V' hv' a).and (hs a d))) ‖θ / exp a‖
  refine ⟨C, hC, fun κ hd => ?_⟩
  obtain ⟨p, ⟨hob', ⟨A, hA, tc⟩, hs'⟩, hb, hprec⟩ := sel _ (hn κ)
  obtain ⟨P, src⟩ := hs' κ hd hb
  by_contra! hκ
  have he : ‖κ * θ / exp a - 1‖ ≤ p.precision := by
    rw [show (κ:ℂ) * θ / exp a - 1 = (κ - exp a / θ) * (θ / exp a) by field_simp,
      norm_mul, norm_sub_rev]
    exact (mul_le_mul_of_nonneg_right hκ.le (norm_nonneg _)).trans hprec
  have hd' := src.deep tc he hA (hv' _) (by simp [V']) hθ
  exact hob' P ⟨hd'.nz, hd'.coefficients, fun r hr q X hq hX =>
    hd'.small r hr q X hq (hX.trans (by simp [V']))⟩
end OAI.NumberTheory.Transcendence.Exponential.ME
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorNumeric ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Graded
theorem cost {b : Budget} {n x y : ℕ}
    (hx : 4096 ≤ b.fuel n → x ≤ 32 * b.fuel n)
    (hy : 4096 ≤ b.fuel n → y ≤ 32 * b.fuel n) :
    x * y < b.fuel (n+1) := by
  have big := b.big n
  have lt : 32 * b.fuel n < b.fuel n ^ 2 := lt_of_lt_of_le (by omega) (b.square n)
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt
    ((hx big).trans_lt lt) ((hy big).trans_lt lt))
  rw [←pow_add]
  exact b.pow' n (by decide)
theorem Amount.nd {σ : Type} {S : Source σ} {n : ℕ} {x} (h : Amount S n x) :
    NDigits S.b.w S.inputs (S.b.fuel n) x := h.digits
theorem Numeric.assemblyStep : Numeric where
  fin b k hk := by
    have := (Nat.clog_le_iff_le_pow (by decide)).mpr hk
    have := b.big 0
    have : 4096 * b.fuel 0 ≤ b.fuel 1 := b.jump 0
    exact ⟨(Codec.fast_fin k).mono (by omega)⟩
  val {_ _ n k x} h := by
    have len := h.len
    rw [Codec.len_fin, Nat.clog_le_iff_le_pow (by decide)] at len
    exact ⟨fun s => (x s).isLt.le.trans len, h.easy.fin_val⟩
  add {_ S n x y} h g := by
    have bd (s) : x s + y s ≤ 2 ^ (S.b.fuel n + 1) := by
      rw [pow_succ, mul_two]
      exact Nat.add_le_add (h.bound s) (g.bound s)
    have := S.b.big n
    have := S.b.jump n
    exact ⟨fun s => (bd s).trans (Nat.pow_le_pow_right (by decide) (by omega)),
      (h.nd.add g.nd _ bd).mono (cost (by omega) (by omega)).le⟩
  scale {_ S n x} h {k} hk := by
    have bd (s) : k * x s ≤ 2 ^ (S.b.fuel n + S.b.fuel n) := by
      rw [pow_add]
      exact Nat.mul_le_mul
        (hk.trans (Nat.pow_le_pow_right (by decide) (S.b.base n))) (h.bound s)
    have := S.b.big n
    have := S.b.jump n
    exact ⟨fun s => (bd s).trans (Nat.pow_le_pow_right (by decide) (by omega)),
      ((NDigits.const (k := 0) k).mul h.nd _ bd).mono (cost (by omega) (by omega)).le⟩
  lt h g := ⟨(h.nd.lt g.nd _ h.bound g.bound).mono (cost (by omega) (by omega)).le⟩
  le h g := ⟨(h.nd.le g.nd _ h.bound g.bound).mono (cost (by omega) (by omega))⟩
  eq h g := ⟨(h.nd.eq g.nd _ h.bound g.bound).mono (cost (by omega) (by omega)).le⟩
end Graded
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskCable ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
open Map
variable (s : Scale)
theorem neighbor_induct {P : s.pid → Prop} (p : s.pid) (base : P p)
    (step : ∀ q i, P q → P (s.neighbor q i)) (q : s.pid) : P q := by
  suffices h : ∀ (t : Finset (Fin s.L)) (q : s.pid), (∀ i ∉ t, q i = p i) → P q from
    h Finset.univ q (by simp)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro q h
    rwa [show q = p by funext i; exact h i (by simp)]
  | @insert i t _ ih =>
    intro q h
    by_cases hq : q i = p i
    · refine ih q (fun j hj => ?_)
      by_cases e : j = i
      · exact e.symm ▸ hq
      · exact h j (by simp [hj,e])
    · rw [← s.neighbor_neighbor q i]
      apply step
      apply ih
      intro j hj
      by_cases e : j = i
      · subst j
        unfold neighbor
        rw [if_pos rfl]
        revert hq
        cases q i <;> cases p i <;> simp
      · simpa [neighbor,e] using h j (by simp [hj,e])
theorem neighbor_const {α : Type*} (f : s.pid → α)
    (h : ∀ p i, f (s.neighbor p i) = f p) (p q : s.pid) : f p = f q :=
  s.neighbor_induct (P := (f p = f ·)) p rfl (fun x i ih => ih.trans (h x i).symm) q
public def cableTerm (a : ℕ) (i : Fin s.L) (j : Fin s.n) : Fin (a + s.L*s.n) :=
  Fin.natAdd a (finProdFinEquiv (i,j))
theorem cableTerm_injective (a : ℕ) :
    Function.Injective (Function.uncurry (s.cableTerm a)) :=
  (Fin.natAdd_injective ..).comp finProdFinEquiv.injective
public def cableFlip (x : Σ _p : s.pid, Fin s.L × Fin s.n) : Σ _p : s.pid, Fin s.L × Fin s.n :=
  ⟨s.neighbor x.1 x.2.1, x.2.1, x.2.2.rev⟩
theorem cableFlip_involutive : Function.Involutive s.cableFlip := by
  intro x
  simp [cableFlip,neighbor_neighbor]
variable {a : ℕ} {V : s.pid → Type}
    {G : (p : s.pid) → Map (V p)}
    {terminal : (p : s.pid) → V p → Option (Fin (a + s.L*s.n))}
    (hp : ∀ p, (G p).Panel (terminal p))
public def cableStub (p : s.pid) (ij : Fin s.L × Fin s.n) : Dart (V p) :=
  ((hp p).root (s.cableTerm a ij.1 ij.2),0)
theorem cableStub_injective (p : s.pid) : Function.Injective (s.cableStub hp p) :=
  fun _ _ e => s.cableTerm_injective a ((hp p).root_injective (congrArg Prod.fst e))
public def joinCables : Map (Sigma V) :=
  Map.join G (s.cableStub hp) (s.cableStub_injective hp) (fun p _ => (hp p).flip_root _)
    s.cableFlip s.cableFlip_involutive
theorem joinCables_flip_stub (p : s.pid) (i : Fin s.L) (j : Fin s.n) :
    (s.joinCables hp).flip (embedDart p (s.cableStub hp p (i,j))) =
      embedDart (s.neighbor p i) (s.cableStub hp (s.neighbor p i) (i,j.rev)) :=
  join_flip_stub G (s.cableStub hp) _ _ _ _ ⟨p,i,j⟩
theorem joinCables_flip_other (p : s.pid) (d : Dart (V p))
    (hd : d ∉ Set.range (s.cableStub hp p)) :
    (s.joinCables hp).flip (embedDart p d) = embedDart p ((G p).flip d) :=
  join_flip_other G (s.cableStub hp) _ _ _ _ p d hd
theorem joinCables_preconn : (s.joinCables hp).Preconn := by
  let : ∀ p, Nonempty (V p) := fun p =>
    ⟨(s.cableStub hp p (⟨0,s.L_pos⟩,⟨0,s.n_pos⟩)).1⟩
  apply (join_preconn_iff _ _ _ _ _ _ (fun p => (hp p).preconn)).mpr
  intro p
  exact s.neighbor_induct p .refl fun _ i ih => .tail ih ⟨(i,⟨0,s.n_pos⟩),rfl⟩
theorem not_mem_cableStub_iff (p : s.pid) (d : Dart (V p)) :
    d ∉ Set.range (s.cableStub hp p) ↔
    (d.2 = 0 → ∀ t, terminal p d.1 = some t → t.val < a) := by
  constructor
  · intro hd e t ht
    by_contra! ge
    let u : Fin (s.L*s.n) := ⟨t.val - a, by omega⟩
    have : t = Fin.natAdd a u := Fin.ext (Nat.add_sub_of_le ge).symm
    obtain ⟨ij,hij⟩ := finProdFinEquiv.surjective u
    refine hd ⟨ij, Prod.ext ?_ e.symm⟩
    have hroot := (hp p).eq_root ht
    rw [this, ← hij] at hroot
    exact hroot.symm
  · rintro h ⟨ij,rfl⟩
    have := h rfl _ ((hp p).terminal_root _)
    simp [cableTerm] at this
private theorem blocks_aux (l : List (List Map.Plane)) (h : ∀ m ∈ l, m.sum.1 = 0) :
    l.flatten.sum.1 = 0 ∧ area l.flatten = (l.map area).sum := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons m l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    obtain ⟨h₁,h₂⟩ := ih h.2
    simp [-List.sum_flatten, area_append, wedge, h.1, h₁, h₂]
private theorem blocks {a m n : ℕ} (f : Fin (a + m*n) → Map.Plane)
    (hz : ∀ t, t.val < a → f t = 0)
    (hs : ∀ i : Fin m, ∑ j : Fin n, (f (Fin.natAdd a (finProdFinEquiv (i,j)))).1 = 0) :
    area (List.ofFn f) =
      ∑ i : Fin m, area (List.ofFn fun j : Fin n => f (Fin.natAdd a (finProdFinEquiv (i,j)))) := by
  rw [List.ofFn_add, List.ofFn_mul]
  have pre (h : a ≤ a + m*n) :
      (fun i => f (Fin.castLE h i)) = fun _ => 0 :=
    funext fun i => hz _ i.isLt
  have pair (i : Fin m) (j : Fin n) (h : i.val*n+j.val < m*n) :
      (⟨_,h⟩ : Fin (m*n)) = finProdFinEquiv (i,j) :=
    Fin.ext (by simp [Nat.add_comm, Nat.mul_comm])
  simp only [pre, List.ofFn_const, pair]
  rw [area_append, area_replicate_zero, List.sum_replicate, smul_zero, zero_wedge, zero_add, add_zero]
  rw [(blocks_aux _ ?_).2, List.map_ofFn, List.sum_ofFn]
  · rfl
  · intro m hm
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
    rw [List.sum_ofFn, Prod.fst_sum]
    exact hs i
private theorem area_rev_neg {n : ℕ} (f g : Fin n → Map.Plane)
    (h : ∀ j, g j.rev = -f j) :
    area (List.ofFn g) = -area (List.ofFn f) := by
  have he : (List.ofFn g).reverse = (List.ofFn f).map (-·) := by
    apply List.ext_getElem
    · simp
    intro i h₁ h₂
    rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_map, List.getElem_ofFn, ← h]
    congr 1
    ext
    simp [Fin.rev]
    omega
  rw [← neg_neg (area (List.ofFn g)), ← area_reverse, he, area_map_neg]
theorem joinCables_limited [∀ p, Finite (V p)] : (s.joinCables hp).Limited (s.N*s.L) := by
  let d (pi : s.pid × Fin s.L) (j : Fin s.n) :=
    embedDart (V := V) pi.1 (s.cableStub hp pi.1 (pi.2,j))
  let e : (s.pid × Fin s.L) ≃ Fin (s.N*s.L) :=
    Fintype.equivFinOfCardEq (by simp [pid,N])
  let test : (Dart (Sigma V) → ℚ) →ₗ[ℚ] Fin (s.N*s.L) → ℚ := {
    toFun := fun x k => ∑ j, x (d (e.symm k) j)
    map_add' := by intros; funext; simp [Finset.sum_add_distrib]
    map_smul' := by intros; funext; simp [Finset.mul_sum]
  }
  refine ⟨test, ?_⟩
  intro u hu hk
  let row p := u ∘ embedDart p
  let atTerm (p) (t) := row p ((hp p).root t, 0)
  let cableArea p i := area (List.ofFn fun j => u (d (p,i) j))
  have tested pi : ∑ j, (u (d pi j)).1 = 0 := by
    have : ∑ j, (u (d (e.symm (e pi)) j)).1 = 0 := congrFun hk (e pi)
    rwa [e.symm_apply_apply] at this
  have cancel p i : cableArea (s.neighbor p i) i = -cableArea p i := by
    apply area_rev_neg
    intro j
    convert hu.neg (d (p,i) j) (by simp) using 1
    simp [d,s.joinCables_flip_stub]
  have pre p t (ht : t.val < a) : atTerm p t = 0 := by
    let port := ((hp p).root t, (0 : Port))
    apply hu.zero (embedDart p port) (by simp)
    have other : port ∉ Set.range (s.cableStub hp p) := by
      refine (s.not_mem_cableStub_iff ..).mpr (fun _ t' h => ?_)
      have : t = t' := Option.some.inj (((hp p).terminal_root t).symm.trans h)
      exact this ▸ ht
    rw [s.joinCables_flip_other hp p port other]
    simp [port]
  have panelArea p : totalArea (row p) = ∑ i, cableArea p i := by
    rw [(hp p).disk, List.map_ofFn]
    · exact blocks (atTerm p) (pre p) (fun i => tested (p,i))
    · constructor
      · exact fun v => hu.sum ⟨p,v⟩
      · intro port hm
        have other : port ∉ Set.range (s.cableStub hp p) := by
          rintro ⟨ij,rfl⟩
          exact hm (List.mem_ofFn.mpr ⟨s.cableTerm a ij.1 ij.2,rfl⟩)
        dsimp only [row,Function.comp_apply]
        rw [← s.joinCables_flip_other hp p port other]
        exact hu.neg _ (by simp)
  rw [totalArea_sigma]
  change ∑ p, totalArea (row p) = 0
  simp only [panelArea]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  let perm : Equiv.Perm s.pid := ⟨(s.neighbor · i),(s.neighbor · i),
    fun p => s.neighbor_neighbor p i, fun p => s.neighbor_neighbor p i⟩
  apply neg_eq_self.mp
  rw [← Finset.sum_neg_distrib]
  exact Fintype.sum_equiv perm _ _ (fun p => (cancel p i).symm)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskEuler ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler
open Function Module
open scoped Classical
section Prefix
variable {n : ℕ}
theorem cycle_induction [NeZero n] {P : Fin n → Prop} (base : P 0)
    (step : ∀ i, P i → P (i+1)) (i : Fin n) : P i := by
  obtain _|n := n
  · exact Fin.elim0 i
  exact Fin.induction base (fun j => by simpa [Fin.coeSucc_eq_succ] using step j.castSucc) i
theorem potential_exists [NeZero n] (x : Fin n → ℚ) (h : ∑ i, x i = 0) :
    ∃ c : Fin n → ℚ, ∀ i, c (i+1) - c i = x i := by
  obtain _|n := n
  · exact (NeZero.ne 0 rfl).elim
  let c : Fin (n+1) → ℚ := Fin.induction 0 fun i r => r + x i.castSucc
  have aux (i : Fin n) : c (i.castSucc + 1) - c i.castSucc = x i.castSucc := by
    simp [c, Fin.coeSucc_eq_succ]
  refine ⟨c, Fin.lastCases ?_ aux⟩
  have : ∑ i, (c (i+1) - c i) = ∑ i, x i := by
    rw [Finset.sum_sub_distrib, h]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight 1) c)
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc x] at this
  simp only [aux] at this
  exact add_left_cancel this
private theorem area_aux (x y c : Fin (n+1) → ℚ)
    (hc : ∀ i : Fin n, c i.succ - c i.castSucc = x i.castSucc) :
    area (List.ofFn fun i => (x i, y i)) +
      (2*c 0 + ∑ i, x i) * ∑ i, y i =
      ∑ i, (2*c i + x i) * y i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := ih (x ∘ Fin.succ) (y ∘ Fin.succ) (c ∘ Fin.succ)
      (fun i => hc i.succ)
    have hs : c (Fin.succ 0) - c 0 = x 0 := hc 0
    simp only [comp_apply] at ht
    rw [List.ofFn_succ, area_cons, List.sum_ofFn,
      Fin.sum_univ_succ x, Fin.sum_univ_succ y,
      Fin.sum_univ_succ (fun i => (2*c i + x i)*y i)]
    simp only [wedge, Prod.fst_sum, Prod.snd_sum]
    linear_combination ht - 2 * (∑ i, y (Fin.succ i)) * hs
theorem area_formula [NeZero n] (x y c : Fin n → ℚ)
    (hc : ∀ i, c (i+1) - c i = x i) (hy : ∑ i, y i = 0) :
    area (List.ofFn fun i => (x i, y i)) = ∑ i, (2*c i + x i) * y i := by
  obtain _|n := n
  · exact (NeZero.ne 0 rfl).elim
  have := area_aux x y c (fun i => by simpa [Fin.coeSucc_eq_succ] using hc i.castSucc)
  simpa [hy] using this
end Prefix
variable {V : Type}
public def rot : Equiv.Perm (Dart V) :=
  (Equiv.refl V).prodCongr (Equiv.addRight 1)
theorem rot_apply (d : Dart V) : rot d = (d.1,d.2+1) := rfl
public def face (G : Map V) : Equiv.Perm (Dart V) :=
  G.involutive.toPerm.trans rot
theorem face_apply (G : Map V) (d : Dart V) :
    face G d = rot (G.flip d) := rfl
public structure Net (V : Type) (b : ℕ) where
  g : Map V
  t : Fin b → Dart V
  inj : Injective t
  fixed : ∀ i, g.flip (t i) = t i
  conn : g.Preconn
namespace Net
variable {b : ℕ} (n : Net V b)
public def boundary : List (Dart V) := List.ofFn n.t
theorem mem (i : Fin b) : n.t i ∈ n.boundary := by simp [boundary]
theorem nodup : n.boundary.Nodup := List.nodup_ofFn.mpr n.inj
theorem fixed_of_mem (d : Dart V) (hd : d ∈ n.boundary) : n.g.flip d = d := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
  exact n.fixed i
theorem other {d : Dart V} (hd : d ∉ n.boundary) : n.g.flip d ∉ n.boundary :=
  fun he => hd (by rwa [← n.g.flip_flip d, n.fixed_of_mem _ he])
public def A : Submodule ℚ (Dart V → ℚ) where
  carrier := {x | ∀ d ∉ n.boundary, x (n.g.flip d) = -x d}
  add_mem' hx hy := fun d hd => by
    simp only [Pi.add_apply, hx d hd, hy d hd, neg_add]
  zero_mem' := fun _ _ => by simp
  smul_mem' r _ hx := fun d hd => by simp [hx d hd]
public def B : n.A →ₗ[ℚ] (V → ℚ) where
  toFun x v := ∑ p, x.val (v,p)
  map_add' _ _ := by ext; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.mul_sum]
theorem flow_iff (x : n.A) : n.g.Flow n.boundary x.val ↔ n.B x = 0 :=
  ⟨fun h => funext h.sum, fun h => ⟨fun v => congrFun h v, x.property⟩⟩
public def C : Submodule ℚ (Dart V → ℚ) where
  carrier := {c | ∀ d ∉ n.boundary, c (face n.g d) = c d}
  add_mem' hx hy := fun d hd => by simp [hx d hd, hy d hd]
  zero_mem' := fun _ _ => rfl
  smul_mem' r _ hx := fun d hd => by simp [hx d hd]
theorem cross (c : n.C) {d : Dart V} (hd : d ∉ n.boundary) :
    c.val (rot d) = c.val (n.g.flip d) := by
  simpa [face_apply] using c.property _ (n.other hd)
public def deriv (c : Dart V → ℚ) (d : Dart V) : ℚ := c (rot d) - c d
theorem flow_deriv (c : n.C) : n.g.Flow n.boundary (deriv c.val) := by
  constructor
  · intro v
    unfold deriv
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight 1) fun p => c.val (v,p))
  · intro d hd
    have h : c.val (rot (n.g.flip d)) = c.val d := c.property d hd
    simp [deriv, h, n.cross c hd]
public def toFlow {x : Dart V → ℚ} (hx : n.g.Flow n.boundary x) : LinearMap.ker n.B :=
  ⟨⟨x,hx.neg⟩, (n.flow_iff _).mp hx⟩
public def D [NeZero b] : n.C →ₗ[ℚ] LinearMap.ker n.B × ℚ where
  toFun c := (n.toFlow (n.flow_deriv c), c.val (n.t 0))
  map_add' x y := by
    refine Prod.ext (Subtype.ext <| Subtype.ext <| funext ?_) rfl
    intro d
    change deriv (x.val + y.val) d = deriv x.val d + deriv y.val d
    simp [deriv]; ring
  map_smul' r x := by
    refine Prod.ext (Subtype.ext <| Subtype.ext <| funext ?_) rfl
    intro d
    change deriv (r • x.val) d = r • deriv x.val d
    simp [deriv, mul_sub]
theorem D_injective [NeZero b] : Injective n.D := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have h₀ : c.val (n.t 0) = 0 := congrArg Prod.snd hc
  have h (d : Dart V) : c.val (rot d) = c.val d :=
    sub_eq_zero.mp (congrArg (fun p => p.1.val.val d) hc)
  have hp' (v : V) : ∀ p : Port, c.val (v,p) = c.val (v,0) := by
    exact cycle_induction rfl (fun p ih => (h (v,p)).trans ih)
  have hp (d : Dart V) : c.val d = c.val (d.1,0) := hp' _ _
  refine Subtype.ext (funext fun d => ?_)
  change c.val d = 0
  rw [← h₀, hp d, hp (n.t 0)]
  refine (n.conn _ _).const (fun v => c.val (v,0)) ?_
  intro d
  by_cases hd : d ∈ n.boundary
  · rw [n.fixed_of_mem d hd]
  · rw [← hp d, ← hp (n.g.flip d), ← n.cross c hd, h]
private def single {α : Type} (a : α) (i : α) : ℚ :=
  if i = a then 1 else 0
private theorem sum_single_port (d : Dart V) (v : V) :
    ∑ p, single d (v,p) = single d.1 v := by
  obtain ⟨w,q⟩ := d
  by_cases h : v = w <;> simp [single, h]
private theorem dot_single {α : Type} [Fintype α] (a : α) (w : α → ℚ) :
    ∑ i, w i * single a i = w a := by simp [single]
private def endSpike (i : Fin b) : n.A := ⟨single (n.t i), by
  intro d hd
  have h : d ≠ n.t i := by rintro rfl; exact hd (n.mem i)
  have k : n.g.flip d ≠ n.t i := fun e => n.other hd (e.symm ▸ n.mem i)
  simp [single,h,k]⟩
private theorem B_endSpike (i : Fin b) :
    n.B (n.endSpike i) = single (n.t i).1 := funext (sum_single_port _)
private def spike (d : Dart V) : n.A := ⟨single d - single (n.g.flip d), by
  intro p _
  simp [single, n.g.involutive.injective.eq_iff,
    show n.g.flip p = d ↔ p = n.g.flip d from n.g.involutive.eq_iff]
  split_ifs <;> rfl⟩
private theorem B_spike (d : Dart V) :
    n.B (n.spike d) = single d.1 - single (n.g.flip d).1 := by
  ext v
  simp [B, spike, Finset.sum_sub_distrib, sum_single_port]
private theorem endSpike_t (i j : Fin b) : (n.endSpike i).val (n.t j) = single i j := by
  simp [endSpike, single, n.inj.eq_iff]
private theorem spike_t (d : Dart V) (j : Fin b) : (n.spike d).val (n.t j) = 0 := by
  have h : n.t j = n.g.flip d ↔ n.t j = d := by rw [← n.g.involutive.eq_iff, n.fixed]
  simp [spike, single, h]; split_ifs <;> simp
private theorem range_single [NeZero b] (v : V) : ∃ z, n.B z = single v := by
  refine (n.conn (n.t 0).1 v).induct (P := fun w => ∃ z, n.B z = single w) ⟨_, n.B_endSpike _⟩ ?_
  rintro w p ⟨z,hz⟩
  exact ⟨z - n.spike (w,p), by rw [map_sub, hz, B_spike]; simp⟩
theorem B_surjective [Fintype V] [NeZero b] : Surjective n.B := by
  choose z hz using n.range_single
  intro f
  refine ⟨∑ v, f v • z v, ?_⟩
  ext
  simp [map_sum, hz, single]
section Area
variable [Fintype V]
theorem totalFormula (x y c : Dart V → ℚ) (hc : deriv c = x)
    (hy : n.g.Flow n.boundary y) :
    totalArea (fun d => (x d,y d)) = ∑ d, (2*c d + x d)*y d := by
  rw [totalArea_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  have := area_formula (fun p => x (v,p)) _ (fun p => c (v,p))
    (fun p => congrFun hc (v,p)) (hy.sum v)
  simpa [vertexArea, Port, List.ofFn_succ] using this
theorem boundarySum {y : Dart V → ℚ} (hy : n.g.Flow n.boundary y) :
    ∑ i, y (n.t i) = 0 := by
  simpa [boundary, List.map_ofFn, List.sum_ofFn] using hy.boundary_sum n.nodup n.fixed_of_mem
theorem outerFormula [NeZero b] (x y : Dart V → ℚ) (z : Fin b → ℚ)
    (hz : ∀ i, z (i+1) - z i = x (n.t i))
    (hy : n.g.Flow n.boundary y) :
    area (n.boundary.map fun d => (x d,y d)) = ∑ i, (2*z i + x (n.t i))*y (n.t i) := by
  rw [boundary, List.map_ofFn]
  exact area_formula _ _ _ hz (n.boundarySum hy)
private def discrepancy (a : Dart V → ℚ) (w : Fin b → ℚ) : n.A →ₗ[ℚ] ℚ where
  toFun y := ∑ d, a d * y.val d - ∑ i, w i * y.val (n.t i)
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]; ring
  map_smul' r _ := by simp [mul_left_comm _ r, mul_sub, Finset.mul_sum]
private theorem discrepancy_endSpike (a : Dart V → ℚ) (w : Fin b → ℚ) (i : Fin b) :
    n.discrepancy a w (n.endSpike i) = a (n.t i) - w i := by
  simp only [discrepancy, LinearMap.coe_mk, AddHom.coe_mk, endSpike_t, dot_single]
  simp [endSpike, dot_single]
private theorem discrepancy_spike (a : Dart V → ℚ) (w : Fin b → ℚ) (d : Dart V) :
    n.discrepancy a w (n.spike d) = a d - a (n.g.flip d) := by
  simp [discrepancy, spike_t]
  simp [spike, mul_sub, Finset.sum_sub_distrib, dot_single]
variable [NeZero b]
private theorem exact_discrepancy (a : Dart V → ℚ) (w : Fin b → ℚ)
    (h : ∀ y, n.B y = 0 → n.discrepancy a w y = 0) :
    ∃ s : V → ℚ, (∀ i, a (n.t i) - w i = s (n.t i).1) ∧
      (∀ d, a d - a (n.g.flip d) = s d.1 - s (n.g.flip d).1) := by
  have k (y z : n.A) (e : n.B y = n.B z) :
      n.discrepancy a w y = n.discrepancy a w z := by
    rw [← sub_eq_zero, ← map_sub]; exact h _ (by simp [e])
  choose u hu using n.range_single
  refine ⟨fun v => n.discrepancy a w (u v), ?_, ?_⟩
  · intro i
    rw [← n.discrepancy_endSpike]; apply k
    rw [B_endSpike, hu]
  · intro d
    rw [← n.discrepancy_spike, ← map_sub]; apply k
    rw [B_spike, map_sub, hu, hu]
public def Follows (c : Dart V → ℚ) :=
  ∀ i, c (face n.g (n.t i)) = c (n.t (i+1))
theorem integrate (h : n.g.Disk n.boundary) (x : Dart V → ℚ)
    (hx : n.g.Flow n.boundary x) (r : ℚ) :
    ∃ c : n.C, deriv c.val = x ∧ c.val (n.t 0) = r ∧ n.Follows c.val := by
  obtain ⟨c, hc⟩ : ∃ c, deriv c = x := by
    choose p hp using fun v => potential_exists _ (hx.sum v)
    exact ⟨fun d => p d.1 d.2, funext (fun d => hp _ _)⟩
  have hc' (d : Dart V) : c (rot d) - c d = x d := congrFun hc d
  obtain ⟨z,hz⟩ := potential_exists (fun i => x (n.t i)) (n.boundarySum hx)
  let a (d : Dart V) := 2*c d + x d
  let w (i : Fin b) := 2*z i + x (n.t i)
  have hd (y : n.A) (hy' : n.B y = 0) : n.discrepancy a w y = 0 := by
    have hy := (n.flow_iff y).mpr hy'
    let u (d : Dart V) := (x d, y.val d)
    have hu : n.g.Flow n.boundary u := by
      constructor
      · intro v
        ext <;> simp [u,Prod.fst_sum,Prod.snd_sum,hx.sum,hy.sum]
      · intro d dmem; exact Prod.ext (hx.neg d dmem) (hy.neg d dmem)
    exact sub_eq_zero.mpr <| (n.totalFormula _ _ _ hc hy).symm.trans <|
      (h u hu).trans (n.outerFormula _ _ _ hz hy)
  obtain ⟨s, hs, he⟩ := n.exact_discrepancy a w hd
  dsimp [a,w] at hs he
  let c' (d : Dart V) := c d - s d.1/2 + (r-z 0)
  have mem : c' ∈ n.C := by
    intro d hnot
    rw [face_apply]
    have hr (d : Dart V) : (rot d).1 = d.1 := rfl
    simp only [c', hr]
    linear_combination hc' (n.g.flip d) - he d / 2 + hx.neg d hnot / 2
  have trace (i : Fin b) : c' (n.t i) = z i + (r-z 0) := by
    dsimp [c']; linear_combination hs i / 2
  have gradient (d : Dart V) : c' (rot d) - c' d = x d := by
    simpa [c', rot_apply] using hc' d
  refine ⟨⟨c',mem⟩, funext gradient, ?_, ?_⟩
  · change c' (n.t 0) = r
    rw [trace]; ring
  · intro i
    rw [face_apply, n.fixed]
    change c' (rot (n.t i)) = c' (n.t (i+1))
    linear_combination gradient (n.t i) + trace i - trace (i+1) - hz i
theorem integrated_area (c : n.C) (hf : n.Follows c.val)
    (x y : Dart V → ℚ) (hx : deriv c.val = x) (hy : n.g.Flow n.boundary y) :
    totalArea (fun d => (x d,y d)) = area (n.boundary.map fun d => (x d,y d)) := by
  subst x
  let z (i : Fin b) := c.val (n.t i)
  have hz (i : Fin b) : z (i+1) - z i = deriv c.val (n.t i) := by
    simp [z, ← hf i, face_apply, n.fixed, deriv]
  rw [n.totalFormula _ _ _ rfl hy, n.outerFormula _ _ _ hz hy]
  let f d := (2*c.val d + deriv c.val d)*y d
  have hn (d : Dart V) (hd : d ∉ n.boundary) : f (n.g.flip d) = - f d := by
    have h : c.val (rot (n.g.flip d)) = c.val d := c.property d hd
    simp only [f, hy.neg d hd, deriv, h, n.cross c hd]
    ring
  have hs := sum_boundary_eq n.nodup n.fixed_of_mem hn
  rw [← Fintype.sum_prod_type, boundary, List.map_ofFn, List.sum_ofFn] at hs
  exact hs.symm
theorem disk_iff :
    n.g.Disk n.boundary ↔ Surjective n.D ∧ ∀ c : n.C, n.Follows c.val := by
  constructor
  · intro h
    have g (p : LinearMap.ker n.B × ℚ) : ∃ c, n.D c = p ∧ n.Follows c.val := by
      obtain ⟨c,h₁,h₂,h₃⟩ := n.integrate h _ ((n.flow_iff p.1.val).mpr p.1.property) p.2
      exact ⟨c, Prod.ext (Subtype.ext <| Subtype.ext h₁) h₂, h₃⟩
    refine ⟨fun p => ?_, fun c => ?_⟩
    · obtain ⟨c,hc,_⟩ := g p; exact ⟨c,hc⟩
    · obtain ⟨c',hc',hf⟩ := g (n.D c)
      rwa [← n.D_injective hc']
  · rintro ⟨hs,hf⟩ u hu
    have hx : n.g.Flow n.boundary (fun d => (u d).1) :=
      ⟨fun v => by rw [← Prod.fst_sum,hu.sum]; rfl, fun d hd => congrArg Prod.fst (hu.neg d hd)⟩
    have hy : n.g.Flow n.boundary (fun d => (u d).2) :=
      ⟨fun v => by rw [← Prod.snd_sum,hu.sum]; rfl, fun d hd => congrArg Prod.snd (hu.neg d hd)⟩
    obtain ⟨c,hc⟩ := hs (n.toFlow hx,0)
    exact n.integrated_area c (hf c) _ _ (congrArg (fun p => p.1.val.val) hc) hy
end Area
private theorem surj_iff {U W : Type} [AddCommGroup U] [AddCommGroup W]
    [Module ℚ U] [Module ℚ W] [FiniteDimensional ℚ U] [FiniteDimensional ℚ W]
    (f : U →ₗ[ℚ] W × ℚ) (hi : Injective f) :
    Surjective f ↔ finrank ℚ U = finrank ℚ W + 1 := by
  rw [← finrank_self ℚ, ← finrank_prod]
  exact ⟨fun h => (LinearEquiv.ofBijective f ⟨hi,h⟩).finrank_eq,
   fun h => (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp hi⟩
theorem criterion [NeZero b] [Fintype V] :
    n.g.Disk n.boundary ↔
      (finrank ℚ n.C + Nat.card V = finrank ℚ n.A + 1) ∧
      (∀ c : n.C, n.Follows c.val) := by
  rw [disk_iff]
  apply and_congr_left'
  have hh := surj_iff (U := n.C) (W := LinearMap.ker n.B) n.D n.D_injective
  rw [hh, ← n.B.finrank_range_add_finrank_ker,
    LinearMap.range_eq_top.mpr n.B_surjective, finrank_top, finrank_pi,
    Nat.card_eq_fintype_card]
  omega
theorem finrank_restrict [Fintype V] (S : Submodule ℚ (Dart V → ℚ)) (P : Dart V → Prop)
    (h : Bijective (fun c : S => fun d : Subtype P => c.val d.val)) :
    finrank ℚ S = Nat.card (Subtype P) := by
  let f : S →ₗ[ℚ] (Subtype P → ℚ) := {
    toFun := fun c d => c.val d.val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  rw [(LinearEquiv.ofBijective f h).finrank_eq, finrank_pi, Nat.card_eq_fintype_card]
theorem finrank_A [Fintype V] {K : Type} [LinearOrder K]
    (key : Dart V → K) (hi : Injective key) (P : Dart V → Prop)
    (hp : ∀ d, P d ↔ d ∈ n.boundary ∨ key d < key (n.g.flip d)) :
    finrank ℚ n.A = Nat.card (Subtype P) := by
  rw [finrank_restrict n.A P]
  constructor
  · intro x y e
    have h d (hd : P d) : x.val d = y.val d := congrFun e ⟨d,hd⟩
    ext d
    by_cases hd : d ∈ n.boundary
    · exact h d ((hp d).mpr (.inl hd))
    rcases lt_trichotomy (key d) (key (n.g.flip d)) with hlt|he|hgt
    · exact h d ((hp d).mpr (.inr hlt))
    · have zero (z : n.A) : z.val d = 0 := neg_eq_self.mp
        (by rw [← z.property _ hd, ← hi he])
      rw [zero, zero]
    · rw [← neg_inj, ← x.property d hd, ← y.property d hd]
      apply h; rw [hp, flip_flip]; exact .inr hgt
  · intro f
    let x d := if h : P d then f ⟨d,h⟩ else
      if h : P (n.g.flip d) then -f ⟨_,h⟩ else 0
    refine ⟨⟨x,?_⟩, ?_⟩
    · intro d hd
      simp only [x, flip_flip]
      have : P d → ¬ P (n.g.flip d) := by
        simp [hp, hd, n.other hd]
        exact fun h => h.le
      split_ifs <;> simp_all
    · funext d
      exact dif_pos d.property
end Net
public structure Runs (D : Type) (M b : ℕ) where
  perm : Equiv.Perm D
  mark : D → Option (Fin b)
  key : D → Fin M
  inj : Injective key
  priority : ∀ d e, mark d ≠ none → mark e = none → key d ≤ key e
namespace Runs
public abbrev Label (M b : ℕ) := Fin M × Fin M × Option (Fin b)
variable {D : Type} {M b : ℕ} (r : Runs D M b)
public structure Check (key : Fin M) (mark : Option (Fin b)) (l l' : Label M b) : Prop where
  le : l.1 ≤ key
  here : l.1 = key → l.2.1.val = 0 ∧ l.2.2 = mark
  there : l.1 ≠ key → mark = none ∧ l.2.1.val = l'.2.1.val + 1
  carry : mark = none → l'.1 = l.1 ∧ l'.2.2 = l.2.2
include r in theorem finite : _root_.Finite D := Finite.of_injective _ r.inj
public def step (d : D) := if r.mark d = none then r.perm d else d
public def orbit (d : D) : Set D := Set.range fun n => r.step^[n] d
theorem orbit_self (d : D) : d ∈ r.orbit d := ⟨0,rfl⟩
theorem best (d : D) :
    ∃ e ∈ r.orbit d, ∀ f ∈ r.orbit d, r.key e ≤ r.key f := by
  have := r.finite
  let := Fintype.ofFinite D
  simpa using Finset.exists_min_image (r.orbit d).toFinset r.key
    ⟨d,Set.mem_toFinset.mpr (r.orbit_self d)⟩
public def root (d : D) := (r.best d).choose
theorem mem (d : D) : r.root d ∈ r.orbit d := (r.best d).choose_spec.1
theorem optimal (d e : D) (h : e ∈ r.orbit d) : r.key (r.root d) ≤ r.key e :=
  (r.best d).choose_spec.2 e h
theorem next_le (d : D) : r.key (r.root (r.step d)) ≤ r.key d := by
  have := r.finite
  by_cases hd : r.mark d = none
  swap
  · rw [show r.step d = d by simp [step,hd]]
    exact r.optimal _ _ (r.orbit_self d)
  let S := r.orbit (r.step d)
  by_cases h : ∃ e ∈ S, r.mark e ≠ none
  · obtain ⟨e,hem,he⟩ := h
    exact (r.optimal _ e hem).trans (r.priority e d he hd)
  have closed : Set.MapsTo r.perm S S := by
    intro e he
    have m : r.mark e = none := by_contra fun ne => h ⟨e,he,ne⟩
    rw [show r.perm e = r.step e by simp [step,m]]
    obtain ⟨i,rfl⟩ := he
    exact ⟨i+1, iterate_succ_apply' ..⟩
  let p (e : S) : S := ⟨r.perm e, closed e.property⟩
  have sur : Surjective p := Finite.surjective_of_injective
    fun _ _ eq => Subtype.ext (r.perm.injective (congrArg Subtype.val eq))
  obtain ⟨e,he⟩ := sur ⟨_,r.orbit_self (r.step d)⟩
  have eq : r.perm e = r.step d := congrArg Subtype.val he
  have ed : e.val = d := r.perm.injective (by simpa [step,hd] using eq)
  apply r.optimal
  exact (show d ∈ S from ed ▸ e.property)
theorem root_step (d : D) : r.root (r.step d) = r.root d := by
  apply r.inj
  apply le_antisymm
  · obtain ⟨i,hi⟩ := r.mem d
    cases i with
    | zero =>
      have : d = r.root d := hi
      exact (r.next_le d).trans_eq (congrArg _ this)
    | succ i => exact r.optimal _ _ ⟨i,hi⟩
  · obtain ⟨i,hi⟩ := r.mem (r.step d)
    exact r.optimal _ _ ⟨i+1, hi⟩
theorem root_next (d : D) (hd : r.mark d = none) : r.root (r.perm d) = r.root d := by
  simpa [step,hd] using r.root_step d
theorem root_stop (d : D) (hd : r.mark d ≠ none) : r.root d = d := by
  obtain ⟨i,hi⟩ := r.mem d
  exact hi.symm.trans (iterate_fixed (show r.step d = d by simp [step,hd]) i)
theorem invariant {α : Type} (f : D → α)
    (hf : ∀ d, r.mark d = none → f (r.perm d) = f d) (d : D) :
    f (r.root d) = f d := by
  suffices h : ∀ i, f (r.step^[i] d) = f d by
    obtain ⟨i,hi⟩ := r.mem d
    rw [← hi]; exact h i
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply']
    exact Eq.trans (show f (r.step _) = f _ by unfold step; split; exact hf _ ‹_›; rfl) ih
theorem root_root (d : D) : r.root (r.root d) = r.root d :=
  r.invariant r.root r.root_next d
theorem reaches (d : D) : ∃ i, r.step^[i] d = r.root d := r.mem d
public def distance (d : D) := Nat.find (r.reaches d)
theorem distance_spec (d : D) : r.step^[r.distance d] d = r.root d :=
  Nat.find_spec (r.reaches d)
theorem distance_zero (d : D) (hd : r.root d = d) : r.distance d = 0 :=
  Nat.eq_zero_of_le_zero <| Nat.find_min' (r.reaches d) (by rw [hd]; rfl)
theorem distance_step (d : D) (hd : r.root d ≠ d) :
    r.distance d = r.distance (r.step d) + 1 := by
  apply le_antisymm
  · exact Nat.find_min' (r.reaches d) ((r.distance_spec (r.step d)).trans (r.root_step d))
  · have h := r.distance_spec d
    cases e : r.distance d with
    | zero =>
      rw [e, iterate_zero_apply] at h; exact (hd h.symm).elim
    | succ i =>
      apply Nat.succ_le_succ
      exact Nat.find_min' (r.reaches (r.step d)) (by rw [r.root_step, ← h, e]; rfl)
theorem bounded (d : D) : r.distance d < M := by
  have aux (i : ℕ) : i ≤ r.distance d →
      r.distance (r.step^[i] d) + i = r.distance d := by
    induction i with
    | zero => intro; rfl
    | succ i ih =>
      intro hi
      rw [iterate_succ_apply']
      have := ih (by omega)
      have hn : r.root (r.step^[i] d) ≠ r.step^[i] d :=
        fun he => by have := r.distance_zero _ he; omega
      have := r.distance_step _ hn
      omega
  let f (i : Fin (r.distance d+1)) := r.step^[i.val] d
  have hinj : Injective f := by
    intro i j e
    unfold f at e
    have hi := aux i (by omega)
    have hj := aux j (by omega)
    rw [e] at hi
    exact Fin.ext (by omega)
  rw [Nat.lt_iff_add_one_le]
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective _ (r.inj.comp hinj)
public def label (d : D) : Label M b :=
  (r.key (r.root d), ⟨r.distance d,r.bounded d⟩, r.mark (r.root d))
theorem valid (d : D) : Check (r.key d) (r.mark d) (r.label d) (r.label (r.perm d)) := by
  unfold label
  constructor
  · exact r.optimal _ _ (r.orbit_self d)
  · intro e
    have he := r.inj (show r.key (r.root d) = r.key d from e)
    exact ⟨r.distance_zero d he, congrArg _ he⟩
  · intro e
    have he : r.root d ≠ d := fun h => e (congrArg _ h)
    have hm : r.mark d = none := by_contra fun h => he (r.root_stop d h)
    exact ⟨hm, by simpa [step,hm] using r.distance_step d he⟩
  · intro hm; simp [r.root_next d hm]
theorem unique (l : D → Label M b)
    (h : ∀ d, Check (r.key d) (r.mark d) (l d) (l (r.perm d))) :
    l = r.label := by
  let s := r.label
  have hs := r.valid
  have mono (a c : D → Label M b)
      (ha : ∀ d, Check (r.key d) (r.mark d) (a d) (a (r.perm d)))
      (hc : ∀ d, Check (r.key d) (r.mark d) (c d) (c (r.perm d)))
      (d : D) : (c d).1 ≤ (a d).1 := by
    induction d using (measure (fun d => (a d).2.1.val)).wf.induction with
    | h d ih =>
      by_cases e : (a d).1 = r.key d
      · rw [e]; exact (hc d).le
      obtain ⟨m,k⟩ := (ha d).there e
      rw [← ((ha d).carry m).1, ← ((hc d).carry m).1]
      exact ih _ (show (a (r.perm d)).2.1.val < (a d).2.1.val by omega)
  have he (d : D) : (l d).1 = (r.label d).1 :=
    le_antisymm (mono s l hs h d) (mono l s h hs d)
  funext d
  induction d using (measure (fun d => (l d).2.1.val)).wf.induction with
  | h d ih =>
    refine Prod.ext (he d) ?_
    by_cases e : (l d).1 = r.key d
    · obtain ⟨k,f⟩ := (h d).here e
      obtain ⟨k',f'⟩ := (hs d).here (by rwa [← he])
      exact Prod.ext (Fin.ext (k.trans k'.symm)) (f.trans f'.symm)
    · obtain ⟨m,k⟩ := (h d).there e
      have k' := ((hs d).there (by rwa [← he])).2
      have eq := ih (r.perm d) (show (l (r.perm d)).2.1.val < (l d).2.1.val by omega)
      refine Prod.ext (Fin.ext (by rw [k,k',eq])) ?_
      rw [← ((h d).carry m).2, ← ((hs d).carry m).2, eq]
theorem at_root (d : D) : (r.label d).1 = r.key d ↔ r.root d = d :=
  r.inj.eq_iff
variable [NeZero b]
public def Ordered : Prop :=
  ∀ d i, r.mark d = some i → (r.label (r.perm d)).2.2 = some (i+1)
theorem Ordered.each {r : Runs D M b} (h : r.Ordered) (h₀ : ∃! d, r.mark d = some 0)
    (i : Fin b) : ∃! d, r.mark d = some i := by
  have := r.finite
  let := Fintype.ofFinite D
  let w (i : Fin b) (d : D) : ℕ := if r.mark d = some i then 1 else 0
  have hs (j : Fin b) : (∃! d, r.mark d = some j) ↔ ∑ d, w j d = 1 := by
    simp [w, Finset.card_eq_one, Finset.ext_iff]
    apply exists_congr
    intro d
    change (r.mark d = some j ∧ ∀ d', r.mark d' = some j → d' = d) ↔ _
    exact ⟨fun ⟨hd,hu⟩ d' => ⟨hu d', by rintro rfl; exact hd⟩,
      fun e => ⟨(e d).mpr rfl, fun d' => (e d').mp⟩⟩
  refine cycle_induction (P := fun i => ∃! d, r.mark d = some i) h₀ ?_ i
  intro j hj
  let g d := w (j+1) (r.root d)
  have he (d : D) : w (j+1) d + g (r.perm d) = w j d + g d := by
    cases e : r.mark d with
    | none => simp [g,w,e,r.root_next d e]
    | some k =>
      have next : r.mark (r.root (r.perm d)) = some (k+1) := h d k e
      simp [g,w,e,r.root_stop d (by simp [e]),next,add_comm]
  rw [hs] at hj ⊢
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun d _ => he d)
  simpa [Finset.sum_add_distrib, Equiv.sum_comp r.perm, hj] using sum
end Runs
namespace Net
variable {M b : ℕ} (n : Net V b) (r : Runs (Dart V) M b)
    (perm : r.perm = face n.g)
    (mark : ∀ d i, r.mark d = some i ↔ d = n.t i)
include mark
theorem marked (d : Dart V) : d ∈ n.boundary ↔ r.mark d ≠ none := by
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    simp [(mark (n.t i) i).mpr rfl]
  · intro h
    obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp h
    rw [(mark _ i).mp hi]
    exact n.mem i
include perm
theorem mem_C (c : Dart V → ℚ) :
    c ∈ n.C ↔ ∀ d, c (r.root d) = c d := by
  constructor
  · intro hc
    apply r.invariant
    intro d hd
    rw [perm]
    exact hc d (by simp [n.marked r mark,hd])
  · intro hc d hd
    have : r.mark d = none := by simpa [n.marked r mark] using hd
    rw [← perm, ← hc (r.perm d), r.root_next d this, hc]
theorem finrank_C [Fintype V] :
    finrank ℚ n.C = Nat.card {d // r.root d = d} := by
  apply finrank_restrict
  constructor
  · intro c c' e
    ext d
    rw [← (n.mem_C r perm mark _).mp c.property d, ← (n.mem_C r perm mark _).mp c'.property d]
    exact congrFun e ⟨_, r.root_root _⟩
  · intro f
    let c d := f ⟨r.root d, r.root_root d⟩
    have hc : c ∈ n.C :=
      (n.mem_C r perm mark _).mpr fun d => congrArg f (Subtype.ext (r.root_root d))
    exact ⟨⟨c,hc⟩, funext fun d => congrArg f (Subtype.ext d.property)⟩
variable [NeZero b]
theorem follows_iff : (∀ c : n.C, n.Follows c.val) ↔ r.Ordered := by
  constructor
  · intro h d i hi
    obtain rfl := (mark d i).mp hi
    change r.mark (r.root _) = _
    rw [mark]
    let c (d : Dart V) : ℚ := if r.root d = n.t (i+1) then 1 else 0
    have hc : c ∈ n.C := by rw [n.mem_C r perm mark]; simp [c,r.root_root]
    have he : c (r.perm (n.t i)) = c (n.t (i+1)) := by rw [perm]; exact h ⟨c,hc⟩ i
    have k : r.root (n.t (i+1)) = n.t (i+1) :=
      r.root_stop _ ((n.marked r mark _).mp (n.mem _))
    simpa [c,k] using he
  · intro h c i
    have e : r.root (r.perm (n.t i)) = n.t (i+1) :=
      (mark _ _).mp (h _ i ((mark _ i).mpr rfl))
    rw [← perm, ← e, (n.mem_C r perm mark _).mp c.property]
theorem criterion_runs [Fintype V] :
    n.g.Disk n.boundary ↔
      (Nat.card {d // r.root d = d} + Nat.card V =
       Nat.card {d // r.mark d ≠ none ∨ r.key d < r.key (n.g.flip d)} + 1) ∧
      r.Ordered := by
  rw [criterion, n.finrank_C r perm mark, n.follows_iff r perm mark,
    n.finrank_A r.key r.inj (fun d => r.mark d ≠ none ∨ r.key d < r.key (n.g.flip d))]
  simp [n.marked r mark]
end Net
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskSpec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
public class HasOpenLift : Prop where
  order {V : Type} [Finite V] (G : Map V) (conn : G.Preconn)
      (S : Dart V → Prop) (fixed : ∀ d, S d → G.flip d = d) :
    ∃ (k : ℕ) (stub : Fin k → Dart V), Function.Injective stub ∧
      (∀ d, d ∈ Set.range stub ↔ S d) ∧ G.OpenLift (List.ofFn stub)
public class SparseGenus : Prop where
  sparse {V : Type} [Finite V] {G : Map V} {k : ℕ} :
    G.Limited k → G.Sparse k
theorem Map.Panel.sparse [SparseGenus] {V : Type} [Finite V] {G : Map V}
    {b : ℕ} {terminal : V → Option (Fin b)} (h : G.Panel terminal) :
    G.Sparse 0 :=
  SparseGenus.sparse h.limited
public structure PanelCert (M b : ℕ) [NeZero b] where
  alphabet : Type
  finite : Finite alphabet
  card : Nat.card alphabet ≤ (M+b+2)^1000
  test : Env (Option (Fin b) × alphabet) → Prop
  name : alphabet → Fin M
  valid {V : Type} [Finite V] (G : Map V) (terminal : V → Option (Fin b))
      (hm : Nat.card V ≤ M) (h : G.Panel terminal) :
    ∃! c : V → alphabet, ∀ v, test (G.env (fun x => (terminal x,c x)) v)
  sound {V : Type} [Finite V] (G : Map V) (terminal : V → Option (Fin b))
      (hr : ∃! v, terminal v = some 0)
      (c : V → alphabet) (hc : ∀ v, test (G.env (fun x => (terminal x,c x)) v)) :
    G.Panel terminal ∧ Function.Injective (fun v => name (c v)) ∧ Nat.card V ≤ M
  rooted {V : Type} [Finite V] (G : Map V) (terminal : V → Option (Fin b))
      (c : V → alphabet) (hc : ∀ v, test (G.env (fun x => (terminal x,c x)) v)) (v : V) :
    ∃ w, terminal w = some 0
public noncomputable instance _inst_083c_finite_1 : ∀ {M b : ℕ} [inst : NeZero.{0} b] (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelCert M b), Finite.{1} self.alphabet := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelCert.finite
public class HasPanelCert : Prop where
  scheme (M b : ℕ) [NeZero b] : Nonempty (PanelCert M b)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskWindow ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
public structure Window (b k : ℕ) where
  V : Type
  finite : Finite V
  nonempty : Nonempty V
  G : Map V
  conn : G.Preconn
  stub : Fin k → Dart V
  inj : Function.Injective stub
  fixed (s : Fin k) : G.flip (stub s) = stub s
  terminal : V → Option (Fin b)
  term_fixed (v : V) (h : terminal v ≠ none) : G.flip (v,0) = (v,0)
  sep (v : V) (h : terminal v ≠ none) : (v,0) ∉ Set.range stub
namespace Window
open Map
public noncomputable instance _inst_68ad_finite_1 : ∀ {b k : ℕ} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window b k), Finite.{1} self.V := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.finite
public noncomputable instance _inst_68ad_nonempty_2 : ∀ {b k : ℕ} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window b k), Nonempty.{1} self.V := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Window.nonempty
variable {b : ℕ}
section
variable {k : ℕ}
public inductive Subs (old : Window b k) : Window b k → Prop
  | refl : Subs old old
  | replace (newW : Window b k)
      (emptyOld : ∀ v, old.terminal v = none)
      (emptyNew : ∀ v, newW.terminal v = none)
      (lift : old.G.OpenLift (List.ofFn old.stub))
      (disk : newW.G.Disk (List.ofFn newW.stub)) : Subs old newW
private structure Admissible (W : Window b k) (x : Fin b → Map.Plane)
    (u : Dart W.V → Map.Plane) : Prop where
  sum (v : W.V) : ∑ p, u (v,p) = 0
  neg (d : Dart W.V) (hd : d ∉ Set.range W.stub)
      (hn : d.2 = 0 → W.terminal d.1 = none) : u (W.G.flip d) = -u d
  val (v : W.V) (t : Fin b) (ht : W.terminal v = some t) : u (v,0) = x t
private theorem admissible_iff {W : Window b k} (h : ∀ v, W.terminal v = none)
    {x : Fin b → Map.Plane} {u : Dart W.V → Map.Plane} :
    W.Admissible x u ↔ W.G.Flow (List.ofFn W.stub) u := by
  refine ⟨fun hu => ⟨hu.sum, fun d hd => hu.neg d ?_ (fun _ => h _)⟩, ?_⟩
  · simpa using hd
  · intro hu
    refine ⟨hu.sum, fun d hd _ => hu.neg d ?_, ?_⟩
    · simpa using hd
    · simp [h]
private theorem Subs.pull {old newW : Window b k} (h : Subs old newW)
    {x : Fin b → Map.Plane} {u : Dart newW.V → Map.Plane} (hu : newW.Admissible x u) :
    ∃ u', old.Admissible x u' ∧
      (∀ s, u' (old.stub s) = u (newW.stub s)) ∧ totalArea u' = totalArea u := by
  cases h with
  | refl => exact ⟨_, hu, fun _ => rfl, rfl⟩
  | replace _ h₁ h₂ lift disk =>
    have h := (admissible_iff h₂).mp hu
    rw [disk _ h]
    have hs := h.boundary_sum (List.nodup_ofFn.mpr newW.inj) (by simp [newW.fixed])
    obtain ⟨v, hv, he, ha⟩ := lift _ (by simp) hs
    refine ⟨v, (admissible_iff h₁).mpr hv, ?_, ha⟩
    rw [List.map_ofFn, List.map_ofFn] at he
    exact congrFun (List.ofFn_injective he)
theorem Subs.exists_iff {old newW : Window b k} (h : Subs old newW) (t : Fin b) :
    (∃ v, newW.terminal v = some t) ↔ (∃ v, old.terminal v = some t) := by
  cases h with
  | refl => rfl
  | replace _ h₁ h₂ => simp [h₁, h₂]
theorem Subs.unique {old newW : Window b k} (h : Subs old newW) {t : Fin b}
    (ht : ∀ v w, old.terminal v = some t → old.terminal w = some t → v = w) :
    ∀ v w, newW.terminal v = some t → newW.terminal w = some t → v = w := by
  cases h with
  | refl => exact ht
  | replace _ _ h₂ => simp [h₂]
end
variable {I : Type} {k : I → ℕ}
    (W : ∀ i, Window b (k i))
    (φ : (Σ i, Fin (k i)) → (Σ i, Fin (k i))) (hinv : Function.Involutive φ)
public def glue : Map (Σ i, (W i).V) :=
  Map.join (fun i => (W i).G) (fun i => (W i).stub)
    (fun i => (W i).inj) (fun i => (W i).fixed) φ hinv
public def terminals (v : Σ i, (W i).V) : Option (Fin b) :=
  (W v.1).terminal v.2
public abbrev embedStub := Map.embedStub fun i => (W i).stub
theorem flip_stub (s : Σ i, Fin (k i)) :
    (glue W φ hinv).flip (embedStub W s) = embedStub W (φ s) :=
  Map.join_flip_stub ..
theorem flip_other (i : I) (d : Dart (W i).V) (hd : d ∉ Set.range (W i).stub) :
    (glue W φ hinv).flip (embedDart i d) = embedDart i ((W i).G.flip d) :=
  Map.join_flip_other _ _ _ _ _ _ _ _ hd
theorem flip_term (v : Σ i, (W i).V) (hv : terminals W v ≠ none) :
    (glue W φ hinv).flip (v,0) = (v,0) := by
  obtain ⟨i,v⟩ := v
  exact (flip_other W φ hinv i _ ((W i).sep v hv)).trans (by rw [(W i).term_fixed v hv])
theorem glue_preconn_iff :
    (glue W φ hinv).Preconn ↔ ∀ i j, WiringReach φ i j :=
  Map.join_preconn_iff _ _ _ _ _ _ (fun i => (W i).conn)
private theorem flow_iff (r : Fin b → Σ i, (W i).V)
    (each : ∀ t, ∃! v, terminals W v = some t) (hr : ∀ t, terminals W (r t) = some t)
    (u : Dart (Σ i, (W i).V) → Map.Plane) (x : Fin b → Map.Plane) :
    ((glue W φ hinv).Flow (List.ofFn fun t => (r t, 0)) u ∧
      (fun t => u (r t,0)) = x) ↔
    ((∀ i, (W i).Admissible x (u ∘ embedDart (V := fun i => (W i).V) i)) ∧
      ∀ s, u (embedStub W (φ s)) = -u (embedStub W s)) := by
  have not_mem (i : I) (d : Dart (W i).V) :
      embedDart i d ∉ List.ofFn (fun t => (r t,0)) ↔
        (d.2 = 0 → (W i).terminal d.1 = none) := by
    rw [List.mem_ofFn]
    obtain ⟨v,p⟩ := d
    constructor
    · rintro h rfl
      cases he : (W i).terminal v with
      | none => rfl
      | some t =>
        have : r t = ⟨i,v⟩ := (each t).unique (hr t) he
        exact (h ⟨t, by rw [this]⟩).elim
    · rintro h ⟨t,he⟩
      have hp : p = 0 := congrArg Prod.snd he.symm
      have hv : r t = ⟨i,v⟩ := congrArg Prod.fst he
      have := hr t
      rw [hv, terminals, h hp] at this
      cases this
  constructor
  · rintro ⟨hu,rfl⟩
    constructor
    · intro i
      refine ⟨fun v => hu.sum ⟨i,v⟩, ?_, ?_⟩
      · intro d hd hn
        rw [Function.comp_apply, ← flip_other W φ hinv i d hd]
        exact hu.neg _ ((not_mem i d).mpr hn)
      · intro v t ht
        have : r t = ⟨i,v⟩ := (each t).unique (hr t) ht
        rw [this]
        rfl
    · rintro ⟨i,s⟩
      rw [← flip_stub W φ hinv]
      refine hu.neg _ ((not_mem i ((W i).stub s)).mpr fun hp => ?_)
      by_contra h
      exact (W i).sep _ h ⟨s, Prod.ext rfl hp⟩
  · rintro ⟨h,k1⟩
    refine ⟨⟨fun v => (h v.1).sum v.2, ?_⟩, funext fun t => (h _).val _ t (hr t)⟩
    refine Map.stub_cases (fun i => (W i).stub) ?_ ?_
    · intro s _
      rw [flip_stub]
      exact k1 s
    · intro i d hd hm
      rw [flip_other W φ hinv i d hd]
      exact (h i).neg _ hd ((not_mem i d).mp hm)
variable {W φ hinv}
theorem glue_subs [Finite I] {W' : ∀ i, Window b (k i)}
    (h : ∀ i, (W i).Subs (W' i))
    (hp : (glue W φ hinv).Panel (terminals W)) :
    (glue W' φ hinv).Panel (terminals W') := by
  have each (t : Fin b) : ∃! v, terminals W' v = some t := by
    obtain ⟨⟨i,v⟩,hv,hu⟩ := hp.each t
    obtain ⟨w, hw⟩ := ((h i).exists_iff t).mpr ⟨v,hv⟩
    refine ⟨⟨i,w⟩, hw, ?_⟩
    rintro ⟨j,y⟩ hy
    obtain ⟨x,hx⟩ := ((h j).exists_iff t).mp ⟨y,hy⟩
    have e : j = i := congrArg Sigma.fst (hu ⟨j,x⟩ hx)
    subst j
    congr 1
    exact (h i).unique (fun a b ha hb => by
      simpa using ((hu ⟨i,a⟩ ha).trans (hu ⟨i,b⟩ hb).symm)) y w hy hw
  refine ⟨(glue_preconn_iff ..).mpr ((glue_preconn_iff ..).mp hp.preconn),
    each, flip_term W' φ hinv, ?_⟩
  intro r hr u hu
  let x (t : Fin b) := u (r t,0)
  obtain ⟨hlocal, hwire⟩ := (flow_iff W' φ hinv r each hr u x).mp ⟨hu,rfl⟩
  choose v hadm hstub harea using fun i => (h i).pull (hlocal i)
  let u' (d : Dart (Σ i, (W i).V)) := v d.1.1 (d.1.2,d.2)
  have same (s : Σ i, Fin (k i)) : u' (embedStub W s) = u (embedStub W' s) := hstub s.1 s.2
  obtain ⟨hu', hx⟩ := (flow_iff W φ hinv hp.root hp.each hp.terminal_root u' x).mpr
    ⟨hadm, by simpa only [same] using hwire⟩
  calc
    totalArea u = totalArea u' := by
      let := Fintype.ofFinite I
      rw [totalArea_sigma, totalArea_sigma]
      exact Finset.sum_congr rfl (fun i _ => (harea i).symm)
    _ = _ := by
      rw [hp.disk u' hu', List.map_ofFn, List.map_ofFn, Function.comp_def, hx]
      rfl
end Window
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarProject ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {flavor : Flavor} [Working flavor]
variable {b : ℕ} {D : Type}
namespace Knit
public def mass (L : Knit b D) (base : ℕ) (m : Multiset L.R) : ℕ :=
  (m.map fun r => base ^ L.heat r).sum
public structure Proj (U L : Knit b D) where
  forget : U.R → L.R
  terminal (r : U.R) : L.terminal (forget r) = U.terminal r
  bit (r : U.R) : L.bit (forget r) = U.bit r
  charge (r : U.R) : L.charge (forget r) = U.charge r
  heat (r : U.R) : L.heat (forget r) = U.heat r
  compatible {r s : U.R} {i j : Port}
    (h : U.sock r i = (U.sock s j).swap) :
    L.sock (forget r) i = (L.sock (forget s) j).swap
namespace Proj
variable {U L : Knit b D} {V : Type} (p : U.Proj L)
theorem matches_of {G : Map V} {f : V → U.R} (h : G.Match (onPorts U.sock f)) :
    G.Match (onPorts L.sock (fun v => p.forget (f v))) :=
  fun d => p.compatible (h d)
variable {x : Fin b → Bool}
theorem bal_of {m : Multiset U.R} (h : Bal U.sock m) :
    Bal L.sock (m.map p.forget) := by
  obtain ⟨W, _, f, rfl⟩ := Multiset.exists_tab m
  obtain ⟨_, hG⟩ := bal_tab.mp h
  rw [Multiset.map_tab, bal_tab]
  exact ⟨_, p.matches_of hG⟩
@[simp] theorem cost_map (m : Multiset U.R) :
    L.cost (m.map p.forget) = U.cost m := by
  simp [cost, p.charge]
@[simp] theorem mass_map (base : ℕ) (m : Multiset U.R) :
    L.mass base (m.map p.forget) = U.mass base m := by
  simp [mass, p.heat]
@[simp] theorem roots_map (m : Multiset U.R) :
    L.roots (m.map p.forget) = U.roots m := by
  simp [roots, p.terminal]
@[simp] theorem exposes_map (m : Multiset U.R) :
    L.Exposes x (m.map p.forget) ↔ U.Exposes x m := by
  simp [Exposes, p.terminal, p.bit]
theorem valid_iff {m : Multiset U.R} :
    U.Valid x m ↔ Bal U.sock m ∧ L.Valid x (m.map p.forget) := by
  constructor
  · rintro ⟨h, hr, he⟩
    exact ⟨h, p.bal_of h, by simpa, by simpa⟩
  · rintro ⟨h, -, hr, he⟩
    exact ⟨h, by simpa using hr, by simpa using he⟩
public def cfg (c : U.Cfg x) : L.Cfg x :=
  ⟨c.rows.map p.forget, (p.valid_iff.mp c.valid).2⟩
@[simp] theorem rows_cfg (c : U.Cfg x) : (p.cfg c).rows = c.rows.map p.forget := rfl
theorem equiv_fiber [Finite V] (c : L.Cfg x) {f : V → L.R} (hf : Multiset.tab f = c.rows)
    {G : Map V} (hm : G.Match (onPorts L.sock f)) :
    ∃ e : {g : V → U.R // (∀ v, p.forget (g v) = f v) ∧ G.Match (onPorts U.sock g)} ≃
           {u : U.Cfg x // p.cfg u = c},
       ∀ g, (e g).1.rows = Multiset.tab g.1 := by
  have hv (g : V → U.R) (hg : ∀ v, p.forget (g v) = f v) :
      U.Valid x (Multiset.tab g) ↔ G.Match (onPorts U.sock g) := by
    rw [p.valid_iff, Multiset.map_tab, funext hg, hf,
      and_iff_left c.valid, bal_tab]
    refine ⟨?_, fun h => ⟨G,h⟩⟩
    rintro ⟨H,h⟩
    have hp := p.matches_of h
    rw [funext hg] at hp
    rwa [hm.unique hp (c.valid.sock_inj hf)]
  refine ⟨Equiv.ofBijective (fun g => ⟨⟨_, (hv _ g.2.1).mpr g.2.2⟩, ?_⟩) ?_, fun _ => rfl⟩
  · rename_i g
    apply Cfg.ext
    change (Multiset.tab _).map _ = _
    rw [Multiset.map_tab, funext g.2.1, hf]
  · constructor
    · intro g g' h
      apply Subtype.ext
      apply Multiset.tab_ext (c.valid.inj hf) g.2.1 g'.2.1
      exact congrArg (fun u => (Subtype.val u).rows) h
    · rintro ⟨u,hu⟩
      have : u.rows.map p.forget = Multiset.tab f :=
        (congrArg Cfg.rows hu).trans hf.symm
      obtain ⟨g,hg,hf'⟩ := Multiset.exists_tab_of_map_eq this
      exact ⟨⟨g,hf',(hv _ hf').mp (hg.symm ▸ u.valid)⟩, Subtype.ext (Cfg.ext _ hg)⟩
theorem bijective_cfg
    (h : ∀ (W : Type) [Finite W] (G : Map W) (f : W → L.R),
      L.Valid x (Multiset.tab f) → G.Match (onPorts L.sock f) →
      ∃! g, (∀ v, p.forget (g v) = f v) ∧ G.Match (onPorts U.sock g)) :
    Function.Bijective (p.cfg (x := x)) := by
  have unique (c : L.Cfg x) : ∃! u, p.cfg u = c := by
    obtain ⟨W, _, f, hf⟩ := Multiset.exists_tab c.rows
    obtain ⟨G,hm⟩ := c.valid.exists_match hf
    obtain ⟨e,_⟩ := p.equiv_fiber c hf hm
    obtain ⟨g,hg,huniq⟩ := h W G f (hf.symm ▸ c.valid) hm
    refine ⟨(e ⟨g,hg⟩).1, (e ⟨g,hg⟩).2, fun u hu => ?_⟩
    obtain ⟨g',hg'⟩ := e.surjective ⟨u,hu⟩
    exact congrArg Subtype.val (hg'.symm.trans (congrArg e (Subtype.ext (huniq _ g'.2))))
  exact ⟨fun _ _ hh => (unique _).unique hh rfl, fun c => (unique c).exists⟩
end Proj
end Knit
namespace Kit
public structure Refines (U L : Kit b D) extends U.toKnit.Proj L.toKnit where
  wt (r : U.R) : L.wt (forget r) = U.wt r
  bijective (x : Fin b → Bool) : Function.Bijective (toProj.cfg (x := x))
namespace Refines
@[simp] theorem weight_map {U L : Kit b D} (p : U.Refines L) (m : Multiset U.R) :
    L.weight (m.map p.forget) = U.weight m := by
  simp [weight, p.wt]
variable {I : Type} [Fintype I] {b : I → ℕ} {U L : ∀ i, Kit (b i) D}
theorem value (p : ∀ i, (U i).Refines (L i)) (C : CostGate D)
    (x : ∀ i, Fin (b i) → Bool) (j : ℤ) :
    bundleValue U C x j = bundleValue L C x j := by
  classical
  unfold bundleValue
  refine Fintype.sum_equiv (Equiv.piCongrRight fun i =>
    Equiv.ofBijective _ ((p i).bijective (x i))) _ _ (fun c => ?_)
  simp
end Refines
end Kit
private theorem code_one {X K : Type} [Finite X] (f : X → K) :
    ∃ enc : K → ℕ, Set.InjOn enc (Set.range f) ∧ (∀ x, enc (f x) < Nat.card X) := by
  classical
  refine ⟨fun k => if h : ∃ x, f x = k then Finite.equivFin X h.choose else 0,
    ?_, ?_⟩
  · intro k hk k' hk'
    change ∃ x, f x = _ at hk hk'
    simp only [dif_pos hk, dif_pos hk']
    intro he
    have : hk.choose = hk'.choose := (Finite.equivFin X).injective (Fin.ext he)
    exact hk.choose_spec.symm.trans ((congrArg f this).trans hk'.choose_spec)
  · intro x
    dsimp only
    rw [dif_pos (show ∃ x', f x' = f x from ⟨_,rfl⟩)]
    exact Fin.isLt _
private theorem code_two {X Y K : Type} [Finite X] [Finite Y] (f : X → K) (g : Y → K) :
    ∃ enc : K → ℕ, Set.InjOn enc (Set.range f) ∧
      (∀ x, enc (f x) < Nat.card X + Nat.card Y) ∧
      (∀ y, enc (g y) < Nat.card Y) := by
  classical
  obtain ⟨a, ha, hA⟩ := code_one f
  obtain ⟨e, he, hE⟩ := code_one g
  have hE' (k) (hk : k ∈ Set.range g) : e k < Nat.card Y := by
    obtain ⟨_, rfl⟩ := hk
    exact hE _
  refine ⟨fun k => if k ∈ Set.range g then e k else a k + Nat.card Y, ?_, ?_, ?_⟩
  · intro k hk k' hk'
    dsimp only
    split_ifs with h h' h'
    · exact he h h'
    · have := hE' _ h
      omega
    · have := hE' _ h'
      omega
    · exact fun hy => ha hk hk' (Nat.add_right_cancel hy)
  · intro x
    dsimp only
    split_ifs with h
    · exact (hE' _ h).trans_le (Nat.le_add_left ..)
    · gcongr
      exact hA _
  · simp [hE]
public def SameMatches {X K K' : Type} (s : X → Port → Socket K)
    (t : X → Port → Socket K') : Prop :=
  ∀ {x i y j}, s x i = (s y j).swap ↔ t x i = (t y j).swap
theorem Socket.recode {X K : Type} [Finite X] (s : X → Port → Socket K) (P : X → Prop) :
    ∃ t : X → Port → Socket ℕ, SameMatches s t ∧
      (∀ x i, max (t x i).1 (t x i).2 < Nat.card X * 16) ∧
      (∀ x, P x → ∀ i, max (t x i).1 (t x i).2 < Nat.card {x // P x} * 8) := by
  let f (z : X × Port × Bool) :=
    if z.2.2 then (s z.1 z.2.1).1 else (s z.1 z.2.1).2
  obtain ⟨enc, hi, ha, he⟩ := code_two f (fun z : Subtype P × Port × Bool => f (z.1,z.2))
  simp only [Nat.card_prod, Nat.card_fin, show Nat.card Bool = 2 by simp] at ha he
  refine ⟨fun x i => (enc (s x i).1, enc (s x i).2), ?_, ?_, ?_⟩
  · intro x i y j
    constructor
    · intro h
      dsimp only
      rw [h]
      rfl
    · intro h
      apply Prod.ext
      · exact hi ⟨(x,i,true), rfl⟩ ⟨(y,j,false), rfl⟩ (congrArg Prod.fst h)
      · exact hi ⟨(x,i,false), rfl⟩ ⟨(y,j,true), rfl⟩ (congrArg Prod.snd h)
  · intro x i
    have h : Nat.card (Subtype P) ≤ Nat.card X := Nat.card_le_card_of_injective _ Subtype.val_injective
    exact (max_lt (ha (x,i,true)) (ha (x,i,false))).trans_le (by omega)
  · intro x hx i
    exact max_lt (he (⟨x,hx⟩,i,true)) (he (⟨x,hx⟩,i,false))
theorem SameMatches.match_iff {X K K' V : Type} {s : X → Port → Socket K}
    {t : X → Port → Socket K'} (h : SameMatches s t)
    {G : Map V} {f : V → X} :
    G.Match (onPorts s f) ↔ G.Match (onPorts t f) :=
  ⟨fun hf d => h.mp (hf d), fun hf d => h.mpr (hf d)⟩
namespace Kit
public def trim (U : Kit b D) : Kit b D := by
  let key (z : U.R × Port × Bool) :=
    if z.2.2 then (U.sock z.1 z.2.1).1 else (U.sock z.1 z.2.1).2
  let snd (p : Socket (Set.range key)) : Socket U.K := (p.1,p.2)
  refine { U with
    K := Set.range key
    sock := fun r i => (⟨_,⟨(r,i,true), rfl⟩⟩, ⟨_,⟨(r,i,false), rfl⟩⟩)
    sound := ?_
  }
  intro V _ hne G f hm hr
  have hm' : G.Match (onPorts U.sock f) := fun d => congrArg snd (hm d)
  obtain ⟨hi,hp⟩ := U.sound hne G f hm' hr
  exact ⟨fun _ _ h => hi (congrArg snd h), hp⟩
public instance (U : Kit b D) : Finite U.trim.K := Set.finite_range _
theorem card_trim_key (U : Kit b D) : Nat.card U.trim.K ≤ Nat.card U.R * 8 := by
  change Nat.card (Set.range _) ≤ _
  exact (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans
    (by simp [Nat.card_prod, Port])
theorem same_trim (U : Kit b D) : SameMatches U.sock U.trim.sock := by
  intro _ _ _ _
  simp [trim, Prod.ext_iff, Subtype.ext_iff]
public def trimRefines (U : Kit b D) : U.trim.Refines U where
  forget := id
  terminal _ := rfl
  bit _ := rfl
  charge _ := rfl
  heat _ := rfl
  compatible := fun h => U.same_trim.mpr h
  wt _ := rfl
  bijective _ := by
    apply Knit.Proj.bijective_cfg
    intro W _ G f _ hm
    refine ⟨f, ⟨(fun _ => rfl), (SameMatches.match_iff U.same_trim).mp hm⟩, fun g hg => ?_⟩
    exact funext hg.1
end Kit
public def Socket.pair {K L : Type} (s : Socket K) (t : Socket L) : Socket (K × L) :=
  ((s.1, t.1), (s.2, t.2))
theorem Socket.pair_swap {K L : Type} {a c : Socket K} {b d : Socket L} :
    pair a b = (pair c d).swap ↔ a = c.swap ∧ b = d.swap := by
  simp [pair, Prod.ext_iff]
  tauto
public structure Deck (b : ℕ) (D : Type) extends Knit b D where
  rule : R → LocalRule
  cheap (r : R) (s : (rule r).state) : |(rule r).wt s| ≤ 1
namespace Deck
variable (L : Deck b D)
public def full : Kit b D where
  R := (r : L.R) × (L.rule r).state
  terminal w := L.terminal w.1
  bit w := L.bit w.1
  K := L.K × ℕ
  sock w i := Socket.pair (L.sock w.1 i) ((L.rule w.1).msg w.2 i)
  pos := L.pos
  sound := by
    intro V _ hne G f hm hr
    let g (v : V) := (f v).1
    have hm' : G.Match (onPorts L.sock g) := fun d => (Socket.pair_swap.mp (hm d)).1
    obtain ⟨hi,hp⟩ := L.sound hne G g hm' (by simpa [g] using hr)
    refine ⟨?_, hp⟩
    intro d e h
    exact hi (congrArg (fun p => (p.1.1,p.2.1)) h)
  charge w := L.charge w.1
  heat w := L.heat w.1
  wt w := (L.rule w.1).wt w.2
  cheap w := L.cheap _ _
public def proj : L.full.toKnit.Proj L.toKnit where
  forget w := w.1
  terminal _ := rfl
  bit _ := rfl
  charge _ := rfl
  heat _ := rfl
  compatible h := (Socket.pair_swap.mp h).1
variable {V : Type}
theorem match_full {G : Map V} {f : V → L.full.R} :
    G.Match (onPorts L.full.sock f) ↔
      G.Match (onPorts L.sock fun v => (f v).1) ∧
      G.Match (LocalRule.messages (fun v => L.rule (f v).1) fun v => (f v).2) := by
  unfold Map.Match
  rw [← forall_and]
  exact forall_congr' fun d => Socket.pair_swap
variable {x : Fin b → Bool}
public def weight (c : L.Cfg x) : ℤ :=
  ∑ᶠ u : {u // L.proj.cfg u = c}, L.full.weight u.1.rows
theorem lift_weight {c : L.Cfg x} (h : L.weight c ≠ 0) :
    ∃ u, L.proj.cfg u = c := by
  classical
  by_contra! hnone
  have hempty : IsEmpty {u // L.proj.cfg u = c} :=
    ⟨fun u => hnone u.1 u.2⟩
  exact h (by simp [weight, finsum_eq_sum_of_fintype])
private theorem sigma_decompose {X : Type} {Y : X → Type}
    (g : V → Sigma Y) {f : V → X} (hf : ∀ v, (g v).1 = f v) :
    ∃ s : ∀ v, Y (f v), g = fun v => ⟨_, s v⟩ := by
  rw [← funext hf]
  exact ⟨fun v => (g v).2, rfl⟩
open Classical in
theorem weight_eq [Finite V] (c : L.Cfg x) {f : V → L.R}
    (hf : Multiset.tab f = c.rows) {G : Map V} (hm : G.Match (onPorts L.sock f)) :
    L.weight c =
      ∑ᶠ s : (v : V) → (L.rule (f v)).state,
        if G.Match (LocalRule.messages (fun v => L.rule (f v)) s) then
          ∏ᶠ v, (L.rule (f v)).wt (s v)
        else 0 := by
  obtain ⟨e,he⟩ := L.proj.equiv_fiber c hf hm
  let S := {s : (v : V) → (L.rule (f v)).state //
    G.Match (LocalRule.messages (fun v => L.rule (f v)) s)}
  let A := {g : V → L.full.R // (∀ v, L.proj.forget (g v) = f v) ∧
    G.Match (onPorts L.full.sock g)}
  let lift (s : S) : A :=
    ⟨(fun v => ⟨f v,s.1 v⟩), (fun _ => rfl), L.match_full.mpr ⟨hm,s.2⟩⟩
  have hlift : Function.Bijective lift := by
    constructor
    · intro s t h
      ext v
      exact eq_of_heq (Sigma.mk.inj (congrFun (congrArg Subtype.val h) v)).2
    · rintro ⟨g,hg,h⟩
      obtain ⟨s,rfl⟩ := sigma_decompose g hg
      exact ⟨⟨s,(L.match_full.mp h).2⟩,rfl⟩
  let := Fintype.ofFinite V
  let := Fintype.ofFinite ((v : V) → (L.rule (f v)).state)
  rw [weight, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← Finset.sum_filter]
  rw [Finset.sum_subtype (p := fun s => G.Match (LocalRule.messages (fun v => L.rule (f v)) s))
      _ (by simp)]
  symm
  refine Fintype.sum_equiv ((Equiv.ofBijective _ hlift).trans e) _ _ (fun s => ?_)
  change ∏ᶠ v, _ = L.full.weight (e (lift s)).1.rows
  rw [he, Kit.weight, Multiset.map_tab, Multiset.prod_tab, finprod_eq_prod_of_fintype]
  rfl
end Deck
open Classical
variable {I : Type} [Fintype I]
variable {X Y : I → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
theorem Grammar.sum_pi_fiber {R : Type*} [AddCommMonoid R]
    (π : ∀ i, Y i → X i) (g : (∀ i, Y i) → R) :
    ∑ y, g y = ∑ x : ∀ i, X i, ∑ y : ∀ i, {y // π i y = x i}, g (fun i => (y i).1) := by
  let rearr : ((x : ∀ i, X i) × (∀ i, {y // π i y = x i})) ≃
              (∀ i, (x : X i) × {y // π i y = x}) := {
    toFun p i := ⟨p.1 i, p.2 i⟩
    invFun q := ⟨fun i => (q i).1, fun i => (q i).2⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }
  let e := rearr.trans (Equiv.piCongrRight fun i => Equiv.sigmaFiberEquiv (π i))
  rw [← e.sum_comp, Fintype.sum_sigma]
  rfl
public def CostGate.coeff (C : CostGate D) (j : ℤ) (q : D → ℤ) : ℝ :=
  if C.Accept j q then cash (C.exponent j q) else 0
theorem Deck.bundle_eq {b : I → ℕ} (L : ∀ i, Deck (b i) D) (C : CostGate D)
    (x : ∀ i, Fin (b i) → Bool) (j : ℤ) :
    bundleValue (fun i => (L i).full) C x j =
      ∑ c : ∀ i, (L i).Cfg (x i),
        C.coeff j (∑ i, (L i).cost (c i).rows) * ((∏ i, (L i).weight (c i) : ℤ) : ℝ) := by
  unfold bundleValue
  rw [Grammar.sum_pi_fiber (π := fun i => (L i).proj.cfg)]
  apply Finset.sum_congr rfl
  intro c _
  simp_rw [Deck.weight, finsum_eq_sum_of_fintype]
  rw [Fintype.prod_sum, Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  have hc (i : I) : (L i).cost (c i).rows = (L i).full.cost (u i).1.rows := by
    simpa using (congrArg (fun c => (L i).cost c.rows) (u i).2.symm)
  simp only [hc, CostGate.coeff, ite_mul, zero_mul]
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarSpec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {flavor : Flavor} [Working flavor]
public structure Slab (b : ℕ) where
  V : Type
  [finite : Finite V]
  G : Map V
  terminal : V → Option (Fin b)
  panel : G.Panel terminal
  rule : V → LocalRule
  bit : (v : V) → (rule v).state → Bool
public noncomputable instance _inst_2243_finite_1 : ∀ {b : ℕ} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Slab b), Finite.{1} self.V := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Slab.finite
namespace Slab
variable {b : ℕ} (s : Slab b)
public structure Small (n w : ℕ) : Prop where
  size : Nat.card s.V ≤ n
  small (v : s.V) : (s.rule v).Small w
theorem Small.mono {s : Slab b} {n w n' w' : ℕ} (h : s.Small n w)
    (hn : n ≤ n') (hw : w ≤ w') : s.Small n' w' :=
  ⟨h.size.trans hn, fun v => (h.small v).mono hw⟩
open Classical in
public def value (x : Fin b → Bool) : ℤ :=
  ∑ᶠ u : ∀ v, (s.rule v).state,
    if s.G.Match (LocalRule.messages s.rule u) ∧
        (∀ v i, s.terminal v = some i → s.bit v (u v) = x i)
    then ∏ᶠ v, (s.rule v).wt (u v)
    else 0
end Slab
namespace Grammar
public structure Tiny {b : ℕ} {D : Type} (L : Kit b D) (width height : ℕ) : Prop where
  records : Nat.card L.R ≤ 2^width
  finiteKey : Finite L.K
  alphabet : Nat.card L.K ≤ 2^width
  charge (r : L.R) (d : D) : |L.charge r d| ≤ 2^height
public structure Compression (s : Scale) (z t : ℕ) {A : Type} {b : A → ℕ}
    (S : ∀ a, Slab (b a)) where
  D : Type
  [finite : Finite D]
  dim : Nat.card D ≤ s.B 1
  costGate : CostGate D
  slope (d : D) : |costGate.slope d| ≤ 1
  limit (d : D) : |costGate.limit d| ≤ s.D
  kit (a : A) : Kit (b a) D
  tiny (a : A) : Tiny (kit a) (s.B (t+100)) (s.B 1)
  near {I : Type} [Fintype I] (a : I → A)
      (h : ∑ i, b (a i) ≤ s.N * s.B z)
      (x : ∀ i, Fin (b (a i)) → Bool) (j : ℤ) (hj : j ≤ 0) :
      Near (err (s.N * s.B z * s.B 1))
        (cash j * ((∏ i, (S (a i)).value (x i) : ℤ) : ℝ))
        (bundleValue (fun i => kit (a i)) costGate x j)
  bounds {I : Type} [Fintype I] (a : I → A)
      (h : ∑ i, b (a i) ≤ s.N * s.B z)
      (x : ∀ i, Fin (b (a i)) → Bool) (j : ℤ) (hj : j ≤ 0)
      (c : ∀ i, (kit (a i)).Cfg (x i)) :
      let cost := ∑ i, (kit (a i)).cost (c i).rows
      costGate.Accept j cost →
        (∑ i, (c i).rows.card ≤ s.N * s.B z * s.B 1) ∧
        -(s.D:ℤ) ≤ costGate.exponent j cost ∧ costGate.exponent j cost ≤ 0
public noncomputable instance _inst_2243_finite_2 : ∀ {flavor : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Flavor} [inst : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Working flavor] {s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale} {z t : ℕ} {A : Type} {b : A → ℕ} {S : (a : A) → OAI.NumberTheory.Transcendence.Tensor.Diagonal.Slab (b a)} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Compression s z t S), Finite.{1} self.D := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Compression.finite
end Grammar
public def HasCompression : Prop :=
  ∀ p z t : ℕ, 100 ≤ t →
    ∃ T : ℕ, ∀ (s : Scale), T ≤ s.T →
      ∀ {A : Type} {b : A → ℕ} (S : ∀ a, Slab (b a))
        (_ : ∀ a, 0 < b a)
        (_ : ∀ a, (S a).Small (s.B p) (s.B t)),
      Nonempty (Grammar.Compression s z t S)
public def PatchImpliesCompression : Prop := PatchRule → HasCompression
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchNetwork ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
public structure Network (V : Type) where
  graph : Map V
  rule : V → LocalRule
public abbrev Signal := ℕ × ℕ
namespace Network
variable {V W : Type}
public abbrev States (A : Network V) := ∀ v, (A.rule v).state
public abbrev msg (A : Network V) : A.States → Dart V → Signal := LocalRule.messages A.rule
public def weight (A : Network V) (s : A.States) : ℤ := ∏ᶠ v, (A.rule v).wt (s v)
public structure Legal (A : Network V) (l : List (Dart V)) (s : A.States)
    (x : List Signal) : Prop where
  flip (d) (hd : d ∉ l) : A.msg s (A.graph.flip d) = (A.msg s d).swap
  boundary : l.map (A.msg s) = x
open Classical in
public def eval (A : Network V) (l : List (Dart V)) (x : List Signal) : ℤ :=
  ∑ᶠ s, if A.Legal l s x then A.weight s else 0
public structure Good (A : Network V) (l : List (Dart V)) : Prop where
  nodup : l.Nodup
  stub (d) (hd : d ∈ l) : A.graph.flip d = d
  disk : A.graph.Disk l
  preconn : A.graph.Preconn
public abbrev left : Dart V → Dart (V ⊕ W) := onDart Sum.inl
public abbrev right : Dart W → Dart (V ⊕ W) := onDart Sum.inr
theorem left_inj : Function.Injective (left (V := V) (W := W)) := by
  rintro ⟨_, _⟩ ⟨_, _⟩
  simp [left, onDart]
theorem right_inj : Function.Injective (right (V := V) (W := W)) := by
  rintro ⟨_, _⟩ ⟨_, _⟩
  simp [right, onDart]
public structure Joint (A : Network V) (B : Network W) (l : List (Dart V))
    (p : Dart V) (r : List (Dart V)) (q : Dart W) (t : List (Dart W)) : Prop where
  first : A.Good (l ++ p::r)
  second : B.Good (q::t)
namespace Joint
open Classical
variable {A : Network V} {B : Network W} {l r : List (Dart V)} {p : Dart V}
  {q : Dart W} {t : List (Dart W)} (J : Joint A B l p r q t)
public def legs (_ : Joint A B l p r q t) : List (Dart (V ⊕ W)) :=
  l.map left ++ t.map right ++ r.map left
public def swap (_ : Joint A B l p r q t) : Dart (V ⊕ W) → Dart (V ⊕ W)
  | (.inl v, i) => if (v,i) = p then right q else left (A.graph.flip (v,i))
  | (.inr w, i) => if (w,i) = q then left p else right (B.graph.flip (w,i))
theorem swap_left (d : Dart V) :
    J.swap (left d) = if d = p then right q else left (A.graph.flip d) := rfl
theorem swap_right (d : Dart W) :
    J.swap (right d) = if d = q then left p else right (B.graph.flip d) := rfl
theorem darts {P : Dart (V ⊕ W) → Prop}
    (h₁ : ∀ d, P (left d)) (h₂ : ∀ d, P (right d)) : ∀ d, P d
  | (.inl v,i) => h₁ (v,i)
  | (.inr w,i) => h₂ (w,i)
public def graft : Network (V ⊕ W) where
  rule := Sum.elim A.rule B.rule
  graph := ⟨J.swap, by
    apply darts
    · intro d
      by_cases h : d = p
      · simp [h, swap_left, swap_right]
      have h' : A.graph.flip d ≠ p := by
        rw [← J.first.stub p (by simp)]
        exact fun e => h (A.graph.involutive.injective e)
      simp [swap_left, h, h']
    · intro d
      by_cases h : d = q
      · simp [h, swap_right, swap_left]
      have h' : B.graph.flip d ≠ q := by
        rw [← J.second.stub q (by simp)]
        exact fun e => h (B.graph.involutive.injective e)
      simp [swap_right, h, h']⟩
theorem flip_left (d : Dart V) :
    J.graft.graph.flip (left d) = if d = p then right q else left (A.graph.flip d) := rfl
theorem flip_right (d : Dart W) :
    J.graft.graph.flip (right d) = if d = q then left p else right (B.graph.flip d) := rfl
theorem left_mem (d : Dart V) :
    left d ∈ J.legs ↔ d ∈ l ++ p::r ∧ d ≠ p := by
  have ne (e : Dart W) : right e ≠ left d := by simp [right,left,onDart]
  by_cases h : d = p
  · subst d
    obtain ⟨-, hr, hlr⟩ := List.nodup_append.mp J.first.nodup
    have hl : p ∉ l := fun he => hlr p he p List.mem_cons_self rfl
    simp [legs, left_inj.eq_iff, ne, hl, (List.nodup_cons.mp hr).1]
  simp [legs, left_inj.eq_iff, ne, h]
theorem right_mem (d : Dart W) :
    right d ∈ J.legs ↔ d ∈ q::t ∧ d ≠ q := by
  have ne (e : Dart V) : left e ≠ right d := by simp [right,left,onDart]
  by_cases h : d = q
  · subst d
    simp [legs, right_inj.eq_iff, ne, (List.nodup_cons.mp J.second.nodup).1]
  simp [legs, right_inj.eq_iff, ne, h]
theorem matches_iff {α : Type} (m : Dart (V ⊕ W) → α) {op : α → α}
    (hi : Function.Involutive op) :
    (∀ d, d ∉ J.legs → m (J.graft.graph.flip d) = op (m d)) ↔
      (∀ d, d ∉ l ++ p::r → m (left (A.graph.flip d)) = op (m (left d))) ∧
      (∀ d, d ∉ q::t → m (right (B.graph.flip d)) = op (m (right d))) ∧
      m (left p) = op (m (right q)) := by
  constructor
  · intro h
    refine ⟨fun d hd => ?_, fun d hd => ?_, ?_⟩
    · have ne : d ≠ p := by rintro rfl; simp at hd
      simpa [J.flip_left, ne] using h (left d) (fun he => hd ((J.left_mem _).mp he).1)
    · have ne : d ≠ q := by rintro rfl; simp at hd
      simpa [J.flip_right, ne] using h (right d) (fun he => hd ((J.right_mem _).mp he).1)
    · simpa [J.flip_right] using h (right q) (by simp [J.right_mem])
  · rintro ⟨hL,hR,h⟩
    apply darts
    · intro d hd
      rw [J.flip_left]
      split
      · subst d; rw [h, hi]
      · rename_i ne
        exact hL d (fun he => hd ((J.left_mem _).mpr ⟨he,ne⟩))
    · intro d hd
      rw [J.flip_right]
      split
      · subst d; exact h
      · rename_i ne
        exact hR d (fun he => hd ((J.right_mem _).mpr ⟨he,ne⟩))
theorem preconn : J.graft.graph.Preconn := by
  have h (x : V ⊕ W) : J.graft.graph.Reach (.inl p.1) x := by
    cases x with
    | inl v =>
      apply (J.first.preconn p.1 v).map
      intro d
      by_cases hd : d = p
      · subst d; rw [J.first.stub p (by simp)]; exact .refl _
      simpa only [J.flip_left, if_neg hd] using J.graft.graph.reach_flip (left d)
    | inr w =>
      have hp := J.graft.graph.reach_flip (left p)
      rw [J.flip_left, if_pos rfl] at hp
      refine hp.trans ((J.second.preconn q.1 w).map Sum.inr fun d => ?_)
      by_cases hd : d = q
      · subst d; rw [J.second.stub q (by simp)]; exact .refl _
      simpa only [J.flip_right, if_neg hd] using J.graft.graph.reach_flip (right d)
  exact fun x y => (h x).symm.trans (h y)
private theorem area_subst (a b c : List Map.Plane) {x y : Map.Plane} (hx : x = -y)
    (hc : (y::c).sum = 0) :
    Map.area (a ++ x::b) + Map.area (y::c) = Map.area (a ++ c ++ b) := by
  rw [List.sum_cons] at hc
  have e : c.sum = x := hx.symm ▸ eq_neg_of_add_eq_zero_right hc
  rw [Map.area_cons_closed _ _ hc, Map.area_append, Map.area_cons, List.append_assoc,
    Map.area_append, Map.area_append, List.sum_cons, List.sum_append, e]
  ac_rfl
theorem disk [Finite V] [Finite W] : J.graft.graph.Disk J.legs := by
  intro u hu
  obtain ⟨hL,hR,h⟩ := (J.matches_iff u neg_neg).mp hu.neg
  have hL' : A.graph.Flow (l ++ p::r) (u ∘ left) := ⟨fun v => hu.sum (.inl v), hL⟩
  have hR' : B.graph.Flow (q::t) (u ∘ right) := ⟨fun w => hu.sum (.inr w), hR⟩
  have eq : Map.totalArea u = Map.totalArea (u ∘ left) + Map.totalArea (u ∘ right) := by
    let := Fintype.ofFinite V
    let := Fintype.ofFinite W
    rw [Map.totalArea_eq, Map.totalArea_eq, Map.totalArea_eq, Fintype.sum_sum_type]
    rfl
  rw [eq, J.first.disk _ hL', J.second.disk _ hR']
  simp only [List.map_append, List.map_cons, List.map_map, legs]
  exact area_subst _ _ _ h <| hR'.boundary_sum J.second.nodup J.second.stub
theorem good [Finite V] [Finite W] : J.graft.Good J.legs where
  stub := by
    apply darts
    · intro d hd
      obtain ⟨h,ne⟩ := (J.left_mem d).mp hd
      rw [J.flip_left, if_neg ne, J.first.stub d h]
    · intro d hd
      obtain ⟨h,ne⟩ := (J.right_mem d).mp hd
      rw [J.flip_right, if_neg ne, J.second.stub d h]
  disk := J.disk
  preconn := J.preconn
  nodup := by
    obtain ⟨hl,hr,hd⟩ := List.nodup_append.mp J.first.nodup
    simp only [legs, List.nodup_append, List.mem_append, List.mem_map]
    refine ⟨⟨hl.map left_inj, (List.nodup_cons.mp J.second.nodup).2.map right_inj, ?_⟩,
      (List.nodup_cons.mp hr).2.map left_inj, ?_⟩
    · rintro _ ⟨_,_,rfl⟩ _ ⟨_,_,rfl⟩; simp [left,right,onDart]
    · rintro _ (⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩) _ ⟨b,hb,rfl⟩
      · exact fun e => hd a ha b (by simp [hb]) (left_inj e)
      · simp [left,right,onDart]
theorem small {w : ℕ} (ha : ∀ v, (A.rule v).Small w) (hb : ∀ v, (B.rule v).Small w) :
    ∀ v, (J.graft.rule v).Small w
  | .inl v => ha v
  | .inr v => hb v
public def split : J.graft.States ≃ A.States × B.States :=
  Equiv.sumPiEquivProdPi _
theorem msg_left (s) : J.graft.msg s ∘ left = A.msg (J.split s).1 := rfl
theorem msg_right (s) : J.graft.msg s ∘ right = B.msg (J.split s).2 := rfl
theorem weight_eq [Finite V] [Finite W] (s) :
    J.graft.weight s = A.weight (J.split s).1 * B.weight (J.split s).2 := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite W
  simp only [weight, finprod_eq_prod_of_fintype, Fintype.prod_sum_type]
  rfl
theorem legal_iff (s) {x y : List Signal} (hx : x.length = l.length)
    (hy : y.length = t.length) (z : List Signal) :
    J.graft.Legal J.legs s (x ++ y ++ z) ↔
      A.Legal (l ++ p::r) (J.split s).1
        (x ++ (B.msg (J.split s).2 q).swap :: z) ∧
      B.Legal (q::t) (J.split s).2 (B.msg (J.split s).2 q :: y) := by
  have m := J.matches_iff (J.graft.msg s) Prod.swap_swap
  constructor
  · rintro ⟨hf,hb⟩
    obtain ⟨hL,hR,h⟩ := m.mp hf
    simp only [legs, List.map_append, List.map_map, msg_left, msg_right] at hb
    obtain ⟨hxy,rfl⟩ := List.append_inj hb (by simp [hx,hy])
    obtain ⟨rfl,rfl⟩ := List.append_inj hxy (by simp [hx])
    refine ⟨⟨hL, ?_⟩, ⟨hR, rfl⟩⟩
    rw [List.map_append, List.map_cons,
      show A.msg (J.split s).1 p = (B.msg (J.split s).2 q).swap from h]
  · rintro ⟨⟨hL,hb⟩,⟨hR,hb'⟩⟩
    rw [List.map_append, List.map_cons] at hb
    obtain ⟨rfl,hpz⟩ := List.append_inj hb (by simp [hx])
    obtain ⟨h,rfl⟩ := List.cons.inj hpz
    obtain ⟨_,rfl⟩ := List.cons.inj hb'
    exact ⟨m.mpr ⟨hL,hR,h⟩, by simp [legs, msg_left, msg_right]⟩
theorem eval_graft [Finite V] [Finite W] {I : Type} [Fintype I]
    (label : I → Signal) (inj : Function.Injective label)
    (hb : ∀ s, B.msg s q ∈ Set.range label)
    {x y : List Signal} (hx : x.length = l.length) (hy : y.length = t.length)
    (z : List Signal) :
    J.graft.eval J.legs (x ++ y ++ z) =
      ∑ i, A.eval (l ++ p::r) (x ++ (label i).swap :: z) *
        B.eval (q::t) (label i :: y) := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite W
  let := Fintype.ofFinite A.States
  let := Fintype.ofFinite B.States
  let := Fintype.ofFinite J.graft.States
  simp only [eval, finsum_eq_sum_of_fintype, Fintype.sum_mul_sum]
  simp only [← Fintype.sum_prod_type']
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Fintype.sum_equiv J.split
  intro s
  obtain ⟨i,hi⟩ := hb (J.split s).2
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp only [hi, J.legal_iff s hx hy z, J.weight_eq]
    rw [ite_mul, zero_mul, mul_ite, mul_zero, ← ite_and]
  · intro j _ hj
    rw [if_neg (show ¬ B.Legal (q::t) (J.split s).2 (label j :: y) from ?_), mul_zero]
    intro h
    exact hj (inj ((List.cons.inj h.boundary).1.symm.trans hi.symm))
end Joint
variable (A : Network V)
public def rename (e : V ≃ W) : Network W :=
  ⟨A.graph.rename e, A.rule ∘ e.symm⟩
theorem good_rename (e : V ≃ W) {l} (h : A.Good l) :
    (A.rename e).Good (l.map (onDart e)) where
  nodup := h.nodup.map (e.prodCongr (Equiv.refl Port)).injective
  stub d hd := by
    obtain ⟨d,hmem,rfl⟩ := List.mem_map.mp hd
    exact (A.graph.rename_flip_apply e d).trans (congrArg _ (h.stub d hmem))
  disk := h.disk.rename e
  preconn := h.preconn.rename e
theorem eval_rename [Finite V] [Finite W] (e : V ≃ W) (l) (x) :
    (A.rename e).eval (l.map (onDart e)) x = A.eval l x := by
  classical
  let B := A.rename e
  let f : Dart V ≃ Dart W := e.prodCongr (Equiv.refl Port)
  let σ : A.States ≃ B.States := Equiv.piCongrLeft' _ e
  let := Fintype.ofFinite V
  let := Fintype.ofFinite W
  let := Fintype.ofFinite A.States
  let := Fintype.ofFinite B.States
  change B.eval (l.map f) x = _
  simp only [eval, finsum_eq_sum_of_fintype]
  symm
  apply Fintype.sum_equiv σ
  intro s
  have eq (d : Dart V) : B.msg (σ s) (f d) = A.msg s d := by
    change A.msg s (f.symm (f d)) = _
    rw [f.symm_apply_apply]
  have boundary : (l.map f).map (B.msg (σ s)) = l.map (A.msg s) := by
    rw [List.map_map, show B.msg (σ s) ∘ f = A.msg s from funext eq]
  have flip (d) : B.graph.flip (f d) = f (A.graph.flip d) := A.graph.rename_flip_apply e d
  apply if_congr
  · constructor
    · intro h
      refine ⟨fun d hd => ?_, boundary.trans h.boundary⟩
      obtain ⟨d,rfl⟩ := f.surjective d
      rw [flip, eq, eq]
      exact h.flip d fun h' => hd (List.mem_map_of_mem h')
    · intro h
      refine ⟨fun d hd => ?_, boundary.symm.trans h.boundary⟩
      simpa only [flip, eq] using h.flip (f d) (by simp [hd])
  · simp only [weight, finprod_eq_prod_of_fintype]
    exact (e.symm.prod_comp _).symm
  · rfl
theorem eval_ofFn {s : ℕ} (legs : Fin s → Dart V) (x) :
    A.eval (List.ofFn legs) (List.ofFn x) = A.graph.partition A.rule legs x := by
  classical
  apply finsum_congr
  intro u
  apply if_congr _ rfl rfl
  have eq : (List.ofFn legs).map (A.msg u) = List.ofFn x ↔ ∀ i, A.msg u (legs i) = x i := by
    rw [List.map_ofFn, List.ofFn_inj, funext_iff]
    rfl
  exact ⟨fun h => ⟨fun d hd => h.flip d (by simpa using hd), eq.mp h.boundary⟩,
    fun h => ⟨fun d hd => h.flip d (by simpa using hd), eq.mpr h.leg⟩⟩
theorem to_piece [Finite V] {s w : ℕ} {l} (h : A.Good l) (hl : l.length = s)
    (hw : ∀ v, (A.rule v).Small w) (hn : Nat.card V ≤ 3*s) (z : ℤ) :
    ∃ t : Piece s, t.e = z ∧ (∀ v, (t.rule v).Small w) ∧
      ∀ x, t.eval x = A.eval l (List.ofFn x) := by
  let e := Finite.equivFin V
  have h' := A.good_rename e h
  have hs : (l.map (onDart e)).length = s := by simpa using hl
  cases hs
  rw [← List.ofFn_get (l.map (onDart e))] at h'
  refine ⟨⟨_, hn, _, (A.rename e).rule, _, List.nodup_ofFn.mp h'.nodup,
    fun i => h'.stub _ (List.mem_ofFn.mpr ⟨i,rfl⟩), h'.preconn, h'.disk, z⟩,
    rfl, fun v => hw _, fun x => ?_⟩
  exact ((A.rename e).eval_ofFn _ _).symm.trans <| by rw [List.ofFn_get, A.eval_rename]
end Network
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorBlock ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Separator
open Function Finset
namespace Block
variable {M : ℕ} {V A : Type}
public def mask (e : Env (Fin M × A)) : Env A :=
  ⟨e.self.2, fun t => if (e.nbr t).1.1 = e.self.1 then
    ((e.nbr t).1.2, (e.nbr t).2) else (e.self.2, t)⟩
theorem masked (G : Map V) (p : V → Fin M) (L : V → A)
    (i : Fin M) (x : {v // p v = i}) :
    mask (G.env (fun v => (p v, L v)) x) =
      (G.induce (p · = i)).env (fun v => L v.val) x := by
  refine Env.ext rfl ?_
  funext t
  simp only [mask, Map.env_self, Map.env_nbr, x.property]
  split
  · next h => rw [G.induce_flip_of_pos (p · = i) (x, t) h]
  · next h => rw [G.induce_flip_of_neg (p · = i) (x, t) h]
variable {G : Map V} {n p : V → Fin M}
theorem fiberRoot (hn : Injective n) (hp : Led G n p)
    (i) (x : {v // p v = i}) :
    ∃! y : {v // p v = i}, decide (n y = p y) = true := by
  simp only [decide_eq_true_eq, show ∀ y : {v // p v = i}, p y = i from Subtype.property]
  obtain ⟨y, hy, hy'⟩ := hp.leader x
  exact ⟨⟨y, hy.trans x.property⟩, hy'.trans x.property,
    fun _ h => Subtype.ext (hn (h.trans (hy'.trans x.property).symm))⟩
section aggregate
variable {B : ℕ} (S : SumScheme M B)
public def Checks (G : Map V) (n p : V → Fin M) (w : V → ℕ)
    (a : V → S.alphabet) : Prop :=
  ∀ v, S.test (mask (G.env (fun v => (p v, a v)) v)) (decide (n v = p v)) (w v)
public def onFiber (G : Map V) (n p : V → Fin M) (w : V → ℕ)
    (i) (b : {v // p v = i} → S.alphabet) : Prop :=
  ∀ x, S.test ((G.induce (p · = i)).env b x) (decide (n x = p x)) (w x)
theorem checks_iff (G : Map V) (n p : V → Fin M) (w : V → ℕ) (a) :
    Checks S G n p w a ↔ ∀ i, onFiber S G n p w i (fun v => a v.val) := by
  simp_rw [onFiber, ← masked]
  exact ⟨fun h _ v => h v, fun h v => h (p v) ⟨v, rfl⟩⟩
variable [Fintype V]
theorem chk (hn : Injective n) (hp : Led G n p)
    (w : V → ℕ) (hw : ∀ v, w v ≤ B) :
    ∃! a, Checks S G n p w a := by
  have each (i) : ∃! b, onFiber S G n p w i b := by
    cases isEmpty_or_nonempty {v // p v = i} with
    | inl h => exact ⟨isEmptyElim, fun x => isEmptyElim x, fun _ _ => Subsingleton.elim ..⟩
    | inr h =>
      obtain ⟨x⟩ := h
      exact S.valid _ _
        (by simpa using Nat.card_le_card_of_injective (fun y : {v // p v = i} => n y) (hn.comp Subtype.val_injective))
        (fiberRoot hn hp i x) (hp.part i) _ (fun y => hw y)
  choose b hb uniq using each
  let a v := b (p v) ⟨v, rfl⟩
  simp_rw [checks_iff]
  refine ⟨a, fun i => ?_, fun a' h => funext fun v => congrFun (uniq _ _ (h (p v))) ⟨v, rfl⟩⟩
  have : (fun x => a x.val) = b i := by
    funext x
    rcases x with ⟨v, rfl⟩
    rfl
  rw [this]
  exact hb i
theorem total (hn : Injective n) (hp : Led G n p)
    (w : V → ℕ) {a} (ha : Checks S G n p w a) (v) :
    S.total (a v) = ∑ u, if p u = p v then w u else 0 := by
  let x : {u // p u = p v} := ⟨v, rfl⟩
  refine (S.sound _ _ (fiberRoot hn hp _ x) (fun y => w y)
    (fun y => a y) ((checks_iff ..).mp ha (p v)) x).trans ?_
  rw [← sum_filter]
  exact (sum_subtype _ (by simp) w).symm
end aggregate
public structure System (M B : ℕ) (A St : Type) where
  weight : Env (Fin M × A) → St → ℕ
  bound : ∀ e s, weight e s ≤ B
  check : Fin M → A → (St → ℕ) → Prop
variable {B : ℕ} {St : Type} (S : SumScheme M B) (R : System M B A St)
public def pay (G : Map V) (p : V → Fin M) (a : V → A) (s : St) (v : V) : ℕ :=
  R.weight (G.env (fun u => (p u, a u)) v) s
public def tot [Fintype V] (G : Map V) (p : V → Fin M) (a : V → A)
    (i : Fin M) (s : St) : ℕ :=
  ∑ v, if p v = i then pay R G p a s v else 0
public def Solution [Fintype V] (G : Map V) (p : V → Fin M) (h : Fin M → A) : Prop :=
  ∀ i, R.check i (h i) (tot R G p (h ∘ p) i)
public abbrev Label (A St : Type) := A × (St → S.alphabet)
public def Test (e : Env (Fin M × Fin M × Label S A St)) : Prop :=
  let head := e.map fun r => (r.2.1, r.2.2.1)
  (∀ t, (head.nbr t).1.1 = head.self.1 → head.self.2 = (head.nbr t).1.2) ∧
  (∀ s, S.test (mask (e.map fun r => (r.2.1, r.2.2.2 s)))
    (decide (e.self.1 = head.self.1)) (R.weight head s)) ∧
  R.check head.self.1 head.self.2 (fun s => S.total (e.self.2.2.2 s))
public def Valid (G : Map V) (n p : V → Fin M) (c : V → Label S A St) : Prop :=
  ∀ v, Test S R (G.env (fun u => (n u, p u, c u)) v)
variable {S R} {c : V → Label S A St}
theorem Valid.agree (hc : Valid S R G n p c) (hp : Led G n p)
    (x y : V) (eq : p x = p y) :
    (c x).1 = (c y).1 := by
  apply (hp.part (p y) ⟨x, eq⟩ ⟨y, rfl⟩).const (fun v => (c v).1)
  intro d
  by_cases e : p (G.flip (d.1.val, d.2)).1 = p y
  · rw [G.induce_flip_of_pos _ d e]
    exact (hc d.1).1 d.2 (e.trans d.1.property.symm)
  · rw [G.induce_flip_of_neg _ d e]
theorem Valid.chk (hc : Valid S R G n p c) (s) :
    Checks S G n p (pay R G p (fun v => (c v).1) s) (fun v => (c v).2 s) :=
  fun v => (hc v).2.1 s
variable [Fintype V]
theorem Valid.solution (hc : Valid S R G n p c)
    (hn : Injective n) (hp : Led G n p) (exists_sol : ∃ h, Solution R G p h) :
    ∃ h, Solution R G p h ∧ (fun v => (c v).1) = h ∘ p := by
  classical
  obtain ⟨h₀, h₀ok⟩ := exists_sol
  let h (i) := if e : ∃ v, p v = i then (c e.choose).1 else h₀ i
  have eq (v) : (c v).1 = h (p v) := by
    have e : ∃ u, p u = p v := ⟨v, rfl⟩
    rw [show h _ = _ from dif_pos e]
    exact hc.agree hp v _ e.choose_spec.symm
  have eq' : (fun v => (c v).1) = h ∘ p := funext eq
  refine ⟨h, fun i => ?_, eq'⟩
  by_cases e : ∃ v, p v = i
  · obtain ⟨v, rfl⟩ := e
    rw [← eq v, ← eq']
    have totals : (fun s => S.total ((c v).2 s)) = tot R G p (fun v => (c v).1) (p v) :=
      funext fun s => total S hn hp _ (hc.chk s) v
    rw [← totals]
    exact (hc v).2.2
  · have totals : tot R G p (h ∘ p) i = tot R G p (h₀ ∘ p) i := by
      funext s
      simp [tot, not_exists.mp e]
    rw [totals, show h i = _ from dif_neg e]
    exact h₀ok i
variable (S)
theorem compile (hn : Injective n) (hp : Led G n p)
    (ok : ∃! h, Solution R G p h) :
    ∃! c, Valid S R G n p c := by
  obtain ⟨h, hh⟩ := ok.exists
  choose payCert pass uniq using fun s =>
    chk S hn hp (pay R G p (h ∘ p) s) (fun _ => R.bound ..)
  let c v := (h (p v), fun s => payCert s v)
  refine ⟨c, fun v => ⟨fun _ e => congrArg h e.symm, fun s => pass s v, ?_⟩, ?_⟩
  · have totals : (fun s => S.total (payCert s v)) = tot R G p (h ∘ p) (p v) :=
      funext fun s => total S hn hp _ (pass s) v
    exact totals.symm ▸ hh (p v)
  · intro d hd
    obtain ⟨h', hh', eq⟩ := hd.solution hn hp ok.exists
    obtain rfl := ok.unique hh hh'
    funext v
    refine Prod.ext (congrFun eq v) (funext fun s => ?_)
    exact congrFun (uniq s _ (eq ▸ hd.chk s)) v
end Block
end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorDecision ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Separator
open Finset
public abbrev Trial := Fin 1024
variable {M : ℕ}
public def Hit (fallback : Fin M) (k : Trial) (d : ℕ) (x : Fin M) (below mass : ℕ) : Prop :=
  (d = 0 → x = fallback) ∧
  (d ≠ 0 → 1024 * below ≤ k.val * d ∧ k.val * d < 1024 * (below + mass))
section histogram
variable (w : Fin M → ℕ)
public def below (x : Fin M) : ℕ := ∑ j, if j < x then w j else 0
theorem below_plus (x : Fin M) :
    below w x + w x = ∑ j, if j ≤ x then w j else 0 := by
  rw [below, show w x = ∑ j, if j = x then w j else 0 by simp, ←sum_add_distrib]
  exact sum_congr rfl fun j _ => by split_ifs <;> omega
theorem below_lt {x y : Fin M} (h : x < y) : below w x + w x ≤ below w y := by
  rw [below_plus]
  exact sum_le_sum fun j _ => by split_ifs <;> omega
theorem window (i : ℕ) (t : Fin M)
    (h : i < 1024 * (below w t + w t)) :
    ∃ x, 1024 * below w x ≤ i ∧ i < 1024 * (below w x + w x) := by
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    rcases le_or_gt (1024 * below w t) i with hi | hi
    · exact ⟨t, hi, h⟩
    have pos : 0 < t.val := by
      by_contra he
      have : below w t = 0 := sum_eq_zero fun j _ => if_neg (by omega)
      omega
    let x : Fin M := ⟨t.val-1, by omega⟩
    have : x.val = t.val - 1 := rfl
    apply ih x (by omega)
    rw [below_plus, show (∑ j, if j ≤ x then w j else 0) = below w t from
      sum_congr rfl fun j _ => if_congr (by omega) rfl rfl]
    exact hi
theorem hit (i : Fin M) (k : Trial) :
    ∃! x, Hit i k (∑ j, w j) x (below w x) (w x) := by
  by_cases hd : (∑ j, w j) = 0
  · simp [Hit, hd]
  let last : Fin M := ⟨M-1, by have := i.isLt; omega⟩
  have : last.val = M-1 := rfl
  obtain ⟨x, hx, hx'⟩ := window w (k.val * ∑ j, w j) last (by
    rw [below_plus]
    rw [show (∑ j, if j ≤ last then w j else 0) = ∑ j, w j from
      sum_congr rfl fun j _ => if_pos (by omega)]
    exact Nat.mul_lt_mul_of_pos_right k.isLt (Nat.pos_of_ne_zero hd))
  refine ⟨x, ⟨fun e => (hd e).elim, fun _ => ⟨hx, hx'⟩⟩, ?_⟩
  intro y hy
  obtain ⟨hy, hy'⟩ := hy.2 hd
  rcases lt_trichotomy y x with lt|eq|gt
  · have := below_lt w lt; omega
  · exact eq
  · have := below_lt w gt; omega
public def quantile (i : Fin M) (k : Trial) : Fin M := (hit w i k).exists.choose
theorem hit_iff (i : Fin M) (k : Trial) (x) :
    Hit i k (∑ j, w j) x (below w x) (w x) ↔ x = quantile w i k :=
  ⟨fun h => (hit w i k).unique h (hit w i k).exists.choose_spec,
   fun e => e.symm ▸ (hit w i k).exists.choose_spec⟩
theorem heavy_quantile (i x : Fin M) (h : ∑ j, w j < 1024 * w x) :
    ∃ k, x = quantile w i k := by
  let d := ∑ j, w j
  change d < _ at h
  let t := below w x + w x
  have ht : t ≤ d := by
    rw [show t = _ from below_plus w x]
    exact sum_le_sum fun _ _ => by split <;> omega
  have hd : 0 < d := by dsimp only [t] at ht; omega
  have ht' : 0 < t := by dsimp only [t]; omega
  let k := (1024*t-1)/d
  have hk : k < 1024 := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
  refine ⟨⟨k, hk⟩, (hit_iff ..).mp ⟨fun e => (hd.ne' e).elim, fun _ => ?_⟩⟩
  change 1024 * below w x ≤ k*d ∧ k*d < 1024*t
  have k1 : k*d ≤ 1024*t-1 := Nat.div_mul_le_self ..
  have k2 : 1024*t-1 < (k+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self k)
  rw [add_mul, one_mul] at k2
  have : t = below w x + w x := rfl
  omega
end histogram
public def Pick (i : Fin M) (q : Trial → Fin M) (P : Trial → Prop) (x : Fin M) : Prop :=
  ((∀ k, ¬P k) ∧ x = i) ∨
  ∃ k, P k ∧ x = q k ∧ ∀ l, P l → k ≤ l
theorem pick (i : Fin M) (q : Trial → Fin M) (P : Trial → Prop) :
    ∃! x, Pick i q P x := by
  by_cases h : ∃ k, P k
  · obtain ⟨k, hk, min⟩ := wellFounded_lt.has_min {k | P k} h
    refine ⟨q k, .inr ⟨k, hk, rfl, fun l hl => not_lt.mp (min l hl)⟩, ?_⟩
    rintro y (⟨no, _⟩ | ⟨l, hl, rfl, min'⟩)
    · exact (no k hk).elim
    · rw [le_antisymm (min' k hk) (not_lt.mp (min l hl))]
  · have := not_exists.mp h
    simp [Pick, this]
public abbrev Before (i j : Fin M) (h h' : ℕ) := h' < h ∨ (h = h' ∧ i < j)
theorem before_wf (h : Fin M → ℕ) :
    WellFounded (fun i j => Before i j (h i) (h j)) := by
  let r i j := Before i j (h i) (h j)
  have : IsTrans _ r := ⟨by intros; unfold r Before at *; omega⟩
  have : Std.Irrefl r := ⟨by intros; unfold r Before at *; omega⟩
  exact Finite.wellFounded_of_trans_of_irrefl r
variable {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ)
public def targets (i : Fin M) : Trial → Fin M := quantile (wt G p i) i
public def Ok (f : Fin M → Fin M) (i j : Fin M) : Prop :=
  Before j i (load G p Q j) (load G p Q i) ∧ f j = j ∧
  load G p Q i < 1024 * Q * wt G p i j
public def Rule (f : Fin M → Fin M) : Prop :=
  ∀ i, Pick i (targets G p i) (fun k => Ok G p Q f i (targets G p i k)) (f i)
theorem rule : ∃! f, Rule G p Q f := by
  cases isEmpty_or_nonempty (Fin M)
  · exact ⟨id, fun i => isEmptyElim i, fun _ _ => funext fun i => isEmptyElim i⟩
  let q := targets G p
  let P f i k := Ok G p Q f i (q i k)
  let F f i := (pick i (q i) (P f i)).exists.choose
  have hF f i : Pick i (q i) (P f i) (F f i) := (pick ..).exists.choose_spec
  have fix : ∃! f, ∀ i, f i = F f i := by
    refine triangular (before_wf (load G p Q)) F ?_
    intro i f g h
    refine (pick i (q i) (P f i)).unique (hF f i) ?_
    have : P f i = P g i := funext fun k => by
      dsimp [P, Ok]
      refine propext (and_congr_right fun e => ?_)
      rw [h _ e]
    rw [this]
    exact hF g i
  obtain ⟨f, hf, uniq⟩ := fix
  refine ⟨f, fun i => ?_, fun g hg => uniq g fun i => ?_⟩
  · rw [hf i]
    exact hF f i
  · exact (pick ..).unique (hg i) (hF g i)
theorem targeted (i j)
    (h : load G p Q i < 1024 * Q * wt G p i j) :
    ∃ k, j = targets G p i k := by
  apply heavy_quantile
  change degree G p i < _
  apply lt_of_not_ge
  intro le
  apply h.not_ge
  rw [mul_comm 1024 Q, mul_assoc]
  exact (Nat.mul_le_mul_left Q le).trans (Nat.le_add_right ..)
variable {G p Q} {f : Fin M → Fin M}
theorem Rule.ok (h : Rule G p Q f) (i) (hi : f i ≠ i) :
    Ok G p Q f i (f i) := by
  rcases h i with ⟨_, e⟩ | ⟨_, ok, e, _⟩
  · exact (hi e).elim
  · rwa [e]
theorem Rule.no (h : Rule G p Q f) (i j) (hi : f i = i) :
    ¬Ok G p Q f i j := by
  intro ok
  obtain ⟨k, rfl⟩ := targeted G p Q i j ok.2.2
  rcases h i with ⟨no, _⟩ | ⟨l, ok', e, _⟩
  · exact no k ok
  · rw [e.symm.trans hi] at ok'
    have := ok'.1
    unfold Before at this
    omega
theorem Rule.light (h : Rule G p Q f) (i j) (hi : f i = i) (hj : f j = j)
    (first : Before j i (load G p Q j) (load G p Q i)) :
    1024 * Q * wt G p i j ≤ load G p Q i :=
  le_of_not_gt (fun gt => h.no i j hi ⟨first, hj, gt⟩)
theorem Rule.step (h : Rule G p Q f) : Step G p Q f where
  idem i := by
    by_cases e : f i = i
    · rw [e, e]
    · exact (h.ok i e).2.1
  heavy i e := (h.ok i e).2.2
  light i j hi hj := by
    by_cases he : i = j
    · simp [wt, he]
    by_cases first : Before j i (load G p Q j) (load G p Q i)
    · exact h.light i j hi hj first
    · rw [wt_symm]
      unfold Before at first
      exact (h.light j i hj hi (by unfold Before; omega)).trans (by omega)
end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {flavor : Flavor} [Working flavor]
namespace Scale
open Codec
variable (s : Scale)
public abbrev Header := s.pid × Bool × s.Pin
public abbrev Invoc := s.Header × s.Cables
public abbrev pidCodec : Codec s.pid := word _
public abbrev pinCodec : Codec s.Pin := fin _
public abbrev headerCodec : Codec s.Header := s.pidCodec.prod (bool.prod s.pinCodec)
public abbrev cablesCodec : Codec s.Cables := pi (fun _ => word _)
public abbrev invocCodec : Codec s.Invoc := s.headerCodec.prod s.cablesCodec
end Scale
namespace Host
variable {s : Scale}
public def run (F : Host s) : s.Invoc → ℤ
  | ((p, b, i), c) => F p b i c
public structure Fast (F : Host s) : Prop where
  bound (p b i c) : |F p b i c| ≤ 1
  digits : Digits (s.B 50) s.invocCodec.src (s.B (10^1200)) F.run
end Host
public def HostDiagonal : Prop :=
  ∀ s : Scale, ∃ F : Host s, F.Fast ∧
    ∀ S : Soup s, S.SmallB → S.FastB → ∃ x, F.val x = 1 + S.val x
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

namespace OAI.Exp
public def _m7 : Prop := ∀ (M : ℕ) (w : Fin M → ℕ) (x y : Fin M), x < y → OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.below w x + w x ≤ OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.below w y
end OAI.Exp

namespace OMA.R_Exponentials_two_pow_three_pow_transcendental_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.Exp._m7
def H2 : Prop := OAI.Exp._m1 → OAI.Exp._m2 → OAI.Exp._m3 → OAI.Exp._m4 → OAI.Exp._m5 → OAI.Exp._m6 → OAI.Exp._m7 → ∀ (ι : Type) (ℓ : ι → ℂ), (∀ i, Complex.exp (ℓ i) ∈ algebraicClosure ℚ ℂ) → LinearIndependent ℚ ℓ → AlgebraicIndependent (algebraicClosure ℚ ℂ) ℓ

theorem main : H1 → H2 → OMA.R_Exponentials_two_pow_three_pow_transcendental_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hm1 hm2 hm3 hm4 hm5 hm6 => h2 hm1 hm2 hm3 hm4 hm5 hm6 h1

end OMA.R_Exponentials_two_pow_three_pow_transcendental_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
