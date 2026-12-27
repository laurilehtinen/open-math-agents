import OMAReductions.R_wp_rokhlin_s_R3_H2_R1_H2_R1
/-! Apache-2.0; adapted from OpenAI openai/math (25d68c071b4859f800ddbe07a3d51f37830104d2); see wp-rokhlin-s.R3. -/

-- ==== FibreMeasures.lean ====

namespace OAI

noncomputable section

namespace Rokhlin

section
open MeasureTheory Set
open scoped ENNReal BigOperators
variable {U Z : Type*} [MeasurableSpace U] [StandardBorelSpace U]
  [MeasurableSpace Z] [StandardBorelSpace Z]

public structure BorelFibreEnumeration (S : Set (U × Z)) where
  domain : ℕ → Set U
  section_ : ℕ → U → Z
  measurable_domain : ∀ n, MeasurableSet (domain n)
  measurable_section : ∀ n, Measurable (section_ n)
  mem : ∀ n u, u ∈ domain n → (u,section_ n u) ∈ S
  cover : ∀ u z, (u,z) ∈ S → ∃ n, u ∈ domain n ∧ section_ n u = z
  unique : ∀ u n m, u ∈ domain n → u ∈ domain m → section_ n u = section_ m u → n = m

namespace BorelFibreEnumeration
variable {S : Set (U × Z)} (E : BorelFibreEnumeration S)
public def indexDomain : Set (U × ℕ) := {x | x.1 ∈ E.domain x.2}
omit [StandardBorelSpace U] [StandardBorelSpace Z] in
lemma measurable_indexDomain : MeasurableSet E.indexDomain := by
  have he : E.indexDomain = ⋃ n, E.domain n ×ˢ {n} := by
    ext x; simp [indexDomain]
  rw [he]
  exact MeasurableSet.iUnion (fun n => (E.measurable_domain n).prod (measurableSet_singleton n))
public instance : StandardBorelSpace E.indexDomain := E.measurable_indexDomain.standardBorel

public def point (x : E.indexDomain) : U × Z := (x.val.1,E.section_ x.val.2 x.val.1)
omit [StandardBorelSpace U] [StandardBorelSpace Z] in
lemma measurable_point : Measurable E.point := by
  apply measurable_subtype_coe.fst.prodMk
  have h : Measurable (fun x : U × ℕ => E.section_ x.2 x.1) :=
    measurable_from_prod_countable_left (fun n => E.measurable_section n)
  exact h.comp measurable_subtype_coe
omit [StandardBorelSpace U] [StandardBorelSpace Z] in
lemma injective_point : Function.Injective E.point := by
  intro x y h
  have hu : x.val.1 = y.val.1 := congrArg (fun p : U × Z => p.1) h
  have hn : x.val.2 = y.val.2 := E.unique x.val.1 x.val.2 y.val.2 x.property
    (by rw [hu]; exact y.property) (by
      have hh := congrArg (fun p : U × Z => p.2) h
      change E.section_ x.val.2 x.val.1 = E.section_ y.val.2 y.val.1 at hh
      rwa [←hu] at hh)
  exact Subtype.ext (Prod.ext hu hn)
lemma measurableEmbedding_point : MeasurableEmbedding E.point :=
  E.measurable_point.measurableEmbedding E.injective_point

public def indexMeasure (ν : Measure U) : Measure E.indexDomain :=
  (ν.prod Measure.count).comap Subtype.val

public instance indexMeasure_sigmaFinite (ν : Measure U) [SigmaFinite ν] : SigmaFinite (E.indexMeasure ν) := by
  apply SigmaFinite.of_map (E.indexMeasure ν) measurable_subtype_coe.aemeasurable
  change SigmaFinite (Measure.map Subtype.val ((ν.prod Measure.count).comap Subtype.val))
  rw [map_comap_subtype_coe E.measurable_indexDomain]
  infer_instance

public def measure (ν : Measure U) : Measure (U × Z) := (E.indexMeasure ν).map E.point
public instance measure_sigmaFinite (ν : Measure U) [SigmaFinite ν] : SigmaFinite (E.measure ν) :=
  E.measurableEmbedding_point.sigmaFinite_map

lemma ae_mem (ν : Measure U) : ∀ᵐ x ∂E.measure ν, x ∈ S := by
  rw [measure,E.measurableEmbedding_point.ae_map_iff]
  exact Filter.Eventually.of_forall (fun x => E.mem _ _ x.property)

lemma lintegral_measure (ν : Measure U) [SigmaFinite ν]
    (F : U × Z → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x, F x ∂E.measure ν = ∫⁻ u, ∑' n, (E.domain n).indicator
      (fun u => F (u,E.section_ n u)) u ∂ν := by
  rw [measure,E.measurableEmbedding_point.lintegral_map]
  change (∫⁻ x : E.indexDomain, F (x.val.1,E.section_ x.val.2 x.val.1)
    ∂(ν.prod Measure.count).comap Subtype.val) = _
  rw [MeasureTheory.lintegral_subtype_comap E.measurable_indexDomain
    (fun x : U × ℕ => F (x.1,E.section_ x.2 x.1))]
  rw [←lintegral_indicator E.measurable_indexDomain]
  have hm : Measurable (fun x : U × ℕ => E.indexDomain.indicator
      (fun x => F (x.1,E.section_ x.2 x.1)) x) := by
    apply Measurable.indicator _ E.measurable_indexDomain
    exact hF.comp (measurable_fst.prodMk
      (measurable_from_prod_countable_left E.measurable_section))
  rw [lintegral_prod _ hm.aemeasurable]
  congr 1
  funext u
  rw [lintegral_count]
  rfl
end BorelFibreEnumeration
end

section
open MeasureTheory ProbabilityTheory Set
variable {U Y : Type*} [MeasurableSpace U] [StandardBorelSpace U]
  [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
  (κ : Kernel U Y) [IsMarkovKernel κ]
lemma separated_family_enumeration (S : Set (U × HilbertCode κ)) (hS : MeasurableSet S)
    (hb : ∀ u q, (u,q) ∈ S → q.base = u)
    (hsep : ∀ u q r, (u,q) ∈ S → (u,r) ∈ S → q ≠ r → 1 ≤ HilbertCode.distance q r) :
    Nonempty (BorelFibreEnumeration S) := by
  obtain ⟨D,s,hD,hs,_,hm,hc⟩ := separated_family_sections κ S hS hb hsep
  obtain ⟨E,hE,_,he,hec,heu⟩ := enumerate_without_repetition S D s hD hs hm hc
  exact ⟨⟨E,s,hE,hs,he,hec,heu⟩⟩
end

namespace BorelFibreEnumeration
open MeasureTheory Set
open scoped ENNReal BigOperators
variable {U Z V W : Type*} [MeasurableSpace U] [StandardBorelSpace U]
  [MeasurableSpace Z] [StandardBorelSpace Z]
  [MeasurableSpace V] [StandardBorelSpace V]
  [MeasurableSpace W] [StandardBorelSpace W]
  {S : Set (U × Z)} (E : BorelFibreEnumeration S)

public def fibreEquiv (u : U) : {n : ℕ // u ∈ E.domain n} ≃ {z : Z // (u,z) ∈ S} := by
  let f : {n : ℕ // u ∈ E.domain n} → {z : Z // (u,z) ∈ S} :=
    fun n => ⟨E.section_ n u,E.mem n u n.property⟩
  apply Equiv.ofBijective f
  constructor
  · intro n m he
    exact Subtype.ext (E.unique u n m n.property m.property (congrArg Subtype.val he))
  · intro z
    obtain ⟨n,hn,he⟩ := E.cover u z.val z.property
    exact ⟨⟨n,hn⟩,Subtype.ext he⟩

omit [StandardBorelSpace U] [StandardBorelSpace Z] in
lemma sum_sections (u : U) (g : U × Z → ℝ≥0∞) :
    ∑' n, (E.domain n).indicator (fun u => g (u,E.section_ n u)) u =
      ∑' z : {z : Z // (u,z) ∈ S}, g (u,z.val) := by
  classical
  have he := (E.fibreEquiv u).tsum_eq (fun z => g (u,z.val))
  change (∑' n : {n : ℕ // u ∈ E.domain n}, g (u,E.section_ n u)) = _ at he
  have hs := tsum_subtype {n : ℕ | u ∈ E.domain n} (fun n => g (u,E.section_ n u))
  simpa only [Set.indicator_apply,Set.mem_ofPred_eq] using hs.symm.trans he

lemma measurePreserving_fibrewise {R : Set (V × W)} (D : BorelFibreEnumeration R)
    (ν : Measure U) [SigmaFinite ν] (ρ : Measure V) [SigmaFinite ρ]
    (t : U → V) (ht : MeasurePreserving t ν ρ)
    (f : U × Z → W) (hf : Measurable f)
    (he : ∀ᵐ u ∂ν, ∃ e : {z : Z // (u,z) ∈ S} ≃ {w : W // (t u,w) ∈ R},
      ∀ z, (e z).val = f (u,z.val)) :
    MeasurePreserving (fun x : U × Z => (t x.1,f x)) (E.measure ν) (D.measure ρ) := by
  have hm : Measurable (fun x : U × Z => (t x.1,f x)) := (ht.measurable.comp measurable_fst).prodMk hf
  refine ⟨hm,?_⟩
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF hm]
  have hleft := E.lintegral_measure ν (fun x => F (t x.1,f x)) (hF.comp hm)
  rw [hleft,D.lintegral_measure ρ F hF]
  have hsum : Measurable (fun v => ∑' n, (D.domain n).indicator
      (fun v => F (v,D.section_ n v)) v) := by
    apply Measurable.tsum
    intro n
    exact (hF.comp (measurable_id.prodMk (D.measurable_section n))).indicator (D.measurable_domain n)
  rw [←ht.lintegral_comp hsum]
  apply lintegral_congr_ae
  filter_upwards [he] with u hu
  obtain ⟨e,he⟩ := hu
  rw [E.sum_sections u (fun x => F (t x.1,f x)),D.sum_sections (t u) F]
  have hh := e.tsum_eq (fun w => F (t u,w.val))
  simpa only [he] using hh
end BorelFibreEnumeration

section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
variable {P U Y I : Type*} [MeasurableSpace P] [StandardBorelSpace P]
  [MeasurableSpace U] [StandardBorelSpace U]
  [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
  [Fintype I] [DecidableEq I]
  (κ : Kernel U Y) [IsMarkovKernel κ] (Λ : Kernel P (I → Y)) [IsMarkovKernel Λ]
  (u : P → I → U)

lemma exactCode_enumeration (hu : Measurable u) (hk : 3 ≤ Fintype.card I)
    (hm : ∀ p i, MeasurePreserving (fun y : I → Y => y i) (Λ p) (κ (u p i)))
    (hind : ∀ p i, iIndepFun (fun j : (Finset.univ.erase i : Finset I) =>
      fun y : I → Y => y j) (Λ p)) :
    Nonempty (BorelFibreEnumeration (exactCodeSet κ Λ u)) := by
  obtain ⟨D,s,hD,hs,_,hm,_,hc⟩ := exactCode_sections κ Λ u hu hk hm hind
  obtain ⟨E,hE,_,he,hec,heu⟩ := enumerate_without_repetition (exactCodeSet κ Λ u)
    D s hD hs hm (fun p a ha => hc (p,a) ha)
  exact ⟨⟨E,s,hE,hs,he,hec,heu⟩⟩

public def exactFibreSlotEquiv (hk : 3 ≤ Fintype.card I)
    (hm : ∀ p i, MeasurePreserving (fun y : I → Y => y i) (Λ p) (κ (u p i)))
    (hind : ∀ p i, iIndepFun (fun j : (Finset.univ.erase i : Finset I) =>
      fun y : I → Y => y j) (Λ p))
    (S : Set (U × HilbertCode κ)) (p : P) (i : I)
    (hS : {q | ∃ a, (p,a) ∈ exactCodeSet κ Λ u ∧ a i = q} =
      {q | (u p i,q) ∈ S}) :
    {a : I → HilbertCode κ // (p,a) ∈ exactCodeSet κ Λ u} ≃
      {q : HilbertCode κ // (u p i,q) ∈ S} := by
  let f : {a : I → HilbertCode κ // (p,a) ∈ exactCodeSet κ Λ u} →
      {q : HilbertCode κ // (u p i,q) ∈ S} := fun a =>
    ⟨a.val i,by exact (Set.ext_iff.mp hS _).mp ⟨a.val,a.property,rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b he
    exact Subtype.ext (exactCode_unique_slot κ Λ u hk hm hind a.property b.property i
      (congrArg Subtype.val he))
  · intro q
    obtain ⟨a,ha,he⟩ := (Set.ext_iff.mp hS _).mpr q.property
    exact ⟨⟨a,ha⟩,Subtype.ext he⟩

lemma exactCounting_slot_preserving (hk : 3 ≤ Fintype.card I)
    (hm : ∀ p i, MeasurePreserving (fun y : I → Y => y i) (Λ p) (κ (u p i)))
    (hind : ∀ p i, iIndepFun (fun j : (Finset.univ.erase i : Finset I) =>
      fun y : I → Y => y j) (Λ p))
    (S : Set (U × HilbertCode κ)) (E : BorelFibreEnumeration S)
    (Eπ : BorelFibreEnumeration (exactCodeSet κ Λ u))
    (π : Measure P) [SigmaFinite π] (ν : Measure U) [SigmaFinite ν]
    (i : I) (hui : MeasurePreserving (fun p => u p i) π ν)
    (hS : ∀ᵐ p ∂π, {q | ∃ a, (p,a) ∈ exactCodeSet κ Λ u ∧ a i = q} =
      {q | (u p i,q) ∈ S}) :
    MeasurePreserving (fun x : P × (I → HilbertCode κ) => (u x.1 i,x.2 i))
      (Eπ.measure π) (E.measure ν) := by
  apply Eπ.measurePreserving_fibrewise E π ν (fun p => u p i) hui
    (fun x => x.2 i) ((measurable_pi_apply i).comp measurable_snd)
  filter_upwards [hS] with p hp
  exact ⟨exactFibreSlotEquiv κ Λ u hk hm hind S p i hp,fun _ => rfl⟩
end

section
open MeasureTheory ProbabilityTheory Set
variable {P Q U Y I : Type*} [MeasurableSpace P] [StandardBorelSpace P]
  [MeasurableSpace Q] [StandardBorelSpace Q]
  [MeasurableSpace U] [StandardBorelSpace U]
  [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
  [Fintype I] [DecidableEq I]
  (κ : Kernel U Y) [IsMarkovKernel κ] (Λ : Kernel P (I → Y)) [IsMarkovKernel Λ]
  (u : P → I → U) (row col : Q → I → P)

public def exactSquareSet : Set (Q × (I → I → HilbertCode κ)) :=
  {eq | (∀ a, (row eq.1 a,eq.2 a) ∈ exactCodeSet κ Λ u) ∧
    (∀ s, (col eq.1 s,fun a => eq.2 a s) ∈ exactCodeSet κ Λ u)}

omit [StandardBorelSpace P] [StandardBorelSpace Q] [DecidableEq I] in
lemma measurableSet_exactSquareSet (hu : Measurable u) (hr : Measurable row) (hc : Measurable col) :
    MeasurableSet (exactSquareSet κ Λ u row col) := by
  have hrow (a : I) : MeasurableSet {eq : Q × (I → I → HilbertCode κ) |
      (row eq.1 a,eq.2 a) ∈ exactCodeSet κ Λ u} :=
    (measurableSet_exactCodeSet κ Λ u hu).preimage
      ((((measurable_pi_apply a).comp hr).comp measurable_fst).prodMk
        ((measurable_pi_apply a).comp measurable_snd))
  have hcol (s : I) : MeasurableSet {eq : Q × (I → I → HilbertCode κ) |
      (col eq.1 s,fun a => eq.2 a s) ∈ exactCodeSet κ Λ u} := by
    apply (measurableSet_exactCodeSet κ Λ u hu).preimage
    apply (((measurable_pi_apply s).comp hc).comp measurable_fst).prodMk
    exact measurable_pi_lambda _ (fun a => (measurable_pi_apply s).comp
      ((measurable_pi_apply a).comp measurable_snd))
  convert (MeasurableSet.iInter hrow).inter (MeasurableSet.iInter hcol) using 1
  ext eq
  simp [exactSquareSet]

omit [StandardBorelSpace P] [MeasurableSpace Q] [StandardBorelSpace Q] [StandardBorelSpace U] in
lemma exactSquare_unique_cell (hk : 3 ≤ Fintype.card I)
    (hm : ∀ p i, MeasurePreserving (fun y : I → Y => y i) (Λ p) (κ (u p i)))
    (hind : ∀ p i, iIndepFun (fun j : (Finset.univ.erase i : Finset I) =>
      fun y : I → Y => y j) (Λ p))
    {e : Q} {q r : I → I → HilbertCode κ}
    (hq : (e,q) ∈ exactSquareSet κ Λ u row col)
    (hr : (e,r) ∈ exactSquareSet κ Λ u row col) (a s : I) (he : q a s = r a s) : q = r := by
  have hc : (fun i => q i s) = fun i => r i s :=
    exactCode_unique_slot κ Λ u hk hm hind (hq.2 s) (hr.2 s) a he
  funext i
  exact exactCode_unique_slot κ Λ u hk hm hind (hq.1 i) (hr.1 i) s (congrFun hc i)

omit [StandardBorelSpace P] [MeasurableSpace Q] [StandardBorelSpace Q] [StandardBorelSpace U] in
lemma exactSquare_separated (hk : 3 ≤ Fintype.card I)
    (hm : ∀ p i, MeasurePreserving (fun y : I → Y => y i) (Λ p) (κ (u p i)))
    (hind : ∀ p i, iIndepFun (fun j : (Finset.univ.erase i : Finset I) =>
      fun y : I → Y => y j) (Λ p))
    {e : Q} {q r : I → I → HilbertCode κ}
    (hq : (e,q) ∈ exactSquareSet κ Λ u row col)
    (hr : (e,r) ∈ exactSquareSet κ Λ u row col) (a s : I) (hne : q ≠ r) :
    1 ≤ HilbertCode.distance (q a s) (r a s) := by
  rcases HilbertCode.exact_codes_dichotomy hk (Λ (row e a)) (q a) (r a)
    (fun j => ((hq.1 a).1 j).trans ((hr.1 a).1 j).symm) (hq.1 a).2.1 (hr.1 a).2.1
    (fun j => by simpa only [(hq.1 a).1 j] using hm (row e a) j)
    (hind (row e a)) (hq.1 a).2.2 (hr.1 a).2.2 with h | h
  · exact (hne (exactSquare_unique_cell κ Λ u row col hk hm hind hq hr a s (congrFun h s))).elim
  · exact h s

omit [StandardBorelSpace P] in
lemma exactSquare_enumeration (hu : Measurable u) (hrow : Measurable row) (hcol : Measurable col)
    (hk : 3 ≤ Fintype.card I)
    (hm : ∀ p i, MeasurePreserving (fun y : I → Y => y i) (Λ p) (κ (u p i)))
    (hind : ∀ p i, iIndepFun (fun j : (Finset.univ.erase i : Finset I) =>
      fun y : I → Y => y j) (Λ p)) :
    Nonempty (BorelFibreEnumeration (exactSquareSet κ Λ u row col)) := by
  let A := exactSquareSet κ Λ u row col
  let : StandardBorelSpace A := (measurableSet_exactSquareSet κ Λ u row col hu hrow hcol).standardBorel
  obtain ⟨i₀⟩ : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨C,_,hcover,_,hemb⟩ := HilbertCode.separated_branches
    (fun t : A => t.1.1) measurable_subtype_coe.fst
    (fun t : A => t.1.2 i₀ i₀)
    ((measurable_pi_apply i₀).comp ((measurable_pi_apply i₀).comp measurable_subtype_coe.snd))
    (by
      intro x y he
      exact ((x.property.1 i₀).1 i₀).trans
        ((congrArg (fun e => u (row e i₀) i₀) he).trans ((y.property.1 i₀).1 i₀).symm))
    1 (by norm_num) (by
      intro x y he hne
      have hy : (x.1.1,y.1.2) ∈ A := by rw [he]; exact y.property
      exact exactSquare_separated κ Λ u row col hk hm hind x.property hy i₀ i₀
        (fun h => hne (Subtype.ext (Prod.ext he h))))
  let d : Q → I → I → HilbertCode κ := fun e a s => HilbertCode.encode (u (row e a) s) 0
  have hd : Measurable d := by
    apply measurable_pi_lambda _
    intro a
    apply measurable_pi_lambda _
    intro s
    exact MeasurableSection.zero (((measurable_pi_apply s).comp hu).comp
      ((measurable_pi_apply a).comp hrow))
  obtain ⟨D,sec,hD,hs,_,hmem,hcov⟩ := measurable_branch_sections
    (fun t : A => t.1.1) (fun t => t.1.2) measurable_subtype_coe.snd d hd C hcover hemb
  have hm' (n) (e) (he : e ∈ D n) : (e,sec n e) ∈ A := by
    obtain ⟨t,ht,he⟩ := hmem n e he
    rw [he,←ht]
    exact t.property
  have hc' (e) (q) (hq : (e,q) ∈ A) : ∃ n, e ∈ D n ∧ sec n e = q := hcov ⟨(e,q),hq⟩
  obtain ⟨E,hE,_,he,hec,heu⟩ := enumerate_without_repetition A D sec hD hs hm' hc'
  exact ⟨⟨E,sec,hE,hs,he,hec,heu⟩⟩
end

namespace ArrayObjects.Object.Rolled
open MeasureTheory ProbabilityTheory Set
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
    (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]

public def rawExactSquare : Set (Arr I M.U 2 × (I → I → HilbertCode (M.ownKernel 0))) :=
  exactSquareSet (M.ownKernel 0) Λ (tupleParameter M)
    (fun e i => plane 1 0 i e) (fun e j => plane 1 (Fin.last 1) j e)

lemma rawSquare_row_completion (hM : M.IsSaturated) (hk : 3 ≤ Fintype.card I)
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (S : Set (Arr I M.U 0 × HilbertCode (M.ownKernel 0)))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S}) :
    ∀ᵐ e ∂M.parameterLaw 2, ∀ (a : I) (r : I → HilbertCode (M.ownKernel 0)),
      (plane 1 0 a e,r) ∈ exactCodeSet (M.ownKernel 0) Λ (tupleParameter M) →
      ∃ q : I → I → HilbertCode (M.ownKernel 0), (e,q) ∈ rawExactSquare M Λ ∧ q a = r := by
  have hr (a : I) := (show MeasurePreserving (plane 1 0 a)
    (M.parameterLaw 2) (M.parameterLaw 1) from
    ⟨measurable_plane _ _ _,M.parameterLaw_consistent _ _ _⟩).quasiMeasurePreserving.ae hS
  have hc (s : I) := (show MeasurePreserving (plane 1 (Fin.last 1) s)
    (M.parameterLaw 2) (M.parameterLaw 1) from
    ⟨measurable_plane _ _ _,M.parameterLaw_consistent _ _ _⟩).quasiMeasurePreserving.ae hS
  filter_upwards [ae_all_iff.mpr hr,ae_all_iff.mpr hc,
    rawSquare_exact_consistency M hM (by omega) Λ hL hm] with e hrow hcol hcons a r hr
  have hex (s : I) : ∃ b : I → HilbertCode (M.ownKernel 0),
      (plane 1 (Fin.last 1) s e,b) ∈ exactCodeSet (M.ownKernel 0) Λ (tupleParameter M) ∧ b a = r s := by
    have hs : (tupleParameter M (plane 1 0 a e) s,r s) ∈ S :=
      (Set.ext_iff.mp (hrow a s) _).mp ⟨r,hr,rfl⟩
    rw [parameter_cell_commute M a s e] at hs
    exact (Set.ext_iff.mp (hcol s a) _).mpr hs
  choose b hb hba using hex
  let q : I → I → HilbertCode (M.ownKernel 0) := fun i s => b s i
  have hqa : q a = r := funext hba
  have hqc (s : I) : (plane 1 (Fin.last 1) s e,fun i => q i s) ∈
      exactCodeSet (M.ownKernel 0) Λ (tupleParameter M) := hb s
  refine ⟨q,⟨hcons q a hqc ?_,hqc⟩,hqa⟩
  rwa [hqa]

lemma rawSquare_column_completion (hM : M.IsSaturated) (hk : 3 ≤ Fintype.card I)
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p))
    (S : Set (Arr I M.U 0 × HilbertCode (M.ownKernel 0)))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S}) :
    ∀ᵐ e ∂M.parameterLaw 2, ∀ (s : I) (c : I → HilbertCode (M.ownKernel 0)),
      (plane 1 (Fin.last 1) s e,c) ∈ exactCodeSet (M.ownKernel 0) Λ (tupleParameter M) →
      ∃ q : I → I → HilbertCode (M.ownKernel 0), (e,q) ∈ rawExactSquare M Λ ∧
        (fun i => q i s) = c := by
  obtain ⟨a⟩ : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hr := (show MeasurePreserving (plane 1 0 a) (M.parameterLaw 2) (M.parameterLaw 1) from
    ⟨measurable_plane _ _ _,M.parameterLaw_consistent _ _ _⟩).quasiMeasurePreserving.ae hS
  have hc (s : I) := (show MeasurePreserving (plane 1 (Fin.last 1) s)
    (M.parameterLaw 2) (M.parameterLaw 1) from
    ⟨measurable_plane _ _ _,M.parameterLaw_consistent _ _ _⟩).quasiMeasurePreserving.ae hS
  filter_upwards [hr,ae_all_iff.mpr hc,rawSquare_row_completion M Λ hM hk hL hm S hS]
    with e hrow hcol hcompl s c hc
  have hs : (tupleParameter M (plane 1 (Fin.last 1) s e) a,c a) ∈ S :=
    (Set.ext_iff.mp (hcol s a) _).mp ⟨c,hc,rfl⟩
  rw [←parameter_cell_commute M a s e] at hs
  obtain ⟨r,hr,hrs⟩ := (Set.ext_iff.mp (hrow s) _).mpr hs
  obtain ⟨q,hq,hqa⟩ := hcompl a r hr
  refine ⟨q,hq,?_⟩
  exact exactCode_unique_slot (M.ownKernel 0) Λ (tupleParameter M) hk hm hind
    (hq.2 s) hc a ((congrFun hqa s).trans hrs)

lemma rawSquare_row_bijective (hk : 3 ≤ Fintype.card I)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p))
    (e : Arr I M.U 2) (a : I)
    (hc : ∀ r, (plane 1 0 a e,r) ∈ exactCodeSet (M.ownKernel 0) Λ (tupleParameter M) →
      ∃ q : I → I → HilbertCode (M.ownKernel 0), (e,q) ∈ rawExactSquare M Λ ∧ q a = r) :
    ∃ f : {q : I → I → HilbertCode (M.ownKernel 0) // (e,q) ∈ rawExactSquare M Λ} ≃
        {r : I → HilbertCode (M.ownKernel 0) //
          (plane 1 0 a e,r) ∈ exactCodeSet (M.ownKernel 0) Λ (tupleParameter M)},
      ∀ q, (f q).val = q.val a := by
  let f : {q : I → I → HilbertCode (M.ownKernel 0) // (e,q) ∈ rawExactSquare M Λ} →
      {r : I → HilbertCode (M.ownKernel 0) //
          (plane 1 0 a e,r) ∈ exactCodeSet (M.ownKernel 0) Λ (tupleParameter M)} :=
    fun q => ⟨q.val a,q.property.1 a⟩
  have hf : Function.Bijective f := by
    constructor
    · intro q r he
      apply Subtype.ext
      exact exactSquare_unique_cell (M.ownKernel 0) Λ (tupleParameter M)
        (fun e i => plane 1 0 i e) (fun e j => plane 1 (Fin.last 1) j e) hk hm hind
        q.property r.property a a (congrFun (congrArg Subtype.val he) a)
    · intro r
      obtain ⟨q,hq,he⟩ := hc r.val r.property
      exact ⟨⟨q,hq⟩,Subtype.ext he⟩
  exact ⟨Equiv.ofBijective f hf,fun _ => rfl⟩

lemma rawSquare_col_bijective (hk : 3 ≤ Fintype.card I)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p))
    (e : Arr I M.U 2) (s : I)
    (hc : ∀ r, (plane 1 (Fin.last 1) s e,r) ∈ exactCodeSet (M.ownKernel 0) Λ (tupleParameter M) →
      ∃ q : I → I → HilbertCode (M.ownKernel 0), (e,q) ∈ rawExactSquare M Λ ∧ (fun i => q i s) = r) :
    ∃ f : {q : I → I → HilbertCode (M.ownKernel 0) // (e,q) ∈ rawExactSquare M Λ} ≃
        {r : I → HilbertCode (M.ownKernel 0) //
          (plane 1 (Fin.last 1) s e,r) ∈ exactCodeSet (M.ownKernel 0) Λ (tupleParameter M)},
      ∀ q, (f q).val = fun i => q.val i s := by
  let f : {q : I → I → HilbertCode (M.ownKernel 0) // (e,q) ∈ rawExactSquare M Λ} →
      {r : I → HilbertCode (M.ownKernel 0) //
          (plane 1 (Fin.last 1) s e,r) ∈ exactCodeSet (M.ownKernel 0) Λ (tupleParameter M)} :=
    fun q => ⟨fun i => q.val i s,q.property.2 s⟩
  have hf : Function.Bijective f := by
    constructor
    · intro q r he
      apply Subtype.ext
      exact exactSquare_unique_cell (M.ownKernel 0) Λ (tupleParameter M)
        (fun e i => plane 1 0 i e) (fun e j => plane 1 (Fin.last 1) j e) hk hm hind
        q.property r.property s s (congrFun (congrArg Subtype.val he) s)
    · intro r
      obtain ⟨q,hq,he⟩ := hc r.val r.property
      exact ⟨⟨q,hq⟩,Subtype.ext he⟩
  exact ⟨Equiv.ofBijective f hf,fun _ => rfl⟩

lemma rawCounting_rows_preserving (hM : M.IsSaturated) (hk : 3 ≤ Fintype.card I)
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p))
    (S : Set (Arr I M.U 0 × HilbertCode (M.ownKernel 0)))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S})
    (Eπ : BorelFibreEnumeration (exactCodeSet (M.ownKernel 0) Λ (tupleParameter M)))
    (Eσ : BorelFibreEnumeration (rawExactSquare M Λ)) (a : I) :
    MeasurePreserving (fun x : Arr I M.U 2 × (I → I → HilbertCode (M.ownKernel 0)) =>
      (plane 1 0 a x.1,x.2 a)) (Eσ.measure (M.parameterLaw 2)) (Eπ.measure (M.parameterLaw 1)) := by
  apply Eσ.measurePreserving_fibrewise Eπ _ _ (plane 1 0 a)
    ⟨measurable_plane _ _ _,M.parameterLaw_consistent _ _ _⟩
    (fun x => x.2 a) ((measurable_pi_apply a).comp measurable_snd)
  filter_upwards [rawSquare_row_completion M Λ hM hk hL hm S hS] with e he
  exact rawSquare_row_bijective M Λ hk hm hind e a (he a)

lemma rawCounting_columns_preserving (hM : M.IsSaturated) (hk : 3 ≤ Fintype.card I)
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p))
    (S : Set (Arr I M.U 0 × HilbertCode (M.ownKernel 0)))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S})
    (Eπ : BorelFibreEnumeration (exactCodeSet (M.ownKernel 0) Λ (tupleParameter M)))
    (Eσ : BorelFibreEnumeration (rawExactSquare M Λ)) (s : I) :
    MeasurePreserving (fun x : Arr I M.U 2 × (I → I → HilbertCode (M.ownKernel 0)) =>
      (plane 1 (Fin.last 1) s x.1,fun i => x.2 i s))
      (Eσ.measure (M.parameterLaw 2)) (Eπ.measure (M.parameterLaw 1)) := by
  apply Eσ.measurePreserving_fibrewise Eπ _ _ (plane 1 (Fin.last 1) s)
    ⟨measurable_plane _ _ _,M.parameterLaw_consistent _ _ _⟩
    (fun x i => x.2 i s) (measurable_pi_lambda _ fun i =>
      (measurable_pi_apply s).comp ((measurable_pi_apply i).comp measurable_snd))
  filter_upwards [rawSquare_column_completion M Λ hM hk hL hm hind S hS] with e he
  exact rawSquare_col_bijective M Λ hk hm hind e s (he s)

lemma rawCounting_coordinate_preserving (hk : 3 ≤ Fintype.card I)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p))
    (S : Set (Arr I M.U 0 × HilbertCode (M.ownKernel 0)))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S})
    (E : BorelFibreEnumeration S)
    (Eπ : BorelFibreEnumeration (exactCodeSet (M.ownKernel 0) Λ (tupleParameter M))) (i : I) :
    MeasurePreserving (fun x : Arr I M.U 1 × (I → HilbertCode (M.ownKernel 0)) =>
      (tupleParameter M x.1 i,x.2 i)) (Eπ.measure (M.parameterLaw 1)) (E.measure (M.parameterLaw 0)) := by
  apply exactCounting_slot_preserving (M.ownKernel 0) Λ (tupleParameter M) hk hm hind S E Eπ _ _ i
    ⟨measurable_plane _ _ _,M.parameterLaw_consistent _ _ _⟩
  exact hS.mono (fun _ hp => hp i)

lemma exists_raw_counting_data (hM : M.IsSaturated) (hk : 3 ≤ Fintype.card I)
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p)) :
    ∃ (S : Set (Arr I M.U 0 × HilbertCode (M.ownKernel 0)))
      (E : BorelFibreEnumeration S)
      (Eπ : BorelFibreEnumeration (exactCodeSet (M.ownKernel 0) Λ (tupleParameter M)))
      (Eσ : BorelFibreEnumeration (rawExactSquare M Λ)),
      MeasurableSet S ∧
      (∀ u q, (u,q) ∈ S → q.base = u ∧ q.IsCanonical ∧ q.IsUnimodular) ∧
      (∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
        {q | (tupleParameter M p i,q) ∈ S}) ∧
      (∀ i, MeasurePreserving (fun x : Arr I M.U 1 × (I → HilbertCode (M.ownKernel 0)) =>
        (tupleParameter M x.1 i,x.2 i)) (Eπ.measure (M.parameterLaw 1)) (E.measure (M.parameterLaw 0))) ∧
      (∀ a, MeasurePreserving (fun x : Arr I M.U 2 × (I → I → HilbertCode (M.ownKernel 0)) =>
        (plane 1 0 a x.1,x.2 a)) (Eσ.measure (M.parameterLaw 2)) (Eπ.measure (M.parameterLaw 1))) ∧
      (∀ s, MeasurePreserving (fun x : Arr I M.U 2 × (I → I → HilbertCode (M.ownKernel 0)) =>
        (plane 1 (Fin.last 1) s x.1,fun i => x.2 i s))
        (Eσ.measure (M.parameterLaw 2)) (Eπ.measure (M.parameterLaw 1))) := by
  obtain ⟨S,hSm,hSb,hSs,hSe⟩ := exists_commonLocalLineGraph M hM hk Λ hL hm hind
  obtain ⟨E⟩ := separated_family_enumeration (M.ownKernel 0) S hSm (fun u q hq => (hSb u q hq).1) hSs
  obtain ⟨Eπ⟩ := exactCode_enumeration (M.ownKernel 0) Λ (tupleParameter M)
    (measurable_tupleParameter M) hk hm hind
  obtain ⟨Eσ⟩ := exactSquare_enumeration (M.ownKernel 0) Λ (tupleParameter M)
    (fun e i => plane 1 0 i e) (fun e j => plane 1 (Fin.last 1) j e)
    (measurable_tupleParameter M) (measurable_pi_lambda _ fun i => measurable_plane _ _ _)
    (measurable_pi_lambda _ fun j => measurable_plane _ _ _) hk hm hind
  exact ⟨S,E,Eπ,Eσ,hSm,hSb,hSe,
    rawCounting_coordinate_preserving M Λ hk hm hind S hSe E Eπ,
    rawCounting_rows_preserving M Λ hM hk hL hm hind S hSe Eπ Eσ,
    rawCounting_columns_preserving M Λ hM hk hL hm hind S hSe Eπ Eσ⟩
end ArrayObjects.Object.Rolled

namespace BorelFibreEnumeration

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
variable {P U Z : Type*} [MeasurableSpace P] [StandardBorelSpace P]
  [MeasurableSpace U] [StandardBorelSpace U] [MeasurableSpace Z] [StandardBorelSpace Z]
  {S : Set (U × Z)} (E : BorelFibreEnumeration S)

public def comapBase (t : P → U) (ht : Measurable t) :
    BorelFibreEnumeration {x : P × Z | (t x.1,x.2) ∈ S} where
  domain n := t ⁻¹' E.domain n
  section_ n := E.section_ n ∘ t
  measurable_domain n := ht (E.measurable_domain n)
  measurable_section n := (E.measurable_section n).comp ht
  mem n p hp := E.mem n (t p) hp
  cover p z hz := E.cover (t p) z hz
  unique p n m hn hm he := E.unique (t p) n m hn hm he

lemma ae_base (ν : Measure U) [SigmaFinite ν] {P : U → Prop} (h : ∀ᵐ u ∂ν, P u) :
    ∀ᵐ x ∂E.measure ν, P x.1 := by
  rw [measure,E.measurableEmbedding_point.ae_map_iff]
  have h' : ∀ᵐ x ∂ν.prod Measure.count, P x.1 := (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := (Measure.count : Measure ℕ))).ae h
  have hs : ∀ᵐ x ∂(ν.prod Measure.count).restrict E.indexDomain, P x.1 :=
    ae_restrict_of_ae h'
  rw [←map_comap_subtype_coe E.measurable_indexDomain] at hs
  exact (MeasurableEmbedding.subtype_coe E.measurable_indexDomain).ae_map_iff.mp hs

lemma comapBase_preserving (π : Measure P) [SigmaFinite π] (ν : Measure U) [SigmaFinite ν]
    (t : P → U) (ht : MeasurePreserving t π ν) :
    MeasurePreserving (fun x : P × Z => (t x.1,x.2)) ((E.comapBase t ht.measurable).measure π)
      (E.measure ν) := by
  apply (E.comapBase t ht.measurable).measurePreserving_fibrewise E π ν t ht
    Prod.snd measurable_snd
  exact Filter.Eventually.of_forall (fun _ => ⟨Equiv.refl _,fun _ => rfl⟩)

omit [StandardBorelSpace P] [MeasurableSpace U] [StandardBorelSpace U] in
lemma lintegral_indicator_kernel (η : Measure P) (D : Set U) (u : U)
    (g : P → ℝ≥0∞) :
    D.indicator (fun _ => ∫⁻ p, g p ∂η) u = ∫⁻ p, D.indicator (fun _ => g p) u ∂η := by
  classical
  by_cases hu : u ∈ D <;> simp [hu]

lemma parameter_conditional (μ : Measure P) [SigmaFinite μ] (ν : Measure U) [SigmaFinite ν]
    (t : P → U) (ht : MeasurePreserving t μ ν)
    (η : Kernel U P) [IsMarkovKernel η] (hη : HasCondDistrib id t η μ) :
    HasCondDistrib Prod.fst (fun x : P × Z => (t x.1,x.2))
      (η.comap (Prod.fst : U × Z → U) (@measurable_fst U Z _ ‹MeasurableSpace Z›)) ((E.comapBase t ht.measurable).measure μ) := by
  have hobs := E.comapBase_preserving μ ν t ht
  refine ⟨(hobs.measurable.prodMk measurable_fst).aemeasurable,?_⟩
  rw [hobs.map_eq]
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF (hobs.measurable.prodMk measurable_fst)]
  have hleft := (E.comapBase t ht.measurable).lintegral_measure μ
    (fun x : P × Z => F ((t x.1,x.2),x.1)) (hF.comp (hobs.measurable.prodMk measurable_fst))
  rw [hleft]
  rw [Measure.lintegral_compProd hF]
  have hg : Measurable (fun x : U × Z => ∫⁻ p, F (x,p) ∂η x.1) :=
    Measurable.lintegral_kernel_prod_right (f := fun x p => F (x,p)) hF (κ := η.comap (Prod.fst : U × Z → U) measurable_fst)
  simp only [Kernel.comap_apply]
  rw [E.lintegral_measure ν _ hg]
  let H : U × P → ℝ≥0∞ := fun up => ∑' n, (E.domain n).indicator
    (fun u => F ((u,E.section_ n u),up.2)) up.1
  have hH : Measurable H := by
    apply Measurable.tsum
    intro n
    exact ((hF.comp ((measurable_fst.prodMk ((E.measurable_section n).comp measurable_fst)).prodMk
      measurable_snd)).indicator ((E.measurable_domain n).preimage measurable_fst))
  have hpair : MeasurePreserving (fun p => (t p,p)) μ (ν ⊗ₘ η) :=
    ⟨ht.measurable.prodMk measurable_id,by simpa only [ht.map_eq,id_eq] using hη.map_eq⟩
  have he := hpair.lintegral_comp hH
  rw [Measure.lintegral_compProd hH] at he
  change (∫⁻ p, H (t p,p) ∂μ) = _
  rw [he]
  apply lintegral_congr
  intro u
  dsimp only [H]
  rw [lintegral_tsum]
  · apply tsum_congr
    intro n
    symm
    exact lintegral_indicator_kernel (η u) (E.domain n) u (fun p => F ((u,E.section_ n u),p))
  · intro n
    by_cases hu : u ∈ E.domain n
    · have hf : Measurable (fun p : P => F ((u,E.section_ n u),p)) :=
        hF.comp (measurable_const.prodMk measurable_id)
      convert hf.aemeasurable using 1
      ext p
      exact Set.indicator_of_mem hu _
    · simp only [Set.indicator_of_notMem hu]
      exact measurable_const.aemeasurable
end BorelFibreEnumeration

namespace ConditionalTransport
open MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {Ω A B C : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
  [MeasurableSpace B] [MeasurableSpace C]
  {μ : Measure Ω} [SFinite μ] {x : Ω → A} {y : Ω → B}
  {κ : Kernel A B} [IsSFiniteKernel κ]

lemma with_observation (h : HasCondDistrib y x κ μ) :
    HasCondDistrib (fun ω => (x ω,y ω)) x (Kernel.id ×ₖ κ) μ := by
  refine ⟨h.aemeasurable_fst.prodMk h.aemeasurable,?_⟩
  have hm : Measurable (fun ab : A × B => (ab.1,ab)) := measurable_fst.prodMk measurable_id
  have hmap : μ.map (fun ω => (x ω,x ω,y ω)) =
      ((μ.map x) ⊗ₘ κ).map (fun ab : A × B => (ab.1,ab)) := by
    rw [←h.map_eq, AEMeasurable.map_map_of_aemeasurable
      hm.aemeasurable h.aemeasurable]
    rfl
  rw [hmap]
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hm]
  have hf' : Measurable (fun ab : A × B => f (ab.1,ab)) := hf.comp hm
  rw [Measure.lintegral_compProd hf',
    Measure.lintegral_compProd hf]
  apply lintegral_congr
  intro a
  have hfa : Measurable (fun ab : A × B => f (a,ab)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  rw [Kernel.lintegral_id_prod hfa κ a]

lemma map_observation (h : HasCondDistrib y x κ μ) (f : A × B → C) (hf : Measurable f) :
    HasCondDistrib (fun ω => f (x ω,y ω)) x ((Kernel.id ×ₖ κ).map f) μ :=
  (with_observation h).comp_left hf
end ConditionalTransport

namespace BorelFibreEnumeration
open MeasureTheory ProbabilityTheory Set
variable {P U Z W : Type*} [MeasurableSpace P] [StandardBorelSpace P]
  [MeasurableSpace U] [StandardBorelSpace U] [MeasurableSpace Z] [StandardBorelSpace Z]
  [MeasurableSpace W] [StandardBorelSpace W]
  {S : Set (P × Z)} (E : BorelFibreEnumeration S)
  {R : Set (U × W)} (D : BorelFibreEnumeration R)

include D in
lemma parameter_conditional_of_fibrewise
    (μ : Measure P) [SigmaFinite μ] (ν : Measure U) [SigmaFinite ν]
    (t : P → U) (ht : MeasurePreserving t μ ν)
    (f : P × Z → W) (hf : Measurable f)
    (he : ∀ᵐ p ∂μ, ∃ e : {z : Z // (p,z) ∈ S} ≃ {w : W // (t p,w) ∈ R},
      ∀ z, (e z).val = f (p,z.val))
    (η : Kernel U P) [IsMarkovKernel η] (hη : HasCondDistrib id t η μ) :
    HasCondDistrib Prod.fst (fun x : P × Z => (t x.1,f x))
      (η.comap (Prod.fst : U × W → U) (@measurable_fst U W _ ‹MeasurableSpace W›))
      (E.measure μ) := by
  have hobs : MeasurePreserving (fun x : P × Z => (x.1,f x)) (E.measure μ)
      ((D.comapBase t ht.measurable).measure μ) :=
    E.measurePreserving_fibrewise (D.comapBase t ht.measurable) μ μ id
      (MeasurePreserving.id μ) f hf he
  have hp := D.comapBase_preserving μ ν t ht
  have hc := D.parameter_conditional μ ν t ht η hη
  change HasLaw _ _ _ at hc ⊢
  rw [hp.map_eq] at hc
  have hout : MeasurePreserving (fun x : P × Z => (t x.1,f x)) (E.measure μ) (D.measure ν) :=
    hp.comp hobs
  rw [hout.map_eq]
  exact hc.comp hobs.hasLaw
end BorelFibreEnumeration

namespace Kernel
open MeasureTheory ProbabilityTheory
variable {A B C D E F : Type*} [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace C] [MeasurableSpace D] [MeasurableSpace E] [MeasurableSpace F]

public def depMap (κ : ProbabilityTheory.Kernel A B) (f : A × B → C) : ProbabilityTheory.Kernel A C :=
  (ProbabilityTheory.Kernel.id ×ₖ κ).map f

public instance depMap_sfinite (κ : ProbabilityTheory.Kernel A B) [IsSFiniteKernel κ]
    (f : A × B → C) : IsSFiniteKernel (depMap κ f) := by
  unfold depMap
  infer_instance

lemma depMap_markov (κ : ProbabilityTheory.Kernel A B) [IsMarkovKernel κ] (f : A × B → C)
    (hf : Measurable f) : IsMarkovKernel (depMap κ f) := by
  unfold depMap
  exact ProbabilityTheory.Kernel.IsMarkovKernel.map _ hf

lemma depMap_apply (κ : ProbabilityTheory.Kernel A B) [IsSFiniteKernel κ]
    {f : A × B → C} (hf : Measurable f) (a : A) :
    depMap κ f a = (κ a).map (fun b => f (a,b)) := by
  rw [depMap,ProbabilityTheory.Kernel.map_apply _ hf,
    ProbabilityTheory.Kernel.prod_apply,ProbabilityTheory.Kernel.id_apply,Measure.dirac_prod,
    Measure.map_map hf measurable_prodMk_left]
  rfl

lemma depMap_comap (κ : ProbabilityTheory.Kernel A B) [IsSFiniteKernel κ]
    {f : A × B → C} (hf : Measurable f) (g : D → A) (hg : Measurable g) :
    (depMap κ f).comap g hg = depMap (κ.comap g hg) (fun db => f (g db.1,db.2)) := by
  have hfg : Measurable (fun db : D × B => f (g db.1,db.2)) :=
    hf.comp ((hg.comp measurable_fst).prodMk measurable_snd)
  ext d : 1
  rw [ProbabilityTheory.Kernel.comap_apply,depMap_apply κ hf,
    depMap_apply _ hfg,
    ProbabilityTheory.Kernel.comap_apply]

lemma depMap_prod (κ : ProbabilityTheory.Kernel A B) (η : ProbabilityTheory.Kernel A C)
    [IsSFiniteKernel κ] [IsSFiniteKernel η]
    {f : A × B → D} {g : A × C → E} (hf : Measurable f) (hg : Measurable g) :
    depMap (κ ×ₖ η) (fun x => (f (x.1,x.2.1),g (x.1,x.2.2))) =
      depMap κ f ×ₖ depMap η g := by
  have hfg : Measurable (fun x : A × (B × C) => (f (x.1,x.2.1),g (x.1,x.2.2))) :=
    (hf.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
      (hg.comp (measurable_fst.prodMk measurable_snd.snd))
  ext a : 1
  rw [depMap_apply _ hfg,
    ProbabilityTheory.Kernel.prod_apply,ProbabilityTheory.Kernel.prod_apply,
    depMap_apply _ hf,depMap_apply _ hg]
  exact (Measure.map_prod_map (κ a) (η a) (hf.comp measurable_prodMk_left)
    (hg.comp measurable_prodMk_left)).symm
end Kernel

namespace ArrayObjects.Object.Rolled
open MeasureTheory ProbabilityTheory Set
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
    (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]

public abbrev RawLabel := Arr I M.U 0 × HilbertCode (M.ownKernel 0)
public abbrev RawLabelTuple := Arr I M.U 1 × (I → HilbertCode (M.ownKernel 0))

public def rawLabelSlot (a : I) (x : RawLabelTuple M) : RawLabel M :=
  (tupleParameter M x.1 a,x.2 a)

omit [DecidableEq I] in
lemma measurable_rawLabelSlot (a : I) : Measurable (rawLabelSlot M a) :=
  ((measurable_plane _ _ _).comp measurable_fst).prodMk
    ((measurable_pi_apply a).comp measurable_snd)

public def rawMatchedLabel (a b : I) (x : RawLabel M × Arr I M.U 1) : RawLabel M :=
  (tupleParameter M x.2 b,exactMatching (M.ownKernel 0) Λ (tupleParameter M) a (x.2,x.1.2) b)

lemma measurable_rawMatchedLabel (hk : 3 ≤ Fintype.card I)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p)) (a b : I) :
    Measurable (rawMatchedLabel M Λ a b) := by
  exact ((measurable_plane _ _ _).comp measurable_snd).prodMk
    ((measurable_pi_apply b).comp ((measurable_exactMatching (M.ownKernel 0) Λ
      (tupleParameter M) (measurable_tupleParameter M) hk hm hind a).comp
      (measurable_snd.prodMk measurable_fst.snd)))

public def rawLabelTransition (a b : I) : Kernel (RawLabel M) (RawLabel M) :=
  Rokhlin.Kernel.depMap ((M.parameterCoordinateKernel a).comap Prod.fst measurable_fst)
    (rawMatchedLabel M Λ a b)

lemma rawLabelTransition_markov (hk : 3 ≤ Fintype.card I)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p)) (a b : I) :
    IsMarkovKernel (rawLabelTransition M Λ a b) :=
  Rokhlin.Kernel.depMap_markov _ _ (measurable_rawMatchedLabel M Λ hk hm hind a b)

lemma rawCounting_parameter_given_label (hk : 3 ≤ Fintype.card I)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p))
    (S : Set (Arr I M.U 0 × HilbertCode (M.ownKernel 0)))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S})
    (E : BorelFibreEnumeration S)
    (Eπ : BorelFibreEnumeration (exactCodeSet (M.ownKernel 0) Λ (tupleParameter M))) (a : I) :
    HasCondDistrib Prod.fst (rawLabelSlot M a)
      ((M.parameterCoordinateKernel a).comap (Prod.fst : RawLabel M → Arr I M.U 0)
        (@measurable_fst (Arr I M.U 0) (HilbertCode (M.ownKernel 0)) _ inferInstance))
      (Eπ.measure (M.parameterLaw 1)) := by
  have he : ∀ᵐ p ∂M.parameterLaw 1, ∃ e :
      {q : I → HilbertCode (M.ownKernel 0) //
        (p,q) ∈ exactCodeSet (M.ownKernel 0) Λ (tupleParameter M)} ≃
      {q : HilbertCode (M.ownKernel 0) // (tupleParameter M p a,q) ∈ S},
      ∀ z, (e z).val = z.val a := by
    filter_upwards [hS] with p hp
    exact ⟨exactFibreSlotEquiv (M.ownKernel 0) Λ (tupleParameter M) hk hm hind S p a
      (hp a),fun _ => rfl⟩
  have hη : HasCondDistrib id (fun p => tupleParameter M p a)
      (M.parameterCoordinateKernel a) (M.parameterLaw 1) :=
    ⟨((measurable_plane _ _ _).prodMk measurable_id).aemeasurable,
      (compProd_map_condDistrib measurable_id.aemeasurable).symm⟩
  exact Eπ.parameter_conditional_of_fibrewise E (M.parameterLaw 1) (M.parameterLaw 0)
    (fun p => tupleParameter M p a)
    ⟨measurable_plane _ _ _,M.parameterLaw_consistent _ _ _⟩
    (fun x => x.2 a) ((measurable_pi_apply a).comp measurable_snd) he
    (M.parameterCoordinateKernel a) hη

lemma rawCounting_label_transition (hk : 3 ≤ Fintype.card I)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p))
    (S : Set (Arr I M.U 0 × HilbertCode (M.ownKernel 0)))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S})
    (E : BorelFibreEnumeration S)
    (Eπ : BorelFibreEnumeration (exactCodeSet (M.ownKernel 0) Λ (tupleParameter M))) (a b : I) :
    HasCondDistrib (rawLabelSlot M b) (rawLabelSlot M a) (rawLabelTransition M Λ a b)
      (Eπ.measure (M.parameterLaw 1)) := by
  have h := ConditionalTransport.map_observation
    (rawCounting_parameter_given_label M Λ hk hm hind S hS E Eπ a)
    (rawMatchedLabel M Λ a b) (measurable_rawMatchedLabel M Λ hk hm hind a b)
  change HasLaw _ _ _ at h ⊢
  apply h.congr
  filter_upwards [Eπ.ae_mem (M.parameterLaw 1)] with v hv
  refine Prod.ext (by rfl) ?_
  refine Prod.ext (by rfl) ?_
  dsimp only [rawLabelSlot,rawMatchedLabel]
  rw [exactMatching_exact (M.ownKernel 0) Λ (tupleParameter M)
    (measurable_tupleParameter M) hk hm hind a hv]
end ArrayObjects.Object.Rolled

namespace BorelFibreEnumeration
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
variable {P Q U Z : Type*} [MeasurableSpace Q] [MeasurableSpace P] [StandardBorelSpace P]
  [MeasurableSpace U] [StandardBorelSpace U] [MeasurableSpace Z] [StandardBorelSpace Z]
  {S : Set (U × Z)} (E : BorelFibreEnumeration S)

lemma observation_conditional (μ : Measure P) [SigmaFinite μ] (ν : Measure U) [SigmaFinite ν]
    (t : P → U) (ht : MeasurePreserving t μ ν)
    (o : P → Q) (ho : Measurable o) (η : Kernel U Q) [IsMarkovKernel η] (hη : HasCondDistrib o t η μ) :
    HasCondDistrib (fun x : P × Z => o x.1) (fun x : P × Z => (t x.1,x.2))
      (η.comap (Prod.fst : U × Z → U) (@measurable_fst U Z _ ‹MeasurableSpace Z›)) ((E.comapBase t ht.measurable).measure μ) := by
  have hobs := E.comapBase_preserving μ ν t ht
  refine ⟨(hobs.measurable.prodMk (ho.comp measurable_fst)).aemeasurable,?_⟩
  rw [hobs.map_eq]
  apply Measure.ext_of_lintegral
  intro F hF
  have hjoint : Measurable (fun x : P × Z => ((t x.1,x.2),o x.1)) :=
    hobs.measurable.prodMk (ho.comp measurable_fst)
  rw [lintegral_map hF hjoint]
  have hleft := (E.comapBase t ht.measurable).lintegral_measure μ
    (fun x : P × Z => F ((t x.1,x.2),o x.1)) (hF.comp (hobs.measurable.prodMk (ho.comp measurable_fst)))
  rw [hleft]
  rw [Measure.lintegral_compProd hF]
  have hg : Measurable (fun x : U × Z => ∫⁻ p, F (x,p) ∂η x.1) :=
    Measurable.lintegral_kernel_prod_right (f := fun x p => F (x,p)) hF (κ := η.comap (Prod.fst : U × Z → U) measurable_fst)
  simp only [Kernel.comap_apply]
  rw [E.lintegral_measure ν _ hg]
  let H : U × Q → ℝ≥0∞ := fun up => ∑' n, (E.domain n).indicator
    (fun u => F ((u,E.section_ n u),up.2)) up.1
  have hH : Measurable H := by
    apply Measurable.tsum
    intro n
    exact ((hF.comp ((measurable_fst.prodMk ((E.measurable_section n).comp measurable_fst)).prodMk
      measurable_snd)).indicator ((E.measurable_domain n).preimage measurable_fst))
  have hpair : MeasurePreserving (fun p => (t p,o p)) μ (ν ⊗ₘ η) :=
    ⟨ht.measurable.prodMk ho,by simpa only [ht.map_eq] using hη.map_eq⟩
  have he := hpair.lintegral_comp hH
  rw [Measure.lintegral_compProd hH] at he
  change (∫⁻ p, H (t p,o p) ∂μ) = _
  rw [he]
  apply lintegral_congr
  intro u
  dsimp only [H]
  rw [lintegral_tsum]
  · apply tsum_congr
    intro n
    symm
    exact lintegral_indicator_kernel (η u) (E.domain n) u (fun p => F ((u,E.section_ n u),p))
  · intro n
    by_cases hu : u ∈ E.domain n
    · have hf : Measurable (fun p : Q => F ((u,E.section_ n u),p)) :=
        hF.comp (measurable_const.prodMk measurable_id)
      convert hf.aemeasurable using 1
      ext p
      exact Set.indicator_of_mem hu _
    · simp only [Set.indicator_of_notMem hu]
      exact measurable_const.aemeasurable
end BorelFibreEnumeration

section
open MeasureTheory ProbabilityTheory Set
namespace BorelFibreEnumeration
variable {P Q U Z W : Type*} [MeasurableSpace Q] [MeasurableSpace P] [StandardBorelSpace P]
  [MeasurableSpace U] [StandardBorelSpace U] [MeasurableSpace Z] [StandardBorelSpace Z]
  [MeasurableSpace W] [StandardBorelSpace W]
  {S : Set (P × Z)} (E : BorelFibreEnumeration S)
  {R : Set (U × W)} (D : BorelFibreEnumeration R)

include D in
lemma observation_conditional_of_fibrewise
    (μ : Measure P) [SigmaFinite μ] (ν : Measure U) [SigmaFinite ν]
    (t : P → U) (ht : MeasurePreserving t μ ν)
    (f : P × Z → W) (hf : Measurable f)
    (he : ∀ᵐ p ∂μ, ∃ e : {z : Z // (p,z) ∈ S} ≃ {w : W // (t p,w) ∈ R},
      ∀ z, (e z).val = f (p,z.val))
    (o : P → Q) (ho : Measurable o) (η : Kernel U Q) [IsMarkovKernel η] (hη : HasCondDistrib o t η μ) :
    HasCondDistrib (fun x : P × Z => o x.1) (fun x : P × Z => (t x.1,f x))
      (η.comap (Prod.fst : U × W → U) (@measurable_fst U W _ ‹MeasurableSpace W›))
      (E.measure μ) := by
  have hobs : MeasurePreserving (fun x : P × Z => (x.1,f x)) (E.measure μ)
      ((D.comapBase t ht.measurable).measure μ) :=
    E.measurePreserving_fibrewise (D.comapBase t ht.measurable) μ μ id
      (MeasurePreserving.id μ) f hf he
  have hp := D.comapBase_preserving μ ν t ht
  have hc := D.observation_conditional μ ν t ht o ho η hη
  change HasLaw _ _ _ at hc ⊢
  rw [hp.map_eq] at hc
  have hout : MeasurePreserving (fun x : P × Z => (t x.1,f x)) (E.measure μ) (D.measure ν) :=
    hp.comp hobs
  rw [hout.map_eq]
  exact hc.comp hobs.hasLaw
end BorelFibreEnumeration

namespace ArrayObjects.Object.Rolled
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
    (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]
public abbrev RawLabelSquare := Arr I M.U 2 × (I → I → HilbertCode (M.ownKernel 0))
public def rawLabelRow (a : I) (x : RawLabelSquare M) : RawLabelTuple M := (plane 1 0 a x.1,x.2 a)
omit [DecidableEq I] in
lemma measurable_rawLabelRow (a : I) : Measurable (rawLabelRow M a) :=
  ((measurable_plane _ _ _).comp measurable_fst).prodMk
    ((measurable_pi_apply a).comp measurable_snd)

public def rawLabelColumn (s : I) (x : RawLabelSquare M) : RawLabelTuple M :=
  (plane 1 (Fin.last 1) s x.1,fun a => x.2 a s)
omit [DecidableEq I] in
lemma measurable_rawLabelColumn (s : I) : Measurable (rawLabelColumn M s) :=
  ((measurable_plane _ _ _).comp measurable_fst).prodMk
    (measurable_pi_lambda _ fun a => (measurable_pi_apply s).comp
      ((measurable_pi_apply a).comp measurable_snd))

lemma rawCounting_parameter_pair_given_row (hM : M.IsSaturated) (hk : 3 ≤ Fintype.card I)
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p))
    (S : Set (Arr I M.U 0 × HilbertCode (M.ownKernel 0)))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S})
    (Eπ : BorelFibreEnumeration (exactCodeSet (M.ownKernel 0) Λ (tupleParameter M)))
    (Eσ : BorelFibreEnumeration (rawExactSquare M Λ)) (a s t : I) (hst : s ≠ t) :
    HasCondDistrib (fun x : RawLabelSquare M =>
      (plane 1 (Fin.last 1) s x.1,plane 1 (Fin.last 1) t x.1))
      (rawLabelRow M a)
      (((M.parameterCoordinateKernel a).comap (plane 0 0 s) (measurable_plane _ _ _) ×ₖ
        (M.parameterCoordinateKernel a).comap (plane 0 0 t) (measurable_plane _ _ _)).comap
          (Prod.fst : RawLabelTuple M → Arr I M.U 1)
          (@measurable_fst (Arr I M.U 1) (I → HilbertCode (M.ownKernel 0)) _ inferInstance)) (Eσ.measure (M.parameterLaw 2)) := by
  have he := (rawSquare_row_completion M Λ hM hk hL hm S hS).mono
    (fun e he => rawSquare_row_bijective M Λ hk hm hind e a (he a))
  exact Eσ.observation_conditional_of_fibrewise Eπ _ _ (plane 1 0 a)
    ⟨measurable_plane _ _ _,M.parameterLaw_consistent _ _ _⟩
    (fun x => x.2 a) ((measurable_pi_apply a).comp measurable_snd) he
    (fun e => (plane 1 (Fin.last 1) s e,plane 1 (Fin.last 1) t e))
    ((measurable_plane _ _ _).prodMk (measurable_plane _ _ _)) _
    (parameter_pair_geometry M hM hk a s t hst)

lemma rawCounting_target_pair_given_row (hM : M.IsSaturated) (hk : 3 ≤ Fintype.card I)
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p))
    (S : Set (Arr I M.U 0 × HilbertCode (M.ownKernel 0)))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S})
    (Eπ : BorelFibreEnumeration (exactCodeSet (M.ownKernel 0) Λ (tupleParameter M)))
    (Eσ : BorelFibreEnumeration (rawExactSquare M Λ)) (a b s t : I) (hst : s ≠ t) :
    HasCondDistrib (fun x : RawLabelSquare M =>
      (rawLabelSlot M s (rawLabelRow M b x),rawLabelSlot M t (rawLabelRow M b x)))
      (rawLabelRow M a)
      ((rawLabelTransition M Λ a b).comap (rawLabelSlot M s) (measurable_rawLabelSlot M s) ×ₖ
       (rawLabelTransition M Λ a b).comap (rawLabelSlot M t) (measurable_rawLabelSlot M t))
      (Eσ.measure (M.parameterLaw 2)) := by
  let κ := (M.parameterCoordinateKernel a).comap (Prod.fst : RawLabel M → Arr I M.U 0)
    (@measurable_fst (Arr I M.U 0) (HilbertCode (M.ownKernel 0)) _ inferInstance)
  let fs : RawLabelTuple M × Arr I M.U 1 → RawLabel M :=
    fun x => rawMatchedLabel M Λ a b (rawLabelSlot M s x.1,x.2)
  let ft : RawLabelTuple M × Arr I M.U 1 → RawLabel M :=
    fun x => rawMatchedLabel M Λ a b (rawLabelSlot M t x.1,x.2)
  have hfs : Measurable fs := (measurable_rawMatchedLabel M Λ hk hm hind a b).comp
    (((measurable_rawLabelSlot M s).comp measurable_fst).prodMk measurable_snd)
  have hft : Measurable ft := (measurable_rawMatchedLabel M Λ hk hm hind a b).comp
    (((measurable_rawLabelSlot M t).comp measurable_fst).prodMk measurable_snd)
  have hpair : Measurable (fun x : RawLabelTuple M × (Arr I M.U 1 × Arr I M.U 1) =>
      (fs (x.1,x.2.1),ft (x.1,x.2.2))) :=
    (hfs.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
      (hft.comp (measurable_fst.prodMk measurable_snd.snd))
  have hbase := rawCounting_parameter_pair_given_row M Λ hM hk hL hm hind S hS Eπ Eσ a s t hst
  have hker : (((M.parameterCoordinateKernel a).comap (plane 0 0 s) (measurable_plane _ _ _) ×ₖ
        (M.parameterCoordinateKernel a).comap (plane 0 0 t) (measurable_plane _ _ _)).comap
          (Prod.fst : RawLabelTuple M → Arr I M.U 1)
            (@measurable_fst (Arr I M.U 1) (I → HilbertCode (M.ownKernel 0)) _ inferInstance)) =
      κ.comap (rawLabelSlot M s) (measurable_rawLabelSlot M s) ×ₖ
      κ.comap (rawLabelSlot M t) (measurable_rawLabelSlot M t) := by
    ext x : 1
    simp only [Kernel.comap_apply,Kernel.prod_apply,κ,rawLabelSlot,tupleParameter]
  rw [hker] at hbase
  have h := ConditionalTransport.map_observation hbase _ hpair
  change HasCondDistrib _ _ (Rokhlin.Kernel.depMap _ _) _ at h
  rw [Rokhlin.Kernel.depMap_prod _ _ hfs hft] at h
  have hs := Rokhlin.Kernel.depMap_comap κ
    (measurable_rawMatchedLabel M Λ hk hm hind a b) (rawLabelSlot M s) (measurable_rawLabelSlot M s)
  have ht := Rokhlin.Kernel.depMap_comap κ
    (measurable_rawMatchedLabel M Λ hk hm hind a b) (rawLabelSlot M t) (measurable_rawLabelSlot M t)
  change (rawLabelTransition M Λ a b).comap _ _ = Rokhlin.Kernel.depMap _ fs at hs
  change (rawLabelTransition M Λ a b).comap _ _ = Rokhlin.Kernel.depMap _ ft at ht
  rw [←hs,←ht] at h
  change HasLaw _ _ _ at h ⊢
  apply h.congr
  filter_upwards [Eσ.ae_mem (M.parameterLaw 2)] with x hx
  refine Prod.ext (by rfl) ?_
  dsimp only [fs,ft,rawMatchedLabel,rawLabelSlot,rawLabelRow]
  rw [exactMatching_exact (M.ownKernel 0) Λ (tupleParameter M)
      (measurable_tupleParameter M) hk hm hind a (hx.2 s),
    exactMatching_exact (M.ownKernel 0) Λ (tupleParameter M)
      (measurable_tupleParameter M) hk hm hind a (hx.2 t)]
  rw [parameter_cell_commute M b s x.1,parameter_cell_commute M b t x.1]
end ArrayObjects.Object.Rolled
end

namespace SigmaFiniteConditional
open MeasureTheory ProbabilityTheory
variable {Ω A B : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
  {μ : Measure Ω} [SigmaFinite μ] {x : Ω → A} {y : Ω → B}
  {κ : Kernel A B} [IsMarkovKernel κ]

omit [SigmaFinite μ] in
lemma sigmaFinite_trim (hx : Measurable x) [hσ : SigmaFinite (μ.map x)] :
    SigmaFinite (μ.trim hx.comap_le) := by
  rw [←map_trim_comap hx] at hσ
  exact SigmaFinite.of_map _ (Measurable.of_comap_le (le_refl _)).aemeasurable hσ

lemma condExp_of_kernel (hx : Measurable x) [SigmaFinite (μ.map x)]
    (h : HasCondDistrib y x κ μ) (g : B → ℂ) (hg : StronglyMeasurable g)
    (hgi : Integrable (fun ω => g (y ω)) μ) :
    μ[(fun ω => g (y ω)) | MeasurableSpace.comap x inferInstance] =ᵐ[μ]
      (fun ω => ∫ b, g b ∂κ (x ω)) := by
  let := sigmaFinite_trim (μ := μ) hx
  have hm : StronglyMeasurable (fun a => ∫ b, g b ∂κ a) := hg.integral_kernel
  have hj : Integrable (fun ab : A × B => g ab.2) ((μ.map x) ⊗ₘ κ) := by
    rw [←h.map_eq]
    exact (integrable_map_measure (hg.comp_measurable measurable_snd).aestronglyMeasurable
      h.aemeasurable).mpr hgi
  have hi : Integrable (fun a => ∫ b, g b ∂κ a) (μ.map x) := by
    exact hj.integral_compProd
  have hix : Integrable (fun ω => ∫ b, g b ∂κ (x ω)) μ :=
    (integrable_map_measure hm.aestronglyMeasurable hx.aemeasurable).mp hi
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hx.comap_le hgi
    (fun _ _ _ => hix.integrableOn) _
    ((hm.comp_measurable (Measurable.of_comap_le le_rfl)).aestronglyMeasurable)
  rintro _ ⟨s,hs,rfl⟩ _
  rw [←setIntegral_map hs hm.aestronglyMeasurable hx.aemeasurable]
  have he := Measure.setIntegral_compProd hs MeasurableSet.univ hj.integrableOn
  simp only [Measure.restrict_univ] at he
  rw [←he,←h.map_eq]
  have hgm : AEStronglyMeasurable (fun ab : A × B => g ab.2)
      (μ.map (fun ω => (x ω,y ω))) := (hg.comp_measurable measurable_snd).aestronglyMeasurable
  rw [setIntegral_map (hs.prod MeasurableSet.univ) hgm h.aemeasurable]
  have hset : (fun ω => (x ω,y ω)) ⁻¹' (s ×ˢ Set.univ) = x ⁻¹' s := by
    ext ω
    simp
  rw [hset]
end SigmaFiniteConditional

namespace JoiningOperator
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal


section
variable {Ω X Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure Ω} [SigmaFinite μ] {ν : Measure X} [SigmaFinite ν]
  {ρ : Measure Y} {τ : Measure Z} [SigmaFinite τ]
  {x : Ω → X} {y : Ω → Y} {z : X → Z}

omit [SigmaFinite μ] in
lemma operator_ae_eq_condExp_integrable
    (hx : MeasurePreserving x μ ν) (hy : MeasurePreserving y μ ρ)
    (g : Lp ℂ 2 ρ) (hgi : Integrable (g : Y → ℂ) ρ) :
    (fun ω => operator hx hy g (x ω)) =ᵐ[μ]
      μ[(fun ω => g (y ω)) | MeasurableSpace.comap x inferInstance] := by
  have hσ : SigmaFinite (μ.map x) := by rw [hx.map_eq]; infer_instance
  let := SigmaFiniteConditional.sigmaFinite_trim (μ := μ) hx.measurable
  have hp := pull_adjoint_projection hx (pull hy g)
  have hi : Integrable (pull hy g : Ω → ℂ) μ :=
    ((hy.integrable_comp g.1.stronglyMeasurable.aestronglyMeasurable).mpr hgi).congr (Lp.coeFn_compMeasurePreserving g hy).symm
  have hc := (Lp.memLp (pull hy g)).condExpL2_ae_eq_condExp' (𝕜 := ℂ) hx.measurable.comap_le hi
  rw [Lp.toLp_coeFn, ←hp] at hc
  exact (Lp.coeFn_compMeasurePreserving (operator hx hy g) hx).symm.trans
    (hc.trans (condExp_congr_ae (Lp.coeFn_compMeasurePreserving g hy)))

lemma screened_operator_integrable
    (hx : MeasurePreserving x μ ν) (hy : MeasurePreserving y μ ρ)
    (hz : MeasurePreserving z ν τ) {κ : Kernel Z Y} [IsMarkovKernel κ]
    (h : HasCondDistrib y x (κ.comap z hz.measurable) μ)
    (g : Lp ℂ 2 ρ) (hgi : Integrable (g : Y → ℂ) ρ) :
    operator hx hy g = (pull hz ∘L operator (hz.comp hx) hy) g := by
  have hσx : SigmaFinite (μ.map x) := by rw [hx.map_eq]; infer_instance
  have hσz : SigmaFinite (μ.map (z ∘ x)) := by rw [(hz.comp hx).map_eq]; infer_instance
  apply (Lp.compMeasurePreservingₗᵢ ℂ x hx).injective
  change pull hx (operator hx hy g) = (pull hx ∘L pull hz) (operator (hz.comp hx) hy g)
  rw [←pull_comp]
  apply Lp.ext
  have hi : Integrable (fun ω => g (y ω)) μ := (hy.integrable_comp g.1.stronglyMeasurable.aestronglyMeasurable).mpr hgi
  have hce := (SigmaFiniteConditional.condExp_of_kernel hx.measurable h g
    g.1.stronglyMeasurable hi).trans
    (SigmaFiniteConditional.condExp_of_kernel (hz.measurable.comp hx.measurable)
      h.comp_right g g.1.stronglyMeasurable hi).symm
  exact (Lp.coeFn_compMeasurePreserving _ hx).trans
    ((operator_ae_eq_condExp_integrable hx hy g hgi).trans
      (hce.trans ((operator_ae_eq_condExp_integrable (hz.comp hx) hy g hgi).symm.trans
        (Lp.coeFn_compMeasurePreserving _ (hz.comp hx)).symm)))

theorem screened_operator_sigmaFinite
    (hx : MeasurePreserving x μ ν) (hy : MeasurePreserving y μ ρ)
    (hz : MeasurePreserving z ν τ) {κ : Kernel Z Y} [IsMarkovKernel κ]
    (h : HasCondDistrib y x (κ.comap z hz.measurable) μ) :
    operator hx hy = pull hz ∘L operator (hz.comp hx) hy := by
  apply ContinuousLinearMap.ext
  apply Lp.induction (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (fun g => operator hx hy g = (pull hz ∘L operator (hz.comp hx) hy) g)
  · intro c s hs hμs
    apply screened_operator_integrable hx hy hz h
    change Integrable (indicatorConstLp 2 hs hμs.ne c : Y → ℂ) ρ
    apply Integrable.congr _ (indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := c)).symm
    exact (integrable_indicator_iff hs).mpr (integrableOn_const (C := c) hμs.ne)
  · intro f g hf hg hfg hF hG
    simp only [map_add,hF,hG]
  · exact isClosed_eq (operator hx hy).continuous
      (pull hz ∘L operator (hz.comp hx) hy).continuous
end
section

variable {Ω R X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace R]
  [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure Ω} [SigmaFinite μ] {σ : Measure R} [SigmaFinite σ]
  {ν : Measure X} {ρ : Measure Y}
  {r : Ω → R} {x : Ω → X} {y : Ω → Y}
  {κ : Kernel R X} {η : Kernel R Y} [IsMarkovKernel κ] [IsMarkovKernel η]

lemma product_operator_inner_integrable
    (hr : MeasurePreserving r μ σ) (hx : MeasurePreserving x μ ν)
    (hy : MeasurePreserving y μ ρ) (h : HasCondDistrib (fun ω => (x ω,y ω)) r (κ ×ₖ η) μ)
    (f : Lp ℂ 2 ν) (g : Lp ℂ 2 ρ)
    (hfi : Integrable (f : X → ℂ) ν) (hgi : Integrable (g : Y → ℂ) ρ) :
    inner ℂ f (operator hx hy g) =
      inner ℂ (operator hr hx f) (operator hr hy g) := by
  have hσ : SigmaFinite (μ.map r) := by rw [hr.map_eq]; infer_instance
  have hf : HasCondDistrib x r κ μ := by simpa using h.fst
  have hg : HasCondDistrib y r η μ := by simpa using h.snd
  have hfx : Integrable (fun ω => f (x ω)) μ :=
    (hx.integrable_comp f.1.stronglyMeasurable.aestronglyMeasurable).mpr hfi
  have hgy : Integrable (fun ω => g (y ω)) μ :=
    (hy.integrable_comp g.1.stronglyMeasurable.aestronglyMeasurable).mpr hgi
  have hef := (operator_ae_eq_condExp_integrable hr hx f hfi).trans
    (SigmaFiniteConditional.condExp_of_kernel hr.measurable hf f f.1.stronglyMeasurable hfx)
  have heg := (operator_ae_eq_condExp_integrable hr hy g hgi).trans
    (SigmaFiniteConditional.condExp_of_kernel hr.measurable hg g g.1.stronglyMeasurable hgy)
  let F : R × (X × Y) → ℂ := fun u => inner ℂ (f u.2.1) (g u.2.2)
  have hFm : StronglyMeasurable F :=
    (f.1.stronglyMeasurable.comp_measurable measurable_snd.fst).inner
      (g.1.stronglyMeasurable.comp_measurable measurable_snd.snd)
  have hi : Integrable (fun ω => inner ℂ (f (x ω)) (g (y ω))) μ := by
    apply (L2.integrable_inner (pull hx f) (pull hy g)).congr
    filter_upwards [Lp.coeFn_compMeasurePreserving f hx,Lp.coeFn_compMeasurePreserving g hy]
      with ω h1 h2
    change inner ℂ (Lp.compMeasurePreserving x hx f ω)
      (Lp.compMeasurePreserving y hy g ω) = _
    rw [h1,h2]
    rfl
  have hFi : Integrable F ((μ.map r) ⊗ₘ (κ ×ₖ η)) := by
    rw [←h.map_eq]
    exact (integrable_map_measure hFm.aestronglyMeasurable h.aemeasurable).mpr hi
  rw [inner_operator]
  calc
    (∫ ω, inner ℂ (f (x ω)) (g (y ω)) ∂μ) = ∫ u, F u ∂(μ.map r) ⊗ₘ (κ ×ₖ η) :=
      h.integral_comp hFm.aestronglyMeasurable
    _ = ∫ u, inner ℂ (∫ z, f z ∂κ u) (∫ z, g z ∂η u) ∂μ.map r := by
      rw [Measure.integral_compProd hFi]
      apply integral_congr_ae
      filter_upwards [] with u
      simp only [F,Kernel.prod_apply,RCLike.inner_apply]
      simp_rw [mul_comm (g _) _]
      rw [integral_prod_mul (μ := κ u) (ν := η u)
        (fun z => starRingEnd ℂ (f z)) (fun z => g z),integral_conj]
      exact mul_comm _ _
    _ = ∫ ω, inner ℂ (∫ z, f z ∂κ (r ω)) (∫ z, g z ∂η (r ω)) ∂μ := by
      apply integral_map hr.aemeasurable
      exact ((f.1.stronglyMeasurable.integral_kernel).inner
        (g.1.stronglyMeasurable.integral_kernel)).aestronglyMeasurable
    _ = ∫ ω, inner ℂ (operator hr hx f (r ω)) (operator hr hy g (r ω)) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hef,heg] with ω h1 h2
      rw [h1,h2]
    _ = inner ℂ (operator hr hx f) (operator hr hy g) := by
      rw [L2.inner_def]
      exact hr.hasLaw.integral_comp (f := fun u =>
        inner ℂ (operator hr hx f u) (operator hr hy g u))
        (((operator hr hx f).1.stronglyMeasurable).inner (𝕜 := ℂ)
          (operator hr hy g).1.stronglyMeasurable).aestronglyMeasurable

lemma indicator_integrable {A : Type*} [MeasurableSpace A] (ζ : Measure A)
    (s : Set A) (hs : MeasurableSet s) (hζ : ζ s < ∞) (c : ℂ) :
    Integrable (indicatorConstLp 2 hs hζ.ne c : A → ℂ) ζ := by
  apply Integrable.congr _ (indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hζ.ne) (c := c)).symm
  exact (integrable_indicator_iff hs).mpr (integrableOn_const (C := c) hζ.ne)

theorem product_operator
    (hr : MeasurePreserving r μ σ) (hx : MeasurePreserving x μ ν)
    (hy : MeasurePreserving y μ ρ) (h : HasCondDistrib (fun ω => (x ω,y ω)) r (κ ×ₖ η) μ) :
    operator hx hy = (operator hr hx).adjoint ∘L operator hr hy := by
  have htest (g : Lp ℂ 2 ρ) (hgi : Integrable (g : Y → ℂ) ρ) (f : Lp ℂ 2 ν) :
      inner ℂ f (operator hx hy g) = inner ℂ (operator hr hx f) (operator hr hy g) := by
    apply Lp.induction (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (fun f => inner ℂ f (operator hx hy g) = inner ℂ (operator hr hx f) (operator hr hy g))
    · intro d t ht hν
      exact product_operator_inner_integrable hr hx hy h _ g (indicator_integrable ν t ht hν d) hgi
    · intro f₁ f₂ hf₁ hf₂ hfg h1 h2
      simp only [map_add,inner_add_left,h1,h2]
    · exact isClosed_eq (continuous_id.inner continuous_const)
        ((operator hr hx).continuous.inner continuous_const)
  have hi : ∀ (f : Lp ℂ 2 ν) (g : Lp ℂ 2 ρ),
      inner ℂ f (operator hx hy g) = inner ℂ (operator hr hx f) (operator hr hy g) := by
    intro f
    apply Lp.induction (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (fun g => inner ℂ f (operator hx hy g) = inner ℂ (operator hr hx f) (operator hr hy g))
    · intro c s hs hρ
      exact htest _ (indicator_integrable ρ s hs hρ c) f
    · intro g₁ g₂ hg₁ hg₂ hfg h1 h2
      simp only [map_add,inner_add_right,h1,h2]
    · exact isClosed_eq (continuous_const.inner (operator hx hy).continuous)
        (continuous_const.inner (operator hr hy).continuous)
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_left ℂ
  intro f
  rw [ContinuousLinearMap.comp_apply,adjoint_inner_right]
  exact hi f g

end

variable {Ω P Z I : Type*} [MeasurableSpace Ω] [MeasurableSpace P] [MeasurableSpace Z]
  {μ : Measure Ω} [SigmaFinite μ] {π : Measure P} [SigmaFinite π]
  {ξ : Measure Z} [SigmaFinite ξ]

lemma operator_congr {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {μ₁ : Measure A} {μ₂ : Measure B} {μ₃ : Measure C}
    {f f' : A → B} {g g' : A → C}
    (hf : MeasurePreserving f μ₁ μ₂) (hg : MeasurePreserving g μ₁ μ₃)
    (hf' : MeasurePreserving f' μ₁ μ₂) (hg' : MeasurePreserving g' μ₁ μ₃)
    (he : f = f') (he' : g = g') : operator hf hg = operator hf' hg' := by
  subst f'; subst g'; rfl

lemma square_operator (row col : I → Ω → P) (slot : I → P → Z)
    (hr : ∀ a, MeasurePreserving (row a) μ π)
    (hc : ∀ s, MeasurePreserving (col s) μ π)
    (hq : ∀ i, MeasurePreserving (slot i) π ξ)
    (hcomm : ∀ a s, slot s ∘ row a = slot a ∘ col s)
    (a b s t : I) (K : Kernel Z Z) [IsMarkovKernel K]
    (h : HasCondDistrib (fun ω => (slot s (row b ω),slot t (row b ω))) (row a)
      (K.comap (slot s) (hq s).measurable ×ₖ K.comap (slot t) (hq t).measurable) μ) :
    operator (hq s) (hq t) = (operator (hq a) (hq b)).adjoint ∘L
      operator (hq s) (hq t) ∘L operator (hq a) (hq b) := by
  have hscreen (j : I)
      (hj : HasCondDistrib (slot j ∘ row b) (row a) (K.comap (slot j) (hq j).measurable) μ) :
      operator (hr a) ((hq j).comp (hr b)) = pull (hq j) ∘L operator (hq a) (hq b) := by
    rw [screened_operator_sigmaFinite (hr a) ((hq j).comp (hr b)) (hq j) hj]
    have hcol := operator_congr ((hq j).comp (hr a)) ((hq j).comp (hr b))
      ((hq a).comp (hc j)) ((hq b).comp (hc j)) (hcomm a j) (hcomm b j)
    rw [hcol,operator_pullback (hc j) (hq a) (hq b)]
  have hfst : HasCondDistrib (slot s ∘ row b) (row a) (K.comap (slot s) (hq s).measurable) μ :=
    by simpa only [Kernel.fst_prod, Function.comp_def] using h.fst
  have hsnd : HasCondDistrib (slot t ∘ row b) (row a) (K.comap (slot t) (hq t).measurable) μ :=
    by simpa only [Kernel.snd_prod, Function.comp_def] using h.snd
  have hp := product_operator (hr a) ((hq s).comp (hr b)) ((hq t).comp (hr b)) h
  rw [operator_pullback (hr b) (hq s) (hq t),hscreen s hfst,hscreen t hsnd] at hp
  apply hp.trans
  simp only [adjoint_comp,comp_assoc]
  rfl

end JoiningOperator

namespace ArrayObjects.Object.Rolled

open ContinuousLinearMap MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace

section RawLabelCells
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
    (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]

omit [DecidableEq I] in
lemma rawLabel_cell_commute (a s : I) :
    rawLabelSlot M s ∘ rawLabelRow M a = rawLabelSlot M a ∘ rawLabelColumn M s := by
  funext x
  exact Prod.ext (parameter_cell_commute M a s x.1) rfl

lemma rawCounting_square_operator (hM : M.IsSaturated) (hk : 3 ≤ Fintype.card I)
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p))
    (S : Set (RawLabel M))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S})
    (E : BorelFibreEnumeration S)
    (Eπ : BorelFibreEnumeration (exactCodeSet (M.ownKernel 0) Λ (tupleParameter M)))
    (Eσ : BorelFibreEnumeration (rawExactSquare M Λ)) (a b s t : I) (hst : s ≠ t) :
    let hq := rawCounting_coordinate_preserving M Λ hk hm hind S hS E Eπ
    JoiningOperator.operator (hq s) (hq t) =
      (JoiningOperator.operator (hq a) (hq b)).adjoint ∘L
        JoiningOperator.operator (hq s) (hq t) ∘L
          JoiningOperator.operator (hq a) (hq b) := by
  let := rawLabelTransition_markov M Λ hk hm hind a b
  exact JoiningOperator.square_operator (rawLabelRow M) (rawLabelColumn M) (rawLabelSlot M)
    (rawCounting_rows_preserving M Λ hM hk hL hm hind S hS Eπ Eσ)
    (rawCounting_columns_preserving M Λ hM hk hL hm hind S hS Eπ Eσ)
    (rawCounting_coordinate_preserving M Λ hk hm hind S hS E Eπ)
    (rawLabel_cell_commute M) a b s t (rawLabelTransition M Λ a b)
    (rawCounting_target_pair_given_row M Λ hM hk hL hm hind S hS Eπ Eσ a b s t hst)
end RawLabelCells


universe u
variable {I : Type u} [Fintype I] [retained13 : DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
    (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]

omit [DecidableEq I] in
lemma ownKernel_tuple_time_preserving : ∀ᵐ p ∂M.parameterLaw 1, ∀ i,
    MeasurePreserving (amap M.timeY 0) (M.ownKernel 0 (tupleParameter M p i))
      (M.ownKernel 0 (amap M.timeU 0 (tupleParameter M p i))) := by
  apply ae_all_iff.mpr
  intro i
  exact (show MeasurePreserving (plane 0 0 i) (M.parameterLaw 1) (M.parameterLaw 0) from
    ⟨measurable_plane _ _ _,M.parameterLaw_consistent _ _ _⟩).quasiMeasurePreserving.ae
      (M.ownKernel_time_preserving 0)

public def rawLabelTime (z : RawLabel M) : RawLabel M :=
  (amap M.timeU 0 z.1,HilbertCode.transport (amap M.timeU 0) (amapEquiv M.timeY 0) z.2)
public def rawLabelTimeInv (z : RawLabel M) : RawLabel M :=
  (amap M.timeU.symm 0 z.1,HilbertCode.transport (amap M.timeU.symm 0) (amapEquiv M.timeY.symm 0) z.2)
public def rawLabelTupleTime (z : RawLabelTuple M) : RawLabelTuple M :=
  (amap M.timeU 1 z.1,fun i => HilbertCode.transport (amap M.timeU 0) (amapEquiv M.timeY 0) (z.2 i))

omit [DecidableEq I] in
lemma measurable_rawLabelTime : Measurable (rawLabelTime M) :=
  ((measurable_amap M.timeU.measurable 0).comp measurable_fst).prodMk
    ((HilbertCode.measurable_transport _ (measurable_amap M.timeU.measurable 0) _).comp measurable_snd)

omit [DecidableEq I] in
lemma measurable_rawLabelTimeInv : Measurable (rawLabelTimeInv M) :=
  ((measurable_amap M.timeU.symm.measurable 0).comp measurable_fst).prodMk
    ((HilbertCode.measurable_transport _ (measurable_amap M.timeU.symm.measurable 0) _).comp measurable_snd)

omit [DecidableEq I] in
lemma measurable_rawLabelTupleTime : Measurable (rawLabelTupleTime M) :=
  ((measurable_amap M.timeU.measurable 1).comp measurable_fst).prodMk
    (measurable_pi_lambda _ fun i => (HilbertCode.measurable_transport _
      (measurable_amap M.timeU.measurable 0) _).comp ((measurable_pi_apply i).comp measurable_snd))

omit [DecidableEq I] in
lemma localGraph_time_equiv (i : I)
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (S : Set (RawLabel M))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S}) :
    ∀ᵐ u ∂M.parameterLaw 0,
      ∃ e : {q // (u,q) ∈ S} ≃ {q // (amap M.timeU 0 u,q) ∈ S},
        ∀ q, (e q).val = HilbertCode.transport (amap M.timeU 0) (amapEquiv M.timeY 0) q.val := by
  have hp : ∀ᵐ p ∂M.parameterLaw 1,
      ∃ e : {q // (tupleParameter M p i,q) ∈ S} ≃
        {q // (amap M.timeU 0 (tupleParameter M p i),q) ∈ S},
        ∀ q, (e q).val = HilbertCode.transport (amap M.timeU 0) (amapEquiv M.timeY 0) q.val := by
    filter_upwards [ownKernel_tuple_time_preserving M,goodTuple_time_preserving M Λ hL,hS,
      (M.parameterLaw_invariant 1).quasiMeasurePreserving.ae hS] with p hk hΛ h1 h2
    refine ⟨localGraphTimeEquiv (M.ownKernel 0) Λ (tupleParameter M) (amapEquiv M.timeU 0)
      (amapEquiv M.timeY 0) p (amap M.timeU 1 p) (tupleParameter_time M p) hk hΛ hm S i ?_ ?_,fun _ => rfl⟩
    · intro q
      exact (Set.ext_iff.mp (h1 i) q).symm
    · intro q
      exact (Set.ext_iff.mp (h2 i) q).symm
  have hd := ae_map_descent (P := fun u =>
    ∃ e : {q // (u,q) ∈ S} ≃ {q // (amap M.timeU 0 u,q) ∈ S},
      ∀ q, (e q).val = HilbertCode.transport (amap M.timeU 0) (amapEquiv M.timeY 0) q.val)
    (M.parameterLaw 1) (measurable_plane 0 0 i) hp
  rwa [M.parameterLaw_consistent 0 0 i] at hd

include retained13 in
lemma rawCounting_time_preserving (i : I)
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (S : Set (RawLabel M))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S}) (E : BorelFibreEnumeration S) :
    MeasurePreserving (rawLabelTime M) (E.measure (M.parameterLaw 0)) (E.measure (M.parameterLaw 0)) := by
  let _ := retained13
  apply E.measurePreserving_fibrewise E _ _ (amap M.timeU 0) (M.parameterLaw_invariant 0)
    (fun z => HilbertCode.transport (amap M.timeU 0) (amapEquiv M.timeY 0) z.2)
    ((HilbertCode.measurable_transport _ (measurable_amap M.timeU.measurable 0) _).comp measurable_snd)
  exact localGraph_time_equiv M Λ i hL hm S hS

omit [DecidableEq I] in
lemma rawTupleCounting_time_preserving
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (Eπ : BorelFibreEnumeration (exactCodeSet (M.ownKernel 0) Λ (tupleParameter M))) :
    MeasurePreserving (rawLabelTupleTime M) (Eπ.measure (M.parameterLaw 1)) (Eπ.measure (M.parameterLaw 1)) := by
  apply Eπ.measurePreserving_fibrewise Eπ _ _ (amap M.timeU 1) (M.parameterLaw_invariant 1)
    (fun z i => HilbertCode.transport (amap M.timeU 0) (amapEquiv M.timeY 0) (z.2 i))
    (measurable_pi_lambda _ fun i => (HilbertCode.measurable_transport _
      (measurable_amap M.timeU.measurable 0) _).comp ((measurable_pi_apply i).comp measurable_snd))
  filter_upwards [ownKernel_tuple_time_preserving M,goodTuple_time_preserving M Λ hL] with p hk hΛ
  exact ⟨exactCodeEquivTransport (M.ownKernel 0) Λ (tupleParameter M) (amapEquiv M.timeU 0)
    (amapEquiv M.timeY 0) p (amap M.timeU 1 p) (tupleParameter_time M p) hk hΛ (hm p)
    (hm (amap M.timeU 1 p)),fun _ => rfl⟩
end ArrayObjects.Object.Rolled

section
open MeasureTheory ContinuousLinearMap
variable {Z : Type*} [MeasurableSpace Z] (ξ : Measure Z)
  (τ σ : Z → Z) (hτ : MeasurePreserving τ ξ ξ) (hσ : MeasurePreserving σ ξ ξ)

lemma lp_time_inverse (hστ : ∀ᵐ z ∂ξ, σ (τ z) = z) (v : Lp ℂ 2 ξ) :
    Lp.compMeasurePreservingₗᵢ ℂ τ hτ (Lp.compMeasurePreservingₗᵢ ℂ σ hσ v) = v := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreservingₗᵢ ℂ σ hσ v) hτ,
    hτ.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving v hσ),hστ] with z h1 h2 h3
  exact h1.trans (h2.trans (congrArg (fun x => v x) h3))

public def aeLpTime (hστ : ∀ᵐ z ∂ξ, σ (τ z) = z) : Lp ℂ 2 ξ ≃ₗᵢ[ℂ] Lp ℂ 2 ξ :=
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ τ hτ)
    (fun v => ⟨Lp.compMeasurePreservingₗᵢ ℂ σ hσ v,lp_time_inverse ξ τ σ hτ hσ hστ v⟩)

lemma aeLpTime_coe (hστ : ∀ᵐ z ∂ξ, σ (τ z) = z) (v : Lp ℂ 2 ξ) :
    (aeLpTime ξ τ σ hτ hσ hστ v : Z → ℂ) =ᵐ[ξ] (fun z => v (τ z)) :=
  Lp.coeFn_compMeasurePreserving v hτ

include hτ in
omit hσ in
lemma inverse_measurePreserving (hσm : Measurable σ) (hστ : ∀ᵐ z ∂ξ, σ (τ z) = z) :
    MeasurePreserving σ ξ ξ := by
  refine ⟨hσm,?_⟩
  calc
    ξ.map σ = (ξ.map τ).map σ := congrArg (Measure.map σ) hτ.map_eq.symm
    _ = ξ.map (σ ∘ τ) := Measure.map_map hσm hτ.measurable
    _ = ξ.map id := Measure.map_congr hστ
    _ = ξ := Measure.map_id
end

namespace ArrayObjects.Object.Rolled
open MeasureTheory ProbabilityTheory Set
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
    (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]

omit [DecidableEq I] [IsMarkovKernel Λ] in
lemma localGraph_code_properties (i : I) (S : Set (RawLabel M))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S}) :
    ∀ᵐ u ∂M.parameterLaw 0, ∀ q, (u,q) ∈ S →
      q.base = u ∧ q.IsCanonical ∧ q.IsUnimodular := by
  have hp : ∀ᵐ p ∂M.parameterLaw 1, ∀ q, (tupleParameter M p i,q) ∈ S →
      q.base = tupleParameter M p i ∧ q.IsCanonical ∧ q.IsUnimodular := by
    filter_upwards [hS] with p hp
    intro q hq
    have he : (p,q) ∈ rawLineGraph M Λ i := (Set.ext_iff.mp (hp i) q).mpr hq
    obtain ⟨a,ha,hq⟩ := he
    change a i = q at hq
    rw [←hq]
    exact ⟨ha.1 i,ha.2.1 i⟩
  have hd := ae_map_descent (P := fun u => ∀ q, (u,q) ∈ S →
    q.base = u ∧ q.IsCanonical ∧ q.IsUnimodular) (M.parameterLaw 1)
    (measurable_plane 0 0 i) hp
  rwa [M.parameterLaw_consistent 0 0 i] at hd

omit [DecidableEq I] [IsMarkovKernel Λ] in
lemma rawLabelTime_left_inverse (i : I) (S : Set (RawLabel M))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S}) (E : BorelFibreEnumeration S) :
    ∀ᵐ z ∂E.measure (M.parameterLaw 0), rawLabelTimeInv M (rawLabelTime M z) = z := by
  filter_upwards [E.ae_mem (M.parameterLaw 0),
    E.ae_base (M.parameterLaw 0) (localGraph_code_properties M Λ i S hS),
    E.ae_base (M.parameterLaw 0) (M.ownKernel_time_preserving 0)] with z hz hq htime
  obtain ⟨hb,hc,hu⟩ := hq z.2 hz
  apply Prod.ext
  · exact (amapEquiv M.timeU 0).symm_apply_apply z.1
  · exact HilbertCode.transport_inverse (amapEquiv M.timeU 0)
      (amapEquiv M.timeY 0) z.2 hu hc (by rw [hb]; exact htime)
end ArrayObjects.Object.Rolled

namespace JoiningOperator
open MeasureTheory ContinuousLinearMap
variable {W Z : Type*} [MeasurableSpace W] [MeasurableSpace Z]
  (ρ : Measure W) (ξ : Measure Z) (x y : W → Z)
  (hx : MeasurePreserving x ρ ξ) (hy : MeasurePreserving y ρ ξ)
  (τ : Z → Z) (hτ : MeasurePreserving τ ξ ξ)
  (t : W → W) (ht : MeasurePreserving t ρ ρ)

include ht in
lemma operator_time_conjugate (hxt : x ∘ t = τ ∘ x) (hyt : y ∘ t = τ ∘ y) :
    (pull hτ).adjoint ∘L operator hx hy ∘L pull hτ = operator hx hy := by
  have he : operator (hτ.comp hx) (hτ.comp hy) = operator (hx.comp ht) (hy.comp ht) := by
    exact operator_congr _ _ _ _ hxt.symm hyt.symm
  rw [operator,pull_comp hx hτ,pull_comp hy hτ,adjoint_comp] at he
  simpa only [operator,comp_assoc] using he.trans (operator_pullback ht hx hy)

include ht in
lemma operator_commutes_time (hxt : x ∘ t = τ ∘ x) (hyt : y ∘ t = τ ∘ y)
    (V : Lp ℂ 2 ξ ≃ₗᵢ[ℂ] Lp ℂ 2 ξ) (hV : (V : Lp ℂ 2 ξ →L[ℂ] Lp ℂ 2 ξ) = pull hτ) :
    ∀ v, V (operator hx hy v) = operator hx hy (V v) := by
  have he := operator_time_conjugate ρ ξ x y hx hy τ hτ t ht hxt hyt
  rw [←hV,V.adjoint_eq_symm] at he
  intro v
  have hh := congrArg (fun A : Lp ℂ 2 ξ →L[ℂ] Lp ℂ 2 ξ => V (A v)) he
  change V (V.symm (operator hx hy (V v))) = V (operator hx hy v) at hh
  rw [V.apply_symm_apply] at hh
  exact hh.symm
end JoiningOperator

section

open ContinuousLinearMap
open scoped InnerProductSpace

section

theorem partial_unitary_algebra {A : Type*} [Monoid A] [StarMul A]
    (a : A) (h₁ : a = star a * a * a) (h₂ : a = a * a * star a) :
    star a * a = a * star a ∧ IsStarProjection (star a * a) := by
  have hn : star a * a = a * star a := calc
    star a * a = star a * (a * a * star a) := congrArg (star a * ·) h₂
    _ = (star a * a * a) * star a := by simp only [mul_assoc]
    _ = a * star a := congrArg (· * star a) h₁.symm
  refine ⟨hn, ?_⟩
  apply IsStarProjection.mk
  · change (star a * a) * (star a * a) = star a * a
    calc
      (star a * a) * (star a * a) = (star a * a) * (a * star a) := by rw [hn]
      _ = ((star a * a) * a) * star a := by simp only [mul_assoc]
      _ = a * star a := by rw [← h₁]
      _ = star a * a := hn.symm
  · simp only [IsSelfAdjoint, star_mul, star_star]

variable {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

theorem partial_unitary_range (M : H →L[ℂ] H)
    (h₁ : M = M.adjoint * M * M) (h₂ : M = M * M * M.adjoint) :
    (M.adjoint * M).range = M.range := by
  have hn := (partial_unitary_algebra M h₁ h₂).1
  apply le_antisymm
  · rintro v ⟨w, rfl⟩
    refine ⟨M.adjoint w, ?_⟩
    have hh := congrArg (fun A : H →L[ℂ] H => A w) hn
    exact hh.symm
  · rintro v ⟨w, rfl⟩
    refine ⟨M w, ?_⟩
    exact (congrArg (fun A : H →L[ℂ] H => A w) h₁).symm

theorem partial_unitary_range_adjoint (M : H →L[ℂ] H)
    (h₁ : M = M.adjoint * M * M) (h₂ : M = M * M * M.adjoint) :
    M.range = M.adjoint.range := by
  have ha₁ : M.adjoint = M * M.adjoint * M.adjoint := by
    change star M = M * star M * star M
    have hh := congrArg star h₂
    simpa only [← star_eq_adjoint, star_mul, star_star, mul_assoc] using hh
  have ha₂ : M.adjoint = M.adjoint * M.adjoint * M := by
    change star M = star M * star M * M
    have hh := congrArg star h₁
    simpa only [← star_eq_adjoint, star_mul, star_star, mul_assoc] using hh
  rw [← partial_unitary_range M h₁ h₂,
    ← partial_unitary_range M.adjoint (by simpa using ha₁) (by simpa using ha₂),
    adjoint_adjoint]
  exact congrArg (fun A : H →L[ℂ] H => A.range) (partial_unitary_algebra M h₁ h₂).1

theorem partial_unitary_norm_on_range (M : H →L[ℂ] H)
    (h₁ : M = M.adjoint * M * M) (v : H) (hv : v ∈ M.range) :
    ‖M v‖ = ‖v‖ := by
  have hfix : (M.adjoint * M) v = v := by
    rcases hv with ⟨w, rfl⟩
    exact (congrArg (fun A : H →L[ℂ] H => A w) h₁).symm
  apply sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  rw [← adjoint_inner_right]
  exact congrArg (fun w => (inner ℂ v w).re) hfix
end

open MeasureTheory Filter

theorem countable_essential_image_of_countable_fibres
    {Z U C : Type*} [MeasurableSpace Z] [MeasurableSpace U]
    [MeasurableSpace C] [MeasurableEq C]
    (ξ : Measure Z) [SigmaFinite ξ] (ν : Measure U) [IsProbabilityMeasure ν]
    (ψ : Z → C) (hψ : Measurable ψ) (D : C ≃ᵐ C)
    (q : U → ℕ → C) (hq : ∀ n, Measurable (fun u => q u n))
    (hocc : ∀ᵐ z ∂ξ, ∀ᵐ u ∂ν, ∃ n, D (ψ z) = q u n) :
    ∃ S : Set C, S.Countable ∧ ∀ᵐ z ∂ξ, ψ z ∈ S := by
  have hm : MeasurableSet {zu : Z × U | ∃ n, D (ψ zu.1) = q zu.2 n} := by
    simp_rw [Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro n
    exact measurableSet_eq_fun (D.measurable.comp (hψ.comp measurable_fst))
      ((hq n).comp measurable_snd)
  obtain ⟨u, hu⟩ := ((MeasureTheory.Measure.ae_ae_comm hm).mp hocc).exists
  refine ⟨D.symm '' Set.range (q u), (Set.countable_range (q u)).image D.symm, ?_⟩
  filter_upwards [hu] with z hz
  obtain ⟨n, hn⟩ := hz
  exact ⟨q u n, ⟨n, rfl⟩, by rw [← hn, D.symm_apply_apply]⟩

variable {H J K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem deterministic_transition_of_norm_eq
    (U : H →ₗᵢ[ℂ] K) (V : J →ₗᵢ[ℂ] K) (v : J)
    (hn : ‖(U.toContinuousLinearMap.adjoint ∘L V.toContinuousLinearMap) v‖ = ‖v‖) :
    U ((U.toContinuousLinearMap.adjoint ∘L V.toContinuousLinearMap) v) = V v := by
  let M := U.toContinuousLinearMap.adjoint ∘L V.toContinuousLinearMap
  have hi : inner ℂ (U (M v)) (V v) = inner ℂ (M v) (M v) := by
    change inner ℂ (U.toContinuousLinearMap (M v)) (V v) = _
    rw [← adjoint_inner_right]
    rfl
  have hz : ‖U (M v) - V v‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ), U.norm_map, V.norm_map, hi, inner_self_eq_norm_sq, hn]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))
end

section
open ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

lemma partial_unitary_fixed (M : H →L[ℂ] H)
    (h₁ : M = M.adjoint * M * M) {v : H} (hv : v ∈ M.range) :
    M.adjoint (M v) = v := by
  obtain ⟨w,rfl⟩ := hv
  exact (congrArg (fun A : H →L[ℂ] H => A w) h₁).symm

lemma partial_unitary_fixed' (M : H →L[ℂ] H)
    (h₁ : M = M.adjoint * M * M) (h₂ : M = M * M * M.adjoint)
    {v : H} (hv : v ∈ M.range) : M (M.adjoint v) = v := by
  have hn := (partial_unitary_algebra M h₁ h₂).1
  have hh := congrArg (fun A : H →L[ℂ] H => A v) hn
  exact hh.symm.trans (partial_unitary_fixed M h₁ hv)

lemma partial_unitary_closed_range (M : H →L[ℂ] H)
    (h₁ : M = M.adjoint * M * M) (h₂ : M = M * M * M.adjoint) :
    IsClosed (M.range : Set H) := by
  have he : (M.range : Set H) = {v | M (M.adjoint v) = v} := by
    ext v
    exact ⟨fun hv => partial_unitary_fixed' M h₁ h₂ hv,fun hv => ⟨M.adjoint v,hv⟩⟩
  rw [he]
  exact isClosed_eq (M.continuous.comp M.adjoint.continuous) continuous_id

public def partialUnitary (M : H →L[ℂ] H)
    (h₁ : M = M.adjoint * M * M) (h₂ : M = M * M * M.adjoint) :
    M.range ≃ₗᵢ[ℂ] M.range where
  toFun v := ⟨M v,⟨v,rfl⟩⟩
  invFun v := ⟨M.adjoint v,by exact (partial_unitary_range_adjoint M h₁ h₂).ge ⟨v,rfl⟩⟩
  map_add' v w := Subtype.ext (M.map_add _ _)
  map_smul' c v := Subtype.ext (M.map_smul _ _)
  left_inv v := Subtype.ext (partial_unitary_fixed M h₁ v.property)
  right_inv v := Subtype.ext (partial_unitary_fixed' M h₁ h₂ v.property)
  norm_map' v := partial_unitary_norm_on_range M h₁ v.val v.property

public def commutingRangeUnitary (M : H →L[ℂ] H) (V : H ≃ₗᵢ[ℂ] H)
    (hV : ∀ v, V (M v) = M (V v)) : M.range ≃ₗᵢ[ℂ] M.range where
  toFun v := ⟨V v,by obtain ⟨w,hw⟩ := v.property; exact ⟨V w,by change M (V w) = V v; exact (hV w).symm.trans (congrArg V hw)⟩⟩
  invFun v := ⟨V.symm v,by
    obtain ⟨w,hw⟩ := v.property
    refine ⟨V.symm w,?_⟩
    apply V.injective
    change V (M (V.symm w)) = V (V.symm v)
    rw [hV,V.apply_symm_apply,V.apply_symm_apply]
    exact hw⟩
  map_add' v w := Subtype.ext (V.map_add _ _)
  map_smul' c v := Subtype.ext (V.map_smul _ _)
  left_inv v := Subtype.ext (V.symm_apply_apply v)
  right_inv v := Subtype.ext (V.apply_symm_apply v)
  norm_map' v := V.norm_map v

lemma partialUnitary_commutingRange (M : H →L[ℂ] H)
    (h₁ : M = M.adjoint * M * M) (h₂ : M = M * M * M.adjoint)
    (V : H ≃ₗᵢ[ℂ] H) (hV : ∀ v, V (M v) = M (V v)) :
    Commute (partialUnitary M h₁ h₂) (commutingRangeUnitary M V hV) := by
  apply LinearIsometryEquiv.ext
  intro v
  apply Subtype.ext
  exact (hV v).symm
end

section
open MeasureTheory
public abbrev LabelOrbitVector := (ℤ × ℤ) → ℂ

public def labelShiftFirst : LabelOrbitVector ≃ᵐ LabelOrbitVector where
  toFun c p := c (p.1+1,p.2)
  invFun c p := c (p.1-1,p.2)
  left_inv c := by funext p; simp
  right_inv c := by funext p; simp
  measurable_toFun := measurable_pi_lambda _ fun p => measurable_pi_apply _
  measurable_invFun := measurable_pi_lambda _ fun p => measurable_pi_apply _

public def labelShiftSecond : LabelOrbitVector ≃ᵐ LabelOrbitVector where
  toFun c p := c (p.1,p.2+1)
  invFun c p := c (p.1,p.2-1)
  left_inv c := by funext p; simp
  right_inv c := by funext p; simp
  measurable_toFun := measurable_pi_lambda _ fun p => measurable_pi_apply _
  measurable_invFun := measurable_pi_lambda _ fun p => measurable_pi_apply _

variable {Z H : Type*} [MeasurableSpace Z] (ξ : Measure Z)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (U : H →ₗᵢ[ℂ] Lp ℂ 2 ξ) (D S : H ≃ₗᵢ[ℂ] H) (v : H)

public def labelOrbitLP (p : ℤ × ℤ) : Lp ℂ 2 ξ := U ((D ^ p.1) ((S ^ p.2) v))
public def labelOrbit (z : Z) : LabelOrbitVector := fun p => labelOrbitLP ξ U D S v p z
lemma measurable_labelOrbit : Measurable (labelOrbit ξ U D S v) :=
  measurable_pi_lambda _ fun p => (Lp.stronglyMeasurable (labelOrbitLP ξ U D S v p)).measurable

lemma labelOrbitLP_first (p : ℤ × ℤ) :
    labelOrbitLP ξ U D S v (p.1+1,p.2) = U (D ((D ^ p.1) ((S ^ p.2) v))) := by
  unfold labelOrbitLP
  rw [show p.1+1 = 1+p.1 by omega,zpow_add,zpow_one]
  rfl

lemma labelOrbitLP_second (hDS : Commute D S) (p : ℤ × ℤ) :
    labelOrbitLP ξ U D S v (p.1,p.2+1) = U (S ((D ^ p.1) ((S ^ p.2) v))) := by
  unfold labelOrbitLP
  rw [show p.2+1 = 1+p.2 by omega,zpow_add,zpow_one]
  have h := (hDS.zpow_left p.1).eq
  exact congrArg U (congrArg (fun e : H ≃ₗᵢ[ℂ] H => e ((S ^ p.2) v)) h)

variable {W : Type*} [MeasurableSpace W] (ρ : Measure W)
  (source target : W → Z)
lemma labelOrbit_transition
    (hdet : ∀ w : H, ∀ᵐ x ∂ρ, U w (target x) = U (D w) (source x)) :
    ∀ᵐ x ∂ρ, labelOrbit ξ U D S v (target x) =
      labelShiftFirst (labelOrbit ξ U D S v (source x)) := by
  have ha (p : ℤ × ℤ) := hdet ((D ^ p.1) ((S ^ p.2) v))
  filter_upwards [ae_all_iff.mpr ha] with x hx
  funext p
  change labelOrbitLP ξ U D S v p (target x) = labelOrbitLP ξ U D S v (p.1+1,p.2) (source x)
  rw [labelOrbitLP_first]
  exact hx p

lemma labelOrbit_time (hDS : Commute D S) (τ : Z → Z)
    (htime : ∀ w : H, ∀ᵐ z ∂ξ, U w (τ z) = U (S w) z) :
    ∀ᵐ z ∂ξ, labelOrbit ξ U D S v (τ z) =
      labelShiftSecond (labelOrbit ξ U D S v z) := by
  have ha (p : ℤ × ℤ) := htime ((D ^ p.1) ((S ^ p.2) v))
  filter_upwards [ae_all_iff.mpr ha] with z hz
  funext p
  change labelOrbitLP ξ U D S v p (τ z) = labelOrbitLP ξ U D S v (p.1,p.2+1) z
  rw [labelOrbitLP_second ξ U D S v hDS]
  exact hz p

lemma labelOrbit_zero : labelOrbitLP ξ U D S v (0,0) = U v := by
  simp [labelOrbitLP]
end

section
open MeasureTheory
open scoped ENNReal
variable {Z : Type*} [MeasurableSpace Z] (ξ : Measure Z) [SigmaFinite ξ]

lemma exists_positive_memLp_two : ∃ f : Z → ℝ,
    Measurable f ∧ (∀ z, 0 < f z ∧ f z ≤ 1) ∧ Integrable f ξ ∧ MemLp f 2 ξ := by
  obtain ⟨g,hg,hm,hi⟩ := exists_pos_lintegral_lt_of_sigmaFinite ξ (by simp : (1 : ℝ≥0∞) ≠ 0)
  let f : Z → ℝ := fun z => min (g z : ℝ) 1
  have hf : Measurable f := (measurable_coe_nnreal_real.comp hm).min measurable_const
  have hpos (z) : 0 < f z := lt_min (hg z) zero_lt_one
  have hle (z) : f z ≤ 1 := min_le_right _ _
  have hgint : Integrable (fun z => (g z : ℝ)) ξ := by
    have hh := integrable_toReal_of_lintegral_ne_top (hm.coe_nnreal_ennreal.aemeasurable) (ne_top_of_lt hi)
    simpa only [ENNReal.coe_toReal] using hh
  have hfi : Integrable f ξ := hgint.mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun z => by rw [Real.norm_eq_abs,abs_of_pos (hpos z)]; exact min_le_left _ _))
  refine ⟨f,hf,fun z => ⟨hpos z,hle z⟩,hfi,?_⟩
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
  apply hfi.mono' (hf.norm.pow_const 2).aestronglyMeasurable
  filter_upwards [] with z
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Real.norm_eq_abs,abs_of_pos (hpos z)]
  nlinarith [hpos z,hle z]
end

namespace JoiningOperator

open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped ENNReal

section KernelRepresentatives
variable {W Z : Type*} [MeasurableSpace W] [MeasurableSpace Z]
  {ρ : Measure W} [SigmaFinite ρ] {ξ : Measure Z} [SigmaFinite ξ]
  {source target : W → Z}
  (hs : MeasurePreserving source ρ ξ) (ht : MeasurePreserving target ρ ξ)
  (K : Kernel Z Z) [IsMarkovKernel K]
  (hK : HasCondDistrib target source K ρ)

include hK in
lemma operator_integral_representative (g : Lp ℂ 2 ξ) (f : Z → ℂ)
    (hf : StronglyMeasurable f) (hfi : Integrable f ξ) (hg : (g : Z → ℂ) =ᵐ[ξ] f) :
    (operator hs ht g : Z → ℂ) =ᵐ[ξ] (fun z => ∫ y, f y ∂K z) := by
  have hσ : SigmaFinite (ρ.map source) := by rw [hs.map_eq]; infer_instance
  have hgi := hfi.congr hg.symm
  have he := operator_ae_eq_condExp_integrable hs ht g hgi
  have hx : (fun w => g (target w)) =ᵐ[ρ] (fun w => f (target w)) := ht.quasiMeasurePreserving.ae hg
  have hc := SigmaFiniteConditional.condExp_of_kernel hs.measurable hK f hf
    ((ht.integrable_comp hf.aestronglyMeasurable).mpr hfi)
  have he' := he.trans ((condExp_congr_ae hx).trans hc)
  have hd := (ae_map_iff hs.measurable.aemeasurable
    (measurableSet_eq_fun (Lp.stronglyMeasurable (operator hs ht g)).measurable
      hf.integral_kernel.measurable)).mpr he'
  rwa [hs.map_eq] at hd

include hs ht hK in
omit [SigmaFinite ρ] in
lemma kernel_integrable (f : Z → ℝ) (hf : Measurable f) (hfi : Integrable f ξ) :
    ∀ᵐ z ∂ξ, Integrable f (K z) := by
  have hj : Integrable (fun zy : Z × Z => f zy.2) (ξ ⊗ₘ K) := by
    rw [←hs.map_eq,←hK.map_eq]
    exact (integrable_map_measure (hf.comp measurable_snd).aestronglyMeasurable
      hK.aemeasurable).mpr ((ht.integrable_comp hf.aestronglyMeasurable).mpr hfi)
  exact hj.ae_of_compProd

include K hK in

lemma exists_positive_range_vector : ∃ v : Lp ℂ 2 ξ,
    v ∈ (operator hs ht).range ∧ ∀ᵐ z ∂ξ, 0 < (v z).re := by
  obtain ⟨f,hf,hpos,hfi,hflp⟩ := Rokhlin.exists_positive_memLp_two ξ
  have hfc : MemLp (fun z => (f z : ℂ)) 2 ξ := hflp.ofReal
  let g : Lp ℂ 2 ξ := hfc.toLp _
  refine ⟨operator hs ht g,⟨g,rfl⟩,?_⟩
  have he := operator_integral_representative hs ht K hK g (fun z => (f z : ℂ))
    (Complex.measurable_ofReal.comp hf).stronglyMeasurable hfi.ofReal hfc.coeFn_toLp
  filter_upwards [he,kernel_integrable hs ht K hK f hf hfi] with z hz hi
  rw [hz,integral_complex_ofReal]
  change 0 < ∫ y, f y ∂K z
  apply (integral_pos_iff_support_of_nonneg (fun y => (hpos y).1.le) hi).mpr
  have he : Function.support f = univ := by
    ext y
    simp only [Function.mem_support,mem_univ,iff_true]
    exact ne_of_gt (hpos y).1
  rw [he,measure_univ]
  exact zero_lt_one
end KernelRepresentatives


variable {W Z : Type*} [MeasurableSpace W] [MeasurableSpace Z]
  {ρ : Measure W} [SigmaFinite ρ] {ξ : Measure Z} [SigmaFinite ξ]
  {source target : W → Z}
  (hs : MeasurePreserving source ρ ξ) (ht : MeasurePreserving target ρ ξ)

omit [SigmaFinite ρ] [SigmaFinite ξ] in
lemma deterministic_on_range
    (h₁ : operator hs ht = (operator hs ht).adjoint * operator hs ht * operator hs ht)
    (v : (operator hs ht).range) :
    ∀ᵐ x ∂ρ, v.val (target x) = operator hs ht v.val (source x) := by
  let U : Lp ℂ 2 ξ →ₗᵢ[ℂ] Lp ℂ 2 ρ := Lp.compMeasurePreservingₗᵢ ℂ source hs
  let V : Lp ℂ 2 ξ →ₗᵢ[ℂ] Lp ℂ 2 ρ := Lp.compMeasurePreservingₗᵢ ℂ target ht
  have hn : ‖(U.toContinuousLinearMap.adjoint ∘L V.toContinuousLinearMap) v.val‖ = ‖v.val‖ :=
    partial_unitary_norm_on_range (operator hs ht) h₁ v.val v.property
  have he : U (operator hs ht v.val) = V v.val :=
    deterministic_transition_of_norm_eq U V v.val hn
  have h : (U (operator hs ht v.val) : W → ℂ) =ᵐ[ρ] (V v.val : W → ℂ) := Lp.ext_iff.mp he
  filter_upwards [h,Lp.coeFn_compMeasurePreserving (operator hs ht v.val) hs,
    Lp.coeFn_compMeasurePreserving v.val ht] with w hw h1 h2
  exact h2.symm.trans (hw.symm.trans h1)

lemma exists_orbit_vector
    (h₁ : operator hs ht = (operator hs ht).adjoint * operator hs ht * operator hs ht)
    (h₂ : operator hs ht = operator hs ht * operator hs ht * (operator hs ht).adjoint)
    (V : Lp ℂ 2 ξ ≃ₗᵢ[ℂ] Lp ℂ 2 ξ)
    (hV : ∀ v, V (operator hs ht v) = operator hs ht (V v))
    (τ : Z → Z) (htime : ∀ v : Lp ℂ 2 ξ, (V v : Z → ℂ) =ᵐ[ξ] fun z => v (τ z))
    (K : Kernel Z Z) [IsMarkovKernel K] (hK : HasCondDistrib target source K ρ) :
    ∃ (ψ : Z → LabelOrbitVector) (v : Lp ℂ 2 ξ),
      Measurable ψ ∧ (∀ z, ψ z (0,0) = v z) ∧
      (∀ᵐ z ∂ξ, 0 < (v z).re) ∧
      (∀ᵐ w ∂ρ, ψ (target w) = labelShiftFirst (ψ (source w))) ∧
      (∀ᵐ z ∂ξ, ψ (τ z) = labelShiftSecond (ψ z)) := by
  obtain ⟨v,hvr,hvp⟩ := exists_positive_range_vector hs ht K hK
  let vr : (operator hs ht).range := ⟨v,hvr⟩
  let U := (operator hs ht).range.subtypeₗᵢ
  let D := partialUnitary (operator hs ht) h₁ h₂
  let S := commutingRangeUnitary (operator hs ht) V hV
  have hDS : Commute D S := partialUnitary_commutingRange _ h₁ h₂ V hV
  refine ⟨labelOrbit ξ U D S vr,v,measurable_labelOrbit _ _ _ _ _,?_,hvp,?_,?_⟩
  · intro z
    exact congrArg (fun g : Lp ℂ 2 ξ => g z) (labelOrbit_zero ξ U D S vr)
  · exact labelOrbit_transition ξ U D S vr ρ source target (deterministic_on_range hs ht h₁)
  · exact labelOrbit_time ξ U D S vr hDS τ (fun w => (htime w.val).symm)
end JoiningOperator

namespace ArrayObjects.Object.Rolled
open MeasureTheory ProbabilityTheory Set
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)

omit [DecidableEq I] in
lemma parameterLaw_proper (n : ℕ) (J : Finset I) (hJ : J ≠ Finset.univ) :
    (M.parameterLaw (n+1)).map (planes n J) = Measure.pi (fun _ : J => M.parameterLaw n) := by
  unfold Object.parameterLaw
  rw [Measure.map_map (measurable_planes _ _) (measurable_amap M.measurable_par _)]
  have he : planes n J ∘ amap M.par (n+1) =
      (fun z : J → Arr I M.Y n => fun j => amap M.par n (z j)) ∘ planes n J := rfl
  have hg : Measurable (fun z : J → Arr I M.Y n => fun j => amap M.par n (z j)) :=
    measurable_pi_lambda _ fun j => (measurable_amap M.measurable_par n).comp (measurable_pi_apply j)
  rw [he,←Measure.map_map hg (measurable_planes n J),M.proper n J hJ,
    Measure.pi_map_pi (fun _ => (measurable_amap M.measurable_par n).aemeasurable)]

lemma parameter_pair_preserving (hk : 3 ≤ Fintype.card I) (s t : I) (hst : s ≠ t) :
    MeasurePreserving (fun p => (tupleParameter M p s,tupleParameter M p t))
      (M.parameterLaw 1) ((M.parameterLaw 0).prod (M.parameterLaw 0)) := by
  have hJ : ({s,t} : Finset I) ≠ Finset.univ := by
    intro h
    have hcard : ({s,t} : Finset I).card = 2 := by simp [hst]
    rw [h,Finset.card_univ] at hcard
    omega
  let s' : ({s,t} : Finset I) := ⟨s,by simp⟩
  let t' : ({s,t} : Finset I) := ⟨t,by simp⟩
  have hne : s' ≠ t' := fun h => hst (congrArg Subtype.val h)
  have hi : iIndepFun (fun i : ({s,t} : Finset I) => Function.eval i)
      (Measure.pi (fun _ : ({s,t} : Finset I) => M.parameterLaw 0)) :=
    iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  have hp : MeasurePreserving (fun z : ({s,t} : Finset I) → Arr I M.U 0 => (z s',z t'))
      (Measure.pi (fun _ => M.parameterLaw 0)) ((M.parameterLaw 0).prod (M.parameterLaw 0)) := by
    refine ⟨(measurable_pi_apply _).prodMk (measurable_pi_apply _),?_⟩
    rw [(hi.indepFun hne).map_prod_eq_prod_map_map (measurable_pi_apply s').aemeasurable
      (measurable_pi_apply t').aemeasurable,
      (measurePreserving_eval (fun _ : ({s,t} : Finset I) => M.parameterLaw 0) s').map_eq,
      (measurePreserving_eval (fun _ : ({s,t} : Finset I) => M.parameterLaw 0) t').map_eq]
  exact hp.comp ⟨measurable_planes 0 {s,t},parameterLaw_proper M 0 {s,t} hJ⟩

variable (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]

lemma rawCounting_target_parameter_independent (hk : 3 ≤ Fintype.card I)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p))
    (S : Set (RawLabel M))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S})
    (E : BorelFibreEnumeration S)
    (Eπ : BorelFibreEnumeration (exactCodeSet (M.ownKernel 0) Λ (tupleParameter M)))
    (s t : I) (hst : s ≠ t) :
    MeasurePreserving (fun z : RawLabelTuple M => (rawLabelSlot M s z,(rawLabelSlot M t z).1))
      (Eπ.measure (M.parameterLaw 1)) ((E.measure (M.parameterLaw 0)).prod (M.parameterLaw 0)) := by
  have he : ∀ᵐ p ∂M.parameterLaw 1, ∃ e :
      {q : I → HilbertCode (M.ownKernel 0) //
        (p,q) ∈ exactCodeSet (M.ownKernel 0) Λ (tupleParameter M)} ≃
      {q : HilbertCode (M.ownKernel 0) // (tupleParameter M p s,q) ∈ S},
      ∀ z, (e z).val = z.val s := by
    filter_upwards [hS] with p hp
    exact ⟨exactFibreSlotEquiv (M.ownKernel 0) Λ (tupleParameter M) hk hm hind S p s
      (hp s),fun _ => rfl⟩
  have hη : HasCondDistrib (fun p => tupleParameter M p t) (fun p => tupleParameter M p s)
      (Kernel.const (Arr I M.U 0) (M.parameterLaw 0)) (M.parameterLaw 1) := by
    refine ⟨((measurable_plane _ _ _).prodMk (measurable_plane _ _ _)).aemeasurable,?_⟩
    change (M.parameterLaw 1).map (fun p => (tupleParameter M p s,tupleParameter M p t)) =
      (M.parameterLaw 1).map (plane 0 0 s) ⊗ₘ Kernel.const _ (M.parameterLaw 0)
    rw [M.parameterLaw_consistent,Measure.compProd_const]
    exact (parameter_pair_preserving M hk s t hst).map_eq
  have hc := Eπ.observation_conditional_of_fibrewise E (M.parameterLaw 1) (M.parameterLaw 0)
    (fun p => tupleParameter M p s) ⟨measurable_plane _ _ _,M.parameterLaw_consistent _ _ _⟩
    (fun z => z.2 s) ((measurable_pi_apply s).comp measurable_snd) he
    (fun p => tupleParameter M p t) (measurable_plane _ _ _)
    (Kernel.const _ (M.parameterLaw 0)) hη
  refine ⟨(measurable_rawLabelSlot M s).prodMk (measurable_rawLabelSlot M t).fst,?_⟩
  have hh := hc.map_eq
  rw [(rawCounting_coordinate_preserving M Λ hk hm hind S hS E Eπ s).map_eq] at hh
  change (Eπ.measure (M.parameterLaw 1)).map (fun z => (rawLabelSlot M s z,(rawLabelSlot M t z).1)) =
    E.measure (M.parameterLaw 0) ⊗ₘ Kernel.const _ (M.parameterLaw 0) at hh
  rwa [Measure.compProd_const] at hh
end ArrayObjects.Object.Rolled

namespace BorelFibreEnumeration
open MeasureTheory Set
variable {U Z : Type*} [MeasurableSpace U] [StandardBorelSpace U]
  [MeasurableSpace Z] [StandardBorelSpace Z]
  {S : Set (U × Z)} (E : BorelFibreEnumeration S)

lemma ae_fibre_all (ν : Measure U) [SigmaFinite ν] {P : U × Z → Prop}
    (h : ∀ᵐ x ∂E.measure ν, P x) :
    ∀ᵐ u ∂ν, ∀ z, (u,z) ∈ S → P (u,z) := by
  rw [measure,E.measurableEmbedding_point.ae_map_iff] at h
  have hh : ∀ᵐ x ∂(ν.prod Measure.count).restrict E.indexDomain,
      P (x.1,E.section_ x.2 x.1) := by
    rw [←map_comap_subtype_coe E.measurable_indexDomain]
    exact (MeasurableEmbedding.subtype_coe E.measurable_indexDomain).ae_map_iff.mpr h
  have hprod := (ae_restrict_iff' E.measurable_indexDomain).mp hh
  have ha := Measure.ae_ae_of_ae_prod hprod
  filter_upwards [ha] with u hu
  have hon : ∀ n : ℕ, u ∈ E.domain n → P (u,E.section_ n u) := by
    simpa only [Measure.ae_count_iff,indexDomain,Set.mem_ofPred_eq] using hu
  intro z hz
  obtain ⟨n,hn,rfl⟩ := E.cover u z hz
  exact hon n hn
end BorelFibreEnumeration

section
open MeasureTheory Set
variable {U Z C W : Type*} [MeasurableSpace U] [StandardBorelSpace U]
  [MeasurableSpace Z] [StandardBorelSpace Z] [MeasurableSpace C] [MeasurableEq C]
  [MeasurableSpace W] {S : Set (U × Z)} (E : BorelFibreEnumeration S)
  (ν : Measure U) [IsProbabilityMeasure ν] (ρ : Measure W) [SigmaFinite ρ]
  (source target : W → U × Z)

omit [SigmaFinite ρ] in

lemma countable_orbit_image (ht : MeasurePreserving target ρ (E.measure ν))
    (hpp : MeasurePreserving (fun w => (source w,(target w).1)) ρ ((E.measure ν).prod ν))
    (ψ : U × Z → C) (hψ : Measurable ψ) (D : C ≃ᵐ C)
    (hD : ∀ᵐ w ∂ρ, ψ (target w) = D (ψ (source w))) :
    ∃ R : Set C, R.Countable ∧ ∀ᵐ z ∂E.measure ν, ψ z ∈ R := by
  let q : U → ℕ → C := fun u n => ψ (u,E.section_ n u)
  have hq (n : ℕ) : Measurable (fun u => q u n) :=
    hψ.comp (measurable_id.prodMk (E.measurable_section n))
  have hmeas : MeasurableSet {zu : (U × Z) × U | ∃ n, D (ψ zu.1) = q zu.2 n} := by
    simp_rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun n => measurableSet_eq_fun
      (D.measurable.comp (hψ.comp measurable_fst)) ((hq n).comp measurable_snd)
  have hw : ∀ᵐ w ∂ρ, ∃ n, D (ψ (source w)) = q (target w).1 n := by
    filter_upwards [hD,ht.quasiMeasurePreserving.ae (E.ae_mem ν)] with w hw hm
    obtain ⟨n,_,hn⟩ := E.cover (target w).1 (target w).2 hm
    exact ⟨n,hw.symm.trans (congrArg ψ (Prod.ext rfl hn.symm))⟩
  have hp : ∀ᵐ zu ∂(E.measure ν).prod ν, ∃ n, D (ψ zu.1) = q zu.2 n := by
    rw [←hpp.map_eq]
    exact (ae_map_iff hpp.measurable.aemeasurable hmeas).mpr hw
  exact countable_essential_image_of_countable_fibres (E.measure ν) ν ψ hψ D q hq
    (Measure.ae_ae_of_ae_prod hp)
end

section
open MeasureTheory ProbabilityTheory Set ContinuousLinearMap
namespace JoiningOperator
lemma partial_unitary_of_squares_aux {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A B : H →L[ℂ] H)
    (hb : B = A.adjoint) (hb' : B.adjoint = A)
    (h1 : A = A.adjoint ∘L A ∘L A) (h2 : A = B.adjoint ∘L A ∘L B) :
    A = A.adjoint * A * A ∧ A = A * A * A.adjoint := by
  constructor
  · simpa only [ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_assoc] using h1
  · rw [hb',hb] at h2
    simpa only [ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_assoc] using h2

lemma partial_unitary_of_squares {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    {μ : Measure W} {ν : Measure Z} {f g : W → Z}
    (hf : MeasurePreserving f μ ν) (hg : MeasurePreserving g μ ν)
    (h1 : operator hf hg = (operator hf hg).adjoint ∘L operator hf hg ∘L operator hf hg)
    (h2 : operator hf hg = (operator hg hf).adjoint ∘L operator hf hg ∘L operator hg hf) :
    operator hf hg = (operator hf hg).adjoint * operator hf hg * operator hf hg ∧
      operator hf hg = operator hf hg * operator hf hg * (operator hf hg).adjoint :=
  partial_unitary_of_squares_aux _ _ (operator_adjoint hf hg).symm
    (operator_adjoint hg hf) h1 h2
end JoiningOperator
namespace ArrayObjects.Object.Rolled
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
    (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]
    (hM : M.IsSaturated) (hk : 3 ≤ Fintype.card I)
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p))
    (S : Set (RawLabel M))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S})
    (E : BorelFibreEnumeration S)
    (Eπ : BorelFibreEnumeration (exactCodeSet (M.ownKernel 0) Λ (tupleParameter M)))
    (Eσ : BorelFibreEnumeration (rawExactSquare M Λ)) (s t : I) (hst : s ≠ t)

include hM hL Eσ hst in
lemma rawCounting_partial_unitary :
    let hq := rawCounting_coordinate_preserving M Λ hk hm hind S hS E Eπ
    let A := JoiningOperator.operator (hq s) (hq t)
    A = A.adjoint * A * A ∧ A = A * A * A.adjoint := by
  dsimp only
  exact JoiningOperator.partial_unitary_of_squares _ _
    (rawCounting_square_operator M Λ hM hk hL hm hind S hS E Eπ Eσ s t s t hst)
    (rawCounting_square_operator M Λ hM hk hL hm hind S hS E Eπ Eσ t s s t hst)

include hM hk hL hm hind hS Eσ hst in
lemma rawCounting_exists_orbit :
    ∃ (ψ : RawLabel M → LabelOrbitVector) (v : Lp ℂ 2 (E.measure (M.parameterLaw 0))),
      Measurable ψ ∧ (∀ z, ψ z (0,0) = v z) ∧
      (∀ᵐ z ∂E.measure (M.parameterLaw 0), 0 < (v z).re) ∧
      (∀ᵐ w ∂Eπ.measure (M.parameterLaw 1), ψ (rawLabelSlot M t w) = labelShiftFirst (ψ (rawLabelSlot M s w))) ∧
      (∀ᵐ z ∂E.measure (M.parameterLaw 0), ψ (rawLabelTime M z) = labelShiftSecond (ψ z)) ∧
      (∃ R : Set LabelOrbitVector, R.Countable ∧ ∀ᵐ z ∂E.measure (M.parameterLaw 0), ψ z ∈ R) := by
  let hq := rawCounting_coordinate_preserving M Λ hk hm hind S hS E Eπ
  have hτ := rawCounting_time_preserving M Λ s hL hm S hS E
  have hi := rawLabelTime_left_inverse M Λ s S hS E
  have hσ := inverse_measurePreserving (E.measure (M.parameterLaw 0)) (rawLabelTime M)
    (rawLabelTimeInv M) hτ (measurable_rawLabelTimeInv M) hi
  let V := aeLpTime _ _ _ hτ hσ hi
  have hV : ∀ v, V (JoiningOperator.operator (hq s) (hq t) v) =
      JoiningOperator.operator (hq s) (hq t) (V v) :=
    JoiningOperator.operator_commutes_time _ _ _ _ (hq s) (hq t) _ hτ _
      (rawTupleCounting_time_preserving M Λ hL hm Eπ) rfl rfl V rfl
  have hA := rawCounting_partial_unitary M Λ hM hk hL hm hind S hS E Eπ Eσ s t hst
  let := rawLabelTransition_markov M Λ hk hm hind s t
  obtain ⟨ψ,v,hψ,hzero,hpos,htr,htime⟩ := JoiningOperator.exists_orbit_vector (hq s) (hq t)
    hA.1 hA.2 V hV (rawLabelTime M) (aeLpTime_coe _ _ _ hτ hσ hi)
    (rawLabelTransition M Λ s t) (rawCounting_label_transition M Λ hk hm hind S hS E Eπ s t)
  refine ⟨ψ,v,hψ,hzero,hpos,htr,htime,?_⟩
  exact countable_orbit_image E (M.parameterLaw 0) (Eπ.measure (M.parameterLaw 1))
    (rawLabelSlot M s) (rawLabelSlot M t) (hq t)
    (rawCounting_target_parameter_independent M Λ hk hm hind S hS E Eπ s t hst)
    ψ hψ labelShiftFirst htr
end ArrayObjects.Object.Rolled
end

namespace BorelFibreEnumeration
open MeasureTheory Set
open scoped ENNReal
variable {U Z : Type*} [MeasurableSpace U] [StandardBorelSpace U]
  [MeasurableSpace Z] [StandardBorelSpace Z]
  {S : Set (U × Z)} (E : BorelFibreEnumeration S)

public def restrictGraph (Q : Set (U × Z)) (hQ : MeasurableSet Q) : BorelFibreEnumeration (S ∩ Q) where
  domain n := {u | u ∈ E.domain n ∧ (u,E.section_ n u) ∈ Q}
  section_ := E.section_
  measurable_domain n := (E.measurable_domain n).inter ((measurable_id.prodMk (E.measurable_section n)) hQ)
  measurable_section := E.measurable_section
  mem n u hu := ⟨E.mem n u hu.1,hu.2⟩
  cover u z hz := by
    obtain ⟨n,hn,he⟩ := E.cover u z hz.1
    exact ⟨n,⟨hn,by rw [he]; exact hz.2⟩,he⟩
  unique u n m hn hm he := E.unique u n m hn.1 hm.1 he

lemma restrictGraph_mass (ν : Measure U) [SigmaFinite ν]
    (Q : Set (U × Z)) (hQ : MeasurableSet Q) :
    (E.restrictGraph Q hQ).measure ν univ = E.measure ν Q := by
  rw [←lintegral_one,←lintegral_indicator_one hQ]
  change (∫⁻ u, (1 : ℝ≥0∞) ∂(E.restrictGraph Q hQ).measure ν) =
    ∫⁻ a, Q.indicator (fun _ => (1 : ℝ≥0∞)) a ∂E.measure ν
  rw [(E.restrictGraph Q hQ).lintegral_measure ν (fun _ => 1) measurable_const,
    E.lintegral_measure ν (Q.indicator (fun _ => 1)) (measurable_const.indicator hQ)]
  apply lintegral_congr
  intro u
  apply tsum_congr
  intro n
  classical
  simp only [restrictGraph,indicator_apply,mem_ofPred]
  split_ifs <;> simp_all

lemma ae_finite_fibres (ν : Measure U) [SigmaFinite ν]
    (hν : E.measure ν univ < ∞) : ∀ᵐ u ∂ν, {z | (u,z) ∈ S}.Finite := by
  let g : U → ℝ≥0∞ := fun u => ∑' n, (E.domain n).indicator (fun _ => 1) u
  have hg : Measurable g := Measurable.tsum fun n => measurable_const.indicator (E.measurable_domain n)
  have hi : ∫⁻ u, g u ∂ν ≠ ∞ := by
    rw [←E.lintegral_measure ν (fun _ => 1) measurable_const,lintegral_one]
    exact hν.ne
  filter_upwards [ae_lt_top hg hi] with u hu
  have he : g u = Measure.count {n : ℕ | u ∈ E.domain n} := by
    rw [←lintegral_indicator_one (Set.to_countable _).measurableSet,lintegral_count]
    rfl
  rw [he,Measure.count_apply_lt_top] at hu
  have hr : {z | (u,z) ∈ S} = (fun n => E.section_ n u) '' {n | u ∈ E.domain n} := by
    ext z
    constructor
    · intro hz
      obtain ⟨n,hn,he⟩ := E.cover u z hz
      exact ⟨n,hn,he⟩
    · rintro ⟨n,hn,rfl⟩
      exact E.mem n u hn
  rw [hr]
  exact hu.image _

lemma ae_finite_level (ν : Measure U) [SigmaFinite ν]
    (Q : Set (U × Z)) (hQ : MeasurableSet Q) (hν : E.measure ν Q < ∞) :
    ∀ᵐ u ∂ν, {z | (u,z) ∈ S ∧ (u,z) ∈ Q}.Finite := by
  apply (E.restrictGraph Q hQ).ae_finite_fibres ν
  rw [E.restrictGraph_mass ν Q hQ]
  exact hν
end BorelFibreEnumeration

section
open MeasureTheory Set
open scoped ENNReal
variable {Z C W : Type*} [MeasurableSpace Z] [MeasurableSpace C]
  [MeasurableSingletonClass C] [MeasurableSpace W]
  (ξ : Measure Z) (ψ : Z → C)

public def positiveLevels : Set C := {b | ξ {z | ψ z = b} ≠ 0}

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
lemma positiveLevels_countable (S : Set C) (hSc : S.Countable)
    (hS : ∀ᵐ z ∂ξ, ψ z ∈ S) : (positiveLevels ξ ψ).Countable := by
  apply hSc.mono
  intro b hb
  by_contra hbS
  have he : ∀ᵐ z ∂ξ, ψ z ≠ b := hS.mono fun z hz he => hbS (he ▸ hz)
  have hz : ξ {z | ψ z = b} = 0 := by simpa only [ae_iff,not_not] using he
  exact hb hz

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
lemma ae_mem_positiveLevels (S : Set C) (hSc : S.Countable)
    (hS : ∀ᵐ z ∂ξ, ψ z ∈ S) : ∀ᵐ z ∂ξ, ψ z ∈ positiveLevels ξ ψ := by
  let : Countable S := hSc.to_subtype
  have h (b : S) : ∀ᵐ z ∂ξ, ψ z = b.val → b.val ∈ positiveLevels ξ ψ := by
    by_cases hb : ξ {z | ψ z = b.val} = 0
    · have he : ∀ᵐ z ∂ξ, ψ z ≠ b.val := by simpa only [ae_iff,not_not] using hb
      exact he.mono fun _ hz he => False.elim (hz he)
    · exact Filter.Eventually.of_forall fun _ _ => hb
  filter_upwards [hS,ae_all_iff.mpr h] with z hz hb
  exact hb ⟨ψ z,hz⟩ rfl

omit [MeasurableSingletonClass C] in
lemma joining_transport_invariant (hψ : Measurable ψ) (ρ : Measure W)
    (source target : W → Z) (hs : MeasurePreserving source ρ ξ)
    (ht : MeasurePreserving target ρ ξ) (D : C ≃ᵐ C)
    (hD : (ψ ∘ target) =ᵐ[ρ] (D ∘ ψ ∘ source)) :
    MeasurePreserving D (ξ.map ψ) (ξ.map ψ) := by
  refine ⟨D.measurable,?_⟩
  rw [←hs.map_eq,Measure.map_map hψ hs.measurable,
    Measure.map_map D.measurable (hψ.comp hs.measurable),←Measure.map_congr hD,
    ←Measure.map_map hψ ht.measurable,ht.map_eq]
  rw [←Measure.map_map hψ hs.measurable,hs.map_eq]

lemma positiveLevel_mass_transport (hψ : Measurable ψ) (D : C ≃ᵐ C)
    (hD : MeasurePreserving D (ξ.map ψ) (ξ.map ψ)) (b : C) :
    ξ {z | ψ z = D b} = ξ {z | ψ z = b} := by
  have h := hD.measure_preimage (measurableSet_singleton (D b)).nullMeasurableSet
  have he : D ⁻¹' ({D b} : Set C) = {b} := by ext c; simp
  rw [he,Measure.map_apply hψ (measurableSet_singleton b),
    Measure.map_apply hψ (measurableSet_singleton (D b))] at h
  exact h.symm

public def positiveLevelsEquiv (hψ : Measurable ψ) (D : C ≃ᵐ C)
    (hD : MeasurePreserving D (ξ.map ψ) (ξ.map ψ)) :
    positiveLevels ξ ψ ≃ positiveLevels ξ ψ where
  toFun b := ⟨D b,by
    change ξ {z | ψ z = D b.val} ≠ 0
    rw [positiveLevel_mass_transport ξ ψ hψ D hD]
    exact b.property⟩
  invFun b := ⟨D.symm b,by
    have h := positiveLevel_mass_transport ξ ψ hψ D hD (D.symm b)
    rw [D.apply_symm_apply] at h
    change ξ {z | ψ z = D.symm b.val} ≠ 0
    rw [←h]
    exact b.property⟩
  left_inv b := Subtype.ext (D.symm_apply_apply b)
  right_inv b := Subtype.ext (D.apply_symm_apply b)

omit [MeasurableSpace C] [MeasurableSingletonClass C] in

lemma finite_positive_level_mass (v : Lp ℂ 2 ξ) (c : C → ℂ)
    (hcoord : ∀ᵐ z ∂ξ, c (ψ z) = v z) (hpos : ∀ᵐ z ∂ξ, v z ≠ 0)
    (b : positiveLevels ξ ψ) : ξ {z | ψ z = b.val} < ∞ := by
  have hb : c b.val ≠ 0 := by
    intro hb
    have he : ∀ᵐ z ∂ξ, ψ z ≠ b.val := by
      filter_upwards [hcoord,hpos] with z hz hp he
      exact hp (hz.symm.trans ((congrArg c he).trans hb))
    exact b.property (by simpa only [ae_iff,not_not] using he)
  have hi : Integrable (fun z => ‖v z‖ ^ 2) ξ := (Lp.memLp v).integrable_norm_pow (by decide : 2 ≠ 0)
  have hbound := hi.measure_ge_lt_top (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hb))
  apply lt_of_le_of_lt _ hbound
  apply measure_mono_ae
  filter_upwards [hcoord] with z hz hzb
  change ‖c b.val‖ ^ 2 ≤ ‖v z‖ ^ 2
  rw [←hz,hzb]
end

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace ArrayObjects.Object.Rolled
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
    (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]
    (hM : M.IsSaturated) (hk : 3 ≤ Fintype.card I)
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p))
    (S : Set (RawLabel M))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S})
    (E : BorelFibreEnumeration S)
    (Eπ : BorelFibreEnumeration (exactCodeSet (M.ownKernel 0) Λ (tupleParameter M)))
    (Eσ : BorelFibreEnumeration (rawExactSquare M Λ)) (s t : I) (hst : s ≠ t)

include hM hk hL hm hind hS Eπ Eσ hst in
lemma exists_raw_finite_levels :
    ∃ ψ : RawLabel M → LabelOrbitVector,
      Measurable ψ ∧
      (positiveLevels (E.measure (M.parameterLaw 0)) ψ).Countable ∧
      (∀ᵐ u ∂M.parameterLaw 0, ∀ q, (u,q) ∈ S →
        ψ (u,q) ∈ positiveLevels (E.measure (M.parameterLaw 0)) ψ) ∧
      (∀ b : positiveLevels (E.measure (M.parameterLaw 0)) ψ,
        E.measure (M.parameterLaw 0) {z | ψ z = b.val} < ∞) ∧
      (∀ᵐ u ∂M.parameterLaw 0, ∀ b : positiveLevels (E.measure (M.parameterLaw 0)) ψ,
        {q | (u,q) ∈ S ∧ ψ (u,q) = b.val}.Finite) ∧
      MeasurePreserving labelShiftFirst ((E.measure (M.parameterLaw 0)).map ψ)
        ((E.measure (M.parameterLaw 0)).map ψ) ∧
      MeasurePreserving labelShiftSecond ((E.measure (M.parameterLaw 0)).map ψ)
        ((E.measure (M.parameterLaw 0)).map ψ) ∧
      (∀ᵐ p ∂M.parameterLaw 1, ∀ a, (p,a) ∈ exactCodeSet (M.ownKernel 0) Λ (tupleParameter M) →
        ψ (tupleParameter M p t,a t) = labelShiftFirst (ψ (tupleParameter M p s,a s))) ∧
      (∀ᵐ u ∂M.parameterLaw 0, ∀ q, (u,q) ∈ S →
        ψ (rawLabelTime M (u,q)) = labelShiftSecond (ψ (u,q))) := by
  obtain ⟨ψ,v,hψ,hzero,hpos,htr,htime,R,hRc,hR⟩ :=
    rawCounting_exists_orbit M Λ hM hk hL hm hind S hS E Eπ Eσ s t hst
  have hBc := positiveLevels_countable (E.measure (M.parameterLaw 0)) ψ R hRc hR
  let : Countable (positiveLevels (E.measure (M.parameterLaw 0)) ψ) := hBc.to_subtype
  have hb (b : positiveLevels (E.measure (M.parameterLaw 0)) ψ) :
      E.measure (M.parameterLaw 0) {z | ψ z = b.val} < ∞ := by
    apply finite_positive_level_mass _ ψ v (fun c => c (0,0))
      (Filter.Eventually.of_forall hzero) _ b
    filter_upwards [hpos] with z hz
    intro he
    rw [he,Complex.zero_re] at hz
    exact lt_irrefl _ hz
  refine ⟨ψ,hψ,hBc,E.ae_fibre_all _ (ae_mem_positiveLevels _ ψ R hRc hR),hb,?_,?_,?_,
    Eπ.ae_fibre_all _ htr,E.ae_fibre_all _ htime⟩
  · apply ae_all_iff.mpr
    intro b
    exact E.ae_finite_level _ {z | ψ z = b.val} (measurableSet_eq_fun hψ measurable_const) (hb b)
  · exact joining_transport_invariant _ ψ hψ _ (rawLabelSlot M s) (rawLabelSlot M t)
      (rawCounting_coordinate_preserving M Λ hk hm hind S hS E Eπ s)
      (rawCounting_coordinate_preserving M Λ hk hm hind S hS E Eπ t) labelShiftFirst htr
  · exact joining_transport_invariant _ ψ hψ _ id (rawLabelTime M) (MeasurePreserving.id _)
      (rawCounting_time_preserving M Λ s hL hm S hS E) labelShiftSecond htime
end ArrayObjects.Object.Rolled

end Rokhlin

end

end OAI


-- ==== OrbitCancellation.lean ====

namespace OAI

noncomputable section

namespace Rokhlin

section
open MeasureTheory ProbabilityTheory Set
local instance : MeasurableSpace Circle := OAI.Rokhlin.circleMeasSpaceDef
local instance : BorelSpace Circle := OAI.Rokhlin.circleBorelSpaceDef
variable {P U Y I : Type*} [MeasurableSpace P] [MeasurableSpace U] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y] [Fintype I] [DecidableEq I]
  (κ : Kernel U Y) [IsMarkovKernel κ] (Λ : Kernel P (I → Y)) [IsMarkovKernel Λ]
  (u : P → I → U) (S : Set (U × HilbertCode κ))

public def localProjectiveGroup (a : U) : Subgroup (ProjectiveCircle (κ a)) :=
  Subgroup.closure {g | ∃ q, (a,q) ∈ S ∧ HilbertCode.projective a q = g}

omit [DecidableEq I] in
lemma localProjectiveGroup_eq (p : P) (i : I)
    (hm : ∀ j, MeasurePreserving (fun y : I → Y => y j) (Λ p) (κ (u p j)))
    (hS : {q | ∃ a, (p,a) ∈ exactCodeSet κ Λ u ∧ a i = q} = {q | (u p i,q) ∈ S}) :
    localProjectiveGroup κ S (u p i) = (exactProjectiveSlot (Λ p) (fun j => κ (u p j)) i).range := by
  unfold localProjectiveGroup
  have he : {g : ProjectiveCircle (κ (u p i)) | ∃ q, (u p i,q) ∈ S ∧ HilbertCode.projective (u p i) q = g} =
      {g | ∃ q : ExactCodeSlot κ Λ u p i, HilbertCode.projective (u p i) q.val = g} := by
    ext g
    constructor
    · rintro ⟨q,hq,he⟩
      exact ⟨⟨q,(Set.ext_iff.mp hS q).mpr hq⟩,he⟩
    · rintro ⟨q,he⟩
      exact ⟨q.val,(Set.ext_iff.mp hS q.val).mp q.property,he⟩
  rw [he,codeSlot_projective_range κ Λ u p hm i,Subgroup.closure_eq]

omit [DecidableEq I] in
public def localCodeEquivSlot (p : P) (i : I)
    (hS : {q | ∃ a, (p,a) ∈ exactCodeSet κ Λ u ∧ a i = q} = {q | (u p i,q) ∈ S}) :
    {q // (u p i,q) ∈ S} ≃ ExactCodeSlot κ Λ u p i := Equiv.setCongr hS.symm

omit [DecidableEq I] in

public def localCodeEquivGroup (p : P) (i : I)
    (hm : ∀ j, MeasurePreserving (fun y : I → Y => y j) (Λ p) (κ (u p j)))
    (hS : {q | ∃ a, (p,a) ∈ exactCodeSet κ Λ u ∧ a i = q} = {q | (u p i,q) ∈ S}) :
    {q // (u p i,q) ∈ S} ≃ localProjectiveGroup κ S (u p i) :=
  (localCodeEquivSlot κ Λ u S p i hS).trans ((codeSlotEquivProjective κ Λ u p hm i).trans
    (MulEquiv.subgroupCongr (localProjectiveGroup_eq κ Λ u S p i hm hS).symm).toEquiv)

omit [DecidableEq I] in
lemma localCodeEquivGroup_val (p : P) (i : I)
    (hm : ∀ j, MeasurePreserving (fun y : I → Y => y j) (Λ p) (κ (u p j)))
    (hS : {q | ∃ a, (p,a) ∈ exactCodeSet κ Λ u ∧ a i = q} = {q | (u p i,q) ∈ S})
    (q : {q // (u p i,q) ∈ S}) :
    (localCodeEquivGroup κ Λ u S p i hm hS q).val = HilbertCode.projective (u p i) q.val := rfl

public def localProjectiveMatching (hk : 3 ≤ Fintype.card I) (p : P)
    (hm : ∀ j, MeasurePreserving (fun y : I → Y => y j) (Λ p) (κ (u p j)))
    (hind : ∀ j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Y => y t) (Λ p)) (i j : I)
    (hSi : {q | ∃ a, (p,a) ∈ exactCodeSet κ Λ u ∧ a i = q} = {q | (u p i,q) ∈ S})
    (hSj : {q | ∃ a, (p,a) ∈ exactCodeSet κ Λ u ∧ a j = q} = {q | (u p j,q) ∈ S}) :
    localProjectiveGroup κ S (u p i) ≃* localProjectiveGroup κ S (u p j) :=
  (MulEquiv.subgroupCongr (localProjectiveGroup_eq κ Λ u S p i hm hSi)).trans
    ((exactProjectiveMatching hk (Λ p) (fun j => κ (u p j)) hm hind i j).trans
      (MulEquiv.subgroupCongr (localProjectiveGroup_eq κ Λ u S p j hm hSj).symm))
end

section
open MeasureTheory ProbabilityTheory Set
local instance : MeasurableSpace Circle := OAI.Rokhlin.circleMeasSpaceDef
local instance : BorelSpace Circle := OAI.Rokhlin.circleBorelSpaceDef
variable {U Y : Type*} [MeasurableSpace U] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y] (κ : Kernel U Y) [IsMarkovKernel κ]
    (S : Set (U × HilbertCode κ)) (a b : U)
    (e : {q // (a,q) ∈ S} ≃ {q // (b,q) ∈ S})
    (F : ProjectiveCircle (κ a) ≃* ProjectiveCircle (κ b))
    (he : ∀ q, F (HilbertCode.projective a q.val) = HilbertCode.projective b (e q).val)
include he in
lemma localProjectiveGroup_map :
    (localProjectiveGroup κ S a).map F.toMonoidHom = localProjectiveGroup κ S b := by
  unfold localProjectiveGroup
  rw [MonoidHom.map_closure]
  congr 1
  ext g
  constructor
  · rintro ⟨f,⟨q,hq,rfl⟩,rfl⟩
    exact ⟨(e ⟨q,hq⟩).val,(e ⟨q,hq⟩).property,(he ⟨q,hq⟩).symm⟩
  · rintro ⟨q,hq,rfl⟩
    refine ⟨HilbertCode.projective a (e.symm ⟨q,hq⟩).val,
      ⟨(e.symm ⟨q,hq⟩).val,(e.symm ⟨q,hq⟩).property,rfl⟩,?_⟩
    change F (HilbertCode.projective a (e.symm ⟨q,hq⟩).val) = _
    simpa only [e.apply_symm_apply] using he (e.symm ⟨q,hq⟩)

public def localProjectiveTransport : localProjectiveGroup κ S a ≃* localProjectiveGroup κ S b :=
  (F.subgroupMap (localProjectiveGroup κ S a)).trans
    (MulEquiv.subgroupCongr (localProjectiveGroup_map κ S a b e F he))

lemma localProjectiveTransport_val (g : localProjectiveGroup κ S a) :
    (localProjectiveTransport κ S a b e F he g).val = F g.val := rfl
end

section
open MeasureTheory ProbabilityTheory Set
local instance : MeasurableSpace Circle := OAI.Rokhlin.circleMeasSpaceDef
local instance : BorelSpace Circle := OAI.Rokhlin.circleBorelSpaceDef
variable {P U Y I : Type*} [MeasurableSpace P] [MeasurableSpace U] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y] [Fintype I] [DecidableEq I]
  (κ : Kernel U Y) [IsMarkovKernel κ] (Λ : Kernel P (I → Y)) [IsMarkovKernel Λ]
  (u : P → I → U) (S : Set (U × HilbertCode κ))
lemma localProjectiveMatching_code (hk : 3 ≤ Fintype.card I) (p : P)
    (hm : ∀ j, MeasurePreserving (fun y : I → Y => y j) (Λ p) (κ (u p j)))
    (hind : ∀ j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Y => y t) (Λ p)) (i j : I)
    (hSi : {q | ∃ a, (p,a) ∈ exactCodeSet κ Λ u ∧ a i = q} = {q | (u p i,q) ∈ S})
    (hSj : {q | ∃ a, (p,a) ∈ exactCodeSet κ Λ u ∧ a j = q} = {q | (u p j,q) ∈ S})
    (a : I → HilbertCode κ) (ha : (p,a) ∈ exactCodeSet κ Λ u) :
    localProjectiveMatching κ Λ u S hk p hm hind i j hSi hSj
      (localCodeEquivGroup κ Λ u S p i hm hSi
        ⟨a i,(Set.ext_iff.mp hSi _).mp ⟨a,ha,rfl⟩⟩) =
    localCodeEquivGroup κ Λ u S p j hm hSj
        ⟨a j,(Set.ext_iff.mp hSj _).mp ⟨a,ha,rfl⟩⟩ := by
  let v : exactProjectiveTuples (Λ p) (fun t => κ (u p t)) :=
    ⟨fun t => HilbertCode.projective (u p t) (a t),exact_code_projective_mem κ Λ u hm ha⟩
  let ei := MonoidHom.ofInjective (exactProjectiveSlot_injective hk (Λ p) (fun t => κ (u p t)) hm hind i)
  let ej := MonoidHom.ofInjective (exactProjectiveSlot_injective hk (Λ p) (fun t => κ (u p t)) hm hind j)
  apply Subtype.ext
  change (ej (ei.symm (ei v))).val = (ej v).val
  rw [ei.symm_apply_apply]
end

section
open MeasureTheory ProbabilityTheory Set
local instance : MeasurableSpace Circle := OAI.Rokhlin.circleMeasSpaceDef
local instance : BorelSpace Circle := OAI.Rokhlin.circleBorelSpaceDef
open scoped Classical
variable {U Y C : Type*} [MeasurableSpace U] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y] (κ : Kernel U Y) [IsMarkovKernel κ]
    (S : Set (U × HilbertCode κ))

public def localGroupCode (a : U) (g : localProjectiveGroup κ S a) : HilbertCode κ :=
  if h : ∃ q, (a,q) ∈ S ∧ HilbertCode.projective a q = g.val then h.choose
  else HilbertCode.encode a 0

lemma localGroupCode_equiv (a : U)
    (e : {q // (a,q) ∈ S} ≃ localProjectiveGroup κ S a)
    (he : ∀ q, (e q).val = HilbertCode.projective a q.val)
    (q : {q // (a,q) ∈ S}) : localGroupCode κ S a (e q) = q.val := by
  have h : ∃ r, (a,r) ∈ S ∧ HilbertCode.projective a r = (e q).val := ⟨q.val,q.property,(he q).symm⟩
  rw [localGroupCode,dif_pos h]
  have hh := h.choose_spec
  have heq : e ⟨h.choose,hh.1⟩ = e q := Subtype.ext ((he _).trans hh.2)
  exact congrArg Subtype.val (e.injective heq)

public def localGroupBlock (ψ : U × HilbertCode κ → C) (a : U) (g : localProjectiveGroup κ S a) : C :=
  ψ (a,localGroupCode κ S a g)

lemma localGroupBlock_equiv (ψ : U × HilbertCode κ → C) (a : U)
    (e : {q // (a,q) ∈ S} ≃ localProjectiveGroup κ S a)
    (he : ∀ q, (e q).val = HilbertCode.projective a q.val)
    (q : {q // (a,q) ∈ S}) : localGroupBlock κ S ψ a (e q) = ψ (a,q.val) := by
  unfold localGroupBlock
  rw [localGroupCode_equiv κ S a e he q]

lemma localProjectiveTransport_block (ψ : U × HilbertCode κ → C) (a b : U)
    (e : {q // (a,q) ∈ S} ≃ {q // (b,q) ∈ S})
    (F : ProjectiveCircle (κ a) ≃* ProjectiveCircle (κ b))
    (he : ∀ q, F (HilbertCode.projective a q.val) = HilbertCode.projective b (e q).val)
    (ea : {q // (a,q) ∈ S} ≃ localProjectiveGroup κ S a)
    (ha : ∀ q, (ea q).val = HilbertCode.projective a q.val)
    (eb : {q // (b,q) ∈ S} ≃ localProjectiveGroup κ S b)
    (hb : ∀ q, (eb q).val = HilbertCode.projective b q.val)
    (D : C → C) (hψ : ∀ q : {q // (a,q) ∈ S}, ψ (b,(e q).val) = D (ψ (a,q.val))) :
    ∀ g, localGroupBlock κ S ψ b (localProjectiveTransport κ S a b e F he g) =
      D (localGroupBlock κ S ψ a g) := by
  intro g
  obtain ⟨q,rfl⟩ := ea.surjective g
  have hh : localProjectiveTransport κ S a b e F he (ea q) = eb (e q) := by
    apply Subtype.ext
    rw [localProjectiveTransport_val,ha,he,hb]
  rw [hh,localGroupBlock_equiv κ S ψ b eb hb,localGroupBlock_equiv κ S ψ a ea ha]
  exact hψ q

variable {P I : Type*} [MeasurableSpace P] [Fintype I] [DecidableEq I]
    (Λ : Kernel P (I → Y)) [IsMarkovKernel Λ] (u : P → I → U)
lemma localProjectiveMatching_block (hk : 3 ≤ Fintype.card I) (p : P)
    (hm : ∀ j, MeasurePreserving (fun y : I → Y => y j) (Λ p) (κ (u p j)))
    (hind : ∀ j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Y => y t) (Λ p)) (i j : I)
    (hSi : {q | ∃ a, (p,a) ∈ exactCodeSet κ Λ u ∧ a i = q} = {q | (u p i,q) ∈ S})
    (hSj : {q | ∃ a, (p,a) ∈ exactCodeSet κ Λ u ∧ a j = q} = {q | (u p j,q) ∈ S})
    (ψ : U × HilbertCode κ → C) (D : C → C)
    (hψ : ∀ a, (p,a) ∈ exactCodeSet κ Λ u → ψ (u p j,a j) = D (ψ (u p i,a i))) :
    ∀ g, localGroupBlock κ S ψ (u p j)
      (localProjectiveMatching κ Λ u S hk p hm hind i j hSi hSj g) =
      D (localGroupBlock κ S ψ (u p i) g) := by
  intro g
  let e := localCodeEquivGroup κ Λ u S p i hm hSi
  obtain ⟨q,rfl⟩ := e.surjective g
  obtain ⟨a,ha,hai⟩ := (Set.ext_iff.mp hSi _).mpr q.property
  have hq : q = ⟨a i,(Set.ext_iff.mp hSi _).mp ⟨a,ha,rfl⟩⟩ := Subtype.ext hai.symm
  subst q
  change localGroupBlock κ S ψ (u p j)
    (localProjectiveMatching κ Λ u S hk p hm hind i j hSi hSj
      (localCodeEquivGroup κ Λ u S p i hm hSi _)) = _
  rw [localProjectiveMatching_code κ Λ u S hk p hm hind i j hSi hSj a ha]
  rw [localGroupBlock_equiv κ S ψ (u p j) _ (localCodeEquivGroup_val κ Λ u S p j hm hSj)]
  rw [localGroupBlock_equiv κ S ψ (u p i) _ (localCodeEquivGroup_val κ Λ u S p i hm hSi)]
  exact hψ a ha
end

section
open MeasureTheory ProbabilityTheory Set
local instance : MeasurableSpace Circle := OAI.Rokhlin.circleMeasSpaceDef
local instance : BorelSpace Circle := OAI.Rokhlin.circleBorelSpaceDef
variable {Y : Type*} [MeasurableSpace Y]

public def measurableCircleTime (E : Y ≃ᵐ Y) : MeasurableCircle Y ≃* MeasurableCircle Y where
  toFun f := ⟨(f : Y → Circle) ∘ E.symm,(measurableCircle_measurable Y f).comp E.symm.measurable⟩
  invFun f := ⟨(f : Y → Circle) ∘ E,(measurableCircle_measurable Y f).comp E.measurable⟩
  left_inv f := Subtype.ext (by funext y; exact congrArg f (E.symm_apply_apply y))
  right_inv f := Subtype.ext (by funext y; exact congrArg f (E.apply_symm_apply y))
  map_mul' f g := rfl

lemma measurableCircleTime_phase (E : Y ≃ᵐ Y) (μ ν : Measure Y)
    (hE : MeasurePreserving E μ ν) : (phaseSubgroup μ).map (measurableCircleTime E) = phaseSubgroup ν := by
  ext f
  constructor
  · rintro ⟨g,⟨c,hg⟩,rfl⟩
    exact ⟨c,(MeasurePreserving.symm E hE).quasiMeasurePreserving.ae_eq_comp hg⟩
  · rintro ⟨c,hf⟩
    refine ⟨(measurableCircleTime E).symm f,⟨c,hE.quasiMeasurePreserving.ae_eq_comp hf⟩,
      (measurableCircleTime E).apply_symm_apply f⟩

public def projectiveTime (E : Y ≃ᵐ Y) (μ ν : Measure Y) (hE : MeasurePreserving E μ ν) :
    ProjectiveCircle μ ≃* ProjectiveCircle ν :=
  QuotientGroup.congr (phaseSubgroup μ) (phaseSubgroup ν) (measurableCircleTime E) (measurableCircleTime_phase E μ ν hE)

lemma projectiveTime_apply (E : Y ≃ᵐ Y) (μ ν : Measure Y) (hE : MeasurePreserving E μ ν)
    (f : Y → Circle) (hf : Measurable f) :
    projectiveTime E μ ν hE (projectiveCircle μ f hf) =
      projectiveCircle ν (f ∘ E.symm) (hf.comp E.symm.measurable) := rfl

namespace HilbertCode
variable {U : Type*} [MeasurableSpace U] [MeasurableSpace.CountablyGenerated Y]
  {κ : Kernel U Y} [IsMarkovKernel κ]
lemma projective_transport (F : U → U) (E : Y ≃ᵐ Y) (q : HilbertCode κ)
    (hq : q.IsUnimodular) (hE : MeasurePreserving E (κ q.base) (κ (F q.base))) :
    projective (F q.base) (transport F E q) =
      projectiveTime E (κ q.base) (κ (F q.base)) hE (projective q.base q) := by
  rw [projective,projective,projectiveTime_apply,projectiveCircle_eq_iff]
  obtain ⟨c,hc,hr⟩ := transport_representative F E q hq hE
  let d : Circle := ⟨c,mem_sphere_zero_iff_norm.mpr hc⟩
  refine ⟨d,?_⟩
  have ht := circleRep_ae (transport F E q) (transport_unimodular F E q)
  have hs := (MeasurePreserving.symm E hE).quasiMeasurePreserving.ae_eq_comp (circleRep_ae q hq)
  filter_upwards [ht,hr,hs] with y hty hry hsy
  apply Circle.coe_injective
  exact hty.trans (hry.trans (congrArg (c * ·) hsy.symm))
end HilbertCode
end

section
open MeasureTheory Set
variable {U P B : Type*} [MeasurableSpace U] [StandardBorelSpace U]
  [MeasurableSpace P] [StandardBorelSpace P]
  (ν : Measure U) [IsProbabilityMeasure ν] (π : Measure P) [IsProbabilityMeasure π]
  (s t : P → U) (hst : MeasurePreserving (fun p => (s p,t p)) π (ν.prod ν))
  (A : U → Type*) [∀ u, Group (A u)] (block : ∀ u, A u → B) (D : B ≃ B)

include hst in

lemma exists_block_preserving_trivialization
    (h : ∀ᵐ p ∂π, ∃ e : A (s p) ≃* A (t p), ∀ a, block (t p) (e a) = D (block (s p) a)) :
    ∃ u₀ : U, ∀ᵐ u ∂ν, ∃ J : A u₀ ≃* A u, ∀ a, block u (J a) = block u₀ a := by
  have hp : ∀ᵐ z ∂ν.prod ν, ∃ e : A z.1 ≃* A z.2,
      ∀ a, block z.2 (e a) = D (block z.1 a) := by
    rw [←hst.map_eq]
    exact ae_map_descent π hst.measurable h
  obtain ⟨uS,huS⟩ := (Measure.ae_ae_of_ae_prod hp).exists
  obtain ⟨u₀,e₀,he₀⟩ := huS.exists
  refine ⟨u₀,huS.mono ?_⟩
  intro u hu
  obtain ⟨e,he⟩ := hu
  refine ⟨e₀.symm.trans e,fun a => ?_⟩
  change block u (e (e₀.symm a)) = block u₀ a
  rw [he,←he₀,e₀.apply_symm_apply]

include hst in
lemma exists_good_block_preserving_trivialization (Q : U → Prop) (hQ : ∀ᵐ u ∂ν, Q u)
    (h : ∀ᵐ p ∂π, ∃ e : A (s p) ≃* A (t p), ∀ a, block (t p) (e a) = D (block (s p) a)) :
    ∃ u₀ : U, Q u₀ ∧ ∀ᵐ u ∂ν, ∃ J : A u₀ ≃* A u, ∀ a, block u (J a) = block u₀ a := by
  obtain ⟨v,hv⟩ := exists_block_preserving_trivialization ν π s t hst A block D h
  obtain ⟨u₀,hu₀,e,he⟩ := (hQ.and hv).exists
  refine ⟨u₀,hu₀,hv.mono ?_⟩
  intro u hu
  obtain ⟨e',he'⟩ := hu
  refine ⟨e.symm.trans e',fun a => ?_⟩
  change block u (e' (e.symm a)) = _
  rw [he',←he,e.apply_symm_apply]

omit [StandardBorelSpace U] in

lemma exists_block_automorphism
    (u₀ : U) (hJ : ∀ᵐ u ∂ν, ∃ J : A u₀ ≃* A u, ∀ a, block u (J a) = block u₀ a)
    (T : U → U) (hT : MeasurePreserving T ν ν) (S : B ≃ B)
    (ht : ∀ᵐ u ∂ν, ∃ τ : A u ≃* A (T u), ∀ a, block (T u) (τ a) = S (block u a)) :
    ∃ G : A u₀ ≃* A u₀, ∀ a, block u₀ (G a) = S.symm (block u₀ a) := by
  obtain ⟨u,hu,htu,htime⟩ := (hJ.and ((hT.quasiMeasurePreserving.ae hJ).and ht)).exists
  obtain ⟨J,hJ₁⟩ := hu
  obtain ⟨J',hJ₂⟩ := htu
  obtain ⟨τ,hτ⟩ := htime
  let V : A u₀ ≃* A u₀ := J.trans (τ.trans J'.symm)
  have hV (a) : block u₀ (V a) = S (block u₀ a) := by
    change block u₀ (J'.symm (τ (J a))) = _
    rw [←hJ₂,J'.apply_symm_apply,hτ,hJ₁]
  refine ⟨V.symm,fun a => ?_⟩
  apply S.injective
  rw [S.apply_symm_apply,←hV,V.apply_symm_apply]
end

namespace ArrayObjects.Object.Rolled
open MeasureTheory ProbabilityTheory Set
universe u
local instance : MeasurableSpace Circle := OAI.Rokhlin.circleMeasSpaceDef
local instance : BorelSpace Circle := OAI.Rokhlin.circleBorelSpaceDef
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
    (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (S : Set (RawLabel M))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S})

include hm hS in
omit [DecidableEq I] in
lemma localGraph_group_equiv (i : I) :
    ∀ᵐ a ∂M.parameterLaw 0, ∃ e : {q // (a,q) ∈ S} ≃ localProjectiveGroup (M.ownKernel 0) S a,
      ∀ q, (e q).val = HilbertCode.projective a q.val := by
  have hp : ∀ᵐ p ∂M.parameterLaw 1,
      ∃ e : {q // (tupleParameter M p i,q) ∈ S} ≃
        localProjectiveGroup (M.ownKernel 0) S (tupleParameter M p i),
        ∀ q, (e q).val = HilbertCode.projective (tupleParameter M p i) q.val := by
    filter_upwards [hS] with p hp
    exact ⟨localCodeEquivGroup (M.ownKernel 0) Λ (tupleParameter M) S p i (hm p) (hp i),
      localCodeEquivGroup_val (M.ownKernel 0) Λ (tupleParameter M) S p i (hm p) (hp i)⟩
  have hd := ae_map_descent (P := fun a =>
    ∃ e : {q // (a,q) ∈ S} ≃ localProjectiveGroup (M.ownKernel 0) S a,
      ∀ q, (e q).val = HilbertCode.projective a q.val)
    (M.parameterLaw 1) (measurable_plane 0 0 i) hp
  rwa [M.parameterLaw_consistent 0 0 i] at hd

include hm hS in
lemma localGraph_matching_blocks {C : Type*} (hk : 3 ≤ Fintype.card I)
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p)) (s t : I)
    (ψ : RawLabel M → C) (D : C → C)
    (hψ : ∀ᵐ p ∂M.parameterLaw 1, ∀ a, (p,a) ∈ exactCodeSet (M.ownKernel 0) Λ (tupleParameter M) →
      ψ (tupleParameter M p t,a t) = D (ψ (tupleParameter M p s,a s))) :
    ∀ᵐ p ∂M.parameterLaw 1,
      ∃ e : localProjectiveGroup (M.ownKernel 0) S (tupleParameter M p s) ≃*
          localProjectiveGroup (M.ownKernel 0) S (tupleParameter M p t),
        ∀ g, localGroupBlock (M.ownKernel 0) S ψ (tupleParameter M p t) (e g) =
          D (localGroupBlock (M.ownKernel 0) S ψ (tupleParameter M p s) g) := by
  filter_upwards [hS,hψ] with p hp hψ
  exact ⟨localProjectiveMatching (M.ownKernel 0) Λ (tupleParameter M) S hk p (hm p) (hind p) s t (hp s) (hp t),
    localProjectiveMatching_block (M.ownKernel 0) S Λ (tupleParameter M) hk p (hm p) (hind p) s t
      (hp s) (hp t) ψ D hψ⟩

include hm hS in
omit [DecidableEq I] in
lemma localGraph_time_blocks {C : Type*} (i : I)
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M)
    (ψ : RawLabel M → C) (D : C → C)
    (hψ : ∀ᵐ a ∂M.parameterLaw 0, ∀ q, (a,q) ∈ S → ψ (rawLabelTime M (a,q)) = D (ψ (a,q))) :
    ∀ᵐ a ∂M.parameterLaw 0,
      ∃ τ : localProjectiveGroup (M.ownKernel 0) S a ≃*
          localProjectiveGroup (M.ownKernel 0) S (amap M.timeU 0 a),
        ∀ g, localGroupBlock (M.ownKernel 0) S ψ (amap M.timeU 0 a) (τ g) =
          D (localGroupBlock (M.ownKernel 0) S ψ a g) := by
  classical
  have heq := localGraph_group_equiv M Λ hm S hS i
  filter_upwards [localGraph_time_equiv M Λ i hL hm S hS,
    M.ownKernel_time_preserving 0,localGraph_code_properties M Λ i S hS,
    heq,(M.parameterLaw_invariant 0).quasiMeasurePreserving.ae heq,hψ]
      with a hcode htime hprop hea heb hψ
  obtain ⟨e,he⟩ := hcode
  obtain ⟨ea,ha⟩ := hea
  obtain ⟨eb,hb⟩ := heb
  let F := projectiveTime (amapEquiv M.timeY 0) (M.ownKernel 0 a)
    (M.ownKernel 0 (amap M.timeU 0 a)) htime
  have hf (q : {q // (a,q) ∈ S}) : F (HilbertCode.projective a q.val) =
      HilbertCode.projective (amap M.timeU 0 a) (e q).val := by
    rw [he]
    have hq := hprop q.val q.property
    have hh (b : Arr I M.U 0) (hb : q.val.base = b)
        (ht : MeasurePreserving (amapEquiv M.timeY 0) (M.ownKernel 0 b)
          (M.ownKernel 0 (amap M.timeU 0 b))) :
        projectiveTime (amapEquiv M.timeY 0) (M.ownKernel 0 b)
          (M.ownKernel 0 (amap M.timeU 0 b)) ht (HilbertCode.projective b q.val) =
        HilbertCode.projective (amap M.timeU 0 b)
          (HilbertCode.transport (amap M.timeU 0) (amapEquiv M.timeY 0) q.val) := by
      subst b
      exact (HilbertCode.projective_transport (amap M.timeU 0) (amapEquiv M.timeY 0)
        q.val hq.2.2 ht).symm
    exact hh a hq.1 htime
  refine ⟨localProjectiveTransport (M.ownKernel 0) S a (amap M.timeU 0 a) e F hf,?_⟩
  apply localProjectiveTransport_block (M.ownKernel 0) S ψ a (amap M.timeU 0 a) e F hf ea ha eb hb D
  intro q
  rw [he]
  exact hψ q.val q.property
end ArrayObjects.Object.Rolled

section
open MeasureTheory ProbabilityTheory Set
variable {U Y C : Type*} [MeasurableSpace U] [StandardBorelSpace U]
    [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
    (κ : Kernel U Y) [IsMarkovKernel κ] (S : Set (U × HilbertCode κ))
    (E : BorelFibreEnumeration S)

include E in
omit [StandardBorelSpace U] in
lemma localGroup_countable (a : U)
    (e : {q // (a,q) ∈ S} ≃ localProjectiveGroup κ S a) :
    Countable (localProjectiveGroup κ S a) := by
  have hc : {q | (a,q) ∈ S}.Countable := by
    apply (Set.countable_range (fun n => E.section_ n a)).mono
    intro q hq
    obtain ⟨n,_,hn⟩ := E.cover a q hq
    exact ⟨n,hn⟩
  let : Countable {q // (a,q) ∈ S} := hc.to_subtype
  exact e.symm.injective.countable

omit [StandardBorelSpace U] in
lemma localGroupBlock_symm (ψ : U × HilbertCode κ → C) (a : U)
    (e : {q // (a,q) ∈ S} ≃ localProjectiveGroup κ S a)
    (he : ∀ q, (e q).val = HilbertCode.projective a q.val)
    (g : localProjectiveGroup κ S a) :
    localGroupBlock κ S ψ a g = ψ (a,(e.symm g).val) := by
  have h := localGroupBlock_equiv κ S ψ a e he (e.symm g)
  simpa only [e.apply_symm_apply] using h

omit [StandardBorelSpace U] in
lemma localGroupBlock_finite (ψ : U × HilbertCode κ → C) (a : U)
    (e : {q // (a,q) ∈ S} ≃ localProjectiveGroup κ S a)
    (he : ∀ q, (e q).val = HilbertCode.projective a q.val) (b : C)
    (hb : {q | (a,q) ∈ S ∧ ψ (a,q) = b}.Finite) :
    {g | localGroupBlock κ S ψ a g = b}.Finite := by
  apply Set.Finite.of_injOn (f := fun g => (e.symm g).val) _ _ hb
  · intro g hg
    exact ⟨(e.symm g).property,(localGroupBlock_symm κ S ψ a e he g).symm.trans hg⟩
  · intro g _ h _ heq
    exact e.symm.injective (Subtype.ext heq)

variable (ν : Measure U) [IsProbabilityMeasure ν] (ψ : U × HilbertCode κ → C)
    (a₀ : U)
    (hJ : ∀ᵐ a ∂ν, ∃ J : localProjectiveGroup κ S a₀ ≃* localProjectiveGroup κ S a,
      ∀ g, localGroupBlock κ S ψ a (J g) = localGroupBlock κ S ψ a₀ g)
    (he : ∀ᵐ a ∂ν, ∃ e : {q // (a,q) ∈ S} ≃ localProjectiveGroup κ S a,
      ∀ q, (e q).val = HilbertCode.projective a q.val)

include hJ he in
lemma localGroupBlock_nonempty (b : positiveLevels (E.measure ν) ψ) :
    {g | localGroupBlock κ S ψ a₀ g = b.val}.Nonempty := by
  by_contra hn
  have hz : ∀ᵐ z ∂E.measure ν, ψ z ≠ b.val := by
    filter_upwards [E.ae_mem ν,E.ae_base ν hJ,E.ae_base ν he] with z hz hj he
    obtain ⟨J,hj⟩ := hj
    obtain ⟨e,he⟩ := he
    intro hzb
    apply hn
    refine ⟨J.symm (e ⟨z.2,hz⟩),?_⟩
    change localGroupBlock κ S ψ a₀ (J.symm (e ⟨z.2,hz⟩)) = b.val
    rw [←hj,J.apply_symm_apply,localGroupBlock_equiv κ S ψ z.1 e he]
    exact hzb
  exact b.property (by simpa only [ae_iff,not_not] using hz)
end

section
open MeasureTheory ProbabilityTheory Set
variable {U Y C : Type*} [MeasurableSpace U] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y]
    (κ : Kernel U Y) [IsMarkovKernel κ] (S : Set (U × HilbertCode κ))
    (ψ : U × HilbertCode κ → C)

lemma localBlock_card_le (a₀ a : U) (b : C)
    (hb : {g : localProjectiveGroup κ S a₀ | localGroupBlock κ S ψ a₀ g = b}.Finite)
    (J : localProjectiveGroup κ S a₀ ≃* localProjectiveGroup κ S a)
    (hJ : ∀ g, localGroupBlock κ S ψ a (J g) = localGroupBlock κ S ψ a₀ g)
    (e : {q // (a,q) ∈ S} ≃ localProjectiveGroup κ S a)
    (he : ∀ q, (e q).val = HilbertCode.projective a q.val) :
    ∃ h : {q | (a,q) ∈ S ∧ ψ (a,q) = b}.Finite, h.toFinset.card ≤ hb.toFinset.card := by
  classical
  let A : Set (HilbertCode κ) := {q | (a,q) ∈ S ∧ ψ (a,q) = b}
  let B : Set (localProjectiveGroup κ S a₀) := {g | localGroupBlock κ S ψ a₀ g = b}
  let map : A → B := fun q => ⟨J.symm (e ⟨q.val,q.property.1⟩),by
    change localGroupBlock κ S ψ a₀ (J.symm (e ⟨q.val,q.property.1⟩)) = b
    rw [←hJ,J.apply_symm_apply,localGroupBlock_equiv κ S ψ a e he]
    exact q.property.2⟩
  have hi : Function.Injective map := by
    intro q r h
    have h' := J.symm.injective (congrArg Subtype.val h)
    have hh : (⟨q.val,q.property.1⟩ : {q // (a,q) ∈ S}) = ⟨r.val,r.property.1⟩ := e.injective h'
    exact Subtype.ext (Subtype.mk.inj hh)
  let : Finite B := hb.to_subtype
  let : Finite A := Finite.of_injective map hi
  have hf : A.Finite := Set.toFinite A
  refine ⟨hf,?_⟩
  have h := Nat.card_le_card_of_injective map hi
  change A.ncard ≤ B.ncard at h
  rw [Set.ncard_eq_toFinset_card A hf,Set.ncard_eq_toFinset_card B hb] at h
  exact h
end

namespace ArrayObjects.Object.Rolled

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

section FiniteBlocks
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
    (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]
    (hM : M.IsSaturated) (hk : 3 ≤ Fintype.card I)
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p))
    (S : Set (RawLabel M))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S})
    (E : BorelFibreEnumeration S)
    (Eπ : BorelFibreEnumeration (exactCodeSet (M.ownKernel 0) Λ (tupleParameter M)))
    (Eσ : BorelFibreEnumeration (rawExactSquare M Λ)) (s t : I) (hst : s ≠ t)

include hM hk hL hm hind hS Eπ Eσ hst in
lemma exists_raw_finite_blocks :
    ∃ (ψ : RawLabel M → LabelOrbitVector) (a₀ : Arr I M.U 0),
      Measurable ψ ∧
      (positiveLevels (E.measure (M.parameterLaw 0)) ψ).Countable ∧
      Countable (localProjectiveGroup (M.ownKernel 0) S a₀) ∧
      (∀ g : localProjectiveGroup (M.ownKernel 0) S a₀,
        localGroupBlock (M.ownKernel 0) S ψ a₀ g ∈ positiveLevels (E.measure (M.parameterLaw 0)) ψ) ∧
      (∀ b : positiveLevels (E.measure (M.parameterLaw 0)) ψ,
        {g | localGroupBlock (M.ownKernel 0) S ψ a₀ g = b.val}.Finite ∧
        {g | localGroupBlock (M.ownKernel 0) S ψ a₀ g = b.val}.Nonempty) ∧
      (∀ᵐ a ∂M.parameterLaw 0,
        ∃ J : localProjectiveGroup (M.ownKernel 0) S a₀ ≃* localProjectiveGroup (M.ownKernel 0) S a,
          ∀ g, localGroupBlock (M.ownKernel 0) S ψ a (J g) = localGroupBlock (M.ownKernel 0) S ψ a₀ g) ∧
      (∃ G : localProjectiveGroup (M.ownKernel 0) S a₀ ≃* localProjectiveGroup (M.ownKernel 0) S a₀,
        ∀ g, localGroupBlock (M.ownKernel 0) S ψ a₀ (G g) =
          labelShiftSecond.symm (localGroupBlock (M.ownKernel 0) S ψ a₀ g)) ∧
      (∀ᵐ a ∂M.parameterLaw 0, ∀ b : positiveLevels (E.measure (M.parameterLaw 0)) ψ,
        {q | (a,q) ∈ S ∧ ψ (a,q) = b.val}.Finite) ∧
      (∀ᵐ a ∂M.parameterLaw 0, ∀ q, (a,q) ∈ S →
        ψ (a,q) ∈ positiveLevels (E.measure (M.parameterLaw 0)) ψ) ∧
      (∀ᵐ a ∂M.parameterLaw 0, ∀ q, (a,q) ∈ S →
        ψ (rawLabelTime M (a,q)) = labelShiftSecond (ψ (a,q))) := by
  obtain ⟨ψ,hψ,hBc,hpos,hfinite,hfib,hD,hV,htr,ht⟩ :=
    exists_raw_finite_levels M Λ hM hk hL hm hind S hS E Eπ Eσ s t hst
  let A : Arr I M.U 0 → Type _ := fun a => localProjectiveGroup (M.ownKernel 0) S a
  let block := localGroupBlock (M.ownKernel 0) S ψ
  have heq := localGraph_group_equiv M Λ hm S hS s
  let Q : Arr I M.U 0 → Prop := fun a =>
    (∃ e : {q // (a,q) ∈ S} ≃ A a, ∀ q, (e q).val = HilbertCode.projective a q.val) ∧
    (∀ q, (a,q) ∈ S → ψ (a,q) ∈ positiveLevels (E.measure (M.parameterLaw 0)) ψ) ∧
    (∀ b : positiveLevels (E.measure (M.parameterLaw 0)) ψ,
      {q | (a,q) ∈ S ∧ ψ (a,q) = b.val}.Finite)
  have hQ : ∀ᵐ a ∂M.parameterLaw 0, Q a := heq.and (hpos.and hfib)
  obtain ⟨a₀,ha₀,hJ⟩ := exists_good_block_preserving_trivialization
    (M.parameterLaw 0) (M.parameterLaw 1) (fun p => tupleParameter M p s) (fun p => tupleParameter M p t)
    (parameter_pair_preserving M hk s t hst) A block labelShiftFirst.toEquiv Q hQ
    (localGraph_matching_blocks M Λ hm S hS hk hind s t ψ labelShiftFirst htr)
  obtain ⟨e,he⟩ := ha₀.1
  refine ⟨ψ,a₀,hψ,hBc,localGroup_countable (M.ownKernel 0) S E a₀ e,?_,?_,hJ,?_,hfib,hpos,ht⟩
  · intro g
    rw [localGroupBlock_symm (M.ownKernel 0) S ψ a₀ e he]
    exact ha₀.2.1 _ (e.symm g).property
  · intro b
    exact ⟨localGroupBlock_finite (M.ownKernel 0) S ψ a₀ e he b.val (ha₀.2.2 b),
      localGroupBlock_nonempty (M.ownKernel 0) S E (M.parameterLaw 0) ψ a₀ hJ heq b⟩
  · exact exists_block_automorphism (M.parameterLaw 0) A block a₀ hJ
      (amap M.timeU 0) (M.parameterLaw_invariant 0) labelShiftSecond.toEquiv
      (localGraph_time_blocks M Λ hm S hS s hL ψ labelShiftSecond ht)
end FiniteBlocks


local instance : MeasurableSpace Circle := OAI.Rokhlin.circleMeasSpaceDef
local instance : BorelSpace Circle := OAI.Rokhlin.circleBorelSpaceDef
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)

public def slotExact (i : I) (ν : Measure (Cell M i)) [IsFiniteMeasure ν] (p : Arr I M.U 1) :
    Set (Lp ℂ 2 ν) := {v | ∃ (f : Cell M i → Circle) (hf : Measurable f) (d : ℂ),
      v = d • circleLp ν f hf ∧ ∃ (a : ↥(({i} : Finset I)ᶜ) → Arr I M.Y 0 → Circle) (c : Circle),
      (∀ j, Measurable (a j)) ∧ ∀ᵐ y ∂M.ownKernel 1 p,
        f (slotCell M i y) = c * ∏ j : ↥(({i} : Finset I)ᶜ), a j (plane 0 0 j y)}

public def slotExactSpan (i : I) (ν : Measure (Cell M i)) [IsFiniteMeasure ν] (p : Arr I M.U 1) :
    Submodule ℂ (Lp ℂ 2 ν) := (Submodule.span ℂ (slotExact M i ν p)).topologicalClosure

lemma slotExactSpan_closed (i : I) (ν : Measure (Cell M i)) [IsFiniteMeasure ν] (p : Arr I M.U 1) :
    IsClosed (slotExactSpan M i ν p : Set (Lp ℂ 2 ν)) := Submodule.isClosed_topologicalClosure _

lemma slotExactSpan_le_active (i : I) (ν : Measure (Cell M i)) [IsFiniteMeasure ν] (p : Arr I M.U 1)
    (hx : MeasurePreserving (slotCell M i) (M.ownKernel 1 p) ν) :
    slotExactSpan M i ν p ≤ slotActive M i ν p := by
  apply Submodule.topologicalClosure_minimal _ _ (slotActive_closed M i ν p)
  apply Submodule.span_le.mpr
  rintro v ⟨f,hf,d,rfl,a,c,ha,he⟩
  rw [slotActive_eq M i ν p hx]
  apply Submodule.smul_mem
  apply Submodule.le_topologicalClosure
  let g : (↥(({i} : Finset I)ᶜ) → Arr I M.Y 0) → Circle := fun z => c * ∏ j, a j (z j)
  have hg : Measurable g := measurable_const.mul (Finset.measurable_prod _ fun j _ => (ha j).comp (measurable_pi_apply j))
  refine ⟨circleLp ((M.ownKernel 1 p).map (slotRest M i)) g hg,?_⟩
  exact JoiningOperator.circleLp_operator hx (MeasurePreserving.mk (measurable_slotRest M i) rfl) f g hf hg he

omit [DecidableEq I] in
lemma oneColumn_single_row (i j : I) (y : Arr I M.Y 2) :
    oneColumn M {i} 0 j y = fun _ => plane 0 0 j (plane 1 0 i y) := by
  funext r
  have hr : (r : I) = i := Finset.mem_singleton.mp r.property
  simp only [oneColumn,missingRow,hr]
  rfl

lemma fullExact_subset_slot_row (hM : M.IsSaturated) (hI : 2 ≤ Fintype.card I) (i : I) :
    ∀ᵐ e ∂M.parameterLaw 2, fullExact M {i} {i} 0 e ⊆
      slotExact M i (cellLaw M {i} {i} 0 e) (plane 1 0 i e) := by
  filter_upwards [row_marginal_fibre M hM hI i] with e hr
  rintro v ⟨f,hf,d,hv,⟨a,c,ha,he⟩,_⟩
  refine ⟨f,hf,d,hv,(fun j y => a j (fun _ => y)),c,?_,?_⟩
  · intro j
    exact (ha j).comp (measurable_pi_lambda _ fun _ => measurable_id)
  · rw [←hr.map_eq]
    apply ae_map_descent _ hr.measurable
    filter_upwards [he] with y hy
    simpa only [cells_single_row,Function.comp_apply,oneColumn_single_row] using hy
section PairTransport
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

private lemma transport_pair (i : I) (ν ρ : Measure (Cell M i))
    [IsFiniteMeasure ν] [IsFiniteMeasure ρ] (p q : Arr I M.U 1) (h : ν = ρ)
    (hp : (slotActive M i ν p).starProjection ∘L (slotActive M i ν q).starProjection =
      (slotActive M i ν q).starProjection ∘L (slotActive M i ν p).starProjection ∧
      slotActive M i ν p ⊓ slotActive M i ν q ≤ slotExactSpan M i ν p) :
    (slotActive M i ρ p).starProjection ∘L (slotActive M i ρ q).starProjection =
      (slotActive M i ρ q).starProjection ∘L (slotActive M i ρ p).starProjection ∧
      slotActive M i ρ p ⊓ slotActive M i ρ q ≤ slotExactSpan M i ρ p := by
  subst ρ
  exact hp

lemma slot_pair_on_square (hM : M.IsSaturated) (hI : 2 ≤ Fintype.card I)
    (i : I) (s : ComplementSplit ({i} : Finset I)) :
    ∀ᵐ e ∂M.parameterLaw 2,
      let ν := slotLocal M i (plane 0 0 i (plane 1 0 i e))
      let p := plane 1 0 i e
      let q := plane 1 (Fin.last 1) i e
      (slotActive M i ν p).starProjection ∘L (slotActive M i ν q).starProjection =
        (slotActive M i ν q).starProjection ∘L (slotActive M i ν p).starProjection ∧
      slotActive M i ν p ⊓ slotActive M i ν q ≤ slotExactSpan M i ν p := by
  filter_upwards [singleton_cellLaw M hM hI i,rowActive_single_slot M hM hI i s,
    columnActive_single_slot M hM hI i s,grouped_active_commutes M hM s.partition s.partition 0,
    commonActive_le_fullExact_span M hM {i} {i} s s 0,fullExact_subset_slot_row M hM hI i]
    with e hν hr hc hcomm hex hfull
  have hsub : slotActive M i (cellLaw M {i} {i} 0 e) (plane 1 0 i e) ⊓
      slotActive M i (cellLaw M {i} {i} 0 e) (plane 1 (Fin.last 1) i e) ≤
      slotExactSpan M i (cellLaw M {i} {i} 0 e) (plane 1 0 i e) := by
    rw [←hr,←hc]
    exact hex.trans (Submodule.topologicalClosure_mono (Submodule.span_mono hfull))
  simp only [hr,hc] at hcomm
  exact transport_pair M i _ _ _ _ hν ⟨hcomm,hsub⟩

lemma slot_conditional_pairs (hM : M.IsSaturated) (hI : 2 ≤ Fintype.card I)
    (i : I) (s : ComplementSplit ({i} : Finset I)) :
    ∀ᵐ u ∂M.parameterLaw 0, ∀ᵐ pq ∂(M.parameterCoordinateKernel i u).prod (M.parameterCoordinateKernel i u),
      (slotActive M i (slotLocal M i u) pq.1).starProjection ∘L
        (slotActive M i (slotLocal M i u) pq.2).starProjection =
      (slotActive M i (slotLocal M i u) pq.2).starProjection ∘L
        (slotActive M i (slotLocal M i u) pq.1).starProjection ∧
      slotActive M i (slotLocal M i u) pq.1 ⊓ slotActive M i (slotLocal M i u) pq.2 ≤
        slotExactSpan M i (slotLocal M i u) pq.1 := by
  let P : Arr I M.U 0 → (Arr I M.U 1 × Arr I M.U 1) → Prop := fun u pq =>
    (slotActive M i (slotLocal M i u) pq.1).starProjection ∘L
      (slotActive M i (slotLocal M i u) pq.2).starProjection =
    (slotActive M i (slotLocal M i u) pq.2).starProjection ∘L
      (slotActive M i (slotLocal M i u) pq.1).starProjection ∧
    slotActive M i (slotLocal M i u) pq.1 ⊓ slotActive M i (slotLocal M i u) pq.2 ≤
      slotExactSpan M i (slotLocal M i u) pq.1
  have h := conditional_ae_descent (P := P) ((measurable_plane 0 0 i).comp (measurable_plane 1 0 i))
    ((measurable_plane 1 0 i).prodMk (measurable_plane 1 (Fin.last 1) i))
    (M.diagonal_parameter_product hM hI i) (slot_pair_on_square M hM hI i s)
  rw [←Measure.map_map (measurable_plane 0 0 i) (measurable_plane 1 0 i),
    M.parameterLaw_consistent 1 0 i,M.parameterLaw_consistent 0 0 i] at h
  simpa only [Kernel.prod_apply] using h

theorem slot_conditional_exactness (hM : M.IsSaturated) (hI : 2 ≤ Fintype.card I)
    (i : I) (s : ComplementSplit ({i} : Finset I)) :
    ∀ᵐ u ∂M.parameterLaw 0, ∀ᵐ p ∂M.parameterCoordinateKernel i u,
      slotActive M i (slotLocal M i u) p ≤ slotExactSpan M i (slotLocal M i u) p := by
  filter_upwards [slot_conditional_pairs M hM hI i s] with u hu
  let V := fun p => slotActive M i (slotLocal M i u) p
  let C := fun p => V p ⊓ slotExactSpan M i (slotLocal M i u) p
  have hc (p) : IsClosed (C p : Set (Lp ℂ 2 (slotLocal M i u))) :=
    (slotActive_closed M i _ p).inter (slotExactSpan_closed M i _ p)
  have h := random_projection_exactness (M.parameterCoordinateKernel i u) V C hc
    (fun _ => inf_le_left) (hu.mono fun pq h => ⟨h.1,le_inf inf_le_left h.2⟩)
  filter_upwards [h] with p hp
  have hle : V p ≤ slotExactSpan M i (slotLocal M i u) p := hp.le.trans inf_le_right
  exact hle
end PairTransport

public def unpadCell (i : I) (y : Cell M i) : Arr I M.Y 0 :=
  y ⟨i,Finset.mem_singleton_self i⟩ ⟨i,Finset.mem_singleton_self i⟩
omit [DecidableEq I] in
lemma measurable_unpadCell (i : I) : Measurable (unpadCell M i) :=
  (measurable_pi_apply _).comp (measurable_pi_apply _)
omit [DecidableEq I] in
lemma unpad_pad (i : I) (y : Arr I M.Y 0) : unpadCell M i (padCell M i y) = y := rfl
omit [DecidableEq I] in
lemma pad_unpad (i : I) (y : Cell M i) : padCell M i (unpadCell M i y) = y := by
  funext a b
  have ha : a = ⟨i,Finset.mem_singleton_self i⟩ := Subtype.ext (Finset.mem_singleton.mp a.property)
  have hb : b = ⟨i,Finset.mem_singleton_self i⟩ := Subtype.ext (Finset.mem_singleton.mp b.property)
  subst a; subst b; rfl

lemma slotExactSpan_le_codeSpan (i : I) (p : Arr I M.U 1)
    (hm : ∀ j, MeasurePreserving (fun z : I → Cell M i => z j) (slotTupleKernel M i p)
      (slotLocal M i (tupleParameter M p j))) :
    slotExactSpan M i (slotLocal M i (tupleParameter M p i)) p ≤
      exactCodeSpan (slotLocal M i) (slotTupleKernel M i) (tupleParameter M) p i := by
  apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_topologicalClosure _)
  apply Submodule.span_le.mpr
  rintro v ⟨f,hf,d,rfl,a,c,ha,he⟩
  let b : ↥(({i} : Finset I)ᶜ) → Cell M i → Circle := fun j z => a j (unpadCell M i z)
  have hb (j) : Measurable (b j) := (ha j).comp (measurable_unpadCell M i)
  have hc : ∀ᵐ z ∂slotTupleKernel M i p, ∏ j, circleComplete i f b j (z j) = c := by
    rw [slotTupleKernel,Kernel.map_apply _ (measurable_slotTuple M i)]
    apply ae_map_descent _ (measurable_slotTuple M i)
    filter_upwards [he] with y hy
    apply circleComplete_prod i f b _ c
    exact hy
  have hv := exactCircle_mem_codeSpan (slotLocal M i) (slotTupleKernel M i) (tupleParameter M) p i hm
    (circleComplete i f b) (measurable_circleComplete i f b hf hb) c hc d
  change d • circleLp (slotLocal M i (tupleParameter M p i)) f hf ∈
    exactCodeSpan (slotLocal M i) (slotTupleKernel M i) (tupleParameter M) p i
  simpa only [circleComplete_self] using hv

lemma codeSpan_le_slotExactSpan (i : I) (p : Arr I M.U 1)
    (hm : ∀ j, MeasurePreserving (fun z : I → Cell M i => z j) (slotTupleKernel M i p)
      (slotLocal M i (tupleParameter M p j))) :
    exactCodeSpan (slotLocal M i) (slotTupleKernel M i) (tupleParameter M) p i ≤
      slotExactSpan M i (slotLocal M i (tupleParameter M p i)) p := by
  apply Submodule.topologicalClosure_minimal _ _ (slotExactSpan_closed M i _ p)
  apply Submodule.span_le.mpr
  intro v hv
  obtain ⟨f,hf,c,hv,he⟩ := exactVector_circle_tuple (slotLocal M i) (slotTupleKernel M i)
    (tupleParameter M) p i hm hv
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  refine ⟨f i,hf i,1,?_,(fun j y => (f j (padCell M i y))⁻¹),c,?_,?_⟩
  · simpa only [one_smul] using hv
  · intro j
    exact ((hf j).comp (measurable_padCell M i)).inv
  · have hmap : MeasurePreserving (slotTuple M i) (M.ownKernel 1 p) (slotTupleKernel M i p) :=
      ⟨measurable_slotTuple M i,(Kernel.map_apply _ (measurable_slotTuple M i) _).symm⟩
    filter_upwards [hmap.quasiMeasurePreserving.ae he] with y hy
    exact prod_equation_solve i _ c hy

lemma slotExactSpan_eq_codeSpan (i : I) (p : Arr I M.U 1)
    (hm : ∀ j, MeasurePreserving (fun z : I → Cell M i => z j) (slotTupleKernel M i p)
      (slotLocal M i (tupleParameter M p j))) :
    slotExactSpan M i (slotLocal M i (tupleParameter M p i)) p =
      exactCodeSpan (slotLocal M i) (slotTupleKernel M i) (tupleParameter M) p i :=
  le_antisymm (slotExactSpan_le_codeSpan M i p hm) (codeSpan_le_slotExactSpan M i p hm)
end ArrayObjects.Object.Rolled

section
open MeasureTheory ProbabilityTheory Set
variable {P U Y I Ω Z : Type*} [MeasurableSpace P] [StandardBorelSpace P]
  [MeasurableSpace U] [StandardBorelSpace U] [MeasurableSpace Y] [StandardBorelSpace Y]
  [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
  [Fintype I] [DecidableEq I]
  (κ : Kernel U Y) [IsMarkovKernel κ] (Λ : Kernel P (I → Y)) [IsMarkovKernel Λ]
  (u : P → I → U) (hu : Measurable u)
  (L : Kernel P Ω) [IsMarkovKernel L] (x : Ω → Y) (z : Ω → Z)

include hu in
lemma measurableSet_code_tests (hk : 3 ≤ Fintype.card I)
    (hm : ∀ p i, MeasurePreserving (fun y : I → Y => y i) (Λ p) (κ (u p i)))
    (hind : ∀ p i, iIndepFun (fun j : (Finset.univ.erase i : Finset I) =>
      fun y : I → Y => y j) (Λ p)) (i : I) :
    MeasurableSet {p | ∀ n, posteriorTest L x z κ (fun p => u p i) n p ∈ exactCodeSpan κ Λ u p i} := by
  obtain ⟨s,hs,he⟩ := exactCodeSpan_sections κ Λ u hu hk hm hind i
  have hv (n) := measurableSection_posteriorTest L x z κ (fun p => u p i)
    ((measurable_pi_apply i).comp hu) n
  simp only [he,Set.ofPred_forall]
  exact MeasurableSet.iInter fun n =>
    measurableSet_section_mem_span ((measurable_pi_apply i).comp hu) hs (hv n)

omit [StandardBorelSpace P] [StandardBorelSpace U] [DecidableEq I] [IsMarkovKernel Λ] in
lemma code_tests_iff_range (hz : Measurable z) (p : P) (i : I)
    (hx : MeasurePreserving x (L p) (κ (u p i))) :
    (∀ n, posteriorTest L x z κ (fun p => u p i) n p ∈ exactCodeSpan κ Λ u p i) ↔
      (LinearMap.range (JoiningOperator.operator hx (MeasurePreserving.mk hz rfl)).toLinearMap).topologicalClosure ≤
        exactCodeSpan κ Λ u p i := by
  simp only [posteriorTest_eq_operator L x z κ (fun p => u p i) hz p hx]
  exact (operator_range_le_iff_tests _ _ (hilbertTests_dense _) _
    (Submodule.isClosed_topologicalClosure _)).symm
end

namespace ArrayObjects.Object.Rolled
open MeasureTheory ProbabilityTheory Set
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)

lemma slot_global_exactness (hM : M.IsSaturated) (hk : 3 ≤ Fintype.card I)
    (i : I) (s : ComplementSplit ({i} : Finset I)) :
    ∀ᵐ p ∂M.parameterLaw 1, slotActive M i (slotLocal M i (tupleParameter M p i)) p =
      slotExactSpan M i (slotLocal M i (tupleParameter M p i)) p := by
  have hI : 2 ≤ Fintype.card I := by omega
  obtain ⟨L,hL,hLe,hm,hi⟩ := exists_good_tuple_kernel (slotLocal M i) (slotTupleKernel M i)
    (tupleParameter M) (measurable_tupleParameter M) (M.parameterLaw 1)
    (slotTuple_marginal M hI i) (slotTuple_proper M i)
  let : IsMarkovKernel L := hL
  let E := {p | ∀ n, posteriorTest (M.ownKernel 1) (slotCell M i) (slotRest M i)
    (slotLocal M i) (fun p => tupleParameter M p i) n p ∈
      exactCodeSpan (slotLocal M i) L (tupleParameter M) p i}
  have hEm : MeasurableSet E := measurableSet_code_tests (slotLocal M i) L (tupleParameter M)
    (measurable_tupleParameter M) (M.ownKernel 1) (slotCell M i) (slotRest M i) hk hm hi i
  have hκ : HasCondDistrib (id : Arr I M.U 1 → Arr I M.U 1) (plane 0 0 i)
      (M.parameterCoordinateKernel i) (M.parameterLaw 1) :=
    ⟨((measurable_plane _ _ _).prodMk measurable_id).aemeasurable,
      (compProd_map_condDistrib measurable_id.aemeasurable).symm⟩
  have hgood : ∀ᵐ p ∂M.parameterLaw 1,
      L p = slotTupleKernel M i p ∧
      (∀ j, MeasurePreserving (fun z : I → Cell M i => z j) (slotTupleKernel M i p)
        (slotLocal M i (tupleParameter M p j))) ∧
      MeasurePreserving (slotCell M i) (M.ownKernel 1 p)
        (slotLocal M i (tupleParameter M p i)) :=
    hLe.and ((slotTuple_marginal M hI i).and (slotCell_marginal M hI i))
  have hcond := conditional_ae_descent (κ := M.parameterCoordinateKernel i)
    (P := fun u p => plane 0 0 i p = u ∧ L p = slotTupleKernel M i p ∧
      (∀ j, MeasurePreserving (fun z : I → Cell M i => z j) (slotTupleKernel M i p)
        (slotLocal M i (tupleParameter M p j))) ∧
      MeasurePreserving (slotCell M i) (M.ownKernel 1 p)
        (slotLocal M i (tupleParameter M p i)))
    (measurable_plane 0 0 i) measurable_id hκ
    (hgood.mono fun p hp => ⟨rfl,hp⟩)
  rw [M.parameterLaw_consistent 0 0 i] at hcond
  have hE : ∀ᵐ p ∂M.parameterLaw 1, p ∈ E := by
    apply conditional_ae_lift (κ := M.parameterCoordinateKernel i) (measurable_plane 0 0 i) measurable_id hκ hEm
    rw [M.parameterLaw_consistent 0 0 i]
    filter_upwards [slot_conditional_exactness M hM hI i s,hcond] with u hu hg
    filter_upwards [hu,hg] with p hp hg
    rcases hg with ⟨hu,heq,hpm,hxm⟩
    subst u
    apply (code_tests_iff_range (slotLocal M i) L (tupleParameter M) (M.ownKernel 1)
      (slotCell M i) (slotRest M i) (measurable_slotRest M i) p i hxm).mpr
    rw [←slotActive_eq M i _ p hxm]
    change slotActive M i (slotLocal M i (tupleParameter M p i)) p ≤ _ at hp
    rw [exactCodeSpan_congr_kernel (slotLocal M i) L (tupleParameter M) (slotTupleKernel M i) p i heq,
      ←slotExactSpan_eq_codeSpan M i p hpm]
    exact hp
  filter_upwards [hE,hgood] with p hp hg
  apply le_antisymm _ (slotExactSpan_le_active M i _ p hg.2.2)
  have hr := (code_tests_iff_range (slotLocal M i) L (tupleParameter M) (M.ownKernel 1)
    (slotCell M i) (slotRest M i) (measurable_slotRest M i) p i hg.2.2).mp hp
  rw [←slotActive_eq M i _ p hg.2.2,
    exactCodeSpan_congr_kernel (slotLocal M i) L (tupleParameter M) (slotTupleKernel M i) p i hg.1,
    ←slotExactSpan_eq_codeSpan M i p hg.2.1] at hr
  exact hr
end ArrayObjects.Object.Rolled

section
open MeasureTheory Set
local instance : MeasurableSpace Circle := OAI.Rokhlin.circleMeasSpaceDef
local instance : BorelSpace Circle := OAI.Rokhlin.circleBorelSpaceDef
open scoped Classical
variable {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)

public def projectiveRep (g : ProjectiveCircle μ) : MeasurableCircle Y :=
  if g = 1 then 1 else Quotient.out g

lemma projectiveRep_class (g : ProjectiveCircle μ) :
    projectiveCircle μ (projectiveRep μ g) (measurableCircle_measurable Y _) = g := by
  by_cases hg : g = 1
  · subst g
    simp only [projectiveRep]
    exact projectiveCircle_one μ
  · rw [projectiveRep,if_neg hg]
    exact Quotient.out_eq g

lemma projectiveRep_one : projectiveRep μ 1 = 1 := by simp [projectiveRep]

public def projectiveCharacter (g : ProjectiveCircle μ) (y : Y) : ℂ := projectiveRep μ g y

lemma projectiveCharacter_measurable (g : ProjectiveCircle μ) :
    Measurable (projectiveCharacter μ g) :=
  measurable_subtype_coe.comp (measurableCircle_measurable Y _)

lemma projectiveCharacter_mul (g h : ProjectiveCircle μ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      (fun y => projectiveCharacter μ g y * projectiveCharacter μ h y) =ᵐ[μ]
        fun y => c * projectiveCharacter μ (g*h) y := by
  have he : projectiveCircle μ (fun y => projectiveRep μ g y * projectiveRep μ h y)
      ((measurableCircle_measurable Y _).mul (measurableCircle_measurable Y _)) =
      projectiveCircle μ (projectiveRep μ (g*h)) (measurableCircle_measurable Y _) := by
    rw [projectiveCircle_mul _ _ _ (measurableCircle_measurable Y _)
      (measurableCircle_measurable Y _),projectiveRep_class,projectiveRep_class,projectiveRep_class]
  obtain ⟨c,hc⟩ := (projectiveCircle_eq_iff μ _ _ _ _).mp he
  refine ⟨(c : ℂ),Circle.norm_coe c,?_⟩
  filter_upwards [hc] with y hy
  exact congrArg (fun c : Circle => (c : ℂ)) hy

lemma projectiveCharacters_of_zero_mean (L : Subgroup (ProjectiveCircle μ))
    (hm : ∀ g : L, g ≠ 1 → ∫ y, projectiveCharacter μ g.val y ∂μ = 0) :
    ProjectiveCharacters μ (fun g : Additive L => projectiveCharacter μ g.toMul.val) where
  measurable g := (projectiveCharacter_measurable μ _).aestronglyMeasurable
  modulus _ := Filter.Eventually.of_forall fun _ => Circle.norm_coe _
  zero := Filter.Eventually.of_forall fun _ => by
    change (projectiveRep μ 1 _ : ℂ) = 1
    rw [projectiveRep_one]; rfl
  mul g h := projectiveCharacter_mul μ g.toMul.val h.toMul.val
  mean g hg := hm g.toMul hg
end

section
open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate
local instance : MeasurableSpace Circle := OAI.Rokhlin.circleMeasSpaceDef
local instance : BorelSpace Circle := OAI.Rokhlin.circleBorelSpaceDef
variable {U Y : Type*} [MeasurableSpace U] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y] (κ : Kernel U Y) [IsMarkovKernel κ]

public def absoluteCoefficient (f : Y → ℂ) (z : U × HilbertCode κ) : ℝ :=
  ‖∫ y, f y * conj (HilbertCode.circleRep z.2 y : ℂ) ∂κ z.1‖

lemma measurable_absoluteCoefficient (f : Y → ℂ) (hf : Measurable f) :
    Measurable (absoluteCoefficient κ f) := by
  have hm : Measurable (fun p : (U × HilbertCode κ) × Y => (p.1.2,p.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hrep : Measurable (fun p : (U × HilbertCode κ) × Y =>
      HilbertCode.representative (κ := κ) (p.1.2,p.2)) :=
    (HilbertCode.measurable_representative (κ := κ)).comp hm
  have hr : Measurable (fun p : (U × HilbertCode κ) × Y =>
      (HilbertCode.circleRep p.1.2 p.2 : ℂ)) :=
    measurable_subtype_coe.comp (measurable_circleOfValue.comp hrep)
  exact ((hf.comp measurable_snd).mul (continuous_star.measurable.comp hr)).stronglyMeasurable.integral_kernel_prod_right
    (κ := κ.comap Prod.fst measurable_fst) |>.norm.measurable

lemma absoluteCoefficient_nonneg (f : Y → ℂ) (z : U × HilbertCode κ) :
    0 ≤ absoluteCoefficient κ f z := norm_nonneg _

lemma absoluteCoefficient_le (f : Y → ℂ) (C : ℝ) (z : U × HilbertCode κ)
    (hf : ∀ᵐ y ∂κ z.1, ‖f y‖ ≤ C) : absoluteCoefficient κ f z ≤ C := by
  have hb : ∀ᵐ y ∂κ z.1, ‖f y * conj (HilbertCode.circleRep z.2 y : ℂ)‖ ≤ C := by
    filter_upwards [hf] with y hy
    simpa only [norm_mul,Complex.norm_conj,Circle.norm_coe,mul_one] using hy
  simpa [absoluteCoefficient, Measure.real] using
    norm_integral_le_of_norm_le_const hb

omit [MeasurableSpace.CountablyGenerated Y] in
lemma norm_integral_mul_conj_of_phase {μ : Measure Y} (f g h : Y → ℂ) (c : ℂ)
    (hc : ‖c‖ = 1) (he : g =ᵐ[μ] fun y => c * h y) :
    ‖∫ y, f y * conj (g y) ∂μ‖ = ‖∫ y, f y * conj (h y) ∂μ‖ := by
  have ht : (fun y => f y * conj (g y)) =ᵐ[μ]
      fun y => conj c * (f y * conj (h y)) := he.mono fun y hy => by
    dsimp only at hy ⊢
    rw [hy,map_mul]; ring
  rw [integral_congr_ae ht,integral_const_mul,norm_mul,Complex.norm_conj,hc,one_mul]

lemma absoluteCoefficient_projective (f : Y → ℂ) (a : U) (q : HilbertCode κ) :
    absoluteCoefficient κ f (a,q) =
      ‖∫ y, f y * conj (projectiveCharacter (κ a) (HilbertCode.projective a q) y) ∂κ a‖ := by
  have he : projectiveCircle (κ a) (HilbertCode.circleRep q)
      (HilbertCode.measurable_circleRep_fixed q) =
      projectiveCircle (κ a) (projectiveRep (κ a) (HilbertCode.projective a q))
        (measurableCircle_measurable Y _) := by
    rw [projectiveRep_class]
    rfl
  obtain ⟨c,hc⟩ := (projectiveCircle_eq_iff _ _ _ _ _).mp he
  apply norm_integral_mul_conj_of_phase _ _ _ (c : ℂ) (Circle.norm_coe c)
  filter_upwards [hc] with y hy
  exact congrArg (fun z : Circle => (z : ℂ)) hy
lemma absoluteCoefficient_encode_smul (f : Y → ℂ) (a : U)
    (g : Y → Circle) (hg : Measurable g) (d : ℂ) (hd : ‖d‖ = 1) :
    absoluteCoefficient κ f (a,HilbertCode.encode a (d • circleLp (κ a) g hg)) =
      ‖∫ y, f y * conj (g y : ℂ) ∂κ a‖ := by
  let q := HilbertCode.encode a (d • circleLp (κ a) g hg)
  have hr : (fun y => HilbertCode.representative (q,y)) =ᵐ[κ a]
      (fun y => d * (g y : ℂ)) := by
    have h := HilbertCode.representative_eq_decode q
    change (fun y => HilbertCode.representative (q,y)) =ᵐ[κ a]
      (HilbertCode.decode (HilbertCode.encode a (d • circleLp (κ a) g hg)) : Y → ℂ) at h
    rw [HilbertCode.decode_encode] at h
    filter_upwards [h,Lp.coeFn_smul d (circleLp (κ a) g hg),circleLp_coe (κ a) g hg]
      with y h1 h2 h3
    exact h1.trans (h2.trans (congrArg (d * ·) h3))
  have hu : q.IsUnimodular := hr.mono fun y hy => by
    dsimp only at hy
    rw [hy,norm_mul,hd,Circle.norm_coe,mul_one]
  exact norm_integral_mul_conj_of_phase _ _ _ d hd ((HilbertCode.circleRep_ae q hu).trans hr)

omit [MeasurableSpace.CountablyGenerated Y] in
lemma inner_circle_toLp {ν : Measure Y} [IsFiniteMeasure ν]
    (f : Y → ℂ) (hf : MemLp f 2 ν) (g : Y → Circle) (hg : Measurable g) :
    inner ℂ (circleLp ν g hg) (hf.toLp f) = ∫ y, f y * conj (g y : ℂ) ∂ν := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [circleLp_coe ν g hg,hf.coeFn_toLp] with y h1 h2
  rw [h1,h2]
  rfl
end

namespace ArrayObjects.Object.Rolled
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexConjugate InnerProductSpace
local instance : MeasurableSpace Circle := OAI.Rokhlin.circleMeasSpaceDef
local instance : BorelSpace Circle := OAI.Rokhlin.circleBorelSpaceDef
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
    (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]

omit [DecidableEq I] in
lemma raw_exact_coefficient_zero (p : Arr I M.U 1) (i : I)
    (hm : ∀ j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (f : Arr I M.Y 0 → ℂ)
    (hzero : ∀ q, (p,q) ∈ rawLineGraph M Λ i →
      absoluteCoefficient (M.ownKernel 0) f (tupleParameter M p i,q) = 0)
    (g : I → Arr I M.Y 0 → Circle) (hg : ∀ j, Measurable (g j)) (c : Circle)
    (he : ∀ᵐ y ∂Λ p, ∏ j, g j (y j) = c) :
    ∫ y, f y * conj (g i y : ℂ) ∂M.ownKernel 0 (tupleParameter M p i) = 0 := by
  obtain ⟨a,d,ha,hd⟩ := normalized_exact_codes (M.ownKernel 0) Λ (tupleParameter M)
    p hm g hg c he
  have hz := hzero (a i) ⟨a,ha,rfl⟩
  rw [(hd i).2,absoluteCoefficient_encode_smul _ _ _ _ _ _ (hd i).1] at hz
  exact norm_eq_zero.mp hz

lemma slotExact_coefficient_zero (p : Arr I M.U 1) (i : I)
    (hL : Λ p = rawTupleKernel M p)
    (hm : ∀ j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (f : Arr I M.Y 0 → ℂ)
    (hf : MemLp (f ∘ unpadCell M i) 2 (slotLocal M i (tupleParameter M p i)))
    (hzero : ∀ q, (p,q) ∈ rawLineGraph M Λ i →
      absoluteCoefficient (M.ownKernel 0) f (tupleParameter M p i,q) = 0)
    {v : Lp ℂ 2 (slotLocal M i (tupleParameter M p i))}
    (hv : v ∈ slotExact M i (slotLocal M i (tupleParameter M p i)) p) :
    inner ℂ v (hf.toLp (f ∘ unpadCell M i)) = 0 := by
  obtain ⟨g,hg,d,rfl,a,c,ha,he⟩ := hv
  let b : ↥(({i} : Finset I)ᶜ) → Arr I M.Y 0 → Circle := fun j y => a j y
  have hb (j) : Measurable (b j) := ha j
  let g₀ : Arr I M.Y 0 → Circle := g ∘ padCell M i
  have hg₀ : Measurable g₀ := hg.comp (measurable_padCell M i)
  have ht : ∀ᵐ y ∂Λ p, ∏ j, circleComplete i g₀ b j (y j) = c := by
    rw [hL,rawTupleKernel,Kernel.map_apply _ (measurable_rawTuple M)]
    apply ae_map_descent _ (measurable_rawTuple M)
    filter_upwards [he] with y hy
    apply circleComplete_prod i g₀ b _ c
    exact hy
  have hz := raw_exact_coefficient_zero M Λ p i hm f hzero
    (circleComplete i g₀ b) (measurable_circleComplete i g₀ b hg₀ hb) c ht
  simp only [circleComplete_self] at hz
  rw [inner_smul_left,inner_circle_toLp]
  suffices hh : ∫ y, (f ∘ unpadCell M i) y * conj (g y : ℂ)
      ∂slotLocal M i (tupleParameter M p i) = 0 by rw [hh,mul_zero]
  rw [slotLocal,Kernel.map_apply _ (measurable_padCell M i),integral_map
    (measurable_padCell M i).aemeasurable]
  · exact hz
  · have hmeas : AEStronglyMeasurable (fun y => (f ∘ unpadCell M i) y * conj (g y : ℂ))
        (slotLocal M i (tupleParameter M p i)) := by
      apply hf.aestronglyMeasurable.mul
      exact (continuous_star.measurable.comp (measurable_subtype_coe.comp hg)).aestronglyMeasurable
    simpa only [slotLocal,Kernel.map_apply _ (measurable_padCell M i)] using hmeas

lemma slotActive_orthogonal_of_coefficients_zero (p : Arr I M.U 1) (i : I)
    (hL : Λ p = rawTupleKernel M p)
    (hm : ∀ j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (he : slotActive M i (slotLocal M i (tupleParameter M p i)) p =
      slotExactSpan M i (slotLocal M i (tupleParameter M p i)) p)
    (f : Arr I M.Y 0 → ℂ)
    (hf : MemLp (f ∘ unpadCell M i) 2 (slotLocal M i (tupleParameter M p i)))
    (hzero : ∀ q, (p,q) ∈ rawLineGraph M Λ i →
      absoluteCoefficient (M.ownKernel 0) f (tupleParameter M p i,q) = 0) :
    hf.toLp (f ∘ unpadCell M i) ∈ (slotActive M i (slotLocal M i (tupleParameter M p i)) p)ᗮ := by
  rw [he]
  let K : Submodule ℂ (Lp ℂ 2 (slotLocal M i (tupleParameter M p i))) :=
    (ℂ ∙ hf.toLp (f ∘ unpadCell M i))ᗮ
  have hk : slotExactSpan M i (slotLocal M i (tupleParameter M p i)) p ≤ K := by
    apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_orthogonal _)
    apply Submodule.span_le.mpr
    intro v hv
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    exact slotExact_coefficient_zero M Λ p i hL hm f hf hzero hv
  rw [Submodule.mem_orthogonal]
  intro v hv
  exact (Submodule.mem_orthogonal_singleton_iff_inner_left).mp (hk hv)
end ArrayObjects.Object.Rolled

namespace JoiningOperator
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace
variable {Ω Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure Ω} {ν : Measure Y} {η : Measure Z} {x : Ω → Y} {z : Ω → Z}
lemma correlation_zero_of_orthogonal (hx : MeasurePreserving x μ ν) (hz : MeasurePreserving z μ η)
    (f : Y → ℂ) (hf : MemLp f 2 ν) (g : Z → ℂ) (hg : MemLp g 2 η)
    (horth : hf.toLp f ∈ (LinearMap.range (operator hx hz).toLinearMap).topologicalClosureᗮ) :
    ∫ ω, f (x ω) * conj (g (z ω)) ∂μ = 0 := by
  have hv : operator hx hz (hg.toLp g) ∈
      (LinearMap.range (operator hx hz).toLinearMap).topologicalClosure :=
    Submodule.le_topologicalClosure _ ⟨hg.toLp g,rfl⟩
  have he := Submodule.inner_right_of_mem_orthogonal hv horth
  rw [←inner_conj_symm,inner_operator,←integral_conj] at he
  convert he using 1
  apply integral_congr_ae
  filter_upwards [hx.quasiMeasurePreserving.ae hf.coeFn_toLp,
    hz.quasiMeasurePreserving.ae hg.coeFn_toLp] with ω h1 h2
  rw [h1,h2]
  simp only [RCLike.inner_apply,starRingEnd_apply,map_mul,star_star]
  ring
end JoiningOperator

namespace ConditionalFibres
open MeasureTheory ProbabilityTheory
variable {Ω U Y : Type*} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace Y]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {x : Ω → U} {y : Ω → Y}
  {κ : Kernel U Y} [IsMarkovKernel κ]
lemma integral_integral_of_bound (h : HasCondDistrib y x κ μ)
    (f : Y → ℂ) (hf : Measurable f) (C : ℝ) (hb : ∀ y, ‖f y‖ ≤ C) :
    ∫ u, ∫ z, f z ∂κ u ∂μ.map x = ∫ ω, f (y ω) ∂μ := by
  have hi : Integrable (fun p : U × Y => f p.2) (μ.map x ⊗ₘ κ) :=
    Integrable.of_bound (hf.comp measurable_snd).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun p => hb p.2)
  rw [←Measure.integral_compProd hi,←h.map_eq]
  exact integral_map h.aemeasurable (hf.comp measurable_snd).aestronglyMeasurable
end ConditionalFibres

namespace ArrayObjects.Object.Rolled
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexConjugate InnerProductSpace
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
    (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]

lemma slot_product_zero (p : Arr I M.U 1) (i : I)
    (hL : Λ p = rawTupleKernel M p)
    (hm : ∀ j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hx : MeasurePreserving (slotCell M i) (M.ownKernel 1 p)
      (slotLocal M i (tupleParameter M p i)))
    (he : slotActive M i (slotLocal M i (tupleParameter M p i)) p =
      slotExactSpan M i (slotLocal M i (tupleParameter M p i)) p)
    (f : I → Arr I M.Y 0 → ℂ) (hf : ∀ j, Measurable (f j))
    (hb : ∀ j y, ‖f j y‖ ≤ 1)
    (hzero : ∀ q, (p,q) ∈ rawLineGraph M Λ i →
      absoluteCoefficient (M.ownKernel 0) (f i) (tupleParameter M p i,q) = 0) :
    ∫ y, ∏ j, f j (plane 0 0 j y) ∂M.ownKernel 1 p = 0 := by
  let g : (↥(({i} : Finset I)ᶜ) → Arr I M.Y 0) → ℂ :=
    fun z => conj (∏ j : ↥(({i} : Finset I)ᶜ), f j (z j))
  have hgm : Measurable g := continuous_star.measurable.comp
    (Finset.measurable_prod _ fun j _ => (hf j).comp (measurable_pi_apply j))
  have hgb (z) : ‖g z‖ ≤ 1 := by
    dsimp [g]
    rw [Complex.norm_conj, norm_prod]
    exact Finset.prod_le_one (fun j _ => norm_nonneg _) (fun j _ => hb j _)
  let hfi : MemLp (f i ∘ unpadCell M i) 2 (slotLocal M i (tupleParameter M p i)) :=
    MemLp.of_bound ((hf i).comp (measurable_unpadCell M i)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y => hb i _)
  have ho := slotActive_orthogonal_of_coefficients_zero M Λ p i hL hm he (f i) hfi hzero
  rw [slotActive_eq M i _ p hx] at ho
  have hz := JoiningOperator.correlation_zero_of_orthogonal hx
    (MeasurePreserving.mk (measurable_slotRest M i) rfl) (f i ∘ unpadCell M i) hfi g
    (MemLp.of_bound hgm.aestronglyMeasurable 1 (Filter.Eventually.of_forall hgb)) ho
  convert hz using 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  dsimp [g,slotCell,slotRest,unpadCell,padCell]
  rw [Complex.conj_conj]
  rw [Fintype.prod_eq_mul_prod_compl i]
  congr 1
  exact (Finset.prod_attach _ (fun j : I => f j (plane 0 0 j y))).symm

lemma raw_correlation_forces_coefficient (hM : M.IsSaturated) (hk : 3 ≤ Fintype.card I)
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (S : Set (Arr I M.U 0 × HilbertCode (M.ownKernel 0)))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ j, {q | (p,q) ∈ rawLineGraph M Λ j} =
      {q | (tupleParameter M p j,q) ∈ S})
    (i : I) (f : I → Arr I M.Y 0 → ℂ) (hf : ∀ j, Measurable (f j))
    (hb : ∀ j y, ‖f j y‖ ≤ 1)
    (hpos : (∫ y, ∏ j, f j (plane 0 0 j y) ∂M.law 1) ≠ 0) :
    ¬ ∀ᵐ a ∂M.parameterLaw 0, ∀ q, (a,q) ∈ S →
      absoluteCoefficient (M.ownKernel 0) (f i) (a,q) = 0 := by
  intro hz
  have hpa : MeasurePreserving (fun p => tupleParameter M p i)
      (M.parameterLaw 1) (M.parameterLaw 0) :=
    ⟨measurable_plane 0 0 i,M.parameterLaw_consistent 0 0 i⟩
  have hzero : ∀ᵐ p ∂M.parameterLaw 1,
      (∫ y, ∏ j, f j (plane 0 0 j y) ∂M.ownKernel 1 p) = 0 := by
    filter_upwards [hL,hS,hpa.quasiMeasurePreserving.ae hz,
      slot_global_exactness M hM hk i (singletonSplit hk i),
      slotCell_marginal M (by omega) i] with p hp hs hz he hx
    apply slot_product_zero M Λ p i hp (hm p) hx he f hf hb
    intro q hq
    exact hz q (by change q ∈ {q | (tupleParameter M p i,q) ∈ S}; rw [←hs i]; exact hq)
  apply hpos
  have hpm : Measurable (fun y : Arr I M.Y 1 => ∏ j, f j (plane 0 0 j y)) :=
    Finset.measurable_prod _ fun j _ => (hf j).comp (measurable_plane _ _ _)
  have hpb (y : Arr I M.Y 1) : ‖∏ j, f j (plane 0 0 j y)‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one (fun j _ => norm_nonneg _) (fun j _ => hb j _)
  have ht := ConditionalFibres.integral_integral_of_bound (M.ownKernel_conditional 1) _ hpm 1 hpb
  exact ht.symm.trans (integral_eq_zero_of_ae hzero)
end ArrayObjects.Object.Rolled

namespace BorelFibreEnumeration
open MeasureTheory Set
open scoped BigOperators

section
open scoped Classical
variable {U Z W : Type*} [MeasurableSpace U] [MeasurableSpace Z] [MeasurableSpace W]
variable {S : Set (U × Z)} (E : BorelFibreEnumeration S)

public def sumFibreEquiv (a : U) : {n : ℕ // a ∈ E.domain n} ≃ {z : Z // (a,z) ∈ S} :=
  Equiv.ofBijective (fun n => ⟨E.section_ n.val a,E.mem n.val a n.property⟩) (by
    constructor
    · intro n m h
      exact Subtype.ext (E.unique a n.val m.val n.property m.property (congrArg Subtype.val h))
    · intro z
      obtain ⟨n,hn,he⟩ := E.cover a z.val z.property
      exact ⟨⟨n,hn⟩,Subtype.ext he⟩)

public def fibreSum (F : U × Z → ℝ) (a : U) : ℝ :=
  ∑' n : ℕ, if a ∈ E.domain n then F (a,E.section_ n a) else 0

lemma measurable_fibreSum (F : U × Z → ℝ) (hF : Measurable F) :
    Measurable (E.fibreSum F) := by
  apply Measurable.tsum
  intro n
  exact Measurable.ite (E.measurable_domain n)
    (hF.comp (measurable_id.prodMk (E.measurable_section n))) measurable_const

lemma fibreSum_eq_tsum (F : U × Z → ℝ) (a : U) :
    E.fibreSum F a = ∑' z : {z : Z // (a,z) ∈ S}, F (a,z.val) := by
  rw [fibreSum,←(E.sumFibreEquiv a).tsum_eq]
  exact (tsum_subtype {n | a ∈ E.domain n} (fun n => F (a,E.section_ n a))).symm

lemma fibreSum_eq_finite_sum (F : U × Z → ℝ) (a : U) (h : {z | (a,z) ∈ S}.Finite) :
    E.fibreSum F a = ∑ z ∈ h.toFinset, F (a,z) := by
  rw [E.fibreSum_eq_tsum]
  let : Fintype {z : Z // (a,z) ∈ S} := h.fintype
  rw [tsum_fintype]
  exact (Finset.sum_subtype h.toFinset (fun z => h.mem_toFinset (a := z)) (fun z => F (a,z))).symm

lemma fibreSum_nonneg (F : U × Z → ℝ) (hF : ∀ z, 0 ≤ F z) (a : U) :
    0 ≤ E.fibreSum F a := by
  apply tsum_nonneg
  intro n
  split_ifs
  · exact hF _
  · exact le_rfl

lemma fibreSum_eq_zero_iff (F : U × Z → ℝ) (hF : ∀ z, 0 ≤ F z)
    (a : U) (h : {z | (a,z) ∈ S}.Finite) :
    E.fibreSum F a = 0 ↔ ∀ z, (a,z) ∈ S → F (a,z) = 0 := by
  rw [E.fibreSum_eq_finite_sum F a h,Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hF (a,z))]
  simp only [h.mem_toFinset,Set.mem_ofPred_eq]

lemma fibreSum_eq_sum_equiv {K : Type*} [Fintype K] (a : U)
    (e : K ≃ {z : Z // (a,z) ∈ S}) (F : U × Z → ℝ) :
    E.fibreSum F a = ∑ k, F (a,(e k).val) := by
  rw [E.fibreSum_eq_tsum,←e.tsum_eq,tsum_fintype]

variable {R : Set (U × W)} (D : BorelFibreEnumeration R)
lemma fibreSum_transport (a b : U) (e : {z : Z // (a,z) ∈ S} ≃ {w : W // (b,w) ∈ R})
    (F : U × Z → ℝ) (G : U × W → ℝ)
    (he : ∀ z, F (a,z.val) = G (b,(e z).val)) : E.fibreSum F a = D.fibreSum G b := by
  rw [E.fibreSum_eq_tsum,D.fibreSum_eq_tsum,←e.tsum_eq]
  exact tsum_congr he

variable {C : Type*} [MeasurableSpace C] [MeasurableSingletonClass C]

public def restrictLevel (ψ : U × Z → C) (hψ : Measurable ψ) (b : C) :
    BorelFibreEnumeration {z | z ∈ S ∧ ψ z = b} where
  domain n := {a | a ∈ E.domain n ∧ ψ (a,E.section_ n a) = b}
  section_ := E.section_
  measurable_domain n := (E.measurable_domain n).inter
    ((hψ.comp (measurable_id.prodMk (E.measurable_section n))) (measurableSet_singleton b))
  measurable_section := E.measurable_section
  mem n a ha := ⟨E.mem n a ha.1,ha.2⟩
  cover a z hz := by
    obtain ⟨n,hn,he⟩ := E.cover a z hz.1
    exact ⟨n,⟨hn,he ▸ hz.2⟩,he⟩
  unique a n m hn hm he := E.unique a n m hn.1 hm.1 he
end

variable {U Z C : Type*} [MeasurableSpace U] [MeasurableSpace Z]
  [MeasurableSpace C] [MeasurableSingletonClass C]
  {S : Set (U × Z)} (E : BorelFibreEnumeration S)

lemma fibreSum_le_card_mul (F : U × Z → ℝ) (c : ℝ) (a : U)
    (h : {z | (a,z) ∈ S}.Finite) (hF : ∀ z, (a,z) ∈ S → F (a,z) ≤ c) :
    E.fibreSum F a ≤ h.toFinset.card * c := by
  rw [E.fibreSum_eq_finite_sum F a h]
  calc
    _ ≤ ∑ _z ∈ h.toFinset, c := Finset.sum_le_sum fun z hz => hF z (h.mem_toFinset.mp hz)
    _ = _ := by simp

lemma exists_positive_block (ν : Measure U) [IsFiniteMeasure ν]
    (ψ : U × Z → C) (hψ : Measurable ψ) (B : Set C) (hB : B.Countable)
    (F : U × Z → ℝ) (hF : Measurable F) (hF0 : ∀ z, 0 ≤ F z)
    (c : ℝ) (hc : 0 ≤ c) (hFc : ∀ z, F z ≤ c)
    (hcover : ∀ᵐ a ∂ν, ∀ z, (a,z) ∈ S → ψ (a,z) ∈ B)
    (hfinite : ∀ b ∈ B, ∃ N : ℕ, ∀ᵐ a ∂ν,
      ∃ h : {z | (a,z) ∈ S ∧ ψ (a,z) = b}.Finite, h.toFinset.card ≤ N)
    (hn : ¬ (∀ᵐ a ∂ν, ∀ z, (a,z) ∈ S → F (a,z) = 0)) :
    ∃ b ∈ B, 0 < ∫ a, (E.restrictLevel ψ hψ b).fibreSum F a ∂ν := by
  classical
  let : Countable B := hB.to_subtype
  by_contra hh
  have hz (b : B) : ∀ᵐ a ∂ν, (E.restrictLevel ψ hψ b.val).fibreSum F a = 0 := by
    obtain ⟨N,hN⟩ := hfinite b.val b.property
    have h0 : ∀ a, 0 ≤ (E.restrictLevel ψ hψ b.val).fibreSum F a :=
      (E.restrictLevel ψ hψ b.val).fibreSum_nonneg F hF0
    have hi : Integrable ((E.restrictLevel ψ hψ b.val).fibreSum F) ν := by
      apply Integrable.mono' (integrable_const ((N : ℝ) * c))
        ((E.restrictLevel ψ hψ b.val).measurable_fibreSum F hF).aestronglyMeasurable
      filter_upwards [hN] with a ha
      obtain ⟨h,hcard⟩ := ha
      rw [Real.norm_eq_abs,abs_of_nonneg (h0 a)]
      exact ((E.restrictLevel ψ hψ b.val).fibreSum_le_card_mul F c a h
        (fun z _ => hFc (a,z))).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hc)
    have he : ∫ a, (E.restrictLevel ψ hψ b.val).fibreSum F a ∂ν = 0 := by
      apply le_antisymm
      · exact not_lt.mp (fun h => hh ⟨b.val,b.property,h⟩)
      · exact integral_nonneg h0
    exact (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall h0) hi).mp he
  apply hn
  have hf (b : B) : ∀ᵐ a ∂ν, {z | (a,z) ∈ S ∧ ψ (a,z) = b.val}.Finite := by
    obtain ⟨N,hN⟩ := hfinite b.val b.property
    exact hN.mono fun a ha => ha.choose
  filter_upwards [hcover,ae_all_iff.mpr hz,ae_all_iff.mpr hf] with a ha hz hf
  intro z hzS
  let b : B := ⟨ψ (a,z),ha z hzS⟩
  exact ((E.restrictLevel ψ hψ b.val).fibreSum_eq_zero_iff F hF0 a (hf b)).mp
    (hz b) z ⟨hzS,rfl⟩

end BorelFibreEnumeration

namespace ArrayObjects.Object.Rolled
open MeasureTheory ProbabilityTheory Set
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)

public structure PositiveRawBlock (S : Set (RawLabel M)) (E : BorelFibreEnumeration S)
    (f : Arr I M.Y 0 → ℂ) where
  ψ : RawLabel M → LabelOrbitVector
  measurable_ψ : Measurable ψ
  a₀ : Arr I M.U 0
  b : LabelOrbitVector
  finite_block : {g : localProjectiveGroup (M.ownKernel 0) S a₀ |
    localGroupBlock (M.ownKernel 0) S ψ a₀ g = b}.Finite
  G : localProjectiveGroup (M.ownKernel 0) S a₀ ≃* localProjectiveGroup (M.ownKernel 0) S a₀
  block_shift : ∀ g, localGroupBlock (M.ownKernel 0) S ψ a₀ (G g) =
    labelShiftSecond.symm (localGroupBlock (M.ownKernel 0) S ψ a₀ g)
  identifications : ∀ᵐ a ∂M.parameterLaw 0,
    ∃ J : localProjectiveGroup (M.ownKernel 0) S a₀ ≃* localProjectiveGroup (M.ownKernel 0) S a,
      ∀ g, localGroupBlock (M.ownKernel 0) S ψ a (J g) = localGroupBlock (M.ownKernel 0) S ψ a₀ g
  time_labels : ∀ᵐ a ∂M.parameterLaw 0, ∀ q, (a,q) ∈ S →
    ψ (rawLabelTime M (a,q)) = labelShiftSecond (ψ (a,q))
  positive : 0 < ∫ a, (E.restrictLevel ψ measurable_ψ b).fibreSum
    (absoluteCoefficient (M.ownKernel 0) f) a ∂M.parameterLaw 0

variable (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]
    (hM : M.IsSaturated) (hk : 3 ≤ Fintype.card I)
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p))
    (S : Set (RawLabel M))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S})
    (E : BorelFibreEnumeration S)
    (Eπ : BorelFibreEnumeration (exactCodeSet (M.ownKernel 0) Λ (tupleParameter M)))
    (Eσ : BorelFibreEnumeration (rawExactSquare M Λ)) (s t : I) (hst : s ≠ t)

include hM hk hL hm hind hS Eπ Eσ hst in
lemma exists_positive_raw_block (i : I) (f : I → Arr I M.Y 0 → ℂ)
    (hf : ∀ j, Measurable (f j)) (hb : ∀ j y, ‖f j y‖ ≤ 1)
    (hpos : (∫ y, ∏ j, f j (plane 0 0 j y) ∂M.law 1) ≠ 0) :
    Nonempty (PositiveRawBlock M S E (f i)) := by
  obtain ⟨ψ,a₀,hψ,hBc,hcount,hall,hfinite,hJ,⟨G,hG⟩,hfib,hcover,ht⟩ :=
    exists_raw_finite_blocks M Λ hM hk hL hm hind S hS E Eπ Eσ s t hst
  have he := localGraph_group_equiv M Λ hm S hS i
  have hfin : ∀ b ∈ positiveLevels (E.measure (M.parameterLaw 0)) ψ, ∃ N : ℕ,
      ∀ᵐ a ∂M.parameterLaw 0,
      ∃ h : {q | (a,q) ∈ S ∧ ψ (a,q) = b}.Finite, h.toFinset.card ≤ N := by
    intro b hb
    have hB := (hfinite ⟨b,hb⟩).1
    refine ⟨hB.toFinset.card,?_⟩
    filter_upwards [he,hJ] with a he hJ
    obtain ⟨e,he⟩ := he
    obtain ⟨J,hJ⟩ := hJ
    exact localBlock_card_le (M.ownKernel 0) S ψ a₀ a b hB J hJ e he
  have hh := E.exists_positive_block (M.parameterLaw 0) ψ hψ
    (positiveLevels (E.measure (M.parameterLaw 0)) ψ) hBc
    (absoluteCoefficient (M.ownKernel 0) (f i))
    (measurable_absoluteCoefficient (M.ownKernel 0) (f i) (hf i))
    (absoluteCoefficient_nonneg (M.ownKernel 0) (f i)) 1 zero_le_one
    (fun z => absoluteCoefficient_le _ _ 1 z (Filter.Eventually.of_forall (hb i)))
    hcover hfin (raw_correlation_forces_coefficient M Λ hM hk hL hm S hS i f hf hb hpos)
  obtain ⟨b,hb,hpos⟩ := hh
  exact ⟨⟨ψ,hψ,a₀,b,(hfinite ⟨b,hb⟩).1,G,hG,hJ,ht,hpos⟩⟩
end ArrayObjects.Object.Rolled

section
open MeasureTheory Set
variable {U Z C : Type*} [MeasurableSpace U] [MeasurableSpace Z]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    {S : Set (U × Z)} (E : BorelFibreEnumeration S)
    (ψ : U × Z → C) (hψ : Measurable ψ)

public def fibreLevelEquiv (a b : U) (e : {z // (a,z) ∈ S} ≃ {z // (b,z) ∈ S})
    (D : C ≃ C) (he : ∀ z, ψ (b,(e z).val) = D (ψ (a,z.val))) (c : C) :
    {z // (a,z) ∈ S ∧ ψ (a,z) = D.symm c} ≃ {z // (b,z) ∈ S ∧ ψ (b,z) = c} :=
  Equiv.ofBijective (fun z => ⟨(e ⟨z.val,z.property.1⟩).val,⟨(e _).property,by
    rw [he,z.property.2,D.apply_symm_apply]⟩⟩) (by
    constructor
    · intro z w h
      have hv : (e ⟨z.val,z.property.1⟩).val = (e ⟨w.val,w.property.1⟩).val := congrArg (fun w : {z // (b,z) ∈ S ∧ ψ (b,z) = c} => w.val) h
      have hh : e ⟨z.val,z.property.1⟩ = e ⟨w.val,w.property.1⟩ := Subtype.ext hv
      have h' := e.injective hh
      exact Subtype.ext (Subtype.mk.inj h')
    · intro w
      let z := e.symm ⟨w.val,w.property.1⟩
      have hz : ψ (a,z.val) = D.symm c := by
        apply D.injective
        rw [D.apply_symm_apply,←he,e.apply_symm_apply]
        exact w.property.2
      refine ⟨⟨z.val,⟨z.property,hz⟩⟩,?_⟩
      apply Subtype.ext
      have hv : (e z).val = w.val := congrArg Subtype.val (e.apply_symm_apply ⟨w.val,w.property.1⟩)
      exact hv)

lemma fibreLevelSum_transport (a b : U) (e : {z // (a,z) ∈ S} ≃ {z // (b,z) ∈ S})
    (D : C ≃ C) (he : ∀ z, ψ (b,(e z).val) = D (ψ (a,z.val))) (c : C)
    (F G : U × Z → ℝ) (hFG : ∀ z, F (a,z.val) = G (b,(e z).val)) :
    (E.restrictLevel ψ hψ (D.symm c)).fibreSum F a =
      (E.restrictLevel ψ hψ c).fibreSum G b := by
  apply BorelFibreEnumeration.fibreSum_transport _ _ a b (fibreLevelEquiv ψ a b e D he c)
  intro z
  exact hFG ⟨z.val,z.property.1⟩
end

section
open MeasureTheory Set Filter
open scoped Topology
variable {U Z C : Type*} [MeasurableSpace U] [MeasurableSpace Z]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    {S : Set (U × Z)} (E : BorelFibreEnumeration S)
    (ψ : U × Z → C) (hψ : Measurable ψ) (D : C ≃ C) (b : C)
    (F : ℕ → U × Z → ℝ)
public def movingFibreSum (n : ℕ) (a : U) : ℝ :=
  (E.restrictLevel ψ hψ ((D.symm^[n]) b)).fibreSum (F n) a

lemma measurable_movingFibreSum (hm : ∀ n, Measurable (F n)) (n : ℕ) :
    Measurable (movingFibreSum E ψ hψ D b F n) :=
  (E.restrictLevel ψ hψ _).measurable_fibreSum _ (hm n)

variable (ν : Measure U) (T : U → U) (hT : MeasurePreserving T ν ν)
lemma movingFibreSum_step
    (h : ∀ᵐ a ∂ν, ∃ e : {z // (a,z) ∈ S} ≃ {z // (T a,z) ∈ S},
      (∀ z, ψ (T a,(e z).val) = D (ψ (a,z.val))) ∧
      (∀ n z, F (n+1) (a,z.val) = F n (T a,(e z).val))) (n : ℕ) :
    movingFibreSum E ψ hψ D b F (n+1) =ᵐ[ν]
      (movingFibreSum E ψ hψ D b F n) ∘ T := by
  filter_upwards [h] with a ha
  obtain ⟨e,he,hF⟩ := ha
  change (E.restrictLevel ψ hψ _).fibreSum _ a = (E.restrictLevel ψ hψ _).fibreSum _ (T a)
  rw [Function.iterate_succ_apply']
  exact fibreLevelSum_transport E ψ hψ a (T a) e D he _ _ _ (hF n)

include hT in
lemma movingFibreSum_iterate
    (hstep : ∀ n, movingFibreSum E ψ hψ D b F (n+1) =ᵐ[ν]
      (movingFibreSum E ψ hψ D b F n) ∘ T) (n : ℕ) :
    movingFibreSum E ψ hψ D b F n =ᵐ[ν]
      (movingFibreSum E ψ hψ D b F 0) ∘ T^[n] := by
  induction n with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ n ih =>
    filter_upwards [hstep n,hT.quasiMeasurePreserving.ae_eq_comp ih] with a h1 h2
    exact h1.trans h2

include hT in
lemma movingFibreSum_integral [IsFiniteMeasure ν]
    (hm : ∀ n, Measurable (F n))
    (hstep : ∀ n, movingFibreSum E ψ hψ D b F (n+1) =ᵐ[ν]
      (movingFibreSum E ψ hψ D b F n) ∘ T) (n : ℕ) :
    ∫ a, movingFibreSum E ψ hψ D b F n a ∂ν =
      ∫ a, movingFibreSum E ψ hψ D b F 0 a ∂ν := by
  rw [integral_congr_ae (movingFibreSum_iterate E ψ hψ D b F ν T hT hstep n)]
  have hmap := integral_map (hT.iterate n).measurable.aemeasurable
    ((measurable_movingFibreSum E ψ hψ D b F hm 0).aestronglyMeasurable (μ := ν.map (T^[n])))
  rw [(hT.iterate n).map_eq] at hmap
  exact hmap.symm

include hT in
lemma movingFibreSum_bound
    (hstep : ∀ n, movingFibreSum E ψ hψ D b F (n+1) =ᵐ[ν]
      (movingFibreSum E ψ hψ D b F n) ∘ T) (c : ℝ)
    (hb : ∀ᵐ a ∂ν, 0 ≤ movingFibreSum E ψ hψ D b F 0 a ∧
      movingFibreSum E ψ hψ D b F 0 a ≤ c) (n : ℕ) :
    ∀ᵐ a ∂ν, 0 ≤ movingFibreSum E ψ hψ D b F n a ∧ movingFibreSum E ψ hψ D b F n a ≤ c := by
  filter_upwards [movingFibreSum_iterate E ψ hψ D b F ν T hT hstep n,
    (hT.iterate n).quasiMeasurePreserving.ae hb] with a he ha
  rwa [he]
end

section
open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate
local instance : MeasurableSpace Circle := OAI.Rokhlin.circleMeasSpaceDef
local instance : BorelSpace Circle := OAI.Rokhlin.circleBorelSpaceDef
variable {U Y : Type*} [MeasurableSpace U] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y] (κ : Kernel U Y) [IsMarkovKernel κ]
lemma absoluteCoefficient_transport (F : U → U) (E : Y ≃ᵐ Y)
    (f : Y → ℂ) (q : HilbertCode κ) (hq : q.IsUnimodular)
    (hE : MeasurePreserving E (κ q.base) (κ (F q.base))) :
    absoluteCoefficient κ f (F q.base,HilbertCode.transport F E q) =
      absoluteCoefficient κ (f ∘ E) (q.base,q) := by
  obtain ⟨d,hd,hr⟩ := HilbertCode.transport_representative F E q hq hE
  have ht := HilbertCode.circleRep_ae (HilbertCode.transport F E q)
    (HilbertCode.transport_unimodular F E q)
  have hs := (MeasurePreserving.symm E hE).quasiMeasurePreserving.ae_eq_comp (HilbertCode.circleRep_ae q hq)
  have he : (fun y => (HilbertCode.circleRep (HilbertCode.transport F E q) y : ℂ)) =ᵐ[κ (F q.base)]
      fun y => d * (HilbertCode.circleRep q (E.symm y) : ℂ) := by
    filter_upwards [ht,hr,hs] with y h1 h2 h3
    exact h1.trans (h2.trans (congrArg (d * ·) h3.symm))
  rw [absoluteCoefficient,norm_integral_mul_conj_of_phase _ _ _ d hd he]
  rw [←hE.integral_comp E.measurableEmbedding (fun y => f y * conj (HilbertCode.circleRep q (E.symm y) : ℂ))]
  simp only [E.symm_apply_apply,absoluteCoefficient,Function.comp_apply]
end

namespace ArrayObjects.Object.Rolled
open MeasureTheory ProbabilityTheory Set
universe u
variable {I : Type u} [Fintype I] [retained14 : DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
    (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (S : Set (RawLabel M))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S})
    (i : I) (E : BorelFibreEnumeration S)
    (ψ : RawLabel M → LabelOrbitVector) (hψ : Measurable ψ)
    (ht : ∀ᵐ a ∂M.parameterLaw 0, ∀ q, (a,q) ∈ S →
      ψ (rawLabelTime M (a,q)) = labelShiftSecond (ψ (a,q)))

include hL hm hS ht i in
include retained14 in
lemma raw_moving_sum_step (b : LabelOrbitVector) (f : Arr I M.Y 0 → ℂ) (n : ℕ) :
    movingFibreSum E ψ hψ labelShiftSecond.toEquiv b
      (fun n => absoluteCoefficient (M.ownKernel 0) (f ∘ (amap M.timeY 0)^[n])) (n+1) =ᵐ[M.parameterLaw 0]
      (movingFibreSum E ψ hψ labelShiftSecond.toEquiv b
        (fun n => absoluteCoefficient (M.ownKernel 0) (f ∘ (amap M.timeY 0)^[n])) n) ∘ amap M.timeU 0 := by
  let _ := retained14
  apply movingFibreSum_step
  filter_upwards [localGraph_time_equiv M Λ i hL hm S hS,
    localGraph_code_properties M Λ i S hS, M.ownKernel_time_preserving 0,ht] with a he hq htime ht
  obtain ⟨e,he⟩ := he
  refine ⟨e,?_,?_⟩
  · intro q
    rw [he]
    exact ht q q.property
  · intro n q
    rw [he]
    obtain ⟨hb,_,hu⟩ := hq q q.property
    have H := absoluteCoefficient_transport (M.ownKernel 0) (amap M.timeU 0)
      (amapEquiv M.timeY 0) (f ∘ (amap M.timeY 0)^[n]) q.val hu (by rw [hb]; exact htime)
    rw [hb] at H
    rw [H]
    congr 1
end ArrayObjects.Object.Rolled

section
open MeasureTheory Set
variable {U Z C H : Type*} [MeasurableSpace U] [MeasurableSpace Z]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    {S : Set (U × Z)} (E : BorelFibreEnumeration S)
    (ψ : U × Z → C) (hψ : Measurable ψ) (D : C ≃ C)
    (τ : H → C) (G : H ≃ H)
    (hG : ∀ h, τ (G h) = D.symm (τ h))
include hG in
omit [MeasurableSpace C] [MeasurableSingletonClass C] in
lemma block_iterate (n : ℕ) (l : H) :
    τ ((G^[n]) l) = (D.symm^[n]) (τ l) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',hG,ih,Function.iterate_succ_apply']

public def movingBlockCodeEquiv (a : U) (e : H ≃ {z // (a,z) ∈ S})
    (he : ∀ l, ψ (a,(e l).val) = τ l) (b : C) (n : ℕ) :
    {l // τ l = b} ≃ {z // (a,z) ∈ S ∧ ψ (a,z) = (D.symm^[n]) b} :=
  (Equiv.subtypeEquiv (p := fun l => τ l = b)
    (q := fun z : {z // (a,z) ∈ S} => ψ (a,z.val) = (D.symm^[n]) b) ((G^n).trans e) (by
    intro l
    change τ l = b ↔ ψ (a,(e ((G^n) l)).val) = (D.symm^[n]) b
    rw [he,Equiv.Perm.coe_pow,block_iterate D τ G hG]
    exact (Function.Injective.iterate D.symm.injective n).eq_iff.symm)).trans
      { toFun := fun z => ⟨z.val.val,z.val.property,z.property⟩
        invFun := fun z => ⟨⟨z.val,z.property.1⟩,z.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }

include hG in
lemma movingBlock_sum (a : U) (e : H ≃ {z // (a,z) ∈ S})
    (he : ∀ l, ψ (a,(e l).val) = τ l) (b : C)
    (hb : {l | τ l = b}.Finite) (n : ℕ) (F : U × Z → ℝ) :
    (E.restrictLevel ψ hψ ((D.symm^[n]) b)).fibreSum F a =
      ∑ l ∈ hb.toFinset, F (a,(e ((G^[n]) l)).val) := by
  classical
  let : Fintype {l : H // τ l = b} := hb.fintype
  rw [(E.restrictLevel ψ hψ _).fibreSum_eq_sum_equiv a
    (movingBlockCodeEquiv ψ D τ G hG a e he b n) F]
  change (∑ k : {l : H // τ l = b}, F (a,(e ((G^[n]) k.val)).val)) = _
  exact (Finset.sum_subtype hb.toFinset (fun l => hb.mem_toFinset (a := l))
    (fun l => F (a,(e ((G^[n]) l)).val))).symm
end

section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
local instance : MeasurableSpace Circle := OAI.Rokhlin.circleMeasSpaceDef
local instance : BorelSpace Circle := OAI.Rokhlin.circleBorelSpaceDef
variable {Y I : Type*} [MeasurableSpace Y] [Fintype I] [DecidableEq I]
lemma exactCircleTuples_mean_zero (hk : 3 ≤ Fintype.card I)
    (μ : Measure (I → Y)) [IsProbabilityMeasure μ] (ν : I → Measure Y)
    (hm : ∀ i, MeasurePreserving (fun y : I → Y => y i) μ (ν i))
    (hind : ∀ i, iIndepFun (fun j : (Finset.univ.erase i : Finset I) =>
      fun y : I → Y => y j) μ)
    (f : I → MeasurableCircle Y) (hf : f ∈ exactCircleTuples μ)
    (i : I) (hi : projectiveCircle (ν i) (f i) (measurableCircle_measurable Y (f i)) ≠ 1) :
    ∫ y, (f i y : ℂ) ∂ν i = 0 := by
  have hfm (j : I) : Measurable (fun y : Y => (f j y : ℂ)) :=
    measurable_subtype_coe.comp (measurableCircle_measurable Y (f j))
  have hpm (j : I) : Measurable (fun y : I → Y => (f j (y j) : ℂ)) :=
    (hfm j).comp (measurable_pi_apply j)
  have hpn (j : I) : ∀ᵐ y ∂μ, ‖(f j (y j) : ℂ)‖ = 1 :=
    Filter.Eventually.of_forall fun _ => Circle.norm_coe _
  have hpi (j : I) : iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Y => (f t (y t) : ℂ)) μ :=
    (hind j).comp (fun t y => (f t y : ℂ)) (fun t => hfm t)
  obtain ⟨c,hc⟩ := hf
  have hc' : ∀ᵐ y ∂μ, ∏ j, (f j (y j) : ℂ) = (c : ℂ) := by
    filter_upwards [hc] with y hy
    exact (map_prod Circle.coeHom _ _).symm.trans (congrArg (fun a : Circle => (a : ℂ)) hy)
  have hx := exact_tuple_dichotomy hk (fun j (y : I → Y) => (f j (y j) : ℂ))
    (fun j => (hpm j).aestronglyMeasurable) hpn hpi (c : ℂ) (Circle.norm_coe c) hc'
  rcases hx with hz | he
  · rw [←(hm i).map_eq,integral_map (hm i).aemeasurable (hfm i).aestronglyMeasurable]
    exact hz i
  · exfalso
    apply hi
    let a : Circle := ⟨∫ y, (f i (y i) : ℂ) ∂μ,mem_sphere_zero_iff_norm.mpr (he i).2⟩
    have hj : ∀ᵐ y ∂μ, f i (y i) = a :=
      (he i).1.mono fun _ h => Circle.coe_injective h
    have hj' : (f i : Y → Circle) =ᵐ[ν i] fun _ => a := by
      rw [←(hm i).map_eq]
      apply (ae_map_iff (hm i).measurable.aemeasurable
        (measurableSet_eq_fun (measurableCircle_measurable Y (f i)) measurable_const)).mpr
      exact hj
    rw [←projectiveCircle_one (ν i),projectiveCircle_eq_iff]
    exact ⟨a,by simpa only [mul_one] using hj'⟩

lemma exactProjectiveSlot_mean_zero (hk : 3 ≤ Fintype.card I)
    (μ : Measure (I → Y)) [IsProbabilityMeasure μ] (ν : I → Measure Y)
    (hm : ∀ i, MeasurePreserving (fun y : I → Y => y i) μ (ν i))
    (hind : ∀ i, iIndepFun (fun j : (Finset.univ.erase i : Finset I) =>
      fun y : I → Y => y j) μ) (i : I)
    (g : ProjectiveCircle (ν i)) (hg : g ∈ (exactProjectiveSlot μ ν i).range) (hne : g ≠ 1) :
    ∫ y, projectiveCharacter (ν i) g y ∂ν i = 0 := by
  obtain ⟨a,ha⟩ := hg
  obtain ⟨f,hf,hfa⟩ := a.property
  have hfi : projectiveCircle (ν i) (f i) (measurableCircle_measurable Y (f i)) = g := by
    change tupleProjectivize ν f i = g
    rw [hfa]
    exact ha
  have hz := exactCircleTuples_mean_zero hk μ ν hm hind f hf i (fun h => hne (hfi.symm.trans h))
  have he : projectiveCircle (ν i) (projectiveRep (ν i) g) (measurableCircle_measurable Y _) =
      projectiveCircle (ν i) (f i) (measurableCircle_measurable Y _) :=
    (projectiveRep_class (ν i) g).trans hfi.symm
  obtain ⟨c,hc⟩ := (projectiveCircle_eq_iff (ν i) _ _ _ _).mp he
  have hc' : projectiveCharacter (ν i) g =ᵐ[ν i] fun y => (c : ℂ) * (f i y : ℂ) :=
    hc.mono fun _ h => congrArg (fun c : Circle => (c : ℂ)) h
  rw [integral_congr_ae hc',integral_const_mul,hz,mul_zero]
end

section
open MeasureTheory ProbabilityTheory Set
variable {P U Y I : Type*} [MeasurableSpace P] [MeasurableSpace U] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y] [Fintype I] [DecidableEq I]
  (κ : Kernel U Y) [IsMarkovKernel κ] (Λ : Kernel P (I → Y)) [IsMarkovKernel Λ]
  (u : P → I → U) (S : Set (U × HilbertCode κ))
lemma localProjectiveCharacters (hk : 3 ≤ Fintype.card I) (p : P) (i : I)
    (hm : ∀ j, MeasurePreserving (fun y : I → Y => y j) (Λ p) (κ (u p j)))
    (hind : ∀ j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Y => y t) (Λ p))
    (hS : {q | ∃ a, (p,a) ∈ exactCodeSet κ Λ u ∧ a i = q} = {q | (u p i,q) ∈ S}) :
    ProjectiveCharacters (κ (u p i))
      (fun g : Additive (localProjectiveGroup κ S (u p i)) =>
        projectiveCharacter (κ (u p i)) g.toMul.val) := by
  apply projectiveCharacters_of_zero_mean
  intro g hg
  apply exactProjectiveSlot_mean_zero hk (Λ p) (fun j => κ (u p j)) hm hind i g.val
  · rw [←localProjectiveGroup_eq κ Λ u S p i hm hS]
    exact g.property
  · intro he
    apply hg
    exact Subtype.ext he
end

namespace ArrayObjects.Object.Rolled
open MeasureTheory ProbabilityTheory Set
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
    (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]
    (hk : 3 ≤ Fintype.card I)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p))
    (S : Set (RawLabel M))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S})
include hk hm hind hS in
lemma localGraph_projectiveCharacters (i : I) :
    ∀ᵐ a ∂M.parameterLaw 0, ProjectiveCharacters (M.ownKernel 0 a)
      (fun g : Additive (localProjectiveGroup (M.ownKernel 0) S a) =>
        projectiveCharacter (M.ownKernel 0 a) g.toMul.val) := by
  have hp : ∀ᵐ p ∂M.parameterLaw 1, ProjectiveCharacters (M.ownKernel 0 (tupleParameter M p i))
      (fun g : Additive (localProjectiveGroup (M.ownKernel 0) S (tupleParameter M p i)) =>
        projectiveCharacter (M.ownKernel 0 (tupleParameter M p i)) g.toMul.val) := by
    filter_upwards [hS] with p hp
    exact localProjectiveCharacters (M.ownKernel 0) Λ (tupleParameter M) S hk p i (hm p) (hind p) (hp i)
  have hd := ae_map_descent (P := fun a => ProjectiveCharacters (M.ownKernel 0 a)
    (fun g : Additive (localProjectiveGroup (M.ownKernel 0) S a) =>
      projectiveCharacter (M.ownKernel 0 a) g.toMul.val))
    (M.parameterLaw 1) (measurable_plane 0 0 i) hp
  rwa [M.parameterLaw_consistent 0 0 i] at hd
end ArrayObjects.Object.Rolled

namespace ProjectiveCharacters
open MeasureTheory
variable {Y L K : Type*} [MeasurableSpace Y] [AddCommGroup L] [AddCommGroup K]
    {η : Measure Y} {χ : L → Y → ℂ}
lemma reindex (hχ : ProjectiveCharacters η χ) (e : K ≃+ L) :
    ProjectiveCharacters η (fun k => χ (e k)) where
  measurable k := hχ.measurable _
  modulus k := hχ.modulus _
  zero := by simpa only [map_zero] using hχ.zero
  mul k l := by simpa only [map_add] using hχ.mul (e k) (e l)
  mean k hk := hχ.mean (e k) (by intro h; exact hk (e.injective (h.trans (map_zero e).symm)))
end ProjectiveCharacters

section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ComplexConjugate
variable {X Y L A : Type*} [MeasurableSpace X] [MeasurableSpace Y] [AddCommGroup L]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {η : Measure Y} [IsProbabilityMeasure η]
    (x : Y → X) (hx : MeasurePreserving x η μ)
    (t : ℕ → X → X) (ht : ∀ m, MeasurePreserving (t m) μ μ)
    (htadd : ∀ a b z, t (a+b) z = t b (t a z))
    (hmix : ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
      Tendsto (fun m => μ (A ∩ t m ⁻¹' B)) atTop (𝓝 (μ A * μ B)))
    (a : X → A) (ha : Measurable a) (v : A → ℂ)
    (hcenter : ∫ z, v (a z) ∂μ = 0)
    (hH : Tendsto (fun n : ℕ => wordEntropy (η := μ) (fun m z => a (t m z)) n / n)
      atTop (𝓝 0))
    {χ : L → Y → ℂ} (hχ : ProjectiveCharacters η χ)
    (G : L ≃ₗ[ℤ] L)

include hx ht htadd hmix ha hcenter hH hχ in
lemma finite_block_cancellation (B : Finset L) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ m ∈ Finset.range N,
      ∑ l ∈ B, ‖∫ y, v (a (t m (x y))) * conj (χ ((G ^ m) l) y) ∂η‖)
      atTop (𝓝 0) := by
  have h := tendsto_finsetSum B (fun l _ =>
    orbit_cancellation x hx t ht htadd hmix a ha v hcenter hH hχ G l)
  simp only [Finset.sum_const_zero] at h
  convert h using 1
  funext N
  rw [←Finset.mul_sum,Finset.sum_comm]

variable {U : Type*} [MeasurableSpace U] (ν : Measure U) [IsProbabilityMeasure ν]

lemma constant_integral_zero_of_bounded_cesaro (s : ℕ → U → ℝ) (C c : ℝ)
    (hC : 0 ≤ C) (hs : ∀ n, AEStronglyMeasurable (s n) ν)
    (hb : ∀ n, ∀ᵐ u ∂ν, 0 ≤ s n u ∧ s n u ≤ C)
    (hc : ∀ n, ∫ u, s n u ∂ν = c)
    (hlim : ∀ᵐ u ∂ν, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ m ∈ Finset.range N, s m u)
      atTop (𝓝 0)) : c = 0 := by
  let F : ℕ → U → ℝ := fun N u => (N : ℝ)⁻¹ * ∑ m ∈ Finset.range N, s m u
  have hsi (n : ℕ) : Integrable (s n) ν :=
    Integrable.mono' (integrable_const C) (hs n) ((hb n).mono fun u hu => by
      rw [Real.norm_eq_abs,abs_of_nonneg hu.1]
      exact hu.2)
  have hfm (N : ℕ) : AEStronglyMeasurable (F N) ν :=
    (Finset.aestronglyMeasurable_fun_sum _ (fun m _ => hs m)).const_mul _
  have hfb (N : ℕ) : ∀ᵐ u ∂ν, ‖F N u‖ ≤ C := by
    filter_upwards [ae_all_iff.mpr hb] with u hu
    have hn : 0 ≤ F N u := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun m _ => (hu m).1)
    rw [Real.norm_eq_abs,abs_of_nonneg hn]
    have hle : ∑ m ∈ Finset.range N, s m u ≤ N * C := by
      calc
        _ ≤ ∑ _m ∈ Finset.range N, C := Finset.sum_le_sum fun m _ => (hu m).2
        _ = _ := by simp
    by_cases hN : N=0
    · subst N; simpa [F] using hC
    · unfold F
      calc
        _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * C) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (Nat.cast_nonneg _))
        _ = C := by rw [←mul_assoc,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN),one_mul]
  have hfint (N : ℕ) (hN : N ≠ 0) : ∫ u, F N u ∂ν = c := by
    simp only [F,integral_const_mul,integral_finsetSum _ (fun m _ => hsi m),hc,
      Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    rw [←mul_assoc,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN),one_mul]
  have hd := tendsto_integral_of_dominated_convergence (μ := ν) (fun _ => C)
    hfm (integrable_const C) hfb hlim
  have he : (fun N : ℕ => ∫ u, F N u ∂ν) =ᶠ[atTop] fun _ => c := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact hfint N (by omega)
  have hd' : Tendsto (fun _ : ℕ => c) atTop (𝓝 (0 : ℝ)) := by
    simpa only [integral_zero] using hd.congr' he
  exact tendsto_nhds_unique tendsto_const_nhds hd'
end

section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BigOperators ComplexConjugate
variable {U Y X A C : Type*} [MeasurableSpace U] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y] [MeasurableSpace X]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    (κ : Kernel U Y) [IsMarkovKernel κ] (S : Set (U × HilbertCode κ))
    (E : BorelFibreEnumeration S) (ψ : U × HilbertCode κ → C) (hψ : Measurable ψ)
    (D : C ≃ C) (a₀ a : U) (b : C)
    (hb : {g : localProjectiveGroup κ S a₀ | localGroupBlock κ S ψ a₀ g = b}.Finite)
    (G : localProjectiveGroup κ S a₀ ≃* localProjectiveGroup κ S a₀)
    (hG : ∀ g, localGroupBlock κ S ψ a₀ (G g) = D.symm (localGroupBlock κ S ψ a₀ g))
    (J : localProjectiveGroup κ S a₀ ≃* localProjectiveGroup κ S a)
    (hJ : ∀ g, localGroupBlock κ S ψ a (J g) = localGroupBlock κ S ψ a₀ g)
    (e : {q // (a,q) ∈ S} ≃ localProjectiveGroup κ S a)
    (he : ∀ q, (e q).val = HilbertCode.projective a q.val)
    (hχ : ProjectiveCharacters (κ a)
      (fun g : Additive (localProjectiveGroup κ S a) => projectiveCharacter (κ a) g.toMul.val))
    {μ : Measure X} [IsProbabilityMeasure μ]
    (x : Y → X) (hx : MeasurePreserving x (κ a) μ)
    (t : ℕ → X → X) (ht : ∀ m, MeasurePreserving (t m) μ μ)
    (htadd : ∀ c d z, t (c+d) z = t d (t c z))
    (hmix : ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
      Tendsto (fun m => μ (A ∩ t m ⁻¹' B)) atTop (𝓝 (μ A * μ B)))
    (α : X → A) (hα : Measurable α) (v : A → ℂ)
    (hcenter : ∫ z, v (α z) ∂μ = 0)
    (hH : Tendsto (fun n : ℕ => wordEntropy (η := μ) (fun m z => α (t m z)) n / n)
      atTop (𝓝 0))
    (R : Y → Y) (f : Y → ℂ) (hf : ∀ n y, f ((R^[n]) y) = v (α (t n (x y))))
include hb hG hJ he hχ hx ht htadd hmix hα hcenter hH hf in
lemma local_moving_cancellation :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
      (E.restrictLevel ψ hψ ((D.symm^[n]) b)).fibreSum
        (absoluteCoefficient κ (f ∘ R^[n])) a) atTop (𝓝 0) := by
  classical
  let H := Additive (localProjectiveGroup κ S a₀)
  let G' : H ≃ₗ[ℤ] H := G.toAdditive.toIntLinearEquiv
  let τ : H → C := fun g => localGroupBlock κ S ψ a₀ g.toMul
  have hb' : {g : H | τ g = b}.Finite := hb
  let e' : H ≃ {q // (a,q) ∈ S} :=
    { toFun := fun g => e.symm (J g.toMul)
      invFun := fun q => Additive.ofMul (J.symm (e q))
      left_inv := by intro g; simp
      right_inv := by intro q; simp }
  have he' (g : H) : ψ (a,(e' g).val) = τ g := by
    dsimp only [e',Equiv.coe_fn_mk]
    rw [←localGroupBlock_equiv κ S ψ a e he,e.apply_symm_apply,hJ]
  have hG' (g : H) : τ (G'.toEquiv g) = D.symm (τ g) := hG _
  have hs (n : ℕ) :
      (E.restrictLevel ψ hψ ((D.symm^[n]) b)).fibreSum
        (absoluteCoefficient κ (f ∘ R^[n])) a =
      ∑ l ∈ hb'.toFinset, ‖∫ y, v (α (t n (x y))) *
        conj (projectiveCharacter (κ a) (J ((G'^n) l).toMul).val y) ∂κ a‖ := by
    rw [movingBlock_sum E ψ hψ D τ G'.toEquiv hG' a e' he' b hb' n]
    apply Finset.sum_congr rfl
    intro l hl
    rw [absoluteCoefficient_projective]
    have hq : HilbertCode.projective a (e' ((G'.toEquiv^[n]) l)).val =
        (J ((G'^n) l).toMul).val := by
      rw [←he]
      dsimp only [e',Equiv.coe_fn_mk]
      rw [e.apply_symm_apply]
      rw [LinearEquiv.coe_pow]
      rfl
    rw [hq]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      dsimp only [Function.comp_apply]
      rw [hf]
  have hc := finite_block_cancellation x hx t ht htadd hmix α hα v hcenter hH
    (hχ.reindex J.toAdditive) G' hb'.toFinset
  simp only [hs]
  convert hc using 1
  rfl
end

namespace ArrayObjects.Object
open MeasureTheory
universe u
variable {I : Type u} [Fintype I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
lemma selected_time_iterate (n : ℕ) (y : Arr I M.Y 0) :
    M.x (zeroEquiv I M.Y ((amap M.timeY 0)^[n] y)) =
      (T^[n]) (M.x (zeroEquiv I M.Y y)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have h : M.x (M.timeY (zeroEquiv I M.Y ((amap M.timeY 0)^[n] y))) =
      T (M.x (zeroEquiv I M.Y ((amap M.timeY 0)^[n] y))) := congrFun M.time_x _
    exact h.trans (congrArg T ih)
end ArrayObjects.Object

namespace ArrayObjects.Object.Rolled
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BigOperators

section RawCorrelation
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
    (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]
    (hM : M.IsSaturated) (hk : 3 ≤ Fintype.card I)
    (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M)
    (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (tupleParameter M p j)))
    (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
      fun y : I → Arr I M.Y 0 => y t) (Λ p))
    (S : Set (RawLabel M))
    (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p,q) ∈ rawLineGraph M Λ i} =
      {q | (tupleParameter M p i,q) ∈ S})
    (E : BorelFibreEnumeration S)
    (Eπ : BorelFibreEnumeration (exactCodeSet (M.ownKernel 0) Λ (tupleParameter M)))
    (Eσ : BorelFibreEnumeration (rawExactSquare M Λ)) (s t : I) (hst : s ≠ t)
    {μ : Measure X} [IsProbabilityMeasure μ] (hμ : M.localLaw.map M.x = μ)
    (hT : MeasurePreserving T μ μ)
    (hmix : ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n => μ (A ∩ (T^[n]) ⁻¹' B)) atTop (𝓝 (μ A * μ B)))
    {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (α : X → A) (hα : Measurable α) (v : A → ℂ)
    (hcenter : ∫ z, v (α z) ∂μ = 0)
    (hH : Tendsto (fun n : ℕ => wordEntropy (η := μ) (fun m z => α ((T^[m]) z)) n / n)
      atTop (𝓝 0))
include hM hk hL hm hind hS E Eπ Eσ hst hμ hT hmix hα hcenter hH in
lemma raw_correlation_zero (i : I) (f : I → Arr I M.Y 0 → ℂ)
    (hf : ∀ j, Measurable (f j)) (hb : ∀ j y, ‖f j y‖ ≤ 1)
    (hi : ∀ y, f i y = v (α (M.x (zeroEquiv I M.Y y)))) :
    (∫ y, ∏ j, f j (plane 0 0 j y) ∂M.law 1) = 0 := by
  classical
  by_contra hn
  obtain ⟨P⟩ := exists_positive_raw_block M Λ hM hk hL hm hind S hS E Eπ Eσ s t hst i f hf hb hn
  let F := fun n => absoluteCoefficient (M.ownKernel 0) (f i ∘ (amap M.timeY 0)^[n])
  let bsum := movingFibreSum E P.ψ P.measurable_ψ labelShiftSecond.toEquiv P.b F
  have hFm (n : ℕ) : Measurable (F n) := measurable_absoluteCoefficient _ _
    ((hf i).comp ((measurable_amap M.timeY.measurable 0).iterate n))
  have hstep (n : ℕ) : bsum (n+1) =ᵐ[M.parameterLaw 0] (bsum n) ∘ amap M.timeU 0 :=
    raw_moving_sum_step M Λ hL hm S hS i E P.ψ P.measurable_ψ P.time_labels P.b (f i) n
  have he := localGraph_group_equiv M Λ hm S hS i
  let C : ℝ := P.finite_block.toFinset.card
  have hbound0 : ∀ᵐ a ∂M.parameterLaw 0, 0 ≤ bsum 0 a ∧ bsum 0 a ≤ C := by
    filter_upwards [he,P.identifications] with a ha hJ
    obtain ⟨e,he⟩ := ha
    obtain ⟨J,hJ⟩ := hJ
    obtain ⟨hfin,hcard⟩ := localBlock_card_le (M.ownKernel 0) S P.ψ P.a₀ a P.b P.finite_block J hJ e he
    constructor
    · exact (E.restrictLevel P.ψ P.measurable_ψ P.b).fibreSum_nonneg _
        (absoluteCoefficient_nonneg _ _) a
    · have h := (E.restrictLevel P.ψ P.measurable_ψ P.b).fibreSum_le_card_mul
        (F 0) 1 a hfin (fun q _ => absoluteCoefficient_le _ _ 1 (a,q)
          (Eventually.of_forall (hb i)))
      exact h.trans (by simpa only [mul_one] using (Nat.cast_le (α := ℝ)).mpr hcard)
  have hzero := constant_integral_zero_of_bounded_cesaro (M.parameterLaw 0) bsum C
    (∫ a, bsum 0 a ∂M.parameterLaw 0) (Nat.cast_nonneg _) (fun n =>
      (measurable_movingFibreSum E P.ψ P.measurable_ψ labelShiftSecond.toEquiv P.b F hFm n).aestronglyMeasurable)
    (movingFibreSum_bound E P.ψ P.measurable_ψ labelShiftSecond.toEquiv P.b F
      (M.parameterLaw 0) (amap M.timeU 0) (M.parameterLaw_invariant 0) hstep C hbound0)
    (movingFibreSum_integral E P.ψ P.measurable_ψ labelShiftSecond.toEquiv P.b F
      (M.parameterLaw 0) (amap M.timeU 0) (M.parameterLaw_invariant 0) hFm hstep) ?_
  · exact (ne_of_gt P.positive) hzero
  · filter_upwards [he,P.identifications,localGraph_projectiveCharacters M Λ hk hm hind S hS i,
      M.ownKernel_zero_image] with a ha hJ hχ hxa
    obtain ⟨e,he⟩ := ha
    obtain ⟨J,hJ⟩ := hJ
    have hx : MeasurePreserving (M.x ∘ zeroEquiv I M.Y) (M.ownKernel 0 a) μ :=
      ⟨M.measurable_x.comp (zeroEquiv I M.Y).measurable,hxa.trans hμ⟩
    apply local_moving_cancellation (M.ownKernel 0) S E P.ψ P.measurable_ψ
      labelShiftSecond.toEquiv P.a₀ a P.b P.finite_block P.G P.block_shift J hJ e he hχ
      (M.x ∘ zeroEquiv I M.Y) hx (fun n => T^[n]) (fun n => hT.iterate n)
      (fun c d z => by rw [Nat.add_comm,Function.iterate_add_apply]) hmix α hα v hcenter hH
      (amap M.timeY 0) (f i)
    intro n y
    rw [hi,M.selected_time_iterate]
    rfl
end RawCorrelation
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    {base : InitialLaws I X T} (M : Object I base)
    (hM : M.IsSaturated) (hk : 3 ≤ Fintype.card I)
    {μ : Measure X} [IsProbabilityMeasure μ] (hμ : M.localLaw.map M.x = μ)
    (hT : MeasurePreserving T μ μ)
    (hmix : ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n => μ (A ∩ (T^[n]) ⁻¹' B)) atTop (𝓝 (μ A * μ B)))
    {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (α : X → A) (hα : Measurable α) (v : A → ℂ)
    (hcenter : ∫ z, v (α z) ∂μ = 0)
    (hH : Tendsto (fun n : ℕ => wordEntropy (η := μ) (fun m z => α ((T^[m]) z)) n / n)
      atTop (𝓝 0))
include hM hk hμ hT hmix hα hcenter hH in
lemma saturated_correlation_zero (i : I) (f : I → Arr I M.Y 0 → ℂ)
    (hf : ∀ j, Measurable (f j)) (hb : ∀ j y, ‖f j y‖ ≤ 1)
    (hi : ∀ y, f i y = v (α (M.x (zeroEquiv I M.Y y)))) :
    (∫ y, ∏ j, f j (plane 0 0 j y) ∂M.law 1) = 0 := by
  classical
  obtain ⟨Λ,hΛ,hL,hm,hind⟩ := raw_good_tuple_kernel M (by omega)
  let := hΛ
  obtain ⟨S,hSm,hSb,hSs,hS⟩ := exists_commonLocalLineGraph M hM hk Λ hL hm hind
  obtain ⟨E⟩ := separated_family_enumeration (M.ownKernel 0) S hSm (fun u q hq => (hSb u q hq).1) hSs
  obtain ⟨Eπ⟩ := exactCode_enumeration (M.ownKernel 0) Λ (tupleParameter M)
    (measurable_tupleParameter M) hk hm hind
  obtain ⟨Eσ⟩ := exactSquare_enumeration (M.ownKernel 0) Λ (tupleParameter M)
    (fun e a => plane 1 0 a e) (fun e s => plane 1 (Fin.last 1) s e)
    (measurable_tupleParameter M) (measurable_pi_lambda _ fun _ => measurable_plane _ _ _)
    (measurable_pi_lambda _ fun _ => measurable_plane _ _ _) hk hm hind
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨t,ht⟩ := exists_ne i
  exact raw_correlation_zero M Λ hM hk hL hm hind S hS E Eπ Eσ i t ht.symm
    hμ hT hmix α hα v hcenter hH i f hf hb hi
end ArrayObjects.Object.Rolled

end Rokhlin

end

end OAI


-- ==== Saturation.lean ====

namespace OAI

namespace Rokhlin

open MeasureTheory ProbabilityTheory
universe u

open MeasureTheory ProbabilityTheory Finset Function Filter Preorder
open scoped ENNReal

namespace SequentialLimit


section

variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
  [∀ n, StandardBorelSpace (X n)] [∀ n, Nonempty (X n)]
  (μ : ∀ n, Measure (X n)) [∀ n, IsProbabilityMeasure (μ n)]
  (θ : ∀ n, X (n + 1) → X n) (hθ : ∀ n, Measurable (θ n))

public noncomputable def step (n : ℕ) : Kernel (X n) (X (n + 1)) :=
  condDistrib id (θ n) (μ (n + 1))

public instance step_markov (n : ℕ) : IsMarkovKernel (step μ θ n) := by
  dsimp [step]
  infer_instance

public noncomputable def transition (n : ℕ) : Kernel (∀ i : Finset.Iic n, X i) (X (n + 1)) :=
  (step μ θ n).comap (fun x => x ⟨n, by simp⟩) (by fun_prop)

public instance transition_markov (n : ℕ) : IsMarkovKernel (transition μ θ n) := by
  dsimp [transition]
  infer_instance

public noncomputable def law : Measure (∀ n, X n) := Kernel.trajMeasure (μ 0) (transition μ θ)

public instance law_probability : IsProbabilityMeasure (law μ θ) := by
  dsimp [law]
  infer_instance

lemma hasCondDistrib_step (n : ℕ) :
    HasCondDistrib (fun x : ∀ n, X n => x (n + 1)) (fun x => x n)
      (step μ θ n) (law μ θ) := by
  have h : HasCondDistrib (fun x : ∀ n, X n => x (n + 1))
      (frestrictLe n) (transition μ θ n) (law μ θ) :=
    ⟨by fun_prop, Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm⟩
  exact h.comp_right

lemma map_zero : (law μ θ).map (fun x => x 0) = μ 0 := by
  have h : (law μ θ).map (fun x : ∀ n, X n => x 0) =
      ((law μ θ).map (frestrictLe 0)).map (fun x => x ⟨0, by simp⟩) :=
    (Measure.map_map (measurable_pi_apply (⟨0, by simp⟩ : Finset.Iic 0)) (measurable_frestrictLe 0)).symm
  refine h.trans ?_
  rw [law, Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe 0),
    Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  have hm : Measurable (⇑(MeasurableEquiv.piUnique (fun i : Finset.Iic 0 => X i)).symm) :=
    (MeasurableEquiv.piUnique (fun i : Finset.Iic 0 => X i)).symm.measurable
  erw [Measure.map_map (measurable_pi_apply (⟨0, by simp⟩ : Finset.Iic 0)) hm]
  change (μ 0).map id = μ 0
  exact Measure.map_id

variable (hp : ∀ n, (μ (n + 1)).map (θ n) = μ n)

include hθ hp

lemma map_eval (n : ℕ) : (law μ θ).map (fun x => x n) = μ n := by
  induction n with
  | zero => exact map_zero μ θ
  | succ n ih =>
    have h := congrArg Measure.snd (hasCondDistrib_step μ θ n).map_eq
    rw [Measure.snd_map_prodMk (by fun_prop), Measure.snd_compProd, ih] at h
    rw [← hp n, step, condDistrib_comp_map (hθ n).aemeasurable aemeasurable_id,
      Measure.map_id] at h
    exact h

lemma map_pair (n : ℕ) :
    (law μ θ).map (fun x => (x n, x (n + 1))) =
      (μ (n + 1)).map (fun x => (θ n x, x)) := by
  rw [(hasCondDistrib_step μ θ n).map_eq, map_eval μ θ hθ hp n,
    ← hp n, step, compProd_map_condDistrib aemeasurable_id]
  rfl

lemma ae_compatible (n : ℕ) : ∀ᵐ x ∂law μ θ, θ n (x (n + 1)) = x n := by
  have h : ∀ᵐ p ∂(law μ θ).map (fun x => (x n, x (n + 1))), θ n p.2 = p.1 := by
    rw [map_pair μ θ hθ hp n]
    exact (ae_map_iff (by fun_prop) (measurableSet_eq_fun ((hθ n).comp measurable_snd) measurable_fst)).mpr (Filter.Eventually.of_forall (by simp))
  exact (ae_map_iff (by fun_prop) (measurableSet_eq_fun ((hθ n).comp measurable_snd) measurable_fst)).mp h

lemma ae_all_compatible : ∀ᵐ x ∂law μ θ, ∀ n, θ n (x (n + 1)) = x n := by
  simpa only [ae_all_iff] using fun n => ae_compatible μ θ hθ hp n

theorem exists_law : ∃ ρ : Measure (∀ n, X n), IsProbabilityMeasure ρ ∧
    (∀ n, ρ.map (fun x => x n) = μ n) ∧
    (∀ᵐ x ∂ρ, ∀ n, θ n (x (n + 1)) = x n) :=
  ⟨law μ θ, inferInstance, map_eval μ θ hθ hp, ae_all_compatible μ θ hθ hp⟩

end
section


variable {X : ℕ → Type*}
    (θ : ∀ n, X (n + 1) → X n)

public def bond {n m : ℕ} (h : n ≤ m) : X m → X n :=
  Nat.leRecOn (C := fun j => X j → X n) h (fun {j} f => f ∘ θ j) id

@[simp] lemma bond_self (n : ℕ) : bond θ (le_refl n) = id := by
  exact Nat.leRecOn_self _

lemma bond_succ {n m : ℕ} (h : n ≤ m) :
    bond θ (h.trans (Nat.le_succ m)) = bond θ h ∘ θ m := by
  exact Nat.leRecOn_succ h _

variable [∀ n, MeasurableSpace (X n)]

lemma measurable_bond (hθ : ∀ n, Measurable (θ n)) {n m : ℕ} (h : n ≤ m) :
    Measurable (bond θ h) := by
  induction m, h using Nat.le_induction with
  | base => simp only [bond_self]; exact measurable_id
  | succ m h ih => rw [bond_succ]; exact ih.comp (hθ m)

omit [∀ n, MeasurableSpace (X n)] in
lemma bond_apply_of_compatible {x : ∀ n, X n}
    (hx : ∀ n, θ n (x (n + 1)) = x n) {n m : ℕ} (h : n ≤ m) :
    bond θ h (x m) = x n := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m h ih => rw [bond_succ]; simpa only [Function.comp_apply, hx m] using ih

lemma map_restrict_of_compatible (hθ : ∀ n, Measurable (θ n))
    {ρ : Measure (∀ n, X n)}
    (hc : ∀ᵐ x ∂ρ, ∀ n, θ n (x (n + 1)) = x n)
    (I : Finset ℕ) (m : ℕ) (hm : ∀ i ∈ I, i ≤ m) :
    ρ.map I.restrict = (ρ.map (fun x => x m)).map
      (fun x (i : I) => bond θ (hm i i.2) x) := by
  rw [Measure.map_map (measurable_pi_lambda _ (fun (i : I) =>
    measurable_bond θ hθ (hm i i.2))) (by fun_prop)]
  apply Measure.map_congr
  filter_upwards [hc] with x hx
  funext i
  exact (bond_apply_of_compatible θ hx (hm i i.2)).symm

theorem unique_of_compatible (hθ : ∀ n, Measurable (θ n))
    {ρ σ : Measure (∀ n, X n)} [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (hρ : ∀ᵐ x ∂ρ, ∀ n, θ n (x (n + 1)) = x n)
    (hσ : ∀ᵐ x ∂σ, ∀ n, θ n (x (n + 1)) = x n)
    (hmap : ∀ n, ρ.map (fun x => x n) = σ.map (fun x => x n)) : ρ = σ := by
  let P (I : Finset ℕ) := σ.map I.restrict
  have hP : ∀ I, IsFiniteMeasure (P I) := fun I => by
    dsimp [P]; infer_instance
  let := hP
  have hρP : IsProjectiveLimit ρ P := by
    intro I
    rw [map_restrict_of_compatible θ hθ hρ I (I.sup id)
      (fun i hi => Finset.le_sup (f := id) hi),
      hmap (I.sup id)]
    exact (map_restrict_of_compatible θ hθ hσ I (I.sup id)
      (fun i hi => Finset.le_sup (f := id) hi)).symm
  exact hρP.unique (fun _ => rfl)


end


variable {X Y : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    [∀ n, MeasurableSpace (Y n)] [∀ n, StandardBorelSpace (Y n)]
    {ρ : Measure (∀ n, X n)} {σ : Measure (∀ n, Y n)}
    [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    {θ : ∀ n, X (n + 1) → X n} {ψ : ∀ n, Y (n + 1) → Y n}
    (hψ : ∀ n, Measurable (ψ n))
    (f : ∀ n, X n → Y n) (hf : ∀ n, Measurable (f n))

include hψ hf

theorem map_coordinatewise
    (hρ : ∀ᵐ x ∂ρ, ∀ n, θ n (x (n + 1)) = x n)
    (hσ : ∀ᵐ y ∂σ, ∀ n, ψ n (y (n + 1)) = y n)
    (hc : ∀ n, ∀ᵐ x ∂ρ.map (fun x => x (n + 1)),
      ψ n (f (n + 1) x) = f n (θ n x))
    (hm : ∀ n, (ρ.map (fun x => x n)).map (f n) = σ.map (fun y => y n)) :
    ρ.map (fun x n => f n (x n)) = σ := by
  have hF : Measurable (fun (x : ∀ n, X n) n => f n (x n)) :=
    measurable_pi_lambda _ (fun n => (hf n).comp (measurable_pi_apply n))
  have hc' : ∀ᵐ x ∂ρ, ∀ n, ψ n (f (n + 1) (x (n + 1))) =
      f n (θ n (x (n + 1))) := by
    rw [ae_all_iff]
    intro n
    exact ae_of_ae_map (measurable_pi_apply (n + 1)).aemeasurable (hc n)
  refine unique_of_compatible ψ hψ ?_ hσ ?_
  · apply ae_map_iff hF.aemeasurable ?_ |>.mpr
    · filter_upwards [hρ, hc'] with x hx hcx n
      rw [hcx n, hx n]
    · simpa only [Set.ofPred_forall, Function.comp_def] using MeasurableSet.iInter (fun n =>
        measurableSet_eq_fun ((hψ n).comp (measurable_pi_apply (n + 1)))
          (measurable_pi_apply n))
  · intro n
    rw [Measure.map_map (measurable_pi_apply n) hF,
      ← hm n, Measure.map_map (hf n) (by fun_prop)]
    rfl


end SequentialLimit

namespace InverseSystems

section
open Rokhlin.SequentialLimit

variable {X : ℕ → Type*}

public abbrev Path (θ : ∀ n, X (n + 1) → X n) :=
  {x : ∀ n, X n // ∀ n, θ n (x (n + 1)) = x n}

public def eval (θ : ∀ n, X (n + 1) → X n) (n : ℕ) : Path θ → X n := fun x => x.val n

lemma measurable_eval {θ : ∀ n, X (n + 1) → X n}
    [∀ n, MeasurableSpace (X n)] (n : ℕ) : Measurable (eval θ n) :=
  (measurable_pi_apply n).comp measurable_subtype_coe

variable [∀ n, MeasurableSpace (X n)] [∀ n, StandardBorelSpace (X n)]
  (θ : ∀ n, X (n + 1) → X n) (hθ : ∀ n, Measurable (θ n))

include hθ in
lemma measurableSet_path : MeasurableSet {x : ∀ n, X n | ∀ n, θ n (x (n + 1)) = x n} := by
  simpa only [Set.ofPred_forall, Function.comp_def] using MeasurableSet.iInter (fun n =>
    measurableSet_eq_fun ((hθ n).comp (measurable_pi_apply (n + 1))) (measurable_pi_apply n))

include hθ in
lemma standardBorel_path : StandardBorelSpace (Path θ) :=
  (measurableSet_path θ hθ).standardBorel

variable [∀ n, Nonempty (X n)] (μ : ∀ n, Measure (X n)) [∀ n, IsProbabilityMeasure (μ n)]
  (hp : ∀ n, (μ (n + 1)).map (θ n) = μ n)

public noncomputable def law : Measure (Path θ) :=
  (SequentialLimit.law μ θ).comap Subtype.val

include hθ hp in
lemma law_probability : IsProbabilityMeasure (law θ μ) := by
  apply (MeasurableEmbedding.subtype_coe (measurableSet_path θ hθ)).isProbabilityMeasure_comap
  filter_upwards [ae_all_compatible μ θ hθ hp] with x hx
  exact ⟨⟨x, hx⟩, rfl⟩

include hθ hp in
lemma map_val_law : (law θ μ).map Subtype.val = SequentialLimit.law μ θ := by
  exact (map_comap_subtype_coe (measurableSet_path θ hθ)
    (SequentialLimit.law μ θ)).trans
    (Measure.restrict_eq_self_of_ae_mem (ae_all_compatible μ θ hθ hp))

include hθ hp in
lemma map_eval_law (n : ℕ) : (law θ μ).map (eval θ n) = μ n := by
  change (law θ μ).map ((fun x : ∀ n, X n => x n) ∘ Subtype.val) = _
  rw [← Measure.map_map (measurable_pi_apply n) measurable_subtype_coe,
    map_val_law θ hθ μ hp, map_eval μ θ hθ hp]

include hθ hp in
lemma nonempty_path : Nonempty (Path θ) := by
  let := law_probability θ hθ μ hp
  exact nonempty_of_isProbabilityMeasure (law θ μ)

omit [∀ n, Nonempty (X n)] in
include hθ in
lemma unique {ρ σ : Measure (Path θ)} [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (hmap : ∀ n, ρ.map (eval θ n) = σ.map (eval θ n)) : ρ = σ := by
  apply (MeasurableEmbedding.subtype_coe (measurableSet_path θ hθ)).map_injective
  apply unique_of_compatible θ hθ
  · exact (ae_map_iff measurable_subtype_coe.aemeasurable
      (measurableSet_path θ hθ)).mpr (Filter.Eventually.of_forall Subtype.property)
  · exact (ae_map_iff measurable_subtype_coe.aemeasurable
      (measurableSet_path θ hθ)).mpr (Filter.Eventually.of_forall Subtype.property)
  · intro n
    rw [Measure.map_map (measurable_pi_apply n) measurable_subtype_coe,
      Measure.map_map (measurable_pi_apply n) measurable_subtype_coe]
    exact hmap n

section Map
variable {Y : ℕ → Type*} [∀ n, MeasurableSpace (Y n)] [∀ n, StandardBorelSpace (Y n)]
    {ψ : ∀ n, Y (n + 1) → Y n}
    (f : ∀ n, X n → Y n)
    (hc : ∀ n x, ψ n (f (n + 1) x) = f n (θ n x))

public def map : Path θ → Path ψ := fun x =>
  ⟨fun n => f n (x.val n), fun n => by rw [hc, x.property]⟩

omit [∀ n, StandardBorelSpace (X n)] [∀ n, Nonempty (X n)]
  [∀ n, StandardBorelSpace (Y n)] in
lemma measurable_map (hf : ∀ n, Measurable (f n)) : Measurable (map θ f hc) :=
  (measurable_pi_lambda _ (fun n => (hf n).comp (measurable_eval n))).subtype_mk

omit [∀ n, StandardBorelSpace (X n)] [∀ n, Nonempty (X n)]
  [∀ n, StandardBorelSpace (Y n)] [∀ n, MeasurableSpace (X n)]
  [∀ n, MeasurableSpace (Y n)] in
lemma eval_map (n : ℕ) : eval ψ n ∘ map θ f hc = f n ∘ eval θ n := rfl

variable [∀ n, Nonempty (Y n)] (ν : ∀ n, Measure (Y n)) [∀ n, IsProbabilityMeasure (ν n)]
    (hψ : ∀ n, Measurable (ψ n)) (hpψ : ∀ n, (ν (n + 1)).map (ψ n) = ν n)

include hθ hp hψ hpψ in
lemma map_law (hf : ∀ n, Measurable (f n)) (hm : ∀ n, (μ n).map (f n) = ν n) :
    (law θ μ).map (map θ f hc) = law ψ ν := by
  let := law_probability θ hθ μ hp
  let := law_probability ψ hψ ν hpψ
  apply unique ψ hψ
  intro n
  rw [Measure.map_map (measurable_eval n) (measurable_map θ f hc hf), eval_map,
    ← Measure.map_map (hf n) (measurable_eval n),
    map_eval_law θ hθ μ hp, hm, map_eval_law ψ hψ ν hpψ]

end Map

variable (T : ∀ n, X n ≃ᵐ X n)
    (hc : ∀ n x, θ n (T (n + 1) x) = T n (θ n x))

public def time : Path θ ≃ᵐ Path θ where
  toFun := map θ (fun n => T n) hc
  invFun := map θ (fun n => (T n).symm) (fun n x => by
    apply (T n).injective
    rw [← hc, (T (n + 1)).apply_symm_apply, (T n).apply_symm_apply])
  left_inv x := Subtype.ext (by funext n; exact (T n).symm_apply_apply _)
  right_inv x := Subtype.ext (by funext n; exact (T n).apply_symm_apply _)
  measurable_toFun := (measurable_pi_lambda _ (fun n =>
    (T n).measurable.comp (measurable_eval n))).subtype_mk
  measurable_invFun := (measurable_pi_lambda _ (fun n =>
    (T n).symm.measurable.comp (measurable_eval n))).subtype_mk

include hθ hp in
lemma time_preserving (hT : ∀ n, MeasurePreserving (T n) (μ n) (μ n)) :
    MeasurePreserving (time θ T hc) (law θ μ) (law θ μ) :=
  ⟨(time θ T hc).measurable, map_law θ hθ μ hp _ hc μ hθ hp
    (fun n => (T n).measurable) (fun n => (hT n).map_eq)⟩

end


variable {X : ℕ → Type*} {J : Type*} [∀ n, MeasurableSpace (X n)]
  (θ : ∀ n, X (n + 1) → X n)

public def arrayBond (n : ℕ) : (J → X (n + 1)) → (J → X n) := fun y j => θ n (y j)

public def transpose : Path (X := fun n => J → X n) (arrayBond θ) ≃ᵐ (J → Path θ) where
  toFun y j := ⟨fun n => y.val n j, fun n => congrFun (y.property n) j⟩
  invFun y := ⟨fun n j => (y j).val n, fun n => funext (fun j => (y j).property n)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_lambda _ (fun _ =>
    (measurable_pi_lambda _ (fun n => (measurable_pi_apply _).comp
      (measurable_eval n))).subtype_mk)
  measurable_invFun := (measurable_pi_lambda _ (fun n => measurable_pi_lambda _
    (fun j => (measurable_eval n).comp (measurable_pi_apply j)))).subtype_mk

lemma transpose_eval (n : ℕ) :
    (fun (y : J → Path θ) j => eval θ n (y j)) ∘ transpose (J := J) θ =
      eval (X := fun n => J → X n) (arrayBond θ) n := rfl

variable [Countable J] [∀ n, StandardBorelSpace (X n)]
  (hθ : ∀ n, Measurable (θ n))

include hθ in
lemma array_unique {ρ σ : Measure (J → Path θ)} [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (hm : ∀ n, ρ.map (fun y j => eval θ n (y j)) =
      σ.map (fun y j => eval θ n (y j))) : ρ = σ := by
  apply (transpose (J := J) θ).symm.measurableEmbedding.map_injective
  apply unique (X := fun n => J → X n) (arrayBond θ) (fun n => measurable_pi_lambda _ (fun _ =>
    (hθ n).comp (measurable_pi_apply _)))
  intro n
  rw [Measure.map_map (measurable_eval n) (transpose θ).symm.measurable,
    Measure.map_map (measurable_eval n) (transpose θ).symm.measurable]
  exact hm n

variable [∀ n, Nonempty (X n)] (ρ : ∀ n, Measure (J → X n))
  [∀ n, IsProbabilityMeasure (ρ n)]
  (hp : ∀ n, (ρ (n + 1)).map (fun y j => θ n (y j)) = ρ n)

public noncomputable def arrayLaw : Measure (J → Path θ) :=
  (law (X := fun n => J → X n) (arrayBond θ) ρ).map (transpose θ)

include hθ hp in
lemma arrayLaw_probability : IsProbabilityMeasure (arrayLaw θ ρ) := by
  let := law_probability (X := fun n => J → X n) (arrayBond θ)
    (fun n => measurable_pi_lambda _ (fun _ => (hθ n).comp (measurable_pi_apply _))) ρ hp
  exact (fun mapMeasurable => (Measure.isProbabilityMeasure_map_iff mapMeasurable).mpr inferInstance) (transpose θ).measurable.aemeasurable

include hθ hp in
lemma arrayLaw_map_eval (n : ℕ) :
    (arrayLaw θ ρ).map (fun y j => eval θ n (y j)) = ρ n := by
  have hm : Measurable (fun (y : J → Path θ) j => eval θ n (y j)) :=
    measurable_pi_lambda _ (fun j =>
      (measurable_eval n).comp (measurable_pi_apply j))
  rw [arrayLaw, Measure.map_map hm (transpose θ).measurable]
  change (law (X := fun s => J → X s) (arrayBond θ) ρ).map
    (eval (X := fun s => J → X s) (arrayBond θ) n) = ρ n
  exact map_eval_law (X := fun n => J → X n) (arrayBond θ) (fun n => measurable_pi_lambda _ (fun _ =>
    (hθ n).comp (measurable_pi_apply _))) ρ hp n

variable {K : Type*} [Countable K]

omit [∀ n, Nonempty (X n)] in
include hθ in
lemma array_pi_unique {ρ σ : Measure (K → J → Path θ)}
    [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (hm : ∀ n, ρ.map (fun y k j => eval θ n (y k j)) =
      σ.map (fun y k j => eval θ n (y k j))) : ρ = σ := by
  let e := (MeasurableEquiv.curry K J (Path θ)).symm
  apply e.measurableEmbedding.map_injective
  apply array_unique θ hθ
  intro n
  have hn := congrArg (Measure.map (MeasurableEquiv.curry K J (X n)).symm) (hm n)
  have hd : Measurable (fun (y : K → J → Path θ) k j => eval θ n (y k j)) :=
    measurable_pi_lambda _ (fun k => measurable_pi_lambda _ (fun j =>
      (measurable_eval n).comp ((measurable_pi_apply j).comp (measurable_pi_apply k))))
  have hf : Measurable (fun (y : K × J → Path θ) j => eval θ n (y j)) :=
    measurable_pi_lambda _ (fun j =>
      (measurable_eval n).comp (measurable_pi_apply j))
  rw [Measure.map_map (MeasurableEquiv.curry K J (X n)).symm.measurable hd,
    Measure.map_map (MeasurableEquiv.curry K J (X n)).symm.measurable hd] at hn
  rw [Measure.map_map hf e.measurable, Measure.map_map hf e.measurable]
  exact hn


end InverseSystems

namespace ArrayObjects.Object
open Rokhlin.InverseSystems
variable {I : Type u} [Fintype I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
  {base : InitialLaws I X T}

public structure Tower (base : InitialLaws I X T) where
  stage : ℕ → Object I base
  step : ∀ n, Extension (stage n) (stage (n + 1))

namespace Tower
variable (D : Tower base)

public abbrev yBond (s : ℕ) : (D.stage (s + 1)).Y → (D.stage s).Y := (D.step s).state
public abbrev uBond (s : ℕ) : (D.stage (s + 1)).U → (D.stage s).U := (D.step s).parameter

lemma measurable_yBond (s : ℕ) : Measurable (D.yBond s) := (D.step s).measurable_state
lemma measurable_uBond (s : ℕ) : Measurable (D.uBond s) := (D.step s).measurable_parameter

public noncomputable abbrev stateSpace : StandardSpace where
  α := Path (X := fun s => (D.stage s).Y) D.yBond
  measurableSpace := inferInstance
  standardBorel := standardBorel_path (X := fun s => (D.stage s).Y) D.yBond D.measurable_yBond
  nonempty := nonempty_path (X := fun s => (D.stage s).Y) D.yBond D.measurable_yBond
    (fun s => (D.stage s).localLaw) (fun s => (D.step s).localLaw_map)

public noncomputable abbrev parameterSpace : StandardSpace where
  α := Path (X := fun s => (D.stage s).U) D.uBond
  measurableSpace := inferInstance
  standardBorel := standardBorel_path (X := fun s => (D.stage s).U) D.uBond D.measurable_uBond
  nonempty := nonempty_path (X := fun s => (D.stage s).U) D.uBond D.measurable_uBond
    (fun s => (D.stage s).parameter) (fun s => (D.step s).parameter_map)

public def timeState : D.stateSpace ≃ᵐ D.stateSpace :=
  InverseSystems.time (X := fun s => (D.stage s).Y) D.yBond (fun s => (D.stage s).timeY)
    (fun s x => congrFun (D.step s).time_state x)

public def timeParameter : D.parameterSpace ≃ᵐ D.parameterSpace :=
  InverseSystems.time (X := fun s => (D.stage s).U) D.uBond (fun s => (D.stage s).timeU)
    (fun s x => congrFun (D.step s).time_parameter x)

public abbrev proj (s : ℕ) : D.stateSpace → (D.stage s).Y := InverseSystems.eval (X := fun s => (D.stage s).Y) D.yBond s
public abbrev pproj (s : ℕ) : D.parameterSpace → (D.stage s).U := InverseSystems.eval (X := fun s => (D.stage s).U) D.uBond s

lemma measurable_proj (s : ℕ) : Measurable (D.proj s) := InverseSystems.measurable_eval s
lemma measurable_pproj (s : ℕ) : Measurable (D.pproj s) := InverseSystems.measurable_eval s

public def x : D.stateSpace → X := (D.stage 0).x ∘ D.proj 0

public def par : D.stateSpace → D.parameterSpace :=
  InverseSystems.map (X := fun s => (D.stage s).Y)
    (Y := fun s => (D.stage s).U) D.yBond (ψ := D.uBond) (fun s => (D.stage s).par)
    (fun s y => (congrFun (D.step s).state_par y).symm)

lemma measurable_x : Measurable D.x :=
  (D.stage 0).measurable_x.comp (D.measurable_proj 0)

lemma measurable_par : Measurable D.par :=
  InverseSystems.measurable_map (X := fun s => (D.stage s).Y)
    (Y := fun s => (D.stage s).U) (ψ := D.uBond) D.yBond _ _ (fun s => (D.stage s).measurable_par)

lemma time_x : D.x ∘ D.timeState = T ∘ D.x := by
  funext y
  exact congrFun (D.stage 0).time_x (D.proj 0 y)

lemma time_par : D.par ∘ D.timeState = D.timeParameter ∘ D.par := by
  funext y
  apply Subtype.ext
  funext s
  exact congrFun (D.stage s).time_par (D.proj s y)

lemma x_stage (s : ℕ) : (D.stage s).x ∘ D.proj s = D.x := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [← ih]
    funext y
    change (D.stage (s + 1)).x (y.val (s + 1)) = (D.stage s).x (y.val s)
    rw [← y.property s]
    exact (congrFun (D.step s).state_x (y.val (s + 1))).symm

lemma par_stage (s : ℕ) : (D.stage s).par ∘ D.proj s = D.pproj s ∘ D.par := rfl

lemma array_coherent (n s : ℕ) :
    ((D.stage (s + 1)).law n).map (fun y v => D.yBond s (y v)) = (D.stage s).law n :=
  (D.step s).laws n

public noncomputable def arrayLaw (n : ℕ) : Measure (Arr I D.stateSpace n) :=
  InverseSystems.arrayLaw (X := fun s => (D.stage s).Y) D.yBond (fun s => (D.stage s).law n)

public instance arrayLaw_probability (n : ℕ) : IsProbabilityMeasure (D.arrayLaw n) :=
  InverseSystems.arrayLaw_probability (X := fun s => (D.stage s).Y) D.yBond D.measurable_yBond
    (fun s => (D.stage s).law n) (D.array_coherent n)

lemma array_marginal (n s : ℕ) : (D.arrayLaw n).map (amap (D.proj s) n) =
    (D.stage s).law n :=
  InverseSystems.arrayLaw_map_eval (X := fun s => (D.stage s).Y) D.yBond D.measurable_yBond
    (fun s => (D.stage s).law n) (D.array_coherent n) s

lemma array_over_base (n : ℕ) : (D.arrayLaw n).map (amap D.x n) = base.law n := by
  rw [← (D.stage 0).over_base n, ← D.array_marginal n 0,
    Measure.map_map (measurable_amap (D.stage 0).measurable_x n)
      (measurable_amap (D.measurable_proj 0) n)]
  rfl

lemma array_invariant (n : ℕ) :
    MeasurePreserving (amap D.timeState n) (D.arrayLaw n) (D.arrayLaw n) := by
  refine ⟨measurable_amap D.timeState.measurable n, ?_⟩
  apply InverseSystems.array_unique (X := fun s => (D.stage s).Y) D.yBond D.measurable_yBond
  intro s
  change ((D.arrayLaw n).map (amap D.timeState n)).map (amap (D.proj s) n) =
    (D.arrayLaw n).map (amap (D.proj s) n)
  rw [Measure.map_map (measurable_amap (D.measurable_proj s) n)
    (measurable_amap D.timeState.measurable n)]
  change (D.arrayLaw n).map (amap (D.stage s).timeY n ∘ amap (D.proj s) n) = _
  rw [← Measure.map_map (measurable_amap (D.stage s).timeY.measurable n)
    (measurable_amap (D.measurable_proj s) n), D.array_marginal,
    (D.stage s).invariant n |>.map_eq]

lemma array_consistent (n : ℕ) (a : Fin (n + 1)) (i : I) :
    (D.arrayLaw (n + 1)).map (plane n a i) = D.arrayLaw n := by
  apply InverseSystems.array_unique (X := fun s => (D.stage s).Y) D.yBond D.measurable_yBond
  intro s
  change ((D.arrayLaw (n + 1)).map (plane n a i)).map (amap (D.proj s) n) =
    (D.arrayLaw n).map (amap (D.proj s) n)
  rw [Measure.map_map (measurable_amap (D.measurable_proj s) n) (measurable_plane n a i)]
  change (D.arrayLaw (n + 1)).map (plane n a i ∘ amap (D.proj s) (n + 1)) = _
  rw [← Measure.map_map (measurable_plane n a i)
    (measurable_amap (D.measurable_proj s) (n + 1)), D.array_marginal,
    (D.stage s).consistent, D.array_marginal]

lemma array_proper (n : ℕ) (J : Finset I) (hJ : J ≠ Finset.univ) :
    (D.arrayLaw (n + 1)).map (planes n J) = Measure.pi (fun _ : J => D.arrayLaw n) := by
  apply InverseSystems.array_pi_unique (X := fun s => (D.stage s).Y)
    D.yBond D.measurable_yBond
  intro s
  change ((D.arrayLaw (n + 1)).map (planes n J)).map
    (fun y j => amap (D.proj s) n (y j)) = _
  have hm : Measurable (fun (y : J → Arr I D.stateSpace n) j =>
      amap (D.proj s) n (y j)) := measurable_pi_lambda _ (fun j =>
    (measurable_amap (D.measurable_proj s) n).comp (measurable_pi_apply j))
  rw [Measure.map_map hm (measurable_planes n J)]
  change (D.arrayLaw (n + 1)).map (planes n J ∘ amap (D.proj s) (n + 1)) = _
  rw [← Measure.map_map (measurable_planes n J)
    (measurable_amap (D.measurable_proj s) (n + 1)), D.array_marginal,
    (D.stage s).proper n J hJ]
  change Measure.pi (fun _ : J => (D.stage s).law n) =
    (Measure.pi (fun _ : J => D.arrayLaw n)).map (fun y j => amap (D.proj s) n (y j))
  rw [Measure.pi_map_pi (fun _ => (measurable_amap (D.measurable_proj s) n).aemeasurable)]
  simp only [D.array_marginal]

public noncomputable def localLaw : Measure D.stateSpace :=
  (D.arrayLaw 0).map (zeroEquiv I D.stateSpace)

public instance localLaw_probability : IsProbabilityMeasure D.localLaw :=
  (fun mapMeasurable => (Measure.isProbabilityMeasure_map_iff mapMeasurable).mpr inferInstance) (zeroEquiv I D.stateSpace).measurable.aemeasurable

lemma localLaw_marginal (s : ℕ) : D.localLaw.map (D.proj s) = (D.stage s).localLaw := by
  rw [localLaw, Measure.map_map (D.measurable_proj s) (zeroEquiv I D.stateSpace).measurable]
  change (D.arrayLaw 0).map (zeroEquiv I (D.stage s).Y ∘ amap (D.proj s) 0) = _
  rw [← Measure.map_map (zeroEquiv I (D.stage s).Y).measurable
    (measurable_amap (D.measurable_proj s) 0), D.array_marginal]
  rfl

lemma local_indep_stage (s : ℕ) : IndepFun D.x (D.pproj s ∘ D.par) D.localLaw := by
  have h : IndepFun ((D.stage s).x ∘ D.proj s)
      ((D.stage s).par ∘ D.proj s) D.localLaw := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A B hA hB
    have he := (D.stage s).local_independent.measure_inter_preimage_eq_mul A B hA hB
    change (D.stage s).localLaw _ = (D.stage s).localLaw _ * (D.stage s).localLaw _ at he
    rw [← D.localLaw_marginal s,
      Measure.map_apply (D.measurable_proj s)
        (((D.stage s).measurable_x hA).inter ((D.stage s).measurable_par hB)),
      Measure.map_apply (D.measurable_proj s) ((D.stage s).measurable_x hA),
      Measure.map_apply (D.measurable_proj s) ((D.stage s).measurable_par hB)] at he
    exact he
  rwa [D.x_stage s, D.par_stage s] at h

lemma parameter_comap :
    MeasurableSpace.comap D.par (inferInstance : MeasurableSpace D.parameterSpace) =
      ⨆ s, MeasurableSpace.comap (D.pproj s ∘ D.par)
        (inferInstance : MeasurableSpace (D.stage s).U) := by
  change MeasurableSpace.comap D.par
    (MeasurableSpace.comap Subtype.val MeasurableSpace.pi) = _
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp]
  rfl

lemma parameter_comap_mono : Monotone (fun s =>
    MeasurableSpace.comap (D.pproj s ∘ D.par)
      (inferInstance : MeasurableSpace (D.stage s).U)) := by
  apply monotone_nat_of_le_succ
  intro s
  have he : D.pproj s ∘ D.par = D.uBond s ∘ (D.pproj (s + 1) ∘ D.par) := by
    funext y
    exact ((D.par y).property s).symm
  rw [he, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (D.measurable_uBond s).comap_le

lemma local_independent : IndepFun D.x D.par D.localLaw := by
  rw [IndepFun_iff_Indep]
  apply Indep.symm
  rw [D.parameter_comap]
  apply indep_iSup_of_monotone
  · intro s
    exact (D.local_indep_stage s).symm
  · intro s
    exact ((D.measurable_pproj s).comp D.measurable_par).comap_le
  · exact D.measurable_x.comap_le
  · exact D.parameter_comap_mono

end Tower
end ArrayObjects.Object

open MeasureTheory Filter
open scoped BigOperators Topology

namespace ConditionalLimits

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
    (𝒢 : ι → Filtration ℕ ‹MeasurableSpace Ω›)
    (f : ι → Ω → ℝ)

theorem product_identity
    (h : ∀ᶠ n in atTop,
      μ[(fun x => ∏ i, f i x) | ℱ n] =ᵐ[μ]
        (fun x => ∏ i, μ[f i | 𝒢 i n] x)) :
    μ[(fun x => ∏ i, f i x) | ⨆ n, ℱ n] =ᵐ[μ]
      (fun x => ∏ i, μ[f i | ⨆ n, 𝒢 i n] x) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have he : ∀ᵐ x ∂μ, ∀ n, N ≤ n →
      μ[(fun x => ∏ i, f i x) | ℱ n] x = ∏ i, μ[f i | 𝒢 i n] x := by
    rw [ae_all_iff]
    intro n
    by_cases hn : N ≤ n
    · exact (hN n hn).mono (fun _ hx _ => hx)
    · exact Filter.Eventually.of_forall (by simp [hn])
  have hG : ∀ᵐ x ∂μ, ∀ i, Tendsto (fun n => μ[f i | 𝒢 i n] x) atTop
      (𝓝 (μ[f i | ⨆ n, 𝒢 i n] x)) := by
    rw [ae_all_iff]
    exact fun i => tendsto_ae_condExp (ℱ := 𝒢 i) (f i)
  filter_upwards [tendsto_ae_condExp (ℱ := ℱ) (fun x => ∏ i, f i x), hG, he]
    with x hF hG hx
  apply tendsto_nhds_unique hF
  exact (tendsto_finsetProd _ (fun i _ => hG i)).congr'
    (eventually_atTop.mpr ⟨N, fun n hn => (hx n hn).symm⟩)

end ConditionalLimits

namespace ConditionalProducts
open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {U Ω ι : Type*} {Y : ι → Type*}
  [MeasurableSpace U] [MeasurableSpace Ω] [Fintype ι]
  [∀ i, MeasurableSpace (Y i)] [∀ i, StandardBorelSpace (Y i)]

lemma kernel_ae_eq_of_boxes (ν : Measure U) [IsFiniteMeasure ν]
    (κ η : Kernel U (∀ i, Y i)) [IsFiniteKernel κ] [IsFiniteKernel η]
    (h : ∀ s : ∀ i, Set (Y i), (∀ i, MeasurableSet (s i)) →
      (fun p => κ p (Set.pi Set.univ s)) =ᵐ[ν] (fun p => η p (Set.pi Set.univ s))) :
    κ =ᵐ[ν] η := by
  apply Kernel.ae_eq_of_compProd_eq
  let D : Set (Set (∀ i, Y i)) :=
    Set.pi Set.univ '' Set.pi Set.univ (fun i => {s : Set (Y i) | MeasurableSet s})
  let C : Set (Set (U × (∀ i, Y i))) :=
    Set.image2 (· ×ˢ ·) {s : Set U | MeasurableSet s} D
  have hgen : MeasurableSpace.generateFrom C = (inferInstance : MeasurableSpace (U × (∀ i, Y i))) :=
    generateFrom_eq_prod MeasurableSpace.generateFrom_measurableSet generateFrom_pi
      isCountablySpanning_measurableSet
      (IsCountablySpanning.pi (fun _ => isCountablySpanning_measurableSet))
  refine Measure.ext_of_generateFrom_of_iUnion C (fun _ => Set.univ) hgen.symm
    (MeasurableSpace.isPiSystem_measurableSet.prod isPiSystem_pi) (by
      exact Set.iUnion_const (s := Set.univ)) ?_
    (fun _ => measure_ne_top _ _) ?_
  · intro _
    refine ⟨Set.univ, MeasurableSet.univ, Set.univ, ?_, by simp⟩
    exact ⟨fun _ => Set.univ, fun _ _ => MeasurableSet.univ, by simp⟩
  · rintro _ ⟨A, hA, _, ⟨s, hs, rfl⟩, rfl⟩
    have hS : MeasurableSet (Set.pi Set.univ s) := MeasurableSet.univ_pi
      (fun i => hs i (Set.mem_univ i))
    rw [Measure.compProd_apply_prod hA hS, Measure.compProd_apply_prod hA hS]
    exact lintegral_congr_ae ((h s (fun i => hs i (Set.mem_univ i))).filter_mono
      ae_restrict_le)

variable [∀ i, Nonempty (Y i)]

lemma condDistrib_product_of_indicator
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Ω → U) (O : Ω → ∀ i, Y i) (hE : Measurable E) (hO : Measurable O)
    (κ : ∀ i, Kernel U (Y i)) [∀ i, IsMarkovKernel (κ i)]
    (h : ∀ s : ∀ i, Set (Y i), (∀ i, MeasurableSet (s i)) →
      μ⟦O ⁻¹' Set.pi Set.univ s | MeasurableSpace.comap E inferInstance⟧ =ᵐ[μ]
        (fun ω => ∏ i, (κ i (E ω)).real (s i))) :
    condDistrib O E μ =ᵐ[μ.map E] FiniteKernel.pi κ := by
  apply kernel_ae_eq_of_boxes
  intro s hs
  have hS : MeasurableSet (Set.pi Set.univ s) := MeasurableSet.univ_pi hs
  have he := (condDistrib_ae_eq_condExp (μ := μ) hE hO hS).trans (h s hs)
  apply (ae_map_iff hE.aemeasurable ?_).mpr
  · filter_upwards [he] with ω hω
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    simpa only [Measure.real, FiniteKernel.pi_apply, Measure.pi_pi, ENNReal.toReal_prod]
      using hω
  · exact measurableSet_eq_fun ((condDistrib O E μ).measurable_coe hS)
      ((FiniteKernel.pi κ).measurable_coe hS)

end ConditionalProducts

open MeasureTheory ProbabilityTheory
namespace ConditionalPullback
variable {Ω Z U B : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
  [MeasurableSpace U] [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]

lemma indicator (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Ω → Z) (p : Z → U) (o : Z → B)
    (hf : Measurable f) (hp : Measurable p) (ho : Measurable o)
    (S : Set B) (hS : MeasurableSet S) :
    μ⟦(o ∘ f) ⁻¹' S | MeasurableSpace.comap (p ∘ f) inferInstance⟧ =ᵐ[μ]
      ((μ.map f)⟦o ⁻¹' S | MeasurableSpace.comap p inferInstance⟧ ∘ f) := by
  have hk := condDistrib_map (ν := μ) hp.aemeasurable ho.aemeasurable hf.aemeasurable
  have hk' := ae_of_ae_map (hp.comp hf).aemeasurable hk
  have hc := condDistrib_ae_eq_condExp (μ := μ) (hp.comp hf) (ho.comp hf) hS
  have hc' := ae_of_ae_map hf.aemeasurable
    (condDistrib_ae_eq_condExp (μ := μ.map f) hp ho hS)
  filter_upwards [hk', hc, hc'] with ω hω h1 h2
  exact h1.symm.trans ((congrArg (fun ν : Measure B => ν.real S) hω).symm.trans h2)

end ConditionalPullback

namespace ArrayObjects.Object
open MeasureTheory ProbabilityTheory
open scoped BigOperators
variable {I : Type u} [Fintype I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
  {base : InitialLaws I X T}

lemma indicator_product (M : Object I base) (n : ℕ) (J : Finset I)
    (hJ : J ≠ Finset.univ) (S : J → Set (Arr I M.Y n))
    (hS : ∀ j, MeasurableSet (S j)) :
    (M.law (n + 1))⟦planes n J ⁻¹' Set.pi Set.univ S |
      MeasurableSpace.comap (amap M.par (n + 1)) inferInstance⟧ =ᵐ[M.law (n + 1)]
    (fun y => ∏ j : J, ((M.law (n + 1))⟦plane n (Fin.last n) (j : I) ⁻¹' S j |
      MeasurableSpace.comap (amap M.par n ∘ plane n (Fin.last n) (j : I)) inferInstance⟧) y) := by
  have hk := ae_of_ae_map (measurable_amap M.measurable_par (n + 1)).aemeasurable
    (M.conditional n J hJ)
  have hc := condDistrib_ae_eq_condExp (μ := M.law (n + 1))
    (measurable_amap M.measurable_par (n + 1)) (measurable_planes n J)
    (MeasurableSet.univ_pi hS)
  have hj : ∀ j : J,
      (fun y => (condDistrib (id : Arr I M.Y n → Arr I M.Y n)
        (amap M.par n) (M.law n) (amap M.par n (plane n (Fin.last n) (j : I) y))).real (S j))
        =ᵐ[M.law (n + 1)]
      (M.law (n + 1))⟦plane n (Fin.last n) (j : I) ⁻¹' S j |
        MeasurableSpace.comap (amap M.par n ∘ plane n (Fin.last n) (j : I)) inferInstance⟧ := by
    intro j
    have hlocal := condDistrib_ae_eq_condExp (μ := M.law n)
      (measurable_amap M.measurable_par n) measurable_id (hS j)
    have hpull := Rokhlin.ConditionalPullback.indicator (M.law (n + 1))
      (plane n (Fin.last n) (j : I)) (amap M.par n) id (measurable_plane _ _ _)
      (measurable_amap M.measurable_par n) measurable_id (S j) (hS j)
    rw [M.consistent] at hpull
    have hpres : MeasurePreserving (plane n (Fin.last n) (j : I))
        (M.law (n + 1)) (M.law n) := ⟨measurable_plane _ _ _, M.consistent _ _ _⟩
    exact (hpres.quasiMeasurePreserving.ae_eq_comp hlocal).trans hpull.symm
  have hall := ae_all_iff.mpr hj
  filter_upwards [hk, hc, hall] with y hk hc hj
  rw [← hc, hk]
  simp only [Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro j _
  exact hj j

end ArrayObjects.Object

namespace InverseSystems
variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
  (θ : ∀ n, X (n + 1) → X n)
  {Ω J : Type*} (F : Ω → J → Path θ)

lemma comap_array_path :
    MeasurableSpace.comap F (inferInstance : MeasurableSpace (J → Path θ)) =
      ⨆ s, MeasurableSpace.comap (fun ω j => eval θ s (F ω j))
        (inferInstance : MeasurableSpace (J → X s)) := by
  change MeasurableSpace.comap F
    (⨆ j, MeasurableSpace.comap (Function.eval j)
      (MeasurableSpace.comap Subtype.val MeasurableSpace.pi)) = _
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  rw [iSup_comm]
  rfl

lemma comap_array_path_mono (hθ : ∀ n, Measurable (θ n)) :
    Monotone (fun s => MeasurableSpace.comap (fun ω j => eval θ s (F ω j))
      (inferInstance : MeasurableSpace (J → X s))) := by
  apply monotone_nat_of_le_succ
  intro s
  have he : (fun ω j => eval θ s (F ω j)) =
      (fun y j => θ s (y j)) ∘ (fun ω j => eval θ (s + 1) (F ω j)) := by
    funext ω j
    exact ((F ω j).property s).symm
  rw [he, ← MeasurableSpace.comap_comp]
  apply MeasurableSpace.comap_mono
  exact (measurable_pi_lambda _ (fun j => (hθ s).comp (measurable_pi_apply j))).comap_le
end InverseSystems

namespace ArrayObjects.Object.Tower

section
open MeasureTheory ProbabilityTheory Rokhlin.InverseSystems Filter
open scoped BigOperators Topology
variable {I : Type u} [Fintype I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
  {base : InitialLaws I X T} (D : Tower base)

lemma stage_indicator_product (n : ℕ) (J : Finset I) (hJ : J ≠ Finset.univ)
    (t : ℕ) (S : J → Set (Arr I (D.stage t).Y n))
    (hS : ∀ j, MeasurableSet (S j)) :
    (D.arrayLaw (n + 1))⟦(planes n J ∘ amap (D.proj t) (n + 1)) ⁻¹' Set.pi Set.univ S |
      MeasurableSpace.comap (amap (D.stage t).par (n + 1) ∘ amap (D.proj t) (n + 1))
        inferInstance⟧ =ᵐ[D.arrayLaw (n + 1)]
    (fun y => ∏ j : J, ((D.arrayLaw (n + 1))⟦
      (plane n (Fin.last n) (j : I) ∘ amap (D.proj t) (n + 1)) ⁻¹' S j |
      MeasurableSpace.comap (amap (D.stage t).par n ∘ plane n (Fin.last n) (j : I) ∘
        amap (D.proj t) (n + 1)) inferInstance⟧) y) := by
  have hp : MeasurePreserving (amap (D.proj t) (n + 1))
      (D.arrayLaw (n + 1)) ((D.stage t).law (n + 1)) :=
    ⟨measurable_amap (D.measurable_proj t) _, D.array_marginal _ _⟩
  have hs := hp.quasiMeasurePreserving.ae_eq_comp ((D.stage t).indicator_product n J hJ S hS)
  have hh := Rokhlin.ConditionalPullback.indicator (D.arrayLaw (n + 1))
    (amap (D.proj t) (n + 1)) (amap (D.stage t).par (n + 1)) (planes n J)
    (measurable_amap (D.measurable_proj t) _) (measurable_amap (D.stage t).measurable_par _)
    (measurable_planes n J) (Set.pi Set.univ S) (MeasurableSet.univ_pi hS)
  rw [D.array_marginal] at hh
  have hl := fun j : J => Rokhlin.ConditionalPullback.indicator (D.arrayLaw (n + 1))
    (amap (D.proj t) (n + 1))
    (amap (D.stage t).par n ∘ plane n (Fin.last n) (j : I)) (plane n (Fin.last n) (j : I))
    (measurable_amap (D.measurable_proj t) _)
    ((measurable_amap (D.stage t).measurable_par n).comp (measurable_plane _ _ _))
    (measurable_plane _ _ _) (S j) (hS j)
  simp only [D.array_marginal] at hl
  have hall := ae_all_iff.mpr hl
  filter_upwards [hs, hh, hall] with y hs hh hl
  rw [hh, hs]
  apply Finset.prod_congr rfl
  intro j _
  exact (hl j).symm

public def parameterFiltration {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    (E : Ω → Arr I D.parameterSpace n) (hE : Measurable E) :
    Filtration ℕ (inferInstance : MeasurableSpace Ω) where
  seq s := MeasurableSpace.comap (amap (D.pproj s) n ∘ E) inferInstance
  mono' := InverseSystems.comap_array_path_mono (X := fun s => (D.stage s).U) D.uBond E D.measurable_uBond
  le' s := ((measurable_amap (D.measurable_pproj s) n).comp hE).comap_le

lemma parameterFiltration_iSup {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    (E : Ω → Arr I D.parameterSpace n) (hE : Measurable E) :
    (⨆ s, D.parameterFiltration n E hE s) = MeasurableSpace.comap E inferInstance :=
  (InverseSystems.comap_array_path (X := fun s => (D.stage s).U) D.uBond E).symm


lemma proj_bond {s t : ℕ} (h : s ≤ t) :
    D.proj s = SequentialLimit.bond (X := fun s => (D.stage s).Y) D.yBond h ∘ D.proj t := by
  funext y
  exact (SequentialLimit.bond_apply_of_compatible (X := fun s => (D.stage s).Y) D.yBond y.property h).symm

lemma indicator_box {Ω ι : Type*} {Z : ι → Type*} [Fintype ι]
    (O : Ω → ∀ j, Z j) (S : ∀ j, Set (Z j)) :
    (O ⁻¹' Set.pi Set.univ S).indicator (fun _ => (1 : ℝ)) =
      (fun y => ∏ j, ((fun y => O y j) ⁻¹' S j).indicator (fun _ => (1 : ℝ)) y) := by
  classical
  funext y
  simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
    forall_true_left]
  rw [Finset.prod_boole]
  simp

lemma limit_indicator_product (n : ℕ) (J : Finset I) (hJ : J ≠ Finset.univ)
    (s : ℕ) (S : J → Set (Arr I (D.stage s).Y n))
    (hS : ∀ j, MeasurableSet (S j)) :
    (D.arrayLaw (n + 1))⟦(planes n J ∘ amap (D.proj s) (n + 1)) ⁻¹' Set.pi Set.univ S |
      MeasurableSpace.comap (amap D.par (n + 1)) inferInstance⟧ =ᵐ[D.arrayLaw (n + 1)]
    (fun y => ∏ j : J, ((D.arrayLaw (n + 1))⟦
      (plane n (Fin.last n) (j : I) ∘ amap (D.proj s) (n + 1)) ⁻¹' S j |
      MeasurableSpace.comap (amap D.par n ∘ plane n (Fin.last n) (j : I)) inferInstance⟧) y) := by
  let ℱ := D.parameterFiltration (n + 1) (amap D.par (n + 1))
    (measurable_amap D.measurable_par (n + 1))
  let 𝒢 := fun j : J => D.parameterFiltration n (amap D.par n ∘ plane n (Fin.last n) (j : I))
    ((measurable_amap D.measurable_par n).comp (measurable_plane _ _ _))
  let f := fun j : J => ((plane n (Fin.last n) (j : I) ∘ amap (D.proj s) (n + 1)) ⁻¹' S j).indicator
    (fun _ => (1 : ℝ))
  have hF : (⨆ t, ℱ t) = MeasurableSpace.comap (amap D.par (n + 1)) inferInstance :=
    D.parameterFiltration_iSup _ _ _
  have hG : ∀ j : J, (⨆ t, 𝒢 j t) =
      MeasurableSpace.comap (amap D.par n ∘ plane n (Fin.last n) (j : I)) inferInstance :=
    fun _ => D.parameterFiltration_iSup _ _ _
  have hx : (fun y => ∏ j, f j y) =
      ((planes n J ∘ amap (D.proj s) (n + 1)) ⁻¹' Set.pi Set.univ S).indicator
        (fun _ => (1 : ℝ)) := (indicator_box _ _).symm
  have hh : ∀ᶠ t in atTop, (D.arrayLaw (n + 1))[(fun y => ∏ j, f j y) | ℱ t] =ᵐ[D.arrayLaw (n + 1)]
      (fun y => ∏ j, (D.arrayLaw (n + 1))[f j | 𝒢 j t] y) := by
    refine eventually_atTop.mpr ⟨s, fun t ht => ?_⟩
    let b := SequentialLimit.bond (X := fun s => (D.stage s).Y) D.yBond ht
    have hb : Measurable b := SequentialLimit.measurable_bond (X := fun s => (D.stage s).Y) D.yBond D.measurable_yBond ht
    let S' : J → Set (Arr I (D.stage t).Y n) := fun j => amap b n ⁻¹' S j
    have hS' : ∀ j, MeasurableSet (S' j) := fun j => (measurable_amap hb n) (hS j)
    have he := D.stage_indicator_product n J hJ t S' hS'
    have ho : (planes n J ∘ amap (D.proj t) (n + 1)) ⁻¹' Set.pi Set.univ S' =
        (planes n J ∘ amap (D.proj s) (n + 1)) ⁻¹' Set.pi Set.univ S := by
      rw [D.proj_bond ht]
      rfl
    have ho' : ∀ j : J,
        (plane n (Fin.last n) (j : I) ∘ amap (D.proj t) (n + 1)) ⁻¹' S' j =
        (plane n (Fin.last n) (j : I) ∘ amap (D.proj s) (n + 1)) ⁻¹' S j := by
      intro j
      rw [D.proj_bond ht]
      rfl
    rw [ho] at he
    simp_rw [ho'] at he
    rw [hx]
    exact he
  have h := Rokhlin.ConditionalLimits.product_identity (D.arrayLaw (n + 1)) ℱ 𝒢 f hh
  rw [hF, hx] at h
  simp only [hG] at h
  exact h


end

open MeasureTheory ProbabilityTheory Rokhlin.InverseSystems
open scoped BigOperators
variable {I : Type u} [Fintype I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
  {base : InitialLaws I X T} (D : Tower base)

lemma conditional_observation (n : ℕ) (J : Finset I) (hJ : J ≠ Finset.univ) (s : ℕ) :
    condDistrib (planes n J ∘ amap (D.proj s) (n + 1)) (amap D.par (n + 1))
      (D.arrayLaw (n + 1)) =ᵐ[(D.arrayLaw (n + 1)).map (amap D.par (n + 1))]
    FiniteKernel.pi (fun j : J =>
      (condDistrib (amap (D.proj s) n) (amap D.par n) (D.arrayLaw n)).comap
        (plane n (Fin.last n) (j : I)) (measurable_plane _ _ _)) := by
  apply Rokhlin.ConditionalProducts.condDistrib_product_of_indicator
    (D.arrayLaw (n + 1)) (amap D.par (n + 1))
    (planes n J ∘ amap (D.proj s) (n + 1))
    (measurable_amap D.measurable_par _) ((measurable_planes n J).comp
      (measurable_amap (D.measurable_proj s) _))
  intro S hS
  have h := D.limit_indicator_product n J hJ s S hS
  have hj : ∀ j : J,
      (D.arrayLaw (n + 1))⟦
        (plane n (Fin.last n) (j : I) ∘ amap (D.proj s) (n + 1)) ⁻¹' S j |
        MeasurableSpace.comap (amap D.par n ∘ plane n (Fin.last n) (j : I)) inferInstance⟧
        =ᵐ[D.arrayLaw (n + 1)]
      (fun y => (condDistrib (amap (D.proj s) n) (amap D.par n) (D.arrayLaw n)
        (amap D.par n (plane n (Fin.last n) (j : I) y))).real (S j)) := by
    intro j
    have hpull := Rokhlin.ConditionalPullback.indicator (D.arrayLaw (n + 1))
      (plane n (Fin.last n) (j : I)) (amap D.par n) (amap (D.proj s) n)
      (measurable_plane _ _ _) (measurable_amap D.measurable_par _)
      (measurable_amap (D.measurable_proj s) _) (S j) (hS j)
    rw [D.array_consistent] at hpull
    have hl := condDistrib_ae_eq_condExp (μ := D.arrayLaw n)
      (measurable_amap D.measurable_par _) (measurable_amap (D.measurable_proj s) _) (hS j)
    have hpres : MeasurePreserving (plane n (Fin.last n) (j : I))
        (D.arrayLaw (n + 1)) (D.arrayLaw n) :=
      ⟨measurable_plane _ _ _, D.array_consistent _ _ _⟩
    exact hpull.trans (hpres.quasiMeasurePreserving.ae_eq_comp hl).symm
  have hall := ae_all_iff.mpr hj
  filter_upwards [h, hall] with y h hj
  rw [h]
  apply Finset.prod_congr rfl
  intro j _
  exact hj j

lemma parameter_plane_preserving (n : ℕ) (i : I) :
    MeasurePreserving (plane n (Fin.last n) i)
      ((D.arrayLaw (n + 1)).map (amap D.par (n + 1)))
      ((D.arrayLaw n).map (amap D.par n)) := by
  refine ⟨measurable_plane _ _ _, ?_⟩
  rw [Measure.map_map (measurable_plane _ _ _) (measurable_amap D.measurable_par _),
    plane_amap, ← Measure.map_map (measurable_amap D.measurable_par _)
      (measurable_plane _ _ _), D.array_consistent]

local instance : StandardBorelSpace D.stateSpace := D.stateSpace.standardBorel
local instance : Nonempty D.stateSpace := D.stateSpace.nonempty

lemma conditional (n : ℕ) (J : Finset I) (hJ : J ≠ Finset.univ) :
    condDistrib (planes n J) (amap D.par (n + 1)) (D.arrayLaw (n + 1))
      =ᵐ[(D.arrayLaw (n + 1)).map (amap D.par (n + 1))]
    (fun p => Measure.pi (fun j : J =>
      condDistrib (id : Arr I D.stateSpace n → Arr I D.stateSpace n)
        (amap D.par n) (D.arrayLaw n) (plane n (Fin.last n) (j : I) p))) := by
  have hs : ∀ s : ℕ, ∀ᵐ p ∂(D.arrayLaw (n + 1)).map (amap D.par (n + 1)),
      (condDistrib (planes n J) (amap D.par (n + 1)) (D.arrayLaw (n + 1)) p).map
        (fun y (j : J) => amap (D.proj s) n (y j)) =
      (Measure.pi (fun j : J =>
        condDistrib (id : Arr I D.stateSpace n → Arr I D.stateSpace n)
          (amap D.par n) (D.arrayLaw n) (plane n (Fin.last n) (j : I) p))).map
        (fun y (j : J) => amap (D.proj s) n (y j)) := by
    intro s
    have hf : Measurable (fun (y : J → Arr I D.stateSpace n) j => amap (D.proj s) n (y j)) :=
      measurable_pi_lambda _ (fun j => (measurable_amap (D.measurable_proj s) n).comp
        (measurable_pi_apply j))
    have hleft := condDistrib_comp (mβ := inferInstance) (μ := D.arrayLaw (n + 1))
      (amap D.par (n + 1)) (measurable_planes n J).aemeasurable hf
    have hright : condDistrib (amap (D.proj s) n) (amap D.par n) (D.arrayLaw n)
        =ᵐ[(D.arrayLaw n).map (amap D.par n)]
      (condDistrib (id : Arr I D.stateSpace n → Arr I D.stateSpace n)
        (amap D.par n) (D.arrayLaw n)).map (amap (D.proj s) n) := by
      exact condDistrib_comp (μ := D.arrayLaw n) (amap D.par n)
        (Y := (id : Arr I D.stateSpace n → Arr I D.stateSpace n)) aemeasurable_id
        (measurable_amap (D.measurable_proj s) n)
    have hall : ∀ᵐ p ∂(D.arrayLaw (n + 1)).map (amap D.par (n + 1)), ∀ j : J,
        condDistrib (amap (D.proj s) n) (amap D.par n) (D.arrayLaw n)
          (plane n (Fin.last n) (j : I) p) =
        (condDistrib id (amap D.par n) (D.arrayLaw n)
          (plane n (Fin.last n) (j : I) p)).map (amap (D.proj s) n) := by
      rw [ae_all_iff]
      intro j
      have he := (D.parameter_plane_preserving n (j : I)).quasiMeasurePreserving.ae_eq_comp hright
      filter_upwards [he] with p hp
      simpa only [Function.comp_apply, Kernel.map_apply _ (measurable_amap (D.measurable_proj s) n)] using hp
    filter_upwards [hleft, D.conditional_observation n J hJ s, hall] with p hl ho hr
    have hcomm : (fun (y : J → Arr I D.stateSpace n) (j : J) =>
        amap (D.proj s) n (y j)) ∘ planes n J =
      planes n J ∘ amap (D.proj s) (n + 1) := rfl
    rw [← Kernel.map_apply _ hf, ← hl, hcomm, ho, FiniteKernel.pi_apply,
      Measure.pi_map_pi (fun _ => (measurable_amap (D.measurable_proj s) n).aemeasurable)]
    congr 1
    funext j
    exact hr j
  have hall := ae_all_iff.mpr hs
  filter_upwards [hall] with p hp
  exact InverseSystems.array_pi_unique (X := fun s => (D.stage s).Y)
    D.yBond D.measurable_yBond hp

public noncomputable def limit : Object I base where
  Y := D.stateSpace
  U := D.parameterSpace
  timeY := D.timeState
  timeU := D.timeParameter
  x := D.x
  par := D.par
  measurable_x := D.measurable_x
  measurable_par := D.measurable_par
  time_x := D.time_x
  time_par := D.time_par
  law := D.arrayLaw
  probability := D.arrayLaw_probability
  invariant := D.array_invariant
  over_base := D.array_over_base
  consistent := D.array_consistent
  proper := D.array_proper
  conditional := D.conditional
  local_independent := D.local_independent

public noncomputable def projection (s : ℕ) : Extension (D.stage s) D.limit where
  state := D.proj s
  parameter := D.pproj s
  measurable_state := D.measurable_proj s
  measurable_parameter := D.measurable_pproj s
  time_state := rfl
  time_parameter := rfl
  state_x := D.x_stage s
  state_par := D.par_stage s
  laws := fun n => D.array_marginal n s


end ArrayObjects.Object.Tower

namespace ArrayObjects.Object
open scoped ENNReal
variable {I : Type u} [Fintype I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
  {base : InitialLaws I X T}

public structure Test (M : Object I base) where
  level : ℕ
  kind : DataKind I
  vector : Lp ℂ 2 (M.law (level + 1))

namespace Test
variable {M N P : Object I base}

public noncomputable def pull (F : Test M) (e : Extension M N) : Test N :=
  ⟨F.level, F.kind, e.pull (F.level + 1) F.vector⟩

public noncomputable def energy (F : Test M) : ℝ := ‖M.project F.level F.kind F.vector‖

lemma energy_pull_le (F : Test M) (e : Extension M N) :
    (F.pull e).energy ≤ ‖F.vector‖ := by
  exact (N.project_norm_le _ _ _).trans_eq ((e.pull (F.level + 1)).norm_map F.vector)

lemma energy_mono (F : Test M) (e : Extension M N) : F.energy ≤ (F.pull e).energy :=
  e.project_norm_mono _ _ _

lemma pull_comp (F : Test M) (e : Extension M N) (f : Extension N P) :
    F.pull (e.comp f) = (F.pull e).pull f := by
  simp only [pull, Extension.pull_comp]
  rfl

lemma exists_near_max (F : Test M) (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : Object I base) (e : Extension M N),
      ∀ (P : Object I base) (f : Extension M P), (F.pull f).energy < (F.pull e).energy + ε := by
  let R : Set ℝ := {r | ∃ (N : Object I base) (e : Extension M N), (F.pull e).energy = r}
  have hR : R.Nonempty := ⟨(F.pull (Extension.refl M)).energy, M, Extension.refl M, rfl⟩
  have hRb : BddAbove R := ⟨‖F.vector‖, by
    rintro r ⟨N, e, rfl⟩
    exact F.energy_pull_le e⟩
  obtain ⟨r, ⟨N, e, hr⟩, hlt⟩ :=
    exists_lt_of_lt_csSup hR (show sSup R - ε < sSup R by linarith)
  refine ⟨N, e, fun P f => ?_⟩
  have hc : (F.pull f).energy ≤ sSup R := le_csSup hRb ⟨P, f, rfl⟩
  linarith

end Test
end ArrayObjects.Object

open MeasureTheory
open scoped ENNReal
section

lemma eq_of_finite_stage_Lp {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (ν : ∀ n, Measure (X n)) [∀ n, IsFiniteMeasure (ν n)]
    (π : ∀ n, Ω → X n) (hπ : ∀ n, MeasurePreserving (π n) μ (ν n))
    (hmono : Monotone (fun n => MeasurableSpace.comap (π n) inferInstance))
    (hgen : mΩ = ⨆ n, MeasurableSpace.comap (π n) inferInstance)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A B : Lp ℂ 2 μ →L[ℂ] E)
    (hAB : ∀ n F, A (Lp.compMeasurePreserving (π n) (hπ n) F) =
      B (Lp.compMeasurePreserving (π n) (hπ n) F)) : A = B := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let C : Set (Set Ω) := {s | ∃ n, MeasurableSet[MeasurableSpace.comap (π n) inferInstance] s}
  have hCalg : IsSetAlgebra C := by
    refine ⟨⟨0, @MeasurableSet.empty Ω (MeasurableSpace.comap (π 0) inferInstance)⟩, ?_, ?_⟩
    · rintro s ⟨n, hs⟩; exact ⟨n, hs.compl⟩
    · rintro s t ⟨n, hs⟩ ⟨k, ht⟩
      exact ⟨max n k, ((hmono (le_max_left n k)) _ hs).union
        ((hmono (le_max_right n k)) _ ht)⟩
  have hCgen : mΩ = MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · rw [hgen]
      refine iSup_le fun n => ?_
      intro s hs
      exact MeasurableSpace.measurableSet_generateFrom ⟨n, hs⟩
    · apply MeasurableSpace.generateFrom_le
      rintro s ⟨n, hs⟩
      exact (hπ n).measurable.comap_le _ hs
  have hCdense := Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite μ hCalg hCgen
  have hclosed : IsClosed {F : Lp ℂ 2 μ | A F = B F} :=
    isClosed_eq A.continuous B.continuous
  have hCeq (c : ℂ) :
      {indicatorConstLp 2 (hCdense.measurable s hs) hμs c |
        (s : Set Ω) (hs : s ∈ C) (hμs : μ s ≠ ∞)} ⊆ {F | A F = B F} := by
    rintro _ ⟨s, ⟨n, t, ht, rfl⟩, hμs, rfl⟩
    exact hAB n (indicatorConstLp 2 ht (measure_ne_top (ν n) t) c)
  have hall (F : Lp ℂ 2 μ) : A F = B F := by
    apply Lp.induction (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (fun F => A F = B F)
    · intro c s hs hμs
      have hmem := hCdense.indicatorConstLp_subset_closure (p := 2) c ⟨s, hs, hμs.ne, rfl⟩
      exact (closure_minimal (hCeq c) hclosed) hmem
    · intro f g hf hg hfg hF hG
      simp only [map_add, hF, hG]
    · exact hclosed
  exact ContinuousLinearMap.ext hall
end

namespace ArrayObjects.Object
open scoped ENNReal Topology
open Filter
variable {I : Type u} [Fintype I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
  {base : InitialLaws I X T}

namespace Extension
lemma ext {M N : Object I base} {e f : Extension M N}
    (hs : e.state = f.state) (hp : e.parameter = f.parameter) : e = f := by
  cases e; cases f; cases hs; cases hp; rfl
end Extension

namespace Tower
lemma projection_step (D : Tower base) (n : ℕ) :
    (D.step n).comp (D.projection (n + 1)) = D.projection n := by
  apply Extension.ext
  · funext y; exact y.property n
  · funext p; exact p.property n

lemma projection_fields_mono (D : Tower base) (n : ℕ) :
    Monotone (fun i => MeasurableSpace.comap (amap (D.projection i).state n)
      (inferInstance : MeasurableSpace (Arr I (D.stage i).Y n))) := by
  exact InverseSystems.comap_array_path_mono (X := fun i => (D.stage i).Y)
    D.yBond (id : Arr I D.stateSpace n → Arr I D.stateSpace n) D.measurable_yBond

lemma projection_fields_generate (D : Tower base) (n : ℕ) :
    (inferInstance : MeasurableSpace (Arr I D.limit.Y n)) =
      ⨆ i, MeasurableSpace.comap (amap (D.projection i).state n)
        (inferInstance : MeasurableSpace (Arr I (D.stage i).Y n)) := by
  have h := (InverseSystems.comap_array_path (X := fun i => (D.stage i).Y)
      D.yBond (id : Arr I D.stateSpace n → Arr I D.stateSpace n))
  rw [MeasurableSpace.comap_id] at h
  exact h
end Tower

namespace Saturating

local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

public def origin (n : ℕ) : ℕ := (Nat.unpair (Nat.unpair n).1).1
public def testIndex (n : ℕ) : ℕ := (Nat.unpair (Nat.unpair n).1).2
lemma origin_le (n : ℕ) : origin n ≤ n :=
  (Nat.unpair_left_le _).trans (Nat.unpair_left_le n)
@[simp] lemma origin_pair (i j r : ℕ) : origin (Nat.pair (Nat.pair i j) r) = i := by
  simp [origin]
@[simp] lemma testIndex_pair (i j r : ℕ) : testIndex (Nat.pair (Nat.pair i j) r) = j := by
  simp [testIndex]

public instance : Nonempty (DataKind I) := ⟨.parameter⟩
public noncomputable def keys : ℕ → ℕ × DataKind I × ℕ :=
  (exists_surjective_nat (ℕ × DataKind I × ℕ)).choose
lemma keys_surjective : Function.Surjective (keys (I := I)) :=
  (exists_surjective_nat (ℕ × DataKind I × ℕ)).choose_spec

public noncomputable def dense (M : Object I base) (n : ℕ) : ℕ → Lp ℂ 2 (M.law (n + 1)) :=
  TopologicalSpace.denseSeq (Lp ℂ 2 (M.law (n + 1)))
lemma dense_range (M : Object I base) (n : ℕ) : DenseRange (dense M n) :=
  TopologicalSpace.denseRange_denseSeq _

public noncomputable def listed (M : Object I base) (j : ℕ) : Test M :=
  let k := keys (I := I) j
  ⟨k.1, k.2.1, dense M k.1 k.2.2⟩

lemma listed_key (M : Object I base) (n : ℕ) (d : DataKind I) (r j : ℕ)
    (hj : keys j = (n, d, r)) :
    listed M j = ⟨n, d, dense M n r⟩ := by
  unfold listed
  rw [hj]

public structure Bank where
  obj : Object I base
  tests : ℕ → ℕ → Test obj

namespace Bank
public noncomputable def seed (M : Object I base) : Bank (base := base) :=
  ⟨M, fun _ => listed M⟩

public noncomputable def focus (b : Bank (base := base)) (n : ℕ) : Test b.obj :=
  b.tests (origin n) (testIndex n)

public noncomputable def nextObj (b : Bank (base := base)) (n : ℕ) : Object I base :=
  (b.focus n |>.exists_near_max (1 / ((n : ℝ) + 1)) (by positivity)).choose

public noncomputable def nextMap (b : Bank (base := base)) (n : ℕ) : Extension b.obj (b.nextObj n) :=
  (b.focus n |>.exists_near_max (1 / ((n : ℝ) + 1)) (by positivity)).choose_spec.choose

lemma near (b : Bank (base := base)) (n : ℕ) (P : Object I base) (f : Extension b.obj P) :
    ((b.focus n).pull f).energy < ((b.focus n).pull (b.nextMap n)).energy +
      1 / ((n : ℝ) + 1) :=
  (b.focus n |>.exists_near_max (1 / ((n : ℝ) + 1)) (by positivity)).choose_spec.choose_spec P f

public noncomputable def next (b : Bank (base := base)) (n : ℕ) : Bank (base := base) :=
  ⟨b.nextObj n, fun i j => if i = n + 1 then listed (b.nextObj n) j
    else (b.tests i j).pull (b.nextMap n)⟩
end Bank

public noncomputable def sequence (M : Object I base) : ℕ → Bank (base := base)
  | 0 => Bank.seed M
  | n + 1 => (sequence M n).next n

public noncomputable abbrev tower (M : Object I base) : Tower base where
  stage n := (sequence M n).obj
  step n := (sequence M n).nextMap n

lemma tests_birth (M : Object I base) (i j : ℕ) :
    (sequence M i).tests i j = listed ((tower M).stage i) j := by
  cases i with
  | zero => rfl
  | succ i => simp [sequence, Bank.next, tower]

lemma tests_transport (M : Object I base) {i n : ℕ} (hi : i ≤ n) (j : ℕ) :
    (sequence M (n + 1)).tests i j =
      ((sequence M n).tests i j).pull ((tower M).step n) := by
  simp [sequence, Bank.next, show i ≠ n + 1 by omega, tower]

lemma tests_limit (M : Object I base) {i n : ℕ} (hi : i ≤ n) (j : ℕ) :
    ((sequence M n).tests i j).pull ((tower M).projection n) =
      (listed ((tower M).stage i) j).pull ((tower M).projection i) := by
  induction n, hi using Nat.le_induction with
  | base => rw [tests_birth]
  | succ n hn ih =>
    rw [tests_transport M hn, ← Test.pull_comp, Tower.projection_step, ih]

lemma listed_maximal (M : Object I base) (i j : ℕ) (P : Object I base)
    (f : Extension (tower M).limit P) :
    (((listed ((tower M).stage i) j).pull ((tower M).projection i)).pull f).energy ≤
      ((listed ((tower M).stage i) j).pull ((tower M).projection i)).energy := by
  let E := (listed ((tower M).stage i) j).pull ((tower M).projection i)
  have h (r : ℕ) : (E.pull f).energy ≤ E.energy + 1 / ((r : ℝ) + 1) := by
    let n := Nat.pair (Nat.pair i j) r
    have hi : i ≤ n := by simpa [n] using origin_le (Nat.pair (Nat.pair i j) r)
    have hn : r ≤ n := Nat.right_le_pair _ _
    have hnear := (sequence M n).near n P (((tower M).projection n).comp f)
    have hfocus : (sequence M n).focus n = (sequence M n).tests i j := by
      simp [Bank.focus, n]
    rw [hfocus, Test.pull_comp, tests_limit M hi j] at hnear
    have hmono := (Test.energy_mono ((sequence M n).tests i j |>.pull ((tower M).step n))
      ((tower M).projection (n + 1)))
    rw [← Test.pull_comp, Tower.projection_step, tests_limit M hi j] at hmono
    have hε : 1 / ((n : ℝ) + 1) ≤ 1 / ((r : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    change (E.pull f).energy < _ at hnear
    change _ ≤ E.energy at hmono
    change (E.pull f).energy ≤ _
    have heq : (sequence M n).nextMap n = (tower M).step n := rfl
    rw [heq] at hnear
    exact hnear.le.trans (add_le_add hmono hε)
  exact ge_of_tendsto (by simpa using
    (tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) :
      Tendsto (fun r : ℕ => E.energy + 1 / ((r : ℝ) + 1)) atTop (𝓝 (E.energy + 0))))
    (Eventually.of_forall h)

lemma listed_project_eq (M : Object I base) (i j : ℕ) (P : Object I base)
    (f : Extension (tower M).limit P) :
    let G := (listed ((tower M).stage i) j).pull ((tower M).projection i)
    P.project G.level G.kind (f.pull (G.level + 1) G.vector) =
      f.pull (G.level + 1) ((tower M).limit.project G.level G.kind G.vector) := by
  intro G
  apply f.project_eq_of_norm_le
  exact listed_maximal M i j P f

lemma finite_stage_project_eq (M : Object I base) (i n : ℕ) (d : DataKind I)
    (P : Object I base) (f : Extension (tower M).limit P)
    (F : Lp ℂ 2 (((tower M).stage i).law (n + 1))) :
    P.project n d (f.pull (n + 1) (((tower M).projection i).pull (n + 1) F)) =
      f.pull (n + 1) ((tower M).limit.project n d
        (((tower M).projection i).pull (n + 1) F)) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  refine (dense_range _ n).induction_on F
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro r
  obtain ⟨j, hj⟩ := keys_surjective (I := I) (n, d, r)
  have h := listed_project_eq M i j P f
  rw [listed_key _ n d r j hj] at h
  exact h

lemma tower_saturated (M : Object I base) : (tower M).limit.IsSaturated := by
  intro P f n d F
  let A : Lp ℂ 2 ((tower M).limit.law (n + 1)) →L[ℂ] Lp ℂ 2 (P.law (n + 1)) :=
    (P.project n d).comp (f.pull (n + 1)).toContinuousLinearMap
  let B : Lp ℂ 2 ((tower M).limit.law (n + 1)) →L[ℂ] Lp ℂ 2 (P.law (n + 1)) :=
    (f.pull (n + 1)).toContinuousLinearMap.comp ((tower M).limit.project n d)
  have heq : A = B := eq_of_finite_stage_Lp ((tower M).limit.law (n + 1))
    (fun i => ((tower M).stage i).law (n + 1))
    (fun i => amap ((tower M).projection i).state (n + 1))
    (fun i => ((tower M).projection i).measurePreserving (n + 1))
    ((tower M).projection_fields_mono (n + 1))
    ((tower M).projection_fields_generate (n + 1))
    A B (fun i v => finite_stage_project_eq M i n d P f v)
  exact DFunLike.congr_fun heq F

theorem exists_saturated_extension (M : Object I base) :
    ∃ (N : Object I base), Nonempty (Extension M N) ∧ N.IsSaturated :=
  ⟨(tower M).limit, ⟨(tower M).projection 0⟩, tower_saturated M⟩

end Saturating
end ArrayObjects.Object

end Rokhlin

end OAI


-- ==== WeakLimits.lean ====

namespace OAI

noncomputable section

namespace Rokhlin

namespace ArrayObjects

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped BigOperators Topology

section InitialCorrelations
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {X : StandardSpace.{u}} {T : X ≃ᵐ X}
    (base : InitialLaws I X T) (hk : 3 ≤ Fintype.card I)
    {μ : Measure X} [IsProbabilityMeasure μ] (hμ : (base.law 0).map (zeroEquiv I X) = μ)
    (hT : MeasurePreserving T μ μ)
    (hmix : ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n => μ (A ∩ (T^[n]) ⁻¹' B)) atTop (𝓝 (μ A * μ B)))
    {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (α : X → A) (hα : Measurable α) (v : A → ℂ)
    (hcenter : ∫ z, v (α z) ∂μ = 0)
    (hH : Tendsto (fun n : ℕ => Rokhlin.wordEntropy (η := μ) (fun m z => α ((T^[m]) z)) n / n)
      atTop (𝓝 0))
include hk hμ hT hmix hα hcenter hH in
lemma initial_correlation_zero (i : I) (f : I → X → ℂ)
    (hf : ∀ j, Measurable (f j)) (hb : ∀ j y, ‖f j y‖ ≤ 1)
    (hi : ∀ y, f i y = v (α y)) :
    (∫ y, ∏ j, f j (zeroEquiv I X (plane 0 0 j y)) ∂base.law 1) = 0 := by
  obtain ⟨M,he,hM⟩ := Object.Saturating.exists_saturated_extension (initialObject base)
  have hμM : M.localLaw.map M.x = μ := by
    rw [Object.localLaw,Measure.map_map M.measurable_x (zeroEquiv I M.Y).measurable]
    have he : M.x ∘ zeroEquiv I M.Y = zeroEquiv I X ∘ amap M.x 0 := rfl
    rw [he,←Measure.map_map (zeroEquiv I X).measurable (measurable_amap M.measurable_x 0),M.over_base,hμ]
  have h := Object.Rolled.saturated_correlation_zero M hM hk hμM hT hmix α hα v hcenter hH i
    (fun j => f j ∘ M.x ∘ zeroEquiv I M.Y)
    (fun j => (hf j).comp (M.measurable_x.comp (zeroEquiv I M.Y).measurable))
    (fun j y => hb j _) (fun y => hi _)
  rw [←M.over_base 1,integral_map (measurable_amap M.measurable_x 1).aemeasurable
    (show AEStronglyMeasurable (fun y : Arr I X 1 => ∏ j, f j (zeroEquiv I X (plane 0 0 j y)))
      ((M.law 1).map (amap M.x 1)) from
      (Finset.measurable_prod _ (fun j _ => (hf j).comp ((zeroEquiv I X).measurable.comp
        (measurable_plane _ _ _)))).aestronglyMeasurable)]
  exact h
end InitialCorrelations


universe u
variable {I : Type u} {X : Type u} [TopologicalSpace X]

public def firstDuplicate (T : X ≃ₜ X) (d : I → ℕ) (n : ℕ) : Arr I X n → Arr I X (n+1) :=
  fun y v => (T^[d (v 0)]) (y (fun j => v j.succ))

lemma continuous_firstDuplicate (T : X ≃ₜ X) (d : I → ℕ) (n : ℕ) :
    Continuous (firstDuplicate T d n) :=
  continuous_pi fun _v => (T.continuous.iterate _).comp (continuous_apply _)

lemma continuous_array_amap {Y : Type u} [TopologicalSpace Y] {f : X → Y}
    (hf : Continuous f) (n : ℕ) : Continuous (amap (I := I) f n) :=
  continuous_pi fun _ => hf.comp (continuous_apply _)

lemma continuous_array_plane (n : ℕ) (a : Fin (n+1)) (i : I) :
    Continuous (plane (Y := X) n a i) := continuous_pi fun _ => continuous_apply _

lemma continuous_array_planes (n : ℕ) (J : Finset I) :
    Continuous (planes (Y := X) n J) := continuous_pi fun _ => continuous_array_plane _ _ _

omit [TopologicalSpace X] in
lemma amap_iterate (f : X → X) (m n : ℕ) :
    amap (I := I) (f^[m]) n = (amap f n)^[m] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ,amap_comp,ih,Function.iterate_succ]

lemma plane_firstDuplicate_zero (T : X ≃ₜ X) (d : I → ℕ) (n : ℕ) (i : I) :
    plane n 0 i ∘ firstDuplicate T d n = amap (T^[d i]) n := by
  funext y v
  simp [plane,firstDuplicate,amap,Fin.insertNth_zero']

lemma plane_firstDuplicate_succ (T : X ≃ₜ X) (d : I → ℕ) (n : ℕ)
    (a : Fin (n+1)) (i : I) :
    plane (n+1) a.succ i ∘ firstDuplicate T d (n+1) =
      firstDuplicate T d n ∘ plane n a i := by
  funext y v
  have hv : v = Fin.cons (v 0) (fun j => v j.succ) := by
    ext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp
  conv_lhs => simp only [Function.comp_apply,plane,firstDuplicate]
  rw [hv,Fin.insertNth_succ_cons]
  simp only [Fin.cons_zero,Fin.cons_succ]
  rfl

lemma planes_firstDuplicate_succ (T : X ≃ₜ X) (d : I → ℕ) (n : ℕ) (J : Finset I) :
    planes (n+1) J ∘ firstDuplicate T d (n+1) =
      (fun z j => firstDuplicate T d n (z j)) ∘ planes n J := by
  funext y j
  exact congrFun (plane_firstDuplicate_succ T d n (Fin.last n) j) y

section ContinuousPush
variable {A B C : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
  [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
  [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]

public def continuousPush (f : A → B) (hf : Continuous f) (μ : ProbabilityMeasure A) : ProbabilityMeasure B :=
  μ.map hf.measurable.aemeasurable
@[simp] lemma continuousPush_toMeasure (f : A → B) (hf : Continuous f) (μ : ProbabilityMeasure A) :
    (continuousPush f hf μ : Measure B) = (μ : Measure A).map f := by
  simp [continuousPush, ProbabilityMeasure.toMeasure_map]
lemma continuous_continuousPush (f : A → B) (hf : Continuous f) :
    Continuous (continuousPush f hf) := ProbabilityMeasure.continuous_map hf
lemma continuousPush_comp (f : A → B) (hf : Continuous f) (g : B → C) (hg : Continuous g)
    (μ : ProbabilityMeasure A) :
    continuousPush g hg (continuousPush f hf μ) = continuousPush (g ∘ f) (hg.comp hf) μ := by
  apply Subtype.ext
  exact Measure.map_map hg.measurable hf.measurable
lemma continuousPush_id (μ : ProbabilityMeasure A) : continuousPush id continuous_id μ = μ := by
  apply Subtype.ext
  exact Measure.map_id

lemma continuousPush_pi {J : Type*} [Fintype J] [SecondCountableTopology A] [SecondCountableTopology B] (f : J → A → B)
    (hf : ∀ j, Continuous (f j)) (ν : J → ProbabilityMeasure A) :
    continuousPush (fun z : J → A => fun j => f j (z j))
      (continuous_pi fun j => (hf j).comp (continuous_apply j)) (ProbabilityMeasure.pi ν) =
      ProbabilityMeasure.pi (fun j => continuousPush (f j) (hf j) (ν j)) := by
  apply Subtype.ext
  exact Measure.pi_map_pi (fun j => (hf j).measurable.aemeasurable)
end ContinuousPush

variable [Fintype I] [CompactSpace X] [T2Space X] [SecondCountableTopology X] [MetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X]
variable (T : X ≃ₜ X) (d : ℕ → I → ℕ) (U : Ultrafilter ℕ) (μ : ProbabilityMeasure X)

public def weakArrayLaw : (n : ℕ) → ProbabilityMeasure (Arr I X n)
  | 0 => continuousPush (fun x _ => x) (continuous_pi fun _ => continuous_id) μ
  | n+1 => (U.map (fun b => continuousPush (firstDuplicate T (d b) n)
      (continuous_firstDuplicate T (d b) n) (weakArrayLaw n))).lim

omit [MetrizableSpace X] in
lemma weakArrayLaw_tendsto (n : ℕ) :
    Tendsto (fun b => continuousPush (firstDuplicate T (d b) n)
      (continuous_firstDuplicate T (d b) n) (weakArrayLaw T d U μ n)) U
      (𝓝 (weakArrayLaw T d U μ (n+1))) :=
  (U.map _).le_nhds_lim

omit [Fintype I] [CompactSpace X] [T2Space X] [SecondCountableTopology X] [MetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X] in
lemma firstDuplicate_amap (b : ℕ) (n : ℕ) :
    amap T (n+1) ∘ firstDuplicate T (d b) n = firstDuplicate T (d b) n ∘ amap T n := by
  funext y v
  exact Function.Commute.iterate_right (Function.Commute.refl (T : X → X)) _ _

lemma weakArrayLaw_invariant (hμ : MeasurePreserving T μ μ) (n : ℕ) :
    continuousPush (amap T n) (continuous_array_amap T.continuous n) (weakArrayLaw T d U μ n) =
      weakArrayLaw T d U μ n := by
  induction n with
  | zero =>
    apply Subtype.ext
    change (Measure.map (fun x _ => x) μ).map (amap T 0) = Measure.map (fun x _ => x) μ
    rw [Measure.map_map (measurable_amap T.measurable 0) (show Measurable (fun x : X => fun _ : Index I 0 => x) from measurable_pi_lambda _ fun _ => measurable_id)]
    change μ.toMeasure.map ((fun x _ => x) ∘ T) = _
    rw [←Measure.map_map (show Measurable (fun x : X => fun _ : Index I 0 => x) from measurable_pi_lambda _ fun _ => measurable_id) T.measurable,hμ.map_eq]
  | succ n ih =>
    have h := (continuous_continuousPush (amap T (n+1)) (continuous_array_amap T.continuous _)).tendsto
      (weakArrayLaw T d U μ (n+1)) |>.comp (weakArrayLaw_tendsto T d U μ n)
    have he (b : ℕ) : continuousPush (amap T (n+1)) (continuous_array_amap T.continuous _)
        (continuousPush (firstDuplicate T (d b) n) (continuous_firstDuplicate T (d b) n)
          (weakArrayLaw T d U μ n)) =
        continuousPush (firstDuplicate T (d b) n) (continuous_firstDuplicate T (d b) n)
          (weakArrayLaw T d U μ n) := by
      simp only [continuousPush_comp, firstDuplicate_amap]
      rw [←continuousPush_comp (amap T n) (continuous_array_amap T.continuous n)
        (firstDuplicate T (d b) n) (continuous_firstDuplicate T (d b) n),ih]
    exact tendsto_nhds_unique h ((weakArrayLaw_tendsto T d U μ n).congr fun b => (he b).symm)

lemma weakArrayLaw_iterate_invariant (hμ : MeasurePreserving T μ μ) (n m : ℕ) :
    continuousPush (amap (T^[m]) n) (continuous_array_amap (T.continuous.iterate m) n)
      (weakArrayLaw T d U μ n) = weakArrayLaw T d U μ n := by
  apply Subtype.ext
  have h : MeasurePreserving (amap (I := I) T n) (weakArrayLaw T d U μ n : Measure (Arr I X n)) (weakArrayLaw T d U μ n : Measure (Arr I X n)) :=
    ⟨(continuous_array_amap T.continuous n).measurable,
      congrArg Subtype.val (weakArrayLaw_invariant T d U μ hμ n)⟩
  change (weakArrayLaw T d U μ n : Measure (Arr I X n)).map (amap (T^[m]) n) = _
  rw [amap_iterate]
  exact (h.iterate m).map_eq

lemma weakArrayLaw_consistent (hμ : MeasurePreserving T μ μ) (n : ℕ)
    (a : Fin (n+1)) (i : I) :
    continuousPush (plane n a i) (continuous_array_plane n a i) (weakArrayLaw T d U μ (n+1)) =
      weakArrayLaw T d U μ n := by
  induction n with
  | zero =>
    have h := (continuous_continuousPush (plane 0 a i) (continuous_array_plane 0 a i)).tendsto
      (weakArrayLaw T d U μ 1) |>.comp (weakArrayLaw_tendsto T d U μ 0)
    have he (b : ℕ) : continuousPush (plane 0 a i) (continuous_array_plane 0 a i)
        (continuousPush (firstDuplicate T (d b) 0) (continuous_firstDuplicate T (d b) 0)
          (weakArrayLaw T d U μ 0)) = weakArrayLaw T d U μ 0 := by
      have ha : a = 0 := by apply Fin.ext; omega
      subst a
      simpa only [continuousPush_comp,plane_firstDuplicate_zero] using
        weakArrayLaw_iterate_invariant T d U μ hμ 0 (d b i)
    exact tendsto_nhds_unique h (tendsto_const_nhds.congr fun b => (he b).symm)
  | succ n ih =>
    induction a using Fin.cases with
    | zero =>
      have h := (continuous_continuousPush (plane (n+1) 0 i) (continuous_array_plane _ _ _)).tendsto
        (weakArrayLaw T d U μ (n+2)) |>.comp (weakArrayLaw_tendsto T d U μ (n+1))
      have he (b : ℕ) : continuousPush (plane (n+1) 0 i) (continuous_array_plane _ _ _)
          (continuousPush (firstDuplicate T (d b) (n+1)) (continuous_firstDuplicate T (d b) (n+1))
            (weakArrayLaw T d U μ (n+1))) = weakArrayLaw T d U μ (n+1) := by
        simpa only [continuousPush_comp,plane_firstDuplicate_zero] using
          weakArrayLaw_iterate_invariant T d U μ hμ (n+1) (d b i)
      exact tendsto_nhds_unique h (tendsto_const_nhds.congr fun b => (he b).symm)
    | succ a =>
      have h := (continuous_continuousPush (plane (n+1) a.succ i) (continuous_array_plane _ _ _)).tendsto
        (weakArrayLaw T d U μ (n+2)) |>.comp (weakArrayLaw_tendsto T d U μ (n+1))
      have he (b : ℕ) : continuousPush (plane (n+1) a.succ i) (continuous_array_plane _ _ _)
          (continuousPush (firstDuplicate T (d b) (n+1)) (continuous_firstDuplicate T (d b) (n+1))
            (weakArrayLaw T d U μ (n+1))) =
          continuousPush (firstDuplicate T (d b) n) (continuous_firstDuplicate T (d b) n)
            (weakArrayLaw T d U μ n) := by
        simp only [continuousPush_comp,plane_firstDuplicate_succ]
        rw [←continuousPush_comp (plane n a i) (continuous_array_plane n a i)
          (firstDuplicate T (d b) n) (continuous_firstDuplicate T (d b) n),ih a]
      exact tendsto_nhds_unique h ((weakArrayLaw_tendsto T d U μ n).congr fun b => (he b).symm)

lemma weakArrayLaw_proper
    (hproper : ∀ J : Finset I, J ≠ Finset.univ →
      Tendsto (fun b => continuousPush (planes 0 J) (continuous_array_planes 0 J)
        (continuousPush (firstDuplicate T (d b) 0) (continuous_firstDuplicate T (d b) 0)
          (weakArrayLaw T d U μ 0))) U
        (𝓝 (ProbabilityMeasure.pi (fun _ : J => weakArrayLaw T d U μ 0))))
    (n : ℕ) (J : Finset I) (hJ : J ≠ Finset.univ) :
    continuousPush (planes n J) (continuous_array_planes n J) (weakArrayLaw T d U μ (n+1)) =
      ProbabilityMeasure.pi (fun _ : J => weakArrayLaw T d U μ n) := by
  induction n with
  | zero =>
    exact tendsto_nhds_unique
      ((continuous_continuousPush (planes 0 J) (continuous_array_planes 0 J)).tendsto
        _ |>.comp (weakArrayLaw_tendsto T d U μ 0)) (hproper J hJ)
  | succ n ih =>
    have h := (continuous_continuousPush (planes (n+1) J) (continuous_array_planes _ _)).tendsto
      (weakArrayLaw T d U μ (n+2)) |>.comp (weakArrayLaw_tendsto T d U μ (n+1))
    have he (b : ℕ) : continuousPush (planes (n+1) J) (continuous_array_planes _ _)
        (continuousPush (firstDuplicate T (d b) (n+1)) (continuous_firstDuplicate T (d b) (n+1))
          (weakArrayLaw T d U μ (n+1))) =
        ProbabilityMeasure.pi (fun _ : J => continuousPush (firstDuplicate T (d b) n)
          (continuous_firstDuplicate T (d b) n) (weakArrayLaw T d U μ n)) := by
      simp only [continuousPush_comp,planes_firstDuplicate_succ]
      rw [←continuousPush_comp (planes n J) (continuous_array_planes n J)
        (fun z j => firstDuplicate T (d b) n (z j))
        (continuous_pi fun j => (continuous_firstDuplicate T (d b) n).comp (continuous_apply j)),ih]
      exact continuousPush_pi _ (fun _ => continuous_firstDuplicate T (d b) n) _
    have hp := (ProbabilityMeasure.continuous_pi (α := fun _ : J => Arr I X (n+1))).tendsto
      (fun _ : J => weakArrayLaw T d U μ (n+1)) |>.comp
        (tendsto_pi_nhds.mpr (fun _ : J => weakArrayLaw_tendsto T d U μ n))
    exact tendsto_nhds_unique h (hp.congr fun b => (he b).symm)

end ArrayObjects

section
open MeasureTheory Filter Set
open scoped Topology BigOperators
variable {I X : Type*} [Fintype I] [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]

lemma probability_pi_tendsto_of_rectangles (ρ : ℕ → ProbabilityMeasure (I → X))
    (μ : I → ProbabilityMeasure X)
    (h : ∀ s : I → Set X, (∀ i, MeasurableSet (s i)) →
      Tendsto (fun n => (ρ n : Measure (I → X)) (Set.pi Set.univ s)) atTop
        (𝓝 (∏ i, (μ i : Measure X) (s i)))) :
    Tendsto ρ atTop (𝓝 (ProbabilityMeasure.pi μ)) := by
  apply isPiSystem_pi.tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro _ ⟨s,hs,rfl⟩
    exact MeasurableSet.univ_pi fun i => hs i (mem_univ i)
  · intro u hu x hx
    obtain ⟨s,hs,hsub⟩ := isOpen_pi_iff'.mp hu x hx
    refine ⟨Set.pi Set.univ s,⟨s,fun i _ => (hs i).1.measurableSet,rfl⟩,?_,hsub⟩
    exact set_pi_mem_nhds Set.finite_univ fun i _ => (hs i).1.mem_nhds (hs i).2
  · rintro _ ⟨s,hs,rfl⟩
    have hh := h s (fun i => hs i (mem_univ i))
    have he : (∏ i, (μ i : Measure X) (s i)) =
        (ProbabilityMeasure.pi μ : Measure (I → X)) (Set.pi Set.univ s) := by
      exact (Measure.pi_pi _ _).symm
    rw [he] at hh
    exact (ENNReal.tendsto_toNNReal (measure_ne_top _ _)).comp hh
end

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped Topology BigOperators
namespace ArrayObjects
universe u
variable {I : Type u} [Fintype I] [retained15 : DecidableEq I]
    {X : StandardSpace.{u}} [TopologicalSpace X] [retained16 : CompactSpace X] [retained17 : T2Space X]
    [SecondCountableTopology X] [retained18 : MetrizableSpace X] [BorelSpace X]
    (T : X ≃ₜ X) (d : ℕ → I → ℕ) (μ : ProbabilityMeasure X)

include retained15 retained16 retained17 retained18 in
lemma weakArrayLaw_proper_input
    (hrect : ∀ J : Finset I, J ≠ Finset.univ → ∀ s : J → Set X,
      (∀ j, MeasurableSet (s j)) → Tendsto
        (fun b => (μ : Measure X) (⋂ j : J, (T^[d b j]) ⁻¹' s j)) atTop
        (𝓝 (∏ j : J, (μ : Measure X) (s j))))
    (J : Finset I) (hJ : J ≠ Finset.univ) :
    Tendsto (fun b => continuousPush (planes 0 J) (continuous_array_planes 0 J)
      (continuousPush (firstDuplicate T (d b) 0) (continuous_firstDuplicate T (d b) 0)
        (weakArrayLaw T d (Ultrafilter.of atTop) μ 0))) (↑(Ultrafilter.of (atTop : Filter ℕ)))
      (𝓝 (ProbabilityMeasure.pi (fun _ : J => weakArrayLaw T d (Ultrafilter.of atTop) μ 0))) := by
  let _ := retained15
  let _ := retained16
  let _ := retained17
  let _ := retained18
  let ρ : ℕ → ProbabilityMeasure (J → X) := fun b =>
    continuousPush (fun x j => (T^[d b j]) x)
      (continuous_pi fun j => T.continuous.iterate (d b j)) μ
  have hρ : Tendsto ρ atTop (𝓝 (ProbabilityMeasure.pi (fun _ : J => μ))) := by
    apply Rokhlin.probability_pi_tendsto_of_rectangles
    intro s hs
    convert hrect J hJ s hs using 1
    ext b
    change ((μ : Measure X).map (fun x => fun j : J => (T^[d b j]) x)) (Set.pi Set.univ s) = _
    rw [Measure.map_apply (show Measurable (fun x : X => fun j : J => (T^[d b j]) x) from
      (continuous_pi fun j : J => T.continuous.iterate (d b j)).measurable)
      (MeasurableSet.univ_pi hs)]
    congr 1
    ext x
    simp
  have hpush := (continuous_continuousPush
    (fun z : J → X => fun j : J => fun _ : Index I 0 => z j)
    (continuous_pi fun j => continuous_pi fun _ => continuous_apply j)).tendsto
      (ProbabilityMeasure.pi (fun _ : J => μ)) |>.comp hρ
  have he : continuousPush (fun z : J → X => fun j : J => fun _ : Index I 0 => z j)
      (continuous_pi fun j => continuous_pi fun _ => continuous_apply j)
      (ProbabilityMeasure.pi (fun _ : J => μ)) =
      ProbabilityMeasure.pi (fun _ : J => weakArrayLaw T d (Ultrafilter.of atTop) μ 0) := by
    exact continuousPush_pi (fun _ : J => fun x : X => fun _ : Index I 0 => x)
      (fun _ => continuous_pi fun _ => continuous_id) (fun _ => μ)
  rw [he] at hpush
  have he' (b : ℕ) : continuousPush
      (fun z : J → X => fun j : J => fun _ : Index I 0 => z j)
      (continuous_pi fun j => continuous_pi fun _ => continuous_apply j) (ρ b) =
      continuousPush (planes 0 J) (continuous_array_planes 0 J)
        (continuousPush (firstDuplicate T (d b) 0) (continuous_firstDuplicate T (d b) 0)
          (weakArrayLaw T d (Ultrafilter.of atTop) μ 0)) := by
    simp only [ρ,weakArrayLaw,continuousPush_comp]
    rfl
  exact (hpush.congr he').mono_left (Ultrafilter.of_le atTop)

variable (hμ : MeasurePreserving T μ μ)
    (hrect : ∀ J : Finset I, J ≠ Finset.univ → ∀ s : J → Set X,
      (∀ j, MeasurableSet (s j)) → Tendsto
        (fun b => (μ : Measure X) (⋂ j : J, (T^[d b j]) ⁻¹' s j)) atTop
        (𝓝 (∏ j : J, (μ : Measure X) (s j))))

public def weakInitialLaws : InitialLaws I X T.toMeasurableEquiv where
  law n := weakArrayLaw T d (Ultrafilter.of atTop) μ n
  probability _ := inferInstance
  invariant n := ⟨(continuous_array_amap T.continuous n).measurable,
    congrArg Subtype.val (weakArrayLaw_invariant T d (Ultrafilter.of atTop) μ hμ n)⟩
  consistent n a i := congrArg Subtype.val (weakArrayLaw_consistent T d (Ultrafilter.of atTop) μ hμ n a i)
  proper n J hJ := congrArg Subtype.val (weakArrayLaw_proper T d (Ultrafilter.of atTop) μ
    (weakArrayLaw_proper_input T d μ hrect) n J hJ)

lemma weakInitialLaws_zero : ((weakInitialLaws T d μ hμ hrect).law 0).map (zeroEquiv I X) = μ := by
  change ((μ : Measure X).map (fun x _ => x)).map (zeroEquiv I X) = μ
  rw [Measure.map_map (zeroEquiv I X).measurable (show Measurable (fun x : X => fun _ : Index I 0 => x) from measurable_pi_lambda _ fun _ => measurable_id)]
  exact Measure.map_id

lemma weakInitialLaws_correlation (f : I → C(X,ℝ)) (δ : ℝ)
    (hc : ∀ b, δ ≤ ∫ x, ∏ i, f i ((T^[d b i]) x) ∂(μ : Measure X)) :
    δ ≤ ∫ y, ∏ i, f i (zeroEquiv I X (plane 0 0 i y))
      ∂(weakInitialLaws T d μ hμ hrect).law 1 := by
  let F : C(Arr I X 1,ℝ) := ⟨fun y => ∏ i, f i (zeroEquiv I X (plane 0 0 i y)),
    continuous_finsetProd _ (fun i _ => (f i).continuous.comp (continuous_apply _))⟩
  have h := (ProbabilityMeasure.continuous_integral_continuousMap F).tendsto
    (weakArrayLaw T d (Ultrafilter.of atTop) μ 1) |>.comp
      (weakArrayLaw_tendsto T d (Ultrafilter.of atTop) μ 0)
  apply ge_of_tendsto h
  apply Eventually.of_forall
  intro b
  change δ ≤ ∫ y, F y ∂(((μ : Measure X).map (fun x _ => x)).map (firstDuplicate T (d b) 0))
  rw [Measure.map_map (continuous_firstDuplicate T (d b) 0).measurable
    (show Measurable (fun x : X => fun _ : Index I 0 => x) from measurable_pi_lambda _ fun _ => measurable_id),
    integral_map ((continuous_firstDuplicate T (d b) 0).measurable.comp
      (show Measurable (fun x : X => fun _ : Index I 0 => x) from measurable_pi_lambda _ fun _ => measurable_id)).aemeasurable F.continuous.measurable.aestronglyMeasurable]
  exact hc b

include hμ hrect in

lemma compact_zero_entropy_no_witness (hk : 3 ≤ Fintype.card I)
    (hmix : ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n => (μ : Measure X) (A ∩ (T^[n]) ⁻¹' B)) atTop
        (𝓝 ((μ : Measure X) A * (μ : Measure X) B)))
    {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (α : X → A) (hα : Measurable α) (v : A → ℝ)
    (hcenter : ∫ x, v (α x) ∂(μ : Measure X) = 0)
    (hH : Tendsto (fun n : ℕ => Rokhlin.wordEntropy (η := (μ : Measure X))
      (fun m x => α ((T^[m]) x)) n / n) atTop (𝓝 0))
    (i : I) (f : I → C(X,ℝ)) (hb : ∀ j x, |f j x| ≤ 1)
    (hi : ∀ x, f i x = v (α x)) (δ : ℝ) (hδ : 0 < δ)
    (hc : ∀ b, δ ≤ ∫ x, ∏ j, f j ((T^[d b j]) x) ∂(μ : Measure X)) : False := by
  let base := weakInitialLaws T d μ hμ hrect
  have hz := initial_correlation_zero base hk (weakInitialLaws_zero T d μ hμ hrect) hμ hmix
    α hα (fun a => (v a : ℂ)) (by rw [integral_complex_ofReal,hcenter,Complex.ofReal_zero]) hH i
    (fun j x => (f j x : ℂ))
    (fun j => Complex.continuous_ofReal.measurable.comp (f j).continuous.measurable)
    (fun j x => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hb j x)
    (fun x => congrArg Complex.ofReal (hi x))
  have hzR : (∫ y, ∏ j, f j (zeroEquiv I X (plane 0 0 j y)) ∂base.law 1) = 0 := by
    have hh := congrArg Complex.re hz
    simpa only [←Complex.ofReal_prod,integral_complex_ofReal,Complex.ofReal_re,Complex.zero_re] using hh
  have hpos := weakInitialLaws_correlation T d μ hμ hrect f δ hc
  rw [show (weakInitialLaws T d μ hμ hrect) = base from rfl,hzR] at hpos
  exact (not_le_of_gt hδ) hpos
end ArrayObjects

end Rokhlin

end

end OAI


-- ==== Tail.lean ====

namespace OAI

noncomputable section

namespace Rokhlin

section
open MeasureTheory Filter
open scoped Topology BigOperators
variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [TopologicalSpace A] [BorelSpace A]

public def fullShift : (ℤ → A) ≃ₜ (ℤ → A) where
  toFun x q := x (q+1)
  invFun x q := x (q-1)
  left_inv x := by funext q; simp
  right_inv x := by funext q; simp
  continuous_toFun := continuous_pi fun _ => continuous_apply _
  continuous_invFun := continuous_pi fun _ => continuous_apply _

omit [MeasurableSpace A] [BorelSpace A] in
lemma fullShift_iterate (n : ℕ) (x : ℤ → A) (q : ℤ) :
    (fullShift^[n]) x q = x (q+n) := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (fullShift^[n]) x (q+1) = _
    rw [ih]
    congr 1
    push_cast
    ring

public def symbolicCode (T : Ω ≃ᵐ Ω) (a : Ω → A) : Ω → (ℤ → A) :=
  fun x q => a (timeMap T q x)

omit [TopologicalSpace A] [BorelSpace A] in
lemma symbolicCode_measurable (T : Ω ≃ᵐ Ω) (a : Ω → A) (ha : Measurable a) :
    Measurable (symbolicCode T a) := measurable_pi_lambda _ fun q => ha.comp (timeMap_measurable T q)

omit [MeasurableSpace A] [BorelSpace A] in
lemma symbolicCode_time (T : Ω ≃ᵐ Ω) (a : Ω → A) (n : ℕ) (x : Ω) :
    symbolicCode T a (timeMap T n x) = (fullShift^[n]) (symbolicCode T a x) := by
  funext q
  rw [fullShift_iterate]
  exact congrArg a (congrFun (timeMap_add T q n).symm x)

variable [SecondCountableTopology A]
lemma symbolicShift_preserving (μ : Measure Ω) (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (a : Ω → A) (ha : Measurable a) :
    MeasurePreserving fullShift (μ.map (symbolicCode T a)) (μ.map (symbolicCode T a)) := by
  refine ⟨fullShift.continuous.measurable,?_⟩
  rw [Measure.map_map fullShift.continuous.measurable (symbolicCode_measurable T a ha)]
  have he : fullShift ∘ symbolicCode T a = symbolicCode T a ∘ T := by
    funext x
    simpa only [Function.comp_apply,timeMap_nat,Function.iterate_one] using (symbolicCode_time T a 1 x).symm
  rw [he,←Measure.map_map (symbolicCode_measurable T a ha) T.measurable,hT.map_eq]

omit [SecondCountableTopology A] [TopologicalSpace A] [BorelSpace A] in
lemma symbolicCode_preserving (μ : Measure Ω) (T : Ω ≃ᵐ Ω) (a : Ω → A) (ha : Measurable a) :
    MeasurePreserving (symbolicCode T a) μ (μ.map (symbolicCode T a)) :=
  ⟨symbolicCode_measurable T a ha,rfl⟩

lemma symbolicShift_mixing (μ : Measure Ω) (T : Ω ≃ᵐ Ω)
    (hmix : ∀ s t : Set Ω, MeasurableSet s → MeasurableSet t →
      Tendsto (fun n : ℕ => μ (s ∩ (T^[n]) ⁻¹' t)) atTop (𝓝 (μ s*μ t)))
    (a : Ω → A) (ha : Measurable a) :
    ∀ s t : Set (ℤ → A), MeasurableSet s → MeasurableSet t →
      Tendsto (fun n : ℕ => μ.map (symbolicCode T a) (s ∩ (fullShift^[n]) ⁻¹' t)) atTop
        (𝓝 (μ.map (symbolicCode T a) s * μ.map (symbolicCode T a) t)) := by
  intro s t hs ht
  have hc := symbolicCode_measurable T a ha
  have h := hmix (symbolicCode T a ⁻¹' s) (symbolicCode T a ⁻¹' t) (hc hs) (hc ht)
  rw [Measure.map_apply hc hs,Measure.map_apply hc ht]
  convert h using 1
  funext n
  rw [Measure.map_apply hc (hs.inter ((fullShift.continuous.iterate n).measurable ht))]
  congr 1
  ext x
  simp only [Set.mem_preimage,Set.mem_inter_iff]
  rw [←symbolicCode_time,timeMap_nat]

lemma symbolicCode_rectangles {I : Type*} [Fintype I]
    (μ : Measure Ω) (T : Ω ≃ᵐ Ω) (a : Ω → A) (ha : Measurable a)
    (d : I → ℕ) (s : I → Set (ℤ → A)) (hs : ∀ i, MeasurableSet (s i)) :
    μ.map (symbolicCode T a) (⋂ i, (fullShift^[d i]) ⁻¹' s i) =
      μ (⋂ i, (T^[d i]) ⁻¹' (symbolicCode T a ⁻¹' s i)) := by
  rw [Measure.map_apply (symbolicCode_measurable T a ha)
    (MeasurableSet.iInter fun i => (fullShift.continuous.iterate (d i)).measurable (hs i))]
  congr 1
  ext x
  simp only [Set.mem_preimage,Set.mem_iInter]
  simp_rw [←symbolicCode_time,timeMap_nat]

omit [SecondCountableTopology A] [TopologicalSpace A] [BorelSpace A] in
lemma symbolicCode_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (T : Ω ≃ᵐ Ω) (a : Ω → A) (ha : Measurable a)
    (f : (ℤ → A) → E) (hf : AEStronglyMeasurable f (μ.map (symbolicCode T a))) :
    (∫ x, f x ∂μ.map (symbolicCode T a)) = ∫ x, f (symbolicCode T a x) ∂μ :=
  integral_map (symbolicCode_measurable T a ha).aemeasurable hf

variable [Fintype A] [MeasurableSingletonClass A]
lemma symbolicCode_entropy {B : Type*} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω ≃ᵐ Ω) (a : Ω → A) (ha : Measurable a)
    (b : A → B) (n : ℕ) :
    randomEntropy (μ.map (symbolicCode T a)) (fun x : ℤ → A => fun i : Fin n => b ((fullShift^[i.val]) x 0)) =
      randomEntropy μ (fun x => fun i : Fin n => b (a (timeMap T i.val x))) := by
  let : IsProbabilityMeasure (μ.map (symbolicCode T a)) := (fun mapMeasurable => (Measure.isProbabilityMeasure_map_iff mapMeasurable).mpr inferInstance) (symbolicCode_measurable T a ha).aemeasurable
  have hb : Measurable (fun x : ℤ → A => fun i : Fin n => b ((fullShift^[i.val]) x 0)) :=
    measurable_pi_lambda _ fun i => (measurable_of_finite b).comp
      ((measurable_pi_apply 0).comp (fullShift.continuous.iterate i.val).measurable)
  have h := randomEntropy_measurePreserving μ (μ.map (symbolicCode T a))
    (symbolicCode_preserving μ T a ha) _ hb
  simpa [Function.comp_def,fullShift_iterate,symbolicCode] using h.symm
end

section
open MeasureTheory Filter TopologicalSpace
open scoped Topology BigOperators
variable {Ω : Type*} {I : Type} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]

theorem finite_alphabet_no_witness (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (hmix : ∀ s t : Set Ω, MeasurableSet s → MeasurableSet t →
      Tendsto (fun n : ℕ => μ (s ∩ (T^[n]) ⁻¹' t)) atTop (𝓝 (μ s*μ t)))
    (hk : 3 ≤ Fintype.card I) (d : ℕ → I → ℕ)
    (hrect : ∀ J : Finset I, J ≠ Finset.univ → ∀ s : J → Set Ω,
      (∀ j, MeasurableSet (s j)) → Tendsto
        (fun r => μ (⋂ j : J, (T^[d r j]) ⁻¹' s j)) atTop
        (𝓝 (∏ j : J, μ (s j))))
    {A B : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (a : Ω → A) (ha : Measurable a) (b : A → B)
    (v : B → ℝ) (hcenter : ∫ x, v (b (a x)) ∂μ = 0)
    (hH : Tendsto (fun n : ℕ => randomEntropy μ
        (fun x => fun i : Fin n => b (a ((T^[i.val]) x))) / n) atTop (𝓝 0))
    (i : I) (f : I → A → ℝ) (hb : ∀ j z, |f j z| ≤ 1)
    (hi : ∀ z, f i z = v (b z)) (δ : ℝ) (hδ : 0 < δ)
    (hc : ∀ r, δ ≤ ∫ x, ∏ j, f j (a ((T^[d r j]) x)) ∂μ) : False := by
  let X : ArrayObjects.StandardSpace := ⟨ℤ → A,inferInstance,inferInstance,inferInstance⟩
  let C : Ω → X := symbolicCode T a
  have hC : Measurable C := symbolicCode_measurable T a ha
  let : IsProbabilityMeasure (μ.map C) := (fun mapMeasurable => (Measure.isProbabilityMeasure_map_iff mapMeasurable).mpr inferInstance) hC.aemeasurable
  let ν : ProbabilityMeasure X := ⟨μ.map C,inferInstance⟩
  let S : X ≃ₜ X := fullShift
  let F : I → C(X,ℝ) := fun j => ⟨fun x => f j (x 0),
    (continuous_of_discreteTopology (f := f j)).comp (continuous_apply 0)⟩
  have hp : MeasurePreserving S ν ν := symbolicShift_preserving μ T hT a ha
  have hr : ∀ J : Finset I, J ≠ Finset.univ → ∀ s : J → Set X,
      (∀ j, MeasurableSet (s j)) → Tendsto
        (fun r => (ν : Measure X) (⋂ j : J, (S^[d r j]) ⁻¹' s j)) atTop
        (𝓝 (∏ j : J, (ν : Measure X) (s j))) := by
    intro J hJ s hs
    have hh := hrect J hJ (fun j => C ⁻¹' s j) (fun j => hC (hs j))
    convert hh using 1
    · funext r
      exact symbolicCode_rectangles μ T a ha _ s hs
    · congr 1
      apply Finset.prod_congr rfl
      intro j _
      exact Measure.map_apply hC (hs j)
  have hctr : ∫ x : X, v (b (x 0)) ∂(ν : Measure X) = 0 := by
    change (∫ x : ℤ → A, v (b (x 0)) ∂μ.map C) = 0
    have hm : AEStronglyMeasurable (fun x : ℤ → A => v (b (x 0))) (μ.map C) :=
      (((measurable_of_finite v).comp ((measurable_of_finite b).comp (measurable_pi_apply 0))).aestronglyMeasurable)
    rw [integral_map hC.aemeasurable hm]
    change (∫ x, v (b (a (timeMap T 0 x))) ∂μ) = 0
    simpa only [timeMap_zero,id_eq] using hcenter
  have hent : Tendsto (fun n : ℕ => wordEntropy (η := (ν : Measure X))
      (fun m x => b ((S^[m]) x 0)) n / n) atTop (𝓝 0) := by
    convert hH using 1
    funext n
    congr 1
    change randomEntropy (μ.map C) (fun x => fun j : Fin n => b ((S^[j.val]) x 0)) = _
    simpa only [timeMap_nat] using symbolicCode_entropy μ T a ha b n
  apply ArrayObjects.compact_zero_entropy_no_witness S d ν hp hr hk
    (symbolicShift_mixing μ T hmix a ha) (fun x => b (x 0))
    ((measurable_of_finite b).comp (measurable_pi_apply 0)) v hctr hent i F
    (fun j x => hb j (x 0)) (fun x => hi (x 0)) δ hδ
  intro r
  change δ ≤ ∫ x : X, ∏ j, f j ((S^[d r j]) x 0) ∂μ.map C
  have hm : AEStronglyMeasurable (fun x : X => ∏ j, f j ((S^[d r j]) x 0)) (μ.map C) := by
    apply Continuous.aestronglyMeasurable
    exact continuous_finsetProd Finset.univ fun j _ =>
      (continuous_of_discreteTopology (f := f j)).comp
        ((continuous_apply 0).comp (S.continuous.iterate (d r j)))
  rw [integral_map hC.aemeasurable hm]
  convert hc r using 1
  apply integral_congr_ae
  filter_upwards with x
  apply Finset.prod_congr rfl
  intro j _
  change f j ((fullShift^[d r j]) (symbolicCode T a x) 0) = _
  rw [fullShift_iterate,zero_add]
  change f j (a (timeMap T (d r j) x)) = _
  rw [timeMap_nat]
end

section
open Filter
open scoped Topology
lemma exists_signed_subsequence {x : ℕ → ℝ} (hx : ¬Tendsto x atTop (𝓝 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ σ : ℝ, |σ| = 1 ∧ ∃ u : ℕ → ℕ,
      StrictMono u ∧ ∀ n, ε ≤ σ*x (u n) := by
  have hh : ¬∀ ε > (0:ℝ), ∀ᶠ n in atTop, |x n| < ε := by
    intro h
    apply hx
    exact Metric.tendsto_nhds.mpr (by simpa only [Real.dist_eq,sub_zero] using h)
  push Not at hh
  obtain ⟨ε,hε,he⟩ := hh
  have hf : ∃ᶠ n in atTop, ε ≤ x n ∨ x n ≤ -ε := by
    simpa only [not_lt,le_abs,le_neg] using he
  rcases frequently_or_distrib.mp hf with hp | hn
  · obtain ⟨u,hu,hp⟩ := extraction_of_frequently_atTop hp
    exact ⟨ε,hε,1,by norm_num,u,hu,fun n => by simpa using hp n⟩
  · obtain ⟨u,hu,hn⟩ := extraction_of_frequently_atTop hn
    exact ⟨ε,hε,-1,by norm_num,u,hu,fun n => by have := hn n; linarith⟩
end

section
open MeasureTheory Filter
open scoped Topology BigOperators
variable {Ω : Type*} {I : Type} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]

lemma prod_sign_one (i : I) (σ : ℝ) (z : I → ℝ) :
    (∏ j, (if j=i then σ else 1)*z j) = σ*∏ j, z j := by
  rw [Finset.prod_mul_distrib]
  simp

theorem finite_alphabet_correlation_zero (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (hmix : ∀ s t : Set Ω, MeasurableSet s → MeasurableSet t →
      Tendsto (fun n : ℕ => μ (s ∩ (T^[n]) ⁻¹' t)) atTop (𝓝 (μ s*μ t)))
    (hk : 3 ≤ Fintype.card I) (d : ℕ → I → ℕ)
    (hrect : ∀ J : Finset I, J ≠ Finset.univ → ∀ s : J → Set Ω,
      (∀ j, MeasurableSet (s j)) → Tendsto
        (fun r => μ (⋂ j : J, (T^[d r j]) ⁻¹' s j)) atTop
        (𝓝 (∏ j : J, μ (s j))))
    {A B : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (a : Ω → A) (ha : Measurable a) (b : A → B)
    (v : B → ℝ) (hcenter : ∫ x, v (b (a x)) ∂μ = 0)
    (hH : Tendsto (fun n : ℕ => randomEntropy μ
        (fun x => fun i : Fin n => b (a ((T^[i.val]) x))) / n) atTop (𝓝 0))
    (i : I) (f : I → A → ℝ) (hb : ∀ j z, |f j z| ≤ 1) (hi : ∀ z, f i z = v (b z)) :
    Tendsto (fun r => ∫ x, ∏ j, f j (a ((T^[d r j]) x)) ∂μ) atTop (𝓝 0) := by
  by_contra hn
  obtain ⟨δ,hδ,σ,hσ,u,hu,hpos⟩ := exists_signed_subsequence hn
  let F : I → A → ℝ := fun j z => (if j=i then σ else 1)*f j z
  apply finite_alphabet_no_witness μ T hT hmix hk (fun r => d (u r))
    (fun J hJ s hs => (hrect J hJ s hs).comp hu.tendsto_atTop) a ha b
    (fun z => σ*v z) ?_ hH i F ?_ ?_ δ hδ ?_
  · rw [integral_const_mul,hcenter,mul_zero]
  · intro j z
    dsimp [F]
    rw [abs_mul]
    split_ifs <;> simpa only [hσ,abs_one,one_mul] using hb j z
  · intro z
    simp [F,hi]
  · intro r
    change δ ≤ ∫ x, ∏ j, (if j=i then σ else 1)*f j (a ((T^[d (u r) j]) x)) ∂μ
    simp_rw [prod_sign_one]
    rw [integral_const_mul]
    exact hpos r
end

section
open MeasureTheory Filter
open scoped Topology
variable {Ω A B : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]

public abbrev observableProcess (T : Ω ≃ᵐ Ω) (a : Ω → A) : ℤ → Ω → A :=
  fun q x => a (timeMap T q x)

public abbrev observableTail (T : Ω ≃ᵐ Ω) (a : Ω → A) : MeasurableSpace Ω :=
  processTail μ (observableProcess T a)

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] [MeasurableSpace A] [IsProbabilityMeasure μ] in
lemma observableProcess_translate (T : Ω ≃ᵐ Ω) (a : Ω → A) (s t : ℤ) (x : Ω) :
    observableProcess T a (s+t) x = observableProcess T a s (timeMap T t x) := by
  exact congrArg a (congrFun (timeMap_add T s t) x)

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] [IsProbabilityMeasure μ] in
lemma observableProcess_measurable (T : Ω ≃ᵐ Ω) (a : Ω → A) (ha : Measurable a) (q : ℤ) :
    Measurable (observableProcess T a q) := ha.comp (timeMap_measurable T q)

theorem finite_tail_entropy_zero (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (a : Ω → A) (ha : Measurable a) (b : Ω → B) (hb : Measurable[observableTail μ T a] b) :
    Tendsto (fun n : ℕ => randomEntropy μ (fun x => fun i : Fin n => b ((T^[i.val]) x)) / n)
      atTop (𝓝 0) := by
  have hbm : Measurable b := hb.mono (processTail_le μ _) le_rfl
  have hh := tail_process_entropy_zero μ (timeMap T) (timeMap_preserving μ T hT)
    (observableProcess T a) (observableProcess_measurable T a ha) (observableProcess_translate T a)
    (observableProcess T b) (observableProcess_measurable T b hbm) (observableProcess_translate T b)
    (fun t s => measurable_tail_translate μ (timeMap T) (timeMap_preserving μ T hT)
      (observableProcess T a) (observableProcess_translate T a) b hb s t)
  change Tendsto (fun n : ℕ => randomEntropy μ (fun x => fun i : Fin n => b (timeMap T (0+(i.val:ℤ)) x)) / n) atTop (𝓝 0) at hh
  simpa only [zero_add,timeMap_nat] using hh
end

section
open MeasureTheory Filter
open scoped Topology BigOperators
variable {Ω : Type*} {I A B : Type} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]
    [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [TopologicalSpace B] [DiscreteTopology B] [BorelSpace B]

theorem tail_finite_correlation_zero (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (hmix : ∀ s t : Set Ω, MeasurableSet s → MeasurableSet t →
      Tendsto (fun n : ℕ => μ (s ∩ (T^[n]) ⁻¹' t)) atTop (𝓝 (μ s*μ t)))
    (hk : 3 ≤ Fintype.card I) (d : ℕ → I → ℕ)
    (hrect : ∀ J : Finset I, J ≠ Finset.univ → ∀ s : J → Set Ω,
      (∀ j, MeasurableSet (s j)) → Tendsto
        (fun r => μ (⋂ j : J, (T^[d r j]) ⁻¹' s j)) atTop
        (𝓝 (∏ j : J, μ (s j))))
    (a : Ω → A) (ha : Measurable a) (b : Ω → B)
    (hb : Measurable[observableTail μ T a] b) (v : B → ℝ)
    (hc : ∫ x, v (b x) ∂μ = 0) (hv : ∀ z, |v z| ≤ 1)
    (i : I) (f : I → A → ℝ) (hf : ∀ j z, |f j z| ≤ 1) :
    Tendsto (fun r => ∫ x, ∏ j, if j=i then v (b ((T^[d r j]) x))
      else f j (a ((T^[d r j]) x)) ∂μ) atTop (𝓝 0) := by
  have hbm : Measurable b := hb.mono (processTail_le μ _) le_rfl
  exact finite_alphabet_correlation_zero μ T hT hmix hk d hrect
    (fun x => (a x,b x)) (ha.prodMk hbm) Prod.snd v hc
    (finite_tail_entropy_zero μ T hT a ha b hb) i
    (fun j z => if j=i then v z.2 else f j z.1)
    (fun j z => by split_ifs; exact hv _; exact hf _ _) (fun _ => if_pos rfl)
end

section
open MeasureTheory Filter
open scoped Topology BigOperators
variable {Ω : Type*} {I A : Type} [m₀ : MeasurableSpace Ω] [Fintype I] [DecidableEq I]

lemma prod_replace_one (i : I) (v : ℝ) (f : I → ℝ) :
    (∏ j, if j=i then v else f j) = v * ∏ j ∈ Finset.univ.erase i, f j := by
  rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  rw [if_pos rfl]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [if_neg (Finset.ne_of_mem_erase hj)]

lemma prod_replace_dep (i : I) (v f : I → ℝ) :
    (∏ j, if j=i then v j else f j) = v i * ∏ j ∈ Finset.univ.erase i, f j := by
  rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ i),if_pos rfl]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [if_neg (Finset.ne_of_mem_erase hj)]

lemma integral_comp_preserving (μ : Measure Ω) (U : Ω → Ω) (hU : MeasurePreserving U μ μ)
    (f : Ω → ℝ) (hf : Measurable f) : (∫ x, f (U x) ∂μ) = ∫ x, f x ∂μ := by
  have h := integral_map (μ := μ) hU.measurable.aemeasurable
    (hf.aestronglyMeasurable (μ := Measure.map U μ))
  simpa only [hU.map_eq] using h.symm

lemma integral_mean_interval (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : Ω → ℝ) (hg : Measurable g) (hb : ∀ x, g x ∈ Set.Icc (0:ℝ) 1) :
    (∫ x, g x ∂μ) ∈ Set.Icc (0:ℝ) 1 := by
  have hi : Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]; exact (hb x).2)
  exact ⟨integral_nonneg fun x => (hb x).1, by
    simpa using integral_mono hi (integrable_const (1:ℝ)) (fun x => (hb x).2)⟩

lemma centered_pairing_distance (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : Ω → Ω) (hU : MeasurePreserving U μ μ)
    (g s w : Ω → ℝ) (hg : Measurable g) (hs : Measurable s) (hw : Measurable w)
    (hgb : ∀ x, g x ∈ Set.Icc (0:ℝ) 1) (hsb : ∀ x, s x ∈ Set.Icc (0:ℝ) 1)
    (hwb : ∀ x, |w x| ≤ 1) :
    |(∫ x, (g (U x)-∫ y, g y ∂μ)*w x ∂μ) -
      (∫ x, (s (U x)-∫ y, s y ∂μ)*w x ∂μ)| ≤ 2*∫ x, |s x-g x| ∂μ := by
  have bound {v : Ω → ℝ} (hv : Measurable v) (hb : ∀ x, |v x| ≤ 1) : Integrable v μ :=
    Integrable.of_bound hv.aestronglyMeasurable 1 (Eventually.of_forall fun x => by simpa using hb x)
  have hg1 x : |g x| ≤ 1 := by rw [abs_of_nonneg (hgb x).1]; exact (hgb x).2
  have hs1 x : |s x| ≤ 1 := by rw [abs_of_nonneg (hsb x).1]; exact (hsb x).2
  have hgi := bound hg hg1
  have hsi := bound hs hs1
  have hgm := integral_mean_interval μ g hg hgb
  have hsm := integral_mean_interval μ s hs hsb
  have cg x : |g (U x)-∫ y, g y ∂μ| ≤ 1 := abs_le.mpr ⟨by have := (hgb (U x)).1; linarith [hgm.2],by have := (hgb (U x)).2; linarith [hgm.1]⟩
  have cs x : |s (U x)-∫ y, s y ∂μ| ≤ 1 := abs_le.mpr ⟨by have := (hsb (U x)).1; linarith [hsm.2],by have := (hsb (U x)).2; linarith [hsm.1]⟩
  have hgp : Integrable (fun x => (g (U x)-∫ y, g y ∂μ)*w x) μ := bound (((hg.comp hU.measurable).sub measurable_const).mul hw)
    (fun x => by rw [abs_mul]; exact (fun leftBound rightNonneg rightBound => (mul_le_of_le_one_left rightNonneg leftBound).trans rightBound) (cg x) (abs_nonneg _) (hwb x))
  have hsp : Integrable (fun x => (s (U x)-∫ y, s y ∂μ)*w x) μ := bound (((hs.comp hU.measurable).sub measurable_const).mul hw)
    (fun x => by rw [abs_mul]; exact (fun leftBound rightNonneg rightBound => (mul_le_of_le_one_left rightNonneg leftBound).trans rightBound) (cs x) (abs_nonneg _) (hwb x))
  rw [←integral_sub hgp hsp]
  have hiabs : Integrable (fun x => |s x-g x|) μ := (hsi.sub hgi).abs
  have hiU : Integrable (fun x => |s (U x)-g (U x)|) μ := hU.integrable_comp_of_integrable hiabs
  have hmean : |(∫ y, s y ∂μ)-(∫ y, g y ∂μ)| ≤ ∫ y, |s y-g y| ∂μ := by
    rw [←integral_sub hsi hgi]
    exact abs_integral_le_integral_abs
  calc
    _ ≤ ∫ x, |(g (U x)-∫ y, g y ∂μ)*w x-(s (U x)-∫ y, s y ∂μ)*w x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, (|s (U x)-g (U x)|+|(∫ y, s y ∂μ)-(∫ y, g y ∂μ)|) ∂μ := by
      apply integral_mono (hgp.sub hsp).abs (hiU.add (integrable_const _))
      intro x
      calc
        _ = |(g (U x)-s (U x))+((∫ y, s y ∂μ)-(∫ y, g y ∂μ))| * |w x| := by simp only [Pi.sub_apply]; rw [←abs_mul]; congr 1; ring
        _ ≤ |(g (U x)-s (U x))+((∫ y, s y ∂μ)-(∫ y, g y ∂μ))| := mul_le_of_le_one_right (abs_nonneg _) (hwb x)
        _ ≤ _ := by simpa only [Pi.add_apply,Pi.sub_apply,Function.comp_apply,abs_sub_comm] using abs_add_le (g (U x)-s (U x)) ((∫ y, s y ∂μ)-(∫ y, g y ∂μ))
    _ = (∫ x, |s x-g x| ∂μ)+|(∫ y, s y ∂μ)-(∫ y, g y ∂μ)| := by
      rw [integral_add hiU (integrable_const _),integral_comp_preserving μ U hU (fun x => |s x-g x|) (hs.sub hg).abs]
      simp
    _ ≤ _ := by linarith

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]

theorem tail_correlation_zero (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (hmix : ∀ s t : Set Ω, MeasurableSet s → MeasurableSet t →
      Tendsto (fun n : ℕ => μ (s ∩ (T^[n]) ⁻¹' t)) atTop (𝓝 (μ s*μ t)))
    (hk : 3 ≤ Fintype.card I) (d : ℕ → I → ℕ)
    (hrect : ∀ J : Finset I, J ≠ Finset.univ → ∀ s : J → Set Ω,
      (∀ j, MeasurableSet (s j)) → Tendsto
        (fun r => μ (⋂ j : J, (T^[d r j]) ⁻¹' s j)) atTop
        (𝓝 (∏ j : J, μ (s j))))
    (a : Ω → A) (ha : Measurable a) (g : Ω → ℝ)
    (hg : Measurable[observableTail μ T a] g) (hgb : ∀ x, g x ∈ Set.Icc (0:ℝ) 1)
    (i : I) (f : I → A → ℝ) (hf : ∀ j z, |f j z| ≤ 1) :
    Tendsto (fun r => ∫ x, (g ((T^[d r i]) x)-∫ y, g y ∂μ) *
      ∏ j ∈ Finset.univ.erase i, f j (a ((T^[d r j]) x)) ∂μ) atTop (𝓝 0) := by
  let m := observableTail μ T a
  have hm : m ≤ m₀ := processTail_le (m₀ := m₀) μ _
  let : MeasurableSpace Ω := m₀
  have hgm : Measurable g := hg.mono hm le_rfl
  let w r x := ∏ j ∈ Finset.univ.erase i, f j (a ((T^[d r j]) x))
  have hwm r : Measurable (w r) := Finset.measurable_prod _ (fun j _ =>
    (measurable_of_finite (f j)).comp (ha.comp (T.measurable.iterate _)))
  have hwb r x : |w r x| ≤ 1 := by
    dsimp [w]
    rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun j _ => hf j _)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨s,hs,hsapprox⟩ := exists_simple_interval_approx μ m hm g hg hgb (ε/4) (by positivity)
  let : MeasurableSpace Ω := m
  let B := ↥s.range
  let b : Ω → B := fun x => ⟨s x,s.mem_range_self x⟩
  have hbm : Measurable[m] b := s.measurable.subtype_mk
  have hsm : Measurable[m₀] (fun x => s x) := s.measurable.mono hm le_rfl
  have hsrange : ∀ z ∈ s.range, z ∈ Set.Icc (0:ℝ) 1 := SimpleFunc.forall_mem_range.mpr hs
  let : MeasurableSpace Ω := m₀
  let : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  let : Nonempty B := ⟨b (Classical.arbitrary Ω)⟩
  let v : B → ℝ := fun z => z.val-∫ x, s x ∂μ
  have hmean := integral_mean_interval μ s hsm hs
  have hv z : |v z| ≤ 1 := by
    have hz := hsrange z.val z.property
    dsimp [v]
    exact abs_le.mpr ⟨by linarith [hmean.2,hz.1],by linarith [hmean.1,hz.2]⟩
  have hc : ∫ x, v (b x) ∂μ = 0 := by
    change (∫ x, s x-(∫ y, s y ∂μ) ∂μ) = 0
    have hi : Integrable (fun x => s x) μ := Integrable.of_bound hsm.aestronglyMeasurable 1
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hs x).1]; exact (hs x).2)
    rw [integral_sub hi (integrable_const _)]
    simp
  have ht := tail_finite_correlation_zero μ T hT hmix hk d hrect a ha b hbm v hc hv i f hf
  have ht' : Tendsto (fun r => ∫ x, (s ((T^[d r i]) x)-∫ y, s y ∂μ)*w r x ∂μ) atTop (𝓝 0) := by
    simpa only [prod_replace_dep,b,v,w] using ht
  have he := ht'.eventually (Metric.ball_mem_nhds (0:ℝ) (by positivity : 0 < ε/2))
  filter_upwards [he] with r hr
  change dist (∫ x, (g ((T^[d r i]) x)-∫ y, g y ∂μ)*w r x ∂μ) 0 < ε
  rw [Real.dist_eq,sub_zero]
  have hd := centered_pairing_distance μ (T^[d r i]) (hT.iterate _) g s (w r) hgm hsm (hwm r) hgb hs (hwb r)
  have hr' : |∫ x, (s ((T^[d r i]) x)-∫ y, s y ∂μ)*w r x ∂μ| < ε/2 := by
    simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hr
  have htri := abs_add_le
    ((∫ x, (g ((T^[d r i]) x)-∫ y, g y ∂μ)*w r x ∂μ) -
      (∫ x, (s ((T^[d r i]) x)-∫ y, s y ∂μ)*w r x ∂μ))
    (∫ x, (s ((T^[d r i]) x)-∫ y, s y ∂μ)*w r x ∂μ)
  rw [sub_add_cancel] at htri
  linarith
end

section
open MeasureTheory Filter
open scoped Topology BigOperators
variable {Ω : Type*} {I A : Type} [m₀ : MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    [retained19 : Fintype A] [retained20 : Nonempty A] [MeasurableSpace A] [retained21 : MeasurableSingletonClass A]
    [retained22 : TopologicalSpace A] [retained23 : DiscreteTopology A] [retained24 : BorelSpace A]

include m₀ retained19 retained20 retained21 retained22 retained23 retained24 in
lemma processPast_coord (F : ℤ → Ω → A) {q t : ℤ} (h : q < t) :
    Measurable[processPast F t] (F q) := by
  let _ := m₀
  let _ := retained19
  let _ := retained20
  let _ := retained21
  let _ := retained22
  let _ := retained23
  let _ := retained24
  apply measurable_iff_comap_le.mpr
  rw [processPast_eq_generators]
  exact le_iSup_of_le ⟨q,h⟩ le_rfl

lemma real_integrable_bound (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) (C : ℝ) (hb : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x)

theorem remote_last_replacement (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (d : ℕ → I → ℕ) (i : I) (hremote : ∀ r j, j ≠ i → d r j+r < d r i)
    (a : Ω → A) (ha : Measurable a) (f : I → A → ℝ)
    (hf : ∀ j z, f j z ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun r => ∫ x,
      (f i (a ((T^[d r i]) x)) - clippedConditional μ (observableTail μ T a) (fun y => f i (a y)) ((T^[d r i]) x)) *
      ∏ j ∈ Finset.univ.erase i, f j (a ((T^[d r j]) x)) ∂μ) atTop (𝓝 0) := by
  let F := observableProcess T a
  let m (n : ℕ) := processPast F (-(n:ℤ))
  have hm n : m n ≤ m₀ := processPast_le F (observableProcess_measurable T a ha) _
  have hanti : Antitone m := fun n l h => processPast_mono F (by omega)
  let w r x := ∏ j ∈ Finset.univ.erase i, f j (F ((d r j:ℤ)-(d r i:ℤ)) x)
  have hw r : Measurable[m r] (w r) := by
    apply Finset.measurable_prod
    intro j hj
    apply (measurable_of_finite (f j)).comp
    apply processPast_coord
    have hh := hremote r j (Finset.ne_of_mem_erase hj)
    omega
  have hwb r x : |w r x| ≤ 1 := by
    dsimp [w]
    rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun j _ => by
      rw [abs_of_nonneg (hf j _).1]; exact (hf j _).2)
  have hfm : Measurable (fun x => f i (a x)) := (measurable_of_finite _).comp ha
  have hfb x : |f i (a x)| ≤ 1 := by rw [abs_of_nonneg (hf i _).1]; exact (hf i _).2
  have hflp : MemLp (fun x => f i (a x)) 2 μ := MemLp.of_bound hfm.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hfb x)
  have hrep := integral_tail_replacement μ m hm hanti id tendsto_id _ hflp w hw hwb
  let g := clippedConditional μ (observableTail μ T a) (fun x => f i (a x))
  have hgm : Measurable g := (clippedConditional_measurable μ _ _).mono (processTail_le μ _) le_rfl
  have hgae : g =ᵐ[μ] μ[(fun x => f i (a x)) | observableTail μ T a] :=
    clippedConditional_ae μ _ _ (Eventually.of_forall fun x => hf i (a x))
  have he r : (∫ x, (f i (a x)-g x)*w r x ∂μ) =
      ∫ x, (f i (a x)-μ[(fun x => f i (a x)) | observableTail μ T a] x)*w r x ∂μ := by
    apply integral_congr_ae
    filter_upwards [hgae] with x hx
    rw [hx]
  have ht : Tendsto (fun r => ∫ x, (f i (a x)-g x)*w r x ∂μ) atTop (𝓝 0) := by
    simpa only [he] using hrep
  convert ht using 1
  funext r
  have hwm : Measurable (w r) := (hw r).mono (hm r) le_rfl
  have hi := integral_comp_preserving μ (T^[d r i]) (hT.iterate (d r i)) (fun x => (f i (a x)-g x)*w r x) ((hfm.sub hgm).mul hwm)
  rw [←hi]
  apply integral_congr_ae
  filter_upwards with x
  change (_-g ((T^[d r i]) x))*_ = (_-g ((T^[d r i]) x))*_
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  dsimp [w,F,observableProcess]
  rw [←timeMap_nat T (d r i)]
  symm
  change f j (a ((timeMap T ((d r j:ℤ)-(d r i:ℤ)) ∘ timeMap T (d r i)) x)) = _
  rw [←timeMap_add,sub_add_cancel,timeMap_nat]
end

open MeasureTheory Filter
open scoped Topology BigOperators
variable {Ω : Type*} {I A : Type} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]

theorem last_centered_correlation_zero (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (hmix : ∀ s t : Set Ω, MeasurableSet s → MeasurableSet t →
      Tendsto (fun n : ℕ => μ (s ∩ (T^[n]) ⁻¹' t)) atTop (𝓝 (μ s*μ t)))
    (hk : 3 ≤ Fintype.card I) (d : ℕ → I → ℕ)
    (hrect : ∀ J : Finset I, J ≠ Finset.univ → ∀ s : J → Set Ω,
      (∀ j, MeasurableSet (s j)) → Tendsto
        (fun r => μ (⋂ j : J, (T^[d r j]) ⁻¹' s j)) atTop
        (𝓝 (∏ j : J, μ (s j))))
    (i : I) (hremote : ∀ r j, j ≠ i → d r j+r < d r i)
    (a : Ω → A) (ha : Measurable a) (f : I → A → ℝ)
    (hf : ∀ j z, f j z ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun r => ∫ x, (f i (a ((T^[d r i]) x))-∫ y, f i (a y) ∂μ) *
      ∏ j ∈ Finset.univ.erase i, f j (a ((T^[d r j]) x)) ∂μ) atTop (𝓝 0) := by
  let g := clippedConditional μ (observableTail μ T a) (fun y => f i (a y))
  have hg : Measurable[observableTail μ T a] g := clippedConditional_measurable μ _ _
  have hgb x : g x ∈ Set.Icc (0:ℝ) 1 := clippedConditional_bounds μ _ _ x
  have hgm : Measurable g := hg.mono (processTail_le μ _) le_rfl
  have hf1 j z : |f j z| ≤ 1 := by rw [abs_of_nonneg (hf j z).1]; exact (hf j z).2
  have hc : (∫ x, g x ∂μ) = ∫ x, f i (a x) ∂μ :=
    clippedConditional_mean μ _ (processTail_le μ _) _ (Eventually.of_forall fun x => hf i (a x))
  have htail := tail_correlation_zero μ T hT hmix hk d hrect a ha g hg hgb i f hf1
  have hrep := remote_last_replacement μ T hT d i hremote a ha f hf
  have ht := hrep.add htail
  rw [add_zero] at ht
  convert ht using 1
  funext r
  let w x := ∏ j ∈ Finset.univ.erase i, f j (a ((T^[d r j]) x))
  have hwm : Measurable w := Finset.measurable_prod _ fun j _ =>
    (measurable_of_finite _).comp (ha.comp (T.measurable.iterate _))
  have hw x : |w x| ≤ 1 := by
    dsimp [w]
    rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun j _ => hf1 j _)
  have hfm : Measurable (fun x => f i (a ((T^[d r i]) x))) :=
    (measurable_of_finite _).comp (ha.comp (T.measurable.iterate _))
  have hi1 : Integrable (fun x => (f i (a ((T^[d r i]) x))-g ((T^[d r i]) x))*w x) μ := by
    apply real_integrable_bound μ ((hfm.sub (hgm.comp (T.measurable.iterate _))).mul hwm) 1
    intro x
    simp only [Pi.mul_apply,Pi.sub_apply,Function.comp_apply]
    rw [abs_mul]
    apply (fun leftBound rightNonneg rightBound => (mul_le_of_le_one_left rightNonneg leftBound).trans rightBound) _ (abs_nonneg _) (hw x)
    exact abs_le.mpr ⟨by linarith [(hf i (a ((T^[d r i]) x))).1,(hgb ((T^[d r i]) x)).2],
      by linarith [(hf i (a ((T^[d r i]) x))).2,(hgb ((T^[d r i]) x)).1]⟩
  have hmean := integral_mean_interval μ g hgm hgb
  have hi2 : Integrable (fun x => (g ((T^[d r i]) x)-∫ y, g y ∂μ)*w x) μ := by
    apply real_integrable_bound μ (((hgm.comp (T.measurable.iterate _)).sub measurable_const).mul hwm) 1
    intro x
    simp only [Pi.mul_apply,Pi.sub_apply,Function.comp_apply]
    rw [abs_mul]
    apply (fun leftBound rightNonneg rightBound => (mul_le_of_le_one_left rightNonneg leftBound).trans rightBound) _ (abs_nonneg _) (hw x)
    exact abs_le.mpr ⟨by linarith [(hgb ((T^[d r i]) x)).1,hmean.2],
      by linarith [(hgb ((T^[d r i]) x)).2,hmean.1]⟩
  change (∫ x, (_-_)*w x ∂μ) = (∫ x, _*w x ∂μ)+(∫ x, _*w x ∂μ)
  rw [←integral_add hi1 hi2]
  apply integral_congr_ae
  filter_upwards with x
  simp only [hc]
  ring

end Rokhlin

end

end OAI


-- ==== Main.lean ====

namespace OAI

noncomputable section

namespace Rokhlin

section
open MeasureTheory Filter
open scoped Topology BigOperators
variable {Ω : Type*} [MeasurableSpace Ω]

public def Spaced {k : ℕ} (d : ℕ → Fin k → ℕ) : Prop :=
  ∀ r i j, i < j → d r i+r < d r j

public def SequentialMixing (μ : Measure Ω) (T : Ω ≃ᵐ Ω) (k : ℕ) : Prop :=
  ∀ d : ℕ → Fin k → ℕ, Spaced d → ∀ A : Fin k → Set Ω,
    (∀ i, MeasurableSet (A i)) → Tendsto
      (fun r => μ (⋂ i, (T^[d r i]) ⁻¹' A i)) atTop (𝓝 (∏ i, μ (A i)))

lemma proper_rectangles_of_induction (μ : Measure Ω) (T : Ω ≃ᵐ Ω) {k : ℕ}
    (ih : ∀ n < k, SequentialMixing μ T n) (d : ℕ → Fin k → ℕ) (hd : Spaced d) :
    ∀ J : Finset (Fin k), J ≠ Finset.univ → ∀ s : J → Set Ω,
      (∀ j, MeasurableSet (s j)) → Tendsto
        (fun r => μ (⋂ j : J, (T^[d r j]) ⁻¹' s j)) atTop
        (𝓝 (∏ j : J, μ (s j))) := by
  intro J hJ s hs
  have hcard : J.card < k := by
    simpa only [Finset.card_univ,Fintype.card_fin] using Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ J,hJ⟩)
  let e : Fin J.card ≃o J := J.orderIsoOfFin rfl
  have he : Spaced (fun r i => d r (e i)) := by
    intro r i j hij
    exact hd r _ _ (e.strictMono hij)
  have ht := ih J.card hcard _ he (fun i => s (e i)) (fun i => hs (e i))
  have hi r : (⋂ i : Fin J.card, (T^[d r (e i)]) ⁻¹' s (e i)) = ⋂ j : J, (T^[d r j]) ⁻¹' s j :=
    e.surjective.iInter_comp (fun j : J => (T^[d r j]) ⁻¹' s j)
  have hp : (∏ i : Fin J.card, μ (s (e i))) = ∏ j : J, μ (s j) := e.toEquiv.prod_comp (fun j : J => μ (s j))
  simpa only [hi,hp] using ht

lemma sequential_zero (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω ≃ᵐ Ω) :
    SequentialMixing μ T 0 := by
  intro d hd A hA
  simp

lemma sequential_one (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω ≃ᵐ Ω)
    (hT : MeasurePreserving T μ μ) : SequentialMixing μ T 1 := by
  intro d hd A hA
  have he r : μ (⋂ i, (T^[d r i]) ⁻¹' A i) = μ (A 0) := by
    have he : (⋂ i : Fin 1, (T^[d r i]) ⁻¹' A i) = (T^[d r 0]) ⁻¹' A 0 := by
      ext x
      simp
    rw [he]
    exact (hT.iterate _).measure_preimage (hA 0).nullMeasurableSet
  simpa only [he,Fin.prod_univ_one] using (tendsto_const_nhds (x := μ (A 0)))

lemma shifted_pair (μ : Measure Ω) (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (s t : Set Ω) (hs : MeasurableSet s) (ht : MeasurableSet t) (a b : ℕ) (hab : a ≤ b) :
    μ ((T^[a]) ⁻¹' s ∩ (T^[b]) ⁻¹' t) = μ (s ∩ (T^[b-a]) ⁻¹' t) := by
  have he : (T^[a]) ⁻¹' s ∩ (T^[b]) ⁻¹' t = (T^[a]) ⁻¹' (s ∩ (T^[b-a]) ⁻¹' t) := by
    rw [Set.preimage_inter,←Set.preimage_comp,←Function.iterate_add]
    rw [Nat.sub_add_cancel hab]
  rw [he]
  exact (hT.iterate a).measure_preimage (hs.inter (ht.preimage (T.measurable.iterate _))).nullMeasurableSet

lemma sequential_two (μ : Measure Ω) (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (hmix : ∀ s t : Set Ω, MeasurableSet s → MeasurableSet t →
      Tendsto (fun n : ℕ => μ (s ∩ (T^[n]) ⁻¹' t)) atTop (𝓝 (μ s*μ t))) :
    SequentialMixing μ T 2 := by
  intro d hd A hA
  have hb r : d r 0 ≤ d r 1 := by have := hd r 0 1 (by decide); omega
  have hc : Tendsto (fun r => d r 1-d r 0) atTop atTop := by
    apply tendsto_atTop_mono (fun r => Nat.le_of_lt ?_) tendsto_id
    have hh := hd r 0 1 (by decide)
    change r < d r 1-d r 0
    omega
  have ht := (hmix (A 0) (A 1) (hA 0) (hA 1)).comp hc
  change Tendsto (fun r => μ (A 0 ∩ (T^[d r 1-d r 0]) ⁻¹' A 1)) atTop (𝓝 (μ (A 0)*μ (A 1))) at ht
  have he r : (⋂ i : Fin 2, (T^[d r i]) ⁻¹' A i) =
      (T^[d r 0]) ⁻¹' A 0 ∩ (T^[d r 1]) ⁻¹' A 1 := by
    ext x
    simp [Fin.forall_fin_two]
  simpa only [he,Fin.prod_univ_two,shifted_pair μ T hT _ _ (hA 0) (hA 1) _ _ (hb _),Function.comp_apply] using ht
end

section
open MeasureTheory Filter
open scoped Topology BigOperators
variable {Ω I : Type*} [retained25 : MeasurableSpace Ω] [Fintype I]

public def setIndicator (s : Set Ω) (x : Ω) : ℝ := by classical exact if x ∈ s then 1 else 0
include retained25 in
lemma setIndicator_bounds (s : Set Ω) (x : Ω) : setIndicator s x ∈ Set.Icc (0:ℝ) 1 := by
  let _ := retained25
  unfold setIndicator
  split_ifs <;> norm_num
lemma setIndicator_measurable {s : Set Ω} (hs : MeasurableSet s) : Measurable (setIndicator s) := by
  exact Measurable.ite hs measurable_const measurable_const
include retained25 in
lemma prod_setIndicator (s : I → Set Ω) (x : Ω) :
    (∏ i, setIndicator (s i) x) = setIndicator (⋂ i, s i) x := by
  let _ := retained25
  classical
  by_cases hx : x ∈ ⋂ i, s i
  · have hmem i : x ∈ s i := Set.mem_iInter.mp hx i
    simp [setIndicator,hx,hmem]
  · have hn : ∃ i, x ∉ s i := by simpa only [Set.mem_iInter,not_forall] using hx
    obtain ⟨i,hi⟩ := hn
    rw [setIndicator,if_neg hx]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [setIndicator,hi])
lemma integral_setIndicator (μ : Measure Ω) {s : Set Ω} (hs : MeasurableSet s) :
    (∫ x, setIndicator s x ∂μ) = (μ s).toReal := by
  have he : setIndicator s = s.indicator (1 : Ω → ℝ) := by
    funext x
    simp [setIndicator,Set.indicator]
  rw [he]
  exact integral_indicator_one hs
lemma integral_prod_setIndicator (μ : Measure Ω) (s : I → Set Ω) (hs : ∀ i, MeasurableSet (s i)) :
    (∫ x, ∏ i, setIndicator (s i) x ∂μ) = (μ (⋂ i, s i)).toReal := by
  simp_rw [prod_setIndicator]
  exact integral_setIndicator μ (MeasurableSet.iInter hs)
include retained25 in
lemma setIndicator_preimage (s : Set Ω) (U : Ω → Ω) (x : Ω) :
    setIndicator s (U x) = setIndicator (U ⁻¹' s) x := by
  let _ := retained25
  rfl
end

section
open MeasureTheory Filter
open scoped Topology BigOperators ENNReal
variable {Ω : Type*} [MeasurableSpace Ω]

lemma sequential_step (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (hmix : ∀ s t : Set Ω, MeasurableSet s → MeasurableSet t →
      Tendsto (fun n : ℕ => μ (s ∩ (T^[n]) ⁻¹' t)) atTop (𝓝 (μ s*μ t)))
    {k : ℕ} (hk : 3 ≤ k) (ih : ∀ n < k, SequentialMixing μ T n) : SequentialMixing μ T k := by
  classical
  intro d hd S hS
  let i : Fin k := ⟨k-1,by omega⟩
  have hremote r j (hj : j ≠ i) : d r j+r < d r i := by
    apply hd r j i
    have hne : j.val ≠ k-1 := fun h => hj (Fin.ext h)
    have := j.isLt
    change j.val < k-1
    omega
  let a : Ω → (Fin k → Bool) := fun x j => if x ∈ S j then true else false
  have ha : Measurable a := measurable_pi_lambda _ fun j =>
    Measurable.ite (hS j) measurable_const measurable_const
  let f : Fin k → (Fin k → Bool) → ℝ := fun j z => if z j then 1 else 0
  have hf j z : f j z ∈ Set.Icc (0:ℝ) 1 := by dsimp [f]; split_ifs <;> norm_num
  have hfa j x : f j (a x) = setIndicator (S j) x := by
    by_cases hx : x ∈ S j <;> simp [f,a,setIndicator,hx]
  have hrect := proper_rectangles_of_induction μ T ih d hd
  have ht := last_centered_correlation_zero μ T hT hmix (by simpa using hk) d hrect i hremote a ha f hf
  simp_rw [hfa] at ht
  rw [integral_setIndicator μ (hS i)] at ht
  let J : Finset (Fin k) := Finset.univ.erase i
  have hJ : J ≠ Finset.univ := by
    intro h
    have : i ∈ J := h ▸ Finset.mem_univ i
    exact Finset.notMem_erase i Finset.univ this
  have hp := hrect J hJ (fun j => S j) (fun j => hS j)
  have hpR := (ENNReal.continuousAt_toReal (show (∏ j : J, μ (S j)) ≠ ∞ from ENNReal.prod_ne_top (fun _ _ => measure_ne_top μ _))).tendsto.comp hp
  let w r x := ∏ j ∈ J, setIndicator (S j) ((T^[d r j]) x)
  have hwmeas r : Measurable (w r) := Finset.measurable_prod _ fun j _ =>
    (setIndicator_measurable (hS j)).comp (T.measurable.iterate _)
  have hwb r x : |w r x| ≤ 1 := by
    dsimp [w]
    rw [Finset.abs_prod]
    apply Finset.prod_le_one (fun _ _ => abs_nonneg _)
    intro j hj
    have hh := setIndicator_bounds (S j) ((T^[d r j]) x)
    rw [abs_of_nonneg hh.1]
    exact hh.2
  have hwi r : Integrable (w r) μ := real_integrable_bound μ (hwmeas r) 1 (hwb r)
  have hew r : (∫ x, w r x ∂μ) = (μ (⋂ j : J, (T^[d r j]) ⁻¹' S j)).toReal := by
    have he : w r = fun x => ∏ j : J, setIndicator (S j) ((T^[d r j]) x) := by
      funext x
      exact (Finset.prod_coe_sort J (fun j => setIndicator (S j) ((T^[d r j]) x))).symm
    rw [he]
    simp_rw [setIndicator_preimage]
    exact integral_prod_setIndicator μ _ (fun j => (hS j).preimage (T.measurable.iterate _))
  have hpR' : Tendsto (fun r => ∫ x, w r x ∂μ) atTop (𝓝 (∏ j ∈ J, (μ (S j)).toReal)) := by
    change Tendsto (fun r => (μ (⋂ j : J, (T^[d r j]) ⁻¹' S j)).toReal) atTop
      (𝓝 ((∏ j : J, μ (S j)).toReal)) at hpR
    rw [ENNReal.toReal_prod,Finset.prod_coe_sort J (fun j => (μ (S j)).toReal)] at hpR
    simpa only [hew] using hpR
  have hwhole r : (∫ x, ∏ j, setIndicator (S j) ((T^[d r j]) x) ∂μ) =
      (μ (⋂ j, (T^[d r j]) ⁻¹' S j)).toReal := by
    simp_rw [setIndicator_preimage]
    exact integral_prod_setIndicator μ _ (fun j => (hS j).preimage (T.measurable.iterate _))
  have hsplit r : (∫ x, (setIndicator (S i) ((T^[d r i]) x)-(μ (S i)).toReal)*w r x ∂μ) =
      (μ (⋂ j, (T^[d r j]) ⁻¹' S j)).toReal - (μ (S i)).toReal*(∫ x, w r x ∂μ) := by
    have hi : Integrable (fun x => setIndicator (S i) ((T^[d r i]) x)*w r x) μ := by
      apply real_integrable_bound μ (((setIndicator_measurable (hS i)).comp (T.measurable.iterate _)).mul (hwmeas r)) 1
      intro x
      change |setIndicator (S i) ((T^[d r i]) x)*w r x| ≤ 1
      rw [abs_mul]
      apply (fun leftBound rightNonneg rightBound => (mul_le_of_le_one_left rightNonneg leftBound).trans rightBound) _ (abs_nonneg _) (hwb r x)
      have hh := setIndicator_bounds (S i) ((T^[d r i]) x)
      rw [abs_of_nonneg hh.1]
      exact hh.2
    simp_rw [sub_mul]
    rw [integral_sub hi ((hwi r).const_mul _),integral_const_mul]
    congr 1
    rw [←hwhole]
    apply integral_congr_ae
    filter_upwards with x
    exact Finset.mul_prod_erase Finset.univ (fun j => setIndicator (S j) ((T^[d r j]) x)) (Finset.mem_univ i)
  change Tendsto (fun r => ∫ x, (setIndicator (S i) ((T^[d r i]) x)-(μ (S i)).toReal)*w r x ∂μ) atTop (𝓝 0) at ht
  simp_rw [hsplit] at ht
  have hconst : Tendsto (fun _ : ℕ => (μ (S i)).toReal) atTop (𝓝 ((μ (S i)).toReal)) := tendsto_const_nhds
  have hsum := ht.add (hconst.mul hpR')
  change Tendsto (fun r => ((μ (⋂ j, (T^[d r j]) ⁻¹' S j)).toReal -
    (μ (S i)).toReal*(∫ x, w r x ∂μ))+(μ (S i)).toReal*(∫ x, w r x ∂μ)) atTop
    (𝓝 (0+(μ (S i)).toReal*(∏ j ∈ J, (μ (S j)).toReal))) at hsum
  simp only [sub_add_cancel,zero_add] at hsum
  have hprod : (μ (S i)).toReal*(∏ j ∈ J, (μ (S j)).toReal) = (∏ j, μ (S j)).toReal := by
    rw [ENNReal.toReal_prod]
    exact Finset.mul_prod_erase Finset.univ (fun j => (μ (S j)).toReal) (Finset.mem_univ i)
  rw [hprod] at hsum
  exact (ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top μ _) (ENNReal.prod_ne_top (fun _ _ => measure_ne_top μ _))).mp hsum

theorem sequential_mixing_all (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (hmix : ∀ s t : Set Ω, MeasurableSet s → MeasurableSet t →
      Tendsto (fun n : ℕ => μ (s ∩ (T^[n]) ⁻¹' t)) atTop (𝓝 (μ s*μ t))) :
    ∀ k, SequentialMixing μ T k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : 3 ≤ k
    · exact sequential_step μ T hT hmix hk ih
    · interval_cases k
      · exact sequential_zero μ T
      · exact sequential_one μ T hT
      · exact sequential_two μ T hT hmix
end

section
open MeasureTheory Filter
open scoped Topology BigOperators
variable {Ω : Type*} [MeasurableSpace Ω]

lemma layoutTime_gap_bound {k : ℕ} (g : Fin (k-1) → ℕ+) (i j : Fin k) (hij : i<j) :
    ∃ q : Fin (k-1), layoutTime g i+(g q:ℕ) ≤ layoutTime g j := by
  classical
  let q : Fin (k-1) := ⟨i.val,by have := j.isLt; have := hij; omega⟩
  let s : Finset (Fin (k-1)) := Finset.univ.filter (fun t => t.val < i.val)
  let t : Finset (Fin (k-1)) := Finset.univ.filter (fun t => t.val < j.val)
  have hqs : q ∉ s := by simp [s,q]
  have hsub : insert q s ⊆ t := by
    intro l hl
    rcases Finset.mem_insert.mp hl with h | h
    · subst l; simpa [t,q] using hij
    · have hl := (Finset.mem_filter.mp h).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_trans hl hij⟩
  refine ⟨q,?_⟩
  have hei : layoutTime g i = ∑ l ∈ s, (g l:ℕ) := by simp [layoutTime,s,Finset.sum_filter]
  have hej : layoutTime g j = ∑ l ∈ t, (g l:ℕ) := by simp [layoutTime,t,Finset.sum_filter]
  rw [hei,hej,add_comm,←Finset.sum_insert (f := fun l => (g l:ℕ)) hqs]
  exact Finset.sum_le_sum_of_subset hsub

lemma mixing_nat_of_IsMixing (μ : Measure Ω) (T : Ω ≃ᵐ Ω) (h : IsMixing μ T) :
    ∀ s t : Set Ω, MeasurableSet s → MeasurableSet t →
      Tendsto (fun n : ℕ => μ (s ∩ (T^[n]) ⁻¹' t)) atTop (𝓝 (μ s*μ t)) := by
  intro s t hs ht
  have hc : Tendsto (fun n : ℕ => (n:ℤ)) atTop (comap Int.natAbs atTop) := by
    rw [tendsto_comap_iff]
    change Tendsto (fun n : ℕ => Int.natAbs (n:ℤ)) atTop atTop
    exact tendsto_id
  have hh := (h s t hs ht).comp hc
  change Tendsto (fun n : ℕ => μ (s ∩ timeMap T (n:ℤ) ⁻¹' t)) atTop (𝓝 (μ s*μ t)) at hh
  simpa only [timeMap_nat] using hh

lemma mixingOfOrder_of_sequential (μ : Measure Ω) (T : Ω ≃ᵐ Ω) (k : ℕ)
    (hseq : SequentialMixing μ T k) : MixingOfOrder μ T k := by
  classical
  intro A hA
  by_contra hn
  have hbad : ∃ s : Set ENNReal, s ∈ 𝓝 (∏ i, μ (A i)) ∧
      ¬∀ᶠ g : Fin (k-1) → ℕ+ in atTop,
        μ (⋂ i, timeMap T (layoutTime g i : ℤ) ⁻¹' A i) ∈ s := by
    rw [Filter.tendsto_def] at hn
    push Not at hn
    obtain ⟨s,hs,hout⟩ := hn
    exact ⟨s,hs,hout⟩
  obtain ⟨s,hs,hbad⟩ := hbad
  have hex (r : ℕ) : ∃ g : Fin (k-1) → ℕ+, (∀ j, r < (g j:ℕ)) ∧
      μ (⋂ i, timeMap T (layoutTime g i : ℤ) ⁻¹' A i) ∉ s := by
    have hfreq : ∃ᶠ g : Fin (k-1) → ℕ+ in atTop,
        μ (⋂ i, timeMap T (layoutTime g i : ℤ) ⁻¹' A i) ∉ s := Filter.not_eventually.mp hbad
    obtain ⟨g,hg,hout⟩ := frequently_atTop.1 hfreq (fun _ => (⟨r+1,by omega⟩ : ℕ+))
    exact ⟨g,fun j => by have := hg j; change r+1 ≤ (g j:ℕ) at this; omega,hout⟩
  choose g hg hout using hex
  let d r i := layoutTime (g r) i
  have hd : Spaced d := by
    intro r i j hij
    obtain ⟨q,hq⟩ := layoutTime_gap_bound (g r) i j hij
    have hh := hg r q
    dsimp [d]
    omega
  have ht := hseq d hd A hA
  have he := ht.eventually hs
  obtain ⟨r,hr⟩ := he.exists
  apply hout r
  change μ (⋂ i, (T^[layoutTime (g r) i]) ⁻¹' A i) ∈ s at hr
  simpa only [timeMap_nat] using hr
end

open MeasureTheory Filter
variable {Ω : Type*} [MeasurableSpace Ω]

theorem mixing_all_finite_orders (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω ≃ᵐ Ω) (h_pres : MeasurePreserving T μ μ) (h_mix : IsMixing μ T) :
    ∀ k : ℕ, 3 ≤ k → MixingOfOrder μ T k := by
  intro k _
  exact mixingOfOrder_of_sequential μ T k
    (sequential_mixing_all μ T h_pres (mixing_nat_of_IsMixing μ T h_mix) k)

end Rokhlin

end

end OAI


namespace OAI.RokhlinBridge
open scoped Classical Topology ENNReal
public def m4 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (T : Ω ≃ᵐ Ω), MeasureTheory.MeasurePreserving T μ μ → OAI.Rokhlin.IsMixing μ T → ∀ k : ℕ, 3 ≤ k → OAI.Rokhlin.MixingOfOrder μ T k
end OAI.RokhlinBridge

section
namespace OMA.R_wp_rokhlin_s_R3_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.RokhlinBridge.m4
def H2 : Prop := OAI.RokhlinBridge.m1 → OAI.RokhlinBridge.m2 → OAI.RokhlinBridge.m3 → OAI.RokhlinBridge.m4 → ∀ (X : Type) [MeasurableSpace X] (μ : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure μ] (T : X ≃ᵐ X), MeasureTheory.MeasurePreserving T μ μ → (∀ A B : Set X, MeasurableSet A → MeasurableSet B → Filter.Tendsto (fun n : ℕ => μ ((⇑T)^[n] ⁻¹' A ∩ B)) Filter.atTop (nhds (μ A * μ B))) → ∀ A B C : Set X, MeasurableSet A → MeasurableSet B → MeasurableSet C → Filter.Tendsto (fun p : ℕ × ℕ => μ (A ∩ (⇑T)^[p.1] ⁻¹' B ∩ (⇑T)^[p.1 + p.2] ⁻¹' C)) Filter.atTop (nhds (μ A * μ B * μ C))
theorem main : H1 → H2 → OMA.R_wp_rokhlin_s_R3_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 => h a0 a1 a2 hk
end OMA.R_wp_rokhlin_s_R3_H2_R1_H2_R1_H2_R1
end
