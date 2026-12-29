import OMAReductions.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1
/-! Source: https://github.com/agerko1729/hilbert-16-uniform (0BSD) & rkirov/jordan_pick (Apache-2.0); skeleton R_A (v2[2..3]) of wp-hilbert-s-sixteenth-problem. -/
section -- module Hilbert16.Rolle.JetDomain
noncomputable section
open Set Function Filter Topology
namespace Hilbert16
variable {E Z A B C X Y P : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
public def regularZeros (f : A → B) : Set A :=
  {x | f x = 0 ∧ Bijective (fderiv ℝ f x)}
public structure JetDomain (D : Domain E) (h : E → Z) : Prop where
  analytic : AnalyticOnNhd ℝ h D.U
  margins : ∀ i, RationalJet h (ContinuousLinearMap.id ℝ E) D.U (D.g i)
  finite : ∀ {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (π : A →L[ℝ] E) (f : A → B), JetPoly h π f → (π ⁻¹' D.U ∩ regularZeros f).Finite
variable {h : E → Z} {π : A →L[ℝ] E} {D : Domain E} {S : Set A} {f : A → B}
namespace RationalJet
theorem congr (hf : RationalJet h π S f) {g : A → B} (he : EqOn f g S) :
    RationalJet h π S g := by
  obtain ⟨a, b, ha, hb, hh⟩ := hf
  exact ⟨a, b, ha, hb, fun x hx => by rw [← he hx]; exact hh x hx⟩
theorem analytic (hf : RationalJet h π S f) {U : Set E} (hu : AnalyticOnNhd ℝ h U)
    (hs : IsOpen S) (hm : MapsTo π S U) : AnalyticOnNhd ℝ f S := by
  obtain ⟨a, b, ha, hb, he⟩ := hf
  intro x hx
  refine (((hb.analytic hu _ (hm hx)).inv (he x hx).1).smul (ha.analytic hu _ (hm hx))).congr ?_
  filter_upwards [hs.eventually_mem hx] with y hy
  change (b y)⁻¹ • a y = f y
  rw [← (he y hy).2, inv_smul_smul₀ (he y hy).1]
theorem smul {g : A → ℝ} (hg : RationalJet h π S g) (hf : RationalJet h π S f) :
    RationalJet h π S (fun x => g x • f x) :=
  bilin (ContinuousLinearMap.lsmul ℝ ℝ) hg hf
theorem clmComp {f : A → C →L[ℝ] X} {g : A → B →L[ℝ] C}
    (hf : RationalJet h π S f) (hg : RationalJet h π S g) :
    RationalJet h π S (fun x => (f x).comp (g x)) :=
  bilin (ContinuousLinearMap.compL ℝ B C X) hf hg
theorem clmProd {f : A → B →L[ℝ] C} {g : A → B →L[ℝ] X}
    (hf : RationalJet h π S f) (hg : RationalJet h π S g) :
    RationalJet h π S (fun x => (f x).prod (g x)) := by
  let i := ContinuousLinearMap.inl ℝ C X
  let j := ContinuousLinearMap.inr ℝ C X
  apply (((JetPoly.const i).rational.clmComp hf).add
    ((JetPoly.const j).rational.clmComp hg)).congr
  intro x _
  ext u <;> simp [i, j]
theorem det {f : A → B →L[ℝ] B} (hf : RationalJet h π S f) :
    RationalJet h π S (fun z => determinant (f z)) := by
  classical
  let b := Module.finBasis ℝ B
  have heq (z : A) : determinant (f z) = (LinearMap.toMatrix b b (f z).toLinearMap).det :=
    (LinearMap.det_toMatrix b _).symm
  have hsum {ι : Type} (s : Finset ι) {g : ι → A → ℝ}
      (hg : ∀ i, RationalJet h π S (g i)) :
      RationalJet h π S (fun x => ∑ i ∈ s, g i x) := by
    induction s using Finset.induction_on with
    | empty => exact (JetPoly.const 0).rational
    | insert i s h ih => simpa [Finset.sum_insert h] using (hg i).add ih
  have hprod {ι : Type} (s : Finset ι) {g : ι → A → ℝ}
      (hg : ∀ i, RationalJet h π S (g i)) :
      RationalJet h π S (fun x => ∏ i ∈ s, g i x) := by
    induction s using Finset.induction_on with
    | empty => exact (JetPoly.const 1).rational
    | insert i s h ih => simpa [Finset.prod_insert h] using (hg i).smul ih
  simp_rw [heq, Matrix.det_apply', LinearMap.toMatrix_apply]
  apply hsum
  intro σ
  apply smul (JetPoly.const _).rational
  apply hprod
  intro i
  exact linear (LinearMap.toContinuousLinearMap (b.coord (σ i)))
    (linear (ContinuousLinearMap.apply ℝ B (b i)) hf)
end RationalJet
section Substitution
variable {U : Set E} {V : Set A} {q : X →L[ℝ] A} {g : X → Y}
  (hu : AnalyticOnNhd ℝ h U) (hv : IsOpen V) (hm : MapsTo π V U) (hf : RationalJet h π V f)
include hu hv hm hf in
theorem Jet.substitute {j : A → C} (hj : Jet f j) : RationalJet h π V j := by
  induction hj with
  | base => exact hf
  | next hj hj' =>
    exact hj'.diff hu hv hm (fun x hx => (hj.analytic (hf.analytic hu hv hm) x hx).differentiableAt)
include hu hv hm hf in
theorem JetPoly.substitute (hg : JetPoly f q g) : RationalJet h (π.comp q) (q ⁻¹' V) g := by
  induction hg with
  | leaf hj => exact (hj.substitute hu hv hm hf).pull q
  | const b => exact (JetPoly.const b).rational
  | var => exact JetPoly.var.rational
  | add _ _ hi hj => exact hi.add hj
  | linear u _ hi => exact hi.linear u
  | bilin u _ _ hi hj => exact hi.bilin u hj
include hu hv hm hf in
theorem RationalJet.substitute {W : Set X} (hg : RationalJet f q W g) (hw : MapsTo q W V) :
    RationalJet h (π.comp q) W g := by
  obtain ⟨a,b,ha,hb,he⟩ := hg
  have hs : W ⊆ q ⁻¹' V := hw
  have ha' := (ha.substitute hu hv hm hf).mono hs
  have hb' := (hb.substitute hu hv hm hf).mono hs
  exact ((hb'.inv (fun x hx => (he x hx).1)).smul ha').congr fun x hx => by
    change (b x)⁻¹ • a x = g x
    rw [← (he x hx).2, inv_smul_smul₀ (he x hx).1]
end Substitution
namespace JetDomain
variable (J : JetDomain D h)
include J in
theorem rational_finite (hf : RationalJet h π S f)
    (hs : IsOpen S) (hm : MapsTo π S D.U) : (S ∩ regularZeros f).Finite := by
  have ha := hf.analytic J.analytic hs hm
  obtain ⟨p, b, hp, hb, he⟩ := hf
  refine (J.finite π p hp).subset ?_
  rintro x ⟨hx, h0, hi⟩
  have heq : p =ᶠ[𝓝 x] fun y => b y • f y :=
    (hs.eventually_mem hx).mono fun y hy => (he y hy).2.symm
  have hd := ((hb.analytic J.analytic x (hm hx)).differentiableAt.hasFDerivAt.fun_smul
      (ha x hx).differentiableAt.hasFDerivAt).congr_of_eventuallyEq heq
  have hd' : fderiv ℝ p x = b x • fderiv ℝ f x := by
    rw [hd.fderiv, h0]
    ext u
    simp
  refine ⟨hm hx, by rw [← (he x hx).2, h0, smul_zero], ?_⟩
  rw [hd']
  refine ⟨fun _ _ hxy => hi.1 (smul_right_injective B (he x hx).1 hxy), ?_⟩
  intro y
  obtain ⟨u, hu⟩ := hi.2 ((b x)⁻¹ • y)
  exact ⟨u, by simp [hu, (he x hx).1]⟩
include J in
theorem finiteRegularSystems {G : Datum P X Y} {q : P × X →L[ℝ] E}
    (hg : G.Presentation h q D.U) : G.FiniteRegularSystems := by
  intro M N T _ _ _ _ _ _ _ _ _ _ F hd hi
  obtain ⟨u, _, _, hr⟩ := hg.derived hd
  let i := ContinuousLinearMap.inr ℝ M N
  have hfin := J.rational_finite (hr.eqn.pull i) (F.dom.isOpen.preimage i.continuous)
    (fun _ hz => hr.maps hz)
  refine (hfin.image i).subset ?_
  rintro ⟨p, x⟩ hx
  have he : p = 0 := Subsingleton.elim _ _
  subst p
  refine ⟨x, ⟨hx.1, hx.2, ?_⟩, rfl⟩
  change Bijective (fderiv ℝ (fun z => F.f (0,z)) x)
  rw [← jac_eq (F.analytic _ hx.1)]
  exact hi 0 x hx
include J in
theorem finite_components {D' : Domain A} (hm : MapsTo π D'.U D.U)
    (hg : ∀ i, RationalJet h π D'.U (D'.g i)) (hf : RationalJet h π D'.U f)
    (hi : ∀ x ∈ D'.U, f x = 0 → Surjective (fderiv ℝ f x)) :
    Finite (ConnectedComponents {x // x ∈ D'.U ∧ f x = 0}) := by
  let p := ContinuousLinearMap.snd ℝ ℝ A
  let G : Datum ℝ A B := ⟨D'.pull p p.analyticAt, f ∘ p,
    fun z hz => (hf.analytic J.analytic D'.isOpen hm _ hz).comp (p.analyticAt _)⟩
  have hp : G.Presentation h (π.comp p) D.U :=
    ⟨J.analytic, fun _ hz => hm hz, hf.pull p, fun i => (hg i).pull p⟩
  have hG : G.FullRank := by
    intro z x hx
    rw [jac_eq (G.analytic _ hx.1)]
    exact hi x hx.1 hx.2
  obtain ⟨n, hn⟩ := G.counting_principle hG (J.finiteRegularSystems hp)
  exact ENat.card_lt_top.mp ((hn 0).trans_lt (ENat.natCast_lt_top n))
end JetDomain
end Hilbert16
end
end -- module Hilbert16.Rolle.JetDomain
section -- module Hilbert16.Rolle.Curve
noncomputable section
open Set Function Filter Topology
namespace Hilbert16
variable {X Y E Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
theorem injective_on_curve {U : Set X} (hU : IsOpen U) {f : X → Y} {g : X → ℝ}
    (hf : AnalyticOnNhd ℝ f U) (hg : AnalyticOnNhd ℝ g U)
    (hi : ∀ x ∈ U, f x = 0 → Bijective ((fderiv ℝ f x).prod (fderiv ℝ g x)))
    {x y : {x // x ∈ U ∧ f x = 0}} (hc : ConnectedComponents.mk x = ConnectedComponents.mk y)
    (he : g x.val = g y.val) : x = y := by
  let W : Set (ℝ × X) := Prod.snd ⁻¹' U
  let F : ℝ × X → Y × ℝ := fun z => (f z.2, g z.2 - z.1)
  have hw : IsOpen W := hU.preimage continuous_snd
  have hF : ∀ z ∈ W, ContDiffAt ℝ 1 F z := by
    intro z hz
    exact (((hf _ hz).comp analyticAt_snd).prod
      (((hg _ hz).comp analyticAt_snd).sub analyticAt_fst)).contDiffAt
  have hj : ∀ z ∈ {z | z ∈ W ∧ F z = 0},
      Bijective (fderiv ℝ (fun x => F (z.1,x)) z.2) := by
    intro z hz
    have hd := ((hf _ hz.1).differentiableAt.hasFDerivAt.prodMk
      ((hg _ hz.1).differentiableAt.hasFDerivAt.sub_const z.1)).fderiv
    change Bijective (fderiv ℝ (fun x => (f x, g x - z.1)) z.2)
    rw [hd]
    exact hi _ hz.1 (congrArg Prod.fst hz.2)
  let j : {x // x ∈ U ∧ f x = 0} → {z // z ∈ W ∧ F z = 0} :=
    fun x => ⟨(g x.val, x.val), x.property.1, Prod.ext x.property.2 (sub_self _)⟩
  have hjc : Continuous j := by
    have h : Continuous (fun x : {x // x ∈ U ∧ f x = 0} => g x.val) :=
      continuous_iff_continuousAt.mpr fun x =>
        (hg _ x.property.1).continuousAt.comp continuous_subtype_val.continuousAt
    exact (h.prodMk continuous_subtype_val).subtype_mk _
  have hxy : j x ∈ connectedComponent (j y) :=
    hjc.image_connectedComponent_subset y (mem_image_of_mem j (ConnectedComponents.coe_eq_coe'.mp hc))
  have h := regular_curve_injective hw hF hj (j x) (j y)
    (ConnectedComponents.coe_eq_coe'.mpr hxy) he
  exact Subtype.ext (congrArg (fun z => z.val.2) h)
omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem prod_row_scale (A : X →L[ℝ] Y) (l : X →L[ℝ] ℝ) {c : ℝ} (hc : c ≠ 0)
    (hb : Bijective (A.prod l)) : Bijective (A.prod (c • l)) := by
  constructor
  · intro x y h
    apply hb.1
    have h₁ : A x = A y := congrArg Prod.fst h
    have h₂ : c * l x = c * l y := congrArg Prod.snd h
    exact Prod.ext h₁ (mul_left_cancel₀ hc h₂)
  · rintro ⟨y, t⟩
    obtain ⟨x, hx⟩ := hb.2 (y, c⁻¹ * t)
    have h₁ : A x = y := congrArg Prod.fst hx
    refine ⟨x, Prod.ext h₁ ?_⟩
    change c * l x = t
    rw [show l x = c⁻¹ * t from congrArg Prod.snd hx, mul_inv_cancel_left₀ hc]
/-- A fixed level of a first integral has finitely many transverse
intersections with the equations rational in jets. -/
theorem JetDomain.finite_transverse {D : Domain E} {h : E → Z} (J : JetDomain D h)
    {π : X →L[ℝ] E} {f : X → Y} {g : X → ℝ} {l : X → X →L[ℝ] ℝ}
    (hf : RationalJet h π (π ⁻¹' D.U) f) (hl : RationalJet h π (π ⁻¹' D.U) l)
    (hg : AnalyticOnNhd ℝ g (π ⁻¹' D.U))
    (hd : ∀ x ∈ π ⁻¹' D.U, ∃ c : ℝ, c ≠ 0 ∧ fderiv ℝ g x = c • l x) :
    {x | π x ∈ D.U ∧ f x = 0 ∧ g x = 0 ∧ Bijective ((fderiv ℝ f x).prod (l x))}.Finite := by
  let A := fun x => (fderiv ℝ f x).prod (l x)
  let S := {x | π x ∈ D.U ∧ f x = 0 ∧ g x = 0 ∧ Bijective (A x)}
  change S.Finite
  rcases S.eq_empty_or_nonempty with he | ⟨a, ha⟩
  · rw [he]; exact finite_empty
  let e := ((LinearEquiv.ofBijective (A a).toLinearMap ha.2.2.2).toContinuousLinearEquiv).symm
  let D₀ := D.pull π π.analyticAt
  have hm : MapsTo π D₀.U D.U := fun _ hx => hx
  have hf' := hf.analytic J.analytic D₀.isOpen hm
  have hA : RationalJet h π D₀.U A :=
    (hf.diff J.analytic D₀.isOpen hm (fun x hx => (hf' _ hx).differentiableAt)).clmProd hl
  let d := fun x => determinant ((A x).comp e.toContinuousLinearMap)
  have hd' : RationalJet h π D₀.U d := (hA.clmComp (JetPoly.const _).rational).det
  let d₂ := fun x => d x ^ 2
  have hd₂ : RationalJet h π D₀.U d₂ := by simpa [d₂, pow_two] using hd'.smul hd'
  let D₁ := D₀.restrict d₂ (hd₂.analytic J.analytic D₀.isOpen hm)
  have hsub : D₁.U ⊆ D₀.U := inter_subset_left
  have hj : ∀ x ∈ D₁.U, Bijective (A x) := by
    intro x hx
    have he : Bijective ((A x).comp e.toContinuousLinearMap) :=
      (determinant_ne_zero _).mp (sq_pos_iff.mp hx.2)
    refine ⟨?_, fun y => ?_⟩
    · intro u v huv
      obtain ⟨u, rfl⟩ := e.surjective u
      obtain ⟨v, rfl⟩ := e.surjective v
      exact congrArg e (he.1 huv)
    · obtain ⟨u, hu⟩ := he.2 y
      exact ⟨e u, hu⟩
  let Q := {x | x ∈ D₁.U ∧ f x = 0}
  have hQ : S ⊆ Q := by
    rintro x ⟨hx, h0, _, hb⟩
    exact ⟨⟨hx, sq_pos_iff.mpr ((determinant_ne_zero _).mpr (hb.comp e.bijective))⟩, h0⟩
  have hmargin (i) : RationalJet h π D₁.U (D₁.g i) := by
    exact Fin.cases (hd₂.mono hsub) (fun j => ((J.margins j).pull π).mono hsub) i
  have : Finite (ConnectedComponents Q) := by
    apply J.finite_components (fun _ hx => hm (hsub hx)) hmargin (hf.mono hsub)
    intro x hx _ y
    obtain ⟨u, hu⟩ := (hj x hx).2 (y, 0)
    exact ⟨u, congrArg Prod.fst hu⟩
  have hi : ∀ x ∈ D₁.U, f x = 0 → Bijective ((fderiv ℝ f x).prod (fderiv ℝ g x)) := by
    intro x hx _
    obtain ⟨c, hc, heq⟩ := hd x (hsub hx)
    rw [heq]
    exact prod_row_scale _ _ hc (hj x hx)
  let j : S → ConnectedComponents Q := fun x => ConnectedComponents.mk ⟨x.val, hQ x.property⟩
  have hinj : Injective j := by
    intro x y he
    have hu := injective_on_curve D₁.isOpen (fun _ hx => hf' _ (hsub hx))
      (fun _ hx => hg _ (hsub hx)) hi he (x.property.2.2.1.trans y.property.2.2.1.symm)
    exact Subtype.ext (congrArg (fun u : Q => u.val) hu)
  exact Set.finite_coe_iff.mp (Finite.of_injective j hinj)
end Hilbert16
end
end -- module Hilbert16.Rolle.Curve
section -- module Hilbert16.Rolle.Graph
noncomputable section
open Set Function Filter Topology
namespace Hilbert16
variable {X Y E Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
public structure FirstIntegral (D : Domain E) (h : E → Z) (w : E → ℝ) where
  analytic : AnalyticOnNhd ℝ w D.U
  H : E × ℝ → ℝ
  analyticH : AnalyticOnNhd ℝ H (Prod.fst ⁻¹' D.U)
  slope : E × ℝ → E →L[ℝ] ℝ
  rational : RationalJet h (ContinuousLinearMap.fst ℝ E ℝ) (Prod.fst ⁻¹' D.U) slope
  vanishes : ∀ x ∈ D.U, H (x, w x) = 0
  derivative : ∀ x ∈ D.U, HasFDerivAt w (slope (x, w x)) x
  row : ∀ z : E × ℝ, z.1 ∈ D.U →
    ∃ c : ℝ, c ≠ 0 ∧ ∀ v, fderiv ℝ H z v = c * (v.2 - slope z v.1)
variable {D : Domain E} {h : E → Z} {w : E → ℝ}
  (J : JetDomain D h) (L : FirstIntegral D h w)
namespace FirstIntegral
include J L in
theorem jet_lift {j : E → Y} (hj : Jet (fun x => (h x, w x)) j) :
    ∃ F : E × ℝ → Y, RationalJet h (ContinuousLinearMap.fst ℝ E ℝ) (Prod.fst ⁻¹' D.U) F ∧
      ∀ x ∈ D.U, F (x, w x) = j x := by
  let p := ContinuousLinearMap.fst ℝ E ℝ
  let U := p ⁻¹' D.U
  have hU : IsOpen U := D.isOpen.preimage p.continuous
  have hm : MapsTo p U D.U := fun _ hx => hx
  induction hj with
  | base =>
    refine ⟨fun z => (h z.1, z.2), ?_, fun _ _ => rfl⟩
    exact ((JetPoly.leaf Jet.base).pair
      (JetPoly.linear (ContinuousLinearMap.snd ℝ E ℝ) JetPoly.var)).rational
  | @next B _ _ _ j hj ih =>
    obtain ⟨F, hF, he⟩ := ih
    have ha := hF.analytic J.analytic hU hm
    have hd := hF.diff J.analytic hU hm (fun z hz => (ha z hz).differentiableAt)
    let R := fun z => (ContinuousLinearMap.id ℝ E).prod (L.slope z)
    have hr : RationalJet h p U R := (JetPoly.const _).rational.clmProd L.rational
    refine ⟨fun z => (fderiv ℝ F z).comp (R z), hd.clmComp hr, fun x hx => ?_⟩
    have he' : j =ᶠ[𝓝 x] fun y => F (y, w y) :=
      (D.isOpen.eventually_mem hx).mono fun y hy => (he y hy).symm
    have hgraph : HasFDerivAt (fun y => (y, w y)) (R (x, w x)) x :=
      (hasFDerivAt_id x).prodMk (L.derivative x hx)
    exact (((ha (x, w x) hx).differentiableAt.hasFDerivAt.comp x hgraph).congr_of_eventuallyEq
      he').fderiv.symm
include J L in
theorem lift {π : X →L[ℝ] E} {f : X → Y} (hf : JetPoly (fun x => (h x, w x)) π f) :
    ∃ F : X × ℝ → Y, RationalJet h (π.comp (ContinuousLinearMap.fst ℝ X ℝ))
      {z | π z.1 ∈ D.U} F ∧ ∀ x, π x ∈ D.U → F (x, w (π x)) = f x := by
  induction hf with
  | leaf hj =>
    obtain ⟨F, hF, he⟩ := L.jet_lift J hj
    let q := π.prodMap (ContinuousLinearMap.id ℝ ℝ)
    exact ⟨F ∘ q, hF.pull q, fun x hx => he (π x) hx⟩
  | const b => exact ⟨fun _ => b, (JetPoly.const b).rational, fun _ _ => rfl⟩
  | var =>
    exact ⟨Prod.fst, (JetPoly.linear (ContinuousLinearMap.fst ℝ X ℝ) JetPoly.var).rational,
      fun _ _ => rfl⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨F, hF, he⟩ := ih₁
    obtain ⟨G, hG, he'⟩ := ih₂
    exact ⟨_, hF.add hG, fun x hx => congrArg₂ (· + ·) (he x hx) (he' x hx)⟩
  | linear u _ ih =>
    obtain ⟨F, hF, he⟩ := ih
    exact ⟨_, hF.linear u, fun x hx => congrArg u (he x hx)⟩
  | bilin u _ _ ih₁ ih₂ =>
    obtain ⟨F, hF, he⟩ := ih₁
    obtain ⟨G, hG, he'⟩ := ih₂
    exact ⟨_, hF.bilin u hG, fun x hx => congrArg₂ (fun a b => u a b) (he x hx) (he' x hx)⟩
omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem graph_bijective (A : X × ℝ →L[ℝ] Y) (B : X →L[ℝ] ℝ)
    (h : Bijective (A.comp ((ContinuousLinearMap.id ℝ X).prod B))) :
    Bijective (A.prod (ContinuousLinearMap.snd ℝ X ℝ - B.comp (ContinuousLinearMap.fst ℝ X ℝ))) := by
  let F := A.prod (ContinuousLinearMap.snd ℝ X ℝ - B.comp (ContinuousLinearMap.fst ℝ X ℝ))
  change Bijective F
  have hv (x : X) (t : ℝ) : F (x, B x + t) = (A (x, B x) + A (0, t), t) := by
    change (A (x, B x + t), B x + t - B x) = _
    rw [← map_add]
    simp
  constructor
  · change Injective F.toLinearMap
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x, t⟩ he
    have ht : t = B x := sub_eq_zero.mp (congrArg Prod.snd he)
    have hx : A (x, t) = 0 := congrArg Prod.fst he
    subst t
    have hx' : x = 0 := h.1 (by rw [map_zero]; exact hx)
    simp [hx']
  · rintro ⟨y, t⟩
    obtain ⟨x, hx⟩ := h.2 (y - A (0, t))
    change A (x, B x) = _ at hx
    exact ⟨(x, B x + t), by rw [hv, hx, sub_add_cancel]⟩
include J L in
theorem finite {π : X →L[ℝ] E} {f : X → Y} (hf : JetPoly (fun x => (h x, w x)) π f) :
    (π ⁻¹' D.U ∩ regularZeros f).Finite := by
  let p := π.comp (ContinuousLinearMap.fst ℝ X ℝ)
  let q := π.prodMap (ContinuousLinearMap.id ℝ ℝ)
  let g := L.H ∘ q
  let U := p ⁻¹' D.U
  let l := fun z => ContinuousLinearMap.snd ℝ X ℝ - (L.slope (q z)).comp p
  obtain ⟨F, hF, he⟩ := L.lift J hf
  have hl : RationalJet h p U l := by
    have hs : RationalJet h p U (L.slope ∘ q) := L.rational.pull q
    exact (JetPoly.const _).rational.sub (hs.clmComp (JetPoly.const _).rational)
  have hg : AnalyticOnNhd ℝ g U := fun z hz => (L.analyticH (q z) hz).comp (q.analyticAt z)
  have hd (z : X × ℝ) (hz : z ∈ U) : ∃ c : ℝ, c ≠ 0 ∧ fderiv ℝ g z = c • l z := by
    obtain ⟨c, hc, he⟩ := L.row (q z) hz
    refine ⟨c, hc, ?_⟩
    rw [show fderiv ℝ g z = (fderiv ℝ L.H (q z)).comp q from
      ((L.analyticH (q z) hz).differentiableAt.hasFDerivAt.comp z q.hasFDerivAt).fderiv]
    exact ContinuousLinearMap.ext fun u => he (q u)
  have ht := J.finite_transverse hF hl hg hd
  refine (ht.image Prod.fst).subset ?_
  rintro x ⟨hx, h0, hi⟩
  let z := (x, w (π x))
  have hz : z ∈ U := hx
  refine ⟨z, ⟨hx, (he x hx).trans h0, L.vanishes (π x) hx, ?_⟩, rfl⟩
  have ha := hF.analytic J.analytic (D.isOpen.preimage p.continuous) (fun _ hu => hu)
  let B := (L.slope (q z)).comp π
  have hb : HasFDerivAt (fun y => (y, w (π y))) ((ContinuousLinearMap.id ℝ X).prod B) x :=
    (hasFDerivAt_id x).prodMk ((L.derivative (π x) hx).comp x π.hasFDerivAt)
  have heq : f =ᶠ[𝓝 x] fun y => F (y, w (π y)) :=
    ((D.isOpen.preimage π.continuous).eventually_mem hx).mono fun y hy => (he y hy).symm
  have hder := (((ha z hz).differentiableAt.hasFDerivAt.comp x hb).congr_of_eventuallyEq heq).fderiv
  rw [hder] at hi
  exact graph_bijective (fderiv ℝ F z) B hi
end FirstIntegral
end Hilbert16
end
end -- module Hilbert16.Rolle.Graph
section -- module Hilbert16.SmallSublevels
noncomputable section
open Set Function Filter
open scoped Topology
namespace Hilbert16
variable {E Z A B P X Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
namespace SmallSublevels
variable (D : Domain A) (f : A → B) (hf : AnalyticOnNhd ℝ f D.U)
end SmallSublevels
variable {h : E → Z} {π : A →L[ℝ] E} {D : Domain E} {f : A → B}
end Hilbert16
end
end -- module Hilbert16.SmallSublevels
section -- module Hilbert16.Rolle
noncomputable section
open Set Function Filter Topology
namespace Hilbert16.JetDomain
variable {A B E Z : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {D : Domain E} {h : E → Z} {g : E → ℝ}
variable (J : JetDomain D h) (hg : RationalJet h (ContinuousLinearMap.id ℝ E) D.U g)
end Hilbert16.JetDomain
end
end -- module Hilbert16.Rolle
section -- module Hilbert16.Structural
noncomputable section
open Set Function Filter Topology
namespace Hilbert16
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
/-- A finite program. Each exponential or logarithm appends a channel
to the vector of available functions, and the final output can use
arbitrary finite jets. Inverses and log arguments are valid everywhere
on the declared domain. -/
public inductive Structural (U : Set E) :
    {A B : Type} → [NormedAddCommGroup A] → [NormedSpace ℝ A] → [FiniteDimensional ℝ A] →
    [NormedAddCommGroup B] → [NormedSpace ℝ B] → [FiniteDimensional ℝ B] →
    (E → A) → (E → B) → Prop where
  | stop {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      {h : E → A} {f : E → B} (hf : RationalJet h (ContinuousLinearMap.id ℝ E) U f) :
      Structural U h f
  | exp {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      {h : E → A} {g : E → ℝ} {f : E → B}
      (hg : RationalJet h (ContinuousLinearMap.id ℝ E) U g)
      (hf : Structural U (fun x => (h x, Real.exp (g x))) f) : Structural U h f
  | log {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      {h : E → A} {g : E → ℝ} {f : E → B}
      (hg : RationalJet h (ContinuousLinearMap.id ℝ E) U g)
      (hp : ∀ x ∈ U, 0 < g x)
      (hf : Structural U (fun x => (h x, Real.log (g x))) f) : Structural U h f
namespace Structural
variable {A B C X Y : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {D : Domain E} {U : Set E} {a : E → A} {f : E → B} {h : E → C}
end Structural
end Hilbert16
end
end -- module Hilbert16.Structural
section -- module Hilbert16.Continuation.Extensions
noncomputable section
open Set Function Filter Topology
namespace Hilbert16
variable {E X Y A B : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
variable {U U' : Set E} {W : Set X} {a : E → A} {f : E → B}
  {π : E →L[ℝ] X} {b : X → Y} {x : X}
/-- Local extension of a leaf on its own open argument domain. -/
public def ExtendsAt (b : X → Y) (W : Set X) (x : X) : Prop :=
  ∃ g : X → Y, AnalyticAt ℝ g x ∧ ∀ᶠ v in 𝓝 x, v ∈ W → g v = b v
end Hilbert16
end
end -- module Hilbert16.Continuation.Extensions
section -- module Hilbert16.Continuation.Path
noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Continuation
variable {X Y Z E : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Zero E] [Zero Z]
/-- A single real hit of a recipe. The sum of squares and all its
weights may be continued on a larger interval than the graph itself. -/
public structure Hit (f : X → E) (x : X) where
  interval : Set ℝ
  time : ℝ
  connected : IsPreconnected interval
  near : interval ∈ 𝓝 time
  forward : interval ∈ atTop
  path : ℝ → X
  through : path time = x
  continuous : ContinuousAt path time
  free : X → ℝ
  moves : ∀ᶠ t in 𝓝 time, time < t → free x < free (path t)
  sumSq : ℝ → ℝ
  analytic : AnalyticOnNhd ℝ sumSq interval
  equations : ∀ᶠ t in 𝓝 time, sumSq t = 0 → f (path t) = 0
section SlowReturn
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
end SlowReturn
end Hilbert16.Continuation
end
end -- module Hilbert16.Continuation.Path
section -- module Hilbert16.Continuation.Reduction
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Continuation
variable {X E : Type} [TopologicalSpace X] [Zero E]
  {f : X → E} {x : X} {z : ℕ → X}
/-- Sufficient analytic data at one hit. The domain may start arbitrarily
late on this one path. It need not contain the hit. -/
public structure FlatRoot (H : Hit f x) where
  S : Maximum.Setting
  holomorphic : DifferentiableOn ℂ S.G S.Ω
  noDefects : S.q = 0
  connected : IsPreconnected S.Ω
  ray : ∀ᶠ u : ℝ in atTop, (u:ℂ) ∈ S.Ω ∧ S.G u = H.sumSq u
  scale : ℝ → ℝ
  flat : Maximum.FlatRay S.G scale
  comparison : ∀ᶠ u : ℝ in atTop, (S.L u).re ≤ scale u + 1
  edge : ℝ
  edge_nonneg : 0 ≤ edge
  boundary : ∀ w ∈ frontier S.Ω, (S.L w).re ≤ edge
  inner : ∃ w ∈ S.Ω, edge < (S.L w).re
/-- An enlargement by locally determined auxiliary coordinates.
Only the physical hit and the solution germ near it are constrained. -/
public structure Enlargement (f : X → E) (z : ℕ → X)
    (V W A B C : Type)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] where
  subseq : ℕ → ℕ
  increasing : StrictMono subseq
  points : ℕ → V
  proj : V → X
  continuous : ∀ i, ContinuousAt proj (points i)
  projects : ∀ i, proj (points i) = z (subseq i)
  domain : Set V
  isOpen : IsOpen domain
  eqn : V → W
  member : ∀ i, points i ∈ domain
  solves : ∀ i, eqn (points i) = 0
  germ : ∀ i, ∀ᶠ v in 𝓝 (points i), eqn v = 0 →
    f (proj v) = 0 ∧ (proj v = proj (points i) → v = points i)
  args : V →L[ℝ] A
  box : Set A
  openBox : IsOpen box
  inBox : MapsTo args domain box
  leaves : A → B
  initial : V → C
  jets : RationalJet leaves args domain initial
  formula : Structural domain initial eqn
  extensions : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ a,
    Tendsto (args ∘ points ∘ φ) atTop (𝓝 a) → ExtendsAt leaves box a
namespace Enlargement
variable {V W A B C : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
variable (L : Enlargement f z V W A B C)
end Enlargement
variable {P Q R : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
end Hilbert16.Continuation
end
end -- module Hilbert16.Continuation.Reduction
section -- module Hilbert16.Expansion.Quasianalytic
noncomputable section
open Set Filter Topology
namespace Hilbert16.Expansion
open Maximum
/-- A node represents a passable prefix together with choices of
junctions and domains. The array is indexed relative to this node.
The depth is the number of remaining nonterminal transitions. -/
public structure Chart (ι A : Type*) where
  level : ι → Level
  depth : ι → ℕ
  array : ι → List ℝ → A
namespace Chart
variable {ι A : Type*} [Zero A] (C : Chart ι A)
public def ZeroAt (i : ι) : Prop := ∀ e, C.array i e = 0
/-- A terminal transition. The normalized function satisfies the
hypotheses for the junction estimate. Its boundary coefficient
vanishes on small collars when its germ is zero. -/
public def Terminal (i : ι) (a : ℝ) : Prop :=
  C.depth i = 0 ∧
  (C.array i [a] = 0 → ∀ᶠ ε in 𝓝[>] 0,
    (fun _ => (0:ℂ)) =ᶠ[(C.level i).K.points ε] (C.level i).child a) ∧
  ∃ (F : ℂ → ℂ) (J : Inner F),
    (C.level i).Normalizes a F ∧ ∀ᶠ u : ℝ in atTop, (u:ℂ) ∈ J.Ω
/-- A glued function has different formulas on the real ray and
on sufficiently small collars beyond the junction. -/
public def Next (i : ι) (a : ℝ) (j : ι) : Prop :=
  C.depth j < C.depth i ∧ (∀ e, C.array j e = C.array i (a :: e)) ∧
    (C.level i).Normalizes a (C.level j).G ∧
    (∀ᶠ ε in 𝓝[>] 0, (C.level j).G =ᶠ[(C.level i).K.points ε] (C.level i).child a) ∧
    (C.level j).Targets (C.level i).K
public def Budget (i : ι) (a M : ℝ) (I : Finset ℝ) : Prop :=
  a ∈ I ∧ a < M ∧ (C.level i).K.transition (C.level i).band (C.level i).child I M ∧
  ∀ b ∈ I, b ≤ a → (C.level i).K.isolates (C.level i).band (C.level i).child b →
    C.Terminal i b ∨ ∃ j, C.Next i b j
/-- The chosen finite support may have an inserted zero coefficient. -/
public def AllOrders : Prop :=
  ∀ i, C.ZeroAt i → ∀ N : ℝ, 0 < N → ∃ a M I, N ≤ a ∧ C.Budget i a M I
theorem tree (h : C.AllOrders) :
    Level.ZeroTree (fun i : {i // C.ZeroAt i} => C.level i) (fun i => C.depth i) := by
  rintro ⟨i,hi⟩ N hN
  obtain ⟨a,M,I,ha,hI,hM,ht,hg⟩ := h i hi N hN
  refine ⟨a,M,I,ha,hI,hM,ht,?_⟩
  intro b hb hba he
  rcases hg b hb hba he with ⟨_,hc,F,J,hn,hr⟩ | ⟨j,hj,h₁,h₂,h₃,h₄⟩
  · left
    exact ⟨F,hn,⟨_,J.bounded_tail hr⟩,hc (hi [b])⟩
  · right
    have hz : C.ZeroAt j := fun e => (h₁ e).trans (hi _)
    exact ⟨⟨j,hz⟩,hj,h₂,h₃,h₄.small⟩
/-- Theorem 6.2(i) on a single test. -/
theorem flat (h : C.AllOrders) {i : ι} (hi : C.ZeroAt i) : (C.level i).Flat :=
  (C.tree h).flat ⟨i,hi⟩
end Chart
end Hilbert16.Expansion
end
end -- module Hilbert16.Expansion.Quasianalytic
section -- module Hilbert16.Continuation.Quasianalytic
noncomputable section
open Set Filter Topology
namespace Hilbert16.Continuation
variable {X E : Type} [TopologicalSpace X] [Zero E] {f : X → E} {x : X}
  {ι A : Type*} [Zero A]
end Hilbert16.Continuation
end
end -- module Hilbert16.Continuation.Quasianalytic
section -- module Hilbert16.Continuation.Identity
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Continuation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E}
/-- Certificate for the continuation of one scalar on a single
real path. The real interval may extend to the left of the
complex domain. -/
public structure VanishingTest (g : ℝ → ℝ) where
  Node : Type
  Coeff : Type
  [zeros : Zero Coeff]
  chart : Expansion.Chart Node Coeff
  orders : chart.AllOrders
  root : Node
  array : chart.ZeroAt root
  setting : Maximum.Setting
  hol : DifferentiableOn ℂ setting.G setting.Ω
  noDefects : setting.q = 0
  connected : IsPreconnected setting.Ω
  matchRay : ∀ᶠ u : ℝ in atTop, (u:ℂ) ∈ setting.Ω ∧ setting.G u = g u
  scale : ∀ᶠ u : ℝ in atTop, setting.G u = (chart.level root).G u ∧
    (setting.L u).re ≤ (chart.level root).scale u + 1
  edge : ℝ
  nonneg : 0 ≤ edge
  boundary : ∀ w ∈ frontier setting.Ω, (setting.L w).re ≤ edge
  inner : ∃ z ∈ setting.Ω, edge < (setting.L z).re
public instance {g : ℝ → ℝ} (H : VanishingTest g) : Zero H.Coeff := H.zeros
end Hilbert16.Continuation
end
end -- module Hilbert16.Continuation.Identity
section -- module Hilbert16.Elimination.Newton
noncomputable section
open Function Filter Metric Set Topology
open scoped NNReal ContDiff
namespace Hilbert16.Elimination
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
/-- The Newton map is v ↦ v - A (f v - p). -/
public structure Newton (f : E → E) (A : E →L[𝕜] E) (x : E) (r : ℝ) : Prop where
  positive : 0 < r
  injective : Injective A
  diff : ∀ v ∈ closedBall x r, DifferentiableAt 𝕜 f v
  error : ∀ v ∈ closedBall x r,
    ‖ContinuousLinearMap.id 𝕜 E - A.comp (fderiv 𝕜 f v)‖ ≤ 1/2
namespace Newton
variable {f : E → E} {A : E →L[𝕜] E} {x y z p : E} {r : ℝ} (h : Newton f A x r)
include h in
theorem linear_bound (hy : y ∈ closedBall x r) (v : E) :
    ‖v‖ ≤ 2 * ‖A (fderiv 𝕜 f y v)‖ := by
  have he := (ContinuousLinearMap.le_opNorm (ContinuousLinearMap.id 𝕜 E - A.comp (fderiv 𝕜 f y)) v).trans
    (mul_le_mul_of_nonneg_right (h.error _ hy) (norm_nonneg _))
  change ‖v - A (fderiv 𝕜 f y v)‖ ≤ _ at he
  linarith [norm_sub_norm_le v (A (fderiv 𝕜 f y v))]
include h in
theorem regular [FiniteDimensional 𝕜 E] (hy : y ∈ closedBall x r) :
    (fderiv 𝕜 f y).IsInvertible := by
  let φ := (fderiv 𝕜 f y).toLinearMap
  have hk : φ.ker = ⊥ := LinearMap.ker_eq_bot'.mpr fun v hv => by
    have hh := h.linear_bound hy v
    change fderiv 𝕜 f y v = 0 at hv
    simpa [hv] using hh
  have hb := LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hk)
  exact ⟨(LinearEquiv.ofBijective φ ⟨LinearMap.ker_eq_bot.mp hk,hb⟩).toContinuousLinearEquiv,rfl⟩
public def step (A : E →L[𝕜] E) (f : E → E) (p y : E) := y - A (f y - p)
variable [NormedSpace ℝ E]
include h
theorem contraction (p : E) (hy : y ∈ closedBall x r) (hz : z ∈ closedBall x r) :
    dist (step A f p y) (step A f p z) ≤ 1/2 * dist y z := by
  have hd (v) (hv : v ∈ closedBall x r) : HasFDerivAt (step A f p)
      (ContinuousLinearMap.id 𝕜 E - A.comp (fderiv 𝕜 f v)) v :=
    (hasFDerivAt_id v).sub (A.hasFDerivAt.comp v ((h.diff _ hv).hasFDerivAt.sub_const p))
  rw [dist_eq_norm,dist_eq_norm]
  exact (convex_closedBall x r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun v hv => (hd v hv).hasFDerivWithinAt) h.error hz hy
theorem distance (hy : y ∈ closedBall x r) (hz : z ∈ closedBall x r) :
    dist y z ≤ 2 * ‖A (f y - f z)‖ := by
  have hh := h.contraction (f z) hy hz
  simp only [step,sub_self,map_zero,sub_zero,dist_eq_norm,sub_right_comm y] at hh
  rw [dist_eq_norm]
  linarith [norm_sub_norm_le (y-z) (A (f y - f z))]
theorem injOn : InjOn f (closedBall x r) := by
  intro y hy z hz he
  have hh := h.distance hy hz
  simpa [he] using hh
theorem solve [CompleteSpace E] (hs : ‖A (p - f x)‖ < r/2) :
    ∃ y ∈ ball x r, f y = p ∧ dist y x ≤ 2 * ‖A (p - f x)‖ := by
  let S := closedBall x r
  let T := step A f p
  have hc : x ∈ S := mem_closedBall_self h.positive.le
  have he : dist (T x) x = ‖A (p-f x)‖ := by
    simp only [T,step,dist_eq_norm,sub_sub_cancel_left,map_sub,neg_sub]
  have hm : MapsTo T S S := by
    intro y hy
    change dist (T y) x ≤ r
    have h₁ := h.contraction p hy hc
    change dist (T y) (T x) ≤ 1/2 * dist y x at h₁
    have h₂ : dist y x ≤ r := hy
    linarith [dist_triangle (T y) (T x) x]
  have hct : ContractingWith (1/2:ℝ≥0) (hm.restrict T S S) :=
    ⟨by norm_num,LipschitzWith.of_dist_le_mul fun a b => h.contraction p a.property b.property⟩
  obtain ⟨y,hy,hfix,_⟩ := hct.exists_fixedPoint' isClosed_closedBall.isComplete hm hc (edist_ne_top _ _)
  have hf : f y = p := by
    change y - A (f y-p) = y at hfix
    apply sub_eq_zero.mp
    apply h.injective
    rw [map_zero]
    exact sub_eq_self.mp hfix
  have hh := h.distance hy hc
  rw [hf] at hh
  exact ⟨y,mem_ball.mpr (by linarith),hf,hh⟩
end Newton
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Newton
section -- module Hilbert16.Elimination.Branch
noncomputable section
open Function Filter Metric Set Topology
open scoped ContDiff
namespace Hilbert16.Elimination
variable {𝕜 E P : Type*} [RCLike 𝕜]
  [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
/-- One ball and one inverse derivative work over the entire input set. -/
public structure RootBox (U : Set P) (F : P × E → E) (A : E →L[𝕜] E) (x : E) (r : ℝ) : Prop where
  openSet : IsOpen U
  analytic : ∀ p ∈ U, ∀ y ∈ closedBall x r, AnalyticAt 𝕜 F (p,y)
  localNewton : ∀ p ∈ U, Newton (fun y => F (p,y)) A x r
  room : ∀ p ∈ U, ‖A (F (p,x))‖ < r/2
namespace RootBox
variable [NormedSpace ℝ E] [CompleteSpace E]
  {U : Set P} {F : P × E → E} {A : E →L[𝕜] E} {x : E} {r : ℝ} (B : RootBox U F A x r)
  {p : P}
include B in
theorem exists_root (hp : p ∈ U) : ∃ y ∈ ball x r, F (p,y) = 0 := by
  obtain ⟨y,hy,he,_⟩ := (B.localNewton p hp).solve (p := 0) (by simpa using B.room p hp)
  exact ⟨y,hy,he⟩
public def root (p : P) : E := by
  classical
  exact if hp : p ∈ U then (B.exists_root hp).choose else x
theorem spec (hp : p ∈ U) : B.root p ∈ ball x r ∧ F (p,B.root p) = 0 := by
  rw [root,dif_pos hp]
  exact (B.exists_root hp).choose_spec
theorem unique (hp : p ∈ U) {y : E} (hy : y ∈ closedBall x r) (he : F (p,y) = 0) :
    B.root p = y :=
  (B.localNewton p hp).injOn (ball_subset_closedBall (B.spec hp).1) hy ((B.spec hp).2.trans he.symm)
theorem displacement (hp : p ∈ U) {y : E} (hy : y ∈ closedBall x r) :
    dist y (B.root p) ≤ 2 * ‖A (F (p,y))‖ := by
  have hh := (B.localNewton p hp).distance hy (ball_subset_closedBall (B.spec hp).1)
  simpa only [(B.spec hp).2,sub_zero] using hh
/-- The pointwise solution agrees locally with the analytic implicit
function. It therefore supplies one determination over any connected
test contained in U. -/
theorem analytic_root [CompleteSpace P] [FiniteDimensional 𝕜 E] : AnalyticOnNhd 𝕜 B.root U := by
  intro p hp
  obtain ⟨hy,he⟩ := B.spec hp
  have hm := ball_subset_closedBall hy
  have ha := B.analytic p hp _ hm
  have hc : ContDiffAt 𝕜 ω F (p,B.root p) := ha.contDiffAt
  have hi : ((fderiv 𝕜 F (p,B.root p)).comp (ContinuousLinearMap.inr 𝕜 P E)).IsInvertible := by
    have hf : fderiv 𝕜 (fun v => F (p,v)) (B.root p) =
        (fderiv 𝕜 F (p,B.root p)).comp (ContinuousLinearMap.inr 𝕜 P E) :=
      (ha.differentiableAt.hasFDerivAt.comp (B.root p) (hasFDerivAt_prodMk_right p _)).fderiv
    rw [← hf]
    exact (B.localNewton p hp).regular hm
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let g := hc.implicitFunction hn hi
  have h₀ : g p = B.root p := hc.implicitFunction_apply_self hn hi
  have h₁ : AnalyticAt 𝕜 g p := (hc.contDiffAt_implicitFunction hn hi).analyticAt
  have h₂ : ∀ᶠ q in 𝓝 p, F (q,g q) = F (p,B.root p) := hc.eventually_apply_implicitFunction hn hi
  rw [he] at h₂
  rw [← h₀] at hy
  refine h₁.congr ?_
  filter_upwards [B.openSet.eventually_mem hp,h₂,h₁.continuousAt.eventually (isOpen_ball.eventually_mem hy)]
    with q hq hval hroom
  exact (B.unique hq (ball_subset_closedBall hroom) hval).symm
end RootBox
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Branch
section -- module Hilbert16.Continuation.Sheet
noncomputable section
open Filter Function Set Topology
namespace Hilbert16
variable {P E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : P × E → E} {s : P → E} {U : Set P} {W : Set (P × E)}
/-- Partial derivatives at independent arguments. -/
public def ds (F : P × E → E) (x : P × E) := (fderiv ℝ F x).comp (ContinuousLinearMap.inr ℝ P E)
public def dp (F : P × E → E) (x : P × E) := (fderiv ℝ F x).comp (ContinuousLinearMap.inl ℝ P E)
/-- A regular analytic determination. -/
public structure Sheet (U : Set P) (W : Set (P × E)) (F : P × E → E) (s : P → E) : Prop where
  openSet : IsOpen U
  analytic : AnalyticOnNhd ℝ F W
  graph : ∀ p ∈ U, (p,s p) ∈ W
  branch : AnalyticOnNhd ℝ s U
  solves : ∀ p ∈ U, F (p,s p) = 0
  regular : ∀ p ∈ U, IsUnit (ds F (p,s p))
namespace Sheet
public abbrev Space (P E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (P × E) × (E →L[ℝ] E)
public def velocity (F : P × E → E) (x : Space P E) : P →L[ℝ] P × E :=
  (ContinuousLinearMap.id ℝ P).prod (-(x.2.comp (dp F x.1)))
variable (L : Sheet U W F s)
end Sheet
end Hilbert16
end
end -- module Hilbert16.Continuation.Sheet
section -- module Hilbert16.Continuation.Substitute
noncomputable section
open Filter Function Set Topology
namespace Hilbert16
variable {P X Y Z A B : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
variable {π : P →L[ℝ] X} {h : X → Y} {W : Set X} {U : Set P}
  {F f : P → A} {q : Z →L[ℝ] P} {g : Z → B}
end Hilbert16
end
end -- module Hilbert16.Continuation.Substitute
section -- module Hilbert16.Defects.Rate
noncomputable section
namespace Hilbert16.Defects
open Set Filter Topology
/-- One positive log-scale or gap on a convex portion of the forward ray. The
constants and derivative orders are independent of the portion of the path. -/
public structure Rate (S : Set ℝ) where
  val : ℝ → ℝ
  speed : ℝ → ℝ
  acc : ℝ → ℝ
  first : ∀ x ∈ S, HasDerivAt val (speed x) x
  second : ∀ x ∈ S, HasDerivAt speed (acc x) x
  large : ∀ x ∈ S, 16 ≤ val x
  lower : ∀ x ∈ S, val x / 2 ≤ speed x
  upper : ∀ x ∈ S, speed x ≤ val x ^ (9 / 8 : ℝ)
  acceleration : ∀ x ∈ S, |acc x| ≤ val x ^ (9 / 8 : ℝ)
namespace Rate
variable {S : Set ℝ} (g : Rate S) {u v x : ℝ}
lemma pos (hx : x ∈ S) : 0 < g.val x := by linarith [g.large x hx]
lemma fast (hx : x ∈ S) : 1 ≤ g.speed x := by linarith [g.large x hx, g.lower x hx]
lemma speed_pos (hx : x ∈ S) : 0 < g.speed x := zero_lt_one.trans_le (g.fast hx)
lemma upper_sq (hx : x ∈ S) : g.speed x ≤ g.val x ^ 2 := by
  refine (g.upper x hx).trans ?_
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [g.large x hx]) (by norm_num)
public def weight (x : ℝ) := Real.exp (g.val x) / g.speed x
end Rate
end Hilbert16.Defects
end
end -- module Hilbert16.Defects.Rate
section -- module Hilbert16.Defects.Transport
noncomputable section
namespace Hilbert16.Defects
open Set Filter Topology
variable {S : Set ℝ} (τ g : Rate S) {u v : ℝ}
end Hilbert16.Defects
end
end -- module Hilbert16.Defects.Transport
section -- module Hilbert16.Defects.LaterTransport
noncomputable section
namespace Hilbert16.Defects
open Set Filter Topology
variable {S : Set ℝ} (τ h J : Rate S) {u v C q : ℝ}
end Hilbert16.Defects
end
end -- module Hilbert16.Defects.LaterTransport
section -- module Hilbert16.Defects.Bounds
noncomputable section
namespace Hilbert16.Defects
open Set Filter Topology
public def major (X : ℝ) := X ^ (5 / 4 : ℝ)
end Hilbert16.Defects
end
end -- module Hilbert16.Defects.Bounds
section -- module Hilbert16.Defects.Target
noncomputable section
namespace Hilbert16.Defects
open Set Filter Topology
variable {S : Set ℝ} (τ g : Rate S) {u v : ℝ}
public def shiftCost (C R : ℝ) := Real.exp 2 * (R * C + 1)
end Hilbert16.Defects
end
end -- module Hilbert16.Defects.Target
section -- module Hilbert16.Defects.Secondary
noncomputable section
namespace Hilbert16.Defects
open Set Filter Topology
/-- At a point u + it, τ is the current log-scale, g the adjacent gap and
η the cosine of the current phase. One may take x to be the positive part
of the uncorrected side coordinate. -/
public structure Point (S : Set ℝ) (K : ℝ) where
  convex : Convex ℝ S
  τ : Rate S
  g : Rate S
  adj : ∀ x ∈ S, g.speed x ≤ K * g.val x * τ.speed x
  const : 2 ≤ K
  u : ℝ
  hu : u ∈ S
  t : ℝ
  η : ℝ
  cos_pos : 0 < η
  cos_le : η ≤ 1
  x : ℝ
  nonneg : 0 ≤ x
  upper : x ≤ K * Real.exp (τ.val u) * η
  width : |t| * τ.val u ≤ K
namespace Point
variable {S : Set ℝ} {K : ℝ} (A : Point S K)
public def T := A.τ.val A.u + A.g.val A.u
public def V := Real.exp A.T / (A.τ.speed A.u + A.g.speed A.u)
end Point
/-- β is the optional secondary cosine or the inverse junction rate. Δ and D
are zero or the value and speed of the earlier gap. -/
public structure Secondary {S : Set ℝ} {K : ℝ} (A : Point S K) (N : ℕ) (F β : ℝ) : Prop where
  lower : A.T ≤ F
  loss : 1 ≤ K * β * F ^ N
  relative : ∃ Δ D : ℝ, 0 ≤ Δ ∧ A.T + Δ ≤ F ∧ D ≤ Δ ^ 2 ∧
    A.η ≤ K * β * (1 + A.g.speed A.u + D)
namespace Secondary
variable {S : Set ℝ} {K F β : ℝ} {A : Point S K} {N : ℕ}
end Secondary
end Hilbert16.Defects
end
end -- module Hilbert16.Defects.Secondary
section -- module Hilbert16.Defects.Weight
noncomputable section
namespace Hilbert16.Defects
open Set Filter Topology
/-- R is the real part of the dependent coordinate and β the secondary
cosine. For a junction, R = F and β is the inverse junction rate. -/
public structure Weight {S : Set ℝ} {K : ℝ} (A : Point S K) (N : ℕ) where
  F : ℝ
  R : ℝ
  β : ℝ
  secondary : Secondary A N F β
public def factor (K : ℝ) := 18 * K ^ 2 * Real.exp (K ^ 3)
namespace Weight
variable {S : Set ℝ} {K : ℝ} {A : Point S K} {N : ℕ} (H : Weight A N)
public def U := Real.exp H.R * H.β
end Weight
end Hilbert16.Defects
end
end -- module Hilbert16.Defects.Weight
section -- module Hilbert16.Defects.Leading
noncomputable section
namespace Hilbert16.Defects
open Set Filter Topology
variable {S : Set ℝ} {K : ℝ} {N : ℕ} {A : Point S K} {H : Weight A N}
/-- The phase factor for the later case can be taken to be the larger of the
current cosine and the relative speed of the gap to the later logarithm. -/
public inductive Leading (A : Point S K) (N : ℕ) (h : Rate S) (q : ℝ) : Prop where
  | early (order : A.T ≤ h.val A.u) (poly : 1 ≤ K * q * h.val A.u ^ N)
  | equal (same : h = A.τ) (angle : A.η ≤ q) (poly : 1 ≤ K * q * h.val A.u ^ N)
  | later (J : Rate S) (gap : ∀ x ∈ S, A.τ.val x = h.val x + J.val x)
      (rate : A.τ.speed A.u = h.speed A.u + J.speed A.u)
      (angle : A.η ≤ q) (relative : J.speed A.u ≤ q * A.τ.speed A.u)
variable {h : Rate S} {q : ℝ}
/-- Input estimates at a cutoff point. F = fʳ(u) and R = Re fʳ(u + it);
h is the logarithm of the leading exponential in fʳ. -/
public structure Cutoff (H : Weight A N) (M : ℝ) where
  h : Rate S
  q : ℝ
  pos : 0 < q
  le_one : q ≤ 1
  leading : Leading A N h q
  upper : H.F ≤ K * Real.exp (h.val A.u)
  lower : Real.exp (h.val A.u) ≤ K * H.F
  target : ∀ x ∈ S, A.g.val x ≤ M * Real.exp (h.val x)
  dominant : q * Real.exp (h.val A.u) ≤ K * H.R
  fixed : ¬ A.T ≤ h.val A.u → q * Real.exp (h.val A.u) ≤ M * H.R
  taylor : A.T ≤ h.val A.u ∨ H.F - H.R ≤ K * H.F ^ (9 / 8 : ℝ) * A.t ^ 2
namespace Cutoff
variable {M : ℝ} (L : Cutoff H M)
end Cutoff
/-- A junction has R = F. Cutoffs carry their leading and secondary indices
and the vertical error estimate. -/
public def Weight.Valid (H : Weight A N) (M : ℝ) : Prop := H.R = H.F ∨ Nonempty (Cutoff H M)
end Hilbert16.Defects
end
end -- module Hilbert16.Defects.Leading
section -- module Hilbert16.Defects.Comparison
noncomputable section
namespace Hilbert16.Defects
open Set Filter Topology
namespace Weight
variable {S : Set ℝ} {K M : ℝ} {N : ℕ} {A : Point S K} (H : Weight A N)
/-- The ordinary comparison uses the adjacent-gap weight at the defect. When
vertical drift is too large, the surviving real part itself pays the cost. -/
public structure Core (H : Weight A N) (M : ℝ) : Prop where
  envelope : Real.exp (A.τ.val A.u / 2) ≤ H.U
  difference : min (A.g.val A.u - K ^ 3) (A.τ.val A.u) ≤ H.R - A.τ.val A.u
  tube : 1 ≤ K * A.η → |A.t| * A.T ≤ K → A.V ≤ (factor K + 1) * H.U
  regimes : A.x * A.g.weight A.u ≤ (factor K + 1) * H.U ∨
    (A.x * Real.exp (H.R / 2) ≤ H.U ∧ major (A.τ.val A.u) ≤ H.R / 2 ∧
      ∃ L : Cutoff H M, ¬ A.T ≤ L.h.val A.u)
end Weight
end Hilbert16.Defects
end
end -- module Hilbert16.Defects.Comparison
section -- module Hilbert16.Defects.Targets
noncomputable section
namespace Hilbert16.Defects
open Set Filter Topology
public def shift (M c ρ : ℝ) := max 0 (Real.log (M / (ρ * c)))
public def capacity (M C : ℝ) := max (Real.exp (M * C)) (M ^ 2 * Real.exp (C + Real.exp 2))
public def exponent (M c ρ : ℝ) := 1 / (4 * capacity M (shift M c ρ))
public def collarFactor (K R c ρ : ℝ) :=
  (Real.exp (1 + shiftCost (shift K c ρ) R) + 1) * (factor K + 1)
namespace Weight.Core
variable {S : Set ℝ} {K M : ℝ} {N : ℕ} {A : Point S K} {H : Weight A N}
  (h : H.Core M) {R c ρ v a : ℝ}
include h
end Weight.Core
end Hilbert16.Defects
end
end -- module Hilbert16.Defects.Targets
section -- module Hilbert16.Defects.Uniform
noncomputable section
namespace Hilbert16.Defects
open Set Filter Topology
variable {S : Set ℝ} {K M : ℝ} {N : ℕ} {A : Point S K}
namespace Weight
end Weight
end Hilbert16.Defects
end
end -- module Hilbert16.Defects.Uniform
section -- module Hilbert16.Flags.Reduction
open Filter Asymptotics Set
open scoped Topology
namespace Hilbert16.Flags
variable {α : Type*}
open scoped Classical
/-- All scales diverge, and any two scales are strictly separated. -/
public structure Separated (l : Filter α) (S : Finset (α → ℝ)) : Prop where
  grows : ∀ z ∈ S, Tendsto z l atTop
  order : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x =o[l] y ∨ y =o[l] x
end Hilbert16.Flags
end -- module Hilbert16.Flags.Reduction
section -- module Hilbert16.Flags.Height
open Filter Asymptotics Set Function
open scoped Topology
namespace Hilbert16.Flags
variable {α : Type*} {l : Filter α} {w x y z : α → ℝ}
public noncomputable abbrev log (x : α → ℝ) : α → ℝ := Real.log ∘ x
theorem grows_log (hx : Tendsto x l atTop) : Tendsto (log x) l atTop :=
  Real.tendsto_log_atTop.comp hx
theorem log_littleO (hx : Tendsto x l atTop) : log x =o[l] x :=
  Real.isLittleO_log_id_atTop.comp_tendsto hx
theorem eventually_lt (h : x =o[l] y) (hy : Tendsto y l atTop) :
    ∀ᶠ a in l, x a < y a := by
  filter_upwards [hy.eventually_gt_atTop 0, h.bound (by norm_num : (0 : ℝ) < 1/2)]
    with a ha ha'
  simp only [Real.norm_eq_abs, abs_of_pos ha] at ha'
  linarith [le_abs_self (x a)]
theorem not_littleO_self [l.NeBot] (hx : Tendsto x l atTop) : ¬ x =o[l] x := by
  intro h
  obtain ⟨a, ha⟩ := (eventually_lt h hx).exists
  exact ha.false
theorem bigO_of_eventuallyLE (hx : Tendsto x l atTop) (h : x ≤ᶠ[l] y) : x =O[l] y := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [hx.eventually_gt_atTop 0, h] with a ha he
  simpa only [one_mul, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos (ha.trans_le he)]
theorem log_bigO_of_le (hx : Tendsto x l atTop) (h : x ≤ᶠ[l] y) : log x =O[l] log y := by
  refine bigO_of_eventuallyLE (grows_log hx) ?_
  filter_upwards [hx.eventually_gt_atTop 0, h] with a ha he
  exact Real.log_le_log ha he
/-- One-sided height comparison. -/
public def Below (l : Filter α) (x y : α → ℝ) : Prop :=
  ∃ h : ℕ, ∀ᶠ a in l, x a ≤ Real.exp^[h] (y a)
public def SameHeight (l : Filter α) (x y : α → ℝ) : Prop :=
  Below l x y ∧ Below l y x
theorem Below.of_le (h : x ≤ᶠ[l] y) : Below l x y := ⟨0, h⟩
theorem Below.trans (hxy : Below l x y) (hyz : Below l y z) : Below l x z := by
  obtain ⟨i, hi⟩ := hxy
  obtain ⟨j, hj⟩ := hyz
  refine ⟨i + j, ?_⟩
  filter_upwards [hi, hj] with a hx hy
  rw [iterate_add_apply]
  exact hx.trans (Real.exp_monotone.iterate i hy)
theorem sameHeight_equivalence (l : Filter α) : Equivalence (SameHeight l) :=
  ⟨fun _ => ⟨Below.of_le .rfl, Below.of_le .rfl⟩, fun h => ⟨h.2, h.1⟩,
    fun h h' => ⟨h.1.trans h'.1, h'.2.trans h.2⟩⟩
theorem SameHeight.between (h : SameHeight l x z) (hxy : x ≤ᶠ[l] y) (hyz : y ≤ᶠ[l] z) :
    SameHeight l x y :=
  ⟨Below.of_le hxy, (Below.of_le hyz).trans h.2⟩
end Hilbert16.Flags
end -- module Hilbert16.Flags.Height
section -- module Hilbert16.Flags.Saturation
open Filter Asymptotics Set
open scoped Topology Classical
namespace Hilbert16.Flags
variable {α : Type*}
/-- The collection of nodes and ordinary coordinates. -/
public structure Frame (α : Type*) where
  scales : Finset (α → ℝ)
  dependent : Finset (α → ℝ)
  ordinary : Finset (α → ℝ)
namespace Frame
public noncomputable def free (f : Frame α) : Finset (α → ℝ) := f.scales \ f.dependent
public noncomputable def coords (f : Frame α) : Finset (α → ℝ) := f.free ∪ f.ordinary
public noncomputable def nodes (f : Frame α) : Finset (α → ℝ) := f.scales ∪ f.ordinary
/-- Convergent ordinary coordinates give bounded backgrounds. The
constant function is allowed in the triangular affine relations. -/
public def lower (f : Frame α) (l : Filter α) (x : α → ℝ) : Set (α → ℝ) :=
  {z | z ∈ f.scales ∧ z =o[l] x} ∪ ↑f.ordinary ∪ {1}
public structure Valid (f : Frame α) (l : Filter α) : Prop where
  scales : Separated l f.scales
  dep : f.dependent ⊆ f.scales
  ordinary : ∀ z ∈ f.ordinary, ∃ a, Tendsto z l (𝓝 a)
  triangular : ∀ z ∈ f.dependent, log z ∈ Submodule.span ℝ (f.lower l z)
/-- In each height block every free logarithm is negligible relative
to every dependent logarithm. This also places the dependent scales
before the free scales in that block. -/
public def Saturated (f : Frame α) (l : Filter α) : Prop :=
  ∀ d ∈ f.dependent, ∀ x ∈ f.free, SameHeight l d x → log x =o[l] log d
variable {f g k : Frame α} {l : Filter α} {x r : α → ℝ}
theorem Valid.grows_free (hf : f.Valid l) (hx : x ∈ f.free) : Tendsto x l atTop :=
  hf.scales.grows _ (Finset.mem_sdiff.mp hx).1
/-- A single conversion from free to dependent. The new residual
keeps its sign in the displayed linear identity. -/
public structure Inserts (l : Filter α) (f g : Frame α) (x r : α → ℝ) : Prop where
  source : x ∈ f.free
  dependent : g.dependent = insert x f.dependent
  cases : (r ∉ f.scales ∧ g.scales = insert r f.scales ∧ g.ordinary = f.ordinary) ∨
    (g.scales = f.scales ∧ g.ordinary = insert r f.ordinary)
  small : r =O[l] log x
  change : ∃ c : ℝ, (c = 1 ∨ c = -1) ∧
    log x - c • r ∈ Submodule.span ℝ {z ∈ f.scales | z =o[l] x}
theorem Inserts.scales (h : Inserts l f g x r) : f.scales ⊆ g.scales := by
  rcases h.cases with ⟨_, he, _⟩ | ⟨he, _⟩ <;> simp [he]
theorem Inserts.ordinary (h : Inserts l f g x r) : f.ordinary ⊆ g.ordinary := by
  rcases h.cases with ⟨_, _, he⟩ | ⟨_, he⟩ <;> simp [he]
theorem Inserts.free (h : Inserts l f g x r) : g.free ⊆ insert r (f.free.erase x) := by
  rcases h.cases with ⟨_, he, _⟩ | ⟨he, _⟩ <;>
    simp only [Frame.free, Finset.subset_iff, Finset.mem_erase, Finset.mem_insert,
      Finset.mem_sdiff, h.dependent, he] <;> grind
/-- A finite sequence of logarithmic changes, retaining validity at
every intermediate frame. -/
public inductive Reaches (l : Filter α) : Frame α → Frame α → Prop
  | refl {f : Frame α} (hf : f.Valid l) : Reaches l f f
  | step {f g k : Frame α} {x r : α → ℝ} (h : Reaches l f g) (hi : Inserts l g k x r) (hk : k.Valid l) :
      Reaches l f k
theorem Reaches.valid (h : Reaches l f g) : g.Valid l := by cases h <;> assumption
theorem Reaches.scales (h : Reaches l f g) : f.scales ⊆ g.scales := by
  induction h with
  | refl _ => exact Finset.Subset.refl _
  | step _ hi _ ih => exact ih.trans hi.scales
theorem Reaches.ordinary (h : Reaches l f g) : f.ordinary ⊆ g.ordinary := by
  induction h with
  | refl _ => exact Finset.Subset.refl _
  | step _ hi _ ih => exact ih.trans hi.ordinary
end Frame
end Hilbert16.Flags
end -- module Hilbert16.Flags.Saturation
section -- module Hilbert16.Flags.Subsequence
open Filter Asymptotics Set
open scoped Topology Classical
namespace Hilbert16.Flags
variable {α ι : Type*} {l : Filter α} {x y : α → ℝ}
/-- A countably generated weakening of the filter suffices to record
the property `P`. -/
public def Records (l : Filter α) (P : Filter α → Prop) : Prop :=
  ∃ h : Filter α, h.IsCountablyGenerated ∧ l ≤ h ∧ ∀ k ≤ h, P k
namespace Records
variable {P Q : Filter α → Prop}
end Records
namespace Frame
variable {f g : Frame α}
/-- The diagonal comparison at every height in Definition 4.2. -/
public def Decided (f : Frame α) (l : Filter α) : Prop :=
  ∀ x ∈ f.scales, ∀ y ∈ f.scales, ∀ h : ℕ, (∀ᶠ a in l, x a ≤ Real.exp^[h] (y a)) ∨
    (∀ᶠ a in l, Real.exp^[h] (y a) < x a)
end Frame
end Hilbert16.Flags
end -- module Hilbert16.Flags.Subsequence
section -- module Hilbert16.Flags.Triangular
open Filter Asymptotics Set
open scoped Topology Classical
namespace Hilbert16.Flags
variable {α : Type*} {S : Finset (α → ℝ)} {l : Filter α} [l.NeBot]
theorem Separated.ordered (h : Separated l S) :
    ∃ a, ∀ x ∈ S, ∀ y ∈ S, x =o[l] y ↔ x a < y a := by
  have hm : ∀ᶠ a in l, ∀ x ∈ S, ∀ y ∈ S, x =o[l] y → x a < y a := by
    refine S.eventually_all.mpr fun x _ => S.eventually_all.mpr fun y hy => ?_
    by_cases hxy : x =o[l] y
    · exact (eventually_lt hxy (h.grows y hy)).mono fun _ ha _ => ha
    · exact Eventually.of_forall fun _ he => (hxy he).elim
  obtain ⟨a, ha⟩ := hm.exists
  refine ⟨a, fun x hx y hy => ⟨ha x hx y hy, fun he => ?_⟩⟩
  have hne : x ≠ y := fun heq => he.ne (congrFun heq a)
  exact (h.order x hx y hy hne).resolve_right fun hyx => he.not_gt (ha y hy x hx hyx)
theorem Separated.induct (h : Separated l S) {P : (α → ℝ) → Prop}
    (hp : ∀ x ∈ S, (∀ y ∈ S, y =o[l] x → P y) → P x) : ∀ x ∈ S, P x := by
  by_contra! hh
  obtain ⟨x, hx, hx'⟩ := hh
  obtain ⟨a, ha⟩ := h.ordered
  let T := S.filter (fun y => ¬ P y)
  obtain ⟨y, hy, hm⟩ := T.exists_min_image (fun z => z a) ⟨x, Finset.mem_filter.mpr ⟨hx, hx'⟩⟩
  obtain ⟨hys, hyn⟩ := Finset.mem_filter.mp hy
  refine hyn (hp y hys (fun z hz hz' => ?_))
  by_contra hn
  exact ((ha z hz y hys).mp hz').not_ge (hm z (Finset.mem_filter.mpr ⟨hz, hn⟩))
namespace Frame
variable {f g : Frame α}
/-- Back substitution in the triangular relations. -/
theorem Valid.back_substitute (hf : f.Valid l) (P : Submodule ℝ (α → ℝ)) (h1 : 1 ∈ P)
    (hc : ∀ x ∈ f.coords, x ∈ P)
    (he : ∀ x ∈ f.dependent, log x ∈ P → x ∈ P) :
    Submodule.span ℝ (↑f.nodes : Set (α → ℝ)) ≤ P := by
  have ho : ∀ x ∈ f.ordinary, x ∈ P := fun x hx => hc x (Finset.mem_union_right _ hx)
  have hs : ∀ x ∈ f.scales, x ∈ P := by
    refine hf.scales.induct fun x hx ih => ?_
    by_cases hdep : x ∈ f.dependent
    · refine he _ hdep (Submodule.span_le.mpr ?_ (hf.triangular x hdep))
      rintro y ((⟨hy, hy'⟩ | hy) | rfl)
      · exact ih y hy hy'
      · exact ho y hy
      · exact h1
    · exact hc x (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hdep⟩))
  exact Submodule.span_le.mpr fun x hx => (Finset.mem_union.mp hx).elim (hs x) (ho x)
omit [l.NeBot] in
/-- Forward substitution of the logged values. -/
theorem Reaches.forward_substitute (h : Reaches l f g) (P : Submodule ℝ (α → ℝ))
    (h0 : ∀ x ∈ f.nodes, x ∈ P) (he : ∀ x ∈ g.dependent, x ∈ P → log x ∈ P) :
    ∀ x ∈ g.nodes, x ∈ P := by
  induction h with
  | refl _ => exact h0
  | @step k q x r _ hi _ ih =>
    have hh : ∀ y ∈ k.nodes, y ∈ P :=
      ih (fun y hy => he y (by rw [hi.dependent]; exact Finset.mem_insert_of_mem hy))
    have hlog : log x ∈ P := he _ (by simp [hi.dependent])
      (hh x (Finset.mem_union_left _ (Finset.mem_sdiff.mp hi.source).1))
    obtain ⟨c, hc, hcr⟩ := hi.change
    have hcr' : log x - c • r ∈ P := by
      refine Submodule.span_le.mpr ?_ hcr
      exact fun y hy => hh _ (Finset.mem_union_left _ hy.1)
    have hr : r ∈ P := by
      have hmem := P.sub_mem hlog hcr'
      rcases hc with rfl | rfl <;> simpa using hmem
    have heq : q.nodes = insert r k.nodes := by
      rcases hi.cases with ⟨_, hs, ho⟩ | ⟨hs, ho⟩ <;> simp [nodes, hs, ho]
    rw [heq, Finset.forall_mem_insert]
    exact ⟨hr, hh⟩
omit [l.NeBot] in
theorem Reaches.card_le (h : Reaches l f g) :
    g.free.card + g.ordinary.card ≤ f.free.card + f.ordinary.card := by
  induction h with
  | refl _ => exact le_rfl
  | @step k q x r _ hi _ ih =>
    have he := Finset.card_erase_add_one hi.source
    rcases hi.cases with ⟨_, _, ho⟩ | ⟨hs, ho⟩
    · rw [ho]
      have hle := (Finset.card_le_card hi.free).trans (Finset.card_insert_le r (k.free.erase x))
      omega
    · have hfree : q.free = k.free.erase x := by
        ext y
        simp [free, hs, hi.dependent, and_left_comm]
      rw [ho, hfree]
      have hle := Finset.card_insert_le r k.ordinary
      omega
end Frame
end Hilbert16.Flags
end -- module Hilbert16.Flags.Triangular
section -- module Hilbert16.Flags.Chart
open Filter Asymptotics Set Function
open scoped Topology Classical
noncomputable section
namespace Hilbert16.Flags
variable {ι : Type*} [Fintype ι]
public def projections (ι : Type*) [Fintype ι] : Finset ((ι → ℝ) → ℝ) :=
  Finset.univ.image (fun i (x : ι → ℝ) => x i)
namespace Frame
variable {f g : Frame (ι → ℝ)} {l : Filter (ι → ℝ)}
public structure Initial (f : Frame (ι → ℝ)) : Prop where
  dep : f.dependent = ∅
  card : f.scales.card + f.ordinary.card ≤ Fintype.card ι
  span : Submodule.span ℝ (↑f.nodes : Set ((ι → ℝ) → ℝ)) = Submodule.span ℝ ↑(projections ι)
public def domain (g : Frame (ι → ℝ)) : Set (ι → ℝ) :=
  {a | ∀ z ∈ g.dependent, 0 < z a}
public abbrev Space (g : Frame (ι → ℝ)) := ↥g.coords → ℝ
public def chart (g : Frame (ι → ℝ)) (x : ι → ℝ) : Space g := fun i => i.val x
omit [Fintype ι] in
theorem coords_subset_nodes (f : Frame (ι → ℝ)) : f.coords ⊆ f.nodes :=
  Finset.union_subset_union Finset.sdiff_subset (Finset.Subset.refl _)
omit [Fintype ι] in
theorem Valid.domain_mem (hg : g.Valid l) : g.domain ∈ l :=
  g.dependent.eventually_all.mpr fun z hz => (hg.scales.grows z (hg.dep hz)).eventually_gt_atTop 0
theorem Initial.linear (hf : f.Initial) {z} (hz : z ∈ f.nodes) :
    ∃ d : (ι → ℝ) →L[ℝ] ℝ, ⇑d = z := by
  have hm : z ∈ Submodule.span ℝ (↑(projections ι) : Set ((ι → ℝ) → ℝ)) :=
    hf.span ▸ Submodule.subset_span hz
  clear hz
  induction hm using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨ContinuousLinearMap.proj i, rfl⟩
  | zero => exact ⟨0, rfl⟩
  | add _ _ _ _ hy hz =>
    obtain ⟨d, rfl⟩ := hy
    obtain ⟨e, rfl⟩ := hz
    exact ⟨d + e, rfl⟩
  | smul c _ _ hy =>
    obtain ⟨d, rfl⟩ := hy
    exact ⟨c • d, rfl⟩
theorem Reaches.nodes_analytic (h : Reaches l f g) (hf : f.Initial)
    {a : ι → ℝ} (ha : a ∈ g.domain) : ∀ z ∈ g.nodes, AnalyticAt ℝ z a := by
  let P : Submodule ℝ ((ι → ℝ) → ℝ) :=
    { carrier := {z | AnalyticAt ℝ z a}
      zero_mem' := analyticAt_const
      add_mem' := fun h h' => h.add h'
      smul_mem' := fun _ _ h => h.const_smul }
  refine h.forward_substitute P (fun z hz => ?_) (fun z hz he => ?_)
  · obtain ⟨d, rfl⟩ := hf.linear hz
    exact d.analyticAt a
  · change AnalyticAt ℝ (Real.log ∘ z) a
    exact (analyticAt_log (ha z hz)).comp (show AnalyticAt ℝ z a from he)
theorem Reaches.open_domain (h : Reaches l f g) (hf : f.Initial) : IsOpen g.domain := by
  refine isOpen_iff_mem_nhds.mpr fun a ha => g.dependent.eventually_all.mpr fun z hz => ?_
  have hz' := h.nodes_analytic hf ha z (Finset.mem_union_left _ (h.valid.dep hz))
  exact hz'.continuousAt.eventually (lt_mem_nhds (ha z hz))
theorem Reaches.chart_analytic (h : Reaches l f g) (hf : f.Initial) :
    AnalyticOnNhd ℝ g.chart g.domain :=
  fun _ ha => AnalyticAt.pi fun i => h.nodes_analytic hf ha _ (coords_subset_nodes g i.2)
/-- The inverse expressions use only finite linear combinations and
exponentials, so they are analytic on the entire coordinate space. -/
theorem Reaches.exists_inverse [l.NeBot] (h : Reaches l f g) (hf : f.Initial) :
    ∃ Ψ : Space g → ι → ℝ, (∀ y, AnalyticAt ℝ Ψ y) ∧ ∀ a ∈ g.domain, Ψ (g.chart a) = a := by
  let P : Submodule ℝ ((ι → ℝ) → ℝ) :=
    { carrier := {z | ∃ F : Space g → ℝ, (∀ y, AnalyticAt ℝ F y) ∧
          ∀ a ∈ g.domain, F (g.chart a) = z a}
      zero_mem' := ⟨0, fun _ => analyticAt_const, fun _ _ => rfl⟩
      add_mem' := by
        rintro _ _ ⟨F, hf, he⟩ ⟨G, hg, he'⟩
        exact ⟨F + G, fun y => (hf y).add (hg y), fun a ha => congrArg₂ (· + ·) (he a ha) (he' a ha)⟩
      smul_mem' := by
        rintro c _ ⟨F, hf, he⟩
        exact ⟨c • F, fun y => (hf y).const_smul, fun a ha => congrArg (c • ·) (he a ha)⟩ }
  have hc : Submodule.span ℝ (↑g.nodes : Set ((ι → ℝ) → ℝ)) ≤ P := by
    refine h.valid.back_substitute P ⟨1, fun _ => analyticAt_const, fun _ _ => rfl⟩ ?_ ?_
    · intro z hz
      let d : Space g →L[ℝ] ℝ := ContinuousLinearMap.proj (⟨z, hz⟩ : g.coords)
      exact ⟨d, d.analyticAt, fun _ _ => rfl⟩
    · rintro z hz ⟨F, hF, he⟩
      exact ⟨Real.exp ∘ F, fun y => (hF y).rexp, fun a ha =>
        (congrArg Real.exp (he a ha)).trans (Real.exp_log (ha z hz))⟩
  have hp : ∀ i : ι, (fun x : ι → ℝ => x i) ∈ P := by
    intro i
    apply hc
    refine Submodule.span_mono (Finset.union_subset_union h.scales h.ordinary) ?_
    change _ ∈ Submodule.span ℝ (↑f.nodes : Set ((ι → ℝ) → ℝ))
    rw [hf.span]
    exact Submodule.subset_span (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  choose F hF he using hp
  exact ⟨fun y i => F i y, fun y => AnalyticAt.pi fun i => hF i y, fun a ha =>
    funext fun i => he i a ha⟩
/-- Full rank and equal dimensions in Lemma 4.10. -/
theorem Reaches.regular [l.NeBot] (h : Reaches l f g) (hf : f.Initial) :
    g.coords.card = Fintype.card ι ∧ ∀ a ∈ g.domain, Bijective (fderiv ℝ g.chart a) := by
  obtain ⟨Ψ, hΨ, hi⟩ := h.exists_inverse hf
  have hinj : ∀ a ∈ g.domain, Injective (fderiv ℝ g.chart a) := by
    intro a ha
    have hd := ((hΨ (g.chart a)).differentiableAt.hasFDerivAt.comp a
      (h.chart_analytic hf a ha).differentiableAt.hasFDerivAt)
    have he : id =ᶠ[𝓝 a] Ψ ∘ g.chart := by
      filter_upwards [(h.open_domain hf).mem_nhds ha] with b hb
      exact (hi b hb).symm
    have he' := (hd.congr_of_eventuallyEq he).unique (hasFDerivAt_id a)
    exact (show LeftInverse (fderiv ℝ Ψ (g.chart a)) (fderiv ℝ g.chart a) from
      DFunLike.congr_fun he').injective
  have hc : g.coords.card ≤ Fintype.card ι := by
    have hd := h.card_le
    simp only [free, hf.dep, Finset.sdiff_empty] at hd
    exact ((Finset.card_union_le _ _).trans hd).trans hf.card
  obtain ⟨a, ha⟩ := (show ∀ᶠ a in l, a ∈ g.domain from h.valid.domain_mem).exists
  have hd := LinearMap.finrank_le_finrank_of_injective (f := (fderiv ℝ g.chart a).toLinearMap)
    (hinj a ha)
  have he : Module.finrank ℝ (ι → ℝ) = Module.finrank ℝ (Space g) := by
    refine le_antisymm hd ?_
    simpa [Space] using hc
  refine ⟨by simpa [Space] using he.symm, fun a ha => ⟨hinj a ha, ?_⟩⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he
    (f := (fderiv ℝ g.chart a).toLinearMap)).mp (hinj a ha)
/-- Lemma 4.10. The full coordinate transformation is an analytic
diffeomorphism between open sets. -/
theorem Reaches.diffeomorphism [l.NeBot] (h : Reaches l f g) (hf : f.Initial) :
    let D := g.domain
    let U := g.chart '' D
    IsOpen D ∧ D ∈ l ∧ IsOpen U ∧ AnalyticOnNhd ℝ g.chart D ∧
      ∃ Ψ : Space g → ι → ℝ, AnalyticOnNhd ℝ Ψ U ∧ MapsTo Ψ U D ∧
        (∀ x ∈ D, Ψ (g.chart x) = x) ∧ (∀ y ∈ U, g.chart (Ψ y) = y) := by
  obtain ⟨Ψ, hΨ, hleft⟩ := h.exists_inverse hf
  refine ⟨h.open_domain hf, h.valid.domain_mem, ?_, h.chart_analytic hf,
    Ψ, fun y _ => hΨ y, ?_, hleft, ?_⟩
  · refine isOpen_iff_mem_nhds.mpr ?_
    rintro _ ⟨a, ha, rfl⟩
    let e := (LinearEquiv.ofBijective (fderiv ℝ g.chart a).toLinearMap
      ((h.regular hf).2 a ha)).toContinuousLinearEquiv
    have hd : HasStrictFDerivAt g.chart (e : (ι → ℝ) →L[ℝ] Space g) a :=
      (h.chart_analytic hf a ha).hasStrictFDerivAt
    rw [← hd.map_nhds_eq_of_equiv]
    exact image_mem_map ((h.open_domain hf).mem_nhds ha)
  · rintro _ ⟨a, ha, rfl⟩
    rwa [hleft _ ha]
  · rintro _ ⟨a, ha, rfl⟩
    rw [hleft _ ha]
end Frame
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Chart
section -- module Hilbert16.Flags.Existence
open Filter Asymptotics Set
open scoped Topology Classical
namespace Hilbert16.Flags
variable {α : Type*}
end Hilbert16.Flags
end -- module Hilbert16.Flags.Existence
section -- module Hilbert16.Flags.Leading
open Filter Asymptotics Set
open scoped Topology Classical
namespace Hilbert16.Flags
variable {α : Type*} {S : Finset (α → ℝ)} {l : Filter α}
theorem littleO_of_bounded {b z : α → ℝ} (hb : b =O[l] fun _ => (1 : ℝ))
    (hz : Tendsto z l atTop) : b =o[l] z :=
  hb.trans_isLittleO ((isLittleO_const_id_atTop (1 : ℝ)).comp_tendsto hz)
theorem ratio_of_remainder {x z : α → ℝ} {c : ℝ} (hz : Tendsto z l atTop)
    (hr : (x - c • z) =o[l] z) : Tendsto (fun a => x a / z a) l (𝓝 c) := by
  have h := hr.tendsto_div_nhds_zero.add_const c
  rw [zero_add] at h
  refine h.congr' ((hz.eventually_gt_atTop 0).mono fun a ha => ?_)
  simp [sub_div, ha.ne']
theorem positive_coefficient [l.NeBot] {x z : α → ℝ} {c : ℝ}
    (hx : Tendsto x l atTop) (hz : Tendsto z l atTop) (hc : c ≠ 0)
    (hr : (x - c • z) =o[l] z) : 0 < c := by
  have h : 0 ≤ c := ge_of_tendsto (ratio_of_remainder hz hr)
    ((hx.eventually_ge_atTop 0).and (hz.eventually_ge_atTop 0) |>.mono
      fun _ h => div_nonneg h.1 h.2)
  exact lt_of_le_of_ne h hc.symm
namespace Frame
variable {f : Frame α} {d : α → ℝ}
/-- The full triangular equation of a dependent node, including the
actual coefficient of the leading scale in that equation. -/
public structure Equation (f : Frame α) (l : Filter α) (d : α → ℝ) where
  coeff : (α → ℝ) → ℝ
  background : α → ℝ
  child : ↥f.scales
  positive : 0 < coeff child
  height : SameHeight l d child
  smaller : (child.val) =o[l] d
  leading : ∀ y ∈ f.scales, coeff y ≠ 0 → y ≠ child → y =o[l] child.val
  affine : background ∈ Submodule.span ℝ (insert 1 (↑f.ordinary : Set (α → ℝ)))
  converges : ∃ b, Tendsto background l (𝓝 b)
  identity : log d = (∑ y ∈ f.scales, coeff y • y) + background
  remainder : (log d - coeff child • child.val) =o[l] child.val
end Frame
end Hilbert16.Flags
end -- module Hilbert16.Flags.Leading
section -- module Hilbert16.Flags.Layout
open Filter Asymptotics Set
open scoped Topology Classical
noncomputable section
namespace Hilbert16.Flags
variable {α : Type*} {S : Finset (α → ℝ)} {l : Filter α} {n : ℕ}
theorem gap_grows {x y : α → ℝ} (hx : Tendsto x l atTop) (hy : Tendsto y l atTop)
    (h : y =o[l] x) : Tendsto (log x - log y) l atTop := by
  have hp : ∀ᶠ a in l, 0 < y a ∧ 0 < x a :=
    (hy.eventually_gt_atTop 0).and (hx.eventually_gt_atTop 0)
  have hz : Tendsto (fun a => y a / x a) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h.tendsto_div_nhds_zero, hp.mono (fun _ h => div_pos h.1 h.2)⟩
  refine (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hz)).congr' ?_
  filter_upwards [hp] with a h
  simp [log, Real.log_div h.1.ne' h.2.ne']
/-- Compare growth up to a finite iteration of the exponential. This
form of the height ordering is preserved by small changes of anchor. -/
public def Frame.HeightOrder (f : Frame α) (l : Filter α) :=
  ∀ x ∈ f.scales,∀ y ∈ f.scales,∀ k : ℕ,Below l x y ∨ (∀ᶠ a in l,Real.exp^[k] (y a) < x a)
/-- An ordered saturated flag with a chosen equation at each dependent node. -/
public structure Layout (f : Frame α) (l : Filter α) (n : ℕ) where
  valid : f.Valid l
  saturation : f.Saturated l
  heights : f.HeightOrder l
  index : Fin (n+1) ≃ f.scales
  order : ∀ i j, i < j ↔ (index i).val =o[l] (index j).val
  eqn : ∀ d ∈ f.dependent, Frame.Equation f l d
namespace Layout
variable {f : Frame α} (L : Layout f l n) {i j k : Fin (n+1)}
public abbrev scale (i : Fin (n+1)) : α → ℝ := (L.index i).val
public abbrev anchorLog (i : Fin (n+1)) : α → ℝ := log (L.scale i)
public abbrev dep (i : Fin (n+1)) : Prop := L.scale i ∈ f.dependent
public abbrev block (i j : Fin (n+1)) : Prop := SameHeight l (L.scale i) (L.scale j)
public def child (i : Fin (n+1)) : Fin (n+1) :=
  if h : L.dep i then L.index.symm (L.eqn _ h).child else i
public def coeff (i j : Fin (n+1)) : ℝ :=
  if h : L.dep i then (L.eqn _ h).coeff (L.scale j) else 0
public def background (i : Fin (n+1)) : α → ℝ :=
  if h : L.dep i then (L.eqn _ h).background else 0
theorem grows (i : Fin (n+1)) : Tendsto (L.scale i) l atTop :=
  L.valid.scales.grows _ (L.index i).2
theorem grows_anchorLog (i : Fin (n+1)) : Tendsto (L.anchorLog i) l atTop :=
  grows_log (L.grows i)
theorem grows_gap (h : i < j) : Tendsto (L.anchorLog j - L.anchorLog i) l atTop :=
  gap_grows (L.grows j) (L.grows i) ((L.order i j).mp h)
theorem ordered (h : i ≤ j) : L.scale i ≤ᶠ[l] L.scale j := by
  rcases h.eq_or_lt with rfl | h
  · exact .rfl
  · exact (eventually_lt ((L.order _ _).mp h) (L.grows j)).mono fun _ h => h.le
theorem block_between (h : L.block i k) (hij : i ≤ j) (hjk : j ≤ k) : L.block i j :=
  h.between (L.ordered hij) (L.ordered hjk)
theorem scale_child (hi : L.dep i) : L.scale (L.child i) = (L.eqn _ hi).child.val := by
  simp [scale, child, hi]
theorem child_lt (hi : L.dep i) : L.child i < i := by
  apply (L.order _ _).mpr
  change L.scale _ =o[l] L.scale _
  rw [L.scale_child hi]
  exact (L.eqn _ hi).smaller
theorem child_block (hi : L.dep i) : L.block i (L.child i) := by
  unfold block
  rw [L.scale_child hi]
  exact (L.eqn _ hi).height
theorem zero_free : ¬ L.dep 0 := fun hi => (L.child_lt hi).not_ge (Fin.zero_le _)
theorem separated_log (hi : L.dep i) (hj : ¬ L.dep j) (hb : L.block i j) :
    L.anchorLog j =o[l] L.anchorLog i :=
  L.saturation _ hi _ (Finset.mem_sdiff.mpr ⟨(L.index j).2, hj⟩) hb
theorem free_below [l.NeBot] (hi : L.dep i) (hj : ¬ L.dep j) (hb : L.block i j) : j < i := by
  by_contra! h
  exact not_littleO_self (L.grows_anchorLog i)
    ((log_bigO_of_le (L.grows i) (L.ordered h)).trans_isLittleO (L.separated_log hi hj hb))
theorem coeff_pos (hi : L.dep i) : 0 < L.coeff i (L.child i) := by
  rw [coeff, dif_pos hi, L.scale_child hi]
  exact (L.eqn _ hi).positive
theorem coeff_le_child (h : L.coeff i j ≠ 0) : j ≤ L.child i := by
  by_cases hi : L.dep i
  swap
  · simp [coeff, hi] at h
  rw [coeff, dif_pos hi] at h
  by_cases he : j = L.child i
  · exact he.le
  have hne : L.scale j ≠ (L.eqn _ hi).child.val := by
    rw [← L.scale_child hi]
    exact fun he' => he (L.index.injective (Subtype.ext he'))
  apply le_of_lt
  apply (L.order _ _).mpr
  change L.scale _ =o[l] L.scale _
  rw [L.scale_child hi]
  exact (L.eqn _ hi).leading _ (L.index j).2 h hne
theorem relation (hi : L.dep i) :
    L.anchorLog i = (∑ j, L.coeff i j • L.scale j) + L.background i := by
  simp only [coeff, background, dif_pos hi]
  have he := (L.eqn _ hi).identity
  rw [← Finset.sum_coe_sort f.scales] at he
  rw [← L.index.sum_comp] at he
  exact he
theorem log_bigO_child (hi : L.dep i) : L.anchorLog i =O[l] L.scale (L.child i) := by
  rw [L.scale_child hi]
  have hh := (L.eqn _ hi).remainder.isBigO.add
    ((isBigO_refl (L.eqn _ hi).child.val l).const_smul_left ((L.eqn _ hi).coeff (L.eqn _ hi).child))
  simpa only [Pi.sub_apply, sub_add_cancel] using hh
end Layout
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Layout
section -- module Hilbert16.Flags.Structure
open Filter Asymptotics Function
open scoped Topology Classical
noncomputable section
namespace Hilbert16.Flags
variable {α : Type*} {l : Filter α} {x y : α → ℝ}
theorem grows_iterate_exp (hx : Tendsto x l atTop) (k : ℕ) :
    Tendsto (Real.exp^[k] ∘ x) l atTop := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    simpa only [iterate_succ', comp_assoc] using Real.tendsto_exp_atTop.comp ih
theorem Below.iterate (h : Below l x y) (k : ℕ) : Below l (Real.exp^[k] ∘ x) y :=
  (show Below l (Real.exp^[k] ∘ x) x from ⟨k, Eventually.of_forall fun _ => le_rfl⟩).trans h
theorem Below.square (h : Below l x y) (hx : Tendsto x l atTop) :
    Below l (fun a => x a ^ 2) y := by
  have he := (Real.isLittleO_pow_exp_atTop (n := 2)).comp_tendsto hx
  refine Below.trans ?_ h
  exact ⟨1, (eventually_lt he (Real.tendsto_exp_atTop.comp hx)).mono fun _ h => h.le⟩
theorem grows_square (hx : Tendsto x l atTop) : Tendsto (fun a => x a ^ 2) l atTop :=
  (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hx
namespace Layout
variable {f : Frame α} {n : ℕ} (L : Layout f l n) {i j k d : Fin (n+1)}
public def prev (i : Fin (n+1)) : Fin (n+1) := ⟨i.val-1, by omega⟩
theorem prev_lt (hi : i ≠ 0) : prev i < i := by
  have : i.val ≠ 0 := fun he => hi (Fin.ext he)
  change i.val - 1 < i.val
  omega
theorem le_prev (h : j < i) : j ≤ prev i := by unfold prev; simp only [Fin.le_def]; omega
theorem block_symm (h : L.block i j) : L.block j i := ⟨h.2,h.1⟩
theorem block_trans (h : L.block i j) (h' : L.block j k) : L.block i k :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩
public def gap (i : Fin (n+1)) := L.anchorLog i - L.anchorLog (prev i)
/-- The chain starting from a node and ending at the first free node. -/
public inductive Chain (L : Layout f l n) : Fin (n+1) → Fin (n+1) → ℕ → Prop
  | free {i : Fin (n+1)} (h : ¬ L.dep i) : Chain L i i 0
  | step {i j : Fin (n+1)} {m : ℕ} (h : L.dep i) (c : Chain L (L.child i) j m) :
      Chain L i j (m+1)
theorem chain_exists (i : Fin (n+1)) : ∃ p : Fin (n+1) × ℕ, L.Chain i p.1 p.2 := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : L.dep i
    · obtain ⟨⟨j,m⟩, hc⟩ := ih _ (L.child_lt hi)
      exact ⟨(j,m+1), .step hi hc⟩
    · exact ⟨(i,0), .free hi⟩
public def root (i : Fin (n+1)) := (L.chain_exists i).choose.1
public def depth (i : Fin (n+1)) := (L.chain_exists i).choose.2
theorem chain (i : Fin (n+1)) : L.Chain i (L.root i) (L.depth i) := (L.chain_exists i).choose_spec
theorem Chain.endpoints {L : Layout f l n} {m : ℕ} (c : L.Chain i j m) :
    ¬ L.dep j ∧ j ≤ i ∧ L.block i j ∧ (L.dep i → 0 < m) := by
  induction c with
  | free h => exact ⟨h, le_rfl, (sameHeight_equivalence l).refl _, fun he => (h he).elim⟩
  | step h _ ih =>
    exact ⟨ih.1, ih.2.1.trans (L.child_lt h).le,
      L.block_trans (L.child_block h) ih.2.2.1, fun _ => Nat.succ_pos _⟩
theorem root_le (i : Fin (n+1)) : L.root i ≤ i := (L.chain i).endpoints.2.1
/-- A node is capped when it lies strictly between the lowest
dependent node and its leading child. -/
public def Caps (d i : Fin (n+1)) : Prop :=
  L.dep d ∧ i < d ∧ L.child d < i ∧ ∀ j, L.child d ≤ j → j < d → ¬ L.dep j
theorem caps_unique {e} (hd : L.Caps d i) (he : L.Caps e i) : d = e := by
  rcases lt_trichotomy d e with h | h | h
  · exact (he.2.2.2 _ (he.2.2.1.trans hd.2.1).le h hd.1).elim
  · exact h
  · exact (hd.2.2.2 _ (hd.2.2.1.trans he.2.1).le h he.1).elim
public def capped (i : Fin (n+1)) : Prop := ∃ d, L.Caps d i
public def cap (i : Fin (n+1)) : Fin (n+1) := if h : L.capped i then L.child h.choose else i
theorem cap_eq (hd : L.Caps d i) : L.cap i = L.child d := by
  have h : L.capped i := ⟨d,hd⟩
  rw [cap, dif_pos h, L.caps_unique h.choose_spec hd]
theorem cap_spec (hi : L.capped i) :
    L.cap i < i ∧ ¬ L.dep i ∧ ¬ L.dep (prev i) ∧ ¬ L.dep (L.cap i) := by
  obtain ⟨d, hd⟩ := hi
  rw [L.cap_eq hd]
  obtain ⟨_, h, h', hall⟩ := hd
  have hp := prev_lt ((Fin.zero_le _).trans_lt h').ne'
  exact ⟨h', hall _ h'.le h, hall _ (le_prev h') (hp.trans h), hall _ le_rfl (h'.trans h)⟩
theorem caps_range [l.NeBot] (hd : L.dep d) (hp : ¬ L.dep (prev d)) :
    (∀ j, L.child d ≤ j → j < d → ¬ L.dep j) ∧
    ∀ j, L.child d < j → j < d → L.Caps d j := by
  have hh : L.block (L.child d) d := L.block_symm (L.child_block hd)
  have hpd := prev_lt ((Fin.zero_le _).trans_lt (L.child_lt hd)).ne'
  have hpre := L.block_between hh (le_prev (L.child_lt hd)) hpd.le
  have h : ∀ j, L.child d ≤ j → j < d → ¬ L.dep j := by
    intro j hj hj' hdep
    have hb := L.block_trans (L.block_symm (L.block_between hh hj hj'.le)) hpre
    exact (L.free_below hdep hp hb).not_ge (le_prev hj')
  exact ⟨h, fun _ hj hj' => ⟨hd, hj', hj, h⟩⟩
theorem cap_small (hi : L.capped i) : L.gap i =o[l] L.scale (L.cap i) := by
  obtain ⟨d,hd⟩ := hi
  rw [L.cap_eq hd]
  have hfree := hd.2.2.2 _ hd.2.2.1.le hd.2.1
  have hc := L.child_block hd.1
  have hb := L.block_trans hc (L.block_between (L.block_symm hc) hd.2.2.1.le hd.2.1.le)
  have hlog := (L.separated_log hd.1 hfree hb).trans_isBigO (L.log_bigO_child hd.1)
  have hp := prev_lt ((Fin.zero_le _).trans_lt hd.2.2.1).ne'
  refine (bigO_of_eventuallyLE (L.grows_gap hp) ?_).trans_isLittleO hlog
  exact ((L.grows_anchorLog (prev i)).eventually_ge_atTop 0).mono fun _ h => sub_le_self _ h
/-- Every finite tower over the smaller block is negligible
relative to the logarithm of an index in the larger block. -/
theorem between_blocks (hji : j < i) (hb : ¬ L.block i j) {x : α → ℝ}
    (hx : Tendsto x l atTop) (h : Below l x (L.scale j)) : x =o[l] L.anchorLog i := by
  have h' : ¬ Below l (L.scale i) (L.scale j) :=
    fun he => hb ⟨he, Below.of_le (L.ordered hji.le)⟩
  obtain ⟨k, hk⟩ := h.iterate 2
  have hgt := (L.heights _ (L.index i).2 _ (L.index j).2 k).resolve_left h'
  have he : (Real.exp ∘ x) ≤ᶠ[l] L.anchorLog i := by
    filter_upwards [hk, hgt, (L.grows i).eventually_gt_atTop 0] with a ha ha' hp
    exact (Real.le_log_iff_exp_le hp).mpr (ha.trans ha'.le)
  have he' := Real.tendsto_exp_atTop.comp hx
  exact ((log_littleO he').congr_left fun _ => Real.log_exp _).trans_isBigO
    (bigO_of_eventuallyLE he' he)
public def tower (j : Fin (n+1)) : α → ℝ :=
  fun a => Real.exp^[L.depth j - 1] (L.scale (L.root j) a ^ 2)
theorem tower_grows (j : Fin (n+1)) : Tendsto (L.tower j) l atTop :=
  grows_iterate_exp (grows_square (L.grows _)) _
theorem tower_small [l.NeBot] (hi : ¬ L.dep i) (hj : L.dep j) (hji : j < i) :
    (fun a => L.tower j a ^ 2) =o[l] L.anchorLog i := by
  have hne : ¬ L.block i j := fun h => hji.not_gt (L.free_below hj hi (L.block_symm h))
  have hb := (L.chain j).endpoints.2.2.1.2
  exact L.between_blocks hji hne (grows_square (L.tower_grows j))
    (((hb.square (L.grows _)).iterate _).square (L.tower_grows j))
theorem background_converges (i : Fin (n+1)) : ∃ b, Tendsto (L.background i) l (𝓝 b) := by
  unfold background
  split_ifs with h
  · exact (L.eqn _ h).converges
  · exact ⟨0, tendsto_const_nhds⟩
/-- Lemma 4.12(4), including the case in which leading terms
cancel before the first nonzero coefficient of the difference. -/
theorem positive_difference [l.NeBot] (hi : L.dep i) (hj : L.dep j) (hji : j < i) :
    ∃ k < i, L.coeff j k < L.coeff i k ∧ ∀ h > k, L.coeff j h = L.coeff i h := by
  let c := fun k => L.coeff i k - L.coeff j k
  let b := L.background i - L.background j
  have hb : ∃ a, Tendsto b l (𝓝 a) := ⟨_, (L.background_converges i).choose_spec.sub
    (L.background_converges j).choose_spec⟩
  let x := L.anchorLog i - L.anchorLog j
  have hx := L.grows_gap hji
  have he : x = (∑ k, c k • L.scale k) + b := by
    simp only [x, b, c, L.relation hi, L.relation hj, sub_smul, Finset.sum_sub_distrib]
    abel
  let S := Finset.univ.filter (fun k => c k ≠ 0)
  have hs : S.Nonempty := by
    by_contra hh
    have hc : ∀ k, c k = 0 := by
      intro k
      by_contra hn
      exact hh ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩⟩
    simp only [hc, zero_smul, Finset.sum_const_zero, zero_add] at he
    change Tendsto x l atTop at hx
    rw [he] at hx
    exact not_tendsto_nhds_of_tendsto_atTop hx _ hb.choose_spec
  let k := S.max' hs
  have hkc : c k ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hs)).2
  have hle : ∀ h, c h ≠ 0 → h ≤ k := fun h hh =>
    S.le_max' h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
  have hki : k < i := by
    rcases ne_or_eq (L.coeff i k) 0 with h | h
    · exact (L.coeff_le_child h).trans_lt (L.child_lt hi)
    have h' : L.coeff j k ≠ 0 := fun h' => hkc (by simp [c, h, h'])
    exact ((L.coeff_le_child h').trans_lt (L.child_lt hj)).trans hji
  have hr : (x - c k • L.scale k) =o[l] L.scale k := by
    rw [he, ← Finset.sum_erase_add _ _ (Finset.mem_univ k), add_right_comm, add_sub_cancel_right]
    have hs' : (∑ h ∈ Finset.univ.erase k, c h • L.scale h) =o[l] L.scale k := by
      refine IsLittleO.sum fun h hh => ?_
      by_cases hn : c h = 0
      · rw [hn, zero_smul]; exact isLittleO_zero _ _
      · have h' := lt_of_le_of_ne (hle h hn) (Finset.mem_erase.mp hh).1
        exact ((L.order h k).mp h').const_smul_left _
    exact hs'.add (littleO_of_bounded (isBigO_const_of_tendsto hb.choose_spec one_ne_zero)
      (L.grows k))
  refine ⟨k, hki, sub_pos.mp (positive_coefficient hx (L.grows k) hkc hr), ?_⟩
  intro h hh
  by_contra he'
  exact hh.not_ge (hle h (sub_ne_zero.mpr (Ne.symm he')))
end Layout
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Structure
section -- module Hilbert16.Flags.Path
open Filter Asymptotics Function
open scoped Topology Classical
noncomputable section
namespace Hilbert16.Flags.Layout
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) {i j k : Fin (n+1)}
public def eta (i : Fin (n+1)) (a : α) : ℝ :=
  max (Real.sqrt (L.gap i a / L.scale (L.cap i) a)) (Real.exp (-Real.sqrt (L.anchorLog 0 a)))
public def anchorCap (i : Fin (n+1)) (a : α) : ℝ := L.eta i a * L.scale (L.cap i) a
theorem eta_pos (i : Fin (n+1)) (a : α) : 0 < L.eta i a :=
  (Real.exp_pos _).trans_le (le_max_right ..)
theorem eta_tends_zero (hi : L.capped i) : Tendsto (L.eta i) l (𝓝 0) := by
  have hs := (L.cap_small hi).tendsto_div_nhds_zero.sqrt
  have he := Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (Real.tendsto_sqrt_atTop.comp (L.grows_anchorLog 0)))
  have hh := hs.max he
  rw [Real.sqrt_zero, max_self] at hh
  exact hh
theorem gap_negligible (hi : L.capped i) : L.gap i =o[l] L.anchorCap i := by
  have hp := prev_lt ((Fin.zero_le _).trans_lt (L.cap_spec hi).1).ne'
  refine isLittleO_iff.mpr fun c hc => ?_
  filter_upwards [(L.grows_gap hp).eventually_gt_atTop 0,
    (L.grows (L.cap i)).eventually_gt_atTop 0,
    (L.eta_tends_zero hi).eventually (gt_mem_nhds hc)] with a hg hz he
  let g := L.gap i a
  let z := L.scale (L.cap i) a
  let e := L.eta i a
  change 0 < g at hg
  change ‖g‖ ≤ c * ‖e*z‖
  rw [Real.norm_of_nonneg hg.le, Real.norm_of_nonneg (mul_pos (L.eta_pos i a) hz).le]
  have he' : Real.sqrt (g / z) ≤ e := le_max_left ..
  have h := (Real.sq_sqrt (div_pos hg hz).le).symm.trans_le
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) he' 2)
  have := (div_le_iff₀ hz).mp h
  calc
    g ≤ e^2*z := this
    _ = e*(e*z) := by ring
    _ ≤ c*(e*z) := mul_le_mul_of_nonneg_right he.le (mul_pos (L.eta_pos i a) hz).le
theorem gap_lt_cap (hi : L.capped i) : ∀ᶠ a in l, L.gap i a < L.anchorCap i a := by
  filter_upwards [(L.gap_negligible hi).bound (by norm_num : (0 : ℝ) < 1/2),
    (L.grows (L.cap i)).eventually_gt_atTop 0] with a ha hz
  have hp : 0 < L.anchorCap i a := mul_pos (L.eta_pos _ _) hz
  rw [Real.norm_of_nonneg hp.le, Real.norm_eq_abs] at ha
  linarith [le_abs_self (L.gap i a)]
public def slow (i : Fin (n+1)) (a : α) : ℝ :=
  if i = 0 then L.anchorLog 0 a
  else if L.dep (prev i) then L.anchorLog i a - L.tower (prev i) a ^ 2
  else if L.capped i then L.gap i a * L.anchorCap i a / (L.anchorCap i a - L.gap i a)
  else L.gap i a
theorem slow_grows [l.NeBot] (hi : ¬ L.dep i) : Tendsto (L.slow i) l atTop := by
  by_cases h0 : i = 0
  · subst i; exact L.grows_anchorLog 0
  have hg := L.grows_gap (prev_lt h0)
  by_cases hp : L.dep (prev i)
  · have h := (L.tower_small hi hp (prev_lt h0)).bound (by norm_num : (0 : ℝ) < 1/2)
    refine tendsto_atTop_mono' l ?_ ((L.grows_anchorLog i).atTop_div_const (by norm_num : (0 : ℝ)<2))
    filter_upwards [h, (L.grows_anchorLog i).eventually_gt_atTop 0] with a ha ha'
    rw [Real.norm_of_nonneg ha'.le, Real.norm_of_nonneg (sq_nonneg _)] at ha
    simp only [slow, h0, hp, ↓reduceIte]
    linarith
  by_cases hc : L.capped i
  · refine tendsto_atTop_mono' l ?_ hg
    filter_upwards [L.gap_lt_cap hc] with a ha
    simp only [slow, h0, hp, hc, ↓reduceIte]
    change L.gap i a ≤ _
    rw [le_div_iff₀ (sub_pos.mpr ha)]
    nlinarith [sq_nonneg (L.gap i a)]
  · unfold slow; simp only [h0, hp, hc, ↓reduceIte]; exact hg
/-- The one-step rules of Construction 4.15. -/
public def rule (a : α) (i : Fin (n+1)) (b s : ℂ) (F : Fin (n+1) → ℂ) : ℂ :=
  let x := L.slow i a * Complex.exp s
  if L.dep i then (∑ j, L.coeff i j * Complex.exp (F j)) + b
  else if i = 0 then x
  else if L.dep (prev i) then
    (Complex.exp^[L.depth (prev i)-1] (Complex.exp (F (L.root (prev i))) ^ 2)) ^ 2 + x
  else if L.capped i then
    let y := L.eta i a * Complex.exp (F (L.cap i))
    F (prev i) + x*y/(x+y)
  else F (prev i) + x
theorem rule_congr {a : α} {b b' s : ℂ} {F G : Fin (n+1) → ℂ} (hb : L.dep i → b = b')
    (h : ∀ j < i, (L.dep j → L.dep i) → F j = G j) :
    L.rule a i b s F = L.rule a i b' s G := by
  unfold rule
  split_ifs with hd h0 hp hc
  · rw [hb hd]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hz : L.coeff i j = 0
    · simp [hz]
    · rw [h j ((L.coeff_le_child hz).trans_lt (L.child_lt hd)) (fun _ => hd)]
  · rfl
  · rw [h _ ((L.root_le _).trans_lt (prev_lt h0)) (fun he => ((L.chain _).endpoints.1 he).elim)]
  · rw [h _ (prev_lt h0) (fun he => (hp he).elim),
      h _ (L.cap_spec hc).1 (fun he => ((L.cap_spec hc).2.2.2 he).elim)]
  · rw [h _ (prev_lt h0) (fun he => (hp he).elim)]
/-- The prescribed complex logarithm along a path. -/
public def path (a : α) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) (s : ℂ) : ℂ :=
  L.rule a i (b i s) s (fun j => if j < i then path a b j s else 0)
termination_by i.val
theorem path_rule (a : α) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) (s : ℂ) :
    L.path a b i s = L.rule a i (b i s) s (fun j => L.path a b j s) := by
  rw [path]
  exact L.rule_congr (fun _ => rfl) (fun _ h _ => if_pos h)
/-- The free paths are independent of the background test. -/
theorem free_path_independent (a : α) (b b' : Fin (n+1) → ℂ → ℂ) (s : ℂ) (hi : ¬ L.dep i) :
    L.path a b i s = L.path a b' i s := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [L.path_rule a b, L.path_rule a b']
    exact L.rule_congr (fun h => (hi h).elim) fun j hj h => ih j hj (mt h hi)
public def realRule (a : α) (i : Fin (n+1)) (b s : ℝ) (F : Fin (n+1) → ℝ) : ℝ :=
  let x := L.slow i a * Real.exp s
  if L.dep i then (∑ j, L.coeff i j * Real.exp (F j)) + b
  else if i = 0 then x
  else if L.dep (prev i) then
    (Real.exp^[L.depth (prev i)-1] (Real.exp (F (L.root (prev i))) ^ 2)) ^ 2 + x
  else if L.capped i then
    let y := L.eta i a * Real.exp (F (L.cap i))
    F (prev i) + x*y/(x+y)
  else F (prev i) + x
theorem cast_exp_iterate (m : ℕ) (x : ℝ) :
    (Real.exp^[m] x : ℂ) = Complex.exp^[m] (x : ℂ) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterate_succ_apply', iterate_succ_apply', Complex.ofReal_exp, ih]
theorem cast_rule (a : α) (i : Fin (n+1)) (b s : ℝ) (F : Fin (n+1) → ℝ) :
    (L.realRule a i b s F : ℂ) = L.rule a i b s (fun j => ↑(F j)) := by
  unfold realRule rule
  split_ifs <;> push_cast <;> try rfl
  rw [cast_exp_iterate]
  push_cast
  rfl
variable {a : α} {b : Fin (n+1) → ℂ → ℂ}
public structure Ready (L : Layout f l n) (a : α) : Prop where
  positive : ∀ i, 0 < L.scale i a
  slow : ∀ i, ¬ L.dep i → 0 < L.slow i a
  caps : ∀ i, L.capped i → L.gap i a < L.anchorCap i a
theorem eventually_ready [l.NeBot] : ∀ᶠ a in l, L.Ready a := by
  have hs : ∀ᶠ a in l, ∀ i, ¬ L.dep i → 0 < L.slow i a := eventually_all.mpr fun i => by
    by_cases hi : L.dep i
    · exact Eventually.of_forall fun _ h => (h hi).elim
    · exact ((L.slow_grows hi).eventually_gt_atTop 0).mono fun _ h _ => h
  have hc : ∀ᶠ a in l, ∀ i, L.capped i → L.gap i a < L.anchorCap i a :=
    eventually_all.mpr fun i => by
      by_cases hi : L.capped i
      · exact (L.gap_lt_cap hi).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => (hi h).elim
  filter_upwards [eventually_all.mpr (fun i => (L.grows i).eventually_gt_atTop 0), hs, hc]
    with a ha hs hc
  exact ⟨ha, hs, hc⟩
theorem cap_recovery {x y : ℝ} (hy : 0 < y) (h : x < y) :
    (x*y/(y-x))*y / (x*y/(y-x) + y) = x := by
  have hd : y-x ≠ 0 := (sub_pos.mpr h).ne'
  have he : x*y/(y-x) + y = y^2/(y-x) := by field_simp; ring
  rw [he]
  field_simp
theorem realRule_anchor (ha : L.Ready a) (i : Fin (n+1)) :
    L.realRule a i (L.background i a) 0 (fun j => L.anchorLog j a) = L.anchorLog i a := by
  have he : ∀ j, Real.exp (L.anchorLog j a) = L.scale j a := fun j => Real.exp_log (ha.positive j)
  simp only [realRule, he, Real.exp_zero, mul_one]
  split_ifs with hd h0 hp hc
  · simpa [Finset.sum_apply] using (congrFun (L.relation hd) a).symm
  · subst i; rfl
  · change L.tower (prev i) a ^ 2 + L.slow i a = _
    simp [slow, h0, hp]
  · change _ + L.slow i a * L.anchorCap i a / (L.slow i a + L.anchorCap i a) = _
    simp only [slow, h0, hp, hc, ↓reduceIte]
    have hy : 0 < L.anchorCap i a := mul_pos (L.eta_pos _ _) (ha.positive _)
    rw [cap_recovery hy (ha.caps i hc)]
    simp [gap]
  · simp [slow, h0, hp, hc, gap]
/-- Every logarithm takes its original anchor value if the test
interpolates the ordinary backgrounds there. -/
theorem path_anchor (ha : L.Ready a) (hb : ∀ i, L.dep i → b i 0 = L.background i a)
    (i : Fin (n+1)) : L.path a b i 0 = L.anchorLog i a := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have he := L.cast_rule a i (L.background i a) 0 (fun j => L.anchorLog j a)
    rw [L.realRule_anchor ha, Complex.ofReal_zero] at he
    rw [L.path_rule, he]
    exact L.rule_congr (hb i) (fun j hj _ => ih j hj)
public def realPath (a : α) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) (u : ℝ) : ℝ :=
  (L.path a b i u).re
/-- Real tests give real paths. -/
theorem path_real (u : ℝ) (hb : ∀ i, L.dep i → (b i u).im = 0) (i : Fin (n+1)) :
    L.path a b i u = (L.realPath a b i u : ℂ) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    let F := fun j => L.realPath a b j u
    have he : L.path a b i u = (L.realRule a i (b i u).re u F : ℂ) := by
      rw [L.path_rule, L.cast_rule]
      exact L.rule_congr (fun h => Complex.ext rfl (hb i h)) (fun j hj _ => ih j hj)
    unfold realPath
    rw [he, Complex.ofReal_re]
theorem realPath_rule (u : ℝ) (hb : ∀ i, L.dep i → (b i u).im = 0) (i : Fin (n+1)) :
    L.realPath a b i u = L.realRule a i (b i u).re u (fun j => L.realPath a b j u) := by
  apply Complex.ofReal_injective
  rw [← L.path_real u hb, L.path_rule, L.cast_rule]
  exact L.rule_congr (fun h => Complex.ext rfl (hb i h)) (fun j _ _ => L.path_real u hb j)
public def denominator (a : α) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) (s : ℂ) : ℂ :=
  L.slow i a * Complex.exp s + L.eta i a * Complex.exp (L.path a b (L.cap i) s)
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Path
section -- module Hilbert16.Flags.Journey.Approach
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
variable {α β γ : Type*} {l : Filter α} {m : Filter β} {s : Filter γ}
  {f : Frame α} {n : ℕ} (L : Layout f l n)
  {a : β → α} {u v : β → ℝ} {π : γ → β}
public def FixedAnchor (x : α) := L.Ready x ∧ 1 ≤ L.anchorLog 0 x
public def Approach (m : Filter β) (a : β → α) (u : β → ℝ) :=
  Tendsto a m l ∨ ∃ x,L.FixedAnchor x ∧ a =ᶠ[m] (fun _ => x) ∧ Tendsto u m atTop
variable {L} (h : L.Approach m a u)
include h
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Journey.Approach
section -- module Hilbert16.Flags.Growth
open Filter Asymptotics Function
open scoped Topology Classical
noncomputable section
namespace Hilbert16.Flags
variable {α β : Type*} {g : Filter β} {x y : β → ℝ}
theorem grows_of_remainder {c : ℝ} (hy : Tendsto y g atTop) (hc : 0 < c)
    (hr : (x - c • y) =o[g] y) : Tendsto x g atTop := by
  refine tendsto_atTop_mono' g ?_ (hy.const_mul_atTop (half_pos hc))
  filter_upwards [hy.eventually_gt_atTop 0, hr.bound (half_pos hc)] with a ha hb
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_of_pos ha] at hb
  linarith [(neg_le_of_abs_le hb)]
theorem bound_of_remainder {c : ℝ} (hr : (x - c • y) =o[g] y) : x =O[g] y := by
  simpa only [Pi.sub_apply, sub_add_cancel] using hr.isBigO.add ((isBigO_refl y g).const_smul_left c)
theorem grows_sub_of_littleO (hx : Tendsto x g atTop) (h : y =o[g] x) :
    Tendsto (x - y) g atTop := by
  refine grows_of_remainder hx one_pos ?_
  rw [one_smul, sub_sub_cancel_left]
  exact h.neg_left
theorem exp_littleO (h : Tendsto (x - y) g atTop) :
    (Real.exp ∘ y) =o[g] (Real.exp ∘ x) := by
  refine isLittleO_of_tendsto (fun _ h => (Real.exp_ne_zero _ h).elim) ?_
  have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)
  simpa only [comp_def, Pi.sub_apply, neg_sub, Real.exp_sub] using he
theorem littleO_square (hx : Tendsto x g atTop) : x =o[g] (fun a => x a ^ 2) := by
  have h := ((isLittleO_const_id_atTop (1 : ℝ)).comp_tendsto hx).mul_isBigO (isBigO_refl x g)
  simpa [pow_two] using h
theorem dominant_sum {ι : Type*} [Fintype ι] {z : ι → β → ℝ} {c : ι → ℝ}
    {b : β → ℝ} {k : ι} (hb : b =o[g] z k)
    (hs : ∀ j, j ≠ k → c j ≠ 0 → z j =o[g] z k) :
    ((∑ j, c j • z j) + b - c k • z k) =o[g] z k := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k), add_right_comm, add_sub_cancel_right]
  have hsum : (∑ j ∈ Finset.univ.erase k, c j • z j) =o[g] z k := by
    refine IsLittleO.sum fun j hj => ?_
    by_cases h : c j = 0
    · rw [h, zero_smul]; exact isLittleO_zero _ _
    · exact (hs j (Finset.mem_erase.mp hj).1 h).const_smul_left _
  exact hsum.add hb
public def harmonic (x y : ℝ) : ℝ := x*y/(x+y)
theorem harmonic_bounds {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    min x y / 2 ≤ harmonic x y ∧ harmonic x y ≤ min x y := by
  unfold harmonic
  rw [le_div_iff₀ (add_pos hx hy), le_min_iff, div_le_iff₀ (add_pos hx hy),
    div_le_iff₀ (add_pos hx hy)]
  refine ⟨?_, by nlinarith, by nlinarith⟩
  nlinarith [mul_le_mul_of_nonneg_right (min_le_left x y) hy.le,
    mul_le_mul_of_nonneg_right (min_le_right x y) hx.le]
theorem harmonic_grows (hx : Tendsto x g atTop) (hy : Tendsto y g atTop) :
    Tendsto (fun a => harmonic (x a) (y a)) g atTop := by
  refine tendsto_atTop.mpr fun M => ?_
  filter_upwards [hx.eventually_gt_atTop 0, hy.eventually_gt_atTop 0,
    hx.eventually_ge_atTop (2*M), hy.eventually_ge_atTop (2*M)] with a hp hq ha hb
  linarith [(harmonic_bounds hp hq).1, le_min ha hb]
namespace Layout
variable {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n} {i j k : Fin (n+1)}
public def headTower (k : ℕ) (z : β → ℝ) : β → ℝ := fun a => Real.exp^[k] (z a ^ 2)
theorem headTower_grows (k : ℕ) (hx : Tendsto x g atTop) :
    Tendsto (headTower k x) g atTop := grows_iterate_exp (grows_square hx) k
theorem Chain.lt_tower {m : ℕ} {F : Fin (n+1) → β → ℝ} (hc : L.Chain i j m)
    (hg : ∀ k ≤ i, Tendsto (F k) g atTop)
    (ho : ∀ k ≤ i, L.dep k → F k =O[g] (Real.exp ∘ F (L.child k))) (hm : 0 < m) :
    F i =o[g] headTower (m-1) (Real.exp ∘ F j) := by
  induction hc with
  | free h => contradiction
  | @step i j m hi hc ih =>
    rw [Nat.add_sub_cancel]
    have hj := (hc.endpoints.2.1.trans (L.child_lt hi).le)
    have he := Real.tendsto_exp_atTop.comp (hg _ hj)
    cases m with
    | zero =>
      cases hc
      exact (ho _ le_rfl hi).trans_isLittleO (littleO_square he)
    | succ m =>
      have hlt := ih (fun k hk => hg k (hk.trans (L.child_lt hi).le))
        (fun k hk => ho k (hk.trans (L.child_lt hi).le)) (Nat.succ_pos m)
      have hh := exp_littleO (grows_sub_of_littleO (headTower_grows m he) hlt)
      have het : headTower (m+1) (Real.exp ∘ F j) = Real.exp ∘ headTower m (Real.exp ∘ F j) :=
        funext fun _ => iterate_succ_apply' _ _ _
      rw [het]
      exact (ho _ le_rfl hi).trans_isLittleO hh
/-- The path samples. The filter on samples can be strictly finer
than the filter obtained from the anchors alone. -/
public structure Ray (L : Layout f l n) (g : Filter β) where
  anchor : β → α
  height : β → ℝ
  far : L.Approach g anchor height
  backstep : ℝ
  lower : ∀ᶠ a in g, -backstep ≤ height a
  test : β → Fin (n+1) → ℂ → ℂ
  real : ∀ a i, L.dep i → (test a i (height a)).im = 0
  bounded : ∀ i, L.dep i → (fun a => (test a i (height a)).re) =O[g] (fun _ => (1 : ℝ))
namespace Ray
variable (R : L.Ray g)
public def F (i : Fin (n+1)) (a : β) := L.realPath (R.anchor a) (R.test a) i (R.height a)
public abbrev Z (i : Fin (n+1)) := Real.exp ∘ R.F i
public def bg (i : Fin (n+1)) (a : β) := (R.test a i (R.height a)).re
public def X (i : Fin (n+1)) (a : β) := L.slow i (R.anchor a) * Real.exp (R.height a)
public def Y (i : Fin (n+1)) (a : β) := L.eta i (R.anchor a) * R.Z (L.cap i) a
public def G (i : Fin (n+1)) := R.F i - R.F (prev i)
public def T (i : Fin (n+1)) := headTower (L.depth i-1) (R.Z (L.root i))
theorem eq_rule (i : Fin (n+1)) (a : β) :
    R.F i a = L.realRule (R.anchor a) i (R.bg i a) (R.height a) (fun j => R.F j a) :=
  L.realPath_rule _ (R.real a) _
theorem eq_dep (hi : L.dep i) : R.F i = (∑ j, L.coeff i j • R.Z j) + R.bg i := by
  ext a
  rw [R.eq_rule]
  simp [realRule, hi, Finset.sum_apply, Z]
theorem eq_zero : R.F 0 = R.X 0 := by
  ext a
  rw [R.eq_rule]
  simp [realRule, L.zero_free, X]
theorem eq_tower (hi : ¬ L.dep i) (h0 : i ≠ 0) (hd : L.dep (prev i)) :
    R.F i = (fun a => R.T (prev i) a ^ 2) + R.X i := by
  ext a
  rw [R.eq_rule]
  simp [realRule, hi, h0, hd, X, T, Z, headTower]
theorem eq_cap (hi : L.capped i) : R.G i = fun a => harmonic (R.X i a) (R.Y i a) := by
  obtain ⟨hle, hfree, hp, _⟩ := L.cap_spec hi
  have h0 := ((Fin.zero_le _).trans_lt hle).ne'
  ext a
  change R.F i a - _ = _
  rw [R.eq_rule]
  simp [realRule, hi, h0, hp, hfree, harmonic, X, Y, Z]
theorem eq_slow (hi : ¬ L.dep i) (h0 : i ≠ 0) (hd : ¬ L.dep (prev i)) (hc : ¬ L.capped i) :
    R.G i = R.X i := by
  ext a
  change R.F i a - _ = _
  rw [R.eq_rule]
  simp [realRule, hi, h0, hd, hc, X]
theorem grows_X_fixed (hi : ¬ L.dep i) {b : α} (hb : L.FixedAnchor b)
    (he : R.anchor =ᶠ[g] (fun _ => b)) (hu : Tendsto R.height g atTop) :
    Tendsto (R.X i) g atTop := by
  refine ((Real.tendsto_exp_atTop.comp hu).const_mul_atTop (hb.1.slow i hi)).congr' ?_
  filter_upwards [he] with a ha
  rw [X,ha]
  rfl
theorem grows_X [l.NeBot] (hi : ¬ L.dep i) : Tendsto (R.X i) g atTop := by
  rcases R.far with hf | ⟨b,hb,he,hu⟩
  swap; exact R.grows_X_fixed hi hb he hu
  have h := (L.slow_grows hi).comp hf
  refine tendsto_atTop_mono' g ?_ (h.atTop_mul_const (Real.exp_pos (-R.backstep)))
  filter_upwards [R.lower, h.eventually_gt_atTop 0] with a ha h'
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ha) h'.le
theorem Y_positive (i : Fin (n+1)) (a : β) : 0 < R.Y i a :=
  mul_pos (L.eta_pos _ _) (Real.exp_pos _)
/-- The anchor floor works on every fixed backstep. -/
theorem cap_floor (h : R.F 0 ≤ᶠ[g] R.F (L.cap i)) :
    ∀ᶠ a in g, 3/4 * R.F (L.cap i) a ≤ Real.log (R.Y i a) := by
  rcases R.far with hf | ⟨b,hb,he,hu⟩
  swap
  · have h₀ := (R.eq_zero.symm ▸ R.grows_X_fixed L.zero_free hb he hu : Tendsto (R.F 0) g atTop)
    filter_upwards [h₀.eventually_ge_atTop (-4*Real.log (L.eta i b)),h,he] with x hx hv he
    change _ ≤ Real.log (L.eta i (R.anchor x) * Real.exp (R.F (L.cap i) x))
    rw [he,Real.log_mul (L.eta_pos _ _).ne' (Real.exp_ne_zero _),Real.log_exp]
    linarith
  let c := Real.exp (-R.backstep)
  have hc : 0 < c := Real.exp_pos _
  let W := L.anchorLog 0 ∘ R.anchor
  have hw : Tendsto W g atTop := (L.grows_anchorLog 0).comp hf
  have hroot := (Real.tendsto_sqrt_atTop.comp hw).eventually_ge_atTop (4/c)
  rw [R.eq_zero] at h
  filter_upwards [hw.eventually_ge_atTop 0, hroot, R.lower, h] with a ha hr hb hle
  have hx : W a * c ≤ R.F (L.cap i) a :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb) ha).trans hle
  have hsq : 4 * Real.sqrt (W a) ≤ W a * c := by
    calc
      _ ≤ (Real.sqrt (W a) * c) * Real.sqrt (W a) :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hr) (Real.sqrt_nonneg _)
      _ = _ := by rw [mul_right_comm, ← pow_two, Real.sq_sqrt ha]
  have he : -Real.sqrt (W a) ≤ Real.log (L.eta i (R.anchor a)) :=
    (Real.le_log_iff_exp_le (L.eta_pos _ _)).mpr (le_max_right ..)
  change _ ≤ Real.log (L.eta i (R.anchor a) * Real.exp (R.F (L.cap i) a))
  rw [Real.log_mul (L.eta_pos _ _).ne' (Real.exp_ne_zero _), Real.log_exp]
  linarith
theorem grows_Y (h : R.F 0 ≤ᶠ[g] R.F (L.cap i)) (hk : Tendsto (R.F (L.cap i)) g atTop) :
    Tendsto (R.Y i) g atTop := by
  have h' := tendsto_atTop_mono' g (R.cap_floor h) (hk.const_mul_atTop (by norm_num : (0:ℝ)<3/4))
  exact (Real.tendsto_exp_atTop.comp h').congr' (Eventually.of_forall fun _ =>
    Real.exp_log (R.Y_positive _ _))
theorem cap_gap_at [l.NeBot] (hi : L.capped i)
    (hh : R.F 0 ≤ᶠ[g] R.F (L.cap i)) : R.G i =o[g] R.Z (L.cap i) := by
  rcases R.far with hf | ⟨b,hb,he,hu⟩
  swap
  · have h₀ : Tendsto (R.F 0) g atTop := R.eq_zero.symm ▸ R.grows_X L.zero_free
    have hz : R.F 0 =o[g] R.Z 0 := (log_littleO (Real.tendsto_exp_atTop.comp h₀)).congr_left (fun _ => Real.log_exp _)
    have ht : R.Z 0 =O[g] R.Z (L.cap i) := IsBigO.of_bound' (hh.mono fun x hx => by
      simpa only [Z,comp_apply,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp] using hx)
    refine IsBigO.trans_isLittleO ?_ (hz.trans_isBigO ht)
    rw [R.eq_cap hi,R.eq_zero]
    refine IsBigO.of_bound (L.slow i b) ?_
    filter_upwards [he] with x he
    have hi' : 0 < R.X i x := by rw [X,he]; exact mul_pos (hb.1.slow _ (L.cap_spec hi).2.1) (Real.exp_pos _)
    have hy := R.Y_positive i x
    rw [Real.norm_of_nonneg (show 0 ≤ harmonic _ _ from (div_pos (mul_pos hi' hy) (add_pos hi' hy)).le)]
    refine ((harmonic_bounds hi' hy).2.trans (min_le_left ..)).trans ?_
    have hr : Real.exp (R.height x) ≤ R.X 0 x := by
      rw [X,he,slow,if_pos rfl]
      exact le_mul_of_one_le_left (Real.exp_pos _).le hb.2
    rw [X,he]
    exact mul_le_mul_of_nonneg_left (hr.trans (le_abs_self _)) (hb.1.slow _ (L.cap_spec hi).2.1).le
  have hη := (L.eta_tends_zero hi).comp hf
  have hx := R.grows_X (L.cap_spec hi).2.1
  refine isLittleO_iff.mpr fun c hc => ?_
  rw [R.eq_cap hi]
  filter_upwards [hx.eventually_gt_atTop 0, hη.eventually (gt_mem_nhds hc)] with a ha he
  have hy := R.Y_positive i a
  have hz : 0 < R.Z (L.cap i) a := Real.exp_pos _
  have hg : 0 ≤ harmonic (R.X i a) (R.Y i a) := (div_pos (mul_pos ha hy) (add_pos ha hy)).le
  rw [Real.norm_of_nonneg hg, Real.norm_of_nonneg hz.le]
  exact ((harmonic_bounds ha hy).2.trans (min_le_right ..)).trans
    (mul_le_mul_of_nonneg_right he.le hz.le)
/-- The free logarithm immediately below the lowest dependent index
is negligible relative to the leading child of that index. -/
theorem below_last_at [l.NeBot] (hi : L.dep i) (hp : ¬ L.dep (prev i))
    (hf : R.F 0 ≤ᶠ[g] R.F (L.child i))
    (hg : Tendsto (R.F (L.child i)) g atTop) :
    R.F (prev i) =o[g] R.Z (L.child i) := by
  have hci := L.child_lt hi
  have h : ∀ j, L.child i ≤ j → j < i → R.F j =o[g] R.Z (L.child i) := by
    intro j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      intro hle hj
      rcases hle.eq_or_lt with rfl | hlt
      · exact (log_littleO (Real.tendsto_exp_atTop.comp hg)).congr_left fun _ => Real.log_exp _
      · have hpre := prev_lt ((Fin.zero_le _).trans_lt hlt).ne'
        have hcap := (L.caps_range hi hp).2 j hlt hj
        have hgap := R.cap_gap_at ⟨i, hcap⟩ (by rwa [L.cap_eq hcap])
        rw [L.cap_eq hcap] at hgap
        have h' := hgap.add (ih _ hpre (le_prev hlt) (hpre.trans hj))
        simpa only [G, Pi.sub_apply, sub_add_cancel] using h'
  exact h _ (le_prev hci) (prev_lt ((Fin.zero_le _).trans_lt hci).ne')
theorem dep_remainder (hi : L.dep i)
    (hg : Tendsto (R.F (L.child i)) g atTop)
    (hgap : ∀ j < L.child i, Tendsto (R.F (L.child i) - R.F j) g atTop) :
    (R.F i - L.coeff i (L.child i) • R.Z (L.child i)) =o[g] R.Z (L.child i) := by
  rw [R.eq_dep hi]
  refine dominant_sum (littleO_of_bounded (R.bounded i hi) (Real.tendsto_exp_atTop.comp hg)) ?_
  exact fun j hj he => exp_littleO (hgap j (lt_of_le_of_ne (L.coeff_le_child he) hj))
theorem dep_difference (hi : L.dep i) (hj : L.dep j)
    (hk : ∀ h > k, L.coeff j h = L.coeff i h)
    (hg : Tendsto (R.F k) g atTop) (hgap : ∀ y < k, Tendsto (R.F k - R.F y) g atTop) :
    (R.F i - R.F j - (L.coeff i k - L.coeff j k) • R.Z k) =o[g] R.Z k := by
  let c := fun u => L.coeff i u - L.coeff j u
  have he : R.F i - R.F j = (∑ u, c u • R.Z u) + (R.bg i - R.bg j) := by
    simp only [R.eq_dep hi, R.eq_dep hj, c, sub_smul, Finset.sum_sub_distrib]
    abel
  rw [he]
  refine dominant_sum (littleO_of_bounded ((R.bounded _ hi).sub (R.bounded _ hj))
    (Real.tendsto_exp_atTop.comp hg)) ?_
  intro h hne hc
  have hlt := (lt_or_gt_of_ne hne).resolve_right (fun hh => hc (sub_eq_zero.mpr (hk _ hh).symm))
  exact exp_littleO (hgap h hlt)
/-- The next larger logarithm and all its gaps grow as soon as
its adjacent gap grows. -/
theorem grows_from_gap (hg : Tendsto (R.G i) g atTop)
    (hp : Tendsto (R.F (prev i)) g atTop)
    (hp' : ∀ j < prev i, Tendsto (R.F (prev i) - R.F j) g atTop) :
    Tendsto (R.F i) g atTop ∧ ∀ j < i, Tendsto (R.F i - R.F j) g atTop := by
  constructor
  · simpa only [G, Pi.sub_apply, sub_add_cancel] using hg.atTop_add_atTop hp
  · intro j hj
    rcases (le_prev hj).eq_or_lt with rfl | h
    · exact hg
    · have hh := hg.atTop_add_atTop (hp' j h)
      change Tendsto (fun a => R.F i a - R.F j a) g atTop
      simpa only [G, Pi.sub_apply, sub_add_sub_cancel] using hh
/-- The divergence and separation assertions of Proposition 4.17
on any fixed forward range, uniformly as the anchor recedes. -/
theorem grows [l.NeBot] (i : Fin (n+1)) :
    Tendsto (R.F i) g atTop ∧ (∀ j < i, Tendsto (R.F i - R.F j) g atTop) ∧
      (L.dep i → R.F i =O[g] R.Z (L.child i)) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases h0 : i = 0
    · subst i
      exact ⟨R.eq_zero.symm ▸ R.grows_X L.zero_free, fun _ h => (h.not_ge (Fin.zero_le _)).elim,
        fun h => (L.zero_free h).elim⟩
    have hp := prev_lt h0
    have hpre := ih _ hp
    suffices hg : Tendsto (R.G i) g atTop ∧ (L.dep i → R.F i =O[g] R.Z (L.child i)) by
      obtain ⟨hf, hh⟩ := R.grows_from_gap hg.1 hpre.1 hpre.2.1
      exact ⟨hf, hh, hg.2⟩
    by_cases hi : L.dep i
    · have hk := ih _ (L.child_lt hi)
      have h := R.dep_remainder hi hk.1 hk.2.1
      refine ⟨?_, fun _ => bound_of_remainder h⟩
      by_cases hdep : L.dep (prev i)
      · obtain ⟨k, hki, hkpos, hkcoeff⟩ := L.positive_difference hi hdep hp
        have he := R.dep_difference hi hdep hkcoeff (ih k hki).1 (ih k hki).2.1
        exact grows_of_remainder (Real.tendsto_exp_atTop.comp (ih k hki).1) (sub_pos.mpr hkpos) he
      · have hf : R.F 0 ≤ᶠ[g] R.F (L.child i) := by
          rcases (Fin.zero_le (L.child i)).eq_or_lt with he|he
          · rw [← he]
          exact ((hk.2.1 _ he).eventually_ge_atTop 0).mono fun _ h => sub_nonneg.mp h
        have he := R.below_last_at hi hdep hf hk.1
        refine grows_of_remainder (Real.tendsto_exp_atTop.comp hk.1) (L.coeff_pos hi) ?_
        rw [G, sub_right_comm]
        exact h.sub he
    refine ⟨?_, fun hd => (hi hd).elim⟩
    have hx := R.grows_X hi
    by_cases hd : L.dep (prev i)
    · have c := L.chain (prev i)
      have hle : R.F (prev i) =o[g] R.T (prev i) := c.lt_tower
        (fun j hj => (ih j (hj.trans_lt hp)).1) (fun j hj => (ih j (hj.trans_lt hp)).2.2)
        (c.endpoints.2.2.2 hd)
      have ht : Tendsto (R.T (prev i)) g atTop :=
        headTower_grows _ (Real.tendsto_exp_atTop.comp (ih _ ((L.root_le _).trans_lt hp)).1)
      rw [G, R.eq_tower hi h0 hd, add_sub_right_comm]
      exact (grows_sub_of_littleO (grows_square ht) (hle.trans (littleO_square ht))).atTop_add_atTop hx
    by_cases hc : L.capped i
    · have hk := ih _ (L.cap_spec hc).1
      have he : R.F 0 ≤ᶠ[g] R.F (L.cap i) := by
        rcases (Fin.zero_le (L.cap i)).eq_or_lt with he | he
        · rw [← he]
        · exact ((hk.2.1 _ he).eventually_ge_atTop 0).mono fun _ h => sub_nonneg.mp h
      rw [R.eq_cap hc]
      exact harmonic_grows hx (R.grows_Y he hk.1)
    · rw [R.eq_slow hi h0 hd hc]
      exact hx
theorem Z_grows [l.NeBot] (i : Fin (n+1)) : Tendsto (R.Z i) g atTop :=
  Real.tendsto_exp_atTop.comp (R.grows i).1
theorem Z_separated [l.NeBot] (hi : j < i) : R.Z j =o[g] R.Z i :=
  exp_littleO ((R.grows i).2.1 j hi)
end Ray
end Layout
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Growth
section -- module Hilbert16.Flags.Differentiation
open Filter Asymptotics Function
open scoped Topology Classical
noncomputable section
namespace Hilbert16.Flags
namespace Layout.Ray
variable {α β : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n} {g : Filter β}
  (R : L.Ray g) {i j k : Fin (n+1)} {a : β}
public def realFn (i : Fin (n+1)) (a : β) : ℝ → ℝ := L.realPath (R.anchor a) (R.test a) i
public def bgFn (i : Fin (n+1)) (a : β) (u : ℝ) := (R.test a i u).re
public def D (i : Fin (n+1)) (a : β) := deriv (R.realFn i a) (R.height a)
public def bgD (i : Fin (n+1)) (a : β) := deriv (R.bgFn i a) (R.height a)
public def W (i : Fin (n+1)) := R.Z i * R.D i
public def gapD (i : Fin (n+1)) := R.D i - R.D (prev i)
public structure Smooth (R : L.Ray g) : Prop where
  real : ∀ᶠ a in g, ∀ᶠ x : ℝ in 𝓝 (R.height a), ∀ i, L.dep i → (R.test a i x).im = 0
  diff : ∀ᶠ a in g, ∀ i, L.dep i → DifferentiableAt ℝ (R.bgFn i a) (R.height a)
  bounded : ∀ i, L.dep i → R.bgD i =O[g] (fun _ => (1 : ℝ))
end Layout.Ray
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Differentiation
section -- module Hilbert16.Flags.RateBounds
open Filter Asymptotics Function
open scoped Topology Classical
noncomputable section
namespace Hilbert16.Flags
variable {β : Type*} {g : Filter β} {x y z d e : β → ℝ}
public abbrev square (x : β → ℝ) := fun a => x a ^ 2
public structure RateBounds (g : Filter β) (x d : β → ℝ) : Prop where
  grows : Tendsto x g atTop
  lower : ∀ᶠ a in g, x a / 2 ≤ d a
  upper : d =o[g] square x
namespace RateBounds
end RateBounds
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.RateBounds
section -- module Hilbert16.Flags.Rates
open Filter Asymptotics Function
open scoped Topology Classical
noncomputable section
namespace Hilbert16.Flags.Layout.Ray
variable {α β : Type*} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ} {L : Layout f l n}
  {g : Filter β} {R : L.Ray g} {i j k : Fin (n+1)}
public structure Rates (R : L.Ray g) (i : Fin (n+1)) : Prop where
  logRate : RateBounds g (R.F i) (R.D i)
  gaps : ∀ j < i, RateBounds g (R.F i - R.F j) (R.D i - R.D j)
namespace Smooth
variable (h : R.Smooth)
include h
end Smooth
end Hilbert16.Flags.Layout.Ray
end
end -- module Hilbert16.Flags.Rates
section -- module Hilbert16.Flags.Vertical
open Filter Asymptotics Function Set Complex
open scoped Topology
noncomputable section
namespace Hilbert16.Flags
variable {β : Type*} {g : Filter β} {w : β → ℝ}
public def slab (g : Filter β) (w : β → ℝ) : Filter (β × ℝ) :=
  comap Prod.fst g ⊓ 𝓟 {p | |p.2| ≤ w p.1}
theorem slab_iff {P : β × ℝ → Prop} :
    (∀ᶠ p in slab g w, P p) ↔ ∀ᶠ a in g, ∀ v : ℝ, |v| ≤ w a → P (a,v) := by
  rw [slab, eventually_inf_principal, eventually_comap]
  constructor
  · exact fun h => h.mono (fun a ha v hv => ha (a,v) rfl hv)
  · intro h
    filter_upwards [h] with a ha
    rintro ⟨a',v⟩ rfl hv
    exact ha v hv
theorem slab_fst : Tendsto Prod.fst (slab g w) g :=
  map_le_iff_le_comap.mpr inf_le_left
public def point (u v : ℝ) : ℂ := u + v * I
/-- A complex-valued path sampled at a real height and a vertical displacement. -/
public abbrev VPath (β : Type*) := β → ℝ → ℂ
public def sample (F : VPath β) (p : β × ℝ) := F p.1 p.2
public def slope (F : VPath β) (p : β × ℝ) := deriv (F p.1) p.2
public def base (x : β → ℝ) (p : β × ℝ) : ℂ := x p.1
/-- Uniform control of a vertical derivative relative to a real
rate. The phase displacement is recovered by integration. -/
public structure Vertical (g : Filter β) (w : β → ℝ) (F : VPath β) (x d : β → ℝ) : Prop where
  center : ∀ᶠ a in g, F a 0 = x a
  diff : ∀ᶠ p in slab g w, DifferentiableAt ℝ (F p.1) p.2
  pos : ∀ᶠ a in g, 0 < d a
  error : (slope F - I • base d) =o[slab g w] base d
namespace Vertical
variable {F G : VPath β} {x y d e : β → ℝ}
end Vertical
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Vertical
section -- module Hilbert16.Flags.VerticalRules
open Filter Asymptotics Function Set Complex
open scoped Topology
noncomputable section
namespace Hilbert16.Flags
variable {β : Type*} {g : Filter β} {w x y d e : β → ℝ}
/-- The angular range times the given rate is bounded. -/
public def Width (g : Filter β) (w d : β → ℝ) : Prop := (w*d) =O[g] fun _ => (1 : ℝ)
namespace Vertical
variable {F G : VPath β}
end Vertical
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.VerticalRules
section -- module Hilbert16.Flags.VerticalCap
open Filter Asymptotics Function Set Complex
open scoped Topology
noncomputable section
namespace Hilbert16.Flags.Vertical
variable {β : Type*} {g : Filter β} {w z d x y : β → ℝ} {F : VPath β}
def weight (x y : ℝ) := x / (y + x)
end Hilbert16.Flags.Vertical
end
end -- module Hilbert16.Flags.VerticalCap
section -- module Hilbert16.Flags.Angular
open Filter Asymptotics Function
open scoped Topology Classical
noncomputable section
namespace Hilbert16.Flags
variable {α β : Type*} {g : Filter β}
namespace Layout.Ray
variable {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {i j k : Fin (n+1)} {w : β → ℝ} (R : L.Ray g)
public def P (i : Fin (n+1)) : VPath β :=
  fun a v => L.path (R.anchor a) (R.test a) i (point (R.height a) v)
public def B (i : Fin (n+1)) : VPath β :=
  fun a v => R.test a i (point (R.height a) v)
public structure Angular (R : L.Ray g) (w : β → ℝ) (i : Fin (n+1)) : Prop where
  value : Vertical g w (R.P i) (R.F i) (R.D i)
  gaps : ∀ j < i, Vertical g w (R.P i - R.P j) (R.F i - R.F j) (R.D i - R.D j)
public structure Controlled (R : L.Ray g) (w : β → ℝ) (i : Fin (n+1)) : Prop where
  diff : ∀ j ≤ i, L.dep j → ∀ᶠ p in slab g w, DifferentiableAt ℝ (R.B j p.1) p.2
  bound : ∀ j ≤ i, L.dep j → slope (R.B j) =O[slab g w] (fun _ => (1:ℝ))
variable {R}
namespace Smooth
variable [l.NeBot] (h : R.Smooth)
include h
end Smooth
end Layout.Ray
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Angular
section -- module Hilbert16.Flags.Adjacent
open Filter Asymptotics Function
open scoped Topology
noncomputable section
namespace Hilbert16.Flags.Layout.Ray
variable {α β : Type*} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ} {L : Layout f l n}
  {g : Filter β} {R : L.Ray g} {i j k : Fin (n+1)}
namespace Smooth
variable (h : R.Smooth)
include h
end Smooth
end Hilbert16.Flags.Layout.Ray
end
end -- module Hilbert16.Flags.Adjacent
section -- module Hilbert16.Flags.Jet
open Filter Asymptotics Function
open scoped Topology ContDiff
noncomputable section
namespace Hilbert16.Flags
variable {β : Type*} {g : Filter β} {t x y d e : β → ℝ} {F G : VPath β} {m k : ℕ}
public abbrev jet (t : β → ℝ) (F : VPath β) (k : ℕ) (a : β) := iteratedDeriv k (F a) (t a)
public abbrev cost (x d : β → ℝ) (k : ℕ) (a : β) := x a * d a ^ k
public structure Jet (m : ℕ) (g : Filter β) (t : β → ℝ) (F : VPath β) (x d : β → ℝ) : Prop where
  smooth : ∀ᶠ a in g, ContDiffAt ℝ m (F a) (t a)
  bound : ∀ k ≤ m, jet t F k =O[g] cost x d k
namespace Jet
end Jet
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Jet
section -- module Hilbert16.Flags.LogJets
open Filter Asymptotics Function
open scoped Topology
noncomputable section
namespace Hilbert16.Flags
variable {β : Type*} {g : Filter β} {t x y d : β → ℝ} {F G : VPath β} {m k : ℕ}
public def loss (x : β → ℝ) : β → ℝ := square (Real.log ∘ x)
public abbrev LogJet (m : ℕ) (g : Filter β) (t : β → ℝ) (F : VPath β) (x : β → ℝ) :=
  Jet m g t F x (loss x)
namespace LogJet
end LogJet
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.LogJets
section -- module Hilbert16.Flags.CapJets
open Filter Asymptotics Function
open scoped Topology
noncomputable section
namespace Hilbert16.Flags
variable {β : Type*} {g : Filter β} {t x y z d : β → ℝ} {F G : VPath β} {m : ℕ}
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.CapJets
section -- module Hilbert16.Flags.Phase
open Filter Asymptotics Function Set
open scoped Topology
noncomputable section
namespace Hilbert16.Flags
variable {β : Type*} {g : Filter β} {w x d : β → ℝ} {F : VPath β}
public def signed (v t : ℝ) := if 0 ≤ v then t else -t
theorem cos_right_angle {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ Real.pi / 2) :
    (Real.pi / 2 - t) / 2 ≤ Real.cos t ∧ Real.cos t ≤ Real.pi / 2 - t := by
  have hu : 0 ≤ Real.pi / 2 - t := sub_nonneg.mpr ht'
  rw [← Real.sin_pi_div_two_sub]
  refine ⟨?_, Real.sin_le hu⟩
  have hh : (1:ℝ)/2 ≤ 2 / Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_le_four])
  linarith only [Real.mul_le_sin hu (sub_le_self _ ht), mul_le_mul_of_nonneg_right hh hu]
public structure PhaseComparison (θ φ D d : ℝ) : Prop where
  le : |φ| ≤ |θ|
  lower : D*Real.cos θ + (D-d) ≤ 16*D*Real.cos φ
  upper : D*Real.cos φ ≤ 8*(D*Real.cos θ + (D-d))
namespace Layout.Ray
variable {α : Type*} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ} {L : Layout f l n}
  {i j : Fin (n+1)} (R : L.Ray g)
public def angle (i : Fin (n+1)) (p : β × ℝ) := (sample (R.P i) p).im
/-- The portion of a vertical strip within the first right angle. -/
public def sector (w : β → ℝ) (i : Fin (n+1)) :=
  slab g w ⊓ 𝓟 {p | |R.angle i p| ≤ Real.pi/2}
variable {R}
namespace Smooth
variable (h : R.Smooth)
include h
end Smooth
end Layout.Ray
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Phase
section -- module Hilbert16.Flags.Buffer
open Filter Asymptotics Function Set
open scoped Topology
noncomputable section
namespace Hilbert16.Flags
namespace Layout.Ray
variable {α β : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {g : Filter β} {i j k : Fin (n+1)} {w : β → ℝ} {ε : ℝ} (R : L.Ray g)
public def cZ (i : Fin (n+1)) : VPath β := fun a v => Complex.exp (R.P i a v)
public def realZ (i : Fin (n+1)) (p : β × ℝ) := (sample (R.cZ i) p).re
public def inside (w : β → ℝ) (i : Fin (n+1)) (ε : ℝ) :=
  R.sector w i ⊓ 𝓟 {p | ε ≤ R.D i p.1 * Real.cos (R.angle i p)}
variable {R}
namespace Smooth
variable [l.NeBot] (h : R.Smooth)
include h
end Smooth
end Layout.Ray
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Buffer
section -- module Hilbert16.Flags.Correction
open Filter Asymptotics Function Set
open scoped Topology
noncomputable section
namespace Hilbert16.Flags
public def correction (K : ℝ) (z : ℂ) := Complex.exp (z - K * Complex.log z)
namespace Layout.Ray
variable {α β : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {g : Filter β} {i : Fin (n+1)} {w : β → ℝ} (R : L.Ray g)
public def corr (i : Fin (n+1)) (K : ℝ) : VPath β := fun a v => correction K (R.P i a v)
public def margin (i : Fin (n+1)) (K : ℝ) (a : β) := R.Z i a / (4*(2*R.F i a)^(K+1))
variable {R}
namespace Smooth
variable [l.NeBot] (h : R.Smooth)
include h
end Smooth
end Layout.Ray
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Correction
section -- module Hilbert16.Flags.Side
open Filter Asymptotics Function Set
open scoped Topology
noncomputable section
namespace Hilbert16.Flags.Layout
variable {α β : Type*} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
/-- The function of Definition 4.21, in increasing order of scale. -/
public def sideFn (a : α) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) (A K : ℝ) (s : ℂ) :=
  Complex.exp (L.path a b i s) -
    A * ∑ j ∈ Finset.Iio i, Complex.exp (L.path a b j s) - correction K (L.path a b i s)
namespace Ray
variable {L} {g : Filter β} {i j : Fin (n+1)} {w : β → ℝ} {ε A U : ℝ} (R : L.Ray g)
public def later (i : Fin (n+1)) (A : ℝ) : VPath β :=
  fun a v => A * ∑ j ∈ Finset.Iio i, R.cZ j a v
public def side (i : Fin (n+1)) (A K : ℝ) : VPath β :=
  fun a v => L.sideFn (R.anchor a) (R.test a) i A K (point (R.height a) v)
variable {R}
namespace Smooth
variable [l.NeBot] (h : R.Smooth)
include h
end Smooth
end Ray
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Side
section -- module Hilbert16.Flags.SideSlope
open Filter Asymptotics Function Set Complex
open scoped Topology
noncomputable section
namespace Hilbert16.Flags
variable {α β : Type*} {g : Filter β} {w x d : β → ℝ} {F : VPath β}
namespace Layout.Ray
variable {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {i j : Fin (n+1)} {δ : ℝ} {R : L.Ray g}
namespace Smooth
variable [l.NeBot] (h : R.Smooth)
include h
end Smooth
end Layout.Ray
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.SideSlope
section -- module Hilbert16.Flags.Segment
open Filter Function Set
open scoped Topology
noncomputable section
namespace Hilbert16.Flags
public def crossing (θ : ℝ → ℝ) (y : ℝ) := sInf {t | 0 ≤ t ∧ θ t = y}
public structure Turning (θ : ℝ → ℝ) (C D : ℝ) : Prop where
  range : Real.pi/2 < C
  rate : 0 < D
  center : θ 0 = 0
  diff : ∀ t ∈ Icc 0 (C/D), DifferentiableAt ℝ θ t
  slope : ∀ t ∈ Icc 0 (C/D), D/2 ≤ deriv θ t
  end_lower : Real.pi/2 < θ (min C 2 / D)
  end_upper : θ (min C 2 / D) ≤ 3*Real.pi/4
variable {θ S : ℝ → ℝ} {C D y : ℝ}
namespace Turning
variable (h : Turning θ C D)
include h
theorem end_pos : 0 < min C 2 / D :=
  div_pos (lt_min ((half_pos Real.pi_pos).trans h.range) two_pos) h.rate
theorem end_le : min C 2 / D ≤ C / D :=
  div_le_div_of_nonneg_right (min_le_left ..) h.rate.le
theorem continuous : ContinuousOn θ (Icc 0 (C/D)) :=
  fun t ht => (h.diff t ht).continuousAt.continuousWithinAt
theorem mono : StrictMonoOn θ (Icc 0 (C/D)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) h.continuous
    fun t ht => (half_pos h.rate).trans_le (h.slope t (interior_subset ht))
theorem hit (hy : y ∈ Ioc 0 (Real.pi/2)) :
    crossing θ y ∈ Ioo 0 (min C 2 / D) ∧ θ (crossing θ y) = y := by
  have he := h.end_le
  have hc := h.continuous.mono (Icc_subset_Icc_right he)
  have hl : θ 0 < y := by rw [h.center]; exact hy.1
  have hu := hy.2.trans_lt h.end_lower
  obtain ⟨t,ht,heq⟩ := intermediate_value_Icc h.end_pos.le hc ⟨hl.le,hu.le⟩
  have ht' : t ∈ Ioo 0 (min C 2 / D) :=
    ⟨lt_of_le_of_ne ht.1 (fun e => hl.ne (e ▸ heq)),
      lt_of_le_of_ne ht.2 (fun e => hu.ne' (e ▸ heq))⟩
  have hh : IsLeast {t | 0 ≤ t ∧ θ t = y} t := by
    refine ⟨⟨ht.1,heq⟩, fun v hv => le_of_not_gt fun hlt => ?_⟩
    exact (h.mono ⟨hv.1,hlt.le.trans (ht.2.trans he)⟩ ⟨ht.1,ht.2.trans he⟩ hlt).ne
      (hv.2.trans heq.symm)
  rw [crossing, hh.csInf_eq]
  exact ⟨ht',heq⟩
theorem hit_mem (hy : y ∈ Ioc 0 (Real.pi/2)) : crossing θ y ∈ Icc 0 (C/D) :=
  ⟨(h.hit hy).1.1.le, (h.hit hy).1.2.le.trans h.end_le⟩
theorem compare (hy : y ∈ Ioc 0 (Real.pi/2)) {t : ℝ} (ht : t ∈ Icc 0 (C/D)) :
    (θ t ≤ y ↔ t ≤ crossing θ y) ∧ (θ t < y ↔ t < crossing θ y) := by
  have hh := h.hit_mem hy
  have he := (h.hit hy).2
  have hle := h.mono.le_iff_le ht hh
  have hlt := h.mono.lt_iff_lt ht hh
  rw [he] at hle hlt
  exact ⟨hle,hlt⟩
theorem angle_nonneg {t : ℝ} (ht : t ∈ Icc 0 (C/D)) : 0 ≤ θ t := by
  rw [← h.center]
  exact h.mono.monotoneOn ⟨le_rfl,ht.1.trans ht.2⟩ ht ht.1
end Turning
public def goodAngle (D ε : ℝ) := Real.arccos (ε/D)
public def goodHeight (θ : ℝ → ℝ) (D ε : ℝ) := crossing θ (goodAngle D ε)
public def rightHeight (θ : ℝ → ℝ) := crossing θ (Real.pi/2)
public def sideHeight (S : ℝ → ℝ) := crossing S 0
variable {ε : ℝ}
theorem goodAngle_bounds (he : 0 < ε) (hd : 4*ε ≤ D) :
    Real.pi/4 ≤ goodAngle D ε ∧ goodAngle D ε < Real.pi/2 ∧
      D * Real.cos (goodAngle D ε) = ε := by
  have hd0 : 0 < D := by linarith
  have hc := div_pos he hd0
  have hc' : ε / D ≤ 1/4 := (div_le_iff₀ hd0).mpr (by linarith)
  have ht := Real.arccos_nonneg (ε/D)
  have hhi := Real.arccos_lt_pi_div_two.mpr hc
  have hcos := Real.cos_arccos (by linarith : -1 ≤ ε/D) (by linarith : ε/D ≤ 1)
  have hl := (cos_right_angle ht hhi.le).1
  rw [hcos] at hl
  unfold goodAngle
  refine ⟨by linarith [Real.pi_gt_three],hhi,?_⟩
  rw [hcos, mul_div_cancel₀ _ hd0.ne']
theorem goodAngle_mem (he : 0 < ε) (hd : 4*ε ≤ D) : goodAngle D ε ∈ Ioc 0 (Real.pi/2) :=
  ⟨(by positivity : 0 < Real.pi/4).trans_le (goodAngle_bounds he hd).1,
    (goodAngle_bounds he hd).2.1.le⟩
theorem rightAngle_mem : Real.pi/2 ∈ Ioc 0 (Real.pi/2) := ⟨half_pos Real.pi_pos,le_rfl⟩
public structure SideSegment (θ S : ℝ → ℝ) (C D ε : ℝ) : Prop where
  turn : Turning θ C D
  epsilon : 0 < ε
  large : 4*ε ≤ D
  diff : ∀ t ∈ Icc 0 (C/D), DifferentiableAt ℝ S t
  below : ∀ t ∈ Icc 0 (C/D), θ t ≤ goodAngle D ε → 0 < S t
  right : ∀ t ∈ Icc 0 (C/D), θ t = Real.pi/2 → S t < 0
  slope : ∀ t ∈ Icc 0 (C/D), Real.pi/4 ≤ θ t → θ t ≤ 3*Real.pi/4 → deriv S t < 0
namespace SideSegment
variable (h : SideSegment θ S C D ε)
include h
theorem interval :
    0 < goodHeight θ D ε ∧ goodHeight θ D ε < rightHeight θ ∧ rightHeight θ < min C 2 / D := by
  have hh := goodAngle_mem h.epsilon h.large
  have hg := h.turn.hit hh
  have hr := h.turn.hit rightAngle_mem
  have hl := (h.turn.compare rightAngle_mem (h.turn.hit_mem hh)).2
  exact ⟨hg.1.1,hl.mp (hg.2.trans_lt (goodAngle_bounds h.epsilon h.large).2.1),hr.1.2⟩
theorem anti : StrictAntiOn S (Icc (goodHeight θ D ε) (min C 2 / D)) := by
  have he := h.turn.end_le
  have hgood := goodAngle_mem h.epsilon h.large
  have hg := h.turn.hit_mem hgood
  have hs : Icc (goodHeight θ D ε) (min C 2 / D) ⊆ Icc 0 (C/D) :=
    Icc_subset_Icc hg.1 he
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun t ht => (h.diff _ (hs ht)).continuousAt.continuousWithinAt) fun t ht => ?_
  have ht := interior_subset ht
  have hlo := h.turn.mono.monotoneOn hg (hs ht) ht.1
  rw [(h.turn.hit hgood).2] at hlo
  exact h.slope t (hs ht) ((goodAngle_bounds h.epsilon h.large).1.trans hlo)
    ((h.turn.mono.monotoneOn (hs ht) ⟨h.turn.end_pos.le,he⟩ ht.2).trans h.turn.end_upper)
theorem sign_below {t : ℝ} (ht : 0 ≤ t) (hle : t ≤ goodHeight θ D ε) : 0 < S t := by
  have hy := goodAngle_mem h.epsilon h.large
  have ht' : t ∈ Icc 0 (C/D) := ⟨ht, hle.trans (h.turn.hit_mem hy).2⟩
  exact h.below t ht' ((h.turn.compare hy ht').1.mpr hle)
theorem graph : sideHeight S ∈ Ioo (goodHeight θ D ε) (rightHeight θ) ∧ S (sideHeight S) = 0 := by
  obtain ⟨hg,hgr,hr⟩ := h.interval
  have hpos := h.sign_below hg.le le_rfl
  have hneg : S (rightHeight θ) < 0 :=
    h.right _ (h.turn.hit_mem rightAngle_mem) (h.turn.hit rightAngle_mem).2
  have hc : ContinuousOn S (Icc (goodHeight θ D ε) (rightHeight θ)) := fun t ht =>
    (h.diff _ ⟨hg.le.trans ht.1, ht.2.trans (hr.le.trans h.turn.end_le)⟩).continuousAt.continuousWithinAt
  obtain ⟨t,ht,heq⟩ := intermediate_value_Icc' hgr.le hc ⟨hneg.le,hpos.le⟩
  have ht' : t ∈ Ioo (goodHeight θ D ε) (rightHeight θ) :=
    ⟨lt_of_le_of_ne ht.1 (fun e => hpos.ne' (e ▸ heq)), lt_of_le_of_ne ht.2 (fun e => hneg.ne (e ▸ heq))⟩
  have hh : IsLeast {t | 0 ≤ t ∧ S t = 0} t := by
    refine ⟨⟨hg.le.trans ht.1,heq⟩, fun v hv => le_of_not_gt fun hlt => ?_⟩
    by_cases hlo : v ≤ goodHeight θ D ε
    · exact (h.sign_below hv.1 hlo).ne' hv.2
    exact (h.anti ⟨(not_le.mp hlo).le,hlt.le.trans (ht.2.trans hr.le)⟩
      ⟨ht.1,ht.2.trans hr.le⟩ hlt).ne (heq.trans hv.2.symm)
  rw [sideHeight, crossing, hh.csInf_eq]
  exact ⟨ht',heq⟩
end SideSegment
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Segment
section -- module Hilbert16.Flags.Graph
open Filter Set Function Complex
open scoped Topology
noncomputable section
namespace Hilbert16.Flags
variable {α β : Type*} {g : Filter β} {w x d : β → ℝ} {F : VPath β}
theorem slab_graph {v : β → ℝ} (h : ∀ᶠ a in g, |v a| ≤ w a) :
    Tendsto (fun a => (a,v a)) g (slab g w) := by
  intro s hs
  exact ((slab_iff.mp hs).and h).mono fun _ ha => ha.1 _ ha.2
namespace Layout.Ray
variable {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {i : Fin (n+1)} {ε A U C : ℝ} (R : L.Ray g)
public abbrev strip (i : Fin (n+1)) (C : ℝ) (a : β) := C/R.D i a
public abbrev phaseFn (i : Fin (n+1)) (a : β) (v : ℝ) := (R.P i a v).im
public abbrev profile (i : Fin (n+1)) (A K : ℝ) (a : β) (v : ℝ) := (R.side i A K a v).re
public abbrev good (i : Fin (n+1)) (ε : ℝ) (a : β) := goodHeight (R.phaseFn i a) (R.D i a) ε
variable {R}
namespace Smooth
variable [l.NeBot] (h : R.Smooth)
include h
end Smooth
end Layout.Ray
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Graph
section -- module Hilbert16.Flags.Holomorphic
open Filter Asymptotics Set Function Complex
open scoped Topology ComplexConjugate
noncomputable section
namespace Hilbert16.Flags
@[simp] theorem point_re (u v : ℝ) : (point u v).re = u := by simp [point]
@[simp] theorem point_im (u v : ℝ) : (point u v).im = v := by simp [point]
@[simp] theorem point_re_im (s : ℂ) : point s.re s.im = s := Complex.ext (point_re ..) (point_im ..)
theorem point_neg (u v : ℝ) : point u (-v) = conj (point u v) := by simp [point]
public def window (B : ℝ) := {z : ℂ | -B-1 < z.re ∧ |z.im| < 1}
theorem real_mem_window {u B : ℝ} (hu : -B ≤ u) : (u:ℂ) ∈ window B := by
  simpa [window] using (show -B-1 < u from by linarith)
namespace Layout
variable {α β : Type*} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  {i : Fin (n+1)} {B M : ℝ} {b : Fin (n+1) → ℂ → ℂ} {s : ℂ}
/-- First-order test bounds on a fixed strip containing the forward ray. -/
public structure Holo (B M : ℝ) (b : Fin (n+1) → ℂ → ℂ) : Prop where
  analytic : ∀ s ∈ window B, ∀ i, L.dep i → AnalyticAt ℂ (b i) s
  symmetric : ∀ s ∈ window B, ∀ i, L.dep i → b i (conj s) = conj (b i s)
  bounded : ∀ s ∈ window B, ∀ i, L.dep i → ‖b i s‖ ≤ M
  rate : ∀ s ∈ window B, ∀ i, L.dep i → ‖deriv (b i) s‖ ≤ M
theorem Holo.real {L : Layout f l n} (h : L.Holo B M b) {u : ℝ} (hu : (u:ℂ) ∈ window B)
    (i : Fin (n+1)) (hi : L.dep i) : (b i u).im = 0 := by
  have he := congrArg Complex.im (h.symmetric _ hu i hi)
  rw [conj_ofReal, conj_im] at he
  linarith
public abbrev Packet (B M : ℝ) := α × {b // L.Holo B M b} × Ici (-B)
public abbrev packets (B M : ℝ) : Filter (L.Packet B M) := comap Prod.fst l
public def forward (B M : ℝ) : L.Ray (L.packets B M) where
  anchor p := p.1
  far := .inl tendsto_comap
  height p := p.2.2.1
  backstep := B
  lower := Eventually.of_forall fun p => p.2.2.2
  test p := p.2.1.1
  real p := p.2.1.2.real (real_mem_window p.2.2.2)
  bounded i hi := by
    refine IsBigO.of_bound M (Eventually.of_forall fun p => ?_)
    rw [norm_one, mul_one]
    exact (abs_re_le_norm _).trans (p.2.1.2.bounded _ (real_mem_window p.2.2.2) i hi)
public abbrev rate (a : α) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) (u : ℝ) :=
  deriv (L.realPath a b i) u
public abbrev phase (a : α) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) (u v : ℝ) :=
  (L.path a b i (point u v)).im
public abbrev sideRe (a : α) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) (A K u v : ℝ) :=
  (L.sideFn a b i A K (point u v)).re
end Layout
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Holomorphic
section -- module Hilbert16.Flags.Slice
open Filter Asymptotics Function Complex
open scoped Topology
noncomputable section
namespace Hilbert16.Flags
variable {α β γ : Type*} {g : Filter β} {q : Filter γ} {t : γ → ℝ}
  {w x d : β → ℝ} {m : ℕ}
namespace Vertical
variable {F : VPath β} {G : VPath γ} {r : γ → β × ℝ}
end Vertical
namespace Layout.Ray
variable {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n} {R : L.Ray g}
  {i : Fin (n+1)}
public structure Slice (R : L.Ray g) (w : β → ℝ) (q : Filter γ) where
  samplePt : γ → β × ℝ
  far : Tendsto samplePt q (slab g w)
  time : γ → ℝ
  direction : ℂ
namespace Slice
variable (S : R.Slice w q)
public def idx (a : γ) := (S.samplePt a).1
public def atPt (a : γ) := point (R.height (S.idx a)) (S.samplePt a).2
public def line (a : γ) (v : ℝ) := S.atPt a + S.direction * ((v:ℂ) - S.time a)
public def path (i : Fin (n+1)) : VPath γ :=
  fun a v => L.path (R.anchor (S.idx a)) (R.test (S.idx a)) i (S.line a v)
public def test (i : Fin (n+1)) : VPath γ := fun a v => R.test (S.idx a) i (S.line a v)
end Slice
end Layout.Ray
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Slice
section -- module Hilbert16.Flags.SliceBounds
open Filter Asymptotics Function Complex
open scoped Topology
noncomputable section
namespace Hilbert16.Flags.Layout.Ray
variable {α β γ : Type*} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ} {L : Layout f l n}
  {g : Filter β} {q : Filter γ} {R : L.Ray g} {w : β → ℝ} {m : ℕ} {i j k : Fin (n+1)}
namespace Slice
variable (S : R.Slice w q) (h : R.Smooth)
public structure Bounds (S : R.Slice w q) (m : ℕ) (i : Fin (n+1)) : Prop where
  value : LogJet m q S.time (S.path i) (R.F i ∘ S.idx)
  gaps : ∀ j < i, LogJet m q S.time (S.path i-S.path j) ((R.F i-R.F j) ∘ S.idx)
include h
end Slice
end Hilbert16.Flags.Layout.Ray
end
end -- module Hilbert16.Flags.SliceBounds
section -- module Hilbert16.Flags.HoloJets
open Filter Asymptotics Function Set Complex Metric
open scoped Topology
noncomputable section
namespace Hilbert16.Flags
namespace Layout
variable {α β γ : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {g : Filter β} {q : Filter γ} {R : L.Ray g} {w : β → ℝ} {m : ℕ} {i j : Fin (n+1)}
  {B M : ℝ} {b : Fin (n+1) → ℂ → ℂ}
namespace Ray
public def horizontal (R : L.Ray g) : R.Slice 0 g where
  samplePt a := (a,0)
  far := slab_graph (by simp)
  time := R.height
  direction := 1
public def vertical (R : L.Ray g) (w : β → ℝ) : R.Slice w (slab g w) where
  samplePt := id
  far := tendsto_id
  time := Prod.snd
  direction := I
namespace Slice
variable (S : R.Slice w q)
end Slice
end Ray
variable (L)
end Layout
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.HoloJets
section -- module Hilbert16.Flags.RealJets
open Filter Asymptotics Function Set Complex
open scoped Topology
noncomputable section
namespace Hilbert16.Flags
variable {α β : Type*} {g : Filter β} {t x d : β → ℝ} {F : VPath β} {m k : ℕ}
public abbrev realPart (F : VPath β) (a : β) (u : ℝ) := (F a u).re
public structure PointRate (f : ℝ → ℝ) (u : ℝ) : Prop where
  first : HasDerivAt f (deriv f u) u
  second : HasDerivAt (deriv f) (deriv (deriv f) u) u
  large : 16 ≤ f u
  lower : f u/2 ≤ deriv f u
  upper : deriv f u ≤ f u ^ (9/8:ℝ)
  acceleration : |deriv (deriv f) u| ≤ f u ^ (9/8:ℝ)
namespace Layout
variable {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {i j : Fin (n+1)} {R : L.Ray g}
namespace Ray
end Ray
variable [l.NeBot] (L) (B M : ℝ)
end Layout
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.RealJets
section -- module Hilbert16.Defects.Vertical
noncomputable section
open Filter Asymptotics Function Set Complex Topology
namespace Hilbert16.Flags
namespace Layout.Ray
variable {α β γ : Type*} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ} {L : Layout f l n}
  {g : Filter β} {q : Filter γ} {R : L.Ray g} {w : β → ℝ} {m : ℕ} {r : Fin (n+1)}
end Layout.Ray
namespace Layout
variable {α : Type*} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ}
  (L : Layout f l n) {B M : ℝ} {r : Fin (n+1)} {w : L.Packet B M → ℝ}
end Layout
end Hilbert16.Flags
end
end -- module Hilbert16.Defects.Vertical
section -- module Hilbert16.Defects.Track
noncomputable section
namespace Hilbert16.Defects
open Set Filter Topology Flags Flags.Layout
variable {S : Set ℝ} {M K : ℝ} {n : ℕ} {i j : Fin (n+1)}
public def rateOf (f : ℝ → ℝ) (h : ∀ u ∈ S, PointRate f u) : Rate S where
  val := f
  speed := deriv f
  acc := deriv (deriv f)
  first u hu := (h u hu).first
  second u hu := (h u hu).second
  large u hu := (h u hu).large
  lower u hu := (h u hu).lower
  upper u hu := (h u hu).upper
  acceleration u hu := (h u hu).acceleration
/-- The ray estimates on one real interval. -/
public structure Track (S : Set ℝ) (M : ℝ) (F : Fin (n+1) → ℝ → ℝ) (i : Fin (n+1)) : Prop where
  convex : Convex ℝ S
  nz : i ≠ 0
  fixed : 2 ≤ M
  value : ∀ j u, u ∈ S → PointRate (F j) u
  gap : ∀ j k, k < j → ∀ u ∈ S, PointRate (F j - F k) u
  adjacent : ∀ u ∈ S, deriv (F i) u - deriv (F (prev i)) u ≤
    M * (F i u - F (prev i) u) * deriv (F (prev i)) u
namespace Track
variable {F : Fin (n+1) → ℝ → ℝ} (E : Track S M F i) {k : Fin (n+1)} {u : ℝ}
public def log (j : Fin (n+1)) := rateOf (F j) (E.value j)
public def between (h : k < j) := rateOf (F j - F k) (E.gap j k h)
public def g := E.between (prev_lt E.nz)
lemma diff_speed (h : k < j) (hu : u ∈ S) :
    (E.between h).speed u = deriv (F j) u - deriv (F k) u :=
  ((E.value _ _ hu).first.sub (E.value _ _ hu).first).deriv
lemma speed (hu : u ∈ S) : E.g.speed u = deriv (F i) u - deriv (F (prev i)) u :=
  E.diff_speed _ hu
lemma adj (u : ℝ) (hu : u ∈ S) : E.g.speed u ≤ M * E.g.val u * (E.log (prev i)).speed u := by
  rw [E.speed hu]
  exact E.adjacent u hu
include E
lemma sub_rate (h : k ≤ j) (hu : u ∈ S) :
    0 ≤ deriv (F j) u - deriv (F k) u ∧ deriv (F j) u - deriv (F k) u ≤ (F j u - F k u)^2 := by
  rcases h.eq_or_lt with rfl | h
  · simp
  rw [← E.diff_speed h hu]
  exact ⟨((E.between h).speed_pos hu).le, (E.between h).upper_sq hu⟩
end Track
variable {F : Fin (n+1) → ℝ → ℝ} {E : Track S M F i}
/-- Quantitative phase estimates shared by both defect forms on band j.
z contains the complex logarithms at u + it. -/
public structure Site (E : Track S M F i) (j : Fin (n+1)) (K : ℝ) where
  current : prev i ≤ j
  const : M ≤ K
  u : ℝ
  hu : u ∈ S
  t : ℝ
  width : |t| * F (prev i) u ≤ K
  z : Fin (n+1) → ℂ
  phases : ∀ k ≤ j, ∀ l < k, PhaseComparison (z k).im (z l).im (deriv (F k) u) (deriv (F l) u)
  sector : |(z j).im| ≤ Real.pi / 2
  angle : 0 < Real.cos (z (prev i)).im
  x : ℝ
  nonneg : 0 ≤ x
  upper : x ≤ M * Real.exp (F (prev i) u) * Real.cos (z (prev i)).im
namespace Site
variable (Q : Site E j K) {k l : Fin (n+1)}
public def D (k : Fin (n+1)) := deriv (F k) Q.u
public def η (k : Fin (n+1)) := Real.cos (Q.z k).im
public def X (k : Fin (n+1)) := F k Q.u
lemma η_le (k) : Q.η k ≤ 1 := Real.cos_le_one _
public def point : Point S K where
  convex := E.convex
  τ := E.log (prev i)
  g := E.g
  adj u hu := (E.adj u hu).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right Q.const (E.g.pos hu).le) ((E.log (prev i)).speed_pos hu).le)
  const := E.fixed.trans Q.const
  u := Q.u
  hu := Q.hu
  t := Q.t
  η := Q.η (prev i)
  cos_pos := Q.angle
  cos_le := Q.η_le _
  x := Q.x
  nonneg := Q.nonneg
  upper := Q.upper.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right Q.const (Real.exp_pos _).le) Q.angle.le)
  width := Q.width
end Site
end Hilbert16.Defects
end
end -- module Hilbert16.Defects.Track
section -- module Hilbert16.Defects.Forms
noncomputable section
namespace Hilbert16.Defects.Site
open Set Filter Topology Flags Flags.Layout
variable {S : Set ℝ} {M K : ℝ} {n N : ℕ} {F : Fin (n+1) → ℝ → ℝ}
  {i j k l r s : Fin (n+1)} {E : Track S M F i} (Q : Site E j K)
/-- A band has a common polynomial buffer at its current index. Inner
indices additionally have an inverse-rate margin. -/
public structure Buffer (Q : Site E j K) (N : ℕ) : Prop where
  order : 2 ≤ N
  outer : 1 ≤ K * Q.η (prev i) * Q.X (prev i) ^ N
  inner : ∀ k, i ≤ k → k ≤ j → 8 ≤ K * Q.η k * Q.D k
  const : 8 ≤ K
namespace Buffer
variable {Q} (b : Q.Buffer N)
include b
end Buffer
/-- The weight of a cutoff divides out the secondary phase only when
there is a secondary index. -/
public def secondary (z : Fin (n+1) → ℂ) (k : Option (Fin (n+1))) :=
  k.elim 1 (fun l => Real.cos (z l).im)
end Hilbert16.Defects.Site
end
end -- module Hilbert16.Defects.Forms
section -- module Hilbert16.Flags.UniformRate
open Filter Asymptotics Function Set
open scoped Topology
noncomputable section
namespace Hilbert16.Flags.Layout
variable {α β : Type*} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ} {L : Layout f l n}
  {g : Filter β} {R : L.Ray g} {i j k : Fin (n+1)}
namespace Ray.Smooth
variable (h : R.Smooth)
include h
end Ray.Smooth
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.UniformRate
section -- module Hilbert16.Defects.Dominance
noncomputable section
namespace Hilbert16.Flags.Layout
open Filter Function Set Topology Asymptotics
variable {α β : Type*} {l : Filter α} {g : Filter β} {f : Frame α} {n : ℕ}
  {i j k r : Fin (n+1)} {M A : ℝ} (L : Layout f l n)
/-- M depends on the flag alone. The required side constant is at least M. -/
public structure Fixed (L : Layout f l n) (M : ℝ) : Prop where
  large : 8 ≤ M
  lower : ∀ r, L.dep r → 128 ≤ M * L.coeff r (L.child r)
  upper : ∀ r, L.dep r → 2 * L.coeff r (L.child r) ≤ M
  signed : ∀ r, L.dep r → ∀ k, -2 * L.coeff r k ≤ M * L.coeff r (L.child r)
variable {L} (H : L.Fixed M) {R : L.Ray g}
namespace Ray
variable {w : β → ℝ} {N : ℕ} {U : ℝ}
variable [l.NeBot] (h : R.Smooth)
include h
end Ray
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Defects.Dominance
section -- module Hilbert16.Defects.Strip
noncomputable section
namespace Hilbert16.Flags.Layout
open Filter Function Set Topology
variable {α β : Type*} {l : Filter α} {g : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {j k r : Fin (n+1)} {M A U ε : ℝ} {N : ℕ}
/-- Estimates on a single strip. Side estimates hold simultaneously for
all the exponents in the given interval. -/
public structure Strip (L : Layout f l n) (M U ε : ℝ) (N : ℕ) (j : Fin (n+1)) (t : ℝ)
    (F D : Fin (n+1) → ℝ) (z : Fin (n+1) → ℂ) (side : Fin (n+1) → ℝ → ℝ) : Prop where
  sector : |(z j).im| ≤ Real.pi/2
  phase : |(z j).im| ≤ 2 * (|t| * D j)
  real_error : |(z j).re - F j| ≤ 1
  phases : ∀ k < j, PhaseComparison (z j).im (z k).im (D j) (D k)
  nest : ∀ k < j, max 1 ε ≤ D k * Real.cos (z k).im
  amplitude : Real.exp (F j) / 2 * Real.cos (z j).im ≤ (Complex.exp (z j)).re ∧
    (Complex.exp (z j)).re ≤ 2 * Real.exp (F j) * Real.cos (z j).im
  upper : ∀ p ∈ Icc 2 U, side j p ≤ (Complex.exp (z j)).re
  lower : ∀ p ∈ Icc 2 U, ε ≤ D j * Real.cos (z j).im → (Complex.exp (z j)).re/2 ≤ side j p
  poly : ∀ p ∈ Icc 2 U, 0 ≤ side j p → 1 ≤ 2 * Real.cos (z j).im * F j ^ N
  leading : ∀ r, L.dep r → L.child r = j → ∀ p ∈ Icc 2 U, 0 ≤ side j p →
    16 * Real.cos (z j).im * Real.exp (F j) ≤ M * (z r).re
  taylor : ∀ r, L.dep r → L.child r = j → F r - (z r).re ≤ F r ^ (9/8:ℝ) * t^2
namespace Ray
variable [l.NeBot] {R : L.Ray g} {w : β → ℝ} (h : R.Smooth)
include h
end Ray
variable [l.NeBot] (H : L.Fixed M) {B Y C : ℝ}
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Defects.Strip
section -- module Hilbert16.Defects.Along
noncomputable section
namespace Hilbert16.Flags.Layout
open Filter Function Set Topology Defects
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ) {i j k r : Fin (n+1)}
  {M A B C U ε : ℝ} {N : ℕ}
public abbrev reScale (i : Fin (n+1)) (z : ℂ) := (Complex.exp (L.path a b i z)).re
public abbrev cosine (i : Fin (n+1)) (z : ℂ) := Real.cos (L.path a b i z).im
public abbrev gapAt (i : Fin (n+1)) (u : ℝ) := L.realPath a b i u - L.realPath a b (prev i) u
public abbrev speedAt (i : Fin (n+1)) (u : ℝ) := L.rate a b i u - L.rate a b (prev i) u
public def FirstSector (B C : ℝ) (i : Fin (n+1)) (z : ℂ) : Prop :=
  -B ≤ z.re ∧ |z.im| * L.rate a b i z.re ≤ C ∧ |(L.path a b i z).im| ≤ Real.pi/2
/-- The real and strip estimates used in the comparisons. The quantitative
threshold T is reserved for the two scales of the adjacent pair. -/
public structure Along (M A B C U ε : ℝ) (N : ℕ) (i : Fin (n+1)) (T : ℝ) : Prop where
  track : Track (Ici (-B)) M (L.realPath a b) i
  floor : ∀ u, -B ≤ u → Real.exp u ≤ L.realPath a b (prev i) u
  large : ∀ u, -B ≤ u → T ≤ L.realPath a b (prev i) u ∧ T ≤ L.gapAt a b i u
  dep : ∀ r, L.dep r → ∀ u, -B ≤ u →
    L.realPath a b r u ≤ M * Real.exp (L.realPath a b (L.child r) u) ∧
    Real.exp (L.realPath a b (L.child r) u) ≤ M * L.realPath a b r u
  strip : ∀ j z, L.FirstSector a b B C j z → L.Strip M U ε N j z.im
    (fun k => L.realPath a b k z.re) (fun k => L.rate a b k z.re)
    (fun k => L.path a b k z) (fun k p => (L.sideFn a b k A p z).re)
variable {L a b} {T Y : ℝ} (H : L.Fixed M)
namespace Along
variable (D : L.Along a b M A B C U ε N i T) {z : ℂ}
include D
lemma nest (hk : k ≤ j) (hz : L.FirstSector a b B C j z) : L.FirstSector a b B C k z := by
  rcases hk.eq_or_lt with rfl | h
  · exact hz
  have hp := sub_nonneg.mp (D.track.sub_rate h.le hz.1).1
  exact ⟨hz.1,(mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans hz.2.1,
    ((D.strip j z hz).phases k h).le.trans hz.2.2⟩
end Along
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Defects.Along
section -- module Hilbert16.Defects.Realization
noncomputable section
namespace Hilbert16.Flags.Layout
open Filter Function Set Topology Defects
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ) {i j k r : Fin (n+1)}
  {M K A B C U ε J T X W : ℝ} {N : ℕ}
public def cutoffWeight (r : Fin (n+1)) (k : Option (Fin (n+1))) (z : ℂ) :=
  Real.exp (L.path a b r z).re * Site.secondary (fun m => L.path a b m z) k
public def junctionWeight (j : Fin (n+1)) (u : ℝ) := Real.exp (L.realPath a b j u) / L.rate a b j u
/-- The support and the formulas of the weights. A cutoff is taken
on a buffered band, including the side. When this band lies inside
the current one, its junction keeps an inverse-rate margin. -/
public inductive DefectForm (A U ε J : ℝ) (i j : Fin (n+1)) (z : ℂ) : ℝ → ℝ → Prop where
  | junction (inner : i ≤ j) (collar : L.rate a b j z.re * L.cosine a b j z ≤ J) :
      DefectForm A U ε J i j z (L.realPath a b j z.re) (L.junctionWeight a b j z.re)
  | cutoff (r : Fin (n+1)) (k : Option (Fin (n+1))) (dep : L.dep r)
      (order : j < r) (lead : L.child r ≤ j) (secondary : ∀ m ∈ k, m ≤ j)
      (buffer : ∃ p ∈ Icc 2 U, 0 ≤ (L.sideFn a b j A p z).re)
      (margin : i ≤ j → ε ≤ L.rate a b j z.re * L.cosine a b j z) :
      DefectForm A U ε J i j z (L.path a b r z).re (L.cutoffWeight a b r k z)
/-- K accommodates the request and its derivative and side parameters. -/
public structure Request (M C U ε J K : ℝ) (N : ℕ) : Prop where
  fixed : M ≤ K
  height : 2*C ≤ K
  upper : 2 ≤ U
  polynomial : U+1 < (N : ℝ)
  order : 2 ≤ N
  large : 8 ≤ K
  collar : 8*(1+J) ≤ K
  margin : 8 ≤ K*ε
variable {L a b} {z : ℂ}
namespace Along
variable (D : L.Along a b M A B C U ε N i T)
  (P : Request M C U ε J K N) (hj : prev i ≤ j) (hz : L.FirstSector a b B C j z)
  (h : L.DefectForm a b A U ε J i j z X W)
end Along
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Defects.Realization
section -- module Hilbert16.Defects.Geometry
noncomputable section
namespace Hilbert16.Flags.Layout.Along
open Filter Function Set Topology Defects
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {i j : Fin (n+1)}
  {M K A B C U ε J T p c : ℝ} {N : ℕ} {z : ℂ}
  (D : L.Along a b M A B C U ε N i T)
include D
end Hilbert16.Flags.Layout.Along
end
end -- module Hilbert16.Defects.Geometry
section -- module Hilbert16.Defects.Forward
noncomputable section
namespace Hilbert16.Flags.Layout
open Filter Function Set Topology Defects
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ) {i j : Fin (n+1)}
  {M K A B C U ε J T X W c ρ R q Y : ℝ} {N : ℕ} {z : ℂ}
public def targetWeight (i : Fin (n+1)) (u : ℝ) := Real.exp (L.gapAt a b i u) / L.speedAt a b i u
/-- All four comparisons with a specified defect, and the whole-band
loss and real-part divergence. The constants and threshold are uniform
in the point, support, target, test function and anchor. -/
public structure CostBounds (M K B c ρ R q Y : ℝ) (i : Fin (n+1)) (z : ℂ) (X W : ℝ) : Prop where
  envelope : Real.exp (Real.exp z.re / 2) ≤ W
  growth : Y * (1 + L.reScale a b (prev i) z + L.realPath a b (prev i) z.re) ≤ q * W
  difference : Y ≤ X - (L.path a b (prev i) z).re
  tube : 2 * |z.im| * L.rate a b i z.re ≤ K → 4 * |z.im| * L.rate a b (prev i) z.re ≤ 1 →
    L.junctionWeight a b i z.re ≤ (factor K + 1) * W
  collar : ∀ v, -B ≤ v → L.speedAt a b i v ≤ R * L.rate a b (prev i) v →
    ∀ y, c * Real.exp (L.realPath a b (prev i) v) * L.speedAt a b i v / L.rate a b i v ≤ y →
      ρ * y ≤ L.reScale a b (prev i) z →
      L.reScale a b (prev i) z * L.targetWeight a b i v ≤ collarFactor K R c ρ * W
  central : ∀ v, -B ≤ v → ∀ y, c * Real.exp (L.realPath a b (prev i) v) ≤ y →
    ρ * y ≤ L.reScale a b (prev i) z →
    L.reScale a b (prev i) z * Real.exp (exponent M c ρ * L.gapAt a b i v) ≤ q * W
/-- A condition involving the formula of the defect and its support. -/
public def Comparisons (M K A B C U ε J c ρ R q Y : ℝ) (i : Fin (n+1)) : Prop :=
  ∀ j, prev i ≤ j → ∀ z, L.FirstSector a b B C j z → ∀ X W,
    L.DefectForm a b A U ε J i j z X W → L.CostBounds a b M K B c ρ R q Y i z X W
variable {L a b} (P : Request M C U ε J K N)
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Defects.Forward
section -- module Hilbert16.Flags.Regularity
open Filter Set Function Complex
open scoped Topology ContDiff
noncomputable section
namespace Hilbert16.Flags
variable {θ S : ℝ → ℝ → ℝ} {d y : ℝ → ℝ} {u C ε : ℝ}
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Regularity
section -- module Hilbert16.Flags.Domain
open Filter Set Function Complex
open scoped Topology ComplexConjugate
noncomputable section
namespace Hilbert16.Flags
public def region (B : ℝ) (v : ℝ → ℝ) := {s : ℂ | -B ≤ s.re ∧ |s.im| < v s.re}
public def closedRegion (B : ℝ) (v : ℝ → ℝ) := {s : ℂ | -B ≤ s.re ∧ |s.im| ≤ v s.re}
namespace Layout
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  (a : α) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) (B C A K ε : ℝ)
public def sideLevel (u : ℝ) := sideHeight (L.sideRe a b i A K u)
public def goodLevel (u : ℝ) := goodHeight (L.phase a b i u) (L.rate a b i u) ε
public def angularStrip := closedRegion B (fun u => C / L.rate a b i u)
/-- The component in Definition 4.21, with the anchor at the origin. -/
public def domain := connectedComponentIn
  (L.angularStrip a b i B C ∩ {s | 0 < (L.sideFn a b i A K s).re}) (-B : ℝ)
/-- One extra unit of backstep supplies neighborhoods at the left endpoint. -/
public structure Geometry : Prop where
  segment : ∀ u, -(B+1) ≤ u → SideSegment (L.phase a b i u) (L.sideRe a b i A K u) C (L.rate a b i u) ε
  strip : ∀ u, -(B+1) ≤ u → ∀ v, |v| ≤ C/L.rate a b i u →
    0 < (L.path a b i (point u v)).re ∧ ∀ j ≤ i, AnalyticAt ℂ (L.path a b j) (point u v)
  symmetric : ∀ u, -(B+1) ≤ u → ∀ v, |v| ≤ C/L.rate a b i u →
    ∀ j, L.dep j → b j (conj (point u v)) = conj (b j (point u v))
variable {C A ε}
namespace Geometry
variable {L a b i B K} (h : L.Geometry a b i B C A K ε) {u v : ℝ}
include h
end Geometry
end Layout
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Domain
section -- module Hilbert16.Flags.Ordinary
open Filter Function Set Complex
open scoped Topology ComplexConjugate
noncomputable section
namespace Hilbert16.Flags
public def relax (c x δ : ℝ) (s : ℂ) := (c : ℂ) + (x-c) * Complex.exp (-δ*s)
namespace Layout
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
public def center (i : Fin (n+1)) := (L.background_converges i).choose
public def ordinary (a : α) (δ : ℝ) (i : Fin (n+1)) := relax (L.center i) (L.background i a) δ
end Layout
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Ordinary
section -- module Hilbert16.Flags.FixedPath
open Filter Function Set Asymptotics
open scoped Topology
noncomputable section
namespace Hilbert16.Flags
variable {F : ℝ → ℝ} {A : ℝ}
namespace PointRate
variable (h : ∀ u, A ≤ u → PointRate F u)
include h
end PointRate
namespace Layout
variable {α : Type*} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ} (L : Layout f l n)
  (B M : ℝ)
end Layout
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.FixedPath
section -- module Hilbert16.Defects.FixedPath
noncomputable section
namespace Hilbert16.Flags.Layout
open Filter Set Topology Defects
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {i j : Fin (n+1)}
  {M K A B C U ε J T T' X W c ρ R q Y : ℝ} {N : ℕ} {z : ℂ}
namespace Along
variable (D : L.Along a b M A B C U ε N i T)
include D
end Along
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Defects.FixedPath
section -- module Hilbert16.Gluing.Defect
noncomputable section
open Filter Set Topology
namespace Hilbert16.Gluing
variable {X : Type*}
/-- The unscaled cost U of a defect on its support. -/
public structure Term (X : Type*) where
  support : Set X
  cost : X → ℝ
public abbrev Terms (X : Type*) := Finset (Term X)
public def Term.bound (T : Term X) (c : ℝ) : X → ℝ :=
  T.support.indicator (fun z => Real.exp (-c * T.cost z))
public def envelope (D : Terms X) (c : ℝ) (x : X) := ∑ T ∈ D, T.bound c x
public def Grows (l : Filter X) (D : Terms X) : Prop :=
  ∀ T ∈ D, Tendsto T.cost (l ⊓ 𝓟 T.support) atTop
public def Control (l : Filter X) (D : Terms X) (f : X → ℂ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in l, ‖f x‖ ≤ envelope D c x
public def Cofactor (l : Filter X) (D : Terms X) (f : X → ℂ) : Prop :=
  ∀ T ∈ D, Expansion.Subexponential (l ⊓ 𝓟 T.support) T.cost f
variable {l : Filter X} {D E : Terms X} {f g : X → ℂ} {c d : ℝ}
end Hilbert16.Gluing
end
end -- module Hilbert16.Gluing.Defect
section -- module Hilbert16.Gluing.Interpolation
noncomputable section
open Filter Complex Topology
namespace Hilbert16.Gluing
open CauchyGreen
variable {f g : ℂ → ℂ} {z : ℂ}
public def glue (χ Z G S : ℂ → ℂ) (z : ℂ) : ℂ :=
  χ z * exp (Z z) * G z + (1 - χ z) * S z
variable {χ Z G S : ℂ → ℂ}
/-- Inputs extended arbitrarily across regions where they are unused. -/
public structure JunctionAt (χ Z G S : ℂ → ℂ) (z : ℂ) : Prop where
  cutoff : ContDiffAt ℝ 1 χ z
  inner : (χ =ᶠ[𝓝 z] 0) ∨ (ContDiffAt ℝ 1 Z z ∧ ContDiffAt ℝ 1 G z)
  outer : (χ =ᶠ[𝓝 z] 1) ∨ ContDiffAt ℝ 1 S z
end Hilbert16.Gluing
end
end -- module Hilbert16.Gluing.Interpolation
section -- module Hilbert16.Expansion.Normalization
noncomputable section
open Filter Function Topology
namespace Hilbert16.Expansion
variable {X : Type*} {l : Filter X} {V : X → ℝ} {f g c E u χ W : X → ℂ}
public def Bounded (l : Filter X) (f : X → ℂ) : Prop := ∃ B : ℝ, ∀ᶠ x in l, ‖f x‖ ≤ B
public def Approaches (l : Filter X) (f c : X → ℂ) : Prop :=
  Tendsto (fun x => f x - c x) l (𝓝 0)
end Hilbert16.Expansion
end
end -- module Hilbert16.Expansion.Normalization
section -- module Hilbert16.Gluing.Isolation
noncomputable section
open Filter Topology
namespace Hilbert16.Expansion
variable {X : Type*} {l : Filter X} {V : X → ℝ} {f g S Z W : X → ℂ}
end Hilbert16.Expansion
end
end -- module Hilbert16.Gluing.Isolation
section -- module Hilbert16.Gluing.Step
noncomputable section
open Filter Set Topology
namespace Hilbert16.Gluing
open CauchyGreen Expansion
variable {X : Type*} {l : Filter X} {D E : Terms X} {f g : X → ℂ}
end Hilbert16.Gluing
end
end -- module Hilbert16.Gluing.Step
section -- module Hilbert16.Gluing.Costs
noncomputable section
open Set Filter Topology
namespace Hilbert16.Gluing
open CauchyGreen
public def far (O : Set ℂ) : Filter ℂ := comap Complex.re atTop ⊓ 𝓟 O
public def Exponential (O : Set ℂ) (D : Terms ℂ) (c k : ℝ) : Prop :=
  ∀ T ∈ D, ∀ᶠ z in far O ⊓ 𝓟 T.support, k * Real.exp (c * z.re) ≤ T.cost z
variable {O Ω : Set ℂ} {D : Terms ℂ} {G L : ℂ → ℂ} {c k : ℝ}
/-- Half the found exponential rate remains available for weighting
by a holomorphic factor. -/
public structure Represents (D : Terms ℂ) (r : ℝ) (E : Defects Ω G) : Prop where
  count : E.q = D.card
  listed : ∀ i, ∃ T ∈ D, E.support i = T.support ∧ E.cost i = fun z => r*T.cost z
end Hilbert16.Gluing
end
end -- module Hilbert16.Gluing.Costs
section -- module Hilbert16.Defects.Gluing
noncomputable section
namespace Hilbert16.Flags.Layout
open Filter Set Topology Gluing
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ) {i : Fin (n+1)}
  {M K A B C U ε J T X W c ρ R q Y : ℝ} {N : ℕ} {O Ω : Set ℂ} {S : Terms ℂ} {G : ℂ → ℂ}
/-- On its support each cost is the cutoff or junction weight itself.
An eventual condition suffices. -/
public def DefectList (A B C U ε J : ℝ) (i : Fin (n+1)) (O : Set ℂ) (S : Terms ℂ) :=
  ∀ t ∈ S, ∀ᶠ z in far O ⊓ 𝓟 t.support, ∃ j X, prev i ≤ j ∧
    L.FirstSector a b B C j z ∧ L.DefectForm a b A U ε J i j z X (t.cost z)
variable {L a b}
namespace DefectList
variable (h : L.DefectList a b A B C U ε J i O S)
  (D : L.Along a b M A B C U ε N i T) (P : Request M C U ε J K N)
include h D P
end DefectList
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Defects.Gluing
section -- module Hilbert16.Defects
end -- module Hilbert16.Defects
section -- module Hilbert16.Flags.Estimates
open Filter Function Set Asymptotics Complex
open scoped Topology
noncomputable section
namespace Hilbert16.Flags
public structure Estimate (f : ℂ → ℂ) (s : ℂ) (x d : ℝ) (k : ℕ) (K ε : ℝ) : Prop where
  analytic : AnalyticAt ℂ f s
  large : 1 ≤ x
  speed : x/2 ≤ d
  real_error : |(f s).re - x| ≤ ε
  phase_error : |(f s).im - s.im*d| ≤ ε*(|s.im| *d)
  derivative : ‖deriv f s - d‖ ≤ ε*d
  jet_bound : ‖iteratedDeriv k f s‖ ≤ K * x * Real.log x ^ (2*k)
variable {α β : Type*} {g : Filter β} {w x d t : β → ℝ} {k : ℕ}
public def scan (f : β → ℂ → ℂ) (t : β → ℝ) : VPath β := fun a v => f a (point (t a) v)
namespace Layout
variable {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n} {i j r : Fin (n+1)}
namespace Ray
public def pathAt (R : L.Ray g) (i : Fin (n+1)) (a : β) := L.path (R.anchor a) (R.test a) i
end Ray
variable [l.NeBot] (L) (B M C : ℝ) (k : ℕ)
end Layout
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Estimates
section -- module Hilbert16.Flags.DomainBounds
open Filter Set Function Complex
open scoped Topology
noncomputable section
namespace Hilbert16.Flags.Layout
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  {i j k : Fin (n+1)} {C A ε : ℝ} (B M U : ℝ)
variable {L B}
variable (L B) [l.NeBot]
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DomainBounds
section -- module Hilbert16.Flags.SideInterval
open Filter Function Set
open scoped Topology
noncomputable section
namespace Hilbert16.Flags
public structure SideInterval (θ F : ℝ → ℝ) (D W : ℝ) : Prop extends SideSegment θ F 2 D 1 where
  velocity : 8 ≤ W
  positive : ∀ t ∈ Icc 0 (goodHeight θ D 1), 32 ≤ F t
  negative : F (rightHeight θ) ≤ -32
  slowest : ∀ t ∈ Icc (goodHeight θ D 1) (2 / D), deriv F t ≤ -W/4
  fastest : ∀ t ∈ Icc 0 (2 / D), ‖deriv F t‖ ≤ 3*W
namespace SideInterval
variable {θ F : ℝ → ℝ} {D W x y : ℝ} (h : SideInterval θ F D W)
include h
theorem good_right : 0 < goodHeight θ D 1 ∧ goodHeight θ D 1 < sideHeight F ∧
    sideHeight F < rightHeight θ ∧ rightHeight θ < 2/D := by
  have hi := h.toSideSegment.interval
  have hs := h.toSideSegment.graph
  rw [min_self] at hi
  exact ⟨hi.1,hs.1.1,hs.1.2,hi.2.2⟩
theorem decrease (hx : goodHeight θ D 1 ≤ x) (hy : y ≤ 2/D) (hle : x ≤ y) :
    W/4*(y-x) ≤ F x - F y ∧ F x - F y ≤ 3*W*(y-x) := by
  have ha : Icc x y ⊆ Icc 0 (2/D) := Icc_subset_Icc (h.good_right.1.le.trans hx) hy
  have hb : Icc x y ⊆ Icc (goodHeight θ D 1) (2/D) := Icc_subset_Icc hx hy
  have hh (t : ℝ) (ht : t ∈ Icc x y) :
      HasDerivAt (fun u => -F u - W/4*u) (-deriv F t - W/4) t := by
    have hd := (h.diff t (ha ht)).hasDerivAt.neg.sub ((hasDerivAt_id t).const_mul (W/4))
    rw [mul_one] at hd
    exact hd
  have hm : MonotoneOn (fun u => -F u - W/4*u) (Icc x y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hh t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hh t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(hh t (interior_subset ht)).deriv]
    linarith only [h.slowest t (hb (interior_subset ht))]
  have hp := hm (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
  have hu := (convex_Icc x y).norm_image_sub_le_of_norm_deriv_le (fun t ht => h.diff t (ha ht))
    (fun t ht => h.fastest t (ha ht)) (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hle),norm_sub_rev] at hu
  exact ⟨by linarith only [hp],le_of_abs_le hu⟩
theorem clearance :
    goodHeight θ D 1 < sideHeight F - 8/W ∧ sideHeight F + 8/W < rightHeight θ := by
  have hp := h.good_right
  have hz := h.toSideSegment.graph.2
  have hlo := (h.decrease le_rfl (hp.2.2.1.le.trans hp.2.2.2.le) hp.2.1.le).2
  have hhi := (h.decrease hp.2.1.le hp.2.2.2.le hp.2.2.1.le).2
  have hw : 0 < W := by linarith [h.velocity]
  have h1 : 8/W < sideHeight F - goodHeight θ D 1 := (div_lt_iff₀ hw).mpr (by
    linarith only [hz,hlo,h.positive _ ⟨hp.1.le,le_rfl⟩])
  have h2 : 8/W < rightHeight θ - sideHeight F :=
    (div_lt_iff₀ hw).mpr (by linarith only [hz,hhi,h.negative])
  exact ⟨by linarith,by linarith⟩
theorem below_margin (hx : 0 ≤ x) (hy : x ≤ sideHeight F - 8/W) : 2 ≤ F x := by
  rcases le_total x (goodHeight θ D 1) with hh | hh
  · exact (by norm_num : (2:ℝ) ≤ 32).trans (h.positive x ⟨hx,hh⟩)
  have hw : 0 < W := by linarith [h.velocity]
  have hl : x ≤ sideHeight F := hy.trans (sub_le_self _ (by positivity))
  have hm := (h.decrease hh (h.good_right.2.2.1.le.trans h.good_right.2.2.2.le) hl).1
  have he := (div_le_iff₀ hw).mp (show 8/W ≤ sideHeight F-x by linarith)
  linarith only [he,hm,h.toSideSegment.graph.2]
theorem above_margin (hx : sideHeight F + 8/W ≤ x) (hy : x ≤ 2/D) : F x ≤ -2 := by
  have hw : 0 < W := by linarith [h.velocity]
  have hl : sideHeight F ≤ x := (le_add_of_nonneg_right (by positivity : 0 ≤ 8/W)).trans hx
  have hm := (h.decrease h.good_right.2.1.le hy hl).1
  have he := (div_le_iff₀ hw).mp (show 8/W ≤ x-sideHeight F by linarith)
  linarith only [he,hm,h.toSideSegment.graph.2]
end SideInterval
namespace Layout.Ray
variable {α β : Type*} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ} {L : Layout f l n}
  {g : Filter β} {R : L.Ray g} {i : Fin (n+1)}
end Layout.Ray
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.SideInterval
section -- module Hilbert16.Flags.Band
open Filter Function Set Complex
open scoped Topology ComplexConjugate
noncomputable section
namespace Hilbert16.Flags
theorem point_mk (u v : ℝ) : point u v = ⟨u,v⟩ := Complex.ext (point_re ..) (point_im ..)
public def envelope (b : ℝ) (d : ℝ → ℝ) := {s : ℂ | b-1 < s.re ∧ |s.im| < 2/d s.re}
public def level (L : ℂ → ℂ) (u : ℝ) := sideHeight (fun t => (L (point u t)).re)
public def thickness (W : ℝ → ℝ) (u : ℝ) := 8 / W u
public def steepness (W : ℝ → ℝ) (u : ℝ) := W u / 4
public structure BandGeometry (b : ℝ) (d W : ℝ → ℝ) (f L : ℂ → ℂ) (n : ℕ) : Prop where
  continuous : ∀ u, b-1 < u → ContinuousAt d u
  rate : ∀ u, b-1 < u → 4 ≤ d u
  segment : ∀ u, b ≤ u → SideInterval (fun v => (f (point u v)).im)
    (fun v => (L (point u v)).re) (d u) (W u)
  hf : ∀ z ∈ envelope b d, ContDiffAt ℝ n f z
  hL : ∀ z ∈ envelope b d, ContDiffAt ℝ n L z
  sym : ∀ z ∈ envelope b d, f (conj z) = conj (f z) ∧ L (conj z) = conj (L z)
  large : ∀ z ∈ envelope b d, 4 ≤ Real.exp (f z).re
  upper : ∀ z ∈ envelope b d, |(f z).im| ≤ Real.pi/2 → (L z).re ≤ Real.exp (f z).re
  escape : Maximum.Escapes (envelope b d) f
namespace BandGeometry
variable {b : ℝ} {d W : ℝ → ℝ} {f L : ℂ → ℂ} {n : ℕ} {O D : Set ℂ} {δ : ℝ}
  (h : BandGeometry b d W f L n)
include h
theorem env_open : IsOpen (envelope b d) := by
  refine isOpen_iff_mem_nhds.mpr fun s hs => ?_
  have hc : ContinuousAt (fun z : ℂ => 2/d z.re) s :=
    continuousAt_const.div ((h.continuous _ hs.1).comp continuous_re.continuousAt)
      (by linarith [h.rate _ hs.1])
  exact (continuous_re.continuousAt.eventually (lt_mem_nhds hs.1)).and
    (continuous_im.abs.continuousAt.eventually_lt hc hs.2)
omit h in
theorem env_sym : ∀ z ∈ envelope b d, conjCLE z ∈ envelope b d := by
  intro z hz; simpa [envelope] using hz
theorem env_width : ∀ z ∈ envelope b d, |z.im| < 1/2 := by
  intro z hz
  have hd := h.rate _ hz.1
  exact hz.2.trans_le ((div_le_iff₀ (by linarith)).mpr (by linarith))
theorem thick_sector {s : ℂ} (hs : s ∈ CauchyGreen.closedTube b (level L + thickness W)) :
    s ∈ envelope b d ∧ |(f s).im| ≤ Real.pi/2 ∧ (0 ≤ s.im → 0 ≤ (f s).im) := by
  have hg := h.segment _ hs.1
  have hh : |s.im| < rightHeight (fun t => (f (point s.re t)).im) := hs.2.trans_lt hg.clearance.2
  have hd := hh.trans hg.good_right.2.2.2
  have he : s ∈ envelope b d := ⟨by linarith [hs.1],hd⟩
  have hm : |s.im| ∈ Icc 0 (2/d s.re) := ⟨abs_nonneg _,hd.le⟩
  have hpos := hg.turn.angle_nonneg hm
  have hupper := (hg.turn.compare rightAngle_mem hm).1.mpr hh.le
  change 0 ≤ (f (point s.re |s.im|)).im at hpos
  change (f (point s.re |s.im|)).im ≤ Real.pi/2 at hupper
  by_cases hi : 0 ≤ s.im
  · rw [abs_of_nonneg hi,point_re_im] at hpos hupper
    exact ⟨he,(abs_of_nonneg hpos).trans_le hupper,fun _ => hpos⟩
  rw [abs_of_neg (not_le.mp hi),point_neg,point_re_im,(h.sym s he).1,conj_im] at hpos hupper
  exact ⟨he,(abs_of_nonpos (neg_nonneg.mp hpos)).trans_le hupper,fun hh => (hi hh).elim⟩
theorem widen (hδ : δ ≤ 1/4) :
    CauchyGreen.widened b (level L) (steepness W) δ ⊆
      CauchyGreen.closedTube b (level L + thickness W) := by
  rintro z ⟨hu,hv⟩
  have hw : 0 < W z.re := by linarith [(h.segment _ hu).velocity]
  have hh : δ / steepness W z.re ≤ thickness W z.re := by
    unfold steepness thickness
    rw [div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) hw.le
  exact ⟨hu,hv.trans (add_le_add_right hh _)⟩
omit h in
theorem vertical_eq (u : ℝ) : (fun t => (L (point u t)).re) = CauchyGreen.vertical L u :=
  funext fun _ => by rw [point_mk]; rfl
/-- Supply the adjustments on any nested open sets with this buffer. -/
public def band (hn : 1 ≤ n) (ho : IsOpen O) (hd : IsOpen D) (hdo : D ⊆ O)
    (hoe : O ⊆ envelope b d) (hos : ∀ z ∈ O, conjCLE z ∈ O)
    (hbuf : CauchyGreen.closedTube b (level L + thickness W) ⊆ D)
    (hδ : δ ∈ Icc 0 (1/4))
    (P : CauchyGreen.Adjustment O D n (Complex.exp ∘ f) δ)
    (Q : CauchyGreen.Adjustment O D n L δ) : CauchyGreen.Band where
  O := O
  D := D
  outerOpen := ho
  innerOpen := hd
  inner := hdo
  reflect := hos
  b := b
  w := 1
  width := zero_le_one
  strip := fun z hz => h.env_width z (hoe hz)
  f := f
  L := L
  order := n
  order_pos := hn
  hf := fun z hz => (h.hf z (hoe hz)).contDiffWithinAt
  hL := fun z hz => (h.hL z (hoe hz)).contDiffWithinAt
  f_conj := fun z hz => (h.sym z (hoe hz)).1
  δ := δ
  δ_nonneg := hδ.1
  δ_small := hδ.2
  scale := P
  side := Q
  large := fun z hz => le_trans (by linarith [hδ.2]) (h.large z (hoe hz))
  v := level L
  r := thickness W
  m := steepness W
  buffer := hbuf
  radius := by
    intro u hu
    have hg := h.segment u hu
    have hw : 0 < W u := by linarith [hg.velocity]
    exact ⟨div_pos (by norm_num) hw,sub_nonneg.mp (hg.good_right.1.trans hg.clearance.1).le⟩
  margin := by
    intro u hu
    have hg := (h.segment u hu).velocity
    have hw : 0 < W u := by linarith
    unfold steepness thickness
    rw [show W u / 4 * (8 / W u) = 2 by field_simp; ring]
    exact ⟨by linarith [hδ.2],by linarith [hδ.2]⟩
  zero := by
    intro u hu
    rw [← vertical_eq]
    exact (h.segment u hu).toSideSegment.graph.2
  slope := by
    intro u hu t ht
    have hg := h.segment u hu
    have hlo := hg.clearance.1.trans ht.1
    have hhi := ht.2.trans (hg.clearance.2.trans hg.good_right.2.2.2)
    have ht0 := hg.good_right.1.trans hlo
    have hm : (⟨u,t⟩ : ℂ) ∈ envelope b d := ⟨by linarith,(abs_of_pos ht0).trans_lt hhi⟩
    have hs := (CauchyGreen.vertical_derivative
      ((h.hL _ hm).differentiableAt (by exact_mod_cast Nat.ne_of_gt hn))).deriv
    rw [← vertical_eq] at hs
    rw [← hs,steepness,← neg_div]
    exact hg.slowest t ⟨hlo.le,hhi.le⟩
  below := by
    intro u hu t ht ht'
    rw [← vertical_eq]
    exact (by linarith [hδ.2] : δ < 2).trans_le ((h.segment u hu).below_margin ht ht'.le)
  above := by
    intro u hu t ht hO
    rw [← vertical_eq]
    exact ((h.segment u hu).above_margin ht.le ((le_abs_self _).trans (hoe hO).2.le)).trans_lt
      (by linarith [hδ.2])
  escape := h.escape.mono fun _ hz => (h.thick_sector (h.widen hδ.2 hz)).1
  angle := fun _ hz => (h.thick_sector (h.widen hδ.2 hz)).2.1.trans (by linarith [Real.pi_pos])
  upper := fun _ hz hi => le_trans (by linarith [Real.pi_pos]) ((h.thick_sector (h.widen hδ.2 hz)).2.2 hi)
  lowerZ := by
    intro z hz
    have hp := Real.cos_nonneg_of_mem_Icc (abs_le.mp (h.thick_sector (h.widen hδ.2 hz)).2.1)
    rw [Complex.exp_re]
    exact le_trans (by norm_num) (mul_nonneg (Real.exp_pos _).le hp)
  upperL := by
    intro z hz
    obtain ⟨he,hp,_⟩ := h.thick_sector (h.widen hδ.2 hz)
    exact (h.upper z he hp).trans (by linarith [Real.exp_pos (f z).re])
public def holomorphic (hn : 1 ≤ n)
    (hf : DifferentiableOn ℂ f (envelope b d)) (hL : DifferentiableOn ℂ L (envelope b d)) :
    CauchyGreen.Band :=
  h.band hn h.env_open h.env_open Subset.rfl Subset.rfl env_sym
    (fun _ hs => (h.thick_sector hs).1) (δ := 0) ⟨le_rfl,by norm_num⟩
    (CauchyGreen.Adjustment.ofHolomorphic le_rfl hf.cexp (fun z hz => by
      change Complex.exp (f (conj z)) = conj (Complex.exp (f z))
      rw [(h.sym z hz).1,exp_conj]))
    (CauchyGreen.Adjustment.ofHolomorphic le_rfl hL fun z hz => (h.sym z hz).2)
end BandGeometry
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Band
section -- module Hilbert16.Flags.PathBand
open Filter Asymptotics Function Set Complex
open scoped Topology ComplexConjugate
noncomputable section
namespace Hilbert16.Flags.Layout
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  (a : α) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) (B M A K U : ℝ)
public abbrev velocity (u : ℝ) := Real.exp (L.realPath a b i u) * L.rate a b i u
public abbrev pathBandGeometry (m : ℕ) :=
  BandGeometry (-B) (L.rate a b i) (L.velocity a b i) (L.path a b i) (L.sideFn a b i A K) m
variable {L a b i B A K}
variable (L i B)
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.PathBand
section -- module Hilbert16.Passage.Charge
noncomputable section
namespace Hilbert16.CauchyGreen.Band.Bounds
open Set Filter Topology Maximum Expansion
variable {P : Band} {L : Level} (A : P.Bounds L.G) {z : ℂ} {d y : ℝ}
public def budget := A.setting.prefactor correctionConstant A.C
end Hilbert16.CauchyGreen.Band.Bounds
namespace Hilbert16.Flags.Layout
open Filter Set Topology Defects
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {i j : Fin (n+1)}
  {M K A B C U ε J T X W c ρ R q Y : ℝ} {N : ℕ} {z : ℂ}
/-- The characteristic side size shared by the two kinds of targets. -/
public def collarSize (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) (u : ℝ) :=
  (1/64:ℝ) * Real.exp (L.realPath a b (prev i) u) * L.speedAt a b i u / L.rate a b i u
namespace Along
variable (D : L.Along a b M A B C U ε N i T) {u : ℝ}
include D
end Along
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Passage.Charge
section -- module Hilbert16.Passage.Direct
noncomputable section
namespace Hilbert16.Flags.Layout
open Filter Set Topology Defects
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {i j : Fin (n+1)} {G : Expansion.Level}
/-- Data of a single glued level, with its complete defect list. -/
public structure Passage (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ)
    (i : Fin (n+1)) (G : Expansion.Level) where
  M : ℝ
  K : ℝ
  A : ℝ
  B : ℝ
  C : ℝ
  U : ℝ
  ε : ℝ
  J : ℝ
  N : ℕ
  T : ℝ
  along : L.Along a b M A B C U ε N i T
  request : Request M C U ε J K N
  p : ℝ
  hp : p ∈ Icc 2 U
  P : CauchyGreen.Band
  log_eq : P.f = L.path a b (prev i)
  side_eq : P.L = L.sideFn a b (prev i) A p
  bounds : P.Bounds G.G
  sector : ∀ z ∈ P.W, L.FirstSector a b B C (prev i) z
  ray : ∀ᶠ u : ℝ in atTop, (P.L u).re ≤ G.scale u
  terms : Gluing.Terms ℂ
  defects : L.DefectList a b A B C U ε J i P.W terms
  rate : ℝ
  pos : 0 < rate
  represents : Gluing.Represents terms rate bounds.E
namespace Passage
variable (H : L.Passage a b i G) {z : ℂ} {R : ℝ}
public def fixedExponent (M : ℝ) := min 1 (exponent M (1/64) (1/8)) / 2
public def multiple (R : ℝ) := H.rate / collarFactor H.K R (1/64) (1/8)
/-- Bounds transported to the supports in the proxy band. -/
public structure Active (H : L.Passage a b i G) (R v : ℝ) : Prop where
  height : H.P.b < v
  forward : -H.B ≤ v
  margin : 32 * H.ε ≤ L.realPath a b (prev i) v
  size : 8 ≤ L.collarSize a b i v
  slope : 100*(H.bounds.C+1) ≤ H.multiple R * L.targetWeight a b i v
  center : 100*(H.bounds.C+1) ≤ Real.exp (exponent H.M (1/64) (1/8)*L.gapAt a b i v)
  gain : 1024 ≤ Real.exp (fixedExponent H.M * L.realPath a b i v)
  left : ∀ w ∈ H.P.W, w.re = H.P.b → (H.P.L w).re ≤ L.collarSize a b i v/8
  costs : ∀ k w, w ∈ H.P.W → w ∈ H.bounds.E.support k → L.collarSize a b i v/8 ≤ (H.P.L w).re →
    ∃ X W B', -B' ≤ v ∧ H.bounds.E.cost k w = H.rate*W ∧
      L.CostBounds a b H.M H.K B' (1/64) (1/8) R H.rate 0 i w X W
end Passage
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Passage.Direct
section -- module Hilbert16.Passage.Targets
noncomputable section
namespace Hilbert16.Flags.Layout.Passage
open Filter Set Topology Defects
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {i : Fin (n+1)} {G : Expansion.Level}
  {H : L.Passage a b i G} {z : ℂ} {R : ℝ}
public def Central (H : L.Passage a b i G) (z : ℂ) : Prop :=
  L.FirstSector a b H.B H.C (prev i) z ∧ 1/16 ≤ L.cosine a b (prev i) z
namespace Active
variable (h : H.Active R z.re)
include h
end Active
end Hilbert16.Flags.Layout.Passage
end
end -- module Hilbert16.Passage.Targets
section -- module Hilbert16.Passage.Window
noncomputable section
namespace Hilbert16.Defects.Rate
open Set Topology
variable {S : Set ℝ} (F : Rate S) {u v : ℝ}
end Hilbert16.Defects.Rate
namespace Hilbert16.Flags.Layout.Passage
open Set Topology Filter
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {i : Fin (n+1)} {G : Expansion.Level}
  (H : L.Passage a b i G) {z : ℂ} {d : ℝ}
/-- The constants for the tube are fixed with the flag. -/
public def κ := fixedExponent H.M / 2
public def span := 4 / H.κ
public def steep := 8 * H.span
public def cross (z : ℂ) := L.speedAt a b i z.re - H.steep * L.rate a b (prev i) z.re
public def height (_H : L.Passage a b i G) (z : ℂ) := |z.im| * L.rate a b i z.re
public def window (d : ℝ) := {z : ℂ | d < z.re ∧ H.height z < H.span ∧ 0 < H.cross z}
public def closedWindow (d : ℝ) := {z : ℂ | d ≤ z.re ∧ H.height z ≤ H.span ∧ 0 ≤ H.cross z}
end Hilbert16.Flags.Layout.Passage
end
end -- module Hilbert16.Passage.Window
section -- module Hilbert16.Passage.Operating
noncomputable section
namespace Hilbert16.CauchyGreen.Defects
variable {G : ℂ → ℂ} {Ω W : Set ℂ}
public def restrict (E : Defects W G) (h : Ω ⊆ W) : Defects Ω G where
  q := E.q
  support := E.support
  cost := E.cost
  c := E.c
  k := E.k
  hc := E.hc
  hk := E.hk
  exponential i z hz hi := E.exponential i z (h hz) hi
  defect z hz := E.defect z (h hz)
end Hilbert16.CauchyGreen.Defects
namespace Hilbert16.Flags.Layout.Passage
open Set Topology Filter Defects
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {i : Fin (n+1)} {G : Expansion.Level}
  (H : L.Passage a b i G) {z : ℂ} {d : ℝ} {ψ : ℂ → ℂ}
/-- Multiplier allowing both boundary decay and interior defects. -/
public def smallRate := min 1 (min (H.multiple H.steep / 1024) (H.rate / (factor H.K + 1))) / Real.exp 6
public def tubeRate := H.smallRate * (Real.sinh H.κ * Real.cos 1)
public def decayRate := min H.tubeRate (H.multiple H.steep / 1024)
public def tubeBudget := Real.exp H.bounds.budget + 2 * (Maximum.correctionConstant *
  (H.bounds.E.q * H.bounds.E.M) * Real.exp (-H.P.b) * (1 + H.P.w))
public def prefactor := max H.bounds.budget H.tubeBudget
/-- The logarithmic proxy is holomorphic on the wide window, which
may cross the side of the faster band. -/
public structure Wide (H : L.Passage a b i G) (ψ : ℂ → ℂ) (d : ℝ) : Prop where
  outer : ∀ z ∈ H.closedWindow d, z ∈ H.P.O ∧ H.Central z
  hol : ∀ z ∈ H.closedWindow d, DifferentiableAt ℂ ψ z
  real_error : ∀ z ∈ H.closedWindow d, |(ψ z).re - L.realPath a b i z.re| ≤ 1
  imag_error : ∀ z ∈ H.closedWindow d, |(ψ z).im - z.im * L.rate a b i z.re| ≤ 1
public structure Operating (H : L.Passage a b i G) (ψ : ℂ → ℂ) (d : ℝ) extends H.Wide ψ d where
  forward : -H.B ≤ d
  active : ∀ u, d ≤ u → H.Active H.steep u
  large : ∀ u, d ≤ u → 64 ≤ L.realPath a b i u
  cost : ∀ z ∈ H.closedWindow d, ∀ k, z ∈ H.bounds.E.support k →
    H.smallRate * Real.exp 6 * L.junctionWeight a b i z.re ≤ H.bounds.E.cost k z
namespace Operating
variable {H} (D : H.Operating ψ d)
include D
end Operating
end Hilbert16.Flags.Layout.Passage
end
end -- module Hilbert16.Passage.Operating
section -- module Hilbert16.Passage.Sinh
noncomputable section
namespace Hilbert16.Flags.Layout.Passage
open Set Filter Topology Maximum Defects
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {i : Fin (n+1)} {G : Expansion.Level}
  (H : L.Passage a b i G) {d : ℝ} {z w : ℂ} {ψ : ℂ → ℂ}
namespace Operating
variable {H} (D : H.Operating ψ d)
include D
end Operating
end Hilbert16.Flags.Layout.Passage
end
end -- module Hilbert16.Passage.Sinh
section -- module Hilbert16.Passage.Tube
noncomputable section
namespace Hilbert16.Flags.Layout.Passage
open Set Filter Topology Maximum CauchyGreen
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {i : Fin (n+1)} {G : Expansion.Level}
  {H : L.Passage a b i G} {d : ℝ} {z w : ℂ} {ψ : ℂ → ℂ}
namespace Operating
variable (D : H.Operating ψ d)
include D
end Operating
variable (H)
end Hilbert16.Flags.Layout.Passage
end
end -- module Hilbert16.Passage.Tube
section -- module Hilbert16.Passage.Preparation
noncomputable section
namespace Hilbert16.CauchyGreen
open Filter Set Topology Maximum
namespace Band
variable (P : Band) (c : ℝ) (hc : P.b ≤ c)
lemma narrowed (hc : P.b ≤ c) : widened c P.v P.m P.δ ⊆ P.W :=
  fun _ hz => ⟨hc.trans hz.1,hz.2⟩
/-- Move the left endpoint keeping both corrections and their domains. -/
public def cut : Band :=
  { P with
    b := c
    buffer := fun _ hz => P.buffer ⟨hc.trans hz.1,hz.2⟩
    radius := fun u hu => P.radius _ (hc.trans hu)
    margin := fun u hu => P.margin _ (hc.trans hu)
    zero := fun u hu => P.zero _ (hc.trans hu)
    slope := fun u hu => P.slope _ (hc.trans hu)
    below := fun u hu => P.below _ (hc.trans hu)
    above := fun u hu => P.above _ (hc.trans hu)
    escape := by
      intro t
      obtain ⟨R,hR⟩ := P.escape t
      exact ⟨R,fun z hz => hR z (P.narrowed c hc hz)⟩
    angle := fun z hz => P.angle z (P.narrowed c hc hz)
    upper := fun z hz => P.upper z (P.narrowed c hc hz)
    lowerZ := fun z hz => P.lowerZ z (P.narrowed c hc hz)
    upperL := fun z hz => P.upperL z (P.narrowed c hc hz) }
end Band
end Hilbert16.CauchyGreen
namespace Hilbert16.Flags.Layout
open Filter Set Topology Gluing
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {i : Fin (n+1)} {G : Expansion.Level}
  {M K A B C U ε J T p : ℝ} {N : ℕ} {O Ω : Set ℂ} {S : Terms ℂ} {P : CauchyGreen.Band}
/-- The analytic inputs for one application of the weighted principle.
A common real-part bound suffices for both the interior and frontier. -/
public structure GlueBounds (P : CauchyGreen.Band) (G : Expansion.Level) (S : Terms ℂ) : Prop where
  smooth : ∀ᶠ z in far P.W, ContDiffAt ℝ 1 G.G z
  control : Control (far P.W) S (CauchyGreen.dbar G.G)
  growth : ∃ C ≥ 0, ∃ h, ∀ᶠ z in far P.W, ‖G.G z‖ ≤ Real.exp (C * (Complex.exp (P.f z)).re + h)
  ray : ∀ᶠ u : ℝ in atTop, (P.L u).re ≤ G.scale u
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Passage.Preparation
section -- module Hilbert16.Passage.Collars
noncomputable section
namespace Hilbert16.Flags.Layout
open Filter Set Topology
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ) {i j : Fin (n+1)} {G : Expansion.Level}
  {M K A B C U ε J T p d : ℝ} {N : ℕ} {z : ℂ}
/-- A collar contains the contours with parameter ranging between
two thirds and three halves of the specified parameter. -/
public def goodCollar (i : Fin (n+1)) (ε : ℝ) : Set ℂ :=
  {z | |z.im| * L.rate a b i z.re ≤ 2 ∧ |(L.path a b i z).im| ≤ Real.pi/2 ∧
    2/3*ε ≤ L.rate a b i z.re * L.cosine a b i z ∧ L.rate a b i z.re * L.cosine a b i z ≤ 3/2*ε}
public def CollarData (i : Fin (n+1)) : Prop := ∀ ε > 0, ∀ᶠ z in Gluing.far (L.goodCollar a b i ε),
  0 ≤ L.junctionWeight a b i z.re ∧ ε/3 * L.junctionWeight a b i z.re ≤ L.reScale a b i z ∧
    L.reScale a b i z ≤ 3*ε * L.junctionWeight a b i z.re
variable {L a b}
public def CollarData.collars (D : L.CollarData a b i) : Expansion.Collars ℂ where
  V z := L.junctionWeight a b i z.re
  Z z := Complex.exp (L.path a b i z)
  points ε := Gluing.far (L.goodCollar a b i ε)
  bounds := eventually_mem_nhdsWithin.mono fun _ h => D _ h
/-- A logarithm with unit accuracy on the faster strip and the phase
margin near the axis on the slower strip. -/
public structure SlabData (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ)
    (i : Fin (n+1)) (O : Set ℂ) (ψ : ℂ → ℂ) (d W : ℝ) : Prop where
  contains : ∀ z, d ≤ z.re → |z.im| * L.rate a b (prev i) z.re < 2 → z ∈ O
  angle : ∀ z, d ≤ z.re → 4*|z.im| * L.rate a b (prev i) z.re ≤ 1 →
    |(L.path a b (prev i) z).im| ≤ 1/2
  proxy : ∀ z, d ≤ z.re → |z.im| * L.rate a b i z.re ≤ W →
    DifferentiableAt ℂ ψ z ∧ |(ψ z).re - L.realPath a b i z.re| ≤ 1 ∧
      |(ψ z).im - z.im * L.rate a b i z.re| ≤ 1
namespace Passage
variable (H : L.Passage a b i G) {ψ : ℂ → ℂ}
end Passage
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Passage.Collars
section -- module Hilbert16.Passage.Paths
noncomputable section
namespace Hilbert16.Flags.Layout
open Filter Set Topology
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) {i : Fin (n+1)} {M K A B C U ε J T p W : ℝ} {N : ℕ}
public def extent (M : ℝ) := 4 / (Passage.fixedExponent M / 2)
variable {L} {a : α} {b : Fin (n+1) → ℂ → ℂ} {G : Expansion.Level} {S : Gluing.Terms ℂ}
  {P : CauchyGreen.Band} {ψ : ℂ → ℂ} {d : ℝ}
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Passage.Paths
section -- module Hilbert16.Passage.Heights
noncomputable section
namespace Hilbert16.Flags.Layout
open Filter Set Topology
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {i : Fin (n+1)}
  {A B C K ε δ : ℝ} {z : ℂ}
/-- Geometry of a closed inner band. It uses the uncorrected collar,
even for the holomorphic proxies. -/
public structure GoodLevels (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ)
    (i : Fin (n+1)) (B ε : ℝ) (v : ℝ → ℝ) : Prop where
  epsilon : 0 < ε
  continuous : Continuous v
  pos : ∀ u, -B ≤ u → 0 < v u
  rate : ∀ u, -B ≤ u → 0 < L.rate a b i u
  short : ∀ z ∈ CauchyGreen.closedTube (-B) v, |z.im| * L.rate a b i z.re < 2
  sector : ∀ z ∈ CauchyGreen.closedTube (-B) v, |(L.path a b i z).im| ≤ Real.pi/2
  margin : ∀ z ∈ CauchyGreen.closedTube (-B) v, ε ≤ L.rate a b i z.re * L.cosine a b i z
  edge : ∀ z ∈ CauchyGreen.closedTube (-B) v, |z.im| = v z.re → z ∈ L.goodCollar a b i ε
public def innerLevel (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ)
    (i : Fin (n+1)) (B ε u : ℝ) := L.goodLevel a b i ε (max (-B) u)
namespace Geometry
variable (h : L.Geometry a b i B C A K δ) (he : 0 < ε) (hle : ε ≤ δ)
include h he hle
end Geometry
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Passage.Heights
section -- module Hilbert16.Dynamic.Shape
open Filter Set Function Complex
open scoped Topology ComplexConjugate
noncomputable section
namespace Hilbert16.Flags.Layout
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  (a : α) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) (B C A K ε : ℝ)
/-- One extra unit of backstep supplies neighborhoods at the left endpoint. -/
public structure ShapeGeometry : Prop where
  segment : ∀ u, -(B+1) ≤ u → SideSegment (L.phase a b i u) (L.sideRe a b i A K u) C (L.rate a b i u) ε
  strip : ∀ u, -(B+1) ≤ u → ∀ v, |v| ≤ C/L.rate a b i u →
    0 < (L.path a b i (point u v)).re ∧ ∀ j ≤ i, ContDiffAt ℝ 1 (L.path a b j) (point u v)
  symmetric : ∀ u, -(B+1) ≤ u → ∀ v, |v| ≤ C/L.rate a b i u →
    ∀ j, L.dep j → b j (conj (point u v)) = conj (b j (point u v))
  rate : ∀ u, -B ≤ u → ContDiffAt ℝ 1 (L.rate a b i) u
variable {L a b i B C A K ε}
namespace ShapeGeometry
variable (h : L.ShapeGeometry a b i B C A K ε) {u v : ℝ}
include h
end ShapeGeometry
namespace ShapeGeometry
variable {δ : ℝ}
variable (h : L.ShapeGeometry a b i B C A K δ) (he : 0 < ε) (hle : ε ≤ δ)
include h he hle
end ShapeGeometry
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Dynamic.Shape
section -- module Hilbert16.Passage.InnerBand
noncomputable section
open Set Filter Topology
namespace Hilbert16.CauchyGreen.Band
variable (P : Band) {v : ℝ → ℝ} {d ε : ℝ}
/-- Inner junction data, in uncorrected coordinates. -/
public structure InnerBand (P : Band) (d : ℝ) (v : ℝ → ℝ) (ε : ℝ) : Prop where
  cont : Continuous v
  pos : ∀ u, d ≤ u → 0 < v u
  epsilon : 0 < ε
  inside : ∀ᶠ z in Gluing.far (closedTube d v), z ∈ P.D
  escape : Maximum.Escapes (closedTube d v) (Complex.exp ∘ P.f)
  sector : ∀ z ∈ closedTube d v, |(P.f z).im| ≤ Real.pi / 2
  margin : ∀ z ∈ closedTube d v, ε * |z.im| ≤ 2 * Real.cos (P.f z).im
variable {P} (D : P.InnerBand d v ε)
include D
end Hilbert16.CauchyGreen.Band
namespace Hilbert16.Flags.Layout
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {i j : Fin (n+1)}
  {A B C K U ε δ M T : ℝ} {N : ℕ} {v : ℝ → ℝ} {P : CauchyGreen.Band}
namespace GoodLevels
variable (D : L.GoodLevels a b i B ε v)
include D
end GoodLevels
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Passage.InnerBand
section -- module Hilbert16.Passage.Junction
noncomputable section
namespace Hilbert16.CauchyGreen.Band
open Set Filter Topology Maximum Gluing
variable {P : Band} {G W Z : ℂ → ℂ} {d b ε : ℝ} {v : ℝ → ℝ}
/-- Ordinary estimates at one transition. The divisor W is
holomorphic and has bounded error relative to Z. -/
public structure JunctionBounds (P : Band) (G W Z : ℂ → ℂ) (d : ℝ) (v : ℝ → ℝ) : Prop where
  smooth : ∀ᶠ z in far (closedTube d v), ContDiffAt ℝ 1 G z
  divisor : ∀ᶠ z in far (closedTube d v), DifferentiableAt ℂ W z ∧ 0 ≤ (Z z).re
  error : ∃ k ≥ 0, ∀ᶠ z in far (closedTube d v), |(W z).re - (Z z).re| ≤ k
  defects : ∃ (S : Terms ℂ) (c k : ℝ), 0 < c ∧ 0 < k ∧ Exponential (closedTube d v) S c k ∧
    Control (far (closedTube d v)) S (dbar G)
  growth : ∃ A ≥ 0, ∃ B ≥ 0, ∀ᶠ z in far (closedTube d v),
    ‖G z‖ ≤ Real.exp (A * (Complex.exp (P.f z)).re + B)
  edge : ∃ C ≥ 0, ∀ᶠ z in far (closedTube d v), |z.im| = v z.re → ‖G z‖ ≤ Real.exp ((Z z).re + C)
namespace InnerBand
variable (D : P.InnerBand d v ε) (H : JunctionBounds P G W Z d v)
include D H
end InnerBand
end Hilbert16.CauchyGreen.Band
end
end -- module Hilbert16.Passage.Junction
section -- module Hilbert16.Passage.InnerPaths
noncomputable section
namespace Hilbert16.Flags.Layout
open Set Filter Topology Defects
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {i : Fin (n+1)}
  {M A B C U ε p : ℝ}
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Passage.InnerPaths
section -- module Hilbert16.Passage
end -- module Hilbert16.Passage
section -- module Hilbert16.Dynamic.Slab
noncomputable section
namespace Hilbert16.Flags.Layout
open Filter Set Complex Topology
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {B W K : ℝ}
  {i : Fin (n+1)}
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Dynamic.Slab
section -- module Hilbert16.Elimination.ExpExpr
noncomputable section
open Function Set Filter Topology
namespace Hilbert16
variable {E X Y Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
public inductive ExpExpr (h : E → X) : (E → ℝ) → Prop
  | input (L : E →L[ℝ] ℝ) : ExpExpr h L
  | leaf (L : X →L[ℝ] ℝ) : ExpExpr h (L ∘ h)
  | const (c : ℝ) : ExpExpr h (fun _ => c)
  | add {u v} (p : ExpExpr h u) (q : ExpExpr h v) : ExpExpr h (u+v)
  | mul {u v} (p : ExpExpr h u) (q : ExpExpr h v) : ExpExpr h (u*v)
  | exp {u} (p : ExpExpr h u) : ExpExpr h (Real.exp ∘ u)
namespace ExpExpr
variable {h : E → X} {u v : E → ℝ}
def Extends (a : E → X) (b : E → Y) : Prop := ∃ p : Y →L[ℝ] X, a = p ∘ b
variable [FiniteDimensional ℝ E]
variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
end ExpExpr
end Hilbert16
end
end -- module Hilbert16.Elimination.ExpExpr
section -- module Hilbert16.Elimination.Limits
noncomputable section
open Function Filter Metric Set Topology
namespace Hilbert16.Elimination
variable {P E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {l : Filter P} {K : P × E → E} {x : E} {A : E →L[ℝ] E}
omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] in
theorem ds_eq {p : P} {y : E} (hf : DifferentiableAt ℝ K (p,y)) :
    ds K (p,y) = fderiv ℝ (fun v => K (p,v)) y :=
  (hf.hasFDerivAt.comp y (hasFDerivAt_prodMk_right p y)).fderiv.symm
def error (A : E →L[ℝ] E) (K : P × E → E) (w : P × E) :=
  ‖ContinuousLinearMap.id ℝ E - A.comp (ds K w)‖
omit [FiniteDimensional ℝ P] in
theorem ready_open (A : E →L[ℝ] E) (K : P × E → E) (x : E) {r : ℝ} (hr : 0 < r) :
    IsOpen {p : P | (∀ y ∈ closedBall x r, AnalyticAt ℝ K (p,y) ∧ error A K (p,y) < 1/2) ∧
      ‖A (K (p,x))‖ < r/2} := by
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  have hv : ∀ᶠ q in 𝓝 p, ∀ y ∈ closedBall x r, AnalyticAt ℝ K (q,y) ∧ error A K (q,y) < 1/2 := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro y hy
    obtain ⟨ha,he⟩ := hp.1 _ hy
    have hd : ContinuousAt (error A K) (p,y) := by
      have hf := ha.fderiv.continuousAt
      unfold error ds
      fun_prop
    exact ha.eventually_analyticAt.and (hd.eventually_lt continuousAt_const he)
  have hc : ContinuousAt (fun q => ‖A (K (q,x))‖) p := by
    have ha := (hp.1 x (mem_closedBall_self hr.le)).1.continuousAt
    fun_prop
  exact hv.and (hc.eventually_lt continuousAt_const hp.2)
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Limits
section -- module Hilbert16.Elimination.Coordinate
noncomputable section
open Function Filter Metric Set Topology
namespace Hilbert16.Elimination
variable {P E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {l : Filter P} {K : P × E → E} {x : E}
/-- The replacement coordinate w is kept until a centre restriction. -/
public def target (K : P × E → E) (q : (P × E) × E) := K (q.1.1,q.2) - q.1.2
public structure Coordinate (l : Filter P) (K : P × E → E) (x : E) where
  U : Set (P × E)
  large : U ∈ l ×ˢ 𝓝 (0:E)
  R : ℝ
  pos : 0 < R
  inverse : E →L[ℝ] E
  box : RootBox U (target K) inverse x R
  limit : Tendsto box.root (l ×ˢ 𝓝 0) (𝓝 x)
namespace Coordinate
variable (C : Coordinate l K x) {p : P} {w y : E}
public def restore (q : P × E) := (q.1,C.box.root q)
public def centre (p : P) := C.restore (p,0)
theorem analytic : AnalyticOnNhd ℝ C.restore C.U :=
  fun _ h => analyticAt_fst.prod (C.box.analytic_root _ h)
omit [FiniteDimensional ℝ P] in
theorem apply_restore (h : (p,w) ∈ C.U) : K (C.restore (p,w)) = w :=
  sub_eq_zero.mp (C.box.spec h).2
omit [FiniteDimensional ℝ P] in
theorem recover (h : (p,w) ∈ C.U) (hy : y ∈ closedBall x C.R) (he : K (p,y) = w) :
    C.restore (p,w) = (p,y) := Prod.ext rfl (C.box.unique h hy (sub_eq_zero.mpr he))
omit [FiniteDimensional ℝ P] in
theorem injOn : InjOn C.restore C.U := by
  rintro ⟨p,w⟩ hp ⟨q,v⟩ hq he
  have hf := congrArg Prod.fst he
  exact Prod.ext hf
    ((C.apply_restore hp).symm.trans ((congrArg K he).trans (C.apply_restore hq)))
omit [FiniteDimensional ℝ P] in
theorem anchor {ι : Type*} {t : Filter ι} {p : ι → P} {y : ι → E}
    (hp : Tendsto p t l) (hy : Tendsto y t (𝓝 x))
    (hw : Tendsto (fun i => K (p i,y i)) t (𝓝 0)) :
    ∀ᶠ i in t, (p i,K (p i,y i)) ∈ C.U ∧ C.restore (p i,K (p i,y i)) = (p i,y i) := by
  filter_upwards [(hp.prodMk hw).eventually C.large,hy.eventually (closedBall_mem_nhds _ C.pos)]
    with i hi hy
  exact ⟨hi,C.recover hi hy rfl⟩
end Coordinate
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Coordinate
section -- module Hilbert16.Elimination.Multiplicity
noncomputable section
open Polynomial Set Filter Topology
namespace Hilbert16.Elimination
/-- The polynomial in the rescaled coordinate, allowing the coefficients
to incorporate the factorials and the powers of the inverse derivative. -/
public def centered (m : ℕ) (g : ℝ) (c : ℕ → ℝ) : Polynomial ℝ :=
  monomial m g + ∑ j ∈ Finset.range (m-1), monomial j (c j)
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Multiplicity
section -- module Hilbert16.Elimination.Coefficients
noncomputable section
open Polynomial Filter Set Topology
namespace Hilbert16.Elimination
public def power (m j : ℕ) := 2 * (m.factorial / (m-j))
theorem power_weight {m j : ℕ} (hj : j < m) :
    (m-j) * power m j = 2 * m.factorial := by
  unfold power
  rw [mul_left_comm,Nat.mul_div_cancel' (Nat.dvd_factorial (by omega) (by omega))]
theorem power_pos {m j : ℕ} (hj : j < m) : 0 < power m j := by
  have := power_weight hj
  apply Nat.pos_of_ne_zero
  intro he
  rw [he,mul_zero] at this
  have := Nat.factorial_pos m
  omega
theorem power_even (m j : ℕ) : Even (power m j) := ⟨_,two_mul _⟩
/-- H in Lemma 8.8. The centre guarantees that the missing term
of degree m-1 vanishes. -/
public def mass (m : ℕ) (c : ℕ → ℝ) : ℝ := ∑ j ∈ Finset.range (m-1), c j ^ power m j
public def quotients (m : ℕ) (c : ℕ → ℝ) (s : ℝ) (j : ℕ) : ℝ := c j / s ^ (m-j)
variable {m j : ℕ} {c : ℕ → ℝ}
theorem mass_tendsto {X : Type*} {l : Filter X} {b : X → ℕ → ℝ}
    (hb : ∀ j < m-1, Tendsto (fun x => b x j) l (𝓝 (c j))) :
    Tendsto (fun x => mass m (b x)) l (𝓝 (mass m c)) :=
  tendsto_finsetSum _ fun j hj => (hb j (Finset.mem_range.mp hj)).pow _
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Coefficients
section -- module Hilbert16.Elimination.Taylor
noncomputable section
open Polynomial Filter Set Topology
namespace Hilbert16.Elimination
public def jet (f : ℝ → ℝ) (z : ℝ) (k : ℕ) : ℝ := iteratedDeriv k f z
variable {m : ℕ} {z y : ℝ} {f : ℝ → ℝ}
public def leading (m : ℕ) (g : ℝ) (c : ℕ → ℝ) : Polynomial ℝ :=
  centered m (g * g⁻¹^m / m.factorial) (fun j => c j * g⁻¹^j / j.factorial)
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Taylor
section -- module Hilbert16.Elimination.Rescale
noncomputable section
open Filter Set Topology
namespace Hilbert16.Elimination
variable {X : Type*} {l : Filter X} {m : ℕ}
/-- The derivative centre of a family along the sequence. -/
public structure Centre (l : Filter X) (m : ℕ) where
  hm : 2 ≤ m
  f : X → ℝ → ℝ
  z : X → ℝ
  y : X → ℝ
  analytic : ∀ᶠ x in l, AnalyticOnNhd ℝ (f x) (uIcc (z x) (y x))
  centre : ∀ᶠ x in l, jet (f x) (z x) (m-1) = 0
  g : ℝ
  hg : g ≠ 0
  uniform : ∀ p : X → ℝ, (∀ᶠ x in l, p x ∈ uIcc (z x) (y x)) →
    Tendsto (fun x => jet (f x) (p x) m) l (𝓝 g)
namespace Centre
variable (D : Centre l m)
public def c (x : X) : ℕ → ℝ := jet (D.f x) (D.z x)
public def w (x : X) : ℝ := jet (D.f x) (D.y x) (m-1)
public def field (x : X) : ℝ := D.f x (D.y x)
public def H (x : X) : ℝ := mass m (D.c x)
end Centre
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Rescale
section -- module Hilbert16.Elimination.Visible
noncomputable section
open Filter Set Topology
namespace Hilbert16.Elimination
variable {X : Type*} {l : Filter X} {m : ℕ}
public def size (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m-1), |x^j / j.factorial|
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Visible
section -- module Hilbert16.Elimination.Contact
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination
variable {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {l : Filter P} {f : P × ℝ → ℝ} {t : ℝ} {m : ℕ}
public def vertical (f : P × ℝ → ℝ) (k : ℕ) (q : P × ℝ) :=
  jet (fun z => f (q.1,z)) q.2 k
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Contact
section -- module Hilbert16.Elimination.Centred
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination
variable {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {ι : Type*} {l : Filter P} {s : Filter ι} {f : P × ℝ → ℝ}
  {t : ℝ} {m : ℕ} {p : ι → P} {z y v : ι → ℝ}
theorem between_tendsto (hz : Tendsto z s (𝓝 t)) (hy : Tendsto y s (𝓝 t))
    (hv : ∀ᶠ i in s, v i ∈ uIcc (z i) (y i)) : Tendsto v s (𝓝 t) := by
  have h₁ := hz.min hy
  have h₂ := hz.max hy
  rw [min_self] at h₁
  rw [max_self] at h₂
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
    (hv.mono fun _ hi => hi.1) (hv.mono fun _ hi => hi.2)
theorem analytic_segment (ha : ∀ᶠ q in l ×ˢ 𝓝 t, AnalyticAt ℝ f q)
    (hp : Tendsto p s l) (hz : Tendsto z s (𝓝 t)) (hy : Tendsto y s (𝓝 t)) :
    ∀ᶠ i in s, AnalyticOnNhd ℝ (fun w => f (p i,w)) (uIcc (z i) (y i)) := by
  obtain ⟨U,hU,V,hV,h⟩ := mem_prod_iff.mp ha
  obtain ⟨a,b,ht,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  have he := Ioo_mem_nhds ht.1 ht.2
  filter_upwards [hp.eventually hU,hz.eventually he,hy.eventually he] with i hi hz hy w hw
  have h₁ : w ∈ Ioo a b := ⟨(lt_min hz.1 hy.1).trans_le hw.1,hw.2.trans_lt (max_lt hz.2 hy.2)⟩
  have h₂ : AnalyticAt ℝ f (p i,w) := h ⟨hi,hab h₁⟩
  exact h₂.comp (analyticAt_const.prod analyticAt_id)
/-- A regular chart obtained from a nonzero directional jet. -/
public structure Contact (l : Filter P) (f : P × ℝ → ℝ) (t : ℝ) (m : ℕ) where
  chart : Coordinate l (vertical f (m-1)) t
  order : 2 ≤ m
  analytic : ∀ᶠ q in l ×ˢ 𝓝 t, AnalyticAt ℝ f q
  g : ℝ
  nonzero : g ≠ 0
  top : Tendsto (vertical f m) (l ×ˢ 𝓝 t) (𝓝 g)
  low : ∀ j < m, Tendsto (vertical f j) (l ×ˢ 𝓝 t) (𝓝 0)
namespace Contact
variable (C : Contact l f t m)
public def base (p : P) := C.chart.box.root (p,0)
public def coeff (p : P) (j : ℕ) := vertical f j (p,C.base p)
public def H (p : P) := mass m (C.coeff p)
theorem base_limit : Tendsto C.base l (𝓝 t) :=
  C.chart.limit.comp (tendsto_id.prodMk tendsto_const_nhds)
theorem coeff_limit {j : ℕ} (hj : j < m) :
    Tendsto (fun p => C.coeff p j) l (𝓝 0) :=
  (C.low _ hj).comp (tendsto_id.prodMk C.base_limit)
theorem mass_limit : Tendsto C.H l (𝓝 0) := by
  have he : mass m (fun _ => 0) = 0 := by
    unfold mass
    refine Finset.sum_eq_zero fun i hi => ?_
    simp [ne_of_gt (power_pos (m := m) (j := i) (by have := Finset.mem_range.mp hi; omega))]
  rw [← he]
  exact mass_tendsto fun j hj => C.coeff_limit (by omega)
public def along (hp : Tendsto p s l) (hy : Tendsto y s (𝓝 t)) : Centre s m where
  hm := C.order
  f := fun i w => f (p i,w)
  z := C.base ∘ p
  y := y
  analytic := analytic_segment C.analytic hp (C.base_limit.comp hp) hy
  centre := ((hp.prodMk tendsto_const_nhds).eventually C.chart.large).mono
    fun _ hi => C.chart.apply_restore hi
  g := C.g
  hg := C.nonzero
  uniform := fun _ hv => C.top.comp (hp.prodMk (between_tendsto (C.base_limit.comp hp) hy hv))
end Contact
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Centred
section -- module Hilbert16.Elimination.Drop
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Contact
variable {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {ι : Type*} {l : Filter P} {s : Filter ι} {f : P × ℝ → ℝ}
  {t : ℝ} {m : ℕ} (C : Contact l f t m)
/-- Evaluation by the inverse coordinate map. -/
public def divided (p : P) (r u : ℝ) := f (C.chart.restore (p,r*u)) / r^m
end Hilbert16.Elimination.Contact
end
end -- module Hilbert16.Elimination.Drop
section -- module Hilbert16.Elimination.Box
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination
public structure Box where
  X : Type
  Y : Type
  [groupX : NormedAddCommGroup X]
  [spaceX : NormedSpace ℝ X]
  [finiteX : FiniteDimensional ℝ X]
  [freeX : Nontrivial X]
  [groupY : NormedAddCommGroup Y]
  [spaceY : NormedSpace ℝ Y]
  [finiteY : FiniteDimensional ℝ Y]
  free : Filter X
  x : ℕ → X
  y : ℕ → Y
  b : Y
  hx : Tendsto x atTop free
  hy : Tendsto y atTop (𝓝 b)
public instance (B : Box) : NormedAddCommGroup B.X := B.groupX
public instance (B : Box) : NormedSpace ℝ B.X := B.spaceX
public instance (B : Box) : FiniteDimensional ℝ B.X := B.finiteX
public instance (B : Box) : Nontrivial B.X := B.freeX
public instance (B : Box) : NormedAddCommGroup B.Y := B.groupY
public instance (B : Box) : NormedSpace ℝ B.Y := B.spaceY
public instance (B : Box) : FiniteDimensional ℝ B.Y := B.finiteY
namespace Box
variable (B : Box)
public abbrev Scalar := B.X × B.Y → ℝ
public def dim := Module.finrank ℝ B.Y
public def atHit (i : ℕ) := (B.x i,B.y i)
public def ranges := B.free ×ˢ 𝓝 B.b
theorem hits : Tendsto B.atHit atTop B.ranges := B.hx.prodMk B.hy
public abbrev sub (σ : ℕ → ℕ) (h : StrictMono σ) : Box :=
  { B with x := B.x ∘ σ, y := B.y ∘ σ, hx := B.hx.comp h.tendsto_atTop, hy := B.hy.comp h.tendsto_atTop }
/-- The forbidden event for a scalar equation on this chart. -/
public def Isolated (F : B.Scalar) : Prop := ∀ᶠ i in atTop, B.atHit i ∈ isolatedZeros F
public def Identical (F : B.Scalar) : Prop := ∀ᶠ i in atTop, F =ᶠ[𝓝 (B.atHit i)] 0
public def SameZeros (F G : B.Scalar) : Prop :=
  ∀ᶠ i in atTop, ∀ᶠ q in 𝓝 (B.atHit i), F q = 0 ↔ G q = 0
variable {B} {F G : B.Scalar}
end Box
/-- Independent ordinary directional jet. -/
public def axial {E : Type} [AddCommGroup E] [Module ℝ E] (f : E → ℝ) (k : ℕ) (v b : E) :=
  iteratedDeriv k (fun z : ℝ => f (b + z • v)) 0
namespace Box
variable (B : Box)
/-- Joint convergence to the jets of an analytic ordinary germ. -/
public structure Limits (F : B.Scalar) (g : B.Y → ℝ) : Prop where
  analytic : ∀ᶠ q in B.ranges, AnalyticAt ℝ F q
  ordinary : AnalyticAt ℝ g B.b
  jets : ∀ k v, Tendsto (fun q => axial (fun y => F (q.1,y)) k v q.2) B.ranges
    (𝓝 (axial g k v B.b))
variable {B} {F : B.Scalar} {g : B.Y → ℝ}
end Box
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Box
section -- module Hilbert16.Elimination.Detection
noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Elimination.Box
variable (B : Box)
public def Small (F : B.Scalar) : Prop :=
  ∀ᶠ y in 𝓝 B.b, Tendsto F (B.free ×ˢ 𝓝 y) (𝓝 0)
public def Away (F : B.Scalar) : Prop :=
  ∃ᶠ y in 𝓝 B.b, ∃ c : ℝ, 0 < c ∧ ∀ᶠ q in B.free ×ˢ 𝓝 y, c ≤ |F q|
/-- An actual leading term on ordinary boxes. The factor can
have either sign, and it can depend on the ordinary inputs. -/
public structure Leading (F : B.Scalar) where
  monomial : B.Scalar
  normalized : B.Scalar
  coeff : B.Y → ℝ
  analytic : AnalyticAt ℝ coeff B.b
  nonzero : ¬ coeff =ᶠ[𝓝 B.b] 0
  factors : ∀ᶠ q in B.ranges, F q = monomial q * normalized q
  limit : ∀ᶠ y in 𝓝 B.b, Tendsto normalized (B.free ×ˢ 𝓝 y) (𝓝 (coeff y))
  order : B.Small monomial ∨
    ∀ᶠ y in 𝓝 B.b, ∃ r : ℝ, 0 < r ∧ ∀ᶠ q in B.free ×ˢ 𝓝 y, r ≤ |monomial q|
variable {B} {F : B.Scalar}
/-- Pointwise convergence with the free inputs held at the hits.
This is weaker than the joint convergence defining Small. -/
public def VanishesAtTargets (B : Box) (F : B.Scalar) : Prop :=
  ∀ᶠ y in 𝓝 B.b, Tendsto (fun i => F (B.x i,y)) atTop (𝓝 0)
/-- This permits the formally zero alternative as a separate
estimate on ordinary boxes. -/
public def Resolved (B : Box) (F : B.Scalar) : Prop := B.Small F ∨ Nonempty (B.Leading F)
end Hilbert16.Elimination.Box
end
end -- module Hilbert16.Elimination.Detection
section -- module Hilbert16.Elimination.SmallDerivative
noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Elimination.Box
variable {B : Box} {F G : B.Scalar}
public def Along (F G : B.Scalar) (v : B.Y) : Prop :=
  ∀ᶠ q in B.ranges, HasDerivAt (fun t : ℝ => F (q.1,q.2 + t • v)) (G q) 0
end Hilbert16.Elimination.Box
end
end -- module Hilbert16.Elimination.SmallDerivative
section -- module Hilbert16.Elimination.Ordinary
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination
variable {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → ℝ} {b : E}
namespace Box
variable {B : Box} {F : B.Scalar} {g : B.Y → ℝ}
public def residual (F : B.Scalar) (g : B.Y → ℝ) (k : ℕ) (v : B.Y) (q : B.X × B.Y) :=
  axial (fun y => F (q.1,y)) k v q.2 - axial g k v q.2
end Box
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Ordinary
section -- module Hilbert16.Elimination.Axis
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Box
public structure Axis (B : Box) where
  E : Type
  [group : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  e : (E × ℝ) ≃L[ℝ] B.Y
  origin : B.Y
public instance {B : Box} (A : Axis B) : NormedAddCommGroup A.E := A.group
public instance {B : Box} (A : Axis B) : NormedSpace ℝ A.E := A.space
public instance {B : Box} (A : Axis B) : FiniteDimensional ℝ A.E := A.finite
namespace Axis
variable {B : Box} (A : B.Axis) {F : B.Scalar} {g : B.Y → ℝ}
public def read (s : A.E × ℝ) := A.origin + A.e s
public def coords (y : B.Y) := A.e.symm (y-A.origin)
@[simp] theorem read_coords (y : B.Y) : A.read (A.coords y) = y := by
  simp [read,coords]
public def y (i : ℕ) := (A.coords (B.y i)).1
public def z (i : ℕ) := (A.coords (B.y i)).2
public def b := (A.coords B.b).1
public def t := (A.coords B.b).2
theorem lim : Tendsto (A.coords ∘ B.y) atTop (𝓝 (A.coords B.b)) :=
  (A.e.symm.continuous.tendsto _).comp (B.hy.sub_const _)
public abbrev rest : Box where
  X := B.X
  Y := A.E
  free := B.free
  x := B.x
  y := A.y
  b := A.b
  hx := B.hx
  hy := (continuous_fst.tendsto _).comp A.lim
theorem z_limit : Tendsto A.z atTop (𝓝 A.t) := (continuous_snd.tendsto _).comp A.lim
public def put (w : (B.X × A.E) × ℝ) := (w.1.1,A.read (w.1.2,w.2))
public def field (F : B.Scalar) := F ∘ A.put
public def profile (g : B.Y → ℝ) (z : ℝ) := g (A.read (A.b,z))
theorem analytic (w) : AnalyticAt ℝ A.put w := by
  have h₁ : AnalyticAt ℝ (fun w : (B.X × A.E) × ℝ => w.1.1) w := analyticAt_fst.comp analyticAt_fst
  have h₂ : AnalyticAt ℝ (fun w : (B.X × A.E) × ℝ => w.1.2) w := analyticAt_snd.comp analyticAt_fst
  exact h₁.prod (analyticAt_const.add ((A.e.analyticAt _).comp (h₂.prod analyticAt_snd)))
theorem injective : Injective A.put := by
  rintro ⟨⟨x,y⟩,z⟩ ⟨⟨x',y'⟩,z'⟩ he
  have h₁ : x = x' := congrArg Prod.fst he
  have h₂ : A.origin + A.e (y,z) = A.origin + A.e (y',z') := congrArg Prod.snd he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (A.e.injective (add_left_cancel h₂))
  rw [h₁]
end Axis
end Hilbert16.Elimination.Box
end
end -- module Hilbert16.Elimination.Axis
section -- module Hilbert16.Elimination.Directional
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Box
variable {B : Box} {F : B.Scalar} {g : B.Y → ℝ} {A : B.Axis} {m : ℕ}
public def Axis.Order (A : B.Axis) (g : B.Y → ℝ) (m : ℕ) : Prop :=
  analyticOrderAt (A.profile g) A.t = m
namespace Axis
public abbrev Contacts (A : B.Axis) (F : B.Scalar) (m : ℕ) := Contact A.rest.ranges (A.field F) A.t m
end Axis
end Hilbert16.Elimination.Box
end
end -- module Hilbert16.Elimination.Directional
section -- module Hilbert16.Elimination.Alternatives
noncomputable section
open Filter Set Function Topology
namespace Hilbert16.Elimination.Box.Axis
variable {B : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ}
public def w (A : B.Axis) (F : B.Scalar) (m i : ℕ) : ℝ :=
  vertical (A.field F) (m-1) (A.rest.atHit i,A.z i)
public def restrict (C : A.Contacts F m) : A.rest.Scalar := A.field F ∘ C.chart.centre
public def Transverse (C : A.Contacts F m) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ i in atTop,
    A.w F m i ≠ 0 ∧ κ * |A.w F m i|^(2*m.factorial) ≤ C.H (A.rest.atHit i)
theorem w_limit (C : A.Contacts F m) : Tendsto (A.w F m) atTop (𝓝 0) :=
  (C.low (m-1) (by have := C.order; omega)).comp (A.rest.hits.prodMk A.z_limit)
end Hilbert16.Elimination.Box.Axis
end
end -- module Hilbert16.Elimination.Alternatives
section -- module Hilbert16.Elimination.Floor
noncomputable section
open Filter Set Topology Function
namespace Hilbert16.Elimination
variable {ι : Type*} {l : Filter ι} {E : Type*} [NormedAddCommGroup E]
public structure Floor (l : Filter ι) where
  r : ι → ℝ
  pos : ∀ᶠ i in l, 0 < r i
  zero : Tendsto r l (𝓝 0)
namespace Floor
variable (D : Floor l) {f : ι → E}
public def Visible (f : ι → E) : Prop :=
  ∃ n : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, c * D.r i ^ n ≤ ‖f i‖
public def Negligible (f : ι → E) : Prop :=
  ∀ n : ℕ, ∀ᶠ i in l, ‖f i‖ ≤ D.r i ^ n
public def Moderate (f : ι → E) : Prop :=
  ∃ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, ‖f i‖ * D.r i ^ n ≤ C
variable {D}
public def pull {κ : Type*} {k : Filter κ} (D : Floor l) {s : κ → ι} (hs : Tendsto s k l) : Floor k :=
  ⟨D.r ∘ s,hs.eventually D.pos,D.zero.comp hs⟩
theorem classify (D : Floor (atTop : Filter ℕ)) (f : ℕ → E) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ),
      (D.pull hφ.tendsto_atTop).Visible (f ∘ φ) ∨ (D.pull hφ.tendsto_atTop).Negligible (f ∘ φ) := by
  by_cases h : D.Negligible f
  · exact ⟨id,strictMono_id,Or.inr h⟩
  unfold Negligible at h
  obtain ⟨n,hn⟩ := not_forall.mp h
  obtain ⟨φ,hφ,h⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  refine ⟨φ,hφ,Or.inl ⟨n,1,one_pos,Eventually.of_forall fun i => ?_⟩⟩
  rw [one_mul]
  exact (lt_of_not_ge (h i)).le
end Floor
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Floor
section -- module Hilbert16.Elimination.Lift
noncomputable section
open Filter Set Function Topology
namespace Hilbert16.Elimination.Box
variable {X Y : Type} [TopologicalSpace X] [Zero Y]
/-- The solution germ at each hit is preserved. The fibre over the
one hit must be locally unique among solutions. -/
public structure Lift (D : Box) (G : D.Scalar) (F : X → Y) (x : ℕ → X) where
  σ : ℕ → ℕ
  inc : StrictMono σ
  proj : D.X × D.Y → X
  hit : ∀ᶠ i in atTop, proj (D.atHit i) = x (σ i)
  cont : ∀ᶠ i in atTop, ContinuousAt proj (D.atHit i)
  germ : ∀ᶠ i in atTop, ∀ᶠ q in 𝓝 (D.atHit i),
    (G q = 0 ↔ F (proj q) = 0) ∧ (G q = 0 → proj q = proj (D.atHit i) → q = D.atHit i)
namespace Axis
variable {B D : Box} {F : B.Scalar} {G : D.Scalar} {g : D.Y → ℝ}
  {A : B.Axis} {E : D.Axis} {m : ℕ} {C : A.Contacts F m}
public def Transverse.floor (h : Transverse C) : Floor (atTop : Filter ℕ) where
  r := fun i => |A.w F m i|
  pos := by
    obtain ⟨κ,_,h⟩ := h
    exact h.mono fun i hi => abs_pos.mpr hi.1
  zero := by simpa only [abs_zero] using (w_limit C).abs
/-- Compare a returned field with the product rescaling from the
centre. The reference width is independent of the trial variable. -/
public structure Comparison (C : A.Contacts F m) (E : D.Axis) (G : D.Scalar) (g : D.Y → ℝ) where
  param : ℕ → B.X × A.E
  width : ℕ → ℝ
  lower : ℝ
  upper : ℝ
  positive : 0 < lower
  large : Tendsto param atTop A.rest.ranges
  small : Tendsto width atTop (𝓝 0)
  mass : ∀ᶠ i in atTop, lower ≤ C.H (param i) / width i ^ (2*m.factorial) ∧
    C.H (param i) / width i ^ (2*m.factorial) ≤ upper
  limit : ∀ᶠ v in 𝓝 E.t,
    Tendsto (fun i => E.field G (E.rest.atHit i,v)) atTop (𝓝 (E.profile g v))
  error : ∀ᶠ v in 𝓝 E.t,
    Tendsto (fun i => E.field G (E.rest.atHit i,v) - C.divided (param i) (width i) v) atTop (𝓝 0)
end Axis
end Hilbert16.Elimination.Box
end
end -- module Hilbert16.Elimination.Lift
section -- module Hilbert16.Elimination.Descent
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination
open Box
/-- After taking a subsequence, the scalar is locally identical
to zero or has a leading normalization with a nonzero germ. -/
public def Normalizes (N : (D : Box) → D.Scalar → Prop) (B : Box) (F : B.Scalar) : Prop :=
  ∃ (σ : ℕ → ℕ) (hs : StrictMono σ),
    let D := B.sub σ hs
    D.Identical F ∨ ∃ (G : D.Scalar) (g : D.Y → ℝ),
      N D G ∧ D.SameZeros F G ∧ D.Limits G g ∧ ¬ g =ᶠ[𝓝 D.b] 0
/-- A single calibrated rescaling. Auxiliary graphs are solved
before the ordinary dimension is counted. -/
public def Rescales (N : (D : Box) → D.Scalar → Prop) {B : Box} {F : B.Scalar}
    {A : B.Axis} {m : ℕ} (C : A.Contacts F m) : Prop :=
  ∃ (D : Box) (E : D.Axis) (G : D.Scalar) (g : D.Y → ℝ), D.dim ≤ B.dim ∧ N D G ∧
    Nonempty (D.Lift G F B.atHit) ∧ D.Limits G g ∧ Nonempty (Axis.Comparison C E G g)
/-- Sufficient closure conditions for the *exact* mode. Establishing
the last implication from the visible and negligible modes and the
re-expansion and calibration results is a separate problem. -/
public structure Calculus where
  eligible : (D : Box) → D.Scalar → Prop
  normalized : (D : Box) → D.Scalar → Prop
  first : ∀ B F, eligible B F → Normalizes normalized B F
  operations : ∀ B F, normalized B F → ∀ (g : B.Y → ℝ) (A : B.Axis) (m : ℕ),
    B.Limits F g → A.Order g m → 2 ≤ m → Nonempty (A.Contacts F m) →
    ∃ C : A.Contacts F m,
      (∀ (σ : ℕ → ℕ) (hs : StrictMono σ), (∀ i, A.w F m (σ i) = 0) →
        eligible (A.rest.sub σ hs) (Axis.restrict C)) ∧
      (Axis.Transverse C → Rescales normalized C)
namespace Calculus
variable (K : Calculus)
end Calculus
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Descent
section -- module Hilbert16.Flags.Promotion
open Filter Asymptotics Set Function
open scoped Topology Classical
noncomputable section
namespace Hilbert16.Flags
variable {α : Type*} {l k : Filter α} {x d t : α → ℝ}
namespace Frame
variable {f g : Frame α}
theorem Valid.coords_card [l.NeBot] (hf : f.Valid l) :
    f.coords.card = f.free.card + f.ordinary.card := by
  refine Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun z hz ho => ?_)
  obtain ⟨c,hc⟩ := hf.ordinary z ho
  exact not_tendsto_nhds_of_tendsto_atTop (hf.grows_free hz) c hc
/-- Data of an extension. The forward substitution
principle retains the actual logarithmic operations on the nodes. -/
public structure Extends (f g : Frame α) (x : α → ℝ) : Prop where
  free : f.free ⊆ g.free
  ordinary : f.ordinary ⊆ g.ordinary
  dependent : f.dependent ⊆ g.dependent
  scales : f.scales ⊆ g.scales
  count : g.coords.card ≤ f.coords.card+1
  equation : x ∈ Submodule.span ℝ (↑g.nodes : Set (α → ℝ))
  forward : ∀ P : Submodule ℝ (α → ℝ), (∀ y ∈ f.nodes, y ∈ P) → x ∈ P →
    (∀ y ∈ g.dependent, y ∈ P → log y ∈ P) → ∀ y ∈ g.nodes, y ∈ P
public structure EscapeEquation (g : Frame α) (l : Filter α) (x : α → ℝ) where
  coeff : (α → ℝ) → ℝ
  background : α → ℝ
  pivot : ↥g.scales
  positive : 0 < coeff pivot.val
  leading : ∀ y ∈ g.scales, coeff y ≠ 0 → y ≠ pivot.val → y =o[l] pivot.val
  affine : background ∈ Submodule.span ℝ (↑g.ordinary : Set (α → ℝ))
  converges : ∃ c, Tendsto background l (𝓝 c)
  identity : x = (∑ y ∈ g.scales, coeff y • y) + background
  remainder : (x - coeff pivot.val • pivot.val) =o[l] pivot.val
end Frame
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Promotion
section -- module Hilbert16.Elimination.Flag
noncomputable section
open Function Filter Set Topology
open scoped Classical
namespace Hilbert16.Elimination
open Flags
variable {ι : Type} [Fintype ι] {a : ℕ → ι → ℝ} {f g : Frame (ι → ℝ)}
  {l : Filter (ι → ℝ)} {n : ℕ}
public abbrev Free (g : Frame (ι → ℝ)) := ↥g.free → ℝ
public abbrev Ordinary (g : Frame (ι → ℝ)) := ↥g.ordinary → ℝ
public def split (g : Frame (ι → ℝ)) : g.Space →L[ℝ] Free g × Ordinary g :=
  (ContinuousLinearMap.pi fun i : ↥g.free =>
    ContinuousLinearMap.proj (⟨i.val,Finset.mem_union_left _ i.2⟩ : g.coords)).prod
  (ContinuousLinearMap.pi fun i : ↥g.ordinary =>
    ContinuousLinearMap.proj (⟨i.val,Finset.mem_union_right _ i.2⟩ : g.coords))
omit [Fintype ι] in
theorem split_bijective [l.NeBot] (h : g.Valid l) : Bijective (split g) := by
  have hi : Injective (split g) := by
    intro x y he
    funext i
    rcases Finset.mem_union.mp i.2 with h | h
    · exact congrFun (congrArg Prod.fst he) ⟨i.1,h⟩
    · exact congrFun (congrArg Prod.snd he) ⟨i.1,h⟩
  have hd : Module.finrank ℝ g.Space = Module.finrank ℝ (Free g × Ordinary g) := by
    simpa [Frame.Space,Free,Ordinary,Module.finrank_prod] using h.coords_card
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := (split g).toLinearMap)).mp hi⟩
public def separate [l.NeBot] (h : g.Valid l) : g.Space ≃L[ℝ] Free g × Ordinary g :=
  (LinearEquiv.ofBijective (split g).toLinearMap (split_bijective h)).toContinuousLinearEquiv
public structure Flagged (a : ℕ → ι → ℝ) where
  σ : ℕ → ℕ
  inc : StrictMono σ
  first : Frame (ι → ℝ)
  frame : Frame (ι → ℝ)
  initial : first.Initial
  reached : Frame.Reaches (map (a ∘ σ) atTop) first frame
  n : ℕ
  layout : Layout frame (map (a ∘ σ) atTop) n
  logged : first.scales ⊆ frame.dependent
namespace Flagged
variable (C : Flagged a)
public def coords (v : ι → ℝ) := split C.frame (C.frame.chart v)
theorem nonempty : Nonempty ↥C.frame.free :=
  ⟨⟨C.layout.scale 0,Finset.mem_sdiff.mpr ⟨(C.layout.index 0).2,C.layout.zero_free⟩⟩⟩
theorem converges : ∃ b, Tendsto (fun i => (C.coords (a (C.σ i))).2) atTop (𝓝 b) := by
  have h (j : ↥C.frame.ordinary) := C.layout.valid.ordinary j.1 j.2
  choose b hb using h
  exact ⟨b,tendsto_pi_nhds.mpr fun j => (hb j).comp tendsto_map⟩
public abbrev box : Box :=
  letI := C.nonempty
  let x := fun i => (C.coords (a (C.σ i))).1
  { X := Free C.frame, Y := Ordinary C.frame, free := map x atTop,
    x := x, y := fun i => (C.coords (a (C.σ i))).2, b := C.converges.choose,
    hx := tendsto_map, hy := C.converges.choose_spec }
end Flagged
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Flag
section -- module Hilbert16.Elimination.Initial
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination
variable {ι : Type} [Fintype ι] {a : ℕ → ι → ℝ}
namespace Flagged
variable (C : Flagged a)
public def back : C.box.X × C.box.Y → ι → ℝ :=
  (C.reached.exists_inverse C.initial).choose ∘ (separate C.layout.valid).symm
theorem analytic_back (v) : AnalyticAt ℝ C.back v :=
  ((C.reached.exists_inverse C.initial).choose_spec.1 _).comp ((separate C.layout.valid).symm.analyticAt _)
theorem back_coords {x} (hx : x ∈ C.frame.domain) : C.back (C.coords x) = x := by
  change (C.reached.exists_inverse C.initial).choose
    ((separate C.layout.valid).symm (separate C.layout.valid (C.frame.chart x))) = x
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact (C.reached.exists_inverse C.initial).choose_spec.2 x hx
theorem openImage : IsOpen (C.coords '' C.frame.domain) := by
  let E := separate C.layout.valid
  have he := E.toHomeomorph.isOpenMap _ (C.reached.diffeomorphism C.initial).2.2.1
  rw [← image_comp] at he
  exact he
theorem back_inj : InjOn C.back (C.coords '' C.frame.domain) := by
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ he
  rw [C.back_coords hp,C.back_coords hq] at he
  rw [he]
theorem hit (i : ℕ) : C.box.atHit i = C.coords (a (C.σ i)) := rfl
theorem domain : ∀ᶠ i in atTop, a (C.σ i) ∈ C.frame.domain := C.layout.valid.domain_mem
/-- The scalar can contain nonvanishing factors and cleared
denominators. Equivalence of its zero set is a local condition. -/
public def lift {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Zero W]
    (e : (ι → ℝ) ≃L[ℝ] V) (K : V → W) (G : C.box.Scalar)
    (he : ∀ᶠ i in atTop, ∀ᶠ v in 𝓝 (C.box.atHit i), G v = 0 ↔ K (e (C.back v)) = 0) :
    C.box.Lift G K (e ∘ a) where
  σ := C.σ
  inc := C.inc
  proj := e ∘ C.back
  hit := C.domain.mono fun i hi => by
    simp only [comp_apply,C.hit,C.back_coords hi]
  cont := Eventually.of_forall fun _ => e.continuous.continuousAt.comp (C.analytic_back _).continuousAt
  germ := by
    filter_upwards [C.domain,he] with i hi he
    have hv : C.box.atHit i ∈ C.coords '' C.frame.domain := ⟨_,hi,rfl⟩
    filter_upwards [he,C.openImage.eventually_mem hv] with v he hv'
    exact ⟨he,fun _ h => C.back_inj hv' hv (e.injective h)⟩
end Flagged
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Initial
section -- module Hilbert16.Elimination.Global
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Elimination.Flagged
open Flags
variable {ι : Type} [Fintype ι] {a : ℕ → ι → ℝ} (C : Flagged a)
def extendible : Submodule ℝ ((ι → ℝ) → ℝ) where
  carrier := {x | ∃ F : C.box.Scalar, (∀ q, AnalyticAt ℝ F q) ∧
    ∀ v ∈ C.frame.domain, F (C.coords v) = x v}
  zero_mem' := ⟨0,fun _ => analyticAt_const,fun _ _ => rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,he⟩ ⟨g,hg,hh⟩
    exact ⟨f+g,fun _ => (hf _).add (hg _),fun v hv => congrArg₂ (·+·) (he v hv) (hh v hv)⟩
  smul_mem' := by
    rintro t _ ⟨f,hf,he⟩
    exact ⟨t • f,fun _ => (hf _).const_smul,fun v hv => congrArg (t • ·) (he v hv)⟩
theorem ext_log {x} (hx : x ∈ C.frame.dependent) : log x ∈ C.extendible := by
  have h₁ : 1 ∈ C.extendible := ⟨1,fun _ => analyticAt_const,fun _ _ => rfl⟩
  have hg := C.layout.valid
  have h : Submodule.span ℝ (↑C.frame.nodes : Set ((ι → ℝ) → ℝ)) ≤ C.extendible := by
    refine hg.back_substitute _ h₁ ?_ ?_
    · intro z hz
      let E := separate C.layout.valid
      let P : C.frame.Space →L[ℝ] ℝ := ContinuousLinearMap.proj (⟨z,hz⟩ : C.frame.coords)
      let L := P.comp E.symm.toContinuousLinearMap
      refine ⟨L,L.analyticAt,fun v _ => ?_⟩
      change P (E.symm (E (C.frame.chart v))) = z v
      rw [E.symm_apply_apply]
      rfl
    · rintro z hz ⟨F,hF,he⟩
      exact ⟨Real.exp ∘ F,fun _ => (hF _).rexp,fun v hv =>
        (congrArg Real.exp (he v hv)).trans (Real.exp_log (hv _ hz))⟩
  refine Submodule.span_le.mpr ?_ (hg.triangular _ hx)
  rintro z ((⟨hz,_⟩ | hz) | rfl)
  · exact h (Submodule.subset_span (Finset.mem_union_left _ hz))
  · exact h (Submodule.subset_span (Finset.mem_union_right _ hz))
  · exact h₁
theorem extend {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : C.box.X × C.box.Y → E} (hf : ∀ q, AnalyticAt ℝ f q)
    (hg : ∀ q, AnalyticAt ℝ g q) (he : ∀ v ∈ C.frame.domain, f (C.coords v) = g (C.coords v)) :
    f = g := by
  obtain ⟨i,hi⟩ := C.domain.exists
  have h : f =ᶠ[𝓝 (C.box.atHit i)] g := by
    filter_upwards [C.openImage.eventually_mem (show C.box.atHit i ∈ _ from ⟨_,hi,rfl⟩)] with q hq
    obtain ⟨v,hv,rfl⟩ := hq
    exact he v hv
  have hf' : AnalyticOnNhd ℝ f univ := fun q _ => hf q
  exact funext fun q => hf'.eqOn_of_preconnected_of_eventuallyEq (fun z _ => hg z)
    isPreconnected_univ (mem_univ _) h (mem_univ q)
theorem back_mem (q : C.box.X × C.box.Y) : C.back q ∈ C.frame.domain := by
  suffices h : ∀ g, Frame.Reaches (map (a ∘ C.σ) atTop) C.first g → g.dependent ⊆ C.frame.dependent →
      ∀ q, C.back q ∈ g.domain from h _ C.reached (Finset.Subset.refl _) q
  intro g hr
  induction hr with
  | refl _ => simp [Frame.domain,C.initial.dep]
  | @step k g x r hk hi _ ih =>
    intro hm
    rw [hi.dependent,Finset.insert_subset_iff] at hm
    have hp := ih hm.2
    obtain ⟨F,hF,he⟩ := C.ext_log hm.1
    have hx : x ∈ k.nodes := Finset.mem_union_left _ (Finset.mem_sdiff.mp hi.source).1
    have h : x ∘ C.back = Real.exp ∘ F := C.extend
      (fun q => (hk.nodes_analytic C.initial (hp q) x hx).comp (C.analytic_back q))
      (fun q => (hF q).rexp) (by
        intro v hv
        simp only [comp_apply,C.back_coords hv,he v hv]
        exact (Real.exp_log (hv _ hm.1)).symm)
    intro q z hz
    rw [hi.dependent,Finset.mem_insert] at hz
    rcases hz with rfl | hz
    · exact (Real.exp_pos (F q)).trans_eq (congrFun h q).symm
    exact hp q _ hz
@[simp] theorem coords_back (q : C.box.X × C.box.Y) : C.coords (C.back q) = q := by
  have he : C.coords ∘ C.back = id := C.extend
    (fun q => ((split C.frame).analyticAt _).comp
      ((C.reached.chart_analytic C.initial _ (C.back_mem q)).comp (C.analytic_back q)))
    (fun _ => analyticAt_id) (fun v hv => by simp only [comp_apply,C.back_coords hv,id_eq])
  exact congrFun he q
end Hilbert16.Elimination.Flagged
end
end -- module Hilbert16.Elimination.Global
section -- module Hilbert16.Flags.Stability
open Filter Asymptotics Function
open scoped Topology
noncomputable section
namespace Hilbert16.Flags.Layout
variable {α β : Type*} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  {g : Filter β} {a : β → α} {i : Fin (n+1)}
/-- Re-evaluation through the triangular relations at the anchor.
The source filter may include arbitrary choices in a bounded box. -/
public def perturb (ha : Tendsto a g l) (b : Fin (n+1) → β → ℝ)
    (hb : ∀ i, L.dep i → b i =O[g] (fun _ => (1:ℝ))) : L.Ray g where
  anchor := a
  far := .inl ha
  height _ := 0
  backstep := 0
  lower := by simp
  test x i _ := b i x
  real _ _ _ := rfl
  bounded := hb
theorem perturb_free [l.NeBot] (ha : Tendsto a g l) (b : Fin (n+1) → β → ℝ)
    (hb : ∀ i, L.dep i → b i =O[g] (fun _ => (1:ℝ))) (hi : ¬ L.dep i) :
    (L.perturb ha b hb).Z i =ᶠ[g] L.scale i ∘ a := by
  filter_upwards [ha.eventually L.eventually_ready,ha.eventually ((L.grows i).eventually_gt_atTop 0)]
    with x hr hx
  let A := fun i (_ : ℂ) => (L.background i (a x) : ℂ)
  have he := L.path_anchor (b := A) hr (fun _ _ => rfl) i
  have hh := (L.free_path_independent (a x) (fun i _ => (b i x:ℂ)) A 0 hi).trans he
  change Real.exp (L.path (a x) (fun i _ => (b i x:ℂ)) i (0:ℝ)).re = _
  rw [Complex.ofReal_zero,hh,Complex.ofReal_re]
  exact Real.exp_log hx
variable {L} [l.NeBot] (R : L.Ray g)
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Stability
section -- module Hilbert16.Elimination.Targets
noncomputable section
open Function Set Filter Asymptotics Topology
open scoped Classical
namespace Hilbert16.Elimination.Flagged
open Flags
variable {ι : Type} [Fintype ι] {a : ℕ → ι → ℝ} (C : Flagged a)
  {j : Fin (C.n+1)} {f : (ι → ℝ) → ℝ}
theorem affine (h : f ∈ Submodule.span ℝ (insert 1 (↑C.frame.ordinary : Set ((ι → ℝ) → ℝ)))) :
    ∃ L : C.box.Y →L[ℝ] ℝ, ∃ b : ℝ, ∀ q, f (C.back q) = L q.2 + b := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact ⟨0,1,fun _ => by simp⟩
    let i : ↥C.frame.ordinary := ⟨x,hx⟩
    refine ⟨ContinuousLinearMap.proj i,0,fun q => ?_⟩
    rw [add_zero]
    exact congrFun (congrArg Prod.snd (C.coords_back q)) i
  | zero => exact ⟨0,0,fun _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨L,b,hL⟩ := hx
    obtain ⟨M,c,hM⟩ := hy
    exact ⟨L+M,b+c,fun q => by simp only [Pi.add_apply,hL,hM,add_apply]; ring⟩
  | smul c x _ hx =>
    obtain ⟨L,b,hL⟩ := hx
    exact ⟨c • L,c*b,fun q => by simp only [Pi.smul_apply,hL,smul_apply,smul_eq_mul,mul_add]⟩
public def scales (j : Fin (C.n+1)) : C.box.Scalar := C.layout.scale j ∘ C.back
theorem scales_free (h : ¬ C.layout.dep j) (q : C.box.X × C.box.Y) :
    C.scales j q = q.1 ⟨C.layout.scale j,Finset.mem_sdiff.mpr ⟨(C.layout.index j).2,h⟩⟩ :=
  congrFun (congrArg Prod.fst (C.coords_back q)) ⟨_,Finset.mem_sdiff.mpr ⟨(C.layout.index j).2,h⟩⟩
theorem scales_dep (h : C.layout.dep j) (q : C.box.X × C.box.Y) :
    C.scales j q = Real.exp ((∑ k, C.layout.coeff j k * C.scales k q) + C.layout.background j (C.back q)) := by
  have he := congrFun (C.layout.relation h) (C.back q)
  simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he
  exact (Real.exp_log (C.back_mem q _ h)).symm.trans (congrArg Real.exp he)
public def input : ℕ × C.box.Y → C.box.X × C.box.Y := Prod.map C.box.x id
theorem input_filter (y : C.box.Y) : C.box.free ×ˢ 𝓝 y = map C.input (atTop ×ˢ 𝓝 y) :=
  prod_map_left _ _ _
public def bg (i : Fin (C.n+1)) := C.layout.background i ∘ C.back ∘ C.input
theorem bg_bounded (y : C.box.Y) (i : Fin (C.n+1)) (h : C.layout.dep i) :
    C.bg i =O[atTop ×ˢ 𝓝 y] fun _ => (1:ℝ) := by
  have hh : C.layout.background i ∈ Submodule.span ℝ (insert 1 (↑C.frame.ordinary : Set _)) := by
    rw [Layout.background,dif_pos h]
    exact (C.layout.eqn _ h).affine
  obtain ⟨A,b,hA⟩ := C.affine hh
  have he : C.bg i = fun p => A p.2 + b := funext fun p => hA _
  rw [he]
  exact isBigO_const_of_tendsto (((A.continuous.tendsto y).comp tendsto_snd).add_const b) one_ne_zero
public def ray (y : C.box.Y) : C.layout.Ray ((atTop : Filter ℕ) ×ˢ 𝓝 y) :=
  C.layout.perturb (tendsto_map.comp tendsto_fst) C.bg (C.bg_bounded y)
theorem ray_scales (y : C.box.Y) (j : Fin (C.n+1)) :
    (C.ray y).Z j =ᶠ[atTop ×ˢ 𝓝 y] C.scales j ∘ C.input := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases hj : C.layout.dep j
    · have he : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 y, ∀ k, k < j →
          (C.ray y).Z k p = C.scales k (C.input p) := by
        refine eventually_all.mpr fun k => ?_
        by_cases hk : k < j
        · exact (ih k hk).mono fun _ h _ => h
        exact Eventually.of_forall fun _ h => (hk h).elim
      filter_upwards [he] with p hp
      have hf := congrFun ((C.ray y).eq_dep hj) p
      simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hf
      change Real.exp ((C.ray y).F j p) = C.scales j (C.input p)
      rw [hf,C.scales_dep hj]
      congr 2
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : C.layout.coeff j k = 0
      · simp [hk]
      rw [hp k ((C.layout.coeff_le_child hk).trans_lt (C.layout.child_lt hj))]
    have he := C.layout.perturb_free (tendsto_map.comp tendsto_fst) C.bg (C.bg_bounded y) hj
    filter_upwards [he] with p hp
    change (C.ray y).Z j p = C.scales j (C.input p)
    rw [C.scales_free hj]
    exact hp
theorem scales_grow (y : C.box.Y) (j : Fin (C.n+1)) :
    Tendsto (C.scales j) (C.box.free ×ˢ 𝓝 y) atTop := by
  rw [C.input_filter,tendsto_map'_iff]
  exact ((C.ray y).Z_grows j).congr' (C.ray_scales y j)
theorem scales_ordered (y : C.box.Y) {i : Fin (C.n+1)} (h : i < j) :
    C.scales i =o[C.box.free ×ˢ 𝓝 y] C.scales j := by
  have he := ((C.ray y).Z_separated h).congr' (C.ray_scales y i) (C.ray_scales y j)
  rw [C.input_filter]
  exact IsLittleO.of_bound fun _ hc => he.bound hc
end Hilbert16.Elimination.Flagged
end
end -- module Hilbert16.Elimination.Targets
section -- module Hilbert16.Flags.Exponent
noncomputable section
open Set
open scoped Pointwise
namespace Hilbert16.Flags
public def LeftFinite (s : Set ℝ) : Prop := ∀ M : ℝ, (s ∩ Iic M).Finite
namespace LeftFinite
variable {s t : Set ℝ}
theorem mono (ht : LeftFinite t) (h : s ⊆ t) : LeftFinite s :=
  fun M => (ht M).subset (inter_subset_inter_left _ h)
theorem of_finite (h : s.Finite) : LeftFinite s :=
  fun _ => h.subset inter_subset_left
theorem union (hs : LeftFinite s) (ht : LeftFinite t) : LeftFinite (s ∪ t) := by
  intro M
  rw [union_inter_distrib_right]
  exact (hs M).union (ht M)
theorem isWF (hs : LeftFinite s) : s.IsWF := by
  rw [isWF_iff_no_descending_seq]
  intro f hf hm
  exact isWF_iff_no_descending_seq.mp (hs (f 0)).isWF f hf
    (fun n => ⟨hm n, hf.antitone (Nat.zero_le n)⟩)
theorem bddBelow (hs : LeftFinite s) : BddBelow s := by
  rcases s.eq_empty_or_nonempty with rfl | hn
  · exact bddBelow_empty
  · exact ⟨hs.isWF.min hn, fun _ hx => hs.isWF.min_le hn hx⟩
theorem add (hs : LeftFinite s) (ht : LeftFinite t) : LeftFinite (s + t) := by
  obtain ⟨a, ha⟩ := hs.bddBelow
  obtain ⟨b, hb⟩ := ht.bddBelow
  intro M
  refine ((hs (M - b)).add (ht (M - a))).subset ?_
  rintro _ ⟨⟨x, hx, y, hy, rfl⟩, h⟩
  change x + y ≤ M at h
  exact ⟨x, ⟨hx, le_sub_iff_add_le.mpr ((add_le_add_right (hb hy) x).trans h)⟩,
    y, ⟨hy, by change y ≤ M - a; linarith [ha hx]⟩, rfl⟩
theorem gap (hs : LeftFinite s) : ∃ δ > 0, ∀ x ∈ s, 0 < x → δ ≤ x := by
  rcases (s ∩ Ioi 0).eq_empty_or_nonempty with he | hn
  · refine ⟨1, one_pos, fun x hx hp => ?_⟩
    have : x ∈ s ∩ Ioi 0 := ⟨hx,hp⟩
    rw [he] at this
    exact this.elim
  · have H := hs.isWF.mono (inter_subset_left : s ∩ Ioi 0 ⊆ s)
    exact ⟨H.min hn, (H.min_mem hn).2, fun _ hx hp => H.min_le hn ⟨hx,hp⟩⟩
end LeftFinite
public abbrev Exponent (n : ℕ) := Lex (Fin n → ℝ)
namespace Exponent
variable {n : ℕ}
public def cons (a : ℝ) (x : Exponent n) : Exponent (n + 1) := toLex (Fin.cons a (ofLex x))
public def head (x : Exponent (n + 1)) : ℝ := ofLex x 0
public def tail (x : Exponent (n + 1)) : Exponent n := toLex (Fin.tail (ofLex x))
@[simp] theorem head_cons (a : ℝ) (x : Exponent n) : head (cons a x) = a := rfl
@[simp] theorem tail_cons (a : ℝ) (x : Exponent n) : tail (cons a x) = x := by
  simp [cons, tail]
@[simp] theorem cons_head_tail (x : Exponent (n + 1)) : cons (head x) (tail x) = x :=
  congrArg toLex (Fin.cons_self_tail (ofLex x))
theorem cons_lt_cons {a b : ℝ} {x y : Exponent n} :
    cons a x < cons b y ↔ a < b ∨ a = b ∧ x < y :=
  Fin.pi_lex_lt_cons_cons (α := fun _ => ℝ) (· < ·)
theorem lt_iff {x y : Exponent (n + 1)} :
    x < y ↔ head x < head y ∨ head x = head y ∧ tail x < tail y := by
  simpa using cons_lt_cons (a := head x) (b := head y) (x := tail x) (y := tail y)
@[simp] theorem head_zero : head (0 : Exponent (n + 1)) = 0 := rfl
@[simp] theorem tail_zero : tail (0 : Exponent (n + 1)) = 0 := rfl
@[simp] theorem head_add (x y : Exponent (n + 1)) : head (x+y) = head x + head y := rfl
@[simp] theorem tail_add (x y : Exponent (n + 1)) : tail (x+y) = tail x + tail y := rfl
@[simp] theorem cons_zero : cons 0 (0 : Exponent n) = 0 := cons_head_tail 0
public def fiber (s : Set (Exponent (n+1))) (a : ℝ) : Set (Exponent n) := cons a ⁻¹' s
theorem mem_fiber {s : Set (Exponent (n+1))} {x : Exponent (n+1)} (hx : x ∈ s) :
    tail x ∈ fiber s (head x) := by simpa [fiber] using hx
end Exponent
open Exponent
/-- Leaf supports with left-finite sets of children at every prefix. -/
public def TreeSupport : {n : ℕ} → Set (Exponent n) → Prop
  | 0, _ => True
  | _ + 1, s => LeftFinite (head '' s) ∧ ∀ a, TreeSupport (fiber s a)
namespace TreeSupport
variable {n : ℕ} {s t : Set (Exponent n)}
theorem mono (ht : TreeSupport t) (h : s ⊆ t) : TreeSupport s := by
  induction n with
  | zero => trivial
  | succ n ih =>
    exact ⟨ht.1.mono (image_mono h), fun a => ih (ht.2 a) (preimage_mono h)⟩
theorem of_finite (h : s.Finite) : TreeSupport s := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨LeftFinite.of_finite (h.image head), fun a => ih ?_⟩
    exact (h.image tail).subset fun x hx => ⟨cons a x, hx, tail_cons a x⟩
theorem union (hs : TreeSupport s) (ht : TreeSupport t) : TreeSupport (s ∪ t) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    exact ⟨by rw [image_union]; exact hs.1.union ht.1,
      fun a => ih (hs.2 a) (ht.2 a)⟩
theorem biUnion {ι : Type*} {I : Set ι} (hi : I.Finite) {f : ι → Set (Exponent n)}
    (hf : ∀ i ∈ I, TreeSupport (f i)) : TreeSupport (⋃ i ∈ I, f i) := by
  induction I, hi using Set.Finite.induction_on with
  | empty => simpa using of_finite (finite_empty : (∅ : Set (Exponent n)).Finite)
  | @insert a I ha hI ih =>
    rw [biUnion_insert]
    exact (hf a (mem_insert _ _)).union (ih fun i hi => hf i (mem_insert_of_mem _ hi))
theorem exists_least (hs : TreeSupport s) (hn : s.Nonempty) : ∃ x, IsLeast s x := by
  induction n with
  | zero =>
    obtain ⟨x,hx⟩ := hn
    exact ⟨x,hx,fun y _ => (Subsingleton.elim x y).le⟩
  | succ n ih =>
    have H := hs.1.isWF
    let a := H.min (hn.image head)
    obtain ⟨x,hx,he⟩ := H.min_mem (hn.image head)
    change head x = a at he
    have hx' : tail x ∈ fiber s a := he ▸ mem_fiber hx
    obtain ⟨y,hy,hmin⟩ := ih (hs.2 a) ⟨tail x,hx'⟩
    refine ⟨cons a y,hy,fun z hz => le_of_not_gt ?_⟩
    intro hh
    have h := Exponent.lt_iff.mp hh
    rw [head_cons, tail_cons] at h
    rcases h with hh | ⟨he,hh⟩
    · exact hh.not_ge (H.min_le _ (mem_image_of_mem _ hz))
    · exact hh.not_ge (hmin (he ▸ mem_fiber hz))
theorem isWF (hs : TreeSupport s) : s.IsWF := by
  refine (isWF_iff_no_descending_seq (s := s)).mpr ?_
  intro f hf hm
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := (hs.mono (range_subset_iff.mpr hm)).exists_least (range_nonempty f)
  exact (hf (Nat.lt_succ_self i)).not_ge (hi (mem_range_self _))
theorem isPWO (hs : TreeSupport s) : s.IsPWO := hs.isWF.isPWO
end TreeSupport
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Exponent
section -- module Hilbert16.Elimination.Weights
noncomputable section
open Function Filter Set Asymptotics Topology
namespace Hilbert16.Elimination
open Flags
public structure Scales (B : Box) (n : ℕ) where
  Z : Fin n → B.Scalar
  grows : ∀ y i, Tendsto (Z i) (B.free ×ˢ 𝓝 y) atTop
  separated : ∀ y i j, i < j → Z j =o[B.free ×ˢ 𝓝 y] Z i
  /-- Previously represented scalar fields entering this chart. -/
  seeds : Set B.Scalar := ∅
/-- Exponents list the fastest scale first. -/
public def Flagged.weights {ι : Type} [Fintype ι] {a : ℕ → ι → ℝ} (C : Flagged a) :
    Scales C.box (C.n+1) where
  Z := fun i => C.scales i.rev
  grows := fun y i => C.scales_grow y i.rev
  separated := fun y _ _ h => C.scales_ordered y (Fin.rev_lt_rev.mpr h)
namespace Scales
variable {B : Box} {n : ℕ} (D : Scales B n) {a : Exponent n}
public def charge (a : Exponent n) : B.Scalar := ∑ i, ofLex a i • D.Z i
public def monomial (a : Exponent n) : B.Scalar := fun q => Real.exp (-D.charge a q)
theorem pos (a) (q) : 0 < D.monomial a q := Real.exp_pos _
@[simp] theorem charge_zero : D.charge 0 = 0 := by
  change (∑ i, (0:ℝ) • D.Z i) = 0
  simp
theorem charge_neg (a) : D.charge (-a) = -D.charge a := by
  unfold charge
  change (∑ i, -(ofLex a i) • D.Z i) = _
  simp
theorem charge_add (a b) : D.charge (a+b) = D.charge a + D.charge b := by
  unfold charge
  change (∑ i, (ofLex a i + ofLex b i) • D.Z i) = _
  simp only [add_smul,Finset.sum_add_distrib]
@[simp] theorem one : D.monomial 0 = 1 := by ext q; simp [monomial]
theorem add (a b) : D.monomial (a+b) = D.monomial a * D.monomial b := by
  ext q; simp only [monomial,charge_add,Pi.add_apply,Pi.mul_apply,neg_add,Real.exp_add]
theorem charge_grows (h : 0 < a) (y : B.Y) : Tendsto (D.charge a) (B.free ×ˢ 𝓝 y) atTop := by
  obtain ⟨i,hi,hp⟩ := h
  change 0 < ofLex a i at hp
  have hs (j : Fin n) (hj : j ≠ i) (hn : ofLex a j ≠ 0) : D.Z j =o[B.free ×ˢ 𝓝 y] D.Z i := by
    rcases lt_or_gt_of_ne hj with he | he
    · exact (hn (hi j he).symm).elim
    exact D.separated y i j he
  apply grows_of_remainder (D.grows y i) hp
  simpa only [charge,add_zero] using dominant_sum (b := 0) (isLittleO_zero _ _) hs
theorem small (h : 0 < a) (y : B.Y) : Tendsto (D.monomial a) (B.free ×ˢ 𝓝 y) (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (D.charge_grows h y))
theorem large (h : a < 0) (y : B.Y) : Tendsto (D.monomial a) (B.free ×ˢ 𝓝 y) atTop := by
  have hh := D.charge_grows (neg_pos.mpr h) y
  rw [D.charge_neg] at hh
  exact Real.tendsto_exp_atTop.comp hh
public def normalize (a : Exponent n) (F : B.Scalar) : B.Scalar := F / D.monomial a
public def leading (a : Exponent n) (F : B.Scalar) (g : B.Y → ℝ) (hg : AnalyticAt ℝ g B.b)
    (hn : ¬ g =ᶠ[𝓝 B.b] 0)
    (ht : ∀ᶠ y in 𝓝 B.b, Tendsto (D.normalize a F) (B.free ×ˢ 𝓝 y) (𝓝 (g y))) :
    B.Leading F where
  monomial := D.monomial a
  normalized := D.normalize a F
  coeff := g
  analytic := hg
  nonzero := hn
  factors := Eventually.of_forall fun q => (mul_div_cancel₀ (F q) (D.pos a q).ne').symm
  limit := ht
  order := by
    rcases lt_trichotomy a 0 with h | rfl | h
    · right
      exact Eventually.of_forall fun y => ⟨1,one_pos,
        ((D.large h y).eventually_ge_atTop 1).mono fun q hq => hq.trans (le_abs_self _)⟩
    · right
      exact Eventually.of_forall fun y => ⟨1,one_pos,Eventually.of_forall fun q => by simp⟩
    exact Or.inl (Eventually.of_forall (D.small h))
end Scales
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Weights
section -- module Hilbert16.Elimination.ExpLayout
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace Hilbert16.Elimination
open Flags
namespace Scales
variable {B : Box} {n : ℕ} (D : Scales B n)
public def Exponential := ∀ i, ExpExpr (fun _ => (0:ℝ)) (D.Z i)
end Scales
namespace Flagged
variable {ι : Type} [Fintype ι] {a : ℕ → ι → ℝ} (C : Flagged a)
end Flagged
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.ExpLayout
section -- module Hilbert16.Elimination.Leading
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination
open Flags Box
public def Box.Converges (B : Box) (F : B.Scalar) (g : B.Y → ℝ) : Prop :=
  ∀ᶠ y in 𝓝 B.b, Tendsto F (B.free ×ˢ 𝓝 y) (𝓝 (g y))
public def Box.BoundedValues (B : Box) (F : B.Scalar) : Prop :=
  ∀ᶠ y in 𝓝 B.b, ∃ M : ℝ, ∀ᶠ i in atTop, ‖F (B.x i,y)‖ ≤ M
namespace Box
variable {B : Box} {F : B.Scalar} {g : B.Y → ℝ}
theorem Converges.targets (h : B.Converges F g) :
    ∀ᶠ y in 𝓝 B.b, Tendsto (fun i => F (B.x i,y)) atTop (𝓝 (g y)) :=
  h.mono fun _ hv => hv.comp (B.hx.prodMk tendsto_const_nhds)
theorem Converges.line (h : B.Converges F g) (A : B.Axis) :
    ∀ᶠ v in 𝓝 A.t, Tendsto (fun i => A.field F (A.rest.atHit i,v)) atTop (𝓝 (A.profile g v)) := by
  have hc : Continuous A.read := continuous_const.add A.e.continuous
  have hh : Tendsto (fun t => A.read (A.b,t)) (𝓝 A.t) (𝓝 B.b) := by
    rw [← A.read_coords B.b]
    exact (hc.tendsto _).comp (tendsto_const_nhds.prodMk_nhds tendsto_id)
  filter_upwards [hh.eventually h] with v hv
  have he : Tendsto (fun i => A.read (A.y i,v)) atTop (𝓝 (A.read (A.b,v))) :=
    (hc.tendsto _).comp (A.rest.hy.prodMk_nhds tendsto_const_nhds)
  exact hv.comp (B.hx.prodMk he)
end Box
namespace Scales
variable {B : Box} {n : ℕ} {D : Scales B n} {F : B.Scalar}
@[simp] theorem normalize_zero : D.normalize 0 F = F := by simp [normalize]
public structure First (D : Scales B n) (F : B.Scalar) where
  order : Exponent n
  coeff : B.Y → ℝ
  analytic : AnalyticAt ℝ coeff B.b
  nonzero : ¬ coeff =ᶠ[𝓝 B.b] 0
  limit : B.Converges (D.normalize order F) coeff
theorem First.nonneg (H : D.First F) (h : B.BoundedValues F) : 0 ≤ H.order := by
  by_contra! hn
  apply H.nonzero
  filter_upwards [h,H.limit.targets] with y hy ht
  have ha := (D.large hn y).comp (B.hx.prodMk tendsto_const_nhds)
  have hv := (tendsto_inv_atTop_zero.comp ha).zero_mul_isBoundedUnder_le hy
  have he : Tendsto (fun i => D.normalize H.order F (B.x i,y)) atTop (𝓝 0) := by
    simpa only [normalize,Pi.div_apply,div_eq_inv_mul,comp_apply] using hv
  exact tendsto_nhds_unique ht he
/-- Either the real function is small on the box or it has a
leading pair with common ordinary coefficient. -/
public def Asymptotic (D : Scales B n) (F : B.Scalar) : Prop := B.Small F ∨ Nonempty (D.First F)
end Scales
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Leading
section -- module Hilbert16.Flags.Increments
noncomputable section
open Set
open scoped Pointwise
namespace Hilbert16.Flags
open Exponent
namespace TreeSupport
variable {n : ℕ} {s t : Set (Exponent n)}
theorem cons_image (hs : TreeSupport s) (a : ℝ) : TreeSupport (cons a '' s) := by
  refine ⟨(LeftFinite.of_finite (finite_singleton a)).mono ?_, fun b => hs.mono ?_⟩
  · rintro _ ⟨_,⟨x,_,rfl⟩,rfl⟩
    simp
  · rintro x ⟨y,hy,he⟩
    have h : y = x := by simpa using congrArg tail he
    exact h ▸ hy
theorem add (hs : TreeSupport s) (ht : TreeSupport t) : TreeSupport (s + t) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨(hs.1.add ht.1).mono ?_, fun a => ?_⟩
    · rintro _ ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩
      exact ⟨head x,mem_image_of_mem _ hx,head y,mem_image_of_mem _ hy,rfl⟩
    · let I := Finset.antidiagonal hs.1.isWF.isPWO ht.1.isWF.isPWO a
      have H : TreeSupport (⋃ p ∈ (I : Set (ℝ × ℝ)), fiber s p.1 + fiber t p.2) :=
        biUnion I.finite_toSet fun p _ => ih (hs.2 p.1) (ht.2 p.2)
      apply H.mono
      rintro x ⟨y,hy,z,hz,he⟩
      change y+z = cons a x at he
      have hp : (head y,head z) ∈ I := Finset.mem_antidiagonal.mpr
        ⟨mem_image_of_mem _ hy,mem_image_of_mem _ hz,congrArg head he⟩
      exact mem_iUnion₂.mpr ⟨(head y,head z),hp,tail y,mem_fiber hy,
        tail z,mem_fiber hz,by simpa using congrArg tail he⟩
theorem peel {u : Set (Exponent (n+1))} {δ : ℝ}
    (h : ∀ x ∈ u, head x = 0 ∨ δ ≤ head x) {z : Exponent (n+1)}
    (hz : z ∈ AddSubmonoid.closure u) :
    (head z = 0 ∧ tail z ∈ AddSubmonoid.closure (fiber u 0)) ∨
      ∃ x ∈ u, ∃ y ∈ AddSubmonoid.closure u, δ ≤ head x ∧ z = x+y := by
  induction hz using AddSubmonoid.closure_induction_left with
  | zero => exact .inl ⟨rfl,AddSubmonoid.zero_mem _⟩
  | add_left x hx y hy ih =>
    rcases h x hx with hx0 | hd
    · rcases ih with ⟨hy0,ht⟩ | ⟨v,hv,w,hw,hv',rfl⟩
      · have hxt : tail x ∈ fiber u 0 := hx0 ▸ mem_fiber hx
        exact .inl ⟨by simp [hx0,hy0],
          AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure hxt) ht⟩
      · exact .inr ⟨v,hv,x+w,AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure hx) hw,
          hv',add_left_comm _ _ _⟩
    · exact .inr ⟨x,hx,y,hy,hd,rfl⟩
theorem closure (hs : TreeSupport s) (hp : ∀ x ∈ s, 0 ≤ x) :
    TreeSupport (AddSubmonoid.closure s : Set (Exponent n)) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    have hm (x) (hx : x ∈ s) : 0 ≤ head x := by
      by_contra! h
      exact (hp x hx).not_gt (Exponent.lt_iff.mpr (.inl h))
    have ht (x) (hx : x ∈ fiber s 0) : 0 ≤ x := by
      by_contra! h
      have hh : cons 0 x < cons 0 0 := cons_lt_cons.mpr (.inr ⟨rfl,h⟩)
      rw [cons_zero] at hh
      exact (hp _ hx).not_gt hh
    let C := AddSubmonoid.closure s
    let Z := cons 0 '' (AddSubmonoid.closure (fiber s 0) : Set (Exponent n))
    have hZ : TreeSupport Z := (ih (hs.2 0) ht).cons_image 0
    obtain ⟨δ,hδ,hd⟩ := hs.1.gap
    have hsplit (x) (hx : x ∈ s) : head x = 0 ∨ δ ≤ head x := by
      rcases (hm x hx).eq_or_lt with he | hlt
      · exact .inl he.symm
      · exact .inr (hd _ (mem_image_of_mem _ hx) hlt)
    have hnn (x) (hx : x ∈ C) : 0 ≤ head x := by
      induction hx using AddSubmonoid.closure_induction_left with
      | zero => exact le_rfl
      | add_left a ha b _ hb => exact add_nonneg (hm a ha) hb
    let Q (k : ℕ) := {x ∈ (C : Set (Exponent (n+1))) | head x < k*δ}
    have hQ (k : ℕ) : TreeSupport (Q k) := by
      induction k with
      | zero =>
        apply hZ.mono
        rintro x ⟨hx,hb⟩
        simp only [Nat.cast_zero,zero_mul] at hb
        exact ((hnn x hx).not_gt hb).elim
      | succ k hk =>
        apply (hZ.union (hs.add hk)).mono
        rintro x ⟨hx,hb⟩
        rcases peel hsplit hx with ⟨hx0,hxt⟩ | ⟨v,hv,w,hw,hv',rfl⟩
        · exact .inl ⟨tail x,hxt,by rw [← hx0,cons_head_tail]⟩
        · refine .inr ⟨v,hv,w,⟨hw,?_⟩,rfl⟩
          simp only [head_add,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at hb
          linarith
    have big (M : ℝ) : ∃ k : ℕ, M < k*δ := by
      obtain ⟨k,hk⟩ := exists_nat_gt (M / δ)
      exact ⟨k,(div_lt_iff₀ hδ).mp hk⟩
    refine ⟨fun M => ?_,fun a => ?_⟩
    · obtain ⟨k,hk⟩ := big M
      refine ((hQ k).1 M).subset ?_
      rintro _ ⟨⟨x,hx,rfl⟩,hx'⟩
      exact ⟨⟨x,⟨hx,lt_of_le_of_lt hx' hk⟩,rfl⟩,hx'⟩
    · obtain ⟨k,hk⟩ := big a
      exact ((hQ k).2 a).mono (fun x hx => ⟨hx,hk⟩)
end TreeSupport
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Increments
section -- module Hilbert16.Flags.Series
noncomputable section
open Set
namespace Hilbert16.Flags
open Exponent
public def seriesRing (n : ℕ) (R : Type*) [CommRing R] : Subring (HahnSeries (Exponent n) R) where
  carrier := {x | TreeSupport x.support}
  zero_mem' := by
    change TreeSupport (0 : HahnSeries (Exponent n) R).support
    rw [HahnSeries.support_zero]
    exact TreeSupport.of_finite finite_empty
  one_mem' := by
    change TreeSupport (1 : HahnSeries (Exponent n) R).support
    rw [← HahnSeries.single_zero_one]
    exact (TreeSupport.of_finite (finite_singleton 0)).mono HahnSeries.support_single_subset
  add_mem' {x y} hx hy := (TreeSupport.union hx hy).mono (HahnSeries.support_add_subset x y)
  neg_mem' {x} hx := TreeSupport.mono hx (HahnSeries.support_neg_subset x)
  mul_mem' {x y} hx hy := (TreeSupport.add hx hy).mono HahnSeries.support_mul_subset
public abbrev Series (n : ℕ) (R : Type*) [CommRing R] := ↥(seriesRing n R)
namespace Series
variable {n : ℕ} {R : Type*} [CommRing R]
public def coeff (x : Series n R) : Exponent n → R := x.val.coeff
public def support (x : Series n R) : Set (Exponent n) := Function.support x.coeff
theorem tree (x : Series n R) : TreeSupport x.support := x.property
public def ofCoeff (f : Exponent n → R) (hf : TreeSupport (Function.support f)) : Series n R :=
  ⟨⟨f, hf.isPWO⟩, hf⟩
@[simp] theorem coeff_ofCoeff (f : Exponent n → R) (hf) : (ofCoeff f hf).coeff = f := rfl
theorem ext {x y : Series n R} (h : ∀ a, x.coeff a = y.coeff a) : x = y :=
  Subtype.ext (HahnSeries.coeff_injective (funext h))
@[simp] theorem coeff_zero (a : Exponent n) : (0 : Series n R).coeff a = 0 := rfl
@[simp] theorem coeff_add (x y : Series n R) (a : Exponent n) :
    (x+y).coeff a = x.coeff a + y.coeff a := rfl
@[simp] theorem coeff_neg (x : Series n R) (a : Exponent n) : (-x).coeff a = -x.coeff a := rfl
@[simp] theorem coeff_sub (x y : Series n R) (a : Exponent n) :
    (x-y).coeff a = x.coeff a - y.coeff a := by simp [sub_eq_add_neg]
public def pairs (x y : Series n R) (a : Exponent n) : Finset (Exponent n × Exponent n) :=
  Finset.antidiagonal x.tree.isPWO y.tree.isPWO a
public def single (a : Exponent n) (r : R) : Series n R :=
  ⟨HahnSeries.single a r,
    (TreeSupport.of_finite (finite_singleton a)).mono HahnSeries.support_single_subset⟩
@[simp] theorem coeff_single (a b : Exponent n) (r : R) :
    (single a r).coeff b = if b = a then r else 0 := by
  change (HahnSeries.single a r).coeff b = _
  rw [HahnSeries.coeff_single]
  split <;> simp_all
@[simp] theorem single_zero_one : single (0 : Exponent n) (1 : R) = 1 :=
  Subtype.ext HahnSeries.single_zero_one
theorem single_mul_single (a b : Exponent n) (r s : R) :
    single a r * single b s = single (a+b) (r*s) :=
  Subtype.ext HahnSeries.single_mul_single
theorem coeff_single_mul (a b : Exponent n) (r : R) (x : Series n R) :
    (single a r * x).coeff b = r * x.coeff (b-a) := HahnSeries.coeff_single_mul
/-- Division by the flag monomial at ν. The sign of ν is unrestricted. -/
public def shift (ν : Exponent n) (x : Series n R) : Series n R := single (-ν) 1 * x
public def Nonnegative (x : Series n R) : Prop := ∀ a, a < 0 → x.coeff a = 0
public def Positive (x : Series n R) : Prop := ∀ a, a ≤ 0 → x.coeff a = 0
theorem exists_leading {x : Series n R} (hx : x ≠ 0) :
    ∃ a, x.coeff a ≠ 0 ∧ ∀ b, b < a → x.coeff b = 0 := by
  have hn : x.support.Nonempty := by
    by_contra! he
    apply hx
    apply ext
    intro b
    by_contra h
    have : b ∈ x.support := h
    rw [he] at this
    exact this
  obtain ⟨a,ha,hm⟩ := x.tree.exists_least hn
  exact ⟨a,ha,fun b hb => Classical.byContradiction fun hh => hb.not_ge (hm hh)⟩
public def child (x : Series (n+1) R) (a : ℝ) : Series n R :=
  ofCoeff (fun b => x.coeff (cons a b)) (x.tree.2 a)
public def children (x : Series (n+1) R) : Set ℝ := head '' x.support
theorem leftFinite (x : Series (n+1) R) : LeftFinite x.children := x.tree.1
@[simp] theorem coeff_child (x : Series (n+1) R) (a : ℝ) (b : Exponent n) :
    (x.child a).coeff b = x.coeff (cons a b) := rfl
theorem mem_children {x : Series (n+1) R} {a : ℝ} :
    a ∈ x.children ↔ x.child a ≠ 0 := by
  constructor
  · rintro ⟨u,hu,rfl⟩ he
    apply hu
    simpa using congrArg (fun y : Series n R => y.coeff (tail u)) he
  · intro h
    obtain ⟨b,hb,_⟩ := exists_leading h
    exact ⟨cons a b,hb,rfl⟩
end Series
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Series
section -- module Hilbert16.Flags.Convolution
noncomputable section
open Set
namespace Hilbert16.Flags.Series
open Exponent
variable {n : ℕ} {R : Type*} [CommRing R]
public def childPairs (x y : Series (n+1) R) (a : ℝ) : Finset (ℝ × ℝ) :=
  Finset.antidiagonal x.leftFinite.isWF.isPWO y.leftFinite.isWF.isPWO a
public def assemble (f : ℝ → Series n R) (hf : LeftFinite (Function.support f)) : Series (n+1) R :=
  ofCoeff (fun e => (f (head e)).coeff (tail e)) (by
    refine ⟨hf.mono ?_,fun a => (f a).tree.mono ?_⟩
    · rintro _ ⟨x,hx,rfl⟩ he
      apply hx
      simp [he]
    · intro b hb
      simpa [fiber, support] using hb)
theorem leftFinite_child (x : Series (n+1) R) : LeftFinite (Function.support x.child) :=
  x.leftFinite.mono fun _ hx => mem_children.mpr hx
end Hilbert16.Flags.Series
end
end -- module Hilbert16.Flags.Convolution
section -- module Hilbert16.Flags.FormalTaylor
noncomputable section
open Set
namespace Hilbert16.Flags.Series
open HahnSeries.SummableFamily
variable {n : ℕ} {R : Type*} [CommRing R] {x : Series n R}
theorem Positive.pos (h : x.Positive) {a : Exponent n} (ha : a ∈ x.support) : 0 < a :=
  lt_of_not_ge fun he => ha (h a he)
end Hilbert16.Flags.Series
end
end -- module Hilbert16.Flags.FormalTaylor
section -- module Hilbert16.Flags.Inverse
noncomputable section
namespace Hilbert16.Flags.Series
variable {n : ℕ} {R : Type*} [CommRing R]
public def normalize (ν : Exponent n) (U : (Series n R)ˣ) (F : Series n R) : Series n R :=
  (↑U⁻¹ : Series n R) * shift ν F
end Hilbert16.Flags.Series
end
end -- module Hilbert16.Flags.Inverse
section -- module Hilbert16.Flags.Spectrum
noncomputable section
open Set
namespace Hilbert16.Flags
public structure Spectrum (n : ℕ) where
  M : AddSubmonoid (Exponent n)
  tree : TreeSupport (M : Set (Exponent n))
  nonneg : ∀ {a}, a ∈ M → 0 ≤ a
namespace Spectrum
variable {n : ℕ} {I R : Type*} [CommRing R]
public def generate (s : Set (Exponent n)) (hs : TreeSupport s) (hp : ∀ x ∈ s, 0 ≤ x) :
    Spectrum n where
  M := AddSubmonoid.closure s
  tree := hs.closure hp
  nonneg {a} h := by
    induction h using AddSubmonoid.closure_induction_left with
    | zero => exact le_rfl
    | add_left b hb c _ hc => exact add_nonneg (hp b hb) hc
variable (S : Spectrum n)
public def On (x : Series n R) : Prop := x.support ⊆ S.M
public def Increment (x : Series n R) : Prop := S.On x ∧ x.Positive
public def splits (a : Exponent n) : Finset (Exponent n × Exponent n) :=
  Finset.antidiagonal S.tree.isPWO S.tree.isPWO a
theorem mem_splits {a : Exponent n} {p : Exponent n × Exponent n} :
    p ∈ S.splits a ↔ p.1 ∈ S.M ∧ p.2 ∈ S.M ∧ p.1 + p.2 = a :=
  Finset.mem_antidiagonal
/-- A word that can contribute to a coefficient at the requested exponent. -/
public def permits (S : Spectrum n) : List I → Exponent n → Prop
  | [], a => a ∈ S.M
  | _ :: w, a => ∃ p ∈ S.splits a, 0 < p.1 ∧ S.permits w p.2
theorem mem_of_permits {a : Exponent n} {w : List I} (h : S.permits w a) : a ∈ S.M := by
  cases w with
  | nil => exact h
  | cons i w =>
    obtain ⟨p,hp,_⟩ := h
    obtain ⟨h₁,h₂,rfl⟩ := S.mem_splits.mp hp
    exact S.M.add_mem h₁ h₂
theorem finite_words [Finite I] (a : Exponent n) : {w : List I | S.permits w a}.Finite := by
  by_cases ha : a ∈ S.M
  swap
  · exact finite_empty.subset fun _ hw => (ha (S.mem_of_permits hw)).elim
  refine S.tree.isWF.induction (P := fun b => {w : List I | S.permits w b}.Finite) ha ?_
  intro b hb ih
  let D := {p ∈ (S.splits b : Set (Exponent n × Exponent n)) | 0 < p.1}
  have hD : D.Finite := (S.splits b).finite_toSet.subset inter_subset_left
  have H : (⋃ p ∈ D, (fun q : I × List I => q.1 :: q.2) ''
      (univ ×ˢ {w | S.permits w p.2})).Finite := by
    refine hD.biUnion (fun p hp => ?_)
    obtain ⟨_,hq,he⟩ := S.mem_splits.mp hp.1
    have hlt : p.2 < b := by rw [← he]; exact lt_add_of_pos_left _ hp.2
    exact (finite_univ.prod (ih p.2 hq hlt)).image _
  apply ((finite_singleton []).union H).subset
  intro w hw
  cases w with
  | nil => exact .inl rfl
  | cons i w =>
    obtain ⟨p,hp,hpos,hw⟩ := hw
    exact .inr (mem_iUnion₂.mpr ⟨p,⟨hp,hpos⟩,(i,w),⟨mem_univ _,hw⟩,rfl⟩)
public def words (S : Spectrum n) (I : Type*) [Finite I] (a : Exponent n) : Finset (List I) :=
  (S.finite_words a).toFinset
end Spectrum
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Spectrum
section -- module Hilbert16.Flags.Generated
noncomputable section
open Set Filter Function Topology
open scoped Pointwise
namespace Hilbert16.Flags.Generated
variable {I P : Type*} [Finite I] [Finite P] {n : ℕ}
public structure Generators (n : ℕ) (P I : Type*) where
  shift : P → Exponent n
  step : I → Exponent n
  pos : ∀ i, 0 < step i
namespace Generators
variable (A : Generators n P I)
public def advance (w : List I) : Exponent n := (w.map A.step).sum
public def index (u : P × List I) := A.shift u.1 + A.advance u.2
public def spectrum : Spectrum n :=
  Spectrum.generate (range A.step) (TreeSupport.of_finite (finite_range _))
    (by rintro _ ⟨i,rfl⟩; exact (A.pos i).le)
omit [Finite P] in
theorem permits (w : List I) : A.spectrum.permits w (A.advance w) := by
  induction w with
  | nil => exact A.spectrum.M.zero_mem
  | cons i w ih =>
    refine ⟨(A.step i,A.advance w),A.spectrum.mem_splits.mpr ⟨?_,
      A.spectrum.mem_of_permits ih,rfl⟩,A.pos i,ih⟩
    exact AddSubmonoid.subset_closure (mem_range_self i)
theorem tree : TreeSupport (range A.index) := by
  apply ((TreeSupport.of_finite (finite_range A.shift)).add A.spectrum.tree).mono
  rintro _ ⟨⟨j,w⟩,rfl⟩
  exact ⟨A.shift j,mem_range_self _,A.advance w,A.spectrum.mem_of_permits (A.permits w),rfl⟩
theorem finite_at (a : Exponent n) : {u | A.index u = a}.Finite := by
  have ht : (⋃ j, (fun w : List I => (j,w)) ''
      {w | A.spectrum.permits w (a - A.shift j)}).Finite :=
    finite_iUnion fun j => (A.spectrum.finite_words _).image _
  apply ht.subset
  rintro ⟨j,w⟩ h
  have he : A.advance w = a - A.shift j := eq_sub_of_add_eq' h
  exact mem_iUnion.mpr ⟨j,w,he ▸ A.permits w,rfl⟩
public def terms (a : Exponent n) : Finset (P × List I) := (A.finite_at a).toFinset
@[simp] theorem mem_terms {a : Exponent n} {u : P × List I} : u ∈ A.terms a ↔ A.index u = a :=
  Set.Finite.mem_toFinset _
variable {K α : Type*} [RCLike K] {l : Filter α} (χ : Multiplicative (Exponent n) →* (α → K))
end Generators
end Hilbert16.Flags.Generated
end
end -- module Hilbert16.Flags.Generated
section -- module Hilbert16.Flags.Germ
noncomputable section
open Filter Topology
namespace Hilbert16.Flags
variable (𝕜 K : Type*) {E : Type*} [NontriviallyNormedField 𝕜]
  [NormedField K] [NormedAlgebra 𝕜 K] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
public def analyticRing (a : E) : Subring (Germ (𝓝 a) K) where
  carrier := {g | ∃ f : E → K, AnalyticAt 𝕜 f a ∧ (f : Germ (𝓝 a) K) = g}
  zero_mem' := ⟨fun _ => 0,analyticAt_const,rfl⟩
  one_mem' := ⟨fun _ => 1,analyticAt_const,rfl⟩
  add_mem' := by rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩; exact ⟨f+g,hf.add hg,rfl⟩
  neg_mem' := by rintro _ ⟨f,hf,rfl⟩; exact ⟨-f,hf.neg,rfl⟩
  mul_mem' := by rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩; exact ⟨f*g,hf.mul hg,rfl⟩
public abbrev AnalyticGerm (a : E) := ↥(analyticRing 𝕜 K a)
namespace AnalyticGerm
variable {𝕜 K} {a : E} {f g : E → K}
public def of (f : E → K) (hf : AnalyticAt 𝕜 f a) : AnalyticGerm 𝕜 K a :=
  ⟨f,⟨f,hf,rfl⟩⟩
theorem of_eq (hf : AnalyticAt 𝕜 f a) (hg : AnalyticAt 𝕜 g a) :
    of f hf = of g hg ↔ f =ᶠ[𝓝 a] g := Subtype.ext_iff.trans Germ.coe_eq
theorem of_eq_zero (hf : AnalyticAt 𝕜 f a) : of f hf = 0 ↔ f =ᶠ[𝓝 a] 0 :=
  of_eq hf analyticAt_const
@[simp] theorem of_add (hf : AnalyticAt 𝕜 f a) (hg : AnalyticAt 𝕜 g a) :
    of (f+g) (hf.add hg) = of f hf + of g hg := rfl
@[simp] theorem of_mul (hf : AnalyticAt 𝕜 f a) (hg : AnalyticAt 𝕜 g a) :
    of (f*g) (hf.mul hg) = of f hf * of g hg := rfl
public def rep (x : AnalyticGerm 𝕜 K a) : E → K := x.property.choose
theorem analytic (x : AnalyticGerm 𝕜 K a) : AnalyticAt 𝕜 x.rep a := x.property.choose_spec.1
@[simp] theorem of_rep (x : AnalyticGerm 𝕜 K a) : of x.rep x.analytic = x :=
  Subtype.ext x.property.choose_spec.2
theorem rep_of (hf : AnalyticAt 𝕜 f a) : (of f hf).rep =ᶠ[𝓝 a] f :=
  (of_eq _ hf).mp (of_rep _)
public def constant (a : E) : K →+* AnalyticGerm 𝕜 K a where
  toFun c := of (fun _ => c) analyticAt_const
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
variable [CompleteSpace K]
theorem analytic_direction (hf : AnalyticAt 𝕜 f a) (v : E) :
    AnalyticAt 𝕜 (fun z => fderiv 𝕜 f z v) a :=
  ((ContinuousLinearMap.apply 𝕜 K v).analyticAt _).comp hf.fderiv
public def diff (v : E) (x : AnalyticGerm 𝕜 K a) : AnalyticGerm 𝕜 K a :=
  of (fun z => fderiv 𝕜 x.rep z v) (analytic_direction x.analytic v)
theorem diff_of (v : E) (hf : AnalyticAt 𝕜 f a) :
    diff v (of f hf) = of (fun z => fderiv 𝕜 f z v) (analytic_direction hf v) :=
  (of_eq _ _).mpr (((rep_of hf).fderiv (𝕜 := 𝕜)).mono fun _ hz =>
    congrArg (fun L : E →L[𝕜] K => L v) hz)
@[simp] theorem diff_constant (v : E) (c : K) :
    diff v (constant (𝕜 := 𝕜) a c) = 0 := by
  change diff v (of (fun _ => c) analyticAt_const) = 0
  rw [diff_of,of_eq_zero]
  exact Eventually.of_forall fun _ => by simp
@[simp] theorem diff_zero (v : E) : diff v (0 : AnalyticGerm 𝕜 K a) = 0 :=
  diff_constant v 0
theorem diff_add (v : E) (x y : AnalyticGerm 𝕜 K a) :
    diff v (x+y) = diff v x + diff v y := by
  rw [← of_rep x,← of_rep y,← of_add,diff_of,diff_of,diff_of,← of_add,of_eq]
  filter_upwards [x.analytic.eventually_analyticAt,y.analytic.eventually_analyticAt] with z h₁ h₂
  simp [fderiv_add h₁.differentiableAt h₂.differentiableAt]
public def direction (v : E) : AnalyticGerm 𝕜 K a →+ AnalyticGerm 𝕜 K a where
  toFun := diff v
  map_zero' := diff_zero v
  map_add' := diff_add v
end AnalyticGerm
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Germ
section -- module Hilbert16.Flags.Majorant
noncomputable section
open Set Function
open scoped NNReal ENNReal
namespace Hilbert16.Flags.Generated
variable {K E : Type*} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E]
public abbrev Tuple (I : Type*) := Σ k : ℕ, Fin k → I
variable {I : Type*} [Fintype I]
public def factor (I : Type*) [Fintype I] : ℝ := (Fintype.card I : ℝ) + 1
end Hilbert16.Flags.Generated
end
end -- module Hilbert16.Flags.Majorant
section -- module Hilbert16.Flags.WordSeries
noncomputable section
open Set Function Metric
open scoped NNReal ENNReal
namespace Hilbert16.Flags.Generated
variable {K E I : Type*} [RCLike K] [NormedAddCommGroup E] [NormedSpace K E]
  [Fintype I] [DecidableEq I]
public abbrev Space (E I K : Type*) := E × (I → K)
public def basisTerm (i : I) : Space E I K := (0,Pi.single i 1)
omit [NormedSpace K E] in
theorem norm_basis (i : I) : ‖(basisTerm i : Space E I K)‖ = 1 := by
  simp [basisTerm,Pi.norm_single]
variable (p : FormalMultilinearSeries K (Space E I K) K) (a : E)
public def loc (y : E) : Space E I K := (y-a,0)
public structure WordExpansion (a : E) (f : Space E I K → K) where
  radius : ℝ
  radius_pos : 0 < radius
  span : ℝ
  span_pos : 0 < span
  coeff : List I → E → K
  bound : List I → ℝ
  analytic : ∀ w, AnalyticOnNhd K (coeff w) (ball a radius)
  summable : Summable bound
  majorant : ∀ y ∈ ball a radius, ∀ w, ‖coeff w y‖ * span ^ w.length ≤ bound w
  sums : ∀ y ∈ ball a radius, ∀ z, ‖z‖ ≤ span →
    HasSum (fun w => coeff w y * (w.map z).prod) (f (y,z))
end Hilbert16.Flags.Generated
end
end -- module Hilbert16.Flags.WordSeries
section -- module Hilbert16.Flags.Grouped
noncomputable section
open Set Filter Function Metric Topology
namespace Hilbert16.Flags.Generated
variable {K E P I α : Type*} [RCLike K] [NormedAddCommGroup E] [NormedSpace K E]
  [Fintype P] [Fintype I] [DecidableEq I] {n : ℕ}
public structure Expansion (b : E) (F : P → Space E I K → K) where
  series : ∀ p, WordExpansion b (F p)
  radius : ℝ
  pos : 0 < radius
  ordinary : ∀ p, radius ≤ (series p).radius
  input : ∀ p, radius ≤ (series p).span
variable {b : E} {F : P → Space E I K → K}
namespace Generators
variable (A : Generators n P I) (χ : Multiplicative (Exponent n) →* (α → K))
public def inputs (t : α) : I → K := fun j => χ (.ofAdd (A.step j)) t
public def read (F : P → Space E I K → K) (y : E) (t : α) :=
  ∑ p, χ (.ofAdd (A.shift p)) t * F p (y,A.inputs χ t)
end Generators
namespace Expansion
variable (T : Expansion b F) (A : Generators n P I)
public def raw (u : P × List I) := (T.series u.1).coeff u.2
public def bound (u : P × List I) := (T.series u.1).bound u.2
public def coeff (a : Exponent n) := ∑ u ∈ A.terms a, T.raw u
omit [Fintype P] [DecidableEq I] in
theorem raw_analytic (u : P × List I) : AnalyticOnNhd K (T.raw u) (ball b T.radius) :=
  ((T.series _).analytic _).mono (ball_subset_ball (T.ordinary _))
omit [DecidableEq I] in
theorem analytic (a : Exponent n) : AnalyticOnNhd K (T.coeff A a) (ball b T.radius) :=
  fun y hy => Finset.analyticAt_sum _ (fun u _ => T.raw_analytic u y hy)
omit [DecidableEq I] in
theorem center (a : Exponent n) : AnalyticAt K (T.coeff A a) b :=
  T.analytic A a b (mem_ball_self T.pos)
public def array : Series n (AnalyticGerm K K b) :=
  Series.ofCoeff (fun a => AnalyticGerm.of (T.coeff A a) (T.center A a)) (A.tree.mono (by
    intro a ha
    by_contra h
    have he : A.terms a = ∅ := by
      ext u
      simpa using (show A.index u ≠ a from fun he => h ⟨u,he⟩)
    apply ha
    apply (AnalyticGerm.of_eq_zero _).mpr
    simp [coeff,he]))
variable (χ : Multiplicative (Exponent n) →* (α → K))
end Expansion
end Hilbert16.Flags.Generated
end
end -- module Hilbert16.Flags.Grouped
section -- module Hilbert16.Flags.Convergent
noncomputable section
open Set Filter Function Metric Topology
namespace Hilbert16.Flags.Generated.Expansion
variable {K E P I α : Type*} [RCLike K] [NormedAddCommGroup E] [NormedSpace K E]
  [Fintype P] [Fintype I] {n : ℕ} {b : E} {F : P → Space E I K → K}
  (T : Expansion b F) (A : Generators n P I)
  (χ : Multiplicative (Exponent n) →* (α → K))
variable [NormedSpace ℝ E]
variable {l : Filter α} {a : Exponent n} {ord : α → E} {y : E}
end Hilbert16.Flags.Generated.Expansion
end
end -- module Hilbert16.Flags.Convergent
section -- module Hilbert16.Flags.GeneratedLimit
noncomputable section
open Function Filter Set Metric Topology
namespace Hilbert16.Elimination.Scales
open Flags Flags.Generated
variable {B : Box} {n : ℕ} (D : Scales B n)
public def character : Multiplicative (Exponent n) →* B.Scalar where
  toFun a := D.monomial a.toAdd
  map_one' := D.one
  map_mul' _ _ := D.add _ _
variable {P I : Type*} [Fintype P] [Fintype I] (A : Generators n P I)
  (F : P → Space B.Y I ℝ → ℝ)
public def generated : B.Scalar := fun q => A.read D.character F q.2 q
variable {F} (T : Flags.Generated.Expansion B.b F)
end Hilbert16.Elimination.Scales
end
end -- module Hilbert16.Flags.GeneratedLimit
section -- module Hilbert16.Flags.Regular
noncomputable section
open Function Set Filter Metric Topology
namespace Hilbert16.Elimination
open Flags Flags.Generated
public def Box.nearby (B : Box) := B.ranges.bind 𝓝
namespace Scales
variable {B : Box} {n : ℕ} (D : Scales B n)
public def Regular (f : B.Scalar) : Prop :=
  ∃ (P I : Type) (_ : Fintype P) (_ : Fintype I)
    (A : Generators n P I) (F : P → Space B.Y I ℝ → ℝ),
    (∀ p, AnalyticAt ℝ (F p) (B.b,0)) ∧ D.generated A F =ᶠ[B.nearby] f
variable {P I : Type} [Fintype P] [Fintype I]
public def args (s : I → Exponent n) (q : B.X × B.Y) : Space B.Y I ℝ :=
  (q.2,fun i => D.monomial (s i) q)
public def restrict {J : Type} (e : I → J) (q : Space B.Y J ℝ) : Space B.Y I ℝ :=
  (q.1,q.2 ∘ e)
variable {D} {f g : B.Scalar}
end Scales
end Hilbert16.Elimination
end
end -- module Hilbert16.Flags.Regular
section -- module Hilbert16.Elimination.Convergent
noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Elimination
open Flags Flags.Generated
namespace Scales
variable {B : Box} {n : ℕ} (D : Scales B n)
  {P I : Type} [Fintype P] [Fintype I] (A : Generators n P I) (F : P → Space B.Y I ℝ → ℝ)
namespace Presentation
public abbrev E (B : Box) (I : Type) := (B.X × B.Y) × (I → ℝ)
public def args : E B I →L[ℝ] Space B.Y I ℝ :=
  ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    (ContinuousLinearMap.snd ℝ _ _)
public def main (q : E B I) := ∑ p, D.monomial (A.shift p) q.1 * F p (args q)
public def side (i : I) (q : E B I) := q.2 i - D.monomial (A.step i) q.1
end Presentation
open Presentation
end Scales
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Convergent
section -- module Hilbert16.Elimination.Calibrated
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Box.Axis
variable {B D : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ} {C : A.Contacts F m}
/-- Local conditions on the calibrated forward map. -/
public structure Calibrated (C : A.Contacts F m) (D : Box) where
  σ : ℕ → ℕ
  inc : StrictMono σ
  forward : D.X × D.Y → (B.X × A.E) × ℝ
  width : D.Scalar
  hit : ∀ᶠ i in atTop, forward (D.atHit i) = (A.rest.atHit (σ i),A.w F m (σ i))
  continuous : ∀ᶠ i in atTop, ContinuousAt forward (D.atHit i)
  unit : ∀ᶠ i in atTop, ∀ᶠ q in 𝓝 (D.atHit i), width q ≠ 0
  unique : ∀ᶠ i in atTop, ∀ᶠ q in 𝓝 (D.atHit i), forward q = forward (D.atHit i) → q = D.atHit i
namespace Calibrated
variable (R : Calibrated C D)
public def project := A.put ∘ C.chart.restore ∘ R.forward
public def field (q : D.X × D.Y) : ℝ := F (R.project q) / R.width q ^ m
theorem anchor : ∀ᶠ i in atTop, R.forward (D.atHit i) ∈ C.chart.U ∧
    R.project (D.atHit i) = B.atHit (R.σ i) := by
  have he := C.chart.anchor A.rest.hits A.z_limit (w_limit C)
  filter_upwards [R.inc.tendsto_atTop.eventually he,R.hit] with i hi he
  unfold project
  simp only [comp_apply,he]
  refine ⟨hi.1,?_⟩
  rw [w,hi.2]
  exact Prod.ext rfl (A.read_coords _)
public def lift : D.Lift R.field F B.atHit where
  σ := R.σ
  inc := R.inc
  proj := R.project
  hit := R.anchor.mono fun _ hi => hi.2
  cont := by
    filter_upwards [R.anchor,R.continuous] with i hi hc
    exact (A.analytic _).continuousAt.comp ((C.chart.analytic _ hi.1).continuousAt.comp hc)
  germ := by
    filter_upwards [R.anchor,R.continuous,R.unit,R.unique] with i hi hc hu he
    filter_upwards [hc.eventually (C.chart.box.openSet.eventually_mem hi.1),hu,he] with q hq hu he
    exact ⟨div_eq_zero_iff.trans (or_iff_left (pow_ne_zero _ hu)),fun _ h =>
      he (C.chart.injOn hq hi.1 (A.injective h))⟩
public def trial (E : D.Axis) (v : ℝ) (i : ℕ) := E.put (E.rest.atHit i,v)
/-- Taylor comparison of the numerator and relative comparison
of the current width. The reference centre can move with i. -/
public structure Reference (E : D.Axis) where
  param : ℕ → B.X × A.E
  scale : ℕ → ℝ
  lower : ℝ
  upper : ℝ
  positive : 0 < lower
  large : Tendsto param atTop A.rest.ranges
  small : Tendsto scale atTop (𝓝 0)
  mass : ∀ᶠ i in atTop, lower ≤ C.H (param i) / scale i ^ (2*m.factorial) ∧
    C.H (param i) / scale i ^ (2*m.factorial) ≤ upper
  relative : ∀ᶠ v in 𝓝 E.t, Tendsto (fun i => R.width (trial E v i) / scale i) atTop (𝓝 1)
  error : ∀ᶠ v in 𝓝 E.t, Tendsto (fun i => (F (R.project (trial E v i)) -
    A.field F (C.chart.restore (param i,scale i*v))) / scale i^m) atTop (𝓝 0)
variable {R}
public def Reference.comparison {E : D.Axis} (T : R.Reference E) {g : D.Y → ℝ}
    (h : D.Converges R.field g) : Comparison C E R.field g where
  param := T.param
  width := T.scale
  lower := T.lower
  upper := T.upper
  positive := T.positive
  large := T.large
  small := T.small
  mass := T.mass
  limit := h.line E
  error := by
    filter_upwards [h.line E,T.relative,T.error] with v hv hr he
    have h₀ : Tendsto (fun i => 1 - (R.width (trial E v i) / T.scale i)^m) atTop (𝓝 (0:ℝ)) := by
      simpa only [one_pow,sub_self] using (hr.pow m).const_sub 1
    have hm := (hv.mul h₀).add he
    simp only [mul_zero,add_zero] at hm
    refine hm.congr' ?_
    filter_upwards [hr.eventually_ne one_ne_zero] with i hn
    have h₁ := (div_ne_zero_iff.mp hn).1
    have h₂ := (div_ne_zero_iff.mp hn).2
    change F (R.project (trial E v i)) / R.width (trial E v i)^m * _ + _ =
      F (R.project (trial E v i)) / R.width (trial E v i)^m - _
    rw [Contact.divided,div_pow]
    field_simp
    ring
end Calibrated
end Hilbert16.Elimination.Box.Axis
end
end -- module Hilbert16.Elimination.Calibrated
section -- module Hilbert16.Elimination.Inverse
noncomputable section
open Metric Filter Function Set Topology
namespace Hilbert16.Elimination
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : E → E} {x : E} {A : E →L[ℝ] E} {σ M B ε : ℝ}
variable {C c₀ a b c r N : ℝ}
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Inverse
section -- module Hilbert16.Elimination.Correction
noncomputable section
open Function Filter Set Metric Topology
namespace Hilbert16.Elimination.Box
public structure Correction (D : Box) where
  q : ℕ → D.X × D.Y
  small : Tendsto (fun i => dist (D.atHit i) (q i)) atTop (𝓝 0)
variable {D : Box}
theorem Correction.ordinary (H : Correction D) : Tendsto (fun i => (H.q i).2) atTop (𝓝 D.b) := by
  apply D.hy.congr_dist
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) H.small
  rw [Prod.dist_eq]
  exact le_max_right _ _
public abbrev Correction.box (H : Correction D) : Box :=
  { D with
    x := Prod.fst ∘ H.q
    y := Prod.snd ∘ H.q
    free := map (Prod.fst ∘ H.q) atTop
    hx := tendsto_map
    hy := H.ordinary }
namespace Axis
variable {B : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ} {C : A.Contacts F m}
/-- A single map with numerical comparison data at the
uncorrected hits. J identifies two spaces of equal total dimension. -/
public structure Approximate (C : A.Contacts F m) (D : Box) where
  σ : ℕ → ℕ
  inc : StrictMono σ
  J : ((B.X × A.E) × ℝ) ≃L[ℝ] (D.X × D.Y)
  forward : D.X × D.Y → (B.X × A.E) × ℝ
  width : D.Scalar
  radius : ℕ → ℝ
  inverse : ℕ → (D.X × D.Y) →L[ℝ] (D.X × D.Y)
  small : Tendsto radius atTop (𝓝 0)
  ball : ∀ᶠ i in atTop, Newton (J ∘ forward) (inverse i) (D.atHit i) (radius i)
  defect : ∀ᶠ i in atTop,
    ‖inverse i (J (A.rest.atHit (σ i),A.w F m (σ i)) - J (forward (D.atHit i)))‖ < radius i/2
  unit : ∀ᶠ i in atTop, ∀ q ∈ Metric.ball (D.atHit i) (radius i), width q ≠ 0
namespace Approximate
variable (R : Approximate C D)
public def goal (i) := (A.rest.atHit (R.σ i),A.w F m (R.σ i))
public def cost (i) := ‖R.inverse i (R.J (R.goal i) - R.J (R.forward (D.atHit i)))‖
public def Calibrates (H : Correction D) : Prop :=
  ∀ᶠ i in atTop, H.q i ∈ Metric.ball (D.atHit i) (R.radius i) ∧
    R.forward (H.q i) = R.goal i ∧ dist (H.q i) (D.atHit i) ≤ 2 * R.cost i
/-- The equation and width are unchanged. Local uniqueness comes
from injectivity on the whole uncorrected ball. -/
public def lift {H : Correction D} (h : R.Calibrates H) : Calibrated C H.box where
  σ := R.σ
  inc := R.inc
  forward := R.forward
  width := R.width
  hit := h.mono fun _ hi => hi.2.1
  continuous := by
    filter_upwards [h,R.ball] with i hi hb
    have ht := (hb.diff _ (ball_subset_closedBall hi.1)).continuousAt
    have hh := R.J.symm.continuous.continuousAt.comp ht
    change ContinuousAt R.forward (H.q i)
    simpa only [comp_def,ContinuousLinearEquiv.symm_apply_apply] using hh
  unit := by
    filter_upwards [h,R.unit] with i hi hu
    exact (isOpen_ball.eventually_mem hi.1).mono hu
  unique := by
    filter_upwards [h,R.ball] with i hi hb
    filter_upwards [isOpen_ball.eventually_mem hi.1] with q hq he
    exact hb.injOn (ball_subset_closedBall hq) (ball_subset_closedBall hi.1) (congrArg R.J he)
end Approximate
end Axis
end Hilbert16.Elimination.Box
end
end -- module Hilbert16.Elimination.Correction
section -- module Hilbert16.Elimination.DividedBound
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination
variable {ι : Type*} {s : Filter ι} {m : ℕ}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {l : Filter P} {f : P × ℝ → ℝ} {t : ℝ}
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.DividedBound
section -- module Hilbert16.Elimination.Slice
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Box
variable {D : Box}
public def slice (D : Box) (q : ℕ × D.Y) := (D.x q.1,q.2)
theorem slice_limit (y : D.Y) : Tendsto D.slice (atTop ×ˢ 𝓝 y) (D.free ×ˢ 𝓝 y) :=
  (D.hx.comp tendsto_fst).prodMk tendsto_snd
theorem bounded_slice {G : D.Scalar} {M : ℝ}
    (h : ∀ᶠ q in atTop ×ˢ 𝓝 D.b, |G (D.slice q)| ≤ M) : D.BoundedValues G := by
  obtain ⟨U,hU,V,hV,h⟩ := mem_prod_iff.mp h
  filter_upwards [hV] with y hy
  refine ⟨M,?_⟩
  filter_upwards [hU] with i hi
  exact h (a := (i,y)) ⟨hi,hy⟩
namespace Axis
variable {B : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ} {C : A.Contacts F m}
  {R : Calibrated C D} (E : D.Axis)
@[simp] theorem coords_read (p : E.E × ℝ) : E.coords (E.read p) = p := by
  simp [coords,read]
public def horizontal (q : ℕ × D.Y) := (q.1,(E.coords q.2).1)
public def height (q : ℕ × D.Y) := (E.coords q.2).2
/-- Positive unit bounds from a visible centre. -/
public structure SectionWidth (C : A.Contacts F m) (E : D.Axis) where
  param : ℕ × E.E → B.X × A.E
  width : ℕ × E.E → ℝ
  lower : ℝ
  upper : ℝ
  positive : 0 < lower
  large : Tendsto param (atTop ×ˢ 𝓝 E.b) A.rest.ranges
  small : Tendsto width (atTop ×ˢ 𝓝 E.b) (𝓝 0)
  mass : ∀ᶠ q in atTop ×ˢ 𝓝 E.b, lower ≤ C.H (param q) / width q ^ (2*m.factorial) ∧
    C.H (param q) / width q ^ (2*m.factorial) ≤ upper
namespace SectionWidth
variable {E} (T : SectionWidth C E)
public def size (q : ℕ × D.Y) := T.width (E.horizontal q)
public def numerator (q : ℕ × D.Y) :=
  A.field F (C.chart.restore (T.param (E.horizontal q),T.size q * E.height q))
/-- Two value errors for the *same* fixed field at all trial
locations. The weights are measured before calibration. -/
public structure Accurate (R : Calibrated C D) : Prop where
  relative : ∀ᶠ y in 𝓝 D.b, Tendsto (fun q => R.width (D.slice q) / T.size q)
    (atTop ×ˢ 𝓝 y) (𝓝 1)
  error : ∀ᶠ y in 𝓝 D.b, Tendsto (fun q =>
    (F (R.project (D.slice q)) - T.numerator q) / T.size q^m) (atTop ×ˢ 𝓝 y) (𝓝 0)
variable {T}
public def Accurate.reference (h : T.Accurate R) : R.Reference E := by
  have hh : Tendsto (fun i => (i,E.y i)) atTop (atTop ×ˢ 𝓝 E.b) := tendsto_id.prodMk E.rest.hy
  have hc : Continuous E.read := continuous_const.add E.e.continuous
  have hv : Tendsto (fun v => E.read (E.b,v)) (𝓝 E.t) (𝓝 D.b) := by
    rw [← E.read_coords D.b]
    exact (hc.tendsto _).comp (tendsto_const_nhds.prodMk_nhds tendsto_id)
  have ht (v : ℝ) : Tendsto (fun i => (i,E.read (E.y i,v))) atTop (atTop ×ˢ 𝓝 (E.read (E.b,v))) :=
    tendsto_id.prodMk ((hc.tendsto _).comp (E.rest.hy.prodMk_nhds tendsto_const_nhds))
  refine ⟨_,_,_,_,T.positive,T.large.comp hh,T.small.comp hh,hh.eventually T.mass,?_,?_⟩
  · filter_upwards [hv.eventually h.relative] with v hu
    simpa only [comp_def,size,horizontal,coords_read,slice,Calibrated.trial,put,rest,atHit] using
      hu.comp (ht v)
  filter_upwards [hv.eventually h.error] with v hu
  simpa only [comp_def,numerator,size,horizontal,height,coords_read,slice,Calibrated.trial,put,rest,atHit] using
    hu.comp (ht v)
end SectionWidth
end Axis
end Hilbert16.Elimination.Box
end
end -- module Hilbert16.Elimination.Slice
section -- module Hilbert16.Elimination.RegularField
noncomputable section
open Filter Set Topology
namespace Hilbert16.Elimination
open Box
namespace Scales
variable {B : Box} {n : ℕ} {W : Scales B n} {F : B.Scalar}
public structure Differentiated (W : Scales B n) (F : B.Scalar) : Prop where
  analytic : ∀ᶠ q in B.ranges, AnalyticAt ℝ F q
  derivative : ∀ (g : B.Y → ℝ), AnalyticAt ℝ g B.b →
    ∀ k v, W.Asymptotic (residual F g k v)
end Scales
variable {N : (D : Box) → D.Scalar → Prop} {B D : Box} {F : B.Scalar} {n : ℕ}
variable {A : B.Axis} {m : ℕ} {C : A.Contacts F m}
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.RegularField
section -- module Hilbert16.Elimination.CentreImage
noncomputable section
open Filter Set Function Topology
namespace Hilbert16.Elimination
open Box Flags
namespace Scales
variable {D : Box} {n : ℕ} (W : Scales D n)
theorem monomial_nat (a : Exponent n) (k : ℕ) : W.monomial (k • a) = W.monomial a ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul,add,ih,pow_succ]
public def fraction (a : Exponent n) (k : ℕ) : Exponent n := toLex fun i => ofLex a i / k
theorem nat_fraction (a : Exponent n) {k : ℕ} (hk : 0 < k) : k • fraction a k = a := by
  funext i
  change k • (ofLex a i / k) = ofLex a i
  rw [nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]
theorem fraction_pos {a : Exponent n} (ha : 0 < a) {k : ℕ} (hk : 0 < k) : 0 < fraction a k := by
  apply lt_of_not_ge
  intro hn
  apply ha.not_ge
  rw [← nat_fraction a hk]
  exact nsmul_nonpos hn _
end Scales
namespace Box.Axis
variable {B D : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ} {C : A.Contacts F m}
/-- The unlifted map on the centre. The forward values only
have to approach the old box along fixed free slices. -/
public structure CentreImage (C : A.Contacts F m) (D : Box) where
  σ : ℕ → ℕ
  inc : StrictMono σ
  forward : D.X × D.Y → B.X × A.E
  hit : ∀ᶠ i in atTop, forward (D.atHit i) = A.rest.atHit (σ i)
  large : Tendsto (forward ∘ D.slice) (atTop ×ˢ 𝓝 D.b) A.rest.ranges
  n : ℕ
  scales : Scales D n
  first : scales.First (C.H ∘ forward)
  regular : first.coeff D.b ≠ 0
namespace CentreImage
variable (R : CentreImage C D)
public def unit := R.scales.normalize R.first.order (C.H ∘ R.forward)
public def limit := R.first.coeff D.b
theorem converges : Tendsto R.unit D.ranges (𝓝 R.limit) := R.first.limit.self_of_nhds
theorem nonneg (q : D.X × D.Y) : 0 ≤ R.unit q := by
  refine div_nonneg ?_ (R.scales.pos _ _).le
  exact Finset.sum_nonneg (s := Finset.range (m-1)) fun j _ => (power_even m j).pow_nonneg (C.coeff (R.forward q) j)
theorem positive : 0 < R.limit :=
  lt_of_le_of_ne (ge_of_tendsto (R.converges.comp D.hits)
    (Eventually.of_forall fun i => R.nonneg (D.atHit i))) (Ne.symm R.regular)
theorem strict : 0 < R.first.order := by
  have h₀ := C.mass_limit.comp R.large
  have hb : D.BoundedValues (C.H ∘ R.forward) :=
    D.bounded_slice (h₀.abs.eventually (eventually_le_nhds (by norm_num : |(0:ℝ)| < 1)))
  refine (R.first.nonneg hb).lt_of_ne ?_
  intro he
  have ht := (R.converges.comp D.hits)
  rw [unit,← he,Scales.normalize_zero] at ht
  have hh := h₀.comp (tendsto_id.prodMk D.hy)
  exact R.regular (tendsto_nhds_unique ht hh)
public def order := Scales.fraction R.first.order (2*m.factorial)
public def width := R.scales.monomial R.order
theorem width_pos (q) : 0 < R.width q := R.scales.pos _ q
theorem small : Tendsto R.width D.ranges (𝓝 0) :=
  R.scales.small (Scales.fraction_pos R.strict (by positivity)) D.b
theorem identity (q) : C.H (R.forward q) / R.width q ^ (2*m.factorial) = R.unit q := by
  have he := R.scales.monomial_nat R.order (2*m.factorial)
  rw [order,Scales.nat_fraction _ (by positivity)] at he
  exact congrArg (C.H (R.forward q) / ·) (congrFun he q).symm
theorem mass : ∀ᶠ q in D.ranges, R.limit/2 ≤ C.H (R.forward q) / R.width q ^ (2*m.factorial) ∧
    C.H (R.forward q) / R.width q ^ (2*m.factorial) ≤ R.limit+1 := by
  simp_rw [R.identity]
  exact R.converges.eventually (Icc_mem_nhds (half_lt_self R.positive) (lt_add_one _))
public def quotient (j : ℕ) : D.Scalar := fun q => quotients m (C.coeff (R.forward q)) (R.width q) j
end CentreImage
end Box.Axis
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.CentreImage
section -- module Hilbert16.Elimination.Moderate
noncomputable section
open Filter Set Function Topology
namespace Hilbert16.Elimination.Floor
variable {ι : Type*} {l : Filter ι} {D : Floor l}
  {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {f g : ι → E}
section Expressions
variable {X Y Z A : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
end Expressions
end Hilbert16.Elimination.Floor
end
end -- module Hilbert16.Elimination.Moderate
section -- module Hilbert16.Elimination.Dominance
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination
variable {ι : Type*} {l : Filter ι} {m : ℕ}
namespace Centre
variable (D : Centre l m) {r s : ι → ℝ} {u : ℝ}
public def principal (v : ℝ) := D.g*(v/D.g)^m/m.factorial
end Centre
namespace Floor
variable {D : Floor l} {f : ι → ℝ}
end Floor
namespace Centre
variable (D : Centre l m) {L : Floor l}
end Centre
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Dominance
section -- module Hilbert16.Elimination.Factors
noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Elimination.Floor
variable {ι κ : Type*} {l : Filter ι} {k : Filter κ} {D L : Floor l}
  {E : Type*} [NormedAddCommGroup E] {f g : ι → E} {s : κ → ι}
variable {u v w : ι → ℝ}
end Hilbert16.Elimination.Floor
end
end -- module Hilbert16.Elimination.Factors
section -- module Hilbert16.Elimination.Tolerance
noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Elimination
variable {ι : Type*} {l : Filter ι} {m : ℕ} {L : Floor l} {r : ι → ℝ}
namespace Floor
variable (L : Floor l) {f : ι → ℝ} {n k : ℕ}
public def Within (n : ℕ) (f : ι → ℝ) : Prop := ∃ C : ℝ, ∀ᶠ i in l, |f i| ≤ C * L.r i^n
variable {L}
end Floor
namespace Centre
variable (D : Centre l m) {J M : ℕ}
end Centre
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Tolerance
section -- module Hilbert16.Elimination.Change
noncomputable section
open Filter Set Function Topology
namespace Hilbert16.Elimination.Box
variable (B : Box)
public def slices := (atTop : Filter ℕ) ×ˢ 𝓝 B.b
/-- A change with locally unique exact hits that does not
increase the active ordinary dimension. -/
public structure Change (B D : Box) where
  σ : ℕ → ℕ
  inc : StrictMono σ
  dim : D.dim ≤ B.dim
  map : D.X × D.Y → B.X × B.Y
  hit : ∀ᶠ i in atTop, map (D.atHit i) = B.atHit (σ i)
  cont : ∀ᶠ i in atTop, ContinuousAt map (D.atHit i)
  unique : ∀ᶠ i in atTop, ∀ᶠ q in 𝓝 (D.atHit i), map q = map (D.atHit i) → q = D.atHit i
  fixed : ∀ᶠ q in D.slices, (map (D.slice q)).1 = B.x (σ q.1)
  ordinary : Tendsto (fun q => (map (D.slice q)).2) D.slices (𝓝 B.b)
public def Stable (F : B.Scalar) : Prop := ∃ c : ℝ, c ≠ 0 ∧ Tendsto (F ∘ B.slice) B.slices (𝓝 c)
variable {B} {D E : Box} {F G : B.Scalar}
namespace Change
variable (R : B.Change D)
public def inputs (q : ℕ × D.Y) := (R.σ q.1,(R.map (D.slice q)).2)
theorem approach : Tendsto R.inputs D.slices B.slices :=
  (R.inc.tendsto_atTop.comp tendsto_fst).prodMk R.ordinary
theorem onSlice : R.map ∘ D.slice =ᶠ[D.slices] B.slice ∘ R.inputs :=
  R.fixed.mono fun _ h => Prod.ext h rfl
public def subseq (B : Box) (σ : ℕ → ℕ) (hs : StrictMono σ) : Change B (B.sub σ hs) where
  σ := σ
  inc := hs
  dim := le_rfl
  map := id
  hit := Eventually.of_forall fun _ => rfl
  cont := Eventually.of_forall fun _ => continuousAt_id
  unique := Eventually.of_forall fun _ => Eventually.of_forall fun _ h => h
  fixed := Eventually.of_forall fun _ => rfl
  ordinary := tendsto_snd
public def same (B : Box) : Change B B := subseq B id strictMono_id
public def compose (S : D.Change E) : Change B E where
  σ := R.σ ∘ S.σ
  inc := R.inc.comp S.inc
  dim := S.dim.trans R.dim
  map := R.map ∘ S.map
  hit := by
    filter_upwards [S.inc.tendsto_atTop.eventually R.hit,S.hit] with i hi hs
    exact (congrArg R.map hs).trans hi
  cont := by
    filter_upwards [S.inc.tendsto_atTop.eventually R.cont,S.hit,S.cont] with i hi hs hc
    rw [← hs] at hi
    exact hi.comp hc
  unique := by
    filter_upwards [S.inc.tendsto_atTop.eventually R.unique,S.hit,S.cont,S.unique] with i hi hs hc hu
    rw [← hs] at hi
    filter_upwards [hc.eventually hi,hu] with q hq hu he
    exact hu (hq he)
  fixed := by
    filter_upwards [S.approach.eventually R.fixed,S.onSlice] with q hq hs
    exact (congrArg (Prod.fst ∘ R.map) hs).trans hq
  ordinary := (R.ordinary.comp S.approach).congr'
    (S.onSlice.symm.mono fun _ he => congrArg (Prod.snd ∘ R.map) he)
end Change
end Hilbert16.Elimination.Box
end
end -- module Hilbert16.Elimination.Change
section -- module Hilbert16.Elimination.Monomial
noncomputable section
open Set Filter Function Topology
namespace Hilbert16.Elimination
open Flags
public structure Chart where
  box : Box
  n : ℕ
  W : Scales box n
namespace Chart
variable (B : Chart)
public abbrev Scalar := B.box.Scalar
public abbrev sub (σ : ℕ → ℕ) (hs : StrictMono σ) : Chart :=
  ⟨B.box.sub σ hs,B.n,⟨B.W.Z,B.W.grows,B.W.separated,B.W.seeds⟩⟩
public def Unit (F : B.Scalar) (a : Exponent B.n) : Prop := B.box.Stable (B.W.normalize a F)
public def Monomial (F : B.Scalar) : Prop := ∃ a, B.Unit F a
variable {B} {D E : Chart} {F G : B.Scalar} {a b : Exponent B.n}
public def Compatible (B D : Chart) (R : B.box.Change D.box) : Prop :=
  ∀ a, D.Monomial (B.W.monomial a ∘ R.map)
end Chart
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Monomial
section -- module Hilbert16.Elimination.LiftWidth
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Box.Axis.CentreImage
variable {B D : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ} {C : A.Contacts F m}
  (R : CentreImage C D)
public def ratio (i : ℕ) := A.w F m (R.σ i) / R.width (D.atHit i)
public structure BoundedLift where
  φ : ℕ → ℕ
  inc : StrictMono φ
  u : ℝ
  lim : Tendsto (R.ratio ∘ φ) atTop (𝓝 u)
namespace BoundedLift
variable {R} (V : R.BoundedLift)
public abbrev box : Box where
  X := D.X
  Y := D.Y × ℝ
  free := D.free
  x := D.x ∘ V.φ
  y := fun i => (D.y (V.φ i),R.ratio (V.φ i))
  b := (D.b,V.u)
  hx := D.hx.comp V.inc.tendsto_atTop
  hy := (D.hy.comp V.inc.tendsto_atTop).prodMk_nhds V.lim
public abbrev axis : V.box.Axis where
  E := D.Y
  e := ContinuousLinearEquiv.refl ℝ _
  origin := 0
@[simp] theorem coords (y) : V.axis.coords y = y := by
  change y - 0 = y
  exact sub_zero _
public def ref (q : ℕ × D.Y) := (D.x (V.φ q.1),q.2)
theorem ref_limit : Tendsto V.ref (atTop ×ˢ 𝓝 V.axis.b) D.ranges := by
  simp only [Axis.b,coords]
  exact D.slice_limit _ |>.comp ((V.inc.tendsto_atTop.comp tendsto_fst).prodMk tendsto_snd)
public def reference : SectionWidth C V.axis where
  param := R.forward ∘ V.ref
  width := R.width ∘ V.ref
  lower := R.limit/2
  positive := half_pos R.positive
  upper := R.limit+1
  large := by
    simp only [Axis.b,coords]
    exact R.large.comp ((V.inc.tendsto_atTop.comp tendsto_fst).prodMk tendsto_snd)
  small := R.small.comp V.ref_limit
  mass := V.ref_limit.eventually R.mass
public def param (q : V.box.X × V.box.Y) := (q.1,q.2.1)
public def width (q : V.box.X × V.box.Y) := R.width (V.param q)
public def forward (q : V.box.X × V.box.Y) := (R.forward (V.param q),V.width q * q.2.2)
theorem hits : ∀ᶠ i in atTop,
    V.forward (V.box.atHit i) = (A.rest.atHit (R.σ (V.φ i)),A.w F m (R.σ (V.φ i))) := by
  filter_upwards [V.inc.tendsto_atTop.eventually R.hit] with i hi
  exact Prod.ext hi (mul_div_cancel₀ _ (R.width_pos _).ne')
end BoundedLift
end Hilbert16.Elimination.Box.Axis.CentreImage
end
end -- module Hilbert16.Elimination.LiftWidth
section -- module Hilbert16.Elimination.ProductLift
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Box.Axis.CentreImage
variable {B D : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ} {C : A.Contacts F m}
  (R : CentreImage C D)
public structure LocalChart : Prop where
  cont : ∀ᶠ i in atTop, ContinuousAt R.forward (D.atHit i) ∧ ContinuousAt R.width (D.atHit i)
  unique : ∀ᶠ i in atTop, ∀ᶠ w in 𝓝 (D.atHit i), R.forward w = R.forward (D.atHit i) → w = D.atHit i
namespace BoundedLift
variable {R} (V : R.BoundedLift)
theorem continuous_param : Continuous V.param := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
public def product (h : R.LocalChart) : Calibrated C V.box where
  σ := R.σ ∘ V.φ
  inc := R.inc.comp V.inc
  forward := V.forward
  width := V.width
  hit := V.hits
  continuous := by
    filter_upwards [V.inc.tendsto_atTop.eventually h.cont] with i hi
    exact (hi.1.comp (f := V.param) (x := V.box.atHit i) V.continuous_param.continuousAt).prodMk
      ((hi.2.comp (f := V.param) (x := V.box.atHit i) V.continuous_param.continuousAt).mul (continuous_snd.comp continuous_snd).continuousAt)
  unit := Eventually.of_forall fun _ => Eventually.of_forall fun q => (R.width_pos (V.param q)).ne'
  unique := by
    filter_upwards [V.inc.tendsto_atTop.eventually h.unique] with i hi
    filter_upwards [(V.continuous_param.tendsto (V.box.atHit i)).eventually hi] with q hq he
    have hq' : V.param q = V.param (V.box.atHit i) := hq (congrArg Prod.fst he)
    have he' : R.width (V.param q) * q.2.2 = R.width (V.param (V.box.atHit i)) * (V.box.atHit i).2.2 :=
      congrArg Prod.snd he
    rw [hq'] at he'
    obtain ⟨hx,hy⟩ := Prod.mk.inj hq'
    exact Prod.ext hx (Prod.ext hy (mul_left_cancel₀ (R.width_pos _).ne' he'))
public abbrev corrected (H : Correction V.box) : H.box.Axis :=
  ⟨D.Y,ContinuousLinearEquiv.refl ℝ _,0⟩
public def before (H : Correction V.box) : SectionWidth C (V.corrected H) where
  param := V.reference.param
  width := V.reference.width
  lower := V.reference.lower
  upper := V.reference.upper
  positive := V.reference.positive
  large := V.reference.large
  small := V.reference.small
  mass := V.reference.mass
variable {N : (D : Box) → D.Scalar → Prop}
end BoundedLift
end Hilbert16.Elimination.Box.Axis.CentreImage
end
end -- module Hilbert16.Elimination.ProductLift

section
open scoped Classical Topology
open Hilbert16 Set Function Topology MeasureTheory
public class H16CutA : Prop where
  t0 : ∀ {P : CauchyGreen.Band} {d : Real} {v : Real → Real} {ε : Real}, CauchyGreen.Band.InnerBand P d v ε → Maximum.Escapes (CauchyGreen.closedTube d v) (comp Complex.exp (CauchyGreen.Band.f P))
  t1 : ∀ {P : CauchyGreen.Band} {G W Z : Complex → Complex} {d ε : Real} {v : Real → Real}, CauchyGreen.Band.InnerBand P d v ε → CauchyGreen.Band.JunctionBounds P G W Z d v → Exists fun (b : Real) => And (GE.ge b d) (Exists fun (J : CauchyGreen.Band.Junction P G W Z) => Eq (CauchyGreen.Band.Junction.Ω J) (CauchyGreen.tube b v))
  t2 : ∀ {P : CauchyGreen.Band} {d : Real} {v : Real → Real} {ε : Real}, CauchyGreen.Band.InnerBand P d v ε → ∀ (z : Complex), Membership.mem (CauchyGreen.closedTube d v) z → LE.le (HMul.hMul ε (abs (Complex.im z))) (HMul.hMul (2 : Real) (Real.cos (Complex.im (CauchyGreen.Band.f P z))))
  t3 : ∀ {P : CauchyGreen.Band} {G W Z : Complex → Complex} {d ε : Real} {v : Real → Real}, CauchyGreen.Band.InnerBand P d v ε → CauchyGreen.Band.JunctionBounds P G W Z d v → Exists fun (C : Real) => Filter.Eventually (fun (z : Complex) => LE.le (Norm.norm (G z)) (Real.exp (HAdd.hAdd (Complex.re (Z z)) C))) (Gluing.far (CauchyGreen.closedTube d v))
  t4 : ∀ {P : CauchyGreen.Band} {d : Real} {v : Real → Real} {ε : Real}, CauchyGreen.Band.InnerBand P d v ε → ∀ (z : Complex), Membership.mem (CauchyGreen.closedTube d v) z → LE.le (abs (Complex.im (CauchyGreen.Band.f P z))) (HDiv.hDiv Real.pi (2 : Real))
  t5 : ∀ {X E : Type} [inst : TopologicalSpace X] [inst_1 : Zero E] {f : X → E} {z : Nat → X} {V W A B C : Type} [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : FiniteDimensional Real V] [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace Real W] [inst_7 : FiniteDimensional Real W] [inst_8 : NormedAddCommGroup A] [inst_9 : NormedSpace Real A] [inst_10 : FiniteDimensional Real A] [inst_11 : NormedAddCommGroup B] [inst_12 : NormedSpace Real B] [inst_13 : FiniteDimensional Real B] [inst_14 : NormedAddCommGroup C] [inst_15 : NormedSpace Real C] [inst_16 : FiniteDimensional Real C] (L : Continuation.Enlargement f z V W A B C), Injective z → (∀ (i : Nat), Membership.mem (isolatedZeros f) (z i)) → Filter.Tendsto (fun (i : Nat) => Norm.norm (DFunLike.coe (Continuation.Enlargement.args L) (Continuation.Enlargement.points L i))) Filter.atTop Filter.atTop
  t6 : ∀ {X E : Type} [inst : TopologicalSpace X] [inst_1 : Zero E] {f : X → E} {z : Nat → X} {V W A B C : Type} [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : FiniteDimensional Real V] [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace Real W] [inst_7 : FiniteDimensional Real W] [inst_8 : NormedAddCommGroup A] [inst_9 : NormedSpace Real A] [inst_10 : FiniteDimensional Real A] [inst_11 : NormedAddCommGroup B] [inst_12 : NormedSpace Real B] [inst_13 : FiniteDimensional Real B] [inst_14 : NormedAddCommGroup C] [inst_15 : NormedSpace Real C] [inst_16 : FiniteDimensional Real C] (L : Continuation.Enlargement f z V W A B C), (∀ (i : Nat), Membership.mem (isolatedZeros f) (z i)) → ∀ (i : Nat), Membership.mem (isolatedZeros (Continuation.Enlargement.eqn L)) (Continuation.Enlargement.points L i)
  t7 : ∀ {X E : Type} [inst : TopologicalSpace X] [inst_1 : Zero E] {f : X → E} {z : Nat → X} {V W A B C : Type} [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : FiniteDimensional Real V] [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace Real W] [inst_7 : FiniteDimensional Real W] [inst_8 : NormedAddCommGroup A] [inst_9 : NormedSpace Real A] [inst_10 : FiniteDimensional Real A] [inst_11 : NormedAddCommGroup B] [inst_12 : NormedSpace Real B] [inst_13 : FiniteDimensional Real B] [inst_14 : NormedAddCommGroup C] [inst_15 : NormedSpace Real C] [inst_16 : FiniteDimensional Real C] (self : Continuation.Enlargement f z V W A B C) (i : Nat), Eq (Continuation.Enlargement.eqn self (Continuation.Enlargement.points self i)) (0 : W)
  t8 : ∀ {B : Type} [inst : NormedAddCommGroup B] [inst_1 : NormedSpace Real B] {I : Set Real} {g : Real → B}, IsPreconnected I → Membership.mem Filter.atTop I → AnalyticOnNhd Real g I → Filter.Eventually (fun (t : Real) => Eq (g t) (0 : B)) Filter.atTop → EqOn g (fun (x : Real) => (0 : B)) I
  t9 : ∀ {S : Set Real} (g : Defects.Rate S) {u : Real}, Membership.mem S u → LE.le (Real.exp (HDiv.hDiv (Defects.Rate.val g u) (2 : Real))) (HMul.hMul (16 : Real) (Defects.Rate.weight g u))
  t10 : ∀ {S : Set Real} (self : Defects.Rate S) (x : Real), Membership.mem S x → HasDerivAt (Defects.Rate.val self) (Defects.Rate.speed self x) x
  t11 : ∀ {S : Set Real} (g : Defects.Rate S), Convex Real S → MonotoneOn (Defects.Rate.val g) S
  t12 : ∀ {S : Set Real} {M : Real} {n : Nat} {i j : Fin (HAdd.hAdd n (1 : Nat))} {F : Fin (HAdd.hAdd n (1 : Nat)) → Real → Real}, Defects.Track S M F i → ∀ {k : Fin (HAdd.hAdd n (1 : Nat))} {u : Real}, LE.le k j → Membership.mem S u → LE.le (F k u) (F j u)
  t13 : ∀ {f f' : Real → Real} {u v C : Real}, LE.le u v → (∀ (x : Real), Membership.mem (Icc u v) x → HasDerivAt f (f' x) x) → (∀ (x : Real), Membership.mem (Icc u v) x → LE.le (abs (f' x)) C) → LE.le (abs (HSub.hSub (f v) (f u))) (HMul.hMul C (HSub.hSub v u))
  t14 : ∀ (K R c ρ : Real), LT.lt (0 : Real) (Defects.collarFactor K R c ρ)
  t15 : ∀ {f g f' g' : Real → Real} {u v C : Real}, LE.le u v → (∀ (x : Real), Membership.mem (Icc u v) x → HasDerivAt f (f' x) x) → (∀ (x : Real), Membership.mem (Icc u v) x → HasDerivAt g (g' x) x) → (∀ (x : Real), Membership.mem (Icc u v) x → LE.le (f' x) (HMul.hMul C (g' x))) → LE.le (HSub.hSub (f v) (f u)) (HMul.hMul C (HSub.hSub (g v) (g u)))
  t16 : ∀ (M c ρ : Real), LT.lt (0 : Real) (Defects.exponent M c ρ)
  t17 : ∀ (C : Real) (N : Nat) {a : Real}, LT.lt (0 : Real) a → Filter.Eventually (fun (x : Real) => LE.le (HMul.hMul C (HPow.hPow x N)) (Real.exp (HMul.hMul a x))) Filter.atTop
  t18 : ∀ (C : Real) {a b : Real}, LT.lt a b → Filter.Eventually (fun (x : Real) => LE.le (HMul.hMul C (HPow.hPow x a)) (HPow.hPow x b)) Filter.atTop
  t19 : ∀ {B : Elimination.Box} {F G : Elimination.Box.Scalar B} {v : Elimination.Box.Y B}, Elimination.Box.Along F G v → Elimination.Box.VanishesAtTargets B F → Not (Elimination.Box.Away B G)
  t20 : ∀ {B D : Elimination.Box} {F : Elimination.Box.Scalar B} {A : Elimination.Box.Axis B} {m : Nat} {C : Elimination.Box.Axis.Contacts A F m} {R : Elimination.Box.Axis.CentreImage C D} (V : Elimination.Box.Axis.CentreImage.BoundedLift R), LE.le (Elimination.Box.dim D) (Elimination.Box.dim (Elimination.Box.Axis.rest A)) → LE.le (Elimination.Box.dim (Elimination.Box.Axis.CentreImage.BoundedLift.box V)) (Elimination.Box.dim B)
  t21 : ∀ {B D : Elimination.Box} {F : Elimination.Box.Scalar B} {A : Elimination.Box.Axis B} {m : Nat} {C : Elimination.Box.Axis.Contacts A F m} (R : Elimination.Box.Axis.CentreImage C D), Elimination.Box.Axis.Transverse C → Nonempty (Elimination.Box.Axis.CentreImage.BoundedLift R)
  t22 : ∀ {B D : Elimination.Box} {F : Elimination.Box.Scalar B} {A : Elimination.Box.Axis B} {m : Nat} {C : Elimination.Box.Axis.Contacts A F m} (R : Elimination.Box.Axis.CentreImage C D) {j : Nat}, LT.lt j (HSub.hSub m (1 : Nat)) → Elimination.Box.BoundedValues D (Elimination.Box.Axis.CentreImage.quotient R j)
  t23 : ∀ {B D : Elimination.Box} {F : Elimination.Box.Scalar B} {G : Elimination.Box.Scalar D} {g : Elimination.Box.Y D → Real} {A : Elimination.Box.Axis B} {E : Elimination.Box.Axis D} {m : Nat} {C : Elimination.Box.Axis.Contacts A F m} (L : Elimination.Box.Axis.Comparison C E G g), Exists fun (k : Nat) => And (LT.lt k m) (Elimination.Box.Axis.Order E g k)
  t24 : ∀ {B : Elimination.Box} {F : Elimination.Box.Scalar B} {g : Elimination.Box.Y B → Real} {A : Elimination.Box.Axis B} {m : Nat}, Elimination.Box.Axis.Order A g m → Elimination.Box.Limits B F g → LE.le (2 : Nat) m → Nonempty (Elimination.Box.Axis.Contacts A F m)
  t25 : ∀ {B : Elimination.Box} {F : Elimination.Box.Scalar B} {g : Elimination.Box.Y B → Real} {A : Elimination.Box.Axis B} {m : Nat}, Elimination.Box.Axis.Order A g m → Elimination.Box.Limits B F g → And (Ne (Elimination.jet (Elimination.Box.Axis.profile A g) (Elimination.Box.Axis.t A) m) (0 : Real)) (∀ (k : Nat), LT.lt k m → Filter.Tendsto (Elimination.vertical (Elimination.Box.Axis.field A F) k) (SProd.sprod (Elimination.Box.ranges (Elimination.Box.Axis.rest A)) (nhds (Elimination.Box.Axis.t A))) (nhds (0 : Real)))
  t26 : ∀ {D B : Elimination.Box} {F : Elimination.Box.Scalar B} {A : Elimination.Box.Axis B} {m : Nat} {C : Elimination.Box.Axis.Contacts A F m} {R : Elimination.Box.Axis.Calibrated C D} {E : Elimination.Box.Axis D} {T : Elimination.Box.Axis.SectionWidth C E}, Elimination.Box.Axis.SectionWidth.Accurate T R → Elimination.Box.BoundedValues D (Elimination.Box.Axis.Calibrated.field R)
  t27 : ∀ {D B : Elimination.Box} {F : Elimination.Box.Scalar B} {A : Elimination.Box.Axis B} {m : Nat} {C : Elimination.Box.Axis.Contacts A F m} {E : Elimination.Box.Axis D} (T : Elimination.Box.Axis.SectionWidth C E), Exists fun (M : Real) => Filter.Eventually (fun (q : Prod Nat (Elimination.Box.Y D)) => LE.le (abs (HDiv.hDiv (Elimination.Box.Axis.SectionWidth.numerator T q) (HPow.hPow (Elimination.Box.Axis.SectionWidth.size T q) m))) M) (SProd.sprod Filter.atTop (nhds (Elimination.Box.b D)))
  t28 : ∀ {B : Elimination.Box} {F : Elimination.Box.Scalar B} {A : Elimination.Box.Axis B} {m : Nat} {C : Elimination.Box.Axis.Contacts A F m} (h : Elimination.Box.Axis.Transverse C), Elimination.Floor.Visible (Elimination.Box.Axis.Transverse.floor h) (comp (Elimination.Contact.H C) (Elimination.Box.atHit (Elimination.Box.Axis.rest A)))
  t29 : ∀ {B : Elimination.Box} {F : Elimination.Box.Scalar B} {g : Elimination.Box.Y B → Real} (A : Elimination.Box.Axis B), Elimination.Box.Limits B F g → Filter.Eventually (fun (z : Prod (Prod (Elimination.Box.X B) (Elimination.Box.Axis.E A)) Real) => AnalyticAt Real (Elimination.Box.Axis.field A F) z) (SProd.sprod (Elimination.Box.ranges (Elimination.Box.Axis.rest A)) (nhds (Elimination.Box.Axis.t A)))
  t30 : ∀ {B : Elimination.Box} (A : Elimination.Box.Axis B) {g : Elimination.Box.Y B → Real}, AnalyticAt Real g (Elimination.Box.b B) → AnalyticAt Real (Elimination.Box.Axis.profile A g) (Elimination.Box.Axis.t A)
  t31 : ∀ {B : Elimination.Box} (A : Elimination.Box.Axis B) (f : Elimination.Box.Y B → Real) (p : Elimination.Box.Axis.E A) (t : Real) (k : Nat), Eq (Elimination.axial f k (DFunLike.coe (Elimination.Box.Axis.e A) (Prod.mk ((0 : Elimination.Box.Axis.E A)) ((1 : Real)))) (Elimination.Box.Axis.read A (Prod.mk (p) (t)))) (Elimination.jet (fun (z : Real) => f (Elimination.Box.Axis.read A (Prod.mk (p) (z)))) t k)
  t32 : ∀ {B : Elimination.Box} (A : Elimination.Box.Axis B), Eq (HAdd.hAdd (Elimination.Box.dim (Elimination.Box.Axis.rest A)) (1 : Nat)) (Elimination.Box.dim B)
  t33 : ∀ {B : Elimination.Box} (A : Elimination.Box.Axis B), Filter.Tendsto (Elimination.Box.Axis.put A) (SProd.sprod (Elimination.Box.ranges (Elimination.Box.Axis.rest A)) (nhds (Elimination.Box.Axis.t A))) (Elimination.Box.ranges B)
  t34 : ∀ {B : Elimination.Box} (A : Elimination.Box.Axis B) {F : Elimination.Box.Scalar B} {g : Elimination.Box.Y B → Real}, Elimination.Box.Limits B F g → ∀ (k : Nat), Filter.Tendsto (Elimination.vertical (Elimination.Box.Axis.field A F) k) (SProd.sprod (Elimination.Box.ranges (Elimination.Box.Axis.rest A)) (nhds (Elimination.Box.Axis.t A))) (nhds (Elimination.jet (Elimination.Box.Axis.profile A g) (Elimination.Box.Axis.t A) k))
  t35 : ∀ {B D : Elimination.Box} (R : Elimination.Box.Change B D), Filter.Tendsto (comp (Elimination.Box.Change.map R) (Elimination.Box.slice D)) (Elimination.Box.slices D) (Elimination.Box.ranges B)
  t36 : ∀ {B : Elimination.Box} {F : Elimination.Box.Scalar B}, Elimination.Box.Identical B F → Not (Elimination.Box.Isolated B F)
  t37 : ∀ {B : Elimination.Box} {F : Elimination.Box.Scalar B}, Elimination.Box.Isolated B F → ∀ {σ : Nat → Nat} (hσ : StrictMono σ), Elimination.Box.Isolated (Elimination.Box.sub B σ hσ) F
  t38 : ∀ {B : Elimination.Box} {F G : Elimination.Box.Scalar B}, Elimination.Box.Isolated B F → Elimination.Box.SameZeros B F G → Elimination.Box.Isolated B G
  t39 : ∀ {X Y : Type} [inst : TopologicalSpace X] [inst_1 : Zero Y] {D : Elimination.Box} {G : Elimination.Box.Scalar D} {F : X → Y} {x : Nat → X} (self : Elimination.Box.Lift D G F x), Filter.Eventually (fun (i : Nat) => ContinuousAt (Elimination.Box.Lift.proj self) (Elimination.Box.atHit D i)) Filter.atTop
  t40 : ∀ {X Y : Type} [inst : TopologicalSpace X] [inst_1 : Zero Y] {D : Elimination.Box} {G : Elimination.Box.Scalar D} {F : X → Y} {x : Nat → X} (self : Elimination.Box.Lift D G F x), Filter.Eventually (fun (i : Nat) => Filter.Eventually (fun (q : Prod (Elimination.Box.X D) (Elimination.Box.Y D)) => And (Iff (Eq (G q) (0 : Real)) (Eq (F (Elimination.Box.Lift.proj self q)) (0 : Y))) (Eq (G q) (0 : Real) → Eq (Elimination.Box.Lift.proj self q) (Elimination.Box.Lift.proj self (Elimination.Box.atHit D i)) → Eq q (Elimination.Box.atHit D i))) (nhds (Elimination.Box.atHit D i))) Filter.atTop
  t41 : ∀ {X Y : Type} [inst : TopologicalSpace X] [inst_1 : Zero Y] {D : Elimination.Box} {G : Elimination.Box.Scalar D} {F : X → Y} {x : Nat → X} (self : Elimination.Box.Lift D G F x), Filter.Eventually (fun (i : Nat) => Eq (Elimination.Box.Lift.proj self (Elimination.Box.atHit D i)) (x (Elimination.Box.Lift.σ self i))) Filter.atTop
  t42 : ∀ {X Y : Type} [inst : TopologicalSpace X] [inst_1 : Zero Y] {D : Elimination.Box} {G : Elimination.Box.Scalar D} {F : X → Y} {x : Nat → X} (L : Elimination.Box.Lift D G F x), Filter.Eventually (fun (i : Nat) => Membership.mem (isolatedZeros F) (x i)) Filter.atTop → Elimination.Box.Isolated D G
  t43 : ∀ {B : Elimination.Box} {F : Elimination.Box.Scalar B} {g : Elimination.Box.Y B → Real}, Elimination.Box.Limits B F g → Filter.Eventually (fun (q : Prod (Elimination.Box.X B) (Elimination.Box.Y B)) => AnalyticAt Real F q) (Elimination.Box.ranges B)
  t44 : ∀ {B : Elimination.Box} {F : Elimination.Box.Scalar B} {g : Elimination.Box.Y B → Real}, Elimination.Box.Limits B F g → Not (Filter.EventuallyEq (nhds (Elimination.Box.b B)) g (0 : Elimination.Box.Y B → Real)) → Eq (g (Elimination.Box.b B)) (0 : Real) → Exists fun (A : Elimination.Box.Axis B) => Exists fun (m : Nat) => Elimination.Box.Axis.Order A g m
  t45 : ∀ {B : Elimination.Box} {F : Elimination.Box.Scalar B} {g : Elimination.Box.Y B → Real}, Elimination.Box.Limits B F g → ∀ (k : Nat) (v : Elimination.Box.Y B), Filter.Tendsto (fun (q : Prod (Elimination.Box.X B) (Elimination.Box.Y B)) => Elimination.axial (fun (y : Elimination.Box.Y B) => F (Prod.mk (Prod.fst q) (y))) k v (Prod.snd q)) (Elimination.Box.ranges B) (nhds (Elimination.axial g k v (Elimination.Box.b B)))
  t46 : ∀ {B : Elimination.Box} {F : Elimination.Box.Scalar B} {g : Elimination.Box.Y B → Real}, Elimination.Box.Limits B F g → AnalyticAt Real g (Elimination.Box.b B)
  t47 : ∀ {B : Elimination.Box} {F : Elimination.Box.Scalar B} {g : Elimination.Box.Y B → Real}, Elimination.Box.Limits B F g → Filter.Tendsto F (Elimination.Box.ranges B) (nhds (g (Elimination.Box.b B)))
  t48 : ∀ {B : Elimination.Box} {F : Elimination.Box.Scalar B}, Elimination.Box.Stable B F → ∀ (L : Elimination.Floor Filter.atTop), Elimination.Floor.Visible L (comp F (Elimination.Box.atHit B))
  t49 : ∀ {B : Elimination.Box} {p : Prod (Elimination.Box.X B) (Elimination.Box.Y B) → Prop}, Filter.Eventually (fun (q : Prod (Elimination.Box.X B) (Elimination.Box.Y B)) => p q) (Elimination.Box.ranges B) → Filter.Eventually (fun (y : Elimination.Box.Y B) => Filter.Eventually (fun (q : Prod (Elimination.Box.X B) (Elimination.Box.Y B)) => p q) (SProd.sprod (Elimination.Box.free B) (nhds y))) (nhds (Elimination.Box.b B))
  t50 : ∀ (B : Elimination.Box), LE.le (Elimination.Box.ranges B) (Elimination.Box.nearby B)
  t51 : ∀ {B : Elimination.Box} {F : Elimination.Box.Scalar B} {g : Elimination.Box.Y B → Real}, Filter.Eventually (fun (w : Prod (Elimination.Box.X B) (Elimination.Box.Y B)) => AnalyticAt Real F w) (Elimination.Box.ranges B) → AnalyticAt Real g (Elimination.Box.b B) → ∀ (k : Nat) (v : Elimination.Box.Y B), Elimination.Box.Along (Elimination.Box.residual F g k v) (Elimination.Box.residual F g (HAdd.hAdd k (1 : Nat)) v) v
  t52 : ∀ {B : Elimination.Box} (F : Elimination.Box.Scalar B) (g : Elimination.Box.Y B → Real) (v : Elimination.Box.Y B), Eq (Elimination.Box.residual F g (0 : Nat) v) fun (q : Prod (Elimination.Box.X B) (Elimination.Box.Y B)) => HSub.hSub (F q) (g (Prod.snd q))
  t53 : ∀ {B : Elimination.Box} {F : Elimination.Box.Scalar B} {c : Real}, Filter.Tendsto F (Elimination.Box.ranges B) (nhds c) → Ne c (0 : Real) → Elimination.Box.Stable B F
  t54 : ∀ (K : Elimination.Calculus) (B : Elimination.Box) (F : Elimination.Box.Scalar B), Elimination.Calculus.eligible K B F → Not (Elimination.Box.Isolated B F)
  t55 : ∀ {ι : Type} {l : Filter ι} {m : Nat} {L : Elimination.Floor l} (D : Elimination.Centre l m) {J M : Nat}, LT.lt M J → Elimination.Floor.Within L J (Elimination.Centre.w D) → Elimination.Floor.Within L (HAdd.hAdd (HMul.hMul M (HMul.hMul (2 : Nat) (Nat.factorial m))) (1 : Nat)) (Elimination.Centre.H D) → Filter.Tendsto (fun (i : ι) => HDiv.hDiv (Elimination.Centre.field D i) (HPow.hPow (Elimination.Floor.r L i) M)) l (nhds (0 : Real))
  t56 : ∀ {ι : Type} {l : Filter ι} {m : Nat} (D : Elimination.Centre l m) {r : ι → Real} {u : Real}, Filter.Tendsto (fun (i : ι) => HDiv.hDiv (Elimination.Centre.w D i) (r i)) l (nhds u) → Filter.Tendsto (fun (i : ι) => HDiv.hDiv (Elimination.Centre.H D i) (HPow.hPow (r i) (HMul.hMul (2 : Nat) (Nat.factorial m)))) l (nhds (0 : Real)) → Filter.Tendsto (fun (i : ι) => HDiv.hDiv (Elimination.Centre.field D i) (HPow.hPow (r i) m)) l (nhds (Elimination.Centre.principal D u))
  t57 : ∀ {ι : Type} {l : Filter ι} {m : Nat} (D : Elimination.Centre l m) {r s : ι → Real} {M : Real}, Filter.Eventually (fun (i : ι) => Ne (s i) (0 : Real)) l → Filter.Eventually (fun (i : ι) => LE.le (Norm.norm (HDiv.hDiv (Elimination.Centre.H D i) (HPow.hPow (s i) (HMul.hMul (2 : Nat) (Nat.factorial m))))) M) l → Filter.Tendsto (fun (i : ι) => HDiv.hDiv (s i) (r i)) l (nhds (0 : Real)) → Filter.Tendsto (fun (i : ι) => HDiv.hDiv (Elimination.Centre.H D i) (HPow.hPow (r i) (HMul.hMul (2 : Nat) (Nat.factorial m)))) l (nhds (0 : Real))
  t58 : ∀ {ι : Type} {l : Filter ι} {m : Nat} (D : Elimination.Centre l m) {L : Elimination.Floor l}, Elimination.Floor.Negligible L (Elimination.Centre.w D) → Elimination.Floor.Negligible L (Elimination.Centre.H D) → Elimination.Floor.Negligible L (Elimination.Centre.field D)
  t59 : ∀ {ι : Type} {l : Filter ι} {m : Nat} (D : Elimination.Centre l m) {u : Real}, Ne u (0 : Real) → Ne (Elimination.Centre.principal D u) (0 : Real)
  t60 : ∀ {ι : Type} {l : Filter ι} {m : Nat} {L : Elimination.Floor l} (D : Elimination.Centre l m), Elimination.Floor.Visible L (Elimination.Centre.w D) → Filter.Tendsto (fun (i : ι) => HDiv.hDiv (Elimination.Centre.H D i) (HPow.hPow (Elimination.Centre.w D i) (HMul.hMul (2 : Nat) (Nat.factorial m)))) l (nhds (0 : Real)) → Elimination.Floor.Visible L (Elimination.Centre.field D)
  t61 : ∀ {B D E : Elimination.Chart} {R : Elimination.Box.Change (Elimination.Chart.box B) (Elimination.Chart.box D)} {S : Elimination.Box.Change (Elimination.Chart.box D) (Elimination.Chart.box E)}, Elimination.Chart.Compatible B D R → Elimination.Chart.Compatible D E S → Elimination.Chart.Compatible B E (Elimination.Box.Change.compose R S)
  t62 : ∀ {B D : Elimination.Chart} {F : Elimination.Chart.Scalar B} {R : Elimination.Box.Change (Elimination.Chart.box B) (Elimination.Chart.box D)}, Elimination.Chart.Compatible B D R → Elimination.Chart.Monomial B F → Elimination.Chart.Monomial D (comp F (Elimination.Box.Change.map R))
  t63 : ∀ {B : Elimination.Chart} {F G : Elimination.Chart.Scalar B}, Elimination.Chart.Monomial B F → Filter.EventuallyEq (Elimination.Box.slices (Elimination.Chart.box B)) (comp F (Elimination.Box.slice (Elimination.Chart.box B))) (comp G (Elimination.Box.slice (Elimination.Chart.box B))) → Elimination.Chart.Monomial B G
  t64 : ∀ {B : Elimination.Chart} {F G : Elimination.Chart.Scalar B}, Elimination.Chart.Monomial B F → Elimination.Chart.Monomial B G → Elimination.Chart.Monomial B (HMul.hMul F G)
  t65 : ∀ {B : Elimination.Chart} {F : Elimination.Chart.Scalar B}, Elimination.Chart.Monomial B F → ∀ (k : Nat), Elimination.Chart.Monomial B (HPow.hPow F k)
  t66 : ∀ {B : Elimination.Chart} {F : Elimination.Chart.Scalar B} {a : Flags.Exponent (Elimination.Chart.n B)}, Elimination.Chart.Unit B F a → Elimination.Scales.Asymptotic (Elimination.Chart.W B) (Elimination.Scales.normalize (Elimination.Chart.W B) a F) → Exists fun (H : Elimination.Scales.First (Elimination.Chart.W B) F) => And (Eq (Elimination.Scales.First.order H) a) (Ne (Elimination.Scales.First.coeff H (Elimination.Box.b (Elimination.Chart.box B))) (0 : Real))
  t67 : ∀ (B : Elimination.Chart) (a : Flags.Exponent (Elimination.Chart.n B)), Elimination.Chart.Unit B (Elimination.Scales.monomial (Elimination.Chart.W B) a) a
  t68 : ∀ (B : Elimination.Chart) (σ : Nat → Nat) (hs : StrictMono σ), Elimination.Chart.Compatible B (Elimination.Chart.sub B σ hs) (Elimination.Box.Change.subseq (Elimination.Chart.box B) σ hs)
  t69 : ∀ {D : Elimination.Chart} {S : Elimination.Box} {F : Elimination.Box.Scalar S} {A : Elimination.Box.Axis S} {m : Nat} {C : Elimination.Box.Axis.Contacts A F m} (R : Elimination.Box.Change (Elimination.Box.Axis.rest A) (Elimination.Chart.box D)), Elimination.Chart.Monomial D (comp (Elimination.Contact.H C) (Elimination.Box.Change.map R)) → (∀ (a : Flags.Exponent (Elimination.Chart.n D)), Elimination.Chart.Unit D (comp (Elimination.Contact.H C) (Elimination.Box.Change.map R)) a → Elimination.Scales.Asymptotic (Elimination.Chart.W D) (Elimination.Scales.normalize (Elimination.Chart.W D) a (comp (Elimination.Contact.H C) (Elimination.Box.Change.map R)))) → Exists fun (I : Elimination.Box.Axis.CentreImage C (Elimination.Chart.box D)) => And (Eq (Elimination.Box.Axis.CentreImage.σ I) (Elimination.Box.Change.σ R)) (And (Eq (Elimination.Box.Axis.CentreImage.forward I) (Elimination.Box.Change.map R)) (Exists fun (a : Flags.Exponent (Elimination.Chart.n D)) => Eq (Elimination.Box.Axis.CentreImage.width I) (Elimination.Scales.monomial (Elimination.Chart.W D) a)))
  t70 : ∀ {B : Elimination.Chart} {F : Elimination.Chart.Scalar B}, Elimination.Box.Stable (Elimination.Chart.box B) F → Elimination.Chart.Monomial B F
  t71 : ∀ {ι : Type} {s : Filter ι} {m : Nat} {P : Type} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] {l : Filter P} {f : Prod P Real → Real} {t : Real} (C : Elimination.Contact l f t m) {p : ι → P} {r u : ι → Real} {v M : Real}, Filter.Tendsto p s l → Filter.Tendsto r s (nhds (0 : Real)) → Filter.Eventually (fun (i : ι) => Ne (r i) (0 : Real)) s → Filter.Tendsto u s (nhds v) → Filter.Eventually (fun (i : ι) => LE.le (HDiv.hDiv (Elimination.Contact.H C (p i)) (HPow.hPow (r i) (HMul.hMul (2 : Nat) (Nat.factorial m)))) M) s → Exists fun (B : Real) => Filter.Eventually (fun (i : ι) => LE.le (abs (Elimination.Contact.divided C (p i) (r i) (u i))) B) s
  t72 : ∀ {P : Type} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] {ι : Type} {l : Filter P} {s : Filter ι} {f : Prod P Real → Real} {t : Real} {m : Nat} (C : Elimination.Contact l f t m) {p : ι → P} {r u : ι → Real} {v : Real} {c : Nat → Real}, Filter.Tendsto p s l → Filter.Tendsto r s (nhds (0 : Real)) → Filter.Eventually (fun (i : ι) => Ne (r i) (0 : Real)) s → Filter.Tendsto u s (nhds v) → (∀ (j : Nat), LT.lt j (HSub.hSub m (1 : Nat)) → Filter.Tendsto (fun (i : ι) => Elimination.quotients m (Elimination.Contact.coeff C (p i)) (r i) j) s (nhds (c j))) → Filter.Tendsto (fun (i : ι) => Elimination.Contact.divided C (p i) (r i) (u i)) s (nhds (Polynomial.eval v (Elimination.leading m (Elimination.Contact.g C) c)))
  t73 : ∀ {P : Type} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] {l : Filter P} {f : Prod P Real → Real} {t : Real} {m : Nat} (C : Elimination.Contact l f t m) {p : Nat → P} {r : Nat → Real} {G : Real → Real} {u κ B : Real}, Filter.Tendsto p Filter.atTop l → Filter.Tendsto r Filter.atTop (nhds (0 : Real)) → LT.lt (0 : Real) κ → Filter.Eventually (fun (i : Nat) => And (LE.le κ (HDiv.hDiv (Elimination.Contact.H C (p i)) (HPow.hPow (r i) (HMul.hMul (2 : Nat) (Nat.factorial m))))) (LE.le (HDiv.hDiv (Elimination.Contact.H C (p i)) (HPow.hPow (r i) (HMul.hMul (2 : Nat) (Nat.factorial m)))) B)) Filter.atTop → Filter.Eventually (fun (v : Real) => Filter.Tendsto (fun (i : Nat) => Elimination.Contact.divided C (p i) (r i) v) Filter.atTop (nhds (G v))) (nhds u) → LT.lt (analyticOrderAt G u) (Nat.cast m)
  t74 : ∀ {ι : Type} [inst : Fintype ι] {a : Nat → ι → Real} (C : Elimination.Flagged a), Elimination.Scales.Exponential (Elimination.Flagged.weights C)
  t75 : ∀ {ι : Type} [inst : Fintype ι] {a : Nat → ι → Real} (self : Elimination.Flagged a), LE.le (Flags.Frame.scales (Elimination.Flagged.first self)) (Flags.Frame.dependent (Elimination.Flagged.frame self))
  t76 : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f g : ι → E}, Elimination.Floor.Moderate D f → Elimination.Floor.Moderate D g → Elimination.Floor.Moderate D fun (i : ι) => HAdd.hAdd (f i) (g i)
  t77 : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} {F : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedAddCommGroup F] {f : ι → E} [inst_2 : NormedSpace Real E] [inst_3 : NormedSpace Real F] {A : ι → ContinuousLinearMap (RingHom.id Real) E F}, Elimination.Floor.Moderate D A → Elimination.Floor.Moderate D f → Elimination.Floor.Moderate D fun (i : ι) => DFunLike.coe (A i) (f i)
  t78 : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f g : ι → E}, Elimination.Floor.Moderate D f → Filter.EventuallyEq l f g → Elimination.Floor.Moderate D g
  t79 : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E}, Elimination.Floor.Moderate D f → Elimination.Floor.Moderate D fun (i : ι) => Norm.norm (f i)
  t80 : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} {F : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedAddCommGroup F] {f : ι → E} {g : ι → F}, Elimination.Floor.Moderate D f → Filter.Eventually (fun (i : ι) => LE.le (Norm.norm (g i)) (Norm.norm (f i))) l → Elimination.Floor.Moderate D g
  t81 : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} {F : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedAddCommGroup F] {f : ι → E} {g : ι → F}, Elimination.Floor.Moderate D f → Elimination.Floor.Moderate D g → Elimination.Floor.Moderate D fun (i : ι) => (Prod.mk (f i) (g i))
  t82 : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} {F : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedAddCommGroup F] {f : ι → E} {H : Type} [inst_2 : NormedAddCommGroup H] {g : ι → F} {z : ι → H}, Elimination.Floor.Moderate D f → Elimination.Floor.Moderate D g → Filter.Eventually (fun (i : ι) => LE.le (Norm.norm (z i)) (HMul.hMul (Norm.norm (f i)) (Norm.norm (g i)))) l → Elimination.Floor.Moderate D z
  t83 : ∀ {ι : Type} {l : Filter ι} {D L : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E}, Elimination.Floor.Moderate L f → Elimination.Floor.Visible D (Elimination.Floor.r L) → Elimination.Floor.Moderate D f
  t84 : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f g : ι → E}, Elimination.Floor.Negligible D f → Filter.EventuallyEq l f g → Elimination.Floor.Negligible D g
  t85 : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {f g : ι → Real}, Elimination.Floor.Negligible D f → Elimination.Floor.Visible D g → Elimination.Floor.Negligible D fun (i : ι) => HDiv.hDiv (f i) (g i)
  t86 : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {u v w : ι → Real}, Elimination.Floor.Negligible D u → Elimination.Floor.Visible D v → Filter.Eventually (fun (i : ι) => Eq (u i) (HMul.hMul (v i) (w i))) l → Elimination.Floor.Negligible D w
  t87 : ∀ {ι : Type} {l : Filter ι} {E : Type} [inst : NormedAddCommGroup E] {D : Elimination.Floor l} {f : ι → E}, Elimination.Floor.Negligible D f → ∀ (N : Real), Asymptotics.IsLittleO l f fun (i : ι) => HPow.hPow (Elimination.Floor.r D i) N
  t88 : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} {F : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedAddCommGroup F] {f : ι → E} {H : Type} [inst_2 : NormedAddCommGroup H] {g : ι → F} {z : ι → H}, Elimination.Floor.Negligible D f → Elimination.Floor.Moderate D g → Filter.Eventually (fun (i : ι) => LE.le (Norm.norm (z i)) (HMul.hMul (Norm.norm (f i)) (Norm.norm (g i)))) l → Elimination.Floor.Negligible D z
  t89 : ∀ {ι : Type} {κ : Type} {l : Filter ι} {k : Filter κ} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E} {s : κ → ι}, Elimination.Floor.Negligible D f → ∀ (hs : Filter.Tendsto s k l), Elimination.Floor.Negligible (Elimination.Floor.pull D hs) (comp f s)
  t90 : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {f : ι → Real}, Elimination.Floor.Negligible D f → Filter.Tendsto f l (nhds (0 : Real))
  t91 : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f g : ι → E}, Elimination.Floor.Visible D f → Filter.EventuallyEq l f g → Elimination.Floor.Visible D g
  t92 : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {u v w : ι → Real}, Elimination.Floor.Visible D u → Elimination.Floor.Moderate D v → Filter.Eventually (fun (i : ι) => Eq (u i) (HMul.hMul (v i) (w i))) l → Elimination.Floor.Visible D w
  t93 : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {f : ι → Real}, Elimination.Floor.Visible D f → Elimination.Floor.Moderate D fun (i : ι) => Inv.inv (f i)
  t94 : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {u v : ι → Real}, Elimination.Floor.Visible D u → Elimination.Floor.Visible D v → Elimination.Floor.Visible D fun (i : ι) => HMul.hMul (u i) (v i)
  t95 : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E}, Elimination.Floor.Visible D f → Filter.Eventually (fun (i : ι) => Ne (f i) (0 : E)) l
  t96 : ∀ {ι : Type} {l : Filter ι} {E : Type} [inst : NormedAddCommGroup E] {D : Elimination.Floor l} {f : ι → E} [Filter.NeBot l], Elimination.Floor.Visible D f → Not (Elimination.Floor.Negligible D f)
  t97 : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f g : ι → E}, Elimination.Floor.Visible D f → Filter.Eventually (fun (i : ι) => LE.le (Norm.norm (f i)) (Norm.norm (g i))) l → Elimination.Floor.Visible D g
  t98 : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {u : ι → Real} {n : Nat}, (Elimination.Floor.Visible D fun (i : ι) => HPow.hPow (u i) n) → LT.lt (0 : Nat) n → Filter.Tendsto u l (nhds (0 : Real)) → Elimination.Floor.Visible D u
  t99 : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {u v : ι → Real}, Elimination.Floor.Visible D v → ∀ {c : Real}, Filter.Tendsto (fun (i : ι) => HDiv.hDiv (u i) (v i)) l (nhds c) → Ne c (0 : Real) → Elimination.Floor.Visible D u
  t100 : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {f : ι → Real}, Elimination.Floor.Visible D f → ∀ (k : Nat), Elimination.Floor.Visible D fun (i : ι) => HPow.hPow (f i) k
  t101 : ∀ {ι : Type} {κ : Type} {l : Filter ι} {k : Filter κ} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E} {s : κ → ι}, Elimination.Floor.Visible D f → ∀ (hs : Filter.Tendsto s k l), Elimination.Floor.Visible (Elimination.Floor.pull D hs) (comp f s)
  t102 : ∀ {ι : Type} {l : Filter ι} {D L : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E}, Elimination.Floor.Visible L f → Elimination.Floor.Visible D (Elimination.Floor.r L) → Elimination.Floor.Visible D f
  t103 : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] (c : E), Elimination.Floor.Moderate D fun (x : ι) => c
  t104 : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E} {B : Real}, Filter.Eventually (fun (i : ι) => LE.le (Norm.norm (f i)) B) l → Elimination.Floor.Moderate D f
  t105 : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E} {v : E}, Filter.Tendsto f l (nhds v) → Elimination.Floor.Moderate D f
  t106 : ∀ {ι : Type} {l : Filter ι} {E : Type} [inst : NormedAddCommGroup E] {D : Elimination.Floor l} {f : ι → E}, Iff (Elimination.Floor.Negligible D f) (∀ (N : Real), LT.lt (0 : Real) N → Asymptotics.IsLittleO l f fun (i : ι) => HPow.hPow (Elimination.Floor.r D i) N)
  t107 : ∀ {ι : Type} {l : Filter ι} (D : Elimination.Floor l), Filter.Eventually (fun (i : ι) => And (LT.lt (0 : Real) (Elimination.Floor.r D i)) (LE.le (Elimination.Floor.r D i) (1 : Real))) l
  t108 : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E} {v : E}, Filter.Tendsto f l (nhds v) → Ne v (0 : E) → Elimination.Floor.Visible D f
  t109 : ∀ {ι : Type} {l : Filter ι} (D : Elimination.Floor l), Elimination.Floor.Visible D (Elimination.Floor.r D)
  t110 : ∀ {ι : Type} {l : Filter ι} {L : Elimination.Floor l} {f : ι → Real} {n : Nat} {u : Real}, Filter.Tendsto (fun (i : ι) => HDiv.hDiv (f i) (HPow.hPow (Elimination.Floor.r L i) n)) l (nhds u) → Elimination.Floor.Within L n f
  t111 : ∀ {P E : Type} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [FiniteDimensional Real P] [inst_3 : NormedAddCommGroup E] [inst_4 : NormedSpace Real E] [inst_5 : FiniteDimensional Real E] {F : Prod P E → E} {U : Set P} {A : ContinuousLinearMap (RingHom.id Real) E E} {x : E} {r : Real} (B : Elimination.RootBox U F A x r), Sheet U (SProd.sprod U (Metric.closedBall x r)) F (Elimination.RootBox.root B)
  t112 : ∀ {B : Elimination.Box} {n : Nat} {D : Elimination.Scales B n} {F : Elimination.Box.Scalar B}, Elimination.Scales.Asymptotic D F → Elimination.Box.BoundedValues B F → Exists fun (g : Elimination.Box.Y B → Real) => And (AnalyticAt Real g (Elimination.Box.b B)) (Elimination.Box.Converges B F g)
  t113 : ∀ {B : Elimination.Box} {n : Nat} {W : Elimination.Scales B n} {F : Elimination.Box.Scalar B}, Elimination.Scales.Differentiated W F → Filter.Eventually (fun (q : Prod (Elimination.Box.X B) (Elimination.Box.Y B)) => AnalyticAt Real F q) (Elimination.Box.ranges B)
  t114 : ∀ {B : Elimination.Box} {n : Nat} {W : Elimination.Scales B n} {F : Elimination.Box.Scalar B}, Elimination.Scales.Differentiated W F → Elimination.Scales.Asymptotic W F
  t115 : ∀ {B : Elimination.Box} {n : Nat} {W : Elimination.Scales B n} {F : Elimination.Box.Scalar B}, Elimination.Scales.Differentiated W F → Elimination.Box.BoundedValues B F → Exists fun (g : Elimination.Box.Y B → Real) => And (Elimination.Box.Converges B F g) (Elimination.Box.Limits B F g)
  t116 : ∀ {B : Elimination.Box} {n : Nat} {W : Elimination.Scales B n} {F : Elimination.Box.Scalar B}, Elimination.Scales.Differentiated W F → ∀ {g : Elimination.Box.Y B → Real}, AnalyticAt Real g (Elimination.Box.b B) → Elimination.Box.Converges B F g → Elimination.Box.Limits B F g
  t117 : ∀ {B : Elimination.Box} {n : Nat} {D : Elimination.Scales B n} {F : Elimination.Box.Scalar B} (self : Elimination.Scales.First D F), AnalyticAt Real (Elimination.Scales.First.coeff self) (Elimination.Box.b B)
  t118 : ∀ {B : Elimination.Box} {n : Nat} {D : Elimination.Scales B n} {F : Elimination.Box.Scalar B} (H : Elimination.Scales.First D F), LT.lt (0 : Flags.Exponent n) (Elimination.Scales.First.order H) → Elimination.Box.Small B F
  t119 : ∀ {B : Elimination.Box} {n : Nat} {D : Elimination.Scales B n} {f g : Elimination.Box.Scalar B}, Elimination.Scales.Regular D f → Elimination.Scales.Regular D g → Elimination.Scales.Regular D (HAdd.hAdd f g)
  t120 : ∀ {B : Elimination.Box} {n : Nat} {D : Elimination.Scales B n} {f g : Elimination.Box.Scalar B}, Elimination.Scales.Regular D f → Filter.EventuallyEq (Elimination.Box.nearby B) f g → Elimination.Scales.Regular D g
  t121 : ∀ {B : Elimination.Box} {n : Nat} {D : Elimination.Scales B n} {f g : Elimination.Box.Scalar B}, Elimination.Scales.Regular D f → Elimination.Scales.Regular D g → Elimination.Scales.Regular D (HMul.hMul f g)
  t122 : ∀ {B : Elimination.Box} {n : Nat} {D : Elimination.Scales B n} {f : Elimination.Box.Scalar B}, Elimination.Scales.Regular D f → Elimination.Scales.Regular D (Neg.neg f)
  t123 : ∀ {B : Elimination.Box} {n : Nat} {D : Elimination.Scales B n} {f : Elimination.Box.Scalar B}, Elimination.Scales.Regular D f → ∀ (a : Flags.Exponent n), Elimination.Scales.Regular D (Elimination.Scales.normalize D a f)
  t124 : ∀ {B : Elimination.Box} {n : Nat} {D : Elimination.Scales B n} {f : Elimination.Box.Scalar B}, Elimination.Scales.Regular D f → ∀ (c : Real), Elimination.Scales.Regular D (HSMul.hSMul c f)
  t125 : ∀ {B : Elimination.Box} {n : Nat} {D : Elimination.Scales B n} {f g : Elimination.Box.Scalar B}, Elimination.Scales.Regular D f → Elimination.Scales.Regular D g → Elimination.Scales.Regular D (HSub.hSub f g)
  t126 : ∀ {B : Elimination.Box} {n : Nat} {D : Elimination.Scales B n} {J : Type} {F : J → Elimination.Box.Scalar B} (s : Finset J), (∀ (i : J), Membership.mem s i → Elimination.Scales.Regular D (F i)) → Elimination.Scales.Regular D (Finset.sum s fun (i : J) => F i)
  t127 : ∀ {B : Elimination.Box} {I : Type} [inst : Fintype I] {J : Type} [inst_1 : Fintype J] (e : I → J), AnalyticAt Real (Elimination.Scales.restrict e) (Prod.mk (Elimination.Box.b B) ((0 : J → Real)))
  t128 : ∀ {B : Elimination.Box} {n : Nat} {D E : Elimination.Scales B n}, Eq (Elimination.Scales.Z D) (Elimination.Scales.Z E) → Eq (Elimination.Scales.seeds D) (Elimination.Scales.seeds E) → Eq D E
  t129 : ∀ {B : Elimination.Box} {n : Nat} {D : Elimination.Scales B n} {f : Elimination.Box.Scalar B}, Elimination.Scales.Exponential D → LT.lt (0 : Nat) n → Elimination.Scales.Regular D f → Not (Elimination.Box.Isolated B f)
  t130 : ∀ {B : Elimination.Box} {n : Nat} (D : Elimination.Scales B n) {P : Type} {I : Type} [inst : Fintype P] [inst_1 : Fintype I] (A : Flags.Generated.Generators n P I) {F : P → Flags.Generated.Space (Elimination.Box.Y B) I Real → Real} (T : Flags.Generated.Expansion (Elimination.Box.b B) F), Ne (Flags.Generated.Expansion.array T A) (0 : Flags.Series n (Flags.AnalyticGerm Real Real (Elimination.Box.b B))) → Nonempty (Elimination.Scales.First D (Elimination.Scales.generated D A F))
  t131 : ∀ {B : Elimination.Box} {n : Nat} (D : Elimination.Scales B n) {P : Type} {I : Type} [inst : Fintype P] (A : Flags.Generated.Generators n P I) (F : P → Flags.Generated.Space (Elimination.Box.Y B) I Real → Real) (a : Flags.Exponent n), Eq (Elimination.Scales.normalize D a (Elimination.Scales.generated D A F)) fun (q : Prod (Elimination.Box.X B) (Elimination.Box.Y B)) => HMul.hMul (DFunLike.coe (Elimination.Scales.character D) (DFunLike.coe Multiplicative.ofAdd (Neg.neg a)) q) (Flags.Generated.Generators.read A (Elimination.Scales.character D) F (Prod.snd q) q)
  t132 : ∀ {B : Elimination.Box} {n : Nat} (D : Elimination.Scales B n) {I : Type} [inst : Fintype I] {s : I → Flags.Exponent n}, (∀ (i : I), LT.lt (0 : Flags.Exponent n) (s i)) → ∀ {f : Flags.Generated.Space (Elimination.Box.Y B) I Real → Real}, AnalyticAt Real f (Prod.mk (Elimination.Box.b B) ((0 : I → Real))) → Elimination.Scales.Regular D (comp f (Elimination.Scales.args D s))
  t133 : ∀ {B : Elimination.Box} {n : Nat} (D : Elimination.Scales B n) (c : Real), Elimination.Scales.Regular D fun (x : Prod (Elimination.Box.X B) (Elimination.Box.Y B)) => c
  t134 : ∀ {B : Elimination.Box} {n : Nat} (D : Elimination.Scales B n) (d : Flags.Exponent n), Elimination.Scales.Regular D (Elimination.Scales.monomial D d)
  t135 : ∀ {B : Elimination.Box} {n : Nat} (D : Elimination.Scales B n) {f : Elimination.Box.Y B → Real}, AnalyticAt Real f (Elimination.Box.b B) → Elimination.Scales.Regular D fun (q : Prod (Elimination.Box.X B) (Elimination.Box.Y B)) => f (Prod.snd q)
  t136 : ∀ {B : Elimination.Box} {n : Nat} (D : Elimination.Scales B n) (a : Flags.Exponent n) (F : Elimination.Box.Scalar B), Elimination.Box.SameZeros B F (Elimination.Scales.normalize D a F)
  t137 : ∀ {z : Real} {f : Real → Real}, AnalyticAt Real f z → ∀ (k : Nat), AnalyticAt Real (iteratedDeriv k f) z
  t138 : ∀ {P : Type} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] {f : Prod P Real → Real} {q : Prod P Real}, AnalyticAt Real f q → ∀ (k : Nat), AnalyticAt Real (Elimination.vertical f k) q
  t139 : ∀ {E : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {f : E → Real} {b : E}, AnalyticAt Real f b → ∀ (k : Nat) (v : E), AnalyticAt Real (Elimination.axial f k v) b
  t140 : ∀ {E : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {f : E → Real} {b : E}, AnalyticAt Real f b → ∀ (k : Nat) (v : E), HasDerivAt (fun (t : Real) => Elimination.axial f k v (HAdd.hAdd b (HSMul.hSMul t v))) (Elimination.axial f (HAdd.hAdd k (1 : Nat)) v b) (0 : Real)
  t141 : ∀ {E : Type} [inst : AddCommGroup E] [inst_1 : Module Real E] (f : E → Real) (v b : E), Eq (Elimination.axial f (0 : Nat) v b) (f b)
  t142 : ∀ {m j : Nat} {c : Nat → Real} {B : Real}, LT.lt j (HSub.hSub m (1 : Nat)) → LE.le (Elimination.mass m c) B → LE.le (abs (c j)) (Max.max (1 : Real) B)
  t143 : ∀ {P : Type} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] {l : Filter P} {f : Prod P Real → Real} {t : Real} {m : Nat}, LT.lt (0 : Nat) m → ∀ {c : Real}, Ne c (0 : Real) → Filter.Eventually (fun (q : Prod P Real) => AnalyticAt Real f q) (SProd.sprod l (nhds t)) → Filter.Tendsto (Elimination.vertical f m) (SProd.sprod l (nhds t)) (nhds c) → Filter.Tendsto (Elimination.vertical f (HSub.hSub m (1 : Nat))) (SProd.sprod l (nhds t)) (nhds (0 : Real)) → Nonempty (Elimination.Coordinate l (Elimination.vertical f (HSub.hSub m (1 : Nat))) t)
  t144 : ∀ {P : Type} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] {l : Filter P} {f : Prod P Real → Real} {t : Real} {m : Nat}, LE.le (2 : Nat) m → ∀ {g : Real}, Ne g (0 : Real) → Filter.Eventually (fun (q : Prod P Real) => AnalyticAt Real f q) (SProd.sprod l (nhds t)) → Filter.Tendsto (Elimination.vertical f m) (SProd.sprod l (nhds t)) (nhds g) → (∀ (j : Nat), LT.lt j m → Filter.Tendsto (Elimination.vertical f j) (SProd.sprod l (nhds t)) (nhds (0 : Real))) → Nonempty (Elimination.Contact l f t m)
  t145 : ∀ {ι : Type} [inst : Fintype ι] {a : Nat → ι → Real} {Y : Type} [inst_1 : NormedAddCommGroup Y] {q : (ι → Real) → Y}, Continuous q → Filter.Tendsto (fun (i : Nat) => Norm.norm (q (a i))) Filter.atTop Filter.atTop → Nonempty (Elimination.Flagged a)
  t146 : ∀ (m : Nat) (c : Nat → Real) (s : Real), Eq (Elimination.mass m (Elimination.quotients m c s)) (HDiv.hDiv (Elimination.mass m c) (HPow.hPow s (HMul.hMul (2 : Nat) (Nat.factorial m))))
  t147 : ∀ {m j : Nat} {c : Nat → Real}, LT.lt j (HSub.hSub m (1 : Nat)) → LE.le (HPow.hPow (abs (c j)) (Elimination.power m j)) (Elimination.mass m c)
  t148 : ∀ {E : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {f g : E → E} {x : E} {A : ContinuousLinearMap (RingHom.id Real) E E} {σ M B ε : Real}, LT.lt (0 : Real) σ → Injective (DFunLike.coe A) → Eq (ContinuousLinearMap.comp A (fderiv Real f x)) (ContinuousLinearMap.id Real E) → LE.le (Norm.norm A) M → LE.le (0 : Real) B → (∀ (y : E), Membership.mem (Metric.closedBall x σ) y → And (ContDiffAt Real (2 : WithTop ENat) f y) (LE.le (Norm.norm (iteratedFDeriv Real (2 : Nat) f y)) B)) → (∀ (y : E), Membership.mem (Metric.closedBall x σ) y → And (DifferentiableAt Real g y) (LE.le (Norm.norm (HSub.hSub (fderiv Real g y) (fderiv Real f y))) ε)) → LE.le (HMul.hMul M (HAdd.hAdd (HMul.hMul B σ) ε)) (1 / 2 : Real) → Elimination.Newton g A x σ
  t149 : ∀ {P : Type} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] {f : Prod P Real → Real} {m : Nat} {q : Prod P Real}, DifferentiableAt Real (Elimination.vertical f m) q → Eq (Elimination.vertical f (HAdd.hAdd m (1 : Nat)) q) (DFunLike.coe (fderiv Real (Elimination.vertical f m) q) (Prod.mk ((0 : P)) ((1 : Real))))
  t150 : ∀ {P : Type} (f : Prod P Real → Real), Eq (Elimination.vertical f (0 : Nat)) f
  t151 : ∀ {X : Type} {l : Filter X} {f c : X → Complex}, Expansion.Approaches l f c → Expansion.Bounded l c → Expansion.Bounded l f
  t152 : ∀ {X : Type} {l : Filter X} {V : X → Real} {f : X → Complex}, Expansion.Bounded l f → Filter.Eventually (fun (x : X) => LE.le (0 : Real) (V x)) l → Expansion.Subexponential l V f
  t153 : ∀ {ι : Type} {A : Type} [inst : Zero A] (C : Expansion.Chart ι A), Expansion.Chart.AllOrders C → ∀ {i : ι}, Expansion.Chart.ZeroAt C i → ∀ (S : Maximum.Setting), DifferentiableOn Complex (Maximum.Setting.G S) (Maximum.Setting.Ω S) → Eq (Maximum.Setting.q S) (0 : Nat) → IsPreconnected (Maximum.Setting.Ω S) → Filter.Eventually (fun (u : Real) => And (Eq (Maximum.Setting.G S (Complex.ofReal u)) (Expansion.Level.G (Expansion.Chart.level C i) (Complex.ofReal u))) (LE.le (Complex.re (Maximum.Setting.L S (Complex.ofReal u))) (HAdd.hAdd (Expansion.Level.scale (Expansion.Chart.level C i) u) (1 : Real)))) Filter.atTop → ∀ {a : Real}, LE.le (0 : Real) a → (∀ (w : Complex), Membership.mem (frontier (Maximum.Setting.Ω S)) w → LE.le (Complex.re (Maximum.Setting.L S w)) a) → (Exists fun (z : Complex) => And (Membership.mem (Maximum.Setting.Ω S) z) (LT.lt a (Complex.re (Maximum.Setting.L S z)))) → EqOn (Maximum.Setting.G S) (fun (x : Complex) => (0 : Complex)) (Maximum.Setting.Ω S)
  t154 : ∀ {X : Type} {l : Filter X} {V : X → Real} {g S Z W : X → Complex}, Filter.Tendsto V l Filter.atTop → (Expansion.Decays l V fun (x : X) => HSub.hSub (HMul.hMul (Complex.exp (Z x)) (g x)) (S x)) → Expansion.Decays l V (HSub.hSub W Z) → Expansion.Subexponential l V S → Expansion.Decays l V fun (x : X) => HSub.hSub (HMul.hMul (Complex.exp (W x)) (g x)) (S x)
  t155 : ∀ {X : Type} {l : Filter X} {V : X → Real} {f : X → Complex}, Expansion.Decays l V f → Filter.Tendsto V l Filter.atTop → Expansion.Decays l V fun (x : X) => HSub.hSub (Complex.exp (f x)) (1 : Complex)
  t156 : ∀ {X : Type} {l : Filter X} {V : X → Real} {f : X → Complex}, Expansion.Decays l V f → Filter.Tendsto V l Filter.atTop → Filter.Tendsto f l (nhds (0 : Complex))
  t157 : ∀ {f : Complex → Complex} {s : Complex} {x d : Real} {k : Nat} {K ε : Real}, Flags.Estimate f s x d k K ε → AnalyticAt Complex f s
  t158 : ∀ {f : Complex → Complex} {s : Complex} {x d : Real} {k : Nat} {K ε : Real}, Flags.Estimate f s x d k K ε → LE.le (Norm.norm (HSub.hSub (deriv f s) (Complex.ofReal d))) (HMul.hMul ε d)
  t159 : ∀ {f : Complex → Complex} {s : Complex} {x d : Real} {k : Nat} {K ε : Real}, Flags.Estimate f s x d k K ε → LE.le (Norm.norm (iteratedDeriv k f s)) (HMul.hMul (HMul.hMul K x) (HPow.hPow (Real.log x) (HMul.hMul (2 : Nat) k)))
  t160 : ∀ {f : Complex → Complex} {s : Complex} {x d : Real} {k : Nat} {K ε : Real}, Flags.Estimate f s x d k K ε → LE.le (1 : Real) x
  t161 : ∀ {f : Complex → Complex} {s : Complex} {x d : Real} {k : Nat} {K ε : Real}, Flags.Estimate f s x d k K ε → LE.le (abs (HSub.hSub (Complex.im (f s)) (HMul.hMul (Complex.im s) d))) (HMul.hMul ε (HMul.hMul (abs (Complex.im s)) d))
  t162 : ∀ {f : Complex → Complex} {s : Complex} {x d : Real} {k : Nat} {K ε : Real}, Flags.Estimate f s x d k K ε → LE.le (abs (HSub.hSub (Complex.re (f s)) x)) ε
  t163 : ∀ {f : Complex → Complex} {s : Complex} {x d : Real} {k : Nat} {K ε : Real}, Flags.Estimate f s x d k K ε → LE.le (HDiv.hDiv x (2 : Real)) d
  t164 : ∀ {n : Nat} (a b : Real) (x y : Flags.Exponent n), Eq (Flags.Exponent.cons (HAdd.hAdd a b) (HAdd.hAdd x y)) (HAdd.hAdd (Flags.Exponent.cons a x) (Flags.Exponent.cons b y))
  t165 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α}, Flags.Frame.Decided f l → Flags.Frame.HeightOrder f l
  t166 : ∀ {α : Type} {f g : Flags.Frame α} {x : α → Real}, Flags.Frame.Extends f g x → LE.le (Finset.card (Flags.Frame.coords g)) (HAdd.hAdd (Finset.card (Flags.Frame.coords f)) (1 : Nat))
  t167 : ∀ {α : Type} {f g : Flags.Frame α} {x : α → Real}, Flags.Frame.Extends f g x → LE.le (Flags.Frame.dependent f) (Flags.Frame.dependent g)
  t168 : ∀ {α : Type} {f g : Flags.Frame α} {x : α → Real}, Flags.Frame.Extends f g x → Membership.mem (Submodule.span Real (SetLike.coe (Flags.Frame.nodes g))) x
  t169 : ∀ {α : Type} {f g : Flags.Frame α} {x : α → Real}, Flags.Frame.Extends f g x → ∀ (P : Submodule Real (α → Real)), (∀ (y : α → Real), Membership.mem (Flags.Frame.nodes f) y → Membership.mem P y) → Membership.mem P x → (∀ (y : α → Real), Membership.mem (Flags.Frame.dependent g) y → Membership.mem P y → Membership.mem P (Flags.log y)) → ∀ (y : α → Real), Membership.mem (Flags.Frame.nodes g) y → Membership.mem P y
  t170 : ∀ {α : Type} {f g : Flags.Frame α} {x : α → Real}, Flags.Frame.Extends f g x → LE.le (Flags.Frame.free f) (Flags.Frame.free g)
  t171 : ∀ {α : Type} {f g : Flags.Frame α} {x : α → Real}, Flags.Frame.Extends f g x → LE.le (Flags.Frame.ordinary f) (Flags.Frame.ordinary g)
  t172 : ∀ {α : Type} {f g : Flags.Frame α} {x : α → Real}, Flags.Frame.Extends f g x → LE.le (Flags.Frame.scales f) (Flags.Frame.scales g)
  t173 : ∀ {α : Type} {f : Flags.Frame α} {u : Ultrafilter α}, Flags.Frame.Saturated f (Ultrafilter.toFilter u) → Flags.Frame.Valid f (Ultrafilter.toFilter u) → Flags.Records (Ultrafilter.toFilter u) fun (k : Filter α) => Filter.NeBot k → And (Flags.Frame.Saturated f k) (Flags.Frame.Decided f k)
  t174 : ∀ {α : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α}, Flags.Frame.Valid f l → Flags.Frame.Saturated f l → Flags.Frame.Decided f l → Finset.Nonempty (Flags.Frame.scales f) → Exists fun (n : Nat) => Nonempty (Flags.Layout f l n)
  t175 : ∀ {α : Type} {f : Flags.Frame α} (a : Nat → α) (x : α → Real), Flags.Frame.Valid f (Filter.map a Filter.atTop) → Flags.Frame.Saturated f (Filter.map a Filter.atTop) → Flags.Frame.HeightOrder f (Filter.map a Filter.atTop) → Exists fun (σ : Nat → Nat) => Exists fun (g : Flags.Frame α) => And (StrictMono σ) (And (Flags.Frame.Extends f g x) (have l := Filter.map (comp a σ) Filter.atTop; And (Flags.Frame.Valid g l) (And (Flags.Frame.Saturated g l) (Flags.Frame.Decided g l))))
  t176 : ∀ {K : Type} {E : Type} {P : Type} {I : Type} [inst : RCLike K] [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace K E] [inst_3 : Fintype I] {b : E} {F : P → Flags.Generated.Space E I K → K} (T : Flags.Generated.Expansion b F) {y : E}, Membership.mem (Metric.ball b (Flags.Generated.Expansion.radius T)) y → ∀ (u : Prod P (List I)), LE.le (HMul.hMul (Norm.norm (Flags.Generated.Expansion.raw T u y)) (HPow.hPow (Flags.Generated.Expansion.radius T) (List.length (Prod.snd u)))) (Flags.Generated.Expansion.bound T u)
  t177 : ∀ {K : Type} {E : Type} {P : Type} {I : Type} [inst : RCLike K] [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace K E] [inst_3 : Fintype I] {b : E} {F : P → Flags.Generated.Space E I K → K} (T : Flags.Generated.Expansion b F) (u : Prod P (List I)), LE.le (0 : Real) (Flags.Generated.Expansion.bound T u)
  t178 : ∀ {K : Type} {E : Type} {P : Type} {I : Type} {α : Type} [inst : RCLike K] [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace K E] [inst_3 : Fintype P] [inst_4 : Fintype I] {n : Nat} {b : E} {F : P → Flags.Generated.Space E I K → K} (T : Flags.Generated.Expansion b F) (A : Flags.Generated.Generators n P I) (χ : MonoidHom (Multiplicative (Flags.Exponent n)) (α → K)) [NormedSpace Real E] {l : Filter α} {a : Flags.Exponent n} {ord : α → E} {y : E}, (∀ (e : Flags.Exponent n), LT.lt (0 : Flags.Exponent n) e → Filter.Tendsto (DFunLike.coe χ (DFunLike.coe Multiplicative.ofAdd e)) l (nhds (0 : K))) → Membership.mem (Metric.ball b (Flags.Generated.Expansion.radius T)) y → Filter.Tendsto ord l (nhds y) → (∀ (e : Flags.Exponent n), LT.lt e a → Eq (Flags.Series.coeff (Flags.Generated.Expansion.array T A) e) (0 : Flags.AnalyticGerm K K b)) → Filter.Tendsto (fun (t : α) => HMul.hMul (DFunLike.coe χ (DFunLike.coe Multiplicative.ofAdd (Neg.neg a)) t) (Flags.Generated.Generators.read A χ F (ord t) t)) l (nhds (Flags.Generated.Expansion.coeff T A a y))
  t179 : ∀ {K : Type} {E : Type} {P : Type} {I : Type} [inst : RCLike K] [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace K E] [Fintype P] [inst_4 : Fintype I] {b : E} {F : P → Flags.Generated.Space E I K → K} (T : Flags.Generated.Expansion b F), Summable (Flags.Generated.Expansion.bound T)
  t180 : ∀ {K : Type} {E : Type} {P : Type} {I : Type} {α : Type} [inst : RCLike K] [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace K E] [inst_3 : Fintype P] [inst_4 : Fintype I] {n : Nat} {b : E} {F : P → Flags.Generated.Space E I K → K} (T : Flags.Generated.Expansion b F) (A : Flags.Generated.Generators n P I) (χ : MonoidHom (Multiplicative (Flags.Exponent n)) (α → K)) {t : α} {y : E}, Membership.mem (Metric.ball b (Flags.Generated.Expansion.radius T)) y → LE.le (Norm.norm (Flags.Generated.Generators.inputs A χ t)) (Flags.Generated.Expansion.radius T) → HasSum (fun (u : Prod P (List I)) => HMul.hMul (DFunLike.coe χ (DFunLike.coe Multiplicative.ofAdd (Flags.Generated.Generators.index A u)) t) (Flags.Generated.Expansion.raw T u y)) (Flags.Generated.Generators.read A χ F y t)
  t181 : ∀ {K : Type} {E : Type} {P : Type} {I : Type} {α : Type} [inst : RCLike K] [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace K E] [inst_3 : Fintype P] [inst_4 : Fintype I] {n : Nat} {b : E} {F : P → Flags.Generated.Space E I K → K} (T : Flags.Generated.Expansion b F) (A : Flags.Generated.Generators n P I) (χ : MonoidHom (Multiplicative (Flags.Exponent n)) (α → K)) [NormedSpace Real E], Eq (Flags.Generated.Expansion.array T A) (0 : Flags.Series n (Flags.AnalyticGerm K K b)) → ∀ {y : E} {t : α}, Membership.mem (Metric.ball b (Flags.Generated.Expansion.radius T)) y → LE.le (Norm.norm (Flags.Generated.Generators.inputs A χ t)) (Flags.Generated.Expansion.radius T) → Eq (Flags.Generated.Generators.read A χ F y t) (0 : K)
  t182 : ∀ {K : Type} {P : Type} {I : Type} {α : Type} [inst : RCLike K] {n : Nat} (A : Flags.Generated.Generators n P I) (χ : MonoidHom (Multiplicative (Flags.Exponent n)) (α → K)) {l : Filter α}, (∀ (a : Flags.Exponent n), LT.lt (0 : Flags.Exponent n) a → Filter.Tendsto (DFunLike.coe χ (DFunLike.coe Multiplicative.ofAdd a)) l (nhds (0 : K))) → Filter.Tendsto (Flags.Generated.Generators.inputs A χ) l (nhds (0 : I → K))
  t183 : ∀ {I : Type} {P : Type} [Finite I] [Finite P] {n : Nat} (A : Flags.Generated.Generators n P I) {K : Type} {α : Type} [inst : RCLike K] {l : Filter α} (χ : MonoidHom (Multiplicative (Flags.Exponent n)) (α → K)), (∀ (a : Flags.Exponent n), LT.lt (0 : Flags.Exponent n) a → Filter.Tendsto (DFunLike.coe χ (DFunLike.coe Multiplicative.ofAdd a)) l (nhds (0 : K))) → ∀ (a : Flags.Exponent n) {r : Real}, LT.lt (0 : Real) r → Filter.Eventually (fun (z : α) => ∀ (u : Prod P (List I)), LT.lt a (Flags.Generated.Generators.index A u) → LE.le (Norm.norm (DFunLike.coe χ (DFunLike.coe Multiplicative.ofAdd (HSub.hSub (Flags.Generated.Generators.index A u) a)) z)) (HPow.hPow r (List.length (Prod.snd u)))) l
  t184 : ∀ {K : Type} {E : Type} {I : Type} [inst : RCLike K] [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace K E] [inst_3 : Fintype I] {a : E} {f : Flags.Generated.Space E I K → K} (self : Flags.Generated.WordExpansion a f) (y : E), Membership.mem (Metric.ball a (Flags.Generated.WordExpansion.radius self)) y → ∀ (w : List I), LE.le (HMul.hMul (Norm.norm (Flags.Generated.WordExpansion.coeff self w y)) (HPow.hPow (Flags.Generated.WordExpansion.span self) (List.length w))) (Flags.Generated.WordExpansion.bound self w)
  t185 : ∀ {K : Type} {E : Type} {I : Type} [inst : RCLike K] [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace K E] [inst_3 : Fintype I] {a : E} {f : Flags.Generated.Space E I K → K} (self : Flags.Generated.WordExpansion a f), LT.lt (0 : Real) (Flags.Generated.WordExpansion.radius self)
  t186 : ∀ {K : Type} {E : Type} {I : Type} [inst : RCLike K] [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace K E] [inst_3 : Fintype I] {a : E} {f : Flags.Generated.Space E I K → K} (self : Flags.Generated.WordExpansion a f), LT.lt (0 : Real) (Flags.Generated.WordExpansion.span self)
  t187 : ∀ {K : Type} {E : Type} {I : Type} [inst : RCLike K] [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace K E] [inst_3 : Fintype I] {a : E} {f : Flags.Generated.Space E I K → K} (self : Flags.Generated.WordExpansion a f), Summable (Flags.Generated.WordExpansion.bound self)
  t188 : ∀ {K : Type} {E : Type} {I : Type} [inst : RCLike K] [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace K E] [inst_3 : Fintype I] {a : E} {f : Flags.Generated.Space E I K → K} (self : Flags.Generated.WordExpansion a f) (y : E), Membership.mem (Metric.ball a (Flags.Generated.WordExpansion.radius self)) y → ∀ (z : I → K), LE.le (Norm.norm z) (Flags.Generated.WordExpansion.span self) → HasSum (fun (w : List I) => HMul.hMul (Flags.Generated.WordExpansion.coeff self w y) (List.prod (List.map z w))) (f (Prod.mk (y) (z)))
  t189 : ∀ {K : Type} {E : Type} {P : Type} {I : Type} [inst : RCLike K] [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace K E] [Fintype P] [inst_4 : Fintype I] [DecidableEq I] {b : E} {F : P → Flags.Generated.Space E I K → K}, (∀ (p : P), AnalyticAt K (F p) (Prod.mk (b) ((0 : I → K)))) → Nonempty (Flags.Generated.Expansion b F)
  t190 : ∀ {K : Type} {E : Type} {I : Type} [inst : RCLike K] [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace K E] [inst_3 : Fintype I] [DecidableEq I] (a : E) {f : Flags.Generated.Space E I K → K}, AnalyticAt K f (Prod.mk (a) ((0 : I → K))) → Nonempty (Flags.Generated.WordExpansion a f)
  t191 : ∀ {I : Type} [inst : Fintype I], LT.lt (0 : Real) (Flags.Generated.factor I)
  t192 : ∀ {K : Type} {E : Type} [inst : NontriviallyNormedField K] [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace K E] (p : FormalMultilinearSeries K E K) {r s : NNReal}, LT.lt (HAdd.hAdd (ENNReal.ofNNReal r) (ENNReal.ofNNReal s)) (FormalMultilinearSeries.radius p) → Exists fun (C : Real) => And (LE.le (0 : Real) C) (∀ (x : E), LE.le (NNNorm.nnnorm x) r → ∀ (k : Nat), LE.le (HMul.hMul (Norm.norm (FormalMultilinearSeries.changeOrigin p x k)) (HPow.hPow (NNReal.toReal s) k)) C)
  t193 : ∀ {K : Type} {E : Type} {I : Type} [inst : RCLike K] [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace K E] [inst_3 : Fintype I] [inst_4 : DecidableEq I] (u : I → K), Eq (Finset.sum Finset.univ fun (i : I) => HSMul.hSMul (u i) (Flags.Generated.basisTerm i)) (Prod.mk ((0 : E)) (u))
  t194 : ∀ {I : Type} [inst : Fintype I] (C : Real), LE.le (0 : Real) C → Summable fun (u : Flags.Generated.Tuple I) => HDiv.hDiv C (HPow.hPow (Flags.Generated.factor I) (Sigma.fst u))
  t195 : ∀ {I : Type} [inst : Fintype I] (C : Real), LE.le (0 : Real) C → Summable fun (w : List I) => HDiv.hDiv C (HPow.hPow (Flags.Generated.factor I) (List.length w))
  t196 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {M A B C U ε T p : Real} {N : Nat} {z : Complex}, Flags.Layout.Along L a b M A B C U ε N i T → Membership.mem (Icc (2 : Real) U) p → Flags.Layout.FirstSector L a b B C i z → LE.le (HDiv.hDiv (HMul.hMul (HMul.hMul (1 / 64 : Real) (Real.exp (Flags.Layout.realPath L a b (Flags.Layout.prev i) (Complex.re z)))) (Flags.Layout.speedAt L a b i (Complex.re z))) (Flags.Layout.rate L a b i (Complex.re z))) (Complex.re (Flags.Layout.sideFn L a b (Flags.Layout.prev i) A p z))
  t197 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {M A B C U ε T : Real} {N : Nat}, Flags.Layout.Along L a b M A B C U ε N i T → ∀ {u : Real}, LE.le (Neg.neg B) u → Eq (HMul.hMul (Flags.Layout.targetWeight L a b i u) (Flags.Layout.collarSize L a b i u)) (HDiv.hDiv (Flags.Layout.junctionWeight L a b i u) (64 : Real))
  t198 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {M A B C U ε : Real} {N : Nat} {i : Fin (HAdd.hAdd n (1 : Nat))} {T : Real}, Flags.Layout.Along L a b M A B C U ε N i T → ∀ (r : Fin (HAdd.hAdd n (1 : Nat))), Flags.Layout.dep L r → ∀ (u : Real), LE.le (Neg.neg B) u → And (LE.le (Flags.Layout.realPath L a b r u) (HMul.hMul M (Real.exp (Flags.Layout.realPath L a b (Flags.Layout.child L r) u)))) (LE.le (Real.exp (Flags.Layout.realPath L a b (Flags.Layout.child L r) u)) (HMul.hMul M (Flags.Layout.realPath L a b r u)))
  t199 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {M A B C U ε : Real} {N : Nat} {i : Fin (HAdd.hAdd n (1 : Nat))} {T : Real}, Flags.Layout.Along L a b M A B C U ε N i T → ∀ (u : Real), LE.le (Neg.neg B) u → LE.le (Real.exp u) (Flags.Layout.realPath L a b (Flags.Layout.prev i) u)
  t200 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {M A B C U ε : Real} {N : Nat} {i : Fin (HAdd.hAdd n (1 : Nat))} {T : Real}, Flags.Layout.Along L a b M A B C U ε N i T → ∀ (u : Real), LE.le (Neg.neg B) u → And (LE.le T (Flags.Layout.realPath L a b (Flags.Layout.prev i) u)) (LE.le T (Flags.Layout.gapAt L a b i u))
  t201 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {M A B C U ε T : Real} {N : Nat} {z : Complex}, Flags.Layout.Along L a b M A B C U ε N i T → ∀ {p d : Real}, Membership.mem (Icc (2 : Real) U) p → Flags.Layout.FirstSector L a b B C (Flags.Layout.prev i) z → LE.le (Complex.re z) d → LE.le (Complex.re (Flags.Layout.sideFn L a b (Flags.Layout.prev i) A p z)) (HMul.hMul (2 : Real) (Real.exp (Flags.Layout.realPath L a b (Flags.Layout.prev i) d)))
  t202 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {M A B C U ε T : Real} {N : Nat}, Flags.Layout.Along L a b M A B C U ε N i T → ∀ {u : Real}, LE.le (Neg.neg B) u → And (LE.le (HDiv.hDiv (Flags.Layout.junctionWeight L a b (Flags.Layout.prev i) u) (128 : Real)) (Flags.Layout.collarSize L a b i u)) (LE.le (Flags.Layout.collarSize L a b i u) (HMul.hMul (1 / 64 : Real) (Real.exp (Flags.Layout.realPath L a b (Flags.Layout.prev i) u))))
  t203 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {M A B C U ε T : Real} {N : Nat}, Flags.Layout.Along L a b M A B C U ε N i T → ∀ {u : Real}, LE.le (Neg.neg B) u → LE.le (1 : Real) (Flags.Layout.speedAt L a b i u)
  t204 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {i : Fin (HAdd.hAdd n (1 : Nat))} {M K A B C U ε J T p : Real} {N : Nat} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {G : Expansion.Level} {S : Gluing.Terms Complex} {P : CauchyGreen.Band} {ψ : Complex → Complex} {d : Real}, Flags.Layout.Along L a b M A B C U ε N i T → Flags.Layout.Request M C U ε J K N → LT.lt (0 : Real) ε → LE.le (2 : Real) C → Membership.mem (Icc (2 : Real) U) p → Eq (CauchyGreen.Band.f P) (Flags.Layout.path L a b (Flags.Layout.prev i)) → Eq (CauchyGreen.Band.L P) (Flags.Layout.sideFn L a b (Flags.Layout.prev i) A p) → (∀ (z : Complex), Membership.mem (CauchyGreen.Band.W P) z → Flags.Layout.FirstSector L a b B C (Flags.Layout.prev i) z) → Flags.Layout.SlabData L a b i (CauchyGreen.Band.O P) ψ d (Flags.Layout.extent M) → Flags.Layout.DefectList L a b A B C U ε J i (CauchyGreen.Band.W P) S → Flags.Layout.GlueBounds P G S → ∀ (F : Flags.Layout.CollarData L a b i), Expansion.Level.Targets G (Flags.Layout.CollarData.collars F)
  t205 : ∀ {α : Type} {β : Type} {l : Filter α} {m : Filter β} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : β → α} {u : β → Real}, Flags.Layout.Approach L m a u → ∀ [Filter.NeBot l], Filter.Eventually (fun (x : β) => Flags.Layout.FixedAnchor L (a x)) m
  t206 : ∀ {α : Type} {β : Type} {γ : Type} {l : Filter α} {m : Filter β} {s : Filter γ} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : β → α} {u : β → Real} {π : γ → β}, Flags.Layout.Approach L m a u → Filter.Tendsto π s m → Flags.Layout.Approach L s (comp a π) (comp u π)
  t207 : ∀ {α : Type} {β : Type} {l : Filter α} {m : Filter β} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : β → α} {u v : β → Real}, Flags.Layout.Approach L m a u → ∀ {C : Real}, Filter.Eventually (fun (x : β) => LE.le (HSub.hSub (u x) C) (v x)) m → Flags.Layout.Approach L m a v
  t208 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {M K B c ρ R q Y : Real} {i : Fin (HAdd.hAdd n (1 : Nat))} {z : Complex} {X W : Real}, Flags.Layout.CostBounds L a b M K B c ρ R q Y i z X W → ∀ (v : Real), LE.le (Neg.neg B) v → ∀ (y : Real), LE.le (HMul.hMul c (Real.exp (Flags.Layout.realPath L a b (Flags.Layout.prev i) v))) y → LE.le (HMul.hMul ρ y) (Flags.Layout.reScale L a b (Flags.Layout.prev i) z) → LE.le (HMul.hMul (Flags.Layout.reScale L a b (Flags.Layout.prev i) z) (Real.exp (HMul.hMul (Defects.exponent M c ρ) (Flags.Layout.gapAt L a b i v)))) (HMul.hMul q W)
  t209 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {M K B c ρ R q Y : Real} {i : Fin (HAdd.hAdd n (1 : Nat))} {z : Complex} {X W : Real}, Flags.Layout.CostBounds L a b M K B c ρ R q Y i z X W → ∀ (v : Real), LE.le (Neg.neg B) v → LE.le (Flags.Layout.speedAt L a b i v) (HMul.hMul R (Flags.Layout.rate L a b (Flags.Layout.prev i) v)) → ∀ (y : Real), LE.le (HDiv.hDiv (HMul.hMul (HMul.hMul c (Real.exp (Flags.Layout.realPath L a b (Flags.Layout.prev i) v))) (Flags.Layout.speedAt L a b i v)) (Flags.Layout.rate L a b i v)) y → LE.le (HMul.hMul ρ y) (Flags.Layout.reScale L a b (Flags.Layout.prev i) z) → LE.le (HMul.hMul (Flags.Layout.reScale L a b (Flags.Layout.prev i) z) (Flags.Layout.targetWeight L a b i v)) (HMul.hMul (Defects.collarFactor K R c ρ) W)
  t210 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {M K B c ρ R q Y : Real} {i : Fin (HAdd.hAdd n (1 : Nat))} {z : Complex} {X W : Real}, Flags.Layout.CostBounds L a b M K B c ρ R q Y i z X W → LE.le (Real.exp (HDiv.hDiv (Real.exp (Complex.re z)) (2 : Real))) W
  t211 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {M K B X W c ρ R q Y : Real} {z : Complex}, Flags.Layout.CostBounds L a b M K B c ρ R q Y i z X W → LE.le (Real.exp (HDiv.hDiv (Complex.re z) (2 : Real))) W
  t212 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {M K B c ρ R q Y : Real} {i : Fin (HAdd.hAdd n (1 : Nat))} {z : Complex} {X W : Real}, Flags.Layout.CostBounds L a b M K B c ρ R q Y i z X W → LE.le (HMul.hMul Y (HAdd.hAdd (HAdd.hAdd (1 : Real) (Flags.Layout.reScale L a b (Flags.Layout.prev i) z)) (Flags.Layout.realPath L a b (Flags.Layout.prev i) (Complex.re z)))) (HMul.hMul q W)
  t213 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {M K B c ρ R q Y : Real} {i : Fin (HAdd.hAdd n (1 : Nat))} {z : Complex} {X W : Real}, Flags.Layout.CostBounds L a b M K B c ρ R q Y i z X W → LE.le (HMul.hMul (HMul.hMul (2 : Real) (abs (Complex.im z))) (Flags.Layout.rate L a b i (Complex.re z))) K → LE.le (HMul.hMul (HMul.hMul (4 : Real) (abs (Complex.im z))) (Flags.Layout.rate L a b (Flags.Layout.prev i) (Complex.re z))) (1 : Real) → LE.le (Flags.Layout.junctionWeight L a b i (Complex.re z)) (HMul.hMul (HAdd.hAdd (Defects.factor K) (1 : Real)) W)
  t214 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {M K A B C U ε J T Y : Real} {N : Nat} {O : Set Complex} {S : Gluing.Terms Complex} {G : Complex → Complex}, Flags.Layout.DefectList L a b A B C U ε J i O S → Flags.Layout.Along L a b M A B C U ε N i T → Flags.Layout.Request M C U ε J K N → LE.le (0 : Real) Y → (∀ (t : Gluing.Term Complex), Membership.mem S t → Filter.Eventually (fun (z : Complex) => LE.le (Norm.norm (G z)) (Real.exp (HMul.hMul Y (HAdd.hAdd (HAdd.hAdd (1 : Real) (Flags.Layout.reScale L a b (Flags.Layout.prev i) z)) (Flags.Layout.realPath L a b (Flags.Layout.prev i) (Complex.re z)))))) (Min.min (Gluing.far O) (Filter.principal (Gluing.Term.support t)))) → Gluing.Cofactor (Gluing.far O) S G
  t215 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {M K A B C U ε J T : Real} {N : Nat} {O Ω : Set Complex} {S : Gluing.Terms Complex} {G : Complex → Complex}, Flags.Layout.DefectList L a b A B C U ε J i O S → Flags.Layout.Along L a b M A B C U ε N i T → Flags.Layout.Request M C U ε J K N → ∀ {p r : Real}, Membership.mem (Icc (2 : Real) U) p → LT.lt (0 : Real) r → ∀ {E : CauchyGreen.Defects Ω G}, Gluing.Represents S r E → LE.le Ω O → CauchyGreen.Defects.Dominates E (Flags.Layout.sideFn L a b (Flags.Layout.prev i) A p)
  t216 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {M K A B C U ε J T : Real} {N : Nat} {O : Set Complex} {S : Gluing.Terms Complex}, Flags.Layout.DefectList L a b A B C U ε J i O S → Flags.Layout.Along L a b M A B C U ε N i T → Flags.Layout.Request M C U ε J K N → Gluing.Exponential O S (1 / 2 : Real) (1 : Real)
  t217 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {A B C U ε J : Real} {O Ω : Set Complex} {S : Gluing.Terms Complex}, Flags.Layout.DefectList L a b A B C U ε J i O S → LE.le Ω O → Flags.Layout.DefectList L a b A B C U ε J i Ω S
  t218 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {i : Fin (HAdd.hAdd n (1 : Nat))} {M A B C U ε : Real} {N : Nat} {T Y : Real}, Flags.Layout.Fixed L M → ∀ [Filter.NeBot l], Ne i (0 : Fin (HAdd.hAdd n (1 : Nat))) → LE.le M A → LT.lt (HAdd.hAdd U (1 : Real)) (Nat.cast N) → LT.lt (0 : Real) ε → Filter.Eventually (fun (a : α) => ∀ (b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex), Flags.Layout.Holo L B Y b → Flags.Layout.Along L a b M A B C U ε N i T) l
  t219 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {M A U ε : Real} {N : Nat} [Filter.NeBot l], Flags.Layout.Fixed L M → ∀ {B Y C : Real}, LE.le M A → LT.lt (HAdd.hAdd U (1 : Real)) (Nat.cast N) → LT.lt (0 : Real) ε → ∀ (j : Fin (HAdd.hAdd n (1 : Nat))), Filter.Eventually (fun (a : α) => ∀ (b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex), Flags.Layout.Holo L B Y b → ∀ (u : Real), LE.le (Neg.neg B) u → ∀ (t : Real), LE.le (abs t) (HDiv.hDiv C (Flags.Layout.rate L a b j u)) → LE.le (abs (Flags.Layout.phase L a b j u t)) (HDiv.hDiv Real.pi (2 : Real)) → Flags.Layout.Strip L M U ε N j t (fun (k : Fin (HAdd.hAdd n (1 : Nat))) => Flags.Layout.realPath L a b k u) (fun (k : Fin (HAdd.hAdd n (1 : Nat))) => Flags.Layout.rate L a b k u) (fun (k : Fin (HAdd.hAdd n (1 : Nat))) => Flags.Layout.path L a b k (Flags.point u t)) fun (k : Fin (HAdd.hAdd n (1 : Nat))) (p : Real) => Flags.Layout.sideRe L a b k A p u t) l
  t220 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {M : Real}, Flags.Layout.Fixed L M → LE.le (8 : Real) M
  t221 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {M : Real}, Flags.Layout.Fixed L M → ∀ (r : Fin (HAdd.hAdd n (1 : Nat))), Flags.Layout.dep L r → LE.le (128 : Real) (HMul.hMul M (Flags.Layout.coeff L r (Flags.Layout.child L r)))
  t222 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {M : Real} {L : Flags.Layout f l n}, Flags.Layout.Fixed L M → LT.lt (0 : Real) M
  t223 : ∀ {α : Type} {β : Type} {l : Filter α} {g : Filter β} {f : Flags.Frame α} {n : Nat} {r : Fin (HAdd.hAdd n (1 : Nat))} {M : Real} {L : Flags.Layout f l n}, Flags.Layout.Fixed L M → ∀ {R : Flags.Layout.Ray L g} [Filter.NeBot l], Flags.Layout.dep L r → Filter.Eventually (fun (a : β) => And (LE.le (Flags.Layout.Ray.F R r a) (HMul.hMul M (Flags.Layout.Ray.Z R (Flags.Layout.child L r) a))) (LE.le (Flags.Layout.Ray.Z R (Flags.Layout.child L r) a) (HMul.hMul M (Flags.Layout.Ray.F R r a)))) g
  t224 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {M : Real}, Flags.Layout.Fixed L M → ∀ (r : Fin (HAdd.hAdd n (1 : Nat))), Flags.Layout.dep L r → ∀ (k : Fin (HAdd.hAdd n (1 : Nat))), LE.le (HMul.hMul (-2 : Real) (Flags.Layout.coeff L r k)) (HMul.hMul M (Flags.Layout.coeff L r (Flags.Layout.child L r)))
  t225 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {M : Real}, Flags.Layout.Fixed L M → ∀ (r : Fin (HAdd.hAdd n (1 : Nat))), Flags.Layout.dep L r → LE.le (HMul.hMul (2 : Real) (Flags.Layout.coeff L r (Flags.Layout.child L r))) M
  t226 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B C A K ε : Real}, Flags.Layout.Geometry L a b i B C A K ε → ∀ {u : Real}, LE.le (Neg.neg B) u → Flags.SideSegment (Flags.Layout.phase L a b i u) (Flags.Layout.sideRe L a b i A K u) C (Flags.Layout.rate L a b i u) ε
  t227 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B A K : Real}, Flags.Layout.Geometry L a b i B (2 : Real) A K (1 : Real) → Filter.Tendsto (Flags.Layout.realPath L a b i) Filter.atTop Filter.atTop → (∀ (u : Real), LE.le (Neg.neg B) u → Flags.SideInterval (Flags.Layout.phase L a b i u) (Flags.Layout.sideRe L a b i A K u) (Flags.Layout.rate L a b i u) (Flags.Layout.velocity L a b i u)) → (∀ (s : Complex), Membership.mem (Flags.envelope (Neg.neg B) (Flags.Layout.rate L a b i)) s → And (LE.le (4 : Real) (Complex.re (Flags.Layout.path L a b i s))) (LE.le (HSub.hSub (Flags.Layout.realPath L a b i (Complex.re s)) (1 : Real)) (Complex.re (Flags.Layout.path L a b i s)))) → (∀ (s : Complex), Membership.mem (Flags.envelope (Neg.neg B) (Flags.Layout.rate L a b i)) s → LE.le (abs (Complex.im (Flags.Layout.path L a b i s))) (HDiv.hDiv Real.pi (2 : Real)) → LE.le (Complex.re (Flags.Layout.sideFn L a b i A K s)) (Real.exp (Complex.re (Flags.Layout.path L a b i s)))) → ∀ (m : Nat), Flags.Layout.pathBandGeometry L a b i B A K m
  t228 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B C A K ε : Real}, Flags.Layout.Geometry L a b i B C A K ε → ∀ {s : Complex}, Membership.mem (Flags.closedRegion B (Flags.Layout.sideLevel L a b i A K)) s → And (Membership.mem (Flags.Layout.angularStrip L a b i B C) s) (And (LT.lt (abs (Complex.im (Flags.Layout.path L a b i s))) (HDiv.hDiv Real.pi (2 : Real))) (LE.le (0 : Real) (Complex.re (Flags.Layout.sideFn L a b i A K s))))
  t229 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B C A K ε : Real}, Flags.Layout.Geometry L a b i B C A K ε → Eq (Flags.Layout.domain L a b i B C A K) (Flags.region B (Flags.Layout.sideLevel L a b i A K))
  t230 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B A K : Real}, Flags.Layout.Geometry L a b i B (2 : Real) A K (1 : Real) → ∀ {s : Complex}, Membership.mem (Flags.envelope (Neg.neg B) (Flags.Layout.rate L a b i)) s → And (AnalyticAt Complex (Flags.Layout.path L a b i) s) (And (AnalyticAt Complex (Flags.Layout.sideFn L a b i A K) s) (And (Eq (Flags.Layout.path L a b i (DFunLike.coe (starRingEnd Complex) s)) (DFunLike.coe (starRingEnd Complex) (Flags.Layout.path L a b i s))) (Eq (Flags.Layout.sideFn L a b i A K (DFunLike.coe (starRingEnd Complex) s)) (DFunLike.coe (starRingEnd Complex) (Flags.Layout.sideFn L a b i A K s)))))
  t231 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B C A K ε : Real}, Flags.Layout.Geometry L a b i B C A K ε → ∀ {u v : Real}, LE.le (Neg.neg B) u → LE.le (abs v) (HDiv.hDiv C (Flags.Layout.rate L a b i u)) → Eq (Flags.Layout.sideRe L a b i A K u (abs v)) (Flags.Layout.sideRe L a b i A K u v)
  t232 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B C A K ε : Real}, Flags.Layout.Geometry L a b i B C A K ε → Flags.Layout.ShapeGeometry L a b i B C A K ε
  t233 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B C A K ε : Real}, Flags.Layout.Geometry L a b i B C A K ε → ∀ {u v : Real}, LE.le (Neg.neg B) u → LE.le (abs v) (HDiv.hDiv (Min.min C (2 : Real)) (Flags.Layout.rate L a b i u)) → And (Iff (LT.lt (0 : Real) (Flags.Layout.sideRe L a b i A K u v)) (LT.lt (abs v) (Flags.Layout.sideLevel L a b i A K u))) (Iff (LT.lt (Flags.Layout.sideRe L a b i A K u v) (0 : Real)) (LT.lt (Flags.Layout.sideLevel L a b i A K u) (abs v)))
  t234 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B C A K ε : Real}, Flags.Layout.Geometry L a b i B C A K ε → ∀ (u : Real), LE.le (Neg.neg (HAdd.hAdd B (1 : Real))) u → ∀ (v : Real), LE.le (abs v) (HDiv.hDiv C (Flags.Layout.rate L a b i u)) → And (LT.lt (0 : Real) (Complex.re (Flags.Layout.path L a b i (Flags.point u v)))) (∀ (j : Fin (HAdd.hAdd n (1 : Nat))), LE.le j i → AnalyticAt Complex (Flags.Layout.path L a b j) (Flags.point u v))
  t235 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B C A K ε : Real}, Flags.Layout.Geometry L a b i B C A K ε → ∀ (u : Real), LE.le (Neg.neg (HAdd.hAdd B (1 : Real))) u → ∀ (v : Real), LE.le (abs v) (HDiv.hDiv C (Flags.Layout.rate L a b i u)) → ∀ (j : Fin (HAdd.hAdd n (1 : Nat))), Flags.Layout.dep L j → Eq (b j (DFunLike.coe (starRingEnd Complex) (Flags.point u v))) (DFunLike.coe (starRingEnd Complex) (b j (Flags.point u v)))
  t236 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B ε : Real} {v : Real → Real}, Flags.Layout.GoodLevels L a b i B ε v → Continuous v
  t237 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B ε : Real} {v : Real → Real}, Flags.Layout.GoodLevels L a b i B ε v → ∀ (z : Complex), Membership.mem (CauchyGreen.closedTube (Neg.neg B) v) z → Eq (abs (Complex.im z)) (v (Complex.re z)) → Membership.mem (Flags.Layout.goodCollar L a b i ε) z
  t238 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B ε : Real} {v : Real → Real} {P : CauchyGreen.Band}, Flags.Layout.GoodLevels L a b i B ε v → Eq (CauchyGreen.Band.f P) (Flags.Layout.path L a b i) → Filter.Eventually (fun (z : Complex) => Membership.mem (CauchyGreen.Band.D P) z) (Gluing.far (CauchyGreen.closedTube (Neg.neg B) v)) → Filter.Tendsto (Flags.Layout.junctionWeight L a b i) Filter.atTop Filter.atTop → (∀ (z : Complex), Membership.mem (CauchyGreen.closedTube (Neg.neg B) v) z → LE.le (HMul.hMul (HDiv.hDiv (Real.exp (Flags.Layout.realPath L a b i (Complex.re z))) (2 : Real)) (Flags.Layout.cosine L a b i z)) (Flags.Layout.reScale L a b i z)) → CauchyGreen.Band.InnerBand P (Neg.neg B) v ε
  t239 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B ε : Real} {v : Real → Real} {P : CauchyGreen.Band}, Flags.Layout.GoodLevels L a b i B ε v → Eq (CauchyGreen.Band.D P) (Flags.envelope (Neg.neg B) (Flags.Layout.rate L a b i)) → LE.le (CauchyGreen.closedTube (Neg.neg B) v) (CauchyGreen.Band.D P)
  t240 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B ε : Real} {v : Real → Real}, Flags.Layout.GoodLevels L a b i B ε v → ∀ (z : Complex), Membership.mem (CauchyGreen.closedTube (Neg.neg B) v) z → LE.le ε (HMul.hMul (Flags.Layout.rate L a b i (Complex.re z)) (Flags.Layout.cosine L a b i z))
  t241 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B ε : Real} {v : Real → Real}, Flags.Layout.GoodLevels L a b i B ε v → ∀ (u : Real), LE.le (Neg.neg B) u → LT.lt (0 : Real) (v u)
  t242 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B ε : Real} {v : Real → Real}, Flags.Layout.GoodLevels L a b i B ε v → ∀ (z : Complex), Membership.mem (CauchyGreen.closedTube (Neg.neg B) v) z → LE.le (abs (Complex.im (Flags.Layout.path L a b i z))) (HDiv.hDiv Real.pi (2 : Real))
  t243 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B ε : Real} {v : Real → Real}, Flags.Layout.GoodLevels L a b i B ε v → ∀ (z : Complex), Membership.mem (CauchyGreen.closedTube (Neg.neg B) v) z → LT.lt (HMul.hMul (abs (Complex.im z)) (Flags.Layout.rate L a b i (Complex.re z))) (2 : Real)
  t244 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {B M : Real} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex}, Flags.Layout.Holo L B M b → ∀ (s : Complex), Membership.mem (Flags.window B) s → ∀ (i : Fin (HAdd.hAdd n (1 : Nat))), Flags.Layout.dep L i → AnalyticAt Complex (b i) s
  t245 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {B M : Real} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex}, Flags.Layout.Holo L B M b → ∀ (s : Complex), Membership.mem (Flags.window B) s → ∀ (i : Fin (HAdd.hAdd n (1 : Nat))), Flags.Layout.dep L i → LE.le (Norm.norm (deriv (b i) s)) M
  t246 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {G : Expansion.Level} {H : Flags.Layout.Passage L a b i G} {z : Complex} {R : Real}, Flags.Layout.Passage.Active H R (Complex.re z) → Membership.mem (CauchyGreen.Band.O (Flags.Layout.Passage.P H)) z → Or (Flags.Layout.Passage.Central H z) (Flags.Layout.FirstSector L a b (Flags.Layout.Passage.B H) (Flags.Layout.Passage.C H) i z) → Membership.mem (CauchyGreen.Band.W (Flags.Layout.Passage.P H)) z
  t247 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {G : Expansion.Level} {H : Flags.Layout.Passage L a b i G} {ψ : Complex → Complex} {d : Real}, Flags.Layout.Passage.Wide H ψ d → ∀ (z : Complex), Membership.mem (Flags.Layout.Passage.closedWindow H d) z → DifferentiableAt Complex ψ z
  t248 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {G : Expansion.Level} {H : Flags.Layout.Passage L a b i G} {ψ : Complex → Complex} {d : Real}, Flags.Layout.Passage.Wide H ψ d → ∀ (z : Complex), Membership.mem (Flags.Layout.Passage.closedWindow H d) z → LE.le (abs (HSub.hSub (Complex.im (ψ z)) (HMul.hMul (Complex.im z) (Flags.Layout.rate L a b i (Complex.re z))))) (1 : Real)
  t249 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {G : Expansion.Level} {H : Flags.Layout.Passage L a b i G} {ψ : Complex → Complex} {d : Real}, Flags.Layout.Passage.Wide H ψ d → ∀ (z : Complex), Membership.mem (Flags.Layout.Passage.closedWindow H d) z → And (Membership.mem (CauchyGreen.Band.O (Flags.Layout.Passage.P H)) z) (Flags.Layout.Passage.Central H z)
  t250 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {G : Expansion.Level} {H : Flags.Layout.Passage L a b i G} {ψ : Complex → Complex} {d : Real}, Flags.Layout.Passage.Wide H ψ d → ∀ (z : Complex), Membership.mem (Flags.Layout.Passage.closedWindow H d) z → LE.le (abs (HSub.hSub (Complex.re (ψ z)) (Flags.Layout.realPath L a b i (Complex.re z)))) (1 : Real)
  t251 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {G : Expansion.Level} (self : Flags.Layout.Passage L a b i G), Flags.Layout.Along L a b (Flags.Layout.Passage.M self) (Flags.Layout.Passage.A self) (Flags.Layout.Passage.B self) (Flags.Layout.Passage.C self) (Flags.Layout.Passage.U self) (Flags.Layout.Passage.ε self) (Flags.Layout.Passage.N self) i (Flags.Layout.Passage.T self)
  t252 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {G : Expansion.Level} (H : Flags.Layout.Passage L a b i G) {d : Real} {ψ : Complex → Complex}, Flags.Layout.Passage.Operating H ψ d → ∀ {z : Complex}, LT.lt d (Complex.re z) → LE.le (HAdd.hAdd (Flags.Layout.realPath L a b i d) (3 : Real)) (Flags.Layout.realPath L a b i (Complex.re z)) → Membership.mem (CauchyGreen.Band.O (Flags.Layout.Passage.P H)) z → Flags.Layout.FirstSector L a b (Flags.Layout.Passage.B H) (Flags.Layout.Passage.C H) i z → LE.le (Flags.Layout.Passage.height H z) (3 : Real) → Or (Nonempty (Expansion.Level.Direct G z (HMul.hMul (Flags.Layout.Passage.decayRate H) (Flags.Layout.junctionWeight L a b i (Complex.re z))) (Flags.Layout.Passage.prefactor H))) (Nonempty (Expansion.Level.Tube G z (HMul.hMul (Flags.Layout.Passage.decayRate H) (Flags.Layout.junctionWeight L a b i (Complex.re z))) (Flags.Layout.Passage.prefactor H)))
  t253 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {G : Expansion.Level} (H : Flags.Layout.Passage L a b i G), LT.lt (0 : Real) (Flags.Layout.Passage.decayRate H)
  t254 : ∀ (M : Real), LT.lt (0 : Real) (Flags.Layout.Passage.fixedExponent M)
  t255 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {G : Expansion.Level} (self : Flags.Layout.Passage L a b i G), Membership.mem (Icc (2 : Real) (Flags.Layout.Passage.U self)) (Flags.Layout.Passage.p self)
  t256 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {G : Expansion.Level} (self : Flags.Layout.Passage L a b i G) (z : Complex), Membership.mem (CauchyGreen.Band.W (Flags.Layout.Passage.P self)) z → Flags.Layout.FirstSector L a b (Flags.Layout.Passage.B self) (Flags.Layout.Passage.C self) (Flags.Layout.prev i) z
  t257 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {G : Expansion.Level} {d : Real} (H : Flags.Layout.Passage L a b i G) {ψ : Complex → Complex} {z : Complex}, Flags.Layout.SlabData L a b i (CauchyGreen.Band.O (Flags.Layout.Passage.P H)) ψ d (Flags.Layout.Passage.span H) → LE.le d (Complex.re z) → LE.le (Neg.neg (Flags.Layout.Passage.B H)) (Complex.re z) → LE.le (Flags.Layout.Passage.height H z) (2 : Real) → Membership.mem (CauchyGreen.Band.O (Flags.Layout.Passage.P H)) z
  t258 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {G : Expansion.Level} (self : Flags.Layout.Passage L a b i G), Eq (CauchyGreen.Band.L (Flags.Layout.Passage.P self)) (Flags.Layout.sideFn L a b (Flags.Layout.prev i) (Flags.Layout.Passage.A self) (Flags.Layout.Passage.p self))
  t259 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {G : Expansion.Level} (H : Flags.Layout.Passage L a b i G), And (LE.le (Flags.Layout.Passage.smallRate H) (1 : Real)) (And (LE.le (HMul.hMul (Flags.Layout.Passage.smallRate H) (Real.exp (6 : Real))) (HDiv.hDiv (Flags.Layout.Passage.multiple H (Flags.Layout.Passage.steep H)) (1024 : Real))) (LE.le (HMul.hMul (HMul.hMul (Flags.Layout.Passage.smallRate H) (Real.exp (6 : Real))) (HAdd.hAdd (Defects.factor (Flags.Layout.Passage.K H)) (1 : Real))) (Flags.Layout.Passage.rate H)))
  t260 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {G : Expansion.Level} (H : Flags.Layout.Passage L a b i G), LT.lt (0 : Real) (Flags.Layout.Passage.smallRate H)
  t261 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {G : Expansion.Level} {d : Real} (H : Flags.Layout.Passage L a b i G) {ψ : Complex → Complex}, LE.le (2 : Real) (Flags.Layout.Passage.C H) → Flags.Layout.SlabData L a b i (CauchyGreen.Band.O (Flags.Layout.Passage.P H)) ψ d (Flags.Layout.Passage.span H) → Flags.Layout.Passage.Wide H ψ (Max.max d (Neg.neg (Flags.Layout.Passage.B H)))
  t262 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {G : Expansion.Level} (H : Flags.Layout.Passage L a b i G) {z : Complex} {d : Real}, LE.le (Neg.neg (Flags.Layout.Passage.B H)) d → Membership.mem (Flags.Layout.Passage.closedWindow H d) z → LE.le (HMul.hMul (HMul.hMul (4 : Real) (abs (Complex.im z))) (Flags.Layout.rate L a b (Flags.Layout.prev i) (Complex.re z))) (1 : Real)
  t263 : ∀ {α : Type} {β : Type} {g : Filter β} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {R : Flags.Layout.Ray L g} {w : β → Real} {i : Fin (HAdd.hAdd n (1 : Nat))}, Flags.Layout.Ray.Angular R w i → Flags.Vertical g w (Flags.Layout.Ray.P R i) (Flags.Layout.Ray.F R i) (Flags.Layout.Ray.D R i)
  t264 : ∀ {α : Type} {β : Type} {g : Filter β} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {i j : Fin (HAdd.hAdd n (1 : Nat))} {w : β → Real} {R : Flags.Layout.Ray L g}, Flags.Layout.Ray.Controlled R w i → LE.le j i → Flags.Layout.Ray.Controlled R w j
  t265 : ∀ {α : Type} {β : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {R : Flags.Layout.Ray L g} {i : Fin (HAdd.hAdd n (1 : Nat))}, Flags.Layout.Ray.Rates R i → Filter.Tendsto (Flags.Layout.Ray.W R i) g Filter.atTop
  t266 : ∀ {α : Type} {β : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {R : Flags.Layout.Ray L g} {i j : Fin (HAdd.hAdd n (1 : Nat))}, Flags.Layout.Ray.Rates R i → Flags.Layout.Ray.Rates R j → LT.lt j i → Asymptotics.IsLittleO g (Flags.Layout.Ray.W R j) (Flags.Layout.Ray.W R i)
  t267 : ∀ {α : Type} {β : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {R : Flags.Layout.Ray L g} {i : Fin (HAdd.hAdd n (1 : Nat))}, Flags.Layout.Ray.Rates R i → ∀ (j : Fin (HAdd.hAdd n (1 : Nat))), LT.lt j i → Flags.RateBounds g (HSub.hSub (Flags.Layout.Ray.F R i) (Flags.Layout.Ray.F R j)) (HSub.hSub (Flags.Layout.Ray.D R i) (Flags.Layout.Ray.D R j))
  t268 : ∀ {α : Type} {β : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {R : Flags.Layout.Ray L g} {i : Fin (HAdd.hAdd n (1 : Nat))}, Flags.Layout.Ray.Rates R i → Flags.RateBounds g (Flags.Layout.Ray.F R i) (Flags.Layout.Ray.D R i)
  t269 : ∀ {α : Type} {β : Type} {g : Filter β} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {i j : Fin (HAdd.hAdd n (1 : Nat))} {R : Flags.Layout.Ray L g} [Filter.NeBot l], Flags.Layout.Ray.Slice.Bounds (Flags.Layout.Ray.horizontal R) (2 : Nat) i → Flags.Layout.Ray.Smooth R → LT.lt j i → Flags.Layout.Ray.Slice.Bounds (Flags.Layout.Ray.horizontal R) (2 : Nat) j → Filter.Eventually (fun (a : β) => Flags.PointRate (HSub.hSub (Flags.Layout.Ray.realFn R i a) (Flags.Layout.Ray.realFn R j a)) (Flags.Layout.Ray.height R a)) g
  t270 : ∀ {α : Type} {β : Type} {g : Filter β} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {i : Fin (HAdd.hAdd n (1 : Nat))} {R : Flags.Layout.Ray L g} [Filter.NeBot l], Flags.Layout.Ray.Slice.Bounds (Flags.Layout.Ray.horizontal R) (2 : Nat) i → Flags.Layout.Ray.Smooth R → Filter.Eventually (fun (a : β) => Flags.PointRate (Flags.Layout.Ray.realFn R i a) (Flags.Layout.Ray.height R a)) g
  t271 : ∀ {α : Type} {β : Type} {γ : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {q : Filter γ} {R : Flags.Layout.Ray L g} {w : β → Real} {S : Flags.Layout.Ray.Slice R w q} {m : Nat} {i : Fin (HAdd.hAdd n (1 : Nat))}, Flags.Layout.Ray.Slice.Bounds S m i → Flags.LogJet m q (Flags.Layout.Ray.Slice.time S) (Flags.Layout.Ray.Slice.path S i) (comp (Flags.Layout.Ray.F R i) (Flags.Layout.Ray.Slice.idx S))
  t272 : ∀ {α : Type} {β : Type} {γ : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {q : Filter γ} {R : Flags.Layout.Ray L g} {w : β → Real} {m : Nat} (S : Flags.Layout.Ray.Slice R w q), Flags.Layout.Ray.Smooth R → ∀ (i : Fin (HAdd.hAdd n (1 : Nat))), Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → (∀ (j : Fin (HAdd.hAdd n (1 : Nat))), LE.le j i → Flags.Layout.dep L j → Flags.Jet m q (Flags.Layout.Ray.Slice.time S) (Flags.Layout.Ray.Slice.test S j) (1 : γ → Real) (1 : γ → Real)) → Flags.Layout.Ray.Slice.Bounds S m i
  t273 : ∀ {α : Type} {β : Type} {γ : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {q : Filter γ} {R : Flags.Layout.Ray L g} {w : β → Real} {m : Nat} {i : Fin (HAdd.hAdd n (1 : Nat))} (S : Flags.Layout.Ray.Slice R w q), Flags.Layout.Ray.Smooth R → Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → Flags.Layout.Ray.Slice.Bounds S m i → Flags.LogJet m q (Flags.Layout.Ray.Slice.time S) (fun (a : γ) (v : Real) => Complex.exp (Flags.Layout.Ray.Slice.path S i a v)) (comp (Flags.Layout.Ray.Z R i) (Flags.Layout.Ray.Slice.idx S))
  t274 : ∀ {α : Type} {β : Type} {γ : Type} {g : Filter β} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {R : Flags.Layout.Ray L g} {w : β → Real} {q : Filter γ} (self : Flags.Layout.Ray.Slice R w q), Filter.Tendsto (Flags.Layout.Ray.Slice.samplePt self) q (Flags.slab g w)
  t275 : ∀ {α : Type} {β : Type} {γ : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {q : Filter γ} {R : Flags.Layout.Ray L g} {w : β → Real} {i : Fin (HAdd.hAdd n (1 : Nat))} {M : Real} (S : Flags.Layout.Ray.Slice R w q) {B : β → Real}, Filter.Eventually (fun (a : β) => And (Flags.Layout.Holo L (B a) M (Flags.Layout.Ray.test R a)) (LE.le (Neg.neg (B a)) (Flags.Layout.Ray.height R a))) g → Filter.Tendsto w g (nhds (0 : Real)) → Flags.Layout.dep L i → ∀ (m : Nat), Flags.Jet m q (Flags.Layout.Ray.Slice.time S) (Flags.Layout.Ray.Slice.test S i) (1 : γ → Real) (1 : γ → Real)
  t276 : ∀ {α : Type} {β : Type} {γ : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {q : Filter γ} {R : Flags.Layout.Ray L g} {w : β → Real} (S : Flags.Layout.Ray.Slice R w q) (a : γ) (v : Real), AnalyticAt Real (Flags.Layout.Ray.Slice.line S a) v
  t277 : ∀ {α : Type} {β : Type} {γ : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {q : Filter γ} {R : Flags.Layout.Ray L g} {w : β → Real} (S : Flags.Layout.Ray.Slice R w q) (a : γ) (v : Real), HasDerivAt (Flags.Layout.Ray.Slice.line S a) (Flags.Layout.Ray.Slice.direction S) v
  t278 : ∀ {α : Type} {β : Type} {γ : Type} {g : Filter β} {q : Filter γ} {w : β → Real} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {R : Flags.Layout.Ray L g} (S : Flags.Layout.Ray.Slice R w q) (a : γ), Eq (Flags.Layout.Ray.Slice.line S a (Flags.Layout.Ray.Slice.time S a)) (Flags.Layout.Ray.Slice.atPt S a)
  t279 : ∀ {α : Type} {β : Type} {γ : Type} {g : Filter β} {q : Filter γ} {w : β → Real} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {R : Flags.Layout.Ray L g} (S : Flags.Layout.Ray.Slice R w q), Filter.Tendsto (Flags.Layout.Ray.Slice.idx S) q g
  t280 : ∀ {α : Type} {β : Type} {g : Filter β} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {i j : Fin (HAdd.hAdd n (1 : Nat))} {R : Flags.Layout.Ray L g} [Filter.NeBot l], Flags.Layout.Ray.Smooth R → LE.le j i → Asymptotics.IsBigO g (Flags.Layout.Ray.D R j) (Flags.Layout.Ray.D R i)
  t281 : ∀ {α : Type} {β : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {R : Flags.Layout.Ray L g}, Flags.Layout.Ray.Smooth R → ∀ (i : Fin (HAdd.hAdd n (1 : Nat))), Filter.Tendsto (Flags.Layout.Ray.D R i) g Filter.atTop
  t282 : ∀ {α : Type} {β : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {R : Flags.Layout.Ray L g} {i : Fin (HAdd.hAdd n (1 : Nat))}, Flags.Layout.Ray.Smooth R → Ne i (0 : Fin (HAdd.hAdd n (1 : Nat))) → Filter.Eventually (fun (a : β) => LE.le (Flags.Layout.Ray.gapD R i a) (HMul.hMul (HMul.hMul (8 : Real) (Flags.Layout.Ray.G R i a)) (Flags.Layout.Ray.D R (Flags.Layout.prev i) a))) g
  t283 : ∀ {α : Type} {β : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {i : Fin (HAdd.hAdd n (1 : Nat))} {w : β → Real} {R : Flags.Layout.Ray L g} [Filter.NeBot l], Flags.Layout.Ray.Smooth R → Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → Filter.Eventually (fun (p : Prod β Real) => And (LE.le (HDiv.hDiv (Flags.Layout.Ray.Z R i (Prod.fst p)) (2 : Real)) (Norm.norm (Flags.sample (Flags.Layout.Ray.cZ R i) p))) (LE.le (Norm.norm (Flags.sample (Flags.Layout.Ray.cZ R i) p)) (HMul.hMul (2 : Real) (Flags.Layout.Ray.Z R i (Prod.fst p))))) (Flags.slab g w)
  t284 : ∀ {α : Type} {β : Type} {g : Filter β} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {i : Fin (HAdd.hAdd n (1 : Nat))} {w : β → Real} {R : Flags.Layout.Ray L g} [Filter.NeBot l], Flags.Layout.Ray.Smooth R → Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → Filter.Eventually (fun (p : Prod β Real) => ∀ (j : Fin (HAdd.hAdd n (1 : Nat))), LE.le j i → Flags.Layout.dep L j → AnalyticAt Complex (Flags.Layout.Ray.test R (Prod.fst p) j) (Flags.point (Flags.Layout.Ray.height R (Prod.fst p)) (Prod.snd p))) (Flags.slab g w) → Filter.Eventually (fun (p : Prod β Real) => ∀ (j : Fin (HAdd.hAdd n (1 : Nat))), LE.le j i → AnalyticAt Complex (Flags.Layout.path L (Flags.Layout.Ray.anchor R (Prod.fst p)) (Flags.Layout.Ray.test R (Prod.fst p)) j) (Flags.point (Flags.Layout.Ray.height R (Prod.fst p)) (Prod.snd p))) (Flags.slab g w)
  t285 : ∀ {α : Type} {β : Type} {g : Filter β} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {w : β → Real} {R : Flags.Layout.Ray L g} [Filter.NeBot l], Flags.Layout.Ray.Smooth R → ∀ (i : Fin (HAdd.hAdd n (1 : Nat))), Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → Flags.Layout.Ray.Angular R w i
  t286 : ∀ {α : Type} {β : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {R : Flags.Layout.Ray L g} {w : β → Real} {r : Fin (HAdd.hAdd n (1 : Nat))}, Flags.Layout.Ray.Smooth R → Flags.Layout.dep L r → Flags.Width g w (Flags.Layout.Ray.D R (Flags.Layout.child L r)) → Flags.Layout.Ray.Controlled R w (Flags.Layout.child L r) → (∀ (i : Fin (HAdd.hAdd n (1 : Nat))), Flags.Layout.dep L i → Flags.Jet (2 : Nat) (Flags.slab g w) Prod.snd (Flags.Layout.Ray.Slice.test (Flags.Layout.Ray.vertical R w) i) (1 : Prod β Real → Real) (1 : Prod β Real → Real)) → Filter.Eventually (fun (a : β) => Filter.EventuallyEq (nhds (0 : Real)) (fun (v : Real) => Complex.re (Flags.Layout.Ray.P R r a (Neg.neg v))) (Flags.realPart (Flags.Layout.Ray.P R r) a)) g → Filter.Eventually (fun (p : Prod β Real) => LE.le (abs (HSub.hSub (Complex.re (Flags.sample (Flags.Layout.Ray.P R r) p)) (Flags.Layout.Ray.F R r (Prod.fst p)))) (HMul.hMul (HPow.hPow (Flags.Layout.Ray.F R r (Prod.fst p)) (9 / 8 : Real)) (HPow.hPow (Prod.snd p) (2 : Nat)))) (Flags.slab g w)
  t287 : ∀ {α : Type} {β : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {i : Fin (HAdd.hAdd n (1 : Nat))} {w : β → Real} {R : Flags.Layout.Ray L g} [Filter.NeBot l], Flags.Layout.Ray.Smooth R → Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → ∀ (U : Real), Filter.Eventually (fun (p : Prod β Real) => ∀ (K : Real), Membership.mem (Icc (2 : Real) U) K → And (LT.lt (0 : Real) (Flags.Layout.Ray.margin R i U (Prod.fst p))) (LE.le (Flags.Layout.Ray.margin R i U (Prod.fst p)) (Complex.re (Flags.sample (Flags.Layout.Ray.corr R i K) p)))) (Flags.Layout.Ray.sector R w i)
  t288 : ∀ {α : Type} {β : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {R : Flags.Layout.Ray L g} {i : Fin (HAdd.hAdd n (1 : Nat))}, Flags.Layout.Ray.Smooth R → Flags.Layout.dep L i → Filter.Tendsto (fun (a : β) => HDiv.hDiv (Flags.Layout.Ray.D R i a) (Flags.Layout.Ray.W R (Flags.Layout.child L i) a)) g (nhds (Flags.Layout.coeff L i (Flags.Layout.child L i)))
  t289 : ∀ {α : Type} {β : Type} {l : Filter α} {g : Filter β} {f : Flags.Frame α} {n : Nat} {r : Fin (HAdd.hAdd n (1 : Nat))} {M A : Real} {L : Flags.Layout f l n} {R : Flags.Layout.Ray L g} {w : β → Real} [Filter.NeBot l], Flags.Layout.Ray.Smooth R → Flags.Layout.Fixed L M → LE.le M A → Flags.Layout.dep L r → ∀ (B U : Real), Flags.Width g w (Flags.Layout.Ray.D R (Flags.Layout.child L r)) → Flags.Layout.Ray.Controlled R w (Flags.Layout.child L r) → Filter.Eventually (fun (p : Prod β Real) => ∀ (K : Real), Membership.mem (Icc (2 : Real) U) K → LE.le (0 : Real) (Complex.re (Flags.sample (Flags.Layout.Ray.side R (Flags.Layout.child L r) A K) p)) → LE.le (Neg.neg B) (Complex.re (Flags.sample (Flags.Layout.Ray.B R r) p)) → LE.le (HMul.hMul (HMul.hMul (16 : Real) (Real.cos (Flags.Layout.Ray.angle R (Flags.Layout.child L r) p))) (Flags.Layout.Ray.Z R (Flags.Layout.child L r) (Prod.fst p))) (HMul.hMul M (Complex.re (Flags.sample (Flags.Layout.Ray.P R r) p)))) (Flags.Layout.Ray.sector R w (Flags.Layout.child L r))
  t290 : ∀ {α : Type} {β : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {R : Flags.Layout.Ray L g} {i : Fin (HAdd.hAdd n (1 : Nat))}, Flags.Layout.Ray.Smooth R → Flags.Layout.dep L i → (∀ (j : Fin (HAdd.hAdd n (1 : Nat))), LT.lt j i → Flags.Layout.Ray.Rates R j) → Asymptotics.IsLittleO g (HSub.hSub (Flags.Layout.Ray.D R i) (HSMul.hSMul (Flags.Layout.coeff L i (Flags.Layout.child L i)) (Flags.Layout.Ray.W R (Flags.Layout.child L i)))) (Flags.Layout.Ray.W R (Flags.Layout.child L i))
  t291 : ∀ {α : Type} {β : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {i : Fin (HAdd.hAdd n (1 : Nat))} {w : β → Real} {R : Flags.Layout.Ray L g} [Filter.NeBot l], Flags.Layout.Ray.Smooth R → Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → Filter.Eventually (fun (p : Prod β Real) => LE.le (0 : Real) (Finset.sum (Finset.Iio i) fun (j : Fin (HAdd.hAdd n (1 : Nat))) => Flags.Layout.Ray.realZ R j p)) (Flags.Layout.Ray.sector R w i)
  t292 : ∀ {β : Type} {g : Filter β} {w : β → Real} {α : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {i j : Fin (HAdd.hAdd n (1 : Nat))} {R : Flags.Layout.Ray L g}, Flags.Layout.Ray.Smooth R → LT.lt j i → Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → Filter.Tendsto (fun (p : Prod β Real) => HMul.hMul (Flags.Layout.Ray.D R j (Prod.fst p)) (Real.cos (Flags.Layout.Ray.angle R j p))) (Flags.Layout.Ray.sector R w i) Filter.atTop
  t293 : ∀ {α : Type} {β : Type} {g : Filter β} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {i : Fin (HAdd.hAdd n (1 : Nat))} {w : β → Real} {R : Flags.Layout.Ray L g} [Filter.NeBot l], Flags.Layout.Ray.Smooth R → Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → Filter.Eventually (fun (p : Prod β Real) => ∀ (j : Fin (HAdd.hAdd n (1 : Nat))), LE.le j i → Flags.Layout.capped L j → Ne (Flags.Layout.denominator L (Flags.Layout.Ray.anchor R (Prod.fst p)) (Flags.Layout.Ray.test R (Prod.fst p)) j (Flags.point (Flags.Layout.Ray.height R (Prod.fst p)) (Prod.snd p))) (0 : Complex)) (Flags.slab g w)
  t294 : ∀ {α : Type} {β : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {R : Flags.Layout.Ray L g} {i j : Fin (HAdd.hAdd n (1 : Nat))}, Flags.Layout.Ray.Smooth R → LE.le j i → Filter.EventuallyLE g (Flags.Layout.Ray.D R j) (Flags.Layout.Ray.D R i)
  t295 : ∀ {α : Type} {β : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {R : Flags.Layout.Ray L g}, Flags.Layout.Ray.Smooth R → ∀ (i : Fin (HAdd.hAdd n (1 : Nat))), Flags.Layout.Ray.Rates R i
  t296 : ∀ {α : Type} {β : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {i : Fin (HAdd.hAdd n (1 : Nat))} {w : β → Real} {R : Flags.Layout.Ray L g} [Filter.NeBot l], Flags.Layout.Ray.Smooth R → Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → Filter.Eventually (fun (p : Prod β Real) => And (LE.le (HMul.hMul (HDiv.hDiv (Flags.Layout.Ray.Z R i (Prod.fst p)) (2 : Real)) (Real.cos (Flags.Layout.Ray.angle R i p))) (Flags.Layout.Ray.realZ R i p)) (LE.le (Flags.Layout.Ray.realZ R i p) (HMul.hMul (HMul.hMul (2 : Real) (Flags.Layout.Ray.Z R i (Prod.fst p))) (Real.cos (Flags.Layout.Ray.angle R i p))))) (Flags.Layout.Ray.sector R w i)
  t297 : ∀ {β : Type} {g : Filter β} {w : β → Real} {α : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {i j : Fin (HAdd.hAdd n (1 : Nat))} {R : Flags.Layout.Ray L g}, Flags.Layout.Ray.Smooth R → LT.lt j i → Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → Filter.Eventually (fun (p : Prod β Real) => Flags.PhaseComparison (Flags.Layout.Ray.angle R i p) (Flags.Layout.Ray.angle R j p) (Flags.Layout.Ray.D R i (Prod.fst p)) (Flags.Layout.Ray.D R j (Prod.fst p))) (Flags.Layout.Ray.sector R w i)
  t298 : ∀ {α : Type} {β : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {i : Fin (HAdd.hAdd n (1 : Nat))} {w : β → Real} {R : Flags.Layout.Ray L g} [Filter.NeBot l], Flags.Layout.Ray.Smooth R → Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → ∀ (A U : Real), Filter.Eventually (fun (p : Prod β Real) => ∀ (K : Real), Membership.mem (Icc (2 : Real) U) K → LE.le (0 : Real) (Complex.re (Flags.sample (Flags.Layout.Ray.side R i A K) p)) → LE.le (HAdd.hAdd (HMul.hMul A (Finset.sum (Finset.Iio i) fun (j : Fin (HAdd.hAdd n (1 : Nat))) => Flags.Layout.Ray.realZ R j p)) (Flags.Layout.Ray.margin R i U (Prod.fst p))) (Flags.Layout.Ray.realZ R i p)) (Flags.Layout.Ray.sector R w i)
  t299 : ∀ {α : Type} {β : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {i : Fin (HAdd.hAdd n (1 : Nat))} {w : β → Real} {ε : Real} {R : Flags.Layout.Ray L g} [Filter.NeBot l], Flags.Layout.Ray.Smooth R → LT.lt (0 : Real) ε → Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → ∀ (A : Real), Filter.Eventually (fun (p : Prod β Real) => ∀ (K : Real), LE.le (2 : Real) K → And (LT.lt (0 : Real) (HDiv.hDiv (Flags.Layout.Ray.realZ R i p) (2 : Real))) (LE.le (HDiv.hDiv (Flags.Layout.Ray.realZ R i p) (2 : Real)) (Complex.re (Flags.sample (Flags.Layout.Ray.side R i A K) p)))) (Flags.Layout.Ray.inside R w i ε)
  t300 : ∀ {α : Type} {β : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {R : Flags.Layout.Ray L g} {i : Fin (HAdd.hAdd n (1 : Nat))}, Flags.Layout.Ray.Smooth R → Flags.Layout.Ray.Controlled R (Flags.Layout.Ray.strip R i (2 : Real)) i → ∀ {A : Real}, LE.le (0 : Real) A → ∀ (U : Real), Filter.Eventually (fun (a : β) => ∀ (K : Real), Membership.mem (Icc (2 : Real) U) K → Flags.SideInterval (Flags.Layout.Ray.phaseFn R i a) (Flags.Layout.Ray.profile R i A K a) (Flags.Layout.Ray.D R i a) (Flags.Layout.Ray.W R i a)) g
  t301 : ∀ {α : Type} {β : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {i : Fin (HAdd.hAdd n (1 : Nat))} {w : β → Real} {R : Flags.Layout.Ray L g} [Filter.NeBot l], Flags.Layout.Ray.Smooth R → Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → ∀ (U V : Real), Filter.Eventually (fun (p : Prod β Real) => ∀ (K : Real), Membership.mem (Icc (2 : Real) U) K → ∀ (K' : Real), Membership.mem (Icc K V) K' → ∀ (A A' : Real), LE.le A' A → LE.le (HAdd.hAdd (HMul.hMul (HDiv.hDiv (HSub.hSub K' K) (HAdd.hAdd (1 : Real) (HMul.hMul (2 : Real) (HSub.hSub K' K)))) (Flags.Layout.Ray.margin R i U (Prod.fst p))) (Complex.re (Flags.sample (Flags.Layout.Ray.side R i A K) p))) (Complex.re (Flags.sample (Flags.Layout.Ray.side R i A' K') p))) (Flags.Layout.Ray.sector R w i)
  t302 : ∀ {α : Type} {β : Type} {l : Filter α} {g : Filter β} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {j : Fin (HAdd.hAdd n (1 : Nat))} {A U : Real} {N : Nat} [Filter.NeBot l] {R : Flags.Layout.Ray L g} {w : β → Real}, Flags.Layout.Ray.Smooth R → LE.le (0 : Real) A → LT.lt (HAdd.hAdd U (1 : Real)) (Nat.cast N) → Flags.Width g w (Flags.Layout.Ray.D R j) → Flags.Layout.Ray.Controlled R w j → Filter.Eventually (fun (p : Prod β Real) => ∀ (K : Real), Membership.mem (Icc (2 : Real) U) K → And (LE.le (Complex.re (Flags.sample (Flags.Layout.Ray.side R j A K) p)) (Flags.Layout.Ray.realZ R j p)) (LE.le (0 : Real) (Complex.re (Flags.sample (Flags.Layout.Ray.side R j A K) p)) → LE.le (1 : Real) (HMul.hMul (HMul.hMul (2 : Real) (Real.cos (Flags.Layout.Ray.angle R j p))) (HPow.hPow (Flags.Layout.Ray.F R j (Prod.fst p)) N)))) (Flags.Layout.Ray.sector R w j)
  t303 : ∀ {α : Type} {β : Type} {g : Filter β} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {i : Fin (HAdd.hAdd n (1 : Nat))} {ε A C : Real} {R : Flags.Layout.Ray L g} [Filter.NeBot l], Flags.Layout.Ray.Smooth R → LT.lt (HDiv.hDiv Real.pi (2 : Real)) C → Flags.Layout.Ray.Controlled R (Flags.Layout.Ray.strip R i C) i → LT.lt (0 : Real) ε → LE.le (0 : Real) A → ∀ (U : Real), Filter.Eventually (fun (a : β) => ∀ (K : Real), Membership.mem (Icc (2 : Real) U) K → Flags.SideSegment (Flags.Layout.Ray.phaseFn R i a) (Flags.Layout.Ray.profile R i A K a) C (Flags.Layout.Ray.D R i a) ε) g
  t304 : ∀ {α : Type} {β : Type} {g : Filter β} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {R : Flags.Layout.Ray L g} [Filter.NeBot l], Flags.Layout.Ray.Smooth R → ∀ (C : Real) (i : Fin (HAdd.hAdd n (1 : Nat))), Flags.Width g (fun (a : β) => HDiv.hDiv C (Flags.Layout.Ray.D R i a)) (Flags.Layout.Ray.D R i)
  t305 : ∀ {α : Type} {β : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} (R : Flags.Layout.Ray L g) (i : Fin (HAdd.hAdd n (1 : Nat))) (a : β), LT.lt (0 : Real) (Flags.Layout.Ray.Z R i a)
  t306 : ∀ {β : Type} {g : Filter β} {w : β → Real} {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {i : Fin (HAdd.hAdd n (1 : Nat))} (R : Flags.Layout.Ray L g), Filter.Eventually (fun (p : Prod β Real) => LE.le (abs (Flags.Layout.Ray.angle R i p)) (HDiv.hDiv Real.pi (2 : Real))) (Flags.Layout.Ray.sector R w i)
  t307 : ∀ {α : Type} {β : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} (R : Flags.Layout.Ray L g) (i : Fin (HAdd.hAdd n (1 : Nat))) (A : Real) (p : Prod β Real), Eq (Complex.re (Flags.sample (Flags.Layout.Ray.later R i A) p)) (HMul.hMul A (Finset.sum (Finset.Iio i) fun (j : Fin (HAdd.hAdd n (1 : Nat))) => Flags.Layout.Ray.realZ R j p))
  t308 : ∀ {α : Type} {β : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} (R : Flags.Layout.Ray L g) (i : Fin (HAdd.hAdd n (1 : Nat))) (p : Prod β Real), Eq (Flags.Layout.Ray.realZ R i p) (HMul.hMul (Norm.norm (Flags.sample (Flags.Layout.Ray.cZ R i) p)) (Real.cos (Flags.Layout.Ray.angle R i p)))
  t309 : ∀ {α : Type} {β : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {i : Fin (HAdd.hAdd n (1 : Nat))} {w : β → Real} (R : Flags.Layout.Ray L g), Filter.Tendsto Prod.fst (Flags.Layout.Ray.sector R w i) g
  t310 : ∀ {α : Type} {β : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} (R : Flags.Layout.Ray L g) (i : Fin (HAdd.hAdd n (1 : Nat))) (U : Real), Filter.Tendsto (Flags.Layout.Ray.margin R i U) g Filter.atTop
  t311 : ∀ {α : Type} {β : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} (R : Flags.Layout.Ray L g) (i : Fin (HAdd.hAdd n (1 : Nat))) (A K : Real) (p : Prod β Real), Eq (Complex.re (Flags.sample (Flags.Layout.Ray.side R i A K) p)) (HSub.hSub (HSub.hSub (Flags.Layout.Ray.realZ R i p) (Complex.re (Flags.sample (Flags.Layout.Ray.later R i A) p))) (Complex.re (Flags.sample (Flags.Layout.Ray.corr R i K) p)))
  t312 : ∀ {α : Type} {β : Type} {g : Filter β} {w : β → Real} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} (R : Flags.Layout.Ray L g) (i : Fin (HAdd.hAdd n (1 : Nat))), Eq (Flags.Layout.Ray.Slice.path (Flags.Layout.Ray.vertical R w) i) (comp (Flags.scan (Flags.Layout.Ray.pathAt R i) (Flags.Layout.Ray.height R)) Prod.fst)
  t313 : ∀ {M C U ε J K : Real} {N : Nat}, Flags.Layout.Request M C U ε J K N → LE.le (HMul.hMul (8 : Real) (HAdd.hAdd (1 : Real) J)) K
  t314 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {M K A C U ε J c ρ R q Y : Real} {N : Nat}, Flags.Layout.Request M C U ε J K N → LT.lt (0 : Real) M → LT.lt (0 : Real) c → LT.lt (0 : Real) ρ → LE.le (0 : Real) R → LT.lt (0 : Real) q → LE.le (0 : Real) Y → Exists fun (T : Real) => And (LE.le ε (HMul.hMul (HMul.hMul (2 : Real) c) T)) (∀ {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B : Real}, Flags.Layout.Along L a b M A B C U ε N i T → Flags.Layout.Comparisons L a b M K A B C U ε J c ρ R q Y i)
  t315 : ∀ {M C U ε J K : Real} {N : Nat}, Flags.Layout.Request M C U ε J K N → LE.le (8 : Real) K
  t316 : ∀ {M K C U ε J : Real} {N : Nat}, Flags.Layout.Request M C U ε J K N → LT.lt (0 : Real) ε → ∀ {K' : Real}, LE.le K K' → Flags.Layout.Request M C U ε J K' N
  t317 : ∀ {M C U ε J K : Real} {N : Nat}, Flags.Layout.Request M C U ε J K N → LE.le (8 : Real) (HMul.hMul K ε)
  t318 : ∀ {M C U ε J K : Real} {N : Nat}, Flags.Layout.Request M C U ε J K N → LT.lt (HAdd.hAdd U (1 : Real)) (Nat.cast N)
  t319 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B C A K ε : Real}, Flags.Layout.ShapeGeometry L a b i B C A K ε → ∀ {u : Real}, LE.le (Neg.neg B) u → Flags.SideSegment (Flags.Layout.phase L a b i u) (Flags.Layout.sideRe L a b i A K u) C (Flags.Layout.rate L a b i u) ε
  t320 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B C A K ε : Real}, Flags.Layout.ShapeGeometry L a b i B C A K ε → ∀ {s : Complex}, Membership.mem (Flags.closedRegion B (Flags.Layout.sideLevel L a b i A K)) s → And (Membership.mem (Flags.Layout.angularStrip L a b i B C) s) (And (LT.lt (abs (Complex.im (Flags.Layout.path L a b i s))) (HDiv.hDiv Real.pi (2 : Real))) (LE.le (0 : Real) (Complex.re (Flags.Layout.sideFn L a b i A K s))))
  t321 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B C A K ε δ : Real}, Flags.Layout.ShapeGeometry L a b i B C A K δ → LT.lt (0 : Real) ε → LE.le ε δ → Flags.Layout.GoodLevels L a b i B ε (Flags.Layout.innerLevel L a b i B ε)
  t322 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B C A K ε : Real}, Flags.Layout.ShapeGeometry L a b i B C A K ε → ∀ {u v : Real}, LE.le (Neg.neg B) u → LE.le (abs v) (HDiv.hDiv C (Flags.Layout.rate L a b i u)) → Eq (Flags.Layout.phase L a b i u (abs v)) (abs (Flags.Layout.phase L a b i u v))
  t323 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B C A K ε : Real}, Flags.Layout.ShapeGeometry L a b i B C A K ε → ∀ (u : Real), LE.le (Neg.neg B) u → ContDiffAt Real (1 : WithTop ENat) (Flags.Layout.rate L a b i) u
  t324 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B C A K ε : Real}, Flags.Layout.ShapeGeometry L a b i B C A K ε → ∀ (u : Real), LE.le (Neg.neg (HAdd.hAdd B (1 : Real))) u → Flags.SideSegment (Flags.Layout.phase L a b i u) (Flags.Layout.sideRe L a b i A K u) C (Flags.Layout.rate L a b i u) ε
  t325 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B C A K ε : Real}, Flags.Layout.ShapeGeometry L a b i B C A K ε → ∀ {u v : Real}, LE.le (Neg.neg B) u → LE.le (abs v) (HDiv.hDiv (Min.min C (2 : Real)) (Flags.Layout.rate L a b i u)) → And (Iff (LT.lt (0 : Real) (Flags.Layout.sideRe L a b i A K u v)) (LT.lt (abs v) (Flags.Layout.sideLevel L a b i A K u))) (Iff (LT.lt (Flags.Layout.sideRe L a b i A K u v) (0 : Real)) (LT.lt (Flags.Layout.sideLevel L a b i A K u) (abs v)))
  t326 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B C A K ε : Real}, Flags.Layout.ShapeGeometry L a b i B C A K ε → ∀ (u : Real), LE.le (Neg.neg (HAdd.hAdd B (1 : Real))) u → ∀ (v : Real), LE.le (abs v) (HDiv.hDiv C (Flags.Layout.rate L a b i u)) → And (LT.lt (0 : Real) (Complex.re (Flags.Layout.path L a b i (Flags.point u v)))) (∀ (j : Fin (HAdd.hAdd n (1 : Nat))), LE.le j i → ContDiffAt Real (1 : WithTop ENat) (Flags.Layout.path L a b j) (Flags.point u v))
  t327 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B C A K ε : Real}, Flags.Layout.ShapeGeometry L a b i B C A K ε → ∀ (u : Real), LE.le (Neg.neg (HAdd.hAdd B (1 : Real))) u → ∀ (v : Real), LE.le (abs v) (HDiv.hDiv C (Flags.Layout.rate L a b i u)) → ∀ (j : Fin (HAdd.hAdd n (1 : Nat))), Flags.Layout.dep L j → Eq (b j (DFunLike.coe (starRingEnd Complex) (Flags.point u v))) (DFunLike.coe (starRingEnd Complex) (b j (Flags.point u v)))
  t328 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {M U ε : Real} {N : Nat} {j : Fin (HAdd.hAdd n (1 : Nat))} {t : Real} {F D : Fin (HAdd.hAdd n (1 : Nat)) → Real} {z : Fin (HAdd.hAdd n (1 : Nat)) → Complex} {side : Fin (HAdd.hAdd n (1 : Nat)) → Real → Real}, Flags.Layout.Strip L M U ε N j t F D z side → ∀ (r : Fin (HAdd.hAdd n (1 : Nat))), Flags.Layout.dep L r → Eq (Flags.Layout.child L r) j → ∀ (p : Real), Membership.mem (Icc (2 : Real) U) p → LE.le (0 : Real) (side j p) → LE.le (HMul.hMul (HMul.hMul (16 : Real) (Real.cos (Complex.im (z j)))) (Real.exp (F j))) (HMul.hMul M (Complex.re (z r)))
  t329 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {M U ε : Real} {N : Nat} {j : Fin (HAdd.hAdd n (1 : Nat))} {t : Real} {F D : Fin (HAdd.hAdd n (1 : Nat)) → Real} {z : Fin (HAdd.hAdd n (1 : Nat)) → Complex} {side : Fin (HAdd.hAdd n (1 : Nat)) → Real → Real}, Flags.Layout.Strip L M U ε N j t F D z side → LE.le (abs (Complex.im (z j))) (HMul.hMul (2 : Real) (HMul.hMul (abs t) (D j)))
  t330 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {M U ε : Real} {N : Nat} {j : Fin (HAdd.hAdd n (1 : Nat))} {t : Real} {F D : Fin (HAdd.hAdd n (1 : Nat)) → Real} {z : Fin (HAdd.hAdd n (1 : Nat)) → Complex} {side : Fin (HAdd.hAdd n (1 : Nat)) → Real → Real}, Flags.Layout.Strip L M U ε N j t F D z side → LE.le (abs (HSub.hSub (Complex.re (z j)) (F j))) (1 : Real)
  t331 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {M U ε : Real} {N : Nat} {j : Fin (HAdd.hAdd n (1 : Nat))} {t : Real} {F D : Fin (HAdd.hAdd n (1 : Nat)) → Real} {z : Fin (HAdd.hAdd n (1 : Nat)) → Complex} {side : Fin (HAdd.hAdd n (1 : Nat)) → Real → Real}, Flags.Layout.Strip L M U ε N j t F D z side → LE.le (abs (Complex.im (z j))) (HDiv.hDiv Real.pi (2 : Real))
  t332 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {M U ε : Real} {N : Nat} {j : Fin (HAdd.hAdd n (1 : Nat))} {t : Real} {F D : Fin (HAdd.hAdd n (1 : Nat)) → Real} {z : Fin (HAdd.hAdd n (1 : Nat)) → Complex} {side : Fin (HAdd.hAdd n (1 : Nat)) → Real → Real}, Flags.Layout.Strip L M U ε N j t F D z side → ∀ (r : Fin (HAdd.hAdd n (1 : Nat))), Flags.Layout.dep L r → Eq (Flags.Layout.child L r) j → LE.le (HSub.hSub (F r) (Complex.re (z r))) (HMul.hMul (HPow.hPow (F r) (9 / 8 : Real)) (HPow.hPow t (2 : Nat)))
  t333 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {M U ε : Real} {N : Nat} {j : Fin (HAdd.hAdd n (1 : Nat))} {t : Real} {F D : Fin (HAdd.hAdd n (1 : Nat)) → Real} {z : Fin (HAdd.hAdd n (1 : Nat)) → Complex} {side : Fin (HAdd.hAdd n (1 : Nat)) → Real → Real}, Flags.Layout.Strip L M U ε N j t F D z side → ∀ (p : Real), Membership.mem (Icc (2 : Real) U) p → LE.le (side j p) (Complex.re (Complex.exp (z j)))
  t334 : ∀ (m : Nat) (s : Complex), AnalyticAt Complex (Nat.iterate Complex.exp m) s
  t335 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {j : Fin (HAdd.hAdd n (1 : Nat))} {ε : Real} {z : Complex}, LT.lt (0 : Real) (Flags.Layout.rate L a b j (Complex.re z)) → Membership.mem (Flags.Layout.goodCollar L a b j ε) z → LE.le (HMul.hMul (HDiv.hDiv (Real.exp (Flags.Layout.realPath L a b j (Complex.re z))) (2 : Real)) (Flags.Layout.cosine L a b j z)) (Flags.Layout.reScale L a b j z) → LE.le (Flags.Layout.reScale L a b j z) (HMul.hMul (HMul.hMul (2 : Real) (Real.exp (Flags.Layout.realPath L a b j (Complex.re z)))) (Flags.Layout.cosine L a b j z)) → And (LE.le (0 : Real) (Flags.Layout.junctionWeight L a b j (Complex.re z))) (And (LE.le (HMul.hMul (HDiv.hDiv ε (3 : Real)) (Flags.Layout.junctionWeight L a b j (Complex.re z))) (Flags.Layout.reScale L a b j z)) (LE.le (Flags.Layout.reScale L a b j z) (HMul.hMul (HMul.hMul (3 : Real) ε) (Flags.Layout.junctionWeight L a b j (Complex.re z)))))
  t336 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n), Exists fun (M : Real) => Flags.Layout.Fixed L M
  t337 : ∀ (M C U ε J : Real), LE.le (2 : Real) U → LT.lt (0 : Real) ε → Exists fun (K : Real) => Exists fun (N : Nat) => Flags.Layout.Request M C U ε J K N
  t338 : ∀ (M : Real), LT.lt (0 : Real) (Flags.Layout.extent M)
  t339 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) [Filter.NeBot l], Filter.Eventually (fun (x : α) => Flags.Layout.FixedAnchor L x) l
  t340 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) (i : Fin (HAdd.hAdd n (1 : Nat))) (B M : Real) {A : Real} (U : Real) [Filter.NeBot l], LE.le (0 : Real) A → Filter.Eventually (fun (a : α) => ∀ (b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex), Flags.Layout.Holo L (HAdd.hAdd B (1 : Real)) M b → ∀ (K : Real), Membership.mem (Icc (2 : Real) U) K → ∀ (m : Nat), Flags.Layout.pathBandGeometry L a b i B A K m) l
  t341 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) {i : Fin (HAdd.hAdd n (1 : Nat))} {B M : Real} [Filter.NeBot l] {w : Flags.Layout.Packet L B M → Real}, Flags.Width (Flags.Layout.packets L B M) w (Flags.Layout.Ray.D (Flags.Layout.forward L B M) i) → Flags.Layout.Ray.Controlled (Flags.Layout.forward L B M) w i
  t342 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) {i r : Fin (HAdd.hAdd n (1 : Nat))} [Filter.NeBot l] (B M C : Real) (k : Nat), LE.le i r → Exists fun (K : Real) => And (LT.lt (0 : Real) K) (∀ (ε : Real), GT.gt ε (0 : Real) → Filter.Eventually (fun (a : α) => ∀ (b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex), Flags.Layout.Holo L B M b → ∀ (s : Complex), Membership.mem (Flags.Layout.angularStrip L a b r B C) s → Flags.Estimate (Flags.Layout.path L a b i) s (Flags.Layout.realPath L a b i (Complex.re s)) (Flags.Layout.rate L a b i (Complex.re s)) k K ε) l)
  t343 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) [Filter.NeBot l] (B M : Real), Filter.Eventually (fun (a : α) => ∀ (b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex), Flags.Layout.Holo L B M b → ∀ (u : Real), LE.le (Neg.neg B) u → ∀ (i : Fin (HAdd.hAdd n (1 : Nat))), And (Flags.PointRate (Flags.Layout.realPath L a b i) u) (∀ (j : Fin (HAdd.hAdd n (1 : Nat))), LT.lt j i → Flags.PointRate (HSub.hSub (Flags.Layout.realPath L a b i) (Flags.Layout.realPath L a b j)) u)) l
  t344 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) {W : Real} [Filter.NeBot l] (B Y : Real) (i : Fin (HAdd.hAdd n (1 : Nat))), LT.lt (0 : Real) W → Filter.Eventually (fun (a : α) => ∀ (b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex), Flags.Layout.Holo L (HAdd.hAdd B (1 : Real)) Y b → Flags.Layout.SlabData L a b i (Flags.envelope (Neg.neg B) (Flags.Layout.rate L a b (Flags.Layout.prev i))) (Flags.Layout.path L a b i) (Neg.neg B) W) l
  t345 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) (B M : Real), Flags.Layout.Ray.Smooth (Flags.Layout.forward L B M)
  t346 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) (i : Fin (HAdd.hAdd n (1 : Nat))) (B M : Real) {A : Real} (U : Real) [Filter.NeBot l], LE.le (0 : Real) A → ∀ (m : Nat), LE.le (1 : Nat) m → Filter.Eventually (fun (a : α) => ∀ (b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex), Flags.Layout.Holo L (HAdd.hAdd B (1 : Real)) M b → ∀ (K : Real), Membership.mem (Icc (2 : Real) U) K → Exists fun (P : CauchyGreen.Band) => And (Eq (CauchyGreen.Band.f P) (Flags.Layout.path L a b i)) (And (Eq (CauchyGreen.Band.L P) (Flags.Layout.sideFn L a b i A K)) (And (Eq (CauchyGreen.Band.O P) (Flags.envelope (Neg.neg B) (Flags.Layout.rate L a b i))) (And (Eq (CauchyGreen.Band.D P) (CauchyGreen.Band.O P)) (And (Eq (CauchyGreen.Band.order P) m) (And (Eq (CauchyGreen.Band.b P) (Neg.neg B)) (And (Eq (CauchyGreen.Band.δ P) (0 : Real)) (And (Eq (CauchyGreen.Band.v P) (Flags.Layout.sideLevel L a b i A K)) (And (Eq (CauchyGreen.Band.m P) (Flags.steepness (Flags.Layout.velocity L a b i))) (∀ (z : Complex), Membership.mem (CauchyGreen.Band.W P) z → And (LE.le (Neg.neg B) (Complex.re z)) (And (LE.le (abs (Complex.im z)) (HDiv.hDiv (2 : Real) (Flags.Layout.rate L a b i (Complex.re z)))) (LE.le (abs (Complex.im (CauchyGreen.Band.f P z))) (HDiv.hDiv Real.pi (2 : Real)))))))))))))) l
  t347 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) (i : Fin (HAdd.hAdd n (1 : Nat))) (B : Real) {C A ε : Real} [Filter.NeBot l] (M U : Real), LT.lt (HDiv.hDiv Real.pi (2 : Real)) C → LE.le (0 : Real) A → LT.lt (0 : Real) ε → Filter.Eventually (fun (a : α) => ∀ (b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex), Flags.Layout.Holo L (HAdd.hAdd B (1 : Real)) M b → ∀ (K : Real), Membership.mem (Icc (2 : Real) U) K → Flags.Layout.Geometry L a b i B C A K ε) l
  t348 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) [Filter.NeBot l] (B M C : Real) (i : Fin (HAdd.hAdd n (1 : Nat))), Filter.Eventually (fun (a : α) => ∀ (b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex), Flags.Layout.Holo L B M b → ∀ (u : Real), LE.le (Neg.neg B) u → ∀ (v : Real), LE.le (abs v) (HDiv.hDiv C (Flags.Layout.rate L a b i u)) → And (Membership.mem (Flags.window B) (Flags.point u v)) (And (LT.lt (0 : Real) (Complex.re (Flags.Layout.path L a b i (Flags.point u v)))) (∀ (j : Fin (HAdd.hAdd n (1 : Nat))), LE.le j i → AnalyticAt Complex (Flags.Layout.path L a b j) (Flags.point u v)))) l
  t349 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B : Real}, (∀ (u : Real), LE.le (Neg.neg B) u → Flags.PointRate (Flags.Layout.realPath L a b i) u) → Filter.Tendsto (Flags.Layout.junctionWeight L a b i) Filter.atTop Filter.atTop
  t350 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) {B M : Real} {P : Flags.Layout.Packet L B M → Prop}, Iff (Filter.Eventually (fun (p : Flags.Layout.Packet L B M) => P p) (Flags.Layout.packets L B M)) (Filter.Eventually (fun (a : α) => ∀ (b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex) (h : Flags.Layout.Holo L B M b) (u : Real) (hu : LE.le (Neg.neg B) u), P { fst := a, snd := { fst := ⟨b, h⟩, snd := ⟨u, hu⟩ } }) l)
  t351 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) {i : Fin (HAdd.hAdd n (1 : Nat))} {C : Real} (B M : Real) {P : α → (Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex) → Complex → Prop}, (have R := Flags.Layout.forward L (HAdd.hAdd B (1 : Real)) M; Filter.Eventually (fun (p : Prod (Flags.Layout.Packet L (HAdd.hAdd B (1 : Real)) M) Real) => P (Prod.fst (Prod.fst p)) (Subtype.val (Prod.fst (Prod.snd (Prod.fst p)))) (Flags.point (Subtype.val (Prod.snd (Prod.snd (Prod.fst p)))) (Prod.snd p))) (Flags.Layout.Ray.sector R (Flags.Layout.Ray.strip R i C) i)) → Filter.Eventually (fun (a : α) => ∀ (b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex), Flags.Layout.Holo L (HAdd.hAdd B (1 : Real)) M b → ∀ (z : Complex), Membership.mem (Flags.Layout.angularStrip L a b i B C) z → LE.le (abs (Complex.im (Flags.Layout.path L a b i z))) (HDiv.hDiv Real.pi (2 : Real)) → P a b z) l
  t352 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {s : Complex} {p : Fin (HAdd.hAdd n (1 : Nat))}, (∀ (j : Fin (HAdd.hAdd n (1 : Nat))), LE.le j p → Flags.Layout.dep L j → AnalyticAt Complex (b j) s) → (∀ (j : Fin (HAdd.hAdd n (1 : Nat))), LE.le j p → Flags.Layout.capped L j → Ne (Flags.Layout.denominator L a b j s) (0 : Complex)) → ∀ (i : Fin (HAdd.hAdd n (1 : Nat))), LE.le i p → AnalyticAt Complex (Flags.Layout.path L a b i) s
  t353 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex}, Flags.Layout.Ready L a → ∀ (u : Real), (∀ (i : Fin (HAdd.hAdd n (1 : Nat))), Flags.Layout.dep L i → Eq (Complex.im (b i (Complex.ofReal u))) (0 : Real)) → (∀ (i : Fin (HAdd.hAdd n (1 : Nat))), Flags.Layout.dep L i → AnalyticAt Complex (b i) (Complex.ofReal u)) → ∀ (i : Fin (HAdd.hAdd n (1 : Nat))), AnalyticAt Complex (Flags.Layout.path L a b i) (Complex.ofReal u)
  t354 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {s : Complex} (a : α), (∀ (i : Fin (HAdd.hAdd n (1 : Nat))), Flags.Layout.dep L i → Eq (b i (DFunLike.coe (starRingEnd Complex) s)) (DFunLike.coe (starRingEnd Complex) (b i s))) → ∀ (i : Fin (HAdd.hAdd n (1 : Nat))), Eq (Flags.Layout.path L a b i (DFunLike.coe (starRingEnd Complex) s)) (DFunLike.coe (starRingEnd Complex) (Flags.Layout.path L a b i s))
  t355 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) (a : α) (i : Fin (HAdd.hAdd n (1 : Nat))) (b s : Complex) (F : Fin (HAdd.hAdd n (1 : Nat)) → Complex), Eq (Flags.Layout.rule L a i (DFunLike.coe (starRingEnd Complex) b) (DFunLike.coe (starRingEnd Complex) s) (comp (DFunLike.coe (starRingEnd Complex)) F)) (DFunLike.coe (starRingEnd Complex) (Flags.Layout.rule L a i b s F))
  t356 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) {i : Fin (HAdd.hAdd n (1 : Nat))} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {s : Complex} (a : α), (∀ (i : Fin (HAdd.hAdd n (1 : Nat))), Flags.Layout.dep L i → Eq (b i (DFunLike.coe (starRingEnd Complex) s)) (DFunLike.coe (starRingEnd Complex) (b i s))) → LT.lt (0 : Real) (Complex.re (Flags.Layout.path L a b i s)) → ∀ (A K : Real), Eq (Flags.Layout.sideFn L a b i A K (DFunLike.coe (starRingEnd Complex) s)) (DFunLike.coe (starRingEnd Complex) (Flags.Layout.sideFn L a b i A K s))
  t357 : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {B W K : Real} {i : Fin (HAdd.hAdd n (1 : Nat))}, LT.lt (0 : Real) W → LE.le (0 : Real) K → LE.le (HMul.hMul (HMul.hMul (HMul.hMul Maximum.correctionConstant K) (Real.exp (HAdd.hAdd B (1 : Real)))) (HAdd.hAdd (1 : Real) (HMul.hMul (2 : Real) (HAdd.hAdd W (1 : Real))))) (1 / 2 : Real) → (∀ (u : Real), LE.le (Neg.neg B) u → LT.lt (0 : Real) (Flags.Layout.rate L a b (Flags.Layout.prev i) u)) → (∀ (z : Complex), LE.le (Neg.neg B) (Complex.re z) → LE.le (HMul.hMul (HMul.hMul (4 : Real) (abs (Complex.im z))) (Flags.Layout.rate L a b (Flags.Layout.prev i) (Complex.re z))) (1 : Real) → LE.le (abs (Complex.im (Flags.Layout.path L a b (Flags.Layout.prev i) z))) (1 / 2 : Real)) → (∀ (u : Real), LE.le (Neg.neg (HAdd.hAdd B (1 : Real))) u → And (LE.le (1 : Real) (Flags.Layout.rate L a b i u)) (ContinuousAt (Flags.Layout.rate L a b i) u)) → (∀ (z : Complex), Membership.mem (Flags.Layout.angularStrip L a b i (HAdd.hAdd B (1 : Real)) (HAdd.hAdd W (1 : Real))) z → And (ContDiffAt Real (1 : WithTop ENat) (Flags.Layout.path L a b i) z) (LE.le (Norm.norm (CauchyGreen.dbar (Flags.Layout.path L a b i) z)) (HMul.hMul K (Real.exp (Neg.neg (Complex.re z)))))) → (∀ (z : Complex), Membership.mem (Flags.Layout.angularStrip L a b i B W) z → And (LE.le (abs (HSub.hSub (Complex.re (Flags.Layout.path L a b i z)) (Flags.Layout.realPath L a b i (Complex.re z)))) (1 / 2 : Real)) (LE.le (abs (HSub.hSub (Complex.im (Flags.Layout.path L a b i z)) (HMul.hMul (Complex.im z) (Flags.Layout.rate L a b i (Complex.re z))))) (1 / 2 : Real))) → Exists fun (ψ : Complex → Complex) => Flags.Layout.SlabData L a b i (Flags.envelope (Neg.neg B) (Flags.Layout.rate L a b (Flags.Layout.prev i))) ψ (Neg.neg B) W
  t358 : ∀ {β : Type} {g : Filter β} {t x : β → Real} {F : Flags.VPath β} {m k : Nat}, Flags.LogJet m g t F x → Filter.Tendsto x g Filter.atTop → ∀ {ε : Real}, LT.lt (0 : Real) ε → LE.le k m → Asymptotics.IsLittleO g (Flags.jet t F k) fun (a : β) => HPow.hPow (x a) (HAdd.hAdd (1 : Real) ε)
  t359 : ∀ {θ φ D d : Real}, Flags.PhaseComparison θ φ D d → LE.le (HAdd.hAdd (HMul.hMul D (Real.cos θ)) (HSub.hSub D d)) (HMul.hMul (HMul.hMul (16 : Real) D) (Real.cos φ))
  t360 : ∀ {θ φ D d ε : Real}, Flags.PhaseComparison θ φ D d → LT.lt (0 : Real) ε → LT.lt (0 : Real) D → LE.le d D → LE.le ε (HMul.hMul D (Real.cos θ)) → LE.le (Real.cos φ) (HMul.hMul (HMul.hMul (8 : Real) (HAdd.hAdd (1 : Real) (HDiv.hDiv (HSub.hSub D d) ε))) (Real.cos θ))
  t361 : ∀ {F : Real → Real} {A : Real}, (∀ (u : Real), LE.le A u → Flags.PointRate F u) → ∀ {u v : Real}, LE.le A u → LE.le u v → LE.le (HMul.hMul (Real.exp (HDiv.hDiv (HSub.hSub v u) (2 : Real))) (F u)) (F v)
  t362 : ∀ {F : Real → Real} {A : Real}, (∀ (u : Real), LE.le A u → Flags.PointRate F u) → Filter.Tendsto F Filter.atTop Filter.atTop
  t363 : ∀ {F : Real → Real} {A : Real}, (∀ (u : Real), LE.le A u → Flags.PointRate F u) → Filter.Tendsto (deriv F) Filter.atTop Filter.atTop
  t364 : ∀ {β : Type} {g : Filter β} {x d : β → Real}, Flags.RateBounds g x d → Filter.Tendsto x g Filter.atTop
  t365 : ∀ {β : Type} {g : Filter β} {x d : β → Real}, Flags.RateBounds g x d → Filter.Eventually (fun (a : β) => LE.le (HDiv.hDiv (x a) (2 : Real)) (d a)) g
  t366 : ∀ {β : Type} {g : Filter β} {x d : β → Real}, Flags.RateBounds g x d → Asymptotics.IsLittleO g d (Flags.square x)
  t367 : ∀ {α : Type} {ι : Type} {l : Filter α} [Countable ι] {P : ι → Filter α → Prop}, (∀ (i : ι), Flags.Records l (P i)) → Flags.Records l fun (k : Filter α) => ∀ (i : ι), P i k
  t368 : ∀ {α : Type} {l : Filter α} {p : α → Prop}, Filter.Eventually (fun (a : α) => p a) l → Flags.Records l fun (k : Filter α) => Filter.Eventually (fun (a : α) => p a) k
  t369 : ∀ {α : Type} {l : Filter α} {P : Filter α → Prop} [Filter.NeBot l] {a : Nat → α}, LE.le l (Filter.map a Filter.atTop) → Flags.Records l P → Exists fun (σ : Nat → Nat) => And (StrictMono σ) (P (Filter.map (comp a σ) Filter.atTop))
  t370 : ∀ {α : Type} {ι : Type} {l : Filter α} {S : Finset ι} {P : ι → Filter α → Prop}, (∀ (i : ι), Membership.mem S i → Flags.Records l (P i)) → Flags.Records l fun (k : Filter α) => ∀ (i : ι), Membership.mem S i → P i k
  t371 : ∀ {α : Type} {l : Filter α} {P Q : Filter α → Prop}, Flags.Records l P → (∀ (k : Filter α), P k → Q k) → Flags.Records l Q
  t372 : ∀ {n : Nat} {R : Type} [inst : CommRing R] {x : Flags.Series (HAdd.hAdd n (1 : Nat)) R}, Flags.Series.Nonnegative x → ∀ {a : Real}, LT.lt a (0 : Real) → Eq (Flags.Series.child x a) (0 : Flags.Series n R)
  t373 : ∀ {n : Nat} {R : Type} [inst : CommRing R] {x : Flags.Series (HAdd.hAdd n (1 : Nat)) R}, Flags.Series.Nonnegative x → Flags.Series.Nonnegative (Flags.Series.child x (0 : Real))
  t374 : ∀ {n : Nat} {R : Type} [inst : CommRing R] (x y : Flags.Series (HAdd.hAdd n (1 : Nat)) R) (a : Real), Eq (Flags.Series.child (HAdd.hAdd x y) a) (HAdd.hAdd (Flags.Series.child x a) (Flags.Series.child y a))
  t375 : ∀ {n : Nat} {R : Type} [inst : CommRing R] (f : Real → Flags.Series n R) (hf : Flags.LeftFinite (support f)) (a : Real), Eq (Flags.Series.child (Flags.Series.assemble f hf) a) (f a)
  t376 : ∀ {n : Nat} {R : Type} [inst : CommRing R] {x y : Flags.Series (HAdd.hAdd n (1 : Nat)) R}, (∀ (a : Real), Eq (Flags.Series.child x a) (Flags.Series.child y a)) → Eq x y
  t377 : ∀ {n : Nat} {R : Type} [inst : CommRing R] (x y : Flags.Series (HAdd.hAdd n (1 : Nat)) R) (a : Real), Eq (Flags.Series.child (HMul.hMul x y) a) (Finset.sum (Flags.Series.childPairs x y a) fun (p : Prod Real Real) => HMul.hMul (Flags.Series.child x (Prod.fst p)) (Flags.Series.child y (Prod.snd p)))
  t378 : ∀ {n : Nat} {R : Type} [inst : CommRing R] (x y : Flags.Series n R) (a : Flags.Exponent n), Eq (Flags.Series.coeff (HMul.hMul x y) a) (Finset.sum (Flags.Series.pairs x y a) fun (p : Prod (Flags.Exponent n) (Flags.Exponent n)) => HMul.hMul (Flags.Series.coeff x (Prod.fst p)) (Flags.Series.coeff y (Prod.snd p)))
  t379 : ∀ {n : Nat} {R : Type} [inst : CommRing R] (ν : Flags.Exponent n) (x : Flags.Series n R) (a : Flags.Exponent n), Eq (Flags.Series.coeff (Flags.Series.shift ν x) a) (Flags.Series.coeff x (HAdd.hAdd ν a))
  t380 : ∀ {n : Nat} {R : Type} [inst : CommRing R] {ι : Type} (I : Finset ι) (x : ι → Flags.Series n R) (a : Flags.Exponent n), Eq (Flags.Series.coeff (Finset.sum I fun (i : ι) => x i) a) (Finset.sum I fun (i : ι) => Flags.Series.coeff (x i) a)
  t381 : ∀ {n : Nat} {R : Type} [inst : CommRing R] {x y : Flags.Series (HAdd.hAdd n (1 : Nat)) R} {a : Real} {p : Prod Real Real}, Iff (Membership.mem (Flags.Series.childPairs x y a) p) (And (Membership.mem (Flags.Series.children x) (Prod.fst p)) (And (Membership.mem (Flags.Series.children y) (Prod.snd p)) (Eq (HAdd.hAdd (Prod.fst p) (Prod.snd p)) a)))
  t382 : ∀ {n : Nat} {R : Type} [inst : CommRing R] {x y : Flags.Series n R} {a : Flags.Exponent n} {p : Prod (Flags.Exponent n) (Flags.Exponent n)}, Iff (Membership.mem (Flags.Series.pairs x y a) p) (And (Ne (Flags.Series.coeff x (Prod.fst p)) (0 : R)) (And (Ne (Flags.Series.coeff y (Prod.snd p)) (0 : R)) (Eq (HAdd.hAdd (Prod.fst p) (Prod.snd p)) a)))
  t383 : ∀ {θ S : Real → Real} {C D ε : Real}, Flags.SideSegment θ S C D ε → ∀ {t : Real}, Membership.mem (Icc (0 : Real) (HDiv.hDiv (Min.min C (2 : Real)) D)) t → And (Iff (LT.lt (0 : Real) (S t)) (LT.lt t (Flags.sideHeight S))) (Iff (LT.lt (S t) (0 : Real)) (LT.lt (Flags.sideHeight S) t))
  t384 : ∀ {n : Nat} {R : Type} [inst : CommRing R] (S : Flags.Spectrum n) {x y : Flags.Series n R}, Flags.Spectrum.On S x → Flags.Spectrum.On S y → ∀ (a : Flags.Exponent n), Eq (Flags.Series.coeff (HMul.hMul x y) a) (Finset.sum (Flags.Spectrum.splits S a) fun (p : Prod (Flags.Exponent n) (Flags.Exponent n)) => HMul.hMul (Flags.Series.coeff x (Prod.fst p)) (Flags.Series.coeff y (Prod.snd p)))
  t385 : ∀ {n : Nat} {R : Type} [inst : CommRing R] (S : Flags.Spectrum n) {x : Flags.Series n R}, Flags.Spectrum.On S x → Eq (Flags.Series.coeff x (0 : Flags.Exponent n)) (0 : R) → Flags.Spectrum.Increment S x
  t386 : ∀ {n : Nat} {I : Type} (S : Flags.Spectrum n) [inst : Finite I] {w : List I} {a : Flags.Exponent n}, Iff (Membership.mem (Flags.Spectrum.words S I a) w) (Flags.Spectrum.permits S w a)
  t387 : ∀ {n : Nat} {R : Type} [inst : CommRing R] (S : Flags.Spectrum n) {x y : Flags.Series n R}, Flags.Spectrum.Increment S x → Flags.Spectrum.On S y → Flags.Spectrum.Increment S (HMul.hMul x y)
  t388 : ∀ {n : Nat} (self : Flags.Spectrum n) {a : Flags.Exponent n}, Membership.mem (Flags.Spectrum.M self) a → LE.le (0 : Flags.Exponent n) a
  t389 : ∀ {n : Nat} {R : Type} [inst : CommRing R] (S : Flags.Spectrum n) {x y : Flags.Series n R}, Flags.Spectrum.On S x → Flags.Spectrum.On S y → Flags.Spectrum.On S (HMul.hMul x y)
  t390 : ∀ {n : Nat} {R : Type} [inst : CommRing R] (S : Flags.Spectrum n) {x : Flags.Series n R}, Flags.Spectrum.On S x → Flags.Series.Nonnegative x
  t391 : ∀ {n : Nat} {R : Type} [inst : CommRing R] (S : Flags.Spectrum n) (r : R), Flags.Spectrum.On S (Flags.Series.single (0 : Flags.Exponent n) r)
  t392 : ∀ {β : Type} {g : Filter β} {w x d : β → Real} {F : Flags.VPath β}, Flags.Vertical g w F x d → Flags.Width g w d → Filter.Tendsto (fun (p : Prod β Real) => HSub.hSub (Complex.im (Flags.sample F p)) (HMul.hMul (Prod.snd p) (d (Prod.fst p)))) (Flags.slab g w) (nhds (0 : Real))
  t393 : ∀ {β : Type} {g : Filter β} {w x d : β → Real} {F : Flags.VPath β}, Flags.Vertical g w F x d → Flags.Width g w d → Asymptotics.IsBigO (Flags.slab g w) (fun (p : Prod β Real) => Complex.exp (Flags.sample F p)) fun (p : Prod β Real) => Real.exp (x (Prod.fst p))
  t394 : ∀ {β : Type} {g : Filter β} {w x d : β → Real} {F : Flags.VPath β}, Flags.Vertical g w F x d → Filter.Tendsto x g Filter.atTop → Flags.Width g w d → ∀ (M : Real), Filter.Eventually (fun (p : Prod β Real) => And (LE.le M (Complex.re (Flags.sample F p))) (And (LE.le (HDiv.hDiv (x (Prod.fst p)) (2 : Real)) (Norm.norm (Flags.sample F p))) (LE.le (Norm.norm (Flags.sample F p)) (HMul.hMul (2 : Real) (x (Prod.fst p)))))) (Flags.slab g w)
  t395 : ∀ {β : Type} {g : Filter β} {w : β → Real} {F : Flags.VPath β} {x d : β → Real}, Flags.Vertical g w F x d → Filter.Tendsto (fun (p : Prod β Real) => HDiv.hDiv (Flags.slope F p) (Flags.base d p)) (Flags.slab g w) (nhds Complex.I)
  t396 : ∀ {β : Type} {g : Filter β} {w x d : β → Real} {F : Flags.VPath β}, Flags.Vertical g w F x d → Filter.Eventually (fun (p : Prod β Real) => And (LE.le (0 : Real) (Flags.signed (Prod.snd p) (Complex.im (Flags.sample F p)))) (And (LE.le (HDiv.hDiv (HMul.hMul (abs (Prod.snd p)) (d (Prod.fst p))) (2 : Real)) (Flags.signed (Prod.snd p) (Complex.im (Flags.sample F p)))) (LE.le (Flags.signed (Prod.snd p) (Complex.im (Flags.sample F p))) (HMul.hMul (2 : Real) (HMul.hMul (abs (Prod.snd p)) (d (Prod.fst p))))))) (Flags.slab g w)
  t397 : ∀ {β : Type} {g : Filter β} {w : β → Real} {F : Flags.VPath β} {x d : β → Real}, Flags.Vertical g w F x d → Filter.Eventually (fun (a : β) => LT.lt (0 : Real) (d a)) g
  t398 : ∀ {β : Type} {g : Filter β} {w : β → Real} {F : Flags.VPath β} {x d : β → Real}, Flags.Vertical g w F x d → (Asymptotics.IsBigO g (HMul.hMul w d) fun (x : β) => (1 : Real)) → Filter.Tendsto (fun (p : Prod β Real) => HSub.hSub (Complex.re (Flags.sample F p)) (x (Prod.fst p))) (Flags.slab g w) (nhds (0 : Real))
  t399 : ∀ {β : Type} {g : Filter β} {w d e : β → Real}, Flags.Width g w d → Asymptotics.IsBigO g e d → Flags.Width g w e
  t400 : ∀ {β : Type} {g : Filter β} {w d : β → Real}, Flags.Width g w d → Filter.Tendsto d g Filter.atTop → Filter.Tendsto w g (nhds (0 : Real))
  t401 : ∀ {f : Complex → Complex} {u : Real}, AnalyticAt Complex f (Complex.ofReal u) → AnalyticAt Real (fun (t : Real) => Complex.re (f (Complex.ofReal t))) u
  t402 : ∀ {β : Type} {g : Filter β} {x y : β → Real} {c : Real}, LT.lt (0 : Real) c → Filter.Tendsto y g Filter.atTop → Asymptotics.IsLittleO g (HSub.hSub x (HSMul.hSMul c y)) y → And (Filter.Eventually (fun (a : β) => And (LE.le (HMul.hMul (HDiv.hDiv c (2 : Real)) (y a)) (x a)) (LE.le (x a) (HMul.hMul (HMul.hMul (2 : Real) c) (y a)))) g) (Asymptotics.IsBigO g y x)
  t403 : ∀ {z : Complex}, LT.lt (0 : Real) (Complex.re z) → ∀ (K : Real), AnalyticAt Complex (Flags.correction K) z
  t404 : ∀ {z : Complex}, LT.lt (0 : Real) (Complex.re z) → LE.le (abs (Complex.im z)) (HDiv.hDiv Real.pi (2 : Real)) → ∀ {K K' : Real}, LE.le (2 : Real) K → LE.le K K' → LE.le (HMul.hMul (2 : Real) K') (Norm.norm z) → LE.le (2 : Real) (Real.log (Norm.norm z)) → LE.le (HMul.hMul (HAdd.hAdd (1 : Real) (HMul.hMul (2 : Real) (HSub.hSub K' K))) (Complex.re (Flags.correction K' z))) (HMul.hMul (HAdd.hAdd (1 : Real) (HSub.hSub K' K)) (Complex.re (Flags.correction K z)))
  t405 : ∀ {z : Complex}, LT.lt (0 : Real) (Complex.re z) → LE.le (abs (Complex.im z)) (HDiv.hDiv Real.pi (2 : Real)) → ∀ {K : Real}, LE.le (2 : Real) K → LE.le (HMul.hMul (2 : Real) K) (Norm.norm z) → LE.le (HDiv.hDiv (Norm.norm (Complex.exp z)) (HMul.hMul (2 : Real) (HPow.hPow (Norm.norm z) (HAdd.hAdd K (1 : Real))))) (Complex.re (Flags.correction K z))
  t406 : ∀ {B : Real} {z : Complex}, LE.le (Neg.neg B) (Complex.re z) → LE.le (abs (Complex.im z)) (1 / 2 : Real) → LE.le (Metric.closedBall z (1 / 4 : Real)) (Flags.window B)
  t407 : ∀ {β : Type} {g : Filter β} {w x d t : β → Real} {k : Nat} {f : β → Complex → Complex}, Flags.Width g w d → Flags.RateBounds g x d → Filter.Eventually (fun (p : Prod β Real) => AnalyticAt Complex (f (Prod.fst p)) (Flags.point (t (Prod.fst p)) (Prod.snd p))) (Flags.slab g w) → Flags.Vertical g w (Flags.scan f t) x d → Flags.LogJet k (Flags.slab g w) Prod.snd (comp (Flags.scan f t) Prod.fst) (comp x Prod.fst) → Exists fun (K : Real) => And (LT.lt (0 : Real) K) (∀ (ε : Real), GT.gt ε (0 : Real) → Filter.Eventually (fun (p : Prod β Real) => Flags.Estimate (f (Prod.fst p)) (Flags.point (t (Prod.fst p)) (Prod.snd p)) (x (Prod.fst p)) (d (Prod.fst p)) k K ε) (Flags.slab g w))
  t408 : ∀ {f : Complex → Complex} {u v : Real}, DifferentiableAt Complex f (Flags.point u v) → HasDerivAt (fun (t : Real) => f (Flags.point u t)) (HMul.hMul Complex.I (deriv f (Flags.point u v))) v
  t409 : ∀ {f : Complex → Complex} {s : Real → Complex} {e : Complex} {v : Real}, (∀ (t : Real), HasDerivAt s e t) → AnalyticAt Complex f (s v) → ∀ (k : Nat), Eq (iteratedDeriv k (comp f s) v) (HMul.hMul (HPow.hPow e k) (iteratedDeriv k f (s v)))
  t410 : ∀ {α : Type} {l : Filter α} {t : α → Real}, Filter.Tendsto t l (nhds (0 : Real)) → Filter.Eventually (fun (a : α) => Ne (t a) (0 : Real)) l → Filter.Tendsto (Neg.neg (Flags.log t)) l Filter.atTop
  t411 : ∀ (K : Real) {z : Complex}, LT.lt (0 : Real) (Norm.norm z) → Eq (Norm.norm (Flags.correction K z)) (HDiv.hDiv (Norm.norm (Complex.exp z)) (HPow.hPow (Norm.norm z) K))
  t412 : ∀ (u v : Real), HasDerivAt (Flags.point u) Complex.I v
  t413 : ∀ (u : Real), Eq (Flags.point u (0 : Real)) (Complex.ofReal u)
  t414 : ∀ {α : Type} {l : Filter α} {x y : α → Real}, Filter.Tendsto x l Filter.atTop → Filter.Tendsto y l Filter.atTop → Asymptotics.IsLittleO l y x → Asymptotics.IsBigO l (Flags.log x) y → Flags.SameHeight l x y
  t415 : ∀ {v t : Real}, LE.le (0 : Real) (Flags.signed v t) → Eq (Flags.signed v t) (abs t)
  t416 : ∀ {β : Type} {g : Filter β} {w : β → Real}, Filter.Eventually (fun (p : Prod β Real) => LE.le (abs (Prod.snd p)) (w (Prod.fst p))) (Flags.slab g w)
  t417 : ∀ {β : Type} {g : Filter β} {x : β → Real}, Filter.Tendsto x g Filter.atTop → Asymptotics.IsLittleO g (Flags.square x) (comp Real.exp x)
  t418 : ∀ {α : Type} {l : Filter α} {S : Set (α → Real)} {x : α → Real}, (∀ (y : α → Real), Membership.mem S y → Exists fun (c : Real) => Filter.Tendsto y l (nhds c)) → Membership.mem (Submodule.span Real S) x → Exists fun (c : Real) => Filter.Tendsto x l (nhds c)
  t419 : ∀ {β : Type} (g : Filter β) (x : β → Real), Flags.Width g (0 : β → Real) x
  t420 : ∀ {X : Type} {l : Filter X} {D : Gluing.Terms X} {f g : X → Complex}, Gluing.Control l D f → Gluing.Control l D g → Gluing.Grows l D → Gluing.Control l D (HAdd.hAdd f g)
  t421 : ∀ {X : Type} {l : Filter X} {D : Gluing.Terms X} {f g : X → Complex}, Gluing.Control l D f → Filter.EventuallyEq l f g → Gluing.Control l D g
  t422 : ∀ {X : Type} {l : Filter X} {D E : Gluing.Terms X} {f : X → Complex}, Gluing.Control l D f → LE.le D E → Gluing.Control l E f
  t423 : ∀ {X : Type} {l : Filter X} {D : Gluing.Terms X} {f g : X → Complex}, Gluing.Control l D f → Gluing.Cofactor l D g → Gluing.Grows l D → Gluing.Control l D (HMul.hMul g f)
  t424 : ∀ {X : Type} {l : Filter X} {f : X → Complex} {T : Gluing.Term X}, Filter.Tendsto (Gluing.Term.cost T) (Min.min l (Filter.principal (Gluing.Term.support T))) Filter.atTop → Expansion.Decays (Min.min l (Filter.principal (Gluing.Term.support T))) (Gluing.Term.cost T) f → Filter.Eventually (fun (x : X) => Not (Membership.mem (Gluing.Term.support T) x) → Eq (f x) (0 : Complex)) l → Gluing.Control l (Singleton.singleton T) f
  t425 : ∀ {X : Type} {l : Filter X} {D : Gluing.Terms X} {f : X → Complex}, Filter.EventuallyEq l f (0 : X → Complex) → Gluing.Control l D f
  t426 : ∀ {O : Set Complex} {D : Gluing.Terms Complex} {c k : Real}, Gluing.Exponential O D c k → LT.lt (0 : Real) c → LT.lt (0 : Real) k → Gluing.Grows (Gluing.far O) D
  t427 : ∀ {X : Type} {l : Filter X} {D : Gluing.Terms X} {c d : Real}, Gluing.Grows l D → LT.lt d c → ∀ (B : Real), Filter.Eventually (fun (x : X) => LE.le (HMul.hMul B (Gluing.envelope D c x)) (Gluing.envelope D d x)) l
  t428 : ∀ {z : Complex} {χ Z G S : Complex → Complex}, Gluing.JunctionAt χ Z G S z → And (ContDiffAt Real (1 : WithTop ENat) (Gluing.glue χ Z G S) z) (Eq (CauchyGreen.dbar (Gluing.glue χ Z G S) z) (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (HMul.hMul (HMul.hMul (χ z) (Complex.exp (Z z))) (CauchyGreen.dbar G z)) (HMul.hMul (HMul.hMul (HMul.hMul (χ z) (Complex.exp (Z z))) (G z)) (CauchyGreen.dbar Z z))) (HMul.hMul (HSub.hSub (1 : Complex) (χ z)) (CauchyGreen.dbar S z))) (HMul.hMul (CauchyGreen.dbar χ z) (HSub.hSub (HMul.hMul (Complex.exp (Z z)) (G z)) (S z)))))
  t429 : ∀ {X : Type} (T : Gluing.Term X) (c : Real) (x : X), LE.le (0 : Real) (Gluing.Term.bound T c x)
  t430 : ∀ {f g : Complex → Complex} {z : Complex}, DifferentiableAt Real f z → DifferentiableAt Real g z → Eq (CauchyGreen.dbar (fun (v : Complex) => HAdd.hAdd (f v) (g v)) z) (HAdd.hAdd (CauchyGreen.dbar f z) (CauchyGreen.dbar g z))
  t431 : ∀ {f g : Complex → Complex} {z : Complex}, Filter.EventuallyEq (nhds z) f g → Eq (CauchyGreen.dbar f z) (CauchyGreen.dbar g z)
  t432 : ∀ {f : Complex → Complex} {z : Complex}, DifferentiableAt Real f z → Eq (CauchyGreen.dbar (fun (v : Complex) => Complex.exp (f v)) z) (HMul.hMul (Complex.exp (f z)) (CauchyGreen.dbar f z))
  t433 : ∀ {X : Type} (D : Gluing.Terms X) (c : Real) (x : X), LE.le (0 : Real) (Gluing.envelope D c x)
  t434 : ∀ {O : Set Complex} {P : Complex → Prop}, Iff (Filter.Eventually (fun (z : Complex) => P z) (Gluing.far O)) (Exists fun (b : Real) => ∀ (z : Complex), Membership.mem O z → LE.le b (Complex.re z) → P z)
  t435 : ∀ {z : Complex} {χ Z G S : Complex → Complex}, Eq (χ z) (0 : Complex) → Eq (Gluing.glue χ Z G S z) (S z)
  t436 : ∀ {E Z A B : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : FiniteDimensional Real E] [inst_3 : NormedAddCommGroup Z] [inst_4 : NormedSpace Real Z] [inst_5 : FiniteDimensional Real Z] [inst_6 : NormedAddCommGroup A] [inst_7 : NormedSpace Real A] [inst_8 : FiniteDimensional Real A] [inst_9 : NormedAddCommGroup B] [inst_10 : NormedSpace Real B] [inst_11 : FiniteDimensional Real B] {h : E → Z} {π : ContinuousLinearMap (RingHom.id Real) A E} {f : A → B}, JetPoly h π f → JetPoly h π fun (z : A) => Domain.quad (f z)
  t437 : ∀ {P E : Type} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup E] [inst_3 : NormedSpace Real E] {U : Set P} {W : Set (Prod P E)} {F : Prod P E → E} {s : P → E}, Sheet U W F s → ∀ (p : P), Membership.mem U p → IsUnit (ds F (Prod.mk (p) (s p)))
end

namespace OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1
def H1 : Prop := H16CutA
def H2 : Prop := H16CutA → H16_SM.m1 → H16_SM.m2 → ∀ n : ℕ, ∃ H : ℕ, ∀ P Q : MvPolynomial (Fin 2) ℝ, P.totalDegree ≤ n → Q.totalDegree ≤ n → {C | OMA.S_wp_hilbert_s_sixteenth_problem.IsLimitCycle P Q C}.encard ≤ H
theorem main : H1 → H2 → OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1.H2 :=
  fun h1 h2 a1 a2 => h2 h1 a1 a2
end OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1
