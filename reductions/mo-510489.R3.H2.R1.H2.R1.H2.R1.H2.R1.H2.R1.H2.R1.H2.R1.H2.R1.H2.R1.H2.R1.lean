import OMAReductions.R_mo_510489_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from yizhizhangxiu/mo-510489 (d463e05d) & alonamaloh/schoenflies-lean (05a43d29); see mo-510489.R3. -/
-- === MOD: Mo510489.BishopBentPoleInvariance ===
section
namespace Mo510489
open Set Metric Complex
open OMA.S_mo_510489
noncomputable section
private def tangentLine (α : ℝ) (u : ℂ) : Prop :=
  Real.cos α * u.im = Real.sin α * u.re
private def endpointRatio (a b w : ℂ) : ℂ := (w-a)/(b-w)
private theorem tangentLine_ratio_iff {a b α : ℝ} {w : ℂ} (hw : w ≠ (b : ℂ)) :
    tangentLine α (endpointRatio a b w) ↔
      Real.sin α * ((w.re-a)*(b-w.re)-w.im^2) = Real.cos α * (b-a)*w.im := by
  have hd : Complex.normSq ((b : ℂ)-w) ≠ 0 :=
    by rw [Complex.normSq_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw.symm))
  unfold tangentLine endpointRatio
  rw [Complex.div_re,Complex.div_im]
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,
    zero_sub]
  field_simp [hd]
  constructor <;> intro h <;> linarith only [h]
private theorem bentArc_equation {a b α : ℝ} (_hab : a < b) (hα : 0 < α)
    (hαπ : α < Real.pi/2) (t : ℝ) :
    let w := halfPlaneBentArc a b α t
    Real.sin α * ((w.re-a)*(b-w.re)-w.im^2) = Real.cos α*(b-a)*w.im := by
  intro w
  let r := arcRadius a b α
  let u := α*(2*t-1)
  have hscale : 2*r*Real.sin α = b-a := by
    dsimp [r,arcRadius]
    field_simp [(Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])).ne']
  have hre : w.re = (a+b)/2+r*Real.sin u := rfl
  have him : w.im = r*(Real.cos u - Real.cos α) := rfl
  rw [hre,him]
  have hl : (a+b)/2 + r*Real.sin u - a = r*(Real.sin α+Real.sin u) := by linarith
  have hu : b-((a+b)/2 + r*Real.sin u) = r*(Real.sin α-Real.sin u) := by linarith
  rw [hl,hu,← hscale]
  have htrig : (Real.sin α+Real.sin u)*(Real.sin α-Real.sin u) -
      (Real.cos u-Real.cos α)^2 = 2*Real.cos α*(Real.cos u-Real.cos α) := by
    nlinarith only [Real.sin_sq_add_cos_sq α,Real.sin_sq_add_cos_sq u]
  linear_combination r^2 * Real.sin α * htrig
theorem mem_halfPlaneBentArc_image_iff {a b α : ℝ} (hab : a < b) (hα : 0 < α)
    (hαπ : α < Real.pi/2) {w : ℂ} :
    w ∈ halfPlaneBentArc a b α '' Ioo (0 : ℝ) 1 ↔
      0 < w.im ∧ Real.cos α * ((w-(a:ℂ))/((b:ℂ)-w)).im =
        Real.sin α * ((w-(a:ℂ))/((b:ℂ)-w)).re := by
  have hn {z : ℂ} (hz : 0 < z.im) : z ≠ (b : ℂ) := by
    intro h
    rw [h,Complex.ofReal_im] at hz
    exact hz.false
  constructor
  · rintro ⟨t,ht,rfl⟩
    have him := halfPlaneBentArc_im_pos hab hα hαπ ht
    exact ⟨him,(tangentLine_ratio_iff (hn him)).mpr (bentArc_equation hab hα hαπ t)⟩
  rintro ⟨him,hline⟩
  have hw := (tangentLine_ratio_iff (hn him)).mp hline
  have hs := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have hc := Real.cos_pos_of_mem_Ioo (show α ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith [Real.pi_pos],hαπ⟩)
  have hpos : 0 < (w.re-a)*(b-w.re) := by
    have h₁ : 0 < Real.cos α*(b-a)*w.im := by positivity
    have h₂ := pos_of_mul_pos_right (hw ▸ h₁) hs.le
    nlinarith only [h₂,sq_nonneg w.im]
  have hreal : a < w.re ∧ w.re < b := by
    rcases mul_pos_iff.mp hpos with h|h
    · exact ⟨by linarith [h.1],by linarith [h.2]⟩
    · linarith [h.1,h.2]
  obtain ⟨hl,hu⟩ := halfPlaneBentArc_start_end (a := a) (b := b) hα hαπ
  let f := halfPlaneBentArc a b α
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one
    (Complex.continuous_re.comp (halfPlaneBentArc_continuous a b α)).continuousOn
    (show w.re ∈ Icc (f 0).re (f 1).re by simpa [f,hl,hu] using And.intro hreal.1.le hreal.2.le)
  have ht' : t ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · exact lt_of_le_of_ne ht.1 (fun h => hreal.1.ne (by simpa [← h,hl] using he))
    · exact lt_of_le_of_ne ht.2 (fun h => hreal.2.ne' (by simpa [h,hu] using he))
  have htI := halfPlaneBentArc_im_pos hab hα hαπ ht'
  have hte := bentArc_equation hab hα hαπ t
  change (f t).re = w.re at he
  change Real.sin α * (((f t).re-a)*(b-(f t).re)-(f t).im^2) = _ at hte
  rw [he] at hte
  refine ⟨t,ht',Complex.ext he ?_⟩
  have hfac : ((f t).im-w.im)*(Real.sin α*((f t).im+w.im)+Real.cos α*(b-a)) = 0 := by
    linear_combination hw - hte
  have hsum : 0 < (f t).im + w.im := add_pos htI him
  have hnon : 0 < Real.sin α*((f t).im+w.im)+Real.cos α*(b-a) := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hnon.ne')
theorem halfPlaneArcCircle_real_or_visible {a b α : ℝ} (hab : a < b) (hα : 0 < α)
    (hαπ : α < Real.pi/2) {w : ℂ}
    (hw : w ∈ sphere (halfPlaneArcCenter a b α) (arcRadius a b α)) :
    (w.im = 0 → w.re ∈ ({a,b} : Set ℝ)) ∧
      (0 < w.im → w ∈ halfPlaneBentArc a b α '' Ioo (0 : ℝ) 1) := by
  let r := arcRadius a b α
  have hcov := mem_sphere.mp hw
  rw [dist_eq_norm] at hcov
  have hsq := congrArg (fun z : ℝ => z^2) hcov
  change ‖w-halfPlaneArcCenter a b α‖^2 = r^2 at hsq
  rw [Complex.sq_norm,Complex.normSq_apply] at hsq
  change (w.re-(a+b)/2)*(w.re-(a+b)/2) +
    (w.im-(-(r*Real.cos α)))*(w.im-(-(r*Real.cos α))) = r^2 at hsq
  have hs := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have hscale : 2*r*Real.sin α = b-a := by dsimp [r,arcRadius]; field_simp [hs.ne']
  have hid : (w.re-a)*(b-w.re)-w.im^2 = 2*r*Real.cos α*w.im := by
    have hh := congrArg (fun z : ℝ => z^2) hscale
    have hsc := congrArg (fun z : ℝ => r^2*z) (Real.sin_sq_add_cos_sq α)
    nlinarith only [hsq,hh,hsc]
  constructor
  · intro h
    rw [h] at hid
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero,mul_zero] at hid
    exact (mul_eq_zero.mp hid).elim (fun he => Or.inl (sub_eq_zero.mp he))
      (fun he => Or.inr (sub_eq_zero.mp he).symm)
  · intro h
    have hn : w ≠ (b : ℂ) := fun he => h.ne' (by rw [he,Complex.ofReal_im])
    apply (mem_halfPlaneBentArc_image_iff hab hα hαπ).mpr
    refine ⟨h,(tangentLine_ratio_iff hn).mpr ?_⟩
    rw [hid,← hscale]
    ring
private theorem bishop_endpointRatio {x q A B z : ℂ} (hq : q ≠ x)
    (ha : A ≠ q) (hb : B ≠ q) (hz : z ≠ q) (hB : B ≠ z) :
    endpointRatio (bishopMobius x q A) (bishopMobius x q B) (bishopMobius x q z) =
      endpointRatio A B z * ((B-q)/(A-q)) := by
  have hsub {s t : ℂ} (hs : s ≠ q) (ht : t ≠ q) :
      bishopMobius x q s - bishopMobius x q t =
        (2*I*(q-x))*(s-t)/((s-q)*(t-q)) := by
    rw [bishopMobius_eq_inv hs,bishopMobius_eq_inv ht]
    field_simp [sub_ne_zero.mpr hs,sub_ne_zero.mpr ht]
    ring
  rw [endpointRatio,hsub hz ha,hsub hb hz,endpointRatio]
  field_simp [I_ne_zero,sub_ne_zero.mpr hq,sub_ne_zero.mpr ha,sub_ne_zero.mpr hb,
    sub_ne_zero.mpr hz,sub_ne_zero.mpr hB]
private theorem ratio_change_pole {x q s A B z : ℂ} (hq : q ≠ x) (hs : s ≠ x)
    (hqs : q ≠ s) (ha : A ≠ q) (hb : B ≠ q) (ha' : A ≠ s) (hb' : B ≠ s)
    (hz : z ≠ q) (hz' : z ≠ s) (hB : B ≠ z) :
    let T (p u : ℂ) := endpointRatio (bishopMobius x p A) (bishopMobius x p B) (bishopMobius x p u)
    T s z = -(T s q) * T q z := by
  dsimp only
  rw [bishop_endpointRatio hs ha' hb' hz' hB,bishop_endpointRatio hs ha' hb' hqs hb,
    bishop_endpointRatio hq ha hb hz hB]
  unfold endpointRatio
  field_simp [sub_ne_zero.mpr hB,sub_ne_zero.mpr ha',sub_ne_zero.mpr ha,sub_ne_zero.mpr hb]
  ring
private theorem cutInterior_bent_subset_change_pole {x q s A B : ℂ} {a b c d α : ℝ}
    (hq : q ≠ x) (hs : s ≠ x) (hcircle : ‖s-x‖ = ‖q-x‖)
    (ha : A ≠ q) (hb : B ≠ q) (ha' : A ≠ s) (hb' : B ≠ s)
    (hA : bishopMobius x q A = a) (hB : bishopMobius x q B = b)
    (hA' : bishopMobius x s A = c) (hB' : bishopMobius x s B = d)
    (hab : a < b) (hcd : c < d) (hα : 0 < α) (hαπ : α < Real.pi/2) :
    cutInterior (planeBentCrosscut x q a b α) ⊆ cutInterior (planeBentCrosscut x s c d α) := by
  by_cases hqs : q = s
  · subst s
    have he := Complex.ofReal_injective (hA.symm.trans hA')
    have he' := Complex.ofReal_injective (hB.symm.trans hB')
    subst c; subst d
    exact Subset.rfl
  rintro _ ⟨t,ht,rfl⟩
  let u := halfPlaneBentArc a b α t
  let z := bishopMobiusInverse x q u
  have hu := halfPlaneBentArc_im_pos hab hα hαπ ht
  have hreg : u ≠ -I := by intro he; change 0 < u.im at hu; rw [he] at hu; norm_num at hu
  have hzq : z ≠ q := bishopMobiusInverse_ne_pole hq hreg
  have hqz : bishopMobius x q z = u := bishopMobius_bishopMobiusInverse hq hreg
  have hint : ‖z-x‖ < ‖q-x‖ := (bishopMobius_im_pos_iff hzq).mp (hqz ▸ hu)
  have hzs : z ≠ s := fun h => (h ▸ hint).ne hcircle
  have hBz : B ≠ z := by
    intro he
    have him := congrArg Complex.im (hB.symm.trans (he ▸ hqz))
    exact hu.ne' (by simpa using him.symm)
  let v := bishopMobius x s z
  have hv : 0 < v.im := (bishopMobius_im_pos_iff hzs).mpr (hcircle.symm ▸ hint)
  have hline := ((mem_halfPlaneBentArc_image_iff hab hα hαπ).mp (mem_image_of_mem _ ht)).2
  change tangentLine α (endpointRatio a b u) at hline
  have htrans := ratio_change_pole hq hs hqs ha hb ha' hb' hzq hzs hBz
  dsimp only at htrans
  rw [hA,hB,hA',hB',hqz] at htrans
  let k := endpointRatio (c : ℂ) (d : ℂ) (bishopMobius x s q)
  have hk : k.im = 0 := by
    have hqr : (bishopMobius x s q).im = 0 := (bishopMobius_im_eq_zero_iff hqs).mpr hcircle.symm
    simp [k,endpointRatio,Complex.div_im,hqr]
  have hvl : tangentLine α (endpointRatio c d v) := by
    change endpointRatio c d v = -k * endpointRatio a b u at htrans
    rw [htrans]
    unfold tangentLine at hline ⊢
    simp only [Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.mul_re,hk,neg_zero,
      zero_mul,sub_zero,add_zero]
    linear_combination -k.re * hline
  obtain ⟨r,hr,her⟩ := (mem_halfPlaneBentArc_image_iff hcd hα hαπ).mpr ⟨hv,hvl⟩
  refine ⟨r,hr,?_⟩
  change Complex.orthonormalBasisOneI.repr (bishopMobiusInverse x s _) =
    Complex.orthonormalBasisOneI.repr z
  rw [her,show v = bishopMobius x s z from rfl,bishopMobiusInverse_bishopMobius hs hzs]
theorem cutInterior_planeBentCrosscut_eq_change_pole {x q s A B : ℂ} {a b c d α : ℝ}
    (hq : q ≠ x) (hs : s ≠ x) (hcircle : ‖s-x‖ = ‖q-x‖)
    (ha : A ≠ q) (hb : B ≠ q) (ha' : A ≠ s) (hb' : B ≠ s)
    (hA : bishopMobius x q A = a) (hB : bishopMobius x q B = b)
    (hA' : bishopMobius x s A = c) (hB' : bishopMobius x s B = d)
    (hab : a < b) (hcd : c < d) (hα : 0 < α) (hαπ : α < Real.pi/2) :
    cutInterior (planeBentCrosscut x q a b α) = cutInterior (planeBentCrosscut x s c d α) :=
  le_antisymm (cutInterior_bent_subset_change_pole hq hs hcircle ha hb ha' hb' hA hB hA' hB'
    hab hcd hα hαπ)
    (cutInterior_bent_subset_change_pole hs hq hcircle.symm ha' hb' ha hb hA' hB' hA hB
      hcd hab hα hαπ)
theorem diskPole_order_constant {x A B q s : ℂ} {R : ℝ} {K : Set ℂ}
    (hR : 0 < R) (hA : A ∈ sphere x R) (hB : B ∈ sphere x R) (hne : A ≠ B)
    (hK : IsPreconnected K) (hcirc : K ⊆ sphere x R) (hAK : A ∉ K) (hBK : B ∉ K)
    (hq : q ∈ K) (hs : s ∈ K)
    (horder : (bishopMobius x q A).re < (bishopMobius x q B).re) :
    (bishopMobius x s A).re < (bishopMobius x s B).re := by
  let f (p : ℂ) := (bishopMobius x p B).re-(bishopMobius x p A).re
  have hn {p : ℂ} (hp : p ∈ K) : A ≠ p ∧ B ≠ p :=
    ⟨fun he => hAK (he ▸ hp),fun he => hBK (he ▸ hp)⟩
  have hfc : ContinuousOn f K := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    dsimp only [f,bishopMobius]
    fun_prop (disch := first | exact sub_ne_zero.mpr (hn hp).1 | exact sub_ne_zero.mpr (hn hp).2)
  have hneq (p : ℂ) (hp : p ∈ K) : f p ≠ 0 := by
    have hpR : ‖p-x‖ = R := by simpa only [dist_eq_norm] using mem_sphere.mp (hcirc hp)
    have hpn := sub_ne_zero.mp (norm_pos_iff.mp (hpR ▸ hR))
    have hzero {w : ℂ} (hw : w ∈ sphere x R) (hwp : w ≠ p) : (bishopMobius x p w).im = 0 := by
      apply (bishopMobius_im_eq_zero_iff hwp).mpr
      rw [hpR,← dist_eq_norm]
      exact mem_sphere.mp hw
    intro he
    have heq := Complex.ext (sub_eq_zero.mp he).symm ((hzero hA (hn hp).1).trans (hzero hB (hn hp).2).symm)
    have himg := congrArg (bishopMobiusInverse x p) heq
    rw [bishopMobiusInverse_bishopMobius hpn (hn hp).1,bishopMobiusInverse_bishopMobius hpn (hn hp).2] at himg
    exact hne himg
  by_contra! hle
  obtain ⟨p,hp,he⟩ := hK.intermediate_value hs hq hfc
    (show (0 : ℝ) ∈ Icc (f s) (f q) from ⟨sub_nonpos.mpr hle,sub_nonneg.mpr horder.le⟩)
  exact hneq p hp he
theorem bishopMobiusDeriv_circle_tangent {x q z : ℂ} (hz : z ≠ q)
    (hs : ‖z-x‖ = ‖q-x‖) :
    bishopMobiusDeriv x q z * (I*(z-x)) =
      ((2*‖q-x‖^2/‖z-q‖^2 : ℝ) : ℂ) := by
  let a := z-x
  let b := q-x
  have hab : a-b ≠ 0 := by simpa [a,b] using sub_ne_zero.mpr hz
  have he : ‖a‖ = ‖b‖ := hs
  have hmul (v : ℂ) : ((‖v‖^2 : ℝ) : ℂ) = v * starRingEnd ℂ v := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hconj : a * starRingEnd ℂ a = b * starRingEnd ℂ b := by rw [← hmul,← hmul,he]
  have haux : a*b*(starRingEnd ℂ (a-b)) = -(a-b)*(b*starRingEnd ℂ b) := by
    rw [map_sub]
    linear_combination b*hconj
  change (2*I*b)/(z-q)^2 * (I*a) = _
  rw [show z-q = a-b by dsimp [a,b]; ring,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_ofNat,hmul,hmul]
  have hn := map_ne_zero (starRingEnd ℂ) |>.mpr hab
  change (2*I*b)/(a-b)^2 * (I*a) = 2*(b*starRingEnd ℂ b)/((a-b)*starRingEnd ℂ (a-b))
  rw [div_mul_eq_mul_div,div_eq_div_iff (pow_ne_zero 2 hab) (mul_ne_zero hab hn)]
  calc
    _ = (-2*(a-b))*(a*b*starRingEnd ℂ (a-b)) := by
      have hI := Complex.I_mul_I
      linear_combination 2*a*b*((a-b)*starRingEnd ℂ (a-b))*hI
    _ = _ := by rw [haux]; ring
theorem bishopMobius_re_strictMonoOn_rotated_gap {x m q : ℂ} {δ : ℝ}
    (hm : 0 < ‖m-x‖) (hq : ‖q-x‖ = ‖m-x‖)
    (hmiss : q ∉ supportCircleRotation x m '' Icc (-δ) δ) :
    StrictMonoOn (fun t => (bishopMobius x q (supportCircleRotation x m t)).re) (Icc (-δ) δ) := by
  let f := supportCircleRotation x m
  have hn (t : ℝ) (ht : t ∈ Icc (-δ) δ) : f t ≠ q := fun he => hmiss ⟨t,ht,he⟩
  have hr (t : ℝ) : ‖f t-x‖ = ‖q-x‖ := by
    simp [f,supportCircleRotation_apply,Complex.norm_exp,Complex.mul_re,hq]
  have hf (t : ℝ) : HasDerivAt f (I*(f t-x)) t := by
    have hcoe : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := by
      change HasDerivAt (⇑Complex.ofRealCLM) (Complex.ofRealCLM 1) t
      exact (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt
    have he := (Complex.hasDerivAt_exp ((t : ℂ)*I)).comp t (hcoe.mul_const I)
    have h := (he.const_mul (m-x)).const_add x
    convert! h using 1
    · funext u
      simp [f,supportCircleRotation_apply]
    · simp [f,supportCircleRotation_apply]
      ring
  let g := fun t => (bishopMobius x q (f t)).re
  have hg (t : ℝ) (ht : t ∈ Icc (-δ) δ) :
      HasDerivAt g (2*‖q-x‖^2/‖f t-q‖^2) t := by
    have h := hasDerivAt_bishopMobius_curve (x := x) (hf t) (hn t ht)
    rw [bishopMobiusDeriv_circle_tangent (hn t ht) (hr t)] at h
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  apply strictMonoOn_of_deriv_pos (convex_Icc ..)
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
  intro t ht
  rw [(hg t (interior_subset ht)).deriv]
  exact div_pos (mul_pos (by norm_num) (sq_pos_of_pos (hq ▸ hm)))
    (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hn t (interior_subset ht)))))
theorem cutInterior_bent_eq_for_closed_gap {x m q s : ℂ} {δ α : ℝ}
    (hm : 0 < ‖m-x‖) (hδ : 0 < δ) (hq : ‖q-x‖ = ‖m-x‖) (hs : ‖s-x‖ = ‖m-x‖)
    (hmissq : q ∉ supportCircleRotation x m '' Icc (-δ) δ)
    (hmisss : s ∉ supportCircleRotation x m '' Icc (-δ) δ)
    (hα : 0 < α) (hαπ : α < Real.pi/2) :
    let A := supportCircleRotation x m (-δ)
    let B := supportCircleRotation x m δ
    let arc := fun p => planeBentCrosscut x p (bishopMobius x p A).re (bishopMobius x p B).re α
    cutInterior (arc q) = cutInterior (arc s) := by
  intro A B arc
  have hlt : -δ < δ := by linarith
  have hl := left_mem_Icc.mpr hlt.le
  have hu := right_mem_Icc.mpr hlt.le
  have hreal {p : ℂ} (hp : ‖p-x‖ = ‖m-x‖) (hmiss : p ∉ supportCircleRotation x m '' Icc (-δ) δ)
      {t : ℝ} (ht : t ∈ Icc (-δ) δ) : bishopMobius x p (supportCircleRotation x m t) =
      ((bishopMobius x p (supportCircleRotation x m t)).re : ℂ) := by
    refine Complex.ext (by rfl) ?_
    apply (bishopMobius_im_eq_zero_iff (fun he => hmiss ⟨t,ht,he⟩)).mpr
    simp [supportCircleRotation_apply,Complex.norm_exp,Complex.mul_re,hp]
  exact cutInterior_planeBentCrosscut_eq_change_pole (sub_ne_zero.mp (norm_pos_iff.mp (hq ▸ hm)))
    (sub_ne_zero.mp (norm_pos_iff.mp (hs ▸ hm))) (hs.trans hq.symm)
    (fun he => hmissq ⟨_,hl,he⟩) (fun he => hmissq ⟨_,hu,he⟩)
    (fun he => hmisss ⟨_,hl,he⟩) (fun he => hmisss ⟨_,hu,he⟩)
    (hreal hq hmissq hl) (hreal hq hmissq hu) (hreal hs hmisss hl) (hreal hs hmisss hu)
    (bishopMobius_re_strictMonoOn_rotated_gap hm hq hmissq hl hu hlt)
    (bishopMobius_re_strictMonoOn_rotated_gap hm hs hmisss hl hu hlt) hα hαπ
theorem JordanPolygon.nearArc_disjoint_closure_other {P : Set Plane} (hp : JordanPolygon P)
    {x y z : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x})
    (hz : z ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hdiff : z ∉ connectedComponentIn (medialAxis P \ {x}) y) :
    Disjoint (medialNearArc hp hx hy hproper) (closure (medialNearArc hp hx hz hproper)) := by
  let S := sphere x (clearance P x) \ medialContacts P x
  obtain ⟨vy,_,hvy⟩ := medialNearArc_spec hp hx hy hproper
  obtain ⟨vz,_,hvz⟩ := medialNearArc_spec hp hx hz hproper
  obtain ⟨⟨a,ha,hA⟩,_⟩ := overlapNearArc_spec hp.1 hproper hx vy
  obtain ⟨⟨b,hb,hB⟩,_⟩ := overlapNearArc_spec hp.1 hproper hx vz
  have hY : medialNearArc hp hx hy hproper = connectedComponentIn S a := hvy.symm.trans hA
  have hZ : medialNearArc hp hx hz hproper = connectedComponentIn S b := hvz.symm.trans hB
  apply disjoint_left.mpr
  intro w hw hcl
  rw [hY] at hw
  rw [hZ] at hcl
  have hpc : IsPreconnected (insert w (connectedComponentIn S b)) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert ..) (insert_subset hcl subset_closure)
  have hwb := hpc.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hb))
    (insert_subset (connectedComponentIn_subset _ _ hw) (connectedComponentIn_subset S b)) (mem_insert ..)
  apply hdiff
  apply (medialNearArc_eq_iff_puncturedMedialComponent hp hx hy hz hproper).mp
  rw [hY,hZ]
  exact (connectedComponentIn_eq hw).trans (connectedComponentIn_eq hwb).symm
theorem JordanPolygon.incoming_bent_arc_eq_in_outgoing_chart {P : Set Plane}
    (hp : JordanPolygon P) {x y z q s : Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hz : z ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hdiff : z ∉ connectedComponentIn (medialAxis P \ {x}) y)
    (hq : q ∈ medialNearArc hp hx hy hproper)
    (hs : s ∈ sphere x (clearance P x)) (hsN : s ∉ closure (medialNearArc hp hx hz hproper))
    {α : ℝ} (hα : 0 < α) (hαπ : α < Real.pi/2) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∃ m ∈ sphere (e x) (clearance P x), ∃ δ ∈ Ioo 0 Real.pi,
      let f := supportCircleRotation (e x) m
      let arc := fun p => planeBentCrosscut (e x) (e p)
        (bishopMobius (e x) (e p) (f (-δ))).re (bishopMobius (e x) (e p) (f δ)).re α
      e '' medialNearArc hp hx hz hproper = f '' Ioo (-δ) δ ∧
        f (-δ) ∈ e '' medialContacts P x ∧ f δ ∈ e '' medialContacts P x ∧
        f (-δ) ≠ f δ ∧ cutInterior (arc q) = cutInterior (arc s) := by
  intro e
  let N := medialNearArc hp hx hz hproper
  obtain ⟨m,hm,δ,hδ,hN,hl,hu,hne,_⟩ := exists_medialNearArc_rotation hp hx hz hproper
  let f := supportCircleRotation (e x) m
  have hf : Continuous f := by
    change Continuous (fun t => supportCircleRotation _ _ t)
    simp only [supportCircleRotation_apply]
    fun_prop
  have heI : closure (Ioo (-δ) δ) = Icc (-δ) δ := closure_Ioo (by linarith [hδ.1])
  have hcl : f '' Icc (-δ) δ ⊆ closure (e '' N) := by
    rw [show e '' N = f '' Ioo (-δ) δ from hN,← heI]
    exact image_closure_subset_closure_image hf
  have hmiss {p : Plane} (h : p ∉ closure N) : e p ∉ f '' Icc (-δ) δ := by
    intro hp'
    have he := image_closure_subset_closure_image e.symm.continuous (mem_image_of_mem e.symm (hcl hp'))
    rw [e.symm_apply_apply,← image_comp,e.symm_comp_self,image_id] at he
    exact h he
  have hqm := disjoint_left.mp (hp.nearArc_disjoint_closure_other hx hy hz hproper hdiff) hq
  obtain ⟨v,_,hv⟩ := medialNearArc_spec hp hx hy hproper
  obtain ⟨⟨a,_,hA⟩,_⟩ := overlapNearArc_spec hp.1 hproper hx v
  rw [← hv,hA] at hq
  have hqs := (connectedComponentIn_subset _ _ hq).1
  have hR {p : Plane} (hsph : p ∈ sphere x (clearance P x)) : ‖e p-e x‖ = ‖m-e x‖ := by
    rw [← dist_eq_norm,e.isometry.dist_eq,mem_sphere.mp hsph,← mem_sphere.mp hm,dist_eq_norm]
  have hmpos : 0 < ‖m-e x‖ := by
    rw [← dist_eq_norm,mem_sphere.mp hm]
    exact clearance_pos hp.1 hproper hx.1
  exact ⟨m,hm,δ,hδ,hN,hl,hu,hne,cutInterior_bent_eq_for_closed_gap hmpos hδ.1
    (hR hqs) (hR hs) (hmiss hqm) (hmiss hsN) hα hαπ⟩
theorem boundedContactGap_of_rotated_nearArc {P : Set Plane} (hp : JordanPolygon P)
    {x z q : Plane} (hx : x ∈ medialAxis P) (hz : z ∈ medialAxis P \ {x})
    (hproper : P ≠ univ) (hq : q ∈ sphere x (clearance P x) \ medialContacts P x)
    (hout : q ∉ closure (medialNearArc hp hx hz hproper)) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∀ m ∈ sphere (e x) (clearance P x), ∀ δ ∈ Ioo 0 Real.pi,
      let f := supportCircleRotation (e x) m
      let g := fun t => (bishopMobius (e x) (e q) (f t)).re
      e '' medialNearArc hp hx hz hproper = f '' Ioo (-δ) δ →
      f (-δ) ∈ e '' medialContacts P x → f δ ∈ e '' medialContacts P x →
      (g (-δ),g δ) ∈ boundedContactGaps (diskPoleCoordinate x q '' medialContacts P x) := by
  intro e m hm δ hδ f g hN hl hu
  let N := medialNearArc hp hx hz hproper
  have hlt : -δ < δ := by linarith [hδ.1]
  have hf : Continuous f := by
    change Continuous (fun t => supportCircleRotation _ _ t)
    simp only [supportCircleRotation_apply]
    fun_prop
  have hmiss : e q ∉ f '' Icc (-δ) δ := by
    intro h
    have h' : e q ∈ closure (e '' N) := by
      rw [show e '' N = f '' Ioo (-δ) δ from hN]
      apply image_closure_subset_closure_image hf
      rwa [closure_Ioo hlt.ne]
    have h'' := image_closure_subset_closure_image e.symm.continuous (mem_image_of_mem e.symm h')
    rw [e.symm_apply_apply,← image_comp,e.symm_comp_self,image_id] at h''
    exact hout h''
  have hR : ‖m-e x‖ = clearance P x := by rw [← dist_eq_norm]; exact mem_sphere.mp hm
  have hqr : ‖e q-e x‖ = clearance P x := by rw [← dist_eq_norm,e.isometry.dist_eq]; exact mem_sphere.mp hq.1
  have hpos := clearance_pos hp.1 hproper hx.1
  have hqx := sub_ne_zero.mp (norm_pos_iff.mp (hqr ▸ hpos))
  have hm' := bishopMobius_re_strictMonoOn_rotated_gap (hR ▸ hpos) (hqr.trans hR.symm) hmiss
  have hgc : ContinuousOn g (Icc (-δ) δ) := by
    intro t ht
    exact Complex.continuous_re.continuousAt.comp
      ((hasDerivAt_bishopMobius (fun h => hmiss ⟨t,ht,h⟩)).continuousAt.comp hf.continuousAt)
      |>.continuousWithinAt
  obtain ⟨A,hA,heA⟩ := hl
  obtain ⟨B,hB,heB⟩ := hu
  refine ⟨⟨A,hA,congrArg (fun w => (bishopMobius (e x) (e q) w).re) heA⟩,
    ⟨B,hB,congrArg (fun w => (bishopMobius (e x) (e q) w).re) heB⟩,
    hm' (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt,?_⟩
  rintro r ⟨v,hv,hvr⟩ hri
  obtain ⟨t,ht,he⟩ := (hgc.image_Ioo_of_strictMonoOn hlt.le hm').symm ▸ hri
  obtain ⟨u,hu,heu⟩ := hN.symm ▸ mem_image_of_mem f ht
  have hneq : e u ≠ e q := fun he => hmiss ⟨t,Ioo_subset_Icc_self ht,heu.symm.trans he⟩
  have hvq : e v ≠ e q := fun he => hq.2 (e.injective he ▸ hv)
  have huv : e u = e v := by
    have heq : bishopMobius (e x) (e q) (e u) = bishopMobius (e x) (e q) (e v) := by
      apply Complex.ext
      · rw [heu]
        exact he.trans hvr.symm
      · have hur : ‖e u-e x‖ = ‖e q-e x‖ := by
          rw [heu,hqr,← hR]
          simp [f,supportCircleRotation_apply,Complex.norm_exp,Complex.mul_re]
        have hvr' : ‖e v-e x‖ = ‖e q-e x‖ := by
          rw [hqr,← dist_eq_norm,e.isometry.dist_eq]; exact mem_sphere.mp hv.2
        exact ((bishopMobius_im_eq_zero_iff hneq).mpr hur).trans
          ((bishopMobius_im_eq_zero_iff hvq).mpr hvr').symm
    have h := congrArg (bishopMobiusInverse (e x) (e q)) heq
    rwa [bishopMobiusInverse_bishopMobius hqx hneq,bishopMobiusInverse_bishopMobius hqx hvq] at h
  obtain ⟨j,_,hj⟩ := medialNearArc_spec hp hx hz hproper
  obtain ⟨⟨_,_,hj'⟩,_⟩ := overlapNearArc_spec hp.1 hproper hx j
  rw [← hj,hj'] at hu
  exact (connectedComponentIn_subset _ _ hu).2 (e.injective huv ▸ hv)
theorem IsDirectedMedialStopFamily.exists_top_cut_in_branch_chart {P : Set Plane}
    (hp : JordanPolygon P) {x y z s : Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hz : z ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hdiff : z ∉ connectedComponentIn (medialAxis P \ {x}) y)
    (hs : s ∈ sphere x (clearance P x)) (hout : s ∉ closure (medialNearArc hp hx hz hproper))
    {α : ℝ} (hα : 0 < α) (hαπ : α < Real.pi/2) {F : Set Curve}
    (hF : IsDirectedMedialStopFamily hp hx hy hproper α F) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∃ m ∈ sphere (e x) (clearance P x), ∃ δ ∈ Ioo 0 Real.pi,
      let f := supportCircleRotation (e x) m
      let g := fun t => (bishopMobius (e x) (e s) (f t)).re
      e '' medialNearArc hp hx hz hproper = f '' Ioo (-δ) δ ∧
        f (-δ) ∈ e '' medialContacts P x ∧ f δ ∈ e '' medialContacts P x ∧
        ∃ σ ∈ F, cutInterior σ =
          cutInterior (planeBentCrosscut (e x) (e s) (g (-δ)) (g δ) α) := by
  intro e
  obtain ⟨_,q,hq,γ,rfl,hγ⟩ := hF
  obtain ⟨m,hm,δ,hδ,hN,hA,hB,_,he⟩ :=
    hp.incoming_bent_arc_eq_in_outgoing_chart hx hy hz hproper hdiff hq hs hout hα hαπ
  obtain ⟨v,_,hv⟩ := medialNearArc_spec hp hx hy hproper
  obtain ⟨⟨a,_,hcomp⟩,_⟩ := overlapNearArc_spec hp.1 hproper hx v
  have hqN := disjoint_left.mp (hp.nearArc_disjoint_closure_other hx hy hz hproper hdiff) hq
  rw [← hv,hcomp] at hq
  have hg := boundedContactGap_of_rotated_nearArc hp hx hz hproper
    (connectedComponentIn_subset _ _ hq) hqN m hm δ hδ hN hA hB
  let i : boundedContactGaps (diskPoleCoordinate x q '' medialContacts P x) := ⟨_,hg⟩
  exact ⟨m,hm,δ,hδ,hN,hA,hB,γ i,mem_range_self i,((hγ i).2.2).trans he⟩
private theorem endpoint_inverse_deriv_cancel {x q z : ℂ} (hq : q ≠ x) (hz : z ≠ q) :
    (2*I*(q-x)/(bishopMobius x q z+I)^2)*bishopMobiusDeriv x q z = 1 := by
  let v := 2*I*(q-x)
  have hnv : v ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (sub_ne_zero.mpr hq)
  have he : bishopMobius x q z+I = -v/(z-q) := by
    rw [bishopMobius_eq_inv hz]
    dsimp only [v]
    rw [div_eq_mul_inv]
    ring
  change (v/(bishopMobius x q z+I)^2)*(v/(z-q)^2) = 1
  rw [he]
  field_simp [hnv,sub_ne_zero.mpr hz]
theorem hasDerivAt_bent_endpoint_in_ancestor_chart {x q z X Q : ℂ} {a b α : ℝ}
    (hq : q ≠ x) (hz : z ≠ q) (hZQ : z ≠ Q) (hS : ‖z-x‖ = ‖q-x‖)
    (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi/2) {t : ℝ}
    (ht : t = 0 ∨ t = 1) (hend : halfPlaneBentArc a b α t = bishopMobius x q z) :
    let phase := Complex.exp (((α*(1-2*t) : ℝ) : ℂ)*I)
    ∃ k : ℝ, 0 < k ∧
      HasDerivAt (fun u : ℝ => bishopMobius X Q
        (bishopMobiusInverse x q (halfPlaneBentArc a b α u)))
        ((k : ℂ)*phase*(bishopMobiusDeriv X Q z*(I*(z-x)))) t := by
  intro phase
  let r := arcRadius a b α
  let v := 2*α*r
  let k := 2*‖q-x‖^2/‖z-q‖^2
  have hk : 0 < k := div_pos (mul_pos (by norm_num)
    (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hq))))
    (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz)))
  have hv : 0 < v := mul_pos (mul_pos (by norm_num) hα) (arcRadius_pos hab hα hαπ)
  have he : HasDerivAt (halfPlaneBentArc a b α) ((v : ℂ)*phase) t := by
    convert! hasDerivAt_halfPlaneBentArc a b α t using 1
    change (v : ℂ)*phase =
      (↑(v*Real.cos (α*(2*t-1))) : ℂ) + ↑(-(v*Real.sin (α*(2*t-1))))*I
    change (v : ℂ)*Complex.exp (↑(α*(1-2*t))*I) = _
    rw [show α*(1-2*t) = -(α*(2*t-1)) by ring]
    rw [Complex.exp_ofReal_mul_I,Real.cos_neg,Real.sin_neg]
    simp only [Complex.ofReal_mul,Complex.ofReal_neg]
    ring
  have hu : halfPlaneBentArc a b α t ≠ -I := by
    obtain ⟨hl,hr⟩ := halfPlaneBentArc_start_end (a := a) (b := b) hα hαπ
    rcases ht with rfl|rfl <;> [rw [hl];rw [hr]] <;> intro h <;> simpa using congrArg Complex.im h
  have hi := hasDerivAt_bishopMobiusInverse_curve (x := x) (q := q) he hu
  have hZ : bishopMobiusInverse x q (halfPlaneBentArc a b α t) = z := by
    rw [hend,bishopMobiusInverse_bishopMobius hq hz]
  have h := hasDerivAt_bishopMobius_curve (x := X) (q := Q) hi (hZ ▸ hZQ)
  rw [hZ,hend] at h
  have hk' := bishopMobiusDeriv_circle_tangent hz hS
  change bishopMobiusDeriv x q z*(I*(z-x)) = (k : ℂ) at hk'
  have hinv := endpoint_inverse_deriv_cancel hq hz
  let D := 2*I*(q-x)/(bishopMobius x q z+I)^2
  change D*bishopMobiusDeriv x q z = 1 at hinv
  have heq : D*(k : ℂ) = I*(z-x) := by rw [← hk',← mul_assoc,hinv,one_mul]
  refine ⟨v/k,div_pos hv hk,?_⟩
  convert! h using 1
  change (↑(v/k) : ℂ)*phase*(bishopMobiusDeriv X Q z*(I*(z-x))) =
    bishopMobiusDeriv X Q z*(D*((v : ℂ)*phase))
  rw [← heq,Complex.ofReal_div]
  field_simp [show (k : ℂ) ≠ 0 by exact_mod_cast hk.ne']
private def arcLevel (a b u h : ℝ) : ℝ := ((u-a)*(b-u)-h^2)/(b-a)
private theorem arcLevel_mono_interval {a b c d u h : ℝ}
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) (hu : u ∈ Icc c d) :
    arcLevel c d u h ≤ arcLevel a b u h := by
  have hab := hac.trans_lt (hcd.trans_le hdb)
  apply (div_le_div_iff₀ (sub_pos.mpr hcd) (sub_pos.mpr hab)).mpr
  have h₁ := mul_nonneg (sub_nonneg.mpr hac)
    (mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr (hu.2.trans hdb)))
  have h₂ := mul_nonneg (sub_nonneg.mpr hdb)
    (mul_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr (hac.trans hu.1)))
  have h₃ := mul_nonneg (sq_nonneg h) (show 0 ≤ (c-a)+(b-d) by linarith)
  nlinarith only [h₁,h₂,h₃]
private theorem arcLevel_on_bentArc {a b α : ℝ} (hab : a < b) (hα : 0 < α)
    (hαπ : α < Real.pi/2) (t : ℝ) :
    let w := halfPlaneBentArc a b α t
    arcLevel a b w.re w.im = (Real.cos α/Real.sin α)*w.im := by
  intro w
  have hs := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  unfold arcLevel
  field_simp [hs.ne',(sub_pos.mpr hab).ne']
  have h := bentArc_equation hab hα hαπ t
  change Real.sin α * (((w.re-a)*(b-w.re))-w.im^2) = _ at h
  linear_combination h
theorem halfPlaneBentArc_im_lt_of_subinterval_of_angle_lt {a b c d α β t s : ℝ}
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) (hβ : 0 < β) (hβα : β < α)
    (hαπ : α < Real.pi/2) (ht : t ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1)
    (he : (halfPlaneBentArc c d β t).re = (halfPlaneBentArc a b α s).re) :
    (halfPlaneBentArc c d β t).im < (halfPlaneBentArc a b α s).im := by
  let z := halfPlaneBentArc c d β t
  let w := halfPlaneBentArc a b α s
  have hab := hac.trans_lt (hcd.trans_le hdb)
  have hα := hβ.trans hβα
  have hβπ := hβα.trans hαπ
  have hz := halfPlaneBentArc_im_pos hcd hβ hβπ ht
  have hw := halfPlaneBentArc_im_pos hab hα hαπ hs
  have hsinα := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have hsinβ := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith [Real.pi_pos])
  have hcosα := Real.cos_pos_of_mem_Ioo (show α ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith [Real.pi_pos],hαπ⟩)
  have hcot : Real.cos α/Real.sin α < Real.cos β/Real.sin β := by
    apply (div_lt_div_iff₀ hsinα hsinβ).mpr
    have h := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hβα) (show α-β < Real.pi by linarith [Real.pi_pos])
    rw [Real.sin_sub] at h
    linarith
  have hleft : z.re ∈ Icc c d := by
    have hbound := halfPlaneBentArc_inside_diameter_disk hcd hβ hβπ ht
    have h := (Complex.abs_re_le_norm (z-(((c+d)/2 : ℝ) : ℂ))).trans_lt
      (show ‖z-(((c+d)/2 : ℝ) : ℂ)‖ < (d-c)/2 by simpa only [dist_eq_norm] using mem_ball.mp hbound)
    simp only [Complex.sub_re,Complex.ofReal_re,abs_lt] at h
    constructor <;> linarith [h.1,h.2]
  have hsmall := arcLevel_on_bentArc hcd hβ hβπ t
  have hbig := arcLevel_on_bentArc hab hα hαπ s
  have hmono := arcLevel_mono_interval (h := z.im) hac hcd hdb hleft
  change arcLevel c d z.re z.im = _ at hsmall
  change arcLevel a b w.re w.im = _ at hbig
  change z.re = w.re at he
  rw [hsmall,he] at hmono
  by_contra! hh
  have hlev : arcLevel a b w.re z.im ≤ arcLevel a b w.re w.im := by
    apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hab.le)
    gcongr
  have hl := (hmono.trans hlev).trans_eq hbig
  have hr := (mul_le_mul_of_nonneg_left hh (div_nonneg hcosα.le hsinα.le)).trans_lt
    (mul_lt_mul_of_pos_right hcot hz)
  linarith
end
end Mo510489
end

-- === MOD: Mo510489.BishopNormalizedDisks ===
section
namespace Mo510489
open Set Metric Complex
open scoped ComplexConjugate
noncomputable section
public def diskPolePower (q y : ℂ) (r : ℝ) : ℝ := ‖y - q‖ ^ 2 - r ^ 2
public def bishopDiskCenter (x q y : ℂ) (r : ℝ) : ℂ :=
  -Complex.I - (2 * Complex.I * (q - x)) * (conj (y - q) / (diskPolePower q y r : ℂ))
public def bishopDiskRadius (x q y : ℂ) (r : ℝ) : ℝ :=
  (2 * ‖q - x‖) * r / diskPolePower q y r
private theorem inv_circle_power {A u : ℂ} {r : ℝ}
    (hu : u ≠ 0) (hΔ : ‖A‖ ^ 2 - r ^ 2 ≠ 0) :
    ‖u - A‖ ^ 2 - r ^ 2 =
      (‖A‖ ^ 2 - r ^ 2) * ‖u‖ ^ 2 *
        (‖u⁻¹ - conj A / ((‖A‖ ^ 2 - r ^ 2 : ℝ) : ℂ)‖ ^ 2 -
          (r / (‖A‖ ^ 2 - r ^ 2)) ^ 2) := by
  let Δ := ‖A‖ ^ 2 - r ^ 2
  have hΔc : (Δ : ℂ) ≠ 0 := by exact_mod_cast hΔ
  have hnorm : ‖((Δ : ℂ) - u * conj A)‖ ^ 2 - r ^ 2 * ‖u‖ ^ 2 =
      Δ * (‖u - A‖ ^ 2 - r ^ 2) := by
    dsimp [Δ]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    ring
  have he : u⁻¹ - conj A / (Δ : ℂ) = ((Δ : ℂ) - u * conj A) / ((Δ : ℂ) * u) := by
    field_simp [hΔc, hu]
  change ‖u - A‖ ^ 2 - r ^ 2 = Δ * ‖u‖ ^ 2 * (‖u⁻¹ - conj A / (Δ : ℂ)‖ ^ 2 - (r / Δ) ^ 2)
  rw [he, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, div_pow, mul_pow, sq_abs, div_pow]
  have hf : Δ * ‖u‖ ^ 2 * (‖((Δ : ℂ) - u * conj A)‖ ^ 2 / (Δ ^ 2 * ‖u‖ ^ 2) - r ^ 2 / Δ ^ 2) =
      (‖((Δ : ℂ) - u * conj A)‖ ^ 2 - r ^ 2 * ‖u‖ ^ 2) / Δ := by
    field_simp [show Δ ≠ 0 from hΔ, norm_ne_zero_iff.mpr hu]
  rw [hf, hnorm, mul_div_cancel_left₀ _ (show Δ ≠ 0 from hΔ)]
private theorem bishopMobius_sub_diskCenter {x q y z : ℂ} {r : ℝ} (hz : z ≠ q) :
    bishopMobius x q z - bishopDiskCenter x q y r =
      -(2 * Complex.I * (q - x)) *
        ((z - q)⁻¹ - conj (y - q) / (diskPolePower q y r : ℂ)) := by
  rw [bishopMobius_eq_inv hz, bishopDiskCenter]
  ring
private theorem bishopDiskRadius_pos {x q y : ℂ} {r : ℝ}
    (hq : q ≠ x) (hr : 0 < r) (hΔ : 0 < diskPolePower q y r) :
    0 < bishopDiskRadius x q y r := by
  have h := norm_pos_iff.mpr (sub_ne_zero.mpr hq)
  unfold bishopDiskRadius
  positivity
private theorem bishopMobius_mem_ball_iff {x q y z : ℂ} {r : ℝ}
    (hq : q ≠ x) (hz : z ≠ q) (hr : 0 < r) (hΔ : 0 < diskPolePower q y r) :
    bishopMobius x q z ∈ ball (bishopDiskCenter x q y r) (bishopDiskRadius x q y r) ↔
      z ∈ ball y r := by
  let A := y - q
  let u := z - q
  let Δ := diskPolePower q y r
  let C := 2 * ‖q - x‖
  have hC : 0 < C := mul_pos (by norm_num) (norm_pos_iff.mpr (sub_ne_zero.mpr hq))
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hCnorm : ‖2 * Complex.I * (q - x)‖ = C := by
    unfold C
    rw [norm_mul, norm_mul, Complex.norm_two, Complex.norm_I, mul_one]
  have hzsub : z - y = u - A := by dsimp [u, A]; ring
  have hpow := inv_circle_power (A := A) (u := u) (r := r) (sub_ne_zero.mpr hz) hΔ.ne'
  change ‖u - A‖ ^ 2 - r ^ 2 =
    Δ * ‖u‖ ^ 2 * (‖u⁻¹ - conj A / (Δ : ℂ)‖ ^ 2 - (r / Δ) ^ 2) at hpow
  rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, bishopMobius_sub_diskCenter hz,
    norm_mul, norm_neg, hCnorm, bishopDiskRadius, mul_div_assoc]
  change C * ‖u⁻¹ - conj A / (Δ : ℂ)‖ < C * (r / Δ) ↔ ‖z - y‖ < r
  rw [mul_lt_mul_iff_of_pos_left hC, hzsub, ← sq_lt_sq₀ (norm_nonneg _) (div_nonneg hr.le hΔ.le),
    ← sq_lt_sq₀ (norm_nonneg _) hr.le]
  constructor
  · intro h
    exact sub_neg.mp (hpow.symm ▸ mul_neg_of_pos_of_neg (mul_pos hΔ (sq_pos_of_pos hu)) (sub_neg.mpr h))
  · intro h
    have hh : Δ * ‖u‖ ^ 2 * (‖u⁻¹ - conj A / (Δ : ℂ)‖ ^ 2 - (r / Δ) ^ 2) < 0 :=
      hpow ▸ sub_neg.mpr h
    exact sub_neg.mp ((mul_lt_mul_iff_of_pos_left (mul_pos hΔ (sq_pos_of_pos hu))).mp (by simpa using hh))
theorem bishopMobius_image_disk {x q y : ℂ} {r : ℝ}
    (hq : q ≠ x) (hr : 0 < r) (hΔ : 0 < diskPolePower q y r) :
    bishopMobius x q '' ball y r = ball (bishopDiskCenter x q y r) (bishopDiskRadius x q y r) := by
  have hgap : r < ‖y - q‖ := (sq_lt_sq₀ hr.le (norm_nonneg _)).mp (sub_pos.mp hΔ)
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hn : z ≠ q := by
      intro he
      rw [he, mem_ball, dist_comm, dist_eq_norm] at hz
      exact hgap.not_ge hz.le
    exact (bishopMobius_mem_ball_iff hq hn hr hΔ).mpr hz
  · intro hw
    have hne : w ≠ -Complex.I := by
      intro he
      rw [he, mem_ball, dist_eq_norm, bishopDiskCenter,
        show -Complex.I - (-Complex.I - (2 * Complex.I * (q - x)) * (conj (y - q) / (diskPolePower q y r : ℂ))) =
          (2 * Complex.I * (q - x)) * (conj (y - q) / (diskPolePower q y r : ℂ)) by ring,
        norm_mul, norm_div,
        norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ, norm_mul, norm_mul, Complex.norm_two,
        Complex.norm_I, mul_one, bishopDiskRadius, mul_div_assoc] at hw
      have hC : 0 < 2 * ‖q - x‖ := mul_pos (by norm_num) (norm_pos_iff.mpr (sub_ne_zero.mpr hq))
      exact hgap.not_ge ((div_lt_div_iff_of_pos_right hΔ).mp ((mul_lt_mul_iff_of_pos_left hC).mp hw)).le
    let z := bishopMobiusInverse x q w
    have he : bishopMobius x q z = w := bishopMobius_bishopMobiusInverse hq hne
    exact ⟨z, (bishopMobius_mem_ball_iff hq (bishopMobiusInverse_ne_pole hq hne) hr hΔ).mp (he.symm ▸ hw), he⟩
public def bishopPoleDiskFunctional (x q y w : ℂ) : ℝ :=
    2 * ((-(y - q) / (2 * Complex.I * (q - x))) * (w + Complex.I)).re
private theorem bishopMobius_halfPlane_iff {x q y z : ℂ} {r : ℝ}
    (hq : q ≠ x) (hz : z ≠ q) (hr : 0 < r) (hΔ : diskPolePower q y r = 0) :
    1 < bishopPoleDiskFunctional x q y (bishopMobius x q z) ↔ z ∈ ball y r := by
  let A := y - q
  let u := z - q
  let C : ℂ := 2 * Complex.I * (q - x)
  have hC : C ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (sub_ne_zero.mpr hq)
  have hu : u ≠ 0 := sub_ne_zero.mpr hz
  have hN : 0 < normSq u := Complex.normSq_pos.mpr hu
  have he : (-A / C) * (bishopMobius x q z + Complex.I) = A / u := by
    rw [bishopMobius_eq_inv hz]
    change (-A / C) * (-Complex.I - C * u⁻¹ + Complex.I) = A / u
    field_simp [hC, hu]
    ring
  have hnorm : ‖A‖ ^ 2 = r ^ 2 := sub_eq_zero.mp hΔ
  have hzy : z - y = u - A := by dsimp [u, A]; ring
  unfold bishopPoleDiskFunctional
  change 1 < 2 * ((-A / C) * (bishopMobius x q z + Complex.I)).re ↔ z ∈ ball y r
  rw [he, Complex.div_re, ← add_div, ← mul_div_assoc, lt_div_iff₀ hN, one_mul,
    mem_ball, dist_eq_norm, hzy, ← sq_lt_sq₀ (norm_nonneg _) hr.le]
  rw [Complex.sq_norm] at hnorm
  rw [Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hnorm ⊢
  constructor <;> intro h <;> nlinarith only [hnorm, h]
theorem bishopMobius_image_disk_of_pole_on_sphere {x q y : ℂ} {r : ℝ}
    (hq : q ≠ x) (hr : 0 < r) (hΔ : diskPolePower q y r = 0) :
    bishopMobius x q '' ball y r = {w | 1 < bishopPoleDiskFunctional x q y w} := by
  have hnorm : ‖y - q‖ = r :=
    (sq_eq_sq₀ (norm_nonneg _) hr.le).mp (sub_eq_zero.mp hΔ)
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hn : z ≠ q := by
      intro he
      rw [he, mem_ball, dist_comm, dist_eq_norm, hnorm] at hz
      exact (lt_irrefl _ hz)
    exact (bishopMobius_halfPlane_iff hq hn hr hΔ).mpr hz
  · intro hw
    have hn : w ≠ -Complex.I := by
      rintro rfl
      change 1 < bishopPoleDiskFunctional x q y (-Complex.I) at hw
      norm_num [bishopPoleDiskFunctional] at hw
    let z := bishopMobiusInverse x q w
    have he : bishopMobius x q z = w := bishopMobius_bishopMobiusInverse hq hn
    exact ⟨z, (bishopMobius_halfPlane_iff hq (bishopMobiusInverse_ne_pole hq hn) hr hΔ).mp
      (he.symm ▸ hw), he⟩
theorem bishopMobius_mem_transformed_sphere {x q y z : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hΔ : 0 < diskPolePower q y r) (hz : z ∈ sphere y r) :
    bishopMobius x q z ∈ sphere (bishopDiskCenter x q y r) (bishopDiskRadius x q y r) := by
  have hgap : r < ‖y - q‖ := (sq_lt_sq₀ hr (norm_nonneg _)).mp (sub_pos.mp hΔ)
  have hne : z ≠ q := by
    intro he
    rw [he, mem_sphere, dist_comm, dist_eq_norm] at hz
    exact hgap.ne hz.symm
  have hnorm : ‖(z - q) - (y - q)‖ = r := by
    rw [show z - q - (y - q) = z - y by ring, ← dist_eq_norm]
    exact mem_sphere.mp hz
  have h := norm_inv_sub_circleCenter hr (sub_ne_zero.mpr hne) hnorm hΔ.ne'
  change ‖(z - q)⁻¹ - conj (y - q) / (diskPolePower q y r : ℂ)‖ =
    r / |diskPolePower q y r| at h
  rw [mem_sphere, dist_eq_norm, bishopMobius_sub_diskCenter hne, norm_mul, norm_neg, h, abs_of_pos hΔ,
    norm_mul, norm_mul, Complex.norm_two, Complex.norm_I, mul_one, bishopDiskRadius, mul_div_assoc]
theorem bishopMobius_tangent_on_transformed_sphere {x q y z : ℂ} {r : ℝ}
    (hΔ : 0 < diskPolePower q y r) (hz : z ∈ sphere y r) (hne : z ≠ q) :
    bishopMobiusDeriv x q z * (Complex.I * (z - y)) =
      ((diskPolePower q y r / normSq (z - q) : ℝ) : ℂ) * Complex.I *
        (bishopMobius x q z - bishopDiskCenter x q y r) := by
  let u := z - q
  let A := y - q
  let C : ℂ := 2 * Complex.I * (q - x)
  let Δ := diskPolePower q y r
  have hu : u ≠ 0 := sub_ne_zero.mpr hne
  have hDc : (Δ : ℂ) ≠ 0 := by exact_mod_cast hΔ.ne'
  have hzsub : z - y = u - A := by dsimp [u, A]; ring
  have hn : ‖u - A‖ = r := by
    rw [← hzsub, ← dist_eq_norm]
    exact mem_sphere.mp hz
  have hsq : (u - A) * conj (u - A) = ((r ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, ← Complex.sq_norm, hn]
  have hdelta : (Δ : ℂ) - u * conj A = (A - u) * conj u := by
    change ((‖A‖ ^ 2 - r ^ 2 : ℝ) : ℂ) - u * conj A = _
    rw [Complex.ofReal_sub, Complex.sq_norm, ← Complex.mul_conj]
    rw [map_sub] at hsq
    linear_combination hsq
  have hradial : bishopMobius x q z - bishopDiskCenter x q y r =
      (C / (Δ : ℂ)) * (u - A) * (conj u / u) := by
    rw [bishopMobius_sub_diskCenter hne]
    calc
      _ = -C * (((Δ : ℂ) - u * conj A) / ((Δ : ℂ) * u)) := by
        change -C * (u⁻¹ - conj A / (Δ : ℂ)) = _
        field_simp [hu, hDc]
      _ = _ := by
        rw [hdelta]
        field_simp [hu, hDc]
        ring
  rw [hradial, hzsub]
  change C / u ^ 2 * (Complex.I * (u - A)) =
    ((Δ / normSq u : ℝ) : ℂ) * Complex.I * (C / (Δ : ℂ) * (u - A) * (conj u / u))
  rw [Complex.ofReal_div, ← Complex.mul_conj]
  field_simp [hu, hDc, show conj u ≠ 0 from (map_ne_zero (starRingEnd ℂ)).mpr hu]
theorem bishopTangentSine_of_transformed_circle {x q y z : ℂ} {r : ℝ}
    (hr : 0 < r) (hΔ : 0 < diskPolePower q y r) (hz : z ∈ sphere y r) :
    bishopTangentSine x q z (Complex.I * (z - y)) =
      |(bishopMobius x q z - bishopDiskCenter x q y r).re| / bishopDiskRadius x q y r := by
  have hgap : r < ‖y - q‖ := (sq_lt_sq₀ hr.le (norm_nonneg _)).mp (sub_pos.mp hΔ)
  have hne : z ≠ q := by
    intro he
    rw [he, mem_sphere, dist_comm, dist_eq_norm] at hz
    exact hgap.ne hz.symm
  let d := diskPolePower q y r / normSq (z - q)
  have hd : 0 < d := div_pos hΔ (Complex.normSq_pos.mpr (sub_ne_zero.mpr hne))
  let W := bishopMobius x q z - bishopDiskCenter x q y r
  have hW : ‖W‖ = bishopDiskRadius x q y r := by
    rw [← dist_eq_norm]
    exact mem_sphere.mp (bishopMobius_mem_transformed_sphere hr.le hΔ hz)
  unfold bishopTangentSine
  rw [bishopMobius_tangent_on_transformed_sphere hΔ hz hne]
  change |((d : ℂ) * Complex.I * W).im| / ‖(d : ℂ) * Complex.I * W‖ = |W.re| / _
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, mul_one, add_zero, zero_add,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd, Complex.norm_I, abs_mul, hW]
  exact mul_div_mul_left _ _ hd.ne'
theorem normalizedCircleSine_stability {c c' z z' : ℂ} {r r' : ℝ}
    (hr : 0 < r) (hr' : 0 < r') (hz' : z' ∈ sphere c' r') :
    |(|(z - c).re| / r - |(z' - c').re| / r')| ≤
      (dist z z' + dist c c' + |r - r'|) / r := by
  let a := |(z - c).re|
  let b := |(z' - c').re|
  have hb : b ≤ r' := (Complex.abs_re_le_norm _).trans_eq ((dist_eq_norm _ _).symm.trans (mem_sphere.mp hz'))
  have hdiff : |a - b| ≤ dist z z' + dist c c' := by
    have h₁ : |a - b| ≤ |(z - c).re - (z' - c').re| := by
      simpa only [a, b, Real.norm_eq_abs] using abs_norm_sub_norm_le (z - c).re (z' - c').re
    have h₂ : (z - c).re - (z' - c').re = ((z - z') - (c - c')).re := by
      rw [Complex.sub_re, Complex.sub_re, Complex.sub_re, Complex.sub_re, Complex.sub_re]
      ring
    rw [h₂] at h₁
    rw [dist_eq_norm, dist_eq_norm]
    exact h₁.trans ((Complex.abs_re_le_norm _).trans (norm_sub_le _ _))
  change |a / r - b / r'| ≤ _
  have heq : a / r - b / r' = (a - b) / r + (b / r') * ((r' - r) / r) := by
    field_simp [hr.ne', hr'.ne']
    ring
  rw [heq]
  calc
    _ ≤ |(a - b) / r| + |(b / r') * ((r' - r) / r)| := abs_add_le _ _
    _ = |a - b| / r + (b / r') * (|r - r'| / r) := by
      simp only [abs_mul, abs_div, abs_of_pos hr, abs_of_pos hr', show |b| = b from abs_abs _, abs_sub_comm r' r]
    _ ≤ (dist z z' + dist c c') / r + |r - r'| / r := by
      exact add_le_add (div_le_div_of_nonneg_right hdiff hr.le)
        (mul_le_of_le_one_left (div_nonneg (abs_nonneg _) hr.le) ((div_le_one hr').mpr hb))
    _ = _ := by ring
theorem bishopMobius_image_disjoint_disk_im_nonpos {x q y : ℂ} {r : ℝ}
    (hdis : Disjoint (ball x ‖q - x‖) (ball y r)) :
    bishopMobius x q '' ball y r ⊆ {w | w.im ≤ 0} := by
  rintro _ ⟨z, hz, rfl⟩
  by_contra! h
  have hp : 0 < (bishopMobius x q z).im := lt_of_not_ge h
  have hz' : z ≠ q := by
    intro heq
    have hzero : bishopMobius x q q = 0 := by simp [bishopMobius]
    rw [heq, hzero, Complex.zero_im] at hp
    exact (lt_irrefl _ hp)
  exact disjoint_left.mp hdis (mem_ball.mpr (by rw [dist_eq_norm]; exact (bishopMobius_im_pos_iff hz').mp hp)) hz
theorem bishopDiskCenter_im_add_radius_nonpos {x q y : ℂ} {r : ℝ}
    (hq : q ≠ x) (hr : 0 < r) (hΔ : 0 < diskPolePower q y r)
    (hdis : Disjoint (ball x ‖q - x‖) (ball y r)) :
    (bishopDiskCenter x q y r).im + bishopDiskRadius x q y r ≤ 0 := by
  let c := bishopDiskCenter x q y r
  let R := bishopDiskRadius x q y r
  have hR : 0 < R := bishopDiskRadius_pos hq hr hΔ
  have hsub := bishopMobius_image_disjoint_disk_im_nonpos hdis
  rw [bishopMobius_image_disk hq hr hΔ] at hsub
  have hc : c.im ≤ 0 := hsub (mem_ball_self hR)
  change c.im + R ≤ 0
  by_contra! h
  let t : ℝ := (R - c.im) / 2
  have ht : 0 < t := by dsimp [t]; linarith
  have htR : t < R := by dsimp [t]; linarith
  have hct : c + t * Complex.I ∈ ball c R := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht, Complex.norm_I, mul_one]
    exact htR
  have hp : (c + t * Complex.I).im ≤ 0 := hsub hct
  rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, zero_mul, mul_one, add_zero] at hp
  dsimp [t] at hp
  linarith
theorem continuousOn_bishopDiskData (x q : ℂ) :
    ContinuousOn (fun p : ℂ × ℝ => (bishopDiskCenter x q p.1 p.2, bishopDiskRadius x q p.1 p.2))
      {p : ℂ × ℝ | 0 < diskPolePower q p.1 p.2} := by
  let S : Set (ℂ × ℝ) := {p : ℂ × ℝ | 0 < diskPolePower q p.1 p.2}
  have hΔ : Continuous (fun p : ℂ × ℝ => diskPolePower q p.1 p.2) := by
    unfold diskPolePower
    fun_prop
  have hconj : Continuous (fun p : ℂ × ℝ => conj (p.1 - q)) :=
    Complex.continuous_conj.comp (continuous_fst.sub continuous_const)
  have hc : ContinuousOn (fun p : ℂ × ℝ => bishopDiskCenter x q p.1 p.2) S := by
    unfold bishopDiskCenter
    exact continuousOn_const.sub (continuousOn_const.mul (hconj.continuousOn.div
      ((Complex.continuous_ofReal.comp hΔ).continuousOn)
      (fun p hp => Complex.ofReal_ne_zero.mpr (ne_of_gt hp))))
  have hr : ContinuousOn (fun p : ℂ × ℝ => bishopDiskRadius x q p.1 p.2) S := by
    unfold bishopDiskRadius
    exact (continuous_const.mul continuous_snd).continuousOn.div hΔ.continuousOn (fun p hp => ne_of_gt hp)
  exact hc.prodMk hr
end
end Mo510489
end

-- === MOD: Mo510489.BishopRegularStops ===
section
namespace Mo510489
open Set Metric
open OMA.S_mo_510489
noncomputable section
theorem JordanPolygon.finite_multiple_contact_centers {P : Set Plane} (hp : JordanPolygon P)
    (hproper : P ≠ univ) :
    {z ∈ medialAxis P | ¬ ∃ a b : Plane, a ≠ b ∧ medialContacts P z = {a,b}}.Finite := by
  classical
  obtain ⟨E,_,hcover,_,_,hquad⟩ := hp.exists_medialAxis_tree_with_quadratic ∅
  let : Finite E.Edge := E.finite_edge
  obtain ⟨m,v,_,_,hfront,_,_⟩ := hp.exists_indexed_frontier
  choose cuts hcuts using fun j => (hquad j).exists_two_contact_edge_cells hp.1 hproper hfront
    (E.injective_curve j) (E.continuous_curve j)
  let bad := (E.vertices : Set Plane) ∪ ⋃ j, E.curve j '' (cuts j : Set ℝ)
  have hfin : bad.Finite := E.vertices.finite_toSet.union
    (Set.finite_iUnion (fun j => (cuts j).finite_toSet.image (E.curve j)))
  apply hfin.subset
  rintro z ⟨hz,hbad⟩
  rcases hcover ▸ hz with hv | he
  · exact Or.inl hv.1
  obtain ⟨j,t,ht,rfl⟩ := mem_iUnion.mp he
  by_cases htbad : t ∈ cuts j
  · exact Or.inr (mem_iUnion.mpr ⟨j,mem_image_of_mem _ htbad⟩)
  obtain ⟨left,_,htcell⟩ := exists_signInterval_of_notMem_cuts htbad
  obtain ⟨i,k,hpair⟩ := hcuts j left t htcell hz
  obtain ⟨hEq,hne⟩ := hpair t htcell hz.1
  exact (hbad ⟨_,_,hne,hEq⟩).elim
theorem JordanPolygon.exists_two_contact_threshold {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (q : ℂ)
    {κ₀ κ₁ : ℝ} (hlt : κ₀ < κ₁) :
    ∃ κ ∈ Ioo κ₀ κ₁, ∀ z : ↥(medialAxis P \ {x}), rootFarArcSineMax hp hx hproper q z = κ →
      ∃ a b : Plane, a ≠ b ∧ medialContacts P z.val = {a,b} := by
  classical
  let E := {z ∈ medialAxis P | ¬ ∃ a b : Plane, a ≠ b ∧ medialContacts P z = {a,b}}
  let B := (Subtype.val : ↥(medialAxis P \ {x}) → Plane) ⁻¹' E
  have hfin : B.Finite := (hp.finite_multiple_contact_centers hproper).preimage
    (fun _ _ _ _ h => Subtype.ext h)
  have hvals := hfin.image (rootFarArcSineMax hp hx hproper q)
  obtain ⟨κ,hκ,havoid⟩ := (Ioo_infinite hlt).exists_notMem_finset hvals.toFinset
  refine ⟨κ,hκ,?_⟩
  intro z he
  by_contra hbad
  apply havoid
  exact hvals.mem_toFinset.mpr ⟨z,⟨z.property.1,hbad⟩,he⟩
theorem JordanPolygon.farArcSineMax_attained_at_contact {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (y : ↥(medialAxis P \ {x}))
    (q : Plane) (hqx : q ≠ x) (hsafe : q ∉ closedBall y.val (clearance P y.val)) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let M := rootFarArcSineMax hp hx hproper (e q) y
    M < 1 → ∃ a ∈ medialContacts P y.val, a ∈ rootMedialFarArc hp hx hproper y ∧
      bishopTangentSine (e x) (e q) (e a) (Complex.I*(e a-e y.val)) = M := by
  intro e M hsmall
  let F := rootMedialFarArc hp hx hproper y
  let inv := bishopMobius (e x) (e q)
  let R := clearance P y.val
  let C := bishopDiskCenter (e x) (e q) (e y.val) R
  let r := bishopDiskRadius (e x) (e q) (e y.val) R
  let val := fun z : Plane => bishopTangentSine (e x) (e q) (e z) (Complex.I*(e z-e y.val))
  have hpq := e.injective.ne hqx
  have hqF : e q ∉ e '' F := by
    rintro ⟨z,hz,he⟩
    exact hsafe (e.injective he ▸ sphere_subset_closedBall hz.1)
  obtain ⟨a,ha,hm⟩ := exists_isMaxOn_bishopFarArcSine hp y.property.1
    ⟨hx,fun he => y.property.2 he.symm⟩ hproper hpq hqF
  have hgreat : IsGreatest (val '' F) (val a) := by
    refine ⟨mem_image_of_mem _ ha,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact hm hv
  have heq : val a = M := hgreat.csSup_eq.symm
  refine ⟨a,?_,ha,heq⟩
  by_contra hnot
  let N := medialNearArc hp y.property.1 ⟨hx,fun he => y.property.2 he.symm⟩ hproper
  let S := sphere y.val R \ medialContacts P y.val
  obtain ⟨v,_,hv⟩ := medialNearArc_spec hp y.property.1
    ⟨hx,fun he => y.property.2 he.symm⟩ hproper
  obtain ⟨⟨b,hb,hN⟩,_⟩ := overlapNearArc_spec hp.1 hproper y.property.1 v
  have hNc : N = connectedComponentIn S b := hv.symm.trans hN
  have hav : a ∉ closure N := by
    intro h
    apply ha.2
    change a ∈ N
    rw [hNc] at h ⊢
    have hpc : IsPreconnected (insert a (connectedComponentIn S b)) :=
      isPreconnected_connectedComponentIn.subset_closure (subset_insert ..) (insert_subset h subset_closure)
    have hS : a ∈ S := ⟨ha.1,hnot⟩
    exact hpc.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hb))
      (insert_subset hS (connectedComponentIn_subset S b)) (mem_insert ..)
  have hR := clearance_pos hp.1 hproper y.property.1.1
  have hgap : R < ‖e y.val-e q‖ := by
    rw [← dist_eq_norm,e.isometry.dist_eq,dist_comm]
    exact lt_of_not_ge hsafe
  have hΔ : 0 < diskPolePower (e q) (e y.val) R :=
    sub_pos.mpr ((sq_lt_sq₀ hR.le (norm_nonneg _)).mpr hgap)
  have hr : 0 < r := by
    change 0 < 2*‖e q-e x‖*R/diskPolePower (e q) (e y.val) R
    exact div_pos (mul_pos (mul_pos (by norm_num) (norm_pos_iff.mpr (sub_ne_zero.mpr hpq))) hR) hΔ
  have hshape {w : Plane} (hw : w ∈ sphere y.val R) : val w = |(inv (e w)-C).re|/r := by
    apply bishopTangentSine_of_transformed_circle hR hΔ
    rwa [mem_sphere,e.isometry.dist_eq]
  let u := fun t => supportCircleRotation (e y.val) (e a) t
  have hu₀ : u 0 = e a := by simp [u,supportCircleRotation_apply]
  have haR : ‖e a-e y.val‖ = R := by rw [← dist_eq_norm,e.isometry.dist_eq]; exact mem_sphere.mp ha.1
  have huS (t : ℝ) : e.symm (u t) ∈ sphere y.val R := by
    rw [mem_sphere,← e.isometry.dist_eq,e.apply_symm_apply,dist_eq_norm]
    simp [u,supportCircleRotation_apply,Complex.norm_exp,Complex.mul_re,haR]
  have huc : Continuous u := by
    change Continuous (fun t => supportCircleRotation _ _ t)
    simp only [supportCircleRotation_apply]; fun_prop
  have hfar : ∀ᶠ t in nhds (0 : ℝ), e.symm (u t) ∈ F := by
    have h := (e.symm.continuous.comp huc).continuousAt (x := (0:ℝ))
    have h' := h (isClosed_closure.isOpen_compl.mem_nhds
      (show e.symm (u 0) ∉ closure N by simpa [hu₀] using hav))
    filter_upwards [h'] with t ht
    exact ⟨huS t,fun h => ht (subset_closure h)⟩
  let L := (bishopMobiusDeriv (e x) (e q) (e a))*(Complex.I*(e a-e y.val))
  let f := fun t => (inv (u t)-C).re
  have he' : ∀ᶠ t in nhds (0 : ℝ), |f t| ≤ |f 0| := by
    filter_upwards [hfar] with t ht
    have hh := hm ht
    change val (e.symm (u t)) ≤ val a at hh
    rw [hshape (huS t),hshape ha.1,e.apply_symm_apply] at hh
    simpa [f,hu₀] using (div_le_div_iff_of_pos_right hr).mp hh
  have hcoe : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    change HasDerivAt (⇑Complex.ofRealCLM) (Complex.ofRealCLM 1) 0
    exact Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have huD : HasDerivAt u (Complex.I*(e a-e y.val)) 0 := by
    have hexp := (Complex.hasDerivAt_exp ((0 : ℂ)*Complex.I)).comp (0 : ℝ) (hcoe.mul_const Complex.I)
    have hd := (hexp.const_mul (e a-e y.val)).const_add (e y.val)
    convert! hd using 1
    · funext t; simp [u,supportCircleRotation_apply]
    · simp; ring
  have haneq : e a ≠ e q := fun h => hqF ⟨a,ha,h⟩
  have hd := hasDerivAt_bishopMobius_curve (x := e x) huD (hu₀ ▸ haneq)
  rw [hu₀] at hd
  have hder : HasDerivAt f L.re 0 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hd.sub_const C)
  have hre : L.re = 0 := by
    rcases le_or_gt 0 (f 0) with h|h
    · apply IsLocalMax.hasDerivAt_eq_zero _ hder
      filter_upwards [he'] with t ht
      exact (le_abs_self _).trans (by rwa [abs_of_nonneg h] at ht)
    · apply IsLocalMin.hasDerivAt_eq_zero _ hder
      filter_upwards [he'] with t ht
      have hh := neg_abs_le (f t)
      rw [abs_of_neg h] at ht
      linarith
  have hL : L ≠ 0 := mul_ne_zero (bishopMobiusDeriv_ne_zero hpq haneq)
    (mul_ne_zero Complex.I_ne_zero (norm_pos_iff.mp (haR ▸ hR)))
  have hv1 : val a = 1 := by
    change |L.im|/‖L‖ = 1
    rw [Complex.abs_im_eq_norm.mpr hre,div_self (norm_ne_zero_iff.mpr hL)]
  exact hsmall.ne (heq.symm.trans hv1)
end
end Mo510489
end

-- === MOD: Mo510489.BishopRegularRoot ===
section
namespace Mo510489
open Set Metric
open OMA.S_mo_510489 (Plane)
theorem JordanPolygon.infinite_medialAxis {P : Set Plane} (hp : JordanPolygon P) :
    (medialAxis P).Infinite := by
  intro hfinite
  obtain ⟨m,v,hm,_,hF,hne,_⟩ := hp.exists_indexed_frontier
  have hfiniteF : (frontier P).Finite := by
    apply (hfinite.biUnion (fun x _ => (medialContacts_finite_of_indexed_frontier hp.1 hF x).1)).subset
    intro z hz
    have hcl := frontier_subset_closure hz
    rw [← hp.iUnion_medialDisks,hfinite.closure_biUnion] at hcl
    obtain ⟨x,hx,hz'⟩ := mem_iUnion₂.mp hcl
    have hle := mem_closedBall.mp (closure_ball_subset_closedBall hz')
    have hnot : z ∉ P := (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1)) hz
    have hge : clearance P x ≤ dist z x := (infDist_le_dist_of_mem hnot).trans_eq (dist_comm x z)
    exact mem_iUnion₂.mpr ⟨x,hx,hz,mem_sphere.mpr (le_antisymm hle hge)⟩
  let i : Fin m := ⟨0,by omega⟩
  have hside : segment ℝ (v i.castSucc) (v i.succ) ⊆ frontier P := by
    rw [hF]
    exact fun _ hz => mem_iUnion.mpr ⟨i,hz⟩
  have hs := hfiniteF.subset hside
  rw [segment_eq_image_lineMap] at hs
  exact ((Icc_infinite (zero_lt_one : (0:ℝ) < 1)).image
    (AffineMap.lineMap_injective (k := ℝ) (hne i)).injOn) hs
theorem JordanPolygon.exists_two_contact_root {P : Set Plane} (hp : JordanPolygon P) (hproper : P ≠ univ) :
    ∃ r ∈ medialAxis P, ∃ a b : Plane, a ≠ b ∧ medialContacts P r = {a,b} := by
  classical
  by_contra! hn
  apply hp.infinite_medialAxis
  exact (hp.finite_multiple_contact_centers hproper).subset fun r hr =>
    ⟨hr,fun ⟨a,b,hab,hpair⟩ => hn r hr a b hab hpair⟩
end Mo510489
end

-- === MOD: Mo510489.BishopCutLocalFiniteness ===
section
namespace Mo510489
open Set Metric
open OMA.S_mo_510489
noncomputable section
theorem clearance_le_twice_of_mem_closedBall {P : Set Plane} {c z : Plane}
    (hz : z ∈ closedBall c (clearance P c)) : clearance P z ≤ 2 * clearance P c := by
  have h : clearance P z ≤ clearance P c + dist z c := infDist_le_infDist_add_dist
  linarith only [h, mem_closedBall.mp hz]
theorem compact_center_clearance_floor {A P : Set Plane} (hA : Bornology.IsBounded A)
    (hrel : closure A ∩ P ⊆ A) {d : ℝ} (hd : 0 < d) :
    IsCompact {a : A | d ≤ clearance P a.val} := by
  have hclosed : IsClosed {z : Plane | d ≤ clearance P z} :=
    isClosed_le continuous_const (continuous_infDist_pt Pᶜ)
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  have he : (Subtype.val : A → Plane) '' {a : A | d ≤ clearance P a.val} =
      closure A ∩ {z : Plane | d ≤ clearance P z} := by
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨subset_closure a.property, ha⟩
    · rintro ⟨hc, hz⟩
      have hzP : z ∈ P := by
        by_contra h
        have hzero : clearance P z = 0 := infDist_zero_of_mem h
        exact (hd.trans_le hz).ne' hzero
      exact ⟨⟨z, hrel ⟨hc, hzP⟩⟩, hz, rfl⟩
  rw [he]
  exact hA.isCompact_closure.inter_right hclosed
theorem finite_centers_above_clearance {ι : Type*} {A P : Set Plane}
    (hA : Bornology.IsBounded A) (hrel : closure A ∩ P ⊆ A)
    (c : ι → A) (hloc : LocallyFinite (fun i => ({c i} : Set A))) {d : ℝ} (hd : 0 < d) :
    {i | d ≤ clearance P (c i).val}.Finite := by
  have h := hloc.finite_nonempty_inter_compact (compact_center_clearance_floor hA hrel hd)
  exact h.subset fun i hi => ⟨c i, rfl, hi⟩
theorem locallyFinite_clearance_disks {ι : Type*} {A P : Set Plane}
    (ho : IsOpen P) (hproper : P ≠ univ) (hA : Bornology.IsBounded A)
    (hrel : closure A ∩ P ⊆ A) (c : ι → A)
    (hloc : LocallyFinite (fun i => ({c i} : Set A))) :
    LocallyFinite (fun i => (Subtype.val : P → Plane) ⁻¹' closedBall (c i).val (clearance P (c i).val)) := by
  intro x
  let R := clearance P x.val
  have hR : 0 < R := clearance_pos ho hproper x.property
  refine ⟨(Subtype.val : P → Plane) ⁻¹' ball x.val (R / 2),
    continuous_subtype_val.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (half_pos hR)), ?_⟩
  apply (finite_centers_above_clearance (P := P) hA hrel c hloc (show 0 < R / 4 by positivity)).subset
  rintro i ⟨z, hz, hzx⟩
  have hnear : dist x.val z.val < R / 2 := (dist_comm _ _).trans_lt (mem_ball.mp hzx)
  have hdiff : R ≤ clearance P z.val + dist x.val z.val := infDist_le_infDist_add_dist
  have hlarge := clearance_le_twice_of_mem_closedBall hz
  change R / 4 ≤ clearance P (c i).val
  linarith only [hnear, hdiff, hlarge]
theorem locallyFinite_finite_fiber_cuts {ι : Type*} {J : ι → Type*} [∀ i, Finite (J i)]
    {P : Set Plane} {D : ι → Set P} (hloc : LocallyFinite D) (γ : (i : ι) → J i → Curve)
    (hsupport : ∀ i j, (Subtype.val : P → Plane) ⁻¹' cutInterior (γ i j) ⊆ D i) :
    LocallyFinite (fun k : Σ i, J i => (Subtype.val : P → Plane) ⁻¹' cutInterior (γ k.1 k.2)) := by
  intro x
  obtain ⟨V, hV, hfin⟩ := hloc x
  refine ⟨V, hV, ?_⟩
  have H := hfin.biUnion (fun i _ => finite_range (Sigma.mk i : J i → Σ i, J i))
  apply H.subset
  rintro ⟨i,j⟩ ⟨z, hz, hzV⟩
  exact mem_iUnion₂.mpr ⟨i, ⟨z, hsupport i j hz, hzV⟩, j, rfl⟩
theorem JordanPolygon.locallyFinite_supported_medial_cuts {ι : Type*} {J : ι → Type*}
    [∀ i, Finite (J i)] {P : Set Plane} (hp : JordanPolygon P) (hproper : P ≠ univ)
    (c : ι → medialAxis P) (hloc : LocallyFinite (fun i => ({c i} : Set (medialAxis P))))
    (γ : (i : ι) → J i → Curve)
    (hsupport : ∀ i j, cutInterior (γ i j) ⊆ closedBall (c i).val (clearance P (c i).val)) :
    LocallyFinite (fun k : Σ i, J i => (Subtype.val : P → Plane) ⁻¹' cutInterior (γ k.1 k.2)) := by
  obtain ⟨m, v, _, _, hF, hne, _⟩ := hp.exists_indexed_frontier
  have hrel : closure (medialAxis P) ∩ P ⊆ medialAxis P :=
    fun _ hx => medialAxis_mem_of_mem_closure_of_indexed_frontier hp.1 hproper hF hne hx.2 hx.1
  have hbound := hp.2.1.subset (show medialAxis P ⊆ P from fun _ hx => hx.1)
  exact locallyFinite_finite_fiber_cuts (locallyFinite_clearance_disks hp.1 hproper hbound hrel c hloc)
    γ (fun i j => preimage_mono (hsupport i j))
theorem locallyFinite_range_cuts {ι : Type*} {P : Set Plane} (γ : ι → Curve)
    (hloc : LocallyFinite fun i => (Subtype.val : P → Plane) ⁻¹' cutInterior (γ i)) :
    LocallyFinite fun σ : range γ => (Subtype.val : P → Plane) ⁻¹' cutInterior σ.val :=
  LocallyFinite.of_comp_surjective (g := Set.rangeFactorization γ) Set.rangeFactorization_surjective hloc
theorem JordanPolygon.exists_locallyFinite_nonroot_stopCuts {ι : Type*} {P : Set Plane}
    (hp : JordanPolygon P) (hproper : P ≠ univ) (c : ι → medialAxis P) (root : Plane)
    (hr : ∀ i, root ∈ medialAxis P \ {(c i).val})
    (hloc : LocallyFinite (fun i => ({c i} : Set (medialAxis P))))
    {α : ℝ} (hα : 0 < α) (hαπ : α < Real.pi / 2) :
    ∃ q : ι → Plane, (∀ i, q i ∈ medialNearArc hp (c i).property (hr i) hproper) ∧
      let G i := boundedContactGaps (diskPoleCoordinate (c i).val (q i) '' medialContacts P (c i).val)
      (∀ i, (G i).Finite ∧ (G i).Nonempty) ∧ ∃ γ : (i : ι) → G i → Curve,
        (∀ i j, IsCrosscut P (γ i j) ∧
          Nonempty (NormalizedCut P (γ i j) (Real.pi ^ 2 / (2 * α)) (Real.sin α)) ∧
          (∃ a ∈ medialContacts P (c i).val, ∃ b ∈ medialContacts P (c i).val,
            diskPoleCoordinate (c i).val (q i) a = j.val.1 ∧ diskPoleCoordinate (c i).val (q i) b = j.val.2 ∧
            ({γ i j 0, γ i j 1} : Set Plane) = {a, b}) ∧
          cutInterior (γ i j) ⊆ ball (c i).val (clearance P (c i).val) ∧
          cutInterior (γ i j) ⊆ stopGapCap (c i).val (q i) j.val) ∧
        (∀ i, Pairwise fun j k => Disjoint (cutInterior (γ i j)) (cutInterior (γ i k))) ∧
        LocallyFinite (fun k : Σ i, G i => (Subtype.val : P → Plane) ⁻¹' cutInterior (γ k.1 k.2)) := by
  classical
  choose q hq hfin hne γ hc hdis using fun i =>
    exists_nonroot_stopGap_cuts hp (c i).property (hr i) hproper hα hαπ
  let G i := boundedContactGaps (diskPoleCoordinate (c i).val (q i) '' medialContacts P (c i).val)
  let (i : ι) : Finite (G i) := (hfin i).to_subtype
  refine ⟨q, hq, fun i => ⟨hfin i, hne i⟩, γ, hc, hdis, ?_⟩
  exact hp.locallyFinite_supported_medial_cuts hproper c hloc γ fun i j =>
    (hc i j).2.2.2.1.trans ball_subset_closedBall
end
end Mo510489
end

-- === MOD: Mo510489.BishopBranchLocalFiniteness ===
section
namespace Mo510489
open Set Metric Filter SimpleGraph
open scoped Topology
open OMA.S_mo_510489 (Plane)
noncomputable section
theorem finite_high_clearance_of_branch_exit {P : Set Plane} (s : ℕ → medialAxis P)
    {z : Plane} (hout : z ∉ P) (hlim : Tendsto (fun n => (s n).val) atTop (𝓝 z))
    {d : ℝ} (hd : 0 < d) :
    (range s ∩ {x : medialAxis P | d ≤ clearance P x.val}).Finite := by
  have hzero : clearance P z = 0 := infDist_zero_of_mem hout
  have hcl : Tendsto (fun n => clearance P (s n).val) atTop (𝓝 (clearance P z)) :=
    ((continuous_infDist_pt Pᶜ).tendsto z).comp hlim
  rw [hzero] at hcl
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hcl.eventually_lt_const hd)
  apply ((finite_Iio N).image s).subset
  rintro _ ⟨⟨n,rfl⟩,hn⟩
  exact ⟨n,lt_of_not_ge (fun h => (hN n h).not_ge hn),rfl⟩
theorem finite_high_clearance_of_bishop_stops {P : Set Plane} (hp : JordanPolygon P)
    (s : ℕ → medialAxis P) {κ C : ℝ} (hκ : 0 < κ)
    (hstep : ∀ n, ContactChordStep P κ C (s n).val (s (n+1)).val)
    {z : Plane} (hlim : Tendsto (fun n => (s n).val) atTop (𝓝 z))
    {d : ℝ} (hd : 0 < d) :
    (range s ∩ {x : medialAxis P | d ≤ clearance P x.val}).Finite :=
  finite_high_clearance_of_branch_exit s (notMem_of_tendsto_contact_chord_steps hp hκ hstep hlim) hlim hd
theorem locallyFinite_centers_of_finite_branch_cover {P : Set Plane} (ho : IsOpen P)
    (hproper : P ≠ univ) {C : Set (medialAxis P)} {ι : Type*} [Finite ι]
    (B : ι → Set (medialAxis P)) (hcover : C ⊆ ⋃ i, B i)
    (hfin : ∀ i (d : ℝ), 0 < d → (B i ∩ {x : medialAxis P | d ≤ clearance P x.val}).Finite) :
    LocallyFinite (fun c : C => ({c.val} : Set (medialAxis P))) := by
  intro z
  let d := clearance P z.val / 2
  have hpos := clearance_pos ho hproper z.property.1
  have hd : 0 < d := half_pos hpos
  let V := {x : medialAxis P | d < clearance P x.val}
  have hV : V ∈ 𝓝 z := ((continuous_infDist_pt Pᶜ).comp continuous_subtype_val).continuousAt
    (Ioi_mem_nhds (show d < clearance P z.val from half_lt_self hpos))
  refine ⟨V,hV,?_⟩
  have H := finite_iUnion (fun i => hfin i d hd)
  apply (H.preimage (Subtype.val_injective.injOn (s := (Subtype.val : C → medialAxis P) ⁻¹' _))).subset
  rintro c ⟨w,hw,hwV⟩
  have he : w = c.val := hw
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover c.property)
  exact mem_iUnion.mpr ⟨i,hi,(show d < clearance P c.val.val from he ▸ hwV).le⟩
theorem JordanPolygon.locallyFinite_centers_of_stopping_branches {P : Set Plane}
    (hp : JordanPolygon P) (hproper : P ≠ univ) {C : Set (medialAxis P)}
    {ι : Type*} [Finite ι] (B : ι → Set (medialAxis P)) (hcover : C ⊆ ⋃ i, B i)
    {κ K : ℝ} (hκ : 0 < κ)
    (hbranch : ∀ i, (B i).Finite ∨ ∃ (s : ℕ → medialAxis P) (z : Plane),
      B i ⊆ range s ∧ Tendsto (fun n => (s n).val) atTop (𝓝 z) ∧
      ∀ n, ContactChordStep P κ K (s n).val (s (n+1)).val) :
    LocallyFinite (fun c : C => ({c.val} : Set (medialAxis P))) := by
  apply locallyFinite_centers_of_finite_branch_cover hp.1 hproper B hcover
  intro i d hd
  rcases hbranch i with hf | ⟨s,z,hB,hl,hs⟩
  · exact hf.subset inter_subset_left
  · exact (finite_high_clearance_of_bishop_stops hp s hκ hs hl hd).subset
      (inter_subset_inter_left _ hB)
theorem EmbeddedArcGraph.cover_by_root_walks {K : Set Plane} (E : EmbeddedArcGraph K)
    (hE : E.graph.IsTree) (r : E.Vertex) (w : ∀ v : E.Vertex, E.graph.Walk r v) :
    K ⊆ ⋃ v, E.walkImage (w v) := by
  intro z hz
  rw [E.cover] at hz
  rcases hz with hv | he
  · exact mem_iUnion.mpr ⟨⟨z,hv⟩,E.vertex_mem_walkImage (w ⟨z,hv⟩).end_mem_support⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp he
  have hside := tree_edge_root_side hE (E.adj_endpoints j) r
  by_cases h : (E.graph.deleteEdges {s(E.source j,E.target j)}).Reachable r (E.source j)
  · have hm := (w (E.target j)).mem_edges_of_not_reachable_deleteEdges (hside.mp h)
    exact mem_iUnion.mpr ⟨E.target j,Or.inr (mem_iUnion.mpr ⟨⟨j,hm⟩,hj⟩)⟩
  · have hm := (w (E.source j)).mem_edges_of_not_reachable_deleteEdges h
    exact mem_iUnion.mpr ⟨E.source j,Or.inr (mem_iUnion.mpr ⟨⟨j,hm⟩,hj⟩)⟩
theorem JordanPolygon.locallyFinite_centers_on_tree_paths {P : Set Plane}
    (hp : JordanPolygon P) (hproper : P ≠ univ) {C : Set (medialAxis P)}
    {E : EmbeddedArcGraph (closure (medialAxis P))} (hE : E.graph.IsTree)
    (r : E.Vertex) (w : ∀ v : E.Vertex, E.graph.Walk r v) {κ K : ℝ} (hκ : 0 < κ)
    (hbranch : ∀ v, let B := {x ∈ C | x.val ∈ E.walkImage (w v)}
      B.Finite ∨ ∃ (s : ℕ → medialAxis P) (z : Plane), B ⊆ range s ∧
        Tendsto (fun n => (s n).val) atTop (𝓝 z) ∧
        ∀ n, ContactChordStep P κ K (s n).val (s (n+1)).val) :
    LocallyFinite (fun c : C => ({c.val} : Set (medialAxis P))) := by
  apply hp.locallyFinite_centers_of_stopping_branches hproper
    (fun v => {x ∈ C | x.val ∈ E.walkImage (w v)}) _ hκ hbranch
  intro x hx
  obtain ⟨v,hv⟩ := mem_iUnion.mp (E.cover_by_root_walks hE r w (subset_closure x.property))
  exact mem_iUnion.mpr ⟨v,hx,hv⟩
end
end Mo510489
end

-- === MOD: Mo510489.BishopWalkParameter ===
section
namespace Mo510489
open Set Metric SimpleGraph Filter
open scoped Topology NNReal
open OMA.S_mo_510489 (Plane Curve interval)
noncomputable section
theorem HasQuadraticParam.comp_affine {f : ℝ → Plane} (h : HasQuadraticParam f) (s k : ℝ) :
    HasQuadraticParam (fun t => f (s + k*t)) := by
  obtain ⟨c,u,v,h⟩ := h
  refine ⟨c + s • u + s^2 • v,k • u + (2*s*k) • v,k^2 • v,fun t => ?_⟩
  change f (s+k*t) = _
  rw [h]
  simp only [smul_add,smul_smul,add_smul]
  rw [show (s+k*t)^2 = s^2 + t*(2*s*k) + t^2*k^2 by ring,add_smul,add_smul,
    mul_comm k t]
  abel
namespace EmbeddedArcGraph
variable {S : Set Plane} (E : EmbeddedArcGraph S)
public structure QuadraticStep (u v : E.Vertex) where
  edge : E.Edge
  endpoints : s(E.source edge,E.target edge) = s(u,v)
  curve : Curve
  quadratic : HasQuadraticParam curve
  continuous : Continuous curve
  injective : Function.Injective curve
  first : curve 0 = u.val
  last : curve 1 = v.val
  open_image : curve '' Ioo 0 1 = E.openArc edge
  closed_image : curve '' interval = E.closedArc edge
public def quadraticStepOfAdj (hQ : ∀ j, HasQuadraticParam (E.curve j)) {u v : E.Vertex}
    (h : E.graph.Adj u v) : E.QuadraticStep u v := Classical.choice (by
  obtain ⟨j,hj⟩ := h
  obtain ⟨f,hc,hi,h₀,h₁,ho,hcl,s,k,he⟩ := E.exists_affinely_oriented_curve j hj
  exact ⟨⟨j,Sym2.eq_iff.mpr hj,f,(funext he).symm ▸ (hQ j).comp_affine s k,hc,hi,h₀,h₁,ho,hcl⟩⟩)
variable {E}
variable (H : ∀ {u v : E.Vertex}, E.graph.Adj u v → E.QuadraticStep u v)
public def walkParameter : {u v : E.Vertex} → E.graph.Walk u v → Curve
  | u, _, .nil => fun _ => u.val
  | _, _, .cons h p => fun t => if t ≤ 1 then (H h).curve t else walkParameter p (t-1)
@[simp] theorem walkParameter_zero {u v : E.Vertex} (w : E.graph.Walk u v) :
    walkParameter H w 0 = u.val := by
  cases w with
  | nil => rfl
  | cons h p => simp [walkParameter,(H h).first]
private theorem walkParameter_cons_left {u v z : E.Vertex} (h : E.graph.Adj u v)
    (p : E.graph.Walk v z) {t : ℝ} (ht : t ≤ 1) :
    walkParameter H (p.cons h) t = (H h).curve t := if_pos ht
private theorem walkParameter_cons_right {u v z : E.Vertex} (h : E.graph.Adj u v)
    (p : E.graph.Walk v z) {t : ℝ} (ht : 1 ≤ t) :
    walkParameter H (p.cons h) t = walkParameter H p (t-1) := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp [walkParameter,(H h).last]
  · exact if_neg hlt.not_ge
@[simp] theorem walkParameter_end {u v : E.Vertex} (w : E.graph.Walk u v) :
    walkParameter H w w.length = v.val := by
  induction w with
  | nil => rfl
  | cons h p ih =>
    rw [Walk.length_cons,Nat.cast_add,Nat.cast_one,walkParameter_cons_right H h p (t := (p.length:ℝ)+1) (by linarith [Nat.cast_nonneg (α := ℝ) p.length]),
      add_sub_cancel_right,ih]
theorem walkParameter_append {u v z : E.Vertex} (p : E.graph.Walk u v) (w : E.graph.Walk v z)
    {t : ℝ} (ht : t ∈ Icc 0 (p.length : ℝ)) :
    walkParameter H (p.append w) t = walkParameter H p t := by
  induction p generalizing t with
  | nil =>
    have he : t = 0 := le_antisymm (by simpa using ht.2) ht.1
    subst t
    simp
  | cons h p ih =>
    rw [Walk.cons_append]
    by_cases h₁ : t ≤ 1
    · rw [walkParameter_cons_left H h _ h₁,walkParameter_cons_left H h _ h₁]
    · rw [walkParameter_cons_right H h _ (le_of_not_ge h₁),walkParameter_cons_right H h _ (le_of_not_ge h₁)]
      apply ih
      simp only [Walk.length_cons,Nat.cast_add,Nat.cast_one] at ht
      exact ⟨by linarith,by linarith [ht.2]⟩
theorem walkParameter_mem_walkImage {u v : E.Vertex} (p : E.graph.Walk u v) {t : ℝ}
    (ht : t ∈ Icc 0 (p.length : ℝ)) : walkParameter H p t ∈ E.walkImage p := by
  induction p generalizing t with
  | nil => exact E.vertex_mem_walkImage (by simp)
  | @cons u v z h p ih =>
    by_cases h₁ : t ≤ 1
    · rw [walkParameter_cons_left H h p h₁]
      have hj : s(E.source (H h).edge,E.target (H h).edge) ∈ (p.cons h).edges := by
        simp [(H h).endpoints]
      exact Or.inr (mem_iUnion.mpr ⟨⟨_,hj⟩,(H h).closed_image ▸
        (show (H h).curve t ∈ (H h).curve '' interval from mem_image_of_mem _ ⟨ht.1,h₁⟩)⟩)
    · rw [walkParameter_cons_right H h p (le_of_not_ge h₁)]
      simp only [Walk.length_cons,Nat.cast_add,Nat.cast_one] at ht
      rcases ih (show t-1 ∈ Icc 0 (p.length : ℝ) from ⟨by linarith,by linarith [ht.2]⟩) with
        ⟨w,hw,he⟩ | hs
      · exact he ▸ E.vertex_mem_walkImage (p := p.cons h) (List.mem_cons_of_mem _ hw)
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hs
        exact Or.inr (mem_iUnion.mpr ⟨⟨j.val,List.mem_cons_of_mem _ j.property⟩,hj⟩)
theorem walkParameter_lipschitz {u v : E.Vertex} (p : E.graph.Walk u v) :
    ∃ K : ℝ≥0, LipschitzOnWith K (walkParameter H p) (Icc 0 (p.length : ℝ)) := by
  induction p with
  | nil => exact ⟨0,(LipschitzWith.const _).lipschitzOnWith⟩
  | @cons u v z h p ih =>
    obtain ⟨K,hK⟩ := ih
    obtain ⟨J,hJ⟩ := (H h).quadratic.exists_lipschitzOnWith_Icc 0 1
    let L := max J K
    have hleft := hJ.weaken (show J ≤ L from le_max_left _ _)
    have hright := hK.weaken (show K ≤ L from le_max_right _ _)
    let W := walkParameter H (p.cons h)
    have before {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
        dist (W s) (W t) ≤ L * dist s t := by
      dsimp only [W]
      rw [walkParameter_cons_left H h p hs.2,walkParameter_cons_left H h p ht.2]
      exact hleft.dist_le_mul _ hs _ ht
    have after {s t : ℝ} (hs : s ∈ Icc 1 ((p.length:ℝ)+1)) (ht : t ∈ Icc 1 ((p.length:ℝ)+1)) :
        dist (W s) (W t) ≤ L * dist s t := by
      dsimp only [W]
      rw [walkParameter_cons_right H h p hs.1,walkParameter_cons_right H h p ht.1]
      have H' := hright.dist_le_mul (s-1) ⟨by linarith [hs.1],by linarith [hs.2]⟩
        (t-1) ⟨by linarith [ht.1],by linarith [ht.2]⟩
      simpa only [dist_sub_right] using H'
    have ordered {s t : ℝ} (hs : s ∈ Icc 0 ((p.length:ℝ)+1)) (ht : t ∈ Icc 0 ((p.length:ℝ)+1))
        (hst : s ≤ t) : dist (W s) (W t) ≤ L * dist s t := by
      by_cases ht' : t ≤ 1
      · exact before ⟨hs.1,hst.trans ht'⟩ ⟨ht.1,ht'⟩
      by_cases hs' : 1 ≤ s
      · exact after ⟨hs',hs.2⟩ ⟨hs'.trans hst,ht.2⟩
      have hl := before (s := s) (t := 1) ⟨hs.1,le_of_not_ge hs'⟩ ⟨zero_le_one,le_rfl⟩
      have hr := after (s := 1) (t := t) ⟨le_rfl,by linarith [Nat.cast_nonneg (α := ℝ) p.length]⟩ ⟨le_of_not_ge ht',ht.2⟩
      calc
        _ ≤ dist (W s) (W 1) + dist (W 1) (W t) := dist_triangle ..
        _ ≤ L * dist s 1 + L * Dist.dist 1 t := add_le_add hl hr
        _ = _ := by rw [← mul_add,Real.dist_eq,Real.dist_eq,Real.dist_eq,
                      abs_of_nonpos (by linarith : s-1 ≤ 0),abs_of_nonpos (by linarith : 1-t ≤ 0),
                      abs_of_nonpos (sub_nonpos.mpr hst)]; ring
    refine ⟨L,LipschitzOnWith.of_dist_le_mul (fun s hs t ht => ?_)⟩
    simp only [Walk.length_cons,Nat.cast_add,Nat.cast_one] at hs ht
    rcases le_total s t with hst | hts
    · exact ordered hs ht hst
    · change dist (W s) (W t) ≤ L * dist s t
      rw [dist_comm (W s),dist_comm s t]
      exact ordered ht hs hts
theorem walkParameter_piece {u v : E.Vertex} (p : E.graph.Walk u v) (i : ℕ) (hi : i < p.length) :
    ∃ f : Curve, HasQuadraticParam f ∧ Function.Injective f ∧ Continuous f ∧
      EqOn (walkParameter H p) f (Icc (i:ℝ) ((i:ℝ)+1)) := by
  induction p generalizing i with
  | nil => simp at hi
  | cons h p ih =>
    cases i with
    | zero =>
      exact ⟨(H h).curve,(H h).quadratic,(H h).injective,(H h).continuous,
        fun _ ht => walkParameter_cons_left H h p (by simpa using ht.2)⟩
    | succ i =>
      obtain ⟨f,hf,hinj,hc,he⟩ := ih i (by simpa using hi)
      let g (t : ℝ) := f (-1 + 1*t)
      refine ⟨g,hf.comp_affine (-1) 1,hinj.comp (fun _ _ he => by linarith),?_,?_⟩
      · exact hc.comp (show Continuous (fun t : ℝ => -1 + 1*t) by fun_prop)
      · intro t ht
        simp only [Nat.cast_succ] at ht
        rw [walkParameter_cons_right H h p (by linarith [ht.1])]
        have := he (show t-1 ∈ Icc (i:ℝ) ((i:ℝ)+1) from ⟨by linarith [ht.1],by linarith [ht.2]⟩)
        simpa [g,sub_eq_add_neg,add_comm] using this
theorem walkParameter_injective {u v : E.Vertex} {p : E.graph.Walk u v} (hp : p.IsPath) :
    InjOn (walkParameter H p) (Icc 0 (p.length : ℝ)) := by
  induction p with
  | nil =>
    intro s hs t ht _
    exact (le_antisymm (by simpa using hs.2) hs.1).trans (le_antisymm (by simpa using ht.2) ht.1).symm
  | @cons u v z h p ih =>
    obtain ⟨hp',hu⟩ := (Walk.cons_isPath_iff h p).mp hp
    have htail := ih hp'
    have avoid {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) : (H h).curve s ∉ E.walkImage p := by
      rcases eq_or_lt_of_le hs.1 with rfl | hs₀
      · rw [(H h).first]
        exact vertex_notMem_walkImage_of_notMem_support hu
      have hopen := (H h).open_image ▸
        (show (H h).curve s ∈ (H h).curve '' Ioo 0 1 from mem_image_of_mem _ ⟨hs₀,hs.2⟩)
      rintro (⟨w,_,hw⟩ | ha)
      · exact disjoint_left.mp (E.interior_disjoint_vertices _) hopen (hw ▸ w.property)
      obtain ⟨j,hj⟩ := mem_iUnion.mp ha
      apply disjoint_left.mp (E.openArc_disjoint_closedArc (i := (H h).edge) (j := j.val) ?_) hopen hj
      intro he
      have hed := j.property
      rw [← he,(H h).endpoints] at hed
      exact hu (p.fst_mem_support_of_mem_edges hed)
    have ordered (s t : ℝ) (hs : s ∈ Icc 0 ((p.length:ℝ)+1)) (ht : t ∈ Icc 0 ((p.length:ℝ)+1))
        (hst : s ≤ t) (he : walkParameter H (p.cons h) s = walkParameter H (p.cons h) t) : s = t := by
      by_cases ht' : t ≤ 1
      · rw [walkParameter_cons_left H h p ht',walkParameter_cons_left H h p (hst.trans ht')] at he
        exact (H h).injective he
      have htt := le_of_not_ge ht'
      have htI : t-1 ∈ Icc 0 (p.length : ℝ) := ⟨by linarith,by linarith [ht.2]⟩
      rw [walkParameter_cons_right H h p htt] at he
      by_cases hs' : 1 ≤ s
      · rw [walkParameter_cons_right H h p hs'] at he
        have heq := htail (show s-1 ∈ Icc 0 (p.length:ℝ) from ⟨by linarith,by linarith [hs.2]⟩) htI he
        linarith
      · rw [walkParameter_cons_left H h p (le_of_not_ge hs')] at he
        exact False.elim (avoid ⟨hs.1,lt_of_not_ge hs'⟩ (he ▸ walkParameter_mem_walkImage H p htI))
    intro s hs t ht he
    simp only [Walk.length_cons,Nat.cast_add,Nat.cast_one] at hs ht
    rcases le_total s t with hst | hts
    · exact ordered s t hs ht hst he
    · exact (ordered t s ht hs hts he.symm).symm
end EmbeddedArcGraph
end
end Mo510489
end

-- === MOD: Mo510489.BishopFirstStopFinite ===
section
namespace Mo510489
open Set Metric SimpleGraph
open scoped Topology
open OMA.S_mo_510489 (Plane)
noncomputable section
namespace EmbeddedArcGraph
variable {K : Set Plane} (E : EmbeddedArcGraph K)
private def sideWithout (j : E.Edge) (B : Set E.Vertex) : Set Plane :=
  Subtype.val '' B ∪ ⋃ k : {k : E.Edge // k ≠ j ∧ E.source k ∈ B}, E.closedArc k.val
private theorem closed_sideWithout (j : E.Edge) (B : Set E.Vertex) : IsClosed (E.sideWithout j B) := by
  have := E.finite_edge
  exact ((toFinite B).image Subtype.val).isClosed.union
    (isClosed_iUnion_of_finite fun k => (isCompact_Icc.image (E.continuous_curve k.val)).isClosed)
private theorem vertex_mem_sideWithout (j : E.Edge) (B : Set E.Vertex)
    (hB : ∀ k ≠ j, E.source k ∈ B ↔ E.target k ∈ B) (v : E.Vertex) :
    v.val ∈ E.sideWithout j B ↔ v ∈ B := by
  constructor
  · rintro (⟨w, hw, he⟩ | h)
    · exact Subtype.ext he ▸ hw
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    rcases (E.mem_closedArc_iff k.val v.val).mp hk with he | he | he
    · exact (Subtype.ext he : v = E.source k.val).symm ▸ k.property.2
    · exact (Subtype.ext he : v = E.target k.val).symm ▸ (hB k.val k.property.1).mp k.property.2
    · exact (disjoint_left.mp (E.interior_disjoint_vertices k.val) he v.property).elim
  · intro hv
    exact Or.inl ⟨v,hv,rfl⟩
private theorem disjoint_sideWithout (j : E.Edge) (B : Set E.Vertex)
    (hB : ∀ k ≠ j, E.source k ∈ B ↔ E.target k ∈ B) :
    Disjoint (E.sideWithout j B) (E.sideWithout j Bᶜ) := by
  have hc (k) (hk : k ≠ j) : E.source k ∈ Bᶜ ↔ E.target k ∈ Bᶜ := not_congr (hB k hk)
  apply Set.disjoint_left.mpr
  intro z hL hR
  by_cases hz : z ∈ E.vertices
  · let v : E.Vertex := ⟨z,hz⟩
    exact (E.vertex_mem_sideWithout j Bᶜ hc v).mp hR ((E.vertex_mem_sideWithout j B hB v).mp hL)
  have arc (D : Set E.Vertex) (h : z ∈ E.sideWithout j D) :
      ∃ k : {k : E.Edge // k ≠ j ∧ E.source k ∈ D}, z ∈ E.openArc k.val := by
    rcases h with ⟨v, _, rfl⟩ | h
    · exact (hz v.property).elim
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    rcases (E.mem_closedArc_iff k.val z).mp hk with he | he | he
    · exact (hz (he.symm ▸ E.left_mem k.val)).elim
    · exact (hz (he.symm ▸ E.right_mem k.val)).elim
    · exact ⟨k,he⟩
  obtain ⟨k,hk⟩ := arc B hL
  obtain ⟨l,hl⟩ := arc Bᶜ hR
  have hne : k.val ≠ l.val := fun h => l.property.2 (h ▸ k.property.2)
  exact disjoint_left.mp (E.interior_pairwise_disjoint hne) hk hl
private theorem openArc_disjoint_sideWithout (j : E.Edge) (B : Set E.Vertex) :
    Disjoint (E.openArc j) (E.sideWithout j B) := by
  apply Set.disjoint_left.mpr
  rintro z hz (⟨v,_,rfl⟩ | h)
  · exact disjoint_left.mp (E.interior_disjoint_vertices j) hz v.property
  obtain ⟨k,hk⟩ := mem_iUnion.mp h
  exact disjoint_left.mp (E.openArc_disjoint_closedArc k.property.1.symm) hz hk
theorem exists_closed_sides_at_edge_point (htree : E.graph.IsTree)
    (hno : ∀ C ⊆ K, IsEmpty ((sphere (0 : Plane) 1) ≃ₜ C)) (j : E.Edge) {s : ℝ}
    (hs : s ∈ Icc (E.left j) (E.right j)) :
    let H := E.graph.deleteEdges {s(E.source j, E.target j)}
    ∃ L R : Set Plane, IsClosed L ∧ IsClosed R ∧ K ⊆ L ∪ R ∧ L ∩ R ⊆ {E.curve j s} ∧
      (∀ v : E.Vertex, (H.Reachable (E.source j) v → v.val ∈ L) ∧
        (¬ H.Reachable (E.source j) v → v.val ∈ R)) ∧
      E.curve j '' Icc (E.left j) s ⊆ L ∧ E.curve j '' Icc s (E.right j) ⊆ R := by
  classical
  intro H
  let B : Set E.Vertex := {v | H.Reachable (E.source j) v}
  have hB (k : E.Edge) (hk : k ≠ j) : E.source k ∈ B ↔ E.target k ∈ B := by
    have hn : s(E.source k,E.target k) ≠ s(E.source j,E.target j) :=
      fun h => hk (E.edge_eq_of_same_endpoints hno (Sym2.eq_iff.mp h))
    have ha : H.Adj (E.source k) (E.target k) := deleteEdges_adj.mpr ⟨E.adj_endpoints k, hn⟩
    exact ⟨fun h => h.trans ha.reachable, fun h => h.trans ha.symm.reachable⟩
  have hsrc : E.source j ∈ B := Reachable.refl _
  have htgt : E.target j ∉ B := isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp htree.isAcyclic)
    (E.adj_endpoints j))
  let L := E.sideWithout j B ∪ E.curve j '' Icc (E.left j) s
  let R := E.sideWithout j Bᶜ ∪ E.curve j '' Icc s (E.right j)
  refine ⟨L, R, (E.closed_sideWithout j B).union ((isCompact_Icc.image (E.continuous_curve j)).isClosed),
    (E.closed_sideWithout j Bᶜ).union ((isCompact_Icc.image (E.continuous_curve j)).isClosed), ?_, ?_,
    fun v => ⟨fun h => Or.inl (Or.inl ⟨v,h,rfl⟩), fun h => Or.inl (Or.inl ⟨v,h,rfl⟩)⟩,
    subset_union_right, subset_union_right⟩
  · intro z hz
    rw [E.cover] at hz
    rcases hz with hv | he
    · let v : E.Vertex := ⟨z,hv⟩
      by_cases h : v ∈ B
      · exact Or.inl (Or.inl (Or.inl ⟨v,h,rfl⟩))
      · exact Or.inr (Or.inl (Or.inl ⟨v,h,rfl⟩))
    obtain ⟨k,hk⟩ := mem_iUnion.mp he
    by_cases heq : k = j
    · subst k
      obtain ⟨t,ht,rfl⟩ := hk
      rcases le_total t s with h | h
      · exact Or.inl (Or.inr ⟨t,⟨ht.1,h⟩,rfl⟩)
      · exact Or.inr (Or.inr ⟨t,⟨h,ht.2⟩,rfl⟩)
    by_cases h : E.source k ∈ B
    · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨k,heq,h⟩,hk⟩)))
    · exact Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨k,heq,h⟩,hk⟩)))
  · rintro z ⟨hL, hR⟩
    by_cases hz : z = E.curve j s
    · exact hz
    rcases hL with hl | ⟨t,ht,rfl⟩
    · rcases hR with hr | ⟨t,ht,rfl⟩
      · exact (disjoint_left.mp (E.disjoint_sideWithout j B hB) hl hr).elim
      rcases lt_or_eq_of_le ht.2 with h | rfl
      · exact (disjoint_left.mp (E.openArc_disjoint_sideWithout j B)
          ⟨t,⟨hs.1.trans_lt (lt_of_le_of_ne ht.1 (fun he => hz (congrArg _ he.symm))),h⟩,rfl⟩ hl).elim
      · exact (htgt ((E.vertex_mem_sideWithout j B hB (E.target j)).mp hl)).elim
    · rcases hR with hr | ⟨u,hu,he⟩
      · rcases eq_or_lt_of_le ht.1 with h | h
        · subst t
          exact (((E.vertex_mem_sideWithout j Bᶜ (fun k hk => not_congr (hB k hk)) (E.source j)).mp hr) hsrc).elim
        · exact (disjoint_left.mp (E.openArc_disjoint_sideWithout j Bᶜ)
            ⟨t,⟨h,(lt_of_le_of_ne ht.2 (fun he => hz (congrArg _ he))).trans_le hs.2⟩,rfl⟩ hr).elim
      · have hut := E.injective_curve j he
        exact congrArg (E.curve j) (ht.2.antisymm (hut ▸ hu.1))
private theorem notMem_component_across_sides {A L R : Set Plane} {r z c : Plane}
    (hL : IsClosed L) (hR : IsClosed R) (hc : A ⊆ L ∪ R) (hover : L ∩ R ⊆ {c})
    (hr : r ∈ A \ {c}) (hrL : r ∈ L) (hzR : z ∈ R) :
    z ∉ connectedComponentIn (A \ {c}) r := by
  intro hz
  let T := connectedComponentIn (A \ {c}) r
  have hT : T ⊆ A \ {c} := connectedComponentIn_subset _ _
  have hconn : IsPreconnected T := isPreconnected_connectedComponentIn
  have hsplit := isPreconnected_closed_iff.mp hconn
    L R hL hR (fun w hw => hc (hT hw).1) ⟨r,mem_connectedComponentIn hr,hrL⟩ ⟨z,hz,hzR⟩
  obtain ⟨w, hw, hi⟩ := hsplit
  exact (hT hw).2 (hover hi)
theorem oriented_edge_point_separates {A : Set Plane} (hA : A ⊆ K)
    (htree : E.graph.IsTree) (hno : ∀ C ⊆ K, IsEmpty ((sphere (0 : Plane) 1) ≃ₜ C))
    (r : E.Vertex) (hr : r.val ∈ A) (j : E.Edge) {s t : ℝ}
    (hs : s ∈ Ioo (E.left j) (E.right j)) (ht : t ∈ Ioo (E.left j) (E.right j)) (hst : s < t) :
    let H := E.graph.deleteEdges {s(E.source j,E.target j)}
    (H.Reachable (E.source j) r → E.curve j t ∉ connectedComponentIn (A \ {E.curve j s}) r.val) ∧
    (¬ H.Reachable (E.source j) r → E.curve j s ∉ connectedComponentIn (A \ {E.curve j t}) r.val) := by
  have hne {u : ℝ} (hu : u ∈ Ioo (E.left j) (E.right j)) : r.val ≠ E.curve j u := by
    intro h
    exact disjoint_left.mp (E.interior_disjoint_vertices j) ⟨u,hu,h.symm⟩ r.property
  constructor
  · intro h
    obtain ⟨L,R,hL,hR,hcov,hover,hroots,_,hupper⟩ := E.exists_closed_sides_at_edge_point htree hno j (mem_Icc_of_Ioo hs)
    exact notMem_component_across_sides hL hR (hA.trans hcov) hover ⟨hr,hne hs⟩ ((hroots r).1 h)
      (hupper ⟨t,⟨hst.le,ht.2.le⟩,rfl⟩)
  · intro h
    obtain ⟨L,R,hL,hR,hcov,hover,hroots,hlower,_⟩ := E.exists_closed_sides_at_edge_point htree hno j (mem_Icc_of_Ioo ht)
    exact notMem_component_across_sides hR hL (hA.trans (union_comm L R ▸ hcov))
      (inter_comm L R ▸ hover) ⟨hr,hne ht⟩ ((hroots r).2 h) (hlower ⟨s,⟨hs.1.le,hst.le⟩,rfl⟩)
theorem traversed_edge_separates {A : Set Plane} (hA : A ⊆ K)
    (htree : E.graph.IsTree) (hno : ∀ C ⊆ K, IsEmpty ((sphere (0 : Plane) 1) ≃ₜ C))
    {r z : E.Vertex} (hr : r.val ∈ A) {p : E.graph.Walk r z} (hp : p.IsPath)
    (j : E.Edge) (hj : s(E.source j,E.target j) ∈ p.edges) {w : Plane}
    (hw : w ∈ E.closedArc j) (hne : r.val ≠ w) :
    z.val ∉ connectedComponentIn (A \ {w}) r.val := by
  classical
  obtain ⟨t,ht,rfl⟩ := hw
  let H := E.graph.deleteEdges {s(E.source j,E.target j)}
  have hnot : ¬ H.Reachable r z := by
    intro hh
    obtain ⟨d,hd⟩ := hh.exists_isPath
    have hle : H ≤ E.graph := E.graph.deleteEdges_le _
    have heq : p = d.mapLe hle := congrArg Subtype.val
      ((htree.isAcyclic.subsingleton_path r z).elim (⟨p,hp⟩ : E.graph.Path r z) ⟨d.mapLe hle,hd.mapLe hle⟩)
    rw [heq, Walk.edges_mapLe_eq_edges] at hj
    exact (deleteEdges_adj.mp (d.adj_of_mem_edges hj)).2 rfl
  obtain ⟨L,R,hL,hR,hcov,hover,hroots,_,_⟩ := E.exists_closed_sides_at_edge_point htree hno j ht
  by_cases hb : H.Reachable (E.source j) r
  · have hnz : ¬ H.Reachable (E.source j) z := fun h => hnot (hb.symm.trans h)
    exact notMem_component_across_sides hL hR (hA.trans hcov) hover ⟨hr,hne⟩
      ((hroots r).1 hb) ((hroots z).2 hnz)
  · have htgt (v : E.Vertex) (hn : ¬ H.Reachable (E.source j) v) : H.Reachable v (E.target j) := by
      by_contra h
      exact hn (((tree_edge_root_side htree (E.adj_endpoints j) v).mpr h).symm)
    have hzB : H.Reachable (E.source j) z := by
      by_contra h
      exact hnot ((htgt r hb).trans (htgt z h).symm)
    exact notMem_component_across_sides hR hL (hA.trans (union_comm L R ▸ hcov))
      (inter_comm L R ▸ hover) ⟨hr,hne⟩ ((hroots r).2 hb) ((hroots z).1 hzB)
theorem walkImage_point_separates {A : Set Plane} (hA : A ⊆ K)
    (htree : E.graph.IsTree) (hno : ∀ C ⊆ K, IsEmpty ((sphere (0 : Plane) 1) ≃ₜ C))
    {r z : E.Vertex} (hr : r.val ∈ A) {p : E.graph.Walk r z} (hp : p.IsPath)
    {w : Plane} (hw : w ∈ E.walkImage p) (hne : r.val ≠ w) :
    z.val ∉ connectedComponentIn (A \ {w}) r.val := by
  rcases hw with ⟨v,hv,rfl⟩ | hw
  · rcases Walk.mem_support_iff_exists_mem_edges.mp hv with h | ⟨e,he,hv⟩
    · exact fun hz => (connectedComponentIn_subset _ _ hz).2 (congrArg Subtype.val h.symm)
    obtain ⟨u,rfl⟩ := Sym2.mem_iff_exists.mp hv
    obtain ⟨j,hor⟩ := p.adj_of_mem_edges he
    have heq : s(E.source j,E.target j) = s(v,u) := Sym2.eq_iff.mpr hor
    have hvj : v.val ∈ E.closedArc j := (E.mem_closedArc_iff j v.val).mpr
      (hor.elim (fun h => Or.inl (congrArg Subtype.val h.1.symm))
        (fun h => Or.inr (Or.inl (congrArg Subtype.val h.2.symm))))
    exact E.traversed_edge_separates hA htree hno hr hp j (heq.symm ▸ he) hvj hne
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hw
    exact E.traversed_edge_separates hA htree hno hr hp j.val j.property hj hne
theorem walkParameter_earlier_separates_later {A : Set Plane} (hA : A ⊆ K)
    (htree : E.graph.IsTree) (hno : ∀ C ⊆ K, IsEmpty ((sphere (0 : Plane) 1) ≃ₜ C))
    (H : ∀ {u v : E.Vertex}, E.graph.Adj u v → E.QuadraticStep u v)
    {r z : E.Vertex} {p : E.graph.Walk r z} (hp : p.IsPath) {s t : ℝ}
    (hs : 0 < s) (hst : s < t) (ht : t ≤ (p.length : ℝ)) :
    walkParameter H p t ∉ connectedComponentIn (A \ {walkParameter H p s}) r.val := by
  let g := walkParameter H p
  let S := K \ {g s}
  have hinj := walkParameter_injective H hp
  have h0 : (0 : ℝ) ∈ Icc 0 (p.length : ℝ) := ⟨le_rfl, by positivity⟩
  have hsp : s ∈ Icc 0 (p.length : ℝ) := ⟨hs.le,hst.le.trans ht⟩
  have hn : r.val ≠ g s := by
    intro h
    exact hs.ne (hinj h0 hsp ((walkParameter_zero H p).trans h))
  have hsep := E.walkImage_point_separates (A := K) (Subset.rfl) htree hno
    (E.vertices_subset r.property) hp (walkParameter_mem_walkImage H p hsp) hn
  have hW : E.walkImage p ⊆ K := by
    rintro _ (⟨v,_,rfl⟩ | h)
    · exact E.vertices_subset v.property
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact E.closedArc_subset i.val hi
  have hsub : Icc t (p.length : ℝ) ⊆ Icc 0 (p.length : ℝ) :=
    Icc_subset_Icc_left (hs.le.trans hst.le)
  obtain ⟨_,hLip⟩ := walkParameter_lipschitz H p
  have hconn : IsPreconnected (g '' Icc t (p.length : ℝ)) :=
    isPreconnected_Icc.image g (hLip.continuousOn.mono hsub)
  have htail : g '' Icc t (p.length : ℝ) ⊆ S := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨hW (walkParameter_mem_walkImage H p (hsub hu)),
      fun he => (hst.trans_le hu.1).ne' (hinj (hsub hu) hsp he)⟩
  intro h
  have hmem : g t ∈ connectedComponentIn S r.val :=
    connectedComponentIn_mono r.val (sdiff_subset_sdiff_left hA) h
  apply hsep
  rw [connectedComponentIn_eq hmem]
  exact hconn.subset_connectedComponentIn ⟨t,⟨le_rfl,ht⟩,rfl⟩ htail
    ⟨p.length,⟨ht,le_rfl⟩,walkParameter_end H p⟩
end EmbeddedArcGraph
theorem JordanPolygon.firstAngleOnTrace_iff_mem_centers {P : Set Plane} (hp : JordanPolygon P)
    {E : EmbeddedArcGraph (closure (medialAxis P))} (htree : E.graph.IsTree)
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    (hleaf : ∀ v : E.Vertex, v.val ∉ P → ∃! w : E.Vertex, E.graph.Adj v w)
    {r z : E.Vertex} (hr : r.val ∈ medialAxis P) (hz : z.val ∈ medialAxis P \ {r.val})
    (hproper : P ≠ univ) (q : ℂ) (κ : ℝ) {p : E.graph.Walk r z} (hpath : p.IsPath) :
    FirstAngleOnMedialTrace hp hr hproper q κ (E.walkImage p) ⟨z.val,hz⟩ ↔
      (⟨z.val,hz⟩ : ↥(medialAxis P \ {r.val})) ∈ medialFirstAngleCenters hp hr hproper q κ r.val := by
  constructor
  · intro h
    exact h.mem_centers (E.vertex_mem_walkImage p.start_mem_support)
      (E.isPathConnected_walkImage p).isConnected.isPreconnected
      (medialAxisTree_path_image_subset hmed hleaf hr.1 hz.1.1 hpath)
  · intro h
    exact ⟨E.vertex_mem_walkImage p.end_mem_support, h.1, fun w hw hne =>
      h.2 w hne (E.walkImage_point_separates subset_closure htree
        (fun _ h => hp.no_sphereHomeomorph_subset_closure_medialAxis h) hr hpath hw
        (Ne.symm w.property.2))⟩
theorem JordanPolygon.mem_firstAngleCenters_iff_exists_rooted_trace {P : Set Plane}
    (hp : JordanPolygon P) {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (q : ℂ) (κ : ℝ) (z : ↥(medialAxis P \ {x})) :
    z ∈ medialFirstAngleCenters hp hx hproper q κ x ↔
      ∃ H : Set Plane, x ∈ H ∧ H ⊆ medialAxis P ∧ IsPathConnected H ∧
        FirstAngleOnMedialTrace hp hx hproper q κ H z := by
  classical
  constructor
  · intro hc
    obtain ⟨E,htree,hmed,hverts,hleaf⟩ := hp.exists_medialAxis_tree {x,z.val}
    let r : E.Vertex := ⟨x,hverts _ (by simp) hx⟩
    let v : E.Vertex := ⟨z.val,hverts _ (by simp) z.property.1⟩
    obtain ⟨p,hp'⟩ := htree.connected.exists_isPath r v
    refine ⟨E.walkImage p, E.vertex_mem_walkImage p.start_mem_support,
      medialAxisTree_path_image_subset hmed hleaf hx.1 z.property.1.1 hp',
      E.isPathConnected_walkImage p, ?_⟩
    exact (hp.firstAngleOnTrace_iff_mem_centers htree hmed hleaf hx z.property hproper q κ hp').mpr hc
  · rintro ⟨H,hr,hsub,hconn,hfirst⟩
    exact hfirst.mem_centers hr hconn.isConnected.isPreconnected hsub
theorem JordanPolygon.subsingleton_firstAngleCenters_on_openArc {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (q : ℂ) (κ : ℝ)
    (E : EmbeddedArcGraph (closure (medialAxis P))) (htree : E.graph.IsTree)
    (r : E.Vertex) (hr : r.val ∈ medialAxis P) (j : E.Edge) :
    let C := medialFirstAngleCenters hp hx hproper q κ r.val
    ((Subtype.val '' C) ∩ E.openArc j).Subsingleton := by
  intro C
  have H {u v : ↥(medialAxis P \ {x})} (hu : u ∈ C) (hv : v ∈ C)
      {s t : ℝ} (hs : s ∈ Ioo (E.left j) (E.right j)) (ht : t ∈ Ioo (E.left j) (E.right j))
      (he : E.curve j s = u.val) (he' : E.curve j t = v.val) (hst : s < t) : False := by
    have hne : u ≠ v := fun huv => hst.ne
      (E.injective_curve j (he.trans ((congrArg Subtype.val huv).trans he'.symm)))
    obtain ⟨hvu,huv⟩ := distinct_firstAngleCenters_on_base_side hu hv hne
    obtain ⟨hL,hR⟩ := E.oriented_edge_point_separates subset_closure htree
      (fun _ h => hp.no_sphereHomeomorph_subset_closure_medialAxis h) r hr j hs ht hst
    rw [he,he'] at hL hR
    by_cases h : (E.graph.deleteEdges {s(E.source j,E.target j)}).Reachable (E.source j) r
    · exact hL h huv
    · exact hR h hvu
  rintro _ ⟨⟨u,hu,rfl⟩,⟨s,hs,he⟩⟩ _ ⟨⟨v,hv,rfl⟩,⟨t,ht,he'⟩⟩
  rcases lt_trichotomy s t with h | h | h
  · exact (H hu hv hs ht he he' h).elim
  · exact he.symm.trans ((congrArg (E.curve j) h).trans he')
  · exact (H hv hu ht hs he' he h).elim
theorem JordanPolygon.finite_medialFirstAngleCenters {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (q : ℂ) (κ : ℝ)
    {start : Plane} (hs : start ∈ medialAxis P) :
    (medialFirstAngleCenters hp hx hproper q κ start).Finite := by
  classical
  obtain ⟨E, htree, hmed, hselected, _⟩ := hp.exists_medialAxis_tree {start}
  let r : E.Vertex := ⟨start,hselected start (by simp) hs⟩
  let C := medialFirstAngleCenters hp hx hproper q κ start
  let A := (Subtype.val : ↥(medialAxis P \ {x}) → Plane) '' C
  have := E.finite_edge
  have hfin : (⋃ j, A ∩ E.openArc j).Finite := finite_iUnion fun j =>
    (hp.subsingleton_firstAngleCenters_on_openArc hx hproper q κ E htree r hs j).finite
  have hA : A.Finite := (E.vertices.finite_toSet.union hfin).subset (by
    rintro z hz
    obtain ⟨w,hw,he⟩ := hz
    have hzm : z ∈ medialAxis P := he ▸ w.property.1
    rw [hmed] at hzm
    rcases hzm with h | h
    · exact Or.inl h.1
    · obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact Or.inr (mem_iUnion.mpr ⟨j,⟨⟨w,hw,he⟩,hj⟩⟩))
  exact hA.of_finite_image Subtype.val_injective.injOn
end
end Mo510489
end

-- === MOD: Mo510489.BishopRootedWalkStop ===
section
namespace Mo510489
open Set Metric Filter SimpleGraph
open scoped NNReal Topology
open OMA.S_mo_510489 (Plane Curve)
noncomputable section
private theorem earlier_in_root_component {A : Set Plane} {g : Curve} {N : ℝ}
    (hc : ContinuousOn g (Icc 0 N)) (hi : InjOn g (Icc 0 N)) (hm : MapsTo g (Icc 0 N) A)
    {t s : ℝ} (ht : t ∈ Ioc 0 N) (hs : s ∈ Ico 0 t) :
    g s ∈ connectedComponentIn (A \ {g t}) (g 0) := by
  have hsub : Ico 0 t ⊆ Icc 0 N := fun z hz => ⟨hz.1,hz.2.le.trans ht.2⟩
  apply (isPreconnected_Ico.image g (hc.mono hsub)).subset_connectedComponentIn
    (mem_image_of_mem g (show (0:ℝ) ∈ Ico 0 t from ⟨le_rfl,ht.1⟩)) _ (mem_image_of_mem g hs)
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨hm (hsub hz),fun he => hz.2.ne (hi (hsub hz) ⟨ht.1.le,ht.2⟩ he)⟩
theorem JordanPolygon.exists_rooted_first_stop_rule {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (y : ↥(medialAxis P \ {x})) :
    let B := connectedComponentIn (medialAxis P \ {x}) y.val
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∃ a ∈ medialContacts P x, ∃ b ∈ medialContacts P x, a ≠ b ∧
      ∃ q ∈ sphere x (clearance P x) ∩ P,
      (∀ z : ↥(medialAxis P \ {x}), z.val ∈ B → q ∉ closedBall z.val (clearance P z.val) ∧
        rootFarArcSineMax hp hx hproper (e q) z * dist a b ≤ 96 * dist x z.val) ∧
      ∀ (n : ℕ) (g : Curve) (K : ℝ≥0), 0 < n → g 0 = x → g n ∈ B →
        MapsTo g (Icc 0 (n:ℝ)) (medialAxis P) → LipschitzOnWith K g (Icc 0 (n:ℝ)) →
        InjOn g (Icc 0 (n:ℝ)) →
        (∀ i < n, ∃ f : Curve, HasQuadraticParam f ∧ Function.Injective f ∧ Continuous f ∧
          EqOn g f (Icc (i:ℝ) ((i:ℝ)+1))) →
        ∀ κ α : ℝ, 0 < κ → 0 < α → α < Real.pi / 2 →
        let M := parametrizedRootFarArcSineMax hp hx hproper (e q) g
        (∀ s ∈ Icc 0 (n:ℝ), M s < κ) ∨
          ∃ t ∈ Ioc 0 (n:ℝ), M t = κ ∧ (∀ s ∈ Ico 0 t, M s < κ) ∧
            κ * dist a b ≤ 96 * dist x (g t) ∧
            ∃ z : ↥(medialAxis P \ {x}), z.val = g t ∧
              HasNonrootStopCuts hp z.property.1
                (show x ∈ medialAxis P \ {z.val} from ⟨hx,Ne.symm z.property.2⟩) hproper α := by
  intro B e
  obtain ⟨a,ha,b,hb,hab,q,hq,hbound,H⟩ := hp.exists_first_hit_or_below_on_branch hx hproper y
  refine ⟨a,ha,b,hb,hab,q,hq,hbound,?_⟩
  intro n g K hn hg₀ hgN hm hK hi hpieces κ α hκ hα hαπ M
  have hN : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0:ℝ) ∈ Icc 0 (n:ℝ) := ⟨le_rfl,by positivity⟩
  have hsub : Ioc 0 (n:ℝ) ⊆ Icc 0 n := Ioc_subset_Icc_self
  have hpun {s : ℝ} (hs : s ∈ Ioc 0 (n:ℝ)) : g s ∈ medialAxis P \ {x} := by
    refine ⟨hm (hsub hs),fun he => hs.1.ne' (hi (hsub hs) h0 (he.trans hg₀.symm))⟩
  have hBN {s : ℝ} (hs : s ∈ Ioc 0 (n:ℝ)) : g s ∈ B := by
    rw [show B = connectedComponentIn (medialAxis P \ {x}) (g n) from connectedComponentIn_eq hgN]
    apply (isPreconnected_Ioc.image g (hK.continuousOn.mono hsub)).subset_connectedComponentIn
      (mem_image_of_mem g (show (n:ℝ) ∈ Ioc 0 (n:ℝ) from ⟨by positivity,le_rfl⟩)) _ (mem_image_of_mem g hs)
    exact fun _ ⟨u,hu,he⟩ => he ▸ hpun hu
  let T : Set ↥(medialAxis P \ {x}) := {z | z.val ∈ B}
  let p (s : ℝ) : T := if h : s ∈ Ioc 0 (n:ℝ) then ⟨⟨g s,hpun h⟩,hBN h⟩
    else ⟨y,mem_connectedComponentIn y.property⟩
  have hval {s : ℝ} (hs : s ∈ Ioc 0 (n:ℝ)) : (p s).val.val = g s := by simp only [p,dif_pos hs]
  have hMs {s : ℝ} (hs : s ∈ Ioc 0 (n:ℝ)) : M s = rootFarArcSineMax hp hx hproper (e q) (p s).val := by
    simp only [M,parametrizedRootFarArcSineMax,p,dif_pos hs,dif_pos (hpun hs)]
  have hd := dist_pos.mpr hab
  obtain ⟨ε,hε,hclose⟩ := Metric.continuousWithinAt_iff.mp (hK.continuousOn 0 h0)
    (κ * dist a b / 96) (by positivity)
  let d := min 1 (ε/2)
  have hd₀ : 0 < d := lt_min zero_lt_one (half_pos hε)
  have hd₁ : d ≤ 1 := min_le_left ..
  have hdN := hd₁.trans hN
  have hshort {u : ℝ} (hu : u ∈ Icc 0 d) : 96 * dist x (g u) < κ * dist a b := by
    have hdist := hclose (show u ∈ Icc 0 (n:ℝ) from ⟨hu.1,hu.2.trans hdN⟩)
      (show dist u 0 < ε by rw [Real.dist_eq,sub_zero,abs_of_nonneg hu.1]; linarith [hu.2,min_le_right (1:ℝ) (ε/2)])
    rw [hg₀,dist_comm (g u)] at hdist
    linarith
  have hlow {s : ℝ} (hs : s ∈ Icc 0 d) : M s < κ := by
    rcases eq_or_lt_of_le hs.1 with rfl | hs'
    · simpa [M,parametrizedRootFarArcSineMax,hg₀] using hκ
    have hsN : s ∈ Ioc 0 (n:ℝ) := ⟨hs',hs.2.trans hdN⟩
    rw [hMs hsN]
    have h := (hbound (p s).val (p s).property).2
    rw [hval hsN] at h
    exact lt_of_mul_lt_mul_right (h.trans_lt (hshort hs)) dist_nonneg
  let v (i : ℕ) : ℝ := max d (i:ℝ)
  have hv : Monotone v := fun i j hij => max_le_max_left d (by exact_mod_cast hij)
  have hv₀ : v 0 = d := by simp [v,hd₀.le]
  have hvN : v n = n := max_eq_right hdN
  have hwithin {s : ℝ} (hs : s ∈ Icc (v 0) (v n)) : s ∈ Ioc 0 (n:ℝ) := by
    rw [hv₀,hvN] at hs
    exact ⟨hd₀.trans_le hs.1,hs.2⟩
  have hKp : LipschitzOnWith K p (Icc (v 0) (v n)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    change dist (p s).val.val (p t).val.val ≤ _
    rw [hval (hwithin hs),hval (hwithin ht)]
    exact hK.dist_le_mul _ (hsub (hwithin hs)) _ (hsub (hwithin ht))
  have hvnext (i : ℕ) : v (i+1) = (i:ℝ)+1 := by
    dsimp [v]; rw [Nat.cast_add,Nat.cast_one,max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) i])]
  have hdir (i : ℕ) (hi' : i < n) (t : ℝ) (ht : t ∈ Ioc (v i) (v (i+1))) :
      ∀ᶠ s in 𝓝[Ioo (v i) t] t, (p s).val.val ∈ connectedComponentIn
        (medialAxis P \ {(p t).val.val}) x := by
    have htN : t ∈ Ioc 0 (n:ℝ) :=
      ⟨(hd₀.trans_le (le_max_left _ _)).trans ht.1,ht.2.trans ((hv (Nat.succ_le_of_lt hi')).trans hvN.le)⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hspos := (hd₀.trans_le (le_max_left d (i:ℝ))).trans hs.1
    rw [hval htN,hval ⟨hspos,hs.2.le.trans htN.2⟩,← hg₀]
    exact earlier_in_root_component hK.continuousOn hi hm htN ⟨hspos.le,hs.2⟩
  have H' := H T p v n (fun z => z.property) hv K hKp (fun i hi' => by
    obtain ⟨f,hf,hinj,hc,he⟩ := hpieces i hi'
    refine ⟨f,hf,hinj,hc,?_,hdir i hi'⟩
    intro s hs
    rw [hval (hwithin ⟨(hv (Nat.zero_le _)).trans hs.1,hs.2.trans (hv (Nat.succ_le_of_lt hi'))⟩)]
    exact he ⟨(le_max_right _ _).trans hs.1,hs.2.trans (hvnext i).le⟩) κ α hα hαπ
  have hds : d ∈ Ioc 0 (n:ℝ) := ⟨hd₀,hdN⟩
  rw [hv₀,hvN,hval hds] at H'
  rcases H' (hshort (show d ∈ Icc 0 d from ⟨hd₀.le,le_rfl⟩)) with hnone | ⟨t,ht,he,hbefore,_,_,hcost,_,hcut⟩
  · refine Or.inl (fun s hs => ?_)
    by_cases hsd : s ≤ d
    · exact hlow ⟨hs.1,hsd⟩
    · rw [hMs ⟨by linarith,hs.2⟩]
      exact hnone s ⟨le_of_not_ge hsd,hs.2⟩
  · have htN : t ∈ Ioc 0 (n:ℝ) := ⟨hd₀.trans ht.1,ht.2⟩
    refine Or.inr ⟨t,htN,(hMs htN).trans he,?_,hval htN ▸ hcost,(p t).val,hval htN,hcut⟩
    intro s hs
    by_cases hsd : s ≤ d
    · exact hlow ⟨hs.1,hsd⟩
    · rw [hMs ⟨by linarith,hs.2.le.trans ht.2⟩]
      exact hbefore s ⟨le_of_not_ge hsd,hs.2⟩
theorem JordanPolygon.exists_simple_quadratic_medial_path {P : Set Plane} (hp : JordanPolygon P)
    {x z : Plane} (hx : x ∈ medialAxis P) (hz : z ∈ medialAxis P) (hne : x ≠ z) :
    ∃ n : ℕ, 0 < n ∧ ∃ (g : Curve) (K : ℝ≥0), g 0 = x ∧ g n = z ∧
      MapsTo g (Icc 0 (n:ℝ)) (medialAxis P) ∧ LipschitzOnWith K g (Icc 0 (n:ℝ)) ∧
      InjOn g (Icc 0 (n:ℝ)) ∧ ∀ i < n, ∃ f : Curve, HasQuadraticParam f ∧
        Function.Injective f ∧ Continuous f ∧ EqOn g f (Icc (i:ℝ) ((i:ℝ)+1)) := by
  classical
  obtain ⟨E,hE,hm,hsel,hleaf,hQ⟩ := hp.exists_medialAxis_tree_with_quadratic {x,z}
  let r : E.Vertex := ⟨x,hsel x (by simp) hx⟩
  let v : E.Vertex := ⟨z,hsel z (by simp) hz⟩
  obtain ⟨w,hw⟩ := hE.connected.exists_isPath r v
  have hn : 0 < w.length := Nat.pos_of_ne_zero fun h => hne (congrArg Subtype.val (Walk.eq_of_length_eq_zero h))
  let H {u v' : E.Vertex} (h : E.graph.Adj u v') := E.quadraticStepOfAdj hQ h
  obtain ⟨K,hK⟩ := EmbeddedArcGraph.walkParameter_lipschitz H w
  have haxis := medialAxisTree_path_image_subset hm hleaf (u := r) (v := v) hx.1 hz.1 hw
  exact ⟨w.length,hn,EmbeddedArcGraph.walkParameter H w,K,EmbeddedArcGraph.walkParameter_zero H w,EmbeddedArcGraph.walkParameter_end H w,
    fun t ht => haxis (EmbeddedArcGraph.walkParameter_mem_walkImage H w ht),hK,EmbeddedArcGraph.walkParameter_injective H hw,
    EmbeddedArcGraph.walkParameter_piece H w⟩
end
end Mo510489
end

-- === MOD: Mo510489.BishopFirstGeneration ===
section
namespace Mo510489
open Set Metric Filter SimpleGraph
open scoped Topology NNReal
open OMA.S_mo_510489 (Plane Curve)
noncomputable section
public def medialBranches (P : Set Plane) (x : Plane) : Set (Set Plane) :=
  range (fun z : ↥(medialAxis P \ {x}) => connectedComponentIn (medialAxis P \ {x}) z.val)
theorem JordanPolygon.finite_medialBranches {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) : (medialBranches P x).Finite := by
  classical
  obtain ⟨E,_,hm,hsel,_,_⟩ := hp.exists_medialAxis_tree_with_quadratic {x}
  have hV := hsel x (by simp) hx
  let A := medialAxis P \ {x}
  let m (j : E.Edge) := E.curve j ((E.left j + E.right j)/2)
  have hmid (j : E.Edge) : m j ∈ E.openArc j := mem_image_of_mem _
    ⟨by linarith [E.left_lt_right j],by linarith [E.left_lt_right j]⟩
  have harc (j : E.Edge) : E.openArc j ⊆ A := by
    intro z hz
    refine ⟨hm.symm ▸ Or.inr (mem_iUnion.mpr ⟨j,hz⟩),?_⟩
    intro he
    exact disjoint_left.mp (E.interior_disjoint_vertices j) hz (show z ∈ E.vertices from he ▸ hV)
  let hv (v : E.Vertex) := connectedComponentIn A v.val
  let he (j : E.Edge) := connectedComponentIn A (m j)
  have := E.finite_edge
  apply ((finite_range hv).union (finite_range he)).subset
  rintro _ ⟨z,rfl⟩
  have hzm := (congrArg (fun S : Set Plane => z.val ∈ S) hm).mp z.property.1
  rcases hzm with hz | hz
  · exact Or.inl ⟨⟨z.val,hz.1⟩,rfl⟩
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    exact Or.inr ⟨j,connectedComponentIn_eq ((isPreconnected_Ioo.image _ (E.continuous_curve j).continuousOn)
      |>.subset_connectedComponentIn (hmid j) (harc j) hj)⟩
public def MedialFirstHitPath {P : Set Plane} (hp : JordanPolygon P) {x : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (q : ℂ) (κ : ℝ) (z c : Plane) : Prop :=
  ∃ (n : ℕ) (g : Curve) (t : ℝ), 0 < n ∧ t ∈ Ioc 0 (n:ℝ) ∧
    g 0 = x ∧ g n = z ∧ g t = c ∧ ContinuousOn g (Icc 0 (n:ℝ)) ∧
    MapsTo g (Icc 0 (n:ℝ)) (medialAxis P) ∧ InjOn g (Icc 0 (n:ℝ)) ∧
    ∀ s ∈ Ico 0 t, parametrizedRootFarArcSineMax hp hx hproper q g s < κ
public def IsBranchStopPole (P : Set Plane) (x : Plane) (B : Set Plane) (q : Plane) : Prop :=
  q ∈ sphere x (clearance P x) ∩ P ∧
    ∀ z : ↥(medialAxis P \ {x}), z.val ∈ B → q ∉ closedBall z.val (clearance P z.val)
theorem JordanPolygon.exists_centers_hitting_branch_superlevels {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ) {B : Set Plane}
    (hB : B ∈ medialBranches P x) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∃ a ∈ medialContacts P x, ∃ b ∈ medialContacts P x, a ≠ b ∧
      ∃ q, IsBranchStopPole P x B q ∧
        (∀ z : ↥(medialAxis P \ {x}), z.val ∈ B →
          rootFarArcSineMax hp hx hproper (e q) z * dist a b ≤ 96 * dist x z.val) ∧
        ∀ κ > 0, ∀ z : ↥(medialAxis P \ {x}), z.val ∈ B →
          κ ≤ rootFarArcSineMax hp hx hproper (e q) z →
          ∃ c : ↥(medialAxis P \ {x}), c.val ∈ B ∧
            c ∈ medialFirstAngleCenters hp hx hproper (e q) κ x ∧
            MedialFirstHitPath hp hx hproper (e q) κ z.val c.val := by
  intro e
  obtain ⟨y,hy⟩ := hB
  change connectedComponentIn (medialAxis P \ {x}) y.val = B at hy
  obtain ⟨a,ha,b,hb,hab,q,hq,hbound,H⟩ := hp.exists_rooted_first_stop_rule hx hproper y
  refine ⟨a,ha,b,hb,hab,q,⟨hq,fun z hz => (hbound z (hy.symm ▸ hz)).1⟩,fun z hz => (hbound z (hy.symm ▸ hz)).2,?_⟩
  intro κ hκ z hz hhigh
  obtain ⟨n,hn,g,K,h₀,hN,hm,hK,hi,hpieces⟩ :=
    hp.exists_simple_quadratic_medial_path hx z.property.1 (Ne.symm z.property.2)
  let M := parametrizedRootFarArcSineMax hp hx hproper (e q) g
  have hh : g n ∈ connectedComponentIn (medialAxis P \ {x}) y.val := by rw [hN,hy]; exact hz
  have H' := H n g K hn h₀ hh hm hK hi hpieces κ (Real.pi/4) hκ (by positivity) (by linarith [Real.pi_pos])
  have hN' : κ ≤ M n := by simpa [M,parametrizedRootFarArcSineMax,hN,z.property] using hhigh
  rcases H' with hlow | ⟨t,ht,he,hbefore,_,w,hw,_⟩
  · exact False.elim ((hlow n ⟨by positivity,le_rfl⟩).not_ge hN')
  have hwM : g t ∈ medialAxis P \ {x} := hw ▸ w.property
  have htI : Icc 0 t ⊆ Icc 0 (n:ℝ) := Icc_subset_Icc le_rfl ht.2
  have hmem := mem_medialFirstAngleCenters_on_rooted_path hp hx hproper (e q) κ ht.1.le
    (hK.continuousOn.mono htI) h₀ (hm.mono_left htI) hwM he hbefore
  have hBsub {r : ℝ} (hr : r ∈ Icc t (n:ℝ)) : g r ∈ medialAxis P \ {x} := by
    have hr' : r ∈ Icc 0 (n:ℝ) := ⟨ht.1.le.trans hr.1,hr.2⟩
    exact ⟨hm hr',fun hh => (ht.1.trans_le hr.1).ne' (hi hr' ⟨le_rfl,by positivity⟩ (hh.trans h₀.symm))⟩
  have hBend : g n ∈ B := hN ▸ hz
  have hwB : g t ∈ B := by
    rw [show B = connectedComponentIn (medialAxis P \ {x}) (g n) from hy.symm.trans (connectedComponentIn_eq (hy.symm ▸ hBend))]
    apply (isPreconnected_Icc.image g (hK.continuousOn.mono (Icc_subset_Icc ht.1.le le_rfl)))
      |>.subset_connectedComponentIn (mem_image_of_mem _ (show (n:ℝ) ∈ Icc t (n:ℝ) from ⟨ht.2,le_rfl⟩))
        (fun _ ⟨u,hu,heq⟩ => heq ▸ hBsub hu) (mem_image_of_mem _ ⟨le_rfl,ht.2⟩)
  exact ⟨⟨g t,hwM⟩,hwB,hmem,n,g,t,hn,ht,h₀,hN,rfl,hK.continuousOn,hm,hi,hbefore⟩
end
end Mo510489
end

-- === MOD: Mo510489.BishopRootGeneration ===
section
namespace Mo510489
open Set Metric
open OMA.S_mo_510489 (Plane Curve)
noncomputable section
public def medialBranchOf {P : Set Plane} {x : Plane} (z : ↥(medialAxis P \ {x})) :
    ↥(medialBranches P x) := ⟨connectedComponentIn (medialAxis P \ {x}) z.val,⟨z,rfl⟩⟩
public def rootStopGeneration {P : Set Plane} (hp : JordanPolygon P) {x : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (Q : ↥(medialBranches P x) → Plane)
    (κ : ℝ) : Set ↥(medialAxis P \ {x}) :=
  {z | z ∈ medialFirstAngleCenters hp hx hproper
    (Complex.orthonormalBasisOneI.repr.symm (Q (medialBranchOf z))) κ x}
private theorem branchOf_eq_of_mem {P : Set Plane} {x : Plane} {B : ↥(medialBranches P x)}
    {c : ↥(medialAxis P \ {x})} (hc : c.val ∈ B.val) : medialBranchOf c = B := by
  obtain ⟨y,hy⟩ := B.property
  change connectedComponentIn (medialAxis P \ {x}) y.val = B.val at hy
  apply Subtype.ext
  exact (connectedComponentIn_eq (hy.symm ▸ hc)).symm.trans hy
theorem finite_rootStopGeneration {P : Set Plane} (hp : JordanPolygon P) {x : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (Q : ↥(medialBranches P x) → Plane)
    (κ : ℝ) : (rootStopGeneration hp hx hproper Q κ).Finite := by
  have := (hp.finite_medialBranches hx).to_subtype
  apply (finite_iUnion fun B : ↥(medialBranches P x) =>
    hp.finite_medialFirstAngleCenters hx hproper (Complex.orthonormalBasisOneI.repr.symm (Q B)) κ hx).subset
  intro c hc
  exact mem_iUnion.mpr ⟨medialBranchOf c,hc⟩
theorem antichain_rootStopGeneration {P : Set Plane} (hp : JordanPolygon P) {x : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (Q : ↥(medialBranches P x) → Plane)
    (κ : ℝ) : RootFacingMedialAntichain P x (Subtype.val '' rootStopGeneration hp hx hproper Q κ) := by
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ hne
  by_cases he : medialBranchOf i = medialBranchOf j
  · simp only [rootStopGeneration,mem_ofPred_eq] at hi hj
    rw [he] at hi
    exact (distinct_firstAngleCenters_on_base_side hi hj (fun h => hne (congrArg Subtype.val h))).2
  · apply hp.opposite_branch_in_ancestor_component hx i.property j.property
    exact fun h => he (Subtype.ext (connectedComponentIn_eq h))
theorem JordanPolygon.exists_finite_first_stop_generation {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ) :
    ∃ Q : ↥(medialBranches P x) → Plane, (∀ B, IsBranchStopPole P x B.val (Q B)) ∧
    ∀ κ α : ℝ, 0 < κ → 0 < α → α < Real.pi / 2 →
      let S := Subtype.val '' rootStopGeneration hp hx hproper Q κ
      S.Finite ∧ RootFacingMedialAntichain P x S ∧
      (∀ c ∈ S, ContactChordStep P κ 96 x c) ∧
      (∃ F : S → Set Curve, (∀ c : S, IsMedialStopFamily P c.val α (F c)) ∧
        (⋃ c, F c).Finite ∧ (⋃ c, F c).Pairwise (fun γ η => Disjoint (cutInterior γ) (cutInterior η))) ∧
      ∀ z : ↥(medialAxis P \ {x}),
        let q := Complex.orthonormalBasisOneI.repr.symm (Q (medialBranchOf z))
        κ ≤ rootFarArcSineMax hp hx hproper q z → ∃ c ∈ S, c ∈ (medialBranchOf z).val ∧
          MedialFirstHitPath hp hx hproper q κ z.val c := by
  classical
  choose a ha b hb hab Q hQ hbound hhit using
    fun B : ↥(medialBranches P x) => hp.exists_centers_hitting_branch_superlevels hx hproper B.property
  refine ⟨Q,hQ,?_⟩
  intro κ α hκ hα hαπ S
  have hfin : S.Finite := (finite_rootStopGeneration hp hx hproper Q κ).image _
  have hanti := antichain_rootStopGeneration hp hx hproper Q κ
  have haxis : S ⊆ medialAxis P \ {x} := by rintro _ ⟨c,_,rfl⟩; exact c.property
  obtain ⟨F,hF,_,hpair⟩ := exists_pairwise_disjoint_medialAntichain_cuts hp hx hproper haxis hanti hα hαπ
  have := hfin.to_subtype
  refine ⟨hfin,hanti,?_,⟨F,fun c => (hF c).1,finite_iUnion (fun c => (hF c).1.1),hpair⟩,?_⟩
  · rintro _ ⟨c,hc,rfl⟩
    let B := medialBranchOf c
    have hd := hbound B c (mem_connectedComponentIn c.property)
    change c ∈ medialFirstAngleCenters hp hx hproper (Complex.orthonormalBasisOneI.repr.symm (Q B)) κ x at hc
    rw [hc.1] at hd
    exact ⟨a B,ha B,b B,hb B,hab B,hd⟩
  · intro z q hhigh
    let B := medialBranchOf z
    obtain ⟨c,hc,hfirst,hpath⟩ := hhit B κ hκ z (mem_connectedComponentIn z.property) hhigh
    refine ⟨c.val,⟨c,?_,rfl⟩,hc,hpath⟩
    change c ∈ medialFirstAngleCenters hp hx hproper (Complex.orthonormalBasisOneI.repr.symm (Q (medialBranchOf c))) κ x
    rw [branchOf_eq_of_mem (B := B) hc]
    exact hfirst
end
end Mo510489
end

-- === MOD: Mo510489.BishopRecursiveLevels ===
section
namespace Mo510489
open Set Metric
open OMA.S_mo_510489 (Plane Curve)
noncomputable section
public def OutwardMedialStep (P : Set Plane) (r x y : Plane) : Prop :=
  y ∈ medialAxis P \ {x} ∧ y ∉ connectedComponentIn (medialAxis P \ {x}) r
theorem OutwardMedialStep.parent_on_root_side {P : Set Plane} (hp : JordanPolygon P)
    {r x y : Plane} (hr : r ∈ medialAxis P) (hx : x ∈ medialAxis P)
    (h : OutwardMedialStep P r x y) :
    x ∈ connectedComponentIn (medialAxis P \ {y}) r := by
  have hx' : x ∈ medialAxis P \ {y} := ⟨hx,Ne.symm h.1.2⟩
  by_cases he : r = x
  · subst r
    exact mem_connectedComponentIn hx'
  have hr' : r ∈ medialAxis P \ {x} := ⟨hr,he⟩
  have hoff : r ∉ connectedComponentIn (medialAxis P \ {x}) y := by
    intro hc
    exact h.2 ((connectedComponentIn_eq hc) ▸ mem_connectedComponentIn h.1)
  have hroot := hp.opposite_branch_in_ancestor_component hx h.1 hr' hoff
  rw [← connectedComponentIn_eq hroot]
  exact mem_connectedComponentIn hx'
theorem OutwardMedialStep.child_ne_root {P : Set Plane} {r x y : Plane}
    (hr : r ∈ medialAxis P) (h : OutwardMedialStep P r x y) : y ≠ r := by
  rintro rfl
  exact h.2 (mem_connectedComponentIn ⟨hr,h.1.2⟩)
theorem OutwardMedialStep.child_on_parent_side {P : Set Plane} (hp : JordanPolygon P)
    {r x y z : Plane} (hx : x ∈ medialAxis P) (h : OutwardMedialStep P r x y)
    (hz : z ∈ connectedComponentIn (medialAxis P \ {x}) r) :
    y ∈ connectedComponentIn (medialAxis P \ {z}) x := by
  have hz' := connectedComponentIn_subset _ _ hz
  apply hp.opposite_branch_in_ancestor_component hx hz' h.1
  rw [← connectedComponentIn_eq hz]
  exact h.2
theorem outward_children_on_root_side {P : Set Plane} (hp : JordanPolygon P) {r x u y z : Plane}
    (hr : r ∈ medialAxis P) (hx : x ∈ medialAxis P) (hu : u ∈ medialAxis P)
    (hxu : x ∈ connectedComponentIn (medialAxis P \ {u}) r)
    (hux : u ∈ connectedComponentIn (medialAxis P \ {x}) r)
    (hy : OutwardMedialStep P r x y) (hz : OutwardMedialStep P r u z) :
    z ∈ connectedComponentIn (medialAxis P \ {y}) r := by
  have hz' := hz.child_on_parent_side hp hu hxu
  rw [← connectedComponentIn_eq hux] at hz'
  have hzM := connectedComponentIn_subset _ _ hz'
  have hdiff : z ∉ connectedComponentIn (medialAxis P \ {x}) y := by
    intro hzy
    exact hy.2 ((connectedComponentIn_eq hz').symm ▸
      ((connectedComponentIn_eq hzy) ▸ mem_connectedComponentIn hy.1))
  have hc := hp.opposite_branch_in_ancestor_component hx hy.1 hzM hdiff
  rwa [← connectedComponentIn_eq (hy.parent_on_root_side hp hr hx)] at hc
public def medialStopLevel (child : Plane → Set Plane) (r : Plane) : ℕ → Set Plane
  | 0 => {r}
  | n+1 => ⋃ x ∈ medialStopLevel child r n, child x
theorem finite_antichain_medialStopLevel {P : Set Plane} (hp : JordanPolygon P) {r : Plane}
    (hr : r ∈ medialAxis P) (child : Plane → Set Plane)
    (hchild : ∀ x ∈ medialAxis P, (child x).Finite ∧
      RootFacingMedialAntichain P x (child x) ∧ ∀ y ∈ child x, OutwardMedialStep P r x y) :
    ∀ n, (medialStopLevel child r n).Finite ∧ medialStopLevel child r n ⊆ medialAxis P ∧
      RootFacingMedialAntichain P r (medialStopLevel child r n) := by
  intro n
  induction n with
  | zero =>
    refine ⟨finite_singleton r,singleton_subset_iff.mpr hr,?_⟩
    intro i hi j hj hne
    exact (hne ((mem_singleton_iff.mp hi).trans (mem_singleton_iff.mp hj).symm)).elim
  | succ n ih =>
    obtain ⟨hfin,haxis,hanti⟩ := ih
    refine ⟨hfin.biUnion (fun c hc => (hchild c (haxis hc)).1),?_,?_⟩
    · rintro z hz
      obtain ⟨c,hc,hz⟩ := mem_iUnion₂.mp hz
      exact ((hchild c (haxis hc)).2.2 z hz).1.1
    · intro y hy z hz hyz
      obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp hy
      obtain ⟨u,hu,hz⟩ := mem_iUnion₂.mp hz
      have hstep := (hchild x (haxis hx)).2.2 y hy
      by_cases h : x = u
      · subst u
        have hs := (hchild x (haxis hx)).2.1 y hy z hz hyz
        rwa [← connectedComponentIn_eq (hstep.parent_on_root_side hp hr (haxis hx))] at hs
      · exact outward_children_on_root_side hp hr (haxis hx) (haxis hu)
          (hanti u hu x hx (Ne.symm h)) (hanti x hx u hu h) hstep ((hchild u (haxis hu)).2.2 z hz)
theorem JordanPolygon.exists_outward_stop_recursion_with {P : Set Plane} (hp : JordanPolygon P)
    {r : Plane} (hr : r ∈ medialAxis P) (hproper : P ≠ univ)
    (threshold : (x : medialAxis P) → (↥(medialBranches P x.val) → Plane) → ℝ)
    (hpos : ∀ x Q, 0 < threshold x Q) :
    ∃ (Q : (x : medialAxis P) → ↥(medialBranches P x.val) → Plane) (child : Plane → Set Plane),
      (∀ (x : medialAxis P) (B), IsBranchStopPole P x.val B.val (Q x B)) ∧
      (∀ x : medialAxis P, (child x.val).Finite ∧ RootFacingMedialAntichain P x.val (child x.val) ∧
        (∀ c ∈ child x.val, OutwardMedialStep P r x.val c ∧ ContactChordStep P (threshold x (Q x)) 96 x.val c ∧
          c ∈ Subtype.val '' rootStopGeneration hp x.property hproper (Q x) (threshold x (Q x))) ∧
        ∀ z : ↥(medialAxis P \ {x.val}), OutwardMedialStep P r x.val z.val →
          let q := Complex.orthonormalBasisOneI.repr.symm (Q x (medialBranchOf z))
          threshold x (Q x) ≤ rootFarArcSineMax hp x.property hproper q z →
          ∃ c ∈ child x.val, MedialFirstHitPath hp x.property hproper q (threshold x (Q x)) z.val c) ∧
      (∀ n, (medialStopLevel child r n).Finite ∧ medialStopLevel child r n ⊆ medialAxis P ∧
        RootFacingMedialAntichain P r (medialStopLevel child r n)) := by
  classical
  choose Q hQ H using fun x : medialAxis P => hp.exists_finite_first_stop_generation x.property hproper
  let candidates (x : medialAxis P) : Set Plane := Subtype.val '' rootStopGeneration hp x.property hproper (Q x) (threshold x (Q x))
  let child (x : Plane) : Set Plane := if hx : x ∈ medialAxis P then
    {c ∈ candidates ⟨x,hx⟩ | c ∉ connectedComponentIn (medialAxis P \ {x}) r} else ∅
  have hmem (x : medialAxis P) (c : Plane) :
      c ∈ child x.val ↔ c ∈ candidates x ∧ c ∉ connectedComponentIn (medialAxis P \ {x.val}) r := by
    simp only [child,dif_pos x.property]; rfl
  have hdata (x : medialAxis P) := H x (threshold x (Q x)) (Real.pi/4) (hpos x (Q x)) (by positivity) (by linarith [Real.pi_pos])
  have hsub (x : medialAxis P) : child x.val ⊆ candidates x := fun c hc => ((hmem x c).mp hc).1
  have hfinite (x : medialAxis P) := (hdata x).1.subset (hsub x)
  have hanti (x : medialAxis P) : RootFacingMedialAntichain P x.val (child x.val) :=
    fun c hc d hd hne => (hdata x).2.1 c (hsub x hc) d (hsub x hd) hne
  have hstep (x : medialAxis P) {c : Plane} (hc : c ∈ child x.val) : OutwardMedialStep P r x.val c := by
    obtain ⟨⟨w,_,rfl⟩,hside⟩ := (hmem x _).mp hc
    exact ⟨w.property,hside⟩
  refine ⟨Q,child,hQ,?_,finite_antichain_medialStopLevel hp hr child (fun x hx =>
    ⟨hfinite ⟨x,hx⟩,hanti ⟨x,hx⟩,fun _ hc => hstep ⟨x,hx⟩ hc⟩)⟩
  intro x
  refine ⟨hfinite x,hanti x,fun c hc => ⟨hstep x hc,(hdata x).2.2.1 c (hsub x hc),hsub x hc⟩,?_⟩
  intro z hz q hhit
  obtain ⟨c,hc,hB,hpath⟩ := (hdata x).2.2.2.2 z hhit
  refine ⟨c,(hmem x _).mpr ⟨hc,?_⟩,hpath⟩
  intro hc'
  have he := connectedComponentIn_eq (show c ∈ connectedComponentIn (medialAxis P \ {x.val}) z.val from hB)
  have he' := connectedComponentIn_eq hc'
  exact hz.2 ((he.trans he'.symm) ▸ mem_connectedComponentIn z.property)
theorem JordanPolygon.exists_outward_stop_recursion {P : Set Plane} (hp : JordanPolygon P)
    {r : Plane} (hr : r ∈ medialAxis P) (hproper : P ≠ univ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (Q : (x : medialAxis P) → ↥(medialBranches P x.val) → Plane) (child : Plane → Set Plane),
      (∀ (x : medialAxis P) (B), IsBranchStopPole P x.val B.val (Q x B)) ∧
      (∀ x : medialAxis P, (child x.val).Finite ∧ RootFacingMedialAntichain P x.val (child x.val) ∧
        (∀ c ∈ child x.val, OutwardMedialStep P r x.val c ∧ ContactChordStep P κ 96 x.val c ∧
          c ∈ Subtype.val '' rootStopGeneration hp x.property hproper (Q x) κ) ∧
        ∀ z : ↥(medialAxis P \ {x.val}), OutwardMedialStep P r x.val z.val →
          let q := Complex.orthonormalBasisOneI.repr.symm (Q x (medialBranchOf z))
          κ ≤ rootFarArcSineMax hp x.property hproper q z →
          ∃ c ∈ child x.val, MedialFirstHitPath hp x.property hproper q κ z.val c) ∧
      (∀ n, (medialStopLevel child r n).Finite ∧ medialStopLevel child r n ⊆ medialAxis P ∧
        RootFacingMedialAntichain P r (medialStopLevel child r n)) :=
  hp.exists_outward_stop_recursion_with hr hproper (fun _ _ => κ) (fun _ _ => hκ)
theorem JordanPolygon.exists_common_directed_cut_choice {P : Set Plane} (hp : JordanPolygon P)
    {r : Plane} (hr : r ∈ medialAxis P) (hproper : P ≠ univ) {α : ℝ}
    (hα : 0 < α) (hαπ : α < Real.pi/2) :
    ∃ F : ↥(medialAxis P \ {r}) → Set Curve,
      (∀ c, IsDirectedMedialStopFamily hp c.property.1
        ⟨hr,fun he => c.property.2 he.symm⟩ hproper α (F c)) ∧
      ∀ S : Set ↥(medialAxis P \ {r}), RootFacingMedialAntichain P r (Subtype.val '' S) →
        (⋃ c ∈ S, F c).Pairwise (fun γ η => Disjoint (cutInterior γ) (cutInterior η)) := by
  classical
  choose F hF using fun c : ↥(medialAxis P \ {r}) => exists_directed_medialStopFamily hp c.property.1
    (show r ∈ medialAxis P \ {c.val} from ⟨hr,Ne.symm c.property.2⟩) hproper hα hαπ
  refine ⟨F,hF,?_⟩
  intro S hS γ hγ η hη hne
  obtain ⟨x,hx,hγ⟩ := mem_iUnion₂.mp hγ
  obtain ⟨y,hy,hη⟩ := mem_iUnion₂.mp hη
  by_cases h : x = y
  · subst y
    exact (hF x).1.2.2.2 hγ hη hne
  have hxy : x.val ≠ y.val := fun he => h (Subtype.ext he)
  have hx' := mem_image_of_mem (Subtype.val : ↥(medialAxis P \ {r}) → Plane) hx
  have hy' := mem_image_of_mem (Subtype.val : ↥(medialAxis P \ {r}) → Plane) hy
  exact disjoint_cuts_of_directed_medialStopFamilies hp hr x.property y.property hproper hxy
    (hS _ hx' _ hy' hxy) (hS _ hy' _ hx' hxy.symm) (hF x) (hF y) γ hγ η hη
end
end Mo510489
end

-- === MOD: Mo510489.BishopPathChainFiniteness ===
section
namespace Mo510489
open Set Metric Filter SimpleGraph
open scoped Topology
open OMA.S_mo_510489 (Plane Curve)
noncomputable section
namespace EmbeddedArcGraph
variable {K : Set Plane} (E : EmbeddedArcGraph K)
theorem walkParameter_image_eq (hno : ∀ C ⊆ K, IsEmpty ((sphere (0 : Plane) 1) ≃ₜ C))
    (H : ∀ {u v : E.Vertex}, E.graph.Adj u v → E.QuadraticStep u v)
    {u v : E.Vertex} (p : E.graph.Walk u v) :
    walkParameter H p '' Icc 0 (p.length : ℝ) = E.walkImage p := by
  apply subset_antisymm (image_subset_iff.mpr fun _ ht => walkParameter_mem_walkImage H p ht)
  induction p with
  | nil =>
    rintro w (⟨v,hv,rfl⟩ | hw)
    · simp only [Walk.support_nil, List.mem_singleton] at hv
      subst v
      exact ⟨0,⟨le_rfl,by simp⟩,rfl⟩
    · obtain ⟨j,_⟩ := mem_iUnion.mp hw
      exact (List.not_mem_nil j.property).elim
  | @cons a b z h p ih =>
    have hlen : ((p.cons h).length : ℝ) = (p.length : ℝ)+1 := by simp
    have htail {w : Plane} (hw : w ∈ E.walkImage p) :
        w ∈ walkParameter H (p.cons h) '' Icc 0 ((p.cons h).length : ℝ) := by
      obtain ⟨t,ht,rfl⟩ := ih hw
      refine ⟨t+1, ⟨by linarith [ht.1], by rw [hlen]; linarith [ht.2]⟩, ?_⟩
      rcases eq_or_lt_of_le ht.1 with rfl | ht'
      · simp [walkParameter,(H h).last]
      · simp [walkParameter,show ¬ t+1 ≤ 1 by linarith]
    rintro w (⟨u,hu,rfl⟩ | hw)
    · rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨0,⟨le_rfl,by positivity⟩,walkParameter_zero H _⟩
      · exact htail (E.vertex_mem_walkImage hu)
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hw
      rcases List.mem_cons.mp j.property with hjh | hjp
      · have hjEq : j.val = (H h).edge := E.edge_eq_of_same_endpoints hno
          (Sym2.eq_iff.mp (hjh.trans (H h).endpoints.symm))
        rw [hjEq, ← (H h).closed_image] at hj
        obtain ⟨t,ht,rfl⟩ := hj
        exact ⟨t,⟨ht.1, by rw [hlen]; linarith [ht.2,Nat.cast_nonneg (α := ℝ) p.length]⟩,
          if_pos ht.2⟩
      · exact htail (Or.inr (mem_iUnion.mpr ⟨⟨j.val,hjp⟩,hj⟩))
end EmbeddedArcGraph
theorem walkImage_subset_medialAxis_insert_end {P : Set Plane}
    {E : EmbeddedArcGraph (closure (medialAxis P))}
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    (hleaf : ∀ v : E.Vertex, v.val ∉ P → ∃! w : E.Vertex, E.graph.Adj v w)
    {r z : E.Vertex} (hr : r.val ∈ P) {p : E.graph.Walk r z} (hp : p.IsPath) :
    E.walkImage p ⊆ insert z.val (medialAxis P) := by
  have hv {u : E.Vertex} (hu : u ∈ p.support) : u.val ∈ insert z.val (medialAxis P) := by
    by_cases he : u = z
    · exact Or.inl (congrArg Subtype.val he)
    have hP : u.val ∈ P := by
      by_contra hn
      have hne : u ≠ r := fun h => hn (h ▸ hr)
      have hsub : (E.graph.neighborSet u).Subsingleton := fun _ h₁ _ h₂ => (hleaf u hn).unique h₁ h₂
      exact hp.isTrail.not_mem_support_of_subsingleton_neighborSet hne he hsub hu
    apply Or.inr
    exact Eq.mpr (congrArg (fun S : Set Plane => u.val ∈ S) hmed) (Or.inl ⟨u.property,hP⟩)
  rintro _ (⟨u,hu,rfl⟩ | h)
  · exact hv hu
  obtain ⟨j,hj⟩ := mem_iUnion.mp h
  rcases (E.mem_closedArc_iff j.val _).mp hj with he | he | hi
  · exact he ▸ hv (p.fst_mem_support_of_mem_edges j.property)
  · exact he ▸ hv (p.snd_mem_support_of_mem_edges j.property)
  · exact Or.inr (hmed.symm ▸ Or.inr (mem_iUnion.mpr ⟨j.val,hi⟩))
theorem walkParameter_prefix_medial {P : Set Plane} {E : EmbeddedArcGraph (closure (medialAxis P))}
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    (hleaf : ∀ v : E.Vertex, v.val ∉ P → ∃! w : E.Vertex, E.graph.Adj v w)
    (H : ∀ {u v : E.Vertex}, E.graph.Adj u v → E.QuadraticStep u v)
    {r z : E.Vertex} (hr : r.val ∈ P) {p : E.graph.Walk r z} (hp : p.IsPath)
    {t : ℝ} (ht : t ∈ Icc 0 (p.length : ℝ)) (hm : EmbeddedArcGraph.walkParameter H p t ∈ medialAxis P) :
    MapsTo (EmbeddedArcGraph.walkParameter H p) (Icc 0 t) (medialAxis P) := by
  intro s hs
  have hs' : s ∈ Icc 0 (p.length : ℝ) := ⟨hs.1,hs.2.trans ht.2⟩
  rcases walkImage_subset_medialAxis_insert_end hmed hleaf hr hp
    (EmbeddedArcGraph.walkParameter_mem_walkImage H p hs') with he | h
  · have hlen := EmbeddedArcGraph.walkParameter_injective H hp hs' ⟨by positivity,le_rfl⟩
      (he.trans (EmbeddedArcGraph.walkParameter_end H p).symm)
    exact (hs.2.antisymm (hlen ▸ ht.2)) ▸ hm
  · exact h
theorem exists_parent_on_walk_prefix {P : Set Plane} {E : EmbeddedArcGraph (closure (medialAxis P))}
    (H : ∀ {u v : E.Vertex}, E.graph.Adj u v → E.QuadraticStep u v)
    {r z : E.Vertex} (p : E.graph.Walk r z) {t : ℝ} (ht : t ∈ Icc 0 (p.length : ℝ))
    (hm : MapsTo (EmbeddedArcGraph.walkParameter H p) (Icc 0 t) (medialAxis P))
    {c : Plane} (hne : c ≠ EmbeddedArcGraph.walkParameter H p t)
    (hsep : EmbeddedArcGraph.walkParameter H p t ∉ connectedComponentIn (medialAxis P \ {c}) r.val) :
    ∃ s ∈ Ico 0 t, EmbeddedArcGraph.walkParameter H p s = c := by
  let g := EmbeddedArcGraph.walkParameter H p
  obtain ⟨_,hl⟩ := EmbeddedArcGraph.walkParameter_lipschitz H p
  have hc : IsPreconnected (g '' Icc 0 t) :=
    isPreconnected_Icc.image g (hl.continuousOn.mono (Icc_subset_Icc_right ht.2))
  have hmem : c ∈ g '' Icc 0 t := by
    by_contra hn
    have hsub : g '' Icc 0 t ⊆ medialAxis P \ {c} := fun w hw =>
      ⟨hm.image_subset hw,fun (he : w = c) => hn (he ▸ hw)⟩
    apply hsep
    exact hc.subset_connectedComponentIn ⟨0,⟨le_rfl,ht.1⟩,EmbeddedArcGraph.walkParameter_zero H p⟩
      hsub ⟨t,⟨ht.1,le_rfl⟩,rfl⟩
  obtain ⟨s,hs,he⟩ := hmem
  exact ⟨s,⟨hs.1,lt_of_le_of_ne hs.2 (fun hst => hne (hst ▸ he.symm))⟩,he⟩
theorem finite_levels_or_strict_parameter_chain (D : ℕ → Set ℝ) (step : ℝ → ℝ → Prop)
    (hsing : ∀ n, (D n).Subsingleton)
    (hprev : ∀ n t, t ∈ D (n+1) → ∃ s ∈ D n, s < t ∧ step s t) :
    (⋃ n, D n).Finite ∨ ∃ t : ℕ → ℝ, (∀ n, D n = {t n}) ∧ StrictMono t ∧
      ∀ n, step (t n) (t (n+1)) := by
  classical
  by_cases h : ∀ n, (D n).Nonempty
  · choose t ht using h
    have hh n : t n < t (n+1) ∧ step (t n) (t (n+1)) := by
      obtain ⟨s,hs,hh⟩ := hprev n _ (ht (n+1))
      exact hsing n hs (ht n) ▸ hh
    exact Or.inr ⟨t,fun n => (hsing n).eq_singleton_of_mem (ht n),
      strictMono_nat_of_lt_succ (fun n => (hh n).1),fun n => (hh n).2⟩
  · push Not at h
    obtain ⟨N,hN⟩ := h
    have hempty (n : ℕ) (hn : N ≤ n) : ¬ (D n).Nonempty := by
      induction n, hn using Nat.le_induction with
      | base => rw [hN]; exact Set.not_nonempty_empty
      | succ k _ ih =>
        rintro ⟨t,ht⟩
        obtain ⟨s,hs,_⟩ := hprev k t ht
        exact ih ⟨s,hs⟩
    apply Or.inl
    apply ((finite_Iio N).biUnion (fun n _ => (hsing n).finite)).subset
    intro t ht
    obtain ⟨n,hn⟩ := mem_iUnion.mp ht
    exact mem_iUnion₂.mpr ⟨n,lt_of_not_ge (fun h => hempty n h ⟨t,hn⟩),hn⟩
theorem finite_high_clearance_parameters {P : Set Plane} (hp : JordanPolygon P) {g : Curve}
    {b : ℝ} (hg : ContinuousOn g (Icc 0 b)) (D : ℕ → Set ℝ)
    (hD : ∀ n, D n ⊆ Icc 0 b)
    (hsing : ∀ n, (D n).Subsingleton) {κ C : ℝ} (hκ : 0 < κ)
    (hprev : ∀ n t, t ∈ D (n+1) → ∃ s ∈ D n, s < t ∧ ContactChordStep P κ C (g s) (g t))
    {d : ℝ} (hd : 0 < d) :
    ((⋃ n, D n) ∩ {t | d ≤ clearance P (g t)}).Finite := by
  classical
  rcases finite_levels_or_strict_parameter_chain D _ hsing hprev with hf | ⟨t,he,ht,hstep⟩
  · exact hf.inter_of_left _
  have htD n : t n ∈ D n := he n ▸ mem_singleton _
  have htI n := hD n (htD n)
  have hbdd : BddAbove (range t) := ⟨b,by rintro _ ⟨n,rfl⟩; exact (htI n).2⟩
  let u := ⨆ n, t n
  have hlim : Tendsto t atTop (𝓝 u) := tendsto_atTop_ciSup ht.monotone hbdd
  have hI : u ∈ Icc 0 b := isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall htI)
  have hglim : Tendsto (fun n => g (t n)) atTop (𝓝 (g u)) :=
    (hg u hI).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim,Eventually.of_forall htI⟩)
  have hout := notMem_of_tendsto_contact_chord_steps hp hκ hstep hglim
  have h0 : clearance P (g u) = 0 := infDist_zero_of_mem hout
  have hcl : Tendsto (fun n => clearance P (g (t n))) atTop (𝓝 0) :=
    h0 ▸ ((continuous_infDist_pt Pᶜ).tendsto _).comp hglim
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hcl.eventually_lt_const hd)
  apply ((finite_Iio N).image t).subset
  rintro a ⟨ha,had⟩
  obtain ⟨n,hn⟩ := mem_iUnion.mp ha
  have hat : a = t n := by simpa only [he n,mem_singleton_iff] using hn
  subst a
  exact ⟨n,lt_of_not_ge (fun h => (hN n h).not_ge had),rfl⟩
theorem antichain_parameters_subsingleton {P : Set Plane} (hp : JordanPolygon P)
    {E : EmbeddedArcGraph (closure (medialAxis P))} (htree : E.graph.IsTree)
    (H : ∀ {u v : E.Vertex}, E.graph.Adj u v → E.QuadraticStep u v)
    {r z : E.Vertex} {p : E.graph.Walk r z} (hpw : p.IsPath)
    {B : Set Plane} (hB : RootFacingMedialAntichain P r.val B) :
    {t ∈ Icc 0 (p.length : ℝ) | EmbeddedArcGraph.walkParameter H p t ∈ B}.Subsingleton := by
  let g := EmbeddedArcGraph.walkParameter H p
  have hinj := EmbeddedArcGraph.walkParameter_injective H hpw
  have excl {s t : ℝ} (hs : s ∈ Icc 0 (p.length : ℝ)) (ht : t ∈ Icc 0 (p.length : ℝ))
      (hsg : g s ∈ B) (htg : g t ∈ B) (hst : s < t) : False := by
    have hy := hB _ hsg _ htg (fun he => hst.ne (hinj hs ht he))
    rcases eq_or_lt_of_le hs.1 with h | h
    · subst s
      have hz : g 0 = r.val := EmbeddedArcGraph.walkParameter_zero H p
      exact (connectedComponentIn_nonempty_iff.mp ⟨_,hy⟩).2 hz.symm
    · exact E.walkParameter_earlier_separates_later subset_closure htree
        (fun _ h => hp.no_sphereHomeomorph_subset_closure_medialAxis h) H hpw h hst ht.2 hy
  rintro s ⟨hs,hsg⟩ t ⟨ht,htg⟩
  exact le_antisymm (le_of_not_gt (excl ht hs htg hsg)) (le_of_not_gt (excl hs ht hsg htg))
theorem walk_level_subsingleton_of_sibling_antichain {P : Set Plane} (hp : JordanPolygon P)
    {E : EmbeddedArcGraph (closure (medialAxis P))} (htree : E.graph.IsTree)
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    (hleaf : ∀ v : E.Vertex, v.val ∉ P → ∃! w : E.Vertex, E.graph.Adj v w)
    (H : ∀ {u v : E.Vertex}, E.graph.Adj u v → E.QuadraticStep u v)
    {r z : E.Vertex} (hr : r.val ∈ P) {p : E.graph.Walk r z} (hpw : p.IsPath)
    (level : ℕ → Set Plane) (child : Plane → Set Plane) (h₀ : level 0 ⊆ {r.val})
    (haxis : ∀ n, level n ⊆ medialAxis P) (hanti : ∀ c, RootFacingMedialAntichain P c (child c))
    (hprev : ∀ n y, y ∈ level (n+1) → ∃ c ∈ level n, y ∈ child c ∧ c ≠ y ∧
      y ∉ connectedComponentIn (medialAxis P \ {c}) r.val) (n : ℕ) :
    {t ∈ Icc 0 (p.length : ℝ) | EmbeddedArcGraph.walkParameter H p t ∈ level n}.Subsingleton := by
  let g := EmbeddedArcGraph.walkParameter H p
  have hinj := EmbeddedArcGraph.walkParameter_injective H hpw
  obtain ⟨_,hLip⟩ := EmbeddedArcGraph.walkParameter_lipschitz H p
  induction n with
  | zero =>
    rintro s ⟨hs,hsg⟩ t ⟨ht,htg⟩
    exact hinj hs ht ((show g s = r.val from h₀ hsg).trans (show g t = r.val from h₀ htg).symm)
  | succ n ih =>
    have parent {t : ℝ} (ht : t ∈ Icc 0 (p.length : ℝ)) (hy : g t ∈ level (n+1)) :
        ∃ a ∈ Ico 0 t, g a ∈ level n ∧ g t ∈ child (g a) := by
      obtain ⟨c,hc,hchild,hne,hsep⟩ := hprev n _ hy
      obtain ⟨a,ha,he⟩ := exists_parent_on_walk_prefix H p ht
        (walkParameter_prefix_medial hmed hleaf H hr hpw ht (haxis _ hy)) hne hsep
      change g a = c at he
      exact ⟨a,ha,he.symm ▸ hc,he.symm ▸ hchild⟩
    have excl {s t : ℝ} (hs : s ∈ Icc 0 (p.length : ℝ)) (ht : t ∈ Icc 0 (p.length : ℝ))
        (hsg : g s ∈ level (n+1)) (htg : g t ∈ level (n+1)) (hst : s < t) : False := by
      obtain ⟨a,ha,hap,hsa⟩ := parent hs hsg
      obtain ⟨b,hb,hbp,htb⟩ := parent ht htg
      have haI : a ∈ Icc 0 (p.length : ℝ) := ⟨ha.1,ha.2.le.trans hs.2⟩
      have hab : a = b := ih ⟨haI,hap⟩ ⟨⟨hb.1,hb.2.le.trans ht.2⟩,hbp⟩
      subst b
      have htC := hanti _ _ hsa _ htb (fun he => hst.ne (hinj hs ht he))
      let S := medialAxis P \ {g s}
      have hsub : g '' Icc 0 a ⊆ S := by
        rintro _ ⟨v,hv,rfl⟩
        exact ⟨walkParameter_prefix_medial hmed hleaf H hr hpw haI (haxis n hap) hv,
          fun he => (hv.2.trans_lt ha.2).ne (hinj ⟨hv.1,hv.2.trans haI.2⟩ hs he)⟩
      have hconn : IsPreconnected (g '' Icc 0 a) :=
        isPreconnected_Icc.image g (hLip.continuousOn.mono (Icc_subset_Icc_right haI.2))
      have haC : g a ∈ connectedComponentIn S r.val := hconn.subset_connectedComponentIn
        ⟨0,⟨le_rfl,ha.1⟩,EmbeddedArcGraph.walkParameter_zero H p⟩ hsub ⟨a,⟨ha.1,le_rfl⟩,rfl⟩
      have hzC : g t ∈ connectedComponentIn S r.val := (connectedComponentIn_eq haC).symm ▸ htC
      exact E.walkParameter_earlier_separates_later subset_closure htree
        (fun _ h => hp.no_sphereHomeomorph_subset_closure_medialAxis h) H hpw (ha.1.trans_lt ha.2) hst ht.2 hzC
    rintro s ⟨hs,hsg⟩ t ⟨ht,htg⟩
    exact le_antisymm (le_of_not_gt (excl ht hs htg hsg)) (le_of_not_gt (excl hs ht hsg htg))
theorem finite_level_centers_on_walk_above_clearance {P : Set Plane} (hp : JordanPolygon P)
    {E : EmbeddedArcGraph (closure (medialAxis P))} (htree : E.graph.IsTree)
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    (hleaf : ∀ v : E.Vertex, v.val ∉ P → ∃! w : E.Vertex, E.graph.Adj v w)
    (H : ∀ {u v : E.Vertex}, E.graph.Adj u v → E.QuadraticStep u v)
    {r z : E.Vertex} (hr : r.val ∈ P) {p : E.graph.Walk r z} (hpw : p.IsPath)
    (level : ℕ → Set Plane) (haxis : ∀ n, level n ⊆ medialAxis P)
    (hanti : ∀ n, RootFacingMedialAntichain P r.val (level n)) {κ C : ℝ} (hκ : 0 < κ)
    (hprev : ∀ n y, y ∈ level (n+1) → ∃ c ∈ level n, c ≠ y ∧
      y ∉ connectedComponentIn (medialAxis P \ {c}) r.val ∧ ContactChordStep P κ C c y)
    {d : ℝ} (hd : 0 < d) :
    (((⋃ n, level n) ∩ E.walkImage p) ∩ {z | d ≤ clearance P z}).Finite := by
  let g := EmbeddedArcGraph.walkParameter H p
  let D n := {t ∈ Icc 0 (p.length : ℝ) | g t ∈ level n}
  obtain ⟨_,hLip⟩ := EmbeddedArcGraph.walkParameter_lipschitz H p
  have hfin := finite_high_clearance_parameters hp hLip.continuousOn D (fun _ _ ht => ht.1)
    (fun n => antichain_parameters_subsingleton hp htree H hpw (hanti n)) hκ (C := C) (by
      intro n t ht
      obtain ⟨c,hc,hne,hsep,hstep⟩ := hprev n _ ht.2
      obtain ⟨s,hs,he⟩ := exists_parent_on_walk_prefix H p ht.1
        (walkParameter_prefix_medial hmed hleaf H hr hpw ht.1 (haxis _ ht.2)) hne hsep
      change g s = c at he
      refine ⟨s,⟨⟨hs.1,hs.2.le.trans ht.1.2⟩,he.symm ▸ hc⟩,hs.2,?_⟩
      change ContactChordStep P κ C (g s) (g t)
      rwa [he]) hd
  apply (hfin.image g).subset
  rintro y ⟨⟨hy,hw⟩,hd'⟩
  rw [← E.walkParameter_image_eq (fun _ h => hp.no_sphereHomeomorph_subset_closure_medialAxis h) H p] at hw
  obtain ⟨t,ht,rfl⟩ := hw
  obtain ⟨n,hn⟩ := mem_iUnion.mp hy
  exact ⟨t,⟨mem_iUnion.mpr ⟨n,ht,hn⟩,hd'⟩,rfl⟩
theorem JordanPolygon.finite_level_centers_above_clearance {P : Set Plane} (hp : JordanPolygon P)
    {root : Plane} (hr : root ∈ medialAxis P)
    (level : ℕ → Set Plane) (haxis : ∀ n, level n ⊆ medialAxis P)
    (hanti : ∀ n, RootFacingMedialAntichain P root (level n)) {κ C : ℝ} (hκ : 0 < κ)
    (hprev : ∀ n y, y ∈ level (n+1) → ∃ c ∈ level n, c ≠ y ∧
      y ∉ connectedComponentIn (medialAxis P \ {c}) root ∧ ContactChordStep P κ C c y)
    {d : ℝ} (hd : 0 < d) :
    ((⋃ n, level n) ∩ {z | d ≤ clearance P z}).Finite := by
  classical
  obtain ⟨E,htree,hmed,hsel,hleaf,hQ⟩ := hp.exists_medialAxis_tree_with_quadratic {root}
  let r : E.Vertex := ⟨root,hsel root (by simp) hr⟩
  choose p hpath using fun v : E.Vertex => htree.connected.exists_isPath r v
  let H {u v : E.Vertex} (h : E.graph.Adj u v) := E.quadraticStepOfAdj hQ h
  have hf := finite_iUnion (fun v => finite_level_centers_on_walk_above_clearance hp htree hmed hleaf H
    (r := r) hr.1 (hpath v) level haxis hanti hκ hprev hd)
  apply hf.subset
  rintro y ⟨hy,hyd⟩
  obtain ⟨n,hn⟩ := mem_iUnion.mp hy
  obtain ⟨v,hv⟩ := mem_iUnion.mp (E.cover_by_root_walks htree r p (subset_closure (haxis n hn)))
  exact mem_iUnion.mpr ⟨v,⟨⟨mem_iUnion.mpr ⟨n,hn⟩,hv⟩,hyd⟩⟩
theorem JordanPolygon.locallyFinite_recursive_level_centers {P : Set Plane} (hp : JordanPolygon P)
    (hproper : P ≠ univ) {root : Plane} (hr : root ∈ medialAxis P)
    (level : ℕ → Set Plane) (haxis : ∀ n, level n ⊆ medialAxis P)
    (hanti : ∀ n, RootFacingMedialAntichain P root (level n)) {κ C : ℝ} (hκ : 0 < κ)
    (hprev : ∀ n y, y ∈ level (n+1) → ∃ c ∈ level n, c ≠ y ∧
      y ∉ connectedComponentIn (medialAxis P \ {c}) root ∧ ContactChordStep P κ C c y) :
    let S := {x : medialAxis P | x.val ∈ ⋃ n, level n}
    LocallyFinite (fun c : S => ({c.val} : Set (medialAxis P))) := by
  intro S
  apply locallyFinite_centers_of_finite_branch_cover hp.1 hproper (fun _ : Unit => S)
  · exact fun x hx => mem_iUnion.mpr ⟨(),hx⟩
  · intro _ d hd
    have hf := hp.finite_level_centers_above_clearance hr level haxis hanti hκ hprev hd
    exact (hf.preimage (f := (Subtype.val : medialAxis P → Plane)) Subtype.val_injective.injOn).subset
      (fun _ h => ⟨h.1,h.2⟩)
theorem JordanPolygon.exists_locallyFinite_outward_stop_recursion {P : Set Plane} (hp : JordanPolygon P)
    {r : Plane} (hr : r ∈ medialAxis P) (hproper : P ≠ univ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (Q : (x : medialAxis P) → ↥(medialBranches P x.val) → Plane) (child : Plane → Set Plane),
      (∀ (x : medialAxis P) (B), IsBranchStopPole P x.val B.val (Q x B)) ∧
      (∀ x : medialAxis P, (child x.val).Finite ∧ RootFacingMedialAntichain P x.val (child x.val) ∧
        (∀ c ∈ child x.val, OutwardMedialStep P r x.val c ∧ ContactChordStep P κ 96 x.val c ∧
          c ∈ Subtype.val '' rootStopGeneration hp x.property hproper (Q x) κ) ∧
        ∀ z : ↥(medialAxis P \ {x.val}), OutwardMedialStep P r x.val z.val →
          let q := Complex.orthonormalBasisOneI.repr.symm (Q x (medialBranchOf z))
          κ ≤ rootFarArcSineMax hp x.property hproper q z →
          ∃ c ∈ child x.val, MedialFirstHitPath hp x.property hproper q κ z.val c) ∧
      (∀ n, (medialStopLevel child r n).Finite ∧ medialStopLevel child r n ⊆ medialAxis P ∧
        RootFacingMedialAntichain P r (medialStopLevel child r n)) ∧
      (∀ d > 0, ((⋃ n, medialStopLevel child r n) ∩ {z | d ≤ clearance P z}).Finite) ∧
      LocallyFinite (fun c : {x : medialAxis P | x.val ∈ ⋃ n, medialStopLevel child r n} =>
        ({c.val} : Set (medialAxis P))) := by
  obtain ⟨Q,child,hQ,hchild,hlevel⟩ := hp.exists_outward_stop_recursion hr hproper hκ
  let level := medialStopLevel child r
  have haxis (n) : level n ⊆ medialAxis P := (hlevel n).2.1
  have hanti (n) : RootFacingMedialAntichain P r (level n) := (hlevel n).2.2
  have hprev n y (hy : y ∈ level (n+1)) : ∃ c ∈ level n, c ≠ y ∧
      y ∉ connectedComponentIn (medialAxis P \ {c}) r ∧ ContactChordStep P κ 96 c y := by
    obtain ⟨c,hc,hyc⟩ := mem_iUnion₂.mp hy
    obtain ⟨hstep,hchord,_⟩ := (hchild ⟨c,haxis n hc⟩).2.2.1 y hyc
    exact ⟨c,hc,Ne.symm hstep.1.2,hstep.2,hchord⟩
  exact ⟨Q,child,hQ,hchild,hlevel,fun _ hd =>
    hp.finite_level_centers_above_clearance hr level haxis hanti hκ hprev hd,
    hp.locallyFinite_recursive_level_centers hproper hr level haxis hanti hκ hprev⟩
end
end Mo510489
end

-- === MOD: Mo510489.BishopStoppingFamily ===
section
namespace Mo510489
open Set Metric
open OMA.S_mo_510489 (Plane Curve)
noncomputable section
public def activeStopCenters (P : Set Plane) (child : Plane → Set Plane) (r : Plane) :
    Set ↥(medialAxis P \ {r}) := {c | ∃ n, c.val ∈ medialStopLevel child r (n+1)}
theorem locallyFinite_activeStopCuts {P : Set Plane} (hp : JordanPolygon P) (hproper : P ≠ univ)
    {r : Plane} (hr : r ∈ medialAxis P) (child : Plane → Set Plane) {α : ℝ}
    (F : ↥(medialAxis P \ {r}) → Set Curve)
    (hF : ∀ c, IsDirectedMedialStopFamily hp c.property.1
      ⟨hr,fun he => c.property.2 he.symm⟩ hproper α (F c))
    (hloc : LocallyFinite (fun c : {x : medialAxis P | x.val ∈ ⋃ n, medialStopLevel child r n} =>
      ({c.val} : Set (medialAxis P)))) :
    LocallyFinite (fun γ : ↥(⋃ c ∈ activeStopCenters P child r, F c) =>
      (Subtype.val : P → Plane) ⁻¹' cutInterior γ.val) := by
  classical
  let S := activeStopCenters P child r
  let embed (c : S) : {x : medialAxis P | x.val ∈ ⋃ n, medialStopLevel child r n} :=
    ⟨⟨c.val.val,c.val.property.1⟩,by
      obtain ⟨n,hn⟩ := c.property
      exact mem_iUnion.mpr ⟨n+1,hn⟩⟩
  have hinj : Function.Injective embed := fun _ _ he => Subtype.ext (Subtype.ext
    (congrArg (fun c => c.val.val) he))
  let pick (c : S) (γ : F c.val) : Curve := γ.val
  let (c : S) : Finite ↥(F c.val) := (hF c.val).1.1.to_subtype
  have h := hp.locallyFinite_supported_medial_cuts hproper (fun c : S => (embed c).val)
    (hloc.comp_injective hinj) pick (fun c γ =>
      ((hF c.val).1.2.2.1 γ.val γ.property).2.2.2.2.trans ball_subset_closedBall)
  let flatten (v : Σ c : S, ↥(F c.val)) : ↥(⋃ c ∈ S, F c) :=
    ⟨v.2.val,mem_iUnion₂.mpr ⟨v.1.val,v.1.property,v.2.property⟩⟩
  apply LocallyFinite.of_comp_surjective (f := fun γ : ↥(⋃ c ∈ S, F c) =>
    (Subtype.val : P → Plane) ⁻¹' cutInterior γ.val) (g := flatten) _ h
  rintro ⟨γ,hγ⟩
  obtain ⟨c,hc,hγ⟩ := mem_iUnion₂.mp hγ
  exact ⟨⟨⟨c,hc⟩,⟨γ,hγ⟩⟩,rfl⟩
theorem JordanPolygon.exists_locallyFinite_angular_stop_family {P : Set Plane} (hp : JordanPolygon P)
    {r : Plane} (hr : r ∈ medialAxis P) (hproper : P ≠ univ) {κ α : ℝ}
    (hκ : 0 < κ) (hα : 0 < α) (hαπ : α < Real.pi/2) :
    ∃ (Q : (x : medialAxis P) → ↥(medialBranches P x.val) → Plane) (child : Plane → Set Plane)
      (F : ↥(medialAxis P \ {r}) → Set Curve),
      (∀ (x : medialAxis P) (B), IsBranchStopPole P x.val B.val (Q x B)) ∧
      (∀ x : medialAxis P, (child x.val).Finite ∧
        (∀ c ∈ child x.val, OutwardMedialStep P r x.val c ∧ ContactChordStep P κ 96 x.val c ∧
          c ∈ Subtype.val '' rootStopGeneration hp x.property hproper (Q x) κ) ∧
        ∀ z : ↥(medialAxis P \ {x.val}), OutwardMedialStep P r x.val z.val →
          let q := Complex.orthonormalBasisOneI.repr.symm (Q x (medialBranchOf z))
          κ ≤ rootFarArcSineMax hp x.property hproper q z →
          ∃ c ∈ child x.val, MedialFirstHitPath hp x.property hproper q κ z.val c) ∧
      (∀ n, (medialStopLevel child r n).Finite ∧ medialStopLevel child r n ⊆ medialAxis P ∧
        RootFacingMedialAntichain P r (medialStopLevel child r n)) ∧
      (∀ n c, c ∈ medialStopLevel child r (n+1) → ∃ u ∈ activeStopCenters P child r, u.val = c) ∧
      (∀ c, IsDirectedMedialStopFamily hp c.property.1
        ⟨hr,fun he => c.property.2 he.symm⟩ hproper α (F c)) ∧
      (∀ S : Set ↥(medialAxis P \ {r}), RootFacingMedialAntichain P r (Subtype.val '' S) →
        (⋃ c ∈ S, F c).Pairwise (fun γ η => Disjoint (cutInterior γ) (cutInterior η))) ∧
      LocallyFinite (fun γ : ↥(⋃ c ∈ activeStopCenters P child r, F c) =>
        (Subtype.val : P → Plane) ⁻¹' cutInterior γ.val) := by
  classical
  obtain ⟨Q,child,hQ,hchild,hlevel,_,hloc⟩ := hp.exists_locallyFinite_outward_stop_recursion hr hproper hκ
  obtain ⟨F,hF,hdis⟩ := hp.exists_common_directed_cut_choice hr hproper hα hαπ
  refine ⟨Q,child,F,hQ,fun x => ⟨(hchild x).1,(hchild x).2.2⟩,hlevel,?_,hF,hdis,?_⟩
  · intro n c hc
    obtain ⟨p,hp₀,hcp⟩ := mem_iUnion₂.mp hc
    have hs := ((hchild ⟨p,(hlevel n).2.1 hp₀⟩).2.2.1 c hcp).1
    exact ⟨⟨c,hs.1.1,hs.child_ne_root hr⟩,⟨n,hc⟩,rfl⟩
  · exact locallyFinite_activeStopCuts hp hproper hr child F hF hloc
end
end Mo510489
end

-- === MOD: Mo510489.BishopRegularStoppingTree ===
section
namespace Mo510489
open Set Metric
open OMA.S_mo_510489 (Plane Curve)
noncomputable section
private theorem exists_regular_level {P : Set Plane} (hp : JordanPolygon P) (x : medialAxis P)
    (hproper : P ≠ univ) (Q : ↥(medialBranches P x.val) → Plane) {lo hi : ℝ} (hh : lo < hi) :
    ∃ t ∈ Ioo lo hi, ∀ z ∈ rootStopGeneration hp x.property hproper Q t,
      ∃ a b : Plane, a ≠ b ∧ medialContacts P z.val = {a,b} := by
  classical
  let bad := (Subtype.val : ↥(medialAxis P \ {x.val}) → Plane) ⁻¹'
    {z ∈ medialAxis P | ¬ ∃ a b : Plane, a ≠ b ∧ medialContacts P z = {a,b}}
  have hb : bad.Finite := (hp.finite_multiple_contact_centers hproper).preimage Subtype.val_injective.injOn
  let value (z : ↥(medialAxis P \ {x.val})) := rootFarArcSineMax hp x.property hproper
    (Complex.orthonormalBasisOneI.repr.symm (Q (medialBranchOf z))) z
  have hf := hb.image value
  obtain ⟨t,ht,ha⟩ := (Ioo_infinite hh).exists_notMem_finset hf.toFinset
  refine ⟨t,ht,?_⟩
  intro z hz
  by_contra hnot
  exact ha (hf.mem_toFinset.mpr ⟨z,⟨z.property.1,hnot⟩,hz.1⟩)
public structure RegularMedialStoppingTree {P : Set Plane} (hp : JordanPolygon P)
    (hproper : P ≠ univ) (lo hi α : ℝ) where
  root : medialAxis P
  root_pair : ∃ a b : Plane, a ≠ b ∧ medialContacts P root.val = {a,b}
  pole : (x : medialAxis P) → ↥(medialBranches P x.val) → Plane
  pole_spec : ∀ x B, IsBranchStopPole P x.val B.val (pole x B)
  threshold : medialAxis P → ℝ
  threshold_bounds : ∀ x, threshold x ∈ Ioo lo hi
  child : Plane → Set Plane
  child_spec : ∀ x : medialAxis P, (child x.val).Finite ∧
    (∀ c ∈ child x.val, OutwardMedialStep P root.val x.val c ∧ ContactChordStep P lo 96 x.val c ∧
      (∃ a b : Plane, a ≠ b ∧ medialContacts P c = {a,b}) ∧
      c ∈ Subtype.val '' rootStopGeneration hp x.property hproper (pole x) (threshold x)) ∧
    ∀ z : ↥(medialAxis P \ {x.val}), OutwardMedialStep P root.val x.val z.val →
      let q := Complex.orthonormalBasisOneI.repr.symm (pole x (medialBranchOf z))
      threshold x ≤ rootFarArcSineMax hp x.property hproper q z →
      ∃ c ∈ child x.val, MedialFirstHitPath hp x.property hproper q (threshold x) z.val c
  level_spec : ∀ n, (medialStopLevel child root.val n).Finite ∧ medialStopLevel child root.val n ⊆ medialAxis P ∧
    RootFacingMedialAntichain P root.val (medialStopLevel child root.val n)
  finite_above : ∀ d > 0, ((⋃ n, medialStopLevel child root.val n) ∩ {z | d ≤ clearance P z}).Finite
  cuts : ↥(medialAxis P \ {root.val}) → Set Curve
  cuts_spec : ∀ c, IsDirectedMedialStopFamily hp c.property.1
    ⟨root.property,fun he => c.property.2 he.symm⟩ hproper α (cuts c)
  antichain_disjoint : ∀ S : Set ↥(medialAxis P \ {root.val}),
    RootFacingMedialAntichain P root.val (Subtype.val '' S) →
    (⋃ c ∈ S, cuts c).Pairwise (fun γ η => Disjoint (cutInterior γ) (cutInterior η))
  locally_finite : LocallyFinite (fun γ : ↥(⋃ c ∈ activeStopCenters P child root.val, cuts c) =>
    (Subtype.val : P → Plane) ⁻¹' cutInterior γ.val)
theorem JordanPolygon.exists_regular_stopping_tree {P : Set Plane} (hp : JordanPolygon P)
    (hproper : P ≠ univ) {lo hi α : ℝ} (hlo : 0 < lo) (hh : lo < hi)
    (hα : 0 < α) (hαπ : α < Real.pi/2) : Nonempty (RegularMedialStoppingTree hp hproper lo hi α) := by
  classical
  obtain ⟨r,hr,hrpair⟩ := hp.exists_two_contact_root hproper
  choose t ht hregular using fun (x : medialAxis P) Q => exists_regular_level hp x hproper Q hh
  obtain ⟨Q,child,hQ,hchild,hlevel⟩ := hp.exists_outward_stop_recursion_with hr hproper t
    (fun x q => hlo.trans (ht x q).1)
  have hs (x : medialAxis P) (c : Plane) (hc : c ∈ child x.val) := (hchild x).2.2.1 c hc
  have hchord (x : medialAxis P) (c : Plane) (hc : c ∈ child x.val) : ContactChordStep P lo 96 x.val c := by
    obtain ⟨a,ha,b,hb,hab,h⟩ := (hs x c hc).2.1
    exact ⟨a,ha,b,hb,hab,(mul_le_mul_of_nonneg_right (ht x (Q x)).1.le dist_nonneg).trans h⟩
  have hprev n y (hy : y ∈ medialStopLevel child r (n+1)) : ∃ c ∈ medialStopLevel child r n,
      c ≠ y ∧ y ∉ connectedComponentIn (medialAxis P \ {c}) r ∧ ContactChordStep P lo 96 c y := by
    obtain ⟨c,hc,hcy⟩ := mem_iUnion₂.mp hy
    let x : medialAxis P := ⟨c,(hlevel n).2.1 hc⟩
    have hout := (hs x y hcy).1
    exact ⟨c,hc,Ne.symm hout.1.2,hout.2,hchord x y hcy⟩
  obtain ⟨cuts,hcuts,hanti⟩ := hp.exists_common_directed_cut_choice hr hproper hα hαπ
  have haxis n := (hlevel n).2.1
  have hlev n := (hlevel n).2.2
  have hloc := hp.locallyFinite_recursive_level_centers hproper hr _ haxis hlev hlo hprev
  refine ⟨⟨⟨r,hr⟩,hrpair,Q,hQ,fun x => t x (Q x),fun x => ht x (Q x),child,?_,hlevel,
    fun _ hd => hp.finite_level_centers_above_clearance hr _ haxis hlev hlo hprev hd,
    cuts,hcuts,hanti,locallyFinite_activeStopCuts hp hproper hr child cuts hcuts hloc⟩⟩
  intro x
  refine ⟨(hchild x).1,?_,(hchild x).2.2.2⟩
  intro c hc
  obtain ⟨hout,_,hgen⟩ := hs x c hc
  obtain ⟨z,hz,he⟩ := hgen
  exact ⟨hout,hchord x c hc,he ▸ hregular x (Q x) z hz,⟨z,hz,he⟩⟩
theorem IsDirectedMedialStopFamily.unique_of_two_contacts {P : Set Plane} {hp : JordanPolygon P}
    {x r a b : Plane} {hx : x ∈ medialAxis P} {hr : r ∈ medialAxis P \ {x}}
    {hproper : P ≠ univ} {α : ℝ} {F : Set Curve}
    (h : IsDirectedMedialStopFamily hp hx hr hproper α F) (hpair : medialContacts P x = {a,b}) :
    ∃! γ : Curve, γ ∈ F := by
  obtain ⟨hbase,q,_,f,rfl,_⟩ := h
  obtain ⟨γ,hγ⟩ := hbase.2.1
  refine ⟨γ,hγ,?_⟩
  rintro η ⟨i,rfl⟩
  obtain ⟨j,hj⟩ := hγ
  apply Eq.trans _ hj
  apply congrArg f
  apply Subtype.ext
  have gapEq (p : boundedContactGaps (diskPoleCoordinate x q '' medialContacts P x)) :
      p.val = (min (diskPoleCoordinate x q a) (diskPoleCoordinate x q b),
        max (diskPoleCoordinate x q a) (diskPoleCoordinate x q b)) := by
    obtain ⟨hp₁,hp₂,hlt,_⟩ := p.property
    simp only [hpair,image_insert_eq,image_singleton,mem_insert_iff,mem_singleton_iff] at hp₁ hp₂
    rcases hp₁ with h₁|h₁ <;> rcases hp₂ with h₂|h₂ <;> rw [h₁,h₂] at hlt
    · exact (lt_irrefl _ hlt).elim
    · exact Prod.ext (h₁.trans (min_eq_left hlt.le).symm) (h₂.trans (max_eq_right hlt.le).symm)
    · exact Prod.ext (h₁.trans (min_eq_right hlt.le).symm) (h₂.trans (max_eq_left hlt.le).symm)
    · exact (lt_irrefl _ hlt).elim
  exact (gapEq i).trans (gapEq j).symm
theorem RegularMedialStoppingTree.unique_cut_at_active {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {lo hi α : ℝ} (T : RegularMedialStoppingTree hp hproper lo hi α)
    {c : ↥(medialAxis P \ {T.root.val})} (hc : c ∈ activeStopCenters P T.child T.root.val) :
    ∃! γ : Curve, γ ∈ T.cuts c := by
  obtain ⟨n,hn⟩ := hc
  obtain ⟨p,hp₀,hchild⟩ := mem_iUnion₂.mp hn
  obtain ⟨a,b,_,he⟩ := ((T.child_spec ⟨p,(T.level_spec n).2.1 hp₀⟩).2.1 c.val hchild).2.2.1
  exact (T.cuts_spec c).unique_of_two_contacts he
end
end Mo510489
end

-- === MOD: Mo510489.BishopActiveTopCut ===
section
namespace Mo510489
open Set Metric
open OMA.S_mo_510489 (Plane Curve)
noncomputable section
theorem IsBranchStopPole.notMem_closed_nearArc {P : Set Plane} (hp : JordanPolygon P)
    {x q : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (z : ↥(medialAxis P \ {x})) (h : IsBranchStopPole P x (medialBranchOf z).val q) :
    q ∉ closure (medialNearArc hp hx z.property hproper) := by
  have hq := h.1.2
  rw [← hp.iUnion_medialDisks] at hq
  obtain ⟨c,hc,hball⟩ := mem_iUnion₂.mp hq
  have hcx : c ≠ x := by
    rintro rfl
    exact (mem_ball.mp hball).ne (mem_sphere.mp h.1.1)
  let w : ↥(medialAxis P \ {x}) := ⟨c,hc,hcx⟩
  have hpc := mem_medialNearArc_of_mem_closedBall hp hx w.property hproper h.1.2 h.1.1
    (ball_subset_closedBall hball)
  have hdiff : z.val ∉ connectedComponentIn (medialAxis P \ {x}) c := by
    intro hz
    have hc' : c ∈ (medialBranchOf z).val := by
      change c ∈ connectedComponentIn (medialAxis P \ {x}) z.val
      rw [← connectedComponentIn_eq hz]
      exact mem_connectedComponentIn w.property
    exact h.2 w hc' (ball_subset_closedBall hball)
  exact disjoint_left.mp (hp.nearArc_disjoint_closure_other hx w.property z.property hproper hdiff) hpc
theorem RegularMedialStoppingTree.active_top_cut {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {lo hi α : ℝ} (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {c : ↥(medialAxis P \ {T.root.val})}
    (hc : c ∈ activeStopCenters P T.child T.root.val) (z : ↥(medialAxis P \ {c.val}))
    (hout : OutwardMedialStep P T.root.val c.val z.val) :
    let x : medialAxis P := ⟨c.val,c.property.1⟩
    let s := T.pole x (medialBranchOf z)
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∃ m ∈ sphere (e x.val) (clearance P x.val), ∃ δ ∈ Ioo 0 Real.pi,
      let f := supportCircleRotation (e x.val) m
      let g := fun t => (bishopMobius (e x.val) (e s) (f t)).re
      e '' medialNearArc hp x.property z.property hproper = f '' Ioo (-δ) δ ∧
        f (-δ) ∈ e '' medialContacts P x.val ∧ f δ ∈ e '' medialContacts P x.val ∧
        ∀ σ ∈ T.cuts c, cutInterior σ =
          cutInterior (planeBentCrosscut (e x.val) (e s) (g (-δ)) (g δ) α) := by
  intro x s e
  have hs := T.pole_spec x (medialBranchOf z)
  obtain ⟨m,hm,δ,hδ,hgap,ha,hb,γ,hγ,he⟩ := IsDirectedMedialStopFamily.exists_top_cut_in_branch_chart
    hp x.property (show T.root.val ∈ medialAxis P \ {c.val} from ⟨T.root.property,Ne.symm c.property.2⟩)
    z.property hproper hout.2 hs.1.1 (hs.notMem_closed_nearArc hp x.property hproper z) hα hαπ (T.cuts_spec c)
  obtain ⟨η,_,huniq⟩ := T.unique_cut_at_active hc
  refine ⟨m,hm,δ,hδ,hgap,ha,hb,?_⟩
  intro σ hσ
  rwa [(huniq σ hσ).trans (huniq γ hγ).symm]
end
end Mo510489
end

-- === MOD: Mo510489.BishopTransformedCut ===
section
namespace Mo510489
open Set Metric Complex
open OMA.S_mo_510489
open scoped ComplexConjugate
noncomputable section
private theorem sphere_or_segment_of_inverted_circle {u g : ℝ → ℂ} {A p G L : ℂ} {r : ℝ}
    (hr : 0 < r) (hL : L ≠ 0) (hc : ContinuousOn g interval) (hi : InjOn g interval)
    (hu : MapsTo u interval (sphere A r)) (hmiss : ∀ t ∈ interval, u t ≠ p)
    (hformula : ∀ t ∈ interval, g t = G+L/(u t-p)) :
    (∃ c : ℂ, ∃ R > 0, MapsTo g interval (sphere c R)) ∨
      MapsTo g interval (segment ℝ (g 0) (g 1)) := by
  let B := A-p
  let Δ := ‖B‖^2-r^2
  have hB {t : ℝ} (ht : t ∈ interval) : ‖(u t-p)-B‖ = r := by
    rw [show (u t-p)-B = u t-A by dsimp [B]; abel,← dist_eq_norm]
    exact mem_sphere.mp (hu ht)
  by_cases hz : Δ = 0
  · right
    have he : ‖B‖^2 = r^2 := sub_eq_zero.mp hz
    have hn : B ≠ 0 := by
      rintro h
      rw [h,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)] at he
      exact (sq_pos_of_pos hr).ne' he.symm
    apply mapsTo_segment_of_constant_re (k := B/L) (c := (B/L*G).re+1/2) (div_ne_zero hn hL) hc hi
    intro t ht
    have hne := sub_ne_zero.mpr (hmiss t ht)
    have hhalf := re_div_eq_half_of_circle_through_zero hne (by rw [hB ht,he])
    rw [hformula t ht,show B/L*(G+L/(u t-p)) = B/L*G+B/(u t-p) by field_simp [hL,hne],
      Complex.add_re,hhalf]
  · left
    refine ⟨G+L*(conj B/(Δ : ℂ)),‖L‖*(r/|Δ|),
      mul_pos (norm_pos_iff.mpr hL) (div_pos hr (abs_pos.mpr hz)),?_⟩
    intro t ht
    have hn := norm_inv_sub_circleCenter hr.le (sub_ne_zero.mpr (hmiss t ht)) (hB ht) hz
    rw [mem_sphere,dist_eq_norm,hformula t ht,
      show G+L/(u t-p)-(G+L*(conj B/(Δ : ℂ))) = L*((u t-p)⁻¹-conj B/(Δ : ℂ)) by
        rw [div_eq_mul_inv L]; ring,norm_mul,hn]
theorem bentCut_in_ancestor_chart_mapsTo_sphere_or_segment {x q X Q : ℂ} {a b α : ℝ}
    (hq : q ≠ x) (hQ : Q ≠ X) (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi/2) :
    let u := halfPlaneBentArc a b α
    let z := fun t => bishopMobiusInverse x q (u t)
    let g := fun t => bishopMobius X Q (z t)
    (∀ t ∈ interval, z t ≠ Q) →
    (∃ c : ℂ, ∃ R > 0, MapsTo g interval (sphere c R)) ∨
      MapsTo g interval (segment ℝ (g 0) (g 1)) := by
  intro u z g hmiss
  let K := 2*I*(Q-X)
  let C := 2*I*(q-x)
  let A := halfPlaneArcCenter a b α
  let r := arcRadius a b α
  have hC : C ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (sub_ne_zero.mpr hq)
  have hK : K ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (sub_ne_zero.mpr hQ)
  have hr := arcRadius_pos hab hα hαπ
  have hus : MapsTo u interval (sphere A r) := fun t _ => halfPlaneBentArc_mem_sphere a b α t hr.le
  obtain ⟨hzc,hzi⟩ := inverse_halfPlaneBentArc_regular hq hab hα hαπ
  have hgc : ContinuousOn g interval := fun t ht =>
    ContinuousAt.comp_continuousWithinAt (f := z) (hasDerivAt_bishopMobius (x := X) (hmiss t ht)).continuousAt
      (hzc t ht)
  have hgi : InjOn g interval := by
    intro t ht s hs he
    have hh := congrArg (bishopMobiusInverse X Q) he
    change bishopMobiusInverse X Q (bishopMobius X Q (z t)) = bishopMobiusInverse X Q (bishopMobius X Q (z s)) at hh
    rw [bishopMobiusInverse_bishopMobius hQ (hmiss t ht),bishopMobiusInverse_bishopMobius hQ (hmiss s hs)] at hh
    exact hzi ht hs hh
  have hden (t : ℝ) (ht : t ∈ interval) : u t+I ≠ 0 := by
    intro he
    have hh := halfPlaneBentArc_im_nonneg hab hα hαπ ht
    change 0 ≤ (u t).im at hh
    rw [eq_neg_of_add_eq_zero_left he] at hh
    norm_num at hh
  have hbase (t : ℝ) (ht : t ∈ interval) : g t = -I-K/(q-C/(u t+I)-Q) := by
    change bishopMobius X Q (z t) = _
    rw [bishopMobius_eq_inv (hmiss t ht),div_eq_mul_inv K]
    rfl
  by_cases heq : q = Q
  · let k := K/C
    have hk : k ≠ 0 := div_ne_zero hK hC
    have hform (t : ℝ) (ht : t ∈ interval) : g t = -I+k*(u t+I) := by
      rw [hbase t ht,← heq]
      change -I-K/(q-C/(u t+I)-q) = -I+K/C*(u t+I)
      rw [show q-C/(u t+I)-q = -(C/(u t+I)) by abel]
      field_simp [hden t ht,hC]
      ring
    left
    refine ⟨-I+k*(A+I),‖k‖*r,mul_pos (norm_pos_iff.mpr hk) hr,?_⟩
    intro t ht
    have hu : ‖u t-A‖ = r := by rw [← dist_eq_norm]; exact mem_sphere.mp (hus ht)
    rw [mem_sphere,dist_eq_norm,hform t ht,show -I+k*(u t+I)-(-I+k*(A+I)) = k*(u t-A) by ring,
      norm_mul,hu]
  · let d := q-Q
    let p := C/d-I
    let G := -I-K/d
    let L := -K*C/d^2
    have hd : d ≠ 0 := sub_ne_zero.mpr heq
    have hL : L ≠ 0 := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hK) hC) (pow_ne_zero _ hd)
    have hdiff (t : ℝ) (ht : t ∈ interval) : d*(u t+I)-C ≠ 0 := by
      intro he
      apply hmiss t ht
      change q-C/(u t+I) = Q
      field_simp [hden t ht]
      dsimp only [d] at he
      linear_combination he
    have hup (t : ℝ) (ht : t ∈ interval) : u t ≠ p := by
      intro he; apply hdiff t ht
      rw [he]
      dsimp only [p]
      field_simp [hd]
      ring
    apply sphere_or_segment_of_inverted_circle (G := G) hr hL hgc hgi hus hup
    intro t ht
    rw [hbase t ht]
    have he : q-C/(u t+I)-Q = (d*(u t+I)-C)/(u t+I) := by
      dsimp only [d]; field_simp [hden t ht]; ring
    have he' : u t-p = (d*(u t+I)-C)/d := by dsimp only [p]; field_simp [hd]; ring
    rw [he,he']
    dsimp only [G,L]
    field_simp [hd,hdiff t ht,hden t ht]
    ring
theorem exists_smaller_crossing_angle_of_upper_contact {C z w : ℂ} {r α : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hz : z ∈ sphere C r) (hw : w ∈ sphere C r) (hvisible : 0 < w.im)
    (hbelow : z.im ≤ 0) (hupper : C.im ≤ z.im)
    (hslope : |(z-C).re| < r*Real.sin α) :
    ∃ a b β : ℝ, a < b ∧ 0 < β ∧ β < α ∧ halfPlaneArcCenter a b β = C ∧ arcRadius a b β = r := by
  have hz' : ‖z-C‖ = r := by rw [← dist_eq_norm]; exact mem_sphere.mp hz
  have hw' : ‖w-C‖ = r := by rw [← dist_eq_norm]; exact mem_sphere.mp hw
  have hcos := Real.cos_pos_of_mem_Ioo (show α ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith [Real.pi_pos],hαπ⟩)
  have hle := (le_abs_self (w-C).im).trans ((Complex.abs_im_le_norm (w-C)).trans_eq hw')
  rw [Complex.sub_im] at hle
  have hsin := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have hs2 := (sq_lt_sq₀ (abs_nonneg (z-C).re) (mul_pos hr hsin).le).mpr hslope
  rw [sq_abs,mul_pow] at hs2
  have hn : (z-C).re^2+(z-C).im^2 = r^2 := by
    rw [pow_two,pow_two,← normSq_apply,← Complex.sq_norm,hz']
  have htrig := Real.sin_sq_add_cos_sq α
  have htrig' : r^2*Real.sin α^2+r^2*Real.cos α^2 = r^2 := by
    linear_combination r^2*htrig
  have hv : r*Real.cos α < z.im-C.im := by
    apply (sq_lt_sq₀ (mul_pos hr hcos).le (sub_nonneg.mpr hupper)).mp
    rw [mul_pow]; rw [Complex.sub_im] at hn
    linarith
  let u := -C.im/r
  have hcu : Real.cos α < u := (lt_div_iff₀ hr).mpr (by linarith [mul_comm r (Real.cos α)])
  have hu : u < 1 := (div_lt_iff₀ hr).mpr (by linarith)
  let β := Real.arccos u
  have hβ : 0 < β := Real.arccos_pos.mpr hu
  have hβα : β < α := by
    have h := Real.arccos_lt_arccos (Real.neg_one_le_cos α) hcu hu.le
    rwa [Real.arccos_cos hα.le (by linarith [Real.pi_pos])] at h
  have hβcos : Real.cos β = u := Real.cos_arccos ((Real.neg_one_le_cos α).trans hcu.le) hu.le
  have hβsin := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith [Real.pi_pos])
  let a := C.re-r*Real.sin β
  let b := C.re+r*Real.sin β
  have hrad : arcRadius a b β = r := by dsimp [arcRadius,a,b]; field_simp [hβsin.ne']; ring
  refine ⟨a,b,β,by dsimp [a,b]; linarith [mul_pos hr hβsin],hβ,hβα,?_,hrad⟩
  apply Complex.ext
  · change (a+b)/2 = C.re
    dsimp [a,b]; ring
  · change -(arcRadius a b β*Real.cos β) = C.im
    rw [hrad,hβcos]
    dsimp [u]; field_simp [hr.ne']
theorem circular_tangent_sine_eq {g : ℝ → ℂ} {C v : ℂ} {r t : ℝ}
    (hr : 0 < r) (hv : v ≠ 0) (hs : MapsTo g interval (sphere C r))
    (ht : t ∈ interval) (hd : HasDerivAt g v t) :
    |v.im|/‖v‖ = |(g t-C).re|/r := by
  let p := g t-C
  let H := fun s : ℝ => (g s-C).re^2+(g s-C).im^2
  have he (s : ℝ) (hs' : s ∈ interval) : H s = r^2 := by
    change (g s-C).re^2+(g s-C).im^2 = r^2
    rw [pow_two,pow_two,← Complex.normSq_apply,← Complex.sq_norm,← dist_eq_norm,mem_sphere.mp (hs hs')]
  have hre : HasDerivAt (fun s => (g s-C).re) v.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd.sub_const C)
  have him : HasDerivAt (fun s => (g s-C).im) v.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd.sub_const C)
  have hD : HasDerivAt H (2*(p.re*v.re+p.im*v.im)) t := by
    convert! (hre.pow 2).add (him.pow 2) using 1
    dsimp [p]; ring
  have h₀ : HasDerivWithinAt H 0 interval t :=
    (hasDerivWithinAt_const t interval (r^2)).congr_of_mem he ht
  have horth := (hD.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one t ht)).symm.trans
    (h₀.derivWithin (uniqueDiffOn_Icc_zero_one t ht))
  have hor : p.re*v.re+p.im*v.im = 0 := by linarith only [horth]
  have hnorm : p.re^2+p.im^2 = r^2 := he t ht
  have hvnorm : ‖v‖^2 = v.re^2+v.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
  apply (div_eq_div_iff (norm_ne_zero_iff.mpr hv) hr.ne').mpr
  apply (sq_eq_sq₀ (mul_nonneg (abs_nonneg _) hr.le) (mul_nonneg (abs_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow,mul_pow,sq_abs,sq_abs,← hnorm,hvnorm]
  change v.im^2*(p.re^2+p.im^2) = p.re^2*(v.re^2+v.im^2)
  linear_combination (p.im*v.im-p.re*v.re)*hor
theorem im_nonpos_of_mapsTo_segment {g : ℝ → ℂ} (h₀ : (g 0).im ≤ 0) (h₁ : (g 1).im ≤ 0)
    (hs : MapsTo g interval (segment ℝ (g 0) (g 1))) :
    ∀ t ∈ interval, (g t).im ≤ 0 := by
  have hconv : Convex ℝ {z : ℂ | z.im ≤ 0} := convex_halfSpace_le Complex.imCLM.toLinearMap.isLinear 0
  exact fun _ ht => hconv.segment_subset h₀ h₁ (hs ht)
end
end Mo510489
end

-- === MOD: Mo510489.BishopUncutSubtree ===
section
namespace Mo510489
open Set Metric Filter Complex
open scoped Topology NNReal
open OMA.S_mo_510489 (Plane Curve)
noncomputable section
theorem JordanPolygon.medial_path_image_eq_walkImage {P : Set Plane} (hp : JordanPolygon P)
    {E : EmbeddedArcGraph (closure (medialAxis P))} (htree : E.graph.IsTree)
    {r z : E.Vertex} (hr : r.val ∈ medialAxis P) {p : E.graph.Walk r z} (hpw : p.IsPath)
    {a b : ℝ} (hab : a ≤ b) {g : Curve} (hc : ContinuousOn g (Icc a b)) (hi : InjOn g (Icc a b))
    (hM : MapsTo g (Icc a b) (medialAxis P)) (h₀ : g a = r.val) (h₁ : g b = z.val) :
    g '' Icc a b = E.walkImage p := by
  let T := E.walkImage p
  have hsub : T ⊆ g '' Icc a b := by
    intro w hw
    by_cases he : r.val = w
    · exact ⟨a,⟨le_rfl,hab⟩,h₀.trans he⟩
    by_contra hn
    have hs : g '' Icc a b ⊆ medialAxis P \ {w} := fun v hv =>
      ⟨hM.image_subset hv,fun (h : v = w) => hn (h ▸ hv)⟩
    apply E.walkImage_point_separates subset_closure htree
      (fun _ h => hp.no_sphereHomeomorph_subset_closure_medialAxis h) hr hpw hw he
    exact (isPreconnected_Icc.image g hc).subset_connectedComponentIn
      ⟨a,⟨le_rfl,hab⟩,h₀⟩ hs ⟨b,⟨hab,le_rfl⟩,h₁⟩
  refine subset_antisymm ?_ hsub
  rintro _ ⟨t,ht,rfl⟩
  let L := g '' Icc a t
  let R := g '' Icc t b
  have hl : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hu : Icc t b ⊆ Icc a b := Icc_subset_Icc_left ht.1
  have hcL : IsClosed L := (isCompact_Icc.image_of_continuousOn (hc.mono hl)).isClosed
  have hcR : IsClosed R := (isCompact_Icc.image_of_continuousOn (hc.mono hu)).isClosed
  have hcov : T ⊆ L ∪ R := by
    intro w hw
    obtain ⟨u,hu',rfl⟩ := hsub hw
    rcases le_total u t with h | h
    · exact Or.inl ⟨u,⟨hu'.1,h⟩,rfl⟩
    · exact Or.inr ⟨u,⟨h,hu'.2⟩,rfl⟩
  have hconn := (E.isPathConnected_walkImage p).isConnected.isPreconnected
  obtain ⟨w,hw,⟨u,hu',he⟩,⟨v,hv',he'⟩⟩ := isPreconnected_closed_iff.mp hconn L R hcL hcR hcov
    ⟨r.val,E.vertex_mem_walkImage p.start_mem_support,a,⟨le_rfl,ht.1⟩,h₀⟩
    ⟨z.val,E.vertex_mem_walkImage p.end_mem_support,b,⟨ht.2,le_rfl⟩,h₁⟩
  have huv : u = v := hi (hl hu') (hu hv') (he.trans he'.symm)
  have hut : u = t := le_antisymm hu'.2 (huv ▸ hv'.1)
  exact hut ▸ he.symm ▸ hw
theorem MedialFirstHitPath.separates {P : Set Plane} {hp : JordanPolygon P}
    {x z c : Plane} {hx : x ∈ medialAxis P} {hproper : P ≠ univ} {q : ℂ} {κ : ℝ}
    (hh : MedialFirstHitPath hp hx hproper q κ z c) :
    z ∉ connectedComponentIn (medialAxis P \ {c}) x := by
  classical
  obtain ⟨n,g,t,hn,ht,h₀,h₁,hc,hcont,hm,hi,_⟩ := hh
  have hN : 0 ≤ (n:ℝ) := by positivity
  have hz : z ∈ medialAxis P := h₁ ▸ hm ⟨hN,le_rfl⟩
  obtain ⟨E,hE,_,hV,_⟩ := hp.exists_medialAxis_tree {x,z}
  let r : E.Vertex := ⟨x,hV _ (by simp) hx⟩
  let v : E.Vertex := ⟨z,hV _ (by simp) hz⟩
  obtain ⟨p,hp'⟩ := hE.connected.exists_isPath r v
  have himg := hp.medial_path_image_eq_walkImage hE (r := r) (z := v) hx hp' hN hcont hi hm h₀ h₁
  have hcW : c ∈ E.walkImage p := himg ▸ mem_image_of_mem g (mem_Icc_of_Ioc ht) |> fun h => hc ▸ h
  have hne : x ≠ c := fun he => ht.1.ne (hi ⟨le_rfl,hN⟩ (mem_Icc_of_Ioc ht) (h₀.trans (he.trans hc.symm)))
  exact E.walkImage_point_separates subset_closure hE
    (fun _ h => hp.no_sphereHomeomorph_subset_closure_medialAxis h) hx hp' hcW hne
public def uncutMedialSubtree (P : Set Plane) (x : Plane) (children : Set Plane) : Set Plane :=
  connectedComponentIn (medialAxis P \ children) x
theorem below_threshold_on_uncut_subtree {P : Set Plane} (hp : JordanPolygon P)
    {x r : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (Q : ↥(medialBranches P x) → Plane) (children : Set Plane) {κ : ℝ}
    (hhit : ∀ z : ↥(medialAxis P \ {x}), OutwardMedialStep P r x z.val →
      let q := Complex.orthonormalBasisOneI.repr.symm (Q (medialBranchOf z))
      κ ≤ rootFarArcSineMax hp hx hproper q z → ∃ c ∈ children, MedialFirstHitPath hp hx hproper q κ z.val c)
    {z : ↥(medialAxis P \ {x})} (hz : OutwardMedialStep P r x z.val)
    (huncut : z.val ∈ uncutMedialSubtree P x children) :
    rootFarArcSineMax hp hx hproper (Complex.orthonormalBasisOneI.repr.symm (Q (medialBranchOf z))) z < κ := by
  by_contra! h
  obtain ⟨c,hc,hpath⟩ := hhit z hz h
  exact hpath.separates (connectedComponentIn_mono x
    (sdiff_subset_sdiff_right (singleton_subset_iff.mpr hc)) huncut)
theorem farArc_tangent_le_max {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (q : ℂ)
    (z : ↥(medialAxis P \ {x})) {w : Plane} (hw : w ∈ rootMedialFarArc hp hx hproper z) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    bishopTangentSine (e x) q (e w) (Complex.I * (e w - e z.val)) ≤ rootFarArcSineMax hp hx hproper q z := by
  intro e
  let f w := bishopTangentSine (e x) q (e w) (Complex.I * (e w - e z.val))
  exact le_csSup (show BddAbove (f '' rootMedialFarArc hp hx hproper z) from
    ⟨1,by rintro _ ⟨w,_,rfl⟩; exact (bishopTangentSine_mem_Icc ..).2⟩) (mem_image_of_mem f hw)
theorem contact_mem_rootMedialFarArc {P : Set Plane} (hp : JordanPolygon P) {x : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (z : ↥(medialAxis P \ {x}))
    {w : Plane} (hw : w ∈ medialContacts P z.val) : w ∈ rootMedialFarArc hp hx hproper z := by
  refine ⟨hw.2,?_⟩
  intro hn
  obtain ⟨v,_,hv⟩ := medialNearArc_spec hp z.property.1
    (show x ∈ medialAxis P \ {z.val} from ⟨hx,Ne.symm z.property.2⟩) hproper
  obtain ⟨⟨a,_,hN⟩,_⟩ := overlapNearArc_spec hp.1 hproper z.property.1 v
  rw [← hv,hN] at hn
  exact (connectedComponentIn_subset _ _ hn).2 hw
theorem normalized_closed_disk_bound {P : Set Plane} (hp : JordanPolygon P) {x q : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (hq : q ∈ sphere x (clearance P x))
    (z : ↥(medialAxis P \ {x})) (hsafe : q ∉ closedBall z.val (clearance P z.val))
    {κ : ℝ} (hbelow : rootFarArcSineMax hp hx hproper (Complex.orthonormalBasisOneI.repr.symm q) z ≤ κ) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let F := bishopMobius (e x) (e q)
    let c := bishopDiskCenter (e x) (e q) (e z.val) (clearance P z.val)
    let R := bishopDiskRadius (e x) (e q) (e z.val) (clearance P z.val)
    0 < R ∧ F '' (e '' ball z.val (clearance P z.val)) = ball c R ∧
      ∀ w ∈ rootMedialFarArc hp hx hproper z, F (e w) ∈ sphere c R ∧ |(F (e w) - c).re| ≤ κ * R := by
  intro e F c R
  have hqx : e q ≠ e x := fun he => (clearance_pos hp.1 hproper hx.1).ne'
    ((mem_sphere.mp hq).symm.trans (dist_eq_zero.mpr (e.injective he)))
  have hr := clearance_pos hp.1 hproper z.property.1.1
  have hdist : clearance P z.val < ‖e z.val - e q‖ := by
    rw [← dist_eq_norm,e.isometry.dist_eq,dist_comm]
    exact lt_of_not_ge fun h => hsafe (mem_closedBall.mpr h)
  have hΔ : 0 < diskPolePower (e q) (e z.val) (clearance P z.val) :=
    sub_pos.mpr ((sq_lt_sq₀ hr.le (norm_nonneg _)).mpr hdist)
  have hR : 0 < R := div_pos (mul_pos (mul_pos (by norm_num) (norm_pos_iff.mpr (sub_ne_zero.mpr hqx))) hr) hΔ
  refine ⟨hR, ?_, ?_⟩
  · rw [e.image_ball]
    exact bishopMobius_image_disk hqx hr hΔ
  · intro w hw
    have hwS : e w ∈ sphere (e z.val) (clearance P z.val) := by
      rw [mem_sphere,e.isometry.dist_eq]
      exact mem_sphere.mp hw.1
    have h := (farArc_tangent_le_max hp hx hproper (e q) z hw).trans hbelow
    rw [bishopTangentSine_of_transformed_circle hr hΔ hwS] at h
    exact ⟨bishopMobius_mem_transformed_sphere hr.le hΔ hwS,(div_le_iff₀ hR).mp h⟩
theorem normalized_uncut_disk {P : Set Plane} (hp : JordanPolygon P) {x q : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (hq : q ∈ sphere x (clearance P x))
    (z : ↥(medialAxis P \ {x})) (hsafe : q ∉ closedBall z.val (clearance P z.val))
    {κ : ℝ} (hbelow : rootFarArcSineMax hp hx hproper (Complex.orthonormalBasisOneI.repr.symm q) z < κ) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let F := bishopMobius (e x) (e q)
    let c := bishopDiskCenter (e x) (e q) (e z.val) (clearance P z.val)
    let R := bishopDiskRadius (e x) (e q) (e z.val) (clearance P z.val)
    0 < R ∧ F '' (e '' ball z.val (clearance P z.val)) = ball c R ∧
      ∀ w ∈ rootMedialFarArc hp hx hproper z, F (e w) ∈ sphere c R ∧ |(F (e w) - c).re| < κ * R := by
  obtain ⟨hR,hD,hb⟩ := normalized_closed_disk_bound hp hx hproper hq z hsafe le_rfl
  exact ⟨hR,hD,fun w hw => ⟨(hb w hw).1,(hb w hw).2.trans_lt (mul_lt_mul_of_pos_right hbelow hR)⟩⟩
theorem isPreconnected_rootMedialFarArc {P : Set Plane} (hp : JordanPolygon P) {x : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (z : ↥(medialAxis P \ {x})) :
    IsPreconnected (rootMedialFarArc hp hx hproper z) := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let y := e z.val
  let r := clearance P z.val
  have hr : 0 < r := clearance_pos hp.1 hproper z.property.1.1
  have hx' : x ∈ medialAxis P \ {z.val} := ⟨hx,Ne.symm z.property.2⟩
  obtain ⟨m,hm,δ,hδ,hnear,_,_,_,_⟩ := exists_medialNearArc_rotation hp z.property.1 hx' hproper
  let f := supportCircleRotation y m
  let A := Icc (-Real.pi) (-δ)
  let B := Icc δ Real.pi
  have hfc : Continuous f := by
    change Continuous (fun t : ℝ => supportCircleRotation y m t)
    simp only [supportCircleRotation_apply]
    fun_prop
  have hrad : ‖m - y‖ = r := (dist_eq_norm m y).symm.trans (mem_sphere.mp hm)
  have hne : m - y ≠ 0 := norm_ne_zero_iff.mp (hrad ▸ hr.ne')
  have hfs (t : ℝ) : f t ∈ sphere y r := by
    rw [mem_sphere,dist_eq_norm]
    change ‖supportCircleRotation y m t - y‖ = r
    simp [supportCircleRotation_apply,Complex.norm_exp,hrad]
  have hcos {s t : ℝ} (h : f s = f t) : Real.cos s = Real.cos t := by
    change supportCircleRotation y m s = supportCircleRotation y m t at h
    simp only [supportCircleRotation_apply,add_right_inj] at h
    have he := mul_left_cancel₀ hne h
    simpa using congrArg Complex.re he
  have hfar (t : ℝ) (ht : t ∈ A ∪ B) : f t ∉ f '' Ioo (-δ) δ := by
    rintro ⟨s,hs,he⟩
    have hs' : |s| < δ := abs_lt.mpr hs
    have ht' : δ ≤ |t| ∧ |t| ≤ Real.pi := by
      rcases ht with ht | ht
      · rw [abs_of_nonpos (ht.2.trans (neg_nonpos.mpr hδ.1.le))]
        exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
      · rw [abs_of_nonneg (hδ.1.le.trans ht.1)]
        exact ht
    have hlt := Real.strictAntiOn_cos
      ⟨abs_nonneg s,hs'.le.trans hδ.2.le⟩ ⟨abs_nonneg t,ht'.2⟩ (hs'.trans_le ht'.1)
    rw [Real.cos_abs,Real.cos_abs,hcos he] at hlt
    exact hlt.false
  have hF : e '' rootMedialFarArc hp hx hproper z = f '' A ∪ f '' B := by
    change e '' (sphere z.val r \ medialNearArc hp z.property.1 hx' hproper) = _
    rw [image_sdiff e.injective,e.image_sphere,hnear,← image_union]
    apply subset_antisymm
    · rintro w ⟨hw,hn⟩
      let a := y - (m-y)
      have ha : a ∈ sphere y r := antipodal_mem_supportCircle hm
      let t := contactAngle y a w
      have ht : t ∈ Icc (-Real.pi) Real.pi := ⟨(neg_pi_lt_arg _).le,arg_le_pi _⟩
      have he : f t = w := anglePoint_contactAngle hr ha hw
      by_cases htlo : t ≤ -δ
      · exact ⟨t,Or.inl ⟨ht.1,htlo⟩,he⟩
      by_cases hthi : δ ≤ t
      · exact ⟨t,Or.inr ⟨hthi,ht.2⟩,he⟩
      exact (hn ⟨t,⟨lt_of_not_ge htlo,lt_of_not_ge hthi⟩,he⟩).elim
    · rintro _ ⟨t,ht,rfl⟩
      exact ⟨hfs t,hfar t ht⟩
  have hend : f (-Real.pi) = f Real.pi := by
    simp [f,supportCircleRotation_apply,Complex.exp_neg,Complex.exp_pi_mul_I]
  have hpF : IsPreconnected (e '' rootMedialFarArc hp hx hproper z) := by
    rw [hF]
    exact (isPreconnected_Icc.image f hfc.continuousOn).union (f Real.pi)
      ⟨-Real.pi,⟨le_rfl,neg_le_neg hδ.2.le⟩,hend⟩ ⟨Real.pi,⟨hδ.2.le,le_rfl⟩,rfl⟩
      (isPreconnected_Icc.image f hfc.continuousOn)
  simpa only [← image_comp,e.symm_comp_self,image_id] using hpF.image e.symm e.symm.continuous.continuousOn
theorem circle_strip_chord_slope {A : Set ℂ} {c : ℂ} {R κ : ℝ}
    (hR : 0 < R) (hκ : κ ≤ 1/2) (hA : IsPreconnected A)
    (hbound : ∀ w ∈ A, w ∈ sphere c R ∧ |(w-c).re| ≤ κ*R) :
    ∀ u ∈ A, ∀ v ∈ A, |(u-v).im| ≤ 2*κ*|(u-v).re| := by
  let X (w : ℂ) := (w-c).re
  let Y (w : ℂ) := (w-c).im
  have hcircle {w : ℂ} (hw : w ∈ A) : X w ^ 2 + Y w ^ 2 = R ^ 2 := by
    have hn := congrArg (fun s : ℝ => s ^ 2) (mem_sphere.mp (hbound w hw).1)
    rw [dist_eq_norm] at hn
    change ‖w-c‖ ^ 2 = R ^ 2 at hn
    rw [Complex.sq_norm,Complex.normSq_apply] at hn
    simpa only [pow_two,X,Y] using hn
  have hmag {w : ℂ} (hw : w ∈ A) : R / 2 ≤ |Y w| := by
    have hx : |X w| ≤ R/2 := ((hbound w hw).2).trans
      (by linarith only [mul_le_mul_of_nonneg_right hκ hR.le])
    by_contra! hy
    have Hx := (sq_le_sq₀ (abs_nonneg (X w)) (half_pos hR).le).mpr hx
    have Hy := (sq_lt_sq₀ (abs_nonneg (Y w)) (half_pos hR).le).mpr hy
    rw [sq_abs] at Hx Hy
    nlinarith only [Hx,Hy,hcircle hw,sq_nonneg R]
  have hY : IsPreconnected (Y '' A) := hA.image _ (Complex.continuous_im.comp
    (continuous_id.sub continuous_const)).continuousOn
  have hno : (0 : ℝ) ∉ Y '' A := by
    rintro ⟨w,hw,he⟩
    have h := hmag hw
    rw [he,abs_zero] at h
    linarith
  have hsame {u v : ℂ} (hu : u ∈ A) (hv : v ∈ A) (h : 0 ≤ Y u) : 0 ≤ Y v := by
    by_contra! hn
    exact hno (hY.ordConnected.out (mem_image_of_mem _ hv) (mem_image_of_mem _ hu) ⟨hn.le,h⟩)
  intro u hu v hv
  have hys : R ≤ |Y u+Y v| := by
    have ha := hmag hu
    have hb := hmag hv
    by_cases h : 0 ≤ Y u
    · have h' := hsame hu hv h
      rw [abs_of_nonneg h] at ha
      rw [abs_of_nonneg h'] at hb
      rw [abs_of_nonneg (add_nonneg h h')]
      linarith
    · have h' : Y v ≤ 0 := le_of_not_ge fun hv' => h (hsame hv hu hv')
      have h'' := le_of_not_ge h
      rw [abs_of_nonpos h''] at ha
      rw [abs_of_nonpos h'] at hb
      rw [abs_of_nonpos (add_nonpos h'' h')]
      linarith
  have hxs : |X u + X v| ≤ 2*κ*R := (abs_add_le _ _).trans
    (by linarith only [(hbound u hu).2,(hbound v hv).2])
  have he : (Y u-Y v)*(Y u+Y v) = -((X u-X v)*(X u+X v)) := by
    nlinarith only [hcircle hu,hcircle hv]
  have ha := congrArg abs he
  simp only [abs_neg,abs_mul] at ha
  have hle : |Y u-Y v| * R ≤ (2*κ*|X u-X v|)*R := calc
    _ ≤ |Y u-Y v| * |Y u+Y v| := mul_le_mul_of_nonneg_left hys (abs_nonneg _)
    _ = _ := ha
    _ ≤ |X u-X v| * (2*κ*R) := mul_le_mul_of_nonneg_left hxs (abs_nonneg _)
    _ = _ := by ring
  simpa [X,Y,Complex.sub_re,Complex.sub_im] using le_of_mul_le_mul_right hle hR
theorem normalized_farArc_chord_slope {P : Set Plane} (hp : JordanPolygon P) {x q : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (hq : q ∈ sphere x (clearance P x))
    (z : ↥(medialAxis P \ {x})) (hsafe : q ∉ closedBall z.val (clearance P z.val))
    {κ : ℝ} (hκ : κ ≤ 1/2)
    (hbelow : rootFarArcSineMax hp hx hproper (Complex.orthonormalBasisOneI.repr.symm q) z ≤ κ) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let F w := bishopMobius (e x) (e q) (e w)
    ∀ u ∈ rootMedialFarArc hp hx hproper z, ∀ v ∈ rootMedialFarArc hp hx hproper z,
      |(F u - F v).im| ≤ 2*κ*|(F u - F v).re| := by
  intro e F
  obtain ⟨hR,_,hbound⟩ := normalized_closed_disk_bound hp hx hproper hq z hsafe hbelow
  have hc : ContinuousOn F (rootMedialFarArc hp hx hproper z) := by
    intro w hw
    have hne : e w ≠ e q := fun h => hsafe (e.injective h ▸ sphere_subset_closedBall hw.1)
    exact ((hasDerivAt_bishopMobius hne).continuousAt.comp e.continuous.continuousAt).continuousWithinAt
  have hpre := (isPreconnected_rootMedialFarArc hp hx hproper z).image F hc
  intro u hu v hv
  exact circle_strip_chord_slope hR hκ hpre
    (by rintro _ ⟨w,hw,rfl⟩; exact hbound w hw)
    _ (mem_image_of_mem _ hu) _ (mem_image_of_mem _ hv)
theorem exists_graph_of_chord_slope {A : Set ℂ} (hc : IsCompact A) (hn : A.Nonempty)
    (hp : IsPreconnected A) {L : ℝ≥0}
    (hslope : ∀ u ∈ A, ∀ v ∈ A, |(u-v).im| ≤ L*|(u-v).re|) :
    ∃ l u : ℝ, l ≤ u ∧ ∃ h : ℝ → ℝ, LipschitzOnWith L h (Icc l u) ∧
      A = (fun t => (⟨t,h t⟩ : ℂ)) '' Icc l u := by
  classical
  let B := Complex.re '' A
  have hB : IsCompact B := hc.image Complex.continuous_re
  have hpre : IsPreconnected B := hp.image _ Complex.continuous_re.continuousOn
  obtain ⟨l,hl⟩ := hB.exists_isLeast (hn.image _)
  obtain ⟨u,hu⟩ := hB.exists_isGreatest (hn.image _)
  have hI : B = Icc l u := subset_antisymm (fun _ h => ⟨hl.2 h,hu.2 h⟩) (hpre.ordConnected.out hl.1 hu.1)
  let w (t : ℝ) := if ht : t ∈ B then Classical.choose ht else (0 : ℂ)
  have hval {t : ℝ} (ht : t ∈ B) : w t ∈ A ∧ (w t).re = t := by
    dsimp only [w]
    rw [dif_pos ht]
    exact Classical.choose_spec ht
  let h (t : ℝ) := (w t).im
  refine ⟨l,u,hl.2 hu.1,h, LipschitzOnWith.of_dist_le_mul ?_, ?_⟩
  · intro s hs t ht
    obtain ⟨hsA,hsr⟩ := hval (hI.symm ▸ hs)
    obtain ⟨htA,htr⟩ := hval (hI.symm ▸ ht)
    simpa only [h,Real.dist_eq,Complex.sub_im,Complex.sub_re,hsr,htr] using hslope _ hsA _ htA
  · apply subset_antisymm
    · intro z hz
      have hzr : z.re ∈ B := ⟨z,hz,rfl⟩
      obtain ⟨hw,hr⟩ := hval hzr
      have hh := hslope _ hw z hz
      simp only [Complex.sub_im,Complex.sub_re,hr,sub_self,abs_zero,mul_zero,abs_nonpos_iff,
        sub_eq_zero] at hh
      exact ⟨z.re,hI ▸ hzr,Complex.ext rfl hh⟩
    · rintro _ ⟨t,ht,rfl⟩
      obtain ⟨hw,hr⟩ := hval (hI.symm ▸ ht)
      change (⟨t,h t⟩ : ℂ) ∈ A
      rwa [← (show (w t) = (⟨t,h t⟩ : ℂ) from Complex.ext hr rfl)]
public def MedialFarArcGraph {P : Set Plane} (hp : JordanPolygon P) {x : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (q : Plane) (κ : ℝ≥0)
    (z : ↥(medialAxis P \ {x})) : Prop :=
  let e := Complex.orthonormalBasisOneI.repr.symm
  let F w := bishopMobius (e x) (e q) (e w)
  ∃ l u : ℝ, l ≤ u ∧ ∃ h : ℝ → ℝ, LipschitzOnWith (2*κ) h (Icc l u) ∧
    F '' rootMedialFarArc hp hx hproper z = (fun t => (⟨t,h t⟩ : ℂ)) '' Icc l u ∧
    ∀ w ∈ medialContacts P z.val, (F w).re ∈ Icc l u ∧ (F w).im = h (F w).re
public def ControlledMedialDisk {P : Set Plane} (hp : JordanPolygon P) {x : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (q : Plane) (κ : ℝ≥0)
    (z : ↥(medialAxis P \ {x})) : Prop :=
  let e := Complex.orthonormalBasisOneI.repr.symm
  let F w := bishopMobius (e x) (e q) (e w)
  let c := bishopDiskCenter (e x) (e q) (e z.val) (clearance P z.val)
  let R := bishopDiskRadius (e x) (e q) (e z.val) (clearance P z.val)
  0 < R ∧ F '' ball z.val (clearance P z.val) = ball c R ∧
    (∀ w ∈ rootMedialFarArc hp hx hproper z, F w ∈ sphere c R ∧ |(F w-c).re| < κ*R) ∧
    MedialFarArcGraph hp hx hproper q κ z
theorem medialFarArcGraph_of_le {P : Set Plane} (hp : JordanPolygon P) {x q : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (hq : q ∈ sphere x (clearance P x))
    (z : ↥(medialAxis P \ {x})) (hsafe : q ∉ closedBall z.val (clearance P z.val))
    (κ : ℝ≥0) (hκ : (κ:ℝ) ≤ 1/2)
    (hbelow : rootFarArcSineMax hp hx hproper (Complex.orthonormalBasisOneI.repr.symm q) z ≤ κ) :
    MedialFarArcGraph hp hx hproper q κ z := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let F w := bishopMobius (e x) (e q) (e w)
  let A := rootMedialFarArc hp hx hproper z
  obtain ⟨hc,hn⟩ := medialFarArc_compact_nonempty hp z.property.1
    (show x ∈ medialAxis P \ {z.val} from ⟨hx,Ne.symm z.property.2⟩) hproper
  have hcF : ContinuousOn F A := by
    intro w hw
    have hne : e w ≠ e q := fun h => hsafe (e.injective h ▸ sphere_subset_closedBall hw.1)
    exact ((hasDerivAt_bishopMobius hne).continuousAt.comp e.continuous.continuousAt).continuousWithinAt
  have hslope := normalized_farArc_chord_slope hp hx hproper hq z hsafe hκ hbelow
  have hgraph := exists_graph_of_chord_slope (hc.image_of_continuousOn hcF) (hn.image F)
    ((isPreconnected_rootMedialFarArc hp hx hproper z).image F hcF) (L := 2*κ)
    (by rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩; exact hslope s hs t ht)
  obtain ⟨l,u,hlu,h,hh,he⟩ := hgraph
  refine ⟨l,u,hlu,h,hh,he,?_⟩
  intro w hw
  have hwA : F w ∈ F '' A := mem_image_of_mem _ (contact_mem_rootMedialFarArc hp hx hproper z hw)
  change F '' A = _ at he
  rw [he] at hwA
  obtain ⟨t,ht,he'⟩ := hwA
  have hr := congrArg Complex.re he'
  change t = (F w).re at hr
  exact ⟨hr ▸ ht,hr ▸ (congrArg Complex.im he').symm⟩
theorem controlledMedialDisk_of_below {P : Set Plane} (hp : JordanPolygon P) {x q : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (hq : q ∈ sphere x (clearance P x))
    (z : ↥(medialAxis P \ {x})) (hsafe : q ∉ closedBall z.val (clearance P z.val))
    (κ : ℝ≥0) (hκ : (κ:ℝ) ≤ 1/2)
    (hbelow : rootFarArcSineMax hp hx hproper (Complex.orthonormalBasisOneI.repr.symm q) z < κ) :
    ControlledMedialDisk hp hx hproper q κ z := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  obtain ⟨hR,hD,hbound⟩ := normalized_uncut_disk hp hx hproper hq z hsafe hbelow
  exact ⟨hR,(image_comp (bishopMobius (e x) (e q)) e _).trans hD,hbound,
    medialFarArcGraph_of_le hp hx hproper hq z hsafe κ hκ hbelow.le⟩
public def ThresholdMedialDisk {P : Set Plane} (hp : JordanPolygon P) {x : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (q : Plane) (κ : ℝ≥0)
    (z : ↥(medialAxis P \ {x})) : Prop :=
  let e := Complex.orthonormalBasisOneI.repr.symm
  let F w := bishopMobius (e x) (e q) (e w)
  let c := bishopDiskCenter (e x) (e q) (e z.val) (clearance P z.val)
  let R := bishopDiskRadius (e x) (e q) (e z.val) (clearance P z.val)
  0 < R ∧ F '' ball z.val (clearance P z.val) = ball c R ∧
    (∀ w ∈ rootMedialFarArc hp hx hproper z, F w ∈ sphere c R ∧ |(F w-c).re| ≤ κ*R) ∧
    (∃ w ∈ rootMedialFarArc hp hx hproper z, |(F w-c).re| = κ*R) ∧
    MedialFarArcGraph hp hx hproper q κ z
theorem thresholdMedialDisk_of_eq {P : Set Plane} (hp : JordanPolygon P) {x q : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (hq : q ∈ sphere x (clearance P x))
    (z : ↥(medialAxis P \ {x})) (hsafe : q ∉ closedBall z.val (clearance P z.val))
    (κ : ℝ≥0) (hκ : (κ:ℝ) ≤ 1/2)
    (heq : rootFarArcSineMax hp hx hproper (Complex.orthonormalBasisOneI.repr.symm q) z = κ) :
    ThresholdMedialDisk hp hx hproper q κ z := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let f w := bishopTangentSine (e x) (e q) (e w) (Complex.I * (e w - e z.val))
  let A := rootMedialFarArc hp hx hproper z
  obtain ⟨hR,hD,hbound⟩ := normalized_closed_disk_bound hp hx hproper hq z hsafe heq.le
  refine ⟨hR,(image_comp (bishopMobius (e x) (e q)) e _).trans hD,hbound,?_,
    medialFarArcGraph_of_le hp hx hproper hq z hsafe κ hκ heq.le⟩
  have hqx : e q ≠ e x := fun he => (clearance_pos hp.1 hproper hx.1).ne'
    ((mem_sphere.mp hq).symm.trans (dist_eq_zero.mpr (e.injective he)))
  have havoid : e q ∉ e '' A := by
    rintro ⟨w,hw,he⟩
    exact hsafe (e.injective he ▸ sphere_subset_closedBall hw.1)
  obtain ⟨w,hw,hwmax⟩ := exists_isMaxOn_bishopFarArcSine hp z.property.1
    (show x ∈ medialAxis P \ {z.val} from ⟨hx,Ne.symm z.property.2⟩) hproper hqx havoid
  have hsup : sSup (f '' A) = f w := by
    apply le_antisymm
    · apply csSup_le ⟨_,mem_image_of_mem f hw⟩
      rintro _ ⟨v,hv,rfl⟩
      exact hwmax hv
    · exact farArc_tangent_le_max hp hx hproper (e q) z hw
  have hfw : f w = κ := hsup.symm.trans heq
  have hr := clearance_pos hp.1 hproper z.property.1.1
  have hdist : clearance P z.val < ‖e z.val - e q‖ := by
    rw [← dist_eq_norm,e.isometry.dist_eq,dist_comm]
    exact lt_of_not_ge fun h => hsafe (mem_closedBall.mpr h)
  have hΔ : 0 < diskPolePower (e q) (e z.val) (clearance P z.val) :=
    sub_pos.mpr ((sq_lt_sq₀ hr.le (norm_nonneg _)).mpr hdist)
  have hwS : e w ∈ sphere (e z.val) (clearance P z.val) := by
    rw [mem_sphere,e.isometry.dist_eq]
    exact mem_sphere.mp hw.1
  dsimp only [f] at hfw
  rw [bishopTangentSine_of_transformed_circle hr hΔ hwS] at hfw
  exact ⟨w,hw,(div_eq_iff hR.ne').mp hfw⟩
theorem thresholdMedialDisk_of_stopGeneration {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (Q : ↥(medialBranches P x) → Plane) (hsafe : ∀ B, IsBranchStopPole P x B.val (Q B))
    (κ : ℝ≥0) (hκ : (κ:ℝ) ≤ 1/2) {c : ↥(medialAxis P \ {x})}
    (hc : c ∈ rootStopGeneration hp hx hproper Q κ) :
    let q := Q (medialBranchOf c)
    rootFarArcSineMax hp hx hproper (Complex.orthonormalBasisOneI.repr.symm q) c = κ ∧
      ThresholdMedialDisk hp hx hproper q κ c :=
  ⟨hc.1,thresholdMedialDisk_of_eq hp hx hproper (hsafe _).1.1 c
    ((hsafe _).2 c (mem_connectedComponentIn c.property)) κ hκ hc.1⟩
theorem controlled_disks_on_uncut_branch {P : Set Plane} (hp : JordanPolygon P)
    {x r : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (Q : ↥(medialBranches P x) → Plane) (hsafe : ∀ B, IsBranchStopPole P x B.val (Q B))
    (children : Set Plane) (κ : ℝ≥0) (hκ : (κ:ℝ) ≤ 1/2)
    (hhit : ∀ z : ↥(medialAxis P \ {x}), OutwardMedialStep P r x z.val →
      let q := Complex.orthonormalBasisOneI.repr.symm (Q (medialBranchOf z))
      κ ≤ rootFarArcSineMax hp hx hproper q z → ∃ c ∈ children, MedialFirstHitPath hp hx hproper q κ z.val c)
    (B : ↥(medialBranches P x)) (z : ↥(medialAxis P \ {x})) (hzB : z.val ∈ B.val)
    (hz : OutwardMedialStep P r x z.val) (huncut : z.val ∈ uncutMedialSubtree P x children) :
    rootFarArcSineMax hp hx hproper (Complex.orthonormalBasisOneI.repr.symm (Q B)) z < κ ∧
      ControlledMedialDisk hp hx hproper (Q B) κ z := by
  obtain ⟨w,hw⟩ := B.property
  change connectedComponentIn (medialAxis P \ {x}) w.val = B.val at hw
  have hwz : z.val ∈ connectedComponentIn (medialAxis P \ {x}) w.val := by rwa [hw]
  have heq : medialBranchOf z = B := Subtype.ext ((connectedComponentIn_eq hwz).symm.trans hw)
  have hl := below_threshold_on_uncut_subtree hp hx hproper Q children hhit hz huncut
  rw [heq] at hl
  exact ⟨hl,controlledMedialDisk_of_below hp hx hproper (hsafe B).1.1 z ((hsafe B).2 z hzB) κ hκ hl⟩
theorem controlled_disks_on_path_to_child {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (Q : ↥(medialBranches P x) → Plane) (hsafe : ∀ B, IsBranchStopPole P x B.val (Q B))
    (κ : ℝ≥0) (hκ : (κ:ℝ) ≤ 1/2) (c : ↥(medialAxis P \ {x}))
    (hc : c ∈ rootStopGeneration hp hx hproper Q κ)
    {a b : ℝ} {g : Curve} (hab : a ≤ b) (h₀ : g a = x) (h₁ : g b = c.val)
    (hg : ContinuousOn g (Icc a b)) (hi : InjOn g (Icc a b))
    (hM : MapsTo g (Icc a b) (medialAxis P)) {s : ℝ} (hs : s ∈ Ioo a b) :
    let q := Q (medialBranchOf c)
    ∃ z : ↥(medialAxis P \ {x}), z.val = g s ∧ medialBranchOf z = medialBranchOf c ∧
      rootFarArcSineMax hp hx hproper (Complex.orthonormalBasisOneI.repr.symm q) z < κ ∧
      ControlledMedialDisk hp hx hproper q κ z := by
  classical
  intro q
  obtain ⟨E,hE,hmed,hV,hleaf⟩ := hp.exists_medialAxis_tree {x,c.val}
  let r : E.Vertex := ⟨x,hV _ (by simp) hx⟩
  let v : E.Vertex := ⟨c.val,hV _ (by simp) c.property.1⟩
  obtain ⟨p,hp'⟩ := hE.connected.exists_isPath r v
  have he := hp.medial_path_image_eq_walkImage hE (r := r) (z := v) hx hp' hab hg hi hM h₀ h₁
  have hfirst := (hp.firstAngleOnTrace_iff_mem_centers hE hmed hleaf (r := r) (z := v)
    hx c.property hproper (Complex.orthonormalBasisOneI.repr.symm q) κ hp').mpr hc
  let z : ↥(medialAxis P \ {x}) := ⟨g s,hM (mem_Icc_of_Ioo hs),
    fun hh => hs.1.ne (hi ⟨le_rfl,hab⟩ (mem_Icc_of_Ioo hs) (h₀.trans hh.symm))⟩
  have hzc : z ≠ c := fun h => hs.2.ne (hi (mem_Icc_of_Ioo hs) ⟨hab,le_rfl⟩
    ((congrArg Subtype.val h).trans h₁.symm))
  have hl := hfirst.2.2 z (he ▸ (mem_image_of_mem g (mem_Icc_of_Ioo hs))) hzc
  have hsB : z.val ∈ (medialBranchOf c).val := by
    apply (isPreconnected_Icc.image g (hg.mono (Icc_subset_Icc_left hs.1.le))).subset_connectedComponentIn
      ⟨b,⟨hs.2.le,le_rfl⟩,h₁⟩ _ ⟨s,⟨le_rfl,hs.2.le⟩,rfl⟩
    rintro _ ⟨t,ht,rfl⟩
    have ht' : t ∈ Icc a b := ⟨hs.1.le.trans ht.1,ht.2⟩
    exact ⟨hM ht',fun hh => (hs.1.trans_le ht.1).ne (hi ⟨le_rfl,hab⟩ ht' (h₀.trans hh.symm))⟩
  have heB : medialBranchOf z = medialBranchOf c := Subtype.ext (connectedComponentIn_eq hsB).symm
  exact ⟨z,rfl,heB,hl,controlledMedialDisk_of_below hp hx hproper (hsafe _).1.1 z
    ((hsafe _).2 z hsB) κ hκ hl⟩
theorem controlled_disk_before_leaf {P : Set Plane} (hp : JordanPolygon P)
    {E : EmbeddedArcGraph (closure (medialAxis P))}
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    (hleaf : ∀ v : E.Vertex, v.val ∉ P → ∃! w : E.Vertex, E.graph.Adj v w)
    (H : ∀ {u v : E.Vertex}, E.graph.Adj u v → E.QuadraticStep u v)
    {x v : E.Vertex} (hx : x.val ∈ medialAxis P) {p : E.graph.Walk x v} (hi : p.IsPath)
    {r : Plane} (hproper : P ≠ univ) (Q : ↥(medialBranches P x.val) → Plane)
    (hsafe : ∀ B, IsBranchStopPole P x.val B.val (Q B))
    (children : Set Plane) (κ : ℝ≥0) (hκ : (κ:ℝ) ≤ 1/2)
    (hhit : ∀ z : ↥(medialAxis P \ {x.val}), OutwardMedialStep P r x.val z.val →
      let q := Complex.orthonormalBasisOneI.repr.symm (Q (medialBranchOf z))
      κ ≤ rootFarArcSineMax hp hx hproper q z → ∃ c ∈ children, MedialFirstHitPath hp hx hproper q κ z.val c)
    {t : ℝ} (ht : t ∈ Ioo 0 (p.length : ℝ))
    (hactive : EmbeddedArcGraph.walkParameter H p t ∉ connectedComponentIn (medialAxis P \ {x.val}) r)
    (havoid : MapsTo (EmbeddedArcGraph.walkParameter H p) (Icc 0 t) childrenᶜ) :
    ∃ z : ↥(medialAxis P \ {x.val}), z.val = EmbeddedArcGraph.walkParameter H p t ∧
      rootFarArcSineMax hp hx hproper (Complex.orthonormalBasisOneI.repr.symm (Q (medialBranchOf z))) z < κ ∧
      ControlledMedialDisk hp hx hproper (Q (medialBranchOf z)) κ z := by
  let g := EmbeddedArcGraph.walkParameter H p
  have htI := mem_Icc_of_Ioo ht
  have hinj := EmbeddedArcGraph.walkParameter_injective H hi
  have hM : g t ∈ medialAxis P := by
    rcases walkImage_subset_medialAxis_insert_end hmed hleaf hx.1 hi
      (EmbeddedArcGraph.walkParameter_mem_walkImage H p htI) with h | h
    · exact (ht.2.ne (hinj htI ⟨by positivity,le_rfl⟩
        (h.trans (EmbeddedArcGraph.walkParameter_end H p).symm))).elim
    · exact h
  let z : ↥(medialAxis P \ {x.val}) := ⟨g t,hM,fun h =>
    ht.1.ne (hinj ⟨le_rfl,by positivity⟩ htI ((EmbeddedArcGraph.walkParameter_zero H p).trans h.symm))⟩
  obtain ⟨_,hl⟩ := EmbeddedArcGraph.walkParameter_lipschitz H p
  have hMpre := walkParameter_prefix_medial hmed hleaf H hx.1 hi htI hM
  have hu : z.val ∈ uncutMedialSubtree P x.val children :=
    (isPreconnected_Icc.image g (hl.continuousOn.mono (Icc_subset_Icc_right ht.2.le))).subset_connectedComponentIn
      ⟨0,⟨le_rfl,ht.1.le⟩,EmbeddedArcGraph.walkParameter_zero H p⟩
      (by rintro _ ⟨s,hs,rfl⟩; exact ⟨hMpre hs,havoid hs⟩) ⟨t,⟨ht.1.le,le_rfl⟩,rfl⟩
  exact ⟨z,rfl,controlled_disks_on_uncut_branch hp hx hproper Q hsafe children κ hκ hhit
    (medialBranchOf z) z (mem_connectedComponentIn z.property) ⟨z.property,hactive⟩ hu⟩
theorem JordanPolygon.exists_locallyFinite_controlled_subtrees {P : Set Plane} (hp : JordanPolygon P)
    {r : Plane} (hr : r ∈ medialAxis P) (hproper : P ≠ univ) (κ : ℝ≥0) (hpos : 0 < (κ:ℝ)) (hsmall : (κ:ℝ) ≤ 1/2) :
    ∃ (Q : (x : medialAxis P) → ↥(medialBranches P x.val) → Plane) (child : Plane → Set Plane),
      (∀ (x : medialAxis P) (B), IsBranchStopPole P x.val B.val (Q x B)) ∧
      (∀ x : medialAxis P, (child x.val).Finite ∧ RootFacingMedialAntichain P x.val (child x.val) ∧
        (∀ c ∈ child x.val, OutwardMedialStep P r x.val c ∧ ContactChordStep P κ 96 x.val c ∧
          c ∈ Subtype.val '' rootStopGeneration hp x.property hproper (Q x) κ) ∧
        ∀ z : ↥(medialAxis P \ {x.val}), OutwardMedialStep P r x.val z.val →
          let q := Complex.orthonormalBasisOneI.repr.symm (Q x (medialBranchOf z))
          κ ≤ rootFarArcSineMax hp x.property hproper q z →
          ∃ c ∈ child x.val, MedialFirstHitPath hp x.property hproper q κ z.val c) ∧
      (∀ n, (medialStopLevel child r n).Finite ∧ medialStopLevel child r n ⊆ medialAxis P ∧
        RootFacingMedialAntichain P r (medialStopLevel child r n)) ∧
      (∀ d > 0, ((⋃ n, medialStopLevel child r n) ∩ {z | d ≤ clearance P z}).Finite) ∧
      LocallyFinite (fun c : {x : medialAxis P | x.val ∈ ⋃ n, medialStopLevel child r n} =>
        ({c.val} : Set (medialAxis P))) ∧
      ∀ (x : medialAxis P) (B : ↥(medialBranches P x.val)) (z : ↥(medialAxis P \ {x.val})),
        z.val ∈ B.val → OutwardMedialStep P r x.val z.val →
        z.val ∈ uncutMedialSubtree P x.val (child x.val) →
          rootFarArcSineMax hp x.property hproper (Complex.orthonormalBasisOneI.repr.symm (Q x B)) z < κ ∧
          ControlledMedialDisk hp x.property hproper (Q x B) κ z := by
  obtain ⟨Q,child,hQ,hchild,hlevels,hfloor,hloc⟩ := hp.exists_locallyFinite_outward_stop_recursion hr hproper hpos
  refine ⟨Q,child,hQ,hchild,hlevels,hfloor,hloc,?_⟩
  intro x B z hB hout hu
  exact controlled_disks_on_uncut_branch hp x.property hproper (Q x) (hQ x) (child x.val)
    κ hsmall (hchild x).2.2.2 B z hB hout hu
end
end Mo510489
end

-- === MOD: Mo510489.BishopFarArcOrientation ===
section
namespace Mo510489
open Set Metric Complex
open OMA.S_mo_510489
noncomputable section
theorem farArc_upper_or_lower {P : Set Plane} (hp : JordanPolygon P) {x q : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (hq : q ∈ sphere x (clearance P x))
    (z : ↥(medialAxis P \ {x})) (hsafe : q ∉ closedBall z.val (clearance P z.val))
    (hstop : rootFarArcSineMax hp hx hproper (Complex.orthonormalBasisOneI.repr.symm q) z < 1) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let F w := bishopMobius (e x) (e q) (e w)
    let C := bishopDiskCenter (e x) (e q) (e z.val) (clearance P z.val)
    (∀ w ∈ rootMedialFarArc hp hx hproper z, (F w-C).im < 0) ∨
      (∀ w ∈ rootMedialFarArc hp hx hproper z, 0 < (F w-C).im) := by
  intro e F C
  let A := rootMedialFarArc hp hx hproper z
  let R := bishopDiskRadius (e x) (e q) (e z.val) (clearance P z.val)
  let Y w := (F w-C).im
  obtain ⟨hR,_,hbound⟩ := normalized_closed_disk_bound hp hx hproper hq z hsafe le_rfl
  have hno {w : Plane} (hw : w ∈ A) : Y w ≠ 0 := by
    intro he
    have hnorm : ‖F w-C‖ = R := by rw [← dist_eq_norm]; exact mem_sphere.mp (hbound w hw).1
    have h := Complex.abs_re_eq_norm.mpr he
    have hlt := (hbound w hw).2.trans_lt (mul_lt_mul_of_pos_right hstop hR)
    change |(F w-C).re| < 1*R at hlt
    rw [h,hnorm,one_mul] at hlt
    exact hlt.false
  have hF : ContinuousOn F A := by
    intro w hw
    have hn : e w ≠ e q := fun h => hsafe (e.injective h ▸ sphere_subset_closedBall hw.1)
    exact ((hasDerivAt_bishopMobius hn).continuousAt.comp e.continuous.continuousAt).continuousWithinAt
  have hY : IsPreconnected (Y '' A) := (isPreconnected_rootMedialFarArc hp hx hproper z).image Y
    (Complex.continuous_im.comp_continuousOn (hF.sub continuousOn_const))
  by_cases hneg : ∀ w ∈ A, Y w < 0
  · exact Or.inl hneg
  · right
    push Not at hneg
    obtain ⟨w,hw,hpos⟩ := hneg
    intro v hv
    change 0 < Y v
    by_contra! he
    have hz := hY.ordConnected.out (mem_image_of_mem Y hv) (mem_image_of_mem Y hw) ⟨he,hpos⟩
    obtain ⟨s,hs,hs0⟩ := hz
    exact hno hs hs0
private theorem hasDerivAt_rotating_point (y m : ℂ) (t : ℝ) :
    HasDerivAt (supportCircleRotation y m) (I*(supportCircleRotation y m t-y)) t := by
  have hcoe : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := by
    change HasDerivAt (⇑Complex.ofRealCLM) (Complex.ofRealCLM 1) t
    exact (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt
  have he := (Complex.hasDerivAt_exp ((t : ℂ)*I)).comp t (hcoe.mul_const I)
  have hd := (he.const_mul (m-y)).const_add y
  convert! hd using 1
  · funext s; simp [supportCircleRotation_apply]
  · simp [supportCircleRotation_apply]; ring
theorem farArc_rotation_horizontal_order {P : Set Plane} (hp : JordanPolygon P) {x q : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (hq : q ∈ sphere x (clearance P x))
    (z : ↥(medialAxis P \ {x})) (hsafe : q ∉ closedBall z.val (clearance P z.val))
    (hstop : rootFarArcSineMax hp hx hproper (Complex.orthonormalBasisOneI.repr.symm q) z < 1)
    (m : ℂ) (l u : ℝ) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let f := supportCircleRotation (e z.val) m
    let g t := bishopMobius (e x) (e q) (f t)
    let C := bishopDiskCenter (e x) (e q) (e z.val) (clearance P z.val)
    MapsTo (fun t => e.symm (f t)) (Icc l u) (rootMedialFarArc hp hx hproper z) →
    ((∀ t ∈ Icc l u, (g t-C).im < 0) ∧ StrictMonoOn (fun t => (g t).re) (Icc l u)) ∨
      ((∀ t ∈ Icc l u, 0 < (g t-C).im) ∧ StrictAntiOn (fun t => (g t).re) (Icc l u)) := by
  intro e f g C hfar
  let r := clearance P z.val
  let Δ := diskPolePower (e q) (e z.val) r
  have hr := clearance_pos hp.1 hproper z.property.1.1
  have hdist : r < ‖e z.val-e q‖ := by
    rw [← dist_eq_norm,e.isometry.dist_eq,dist_comm]
    exact lt_of_not_ge hsafe
  have hΔ : 0 < Δ := sub_pos.mpr ((sq_lt_sq₀ hr.le (norm_nonneg _)).mpr hdist)
  have hsph {t : ℝ} (ht : t ∈ Icc l u) : f t ∈ sphere (e z.val) r := by
    rw [mem_sphere,← e.apply_symm_apply (f t),e.isometry.dist_eq]
    exact mem_sphere.mp (hfar ht).1
  have hn {t : ℝ} (ht : t ∈ Icc l u) : f t ≠ e q := by
    intro he; apply hsafe
    have hh := sphere_subset_closedBall (hfar ht).1
    change e.symm (f t) ∈ closedBall z.val r at hh
    rwa [he,e.symm_apply_apply] at hh
  let k t := Δ/Complex.normSq (f t-e q)
  have hk {t : ℝ} (ht : t ∈ Icc l u) : 0 < k t := div_pos hΔ (Complex.normSq_pos.mpr (sub_ne_zero.mpr (hn ht)))
  have hg {t : ℝ} (ht : t ∈ Icc l u) : HasDerivAt (fun s => (g s).re) (-(k t*(g t-C).im)) t := by
    have h := hasDerivAt_bishopMobius_curve (x := e x) (hasDerivAt_rotating_point (e z.val) m t) (hn ht)
    rw [bishopMobius_tangent_on_transformed_sphere hΔ (hsph ht) (hn ht)] at h
    have h' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
    convert! h' using 1
    change -(k t*(g t-C).im) = ((k t : ℂ)*I*(g t-C)).re
    simp [Complex.mul_re,Complex.mul_im]
  have hc : ContinuousOn (fun t => (g t).re) (Icc l u) := fun _ ht => (hg ht).continuousAt.continuousWithinAt
  rcases farArc_upper_or_lower hp hx hproper hq z hsafe hstop with hl|hu
  · left
    have hside (t : ℝ) (ht : t ∈ Icc l u) : (g t-C).im < 0 := by
      have h := hl _ (hfar ht)
      change (bishopMobius (e x) (e q) (e (e.symm (f t)))-C).im < 0 at h
      rwa [e.apply_symm_apply] at h
    refine ⟨hside,strictMonoOn_of_deriv_pos (convex_Icc ..) hc ?_⟩
    intro t ht
    rw [(hg (interior_subset ht)).deriv]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (hk (interior_subset ht)) (hside t (interior_subset ht)))
  · right
    have hside (t : ℝ) (ht : t ∈ Icc l u) : 0 < (g t-C).im := by
      have h := hu _ (hfar ht)
      change 0 < (bishopMobius (e x) (e q) (e (e.symm (f t)))-C).im at h
      rwa [e.apply_symm_apply] at h
    refine ⟨hside,strictAntiOn_of_deriv_neg (convex_Icc ..) hc ?_⟩
    intro t ht
    rw [(hg (interior_subset ht)).deriv]
    exact neg_neg_of_pos (mul_pos (hk (interior_subset ht)) (hside t (interior_subset ht)))
theorem JordanPolygon.outgoing_gap_horizontal_order {P : Set Plane} (hp : JordanPolygon P)
    {x q y : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (hq : q ∈ sphere x (clearance P x)) (z : ↥(medialAxis P \ {x}))
    (hy : y ∈ medialAxis P \ {z.val})
    (hdiff : y ∉ connectedComponentIn (medialAxis P \ {z.val}) x)
    (hsafe : q ∉ closedBall z.val (clearance P z.val))
    (hstop : rootFarArcSineMax hp hx hproper (Complex.orthonormalBasisOneI.repr.symm q) z < 1) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∃ m ∈ sphere (e z.val) (clearance P z.val), ∃ δ ∈ Ioo 0 Real.pi,
      let f := supportCircleRotation (e z.val) m
      let g t := bishopMobius (e x) (e q) (f t)
      let C := bishopDiskCenter (e x) (e q) (e z.val) (clearance P z.val)
      e '' medialNearArc hp z.property.1 hy hproper = f '' Ioo (-δ) δ ∧
      f (-δ) ∈ e '' medialContacts P z.val ∧ f δ ∈ e '' medialContacts P z.val ∧
      (((∀ t ∈ Icc (-δ) δ, (g t-C).im < 0) ∧ StrictMonoOn (fun t => (g t).re) (Icc (-δ) δ)) ∨
       ((∀ t ∈ Icc (-δ) δ, 0 < (g t-C).im) ∧ StrictAntiOn (fun t => (g t).re) (Icc (-δ) δ))) := by
  intro e
  have hx' : x ∈ medialAxis P \ {z.val} := ⟨hx,fun he => z.property.2 he.symm⟩
  obtain ⟨m,hm,δ,hδ,hgap,hleft,hright,_,_⟩ := exists_medialNearArc_rotation hp z.property.1 hy hproper
  let f := supportCircleRotation (e z.val) m
  let N := medialNearArc hp z.property.1 hy hproper
  have hf : Continuous f := by
    change Continuous (fun t => supportCircleRotation _ _ t)
    simp only [supportCircleRotation_apply]; fun_prop
  have hcl : f '' Icc (-δ) δ ⊆ closure (e '' N) := by
    rw [show e '' N = f '' Ioo (-δ) δ from hgap,← closure_Ioo (show -δ ≠ δ by linarith [hδ.1])]
    exact image_closure_subset_closure_image hf
  have hr : ‖m-e z.val‖ = clearance P z.val := by rw [← dist_eq_norm]; exact mem_sphere.mp hm
  have hfar : MapsTo (fun t => e.symm (f t)) (Icc (-δ) δ) (rootMedialFarArc hp hx hproper z) := by
    intro t ht
    have hc := image_closure_subset_closure_image e.symm.continuous
      (mem_image_of_mem e.symm (hcl (mem_image_of_mem f ht)))
    rw [← image_comp,e.symm_comp_self,image_id] at hc
    refine ⟨?_,fun h => disjoint_left.mp (hp.nearArc_disjoint_closure_other z.property.1 hx' hy hproper hdiff) h hc⟩
    rw [mem_sphere,← e.isometry.dist_eq,e.apply_symm_apply,dist_eq_norm]
    simp [f,supportCircleRotation_apply,Complex.norm_exp,Complex.mul_re,hr]
  exact ⟨m,hm,δ,hδ,hgap,hleft,hright,farArc_rotation_horizontal_order hp hx hproper hq z hsafe hstop m (-δ) δ hfar⟩
end
end Mo510489
end

-- === MOD: Mo510489.BishopRegularSubtreeGeometry ===
section
namespace Mo510489.RegularMedialStoppingTree
open Set Metric
open scoped NNReal
open OMA.S_mo_510489 (Plane Curve)
noncomputable section
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
    (T : RegularMedialStoppingTree hp hproper lo hi α)
theorem controlled_uncut_branch (hhi : hi ≤ 1/2) (x : medialAxis P)
    (B : ↥(medialBranches P x.val)) (z : ↥(medialAxis P \ {x.val})) (hzB : z.val ∈ B.val)
    (hout : OutwardMedialStep P T.root.val x.val z.val)
    (hu : z.val ∈ uncutMedialSubtree P x.val (T.child x.val)) :
    rootFarArcSineMax hp x.property hproper (Complex.orthonormalBasisOneI.repr.symm (T.pole x B)) z < T.threshold x ∧
      ControlledMedialDisk hp x.property hproper (T.pole x B) (T.threshold x).toNNReal z := by
  obtain ⟨w,hw⟩ := B.property
  change connectedComponentIn (medialAxis P \ {x.val}) w.val = B.val at hw
  have hwz : z.val ∈ connectedComponentIn (medialAxis P \ {x.val}) w.val := by rwa [hw]
  have he : medialBranchOf z = B := Subtype.ext ((connectedComponentIn_eq hwz).symm.trans hw)
  have hl := below_threshold_on_uncut_subtree hp x.property hproper (T.pole x) (T.child x.val)
    (T.child_spec x).2.2 hout hu
  rw [he] at hl
  have hk := Real.coe_toNNReal _ ((rootFarArcSineMax_mem_unit hp x.property hproper _ z).1.trans hl.le)
  exact ⟨hl,controlledMedialDisk_of_below hp x.property hproper (T.pole_spec x B).1.1 z
    ((T.pole_spec x B).2 z hzB) _ (hk.trans_le ((T.threshold_bounds x).2.le.trans hhi)) (hl.trans_eq hk.symm)⟩
private theorem generation_of_child (x : medialAxis P) {c : ↥(medialAxis P \ {x.val})}
    (hc : c.val ∈ T.child x.val) : c ∈ rootStopGeneration hp x.property hproper (T.pole x) (T.threshold x) := by
  obtain ⟨w,hw,he⟩ := ((T.child_spec x).2.1 c.val hc).2.2.2
  exact (Subtype.ext he : w = c) ▸ hw
theorem controlled_child_endpoint (hhi : hi ≤ 1/2) (x : medialAxis P) (c : ↥(medialAxis P \ {x.val}))
    (hc : c.val ∈ T.child x.val) :
    let q := T.pole x (medialBranchOf c)
    rootFarArcSineMax hp x.property hproper (Complex.orthonormalBasisOneI.repr.symm q) c = T.threshold x ∧
      ThresholdMedialDisk hp x.property hproper q (T.threshold x).toNNReal c := by
  have hgen := T.generation_of_child x hc
  have he := hgen.1
  have hk := Real.coe_toNNReal _ ((rootFarArcSineMax_mem_unit hp x.property hproper _ c).1.trans he.le)
  refine ⟨he,thresholdMedialDisk_of_eq hp x.property hproper (T.pole_spec x _).1.1 c
    ((T.pole_spec x _).2 c (mem_connectedComponentIn c.property)) _ ?_ (he.trans hk.symm)⟩
  exact hk.trans_le ((T.threshold_bounds x).2.le.trans hhi)
theorem controlled_prefix_to_child (hhi : hi ≤ 1/2) (x : medialAxis P) (c : ↥(medialAxis P \ {x.val}))
    (hc : c.val ∈ T.child x.val) {a b : ℝ} {g : Curve} (hab : a ≤ b) (h₀ : g a = x.val)
    (h₁ : g b = c.val) (hg : ContinuousOn g (Icc a b)) (hinj : InjOn g (Icc a b))
    (hM : MapsTo g (Icc a b) (medialAxis P)) {s : ℝ} (hs : s ∈ Ioo a b) :
    let q := T.pole x (medialBranchOf c)
    ∃ z : ↥(medialAxis P \ {x.val}), z.val = g s ∧ medialBranchOf z = medialBranchOf c ∧
      rootFarArcSineMax hp x.property hproper (Complex.orthonormalBasisOneI.repr.symm q) z < T.threshold x ∧
      ControlledMedialDisk hp x.property hproper q (T.threshold x).toNNReal z := by
  have hgen := T.generation_of_child x hc
  have hk := Real.coe_toNNReal _ ((rootFarArcSineMax_mem_unit hp x.property hproper _ c).1.trans hgen.1.le)
  have hsml := hk.trans_le ((T.threshold_bounds x).2.le.trans hhi)
  have hg' : c ∈ rootStopGeneration hp x.property hproper (T.pole x) (T.threshold x).toNNReal := by rwa [hk]
  simpa only [hk] using controlled_disks_on_path_to_child hp x.property hproper (T.pole x) (T.pole_spec x)
    (T.threshold x).toNNReal hsml c hg' hab h₀ h₁ hg hinj hM hs
theorem controlled_prefix_before_leaf (hhi : hi ≤ 1/2)
    {E : EmbeddedArcGraph (closure (medialAxis P))}
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    (hleaf : ∀ v : E.Vertex, v.val ∉ P → ∃! w : E.Vertex, E.graph.Adj v w)
    (H : ∀ {u v : E.Vertex}, E.graph.Adj u v → E.QuadraticStep u v)
    {x v : E.Vertex} (hx : x.val ∈ medialAxis P) {p : E.graph.Walk x v} (hinj : p.IsPath)
    {t : ℝ} (ht : t ∈ Ioo 0 (p.length : ℝ))
    (hactive : EmbeddedArcGraph.walkParameter H p t ∉ connectedComponentIn (medialAxis P \ {x.val}) T.root.val)
    (havoid : MapsTo (EmbeddedArcGraph.walkParameter H p) (Icc 0 t) (T.child x.val)ᶜ) :
    let X : medialAxis P := ⟨x.val,hx⟩
    ∃ z : ↥(medialAxis P \ {x.val}), z.val = EmbeddedArcGraph.walkParameter H p t ∧
      rootFarArcSineMax hp hx hproper (Complex.orthonormalBasisOneI.repr.symm (T.pole X (medialBranchOf z))) z < T.threshold X ∧
      ControlledMedialDisk hp hx hproper (T.pole X (medialBranchOf z)) (T.threshold X).toNNReal z := by
  intro X
  have hlow : T.threshold X ≤ (T.threshold X).toNNReal := by
    rw [Real.coe_toNNReal']; exact le_max_left _ _
  have hsmall : ((T.threshold X).toNNReal : ℝ) ≤ 1/2 := by
    rw [Real.coe_toNNReal']
    exact max_le ((T.threshold_bounds X).2.le.trans hhi) (by norm_num)
  obtain ⟨z,hz,hl,hg⟩ := controlled_disk_before_leaf hp hmed hleaf H hx hinj hproper (T.pole X)
    (T.pole_spec X) (T.child x.val) (T.threshold X).toNNReal hsmall
    (fun y hy hm => by
      have hm' := (T.child_spec X).2.2 y hy (hlow.trans hm)
      by_cases hθ : 0 ≤ T.threshold X
      · simpa only [Real.coe_toNNReal _ hθ] using hm'
      · obtain ⟨c,hc,_⟩ := hm'
        obtain ⟨w,hw,_⟩ := ((T.child_spec X).2.1 c hc).2.2.2
        exact (hθ ((rootFarArcSineMax_mem_unit hp hx hproper _ w).1.trans hw.1.le)).elim)
    ht hactive havoid
  rw [Real.coe_toNNReal',lt_max_iff] at hl
  exact ⟨z,hz,hl.resolve_right (not_lt_of_ge (rootFarArcSineMax_mem_unit hp hx hproper _ z).1),hg⟩
end
end Mo510489.RegularMedialStoppingTree
end

-- === MOD: Mo510489.BishopFarArcChordGeometry ===
section
namespace Mo510489
open Set Metric Complex
noncomputable section
theorem lower_contact_angle {C w : ℂ} {r : ℝ} (hr : 0 < r)
    (hw : w ∈ sphere C r) (him : (w-C).im ≤ 0) {ε : ℝ}
    (he : 0 ≤ ε) (heπ : ε ≤ Real.pi/2) (hs : |(w-C).re| ≤ r*Real.sin ε) :
    let t := Real.arcsin ((w-C).re/r)
    t ∈ Icc (-ε) ε ∧ w = C + (r:ℂ) * (-I) * exp ((t:ℂ)*I) := by
  intro t
  have hrel : |(w-C).re/r| ≤ Real.sin ε := by
    rw [abs_div,abs_of_pos hr]
    exact (div_le_iff₀ hr).mpr (by simpa [mul_comm] using hs)
  have hsin := (abs_le.mp hrel)
  have ht₀ : -ε ≤ t := by
    have h := Real.arcsin_le_arcsin hsin.1
    rwa [← Real.sin_neg,Real.arcsin_sin (by linarith) (by linarith [Real.pi_pos])] at h
  have ht₁ : t ≤ ε := by
    have h := Real.arcsin_le_arcsin hsin.2
    rwa [Real.arcsin_sin (by linarith [Real.pi_pos]) heπ] at h
  have htSin : Real.sin t = (w-C).re/r := by
    apply Real.sin_arcsin
    · linarith [Real.sin_le_one ε]
    · exact hsin.2.trans (Real.sin_le_one ε)
  have htCos : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith,by linarith⟩
  have hwR := mem_sphere.mp hw
  rw [dist_eq_norm] at hwR
  have heq := congrArg (fun q : ℝ => q^2) hwR
  rw [Complex.sq_norm,Complex.normSq_apply] at heq
  have hRe : (w-C).re = r*Real.sin t := by rw [htSin]; field_simp
  have hIm : (w-C).im = -(r*Real.cos t) := by
    have heq' : ((w-C).im)^2 = (r*Real.cos t)^2 := by
      have hs := congrArg (fun x : ℝ => r^2*x) (Real.sin_sq_add_cos_sq t)
      rw [hRe] at heq
      nlinarith only [heq,hs]
    have h := (sq_eq_sq_iff_abs_eq_abs ..).mp heq'
    rw [abs_of_nonpos him,abs_of_nonneg (mul_nonneg hr.le htCos)] at h
    linarith
  refine ⟨⟨ht₀,ht₁⟩,?_⟩
  have heq' : w-C = (r:ℂ)*(-I)*exp ((t:ℂ)*I) := by
    apply Complex.ext <;>
      simp [Complex.mul_re,Complex.mul_im,Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im,hRe,hIm]
  linear_combination heq'
theorem lower_angle_chord (C : ℂ) (r a b : ℝ) :
    let A := C + (r:ℂ)*(-I)*exp ((a:ℂ)*I)
    let B := C + (r:ℂ)*(-I)*exp ((b:ℂ)*I)
    let φ := (a+b)/2
    let δ := (b-a)/2
    let h := r*Real.sin δ
    let m := C + (r:ℂ)*(-I)*exp ((φ:ℂ)*I)*Real.cos δ
    A = m - (h:ℂ)*exp ((φ:ℂ)*I) ∧ B = m + (h:ℂ)*exp ((φ:ℂ)*I) := by
  intro A B φ δ h m
  have hA : a = φ-δ := by dsimp only [φ,δ]; ring
  have hB : b = φ+δ := by dsimp only [φ,δ]; ring
  constructor
  · change C+(r:ℂ)*(-I)*exp ((a:ℂ)*I) = _
    rw [hA]
    apply Complex.ext <;> simp only [m,h,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
      Real.sin_sub,Real.cos_sub] <;> ring
  · change C+(r:ℂ)*(-I)*exp ((b:ℂ)*I) = _
    rw [hB]
    apply Complex.ext <;> simp only [m,h,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
      Real.sin_add,Real.cos_add] <;> ring
theorem contact_angle_max_eq {a b : ℝ} (h : a ≤ b) :
    (b-a)/2 + |(a+b)/2| = max |a| |b| := by
  rcases le_total 0 (a+b) with h₁|h₁
  · have hb : 0 ≤ b := by linarith
    rw [abs_of_nonneg (show 0 ≤ (a+b)/2 by linarith),abs_of_nonneg hb,
      max_eq_right (abs_le.mpr ⟨by linarith,h⟩)]
    ring
  · have ha : a ≤ 0 := by linarith
    rw [abs_of_nonpos (show (a+b)/2 ≤ 0 by linarith),abs_of_nonpos ha,
      max_eq_left (abs_le.mpr ⟨by linarith,by linarith⟩)]
    ring
theorem RegularMedialStoppingTree.child_contact_angle_max {P : Set OMA.S_mo_510489.Plane}
    {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hhi : hi ≤ 1/2)
    (x : medialAxis P) (y : ↥(medialAxis P \ {x.val})) (hy : y.val ∈ T.child x.val)
    {a b : OMA.S_mo_510489.Plane} (hpair : medialContacts P y.val = {a,b}) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let q := T.pole x (medialBranchOf y)
    let F := fun z => bishopMobius (e x.val) (e q) (e z)
    let C := bishopDiskCenter (e x.val) (e q) (e y.val) (clearance P y.val)
    let R := bishopDiskRadius (e x.val) (e q) (e y.val) (clearance P y.val)
    let f := fun z => Real.arcsin ((F z-C).re/R)
    Real.arcsin (T.threshold x) = max |f a| |f b| := by
  intro e q F C R f
  obtain ⟨hθ,_⟩ := T.controlled_child_endpoint hhi x y hy
  have hθ0 := (rootFarArcSineMax_mem_unit hp x.property hproper (e q) y).1.trans hθ.le
  have hθ1 : T.threshold x < 1 := by linarith [(T.threshold_bounds x).2]
  have hq := T.pole_spec x (medialBranchOf y)
  have hqs := hq.1.1
  have hqne : q ≠ x.val := by
    have hr := clearance_pos hp.1 hproper x.property.1
    exact dist_pos.mp (hr.trans_eq (mem_sphere.mp hqs).symm)
  have hsafe := hq.2 y (mem_connectedComponentIn y.property)
  let K := clearance P y.val
  have hK : 0 < K := clearance_pos hp.1 hproper y.property.1.1
  have hD : 0 < diskPolePower (e q) (e y.val) K := by
    have hd := lt_of_not_ge (fun h => hsafe (mem_closedBall.mpr h))
    rw [← e.isometry.dist_eq,dist_comm (e q),dist_eq_norm] at hd
    exact sub_pos.mpr ((sq_lt_sq₀ hK.le (norm_nonneg _)).mpr hd)
  have hR : 0 < R := by
    change 0 < (2*‖e q-e x.val‖)*K / diskPolePower (e q) (e y.val) K
    exact div_pos (mul_pos (mul_pos (by norm_num) (norm_pos_iff.mpr (sub_ne_zero.mpr (e.injective.ne hqne)))) hK) hD
  let S z := bishopTangentSine (e x.val) (e q) (e z) (I*(e z-e y.val))
  have hS (z : OMA.S_mo_510489.Plane) (hz : z ∈ medialContacts P y.val) :
      S z = |(F z-C).re/R| := by
    have hz' : e z ∈ sphere (e y.val) K := by
      rw [mem_sphere,e.isometry.dist_eq]
      exact mem_sphere.mp hz.2
    rw [abs_div,abs_of_pos hR]
    exact bishopTangentSine_of_transformed_circle hK hD hz'
  have hB z (hz : z ∈ medialContacts P y.val) : |(F z-C).re/R| ≤ T.threshold x := by
    rw [← hS z hz,← hθ]
    exact farArc_tangent_le_max hp x.property hproper (e q) y (contact_mem_rootMedialFarArc hp x.property hproper y hz)
  obtain ⟨z,hz,_,hmax⟩ := hp.farArcSineMax_attained_at_contact x.property hproper y q hqne hsafe (hθ.symm ▸ hθ1)
  have hm : |(F z-C).re/R| = T.threshold x := (hS z hz).symm.trans (hmax.trans hθ)
  have hA : a ∈ medialContacts P y.val := hpair ▸ mem_insert _ _
  have hB' : b ∈ medialContacts P y.val := hpair ▸ mem_insert_of_mem _ rfl
  have hsign (w : OMA.S_mo_510489.Plane) (hw : w ∈ medialContacts P y.val) :
      |f w| = Real.arcsin |(F w-C).re/R| := by
    let u := (F w-C).re/R
    change |Real.arcsin u| = Real.arcsin |u|
    rcases le_total 0 u with hu|hu
    · rw [abs_of_nonneg hu,abs_of_nonneg (Real.arcsin_nonneg.mpr hu)]
    · rw [abs_of_nonpos hu,Real.arcsin_neg,abs_of_nonpos (Real.arcsin_nonpos.mpr hu)]
  have hA' : |f a| ≤ Real.arcsin (T.threshold x) := hsign a hA ▸ Real.arcsin_le_arcsin (hB a hA)
  have hB'' : |f b| ≤ Real.arcsin (T.threshold x) := hsign b hB' ▸ Real.arcsin_le_arcsin (hB b hB')
  have hZ : |f z| = Real.arcsin (T.threshold x) := (hsign z hz).trans (congrArg Real.arcsin hm)
  apply le_antisymm _ (max_le hA' hB'')
  rw [← hZ]
  rw [hpair,mem_insert_iff,mem_singleton_iff] at hz
  exact hz.elim (fun h => h ▸ le_max_left _ _) (fun h => h ▸ le_max_right _ _)
theorem RegularMedialStoppingTree.signed_child_chord {P : Set OMA.S_mo_510489.Plane}
    {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hhi : hi ≤ 1/2)
    (x : medialAxis P) (y : ↥(medialAxis P \ {x.val})) (hy : y.val ∈ T.child x.val)
    (u : ℝ) (hu : u = 1 ∨ u = -1) {a b : OMA.S_mo_510489.Plane} (hpair : medialContacts P y.val = {a,b}) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let q := T.pole x (medialBranchOf y)
    let F := fun z => (u:ℂ)*bishopMobius (e x.val) (e q) (e z)
    let C := (u:ℂ)*bishopDiskCenter (e x.val) (e q) (e y.val) (clearance P y.val)
    let R := bishopDiskRadius (e x.val) (e q) (e y.val) (clearance P y.val)
    let ε := Real.arcsin (T.threshold x)
    (F a-C).im ≤ 0 → (F b-C).im ≤ 0 → (F a).re < (F b).re →
    ∃ δ φ : ℝ, 0 < δ ∧ ε = δ+|φ| ∧
      let k := (R:ℂ)*(-I)*exp ((φ:ℂ)*I)
      let m := C+k*Real.cos δ
      let h := R*Real.sin δ
      F a = m - (h:ℂ)*exp ((φ:ℂ)*I) ∧ F b = m + (h:ℂ)*exp ((φ:ℂ)*I) ∧
      F a = C + k*exp ((-δ:ℂ)*I) ∧ F b = C + k*exp ((δ:ℂ)*I) := by
  intro e q F C R ε haB hbB hab
  obtain ⟨hθ,_⟩ := T.controlled_child_endpoint hhi x y hy
  have hθ0 := (rootFarArcSineMax_mem_unit hp x.property hproper (e q) y).1.trans hθ.le
  have hθ1 : T.threshold x ≤ 1 := by linarith [(T.threshold_bounds x).2]
  have hε0 : 0 ≤ ε := Real.arcsin_nonneg.mpr hθ0
  have hεπ : ε ≤ Real.pi/2 := Real.arcsin_le_pi_div_two _
  have hsε : Real.sin ε = T.threshold x := Real.sin_arcsin (by linarith) hθ1
  have hq := T.pole_spec x (medialBranchOf y)
  obtain ⟨hr,_,hG⟩ := normalized_closed_disk_bound hp x.property hproper hq.1.1 y
    (hq.2 y (mem_connectedComponentIn y.property)) hθ.le
  let G := fun z => bishopMobius (e x.val) (e q) (e z)
  let D := bishopDiskCenter (e x.val) (e q) (e y.val) (clearance P y.val)
  have hsign (z : OMA.S_mo_510489.Plane) :
      |(F z-C).re| = |(G z-D).re| := by
    have h : F z-C = (u:ℂ)*(G z-D) := by dsimp only [F,C,G,D]; ring
    rw [h]
    rcases hu with he|he
    · simp only [he,Complex.ofReal_one,one_mul]
    · rw [he,Complex.ofReal_neg,Complex.ofReal_one,neg_mul,one_mul,Complex.neg_re,abs_neg]
  have hdata (z : OMA.S_mo_510489.Plane) (hz : z ∈ medialContacts P y.val) :
      F z ∈ sphere C R ∧ |(F z-C).re| ≤ T.threshold x*R := by
    have h := hG z (contact_mem_rootMedialFarArc hp x.property hproper y hz)
    change G z ∈ sphere D R ∧ |(G z-D).re| ≤ T.threshold x*R at h
    refine ⟨?_,hsign z ▸ h.2⟩
    rw [mem_sphere,dist_eq_norm] at h ⊢
    rw [show F z-C = (u:ℂ)*(G z-D) by dsimp only [F,C,G,D]; ring,norm_mul,h.1]
    rcases hu with he|he <;> simp [he]
  have hga := hdata a (hpair ▸ mem_insert _ _)
  have hgb := hdata b (hpair ▸ mem_insert_of_mem _ rfl)
  change 0 < R at hr
  have hala : |(F a-C).re| ≤ R*Real.sin ε := by rw [hsε,mul_comm]; exact hga.2
  have halb : |(F b-C).re| ≤ R*Real.sin ε := by rw [hsε,mul_comm]; exact hgb.2
  let s := Real.arcsin ((F a-C).re/R)
  let t := Real.arcsin ((F b-C).re/R)
  obtain ⟨_,ha⟩ := lower_contact_angle hr hga.1 haB hε0 hεπ hala
  obtain ⟨_,hb⟩ := lower_contact_angle hr hgb.1 hbB hε0 hεπ halb
  have hst : s < t := by
    apply Real.arcsin_lt_arcsin
    · have hs : |(F a-C).re/R| ≤ T.threshold x := by
        rw [abs_div,abs_of_pos hr]
        exact (div_le_iff₀ hr).mpr hga.2
      linarith [(abs_le.mp hs).1]
    · exact (div_lt_div_iff_of_pos_right hr).mpr (by simp only [Complex.sub_re]; linarith)
    · have hs : |(F b-C).re/R| ≤ T.threshold x := by
        rw [abs_div,abs_of_pos hr]
        exact (div_le_iff₀ hr).mpr hgb.2
      exact (abs_le.mp hs).2.trans hθ1
  change F a = C + (R:ℂ)*(-I)*exp ((s:ℂ)*I) at ha
  change F b = C + (R:ℂ)*(-I)*exp ((t:ℂ)*I) at hb
  let δ := (t-s)/2
  let φ := (s+t)/2
  let k := (R:ℂ)*(-I)*exp ((φ:ℂ)*I)
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have he (z : OMA.S_mo_510489.Plane) : |Real.arcsin ((F z-C).re/R)| =
      |Real.arcsin ((G z-D).re/R)| := by
    have h : F z-C = (u:ℂ)*(G z-D) := by dsimp only [F,C,G,D]; ring
    rw [h]
    rcases hu with he|he
    · simp only [he,Complex.ofReal_one,one_mul]
    · rw [he,Complex.ofReal_neg,Complex.ofReal_one,neg_mul,one_mul,Complex.neg_re,neg_div,
        Real.arcsin_neg,abs_neg]
  have hm := T.child_contact_angle_max hhi x y hy hpair
  have hε' : ε = max |s| |t| := by
    change ε = max |Real.arcsin ((G a-D).re/R)| |Real.arcsin ((G b-D).re/R)| at hm
    rw [← he a,← he b] at hm
    exact hm
  have hε : ε = δ+|φ| := hε'.trans (contact_angle_max_eq hst.le).symm
  obtain ⟨hA,hB⟩ := lower_angle_chord C R s t
  refine ⟨δ,φ,hδ,hε,ha.trans hA,hb.trans hB,?_,?_⟩
  · rw [ha]
    have hs : (s:ℂ)*I = (φ:ℂ)*I + (-δ:ℂ)*I := by
      have he : s = φ-δ := by dsimp only [φ,δ]; ring
      nth_rw 1 [he]
      push_cast
      ring
    rw [hs,Complex.exp_add]
    ring
  · rw [hb]
    have ht : (t:ℂ)*I = (φ:ℂ)*I + (δ:ℂ)*I := by
      have he : t = φ+δ := by dsimp only [φ,δ]; ring
      nth_rw 1 [he]
      push_cast
      ring
    rw [ht,Complex.exp_add]
    ring
theorem RegularMedialStoppingTree.lower_child_chord {P : Set OMA.S_mo_510489.Plane}
    {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hhi : hi ≤ 1/2)
    (x : medialAxis P) (y : ↥(medialAxis P \ {x.val})) (hy : y.val ∈ T.child x.val)
    {a b : OMA.S_mo_510489.Plane} (hpair : medialContacts P y.val = {a,b}) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let q := T.pole x (medialBranchOf y)
    let F := fun z => bishopMobius (e x.val) (e q) (e z)
    let C := bishopDiskCenter (e x.val) (e q) (e y.val) (clearance P y.val)
    let R := bishopDiskRadius (e x.val) (e q) (e y.val) (clearance P y.val)
    let ε := Real.arcsin (T.threshold x)
    (F a-C).im ≤ 0 → (F b-C).im ≤ 0 → (F a).re < (F b).re →
    ∃ δ φ : ℝ, 0 < δ ∧ ε = δ+|φ| ∧
      let k := (R:ℂ)*(-I)*exp ((φ:ℂ)*I)
      let m := C+k*Real.cos δ
      let h := R*Real.sin δ
      F a = m - (h:ℂ)*exp ((φ:ℂ)*I) ∧ F b = m + (h:ℂ)*exp ((φ:ℂ)*I) ∧
      F a = C + k*exp ((-δ:ℂ)*I) ∧ F b = C + k*exp ((δ:ℂ)*I) := by
  intro e q F C R ε hA hB hab
  simpa only [Complex.ofReal_one,one_mul] using
    T.signed_child_chord hhi x y hy 1 (Or.inl rfl) hpair
      (by simpa only [Complex.ofReal_one,one_mul] using hA)
      (by simpa only [Complex.ofReal_one,one_mul] using hB)
      (by simpa only [Complex.ofReal_one,one_mul] using hab)
end
end Mo510489
end

-- === MOD: Mo510489.BishopNestedCharts ===
section
namespace Mo510489
open Complex Set Metric
open scoped ComplexConjugate
noncomputable section
theorem bishopMobius_nested_charts {x s y p : ℂ} {r : ℝ}
    (hs : s ≠ x) (hd : 0 < diskPolePower s y r) (hp : p ≠ s)
    (hpR : ‖p-y‖ = r) :
    let M := bishopMobius x s
    let Y := bishopDiskCenter x s y r
    ∃ a b : ℝ, 0 < a ∧ ∀ z : ℂ, z ≠ s → z ≠ p →
      bishopMobius Y (M p) (M z) = a * bishopMobius y p z + b := by
  intro M Y
  let D := diskPolePower s y r
  let A : ℂ := 2*I*(s-x)
  let v := p-y
  let u := p-s
  have hD : (D:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hA : A ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (sub_ne_zero.mpr hs)
  have hu : u ≠ 0 := sub_ne_zero.mpr hp
  let a := ‖u‖^2 / D
  let b : ℂ := ((a:ℂ)-1)*I - 2*I*(v*conj u)/(D:ℂ)
  have ha : 0 < a := div_pos (sq_pos_of_pos (norm_pos_iff.mpr hu)) hd
  have hb : b.im = 0 := by
    have he : ‖u‖^2 - D = 2*(v*conj u).re := by
      have hR := congrArg (fun t : ℝ => t^2) hpR
      dsimp only [D,diskPolePower,u,v]
      rw [← hR]
      simp only [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,
        Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im]
      ring
    have him : b.im = a - 1 - 2*(v*conj u).re / D := by
      dsimp only [b]
      rw [div_eq_mul_inv,← Complex.ofReal_inv]
      simp [Complex.mul_im,Complex.mul_re]
      ring
    rw [him]
    dsimp only [a]
    field_simp [show D ≠ 0 from hd.ne']
    linarith only [he]
  refine ⟨a,b.re,ha,?_⟩
  intro z hzs hzp
  have hz' : z-s ≠ 0 := sub_ne_zero.mpr hzs
  have hzp' := sub_ne_zero.mpr hzp
  have hsub (w : ℂ) (hw : w ≠ s) : M w = -I - A/(w-s) := by
    change bishopMobius x s w = _
    rw [bishopMobius_eq_inv hw,div_eq_mul_inv]
  have hdiff : M z - M p = A*(z-p)/((z-s)*u) := by
    rw [hsub z hzs,hsub p hp]
    dsimp only [u]
    field_simp [hz',sub_ne_zero.mpr hp]
    ring
  have hne : M z ≠ M p := sub_ne_zero.mp (hdiff ▸
    div_ne_zero (mul_ne_zero hA hzp') (mul_ne_zero hz' hu))
  have hprod : conj (y-s)*u - (D:ℂ) = v*conj u := by
    have hv : v*conj v = ((r^2:ℝ):ℂ) := by
      rw [Complex.mul_conj',show ‖v‖ = r from hpR,Complex.ofReal_pow]
    have hyy : (y-s)*conj (y-s) = ((‖y-s‖^2:ℝ):ℂ) := by
      rw [Complex.ofReal_pow]
      exact Complex.mul_conj' _
    have he : u = (y-s)+v := by dsimp only [u,v]; ring
    rw [he,map_add]
    have hD' : (D:ℂ) = ((‖y-s‖^2:ℝ):ℂ) - ((r^2:ℝ):ℂ) := by
      dsimp only [D,diskPolePower]
      exact Complex.ofReal_sub _ _
    rw [hD',← hv,← hyy]
    ring
  have hP : M p - Y = A*(v*conj u)/((D:ℂ)*u) := by
    rw [hsub p hp]
    change -I-A/u - (-I-A*(conj (y-s)/(D:ℂ))) = _
    field_simp [hu,hD]
    linear_combination A * hprod
  have ha' : (a:ℂ) = u*conj u/(D:ℂ) := by
    rw [Complex.mul_conj']
    push_cast [a]
    rfl
  have he : (M p-Y)/(M z-M p) = (a:ℂ)*v/(z-p) + v*conj u/(D:ℂ) := by
    rw [hP,hdiff,ha']
    have hrel : z-s = (z-p)+u := by dsimp only [u]; ring
    field_simp [hA,hzp',hz',hu,hD]
    rw [hrel]
    ring
  rw [bishopMobius_eq_inv hne,bishopMobius_eq_inv hzp,← div_eq_mul_inv,mul_div_assoc,he]
  have hbr : ((b.re:ℝ):ℂ) = b := Complex.ext (by simp) (by simpa using hb.symm)
  rw [hbr]
  dsimp only [b,v]
  ring
theorem halfPlaneBentArc_affine (l u α t a b : ℝ) :
    halfPlaneBentArc (a*l+b) (a*u+b) α t = (a:ℂ)*halfPlaneBentArc l u α t + b := by
  have hR : arcRadius (a*l+b) (a*u+b) α = a * arcRadius l u α := by
    unfold arcRadius
    rw [show a*u+b-(a*l+b) = a*(u-l) by ring,mul_div_assoc]
  apply Complex.ext
  · change (a*l+b+(a*u+b))/2 + arcRadius (a*l+b) (a*u+b) α * Real.sin (α*(2*t-1)) =
      ((a:ℂ)*halfPlaneBentArc l u α t+b).re
    rw [hR]
    simp only [add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    change _ = a * ((l+u)/2 + _) + b
    ring
  · change arcRadius (a*l+b) (a*u+b) α * (Real.cos (α*(2*t-1))-Real.cos α) =
      ((a:ℂ)*halfPlaneBentArc l u α t+b).im
    rw [hR]
    simp only [add_im,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero]
    exact mul_assoc ..
theorem bishopMobius_similarity (c k x q z : ℂ) (hk : k ≠ 0) :
    bishopMobius (c+k*x) (c+k*q) (c+k*z) = bishopMobius x q z := by
  simp only [bishopMobius]
  have h (u v : ℂ) : c+k*u-(c+k*v) = k*(u-v) := by ring
  rw [h,h,h,← mul_add,mul_div_mul_left _ _ hk]
theorem bishopMobius_nested_bentCurve {x s y p : ℂ} {r l u α : ℝ}
    (hs : s ≠ x) (hd : 0 < diskPolePower s y r) (hp : p ≠ s)
    (hpR : ‖p-y‖ = r) (hpy : p ≠ y) (hl : l < u) (hα : 0 < α) (hαπ : α < Real.pi/2) :
    let M := bishopMobius x s
    let Y := bishopDiskCenter x s y r
    ∃ a b : ℝ, 0 < a ∧ ∀ t ∈ Ioo (0:ℝ) 1,
      let z := bishopMobiusInverse y p (halfPlaneBentArc l u α t)
      z ≠ s →
      bishopMobius Y (M p) (M z) = halfPlaneBentArc (a*l+b) (a*u+b) α t := by
  intro M Y
  obtain ⟨a,b,ha,h⟩ := bishopMobius_nested_charts hs hd hp hpR
  refine ⟨a,b,ha,?_⟩
  intro t ht z hzs
  have him := halfPlaneBentArc_im_pos hl hα hαπ ht
  have hn : halfPlaneBentArc l u α t ≠ -I := fun he => by rw [he] at him; norm_num at him
  rw [h z hzs (bishopMobiusInverse_ne_pole hpy hn),
    bishopMobius_bishopMobiusInverse hpy hn,halfPlaneBentArc_affine l u α t a b]
theorem bishopMobius_image_closedBall {x s y : ℂ} {r : ℝ}
    (hs : s ≠ x) (hr : 0 < r) (hd : 0 < diskPolePower s y r) :
    bishopMobius x s '' closedBall y r =
      closedBall (bishopDiskCenter x s y r) (bishopDiskRadius x s y r) := by
  have hsR : r < ‖y-s‖ := (sq_lt_sq₀ hr.le (norm_nonneg _)).mp (sub_pos.mp hd)
  have hR : 0 < bishopDiskRadius x s y r := by
    unfold bishopDiskRadius
    positivity [norm_pos_iff.mpr (sub_ne_zero.mpr hs)]
  have hc : ContinuousOn (bishopMobius x s) (closedBall y r) := by
    intro z hz
    have hne : z ≠ s := by
      intro hz'
      have hzD := mem_closedBall.mp hz
      rw [hz',dist_comm s y,dist_eq_norm] at hzD
      exact hsR.not_ge hzD
    exact (hasDerivAt_bishopMobius hne).continuousAt.continuousWithinAt
  have hclosed := ((isCompact_closedBall (x := y) (r := r)).image_of_continuousOn hc).isClosed
  have heq := bishopMobius_image_disk hs hr hd
  have hclosure : closure (bishopMobius x s '' ball y r) =
      closedBall (bishopDiskCenter x s y r) (bishopDiskRadius x s y r) := by
    rw [heq,closure_ball _ hR.ne']
  apply Subset.antisymm
  · rw [← hclosure,← closure_ball y hr.ne']
    exact (show ContinuousOn (bishopMobius x s) (closure (ball y r)) by
      rw [closure_ball _ hr.ne']; exact hc).image_closure
  · rw [← hclosure]
    exact hclosed.closure_subset_iff.mpr (image_mono ball_subset_closedBall)
theorem bishopMobius_image_child_sphere {x s y : ℂ} {r : ℝ}
    (hs : s ≠ x) (hr : 0 < r) (hd : 0 < diskPolePower s y r) :
    bishopMobius x s '' sphere y r =
      sphere (bishopDiskCenter x s y r) (bishopDiskRadius x s y r) := by
  have hball := bishopMobius_image_disk hs hr hd
  have hclosed := bishopMobius_image_closedBall hs hr hd
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact bishopMobius_mem_transformed_sphere hr.le hd hz
  · intro hw
    have hw' : w ∈ bishopMobius x s '' closedBall y r := hclosed.symm ▸ sphere_subset_closedBall hw
    obtain ⟨z,hz,rfl⟩ := hw'
    have hn : z ∉ ball y r := fun h =>
      (mem_sphere.mp hw).not_lt (mem_ball.mp (hball ▸ mem_image_of_mem _ h))
    exact ⟨z,mem_sphere.mpr (le_antisymm (mem_closedBall.mp hz) (le_of_not_gt hn)),rfl⟩
end
end Mo510489
end

-- === MOD: Mo510489.BishopChildChartPole ===
section
namespace Mo510489
open Set Metric Complex
open OMA.S_mo_510489 (Plane Curve)
noncomputable section
theorem JordanPolygon.closed_outgoing_gap_subset_farArc {P : Set Plane} (hp : JordanPolygon P)
    {x y z : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (hy : y ∈ medialAxis P \ {x}) (hz : z ∈ medialAxis P \ {y})
    (hdiff : z ∉ connectedComponentIn (medialAxis P \ {y}) x) :
    closure (medialNearArc hp hy.1 hz hproper) ⊆ rootMedialFarArc hp hx hproper ⟨y,hy⟩ := by
  have hx' : x ∈ medialAxis P \ {y} := ⟨hx,fun h => hy.2 h.symm⟩
  have hdis := hp.nearArc_disjoint_closure_other hy.1 hx' hz hproper hdiff
  obtain ⟨j,_,he⟩ := medialNearArc_spec hp hy.1 hz hproper
  obtain ⟨⟨a,_,he'⟩,_⟩ := overlapNearArc_spec hp.1 hproper hy.1 j
  have hs : medialNearArc hp hy.1 hz hproper ⊆ sphere y (clearance P y) := by
    rw [← he,he']
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  intro p h
  refine ⟨closure_minimal hs isClosed_sphere h,?_⟩
  exact fun hn => disjoint_left.mp hdis hn h
theorem JordanPolygon.exists_childPole_of_opposite_side {P : Set Plane} (hp : JordanPolygon P)
    {x y s : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (hy : y ∈ medialAxis P \ {x})
    (hs : s ∈ sphere x (clearance P x)) (hsafe : s ∉ closedBall y (clearance P y)) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let M := fun w : Plane => bishopMobius (e x) (e s) (e w)
    let C := bishopDiskCenter (e x) (e s) (e y) (clearance P y)
    let R := bishopDiskRadius (e x) (e s) (e y) (clearance P y)
    ∀ f : ℂ → ℝ, (∀ w ∈ rootMedialFarArc hp hx hproper ⟨y,hy⟩, f (M w) < 0) →
    ∀ v ∈ sphere C R, 0 < f v →
    ∃ p ∈ sphere y (clearance P y), M p = v ∧
      ∀ z : ↥(medialAxis P \ {y}), z.val ∉ connectedComponentIn (medialAxis P \ {y}) x →
        p ∉ closure (medialNearArc hp hy.1 z.property hproper) := by
  intro e M C R f hlow v hv hvup
  have h0 : 0 < clearance P x := clearance_pos hp.1 hproper hx.1
  have hR : 0 < clearance P y := clearance_pos hp.1 hproper hy.1.1
  have hsne : s ≠ x := dist_pos.mp (h0.trans_eq (mem_sphere.mp hs).symm)
  have hsD : 0 < diskPolePower (e s) (e y) (clearance P y) := by
    have h := lt_of_not_ge (fun h => hsafe (mem_closedBall.mpr h))
    rw [← e.isometry.dist_eq,dist_comm (e s),dist_eq_norm] at h
    exact sub_pos.mpr ((sq_lt_sq₀ hR.le (norm_nonneg _)).mpr h)
  obtain ⟨q,hq,heq⟩ := (bishopMobius_image_child_sphere (e.injective.ne hsne) hR hsD).symm ▸ hv
  let p := e.symm q
  have hpSphere : p ∈ sphere y (clearance P y) := by
    rw [mem_sphere,← e.isometry.dist_eq,e.apply_symm_apply]
    exact mem_sphere.mp hq
  have hpv : M p = v := by dsimp only [M,p]; rwa [e.apply_symm_apply]
  refine ⟨p,hpSphere,hpv,fun z hz hcl => ?_⟩
  have hneg := hlow p (hp.closed_outgoing_gap_subset_farArc hx hproper hy z.property hz hcl)
  rw [hpv] at hneg
  exact hneg.not_gt hvup
theorem JordanPolygon.exists_childPole_of_upper_point {P : Set Plane} (hp : JordanPolygon P)
    {x y s : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (hy : y ∈ medialAxis P \ {x})
    (hs : s ∈ sphere x (clearance P x)) (hsafe : s ∉ closedBall y (clearance P y)) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let M := fun w : Plane => bishopMobius (e x) (e s) (e w)
    let C := bishopDiskCenter (e x) (e s) (e y) (clearance P y)
    let R := bishopDiskRadius (e x) (e s) (e y) (clearance P y)
    (∀ w ∈ rootMedialFarArc hp hx hproper ⟨y,hy⟩, (M w-C).im < 0) →
    ∀ v ∈ sphere C R, 0 < (v-C).im →
    ∃ p ∈ sphere y (clearance P y), M p = v ∧
      ∀ z : ↥(medialAxis P \ {y}), z.val ∉ connectedComponentIn (medialAxis P \ {y}) x →
        p ∉ closure (medialNearArc hp hy.1 z.property hproper) := by
  intro e M C R
  exact hp.exists_childPole_of_opposite_side hx hproper hy hs hsafe (fun w => (w-C).im)
theorem IsDirectedMedialStopFamily.cut_eq_bent_of_two_tips {P : Set Plane}
    (hp : JordanPolygon P) {x r y p a b : Plane} (hx : x ∈ medialAxis P)
    (hr : r ∈ medialAxis P \ {x}) (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hdiff : y ∉ connectedComponentIn (medialAxis P \ {x}) r)
    (hpS : p ∈ sphere x (clearance P x)) (hpN : p ∉ closure (medialNearArc hp hx hy hproper))
    (hpair : medialContacts P x = {a,b}) {α : ℝ} (hα : 0 < α) (hαπ : α < Real.pi/2)
    {F : Set Curve} (hF : IsDirectedMedialStopFamily hp hx hr hproper α F) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let A := (bishopMobius (e x) (e p) (e a)).re
    let B := (bishopMobius (e x) (e p) (e b)).re
    A < B → ∀ σ ∈ F, cutInterior σ = cutInterior (planeBentCrosscut (e x) (e p) A B α) := by
  intro e A B hAB σ hσ
  obtain ⟨m,hm,δ,hδ,hgap,hL,hU,τ,hτ,he⟩ := hF.exists_top_cut_in_branch_chart
    hp hx hr hy hproper hdiff hpS hpN hα hαπ
  let f := supportCircleRotation (e x) m
  let g := fun z => (bishopMobius (e x) (e p) (f z)).re
  have hcont : Continuous f := by
    change Continuous (fun t => supportCircleRotation (e x) m t)
    simp only [supportCircleRotation_apply]
    fun_prop
  have hspan : -δ < δ := by linarith [hδ.1]
  have hav : e p ∉ f '' Icc (-δ) δ := by
    intro h
    have hc := image_closure_subset_closure_image hcont (closure_Ioo hspan.ne |>.symm ▸ h)
    rw [show f '' Ioo (-δ) δ = e '' medialNearArc hp hx hy hproper from hgap.symm] at hc
    have hh := image_closure_subset_closure_image e.symm.continuous (mem_image_of_mem e.symm hc)
    rw [e.symm_apply_apply,← image_comp,e.symm_comp_self,image_id] at hh
    exact hpN hh
  have hpR : ‖e p-e x‖ = clearance P x := by rw [← dist_eq_norm,e.isometry.dist_eq]; exact mem_sphere.mp hpS
  have hmR : ‖m-e x‖ = clearance P x := by rw [← dist_eq_norm]; exact mem_sphere.mp hm
  have hmono : g (-δ) < g δ := bishopMobius_re_strictMonoOn_rotated_gap
    (hmR ▸ clearance_pos hp.1 hproper hx.1) (hpR.trans hmR.symm) hav
    ⟨le_rfl,hspan.le⟩ ⟨hspan.le,le_rfl⟩ hspan
  have hval {t : ℝ} (ht : f t ∈ e '' medialContacts P x) : g t = A ∨ g t = B := by
    obtain ⟨u,hu,hu'⟩ := ht
    rw [hpair,mem_insert_iff,mem_singleton_iff] at hu
    rcases hu with rfl|rfl
    · exact Or.inl (congrArg (fun z => (bishopMobius (e x) (e p) z).re) hu'.symm)
    · exact Or.inr (congrArg (fun z => (bishopMobius (e x) (e p) z).re) hu'.symm)
  have hh : g (-δ) = A ∧ g δ = B := by
    rcases hval hL with h|h <;> rcases hval hU with h'|h' <;> rw [h,h'] at hmono
    · exact (lt_irrefl _ hmono).elim
    · exact ⟨h,h'⟩
    · exact (hAB.not_gt hmono).elim
    · exact (lt_irrefl _ hmono).elim
  obtain ⟨κ,_,huniq⟩ := hF.unique_of_two_contacts hpair
  rw [(huniq σ hσ).trans (huniq τ hτ).symm]
  change cutInterior τ = cutInterior (planeBentCrosscut (e x) (e p) A B α)
  change cutInterior τ = cutInterior (planeBentCrosscut (e x) (e p) (g (-δ)) (g δ) α) at he
  rwa [hh.1,hh.2] at he
theorem JordanPolygon.exists_outward_at_two_contacts {P : Set Plane} (hp : JordanPolygon P)
    {r y a b : Plane} (hr : r ∈ medialAxis P \ {y}) (hy : y ∈ medialAxis P)
    (hproper : P ≠ univ) (hpair : medialContacts P y = {a,b}) :
    ∃ z : ↥(medialAxis P \ {y}), OutwardMedialStep P r y z.val := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  obtain ⟨m,hm,δ,hδ,hgap,ha,hb,hne,havoid⟩ := exists_medialNearArc_rotation hp hy hr hproper
  let f := supportCircleRotation (e y) m
  let q := e.symm (e y-(m-e y))
  have hq : e q = e y-(m-e y) := e.apply_symm_apply _
  have hspan : -δ < δ := by linarith [hδ.1]
  have hqa : f (-δ) ≠ e q := by
    intro he
    apply havoid
    exact ⟨-δ,⟨le_rfl,hspan.le⟩,he.trans hq⟩
  have hqb : f δ ≠ e q := by
    intro he
    apply havoid
    exact ⟨δ,⟨hspan.le,le_rfl⟩,he.trans hq⟩
  have hqS : q ∈ sphere y (clearance P y) := by
    rw [mem_sphere,← e.isometry.dist_eq,hq]
    exact mem_sphere.mp (antipodal_mem_supportCircle hm)
  have hqC : q ∉ medialContacts P y := by
    intro h
    obtain ⟨p,hp,hL⟩ := ha
    obtain ⟨v,hv,hU⟩ := hb
    have hpv : p ≠ v := fun he => hne (hL.symm.trans ((congrArg e he).trans hU))
    rw [hpair,mem_insert_iff,mem_singleton_iff] at h hp hv
    rcases hp with hp|hp <;> rcases hv with hv|hv
    · exact hpv (hp.trans hv.symm)
    · exact h.elim
        (fun h' => hqa (hL.symm.trans (congrArg e (hp.trans h'.symm))))
        (fun h' => hqb (hU.symm.trans (congrArg e (hv.trans h'.symm))))
    · exact h.elim
        (fun h' => hqb (hU.symm.trans (congrArg e (hv.trans h'.symm))))
        (fun h' => hqa (hL.symm.trans (congrArg e (hp.trans h'.symm))))
    · exact hpv (hp.trans hv.symm)
  have hqP := ((sphere_inter_eq_sdiff_medialContacts hp.1
    (clearance_pos hp.1 hproper hy.1)).symm ▸ (show q ∈ sphere y (clearance P y) \ medialContacts P y from ⟨hqS,hqC⟩)).2
  have hqN : q ∉ medialNearArc hp hy hr hproper := by
    intro hh
    have hi := mem_image_of_mem e hh
    rw [show e '' medialNearArc hp hy hr hproper = f '' Ioo (-δ) δ from hgap,hq] at hi
    exact havoid (image_mono Ioo_subset_Icc_self hi)
  have hqP' : q ∈ ⋃ w ∈ medialAxis P, ball w (clearance P w) := hp.iUnion_medialDisks.symm ▸ hqP
  obtain ⟨z,hz,hball⟩ := mem_iUnion₂.mp hqP'
  have hzy : z ≠ y := by
    rintro rfl
    exact (mem_ball.mp hball).ne (mem_sphere.mp hqS)
  let Z : ↥(medialAxis P \ {y}) := ⟨z,hz,hzy⟩
  refine ⟨Z,Z.property,fun h => ?_⟩
  have he := (medialNearArc_eq_iff_puncturedMedialComponent hp hy hr Z.property hproper).mpr h
  exact hqN (he.symm ▸ mem_medialNearArc_of_mem_closedBall hp hy Z.property hproper hqP hqS
    (ball_subset_closedBall hball))
end
end Mo510489
end

-- === MOD: Mo510489.BishopAncestorBarrier ===
section
namespace Mo510489
open Set Metric Complex
open OMA.S_mo_510489
noncomputable section
theorem rootCircle_closedDisk_subset_closed_nearArc {P : Set Plane} (hp : JordanPolygon P)
    {x y : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x})
    (hproper : P ≠ univ) (hover : dist x y < clearance P x + clearance P y) :
    sphere x (clearance P x) ∩ closedBall y (clearance P y) ⊆
      closure (medialNearArc hp hx hy hproper) := by
  have hne : x ≠ y := fun he => hy.2 he.symm
  obtain ⟨h₁,h₂⟩ := medialDisk_strict_radius_bounds hp.1 hproper hx hy.1 hne
  rw [← closure_sphere_inter_ball (clearance_pos hp.1 hproper hx.1)
    (clearance_pos hp.1 hproper hy.1.1) hne hover h₂ h₁]
  exact closure_mono (fun t ht => mem_medialNearArc_of_mem_closedBall hp hx hy hproper
    (ball_clearance_subset P y ht.2) ht.1 (ball_subset_closedBall ht.2))
theorem disjoint_halfPlaneBentArc_images {a b c d α β : ℝ}
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) (hβ : 0 < β) (hβα : β < α)
    (hαπ : α < Real.pi/2) :
    Disjoint (halfPlaneBentArc a b α '' Ioo (0 : ℝ) 1) (halfPlaneBentArc c d β '' Ioo 0 1) := by
  apply disjoint_left.mpr
  rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,he⟩
  exact (halfPlaneBentArc_im_lt_of_subinterval_of_angle_lt hac hcd hdb hβ hβα hαπ ht hs
    (congrArg Complex.re he)).ne (congrArg Complex.im he)
theorem closedDisk_root_intercept_in_top_interval {P : Set Plane} (hp : JordanPolygon P)
    {x y s : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x})
    (hproper : P ≠ univ) (hover : dist x y < clearance P x+clearance P y)
    (hs : s ∈ sphere x (clearance P x)) (hsN : s ∉ closure (medialNearArc hp hx hy hproper)) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∀ m ∈ sphere (e x) (clearance P x), ∀ δ ∈ Ioo 0 Real.pi,
      let f := supportCircleRotation (e x) m
      let g := fun t => (bishopMobius (e x) (e s) (f t)).re
      e '' medialNearArc hp hx hy hproper = f '' Ioo (-δ) δ →
      ∀ w ∈ sphere x (clearance P x) ∩ closedBall y (clearance P y),
        diskPoleCoordinate x s w ∈ Icc (g (-δ)) (g δ) := by
  intro e m hm δ hδ f g hN w hw
  let N := medialNearArc hp hx hy hproper
  have hr := clearance_pos hp.1 hproper hx.1
  have hspan : -δ < δ := by linarith [hδ.1]
  have hf : Continuous f := by
    change Continuous (fun t => supportCircleRotation _ _ t)
    simp only [supportCircleRotation_apply]
    fun_prop
  have hcl : closure (e '' N) = f '' Icc (-δ) δ := by
    rw [show e '' N = f '' Ioo (-δ) δ from hN]
    exact le_antisymm (closure_minimal (image_mono Ioo_subset_Icc_self) (isCompact_Icc.image hf).isClosed)
      (by rw [← closure_Ioo hspan.ne]; exact image_closure_subset_closure_image hf)
  have hmiss : e s ∉ f '' Icc (-δ) δ := by
    rw [← hcl]
    intro h
    have h' := image_closure_subset_closure_image e.symm.continuous (mem_image_of_mem e.symm h)
    rw [e.symm_apply_apply,← image_comp,e.symm_comp_self,image_id] at h'
    exact hsN h'
  have hR : ‖m-e x‖ = clearance P x := by rw [← dist_eq_norm]; exact mem_sphere.mp hm
  have hsr : ‖e s-e x‖ = clearance P x := by rw [← dist_eq_norm,e.isometry.dist_eq]; exact mem_sphere.mp hs
  have hmono := (bishopMobius_re_strictMonoOn_rotated_gap (hR ▸ hr) (hsr.trans hR.symm) hmiss).monotoneOn
  have hw' := rootCircle_closedDisk_subset_closed_nearArc hp hx hy hproper hover hw
  obtain ⟨t,ht,he⟩ := hcl ▸ image_closure_subset_closure_image e.continuous (mem_image_of_mem e hw')
  change (bishopMobius (e x) (e s) (e w)).re ∈ _
  rw [← he]
  exact ⟨hmono (left_mem_Icc.mpr hspan.le) ht ht.1,hmono ht (right_mem_Icc.mpr hspan.le) ht.2⟩
theorem disjoint_topCut_of_smaller_crossing_angle {P : Set Plane} (hp : JordanPolygon P)
    {x y s : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x})
    (hproper : P ≠ univ) (hs : s ∈ sphere x (clearance P x))
    (hsN : s ∉ closure (medialNearArc hp hx hy hproper))
    (hover : dist x y < clearance P x+clearance P y)
    {α β : ℝ} (hβ : 0 < β) (hβα : β < α) (hαπ : α < Real.pi/2) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let M := fun w : Plane => bishopMobius (e x) (e s) (e w)
    ∀ m ∈ sphere (e x) (clearance P x), ∀ δ ∈ Ioo 0 Real.pi,
      let f := supportCircleRotation (e x) m
      let a := (bishopMobius (e x) (e s) (f (-δ))).re
      let b := (bishopMobius (e x) (e s) (f δ)).re
      e '' medialNearArc hp hx hy hproper = f '' Ioo (-δ) δ →
      ∀ (σ τ : Curve) (c d : ℝ), c < d →
      cutInterior σ = cutInterior (planeBentCrosscut (e x) (e s) a b α) →
      (∀ t ∈ ({c,d} : Set ℝ), ∃ w ∈ sphere x (clearance P x) ∩ closedBall y (clearance P y),
        diskPoleCoordinate x s w = t) →
      (∀ w ∈ cutInterior τ, 0 < (M w).im → M w ∈ halfPlaneBentArc c d β '' Ioo 0 1) →
      Disjoint (cutInterior σ) (cutInterior τ) := by
  intro e M m hm δ hδ f a b hnear σ τ c d hcd hσ hends hτ
  obtain ⟨w,hw,he⟩ := hends c (mem_insert _ _)
  obtain ⟨v,hv,he'⟩ := hends d (mem_insert_of_mem _ rfl)
  have hc := closedDisk_root_intercept_in_top_interval hp hx hy hproper hover hs hsN
    m hm δ hδ hnear w hw
  have hd := closedDisk_root_intercept_in_top_interval hp hx hy hproper hover hs hsN
    m hm δ hδ hnear v hv
  rw [he] at hc
  rw [he'] at hd
  have hab : a < b := hc.1.trans_lt (hcd.trans_le hd.2)
  have hS : e s ≠ e x := by
    apply e.injective.ne
    intro he
    have h := mem_sphere.mp hs
    rw [he,dist_self] at h
    exact (clearance_pos hp.1 hproper hx.1).ne' h.symm
  apply disjoint_left.mpr
  intro z hz hzt
  rw [hσ] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  let u := halfPlaneBentArc a b α t
  have him := halfPlaneBentArc_im_pos hab (hβ.trans hβα) hαπ ht
  have hreg : u ≠ -I := by intro h; change 0 < u.im at him; rw [h] at him; norm_num at him
  have hM : M (planeBentCrosscut (e x) (e s) a b α t) = u := by
    change bishopMobius _ _ (e (e.symm _)) = u
    rw [e.apply_symm_apply]
    exact bishopMobius_bishopMobiusInverse hS hreg
  have hh := hτ _ hzt (hM ▸ him)
  rw [hM] at hh
  exact disjoint_left.mp (disjoint_halfPlaneBentArc_images hc.1 hcd hd.2 hβ hβα hαπ)
    (mem_image_of_mem _ ht) hh
private theorem real_intercepts_of_visible_circle_arc_Mo510489_BishopAncestorBarrier {g : ℝ → ℂ} {c d β : ℝ}
    (hcd : c < d) (hβ : 0 < β) (hβπ : β < Real.pi/2)
    (hc : ContinuousOn g interval) (hinj : InjOn g interval)
    (h₀ : (g 0).im ≤ 0) (h₁ : (g 1).im ≤ 0)
    (hsphere : MapsTo g interval (sphere (halfPlaneArcCenter c d β) (arcRadius c d β)))
    {t : ℝ} (ht : t ∈ Ioo 0 1) (hpos : 0 < (g t).im) :
    ∀ r ∈ ({c,d} : Set ℝ), ∃ u ∈ interval, g u = (r : ℂ) := by
  let f := fun t => (g t).im
  have hf : ContinuousOn f interval := Complex.continuous_im.comp_continuousOn hc
  have hleft : Icc 0 t ⊆ interval := fun _ hs => ⟨hs.1,hs.2.trans ht.2.le⟩
  have hright : Icc t 1 ⊆ interval := fun _ hs => ⟨ht.1.le.trans hs.1,hs.2⟩
  obtain ⟨u,hu,heu⟩ := intermediate_value_Icc ht.1.le (hf.mono hleft)
    (show (0 : ℝ) ∈ Icc (f 0) (f t) from ⟨h₀,hpos.le⟩)
  obtain ⟨v,hv,hev⟩ := intermediate_value_Icc' ht.2.le (hf.mono hright)
    (show (0 : ℝ) ∈ Icc (f 1) (f t) from ⟨h₁,hpos.le⟩)
  have hune : u ≠ v := by
    intro he
    have hut := le_antisymm hu.2 (he ▸ hv.1)
    exact hpos.ne' (hut ▸ heu)
  have hU := (halfPlaneArcCircle_real_or_visible hcd hβ hβπ (hsphere (hleft hu))).1 heu
  have hV := (halfPlaneArcCircle_real_or_visible hcd hβ hβπ (hsphere (hright hv))).1 hev
  have hUV : (g u).re ≠ (g v).re := fun he =>
    hune (hinj (hleft hu) (hright hv) (Complex.ext he (heu.trans hev.symm)))
  have rep {i : ℝ} (hi : i ∈ interval) (hz : f i = 0) {r : ℝ} (he : (g i).re = r) :
      ∃ u ∈ interval, g u = (r : ℂ) := ⟨i,hi,Complex.ext he hz⟩
  rintro r (rfl|hr)
  · rcases hU with hu'|hu'
    · exact rep (hleft hu) heu hu'
    · rcases hV with hv'|hv'
      · exact rep (hright hv) hev hv'
      · exact (hUV (hu'.trans hv'.symm)).elim
  · obtain rfl : r = d := hr
    rcases hU with hu'|hu'
    · rcases hV with hv'|hv'
      · exact (hUV (hu'.trans hv'.symm)).elim
      · exact rep (hright hv) hev hv'
    · exact rep (hleft hu) heu hu'
theorem disjoint_topCut_of_descendant_circle {P : Set Plane} (hp : JordanPolygon P)
    {x y s : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x})
    (hproper : P ≠ univ) (hs : s ∈ sphere x (clearance P x))
    (hsN : s ∉ closure (medialNearArc hp hx hy hproper))
    (hsafe : s ∉ closedBall y (clearance P y))
    {α β : ℝ} (hβ : 0 < β) (hβα : β < α) (hαπ : α < Real.pi/2) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let M := fun w : Plane => bishopMobius (e x) (e s) (e w)
    ∀ m ∈ sphere (e x) (clearance P x), ∀ δ ∈ Ioo 0 Real.pi,
      let f := supportCircleRotation (e x) m
      let a := (bishopMobius (e x) (e s) (f (-δ))).re
      let b := (bishopMobius (e x) (e s) (f δ)).re
      e '' medialNearArc hp hx hy hproper = f '' Ioo (-δ) δ →
      ∀ (σ τ : Curve) (c d : ℝ), c < d → IsCrosscut P τ →
      MapsTo τ interval (closedBall y (clearance P y)) →
      cutInterior σ = cutInterior (planeBentCrosscut (e x) (e s) a b α) →
      MapsTo (fun t => M (τ t)) interval (sphere (halfPlaneArcCenter c d β) (arcRadius c d β)) →
      Disjoint (cutInterior σ) (cutInterior τ) := by
  intro e M m hm δ hδ f a b hnear σ τ c d hcd hτ hball hσ hcircle
  let g := fun t => M (τ t)
  have hn (t : ℝ) (ht : t ∈ interval) : e (τ t) ≠ e s := fun he => hsafe (e.injective he ▸ hball ht)
  have hR : ‖e s-e x‖ = clearance P x := by
    rw [← dist_eq_norm,e.isometry.dist_eq]; exact mem_sphere.mp hs
  have hqx := sub_ne_zero.mp (norm_pos_iff.mp (hR ▸ clearance_pos hp.1 hproper hx.1))
  have hecont : ContinuousOn (fun t => e (τ t)) interval := e.continuous.comp_continuousOn hτ.1
  have hMcont : ContinuousOn g interval := by
    intro t ht
    exact ContinuousAt.comp_continuousWithinAt (f := fun v : ℝ => e (τ v))
      (hasDerivAt_bishopMobius (x := e x) (hn t ht)).continuousAt (hecont t ht)
  have hMinj : InjOn g interval := by
    intro t ht u hu he
    have h := congrArg (bishopMobiusInverse (e x) (e s)) he
    change bishopMobiusInverse _ _ (bishopMobius _ _ (e (τ t))) =
      bishopMobiusInverse _ _ (bishopMobius _ _ (e (τ u))) at h
    rw [bishopMobiusInverse_bishopMobius hqx (hn t ht),bishopMobiusInverse_bishopMobius hqx (hn u hu)] at h
    exact hτ.2.1 ht hu (e.injective h)
  have hbelow {t : ℝ} (ht : t ∈ interval) (hfront : τ t ∈ frontier P) : (g t).im ≤ 0 := by
    by_contra! h
    have hlt := (bishopMobius_im_pos_iff (hn t ht)).mp h
    rw [hR,← dist_eq_norm,e.isometry.dist_eq] at hlt
    exact disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) hfront
      (ball_clearance_subset P x (mem_ball.mpr hlt))
  have hf : Continuous f := by
    change Continuous (fun t => supportCircleRotation _ _ t)
    simp only [supportCircleRotation_apply]
    fun_prop
  have hcl : f '' Icc (-δ) δ ⊆ closure (e '' medialNearArc hp hx hy hproper) := by
    rw [hnear,← closure_Ioo (show -δ ≠ δ by linarith [hδ.1])]
    exact image_closure_subset_closure_image hf
  have hmiss : e s ∉ f '' Icc (-δ) δ := by
    intro h
    have hh := image_closure_subset_closure_image e.symm.continuous (mem_image_of_mem e.symm (hcl h))
    rw [e.symm_apply_apply,← image_comp,e.symm_comp_self,image_id] at hh
    exact hsN hh
  have hmR : ‖m-e x‖ = clearance P x := by rw [← dist_eq_norm]; exact mem_sphere.mp hm
  have hspan : -δ < δ := by linarith [hδ.1]
  have hab : a < b := bishopMobius_re_strictMonoOn_rotated_gap
    (hmR ▸ clearance_pos hp.1 hproper hx.1) (hR.trans hmR.symm) hmiss
    (left_mem_Icc.mpr hspan.le) (right_mem_Icc.mpr hspan.le) hspan
  by_contra hfail
  obtain ⟨w,hw,hwt⟩ := not_disjoint_iff_nonempty_inter.mp hfail
  obtain ⟨t,ht,het⟩ := hwt
  obtain ⟨u,hu,heu⟩ := hσ ▸ hw
  have him := halfPlaneBentArc_im_pos hab (hβ.trans hβα) hαπ hu
  have hreg : halfPlaneBentArc a b α u ≠ -I := by intro he; rw [he] at him; norm_num at him
  have hM : g t = halfPlaneBentArc a b α u := by
    dsimp only [g]
    rw [het,← heu]
    change bishopMobius _ _ (e (e.symm _)) = _
    rw [e.apply_symm_apply]
    exact bishopMobius_bishopMobiusInverse hqx hreg
  have hp₀ : (g 0).im ≤ 0 := hbelow (left_mem_Icc.mpr zero_le_one) hτ.2.2.1
  have hp₁ : (g 1).im ≤ 0 := hbelow (right_mem_Icc.mpr zero_le_one) hτ.2.2.2.1
  have hends := real_intercepts_of_visible_circle_arc_Mo510489_BishopAncestorBarrier hcd hβ (hβα.trans hαπ)
    hMcont hMinj hp₀ hp₁ hcircle ht (hM ▸ him)
  have hphys : τ t ∈ ball x (clearance P x) := by
    have hi := (bishopMobius_im_pos_iff (hn t (Ioo_subset_Icc_self ht))).mp (hM ▸ him)
    rwa [hR,← dist_eq_norm,e.isometry.dist_eq] at hi
  have hover : dist x y < clearance P x + clearance P y := by
    have hh := dist_triangle x (τ t) y
    rw [dist_comm x (τ t)] at hh
    exact hh.trans_lt (add_lt_add_of_lt_of_le (mem_ball.mp hphys) (mem_closedBall.mp (hball (Ioo_subset_Icc_self ht))))
  apply hfail
  apply disjoint_topCut_of_smaller_crossing_angle hp hx hy hproper hs hsN hover
    hβ hβα hαπ m hm δ hδ hnear σ τ c d hcd hσ
  · intro r hr
    obtain ⟨v,hv,he⟩ := hends r hr
    refine ⟨τ v,⟨?_,hball hv⟩,congrArg Complex.re he⟩
    rw [mem_sphere,← e.isometry.dist_eq,dist_eq_norm,← hR]
    exact (bishopMobius_im_eq_zero_iff (hn v hv)).mp (by change (g v).im = 0; rw [he]; rfl)
  · rintro _ ⟨t,ht,rfl⟩ him
    exact (halfPlaneArcCircle_real_or_visible hcd hβ (hβα.trans hαπ) (hcircle (Ioo_subset_Icc_self ht))).2 him
theorem disjoint_cuts_of_disjoint_support_disks {P : Set Plane} {x y : Plane}
    {σ τ : Curve} (hσ : cutInterior σ ⊆ ball x (clearance P x))
    (hτ : cutInterior τ ⊆ ball y (clearance P y)) (hd : clearance P x+clearance P y ≤ dist x y) :
    Disjoint (cutInterior σ) (cutInterior τ) := (ball_disjoint_ball hd).mono hσ hτ
end
end Mo510489
end

-- === MOD: Mo510489.BishopChordBarrier ===
section
namespace Mo510489
open Set Metric Complex
open scoped ComplexConjugate
noncomputable section
private theorem midpoint_height_le {m h φ : ℝ}
    (hA : m-h*Real.sin φ ≤ 0) (hB : m+h*Real.sin φ ≤ 0) :
    m ≤ -h * |Real.sin φ| := by
  rcases le_total 0 (Real.sin φ) with h₁|h₁
  · rw [abs_of_nonneg h₁]
    linarith
  · rw [abs_of_nonpos h₁]
    linarith
theorem downward_chord_cap_below {m : ℂ} {h φ γ : ℝ} (hh : 0 < h)
    (hcos : 0 ≤ Real.cos φ) (hγ : 0 < γ) (hγπ : γ < Real.pi/2)
    (hA : m.im-h*Real.sin φ ≤ 0) (hB : m.im+h*Real.sin φ ≤ 0)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (m + exp ((φ:ℂ)*I) * conj (halfPlaneBentArc (-h) h γ t)).im ≤ 0 := by
  let w := halfPlaneBentArc (-h) h γ t
  have hr := halfPlaneBentArc_inside_diameter_disk (a := -h) (b := h) (by linarith) hγ hγπ ht
  have hnorm : ‖w‖ < h := by
    simpa [w,show (h - -h)/2 = h by ring] using mem_ball.mp hr
  have hre := (Complex.abs_re_le_norm w).trans hnorm.le
  have him : 0 ≤ w.im := (halfPlaneBentArc_im_pos (a := -h) (b := h) (by linarith) hγ hγπ ht).le
  have hprod : w.re * Real.sin φ ≤ h * |Real.sin φ| := calc
    _ ≤ |w.re * Real.sin φ| := le_abs_self _
    _ = |w.re| * |Real.sin φ| := abs_mul ..
    _ ≤ _ := mul_le_mul_of_nonneg_right hre (abs_nonneg _)
  change (m + exp ((φ:ℂ)*I) * conj w).im ≤ 0
  simp only [add_im,mul_im,exp_ofReal_mul_I_re,exp_ofReal_mul_I_im,conj_im,conj_re]
  nlinarith only [hprod,midpoint_height_le hA hB,mul_nonneg hcos him]
theorem upward_chord_cap_crossing_angle {C w : ℂ} {m h r φ δ α ε γ : ℝ}
    (hr : 0 < r) (hδ : 0 ≤ δ) (hε : 0 < ε) (hεα : ε < α) (hαπ : α < Real.pi/2)
    (hang : ε = δ + |φ|) (hbend : γ = α-δ) (hwidth : h = r * Real.sin γ)
    (hA : m-h*Real.sin φ ≤ 0) (hB : m+h*Real.sin φ ≤ 0)
    (hC : C.im = m - r * Real.cos γ * Real.cos φ)
    (hw : w ∈ sphere C r) (hvisible : 0 < w.im) :
    ∃ a b β : ℝ, a < b ∧ 0 < β ∧ β ≤ α-ε ∧ β < α ∧
      halfPlaneArcCenter a b β = C ∧ arcRadius a b β = r := by
  have hγ : 0 < γ := by linarith [abs_nonneg φ]
  have hγπ : γ < Real.pi := by linarith [Real.pi_pos]
  have hsγ := Real.sin_pos_of_pos_of_lt_pi hγ hγπ
  have hφ : |φ| ≤ Real.pi := by linarith [Real.pi_pos]
  have hmid := midpoint_height_le hA hB
  have hcent : C.im ≤ -r * Real.cos (α-ε) := by
    rw [show α-ε = γ-|φ| by linarith,Real.cos_sub,Real.cos_abs,
      ← Real.abs_sin_eq_sin_abs_of_abs_le_pi hφ]
    rw [hwidth] at hmid
    nlinarith only [hmid,hC]
  have hv : w.im - C.im ≤ r := by
    have hd : ‖w - C‖ = r := by simpa only [mem_sphere,dist_eq_norm] using hw
    exact (le_abs_self _).trans ((Complex.abs_im_le_norm (w-C)).trans_eq hd)
  let u := -C.im/r
  have hcu : Real.cos (α-ε) ≤ u := (le_div_iff₀ hr).mpr (by linarith [mul_comm r (Real.cos (α-ε))])
  have hu : u < 1 := (div_lt_iff₀ hr).mpr (by linarith)
  let β := Real.arccos u
  have hβ : 0 < β := Real.arccos_pos.mpr hu
  have hβα : β ≤ α-ε := by
    have h := Real.antitone_arccos hcu
    rwa [Real.arccos_cos (by linarith) (by linarith [Real.pi_pos])] at h
  have hβcos : Real.cos β = u := Real.cos_arccos ((Real.neg_one_le_cos _).trans hcu) hu.le
  have hβsin := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith [Real.pi_pos])
  let a := C.re-r*Real.sin β
  let b := C.re+r*Real.sin β
  have hrad : arcRadius a b β = r := by dsimp [arcRadius,a,b]; field_simp [hβsin.ne']; ring
  refine ⟨a,b,β,by dsimp [a,b]; linarith [mul_pos hr hβsin],hβ,hβα,by linarith,?_,hrad⟩
  apply Complex.ext
  · change (a+b)/2 = C.re
    dsimp [a,b]; ring
  · change -(arcRadius a b β*Real.cos β) = C.im
    rw [hrad,hβcos]
    dsimp [u]; field_simp [hr.ne']
theorem disjoint_topCut_of_oriented_chord_cap {P : Set OMA.S_mo_510489.Plane}
    (hp : JordanPolygon P) {x y s : OMA.S_mo_510489.Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ) (hs : s ∈ sphere x (clearance P x))
    (hsN : s ∉ closure (medialNearArc hp hx hy hproper))
    (hsafe : s ∉ closedBall y (clearance P y)) {α ε : ℝ}
    (hε : 0 < ε) (hεα : ε < α) (hαπ : α < Real.pi/2) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let M := fun w : OMA.S_mo_510489.Plane => bishopMobius (e x) (e s) (e w)
    ∀ m ∈ sphere (e x) (clearance P x), ∀ θ ∈ Ioo 0 Real.pi,
      let f := supportCircleRotation (e x) m
      let a := (bishopMobius (e x) (e s) (f (-θ))).re
      let b := (bishopMobius (e x) (e s) (f θ)).re
      e '' medialNearArc hp hx hy hproper = f '' Ioo (-θ) θ →
      ∀ {σ τ : OMA.S_mo_510489.Curve}, OMA.S_mo_510489.IsCrosscut P τ →
      MapsTo τ OMA.S_mo_510489.interval (closedBall y (clearance P y)) →
      cutInterior σ = cutInterior (planeBentCrosscut (e x) (e s) a b α) →
      ∀ {c : ℂ} {h φ : ℝ}, 0 < h → 0 ≤ Real.cos φ →
      c.im-h*Real.sin φ ≤ 0 → c.im+h*Real.sin φ ≤ 0 →
      ((∃ δ : ℝ, 0 ≤ δ ∧ ε = δ + |φ| ∧
        MapsTo (M ∘ τ) (Ioo (0:ℝ) 1)
          ((fun w => c + exp ((φ:ℂ)*I)*w) '' (halfPlaneBentArc (-h) h (α-δ) '' Ioo 0 1))) ∨
      (∃ γ : ℝ, 0 < γ ∧ γ < Real.pi/2 ∧
        MapsTo (M ∘ τ) (Ioo (0:ℝ) 1)
          ((fun w => c + exp ((φ:ℂ)*I)*conj w) '' (halfPlaneBentArc (-h) h γ '' Ioo 0 1)))) →
      Disjoint (cutInterior σ) (cutInterior τ) := by
  intro e M m hm θ hθ f a b hgap σ τ hτ hball hσ c h φ hh hcos hA hB hcaps
  by_contra hdis
  obtain ⟨w,hwσ,hwτ⟩ := not_disjoint_iff_nonempty_inter.mp hdis
  obtain ⟨u,hu,heu⟩ := hσ ▸ hwσ
  obtain ⟨t,ht,het⟩ := hwτ
  have hR : ‖e s - e x‖ = clearance P x := by rw [← dist_eq_norm,e.isometry.dist_eq]; exact mem_sphere.mp hs
  have hqx := sub_ne_zero.mp (norm_pos_iff.mp (hR ▸ clearance_pos hp.1 hproper hx.1))
  have hmc : ‖m-e x‖ = clearance P x := by rw [← dist_eq_norm]; exact mem_sphere.mp hm
  have hθ' : -θ < θ := by linarith [hθ.1]
  have hF : Continuous f := by
    change Continuous (fun t => supportCircleRotation _ _ t)
    simp only [supportCircleRotation_apply]
    fun_prop
  have hs' : e s ∉ f '' Icc (-θ) θ := by
    intro hh
    rw [← closure_Ioo hθ'.ne] at hh
    have he := image_closure_subset_closure_image hF hh
    rw [← hgap] at he
    apply hsN
    have hpre := image_closure_subset_closure_image e.symm.continuous (mem_image_of_mem e.symm he)
    rw [e.symm_apply_apply, ← image_comp, e.symm_comp_self, image_id] at hpre
    exact hpre
  have hab : a < b := bishopMobius_re_strictMonoOn_rotated_gap
    (hmc ▸ clearance_pos hp.1 hproper hx.1) (hR.trans hmc.symm) hs'
    ⟨le_rfl,hθ'.le⟩ ⟨hθ'.le,le_rfl⟩ hθ'
  have huPos := halfPlaneBentArc_im_pos hab (hε.trans hεα) hαπ hu
  have hn : halfPlaneBentArc a b α u ≠ -I := by intro he; rw [he] at huPos; norm_num at huPos
  have hMv : M (τ t) = halfPlaneBentArc a b α u := by
    rw [het,← heu]
    change bishopMobius _ _ (e (e.symm _)) = _
    rw [e.apply_symm_apply]
    exact bishopMobius_bishopMobiusInverse hqx hn
  have hvis : 0 < (M (τ t)).im := hMv ▸ huPos
  rcases hcaps with ⟨δ,hδ,hε',hcap⟩ | ⟨γ,hγ,hγπ,hcap⟩
  · let γ := α-δ
    have hγ : 0 < γ := by dsimp only [γ]; linarith [abs_nonneg φ]
    have hγπ : γ < Real.pi/2 := by dsimp only [γ]; linarith
    let r := arcRadius (-h) h γ
    have hr : 0 < r := arcRadius_pos (by linarith) hγ hγπ
    let q := exp ((φ:ℂ)*I)
    let C := c+q*halfPlaneArcCenter (-h) h γ
    have hC : C.im = c.im-r*Real.cos γ*Real.cos φ := by
      change (c+q*⟨(-h+h)/2,-(r*Real.cos γ)⟩).im = _
      simp only [q,add_im,mul_im,exp_ofReal_mul_I_re,exp_ofReal_mul_I_im]
      ring
    have hrad : h = r*Real.sin γ := by
      have hsine := Real.sin_pos_of_pos_of_lt_pi hγ (by linarith [Real.pi_pos])
      dsimp only [r,arcRadius]
      field_simp [hsine.ne']
      ring
    have hsphere : ∀ v ∈ Ioo (0:ℝ) 1, M (τ v) ∈ sphere C r := by
      intro v hv
      obtain ⟨_,⟨j,_,rfl⟩,he⟩ := hcap hv
      change c+q*halfPlaneBentArc (-h) h γ j = M (τ v) at he
      rw [← he,mem_sphere,dist_eq_norm,show c+q*halfPlaneBentArc (-h) h γ j-C =
        q*(halfPlaneBentArc (-h) h γ j-halfPlaneArcCenter (-h) h γ) by dsimp only [C]; ring,
        norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,← dist_eq_norm]
      exact mem_sphere.mp (halfPlaneBentArc_mem_sphere _ _ _ _ hr.le)
    have hcont : ContinuousOn (M ∘ τ) OMA.S_mo_510489.interval := by
      have hecont : ContinuousOn (fun t => e (τ t)) OMA.S_mo_510489.interval :=
        e.continuous.comp_continuousOn hτ.1
      intro v hv
      have hn' : e (τ v) ≠ e s := fun he => hsafe (e.injective he ▸ hball hv)
      exact ContinuousAt.comp_continuousWithinAt (f := fun v : ℝ => e (τ v))
        (hasDerivAt_bishopMobius (x := e x) hn').continuousAt (hecont v hv)
    have hsphere' : MapsTo (M ∘ τ) OMA.S_mo_510489.interval (sphere C r) := by
      have hcl : closure (Ioo (0:ℝ) 1) = OMA.S_mo_510489.interval := closure_Ioo zero_ne_one
      rw [← hcl]
      have h := (show MapsTo (M ∘ τ) (Ioo (0:ℝ) 1) (sphere C r) from hsphere).closure_of_continuousOn
        (hcl.symm ▸ hcont)
      simpa only [isClosed_sphere.closure_eq] using h
    obtain ⟨l,u,β,hlu,hβ,_,hβα,hc,hr'⟩ := upward_chord_cap_crossing_angle hr hδ hε hεα hαπ
      hε' (show γ = α-δ from rfl) hrad hA hB hC (hsphere t ht) hvis
    exact hdis (disjoint_topCut_of_descendant_circle hp hx hy hproper hs hsN hsafe hβ hβα hαπ
      m hm θ hθ hgap σ τ l u hlu hτ hball hσ (hc.symm ▸ hr'.symm ▸ hsphere'))
  · obtain ⟨_,⟨j,hj,rfl⟩,he⟩ := hcap ht
    apply hvis.not_ge
    change c + exp ((φ:ℂ)*I)*conj (halfPlaneBentArc (-h) h γ j) = M (τ t) at he
    rw [← he]
    exact downward_chord_cap_below hh hcos hγ hγπ hA hB hj
end
end Mo510489
end

-- === MOD: Mo510489.BishopUnitBentCap ===
section
namespace Mo510489
open Complex Set Metric
noncomputable section
private def turn (t : ℝ) := Complex.exp ((t : ℂ)*I)
private def chordRatio (a b z : ℂ) := (z-a)/(b-z)
private theorem ratio_im {a b : ℝ} {z : ℂ} :
    (chordRatio a b z).im = (b-a)*z.im / Complex.normSq ((b:ℂ)-z) := by
  rw [chordRatio,Complex.div_im]
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,zero_sub]
  ring
private theorem mem_bent_iff_ray {a b η : ℝ} (hab : a < b) (hη : 0 < η)
    (hπ : η < Real.pi/2) (z : ℂ) :
    z ∈ halfPlaneBentArc a b η '' Ioo (0:ℝ) 1 ↔ ∃ l : ℝ, 0 < l ∧ chordRatio a b z = l * turn η := by
  let v := chordRatio a b z
  have hs := Real.sin_pos_of_pos_of_lt_pi hη (by linarith [Real.pi_pos])
  have hT : (turn η).re = Real.cos η := Complex.exp_ofReal_mul_I_re _
  have hI : (turn η).im = Real.sin η := Complex.exp_ofReal_mul_I_im _
  rw [mem_halfPlaneBentArc_image_iff hab hη hπ]
  constructor
  · rintro ⟨hz,he⟩
    have hne : (b:ℂ) ≠ z := fun h => hz.ne' (by rw [← h]; rfl)
    have hm : 0 < v.im := by
      rw [show v.im = _ from ratio_im]
      exact div_pos (mul_pos (sub_pos.mpr hab) hz) (Complex.normSq_pos.mpr (sub_ne_zero.mpr hne))
    refine ⟨v.im/Real.sin η,div_pos hm hs,Complex.ext ?_ ?_⟩
    · change v.re = _
      rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,hT,zero_mul,sub_zero]
      change Real.cos η * v.im = Real.sin η * v.re at he
      field_simp [hs.ne']
      linarith
    · change v.im = _
      rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,hI,zero_mul,add_zero]
      field_simp
  · rintro ⟨l,hl,he⟩
    have hu : 0 < (chordRatio a b z).im := by
      rw [he,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,hI,zero_mul,add_zero]
      exact mul_pos hl hs
    refine ⟨?_,?_⟩
    · rw [ratio_im] at hu
      exact pos_of_mul_pos_right ((div_pos_iff.mp hu).resolve_right
        (fun h => (Complex.normSq_nonneg _).not_gt h.2) |>.1) (sub_nonneg.mpr hab.le)
    · change Real.cos η * (chordRatio a b z).im = Real.sin η * (chordRatio a b z).re
      rw [he,Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,hI,hT]
      ring
private theorem ratio_under_bishop {x q A B z : ℂ} (hq : q ≠ x) (ha : A ≠ q) (hb : B ≠ q)
    (hz : z ≠ q) (hB : B ≠ z) :
    chordRatio (bishopMobius x q A) (bishopMobius x q B) (bishopMobius x q z) =
      chordRatio A B z * ((B-q)/(A-q)) := by
  have hsub {s t : ℂ} (hs : s ≠ q) (ht : t ≠ q) :
      bishopMobius x q s - bishopMobius x q t =
        (2*I*(q-x))*(s-t)/((s-q)*(t-q)) := by
    rw [bishopMobius_eq_inv hs,bishopMobius_eq_inv ht]
    field_simp [sub_ne_zero.mpr hs,sub_ne_zero.mpr ht]
    ring
  rw [chordRatio,hsub hz ha,hsub hb hz,chordRatio]
  field_simp [I_ne_zero,sub_ne_zero.mpr hq,sub_ne_zero.mpr ha,sub_ne_zero.mpr hb,
    sub_ne_zero.mpr hz,sub_ne_zero.mpr hB]
private theorem unit_contact_chart {c s : ℝ} (hc : 0 < c) (hcs : s^2+c^2=1) :
    bishopMobius 0 (-1) (⟨c,s⟩ : ℂ) = (s/(1+c) : ℝ) := by
  have hn : (⟨c,s⟩ : ℂ) - (-1) ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp at he
    linarith
  have h1 : 1+c ≠ 0 := by positivity
  simp only [bishopMobius,sub_zero,← sub_eq_add_neg]
  rw [mul_div_assoc',Complex.ofReal_div,div_eq_div_iff hn (by exact_mod_cast h1)]
  apply Complex.ext
  · simp [Complex.mul_re,Complex.mul_im,add_comm]
  · simp only [Complex.mul_im, Complex.mul_re, Complex.neg_im, Complex.neg_re,
      Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im]
    nlinarith only [hcs]
theorem unit_bent_cut_mem_chord_cap {δ α : ℝ} (hδ : 0 < δ) (hδα : δ < α)
    (hαπ : α < Real.pi/2) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    let k := Real.sin δ / (1+Real.cos δ)
    let u := halfPlaneBentArc (-k) k α t
    let z := bishopMobiusInverse 0 (-1) u
    (-I*(z-(Real.cos δ : ℂ))) ∈ halfPlaneBentArc (-Real.sin δ) (Real.sin δ) (α-δ) '' Ioo (0:ℝ) 1 := by
  intro k u z
  let c := Real.cos δ
  let s := Real.sin δ
  let A : ℂ := ⟨c,-s⟩
  let B : ℂ := ⟨c,s⟩
  let Z := -I*(z-(c:ℂ))
  have hα := hδ.trans hδα
  have hδπ := hδα.trans hαπ
  have hg := sub_pos.mpr hδα
  have hgπ : α-δ < Real.pi/2 := by linarith
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hδπ⟩
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  have hcs : s^2+c^2=1 := Real.sin_sq_add_cos_sq _
  have hk : 0 < k := div_pos hs (by dsimp only [c] at hc; positivity)
  have ha : A ≠ -1 := fun h => by have hh := congrArg Complex.re h; change c = -1 at hh; linarith
  have hb : B ≠ -1 := fun h => by have hh := congrArg Complex.re h; change c = -1 at hh; linarith
  have hA : bishopMobius 0 (-1) A = (-k:ℝ) := by
    simpa [A,k,c,s,neg_div] using unit_contact_chart (c := c) (s := -s) hc (by simpa using hcs)
  have hB : bishopMobius 0 (-1) B = (k:ℝ) := unit_contact_chart hc hcs
  have hup := halfPlaneBentArc_im_pos (show -k<k by linarith) hα hαπ ht
  change 0 < u.im at hup
  have hune : u ≠ -I := fun h => by rw [h] at hup; norm_num at hup
  have hz : z ≠ -1 := bishopMobiusInverse_ne_pole (by norm_num) hune
  have hMz : bishopMobius 0 (-1) z = u := bishopMobius_bishopMobiusInverse (by norm_num) hune
  have hBz : B ≠ z := by
    intro h
    have hh := hB.symm.trans ((congrArg (bishopMobius 0 (-1)) h).trans hMz)
    exact hup.ne' (by rw [← hh]; rfl)
  have hrot : (B-(-1))/(A-(-1)) = turn δ := by
    apply (div_eq_iff (sub_ne_zero.mpr ha)).mpr
    apply Complex.ext <;>
      simp [A,B,turn,Complex.mul_re,Complex.mul_im,c,s] <;> nlinarith only [Real.sin_sq_add_cos_sq δ]
  have hphys : chordRatio A B z = chordRatio (-s:ℝ) s Z := by
    have hbot : (s:ℂ)-Z = -I*(B-z) := by
      dsimp only [Z,B]; apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,sub_eq_add_neg]
    have htop : Z-((-s:ℝ):ℂ) = -I*(z-A) := by
      dsimp only [Z,A]; apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
    rw [chordRatio,chordRatio,htop,hbot]
    field_simp [I_ne_zero,sub_ne_zero.mpr hBz]
  have he := ratio_under_bishop (x:=0) (q:=(-1)) (by norm_num) ha hb hz hBz
  rw [hA,hB,hMz,hrot,hphys] at he
  obtain ⟨l,hl,hline⟩ := (mem_bent_iff_ray (show -k<k by linarith) hα hαπ u).mp (mem_image_of_mem _ ht)
  apply (mem_bent_iff_ray (show -s<s by linarith) hg hgπ Z).mpr
  refine ⟨l,hl,?_⟩
  apply mul_right_cancel₀ (Complex.exp_ne_zero ((δ:ℂ)*I))
  change chordRatio (-s:ℝ) s Z * turn δ = (l:ℂ)*turn (α-δ)*turn δ
  rw [← he,hline,mul_assoc]
  congr 1
  rw [turn,turn,turn,← Complex.exp_add]
  congr 1
  push_cast
  ring
theorem rotated_bent_cut_mem_chord_cap {Y k w : ℂ} (hk : k ≠ 0)
    {δ α : ℝ} (hδ : 0 < δ) (hδα : δ < α) (hαπ : α < Real.pi/2)
    (hw : w ≠ Y-k) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hcut : let l := Real.sin δ / (1 + Real.cos δ)
      bishopMobius Y (Y-k) w = halfPlaneBentArc (-l) l α t) :
    (-I * ((w-Y)/k - (Real.cos δ : ℂ))) ∈
      halfPlaneBentArc (-Real.sin δ) (Real.sin δ) (α-δ) '' Ioo (0:ℝ) 1 := by
  let z := (w-Y)/k
  have hz : z ≠ -1 := by
    intro h
    have h' := (div_eq_iff hk).mp h
    exact hw (by linear_combination h')
  have hY : Y+k*0 = Y := by ring
  have hP : Y+k*(-1) = Y-k := by ring
  have hW : Y+k*z = w := by dsimp only [z]; field_simp; ring
  have he := bishopMobius_similarity Y k 0 (-1) z hk
  rw [hY,hP,hW,hcut] at he
  have hzinv := bishopMobiusInverse_bishopMobius (x := (0:ℂ)) (q := -1) (by norm_num) hz
  rw [← he] at hzinv
  simpa only [hzinv] using unit_bent_cut_mem_chord_cap hδ hδα hαπ ht
theorem rotated_gap_tip_coordinate {C k : ℂ} (hk : k ≠ 0) {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi/2) :
    let s := Real.sin δ/(1+Real.cos δ)
    bishopMobius C (C-k) (C+k*exp ((-δ:ℂ)*I)) = (-s:ℝ) ∧
      bishopMobius C (C-k) (C+k*exp ((δ:ℂ)*I)) = (s:ℝ) := by
  intro s
  have hC : C+k*0 = C := by ring
  have hp : C+k*(-1) = C-k := by ring
  have hc : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hδπ⟩
  have hleft : exp ((-δ:ℂ)*I) = ⟨Real.cos δ,-Real.sin δ⟩ := by
    apply Complex.ext
    · rw [← Complex.ofReal_neg,Complex.exp_ofReal_mul_I_re,Real.cos_neg]
    · rw [← Complex.ofReal_neg,Complex.exp_ofReal_mul_I_im,Real.sin_neg]
  have hright : exp ((δ:ℂ)*I) = ⟨Real.cos δ,Real.sin δ⟩ := by
    apply Complex.ext <;> simp [Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  constructor
  · have h := bishopMobius_similarity C k 0 (-1) (exp ((-δ:ℂ)*I)) hk
    rw [hC,hp] at h
    rw [h]
    rw [hleft]
    simpa only [s,neg_div] using unit_contact_chart (s := -Real.sin δ) hc (by
      rw [neg_sq]; exact Real.sin_sq_add_cos_sq _)
  · have h := bishopMobius_similarity C k 0 (-1) (exp ((δ:ℂ)*I)) hk
    rw [hC,hp] at h
    rw [h,hright]
    exact unit_contact_chart hc (Real.sin_sq_add_cos_sq _)
theorem lower_disk_bent_cut_in_rotated_cap {C w : ℂ} {r φ δ α : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) (hδα : δ < α) (hαπ : α < Real.pi/2) :
    let E := exp ((φ:ℂ)*I)
    let k := (r:ℂ)*(-I)*E
    let l := Real.sin δ/(1+Real.cos δ)
    let h := r*Real.sin δ
    let m := C+k*Real.cos δ
    ∀ t ∈ Ioo (0:ℝ) 1, w ≠ C-k →
      bishopMobius C (C-k) w = halfPlaneBentArc (-l) l α t →
      w ∈ (fun u => m+E*u) '' (halfPlaneBentArc (-h) h (α-δ) '' Ioo 0 1) := by
  intro E k l h m t ht hw hcut
  have hnon : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hk : k ≠ 0 := mul_ne_zero (mul_ne_zero hnon (neg_ne_zero.mpr I_ne_zero)) (Complex.exp_ne_zero _)
  obtain ⟨j,hj,he⟩ := rotated_bent_cut_mem_chord_cap hk hδ hδα hαπ hw ht hcut
  let v := halfPlaneBentArc (-Real.sin δ) (Real.sin δ) (α-δ) j
  have hv : v = -I*((w-C)/k-((Real.cos δ:ℝ):ℂ)) := he
  have hsolve : w = m + E * ((r:ℂ)*v) := by
    rw [hv]
    dsimp only [m,k]
    have hexp : E ≠ 0 := Complex.exp_ne_zero _
    field_simp [hnon,I_ne_zero,hexp]
    ring
  have hcap : (r:ℂ)*v = halfPlaneBentArc (-h) h (α-δ) j := by
    have he := halfPlaneBentArc_affine (-Real.sin δ) (Real.sin δ) (α-δ) j r 0
    simpa only [add_zero,mul_neg,Complex.ofReal_zero,h,v] using he.symm
  exact ⟨(r:ℂ)*v,⟨j,hj,hcap.symm⟩,hsolve.symm⟩
theorem upper_disk_bent_cut_below {C w : ℂ} {r φ δ α : ℝ} (hr : 0 < r)
    (hcos : 0 ≤ Real.cos φ) (hδ : 0 < δ) (hδα : δ < α) (hαπ : α < Real.pi/2) :
    let E := exp ((φ:ℂ)*I)
    let k := (r:ℂ)*I*E
    let l := Real.sin δ/(1+Real.cos δ)
    let h := r*Real.sin δ
    let m := C+k*Real.cos δ
    m.im-h*Real.sin φ ≤ 0 → m.im+h*Real.sin φ ≤ 0 →
    ∀ t ∈ Ioo (0:ℝ) 1, w ≠ C-k →
      bishopMobius C (C-k) w = halfPlaneBentArc (-l) l α t → w.im ≤ 0 := by
  intro E k l h m ha hb t ht hw hcut
  have hnon : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hk : k ≠ 0 := mul_ne_zero (mul_ne_zero hnon I_ne_zero) (Complex.exp_ne_zero _)
  obtain ⟨j,hj,he⟩ := rotated_bent_cut_mem_chord_cap hk hδ hδα hαπ hw ht hcut
  let v := halfPlaneBentArc (-Real.sin δ) (Real.sin δ) (α-δ) j
  have hv : v = -I*((w-C)/k-((Real.cos δ:ℝ):ℂ)) := he
  have hsolve : w = m - E * ((r:ℂ)*v) := by
    rw [hv]
    dsimp only [m,k]
    have hexp : E ≠ 0 := Complex.exp_ne_zero _
    field_simp [hnon,Complex.I_ne_zero,hexp]
    ring
  have hs := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  have hpos : 0 < α-δ := sub_pos.mpr hδα
  have hlt : α-δ < Real.pi/2 := by linarith
  have hs' : -Real.sin δ < Real.sin δ := by linarith
  have hV := halfPlaneBentArc_inside_diameter_disk hs' hpos hlt hj
  have hnorm : ‖v‖ < Real.sin δ := by
    simpa [v,show (Real.sin δ - -Real.sin δ)/2 = Real.sin δ by ring] using mem_ball.mp hV
  have hvr := (Complex.abs_re_le_norm v).trans hnorm.le
  have hvi : 0 ≤ v.im := (halfPlaneBentArc_im_pos hs' hpos hlt hj).le
  have hmid : m.im ≤ -h*|Real.sin φ| := by
    rcases le_total 0 (Real.sin φ) with h₁|h₁
    · rw [abs_of_nonneg h₁]
      linarith
    · rw [abs_of_nonpos h₁]
      linarith
  have hvr' : -(r*v.re*Real.sin φ) ≤ h*|Real.sin φ| := calc
    _ ≤ |r*v.re*Real.sin φ| := neg_le_abs _
    _ = r * |v.re| * |Real.sin φ| := by rw [abs_mul,abs_mul,abs_of_pos hr]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvr hr.le) (abs_nonneg _)
  rw [hsolve]
  simp only [E,Complex.sub_im,Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,zero_mul,sub_zero]
  nlinarith only [hmid,hvr',mul_nonneg hcos (mul_nonneg hr.le hvi)]
end
end Mo510489
end

-- === MOD: Mo510489.BishopActualChildCap ===
section
namespace Mo510489
open Set Metric Complex
open OMA.S_mo_510489 (Plane Curve)
noncomputable section
set_option maxHeartbeats 600000 in
theorem RegularMedialStoppingTree.signed_child_cut_model {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {lo hi α : ℝ} (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hhi : hi ≤ 1/2) (hαπ : α < Real.pi/2) (u : ℝ) (hu : u = 1 ∨ u = -1)
    (x : medialAxis P) (y : ↥(medialAxis P \ {x.val})) (hy : y.val ∈ T.child x.val)
    (z : ↥(medialAxis P \ {y.val})) (hz : OutwardMedialStep P T.root.val y.val z.val) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let s := T.pole x (medialBranchOf y)
    let M := fun w : Plane => bishopMobius (e x.val) (e s) (e w)
    let C := bishopDiskCenter (e x.val) (e s) (e y.val) (clearance P y.val)
    let R := bishopDiskRadius (e x.val) (e s) (e y.val) (clearance P y.val)
    let ε := Real.arcsin (T.threshold x)
    (∀ w ∈ rootMedialFarArc hp x.property hproper y, ((u:ℂ)*(M w-C)).im < 0) → ε < α →
    ∃ δ φ : ℝ, 0 < δ ∧ ε = δ+|φ| ∧
      let E := exp ((φ:ℂ)*I)
      let k := (u:ℂ)*((R:ℂ)*(-I)*E)
      let m := C+k*Real.cos δ
      let h := R*Real.sin δ
      0 < h ∧ 0 ≤ Real.cos φ ∧ m.im-h*Real.sin φ ≤ 0 ∧ m.im+h*Real.sin φ ≤ 0 ∧
      ∀ τ ∈ T.cuts ⟨y.val,y.property.1,((T.child_spec x).2.1 y.val hy).1.child_ne_root T.root.property⟩,
        if u = 1 then M '' cutInterior τ ⊆ (fun w => m+E*w) '' (halfPlaneBentArc (-h) h (α-δ) '' Ioo 0 1)
        else ∀ w ∈ cutInterior τ, (M w).im ≤ 0 := by
  intro e s M C R ε hlow hεα
  obtain ⟨hout,_,⟨a₀,b₀,hab₀,hpair₀⟩,_⟩ := (T.child_spec x).2.1 y.val hy
  have hrP := T.root.property
  have hθ := (T.controlled_child_endpoint hhi x y hy).1
  have hs := T.pole_spec x (medialBranchOf y)
  have hsafe := hs.2 y (mem_connectedComponentIn y.property)
  have hsR := hs.1.1
  have hsne : s ≠ x.val := dist_pos.mp
    ((clearance_pos hp.1 hproper x.property.1).trans_eq (mem_sphere.mp hsR).symm)
  have hY : 0 < clearance P y.val := clearance_pos hp.1 hproper y.property.1.1
  have hD : 0 < diskPolePower (e s) (e y.val) (clearance P y.val) := by
    have hh := lt_of_not_ge (fun h => hsafe (mem_closedBall.mpr h))
    rw [← e.isometry.dist_eq,dist_comm (e s),dist_eq_norm] at hh
    exact sub_pos.mpr ((sq_lt_sq₀ hY.le (norm_nonneg _)).mpr hh)
  have hR : 0 < R := by
    change 0 < (2*‖e s-e x.val‖)*clearance P y.val / diskPolePower (e s) (e y.val) (clearance P y.val)
    exact div_pos (mul_pos (mul_pos (by norm_num) (norm_pos_iff.mpr (sub_ne_zero.mpr (e.injective.ne hsne)))) hY) hD
  have hnear (a : Plane) (ha : a ∈ medialContacts P y.val) := contact_mem_rootMedialFarArc hp x.property hproper y ha
  have hsnot {w : Plane} (hw : w ∈ closedBall y.val (clearance P y.val)) : e w ≠ e s :=
    fun h => hsafe (show s ∈ closedBall y.val (clearance P y.val) from (e.injective h) ▸ hw)
  have hfront (a : Plane) (ha : a ∈ frontier P) (hna : e a ≠ e s) : (M a).im ≤ 0 := by
    by_contra! h
    have hh := (bishopMobius_im_pos_iff hna).mp h
    have hs' : ‖e s-e x.val‖ = clearance P x.val := by
      rw [← dist_eq_norm,e.isometry.dist_eq]
      exact mem_sphere.mp hsR
    rw [hs',← dist_eq_norm,e.isometry.dist_eq] at hh
    exact disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) ha
      (ball_clearance_subset P x.val (mem_ball.mpr hh))
  have hu2 : (u:ℂ)*(u:ℂ) = 1 := by rcases hu with he|he <;> norm_num [he]
  have hun : (u:ℂ) ≠ 0 := by rcases hu with he|he <;> norm_num [he]
  have hM (w : Plane) : ((u:ℂ)*M w).re = u*(M w).re := by simp [Complex.mul_re]
  have hsort : ∃ a b : Plane, medialContacts P y.val = {a,b} ∧ ((u:ℂ)*M a).re < ((u:ℂ)*M b).re := by
    have ha : a₀ ∈ medialContacts P y.val := hpair₀ ▸ mem_insert _ _
    have hb : b₀ ∈ medialContacts P y.val := hpair₀ ▸ mem_insert_of_mem _ rfl
    have hne : (M a₀).re ≠ (M b₀).re := by
      intro he
      have hh := normalized_farArc_chord_slope hp x.property hproper hsR y hsafe
        ((T.threshold_bounds x).2.le.trans hhi) hθ.le a₀ (hnear a₀ ha) b₀ (hnear b₀ hb)
      change |(M a₀-M b₀).im| ≤ _ * |(M a₀-M b₀).re| at hh
      rw [Complex.sub_re,he,sub_self,abs_zero,mul_zero,abs_nonpos_iff,Complex.sub_im] at hh
      have heq : M a₀ = M b₀ := Complex.ext he (sub_eq_zero.mp hh)
      apply hab₀
      apply e.injective
      have inv := congrArg (bishopMobiusInverse (e x.val) (e s)) heq
      rwa [bishopMobiusInverse_bishopMobius (e.injective.ne hsne) (hsnot (sphere_subset_closedBall ha.2)),
        bishopMobiusInverse_bishopMobius (e.injective.ne hsne) (hsnot (sphere_subset_closedBall hb.2))] at inv
    have hne' : ((u:ℂ)*M a₀).re ≠ ((u:ℂ)*M b₀).re := by
      rw [hM,hM]
      exact fun h => hne (mul_left_cancel₀ (by exact_mod_cast hun) h)
    rcases lt_or_gt_of_ne hne' with h|h
    · exact ⟨a₀,b₀,hpair₀,h⟩
    · exact ⟨b₀,a₀,hpair₀.trans (by ext p; simp [or_comm]),h⟩
  obtain ⟨a,b,hpair,hab⟩ := hsort
  have ha : a ∈ medialContacts P y.val := hpair ▸ mem_insert _ _
  have hb : b ∈ medialContacts P y.val := hpair ▸ mem_insert_of_mem _ rfl
  obtain ⟨δ,φ,hδ,hε,hA,hB,hA',hB'⟩ := T.signed_child_chord hhi x y hy u hu hpair
    (by rw [← mul_sub]; exact (hlow a (hnear a ha)).le)
    (by rw [← mul_sub]; exact (hlow b (hnear b hb)).le) hab
  let E := exp ((φ:ℂ)*I)
  let k := (u:ℂ)*((R:ℂ)*(-I)*E)
  let m := C+k*Real.cos δ
  let h := R*Real.sin δ
  have hδα : δ < α := by linarith [abs_nonneg φ]
  have hα : 0 < α := hδ.trans hδα
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo (by
    have hh : |φ| < Real.pi/2 := by linarith
    exact abs_lt.mp hh)
  have hh : 0 < h := mul_pos hR (Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos]))
  have hbelowA := hfront a ha.1 (hsnot (sphere_subset_closedBall ha.2))
  have hbelowB := hfront b hb.1 (hsnot (sphere_subset_closedBall hb.2))
  change (u:ℂ)*M a = (u:ℂ)*C+(R:ℂ)*(-I)*E*Real.cos δ - (h:ℂ)*E at hA
  change (u:ℂ)*M b = (u:ℂ)*C+(R:ℂ)*(-I)*E*Real.cos δ + (h:ℂ)*E at hB
  have hA₁ : M a = m - (u:ℂ)*(h:ℂ)*E := calc
    _ = (u:ℂ)*((u:ℂ)*M a) := by rw [← mul_assoc,hu2,one_mul]
    _ = _ := by rw [hA]; dsimp only [m,k]; linear_combination C * hu2
  have hB₁ : M b = m + (u:ℂ)*(h:ℂ)*E := calc
    _ = (u:ℂ)*((u:ℂ)*M b) := by rw [← mul_assoc,hu2,one_mul]
    _ = _ := by rw [hB]; dsimp only [m,k]; linear_combination C * hu2
  have hiA : (M a).im = m.im-u*h*Real.sin φ := by
    rw [hA₁]
    simp only [E,Complex.sub_im,Complex.mul_im,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.exp_ofReal_mul_I_im]
    ring
  have hiB : (M b).im = m.im+u*h*Real.sin φ := by
    rw [hB₁]
    simp only [E,Complex.add_im,Complex.mul_im,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.exp_ofReal_mul_I_im]
    ring
  rw [hiA] at hbelowA
  rw [hiB] at hbelowB
  have hA₀ : m.im-h*Real.sin φ ≤ 0 := by
    rcases hu with he|he
    · simpa only [he,one_mul] using hbelowA
    · rw [he] at hbelowB
      linarith only [hbelowB]
  have hB₀ : m.im+h*Real.sin φ ≤ 0 := by
    rcases hu with he|he
    · simpa only [he,one_mul] using hbelowB
    · rw [he] at hbelowA
      linarith only [hbelowA]
  refine ⟨δ,φ,hδ,hε,hh,hcos.le,hA₀,hB₀,?_⟩
  have hv : C-k ∈ sphere C R := by
    rw [mem_sphere,dist_eq_norm,sub_sub_cancel_left,norm_neg]
    rcases hu with he|he <;> simp [he,k,E,Complex.norm_exp_ofReal_mul_I,abs_of_pos hR]
  have hvup : 0 < ((u:ℂ)*((C-k)-C)).im := by
    rw [sub_sub_cancel_left,mul_neg]
    change 0 < (-((u:ℂ)*((u:ℂ)*((R:ℂ)*(-I)*E)))).im
    rw [← mul_assoc,hu2,one_mul]
    simpa [E,Complex.mul_im,Complex.mul_re,Complex.exp_ofReal_mul_I_re] using mul_pos hR hcos
  have hz' : z.val ∉ connectedComponentIn (medialAxis P \ {y.val}) x.val := by
    rw [← connectedComponentIn_eq (hout.parent_on_root_side hp hrP x.property)]
    exact hz.2
  obtain ⟨p,hpS,hpE,hpN⟩ := hp.exists_childPole_of_opposite_side x.property hproper y.property hsR hsafe
    (fun w => ((u:ℂ)*(w-C)).im) hlow (C-k) hv hvup
  change M p = C-k at hpE
  have hps := hsnot (sphere_subset_closedBall hpS)
  have hpy : e p ≠ e y.val := e.injective.ne (dist_pos.mp (hY.trans_eq (mem_sphere.mp hpS).symm))
  obtain ⟨d,j,hd,H⟩ := bishopMobius_nested_charts (e.injective.ne hsne) hD hps
    (by rw [← dist_eq_norm,e.isometry.dist_eq]; exact mem_sphere.mp hpS)
  have hk : k ≠ 0 := by
    refine mul_ne_zero hun (mul_ne_zero (mul_ne_zero ?_ (neg_ne_zero.mpr I_ne_zero)) (Complex.exp_ne_zero _))
    exact_mod_cast hR.ne'
  let l := Real.sin δ/(1+Real.cos δ)
  have hl : 0 < l := by
    have hc := Real.cos_pos_of_mem_Ioo (show δ ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from
      ⟨by linarith [Real.pi_pos],hδα.trans hαπ⟩)
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])) (by positivity)
  have hpa : e a ≠ e p := by
    intro he
    have h := hlow a (hnear a ha)
    have he' : M a = M p := congrArg M (e.injective he)
    rw [he',hpE] at h
    exact hvup.not_gt h
  have hpb : e b ≠ e p := by
    intro he
    have h := hlow b (hnear b hb)
    have he' : M b = M p := congrArg M (e.injective he)
    rw [he',hpE] at h
    exact hvup.not_gt h
  have Ha := H (e a) (hsnot (sphere_subset_closedBall ha.2)) hpa
  have Hb := H (e b) (hsnot (sphere_subset_closedBall hb.2)) hpb
  change bishopMobius C (M p) (M a) = d*bishopMobius (e y.val) (e p) (e a)+j at Ha
  change bishopMobius C (M p) (M b) = d*bishopMobius (e y.val) (e p) (e b)+j at Hb
  have hf := rotated_gap_tip_coordinate (C := C) hk hδ (hδα.trans hαπ)
  change (u:ℂ)*M a = (u:ℂ)*C+(R:ℂ)*(-I)*E*exp ((-δ:ℂ)*I) at hA'
  change (u:ℂ)*M b = (u:ℂ)*C+(R:ℂ)*(-I)*E*exp ((δ:ℂ)*I) at hB'
  have hA₂ : M a = C+k*exp ((-δ:ℂ)*I) := calc
    _ = (u:ℂ)*((u:ℂ)*M a) := by rw [← mul_assoc,hu2,one_mul]
    _ = _ := by rw [hA']; dsimp only [k]; linear_combination C * hu2
  have hB₂ : M b = C+k*exp ((δ:ℂ)*I) := calc
    _ = (u:ℂ)*((u:ℂ)*M b) := by rw [← mul_assoc,hu2,one_mul]
    _ = _ := by rw [hB']; dsimp only [k]; linear_combination C * hu2
  rw [hpE,hA₂,hf.1] at Ha
  rw [hpE,hB₂,hf.2] at Hb
  let A := (bishopMobius (e y.val) (e p) (e a)).re
  let B := (bishopMobius (e y.val) (e p) (e b)).re
  have hAreal : d*A+j = -l := by
    have hu := congrArg Complex.re Ha
    simpa only [A,l,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using hu.symm
  have hBreal : d*B+j = l := by
    have hu := congrArg Complex.re Hb
    simpa only [B,l,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using hu.symm
  have hab' : A < B := by
    apply (mul_lt_mul_iff_of_pos_left hd).mp
    linarith
  let c : ↥(medialAxis P \ {T.root.val}) := ⟨y.val,y.property.1,hout.child_ne_root hrP⟩
  intro τ hτ
  have he := (T.cuts_spec c).cut_eq_bent_of_two_tips hp y.property.1
    ⟨hrP,Ne.symm c.property.2⟩ z.property hproper hz.2 hpS (hpN z hz') hpair hα hαπ hab' τ hτ
  have hpoints (v : Plane) (hv : v ∈ cutInterior τ) :
      ∃ t ∈ Ioo (0:ℝ) 1, M v ≠ C-k ∧
        bishopMobius C (C-k) (M v) = halfPlaneBentArc (-l) l α t := by
    have hv' := he ▸ hv
    obtain ⟨t,ht,htv⟩ := hv'
    have hu := halfPlaneBentArc_im_pos hab' hα hαπ ht
    have hu' : halfPlaneBentArc A B α t ≠ -I := fun h => by rw [h] at hu; norm_num at hu
    have hpv : e v ≠ e p := by
      have h0 := congrArg e htv
      change e (e.symm (bishopMobiusInverse (e y.val) (e p) (halfPlaneBentArc A B α t))) = e v at h0
      rw [e.apply_symm_apply] at h0
      exact h0 ▸ bishopMobiusInverse_ne_pole hpy hu'
    have hvs : e v ≠ e s := hsnot (ball_subset_closedBall (((T.cuts_spec c).1.2.2.1 τ hτ).2.2.2.2 hv))
    have hEq := H (e v) hvs hpv
    change bishopMobius C (M p) (M v) = d*bishopMobius (e y.val) (e p) (e v)+j at hEq
    have hvEq : e v = bishopMobiusInverse (e y.val) (e p) (halfPlaneBentArc A B α t) := by
      rw [← htv]
      exact e.apply_symm_apply _
    rw [hpE,hvEq,bishopMobius_bishopMobiusInverse hpy hu',
      ← halfPlaneBentArc_affine A B α t d j,hAreal,hBreal] at hEq
    have hn : M v ≠ C-k := by
      rw [← hpE]
      intro hvp
      have he := congrArg (bishopMobiusInverse (e x.val) (e s)) hvp
      change bishopMobiusInverse (e x.val) (e s) (bishopMobius (e x.val) (e s) (e v)) =
        bishopMobiusInverse (e x.val) (e s) (bishopMobius (e x.val) (e s) (e p)) at he
      rw [bishopMobiusInverse_bishopMobius (e.injective.ne hsne) hvs,
        bishopMobiusInverse_bishopMobius (e.injective.ne hsne) hps] at he
      exact hpv he
    exact ⟨t,ht,hn,hEq⟩
  rcases hu with hsign|hsign
  · rw [if_pos hsign]
    rintro w ⟨v,hv,rfl⟩
    obtain ⟨t,ht,hn,hEq⟩ := hpoints v hv
    have h₁ : k = (R:ℂ)*(-I)*E := by simp only [k,hsign,Complex.ofReal_one,one_mul]
    rw [h₁] at hn hEq
    simpa only [m,h₁,hsign,Complex.ofReal_one,one_mul] using lower_disk_bent_cut_in_rotated_cap hR hδ hδα hαπ t ht hn hEq
  · have hne : u ≠ 1 := by rw [hsign]; norm_num
    rw [if_neg hne]
    intro v hv
    obtain ⟨t,ht,hn,hEq⟩ := hpoints v hv
    have h₁ : k = (R:ℂ)*I*E := by simp [k,hsign]
    rw [h₁] at hn hEq
    exact upper_disk_bent_cut_below hR hcos.le hδ hδα hαπ
      (by simpa only [m,h₁] using hA₀) (by simpa only [m,h₁] using hB₀) t ht hn hEq
theorem RegularMedialStoppingTree.lower_child_cut_is_upward_cap {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {lo hi α : ℝ} (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hhi : hi ≤ 1/2) (hαπ : α < Real.pi/2)
    (x : medialAxis P) (y : ↥(medialAxis P \ {x.val})) (hy : y.val ∈ T.child x.val)
    (z : ↥(medialAxis P \ {y.val})) (hz : OutwardMedialStep P T.root.val y.val z.val) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let s := T.pole x (medialBranchOf y)
    let M := fun w : Plane => bishopMobius (e x.val) (e s) (e w)
    let C := bishopDiskCenter (e x.val) (e s) (e y.val) (clearance P y.val)
    let R := bishopDiskRadius (e x.val) (e s) (e y.val) (clearance P y.val)
    let ε := Real.arcsin (T.threshold x)
    (∀ w ∈ rootMedialFarArc hp x.property hproper y, (M w-C).im < 0) → ε < α →
    ∃ δ φ : ℝ, 0 < δ ∧ ε = δ+|φ| ∧
      let E := exp ((φ:ℂ)*I)
      let k := (R:ℂ)*(-I)*E
      let m := C+k*Real.cos δ
      let h := R*Real.sin δ
      0 < h ∧ 0 ≤ Real.cos φ ∧ m.im-h*Real.sin φ ≤ 0 ∧ m.im+h*Real.sin φ ≤ 0 ∧
      ∀ τ ∈ T.cuts ⟨y.val,y.property.1,((T.child_spec x).2.1 y.val hy).1.child_ne_root T.root.property⟩,
        M '' cutInterior τ ⊆ (fun w => m+E*w) '' (halfPlaneBentArc (-h) h (α-δ) '' Ioo 0 1) := by
  intro e s M C R ε hlow hεα
  simpa only [Complex.ofReal_one,one_mul,ite_true] using
    T.signed_child_cut_model hhi hαπ 1 (Or.inl rfl) x y hy z hz
      (by simpa only [Complex.ofReal_one,one_mul] using hlow) hεα
theorem RegularMedialStoppingTree.disjoint_lower_child_cut {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {lo hi α : ℝ} (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hαπ : α < Real.pi/2)
    (x : ↥(medialAxis P \ {T.root.val})) (hx : x ∈ activeStopCenters P T.child T.root.val)
    (y : ↥(medialAxis P \ {x.val})) (hy : y.val ∈ T.child x.val)
    (z : ↥(medialAxis P \ {y.val})) (hz : OutwardMedialStep P T.root.val y.val z.val) :
    let X : medialAxis P := ⟨x.val,x.property.1⟩
    let e := Complex.orthonormalBasisOneI.repr.symm
    let s := T.pole X (medialBranchOf y)
    let M := fun w : Plane => bishopMobius (e x.val) (e s) (e w)
    let C := bishopDiskCenter (e x.val) (e s) (e y.val) (clearance P y.val)
    let ε := Real.arcsin (T.threshold X)
    (∀ w ∈ rootMedialFarArc hp X.property hproper y, (M w-C).im < 0) → ε < α →
    ∀ σ ∈ T.cuts x, ∀ τ ∈ T.cuts ⟨y.val,y.property.1,((T.child_spec X).2.1 y.val hy).1.child_ne_root T.root.property⟩,
      Disjoint (cutInterior σ) (cutInterior τ) := by
  intro X e s M C ε hlow hεα σ hσ τ hτ
  have hε : 0 < ε := by
    exact Real.arcsin_pos.mpr (hlo.trans (T.threshold_bounds X).1)
  have hα := hε.trans hεα
  have hout := ((T.child_spec X).2.1 y.val hy).1
  obtain ⟨m,hm,θ,hθ,hgap,_,_,hEq⟩ := T.active_top_cut hα hαπ hx y hout
  have hs := T.pole_spec X (medialBranchOf y)
  have hdir := (T.cuts_spec ⟨y.val,y.property.1,hout.child_ne_root T.root.property⟩).1.2.2.1 τ hτ
  have hball : MapsTo τ OMA.S_mo_510489.interval (closedBall y.val (clearance P y.val)) := by
    intro t ht
    by_cases h₀ : t = 0
    · exact h₀ ▸ sphere_subset_closedBall hdir.2.2.1.2
    by_cases h₁ : t = 1
    · exact h₁ ▸ sphere_subset_closedBall hdir.2.2.2.1.2
    exact ball_subset_closedBall (hdir.2.2.2.2 (mem_image_of_mem _ ⟨
      lt_of_le_of_ne ht.1 (Ne.symm h₀),lt_of_le_of_ne ht.2 h₁⟩))
  obtain ⟨δ,φ,hδ,hε',hh,hcos,hA,hB,hcap⟩ := T.lower_child_cut_is_upward_cap hhi hαπ X y hy z hz hlow hεα
  exact disjoint_topCut_of_oriented_chord_cap hp X.property y.property hproper hs.1.1
    (hs.notMem_closed_nearArc hp X.property hproper y) (hs.2 y (mem_connectedComponentIn y.property))
    hε hεα hαπ m hm θ hθ hgap hdir.1 hball (hEq σ hσ) hh hcos hA hB
    (Or.inl ⟨δ,hδ.le,hε',fun t ht => hcap τ hτ (mem_image_of_mem _ (mem_image_of_mem _ ht))⟩)
theorem RegularMedialStoppingTree.disjoint_immediate_child_cut {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {lo hi α : ℝ} (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hαπ : α < Real.pi/2)
    (x : ↥(medialAxis P \ {T.root.val})) (hx : x ∈ activeStopCenters P T.child T.root.val)
    (y : ↥(medialAxis P \ {x.val})) (hy : y.val ∈ T.child x.val)
    (z : ↥(medialAxis P \ {y.val})) (hz : OutwardMedialStep P T.root.val y.val z.val)
    (hε : Real.arcsin (T.threshold ⟨x.val,x.property.1⟩) < α) :
    ∀ σ ∈ T.cuts x, ∀ τ ∈ T.cuts
      ⟨y.val,y.property.1,((T.child_spec ⟨x.val,x.property.1⟩).2.1 y.val hy).1.child_ne_root T.root.property⟩,
      Disjoint (cutInterior σ) (cutInterior τ) := by
  let X : medialAxis P := ⟨x.val,x.property.1⟩
  let e := Complex.orthonormalBasisOneI.repr.symm
  let s := T.pole X (medialBranchOf y)
  let M := fun w : Plane => bishopMobius (e x.val) (e s) (e w)
  let C := bishopDiskCenter (e x.val) (e s) (e y.val) (clearance P y.val)
  have hh : rootFarArcSineMax hp X.property hproper (e s) y < 1 := by
    rw [(T.controlled_child_endpoint hhi X y hy).1]
    linarith [(T.threshold_bounds X).2]
  have hQ := T.pole_spec X (medialBranchOf y)
  have hs := hQ.1.1
  rcases farArc_upper_or_lower hp X.property hproper hs y (hQ.2 y (mem_connectedComponentIn y.property)) hh with h|h
  · exact T.disjoint_lower_child_cut hlo hhi hαπ x hx y hy z hz h hε
  · obtain ⟨_,_,_,_,_,_,_,_,hcut⟩ := T.signed_child_cut_model hhi hαπ (-1) (Or.inr rfl) X y hy z hz
      (by intro w hw; simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_mul,one_mul,Complex.neg_im,neg_lt_zero]
          using h w hw) hε
    intro σ hσ τ hτ
    have him : ∀ w ∈ cutInterior τ, (M w).im ≤ 0 := by simpa only [if_neg (by norm_num : (-1:ℝ) ≠ 1)] using hcut τ hτ
    apply disjoint_left.mpr
    intro w hwσ hwτ
    have hw := (T.cuts_spec x).1.2.2.1 σ hσ |>.2.2.2.2 hwσ
    have hne : e w ≠ e s := by
      intro he
      have hh' : s ∈ ball x.val (clearance P x.val) := e.injective he ▸ hw
      exact (mem_ball.mp hh').ne (mem_sphere.mp hs)
    have hr : ‖e s-e x.val‖ = clearance P x.val := by
      rw [← dist_eq_norm,e.isometry.dist_eq]
      exact mem_sphere.mp hs
    apply (him w hwτ).not_gt
    apply (bishopMobius_im_pos_iff hne).mpr
    rwa [hr,← dist_eq_norm,e.isometry.dist_eq,← mem_ball]
theorem RegularMedialStoppingTree.disjoint_immediate_selected_cuts {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {lo hi α : ℝ} (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2) (hgap : hi ≤ Real.sin α)
    (x : ↥(medialAxis P \ {T.root.val})) (hx : x ∈ activeStopCenters P T.child T.root.val)
    (y : ↥(medialAxis P \ {x.val})) (hy : y.val ∈ T.child x.val) :
    ∀ σ ∈ T.cuts x, ∀ τ ∈ T.cuts
      ⟨y.val,y.property.1,((T.child_spec ⟨x.val,x.property.1⟩).2.1 y.val hy).1.child_ne_root T.root.property⟩,
      Disjoint (cutInterior σ) (cutInterior τ) := by
  let X : medialAxis P := ⟨x.val,x.property.1⟩
  obtain ⟨hout,_,⟨a,b,_,hpair⟩,_⟩ := (T.child_spec X).2.1 y.val hy
  obtain ⟨z,hz⟩ := hp.exists_outward_at_two_contacts
    ⟨T.root.property,Ne.symm (hout.child_ne_root T.root.property)⟩ y.property.1 hproper hpair
  have hθ₀ := hlo.trans (T.threshold_bounds X).1
  have hθ₁ := (T.threshold_bounds X).2.trans_le hgap
  have hε : Real.arcsin (T.threshold X) < α := by
    have hh := Real.arcsin_lt_arcsin (show -1 ≤ T.threshold X by linarith) hθ₁ (Real.sin_le_one _)
    rwa [Real.arcsin_sin (by linarith [Real.pi_pos]) hαπ.le] at hh
  exact T.disjoint_immediate_child_cut hlo hhi hαπ x hx y hy z hz hε
end
end Mo510489
end

-- === MOD: Mo510489.BishopOrientedChildBarrier ===
section
namespace Mo510489
open Set Metric Complex
open scoped ComplexConjugate
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 1000000 in
public def orientedTopBarrier (a b α : ℝ) (z : ℂ) : ℝ :=
  (z.re-a)*(b-z.re)-z.im^2-(b-a)*(Real.cos α/Real.sin α)*z.im
set_option maxHeartbeats 1000000 in
private theorem oriented_bentArc_equation {a b α : ℝ} (_hab : a < b) (hα : 0 < α)
    (hαπ : α < Real.pi/2) (t : ℝ) :
    let w := halfPlaneBentArc a b α t
    Real.sin α * ((w.re-a)*(b-w.re)-w.im^2) = Real.cos α*(b-a)*w.im := by
  intro w
  let r := arcRadius a b α
  let u := α*(2*t-1)
  have hscale : 2*r*Real.sin α = b-a := by
    dsimp [r,arcRadius]
    field_simp [(Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])).ne']
  have hre : w.re = (a+b)/2+r*Real.sin u := rfl
  have him : w.im = r*(Real.cos u - Real.cos α) := rfl
  rw [hre,him]
  have hl : (a+b)/2 + r*Real.sin u - a = r*(Real.sin α+Real.sin u) := by linarith
  have hu : b-((a+b)/2 + r*Real.sin u) = r*(Real.sin α-Real.sin u) := by linarith
  rw [hl,hu,← hscale]
  have htrig : (Real.sin α+Real.sin u)*(Real.sin α-Real.sin u) -
      (Real.cos u-Real.cos α)^2 = 2*Real.cos α*(Real.cos u-Real.cos α) := by
    nlinarith only [Real.sin_sq_add_cos_sq α,Real.sin_sq_add_cos_sq u]
  linear_combination r^2 * Real.sin α * htrig
set_option maxHeartbeats 1000000 in
private def orientedArcLevel (a b u h : ℝ) : ℝ := ((u-a)*(b-u)-h^2)/(b-a)
set_option maxHeartbeats 1000000 in
private theorem orientedArcLevel_mono_interval {a b c d u h : ℝ}
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) (hu : u ∈ Icc c d) :
    orientedArcLevel c d u h ≤ orientedArcLevel a b u h := by
  have hab := hac.trans_lt (hcd.trans_le hdb)
  apply (div_le_div_iff₀ (sub_pos.mpr hcd) (sub_pos.mpr hab)).mpr
  have h₁ := mul_nonneg (sub_nonneg.mpr hac)
    (mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr (hu.2.trans hdb)))
  have h₂ := mul_nonneg (sub_nonneg.mpr hdb)
    (mul_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr (hac.trans hu.1)))
  have h₃ := mul_nonneg (sq_nonneg h) (show 0 ≤ (c-a)+(b-d) by linarith)
  nlinarith only [h₁,h₂,h₃]
set_option maxHeartbeats 1000000 in
private theorem orientedArcLevel_on_bentArc {a b α : ℝ} (hab : a < b) (hα : 0 < α)
    (hαπ : α < Real.pi/2) (t : ℝ) :
    let w := halfPlaneBentArc a b α t
    orientedArcLevel a b w.re w.im = (Real.cos α/Real.sin α)*w.im := by
  intro w
  have hs := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  unfold orientedArcLevel
  field_simp [hs.ne',(sub_pos.mpr hab).ne']
  have h := oriented_bentArc_equation hab hα hαπ t
  change Real.sin α * (((w.re-a)*(b-w.re))-w.im^2) = _ at h
  linear_combination h
set_option maxHeartbeats 1000000 in
theorem orientedTopBarrier_on_arc {a b α : ℝ} (hab : a < b) (hα : 0 < α)
    (hαπ : α < Real.pi/2) (t : ℝ) :
    orientedTopBarrier a b α (halfPlaneBentArc a b α t) = 0 := by
  have h := orientedArcLevel_on_bentArc hab hα hαπ t
  dsimp only [orientedArcLevel] at h
  have he := (div_eq_iff (sub_ne_zero.mpr hab.ne')).mp h
  unfold orientedTopBarrier
  nlinarith only [he]
set_option maxHeartbeats 1000000 in
theorem orientedTopBarrier_pos_of_smaller_arc {a b c d α β t : ℝ}
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) (hβ : 0 < β)
    (hβα : β < α) (hαπ : α < Real.pi/2) (ht : t ∈ Ioo (0:ℝ) 1) :
    0 < orientedTopBarrier a b α (halfPlaneBentArc c d β t) := by
  let z := halfPlaneBentArc c d β t
  have hab := hac.trans_lt (hcd.trans_le hdb)
  have hα := hβ.trans hβα
  have hβπ := hβα.trans hαπ
  have hz := halfPlaneBentArc_im_pos hcd hβ hβπ ht
  have hsinα := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have hsinβ := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith [Real.pi_pos])
  have hcot : Real.cos α/Real.sin α < Real.cos β/Real.sin β := by
    apply (div_lt_div_iff₀ hsinα hsinβ).mpr
    have h := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hβα)
      (show α-β < Real.pi by linarith [Real.pi_pos])
    rw [Real.sin_sub] at h
    linarith
  have hleft : z.re ∈ Icc c d := by
    have hbound := halfPlaneBentArc_inside_diameter_disk hcd hβ hβπ ht
    have h := (Complex.abs_re_le_norm (z-(((c+d)/2 : ℝ) : ℂ))).trans_lt
      (show ‖z-(((c+d)/2 : ℝ) : ℂ)‖ < (d-c)/2 by simpa only [dist_eq_norm] using mem_ball.mp hbound)
    simp only [Complex.sub_re,Complex.ofReal_re,abs_lt] at h
    constructor <;> linarith [h.1,h.2]
  have hsmall := orientedArcLevel_on_bentArc hcd hβ hβπ t
  have hmono := orientedArcLevel_mono_interval (h := z.im) hac hcd hdb hleft
  change orientedArcLevel c d z.re z.im = _ at hsmall
  rw [hsmall] at hmono
  have hlt := (mul_lt_mul_of_pos_right hcot hz).trans_le hmono
  have H := (lt_div_iff₀ (sub_pos.mpr hab)).mp hlt
  change (Real.cos α / Real.sin α * z.im) * (b-a) <
    (z.re-a)*(b-z.re)-z.im^2 at H
  change 0 < orientedTopBarrier a b α z
  unfold orientedTopBarrier
  nlinarith only [H]
set_option maxHeartbeats 1000000 in
private theorem real_intercepts_of_visible_circle_arc_Mo510489_BishopOrientedChildBarrier {g : ℝ → ℂ} {c d β : ℝ}
    (hcd : c < d) (hβ : 0 < β) (hβπ : β < Real.pi/2)
    (hc : ContinuousOn g interval) (hinj : InjOn g interval)
    (h₀ : (g 0).im ≤ 0) (h₁ : (g 1).im ≤ 0)
    (hsphere : MapsTo g interval (sphere (halfPlaneArcCenter c d β) (arcRadius c d β)))
    {t : ℝ} (ht : t ∈ Ioo 0 1) (hpos : 0 < (g t).im) :
    ∀ r ∈ ({c,d} : Set ℝ), ∃ u ∈ interval, g u = (r : ℂ) := by
  let f := fun t => (g t).im
  have hf : ContinuousOn f interval := Complex.continuous_im.comp_continuousOn hc
  have hleft : Icc 0 t ⊆ interval := fun _ hs => ⟨hs.1,hs.2.trans ht.2.le⟩
  have hright : Icc t 1 ⊆ interval := fun _ hs => ⟨ht.1.le.trans hs.1,hs.2⟩
  obtain ⟨u,hu,heu⟩ := intermediate_value_Icc ht.1.le (hf.mono hleft)
    (show (0 : ℝ) ∈ Icc (f 0) (f t) from ⟨h₀,hpos.le⟩)
  obtain ⟨v,hv,hev⟩ := intermediate_value_Icc' ht.2.le (hf.mono hright)
    (show (0 : ℝ) ∈ Icc (f 1) (f t) from ⟨h₁,hpos.le⟩)
  have hune : u ≠ v := by
    intro he
    have hut := le_antisymm hu.2 (he ▸ hv.1)
    exact hpos.ne' (hut ▸ heu)
  have hU := (halfPlaneArcCircle_real_or_visible hcd hβ hβπ (hsphere (hleft hu))).1 heu
  have hV := (halfPlaneArcCircle_real_or_visible hcd hβ hβπ (hsphere (hright hv))).1 hev
  have hUV : (g u).re ≠ (g v).re := fun he =>
    hune (hinj (hleft hu) (hright hv) (Complex.ext he (heu.trans hev.symm)))
  have rep {i : ℝ} (hi : i ∈ interval) (hz : f i = 0) {r : ℝ} (he : (g i).re = r) :
      ∃ u ∈ interval, g u = (r : ℂ) := ⟨i,hi,Complex.ext he hz⟩
  rintro r (rfl|hr)
  · rcases hU with hu'|hu'
    · exact rep (hleft hu) heu hu'
    · rcases hV with hv'|hv'
      · exact rep (hright hv) hev hv'
      · exact (hUV (hu'.trans hv'.symm)).elim
  · obtain rfl : r = d := hr
    rcases hU with hu'|hu'
    · rcases hV with hv'|hv'
      · exact (hUV (hu'.trans hv'.symm)).elim
      · exact rep (hright hv) hev hv'
    · exact rep (hleft hu) heu hu'
set_option maxHeartbeats 1000000 in
theorem visible_descendant_circle_in_top_interval {P : Set Plane} (hp : JordanPolygon P)
    {x y s : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x})
    (hproper : P ≠ univ) (hs : s ∈ sphere x (clearance P x))
    (hsN : s ∉ closure (medialNearArc hp hx hy hproper))
    (hsafe : s ∉ closedBall y (clearance P y))
    {α β : ℝ} (hβ : 0 < β) (hβα : β < α) (hαπ : α < Real.pi/2) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let M := fun w : Plane => bishopMobius (e x) (e s) (e w)
    ∀ m ∈ sphere (e x) (clearance P x), ∀ δ ∈ Ioo 0 Real.pi,
      let f := supportCircleRotation (e x) m
      let a := (bishopMobius (e x) (e s) (f (-δ))).re
      let b := (bishopMobius (e x) (e s) (f δ)).re
      e '' medialNearArc hp hx hy hproper = f '' Ioo (-δ) δ →
      ∀ (τ : Curve) (c d : ℝ), c < d → IsCrosscut P τ →
      MapsTo τ interval (closedBall y (clearance P y)) →
      MapsTo (fun t => M (τ t)) interval (sphere (halfPlaneArcCenter c d β) (arcRadius c d β)) →
      ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (M (τ t)).im →
        a ≤ c ∧ d ≤ b ∧ M (τ t) ∈ halfPlaneBentArc c d β '' Ioo 0 1 := by
  intro e M m hm δ hδ f a b hnear τ c d hcd hτ hball hcircle t ht him
  let g := fun t => M (τ t)
  have hn (t : ℝ) (ht : t ∈ interval) : e (τ t) ≠ e s := fun he => hsafe (e.injective he ▸ hball ht)
  have hR : ‖e s-e x‖ = clearance P x := by
    rw [← dist_eq_norm,e.isometry.dist_eq]; exact mem_sphere.mp hs
  have hqx := sub_ne_zero.mp (norm_pos_iff.mp (hR ▸ clearance_pos hp.1 hproper hx.1))
  have hecont : ContinuousOn (fun t => e (τ t)) interval := e.continuous.comp_continuousOn hτ.1
  have hMcont : ContinuousOn g interval := by
    intro t ht
    exact ContinuousAt.comp_continuousWithinAt (f := fun v : ℝ => e (τ v))
      (hasDerivAt_bishopMobius (x := e x) (hn t ht)).continuousAt (hecont t ht)
  have hMinj : InjOn g interval := by
    intro t ht u hu he
    have h := congrArg (bishopMobiusInverse (e x) (e s)) he
    change bishopMobiusInverse _ _ (bishopMobius _ _ (e (τ t))) =
      bishopMobiusInverse _ _ (bishopMobius _ _ (e (τ u))) at h
    rw [bishopMobiusInverse_bishopMobius hqx (hn t ht),bishopMobiusInverse_bishopMobius hqx (hn u hu)] at h
    exact hτ.2.1 ht hu (e.injective h)
  have hbelow {t : ℝ} (ht : t ∈ interval) (hfront : τ t ∈ frontier P) : (g t).im ≤ 0 := by
    by_contra! h
    have hlt := (bishopMobius_im_pos_iff (hn t ht)).mp h
    rw [hR,← dist_eq_norm,e.isometry.dist_eq] at hlt
    exact disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) hfront
      (ball_clearance_subset P x (mem_ball.mpr hlt))
  have hf : Continuous f := by
    change Continuous (fun t => supportCircleRotation _ _ t)
    simp only [supportCircleRotation_apply]
    fun_prop
  have hcl : f '' Icc (-δ) δ ⊆ closure (e '' medialNearArc hp hx hy hproper) := by
    rw [hnear,← closure_Ioo (show -δ ≠ δ by linarith [hδ.1])]
    exact image_closure_subset_closure_image hf
  have hmiss : e s ∉ f '' Icc (-δ) δ := by
    intro h
    have hh := image_closure_subset_closure_image e.symm.continuous (mem_image_of_mem e.symm (hcl h))
    rw [e.symm_apply_apply,← image_comp,e.symm_comp_self,image_id] at hh
    exact hsN hh
  have hmR : ‖m-e x‖ = clearance P x := by rw [← dist_eq_norm]; exact mem_sphere.mp hm
  have hspan : -δ < δ := by linarith [hδ.1]
  have hab : a < b := bishopMobius_re_strictMonoOn_rotated_gap
    (hmR ▸ clearance_pos hp.1 hproper hx.1) (hR.trans hmR.symm) hmiss
    (left_mem_Icc.mpr hspan.le) (right_mem_Icc.mpr hspan.le) hspan
  have hp₀ : (g 0).im ≤ 0 := hbelow (left_mem_Icc.mpr zero_le_one) hτ.2.2.1
  have hp₁ : (g 1).im ≤ 0 := hbelow (right_mem_Icc.mpr zero_le_one) hτ.2.2.2.1
  have hends := real_intercepts_of_visible_circle_arc_Mo510489_BishopOrientedChildBarrier hcd hβ (hβα.trans hαπ)
    hMcont hMinj hp₀ hp₁ hcircle ht him
  have hphys : τ t ∈ ball x (clearance P x) := by
    have hi := (bishopMobius_im_pos_iff (hn t (Ioo_subset_Icc_self ht))).mp him
    rwa [hR,← dist_eq_norm,e.isometry.dist_eq] at hi
  have hover : dist x y < clearance P x + clearance P y := by
    have hh := dist_triangle x (τ t) y
    rw [dist_comm x (τ t)] at hh
    exact hh.trans_lt (add_lt_add_of_lt_of_le (mem_ball.mp hphys) (mem_closedBall.mp (hball (Ioo_subset_Icc_self ht))))
  have hends' (r : ℝ) (hr : r ∈ ({c,d} : Set ℝ)) :
      ∃ w ∈ sphere x (clearance P x) ∩ closedBall y (clearance P y),
        diskPoleCoordinate x s w = r := by
    obtain ⟨v,hv,he⟩ := hends r hr
    refine ⟨τ v,⟨?_,hball hv⟩,congrArg Complex.re he⟩
    rw [mem_sphere,← e.isometry.dist_eq,dist_eq_norm,← hR]
    exact (bishopMobius_im_eq_zero_iff (hn v hv)).mp (by change (g v).im = 0; rw [he]; rfl)
  obtain ⟨w,hw,hew⟩ := hends' c (mem_insert _ _)
  obtain ⟨v,hv,hev⟩ := hends' d (mem_insert_of_mem _ rfl)
  have hc := closedDisk_root_intercept_in_top_interval hp hx hy hproper hover hs hsN
    m hm δ hδ hnear w hw
  have hd := closedDisk_root_intercept_in_top_interval hp hx hy hproper hover hs hsN
    m hm δ hδ hnear v hv
  rw [hew] at hc
  rw [hev] at hd
  exact ⟨hc.1,hd.2,(halfPlaneArcCircle_real_or_visible hcd hβ (hβα.trans hαπ)
    (hcircle (Ioo_subset_Icc_self ht))).2 him⟩
set_option maxHeartbeats 1000000 in
theorem visible_descendant_of_oriented_chord_cap {P : Set OMA.S_mo_510489.Plane}
    (hp : JordanPolygon P) {x y s : OMA.S_mo_510489.Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ) (hs : s ∈ sphere x (clearance P x))
    (hsN : s ∉ closure (medialNearArc hp hx hy hproper))
    (hsafe : s ∉ closedBall y (clearance P y)) {α ε : ℝ}
    (hε : 0 < ε) (hεα : ε < α) (hαπ : α < Real.pi/2) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let M := fun w : OMA.S_mo_510489.Plane => bishopMobius (e x) (e s) (e w)
    ∀ m ∈ sphere (e x) (clearance P x), ∀ θ ∈ Ioo 0 Real.pi,
      let f := supportCircleRotation (e x) m
      let a := (bishopMobius (e x) (e s) (f (-θ))).re
      let b := (bishopMobius (e x) (e s) (f θ)).re
      e '' medialNearArc hp hx hy hproper = f '' Ioo (-θ) θ →
      ∀ {τ : OMA.S_mo_510489.Curve}, OMA.S_mo_510489.IsCrosscut P τ →
      MapsTo τ OMA.S_mo_510489.interval (closedBall y (clearance P y)) →
      ∀ {c : ℂ} {h φ : ℝ}, 0 < h → 0 ≤ Real.cos φ →
      c.im-h*Real.sin φ ≤ 0 → c.im+h*Real.sin φ ≤ 0 →
      ((∃ δ : ℝ, 0 ≤ δ ∧ ε = δ + |φ| ∧
        MapsTo (M ∘ τ) (Ioo (0:ℝ) 1)
          ((fun w => c + exp ((φ:ℂ)*I)*w) '' (halfPlaneBentArc (-h) h (α-δ) '' Ioo 0 1))) ∨
      (∃ γ : ℝ, 0 < γ ∧ γ < Real.pi/2 ∧
        MapsTo (M ∘ τ) (Ioo (0:ℝ) 1)
          ((fun w => c + exp ((φ:ℂ)*I)*conj w) '' (halfPlaneBentArc (-h) h γ '' Ioo 0 1)))) →
      ∀ t ∈ Ioo (0:ℝ) 1, 0 < (M (τ t)).im →
        0 < orientedTopBarrier a b α (M (τ t)) := by
  intro e M m hm θ hθ f a b hgap τ hτ hball c h φ hh hcos hA hB hcaps t ht hvis
  rcases hcaps with ⟨δ,hδ,hε',hcap⟩ | ⟨γ,hγ,hγπ,hcap⟩
  · let γ := α-δ
    have hγ : 0 < γ := by dsimp only [γ]; linarith [abs_nonneg φ]
    have hγπ : γ < Real.pi/2 := by dsimp only [γ]; linarith
    let r := arcRadius (-h) h γ
    have hr : 0 < r := arcRadius_pos (by linarith) hγ hγπ
    let q := exp ((φ:ℂ)*I)
    let C := c+q*halfPlaneArcCenter (-h) h γ
    have hC : C.im = c.im-r*Real.cos γ*Real.cos φ := by
      change (c+q*⟨(-h+h)/2,-(r*Real.cos γ)⟩).im = _
      simp only [q,add_im,mul_im,exp_ofReal_mul_I_re,exp_ofReal_mul_I_im]
      ring
    have hrad : h = r*Real.sin γ := by
      have hsine := Real.sin_pos_of_pos_of_lt_pi hγ (by linarith [Real.pi_pos])
      dsimp only [r,arcRadius]
      field_simp [hsine.ne']
      ring
    have hsphere : ∀ v ∈ Ioo (0:ℝ) 1, M (τ v) ∈ sphere C r := by
      intro v hv
      obtain ⟨_,⟨j,_,rfl⟩,he⟩ := hcap hv
      change c+q*halfPlaneBentArc (-h) h γ j = M (τ v) at he
      rw [← he,mem_sphere,dist_eq_norm,show c+q*halfPlaneBentArc (-h) h γ j-C =
        q*(halfPlaneBentArc (-h) h γ j-halfPlaneArcCenter (-h) h γ) by dsimp only [C]; ring,
        norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,← dist_eq_norm]
      exact mem_sphere.mp (halfPlaneBentArc_mem_sphere _ _ _ _ hr.le)
    have hcont : ContinuousOn (M ∘ τ) OMA.S_mo_510489.interval := by
      have hecont : ContinuousOn (fun t => e (τ t)) OMA.S_mo_510489.interval :=
        e.continuous.comp_continuousOn hτ.1
      intro v hv
      have hn' : e (τ v) ≠ e s := fun he => hsafe (e.injective he ▸ hball hv)
      exact ContinuousAt.comp_continuousWithinAt (f := fun v : ℝ => e (τ v))
        (hasDerivAt_bishopMobius (x := e x) hn').continuousAt (hecont v hv)
    have hsphere' : MapsTo (M ∘ τ) OMA.S_mo_510489.interval (sphere C r) := by
      have hcl : closure (Ioo (0:ℝ) 1) = OMA.S_mo_510489.interval := closure_Ioo zero_ne_one
      rw [← hcl]
      have h := (show MapsTo (M ∘ τ) (Ioo (0:ℝ) 1) (sphere C r) from hsphere).closure_of_continuousOn
        (hcl.symm ▸ hcont)
      simpa only [isClosed_sphere.closure_eq] using h
    obtain ⟨l,u,β,hlu,hβ,_,hβα,hc,hr'⟩ := upward_chord_cap_crossing_angle hr hδ hε hεα hαπ
      hε' (show γ = α-δ from rfl) hrad hA hB hC (hsphere t ht) hvis
    obtain ⟨hal,hub,hvisArc⟩ := visible_descendant_circle_in_top_interval hp hx hy hproper
      hs hsN hsafe hβ hβα hαπ m hm θ hθ hgap τ l u hlu hτ hball
      (hc.symm ▸ hr'.symm ▸ hsphere') t ht hvis
    obtain ⟨j,hj,he⟩ := hvisArc
    change halfPlaneBentArc l u β j = M (τ t) at he
    rw [← he]
    exact orientedTopBarrier_pos_of_smaller_arc hal hlu hub hβ hβα hαπ hj
  · obtain ⟨_,⟨j,hj,rfl⟩,he⟩ := hcap ht
    exfalso
    apply hvis.not_ge
    change c + exp ((φ:ℂ)*I)*conj (halfPlaneBentArc (-h) h γ j) = M (τ t) at he
    rw [← he]
    exact downward_chord_cap_below hh hcos hγ hγπ hA hB hj
set_option maxHeartbeats 1000000 in
theorem RegularMedialStoppingTree.child_visible_below_top
    {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α)
    (x : medialAxis P) (y : ↥(medialAxis P \ {x.val})) (hy : y.val ∈ T.child x.val) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let s := T.pole x (medialBranchOf y)
    let M := fun w : Plane => bishopMobius (e x.val) (e s) (e w)
    ∀ m ∈ sphere (e x.val) (clearance P x.val), ∀ θ ∈ Ioo 0 Real.pi,
      let f := supportCircleRotation (e x.val) m
      let a := (bishopMobius (e x.val) (e s) (f (-θ))).re
      let b := (bishopMobius (e x.val) (e s) (f θ)).re
      e '' medialNearArc hp x.property y.property hproper = f '' Ioo (-θ) θ →
      ∀ τ ∈ T.cuts ⟨y.val,y.property.1,((T.child_spec x).2.1 y.val hy).1.child_ne_root T.root.property⟩,
        ∀ w ∈ cutInterior τ, 0 < (M w).im → 0 < orientedTopBarrier a b α (M w) := by
  intro e s M m hm θ hθ f a b hnear τ hτ w hw hvisible
  let C := bishopDiskCenter (e x.val) (e s) (e y.val) (clearance P y.val)
  let ε := Real.arcsin (T.threshold x)
  obtain ⟨hout,_,⟨A,B,_,hpair⟩,_⟩ := (T.child_spec x).2.1 y.val hy
  obtain ⟨z,hz⟩ := hp.exists_outward_at_two_contacts
    ⟨T.root.property,Ne.symm (hout.child_ne_root T.root.property)⟩ y.property.1 hproper hpair
  have hθ₀ := hlo.trans (T.threshold_bounds x).1
  have hθ₁ := (T.threshold_bounds x).2.trans_le hgap
  have hε : 0 < ε := Real.arcsin_pos.mpr hθ₀
  have hεα : ε < α := by
    have hh := Real.arcsin_lt_arcsin (show -1 ≤ T.threshold x by linarith) hθ₁ (Real.sin_le_one _)
    rwa [Real.arcsin_sin (by linarith [Real.pi_pos]) hαπ.le] at hh
  have hh : rootFarArcSineMax hp x.property hproper (e s) y < 1 := by
    rw [(T.controlled_child_endpoint hhi x y hy).1]
    linarith [(T.threshold_bounds x).2]
  have hQ := T.pole_spec x (medialBranchOf y)
  have hs := hQ.1.1
  have hdir := (T.cuts_spec ⟨y.val,y.property.1,hout.child_ne_root T.root.property⟩).1.2.2.1 τ hτ
  have hball : MapsTo τ interval (closedBall y.val (clearance P y.val)) := by
    intro t ht
    by_cases h₀ : t = 0
    · exact h₀ ▸ sphere_subset_closedBall hdir.2.2.1.2
    by_cases h₁ : t = 1
    · exact h₁ ▸ sphere_subset_closedBall hdir.2.2.2.1.2
    exact ball_subset_closedBall (hdir.2.2.2.2 (mem_image_of_mem _ ⟨
      lt_of_le_of_ne ht.1 (Ne.symm h₀),lt_of_le_of_ne ht.2 h₁⟩))
  rcases farArc_upper_or_lower hp x.property hproper hs y
    (hQ.2 y (mem_connectedComponentIn y.property)) hh with h|h
  · obtain ⟨δ,φ,hδ,hε',hh,hcos,hA,hB,hcap⟩ :=
      T.lower_child_cut_is_upward_cap hhi hαπ x y hy z hz h hεα
    obtain ⟨t,ht,rfl⟩ := hw
    have H := visible_descendant_of_oriented_chord_cap hp x.property y.property hproper hs
      (hQ.notMem_closed_nearArc hp x.property hproper y)
      (hQ.2 y (mem_connectedComponentIn y.property)) hε hεα hαπ
      m hm θ hθ hnear hdir.1 hball hh hcos hA hB
      (Or.inl ⟨δ,hδ.le,hε',fun t ht => hcap τ hτ (mem_image_of_mem _ (mem_image_of_mem _ ht))⟩)
    exact H t ht hvisible
  · obtain ⟨_,_,_,_,_,_,_,_,hcut⟩ := T.signed_child_cut_model hhi hαπ (-1) (Or.inr rfl) x y hy z hz
      (by intro w hw; simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_mul,one_mul,Complex.neg_im,neg_lt_zero]
        using h w hw) hεα
    have him : ∀ w ∈ cutInterior τ, (M w).im ≤ 0 := by
      simpa only [if_neg (by norm_num : (-1:ℝ) ≠ 1)] using hcut τ hτ
    exact ((him w hw).not_gt hvisible).elim
end
end Mo510489
end

-- === MOD: Mo510489.BishopCrescentGraphs ===
section
namespace Mo510489
open Set Metric
open scoped NNReal
open OMA.S_mo_510489
public noncomputable def graphFiber (f h : ℝ → ℝ) (s a : ℝ) : Plane :=
  Complex.orthonormalBasisOneI.repr ⟨s, f s + a * h s⟩
private theorem graphFiber_dist_bounds (f h : ℝ → ℝ) (s a t b : ℝ) :
    let D := dist (graphFiber f h s a) (graphFiber f h t b)
    let V := |(f s + a * h s) - (f t + b * h t)|
    |s - t| ≤ D ∧ V ≤ D ∧ D ≤ |s - t| + V := by
  let z : ℂ := ⟨s, f s + a * h s⟩
  let w : ℂ := ⟨t, f t + b * h t⟩
  dsimp only [graphFiber]
  rw [Complex.orthonormalBasisOneI.repr.isometry.dist_eq, dist_eq_norm]
  exact ⟨Complex.abs_re_le_norm (z - w), Complex.abs_im_le_norm (z - w),
    Complex.norm_le_abs_re_add_abs_im (z - w)⟩
private theorem fiber_vertical_bound (f h : ℝ → ℝ) {s a t b : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hh : 0 ≤ h t) :
    |(f s + a * h s) - (f t + b * h t)| ≤
      |f s - f t| + |h s - h t| + |a - b| * h t := by
  calc
    _ = |(f s - f t + a * (h s - h t)) + (a - b) * h t| := by congr 1; ring
    _ ≤ |f s - f t| + |a| * |h s - h t| + |a - b| * h t := by
      exact (abs_add_le ..).trans (by rw [abs_mul, abs_of_nonneg hh]; gcongr; simpa [abs_mul] using abs_add_le (f s - f t) (a * (h s - h t)))
    _ ≤ _ := by rw [abs_of_nonneg ha.1]; gcongr; exact mul_le_of_le_one_left (abs_nonneg _) ha.2
private theorem scaled_fiber_difference (f h : ℝ → ℝ) {s a t b : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hh : 0 ≤ h t) :
    |a - b| * h t ≤
      |(f s + a * h s) - (f t + b * h t)| + |f s - f t| + |h s - h t| := by
  let V := (f s + a * h s) - (f t + b * h t)
  calc
    _ = |(a - b) * h t| := by rw [abs_mul, abs_of_nonneg hh]
    _ = |(V - (f s - f t)) - a * (h s - h t)| := by
      congr 1
      dsimp [V]
      ring
    _ ≤ |V| + |f s - f t| + |a| * |h s - h t| :=
      (abs_sub ..).trans (by rw [abs_mul]; gcongr; exact abs_sub ..)
    _ ≤ _ := by rw [abs_of_nonneg ha.1]; gcongr; exact mul_le_of_le_one_left (abs_nonneg _) ha.2
theorem graphFiber_dist_le {f h g k : ℝ → ℝ} {F H G K : ℝ≥0} {Q : ℝ}
    (hf : LipschitzOnWith F f interval) (hh : LipschitzOnWith H h interval)
    (hg : LipschitzOnWith G g interval) (hk : LipschitzOnWith K k interval)
    (hQ : 0 ≤ Q) (hwidth : ∀ s ∈ interval, 0 ≤ h s ∧ 0 ≤ k s ∧ h s ≤ Q * k s)
    {s t a b : ℝ} (hs : s ∈ interval) (ht : t ∈ interval) (ha : a ∈ interval) :
    dist (graphFiber f h s a) (graphFiber f h t b) ≤
      (1 + (F:ℝ) + H + Q * (1 + G + K)) * dist (graphFiber g k s a) (graphFiber g k t b) := by
  let D := dist (graphFiber g k s a) (graphFiber g k t b)
  have hsrc := graphFiber_dist_bounds g k s a t b
  have hdst := graphFiber_dist_bounds f h s a t b
  have hsD : |s - t| ≤ D := hsrc.1
  have hL {u : ℝ → ℝ} {L : ℝ≥0} (hu : LipschitzOnWith L u interval) :
      |u s - u t| ≤ (L : ℝ) * D :=
    (show |u s - u t| ≤ (L : ℝ) * |s - t| by simpa only [Real.dist_eq] using hu.dist_le_mul s hs t ht).trans
      (mul_le_mul_of_nonneg_left hsD L.coe_nonneg)
  have hw := hwidth t ht
  have hdiff : |a - b| * k t ≤ (1 + (G:ℝ) + K) * D := by
    have h := scaled_fiber_difference g k (s := s) (t := t) (b := b) ha hw.2.1
    have hv := hsrc.2.1
    change _ ≤ D at hv
    linarith [hL hg, hL hk]
  have hpart : |a - b| * h t ≤ Q * ((1 + (G:ℝ) + K) * D) := calc
    _ ≤ |a - b| * (Q * k t) := mul_le_mul_of_nonneg_left hw.2.2 (abs_nonneg _)
    _ = Q * (|a - b| * k t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hdiff hQ
  change _ ≤ _ * D
  have hv := fiber_vertical_bound f h (s := s) (t := t) (b := b) ha hw.1
  linarith [hdst.2.2, hL hf, hL hh]
public def tentWidth (s : ℝ) : ℝ := min s (1 - s)
private theorem tentWidth_lipschitz : LipschitzWith 1 tentWidth := by
  have hr : LipschitzWith 1 (fun s : ℝ => 1 - s) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
      show (1 - s) - (1 - t) = -(s - t) by ring, abs_neg]
  change LipschitzWith 1 (fun s : ℝ => min s (1 - s))
  simpa [Function.id_def] using LipschitzWith.id.min hr
theorem graphFiber_tent_bilipschitz {f w : ℝ → ℝ} {F W : ℝ≥0} {q Q : ℝ}
    (hf : LipschitzOnWith F f interval) (hw : LipschitzOnWith W w interval)
    (hq : 0 < q) (hQ : 0 ≤ Q)
    (width : ∀ s ∈ interval, q * tentWidth s ≤ w s ∧ w s ≤ Q * tentWidth s)
    {s t a b : ℝ} (hs : s ∈ interval) (ht : t ∈ interval) (ha : a ∈ interval) :
    let dt := dist (graphFiber 0 tentWidth s a) (graphFiber 0 tentWidth t b)
    let dw := dist (graphFiber f w s a) (graphFiber f w t b)
    dw ≤ (1 + (F:ℝ) + W + 2 * Q) * dt ∧
      dt ≤ (2 + (1 + (F:ℝ) + W) / q) * dw := by
  have htt (s : ℝ) (hs : s ∈ interval) : 0 ≤ tentWidth s :=
    le_min hs.1 (sub_nonneg.mpr hs.2)
  have hww (s : ℝ) (hs : s ∈ interval) : 0 ≤ w s :=
    (mul_nonneg hq.le (htt s hs)).trans (width s hs).1
  have h₀ : LipschitzOnWith 0 (0 : ℝ → ℝ) interval := (LipschitzWith.const (0:ℝ)).lipschitzOnWith
  have h₁ := graphFiber_dist_le (b := b) hf hw h₀ tentWidth_lipschitz.lipschitzOnWith hQ
    (fun s hs => ⟨hww s hs, htt s hs, (width s hs).2⟩) hs ht ha
  have h₂ := graphFiber_dist_le (b := b) h₀ tentWidth_lipschitz.lipschitzOnWith hf hw
    (inv_nonneg.mpr hq.le) (fun s hs => ⟨htt s hs, hww s hs, by
      rw [← div_eq_inv_mul, le_div_iff₀ hq, mul_comm]
      exact (width s hs).1⟩) hs ht ha
  constructor
  · convert h₁ using 1
    push_cast
    ring
  · convert h₂ using 1
    push_cast
    ring
public def graphBand (J : Set ℝ) (f w : ℝ → ℝ) : Set Plane :=
  {z | ∃ s ∈ J, ∃ a ∈ J, graphFiber f w s a = z}
open Classical in
private noncomputable def chooseGraphMap (J : Set ℝ) (f w g k : ℝ → ℝ) (z : Plane) : Plane :=
  if hz : z ∈ graphBand J f w then
    graphFiber g k hz.choose (hz.choose_spec.2.choose)
  else z
theorem exists_bilipschitz_graphBand_map {f w : ℝ → ℝ} {F W : ℝ≥0} {q Q : ℝ}
    (hf : LipschitzOnWith F f interval) (hw : LipschitzOnWith W w interval)
    (hq : 0 < q) (hQ : 0 ≤ Q)
    (width : ∀ s ∈ interval, q * tentWidth s ≤ w s ∧ w s ≤ Q * tentWidth s) :
    ∃ T : Plane → Plane, BijOn T (graphBand interval 0 tentWidth) (graphBand interval f w) ∧
      T '' graphBand (Ioo 0 1) 0 tentWidth = graphBand (Ioo 0 1) f w ∧
      ∀ x ∈ graphBand interval 0 tentWidth, ∀ y ∈ graphBand interval 0 tentWidth,
        dist (T x) (T y) ≤ (1 + (F:ℝ) + W + 2 * Q) * dist x y ∧
          dist x y ≤ (2 + (1 + (F:ℝ) + W) / q) * dist (T x) (T y) := by
  classical
  let T := chooseGraphMap interval 0 tentWidth f w
  have hT {s a : ℝ} (hs : s ∈ interval) (ha : a ∈ interval) :
      T (graphFiber 0 tentWidth s a) = graphFiber f w s a := by
    let z := graphFiber 0 tentWidth s a
    have hz : z ∈ graphBand interval 0 tentWidth := ⟨s, hs, a, ha, rfl⟩
    let u := hz.choose
    let b := hz.choose_spec.2.choose
    have hub : graphFiber 0 tentWidth u b = z := hz.choose_spec.2.choose_spec.2
    have hh := (graphFiber_tent_bilipschitz (b := a) hf hw hq hQ width
      hz.choose_spec.1 hs hz.choose_spec.2.choose_spec.1).1
    change dist (graphFiber f w u b) _ ≤ _ * dist (graphFiber 0 tentWidth u b) z at hh
    rw [hub, dist_self, mul_zero, dist_le_zero] at hh
    change chooseGraphMap interval 0 tentWidth f w z = _
    simpa only [chooseGraphMap, dif_pos hz] using hh
  have hdist (x : Plane) (hx : x ∈ graphBand interval 0 tentWidth)
      (y : Plane) (hy : y ∈ graphBand interval 0 tentWidth) :
      dist (T x) (T y) ≤ (1 + (F:ℝ) + W + 2 * Q) * dist x y ∧
      dist x y ≤ (2 + (1 + (F:ℝ) + W) / q) * dist (T x) (T y) := by
    obtain ⟨s, hs, a, ha, rfl⟩ := hx
    obtain ⟨t, ht, b, hb, rfl⟩ := hy
    rw [hT hs ha, hT ht hb]
    exact graphFiber_tent_bilipschitz hf hw hq hQ width hs ht ha
  have hmaps (J : Set ℝ) (hJ : J ⊆ interval) :
      T '' graphBand J 0 tentWidth = graphBand J f w := by
    ext z
    constructor
    · rintro ⟨_, ⟨s, hs, a, ha, rfl⟩, rfl⟩
      exact ⟨s, hs, a, ha, (hT (hJ hs) (hJ ha)).symm⟩
    · rintro ⟨s, hs, a, ha, rfl⟩
      exact ⟨_, ⟨s, hs, a, ha, rfl⟩, hT (hJ hs) (hJ ha)⟩
  refine ⟨T, ⟨?_, ?_, ?_⟩, hmaps _ Ioo_subset_Icc_self, hdist⟩
  · exact mapsTo_iff_image_subset.mpr (hmaps _ Subset.rfl).le
  · intro x hx y hy hxy
    have hh := (hdist x hx y hy).2
    simpa only [hxy, dist_self, mul_zero, dist_le_zero] using hh
  · exact (hmaps _ Subset.rfl).ge
theorem uniformPath_of_closed_model {U V D E : Set Plane} {T : Plane → Plane}
    (hU : U ⊆ D) (hV : IsOpen V) (hE : IsClosed E) (hT : BijOn T D E)
    (himage : T '' U = V) {A L K : ℝ≥0} (hA : 0 < A) (hL : 0 < L) (hK : 0 < K)
    (hLip : LipschitzOnWith L T D)
    (hInv : ∀ x ∈ D, ∀ y ∈ D, dist x y ≤ (K:ℝ) * dist (T x) (T y))
    {x y : Plane} (hp : UniformPath U A x y) :
    UniformPath V (A * L * K) (T x) (T y) := by
  obtain ⟨γ, hγ, hlip, hclear⟩ := hp
  have hm : MapsTo T U V := mapsTo_iff_image_subset.mpr himage.le
  have hmD : MapsTo γ interval D := fun t ht => hU (hγ.2.1 ht)
  have hx : x ∈ D := hγ.2.2.1 ▸ hmD (show (0:ℝ) ∈ interval from ⟨le_rfl, zero_le_one⟩)
  have hy : y ∈ D := hγ.2.2.2 ▸ hmD (show (1:ℝ) ∈ interval from ⟨zero_le_one, le_rfl⟩)
  have hVE : V ⊆ E := by rw [← himage]; exact (image_mono hU).trans hT.1.image_subset
  refine ⟨T ∘ γ, ⟨hLip.continuousOn.comp hγ.1 hmD, hm.comp hγ.2.1,
    congrArg T hγ.2.2.1, congrArg T hγ.2.2.2⟩, ?_, ?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    have h₁ := hLip.dist_le_mul _ (hmD hs) _ (hmD ht)
    have h₂ := hlip.dist_le_mul s hs t ht
    change dist (γ s) (γ t) ≤ (A : ℝ) * dist x y * dist s t at h₂
    change dist (T (γ s)) (T (γ t)) ≤ (A : ℝ) * L * K * dist (T x) (T y) * dist s t
    calc
      _ ≤ (L : ℝ) * ((A : ℝ) * dist x y * dist s t) := h₁.trans
        (mul_le_mul_of_nonneg_left h₂ L.coe_nonneg)
      _ ≤ (L : ℝ) * ((A : ℝ) * ((K : ℝ) * dist (T x) (T y)) * dist s t) := by
        gcongr
        exact hInv x hx y hy
      _ = _ := by ring
  · intro t ht z hz
    have ht' : t ∈ interval := ⟨ht.1.le, ht.2.le⟩
    have hpV := hm (hγ.2.1 ht')
    obtain ⟨w, hw, hwd⟩ := exists_mem_frontier_infDist_compl_eq_dist hpV
      (show V ≠ univ by intro h; exact hz (h ▸ mem_univ _))
    have hwE := (hE.closure_subset_iff.mpr hVE) (frontier_subset_closure hw)
    obtain ⟨u, hu, rfl⟩ := hT.2.2 hwE
    have huU : u ∉ U := fun h => hw.2 (hV.interior_eq.symm ▸ hm h)
    have hdist : dist (T (γ t)) (T u) ≤ dist (T (γ t)) z := hwd ▸
      (infDist_le_dist_of_mem (show z ∈ Vᶜ from hz))
    have hbound := (hclear t ht u huU).trans ((hInv _ (hmD ht') _ hu).trans
      (mul_le_mul_of_nonneg_left hdist K.coe_nonneg))
    have ht₀ : 0 ≤ min t (1 - t) := le_min ht.1.le (sub_nonneg.mpr ht.2.le)
    have ha : 0 < (A : ℝ) := by exact_mod_cast hA
    have hl : 0 < (L : ℝ) := by exact_mod_cast hL
    have hk : 0 < (K : ℝ) := by exact_mod_cast hK
    rw [div_mul_eq_mul_div] at hbound
    have hmul := (div_le_iff₀ ha).mp hbound
    change dist (T x) (T y) / ((A : ℝ) * L * K) * min t (1 - t) ≤ dist (T (γ t)) z
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos (mul_pos ha hl) hk)]
    calc
      _ ≤ ((L : ℝ) * dist x y) * min t (1 - t) :=
        mul_le_mul_of_nonneg_right (hLip.dist_le_mul x hx y hy) ht₀
      _ = (L : ℝ) * (dist x y * min t (1 - t)) := by ring
      _ ≤ (L : ℝ) * ((K : ℝ) * dist (T (γ t)) z * A) :=
        mul_le_mul_of_nonneg_left hmul hl.le
      _ = _ := by ring
theorem uniformPath_convex_between_balls {G : Set Plane} {c x y : Plane} {A : ℝ≥0}
    (hA : (2:ℝ≥0) ≤ A) (hconv : Convex ℝ G) (hinner : ball c (2 / (A:ℝ)) ⊆ G)
    (houter : G ⊆ ball c 1) (hx : x ∈ G) (hy : y ∈ G) : UniformPath G A x y := by
  have ha : (2:ℝ) ≤ A := by exact_mod_cast hA
  have ha₀ : 0 < (A:ℝ) := by linarith
  let d := dist x y
  let k (t : ℝ) := 1 - d / 2 * tentWidth t
  let p : ℝ → Plane := AffineMap.lineMap x y
  let γ (t : ℝ) := AffineMap.lineMap c (p t) (k t)
  have hd : 0 ≤ d := dist_nonneg
  have hd₂ : d ≤ 2 := by
    have := dist_triangle_right x y c
    dsimp [d]
    linarith [mem_ball.mp (houter hx), mem_ball.mp (houter hy)]
  have hm₀ {t : ℝ} (ht : t ∈ interval) : 0 ≤ tentWidth t :=
    le_min ht.1 (sub_nonneg.mpr ht.2)
  have hk {t : ℝ} (ht : t ∈ interval) : k t ∈ interval := by
    have h₁ : tentWidth t ≤ 1 := (min_le_left _ _).trans ht.2
    have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ d / 2 by positivity)
    change 0 ≤ 1 - d / 2 * tentWidth t ∧ 1 - d / 2 * tentWidth t ≤ 1
    constructor <;> nlinarith [mul_nonneg hd (hm₀ ht)]
  have hp {t : ℝ} (ht : t ∈ interval) : p t ∈ G := hconv.mapsTo_lineMap hx hy ht
  have hc : c ∈ G := hinner (mem_ball_self (by positivity))
  have hkdist (s t : ℝ) : dist (k s) (k t) ≤ d / 2 * dist s t := by
    have h := tentWidth_lipschitz.dist_le_mul s t
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at h
    rw [Real.dist_eq, show k s - k t = -(d / 2) * (tentWidth s - tentWidth t) by dsimp [k]; ring,
      abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ d / 2 by positivity)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hlip : LipschitzOnWith (A * ⟨dist x y, dist_nonneg⟩) γ interval := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    let m := AffineMap.lineMap c (p t) (k s)
    have h₁ : dist (γ s) m ≤ dist (p s) (p t) := by
      change dist (AffineMap.lineMap c (p s) (k s)) (AffineMap.lineMap c (p t) (k s)) ≤ _
      rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, dist_add_left]
      exact (dist_smul_le ..).trans (by rw [Real.norm_eq_abs, abs_of_nonneg (hk hs).1]; exact mul_le_of_le_one_left dist_nonneg (hk hs).2)
    have h₂ : dist m (γ t) ≤ d / 2 * dist s t := by
      change dist (AffineMap.lineMap c (p t) (k s)) (AffineMap.lineMap c (p t) (k t)) ≤ _
      rw [dist_lineMap_lineMap]
      exact (mul_le_of_le_one_right dist_nonneg (by simpa only [dist_comm c] using (mem_ball.mp (houter (hp ht))).le)).trans (hkdist s t)
    have hchord : dist (p s) (p t) = dist s t * d := dist_lineMap_lineMap _ _ _ _
    change dist (γ s) (γ t) ≤ (A:ℝ) * d * dist s t
    have hb := mul_le_mul_of_nonneg_right ha (mul_nonneg hd (dist_nonneg (x := s) (y := t)))
    nlinarith [dist_triangle (γ s) m (γ t), mul_nonneg hd (dist_nonneg (x := s) (y := t))]
  refine ⟨γ, ⟨hlip.continuousOn, fun t ht => hconv.mapsTo_lineMap hc (hp ht) (hk ht), ?_, ?_⟩, hlip, ?_⟩
  · simp [γ, k, tentWidth, p]
  · simp [γ, k, tentWidth, p]
  · intro t ht z hz
    have ht' : t ∈ interval := ⟨ht.1.le, ht.2.le⟩
    have hcoef : d / (A:ℝ) * min t (1-t) = (2 / (A:ℝ)) * (1 - k t) := by
      dsimp [k, tentWidth]
      ring
    change d / (A:ℝ) * min t (1-t) ≤ _
    rw [hcoef]
    by_contra! hsmall
    have hpos : 0 < 1 - k t := by
      by_contra! hneg
      exact (not_lt_of_ge dist_nonneg) (hsmall.trans_le (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg))
    let u := c + (1 - k t)⁻¹ • (z - γ t)
    have hu : u ∈ G := by
      apply hinner
      rw [mem_ball, show dist u c = (1 - k t)⁻¹ * dist (γ t) z by
        rw [dist_comm (γ t), dist_eq_norm z, ← div_eq_inv_mul]
        dsimp [u]
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), div_eq_inv_mul]]
      rwa [← div_eq_inv_mul, div_lt_iff₀ hpos]
    have he : AffineMap.lineMap u (p t) (k t) = z := by
      rw [AffineMap.lineMap_apply_module]
      change (1 - k t) • (c + (1 - k t)⁻¹ • (z - γ t)) + k t • p t = z
      rw [smul_add, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      change (1 - k t) • c + (z - AffineMap.lineMap c (p t) (k t)) + k t • p t = z
      rw [AffineMap.lineMap_apply_module]
      abel
    exact hz (he ▸ hconv.mapsTo_lineMap hu (hp ht') (hk ht'))
private noncomputable abbrev xy := Complex.orthonormalBasisOneI.repr.symm
private theorem mem_open_graphBand_iff {f w : ℝ → ℝ} (hw : ∀ s ∈ Ioo (0:ℝ) 1, 0 < w s)
    (z : Plane) : z ∈ graphBand (Ioo 0 1) f w ↔ (xy z).re ∈ Ioo 0 1 ∧
      f (xy z).re < (xy z).im ∧ (xy z).im < f (xy z).re + w (xy z).re := by
  constructor
  · rintro ⟨s, hs, a, ha, rfl⟩
    simp only [graphFiber, xy, LinearIsometryEquiv.symm_apply_apply]
    exact ⟨hs, by linarith [mul_pos ha.1 (hw s hs)],
      by linarith [mul_lt_mul_of_pos_right ha.2 (hw s hs)]⟩
  · rintro ⟨hs, hlo, hhi⟩
    let s := (xy z).re
    let v := (xy z).im
    have hws : 0 < w s := hw s hs
    refine ⟨s, hs, (v - f s) / w s, ⟨div_pos (sub_pos.mpr hlo) hws, (div_lt_one hws).mpr ?_⟩, ?_⟩
    · change v < f s + w s at hhi
      linarith
    · apply xy.injective
      rw [graphFiber, show xy = Complex.orthonormalBasisOneI.repr.symm from rfl,
        LinearIsometryEquiv.symm_apply_apply]
      apply Complex.ext
      · rfl
      · change f s + (v - f s) / w s * w s = v
        rw [div_mul_cancel₀ _ hws.ne']
        ring
private theorem tent_pos {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : 0 < tentWidth s :=
  lt_min hs.1 (sub_pos.mpr hs.2)
private theorem mem_triangle (z : Plane) : z ∈ graphBand (Ioo 0 1) 0 tentWidth ↔
    0 < (xy z).im ∧ (xy z).im < (xy z).re ∧ (xy z).im + (xy z).re < 1 := by
  rw [mem_open_graphBand_iff (fun _ hs => tent_pos hs)]
  simp only [Pi.zero_apply, zero_add, tentWidth, lt_min_iff, mem_Ioo]
  constructor <;> rintro ⟨h₁,h₂,h₃⟩
  · exact ⟨h₂,h₃.1,by linarith [h₃.2]⟩
  · exact ⟨⟨by linarith,by linarith⟩,h₁,h₂,by linarith⟩
theorem tentTriangle_sandwich :
    let T := graphBand (Ioo 0 1) 0 tentWidth
    ∃ c : Plane, IsOpen T ∧ Convex ℝ T ∧ ball c (1/8) ⊆ T ∧ T ⊆ ball c 1 := by
  dsimp only
  let c : Plane := xy.symm ⟨1/2,1/4⟩
  let R := Complex.reCLM.comp xy.toContinuousLinearMap
  let I := Complex.imCLM.comp xy.toContinuousLinearMap
  have hset : graphBand (Ioo 0 1) 0 tentWidth =
      {z | 0 < I z} ∩ {z | (I - R) z < 0} ∩ {z | (I + R) z < 1} := by
    ext z
    rw [mem_triangle]
    change _ ↔ (0 < (xy z).im ∧ (xy z).im - (xy z).re < 0) ∧ (xy z).im + (xy z).re < 1
    simp only [sub_lt_zero, and_assoc]
  have hconv : Convex ℝ (graphBand (Ioo 0 1) 0 tentWidth) := by
    rw [hset]
    exact ((convex_halfSpace_gt I.toLinearMap.isLinear 0).inter
      (convex_halfSpace_lt (I - R).toLinearMap.isLinear 0)).inter
        (convex_halfSpace_lt (I + R).toLinearMap.isLinear 1)
  have hcoord (z : Plane) :
      |(xy z).re - 1 / 2| ≤ dist z c ∧ |(xy z).im - 1 / 4| ≤ dist z c ∧
      dist z c ≤ |(xy z).re - 1 / 2| + |(xy z).im - 1 / 4| := by
    rw [← xy.isometry.dist_eq z c, show xy c = ⟨1/2,1/4⟩ from xy.apply_symm_apply _, dist_eq_norm]
    let v : ℂ := xy z - ⟨1/2,1/4⟩
    exact ⟨Complex.abs_re_le_norm v, Complex.abs_im_le_norm v, Complex.norm_le_abs_re_add_abs_im v⟩
  refine ⟨c,?_,hconv,?_,?_⟩
  · rw [hset]
    exact ((isOpen_lt continuous_const I.continuous).inter
      (isOpen_lt (I-R).continuous continuous_const)).inter (isOpen_lt (I+R).continuous continuous_const)
  · intro z hz
    have hd : dist z c < 1 / 8 := hz
    obtain ⟨hr, hi, -⟩ := hcoord z
    rw [mem_triangle]
    have hr' := abs_lt.mp (hr.trans_lt hd)
    have hi' := abs_lt.mp (hi.trans_lt hd)
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro z hz
    obtain ⟨hi, hr, hs⟩ := (mem_triangle z).mp hz
    have h₁ : |(xy z).re - 1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
    have h₂ : |(xy z).im - 1/4| ≤ 1/4 := abs_le.mpr ⟨by linarith,by linarith⟩
    apply mem_ball.mpr
    linarith [(hcoord z).2.2]
theorem uniformPath_tentTriangle {x y : Plane}
    (hx : x ∈ graphBand (Ioo 0 1) 0 tentWidth) (hy : y ∈ graphBand (Ioo 0 1) 0 tentWidth) :
    UniformPath (graphBand (Ioo 0 1) 0 tentWidth) 16 x y := by
  obtain ⟨c,_,hconv,hin,hout⟩ := tentTriangle_sandwich
  exact uniformPath_convex_between_balls (c := c) (by norm_num) hconv (by convert hin using 2; norm_num)
    hout hx hy
private theorem isOpen_graphBand {f w : ℝ → ℝ} (hf : ContinuousOn f interval)
    (hw : ContinuousOn w interval) (hpos : ∀ s ∈ Ioo (0:ℝ) 1, 0 < w s) :
    IsOpen (graphBand (Ioo 0 1) f w) := by
  let r (z : Plane) := (xy z).re
  let i (z : Plane) := (xy z).im
  have hr : Continuous r := Complex.continuous_re.comp xy.continuous
  have hi : Continuous i := Complex.continuous_im.comp xy.continuous
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  obtain ⟨hs,hlo,hhi⟩ := (mem_open_graphBand_iff hpos z).mp hz
  have hsr : interval ∈ nhds (r z) := Icc_mem_nhds hs.1 hs.2
  have hff : ContinuousAt (f ∘ r) z := (hf.continuousAt hsr).comp hr.continuousAt
  have hww : ContinuousAt (w ∘ r) z := (hw.continuousAt hsr).comp hr.continuousAt
  have hx := hr.continuousAt (isOpen_Ioo.mem_nhds hs)
  have hy := hff.eventually_lt (hi.continuousAt (x := z)) hlo
  have hv := (hi.continuousAt (x := z)).eventually_lt (hff.add hww) hhi
  filter_upwards [hx,hy,hv] with p hp ha hb
  exact (mem_open_graphBand_iff hpos p).mpr ⟨hp,ha,hb⟩
private theorem isCompact_closed_graphBand {f w : ℝ → ℝ} (hf : ContinuousOn f interval)
    (hw : ContinuousOn w interval) : IsCompact (graphBand interval f w) := by
  let B := interval ×ˢ interval
  have hf' : ContinuousOn (fun p : ℝ × ℝ => f p.1) B :=
    hf.comp continuous_fst.continuousOn (fun _ h => h.1)
  have hw' : ContinuousOn (fun p : ℝ × ℝ => w p.1) B :=
    hw.comp continuous_fst.continuousOn (fun _ h => h.1)
  have hcont : ContinuousOn (fun p : ℝ × ℝ => graphFiber f w p.1 p.2) B :=
    Complex.orthonormalBasisOneI.repr.continuous.comp_continuousOn
      (Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
        (continuous_fst.continuousOn.prodMk (hf'.add (continuous_snd.continuousOn.mul hw'))))
  have himg : (fun p : ℝ × ℝ => graphFiber f w p.1 p.2) '' B = graphBand interval f w := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1,hp.1,p.2,hp.2,rfl⟩
    · rintro ⟨s,hs,a,ha,rfl⟩
      exact ⟨(s,a),⟨hs,ha⟩,rfl⟩
  exact himg ▸ (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hcont
theorem uniformPath_graphCrescent {f w : ℝ → ℝ} {F W q Q : ℝ≥0}
    (hf : LipschitzOnWith F f interval) (hw : LipschitzOnWith W w interval) (hq : 0 < q)
    (width : ∀ s ∈ interval, (q:ℝ) * tentWidth s ≤ w s ∧ w s ≤ (Q:ℝ) * tentWidth s)
    {x y : Plane} (hx : x ∈ graphBand (Ioo 0 1) f w) (hy : y ∈ graphBand (Ioo 0 1) f w) :
    UniformPath (graphBand (Ioo 0 1) f w)
      (16 * (1 + F + W + 2 * Q) * (2 + (1 + F + W) / q)) x y := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  obtain ⟨T,hT,hmap,hd⟩ := exists_bilipschitz_graphBand_map hf hw hq' Q.coe_nonneg width
  rw [← hmap] at hx hy
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  have hpos (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : 0 < w s :=
    (mul_pos hq' (tent_pos hs)).trans_le (width s ⟨hs.1.le,hs.2.le⟩).1
  refine uniformPath_of_closed_model ?_ (isOpen_graphBand hf.continuousOn hw.continuousOn hpos)
    (isCompact_closed_graphBand hf.continuousOn hw.continuousOn).isClosed hT hmap
    (by norm_num) (by positivity) (by positivity) ?_ ?_ (uniformPath_tentTriangle hu hv)
  · rintro z ⟨s,hs,a,ha,rfl⟩
    exact ⟨s,⟨hs.1.le,hs.2.le⟩,a,⟨ha.1.le,ha.2.le⟩,rfl⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa using (hd x hx y hy).1
  · intro x hx y hy
    simpa using (hd x hx y hy).2
end Mo510489
end

-- === MOD: Mo510489.BishopCrescentCaps ===
section
namespace Mo510489
open Set Metric
open scoped NNReal
open OMA.S_mo_510489
public noncomputable def circularCapHeight (c s : ℝ) : ℝ :=
  Real.sqrt (c ^ 2 + s * (1 - s)) - c
theorem circularCapHeight_circle {s : ℝ} (hs : s ∈ interval) (c : ℝ) :
    (s - 1 / 2) ^ 2 + (circularCapHeight c s + c) ^ 2 = c ^ 2 + 1 / 4 := by
  have hu : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
  rw [circularCapHeight, sub_add_cancel, Real.sq_sqrt (by positivity)]
  ring
theorem circularCapHeight_sub_lower {a b s : ℝ} (ha : 0 < a) (hab : a < b)
    (hs : s ∈ interval) :
    (b - a) / (2 * (2 * b + 1) ^ 2) * tentWidth s ≤
      circularCapHeight a s - circularCapHeight b s := by
  let u := s * (1 - s)
  have hu : 0 ≤ u := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
  have hu' : u ≤ 1 / 4 := by dsimp [u]; nlinarith [sq_nonneg (s - 1 / 2)]
  have ht : 0 ≤ tentWidth s := le_min hs.1 (sub_nonneg.mpr hs.2)
  have hUt : tentWidth s ≤ 2 * u := by
    dsimp [tentWidth,u]
    by_cases h : s ≤ 1 - s
    · rw [min_eq_left h]
      nlinarith [mul_nonneg hs.1 (show 0 ≤ 1 - 2*s by linarith)]
    · rw [min_eq_right (le_of_lt (not_le.mp h))]
      nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (show 0 ≤ 2*s - 1 by linarith)]
  let D (c : ℝ) := Real.sqrt (c ^ 2 + u) + c
  have hDa : 0 < D a := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) ha
  have hDb : 0 < D b := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (ha.trans hab)
  have hid (c : ℝ) (hd : 0 < D c) : circularCapHeight c s = u / D c := by
    apply (eq_div_iff hd.ne').mpr
    dsimp [circularCapHeight,D]
    nlinarith [Real.sq_sqrt (show 0 ≤ c^2 + u by positivity)]
  have hsum : D a + (b-a) ≤ D b := by
    have hle := Real.sqrt_le_sqrt (show a ^ 2 + u ≤ b ^ 2 + u by nlinarith)
    dsimp [D]
    linarith
  have hBound (c : ℝ) (hc : 0 ≤ c) (hcb : c ≤ b) : D c ≤ 2*b+1 := by
    have hr : Real.sqrt (c ^ 2 + u) ≤ c + 1 := by
      nlinarith [Real.sq_sqrt (show 0 ≤ c^2+u by positivity), Real.sqrt_nonneg (c^2+u)]
    dsimp [D]
    linarith
  have hp : D a * D b ≤ (2*b+1)^2 := by
    rw [pow_two]
    exact mul_le_mul (hBound a ha.le hab.le) (hBound b (ha.trans hab).le le_rfl) hDb.le (by linarith)
  have he : 0 < 2 * (2*b+1)^2 := by positivity [ha.trans hab]
  rw [hid a hDa, hid b hDb, show u / D a - u / D b = u * (D b - D a) / (D a * D b) by
    field_simp]
  rw [div_mul_eq_mul_div, div_le_div_iff₀ he (mul_pos hDa hDb)]
  calc
    _ ≤ ((b - a) * (2*u)) * (2*b + 1)^2 := by
      gcongr
    _ ≤ (u * (D b - D a)) * (2*(2*b+1)^2) := by
      have h := mul_le_mul_of_nonneg_left (show b-a ≤ D b - D a by linarith) hu
      nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (2*b+1))]
theorem width_le_tentWidth {w : ℝ → ℝ} {W : ℝ≥0} (hw : LipschitzOnWith W w interval)
    (h₀ : w 0 = 0) (h₁ : w 1 = 0) {s : ℝ} (hs : s ∈ interval) :
    w s ≤ (W:ℝ) * tentWidth s := by
  have H₀ := hw.dist_le_mul s hs 0 (show (0:ℝ) ∈ interval from ⟨le_rfl,zero_le_one⟩)
  have H₁ := hw.dist_le_mul s hs 1 (show (1:ℝ) ∈ interval from ⟨zero_le_one,le_rfl⟩)
  rw [h₀, Real.dist_eq, sub_zero, Real.dist_eq, sub_zero, abs_of_nonneg hs.1] at H₀
  rw [h₁, Real.dist_eq, sub_zero, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)] at H₁
  dsimp [tentWidth]
  by_cases h : s ≤ 1 - s
  · rw [min_eq_left h]
    exact (le_abs_self _).trans H₀
  · rw [min_eq_right (le_of_lt (not_le.mp h))]
    exact (le_abs_self _).trans H₁
theorem uniformPath_constant_of_circular_cap_gap {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (F W : ℝ≥0) : ∃ A : ℝ≥0, 1 ≤ A ∧ ∀ f w : ℝ → ℝ,
      LipschitzOnWith F f interval → LipschitzOnWith W w interval →
      w 0 = 0 → w 1 = 0 →
      (∀ s ∈ interval, circularCapHeight a s - circularCapHeight b s ≤ w s) →
      ∀ x ∈ graphBand (Ioo 0 1) f w, ∀ y ∈ graphBand (Ioo 0 1) f w,
        UniformPath (graphBand (Ioo 0 1) f w) A x y := by
  have hq : 0 < (b-a) / (2 * (2*b+1)^2) := by positivity [sub_pos.mpr hab, ha.trans hab]
  let q : ℝ≥0 := ⟨_,hq.le⟩
  have hq' : 0 < q := by exact_mod_cast hq
  refine ⟨16 * (1 + F + W + 2 * W) * (2 + (1 + F + W) / q), ?_, ?_⟩
  · have h₁ : (1:ℝ≥0) ≤ 1 + F + W + 2 * W := by linarith [(show (0:ℝ≥0) ≤ F from bot_le), (show (0:ℝ≥0) ≤ W from bot_le)]
    have h₂ : (1:ℝ≥0) ≤ 2 + (1 + F + W) / q := by linarith [(show (0:ℝ≥0) ≤ (1 + F + W) / q from bot_le)]
    calc
      1 = 1 * 1 * (1:ℝ≥0) := by ring
      _ ≤ _ := by
        gcongr
        norm_num
  · intro f w hf hw h₀ h₁ hgap x hx y hy
    apply uniformPath_graphCrescent hf hw hq' _ hx hy
    intro s hs
    exact ⟨(circularCapHeight_sub_lower ha hab hs).trans (hgap s hs),
      width_le_tentWidth hw h₀ h₁ hs⟩
theorem uniformPath_constant_of_graphs_and_lens {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (F H : ℝ≥0) : ∃ A : ℝ≥0, 1 ≤ A ∧ ∀ f h : ℝ → ℝ,
      LipschitzOnWith F f interval → LipschitzOnWith H h interval →
      h 0 = f 0 → h 1 = f 1 →
      (∀ s ∈ interval, circularCapHeight a s - circularCapHeight b s ≤ h s - f s) →
      ∀ x ∈ graphBand (Ioo 0 1) f (h-f), ∀ y ∈ graphBand (Ioo 0 1) f (h-f),
        UniformPath (graphBand (Ioo 0 1) f (h-f)) A x y := by
  obtain ⟨A,hA,hpath⟩ := uniformPath_constant_of_circular_cap_gap ha hab F (H + F)
  refine ⟨A,hA,?_⟩
  intro f h hf hh h₀ h₁ hgap
  apply hpath f (h-f) hf _ (by simp [h₀]) (by simp [h₁]) hgap
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  have hf' := hf.dist_le_mul s hs t ht
  have hh' := hh.dist_le_mul s hs t ht
  simp only [Real.dist_eq] at hf' hh' ⊢
  change |(h s - f s) - (h t - f t)| ≤ _
  rw [show (h s - f s) - (h t - f t) = (h s - h t) - (f s - f t) by ring, NNReal.coe_add, add_mul]
  exact (abs_sub ..).trans (add_le_add hh' hf')
theorem circularCapHeight_lipschitz {c : ℝ} (hc : 0 < c) :
    LipschitzOnWith ⟨(2*c)⁻¹, by positivity⟩ (circularCapHeight c) interval := by
  let r (s : ℝ) := Real.sqrt (c^2 + s * (1-s))
  have hsq (s : ℝ) (hs : s ∈ interval) : (r s)^2 = c^2 + s * (1-s) :=
    Real.sq_sqrt (add_nonneg (sq_nonneg c) (mul_nonneg hs.1 (sub_nonneg.mpr hs.2)))
  have hr (s : ℝ) (hs : s ∈ interval) : c ≤ r s := by
    have hn : 0 ≤ r s := Real.sqrt_nonneg _
    nlinarith [hsq s hs, mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  have h₁ : |1 - s - t| ≤ 1 := abs_le.mpr ⟨by linarith [hs.2,ht.2],by linarith [hs.1,ht.1]⟩
  have h₂ : (r s - r t) * (r s + r t) = (s - t) * (1-s-t) := by
    nlinarith [hsq s hs, hsq t ht]
  have h₃ := congrArg abs h₂
  rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ r s + r t by linarith [hr s hs, hr t ht])] at h₃
  change |(r s - c) - (r t - c)| ≤ (2*c)⁻¹ * |s - t|
  rw [show (r s - c) - (r t - c) = r s - r t by ring, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  calc
    _ ≤ |r s - r t| * (r s + r t) :=
      mul_le_mul_of_nonneg_left (by linarith [hr s hs, hr t ht]) (abs_nonneg _)
    _ = _ := h₃
    _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) h₁
theorem uniformPath_constant_of_circular_top {a b : ℝ} (ha : 0 < a) (hab : a < b) (F : ℝ≥0) :
    ∃ A : ℝ≥0, 1 ≤ A ∧ ∀ f : ℝ → ℝ, LipschitzOnWith F f interval →
      f 0 = 0 → f 1 = 0 → (∀ s ∈ interval, f s ≤ circularCapHeight b s) →
      let V := graphBand (Ioo 0 1) f (circularCapHeight a - f)
      ∀ x ∈ V, ∀ y ∈ V, UniformPath V A x y := by
  obtain ⟨A,hA,H⟩ := uniformPath_constant_of_graphs_and_lens ha hab F ⟨(2*a)⁻¹, by positivity⟩
  refine ⟨A,hA,?_⟩
  intro f hf h₀ h₁ hcap
  apply H f (circularCapHeight a) hf (circularCapHeight_lipschitz ha)
  · simp [circularCapHeight, h₀, Real.sqrt_sq ha.le]
  · simp [circularCapHeight, h₁, Real.sqrt_sq ha.le]
  · intro s hs
    linarith [hcap s hs]
end Mo510489
end

-- === MOD: Mo510489.BishopCrescentExtension ===
section
namespace Mo510489
open Set Metric
open scoped NNReal
open OMA.S_mo_510489
private noncomputable abbrev basis := Complex.orthonormalBasisOneI.repr
private noncomputable abbrev px (z : Plane) := (basis.symm z).re
private noncomputable abbrev py (z : Plane) := (basis.symm z).im
private noncomputable abbrev pt (s t : ℝ) : Plane := basis ⟨s,t⟩
private theorem pt_x (s t : ℝ) : px (pt s t) = s := by simp only [px, pt, LinearIsometryEquiv.symm_apply_apply]
private theorem pt_y (s t : ℝ) : py (pt s t) = t := by simp only [py, pt, LinearIsometryEquiv.symm_apply_apply]
private theorem pt_dist (s u t v : ℝ) : dist (pt s u) (pt t v) ≤ |s - t| + |u - v| := by
  rw [pt, pt, basis.isometry.dist_eq, dist_eq_norm]
  exact Complex.norm_le_abs_re_add_abs_im ((⟨s,u⟩ : ℂ) - ⟨t,v⟩)
private theorem px_lip : LipschitzWith 1 px := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul, ← basis.symm.isometry.dist_eq x y, dist_eq_norm, Real.norm_eq_abs, px, Complex.sub_re]
    using Complex.abs_re_le_norm (basis.symm x - basis.symm y)
private theorem py_lip : LipschitzWith 1 py := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul, ← basis.symm.isometry.dist_eq x y, dist_eq_norm, Real.norm_eq_abs, py, Complex.sub_im]
    using Complex.abs_im_le_norm (basis.symm x - basis.symm y)
private def clip (t : ℝ) := max 0 (min 1 t)
private theorem clip_mem (t : ℝ) : clip t ∈ interval := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
private theorem clip_of_mem {t : ℝ} (ht : t ∈ interval) : clip t = t := by
  rw [clip,min_eq_right ht.2,max_eq_right ht.1]
private theorem clip_lip : LipschitzWith 1 clip := by
  change LipschitzWith 1 (fun t : ℝ => max 0 (min 1 t))
  exact (LipschitzWith.id.const_min 1).const_max 0
private noncomputable def fraction (l w v : ℝ) := clip ((v-l)/w)
private noncomputable def move (l w g h v : ℝ) :=
  g + fraction l w v * h + (v - (l + fraction l w v * w))
private theorem fraction_move {l w g h v : ℝ} (hw : 0 ≤ w) (hh : 0 ≤ h)
    (he : w = 0 ↔ h = 0) :
    fraction g h (move l w g h v) = fraction l w v := by
  by_cases hw₀ : w = 0
  · simp [fraction,hw₀,he.mp hw₀]
  have hw' := lt_of_le_of_ne hw (Ne.symm hw₀)
  have hh' := lt_of_le_of_ne hh (fun h' => hw₀ (he.mpr h'.symm))
  by_cases hlo : v ≤ l
  · have hv : fraction l w v = 0 := by
      dsimp [fraction,clip]
      have hle : (v-l)/w ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlo) hw
      simp [min_eq_right (hle.trans zero_le_one),max_eq_left hle]
    rw [move,hv,zero_mul,zero_mul,add_zero,add_zero]
    have hle : (g + (v-l) - g)/h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hh
    simp only [fraction,clip,min_eq_right (hle.trans zero_le_one),max_eq_left hle]
  · by_cases hhi : l+w ≤ v
    · have hle : 1 ≤ (v-l)/w := (le_div_iff₀ hw').mpr (by linarith)
      have hv : fraction l w v = 1 := by simp [fraction,clip,min_eq_left hle]
      rw [move,hv,one_mul,one_mul]
      have hle' : 1 ≤ (g + h + (v-(l+w)) - g)/h := (le_div_iff₀ hh').mpr (by linarith)
      simp [fraction,clip,min_eq_left hle']
    · have hm : (v-l)/w ∈ interval := ⟨div_nonneg (by linarith) hw, (div_le_one hw').mpr (by linarith)⟩
      have hv : fraction l w v = (v-l)/w := clip_of_mem hm
      rw [move,hv,div_mul_cancel₀ _ hw₀]
      have hzero : v - (l + (v-l)) = 0 := by ring
      rw [hzero,add_zero,fraction,add_sub_cancel_left,mul_div_cancel_right₀ _ hh'.ne']
      exact clip_of_mem hm
private theorem move_inverse {l w g h v : ℝ} (hw : 0 ≤ w) (hh : 0 ≤ h)
    (he : w = 0 ↔ h = 0) : move g h l w (move l w g h v) = v := by
  rw [move, fraction_move hw hh he, move]
  ring
private noncomputable def baseX (z : Plane) := clip (px z)
private noncomputable def fracAt (f w : ℝ → ℝ) (z : Plane) :=
  fraction (f (baseX z)) (w (baseX z)) (py z)
private noncomputable def retractBand (f w : ℝ → ℝ) (z : Plane) :=
  graphFiber f w (baseX z) (fracAt f w z)
public noncomputable def extendGraphFibers (f w g h : ℝ → ℝ) (z : Plane) : Plane :=
  pt (px z) (move (f (baseX z)) (w (baseX z)) (g (baseX z)) (h (baseX z)) (py z))
private theorem extend_inverse {f w g h : ℝ → ℝ}
    (hwidth : ∀ s ∈ interval, 0 ≤ w s ∧ 0 ≤ h s ∧ (w s = 0 ↔ h s = 0)) (z : Plane) :
    extendGraphFibers g h f w (extendGraphFibers f w g h z) = z := by
  simp only [extendGraphFibers, baseX, pt_x, pt_y]
  rw [move_inverse (hwidth _ (clip_mem _)).1 (hwidth _ (clip_mem _)).2.1 (hwidth _ (clip_mem _)).2.2]
  exact basis.apply_symm_apply z
private theorem clamped_height {l w v : ℝ} (hw : 0 ≤ w) :
    l + fraction l w v * w = max l (min (l+w) v) := by
  by_cases hw₀ : w = 0
  · simp [hw₀]
  have hp := lt_of_le_of_ne hw (Ne.symm hw₀)
  by_cases hlo : v ≤ l
  · have hle : (v-l)/w ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlo) hw
    simp [fraction,clip,min_eq_right (hle.trans zero_le_one),max_eq_left hle,
      min_eq_right (show v ≤ l+w by linarith),max_eq_left hlo]
  · by_cases hhi : l+w ≤ v
    · have hle : 1 ≤ (v-l)/w := (le_div_iff₀ hp).mpr (by linarith)
      simp [fraction,clip,min_eq_left hle,min_eq_left hhi,max_eq_right (show l ≤ l+w by linarith)]
    · have hm : (v-l)/w ∈ interval :=
        ⟨div_nonneg (by linarith) hw,(div_le_one hp).mpr (by linarith)⟩
      rw [fraction,clip_of_mem hm,div_mul_cancel₀ _ hw₀,
        min_eq_right (by linarith),max_eq_right (by linarith)]
      ring
private theorem base_lip : LipschitzWith 1 baseX := by
  change LipschitzWith 1 (clip ∘ px)
  simpa only [one_mul] using clip_lip.comp px_lip
private theorem lip_on_base {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzOnWith L f interval) :
    LipschitzWith L (f ∘ baseX) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hb : dist (baseX x) (baseX y) ≤ dist x y := by simpa using base_lip.dist_le_mul x y
  exact (hf.dist_le_mul _ (clip_mem _) _ (clip_mem _)).trans (mul_le_mul_of_nonneg_left hb L.coe_nonneg)
private def projectionConstant (F W : ℝ≥0) : ℝ≥0 := 1 + max F (max (F + W) 1)
private theorem retract_lip {f w : ℝ → ℝ} {F W : ℝ≥0} (hf : LipschitzOnWith F f interval)
    (hw : LipschitzOnWith W w interval) (hpos : ∀ s ∈ interval, 0 ≤ w s) :
    LipschitzWith (projectionConstant F W) (retractBand f w) := by
  have hlo := lip_on_base hf
  have hhi := hlo.add (lip_on_base hw)
  have hcl := hlo.max (hhi.min py_lip)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hx := clamped_height (l := f (baseX x)) (v := py x) (hpos (baseX x) (clip_mem (px x)))
  have hy := clamped_height (l := f (baseX y)) (v := py y) (hpos (baseX y) (clip_mem (px y)))
  have hb : |baseX x - baseX y| ≤ dist x y := by simpa [Real.dist_eq] using base_lip.dist_le_mul x y
  have hv := hcl.dist_le_mul x y
  have hd := pt_dist (baseX x) (f (baseX x) + fracAt f w x * w (baseX x))
    (baseX y) (f (baseX y) + fracAt f w y * w (baseX y))
  change dist (retractBand f w x) (retractBand f w y) ≤ _ at hd
  rw [fracAt,fracAt,hx,hy] at hd
  rw [Real.dist_eq] at hv
  dsimp only [Function.comp_apply] at hv
  change _ ≤ (1 + (max F (max (F + W) 1) : ℝ≥0) : ℝ) * dist x y
  linarith only [hd,hb,hv]
private theorem extend_diff (f w g h : ℝ → ℝ) (z : Plane) :
    extendGraphFibers f w g h z =
      graphFiber g h (baseX z) (fracAt f w z) + (z - retractBand f w z) := by
  apply basis.symm.injective
  rw [map_add,map_sub]
  simp only [extendGraphFibers, graphFiber, retractBand, pt, LinearIsometryEquiv.symm_apply_apply]
  apply Complex.ext
  · simp [px]
  · simp [move,fracAt,py]
private theorem extend_lip {f w g h : ℝ → ℝ} {F W B : ℝ≥0}
    (hf : LipschitzOnWith F f interval) (hw : LipschitzOnWith W w interval)
    (hpos : ∀ s ∈ interval, 0 ≤ w s)
    (hcore : ∀ s ∈ interval, ∀ t ∈ interval, ∀ a ∈ interval, ∀ b ∈ interval,
      dist (graphFiber g h s a) (graphFiber g h t b) ≤
      (B:ℝ) * dist (graphFiber f w s a) (graphFiber f w t b)) :
    LipschitzWith ((B+1) * projectionConstant F W + 1) (extendGraphFibers f w g h) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hr := (retract_lip hf hw hpos).dist_le_mul x y
  have hc := hcore (baseX x) (clip_mem _) (baseX y) (clip_mem _)
    (fracAt f w x) (clip_mem _) (fracAt f w y) (clip_mem _)
  change _ ≤ (B:ℝ) * dist (retractBand f w x) (retractBand f w y) at hc
  have hr' := dist_sub_sub_le x (retractBand f w x) y (retractBand f w y)
  rw [extend_diff,extend_diff]
  apply (dist_add_add_le ..).trans
  push_cast
  linarith only [hc,hr,hr',mul_le_mul_of_nonneg_left hr B.coe_nonneg]
private theorem extend_at_fiber {f w g h : ℝ → ℝ} {s a : ℝ} (hs : s ∈ interval)
    (ha : a ∈ interval) (h₀ : w s = 0 → h s = 0) :
    extendGraphFibers f w g h (graphFiber f w s a) = graphFiber g h s a := by
  change pt (px (pt s _)) (move (f (baseX (pt s _))) (w (baseX (pt s _)))
    (g (baseX (pt s _))) (h (baseX (pt s _))) (py (pt s _))) = pt s _
  simp only [baseX, pt_x, pt_y, clip_of_mem hs]
  by_cases hzero : w s = 0
  · simp [move, hzero, h₀ hzero]
  · have he : fraction (f s) (w s) (f s + a*w s) = a := by
      rw [fraction,add_sub_cancel_left,mul_div_cancel_right₀ _ hzero,clip_of_mem ha]
    rw [move,he,sub_self,add_zero]
theorem exists_ambient_bilipschitz_graphBand (F W q Q : ℝ≥0) (hq : 0 < q) :
    ∃ L K : ℝ≥0, 0 < L ∧ 0 < K ∧ ∀ f w : ℝ → ℝ,
      LipschitzOnWith F f interval → LipschitzOnWith W w interval →
      (∀ s ∈ interval, (q:ℝ) * tentWidth s ≤ w s ∧ w s ≤ (Q:ℝ) * tentWidth s) →
      ∃ e : Plane ≃ₜ Plane, LipschitzWith L e ∧ LipschitzWith K e.symm ∧
        (∀ s ∈ interval, ∀ a ∈ interval, e (graphFiber 0 tentWidth s a) = graphFiber f w s a) ∧
        ∀ J ⊆ interval, e '' graphBand J 0 tentWidth = graphBand J f w := by
  let B := 1 + F + W + 2*Q
  let N := 2 + (1+F+W)/q
  refine ⟨(B+1)*projectionConstant 0 1+1,(N+1)*projectionConstant F W+1,by positivity,by positivity,?_⟩
  intro f w hf hw hwidth
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have h₀ : LipschitzOnWith 0 (0 : ℝ → ℝ) interval := (LipschitzWith.const (0:ℝ)).lipschitzOnWith
  have ht : LipschitzOnWith 1 tentWidth interval := by
    have hr : LipschitzWith 1 (fun s : ℝ => 1-s) := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      rw [NNReal.coe_one,one_mul,Real.dist_eq,Real.dist_eq,
        show (1-s) - (1-t) = -(s-t) by ring, abs_neg]
    change LipschitzOnWith 1 (fun t : ℝ => min t (1-t)) interval
    simpa [Function.id_def] using (LipschitzWith.id.min hr).lipschitzOnWith (s := interval)
  have htip (s : ℝ) (hs : s ∈ interval) :
      0 ≤ tentWidth s ∧ 0 ≤ w s ∧ (tentWidth s = 0 ↔ w s = 0) := by
    have ht₀ : 0 ≤ tentWidth s := le_min hs.1 (sub_nonneg.mpr hs.2)
    have hw₀ := (mul_nonneg hq'.le ht₀).trans (hwidth s hs).1
    refine ⟨ht₀,hw₀,?_,?_⟩
    · intro h
      exact le_antisymm (by simpa [h] using (hwidth s hs).2) hw₀
    · intro h
      have hn : (q:ℝ)*tentWidth s ≤ 0 := h ▸ (hwidth s hs).1
      exact le_antisymm (nonpos_of_mul_nonpos_right hn hq') ht₀
  let T := extendGraphFibers 0 tentWidth f w
  let S := extendGraphFibers f w 0 tentWidth
  have hT : LipschitzWith ((B+1)*projectionConstant 0 1+1) T := by
    apply extend_lip h₀ ht (fun s hs => (htip s hs).1)
    intro s hs t ht' a ha b _
    simpa [B] using (graphFiber_tent_bilipschitz (b := b) hf hw hq' Q.coe_nonneg hwidth hs ht' ha).1
  have hS : LipschitzWith ((N+1)*projectionConstant F W+1) S := by
    apply extend_lip hf hw (fun s hs => (htip s hs).2.1)
    intro s hs t ht' a ha b _
    simpa [N] using (graphFiber_tent_bilipschitz (b := b) hf hw hq' Q.coe_nonneg hwidth hs ht' ha).2
  let e : Plane ≃ₜ Plane := {
    toFun := T
    invFun := S
    left_inv := extend_inverse htip
    right_inv := extend_inverse (fun s hs => ⟨(htip s hs).2.1,(htip s hs).1,(htip s hs).2.2.symm⟩)
    continuous_toFun := hT.continuous
    continuous_invFun := hS.continuous }
  have he (s : ℝ) (hs : s ∈ interval) (a : ℝ) (ha : a ∈ interval) :
      e (graphFiber 0 tentWidth s a) = graphFiber f w s a :=
    extend_at_fiber hs ha (htip s hs).2.2.mp
  refine ⟨e,hT,hS,he,?_⟩
  intro J hJ
  ext z
  constructor
  · rintro ⟨_,⟨s,hs,a,ha,rfl⟩,rfl⟩
    exact ⟨s,hs,a,ha,(he s (hJ hs) a (hJ ha)).symm⟩
  · rintro ⟨s,hs,a,ha,rfl⟩
    exact ⟨_,⟨s,hs,a,ha,rfl⟩,he s (hJ hs) a (hJ ha)⟩
end Mo510489
end

-- === MOD: Mo510489.BishopTriangleDisk ===
section
namespace Mo510489
open Set Metric
open scoped NNReal Topology
open OMA.S_mo_510489 (Plane)
private theorem lipschitz_gauge_rescale {s t : Set Plane}
    (hs : Convex ℝ s) (hs₀ : s ∈ 𝓝 0) (ht : Convex ℝ t) (ht₀ : t ∈ 𝓝 0)
    (ht₁ : t ⊆ closedBall 0 1) :
    ∃ L : ℝ≥0, 0 < L ∧ LipschitzWith L (gaugeRescale s t) := by
  obtain ⟨A,hA⟩ := hs.lipschitz_gauge hs₀
  obtain ⟨B,hB⟩ := ht.lipschitz_gauge ht₀
  let R (x : Plane) := gauge s x / gauge t x
  have hlower (x : Plane) : ‖x‖ ≤ gauge t x := by
    simpa only [div_one] using (le_gauge_of_subset_closedBall (x := x) (absorbent_nhds_zero ht₀)
      zero_le_one ht₁)
  have hupper (x : Plane) : gauge s x ≤ A * ‖x‖ := by
    simpa [Real.dist_eq,abs_of_nonneg (gauge_nonneg _)] using hA.dist_le_mul x 0
  have hR₀ (x) : 0 ≤ R x := div_nonneg (gauge_nonneg _) (gauge_nonneg _)
  have hR (x) : R x ≤ A := by
    by_cases h : gauge t x = 0
    · simp [R,h]
    · exact (div_le_iff₀ (lt_of_le_of_ne (gauge_nonneg _) (Ne.symm h))).mpr
        ((hupper x).trans (mul_le_mul_of_nonneg_left (hlower x) A.coe_nonneg))
  have hcancel (x : Plane) : R x * gauge t x = gauge s x := by
    by_cases h : gauge t x = 0
    · have hx : x = 0 := norm_eq_zero.mp (le_antisymm (h ▸ hlower x) (norm_nonneg _))
      simp [hx]
    · exact div_mul_cancel₀ _ h
  refine ⟨1+A+A+A*B,by positivity,LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  have hnum : (R x - R y) * gauge t x =
      (gauge s x - gauge s y) + R y * (gauge t y - gauge t x) := by
    linear_combination hcancel x - hcancel y
  have hdiff : |R x - R y| * ‖x‖ ≤ (A + (A:ℝ)*B) * dist x y := calc
    _ ≤ |R x - R y| * gauge t x := mul_le_mul_of_nonneg_left (hlower x) (abs_nonneg _)
    _ = |(R x - R y) * gauge t x| := by rw [abs_mul,abs_of_nonneg (gauge_nonneg _)]
    _ ≤ |gauge s x - gauge s y| + |R y| * |gauge t y - gauge t x| := by
      rw [hnum,← abs_mul]
      exact abs_add_le ..
    _ ≤ A * dist x y + (A:ℝ) * (B * dist x y) := by
      gcongr
      · simpa [Real.dist_eq] using hA.dist_le_mul x y
      · simpa [abs_of_nonneg (hR₀ y)] using hR y
      · simpa [Real.dist_eq,dist_comm y x] using hB.dist_le_mul y x
    _ = _ := by ring
  have he : gaugeRescale s t x - gaugeRescale s t y =
      (R x - R y) • x + R y • (x - y) := by
    change R x • x - R y • y = _
    rw [sub_smul,smul_sub]
    abel
  calc dist (gaugeRescale s t x) (gaugeRescale s t y)
      = ‖(R x - R y) • x + R y • (x - y)‖ := by rw [dist_eq_norm,he]
    _ ≤ ‖(R x - R y) • x‖ + ‖R y • (x - y)‖ := norm_add_le ..
    _ ≤ (A + (A:ℝ)*B) * dist x y + A * dist x y := by
      simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hR₀ y),← dist_eq_norm]
      exact add_le_add hdiff (mul_le_mul_of_nonneg_right (hR y) dist_nonneg)
    _ ≤ _ := by push_cast; nlinarith only [dist_nonneg (x := x) (y := y)]
theorem exists_disk_model_tentTriangle :
    ∃ (e : Plane ≃ₜ Plane) (L K : ℝ≥0), 0 < L ∧ 0 < K ∧ LipschitzWith L e ∧
      LipschitzWith K e.symm ∧ e '' ball 0 1 = graphBand (Ioo 0 1) 0 tentWidth := by
  let T := graphBand (Ioo 0 1) 0 tentWidth
  obtain ⟨c,hopen,hconv,hin,hout⟩ := tentTriangle_sandwich
  let j := AffineIsometryEquiv.vaddConst ℝ c
  let s := ball (0 : Plane) 1
  let t := j ⁻¹' T
  have hj : j 0 = c := zero_add _
  have htc : Convex ℝ t := hconv.affine_preimage j.toAffineEquiv.toAffineMap
  have hto : IsOpen t := hopen.preimage j.continuous
  have ht₀ : t ∈ 𝓝 (0 : Plane) := hto.mem_nhds (by
    change j 0 ∈ T
    rw [hj]
    exact hin (mem_ball_self (by norm_num)))
  have ht₁ : t ⊆ closedBall (0 : Plane) 1 := by
    intro z hz
    have h := hout hz
    change dist (j z) c < 1 at h
    rw [← hj,j.isometry.dist_eq] at h
    exact h.le
  have hsc : Convex ℝ s := convex_ball _ _
  have hs₀ : s ∈ 𝓝 (0 : Plane) := ball_mem_nhds _ zero_lt_one
  have hsb := NormedSpace.isVonNBounded_of_isBounded ℝ (s := s) isBounded_ball
  have htb := NormedSpace.isVonNBounded_of_isBounded ℝ (isBounded_closedBall.subset ht₁)
  let e := gaugeRescaleHomeomorph s t hsc hs₀ hsb htc ht₀ htb
  obtain ⟨L,hL,hlip⟩ := lipschitz_gauge_rescale hsc hs₀ htc ht₀ ht₁
  obtain ⟨K,hK,hback⟩ := lipschitz_gauge_rescale htc ht₀ hsc hs₀ ball_subset_closedBall
  have hst : e '' s = t := by
    simpa only [isOpen_ball.interior_eq,hto.interior_eq,s] using
      image_gaugeRescaleHomeomorph_interior hsc hs₀ hsb htc ht₀ htb
  let f := e.trans j.toHomeomorph
  refine ⟨f,L,K,hL,hK,?_,?_,?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (j (e x)) (j (e y)) ≤ _
    rw [j.isometry.dist_eq]
    exact hlip.dist_le_mul x y
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (e.symm (j.symm x)) (e.symm (j.symm y)) ≤ _
    exact (hback.dist_le_mul (j.symm x) (j.symm y)).trans_eq (by rw [j.symm.isometry.dist_eq])
  · change (j ∘ e) '' s = T
    rw [image_comp,hst]
    exact image_preimage_eq _ j.surjective
end Mo510489
end

namespace Mo510489.SM
open scoped Classical NNReal
public def m11 : Prop := ∀ {a b : ℝ}, 0 < a → a < b → ∀ (F : NNReal), ∃ A, 1 ≤ A ∧ ∀ (f : ℝ → ℝ), LipschitzOnWith F f OMA.S_mo_510489.interval → f 0 = 0 → f 1 = 0 → (∀ s ∈ OMA.S_mo_510489.interval, f s ≤ Mo510489.circularCapHeight b s) → have V := Mo510489.graphBand (Set.Ioo 0 1) f (Mo510489.circularCapHeight a - f); ∀ x ∈ V, ∀ y ∈ V, Mo510489.UniformPath V A x y
end Mo510489.SM

namespace OMA.R_mo_510489_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := Mo510489.SM.m11
def H2 : Prop := Mo510489.SM.m1 → Mo510489.SM.m2 → Mo510489.SM.m3 → Mo510489.SM.m4 → Mo510489.SM.m5 → Mo510489.SM.m6 → Mo510489.SM.m7 → Mo510489.SM.m8 → Mo510489.SM.m9 → Mo510489.SM.m10 → Mo510489.SM.m11 → ∃ C : ℝ, 1 ≤ C ∧ ∀ U : Set OMA.S_mo_510489.Plane, IsOpen U → OMA.S_mo_510489.IsSimplyConnected U → ∃ cuts : Set OMA.S_mo_510489.Curve, cuts.Countable ∧ (∀ γ ∈ cuts, OMA.S_mo_510489.IsCrosscut U γ) ∧ (∀ γ ∈ cuts, ∀ η ∈ cuts, γ ≠ η → Disjoint (γ '' Set.Ioo 0 1) (η '' Set.Ioo 0 1)) ∧ IsOpen (OMA.S_mo_510489.remainder U cuts) ∧ OMA.S_mo_510489.ComponentsQuasiconvex (OMA.S_mo_510489.remainder U cuts) C
theorem main : H1 → H2 → OMA.R_mo_510489_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hk
end OMA.R_mo_510489_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
