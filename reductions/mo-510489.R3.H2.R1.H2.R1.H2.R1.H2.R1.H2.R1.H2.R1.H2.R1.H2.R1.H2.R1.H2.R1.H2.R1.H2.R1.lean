import OMAReductions.R_mo_510489_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from yizhizhangxiu/mo-510489 (d463e05d) & alonamaloh/schoenflies-lean (05a43d29); see mo-510489.R3. -/
-- === MOD: Mo510489.BishopChildForwardSide ===
section
namespace Mo510489
open Set Metric Complex Filter
open scoped NNReal Topology
open OMA.S_mo_510489
noncomputable section
private noncomputable abbrev e₉ := Complex.orthonormalBasisOneI.repr
set_option maxHeartbeats 2000000 in
theorem upper_circle_vertical_point₉ {C w : ℂ} {R : ℝ}
    (hR : 0 < R) (hw : w ∈ ball C R) :
    ∃ v ∈ sphere C R, v.re = w.re ∧ w.im < v.im ∧ 0 < (v-C).im := by
  let x := (w-C).re
  let y := (w-C).im
  have hnorm : x^2+y^2 < R^2 := by
    have hh := (sq_lt_sq₀ (norm_nonneg (w-C)) hR.le).mpr (show ‖w-C‖ < R from by
      rw [← dist_eq_norm]; exact mem_ball.mp hw)
    rw [Complex.sq_norm,Complex.normSq_apply] at hh
    simpa only [x,y,pow_two] using hh
  have hrad : 0 < R^2-x^2 := by nlinarith [sq_nonneg y]
  let z := Real.sqrt (R^2-x^2)
  have hz : 0 < z := Real.sqrt_pos.2 hrad
  have hzsq : z^2 = R^2-x^2 := Real.sq_sqrt hrad.le
  have hy : y < z := by
    by_contra! hn
    have hh := (sq_le_sq₀ hz.le (hz.le.trans hn)).mpr hn
    nlinarith only [hh,hzsq,hnorm]
  let v : ℂ := ⟨w.re,C.im+z⟩
  refine ⟨v,?_,rfl,?_,?_⟩
  · rw [mem_sphere,dist_eq_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) hR.le).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [v,Complex.sub_re,Complex.sub_im]
    have hx : (w.re - C.re) = x := by simp [x,Complex.sub_re]
    rw [hx]
    nlinarith only [hzsq]
  · change w.im < C.im+z
    change w.im-C.im < z at hy
    linarith
  · change 0 < C.im+z-C.im
    linarith
set_option maxHeartbeats 2000000 in
theorem steep_lineMap₉ {K : ℝ≥0} {w u v : ℂ}
    (hu : SteepUp₇ K (u-w)) (hv : SteepUp₇ K (v-w))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    SteepUp₇ K (AffineMap.lineMap (k := ℝ) u v t-w) := by
  have he : AffineMap.lineMap (k := ℝ) u v t-w =
      ((1-t:ℝ):ℂ)*(u-w)+(t:ℂ)*(v-w) := by
    rw [AffineMap.lineMap_apply_module,Complex.real_smul,Complex.real_smul]
    push_cast; ring
  rw [he]
  unfold SteepUp₇ at hu hv ⊢
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  have ha := sub_nonneg.mpr ht.2
  have hb := ht.1
  have h1 : (K:ℝ)*|((1-t)*(u-w).re)+t*(v-w).re| ≤
      (1-t)*((K:ℝ)*|(u-w).re|)+t*((K:ℝ)*|(v-w).re|) := by
    calc
      _ ≤ (K:ℝ)*(|((1-t)*(u-w).re)|+|t*(v-w).re|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) K.coe_nonneg
      _ = _ := by rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]; ring
  apply h1.trans_lt
  by_cases h : t = 0
  · subst t; simpa using hu
  · have hh := mul_lt_mul_of_pos_left hv (lt_of_le_of_ne hb (Ne.symm h))
    have hh' := mul_le_mul_of_nonneg_left hu.le ha
    linarith only [hh,hh']
set_option maxHeartbeats 2000000 in
theorem disk_lineMap_interior₉ {C u v : ℂ} {R : ℝ}
    (hu : u ∈ ball C R) (hv : v ∈ closedBall C R)
    {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    AffineMap.lineMap (k := ℝ) u v t ∈ ball C R := by
  rw [mem_ball,dist_eq_norm]
  have he : AffineMap.lineMap (k := ℝ) u v t-C =
      ((1-t:ℝ):ℂ)*(u-C)+(t:ℂ)*(v-C) := by
    rw [AffineMap.lineMap_apply_module,Complex.real_smul,Complex.real_smul]
    push_cast; ring
  rw [he]
  have h1 : ‖u-C‖ < R := by rw [← dist_eq_norm]; exact mem_ball.mp hu
  have h2 : ‖v-C‖ ≤ R := by rw [← dist_eq_norm]; exact mem_closedBall.mp hv
  calc
    _ ≤ ‖((1-t:ℝ):ℂ)*(u-C)‖+‖(t:ℂ)*(v-C)‖ := norm_add_le _ _
    _ = (1-t)*‖u-C‖+t*‖v-C‖ := by
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
        Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2.le),abs_of_nonneg ht.1]
    _ < R := by
      have hlt := mul_lt_mul_of_pos_left h1 (sub_pos.mpr ht.2)
      have hle := mul_le_mul_of_nonneg_left h2 ht.1
      linarith only [hlt,hle]
set_option maxHeartbeats 2000000 in
theorem signed_chart_child_disk₉ {P : Set Plane} {x s y : Plane}
    (hr : 0 < clearance P x) (hs : s ∈ sphere x (clearance P x))
    (hy : 0 < clearance P y) (hsafe : s ∉ closedBall y (clearance P y)) :
    let J := signedSupportChart x s
    let C := bishopDiskCenter (e₉.symm x) (e₉.symm s) (e₉.symm y) (clearance P y)
    let R := bishopDiskRadius (e₉.symm x) (e₉.symm s) (e₉.symm y) (clearance P y)
    0 < R ∧ J '' ball y (clearance P y) = ball C R ∧
      J '' closedBall y (clearance P y) = closedBall C R ∧
      J '' sphere y (clearance P y) = sphere C R := by
  intro J C R
  have hne := chart_pole_ne_center₂ hr hs
  have hD : 0 < diskPolePower (e₉.symm s) (e₉.symm y) (clearance P y) := by
    have h := lt_of_not_ge (fun h => hsafe (mem_closedBall.mpr h))
    rw [← e₉.symm.isometry.dist_eq,dist_comm (e₉.symm s),dist_eq_norm] at h
    exact sub_pos.mpr ((sq_lt_sq₀ hy.le (norm_nonneg _)).mpr h)
  have hR : 0 < R := by
    change 0 < (2*‖e₉.symm s-e₉.symm x‖)*clearance P y / diskPolePower (e₉.symm s) (e₉.symm y) (clearance P y)
    exact div_pos (mul_pos (mul_pos (by norm_num) (norm_pos_iff.mpr (sub_ne_zero.mpr hne))) hy) hD
  have hb : e₉.symm '' ball y (clearance P y) = ball (e₉.symm y) (clearance P y) := by
    ext w
    constructor
    · rintro ⟨v,hv,rfl⟩; rw [mem_ball,e₉.symm.isometry.dist_eq]; exact hv
    · intro hw
      refine ⟨e₉ w,?_,e₉.symm_apply_apply w⟩
      rw [mem_ball,← e₉.symm.isometry.dist_eq,e₉.symm_apply_apply]; exact hw
  have hc : e₉.symm '' closedBall y (clearance P y) = closedBall (e₉.symm y) (clearance P y) := by
    ext w
    constructor
    · rintro ⟨v,hv,rfl⟩; rw [mem_closedBall,e₉.symm.isometry.dist_eq]; exact hv
    · intro hw
      refine ⟨e₉ w,?_,e₉.symm_apply_apply w⟩
      rw [mem_closedBall,← e₉.symm.isometry.dist_eq,e₉.symm_apply_apply]; exact hw
  have hf : e₉.symm '' sphere y (clearance P y) = sphere (e₉.symm y) (clearance P y) := by
    ext w
    constructor
    · rintro ⟨v,hv,rfl⟩; rw [mem_sphere,e₉.symm.isometry.dist_eq]; exact hv
    · intro hw
      refine ⟨e₉ w,?_,e₉.symm_apply_apply w⟩
      rw [mem_sphere,← e₉.symm.isometry.dist_eq,e₉.symm_apply_apply]; exact hw
  refine ⟨hR,?_,?_,?_⟩
  · change (bishopMobius (e₉.symm x) (e₉.symm s) ∘ e₉.symm) '' _ = _
    rw [image_comp,hb]; exact bishopMobius_image_disk hne hy hD
  · change (bishopMobius (e₉.symm x) (e₉.symm s) ∘ e₉.symm) '' _ = _
    rw [image_comp,hc]; exact bishopMobius_image_closedBall hne hy hD
  · change (bishopMobius (e₉.symm x) (e₉.symm s) ∘ e₉.symm) '' _ = _
    rw [image_comp,hf]; exact bishopMobius_image_child_sphere hne hy hD
set_option maxHeartbeats 2000000 in
theorem chart_child_upper_side₉ {P : Set Plane} {τ : Curve} (B : OpenCutSide₂ P τ)
    {x s y w p : Plane} {C : ℂ} {R : ℝ} {K : ℝ≥0}
    (hr : 0 < clearance P x) (hs : s ∈ sphere x (clearance P x))
    (hsafe : s ∉ closedBall y (clearance P y))
    (hD : ball y (clearance P y) ⊆ P)
    (hb : signedSupportChart x s '' ball y (clearance P y) = ball C R)
    (hc : signedSupportChart x s '' closedBall y (clearance P y) = closedBall C R)
    (hw : w ∈ cutInterior τ) (hp : p ∈ B.other)
    (hpc : p ∈ closedBall y (clearance P y))
    (hup : SteepUp₇ K (signedSupportChart x s p-signedSupportChart x s w))
    (hslope : ∀ z ∈ cutInterior τ,
      |(signedSupportChart x s z-signedSupportChart x s w).im| ≤
        (K:ℝ)*|(signedSupportChart x s z-signedSupportChart x s w).re|)
    {v : ℂ} (hv : v ∈ ball C R)
    (hd : SteepUp₇ K (v-signedSupportChart x s w)) :
    v ∈ signedSupportChart x s '' (B.other ∩ ball y (clearance P y)) := by
  let J := signedSupportChart x s
  let F (z : ℂ) := e₉ (bishopMobiusInverse (e₉.symm x) (e₉.symm s) z)
  have hnon {z : Plane} (hz : z ∈ closedBall y (clearance P y)) : z ≠ s := fun h => hsafe (h ▸ hz)
  have hF {z : ℂ} (hz : z ∈ closedBall C R) : F z ∈ closedBall y (clearance P y) ∧ J (F z) = z := by
    obtain ⟨q,hq,rfl⟩ := hc.symm ▸ hz
    have he : F (J q) = q := chart_inverse₂ hr hs (hnon hq)
    rw [he]; exact ⟨hq,rfl⟩
  have hFball {z : ℂ} (hz : z ∈ ball C R) : F z ∈ ball y (clearance P y) := by
    obtain ⟨q,hq,rfl⟩ := hb.symm ▸ hz
    have he : F (J q) = q := chart_inverse₂ hr hs (hnon (ball_subset_closedBall hq))
    rwa [he]
  have hcont : ContinuousOn F (closedBall C R) := by
    intro z hz
    have hn : z ≠ -I := by
      obtain ⟨q,hq,rfl⟩ := hc.symm ▸ hz
      exact signedSupportChart_ne_inversePole₈ hr hs (hnon hq)
    apply ContinuousAt.continuousWithinAt
    apply e₉.continuous.continuousAt.comp
    unfold bishopMobiusInverse
    exact continuousAt_const.sub (continuousAt_const.div ((continuous_id.add continuous_const).continuousAt)
      (fun h => hn (eq_neg_of_add_eq_zero_left h)))
  let L := segment ℝ v (J p)
  have hpR : J p ∈ closedBall C R := hc ▸ mem_image_of_mem J hpc
  have hLc : L ⊆ closedBall C R := (convex_closedBall _ _).segment_subset (ball_subset_closedBall hv) hpR
  have hpre : IsPreconnected (F '' L) := (convex_segment (𝕜 := ℝ) v (J p)).isPreconnected.image _ (hcont.mono hLc)
  have hpF : F (J p) = p := chart_inverse₂ hr hs (hnon hpc)
  have hLpart : F '' L ⊆ P \ cutInterior τ := by
    rintro q ⟨z,hz,rfl⟩
    have hzC := hLc hz
    have hP : F z ∈ P := by
      simp only [L] at hz
      rw [segment_eq_image_lineMap] at hz
      obtain ⟨t,ht,rfl⟩ := hz
      by_cases he : t = 1
      · subst t
        have hpP : p ∈ P \ cutInterior τ := B.partition ▸ Or.inr hp
        simpa [hpF] using hpP.1
      · exact hD (hFball (disk_lineMap_interior₉ hv hpR ⟨ht.1,lt_of_le_of_ne ht.2 he⟩))
    have hsteep : SteepUp₇ K (z-J w) := by
      simp only [L] at hz
      rw [segment_eq_image_lineMap] at hz
      obtain ⟨t,ht,rfl⟩ := hz
      exact steep_lineMap₉ hd hup ht
    refine ⟨hP,fun h => ?_⟩
    have hh := hslope (F z) h
    have hJF : signedSupportChart x s (F z) = z := by simpa only [J] using (hF hzC).2
    rw [hJF] at hh
    exact (not_lt_of_ge ((le_abs_self _).trans hh)) hsteep
  have hmeet : (F '' L ∩ B.other).Nonempty := by
    refine ⟨p,?_,hp⟩
    exact ⟨J p,right_mem_segment ℝ v (J p),hpF⟩
  have hsub := preconnected_subset_of_open_partition₂ hpre B.other_open B.outward_open
    B.separated.symm ((union_comm _ _).trans B.partition) hLpart hmeet
  have hvF := hsub (mem_image_of_mem F (left_mem_segment ℝ v (J p)))
  exact ⟨F v,⟨hvF,hFball hv⟩,(hF (ball_subset_closedBall hv)).2⟩
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
set_option maxHeartbeats 2000000 in
theorem ActiveSignedNode₃.child_other_forward₉ {T : RegularMedialStoppingTree hp hproper lo hi α}
    {x y : T.StopNode} (A : ActiveSignedNode₃ T x) (B : ActiveSignedNode₃ T y)
    (hx : x ∈ activeStopCenters P T.child T.root.val) (hxy : y.val ∈ T.child x.val)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) (hsmall : 2*α < Real.pi/2)
    (K : ℝ≥0) (hK : 1/Real.cos (2*α) ≤ (K:ℝ))
    {w : Plane} (hw : w ∈ cutInterior B.σ) (d : ℂ) (hd : SteepUp₇ K d) :
    let J := signedSupportChart x.val A.chart.pole
    ∃ δ > 0, ∀ t ∈ Ioo (0:ℝ) δ,
      J w+(t:ℂ)*d ∈ J '' ((B.chart.toOpenCutSide hα hαπ).other ∩ ball y.val (clearance P y.val)) := by
  intro J
  let X : medialAxis P := ⟨x.val,x.property.1⟩
  have hout := ((T.child_spec X).2.1 y.val hxy).1
  let Y : ↥(medialAxis P \ {x.val}) := ⟨y.val,hout.1⟩
  obtain ⟨a,b,_,hab⟩ := T.active_pair₃ hx
  have hbranch := hp.outward_branch_unique₃ hproper x.property.1
    ⟨T.root.property,Ne.symm x.property.2⟩ A.outward hout ⟨a,b,hab⟩
  have hBeq : medialBranchOf A.z = medialBranchOf Y := by
    apply Subtype.ext
    change connectedComponentIn (medialAxis P \ {x.val}) A.z.val =
      connectedComponentIn (medialAxis P \ {x.val}) y.val
    first | exact connectedComponentIn_eq hbranch | exact (connectedComponentIn_eq hbranch).symm
  have hsEq : A.chart.pole = T.pole X (medialBranchOf Y) := by rw [A.pole_eq,hBeq]
  have hsafe := (A.edge_geometry hx hxy hlo hhi hα hαπ hgap).1
  have hr := clearance_pos hp.1 hproper x.property.1.1
  have hy := clearance_pos hp.1 hproper y.property.1.1
  let C := bishopDiskCenter (e₉.symm x.val) (e₉.symm A.chart.pole) (e₉.symm y.val) (clearance P y.val)
  let R := bishopDiskRadius (e₉.symm x.val) (e₉.symm A.chart.pole) (e₉.symm y.val) (clearance P y.val)
  obtain ⟨hR,hb,hc,hf⟩ := signed_chart_child_disk₉ hr A.chart.pole_mem.1 hy hsafe
  have hwB := (B.chart.cut_zero hα hαπ).1 hw
  have hwJ : J w ∈ ball C R := hb ▸ mem_image_of_mem J hwB
  obtain ⟨v,hv,hvre,hvim,hvup⟩ := upper_circle_vertical_point₉ hR hwJ
  obtain ⟨p,hps,hpv⟩ := hf.symm ▸ hv
  have hlow := T.child_farArc_lower₆ hhi X Y hxy
  have hlow' : ∀ z ∈ rootMedialFarArc hp x.property.1 hproper Y, (J z-C).im < 0 := by
    intro z hz
    have h := hlow z hz
    change (signedSupportChart x.val (T.pole X (medialBranchOf Y)) z -
      bishopDiskCenter (e₉.symm x.val) (e₉.symm (T.pole X (medialBranchOf Y))) (e₉.symm y.val) (clearance P y.val)).im < 0 at h
    rw [← hsEq] at h; exact h
  have hpfar : p ∉ rootMedialFarArc hp x.property.1 hproper Y := by
    intro h
    have hh := hlow' p h
    rw [show J p = v from by simpa only [J] using hpv] at hh
    exact hh.not_gt hvup
  have hfree : p ∉ medialContacts P y.val := fun h => hpfar (contact_mem_rootMedialFarArc hp x.property.1 hproper Y h)
  have hpP : p ∈ P := ((sphere_inter_eq_sdiff_medialContacts hp.1 hy).symm ▸
    (show p ∈ sphere y.val (clearance P y.val) \ medialContacts P y.val from ⟨hps,hfree⟩)).2
  have hdiff : B.z.val ∉ connectedComponentIn (medialAxis P \ {y.val}) x.val := by
    rw [← connectedComponentIn_eq (hout.parent_on_root_side hp T.root.property x.property.1)]
    exact B.outward.2
  have hnear : p ∉ medialNearArc hp y.property.1 B.z.property hproper := fun h =>
    hpfar (hp.closed_outgoing_gap_subset_farArc x.property.1 hproper Y.property B.z.property hdiff (subset_closure h))
  have hpB : p ∈ (B.chart.toOpenCutSide hα hαπ).other := by
    have houtside : p ∈ P \ ball y.val (clearance P y.val) := ⟨hpP,fun h => (mem_ball.mp h).ne (mem_sphere.mp hps)⟩
    have hns : p ∉ connectedComponentIn (P \ medialSpokes P y.val) B.z.val := fun h =>
      hnear ((hp.mem_medialNearArc_iff_spokeComponent y.property.1 B.z.property hproper ⟨hps,hfree⟩).mpr h)
    exact Or.inr ⟨houtside,outside_disk_mem_slit₂ hp hproper houtside,hns⟩
  have hup : SteepUp₇ K (J p-J w) := by
    rw [show J p = v from by simpa only [J] using hpv]
    unfold SteepUp₇
    rw [Complex.sub_re,hvre,sub_self,abs_zero,mul_zero,Complex.sub_im]
    exact sub_pos.mpr hvim
  have hslope : ∀ z ∈ cutInterior B.σ, |(J z-J w).im| ≤ (K:ℝ)*|(J z-J w).re| := by
    intro z hz
    exact (A.child_cut_chord_bound₈ hx hxy hlo hhi hα hαπ hgap hsmall B.σmem hz hw).trans
      (mul_le_mul_of_nonneg_right hK (abs_nonneg _))
  let g (t : ℝ) := J w+(t:ℂ)*d
  have hg : Continuous g := by dsimp [g]; fun_prop
  have h0 : g 0 ∈ ball C R := by simpa [g] using hwJ
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp (isOpen_ball.preimage hg) 0 h0
  refine ⟨δ,hδ,fun t ht => ?_⟩
  have htB : g t ∈ ball C R := hball (by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht.1]; exact ht.2)
  have htup : SteepUp₇ K (g t-J w) := by
    have he : g t-J w = (t:ℂ)*d := by dsimp [g]; ring
    rw [he]
    unfold SteepUp₇ at hd ⊢
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
    rw [abs_mul,abs_of_pos ht.1]
    calc
      _ = t*((K:ℝ)*|d.re|) := by ring
      _ < t*d.im := mul_lt_mul_of_pos_left hd ht.1
  exact chart_child_upper_side₉ (B.chart.toOpenCutSide hα hαπ) hr A.chart.pole_mem.1 hsafe
    (ball_clearance_subset P y.val) hb hc hw hpB (sphere_subset_closedBall hps) hup hslope htB htup
end
end Mo510489
end

-- === MOD: Mo510489.BishopShellFullForward ===
section
namespace Mo510489
open Set Metric Complex Filter
open scoped NNReal Topology
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000 in
theorem OpenCutSide₂.mem_other_of_closure₉ {P : Set Plane} {τ : Curve}
    (B : OpenCutSide₂ P τ) {w : Plane} (hw : w ∈ closure B.other)
    (hP : w ∈ P) (hcut : w ∉ cutInterior τ) : w ∈ B.other := by
  have hpart : w ∈ B.outward ∪ B.other := B.partition.symm ▸ ⟨hP,hcut⟩
  exact hpart.elim (fun h => (disjoint_left.mp
    (disjoint_open_of_disjoint_closure_side B.outward_open B.separated.symm) hw h).elim) id
set_option maxHeartbeats 2000000 in
theorem chart_forward_inter_open₉ {P U V : Set Plane} {x s w : Plane} {d : ℂ}
    (hr : 0 < clearance P x) (hs : s ∈ sphere x (clearance P x))
    (hws : w ≠ s) (hU : IsOpen U) (hwU : w ∈ U) (hsV : s ∉ V)
    (hstep : ∃ δ > 0, ∀ t ∈ Ioo (0:ℝ) δ,
      signedSupportChart x s w+(t:ℂ)*d ∈ signedSupportChart x s '' V) :
    ∃ δ > 0, ∀ t ∈ Ioo (0:ℝ) δ,
      signedSupportChart x s w+(t:ℂ)*d ∈ signedSupportChart x s '' (U ∩ V) := by
  let J := signedSupportChart x s
  let g (t : ℝ) := J w+(t:ℂ)*d
  let f (t : ℝ) := e₉ (bishopMobiusInverse (e₉.symm x) (e₉.symm s) (g t))
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hg0 : g 0 = J w := by simp [g]
  have hf0 : f 0 = w := by
    dsimp only [f]; rw [hg0]; exact chart_inverse₂ hr hs hws
  have hn : g 0+I ≠ 0 := by
    rw [hg0]; exact fun h => signedSupportChart_ne_inversePole₈ hr hs hws (eq_neg_of_add_eq_zero_left h)
  have hf : ContinuousAt f 0 := by
    apply e₉.continuous.continuousAt.comp
    unfold bishopMobiusInverse
    exact continuousAt_const.sub (continuousAt_const.div ((hg.add continuous_const).continuousAt) hn)
  obtain ⟨ε,hε,hεU⟩ := Metric.mem_nhds_iff.mp (hf.preimage_mem_nhds (hU.mem_nhds (hf0.symm ▸ hwU)))
  obtain ⟨δ,hδ,hδV⟩ := hstep
  refine ⟨min ε δ,lt_min hε hδ,fun t ht => ?_⟩
  obtain ⟨v,hv,he⟩ := hδV t ⟨ht.1,ht.2.trans_le (min_le_right ..)⟩
  have hvne : v ≠ s := fun h => hsV (h ▸ hv)
  have hfV : f t = v := by
    change J v = g t at he
    dsimp only [f]; rw [← he]; exact chart_inverse₂ hr hs hvne
  have htε : t ∈ ball (0:ℝ) ε := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht.1]
    exact ht.2.trans_le (min_le_left ..)
  have hvU : v ∈ U := hfV ▸ hεU htε
  exact ⟨v,⟨hvU,hv⟩,he⟩
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.shell_child_forward₉
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) (hsmall : 2*α < Real.pi/2)
    {x y : T.StopNode} (hx : x ∈ activeStopCenters P T.child T.root.val) (hxy : y.val ∈ T.child x.val)
    (K : ℝ≥0) (hK : 1/Real.cos (2*α) ≤ (K:ℝ))
    {w : Plane} (hwcl : w ∈ closure (T.shell₅ hα hαπ hx)) (hw : w ∈ cutUnion (T.cuts y))
    (d : ℂ) (hd : SteepUp₇ K d) :
    let J := signedSupportChart x.val (T.activeSignedNode₃ hα hαπ hx).chart.pole
    ∃ δ > 0, ∀ t ∈ Ioo (0:ℝ) δ, J w+(t:ℂ)*d ∈ J '' T.shell₅ hα hαπ hx := by
  intro J
  let A := T.activeSignedNode₃ hα hαπ hx
  let I := {y : T.StopNode // y.val ∈ T.child x.val}
  let j : I := ⟨y,hxy⟩
  let B (i : I) := T.activeSignedNode₃ hα hαπ (T.child_active₅ hx i.property)
  let W := A.chart.toOpenCutSide hα hαπ
  let V (i : I) := (B i).chart.toOpenCutSide hα hαπ
  let Q := W.shell₅ V
  have hwQ : w ∈ closure Q := hwcl
  have hcut : w ∈ cutInterior (B j).σ := by
    obtain ⟨τ,hτ,hwτ⟩ := mem_iUnion₂.mp hw
    obtain ⟨κ,_,huniq⟩ := T.unique_cut_at_active (T.child_active₅ hx hxy)
    rwa [(huniq τ hτ).trans (huniq (B j).σ (B j).σmem).symm] at hwτ
  have hwW : w ∈ W.outward := (A.edge_geometry hx hxy hlo hhi hα hαπ hgap).2 (B j).σ (B j).σmem hcut
  have hwP : w ∈ P := ball_clearance_subset P y.val (((B j).chart.cut_zero hα hαπ).1 hcut)
  have hV (i : I) (hi : i ≠ j) : w ∈ (V i).other := by
    have hsub : Q ⊆ (V i).other := by
      change W.shell₅ V ⊆ (V i).other
      rw [OpenCutSide₂.shell_eq_inter₅]; exact fun _ h => mem_iInter.mp h.2 i
    apply (V i).mem_other_of_closure₉ (closure_mono hsub hwQ) hwP
    have hn : i.val.val ≠ y.val := fun h => hi (Subtype.ext (Subtype.ext h))
    have hxcopy := hx
    obtain ⟨n,hnx⟩ := hxcopy
    have hiL : i.val.val ∈ medialStopLevel T.child T.root.val ((n+1)+1) := mem_iUnion₂.mpr ⟨x.val,hnx,i.property⟩
    have hyL : y.val ∈ medialStopLevel T.child T.root.val ((n+1)+1) := mem_iUnion₂.mpr ⟨x.val,hnx,hxy⟩
    have hanti := (T.level_spec ((n+1)+1)).2.2
    have hdis := disjoint_cuts_of_directed_medialStopFamilies hp T.root.property i.val.property y.property hproper
      hn (hanti i.val.val hiL y.val hyL hn) (hanti y.val hyL i.val.val hiL hn.symm)
      (T.cuts_spec i.val) (T.cuts_spec y) (B i).σ (B i).σmem (B j).σ (B j).σmem
    exact fun h => disjoint_left.mp hdis h hcut
  let I' := {i : I // i ≠ j}
  let U := W.outward ∩ ⋂ i : I', (V i.val).other
  have hinj : Function.Injective (fun i : I => i.val.val) := fun u v h => Subtype.ext (Subtype.ext h)
  let : Finite ↥(T.child x.val) := ((T.child_spec ⟨x.val,x.property.1⟩).1).to_subtype
  let : Finite I := Finite.of_injective (fun i : I => (⟨i.val.val,i.property⟩ : T.child x.val))
    (fun u v h => hinj (by simpa using congrArg Subtype.val h))
  have hU : IsOpen U := W.outward_open.inter (isOpen_iInter_of_finite (fun i : I' => (V i.val).other_open))
  have hwU : w ∈ U := ⟨hwW,mem_iInter.mpr (fun i => hV i.val i.property)⟩
  have hsafe := (A.edge_geometry hx hxy hlo hhi hα hαπ hgap).1
  have hwne : w ≠ A.chart.pole := fun h => hsafe (h ▸ ball_subset_closedBall (((B j).chart.cut_zero hα hαπ).1 hcut))
  have hstep := A.child_other_forward₉ (B j) hx hxy hlo hhi hα hαπ hgap hsmall K hK hcut d hd
  obtain ⟨δ,hδ,hδU⟩ := chart_forward_inter_open₉ (clearance_pos hp.1 hproper x.property.1.1) A.chart.pole_mem.1
    hwne hU hwU (show A.chart.pole ∉ (V j).other ∩ ball y.val (clearance P y.val) from
      fun h => hsafe (ball_subset_closedBall h.2)) hstep
  refine ⟨δ,hδ,fun t ht => ?_⟩
  obtain ⟨v,hv,he⟩ := hδU t ht
  refine ⟨v,?_,he⟩
  change v ∈ W.shell₅ V
  rw [OpenCutSide₂.shell_eq_inter₅]
  refine ⟨hv.1.1,mem_iInter.mpr fun i => ?_⟩
  by_cases hi : i = j
  · rw [hi]; exact hv.2.1
  · exact mem_iInter.mp hv.1.2 ⟨i,hi⟩
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.shell_chart_forward_except_top₉
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) (hsmall : 2*α < Real.pi/2)
    {x : T.StopNode} (hx : x ∈ activeStopCenters P T.child T.root.val)
    (K : ℝ≥0) (hK₁ : 1 ≤ K) (hK₂ : 1/Real.cos (2*α) ≤ (K:ℝ)) :
    let A := T.activeSignedNode₃ hα hαπ hx
    let J := signedSupportChart x.val A.chart.pole
    let Q := J '' T.shell₅ hα hαπ hx
    ∃ E : Set ℂ, E.Finite ∧ ForwardInterior₈ K Q (J '' cutUnion (T.cuts x))ᶜ E := by
  intro A J Q
  obtain ⟨hQ,hcl,_,_⟩ := T.shell_chart_regular_bounded₈ hα hαπ hx
  obtain ⟨E,hE,hfor⟩ := T.shell_chart_forward_off_incident₈ hlo hhi hα hαπ hx K hK₁
  refine ⟨E,hE,fun v hv hvtop hvE d hd => ?_⟩
  by_cases hc : ∃ y : T.StopNode, y.val ∈ T.child x.val ∧ v ∈ J '' cutUnion (T.cuts y)
  · obtain ⟨y,hy,w,hw,he⟩ := hc
    have hvcl : v ∈ J '' closure (T.shell₅ hα hαπ hx) := hcl ▸ frontier_subset_closure hv
    obtain ⟨z,hz,hzv⟩ := hvcl
    have hr := clearance_pos hp.1 hproper x.property.1.1
    have hwne : w ≠ A.chart.pole := by
      intro h
      have hsafe := (A.edge_geometry hx hy hlo hhi hα hαπ hgap).1
      obtain ⟨τ,hτ,hwτ⟩ := mem_iUnion₂.mp hw
      exact hsafe (h ▸ ball_subset_closedBall (((T.cuts_spec y).1.2.2.1 τ hτ).2.2.2.2 hwτ))
    have hzne : z ≠ A.chart.pole := by
      intro h
      let W := A.chart.toOpenCutSide hα hαπ
      have hsub : T.shell₅ hα hαπ hx ⊆ W.outward := sdiff_subset
      exact disjoint_left.mp (disjoint_open_of_disjoint_closure_side W.other_open (W.separated.mono_left hsub))
        (h ▸ hz) (A.chart.pole_mem_other₈ hα hαπ)
    have hzw : z = w := chart_inj_off₂ hr A.chart.pole_mem.1 hzne hwne (hzv.trans he.symm)
    obtain ⟨δ,hδ,hstep⟩ := T.shell_child_forward₉ hlo hhi hα hαπ hgap hsmall hx hy K hK₂ (hzw ▸ hz) hw d hd
    exact ⟨δ,hδ,fun t ht => he ▸ hstep t ht⟩
  · exact hfor v hv hvE hvtop (fun y hy h => hc ⟨y,hy,h⟩) d hd
end
end Mo510489
end

-- === MOD: Mo510489.BishopShellCeiling ===
section
namespace Mo510489
open Set Metric Complex Filter
open scoped NNReal Topology
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000 in
theorem open_exists_re_off_finite₉ {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty)
    {F : Set ℝ} (hF : F.Finite) : ∃ z ∈ U, z.re ∉ F := by
  obtain ⟨w,hw⟩ := hne
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hU w hw
  obtain ⟨s,hs,hnot⟩ := (Ioo_infinite (show w.re-δ < w.re+δ by linarith)).exists_notMem_finset hF.toFinset
  let z : ℂ := ⟨s,w.im⟩
  refine ⟨z,hball ?_,fun h => hnot (hF.mem_toFinset.mpr h)⟩
  rw [mem_ball,dist_eq_norm]
  have he : z-w = ((s-w.re:ℝ):ℂ) := by apply Complex.ext <;> simp [z,Complex.sub_re,Complex.sub_im]
  rw [he,Complex.norm_real,Real.norm_eq_abs]
  exact abs_lt.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩
set_option maxHeartbeats 2000000 in
theorem highest_vertical_frontier₉ {Q : Set ℂ} (hQ : IsOpen Q)
    (hb : Bornology.IsBounded Q) {w : ℂ} (hw : w ∈ Q) :
    ∃ v ∈ frontier Q, v.re = w.re ∧ w.im < v.im ∧
      ∀ z ∈ closure Q, z.re = w.re → z.im ≤ v.im := by
  let g (t : ℝ) := (w.re:ℂ)+(t:ℂ)*I
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hgre (t : ℝ) : (g t).re = w.re := by simp [g,Complex.mul_re]
  have hgim (t : ℝ) : (g t).im = t := by simp [g,Complex.mul_im]
  have he (z : ℂ) (hz : z.re = w.re) : g z.im = z := Complex.ext ((hgre _).trans hz.symm) (hgim _)
  let S := g ⁻¹' closure Q
  obtain ⟨M,hM⟩ := hb.closure.exists_norm_le
  have hSI : S ⊆ Icc (-M) M := by
    intro t ht
    have hh : |t| ≤ M := calc
      _ = |(g t).im| := by rw [hgim]
      _ ≤ ‖g t‖ := Complex.abs_im_le_norm _
      _ ≤ M := hM _ ht
    exact abs_le.mp hh
  have hSc : IsCompact S := isCompact_Icc.of_isClosed_subset (isClosed_closure.preimage hg) hSI
  have hwS : w.im ∈ S := by change g w.im ∈ closure Q; rw [he w rfl]; exact subset_closure hw
  obtain ⟨t,ht,hmax⟩ := hSc.exists_isGreatest ⟨w.im,hwS⟩
  have htcl : g t ∈ closure Q := ht
  have hnot : g t ∉ Q := by
    intro h
    obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp (hQ.preimage hg) t h
    have hh : t+δ/2 ∈ g ⁻¹' Q := hball (by
      rw [mem_ball,Real.dist_eq,show t+δ/2-t=δ/2 by ring,abs_of_pos (half_pos hδ)]; linarith)
    have hle := hmax (show t+δ/2 ∈ S from subset_closure hh)
    linarith
  have hlt : w.im < t := by
    refine lt_of_le_of_ne (hmax hwS) ?_
    intro hh
    exact hnot (by rw [← hh,he w rfl]; exact hw)
  refine ⟨g t,?_,hgre t,by rwa [hgim],?_⟩
  · rw [frontier,hQ.interior_eq]; exact ⟨htcl,hnot⟩
  · intro z hz hzre
    rw [hgim]
    apply hmax
    change g z.im ∈ closure Q
    rwa [he z hzre]
set_option maxHeartbeats 2000000 in
theorem forward_ceiling_range₉ {Q E G : Set ℂ} {a b : ℝ} {H : ℝ → ℝ} {K : ℝ≥0}
    (hQ : IsOpen Q) (hb : Bornology.IsBounded Q) (hE : E.Finite)
    (hH : Continuous H)
    (hG : ∀ z ∈ G, z.re ∈ Ioo a b ∧ z.im = H z.re)
    (hlocal : ForwardInterior₈ K Q Gᶜ E) :
    Q ⊆ {z : ℂ | z.re ∈ Ioo a b ∧ z.im < H z.re} := by
  let D := {z : ℂ | z.re ∈ Icc a b ∧ z.im ≤ H z.re}
  have hD : IsClosed D := (isClosed_Icc.preimage Complex.continuous_re).inter
    (isClosed_le Complex.continuous_im (hH.comp Complex.continuous_re))
  have hgood (w : ℂ) (hw : w ∈ Q) (hwe : w.re ∉ Complex.re '' E) : w ∈ D := by
    obtain ⟨v,hv,hvre,hvim,hmax⟩ := highest_vertical_frontier₉ hQ hb hw
    have hvE : v ∉ E := fun h => hwe ⟨v,h,hvre⟩
    have hvG : v ∈ G := by
      by_contra hn
      have hI : SteepUp₇ K I := by unfold SteepUp₇; simp
      obtain ⟨δ,hδ,hstep⟩ := hlocal v hv hn hvE I hI
      let z := v+((δ/2:ℝ):ℂ)*I
      have hz : z ∈ Q := hstep (δ/2) ⟨half_pos hδ,by linarith⟩
      have hzre : z.re = w.re := by simp [z,Complex.mul_re,hvre]
      have hh := hmax z (subset_closure hz) hzre
      have hzI : z.im = v.im+δ/2 := by simp [z,Complex.mul_im]
      linarith
    have hh := hG v hvG
    rw [hvre] at hh
    exact ⟨⟨hh.1.1.le,hh.1.2.le⟩,hvim.le.trans_eq hh.2⟩
  have hsub : Q ⊆ D := by
    intro w hw
    by_contra hn
    obtain ⟨z,hz,hze⟩ := open_exists_re_off_finite₉ (hQ.sdiff hD) ⟨w,hw,hn⟩ (hE.image Complex.re)
    exact hz.2 (hgood z hz.1 hze)
  intro w hw
  have h := hsub hw
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hQ w hw
  have hleft : w-((δ/2:ℝ):ℂ) ∈ Q := hball (by
    rw [mem_ball,dist_eq_norm,show w-((δ/2:ℝ):ℂ)-w = -((δ/2:ℝ):ℂ) by ring,
      norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hδ)]; linarith)
  have hright : w+((δ/2:ℝ):ℂ) ∈ Q := hball (by
    rw [mem_ball,dist_eq_norm,show w+((δ/2:ℝ):ℂ)-w = ((δ/2:ℝ):ℂ) by ring,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hδ)]; linarith)
  have hup : w+((δ/2:ℝ):ℂ)*I ∈ Q := hball (by
    rw [mem_ball,dist_eq_norm,show w+((δ/2:ℝ):ℂ)*I-w = ((δ/2:ℝ):ℂ)*I by ring,
      norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hδ)]; linarith)
  have hl := (hsub hleft).1.1
  have hh := (hsub hright).1.2
  have hu := (hsub hup).2
  change a ≤ (w-((δ/2:ℝ):ℂ)).re at hl
  change (w+((δ/2:ℝ):ℂ)).re ≤ b at hh
  change (w+((δ/2:ℝ):ℂ)*I).im ≤ H (w+((δ/2:ℝ):ℂ)*I).re at hu
  simp only [Complex.add_re,Complex.sub_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,sub_zero,add_zero] at hl hh hu
  exact ⟨⟨by linarith,by linarith⟩,by linarith⟩
set_option maxHeartbeats 2000000 in
public def actualCapHeight₉ (a b α u : ℝ) : ℝ :=
  (b-a)*circularCapHeight (capAngleParameter₅ α) ((u-a)/(b-a))
set_option maxHeartbeats 2000000 in
theorem continuous_actualCapHeight₉ (a b α : ℝ) : Continuous (actualCapHeight₉ a b α) := by
  unfold actualCapHeight₉ circularCapHeight
  fun_prop
set_option maxHeartbeats 2000000 in
theorem SignedGapChart₂.cut_on_cap_graph₉ {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ}
    {x y : Plane} {hx : x ∈ medialAxis P} {hy : y ∈ medialAxis P \ {x}} {σ : Curve} {α : ℝ}
    (L : SignedGapChart₂ hp hproper hx hy α σ) (hα : 0 < α) (hαπ : α < Real.pi/2) :
    ∀ z ∈ signedSupportChart x L.pole '' cutInterior σ,
      z.re ∈ Ioo L.a L.b ∧ z.im = actualCapHeight₉ L.a L.b α z.re := by
  rintro z ⟨w,hw,rfl⟩
  let z := signedSupportChart x L.pole w
  have hwB := (L.cut_zero hα hαπ).1 hw
  have hzI : 0 < z.im := chart_ball_im₂ L.pole_mem.1 hwB
  have hG := ((L.cut_zero hα hαπ).2 w hwB).mpr hw
  rw [chart_ball_polynomial₂ L.pole_mem.1 hwB] at hG
  have hne : Complex.orthonormalBasisOneI.repr.symm w-Complex.orthonormalBasisOneI.repr.symm L.pole ≠ 0 := by
    intro h
    have he := Complex.orthonormalBasisOneI.repr.symm.injective (sub_eq_zero.mp h)
    exact (mem_ball.mp hwB).ne (he.symm ▸ mem_sphere.mp L.pole_mem.1)
  have hF : orientedTopBarrier L.a L.b α z = 0 := (mul_eq_zero.mp hG).resolve_left (Complex.normSq_pos.mpr hne).ne'
  have hre := cap_real_between₂ L.ab hα hαπ hzI hF.ge
  let u := (z.re-L.a)/(L.b-L.a)
  let v := z.im/(L.b-L.a)
  have hD : 0 < L.b-L.a := sub_pos.mpr L.ab
  have hu : u ∈ interval := ⟨div_nonneg (sub_nonneg.mpr hre.1.le) hD.le,
    (div_le_iff₀ hD).mpr (by linarith [hre.2])⟩
  have hv : 0 ≤ v := div_nonneg hzI.le hD.le
  have he : (⟨L.a+(L.b-L.a)*u,(L.b-L.a)*v⟩:ℂ) = z := by
    apply Complex.ext <;> dsimp [u,v] <;> field_simp [hD.ne'] <;> ring
  rw [← he,normalized_barrier_eq₅] at hF
  have hF' := (mul_eq_zero.mp hF).resolve_left (pow_ne_zero _ hD.ne')
  let c := capAngleParameter₅ α
  let H := circularCapHeight c u
  have hc : 0 < c := capAngleParameter_pos₅ hα hαπ
  have hH : 0 ≤ H := capHeight_nonneg₅ hc hu
  have hcircle := circularCapHeight_circle hu c
  change (u-1/2)^2+(H+c)^2=c^2+1/4 at hcircle
  change u*(1-u)-v^2-2*c*v = 0 at hF'
  have heq : (H-v)*(H+v+2*c) = 0 := by nlinarith only [hcircle,hF']
  have hEq : v = circularCapHeight (capAngleParameter₅ α) u := by
    have hn : H+v+2*c ≠ 0 := (show 0 < H+v+2*c by linarith).ne'
    exact (sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right hn)).symm
  refine ⟨hre,?_⟩
  change z.im = (L.b-L.a)*circularCapHeight (capAngleParameter₅ α) u
  rw [← hEq]
  dsimp [v]; field_simp [hD.ne'] <;> ring
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.shell_chart_range₉
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) (hsmall : 2*α < Real.pi/2)
    {x : T.StopNode} (hx : x ∈ activeStopCenters P T.child T.root.val)
    (K : ℝ≥0) (hK₁ : 1 ≤ K) (hK₂ : 1/Real.cos (2*α) ≤ (K:ℝ)) :
    let A := T.activeSignedNode₃ hα hαπ hx
    let J := signedSupportChart x.val A.chart.pole
    J '' T.shell₅ hα hαπ hx ⊆ {z : ℂ | z.re ∈ Ioo A.chart.a A.chart.b ∧
      z.im < actualCapHeight₉ A.chart.a A.chart.b α z.re} := by
  intro A J
  obtain ⟨hQ,_,_,hb⟩ := T.shell_chart_regular_bounded₈ hα hαπ hx
  obtain ⟨E,hE,hlocal⟩ := T.shell_chart_forward_except_top₉ hlo hhi hα hαπ hgap hsmall hx K hK₁ hK₂
  have hc : cutUnion (T.cuts x) = cutInterior A.σ := by
    obtain ⟨κ,_,huniq⟩ := T.unique_cut_at_active hx
    ext w
    constructor
    · intro hw
      obtain ⟨τ,hτ,hwτ⟩ := mem_iUnion₂.mp hw
      rwa [(huniq τ hτ).trans (huniq A.σ A.σmem).symm] at hwτ
    · intro hw
      exact mem_iUnion₂.mpr ⟨A.σ,A.σmem,hw⟩
  have hG : ∀ z ∈ J '' cutUnion (T.cuts x), z.re ∈ Ioo A.chart.a A.chart.b ∧
      z.im = actualCapHeight₉ A.chart.a A.chart.b α z.re := by
    rw [hc]; exact A.chart.cut_on_cap_graph₉ hα hαπ
  exact forward_ceiling_range₉ hQ hb hE (continuous_actualCapHeight₉ A.chart.a A.chart.b α) hG hlocal
end
end Mo510489
end

-- === MOD: Mo510489.BishopGraphInterval ===
section
namespace Mo510489
open Set Metric Complex Filter
open scoped NNReal Topology
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000 in
theorem steep_cone_local_closure₉ {Q C E : Set ℂ} {K : ℝ≥0}
    (hQ : IsOpen Q) (hC : IsOpen C) (hc : Convex ℝ C)
    (hE : E.Finite) (hlocal : ForwardInterior₈ K Q C E)
    {a b : ℂ} (ha : a ∈ Q) (haC : a ∈ C) (hb : b ∈ C) (hd : SteepUp₇ K (b-a)) : b ∈ closure Q := by
  classical
  by_contra hn
  let d := b-a
  have hdi : 0 < d.im := lt_of_le_of_lt (mul_nonneg K.coe_nonneg (abs_nonneg _)) hd
  let fa (s : ℝ) := a+(s:ℂ)
  let fb (s : ℝ) := b+(s:ℂ)
  have hfa : Continuous fa := by dsimp [fa]; fun_prop
  have hfb : Continuous fb := by dsimp [fb]; fun_prop
  let U := fa ⁻¹' (Q ∩ C) ∩ fb ⁻¹' (C \ closure Q)
  have hU : IsOpen U := ((hQ.inter hC).preimage hfa).inter ((hC.sdiff isClosed_closure).preimage hfb)
  have h0 : (0:ℝ) ∈ U := by simpa [U,fa,fb] using And.intro (And.intro ha haC) (And.intro hb hn)
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hU 0 h0
  let L (w : ℂ) := d.im*w.re-d.re*w.im
  let bad := (fun w : ℂ => (L w-L a)/d.im) '' E
  have hbad : bad.Finite := hE.image _
  obtain ⟨s,hs,hnot⟩ := (Ioo_infinite (show -δ < δ by linarith)).exists_notMem_finset hbad.toFinset
  have hsU : s ∈ U := hball (by rw [mem_ball,Real.dist_eq,sub_zero]; exact abs_lt.mpr hs)
  have ha' : fa s ∈ Q := hsU.1.1
  have hb' : fb s ∈ C \ closure Q := hsU.2
  have he : fa s+d = fb s := by dsimp [fa,fb,d]; ring
  have hseg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : fa s+(t:ℂ)*d ∈ C := by
    have hh := hc.segment_subset hsU.1.2 hb'.1 (lineMap_mem_segment ℝ (fa s) (fb s) ht)
    have heq : AffineMap.lineMap (k := ℝ) (fa s) (fb s) t = fa s+(t:ℂ)*d := by
      rw [AffineMap.lineMap_apply_module,Complex.real_smul,Complex.real_smul]
      rw [← he]; push_cast; ring
    exact heq ▸ hh
  have hmiss (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) : fa s+(t:ℂ)*d ∉ E := by
    intro h
    have hcalc : (L (fa s+(t:ℂ)*d)-L a)/d.im = s := by
      apply (div_eq_iff hdi.ne').mpr
      simp only [L,fa,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
      ring
    exact hnot (hbad.mem_toFinset.mpr ⟨_,h,hcalc⟩)
  have hmem := no_exit_steep_segment_forward₈ hQ hlocal ha' hd hseg hmiss
  exact hb'.2 (he ▸ hmem)
set_option maxHeartbeats 2000000 in
theorem steep_cone_local₉ {Q C E : Set ℂ} {K : ℝ≥0}
    (hQ : IsOpen Q) (hreg : interior (closure Q) = Q)
    (hC : IsOpen C) (hc : Convex ℝ C)
    (hE : E.Finite) (hlocal : ForwardInterior₈ K Q C E)
    {a b : ℂ} (ha : a ∈ Q) (haC : a ∈ C) (hb : b ∈ C) (hd : SteepUp₇ K (b-a)) : b ∈ Q := by
  let V := {w : ℂ | w ∈ C ∧ SteepUp₇ K (w-a)}
  have hdir : IsOpen {w : ℂ | SteepUp₇ K (w-a)} := by
    change IsOpen {w : ℂ | (K:ℝ)*|(w-a).re| < (w-a).im}
    exact isOpen_lt (continuous_const.mul (Complex.continuous_re.comp (continuous_id.sub continuous_const)).abs)
      (Complex.continuous_im.comp (continuous_id.sub continuous_const))
  have hV : IsOpen V := hC.inter hdir
  have hVC : V ⊆ closure Q := fun w hw => steep_cone_local_closure₉ hQ hC hc hE hlocal ha haC hw.1 hw.2
  rw [← hreg]
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hV.mem_nhds (show b ∈ V from ⟨hb,hd⟩)) hVC)
set_option maxHeartbeats 2000000 in
theorem graph_of_steep_cones_interval₉ {Q : Set ℂ} {l r : ℝ} (K : ℝ≥0) (H : ℝ → ℝ)
    (hQ : IsOpen Q)
    (hsub : ∀ z ∈ Q, z.re ∈ Ioo l r ∧ z.im < H z.re)
    (hne : ∀ u ∈ Ioo l r, ∃ v : ℝ, (⟨u,v⟩:ℂ) ∈ Q)
    (hbounded : ∀ u ∈ Ioo l r, BddBelow {v : ℝ | (⟨u,v⟩:ℂ) ∈ Q})
    (hcone : ∀ a ∈ Q, ∀ b : ℂ, b.re ∈ Ioo l r → b.im < H b.re →
      SteepUp₇ K (b-a) → b ∈ Q) :
    ∃ f : ℝ → ℝ, LipschitzOnWith K f (Ioo l r) ∧
      Q = {z : ℂ | z.re ∈ Ioo l r ∧ f z.re < z.im ∧ z.im < H z.re} := by
  let S (u : ℝ) := {v : ℝ | (⟨u,v⟩:ℂ) ∈ Q}
  let f (u : ℝ) := sInf (S u)
  have hSn (u : ℝ) (hu : u ∈ Ioo l r) : (S u).Nonempty := hne u hu
  have hfmin (u : ℝ) (hu : u ∈ Ioo l r) {v : ℝ} (hv : v ∈ S u) : f u ≤ v :=
    csInf_le (hbounded u hu) hv
  have hnear (u : ℝ) (hu : u ∈ Ioo l r) {v : ℝ} (hv : f u < v) : ∃ s ∈ S u, s < v := by
    by_contra hn
    have hle : v ≤ f u := le_csInf (hSn u hu) (fun s hs => le_of_not_gt (fun h => hn ⟨s,hs,h⟩))
    exact hv.not_ge hle
  have hbelow (u : ℝ) (hu : u ∈ Ioo l r) : f u < H u := by
    obtain ⟨v,hv⟩ := hSn u hu
    exact (hfmin u hu hv).trans_lt (hsub (⟨u,v⟩:ℂ) hv).2
  have hstrict (u : ℝ) (hu : u ∈ Ioo l r) {v : ℝ} (hv : v ∈ S u) : f u < v := by
    let g (t : ℝ) := (u:ℂ)+(t:ℂ)*I
    have hg : Continuous g := by dsimp [g]; fun_prop
    have he (t : ℝ) : g t = (⟨u,t⟩:ℂ) := by apply Complex.ext <;> simp [g,Complex.mul_re,Complex.mul_im]
    have hopen : IsOpen (S u) := by
      have hh : S u = g ⁻¹' Q := by ext t; simp only [S,mem_setOf_eq,mem_preimage,he]
      rw [hh]; exact hQ.preimage hg
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hopen v hv
    have hs : v-ε/2 ∈ S u := hball (by rw [mem_ball,Real.dist_eq,show v-ε/2-v = -(ε/2) by ring,abs_neg,abs_of_pos (half_pos hε)]; linarith)
    exact (hfmin u hu hs).trans_lt (by linarith)
  have hmem (u : ℝ) (hu : u ∈ Ioo l r) (v : ℝ) (hv : f u < v) (hvH : v < H u) : (⟨u,v⟩:ℂ) ∈ Q := by
    obtain ⟨s,hs,hsv⟩ := hnear u hu hv
    apply hcone (⟨u,s⟩:ℂ) hs (⟨u,v⟩:ℂ) hu hvH
    unfold SteepUp₇
    simp only [Complex.sub_re,Complex.sub_im,sub_self,abs_zero,mul_zero]
    exact sub_pos.mpr hsv
  have hslope (u v : ℝ) (hu : u ∈ Ioo l r) (hv : v ∈ Ioo l r) : f v-f u ≤ (K:ℝ)*|v-u| := by
    by_contra! hn
    let t := (f v+f u+(K:ℝ)*|v-u|)/2
    have ht : f u+(K:ℝ)*|v-u| < t := by dsimp [t]; linarith
    have htf : t < f v := by dsimp [t]; linarith
    obtain ⟨s,hs,hst⟩ := hnear u hu (show f u < t-(K:ℝ)*|v-u| by linarith)
    have htQ : (⟨v,t⟩:ℂ) ∈ Q := by
      apply hcone (⟨u,s⟩:ℂ) hs (⟨v,t⟩:ℂ) hv (htf.trans (hbelow v hv))
      unfold SteepUp₇
      simp only [Complex.sub_re,Complex.sub_im]
      linarith
    exact htf.not_ge (hfmin v hv htQ)
  refine ⟨f,LipschitzOnWith.of_dist_le_mul ?_,?_⟩
  · intro u hu v hv
    rw [Real.dist_eq,Real.dist_eq]
    apply abs_le.mpr
    have h₁ := hslope u v hu hv
    have h₂ := hslope v u hv hu
    rw [abs_sub_comm v u] at h₁
    exact ⟨by linarith,h₂⟩
  · ext z
    constructor
    · intro hz
      have h := hsub z hz
      have hz' : z.im ∈ S z.re := by
        change (⟨z.re,z.im⟩:ℂ) ∈ Q
        have he : (⟨z.re,z.im⟩:ℂ) = z := Complex.ext rfl rfl
        rw [he]; exact hz
      exact ⟨h.1,hstrict z.re h.1 hz',h.2⟩
    · rintro ⟨hu,hlo,hhi⟩
      have h := hmem z.re hu z.im hlo hhi
      have he : (⟨z.re,z.im⟩:ℂ) = z := Complex.ext rfl rfl
      rw [he] at h; exact h
end
end Mo510489
end

-- === MOD: Mo510489.BishopCapGraphAssembly ===
section
namespace Mo510489
open Set Metric Complex Filter
open scoped NNReal Topology
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000 in
theorem capHeight_concave_step₉ {c u v r s : ℝ} (hc : 0 < c)
    (hu : u ∈ interval) (hv : v ∈ interval) (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r+s=1) :
    r*circularCapHeight c u+s*circularCapHeight c v ≤ circularCapHeight c (r*u+s*v) := by
  let H := circularCapHeight c
  let A := r*u+s*v
  let B := r*(H u+c)+s*(H v+c)
  have hA : A ∈ interval := by
    constructor
    · exact add_nonneg (mul_nonneg hr hu.1) (mul_nonneg hs hv.1)
    · calc
        A ≤ r*1+s*1 := add_le_add (mul_le_mul_of_nonneg_left hu.2 hr) (mul_le_mul_of_nonneg_left hv.2 hs)
        _ = 1 := by linarith
  have hB : 0 ≤ B := add_nonneg (mul_nonneg hr (add_nonneg (capHeight_nonneg₅ hc hu) hc.le))
    (mul_nonneg hs (add_nonneg (capHeight_nonneg₅ hc hv) hc.le))
  have hU := circularCapHeight_circle hu c
  have hV := circularCapHeight_circle hv c
  change (u-1/2)^2+(H u+c)^2=c^2+1/4 at hU
  change (v-1/2)^2+(H v+c)^2=c^2+1/4 at hV
  have hdiff : A*(1-A)+c^2-B^2 = r*s*((u-v)^2+(H u-H v)^2) := by
    dsimp [A,B]
    rw [show s=1-r by linarith]
    linear_combination (-r)*hU+(r-1)*hV
  have hBsq : B^2 ≤ c^2+A*(1-A) := by
    have hh := mul_nonneg (mul_nonneg hr hs) (add_nonneg (sq_nonneg (u-v)) (sq_nonneg (H u-H v)))
    nlinarith only [hdiff,hh]
  have hrad : 0 ≤ c^2+A*(1-A) := add_nonneg (sq_nonneg _) (mul_nonneg hA.1 (sub_nonneg.mpr hA.2))
  have hroot : B ≤ Real.sqrt (c^2+A*(1-A)) := by
    apply (sq_le_sq₀ hB (Real.sqrt_nonneg _)).mp
    rwa [Real.sq_sqrt hrad]
  change r*H u+s*H v ≤ Real.sqrt (c^2+A*(1-A))-c
  dsimp only [B] at hroot
  have hcc : r*c+s*c=c := by rw [← add_mul,hrs,one_mul]
  nlinarith only [hroot,hcc]
set_option maxHeartbeats 2000000 in
theorem actualCap_hypograph_convex₉ {a b α : ℝ} (hab : a < b)
    (hα : 0 < α) (hαπ : α < Real.pi/2) :
    Convex ℝ {z : ℂ | z.re ∈ Ioo a b ∧ z.im < actualCapHeight₉ a b α z.re} := by
  intro z hz w hw r s hr hs hrs
  have hz' : z.re ∈ Ioo a b ∧ z.im < actualCapHeight₉ a b α z.re := hz
  have hw' : w.re ∈ Ioo a b ∧ w.im < actualCapHeight₉ a b α w.re := hw
  let c := capAngleParameter₅ α
  let D := b-a
  have hD : 0 < D := sub_pos.mpr hab
  let u := (z.re-a)/D
  let v := (w.re-a)/D
  have hu : u ∈ interval := ⟨div_nonneg (sub_nonneg.mpr hz'.1.1.le) hD.le,
    (div_le_iff₀ hD).mpr (by dsimp [D]; linarith [hz'.1.2])⟩
  have hv : v ∈ interval := ⟨div_nonneg (sub_nonneg.mpr hw'.1.1.le) hD.le,
    (div_le_iff₀ hD).mpr (by dsimp [D]; linarith [hw'.1.2])⟩
  have he : (r*z.re+s*w.re-a)/D = r*u+s*v := by
    dsimp [u,v]
    calc
      _ = (r*(z.re-a)+s*(w.re-a))/D := by congr 1; linear_combination a*hrs
      _ = _ := by rw [add_div,mul_div_assoc,mul_div_assoc]
  have hconc := capHeight_concave_step₉ (capAngleParameter_pos₅ hα hαπ) hu hv hr hs hrs
  have hH : r*actualCapHeight₉ a b α z.re+s*actualCapHeight₉ a b α w.re ≤
      actualCapHeight₉ a b α (r*z.re+s*w.re) := by
    change r*(D*circularCapHeight c u)+s*(D*circularCapHeight c v) ≤
      D*circularCapHeight c ((r*z.re+s*w.re-a)/D)
    rw [he]
    calc
      _ = D*(r*circularCapHeight c u+s*circularCapHeight c v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hconc hD.le
  change (r • z+s • w).re ∈ Ioo a b ∧ (r • z+s • w).im < actualCapHeight₉ a b α (r • z+s • w).re
  simp only [Complex.real_smul,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  have hstrict (p q P Q : ℝ) (hp : p < P) (hq : q < Q) : r*p+s*q < r*P+s*Q := by
    by_cases h : r=0
    · have h' : s=1 := by linarith
      simpa [h,h'] using hq
    · have h1 := mul_lt_mul_of_pos_left hp (lt_of_le_of_ne hr (Ne.symm h))
      have h2 := mul_le_mul_of_nonneg_left hq.le hs
      linarith only [h1,h2]
  have ha : r*a+s*a=a := by rw [← add_mul,hrs,one_mul]
  have hb : r*b+s*b=b := by rw [← add_mul,hrs,one_mul]
  exact ⟨⟨ha ▸ hstrict a a z.re w.re hz'.1.1 hw'.1.1,
    hb ▸ hstrict z.re w.re b b hz'.1.2 hw'.1.2⟩,
    (hstrict z.im w.im _ _ hz'.2 hw'.2).trans_le hH⟩
set_option maxHeartbeats 2000000 in
theorem forward_tip_lower_bounds₉ {Q G E : Set ℂ} {a b : ℝ} {K : ℝ≥0}
    (hQ : IsOpen Q) (hreg : interior (closure Q) = Q)
    (hsub : ∀ z ∈ Q, z.re ∈ Ioo a b) (hG : ∀ z ∈ G, 0 ≤ z.im)
    (hE : E.Finite) (hlocal : ForwardInterior₈ K Q Gᶜ E) :
    ∀ z ∈ Q, -(K:ℝ)*(z.re-a) ≤ z.im ∧ -(K:ℝ)*(b-z.re) ≤ z.im := by
  let C := {z : ℂ | z.im < 0}
  have hC : IsOpen C := isOpen_lt Complex.continuous_im continuous_const
  have hc : Convex ℝ C := convex_halfSpace_im_lt 0
  have hlocal' : ForwardInterior₈ K Q C E := fun w hw hCw hEw d hd =>
    hlocal w hw (fun h => (not_lt_of_ge (hG w h)) hCw) hEw d hd
  intro z hz
  have hzre := hsub z hz
  have hbound (p : ℝ) (hp : p=a ∨ p=b) : -(K:ℝ)*|p-z.re| ≤ z.im := by
    by_contra! hn
    let v : ℂ := ⟨p,(z.im+(K:ℝ)*|p-z.re|)/2⟩
    have hzC : z ∈ C := by
      change z.im < 0
      have h := mul_nonneg K.coe_nonneg (abs_nonneg (p-z.re))
      linarith
    have hvC : v ∈ C := by change (z.im+(K:ℝ)*|p-z.re|)/2 < 0; linarith
    have hd : SteepUp₇ K (v-z) := by
      unfold SteepUp₇
      change (K:ℝ)*|p-z.re| < (z.im+(K:ℝ)*|p-z.re|)/2-z.im
      linarith
    have hv := steep_cone_local₉ hQ hreg hC hc hE hlocal' hz hzC hvC hd
    have hh := hsub v hv
    change p ∈ Ioo a b at hh
    rcases hp with rfl|rfl
    · exact (lt_irrefl _ hh.1)
    · exact (lt_irrefl _ hh.2)
  have hl := hbound a (Or.inl rfl)
  have hr := hbound b (Or.inr rfl)
  rw [abs_of_neg (sub_neg.mpr hzre.1)] at hl
  rw [abs_of_pos (sub_pos.mpr hzre.2)] at hr
  exact ⟨by linarith,hr⟩
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.actual_shell_graph_open₉
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) (hsmall : 2*α < Real.pi/2)
    {η : ℝ} (hη : 0 < η) (hηlo : η ≤ Real.arcsin lo) (hηα : η < α)
    {x : T.StopNode} (hx : x ∈ activeStopCenters P T.child T.root.val)
    (K : ℝ≥0) (hK₁ : 1 ≤ K) (hK₂ : 1/Real.cos (2*α) ≤ (K:ℝ)) :
    let A := T.activeSignedNode₃ hα hαπ hx
    let J := signedSupportChart x.val A.chart.pole
    let Q := J '' T.shell₅ hα hαπ hx
    let a := A.chart.a
    let b := A.chart.b
    ∃ f : ℝ → ℝ, LipschitzOnWith K f (Ioo a b) ∧
      Q = {z : ℂ | z.re ∈ Ioo a b ∧ f z.re < z.im ∧ z.im < actualCapHeight₉ a b α z.re} ∧
      (∀ z ∈ Q, -(K:ℝ)*(z.re-a) ≤ z.im ∧ -(K:ℝ)*(b-z.re) ≤ z.im) := by
  intro A J Q a b
  let H := actualCapHeight₉ a b α
  let C := {z : ℂ | z.re ∈ Ioo a b ∧ z.im < H z.re}
  obtain ⟨hQ,_,hreg,hbd⟩ := T.shell_chart_regular_bounded₈ hα hαπ hx
  obtain ⟨E,hE,hlocal⟩ := T.shell_chart_forward_except_top₉ hlo hhi hα hαπ hgap hsmall hx K hK₁ hK₂
  have hsub : Q ⊆ C := T.shell_chart_range₉ hlo hhi hα hαπ hgap hsmall hx K hK₁ hK₂
  have hH := continuous_actualCapHeight₉ a b α
  have hC : IsOpen C := (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_lt Complex.continuous_im (hH.comp Complex.continuous_re))
  have hconv : Convex ℝ C := actualCap_hypograph_convex₉ A.chart.ab hα hαπ
  have hc : cutUnion (T.cuts x) = cutInterior A.σ := by
    obtain ⟨κ,_,huniq⟩ := T.unique_cut_at_active hx
    ext w
    constructor
    · intro hw
      obtain ⟨τ,hτ,hwτ⟩ := mem_iUnion₂.mp hw
      rwa [(huniq τ hτ).trans (huniq A.σ A.σmem).symm] at hwτ
    · intro hw
      exact mem_iUnion₂.mpr ⟨A.σ,A.σmem,hw⟩
  have hG : ∀ z ∈ J '' cutUnion (T.cuts x), z.re ∈ Ioo a b ∧ z.im = H z.re := by
    rw [hc]; exact A.chart.cut_on_cap_graph₉ hα hαπ
  have hnonneg : ∀ z ∈ J '' cutUnion (T.cuts x), 0 ≤ z.im := by
    rintro z ⟨w,hw,rfl⟩
    rw [hc] at hw
    exact (chart_ball_im₂ A.chart.pole_mem.1 ((A.chart.cut_zero hα hαπ).1 hw)).le
  have hlocC : ForwardInterior₈ K Q C E := by
    intro w hw hwC hwE d hd
    apply hlocal w hw _ hwE d hd
    intro h
    have hv : w.im < H w.re := hwC.2
    rw [← (hG w h).2] at hv
    exact lt_irrefl _ hv
  have hab : a < b := A.chart.ab
  let D := b-a
  have hD : 0 < D := sub_pos.mpr hab
  have hne : ∀ u ∈ Ioo a b, ∃ v : ℝ, (⟨u,v⟩:ℂ) ∈ Q := by
    intro u hu
    let s := (u-a)/D
    have hs : s ∈ Ioo (0:ℝ) 1 := ⟨div_pos (sub_pos.mpr hu.1) hD,
      (div_lt_iff₀ hD).mpr (by dsimp [D]; linarith [hu.2])⟩
    let l := circularCapHeight (capAngleParameter₅ (α-η)) s
    let h := circularCapHeight (capAngleParameter₅ α) s
    obtain ⟨hq,hwidth⟩ := fixed_cap_width₅ hη hηα hαπ
    have hlt : l < h := by
      have hh := hwidth s ⟨hs.1.le,hs.2.le⟩
      have ht : 0 < tentWidth s := lt_min hs.1 (sub_pos.mpr hs.2)
      exact sub_pos.mp ((mul_pos hq ht).trans_le hh)
    let v := (l+h)/2
    obtain ⟨w,hw,he⟩ := T.two_cap_band_in_shell₅ hlo hhi hα hαπ hgap hη hηlo hηα hx s hs v
      (by dsimp [v]; linarith) (by dsimp [v]; linarith)
    have hre : a+D*s=u := by dsimp [s]; field_simp [hD.ne'] <;> ring
    refine ⟨D*v,w,hw,?_⟩
    change J w = ⟨u,D*v⟩
    change J w = ⟨a+D*s,D*v⟩ at he
    rwa [hre] at he
  obtain ⟨M,hM⟩ := hbd.exists_norm_le
  have hbounded : ∀ u ∈ Ioo a b, BddBelow {v : ℝ | (⟨u,v⟩:ℂ) ∈ Q} := by
    intro u hu
    refine ⟨-M,fun v hv => ?_⟩
    have hh : |v| ≤ M := (Complex.abs_im_le_norm (⟨u,v⟩:ℂ)).trans (hM _ hv)
    exact (abs_le.mp hh).1
  obtain ⟨f,hf,he⟩ := graph_of_steep_cones_interval₉ K H hQ (fun _ hz => hsub hz) hne hbounded
    (fun z hz w hw hwH hd => steep_cone_subset_forward₈ hQ hreg hC hconv hsub hE hlocC hz ⟨hw,hwH⟩ hd)
  exact ⟨f,hf,he,forward_tip_lower_bounds₉ hQ hreg (fun _ hz => (hsub hz).1) hnonneg hE hlocal⟩
end
end Mo510489
end

-- === MOD: Mo510489.BishopPositiveCrescent ===
section
namespace Mo510489
open Set Metric Complex
open scoped NNReal
open OMA.S_mo_510489
noncomputable section
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.actual_shell_normalized_graph₉
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) (hsmall : 2*α < Real.pi/2)
    {η : ℝ} (hη : 0 < η) (hηlo : η ≤ Real.arcsin lo) (hηα : η < α)
    {x : T.StopNode} (hx : x ∈ activeStopCenters P T.child T.root.val)
    (K : ℝ≥0) (hK₁ : 1 ≤ K) (hK₂ : 1/Real.cos (2*α) ≤ (K:ℝ))
    (hK₃ : (2*capAngleParameter₅ α)⁻¹ ≤ (K:ℝ)) :
    let A := T.activeSignedNode₃ hα hαπ hx
    let J := signedSupportChart x.val A.chart.pole
    let Q := J '' T.shell₅ hα hαπ hx
    let a := A.chart.a
    let b := A.chart.b
    let c := capAngleParameter₅ α
    let d := capAngleParameter₅ (α-η)
    ∃ f : ℝ → ℝ, LipschitzOnWith K f interval ∧ f 0=0 ∧ f 1=0 ∧
      (∀ u ∈ interval, f u ≤ circularCapHeight d u) ∧
      ∀ u v : ℝ, (⟨a+(b-a)*u,(b-a)*v⟩:ℂ) ∈ Q ↔
        u ∈ Ioo (0:ℝ) 1 ∧ f u < v ∧ v < circularCapHeight c u := by
  classical
  intro A J Q a b c d
  obtain ⟨g,hg,hgraph,hbounds⟩ := T.actual_shell_graph_open₉ hlo hhi hα hαπ hgap hsmall hη hηlo hηα hx K hK₁ hK₂
  let D := b-a
  have hD : 0 < D := sub_pos.mpr A.chart.ab
  let f (u : ℝ) := if u ∈ Ioo (0:ℝ) 1 then g (a+D*u)/D else 0
  have hf0 : f 0=0 := by simp [f]
  have hf1 : f 1=0 := by simp [f]
  have f_eq (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : f u = g (a+D*u)/D := by
    dsimp only [f]
    rw [if_pos hu]
  have hc : 0 < c := capAngleParameter_pos₅ hα hαπ
  have hd : 0 < d := capAngleParameter_pos₅ (by linarith) (by linarith)
  have hbase (u : ℝ) : a+D*u ∈ Ioo a b ↔ u ∈ Ioo (0:ℝ) 1 := by
    constructor
    · intro hu
      have h₁ : D*0 < D*u := by linarith [hu.1]
      have h₂ : D*u < D*1 := by dsimp [D] at *; linarith [hu.2]
      exact ⟨(mul_lt_mul_iff_of_pos_left hD).mp h₁,(mul_lt_mul_iff_of_pos_left hD).mp h₂⟩
    · intro hu
      have h₁ := mul_lt_mul_of_pos_left hu.1 hD
      have h₂ := mul_lt_mul_of_pos_left hu.2 hD
      exact ⟨by linarith,by dsimp [D] at *; linarith⟩
  have hH (u : ℝ) : actualCapHeight₉ a b α (a+D*u) = D*circularCapHeight c u := by
    change D*circularCapHeight c ((a+D*u-a)/D) = _
    have hh : (a+D*u-a)/D = u := by field_simp [hD.ne'] <;> ring
    rw [hh]
  have heq (u v : ℝ) : (⟨a+D*u,D*v⟩:ℂ) ∈ Q ↔
      u ∈ Ioo (0:ℝ) 1 ∧ f u < v ∧ v < circularCapHeight c u := by
    change Q = {z : ℂ | z.re ∈ Ioo a b ∧ g z.re < z.im ∧ z.im < actualCapHeight₉ a b α z.re} at hgraph
    rw [hgraph]
    change (a+D*u ∈ Ioo a b ∧ g (a+D*u) < D*v ∧ D*v < actualCapHeight₉ a b α (a+D*u)) ↔ _
    rw [hbase,hH]
    constructor
    · rintro ⟨hu,hlo',hhi'⟩
      refine ⟨hu,?_,(mul_lt_mul_iff_of_pos_left hD).mp hhi'⟩
      have hfu := f_eq u hu
      rw [hfu]
      exact (div_lt_iff₀ hD).mpr (by simpa only [mul_comm v D] using hlo')
    · rintro ⟨hu,hlo',hhi'⟩
      have hh := f_eq u hu
      rw [hh] at hlo'
      exact ⟨hu,by simpa [mul_comm] using (div_lt_iff₀ hD).mp hlo',mul_lt_mul_of_pos_left hhi' hD⟩
  have hwidth (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : circularCapHeight d u < circularCapHeight c u := by
    obtain ⟨hq,hq'⟩ := fixed_cap_width₅ hη hηα hαπ
    have h := hq' u ⟨hu.1.le,hu.2.le⟩
    exact sub_pos.mp ((mul_pos hq (lt_min hu.1 (sub_pos.mpr hu.2))).trans_le h)
  have hupper (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : f u ≤ circularCapHeight d u := by
    by_contra! hn
    let v := (circularCapHeight d u+min (f u) (circularCapHeight c u))/2
    have hm : circularCapHeight d u < min (f u) (circularCapHeight c u) := lt_min hn (hwidth u hu)
    have hv₁ : circularCapHeight d u < v := by dsimp [v]; linarith
    have hv₂ : v < min (f u) (circularCapHeight c u) := by dsimp [v]; linarith
    obtain ⟨w,hw,he⟩ := T.two_cap_band_in_shell₅ hlo hhi hα hαπ hgap hη hηlo hηα hx u hu v hv₁ (hv₂.trans_le (min_le_right ..))
    have hmem : (⟨a+D*u,D*v⟩:ℂ) ∈ Q := ⟨w,hw,he⟩
    exact (hv₂.trans_le (min_le_left ..)).not_gt ((heq u v).mp hmem).2.1
  have hnon (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : 0 ≤ circularCapHeight c u := capHeight_nonneg₅ hc ⟨hu.1.le,hu.2.le⟩
  have hlow (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : -(K:ℝ)*u ≤ f u ∧ -(K:ℝ)*(1-u) ≤ f u := by
    have htest (l : ℝ) (hl : l=u ∨ l=1-u) (hlpos : 0 < l) : -(K:ℝ)*l ≤ f u := by
      by_contra! hn
      let v := (f u-(K:ℝ)*l)/2
      have hv₁ : f u < v := by dsimp [v]; linarith
      have hv₂ : v < -(K:ℝ)*l := by dsimp [v]; linarith
      have hvH : v < circularCapHeight c u := by
        have h1 := (neg_nonpos.mpr (mul_nonneg K.coe_nonneg hlpos.le)).trans (hnon u hu)
        nlinarith [hv₂, h1]
      have hh := hbounds (⟨a+D*u,D*v⟩:ℂ) ((heq u v).mpr ⟨hu,hv₁,hvH⟩)
      have hvD : D*v < -(K:ℝ)*(D*l) := calc
        D*v < D*(-(K:ℝ)*l) := mul_lt_mul_of_pos_left hv₂ hD
        _ = -(K:ℝ)*(D*l) := by ring
      rcases hl with hlu|hlu
      · have hh₁ : -(K:ℝ)*(a+D*u-a) ≤ D*v := hh.1
        have hs : a+D*u-a = D*u := by ring
        rw [hs] at hh₁
        rw [hlu] at hvD
        exact (not_lt_of_ge hh₁) hvD
      · have hh₂ : -(K:ℝ)*(b-(a+D*u)) ≤ D*v := hh.2
        have hiden : b-(a+D*u)=D*(1-u) := by dsimp [D]; ring
        rw [hiden] at hh₂
        rw [hlu] at hvD
        exact (not_lt_of_ge hh₂) hvD
    exact ⟨htest u (Or.inl rfl) hu.1,htest (1-u) (Or.inr rfl) (sub_pos.mpr hu.2)⟩
  have hfopen : LipschitzOnWith K f (Ioo (0:ℝ) 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    have hh := hg.dist_le_mul (a+D*u) ((hbase u).mpr hu) (a+D*v) ((hbase v).mpr hv)
    simp only [Real.dist_eq] at hh ⊢
    change |g (a+D*u)-g (a+D*v)| ≤ (K:ℝ)*|(a+D*u)-(a+D*v)| at hh
    change |f u-f v| ≤ (K:ℝ)*|u-v|
    rw [f_eq u hu,f_eq v hv,← sub_div,abs_div,abs_of_pos hD]
    apply (div_le_iff₀ hD).mpr
    have harg : a+D*u-(a+D*v)=D*(u-v) := by ring
    rw [harg,abs_mul,abs_of_pos hD] at hh
    calc
      |g (a+D*u)-g (a+D*v)| ≤ (K:ℝ)*(D*|u-v|) := hh
      _ = ((K:ℝ)*|u-v|)*D := by ring
  have hH0 : circularCapHeight c 0=0 := by simp [circularCapHeight,Real.sqrt_sq hc.le]
  have hH1 : circularCapHeight c 1=0 := by simp [circularCapHeight,Real.sqrt_sq hc.le]
  have endpoint {u : ℝ} (hu : u ∈ interval) (hn : u ∉ Ioo (0:ℝ) 1) : u=0 ∨ u=1 := by
    rcases eq_or_lt_of_le hu.1 with h|h
    · exact Or.inl h.symm
    · rcases eq_or_lt_of_le hu.2 with h'|h'
      · exact Or.inr h'
      · exact (hn ⟨h,h'⟩).elim
  have habs (u : ℝ) (hu : u ∈ interval) : |f u| ≤ (K:ℝ)*u ∧ |f u| ≤ (K:ℝ)*(1-u) := by
    by_cases hu' : u ∈ Ioo (0:ℝ) 1
    · have hle := (hupper u hu').trans (hwidth u hu').le
      have hcap := circularCapHeight_lipschitz hc
      have hd0 : dist u (0:ℝ) = u := by
        rw [Real.dist_eq,sub_zero,abs_of_nonneg hu.1]
      have hd1 : dist u (1:ℝ) = 1-u := by
        rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hu.2)] <;> ring
      have h₀ : circularCapHeight c u ≤ (2*c)⁻¹*u := by
        have hh := hcap.dist_le_mul u hu 0 (show (0:ℝ) ∈ interval from ⟨le_rfl,zero_le_one⟩)
        change dist (circularCapHeight c u) (circularCapHeight c 0) ≤ (2*c)⁻¹*dist u 0 at hh
        rw [hd0,Real.dist_eq,hH0,sub_zero,abs_of_nonneg (hnon u hu')] at hh
        exact hh
      have h₁ : circularCapHeight c u ≤ (2*c)⁻¹*(1-u) := by
        have hh := hcap.dist_le_mul u hu 1 (show (1:ℝ) ∈ interval from ⟨zero_le_one,le_rfl⟩)
        change dist (circularCapHeight c u) (circularCapHeight c 1) ≤ (2*c)⁻¹*dist u 1 at hh
        rw [hd1,Real.dist_eq,hH1,sub_zero,abs_of_nonneg (hnon u hu')] at hh
        exact hh
      have hKc : (2*c)⁻¹ ≤ (K:ℝ) := hK₃
      have hK0 : (2*c)⁻¹*u ≤ (K:ℝ)*u := mul_le_mul_of_nonneg_right hKc hu.1
      have hK1 : (2*c)⁻¹*(1-u) ≤ (K:ℝ)*(1-u) := mul_le_mul_of_nonneg_right hKc (sub_nonneg.mpr hu.2)
      have hlow0 : -((K:ℝ)*u) ≤ f u := by
        simpa only [neg_mul] using (hlow u hu').1
      have hlow1 : -((K:ℝ)*(1-u)) ≤ f u := by
        simpa only [neg_mul] using (hlow u hu').2
      exact ⟨abs_le.mpr ⟨hlow0,hle.trans (h₀.trans hK0)⟩,
        abs_le.mpr ⟨hlow1,hle.trans (h₁.trans hK1)⟩⟩
    · rcases endpoint hu hu' with rfl|rfl
      · simp [hf0]
      · simp [hf1]
  refine ⟨f,?_,hf0,hf1,?_,heq⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    by_cases hu' : u ∈ Ioo (0:ℝ) 1
    · by_cases hv' : v ∈ Ioo (0:ℝ) 1
      · exact hfopen.dist_le_mul u hu' v hv'
      · rcases endpoint hv hv' with rfl|rfl
        · simp only [Real.dist_eq,hf0,sub_zero,abs_of_nonneg hu.1]
          exact (habs u hu).1
        · have hdist : dist u (1:ℝ) = 1-u := by
            rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hu.2)] <;> ring
          rw [hdist,Real.dist_eq,hf1,sub_zero]
          exact (habs u hu).2
    · rcases endpoint hu hu' with rfl|rfl
      · rw [dist_comm (f 0),dist_comm (0:ℝ)]
        simp only [Real.dist_eq,hf0,sub_zero,abs_of_nonneg hv.1]
        exact (habs v hv).1
      · rw [dist_comm (f 1),dist_comm (1:ℝ)]
        have hdist : dist v (1:ℝ) = 1-v := by
          rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hv.2)] <;> ring
        rw [hdist,Real.dist_eq,hf1,sub_zero]
        exact (habs v hv).2
  · intro u hu
    by_cases hu' : u ∈ Ioo (0:ℝ) 1
    · exact hupper u hu'
    · rcases endpoint hu hu' with rfl|rfl
      · simp [hf0,circularCapHeight,Real.sqrt_sq hd.le]
      · simp [hf1,circularCapHeight,Real.sqrt_sq hd.le]
end
end Mo510489
end

-- === MOD: Mo510489.BishopPositiveCrescentChart ===
section
namespace Mo510489
open Set Metric Complex
open scoped NNReal
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000 in
theorem support_graph_to_crescent₉ {P W : Set Plane} {x s : Plane} {a b c d : ℝ}
    {K : ℝ≥0} {f : ℝ → ℝ}
    (hr : 0 < clearance P x) (hs : s ∈ sphere x (clearance P x)) (hsW : s ∉ W)
    (hab : a < b) (hc : 0 < c) (hcd : c < d)
    (hf : LipschitzOnWith K f interval) (hf0 : f 0=0) (hf1 : f 1=0)
    (hcap : ∀ u ∈ interval, f u ≤ circularCapHeight d u)
    (hgraph : ∀ u v : ℝ, (⟨a+(b-a)*u,(b-a)*v⟩:ℂ) ∈ signedSupportChart x s '' W ↔
      u ∈ Ioo (0:ℝ) 1 ∧ f u < v ∧ v < circularCapHeight c u) :
    HasCircularCrescentChart c d K W := by
  let D := b-a
  have hD : 0 < D := sub_pos.mpr hab
  have hDc : (D:ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  let S := e₉.symm s
  let X := e₉.symm x
  let A := S*(D:ℂ)
  let B := S*((a:ℂ)+I)-2*I*(S-X)
  let C := (D:ℂ)
  let L := (a:ℂ)+I
  let M := fractionalLinearPlane A B C L
  let J := signedSupportChart x s
  let N (z : ℂ) := (a:ℂ)+(D:ℂ)*z
  have hdet : A*L-B*C ≠ 0 := by
    have he : A*L-B*C = 2*I*(S-X)*(D:ℂ) := by dsimp [A,B,C,L]; ring
    rw [he]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero)
      (sub_ne_zero.mpr (chart_pole_ne_center₂ hr hs))) hDc
  have hN (u v : ℝ) : N ⟨u,v⟩ = (⟨a+D*u,D*v⟩:ℂ) := by
    apply Complex.ext <;> simp [N,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  have hM (z : ℂ) (hz : N z ≠ -I) : M (e₉ z) = e₉ (bishopMobiusInverse X S (N z)) := by
    dsimp only [M,fractionalLinearPlane]
    rw [e₉.symm_apply_apply]
    apply congrArg e₉
    have hden : C*z+L = N z+I := by dsimp [C,L,N]; ring
    rw [hden]
    have hn : N z+I ≠ 0 := fun h => hz (eq_neg_of_add_eq_zero_left h)
    apply (div_eq_iff hn).mpr
    unfold bishopMobiusInverse
    rw [sub_mul,div_mul_cancel₀ _ hn]
    dsimp [A,B,N]; ring
  have hM_eq (u v : ℝ) {w : Plane} (hw : w ∈ W) (he : J w = (⟨a+D*u,D*v⟩:ℂ)) :
      M (e₉ (⟨u,v⟩:ℂ)) = w := by
    have hwne : w ≠ s := fun h => hsW (h ▸ hw)
    have hn : N ⟨u,v⟩ ≠ -I := by rw [hN,← he]; exact signedSupportChart_ne_inversePole₈ hr hs hwne
    rw [hM _ hn,hN,← he]
    exact chart_inverse₂ hr hs hwne
  have hwidth (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : 0 < circularCapHeight c u-f u := by
    have h := circularCapHeight_sub_lower hc hcd ⟨hu.1.le,hu.2.le⟩
    have hpos : 0 < (d-c)/(2*(2*d+1)^2) := div_pos (sub_pos.mpr hcd) (by positivity [hc.trans hcd])
    have htent : 0 < tentWidth u := lt_min hu.1 (sub_pos.mpr hu.2)
    have hlt := (mul_pos hpos htent).trans_le h
    have hle := hcap u ⟨hu.1.le,hu.2.le⟩
    linarith
  refine ⟨f,A,B,C,L,hf,hf0,hf1,hcap,hdet,?_⟩
  change M '' graphBand (Ioo 0 1) f (circularCapHeight c-f) = W
  ext w
  constructor
  · rintro ⟨z,⟨u,hu,r,hrr,rfl⟩,rfl⟩
    let v := f u+r*(circularCapHeight c u-f u)
    have hpos := hwidth u hu
    have hv₁ : f u < v := by dsimp [v]; nlinarith only [mul_pos hrr.1 hpos]
    have hv₂ : v < circularCapHeight c u := by dsimp [v]; nlinarith only [mul_pos (sub_pos.mpr hrr.2) hpos]
    obtain ⟨p,hp,he⟩ := (hgraph u v).mpr ⟨hu,hv₁,hv₂⟩
    have h := hM_eq u v hp he
    change M (e₉ (⟨u,v⟩:ℂ)) ∈ W
    rwa [h]
  · intro hw
    let z := J w
    let u := (z.re-a)/D
    let v := z.im/D
    have he : J w = (⟨a+D*u,D*v⟩:ℂ) := by
      change z = _
      apply Complex.ext <;> dsimp [u,v] <;> field_simp [hD.ne'] <;> ring
    have hmem : (⟨a+D*u,D*v⟩:ℂ) ∈ J '' W := ⟨w,hw,he⟩
    have hh := (hgraph u v).mp hmem
    have hpos := hwidth u hh.1
    let r := (v-f u)/(circularCapHeight c u-f u)
    have hrr : r ∈ Ioo (0:ℝ) 1 := ⟨div_pos (sub_pos.mpr hh.2.1) hpos,
      (div_lt_iff₀ hpos).mpr (by linarith [hh.2.2])⟩
    have hv : f u+r*(circularCapHeight c u-f u)=v := by dsimp [r]; field_simp [hpos.ne'] <;> ring
    refine ⟨graphFiber f (circularCapHeight c-f) u r,⟨u,hh.1,r,hrr,rfl⟩,?_⟩
    change M (e₉ (⟨u,f u+r*(circularCapHeight c u-f u)⟩:ℂ)) = w
    rw [hv]; exact hM_eq u v hw he
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.positive_shell_has_crescent₉
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) (hsmall : 2*α < Real.pi/2)
    {η : ℝ} (hη : 0 < η) (hηlo : η ≤ Real.arcsin lo) (hηα : η < α)
    {x : T.StopNode} (hx : x ∈ activeStopCenters P T.child T.root.val)
    (K : ℝ≥0) (hK₁ : 1 ≤ K) (hK₂ : 1/Real.cos (2*α) ≤ (K:ℝ))
    (hK₃ : (2*capAngleParameter₅ α)⁻¹ ≤ (K:ℝ)) :
    HasCircularCrescentChart (capAngleParameter₅ α) (capAngleParameter₅ (α-η)) K (T.shell₅ hα hαπ hx) := by
  let A := T.activeSignedNode₃ hα hαπ hx
  obtain ⟨f,hf,hf0,hf1,hcap,hgraph⟩ := T.actual_shell_normalized_graph₉ hlo hhi hα hαπ hgap hsmall hη hηlo hηα hx K hK₁ hK₂ hK₃
  have hpole : A.chart.pole ∉ T.shell₅ hα hαπ hx := fun h => disjoint_left.mp
    (A.chart.toOpenCutSide hα hαπ).separated h.1 (A.chart.pole_mem_other₈ hα hαπ)
  exact support_graph_to_crescent₉ (clearance_pos hp.1 hproper x.property.1.1) A.chart.pole_mem.1 hpole
    A.chart.ab (capAngleParameter_pos₅ hα hαπ) (capAngleParameter_lt₅ (by linarith) (by linarith) hαπ)
    hf hf0 hf1 hcap hgraph
set_option maxHeartbeats 2000000 in
theorem exists_bounded_crescent_disk_model₉ {c d : ℝ} (hc : 0 < c) (hcd : c < d) (K : ℝ≥0) :
    ∃ D : ℝ≥0, 0 < D ∧ ∀ W : Set Plane, Bornology.IsBounded W → HasCircularCrescentChart c d K W →
      ∃ (H : Plane ≃ₜ Plane) (l k : ℝ≥0), 0 < l ∧ 0 < k ∧ LipschitzWith l H ∧
        LipschitzWith k H.symm ∧ l*k ≤ D ∧ H '' ball 0 1 = W := by
  obtain ⟨D,hD,hmodel⟩ := exists_disk_models_of_mobius_circular_top hc hcd K
  refine ⟨D,hD,fun W hb hchart => ?_⟩
  obtain ⟨f,a,b,c',d',hf,hf0,hf1,hcap,hdet,he⟩ := hchart
  obtain ⟨H,l,k,hl,hk,hH,hK,hD',him⟩ := hmodel f hf hf0 hf1 hcap a b c' d' hdet (he.symm ▸ hb)
  exact ⟨H,l,k,hl,hk,hH,hK,hD',him.trans he⟩
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.positive_shell_component₉
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) (hsmall : 2*α < Real.pi/2)
    {η : ℝ} (hη : 0 < η) (hηlo : η ≤ Real.arcsin lo) (hηα : η < α)
    {x : T.StopNode} (hx : x ∈ activeStopCenters P T.child T.root.val)
    (K : ℝ≥0) (hK₁ : 1 ≤ K) (hK₂ : 1/Real.cos (2*α) ≤ (K:ℝ))
    (hK₃ : (2*capAngleParameter₅ α)⁻¹ ≤ (K:ℝ))
    (Rroot : Set Curve) (hroot : Disjoint (T.actualSide₃ hα hαπ x) (cutUnion Rroot))
    {w : Plane} (hw : w ∈ T.shell₅ hα hαπ hx) :
    connectedComponentIn (remainder P (Rroot ∪ T.positiveCuts)) w = T.shell₅ hα hαπ hx ∧
      HasCircularCrescentChart (capAngleParameter₅ α) (capAngleParameter₅ (α-η)) K
        (connectedComponentIn (remainder P (Rroot ∪ T.positiveCuts)) w) := by
  let Q := T.shell₅ hα hαπ hx
  have hchart := T.positive_shell_has_crescent₉ hlo hhi hα hαπ hgap hsmall hη hηlo hηα hx K hK₁ hK₂ hK₃
  have hc := capAngleParameter_pos₅ hα hαπ
  have hcd := capAngleParameter_lt₅ (show 0 < α-η by linarith) (show α-η < α by linarith) hαπ
  obtain ⟨D,hD,hmodel⟩ := exists_bounded_crescent_disk_model₉ hc hcd K
  have hsub : Q ⊆ P := fun _ hz => (T.shell_subset_remainder₆ hlo hhi hα hαπ hgap hx Rroot hroot hz).1
  obtain ⟨H,l,k,_,_,_,_,_,himage⟩ := hmodel Q (hp.2.1.subset hsub) hchart
  have hconn : IsPreconnected Q := by
    rw [← himage]
    exact (convex_ball (0:Plane) 1).isPreconnected.image _ H.continuous.continuousOn
  have he := T.component_eq_shell_component₆ hlo hhi hα hαπ hgap hx Rroot hroot hw
  have heQ : connectedComponentIn Q w = Q := subset_antisymm (connectedComponentIn_subset _ _)
    (hconn.subset_connectedComponentIn hw subset_rfl)
  have he' : connectedComponentIn (remainder P (Rroot ∪ T.positiveCuts)) w = Q := he.trans heQ
  exact ⟨he',he'.symm ▸ hchart⟩
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.positive_remainder_crescent₉
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) (hsmall : 2*α < Real.pi/2)
    {η : ℝ} (hη : 0 < η) (hηlo : η ≤ Real.arcsin lo) (hηα : η < α)
    (K : ℝ≥0) (hK₁ : 1 ≤ K) (hK₂ : 1/Real.cos (2*α) ≤ (K:ℝ))
    (hK₃ : (2*capAngleParameter₅ α)⁻¹ ≤ (K:ℝ))
    {A B : Plane} (hAB : A ≠ B) (hpair : medialContacts P T.root.val = {A,B}) {D : ℝ≥0} {t : ℝ}
    (H : IsRootLensComponentFor P (Real.tan α/2) T.root.val A B D
      (fractionalLinearPlane (e₉.symm A*t-2*I*(e₉.symm A-e₉.symm T.root.val)) (e₉.symm A*I) t I)) :
    let c := Real.tan α/2
    let M := fractionalLinearPlane (e₉.symm A*t-2*I*(e₉.symm A-e₉.symm T.root.val)) (e₉.symm A*I) t I
    let Rroot := rootLensCuts M c
    let R := remainder P (Rroot ∪ T.positiveCuts)
    ∀ p ∈ R,
      (∃ x ∈ activeStopCenters P T.child T.root.val, p ∈ T.actualSide₃ hα hαπ x) →
      HasCircularCrescentChart (capAngleParameter₅ α) (capAngleParameter₅ (α-η)) K
        (connectedComponentIn R p) := by
  intro c M Rroot R p hpR hpos
  obtain ⟨x,hx,hpx⟩ := T.positive_remainder_covered₆ hlo hhi hα hαπ hgap hAB hpair H p hpR hpos
  have hguard := T.root_guard_all_active₆ hlo hhi hα hαπ hgap hAB hpair H x hx
  have hroot : Disjoint (T.actualSide₃ hα hαπ x) (cutUnion Rroot) :=
    hguard.symm.mono_right (fun _ hw => Or.inr hw)
  exact (T.positive_shell_component₉ hlo hhi hα hαπ hgap hsmall hη hηlo hηα hx K hK₁ hK₂ hK₃ Rroot hroot hpx).2
end
end Mo510489
end

-- === MOD: Mo510489.BishopRootBranchChart ===
section
namespace Mo510489
open Set Metric Complex
open scoped NNReal
open OMA.S_mo_510489
noncomputable section
private noncomputable abbrev e₄ := Complex.orthonormalBasisOneI.repr
set_option maxHeartbeats 2000000 in
private theorem root_ratio_reverse₁₀ (A B w : ℂ) :
    ((w-B)/(A-w)) = ((w-A)/(B-w))⁻¹ := by
  rw [inv_div]
  rw [show w-B = -(B-w) by ring, show A-w = -(w-A) by ring, neg_div_neg_eq]
set_option maxHeartbeats 2000000 in
private theorem root_ratio_coords_inv₁₀ (ρ : ℂ) :
    (ρ⁻¹).re = ρ.re / normSq ρ ∧ (ρ⁻¹).im = -ρ.im / normSq ρ := by
  constructor
  · rw [← one_div,Complex.div_re]; simp
  · rw [← one_div,Complex.div_im]; simp [neg_div] <;> ring
set_option maxHeartbeats 2000000 in
private theorem root_sorted_ray₁₀ {a b α : ℝ} (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi/2)
    {w ρ : ℂ} (hw : 0 < w.im) (hr : 0 < ρ.re)
    (hline : Real.cos α * |ρ.im| = Real.sin α * ρ.re)
    (he : (w-(a:ℂ))/((b:ℂ)-w) = ρ ∨ (w-(a:ℂ))/((b:ℂ)-w) = ρ⁻¹) :
    w ∈ halfPlaneBentArc a b α '' Ioo (0:ℝ) 1 := by
  let η := (w-(a:ℂ))/((b:ℂ)-w)
  have hn : (b:ℂ)-w ≠ 0 := by
    intro h
    have hh := congrArg Complex.im (sub_eq_zero.mp h)
    simp at hh
    linarith
  have hi : 0 < η.im := by
    dsimp only [η]
    rw [branchRatio_im]
    exact div_pos (mul_pos (sub_pos.mpr hab) hw) (Complex.normSq_pos.mpr hn)
  have hη : Real.cos α * |η.im| = Real.sin α * η.re := by
    change η = ρ ∨ η = ρ⁻¹ at he
    rcases he with h|h
    · rwa [h]
    · rw [h,(root_ratio_coords_inv₁₀ ρ).1,(root_ratio_coords_inv₁₀ ρ).2,abs_div,abs_neg,
        abs_of_nonneg (Complex.normSq_nonneg ρ),← mul_div_assoc,← mul_div_assoc,hline]
  rw [abs_of_pos hi] at hη
  exact (mem_halfPlaneBentArc_image_iff hab hα hαπ).mpr ⟨hw,hη⟩
set_option maxHeartbeats 2000000 in
theorem rootLens_edge_at_given_pole₁₀ {P : Set Plane} {x A B : Plane} {α t a b : ℝ} {D : ℝ≥0}
    (hα : 0 < α) (hαπ : α < Real.pi/2) (hR : 0 < clearance P x)
    (hA : A ∈ medialContacts P x) (hB : B ∈ medialContacts P x)
    (H : IsRootLensComponentFor P (Real.tan α/2) x A B D
      (fractionalLinearPlane (e₄.symm A*t-2*I*(e₄.symm A-e₄.symm x)) (e₄.symm A*I) t I))
    (q : ℂ) (hqnorm : ‖q-e₄.symm x‖ = clearance P x)
    (hAq : e₄.symm A ≠ q) (hBq : e₄.symm B ≠ q) (hab : a < b)
    (horder0 : (bishopMobius (e₄.symm x) q (e₄.symm A) = (a:ℂ) ∧
      bishopMobius (e₄.symm x) q (e₄.symm B) = (b:ℂ)) ∨
      (bishopMobius (e₄.symm x) q (e₄.symm A) = (b:ℂ) ∧
      bishopMobius (e₄.symm x) q (e₄.symm B) = (a:ℂ))) :
    let M := fractionalLinearPlane (e₄.symm A*t-2*I*(e₄.symm A-e₄.symm x)) (e₄.symm A*I) t I
    ∃ u : Bool, cutInterior (M ∘ rootLensArc (Real.tan α/2) u) =
      cutInterior (planeBentCrosscut (e₄.symm x) q a b α) := by
  intro M
  let X := e₄.symm x
  let A' := e₄.symm A
  let B' := e₄.symm B
  let c := Real.tan α/2
  let r := (bishopMobius X A' q).re
  let u : Bool := if r < t then true else false
  let k : ℝ := if u then -1 else 1
  let J := bishopMobius X q
  let γ := M ∘ rootLensArc c u
  let g : ℝ → ℂ := fun s => e₄.symm (γ s)
  let f := J ∘ g
  have hc : 0 < c := div_pos (Real.tan_pos_of_pos_of_lt_pi_div_two hα hαπ) (by norm_num)
  have hAn : ‖A'-X‖ = clearance P x := by
    rw [← dist_eq_norm,e₄.symm.isometry.dist_eq]; exact mem_sphere.mp hA.2
  have hBn : ‖B'-X‖ = clearance P x := by
    rw [← dist_eq_norm,e₄.symm.isometry.dist_eq]; exact mem_sphere.mp hB.2
  have hAX : A' ≠ X := by
    intro h; rw [h,sub_self,norm_zero] at hAn; linarith
  have hqn : ‖q-X‖ = clearance P x := hqnorm
  have hqX : q ≠ X := by intro h; rw [h,sub_self,norm_zero] at hqn; linarith
  have hJq : bishopMobius X A' q = (r:ℂ) := by
    refine Complex.ext ?_ ?_
    · simp only [r, Complex.ofReal_re]
    · rw [Complex.ofReal_im]
      exact (bishopMobius_im_eq_zero_iff hAq.symm).mpr (hqn.trans hAn.symm)
  have hqi : q = bishopMobiusInverse X A' (r:ℂ) := by
    rw [← hJq,bishopMobiusInverse_bishopMobius hAX hAq.symm]
  have hM (p : Plane) : e₄.symm (M p) = rootExplicitComplex X A' t (e₄.symm p) := by
    simp only [M,fractionalLinearPlane,e₄.symm_apply_apply,rootExplicitComplex,X,A']
  have h0 : γ 0 = A := (H.1 u).2.1
  have h1 : γ 1 = B := (H.1 u).2.2
  have hEnd : rootExplicitComplex X A' t 1 = B' := by
    have he := hM (e₄ 1)
    have he' : M (e₄ 1) = B := by simpa only [γ,Function.comp_apply,(rootLensArc_start_end hc u).2] using h1
    rw [he',e₄.symm_apply_apply] at he
    exact he.symm
  have hBi : B' = bishopMobiusInverse X A' (t:ℂ) := hEnd.symm.trans (rootExplicit_one X A' t)
  have hrt : r ≠ t := by
    intro he
    apply hBq
    calc B' = bishopMobiusInverse X A' (t:ℂ) := hBi
      _ = bishopMobiusInverse X A' (r:ℂ) := by rw [he]
      _ = q := hqi.symm
  have hsign : r-t = |r-t| * k := by
    by_cases h : r < t
    · have hu : u = true := if_pos h
      rw [show k = -1 by simp [k,hu],abs_of_neg (sub_neg.mpr h)]
      ring
    · have h' : t < r := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hrt)
      have hu : u = false := if_neg h
      rw [show k = 1 by simp [k,hu],abs_of_pos (sub_pos.mpr h'),mul_one]
  have hscale : 0 < |r-t| := abs_pos.mpr (sub_ne_zero.mpr hrt)
  have horder : (J A' = (a:ℂ) ∧ J B' = (b:ℂ)) ∨ (J A' = (b:ℂ) ∧ J B' = (a:ℂ)) := horder0
  have hg0 : g 0 = A' := congrArg e₄.symm h0
  have hg1 : g 1 = B' := congrArg e₄.symm h1
  have hgin (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : ‖g s-X‖ < clearance P x := by
    have hz := rootLensArc_interior_mem hc u hs
    have hz' : e₄.symm (rootLensArc c u s) ∈ ball (1/2:ℂ) (1/2) := by
      rw [mem_ball,← e₄.isometry.dist_eq,e₄.apply_symm_apply]
      exact hz
    have he := rootExplicit_mem_ball hAX t hz'
    change ‖e₄.symm (M (rootLensArc c u s))-X‖ < _
    rw [hM,← hAn]
    exact (by simpa only [mem_ball,dist_eq_norm] using he)
  have hgreg (s : ℝ) (hs : s ∈ interval) : g s ≠ q := by
    rcases eq_or_lt_of_le hs.1 with h|h
    · rw [← h,hg0]; exact hAq
    rcases lt_or_eq_of_le hs.2 with h'|h'
    · intro he; have hi := hgin s ⟨h,h'⟩; rw [he,hqn] at hi; exact (lt_irrefl _ hi)
    · rw [h',hg1]; exact hBq
  have hfcont : ContinuousOn f interval := by
    have hgcont : ContinuousOn g interval := e₄.symm.continuous.comp_continuousOn (H.1 u).1.1
    have hjcont : ContinuousOn J ({q}ᶜ : Set ℂ) := by
      change ContinuousOn (fun v : ℂ => -I * (((v-X)+(q-X))/(v-q))) ({q}ᶜ : Set ℂ)
      apply continuousOn_const.mul
      apply ContinuousOn.div
      · fun_prop
      · fun_prop
      · intro v hv; exact sub_ne_zero.mpr (by simpa using hv)
    exact hjcont.comp hgcont (fun s hs => by simpa using hgreg s hs)
  have hfend : (f 0 = (a:ℂ) ∧ f 1 = (b:ℂ)) ∨ (f 0 = (b:ℂ) ∧ f 1 = (a:ℂ)) := by
    simpa only [f,Function.comp_apply,hg0,hg1] using horder
  have hfsub : f '' Ioo (0:ℝ) 1 ⊆ halfPlaneBentArc a b α '' Ioo 0 1 := by
    rintro _ ⟨s,hs,rfl⟩
    let z := e₄.symm (rootLensArc c u s)
    have hz : z ∈ ball (1/2:ℂ) (1/2) := by
      rw [mem_ball,← e₄.isometry.dist_eq,e₄.apply_symm_apply]
      exact rootLensArc_interior_mem hc u hs
    have hz1 : z ≠ 1 := by
      intro he
      have hh := congrArg Complex.re he
      have hzre : z.re = s := by simp [z, rootLensArc, Complex.orthonormalBasisOneI]
      rw [hzre] at hh
      exact hs.2.ne (by simpa using hh)
    have hg : g s = rootExplicitComplex X A' t z := hM _
    have hgs := hgreg s (mem_Icc_of_Ioo hs)
    have hBg : B' ≠ g s := by intro he; have hi := hgin s hs; rw [← he,hBn] at hi; exact (lt_irrefl _ hi)
    have him : 0 < (f s).im := (bishopMobius_im_pos_iff hgs).mpr (by rw [hqn]; exact hgin s hs)
    have hratio := rootExplicit_ratio hAX hqX hAq hBq hBi hqi
      (rootExplicit_den_ne t (ball_subset_closedBall hz)) hz1 (by rwa [← hg]) (by rwa [← hg])
    change (J (rootExplicitComplex X A' t z)-J A')/(J B'-J (rootExplicitComplex X A' t z)) = _ at hratio
    rw [← hg] at hratio
    let ρ₀ := I*(k:ℂ)*(z/(1-z))
    let ρ := I*((r-t:ℝ):ℂ)*(z/(1-z))
    have hρ₀ := rootReference_rotated_ray₄ hα hαπ u hs
    change 0 < ρ₀.re ∧ Real.cos α * |ρ₀.im| = Real.sin α * ρ₀.re at hρ₀
    have hsc : ρ = ((|r-t|:ℝ):ℂ)*ρ₀ := by
      have hcast : ((r-t:ℝ):ℂ) = ((|r-t|:ℝ):ℂ)*(k:ℂ) := by
        exact_mod_cast hsign
      dsimp only [ρ,ρ₀]
      rw [hcast]
      ring
    have hre : ρ.re = |r-t| *ρ₀.re := by rw [hsc]; simp [Complex.mul_re]
    have him' : ρ.im = |r-t| *ρ₀.im := by rw [hsc]; simp [Complex.mul_im]
    have hρ : 0 < ρ.re ∧ Real.cos α * |ρ.im| = Real.sin α*ρ.re := by
      refine ⟨by rw [hre]; exact mul_pos hscale hρ₀.1,?_⟩
      rw [hre,him',abs_mul,abs_of_pos hscale]
      calc
        _ = |r-t| *(Real.cos α*|ρ₀.im|) := by ring
        _ = |r-t| *(Real.sin α*ρ₀.re) := by rw [hρ₀.2]
        _ = _ := by ring
    apply root_sorted_ray₁₀ hab hα hαπ him hρ.1 hρ.2
    change (J (g s)-(a:ℂ))/((b:ℂ)-J (g s)) = ρ ∨ _
    rcases horder with h|h
    · exact Or.inl (by rwa [h.1,h.2] at hratio)
    · apply Or.inr
      have he : (J (g s)-(b:ℂ))/((a:ℂ)-J (g s)) = ρ := by
        simpa only [h.1,h.2,ρ] using hratio
      rw [← he]
      exact root_ratio_reverse₁₀ (b:ℂ) (a:ℂ) (J (g s))
  have hfe := root_cap_image_eq₄ hab hα hαπ hfcont hfend hfsub
  have himage : cutInterior γ = cutInterior (planeBentCrosscut X q a b α) := by
    apply Subset.antisymm
    · rintro _ ⟨s,hs,rfl⟩
      have hfmem : f s ∈ halfPlaneBentArc a b α '' Ioo (0:ℝ) 1 := by
        rw [← hfe]; exact ⟨s,hs,rfl⟩
      obtain ⟨v,hv,he⟩ := hfmem
      refine ⟨v,hv,?_⟩
      change e₄ (bishopMobiusInverse X q (halfPlaneBentArc a b α v)) = γ s
      rw [he]
      change e₄ (bishopMobiusInverse X q (bishopMobius X q (g s))) = γ s
      rw [bishopMobiusInverse_bishopMobius hqX (hgreg s (mem_Icc_of_Ioo hs))]
      exact e₄.apply_symm_apply _
    · rintro _ ⟨v,hv,rfl⟩
      have hv' : halfPlaneBentArc a b α v ∈ f '' Ioo (0:ℝ) 1 := by rw [hfe]; exact ⟨v,hv,rfl⟩
      obtain ⟨s,hs,he⟩ := hv'
      refine ⟨s,hs,?_⟩
      change γ s = e₄ (bishopMobiusInverse X q (halfPlaneBentArc a b α v))
      rw [← he]
      change γ s = e₄ (bishopMobiusInverse X q (bishopMobius X q (g s)))
      rw [bishopMobiusInverse_bishopMobius hqX (hgreg s (mem_Icc_of_Ioo hs))]
      exact (e₄.apply_symm_apply _).symm
  exact ⟨u,himage⟩
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.exists_root_branch_chart₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hα : 0 < α) (hαπ : α < Real.pi/2)
    {A B : Plane} (hAB : A ≠ B) (hpair : medialContacts P T.root.val = {A,B})
    {D : ℝ≥0} {t : ℝ}
    (H : IsRootLensComponentFor P (Real.tan α/2) T.root.val A B D
      (fractionalLinearPlane (e₄.symm A*t-2*I*(e₄.symm A-e₄.symm T.root.val)) (e₄.symm A*I) t I))
    (z : ↥(medialAxis P \ {T.root.val})) :
    let M := fractionalLinearPlane (e₄.symm A*t-2*I*(e₄.symm A-e₄.symm T.root.val)) (e₄.symm A*I) t I
    ∃ u : Bool, ∃ L : SignedGapChart₂ hp hproper T.root.property z.property α
      (M ∘ rootLensArc (Real.tan α/2) u), L.pole = T.pole T.root (medialBranchOf z) := by
  intro M
  let X := T.root
  let s := T.pole X (medialBranchOf z)
  have hs := T.pole_spec X (medialBranchOf z)
  have hsN := hs.notMem_closed_nearArc hp X.property hproper z
  obtain ⟨m,hm,δ,hδ,hN,hL,hU,_,_⟩ := exists_medialNearArc_rotation hp X.property z.property hproper
  obtain ⟨hab,hgap,hcontacts⟩ := rotatedGap_exact_images₃ hp hproper X.property z.property hs.1 hsN
    ⟨A,B,hpair⟩ hm hδ hN hL hU
  let f := supportCircleRotation (e₄.symm X.val) m
  let a := (bishopMobius (e₄.symm X.val) (e₄.symm s) (f (-δ))).re
  let b := (bishopMobius (e₄.symm X.val) (e₄.symm s) (f δ)).re
  have hA : A ∈ medialContacts P X.val := by rw [hpair]; simp
  have hB : B ∈ medialContacts P X.val := by rw [hpair]; simp
  have hAs : A ≠ s := fun he => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) hA.1 (he.symm ▸ hs.1.2)
  have hBs : B ≠ s := fun he => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) hB.1 (he.symm ▸ hs.1.2)
  have hr := clearance_pos hp.1 hproper X.property.1
  have horder := root_contact_order₃ hr hs.1.1 hAs hBs hAB hpair hcontacts
  obtain ⟨u,hcut⟩ := rootLens_edge_at_given_pole₁₀ hα hαπ hr hA hB H (e₄.symm s)
    (chart_norm_radius₂ hs.1.1) (fun h => hAs (e₄.symm.injective h))
    (fun h => hBs (e₄.symm.injective h)) hab horder
  exact ⟨u,⟨s,hs.1,fun h => hsN (subset_closure h),a,b,hab,hgap,hcontacts,hcut⟩,rfl⟩
end
end Mo510489
end

-- === MOD: Mo510489.BishopRootChildForward ===
section
namespace Mo510489
open Set Metric Complex Filter
open scoped NNReal Topology
open OMA.S_mo_510489
noncomputable section
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.branch_child_chord_bound₁₀ (T : RegularMedialStoppingTree hp hproper lo hi α)
    (X : medialAxis P) (y : T.StopNode) (hxy : y.val ∈ T.child X.val)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2) (hgap : hi ≤ Real.sin α) (hsmall : 2*α < Real.pi/2)
    {τ : Curve} (hτ : τ ∈ T.cuts y) {p q : Plane} (hpτ : p ∈ cutInterior τ) (hqτ : q ∈ cutInterior τ) :
    let Y : ↥(medialAxis P \ {X.val}) := ⟨y.val,((T.child_spec X).2.1 y.val hxy).1.1⟩
    let J := signedSupportChart X.val (T.pole X (medialBranchOf Y))
    |(J p-J q).im| ≤ (1/Real.cos (2*α))*|(J p-J q).re| := by
  intro Y J
  obtain ⟨hout,_,⟨a,b,_,hpair⟩,_⟩ := (T.child_spec X).2.1 y.val hxy
  obtain ⟨z,hz⟩ := hp.exists_outward_at_two_contacts
    ⟨T.root.property,Ne.symm y.property.2⟩ y.property.1 hproper hpair
  have hθ₀ := hlo.trans (T.threshold_bounds X).1
  have hθ₁ := (T.threshold_bounds X).2.trans_le hgap
  have hε : Real.arcsin (T.threshold X) < α := by
    have hh := Real.arcsin_lt_arcsin (show -1 ≤ T.threshold X by linarith) hθ₁ (Real.sin_le_one _)
    rwa [Real.arcsin_sin (by linarith [Real.pi_pos]) hαπ.le] at hh
  have hlow := T.child_farArc_lower₆ hhi X Y hxy
  obtain ⟨δ,φ,hδ,hε',hh,_,_,_,hcap⟩ :=
    T.lower_child_cut_is_upward_cap hhi hαπ X Y hxy z hz hlow hε
  have hτ' : τ ∈ T.cuts ⟨Y.val,Y.property.1,hout.child_ne_root T.root.property⟩ := hτ
  obtain ⟨p',⟨s,hs,rfl⟩,hp'⟩ := hcap τ hτ' (mem_image_of_mem _ hpτ)
  obtain ⟨q',⟨t,ht,rfl⟩,hq'⟩ := hcap τ hτ' (mem_image_of_mem _ hqτ)
  have hpEq := hp'.symm
  have hqEq := hq'.symm
  change |(signedSupportChart X.val (T.pole X (medialBranchOf Y)) p-signedSupportChart X.val (T.pole X (medialBranchOf Y)) q).im| ≤
    (1/Real.cos (2*α))*|(signedSupportChart X.val (T.pole X (medialBranchOf Y)) p-signedSupportChart X.val (T.pole X (medialBranchOf Y)) q).re|
  unfold signedSupportChart
  rw [hpEq,hqEq]
  exact rotated_cap_chord_bound₈ (α := 2*α) hh (by linarith [abs_nonneg φ]) (by linarith) hsmall (mem_Icc_of_Ioo hs) (mem_Icc_of_Ioo ht)
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.branch_child_other_forward₁₀ (T : RegularMedialStoppingTree hp hproper lo hi α)
    (X : medialAxis P) {y : T.StopNode} (B : ActiveSignedNode₃ T y)
    (hxy : y.val ∈ T.child X.val)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) (hsmall : 2*α < Real.pi/2)
    (K : ℝ≥0) (hK : 1/Real.cos (2*α) ≤ (K:ℝ))
    {w : Plane} (hw : w ∈ cutInterior B.σ) (d : ℂ) (hd : SteepUp₇ K d) :
    let Y : ↥(medialAxis P \ {X.val}) := ⟨y.val,((T.child_spec X).2.1 y.val hxy).1.1⟩
    let s := T.pole X (medialBranchOf Y)
    let J := signedSupportChart X.val s
    ∃ δ > 0, ∀ t ∈ Ioo (0:ℝ) δ,
      J w+(t:ℂ)*d ∈ J '' ((B.chart.toOpenCutSide hα hαπ).other ∩ ball y.val (clearance P y.val)) := by
  intro Y s J
  have hout := ((T.child_spec X).2.1 y.val hxy).1
  have hs := T.pole_spec X (medialBranchOf Y)
  have hsafe := hs.2 Y (mem_connectedComponentIn Y.property)
  have hr := clearance_pos hp.1 hproper X.property.1
  have hy := clearance_pos hp.1 hproper y.property.1.1
  let C := bishopDiskCenter (e₉.symm X.val) (e₉.symm s) (e₉.symm y.val) (clearance P y.val)
  let R := bishopDiskRadius (e₉.symm X.val) (e₉.symm s) (e₉.symm y.val) (clearance P y.val)
  obtain ⟨hR,hb,hc,hf⟩ := signed_chart_child_disk₉ hr hs.1.1 hy hsafe
  have hwB := (B.chart.cut_zero hα hαπ).1 hw
  have hwJ : J w ∈ ball C R := hb ▸ mem_image_of_mem J hwB
  obtain ⟨v,hv,hvre,hvim,hvup⟩ := upper_circle_vertical_point₉ hR hwJ
  obtain ⟨p,hps,hpv⟩ := hf.symm ▸ hv
  have hlow := T.child_farArc_lower₆ hhi X Y hxy
  have hlow' : ∀ z ∈ rootMedialFarArc hp X.property hproper Y, (J z-C).im < 0 := by
    intro z hz
    have h := hlow z hz
    exact hlow z hz
  have hpfar : p ∉ rootMedialFarArc hp X.property hproper Y := by
    intro h
    have hh := hlow' p h
    rw [show J p = v from by simpa only [J] using hpv] at hh
    exact hh.not_gt hvup
  have hfree : p ∉ medialContacts P y.val := fun h => hpfar (contact_mem_rootMedialFarArc hp X.property hproper Y h)
  have hpP : p ∈ P := ((sphere_inter_eq_sdiff_medialContacts hp.1 hy).symm ▸
    (show p ∈ sphere y.val (clearance P y.val) \ medialContacts P y.val from ⟨hps,hfree⟩)).2
  have hdiff : B.z.val ∉ connectedComponentIn (medialAxis P \ {y.val}) X.val := by
    rw [← connectedComponentIn_eq (hout.parent_on_root_side hp T.root.property X.property)]
    exact B.outward.2
  have hnear : p ∉ medialNearArc hp y.property.1 B.z.property hproper := fun h =>
    hpfar (hp.closed_outgoing_gap_subset_farArc X.property hproper Y.property B.z.property hdiff (subset_closure h))
  have hpB : p ∈ (B.chart.toOpenCutSide hα hαπ).other := by
    have houtside : p ∈ P \ ball y.val (clearance P y.val) := ⟨hpP,fun h => (mem_ball.mp h).ne (mem_sphere.mp hps)⟩
    have hns : p ∉ connectedComponentIn (P \ medialSpokes P y.val) B.z.val := fun h =>
      hnear ((hp.mem_medialNearArc_iff_spokeComponent y.property.1 B.z.property hproper ⟨hps,hfree⟩).mpr h)
    exact Or.inr ⟨houtside,outside_disk_mem_slit₂ hp hproper houtside,hns⟩
  have hup : SteepUp₇ K (J p-J w) := by
    rw [show J p = v from by simpa only [J] using hpv]
    unfold SteepUp₇
    rw [Complex.sub_re,hvre,sub_self,abs_zero,mul_zero,Complex.sub_im]
    exact sub_pos.mpr hvim
  have hslope : ∀ z ∈ cutInterior B.σ, |(J z-J w).im| ≤ (K:ℝ)*|(J z-J w).re| := by
    intro z hz
    exact (T.branch_child_chord_bound₁₀ X y hxy hlo hhi hα hαπ hgap hsmall B.σmem hz hw).trans
      (mul_le_mul_of_nonneg_right hK (abs_nonneg _))
  let g (t : ℝ) := J w+(t:ℂ)*d
  have hg : Continuous g := by dsimp [g]; fun_prop
  have h0 : g 0 ∈ ball C R := by simpa [g] using hwJ
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp (isOpen_ball.preimage hg) 0 h0
  refine ⟨δ,hδ,fun t ht => ?_⟩
  have htB : g t ∈ ball C R := hball (by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht.1]; exact ht.2)
  have htup : SteepUp₇ K (g t-J w) := by
    have he : g t-J w = (t:ℂ)*d := by dsimp [g]; ring
    rw [he]
    unfold SteepUp₇ at hd ⊢
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
    rw [abs_mul,abs_of_pos ht.1]
    calc
      _ = t*((K:ℝ)*|d.re|) := by ring
      _ < t*d.im := mul_lt_mul_of_pos_left hd ht.1
  exact chart_child_upper_side₉ (B.chart.toOpenCutSide hα hαπ) hr hs.1.1 hsafe
    (ball_clearance_subset P y.val) hb hc hw hpB (sphere_subset_closedBall hps) hup hslope htB htup
end
end Mo510489
end

-- === MOD: Mo510489.BishopRootBranchShell ===
section
namespace Mo510489
open Set Metric Complex
open scoped NNReal
open OMA.S_mo_510489
noncomputable section
private noncomputable abbrev e₁₀ := Complex.orthonormalBasisOneI.repr
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
set_option maxHeartbeats 2000000 in
public def RegularMedialStoppingTree.RootBranchChild₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α) (z : ↥(medialAxis P \ {T.root.val})) :=
  {y : T.StopNode // y.val ∈ T.child T.root.val ∧
    y.val ∈ connectedComponentIn (medialAxis P \ {T.root.val}) z.val}
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.first_child_active₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α) {y : T.StopNode}
    (hy : y.val ∈ T.child T.root.val) : y ∈ activeStopCenters P T.child T.root.val :=
  ⟨0,by rwa [medialStopLevel_one₃]⟩
set_option maxHeartbeats 2000000 in
public def RegularMedialStoppingTree.rootBranchChildNode₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hα : 0 < α) (hαπ : α < Real.pi/2)
    {z : ↥(medialAxis P \ {T.root.val})} (y : T.RootBranchChild₁₀ z) : ActiveSignedNode₃ T y.val :=
  T.activeSignedNode₃ hα hαπ (T.first_child_active₁₀ y.property.1)
set_option maxHeartbeats 2000000 in
public def RegularMedialStoppingTree.rootBranchShell₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hα : 0 < α) (hαπ : α < Real.pi/2)
    {z : ↥(medialAxis P \ {T.root.val})} {σ : Curve}
    (L : SignedGapChart₂ hp hproper T.root.property z.property α σ) : Set Plane :=
  (L.toOpenCutSide hα hαπ).shell₅ (fun y : T.RootBranchChild₁₀ z =>
    (T.rootBranchChildNode₁₀ hα hαπ y).chart.toOpenCutSide hα hαπ)
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.rootBranch_child_pole₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    {z : ↥(medialAxis P \ {T.root.val})} {σ : Curve}
    (L : SignedGapChart₂ hp hproper T.root.property z.property α σ)
    (hL : L.pole = T.pole T.root (medialBranchOf z)) (y : T.RootBranchChild₁₀ z) :
    let Y : ↥(medialAxis P \ {T.root.val}) := ⟨y.val.val,((T.child_spec T.root).2.1 y.val.val y.property.1).1.1⟩
    L.pole = T.pole T.root (medialBranchOf Y) := by
  intro Y
  have he : medialBranchOf z = medialBranchOf Y := by
    apply Subtype.ext
    exact connectedComponentIn_eq y.property.2
  rw [hL,he]
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.rootBranch_uniform_guard₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) {η : ℝ} (hη : 0 < η) (hηlo : η ≤ Real.arcsin lo) (hηα : η < α)
    {z : ↥(medialAxis P \ {T.root.val})} {σ : Curve}
    (L : SignedGapChart₂ hp hproper T.root.property z.property α σ)
    (hL : L.pole = T.pole T.root (medialBranchOf z)) (y : T.RootBranchChild₁₀ z) :
    let G := topGuard₅ P T.root.val L.pole L.a L.b (α-η)
    Disjoint G (T.actualSide₃ hα hαπ y.val) ∧ ∀ τ ∈ T.cuts y.val, Disjoint G (cutInterior τ) := by
  intro G
  let X := T.root
  let Y : ↥(medialAxis P \ {X.val}) := ⟨y.val.val,((T.child_spec X).2.1 y.val.val y.property.1).1.1⟩
  let s := T.pole X (medialBranchOf Y)
  have hsEq : L.pole = s := T.rootBranch_child_pole₁₀ L hL y
  have hs := T.pole_spec X (medialBranchOf Y)
  obtain ⟨m,hm,δ,hδ,hN,hA,hB,_,_⟩ := exists_medialNearArc_rotation hp X.property Y.property hproper
  obtain ⟨A,B,_,hpair⟩ := T.root_pair
  obtain ⟨hab,_,hcontacts⟩ := rotatedGap_exact_images₃ hp hproper X.property Y.property hs.1
    (hs.notMem_closed_nearArc hp X.property hproper Y) ⟨A,B,hpair⟩ hm hδ hN hA hB
  have he := L.contact_image
  rw [hsEq] at he
  obtain ⟨ha,hb⟩ := ordered_real_pair_eq₃ L.ab hab (he.symm.trans hcontacts)
  dsimp only [G]
  rw [hsEq,ha,hb]
  exact T.branch_uniform_guard₅ hlo hhi hα hαπ hgap hη hηlo hηα X y.val y.property.1
    (T.first_child_active₁₀ y.property.1) m hm δ hδ hN hab
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.rootBranch_shell_regular₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hα : 0 < α) (hαπ : α < Real.pi/2)
    {z : ↥(medialAxis P \ {T.root.val})} {σ : Curve}
    (L : SignedGapChart₂ hp hproper T.root.property z.property α σ) :
    let Q := T.rootBranchShell₁₀ hα hαπ L
    IsOpen Q ∧ interior (closure Q) = Q := by
  intro Q
  let A := L.toOpenCutSide hα hαπ
  let B (y : T.RootBranchChild₁₀ z) := (T.rootBranchChildNode₁₀ hα hαπ y).chart.toOpenCutSide hα hαπ
  let : Finite ↥(T.child T.root.val) := ((T.child_spec T.root).1).to_subtype
  let : Finite (T.RootBranchChild₁₀ z) := Finite.of_injective
    (fun y : T.RootBranchChild₁₀ z => (⟨y.val.val,y.property.1⟩ : T.child T.root.val))
    (fun u v h => Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h)))
  have hopen : IsOpen Q := by
    change IsOpen (A.shell₅ B)
    rw [A.shell_eq_inter₅ B]
    exact A.outward_open.inter (isOpen_iInter_of_finite (fun i => (B i).other_open))
  exact ⟨hopen,A.shell_regular₈ B hp.regular_open₈ hopen (L.other_accumulates₈ hα hαπ)⟩
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.rootBranch_chart_regular_bounded₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hα : 0 < α) (hαπ : α < Real.pi/2)
    {z : ↥(medialAxis P \ {T.root.val})} {σ : Curve}
    (L : SignedGapChart₂ hp hproper T.root.property z.property α σ) :
    let Q := T.rootBranchShell₁₀ hα hαπ L
    let J := signedSupportChart T.root.val L.pole
    IsOpen (J '' Q) ∧ closure (J '' Q) = J '' closure Q ∧
      interior (closure (J '' Q)) = J '' Q ∧ Bornology.IsBounded (J '' Q) := by
  intro Q J
  let B := L.toOpenCutSide hα hαπ
  have hQB : Q ⊆ B.outward := sdiff_subset
  have hQP : Q ⊆ P := fun w h => (show w ∈ P \ cutInterior σ from B.partition ▸ Or.inl (hQB h)).1
  have hcompact : IsCompact (closure Q) := hp.2.1.isCompact_closure.of_isClosed_subset isClosed_closure (closure_mono hQP)
  have havoid : L.pole ∉ closure Q := fun h => disjoint_left.mp
    (disjoint_open_of_disjoint_closure_side B.other_open (B.separated.mono_left hQB)) h
    (L.pole_mem_other₈ hα hαπ)
  obtain ⟨ho,hreg⟩ := T.rootBranch_shell_regular₁₀ hα hαπ L
  exact signedSupportChart_regular_image₈ (clearance_pos hp.1 hproper T.root.property.1) L.pole_mem.1
    ho hreg hcompact havoid
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.rootBranch_guard_mem_shell₁₀ (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) {η : ℝ} (hη : 0 < η) (hηlo : η ≤ Real.arcsin lo) (hηα : η < α)
    {z : ↥(medialAxis P \ {T.root.val})} {σ : Curve}
    (L : SignedGapChart₂ hp hproper T.root.property z.property α σ)
    (hL : L.pole = T.pole T.root (medialBranchOf z)) :
    ∀ w ∈ topGuard₅ P T.root.val L.pole L.a L.b (α-η),
      0 < orientedTopBarrier L.a L.b α (signedSupportChart T.root.val L.pole w) →
      w ∈ T.rootBranchShell₁₀ hα hαπ L := by
  intro w hw hF
  change w ∈ (L.toOpenCutSide hα hαπ).outward \ ⋃ y : T.RootBranchChild₁₀ z,
    ((T.rootBranchChildNode₁₀ hα hαπ y).chart.toOpenCutSide hα hαπ).outward ∪
      cutInterior (T.rootBranchChildNode₁₀ hα hαπ y).σ
  refine ⟨?_,?_⟩
  · change w ∈ actualSignedOutward P T.root.val z.val L.pole L.a L.b α
    refine Or.inl ⟨⟨ball_clearance_subset P T.root.val hw.1,hw.1⟩,?_⟩
    change 0 < signedSupportPolynomial T.root.val L.pole L.a L.b α w
    rw [chart_ball_polynomial₂ L.pole_mem.1 hw.1]
    have hn : e₁₀.symm w-e₁₀.symm L.pole ≠ 0 := by
      intro h
      have h' := e₁₀.symm.injective (sub_eq_zero.mp h)
      exact (mem_ball.mp hw.1).ne (h'.symm ▸ mem_sphere.mp L.pole_mem.1)
    exact mul_pos (Complex.normSq_pos.mpr hn) hF
  · intro h
    obtain ⟨y,hy⟩ := mem_iUnion.mp h
    have hya := T.first_child_active₁₀ y.property.1
    let B := T.rootBranchChildNode₁₀ hα hαπ y
    have H := T.rootBranch_uniform_guard₁₀ hlo hhi hα hαπ hgap hη hηlo hηα L hL y
    change w ∈ (B.chart.toOpenCutSide hα hαπ).outward ∪ cutInterior B.σ at hy
    rcases hy with hy|hy
    · apply disjoint_left.mp H.1 hw
      rw [T.actualSide_active₃ hα hαπ hya]
      exact hy
    · exact disjoint_left.mp (H.2 B.σ B.σmem) hw hy
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.rootBranch_two_cap_band₁₀ (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) {η : ℝ} (hη : 0 < η) (hηlo : η ≤ Real.arcsin lo) (hηα : η < α)
    {z : ↥(medialAxis P \ {T.root.val})} {σ : Curve}
    (L : SignedGapChart₂ hp hproper T.root.property z.property α σ)
    (hL : L.pole = T.pole T.root (medialBranchOf z)) :
    let a := L.a
    let b := L.b
    ∀ u ∈ Ioo (0:ℝ) 1, ∀ v : ℝ,
      circularCapHeight (capAngleParameter₅ (α-η)) u < v →
      v < circularCapHeight (capAngleParameter₅ α) u →
      ∃ w ∈ T.rootBranchShell₁₀ hα hαπ L,
        signedSupportChart T.root.val L.pole w = ⟨a+(b-a)*u,(b-a)*v⟩ := by
  intro a b u hu v hv₁ hv₂
  have hc := capAngleParameter_pos₅ hα hαπ
  have hd := capAngleParameter_pos₅ (show 0 < α-η by linarith) (show α-η < Real.pi/2 by linarith)
  have hu' : u ∈ interval := ⟨hu.1.le,hu.2.le⟩
  have hv : 0 < v := (capHeight_nonneg₅ hd hu').trans_lt hv₁
  let z : ℂ := ⟨a+(b-a)*u,(b-a)*v⟩
  have hab : a < b := L.ab
  have hz : 0 < z.im := mul_pos (sub_pos.mpr hab) hv
  have hr := clearance_pos hp.1 hproper T.root.property.1
  have hq := chart_pole_ne_center₂ hr L.pole_mem.1
  have him := bishopMobius_image_ball hq
  have hzmem : z ∈ bishopMobius (e₁₀.symm T.root.val) (e₁₀.symm L.pole) ''
    ball (e₁₀.symm T.root.val) ‖e₁₀.symm L.pole-e₁₀.symm T.root.val‖ := by rw [him]; exact hz
  obtain ⟨w,hw,he⟩ := hzmem
  have hwb : e₁₀ w ∈ ball T.root.val (clearance P T.root.val) := by
    have h := mem_ball.mp hw
    rw [chart_norm_radius₂ L.pole_mem.1] at h
    apply mem_ball.mpr
    calc
      dist (e₁₀ w) T.root.val = dist (e₁₀ w) (e₁₀ (e₁₀.symm T.root.val)) := by rw [e₁₀.apply_symm_apply]
      _ = dist w (e₁₀.symm T.root.val) := e₁₀.isometry.dist_eq _ _
      _ < clearance P T.root.val := h
  have hJ : signedSupportChart T.root.val L.pole (e₁₀ w) = z := by
    unfold signedSupportChart
    rw [e₁₀.symm_apply_apply]
    exact he
  have hgap₁ := (capHeight_sign₅ hd hu' hv.le).2.mpr hv₁.le
  have hgap₂ := (capHeight_sign₅ hc hu' hv.le).1.mpr hv₂
  refine ⟨e₁₀ w,T.rootBranch_guard_mem_shell₁₀ hlo hhi hα hαπ hgap hη hηlo hηα L hL _ ⟨hwb,?_⟩ ?_,hJ⟩
  · rw [hJ]
    dsimp only [z]
    rw [normalized_barrier_eq₅]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (b-a)) hgap₁
  · rw [hJ]
    dsimp only [z]
    rw [normalized_barrier_eq₅]
    exact mul_pos (pow_pos (sub_pos.mpr hab) 2) hgap₂
end
end Mo510489
end

-- === MOD: Mo510489.BishopRootBranchIncident ===
section
namespace Mo510489
open Set Metric Complex Filter
open scoped NNReal Topology
open OMA.S_mo_510489
noncomputable section
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.rootBranch_edge_geometry₁₀ (T : RegularMedialStoppingTree hp hproper lo hi α)
    {z : ↥(medialAxis P \ {T.root.val})} {σ : Curve}
    (L : SignedGapChart₂ hp hproper T.root.property z.property α σ)
    (hL : L.pole = T.pole T.root (medialBranchOf z)) (y : T.RootBranchChild₁₀ z)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) :
    (L.pole ∉ closedBall y.val.val (clearance P y.val.val)) ∧
    (∀ τ ∈ T.cuts y.val, cutInterior τ ⊆ (L.toOpenCutSide hα hαπ).outward) := by
  let X := T.root
  have hstep := ((T.child_spec X).2.1 y.val.val y.property.1).1
  let Y : ↥(medialAxis P \ {T.root.val}) := ⟨y.val.val,hstep.1⟩
  obtain ⟨p,q,_,hpq⟩ := T.root_pair
  have hbranch : y.val.val ∈ connectedComponentIn (medialAxis P \ {T.root.val}) z.val := y.property.2
  let s := T.pole X (medialBranchOf Y)
  have hsEq : L.pole = s := T.rootBranch_child_pole₁₀ L hL y
  have hs := T.pole_spec X (medialBranchOf Y)
  have hsafe : L.pole ∉ closedBall y.val.val (clearance P y.val.val) := by
    rw [hsEq]
    exact hs.2 Y (mem_connectedComponentIn Y.property)
  obtain ⟨m,hm,δ,hδ,hN,hLeft,hU,_,_⟩ := exists_medialNearArc_rotation hp X.property Y.property hproper
  obtain ⟨hab,_,hcontacts⟩ := rotatedGap_exact_images₃ hp hproper X.property Y.property hs.1
    (hs.notMem_closed_nearArc hp X.property hproper Y) ⟨p,q,hpq⟩ hm hδ hN hLeft hU
  have he := L.contact_image
  rw [hsEq] at he
  obtain ⟨ha,hb⟩ := ordered_real_pair_eq₃ L.ab hab (he.symm.trans hcontacts)
  refine ⟨hsafe,?_⟩
  intro τ hτ
  have hτball := ((T.cuts_spec y.val).1.2.2.1 τ hτ).2.2.2.2
  have hsp : connectedComponentIn (P \ medialSpokes P T.root.val) y.val.val =
      connectedComponentIn (P \ medialSpokes P T.root.val) z.val := by
    have hsub : medialAxis P \ {T.root.val} ⊆ P \ medialSpokes P T.root.val := by
      intro w hw
      refine ⟨hw.1.1,fun h => hw.2 ?_⟩
      exact (medialAxis_ball_maximal hp.1 hproper hw.1
        (ball_clearance_subset_of_mem_medialSpokes hp.1 h) (ball_clearance_subset P T.root.val)).1.symm
    have hmem : y.val.val ∈ connectedComponentIn (P \ medialSpokes P T.root.val) z.val :=
      connectedComponentIn_mono z.val hsub hbranch
    first | exact connectedComponentIn_eq hmem | exact (connectedComponentIn_eq hmem).symm
  intro w hw
  by_cases hwB : w ∈ ball T.root.val (clearance P T.root.val)
  · have hvis := chart_ball_im₂ hs.1.1 hwB
    have hf := T.child_visible_below_top hlo hhi hα hαπ hgap X Y y.property.1 m hm δ hδ hN τ hτ w hw hvis
    have hf' : 0 < orientedTopBarrier L.a L.b α
        (signedSupportChart T.root.val L.pole w) := by
      rw [hsEq,ha,hb]
      exact hf
    change w ∈ actualSignedOutward P T.root.val z.val L.pole L.a L.b α
    refine Or.inl ⟨⟨ball_clearance_subset P T.root.val hwB,hwB⟩,?_⟩
    change 0 < signedSupportPolynomial T.root.val L.pole L.a L.b α w
    rw [chart_ball_polynomial₂ L.pole_mem.1 hwB]
    have hn : e₁₀.symm w-e₁₀.symm L.pole ≠ 0 := by
      intro h
      have h' := e₁₀.symm.injective (sub_eq_zero.mp h)
      exact (mem_ball.mp hwB).ne (h'.symm ▸ mem_sphere.mp L.pole_mem.1)
    exact mul_pos (Complex.normSq_pos.mpr hn) hf'
  · change w ∈ actualSignedOutward P T.root.val z.val L.pole L.a L.b α
    refine Or.inr ⟨⟨ball_clearance_subset P y.val.val (hτball hw),hwB⟩,?_⟩
    rw [← hsp]
    exact hp.outer_medialDisk_subset_spokeComponent X.property Y.property hproper ⟨hτball hw,hwB⟩
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.rootBranch_edge_nested₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    {z : ↥(medialAxis P \ {T.root.val})} {σ : Curve}
    (L : SignedGapChart₂ hp hproper T.root.property z.property α σ)
    (hL : L.pole = T.pole T.root (medialBranchOf z)) (hσ : IsCrosscut P σ)
    (y : T.RootBranchChild₁₀ z)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) :
    T.actualSide₃ hα hαπ y.val ⊆ (L.toOpenCutSide hα hαπ).outward := by
  let B := T.rootBranchChildNode₁₀ hα hαπ y
  obtain ⟨hsafe,hnext⟩ := T.rootBranch_edge_geometry₁₀ L hL y hlo hhi hα hαπ hgap
  have hstep := ((T.child_spec T.root).2.1 y.val.val y.property.1).1
  have hs := B.chart.parent_pole_other_of_steps (hx := T.root.property) T.root.property hstep B.outward
    L.pole_mem hsafe hα hαπ
  have hw : σ (1/2) ∈ cutInterior σ := mem_image_of_mem _ (by norm_num)
  obtain ⟨C,hC,hwC,hsC,hCP⟩ := L.pole_access hα hαπ hw
  have hτne : (cutInterior B.σ).Nonempty := ⟨B.σ (1/2),mem_image_of_mem _ (by norm_num)⟩
  have hCσ : (C ∩ cutInterior σ).Nonempty := ⟨σ (1/2),hwC,hw⟩
  rw [T.actualSide_active₃ hα hαπ (T.first_child_active₁₀ y.property.1)]
  exact signedLocal_nested_of_pole_access (L.toOpenCutSide hα hαπ)
    (B.chart.toOpenCutSide hα hαπ) hσ (hnext B.σ B.σmem) hs hC hCP hsC hCσ hτne
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.rootBranch_component_restricted₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hα : 0 < α) (hαπ : α < Real.pi/2)
    {z : ↥(medialAxis P \ {T.root.val})} {σ : Curve}
    (L : SignedGapChart₂ hp hproper T.root.property z.property α σ) {R : Set Plane} {p : Plane}
    (hR : R ⊆ P \ cutInterior σ)
    (hRi : ∀ y : T.RootBranchChild₁₀ z, R ⊆ P \ cutInterior (T.rootBranchChildNode₁₀ hα hαπ y).σ)
    (hpR : p ∈ R) (hpQ : p ∈ T.rootBranchShell₁₀ hα hαπ L) :
    connectedComponentIn R p = connectedComponentIn (R ∩ T.rootBranchShell₁₀ hα hαπ L) p := by
  exact (L.toOpenCutSide hα hαπ).component_eq_restricted_shell₅
    (fun y : T.RootBranchChild₁₀ z => (T.rootBranchChildNode₁₀ hα hαπ y).chart.toOpenCutSide hα hαπ)
    hR hRi hpR hpQ
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.rootBranch_shell_child_forward₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) (hsmall : 2*α < Real.pi/2)
    {z : ↥(medialAxis P \ {T.root.val})} {σ : Curve}
    (L : SignedGapChart₂ hp hproper T.root.property z.property α σ)
    (hL : L.pole = T.pole T.root (medialBranchOf z)) (y : T.RootBranchChild₁₀ z)
    (K : ℝ≥0) (hK : 1/Real.cos (2*α) ≤ (K:ℝ))
    {w : Plane} (hwcl : w ∈ closure (T.rootBranchShell₁₀ hα hαπ L)) (hw : w ∈ cutUnion (T.cuts y.val))
    (d : ℂ) (hd : SteepUp₇ K d) :
    let J := signedSupportChart T.root.val L.pole
    ∃ δ > 0, ∀ t ∈ Ioo (0:ℝ) δ, J w+(t:ℂ)*d ∈ J '' T.rootBranchShell₁₀ hα hαπ L := by
  intro J
  let I := T.RootBranchChild₁₀ z
  let j : I := y
  let B (i : I) := T.rootBranchChildNode₁₀ hα hαπ i
  let W := L.toOpenCutSide hα hαπ
  let V (i : I) := (B i).chart.toOpenCutSide hα hαπ
  let Q := W.shell₅ V
  have hwQ : w ∈ closure Q := hwcl
  have hcut : w ∈ cutInterior (B j).σ := by
    obtain ⟨τ,hτ,hwτ⟩ := mem_iUnion₂.mp hw
    obtain ⟨κ,_,huniq⟩ := T.unique_cut_at_active (T.first_child_active₁₀ y.property.1)
    rwa [(huniq τ hτ).trans (huniq (B j).σ (B j).σmem).symm] at hwτ
  have hwW : w ∈ W.outward := (T.rootBranch_edge_geometry₁₀ L hL y hlo hhi hα hαπ hgap).2 (B j).σ (B j).σmem hcut
  have hwP : w ∈ P := ball_clearance_subset P y.val.val (((B j).chart.cut_zero hα hαπ).1 hcut)
  have hV (i : I) (hi : i ≠ j) : w ∈ (V i).other := by
    have hsub : Q ⊆ (V i).other := by
      change W.shell₅ V ⊆ (V i).other
      rw [OpenCutSide₂.shell_eq_inter₅]; exact fun _ h => mem_iInter.mp h.2 i
    apply (V i).mem_other_of_closure₉ (closure_mono hsub hwQ) hwP
    have hn : i.val.val ≠ y.val.val := fun h => hi (Subtype.ext (Subtype.ext h))
    have hiL : i.val.val ∈ medialStopLevel T.child T.root.val 1 := by
      rw [medialStopLevel_one₃]; exact i.property.1
    have hyL : y.val.val ∈ medialStopLevel T.child T.root.val 1 := by
      rw [medialStopLevel_one₃]; exact y.property.1
    have hanti := (T.level_spec 1).2.2
    have hdis := disjoint_cuts_of_directed_medialStopFamilies hp T.root.property i.val.property y.val.property hproper
      hn (hanti i.val.val hiL y.val.val hyL hn) (hanti y.val.val hyL i.val.val hiL hn.symm)
      (T.cuts_spec i.val) (T.cuts_spec y.val) (B i).σ (B i).σmem (B j).σ (B j).σmem
    exact fun h => disjoint_left.mp hdis h hcut
  let I' := {i : I // i ≠ j}
  let U := W.outward ∩ ⋂ i : I', (V i.val).other
  have hinj : Function.Injective (fun i : I => i.val.val) := fun u v h => Subtype.ext (Subtype.ext h)
  let : Finite ↥(T.child T.root.val) := ((T.child_spec T.root).1).to_subtype
  let : Finite I := Finite.of_injective (fun i : I => (⟨i.val.val,i.property.1⟩ : T.child T.root.val))
    (fun u v h => hinj (by simpa using congrArg Subtype.val h))
  have hU : IsOpen U := W.outward_open.inter (isOpen_iInter_of_finite (fun i : I' => (V i.val).other_open))
  have hwU : w ∈ U := ⟨hwW,mem_iInter.mpr (fun i => hV i.val i.property)⟩
  have hsafe := (T.rootBranch_edge_geometry₁₀ L hL y hlo hhi hα hαπ hgap).1
  have hwne : w ≠ L.pole := fun h => hsafe (h ▸ ball_subset_closedBall (((B j).chart.cut_zero hα hαπ).1 hcut))
  have hstep := T.branch_child_other_forward₁₀ T.root (B j) y.property.1 hlo hhi hα hαπ hgap hsmall K hK hcut d hd
  have hstep' : ∃ δ > 0, ∀ t ∈ Ioo (0:ℝ) δ,
      signedSupportChart T.root.val L.pole w+(t:ℂ)*d ∈ signedSupportChart T.root.val L.pole ''
        ((V j).other ∩ ball y.val.val (clearance P y.val.val)) := by
    rw [T.rootBranch_child_pole₁₀ L hL y]
    exact hstep
  obtain ⟨δ,hδ,hδU⟩ := chart_forward_inter_open₉ (clearance_pos hp.1 hproper T.root.property.1) L.pole_mem.1
    hwne hU hwU (show L.pole ∉ (V j).other ∩ ball y.val.val (clearance P y.val.val) from
      fun h => hsafe (ball_subset_closedBall h.2)) hstep'
  refine ⟨δ,hδ,fun t ht => ?_⟩
  obtain ⟨v,hv,he⟩ := hδU t ht
  refine ⟨v,?_,he⟩
  change v ∈ W.shell₅ V
  rw [OpenCutSide₂.shell_eq_inter₅]
  refine ⟨hv.1.1,mem_iInter.mpr fun i => ?_⟩
  by_cases hi : i = j
  · rw [hi]; exact hv.2.1
  · exact mem_iInter.mp hv.1.2 ⟨i,hi⟩
end
end Mo510489
end

-- === MOD: Mo510489.BishopRootBranchBoundary ===
section
namespace Mo510489
open Set Metric Complex Filter
open scoped NNReal Topology
open OMA.S_mo_510489
noncomputable section
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
set_option maxHeartbeats 2000000 in
public def RegularMedialStoppingTree.rootBranchUncut₁₀ (T : RegularMedialStoppingTree hp hproper lo hi α)
    (z : ↥(medialAxis P \ {T.root.val})) : Set Plane :=
  uncutMedialSubtree P T.root.val (T.child T.root.val) ∩ connectedComponentIn (medialAxis P \ {T.root.val}) z.val
set_option maxHeartbeats 2000000 in
public def RegularMedialStoppingTree.rootBranchExterior₁₀ (T : RegularMedialStoppingTree hp hproper lo hi α) : Set Plane :=
  (closedBall T.root.val (clearance P T.root.val))ᶜ ∩ ⋂ y : T.child T.root.val, (closedBall y.val (clearance P y.val))ᶜ
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.rootBranchExterior_open₁₀ (T : RegularMedialStoppingTree hp hproper lo hi α) :
    IsOpen T.rootBranchExterior₁₀ := by
  let : Finite ↥(T.child T.root.val) := ((T.child_spec T.root).1).to_subtype
  exact isClosed_closedBall.isOpen_compl.inter (isOpen_iInter_of_finite fun _ => isClosed_closedBall.isOpen_compl)
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.rootBranch_disk_cover₁₀ (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {z : ↥(medialAxis P \ {T.root.val})} {σ : Curve}
    (L : SignedGapChart₂ hp hproper T.root.property z.property α σ) {w : Plane}
    (hw : w ∈ T.rootBranchExterior₁₀) :
    w ∈ T.rootBranchShell₁₀ hα hαπ L ↔ ∃ v ∈ T.rootBranchUncut₁₀ z, w ∈ ball v (clearance P v) := by
  let X := T.root
  let W := L.toOpenCutSide hα hαπ
  let V (i : T.RootBranchChild₁₀ z) := (T.rootBranchChildNode₁₀ hα hαπ i).chart.toOpenCutSide hα hαπ
  have hxout : w ∉ ball X.val (clearance P X.val) := fun h => hw.1 (ball_subset_closedBall h)
  have hyout (y : T.StopNode) (hy : y.val ∈ T.child X.val) : w ∉ ball y.val (clearance P y.val) :=
    fun h => (mem_iInter.mp hw.2 ⟨y.val,hy⟩) (ball_subset_closedBall h)
  have hnot (v : Plane) (hv : w ∈ ball v (clearance P v)) : v ≠ X.val := by
    intro he; exact hxout (he ▸ hv)
  have hznot (v : Plane) (hv : w ∈ ball v (clearance P v)) (y : T.StopNode) (hy : y.val ∈ T.child X.val) : v ≠ y.val := by
    intro he; exact hyout y hy (he ▸ hv)
  have htest (v : Plane) (hv : v ∈ medialAxis P) (hvw : w ∈ ball v (clearance P v)) :
      w ∈ W.outward ↔ v ∈ connectedComponentIn (medialAxis P \ {X.val}) z.val :=
    L.outer_disk_outward_iff₇ hα hαπ ⟨hv,hnot v hvw⟩ hvw hxout
  have hchildtest (z : Plane) (hz : z ∈ medialAxis P) (hzw : w ∈ ball z (clearance P z))
      (y : T.StopNode) (hy : y.val ∈ T.child X.val) :
      w ∉ T.actualSide₃ hα hαπ y ↔ z ∈ connectedComponentIn (medialAxis P \ {y.val}) X.val := by
    let hya := T.first_child_active₁₀ hy
    let B := T.activeSignedNode₃ hα hαπ hya
    have hstep := ((T.child_spec X).2.1 y.val hy).1
    have hxr := hstep.parent_on_root_side hp T.root.property X.property
    have ht : w ∈ T.actualSide₃ hα hαπ y ↔ z ∈ connectedComponentIn (medialAxis P \ {y.val}) B.z.val := by
      rw [T.actualSide_active₃ hα hαπ hya]
      exact B.chart.outer_disk_outward_iff₇ hα hαπ ⟨hz,hznot z hzw y hy⟩ hzw (hyout y hy)
    constructor
    · intro hn
      by_contra hc
      have ho : OutwardMedialStep P T.root.val y.val z := ⟨⟨hz,hznot z hzw y hy⟩,hc⟩
      obtain ⟨a,b,_,hab⟩ := T.active_pair₃ hya
      exact hn (ht.mpr (hp.outward_branch_unique₃ hproper y.property.1
        ⟨T.root.property,Ne.symm y.property.2⟩ B.outward ho ⟨a,b,hab⟩))
    · intro hc hW
      have hzB := ht.mp hW
      apply B.outward.2
      rw [connectedComponentIn_eq hc,← connectedComponentIn_eq hzB]
      exact mem_connectedComponentIn B.z.property
  change w ∈ W.shell₅ V ↔ _
  rw [OpenCutSide₂.shell_eq_inter₅]
  constructor
  · rintro ⟨hW,havoid⟩
    have hwP : w ∈ P := (((W.partition ▸ Or.inl hW) : w ∈ P \ cutInterior σ)).1
    have hUnion : w ∈ ⋃ v ∈ medialAxis P, ball v (clearance P v) := hp.iUnion_medialDisks.symm ▸ hwP
    obtain ⟨v,hv,hvw⟩ := mem_iUnion₂.mp hUnion
    have hb := (htest v hv hvw).mp hW
    have hc (c : Plane) (hcy : c ∈ T.child X.val) : v ∈ connectedComponentIn (medialAxis P \ {c}) X.val := by
      have hlevel : c ∈ medialStopLevel T.child T.root.val 1 := by
        rw [medialStopLevel_one₃]; exact hcy
      let y : T.StopNode := ⟨c,T.positive_level_mem_punctured hlevel⟩
      by_cases hcb : c ∈ connectedComponentIn (medialAxis P \ {X.val}) z.val
      · let i : T.RootBranchChild₁₀ z := ⟨y,hcy,hcb⟩
        have hother : w ∈ (V i).other := mem_iInter.mp havoid i
        apply (hchildtest v hv hvw y hcy).mp
        rw [T.actualSide_active₃ hα hαπ (T.first_child_active₁₀ hcy)]
        exact fun h => disjoint_left.mp (V i).separated h hother
      · have hcm := ((T.child_spec X).2.1 c hcy).1.1
        apply hp.opposite_branch_in_ancestor_component X.property hcm ⟨hv,hnot v hvw⟩
        intro hvc
        apply hcb
        rw [connectedComponentIn_eq hb,← connectedComponentIn_eq hvc]
        exact mem_connectedComponentIn hcm
    have hxC : X.val ∉ T.child X.val := fun h => ((T.child_spec X).2.1 X.val h).1.1.2 rfl
    exact ⟨v,⟨hp.mem_uncut_of_parent_sides₇ X.property hv (Ne.symm (hnot v hvw)) _ hc hxC,hb⟩,hvw⟩
  · rintro ⟨v,⟨hu,hb⟩,hvw⟩
    have hv := (connectedComponentIn_subset _ _ hb).1
    refine ⟨(htest v hv hvw).mpr hb,mem_iInter.mpr fun i => ?_⟩
    have hparent := connectedComponentIn_mono X.val (sdiff_subset_sdiff_right (singleton_subset_iff.mpr i.property.1)) hu
    have hno := (hchildtest v hv hvw i.val i.property.1).mpr hparent
    rw [T.actualSide_active₃ hα hαπ (T.first_child_active₁₀ i.property.1)] at hno
    have hcut : w ∉ cutInterior (T.rootBranchChildNode₁₀ hα hαπ i).σ := fun h => hyout i.val i.property.1
      (((T.rootBranchChildNode₁₀ hα hαπ i).chart.cut_zero hα hαπ).1 h)
    have hpart : w ∈ (V i).outward ∪ (V i).other := (V i).partition.symm ▸ ⟨ball_clearance_subset P v hvw,hcut⟩
    exact hpart.elim (fun h => (hno h).elim) id
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.rootBranch_boundary_contact₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hα : 0 < α) (hαπ : α < Real.pi/2)
    {z₀ : ↥(medialAxis P \ {T.root.val})} {σ : Curve}
    (L : SignedGapChart₂ hp hproper T.root.property z₀.property α σ) {w : Plane}
    (hwQ : w ∈ closure (T.rootBranchShell₁₀ hα hαπ L)) (hwF : w ∈ frontier P)
    (hwleaf : w ∉ closure (medialAxis P)) (hwx : w ∉ medialContacts P T.root.val)
    (hwy : ∀ y ∈ T.child T.root.val, w ∉ medialContacts P y) :
    ∃ z ∈ T.rootBranchUncut₁₀ z₀,
      w ∈ medialContacts P z ∧
      ball z (clearance P z) ∩ T.rootBranchExterior₁₀ ⊆ T.rootBranchShell₁₀ hα hαπ L := by
  let S := T.rootBranchUncut₁₀ z₀
  let U := T.rootBranchExterior₁₀
  have hS : S ⊆ medialAxis P := fun _ hz => (connectedComponentIn_subset _ _ hz.2).1
  have hwU : w ∈ U := by
    refine ⟨fun h => hwx (frontier_closedBall_contact₇ hp.1 hwF h),mem_iInter.mpr fun y h => ?_⟩
    exact hwy y.val y.property (frontier_closedBall_contact₇ hp.1 hwF h)
  have hU := T.rootBranchExterior_open₁₀
  have hwcl : w ∈ closure (⋃ z ∈ S, ball z (clearance P z)) := by
    apply mem_closure_iff_nhds.mpr
    intro N hN
    obtain ⟨v,hv,hvQ⟩ := mem_closure_iff_nhds.mp hwQ (N ∩ U) (inter_mem hN (hU.mem_nhds hwU))
    obtain ⟨z,hz,hvB⟩ := (T.rootBranch_disk_cover₁₀ hα hαπ L hv.2).mp hvQ
    exact ⟨v,hv.1,mem_iUnion₂.mpr ⟨z,hz,hvB⟩⟩
  obtain ⟨z,hz,hzw⟩ := hp.closed_disks_cover_closure_restricted₇ hS hwcl
  have hzMcl := closure_mono hS hz
  have hzP : z ∈ P := by
    by_contra hn
    have hd : clearance P z = 0 := infDist_zero_of_mem hn
    have he : w = z := dist_le_zero.mp (hd ▸ mem_closedBall.mp hzw)
    exact hwleaf (he.symm ▸ hzMcl)
  obtain ⟨_,_,_,_,hF,hne,_⟩ := hp.exists_indexed_frontier
  have hzM := medialAxis_mem_of_mem_closure_of_indexed_frontier hp.1 hproper hF hne hzP hzMcl
  have hcontact := frontier_closedBall_contact₇ hp.1 hwF hzw
  have hzx : z ≠ T.root.val := fun h => hwx (h ▸ hcontact)
  have hzchild : z ∉ T.child T.root.val := fun h => hwy z h hcontact
  have hxchild : T.root.val ∉ T.child T.root.val := fun h => ((T.child_spec T.root).2.1 T.root.val h).1.1.2 rfl
  have hu : z ∈ uncutMedialSubtree P T.root.val (T.child T.root.val) :=
    component_mem_of_closure₇ ⟨T.root.property,hxchild⟩ ⟨hzM,hzchild⟩ (closure_mono inter_subset_left hz)
  have hb : z ∈ connectedComponentIn (medialAxis P \ {T.root.val}) z₀.val :=
    component_mem_of_closure₇ z₀.property ⟨hzM,hzx⟩ (closure_mono inter_subset_right hz)
  refine ⟨z,⟨hu,hb⟩,hcontact,?_⟩
  intro v hv
  exact (T.rootBranch_disk_cover₁₀ hα hαπ L hv.2).mpr ⟨z,⟨hu,hb⟩,hv.1⟩
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.rootBranch_boundary_finite_exceptions₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α) :
    ∃ E : Set Plane, E.Finite ∧ ∀ w ∈ frontier P, w ∉ E →
      w ∉ closure (medialAxis P) ∧ w ∉ medialContacts P T.root.val ∧
        ∀ y ∈ T.child T.root.val, w ∉ medialContacts P y := by
  obtain ⟨_,v,_,hV⟩ := hp.exists_medialAxis_boundary_vertex_cover
  obtain ⟨_,_,_,_,hF,_,_⟩ := hp.exists_indexed_frontier
  let E := range v ∪ medialContacts P T.root.val ∪ ⋃ y ∈ T.child T.root.val, medialContacts P y
  have hE : E.Finite := ((finite_range v).union (medialContacts_finite_of_indexed_frontier hp.1 hF T.root.val).1).union
    (((T.child_spec T.root).1).biUnion fun y _ => (medialContacts_finite_of_indexed_frontier hp.1 hF y).1)
  refine ⟨E,hE,fun w hw hn => ⟨?_,?_,?_⟩⟩
  · intro h
    exact hn (Or.inl (Or.inl (hV ⟨h,fun hP => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) hw hP⟩)))
  · exact fun h => hn (Or.inl (Or.inr h))
  · exact fun y hy h => hn (Or.inr (mem_iUnion₂.mpr ⟨y,hy,h⟩))
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.rootBranch_boundary_controlled₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hhi : hi ≤ 1/2)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {z₀ : ↥(medialAxis P \ {T.root.val})} {σ : Curve}
    (L : SignedGapChart₂ hp hproper T.root.property z₀.property α σ)
    (hL : L.pole = T.pole T.root (medialBranchOf z₀)) :
    ∃ E : Set Plane, E.Finite ∧ ∀ w ∈ closure (T.rootBranchShell₁₀ hα hαπ L), w ∈ frontier P → w ∉ E →
      ∃ z : ↥(medialAxis P \ {T.root.val}), z.val ∈ T.rootBranchUncut₁₀ z₀ ∧
        w ∈ medialContacts P z.val ∧
        w ∈ rootMedialFarArc hp T.root.property hproper z ∧
        ControlledMedialDisk hp T.root.property hproper L.pole (T.threshold T.root).toNNReal z ∧
        (signedSupportChart T.root.val L.pole w - bishopDiskCenter (e₁₀.symm T.root.val) (e₁₀.symm L.pole)
          (e₁₀.symm z.val) (clearance P z.val)).im < 0 ∧
        ball z.val (clearance P z.val) ∩ T.rootBranchExterior₁₀ ⊆ T.rootBranchShell₁₀ hα hαπ L := by
  obtain ⟨E,hE,hExc⟩ := T.rootBranch_boundary_finite_exceptions₁₀
  refine ⟨E,hE,?_⟩
  intro w hwQ hwF hwn
  obtain ⟨hwl,hwx,hwy⟩ := hExc w hwF hwn
  obtain ⟨z,hz,hcontact,hlocal⟩ := T.rootBranch_boundary_contact₁₀ hα hαπ L hwQ hwF hwl hwx hwy
  let Z : ↥(medialAxis P \ {T.root.val}) := ⟨z,connectedComponentIn_subset _ _ hz.2⟩
  let X : medialAxis P := T.root
  have ho : OutwardMedialStep P T.root.val T.root.val z := by
    refine ⟨Z.property,?_⟩
    rw [connectedComponentIn_eq_empty (show T.root.val ∉ medialAxis P \ {T.root.val} from fun h => h.2 rfl)] <;> simp
  have hbranch : medialBranchOf Z = medialBranchOf z₀ := Subtype.ext (connectedComponentIn_eq hz.2).symm
  have hpole : L.pole = T.pole X (medialBranchOf Z) := by rw [hL,hbranch]
  have hctl := (T.controlled_uncut_branch hhi X (medialBranchOf Z) Z (mem_connectedComponentIn Z.property) ho hz.1).2
  have hfar := contact_mem_rootMedialFarArc hp X.property hproper Z hcontact
  have hneg := T.uncut_farArc_lower₆ hhi X Z ho hz.1 w hfar
  refine ⟨Z,hz,hcontact,hfar,?_,?_,hlocal⟩
  · rw [hpole]; exact hctl
  · rw [hpole]; exact hneg
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.rootBranch_polygon_forward₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hlo : 0 < lo) (hhi : hi ≤ 1/2)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {z₀ : ↥(medialAxis P \ {T.root.val})} {σ : Curve}
    (L : SignedGapChart₂ hp hproper T.root.property z₀.property α σ)
    (hL : L.pole = T.pole T.root (medialBranchOf z₀)) :
    let J := signedSupportChart T.root.val L.pole
    ∃ E : Set Plane, E.Finite ∧ ∀ w ∈ closure (T.rootBranchShell₁₀ hα hαπ L), w ∈ frontier P → w ∉ E →
      ∀ d : ℂ, |d.re| < d.im → ∃ δ > 0, ∀ t ∈ Ioo (0:ℝ) δ, J w+(t:ℂ)*d ∈ J '' T.rootBranchShell₁₀ hα hαπ L := by
  intro J
  obtain ⟨E,hE,hctl⟩ := T.rootBranch_boundary_controlled₁₀ hhi hα hαπ L hL
  obtain ⟨F,hF,hExc⟩ := T.rootBranch_boundary_finite_exceptions₁₀
  refine ⟨E∪F,hE.union hF,?_⟩
  intro w hw hwF hwEF d hd
  obtain ⟨_,hwx,hwy⟩ := hExc w hwF (fun h => hwEF (Or.inr h))
  obtain ⟨z,hz,_,hfar,hctrl,hneg,hlocal⟩ := hctl w hw hwF (fun h => hwEF (Or.inl h))
  let U := T.rootBranchExterior₁₀
  let C := bishopDiskCenter (e₁₀.symm T.root.val) (e₁₀.symm L.pole) (e₁₀.symm z.val) (clearance P z.val)
  let R := bishopDiskRadius (e₁₀.symm T.root.val) (e₁₀.symm L.pole) (e₁₀.symm z.val) (clearance P z.val)
  let X : medialAxis P := T.root
  have hθ : 0 ≤ T.threshold X := (hlo.trans (T.threshold_bounds X).1).le
  have hκ : ((T.threshold X).toNNReal:ℝ) ≤ 1/2 := by
    rw [Real.coe_toNNReal _ hθ]; exact (T.threshold_bounds X).2.le.trans hhi
  have hwU : w ∈ U := by
    refine ⟨fun h => hwx (frontier_closedBall_contact₇ hp.1 hwF h),mem_iInter.mpr fun y h => ?_⟩
    exact hwy y.val y.property (frontier_closedBall_contact₇ hp.1 hwF h)
  have hsafe : L.pole ∉ closedBall z.val (clearance P z.val) := by
    rw [hL]
    exact (T.pole_spec X (medialBranchOf z₀)).2 z hz.2
  have hws : w ≠ L.pole := fun h => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) hwF (h.symm ▸ L.pole_mem.2)
  have hctrl' : 0 < R ∧ J '' ball z.val (clearance P z.val) = ball C R ∧
      (∀ v ∈ rootMedialFarArc hp T.root.property hproper z,
        J v ∈ sphere C R ∧ |(J v-C).re| < (T.threshold X).toNNReal*R) ∧
      MedialFarArcGraph hp T.root.property hproper L.pole (T.threshold X).toNNReal z := hctrl
  obtain ⟨hR,himage,hbound,_⟩ := hctrl'
  have hstrip : |(J w-C).re| ≤ R/2 := (hbound w hfar).2.le.trans (by
    linarith only [mul_le_mul_of_nonneg_right hκ hR.le])
  exact chart_forward_from_disk₈ (clearance_pos hp.1 hproper T.root.property.1) L.pole_mem.1 hws
    (T.rootBranchExterior_open₁₀) hwU (fun h => hsafe (ball_subset_closedBall h))
    himage hlocal hR (hbound w hfar).1 hneg hstrip hd
end
end Mo510489
end

-- === MOD: Mo510489.BishopRootBranchGraph ===
section
namespace Mo510489
open Set Metric Complex Filter
open scoped NNReal Topology
open OMA.S_mo_510489
noncomputable section
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.rootBranch_frontier_incident₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hα : 0 < α) (hαπ : α < Real.pi/2)
    {z₀ : ↥(medialAxis P \ {T.root.val})} {σ : Curve}
    (L : SignedGapChart₂ hp hproper T.root.property z₀.property α σ) {w : Plane}
    (hw : w ∈ frontier (T.rootBranchShell₁₀ hα hαπ L)) :
    w ∈ frontier P ∨ w ∈ cutInterior σ ∨ ∃ y : T.RootBranchChild₁₀ z₀, w ∈ cutUnion (T.cuts y.val) := by
  let U := L.toOpenCutSide hα hαπ
  let B (y : T.RootBranchChild₁₀ z₀) := T.rootBranchChildNode₁₀ hα hαπ y
  let V (y : T.RootBranchChild₁₀ z₀) := (B y).chart.toOpenCutSide hα hαπ
  have hcl : w ∈ closure (U.shell₅ V) := frontier_subset_closure hw
  have hsub : U.shell₅ V ⊆ P := fun v hv => (show v ∈ P \ cutInterior σ from U.partition ▸ Or.inl hv.1).1
  have hwclP := closure_mono hsub hcl
  by_cases hP : w ∈ frontier P
  · exact Or.inl hP
  have hwP : w ∈ P := by
    by_contra hn
    exact hP (by rw [frontier,hp.1.interior_eq]; exact ⟨hwclP,hn⟩)
  by_cases hA : w ∈ cutInterior σ
  · exact Or.inr (Or.inl hA)
  by_cases hB : ∃ y : T.RootBranchChild₁₀ z₀, w ∈ cutInterior (B y).σ
  · obtain ⟨y,hy⟩ := hB
    exact Or.inr (Or.inr ⟨y,mem_iUnion₂.mpr ⟨(B y).σ,(B y).σmem,hy⟩⟩)
  have hmem := U.closure_shell_mem₇ V hcl hwP hA (fun i h => hB ⟨i,h⟩)
  have hno : w ∉ T.rootBranchShell₁₀ hα hαπ L := by
    rw [frontier,(T.rootBranch_shell_regular₁₀ hα hαπ L).1.interior_eq] at hw
    exact hw.2
  exact (hno hmem).elim
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.rootBranch_chart_forward₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) (hsmall : 2*α < Real.pi/2)
    {z₀ : ↥(medialAxis P \ {T.root.val})} {σ : Curve}
    (L : SignedGapChart₂ hp hproper T.root.property z₀.property α σ)
    (hL : L.pole = T.pole T.root (medialBranchOf z₀))
    (K : ℝ≥0) (hK₁ : 1 ≤ K) (hK₂ : 1/Real.cos (2*α) ≤ (K:ℝ)) :
    let J := signedSupportChart T.root.val L.pole
    let Q := J '' T.rootBranchShell₁₀ hα hαπ L
    ∃ E : Set ℂ, E.Finite ∧ ForwardInterior₈ K Q (J '' cutInterior σ)ᶜ E := by
  intro J Q
  obtain ⟨hQ,hcl,_,_⟩ := T.rootBranch_chart_regular_bounded₁₀ hα hαπ L
  obtain ⟨E,hE,hfor⟩ := T.rootBranch_polygon_forward₁₀ hlo hhi hα hαπ L hL
  refine ⟨J '' E,hE.image J,?_⟩
  intro v hv hvtop hvE d hd
  have hvcl : v ∈ J '' closure (T.rootBranchShell₁₀ hα hαπ L) := hcl ▸ frontier_subset_closure hv
  obtain ⟨w,hw,he⟩ := hvcl
  have hwQ : w ∉ T.rootBranchShell₁₀ hα hαπ L := by
    intro h
    have hmem : v ∈ Q := ⟨w,h,he⟩
    exact (fun hq => hv.2 (hQ.interior_eq ▸ hq)) hmem
  have hwF : w ∈ frontier (T.rootBranchShell₁₀ hα hαπ L) := by
    rw [frontier,(T.rootBranch_shell_regular₁₀ hα hαπ L).1.interior_eq]; exact ⟨hw,hwQ⟩
  rcases T.rootBranch_frontier_incident₁₀ hα hαπ L hwF with h|h|⟨y,hy⟩
  · have hwE : w ∉ E := fun h => hvE ⟨w,h,he⟩
    have hd' : |d.re| < d.im := by
      have hk : (1:ℝ) ≤ K := by exact_mod_cast hK₁
      exact (show |d.re| ≤ (K:ℝ)*|d.re| by simpa using mul_le_mul_of_nonneg_right hk (abs_nonneg d.re)).trans_lt hd
    obtain ⟨δ,hδ,hmem⟩ := hfor w hw h hwE d hd'
    exact ⟨δ,hδ,fun t ht => he ▸ hmem t ht⟩
  · exact (hvtop ⟨w,h,he⟩).elim
  · obtain ⟨δ,hδ,hstep⟩ := T.rootBranch_shell_child_forward₁₀ hlo hhi hα hαπ hgap hsmall L hL y K hK₂ hw hy d hd
    exact ⟨δ,hδ,fun t ht => he ▸ hstep t ht⟩
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.rootBranch_chart_range₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) (hsmall : 2*α < Real.pi/2)
    {z₀ : ↥(medialAxis P \ {T.root.val})} {σ : Curve}
    (L : SignedGapChart₂ hp hproper T.root.property z₀.property α σ)
    (hL : L.pole = T.pole T.root (medialBranchOf z₀))
    (K : ℝ≥0) (hK₁ : 1 ≤ K) (hK₂ : 1/Real.cos (2*α) ≤ (K:ℝ)) :
    let J := signedSupportChart T.root.val L.pole
    J '' T.rootBranchShell₁₀ hα hαπ L ⊆ {z : ℂ | z.re ∈ Ioo L.a L.b ∧
      z.im < actualCapHeight₉ L.a L.b α z.re} := by
  intro J
  obtain ⟨hQ,_,_,hb⟩ := T.rootBranch_chart_regular_bounded₁₀ hα hαπ L
  obtain ⟨E,hE,hlocal⟩ := T.rootBranch_chart_forward₁₀ hlo hhi hα hαπ hgap hsmall L hL K hK₁ hK₂
  have hG : ∀ z ∈ J '' cutInterior σ, z.re ∈ Ioo L.a L.b ∧
      z.im = actualCapHeight₉ L.a L.b α z.re := by
    exact L.cut_on_cap_graph₉ hα hαπ
  exact forward_ceiling_range₉ hQ hb hE (continuous_actualCapHeight₉ L.a L.b α) hG hlocal
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.rootBranch_graph_open₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) (hsmall : 2*α < Real.pi/2)
    {η : ℝ} (hη : 0 < η) (hηlo : η ≤ Real.arcsin lo) (hηα : η < α)
    {z₀ : ↥(medialAxis P \ {T.root.val})} {σ : Curve}
    (L : SignedGapChart₂ hp hproper T.root.property z₀.property α σ)
    (hL : L.pole = T.pole T.root (medialBranchOf z₀))
    (K : ℝ≥0) (hK₁ : 1 ≤ K) (hK₂ : 1/Real.cos (2*α) ≤ (K:ℝ)) :
    let J := signedSupportChart T.root.val L.pole
    let Q := J '' T.rootBranchShell₁₀ hα hαπ L
    let a := L.a
    let b := L.b
    ∃ f : ℝ → ℝ, LipschitzOnWith K f (Ioo a b) ∧
      Q = {z : ℂ | z.re ∈ Ioo a b ∧ f z.re < z.im ∧ z.im < actualCapHeight₉ a b α z.re} ∧
      (∀ z ∈ Q, -(K:ℝ)*(z.re-a) ≤ z.im ∧ -(K:ℝ)*(b-z.re) ≤ z.im) := by
  intro J Q a b
  let H := actualCapHeight₉ a b α
  let C := {z : ℂ | z.re ∈ Ioo a b ∧ z.im < H z.re}
  obtain ⟨hQ,_,hreg,hbd⟩ := T.rootBranch_chart_regular_bounded₁₀ hα hαπ L
  obtain ⟨E,hE,hlocal⟩ := T.rootBranch_chart_forward₁₀ hlo hhi hα hαπ hgap hsmall L hL K hK₁ hK₂
  have hsub : Q ⊆ C := T.rootBranch_chart_range₁₀ hlo hhi hα hαπ hgap hsmall L hL K hK₁ hK₂
  have hH := continuous_actualCapHeight₉ a b α
  have hC : IsOpen C := (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_lt Complex.continuous_im (hH.comp Complex.continuous_re))
  have hconv : Convex ℝ C := actualCap_hypograph_convex₉ L.ab hα hαπ
  have hG : ∀ z ∈ J '' cutInterior σ, z.re ∈ Ioo a b ∧ z.im = H z.re := by
    exact L.cut_on_cap_graph₉ hα hαπ
  have hnonneg : ∀ z ∈ J '' cutInterior σ, 0 ≤ z.im := by
    rintro z ⟨w,hw,rfl⟩
    exact (chart_ball_im₂ L.pole_mem.1 ((L.cut_zero hα hαπ).1 hw)).le
  have hlocC : ForwardInterior₈ K Q C E := by
    intro w hw hwC hwE d hd
    apply hlocal w hw _ hwE d hd
    intro h
    have hv : w.im < H w.re := hwC.2
    rw [← (hG w h).2] at hv
    exact lt_irrefl _ hv
  have hab : a < b := L.ab
  let D := b-a
  have hD : 0 < D := sub_pos.mpr hab
  have hne : ∀ u ∈ Ioo a b, ∃ v : ℝ, (⟨u,v⟩:ℂ) ∈ Q := by
    intro u hu
    let s := (u-a)/D
    have hs : s ∈ Ioo (0:ℝ) 1 := ⟨div_pos (sub_pos.mpr hu.1) hD,
      (div_lt_iff₀ hD).mpr (by dsimp [D]; linarith [hu.2])⟩
    let l := circularCapHeight (capAngleParameter₅ (α-η)) s
    let h := circularCapHeight (capAngleParameter₅ α) s
    obtain ⟨hq,hwidth⟩ := fixed_cap_width₅ hη hηα hαπ
    have hlt : l < h := by
      have hh := hwidth s ⟨hs.1.le,hs.2.le⟩
      have ht : 0 < tentWidth s := lt_min hs.1 (sub_pos.mpr hs.2)
      exact sub_pos.mp ((mul_pos hq ht).trans_le hh)
    let v := (l+h)/2
    obtain ⟨w,hw,he⟩ := T.rootBranch_two_cap_band₁₀ hlo hhi hα hαπ hgap hη hηlo hηα L hL s hs v
      (by dsimp [v]; linarith) (by dsimp [v]; linarith)
    have hre : a+D*s=u := by dsimp [s]; field_simp [hD.ne'] <;> ring
    refine ⟨D*v,w,hw,?_⟩
    change J w = ⟨u,D*v⟩
    change J w = ⟨a+D*s,D*v⟩ at he
    rwa [hre] at he
  obtain ⟨M,hM⟩ := hbd.exists_norm_le
  have hbounded : ∀ u ∈ Ioo a b, BddBelow {v : ℝ | (⟨u,v⟩:ℂ) ∈ Q} := by
    intro u hu
    refine ⟨-M,fun v hv => ?_⟩
    have hh : |v| ≤ M := (Complex.abs_im_le_norm (⟨u,v⟩:ℂ)).trans (hM _ hv)
    exact (abs_le.mp hh).1
  obtain ⟨f,hf,he⟩ := graph_of_steep_cones_interval₉ K H hQ (fun _ hz => hsub hz) hne hbounded
    (fun z hz w hw hwH hd => steep_cone_subset_forward₈ hQ hreg hC hconv hsub hE hlocC hz ⟨hw,hwH⟩ hd)
  exact ⟨f,hf,he,forward_tip_lower_bounds₉ hQ hreg (fun _ hz => (hsub hz).1) hnonneg hE hlocal⟩
end
end Mo510489
end

-- === MOD: Mo510489.BishopRootBranchCrescent ===
section
namespace Mo510489
open Set Metric Complex Filter
open scoped NNReal Topology
open OMA.S_mo_510489
noncomputable section
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.rootBranch_normalized_graph₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) (hsmall : 2*α < Real.pi/2)
    {η : ℝ} (hη : 0 < η) (hηlo : η ≤ Real.arcsin lo) (hηα : η < α)
    {z₀ : ↥(medialAxis P \ {T.root.val})} {σ : Curve}
    (L : SignedGapChart₂ hp hproper T.root.property z₀.property α σ)
    (hL : L.pole = T.pole T.root (medialBranchOf z₀))
    (K : ℝ≥0) (hK₁ : 1 ≤ K) (hK₂ : 1/Real.cos (2*α) ≤ (K:ℝ))
    (hK₃ : (2*capAngleParameter₅ α)⁻¹ ≤ (K:ℝ)) :
    let J := signedSupportChart T.root.val L.pole
    let Q := J '' T.rootBranchShell₁₀ hα hαπ L
    let a := L.a
    let b := L.b
    let c := capAngleParameter₅ α
    let d := capAngleParameter₅ (α-η)
    ∃ f : ℝ → ℝ, LipschitzOnWith K f interval ∧ f 0=0 ∧ f 1=0 ∧
      (∀ u ∈ interval, f u ≤ circularCapHeight d u) ∧
      ∀ u v : ℝ, (⟨a+(b-a)*u,(b-a)*v⟩:ℂ) ∈ Q ↔
        u ∈ Ioo (0:ℝ) 1 ∧ f u < v ∧ v < circularCapHeight c u := by
  classical
  intro J Q a b c d
  obtain ⟨g,hg,hgraph,hbounds⟩ := T.rootBranch_graph_open₁₀ hlo hhi hα hαπ hgap hsmall hη hηlo hηα L hL K hK₁ hK₂
  let D := b-a
  have hD : 0 < D := sub_pos.mpr L.ab
  let f (u : ℝ) := if u ∈ Ioo (0:ℝ) 1 then g (a+D*u)/D else 0
  have hf0 : f 0=0 := by simp [f]
  have hf1 : f 1=0 := by simp [f]
  have f_eq (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : f u = g (a+D*u)/D := by
    dsimp only [f]
    rw [if_pos hu]
  have hc : 0 < c := capAngleParameter_pos₅ hα hαπ
  have hd : 0 < d := capAngleParameter_pos₅ (by linarith) (by linarith)
  have hbase (u : ℝ) : a+D*u ∈ Ioo a b ↔ u ∈ Ioo (0:ℝ) 1 := by
    constructor
    · intro hu
      have h₁ : D*0 < D*u := by linarith [hu.1]
      have h₂ : D*u < D*1 := by dsimp [D] at *; linarith [hu.2]
      exact ⟨(mul_lt_mul_iff_of_pos_left hD).mp h₁,(mul_lt_mul_iff_of_pos_left hD).mp h₂⟩
    · intro hu
      have h₁ := mul_lt_mul_of_pos_left hu.1 hD
      have h₂ := mul_lt_mul_of_pos_left hu.2 hD
      exact ⟨by linarith,by dsimp [D] at *; linarith⟩
  have hH (u : ℝ) : actualCapHeight₉ a b α (a+D*u) = D*circularCapHeight c u := by
    change D*circularCapHeight c ((a+D*u-a)/D) = _
    have hh : (a+D*u-a)/D = u := by field_simp [hD.ne'] <;> ring
    rw [hh]
  have heq (u v : ℝ) : (⟨a+D*u,D*v⟩:ℂ) ∈ Q ↔
      u ∈ Ioo (0:ℝ) 1 ∧ f u < v ∧ v < circularCapHeight c u := by
    change Q = {z : ℂ | z.re ∈ Ioo a b ∧ g z.re < z.im ∧ z.im < actualCapHeight₉ a b α z.re} at hgraph
    rw [hgraph]
    change (a+D*u ∈ Ioo a b ∧ g (a+D*u) < D*v ∧ D*v < actualCapHeight₉ a b α (a+D*u)) ↔ _
    rw [hbase,hH]
    constructor
    · rintro ⟨hu,hlo',hhi'⟩
      refine ⟨hu,?_,(mul_lt_mul_iff_of_pos_left hD).mp hhi'⟩
      have hfu := f_eq u hu
      rw [hfu]
      exact (div_lt_iff₀ hD).mpr (by simpa only [mul_comm v D] using hlo')
    · rintro ⟨hu,hlo',hhi'⟩
      have hh := f_eq u hu
      rw [hh] at hlo'
      exact ⟨hu,by simpa [mul_comm] using (div_lt_iff₀ hD).mp hlo',mul_lt_mul_of_pos_left hhi' hD⟩
  have hwidth (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : circularCapHeight d u < circularCapHeight c u := by
    obtain ⟨hq,hq'⟩ := fixed_cap_width₅ hη hηα hαπ
    have h := hq' u ⟨hu.1.le,hu.2.le⟩
    exact sub_pos.mp ((mul_pos hq (lt_min hu.1 (sub_pos.mpr hu.2))).trans_le h)
  have hupper (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : f u ≤ circularCapHeight d u := by
    by_contra! hn
    let v := (circularCapHeight d u+min (f u) (circularCapHeight c u))/2
    have hm : circularCapHeight d u < min (f u) (circularCapHeight c u) := lt_min hn (hwidth u hu)
    have hv₁ : circularCapHeight d u < v := by dsimp [v]; linarith
    have hv₂ : v < min (f u) (circularCapHeight c u) := by dsimp [v]; linarith
    obtain ⟨w,hw,he⟩ := T.rootBranch_two_cap_band₁₀ hlo hhi hα hαπ hgap hη hηlo hηα L hL u hu v hv₁ (hv₂.trans_le (min_le_right ..))
    have hmem : (⟨a+D*u,D*v⟩:ℂ) ∈ Q := ⟨w,hw,he⟩
    exact (hv₂.trans_le (min_le_left ..)).not_gt ((heq u v).mp hmem).2.1
  have hnon (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : 0 ≤ circularCapHeight c u := capHeight_nonneg₅ hc ⟨hu.1.le,hu.2.le⟩
  have hlow (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : -(K:ℝ)*u ≤ f u ∧ -(K:ℝ)*(1-u) ≤ f u := by
    have htest (l : ℝ) (hl : l=u ∨ l=1-u) (hlpos : 0 < l) : -(K:ℝ)*l ≤ f u := by
      by_contra! hn
      let v := (f u-(K:ℝ)*l)/2
      have hv₁ : f u < v := by dsimp [v]; linarith
      have hv₂ : v < -(K:ℝ)*l := by dsimp [v]; linarith
      have hvH : v < circularCapHeight c u := by
        have h1 := (neg_nonpos.mpr (mul_nonneg K.coe_nonneg hlpos.le)).trans (hnon u hu)
        nlinarith [hv₂, h1]
      have hh := hbounds (⟨a+D*u,D*v⟩:ℂ) ((heq u v).mpr ⟨hu,hv₁,hvH⟩)
      have hvD : D*v < -(K:ℝ)*(D*l) := calc
        D*v < D*(-(K:ℝ)*l) := mul_lt_mul_of_pos_left hv₂ hD
        _ = -(K:ℝ)*(D*l) := by ring
      rcases hl with hlu|hlu
      · have hh₁ : -(K:ℝ)*(a+D*u-a) ≤ D*v := hh.1
        have hs : a+D*u-a = D*u := by ring
        rw [hs] at hh₁
        rw [hlu] at hvD
        exact (not_lt_of_ge hh₁) hvD
      · have hh₂ : -(K:ℝ)*(b-(a+D*u)) ≤ D*v := hh.2
        have hiden : b-(a+D*u)=D*(1-u) := by dsimp [D]; ring
        rw [hiden] at hh₂
        rw [hlu] at hvD
        exact (not_lt_of_ge hh₂) hvD
    exact ⟨htest u (Or.inl rfl) hu.1,htest (1-u) (Or.inr rfl) (sub_pos.mpr hu.2)⟩
  have hfopen : LipschitzOnWith K f (Ioo (0:ℝ) 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    have hh := hg.dist_le_mul (a+D*u) ((hbase u).mpr hu) (a+D*v) ((hbase v).mpr hv)
    simp only [Real.dist_eq] at hh ⊢
    change |g (a+D*u)-g (a+D*v)| ≤ (K:ℝ)*|(a+D*u)-(a+D*v)| at hh
    change |f u-f v| ≤ (K:ℝ)*|u-v|
    rw [f_eq u hu,f_eq v hv,← sub_div,abs_div,abs_of_pos hD]
    apply (div_le_iff₀ hD).mpr
    have harg : a+D*u-(a+D*v)=D*(u-v) := by ring
    rw [harg,abs_mul,abs_of_pos hD] at hh
    calc
      |g (a+D*u)-g (a+D*v)| ≤ (K:ℝ)*(D*|u-v|) := hh
      _ = ((K:ℝ)*|u-v|)*D := by ring
  have hH0 : circularCapHeight c 0=0 := by simp [circularCapHeight,Real.sqrt_sq hc.le]
  have hH1 : circularCapHeight c 1=0 := by simp [circularCapHeight,Real.sqrt_sq hc.le]
  have endpoint {u : ℝ} (hu : u ∈ interval) (hn : u ∉ Ioo (0:ℝ) 1) : u=0 ∨ u=1 := by
    rcases eq_or_lt_of_le hu.1 with h|h
    · exact Or.inl h.symm
    · rcases eq_or_lt_of_le hu.2 with h'|h'
      · exact Or.inr h'
      · exact (hn ⟨h,h'⟩).elim
  have habs (u : ℝ) (hu : u ∈ interval) : |f u| ≤ (K:ℝ)*u ∧ |f u| ≤ (K:ℝ)*(1-u) := by
    by_cases hu' : u ∈ Ioo (0:ℝ) 1
    · have hle := (hupper u hu').trans (hwidth u hu').le
      have hcap := circularCapHeight_lipschitz hc
      have hd0 : dist u (0:ℝ) = u := by
        rw [Real.dist_eq,sub_zero,abs_of_nonneg hu.1]
      have hd1 : dist u (1:ℝ) = 1-u := by
        rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hu.2)] <;> ring
      have h₀ : circularCapHeight c u ≤ (2*c)⁻¹*u := by
        have hh := hcap.dist_le_mul u hu 0 (show (0:ℝ) ∈ interval from ⟨le_rfl,zero_le_one⟩)
        change dist (circularCapHeight c u) (circularCapHeight c 0) ≤ (2*c)⁻¹*dist u 0 at hh
        rw [hd0,Real.dist_eq,hH0,sub_zero,abs_of_nonneg (hnon u hu')] at hh
        exact hh
      have h₁ : circularCapHeight c u ≤ (2*c)⁻¹*(1-u) := by
        have hh := hcap.dist_le_mul u hu 1 (show (1:ℝ) ∈ interval from ⟨zero_le_one,le_rfl⟩)
        change dist (circularCapHeight c u) (circularCapHeight c 1) ≤ (2*c)⁻¹*dist u 1 at hh
        rw [hd1,Real.dist_eq,hH1,sub_zero,abs_of_nonneg (hnon u hu')] at hh
        exact hh
      have hKc : (2*c)⁻¹ ≤ (K:ℝ) := hK₃
      have hK0 : (2*c)⁻¹*u ≤ (K:ℝ)*u := mul_le_mul_of_nonneg_right hKc hu.1
      have hK1 : (2*c)⁻¹*(1-u) ≤ (K:ℝ)*(1-u) := mul_le_mul_of_nonneg_right hKc (sub_nonneg.mpr hu.2)
      have hlow0 : -((K:ℝ)*u) ≤ f u := by
        simpa only [neg_mul] using (hlow u hu').1
      have hlow1 : -((K:ℝ)*(1-u)) ≤ f u := by
        simpa only [neg_mul] using (hlow u hu').2
      exact ⟨abs_le.mpr ⟨hlow0,hle.trans (h₀.trans hK0)⟩,
        abs_le.mpr ⟨hlow1,hle.trans (h₁.trans hK1)⟩⟩
    · rcases endpoint hu hu' with rfl|rfl
      · simp [hf0]
      · simp [hf1]
  refine ⟨f,?_,hf0,hf1,?_,heq⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    by_cases hu' : u ∈ Ioo (0:ℝ) 1
    · by_cases hv' : v ∈ Ioo (0:ℝ) 1
      · exact hfopen.dist_le_mul u hu' v hv'
      · rcases endpoint hv hv' with rfl|rfl
        · simp only [Real.dist_eq,hf0,sub_zero,abs_of_nonneg hu.1]
          exact (habs u hu).1
        · have hdist : dist u (1:ℝ) = 1-u := by
            rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hu.2)] <;> ring
          rw [hdist,Real.dist_eq,hf1,sub_zero]
          exact (habs u hu).2
    · rcases endpoint hu hu' with rfl|rfl
      · rw [dist_comm (f 0),dist_comm (0:ℝ)]
        simp only [Real.dist_eq,hf0,sub_zero,abs_of_nonneg hv.1]
        exact (habs v hv).1
      · rw [dist_comm (f 1),dist_comm (1:ℝ)]
        have hdist : dist v (1:ℝ) = 1-v := by
          rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hv.2)] <;> ring
        rw [hdist,Real.dist_eq,hf1,sub_zero]
        exact (habs v hv).2
  · intro u hu
    by_cases hu' : u ∈ Ioo (0:ℝ) 1
    · exact hupper u hu'
    · rcases endpoint hu hu' with rfl|rfl
      · simp [hf0,circularCapHeight,Real.sqrt_sq hd.le]
      · simp [hf1,circularCapHeight,Real.sqrt_sq hd.le]
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.rootBranch_has_crescent₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) (hsmall : 2*α < Real.pi/2)
    {η : ℝ} (hη : 0 < η) (hηlo : η ≤ Real.arcsin lo) (hηα : η < α)
    {z₀ : ↥(medialAxis P \ {T.root.val})} {σ : Curve}
    (L : SignedGapChart₂ hp hproper T.root.property z₀.property α σ)
    (hL : L.pole = T.pole T.root (medialBranchOf z₀))
    (K : ℝ≥0) (hK₁ : 1 ≤ K) (hK₂ : 1/Real.cos (2*α) ≤ (K:ℝ))
    (hK₃ : (2*capAngleParameter₅ α)⁻¹ ≤ (K:ℝ)) :
    HasCircularCrescentChart (capAngleParameter₅ α) (capAngleParameter₅ (α-η)) K (T.rootBranchShell₁₀ hα hαπ L) := by
  obtain ⟨f,hf,hf0,hf1,hcap,hgraph⟩ := T.rootBranch_normalized_graph₁₀ hlo hhi hα hαπ hgap hsmall hη hηlo hηα L hL K hK₁ hK₂ hK₃
  have hpole : L.pole ∉ T.rootBranchShell₁₀ hα hαπ L := fun h => disjoint_left.mp
    (L.toOpenCutSide hα hαπ).separated h.1 (L.pole_mem_other₈ hα hαπ)
  exact support_graph_to_crescent₉ (clearance_pos hp.1 hproper T.root.property.1) L.pole_mem.1 hpole
    L.ab (capAngleParameter_pos₅ hα hαπ) (capAngleParameter_lt₅ (by linarith) (by linarith) hαπ)
    hf hf0 hf1 hcap hgraph
set_option maxHeartbeats 2000000 in
theorem exists_rootBranch_disk_models₁₀ {α η : ℝ} (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hη : 0 < η) (hηα : η < α) (K : ℝ≥0) :
    ∃ D : ℝ≥0, 0 < D ∧ ∀ W : Set Plane, Bornology.IsBounded W →
      HasCircularCrescentChart (capAngleParameter₅ α) (capAngleParameter₅ (α-η)) K W →
      ∃ (H : Plane ≃ₜ Plane) (l k : ℝ≥0), 0 < l ∧ 0 < k ∧ LipschitzWith l H ∧
        LipschitzWith k H.symm ∧ l*k ≤ D ∧ H '' ball 0 1 = W :=
  exists_bounded_crescent_disk_model₉ (capAngleParameter_pos₅ hα hαπ)
    (capAngleParameter_lt₅ (by linarith) (by linarith) hαπ) K
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.rootBranch_component_of_model₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hα : 0 < α) (hαπ : α < Real.pi/2)
    {z : ↥(medialAxis P \ {T.root.val})} {σ : Curve}
    (L : SignedGapChart₂ hp hproper T.root.property z.property α σ)
    {R : Set Plane} {p : Plane}
    (hR : R ⊆ P \ cutInterior σ)
    (hRi : ∀ y : T.RootBranchChild₁₀ z, R ⊆ P \ cutInterior (T.rootBranchChildNode₁₀ hα hαπ y).σ)
    (hQR : T.rootBranchShell₁₀ hα hαπ L ⊆ R)
    (hmodel : ∃ H : Plane ≃ₜ Plane, H '' ball 0 1 = T.rootBranchShell₁₀ hα hαπ L)
    (hpQ : p ∈ T.rootBranchShell₁₀ hα hαπ L) :
    connectedComponentIn R p = T.rootBranchShell₁₀ hα hαπ L := by
  obtain ⟨H,he⟩ := hmodel
  have hconn : IsPreconnected (T.rootBranchShell₁₀ hα hαπ L) := by
    rw [← he]
    exact (convex_ball (0:Plane) 1).isPreconnected.image _ H.continuous.continuousOn
  have hcomp := T.rootBranch_component_restricted₁₀ hα hαπ L hR hRi (hQR hpQ) hpQ
  rw [hcomp,inter_eq_right.mpr hQR]
  exact Subset.antisymm (connectedComponentIn_subset _ _) (hconn.subset_connectedComponentIn hpQ subset_rfl)
end
end Mo510489
end

-- === MOD: Mo510489.BishopRootDiskBridge ===
section
namespace Mo510489
open Set Metric Complex
open scoped NNReal
open OMA.S_mo_510489
noncomputable section
private noncomputable abbrev e := Complex.orthonormalBasisOneI.repr
set_option maxHeartbeats 2000000 in
theorem rootExplicit_power₁₁ (X A : ℂ) (t : ℝ) (z : ℂ)
    (hd : (t:ℂ)*z+I ≠ 0) :
    ‖(t:ℂ)*z+I‖^2 - ‖(t:ℂ)*z+I-2*I*z‖^2 =
      4*(1/4-‖z-(1/2:ℂ)‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,show (2:ℂ).re = 2 by norm_num,
    show ((1/2:ℂ)).re = 1/2 by norm_num,show ((1/2:ℂ)).im = 0 by norm_num,
    show (2:ℂ).im = 0 by norm_num,sub_zero]
  ring
set_option maxHeartbeats 2000000 in
theorem rootExplicit_norm₁₁ (X A : ℂ) (t : ℝ) (z : ℂ)
    (hd : (t:ℂ)*z+I ≠ 0) :
    ‖rootExplicitComplex X A t z-X‖ =
      ‖A-X‖*(‖(t:ℂ)*z+I-2*I*z‖/‖(t:ℂ)*z+I‖) := by
  have he : rootExplicitComplex X A t z-X =
      (A-X)*(((t:ℂ)*z+I-2*I*z)/((t:ℂ)*z+I)) := by
    have hcancel (d : ℂ) (hd0 : d ≠ 0) :
        A-2*I*(A-X)*z/d-X = (A-X)*((d-2*I*z)/d) := by
      calc
        _ = ((A-X)*(d-2*I*z))/d := by
          apply (eq_div_iff hd0).mpr
          simp only [sub_mul, div_mul_cancel₀ _ hd0] <;> ring
        _ = _ := mul_div_assoc _ _ _
    rw [rootExplicit_eq_sub hd]
    exact hcancel _ hd
  rw [he,norm_mul,norm_div]
set_option maxHeartbeats 2000000 in
theorem rootExplicit_sphere₁₁ {X A : ℂ} (t : ℝ) {z : ℂ}
    (hz : z ∈ sphere (1/2:ℂ) (1/2)) :
    rootExplicitComplex X A t z ∈ sphere X ‖A-X‖ := by
  have hd := rootExplicit_den_ne t (mem_closedBall.mpr (mem_sphere.mp hz).le)
  have hn : ‖z-(1/2:ℂ)‖ = 1/2 := by simpa only [dist_eq_norm] using mem_sphere.mp hz
  have hp := rootExplicit_power₁₁ X A t z hd
  rw [hn] at hp
  have he : ‖(t:ℂ)*z+I-2*I*z‖ = ‖(t:ℂ)*z+I‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    nlinarith only [hp]
  rw [mem_sphere,dist_eq_norm,rootExplicit_norm₁₁ X A t z hd,he,div_self (norm_ne_zero_iff.mpr hd),mul_one]
set_option maxHeartbeats 2000000 in
theorem rootExplicit_disk_preimage₁₁ {X A w : ℂ} (hAX : A ≠ X) (t : ℝ)
    (hw : w ∈ ball X ‖A-X‖) :
    ∃ z ∈ ball (1/2:ℂ) (1/2), rootExplicitComplex X A t z = w := by
  have hwA : w ≠ A := by
    intro he
    rw [he,mem_ball,dist_eq_norm] at hw
    exact (lt_irrefl _ hw)
  let v := bishopMobius X A w
  have hv : 0 < v.im := (bishopMobius_im_pos_iff hwA).mpr (by simpa only [mem_ball,dist_eq_norm] using hw)
  let d := v+I-(t:ℂ)
  have hd : d ≠ 0 := by
    intro he
    have hi := congrArg Complex.im he
    simp only [d,Complex.sub_im,Complex.add_im,Complex.I_im,Complex.ofReal_im,sub_zero,Complex.zero_im] at hi
    linarith
  have hvi : v+I ≠ 0 := by
    intro he
    have hi := congrArg Complex.im he
    simp only [Complex.add_im,Complex.I_im,Complex.zero_im] at hi
    linarith
  let z := I/d
  have hzden : (t:ℂ)*z+I = I*(v+I)/d := by
    dsimp only [z]
    field_simp [hd] <;> dsimp [d] <;> ring
  have hzden' : (t:ℂ)*z+I ≠ 0 := by
    rw [hzden]
    exact div_ne_zero (mul_ne_zero Complex.I_ne_zero hvi) hd
  have he : rootExplicitComplex X A t z = w := by
    rw [rootExplicit_eq_sub hzden',hzden]
    calc
      _ = bishopMobiusInverse X A v := by
        dsimp only [z,bishopMobiusInverse]
        field_simp [hd,hvi,Complex.I_ne_zero] <;> ring
      _ = w := bishopMobiusInverse_bishopMobius hAX hwA
  have hn := rootExplicit_norm₁₁ X A t z hzden'
  rw [he] at hn
  have hR : 0 < ‖A-X‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hAX)
  have hratio : ‖(t:ℂ)*z+I-2*I*z‖/‖(t:ℂ)*z+I‖ < 1 := by
    apply (mul_lt_mul_iff_of_pos_left hR).mp
    rw [← hn,mul_one]
    simpa only [dist_eq_norm] using mem_ball.mp hw
  have hlt := (div_lt_one (norm_pos_iff.mpr hzden')).mp hratio
  have hsq := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hlt
  have hp := rootExplicit_power₁₁ X A t z hzden'
  have hzsq : ‖z-(1/2:ℂ)‖^2 < (1/2:ℝ)^2 := by nlinarith only [hp,hsq]
  exact ⟨z,by rw [mem_ball,dist_eq_norm]; exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp hzsq,he⟩
set_option maxHeartbeats 2000000 in
theorem rootExplicit_injOn₁₁ {X A : ℂ} (hAX : A ≠ X) (t : ℝ) :
    InjOn (rootExplicitComplex X A t) (closedBall (1/2:ℂ) (1/2)) := by
  intro z hz w hw he
  have hd := rootExplicit_den_ne t hz
  have hd' := rootExplicit_den_ne t hw
  simp only [rootExplicitComplex] at he
  have h := (div_eq_div_iff hd hd').mp he
  have heq : (2*(A-X))*(z-w)=0 := by
    linear_combination h + 2*(A-X)*(z-w)*(Complex.I_sq : I^2 = -1)
  exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hAX)))
set_option maxHeartbeats 2000000 in
theorem rootLens_vertical_mem₁₁ {c u v : ℝ} (hc : 0 < c) (hu : u ∈ Ioo (0:ℝ) 1) :
    e (⟨u,v⟩:ℂ) ∈ rootLens c ↔ |v| < circularCapHeight c u := by
  have hp : 0 < circularCapHeight c u := by
    unfold circularCapHeight
    have hpos := mul_pos hu.1 (sub_pos.mpr hu.2)
    nlinarith [Real.sq_sqrt (show 0 ≤ c^2+u*(1-u) by positivity),Real.sqrt_nonneg (c^2+u*(1-u))]
  constructor
  · rintro ⟨s,hs,a,ha,he⟩
    change e (⟨s,-circularCapHeight c s+a*(circularCapHeight c s- -circularCapHeight c s)⟩:ℂ) = e (⟨u,v⟩:ℂ) at he
    have h := e.injective he
    have hsu : s=u := congrArg Complex.re h
    have hv : -circularCapHeight c s+a*(circularCapHeight c s- -circularCapHeight c s) = v := congrArg Complex.im h
    rw [hsu] at hv
    exact abs_lt.mpr ⟨by nlinarith [mul_pos ha.1 hp],by nlinarith [mul_pos (sub_pos.mpr ha.2) hp]⟩
  · intro hv
    have h := abs_lt.mp hv
    let a := (v+circularCapHeight c u)/(2*circularCapHeight c u)
    have hd : 0 < 2*circularCapHeight c u := by positivity
    refine ⟨u,hu,a,⟨div_pos (by linarith [h.1]) hd,?_⟩,?_⟩
    · dsimp only [a]
      exact (div_lt_one hd).mpr (by linarith [h.2])
    · apply congrArg e
      refine Complex.ext ?_ ?_
      · rfl
      · change -circularCapHeight c u+a*(circularCapHeight c u- -circularCapHeight c u) = v
        dsimp only [a]
        field_simp [hp.ne'] <;> ring
set_option maxHeartbeats 2000000 in
theorem rootReference_outer_bridge₁₁ {c : ℝ} (hc : 0 < c) {z : ℂ}
    (hz : z ∈ ball (1/2:ℂ) (1/2)) (hL : e z ∉ rootLens c)
    (hcut : ∀ u : Bool, e z ∉ cutInterior (rootLensArc c u)) :
    ∃ E : Set ℂ, IsPreconnected E ∧ z ∈ E ∧ E ⊆ closedBall (1/2:ℂ) (1/2) ∧
      (∀ w ∈ E, w.re ∈ Ioo (0:ℝ) 1 ∧ circularCapHeight c w.re < |w.im|) ∧
      ∃ p ∈ E, p ∈ sphere (1/2:ℂ) (1/2) := by
  let u := z.re
  let v := z.im
  have hn : ‖z-(1/2:ℂ)‖ < 1/2 := by simpa only [mem_ball,dist_eq_norm] using hz
  have hsq := (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)).mpr hn
  rw [Complex.sq_norm,Complex.normSq_apply] at hsq
  simp only [Complex.sub_re,Complex.sub_im,show ((1/2:ℂ)).re = 1/2 by norm_num,
    show ((1/2:ℂ)).im = 0 by norm_num,sub_zero] at hsq
  have hu : u ∈ Ioo (0:ℝ) 1 := by
    change 0 < z.re ∧ z.re < 1
    constructor <;> nlinarith [sq_nonneg z.im,sq_nonneg z.re,sq_nonneg (z.re-1)]
  let H := circularCapHeight c u
  have hH : 0 < H := by
    dsimp [H,circularCapHeight]
    have hpos := mul_pos hu.1 (sub_pos.mpr hu.2)
    nlinarith [Real.sq_sqrt (show 0 ≤ c^2+u*(1-u) by positivity),Real.sqrt_nonneg (c^2+u*(1-u))]
  have hv : H ≤ |v| := le_of_not_gt (fun h => hL ((rootLens_vertical_mem₁₁ hc hu).mpr h))
  have hv' : H < |v| := by
    refine lt_of_le_of_ne hv ?_
    intro he
    by_cases hv0 : 0 ≤ v
    · rw [abs_of_nonneg hv0] at he
      apply hcut true
      refine ⟨u,hu,?_⟩
      change e (⟨u,H⟩:ℂ) = e z
      apply congrArg e
      exact Complex.ext (show u = z.re from rfl) (show H = z.im from he)
    · rw [abs_of_neg (lt_of_not_ge hv0)] at he
      apply hcut false
      refine ⟨u,hu,?_⟩
      change e (⟨u,-H⟩:ℂ) = e z
      apply congrArg e
      refine Complex.ext ?_ ?_
      · rfl
      · change -H = v
        linarith only [he]
  let r := Real.sqrt (u*(1-u))
  have hr : 0 < r := Real.sqrt_pos.2 (mul_pos hu.1 (sub_pos.mpr hu.2))
  have hrsq : r^2 = u*(1-u) := Real.sq_sqrt (mul_nonneg hu.1.le (sub_nonneg.mpr hu.2.le))
  have hvsq : v^2 < r^2 := by dsimp only [v,u] at hrsq ⊢; nlinarith only [hsq,hrsq]
  have hvr : |v| < r := (sq_lt_sq₀ (abs_nonneg _) hr.le).mp (by simpa only [sq_abs] using hvsq)
  let k : ℝ := if 0 ≤ v then 1 else -1
  have hk : |k| = 1 := by by_cases h : 0 ≤ v <;> simp [k,h]
  have hkv : k*|v|=v := by
    by_cases h : 0 ≤ v
    · simp [k,h,abs_of_nonneg h]
    · simp [k,h,abs_of_neg (lt_of_not_ge h)]
  let f (s : ℝ) : ℂ := ⟨u,k*s⟩
  let E := f '' Icc |v| r
  have hf : Continuous f := by
    exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk (continuous_const.mul continuous_id))
  have hfa (s : ℝ) (hs : s ∈ Icc |v| r) : |(f s).im| = s := by
    change |k*s|=s
    rw [abs_mul,hk,one_mul,abs_of_nonneg ((abs_nonneg _).trans hs.1)]
  have hnorm (s : ℝ) : ‖f s-(1/2:ℂ)‖^2 = (u-1/2)^2+(k*s)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [f,Complex.sub_re,Complex.sub_im,show ((1/2:ℂ)).re = 1/2 by norm_num,
      show ((1/2:ℂ)).im = 0 by norm_num,sub_zero]
    ring
  have hfz : f |v| = z := by
    refine Complex.ext ?_ ?_
    · rfl
    · exact hkv
  refine ⟨E,isPreconnected_Icc.image f hf.continuousOn,⟨|v|,⟨le_rfl,hvr.le⟩,hfz⟩,?_,?_,f r,⟨r,⟨hvr.le,le_rfl⟩,rfl⟩,?_⟩
  · rintro _ ⟨s,hs,rfl⟩
    rw [mem_closedBall,dist_eq_norm]
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)).mp
    rw [hnorm]
    have hksq : (k*s)^2 = s^2 := by
      calc (k*s)^2 = |k*s|^2 := (sq_abs _).symm
        _ = s^2 := congrArg (fun x : ℝ => x^2) (hfa s hs)
    have hss := (sq_le_sq₀ ((abs_nonneg v).trans hs.1) hr.le).mpr hs.2
    rw [hksq]
    nlinarith only [hss,hrsq]
  · rintro _ ⟨s,hs,rfl⟩
    refine ⟨hu,?_⟩
    change H < |(f s).im|
    rw [hfa s hs]
    exact hv'.trans_le hs.1
  · rw [mem_sphere,dist_eq_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)).mp
    rw [hnorm]
    have hksq : (k*r)^2 = r^2 := by
      calc (k*r)^2 = |k*r|^2 := (sq_abs _).symm
        _ = r^2 := congrArg (fun x : ℝ => x^2) (hfa r ⟨hvr.le,le_rfl⟩)
    rw [hksq]
    nlinarith only [hrsq]
end
end Mo510489
end

-- === MOD: Mo510489.BishopRootGlobalSides ===
section
namespace Mo510489
open Set Metric Complex
open scoped NNReal
open OMA.S_mo_510489
noncomputable section
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
set_option maxHeartbeats 2000000 in
theorem rootPhysical_outer_bridge₁₁ {x A B : Plane} {D : ℝ≥0} {t : ℝ}
    (hpoly : JordanPolygon P)
    (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hr : 0 < clearance P x) (hA : A ∈ medialContacts P x)
    (hpair : medialContacts P x = {A,B})
    (H : IsRootLensComponentFor P (Real.tan α/2) x A B D
      (fractionalLinearPlane (e.symm A*t-2*I*(e.symm A-e.symm x)) (e.symm A*I) t I))
    {w : Plane} (hw : w ∈ ball x (clearance P x)) :
    let c := Real.tan α/2
    let M := fractionalLinearPlane (e.symm A*t-2*I*(e.symm A-e.symm x)) (e.symm A*I) t I
    w ∉ M '' rootLens c → w ∉ cutUnion (rootLensCuts M c) →
    ∃ E : Set Plane, IsPreconnected E ∧ w ∈ E ∧ E ⊆ remainder P (rootLensCuts M c) ∧
      ∃ p ∈ E, p ∈ sphere x (clearance P x) ∩ P := by
  intro c M hW hcuts
  let X := e.symm x
  let A' := e.symm A
  let F (z : ℂ) := e (rootExplicitComplex X A' t z)
  have hnorm : ‖A'-X‖ = clearance P x := chart_norm_radius₂ hA.2
  have hnorm_pos : 0 < ‖A'-X‖ := by rw [hnorm]; exact hr
  have hAX : A' ≠ X := sub_ne_zero.mp (norm_ne_zero_iff.mp hnorm_pos.ne')
  have hw' : e.symm w ∈ ball X ‖A'-X‖ := by
    rw [mem_ball,hnorm]
    change dist (e.symm w) (e.symm x) < clearance P x
    rw [e.symm.isometry.dist_eq]
    exact mem_ball.mp hw
  obtain ⟨z,hz,hzw⟩ := rootExplicit_disk_preimage₁₁ hAX t hw'
  have hFM (v : ℂ) : F v = M (e v) := by simp only [F,M,X,A',fractionalLinearPlane,rootExplicitComplex,e.symm_apply_apply]
  have hFw : F z = w := by dsimp only [F]; rw [hzw,e.apply_symm_apply]
  have hzL : e z ∉ rootLens c := by
    intro h
    exact hW ⟨e z,h,(hFM z).symm.trans hFw⟩
  have hzC (u : Bool) : e z ∉ cutInterior (rootLensArc c u) := by
    rintro ⟨s,hs,he⟩
    exact hcuts (mem_iUnion₂.mpr ⟨M ∘ rootLensArc c u,mem_range_self u,
      ⟨s,hs,by change M (rootLensArc c u s)=w; rw [he,← hFM,hFw]⟩⟩)
  have hc : 0 < c := div_pos (Real.tan_pos_of_pos_of_lt_pi_div_two hα hαπ) (by norm_num)
  obtain ⟨S,hS,hzS,hSD,hsh,p,hpS,hps⟩ := rootReference_outer_bridge₁₁ hc hz hzL hzC
  have hFc : ContinuousOn F (closedBall (1/2:ℂ) (1/2)) := by
    change ContinuousOn (fun z => e (rootExplicitComplex X A' t z)) _
    apply e.continuous.comp_continuousOn
    unfold rootExplicitComplex
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro v hv; exact rootExplicit_den_ne t hv
  have hFi : InjOn F (closedBall (1/2:ℂ) (1/2)) := by
    intro v hv u hu he
    exact rootExplicit_injOn₁₁ hAX t hv hu (e.injective he)
  have hFs (v : ℂ) (hv : v ∈ sphere (1/2:ℂ) (1/2)) : F v ∈ sphere x (clearance P x) := by
    have hh := rootExplicit_sphere₁₁ (X := X) (A := A') t hv
    rw [mem_sphere,hnorm] at hh
    rw [mem_sphere,← e.symm.isometry.dist_eq]
    simpa only [F,e.symm_apply_apply,X] using hh
  have hF0 : F 0 = A := by
    rw [hFM]
    have he := (H.1 true).2.1
    have h0 : rootLensArc (Real.tan α / 2) true 0 = 0 := (rootLensArc_start_end hc true).1
    simpa only [Function.comp_apply, h0, map_zero, M] using he
  have hF1 : F 1 = B := by
    rw [hFM]
    have he := (H.1 true).2.2
    have h1 : rootLensArc (Real.tan α / 2) true 1 = e (1:ℂ) := (rootLensArc_start_end hc true).2
    simpa only [Function.comp_apply, h1, M] using he
  have hzero : (0:ℂ) ∈ closedBall (1/2:ℂ) (1/2) := by
    have hh := rootLensArc_mem_closedDisk hc true (t := 0) (by norm_num [interval] : (0:ℝ) ∈ interval)
    rw [(rootLensArc_start_end hc true).1] at hh
    rw [mem_closedBall,← e.isometry.dist_eq,map_zero]
    exact mem_closedBall.mp hh
  have hone : (1:ℂ) ∈ closedBall (1/2:ℂ) (1/2) := by
    have hh := rootLensArc_mem_closedDisk hc true (t := 1) (by norm_num [interval] : (1:ℝ) ∈ interval)
    rw [(rootLensArc_start_end hc true).2] at hh
    rw [mem_closedBall,← e.isometry.dist_eq]
    exact mem_closedBall.mp hh
  have hFP (v : ℂ) (hv : v ∈ S) : F v ∈ P := by
    by_cases hi : v ∈ ball (1/2:ℂ) (1/2)
    · apply ball_clearance_subset P x
      have hh := rootExplicit_mem_ball hAX t hi
      rw [mem_ball,hnorm] at hh
      rw [mem_ball,← e.symm.isometry.dist_eq]
      simpa only [F,e.symm_apply_apply,X] using hh
    · have hs : v ∈ sphere (1/2:ℂ) (1/2) := mem_sphere.mpr (le_antisymm (mem_closedBall.mp (hSD hv)) (le_of_not_gt hi))
      have hfree : F v ∉ medialContacts P x := by
        rw [hpair]
        simp only [mem_insert_iff,mem_singleton_iff]
        rintro (he|he)
        · have h := hFi (hSD hv) hzero (he.trans hF0.symm)
          exact (hsh v hv).1.1.ne' (by simp [h])
        · have he' : F v = B := he
          have h := hFi (hSD hv) hone (he'.trans hF1.symm)
          exact (hsh v hv).1.2.ne (by simp [h])
      exact ((sphere_inter_eq_sdiff_medialContacts hpoly.1 hr).symm ▸ (show F v ∈ sphere x (clearance P x) \ medialContacts P x from ⟨hFs v hs,hfree⟩)).2
  refine ⟨F '' S,hS.image F (hFc.mono hSD),⟨z,hzS,hFw⟩,?_,F p,mem_image_of_mem F hpS,hFs p hps,hFP p hpS⟩
  rintro _ ⟨v,hv,rfl⟩
  refine ⟨hFP v hv,?_⟩
  intro h
  obtain ⟨γ,hγ,s,hs,he⟩ := mem_iUnion₂.mp h
  obtain ⟨u,rfl⟩ := hγ
  let q := e.symm (rootLensArc c u s)
  have hq : q ∈ closedBall (1/2:ℂ) (1/2) := by
    rw [mem_closedBall,← e.isometry.dist_eq]
    simpa only [q,e.apply_symm_apply] using mem_closedBall.mp (rootLensArc_mem_closedDisk hc u (mem_Icc_of_Ioo hs))
  have he' : F q = F v := by
    rw [hFM]
    change M (e (e.symm (rootLensArc c u s))) = F v
    rw [e.apply_symm_apply]
    exact he
  have hqv := hFi hq (hSD hv) he'
  have hbad := (hsh v hv).2
  rw [← hqv] at hbad
  have hqre : q.re = s := by simp [q,rootLensArc]
  have hqim : |q.im| = circularCapHeight c s := by
    have hh : 0 ≤ circularCapHeight c s := capHeight_nonneg₅ hc (mem_Icc_of_Ioo hs)
    cases u <;> simp [q,rootLensArc,abs_of_nonneg hh]
  rw [hqre,hqim] at hbad
  exact (lt_irrefl _) hbad
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.rootBranch_protected₁₁
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hα : 0 < α) (hαπ : α < Real.pi/2)
    {A B : Plane} (hAB : A ≠ B) (hpair : medialContacts P T.root.val = {A,B}) {D : ℝ≥0} {t : ℝ}
    (H : IsRootLensComponentFor P (Real.tan α/2) T.root.val A B D
      (fractionalLinearPlane (e.symm A*t-2*I*(e.symm A-e.symm T.root.val)) (e.symm A*I) t I))
    {z : T.StopNode} {σ : Curve} (L : SignedGapChart₂ hp hproper T.root.property z.property α σ) :
    let c := Real.tan α/2
    let M := fractionalLinearPlane (e.symm A*t-2*I*(e.symm A-e.symm T.root.val)) (e.symm A*I) t I
    Disjoint (M '' rootLens c ∪ cutUnion (rootLensCuts M c)) (L.toOpenCutSide hα hαπ).outward := by
  intro c M
  have hA : A ∈ medialContacts P T.root.val := by rw [hpair]; simp
  have hB : B ∈ medialContacts P T.root.val := by rw [hpair]; simp
  have hAs : A ≠ L.pole := fun he => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) hA.1 (he.symm ▸ L.pole_mem.2)
  have hBs : B ≠ L.pole := fun he => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) hB.1 (he.symm ▸ L.pole_mem.2)
  have hr := clearance_pos hp.1 hproper T.root.property.1
  have ho := root_contact_order₃ hr L.pole_mem.1 hAs hBs hAB hpair L.contact_image
  exact L.protected_disjoint (rootLens_actual_protected_barrier hα hαπ L.ab hA hB hr L.pole_mem.1 hAs hBs ho H)
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.rootBranch_sides_disjoint₁₁
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hα : 0 < α) (hαπ : α < Real.pi/2)
    {A B : Plane} (hAB : A ≠ B) (hpair : medialContacts P T.root.val = {A,B}) {D : ℝ≥0} {t : ℝ}
    (H : IsRootLensComponentFor P (Real.tan α/2) T.root.val A B D
      (fractionalLinearPlane (e.symm A*t-2*I*(e.symm A-e.symm T.root.val)) (e.symm A*I) t I))
    {z y : T.StopNode} (hd : y.val ∉ connectedComponentIn (medialAxis P \ {T.root.val}) z.val)
    (u v : Bool)
    (L : SignedGapChart₂ hp hproper T.root.property z.property α
      (fractionalLinearPlane (e.symm A*t-2*I*(e.symm A-e.symm T.root.val)) (e.symm A*I) t I ∘ rootLensArc (Real.tan α/2) u))
    (N : SignedGapChart₂ hp hproper T.root.property y.property α
      (fractionalLinearPlane (e.symm A*t-2*I*(e.symm A-e.symm T.root.val)) (e.symm A*I) t I ∘ rootLensArc (Real.tan α/2) v)) :
    Disjoint (L.toOpenCutSide hα hαπ).outward (N.toOpenCutSide hα hαπ).outward := by
  let c := Real.tan α/2
  let M := fractionalLinearPlane (e.symm A*t-2*I*(e.symm A-e.symm T.root.val)) (e.symm A*I) t I
  let W := L.toOpenCutSide hα hαπ
  let V := N.toOpenCutSide hα hαπ
  have hcut : ∀ p ∈ V.outward, p ∉ cutInterior (M ∘ rootLensArc c u) := by
    intro p hpV hpC
    exact disjoint_left.mp (T.rootBranch_protected₁₁ hα hαπ hAB hpair H N)
      (Or.inr (mem_iUnion₂.mpr ⟨_,mem_range_self u,hpC⟩)) hpV
  have hsub : V.outward ⊆ P \ cutInterior (M ∘ rootLensArc c u) := by
    intro p hpV
    have hpP : p ∈ P \ cutInterior (M ∘ rootLensArc c v) := V.partition ▸ Or.inl hpV
    exact ⟨hpP.1,hcut p hpV⟩
  obtain ⟨s,hs⟩ := (nearArc_component_data₂ hp T.root.property y.property hproper).1
  have hsV : s ∈ V.outward := N.nearArc_subset_outward hs
  have hsfree := (nearArc_component_data₂ hp T.root.property y.property hproper).2.2 hs
  have hsW : s ∉ W.outward := by
    intro h
    change s ∈ actualSignedOutward P T.root.val z.val L.pole L.a L.b α at h
    rcases h with h|h
    · exact (mem_ball.mp h.1.2).ne (mem_sphere.mp hsfree.1)
    · exact disjoint_left.mp (hp.spokeComponents_disjoint_of_medial₂ hproper T.root.property z.property y.property hd)
        h.2 ((hp.mem_medialNearArc_iff_spokeComponent T.root.property y.property hproper hsfree).mp hs)
  have hsOther : s ∈ W.other := by
    have hh : s ∈ W.outward ∪ W.other := W.partition.symm ▸ hsub hsV
    exact hh.resolve_left hsW
  have hvOther := preconnected_subset_of_open_partition₂ V.outward_connected W.other_open W.outward_open
    W.separated.symm ((union_comm _ _).trans W.partition) hsub ⟨s,hsV,hsOther⟩
  exact W.separated.mono_right hvOther
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.rootBranch_cover₁₁
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hα : 0 < α) (hαπ : α < Real.pi/2)
    {A B : Plane} (hAB : A ≠ B) (hpair : medialContacts P T.root.val = {A,B}) {D : ℝ≥0} {t : ℝ}
    (H : IsRootLensComponentFor P (Real.tan α/2) T.root.val A B D
      (fractionalLinearPlane (e.symm A*t-2*I*(e.symm A-e.symm T.root.val)) (e.symm A*I) t I)) :
    let c := Real.tan α/2
    let M := fractionalLinearPlane (e.symm A*t-2*I*(e.symm A-e.symm T.root.val)) (e.symm A*I) t I
    ∀ w ∈ remainder P (rootLensCuts M c), w ∉ M '' rootLens c →
    ∃ z : T.StopNode, ∃ u : Bool, ∃ L : SignedGapChart₂ hp hproper T.root.property z.property α (M ∘ rootLensArc c u),
      L.pole = T.pole T.root (medialBranchOf z) ∧ w ∈ (L.toOpenCutSide hα hαπ).outward := by
  intro c M w hw hWL
  have houter (p : Plane) (hpP : p ∈ P) (hpout : p ∉ ball T.root.val (clearance P T.root.val)) :
      ∃ z : T.StopNode, ∃ u : Bool, ∃ L : SignedGapChart₂ hp hproper T.root.property z.property α (M ∘ rootLensArc c u),
        L.pole = T.pole T.root (medialBranchOf z) ∧ p ∈ (L.toOpenCutSide hα hαπ).outward := by
    have hpD : p ∈ (⋃ x ∈ medialAxis P, ball x (clearance P x)) := hp.iUnion_medialDisks.symm ▸ hpP
    obtain ⟨x,hx,hpx⟩ := mem_iUnion₂.mp hpD
    have hne : x ≠ T.root.val := fun he => hpout (he ▸ hpx)
    let z : T.StopNode := ⟨x,hx,hne⟩
    obtain ⟨u,L,hL⟩ := T.exists_root_branch_chart₁₀ hα hαπ hAB hpair H z
    exact ⟨z,u,L,hL,(L.outer_disk_outward_iff₇ hα hαπ z.property hpx hpout).mpr (mem_connectedComponentIn z.property)⟩
  by_cases hb : w ∈ ball T.root.val (clearance P T.root.val)
  · have hA : A ∈ medialContacts P T.root.val := by rw [hpair]; simp
    obtain ⟨E,hE,hwE,hER,p,hpE,hpS,hpP⟩ := rootPhysical_outer_bridge₁₁ hp hα hαπ
      (clearance_pos hp.1 hproper T.root.property.1) hA hpair H hb hWL hw.2
    obtain ⟨z,u,L,hL,hpW⟩ := houter p hpP (fun h => (mem_ball.mp h).ne (mem_sphere.mp hpS))
    let W := L.toOpenCutSide hα hαπ
    have hsub : E ⊆ P \ cutInterior (M ∘ rootLensArc c u) := by
      intro v hv
      exact ⟨(hER hv).1,fun h => (hER hv).2 (mem_iUnion₂.mpr ⟨_,mem_range_self u,h⟩)⟩
    exact ⟨z,u,L,hL,preconnected_subset_of_open_partition₂ hE W.outward_open W.other_open W.separated
      W.partition hsub ⟨p,hpE,hpW⟩ hwE⟩
  · exact houter w hw.1 hb
end
end Mo510489
end

-- === MOD: Mo510489.BishopRootRemainder ===
section
namespace Mo510489
open Set Metric Complex
open scoped NNReal
open OMA.S_mo_510489
noncomputable section
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.rootBranch_shell_subset_remainder₁₁
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2) (hgap : hi ≤ Real.sin α)
    {A B : Plane} (hAB : A ≠ B) (hpair : medialContacts P T.root.val = {A,B}) {D : ℝ≥0} {t : ℝ}
    (H : IsRootLensComponentFor P (Real.tan α/2) T.root.val A B D
      (fractionalLinearPlane (e.symm A*t-2*I*(e.symm A-e.symm T.root.val)) (e.symm A*I) t I))
    {z : T.StopNode} (u : Bool)
    (L : SignedGapChart₂ hp hproper T.root.property z.property α
      (fractionalLinearPlane (e.symm A*t-2*I*(e.symm A-e.symm T.root.val)) (e.symm A*I) t I ∘ rootLensArc (Real.tan α/2) u)) :
    let c := Real.tan α/2
    let M := fractionalLinearPlane (e.symm A*t-2*I*(e.symm A-e.symm T.root.val)) (e.symm A*I) t I
    T.rootBranchShell₁₀ hα hαπ L ⊆ remainder P (rootLensCuts M c ∪ T.positiveCuts) := by
  intro c M
  let Q := T.rootBranchShell₁₀ hα hαπ L
  let W := L.toOpenCutSide hα hαπ
  let S := T.actualStopSideCertificate₃ hlo hhi hα hαπ hgap
  have hQW : Q ⊆ W.outward := fun _ h => h.1
  have hfirst (y : T.StopNode) (hy : y.val ∈ medialStopLevel T.child T.root.val 1) :
      Disjoint Q (S.side y) ∧ ∀ τ ∈ T.cuts y, Disjoint Q (cutInterior τ) := by
    have hyc : y.val ∈ T.child T.root.val := by rwa [medialStopLevel_one₃] at hy
    have hya := T.first_child_active₁₀ hyc
    by_cases hbranch : y.val ∈ connectedComponentIn (medialAxis P \ {T.root.val}) z.val
    · let i : T.RootBranchChild₁₀ z := ⟨y,hyc,hbranch⟩
      let N := T.rootBranchChildNode₁₀ hα hαπ i
      have havoid (p : Plane) (hpQ : p ∈ Q) : p ∉ (N.chart.toOpenCutSide hα hαπ).outward ∪ cutInterior N.σ := by
        intro he
        exact hpQ.2 (mem_iUnion.mpr ⟨i,he⟩)
      constructor
      · apply disjoint_left.mpr
        intro p hpQ hpS
        change p ∈ T.actualSide₃ hα hαπ y at hpS
        rw [T.actualSide_active₃ hα hαπ hya] at hpS
        exact havoid p hpQ (Or.inl hpS)
      · intro τ hτ
        obtain ⟨κ,_,huniq⟩ := T.unique_cut_at_active hya
        rw [(huniq τ hτ).trans (huniq N.σ N.σmem).symm]
        exact disjoint_left.mpr (fun p hpQ hpC => havoid p hpQ (Or.inr hpC))
    · obtain ⟨v,N,hN⟩ := T.exists_root_branch_chart₁₀ hα hαπ hAB hpair H y
      let i : T.RootBranchChild₁₀ y := ⟨y,hyc,mem_connectedComponentIn y.property⟩
      have hdis := T.rootBranch_sides_disjoint₁₁ hα hαπ hAB hpair H hbranch u v L N
      have hnest := T.rootBranch_edge_nested₁₀ N hN (H.1 v).1 i hlo hhi hα hαπ hgap
      have hcuts := (T.rootBranch_edge_geometry₁₀ N hN i hlo hhi hα hαπ hgap).2
      exact ⟨hdis.mono hQW hnest,fun τ hτ => hdis.mono hQW (hcuts τ hτ)⟩
  have hpositive := S.avoid_positiveCuts Q hfirst
  have hroot := T.rootBranch_protected₁₁ hα hαπ hAB hpair H L
  intro p hpQ
  have hpP : p ∈ P \ cutInterior (M ∘ rootLensArc c u) := W.partition ▸ Or.inl (hQW hpQ)
  refine ⟨hpP.1,?_⟩
  intro h
  obtain ⟨γ,hγ,hpγ⟩ := mem_iUnion₂.mp h
  rcases hγ with hγ|hγ
  · exact disjoint_left.mp hroot (Or.inr (mem_iUnion₂.mpr ⟨γ,hγ,hpγ⟩)) (hQW hpQ)
  · exact disjoint_left.mp (hpositive γ hγ) hpQ hpγ
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.rootBranch_remainder_covered₁₁
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hα : 0 < α) (hαπ : α < Real.pi/2)
    {A B : Plane} (hAB : A ≠ B) (hpair : medialContacts P T.root.val = {A,B}) {D : ℝ≥0} {t : ℝ}
    (H : IsRootLensComponentFor P (Real.tan α/2) T.root.val A B D
      (fractionalLinearPlane (e.symm A*t-2*I*(e.symm A-e.symm T.root.val)) (e.symm A*I) t I)) :
    let c := Real.tan α/2
    let M := fractionalLinearPlane (e.symm A*t-2*I*(e.symm A-e.symm T.root.val)) (e.symm A*I) t I
    ∀ p ∈ remainder P (rootLensCuts M c ∪ T.positiveCuts), p ∉ M '' rootLens c →
      (¬ ∃ x ∈ activeStopCenters P T.child T.root.val, p ∈ T.actualSide₃ hα hαπ x) →
      ∃ z : T.StopNode, ∃ u : Bool, ∃ L : SignedGapChart₂ hp hproper T.root.property z.property α (M ∘ rootLensArc c u),
        L.pole = T.pole T.root (medialBranchOf z) ∧ p ∈ T.rootBranchShell₁₀ hα hαπ L := by
  intro c M p hpR hn hpos
  have hpR₀ : p ∈ remainder P (rootLensCuts M c) := ⟨hpR.1,fun h => by
    obtain ⟨γ,hγ,hpγ⟩ := mem_iUnion₂.mp h
    exact hpR.2 (mem_iUnion₂.mpr ⟨γ,Or.inl hγ,hpγ⟩)⟩
  obtain ⟨z,u,L,hL,hpW⟩ := T.rootBranch_cover₁₁ hα hαπ hAB hpair H p hpR₀ hn
  refine ⟨z,u,L,hL,hpW,?_⟩
  intro h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  let N := T.rootBranchChildNode₁₀ hα hαπ i
  have hia := T.first_child_active₁₀ i.property.1
  rcases hi with hi|hi
  · apply hpos
    refine ⟨i.val,hia,?_⟩
    rw [T.actualSide_active₃ hα hαπ hia]
    exact hi
  · exact hpR.2 (mem_iUnion₂.mpr ⟨N.σ,Or.inr (mem_iUnion₂.mpr ⟨i.val,hia,N.σmem⟩),hi⟩)
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.nonlens_remainder_crescent₁₁
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) (hsmall : 2*α < Real.pi/2)
    {η : ℝ} (hη : 0 < η) (hηlo : η ≤ Real.arcsin lo) (hηα : η < α)
    (K : ℝ≥0) (hK₁ : 1 ≤ K) (hK₂ : 1/Real.cos (2*α) ≤ (K:ℝ))
    (hK₃ : (2*capAngleParameter₅ α)⁻¹ ≤ (K:ℝ))
    {A B : Plane} (hAB : A ≠ B) (hpair : medialContacts P T.root.val = {A,B}) {D : ℝ≥0} {t : ℝ}
    (H : IsRootLensComponentFor P (Real.tan α/2) T.root.val A B D
      (fractionalLinearPlane (e.symm A*t-2*I*(e.symm A-e.symm T.root.val)) (e.symm A*I) t I)) :
    let c := Real.tan α/2
    let M := fractionalLinearPlane (e.symm A*t-2*I*(e.symm A-e.symm T.root.val)) (e.symm A*I) t I
    let R := remainder P (rootLensCuts M c ∪ T.positiveCuts)
    ∀ p ∈ R, p ∉ M '' rootLens c →
      HasCircularCrescentChart (capAngleParameter₅ α) (capAngleParameter₅ (α-η)) K (connectedComponentIn R p) := by
  intro c M R p hpR hn
  by_cases hpos : ∃ x ∈ activeStopCenters P T.child T.root.val, p ∈ T.actualSide₃ hα hαπ x
  · exact T.positive_remainder_crescent₉ hlo hhi hα hαπ hgap hsmall hη hηlo hηα K hK₁ hK₂ hK₃ hAB hpair H p hpR hpos
  · obtain ⟨z,u,L,hL,hpQ⟩ := T.rootBranch_remainder_covered₁₁ hα hαπ hAB hpair H p hpR hn hpos
    let Q := T.rootBranchShell₁₀ hα hαπ L
    have hQR : Q ⊆ R := T.rootBranch_shell_subset_remainder₁₁ hlo hhi hα hαπ hgap hAB hpair H u L
    have hchart := T.rootBranch_has_crescent₁₀ hlo hhi hα hαπ hgap hsmall hη hηlo hηα L hL K hK₁ hK₂ hK₃
    obtain ⟨D',_,hmodel⟩ := exists_rootBranch_disk_models₁₀ hα hαπ hη hηα K
    obtain ⟨F,l,k,_,_,_,_,_,hF⟩ := hmodel Q (hp.2.1.subset (hQR.trans (fun _ h => h.1))) hchart
    have hR₀ : R ⊆ P \ cutInterior (M ∘ rootLensArc c u) := by
      intro q hq
      exact ⟨hq.1,fun h => hq.2 (mem_iUnion₂.mpr ⟨_,Or.inl (mem_range_self u),h⟩)⟩
    have hRi (i : T.RootBranchChild₁₀ z) : R ⊆ P \ cutInterior (T.rootBranchChildNode₁₀ hα hαπ i).σ := by
      intro q hq
      exact ⟨hq.1,fun h => hq.2 (mem_iUnion₂.mpr ⟨_,Or.inr (mem_iUnion₂.mpr ⟨i.val,T.first_child_active₁₀ i.property.1,
        (T.rootBranchChildNode₁₀ hα hαπ i).σmem⟩),h⟩)⟩
    have he := T.rootBranch_component_of_model₁₀ hα hαπ L hR₀ hRi hQR ⟨F,hF⟩ hpQ
    rw [he]
    exact hchart
end
end Mo510489
end

-- === MOD: Mo510489.BishopFinalAssembly ===
section
namespace Mo510489
open Set Metric Complex
open scoped NNReal
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000 in
theorem polygon_disk_models₁₁ {lo hi α η : ℝ}
    (hlo : 0 < lo) (hlh : lo < hi) (hhi : hi ≤ 1/2)
    (hα : 0 < α) (hαπ : α < Real.pi/2) (hgap : hi ≤ Real.sin α)
    (hsmall : 2*α < Real.pi/2)
    (hη : 0 < η) (hηlo : η ≤ Real.arcsin lo) (hηα : η < α)
    (K : ℝ≥0) (hK₁ : 1 ≤ K) (hK₂ : 1/Real.cos (2*α) ≤ (K:ℝ))
    (hK₃ : (2*capAngleParameter₅ α)⁻¹ ≤ (K:ℝ)) :
    ∃ D : ℝ≥0, 1 ≤ D ∧ ∀ P : Set Plane, JordanPolygon P → ∃ C : Set Curve,
      (∀ γ ∈ C, IsCrosscut P γ ∧ Nonempty (NormalizedCut P γ (Real.pi^2/(2*α)) (Real.sin α))) ∧
      (∀ γ ∈ C, ∀ τ ∈ C, γ ≠ τ → Disjoint (cutInterior γ) (cutInterior τ)) ∧
      LocallyFinite (fun γ : C => (Subtype.val : P → Plane) ⁻¹' cutInterior γ.val) ∧
      ∀ p ∈ remainder P C, ∃ (F : Plane ≃ₜ Plane) (l k : ℝ≥0), 0 < l ∧ 0 < k ∧
        LipschitzWith l F ∧ LipschitzWith k F.symm ∧ l*k ≤ D ∧
        F '' ball 0 1 = connectedComponentIn (remainder P C) p := by
  obtain ⟨D₀,_,hroot⟩ := exists_normalized_compatible_root_family₄ hα hαπ
  obtain ⟨D₁,_,hcrescent⟩ := exists_rootBranch_disk_models₁₀ hα hαπ hη hηα K
  let D := max 1 (max D₀ D₁)
  have hD₀ : D₀ ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hD₁ : D₁ ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨D,le_max_left _ _,?_⟩
  intro P hp
  have hproper : P ≠ univ := fun h => hp.2.1.isCompact_closure.ne_univ (by rw [h,closure_univ])
  obtain ⟨T⟩ := hp.exists_regular_stopping_tree hproper hlo hlh hα hαπ
  obtain ⟨A,B,hAB,hpair,t,H,σ,hσ,hfinite,hcut,hdis,hloc,hrem,hcomp,F₀,l₀,k₀,hl₀,hk₀,hF₀,hI₀,hprod₀,himage₀⟩ :=
    hroot T hlo hhi hgap
  let c := Real.tan α/2
  let M := fractionalLinearPlane (e.symm A*t-2*I*(e.symm A-e.symm T.root.val)) (e.symm A*I) t I
  let C := range σ ∪ T.positiveCuts
  refine ⟨C,hcut,?_,hloc,?_⟩
  · intro γ hγ τ hτ hne
    exact hdis hγ hτ hne
  · intro p hpR
    by_cases hn : p ∈ M '' rootLens c
    · exact ⟨F₀,l₀,k₀,hl₀,hk₀,hF₀,hI₀,hprod₀.trans hD₀,himage₀.trans (hcomp p hn).symm⟩
    · have hR : p ∈ remainder P (rootLensCuts M c ∪ T.positiveCuts) := hrem ▸ hpR
      have hchart := T.nonlens_remainder_crescent₁₁ hlo hhi hα hαπ hgap hsmall hη hηlo hηα K hK₁ hK₂ hK₃ hAB hpair H p hR hn
      let W := connectedComponentIn (remainder P (rootLensCuts M c ∪ T.positiveCuts)) p
      have hWP : W ⊆ P := (connectedComponentIn_subset _ _).trans (fun _ h => h.1)
      obtain ⟨F,l,k,hl,hk,hF,hI,hprod,himage⟩ := hcrescent W (hp.2.1.subset hWP) hchart
      have he : F '' ball 0 1 = connectedComponentIn (remainder P C) p := by
        change F '' ball 0 1 = connectedComponentIn (remainder P (range σ ∪ T.positiveCuts)) p
        rw [hrem]
        exact himage
      exact ⟨F,l,k,hl,hk,hF,hI,hprod.trans hD₁,he⟩
set_option maxHeartbeats 2000000 in
theorem crosscutDecomposition₁₁ : CrosscutDecomposition := by
  let α : ℝ := Real.pi/6
  let η : ℝ := α/2
  let lo : ℝ := Real.sin η
  let hi : ℝ := Real.sin α
  have hα : 0 < α := by dsimp [α]; positivity
  have hαπ : α < Real.pi/2 := by dsimp [α]; linarith [Real.pi_pos]
  have hsmall : 2*α < Real.pi/2 := by dsimp [α]; linarith [Real.pi_pos]
  have hη : 0 < η := by dsimp [η]; positivity
  have hηα : η < α := by dsimp [η]; linarith
  have hlo : 0 < lo := Real.sin_pos_of_pos_of_lt_pi hη (by linarith [Real.pi_pos])
  have hhi : hi ≤ 1/2 := by
    change Real.sin (Real.pi/6) ≤ 1/2
    rw [Real.sin_pi_div_six] <;> norm_num
  have hlh : lo < hi := Real.strictMonoOn_sin
    (show η ∈ Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [Real.pi_pos],by linarith⟩)
    (show α ∈ Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [Real.pi_pos],hαπ.le⟩) hηα
  have hgap : hi ≤ Real.sin α := le_rfl
  have hηlo : η ≤ Real.arcsin lo := by
    change η ≤ Real.arcsin (Real.sin η)
    rw [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith)]
  let k : ℝ := max 1 (max (1/Real.cos (2*α)) (2*capAngleParameter₅ α)⁻¹)
  have hk : 0 ≤ k := (zero_le_one : (0:ℝ) ≤ 1).trans (le_max_left _ _)
  let K : ℝ≥0 := ⟨k,hk⟩
  have hK₁ : 1 ≤ K := by change (1:ℝ) ≤ k; exact le_max_left _ _
  have hK₂ : 1/Real.cos (2*α) ≤ (K:ℝ) := (le_max_left _ _).trans (le_max_right _ _)
  have hK₃ : (2*capAngleParameter₅ α)⁻¹ ≤ (K:ℝ) := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨D,hD,hpoly⟩ := polygon_disk_models₁₁ hlo hlh hhi hα hαπ hgap hsmall hη hηlo hηα K hK₁ hK₂ hK₃
  exact crosscutDecomposition_of_polygon_disk_models hD (div_pos (sq_pos_of_pos Real.pi_pos) (by positivity))
    (Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])) hpoly
end
end Mo510489
end

namespace Mo510489.SM
open scoped Classical NNReal
public def m13 : Prop := ∀ {lo hi α η : ℝ}, 0 < lo → lo < hi → hi ≤ 1 / 2 → 0 < α → α < Real.pi / 2 → hi ≤ Real.sin α → 2 * α < Real.pi / 2 → 0 < η → η ≤ Real.arcsin lo → η < α → ∀ (K : NNReal), 1 ≤ K → 1 / Real.cos (2 * α) ≤ (K : ℝ) → (2 * Mo510489.capAngleParameter₅ α)⁻¹ ≤ (K : ℝ) → ∃ D : NNReal, 1 ≤ D ∧ ∀ (P : Set OMA.S_mo_510489.Plane), Mo510489.JordanPolygon P → ∃ C : Set OMA.S_mo_510489.Curve, (∀ γ ∈ C, OMA.S_mo_510489.IsCrosscut P γ ∧ Nonempty (Mo510489.NormalizedCut P γ (Real.pi ^ 2 / (2 * α)) (Real.sin α))) ∧ (∀ γ ∈ C, ∀ τ ∈ C, γ ≠ τ → Disjoint (Mo510489.cutInterior γ) (Mo510489.cutInterior τ)) ∧ (LocallyFinite fun γ : C => (Subtype.val : P → OMA.S_mo_510489.Plane) ⁻¹' Mo510489.cutInterior γ.val) ∧ ∀ p ∈ OMA.S_mo_510489.remainder P C, ∃ (F : OMA.S_mo_510489.Plane ≃ₜ OMA.S_mo_510489.Plane) (l k : NNReal), 0 < l ∧ 0 < k ∧ LipschitzWith l F ∧ LipschitzWith k F.symm ∧ l * k ≤ D ∧ F '' Metric.ball 0 1 = connectedComponentIn (OMA.S_mo_510489.remainder P C) p
end Mo510489.SM

namespace OMA.R_mo_510489_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := Mo510489.SM.m13
def H2 : Prop := Mo510489.SM.m1 → Mo510489.SM.m2 → Mo510489.SM.m3 → Mo510489.SM.m4 → Mo510489.SM.m5 → Mo510489.SM.m6 → Mo510489.SM.m7 → Mo510489.SM.m8 → Mo510489.SM.m9 → Mo510489.SM.m10 → Mo510489.SM.m11 → Mo510489.SM.m12 → Mo510489.SM.m13 → ∃ C : ℝ, 1 ≤ C ∧ ∀ U : Set OMA.S_mo_510489.Plane, IsOpen U → OMA.S_mo_510489.IsSimplyConnected U → ∃ cuts : Set OMA.S_mo_510489.Curve, cuts.Countable ∧ (∀ γ ∈ cuts, OMA.S_mo_510489.IsCrosscut U γ) ∧ (∀ γ ∈ cuts, ∀ η ∈ cuts, γ ≠ η → Disjoint (γ '' Set.Ioo 0 1) (η '' Set.Ioo 0 1)) ∧ IsOpen (OMA.S_mo_510489.remainder U cuts) ∧ OMA.S_mo_510489.ComponentsQuasiconvex (OMA.S_mo_510489.remainder U cuts) C
theorem main : H1 → H2 → OMA.R_mo_510489_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 hk
end OMA.R_mo_510489_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
